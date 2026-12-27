import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2611071 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16711590041) (lf 12913288357382577635406) (lf 3342701)) (node (lf 11745239183) (lf 5302198343) (lf 16980517101) (lf 16912449564)) (node (lf 1261021641035644936) (lf 1712209) (lf 1720444884831944766) (lf 16644489270)) (node (lf 368677) (lf 119311441764553) (lf 3375413) (lf 368677))) (node (node (lf 4630683653) (lf 1024045) (lf 1843297) (lf 3391869)) (node (lf 46731190509587) (lf 1477224663142154308) (lf 140203907735727) (lf 15033172003)) (node (lf 10805780625) (lf 123709085556937) (lf 141304224686305) (lf 16913031292)) (node (lf 12819243183) (lf 136904298930329) (lf 3506497) (lf 12819243183))) (node (node (lf 11208302727) (lf 12819325111) (lf 1859749) (lf 10200776728)) (node (lf 117108257235077) (lf 5436448837) (lf 2056419) (lf 109962437656616)) (node (lf 10773096719422698307588) (lf 14698602707) (lf 3547567) (lf 16644735060)) (node (lf 132503030833297) (lf 53332555767885) (lf 3342667) (lf 132503030833297))) (node (node (lf 40133852274697) (lf 1728707) (lf 1646761) (lf 138548666662936)) (node (lf 118207768879251) (lf 6376005711) (lf 16980598971) (lf 123157382692916)) (node (lf 783718705347707014) (lf 990909030104334484) (lf 3309861) (lf 16108052592)) (node (lf 34638307581975) (lf 139103322218701) (lf 3277151) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 136351657033880) (lf 123710025162959) (lf 3441009)) (node (lf 7674566190327676371080) (lf 5839118407) (lf 16980484269) (lf 12080021539)) (node (lf 10805780629) (lf 53331750395977) (lf 1153061709118554302) (lf 13423370312)) (node (lf 11611185293) (lf 136904298930391) (lf 3359031) (lf 11611185293))) (node (node (lf 10000375941) (lf 8389042205) (lf 193520556818524) (lf 3408255)) (node (lf 46731190542357) (lf 1477224663142137864) (lf 1657386792662171696) (lf 16107044899)) (node (lf 123156108083344) (lf 123709085524113) (lf 3162371) (lf 117661166649416)) (node (lf 16040583343) (lf 1794139) (lf 3342661) (lf 16040583343))) (node (node (lf 11208417415) (lf 140200551833775) (lf 129757540286628) (lf 98966247473176)) (node (lf 954846693886673028) (lf 100344827939109294114897932) (lf 1859763) (lf 11275165736)) (node (lf 11611185285) (lf 1531274456545771588) (lf 3178773) (lf 15772336214)) (node (lf 3959873587) (lf 53332555702301) (lf 3391829) (lf 3959873587))) (node (node (lf 110510650499207) (lf 46734143692805) (lf 909419) (lf 11274616860)) (node (lf 118207768879239) (lf 7449862223) (lf 1711436586065690716) (lf 16644472884)) (node (lf 1333091880732508168) (lf 52232641372183) (lf 3408169) (lf 16913358972)) (node (lf 1396149973036613654) (lf 1135030266232520908) (lf 3440993) (lf 1396149973036613654)))) (node (node (node (lf 1597587) (lf 483381) (lf 17114603743) (lf 3539313)) (node (lf 1204243) (lf 118210990497927) (lf 8523751535) (lf 1335363)) (node (lf 6241361941) (lf 53331750363153) (lf 141304359002361) (lf 15033172035)) (node (lf 4228259887) (lf 136903762043033) (lf 3506487) (lf 4228259887))) (node (node (lf 7231862348606289805445) (lf 4228341815) (lf 123709890961569) (lf 3539327)) (node (lf 46732801187861) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 16912449571)) (node (lf 811043) (lf 5839167571) (lf 3252619) (lf 131954818023496)) (node (lf 7583703087) (lf 14832853147) (lf 3457353) (lf 7583703087))) (node (node (lf 1122313) (lf 21475344432) (lf 196819158614054) (lf 109961363914776)) (node (lf 30238247673863) (lf 14832738501) (lf 17249018073) (lf 138549740404776)) (node (lf 30239724216359) (lf 121510599237843) (lf 3375385) (lf 139652339056726)) (node (lf 12148170899) (lf 68725718556701) (lf 3359063) (lf 12148170899))) (node (node (lf 110510650499205) (lf 14295834821) (lf 1958123) (lf 1597468)) (node (lf 12282159239) (lf 14966989007) (lf 140754468946140) (lf 13087719478)) (node (lf 1433773) (lf 1540282755446259734) (lf 3522857) (lf 138554572243056)) (node (lf 855784546461073558) (lf 53332690034775) (lf 3539297) (lf 855784546461073558)))) (node (node (node (lf 2483101701) (lf 434221) (lf 140202699579599) (lf 3449251)) (node (lf 10403094675) (lf 1646665) (lf 69826572574767) (lf 14227767331)) (node (lf 855771900466610318) (lf 132505178595529) (lf 141304358969569) (lf 16107724912)) (node (lf 4228243471) (lf 119311307448473) (lf 3375425) (lf 4228243471))) (node (node (lf 2617434119) (lf 8523341871) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 99516071190675) (lf 1695939) (lf 811091) (lf 98967321215016)) (node (lf 1859747) (lf 5839151123) (lf 3350935) (lf 117661971955796)) (node (lf 7583703081) (lf 68725987057755) (lf 3195211) (lf 7583703081))) (node (node (lf 22541666164741) (lf 680003) (lf 1974473) (lf 10201423896)) (node (lf 47832446984199) (lf 15906480269) (lf 8523833435) (lf 13087703092)) (node (lf 3691372583) (lf 121510330671253) (lf 3490073) (lf 16644833376)) (node (lf 1387137825643986964) (lf 139103322218715) (lf 3490135) (lf 1387137825643986964))) (node (node (lf 7379454317793297612932) (lf 14295801989) (lf 68727060930605) (lf 15033171996)) (node (lf 1253401) (lf 16040714439) (lf 69827243532351) (lf 123157516910646)) (node (lf 1417261) (lf 972895731106496662) (lf 3260715) (lf 139654889193596)) (node (lf 16711606441) (lf 69825498701903) (lf 3506535) (lf 16711606441))))) (node (node (node (node (lf 1106053) (lf 16711491737) (lf 123710025195735) (lf 3285391)) (node (lf 13892706439) (lf 5839069255) (lf 139104396091597) (lf 17046683676)) (node (lf 153933305790472) (lf 53331750412361) (lf 1720444884026638398) (lf 138550679928886)) (node (lf 7315234853) (lf 136903762043093) (lf 3473717) (lf 7315234853))) (node (node (lf 4630814725) (lf 1024029) (lf 53332690051153) (lf 3416479)) (node (lf 46732801122323) (lf 12101424440460528091144) (lf 1080995317913600174) (lf 15033720928)) (node (lf 15100813465) (lf 132506252353741) (lf 141303956250849) (lf 17046683715)) (node (lf 16040468655) (lf 136903761928345) (lf 3522881) (lf 16040468655))) (node (node (lf 13355786375) (lf 140200551866551) (lf 15235326117) (lf 10200834072)) (node (lf 117110136316053) (lf 6241787981) (lf 2056403) (lf 116559507521576)) (node (lf 10773132750418740527108) (lf 14430134419) (lf 3383707) (lf 138552693194836)) (node (lf 1080961229026328744) (lf 68725987057749) (lf 3391821) (lf 1080961229026328744))) (node (node (lf 40134926016521) (lf 1859779) (lf 16712081609) (lf 139648178307096)) (node (lf 10268893319) (lf 7449747535) (lf 17114816731) (lf 12080472116)) (node (lf 1384489) (lf 990910679573102740) (lf 3211559) (lf 2031723)) (node (lf 1396149973036711974) (lf 139103053717709) (lf 3318163) (lf 1396149973036711974)))) (node (node (node (lf 1335431) (lf 516155) (lf 140202833862871) (lf 3457393)) (node (lf 7674638247921714299016) (lf 5839052807) (lf 15906480301) (lf 12080930868)) (node (lf 7969714099905612644488) (lf 62127843418185) (lf 1153061709118423230) (lf 14228676692)) (node (lf 15906218125) (lf 123709622509721) (lf 3408183) (lf 15906218125))) (node (node (lf 11074117765) (lf 8388976669) (lf 1585320401457348688) (lf 3441023)) (node (lf 46730922074117) (lf 13490512069) (lf 1657386792661942320) (lf 16107462768)) (node (lf 303139) (lf 8855446076609906966728) (lf 3187075) (lf 123158724870216)) (node (lf 16040452239) (lf 6376104027) (lf 3375433) (lf 16040452239))) (node (node (lf 13355901063) (lf 17114325175) (lf 7449665575) (lf 100065759117336)) (node (lf 1237015) (lf 14027432133) (lf 1728691) (lf 15771959336)) (node (lf 12148056197) (lf 1531274456545771540) (lf 3277077) (lf 131955757547606)) (node (lf 3691405331) (lf 68725987057693) (lf 3473749) (lf 3691405331))) (node (node (lf 110511187370119) (lf 11953832472922519257092) (lf 876643) (lf 12080021532)) (node (lf 12282159251) (lf 7449731087) (lf 141304224653533) (lf 138550545711156)) (node (lf 1333091880732491784) (lf 1540282755446358086) (lf 3424553) (lf 17046683755)) (node (lf 11437260579116744491030) (lf 1135028616763703500) (lf 3473761) (lf 11437260579116744491030)))) (node (node (node (lf 873787397950718084) (lf 483357) (lf 140202699612375) (lf 3359091)) (node (lf 1543675923) (lf 118211393151111) (lf 7584211023) (lf 1597603)) (node (lf 6241361933) (lf 62127843385361) (lf 141304359002353) (lf 15033983072)) (node (lf 7449485359) (lf 123709622493385) (lf 3522871) (lf 7449485359))) (node (node (lf 1105927) (lf 8523341883) (lf 141302345474209) (lf 83572547584016)) (node (lf 46732801122309) (lf 1695949) (lf 1007715) (lf 16912769148)) (node (lf 1351843) (lf 6107603027) (lf 3260675) (lf 16644636744)) (node (lf 3288703017) (lf 9224371956933029675162) (lf 3490121) (lf 3288703017))) (node (node (lf 22541666164743) (lf 1597507) (lf 196819963920422) (lf 116558433779736)) (node (lf 47830433718279) (lf 13758931085) (lf 2040025) (lf 139649252048936)) (node (lf 3154452519) (lf 121510599237829) (lf 3408153) (lf 15033262176)) (node (lf 6863008549520194945170) (lf 105181121531399715726917660) (lf 3408215) (lf 6863008549520194945170))) (node (node (lf 110511187370117) (lf 117111478853765) (lf 2056427) (lf 13422362652)) (node (lf 14429642887) (lf 16040730831) (lf 139105000063196) (lf 109963377180726)) (node (lf 1433763) (lf 122610110881991) (lf 3162411) (lf 139654083887216)) (node (lf 12282405033) (lf 69825498701915) (lf 3359079) (lf 12282405033)))) (node (node (node (lf 4630585349) (lf 434205) (lf 14967038159) (lf 3187075)) (node (lf 1220629) (lf 44535120453701) (lf 8523735119) (lf 14228414548)) (node (lf 999887088542466190) (lf 114912858284177) (lf 141304358904033) (lf 2031683)) (node (lf 7449600047) (lf 136903762026649) (lf 3408193) (lf 7449600047))) (node (node (lf 4764917767) (lf 69823216705591) (lf 9445746397716005126304) (lf 9664225296)) (node (lf 117108257235091) (lf 1794255) (lf 811059) (lf 100066832859176)) (node (lf 1351717) (lf 14430150867) (lf 3416479) (lf 123159530176596)) (node (lf 62125695639569) (lf 53332555816989) (lf 3244363) (lf 62125695639569))) (node (node (lf 40133852209157) (lf 811075) (lf 1974441) (lf 15771828248)) (node (lf 10256632912558071889926) (lf 8707854109071898083468) (lf 8523833403) (lf 109963242962996)) (node (lf 3691307015) (lf 990910679573217476) (lf 3522841) (lf 138553498501216)) (node (lf 12148056213) (lf 139103053766869) (lf 3539287) (lf 12148056213))) (node (node (lf 112161729912964) (lf 7822338331541218279556) (lf 62129722466349) (lf 876572)) (node (lf 13745439023113) (lf 13893165199) (lf 69826438225983) (lf 12214689846)) (node (lf 3288703013) (lf 999917878962077846) (lf 3309867) (lf 3288703013)) (node (lf 16711606425) (lf 69825364451415) (lf 3539303) (lf 16711606425))))) (node (node (node (node (lf 1335429) (lf 100067639099544) (lf 140202833862875) (lf 3375473)) (node (lf 927837190414786694) (lf 47833655336967) (lf 139104396091565) (lf 11274616867)) (node (lf 153933305774088) (lf 62127843434569) (lf 14093884496544365527102) (lf 139650191573046)) (node (lf 892973) (lf 119311441764505) (lf 3506485) (lf 892973))) (node (node (lf 10000343173) (lf 3557138461) (lf 1585320401457348688) (lf 3359103)) (node (lf 15944596496389) (lf 1477220814650114056) (lf 1974385) (lf 1335403)) (node (lf 15100813457) (lf 123709085556881) (lf 1157564758855909600) (lf 17047249022)) (node (lf 11745419407) (lf 9150593986187843141784) (lf 3547567) (lf 11745419407))) (node (node (lf 11208351879) (lf 17114325179) (lf 1941701) (lf 10939990040)) (node (lf 117110136283269) (lf 7315529805) (lf 2056371) (lf 117659019165736)) (node (lf 12148088997) (lf 1744981) (lf 3457297) (lf 139652204838996)) (node (lf 1466419) (lf 53332555767837) (lf 3359055) (lf 1466419))) (node (node (lf 40134926082057) (lf 1613893) (lf 16711753897) (lf 286748)) (node (lf 12282175639) (lf 6375989319) (lf 17114816699) (lf 15772057652)) (node (lf 1333091880732508196) (lf 1761367) (lf 3227943) (lf 2031851)) (node (lf 1396149973036711958) (lf 1008927827197329612) (lf 3375457) (lf 1396149973036711958)))) (node (node (node (lf 1597575) (lf 483379) (lf 15101321431) (lf 3482023)) (node (lf 7674638256168252850312) (lf 118211393167559) (lf 9298240007368015970476) (lf 12214255651)) (node (lf 119859250946194) (lf 62128917192781) (lf 1153061708313116862) (lf 14362001475)) (node (lf 1433647) (lf 136903762043081) (lf 3424567) (lf 1433647))) (node (node (lf 13221601413) (lf 11658900732827557789724) (lf 193520556818512) (lf 3473791)) (node (lf 46732801155093) (lf 13490512009) (lf 1657386792527724592) (lf 2031651)) (node (lf 319523) (lf 8855378520966094717072) (lf 3195139) (lf 13422649416)) (node (lf 1450033) (lf 6376087635) (lf 3408201) (lf 1450033))) (node (node (lf 13356032135) (lf 17114325167) (lf 196819964149830) (lf 10201096216)) (node (lf 30238247673875) (lf 14832771277) (lf 137454121795762) (lf 131952670539816)) (node (lf 6641602578041397330052) (lf 1531270608053633044) (lf 3211543) (lf 16644751446)) (node (lf 12282405043) (lf 68725718556749) (lf 3490133) (lf 12282405043))) (node (node (lf 110512261111943) (lf 11953868503918561476612) (lf 1007723) (lf 12214255644)) (node (lf 14429642899) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 139650057355316)) (node (lf 385069) (lf 1540282755446358038) (lf 3457321) (lf 17047576702)) (node (lf 12282388631) (lf 1135030266232471756) (lf 3490145) (lf 12282388631)))) (node (node (node (lf 1089541) (lf 1024059) (lf 14967070935) (lf 3391859)) (node (lf 5570224147) (lf 927851487757353094) (lf 7584210991) (lf 13422362659)) (node (lf 10805797015) (lf 62128917192721) (lf 141304359002337) (lf 1597547)) (node (lf 3154436111) (lf 136904298930389) (lf 3277117) (lf 3154436111))) (node (node (lf 1543577607) (lf 4228309039) (lf 9445746397716005191888) (lf 9663905808)) (node (lf 83417800140907063963435012) (lf 1679555) (lf 1007699) (lf 17046683683)) (node (lf 1368227) (lf 5704933395) (lf 3293443) (lf 138551887888456)) (node (lf 7583703085) (lf 1810525) (lf 3539273) (lf 7583703085))) (node (node (lf 40133852209159) (lf 565315) (lf 1612349146315407398) (lf 117657945423896)) (node (lf 47832447000599) (lf 15906611405) (lf 2056315) (lf 100067638165556)) (node (lf 3691323431) (lf 121510599237781) (lf 3424537) (lf 15772418144)) (node (lf 1482805) (lf 105181121517887267174711324) (lf 3424599) (lf 1482805))) (node (node (lf 110512261111941) (lf 14295867589) (lf 1941613) (lf 14227767324)) (node (lf 14429905047) (lf 14027448463) (lf 140754468831452) (lf 116560447045686)) (node (lf 1532079) (lf 999917878962176198) (lf 3195179) (lf 16913465468)) (node (lf 12282405017) (lf 53332690001999) (lf 3424615) (lf 12282405017)))) (node (node (node (lf 4630618117) (lf 1024053) (lf 17114587351) (lf 3219847)) (node (lf 15944596496403) (lf 40136939708425) (lf 8523735087) (lf 14362001443)) (node (lf 999903581619536014) (lf 132506252353743) (lf 141304224751857) (lf 2031811)) (node (lf 91277957943850287122137102) (lf 136904298930377) (lf 3440961) (lf 91277957943850287122137102))) (node (node (lf 4765048839) (lf 69823216672815) (lf 9445746397715736690848) (lf 109960827043856)) (node (lf 117110136283283) (lf 1794243) (lf 679987) (lf 11274838056)) (node (lf 29140078370853) (lf 14698586323) (lf 3449251) (lf 15772319828)) (node (lf 7583703057) (lf 68725718605909) (lf 3260747) (lf 7583703057))) (node (node (lf 40134925950981) (lf 1614019) (lf 2040009) (lf 131951596797976)) (node (lf 10256777044238822162438) (lf 1695823) (lf 17114833147) (lf 116560312827956)) (node (lf 88858040197222780681601030) (lf 990910679573217428) (lf 3178789) (lf 139653010145376)) (node (lf 99517749035156) (lf 123709890928845) (lf 3277149) (lf 99517749035156))) (node (node (lf 9731956871) (lf 1630279) (lf 13429788193594314407980) (lf 16107044892)) (node (lf 1261021641035644936) (lf 16040845519) (lf 1720444884832075870) (lf 15772074038)) (node (lf 401453) (lf 999917328870719638) (lf 3326251) (lf 401453)) (node (lf 12148088985) (lf 69825364418639) (lf 3178861) (lf 12148088985))))) (node (node (node (node (lf 1597573) (lf 136351657132200) (lf 15101321435) (lf 3408241)) (node (lf 10035389090457605734408) (lf 4899528711) (lf 16980484301) (lf 11275624488)) (node (lf 10805780631) (lf 62128917192783) (lf 1153061709118554334) (lf 13422362691)) (node (lf 11879686285) (lf 123709622509769) (lf 3522869) (lf 11879686285))) (node (node (lf 11074084997) (lf 8389042221) (lf 1585320401457348688) (lf 3383707)) (node (lf 29139004497941) (lf 1477224663142154248) (lf 1657386792662171728) (lf 1925283)) (node (lf 123705863905425) (lf 132506252353737) (lf 1157563659344281824) (lf 116561655005256)) (node (lf 16040452263) (lf 9150593986187708924056) (lf 3178821) (lf 16040452263))) (node (node (lf 13355835527) (lf 12819292335) (lf 1941669) (lf 92369177608216)) (node (lf 810731505810817156) (lf 6241755205) (lf 1859795) (lf 123156577386536)) (node (lf 12148121765) (lf 51132995510293) (lf 3522833) (lf 123159664394326)) (node (lf 3691421747) (lf 68725987057741) (lf 3375445) (lf 3691421747))) (node (node (lf 84122371432583) (lf 46734412161093) (lf 893035) (lf 1335324)) (node (lf 14429659287) (lf 5302181903) (lf 2072701) (lf 131953475846196)) (node (lf 1333088032240467976) (lf 52232641470535) (lf 3375401) (lf 16912449643)) (node (lf 1396146124410372118) (lf 1135030266232520916) (lf 3408225) (lf 1396146124410372118)))) (node (node (node (lf 1335443) (lf 12819325083) (lf 15101321423) (lf 3506545)) (node (lf 7674638256168252833928) (lf 113812943986823) (lf 1957999) (lf 12215148598)) (node (lf 1946329101) (lf 62128917192777) (lf 1148555359906676926) (lf 14362894422)) (node (lf 3288719399) (lf 119311441666201) (lf 3473719) (lf 3288719399))) (node (node (lf 13221666949) (lf 1564735) (lf 193520556802128) (lf 3506559)) (node (lf 46731190509573) (lf 7969930299079227113608) (lf 17248952529) (lf 2031779)) (node (lf 417827) (lf 1728595) (lf 3227907) (lf 15772221512)) (node (lf 3288719401) (lf 14967087323) (lf 3424585) (lf 3288719401))) (node (node (lf 7305658333200028598407) (lf 516145) (lf 196819964149798) (lf 13087473688)) (node (lf 47830433718291) (lf 15906513101) (lf 2105593) (lf 16644374568)) (node (lf 1368103) (lf 1531274456545656852) (lf 3277079) (lf 138552827412566)) (node (lf 12550840499) (lf 51132995575837) (lf 3539285) (lf 12550840499))) (node (node (lf 84122371432581) (lf 117111747322053) (lf 1941739) (lf 548892)) (node (lf 118209782145171) (lf 14027448519) (lf 140754468946156) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 1540278906820018198) (lf 3506473) (lf 16644964464)) (node (lf 12819292311) (lf 1826911) (lf 3514795) (lf 12819292311)))) (node (node (node (lf 1409359877) (lf 3959857181) (lf 17114587355) (lf 3252619)) (node (lf 10134659219) (lf 963883583311200390) (lf 69826572574799) (lf 13423108168)) (node (lf 12819112087) (lf 123709085573321) (lf 141304358969585) (lf 16107044931)) (node (lf 7449468967) (lf 123709622493337) (lf 3277119) (lf 7449468967))) (node (node (lf 4764803079) (lf 8523341879) (lf 8302034753247350751392) (lf 92368640737296)) (node (lf 83418980840616371454885892) (lf 1794253) (lf 1007667) (lf 17046986878)) (node (lf 1466531) (lf 6107619411) (lf 3326211) (lf 139651399532616)) (node (lf 3288670225) (lf 53332555817045) (lf 3162443) (lf 3288670225))) (node (node (lf 40134925950983) (lf 581699) (lf 2040049) (lf 123155503644696)) (node (lf 47832446984211) (lf 14832738445) (lf 8523849851) (lf 12080144436)) (node (lf 2751782919) (lf 119311307415701) (lf 3473689) (lf 131956428636256)) (node (lf 3557072917) (lf 123709890978005) (lf 3473751) (lf 3557072917))) (node (node (lf 110511187435657) (lf 13758931077) (lf 68727060930637) (lf 14362001436)) (node (lf 118209782145159) (lf 14966972615) (lf 2089087) (lf 117659958689846)) (node (lf 1053944579064430754) (lf 999917878962176150) (lf 3244331) (lf 17047683198)) (node (lf 16711606453) (lf 69825498701911) (lf 3457383) (lf 16711606453)))) (node (node (node (lf 2483200005) (lf 368669) (lf 17114587343) (lf 3375485)) (node (lf 46730922074131) (lf 44535120453641) (lf 140203907735759) (lf 14362632278)) (node (lf 999903581216882830) (lf 123709085573265) (lf 141304224751841) (lf 16912449603)) (node (lf 11879702695) (lf 123709622395033) (lf 3473729) (lf 11879702695))) (node (node (lf 10134560903) (lf 11732696719070832541742) (lf 9445746396616225063072) (lf 16644177936)) (node (lf 99516071190661) (lf 1053962173398220994) (lf 1666398938913718322) (lf 13087604776)) (node (lf 29139809902597) (lf 14295916691) (lf 3514795) (lf 131955623329876)) (node (lf 132503030849681) (lf 51133398294557) (lf 3293515) (lf 132503030849681))) (node (node (lf 22541666230281) (lf 1630403) (lf 2039977) (lf 16644243480)) (node (lf 10268893331) (lf 5436465223) (lf 16980599003) (lf 117659824472116)) (node (lf 819750800968704162) (lf 972894631594852500) (lf 3227941) (lf 16107044971)) (node (lf 1499191) (lf 139103322218709) (lf 3211615) (lf 1499191))) (node (node (lf 113809185431687) (lf 47834058006599) (lf 13429788191944845393964) (lf 2031644)) (node (lf 153933305790484) (lf 16040714383) (lf 1720444884832075838) (lf 131953610063926)) (node (lf 7315267629) (lf 123709622509781) (lf 3457327) (lf 7315267629)) (node (lf 16711590057) (lf 12913153249393756520526) (lf 3309933) (lf 16711590057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdaa3bdc28306d5 0x19fa3bec28907ea 0x18642f4477f8436 0x1e0e21487818aaa) (w 0xd223c2c33106d9 0x14023c3c4e9096a 0x17441b84789896a 0x1e2e08185510a86)) (q (w 0x17423c6c41906e9 0x1e462d5878f8c4e 0x15443c9c6270b11 0x188631186208f2b) (w 0x5bc11e815103c5 0x14c42ae85770282 0x4294852f0a56 0x1e5e06a80fe82a3))) (q (q (w 0x22a3ccc49109fd 0x1fe15f807b00fe 0x13b23cdc4c30a0d 0x1e7e26f879d8902) (w 0xdb43d0c78f0aa1 0x140425b81e48f47 0x14f429f862b0b22 0xafa3d2c5d50bb2)) (q (w 0xdb23d3c40f080e 0x137427647a9897a 0x1eb6198834a8f57 0x18923d7c0e706ed) (w 0x38c00947b18c4e 0xa341bd47b381be 0x9cc1af47b58812 0x188430347b7818a)))) (q (q (q (w 0x1eee28887aa8f73 0x1ef637486eb0dda 0x1efe1d183a10e55 0x1efc3ac839f0e65) (w 0x19441ce86568f7f 0xd723dfc7bf0cbe 0x189c2e347c18186 0x18742dc47c38ba2)) (q (w 0x1f1626e84f08b73 0x18943e3c6270bc9 0x12fa3e5c42d0f93 0x1b3a309c5430c26) (w 0x175a0fec1fd0402 0x17223e6c5f70c1a 0x1f462f387cf8c46 0x1f4e328845d0cbd))) (q (q (w 0x17b22e8c7c70ba1 0x1f1e2d085ed8bde 0x13f23eac40d06ed 0xd6a3ebc36b096a) (w 0x80c374426f84de 0x13ba0fec1fd0d72 0x8dc28047d989ba 0x1f7631385988fb7)) (q (w 0x36a3efc5150f89 0x1e4c2cc40db8a9a 0x1f8e12881e30fc3 0x6560cc819503c5) (w 0x17cc0ccc6270c09 0x1f9e24084f48fcb 0x181a3f4c4c509dd 0x178c2df47eb8c46))))) (q (q (q (q (w 0x1fb60b782b10af6 0xb9e17382eb0fad 0x15f2175c2910025 0xd722bec16f0a72) (w 0x1e241b547d78676 0x1fc611782508fdf 0x9423d7c41d0f5d 0x4a3e3c42d0f8e)) (q (w 0x13d238ec6af0e3a 0x17bc2c247f38906 0x1fd61a681d90b9a 0xe8c3a647f7838e) (w 0x1f4421743a3871e 0x1fee14883788ff3 0x1892121c24302ed 0x1ff612887dd8fba))) (q (q (w 0x17323ffc7f9069d 0x97c17545cd8bde 0x2006265837885d7 0x17ca401c40d06f5) (w 0x136428048058c4e 0x202626f83b2900f 0x1f7a2bdc57b02dd 0x104421e480b87be)) (q (w 0x664312480d8246 0x203e3ee87988333 0x1eca3c4c78906d9 0x1ece073869f0e1e) (w 0x42a408c27106bd 0x9e41af410b80ee 0x194c10086dc9027 0x19240fb864a902b)))) (q (q (q (w 0x7ec10086d4902f 0x7ec37a4819902e 0x207611b81e29037 0x207e2b586190b39) (w 0x14fc31585d90fdd 0x78c2c685910a7a 0x175229ec23707ee 0x1756315853f8c32)) (q (w 0x12f43ed87ef86d6 0x14f61fb853d096e 0x17a4410c6190b5d 0x10b4412c2a71047) (w 0x20a626e8506904f 0x18ac2c6c6190b19 0x18ca415c50103c6 0x185c297482d80c6))) (q (q (w 0x20c60008577105f 0x16ea2b5c6190ad5 0x20be1588001105e 0x79a08fc10d023d) (w 0xdaa419c5430b12 0x188c2d6483587ee 0x8dc3f145ad8b92 0x20de0e381e28fc7)) (q (w 0x176229bc5390a6d 0x20e62c885398bde 0x20ee29585a704d5 0x10a22dbc2b10b6e) (w 0x8dc41b483d8bca 0xf14058834a907f 0x210e187842c9083 0x10ba422c33106d5)))))) (q (q (q (q (q (w 0x17442144847861e 0x212e111866a9093 0x5da426c3cb0ce9 0x20e40f3484f89ca) (w 0x214e2f785b290a3 0x5a415388558ade 0x21660dc830f10af 0x4142adc5410ab5)) (q (w 0x2176054866a90b7 0x14be298852f0001 0x19b2298c7830209 0x15042b847838152) (w 0x164e2a085928ae3 0xc3c153485f83c6 0x161a431c06510c3 0x20c40b745418a82))) (q (q (w 0x15de2bb816e8b0f 0x143a418c4bb03c5 0xa92432c1e3045e 0x16ec158486780ca) (w 0x182e306860a8b77 0x10bc25688698bd6 0x144428b877090d7 0x1de428e877290db)) (q (w 0x86c339486d90da 0x21c6054867290df 0x19f2439c0ad03b1 0x18342d848758152) (w 0x217243bc5570b63 0x21dc082485d815a 0x21ee2d6834c90f3 0x189440e84b70fb5)))) (q (q (q (w 0xd3a2a1c5430b12 0x13ca29dc53b0b92 0x167412845898912 0x19403086368c4b) (w 0x19443c886090fb 0x4143c0842e90f3 0x7a43ca810290ff 0x220e3e785529103)) (q (w 0x2442c3c10691 0x1a02295c52b0a52 0x18342b64887878a 0x14a2444c5570adb) (w 0xdba294c0011076 0xcc406a87970f42 0x222e1e284289077 0x19b2428c85106dd))) (q (q (w 0x11cc427488d8446 0xd2c44180fe909f 0x22460688102911f 0x1552449c21b0d05) (w 0x22562ce85558c32 0x21261fb88491069 0x7a244bc4dd0a11 0x29c33e4899845e)) (q (w 0x227602d81049137 0x79a44fc21b0ced 0x1e8408148a1838e 0x2296125850e9147) (w 0x229e1b885d10859 0x20d2454c8770205 0x22c09448ab8ba2 0x22be13c8362915b))))) (q (q (q (q (w 0x143a458c27106b5 0x216c2f848b3848a 0x22de18788a6916b 0x210245cc6270acd) (w 0x1fe619883c50ff2 0x177a420c5d10849 0x10042dcc2b10b72 0x139627288b28803)) (q (w 0xdba042c1a50109 0x7a20f5c1eb1072 0xd7a3f0c2510fc2 0x222408248398676) (w 0x22ee03281691167 0x141245ec06502d1 0x1132282c44d0966 0x23061b788bf8972))) (q (q (w 0xd2a461c49109f9 0x186431548c587a2 0x23262d682a8918f 0x232e1a0840306e9) (w 0x18f2466c0ef0e39 0x17e231ec06500be 0x104428548cf8bde 0x234e22b86e691a3)) (q (w 0x114c46ac7cd06dd 0x16ce46785b291af 0x10d2467c45d0de5 0x12743f648d987d6) (w 0x12e422848db8936 0x237e1da843491bb 0x12aa470c6190c11 0x1f0c1b748e38c0a)))) (q (q (q (w 0x1f0e19882830f5a 0x12ec2f785f908a1 0x12cc22645d98bb2 0xdbc2ec81ea91cb) (w 0x176622e873483d7 0x46608c84070219 0x10fa473c45d0d2d 0x1b6a474c3e10642)) (q (w 0xa7c25548eb88ba 0x23be22e873691db 0x1e9a463c8c70be9 0x17da3d3c6d90dca) (w 0x115c3b845f78c1a 0x23ce206843c91e3 0x16ba2f9c8b90be5 0x23741b745af91c2))) (q (q (w 0x238624084ee9173 0xd7a47ac4ef0ed1 0x1ee425648f78186 0xcec47b47b989d2) (w 0x23ee16c807a91f3 0xdea29bc5370001 0xa0c0f548fd8816 0x90e124824291ff)) (q (w 0xa9a3eec7dd0a05 0xc4c24884ab0b5e 0x12a43f585c88b5f 0x1fae20583768b93) (w 0x12a243dc87b0549 0x16942d149018922 0x124414188d68b47 0x240e22b86fe91af))))))) (q (q (q (q (q (q (w 0x17d2482c8c70a05 0xf7c1ae45f58c32 0x241e26b84fe8c33 0x213a484c88d0e05) (w 0x242e286850b0942 0x1cd4486c2230ce5 0x13062608448921f 0x914285491189da)) (q (w 0x212427c84f02ee 0x4d40af4085808a 0x74e09b81d282bf 0x128a14bc25f052d) (w 0x97c14a44a388e2 0x9ee12e827a852b 0x5823dac3870f69 0x11bc2464161826a))) (q (q (w 0x536099814c891b 0x11fa47cc38511f1 0x119c23e447f88ce 0x576096815c88fb) (w 0x9aa136c25504d9 0x4ac0a0426b84aa 0x50e09581428283 0x236a173c3fd05cd)) (q (w 0x3403f48db88d2 0x546095815080ff 0x229ac5350001 0x14cc000452d8a5a) (w 0x14ce2b9816e8003 0x5ba2b9c57502dd 0x15fc0ce416f8af2 0x15d62de82b0833b)))) (q (q (q (w 0xac22bcc5bf0561 0x170c16442b18b82 0xbb62e282ec8593 0xbb225fc615097d) (w 0x188c16442ed8c4e 0x12fe31184be8593 0x6722a2c60d0a89 0x17bc2ac419d8c1a)) (q (w 0x151e2d285468ab3 0x14b2299c61b0a65 0x18742b9452d8c3a 0x157e30b855e8ae7) (w 0x22b2c6170ac9 0x180c0b740018c06 0x15d6301857482df 0x15e229ac5e30a69))) (q (q (w 0xae400945798bc6 0x98613080128573 0x4a12ec25d0025 0x94c009457f8e2a) (w 0x97e12f801284a7 0x4a131c2630025 0xaf400942b5856a 0x169635f8012857b)) (q (w 0x4a2dec7090025 0x1c8400945bf8e16 0x170e39280128b83 0x4a2e2c7190025) (w 0x1bc400945e38e1e 0x180e32780128bdf 0x4a306c7130025 0x19c400946158db2))))) (q (q (q (q (w 0x4600882be8027 0xafa30bc693057d 0x3415f4007800e 0xafe3538616801b) (w 0x94a2bfc6a50afd 0x4e413142538d22 0x169634385a484c7 0x16fa2dec6970b79)) (q (w 0x1acc2e045bf8d36 0x170e35b85c28b83 0x178a2e2c6ab0b89 0x1a3c2f745e38d3e) (w 0x180e32286028bdf 0x1852306c6a30c19 0x199c00946158d16 0x1fe001807e8027))) (q (q (w 0x185e10d821d0d01 0x1c00680110e39 0x164c0f2461b8eca 0xa0c36d461d8c62) (w 0x189e24886e68c47 0x972327c21d1095 0x19c61b187c1067e 0xde2349c7a50f09)) (q (w 0xccc41746978196 0xc3c154469b866a 0x1afe441834e8d4f 0x1bc605486d9820a) (w 0xfbc1be4709878a 0x54c0ab85868e17 0x1c3e26e850a8b0f 0x201a389c0cd0a5d)))) (q (q (q (w 0xc34158471587e6 0x2940824719860e 0x40c0f081688e43 0x123c1f785068e4b) (w 0x119c23484a88f83 0x4b40958164900f 0x244e2ad8610905f 0x1c962b8855b0e49)) (q (w 0x153e06e80010a9d 0x17fe2bc85ff08fd 0xfcc38a87c90851 0x72c0f24915876e) (w 0xfcc2144917819a 0x1c3a48dc3b71233 0x5bc2ca491d883a 0x42a5422d845a))) (q (q (w 0x152e1dd89188003 0xdd22cac2d300f5 0x5542284919883a 0x248614782ae923f) (w 0x9ba16ac2d509e1 0x105430d426f87c6 0x27429a49238836 0x249e25b81e2924b)) (q (w 0x10ba494c475094d 0x344389492b861a 0x24b603281028e27 0x1fea497c3c3085d) (w 0x106c1bd47fb81e6 0x3b4079871c9263 0x233607b88cc9267 0x24d60c8819309fd)))))) (q (q (q (q (q (w 0x24de0ee81cd0411 0x6440c789271269 0x24e6125870e924f 0x59a49dc4bb08a1) (w 0x2da49ec12d0256 0xec22840018002 0x1640558104816f 0x2de01c80b6927f)) (q (w 0x16ea4a0c06502cd 0x2741ea49438606 0x15d429785dd013e 0x131427843d58b76) (w 0x11a427e494583ba 0x136c280494788da 0xcec1b049498466 0x253603282a69297))) (q (q (w 0xfe421682e309f9 0x253e049800085c7 0x22424a8c0650209 0x7c0b3489180a6) (w 0x27c04a834a92a7 0x155c2b68168812b 0x414444816a92ab 0x256607a81f092af)) (q (w 0x32c13e83ef06f5 0x257626d84fe92b7 0x257e1af82d107d1 0x97a4b0c4850fb1) (w 0x6cc2bd49638022 0x144c4b04965835e 0x1c00685e292cf 0xaa23a4c7490022)))) (q (q (q (w 0x165c11f49699046 0x94440f8168847f 0x207e111867e8b2f 0x10ba4b5c33b06f9) (w 0x55c2284825904a 0x25264a487ec92db 0x9424b7c3330691 0x17cc0b447dd8fba)) (q (w 0x25ce0aa816692e3 0x13ba4bac2bb07d1 0x6a442744e189c2 0x25864b0870f1052) (w 0x12160bb848509dd 0x242a4bbc5930bf5 0xfcc2bc490b849a 0xfcc2dd497987f2))) (q (q (w 0x1f3c1a6497b87f2 0xcec1c1835c92fb 0x1a5e13e869692ff 0x40a4c0c5110fb1) (w 0x260e0b488899112 0x9424c2c5110e1d 0x17c44c3c5a30e4a 0xcaa4c4c1b9085a)) (q (w 0xf0c214432b85de 0x26361e584289317 0x11c423985070ed9 0x32c13e837c931f) (w 0x264e3c0842c9323 0x25a42124995820a 0x265e062801292d3 0x258e146829112c5))))) (q (q (q (q (w 0x10aa4ccc0bd04bd 0xcec3db442b90d2 0xa3420d83748f6f 0x26762f8842e9337) (w 0x18924cbc0bd132d 0x5543f046258aaa 0x267e05e835e8fc3 0xd2a4d0c1550b2d)) (q (w 0x268e21487d18fa2 0xa44155899f04bd 0x128a155c7b70676 0x1c3c41489a58352) (w 0xb5616a8980934f 0x203e26b880f04a1 0x1f2621487c909f9 0x120e24183e30f55))) (q (q (w 0x1286250824d0a11 0xcec1c082ab06e9 0xa7e14f81028557 0x1c1a3d5c27d06e9) (w 0x26a612b82550542 0xa524d5c41306e9 0xadc1f349ad85f2 0xc5c21e43e787da)) (q (w 0xb5c03d43ed881e 0x22404681870052 0xb5e1ef83628053 0x140a4d7c60b094d) (w 0xa0c2d749b18c5e 0x26ce02182948b5f 0x26d61c580e70fa9 0xdb24dbc4b506d9)))) (q (q (q (w 0x13ba2e8c4290ba2 0x1ac13049b98912 0xddc17b82949377 0x26fe1a18379137b) (w 0x270624982810899 0x10ba4e1c4910a05 0x271e25589c590d2 0x114a4d7c9af0bd5)) (q (w 0x23743bd49c98fca 0x124429c89b091bb 0xcec1bc49b18ef6 0x273613883629397) (w 0x125c13f82e705d9 0x1132173c7b10f1e 0x1f3422842ed8f9a 0x274615983e4939f))) (q (q (w 0x22c24e9c33b06b5 0x1842d748b18726 0x27561c989cc8b5f 0x23063c788051181) (w 0x13d24ebc5ab054d 0xcc446b49d987be 0x277619b85d093b7 0xd2a1dcc3b907e2)) (q (w 0x78a1d6c3ab075a 0xdba4efc12d025e 0xbc1ae49e181aa 0x17dc22849e386b6) (w 0x1afc07f49e58b1e 0x279e05380fe8d7f 0x1e961fb82370f49 0x222a4f4c1230871)))))))) (q (q (q (q (q (q (q (w 0x6ac08e488b87ee 0xe1c21a49eb8a1a 0x49421b49ed864e 0xcec1c287ae93df) (w 0x27ce180843693e3 0x27d612d8257123d 0x10f24fbc4570e2d 0x1e8407f49f9863e)) (q (w 0xddc17b837893f7 0x27f61c1837685ef 0x1f52085c1210215 0x117c35e47d58712) (w 0xd74168835e93ff 0x257e4af835c9403 0x1f6a501c1b704a1 0x231c22647db89ae))) (q (q (w 0x96c12b84910f32 0x281643386bc918f 0x25c21b1c3dd06c5 0x49421e497180ca) (w 0xdd40258376940f 0x282e149837a9413 0xe0c5044a0d81e6 0x8dc4634a0f8676)) (q (w 0x12602483789423 0x1c7c38b84d71421 0x146428f85230e46 0x141c4d2850a9423) (w 0x17ec2c9881c9427 0x231c22a84b70bf7 0x55412d82570922 0x55429e4455846e)))) (q (q (q (w 0xcec1c0826e8a7b 0xa4e149837c918f 0x273250ac4c31411 0x120427049cd8186) (w 0x282e0748a0a89c3 0x2042246c18b0919 0x100c4044a17867e 0x101427183b29013)) (q (w 0x286e26184ec9433 0xb2e16582cf06b6 0x1bba167c45f0409 0x27fc4fac80513ea) (w 0x8dc0f24a1d8e36 0x115622a86bc943f 0x17c31d8411140d 0x1af40aa81b902d2))) (q (q (w 0x18ee10081ff0c9a 0x18ec0b1880d0409 0x1bbc38d8a1d0ace 0x18ee38d872313fe) (w 0x1154391c45f0e35 0x12aa22ac6ef0c76 0x27da31dc1bd0626 0x1bbc508871b08aa)) (q (w 0xd0450444558e36 0x27d42d589a8940f 0x117422a830113eb 0x1c8c35e44558e36) (w 0x214c4d4445588aa 0x16722fcc44d0bf2 0x117c50247239042 0x1c1c4f085d70b62))))) (q (q (q (q (w 0xe841ce870d0c9a 0x95c38d84550712 0xe76377825504b2 0x1174383830f13e9) (w 0xe764ff839d0e22 0x17e222ac1b90955 0x17e612d82570922 0x27da377c7cb0a05)) (q (w 0x144c4b0439d873a 0x1ac17882ae8e1b 0x1c6a429c0e906f6 0xe644e6439d873a) (w 0x30c1c287d692c3 0x26a613889d28faf 0x27361a0841506ed 0x1c6a4e9c34106ed))) (q (q (w 0x2ec50b49f583f6 0x27fe24887dc93ef 0x7c2502c24b03e1 0x14843f34a118fe2) (w 0x120428984ec8fcf 0xf7c1ad4a1789ba 0x5360c4814c943b 0xaba0c4c9f50739)) (q (w 0x1ea40f349f580e2 0x1c00885be9443 0x1fb239ec73d001a 0x572511c23b047a) (w 0x28962268451032e 0x289e05180b30a6d 0x1c00680110c05 0xd044044a298cb6)))) (q (q (q (w 0x83c086480987b2 0x83e28a88d0821b 0x234618b83210019 0x46a4d5c3411355) (w 0xbfc251410d821a 0xfdc3c441ab8356 0x17cc4174789846e 0x1aa414181b908a2)) (q (w 0x17ce098812d08ae 0x1a741bb832f097d 0x162c41583ef07ee 0x7ec346881d046e) (w 0x135c098812f025a 0xcc4309883c897f 0x1a7434c83f70786 0x135c25f83910736))) (q (q (w 0x1dea25fc131025e 0x20f62f286998f1e 0x28ae3c9859904a1 0x1a1434681b90fc5) (w 0x4bc096820303f6 0x1ac428e86a9145b 0x117c34244bf897e 0x28be10e86888a3b)) (q (w 0x1ad428886b10402 0x1ad225fc4bf1463 0x148c28c86a9145a 0x12fe25f8a2d8d42) (w 0x164429c87891461 0x4b40f385930c62 0x1a3434e8a2d025e 0x12fc06580e501ce)))))) (q (q (q (q (q (w 0x12fe22e869481cb 0x24f23c4c8d508a1 0x117434a80651112 0x24f6187882491ab) (w 0x1ab2516c1fb0c85 0x4b44a04a3183ee 0xe043db49418256 0x28ce07a837c8f6f)) (q (w 0x1aa251ac05f0209 0x1ad251bc69508c6 0x123c248822f112e 0x26224efc44f13be) (w 0xc3c42c88d512b6 0x115c34a86a900ca 0xe0440848d588ba 0x2414227495b8676))) (q (q (w 0x1ad413e88fc920b 0x79c40e84510196 0x4bc0968793100a 0x6e451b46b58262) (w 0x159c0b3882f00ca 0x4ac09683890d6a 0x7fc3428a310d1a 0x235235ac2010c86)) (q (w 0x1ad4350812d09a6 0x7fc34282010c86 0xdf2350ca310d1a 0x1c2a35ac50f0986) (w 0x230a385c0cb04fa 0x17cc34a48d587de 0x1474350869d08ba 0xc4421745f38d5a)))) (q (q (q (w 0x76405386648d2b 0x1a762f98a2e8ccb 0x1e72350c27106c1 0xf04495479d8a42) (w 0x24ae28988e091fb 0x1a24095812f0cc9 0x12d441a412b8be6 0x12fa097c2e305be)) (q (w 0x4ac2c1856d1282 0xb7e516812b8a3a 0xb7c07289df0d19 0x20bc2b38793100a) (w 0x4b422f86850372 0x190c22b86a90262 0x1a7435840e58256 0xdfc30c40e581ca))) (q (q (w 0x394356412b8676 0x4b60c4864c81cb 0x27f2098c2d90919 0xe044d441898676) (w 0xb7e1cc89f685b3 0x1e7a165c2cd0595 0x244df42e387b6 0xb5626e82d4891b)) (q (w 0x17fa25fc0c30ce1 0xacc4ba451d88ce 0xb9e1fe82e68be7 0xb9a16ac51105a9) (w 0x1b438e42e7860a 0xf04158406d8d9e 0x29449245ff876e 0x20b4328464381ca))))) (q (q (q (q (w 0x394294463d8c7a 0x193628a88288a53 0xa0c08087a113c1 0xdba332c0d500ca) (w 0x19c61418339019e 0x1a1607f87a10f09 0x78a344c0d50f85 0x82e105820d841a)) (q (w 0x644346c831089d 0xa0c22641918326 0x1aa626e84cc8d3b 0x1ab619383930869) (w 0xdba358c0cf06d9 0x3144cc479f8506 0x20b61a0837c8f43 0x14a415883bd0691))) (q (q (w 0x79a417c0e50a6e 0x2d20e5c0d70396 0x2d6072852b0a92 0x50a0bdc17b0285) (w 0x144441445498aba 0x35c06c80b49063 0x65c25540b581aa 0xdfc50e4197831e)) (q (w 0x12ac0bf851c906b 0x1f2c4614925894e 0xfc021837a9283 0x266613989f492eb) (w 0x26a626c83fb09f9 0x3941fd83fd0fd9 0x277e28a8938937f 0x10a24fac48909d9)))) (q (q (q (w 0x236a161c42d0586 0x3942c348db81ca 0x14ae072852a8b0f 0x1a6a296c0e50a59) (w 0x39429b469b81ca 0x14be072852e8a6f 0x15ea29ac0e50a69 0x3942be457b81ca)) (q (w 0x15de07285768afb 0x15ca299c0e50a65 0x3940b7457381ca 0x153e072854e82df) (w 0x1fb24a4c0e51291 0x3944b247ed81ca 0x8b6072822c92cb 0x21eac0e507a9))) (q (q (w 0x3944a7400181ca 0x1c4e0728712929f 0x289a4fbc0e51445 0xe143a640e581ca) (w 0xe6c32a49fd8cbe 0x194a4fec9fd0706 0x15ea511c7390722 0x27f45114a278a6a)) (q (w 0x28b607282b09447 0x5762bb856502b9 0x268a2b2c30f0955 0x1a12517c3f1076e) (w 0x343064a3181aa 0x18363aa8011000e 0xa8251bc5370561 0x113a51cc30304fe))))))) (q (q (q (q (q (q (w 0x20140f38a3b8976 0x3bc1bb4a3d8b26 0x13142764a3f8686 0x2b4053867489db) (w 0x36e29680da9483 0x16ea11fc16f047d 0x28da2ddc3f507e2 0x15ac3154a4384ce)) (q (w 0x11bc23984ee948b 0x20de0aa883689df 0x1d82523c4d70f31 0x2b4080476188ae) (w 0x292e2ad81009493 0x1a7223cc4790fd9 0x1f343bd4a4d8976 0x294614182a0949f))) (q (q (w 0x26d2529c02f04f5 0x26412f49b58676 0x1e941b8402f805e 0xcec41a409987ee) (w 0xf7c19d89e2906b 0x295e208850694ab 0x15f252cc4910ac9 0x25ea52dc2110432)) (q (w 0x1942cb4a5d8a5e 0x85411087ec94bf 0x237614188dc94c3 0x22e614580d91171) (w 0x78a531c55f0aed 0x164c402893b9276 0x299e073837a94cb 0x23d2534c06502d5)))) (q (q (q (w 0x11be2378473043a 0x12247ac58702c9 0x201446e4049809a 0x237c1a44a6b8f1e) (w 0x11c42398a5691bf 0x1ea430e850294af 0xfdc06a82370f4a 0x29b63c7879e8c3b)) (q (w 0x2643d4844b1055 0x8dc30e83f70f4a 0xfdc212409981aa 0x1f9434e461d861e) (w 0x20ae1f4835a8f53 0x230a52bc51914ad 0x17d434e47ef8fde 0x230c3f7862b0972))) (q (q (w 0x1f1a537c2830922 0x6e422e872f061e 0x263c1f7845f0d96 0x133c3b68509045e) (w 0x11c63b0847108e6 0x1db42388a570ea9 0x11ce11b89a088e3 0x13ba3aac8b5108d)) (q (w 0x87437244ef899e 0x1db6277876903fe 0x5545238a451179 0x1b923e3c1b9046e) (w 0x1bf40fb846f88de 0x196c22e872f0f8e 0x1da43b686cb099e 0x11c6238876109de))))) (q (q (q (q (w 0x11ba277c0470529 0x11be26784710402 0x13f2238c0cd01fd 0x10ba27ec3f90936) (w 0x196e18482a9058e 0xaa2365c23312b9 0xca421b46e580ca 0x33c06985368dfb)) (q (w 0x1d860aa81e88e5f 0x10b23b4c2c508fd 0xf04217476d8e32 0x8e4119857a8f8f) (w 0x263e2488452916b 0x114a522c8e50f31 0x12cc2274a57829e 0x29ce24888c314e3))) (q (q (w 0x22e253ac0d90a5d 0x9a41a748b982b6 0x29e6059852e94ef 0x12aa237c46f0ec9) (w 0x277a170c2e905c2 0x145438742e98822 0x25be1d5896e8ecb 0xf4e2ba85dd07a5)) (q (w 0x59a02fc05f02d5 0x8dc27f4575807a 0x59c0bd81688bbb 0x6c14e85b682f7) (w 0xeb41b7810105ca 0xd2c1a682c70f0a 0x2a4334429d8662 0x1b8417486ec93bf)))) (q (q (q (w 0x9fc51b4a7b8dd6 0xf3c51b4a7d84d2 0x254a53fc0af077e 0x7c0b54953802e) (w 0x99c158401f802e 0xec09680da9503 0x36e05886408077 0x14a2541c4890891)) (q (w 0x2a161a5834d058e 0x29f2540ca810691 0x143a53ec267050a 0x1a02543c11d05fe) (w 0xdc2ba4a898162 0xe401a8166806f 0x53201bc03706de 0x114a015c4490056))) (q (q (w 0x5360aa883709f6 0x15d614280570549 0x29fa545c15508a5 0x6e42564a7f8142) (w 0x5de2378176951b 0x90a03fc46f00fd 0x11bc427424388de 0x1e2378006909f)) (q (w 0x42006c46f0019 0x11bc386401188de 0x121623784848e1b 0x23424b1c46f12c5) (w 0x60c0a1446f88de 0x1c30a418382ca 0x2a3e0a9816491a3 0x1702548c2350af5)))))) (q (q (q (q (q (w 0x5bc2f04a938022 0x195c054867882df 0x198c05486828bc3 0x217406d8648952b) (w 0x4400688d090bb 0x2a5e058866891a3 0x12a254cc0b10cf9 0x442d24a9b8c16)) (q (w 0x12844274a9d800e 0x9340bb44a192ce 0x20c086811c92cf 0x12243ec408381c6) (w 0x289605b8a24953f 0x2a4e003800d1525 0x2a8610882190af5 0x1b82551c2230cd1))) (q (q (w 0xdba552c657015a 0x9344f54aa7850a 0x197405686e693d7 0x143c27289669553) (w 0x27ae4f5884e89cb 0x19e2553c0d9154d 0x48431a4aab8246 0x1bf61cf86fc8c6b)) (q (w 0x906123824102ed 0x1c008800d0025 0x1e0e3c1864a848f 0x2a7206dc0ad01b5) (w 0x14dc5404a9d801a 0x29fe05780a114fe 0x14da521c2691485 0x16da540c09f0156)))) (q (q (q (w 0x12cc3cc45b784aa 0xc044924aad8d3a 0x126624c84a8955f 0x3ae07880eb0e39) (w 0x3c633f80a90cbd 0x1ba23e6c7cd0f3d 0x21a42554ab188be 0x2ace16383d290d3)) (q (w 0xcc444583c50fa1 0x2ad623087328fa3 0x29ca55bc5110f89 0x175c29c85f70c5e) (w 0x7e40f986e89573 0x37c071871c83e7 0x38e441879681bf 0x10ba441c331069a))) (q (q (w 0xa7e06a89e1053e 0x23124e7c9cf13c1 0xcc4078865f01c6 0x3c444740e38cfe) (w 0x105c30d48c58cbe 0xfdc3d287849577 0x156429c829c957b 0xa762c585910f9e)) (q (w 0x275a55fc3fb14fd 0x23924ebc2e704fe 0xf1433f48e58922 0xac445c85369583) (w 0x14bc2dd477d8efa 0x2b0e2d186109173 0x176a30ec8ab0c39 0x18943cb48ab9496))))) (q (q (q (q (w 0xa2c0ad81ea9497 0x1e3c402877c958b 0xc1c14488a68efb 0xf0c44748a787ea) (w 0x11e623b8478958f 0x228a561cac304a1 0x20ea451caa700aa 0x1c02441c88314fa)) (q (w 0xa7a071c1ff01c6 0x1f3c2ad878f0bce 0x290a14fc5cf0b8e 0xfd414f83491146) (w 0xa7e06a83310ba2 0x35414e89171105 0x3c451883ab0cbe 0xcc4462429d8cbe))) (q (q (w 0xa7614e865f01aa 0x8dc3bb84dd041d 0x1d643ba829d045e 0xa760d88250841f) (w 0xa7a107c20f1569 0xcc42e883f1013e 0x267214fc65f01aa 0x20ec35f855b0536)) (q (w 0x354560829f01fe 0x38c1078ab50cbe 0x7cc1ce81ff0e02 0x38e558816303fa) (w 0x1412107c90b109d 0x175c29c85f70c5e 0xa241fe849b06d6 0x141620f8aba853f)))) (q (q (q (w 0x164c2fb8a4d03c9 0x1afe3cf85db0bae 0x220e1ec83e111a1 0x9fc3ed85d51089) (w 0x6c424c45d587fa 0x1f6e39782b08933 0x6ae08e81ab0a1d 0x1a02422c3fd1485)) (q (w 0x2c43e846818436 0x1e463c882a09147 0xef61e683bd0fd9 0x210618788410ef5) (w 0xa0c3bd84b305d9 0x12441fb82ed94de 0x242e18a842e918b 0x223a071c77f01c5))) (q (q (w 0x117c071499d81aa 0xa2c1448a3681c7 0x2ac61798a12949b 0x16c40a880190549) (w 0x172c10c82110b26 0x71c3fb834d0b9e 0xfec26c8a6e82a3 0x36406b81511486)) (q (w 0xa0c248829f0d7e 0x5020a8c2370662 0x22d20a0c1d90432 0x16c3ed47f78a6a) (w 0x16c415082a50616 0xcc4521834d0b96 0x86c55947db819e 0x22e2559c34d0696))))))))) (q (q (q (q (q (q (q (q (w 0xf6430d48b991fa 0x1efc474843907da 0xa2c4284abb8e66 0x1efc4744ac982b6) (w 0x186a474c7590e66 0x2a421f6c3ed080e 0x48c55d44078462 0x27d2548c7590cbe)) (q (w 0x23a41f649f589ba 0x48c39987bf1522 0x1a0a1f6c7590cbe 0x19f23dfc30f0ff2) (w 0xc2c1e948e99146 0x171c2d582a10692 0x2a461d0843c87a7 0x1e7a176c49105d9))) (q (q (w 0x3fa4fdc33113f6 0x34c14588c10aa2 0x2b2e22e86c09577 0xdaa564c0d91591) (w 0x1e4c3c78805029a 0x2b3622e8672829b 0x1c3a567c45d0ca1 0x2b4626e850905fa)) (q (w 0x284a569c8c50dcd 0x13c41f282bb075e 0x2a2a56ac4dd05aa 0x1c3c24783ef149e) (w 0x293e14184dd0a12 0x1e1256bc60b0ac9 0x22ac3cf47859156 0x22ae12a8a428f3f)))) (q (q (q (w 0x2b6636a86650db5 0x213a56dc4570945 0x2a7e387824d153e 0x29ca56ec63114e5) (w 0x171a539c8050f62 0x28f61a585cf147a 0x44003800d0b79 0x1416282893895bf)) (q (w 0x14f24b3c24512cd 0x34c422453d8506 0x29f4198836f06d6 0x21163bf86e886df) (w 0x1e3c01b4ae188ae 0x225a01bc0e50ae2 0x24fc45c40e58946 0x34c067855b0bce))) (q (q (w 0xd2c44785cf0f9e 0x117443748b98662 0x2b961da84f095c7 0x2b9e20b841f15bd) (w 0x22d2574c4171539 0x7ec3794aeb8af2 0x94449f87f695db 0x1fde2ad85a30372)) (q (w 0x1e1606980530f09 0x1472577c45d0e55 0x2bc622a84a9058a 0x40a571cae311d5) (w 0x86c33e4af380a6 0x1f3c57287ac95eb 0x1374572c77b0ba6 0x265257bc3310ee6))))) (q (q (q (q (w 0x1a643024af980ca 0x86428e46998662 0x210424983c1076e 0x2be4096833109ce) (w 0x1a6425684ab061e 0x1a6657b830f0372 0x293e527822f106d 0x164c52781fb0dfd)) (q (w 0x1dcc554877b0bb6 0xd1c3c84a4f8662 0xcc442082830ef6 0x1a6634c8a4f061e) (w 0x123c1178ac308a9 0xfbc3df8831130a 0x1a6457a81b9061e 0xc3c3fc86688d33))) (q (q (w 0x19e234cc6990d9a 0x2b4407247918436 0x13741988ae481cb 0x4fc06785868ff3) (w 0x86c0ec86410422 0x114c25d846b04b6 0x150440282190d3a 0x1eb43e185cf0b8e)) (q (w 0x86c336425b8506 0x164c12d81fb106e 0x1f7c1da87ad0b9e 0x20c44c2848f045e) (w 0x96e3c887f907de 0x20c21e9ca4307a5 0xe84208880d1562 0x2c442e86790b0f)))) (q (q (q (w 0x1a6444984dd04b6 0x1a6610d866884b7 0x11d4546425b84b6 0x228c462867c8d3b) (w 0x86457847c38662 0x1f7e0dc85cb0c16 0x2aca3fcc1fb0cad 0xbb41fe83fb0fbe)) (q (w 0x1d5c38887530922 0xcc412d84e70f86 0x1f6e06987da8f87 0x1ea4403480d87f6) (w 0x22aa235c46908d6 0x27ec43d80d3019e 0x1ea6141833100ca 0x1ea4527c21b0c81))) (q (q (w 0x11ac17683fd07f6 0x2a361988af50372 0xb9c24889a90fbd 0x4b427385c70f62) (w 0xfbc4f447df81f2 0x1f7c3d683b505da 0x1f0c54683a115ea 0x18723d6c25b0662)) (q (w 0x2a9230ec3310506 0x1f0e1988aa9118a 0xf4a3efc3311189 0x71c0a683d39592) (w 0xff41fd81fb0df2 0x11ac3ef828305da 0xcc43e18a990372 0x28c058825b09ce)))))) (q (q (q (q (q (w 0x1f0e3d680ad025a 0x5341fe83fb07a5 0x19b414182ed038e 0x7ec33e81b908d6) (w 0x4b43e1842110ba 0x1eb405680b10146 0x53612d84e70662 0x7ec32387db13f5)) (q (w 0xff41fd81510d76 0x1b24198828305da 0x96c0a686cd0d7a 0x14720a6c14d152e) (w 0x182c15084ad04ce 0x28e4516425b8b62 0xd1c1e083b70aea 0x11ae02b886087a7))) (q (q (w 0xfd41f88a4314fa 0x17b41e98349084a 0x182430787cf1042 0x28c18783310c0e) (w 0x21b43df875c8aeb 0x1eb6288851f09ce 0x1eb428f88e90ead 0x1ea43fc47bf829a)) (q (w 0x5441fe83fb0df2 0x1f7c388875305da 0x5463d6851f0662 0x16d42d5813d006d) (w 0xf4c24b851d0562 0x115425683c1076e 0x139c19885750c3a 0xc3c056812d0372)))) (q (q (q (w 0x251c0cc8806806f 0xde0dc83f7006e 0xc14173849711c5 0xb9e18582a08333) (w 0x54405880370cf1 0x53428f87ad0f7e 0x2c60d88aa0806f 0x147c36388a30cd1)) (q (w 0xdc0a685110da6 0x182c34e87bc806f 0xdac42085d7076a 0x53614c8623061e) (w 0x1b5430288051515 0x2614247824b08aa 0x188c0a683ef1062 0xc3c376829909ce))) (q (q (w 0x2b620a8c331029b 0x19221e9c29914f6 0x137427383d30b0e 0x54437086ed0a22) (w 0xdc35c86e70662 0x1b9a0a8cae115c6 0x21720a6c331029a 0x5440a686e10b0e)) (q (w 0x1ae437684dd0a22 0x5365718ae1006e 0x1a9a0a8c33115a5 0xf4e00b801f10aa) (w 0x10fc54883e10f4d 0x125e09183a10a3e 0xcc403287db0f3d 0x188c37386d70dc6))))) (q (q (q (q (w 0x1f9422a44ad8532 0x125c36a83011516 0x2174256457583f6 0xbb41fd85750c92) (w 0x54437086270c46 0x1ae40dc814d0332 0x2b8c14c80370dce 0x211401bcae10662)) (q (w 0x54613d8448829b 0x1652033c0670e39 0x104c41644ad805a 0x161e1bf8a548aeb) (w 0x1a6a2cac1270df9 0x1074386425984b2 0x95612a85288b57 0x11e2004c0090105))) (q (q (w 0x95c526408388ce 0x11e606c8ac484af 0x28ba0c8c1590321 0xc144eb4337866e) (w 0x96612c882e8a53 0x268a004c2bb0011 0xda30ec3311172 0x643be469b83ee)) (q (w 0x72c0b2816911fa 0x1f3c2c985710bce 0xd2c19b85cf0b8e 0x198a00cc1550662) (w 0x1c1447786650402 0x226219bc3310da6 0xfbc2a8870f0f26 0x1a9e1f78a9e8d3b)))) (q (q (q (w 0x5543cb869d1461 0x2b3c467851101aa 0xdc34d83371596 0x240a34ec0370402) (w 0x2a7a37ec28310f2 0x1bf437c870d8822 0x75440c868f0a22 0x1a3c19886648d1f)) (q (w 0x108422b8ad48d1f 0x195a37ec511068a 0x1bf410086450e1a 0xcde19b85110d1e) (w 0x20ec347c2010c8d 0x1a7419b86bb0506 0x2a6a19bc0370d36 0x1e4c3b0469d88ea))) (q (q (w 0x8dc06a87970aa2 0x12ec42f46fd919e 0x12444e189050c62 0x1bf410086508e23) (w 0x117401b83370d36 0x20343cf469b9596 0x1bfc294828305da 0x115c0fb839d0df6)) (q (w 0xcc433280650662 0x19940ea88188ccb 0xc2c02e8a368dfb 0x9444be859a8ec3) (w 0x235c1fd80d71156 0x6640aa84791362 0xcc432c865d0372 0x1bf422b8201046e))))))) (q (q (q (q (q (q (w 0x115c36646598cca 0x19640fb86ba8ccb 0x196434782831076 0xcde01b83370d36) (w 0xcda32cc0610209 0x1d8c071433788be 0x7c2347c14d066e 0x1f4433f44c5898a)) (q (w 0xcdc3ac83370eee 0x1bf64a886ce8d37 0xcc43bd479f8cbe 0x19c41b782a48f53) (w 0x1ea41fd80650506 0x15442ab878f0b62 0x1c6c3b186cf0f3e 0x197c22c87330eee))) (q (q (w 0x1a3c22d81f5066e 0x2a121b7c3370e02 0x1fdc49f81850b92 0x172624881b90ab6) (w 0x2a14011801b12ad 0x6e42e485cf069a 0xcc434285c9819e 0xdbc3b7871b0ec6)) (q (w 0x2ad436787850eee 0x1a1619b865f0532 0x124455d83310b91 0xb140c28aea8b93) (w 0x168422a84a904a2 0x3fc2ab85590c16 0xff40dc84910b92 0x2ad4367868507f6)))) (q (q (q (w 0x1ddc38d87630532 0xcdc32f836f0ede 0x17260a78a10858b 0x1ccc3bb833105d9) (w 0x115418589be8d0b 0x8cc11c84fb0302 0x255c30585a104a2 0x6e403285570ab2)) (q (w 0x1c6c3b186cf0dfa 0x1ddc3b1868501c6 0x1ccc32f836f0ede 0x1c040fa8337058a) (w 0x292a162c3370d1e 0x1dbc11b86cf0372 0xcdc32f877708b2 0xcdc3b180e3058a))) (q (q (w 0x5d40d0811886df 0x2240c381c30b2a 0x1c7403e808d0052 0x42c19480b9017e) (w 0xa6091839f00ee 0x6e403bc23713fd 0x236367876f0113 0xed400e89f3010d)) (q (w 0xd341a58a850036 0x166c2cf87cf0a8a 0x364014863f04a2 0x1c6c19880cb01ae) (w 0x1b3c3b781b90532 0x10da00ec123073e 0xed41e7860b155e 0x12440f48a3d0b1e))))) (q (q (q (q (w 0xff41fd801d02aa 0x1c6c198808d07de 0x1dbc091839f046e 0x116434d867f0d9e) (w 0x1a3c273836f08c2 0x7619b8777058a 0xa62e78a650b8d 0xd341a583bf1155)) (q (w 0xa7c0f5802901ae 0x19fc141815508f2 0x1d8c198845b0d9e 0x1ccc3bb82c5046e) (w 0x23619b876f003a 0x14dc2d882e70561 0x21ec1a6805d0b96 0x35c06c83691156))) (q (q (w 0x5541fd81eb0662 0x1d8c198828305da 0x66416282370e36 0x74399808d0372) (w 0xa9200ec3370eee 0x1b3a046c2a10ec2 0xcdc3b1801d01c6 0x42e22c876e803b)) (q (w 0x285a08cc3370e66 0x174c3e7834b076a 0x61e00e83310ef6 0x4640c383ef0941) (w 0x1dbc28984dd0d5e 0x1d6208cc337003a 0x1d8c30e82e91582 0x1a3c0fa865f0e36)))) (q (q (q (w 0x7438082e90eb2 0xcdc3678119066e 0x47e126811e830f 0x1d8c56081b90031) (w 0x46419b86cf0e36 0x46641985508033 0xc3c198883d0859 0x6600c81868343)) (q (w 0x61e28a86af0e19 0xcdc00e80190eb2 0x6619b876301c6 0x7614c81f715c5) (w 0x19b434180b51579 0x75405480ab073a 0x273c25d8850816b 0x15c40c141e981aa))) (q (q (w 0x60e2b085f110d6 0xfdc32e81b913fd 0x191c3258663046e 0x742f08463016a) (w 0x7614c801915c6 0x1e3c1db85e50ed9 0x7ae198836d0ba2 0x176c540855b1121)) (q (w 0x354198836d03d6 0x198c29e864a83d7 0x7dc05a86510c8e 0x6400e80370bc2) (w 0x96a05ac1fb003b 0xfc41b485eb08f6 0x10bc43585bb07ea 0x2bc1e2852f0342)))))) (q (q (q (q (q (w 0x139c04980d90d06 0x1c143b580f9025a 0x93636981b9061e 0xf142178a6d0bc9) (w 0x1dcc187824d0d06 0x936198873708ae 0x183c2f6888b0cd9 0x1bfc24881b90aca)) (q (w 0x554388425b8de6 0x96c29e82370e62 0xbb4366425b87ee 0xfdc22b825b0d82) (w 0x263a126c331049a 0x1664402828302aa 0x1d5c12dc1b904a2 0x1d7437c823708ae))) (q (q (w 0x2d4126872b0d8e 0x7600c801d08ba 0x174205ac0f10031 0x2841e288490076) (w 0xcc40ef867f015e 0xee07c83f70032 0x168c109896504a1 0x2bc44585350be2)) (q (w 0x1a4c04980d90cfe 0x2d401d8701046e 0x1b3c3ac877707ee 0x6400e87630e36) (w 0x19140548666803b 0x9363c180188077 0xb1601d85110d4d 0x2a433d81eb0cf9)))) (q (q (q (w 0x19740d087d283d7 0xe7412682c503d6 0x53400c845703ee 0x144454f41a1803a) (w 0x53410081a083d7 0x9364ef86468343 0x53410081a10032 0x942162c0b50343)) (q (w 0x87c2d182e7880e 0x14d42dd84290be2 0x137449542e98a5e 0x23f418681828653) (w 0x2bc0dc82e90a6a 0x1e22057c3c50142 0x364564828b0976 0x1c0433f8155015e))) (q (q (w 0xb14194876f03ea 0x6843b1871b0d9e 0x64198814d03aa 0x8042f0401d803a) (w 0x743ac8019029a 0x2be4388650803b 0x1e0a046c8ab0119 0x55447f40d983ee)) (q (w 0xcc406a845d015e 0x2afc34940af846e 0x60e0ef839d0662 0x2b3c22b825b0cb9) (w 0x2a541268237015e 0x80401b801901b2 0xec38640af806e 0xdc05782010a3e))))) (q (q (q (q (w 0x2d401bc01d0032 0x164c2fb893a8077 0x1dea057c5db0bae 0x11e401480af157e) (w 0x1c0411b8155053e 0xa0c3ec877703ea 0xcc457084810cfe 0x1b3c38d87630032)) (q (w 0xdc00e842107da 0x7205ac03b01f2 0x29fa06cc037030e 0xda4046418789b2) (w 0x60c0c3850107f6 0x1ec43e78821154e 0x16642cd859d0f1e 0x7d4380823704a2))) (q (q (w 0x1ddc0cc867f0142 0x1dbc0dc814d01b2 0x6419883ed016a 0x1c6c3b1801d0842) (w 0xec07c80370d9e 0x23653887988033 0x20143d8849102aa 0x8dc050c2510b32)) (q (w 0x1b3c0dc81f50e02 0x14843b785150eee 0xec0a6801d0032 0x7622f8019806e) (w 0x743b180e30031 0x7612081f08033 0x3fa01bc8750cb9 0xee19c80cf0f46)))) (q (q (q (w 0x2d621c82cb0f4d 0x3661ed83e31539 0x211a071c8690859 0x1e0407f414d876a) (w 0x19418789948307 0x4be097842c830f 0x2c645a80b104a1 0x66624382750891)) (q (w 0x6861ed83e30c35 0x19d212dc41711a1 0x87c2bd428b87be 0x8942bd429f8426) (w 0x5b45504217842e 0x1e0442340b18162 0x34008825c82db 0x89613c8275057e))) (q (q (w 0x1e2a162c0550a69 0x17c2142c055050a 0x2bca174c0870a8e 0x34c142433781a6) (w 0xdb61ef89d4850b 0x15b41b7c1d702d5 0xe7e0dc81030aae 0xe7a1dbc33d0449)) (q (w 0x15c41b7439f80ca 0x218c1b4842c86df 0xe7c1b785b50be2 0xe7e032830f0372) (w 0x20c21f6c9930205 0xf8c4684479883e 0x250a250c3db08f7 0x13ee161842d0a96)))))))) (q (q (q (q (q (q (q (w 0x1fb2010c02107a5 0x6f431b43d38792 0x127c23c45018372 0x91412581d28a8f) (w 0x9840638360848b 0xafc0088007001a 0xa9a2bdc487044a 0x12e44f245959152)) (q (w 0x12f42e8c85103ce 0xbf425841e983d2 0x175e0e48a268ba7 0x5540f4c0d503d1) (w 0x55414181e88bc3 0x187604b80c683d3 0x13c422284c31439 0x2872342c3df13b2))) (q (q (w 0xf7c112857b1436 0x1a3e15f82608af7 0x10ba342c3950d09 0x1a6e18486938792) (w 0x8d4353c1af04a1 0x24e433646fd853e 0x8e435347618d06 0x5de0df81768d4f)) (q (w 0xbb653784b505d9 0x1dae138839906b5 0x1cba349c30d0d25 0x164390472f80b2) (w 0x1ec43c7812e80b3 0x1c8629585a6825f 0xf523b6c4c70891 0xeec38c43d58792)))) (q (q (q (w 0xa7238cc42d0852 0x1e2614f8785846a 0x35c53a478b8af2 0x1e8e349878a8f3f) (w 0x11323d3c0d513cd 0x9821b3c4b906ce 0xa0c43347a9800e 0x1efe321829e8f5b)) (q (w 0x3fa358c3390d61 0x78422947c38f7e 0x2ab20f0c8051182 0x1f4624888050f62) (w 0x14d202fc1bb00bd 0x21e2321c643113a 0x25dc0f2439f873e 0x1e2a1b3c4bd06ce))) (q (q (w 0x1e944db478b8b42 0x2661fb80d50132 0x1e9636982370d75 0x15b42d085c91179) (w 0x17260dc85570ab2 0x1f6e19d83831025 0x1d8c0fb821b0dc5 0xd6a3efc6fb0cf6)) (q (w 0x9a43fa47e5844a 0x14544d347f7827e 0xaec171832c8ff3 0xb8e1ec88b1056e) (w 0x10e4404811513a5 0xcf4171480787b2 0x1e7419642e38e82 0x64403874c865b))))) (q (q (q (q (w 0x10e4092843505c6 0xaec19642e387b2 0x117426f83d9056e 0x10e4092843505c6) (w 0x4e426642b787b2 0x1340f842e3826e 0x1b7400c86de865b 0x12c617c84b08f3b)) (q (w 0x18f643e863d0d81 0x1cf63a480190e79 0xa52403c0190e99 0x27e2404c2ef001a) (w 0x100c15b480d8812 0x41400d834e9027 0x1f3c2f8855b0156 0x3bc12e482d8bce))) (q (q (w 0x5c07f40f781ee 0x102c3b240178206 0xb841d584008ecb 0x14921d5c42d085e) (w 0x20be27a84f309ba 0x20ce12f826106e9 0x1bd241dc3cb0025 0xbb241ec6f70032)) (q (w 0x27242b2484187ee 0x212614188b6908b 0x1e3c46087c106e1 0x106420988d08f83) (w 0x215622f868690a3 0x130c28389ad06f5 0x133c3d987af083a 0x2c002839106ca)))) (q (q (q (w 0x7ec2f744cf88ba 0x2c002800f0f67 0x5a4476845290bf 0x163c2b685f70c16) (w 0x6e42488155106e 0x185435b82370d56 0x80c2d2885f0402 0x115c007800b000a)) (q (w 0x3c22e85bd099e 0x1aba267c00b000a 0x117c357486188ae 0x17dc318808c90cf) (w 0x55441b858f0b26 0x217c11b88670b4a 0x2c10086150922 0x2184355800f000a))) (q (q (w 0xfbc46e485f8d5e 0x874359883110d3 0x16f41418453091e 0x16442fb853908ba) (w 0x133c34f88370b1e 0x80430a885f0b86 0x1400781550d5e 0x144407245398016)) (q (w 0x15dc3cf85d081cb 0x159c0b28227027e 0x5540e386a50d22 0x89e1418231046a) (w 0x114c24788690a19 0x20de141878f100a 0x20c3be83c70f71 0x1dec42c83f100ba)))))) (q (q (q (q (q (w 0x12cc25c86a3061e 0x114c22885190926 0x1e3c40288370396 0x16f414182270f26) (w 0x8c407286b308ba 0x6e429c822f046a 0x1a94348817302aa 0x133c34f88610d56)) (q (w 0x80430a885f0b86 0x1400786450d5e 0x89e35788550016 0x1eca228c1b90b49) (w 0x1400586af044e 0xb8a113c645001e 0xffa267c4dd0676 0x102c32645398b72))) (q (q (w 0x191619284368b73 0xafe2098419057d 0x47417d82ff0d69 0x28e0518a7885ff) (w 0x19360ad828708a5 0x1eaa35ac3910e39 0xbbc14a477d87de 0x1ece22e86ae8f57)) (q (w 0xda42a7c03d0a9d 0x22f400f88630126 0x15c44108103020a 0x38c30886090ab6) (w 0x169403281b908aa 0x1400786af08be 0x89c24786910016 0x1842049c6ab061e)))) (q (q (q (w 0x1940dc8455130e 0x89c187885506d3 0x219c34347b9891e 0x89c187849106d2) (w 0x20de561856486d3 0x6e4431872304a1 0x3c002871c8e47 0x114441b48558016)) (q (w 0x3c1b485ef03f2 0x24a1b4c00b000a 0x129435b88310f72 0xda2049c6af07de) (w 0x24e35780930922 0x129c159847502a1 0x4cc252848f0946 0x1414c81730272))) (q (q (w 0x20c416a82be8273 0x1dec2f184cf0272 0x1adc26e82e3065e 0x1e3c3d8860b1386) (w 0x24c21685e50bd6 0xc3c0058005001e 0x114412840938d5e 0x2c002800f03fe)) (q (w 0x17c42d1821d0d16 0x4e604986b30d5e 0x199a0a8c1e90b49 0x1acc09c88470796) (w 0x25642f740938126 0x1409b800f046e 0x4d611781350016 0x7dc0ff81510bdd))))) (q (q (q (q (w 0x1a2c0058005001e 0x394359821d044e 0x8bc42a88410d6e 0x4e60b984a50126) (w 0x1adc072821d0d65 0x1409c85e3026a 0x8bc42a800b001e 0x5460b984a50126)) (q (w 0x21540a881ff0d15 0x184432d83aa82e7 0x6e439285b50be2 0x1a440b985a500ca) (w 0x4d4113830f0d4a 0x3c00281390bc6 0x17ba049c0930016 0x544345809303ee))) (q (q (w 0x2c002800f10aa 0x1a2c4cb81dc8127 0x4e611d895c826b 0x54613384770f0d) (w 0x24e42a809311cd 0x7920b9c1b912ad 0xb3421c41ff9456 0xb8e2718a12857f)) (q (w 0x3c1b4c0c903b9 0x3e40998005026e 0x87430a43ab844e 0x2c00286b308a3) (w 0x4d21d5c3ab001e 0x2c09b821d0446 0x4d635983ab0266 0x4d41d5c51f0d09)))) (q (q (q (w 0x1852049c0930d46 0x3c00580050436 0x3e404983690cce 0x1409b800f044e) (w 0x3c002871d0266 0x3d450240938016 0x4d603285bc8267 0x200a09bc38906e9)) (q (w 0x101a113c38b01ce 0x4dc38e43698442 0x24c130825f0816 0xae422f861a899f) (w 0x169404982bd056a 0x284a2f1c2510372 0x16f4187842d07de 0xae4267860d071a))) (q (q (w 0x144425282bd056a 0x16842f684dd0126 0x7b40f285ee8cb7 0x71432d83790196) (w 0x98412f8263099a 0x16643c984dd0126 0x16920e2c71d0bc6 0x168c12881b908be)) (q (w 0xe342de88470be2 0x97c48c85c11076 0x714267860d04c2 0xad415e82b90c36) (w 0x27c16241c58126 0x156c20380ff0206 0x211c41685f10442 0xe341c185bd0b7e))))))) (q (q (q (q (q (q (w 0x133c30682530afe 0x32c15e82b50572 0xdf407386031066 0x24c130825f083a) (w 0x183441d871d038a 0xaf415a82b9099e 0x261438e41ed8126 0x10740f682c58b82)) (q (w 0x1aa20f6c1c5045e 0x7dc38e44cf839a 0xb1422881ed0bde 0x71620e81c5045e) (w 0x22f4081809f0a9d 0x24fc032818710c6 0x20840fc85a50372 0x17c42f4855b0ae2))) (q (q (w 0x16f42df830f085a 0xfbc1c683830c1a 0x3d41be83790faa 0x97c15e825303be) (w 0x24c13082b50572 0x4d4081418786ca 0xdf441980cb071a 0x16742aa807707de)) (q (w 0x98412f81b904a2 0x7142e182370126 0x1e6209ac1870bde 0x7fc2cc84b70f62) (w 0x175a0f6c23704a2 0x5c48b81e500aa 0x5e2aa858d0206 0x16742f487a3048d)))) (q (q (q (w 0x7b40da81b1002e 0xe341f983f90b7a 0xdf4419860d0196 0x94c2bf83ef026e) (w 0xad415c825f057a 0x170c11b809304c2 0x7960c385ef038a 0x18320f6c0cb002d)) (q (w 0x7b41bc83891086 0x7b42328ade83db 0x270c315862f0bda 0x79403b81b50362) (w 0x17bc11b81350b4a 0xaf4129857f030e 0x98415a82b904be 0x1c740e285c30126))) (q (q (w 0x4d61e6815080ef 0xad403b86b51451 0x54604982bd0572 0x98412f80e706f1) (w 0xae415a80771452 0x1de0a88093057a 0x54604f80ab0a69 0x163c2c985f715b9)) (q (w 0x7160328a48830f 0x1c720f2c40b026d 0xae415e8adf08ba 0x28a20f6c093056a) (w 0x17bc14185e10402 0x1d2422f85a503ee 0xaf415a82b900ee 0x91a0fcc1ed0126))))) (q (q (q (q (w 0x17040fc86150452 0xae403b87490032 0x7fe04982bd056a 0x287400982290b81) (w 0x24c130825d072a 0x7fc2df81f90c2a 0x1d2442085c28027 0xae4009860d00ee)) (q (w 0x7b404982bd056a 0x94e1cd882a848f 0x94c162c39f0c05 0x98412e84e70506) (w 0x1dc3a480130c1a 0x16fc22f85a503da 0xad40fc861503fe 0x7fe04982bd0572))) (q (q (w 0x5d40e981fb0589 0x1334141824501ca 0x91c0ff85c109ba 0x117c2d280130c1a) (w 0x98c25281f90c2a 0xae403b874904c2 0x7b404982bd056a 0x48c00440138e3a)) (q (w 0x10245044009881e 0x74e2018a0881cb 0xa7a0f6c0c106bd 0x5aa0fcc0cd0c86) (w 0xf1c21741ff9112 0x1941f642458612 0x94e0f488ee848f 0x59212ec1551141)))) (q (q (q (w 0x6e441b42618372 0x55414185d084c7 0x56c08c8102856b 0xbf41bd411980aa) (w 0x1944b9415b85f2 0xb1619f899e857b 0x1872136c2c104d9 0xbf619d86190b0e)) (q (w 0x10d21e3c40313a5 0x8921e6c31d0a46 0x9cc0f643ed882a 0x143422e89ac83db) (w 0x28543f581e503de 0x102c1c485190986 0x103e42e86d884e7 0x9240f7815b15b5))) (q (q (w 0x1464139850b0a0e 0x1a124c40b0712 0x256a139c963051a 0x9d41b14451812e) (w 0xf7c05a849686c7 0x2d6091839b0a3e 0x23421cdca630285 0xb8a232c325063e)) (q (w 0x2d43ce42e38576 0xdea05ac64f0dd6 0x10245058a910f56 0x121c27a44978742) (w 0x1336375888311a2 0x1bb431c806308e5 0x56c24b85b9024e 0x1b9c0dc86db0742)))))) (q (q (q (q (q (w 0x2d440984cd01ce 0x115c22e864f0dd6 0x7ec36a845f0d72 0x28ec40e40b58742) (w 0x1ae2093c49102aa 0x17d409383a188be 0x291c318862b0b26 0x1bb429186e7046e)) (q (w 0x2d428f86eb0a32 0x185205ac0f91032 0x1f1224bc0e901c2 0x20c420b841f08f6) (w 0x5540dc8845091e 0x11740fe86db0c46 0x1bac28880b50dc2 0x1b6c0f483a088f7))) (q (q (w 0xe8623d864908ba 0x89446883e306b5 0x14444c28ad10826 0x11ee19d83830dd6) (w 0x1b841bc827d0e45 0x1924102824903de 0x11ec4f8822f0d72 0x117c22e86e70db6)) (q (w 0x92619d838308ae 0x92436f83a111a5 0x12841258ad08493 0x2b4412d43a18a22) (w 0x27d42438243130a 0x92436a83a10f7a 0x1bac28884f70d16 0x96e288891c8493)))) (q (q (q (w 0x96a1d0c1b9138d 0x2604375425b8496 0x20c40d4884e88f7 0x121c2448851130a) (w 0x9243ce85110d16 0x10f20d4c47b0dd6 0x20040f84249822e 0x113c226814f04fa)) (q (w 0x2ae40c38a2088f7 0x2104373418782aa 0x23ac0d486ed08ae 0x1fb41338348899b) (w 0x1ec43cc895d096a 0x6c42f385e50f9e 0x24544e3842f036a 0xc3c24886ef07f2))) (q (q (w 0x115c3aa86e68a9f 0x19407c885d078a 0x19ac22f86b911d6 0x32c13e85948aff) (w 0xcec1c1818906ea 0x91c34b88268b1b 0x1b9c187858d07de 0xe0c19d88eb00ca)) (q (w 0x133436f845f0d72 0x15fe2bf86dd08ae 0x192424b80c10fb5 0x125e26686df0afe) (w 0xbdc25083ed06b5 0xe4419d84970312 0x1b7c375857f0c92 0xc3c1d04497899a))))) (q (q (q (q (w 0x1ae422b86e70c4e 0x23ac0d486ed08be 0x19ac24b86dd078a 0x125e30789288743) (w 0x12862c985f50d19 0x16ba207c3b5081d 0x10d42328639037a 0x1b9c17683ef056e)) (q (w 0x1e741ca83df08ae 0x23ac0d486ed0dbe 0x2d432486eb0a3e 0xbda0dec3a10dc2) (w 0x204c19d857b05fa 0xa6c18088de85fb 0x114c1f784550972 0x20145398611089e))) (q (q (w 0x15a42b385710f9e 0xe6a232c1b9117a 0x103c109821f04d2 0x1b8c335885d12ae) (w 0x24421cdc64900ca 0x41409d85570d3a 0x6040a1440f92ae 0x133406e81fe899b)) (q (w 0x54429685610a9a 0x6e41b2840f013e 0x37422284f481bb 0x3dc27685c881bb) (w 0x24fc055840f088a 0x54c1cd80dd002a 0x6e40ef846502ae 0x189c37386d7040a)))) (q (q (q (w 0x1ae403286ed08ae 0xbf436e864911d6 0x147c0de838908be 0x6a41d086e1016a) (w 0x212c00ac68b0dd6 0x37614a8136816b 0x130c50a89ad03c9 0x6a6205838901ef)) (q (w 0x18aa0dec41b07d9 0xbf627f86310942 0xa520c1c183085d 0xfa21cdc9ab140e) (w 0xa0445543a1859a 0x1e6c3c643e9850e 0x284a1f6c2f305de 0xcec1ba440f88ae))) (q (q (w 0x125411f44658706 0x20143d88a448943 0x9f422644cd8922 0x13b619784b906ea) (w 0x26ea2a6c40b0ff1 0x99c442407380e6 0xfe418184248af7 0x9f41f788268aff)) (q (w 0x97a2c6c37906ee 0x11945078189012e 0xd6c01783b28b4b 0xece4bd84fa805f) (w 0x9b6153826d0549 0x25fa152c5130905 0xcec1c189e30b4a 0x3ce07982928907)))))))))) (q (q (q (q (q (w 0x942149c3730a1d 0xb4c13d4373846e 0xfdc097402d805a 0xde415689b2825f) (w 0xac16d427b85ee 0xb4e31e81008057 0x132c13e8a5712b1 0xb6e07a837706f6)) (q (w 0xdc41b584b91449 0x11f21b5c8050f1e 0x9521b8c5330bfa 0x9561a6834b058e) (w 0x1aaa009c0130b89 0x9dc22440938126 0x51c0ee42c78296 0x11f607a86c486f3))) (q (q (w 0x16f632980190ca9 0x16fe36180190d89 0x1d022e0c1471505 0x30415c45c3900e) (w 0xcdc29740bb8176 0xf7430d45c580b2 0xd040e945c987ae 0xfb620c83ec83a7)) (q (w 0xdc217fc41f05fd 0x24c4f5437188ce 0xb4e07c82d28ba3 0x462059c0b30fed) (w 0x1c009411981a2 0x40c0688a808baf 0xc243e345e1820a 0x14dc54084708bc7)))) (q (q (q (w 0x17be2f0805b00aa 0xda64b2836904a1 0x168c19b879702a2 0xafc47943378ab6) (w 0x102421b42bf881a 0x285406e4603863e 0xdd4190829481bb 0x130c1598435142a)) (q (w 0x18560fd87748c1b 0xb3a30dc40d0905 0xb3e07c81d503be 0xfb454984e3081d) (w 0x146421c8a91059a 0x48c33083890816 0xfb421e461d8cc2 0x14341f682488c47))) (q (q (w 0xf741eb89ad1526 0x11940c48a0f0556 0x14641c486b30906 0x372155c0150816) (w 0x14641c4840f0986 0x189e22e80dd8816 0x274c1a081151431 0x102c21a83ed1526)) (q (w 0x103a08ac5190712 0x102c28c81e50986 0x37615980dc83cb 0x146406e84631425) (w 0x143206ec2b30816 0x1fac22e89ad022e 0x79406e84c3142a 0x102c28c83890566))))) (q (q (q (q (w 0x6241e383ea81bb 0x9cc09b41178712 0x143426184e30352 0x102c28c81ef0a16) (w 0xfac16782aa826f 0x45c09b87030c3a 0x189a08bc6b30816 0x10e208bc1170576)) (q (w 0x14641c48117022a 0xb3421e41158816 0x45406e81178872 0x3761c485190816) (w 0x1afa08ac45f0da1 0x1dea09bc23706ce 0xcc40aa8283015e 0x6a634086ea815f))) (q (q (w 0x201409341e58402 0x6e405041278f26 0x23c411b81150143 0x3740f4874e8557) (w 0x198408a82ab0ef2 0x5206ec5d903ca 0x7dc381401583ee 0x9b206ec1a901ba)) (q (w 0xf5c45841158e42 0x17c409741a9867a 0x952097c5510ab6 0x3743ba41e58036) (w 0x72c0f2816684ab 0x16143c9856d0b9a 0x1fd40ec85810b06 0xcc40e38ac902aa)))) (w 0x59e37586d11512 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(4,123708950913159),(6,119860593524871),(8,119860593524883),(9,131951194325124),(10,136901479596084),(11,69952773394358380187960934883754450966),(12,16979255381),(14,6752310066280509227158),(15,1333091880732368901),(16,34155733401252737667211269),(20,1535765960001511462),(21,584376010969011970168549965992),(22,116561655931021),(23,340319257460493890709275695937201821098118),(27,1080947480969519125),(29,423386195406520339),(36,972895731106242695),(44,1261030437598470149),(47,10920981420936351916049),(51,9150274191577006022788),(54,9150490364358582894632),(57,7785431311701242953865),(59,968354193227153521),(63,539804728798110070748749037703),(65,309519165997544756919495245870),(66,113260906021007),(68,572019281391706153),(70,115465624213973144688902182),(73,1966243),(74,12544200348019135275027),(76,572010484828921881),(80,572019279244222505),(81,14647097636781151133702),(87,28412966877258715729682473),(88,14906410433264648798261),(89,25692699261630871540932613),(90,16711581748),(91,196819158228999),(93,7859245309593845407878),(108,9335047913926496157736),(109,83568588398613),(110,138555177050236),(111,136349710737540),(113,4169459609949992255536),(114,8302007728900404797575),(117,136351724003460),(120,136349643087893),(121,999917328870793351),(123,5172635970095348047114424175747272),(133,16644644976),(134,67103426629303556386209934),(138,6652838345989826892325654798319620),(139,9445746397715736666272),(140,328793012723458055),(143,631416523462150734003139920014),(147,1860056472676130857),(149,1139534415213011092),(150,548888),(151,1265581320789745743),(152,138554573168781),(153,1148536114761842854),(154,114860497212371975625351241),(155,38387453484350490653679638),(156,1720444884026351671),(160,93098061247583763556368388),(161,1315079681447600132),(166,1585388572453380169),(168,14942245541958624911366),(173,1076479072627450006),(174,262460819745340580137078677510),(175,100067236446375),(176,95668787273862),(179,5111612929313823291938277972959268),(182,1265573624208392265),(183,1580821747216007212),(185,4169148828035968040968),(187,8892168410377017901201),(189,89471283784231328468238340),(193,3579082725447514112020),(195,38387564160311332075544598),(196,1121518367436087446),(200,1612459094592331823),(202,1396146124410445839),(203,1657386790648406055),(204,1139534964834541732),(206,128452426897000134244352014),(208,1139547059999383758),(212,123709756711113),(213,77078245453455433774923926),(222,122609976647877),(226,84627943648308485461057558),(233,1013430327178879111),(240,15237506048676554334263),(244,391853303446970393),(245,1148557009912316066),(246,7969952822025367265413),(249,12282306612),(252,46525129968649237669736376670609399814),(254,10268082216),(255,1771072098453726347272),(261,170428262178854),(262,1396149973305188390),(263,9445881516150320627874),(267,1819512527131099165),(274,119861063303365),(275,123709488152729),(278,37480611379034499618013212),(287,38085074311363111413989420),(288,105015642783906),(289,1148522920622260386),(290,1585335794821341257),(291,29319919473868719998050326),(292,77379554490087314971680919),(294,756688305986535445),(297,76775976591579045446361113),(298,16913277052),(299,32039855025575894636969988),(300,462804790350056340991316879557594156417028),(301,1148557009912258743),(302,1396146124611723286),(303,896305396087570564),(304,1333127614860410916),(305,4169459609948582821929),(309,1459208065542299652),(311,9335025395928628043977),(313,8043748802220925706402),(317,972895731106103433),(322,423386198627786759),(325,1139534415614607388),(329,77078245444445487419154622),(330,113263121064070),(331,117661570228358),(334,175929444253743),(335,222108462727197),(338,1148557009375371469),(344,15053020595190753755202),(346,3210062261838185570326),(347,9445872500154973249752),(348,932334193106534532),(350,10920801284648174125081),(351,9445746394417134674080),(353,193520556818509),(354,972894630655205523),(355,1062973770632175749),(356,126034501605920164077404172),(357,9445872495206566863053),(361,84632186827337429963423764),(362,140204713124045),(363,9335065929974743072916),(364,120960709206217),(365,108207052182773767941316718),(367,117111478493331),(368,1657386791655301168),(369,1153061708447334619),(371,14906410421715883917356),(372,13023761630398553096200),(373,7933005284632488460420),(374,572019281391968329),(379,972895731106570390),(382,4686022494354066038822),(383,9408807865323961450646),(404,17114833137),(405,8855446076609772716231),(406,7342659925882862485639),(411,71947000835528613681042549002807353369),(433,1013428677710028948),(436,122113314260292952188706857),(437,124832437984112001931460648),(438,1139534415078695060),(439,15975119085003753037832),(440,4575296993365510701100),(441,175930383720496),(444,99517749108884),(461,77077212341208417008468168),(462,1491011),(463,279803768539683866969412804633),(464,1135030266232520913),(465,119310501748822),(469,139104932864213),(470,1531276106215890964),(473,8032705751221024314995693410861085),(475,117112150016197),(476,563003285842878486),(478,2535563671855448907461402672087084),(483,1013430327178879126),(486,75264524615086170844102863),(489,17614238568165740544017971682778382365),(490,1382790498151249048521751127997607798269591556),(499,138553499295956),(500,32039855016567046115205138),(502,9445881502405955821775),(512,311992929939422362203222278210),(515,1819512527802261548),(533,1661881595122647120),(552,968391031363133587),(554,1657386792661942313),(562,1121518367436087494),(565,99136086609449551411879943),(567,1013429776953188487),(568,1261038133911388179),(569,571987392467378184),(572,1148557009912447183),(573,886430358055547203042895839330),(574,824251100919676968),(575,1639378441399271468),(577,9187478468785342161058),(578,77380587633869974691758242),(582,972895730435014803),(587,1927670940226666576),(588,1657394489444892719),(592,311995046149974543111295516716),(593,131957436039342),(598,13221855373),(600,77380144848943670346965168),(607,544758907138954726934582444164),(608,138004548583588),(610,1130507972356915350),(614,1860056472676253758),(615,9408979012556504359093),(624,140754468872379),(626,9408965508355497230498),(630,13208868674655000313939),(631,113263121064079),(637,8032705751221024315005589015511069),(638,1720444884831969359),(640,92368641335345),(642,9445881522749135487159),(654,37480722203628425615786028),(660,4685981949314176983048),(661,1751936540138848260),(662,1769950938648330244),(663,1787965337157812228),(664,3579091739243838603272),(665,1751958533056086060),(666,1823994134176776196),(667,1842008532686258180),(668,262472306053458114634320543810),(669,1878051627853185044),(670,4685909891719736254505),(671,3449175),(672,3547445),(673,1860056471401062438),(674,3481873),(675,1148557009912471759),(676,1747425245675167748),(677,1585336894333083677),(678,9408979020254092648654),(679,2576145826152753942299300759879742),(682,3449113),(684,3514649),(685,3547417),(687,3252517),(690,13577312605487772540976),(693,3449129),(694,3481897),(696,3547433),(697,1769972931565568044),(698,1148538315932745878),(699,1783483730447679532),(700,14942340130748496445506),(701,12544222866021097775177),(702,1842030525603495980),(703,12987079838376689000521),(707,1139534415213011077),(708,139104999932077),(710,534855084482396669308362629128),(713,3547447),(714,2951807853050911178760),(715,279249567927812104),(721,3547457),(722,75263823593770421912248452),(725,1148557009375387810),(726,2793801),(727,38387564128778437632663569),(728,3481929),(729,2941257),(731,32039854985043498058162180),(732,1148557009174143191),(733,119687567288493311217205314),(734,1139528367697231896),(735,1139528367697362984),(736,1139534963693494445),(737,139104865665236),(738,983009019209995691254937231378),(740,1117016417478811854),(744,77380661375799826956157078),(745,77380144848951916751347888),(746,38388006850642805812437047),(747,8855419053362740609158),(748,138555176222792),(750,1720444884832075831),(752,123622995615119366364012552),(753,1585320400853246025),(758,3514721),(759,123622995615123215393153049),(761,138553499295951),(762,3449191),(763,3481959),(764,900789752046420035),(765,1616862088905768998),(767,123314344747336099095494722),(769,68010194893611054184792209),(773,3481969),(774,633901168511330271976415224013),(777,1860053722890649650),(778,138550747275388),(779,2064437),(780,9335065929974743187604),(781,9187491979584224272546),(784,3416445),(785,633902377437149884406499500192),(786,18858098736),(794,88520953921552),(797,1657386792661884945),(801,1002816059322052934992117514246),(802,68010268698602297154076817),(806,1612349144637562887),(812,1261048029516038161),(818,136900472864808),(824,1540278906215669779),(836,27808503967451400672321556),(839,65894242622850078675615876),(841,1585329197751574557),(842,1585320401322975249),(844,11274723368),(845,1585320400316342301),(848,990909030104375444),(851,175930383654953),(852,1148557008368713906),(854,77380144799411771899814089),(856,1540282755445891091),(863,33248670142206433546395670),(869,210015244632123),(876,3394583752915957219336),(882,12101424440460393652249),(887,4685968444013859700798),(888,3394583752916225695752),(894,14906410421715883859997),(900,3579051193653321211912),(901,968389374981496855),(902,1153061709319774370),(903,1153061709319749822),(904,4685981953161326682150),(905,14647012062339038109700),(906,1720444883154198590),(908,1010265461698437987236542169117),(910,136349240836228),(914,130868544510761266101559304),(919,123615875086324775648419849),(926,9335034403677772824780),(938,34155733486834873408847880),(944,9445872498499262005276),(946,1148557008301646014),(948,1639378441399312428),(949,990909030104375449),(950,129756533653668),(957,1540282755446358089),(958,972895731105652807),(959,2031669),(960,2892057),(961,819738700769837077),(962,175929444196399),(964,14906410425567597223965),(965,8681151116851648422435048407883805),(966,9408812373322977894598),(967,3383639),(968,15033172021),(969,3383607),(970,2547993),(971,1261055728110739476),(972,1720444884832100414),(973,1153061708313116883),(975,14647106643980540108804),(976,7859209291242790887558),(977,58492522465415955934092620724577951773),(978,1144014372185038888),(979,10330568524685056909337),(980,65894242622850079749456006),(981,114912388505734),(982,12101455965657785245721),(983,1148536666665402521),(984,3383679),(985,1646755),(986,1013428127551529110),(987,968391031363379333),(989,1148557009912430812),(991,32038969397186930246066182),(992,124831036756731551350833174),(993,693278460969210140873755639814),(994,140754603188444),(996,4686022494356415168604),(997,210562987049040),(998,1616840100485341206),(999,3416405),(1000,15237582624165011726398),(1001,10201137176),(1003,990910129817165977),(1004,140754603188460),(1006,572017632124321840),(1007,876598),(1008,279253416688295958),(1009,571987392601653286),(1010,8117549295912521187534),(1011,139104395993308),(1012,140754468831411),(1014,262470492037476332793191841836),(1015,38387896287276902206029894),(1016,21476401200),(1017,1153060609002799309),(1021,972895731106521223),(1022,25703202864),(1023,3579082728199984545812),(1026,3383655),(1028,981899631423717575),(1029,140204712927445),(1030,77379554463065167384281233),(1031,572025879736598576),(1032,972894631594893460),(1033,9445872500154771898583),(1034,1121512861085368344),(1035,1121479873723269144),(1036,136892821962776),(1037,1121512865716142134),(1038,1396185707164614694),(1039,2031741),(1040,3449161),(1041,2892105),(1042,3579082725450735730696),(1043,3579091732649990471688),(1044,1153061709319880926),(1046,1589821251701121029),(1047,9335169525961855860956),(1048,1148557009912447198),(1050,1139534415213011140),(1051,4169459609948582821936),(1052,972895731307806868),(1054,1139528367697477686),(1055,1396185707164639270),(1056,572019281593294921),(1058,34156213124698791014170662),(1059,1585329197751697481),(1060,4169401061505099178006),(1062,954831846989602900),(1065,534855084371945943980223701127),(1067,24181209932205710035435528),(1068,34155733401264832295256072),(1069,238045945298952),(1073,99136086609449551411879961),(1074,767599902602380218662916603942),(1077,4169450602750603296816),(1079,13422362677),(1081,11363577184513824161817),(1082,1080925488924532757),(1083,2695449),(1084,34155733401264832295149588),(1086,756683907134595081),(1087,3579082725447514095624),(1088,2287643984011888607240),(1091,1134975282328608853),(1094,12214837302),(1095,3394583760612538630164),(1096,1261038134985170951),(1097,17046683701),(1098,2629913),(1099,1153061709319880894),(1101,1080925486777049109),(1103,14362001461),(1106,1148555359906676919),(1107,508960090045931542),(1109,262470492295739760873408970758),(1110,554660008236449400930075508872),(1111,990910679572709509),(1112,1013430876733325513),(1113,163279154610184),(1117,2693440830086247030804),(1118,10920801280799883444249),(1119,196819964026950),(1121,1720444884832100446),(1123,1139528917520589001),(1124,1535771458297954312),(1125,1013430327178879174),(1126,1117010917370028164),(1127,136901412061238),(1130,1720497661725851761),(1132,5192920848324896149784143857320140),(1133,38387490355314592152240172),(1136,140754468946161),(1138,1612358493842317382),(1145,9445746394417134698656),(1146,49183585942885490755646020050852397060),(1147,7969952822025031950489),(1148,968391031027835033),(1149,130303671771268),(1150,1585329197751640141),(1152,1657394489444892720),(1154,4685968444563615367206),(1155,1720444885033402430),(1156,16912924726),(1157,1585329197751697425),(1158,13422796872),(1159,16913072200),(1161,3023129),(1162,572010485097603134),(1163,1396149973036507155),(1165,1585336894333083733),(1167,1612342547366469673),(1168,65289669037080275546341511),(1169,136354408882380),(1170,7464233777429770583498205906436162),(1171,14094708658021262041135),(1174,1261048030589820950),(1175,1585335794821406800),(1176,972895730905170070),(1177,136353871487108),(1178,1720444884831576111),(1179,9150400304462475493524),(1182,4169401060404648001544),(1183,1261054627659587589),(1184,4686022496005682610256),(1186,9445872497403442266260),(1188,63473212927221098099327446318045315116),(1189,990910129817288852),(1190,12101424440460527869977),(1191,207993875794555024665588318212),(1192,1261048030589820948),(1193,1333088032240345093),(1194,1265537886321950728),(1195,1771072098453726330888),(1196,968378385771675814),(1197,118211795820692),(1198,1720444884026376251),(1199,76170591758970140204089492),(1200,990909029500231833),(1202,1819512527466668073),(1203,140200551743650),(1204,29319919527915765965029384),(1205,999917329072046230),(1206,1612342547366354951),(1207,1531276106215891012),(1208,13245091034087286947865),(1210,999917878961578119),(1212,122408425186410819356295234),(1213,119688342092277903713206338),(1215,1121517267924459668),(1217,1771072099553237975048),(1218,1148557009912316094),(1220,279803768797969800951595474952),(1221,1585335794821480533),(1222,1585335794821480477),(1224,999917328869679127),(1228,65289853509024612403519621),(1229,972895731106570441),(1230,27808503967456348474646548),(1232,279253416688295944),(1233,3579091739247865643028),(1234,131957436039359),(1235,9445881522748598763726),(1236,1720444884026613847),(1238,131405062922374),(1239,1589832798251614288),(1242,123709488275609),(1244,140754468946093),(1246,65289927305007556807803014),(1248,1612350795582922825),(1249,1720444884227964990),(1250,202866405638224),(1251,4169459609949858037808),(1253,972895731307823254),(1254,120411020517526),(1256,1008927827197329615),(1258,1013430876733251732),(1261,38387564128785036380258326),(1262,3579091739248268337174),(1264,12617964804669589348377),(1270,77380144799411771899830473),(1271,8302034753247350751377),(1272,140202162692249),(1274,1153061709319733421),(1275,2576128490155799620174094440783916),(1278,119311306506264),(1280,972894631594926228),(1281,175926021529617),(1284,999917878962176135),(1286,999917878962151559),(1287,1121518367436087431),(1289,9445881521099331322062),(1290,1130525566757953671),(1291,140204713058524),(1294,9335065929974743187652),(1295,1396185707164614678),(1297,1121515609998917656),(1305,999917328870719671),(1306,1261030437329993745),(1311,999917878961954963),(1312,116551789518869),(1315,1720444885033427006),(1319,10200981528),(1320,1477228511902638148),(1321,954875284611965077),(1324,13577375657531823169584),(1325,224857241853998),(1326,2576128492272046993798198600974340),(1327,2693503884329522348057),(1328,37782842978067640652152878),(1331,999917878962077849),(1332,10920801280799883427865),(1333,1860038328989589542),(1336,196820836663334),(1337,1860056472676450342),(1339,12544200348022356475909),(1347,77078245372382394145046678),(1349,1612349144436236329),(1351,1333091881135185956),(1354,1143997876692230165),(1358,981897982156013608),(1361,11275313192),(1362,8264952076524132671509),(1365,88520954478620),(1371,140204713124060),(1376,136345952165973),(1379,37782510914158511343714324),(1380,391858251249369095),(1382,16710696988),(1384,1153061709319626942),(1387,15680241429890661425200),(1395,1148540514217820232),(1396,9408843893572164190248),(1398,1121506268646277174),(1399,136904230830152),(1402,16107044917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611071,get4 s2611071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ac0e5c57b0b75 0xcc42b485670f9e 0x2cc06b852f04c2 0x1c7c3b38167056a) (w 0x71c56486d102aa 0xcc412a875b0dd6 0xa40e580ae8167 0x35c3cf8535080e)) (q (w 0x1c7c3b382b50506 0x71c56486d102aa 0x176419882550eb6 0x1b443ba813f027a) (w 0x1dd2014c6eb0166 0xa43b880af88ae 0x3541fb81868053 0x1cd422e87748167))) (q (q (w 0x165a06bc6d103d2 0x804330413d836e 0xa63ba802901ae 0x198401486150e05) (w 0x117439a8283073e 0x2bc3b886d10eea 0x1dd400a82550eb6 0x1cd200ac0290e06)) (q (w 0x117c3ba40299082 0x16ec38c4015802a 0x42978537015f 0x35e10087748003) (w 0x22aa09fc2550eb5 0xd3c1a58333066a 0x61e443874282cf 0x4120e5c0650a61)))) (q (q (q (w 0x5da0ecc0ff0e5e 0x1f3448f41778382 0x70615a84bb097a 0x7961e183310691) (w 0x956181827f104d 0x14ca136c3030859 0x62c47d427f846a 0xaa602d82a88317)) (q (w 0x1ba20bec17d0951 0xbec27740b5816a 0xad624880e28557 0x3960e980e50019) (w 0x1cc2167c8e51185 0x1d0a17dc45d08ae 0xb8a1a0c74f002a 0x6440ce43678826))) (q (q (w 0x8f40ca849d02b2 0x65617d876e8323 0xaba0cec41b1465 0x27b2026c04d0082) (w 0x35c330423d8806 0xe7e1e1884c85f7 0x472207c0250571 0x16b41a744e38096)) (q (w 0x14be10e877089df 0x14c628f83891025 0x2c229bc0dd0eb5 0x1ac42e240b192f2) (w 0x160e1928a9c8b03 0x161633a80190ced 0x16522d6c3d10de1 0x163406582470efa))))) (q (q (q (q (w 0x1636187824780ca 0x16ee0e880bd03b9 0x173619d838306b5 0x3400880770e79) (w 0x1de1f083df000e 0x19da30ac0e71261 0x11bc3d4461d8446 0x1a3a313c321062e)) (q (w 0x2a8c3684639800e 0x175e00685d68c7b 0x175a232c3ef08c9 0x3431c45d78022) (w 0xfc41dd89dc8c73 0xa7c06886428c93 0x5e0ef839d002e 0xe36360838d0d89))) (q (q (w 0x193e1f7822f1309 0xb5427883af0bad 0x59a32dc4dd0a22 0xf8c2eb46678f9e) (w 0xc842eb466b87b6 0x28d43c0890a8643 0x142c07b850c8d03 0x3de20583890a32)) (q (w 0x16e41f6824902b5 0x2362124c40b0a9a 0x284c28382b305e6 0x147c15b468585c6) (w 0xd0c0768376856f 0x11de23b89f68d17 0x9fa130c15504c1 0x86c05a42318462)))) (q (q (q (w 0x1b4a13fc6690402 0x1b341f7841105da 0xf6c017835c8d1b 0x39c323402f89be) (w 0xb8e20282e289bf 0x120a100c2010169 0x8942e64405837a 0x12d43e442258cd6)) (q (w 0x1e3417c88288d1f 0x9e441c42f98832 0x1a5e20f8ae88d23 0x185234ec41f150d) (w 0x214a1c7c28d071e 0xa0c1b5428d851a 0x185620483cc86d7 0x284a107c41d041d))) (q (q (w 0x191a351c7af0986 0x7dc05a46a583fa 0xaec209839a83ef 0x1aae20d8a9c8737) (w 0x2d20e8c1d10169 0x77405a40c38186 0x31e0ea80c683bb 0x2d205cc0b90169)) (q (w 0x2fc05a40bd817a 0x31606280b4817f 0x2d20edc1db0169 0x73405a41f583ea) (w 0x73e0e780b4839b 0x2d20a2c1450169 0x52c05a4147828e 0x8160ea82048297)))))) (q (q (q (q (q (w 0x2d2103c1d5040d 0x23e405a46af91ee 0x12fe25f80b48d63 0x2d2359c9370169) (w 0x258405a46b5928a 0x1ae63db80b48d6f 0x2d236ac7d70169 0x75455246d78f42)) (q (w 0xb1616280b48db7 0x2d2267c4cf0169 0x75401542c7858e 0x7561bc80b48057) (w 0x2d21bcc5c10169 0xbec05a40d781ae 0x2d62dd80b485f7 0x16ee0ac81b10fc5))) (q (q (w 0x922058c5a30161 0x14542e18765070e 0xdb622e877506da 0x170603489990e39) (w 0xdb61b6845d103d 0x1f9218bc3170641 0x1db2190c37f0676 0x314018835f0262)) (q (w 0xc6162871d0296 0x299a098c9510e65 0x256c39946dd883a 0xfc4e546df8e9a) (w 0x1ae438e8291055e 0xb343ba8229017a 0x1d343998381118e 0x1b7c3a6892306b2)))) (q (q (q (w 0x1e143e143598cfe 0x168c2ad810300aa 0x22ba081c8470be2 0x15542c040c18182) (w 0x16062cc859d0f1e 0x17c42a582c31291 0x15442ad812f0f62 0xea097c6a7043e)) (q (w 0x285c3b7403b813a 0x11d40cd84a8813b 0x94410984f30afa 0xed404e81b90e32) (w 0x1dd426e821f0852 0x182c2f88777131a 0x17142ab855b025e 0xec38d87630b02))) (q (q (w 0x2764d683748077 0xf5c00884510f69 0x103a097c2d907ba 0x9c440882af12ea) (w 0xc5c13984090676 0xf5c1c380930bae 0x116409782d907ba 0x4be22b87408127)) (q (w 0x20140f184bb123d 0x5600c80148337 0x29620f1c40b0c45 0x17ec53842738372) (w 0x17dc53842c3896e 0x20fc248858f05fa 0x8743a743d7846e 0x114644f8200881f))))) (q (q (q (q (w 0x16060aa823705f9 0x153a228c4510e99 0x11743bf458f846e 0x17dc0a581dc8bef) (w 0x132c14780bb04be 0x1ecc0398399055e 0x35a05dc27105be 0x117435b83e3103e)) (q (w 0xb7c05d833d0c72 0x97c1f1861684bf 0xb7c19e80bb0c72 0xa5c025801c8bf7) (w 0x17ec015848b040e 0x18e414b804d04be 0x1184157845d0176 0x131c265839904e2))) (q (q (w 0x1ecc039833b067a 0xeec1e9401d85be 0xfdc21584aa8057 0x1dbc31f81bb0922) (w 0x13622886cf0eb2 0xde402684e50eed 0xbc418083a1076a 0x18e418c82f30636)) (q (w 0x17dc35b82cd08ba 0xcec00e862708c2 0x1ecc26184c7067a 0x175a00ec2df04e2) (w 0x6a41ee846f1242 0x4c035876b04e2 0xe6400e81ed05be 0x2ee18d892080e7)))) (q (q (q (w 0xabc33583af0741 0x3a4148828d06f6 0x46a103c06b0732 0x175c1d783b10212) (w 0x2044177804b008e 0xe640f682df0026 0x11e00e876b059a 0x19ac084c2290ee9)) (q (w 0x5d408f411b8cfe 0x37c02788a502be 0xbd4026877709ba 0xc6c17885f305e6) (w 0x11c22e811b0576 0x1ac1da86af0602 0xb7c0098073040e 0x743b5839903da))) (q (q (w 0x46a023c46104e2 0x11c157845d051e 0x1abc16f801300d6 0x1dac1cc81ed04e2) (w 0x18e200ec459003a 0xcb2023c33f067a 0x2d4036404b8096 0x1363678075028a)) (q (w 0x44408782e91215 0x1514043404f862a 0x41434085570226 0x13e0dc8315009e) (w 0x34c2f686930001 0x5ac0ff80a50ade 0xd1405a813b02e6 0x6e432f87630e36))))))) (q (q (q (q (q (q (w 0x1c4034871d0122 0x144026804f0c7e 0x1dbc00e865f0cfe 0x9ea000c77f08b2) (w 0x256c1c0833b012e 0x25d2026c0010e9a 0x94026801306b2 0x1d344ad82d90702)) (q (w 0x622c82990002 0x3540aa895501f9 0x13e1118774809b 0x43ac867f07be) (w 0x2404125877680d7 0x280c23a859f0c16 0x7c40ed822f0892 0x73403588b1098e))) (q (q (w 0x18fc0dd804d0e02 0x4c034803f0082 0x26c01280c700da 0x7432f876f04e2) (w 0x24c3a6845900a2 0x203a012c0010eb2 0xfc02081f1045e 0x13611481dc807f)) (q (w 0x13a452389a908ed 0x18843d887010456 0x4c2b48567007e 0x13409d802700be) (w 0x1704248863f0376 0x135c23082ad0d9e 0x1ddc1da84cb05ba 0x275440885d70eea)))) (q (q (q (w 0x941b182d706da 0x197c38d876f04e2 0xe4c33f8763003a 0x1d3422c81a9062e) (w 0x9600087590126 0x19fc19f8a1d0211 0xe4c1388025058a 0x4a000c0010eb2)) (q (w 0x11644ad86b9017a 0x17241478030804b 0x6a418b82af07be 0xe4c000827108b2) (w 0x16842f887a2804f 0xfe027867e8063 0x1c72026c693015d 0x4a419f83510176))) (q (q (w 0x3ac26e84cf0d3a 0x1d641fb877712ce 0x2a3c2bb40518342 0x17c4109821f0ae2) (w 0x6e402884290076 0x1d3401f867f0412 0x51c22081db12b6 0x9c43d9813b0296)) (q (w 0x7432f84590ede 0x1d641da80010ec6 0x1acc23086cf004e 0x18fa028c01d08c2) (w 0xd54340871d0176 0x14404d80c5017a 0x4138803f0342 0x197c23086cf076a))))) (q (q (q (q (w 0x1dbc0138759003a 0x156c018402788b2 0x1e5c45386490ab2 0x1d8c38d870101aa) (w 0x240425040318cbe 0x84c41784750952 0x88c128821f0eea 0x155c2ac860b0b42)) (q (w 0x1dbc0dc84210ec6 0x50c10988f4807f 0x1460dc856f043e 0x158402885ed0099) (w 0x76406785c50a6a 0x1b3c01f805901fe 0xcc01881df03e6 0x31405e867f0e3a))) (q (q (w 0x197c3b1871b0136 0x9c16c874d003a 0x772018c4590ede 0x88c3ba882f088e) (w 0xc435084cb0842 0xc633f8459004e 0x11240238487009d 0x76c36b828f0cfe)) (q (w 0x22c44ea82af098e 0x1d641c981a9062e 0x9c43d980270062 0x7aa000c00108b2) (w 0x1a92013c6cf0d0e 0x9c36980990436 0x86c0fb40278d76 0x261416a86968063)))) (q (q (q (w 0x27ba01fc24b0d9e 0x1aaa026c6370602 0xbc1ba404f882a 0x266c3fd804f0bae) (w 0xcec343846304de 0x1f92017c6cf0706 0xcec20a841b01b2 0x1992027c6cf0706)) (q (w 0x1aec36386690206 0x137c07a83b507be 0x13c1bb84830196 0x1a1c364802f0d82) (w 0x1b3c1c1833b0d7a 0x13e17c8224805f 0x1962017c02f0c79 0x99404d82a310ee))) (q (q (w 0x11c141835b06ba 0x1b04323863710fa 0x48c09283010646 0xf3421c84350d5a) (w 0x148c1ca802f0d8a 0x20c436940478d9e 0x2a7436085af05e6 0xc5c28086470c6e)) (q (w 0x1b3409181250596 0xadc0238439086a 0x2a8c06e851f07be 0x1b3c1ca802f0d8a) (w 0x18f401f8026808f 0x11c363802f0d8a 0x26401886ba807f 0xc6367802f0d8a)))))) (q (q (q (q (q (w 0xc4028c1fb0c8d 0x1b4c02386c70d9e 0x9c3624031807e 0x11c363802f0c7a) (w 0x1b3a013c6690062 0xf8c34b403188ba 0xeac363403f804e 0xc436086d31082)) (q (w 0xbe367802f0d8a 0xfc3dd84870d2d 0x199401386cf005e 0x115c36740278d9e) (w 0x9e013863c805f 0x1b1c18781b501c5 0xf41c4838d02ba 0x201453982cf08f6))) (q (q (w 0x12cc36586cf0d92 0x8dc11c822f1186 0x124428187a501ea 0x7da01fc6c509ee) (w 0x13dc28187a50d32 0x65a023c6cf0922 0xe340ae86c7061e 0x113423d803d0712)) (q (w 0x1b2425984db14e2 0x1660ef86c50922 0x13140b084d10091 0x11d427984f50986) (w 0xd32024c18d0932 0x2b443981410046 0x12e425d85770abe 0x1b2423d805100bf)))) (q (q (q (w 0x9c36180150d8a 0xc3c4a0406983ee 0x1b3c1c4838d0d8e 0x844034406b8d8a) (w 0x7dc02c804900d6 0x150436286cf0922 0x17d431487cf0c62 0x11c316860b0c56)) (q (w 0x9c36180150da2 0x5423e40499546 0x57202cc0270d86 0xf6482844d007a) (w 0x1504367805f03ed 0xf431487cf0c62 0x11c31585f503be 0x9c36186c90922))) (q (q (w 0x7da01ec6cf00a2 0xf2028c6cf0422 0x1241178051053a 0x11c31885a300b2) (w 0x614254403d9546 0x124401e8049836a 0xf6023862d0c16 0x19a2028c27f0c8d)) (q (w 0x1b2422e86c1002e 0x245c024855b0c56 0x1c440ac80510b26 0x18b430584f70f4a) (w 0xf435d84910d9e 0x1b3c33280470c62 0xbe01786cc802f 0x1b4c3678ab70c79))))) (q (q (q (q (w 0x1b3a00bc017007b 0xb4047405184fe 0x15f42ff858e805b 0x9c36186bd0d92) (w 0x6d41284059830a 0x177425a857b0fda 0x18142d187cf0f62 0x16425386110c0e)) (q (w 0x1af436486bb0f4a 0x124427b80270d86 0x8640fb4059861e 0x17c2f187ec80bf) (w 0x1b24253860f0bda 0x9c361830f0d7a 0x153c12789c680bf 0x1af4364857d0bfe))) (q (q (w 0x9c361830f0922 0x164248805f030a 0xfcc1fc86cf00b3 0x232c0e9829480bf) (w 0xb6c3d240698712 0x2014266806b845e 0x1912036c49109ee 0x181431d8637024a)) (q (w 0xb940348a9d00da 0x124414c83ef05ba 0x180c2c1406d8712 0xffc09283a9086e) (w 0x177c363836507de 0x129c31b817f0ae6 0xe24364863b0956 0x147c27840718d8e)))) (q (q (q (w 0x291c27f86d109aa 0x1ac30287b10922 0x124427b8605100a 0x134038406b8712) (w 0xe24036806b0c76 0xfbc02f86c70d9e 0x18f202fc491002e 0x1c621a806d8a3e)) (q (w 0xc9418f80691539 0xe2431d863700e2 0x2574316860b0d9e 0x1c611984910532) (w 0x182c2f685e31249 0x139c365862d0c5e 0xc3c1f983f90c7a 0x1b0c35e80710d8e))) (q (q (w 0x1c624883ef004e 0x124411c81b1106d 0x18ec02684aa80e7 0x1b3c1c4806b0362) (w 0x1cc363849107de 0x5e00b807100be 0xdd421a860d1011 0x5c017404d8986)) (q (w 0x24d40c78a70802f 0x17e1868978805f 0xf400b80310d81 0xf62df863c802f) (w 0x5200bc027002e 0x78c54e406b8446 0xe2428c8367022e 0xb4c489863a80e3)))))))) (q (q (q (q (q (q (q (w 0xdec40680cb0c6e 0x12443608809153a 0x10f436680710da6 0x1a2038c389022e) (w 0x1b403840698576 0x115c013803d00d2 0x1b0c0288647049a 0x1a34362403d804e)) (q (w 0x412028c457081a 0x934030863b1226 0x49409186370c8e 0x18624880270d86) (w 0x184369824901ed 0x10cc3608aa30da2 0x1aea030c6cd0862 0x7dc323824d0d12))) (q (q (w 0x1b1400a822904fe 0xed401386c300c2 0xf422b86690d82 0x1b3c360801700a2) (w 0xd0c077837c807b 0x5c27383e680a3 0x269a030c027007a 0xd9c1f282b3083a)) (q (w 0x19942888027094a 0x1b14368803d002e 0x9c3618061002a 0x1cc02c406d8d9e) (w 0x11c24883f30d96 0x1b042f287b10d9e 0x1660518166808f 0x11c3d883f9007d)))) (q (q (q (w 0xed436688470bca 0x18400a86c1002e 0x1b436980270d86 0x1b3c22b803d0d8e) (w 0x2ac2db40178062 0x9e1a4834b0582 0x124425a88d509d9 0xcc4054899c8063)) (q (w 0x2ada01ec01507a2 0x14441b389a713a2 0x11e1ec8076807f 0x1c9a030c3e10fe5) (w 0x36c329406d83d2 0x4dc17640719482 0x1982039c0d50922 0x1ec40464075843a))) (q (q (w 0x5a03bc491100a 0x18c09e408783e6 0x7bc3cd8376811b 0x23e28c83890816) (w 0x23c0f7815b1349 0x344295408f8712 0xe7c0c34091819a 0x1d3417687768127)) (q (w 0x26625e888e812f 0x6e403b859906e5 0xaf203bc2370e96 0xeca051c0651166) (w 0x3fc34d805b0e26 0x2be2ac85ed020a 0x5a05dc145002d 0x2c430840cf88b6))))) (q (q (q (q (w 0x2c60dc845501c6 0x155a069c68f1345 0x22ec082844b15ae 0x3660dc806510f2) (w 0x1c3206dc89f03ed 0x1dc3a885110d3e 0x1bdc00b845702aa 0x193c4c440df81b6)) (q (w 0x38e187806514be 0x114432a845d0e52 0x55403b87510372 0x1d1c06d86f7002e) (w 0x1de22b874b01be 0x261206dc1b901c5 0x37e2888ad10cb6 0x1d3403bc45f00ed))) (q (q (w 0x384074871c81c7 0x3ae0f2801481d3 0x215a077c45f002d 0x38424640fd82aa) (w 0x1a9c52d40e18722 0x186290806081ff 0x40e20984190bad 0x1c72084c4c109e5)) (q (w 0xd7a009c01308ae 0xc9c18b40c7818e 0x3e00780128227 0x283208bc51905c5) (w 0x1454386411b8836 0x4de1fa8254823f 0xba09ec5d50029 0x80c00b402f8326)))) (q (q (q (w 0x5e23080168283 0x8220a1c16302c1 0x58c0e1414582c6 0x1e60b1807882bb) (w 0x25aa0afc1630409 0xb0412b4161883a 0x17c407589e1125e 0x27c05585cf0bb6)) (q (w 0xcc410a8ac7066e 0x1782075c0d50772 0x18520b1c2350c4a 0x103439c41738712) (w 0x1f603e814282eb 0x5ac0ab80230229 0x14fc2b58671117a 0x20843d680650506))) (q (q (w 0x45604387008047 0x5ae1f7827d059d 0x39c509815b0a0d 0x6e44d0417f883a) (w 0x7ec37c418780ca 0x13e19d804e831b 0x247c24784bb10c9 0x5543c988051516)) (q (w 0x64e13c86b0831f 0x184a0cbc9bd1395 0x68640287b10062 0x4720d4c27d08c9) (w 0x1f820d8c37b0556 0x1ff427f41b58372 0x65e19d81968377 0x1d5a0e1c7910401)))))) (q (q (q (q (q (w 0x74e0aa83d708ae 0x12ac0ecc30b0a39 0x6320edc4911202 0x70c3ac41d383a6) (w 0x2594203820c8387 0x127448341e58366 0x5541eb41ed8472 0x7ce17784b083df)) (q (w 0x3a0ffc5d306f9 0x7fa002c0050016 0x44009400b83e6 0xf64003c007001a) (w 0x3e3e2800d87c2 0x122c0a482770981 0x5260f487028023 0x6aa03ec08100f9))) (q (q (w 0x272040c41d0496 0x142c28684c3142a 0x6ae20b8006813b 0x1a0f9c1c30cad) (w 0x145400741ff8646 0x80e143846a801f 0x474262807d0109 0x1f607a808105fe)) (q (w 0xdec261827d031d 0x92c03e408186ee 0x7c40d3814280fb 0x50a042c04b0a1e) (w 0x78c2a641a5834a 0x1da425441e38a2a 0x143c24785fd08aa 0x94410f822f0462)))) (q (q (q (w 0xd1c37242058372 0x81e187884701b2 0x3a00fc01f14ed 0x5ea007c5b902b6) (w 0x254c04880fb0aba 0x11602281a48123 0x22aa07dc2310a91 0x544238415b80ae)) (q (w 0x5460ef839d0a6a 0x1a0bdc1e505cd 0x3b400941a587b6 0xaac271829481db) (w 0x7e60fc87c28413 0x63e12e8991031d 0xcec1c280c31401 0x11a42ee87de841b))) (q (q (w 0x3fc158421188da 0xa9a07fc3f30612 0x1bba0adc2a102b6 0x8661fc83030936) (w 0x1732112c0ef0efd 0xed4002822b880a 0x8ce1b785f08463 0x8d60dc830f0569)) (q (w 0x8c4124c21b0ce9 0xc3c05842318efe 0x1a0c56683c10922 0x19bc33d867d156e) (w 0x8c41a283c50126 0x24e3bf8225076a 0x24c058c4570efd 0x148c11e80688127))))) (q (q (q (q (w 0x284a0ffc1ff0463 0x10d408983ed009a 0x8f628c81170816 0x10d4089804d09e1) (w 0x1f620e807c809b 0x44e18f8325000d 0x13211ec3890479 0x184003417582ea)) (q (w 0x13c2126c53102e6 0x103407a83770986 0x14dc0af851f0712 0x7fa127c791076a) (w 0x102c11e8435079a 0x93a0ffc3890a32 0x8f604980ef043a 0x8ae002822b0e75))) (q (q (w 0x93e33e81ef0cd9 0x1c191840d0869 0xe440b985230462 0x1430d873e84ab) (w 0x7ec4da86f484af 0x8ac12a825703de 0x95430d874484ab 0x504002822b03fe)) (q (w 0x9560f7818c8457 0x2adc07781d30eb9 0xed433c83d10a6e 0xf44555843e83a7) (w 0x93400385370646 0xed40b985230462 0x1320b9c1d30722 0xe4428f8531081a)))) (q (q (q (w 0xf440fd824e8463 0x74c1da82310a6e 0x8c429b417382e6 0x7fc0b9868307a2) (w 0x8ac07783b503a6 0x24e04983b5047a 0x5ce12888950261 0x13f2049c0930efd)) (q (w 0xc820e9c3030f96 0xaa2115c4030812 0xa041ff423184d2 0x3a607482f6847b) (w 0xfa2126c0170e65 0x1c22127c3350666 0x8c202dc26900b6 0x7c2118c26909de))) (q (q (w 0xaac51984cb008a 0x1ed41e38006808b 0x1412141f1870e 0x95e00282b88487) (w 0x90212ec0050909 0x1408f4241800a 0x7ae00281ea823f 0x259a12fc0050b49)) (q (w 0x140bb426f800a 0x83e002820e82ef 0xbaa138c005097d 0x142d54277800a) (w 0x273433587e4800b 0x47213dc33b05ee 0xdbc333411d808a 0x17c42f382870502))))))) (q (q (q (q (q (q (w 0xc440db8695104a 0x270449241b780c6 0xd2c25c83330922 0x17ac3e788050c16) (w 0x10bc13385e70bca 0x2bd418785f90ffe 0x1e44038824910de 0x194c03887548493)) (q (w 0x194c39f872700ca 0x926273824880e3 0x5a208ec0f50239 0x3fa017c153005e) (w 0x72c0828303112a 0xcd41438a5c81ff 0x17c41a5894d084e 0x155c2ad87cf0b62))) (q (q (w 0x1b6408282670aa6 0x25b20e5c23100ca 0x20141a581670972 0x154c2a883030f9e) (w 0x1b6408281cb0536 0x23241a741cb80ca 0x201445f834a8463 0xa6c2a985510f9e)) (q (w 0x253213fc6d9020a 0x1f3c2d8834b049e 0x19411885530aae 0x2dc2d9815a8463) (w 0x59c25c8333050e 0x114a04ac34b012a 0x59c14d815712e2 0x9ba05bc305069e)))) (q (q (q (w 0x107401f41578912 0x3640dc823282b7 0x8ce032873f108e 0x123c3ef827f0461) (w 0xb540818829031e 0x1f3c3c9834b065e 0x137408285530aa2 0x63e05680650a22)) (q (w 0x1fc444b42338466 0x271c2f8848f0b46 0xa6c48f424f885e 0x5b43af86ff0462) (w 0x1f3c402834b0972 0x41436c85530aa2 0x134c3bf416d80ca 0x218c0d48424850f))) (q (q (w 0x155c2ad85b10be2 0x46c12b41a9861e 0x25fc33581bd0d16 0x40404d869106be) (w 0x1940d4827b0196 0x19443f42578676 0x1c603880ad061e 0x1444027425784ae)) (q (w 0x19407f8246809f 0x1dcc19d875f0e2e 0xe6c02740ff9136 0x72a07fc0ff048f) (w 0x72e056875f0e2e 0x1cfc0e582330ee5 0x109207fc25701fe 0x9f41f788631046))))) (q (q (q (q (w 0x72e18789cb0312 0x25a41f78a0f01d9 0x26c348835f04ca 0x6a40e580cb0202) (w 0x1c419d830f00ca 0x9ea038c0ff0a5e 0x19740f7864b01ea 0x3b4123866281db)) (q (w 0x3b6038807500e2 0x3b607684210491 0x3b4331825b02bd 0x894038807500e2) (w 0x21bc143877f0126 0x1d610e873480e3 0x65c00181bd018d 0x1be407a8189091a))) (q (q (w 0xcec3ab875d03de 0xf7c115825e818f 0x31c30c80ed8b0e 0x87429b40c78676) (w 0x1a063c0c701ff 0x1e204822b07ba 0x1dfc0388287018d 0x8a429b40c7844a)) (q (w 0x19442d85ce8203 0x11540d08604832f 0x2dc25e84b50972 0x12440dc81970696) (w 0x1b6c3a9875d0eae 0x77c0af40b78e76 0xd941458174832f 0x1f3c04a41758a3e)))) (q (q (q (w 0x11c30381c505ba 0x9fc02684550462 0x86c0ba840d00ca 0x65c24887df0a3e) (w 0x2b40538174808f 0x224c3bf8093008e 0x31c05b806915ea 0x24c1438071044a)) (q (w 0x1dfc03880ff0efe 0x1cea023c86f149e 0x195c1cd804f031e 0xa1c3bf809301fe) (w 0x136023822500e2 0x146404e808f02bd 0x134395404f8816 0x1c41128047009e))) (q (q (w 0x224a023c77f050e 0x5ac0c4404d83de 0x39c40287b11396 0xe4438282730c0a) (w 0x25ea027c04d03f6 0x10942bf857b00b2 0x20842f680310406 0x183c3e788050f62)) (q (w 0x9cc30386050c12 0x206c10d8683061e 0xe44027804d0fbe 0x1d72018c0f9025a) (w 0x2022018c03104aa 0x48c11388f3057e 0x13e1c8851f009b 0x13a02cc21d01b9)))))) (q (q (q (q (q (w 0x894018805900d2 0x2bd4049877f008e 0x1374288817e8063 0x59c3a1404f8722) (w 0x5a410e81d700ae 0x171c234849304c2 0x9f404088450ace 0x6e407386dd083a)) (q (w 0x8743ad405782aa 0xe4402789f100ae 0x18d403e866c80af 0x206c3ef81b70436) (w 0x15c0c6805713e2 0x78c083800e80af 0x3e1c8805700b2 0xc4007804f0a5d))) (q (q (w 0x8943bf80470126 0x1cdc0f78aec801f 0x144403a40318e62 0xe443d784c302fe) (w 0x11c112800f0062 0xb6a007c5f70efe 0x124440287b111aa 0x1dfc22b800e8063)) (q (w 0xa241fe87ee801f 0x13e4058758808f 0x15e28982a50a09 0x19a02cc283104d) (w 0xa0c07e406780de 0x1a0c420867280df 0x8a433b40718cfa 0x23e10d807080eb)))) (q (q (q (w 0x3c03a822900e1 0x1d4014877080eb 0x3ba014c00f081e 0xa0c1e5893d00ca) (w 0x198c3b987370ef2 0x3c20780710052 0x23c03b40298efe 0x1c63c8877f001e)) (q (w 0x40433c40298052 0xa63bf80710052 0x70c007808f08a1 0x2b4433540298052) (w 0x1f12038c24b0f8a 0x2ada03ac41f0cd6 0x14443e085e5029a 0x1d82047c28309ba))) (q (q (w 0x13dc04780d500ea 0x190433e85850a22 0x86c3bf800f00ee 0x15e410b40758052) (w 0x17c40f3869302b2 0x156c32488a70f26 0x71c3d380d50aa2 0x23c03886f2811f)) (q (w 0x1cc432886730e4e 0x144403a87070e5a 0x3c03b80190052 0x11e433540198efe) (w 0x9bc42289f5091e 0x50406f81b902aa 0x161433e866d0506 0x144400c81fb0436))))) (q (q (q (q (w 0x1dfc00780770052 0x3ba00cc79110de 0x6430b402983d2 0x114432a40198bee) (w 0x1ec40f08a4680e3 0xeac2c240758922 0x1dfc00784210a6e 0x3e10e821b0032)) (q (w 0x14b200cc0770e9d 0x158c52883390036 0x1e3c1b588210ef6 0x10b401a85e50bd2) (w 0x21241878283104e 0x74a00dc84901aa 0x2c4007403587f2 0x1f1424f81a4801f))) (q (q (w 0x6aa03bc2a51062 0x145c15280770a8e 0x133426c823c80ef 0x12443d882370bba) (w 0x24e071874e811f 0x152c4bc826d0af1 0xf8c0d240958d36 0x2b61208958814f)) (q (w 0x7c2058c2f7014d 0x204c02640b781ea 0xb5c1db8618809b 0x37604a829e818f) (w 0x3a406fc00f0401 0xcec36a8193014e 0x38e00780d7070a 0x3041388009018d)))) (q (q (q (w 0x30600781fc8013 0x31e00782010e65 0x3a6060801d0a7a 0x1c0207ec00f03e9) (w 0x3c06f80e903ea 0x37c194877681d3 0x84c01540e981d2 0x20ba015c86b043e)) (q (w 0x3ec13040ff8842 0x15c4128821f0203 0xed421785f10b46 0x19fc015847501fe) (w 0x211402e8493092a 0x4b4141815500de 0xc3c0dc876301f2 0x1dbc00e87330182))) (q (q (w 0x3c0fa870101d2 0x76007820108a2 0x70c1cb83df0011 0x38c00780c3003a) (w 0x1fea004c00f01ae 0x3c19d80250702 0x96185847e803b 0x22b2015c00f010d)) (q (w 0x1e40a1819f095a 0x474022804b0f56 0xcec13c81bd1466 0x734056824101ea) (w 0x6f4504404b801e 0x314009833b06ae 0x46a02ec00f017a 0x31400980a706aa))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2043c00f017a 0x198419d84570b1a 0x117439a85370012 0x30e3ba838301de) (w 0x35e00480ef0cbd 0x38e07780cf0edd 0x24cc074c0c50d21 0x211a07fc00f04f6)) (q (w 0x1fa41da8475135e 0x3c18781dd0d6a 0x2bc24b8108820f 0x41c04d805d010e) (w 0x19fc3b18491061e 0x129421084f70a4a 0x74399870101c6 0xac1ce80d701de))) (q (q (w 0x35e00780c30176 0x41e38781570fb1 0x4b627584451295 0x4b42248353105d) (w 0x66408180ff020e 0x129421081dd0992 0x3c07780e30176 0x128c0d188ac820f)) (q (w 0xaac021832b0412 0x121c0c5826f0526 0x3cc084858902c2 0x3fc02e80871266) (w 0x41c062871d083a 0x2ec19d8009016a 0x1ddc26e84a50842 0x3bc06180e301ae)))) (q (q (q (w 0x39200ec00f003a 0x20d405e871d04ea 0x1d64095858706fe 0xcec077801d0087) (w 0x98a00ec00f0186 0x91a02ec2370922 0x205a043c45708ba 0x4aa02ec00f00ba)) (q (w 0x17432b80b581da 0x115c32e80870cc6 0x197c4fe845d0ca2 0x7406183650012) (w 0x240ef814480bb 0x6fc04540bd803a 0x1eac03c81430252 0x674079811d008a))) (q (q (w 0xf8c053892300f6 0x12c056824106c2 0x7740ea814b119a 0x400e833b0012) (w 0x1c040e680c30842 0x372022c00f017a 0x1ec42b685f1005e 0x15442ab855b100a)) (q (w 0x41404d8044805f 0x143bb867f005e 0x19438d87630186 0x4399805d003a) (w 0x4444e34045801e 0xc3c0dc80d90922 0x4399876f0cfe 0x1c2c4c1404b801e))))) (q (q (q (q (w 0x1940aa898910b2 0x211a03cc30f0372 0xd842b783b50bda 0x6e409d844314d2) (w 0x1c040e686a903ba 0xcec06c809b00f2 0x1ddc00780010e66 0x30c022876f0096)) (q (w 0xcec021805d003a 0x6d2021c00f0186 0x9ec37980cb046e 0x117439b873103ee) (w 0x3c1c18457010e 0x32c058897e808b 0xbc082892d0136 0x1c5c33e87730ebe))) (q (q (w 0xcec02280650b1a 0x1161c18457010e 0x11cc025c1f70df1 0x1d743ab80650372) (w 0x21c02280b50e56 0x10c1c1845d08ae 0x3c00e80c300ba 0x1ccc0398114803b)) (q (w 0x3c067876f0002 0x743a680090cbe 0x211c4118a508087 0xd741af83b504ca) (w 0x132c0ee4045861e 0x3c0008733008a 0x15641e4878a808b 0x45406a87970306)))) (q (q (q (w 0xfd41f880450136 0x19fc38d87630036 0x33c3b7830f0176 0xe9400780010e66) (w 0x2432f80010842 0x13c007801d0e9a 0x6e3ba80430eee 0x156c35387bf0209)) (q (w 0xec27d85f10b46 0x1c6c3b183f7050a 0x7a4380403b80ca 0x19fc01d877700ae) (w 0xee00780010e66 0xfc4052803907a9 0x36442c893d0b2a 0x4dc187828300b2))) (q (q (w 0x1dbc33f803980ca 0x1ccc38d87630076 0x1d34004865f0002 0x3c00d8775003a) (w 0x1d641ef87e68077 0x76a021c7750076 0xfec30484a9030a 0x1c6c17680230922)) (q (w 0xd1403285290372 0x4399801d0e9a 0x10c3b780090cbe 0x1dda000c00f0036) (w 0xec3ac80011016 0x6e07780018eea 0x522011c5d90001 0x7400c802303ee)))))) (q (q (q (q (q (w 0x6c00080090cc2 0x21043e94023801e 0x2400c84570cba 0x8c00083ab03e6) (w 0x27d4137403b803a 0x93c24783b50a12 0x1f4c141830f108a 0x55403b865d0372)) (q (w 0x144426e81f70c96 0x3bc0f9803b0cc6 0xeac00e80190012 0x2600780230002) (w 0x233a01dc0b30329 0x3c01d804383ee 0x1bfa01dc3ab15de 0xfdc17681e903ee))) (q (q (w 0x7a40254045801e 0x6c22b803b008a 0xeac00e80190012 0x6e00780230002) (w 0x2b9c05384870f75 0x6d4117898515a2 0x117439b87310a22 0xee077845701aa)) (q (w 0xee01d800f0085 0x1bec37f80390cd9 0xa407781f7073a 0x2400d803b08ae) (w 0x400e80190046 0xa437c4039801e 0xec1d5803903ee 0x6401180090036)))) (q (q (q (w 0x60078001003a 0x1602004c0c10cbd 0x207c000401b8922 0x8e3c9819a803b) (w 0x298201cc00f01d1 0x17c40f68715048a 0xd42a8855b0f62 0x9144bc403589ae)) (q (w 0x1e4c2a185ed03ca 0x41404885670ade 0x55423980351102 0x8dc03281df073a) (w 0x8043314035801e 0x40c507403b801e 0x3c070820d0026 0x11611186408087))) (q (q (w 0x1972025c4570039 0x12c100864b0036 0x74077800109ae 0x10c022404f801e) (w 0x117401c80010076 0x10e00e804f08ae 0x1c507868b0025 0x10c038400780d2)) (q (w 0x10e00e83451446 0x135c01a84690b01 0xd41118678806b 0x27344af4035921a) (w 0x24b408280cb0136 0x1be4032866d005e 0x139c01a86fb0de6 0x3bc22e833b073a))))) (q (q (q (q (w 0x1c000801d0706 0x741c1803908ba 0x107412f895e806b 0x139c39b804f8736) (w 0x1dca02bc3830676 0xe0c19d8079009e 0x257c04d88ba809f 0x1d5c3ae81b90736)) (q (w 0x139c0aa8057009e 0x1bfa027c3830676 0x13c37986f90b1a 0x12c00383830676) (w 0x11740778039006a 0x1e00e80010706 0x7201ac0ef0039 0x1874000403988ba))) (q (q (w 0x243a003c043000e 0xa0c0e0404383d2 0x406f80448097 0xe40214045803a) (w 0x1c022800109ce 0x7dc000888d006a 0xbea000c00f003a 0x760078007903e)) (q (w 0xb201ac0950df9 0x11240338177095e 0x13240e881cf0fd2 0xb600784810002) (w 0x15e42f382670a75 0x24541e286fd006a 0x199c2cd4039846e 0x2e400980330072)))) (q (q (q (w 0x3c1e2809b017e 0x3c01681dc8067 0x23431f81210066 0x8dc3b1867f0432) (w 0x1ccc0aa80010e82 0x99c18482c8805b 0x15e41b885e7021e 0xd435380390426)) (q (w 0x24541e286fd043e 0x2540f24033846e 0x1e4c2b585ed02ca 0xcc2cc859d0b42) (w 0xb409d867f0432 0x8dc22c873302aa 0x1d043b187010eee 0xe74000801d09ce))) (q (q (w 0x1a016c4a50012 0x1d34007802d000a 0x135c00d40078cbe 0x1a8a01ac76f005b) (w 0xd43bb841d071e 0x1c0421082fb0a4e 0xb0a01ac00f0cbe 0xe6248801b02aa)) (q (w 0x181410240438ede 0x39c040867f0b32 0x10c3bb84dd083a 0x241d1803509ce) (w 0x1d3432f87010ec6 0x94201ac0070ede 0x1c0411b876f0372 0x167c30582728087))))))) (q (q (q (q (q (q (w 0x812021c76f0086 0x107433f83c5138a 0x43a0874d0ec6 0x13742738733061e) (w 0x13e560842e808b 0x7402285a10bda 0x1ccc18780430eee 0x1d04380876f006a)) (q (w 0x1e0008009000e 0x43a0806b0cfd 0x792003c007003b 0xd6108837302aa) (w 0x10e48d85ef0561 0x22440a8821506d1 0x17c441685a30ab6 0x1ec42d08034808b))) (q (q (w 0x25e42a885590f26 0x10a42bf85e30086 0x1c4c04c8a1e806b 0x84c1b989270aee) (w 0x16842c8862f043e 0x42c399805b015e 0x43a083c50ec6 0x1dd4002874c80af)) (q (w 0x1660008741002a 0x1dbc02b87770446 0x3e4000874101e2 0xe7400387010cfe) (w 0x5c07c814480af 0x168c3c4405d800e 0x15406685f10a6a 0x16c43f8183108e)))) (q (q (q (w 0xe7433f80f1078a 0x43a0800701f2 0x1ccc18787010ec6 0x1972003c05700ba) (w 0x3c00384570402 0x15e22e800680ab 0x1a02dc457000d 0x1e540f2405d81de)) (q (w 0xf042ff85790bde 0x17b42f1804280cf 0x10e2ce85a10aaa 0x17c411685930415) (w 0x19c02180350066 0x245410c81af0366 0x55403282370b2e 0x10740f54033801e))) (q (q (w 0x1d7c07780330ee6 0x643b8845d0e62 0xce000873f002a 0x1cc402e887502d9) (w 0x1bfc01983c308ba 0x439f839d00aa 0x2052019c00700b6 0xd6003800f0002)) (q (w 0xcc11b80a101dd 0xed41274043800e 0xc3c02ac511156e 0x80422e86510cc6) (w 0xbec02180ef0372 0x10e0078033000e 0x1f3c128801f0201 0x179c23385a30ae2))))) (q (q (q (q (w 0xc3c217886b0be2 0x3c1e182210372 0x10c02b805d121a 0x284a00fc0350066) (w 0xd620e811b142a 0x3c00f8819000d 0x6600a8018803f 0x1d0c0688223129d)) (q (w 0x19406d80211306 0x6e4393874501b2 0x86007803902aa 0x1c942da85f1040d) (w 0x10e0dc818700ca 0x5ec49f889102a1 0x16e2cd858b0aa6 0x16a402981630a65))) (q (q (w 0x27c13582590b4e 0xeb44b782150156 0xc1c200805b0f9e 0x1144c588fd085e) (w 0x6e41e180eb0442 0x1cd2022c03902aa 0x1cdc022801902b6 0xe401080430e5a)) (q (w 0x1c210839d00ba 0x7c02b8033094a 0x85411f40218002 0x17c424a85a304a2) (w 0x8840dc892f138e 0x208437240438786 0x9cc4e38609068e 0xc3c00086f50922)))) (q (q (q (w 0x7c02e80d90372 0x8402b86f30066 0xc3c02a8702803f 0x6e400380570de6) (w 0x7c382803300ba 0x17400f80430042 0x1bec02b86f3061e 0xcc00080210dea)) (q (w 0x4097873e800f 0x8600781cc803f 0xb1a019c00f028d 0x3c0ea4043801e) (w 0x14e00782fa808b 0x3ea02ac00f03ed 0xe2c026400f801e 0x115c22c87590a42))) (q (q (w 0x1c00f80150126 0x115c32f401580a6 0x1dba00ac015003f 0x54026c65d01be) (w 0x14e22b8758802b 0x8a02bc0df103d 0x15c00a402382aa 0x3bc3b74015803e)) (q (w 0x5600a804c803f 0x13600380530ead 0x113c1df83cf11b5 0x12ec0e481670366) (w 0x34440e828102d2 0x1e4c40280230ada 0x15442ab88810f9e 0x1ccc09880650aa6)))))) (q (q (q (q (q (w 0x1d8c33f80f108b2 0xe7400081550e82 0x14e11b80f908ae 0x115c02980590eed) (w 0x5402980ce80af 0x8c414d802280a7 0x154413480a3001e 0x3c41e885ad0262)) (q (w 0x19410781790cfe 0x1ddc28d84590e66 0x15c02987410ec6 0x3e40008457019e) (w 0x1ce2007c015009a 0xf433f405380da 0x407787410e9a 0x1d340f4873280af))) (q (q (w 0xf601e867280b3 0x15c22c845700b1 0x1dba007c015001e 0x7a02bc00f08ba) (w 0x9f4011401f801e 0x414065855106f6 0x55407c80371102 0x10343b783890047)) (q (w 0x15c398801f00ca 0x4007873f009a 0x8a00fc237002a 0x2743988065045e) (w 0x102c22e838901de 0x7c3b9876f0a32 0x3c39f804d002a 0xa40ca401f8002)))) (q (q (q (w 0x3c00f874b0ede 0x115c380400f802a 0x762007c00f0dfe 0x12a426c804905c2) (w 0x22400d860508aa 0x560dc81270922 0x19fa004c0ef0011 0x15440fc401b81de)) (q (w 0xf3c29c8281099a 0x2a41a585bb0232 0x270c3b183650036 0x1e6426c84b5096e) (w 0x1d0400b8733046e 0x3c07780090002 0x5ba00dc39d000e 0x23c30581910092))) (q (q (w 0x171c2e58593100a 0x270c25b801b0b9e 0xd9400381390f32 0x5c39984910ec6) (w 0x6e0778237001e 0x193433f86430f11 0x164c2ad85f5122e 0x6c318862b0b46)) (q (w 0x243b1839d046e 0x3c00b87330922 0x8543f6400981de 0xef4041817c802f) (w 0x7e06386508037 0x260048039001d 0x4393845d0e81 0xd0400c85c28047))))) (q (q (q (q (w 0xa6077824c8033 0xa4011802d0031 0x66004800f0002 0x5641108135002d) (w 0xfec17e861f0b8e 0x8dc09e84910fa2 0x1d8c1a084d7012e 0x403885c30e82)) (q (w 0x2427b800f073a 0x6c27440178032 0x8ec30f86050106 0x1afc1fd807502b2) (w 0x11c176828313b6 0xd0419884d70922 0x170c3a0876301aa 0xe7400080170e9a))) (q (q (w 0x3bc00c8009001e 0x241ce80148013 0x2200ac00f0032 0x2600a800f005a) (w 0x4fa00ac2ab0219 0x1ddc003811f0446 0x1c3ac80090cfe 0x1ba00cc0ef002f)) (q (w 0x1d6a00dc0630626 0x129433c803f0446 0x10740008017001e 0x8e00380090eba) (w 0xa600b80090075 0x1a141f580110025 0xd4345801184de 0x117404e8013823e)))) (q (q (q (w 0x146408b81ff0816 0x3c25280010052 0xb600b80230712 0x1cda01bc45d002d) (w 0x6e454a80371176 0x3c000874502aa 0xb407c80190012 0xe240008012805b)) (q (w 0x3c25281170a32 0x117407b840b03fe 0x4e01680170046 0x122c16884c11425) (w 0x10ec01983eb0566 0x18cc09281130ba2 0x32c20881b90036 0x11742de801f0096))) (q (q (w 0xa428c811701be 0x1c00081f300e2 0x5c00c800f094a 0x7a4577401b8026) (w 0x4c00b80070e8e 0x1d4200fc0190036 0x4c00b800904a6 0x1ca2004c0190036)) (q (w 0x7a430e4023807a 0x47c29b80530046 0x64009801b08ba 0x1c00f80090002) (w 0x3bc3804009802e 0x117438040138012 0x2438040178012 0x38400a81b08033)))))))) (q (q (q (q (q (w 0x39c091801900d2 0x192c1c5840d044e 0x2400b80070df2 0x11540128900802b) (w 0x155c2be860b0c02 0x4140a981810426 0x19b43c188bb12ae 0x124403280f90df6)) (q (w 0x4c007888d0372 0x437a80170de6 0x42009c009002a 0x7fc345809d006a) (w 0x1c041c480690a32 0x10340098705023e 0x1be400784a50002 0x1e00b80070012))) (q (q (w 0x24003883d1211 0x43a040078002 0x3e01580068013 0x22008c0fd000d) (w 0x4c2004c00700aa 0x1c6c078867f005e 0x4e32f873300ca 0x53c04d80450159)) (q (w 0x194010859702e6 0x5600780070e66 0x1f7c00784590025 0x443ac800703be) (w 0x1dda009c76f0012 0x4c3b78775000a 0x130c18e800a800b 0x14843f388e1001a)))) (q (q (q (w 0x10c13b400b8902 0xdec51f8487098e 0x3d41c380b706ee 0x1302006c40d000e) (w 0x6b4005401394a6 0x4a005c00701ea 0x5c4022825d00c2 0x29a40a7813b015a)) (q (w 0x155c2b6800b117a 0x138432f87330262 0x1204008845901e2 0x43b787750a42) (w 0x1400480070042 0x108c0134005801e 0xfe43e785ed009e 0x24542cd85a1096a))) (q (q (w 0x1f7c12881bb0fba 0x12440dc800903be 0x4432f800f000e 0x17c069400b8eb2) (w 0x19fc1e2829f138e 0x240ef87df01e2 0x6e43ac80110e36 0x8e40038491001e)) (q (w 0x2e00282990016 0x8bc30284f90061 0xe9c00a8565046a 0x4432f800b0e66) (w 0x3c0dc80010eb2 0x2e00280070922 0x25640a780f11175 0x343998015045e))))) (q (q (q (w 0x1dd400580110cbe 0x6e400480070042 0x1fa004c00f000a 0x324094804502ba) (w 0xc02082b305e6 0x15d402881430946 0x1f44528085034e 0x3d41258133083a)) (q (w 0x1c00780210002 0x4426e8005094a 0x63ba80090eee 0x14543b289b90485) (w 0x1dd43bb84dd0002 0x15440f80070012 0x15400e874d000e 0xe))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h30 h32 h44 h51 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611071 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1436 92),(R Z2408 u15 15),Z3817⟩,⟨(R u79 Z334 79),(R u51 Z1771 51),(R u114 Z2790 114),(R Z3959 u78 78)⟩,⟨(R (R Z589 u28 28) u44 44),Z2011,(R (R Z3234 u59 59) u64 64),(R Z4062 u60 60)⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2251,Z3563,(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 (R u30 Z1515 30) 32),Z2435,Z3874⟩,⟨Z466,(R (R Z1839 u44 44) u52 52),Z2841,Z3999⟩,⟨(R u79 Z808 79),Z2048,Z3304,Z4100⟩,⟨(R u85 Z1157 85),Z2268,Z3618,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1591 79),(R u116 (R u114 Z2571 114) 116),(R Z3918 u78 78)⟩,⟨Z500,(R u37 Z1906 37),(R u121 Z2939 121),Z4022⟩,⟨(R Z906 u50 50),(R u121 Z2102 121),Z3339,(R Z4121 u60 60)⟩,⟨Z1224,Z2340,Z3670,Z1224⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1703 65) 101),(R u116 (R u114 Z2689 114) 116),Z3938⟩,⟨Z542,(R u37 Z1960 37),(R u121 Z3138 121),Z4041⟩,⟨(R Z985 u115 115),(R Z2168 u122 122),Z3495,Z4155⟩,⟨Z1358,Z2369,Z3754,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u92 Z1445 92) u96 96),Z2413,Z3828⟩,⟨Z401,(R u51 Z1782 51),(R u114 Z2797 114),Z3983⟩,⟨(R u92 Z603 92),Z2022,(R Z3259 u123 123),Z4080⟩,⟨(R u85 Z1108 85),Z2255,Z3572,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1519 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3882⟩,⟨Z472,(R (R Z1844 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z4009⟩,⟨(R (R Z829 u78 78) u96 96),Z2055,Z3317,Z4104⟩,⟨(R u85 Z1170 85),Z2276,Z3641,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1597,(R (R u114 Z2592 114) u122 122),Z3923⟩,⟨(R Z507 u78 78),Z1931,(R u121 Z2943 121),Z4028⟩,⟨(R u114 Z928 114),(R (R Z2138 u44 44) u58 58),Z3412,Z4128⟩,⟨(R u57 Z1248 57),Z2344,Z3708,(R u57 Z1248 57)⟩⟩,⟨⟨Z174,Z1727,(R u37 (R u21 Z2716 21) 37),(R Z3943 u78 78)⟩,⟨Z547,(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2188,Z3509,Z4159⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2379 u78 78),Z3760,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u30 Z1501 30) 32),(R u79 Z2418 79),Z3832⟩,⟨Z406,Z1800,(R u51 Z2811 51),Z3991⟩,⟨(R u30 Z690 30),Z2029,Z3291,Z4085⟩,⟨(R u21 Z1131 21),Z2259,Z3578,(R u21 Z1131 21)⟩⟩,⟨⟨Z87,(R u32 Z1554 32),Z2474,Z3886⟩,⟨Z478,(R u37 (R Z1888 u5 5) 37),Z2909,Z4013⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2067 57),Z3322,Z4110⟩,⟨(R u32 Z1191 32),(R u101 Z2311 101),Z3656,(R u32 Z1191 32)⟩⟩,⟨⟨Z141,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3928⟩,⟨Z520,(R u101 Z1936 101),(R u92 Z3097 92),Z4032⟩,⟨Z941,Z2144,Z3432,Z4132⟩,⟨(R u121 Z1271 121),Z2348,Z3716,(R u121 Z1271 121)⟩⟩,⟨⟨Z180,(R u114 Z1752 114),(R u101 (R u85 Z2742 85) 101),(R Z3948 u78 78)⟩,⟨(R u79 Z555 79),(R u101 Z1986 101),(R (R Z3207 u94 94) u122 122),Z4052⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3515,Z4163⟩,⟨(R Z1393 u123 123),Z2383,Z3764,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u30 Z1511 30) 32),Z2425,Z3861⟩,⟨(R u65 Z437 65),Z1818,Z2815,Z3995⟩,⟨(R u79 Z771 79),Z2043,Z3296,Z4096⟩,⟨(R u21 Z1143 21),Z2264,Z3614,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1562 32),Z2484,Z3901⟩,⟨Z488,(R u101 Z1894 101),(R u57 Z2926 57),Z4017⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2080 57),Z3328,Z4114⟩,⟨(R u32 Z1200 32),Z2332,Z3663,(R u32 Z1200 32)⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),(R u116 (R u114 Z2685 114) 116),Z3934⟩,⟨Z532,(R u101 Z1941 101),(R u57 Z3117 57),Z4037⟩,⟨(R u51 Z954 51),Z2161,Z3437,(R Z4138 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2358,Z3722,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z191,(R u114 Z1758 114),Z2768,(R Z3952 u78 78)⟩,⟨Z565,(R u101 Z1996 101),Z3227,Z4056⟩,⟨Z1076,(R Z2220 u123 123),Z3522,Z4167⟩,⟨(R u92 Z1429 92),Z2390,Z3791,(R u92 Z1429 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1440 92),Z2409,Z3823⟩,⟨(R u79 Z344 79),(R u51 Z1773 51),Z2793,(R Z3960 u78 78)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2016,(R (R Z3236 u59 59) u64 64),Z4063⟩,⟨(R u21 Z1083 21),Z2252,Z3568,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 (R u30 Z1516 30) 32),Z2437,Z3875⟩,⟨Z469,(R Z1840 u44 44),(R Z2855 u115 115),Z4000⟩,⟨(R u79 Z810 79),Z2051,Z3307,Z4101⟩,⟨(R u85 Z1159 85),Z2269,Z3619,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1592,(R u114 Z2577 114),Z3920⟩,⟨Z501,(R u37 Z1907 37),(R u121 Z2940 121),Z4023⟩,⟨(R Z908 u50 50),(R u121 Z2106 121),Z3341,Z4122⟩,⟨(R Z1230 u96 96),Z2341,Z3672,(R Z1230 u96 96)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1704 65) 101),(R u116 Z2690 116),Z3939⟩,⟨(R u79 Z543 79),(R u37 Z1961 37),(R u121 Z3143 121),Z4044⟩,⟨Z989,(R Z2169 u122 122),Z3500,(R Z4156 u60 60)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2372,Z3756,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 (R u21 Z1449 21) 30),Z2414,Z3829⟩,⟨Z402,(R u51 Z1785 51),(R u114 Z2798 114),Z3984⟩,⟨Z613,Z2023,(R Z3260 u123 123),Z4082⟩,⟨(R u85 Z1112 85),Z2256,Z3574,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u30 Z1520 30),(R (R Z2459 u16 16) u64 64),Z3883⟩,⟨Z474,(R u116 Z1847 116),(R (R Z2884 u52 52) u64 64),Z4010⟩,⟨(R u21 (R u1 Z836 1) 21),Z2058,Z3318,Z4105⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3652,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1598 79),(R u51 Z2613 51),Z3924⟩,⟨Z512,(R u101 Z1932 101),(R u121 Z2944 121),Z4029⟩,⟨(R u114 Z929 114),(R (R Z2140 u44 44) u58 58),Z3417,Z4129⟩,⟨(R u57 Z1251 57),Z2345,Z3712,(R u57 Z1251 57)⟩⟩,⟨⟨Z176,(R Z1735 u50 50),(R u37 (R u21 Z2719 21) 37),(R Z3944 u78 78)⟩,⟨(R u79 Z550 79),(R u37 Z1974 37),Z3198,Z4048⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3510,Z4160⟩,⟨(R Z1367 u59 59),(R Z2380 u78 78),Z3761,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u30 Z1503 30) 32),Z2420,Z3833⟩,⟨(R u1 Z408 1),Z1809,(R u51 Z2812 51),Z3992⟩,⟨(R u30 Z691 30),Z2030,Z3292,Z4086⟩,⟨(R u21 Z1133 21),Z2260,Z3579,(R u21 Z1133 21)⟩⟩,⟨⟨Z88,(R u32 Z1557 32),Z2477,Z3895⟩,⟨Z479,(R u101 Z1889 101),(R u57 Z2923 57),Z4014⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2070 57),Z3323,(R Z4111 u60 60)⟩,⟨(R u32 Z1193 32),Z2325,Z3658,(R u32 Z1193 32)⟩⟩,⟨⟨Z149,Z1659,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3929⟩,⟨Z521,(R u101 Z1938 101),(R u116 (R u92 Z3098 92) 116),Z4033⟩,⟨(R u51 Z943 51),Z2154,Z3433,Z4135⟩,⟨Z1282,Z2353,Z3718,Z1282⟩⟩,⟨⟨Z182,Z1753,(R u101 (R u85 Z2746 85) 101),(R Z3949 u78 78)⟩,⟨(R u79 Z556 79),(R u101 Z1987 101),(R (R Z3209 u94 94) u122 122),Z4053⟩,⟨(R u85 Z1065 85),Z2201,Z3517,Z4164⟩,⟨(R u92 Z1422 92),Z2385,Z3784,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u30 Z1512 30) 32),(R u79 Z2426 79),Z3866⟩,⟨Z459,Z1819,(R u51 Z2823 51),Z3996⟩,⟨(R u79 Z772 79),Z2044,Z3298,(R Z4097 u60 60)⟩,⟨(R u21 Z1144 21),Z2265,Z3615,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1566,Z2485,Z3904⟩,⟨Z489,(R u101 Z1895 101),(R u57 Z2927 57),Z4018⟩,⟨Z883,(R u121 Z2093 121),Z3331,Z4115⟩,⟨Z1201,Z2333,Z3665,Z1201⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),(R u116 (R u114 Z2686 114) 116),Z3935⟩,⟨(R Z533 u15 15),Z1957,(R u57 Z3118 57),Z4038⟩,⟨(R u51 Z956 51),(R Z2164 u122 122),Z3439,Z4139⟩,⟨(R u92 Z1328 92),Z2361,Z3724,(R u92 Z1328 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1760,Z2769,(R Z3955 u78 78)⟩,⟨Z567,(R u101 Z1997 101),Z3231,Z4059⟩,⟨(R u21 Z1077 21),(R Z2221 u123 123),Z3524,(R u21 Z1077 21)⟩,⟨(R u92 Z1430 92),Z2394,Z3792,(R u92 Z1430 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u92 Z1441 92) u96 96),Z2411,Z3826⟩,⟨(R Z349 u69 69),Z1774,Z2794,Z3981⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2017,(R Z3237 u59 59),Z4064⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2253,Z3569,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨(R u65 Z63 65),(R u30 Z1517 30),(R (R Z2456 u44 44) u64 64),Z3880⟩,⟨Z470,(R (R Z1842 u44 44) u52 52),Z2859,Z4007⟩,⟨(R u79 Z812 79),Z2052,(R Z3315 u96 96),Z4102⟩,⟨(R u85 Z1167 85),Z2274,Z3620,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1595 79),(R u116 (R u114 Z2579 114) 116),Z3921⟩,⟨Z505,(R u37 Z1908 37),(R u121 Z2941 121),Z4024⟩,⟨(R u114 Z924 114),Z2117,Z3395,Z4123⟩,⟨Z1235,Z2342,Z3680,Z1235⟩⟩,⟨⟨Z161,Z1712,(R u116 Z2693 116),(R Z3941 u78 78)⟩,⟨(R u79 Z544 79),(R u37 Z1969 37),(R u121 Z3144 121),Z4045⟩,⟨(R (R Z1011 u28 28) u52 52),Z2170,Z3501,(R Z4157 u60 60)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2377 u78 78),Z3758,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u30 (R u21 Z1452 21) 30),(R u79 Z2415 79),Z3830⟩,⟨Z404,Z1796,Z2803,Z3985⟩,⟨(R (R Z669 u69 69) u78 78),Z2025,(R Z3262 u123 123),Z4083⟩,⟨Z1129,Z2257,Z3575,Z1129⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1525 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3884⟩,⟨Z475,(R u116 Z1854 116),(R (R Z2885 u52 52) u64 64),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2060,Z3319,Z4108⟩,⟨Z1182,(R u37 Z2287 37),Z3653,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1599 79),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3926⟩,⟨Z515,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4030⟩,⟨Z930,(R (R Z2141 u44 44) u58 58),Z3424,(R Z4130 u60 60)⟩,⟨(R u121 Z1265 121),Z2346,Z3713,(R u121 Z1265 121)⟩⟩,⟨⟨Z177,(R Z1737 u50 50),(R u37 (R u21 Z2720 21) 37),(R Z3945 u78 78)⟩,⟨(R u79 Z551 79),Z1983,(R Z3205 u122 122),Z4049⟩,⟨(R u21 Z1044 21),(R (R Z2193 u44 44) u59 59),Z3512,Z4161⟩,⟨(R u92 Z1370 92),(R Z2381 u78 78),Z3762,(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R u30 Z1504 30) 32),(R u79 Z2421 79),Z3835⟩,⟨(R u1 Z421 1),(R Z1814 u115 115),(R u51 Z2813 51),Z3993⟩,⟨(R u79 Z751 79),Z2031,Z3293,Z4093⟩,⟨(R u21 Z1141 21),Z2261,Z3602,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1558 32),Z2482,(R Z3896 u78 78)⟩,⟨Z480,(R u101 Z1890 101),(R u57 Z2924 57),Z4015⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2074 57),Z3325,Z4112⟩,⟨(R u32 Z1197 32),Z2329,Z3660,(R u32 Z1197 32)⟩⟩,⟨⟨Z150,(R u37 (R u1 Z1666 1) 37),(R (R u51 Z2620 51) u59 59),Z3930⟩,⟨Z522,(R u101 Z1939 101),Z3105,Z4034⟩,⟨(R u51 Z945 51),Z2156,Z3434,Z4136⟩,⟨Z1288,Z2354,Z3719,Z1288⟩⟩,⟨⟨Z183,(R u114 Z1755 114),Z2753,(R Z3950 u78 78)⟩,⟨(R u79 Z557 79),(R u101 Z1988 101),(R (R Z3210 u94 94) u122 122),Z4054⟩,⟨(R u85 Z1066 85),(R Z2217 u123 123),Z3519,(R Z4165 u60 60)⟩,⟨(R u92 Z1423 92),Z2387,Z3787,(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 (R u30 Z1513 30) 32),(R u79 Z2427 79),Z3868⟩,⟨Z460,Z1822,(R u51 Z2824 51),Z3997⟩,⟨(R u79 Z775 79),Z2045,Z3301,(R Z4098 u60 60)⟩,⟨Z1154,Z2266,Z3616,Z1154⟩⟩,⟨⟨(R u1 Z104 1),Z1571,Z2486,Z3906⟩,⟨Z495,(R u101 Z1898 101),(R u57 Z2928 57),Z4020⟩,⟨Z894,(R u121 Z2096 121),Z3333,Z4119⟩,⟨(R u32 Z1202 32),Z2335,Z3666,(R u32 Z1202 32)⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1692 65) 101),(R u116 (R u114 Z2687 114) 116),Z3936⟩,⟨(R Z538 u15 15),Z1958,(R u121 Z3132 121),Z4039⟩,⟨Z957,(R Z2166 u122 122),Z3488,Z4140⟩,⟨(R (R Z1339 u94 94) u122 122),Z2366,Z3746,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),Z1765,(R Z2775 u50 50),(R Z3957 u78 78)⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),Z4060⟩,⟨(R u30 (R u21 Z1078 21) 30),(R Z2222 u123 123),Z3525,(R u30 (R u21 Z1078 21) 30)⟩,⟨(R u92 Z1434 92),Z2399,Z3810,(R u92 Z1434 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u92 Z1442 92) u96 96),(R u79 Z2412 79),Z3827⟩,⟨(R Z379 u16 16),(R u51 Z1775 51),(R u114 Z2796 114),Z3982⟩,⟨(R u92 Z597 92),Z2019,(R Z3258 u123 123),Z4079⟩,⟨(R u85 Z1105 85),Z2254,Z3570,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u30 Z1518 30),(R (R Z2457 u16 16) u44 44),Z3881⟩,⟨Z471,(R (R Z1843 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4008⟩,⟨Z821,Z2054,(R Z3316 u96 96),Z4103⟩,⟨(R u85 Z1168 85),Z2275,Z3632,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1596 79),(R u116 (R u114 Z2580 114) 116),Z3922⟩,⟨(R Z506 u78 78),(R u37 Z1910 37),(R u121 Z2942 121),Z4025⟩,⟨(R u114 Z927 114),Z2135,Z3399,Z4124⟩,⟨(R u57 Z1239 57),Z2343,Z3707,(R u57 Z1239 57)⟩⟩,⟨⟨Z172,Z1723,(R u37 (R u21 Z2710 21) 37),(R Z3942 u78 78)⟩,⟨(R u79 Z545 79),(R u37 Z1971 37),Z3158,Z4046⟩,⟨(R (R Z1013 u28 28) u52 52),Z2181,Z3508,Z4158⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2378 u78 78),Z3759,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1487 85),(R u79 Z2417 79),Z3831⟩,⟨Z405,Z1798,Z2806,Z3986⟩,⟨(R u30 Z688 30),Z2028,(R Z3263 u123 123),Z4084⟩,⟨(R u21 Z1130 21),Z2258,Z3577,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3885⟩,⟨Z477,Z1866,(R u116 Z2902 116),(R Z4012 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2064,Z3321,Z4109⟩,⟨(R u32 Z1187 32),(R u101 Z2304 101),Z3654,(R u32 Z1187 32)⟩⟩,⟨⟨Z139,(R u32 (R u30 Z1608 30) 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3927⟩,⟨Z516,(R u101 Z1934 101),(R u116 (R u92 Z3096 92) 116),(R Z4031 u60 60)⟩,⟨Z936,(R (R Z2143 u44 44) u58 58),Z3427,Z4131⟩,⟨(R u121 Z1268 121),Z2347,Z3715,(R u121 Z1268 121)⟩⟩,⟨⟨Z178,Z1749,(R u101 (R u85 Z2736 85) 101),(R Z3947 u78 78)⟩,⟨Z554,(R u101 Z1985 101),(R (R Z3206 u94 94) u122 122),Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2194 u44 44) u59 59),Z3514,(R Z4162 u60 60)⟩,⟨(R u92 Z1373 92),Z2382,Z3763,(R u92 Z1373 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u30 Z1506 30),(R u79 Z2424 79),Z3854⟩,⟨(R u65 Z434 65),(R Z1817 u115 115),Z2814,Z3994⟩,⟨(R u79 Z756 79),Z2042,Z3295,Z4095⟩,⟨(R u21 Z1142 21),Z2262,Z3610,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1560 32),Z2483,Z3900⟩,⟨Z484,(R u101 Z1891 101),(R u57 Z2925 57),Z4016⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2076 57),Z3327,Z4113⟩,⟨(R u32 Z1199 32),Z2330,Z3661,(R u32 Z1199 32)⟩⟩,⟨⟨Z151,(R u37 (R u1 Z1672 1) 37),(R u116 (R u114 Z2684 114) 116),Z3931⟩,⟨Z528,(R u101 Z1940 101),(R u57 Z3106 57),Z4036⟩,⟨(R u51 Z946 51),Z2158,Z3436,Z4137⟩,⟨(R u30 Z1305 30),Z2356,Z3721,(R u30 Z1305 30)⟩⟩,⟨⟨Z185,(R u114 Z1757 114),Z2767,(R Z3951 u78 78)⟩,⟨Z558,(R u101 Z1995 101),Z3211,Z4055⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2219 u123 123),Z3521,(R Z4166 u60 60)⟩,⟨(R u92 Z1424 92),Z2388,Z3789,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u30 Z1514 30) 32),(R u79 Z2428 79),Z3873⟩,⟨Z463,Z1825,Z2840,Z3998⟩,⟨(R u79 Z776 79),Z2046,Z3302,Z4099⟩,⟨(R u85 Z1156 85),Z2267,Z3617,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1579 u15 15),Z2487,(R Z3915 u60 60)⟩,⟨Z499,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩,⟨Z897,(R u121 Z2100 121),Z3337,Z4120⟩,⟨Z1218,Z2336,Z3668,Z1218⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1698 65) 101),(R u116 (R u114 Z2688 114) 116),(R Z3937 u60 60)⟩,⟨(R u79 Z539 79),(R u37 Z1959 37),(R u121 Z3137 121),Z4040⟩,⟨(R Z984 u115 115),(R Z2167 u122 122),Z3491,Z4154⟩,⟨Z1341,Z2367,Z3752,Z1341⟩⟩,⟨⟨Z333,Z1770,(R Z2778 u50 50),(R (R Z3958 u60 60) u78 78)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),Z4061⟩,⟨(R u21 Z1080 21),Z2250,Z3540,(R u21 Z1080 21)⟩,⟨(R u92 Z1435 92),(R Z2404 u15 15),Z3816,(R u92 Z1435 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
