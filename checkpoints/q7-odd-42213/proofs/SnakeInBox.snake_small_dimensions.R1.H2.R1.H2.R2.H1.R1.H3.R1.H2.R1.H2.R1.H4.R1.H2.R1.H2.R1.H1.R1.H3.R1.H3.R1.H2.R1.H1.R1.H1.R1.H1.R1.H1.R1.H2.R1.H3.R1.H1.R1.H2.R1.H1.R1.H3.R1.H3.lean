import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293535) (lf 548869) (lf 548869)) (lf 123708011454609) (lf 1614019) (lf 7449894951)) (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915941000) (lf 14832738501) (lf 2056371)) (node (node (lf 99516071190675) (lf 12214689846) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 119311307415701) (lf 3350935)) (node (lf 155037179789339) (lf 68723839311931) (lf 139103322218709) (lf 3309875))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 10773132750418740527108) (lf 712775) (lf 876643)) (node (node (lf 13758734477) (lf 12886237248) (lf 13758734477) (lf 13758734477)) (lf 7315267629) (lf 16040730831) (lf 1024123)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 8191327264458147414166) (lf 3522833)) (node (lf 12684796045) (lf 12953559221) (lf 6376087639) (lf 3277117))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 2751782919) (lf 5436383241) (lf 16980484269)) (node (node (lf 82209907356971112272592904) (lf 2031779) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719399) (lf 6510223377) (lf 1153060609606910172)) (node (node (lf 12282175639) (lf 123159664394326) (lf 12282175639) (lf 12282175639)) (lf 103366241173652) (lf 1008925627905638552) (lf 3522841)) (node (lf 14966841487) (lf 4228341815) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 22541666164743) (lf 100065222246416) (lf 22541666164743) (lf 22541666164743)) (lf 10920688686960707141640) (lf 1695939) (lf 1153052362329948336)) (node (node (lf 5570224147) (lf 105565196386356) (lf 5570224147) (lf 5570224147)) (lf 26941189333009) (lf 14430150867) (lf 17249050817)) (node (lf 1261021641035644936) (lf 1107986125593821334) (lf 68725987057755) (lf 3408169)) (node (lf 1319057) (lf 1441187619047702560) (lf 9445746396616225063072) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 417827) (lf 1613893) (lf 1612345847780524070)) (node (node (lf 756688309476966532) (lf 123155503644696) (lf 756688309476966532) (lf 756688309476966532)) (lf 876603) (lf 8707854109071898083468) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 990909030104334484) (lf 3490053)) (node (lf 12550627475) (lf 68723839311917) (lf 16980386013) (lf 3473717))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 5839052807) (lf 1925347)) (node (node (lf 1216014783430647814) (lf 1597603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7315365933) (lf 13893165199) (lf 1007675)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 12282388627) (lf 9076798001593970114710) (lf 3277077)) (node (lf 990895282853200020) (lf 16980123837) (lf 15101321435) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 88858040197222780681601030) (lf 1477224662940811272) (lf 909359)) (node (node (lf 114909770817679) (lf 100066832859176) (lf 114909770817679) (lf 114909770817679)) (lf 7449468967) (lf 14027448465) (lf 1153060608667254972)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1794139) (lf 3293467)) (node (lf 999903581619568782) (lf 12953575611) (lf 1585320401457250336) (lf 3539273))) (node (node (node (lf 22541666164741) (lf 116557896908816) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 1925339) (lf 1007699)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 14430134419) (lf 141303956119745)) (node (lf 88520954929289) (lf 4228358203) (lf 68725987057741) (lf 3522857)) (node (lf 12953329817) (lf 141300197744817) (lf 15637979301) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 14295867589) (lf 860201)) (node (node (lf 1207006484530069517) (lf 138548666662936) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1925293) (lf 7449747535) (lf 141303956299993)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 52232641372183) (lf 3383707)) (node (lf 10403094669) (lf 11658900734477227950124) (lf 16980353229) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 12148121765) (lf 117661100425350) (lf 1639370194860736556)) (node (node (lf 13892722831) (lf 14362632278) (lf 13892722831) (lf 13892722831)) (lf 12684992677) (lf 8781650092566125265038) (lf 1135045110511911098)) (node (node (lf 10256632912558071889926) (lf 16912449603) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11363464594523139899412) (lf 136904298930391) (lf 3277079)) (node (lf 14966595727) (lf 16980091053) (lf 14967070935) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 647245) (lf 16040960177)) (node (node (lf 7674638247921714299016) (lf 116559507521576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 15101206673) (lf 210014909087806)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (lf 1396149973036711958) (lf 104576584825608357357961242) (lf 3293473)) (node (lf 35736342700049) (lf 12819325111) (lf 141302345490649) (lf 3260747))) (node (node (node (lf 1677860873) (lf 16644177936) (lf 1677860873) (lf 1677860873)) (lf 128104447402121) (lf 6241787981) (lf 679987)) (node (node (lf 29138736029701) (lf 16644472884) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 51132995510293) (lf 3187075)) (node (lf 720660063086346376) (lf 12819341499) (lf 12839492372788973043788) (lf 3260715)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 127558517031076) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 954875284410613892) (lf 16712016041)) (node (node (lf 11611021453) (lf 12080930868) (lf 11611021453) (lf 11611021453)) (lf 1053944579064430754) (lf 7449862223) (lf 140754200477912)) (node (node (lf 14295408773) (lf 138551351017536) (lf 14295408773) (lf 14295408773)) (lf 3557187603) (lf 1540282755446259734) (lf 3244303)) (node (lf 14832607387) (lf 12685107381) (lf 6510338139) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 7047094343) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 53331750412305) (lf 1711436586065559612)) (node (node (lf 10268893331) (lf 14227955796) (lf 10268893331) (lf 10268893331)) (lf 11363464594523139899412) (lf 123709622493337) (lf 3408153)) (node (lf 12819062927) (lf 4362592315) (lf 53332690051153) (lf 3260741))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 1695949) (lf 17248886961)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 6107603027) (lf 17249050873)) (node (node (lf 1253401) (lf 16913358972) (lf 1253401) (lf 1253401)) (lf 105015642841255) (lf 14967070875) (lf 3309861)) (node (lf 1297071879269580816) (lf 35738356260897) (lf 8302034753247350751392) (lf 3178833))) (node (node (node (lf 92918464454791) (lf 92369177608216) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957412) (lf 7315628109) (lf 2023635)) (node (node (lf 10182836929063844724740) (lf 13087719478) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12953460911) (lf 1531274456545656852) (lf 3260675)) (node (lf 972865490711134344) (lf 16845889723) (lf 139103053766869) (lf 3211569)) (node (lf 12953329809) (lf 565315) (lf 7449944135) (lf 3277149))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 1335331) (lf 1630403) (lf 7449665575)) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 368675) (lf 15906480325) (lf 1859795)) (node (node (lf 117108257235091) (lf 15772074038) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 990910679573217476) (lf 3416479)) (node (lf 1269907) (lf 68723570860085) (lf 15101305045) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 5839052807) (lf 1007723)) (node (node (lf 918828891648401540) (lf 548899) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 14027448463) (lf 8389615707)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 9076798002144061571222) (lf 3358995)) (node (lf 14832607373) (lf 139101174472885) (lf 6376054863) (lf 3211583))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 7046995977) (lf 15906480301)) (node (node (lf 82209907429036952849072136) (lf 16912449571) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 12396644407632502292496) (lf 1153060609606910140)) (node (node (lf 14429659287) (lf 14362173526) (lf 14429659287) (lf 14429659287)) (lf 99517749035156) (lf 1117012018962530456) (lf 3162395)) (node (lf 855771900466610318) (lf 4228309039) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 1677795335) (lf 105562780467216) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331929636) (lf 1794255) (lf 1153052362061512880)) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622097) (lf 14698586323) (lf 141304224555201)) (node (lf 1261025489527685128) (lf 1107989974220062870) (lf 68725718605909) (lf 3424553)) (node (lf 1581217) (lf 11806208975238779502624) (lf 1859683) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 811043) (lf 5704884293) (lf 1612349146718060582)) (node (node (lf 756688309946753158) (lf 10201423896) (lf 756688309946753158) (lf 756688309946753158)) (lf 10994736881380318609442) (lf 1695823) (lf 16712130775)) (node (node (lf 10268876933) (lf 13087801408) (lf 10268876933) (lf 10268876933)) (lf 12953460905) (lf 990910679573102740) (lf 3514795)) (node (lf 14698373275) (lf 68723570810925) (lf 139103053717709) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 12148088997) (lf 118211393151111) (lf 2056427)) (node (node (lf 9731956871) (lf 14227767331) (lf 9731956871) (lf 9731956871)) (lf 11879686309) (lf 16040845519) (lf 16980599003)) (node (node (lf 47832447000599) (lf 1597547) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 123709622509781) (lf 3293461)) (node (lf 990895282853200012) (lf 12685058221) (lf 123710025162959) (lf 3440961))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059377319) (lf 1477237857080344584) (lf 7449731119)) (node (node (lf 114909770817673) (lf 105564391079976) (lf 114909770817673) (lf 114909770817673)) (lf 4228243471) (lf 15101206733) (lf 8255168575)) (node (node (lf 12282159251) (lf 15033262176) (lf 12282159251) (lf 12282159251)) (lf 30239992635415) (lf 6376104027) (lf 3326235)) (node (lf 999903581619536014) (lf 106115691372719) (lf 1585320401323032608) (lf 3162443))) (node (node (node (lf 1677795333) (lf 117657408552976) (lf 1677795333) (lf 1677795333)) (lf 97318121824421) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 8043744303020015894674) (lf 17248821441)) (node (lf 119307280507017) (lf 4094124083) (lf 68725718556749) (lf 3162411)) (node (lf 15100813465) (lf 869299194305052832) (lf 15906414757) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 117111747289221) (lf 2040041)) (node (node (lf 9731940485) (lf 11274616867) (lf 9731940485) (lf 9731940485)) (lf 1532079) (lf 5436465167) (lf 141303956185305)) (node (node (lf 117108257235077) (lf 12885778496) (lf 117108257235077) (lf 117108257235077)) (lf 1466419) (lf 1540282755446358086) (lf 3457287)) (node (lf 12684845205) (lf 106115557187765) (lf 9298167940976811344076) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 5436399685) (lf 2072813)) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (lf 11611185293) (lf 1712209) (lf 2072701)) (node (node (lf 10256777027746147745798) (lf 16913031292) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1387141674136125476) (lf 123709622509721) (lf 3293463)) (node (lf 10403111055) (lf 9298023808194401697964) (lf 14967038159) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 819750800968704162) (lf 745549) (lf 17248919761)) (node (node (lf 7674638256168252850316) (lf 117659019165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 1008921229322190992) (lf 210014908956734)) (node (node (lf 14429642887) (lf 2031723) (lf 14429642887) (lf 14429642887)) (lf 1396146124410372118) (lf 14967087323) (lf 3326241)) (node (lf 53328528744465) (lf 12819292335) (lf 141302345474265) (lf 3293515))) (node (node (node (lf 2751602697) (lf 138548129792016) (lf 2751602697) (lf 2751602697)) (lf 97318121808009) (lf 7315529805) (lf 1666398938913718322)) (node (node (lf 46730922074117) (lf 138550545711156) (lf 46730922074117) (lf 46730922074117)) (lf 97318524493969) (lf 1531274456545771588) (lf 3195139)) (node (lf 7969714099905612644488) (lf 12685107355) (lf 123709890978005) (lf 3309867)) (node (lf 10805780625) (lf 1153027620231053472) (lf 129757540286628) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 1630279) (lf 1925227)) (node (node (lf 13758505101) (lf 12214255651) (lf 13758505101) (lf 13758505101)) (lf 1417261) (lf 100949364644900102929432590) (lf 136905708339416)) (node (node (lf 14295670933) (lf 14227767363) (lf 14295670933) (lf 14295670933)) (lf 3959873587) (lf 12617996332616565440534) (lf 3293455)) (node (lf 10805747853) (lf 139100906021045) (lf 53332690001999) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 3154452519) (lf 5436399625) (lf 16980484269)) (node (node (lf 26940249612297) (lf 1335403) (lf 26940249612297) (lf 26940249612297)) (lf 15906218125) (lf 6510223437) (lf 1711436585126035516)) (node (node (lf 100615582834835) (lf 15772319828) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136010772) (lf 136903762026649) (lf 3424537)) (node (lf 14966546575) (lf 35738356211759) (lf 53332690051105) (lf 3293509))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 1679555) (lf 1153052362330144976)) (node (node (lf 1812111379) (lf 16644374568) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 5704933395) (lf 141304224751841)) (node (node (lf 18143619768341) (lf 16913465468) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3326245)) (node (lf 1297089471455625232) (lf 35738356162593) (lf 9445746397716005191840) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 14027432133) (lf 2023603)) (node (node (lf 10182981044251920580612) (lf 116560447045686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11879702673) (lf 119311307530437) (lf 3293443)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 14832853205) (lf 3244337)) (node (lf 15100813457) (lf 581699) (lf 7449944103) (lf 3293533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 1728707) (lf 1612349146718289990)) (node (node (lf 684626317392527492) (lf 116558433779736) (lf 684626317392527492) (lf 684626317392527492)) (lf 483373) (lf 13758931085) (lf 1859763)) (node (node (lf 12147925139) (lf 16644489270) (lf 12147925139) (lf 12147925139)) (lf 12953460909) (lf 990910679573217428) (lf 3449251)) (node (lf 1532059) (lf 35738221977645) (lf 139103322218701) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 581639) (lf 1941739)) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (lf 3020201997) (lf 14966972615) (lf 8389615675)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 9076770979996205891734) (lf 3391763)) (node (lf 846764701211852940) (lf 12953559213) (lf 12913153249393756520526) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 3691372583) (lf 7047094281) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 16912769148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 15101206735) (lf 1153060609606779068)) (node (node (lf 100615582834823) (lf 15772336214) (lf 100615582834823) (lf 100615582834823)) (lf 846776247694688404) (lf 1117015867454570648) (lf 3195163)) (node (lf 999887088542466190) (lf 11732417495893935570990) (lf 1585320401457348640) (lf 3457353))) (node (node (node (lf 2751537159) (lf 9664225296) (lf 2751537159) (lf 2751537159)) (lf 10920940888539839889416) (lf 1925327) (lf 1153051262549885104)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 14295916691) (lf 17249018081)) (node (lf 1261025489527668744) (lf 9076653868811560468630) (lf 53332555767885) (lf 3457321)) (node (lf 1843361) (lf 1441187619047604256) (lf 15906709701) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 5704818693) (lf 1612349146315407398)) (node (node (lf 756688309946753156) (lf 15771828248) (lf 756688309946753156) (lf 756688309946753156)) (lf 1433773) (lf 5436465223) (lf 16712130743)) (node (node (lf 12147957909) (lf 116561118134336) (lf 12147957909) (lf 12147957909)) (lf 11879653521) (lf 1761367) (lf 3547567)) (node (lf 10805797013) (lf 11658630518499585720364) (lf 14832804045) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 11342749829) (lf 117661570228418) (lf 1941613)) (node (node (lf 96216999387271) (lf 14228414548) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 14966972559) (lf 16980598971)) (node (node (lf 47832446984211) (lf 2031683) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 136903762043093) (lf 3326229)) (node (lf 990895282853150860) (lf 139100905971885) (lf 15101321431) (lf 3473729))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 1477237857751449608) (lf 16040714415)) (node (node (lf 6493974569610265067656) (lf 11274838056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 123709085556881) (lf 7449862207)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 34638307581975) (lf 6241869851) (lf 3211553)) (node (lf 999903581216882830) (lf 12953575607) (lf 123710025212121) (lf 3195211))) (node (node (node (lf 2751537157) (lf 123154966773776) (lf 2751537157) (lf 2751537157)) (lf 97318121824393) (lf 1679437) (lf 811091)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 11215841098488869093392) (lf 1744981) (lf 1157563659344150720)) (node (lf 119307817394325) (lf 4094124059) (lf 12839366271999406669900) (lf 3195179)) (node (lf 12953329809) (lf 1153027620231151792) (lf 129757943185604) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 13758931077) (lf 1908905)) (node (node (lf 95117487743109) (lf 11275624488) (lf 95117487743109) (lf 95117487743109)) (lf 1925295) (lf 6375989319) (lf 1153058410315186392)) (node (node (lf 117110136316053) (lf 15772155968) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 1540282755446358038) (lf 3293453)) (node (lf 12684845197) (lf 12953559227) (lf 1826911) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 7047012421) (lf 1941709)) (node (node (lf 13892706439) (lf 15033720928) (lf 13892706439) (lf 13892706439)) (lf 15906218149) (lf 6510223439) (lf 1711436586065690716)) (node (node (lf 10256777044238889312262) (lf 117661971955796) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1387141674136125460) (lf 136903762043033) (lf 3326231)) (node (lf 12819062935) (lf 1564735) (lf 1008928926708973774) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 745551) (lf 17248919729)) (node (node (lf 7674638256168252850312) (lf 123156577386536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 1728595) (lf 210014103650366)) (node (node (lf 14429905047) (lf 2031851) (lf 14429905047) (lf 14429905047)) (lf 1396149973036613654) (lf 14832853203) (lf 3178789)) (node (lf 53330676293657) (lf 864796144299327662) (lf 123709890961569) (lf 3342667))) (node (node (node (lf 2751668233) (lf 10200834072) (lf 2751668233) (lf 2751668233)) (lf 128104447385737) (lf 6241755205) (lf 2056439)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 1531274456545771540) (lf 3227907)) (node (lf 972865490711134356) (lf 16845873339) (lf 139103322218715) (lf 3326251)) (node (lf 12953329817) (lf 1153027620096835744) (lf 129757942939812) (lf 3391835)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 10773132750418941878306) (lf 5839118407) (lf 893035)) (node (node (lf 11610988677) (lf 12215148598) (lf 11610988677) (lf 11610988677)) (lf 3288703013) (lf 14027448519) (lf 140754200363224)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 119311441649815) (lf 3440913)) (node (lf 12684894357) (lf 16980091067) (lf 6510338135) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546759) (lf 7047012361) (lf 15906480301)) (node (node (lf 44533509398537) (lf 1925283) (lf 44533509398537) (lf 44533509398537)) (lf 8707709976289488437388) (lf 5436448785) (lf 141304224768189)) (node (node (lf 118207768879251) (lf 16644735060) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 136904298930329) (lf 3473689)) (node (lf 14966841499) (lf 4362592311) (lf 53332689952801) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 1794253) (lf 1153052362330144944)) (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 6107619411) (lf 141304224751809)) (node (lf 13745439023113) (lf 1107989974220161190) (lf 1810525) (lf 3309863)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 9445746397716005126304) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (lf 1044928033423917192) (lf 14832771277) (lf 2056419)) (node (node (lf 10182981059645083369476) (lf 117659958689846) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106114751766697) (lf 117112149942421) (lf 3318163)) (node (lf 155035032051730) (lf 1548349) (lf 16980353243) (lf 3309873)) (node (lf 15101075617) (lf 680003) (lf 7047012391) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 319523) (lf 1859779) (lf 1612349146718289958)) (node (node (lf 756683911430455428) (lf 117657945423896) (lf 756683911430455428) (lf 756683911430455428)) (lf 385059) (lf 14832738445) (lf 1728691)) (node (node (lf 14295408787) (lf 138550679928886) (lf 14295408787) (lf 14295408787)) (lf 11879686289) (lf 972894631594852500) (lf 3482023)) (node (lf 1794203) (lf 68723839311925) (lf 15101305037) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 11611218085) (lf 5839118407) (lf 1958123)) (node (node (lf 1215997189231337478) (lf 1335363) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 7315234853) (lf 16040714439) (lf 1007707)) (node (node (lf 30238247673863) (lf 876611) (lf 30238247673863) (lf 30238247673863)) (lf 12550856883) (lf 9076798002144061472918) (lf 3178773)) (node (lf 990879889287708812) (lf 139101174472877) (lf 123710025195735) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 3691307015) (lf 1477237857751449668) (lf 909391)) (node (node (lf 114908697059465) (lf 98967321215016) (lf 114908697059465) (lf 114908697059465)) (lf 4228243495) (lf 123709085573265) (lf 1139548160517701820)) (node (node (lf 118207768879239) (lf 16644751446) (lf 118207768879239) (lf 118207768879239)) (lf 103366241058964) (lf 1117015867454554264) (lf 3277083)) (node (lf 999903581619568790) (lf 106115691405495) (lf 12986944728738600452128) (lf 3490121))) (node (node (node (lf 13745036271621) (lf 13087408144) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331929608) (lf 1794243) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 14698602707) (lf 17249018049)) (node (lf 119307280507029) (lf 1531963) (lf 68725987057749) (lf 3506473)) (node (lf 10805780625) (lf 1441187618913386528) (lf 15906709669) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 11953868503918561476612) (lf 1908841)) (node (node (lf 1155085) (lf 16644243480) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 6376005711) (lf 16577650871)) (node (node (lf 14295441557) (lf 117660629778496) (lf 14295441557) (lf 14295441557)) (lf 12953460881) (lf 52232641470535) (lf 3358983)) (node (lf 14832378011) (lf 11658900736126696767532) (lf 16980353237) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 113263053914246) (lf 68726792233005)) (node (node (lf 11745239183) (lf 14362001443) (lf 11745239183) (lf 11745239183)) (lf 15906250925) (lf 16040714383) (lf 16846119099)) (node (node (lf 47832446984199) (lf 2031811) (lf 47832446984199) (lf 47832446984199)) (lf 33538661720085) (lf 119311441764505) (lf 3211543)) (node (lf 12819112087) (lf 16980091061) (lf 15101321423) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 1477237857751433224) (lf 131407344681134)) (node (node (lf 7674566190327676371080) (lf 13087604776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 14027432081) (lf 210014909087838)) (node (node (lf 118209782145171) (lf 16644833376) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036711974) (lf 6376087635) (lf 3244321)) (node (lf 1318945) (lf 12953575599) (lf 123710025179345) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 9664552976) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 5436448837) (lf 811059)) (node (node (lf 46732801122323) (lf 15772057652) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 51132995625029) (lf 3162371)) (node (lf 119307280490633) (lf 94905178124558541550665754) (lf 12839492374438441861196) (lf 3244331)) (node (lf 15100813457) (lf 1153027620231151776) (lf 129757943185572) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 14295801989) (lf 16712016041)) (node (node (lf 112709673787525) (lf 12080021539) (lf 112709673787525) (lf 112709673787525)) (lf 1532067) (lf 7449731143) (lf 140754200477928)) (node (node (lf 12147925125) (lf 16644571200) (lf 12147925125) (lf 12147925125)) (lf 3959857203) (lf 1540278906820018198) (lf 3211535)) (node (lf 14832328845) (lf 139101174472891) (lf 53332690034775) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 4765294601) (lf 1941677)) (node (node (lf 13892968591) (lf 876579) (lf 13892968591) (lf 13892968591)) (lf 12684992653) (lf 5436465169) (lf 1711436586065690684)) (node (node (lf 10256777044238822162438) (lf 123159530176596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387137825643986964) (lf 136904298930389) (lf 3375385)) (node (lf 14966546583) (lf 35738356244535) (lf 1843297) (lf 3227973))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 819750800901554310) (lf 12175328519692063703106) (lf 17248886993)) (node (node (lf 7674638256168252833928) (lf 11275165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 5839167571) (lf 1720442135247568958)) (node (node (lf 118209782145159) (lf 16912449643) (lf 118209782145159) (lf 118209782145159)) (lf 11437260579116744491030) (lf 14832853147) (lf 3227941)) (node (lf 53330676293649) (lf 1581121) (lf 9445746397716005191888) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 7315497029) (lf 2023651)) (node (node (lf 46732801122309) (lf 12214362166) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 1531270608053633044) (lf 3252619)) (node (lf 972861642219094152) (lf 12819325083) (lf 15101305051) (lf 3178801)) (node (lf 15100813465) (lf 1597507) (lf 7449944163) (lf 3178845)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 10773096719422698307588) (lf 647239) (lf 909419)) (node (node (lf 13758472325) (lf 12885426211) (lf 13758472325) (lf 13758472325)) (lf 4094042157) (lf 14966989007) (lf 2056315)) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 92484965266054652776169490) (lf 9076798002144061571270) (lf 3457297)) (node (lf 14832607393) (lf 106115557138605) (lf 6510338127) (lf 3178813))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 3691323431) (lf 7047094341) (lf 16980484301)) (node (node (lf 82208726765350394861289480) (lf 2031651) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1433647) (lf 53331750395921) (lf 139105067049149)) (node (node (lf 10268893319) (lf 138552693194836) (lf 10268893319) (lf 10268893319)) (lf 103366241173668) (lf 1117015867454570708) (lf 3490073)) (node (lf 12819030159) (lf 4362592303) (lf 53332555735073) (lf 3375433))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 57727649128487) (lf 1925325) (lf 1071986469257216176)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 5839151123) (lf 17249050849)) (node (lf 1261025489527685140) (lf 1107989974220161174) (lf 53332555817045) (lf 3375401)) (node (lf 1319065) (lf 1441187619047702576) (lf 9445746397715736690848) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957384) (lf 15906513101) (lf 2056403)) (node (node (lf 10268876947) (lf 123157516910646) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 121510599237829) (lf 3326211)) (node (lf 155037179535378) (lf 35738222026805) (lf 123709890928845) (lf 3326257)) (node (lf 123708011454617) (lf 811075) (lf 7449894983) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144a4aec4210a25 0x1b1a4afc4270b36 0x258e1be89618b1e 0xd6e1ad867b06c5) (w 0x1cec1b1c8371015 0xd1a4b3c5c512cb 0x8be08b822f0756 0xd1a4b4c32106bd)) (q (w 0x1b4a4b5c1170452 0x135c28a496d8d42 0xac415981a492df 0x1ad433484f292e3) (w 0x25d633486d292e7 0x1cdc38887e90a31 0x28a4bcc16312ef 0x3d419a497b890a))) (q (q (w 0x1fa24bfc31512fb 0x260e3df89819096 0x1084308844b0a32 0x18243378352930b) (w 0x1c1c385881b0f2e 0x8fc28c87ef0fe2 0x1e3a383c4210c22 0x262639b89879096)) (q (w 0x262e18a815f06a2 0x210441f498d81ea 0x1ad44c8c809131f 0xd3a4cac5c51327) (w 0x87c14583c30472 0x1bc437b87550ede 0x265e00286ef0dea 0x1b024ccc12b02bd)))) (q (q (q (w 0x2676355899b8c66 0xd424cfc9810e6d 0x213c3cb86d30cd6 0x1fb43f887050e16) (w 0x16bc2d4846a9343 0x269633885149347 0xd424d3c67f0a09 0xca41ea49a9862a)) (q (w 0x135c27a49ab8656 0x26be4258848935b 0x4fc00b49b1907a 0x19e429349b38272) (w 0x18cc47945218a42 0x26d633a86c08a4f 0x26de4a881f11231 0xa624dcc1eb02f1))) (q (q (w 0x14124ddc3c9079e 0x212c3ee49bd822a 0x245a4e0c7e9137f 0x1ea24e1c94f03e2) (w 0x20ec3e649c59082 0x27264258806938f 0x27362e489cb9092 0x19ca4e7c9c109ed)) (q (w 0x5ca416c711105a 0x20dc3c349d183d6 0x206c41587ee93a7 0x275e4c3878293ab) (w 0x20244ecc8410fbd 0x232c30b891693b7 0x277e31985ec93bb 0x170c4e4c9c90fd1))))) (q (q (q (q (w 0x278e4e4851293c3 0x203a4f2c7110f05 0x279e3d7880f9022 0xd7a4f4c9c50f09) (w 0x1e1419b49eb8d1e 0x20dc3f049ed8e06 0x27c633486ce93df 0x20224f9c70b10a5)) (q (w 0xef436949f59082 0x27e642587a693ef 0x20f23a2c83b0e89 0x1cbc09849fb9096) (w 0x27fe4c387a693fb 0xd02500c1df0385 0xbf414c4a038cf6 0x281e18583f4940b))) (q (q (w 0xcda504c1df0389 0x1b6448c4a0b862a 0xcc2506c6d30d42 0x19ac3674331862a) (w 0x284631986c8941f 0xa0237ec6fd0e65 0x200c3e947338456 0x284e14584570ee6)) (q (w 0xd8250ac68b0d31 0x1a3434c4a17849e 0x286e19283409433 0xd7a50ec223068d) (w 0xe8c3624a1f876a 0x15741be86c49443 0xa2c38087749447 0x289627085048eeb)))) (q (q (q (w 0xd6a513c9750a25 0xebc3624a29849e 0x28b635682989457 0x239a517c1df02e5) (w 0x1412518c10d021e 0x1c0439a4a338b1e 0x28d615582988e6b 0x5a51bc8410f09)) (q (w 0x1b22497c8c1125e 0x28ee2c88a398c72 0x28f63f288110f15 0xc5451fc4f7066e) (w 0x290e4ed85ca9483 0xd6a522c3af0681 0x27e44244a478496 0x13e2525c3e51493))) (q (q (w 0x20443f24a439486 0x293e2b38890949b 0x29460fb81f51221 0x294e106820f04f9) (w 0xf3c1e482af0531 0x29562d685208793 0x1b4a52bc84b1029 0x1a1c1b04a598d4e)) (q (w 0x19c427b4a5b8cf2 0x1dce3b9828a94bb 0x712515c5891455 0xc043324a5f830e) (w 0x19d43624a618c76 0x29964ba851494c7 0x50c45889211365 0x299e34783609367)))))) (q (q (q (q (q (w 0x29a61078211113a 0xfd2522c3211489 0xf82535c1f50752 0x274c4214a6d93fe) (w 0x1ae2537c33513a7 0x18b42f74a7193a6 0x261c41e4a73842a 0x1a841de86b9069e)) (q (w 0x11ec23f85ec94eb 0x29e61de834e94ef 0xd3a53dc7a707c1 0x20fa53ec3bd14da) (w 0x29fe1f089c5938a 0x2a063c288410ec1 0x1eaa541c10b02f5 0x16d2542c763106e))) (q (q (w 0x29c419945598ab2 0x2a263388334950f 0x289a545c21504c5 0x1c14385884f0fe2) (w 0x16741a787930f2e 0x20dc3f64a27877a 0x144c547c84f151b 0x289c335867113ee)) (q (w 0x20dc3e14a278b3a 0x1134548c80b0f87 0x1e4a54ac5c91527 0x2a5e4278793906e) (w 0x215a54cc6d3069e 0x20d437a4a9b80e6 0x2a7e002876f153b 0x1d8a550c3ad0531)))) (q (q (q (w 0xe6c5504aa3906e 0x1454e87ce9543 0x264c2e04a9d88ae 0x26464c886b89327) (w 0x1e3c1a94aa58b96 0xc541994aa78e22 0x2aae19083429553 0x1f02556c59d0a25)) (q (w 0x1a6a557c7df1082 0x1fc1404ab18a82 0x2ad60c3855a9567 0x2ade0c3857d0ab5) (w 0xd0255cc63f0bdd 0xc541a74abb86fa 0x2afe118833e957b 0x2b061ce83b10531))) (q (q (w 0x1b4a561c22b0bdd 0xddc1ea4ac59396 0x1efa1bbc1cb038a 0x1c0437f43d5930e) (w 0x17bc32a82808dff 0xac414c47018456 0x25a41a1834107a2 0x203c2e04ac78642)) (q (w 0xd7a565c8531593 0x260441e4acd879a 0x2b4640887f0959f 0x41450d4ad38f2e) (w 0x2b5619382989437 0x25b256bc1171489 0x213c2e286b907b2 0x1c1456cc807107a))))) (q (q (q (q (w 0x144c3f487ed0e22 0x2b6e2b386a109ae 0x2af20bec0db02f9 0xef454c4add877a) (w 0x2b8635086b895bf 0xfba4fac9f50f09 0x279c1f04ae3878e 0x1712573c5c515cb)) (q (w 0x210c35a49e393c6 0x2ba627a87e10e0a 0x144a575c37d07e1 0x29fc35c4aed89ae) (w 0x27a64f483e095df 0x26442e24af1866a 0x2bd64e485c495e7 0x1ada57bc52d0d29))) (q (q (w 0xe1c1f389c5938a 0x2bee569835295f3 0x2bf609583150a32 0x1d9c3e3c8110f8d) (w 0x2c060f081c695ff 0x26ea3a0c70d0e81 0x78c1fa83f3074a 0x26ec1ca83ee9607)) (q (w 0x78c58182fd0532 0x2c1e0908162960b 0x13e4584c9ef1085 0x17c431684090d6a) (w 0x19a427a4b0b8bde 0x210c3f28b0d8d72 0x1e1c3c587050e16 0x1bdc37a80048e17)))) (q (q (q (w 0x1bde10a8b0a8deb 0x1c1638287e109e9 0x1ae419a88430ce2 0x2abc22447878e16) (w 0x8542fa47e189f2 0x13d44e08aac8fcb 0x134c32d4b0f89ae 0x259e4b381649623)) (q (w 0x1e1a589c185038d 0x57a58ac0f5070e 0x11dc35a4b178242 0x2aee0748aba9633) (w 0x18c258dc2dd07c9 0x115c3e586f11042 0x2c7e07484f8963b 0x1d8a590c321067d))) (q (q (w 0x1c343b4436386c6 0x1da638687988ec7 0x282a3ccc1850355 0x1c343c64a0b81ea) (w 0x1e3654f828a8e1b 0x1ad254fc7c1088d 0x8c45904b238c5a 0x2c9e54885ca964b)) (q (w 0x2ca6335870b0669 0x2c5658a838701ea 0xfaa595c8cb118e 0x1dbc1454b2d839e) (w 0x2cbe337834e8edf 0x20f427a86690d69 0x1d42254b318fba 0x1f3e3e784569667))))))) (q (q (q (q (q (q (w 0xa6259ac3930531 0x1ae259bc3ab0732 0x1f7c41f84f30cd2 0x210439c47df8e06) (w 0xdc1a04b398f0a 0x2cf601780889677 0xcda59fc2b10681 0x1b6434b4b4181ea)) (q (w 0x1f1641587c49687 0x26415e4b458e7a 0x2d2655784f6968f 0x29e45a5c66b13ed) (w 0x1c46388878f1092 0xf925a6c6410d8d 0x7e40e54b4f8f56 0x1d4038885c96a3))) (q (q (w 0x2d564b285ca96a7 0x19042f74b5782ca 0x2d6e20484f696b3 0x58a5aec66b0da5) (w 0x1ce25afc3551312 0x15942794b6193b2 0x1bc4377800496c7 0x1bc61898aba8ddf)) (q (w 0x1d9255dc9810f05 0x2d9639e87659056 0x26645b3c99f0a2d 0x1b3a5b4c4d70256) (w 0x145a4f9c7f113e6 0x4ac18a8b6b95f6 0x2b6e2ce8ada96db 0x2dbe27a8b6102bd)))) (q (q (q (w 0x2d025b8cb6109e9 0x58a5b9c2050412 0x1e8c1e24b75824e 0x2de607a8b0e96ef) (w 0x1eac39dc8370e75 0x2df6193837a96f7 0x2ab25bfc59d13c5 0x2ce419b4b8189ae)) (q (w 0xf9c4fc87e89707 0x2e1618a835293f3 0x2e1e074855d0a09 0x145a5c4c4170be1) (w 0x1d40b14b8b8ce2 0x1a841de8aee971b 0x2e3e037897895df 0x2af25c8c0f102c9))) (q (q (w 0x14b434d4a6d94da 0x2e560c181a89727 0x1ae25cbc09901a5 0x1e1441f83350cd6) (w 0x1e1640487038e06 0x29b23a1c8390e85 0x9ac2f7483f870e 0x29b64e485c884d7)) (q (w 0x2d140b14b998a32 0x2e7618380d29737 0x72a5cfc4170a15 0x5920c7c1cd031e) (w 0x16744694ba180ea 0x139419486889747 0x2e9e0c180e6974b 0x14ec34d4ba9820e))))) (q (q (q (q (w 0x2eb64f385ca9757 0x33a5d7c5350d35 0x212c3af4bb180fa 0x3523c7c78f1767) (w 0x61c0d44bb58106 0x2ee60ef8174976f 0x13d25ddc76906ad 0x27a41994bbd81d2)) (q (w 0x1c2e385833893d3 0x148a5dfc1df0395 0x17c0b84bc189c2 0x115c4e387fe9787) (w 0x271e0498bb08fff 0x2e25d8c3730765 0x60c0e24bc585aa 0x2f2617583e6978f))) (q (q (w 0xd5c5e5cad30a2d 0x2cd61cf8b3486af 0x2ed25e6c2330685 0x14ec34a4bb5861a) (w 0x2f464eb8334979f 0x2f4e1f289ff06a9 0x2f562f884830bdd 0x17625ebcaff0895)) (q (w 0x2c242794bd9893a 0x13842834bdb8d76 0x2f7e0a0835e97bb 0x99a5f0cb6502c9) (w 0x199c36b4be380ea 0x2c9414c4be58c0a 0x19b43024be7966a 0xbdc59a4be98a2e)))) (q (q (q (w 0xcfa5f5c3f307de 0x19ec2f3c6c30bce 0x2fb634e86990cea 0xcfa50ac5311429) (w 0xabc36186810556 0x2fc605780d497df 0x1a625f9c837109d 0x1b9434b4bf58a6e)) (q (w 0x2fe6557844e97ef 0x2c825fdc6e91429 0x147a59dc3211676 0x24ba5fec4e70b4e) (w 0x213c4b64bff829e 0x1fa23f6c7ed106e 0x270427a47e99766 0xe9414c4bb392de))) (q (q (w 0x27ec40a4c01872a 0x27ee4ea8516902b 0x2f9a40ac8150c09 0x2f9e1ae83c70796) (w 0x300e02c805b06c1 0x284a602c2b30359 0x1822603c6470c92 0x260c2254c098cda)) (q (w 0x26b44e085169817 0xd0a606c4d70842 0x303e088817b005e 0x1822608c68d0d35) (w 0x1fc43378811103a 0xfd41e58c008fe3 0x30045714c1387e6 0x304c18282f90532)))))) (q (q (q (q (q (w 0x145c3f8835695c7 0x27964f288488fe3 0x21225f9cbf31031 0x23bc4d14849937e) (w 0xc144dd49a391ca 0x206a4dfc3ef07ea 0x16b42ef481b9056 0x13142d585de982b)) (q (w 0x169c2bb85da982f 0x306e2f485069833 0x30760bc802d02e9 0xfca60fc10d068d) (w 0x2cd44dd8c21859e 0xc0c4dd4c23873e 0xb6a612c3ef07ea 0x308c4dd82f7015e))) (q (q (w 0x308e612839f166a 0x309e1da812106bd 0xa62614c6810681 0xfd41e383cb060a) (w 0x302428b4c2b87de 0x30be2c486c4985b 0xdea618c3c70531 0x14ac5e04c33830a)) (q (w 0xb401783469783 0x30de31685f2986b 0x28d261cc6330d85 0xd1c1918a3585a2) (w 0x141a61dc3f50682 0x1a1419f4c3d822a 0x31063428342987f 0x1782621c4e11879)))) (q (q (q (w 0x1bfc0024c4588fe 0x311e039844e8dff 0x31261be83b507dd 0x30861e58c2106b9) (w 0x1a72625c4210fe1 0x2bc0e54c4d8c26 0x25a41698360989f 0x292436a4c518642)) (q (w 0x1ab4628829898a7 0x2cfc1a14c558cea 0x315e5a4844a967f 0x316611b83b506b5) (w 0xf8c3d8c7b30f61 0xb540e543e390aa 0xd6a62dc3d306b6 0x134406b4c5d859e))) (q (q (w 0x318601981ac98bf 0x332563cc51158d 0xfca631c04f00a6 0x1a5a632c1f11376) (w 0x15c1ae4c678c26 0x31ae21b84f698d3 0x141240cc8371031 0x16542ed4c6d8b02)) (q (w 0xe9c1cb829898df 0xf2c62e83f298e3 0x2ece26b8bb298e7 0x5d263ac0310a0d) (w 0x1a843684c778282 0x31ee33e85f298f3 0x18943614c7d8d82 0xfbc1a08c3b0d02))))) (q (q (q (q (w 0xd44bd4c3b8746 0x2f160298bc492f7 0x1ac2129c20f04a5 0x189c32746b18c56) (w 0x10b6201842c8c9f 0x13aa217c403085d 0x100420c44eb880a 0x95e10782568833)) (q (w 0x10c212ac20f04a9 0x83411a44318806 0x31fe3468968846b 0x1a5a57bc68b15ed) (w 0x1a2c5c94c818d1a 0x310e2978c429727 0x18c251ac20d1469 0x81c12446318c3a))) (q (q (w 0xc7e104831e8493 0x87a207c3f9081d 0x814110421f840a 0x876102821c8443) (w 0x271a5efc68d17bd 0xeb45f749c783e6 0x30960f68c2497df 0x308a603c61f180d)) (q (w 0x8144cb4c2383da 0x1bee37d8004932f 0x12379c6f30009 0x1c2401440058df2) (w 0x1be6387804a8053 0x38a025c7130095 0x1c9407147098e46 0x1c3e3b5828a81c7)))) (q (q (q (w 0xa2a389c76d0515 0x1e0418f428b8ee2 0x1c8e3cd836e863f 0x115a1b7c79d06dd) (w 0x1f3422b47258f96 0x1db63e884568ed7 0x115a3b8c7d308ad 0x1f5c24d44578faa)) (q (w 0x15463fa85508937 0x19ca3c0c82f0ce5 0x20cc339479b9062 0x1be642586f88ce7) (w 0x38a384c84b0e11 0x210439140e39082 0x154642085508e47 0x1c7a3c0c8410f01))) (q (q (w 0x20ac025471f9056 0x126e415849a8097 0x1cfa3cdc8370f35 0x2044014473f9022) (w 0x1c863d987208053 0x1c92387c8390e1d 0x20ec37947259072 0x1c4e41d87128de7)) (q (w 0x1d5a3b5c83b0ed5 0x20d43db4757906a 0x1ece41487b88f3b 0xa2a002c8290009) (w 0x20a43b6428b9052 0x1c5640187148edb 0x1caa38dc8030e35 0x200c3a4472b9006)))))))) (q (q (q (q (q (q (q (w 0x1d4640187508e93 0x1fea3dbc8030f75 0x200c40047b99006 0x1bee40186fa8f77) (w 0x1d6a3b8c8030ee1 0x1e943a5475b8f4a 0x1cb63d2872c8e97 0x1dfa3a9c7a50ea5)) (q (w 0x118400b477f8f4a 0x1016202801688c3 0x5a200c401002d 0x24ac00b47a5914a) (w 0xfde1fb80168f97 0x5a201c403002d 0x116c00b4407880e 0x119e233801688b7))) (q (q (w 0x5a3e6c8cf002d 0x242c00b47d1923a 0x1f5649980168fa7 0x5a3ebc921002d) (w 0x220c00b47f591f2 0x200649280168ff7 0x5a401c8e5002d 0x54235401790ce)) (q (w 0x2046454846a802b 0x11aa005c00b08d5 0x22f440840118022 0x1e9610187a488d7) (w 0xfda3e5c8bb0f95 0x84c20343f7914e 0x1f3644a87cc880f 0x1f4a3e8c8ad0fa1)))) (q (q (q (w 0x23143ea47d39142 0x1f5e45887d68fab 0x1fea3fac89d0fe9 0x22d440047fb90ee) (w 0x200e44c88029003 0x1c0200bc85b002d 0xc5c3c647018c2e 0xcec19a821b0632)) (q (w 0x4400a892e9023 0x24ba414c9550016 0xd42415c1450276 0x20c642a882f8ed2) (w 0x20ce31a84cb0cb5 0x146426f84230de9 0x8a41a148358a2a 0x139420042298642))) (q (q (w 0x20e628589bd106f 0x20ee0a2813b0f99 0x1b22420c9a112dd 0xc0c618484b8b1e) (w 0x216e1fa83ef05ee 0xbdc433c3cb07e5 0x33242dc85b18e2 0xcfa441c2d105ae)) (q (w 0x136454e48a5806e 0x2d8427c48a989b6 0x2c9c22748bd82ca 0x276452e8334919f) (w 0xabc51648e5946e 0x1e1a157c6c90d8a 0x14b434c47879652 0x9043c648f98d16))))) (q (q (q (q (w 0x5544b4478d8476 0xc0c17b82989217 0x248609186f4923b 0x2962492c3b507d5) (w 0x37c0bf492b8b32 0x58c1a6826681bf 0x81c10282629267 0x16c42738ab6945b)) (q (w 0x5340734a598d56 0x4140c1832509d2 0x2a762af845694bb 0x23044aa891d10e1) (w 0x1d8c3a08932956f 0x4dc00287309267 0x24ac4e585c4964f 0xd42594c55f0b32))) (q (q (w 0x320e0918c31863a 0x1a3c19081551599 0x16642e24c85920a 0x25d427a4c878abe) (w 0x202440389d9135e 0xa2c3d04c898b8a 0x1439443918722 0x322e0f088628f43)) (q (w 0x1412646c23f0c11 0x16c44144c8f8236 0x543e94c918b66 0xd3a649c00b0022) (w 0x157427a4c958cd6 0x326604c80cc992f 0x172a490c1271241 0x1e7c1c64c9b8ace)))) (q (q (q (w 0x327631186b4871b 0x24ba64fc6a50d71 0x2ffa650c14d02a6 0xb143684bff82ae) (w 0xfe42794ca38586 0xb1436a4ca587fa 0x3a40b24ca78586 0xb0464a8ca29953)) (q (w 0x1c3c3bb4c958586 0x1f62177c2ef1957 0xc841a047d98e4a 0x32be39a8456995b) (w 0x115a658c66f0c11 0x187464e477f8efe 0x81c1028264993b 0x32d614f86ba9967))) (q (q (w 0x3f265bc381193d 0x11c30447a18f42 0x1a407981649973 0x1be637c87369977) (w 0x32f624a84990c09 0x32e265fc3a31959 0x1bd43bd4cb9808a 0x330603a82648ef7)) (q (w 0x1b3a661c3a31641 0x1b4a662c6230c3e 0x33261dc8cc78d52 0xf82665c4e10a11) (w 0x1d42264ccd86fa 0x172424886ce999f 0xee41f04cd18b3e 0x335625a844c99a7)))))) (q (q (q (q (q (w 0x10023d0c0d90f41 0x13042274cd78076 0x2dd60308b7499b3 0x13d266dc02304c9) (w 0x1ad2070c0ed01c2 0xa8465a4cdd8c62 0x337e2048cca996b 0x9a2670c11d0fa9)) (q (w 0x3342671c16516ca 0x46c2844ce58cce 0x1b4a674c4e119cf 0x83466b4ceb876a) (w 0x324e48a8c9299af 0x2182676c0a9017d 0x167c3694cef861e 0x33ce35486d099e3))) (q (q (w 0x13240e2819701a5 0x54c05580110b66 0x2c426480d2832f 0x11bc239897299eb) (w 0x26431d82bc92e7 0x30ce3568c3299ef 0x1dca669c38119a5 0x1f5a67cc2df05ca)) (q (w 0x251400a800b0022 0x2a46548844e99f7 0x2a141334cfd8b92 0xdf45704cff87ca) (w 0x1a3c5ff85229a03 0x2a4e54985ca9a07 0x332a682c2410c11 0x204c20487411952)))) (q (q (q (w 0x284a654c5c919fa 0x1eac1f04cc99992 0xf4414c4d078e76 0x342e5bd81649a13) (w 0x20a2629cc5307c9 0x32ea686c5910afa 0x1ab43634d0f8e82 0x328464885209a23)) (q (w 0x26bc5a583509a27 0x1f142274b4b930e 0x46c6564d158e7a 0x26bc3694cad8742) (w 0x346611f82649a2f 0x1dca68dc6ab1051 0x24c0694d1d8786 0x348651d88289a3f))) (q (q (w 0x2c426481e1019d 0x29fe53f8ae09a47 0xf92692c6ad0d85 0x2d941324d279a16) (w 0x34ae3508af29a53 0xf82696c769103d 0x16643b849c5938a 0x16643e74d2f8b3e)) (q (w 0x14b42824d318b3e 0x215436a4d3389c2 0x16c42d98c929a6b 0x99c5b281629a6f) (w 0x6fc0d780ce96cb 0x2fac16c8b34835f 0xb660f68c251846 0xa625f5c5670b89))))) (q (q (q (q (w 0xcfa611c30505f2 0x172269cc211041a 0x34f60b28d3b92ca 0x170269fc567120d) (w 0xe841a34a919522 0x350e1d08d389a83 0x35163d3898706a1 0x2d3a5a5c3bd1695)) (q (w 0x1e9c1f24b4f8e76 0x99a5a5c3bd1696 0x8fc67f436386c6 0x17144ed84f49a8f) (w 0x2296452834093b7 0x1b3a6a4c9af0da1 0x1b3a6a5c5c51396 0xaac0664d4d8d42))) (q (q (w 0x354604d81ac9a9f 0x354e17d80af01a5 0x355608d8b370681 0xbb26abc0ab0199) (w 0x1c466c477f8efe 0x356608d834499b3 0x147a6adcca51235 0x32f42e44d5d8836)) (q (w 0x32ae65582ec997b 0x357e1dd8245069d 0x1bec490824706a5 0x18126b0c7730ede) (w 0x32f46b1c491091a 0x359617483e6997b 0x1ac26b3c3870d6d 0x14d434c437986f2)))) (q (q (q (w 0x17226b5c68b1ad3 0x2e26b6c1d30982 0x16a40e381c505ae 0x1b6c34c40b988c6) (w 0x4e409f87cc9adf 0x35ce36f86c09ae3 0x219a6bac5810a15 0x30ac1cb8c711846)) (q (w 0x35de0a481749857 0x35e656888530da1 0x17d26bdc051085d 0x108454a4d7d8c5a) (w 0xd8402781769aff 0x360e33485149b03 0x27262e289c90a29 0x30aa6c2c66915e5))) (q (q (w 0x1f40bd4c2b8dc2 0x362605781c29b0f 0x1a6a6c5c6dd0d31 0x1f441d4d8d8c26) (w 0x363e4c0895c9077 0x36460a48a5b0a49 0xea41f783c90d85 0x102461b43c99606)) (q (w 0x148c252842e986f 0x13a46cac5251b27 0x4fc0bc4d978d16 0x5ea6ccc07703ce) (w 0x5d26cdc175009a 0x19dc2f84d9d8286 0x3026604895c9b3f 0x368631b82310bdd))))))) (q (q (q (q (q (q (w 0x1a1c36385eb0a11 0x17026d1c3410d02 0xf4c5ef4da5900e 0x36a62108ada9b4f) (w 0x36ae085807d02e1 0x36b605782cf0199 0x36be0a581510f99 0x14926d8c11d1799)) (q (w 0x4143e64db389c2 0x47408487cc9b6b 0x1a346348c7e9b6f 0x1b646334c698642) (w 0x18b425986609b73 0x36f621085189b77 0xd6a6dfc05704a9 0x24745814dc1846e))) (q (q (w 0x15c3e64dc3872a 0x37161af835d01ca 0x1bfa562cac50b89 0x115c41a81250252) (w 0x26d46dc48358f9e 0x27543044dc78c66 0x372e20485029b93 0x2f326e1cdc31849)) (q (w 0xe7c55f4dcd822e 0x7b448e83ea873f 0x373e2958a24957f 0x2fa26a4cd491079) (w 0x9525f4c98114ae 0x1efc2264dd1859e 0x37562c086c89ba7 0x2c92100c20110b5)))) (q (q (q (w 0x55c6d9485b8756 0x376615680cc9baf 0x27226dac1171b69 0x376e2b0859709ba) (w 0xe2465accb507cd 0x152c2a784f49bbb 0x81c104834e8a9f 0x378609585169bbf)) (q (w 0x1e026f1c3150669 0xe42824de58d42 0x2045414de78a06 0x9fc18488649bd3) (w 0x32926f5c05f00e2 0xc9466b4ca58ace 0x1b126f6c3470682 0x7540af4def8752))) (q (q (w 0x16741de89a09be3 0x186464688cc9be7 0x206c1ff83fb0c1e 0xff41fd8de09beb) (w 0x28f651e83349bef 0x17726fcc5391379 0x72a6fdc6df09a2 0x8ac1a34dfd816e)) (q (w 0x380625985d89bff 0xfda5ecc5ab17b1 0x1314701c0150016 0x177c25181ca9c0b) (w 0x382615a82349c0f 0x5d2705c3a90d91 0xfec6464e0d83d2 0x132c7024e0f87fe))))) (q (q (q (q (w 0x37f62d78dfc9c0b 0x2e02417c82f0fe5 0x13cc48f87dd1302 0xfe41fe83fb0a6a) (w 0x6b401581729c23 0x183c34b402b8216 0x38560f483ee9c27 0x129629184a50a49)) (q (w 0x385e29e81ff02e9 0x3866345852d0a45 0x5c2617c6db185d 0x141a70dc1e70106) (w 0x383a70ec5050902 0x35141f04e1f8c22 0xf92711c3871c43 0x24a47024e2585d6))) (q (q (w 0x389e35089f69c0b 0x1a72714c7c50895 0x38b629e8e2b8dca 0x38be29e86e90d39) (w 0x146a718c3150f01 0x146e1fe83fb0256 0x146c719c5ad123d 0xff418a86729c6b)) (q (w 0x142a339c6a107fe 0x1642914e378afe 0x295c7074e398a3e 0x1482707c44b0f7e) (w 0x38f60a98e3b8856 0x1a5a71fc68b1b19 0x14b471c4e418d16 0x19ca721c68b09c2)))) (q (q (q (w 0xff407a84f7149a 0x1a2c5d7467387f2 0x39165c9891a975f 0x1a2c29886e50d29) (w 0x39265a189309c8f 0x17c2725c6330bdd 0x329255ccab90832 0x7942ed49c19382)) (q (w 0xff407a84f69c9b 0x27044984e4f87f2 0x19ec11583429383 0x13dc07486190d2e) (w 0x387c46683f907fa 0x393c47187ef1036 0x246c6fb87eb13b2 0x1b9429e88810a6e))) (q (q (w 0x394e03881629ca3 0x2ab272ac23f144d 0x389a72bc3fd07f6 0x1b9c4848e598b3a) (w 0x1b644988aad151e 0x14a272dc3fd07f6 0x43c5194e5d8856 0xfaa519c4e10a5e)) (q (w 0x12cc2e04e5f9376 0x19d433f8e389cc3 0x311662286c89cc7 0x1b02732c13f02e1) (w 0x3812733c6330aba 0x7ac2f04e058022 0x39ae27285049cd3 0xfca701c0111c05)))))) (q (q (q (q (q (w 0x3492736c27905a6 0x24a47024d258c66 0x24a47014e05898a 0x38ee0a38e3a9c07) (w 0x13da737c6e31441 0x16a47014a3d947a 0x39a2738c5af1c07 0x356a739c5870dca)) (q (w 0x17826adc55d0afe 0x1fac4ec8d5b03ca 0x38cc73988810a36 0x2a3471a451b8b2a) (w 0x24c44848e27109e 0x165428d86db0dd2 0x176228dce731102 0x24b428d858703ca))) (q (q (w 0xef41a8451b91ee 0x38ce0958d5b862a 0x39c471ac1e50bbd 0x15dc2ad451b8a36) (w 0x24b4372851a8ab7 0x79437285da8a37 0x38e2738c577125a 0x295c70f4e7389ce)) (q (w 0x146c7388e049ceb 0x381424f8e029c0b 0x146e28d84cb0a36 0x23dc2988e51123d) (w 0x233228dc92d0a36 0x390448f4e039c3e 0x39461c383329c0b 0x5d269ac7691a69)))) (q (q (q (w 0x273436a4e71821a 0x39e60878d329cef 0x23dc71f8e5b123d 0x184c34e851b1246) (w 0x371c2ae8e109cf7 0x1fac4ec8ca51262 0x247c48d8e5b155a 0xfec73d85350a76)) (q (w 0x146c49188f707fa 0x39ee2a0869c9c23 0x14041a14e7d89da 0x1a7473fc22b0be2) (w 0x3a0634b86770cf6 0x37ac1f981cf12f1 0x16746f989090616 0xfec1fe8b6d046e))) (q (q (w 0x1da418a8351076a 0x246c74088e30fe6 0x1fbc6fa850d1cfa 0x146c4918e5b1bee) (w 0x384444088f70256 0x37ae04d80d696db 0x2db47014df5899e 0x23dc6fb87ef1036)) (q (w 0x28425b6ce111102 0x2db47024df7875e 0x238c3398e449c07 0x2db448f8e111102) (w 0x19ce47b86d91262 0x59467c872b01f9 0x1ec43a08cd307ca 0xc00089271146))))) (q (q (q (q (w 0x23dc40f8e1e8003 0x329473a87dc8007 0x19cc19680030002 0x242449883bd03aa) (w 0x248c70186e70db2 0x384444080750a36 0x183c707400191ee 0xfe41fd80750002)) (q (w 0x6708888111ee 0xe30c8ca51c91 0x18645b68b93123d 0xfd207ec001119a) (w 0x73c0ea89090dce 0x25fc07a837d02ca 0x1f9c386874111ee 0x11242608865061a))) (q (q (w 0x246c00187e30f8a 0x2db448f868b01fa 0xfec1fc8e111102 0x4466851b1246) (w 0x594378882c8ce7 0xef40ea86a107c2 0x1b9c36c89091262 0xff433988e30d2e)) (q (w 0x1f7430c88f707fe 0xc3f387410f62 0x446680fd1236 0x22045b6891f0d16) (w 0x19ce28d89231c22 0xc3402f86190e65 0xa02378c07110ca 0x1bc44718a0b042a)))) (q (q (q (w 0x17c0388865061a 0xc3f3870d0ce6 0x233430c80fd1236 0x2db448f868b0002) (w 0x248c47b8e111102 0x128432e40018a36 0x228c65540038cca 0x193432e40fd924e)) (q (w 0x4542978a248a37 0x6000892c8ce7 0x1bc627385b10a45 0xd82395c4e70a45) (w 0x38242f647338652 0x23de34188658be2 0x249e0008c111259 0x5d2512c1451b01))) (q (q (w 0x184c4934b6d83ee 0x1b7c5084927925a 0x32ae3478364994b 0x1a346dc89c11cad) (w 0x248c48f891b0002 0x24b429e85350a76 0x14ec34c4927924e 0x36062c085029383)) (q (w 0x3642701c1150685 0x3646347804f00a2 0x5d2702c68d1755 0x1a346c64e09821e) (w 0x384629a8d8c9c1f 0x387e11581010685 0x8d2722c1f702e1 0x8ac5554e498566))))))))) (q (q (q (q (q (q (q (q (w 0x39d628085f09cb7 0xd4a73ec38707c1 0x543e84e81934a 0x3a0e49d80110016) (w 0x3842742c09b034d 0x16ec54c4e118d1e 0xef43508a7d14ea 0x8ac191833e9d0f)) (q (w 0x28161788a049d13 0x3a2e23c854b08ad 0x3a361e083c31425 0x2652747c5370d29) (w 0x8d2748c5670d42 0x17b41588e938076 0x1b0433e8e958bde 0x3a5e36c86331422))) (q (q (w 0x181430482c90491 0x3a6608d83428493 0x3a6e2b386a11a95 0x344614c8ac11a21) (w 0x3a7607780f70dfd 0x1fea74fc5670fbd 0x22340058011002a 0x3a8e1b882989d43)) (q (w 0x1adc01186ff1d15 0x3a9619986b9066a 0x30ea753c13f145d 0xe2c35c4ea98dba) (w 0x3ab629f81749d57 0x3abe1de859d14c9 0x81c513c421144d 0x2b4426b8de09d63)))) (q (q (q (w 0x14dc3cb88751156 0x22cc53c84210a7a 0x3ace10482071d62 0x394610282091ca1) (w 0x1cc6ef878f04c1 0x2c1442c889b1126 0xb441da8dc3079a 0xdf41fa83ef05ba)) (q (w 0x81445c8203040e 0x2c1656e889e8f1f 0x135c416879b15b1 0x22bc455859d0ace) (w 0x1a845dc85350a76 0x1e6e44f820b0412 0x201a56cc76b13f9 0x1b644614eb59b1e))) (q (q (w 0x1e6e07486e70f36 0x2db275bc6171125 0x1e6c4598eb98a7a 0x2b7c44d479b81d2) (w 0x50c457859d0282 0x1b9446188b30d42 0x227c10482070db2 0x224a3cdc79b0dce)) (q (w 0x3943d24adf9cb6 0x342275dcb3b0682 0x2a8419f8d098462 0xc8445c820307a6) (w 0x39456b87a49d7b 0x2b5e75e8c7f18d2 0x2b5c5e6814b0f49 0x3af463f832118d2))))) (q (q (q (q (w 0x54408b87a495af 0x341c0af47a581ca 0x10844fd86089a0f 0x183c45788ab09ae) (w 0x1b946408a1517ea 0x27ee346820b040e 0x1cf43b2861104c9 0x814103807502c6)) (q (w 0x4844fd88b303aa 0x227a3d2c7a515be 0x15c75d87a50742 0x22e41018be70642) (w 0x1e9444f868d0642 0x1e9620485f480af 0x314445c8203166d 0x349a4fdc0570d1a))) (q (q (w 0x34256fc06f05d6 0x34220cdc0d50336 0x27ec19f88b90406 0x31fc3468c510642) (w 0x1084304405780ae 0x2f7a4fdc20b040e 0x1b9434c4be7876a 0x21d4684c68d0a7a)) (q (w 0x2b6c44f4d2780ae 0x22ac45784210dce 0x1a6c34b8bab0a6a 0x2b5c461868d0c26) (w 0x349c459805710ea 0x380c2f48c3c80af 0x8141038cc095af 0x15e02b88be9983)))) (q (q (q (w 0x1bc61581ff10e9 0x2164102820704ca 0x22e410186e30402 0x349e26b8de490b3) (w 0x5924f8c9f10a29 0x36440bc4de580de 0x22fc36d8d6a9d77 0x3afe30789fa9d7b)) (q (w 0x2fb41d18a79113d 0x1a7475f881f0ed2 0x22bc10482070db6 0x3af602b889b1d7a) (w 0x22fa760c6870685 0x14f445f4ebd9d7a 0x1b6c45f4ebd9d7a 0xd4c09588ae9d87))) (q (q (w 0xed421083569d8b 0x4ac45583ef09ae 0x288445785370baa 0x1a5c33a868b0d3a) (w 0x226c10482070746 0x3b0c75e887500ae 0x3acc4574357917e 0x227c759ca150d3a)) (q (w 0x226c307835786ae 0x3b1e45f8ec300ae 0x3b0c02b83571135 0x4ac1a94357917e) (w 0x261c50a8ec49d93 0x81c03a82650ebe 0x15c44d82050412 0x22fc7618ebd10ea)))))) (q (q (q (q (q (w 0x22fc1ab8eb71d8e 0x3ade30b869686af 0x392a57dcafb0a29 0x185c34b86770456) (w 0x4ac29d88749d7b 0x2b445c085191156 0x184421089fb103a 0x1a5c34588af0b3a)) (q (w 0x15c44d8ec38d3a 0x3af444983571166 0x1e5440d89fa86af 0x8241038a789d7b) (w 0x22fc30983569d8b 0xd5c36c88be86af 0xf944ff8dde86af 0x3b2e54b86d09d8f))) (q (q (w 0x1a8453c8ecd877a 0x15c44d8209040e 0x1a6a767c3571186 0x120c20c4ed18c2e) (w 0x1984349865e9da7 0x1ad416e84b30c5a 0x7542b38ec70b96 0x14d429688751156)) (q (w 0x19141de86a11c7e 0x263c1ab88c31d9e 0x29e43cb880f0f22 0x81c10480571136) (w 0x3b3e3728a149d8f 0x181a763cec71166 0x3a45854ed594ae 0x3b5e37386969617)))) (q (q (q (w 0x3b6e3458ed98c26 0x1a62763cec7113e 0x1fac6f04edd8dce 0x22ac35084d70f02) (w 0x38bc34e88750a6e 0x15c44d820b0412 0x108437483571186 0xfca76fcec7115e)) (q (w 0x1d416e887503fe 0x377c6598a2d076a 0x224c40f87690ec6 0x3b7c307861913f6) (w 0x22bc02b889b0dd2 0x3b1444d4a2d9d8e 0x32ce516889f00ae 0x206c75f86e51d65))) (q (q (w 0x28b444f8cb30f2a 0x3b1c45780571136 0x82426b8780945b 0x81c7644cb38416) (w 0x1a844164eb38412 0x2eac33d8e029d7f 0x1a842ce86ce9d93 0x56473f85409dbf)) (q (w 0x19ec33b869d1d8e 0x1b9c76188930d2e 0x226c3098a2d1166 0x1fac5764e7f80ae) (w 0x21d429d88ab1966 0x1a842ce84211cfe 0xd5c46186e70d3a 0x22bc51688b30c26))))) (q (q (q (q (w 0x3ac444d43579d8e 0x22bc51688b300ae 0x15e1ab889f1d8e 0x26b21abc1df02e1) (w 0x18c435b4a2d8ace 0x15e02b88be9cff 0x397a758c4c10b95 0xe4c7444e5f83d2)) (q (w 0x51403d81708727 0x3af675e83529d87 0x383434e81210c1e 0x824103853b0dce) (w 0x2862706c89f117e 0x226c45f853b0dce 0x43c728889f1c1a 0x15c44b8a371156))) (q (q (w 0x80c0f18ae29c1b 0x225a763c6e71172 0x227a770c0571ca2 0x22fc51b8ee11d8e) (w 0x81c0958ebc9d8f 0x78c1fa4ebd8412 0x1a72771c6e70616 0x3b8c45f4ee58a6e)) (q (w 0x3b8c30888929dc7 0x226c199837d1d7a 0x21d4770889f1d8e 0x225c10282091c1a) (w 0x3b82706ca3700ae 0x8941404ebd946e 0x8b41404ec78102 0x3b9e40b89fa9dc7)))) (q (q (q (w 0x3bae3088ee99c1a 0x13741f385690efd 0xe1c0ea85c51ada 0x227c323859d155a) (w 0x1a5c29b86e71166 0x228c14382830d36 0x108402b8897116e 0x226c34684210c1a)) (q (w 0x82c1038eeb1d66 0x1fac3c887a91156 0x22fc70688171012 0x227a141cee90c1e) (w 0x226c143cadd0dce 0x14ec5d5869d0d1a 0x3ba4307828310ea 0x22ac7068791117e))) (q (q (w 0xa0e02b8897040e 0xa1a3bfc6a11965 0xa1e02b8897040e 0x7a435c837d137d) (w 0x2b74416889f107a 0x82410385670d42 0x225c10588b90406 0xa1c14184d700ae)) (q (w 0x22cc7178b04850f 0x15c44b8207050e 0x3b9c3bf8282850f 0xa1e45f82870c1e) (w 0x1e6c44f81f50f1d 0x82419b83331ca2 0x28dc02b8897040a 0xa1e45f82870f22))))))) (q (q (q (q (q (q (w 0x225c10282090e15 0x1a3476b470b80ae 0x184c45f82871136 0x1a34633477f917e) (w 0x22fc143889b0f1f 0x159c3cd870a9147 0x225c1c3853d1166 0xa0c3bf889f00ae)) (q (w 0x1a346c688bf1146 0xa1e143889b117e 0x81450589d71d65 0x2dca385c057112e) (w 0x3afc02b88970f06 0x21d426b820b0412 0x266a141c283050e 0x167445942878dbe))) (q (q (w 0x1d8c56888590a26 0x10844fd881f103a 0xa0c46186171126 0x1a5c30788bf09ae) (w 0x2bb23bfc8bf0d1a 0x1e045688ddf0d96 0x207c40b881d0ed2 0x82c104842113f6)) (q (w 0xf22365c4d70c1e 0x1b2c34b867503d2 0x230c45f88b90406 0x226c38588750506) (w 0xdf461c42038efe 0x3b143c88a370666 0x15c44b82050412 0x1e043c88adc8793)))) (q (q (q (w 0x82c10482070d3e 0x227c1e48057112e 0xa0c46184d70406 0x82e3468eb68407) (w 0x22fc1018c811135 0x21d2101c8bf0c26 0x8245b983370f36 0x82602b8897040a)) (q (w 0x1e0a1e4c5411821 0x135c10486cb9b1e 0x80c36d88b30b3a 0x80e14188c3117e) (w 0x3acc44f8e2f10e9 0xcec3c1898715ba 0x141444d837d01d2 0x19d433c868d0d8a))) (q (q (w 0x1b6c29b85811d1e 0x15c44b8205040e 0xa0c46182031156 0x16742108afc840b) (w 0x1a3429d889b10ea 0x225c10386970d3a 0x22cc10188ab00ae 0x18446604203840a)) (q (w 0x81e33f8508840b 0xa0c46186d90405 0xbcc5f842038c26 0x1c2e2c78a108507) (w 0x1e023bfc49f0bc1 0x11c42b8479b8d4e 0x12343348aac903b 0x12cc2e4485999a2))))) (q (q (q (q (w 0x80c45f489b8b2a 0x211c3868ee08407 0xe1c2b386a10d72 0x15c44b86d91186) (w 0x22bc30c8e471166 0x1a2c30c86970406 0x2e82451c203115e 0x22cc43a80f503aa)) (q (w 0x80c45785310a6a 0x1a5245bc057112e 0x1cfc45b88b98c26 0x80c457868b0f16) (w 0x21d2451c8a31126 0x1a2c4518b731ad2 0x15c44b8203115e 0x1a8442386b89147))) (q (q (w 0x1c341c38567116f 0x1b9410488c31166 0x15c44b88a30db2 0x43c10288748413) (w 0x211c570855d1a66 0x394475e870d0ec2 0x22ac36c88c3070e 0x225c10188af0412)) (q (w 0x82445588f900ae 0x2e4a02bc203115e 0x22ac02b88930c32 0x15e10188af0412) (w 0x1b9c1018e41115d 0x15e3098057113e 0x1e1a101c6e71ad5 0x128432742058ace)))) (q (q (q (w 0x1b02104c65d0cca 0xec20c44a18b22 0x17bc2f6859110eb 0x224e61c867d0d92) (w 0x225e31c84cb0cc9 0x31b244fc5851889 0x28ea451c4e10a56 0x15c45f48ab8752)) (q (w 0x2206493888080af 0x2202457c4e11c31 0x1b8445548b39c9e 0x22fe3478dd69157) (w 0x3a2a461c6d91b8d 0x15e44ce49278c3a 0x27ee0068d96933b 0x39b241cc1151071))) (q (q (w 0x1b8c1004a3b85e2 0x2b7e0e88ade8403 0x2320cbc1e1032d 0x387a045c08b000e) (w 0x184c74b408d864a 0x25ce2b58972960b 0x22a474e8a9d09e5 0x112c25d84b500ca)) (q (w 0x2a7602b80f7088e 0x2dce2af856508ad 0x2a6a622c5891bed 0x55447a4a9b80ea) (w 0xaa41b48c069967 0x214c35a896d0d9e 0x1fac568898f0aa2 0x409680db12de)))))) (q (q (q (q (q (w 0x36e02b84d70692 0x25b415483691a39 0x263c4298c9d0d6a 0x257402b87eb15a2) (w 0xd24000812f0df6 0x20843184cc180ae 0xaa41b483c30e1e 0x214c64e86b512da)) (q (w 0x25bc3f58ad1131e 0x103426b80db1982 0x1ae427a80570816 0x135c6c7883d0fba) (w 0x13cc6c787dc81b7 0x13ca06dc4d701b6 0x1841324cc197f2 0x8fc1a94d1d8482))) (q (q (w 0x2d0e30c8b429ad3 0x365e1d786d91421 0xebc449c6331125 0x365e36c8d970b1e) (w 0x365a449c6d91125 0x19ec56b4d978c26 0x2b5e29d86990cf2 0x371e4c389811d01)) (q (w 0x10840b0899f1bc1 0x21d26ebc12b00ea 0x230c2f685ef0902 0x49428b4ddf8c66) (w 0x176a6fbc42109be 0x267c4b74e0d8a86 0x185c13c499f82be 0x387e0958c0c9c33)))) (q (q (q (w 0x15c17680fd0ef5 0xda41b5834e81fb 0x1dee597860686d7 0x582597c4210c09) (w 0x49428a4e418256 0x1ec127827c9c8f 0x394621085169c9f 0x27642b58b1909e5)) (q (w 0x1c9c07c4e6d931e 0x88207cc0570dde 0x4446c34e81853a 0x4fc09c88009b0f) (w 0xc541c38e869d17 0x1dfe3bf85da9d2f 0x4ac096812f01f1 0x132c2c385dc9d67))) (q (q (w 0x3afe1c486b89d7b 0xf7a6b2c1d11ac9 0x35161de83151a8a 0x6a416b82b71d45) (w 0xb5e0e38a09034e 0xd441a780450265 0x13402885209d47 0x1a9c2d086ce9d8b)) (q (w 0x16842d18a129dc3 0xc5c4be4ee780ae 0x1334263800a9dd3 0x3bb634185089dd7) (w 0x3bbe2e484710b89 0x3bc634586d90d29 0x2042603c057180d 0x15c3c6481180ae))))) (q (q (q (q (w 0x1bbe02b86ee8f1b 0x1bca002c0570009 0x15c45446f380ae 0x1bfe02b86fe9153) (w 0x1bea37ac0570de9 0x15c3b946fb80ae 0x1dd602b87748ee7 0x1c3a3b7c0570edd)) (q (w 0x15c389470f80ae 0xa2e02b828a8e27 0x3322593c057164d 0x15c5094cc980ae) (w 0x33e602b8cf89427 0xe42177c05705dd 0x15c3d0439180ae 0x248602b89208f43))) (q (q (w 0x20d26b0c0571ac1 0x15c746483580ae 0x3a9602b8ea49d1b 0x2c1202bc0571d39) (w 0x12d45094e9d8aba 0x3bd630b8c109de7 0x3bde447852f128d 0x3bdc296853b110d)) (q (w 0x1ec127827e9def 0x24d429a88849df3 0x3bf636c820a9df7 0x3bfe07f810b125d) (w 0x1fe2780ceef08ad 0x207640e8f038eda 0x3bea782c6fb0ee5 0x13044394efb9dee)))) (q (q (q (w 0x13dc02b84569e0f 0x3c2e327865e9e13 0x1ab41b0824b0531 0x1d62786c6750d02) (w 0x5e2787c21f0df6 0x223c43881f30106 0x35be2988d6e9e23 0x20ac497807b02f1)) (q (w 0x4ac4cf4f139bd2 0x2c00888009e2b 0x115a78bc94d002a 0x15f47504f198dfe) (w 0x3b2c55e4f1b8b22 0x3b2e12286490786 0x3c7613f802f04f1 0x3c7e0ff85330bc1))) (q (q (w 0x3c8615d82b90359 0x3c8e0a38ec502e5 0x3c9639287f70ad9 0x3c3a793c42f0a41) (w 0x3c3e19983350046 0x3e24fec6f313f9 0x165c3e74f2981b2 0x92c56a4f2b8b36)) (q (w 0x2b56346835b06be 0x3c62796c1111799 0x4742844f2f8816 0x19f4342837a9e63) (w 0xc54095835086f7 0x17b443a85ee9e67 0x3cd6314862508be 0xd046f686871879)))))))) (q (q (q (q (q (q (q (w 0xd8261ec1151b36 0x1a5c4aa4f378292 0x167406d4f398c1e 0x8fc55e40db8d42) (w 0x3cf620c85f49e77 0x117c313830f1621 0x3cd222fc62508ca 0x1a7422f84658a6e)) (q (w 0x58222fc6e70c26 0x117c4aa4b1181ea 0x3cfe3a0816088bf 0x2cba7a0cb931e69) (w 0x36fc1af4f438cde 0x4ac28c4dbf86ba 0x3d1e4b089589e8b 0x1b027a4c0390831))) (q (q (w 0x17b27a5c6250c56 0x1e02749c5ef1d26 0x42c0b84f4d89be 0x1b94268865a9e9f) (w 0x947594f51929a 0x18943d24eb389e6 0x7540958b4a8f4b 0x37cc28c4b4b8b3a)) (q (w 0x18945614f538b3a 0x296c2914ac38c52 0xdf41c38f469eab 0x5c27a3c6250c56) (w 0x2b0c4774f578286 0x119623289549eb3 0x3d6e1bf83850ee9 0x23bc28c8f4713f1)))) (q (q (q (w 0xd741ad83210242 0x27e622f891505ba 0x26044d7897512b9 0xed41f287a712eb) (w 0x2d2c481868d13f2 0x22342ce842103aa 0x3cd4296853b128a 0x245416e8465129a)) (q (w 0x2532232c95508be 0x25145a58f5d8dca 0xb7434e869b0d16 0x25627afc45f122a) (w 0x3d7c4814f619e96 0x3d7e4aa84651822 0x9cc0bd819f0681 0x19e47648115137a))) (q (q (w 0x3a92139cbab0cf6 0x186c3508e270b46 0x256230dc3151252 0x28dc4c7861b0db2) (w 0x1ea4096812f135e 0x3d1c1ef8d450f4e 0x240c1de827311de 0xb745c98c11128a)) (q (w 0x9ce34e845f122a 0x255430dc6d90d39 0x15c4934ea588ca 0x1adc57082470c8e) (w 0x2af436889f7066a 0x261c4d78a37131e 0xc541ef87a70f52 0x3d1e1c386a1077a))))) (q (q (q (q (w 0xb744948ea512b2 0x240c139893b122a 0x11947af888d1822 0xd0a139c45f12aa) (w 0x9cc7ac4465821a 0x2534513894484e7 0x1a7434d86e50d16 0x236411f845f122a)) (q (w 0xc5c18c878c9253 0x3a962b38b14944f 0x9cc4948c111205 0x3d6637a8d309253) (w 0x3d7e0ea807519fd 0x3d2c32d855d1cc1 0x26044ac88070db2 0x135c210895d15b6))) (q (q (w 0x14d449d89450b3a 0x245431286270a76 0x16746bf4e6188be 0x3d067a089449e97) (w 0x117c48a81d51e96 0x398444680750c22 0xed4525896c9e97 0x10842a0890313f2)) (q (w 0x3d042868b4b0b3a 0x196c34886d912b2 0x18943138f4b0966 0x75446c85b705ba) (w 0x9cc4948e61111a 0x189c7a8845f122a 0xa4413983110c4a 0x284a139c29508be)))) (q (q (q (w 0x70a348c3810712 0x9cc4aa4929832a 0x27e62108c0884e7 0x2d2e214812f1859) (w 0x30262ae85671ec1 0x386a616c1d507c9 0x1ad27a5c0ff0272 0xd3a7a8c6a30ac6)) (q (w 0x32c41a74f61847e 0x3d8e3b48a571963 0x9cc7b2c61312a9 0x3d9e0a4835a84e7) (w 0x3da60aa8a5b0a51 0x5ca7b5c07504d1 0x27f26bdc5251af6 0x16c45f4f6d81de))) (q (q (w 0x27e27b7c25504a6 0x9aa4fcc98114ae 0x9cc314862504de 0x9be02d842e84d7) (w 0x290a7b8c32f07cd 0x25340ea8c090f4a 0x189c32d84b309a2 0x117c18889150c4a)) (q (w 0x954003832d046a 0xa441358273052a 0x25623d2c0f51eca 0x1b9436c894d1d4a) (w 0x117c4aa89150f4a 0x25347308d988f4b 0xa4412a83110dca 0x2554139829504d6)))))) (q (q (q (q (q (w 0x1e94446869708be 0x9ac129868d1eca 0xa464aa8273052a 0x28544468f5f1299) (w 0x245416e8d6b1e72 0xed422f88d9046e 0xc8434484eb18d2 0x94c34686290c56)) (q (w 0x344aa829111de 0x9cc14a826b04aa 0x3d02188c4ed08d2 0x13ac28683110cb2) (w 0xa4447783210d12 0x18a4234862b09da 0x94c3468255001a 0x2554139829504d6))) (q (q (w 0x99c4fc875e8523 0x3d0430880750b3a 0x1b944a6823705ba 0x24ec32c8e05111a) (w 0x9cc14a82530522 0xa4613588d912aa 0xa541358c8104a5 0x9ae148895504e6)) (q (w 0x9aa139c52d1edd 0x17ba135c9550c26 0x1972148c6290c4a 0xa56312862704d6) (w 0x20c436a43118dce 0x4ac1de8df3134a 0x1b6414a445f8b3a 0x214c2ae8ac888d3)))) (q (q (q (w 0x240c33c8e270a0a 0x14ec7028bab022a 0x197c2598959122a 0x189c135831108d2) (w 0x2ebc4a2859d0c4a 0x19666d4893a89d7 0x11a44ac891509d6 0x13ae5d789450622)) (q (w 0x2364199821504f1 0x215411b823f0e1a 0x9ac71383151d2e 0x381432c47a5870e) (w 0x25142ce87a51206 0x25641888915175e 0x3d7427588ef08d2 0x260472844eb852a))) (q (q (w 0x12cc3088cfc8cb3 0x75432f859d00ea 0x14dc5c9894d128a 0x245413586250c4e) (w 0x3cd4275888d0622 0x2b0c2f688d90812 0x1e9634d86290c4a 0x12cc2e489f50665)) (q (w 0x75432f859d0626 0x13ec4a689450d12 0x189c31585371726 0xe1c275888d04d6) (w 0xc4448a846912b2 0x85431286290bda 0x1a6c3d288ef0522 0x180c54c426b9e6a))))) (q (q (q (q (w 0x16746f98f53134a 0xa4609583bd08be 0x1a2c48189451eba 0xa54350826b0d1a) (w 0x11a44ac8311122a 0x301a135c4eb111a 0x85419d42958ac2 0x25743368b2e8623)) (q (w 0x3b7c4278a8d1032 0x184c135445f8b3a 0x11a62ce85c084d7 0x141a275c0f511c9) (w 0x269441844fb821e 0x4ac71386259342 0x20645974627877a 0x18ae1de8d468c53))) (q (q (w 0x1e961f38a8504d1 0x10ba418c37d0f0d 0x1ac490488d80aa 0x23be490876e91b3) (w 0x57a481c59d1e89 0xed449549158246 0x25160758f189277 0x1b3a4a6c31b069d)) (q (w 0x1e824acc59f0c8e 0x14ac2ec49f5804a 0x208250ac5830b5a 0x1f642614a858e1e) (w 0xca40a58ba88fb3 0x11d42e54ac389ca 0x33ca564c4bb089e 0x3845934ba98772)))) (q (q (q (w 0x2eae2c1850881c3 0x1bd2604c075089d 0x4a437f4cf389be 0xe0c35b4d47824a) (w 0x15945094e618d4a 0x39f60ea8e7c9e6b 0x3ce63b687f90add 0x15942e54f418b46)) (q (w 0x3d762ae8e0c9e8b 0x2f027b2c0e91cb5 0x1dca5e0c68f02aa 0x39b27b7c3bf0772) (w 0xc42854f7389ae 0x1b8c2c48e0a9eeb 0x2e7e08c8b9e9eef 0xcca7bcc0771d4d))) (q (q (w 0x4347564f7b853a 0x3dfe33386069efb 0x27e27c0c0730899 0x2047a74f83847e) (w 0x3e1609786f49e9f 0xcca5a5c2471695 0x1c341ef8abd04b6 0x1cc212dc7b10ed2)) (q (w 0x1062002cea3000a 0xca45d347318062 0x38260fa8e089d47 0x1bd2712c1d71c49) (w 0x9ac4aa4f8781ee 0x184094816084d7 0x3e26214851692ab 0x28aa7c5cd470dfe))))))) (q (q (q (q (q (q (w 0x125c6a64a2b8dbe 0x15ba24bc5a30a26 0x1840b0445588aa 0x3e3e34f86ce9f1b) (w 0x1b7c6224f918d8e 0x20843528e7e988b 0x3e4e35286b69cff 0x99a7cac3bd0da1)) (q (w 0x582740c2651d02 0x135c27b8517086e 0x188c6b389129f2f 0x1bec18f4f998c3a) (w 0x1a847b98456863f 0x38327cdc5a10b46 0x3e760fe86e30b12 0x20b27cfc10d1489))) (q (q (w 0xe047c94fa18696 0x3c6620e8f189f47 0x1b8c1fa4fa5881a 0x9ac62a46e38746) (w 0x1a7c675835e98ab 0x83c14c4ceb8cea 0xd7c1b083c70796 0x6c66d4fa784d6)) (q (w 0x6c011826899b7 0x188c310882c9f53 0xb86170876e9f57 0x3eb610b83850675) (w 0x3db644080f71ed9 0x27f27d7c2a104d1 0x220479449fd9102 0xf046634f29808e)))) (q (q (q (w 0xc5410b8996998f 0x1aa41b486d29f63 0xe3c14f82629f67 0x1c921c7c3bd069a) (w 0x11d42b787f7083a 0x3ed61d488f48adf 0x3ede2b585630f9d 0x2442170c2e705c1)) (q (w 0x114422a42e78b12 0x3ee606c89fc88ab 0x28a7ddc2cb0151 0x12cc7c04fbd800e) (w 0xdf41888c7c9f03 0x32963198ca50dbe 0x3e9620584231f49 0xd727dfc38507bd))) (q (q (w 0x182a7e0c211041e 0x3f0e11f8f3b0d9a 0x3f1621180650895 0x17b27e3c23f0c15) (w 0x4b46184fc98cfa 0xa6613582989863 0x2b1a4ddc26b1375 0x9ac5814ac784d6)) (q (w 0x2b061358ac09607 0x2cd259bc26b166d 0x9ac6004b3584d6 0x304e1358c129803) (w 0x28d24dfc26b137d 0x9ac6124a3584d6 0x31961358c64984b 0x2a82638c26b18e1))))) (q (q (q (q (w 0x9ac0054aa184d6 0xabe13582ae8017 0x4248ec26b1239 0x9ac00a401184d6) (w 0x65e1358196802b 0xb626aac26b1aa9 0x9ac61142d984d6 0x30ae1358c2a9847)) (q (w 0x2afa571c26b15c5 0x9ac6e14abf84d6 0x80613582009b87 0x3442502c26b1409) (w 0x9ac7754d1184d6 0xb5e13582d69dd7 0x2b5272fc26b1cbd 0x9ac7864ad584d6))) (q (q (w 0x3c3614e82ee84d7 0x18c207cc88101f1 0x4e43ea4fcb8552 0x3f3e00588029f9b) (w 0x1dca7e8c15106b5 0x1c3c1c64fd38776 0x2c00a87f4871b 0x322e0f18c8a9fab)) (q (w 0x281e1d081fd140d 0x547e7c0111f9d 0x89c31b85ee9faf 0x1ec12b4fd98c2a) (w 0x89c31b85f49fb7 0x28141f54fdd8c2a 0x1f327f0c9bb1fbf 0xfca7f1c00b002a)))) (q (q (q (w 0xf1c5024fe5940a 0x219a7f3c3f507de 0x3f9c1cb8c71140a 0x3a41d78dfe90cf) (w 0x3fae049803c9fd3 0xf7a7f6c0430a2d 0x3c3e1998f0f053a 0x3fbe1bf83850ee5)) (q (w 0x3fc644480f511d5 0xd0a7f9c6330be9 0x1fd27fac211041a 0x1fd27fbc0130012) (w 0x6140c18299013a 0x2767fb81ad0352 0x2c827c4c12f1f11 0x3fe61d78ff78456))) (q (q (w 0x28a27fdc0af0199 0x42c4004a29828a 0xc0414c4ffd81fe 0x2b0404e4fff85ea) (w 0x61414c409d913a 0x2b040d681a90132 0xf4c1e88298a003 0x3ce423a84f6a007)) (q (w 0x3f7e0c28fdea00b 0x324a7cec4ed1f39 0x77c7be50078afa 0x40261118b209efb) (w 0xb5a805c2b10d91 0x45c3fd500d8306 0x1a8c2a8500f820a 0x404607a8f6c8aa3)))))) (q (q (q (q (q (w 0x3f527f1c0111fc5 0xf1c14c4fd58022 0x351c2468456a027 0x3cc2e48c871dde) (w 0x40561fd859d02b6 0x6a47f0c1851fc1 0x121c18480a2a02f 0x26ec80b81a507d6)) (q (w 0x7c447f4fe19fc2 0x3f461278fd0a02f 0x30a61d18c291441 0x3992503c6eb140d) (w 0x4e48064e6580f6 0x406617e89baa01b 0x319270ace1507ea 0x406e1d38397140a))) (q (q (w 0x2842809c3cb2025 0x2343ea501d8aba 0x3df280fc07b0102 0x185413f50218242) (w 0x3cbe2068f2ea047 0x40960a581511001 0x409e07680f30dfd 0x4c806502989ee)) (q (w 0x40b61e98a46a057 0xd5a615c1e91855 0xa9c199502f81d2 0x1b7c26285dca063) (w 0x40d63758ae2a067 0x2c4e8018b130531 0x30047ef50379fba 0x40e665183de9fbf)))) (q (q (q (w 0x40ee375830b1605 0x3eda81ecc7107dd 0x13cc07780f70dea 0x302c289503f89ee) (w 0x18cc7e450418842 0x2dda7e4c99b0c2a 0x3f244484b778e26 0x3be41e88a34a087)) (q (w 0x87a822ca291c9e 0x77c75650478546 0x412e61183f0a093 0x188430f82370c0d) (w 0x413e1788c00a09b 0x7d47f3cfe71826 0x2db60a08b6ca0a3 0x414e1068aab1131))) (q (q (w 0x41560a8814b125d 0x185c82bc6e51901 0x394282dc8f120b3 0x3d9482d505d93aa) (w 0x25bc80a8512a0b7 0x405626b8ad1101e 0x36a482fcefd11e5 0x3d94478905b11d6)) (q (w 0x78c3748fe6a0b7 0x41862ce88eb1fcf 0x3e9c17e86e71825 0x5c404088030652) (w 0x1a340fa8ec30282 0x4196154838ca0c7 0x1ae435a8369059a 0x1a842b3896d1a9a))))) (q (q (q (q (w 0x41a62a08d8aa0cf 0x2114429906711e6 0x21ec7f388eb202a 0x1434276906120c6) (w 0x23c434688e101d2 0x416c07490531eca 0x400c59b90089ecb 0x41541ad900987a6)) (q (w 0x45c497824f1182 0xd7282dce5b020a 0xc8459b824b2012 0x30dc35b50638d1a) (w 0x1fac4ec898f09ee 0x84c35084d71ca2 0xebc19e9063118a 0x396c7fb812106fa))) (q (q (w 0x402219ed05b1eca 0xcf463f8361041e 0xcf682d868d0642 0x2eca61bcf2f09ed) (w 0x23aa72dc59d0ace 0x23c42108adb20b2 0x402619e88f120be 0x419a82dc1df1d85)) (q (w 0x1f7452689af108a 0x23ac82f856709ea 0x226426b8fe720c2 0xcf4478900911c2) (w 0x89c5ac433d9eca 0x13dc7c490269ecb 0x1e5c4ec8f9b15a2 0x24ba7f3c4d70f22)))) (q (q (q (w 0x419a804c139027e 0x2b444c788531c4e 0x417e2ce896f0fd6 0xe844b58a1d1fc1) (w 0x3f862bb8828943b 0x177c2ed8ebd098a 0x3ac60eb8eb0a0c3 0xa02831c30910e1)) (q (w 0x37246f0506785ea 0x1aac2d78d20a0d7 0x41b62d788289a43 0x28ac36f8d211c19) (w 0x28ae0f2895b075e 0x25ba690c5af2065 0x2872706c59d1be6 0x2ecc4e480e9039e))) (q (q (w 0x312a50ec8c109ae 0xbd413c8237077a 0x24ba837c8c1166e 0x4141408279009e) (w 0x3a241a3896b1ffe 0x8ac460861520de 0x41c65688f96a0df 0x1e443cb89d90e7e)) (q (w 0x241426b906ea0e7 0x5c4040892ea0df 0x23408690759cca 0x4ac44781eb20ef) (w 0x24144a7906f0242 0x4ac7be888ea0df 0x41bc2db905f0242 0xcf4286890509da)))))))))) (q (q (q (q (q (q (w 0x281c82f894e9efb 0x3df448b833d120a 0x223c0f49076940f 0x245c50381210256) (w 0x281e19e89051efa 0x245c1de907306a1 0xc4c340888f1cde 0xd1c19f80e9021a)) (q (w 0x17ba737c589075e 0x24127bec6330c2a 0x39be4ad822b1cde 0xa6260fc3af183d) (w 0x8ac60f505f8c82 0x9dc03c8870a0df 0xa64497824d1ada 0x201c363864112d6))) (q (q (w 0x25bc50e89810aba 0xe4c4608a05111e 0xe8c19f83250d02 0x383448b859d0456) (w 0x2414737894f20de 0xb440e5439392b6 0x28765ac829892d7 0x223a737c4810831)) (q (w 0x256c1c9812b20de 0xe4e19e8905140e 0x2a847448c3f1439 0x281e13e8281059e) (w 0x399450ec1390fe9 0x37a40f5810d1d72 0x38aa744c53d03d6 0x18648334e2b8c32)))) (q (q (q (w 0x36e2b380daa0cf 0x41de040807b0fa9 0x159c204862d17b5 0xdf447f85f10bde) (w 0x8ac6ff8e891882 0x2f6e08684d70c2e 0x1a5a744c53d1c55 0x200433d80810e02)) (q (w 0x2347328c410686 0x4340ef86170456 0xcf45ed8e8901b6 0x2cdc1a34bdb8726) (w 0x9f41679079821a 0x8ac04690770502 0xe4c5ed88c50c2e 0x41de37a8f2a97b7))) (q (q (w 0x281e1158a53140d 0x20403d84071571 0x185c115808d140e 0x281e5ed839309da) (w 0x115a529c61917ed 0x1e441a84ab9a052 0x2fde79f87f297b7 0x294a30dc6190c35)) (q (w 0x3cfe11583430cf6 0x17c42f780391da5 0xe433b8a528073 0x13b411586171e7e) (w 0x19ec01c83429da7 0x3b4c2a04f3f8cee 0x185c1158f3f0d36 0x281c1c9850d09da))))) (q (q (q (q (w 0x10a412387f08727 0xc8c11182988fe3 0x281e59b8341068e 0x1f52769c56716dd) (w 0x200a814c117020a 0xac41fa507b8272 0x394283ec1f118ca 0x52605c4211816)) (q (w 0x23aa83fc5770b0e 0x21ec744908181b6 0x23c4479833d11be 0x1bfc7cd50838726) (w 0x39443f8806b0fd6 0x30c409584d71816 0x41de86271fce 0x302e1c9833d11be))) (q (q (w 0x1fcc79787691905 0x4ac26b8e510fe2 0x189c2d185a11816 0x420c4798001077a) (w 0x302e1c9833d11be 0x2264605903b11c1 0xcf446f90810726 0x39ba19ec39311e6)) (q (w 0x19dc7be85ed045a 0x1acc29388c31b72 0xcf427688f10c2e 0xb24368433d8726) (w 0xe4e2c48a2a8593 0x1ad2515c1871051 0x2d3c0b14c0b908a 0x345668a8162969f)))) (q (q (q (w 0x1132737c40b1e71 0x214c5f24fe78f8a 0x144c3f78ad11036 0x420621385a30c8e) (w 0x185c1158f3f0d2d 0x421633a8c38a107 0xe27f0c5871fc1 0x3f3a01ccdff187e)) (q (w 0xd426ffc57720fe 0x1fbc3b4881b1e86 0x26ea7a1ce510fe6 0x3f3e36183ef0c82) (w 0x2bb2843c1f12036 0x168c20e8e27151e 0x40e61df9038a113 0x3cca845c06302c1))) (q (q (w 0x275e1de897f13ae 0x3cca7e6c13f1f99 0xef4846c12b20e6 0x23048069074a11f) (w 0x393c1139002a123 0x3fc085892f1452 0x174446081412122 0x2db2727c1f70ba6)) (q (w 0x7dc7278f1301fe 0x10246be4e4f8c2a 0xe1c4c784eb1ace 0x1fcc3f5870d0622) (w 0x2a7a6bec0f5070e 0x176479784b309d6 0x144c09485950b46 0x10846be8e511bee)))))) (q (q (q (q (q (w 0x24b428684ed0a86 0x157430a86a1070e 0xcf40f28b150ac6 0x256c72784d7111e) (w 0x9c4399892e89d7 0x2a7e0b88ec30102 0x393e17a83011625 0x39424d2c9a50669)) (q (w 0x135c1a8879715a2 0x4032761c3bd062a 0x5d483a85d30ba2 0x3cba2e8c1e51182) (w 0x293471384f70b46 0x158c3c1878b135e 0x17440748787066a 0x4ac097812d111e))) (q (q (w 0x24b426b8ec30242 0x174619e8315070e 0x174e3d8870d1e1d 0x40fc57085631e5d) (w 0x42242e987e7108e 0xef4761812f025a 0x3c4e18a838709ae 0x15a2e8c5d11209)) (q (w 0x206c56883351696 0x1e543cb8a371f36 0xef41a888410f22 0x3e5a5a5c315070e) (w 0x1e2c4c0873f149a 0x3e6e4bf8f978f06 0x13ae4ad84eb0ba1 0x18b427b8b091acd)))) (q (q (q (w 0x17462f885ef0812 0x2b52314c629109d 0x293461b4b09a006 0x3d40958f9a986f) (w 0x40fe84789069f37 0x2872275c6e509d5 0xf5c3764a1d827e 0x2b3c4b7507589d6)) (q (w 0x423e2b3859d15c2 0x11c4218f6d0e09 0xe1c26b8adb15c2 0x2ce40af47058ace) (w 0xe1c382908ea123 0x424e60184028e0b 0x143427681410a81 0x13ac83a86171822))) (q (q (w 0x40347a78800a12b 0x22d42ca81df20b6 0x410402f902ea0b7 0x135c2ae84f120b6) (w 0x316c81b509781d2 0x144c27985950812 0x210c0ef898113de 0x22d426b8ae1107a)) (q (w 0x3ff47278ef8a06f 0x22d42ca905b03be 0xed47ee8ad49c9f 0x214c27b86d30812) (w 0x144c3f58ad113b2 0x40dc2ae90971c9e 0x185c1c384d70842 0x13b42a086a1116a))))) (q (q (w 0x425430b8c110a1a 0x393e2759075067a 0x393c75283490e09 0x9647894e4f867a) (w 0x427588ff067a 0xb3c12b50379c9e 0x4256140827d20b7 0x11484bc5d310a9)) (q (w 0x3a5c70683bd1cb2 0xe1c3c380ef062a 0x964382c7050ace 0x40dc19e8ea50002) (w 0xe4f9c9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1153051262549876912),(2,51509329287318229683920247373133037572),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(20,129659803073003585993244677),(21,66498889919009148279898245),(28,8560244116688475594916),(37,128450951049373550557331463),(43,15089819494550180372486),(69,92369178460297),(70,99517144965267),(78,626464157513879780839868383286),(92,68010157747887788702957702),(109,563003285574426679),(111,155037179535383),(112,56494056015493839418056447216622551044),(113,126033542186047456325828627),(124,1918569481602930360324),(126,1176501089039917271056484411686916),(190,155035032051733),(199,999920626063032462),(203,66801195282510481150058631),(205,7674638250120938897544),(215,7674705805214861066376),(256,9335065917328345809041),(257,136903627645081),(258,4612122914324513988628),(259,1130524467044843668),(260,1153051262549622958),(261,140754199961769),(270,1315079681447624741),(271,1315075283132653572),(272,1315079681447600132),(276,824258248953725061),(279,12148121733),(282,810742502202318980),(292,886453928013438110653714071558),(297,100067236446375),(298,95668787273862),(299,100067236438150),(301,1072075721353374567144484126761),(309,76473819180403598646591638),(311,13826056359),(313,9187446939736908038311),(321,7674633757517434462344),(323,139104999973084),(325,1806001728584532012),(328,4501442450982103867417),(330,309518561091926601535249137708),(332,102266259734690),(343,77380587498732848208527522),(356,1720442132025958439),(363,549711874340253387154758221972),(364,1153027619626958993),(368,14610298719827592028177),(371,1139532214645293120),(375,32038895664264827462058000),(392,1387199398966370324),(399,163425616602537183589726994436),(408,11363464595622852853780),(414,6235476935654773530676),(427,84122707067016),(429,104465886920854),(433,13023869716791220813832),(437,1396149423549374502),(439,126941712344346214680379418),(443,67102467358087024095707278),(444,138555311210687),(445,1022421581635739802),(454,32038895677780574549164076),(455,430166095739186561128813859268043345264663),(456,37480611392548597437677612),(457,626472621581217246157724647548),(463,106115020243117),(484,75264192569184845861150872),(490,2695479),(497,14130498728526183006240),(507,80273342496835),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(519,1459212463857246212),(524,116561924366468),(534,14362984647),(535,13826056326),(536,14362927238),(554,1567320846489067599),(555,15053020595190753755202),(557,923326993851793540),(559,563010433540956247),(560,932334193106534532),(562,99517749035161),(563,986377388634980484),(564,1585320401323090000),(565,119860593524899),(587,14094852772111974023247),(589,128452427041132916653998094),(592,1153060609606910157),(594,9076770979996205965462),(629,5213203257926591960871538589868097),(637,972894631594852505),(653,9445795942808591663279),(656,999917878962077846),(659,130304208502836),(679,1531276106215890964),(680,126035128804232467466305562),(684,1008928926440472731),(685,9224385468831423414426),(695,2515281263158786803708347927797826),(744,38552196108415101910582309193339281428),(745,71945804071843358302318007261224648710),(755,77380587633865576779522226),(781,139104932790441),(786,14130629346659406372886),(787,4612109404625479065625),(788,1724939137402552407),(789,31434469634434311320240136),(792,200118431744044),(807,16040706222),(812,227054990278678),(825,990910129817165977),(840,2535563670948496279326200072478766),(856,138555311210682),(869,169880855437394),(881,9335065917328211706016),(887,1751936540138848260),(888,1108005919353659542),(889,1769950938648330244),(890,1787965337157812228),(891,574472487149460182266731077652),(892,84929621543246900267909127),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,9482747974450886811784),(897,15385147558008749203476),(898,2535541387121352987150765105938456),(899,423386197419958294),(900,124824616366432827151122451),(901,140754468643004),(902,3547445),(903,1751958533056086060),(904,1860038327513047078),(905,1769972931565568044),(906,3318029),(909,3318031),(911,3481873),(912,3547409),(913,126035017979635242799349786),(914,14352044320389790793794),(917,9076798003793396162710),(918,3350805),(920,116561924366473),(921,1107986124788383891),(922,3350807),(925,3449113),(927,3514649),(928,3547417),(929,3186971),(930,3219739),(932,3318043),(933,3350811),(936,3318049),(937,3350817),(939,3252517),(941,3350821),(945,3547433),(946,3481897),(948,3547447),(949,14499618272979467206722),(950,14794766178158820032578),(951,1783483730447679532),(952,14942340130748496445506),(953,1819512527466643500),(954,1842030525603495980),(957,108210298332288148834803750),(959,9445746396616225054880),(960,1878068121400131634),(962,13023964316573926596628),(963,4612100396326377136148),(966,262463237744544753136515039236),(967,17181909175),(969,3449143),(972,990895284665188492),(973,1878054926790836274),(974,3252549),(976,25389877416324768745963524),(978,257511175429753319072771342344),(984,3547457),(985,3285317),(987,3318085),(988,3318109),(989,3318111),(993,3449161),(994,3481929),(995,3514697),(997,80273342496875),(998,756685010740740136),(999,14610298737421724516418),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,963850593599782998),(1004,262472305868950137102397882384),(1007,15385147558010427047996),(1008,27808430157955459302195208),(1010,129757942939685),(1012,2810153),(1014,188574633541694),(1016,31435281412778442000351239),(1018,819735405523927094),(1021,684627416702812184),(1023,12950091770787864870978),(1024,1008886589873487968),(1025,810728206269186100),(1031,3514721),(1032,51177427936563469212387987541813526534),(1034,1715931938147811398),(1036,3449191),(1037,3481959),(1038,2515281262251981731508037960171586),(1044,136354073264332),(1045,1116993323170717828),(1046,1860053722890649650),(1047,1544768760739938326),(1048,6973432260398871388180),(1049,1153052362061652173),(1050,56826646987983072070380302455355416580),(1051,7859263343234412232836),(1052,544758907138954726934582444164),(1053,55314555042511816999641128),(1055,37781330218940160975093792),(1056,3468379745758382317590),(1060,3137877),(1061,1153060608667197628),(1068,945892588104166460805685567520),(1069,12282405037),(1074,8560307171481238175876),(1075,77380587377132908953485472),(1082,116561924366501),(1088,548888),(1089,7047444454062500708488),(1094,13826056335),(1097,1139547610493386940),(1099,9445872504003465158832),(1101,1585389678407458848),(1103,77380587521266241387331744),(1105,1139534415213011092),(1106,103366241173637),(1108,262468981064678267941168398340),(1109,16980222145),(1111,1121518367436087446),(1113,186922681524277),(1115,237502900961340),(1116,140754200477912),(1118,27808430103891370167140360),(1119,7969961830873688367239),(1121,16980582620),(1127,31435650392705808942235656),(1132,14647012062339038109705),(1138,15384967400829514850324),(1143,2150098843603716468584700197396484),(1147,8560239617486827618436),(1148,140754200223957),(1153,12618009843414642122777),(1157,1108003718585311413),(1162,10330424396850718212115),(1166,869296994543485073),(1168,14647012062339038109700),(1170,869298093987987519),(1171,15053034108739421585474),(1172,7010614016310200352909),(1173,210013231210558),(1175,136349240836228),(1177,8782540868951955669640180626825224),(1181,210019539492955),(1186,17614096554156082120614521895129235460),(1190,1396149973305188390),(1194,10330568516986596392967),(1196,210014908981327),(1198,188022797295698),(1199,1540284404713799759),(1200,1139548160517644476),(1201,1139548160517644349),(1202,2892057),(1203,29319919527889374464344072),(1204,1107989974220185750),(1205,8191151602079091572878),(1206,210015110283326),(1207,1540282755446382614),(1208,779213455983067284),(1209,14021056788617746849869),(1210,227055460081726),(1211,1265563178176659478),(1212,28412966809682178847457288),(1213,108313439240333),(1214,11363577188362316300313),(1215,11363577188362450542617),(1216,3383639),(1217,2810185),(1218,3468379736411123925000),(1219,3383607),(1220,2547993),(1221,18740379584583234373206036),(1222,25691961310803128658108438),(1223,3416445),(1224,1589839396126556220),(1225,37783433354953239219109968),(1226,37783433354953239219109920),(1227,421967748591690496340042733038596064854020),(1228,10330568524683647590420),(1229,140754468946140),(1230,140754468692181),(1231,28412966877236173258014740),(1232,1544786353395785750),(1233,1013432525396541492),(1234,846844077627690166491336065044),(1235,1130524467246309524),(1236,1396149973036736534),(1237,864796143829500051),(1238,1531274456680013844),(1239,3383679),(1240,3137917),(1241,84122774044758),(1242,1153060609405583580),(1243,1134995625105686592),(1244,1013428673683046536),(1245,106115691282594),(1246,8117540287063797440665),(1247,1153027620096721056),(1248,1153058410315030681),(1249,136350247157824),(1250,37783433354935644885319712),(1251,936832844864536709),(1252,29319919527919614859411478),(1253,3137889),(1254,1724931989905735712),(1255,1544781406935744532),(1256,8302007694811517321352),(1257,3121461),(1258,2941271),(1259,26297272815877679992971289),(1260,3416405),(1261,29319919527918515347783700),(1262,128105990062120),(1263,139103792021700),(1264,12654903335411828523040),(1265,29319919527919614859722784),(1266,3137845),(1267,2892097),(1268,19647332235247982129479712),(1269,968378385771675798),(1270,1878030185027371028),(1271,3449173),(1272,14094852763866106617878),(1273,188574432346206),(1274,25389988159855548839403526),(1275,1720442134173589559),(1276,1860043827017605158),(1277,1121515068900688019),(1278,1992356458997280194564),(1279,2629943),(1280,855768601864618126),(1281,135802303979668),(1282,869296994543542434),(1283,815247201408401556),(1284,999883789940473998),(1285,11363577185613537116185),(1286,115461898521152839534247998),(1287,210014103650355),(1288,140754468700348),(1289,262470492037476332793191841836),(1290,1013428127954239648),(1291,9076622340864785694855),(1292,140754200232119),(1293,12617949331),(1294,819739254955474998),(1295,1107986125593690175),(1296,9445872513898734166197),(1297,1153060609605738557),(1298,74356907723996135383269511),(1299,262463237560108839246212947972),(1300,855784545856987271),(1301,136353267941531),(1302,12544348973408069525524),(1303,972861642219094152),(1304,84122639433780),(1305,139102651064473),(1306,105015844151461),(1307,3416373),(1308,1153060607593390268),(1309,77379812613877415105822880),(1310,25692699239116721896177684),(1311,25692699239112873404039188),(1312,25692699239113973116993556),(1313,29319845709414273399390228),(1314,139100503318676),(1315,855784546259771542),(1316,3137857),(1317,1724914395571945504),(1318,3514709),(1319,9297843613625530097688),(1320,88520954478656),(1321,136905708282025),(1322,1013428677844189334),(1323,3383655),(1324,16980336855),(1325,116010759012502),(1326,14429888659),(1327,999919524538138766),(1328,9445872504002324045993),(1329,1153060609405452476),(1330,14094852755069543628822),(1331,968374537145335958),(1332,118208439959606),(1333,1153060605781213337),(1334,1544788004810915872),(1335,1715904446934171668),(1336,1391681012522254396),(1337,127558516318245),(1338,37782326356633689086378022),(1339,127558517137613),(1340,1396151622304153638),(1341,1855518784765788192),(1342,2398346975799809458208),(1343,4612100385331395133472),(1344,2531625),(1345,972865490711019653),(1346,1643872141999194156),(1347,37783433282875301464260644),(1348,1387154318989631508),(1349,10921215642752396894246),(1350,3449175),(1351,3137879),(1352,31435650401719606072344584),(1353,31435650392705809076453384),(1354,31435650401713008331194376),(1355,3137847),(1356,4501428926438655279142),(1357,83572547723273),(1358,3791573151829986760260111021415741580590260245),(1359,5030646718631623934313604035297428),(1360,1139514621721690274),(1361,3449129),(1362,37783433305410893599178784),(1363,1860016886029533206),(1364,1387141674270367780),(1365,100617461989524),(1366,1540284404713799750),(1367,2793801),(1368,75264709114053204440154264),(1369,8560081976655388745861),(1370,1126021967399051474),(1371,1116998822943662096),(1372,462801633109047799366691630839095225425926),(1373,2810165),(1374,1396149973036736550),(1375,7121298999747663904913),(1376,139100905914530),(1377,14295687315),(1378,4501442454832206561312),(1379,9076622342513583374484),(1380,106397573658627413568126984),(1381,1724931989905834064),(1382,1107991623487602838),(1383,3121495),(1384,3514711),(1385,2810167),(1386,75262642858011976906588310),(1387,9445854490153905987737),(1388,17614096554156082120619024945135108102),(1389,4612122915425703477313),(1390,1396151622304178214),(1391,2398355975300804935697),(1392,208915598639164),(1393,1153027619761176736),(1394,1589806406750928928),(1395,29319919527907518889558048),(1396,37783433354950489835978772),(1397,9445602264932790042685),(1398,1540282755446382662),(1399,4612100385331260874784),(1400,19647332235247982129446932),(1401,37783433305411993916112928),(1402,1544788004811014176),(1403,1153058409375523029),(1404,37783433354935644281241632),(1405,28412966863738020437475350),(1406,28412966809694825110355993),(1407,2695465),(1408,999903581216882833),(1409,140750441808034),(1410,1139547609687818408),(1411,1261090910939324424),(1412,9187302802008508219542),(1413,574472488588427835350440443989),(1414,114860497212360430753120276),(1415,3579082729299831734292),(1416,10330559516384411435016),(1417,67102135280663800927486102),(1418,4612100396326712680473),(1419,1261090910939324436),(1420,14020088513049064480837),(1421,1441249191900200992),(1422,32947139699609123953328172),(1423,1531305793096949828),(1424,103366375415972),(1425,1711498158918287452),(1426,103366375415981),(1427,25994340335139282386731012),(1428,436899197338763296),(1429,475423382946137693177195593753),(1430,869299194305052705),(1431,1612349146718290007),(1432,15200680126069894455316),(1433,12101532525202183102489),(1434,869298644079460514),(1435,103915996954786),(1436,2531609),(1437,103366375415941),(1438,756695457309204614),(1439,99517749108884),(1440,11363577184513824161817),(1441,139104933036201),(1442,2695449),(1443,8707709976289488437393),(1444,1481731012152557588),(1445,20771337627075123035366404932933951510),(1446,1139548159443697837),(1447,19647332181193240051105800),(1448,8191223667918795579534),(1449,92368640614409),(1450,1265564827779727392),(1451,29319845686869884097691656),(1452,1139538264241578148),(1453,1531332180906229780),(1454,210013029646387),(1455,18740379517029239962648584),(1456,2793753),(1457,12544222866021097775172),(1458,257506036793998641153001570312),(1459,1265559329550417942),(1460,26297272838392927807021076),(1461,26297162157928486757777430),(1462,1013428675696337044),(1463,27808430166941764950343700),(1464,1265562078530912276),(1465,123314344747336099095494722),(1466,10330424401798990340103),(1467,32038895686787773938122796),(1468,29319845718424221567590425),(1469,2629913),(1470,9224227824150620070042),(1471,3579082729299630407712),(1472,1540284404713824326),(1473,1265540635704983572),(1474,1396146124611698710),(1475,972894631594008597),(1476,1044959372659425413),(1477,1540278906014556182),(1478,1261030437799796758),(1479,232759024104956945363508576273),(1480,10330415389651463372805),(1481,136904768676053),(1482,990895282853150867),(1483,7674638263316085088398),(1484,29319919505397767626555414),(1485,1481701871268839432),(1486,7674624745369370738828),(1487,120960776315013),(1488,1261030437799796756),(1489,963862685744357416),(1490,9224480046622218576019),(1491,945853788350218387),(1492,210014103412795),(1493,1013427028241186964),(1494,1445708812874547232),(1495,136904768675993),(1496,9298023808193998979227),(1497,3468402264857574031380),(1498,7674606730971398152334),(1499,990912327162527892),(1500,118757524684948),(1501,15975159621249294188566),(1502,1531305793096949842),(1503,999903581149773966),(1504,1013431976379195575),(1505,720660063086346249),(1506,113260906021007),(1507,999887088274006158),(1508,11806208974137992675345),(1509,1400667318371532822),(1510,99517748904069),(1511,9445854497302006898841),(1512,1400652473018236948),(1513,19647332212727234408218646),(1514,127558517104804),(1515,1337626268631859208),(1516,68010194893611054185111712),(1517,1873531533537984534),(1518,972895731307806868),(1519,1121500773102272665),(1520,1337586683192967176),(1521,10920940892388331929625),(1522,115465624137407002147602494),(1523,1121496924475826239),(1524,15237506058023544078358),(1525,12987070831177568526368),(1526,9445872513348709875893),(1527,1153060604975915181),(1528,7674638264415596716168),(1529,3137895),(1530,1153058410315129045),(1531,1544748417559986184),(1532,1535784652907249672),(1533,136904298913985),(1534,9076811514592278274246),(1535,1117010917370028164),(1536,106115557081250),(1537,1107994922022486151),(1538,8117414164280978440340),(1539,4095582550115855319084),(1540,12101532530699741241369),(1541,1927609368179474524),(1542,414379000178327572),(1543,7969808689242353901701),(1544,136904768684215),(1545,9445602261084499361952),(1546,9445746394417134698656),(1547,9445746394417134690464),(1548,9445746396066469306528),(1549,8597155632980245651604),(1550,972865490711134341),(1551,139100368961689),(1552,77380329122715877623849120),(1553,106115355779234),(1554,1153027620096721041),(1555,1107986125592977431),(1556,9445872497404247711892),(1557,1139516820879065241),(1558,11806353092076257017881),(1559,1139548161390158012),(1560,1396163717401862163),(1561,1139515171947372722),(1562,103366240837765),(1563,71282001432239000532184197512502067206),(1564,140754468946108),(1565,77380587377131808972079252),(1566,7969952809929397239961),(1567,124807187701924),(1568,124806717800596),(1569,968391031027835033),(1570,16980385973),(1571,12101532530699741241361),(1572,1153027618216861757),(1573,31435281412778442000482326),(1574,17181909208),(1575,8191210148874247389329),(1576,1107986125795221654),(1577,4058707070319363227680),(1578,76473819180408546650243222),(1579,31435207625806546081054728),(1580,100615380787239),(1581,999899734335553686),(1582,855784546394038422),(1583,8301827554674377588872),(1584,8117414159882596286597),(1585,6494006103054195196039),(1586,9445746381770133438626),(1587,17181909238),(1588,1121500773102297223),(1589,12544168821175563223049),(1590,9335065929974743187604),(1591,9445746396616224669791),(1592,1139516821281816738),(1593,9445602261084432236694),(1594,7969952822021810364549),(1595,972878135564640404),(1596,210015110414398),(1597,138004548583588),(1598,9445872506202152796324),(1599,1121500773102297238),(1600,140754200363191),(1601,1396149973036507155),(1602,1117010918041362486),(1603,1585320401255964704),(1604,29319919527918514005606420),(1605,10805051408),(1606,13208337185018053320745),(1607,990910679573217461),(1608,136354408882380),(1609,981897982156210240),(1610,1720545485649223727),(1611,1531345375045763092),(1612,6494033124651959435400),(1613,12987070831176964505632),(1614,208915598762076),(1615,1711436584052031547),(1616,136353871487108),(1617,210014908588079),(1618,93096623176258619076681748),(1619,210013029539887),(1620,36558131129543863999969552929543888904),(1621,7932955736241568268438),(1622,117110941868213),(1623,10293760624173689438274),(1624,108210298305247859372908582),(1625,968379483134885942),(1626,940931148534558564588571697184),(1627,1711436584052072507),(1628,1612345847780139015),(1629,10330559509787811454981),(1630,108211847831765446487040032),(1631,1139516820879220884),(1632,31435465893740974772355080),(1633,1139516820879220900),(1634,25636462686),(1635,210013029621815),(1636,63472786966907651102848931733105393708),(1637,990910129817288852),(1638,1441255788969967648),(1639,12101532530699875459097),(1640,14094897806459651350560),(1641,1441220604597854240),(1642,12101532540046328512520),(1643,108312969494662),(1644,12101532540045589946385),(1645,10920940888539839766533),(1646,114861382656092461955907628),(1647,990910129816895557),(1648,76170185763930494244798588),(1649,257506036793989633953746812936),(1650,14094897793815267631136),(1651,990909030104334517),(1652,990910129817288885),(1653,14094442976437827977310),(1654,45199228300413280565343183557747605510),(1655,869294795519344656),(1656,1720442134375030846),(1657,14647106653327127003140),(1658,932341890627543180),(1659,9334899274795613192337),(1660,14905446628855839596585),(1661,981902380337037398),(1662,31435650401713008196976648),(1663,257511175503540295367743766536),(1664,208919893876828),(1665,74961592143371466979074180),(1666,13208337185018053206023),(1667,19647332235236435579551764),(1668,136904298651801),(1669,1445673074249859080),(1670,139104865722574),(1671,15975263196342934249477),(1672,9335115471767049961634),(1673,9150557956290641444996),(1674,31435023095294520595759112),(1675,227057339187262),(1676,10920940896236622610440),(1677,1139548711078707404),(1678,10920940888539705581575),(1679,7674638256168252850309),(1680,1139534415548506272),(1681,113809185407112),(1682,140754468438203),(1683,15385147561309096288306),(1684,10367538566328553340936),(1685,4612122919274463854624),(1686,2941239),(1687,14942340134597927993410),(1688,14610298741271156064322),(1689,1121517267924459668),(1690,170981440864318),(1691,1004420928095387712),(1692,12617949347),(1693,1265564827913945120),(1694,29319919473846178935898120),(1695,9297978721614351212598),(1696,106115020128404),(1697,12953493667),(1698,2398346975800010866710),(1699,15089828501747556081668),(1700,209465153273918),(1701,4501501003276764282912),(1702,210015110414430),(1703,52292129844532700460974216),(1704,8117490733720645304465),(1705,936844940499099788),(1706,959366238379032738),(1707,6493974569610130817159),(1708,959370086871089316),(1709,1396151622304178198),(1710,9076798002144061571143),(1711,1396151622304153647),(1712,421967748591690496340042742049644080152580),(1713,1612345847780614223),(1714,11806208974138261053457),(1715,14020088513050138124341),(1716,1396146124410396694),(1717,140754200223897),(1718,1585320401456799761),(1719,1139547611433017559),(1720,756688860172288040),(1721,1139548160517742812),(1722,9335065929974743072916),(1723,7969961814378463568020),(1724,188574432346174),(1725,4990007617582793573196550827589780),(1726,849296989259544021388465971225),(1727,31435650401716857292980232),(1728,9335065929974743187652),(1729,1540298698834763798),(1730,37782510954696409440813088),(1731,7969808679346279424133),(1732,7010550965915685666961),(1733,1139547611432943809),(1734,16712122584),(1735,227055460081746),(1736,7969961814377993674887),(1737,74356907868128918732193926),(1738,9076770979996205498502),(1739,16980582581),(1740,118757524643975),(1741,972865490711117959),(1742,972895727750684820),(1743,135805256892580),(1744,127558516908205),(1745,76472675617387814373859476),(1746,1855536379099578448),(1747,1121496924476006553),(1748,563003285574426689),(1749,720660063086321797),(1750,6457112614906776092808),(1751,824251100920053800),(1752,117110136520837),(1753,9076770979996407218326),(1754,815243901531111464),(1755,7859128219301800099880),(1756,16980582646),(1757,1153052358302605393),(1758,188022797295638),(1759,9076653868811560534184),(1760,104465886789671),(1761,140750441693329),(1762,609123930057148854216512536616),(1763,15237433991081509568534),(1764,1544791853369966630),(1765,990910679573217349),(1766,12148162693),(1767,1013430876867567764),(1768,97318054715526),(1769,1855540226450571272),(1770,9445872506202488479932),(1771,3210102794234227793940),(1772,57128128270896396512624776),(1773,4612122917624860639254),(1774,114859759342597481028755488),(1775,1139547610493501652),(1776,12617964804669589348377),(1777,1387141674270367764),(1778,10330361346455935025169),(1779,990910679573217413),(1780,972870438983245957),(1781,7674768869354546274440),(1782,887312492832915590),(1783,1153060609606779073),(1784,10330613566177009647636),(1785,12654903331561725681686),(1786,923334691372802184),(1787,188022327025683),(1788,8302025742199402438809),(1789,9335065933273747423377),(1790,8301967182757513920662),(1791,8302030241950336450612),(1792,8302034753247350358097),(1793,959366238378950809),(1794,1121523864859762841),(1795,633893310382795283698187239574),(1796,972894630453649558),(1797,1153060608667254977),(1798,3579060210200840953878),(1799,16711876791),(1800,136903627563161),(1801,140754200477801),(1802,77378373745318368619266201),(1803,9187491964736656031892),(1804,1121493075581255844),(1805,761192459732680849),(1806,972894631594926228),(1807,3394592769463074103316),(1808,19647332235249081641074710),(1809,309504657153557798708773650454),(1810,11806353092076256960529),(1811,1720443783441031223),(1812,1914087020935282696),(1813,136904298922153),(1814,136904768757913),(1815,1121523865665151129),(1816,15385134050509878386741),(1817,11437373174605322559513),(1818,1153045214564909264),(1819,8302007727800557535380),(1820,9076798002144061571207),(1821,8191327264457945718919),(1822,999917878962151559),(1823,16711876823),(1824,10330568524683177787400),(1825,1121518367436087431),(1826,1013394038865428616),(1827,12617996332616565071891),(1828,810740302977540228),(1829,139103792021668),(1830,1153045214564942040),(1831,5213203241000007172788243703439425),(1832,188022327492630),(1833,1261025489527685137),(1834,3579060201954503745577),(1835,188022998622275),(1836,14093875475599671697463),(1837,4612122915425703084052),(1838,74357129229057803783684231),(1839,7121289985950399873177),(1840,1711436585125765173),(1841,1130525566757953671),(1842,761196308224704647),(1843,140754468946013),(1844,9445746396616225063065),(1845,990910679572709523),(1846,15385147574503101579341),(1847,2515281263158786803707248885932098),(1848,972877036053012630),(1849,9076798003793396162695),(1850,8560307183028324827285),(1851,4058720597062372016160),(1852,1121517267924459673),(1853,77380439978843247753199768),(1854,96718677692073663508422681),(1855,117279824591106788095909932),(1856,732948758678933967724783665156),(1857,981901280825409620),(1858,8117490718327079862417),(1859,37782510824074426181894182),(1860,136904298537113),(1861,1008890439305035872),(1862,262470492037476332793527459884),(1863,9445854497302006997205),(1864,4612172460519766794272),(1865,8707908162161353261224),(1866,8707908162161957306536),(1867,4612122903329062166566),(1868,117110136520868),(1869,4612181467719021535264),(1870,1139547607003365469),(1871,15385147560759206117436),(1872,981897982155882520),(1873,945856537129287827),(1874,4612122914324849532953),(1875,972861642084778119),(1876,76473745438468247414636692),(1877,14020088513049064284205),(1878,614085967227608350223638904980),(1879,115465033783040500491018262),(1880,1585320401322909713),(1881,56494056017969720086977077815275610133),(1882,194070111248466),(1883,140754200477865),(1884,1121520012542263444),(1885,65289927183388373549236359),(1886,1153045214564819104),(1887,14020088513049064382509),(1888,116010624778388),(1889,3210116310531607797782),(1890,999917878961578119),(1891,8560081978854747611269),(1892,9187523500931043066009),(1893,67073900716079),(1894,1400686561704026167),(1895,16711950551),(1896,136905708208297),(1897,309514329408786528776199782420),(1898,1860047126223667238),(1899,136905708339393),(1900,16712122561),(1901,16711868609),(1902,136905708208321),(1903,1720443784515035223),(1904,210014103625815),(1905,1044931881915711621),(1906,1153058409375604949),(1907,262472003526792244406432153644),(1908,11363577188362718978073),(1909,1013429776952729733),(1910,1022438075987951764),(1911,1585320401457225760),(1912,1139547610493419735),(1913,2150175605558518084890695901233196),(1914,136903694672041),(1915,119311306506264),(1916,8560113505701406646407),(1917,1121515609998917656),(1918,139104932520105),(1919,136349710721158),(1920,8276094660117651752209828521984032),(1921,12876304794493026664514),(1922,262463237744553761983627837444),(1923,1134986279256858705),(1924,462801633109047799366691630839095225655302),(1925,8707908152267493474478),(1926,32038895664264827462000656),(1927,435612606275438937280907693534607654928390),(1928,9150557930998248701968),(1929,2535563670042060123995713424498728),(1930,28412966877248818111520788),(1931,1008926177124515936),(1932,2150158273491089234897137515413508),(1933,1139532215585275928),(1934,1044931881915957381),(1935,77379554481079565961142425),(1936,1067474069577007252),(1937,67103352950413652806238343),(1938,262472305979671137239970709570),(1939,8191327264457878585478),(1940,2619671858843062804484),(1941,119687567288493311217205314),(1942,99517748945029),(1943,262470492295739758674184388614),(1944,8117526774614708363397),(1945,11437373172956055117849),(1946,17614238568165740802326436309092384812),(1947,9076766458802244731033),(1948,307041169819187842248950251586),(1949,1396149973036736553),(1950,8707908154466382413956),(1951,1112516665537896612),(1952,2515281263158860604197091989356610),(1953,33249297354027885610328086),(1954,12986944723789992796192),(1955,37782068106723005559119920),(1956,116561924366485),(1957,92919001407633),(1958,15385134050510213890067),(1959,761196308224721029),(1960,1711436585126027349),(1961,3579060201954503745558),(1962,74357129233564150579642518),(1963,968361891083747464),(1964,262472608284849956897687650308),(1965,15089914069593136472110),(1966,5192910944804581848725343641469021),(1967,257520847020840731086673985561),(1968,1396149973036711977),(1969,130881457452301340566282278),(1970,1139538264241578153),(1971,968378385771577497),(1972,9076798001593164685478),(1973,10920940892388331913241),(1974,25691666153874806527926278),(1975,1819512527936544812),(1976,96716463884617087231197205),(1977,15385147574503235821645),(1978,8117540287059636330629),(1979,139104060448961),(1980,972861642084851847),(1981,11363464594523140005933),(1982,139103388901540),(1983,1612356293946572838),(1984,12102005421854888894481),(1985,15237479030928221593641),(1986,119989097627488584571437060),(1987,119989023840511190087385094),(1988,1540278906819895303),(1989,1012738318503120915942388940804),(1990,10330361342607443001351),(1991,210023566131294),(1992,115461750888668854173417566),(1993,1711436585125773371),(1994,1720442135247331383),(1995,11400479697451006214164),(1996,1711473419906539573),(1997,3210116307782828728345),(1998,626472621581253276055060545621),(1999,139100503318681),(2000,124826092322162294569361431),(2001,1711436585125814331),(2002,262470492369558261266127536146),(2003,9076667379610442629270),(2004,10920940892388331790341),(2005,227056332455986),(2006,11363487112520941248532),(2007,89464532510089730620424200),(2008,421967748591690496340153399992239440052228),(2009,210013029638203),(2010,1139514621787897910),(2011,119688268305299409180672066),(2012,1992356458997481521156),(2013,1216014784571498502),(2014,918828891648401543),(2015,11806208975238309740589),(2016,135252682399907),(2017,886458763716703058371598000169),(2018,12101532534548031938567),(2019,13208364209914352427049),(2020,1153060607593316521),(2021,200118431744061),(2022,1134991228871409788),(2023,77380587633843586546811040),(2024,104465886945415),(2025,122105418783589787358388268),(2026,981897982156128310),(2027,981897982156111924),(2028,15168020649),(2029,6715398562085380235401),(2030,13154754729),(2031,58337681342873122077147291),(2032,136354543149262),(2033,981897982156013608),(2034,77378373754334914192621728),(2035,1914087021606387720),(2036,139100369002517),(2037,7231862348606625349765),(2038,12617964804666367746055),(2039,14905446628856040955950),(2040,8264952076524132671509),(2041,139103791775908),(2042,12148039828),(2043,103366375415977),(2044,139100503318697),(2045,6494042131851214160008),(2046,1008890439170834528),(2047,102266461036706),(2048,76472675441733133845823633),(2049,105015642783906),(2050,462804624196584107091685435892277950562324),(2051,9335047910078071439424),(2052,136349710737540),(2053,9445872506202152607909),(2054,67103500285675462232014995),(2055,815235105438089240),(2056,3136189716049103593478),(2057,869299743725289634),(2058,1062184593820167800035664404501),(2059,869294794445946934),(2060,869299743322611874),(2061,77380587521253595929714850),(2062,140754468438109),(2063,9297974257601169399932),(2064,74961665921338911348695063),(2065,96768366002312),(2066,1008906931979452512),(2067,15089819494548301324294),(2068,1135006621899997308),(2069,8191345248616261517459),(2070,100617059377302),(2071,84122706968597),(2072,11363685274753373192237),(2073,9335065933273747808416),(2074,1013416031312691360),(2076,14094753691269427855407),(2077,123708011520162),(2078,77380587377136757579727008),(2079,5111617867774431349618806494535700),(2080,3837346153530818854920),(2081,77379369905527145282633752),(2082,1044935730206548103),(2083,1315084628981489668),(2084,74961665921338909469622420),(2085,77378373754336014845100192),(2086,196823789428840),(2087,869298643810984098),(2088,9445602261084029599897),(2089,100616253898804),(2090,136351724003460),(2091,136904768757943),(2092,136904298651817),(2093,100067437764742),(2094,197368176328726),(2095,1139541010336301218),(2096,9445849982156836372640),(2097,1116998822339616784),(2098,32947139582506186584784942),(2099,1121492525825425544),(2100,626472924587480438008685535384),(2101,257521150064042458075302772761),(2102,1117016417613070540),(2103,139100369002649),(2104,1062255322732092060519150829588),(2105,11474266673745844420628),(2106,5213203264877915423655656344428609),(2107,2150175607069896720337864199553028),(2108,815247201072857241),(2109,6641517000300547833908),(2110,9445746381770133381282),(2111,123709890871443),(2112,468422195505913918),(2113,1153058408033067177),(2114,140754468921532),(2115,77380587633861179068457122),(2116,4612077878329515450423),(2117,1261021641035644935),(2118,26297272802364132197343252),(2119,4612122915425703395350),(2120,1391629878721429524),(2121,74356280534697629862477956),(2122,8560108998253152895110),(2123,63638129098187634096669213134472495110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0481bc05f2081 0xc047ee82270812 0x426e1c28c06a133 0x185c2ce90991611) (w 0x135c0a088c512a2 0x426683a8e4f09d6 0x42760a581510fa9 0x13b460890990a81)) (q (w 0x13ac83a86170a1a 0x3cbc5b984f2a0eb 0xdfc6af892b0eea 0x1da44ec8853070a) (w 0x1fcc3f58ad10ba6 0x2e04840812d025e 0x96426b83bd1ea6 0x3d4e210833d062a))) (q (q (w 0x254483a89071262 0xfaa275ce4f09d6 0x2c2452382fd1802 0x6d60da81a89c9f) (w 0x244283ac6eb122d 0x13ac83a50998dce 0x15ac2b18a12a0eb 0x41d63729074a13f)) (q (w 0x13ac83a9099129d 0x393e1e68e4ea0eb 0x1ae44b6837d1249 0x2b444c788532133) (w 0x25bc18581cf0fd6 0x135c350859d1392 0x42864ad8567122e 0x42826f4cde92011)))) (q (q (q (w 0x428627590750242 0x29344d788452131 0x3ab407484f50fba 0x1a8426b850d09da) (w 0x16dc2ce830b03ea 0x4284447895b0ace 0x4266275891720ea 0x2fac1da837d1659)) (q (w 0x16744b6830b0d72 0x1f744d789170d42 0x293442289d91012 0x256c2b380f509ea) (w 0xcf483a909909ae 0x2a143184b2d89d6 0x25b41c182cd150b 0x1ae435a8eab1dbe))) (q (q (w 0x2b444c78f7310a6 0x1a842b3896f0fd6 0x13046d250998b3a 0x11c4318b811302) (w 0x16740748f6d1c36 0x2c3a6d2c12110fe 0x159c6d28e1b8842 0x23d26d2c33d0692)) (q (w 0x42646d28f6d81b6 0xc0432f4da5867a 0x170458486450966 0x26bc40488f51dbe) (w 0x276431681210256 0x13d45748bb30fba 0x1a842ce8da501ea 0x2cb419e84d70c32))))) (q (q (q (q (w 0x13ac48c85671142 0x13ae59686e720ea 0x408a596c1e31c9d 0x28a412783d11ffe) (w 0x23040b880ff125e 0x36964a781f71e9e 0x7dc75e84191fb9 0x173c79086649c9f)) (q (w 0x9b48018e4f0b9a 0x19e452d835f153e 0x3fc0c1817501ce 0x369403d892f0652) (w 0x7dc7a788c109da 0x9b62758141129e 0x9641368f131209 0x223c19e895b125a))) (q (q (w 0x1314414426d922e 0xb5c2ee81870b9b 0x173e0fb8ebd1182 0x296e0a080db1209) (w 0x296c3c380e92091 0xcf41c3850d09da 0x296e2b385b7111e 0x26c657089b11cb1)) (q (w 0x256c48b8a5b04d9 0x16a4265882884db 0x150c2f085db0efe 0x19dc2e84a5b82b2) (w 0x296e0f28a5a8ba3 0x14342768b150aba 0x256c275894f067a 0x9b4752891704da)))) (q (q (q (w 0x9b64ad833d122e 0x241254fc8c11605 0x223c46080db20a2 0x28141ca8e149b4b) (w 0x223c0ff88c1153e 0x253a1cac4eb04da 0x256c13683951b4a 0x132c2f0439589d6)) (q (w 0x16bc4148fe1153f 0x7c46d2d0610b52 0x13b40ac850d0a86 0x17043228dba9c9f) (w 0x1a842ce8edf0d6a 0x27644048a4d108a 0x3d427a87dd135e 0x393c4a7856709ae))) (q (q (w 0x256c275833d0616 0x2412136c39504da 0x342c1f043958282 0x7060e080d29a17) (w 0x36ee275820b04d9 0x96443e8f1310fd 0x30da727c001067a 0x144c094878b0b46)) (q (w 0x10846fb8e510676 0x35f452985d1042a 0x135c1c38b150ac6 0x3d435080010c32) (w 0x9f420490368ba3 0xf0c11b8d9f1dce 0xd4c1c1838b042a 0x294c4bf8a0b1e66)))))) (q (q (q (q (q (w 0x186426b8f9720e6 0xcf418a80f504da 0x15ac70f4a538256 0x9b42e888f514a6) (w 0x393c19e80f50002 0x17466dd826d1d12 0x40fa529c12b1695 0x224407a84eb0416)) (q (w 0x246419e826d1d12 0x61c0d345d18ba2 0x96478988fe9697 0x43824c378002) (w 0x1c1612c833d186e 0x1c147528a5311fd 0x36ec00085d1067a 0x24446dd8f6c8e0b))) (q (q (w 0x241a382c5d10e0a 0x17444a88dbb1ea6 0x174638289191262 0xe141bf83bb1e69) (w 0x26345b784950b2e 0x4ac5b48f151f36 0x1c168278b028777 0x294e106820f04f1)) (q (w 0x2c0a5b7c1cf07e9 0x174430c830b14a6 0x3c62136c4eb04da 0x130453644eb8852) (w 0x245c788895d03ae 0x167426b81410dc2 0x14fc44786df129e 0x1746276850d0dbe)))) (q (q (q (w 0x1f144cb801d0895 0x1f8c1c2837f0ed2 0x290427b8a3d0fce 0x1b7c1364a3d862a) (w 0x253c4968f529483 0x9b42e889051482 0x290637089168ba3 0x24ba2e8c26d0ba2)) (q (w 0x3ab47a780ff208a 0x13b461bc14103be 0x39bc27a4d7d8a1a 0xe1410f4d9f89ee) (w 0x3e926ddc335066e 0x15bc28b4e4f8abe 0x276456884f709ea 0x135c1a887910f2e))) (q (q (w 0xbcc14c456f862a 0x20bc4b742f385fe 0x1fac7f68160905f 0x367a737c1290e72) (w 0x39443f58f1193b2 0x3d449686b309ae 0x16842d1833d0ba2 0x28ac0e34f1384da)) (q (w 0x16240f28e009457 0x13dc3f187c5088e 0x14342768f2f0a86 0x564496826d09ae) (w 0x168c2ca833d01ea 0x1444092894f0b42 0x39ba700c5d11e26 0x168c2d08e011e22))))) (q (q (q (q (w 0x3d449686b309ae 0x167419e85d104da 0x9b436f894e9c03 0x3f7c1358b7c9cdf) (w 0xfac52382fd140a 0x267a17ec3cd03c6 0x281652080f503aa 0x5945c0843b0b91)) (q (w 0x27643a089811012 0xd92523c7e70fba 0x344433b86850496 0x15747ee85ed2006) (w 0x291c27b84f50812 0x230426b86150c66 0x241409080f503aa 0xbf2788ca050256))) (q (q (w 0x241478889170752 0x39bc50281210256 0x9b419e85d11c02 0x10a45b542fd9182) (w 0x3f4a502c2470ba3 0x26ec7f243b7876e 0x7a470a83a7072e 0x16841de856e872f)) (q (w 0xa1c2658d1a8adf 0x12bc0e54d1b9a42 0x1314530865b2006 0x3ffa257c6150c66) (w 0x346c14386650d5a 0x298646086150c66 0xbf4447894f03d6 0x253c136858904da)))) (q (q (q (w 0x30da737c59d1c03 0x13b4482850d0c2a 0x30de4478e010b6e 0x1a7c1be909713ed) (w 0xef418a899b1422 0xbf4496826d04b2 0x3834096812f1cde 0x30de61b8e01067a)) (q (w 0xe745608fff0a35 0x34947ff8002873b 0xe7630a8633073a 0x30dc2c8857d1052) (w 0x30de17e88c104da 0x223c61b8397122d 0x30de17e88c104da 0x36960f285431b49))) (q (q (w 0xbf428684ed14b5 0x253c1368589186e 0x3f245238b5a94b7 0x291e0ea80f509ae) (w 0x1674523855d13b5 0x291e0ea80f509ae 0x30dc17e826d14b6 0x1c344bf4b5b867a)) (q (w 0x25bc41783d90fe6 0x4ac18a80f51e2a 0x2bae1da8aea87b3 0x219e46081e310cd) (w 0x74c1da906307e1 0x167478a882f039e 0x241418a812b0752 0x2d6c48b8a5b10ce))))))) (q (q (q (q (q (q (w 0xcf417e8c3701ea 0x9b436c82fd84da 0x296e2ae8cc090cf 0x3be261bc12b0add) (w 0x3a2443e4e018c2e 0x3bf47618e6f91fe 0x296c8064ec381ea 0x200443688b5097a)) (q (w 0x20403d80830a7a 0x77c817817500be 0xec47de4a5b81d2 0x61c36280b9034e) (w 0x34846fd8ea10d56 0x296c7f8858903ca 0x4bc02b845708da 0xcb426b8ec30242))) (q (q (w 0x168c2ca888101d2 0x219c77e8e6f0b42 0xcf407a859d04da 0x1da46ad40b985fa) (w 0x3cbc7c4812f0fe6 0x220407784d70172 0x3bf473785a10b46 0xcf407a859d04da)) (q (w 0x14f42ef40b985fa 0x19e433d80e694b7 0x14f440081831686 0x40bc0ba808100f6) (w 0x3ce26fdc0e903be 0x2f9423886010f36 0x214c56e84f3088e 0x1da44ec87c51036)))) (q (q (q (w 0x1fcc3f587ef15a2 0x135c210908115da 0x2e41de88810d66 0xbf477e8e6f062a) (w 0x1e6e19e80f504da 0x1acc3cd84092085 0x4846fd8ff10b12 0xc5405c83bd105e)) (q (w 0x3d44338efd1cde 0xcf4196826d05fa 0x27414188608f37 0x17c2ae84b30982) (w 0x108482084f3088e 0x1fbc3e287eb13b2 0x277a04ec4d712ba 0x77c732809d0812))) (q (q (w 0x186477e8b430cee 0x3a413682fd1ea6 0x2e419e80f51102 0x3d4c43e409d8f36) (w 0x9b417e809d1dfa 0x1e6c19e80f51102 0x22047978a3c813b 0x4bc09685110173)) (q (w 0x135c2d185a10ade 0x27413686b3067a 0x180456e42839102 0x1da442987810dae) (w 0x1fcc3f58ad10d4e 0x10848408aed0172 0x2e6417812f025a 0x9b477e82831cdd))))) (q (q (q (q (w 0x1574652428385fa 0x276427b84f50812 0x22cc802456f946e 0x394460687eb13b2) (w 0x19bc6dd478189ae 0x1bec3ac875d0492 0x295c3e2844b00d6 0x1f9c3ee87e30e1a)) (q (w 0x2124cf2f09ee 0x4a4124475d9dfa 0x135c2108781024a 0x274359833d04b2) (w 0x168c13682fd0eba 0xa0c61b82830b42 0x1d7404e86b3067a 0x2e2124c26d05fa))) (q (q (w 0x3bf47378315077a 0xbf404e833d09ae 0x23fa05cc24904da 0x144c3f5820b0ade) (w 0x92405c83d90842 0xbf4136833d09ae 0x2c3a05cc09d10ce 0x1a5c33a84211cce)) (q (w 0x27443382498c32 0x27605c826d05fa 0x401a05cca230669 0x230c1ce826d8b22) (w 0x8347be4283872e 0x219c75b86770506 0xa0c2a0861a8507 0xa0e2db850d09da)))) (q (q (q (w 0x21dc75b8675210d 0xa0c43f888910ce 0x38bc45a839687b3 0x1a721cbc8670c2e) (w 0xe5c488853d13ba 0x219c14183d904b2 0x2c0c80c83ee8507 0x92607a8248872f)) (q (w 0x3e3a1ecc5411431 0xdf415186c5180e 0x1c34429897f1416 0x157c2b287f315a2) (w 0x2ecc28a83c10aba 0x3d426b859d105e 0x406c1cb475d862a 0x298c75b439783e2))) (q (q (w 0x387c7cd855d06fa 0xcf4433828301ea 0xf661ec88fe8f03 0xf641cb820b1139) (w 0x56419e82490f02 0x13b428688670506 0x23d44ee8c808493 0x219c3c082590492)) (q (w 0xa0e10d8fb08493 0x42121cbc12f1409 0x30321eccdb90752 0x3f0c28940b98172) (w 0x1e064c3898114ae 0x2c0c1f782d1055d 0x1f8e1d48c2e8f37 0x2ab427a8e4f09ed)))))) (q (q (q (q (q (w 0x1e0c3c58981149a 0x8f42e8482f89ae 0xa0c1c783328ba3 0x1d8c3868f3b0782) (w 0x25721c7c3150ed2 0x167457d838f0fe6 0x3dc377879f047e 0xc5446583971102)) (q (w 0x2bb2433c0ef09ae 0xe3c3f989dd8842 0x14f42ed859515f6 0x219c48882e714a2) (w 0x3dc07786ef0f3e 0x135c18a83970d66 0x232c440887f047e 0x40721c7c24907b2))) (q (q (w 0x108419a8b0f06fa 0x167457d812d105e 0x8fc26b83151102 0x1dfc2d48c928f3f) (w 0xdf42ae889f0bb6 0x1f7419a84f503d6 0x14f421087810f06 0x232c1c7879f1222)) (q (w 0x135c18a83d910fe 0x1a346dc438f8492 0x1e7e2608c468f03 0x19d43468fb51871) (w 0xe3e1c78c6710cf 0xa6435683230bcd 0x36e22f3cd3917de 0x365c470489fa10a)))) (q (q (q (w 0x1b641c783d913bf 0xf6648e83f0871f 0xd2409580010eb9 0x13b42a0869887e3) (w 0x1b741c781590a1a 0x4ac383475d8b6e 0x288e07a908c940b 0x35a251ecbf712dd)) (q (w 0x3d4095831520e6 0x15bc3f54a5191fe 0x108407a84d70a26 0x298e5fb8e508adf) (w 0x15bc2d185a11e5d 0x298c094812518ae 0x135c528842100ea 0xf622b7c00101ea))) (q (q (w 0x3ccc42e86ad076a 0x41cc03886c5039e 0x298c2ae8b6906fa 0x4ac70f84211f36) (w 0x135c2b788951192 0x40f21ecc0f50dba 0x31cc1e68a519f82 0x1fcc3a08165039e)) (q (w 0x28f409084210a26 0x22cc6cf4afb89ae 0x135c0b0873913b2 0x168c07a80750d66) (w 0xfe479748b38b42 0x4942888c5717cb 0x168c2d088b30252 0x3d426b807515f6))))) (q (q (q (q (w 0x2942459c6dd07b2 0x4841e681f118e6 0x21740388a5194c6 0x22cc44a88d50402) (w 0x1b7426b80f507b2 0x1acc2938f768403 0x30a42ea869887b3 0xf641d18d391d52)) (q (w 0x237a459c6dd01d2 0xf3c2f34afb9bae 0xe8c0f886e307de 0x22cc57d81f18d2e) (w 0x135c28684ed20d2 0x179e10086dd02b2 0x179c46381f111a9 0xaba0f8c2010dba))) (q (q (w 0x7f460986811842 0x414c1d48c2f0b12 0x2942157c6dd01d2 0xabc36e84d700ea) (w 0x37141189012855f 0xc8465f8cc31676 0xabc46388950746 0x1d7410081f120d2)) (q (w 0x564124850d09da 0xfc443341f1871e 0x8060f886dd071e 0xabe2ce8a0511bd) (w 0x30e21f8c1cf1f9d 0x19d436e82af0746 0x8040f8838f0d1a 0x3a41f8899e855f)))) (q (q (q (w 0x23241d183410256 0x80415788c7112a 0x1b741c782490b3a 0x7c4346867b0cea) (w 0x7c4346856e8403 0x2e2157c38f0402 0x232409583151f2e 0xe3c12480f5055e)) (q (w 0x7c434686750dba 0x1bc69489988173 0xb647e7886d039e 0xd0419f80e9042a) (w 0x22d4475823f0746 0x17547e742af8dba 0xe8c1f8ca2117da 0xe8c69c83f08adf))) (q (q (w 0x19d436e82af07b2 0x22742b742af8cf6 0xe3c15788df11fe 0x7c434686750dba) (w 0x2352157c0b90402 0xabc46388950ade 0x7c433a82010172 0x386a05cc6dd0492)) (q (w 0xcb458280f50aba 0x33aa0f8c38f0492 0x135c53142018d02 0x2c12157c07501ea) (w 0x9240f8832d05ce 0x2e605c89df0172 0x31448018aa11649 0xd3436b41f198fe)))))))) (q (q (q (q (q (q (q (w 0x205c42685150c0e 0xe8c44f42498fd6 0x1a344808e3111da 0x1b7426b86230c42) (w 0x188c26b859d0492 0x1a3448086210c3e 0x9243f1894a8493 0x2e44898db90cea)) (q (w 0x92614183368173 0xa0e36c8e130171 0x377a173cb3902c1 0x19dc05c84ed0c1e) (w 0x2cc14c40b98506 0xd366928c228507 0xe3e0fa88c1137d 0x1b841d480b9111e))) (q (q (w 0x288c1e6890487b3 0xfc60f183ef076a 0x30ea2b7c5951eb9 0x175646080e903c6) (w 0x25fa2f3c12b202d 0xcea371ca0b208e 0x16bc703475d9672 0x23c41d483f08fc7)) (q (w 0xfc637080b907b2 0x4ac03a85d51479 0x16747ce894e90cf 0x56428688670b2a) (w 0x219e1ec80b907e2 0xfbc16e81cf19c5 0xe8c118901307da 0x330c10a80751182)))) (q (q (q (w 0x184443389050baa 0xf6605c83f107b2 0xbf4307822b0071 0xe8c27683d911b6) (w 0x1b8405c895307e2 0xbf631c86648073 0x9ae33e8f6504d5 0xe605c8039122d)) (q (w 0x276a05cc2fb17e1 0x2d721d1c0f503aa 0x400c6e043d99492 0x3a5461c43f184c6) (w 0x1b6431986750cee 0x219e6dc85d58c26 0x227e74982ab0bdd 0x22ce355857d0d8d))) (q (q (w 0x1b4c36783b9180d 0x28162108e549333 0x4a42d19027124d 0x224e30988929443) (w 0x2392511d0030395 0x1f143f589d9153a 0x2648014a3d8fde 0x11840c181a50386)) (q (w 0x2c40b989c700ee 0x223c25988710282 0x20a407481cf03ae 0x2c3c4f183a30b82) (w 0x230426b855d0b22 0x33221d1c0390b3a 0x2c3c7d685650abe 0xac7244a518b3a))))) (q (q (q (q (w 0x5042f981df035a 0x3d454e888f0812 0x191c3248a5101d2 0xe8c3638f910cfa) (w 0x13b429f86331166 0x241421086110a1a 0x27643f9870d140a 0x201c3f787c50fd6)) (q (w 0x257456888531302 0x24b447888db0072 0x219c4a7859d12a6 0x19ac4ac402b89ae) (w 0x354a1d1ca51066a 0x12cc43880af1252 0x17040a081df03ae 0x3d4278888f13c6))) (q (q (w 0x28f415f90030746 0xac1be83b11582 0x2b44386880710a6 0x257448287f31302) (w 0x16743088421140a 0x24b44a984d7129e 0x23c446d80391182 0x1624508402b90ce)) (q (w 0x153c7a043a38dbe 0x26045268513135a 0x102c65287830f16 0x16dc35984d70812) (w 0x1c347d688109167 0x13dc62b87e700ca 0x22ce01c84d71166 0x346c69084891051)))) (q (q (q (w 0x18cc63e82350066 0x1b7c2c4899b0d56 0x4842ca85ce9253 0x173e2108e510a26) (w 0x1f6c3fe84550985 0x111c02b807308e2 0x1f142798fc50896 0x173c3f587ef13b2)) (q (w 0x223c0fb89290812 0x108445980e901ea 0xafc33e8e930c1e 0x16241d88ac11336) (w 0x24b44a986b309ae 0x1b7c2db86331182 0x236c01583a306fa 0x692015c86711e2))) (q (q (w 0x74467142bb8576 0xafc50943a380de 0x173e356905e88ab 0x58a250c63f0941) (w 0x363c39b463f80c2 0x34f2356c07502ca 0x2572433c1d500ea 0xc5c50948b395a6)) (q (w 0x28f629e8e689253 0x173e36285cf0d91 0x402c5ac46c59582 0xc9c5ef4a518c82) (w 0x1222531d0030532 0x85c1994a9d8136 0xf661ec8af095a7 0x174257dc077125d)))))) (q (q (q (q (q (w 0x1a2c6b745d1825e 0x2d661908f2c9673 0x225a50ec1411439 0x79450a48978dbe) (w 0xff61fe88a8942b 0x3d52454c68f1ed1 0x7f481a4bed8d1e 0x281e7fa8a0697df)) (q (w 0x2b1a5f8c20d20f9 0x7a470a4c0d9fea 0x13ae1fd84ea9827 0x377a3f8c12f0fe1) (w 0x77c16b4c218c26 0x30a61d78a1a85af 0x46c1a3858f1b45 0x179434e4c2f875e))) (q (q (w 0x1b0429b86790a06 0x1b6c5fa86750b02 0x30de07f902a8db7 0x308261dc0751c81) (w 0x276a610cdb90cee 0x73c6374c4789ae 0x31be2768c2098af 0x31ce0e8807102c9)) (q (w 0x415263ec5a117c9 0x16a48364c938126 0x16747888a46994b 0xe401588f1129e) (w 0x3692523cc6f111e 0x14342768a470dbe 0x183c6be4a4798de 0x31bc4a9803916b6)))) (q (q (q (w 0x20a265fca470056 0x15d42c28ca5095e 0x7ac13582870dbe 0x291c4608141197e) (w 0xe40158b5b0c1e 0x1b1a135cc6f12a6 0x3df42ae82878cfa 0x8542108b0f0c66)) (q (w 0x20bc19a833706fa 0x254c4968e0d025a 0x253c6378039062a 0x9ac482802b11e2) (w 0x1b7c530426b98de 0x291c257c1eb0b12 0x9ae637802b04d6 0x7542ce84d70d59))) (q (q (w 0x31bc4a7888f0072 0x20be7cf826a8d5b 0x1ab446d8ff904d5 0x1ab66378905105e) (w 0x13b428686b30725 0xe4e63786ad04d6 0x30e419f823118a9 0x28d462e482f8642)) (q (w 0x17cc262864d0cc2 0x16142ba84191052 0x314462a86771336 0x20bc550839b075a) (w 0x18cc1c98b591056 0x9ac46084ed0dbe 0xe4e3568c6f120a 0xe6e8018c4f1625))))) (q (q (q (q (w 0x223c09583bd1081 0x1ab663783930072 0x14344a790211c19 0x1674356826b09da) (w 0xe4c637894f0072 0x1f9c7b187dc8727 0xe4c622826a8d5b 0xe4e696860884d7)) (q (w 0x1cda1b6c36d0301 0x61c0e3482f954e 0x291e10d83369083 0x38321ecc3d907c1) (w 0x19bc5b54a618256 0x2d3a550c12b20d6 0x224a037c06f03a2 0x2a9e01583af09da))) (q (q (w 0xe425a7c1411819 0x12d45b943919f66 0x58c2e485c51a8e 0x1fcc4c08741100e) (w 0x3cc0ea807513ba 0x24b44a9826b111e 0x2d6e01c859d11b6 0xe47cf8a051209)) (q (w 0x236c4a78b5b0056 0x1f40b94aa7954e 0x313e0f285dc96b7 0x312a263c4c70bb9) (w 0x5d2625c23f0c22 0x25ac1bb4c55943a 0x25ae2658ca486ef 0x31760f28ca50bb9)))) (q (q (q (w 0x1fbc3b4881b1961 0x31140154cb18fe6 0x34d46af402b954e 0xbca553c3bd0c92) (w 0x3fa41354cbf864e 0x298452289049987 0x31bc13580e9111e 0x77c6f48eac948b)) (q (w 0x13b4286853f01d2 0xac13580f5111e 0x41bc5224ce398de 0x23c44a7802b0072) (w 0xac2578c6f19c6 0x31bc13580f5111e 0xaa01ccc6f11e2 0xd7a015c0391986))) (q (q (w 0x41ea01cc6770d0a 0x424419b426b827e 0x2e9a257c319024a 0x25dc0af4a4589ca) (w 0x31be7b783e092ef 0x330e2bc858b1fc5 0x382a671c96502bd 0x83c1b04ceb8b1e)) (q (w 0x21642e44d1b8422 0x24c08c81ac90b3 0x6cc77580ce9a43 0x2c40e541b3830e) (w 0x352694c5af1a4b 0x34d605881cb093e 0x15e62bc858b1051 0x1cf2168c2d10531))))))) (q (q (q (q (q (q (w 0x7940d9458b9fce 0xc5c19a41b38126 0x35a608388029a73 0xf9a5cac1071729) (w 0x35be1c2833b053a 0x35f63b488550da5 0x10026cbc2eb04d1 0x10442358011002a)) (q (w 0x108c4bc4d9f882e 0xea43854da380c6 0x18fe094863e8e17 0x2ad26d1c1291b45) (w 0x36962c786ab09c6 0x9a26ddc12b1d5d 0x2a5c5324dc19ee2 0x16741de8d5b1be6))) (q (q (w 0x37160e88e5294cb 0xf9c1f083b919f1 0x1ec43b18dc09baf 0x34ee69d81629b83) (w 0x377e01a8031019d 0x3ea6f4c4dd0a29 0x1c9e44086ef0e4e 0x37ee39380230665)) (q (w 0x4002703c01b0e4d 0x3643934e0b83c2 0xf0c11c8abc9c27 0x2db629c8b6c8473) (w 0x360270ac0ab019d 0x5423584050802 0x267426580110016 0x14e42c085e10efe)))) (q (q (q (w 0x37ec6f1477f8dbe 0x2b5e56b869c933b 0x26926c0c49f0cc1 0x1ce439b8a371302) (w 0x78c3cd49a582be 0x19b4289479b8b1e 0x1e6e1d4879a9bf7 0x34d40e185590395)) (q (w 0x1c44384559815e 0x175429d8d8a9a6b 0x38c63388aac9c37 0x5922c5c58b02c9) (w 0x163c6f7475d8eba 0x230c27f85ec9bdf 0x2d0c33b8e418c66 0x14ec30d4e498c36))) (q (q (w 0x2e6e5cd844c8c37 0x2dac1a9866d0725 0x2b5e29d8ad68727 0x2a8655086710725) (w 0xd02724c6191c91 0x13244364e4f822a 0x173e63885ce9ccb 0x3c12733c4310961)) (q (w 0x4ac5504e698636 0x3cca550c23f0842 0x14ec50c4bd197a2 0x2e0e5c18c3a9cdf) (w 0x101274ac53b0d39 0x3a40b0446b88d6 0x3abe3388e509d53 0x2a8275bc30d04fd))))) (q (q (q (q (w 0x1540e54aa18c22 0xb7e16f83e480ab 0xb7a6cbc0731b2d 0xdcc0e142df877e) (w 0x3b0e17d829886e7 0x5c2775cf030ae1 0x1a46a34f0380ee 0x3c4e0348b909e23)) (q (w 0x21664d7898110b1 0x1ed278ac31901f5 0x372c2254f198dde 0x372e4ae842109aa) (w 0x115a796c2fb0ab1 0x4b47c24f2f8976 0x111c00f840e9e6b 0x3ac37f4f39889a))) (q (q (w 0x1b843cd4f4181e2 0x19b428786048f37 0x3d4e7bd83e68a1f 0x1b42599c4211665) (w 0xee43c64f558c92 0x3d8e0f785dc9ebb 0x14627b2cfa91f71 0x391a7b4c1290852)) (q (w 0xf1c5be4e4789be 0x2df624186c6878f 0xd127b6c4110a11 0x1ac37d4f718bd6) (w 0x290636c8a409ef7 0x1dde176870f0eed 0x19c42878d2d06a1 0xa446f98d828a1f)))) (q (q (q (w 0x27a26c1c59d0256 0xb9467c8f6f062e 0x3df61de88c89be7 0x38fa7c2c5570b25) (w 0x3e5e4a98f8f8a6a 0x3dda7cec6131de1 0x1b9471a4f778c66 0x250c4a98531098a)) (q (w 0x14841378bec9c6b 0x250c4a981550a62 0x14a25f6ce351202 0x367c2814e35885e) (w 0x250c2d68bec9f4b 0xed40aa835e97db 0x1a3c30f86230da2 0xd8430b82729f63))) (q (q (w 0xc843478b9318a2 0x22ec0f8895284e7 0x3ec20f8c1550d1e 0x7c44a14bf397e6) (w 0x26bc2b38b3083e3 0x2b1c7d8893901d2 0x1a3c45d861d04e6 0x255c0aa89530642)) (q (w 0x7c64a1894b03e2 0x1492139c4db164d 0x1a3c270852d02aa 0x2c142ae84f8958f) (w 0x255c39c843313b2 0x187474881651a7a 0x23b446b80f500ea 0x255c1be82049f63)))))) (q (q (q (q (q (w 0x370c19386dd157e 0x21bc48983cd06be 0x5547d881d303aa 0x3d44a9868f1176) (w 0x325c5824abf91da 0x5944ab873913b2 0x2b3448981d51d4a 0x554294868709aa)) (q (w 0x24e407a8abf0b2a 0x1a3c46b8075158e 0x413255fc95311da 0x1d0440c8165087a) (w 0x24e442a884f01ea 0xed430b8b930da2 0x187c311835f06c2 0x255a21ec1d50d1e))) (q (q (w 0x24e47528c979dfa 0x10f434385250a5a 0x2cb4489443d8d1e 0x2afc45d8155087a) (w 0x325a21ec95311da 0x18645c989391d22 0x2fcc3064abf8c3a 0x22a429482370d0e)) (q (w 0x188430f859502aa 0x5545964bf38d1e 0x2fcc55f81d51226 0x1b9c6e14abf9176) (w 0x74c0ea886f1226 0x3a744ab4b2d9176 0x2fce30e8e910b8a 0x15742b38b0512ad)))) (q (q (q (w 0x55429484d509ea 0x27644098bf30b2a 0x2cb40b287390e82 0x1d4563893901ea) (w 0x1a3c21e8abf11ae 0x183221ec95311da 0x295c1e6835b046e 0x3a942b38b311226)) (q (w 0x106c310861f0c3a 0x2a2427a4abf81ea 0x27642ae837d1513 0x1ce45828893146e) (w 0x3bf446b807502ca 0x255c476893901ea 0x5544578939157e 0x2d0a55fc8ed0b2a))) (q (q (w 0x15746a54ac78d1e 0x187c3118ac7160a 0x18143078b92958f 0x24e4662884f1032) (w 0x187456389571d22 0x2afc20d86210c3e 0x12a424e8d1e957f 0x16c13787cb123a)) (q (w 0x2b341ad8329064e 0x21bc4898155079a 0x2afc0e781d303aa 0x254c34788bb087a) (w 0x2afe07a815e887b 0x2fb44a581f10879 0x24044a18f971116 0x10f63168d6683e3))))) (q (q (q (q (w 0x220437a8fb70e4d 0x2cb63728950958f 0x18c2598c14906c9 0x123c6fd447788ee) (w 0x16744ba4bed9ac6 0x2fce0ac893d1df6 0x41c264bc1d70b91 0x28fa6a5c73f149a)) (q (w 0x39326b1c21b081a 0x1040b245758aea 0x16e02d83649b87 0x37ee31d83a70d91) (w 0x3936473802b11d1 0x99a253c4a70cc1 0xac4564e9d8f1a 0xac7414f979162))) (q (q (w 0x442174e8399f6 0x169c2ba4fb1893a 0x3ece0a181788aeb 0x3cc0b2801f09f1) (w 0x20244ec88130e82 0x10c628e84309f6b 0x14760b1801b02bd 0x75417283890f49)) (q (w 0xe241c08ee68f4b 0x27ae1e689ea9f7b 0x3872569c38b15a5 0x31045c44fc18d0e) (w 0x158422b4b898466 0x373e08d8dce9f87 0x15742b38ce90fa1 0x23f401588fa99d3)))) (q (q (q (w 0x3f4e610893e9f9f 0xcb40a08a311819 0x345c3d34fdf8d1a 0x2b8e3738ae29a2f) (w 0x130454a4fe583ea 0x1a346dc893e9fcf 0xa847d48f149fd3 0x1cb43188fad15a6)) (q (w 0x15a43b88457104a 0x1e0c35c8d670ac2 0x1a841c3883d0ebe 0x27e462c89749e2b) (w 0x246c22f86471e2a 0x3f7c47381591272 0x16743088fe90282 0x31647f2890c98b3))) (q (q (w 0x3b1c3e84c59915a 0xd7c56a83290602 0x50434688ad1452 0x3c743e84a298c32) (w 0xc9c1ac8fff1df2 0x201a1acc8ad0652 0x28a41da85c917e6 0x35a56ac6191822)) (q (w 0x20c14082b303ce 0x2fce25984c110d2 0x18645f9859d15a9 0x21a256acc5911a2) (w 0x2c225f9c1d71e96 0x3d3c3e84ec7915a 0x2b525f9c1cf17e6 0x93c7638bf30602))))))))) (q (q (q (q (q (q (q (q (w 0x1864514835906c2 0x3164468868d0282 0x2b54566890c95ab 0x234430c8a2906b2) (w 0x24dc0a0868d18b2 0x36443e843599a12 0x27ec0ef8c1d02f2 0xd6477d89350282)) (q (w 0x7445e4435982b2 0x19142ca8d4c9453 0x13742d0895c959b 0x4840748c0c95ab) (w 0x249a5f9c16302ca 0x10f42fa4c598b46 0xcec19a82150cd6 0x11ec7854d09870e))) (q (q (w 0xc545e84d9188b2 0x2196309886497a3 0x3b1e36d8b391f2d 0x1192529c30b14a5) (w 0x346a232c20d0422 0x4c3fa868d143a 0x3c3a77cc00f0012 0x2b746188f3b048e)) (q (w 0x211c3d887690e1a 0xef435083150d6e 0x18cc46283871df2 0x83430985ef0c5a) (w 0x22c43e988a70426 0x230423288031f1e 0x21dc0098009001e 0x3be623c8f2488cb)))) (q (q (q (w 0x17ca3ffc7ff0b49 0x3c3e109820d0c66 0xc5407780f70009 0x3c560778f86800b) (w 0x13d278ec4bb1425 0xc3c1f54f2589b6 0x5d407488311e97 0x20c643b846503d2)) (q (w 0x2304232820310ed 0x2400780130fae 0x3e1e30b88949e9f 0x21dc460853b1c11) (w 0x294c2324f9788ca 0xe4c11f8f869f53 0x24bc30783150842 0x48400780090026))) (q (q (w 0x3a527cbcf4f1f2e 0x21dc7cb88c10dce 0x10845b54f9788ca 0x3f7e11f84d7062a) (w 0x21dc71780db1169 0x3f9601588c508ca 0x3fa601580db1189 0x13d441883b50d59)) (q (w 0x21c6b186f51f6e 0x385c29e89b901d2 0xac46288bb114e 0x8fc26b8315072e) (w 0x4847f2860f025a 0x3e5c45687cd1fbe 0x24210846510ee 0x20c67a78013001e))))) (q (q (q (q (w 0x22b44188fe91169 0x3ea2418cf4f1f2e 0x20c646088310c2e 0x10ba453c5951ab9) (w 0x14f450c48ad893a 0x26e63468ed89177 0x3c00487f508ca 0x28741ad4a198026)) (q (w 0x4c41887f5079a 0x21dc107800f0012 0x350c44c483188ca 0x20c62328831143b) (w 0x294a50eca1d08c9 0x350e7e388950c2e 0xac3e8861b1c35 0x4c36e8d6b1162))) (q (q (w 0x119443b800f0012 0xc2c70c4d5d865a 0x83c1068611112a 0x206c4288d4c9c2f) (w 0x28646ae8d43118a 0x167c4608e17143a 0x20c4232841f0c8e 0x99c0398016943b)) (q (w 0x1f3416e830f047e 0x1b5c1da8e8907e6 0x207c40d876310a2 0x7fc00780090026) (w 0x21dc717860f0dd2 0x1a84418864708ca 0x287445a8ec7118a 0x183c7e38f868daf)))) (q (q (q (w 0x1f5c4d985209a87 0x2400985950b46 0x1b5c6a149b3801e 0x191c20f84651c5e) (w 0x3c245842f1366 0x20c450e88b50a7a 0x4c4978a1910ee 0x2f5236bc00f0012)) (q (w 0x592109c213041a 0x3a62418c15f11b2 0x21de44c820d0422 0x226246cc1551955) (w 0x2aec6f049b39ab2 0x28760758f049433 0x176a55dc5830a15 0xe1c4d94bd588fa))) (q (q (w 0x846106821106fa 0x37924d9c5730bb5 0x160c6e74d4383a2 0x35760aa839a9ab3) (w 0x2956299814314a9 0x388a6e7c5630d71 0x18c7344de5862a 0x58c28e8c8306a2)) (q (w 0x1bea3c9c73b0f26 0x140a70bc0ed01e6 0x14b42834e1b8b06 0x2c4603a8b109c47) (w 0xfd2717c0af1801 0x140a734c3ef146a 0x15ac3ff4e998a56 0x15746734ec78a96)))))) (q (q (q (q (q (w 0x17cc1588c0499cf 0x14dc70d4c059e42 0x13ee29d84fa9c37 0x38e255dc5391575) (w 0x27d40b24e398b4e 0x12045be49f582c6 0x4443eb4b7d8cfa 0x5143eb4f4f8202)) (q (w 0x4347224f878276 0x1ec04087d69c8b 0x1bce07586f29f2f 0x25fa5c7c1d1171d) (w 0xd1a50cc4d71432 0x75c5e44fa99836 0x1a0435e83409793 0x3f7e7d4869a8d7b))) (q (q (w 0x19e47f2c5e90d35 0x19e460d4fe98a16 0x1eac5518f6a9fdb 0x12ec2b485ca9feb) (w 0x34ee03a8d3a9ff3 0xa3415582b50411 0xaae11f8b848413 0x3325c1c3151705)) (q (w 0x2e160fc80d70946 0x2f224f4c38713d1 0xe4a5d6c4c1175a 0x2e62800c23f0842) (w 0x58a802c59b096a 0x20be0318247105e 0x388a803c2271375 0xdc711500b89c2)))) (q (q (q (w 0x346201bc4e10076 0x15ec0054d1980ea 0x6c406b4e238b1a 0x15fc54f40d181a2) (w 0x2a7e0ef8c368363 0x6b261bc0ab1a9d 0x103a5d8c1a71762 0x1b946264d4f88de)) (q (w 0x131437285d6a01b 0x406e2d88d9ea033 0x3faa80ec57b0a09 0x43c55d5021882e) (w 0x408e29d81749577 0xa7e14f829d0675 0x20da793c5ad1e4d 0x366c0bd85050062))) (q (q (w 0x20de0fb85831576 0x3f5a695c59d1a55 0x40ae2a9849f08fa 0x13b42ae8a310a09) (w 0x1b4c5f388dea05f 0x38da5f3c6a113ee 0x132c4d14e378822 0x403281ac5db0bc2)) (q (w 0x13146ff50378a7a 0x7ac81a8dff8996 0x161c4d1503d8a7a 0x14f481a903d14b6) (w 0x12742904a5b83d6 0x296e3728a5aa06b 0x393281ecdb911e5 0x3926479850d1c92))))) (q (q (q (q (w 0x23cc72485d52079 0x14b430c8ef09c93 0x40f64798e4911d2 0x224a81fc4cf1aa5) (w 0x410647988991582 0x22642c8839d1fad 0x199423d8fd6a087 0x410c293839d1f92)) (q (w 0x226452c904105ea 0x23cc36c8619207a 0x193a1cece4911d2 0x133c17e4fc999ea) (w 0x13045aa8c7285fb 0x1da440c877a96ab 0x23cc1d488928ef7 0x2bdc2f28ceaa07b))) (q (q (w 0x14b4270858f0a06 0x23a447986dd207a 0x146c7eb45e59c92 0x164442f857d05f6) (w 0xdf4560855d175a 0x7544498b050c26 0x2264296853510f6 0x3924474839d118e)) (q (w 0x149c2f288e111e6 0x3924474868b0d32 0x3f5a1cec8f30db2 0x99a28dc4c50996) (w 0x1b6c726452785d6 0x2ce41ce88eb11e6 0xe76479839d11d6 0x237a2f2c8992075)))) (q (q (q (w 0x1b763098aa11902 0x296c43d88c70dd2 0x17962f28bfb11d2 0x193a374c4a91119) (w 0x2eca446c65b05f2 0x159c6234af78b3a 0x26464c885c0960b 0x22645814b398ace)) (q (w 0xf041e1838c9767 0x2236446866497f7 0x213a623c5b32035 0x1dee36888550ef6) (w 0x313647886e71899 0x2eca675c9b911bd 0x2ece478830b0dce 0x23a2724c20b11bd))) (q (q (w 0x1b9c36e501b9db6 0x14ec43d8bb3118e 0x23c4626852d11d2 0x1896312896c8dbb) (w 0x30025d9c1870391 0x78c626c9bf05f2 0x36c80d503b9606 0x1b7447388f1073a)) (q (w 0x189236ec8f119d6 0x23aa675c59d0256 0x179647886dd0bca 0x1b7661d8b611359) (w 0xbe617c8c710699 0x39a1a6c3e312d9 0x338c2e5432b8656 0x554347852887c7))))))) (q (q (q (q (q (q (w 0x1ac03186f496c3 0x200c1358bc69877 0x31c03e80cb00ee 0x38bc0e440c7a056) (w 0x9479440cb87d6 0x13d4279851312de 0x202440389d91302 0x2f1e26b859d0b82)) (q (w 0x712395c1430e55 0x22b402c8e2f8156 0x2fee1de8bfa9e53 0x333a6ffcdff11d5) (w 0x1a2c633501b8c22 0x15ec473503d91e2 0x592820c59d12de 0x8603380c10042))) (q (q (w 0x71c0e680c909a5 0x25b41da90410242 0x171c4038981135e 0x75481e88e90b3a) (w 0x11f4815855d0966 0x17944708dff0b6e 0x23c41ce855708c6 0x2f9c33d8c6680cf)) (q (w 0x26bc43d839d0b3a 0x14d439540c1900e 0x2f1c47445c78d16 0x21ec2bd88e70b8e) (w 0x40ac2ae84b300ce 0x5ea033c8f11bfe 0x164c087853b018e 0x37fc2db806703be)))) (q (q (q (w 0x23c41ce86b308fa 0x179406088e0818f 0x75c2e588f11bfe 0x1794470855d0966) (w 0x31c42f40c19bfe 0x147a060c87b0182 0x23a434580c789c2 0x40ac43d853b0182)) (q (w 0x1acc6ff85b70b26 0x3f5c24e88f1073a 0x31a060c47d00ce 0x3022063c68b0a5a) (w 0x1cae03a863f13ea 0x201c4d789811b75 0x754259855d0b96 0x127406388e90182))) (q (q (w 0x1794470902b1fae 0x37fc2db80670b26 0x23c41ce86b308fa 0x231c308872a93eb) (w 0x1d043e189f51c92 0x23a42e588131016 0x13b406081d5018e 0x19c7eb8593093a)) (q (w 0x40ac2ae84b311c6 0x37fc2db86b308fa 0x179447088f1073a 0x231c210901a80cf) (w 0x7542e5880b0f86 0x52c11684068183 0x2c242f685f51fa2 0x22647ee86532006))))) (q (q (q (q (w 0x13fc060869311be 0x16dc0ac850d0a82 0x17944708dff00ce 0x306259855d11e2) (w 0x63a329c95f1425 0x3240e3418f8946 0x3f5c2698557039a 0x16744b683b5031e)) (q (w 0x11f48158b8d0242 0x26bc40987410b6e 0x12cc2ae85cb100e 0x23c41ce8dff03aa) (w 0x23c2064c5e511c2 0x30406488c71dea 0x2f1c47340c191be 0x30443d86571c0a))) (q (q (w 0x37fc2ae84b311be 0x3962033c06711e2 0x19c2ae859d1596 0x12cc1ce85e511c2) (w 0x164a033cdff11e2 0x11f4231849d018e 0x1e4c16283e48183 0x21ec46f83bd1f2a)) (q (w 0x238c09085c702aa 0x1ec440586a111da 0x172c40389af1026 0x78479440c9873a) (w 0x324294855709a6 0x172c404898f1d7e 0x15742f288e10d42 0x3047eb85550966)))) (q (q (q (w 0xe743598dff0b6e 0x23c4345847d2056 0x21ea064c06711d2 0x39b20c7c1d50b8e) (w 0x3e541a88c070ce2 0x322251c6a1077a 0x3f5c2f288e1031e 0x16dc03388e90182)) (q (w 0x23c41ce86b31bfe 0x3f5a033c47d2056 0xbe2060c5b10b66 0x27c24440c98dc2) (w 0x103401184f6831f 0x102c5b142f98442 0x155e03b8e1489a7 0x170232bc1e11ab9))) (q (q (w 0x176a349c59f096a 0x13ca033c5df00ce 0x13ca395c0f307fa 0x53c1b0479397ca) (w 0x1f3a4fac68f0652 0x1674323895d19e6 0x2f1e0898c7496c7 0x2a525f3c1131ee9)) (q (w 0x1494291841b0b2a 0x402c2a98d9e98eb 0x14440181031a66 0x22bc5e38525094a) (w 0x14bc27088f10d16 0x43c4e84cf38286 0x13b45188a2e93a3 0x28be297814319e6)))))) (q (q (q (q (q (w 0x100a679c1191ad1 0x31c72188af01ca 0x237c77a88c681cb 0x26bc0b289f700ea) (w 0x171440988070e82 0x23840ea839d0d42 0x390c6794d5d8bca 0x21ec0748d5d0b2a)) (q (w 0x23e437288eb145e 0x53420148f98aba 0x22640638e43115e 0x387428384170182) (w 0x392060c4e111f2 0x379c6998503188e 0x23c427088990182 0x31e37581b08183))) (q (q (w 0x1f3a47cc57b1569 0x15ec5a54a2f9242 0x2d2e04c8cf4956b 0x112a679c1d31ca5) (w 0x34a6a7c44d1a9e 0xe2440e4d5d8156 0x247460087989ad3 0x14b447842f785ee)) (q (w 0x105c66540c18182 0x379c0728d328f33 0x39726ffc4e10a5a 0x30ec3e74e4982a6) (w 0x38961de8e249ca7 0x106272ec3bd07c9 0x1dc2242c035090a 0x1ae42d18f6f08f2)))) (q (q (q (w 0x3b846a686d10d6e 0x1e0c38689af108e 0x3c43794ee18d42 0x12362468bec8de7) (w 0xb4242cc59d10b1 0x3ada168c371055a 0x25c24443718106 0xeb41a240978826)) (q (w 0x2cd459243ad8462 0x12142f94b25a026 0x22140158886966b 0x234401588d297db) (w 0x3ca66cf85ec9d6f 0x3dd649e802b128d 0x154626c85630aa1 0x406e2b9857f1fc5))) (q (q (w 0x284a815c3271469 0xf8435d82c308e6 0x1aee6ee8cb707ce 0x16d281ec36920c9) (w 0xfaa820c45908ba 0x4fc781504383d2 0x3d8e2688f629e07 0x17142e485611de5)) (q (w 0x3fe45094ef39dde 0x1cae39584f8a08b 0xe241ef82a10d6d 0x25b41668d4ca093) (w 0x4ac5e58354a09b 0x1a346c54bcb89ae 0x10c602c84309b17 0x2f027c3c1491f0d))))) (q (q (q (q (w 0x16c42e34bc18b5a 0x34a60f78d288b8f 0x27aa5c4c11d1711 0x1a3c59849eb82aa) (w 0x38e62738e389663 0x23e24e8c53913a1 0x18641b848f989c6 0xf2e1e58b2486e3)) (q (w 0x40822e7c6e10b9d 0x18445994b258232 0x5160a28eba9667 0xe6a75dc61d2079) (w 0x120c6c8439b83c2 0x401620e90049b23 0xbda68cc6111a31 0xbac1d142f783f2))) (q (q (w 0x1be175806e8747 0x2072257c0eb095d 0x1844800447188e2 0x2d560e98b54903b) (w 0x358a6bdc4a51af5 0x49c4174d6381ee 0x2eb60eb8bac905f 0x1aea002c8810009)) (q (w 0x3d447946bb993a 0x62c1e34c9d9122 0x313a0c5c6af1802 0x39fa1e3c5770b52) (w 0x187c3928c071f7a 0xe246b24c4f8c92 0xc7c7d584569acb 0x4a4092812b1a8e)))) (q (q (q (w 0x187431182891ace 0x12c2144cd4708ae 0x152c35c431f898a 0x412466e454b8d46) (w 0x21543d885670d42 0x409a66ec84d131e 0x39fe0b28163024e 0x167c69884571876)) (q (w 0x3d1625d8f449f57 0x18c37f90271229 0x38d248ace7f00d6 0x38d6347800d029e) (w 0x1b843198c7b1871 0x3ef604c81aa9cff 0x40061e789bb1802 0x39aa6eac6df1ba9))) (q (q (w 0x12547464e6b820e 0x26046f08f330a2a 0x378224ac12b130e 0x35e62fe85fb1af2) (w 0x2f562d68bd51829 0x7ac0bc80511e4d 0x3c9e0a18a550a66 0x1a141938fd90531)) (q (w 0x21060ef88409fb3 0xc541a88c490669 0x26ce2d489b29893 0x273e26b89cf1ca1) (w 0x3202744ce8911b9 0x22440958907165a 0x185c4a485b71d12 0x110c0b0502191ba)))))))) (q (q (q (q (q (q (q (w 0x22448418c9d139e 0x135c72887f30e82 0x26dc6244443927e 0x27419e891901ea) (w 0x1fcc3b4870d0886 0x2cb482c89071ca2 0x24fc26b8e891122 0x252446e85b712ae)) (q (w 0x143c7a14443a042 0x14dc715450f877a 0x3b42221c8dd0886 0x2374221868b0a62) (w 0x26de2c18dfe8887 0x112a221caa10885 0x40dc4484c4997ca 0x3b3c4a444438886))) (q (q (w 0x2d2459944438886 0x168c5f24b4989ae 0x16dc5968c669c57 0x110e22189070d1a) (w 0x353a596c5a11c55 0x61c2ad4e2b9e32 0x3a260e988728ab7 0x1cdc3a0881310b1)) (q (w 0x167425a85c890b3 0x26046358b809e33 0x3c64404880713b2 0x110c4ad4c6b89ae) (w 0x408618583f29e87 0x1f9a81ec61111b9 0x592687cd471a1e 0x3d0c4a8885918d6)))) (q (q (q (w 0x3cec1e0899698d7 0x86c10b831512ae 0x3cac4ae49979262 0x1e5c4ec8ad109a6) (w 0x4b479a89970f22 0xe5c4988957103a 0x135c7a18951062a 0x265e47988dd0436)) (q (w 0x17c40e812106ad 0xcdc132889101d2 0x1e5451b87651416 0x237411f903d0f22) (w 0xd5e4cb88f3062a 0xeda827c6e7137d 0xdf48278919070a 0x992828c8c512ae))) (q (q (w 0x2aa43c487651786 0x3dc37d81df20a2 0x27e25e1c93101d2 0x1e0c206840b20ee) (w 0x22445e18a3f066e 0x3cec1a981210256 0x256c498895706ae 0xe5c46e823f207a)) (q (w 0x3d0c4a888f3062a 0x20721abc99709ae 0xc5446e8357025a 0x16744a8435791e6) (w 0x2a8446e48f39e86 0x3d0c72a8950932f 0x1b9c16c4a3f8842 0x5c402f844d1e0e))))) (q (q (q (q (w 0x43451f891903d2 0x48421089f90f7e 0x40f47a18951118a 0x265c44888dd047e) (w 0x237216cc35712b6 0x25442ce82d90e0e 0x26e448342d99e86 0xd5e48c895b05b2)) (q (w 0x2d3a4cbc61312b5 0x265c34d8541021a 0xe7434684ed0a1a 0x3d0c4ad82d9120e) (w 0x754479899e932f 0x3d0c4a88891193a 0x23ce1ab8997065a 0xb6448381210282))) (q (q (w 0x26402780cc933f 0x400c12a8053060e 0x1a1401c83611b4e 0x316c6c84a3f8d1a) (w 0x10642419041113e 0x120e6d58a3f10ca 0x23140e781d710e6 0x3d0c4a884ed0a1a)) (q (w 0xcb416c890712b6 0x21964cf8357132e 0x21cc78380731afd 0x237481e8f4312a2) (w 0x23140f98482913f 0x227c19684ed0a1a 0xb644838997133e 0x25442ce886512b6)))) (q (q (q (w 0x157c5f242d99e86 0x276427b89ad18d6 0x59409281290e72 0x327447981d500ea) (w 0x135c4ab82d91122 0x265c1968f4312a2 0x256c30988dd06ae 0x4a40308b6485b3)) (q (w 0x4e40b843578482 0x3b8a432c89101fe 0x18644488083061a 0x2b7244fc95b05b2) (w 0x1f5412789071166 0xdc411b8865113e 0x224416c84d70106 0x256c2ce86e71232))) (q (q (w 0x1722432cf4312a2 0x254426b8f071d6a 0x25442ce88651e86 0x82c16c48659e86) (w 0x2314581489f92b6 0x255c04e89190616 0x10e42e1409d85b2 0x27644c088091702)) (q (w 0x2e0221cc59d0fba 0x13cc21a843f13c2 0x10e62ce84d70872 0x15c11b812f0095) (w 0x115c27b8371014a 0x111421f8f07176a 0x255c53684b3096a 0x15942af84d71262)))))) (q (q (q (q (q (w 0x227c483809d0872 0x256c16c88650b3a 0x1fbc7a189511122 0x3c22025c7eb13b2) (w 0x12c211841d086a 0x24c44ab87eb13b2 0x10e42b2855f09ae 0x3d0c4a88865013a)) (q (w 0x254426b859d12ba 0x12e44881df1e86 0x27616c861712b5 0x241a211c7051825) (w 0x1da47e68b0915ba 0x25743f9822d044e 0x224426b88c50b3a 0x3d0c4a882d912b6))) (q (q (w 0xdc41868281046e 0x22440eb88730106 0x3d0c4a8895b05b2 0x1b9c211404b8096) (w 0x2244462804b1232 0x256c30c895b05b2 0x135c1dd404b85b2 0x241a1ddc1d501ea)) (q (w 0x24c44ab83bb0792 0x3d0c4a884ed0a1a 0x12c04e815912b6 0x24643738e7a8777) (w 0x12c0ac809d0776 0x256c7a184ed0a1a 0x13b437390828097 0xb64025895b073a)))) (q (q (q (w 0x298480f8890813b 0xb641ce809d1232 0x3d0c4a8895b0096 0x5ac0b78c0c8777) (w 0x241c3468c110a82 0x183c276850d0776 0xb641ce8957067a 0xeee7a1895b0096)) (q (w 0xb641b0824f2051 0x12c1ce83210d1a 0x45c84e43c992b6 0x256c025839d0792) (w 0x3034114909c8793 0x12c1ce868d0792 0x22421e4c2d912b6 0xf244838a61021a))) (q (q (w 0x25444ad804b073a 0x27604e89191e86 0x274503822b20cd 0xb64025839d0776) (w 0x1a1c607404b92b6 0x5ec7e6809d978e 0x15cc6fc42d982ea 0x45416c43bb89c6)) (q (w 0x14ec4ad42d983be 0x19c47b042d985b2 0x108e0f38f028793 0x13d426c84db17c9) (w 0xc84533443989f2 0x15ce14e8266887f 0x25244ad85351ce1 0x50c16c893f0096))))) (q (q (q (q (w 0xb6449f804b1292 0x15ac3ec42d983be 0x1d44b347058ac6 0x18437c863e90cb) (w 0x18607990271a8e 0x18427a8d0f1da5 0x33e461682c70596 0x75422b87711426)) (q (w 0x1862cb859b09ae 0x202437cc59d17d5 0x135c26981d513b2 0x239c4748e4d0096) (w 0x1d417c8260913f 0x1dcc67c8c2d058e 0x377431f8e170eb2 0x23b43d887410ec6))) (q (q (w 0x135c27a81d511c6 0x3934473804b196e 0x204c37c426191d2 0x393402581d504c2) (w 0x2faa130c8e711d2 0x1d04407863f20ee 0x3cc1308847108a 0x238c47684f501da)) (q (w 0x393402584d703aa 0x98644f88e711d2 0x144422b902702bd 0x32dc030859b0b2e) (w 0x21146ee863f17d6 0x29343d887411012 0x227c13087e713b2 0x23b44738e4d0096)))) (q (q (q (w 0x18647481d511c6 0x9860af8f1102c9 0x1ad2163c59d2099 0x2ff217cc98f163a) (w 0x159c03046f9885e 0x75464d406189da 0x159c06088e6913f 0x22ce20e8cd48183)) (q (w 0x189a462caa111bd 0xc6c71048f38b3a 0x2e2c1a849678702 0x142a4cbc9871302) (w 0x79403344138826 0x82c46f86270b2a 0x1794470839d0a6e 0x267e3728a5b10f6))) (q (q (w 0x1da42fc88551f29 0x135c6bc83551796 0x1a844f0c3bd0256 0x23b419e88df073a) (w 0x267c47385e511c2 0x1b941058a5b10f6 0x27145108a7e867b 0xbac0378adf069a)) (q (w 0xee41c086a103a2 0xd361838ec280df 0x18b43228d491f25 0x13441a686650cc6) (w 0xe041dc806f10be 0x21ec471889906ce 0xcf446386e514b6 0xe742f288e10d42))))))) (q (q (q (w 0x268c0528a5e80df 0x2e6c061812103ca 0x1f240e882eb0e42 0x132c28d8ccf10be) (w 0x21ec03a84b309a2 0x33b2052c6110842 0x99c110823b054a 0x30e3b1872104d2)) (q (w 0x1fcc5998c7d12b9 0x1d6438c80c30f92 0x3cc0768e170dea 0x135c03a88e311da) (w 0x30e245861106ae 0x15740618b7102c9 0x7941e385dd1fae 0x30e4d184d700ea))) (q (q (w 0x1d8c6b28cbb1d39 0x49403787b10e82 0x16544ae8b8f0fe6 0x23b40f280c31d7a) (w 0x184421086e511c6 0x74417580a509ae 0x21ec03a85e511c2 0xe7452d833d118e)) (w 0xdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1153051262549876912),(2,6287759928510736227634058669236230),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,693328631907169929454030012421),(20,129659803073003585993244677),(21,16979255381),(27,1121514519010779269),(28,124807321936022),(37,138546787311701),(42,8191250689517230932103),(43,15089819494550180372486),(45,74356280566225577106915463),(48,4340881351378111121772842766901273),(51,77379554490087313092378676),(55,616564265563502554328582225937),(69,92369178460297),(70,99517144965267),(75,71334740884036637108084869),(78,65289853387404879456182405),(82,557136190694008449590901506089),(92,936844940499099784),(96,7932910668354020941876),(99,8302007727800557510816),(100,139101174374562),(101,549703715124060718528118079633),(104,8228184702363708260488),(109,563003285574426679),(111,155037179535383),(112,56494056015493839418056447216622551044),(113,126033542186047456325828627),(114,75263823593770421912248452),(124,1918569481602930360324),(126,1176501089039917271056484411686916),(162,7969961814378463568007),(190,155035032051733),(197,8080543201829485658274),(199,8707854109071898083461),(203,66801195282510481150058631),(205,7674638250120938897544),(215,7674705805214861066376),(216,9445746394417000456352),(217,8301732974134400450693),(218,8117427683325862142100),(224,67405289149334536252956812),(248,7181353014),(256,1720513058646966366),(257,136903627645081),(258,4612122914324513988628),(259,1130524467044843668),(260,140753059029157),(261,140754199961769),(264,959356339216719933),(265,15570935971),(270,1315079681447624741),(271,1315075283132653572),(276,824258248953725061),(279,12148121733),(282,810742502202318980),(284,1396146124611772457),(292,3457034751261902909926668778704163414525231110),(297,100067236446375),(298,95668787273862),(299,100067236438150),(301,1072075721353374567144484126761),(304,1012719580152844817852717539348),(309,810732055700734004),(310,1139532215585603648),(311,13826056359),(313,212951379493209001652161396740),(321,837764099563708551),(323,1139540463332327612),(324,37729248325347791434723999827214144285145443786756),(325,1806001728584532012),(328,4501442450982103867417),(330,309518561091926601535249137708),(332,102266259734690),(335,1387137825576951828),(341,1396146124611723286),(343,3210116303933598277654),(349,8744603462786767601812),(355,1720443783642538031),(356,1720442132025958439),(360,105016045478050),(363,67103500285672163697148052),(364,138550613057660),(367,1441187618040913952),(368,14610298719827592028177),(371,1391626030229389320),(375,32038895664264827462058000),(377,837766848812695697),(379,8117436684477937098892),(380,69288544883578605848372787587114876972),(382,9445872504002122743953),(392,1387199398966370324),(399,8781663611061588770958),(405,7748474768760792842387),(408,11363464595622852853780),(414,9187491957590903676980),(422,102266460979345),(428,1121512867729973332),(429,104465886920854),(433,13023869716791220813832),(437,1396149423549374502),(438,155037179813915),(439,126941712344346214680379418),(440,1121489227089125521),(441,7010614031154278482062),(443,67102467358088673363148942),(444,138555311210687),(445,1022421581635739802),(454,32038895677780574549164076),(455,1153057857002242201),(456,945823670625571699057339252780),(457,31435281358731397845794838),(458,136349710737462),(459,391858251249369095),(461,8191178622027722571921),(462,136901278269492),(463,106115020243117),(465,31434469571377318393446417),(470,1139510223473844372),(475,14905446628856175190060),(477,1013430326977274009),(483,140752589643984),(484,1396161518378606633),(485,869299743725363362),(490,2695479),(492,28412155116929533650141204),(497,29319845686869884097708052),(504,6004046380725060558775057798996004),(507,80273342496835),(510,32039670540121858879045636),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(519,1459212463857246212),(521,8117540287063461625989),(524,116561924366468),(529,84122572824711),(534,14362984647),(535,13826056326),(536,14564253847),(540,102762605791365006471888902),(542,14020592917858610585653),(543,968374537346662550),(545,138555177050236),(554,433311053604868139712348897324),(555,15053020595190753755202),(557,923326993851793540),(559,563010433540956247),(560,932334193106534532),(562,12886237208),(563,986377388634980484),(564,1585320401323090000),(565,65894242622850078675615876),(568,307041169708493863709477290050),(571,200118431686700),(577,22747206422333768127201349551643904196677416960145),(578,14228693133),(582,13209409045029043445839),(586,562164084249966782458080325710832329916441),(587,14094852772111974023247),(589,128452427041132916653998094),(592,140754468946125),(593,4650225376860410479703215010371100054871441430),(594,9076770979996205965462),(595,9445795929614452318384),(599,3209972179399069605907),(611,77379554490089513927573649),(617,1531277205324841037),(629,32039855025575894636969988),(637,1121513419298078873),(647,33249297390059431609688086),(654,1261025489527685125),(656,999917878962077846),(659,89464347867006408832720904),(677,1711436584253612092),(679,1531276106215890964),(680,15385147559110341468186),(683,7674566194725924208775),(684,4543789646985258791548578461524104),(685,1126023616800710866),(695,5192910944804286691784377194242141),(697,89464347776934416285474824),(698,9445872500154771898583),(700,1139547059999383758),(709,31435023104301719850483720),(739,136903896260761),(742,1117016417277452492),(743,1139531664957227170),(744,3210102794234831904775),(745,71945804071843358302318007261224648710),(746,1139547611499757736),(754,12953485364),(755,58337386136381010359820311),(781,1139547609217966233),(786,4612109404625277739030),(787,4612109404625479065625),(788,1724939137402552407),(789,31434469634434311320240136),(792,200118431744044),(799,10330568516987066195975),(807,16040706222),(809,465523892186404555211658022938705217830956),(811,8191322743263783567505),(812,227054990278678),(825,990910129817165977),(840,2535563670948496279326200072478766),(841,193520556802127),(854,12581147871118228906022),(856,138555311210682),(861,517282369375186869726752533728843304239136),(862,1157564209300938900),(866,1153060607593136290),(869,169880855437394),(875,1335320),(877,139104932864213),(878,27808503967441504128147476),(881,762659318920820336917485920260),(884,1630351),(887,1751936540138848260),(888,1108005919353659542),(889,14499438108649850052614),(890,1787965337157812228),(891,574472487149460182266731077652),(892,74357239927539943622688902),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,9482747974450886811784),(897,15385147558008749203476),(898,2535563672762438451610998977085456),(899,423386197419958294),(900,124824616366432827151122451),(901,140754468643009),(902,3547445),(903,1751958533056086060),(904,1860038327513047078),(905,1769972931565568044),(906,3318029),(909,3318031),(911,3481873),(912,3547409),(913,126035017979635242799349786),(914,14352044320389790793794),(915,3099161102320341663748),(917,6896281736338326593711902633959430),(918,3350805),(920,116561924366473),(921,1107986124788383891),(922,3350807),(925,3449113),(927,3514649),(928,3547417),(929,3186971),(930,3219739),(932,3318043),(933,3350811),(936,3318049),(937,3350817),(939,3252517),(941,3350821),(942,18135842811238431282331656),(945,3547433),(946,3481897),(948,3547447),(949,14499618272979467206722),(950,14794766178158820032578),(951,1783483730447679532),(952,14942340130748496445506),(953,1819512527466643500),(954,1842030525603495980),(955,32038674262801896899411984),(957,4501501007122907193382),(959,1139534415078359193),(960,16980582583),(962,13023964316573926596628),(963,4612100396326377136148),(966,262463237744544753136515039236),(967,17181909175),(969,6896281736338511092681136326983686),(972,990910129816895621),(973,139102516682914),(974,3252549),(975,12101532540045590077457),(976,25389877416324768745963524),(978,2535558721303479567159450793091080),(984,3547457),(985,3285317),(987,3318085),(988,3318109),(989,3318111),(993,3449161),(994,3481929),(995,3514697),(997,80273342496875),(998,756685010740740136),(999,14610298737421724516418),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,963850593599782998),(1004,262472305868950137102397882384),(1007,15385147558010427047996),(1008,27808430157955459302195208),(1009,77379554463060768196919446),(1010,129757942939685),(1012,2810153),(1014,188574633541694),(1016,3837314625583305908231),(1018,819735405523927094),(1021,684627416702812184),(1023,262472306053458114634320543810),(1024,1008886589873487968),(1025,810728206269186100),(1031,3514721),(1032,51177427936563469212387987541813526534),(1034,1715931938147811398),(1036,3449191),(1037,3481959),(1038,391843407506776086),(1044,136354073264332),(1045,1116993323170717828),(1046,1860053722890649650),(1047,247725469443760135),(1048,119996218070701037062397972),(1049,1153052362061652173),(1050,56826646987983072070380302455355416580),(1051,8302007727797671501972),(1052,544758907138954726934582444164),(1053,55314555042511816999641128),(1055,37781330218940160975093792),(1056,999919526551429270),(1060,3137877),(1061,1153060608667197628),(1068,1265564827444174880),(1069,12282405037),(1074,29319919527894322736472084),(1075,29319919473864321951539220),(1082,116561924366501),(1083,14295523380),(1088,548888),(1089,7047444454062500708488),(1094,9445795942808659017921),(1097,139104932757692),(1099,1139538264174731440),(1101,1585389678407458848),(1103,106390084249001693230407705),(1105,1139534415213011092),(1106,103366241173637),(1107,9076770979996205047879),(1108,999917328065290406),(1109,16980222145),(1110,14027382918),(1111,1121518367436087446),(1113,12101532540046865457160),(1115,237502900961340),(1116,140754200477912),(1117,1153058408905498777),(1118,27808430103891370167140360),(1119,7969961830873688367239),(1121,16980582620),(1122,6715425538595449282585),(1127,31435650392705808942235656),(1132,968378385771675814),(1138,15384967400829514850324),(1143,2150098843603716468584700197396484),(1145,4612122915424361177113),(1147,8560239617486827618436),(1148,137453853434069),(1153,12618009843414642122777),(1157,1108003718585311413),(1162,123622995615119366364069913),(1166,869296994543485073),(1168,14647012062339038109700),(1170,869298093987987519),(1171,15053034108739421585474),(1172,2150158270771006118239079124811820),(1173,210013231210558),(1175,136349240836228),(1177,8782540868951955669640180626825224),(1181,210019539492955),(1186,17614096554156082120614521895129235460),(1190,1396149973305188390),(1194,10330568516986596392967),(1196,210014908981327),(1198,188022797295698),(1199,1540284404713799759),(1200,1139548160517644476),(1201,1139548160517644349),(1202,2892057),(1203,37781330218942360132517910),(1204,1107989974220185750),(1205,136354543165649),(1206,210015110283326),(1207,1540282755446382614),(1208,779213455983067284),(1209,14021056788617746849869),(1210,227055460081726),(1211,28412966809682178847457300),(1212,28412966809682178847457288),(1213,108313439240333),(1214,11363577188362316300313),(1215,11363577188362450542617),(1216,3383639),(1217,2810185),(1218,3468379736411123925000),(1219,3383607),(1220,2547993),(1221,18740379584583234373206036),(1222,25691961310803128658108438),(1223,3416445),(1224,37783433305411993916276796),(1225,37783433354953239219109968),(1226,37783433354953239219109920),(1227,15237402456538739040278),(1228,945823065719922027822490066988),(1229,140754468946140),(1230,6247190149987231109247751772323846),(1232,1544786353395785750),(1233,1013432525396541492),(1234,232759023736076107084845989908),(1235,1130524467246309524),(1236,1396149973036736534),(1237,864796143829500051),(1238,1531274456680013844),(1239,3383679),(1240,37782510945686460199043127),(1241,9445746396066469290144),(1242,1153060609405583580),(1243,9187491980683735900322),(1244,16711688375),(1245,106115691282594),(1246,8117540287063797440665),(1247,1153027620096721056),(1248,1153058410315030681),(1249,136350247157824),(1250,37783433354935644885319712),(1251,936832844864536709),(1252,29319919527919614859411478),(1253,3137889),(1254,1724931989905735712),(1255,391859901388996628),(1256,1013427024415604872),(1257,3121461),(1258,2941271),(1259,26297272815877679992971289),(1260,3416405),(1261,29319919527918515347783700),(1262,188022797295701),(1263,1139547607807819828),(1264,36876111706361570022318105),(1265,29319919527919614859722784),(1266,3137845),(1267,2892097),(1268,37781330218939061262123040),(1269,118210453495986),(1270,1878030185027371028),(1271,3449173),(1272,14094852763866106617878),(1273,188574432346206),(1274,118209782268051),(1275,1720442134173589559),(1276,1860043827017605158),(1277,1121515068900688019),(1278,1992356458997280194564),(1279,2629943),(1280,855768601864618126),(1281,135802303979668),(1282,436896996973273129),(1284,999883789940473998),(1285,11363577185613537116185),(1286,115461898521152839534247998),(1287,210014103650355),(1288,140754468700348),(1289,262470492037476332793191841836),(1290,123709488275664),(1291,9076622340864785694855),(1292,26297272838395678129823769),(1293,12617949331),(1294,17613609726801040847736056702350442500),(1295,1107986125593690175),(1297,67102135271651103980306574),(1298,74356907723996135383269511),(1299,262463237560108839246212947972),(1300,11806208974137992618001),(1301,74961592098329422049050774),(1302,12544348973408069525524),(1303,2150158270771006118240176891420676),(1304,84122639433780),(1305,139102651064473),(1306,105015844151461),(1307,3416373),(1308,1153060607593390268),(1309,77379812613877415105822880),(1310,9445854485756329459865),(1312,17249050688),(1313,29319845709414273399390228),(1314,959364587232329875),(1315,11363433067675876753413),(1316,3137857),(1317,1724914395571945504),(1318,3514709),(1319,9297843613625530097688),(1320,9445872504003532390573),(1321,127556302217379),(1322,123709488152729),(1323,3383655),(1324,16980336855),(1325,1121520014354227252),(1326,14429888659),(1329,9187302803108221173913),(1330,3579060199205053571094),(1332,118208439959606),(1333,1153060605781213337),(1335,1715904446934171668),(1336,1391681012522254396),(1337,127558516318245),(1338,37782326356633689086378022),(1339,127558517137613),(1340,1396151622304153638),(1341,1855518784765788192),(1342,2398346975799809458208),(1343,4612100385331395133472),(1344,2531625),(1345,972865490711019653),(1346,4021867631414518071340),(1347,37783433282875301464260644),(1348,102770058275970783923052564),(1349,10921215642752396894246),(1350,3449175),(1351,3137879),(1352,31435650401719606072344584),(1353,31435650392705809076453384),(1354,31435650401713008331194376),(1355,3137847),(1356,4501428926438655279142),(1357,83572547723273),(1358,8707854109071898083473),(1359,122060555886739),(1360,47832447131673),(1361,3449129),(1362,37783433305410893599178784),(1363,423374102792126511),(1364,1387141674270367780),(1365,100617461989524),(1366,1540284404713799750),(1367,2793801),(1368,75264709114053204440154264),(1369,8560081976655388745861),(1370,986405427121127564),(1371,1116998822943662096),(1372,462801633109047799366691630839095225425926),(1373,123709353918617),(1374,1396149973036736550),(1375,10330559516384881221654),(1376,139100905914530),(1377,14295687315),(1378,4501442454832206561312),(1379,2535563671855190409825249164050436),(1380,106397573658627413568126984),(1381,1724931989905834064),(1382,210022761750653),(1383,3121495),(1384,3514711),(1385,11363757328498919055401),(1386,22951977047),(1387,1153058408100176025),(1388,17614096554156082120619024945135108102),(1389,4612122915425703477313),(1390,1396151622304178214),(1392,208915598639164),(1393,1121502422369583264),(1394,1589806406750928928),(1395,29319919527907518889558048),(1396,37783433354950489835978772),(1397,9445602257235134111805),(1398,1540282755446382662),(1399,4612100385331260874784),(1400,19647332235247982129446932),(1401,37783433305411993916112928),(1402,1544788004811014176),(1403,3579082729299831341076),(1404,37783433354935644281241632),(1405,9150274191577006022788),(1406,28412966809694825110355993),(1407,2695465),(1408,999903581216882833),(1409,140750441808034),(1410,37782510954693660795731988),(1411,1261090910939324424),(1412,9187302802008508219542),(1413,574472488588427835350440443989),(1414,114860497212360430753120276),(1415,3579082729299831734292),(1416,10330559516385485201430),(1417,67102135280663800927486102),(1418,4612100396326712680473),(1419,1261090910939324436),(1420,14020088513049064480837),(1421,1441249191900200992),(1422,32947139699609123953328172),(1423,1531305793096949828),(1424,103366375415972),(1425,1711498158918287452),(1426,959356890315292805),(1427,25994340335139282386731012),(1428,436899197338763296),(1429,475423382946137693177195593753),(1430,32040039493021579400593414),(1431,1612349146718290007),(1432,7932955736241568268441),(1433,1477228511097069593),(1434,1062973771101798541),(1435,103915996954786),(1436,37783433305411993446514748),(1437,103366375415941),(1438,756695457309204614),(1439,99517749108884),(1440,11363577184513824161817),(1441,139104933036201),(1442,2695449),(1443,8707709976289488437393),(1444,3210116312179935485972),(1445,932341891500081297),(1446,1139548159443697837),(1448,8191223667918795579534),(1449,92368640614409),(1450,3579082717201176887313),(1451,29319845686869884097691656),(1452,100617461899397),(1453,65287897906426778783719557),(1454,210013029646387),(1455,18740379517029239962648584),(1456,999917328870719671),(1457,56826748429743767002486871229150052356),(1459,1265559329550417942),(1460,26297272838392927807021076),(1461,26297162157928486757777430),(1462,1013427026428895380),(1463,1153027620096835617),(1465,123314344747336099095494722),(1466,10330424401798990340103),(1467,32038895686787773938122796),(1468,29319845718424221567590425),(1469,2629913),(1470,1139535514053419196),(1471,3579082729299630407712),(1472,1540284404713824326),(1473,26296165957179615255666708),(1474,7637821338010592051336),(1475,972894631594008597),(1476,127557644492933),(1478,1261030437799796758),(1480,10330415389651463372805),(1481,136904768676053),(1482,990909028627644563),(1483,7674638263316085088398),(1484,29319919505397767626555414),(1485,31435023104301719850500104),(1486,7674624745369370738828),(1487,120960776315013),(1488,1261030437799796756),(1489,963862685744357416),(1490,9224480046622218576019),(1491,945853788350218387),(1492,210014103412795),(1493,1013427028241186964),(1494,3579082717203525869585),(1495,136904768675993),(1496,623988277804270929959900577932),(1497,999919526551486606),(1499,990912327162527892),(1500,118757524684948),(1501,15975159621249294188566),(1502,1531305793096949842),(1503,999903581149773966),(1504,123709488275639),(1506,113260906021007),(1508,11806353092076122742801),(1509,26297272838396777641328665),(1510,99517748904069),(1511,9445854497302006898841),(1512,26296424243129542303227924),(1513,19647332212727234408218646),(1514,9445746394417134674080),(1515,1337626268631859208),(1516,68010194893611054185111712),(1517,1873531533537984534),(1518,972895731307806868),(1519,1121500773102272665),(1520,1337586683192967176),(1521,10920940892388331929625),(1522,32039855016569794759639046),(1523,8117540287059971874949),(1524,15237506058023544078358),(1525,12987070831177568526368),(1526,1139528367697231896),(1527,123708011634850),(1528,1153045212618424485),(1529,84633883995366547087630344),(1530,1153058410315129045),(1531,1544748417559986184),(1532,1535784652907249672),(1533,3910993503941745344556),(1534,9076811514592278274246),(1535,1117010917370028164),(1536,106115557081250),(1537,1107994922022486151),(1538,8338919220998489505940),(1539,4095582550115855319084),(1540,12101532530699741241369),(1541,1927609368179474524),(1542,1107986125795016852),(1544,136904768684215),(1546,9445746394417134698656),(1547,9445746394417134690464),(1548,9445746396066469306528),(1549,8597155632980245651604),(1550,972865490711134341),(1551,139100368961689),(1552,16980582612),(1553,106115355779234),(1554,1153027620096721041),(1555,1107986125592977431),(1556,16980025491),(1557,1139516820879065241),(1558,11806353092076257017881),(1559,16980287669),(1560,1396163717401862163),(1561,1139515171947372722),(1562,103366240837765),(1563,52292129844532700326723719),(1564,140754468946108),(1565,1787965337627672585),(1566,7969952809929397239961),(1567,124807187701924),(1568,124806717800596),(1569,968391031027835033),(1570,16980385973),(1571,122609976647877),(1572,54500498020118270004719266001252843526),(1573,3210102798083458146326),(1574,1153027619358523552),(1575,517249969158843305591684190712518987489324),(1576,1107986125795221654),(1577,4058707070319363227680),(1578,7969714099905478295606),(1579,9445746396616224137249),(1580,15053034108739421659202),(1581,999899734335553686),(1582,9445849982156702089420),(1583,8301827554674377588872),(1584,8117414159882596286597),(1585,6494006103054195196039),(1586,9445746381770133438626),(1587,17181909238),(1588,1121500773102297223),(1590,9335065929974743187604),(1591,122113314174702019414425632),(1592,1139516821281816738),(1593,1261043631469527057),(1594,40878142403238242885338575753988800520),(1595,972878135564640404),(1596,210015110414398),(1597,138004548583588),(1599,1121500773102297238),(1600,140754200363191),(1601,1396149973036507155),(1602,1117010918041362486),(1603,1585320401255964704),(1604,29319919527918514005606420),(1605,10805051408),(1606,13208337185018053320745),(1607,990910679573217461),(1608,136354408882380),(1609,1116993323036450957),(1610,1720545485649223727),(1611,12986944728737795022865),(1612,6494033124651959435400),(1613,12987070831176964505632),(1614,9297969744653746610197),(1615,1711436584052031547),(1616,136353871487108),(1617,210014908588079),(1618,136354543165644),(1619,210013029539887),(1620,36558131129543863999969552929543888904),(1621,7932955736241568268438),(1622,117110941868213),(1623,10293760624173689438274),(1624,12654934847413067112486),(1625,968379483134885942),(1626,940931148534558564588571697184),(1627,1711436584052072507),(1628,1612345847780139015),(1629,10330559509787811454981),(1630,108211847831765446487040032),(1631,6752314572629116993681),(1632,31435465893740974772355080),(1633,9335047913926496157736),(1634,25636462686),(1635,210013029621815),(1636,63472786966907651102848931733105393708),(1637,990910129817288852),(1638,1441255788969967648),(1639,12101532530699875459097),(1640,14094897806459651350560),(1641,1441220604597854240),(1643,108312969494662),(1644,12101532540045589946385),(1645,10920940888539839766533),(1646,948372086954309136153215246398),(1647,990910129816895557),(1648,76170185763930494244798588),(1649,1589788262325731348),(1650,14094897793815267631136),(1651,959382182505652317),(1652,4361203391989789400602839052197981),(1653,4612122915424159850521),(1655,869294795519344656),(1656,1720442134375030846),(1657,1261061223655587857),(1658,932341890627543180),(1659,9334899274795613192337),(1660,14905446628855839596585),(1661,981902380337037398),(1662,31435650401713008196976648),(1663,257511175503540295367743766536),(1664,208919893876828),(1665,74961592143371466979074180),(1666,13208337185018053206023),(1667,19647332235236435579551764),(1668,940927525705171359821822599188),(1669,19647332235236435579535368),(1670,139104865722574),(1672,9335115471767049961634),(1673,9150557956290641444996),(1674,31435023095294520595759112),(1675,176479804309566),(1676,1333095729023189017),(1677,135252212474006),(1678,10920940888539705581575),(1679,7674638256168252850309),(1680,8117526762517664243845),(1681,113809185407112),(1682,8191286718314249896081),(1683,15385147561309096288306),(1684,1013423728363749521),(1685,4612122918174616682528),(1686,2941239),(1687,14942340134597927993410),(1688,14610298741271156064322),(1689,1121517267924459668),(1690,136349105725449),(1691,1004420928095387712),(1692,1387141674538803220),(1693,29319919473851127208026134),(1694,29319919473846178935898120),(1695,9297978721614351212598),(1696,106115020128404),(1697,10330469437794794242065),(1698,2398346975800010866710),(1699,15089828501747556081668),(1701,15827698275141298602004),(1702,210015110414430),(1703,99143871166979901547937796),(1704,8117490733720645304465),(1705,936844940499099788),(1706,959366238379032738),(1707,6493974569610130817159),(1708,123709488275637),(1709,1396151622304178198),(1710,7674638256168252833927),(1711,1396151622304153647),(1712,421967748591690496340042742049644080152580),(1713,3136315816840482070533),(1714,11806479192864682352657),(1715,14020088513050138124341),(1716,144295177675553770894369503931180553576493),(1717,140754200223897),(1718,1585320401456799761),(1719,96725429056282854917668884),(1720,756688860172288040),(1721,1139548160517742812),(1722,9335065929974743072916),(1723,7969961814378463568020),(1725,609131789255712080813857357972),(1726,170982246170686),(1728,9445804952207943655600),(1729,436896996973273113),(1730,37782510954696409440813088),(1731,7969808679346279424133),(1732,7010550965915685666961),(1733,1139547609419489463),(1734,16712122584),(1735,227055460081746),(1736,1044947826713690286),(1737,74356907868128918732193926),(1738,9076770979996205498502),(1739,10920940901734180749329),(1740,118757524643975),(1741,972865490711117959),(1742,972895727750684820),(1743,119861063303365),(1744,127558516908205),(1745,423386195876323335),(1746,139103120875733),(1747,1121496924476006553),(1748,563003285574426689),(1749,720660063086321797),(1750,6457112614906776092808),(1751,824251100920053800),(1752,117110136520837),(1753,9076770979996407218326),(1754,815243901531111464),(1755,7859128219301800099880),(1756,16980582646),(1757,115465033783040500491018265),(1758,188022797295638),(1759,9076653868811560534184),(1760,8782540869556344792471200375939080),(1761,10330320810210863775751),(1762,1261043631469543441),(1763,15237433991081509568534),(1764,1544791853369966630),(1765,6937396239613532526018642443952136),(1766,12148162693),(1767,14020088513048997437500),(1768,97318054715526),(1769,1855540226450571272),(1770,1139540463198052540),(1771,122113314174702019414401056),(1772,57128128270896396512624776),(1773,4612122917624860639254),(1775,7674732831760427630725),(1776,12617964804669589348377),(1777,1387141674270367764),(1778,37781330218940160975044630),(1779,990910679573217413),(1780,1540282755714834454),(1781,7674768869354546274440),(1782,887312492832915590),(1783,1153060609606721729),(1784,10330613566177009647636),(1785,8194355942810861768637258406330400),(1786,923334691372802184),(1787,188022327025683),(1789,1153060607593291949),(1790,8301967182757513920662),(1791,9187478468785342161058),(1792,9187302804207531401351),(1793,959366238378950809),(1794,1121523864859762841),(1795,3099161102320341688326),(1796,972894630453649558),(1797,9335043388883439091857),(1798,3579060210200840953878),(1799,16711876791),(1800,136903627563161),(1801,3099161103420054618116),(1802,7674566190327542120583),(1803,14942245541958624911366),(1804,1121493075581255844),(1805,1121520016569286852),(1806,972894631594926228),(1807,3394592769463074103316),(1808,19647332235249081641074710),(1809,121510330744965),(1810,11806353092075787198481),(1811,1720443783441031223),(1812,1914087020935282696),(1813,6652887866915944311476880993730564),(1814,136904768757913),(1815,8191075029339883053191),(1816,1540284404713701427),(1817,11437373174605322559513),(1818,8191322758109472415891),(1819,1013428677710028948),(1820,9076811514592278274183),(1821,8191327264457945718919),(1822,999917878962151559),(1823,16711876823),(1824,9335174025162765574357),(1825,1121518367436087431),(1826,1013409432229560456),(1827,1540282755445891091),(1828,9076798001593970188423),(1829,139103792021668),(1831,959370086871089305),(1832,188022327492630),(1833,262470492037476332790977019913),(1835,188022998622275),(1836,14093875475599671697463),(1837,4612122915425703084052),(1838,1441187618577842208),(1839,7121289985950399873177),(1840,1711436585125765173),(1841,1130525566757953671),(1842,1008921229388414992),(1843,71939277585323846295208070),(1844,9445602263833949544608),(1845,120960776315027),(1846,15385147574503101579341),(1847,1153058408100192409),(1849,9076798003793396162695),(1850,8560307183028324827285),(1851,4058720597062372016160),(1852,1121517267924459673),(1853,77380439978843247753199768),(1854,96718677692073663508422681),(1855,1139518470817808548),(1856,732948758678933967724783665156),(1857,9335034403677772824780),(1858,8117490718327079862417),(1859,37782510824074426181894182),(1860,9297807599672186118169),(1861,1008890439305035872),(1862,262470492037476332793527459884),(1863,9445854497302006997205),(1864,4612172460519766794272),(1865,8707908162161353261224),(1866,1153058409375506585),(1867,4612122903329062166566),(1868,8302025743299115630788),(1869,4612181467719021535264),(1871,15385147560759206117436),(1872,981897982155882520),(1873,945856537129287827),(1874,4612122914324849532953),(1875,972861642084778119),(1876,1261089810957910024),(1877,14020088513049064284205),(1878,614085967227608350223638904980),(1879,188022327238678),(1880,1585320401322909713),(1881,56494056017969720086977077815275610133),(1883,1139528367697362984),(1884,1121520012542263444),(1885,4021678473083544305710),(1886,1153045214564819104),(1887,14020088513049064382509),(1888,116010624778388),(1890,999917878961578119),(1891,2535563672762512274618840083185730),(1892,9187523500931043066009),(1893,67073900716079),(1894,1400686561704026167),(1895,16711950551),(1896,136905708208297),(1897,309514329408786528776199782420),(1898,1860047126223667238),(1899,136905708339393),(1900,16712122561),(1901,16711868609),(1902,136905708208321),(1903,1720443784515035223),(1904,6267574085787558647063809985314860),(1906,1153058409375604949),(1907,262472003526792244406432153644),(1908,11363577188362718978073),(1909,307041169708493863709275947074),(1910,1022438075987951764),(1911,1585320401457225760),(1912,1139547610493419735),(1913,58488567378209363114481932416573603872),(1914,136903694672041),(1915,119311306506264),(1916,269902968640626434002379194434),(1917,1121515609998917656),(1918,139104932520105),(1919,136349710721158),(1920,8276094660117651752209828521984032),(1922,262463237744553761983627837444),(1923,1134986279256858705),(1925,8707908152267493474478),(1926,32038895664264827462000656),(1927,16980148387),(1929,10330415394599735599109),(1930,14647097636781151133702),(1931,1008926177124515936),(1932,1585320400987480096),(1933,1139532215585275928),(1934,2150175605558518093897895155974188),(1935,77379554481079565961142425),(1936,1067474069577007252),(1937,67103352950413652806238343),(1938,1531274456545263635),(1939,123709488218265),(1940,8707908162163903733966),(1941,119687567288493311217205314),(1942,554661822141750711731071623304),(1943,123314344747334449559617602),(1944,8117526774614708363397),(1945,11437373172956055117849),(1946,14647106643980540108804),(1947,9076766458802244731033),(1948,99143871166979902219583558),(1949,1396149973036736553),(1950,8707908154466382413956),(1951,1112516665537896612),(1952,15089733919008555704326),(1954,1585320400853245984),(1955,37782068106723005559119920),(1956,116561924366485),(1957,869299194304921745),(1958,15385134050510213890067),(1959,7896021699202881994838),(1960,1711436585126027349),(1961,792374714829100677082189766688),(1962,210014908694575),(1963,968361891083747464),(1964,262472608284849956897687650308),(1965,15089914069593136472110),(1966,2150098845719631791806633023258628),(1967,257520847020840731086673985561),(1969,1153045214564941969),(1970,6003850750531335441474915779387398),(1971,968378385771577497),(1972,1540282755445891079),(1973,10920940892388331913241),(1974,990909030104408212),(1975,1819512527936544812),(1976,8744644003431160627348),(1977,15385147574503235821645),(1978,139104865665236),(1979,16980385985),(1980,972861642084851847),(1981,14942159951025246642182),(1982,819747495520755752),(1983,1612356293946572838),(1984,12102005421854888894481),(1985,15237479030928221593641),(1986,9298167940976408625307),(1987,824242854582845526),(1988,1540278906819895303),(1989,1012738318503120915942388940804),(1990,10330361342607443001351),(1991,16711868569),(1992,115461750888668854173417566),(1994,1720442135247331383),(1995,7895967656007152246870),(1996,1711473419906539573),(1997,3210116307782828728345),(1998,139104932790487),(1999,139100503318681),(2000,124826092322162294569361431),(2001,1711436585125814331),(2002,8117549295912521187534),(2003,9076667379610442629270),(2004,70427898945374173921714324),(2005,3122248623636678218382860445890884645110882322),(2006,11363487112520941248532),(2007,89464532510089730620424200),(2008,119860794851527),(2009,972895727750684808),(2010,13023815693936053395461),(2011,119688268305299409180672066),(2012,1992356458997481521156),(2013,1216014784571498502),(2014,8117414164280642846865),(2015,11806208975238309740589),(2016,972894631259168916),(2017,1010196854899879905402200621122),(2018,12101532534548031938567),(2019,13208364209914352427049),(2020,8818336396435833102476),(2021,200118431744061),(2023,1139528367697477686),(2024,104465886945415),(2025,136903425753172),(2026,981897982156128310),(2027,981897982156111924),(2028,824257149777813666),(2029,6715398562085380235401),(2030,13154754729),(2031,616568496471978498618503372948),(2032,136354543149262),(2033,981897982156013608),(2034,1121531561642598565),(2035,31435650401707508222795784),(2036,75263749811297729989877908),(2037,7231862348606625349765),(2038,9113741029887247163540),(2039,14905446628856040955950),(2040,8264952076524132671509),(2041,139103791775908),(2042,11843278096073809494041),(2043,103366375415977),(2044,1585335794821341216),(2045,6494042131851214160008),(2046,1008890439170834528),(2047,102266461036706),(2048,66498041382293656504058001),(2049,105015642783906),(2050,436896997912608790),(2051,869299742785708194),(2052,136349710737540),(2053,1121514519011033236),(2054,16711950552),(2055,815235105438089240),(2056,3136189716049103593478),(2057,869299743725289634),(2058,1062184593820167800035664404501),(2059,869294794445946934),(2060,9187491980684071469263),(2061,8302030245798761267240),(2062,986407079945846932),(2064,1153027620230996128),(2065,9187437903399185727636),(2066,1008906931979452512),(2067,15089819494548301324294),(2069,860288146155643045),(2070,100617059377302),(2071,7969952822022145548340),(2072,11363685274753373192237),(2073,9335065933273747808416),(2074,8191327264458080379030),(2075,16711950489),(2076,14094753691269427855407),(2077,17181450402),(2079,923334141616988300),(2081,869299194305052825),(2082,479138343962291101425352928635105040498720),(2083,1315084628981489668),(2084,114859759342613973703311405),(2085,77378373754336014845100192),(2086,210015110283311),(2087,1121502422705127584),(2089,100616253898804),(2090,136351724003460),(2091,136904768757943),(2092,136904298651817),(2093,100067437764742),(2094,197368176328726),(2108,815247201072857241),(2111,123709890871443),(2113,1153058408033067177),(2116,4612077878329515450423),(2117,1261021641035644935),(2119,4612122915425703395350),(2121,74356280534697629862477956),(2122,8560108998253152895110),(2125,274849892356498122701516783669),(2127,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3af47eb83071695 0x7bc44c83c70736 0x354c32788328187 0x1b944d185af0136) (w 0x1bc42f81ef014a 0xcf446385e511c2 0x2cf42fa422194b6 0x377c18f80cf0ca2)) (q (w 0x200c05880931a3e 0x10c40a8814b1fae 0x88403380c31d7a 0x1bc42f81ef078e) (w 0x238474788e7014a 0x231c52d86e50bca 0x2314309868d067a 0xcf44638a5b10f6))) (q (q (w 0x19c76788e880cf 0x1be70b877280cf 0x201c3b489af0945 0xe72052c8131012) (w 0x30603388eb0182 0x13642a8817d13b5 0xe247b78c070e92 0x2b1474d88090702)) (q (w 0x30e35085c515e6 0x33e42a87b11c49 0x5f622c84630b25 0x238447481d516fd) (w 0x19c4758e3f0bca 0x3a42ce88648443 0x23a411084d50a0e 0x238403088e703aa)))) (q (q (q (w 0x23ac1ce8e3f0bca 0x23a4204842100ce 0x1e845c642219c7e 0x754471863f02ca) (w 0x1794470806711d6 0x16e46e542a580ea 0xe7403088e7089a 0x1f1439b89810aba)) (q (w 0x23a403a81650e7a 0x19c47581d51c7e 0x108430785e511c2 0x8842ae850b01d2) (w 0xe7403088e70812 0x19c4758e3f11d2 0x46447b85e511c2 0x8842ae85030a16))) (q (q (w 0x18447382590812 0xe7471f85e511c2 0x237a030c06711d6 0x1794470839d11e6) (w 0x38fc474806711d6 0x18446382219dea 0xc7e2b4877080c3 0xcf616f8a49058d)) (q (w 0x2d8c10cc2190f49 0x184454a84bb1426 0x13742ce8f6903aa 0x238c4768357955a) (w 0xee44c081d5067a 0x16746a6895912da 0x231c4d786a111d2 0x38fc2f288e10442))))) (q (q (q (q (w 0x108403388eb073a 0x2cca1b3ce3f11d2 0x231c03083670f7e 0x1d471f88e90442) (w 0x3232030c221118e 0x2074337867120ba 0x33e0678e588443 0x17944708adb0739)) (q (w 0xd9e210806711d6 0x5d2218ce3f11d2 0x2b1420b81cf04d6 0x16741de902f0a0e) (w 0x1a6c46f86790d42 0x239c51886131822 0xe7403388eb0862 0x38fc47485e511c2))) (q (q (w 0x239a030c06110f6 0x14d4474853b06ce 0x3afc7b7426b80c2 0x1a844268cdd131e) (w 0x2eb442f4367904a 0x3dbc14d83890cae 0x226469783670da2 0x239c06088e311da)) (q (w 0xe7435080610a5a 0x231c03388eb0b2a 0x3eaa218c5e511c2 0x1d044078c831e8a) (w 0x3e5442a88530ed2 0x238c47688df077a 0x1a842f288e103aa 0x19c4758599073a)))) (q (q (q (w 0x12d420e8a948947 0x165c26e89e2883b 0x5940128b328a0f 0x75439b87bf054a) (w 0x1794470806711d6 0xee41ab42a580ea 0x12d4152898112ea 0x184419e8a9508be)) (q (w 0x238c47688c700ea 0x238443d81d5073a 0x19c475859d0bca 0x93c5618802854b) (w 0x3f647ee8361082e 0xcf644c902d1612 0x8b442f830d1565 0x52c5cc88030982))) (q (q (w 0x167419e812102a2 0xa94309806711d6 0x13b4350829111be 0xe7428684210a82) (w 0x9ac43d81d500c2 0x1794470806711d6 0x36443988280854b 0x2c241138fdd0602)) (q (w 0xcf630b8155205a 0x259c0528f45180d 0x1f82052c3bd1652 0x30ec25d840b1c2e) (w 0x301c3b78773024e 0x192405281230702 0x2ca456283890946 0xcf446f83bd15de)))))) (q (q (q (q (q (w 0x238c47688990d42 0x23ac135887b03aa 0x3042f288e100ce 0xa94474852d11ce) (w 0x128a052c39d00c2 0x14b4473887b0862 0xe24603433d80c2 0xcf43668a7f0702)) (q (w 0x2a4c25d80c30b32 0x29446380750c22 0x21ec0ea88e311da 0x238403388eb04d6) (w 0x14b447380c10bca 0xe7403082a511d2 0x1ad475f8b1c814b 0x1cac2cc8a4d108a))) (q (q (w 0x75425d84330186 0xcf6350841f084a 0x385c7b78f550ee5 0xe244ec89af0872) (w 0x2a9440488070702 0xd5e35081d5113e 0xcf620f8425067a 0x209c22b86311ea1)) (q (w 0x14b419e88e68863 0x19c47580610182 0x238c1ce85e511c2 0xa9447480a511da) (w 0x21ea030c26b10f6 0x23a4350826b0522 0x184346868b11be 0x23ac2f288e1073a)))) (q (q (q (w 0x2645ce406180ce 0x29624282bc80cf 0x313a060c10b16b5 0x1a844b690490b42) (w 0xb14305426b8c8e 0x147427542918582 0x11cc35a42a58a32 0x30221cec5690b82)) (q (w 0xea44df44a38816 0x128e25d84a28a37 0x112228ec5690ed5 0x13c12b4551881e) (w 0x1946035844e8bcb 0x23c2395c1272115 0x27441c406180c2 0x1d6623a8b188e93))) (q (q (w 0x1c8a3f0c10919c1 0x200e354831b0782 0x20ce61f8e75068d 0x3fea41cc6791819) (w 0x2eda42fcc0105ee 0x4ac532487b8af6 0x6546c48c009133 0x126458e48c583c2)) (q (w 0x211c4b686d11ace 0x231e3c1870d135e 0x122246fc3cf1801 0x104a31cc4cf0c72) (w 0x5a404e48e18afe 0x12c49f409d82d6 0x180c48141699292 0x239e2b384f491c7))))) (q (q (q (q (w 0x1b9c1f988df07e9 0x81607a820491d3 0x23a63738c4d11d1 0x3d42b3812b15ed) (w 0x23b64908d3091d7 0x23c656989d31d55 0x3b4c39c867113d9 0x2c1247bc0f5157e)) (q (w 0x16a42ad49678b3a 0x267e6f68bdc8ab7 0x268e12a8dd11ff5 0x26fe0e384ad0385) (w 0x13d24f6c3191e99 0x1341ad4a07a13e 0x32b4030404d809e 0x94405682da9443))) (q (q (w 0x28fe16c8890815b 0xaea14ac5690529 0xae64b885ef0572 0x21f215dc0590395) (w 0x3c44a249719d4a 0x2a347188332928b 0x3b7c42a884f0e1a 0x297e55784f894b7)) (q (w 0x375a530c37f1dd1 0x2212533c2df1fde 0x10540054a6d86b2 0x2ace3358d66955f) (w 0x250255fc44312a1 0x274c6b34adf8056 0x2bd657a851893a7 0x75c3cf8dc10f91)))) (q (q (q (w 0x20ec0bd4b0580e6 0xe243ba483ba046 0x2ace55983349613 0x57461d90050f9d) (w 0x229c5cd4b1981d6 0x1d463a81211a76 0x2d2e0388d3c914f 0x243c51688491dbd)) (q (w 0x34ba424cea501ea 0x3032564cef31592 0x29244b64b4f8236 0x2d6e2ce8a499cfa) (w 0x2d9601588eb0095 0x85c2b585630929 0x2c445c186dd0e6e 0x12c26b83490002))) (q (q (w 0x125607a812b0056 0x1b760158a2d0095 0xd125b8cf850349 0x10125bfc3250212) (w 0x2e0e0b980c100ee 0x2e2e5d880b11bb1 0x2e3e29d8ec10a09 0x140a2cbc5971bd1)) (q (w 0x35025cec4e10a5a 0x104a5dac0610236 0x378a209c00b1c46 0x1ebc65a4bb7870e) (w 0xe2439c873f131e 0x2bc40118f349787 0xd2400089e91c42 0x125e3c387062a))))))) (q (q (q (q (q (q (w 0x2b7419b8005808a 0xef43b4870d1ab6 0x3acc5164045862a 0x21341c389d91c1a) (w 0xd240008e591362 0x356a516c56709ae 0x2b844238769000a 0x303e1c383bd1d2e)) (q (w 0xc541a88005069d 0x2b7e56f8936800b 0x18212dc31504b5 0x138c80e499f933e) (w 0x155e0f385569827 0x11aa1a0c34100c1 0x13f47b8446b8016 0x1c5c05444fd8d0e))) (q (q (w 0x2434015890e989b 0x2dd465d8f04989f 0x1d0466982df1906 0xd2400087b10ed2) (w 0x30bc0304c6b877a 0x11ae008846a985f 0x10e2616c7b11859 0x1cfc0b04c7593b2)) (q (w 0xdfc5784c7d8f2e 0x32d67528934995b 0x32ee3508ecd1ab5 0x59427c84410b95) (w 0x23a60f188e899ab 0x2dba64dcce31935 0x211c8244b6f86fa 0x28dc38688c70f52)))) (q (q (q (w 0x44bf856b0ac6 0xef435083870692 0x271453989e8918f 0x30ec0b149e9870e) (w 0xe2c81886b694e7 0x2be63508af899bb 0x3792670c5831cd5 0xef45784ce3877a)) (q (w 0x54c3e94ced862a 0x1a2c5fe4d0f829a 0x24c4d1835c97fb 0x5446d79003167a) (w 0x22545558c0d167e 0x9524d1c3210d1a 0xca41af836107a6 0x36aa59ecdaf0f9a))) (q (q (w 0x268a6a0c1e10282 0xe8403049a383c2 0x16546ff8ba28743 0x22541028af311a2) (w 0x8242f74d498d42 0x319c30986771d26 0x35fe1ba86b09af3 0x23a26c4c5372019)) (q (w 0x406c7d24dcb912a 0x375e2c68b9c9ba3 0x1826ecc7691579 0x30f40304ad795ae) (w 0x37760a18e08987b 0x37fa6f2c46911a5 0x105c5ee4de9988e 0x7e41878dea97bb))))) (q (q (q (q (w 0x37b608c87989bd7 0x284a673cce700c1 0x43c43c4df999ba 0x229645280609c1b) (w 0x582718cdcb11b5 0x1ba726c06b01e2 0x28a037c245048e 0x78c43d8ab5074a)) (q (w 0x347c04440a388ba 0x1444564e5581aa 0x1ba404c8b97019a 0x1ba44568e549ce3) (w 0x34845ca87cc9ceb 0x35444d81ca9d27 0x226e055805100b2 0x1aea711ce230f31))) (q (q (w 0xe041f3454b8a96 0x39d235dcef305da 0xed416e81e11136 0x1aec6b483e107ce) (w 0x372c46581d502b2 0x1df4260885d0ace 0x15a446684b50ee2 0x1f3235dc56111ae)) (q (w 0x3564030477d882e 0x46e08d80609137 0x40626acc8cb070e 0x33d47f14d698b56) (w 0x15742088b9c9ceb 0x232c1c3884715c2 0x9bc6554e9b9b96 0x3a6c38683350626)))) (q (q (q (w 0x22bc2ca83d9076a 0x33b446481551b66 0x23741c3868b08b2 0x38740748dcb1196) (w 0x383274dc52d09c2 0x138470e8e9b03aa 0x38366e588cb0a5a 0x26c2ab89fb0f99)) (q (w 0x75c42e80c1099e 0x14d46e588cb039e 0x9bc2924e9b8286 0x3df45ef868706b6) (w 0x50c74d8a7f076a 0x159c75288790a6a 0x232c1c38e0d11a2 0x237434584591b96))) (q (q (w 0x301c1b386d084df 0x1a8453f83890702 0x3df21b3c56703aa 0x34bc1b383b51216) (w 0x23442b380c30b32 0x21e40ea8e3f0a5a 0x233413780611f1e 0x372c46588dd11ae)) (q (w 0x3872137c68b08da 0x360c465490b821e 0x268c4644e0d9b96 0x1846b6885d1c1a) (w 0x383646981590236 0x4ac464868d1819 0x391c1524e9b8242 0x204c40387411302)))))) (q (q (q (q (q (w 0x3a6c6ed88d71c1a 0x754030846d0236 0x2e8c4698dcb1196 0x142a152c26f11ba) (w 0x19e434d85e90b1a 0x14ec7e08e1d1c06 0x46c03082a510f2 0x17a66fb8e52854b)) (q (w 0x3944701c4d51ed9 0x183c2088d089c1b 0x9c51b87c50896 0x2e443ae87390e7a) (w 0x1f3c6a38c3b01e2 0x11b446b88cd08ae 0x380c4af4d09870e 0x232c0ea8e0d1a12))) (q (q (w 0x37dc210858d1b96 0x141e2b085069c07 0x1f3c6a38c3b1721 0x3c643e78a7308ae) (w 0x211c4228741101e 0x235c4668df71c06 0x754210850708da 0x58a539cdcb1196)) (q (w 0x3422701c15f1632 0x201c78c8e03024a 0x1fac4c08741131e 0x10842838a730fe6) (w 0x75423688d7119a 0x30ea539cdcb1196 0x78470a4d09919a 0x12cc05e885d0136)))) (q (q (q (w 0x23346848f2b0b92 0x17c092846d11ae 0x744af8288817b 0xcd419d85610ce2) (w 0x260451b898f0e06 0xa261c387a70f52 0xcd414f83170edd 0x2f468488130e1a)) (q (w 0xa2473e83e70586 0x372c465838703aa 0x49446688d708da 0xc5c1618652817b) (w 0x158473e83e70ce2 0x26043d783351ade 0x1cdc39f8a370e06 0xa7e0ea83870e72))) (q (q (w 0xa7c0af80bd02c9 0x3a408c81070f9a 0x235c46681d514e6 0x2f66e588cb08da) (w 0x194e2c684110a15 0x2f443c853b021e 0x9bc46e82a511a6 0x9bc6d488d2817b)) (q (w 0x232c46e80bd11a2 0x36a446540bd9b96 0x203c758426f9b96 0x7545d18bea854b) (w 0x232c36e89d91012 0x18236ec8d31b96 0xe1c3c3495f821a 0x159c086806114e7))))) (q (q (q (q (w 0x3a46e588cb11ba 0x43408788d0821b 0x12942d88fe2821b 0x36a60a98db49a13) (w 0x16cc290842b1b69 0x1846d486f11fc6 0x21e405e88dd1d4a 0x1a2c6e588cb021a)) (q (w 0x1a2c68488ae8857 0x338c0304d0989c2 0x54c0aa8db71192 0x232c0ea8d090242) (w 0x46407241539b96 0x2f40a9887881cb 0x2374086842b11a2 0x10ae63f806082a7))) (q (q (w 0x6360e6818d0395 0x1ce414f85690e05 0x235c466811b1a13 0x23446ac88d31196) (w 0x36a66e580e90dba 0x274e15089d31add 0x1bec213801d14b5 0x274c7b78a13052a)) (q (w 0x15842b4828907ce 0x2d6c69583b9077e 0x4a409286a10236 0x35646d4815f02ca) (w 0x233446986dd11a2 0x232c0ea80e911ae 0x3ed413944279b96 0x159c0ea8beb13b6)))) (q (q (q (w 0x1ec458d819a84e7 0x239c7f187e70992 0x165429484d509ce 0x300c027805304e6) (w 0x10fc6288255007e 0xd2463f8321076a 0x232c0ea80e9119a 0x2cac213868b0a1a)) (q (w 0x21e46e588d10ace 0x64473a419b8242 0x78405581c5030e 0x2ac1bb42739b6a) (w 0x2cac6da81e104e6 0x2d5442e819b0242 0x372c46588d10ace 0x109c0a9852d01d2))) (q (q (w 0x237405e810d10f2 0x66c2ca80c28337 0x159c0ea88d7119a 0x14b46e588cb11a2) (w 0x43443c842702a6 0x2f0c17c419b91ba 0x19a426c84b50e72 0x66c7698c9b02be)) (q (w 0x75407488d7119a 0x23442b38dcb1196 0x21e421381530a5a 0x290a0cdc8dd021a) (w 0x159c0cd840b0976 0x109c0a9852d11a2 0x3a4086887903aa 0x4366e588cb11ba)))))))) (q (q (q (q (q (q (q (w 0x235c466806306ad 0x54e6e585671196 0x1f0c0a9833d0891 0x102c7a284bb1016) (w 0x235c466853510f2 0x11442b38dcb1196 0x54e46e868b1b1a 0x14d44fd8b831af5)) (q (w 0x75442e88790286 0x232c44a81cf03ae 0x2ee20cdc68b1b96 0x14d408682738286) (w 0x1a2c0aa8c0c85f3 0x30c6978366867b 0x159c4668f7d1652 0xcf46e588cb11ae))) (q (q (w 0x372c17c88791656 0x66c0a988dd0ace 0x3f8a0a9c8d1021a 0x1df20cdc5530b66) (w 0x66c4578e43029a 0x54c699900b017a 0x189c4644153821a 0x35c46d788790337)) (q (w 0x18217cc59511a6 0x36144f14325864a 0x2b0c4d888c8867b 0x280c7ef4357870e) (w 0xcf443c837d0a76 0x278c57a84d51d36 0x21e21b3c0610842 0x75c0ea885d0846)))) (q (q (q (w 0xdde6e588cb06ce 0x217443c853b1ef1 0xe1c19e81d703aa 0x10846e588cb06ee) (w 0x21744e3887886ef 0xcf43e681d703aa 0x12b42ca838706ae 0xbe40ba4357893e)) (q (w 0x217443c853b138e 0xd9c0e781d703aa 0x127c210837706ae 0x15742a98fe3095a) (w 0x2f46e588cb11ba 0x16540a988d3021a 0x366c3a4817a86af 0x73c0ea88790a76))) (q (q (w 0x1846e588cb112a 0x2e3c7f489bc86ef 0x3b02213c0610a76 0x141433c850b1fca) (w 0x6ec02e443f80c2 0x6a474986bb036e 0x23241298b371abe 0x22540f089a30172)) (q (w 0x21e42ca8dcb1196 0x1ec43b488070966 0x2d4c3f9898101ba 0x25dc3e7805f1876) (w 0x15a45cc89790a32 0x376c1b38421200a 0xddc21388791d36 0x165446b88cd00c2))))) (q (q (q (q (w 0x269458c8978836f 0x75414f816484a7 0x11463e18550853f 0x115c25a8f191016) (w 0x3c437786ff0f6a 0x94c0928da3053e 0x754283833d0ad2 0x2d8a35dc3870842)) (q (w 0x201c406849b1302 0xb0c25a8f19014e 0x39f41f387190f9e 0x57414480711876) (w 0x94c09286bb00d6 0x141c19e8da30ad2 0x14ec43c842103aa 0x13b42ca88d7119a))) (q (q (w 0x29e6e588cb070e 0xa7c14489d307cd 0x284c22b8d4701e2 0xee41df85610ad2) (w 0x23346a486a116b6 0x754245838711ae 0x94a144cdcb1196 0x3ac078856909d6)) (q (w 0xa246ed89a51392 0x165446b88cd03aa 0xa266e588cb070e 0xc64199829d043d) (w 0x115c396875b01f6 0x2aa451288c88937 0x126c00c80230f9a 0x232c1c388d7119a)))) (q (q (q (w 0xcd224dc8791b96 0x126c275cd6f1252 0x1c341f083e70586 0x14542b487f30f62) (w 0x235c4668ddb1392 0x126e6e588cb070e 0xf841f382c309d5 0x235c46686cb0587)) (q (w 0x16544698dcb1196 0x1e9a275c50509aa 0x145628284d51b1e 0x1b2e351856115e5) (w 0x1b2c469851509d5 0x16546e588cb070e 0x15a43c28eee89d7 0x232c1c3859509d6))) (q (q (w 0x10844f144eb9b96 0x3df45e345158ad2 0x643e68a251192 0x115c3e7872d01f6) (w 0x1b2c27580d90a2a 0x165446b88cd0936 0x372c465838709da 0x21e424586870cf2)) (q (w 0x141426a84e50512 0xbe45c140d991a6 0x73c0eb885d1bbe 0x127c144887901b2) (w 0x138c2728fe3095a 0x29c285850509aa 0x237444a8357036e 0x43405e8dcb1196)))))) (q (q (q (q (q (w 0x2342053c15311a6 0x234c46e80a704de 0x25d453d40a782a6 0x25743388cdc81b3) (w 0x1ea44c08a37131e 0x347c6d741b78f4e 0x78405884c90736 0xf9c16e82e910ba)) (q (w 0x1dc47b7829b036e 0x225446b88cd0916 0x36435085690ac2 0x2c020dbcdcb1196) (w 0x1aec1298b530242 0x304c0c3853b10f2 0xed47be81b71fc6 0x235c4668ba301b2))) (q (q (w 0x15a42b08dcb1196 0x234c210856711a2 0x23244d18b52836f 0x232c5d1862712f2) (w 0x21e446984211b96 0x18421388791d36 0x29c05e81b704a7 0x1574086815311a6)) (q (w 0x6de46e856711a2 0x232c0db838704a5 0x4340a988d31b96 0x23742b388d10aba) (w 0x2f9c01a8b8a836f 0x304c3e68e931fc6 0x14ec54f8f790a16 0xddc42e8879065a)))) (q (q (q (w 0x6dc0e781d703aa 0x232c2ae856711a2 0x43405380bd1b96 0xe1c4d841b791ba) (w 0x54c46988c9036e 0x43429d883b11ba 0x21740e781d510f2 0x94e6e588cb03ae)) (q (w 0x1840ba8d871ae1 0x73c086853b04a6 0x75443c81d710ba 0x1f32129cdcb1196) (w 0x21740ea88790846 0x9be6e588cb03ae 0x2a7c13784c9138d 0x16dc058825302fa))) (q (q (w 0x75c42e810d014e 0x372c46581d510f2 0x72416880cc82fb 0x298c51688c88393) (w 0x94e6e588cb112a 0x12cc3ef88091bc9 0xab401e80d70812 0x72405782530562)) (q (w 0x1f404981a506fa 0x234c0c3885d112a 0x1f344d580e6807b 0xb5c05580af0aaa) (w 0xf46b88841038a 0x21740e7889511a2 0x61c0ea887903ae 0xf66e588cb1fc6))))) (q (q (q (q (w 0x3f8c01e853b1825 0x23740ea887902fa 0x43405e8dcb1196 0xf60db80a702a6) (w 0x30c2e28f731011 0x235c4668ba30d42 0xf44698dcb1196 0x29e46e8153036e)) (q (w 0xd9c21083870679 0x2e8c4688dcb1196 0x23740db803d11a6 0xf60a980a7021a) (w 0x70a053cb3b00c1 0x238205ec19305a2 0x37ea061c5390226 0x6e4800410d8dc2))) (q (q (w 0x5f64dd8303172e 0x64e3f388471619 0x1820dbc3ab00c1 0xcfc03041b98446) (w 0x88e1a180608393 0x182117c22f00c1 0x454030425392d2 0x9be1a28060822b)) (q (w 0x47a144c34700c1 0x45c030411f865a 0x4160828060822f 0x182080c10100c1) (w 0x44403041098212 0x47608e80608223 0x182156c32100c1 0xe6403042b18646)))) (q (q (q (w 0x8ae115806085af 0x182118c23100c1 0xcb411a42338466 0xbe619683b2846b) (w 0x182181c3af00c1 0xcb459543219642 0xcf660680608647 0x18219fc70100c1)) (q (w 0x2aac0304343966e 0xd1e61a8060868b 0x1821abcc4300c1 0x31440304367967e) (w 0xe665e6806086ef 0x1821d5cc3f00c1 0x321403043af9882 0x109e52e80608767))) (q (q (w 0x18224dcd5500c1 0x36d403044ad98d2 0x145642d806089d7 0x1822aacdcd00c1) (w 0x23403046738ce6 0x1aee6228060811b 0x18236ecec900c1 0x2d6403047019e62)) (q (w 0x1d267cf80608e33 0x1823bec32d1fe1 0x286c0304785a01e 0x1f7e7fb80608f9b) (w 0x18241dd07900c1 0x307c030485b9e7e 0x239e841806091c3 0x1752494cc2900c1))))))) (q (q (q (q (q (q (w 0x393c03045d5865a 0x268e5f9806092d3 0x1824d5cb8900c1 0x391403049b199d2) (w 0x27261968bb0937b 0x1824e9cfa900c1 0xf2c03046bd8d7a 0x276e1968c9c8797)) (q (w 0x1824f1cda100c1 0x36c403043ad875a 0xeee1dd80609407 0x182241c32d0905) (w 0x8a403042d985b2 0x286e51f80608453 0x18251fcf4f00c1 0x20e40304a5d969e))) (q (q (w 0x20ce41980609073 0x18253dcb7f00c1 0x1f84030409d813a 0x13f627e80608fc3) (w 0x35e2555cc8f00c1 0xe7c030432d865a 0x18674d8060873f 0x7427b86711681)) (q (w 0x3e1c0b8401f803e 0x2c360938f8c9603 0x1b444b684990ffd 0x42c7f547ff8d42) (w 0x2c6e10b833a9633 0x2c860a8814b0fad 0xc541a9823911dd 0x13d4336860691df)))) (q (q (q (w 0x2cae63e83528c0f 0x23ba523c0f1148d 0x86c10b8abd0782 0x2cde45888e891df) (w 0x346259dc6751bdd 0x1e244c3876511de 0xb5c1374b3f8f06 0x13847d24b4f8562)) (q (w 0xebc2f84b558a56 0x20de29c883696b3 0x20a2584c3811611 0x2aca23ec55308fa) (w 0x18aa559ca37131e 0x79475e4b5b85d6 0x2dfe81b893c96c7 0x295c1a7866f1919))) (q (q (w 0x15a42b08b1c9713 0x1a8435c86b712b2 0x2e3e3198dd49717 0x56c37a8eef0f9d) (w 0xac0254ba381e2 0x2ec63728d6a8097 0x32625dcc67b0445 0xa3e1478871156e)) (q (w 0x2a2255bc4d11ca9 0x3eba544ca3713b2 0x3f6c13c4bc7842e 0x3fc22d4bcd8502) (w 0x19d44cd4be78216 0x347457f8d4e97d7 0x18443db86fb084a 0x37cc7fa47b780ea))))) (q (q (q (q (w 0x3c407587b714ce 0x1ede03a86110eba 0x1ea44d7898f1715 0x11e43184aff8f4e) (w 0x2e2e1c386b91ace 0x2b225f9cd2f1de5 0x210c42287c3101e 0x334c3ba88271716)) (q (w 0x85c57f82df14ce 0x1a840ea80750f6e 0x3a5a3dbc611070e 0x3a943db4ac9847e) (w 0x77c241886a95ff 0x3bdc0a08567175a 0x1a6c57f88871df6 0xe1c48f88b11286))) (q (q (w 0x2b2447e868d0b6e 0x120e4a3861311a6 0x146a601ccd11425 0x2ee434c451b8dc2) (w 0x303681b89468d33 0x1dec60fc81b1efd 0xef43bd4c298f2a 0x3e5c19f4c35847e)) (q (w 0xdc4435433f811a 0x3a5c4f4823703ae 0xef46068941062a 0xcfc4a386190d42) (w 0x14c1b9433f928e 0xb447ff816d02ce 0x88c0e4909504fa 0x2341158f970502)))) (q (q (q (w 0x303c539408d9162 0x3bec2b3808d02cf 0xcfc33b86850d36 0x30344a0834902b2) (w 0x59a046c9470c32 0x23448741678ace 0x24d430c8e94811b 0x25044a3815902ce)) (q (w 0x3fb434c416d981a 0xcfe08a89c11d2a 0x5b447381591dee 0x2364878947011a) (w 0x25242768c21128d 0x186c4a4416d811a 0x2340b68935128e 0x23f477a8946811b))) (q (q (w 0x32fc13b416d811a 0x3fc3eb824f06c2 0x20c4588f871602 0x38021b8cd4103e6) (w 0x93c1b0832705e6 0x3e1c58080ff0fae 0x7cc4588371045a 0x23447e868d0106)) (q (w 0x3bf44a44371928e 0x25040ac8efb0ace 0x23447e816d181a 0x3bf44a3416d928e) (w 0x2a921b9c08d11fa 0xdcc4a483870d42 0x130448781d702da 0x30344a0837110d6)))))) (q (q (q (q (q (w 0x28fc7c38a1682db 0xcf21b8c2ad0222 0x5b41b882291f0e 0x251c04688fd0d1a) (w 0x23476c8946811b 0x401c51d8bcc82db 0xc2c37386192042 0x5b4346808d1162)) (q (w 0x23604681e9128e 0x184c6108ef70d39 0x1e044a3416d8db2 0xb7467a8cfa86e3) (w 0xf7c250857d0346 0x2f3c449837d0d7e 0x21ac30988c30baa 0x261c3d386d91c4a))) (q (q (w 0x23f411f83bd15ba 0x30344a0894706e2 0xdc604681df11a6 0x25041b884831291) (w 0x25221b8c08d181a 0x5b64a3815902da 0x28c449a8efb087d 0x25040ac855d0ace)) (q (w 0x33d21b9c947181a 0x2740438cfb069a 0x366c16b858d0346 0x304c21f817502f6) (w 0x22c449a8efb187a 0x251c0ef808d02b2 0x134c509409d92be 0x98c338831b05ca)))) (q (q (q (w 0xef4743892b12b2 0x1d8c4d789ef047e 0x211c41e884311fa 0xd0c57082bf1b4e) (w 0x88c1a0821506fa 0x184448f88b11286 0x1a844af808d11a6 0x25044a3837106e6)) (q (w 0xf7413141a3981a 0x1d9440782151e8a 0x1e543cb8289180e 0xdf41c483810b32) (w 0x3a1c54c877b14f2 0xab447e823f077a 0x27435081a30626 0x5b41b8891f12be))) (q (q (w 0x234c3088c0d1282 0x257c1a0408d811a 0x307c3ca409d8606 0x8fc6148f3a82db) (w 0xdc659b890e8347 0x1c02046c947011a 0xc945224373882e 0x120e801835a887f)) (q (w 0xfca099c31d0265 0x3a2444844a183f2 0x1394271846a89a7 0x16602c805a88d7) (w 0x16e31b82310be9 0x3d022eaca21122d 0x27c2130c2610c7e 0x18664d789810b3a))))) (q (q (q (q (w 0x325a30dc0430dfd 0x26c6a946998982 0x1afe49289a88d37 0x1e06347814914b9) (w 0x3e92458c58d1aa1 0x13842d885b31986 0x37fa473c8db0a5a 0x236c44a88e70b1e)) (q (w 0x235444a89b691cf 0x249647388db02a6 0x24942d585a71ba1 0x54c46a852d09c2) (w 0x31ca473c8db11ce 0x10240748449168a 0x11ac21085030a0a 0x132c43c885d16a6))) (q (q (w 0x175c0f581ef0966 0x372c46590190bb6 0x1b9429b88e711a6 0x230a281c58311b6) (w 0x140c46a803d0b1e 0x12ac32d450391b6 0x18cc4618cc3093e 0x236c36c85030c26)) (q (w 0x1a54346819a8baf 0x234c6e588cb0c26 0x2374281859511ce 0x175c01e88d50a6e) (w 0x30c42e9419b91b6 0x2a6442a82470ed2 0x3df41c383151c4e 0x21e47378ad71192)))) (q (q (q (w 0x232c46686a10336 0x239c46988db1b96 0x175c46e85030b2a 0x175c01e88d50dca) (w 0x54c46a419b91b6 0x277446941539d9e 0x2a3446d88c302a6 0x2352281c19b11a2)) (q (w 0x3df4309803d20ae 0x3adc025896d11b6 0x174e0cd88d111a6 0x213c2e9815311b5) (w 0x25f418145038a06 0x1b3c7c8866b06fa 0x140c46188da8ba7 0x175e71888ca8a07))) (q (q (w 0x3d463945038a06 0x217681b88da8cd7 0x239e04981170359 0x249603b814702e1) (w 0x10ba002c0f50009 0x1a2c2988bfd1c72 0x54e461815292fb 0x2c7454284991751)) (q (w 0x54e0a988da8933 0x26de65182c11efd 0x236a4e0c31304dd 0x214c13549dd807a) (w 0x2b443d3883d1cda 0x143c72889970fd6 0x27841de84d70842 0x2334095804b0d42))))))))) (q (q (q (q (q (q (q (q (w 0x372c465819b11a2 0x143c81b88788a1f 0x3adc46d803d11aa 0x140c0a988d30336) (w 0x143e30990568a07 0xf446a85031192 0x54c0cd8eb711b6 0x54e231897c807b)) (q (w 0x14a2231c03f0871 0x140e34784e9029e 0x232e2d585311c79 0x1a8c7a88ebf0c61) (w 0x263c279840b17ca 0x385c3f5882513b2 0x135c70f8de101da 0x1454801497d8842))) (q (q (w 0x25f446484ad13c3 0x235c01f88cb11a6 0x3f8c24588cd112a 0x237419185870aee) (w 0x21e401e855d0b12 0x12b60cd88d107ae 0x1a3415685551679 0x15742c488dd0646)) (q (w 0x12b41eb8879007a 0xd5244ac19b11a2 0x23244be82471efa 0x39443f98769112a) (w 0x235c46984d700c2 0x15dc7f1848b119a 0x236c25684eb0b0e 0x15742c488dd0646)))) (q (q (q (w 0xf5c42e8879007a 0x236c767819b11a2 0xf0c1218abc807b 0xf601e85d680c3) (w 0xc8e242848116e1 0xac41188c231cbd 0x235435989dc8903 0x3c5421c403d807a)) (q (w 0x66c61088da895b 0x224a01ec03d11ba 0x28b4025419b8606 0x123c1c3854a89d7) (w 0x152e58f826e891f 0x131a2bbc5851471 0x36f44a344c78b5e 0x175e4778a0a8b0b))) (q (q (w 0x25da3bfc77f1ee9 0x16547b1485d8256 0x22562108fc690f3 0x16d4497849f138d) (w 0x70c0e581870306 0x26bc1648abc9193 0x12a164c3c3130e 0x1bec53348cb81b6)) (q (w 0x229449748cd9e26 0x230481683430f9a 0x8a2452cfd1055a 0x8a64529055022e) (w 0xf403f8079125d 0x234608c8e22914b 0x234e04d8c370469 0x55c12883d31955))))) (q (q (q (q (w 0x235e5c386b891ab 0x373a3efc7df0079 0x6c30d46a38d46 0x3e230dc44f088e) (w 0x113c223801b0086 0x48c09386ee8087 0x236e69f88fa8ddf 0x2b1a0d6c3230359)) (q (w 0xe1c4c78ae1072e 0x3bc07b831509ae 0x12f405d84488647 0x1d3c3e78be503b6) (w 0x27dc79a85a10a22 0xf841ef8d5b1f12 0x1e443e087eb109a 0x3dc07783230f52))) (q (q (w 0x36c35084d7070e 0x412423b40bba112 0x211c41084f71ace 0x1c343928a4d0f52) (w 0x158c2b5878b146e 0x422405d8a731bc6 0x2ee26b83870d42 0x77c4df8bc51401)) (q (w 0xc8e801835e81b7 0x1b642f7867d0d85 0x2c9a25ec6330c26 0x1a43ae4511808e) (w 0x2f8468c406981e2 0x163c61048dd80ea 0x8ac01e48c39186 0x25f646189468457)))) (q (q (q (w 0x271e29781471c11 0xa22140c2810079 0x88a4eec1110466 0x40608089e9864a) (w 0x267a4f8c1e91ead 0x267e08a852f138e 0x271e1d58b350579 0x271a4fbcd2d1919)) (q (w 0xfa44dd82310c6e 0xe3e4cf88c1071e 0xd041588c232085 0x2304046838f12be) (w 0x5241bb438f8742 0x4f40a3892e87d3 0x234101838e933f 0x230424089688407))) (q (q (w 0x7a48048ead0512 0x80e4ee82030a1a 0x80a1c7ced10079 0x7a4144820d209e) (w 0x39a415883408407 0xa2410181ff0dd6 0x29b449e42038742 0x1ee03d803c8903)) (q (w 0x23a2101c95f0405 0x3c7a4b4c1590dae 0x27ea4e3c5870996 0x1ad24eec535027a) (w 0x18b41e08cdd052a 0x117c54c883d0f06 0x184411f8f83065a 0x1674350831504b2)))))) (q (q (q (q (q (w 0x263c46b8de2865b 0x43c41b48d7946e 0x185e30b803c906f 0x3c5a13ec27d0079) (w 0x1dd24fdc5b30b62 0xf841f383b905ca 0xaf250bc2df1eb6 0x8c7094305860a)) (q (w 0x26a66be89a88047 0x1fea516c9af0ffd 0x28c60a8814b0aaa 0xab402683672005) (w 0x400c5dc82529473 0x28e4497822f005e 0x3ae44de88391d46 0xf5c0ac84650282))) (q (q (w 0xddc41d49bd92be 0x4440b8802f1772 0xf5c0ac8465039e 0x3a8c40041118282) (w 0x257c0b888391472 0xcf241cc15908ca 0x73c41c4a3b8d1a 0x4440a089bd07ae)) (q (w 0xf4c05788c88223 0x14bc24d88711472 0xf5c0ac8465055a 0x5d40b881d7137a) (w 0x4444af8a3b039e 0x1a3c19e41118282 0x257c0888a3b1d5a 0x4460a089bd039e)))) (q (q (q (w 0x24c1a381b30349 0x215c0ea886c8367 0x7440eb8888868f 0xc8451a8c629073) (w 0x4141a180991002 0xddc80183d1022e 0x1a342158a3b06c2 0x232615688b5129e)) (q (w 0x119444789e10855 0xf5c46481d5137b 0x44441c8347039e 0xbc6d6835c9193) (w 0x88c04990030686 0x1a3451ac3670682 0x119444787850ff6 0x45c51a4465855a))) (q (q (w 0x22d44a790250d1a 0x5440a5846503aa 0xab441c83471192 0x119608881cf07ae) (w 0x54412582cf156d 0x155482a42cf815e 0xf4c167835d0d1a 0x45c0d942cf855a)) (q (w 0x3a0c1bc8dbe8367 0x101c34690590d12 0x119c202845b08c2 0x126c1a181b320aa) (w 0x52c0a88155055a 0x36fc04481ae8367 0x1a3419081a10416 0x230482984d10dca))))) (q (q (q (q (w 0xb3c0d98009041a 0x4440e782ad02a2 0xab451841af88ca 0x155400b41b38222) (w 0x6cc0e881510296 0x27820d7c2ad035e 0x21c4346842b1a36 0xf5c4de81af03a2)) (q (w 0x1192088c1af0222 0x26c70a41b38a1e 0x400c1cd804d194a 0x134446080ab00ce) (w 0x354c04d8828859f 0x19d433c82550ab6 0x94c1ad8d290452 0x24ba114c2cf09a2))) (q (q (w 0x400c1a1822f0f9a 0x2304167822907a6 0x11940d781110366 0x114c2d24111839e) (w 0x6ce05581c2835f 0x332114c6df0aed 0x28240c88185069a 0x1fd403b80ab124a)) (q (w 0x227454f81f31b56 0x1dc441422f8286 0x6ac0d38ac117ce 0x6ae04d81f3037a) (w 0x2f44698c7b0d8d 0x334003889d12be 0x385423d847f0156 0x249403b809b03e6)))) (q (q (q (w 0x3340e1818505e6 0x50c0f980770156 0x16cc7ea81ab0136 0x36aa05ec89d14b2) (w 0x6ae0a180cd83e6 0x69c0d581830fe9 0x7cc44e80bd17ce 0x29642d98fd50136)) (q (w 0x43c7e780bd845e 0x3f3c29d89048357 0x1dc0d58ea7017a 0x142c20b87f48357) (w 0x43c482853b1cd6 0x2f605e81ab1f9e 0x24ba0d5c7c11665 0x362446041bd8c26))) (q (q (w 0x84c20c422f8802 0x100411788c10c26 0x1a841de89c4845f 0x195470c425383aa) (w 0x94a105c89d0416 0x8bc40085ef0c5a 0x1b5c52988a10422 0x184c72587d50802)) (q (w 0x83c105840719ae 0x101c30985ef0802 0x1edc450420b99ae 0x20041fb87cb1372) (w 0x392c3ea86d7045e 0x13b466b84070c26 0x83e105803d0802 0x1fd45508b930fad))))))) (q (q (q (q (q (q (w 0x184c105803d041e 0x100443b84010dae 0x100430982130832 0x1f54787820b925e) (w 0x846370870a841f 0x83a109cb430079 0x554590420f8026 0x94e24f847c845f)) (q (w 0xd1a179c5ad13f5 0x2b6c02543479072 0x62e14b818a8803 0x3a8a060c1f30181) (w 0x259c02542978296 0x104e08c841288a7 0x2c62232c4cf1bd5 0x7bc263447d80fa))) (q (q (w 0x126e7b9804a88ff 0x33da24fc4e91c69 0x1a3451244c78762 0x156e30e8a848a1f) (w 0x3e0a2bbc20b1361 0x187458e45a58c22 0x10762cd841c8c3b 0x12a2cdc8df1189)) (q (w 0xb144db470ba112 0x1f361c38ab28f0b 0x1c1241cc59d2029 0x1a8481c47058ace) (w 0x217e0f6885e9107 0x32a44ec1f31705 0x3cc00f40cb83da 0x22861758b04803f)))) (q (q (q (w 0xf217fc2ff0079 0x89401e43018602 0x6e60dc803c844b 0xf2178c2f10079) (w 0xc2c01e43098612 0x185630a803c8617 0xf2186c30d0079 0x20c01e42f585ea)) (q (w 0x206040803c8107 0xf203fc07f0079 0x9c401e407980f2 0x92e125803c84e3) (w 0xf2126c24d0079 0x8b401e4227844e 0x9d613a803c845b 0xf2127c24f0079))) (q (q (w 0x9dc01e427984f2 0x9fe13f803c84ef 0x95201ec27b0079 0x96411a425584b2) (w 0x22e12c808a846b 0x222043c259010d 0xe1c684408984b2 0x18cc0de85ec84b3)) (q (w 0x9ee3ea84070416 0xc8a3eac22b0be1 0x2aa418987f5045e 0x1adc423870d0666) (w 0x1b9c3e983870d42 0x14343ea869704f6 0x17b415a862d0d16 0x101c49785f1042a))))) (q (q (q (q (w 0x1fd2191c1bd0416 0x16544238b6118d6 0x100c3e58e910d6a 0x9ec35081d5080a) (w 0x100c5c987d08807 0x1fec3e980750f4a 0x8d45d785771dae 0xad410a83230c22)) (q (w 0x17b42f88f170c5a 0x101c497868b1d9e 0x119c22d827b0416 0x8d20dec1bd08c2) (w 0xad62f685f1056a 0x1f52191c6150be1 0x1fd4400859d15fa 0x1a7434685370842))) (q (q (w 0x8dc203820b0d2e 0x24bc30b8b930fae 0x3a461d829e8807 0x15a432385090f9e) (w 0x12bc6958a5b0aba 0x1084283822b070e 0x20043e9829f83aa 0x1f5c20186e50dce)) (q (w 0x9ec3e583f71726 0x83420282150416 0x1f5a201c92f0c2e 0x2e4c75087d3053e) (w 0xfdc30b84fb0dce 0x85413d820b0f96 0x1184233845b080a 0x1f5214fc801041a)))) (q (q (q (w 0x101c10583f78c2a 0x12be30b8e2c88b7 0x1f442bbc4210801 0x14f429d87d71002) (w 0x24bc4b487d30a6a 0x1fd427587d68f4b 0x13ec3e88c11175e 0x82c34e86e51002)) (q (w 0x1b5c20289690fa6 0x184c3d28159125e 0x184c15a44fb925e 0x101c105892f056b) (w 0x83610685f08daf 0x101c1058615037a 0xe1c57746d78dae 0xfac1258c008f4b))) (q (q (w 0x5541e68a6906b6 0x19e445c47cb8692 0x24bc10586e51c36 0x22e618583f28fab) (w 0x23160e88d6518dd 0x1f563ea8537125d 0x78c3468d1b15c5 0x240c28c87f50242)) (q (w 0x167421084fb0ff6 0xed418784a09193 0x214c6b6896d002e 0x23244c08ad1100e) (w 0x13ec3fd827b0b3a 0x5e36b87d70dce 0x1b9c250c6170d2d 0x1f4c00b892e9193)))))) (q (q (q (q (q (w 0xad200bc7d51002 0xc8a469c4070416 0x1fd43468697053e 0x82c46986171b06) (w 0x5c27d87fb080e 0x1b5c3eb87d51002 0x2dbc50c4017925e 0x10844dc87f516d2)) (q (w 0x1b5c3eb830b0dce 0x1fec00b87d101ea 0x3e6c3eb429f89f6 0x5c3e883870dae) (w 0xc8e13d84fb0ff6 0xc8c34bc78f0fe9 0x1f4c75288010dca 0x5c3e8827b053e))) (q (q (w 0x24bc15a84fb0ff6 0x1a5a00bc4070416 0x1b9427d87fb1542 0x5c203820b07ee) (w 0x304446587f4853f 0x13ec2a088010c2e 0xad614f84ed0a1a 0xad45508e0f0fe9)) (q (w 0x143427d87fb0a82 0x116a14fc29f09da 0x13ec3fd8aa1002e 0xc8412a8402856b) (w 0x1ac46bf835d0526 0x1014233868906f2 0x1fd4156868d10ee 0x101c14f87d1056a)))) (q (q (q (w 0x13ec3fd827b0d66 0x83213dc017125e 0x101c10581bd0c26 0x6f613d87d7125e) (w 0x2eaa105cca30eed 0xd4103420d89ca 0x7ee0fd8c5e840f 0xcda13dc093061a)) (q (w 0x760788161003a 0x9da14fc68f1e6d 0x1fc06b42b5844e 0x6f204ac09505fe) (w 0xd6c5d28323849e 0x1bea1bcc68d0072 0x197a1fbce171e4a 0x167c5b944038c2a))) (q (q (w 0xa62203c5cb0b92 0x284222dc30105ea 0x1ccc0de44679482 0x9c6040807b04e2) (w 0x17d2298c5311ad1 0x3a62344c6350822 0x1bac332469789c2 0x26c43846b18616)) (q (w 0xcec3c5873f18e6 0x3a44478917070e 0x35cc4ad86b10e67 0x8ac794867d1dda) (w 0x1a2431a8489042a 0x116430786110996 0x14e42bf841108ba 0x185433246b18a6e))))) (q (q (q (q (w 0x132c31a830b0dd6 0xbde17b8d5c8f1f 0x1f4601982351441 0x6840c8837b2095) (w 0x1f442f98eed03fa 0x122405086eb2026 0x2a8448288c10996 0x251c29c888f0f1e)) (q (w 0x14dc2bf84110d2e 0x104454e41918c6a 0x38aa0d0c4cd0afe 0x2f8c1348241004e) (w 0x10845468aa31bee 0x9a63e18b3300ea 0x2a20d0c6350341 0x1c6c10681bd007e))) (q (q (w 0xe1c3b9811b013e 0xb2c114895b1aca 0x28a41f2837d06d2 0x124c17581d112a6) (w 0x122404780bf018a 0x1eac38e84cb0c6a 0x21c40e882eb04d2 0x1ac427680750342)) (q (w 0x251c29c888f125a 0x245c2bf84110d2e 0x256a04fc5370322 0x8541158d730e66) (w 0x3ca42fa867d1dda 0x132c31a86150912 0x104429c845d08b2 0x27c0c885370afe)))) (q (q (q (w 0xacc0198234813f 0x132c31a85f30912 0xb601680888067 0x30740a280ff0379) (w 0x5240fa80a99aee 0x93c0ab835a828b 0x3ac18c833682af 0x6260c4832a8323)) (q (w 0x6f20d0c617175d 0x83634384e50a1e 0xa02114c41706ad 0x364c6d94269861a) (w 0x148437481ca8567 0xcae2558d808597 0x1b721b4c9f71e75 0x185c608437b8456))) (q (q (w 0x117611582228823 0x124e84988bf0379 0xde08e80370689 0xaca08eca4b0da1) (w 0x1446d942b389c2 0x12ae34584e11b2a 0x95222ec32508b9 0x53c4fa835f05a6)) (q (w 0x11e430e414f8652 0xdee30b837a899b 0x5d40bc807b1ff9 0x3ff4040817a8a1f) (w 0x77c287813f1d16 0xa0482d827c8a1f 0x4fc745822d0aff 0x143c0b586170282)))))))) (q (q (q (q (q (q (q (w 0xd84815827e827f 0x92c14c416b86b6 0x185c180828084ff 0xa3412b807b0d2f) (w 0x185c180827884af 0x1b7630b827c8d63 0xa5a12bc2570d61 0x5bc31b85ef0d06)) (q (w 0x93c40086170d2e 0x5be28782570d62 0xc9414c824d0379 0x22d44af82230562) (w 0x2ee05d804a84af 0x2ea14bc24b14c5 0x248c12b86b1877a 0x25a448881591296))) (q (q (w 0x23fc287853b126e 0x95e45a816f052e 0x4040de807b0db9 0xb747a346dd84ae) (w 0x2444491861704f2 0x14ec49b804b12d2 0x1b7636e82570a1e 0x95c36e848311fd)) (q (w 0x5be09f88b502de 0x23fc1ad82272005 0xa0c0de4257916a 0x71c0e58183030a) (w 0xa0c1da80ba8507 0x1e0c4c08aed0b2a 0xe1c18a833303be 0x5644a588b51246)))) (q (q (q (w 0x12c21089691222 0x14ec49b82270456 0x5bc10a813f0a1e 0x95c11382968907) (w 0x22d40b7848311fe 0x5be116813f827e 0x185c34b829704f9 0x5bc09f8081116a)) (q (w 0x95c30b857e84af 0x4fc003808102de 0x257c0a0833c800f 0x2f5c66d413f8d1a) (w 0x13dc07c801b8036 0x312c3f8812d17ca 0x2b5435684d70e16 0x184421083bd1962))) (q (q (w 0x2d6c43640f9847e 0x5dc0e781e700be 0x3abc40e416f82ea 0x14ec08a816f0242) (w 0xef465880f9126e 0x252c09f88ff047e 0x18444b4891102b2 0x12f207cc421000e)) (q (w 0xcdc4a8837d042a 0x4fe18a8bb7066a 0x1d9409f8cdb0e4d 0x1e54097812d146e) (w 0x2b7405d881d0f22 0x248c11f83bd062a 0x254205dc6111296 0x184c6dc85ef087a))))) (q (q (q (q (w 0x23fc34685e30cce 0x244400380f90176 0x24da09fc15912d2 0x36e470289511a4e) (w 0x1a344c7813f0c26 0x1c07c80bb11fe 0x4fe0ac89691222 0x112c49b80ef17c9)) (q (w 0x90412e86471c0a 0x252c30486050c26 0x2ec47f84210c22 0x1c0ac89691222) (w 0x11bc3ec416f81f2 0x99c22682eb02ef 0x3ee412080651f8a 0x19b428b895d0b46))) (q (q (w 0x1fac40b8ad502de 0x86c09f87610f82 0x252c4918333042a 0x3e405d84210c22) (w 0x5644b48911000e 0x14145cf820c827f 0x254456f858f0a76 0x5be4b48911070e)) (q (w 0x2ec47f80e9027e 0x3e40ac89691222 0x95209fc50d000e 0x369c0b88361009e) (w 0xc4c34681df0282 0x244405d88ff01d2 0x1c07c815912d2 0x2b7c36c8e6e841b)))) (q (q (q (w 0x2ec47f850d04af 0x25a4488800701f2 0x9047b2425d82b2 0x3b843058be905ca) (w 0x1e243b2878314ae 0x13c47e28056852f 0x115c39287f70ada 0x359c23c82970c8e)) (q (w 0x9744a886a115c2 0x26043e2884715aa 0x4fc3c187890e1a 0x248c074816f041a) (w 0x1084308850d1296 0x1c07c80bb11fe 0x4fe0ac89691222 0x2144368847904d5))) (q (q (w 0x1ec44c787cd0e06 0x207c40b881b076a 0x86c3c6860917be 0xc4c3378319062e) (w 0x248c7d683350676 0x23fc21086111296 0x4fc0ac80070176 0x25a448883870d42)) (q (w 0x1334570413f81f2 0x2b543508d67070e 0xb941f8416f9302 0x5ba106c29b042e) (w 0x5041068ee10c8e 0x1e243868765108e 0x248c1c3813f0f06 0x23fc308894b116a)))))) (q (q (q (q (q (w 0x244400380f90176 0x254209fc15912d2 0x2ec47f813f04ae 0x25a4488800701f2) (w 0xd12003c1590a1a 0x1c4a740bb8456 0x3e60418170800f 0x253209fc3831a71)) (q (w 0x5be1728cf9076e 0x355a106c4790ab5 0xbfc04c825780f2 0x784561839b037a) (w 0xd74168827884bb 0x9a603f826884d7 0xa5e1df864918f1 0x2552173c2e70675))) (q (q (w 0xd16094842916ce 0x129a1aec59d1ed1 0xc2c5354361893a 0x24007820e876f) (w 0xa640dc8280841f 0x332a0dcc24d009e 0x6f21f8cd9f0b1a 0x2e0058011002a)) (q (w 0x17b4725889710e9 0x266c1ba867d08b6 0x18cc359820f1422 0x3ddc48640158c2a) (w 0xdd61238438841f 0x17d221ec03b0469 0x2372241c6150456 0x24fc448890713b6)))) (q (q (q (w 0x12f65508906894f 0x9e20fec1fd1d79 0x38e437c44cd8372 0x15b637481c48a1f) (w 0x2f544d98c170015 0x291c41a457f8a56 0x13764ae867109ba 0x178e4d985af0015)) (q (w 0x305c60c89c70015 0x89c2f741ff83fe 0x20400b46058c82 0x894191460980f6) (w 0x8ac470416b82d6 0x3e607480f88647 0x115a305c0071281 0x13c430d46419eb6))) (q (q (w 0x1d5c411461b81de 0x3a40d646d1843e 0x121474f84f906fa 0x6b62b389d90812) (w 0x133414080810379 0x257c41d8b4f05ea 0x1b7611581010c2a 0x2a368c6d11715)) (q (w 0xc6c39146f98162 0x1d14389817f0d4a 0x6f20bfc2ed0ef2 0x260098009001e) (w 0x95c42f807f0dad 0xfac0658199032a 0x2a0a007c1f90612 0x156c3e6401383ea))))) (q (q (q (q (w 0x1a142a540cb827e 0x152e2fa85ef0812 0x5e2352c60b1111 0x25c447f471b8c12) (w 0x1c8e265800a8e3b 0x5d40bd81390c11 0x5ee15881c88273 0x78404c82ff01ad)) (q (w 0xbfe16a825481af 0x9ba393c1f31aa1 0x33da399c11718c2 0x5a3a2c3030462) (w 0x26c066891d18c6 0x1d5474047d18406 0x57666d86ef02ba 0x2cc2029c05305fd))) (q (q (w 0x2b4c1318313046e 0x80c43e4263842e 0x26418242ff91ea 0x1d560328be48ddf) (w 0x327a3e9c31515a5 0x156c35a47d58706 0x385c0918df08feb 0x1fde1a480010df6)) (q (w 0x96a3fdc387150d 0x22cc26e425b870e 0x107c79c44dd80ea 0x69c0c180169003) (w 0x163404d807900fe 0x95a00bc30d1bea 0x234400581bd0136 0x9de1158276903b)))) (q (q (q (w 0x10ba411c1e11039 0x2c9215dc6e90576 0x18747304835845a 0x39c45b04285850a) (w 0x44e08984fa9077 0x3a427dcd9f1995 0x14bc08a8e1c90a3 0xfc4005487589c2)) (q (w 0x30ec823819087e3 0x7e00f8d310eae 0x5c20c8c6e1076d 0x1be406a43b78292) (w 0xc3406ac1e11bea 0x132400546f98106 0x21de1868df501aa 0x2f648380bd10c1))) (q (q (w 0x18240de810b076d 0x1a3c0ab835f0652 0x187c7ca81f08217 0x60c30446238c46) (w 0x15243b548978352 0x146e004851a9167 0x89c18284850be9 0xa1c72544858c6e)) (q (w 0x36e0c280da850f 0x2a45ac61b1f59 0x70c2d98195207e 0xec41e980af0cae) (w 0x29640f081551582 0x16cc51141958012 0x55426480b100ce 0x2dca45fc00903c2))))))) (w 0x167c2dd88c1942e 0x301c45a8b7291a7 0x22d62b2855f0c8e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1153051262549876912),(2,93694924242954495960981525),(3,123155570753623),(4,163),(5,14631420108),(7,4503227304565244836451777432166440),(8,119860593524871),(9,972883632652877957),(10,9445872500154838974504),(11,64382863780206538440220712),(13,31434654160417995079458821),(14,93097618525725993520513029),(15,31060344252338103118758284934877816793158824173577),(16,693328631907169929454030012421),(17,3099219650765100589062),(20,129659803073003585993244677),(21,16979255381),(22,684629066171596841),(25,68312610833964348786253865),(27,9187446939737511731252),(28,124807321936022),(30,8560081975006121230376),(33,812120100794304765849470410770),(34,1072082069062500289336427446296),(37,8322211925),(38,104465886683271),(41,11208351785),(42,8191250689517230932103),(43,15089819494550180372486),(44,9076694405056833142919),(45,127556503576628),(48,1396146124611772423),(51,936843840987472014),(52,18135842833758628912242693),(55,2150145887743171673261244556714005),(60,79723788034088),(61,84121834545192),(63,79723788017704),(64,84121834528808),(65,84122371432488),(67,648593671881523241),(68,684622468900487209),(69,83572548509737),(70,14362550358),(74,7674624745369370665000),(75,71334740884036637108084869),(78,139100167544884),(79,123709622493389),(81,8080633277118218895492),(82,71334445664062866655125668),(83,103366375022644),(84,7969961814378463568022),(86,71938096854073946101915783),(92,936844940499099784),(93,100615246479400),(94,8117387131685345607696),(96,972861642219069573),(97,1013427027905290373),(99,8302007727800557510816),(100,139101174374562),(101,8458527413568682421854823132790804),(102,84122707042437),(103,37782510923156366763040785),(104,8228184702363708260488),(106,981899079788404872),(107,936843839980765224),(108,3468379734763266080800),(109,7010605012959437701264),(111,155037179535383),(112,56494056015493839418056447216622551044),(113,126033542186047456325828627),(114,9187478466036428456085),(124,5903647236803147399189),(126,1176501089039917271056484411686916),(128,90170222338100),(130,10000425012),(132,117107988783156),(133,532371647621374204133203419176),(134,139102986444973),(136,100609676443681),(137,959350843269857414),(138,117108257234996),(139,10000310324),(141,14295408692),(142,4501500985682430394400),(143,7822104116319625445429),(153,84023517550923424347643910),(156,7969714099905477648424),(159,1387177408666705940),(162,972895729965523097),(167,9076766458800164093993),(169,136904298946775),(171,968378385771323432),(174,49183545378065376905500901325257498645),(179,309514329445693545866456375320),(180,138552828133500),(181,4990047221991278904733776944889896),(182,1400687111460159526),(183,1000349247404609903721594560550),(187,262472305868950137101928120336),(189,103366643712052),(190,66498594793639010098217105),(191,38091780363806244116718335602756987830741703475216),(196,945858736152543379),(197,986394433817075886),(198,999903580948439182),(199,8707854109071898083461),(200,139101174177832),(201,15938549880221713530900),(202,1139528915909795985),(203,66801195282510481150058631),(205,139104932757556),(208,136903627317288),(209,4058752104665899769897),(213,1873545278305673241),(214,8458388794210214603648135489921109),(215,12913153249393488019533),(216,9445746394417000456352),(217,7010483408622471749767),(218,8117427683325862142100),(219,12684992564),(220,574460399773034631962852491304),(222,9798992004),(224,67405289149334536252956812),(228,103366039732276),(248,7181353014),(253,1013406682913538184),(254,1153045214564819137),(255,9445746394417134575769),(256,1720513058646966366),(257,12953264180),(258,4612122914324513988633),(259,9261256434028138045573),(260,140753059029157),(261,945823066162499755558559875088),(262,490943490566766636),(263,1139534415010627648),(264,16980287681),(265,139104933036072),(268,2535558721303479567159450054754309),(270,1315079681447624741),(271,1315075283132653572),(272,3837314618985766264854),(273,97867541938228),(274,95118829854760),(275,11611185192),(276,968391028141760564),(277,11073388584),(278,11074052136),(279,100615448461398),(280,11611185204),(281,11074052148),(282,774709854475821097),(284,1396146124611772457),(292,3457034751261902909926668778704163414525231110),(293,100617059360808),(294,96218475716648),(295,100616522227752),(297,136354408931537),(298,95668719894569),(299,6493974569610130808872),(300,46691668915618234484206231573412126740),(301,130870831952070099880812585),(302,549709759494841317649198121000),(304,1012719580152844824450391343129),(305,3434717690623006852613849554397273716188094505),(308,1044925283235307560),(309,4990047223805036627592787354992680),(310,1139532215585603648),(311,846774597487591476),(312,74357534913280897411260456),(313,118761685459092),(314,128104178720808),(315,792724803009544232),(316,1044931881714614312),(317,1013389639879270440),(318,1044926384022028328),(319,6863013048720970498088),(320,1044931881580167208),(321,67102393526068135914029188),(322,940872212109517221909569691701),(323,9335115478367206867108),(324,103365100077108),(325,1806001728584532012),(327,74960522038530166714597392),(328,1612345845901303855),(330,37783027477041820805316652),(331,210015110045743),(332,102266259734690),(335,968374537145335961),(338,1932097572630437905),(341,1396146124611723286),(342,12282388532),(343,3210116303933598277654),(344,12550823988),(345,9076770979996406825094),(346,792728653314195496),(348,8560307158835512164500),(349,999912380330131616),(353,3568538477255042852988783921808678113652244500),(355,1720443783642538031),(356,1860053720004730927),(357,8191327264456804925590),(359,74961702675186880936550535),(360,105016045478050),(363,12685107252),(364,138548733771828),(367,1441187618040913952),(368,14610298719827592028177),(371,18135842811234582790307848),(375,32038895664264827462058000),(376,106114751782952),(377,122609976574048),(378,11879702568),(379,544756488549360165234882478215),(380,9298023808194401632309),(382,9445872504002122743953),(383,819690320177823768),(384,11879686184),(385,16980090932),(386,8707732500884695056524),(388,106114751537192),(389,12953460776),(390,11879456808),(392,1387199398966370324),(399,1002769214664167623753611198530),(400,103366375276596),(401,139098488995880),(402,12013690932),(405,1153051261945897136),(406,5192913390456902671064312612036649),(408,11363464595622852853780),(414,1107986123714625588),(415,9445854480808056922164),(416,103366039601204),(417,103915527094324),(418,3210102786536572616711),(419,1008889889078911009),(422,102266460979345),(427,968391031027605556),(428,1121512867729973332),(429,104465886920854),(430,1540284404713332743),(432,1153051260872089776),(433,13023869716791220813832),(435,97868145918004),(436,31435687187104868082294825),(437,1396149423549374502),(438,155037179813915),(439,126941712344346214680379418),(440,136903559659584),(441,990909030103818292),(442,841831266642862133020062965780),(443,1107986125392363572),(444,619045283134129908060538306600),(445,1121513415471693864),(454,32038895677780574549164076),(455,136905708208168),(456,945823670625571699057339252780),(457,31435281358731397845794838),(458,136349710737462),(459,391858251249369095),(460,97866468073524),(461,8191178622027722571921),(462,114860939934234693262360653),(463,106114818875444),(464,12953559092),(465,31434469571377318393446417),(469,124807187562548),(470,1139508573870653492),(471,124805576818740),(473,1117010918040322100),(475,7932924198398115086472),(477,1013430326977044532),(483,140752589643984),(484,1396161518378606633),(485,869299743725207604),(490,2695479),(492,28412155116929533650141204),(497,29319845686869884097708052),(500,9076766458802043297844),(504,981902930562629780),(507,1002834193910409017964586123268),(510,32039670540121858879045636),(512,436896998315573313),(513,1071986467646341160),(514,950348591616016516),(515,1010265461440143031209952821280),(519,1459212463857246212),(520,136903694671912),(521,981903480318443653),(524,116561924366468),(526,3837359664329499344904),(529,84122572824711),(531,14429610036),(533,1121500773102043188),(534,14362984647),(535,13826056326),(536,8276163990502581377529044374405164),(540,102762605791365006471888902),(542,887303695665373225),(543,959349193935314996),(545,138555177050236),(552,1042443439169092310567747649540),(553,436896998315261972),(554,433311053604868139712348897324),(555,15053020595190753755202),(557,102266460979240),(558,81373725884456),(559,563010433540956247),(560,932334193106534532),(561,102763675765575525170003988),(562,112712895045768),(563,139102986403904),(564,1585320401323090000),(565,117112150016204),(568,307041169708493863709477290050),(571,200118431686700),(574,882795697186939013),(575,1153045214430617745),(576,116560514154520),(577,129755525840936),(578,8560244119437724459048),(582,13209409045029043445839),(583,63144820480370397701593152072028954656),(585,4990007617582904150088097863975044),(586,32039744336092707045056537),(587,14094852772111974023247),(588,63472847843848534600705706227935854636),(589,1878068120661958733),(591,999917328602161299),(592,140754200477736),(593,99135754568062822179479577),(594,9076770979996205965462),(595,5111692161708611109210793309405216),(597,9187451444438664134793),(598,8052958443916356020440079561826310),(599,136904298405928),(606,9297978736457355173913),(611,1139507474359156881),(614,574460399773021121163970379816),(617,9297843639466133823521),(622,31243255239406099325950099839662680262234442375193),(629,436896998315532343),(637,8117549295362765340820),(638,8744716073670656098356),(641,999917328065290387),(643,4612122917624860950560),(647,9076811514592278274254),(648,25994524856640257776566276),(650,12282339380),(653,16980123808),(654,973058653721318497156032217154),(656,999917878962077846),(659,89464347867006408832720904),(664,1121520017039089871),(677,841870561897551867150017929268),(679,1531276106215890964),(680,812186591862011579436510543876),(682,11946467380),(683,936832844864520327),(684,4543789646985258791548578461524104),(685,490934144717930540),(694,999908529421893782),(695,5192910944804286691784377194242141),(697,89464347776934416285474824),(698,9445872500154771898583),(699,53332153114689),(700,1139547059999383758),(703,1153045214095122592),(706,1540367426364620822),(709,31435023104301719850483720),(715,1540284404982276118),(717,7121294481851969314957),(722,1860038328989442089),(739,136903896260761),(742,1117016417277452492),(743,1139531664957227170),(744,3210102794234831904775),(745,7748643116132403840877671530274841),(746,1117009817857687604),(747,51513832081292395226898473336812388377),(753,77379554494590914934702240),(754,100067236438153),(755,58337386136381010359820311),(756,6936846554941240811728777253167113),(770,1139538264241578024),(771,886467830881751641468210298900),(772,689131016530862120),(773,123159664861280),(778,1908776),(779,16712015912),(780,1860047125753815062),(781,8296317647994807200082781341655061),(782,4021795574921199894572),(785,210013902258241),(786,4612109404625277739030),(787,4612109404625479065625),(788,1724939137402552407),(789,31434469634434311320240136),(792,200118431744044),(796,9335043405928150999180),(799,10330568516987066195975),(800,2150158270771006118245676865724462),(807,16040706222),(808,12101532530699741110277),(809,118761551667348),(811,8191322743263783567505),(812,227054990278678),(821,10330559522983360274449),(825,990910129816936500),(836,127557644689572),(840,2535563670948496279326200072478766),(841,193520556802127),(843,1121491425978023976),(844,1585320401457127441),(845,936861434180272273),(849,1711436583985127484),(850,123159664394264),(854,12581147871118228906022),(856,262469585601321002307013746712),(861,16980385844),(862,1157564209300668468),(863,767581161964500669508966850582),(866,1153060607593136290),(869,4612122919274396745760),(872,7707625171272091919859424531095556),(875,968354193227153461),(877,139104932864213),(878,89070709932072),(881,762659318920820336917485920260),(884,1630351),(887,8707732500884695056529),(888,1108005919353659542),(889,14499438108649850052614),(890,1787965337157812228),(891,574472487149460182266731077652),(892,981899078244900904),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,8117526774614707970100),(897,15385147558008749203476),(898,309517049787042104611669819408),(899,423386197419958294),(900,124824616366432827151122451),(901,391859902127546423),(902,3547445),(903,1751958533056086060),(904,1860038327513047078),(905,1769972931565568044),(906,3318029),(908,100615582687284),(909,65287897906426778648748072),(910,554652149333016023876988485685),(911,3481873),(912,3547409),(913,123709689569486),(914,14352044320389790793794),(915,8117490733720175542417),(917,1261038133911388167),(918,3350805),(920,116561924366473),(921,8117414167029421744180),(922,3350807),(925,3449113),(927,3514649),(928,3547417),(929,3186971),(930,1139507474359001140),(932,139100503089204),(933,3350811),(936,3318049),(937,3350817),(938,262470492295739758672506667017),(939,3252517),(940,1711436586065436741),(941,3350821),(942,18135842811238431282331656),(945,3547433),(946,3481897),(948,3547447),(949,14499618272979467206722),(950,14794766178158820032578),(951,1783483730447679532),(952,14942340130748496445506),(953,1819512527466643500),(954,1842030525603495980),(955,32038674262801896899411984),(957,4501501007122907193382),(958,8264825944947502260245),(959,9335169517714041733273),(960,968391030155190324),(962,1720571877216624687),(963,4612100396326377136148),(966,262463237744544753136515039236),(967,123708817023016),(969,6896281736338511092681136326983686),(972,990910129816895621),(973,139102516682914),(974,3252549),(975,12101532540045590077457),(976,25389877416324768745963524),(978,4612100385330925314080),(984,3547457),(985,3285317),(987,2535563673064337779544138807844889),(988,3318109),(989,3318111),(993,3449161),(994,3481929),(995,3514697),(997,7932969247040316112936),(998,15385147566805177770004),(999,14610298737421724516418),(1000,34065382357606147260147990714681278609),(1001,11363757329598632009769),(1002,1711436584052023349),(1003,963850593599782998),(1004,262472305868950137102397882384),(1007,103366374359080),(1008,9298118361792853803060),(1009,77379554463060768196919446),(1010,129757942939685),(1012,2810153),(1014,188574633541694),(1016,3837314625583305908231),(1018,940872213290171893021227204652),(1019,8215069165220513699564082417418244),(1021,37783433282878050243330084),(1023,7748189985644835847037650700091454),(1024,99143871166979902219608140),(1025,1878034033922203674),(1031,3514721),(1032,51177427936563469212387987541813526534),(1034,1715931938147811398),(1036,3449191),(1037,3481959),(1038,4422097672195857611697584438648872),(1041,539806844750470899864488255528),(1044,136354073264332),(1045,1116993323170717828),(1046,1860053722890649650),(1047,247725469443760135),(1048,119996218070701037062397972),(1049,8560266648430977515572),(1050,959346444350824488),(1051,123709353640089),(1052,129661205300309603727384597),(1053,549710364953969894831806480529),(1055,37781330218940160975093792),(1056,999919526551429270),(1060,529896369865665727575628357657),(1061,1153060608667197628),(1064,8117549295362765340693),(1068,1265564827444174880),(1069,1112516665537757236),(1070,28412966809694823700963348),(1071,66498041373286456242569352),(1074,29319919527894322736472084),(1075,29319919473864321951539220),(1082,968391031631585332),(1083,981872689428889640),(1084,1153045214430109791),(1085,986405429000274068),(1088,548888),(1089,14094753692918695297071),(1094,9445795942808659017921),(1097,139104932757692),(1098,13208364209915493277737),(1099,544750442702736444229924855848),(1100,3579060199205053571097),(1101,123709488275508),(1102,534853873785703163543575216273),(1103,106390084249001693230407705),(1104,257520847131534709076592336913),(1105,1139534415213011092),(1106,1116972981668618280),(1107,40878142403238241188206586426852376601),(1108,999917328065290406),(1109,16980222145),(1110,14027382918),(1111,1121518367436087446),(1112,7859236316688711581841),(1113,14500127188533453094978),(1114,245466874111156787876585068481812820907083972716437545),(1115,237502900961340),(1116,1153027620230922280),(1117,1153058408905498777),(1118,27808430103891370167140360),(1119,118211393020049),(1120,435579043897369397462506240969908381098016),(1121,2072825),(1122,1000352270420319868178512683025),(1123,309517049787042095814033186841),(1124,136905708019752),(1125,53332153114679),(1126,435607954788752551007933974169184330989574),(1127,31435650392705808942235656),(1128,118211795861637),(1129,53171270007003705034274081559728791593),(1130,968374537145409671),(1131,8458299659202765941071749430304821),(1132,968378385771675814),(1133,9298113876332685008950),(1134,2029326515486129856532),(1135,106115691421858),(1136,139099228020788),(1137,103367253191132154259890201),(1138,15384967400829514850324),(1139,8117414157132810461236),(1140,16711688354),(1141,37782510923167361879416857),(1142,2150175607069490846926199471661060),(1143,6287809440369651736244738735775769),(1144,37783433282871452972195881),(1145,4612122915424361177113),(1147,309514329408655926586499080214),(1148,137453853434069),(1153,12618009843414642122777),(1157,972894631594926233),(1162,123622995615119366364069913),(1168,14647012062339038109700),(1170,7932820611758059298951),(1171,15053034108739421585474),(1172,16979746868),(1173,210013231210558),(1175,136349240836228),(1177,8782540868951955669640180626825224),(1181,210019539492955),(1186,2150158270771006118239077379776518),(1196,210014908981327),(1198,188022797295698),(1199,10268876852),(1200,1139548160517644476),(1201,1139548160517644349),(1202,2892057),(1204,16711688345),(1205,136354543165649),(1206,210015110283326),(1207,1540282755446382614),(1209,14021056788617746849869),(1210,227055460081726),(1211,28412966809682178847457300),(1212,28412966809682178847457288),(1213,108313439240333),(1214,16980295766),(1215,11363577188362450542617),(1216,3383639),(1217,2810185),(1218,3468379736411123925000),(1219,3383607),(1220,2547993),(1221,18740379584583234373206036),(1222,25691961310803128658108438),(1223,3416445),(1224,37783433305411993916276796),(1225,37783433354953239219109968),(1226,37783433354953239219109920),(1227,15237402456538739040278),(1228,945823065719922027822490066988),(1229,140754468946140),(1230,6247190149987231109247751772323846),(1231,1117010915356762244),(1232,1544786353395785750),(1233,84633883995295628587638792),(1234,232759023736076107084845989908),(1235,1130524467246309524),(1236,4501428926438655303702),(1237,127557644099636),(1238,1531274456680013844),(1239,3383679),(1242,1153060609405583580),(1244,16711688375),(1245,106115691282594),(1247,932349587209011350),(1248,846766899831668787),(1249,136350247157824),(1250,37783433354935644885319712),(1252,623988277804234894565006475317),(1253,3137889),(1254,1724931989905735712),(1255,391859901388996628),(1256,1013427024415604872),(1257,70427898945374173921443892),(1258,2941271),(1259,26297272815877679992971289),(1260,3416405),(1261,9297843628468399939605),(1262,136903627317395),(1263,1139547607807819828),(1265,127558516842548),(1266,3137845),(1267,2892097),(1268,90169886793780),(1269,118210453495986),(1270,15385134050510213914643),(1271,3449173),(1272,968380033025605768),(1273,188574432346206),(1276,1860043827017605158),(1278,1992356458997280194564),(1279,2629943),(1280,855768601864618126),(1281,117109934825524),(1282,436896996973273129),(1283,462804790350056342200316459122524237955092),(1284,999883789940473998),(1285,11363577185613537116185),(1286,115461898521152839534247998),(1287,210014103650355),(1288,140754468700348),(1289,262470492037476332793191841836),(1290,123709488275664),(1291,123624471449220305413021728),(1292,26297272838395678129823769),(1293,138546787024920),(1294,17613609726801040847736056702350442500),(1295,1107986125593690175),(1299,262463237560108839246212947972),(1300,11806208974137992618001),(1301,74961592098329422049050774),(1302,8376944683358037630180015489957950),(1303,2150158270771006118240176891420676),(1305,139102651064473),(1307,3416373),(1310,9445854485756329459865),(1312,17249050688),(1313,29319845709414273399390228),(1315,11363433067675876794373),(1316,37782510954681564624494617),(1318,3514709),(1319,9297843613625530097688),(1320,9445872504003532390573),(1322,123709488152729),(1323,3383655),(1324,16980336855),(1327,1481734860644581396),(1328,11363577191111498047513),(1330,3579060199205053571094),(1331,122113314174702018944639008),(1334,1121512867729408024),(1335,1715904446934171668),(1336,1391681012522254396),(1337,4612100396326712680468),(1338,37782326356633689086378022),(1339,127558517137613),(1340,1396151622304153638),(1341,959370085729984564),(1342,2398346975799809458208),(1343,4612100385331395133472),(1344,2531625),(1348,15384998935372755279892),(1349,10921215642752396894246),(1350,3449175),(1351,3137879),(1352,31435650401719606072344584),(1353,31435650392705809076453384),(1354,31435650401713008331194376),(1355,3137847),(1356,4501428926438655279142),(1357,83572547723273),(1358,8707854109071898083473),(1359,122060555886739),(1360,47832447131673),(1362,37783433305410893599178784),(1363,423374102792126511),(1365,990910679573217332),(1366,1540284404713799750),(1367,119860593467525),(1368,75264709114053204440154264),(1370,986405427121127564),(1372,462801633109047799366691630839095225425926),(1373,123709353918617),(1374,1396149973036736550),(1375,138555176222816),(1376,139100905914530),(1377,14295687315),(1378,4501442454832206561312),(1379,2535563671855190409825249164050436),(1380,4612122903329062166569),(1381,1724931989905834064),(1382,210022761750653),(1383,3121495),(1384,3514711),(1385,11363757328498919055401),(1386,22951977047),(1387,1153058408099946548),(1388,17614096554156082120619024945135108102),(1390,1396151622304178214),(1391,1139533865390080096),(1392,208915598639164),(1394,1589806406750928928),(1395,29319919527907518889558048),(1396,37783433354950489835978772),(1397,9445602257235134111805),(1399,4612100385331260874784),(1400,19647332235247982129446932),(1401,37783433305411993916112928),(1402,29319919527919614054105110),(1403,3579082729299831341076),(1404,4612172442924828983328),(1405,9150274191577006022788),(1406,28412966809694825110355993),(1407,309517049934530480010655244313),(1409,140750441808034),(1411,1261090910939324424),(1412,15089999660526313381934),(1413,574472488588427835350440443989),(1414,10330424401798520537095),(1415,3579082729299831734292),(1416,10330559516385485201430),(1417,67102135280663800927486102),(1418,4612100396326712680473),(1419,1261090910939324436),(1421,11363464594522804396052),(1425,1711498158918287452),(1427,25994340335139282386731012),(1428,436899197338763296),(1429,16624574865259053319356424),(1430,32040039493021579400593414),(1431,1612349146718290007),(1433,1477228511097069593),(1436,37783433305411993446514748),(1437,1153060609405395137),(1439,765078983247802742409764585497),(1440,11363577184513824161817),(1443,8707709976289488437393),(1444,3210116312179935485972),(1445,29319919473846178935898129),(1446,1139548159443697837),(1447,102815344263220),(1448,8191223667918795579534),(1450,8302025744948517314766),(1451,29319845686869884097691656),(1452,1044942876696543284),(1453,31434469634430462425440264),(1454,210013029646387),(1455,18740379517029239962648584),(1456,999917328870719671),(1457,140752589668557),(1458,3579060210200169848857),(1461,26297162157928486757777430),(1462,1013427026428895380),(1465,123314344747336099095494722),(1466,10330424401798990340103),(1467,32038895686787773938122796),(1468,29319845718424221567590425),(1469,2629913),(1470,1139535514053419196),(1471,123709286457428),(1472,1540284404713824326),(1474,7637821338010592051336),(1476,1022632168037982294221770792998),(1477,114861382656092460143779884),(1478,1261030437799796758),(1479,139103322153148),(1480,10330415389651463372805),(1481,136904768676053),(1482,990909028627644563),(1483,7674638263316085088398),(1484,29319919505397767626555414),(1485,31435023104301719850500104),(1486,1121517267924459716),(1487,120960776315013),(1488,1261030437799796756),(1489,32154218092820564943392167222132992806042644660230),(1491,945853788350218387),(1494,3579082717203525869585),(1495,136904768675993),(1496,136904298913945),(1497,999919526551486606),(1498,117110941712436),(1499,11363757335096324431892),(1500,135800693096500),(1501,15975159621249294188566),(1502,1531305793096949842),(1503,999903581149773966),(1504,123709488275639),(1505,10367633169960086642720),(1507,89464532510094128935411720),(1508,11806353092076122742801),(1509,26297272838396777641328665),(1511,9445854497302006898841),(1512,26296424243129542303227924),(1513,19647332212727234408218646),(1514,9445746394417134674080),(1516,68010194893611054185111712),(1517,1873531533537984534),(1518,972895731307413637),(1521,10920940892388331929625),(1522,32039855016569794759639046),(1523,923326994321678470),(1524,15237506058023544078358),(1525,140754468921564),(1526,1139528367697231896),(1527,123708011634850),(1528,1153045212618424485),(1529,551315922979298520173117263185227532304416),(1530,1153058410315129045),(1531,1544748417559986184),(1532,1535784652907249672),(1533,3910993503941745344556),(1535,1117010917370028164),(1536,106115557081250),(1537,4259921470764850812715404016878568210239422496),(1538,8338919220998489505940),(1539,4095582550115855319084),(1540,12101532530699741241369),(1541,1927609368179474524),(1544,136904768684215),(1546,9445746394417134698656),(1549,8597155632980245651604),(1552,16980582612),(1553,106115355779234),(1554,1153027620096721041),(1555,1107986125592977431),(1557,1139516820879065241),(1558,15975317252734615683097),(1559,16980287540),(1561,1139515171947372722),(1562,4501501007123108519977),(1564,140754468946108),(1565,1787965337627672585),(1571,122609976647877),(1572,54500498020118270004719266001252843526),(1573,3210102798083458146326),(1574,1765453937969848326),(1575,1139528367697559616),(1577,4058707070319363227680),(1578,7969714099905478295606),(1579,9445746396616224137249),(1580,15053034108739421659202),(1581,999899734335553686),(1582,9445849982156702089420),(1586,9445746381770133438626),(1587,17181909238),(1589,71947000835528008480213431446415867929),(1590,9335065929974743187604),(1592,1139516821281816738),(1593,1261043631469527057),(1594,126034427818946618084982790),(1595,972878135564640404),(1596,210015110414398),(1600,140754200363191),(1601,1396149973036507155),(1603,1585320401255964704),(1604,29319919527918514005606420),(1605,10805051408),(1608,136354408882380),(1609,1116993323036450957),(1610,1720545485649223727),(1616,136353871487108),(1618,136354543165644),(1619,210013029539887),(1620,36558131129543863999969552929543888904),(1621,7932955736241568268438),(1622,19647332230744382502076436),(1623,10293760624173689438274),(1624,12654934847413067112486),(1625,968379483134885942),(1626,529902414494705247877689942041),(1627,1711436584052072507),(1628,1612345847780139015),(1629,4612181450124217982998),(1630,108211847831765446487040032),(1632,31435465893740974772355080),(1634,25636462686),(1635,210013029621815),(1636,63472786966907651102848931733105393708),(1637,990910129817288852),(1638,1441255788969967648),(1639,12101532530699875459097),(1640,14094897806459651350560),(1641,1441220604597854240),(1642,7140250064340488503568602849550356),(1644,12101532540045589946385),(1645,10920940888539839766533),(1646,114859316620756203868667949),(1647,990910129816895557),(1648,123709555384467),(1649,4611978782643293782038),(1650,14094897793815267631136),(1651,959382182504931380),(1653,4612122915424159850521),(1654,2398346975800010735636),(1655,869294795519344656),(1656,1720442134375030846),(1657,1261061223655587857),(1658,932341890627543180),(1660,14905446628855839596585),(1662,31435650401713008196976648),(1663,257511175503540295367743766536),(1664,208919893876828),(1665,74961592143371466979074180),(1666,13208337185018053206023),(1667,19647332235236435579551764),(1669,19647332235236435579535368),(1670,139104865722574),(1671,968379483135443008),(1672,9335115471767049961634),(1673,9150557956290641444996),(1674,31435023095294520595759112),(1675,176479804309566),(1676,1333095729023189017),(1679,7674638256168252850309),(1680,8117526762517664243845),(1681,113809185407112),(1682,8191286718314249896081),(1685,4612122918174616682528),(1687,14942340134597927993410),(1688,14610298741271156064322),(1690,136349105725449),(1691,1004420928095387712),(1693,29319919473851127208026134),(1694,29319919473846178935898120),(1697,10330469437794794242065),(1698,2398346975800010866710),(1699,15089828501747556081668),(1701,15827698275141298602004),(1702,210015110414430),(1703,99143871166979901547937796),(1705,936844940499099788),(1710,7674638256168252833927),(1711,1396151622304153647),(1712,421967748591690496340042742049644080152580),(1713,3136315816840482070533),(1714,11806479192864682352657),(1715,14020088513050138124341),(1718,1585320401456799761),(1719,96725429056282854917668884),(1722,9335065929974743072916),(1725,609131789255712080813857357972),(1729,436896996973273113),(1732,16711950549),(1733,1139547609419489463),(1736,1044947826713690286),(1739,10920940901734180749329),(1740,118757524643975),(1742,972895727750684820),(1743,119861063303365),(1745,423386195876323335),(1746,139103120875733),(1756,16980582646),(1757,115465033783040500491018265),(1760,8782540869556344792471200375939080),(1761,10330320810210863775751),(1762,1261043631469543441),(1763,15237433991081509568534),(1764,1544791853369966630),(1769,1855540226450571272),(1771,1121514519011107012),(1772,1950092727203307558),(1774,972895731307782297),(1777,1387141674270367764),(1779,990910679573217413),(1780,9187469458837174001826),(1782,120960709206149),(1783,1153060609606721729),(1786,923334691372802184),(1787,188022327025683),(1788,34714098371530974360864533747380914579881737994286),(1790,8301967182757513920662),(1791,9187478468785342161058),(1794,1121523864859762841),(1795,3099161102320341688326),(1797,9335043388883439091857),(1800,136903627563161),(1803,14942245541958624911366),(1807,3394592769463074103316),(1808,19647332235249081641074710),(1810,11806353092075787198481),(1811,1720443783441031223),(1812,1914087020935282696),(1815,8191075029339883053191),(1817,11437373174605322559513),(1819,1013428677710028948),(1821,8191327264457945718919),(1823,16711876823),(1824,9335174025162765574357),(1828,9076798001593970188423),(1829,139103792021668),(1830,1261037034399776773),(1832,188022327492630),(1835,188022998622275),(1836,14093875475599671697463),(1837,4612122915425703084052),(1838,1441187618577842208),(1839,7121289985950399873177),(1841,1130525566757953671),(1842,1008921229388414992),(1843,71939277585323846295208070),(1846,15385147574503101579341),(1847,1153058408100192409),(1848,896313094481117329),(1849,9076798003793396162695),(1851,4058720597062372016160),(1852,1121517267924459673),(1853,77380439978843247753199768),(1854,96718677692073663508422681),(1855,1139518470817808548),(1856,732948758678933967724783665156),(1858,8117490718327079862417),(1862,262470492037476332793527459884),(1863,9445854497302006997205),(1864,4612172460519766794272),(1866,1153058409375506585),(1874,4612122914324849532953),(1876,1261089810957910024),(1877,14020088513049064284205),(1879,188022327238678),(1880,1585320401322909713),(1885,4021678473083544305710),(1887,14020088513049064382509),(1890,999917878961578119),(1891,2535563672762512274618840083185730),(1893,67073900716079),(1895,16711950551),(1898,1860047126223667238),(1899,136905708339393),(1900,16712122561),(1901,16711868609),(1902,136905708208321),(1906,1153058409375604949),(1907,262472003526792244406432153644),(1909,307041169708493863709275947074),(1910,1022438075987951764),(1912,1139547610493419735),(1913,58488567378209363114481932416573603872),(1915,119311306506264),(1916,269902968640626434002379194434),(1917,1121515609998917656),(1919,136349710721158),(1920,8276094660117651752209828521984032),(1923,1134986279256858705),(1925,8707908152267493474478),(1926,32038895664264827462000656),(1929,10330415394599735599109),(1930,14647097636781151133702),(1933,1139532215585275928),(1934,2150175605558518093897895155974188),(1936,1067474069577007252),(1937,67103352950413652806238343),(1939,123709488218265),(1940,8707908162163903733966),(1942,554661822141750711731071623304),(1943,123314344747334449559617602),(1945,11437373172956055117849),(1946,14647106643980540108804),(1948,99143871166979902219583558),(1949,1396149973036736553),(1950,8707908154466382413956),(1952,15089733919008555704326),(1954,1585320400853245984),(1956,116561924366485),(1957,869299194304921745),(1960,1711436585126027349),(1961,792374714829100677082189766688),(1964,262472608284849956897687650308),(1965,15089914069593136472110),(1966,2150098845719631791806633023258628),(1967,257520847020840731086673985561),(1969,1153045214564941969),(1971,968378385771577497),(1973,10920940892388331913241),(1975,1819512527936544812),(1978,139104865665236),(1981,14942159951025246642182),(1984,12102005421854888894481),(1987,824242854582845526),(1989,1012738318503120915942388940804),(1991,16711868569),(1994,1720442135247331383),(1996,1711473419906539573),(1998,139104932790487),(2000,124826092322162294569361431),(2001,1711436585125814331),(2003,9076667379610442629270),(2006,11363487112520941248532),(2008,119860794851527),(2009,972895727750684808),(2010,13023815693936053395461),(2011,119688268305299409180672066),(2013,1216014784571498502),(2014,8117414164280642846865),(2015,11806208975238309740589),(2017,1010196854899879905402200621122),(2018,12101532534548031938567),(2020,8818336396435833102476),(2021,200118431744061),(2023,1139528367697477686),(2025,136903425753172),(2032,136354543149262),(2035,31435650401707508222795784),(2037,7231862348606625349765),(2039,14905446628856040955950),(2041,139103791775908),(2044,1585335794821341216),(2049,105015642783906),(2050,436896997912608790),(2052,136349710737540),(2053,1121514519011033236),(2054,16711950552),(2056,3136189716049103593478),(2059,869294794445946934),(2066,1008906931979452512),(2067,15089819494548301324294),(2071,7969952822022145548340),(2073,9335065933273747808416),(2074,8191327264458080379030),(2075,16711950489),(2077,17181450402),(2081,869299194305052825),(2082,479138343962291101425352928635105040498720),(2084,114859759342613973703311405),(2086,210015110283311),(2090,136351724003460),(2111,123709890871443),(2119,4612122915425703395350),(2125,274849892356498122701516783669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec2de8a1708ad 0x1d54226491d8b32 0x155c5f34755888e 0x155e04d84cf0e4e) (w 0x1014132821508f9 0x2f9421b803f0092 0x140c26a84f30812 0x24743aa841b0a52)) (q (w 0x52434785950b32 0x90413240498012 0xdb419a440580ca 0x1bfc09a83190e12) (w 0x113420684ef084a 0x1d2c2af80730f3e 0x4d6260861b0e6a 0x22fc0ca85570015))) (q (q (w 0x2a1b6c00914b2 0x296445f836d0b22 0xb361668b7686db 0x156a21bc185137d) (w 0xc5c656447d95a6 0xa6c193827e862f 0xa4213fc35f06b6 0x1d0440c81650876)) (q (w 0x12d442a884f1426 0x301c73b8c530daa 0x75418b83d9070a 0x14d44ee871a8523) (w 0x3eca1ecc1df0286 0x2774304843b83be 0x24544c48d5e89df 0x34bc5b98fef0a07)))) (q (q (q (w 0x7541488ced0b3e 0xc542b2855f01ea 0x20c21d4557877a 0x314c25c87768877) (w 0xef42cf8e77154e 0x1ec43868d6e8973 0x1c6e0f088768e13 0x1ebc161472780be)) (q (w 0x1cd639c873f146e 0xef41f089ff0009 0x253634582128e97 0x314c42a82c11bb1) (w 0xef42cf864b0daa 0x24b44a985568c97 0x301c73b4557929a 0x3fbc5098d2f096a))) (q (q (w 0x33b41c283bd062e 0x9140b68eca92ab 0x5b618a8c071abe 0x1040238e290f29) (w 0x5b44aa404180c2 0x254c6768317070a 0x157c2b2894d125a 0x204c2034047877a)) (q (w 0x3d6c5098045096a 0x329a022c37f070a 0x1f1442a861b0b72 0x1043ca876917a6) (w 0x2dcc02b80610486 0x1d2c19780450c96 0x254c286804709e2 0x157c2b2894d125a))))) (q (q (q (q (w 0x21da020c557077a 0x75c438808314b2 0x301c25c4047839e 0x223c023804080af) (w 0x2534482894d0aae 0x59439388708083 0x18547f9406198e6 0x239419d8409042a)) (q (w 0x101a0b6ca3701ea 0x35bc5098775096a 0x1d0451b87af1026 0x296403087390e7e) (w 0x3d449689530772 0xf840b687a88487 0x204c1768c2c82db 0x1de469e85c900e2))) (q (q (w 0x284c3898d2f096a 0xc5c0b683851fde 0x3d449689530486 0x1f1400f844c8487) (w 0x1cf420d8a3713b2 0x55403085210e72 0x254c2b285950b72 0x3d414880f5125a)) (q (w 0x10412183bf02da 0x15944a68953125a 0x5642a38a590abe 0x7e4a684ed0b6e) (w 0x5241da81df0215 0x12d43238e7682db 0x1a0436342918b3e 0x3bfc44b83b6880f)))) (q (q (q (w 0x18ec203829f049e 0x42c1e990031582 0x223c004814903be 0x2534020801f0217) (w 0x11c447401f8aba 0x339465e404183aa 0x11e409881f10aa 0x1eac09b873b1b85)) (q (w 0x2bc41f08d070632 0x2534020801e826f 0xe1402b8a12803f 0x24b44a98ced062e) (w 0x11202bc3bd062a 0x254c02b874b065e 0x18cc6884045925a 0x2b04765869f169a))) (q (q (w 0x21c202bc009057e 0xa7e25984c10df2 0x157c28680570089 0x24142ae80410aca) (w 0x11402b8242808b 0x1042b2855f120a 0x90c08540458aba 0x157402085650abe)) (q (w 0x19f43024045808a 0x2b0431986c71a22 0x11415f80578012 0x11600f860f0aba) (w 0x4da085c74b19d9 0x4de0f88291195e 0x19f43268a770015 0x2964121c6650cba)))))) (q (q (q (q (q (w 0x1b1417a86331336 0x114004860f0db2 0x3f200fc55d003e 0x1841c2837f01e2) (w 0x203c1f083e50d32 0x214c09187b10e82 0x24ac55389a910aa 0xef42a485990d4e)) (q (w 0x1160ea8315105e 0x14a41f0867512c5 0x34543e481210f62 0x3ec44388d3519b2) (w 0x20a432684030992 0x15c17a8a591922 0x11b423a86150c66 0xa440228eeb08e2))) (q (q (w 0x138449689530d66 0xef4519888f03aa 0x3f62ae801f127a 0x1ff42e48f5b15c9) (w 0x15c42cf84b50c96 0x2002201c3bd1dd6 0x17243d9880b0f86 0x15c42cf84b50ff2)) (q (w 0x12e649689531dd6 0x1a641c2837f0eed 0x1ec440783e107ca 0x1664495885510a6) (w 0xc3445f88228aaf 0x1304654461b9586 0x186c325c8711a6a 0x223c0ea85490b32)))) (q (q (q (w 0x6f2353c93d1466 0x32444148e491bda 0x1a3c2708a591586 0x1a9c25c846d127a) (w 0x75435980fd120a 0x7c49e8a33111e 0x3d6c7a940fd8aba 0x191c1df8f6f141e)) (q (w 0x204c38687b10522 0x167c2e48807135e 0x15c43fe87b9096a 0x12e649689531dd6) (w 0x17f43d587c30891 0x15c61de8a7d07c2 0x392c2f6803b1941 0x258c33a867d0a52))) (q (q (w 0x13247d88d350ae2 0x18cc17a864d0cbe 0x28cc44784e100ae 0x20a464883150c1e) (w 0x28cc44781d514b2 0x193424e865e8077 0x55464888290a52 0x15c31982f514b2)) (q (w 0x1276347860f09c2 0x11d425d803b120a 0x7c49e80fd08da 0x116424e403b8aba) (w 0xed446c86851e52 0x18cc15f824b0aae 0x223c0ea895300ae 0x24142a4860f1466))))) (q (q (q (q (w 0x3f401d84b9008a 0x223c0ea86b30aba 0x253400f893d1466 0x221477d843a803f) (w 0x14340eb81d510d2 0x11630b8ef08077 0x3f677b810f0a09 0x1384286843b911e)) (q (w 0xa440788a2e893b 0xe1c1de8ced19c6 0x214469e44b983aa 0x186c4388d350982) (w 0x7542ca85b30b62 0xa6c30e4557893a 0xed48018291138a 0x240ea86a1070e))) (q (q (w 0xd8401f842e8ae3 0x3ac3e7862d0dea 0x4dc14889c501e2 0x12e40ea86a1070e) (w 0x20346b28c028bfb 0x1efc3e287b1135e 0x332c20484490f92 0x13042fe83b9077e)) (q (w 0x78422d88711a6a 0x7340e5818d030a 0x14a420d86e90ae2 0x241434781550aae) (w 0x143424e81d50972 0x1a84270892d12a6 0x3c447641cd8012 0xef46768ce31492)))) (q (q (q (w 0x73224ec1d5070e 0x16dc1eb855d0dda 0x159c49e85610ad2 0x2e7225cc01f12b6) (w 0x15c600485579bd2 0x22422fecc471739 0x272c779460f87b2 0x92c14c829b1332)) (q (w 0xefc1af835b064e 0x1a8452483b50772 0x9fc7b746a78012 0x154213fc009076a) (w 0x30ec37a87c3084a 0x39f407880eb0f56 0x34c43ce827f026e 0x55435385b91a5e))) (q (q (w 0x1a2c286849d11f6 0x24e42b08569070e 0x13ba2a8c5671236 0xec2a888851df6) (w 0x12e42ae850d0ae2 0x2942fa403b8ace 0x2961808637044e 0x34f4112805f0d2d)) (q (w 0x92c25a86d70532 0x34bc3b88329064e 0x9fc0ab835f06b6 0x240ea868b076a) (w 0xa64193835e82af 0x294277c0092006 0xdf41c28a13057e 0x55c09b8291062e))))))) (q (q (q (q (q (q (w 0x1a2c286890702aa 0x7544ab89310c2e 0x284a052c93f01ea 0xc5c1c28b730a06) (w 0xc541de810b0522 0x157c2b280f5014a 0x14340ea8b93127e 0x183c4ab89310c2e)) (q (w 0x7e00f84b90076 0x2c9c01f87990379 0x2e340b280e901d6 0x24b4286873b1e26) (w 0xb945f9403b80ea 0x334c1f38a6705be 0x2b0c01d87ab1016 0xe1c0ea849d120a))) (q (q (w 0x143421d892d12a6 0x1eda052c93d09c2 0x2942b889391236 0x157400f85670ad2) (w 0x120456488da82af 0x15a405281570ae2 0x7c2ae86b30ace 0x172401d880a814b)) (q (w 0x3bac48284b51586 0x75449689530806 0x157400f80a509da 0x1ec43a088cc82af) (w 0x26c623863885bf 0x15742ca864b1922 0x1844052895b03aa 0x1440444403803e)))) (q (q (q (w 0x132432680d50962 0x13ec3cc82fb016e 0x1460048a591c16 0x2ac0c689af1275) (w 0x59465081bd0e6e 0x2de0748119020e 0x2dc43384bb02ad 0x1574325805101d2)) (q (w 0x1d44ad81d502b2 0x7c05284030c22 0x22840288870816f 0x1f243a0816501d2) (w 0x167c77584751812 0x100c05b85990b72 0x7c2ae80750c22 0x2944ad892d12a6))) (q (q (w 0x14627681d502b2 0x3eb460388d30ba5 0x26bc3d7863314c2 0x1ce439b873f146e) (w 0x24b44a9855d1742 0x3d42b2855f03aa 0x24f4052895b003e 0x28cc49e405180a2)) (q (w 0x14444780a512b6 0x108c06681bc816f 0x60c7428c9082af 0x108c06681bd153e) (w 0x228443881f30286 0x223c00f855d0c22 0x2dc27880e900a2 0x107c3d888c0831b))))) (q (q (q (q (w 0x184434c8a951026 0x4d2201c4c100e6 0x1eac5b98a370f86 0x234c2cf87a70f52) (w 0xd241b688710806 0x223c49689530a1a 0x7c05b861100a2 0x426a09ac0a512b6)) (q (w 0xef40d18ced062e 0x157c4968135120a 0x63405b86110aca 0x1f1445a4135803e) (w 0x1e443ca86a9146e 0xef455e81a31532 0xdb44828315047e 0x75c2df85bb10e2))) (q (q (w 0x254c00f8611026a 0x223c052895b125a 0x2a2028c0b700a2 0x10f42f640b78a6a) (w 0x18cc4cd867d1c96 0x1b1414681358c26 0x52405b418d8db2 0x301c1728fbe816f)) (q (w 0x21544698cc70daa 0x2b744c387690f4e 0x230218bc23f077a 0x1cfc3a087af008e) (w 0x7545d0861103aa 0x15742ab893e808f 0x14b461044038012 0x144201843b9c7e)))) (q (q (q (w 0x14d47ce4403814a 0x4d636c8134887b 0x11d6004855d0319 0x276c4ab8931008d) (w 0x10f4023c4751122 0x384418b88da88eb 0x22042b2855f09da 0x11d44ab804702b2)) (q (w 0x7c05280510806 0x11e004818c803f 0x1462b88ecf126d 0x1b9451e81530e45) (w 0x157402840a58a62 0x4d41094051803e 0x1b64362828d0d16 0x27220a9c55d0012))) (q (q (w 0x364420a8307023e 0x133c04d8d530912 0x22fc0f0800b0c6a 0x6365bd8a28823f) (w 0x6346a143178cd6 0x354c327865a831b 0x784267809b0c6a 0x1a2c006814e8807)) (q (w 0x61c2b68b60801b 0x3408f84e70b62 0x21b430981e102aa 0x1574463818d11fe) (w 0x2afc1c384ed07ae 0x53e444877d1296 0x133c04d81c106bd 0x47c005849f0652)))))) (q (q (q (q (q (w 0x22fc0f081550d16 0x16c441d8656823f 0x70600481e109ce 0x47e30b830d023e) (w 0x35bc20ac40d0da1 0x28dc4c788e50f5e 0x19ac3ae87390e7e 0x21b41a3807108eb)) (q (w 0xe1c27683d7023e 0x2afc35088890efa 0xef45168782823f 0x143408f88ff176e) (w 0x2afc3be89231296 0x2afc2b585630aba 0x7c0288153029e 0x2b7454b87fe823f))) (q (q (w 0x8fc491894b077a 0x14340ef80b711fe 0x15ac2b1811f0342 0x14400f8153157e) (w 0x2de68b83e080a3 0x3c9a028cecf00a1 0x294208fca5517b2 0x18ec36086130cfa)) (q (w 0x92c277414f826a 0x12c601c835b0c0a 0x2e3c36f819d0afd 0x19d447c419d9146) (w 0x132c26288290a1e 0x24f429585ad142a 0x12e6028801f129e 0x7945b190330015)))) (q (q (q (w 0x266c35586df0b5a 0x2dec5d044e78dbe 0x139c4a744fb87ca 0x140e028855d003e) (w 0x22fc12a842f1151 0x16b40aa8c5b059e 0x231c438890503ca 0x254c00f894f062e)) (q (w 0x256c1c384b9111e 0x2e2a217c0510a06 0x1e40de450f9f5a 0x127c06b80950a63) (w 0x134400488bf0cae 0x11d224fc1e50b5a 0x3d44388d3503a2 0x231c4824475870e))) (q (q (w 0x253c23a8953093e 0x256c350842f003e 0x14444784b90a06 0x7dc299811e885f) (w 0x2a60a480a8823f 0x253c2ae811f085d 0x5200fc01f00a2 0x74c5a540518dbe)) (q (w 0x15742fe41498982 0x10bc76e890c885f 0x2462217c68b003e 0x1a7223ac9110ace) (w 0x11d224fc6e70c2e 0x7c7ce842f1dba 0x43409a442f8d16 0x12e623a890c821b))))) (q (q (q (q (w 0x3c449082e11265 0x35b469e8d3b1026 0x223443484b303a6 0xf0400586350806) (w 0x8fc54c85b10b66 0x184c4dc88db062a 0x246c49c86e70b2a 0x184449f86a100ea)) (q (w 0xb86296850d1df6 0x134c23d87e5094d 0x2c31a8403111a 0x184c4dc85b10b66) (w 0x1b9c29682e10ace 0x282c5408d1885c3 0x223423d85f5042a 0x23fc17985b30c6a))) (q (q (w 0x222449b86131372 0x54c25c86e705c2 0x232400f842f0a5a 0x10bc29681530972) (w 0x90a170c68b003e 0x2cfa121c99b0c66 0x2a5c4ac42f3847e 0x4fc19b8a1311de)) (q (w 0x1a84765823f062a 0x3b6425c442f8fa6 0x15741708dff02a6 0x54e004868b003e) (w 0x13bc170c24b06b5 0xd24659900308f7 0x2212253c0090d16 0xe2c50944d3949e)))) (q (q (q (w 0x2c6a281cde3027e 0x10944a245518716 0xd842944557883e 0x15b60e9864a8abf) (w 0x18542b8c6ab0485 0x29042e7830b1336 0x1574233457f8012 0x54c2dcc9170752)) (q (w 0x237c0e345c9803e 0x78c0a68183172a 0x1cfc418414d8012 0x71e7a085030f16) (w 0x115c350882f1d96 0x241418a8953125a 0x167c69881e30f96 0x254c00f89170b76))) (q (q (w 0x140e2b08569125a 0x173e25a89cd12b1 0x173c22b81c70f9d 0xc54350882f1d96) (w 0x174e004903a838f 0x5344b683b5001d 0xa146fc400f8012 0x2154426870d131e)) (q (w 0x1a844968953001e 0x61c717400f862a 0x234440e8ca1037a 0xc2c0a6800f0916) (w 0x3e3508ecb03c6 0x311c31a84cf1539 0x74c438800f1922 0x3e4968953038e)))))))) (q (q (q (q (q (q (q (w 0x3484049807f10bd 0x69a0e3c00903c6 0x41c0c18b950b36 0x1f2a2fec00903c6) (w 0x3f9a302c30b03c6 0x3ef2307c8711a6a 0x24120fcc3a503f2 0x24f400786058c0a)) (q (w 0xc2c281895b129e 0x15a400f89170aba 0x253c4ad85670ac2 0xf3472482ba801f) (w 0x8e4482868f16c2 0x261c09f85511426 0x59439c8737146e 0x6f403a803f1e82))) (q (q (w 0x24b422b84e11bda 0x167c0a681e312a6 0x245c2ae85950b76 0x24f42b08569003e) (w 0xf0450e45038ace 0x2a643e9842f148e 0x1a8411f82f31d96 0x1545b0442f862a)) (q (w 0x133c04d82f680ab 0x21c217bc00903c6 0x15464882f70ada 0x18442178905079a) (w 0x13844968953007e 0x10be6f68ca103c6 0x41c0a68c471995 0x140c6f6842f037a)))) (q (q (q (w 0x15842b3893d001e 0x223c2e4895b0ad2 0x15744a7801f122e 0x119469a400f82a6) (w 0x16ac5aa410780be 0x379c681414d8b4e 0x1b8a0a9c52b09c2 0x1034328442f8eae)) (q (w 0x1bac1858b028a07 0x245f7456d8012 0x16ee37585d28b4f 0x3c00f85c9922e) (w 0x256a007c00f1d9e 0x3f22dcc01f0b72 0x16e42b3893d09c2 0x5642ae850d129e))) (q (q (w 0x1bac0ff40fd801e 0x7c48b80fd0a66 0x3e7425c40fd801e 0x25a429a855d1cf2) (w 0x29400f800f01fa 0x3e2ae800f01fa 0x3284049807f1709 0xc240f180b10396)) (q (w 0x32842fe81bc803f 0xc2bc40a5838e 0xc2c2bf86150c66 0x146a001c3d71482) (w 0x29c46f140fd83c6 0x16342bd800a83ff 0x24847da8ff88613 0x1dbc644898d1a5e))))) (q (q (q (q (w 0x7fc1c1838b0ee6 0x6fc14745798d42 0x3244689852100fe 0x2443889bb03c6) (w 0x34d42608b56837f 0x2ac052428f90e2 0x7c0058bb30af6 0x2922bfc1e31922)) (q (w 0x2922dcc58d05ee 0x18dc11385f509fe 0x48412b85210c2a 0x26ec4c58e710132) (w 0x16e4648857f076a 0x78c185800f051e 0x15ec05244ff8012 0x26467a82570016))) (q (q (w 0x21c42dc857f1376 0x78c18584ff03a6 0x87c47b40a58012 0x148468981210032) (w 0x78c648801f0576 0x22f423b8994803f 0x7c23681071a5e 0x24b42bc828f076a)) (q (w 0x1c3c41087570ee6 0xe2c3b780a5127a 0x1a840ff83831d96 0xfaa00fc953001e) (w 0xaf2083c1e30616 0x133c31e8f0b04ea 0x26467a81bf08ca 0x41c1e789bb1ce2)))) (q (q (q (w 0x151c00f81d310e2 0xdf40f1830b014a 0x223c4a786a103fe 0x2407e895b001e) (w 0x2962dc857e803f 0x41e1c1838b0edd 0x2bcc55284bb1a61 0x3b2c41786f5020e)) (q (w 0x254c00786a1062a 0x33d441441bf925a 0x26ec43d8099043f 0x21c42dc80a511be) (w 0x3ac49e81bf03a6 0x7c07480f501e2 0x256c185894f111e 0x181400481e301fa))) (q (q (w 0x3ed44ec80e0803f 0x12ec32040a59012 0x39742e586930582 0x204c56e892b07c2) (w 0x1d044c389af0f5e 0xef40ea87370e7e 0x203c25d85ca81c3 0x2b9c49087af1a62)) (q (w 0xef40ea8e2107c2 0x12ec22a8e0a81fb 0x172c34988710b32 0x24b44a98eb10b8a) (w 0x32546b042578012 0x1ec43b489af1cba 0xdfc12b8813100e 0x3c407580fd070a)))))) (q (q (q (q (q (w 0x163c52c806101d2 0x3c07087a512b6 0xc540ea892d12a6 0x171424785ca84eb) (w 0x1d044c787af1026 0x245a15dc7390e7e 0x18213ac94f04ea 0x254c00780e114b2)) (q (w 0x256c07a81d5125a 0x245c13a893d1d4a 0x296430d4061929e 0x16642cf8f1c84eb) (w 0x2a941df83b90e12 0x1a8453f884715e6 0x9d44ad838715c2 0x24b44a9800f051e))) (q (q (w 0x144422442bd83aa 0x202c3a087c319e6 0x34d475884c11026 0x24b4286827510e2) (w 0x9d62c78cdf120a 0x734438857b0c35 0x2a942cc84bb0982 0x1bb41c386a115e6)) (q (w 0x3c4075827512b6 0x75400782bd01d2 0x184482894f122e 0x22f42048638839b) (w 0x3434414805f0136 0x1bc40f088bf10ee 0x3a94147895b02aa 0x73449e854701ea)))) (q (q (q (w 0x253c48b81d5001e 0x7c03089050d1e 0x3fe430e401f911e 0x263c40985510d6a) (w 0x167c39c8741146e 0x1d443281650b32 0x2461240618d42 0x9d635f8904839b)) (q (w 0x154648858d05ed 0x5541e688d1037a 0x78c2708ac3117e 0x49c091824880ab) (w 0x254c4828275062a 0x2412124c88f125a 0x3c0ff827580aa 0x854377428f8d42))) (q (q (w 0xc541f583371376 0x2418781e3120a 0x263c35a862d00aa 0xdf4350800f146e) (w 0xbcc12442bd851e 0x223c4968953120a 0xe0c15e879100aa 0x21c4187828f06fa)) (q (w 0x24b40f1806103a6 0x253c00f821112b6 0x18648b800f111e 0x9262e584b51239) (w 0x1cfc3a087af1026 0x1d4147c86502ca 0x24b44a9800f057b 0x253c447806103aa))))) (q (q (q (q (w 0x3c40df4061803e 0x245c3cd895b01d6 0x12a429441bf8012 0x1634648800b0396) (w 0x202c1be803b10f6 0x138400785cb154a 0x24140aa8ac30d1e 0x130402a88708583)) (q (w 0x6fc48283cd0582 0x256c35081e301d2 0x15600489170f36 0x1d943ea82ef04cd) (w 0x18443c88795131e 0x23c411f82ab1d96 0x254c00786a1062a 0x245c3cd895b00ea))) (q (q (w 0x56c43882750012 0x253c48b805503a6 0x1ebc407825680ab 0x2dd4466838506fe) (w 0x254c18a80e101fa 0x17120dfc1d5125a 0xec3d5880b0492 0x163c0df89051586)) (q (w 0x7544968953001e 0x12d43d8891c8077 0x2b845528af3108e 0x256c0dfc3870d42) (w 0x24b44a9800f0076 0x3c4075805503aa 0x253c447806101d2 0x1ad44ad403b803e)))) (q (q (q (w 0x85410b8e7f0c3a 0x19c433484b51682 0x13d42a7837d0b96 0x27644c78a891026) (w 0x1d04204840b146e 0x2e8443288bd0e72 0x15603a80f5125a 0x245c52083a90399)) (q (w 0x1364205861c80c3 0x13e435a86930493 0x27644c7881309ea 0x95e35087390e82) (w 0x13d427c82490d69 0xa62124c9d9131e 0x6940178185060a 0x35746a9802d0112))) (q (q (w 0x1194267809b0c6a 0x2a017c009061e 0x69634788bf0de2 0x14841f58e711375) (w 0x2c44090802f1922 0x8141c5837d04ae 0x21c4187806112b6 0x151c02a81cf03a6)) (q (w 0x253c00f892d001e 0x223c01d893d01ea 0xaf202ac009122e 0x75407a892d12a6) (w 0xec49e8055001e 0x7e00f894f111e 0x19fc1b0832b0a3d 0x284461c8d0d0cea))))))) (q (q (q (q (q (q (w 0x241d486330192 0x1563368ed48077 0x13e4083840d085d 0x1cdc51b89d90592) (w 0x1a8407a81ff0e72 0x103452f850280c3 0x13e420683f684af 0x1e2c1648a4d0ee6)) (q (w 0x32aa13ac0f50f06 0x1ba45b0868700a6 0x2414c40538396 0xa6600489ba8397) (w 0xd0a155c0091581 0x2460042bd8012 0xb260048c648583 0x1182177c00918e1))) (q (q (w 0x2461142f38012 0xcae0048d10860b 0x400a19bc0091cbd 0x2458943438012) (w 0xdfe00486c486c3 0x382a1c2c0090735 0x24615439b8012 0x10be004865687ef)) (q (w 0x3221e5c0090795 0x2416840c98012 0xd36004834c85a3 0x166a22ac0091139) (w 0x240be44618012 0x119600488e882fb 0xa0a247c009106d 0x2436e42838012)))) (q (q (q (w 0x976004825c8953 0x124a072c00901c9 0x2422d44938012 0x133600484cc88b7) (w 0x6e2135c00904d5 0x243e841b98012 0x136651382668013 0x10ba27fc5c9003d)) (q (w 0x2c5449e45038b5a 0x241435081fe8a23 0x534282815301d2 0x138427f8387001e) (w 0x144400f85830a56 0x16240ce8050829b 0x7c2c484e680a3 0x223c007814c803f))) (q (q (w 0x7e00f895b09fe 0x5361898a1f16b9 0x17d40408d910831 0xd0c18082270502) (w 0x18cc30a84b107a6 0x14a43748a088103 0x54e0a184e90306 0x50c4f88ba70c11)) (q (w 0x3bfa0cec67b0cf2 0x118e4a980e908c6 0x5e40ba80ff0c11 0x267c304801281ff) (w 0x1212009c0ff027a 0x1ae41be83370c2a 0x1a841858a4d108a 0x25644e58692827b))))) (q (q (q (q (w 0x1304565896c82eb 0x20c0a988710b2a 0x118c4f8819d0c12 0x5d4297893d027a) (w 0x7c0c8895b0d42 0x130459c413d801e 0x54c438859502f3 0x27c40ce86090106)) (q (w 0x1ae442189ef08c6 0x4f41da83eb06fa 0x14bc49e830b03ea 0x6444ad86a102ea) (w 0x4a09ec00f003e 0x245c09e801f03ea 0x19d433f855e8027 0x18cc61c8c911052))) (q (q (w 0xea44558a590192 0x101425640c98dc2 0x1d9435c832f020e 0x1e544ec898f0492) (w 0x1efa09ec6110f22 0x102c3cf8cc100aa 0x1cc30886cd1a5e 0x11dc4c940558982)) (q (w 0x1cc26080551522 0xa0a02ac6a10c22 0xdf41d28af30b2a 0x76418780cd07d6) (w 0x1d34410805510e2 0xf0438987730e1e 0x3b2c09e8f3b076a 0x24b411f831511e2)))) (q (q (q (w 0x1a840ba815912a6 0x245c0fa851b12b6 0x21c41be8178833b 0x3244182800907d6) (w 0x14c19383290b2a 0x24141e689eb1ece 0x146c4ad86a1033a 0x245c0fa800f0286)) (q (w 0x7c297893d0026 0x3a4423686308013 0x76416585951922 0x1c3c3a6882100aa) (w 0xed41e087130ee6 0x3b2c0ba813d1e76 0x3244ad86a111e2 0x254c496800f0286))) (q (q (w 0x24f411f81f502b2 0x241400983151bba 0x245c00f8009028a 0x35ec27484548013) (w 0xa4400283748027 0x202002c3bd15ba 0x276400289050d1e 0x172c40988090ed2)) (q (w 0x14340208a59053e 0x24f40048953001e 0x20600f81430a5e 0x16541db81530c11) (w 0x26bc4f7896d08c6 0x20f4421868f02da 0x59c5708175120a 0x2044ad83870d42)))))) (q (q (q (q (q (w 0x564007850d03be 0x7c297893d0012 0x32442368cc88103 0x72c05781c50b2a) (w 0x13a40c48183098e 0x24bc16e82e5042a 0x1dc03e826704ca 0x24ac0b8887100be)) (q (w 0x203c42a84631d62 0x191c32489d90eca 0x1e443ca87970ed2 0xc541de8a790346) (w 0x254c0a181df047e 0x184400f800f125a 0x107c6e08c748193 0x2a4c4098809084a))) (q (q (w 0x130417581d71d62 0x24120a2c61100e6 0x21c400f80c906da 0x3260078953028a) (w 0x1dbc13380650959 0xee41ed82630f1a 0xa5c02486d3076a 0x1c344d789ef0f86)) (q (w 0x20f442187b10ec6 0x241407780f7108e 0x29cc0df8ae102ea 0x256c1c386a102ce) (w 0x18440a288710192 0x1434297893d0102 0x5644a9892d001e 0x9ca024c009003e)))) (q (q (q (w 0x12040c01f021e 0x204c404876913b2 0x10452c829f0b96 0x2a4482816712b6) (w 0x1434040893d03be 0x7c0ac8953001e 0x50c3478d7a8083 0x256c564890503be)) (q (w 0x7c519810f09c2 0x3a434780128103 0x50c0b38a73120a 0x32443881df12b6) (w 0x104040893d028a 0x254c007850d0092 0x26004801f02b2 0x10621180cd125d))) (q (q (w 0x3672004c009129d 0x3f842d58e3b1dfe 0x7c29981f7023e 0x18c05240098012) (w 0x1d044ec800502ca 0x172c40988090ed2 0x9d2002c1d507c6 0x7e07a86e30e56)) (q (w 0x7c7658757020d 0x14a00fc3830d42 0x1e14133404982aa 0x10947ac40538476) (w 0x13d466785c309b6 0x1d044ec87c51026 0x59420587390e7a 0x18e12b8075117a))))) (q (q (q (q (w 0x13d421c866d1a09 0x1cdc25a89d914ae 0x59403184330e72 0x2ba2031c075117a) (w 0x10942cc83fd0c3a 0x302466785c10816 0x206350817504ae 0x175a052cbf909f1)) (q (w 0x2a63868769047e 0x7fc46b815b17b5 0xc5435087a5077a 0x207c30340c9870e) (w 0x336054823f0fce 0x129208fc35911f5 0x3ec20a3c2f3028e 0x54e52a8c1517aa))) (q (q (w 0xef41c3825b116d 0x54e0f5815282db 0x10e4121848b04d9 0x29643958a4d05ea) (w 0xcd439c878b0556 0x224c07a837d1512 0x11436c852d121a 0x1a2c46489130c2e)) (q (w 0x18b479e4045862a 0x211421886b508da 0x12b45058a4d042a 0x1cac3ba801904ea) (w 0xe0c1c58107003e 0x243407a820500c2 0x5d476589131212 0x311c457401f8d42)))) (q (q (q (w 0x14b45ee900b1a1e 0x311c6eb8d3680c3 0x246400f806101ca 0x1a2c4648617008a) (w 0x17d46c88730803f 0xc0431b82270502 0x2e4c2538045851a 0x232430b801f11ea)) (q (w 0x232443f89110d16 0x24007868b1d9e 0x9e42f28280803f 0x3963f3843880c3) (w 0x406680a90c8e 0x2cac09386110692 0x2a611f831500ea 0x2e4a066cedb0011))) (q (q (w 0x62600481798c26 0x1b4a0cac1951125 0x2042de8d4d059a 0x9243e08809109a) (w 0x8140ba83830716 0x218c0ca89190d42 0x2a403188f503a6 0x3c0c4890d01ea)) (q (w 0x184443f89131212 0x7e00480cd003e 0x7c040cecf1221 0x342a00fc009019a) (w 0x24e41de80fd00d6 0x2a61a4800103aa 0x1ce44048a4d19a9 0x2a44bf8a890f16))))))))) (q (q (q (q (q (q (q (q (w 0x3f2054c31503aa 0x2a407a80f11272 0x2a61a48001062a 0x2ca414889151e5d) (w 0x3d41de80e1000a 0x40ea893f12ae 0xdf444983870692 0x55423d40058152)) (q (w 0x241c054c0450686 0x9fa066c6130d16 0x2bcc0aa84bb1a5e 0x246c47d86a1154a) (w 0x334752838714fe 0x143400281f1129a 0x3360ea81790d16 0x84c070cb15157d))) (q (q (w 0x1a2c0bc80cd126e 0x132478d40cd9d9e 0xbd412183470cca 0x18cc1be82ab0216) (w 0x224452c86d91126 0x2224309850d02ce 0x21f207ec8851d9e 0x3340bc80fd0152)) (q (w 0x2052054c6130d16 0xfec1ff8af30d9a 0x6fc3508a7f15c2 0xa3a066c3870c22) (w 0x24fc07a807503aa 0x10ec0ea80cd1262 0x2a4286800503e2 0x399432d400582f2)))) (q (q (q (w 0x2c39c864d0cd6 0xaac2c8857d1512 0x224c319804706fa 0x3b3c49b86130db2) (w 0x1449b877d01c2 0x160548ecf02f2 0x16c40e083070709 0x197c18384ee808f)) (q (w 0x26c2678d530c9e 0x22fc023800b0c6a 0x2244564871d02aa 0x51442b81e10876) (w 0x222c4448179110a 0x3b3c30980a9000a 0x7c004800f0d16 0x22bc4858d36800b))) (q (q (w 0x50c4b4853509c2 0x18c40ec8e90803f 0x1d44413846d00aa 0x1dcc3ba85951a6e) (w 0x3cec1da83c10596 0x3b2c0ba813d03be 0x3bc448c86a111e2 0x14d418a823f0c26)) (q (w 0x68448981591102 0x25a400f890d0286 0x7c70888f4803f 0x242c008401f92d2) (w 0x1a2c27082b3094a 0x462e381430a6a 0x1561b486671531 0x148c29285950836))))) (q (q (q (q (w 0x2ef2054c23f062a 0x21cc054801309aa 0x51430889d903be 0x3cec49f89570f22) (w 0x2182054c3bd1592 0x5140e780e90026 0x241c47d80cd14e6 0x3bc428680a903e2)) (q (w 0xf6429a868b0c26 0x38440088143003e 0x4e4b480808023 0x5b47088ecf11fd) (w 0x44009843d157e 0x3c00480050342 0x260c281ca800b 0x3daa007c09f0ca5))) (q (q (w 0x1d043b18161065e 0x74c307401180ea 0x190c244401390e2 0x3d044d2401f8142) (w 0x2066d1900508ae 0x3582050c211122d 0x337400e860113da 0x1a8418a8353198e)) (q (w 0x1e8a00ecd4d131e 0x1d41e288771166 0x2a60b0813f00be 0x24bc4df80ad0011) (w 0x2c40338d1f20aa 0x118455a40098992 0x71c1f5882920aa 0x142c2048b33002e)))) (q (q (q (w 0x2a407480090612 0xc3c00e89051586 0x25644388645076a 0x35b41638d4d12da) (w 0x201c42981e3073a 0x1d04386898f0f8a 0x1fbc4c08ad10ed2 0x15142c287f30fd6)) (q (w 0x254c49685b70b3a 0x256c350888f122e 0x2a600289470142 0x28dc4cb8aeb1bc5) (w 0x2b60b087390e6e 0x33622c84c518b9 0x2a84375878f18b9 0x3864478005128e))) (q (q (w 0x28c55a820711f1 0x3842658ca51052 0x108469a80ad01d2 0x251c4478aa10616) (w 0x1bac2c180cd000a 0x28c26880e08147 0x169c48240a38b06 0x2a44a789c30146)) (q (w 0x25946b640a3922e 0xc2c57540a999e6 0x1254799897f0dd6 0x1e5c3c5894f1386) (w 0x254c4828d4b11d6 0x12c44780f5122e 0x396a056c005128e 0x251c025888f01ea)))))) (q (q (q (q (q (w 0x15bc4b740e1800a 0x1cdc4ec898109ea 0x1bac45c8b110e72 0xf34070894f1386) (w 0x24f407a84d7015a 0x1448b89470146 0xb041f540a3911e 0xc2c1ad824b03c6)) (q (w 0x24141e68121015b 0x245c44780a30256 0x1372070c005128e 0x26043e28813073a) (w 0x1cf43a08a37131e 0x3f630887390e6e 0x104c41482f7125d 0x62c0e5410b8612))) (q (q (w 0x61c0fc81c3015e 0x2b0c00483090216 0x4c322830f03da 0x2844ad859d08be) (w 0x48421080e10c22 0x28c0958905079a 0x151448b8947111e 0x28aa009c0050b6e)) (q (w 0x31a050c6eb03fa 0x3340508ca5013e 0x253c4e186eb0b06 0x24141e681210026) (w 0x251c44780a30256 0x2c3a009c917000a 0x12c44780f50ace 0x31e00289470842)))) (q (q (q (w 0x3f84050896b0bc1 0x253c4e186eb0fc6 0x24141e68121018e 0x251c44780a30256) (w 0x4c2a1893d122e 0xf4c1704013800a 0x18545cf805720aa 0x360c4828f750b1e)) (q (w 0x2e4202bc95b128e 0x351c7a0806b04b2 0x368c2b484570102 0x1a842ce8d2b0b9e) (w 0x34d2040c38703aa 0x1c6a050c05f0e36 0x141c04040a3914a 0x254c4968057018f))) (q (q (w 0x4c4a781d50a8a 0x144a38421111e 0x115c7a0886480af 0x1fca070c4bb08e2) (w 0x4940708ad505be 0x16746d18979152a 0x184420e84210096 0x24b4070c1d500ea)) (q (w 0x14009894712a6 0x42e02b894f111e 0x42c4a7895315fd 0x24b402b888f0026) (w 0x42e2ce894680af 0x4f66528da51051 0x33409e809f0361 0x3dd436f858103ca))))) (q (q (q (q (w 0x27e02b800512b6 0x2414066c12b19c5 0x27c4478005128e 0xa843ba413d8026) (w 0xa5c66983e7124e 0x26bc3d78ae10d6e 0x1ce439b873f131e 0xbe20b3c6a1028b)) (q (w 0x2ad443d86af056e 0xf4c6fe416d91f2 0x29fc49389c48313 0x6241b0829b1ede) (w 0x115c236816d1052 0x4a46a3893d0df6 0x3a407a80eb0242 0x24b40b281631722))) (q (q (w 0x1acc44783d712a6 0x4f402b81e5070e 0x27c00986a10b2a 0x144a385a30b42) (w 0x24b435085a3028a 0xe1c002894712a6 0xd820a2c013013e 0x62e06b80b920aa)) (q (w 0x17c69a827b09a2 0x1654447813d028a 0x5fa09ec05703ca 0x28dc4c780eb19ba) (w 0x32ec3c88bd1058a 0x4ac71983bd1a8a 0x5fe3508387062a 0x28dc4c08eaf0669)))) (q (q (q (w 0x6560b087390e6e 0x24f4561816d0145 0xf5c44780e901ea 0x220c3ba419d8026) (w 0x1ebc09f8927054e 0x28dc38187cd135e 0xb9c39c87370e7e 0x17620d0c38702c2)) (q (w 0x2c412e907f0a86 0x35c5cb8095114a 0x6840908095870a 0x168c0bf8905033a) (w 0x251c4a9892d0b42 0x165404f86b3000a 0xc3402b84d103ca 0x223c09e81d110e2))) (q (q (w 0x9ec0c541a38026 0x68c0bf805f120a 0x74443884d10b42 0x251c4a981e5027a) (w 0x15c009888f000a 0x1ada09ec595013e 0x62e3508ae11df2 0xf5c4e48c930709)) (q (w 0x20a404b80888347 0x3c8406a80b10156 0x5b40d18307172e 0x3a407a893d0b06) (w 0x7942ca86b307ae 0x5140e8887109a2 0x2a84482805700ea 0x223c009809f027a))))))) (q (q (q (q (q (q (w 0x20a204bc005128e 0x69c0188187031e 0x3f8401680891e42 0x2e5c04c80b103f6) (w 0xe14167802d860e 0x241404b81a10242 0x74443884d11542 0x24b42d181e5028a)) (q (w 0x15c002894712a6 0x223c03a8595013e 0x83204bc013027a 0x1c0c3e687af1ade) (w 0x59439c873f146e 0x12447dd413d870e 0x1c7c6a680bf018a 0xba43d387ad135e))) (q (q (w 0xee41df8773118a 0x329205fc6a1016e 0x2fc438819d002e 0x1dcc14d89c9011e) (w 0x24f437d87170b06 0x3d407880eb0de6 0xefc1dc813d01d2 0x254c4968da3016e)) (q (w 0x7941c386b307ae 0x189c48286a100ae 0x4c447809f012e 0x9ea00bc005128e) (w 0x23e0a59055114a 0x105204ac1e50129 0x1f34472833b054e 0x2fe1c38a37131e)))) (q (q (q (w 0x2fa062c7eb12b9 0x24f426b80c501d2 0x22940dd8ac3034e 0x3f8404d8df501a6) (w 0x23c04a85af194a 0x74443884d1061a 0x1a843138905002e 0x27c4478005128e)) (q (w 0x15c0f280970026 0x1f0c2078b32802f 0x3dbc57c87ab0c5e 0x1bec3de8cf914ce) (w 0x3d407880eb1e82 0x2dc1df83b9027a 0x25635083871b46 0x154423c904d0195))) (q (q (w 0x28dc38187cd135e 0x32e1c387390e6e 0xb626881e50059 0xd6c652869b04a9) (w 0xb3c0168343070a 0x582069c4d103ca 0x160c49e40cb8196 0x32c07480f5034e)) (q (w 0x24c6a981cb030a 0x4840a89055005a 0x74443884d101a6 0x189c48281e5012a) (w 0x144a38953125a 0x25c04f8057111e 0xe1200bc013002e 0x1c6c06b808f0b52))))) (q (q (q (q (w 0x144a38627120a 0x17c04b8013013e 0x5c69a84d100ea 0x1cd2009c057111e) (w 0x165c7804017870e 0x10a44c088131e82 0x25e439b874110b2 0x15340c0402d82c6)) (q (w 0x1d1c37d84df01c6 0x245a02bc28b0ee6 0xe0028f750006 0x23e0028707128d) (w 0x4c04783f71209 0x23e00289470b3a 0xe4a04bc25506b5 0xa04fc315047e))) (q (q (w 0x23e48b895b011e 0x27b2065c1c72011 0xce407d8f390bee 0x1f3c153872d0f3a) (w 0x35344ac8e8d08ae 0x1f1442986b712da 0x1fbc568870d131e 0x10842c287f30fd6)) (q (w 0x4c0ac8953125a 0x1a8400289470b3a 0x32c43884c1062a 0x13b42ae85610ad2) (w 0x50448290090032 0x4c0f4810f02e2 0x20f44c085848197 0x251c2ce80cb0d72)))) (q (q (q (w 0x25ea065c6a1000a 0x2e5428481a7074a 0x2642069c18309ca 0x21c426080d30aba) (w 0x43c06586090106 0x144a3859d03d2 0x3fa065c0130d42 0x24f429f88cb072a)) (q (w 0x144a381e90196 0x23c48b85b70026 0x1adc1ce847c8197 0x35e41e8783100e) (w 0x2412071c0050215 0x43c0b881410e0e 0x251c009908f127a 0x38c00981e9000a))) (q (q (w 0x18444fc8dd281ff 0x8dc43884c10842 0xf34561835b0082 0x1c1c48281410217) (w 0x4c847893d021e 0x251c07180ff00be 0x245c04780cb000a 0xfcc17882ee811f)) (q (w 0x18240b840cb87de 0x245c0c8895a81c7 0x20c06940ff8026 0x24f408781710c12) (w 0x4c0f4855d0ace 0xcd407c887081a7 0x1c3440785c10982 0x1a8435c8847108a)))))) (q (q (q (q (q (w 0x144a383150b3a 0x4c07f80d303d2 0x3e648b808f0242 0x3e448283cd0159) (w 0x2b60478121122e 0x15207cc5590735 0xc542108611047e 0x18442d28dd280ab)) (q (w 0x3fe26080730842 0x15476583c101ad 0x1a842ce83150b4a 0x251c0f4851b12b6) (w 0x2a520a2c013000a 0x256a0c0c4210c22 0x42a0c8c91707ee 0x7d4087817100be))) (q (q (w 0x6442ce8567127a 0x2b448b8145120a 0x251c009808f0242 0x18444fc410b800a) (w 0xed41ad8237033b 0x1ae441e89af12da 0x16740c886a10216 0x144a381210026)) (q (w 0x23c0568145120a 0x1674383408f922e 0x42e2ce80fe815b 0x5161638a970471) (w 0x34a0c8c2990505 0xa7c234855d036a 0x203c49e810f10f6 0xfac1da896d10a6)))) (q (q (q (w 0x245c185801303d2 0x256c2ce808f06fa 0x144a388cb0006 0xc2c1e690428007) (w 0x245c0098003120a 0x21c2001c08f06fa 0x7a45ca80410216 0x34e465893d021e)) (q (w 0xc3c67a8099066d 0x34c184810b10e2 0x24f40f480ad0242 0xdf448b80131196) (w 0xc0028947011e 0xc3c06d83048007 0xf340a0835b07d6 0x4c001890503ea))) (q (q (w 0xe047837d122e 0x23e0eb8ae50d31 0x1efc1988e070891 0xef421089750f06) (w 0x102430a803d042a 0xb4c25984e30a12 0x20c07c80b90e36 0x23c438830d0736)) (q (w 0x12c1de859d02b2 0x2994097812d0242 0x256c7ba810f0b1e 0x144a385b703be) (w 0x201a041c0130006 0x1c6c438869912ea 0xdf45ca887b0c12 0x163c1de859d0106))))) (q (q (q (q (w 0x77c4ad8f75021e 0x4c0018005128e 0x140018947140a 0xccc09780228107) (w 0x13ac3868a65176e 0x20c1c38e5910aa 0xc0098159062a 0x44a011c005128e)) (q (w 0x2b0c07140838206 0x24f4087814103be 0x251c00184210802 0x4c0118905000a) (w 0x1cc2608180811f 0x1a644f38bc8815b 0x1f603e8afa8173 0x87a069cd230611))) (q (q (w 0x2ad44e483071bea 0x3cb206dc013021e 0x163c1cd40e387a6 0xf5c06980da81f3) (w 0x61450040d38006 0x24bc1a181cb0156 0x3e406980930132 0x43c561807d01c6)) (q (w 0x5042108401127a 0x4c05c887103be 0x251c01189050b3a 0xc04785b7000a) (w 0x2b60eb80ac8157 0x1f41a683d30ab1 0x2e540d4818501f2 0x43c2c7814103be)))) (q (q (q (w 0x256c05688711eea 0x23c055837d070e 0x167400185b70026 0x8c4828005128e) (w 0x253c2b689168007 0x7c14140238006 0x1ac449e401f831e 0x2ad42e685d8811f)) (q (w 0x14e40618035194a 0x43c55d858303ee 0x27446708608806b 0x253c29c80352012) (w 0x24b404780130006 0x4c0ac894712a6 0x8e4828023000a 0xd6c1a183010569))) (q (q (w 0x77c0b88eff049e 0x8c0a080130046 0xae41a140358026 0x19e4341827106be) (w 0x77c0c18eff01ce 0x182409d832900f6 0x8e0098023006a 0x4a01acf351f6d)) (q (w 0x1ee001894f091e 0x32c42798ad517c9 0x23e21084d70d5a 0x254c49686b10b91) (w 0xc4a7801302b2 0x251c03d893d120a 0x2d404b40ab800a 0x5040c485af177e)))))))) (q (q (q (w 0x2ac001894f03ee 0x359a04bc0230026 0x263c24d8ad50c3a 0xf7c3d387a91302) (w 0xd8414d8097076a 0x7dc24585af0312 0xe1c350892d05d6 0x245c00289470096)) (q (w 0x504001894f0b4e 0x4c011807b127a 0x404472840978156 0x1efc01f88e51302) (w 0x2abc225892f0f82 0x132c31a801f0812 0x7dc1a488411052 0x135c01186110842))) (q (q (w 0x144a3804b070e 0xc4a785a7122e 0x4c54f80ab0282 0xa5c24c8d66803f) (w 0x25d44c7849b15aa 0x1e9c3d48981135e 0xed41a183df0536 0x2d602583870d42)) (q (w 0x365c35182171331 0x2b443b1898f10a6 0x257423687f30fd6 0x135c4968595194a) (w 0x24f402583870d42 0x251c011861100f6 0x253c2d38917000a 0x5cc0ab0006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,16643792949),(2,1761333),(3,123155570753623),(4,5030626903733235858210339293380753),(5,14631420108),(6,1121514516997365801),(7,123709353992340),(8,1072087508343190792585030606870),(9,16644243509),(10,9445872500154838974504),(11,382498151756727243014353298984300678742036),(13,31434654160417995079458821),(14,2556488436820567262241916835994623234794337897239158136854),(15,614085362986032466683912167432),(16,693328631907169929454030012421),(17,16643432488),(20,129659803073003585993244677),(21,16979255381),(22,144295842370688724872753990872677732229128),(23,61964569545226898168225833),(25,68312610833964348786253865),(26,20771337599840442171142082630437232644),(27,9187446939737511731252),(28,124807321936022),(29,9445872512798954283201),(30,8560081975006121230376),(32,9150274193776230678673),(33,812120100794304765849470410770),(34,127557577318440),(35,986406528176275601),(36,8191322747112812445737),(37,8322211925),(38,104465886683271),(40,139103322169384),(41,115465624975076529684160520),(42,3468379733113528819753),(43,38091568489031676616535956713067155329873302568964),(44,9076694405056833142919),(45,127556503576628),(48,8560109002102114910248),(49,17614380554937091141158196512462938132),(51,936843840987472014),(52,18135842833758628912242693),(55,2150145887743171673261244556714005),(60,79723788034088),(61,16644743221),(62,1116976830026489993),(63,79723788017704),(64,2535563673064559235049166058463257),(65,117108257235078),(67,648593671881523241),(68,684622468900487209),(69,83572548509737),(70,14362550358),(71,144297005404620223210159556353617601642502),(74,170158797638175306126770294262592899850248),(75,136353333813265),(78,139100167544884),(79,31435281358731398047146006),(80,1117012557039869961),(81,1117012564154392616),(82,31435465893739874455027720),(83,103366375022644),(84,436900842579345425),(85,16644489269),(86,3579091736497744060433),(90,3874393352391591836253293239509040),(91,4501428928088392564768),(92,136354407555089),(93,100615246479400),(94,8117387131685345607696),(95,1032479776197258502118721257492),(96,972861642219069573),(98,228704727523410),(99,20771337609743961931968758872925274137),(100,4381527900318714013723075902087193),(101,9445872482560639238184),(102,37782141889190203077427225),(103,37782510923156366763040785),(104,8228184702363708260488),(106,981899079788404872),(107,560806112347834887523251261998315533090857),(108,3468379734763266080800),(111,155037179535383),(112,2515281263460796789584633813868569),(113,554661821883496294699137900680),(114,130567899642501477490130950),(124,1139527815391248529),(126,382498152081285416497098978468537525674009),(127,3579091736497072971793),(128,90170222338100),(130,10000425012),(131,14610384314609596538926),(132,117107988783156),(134,9335174018563479871529),(136,100609676443681),(138,117108257234996),(139,10000310324),(141,14295408692),(142,4501500985682430394400),(143,1121512865716142134),(153,84023517550923424347643910),(154,9335174018562070585385),(155,8861357326922296045213981324539590061904697171988),(156,7969714099905477648424),(158,2535462150192945848896256265584648),(159,1387177408666705940),(162,37782510923150869070733353),(163,609131789255712106652380577924),(164,436900842579329041),(166,14094420458437811617843),(167,9445872513348977205289),(169,9445746395516713492633),(171,689133216293077137),(174,49183545378065376905500901325257498645),(179,5699666615675980186676639518130208),(180,138552828133500),(181,4990047221991278904733776944889896),(182,623988883263453547037623222325),(183,1000349247404609903721594560550),(186,67076719607887),(187,262472305868950137101928120336),(188,16711868629),(189,103366643712052),(190,8117504247270386958481),(191,20771337592412801197456448093398704144),(192,29319919505397765680398344),(196,8301967178909223223446),(197,7707625166437532506188656820109372),(198,2398346968101550194705),(200,8191223658023862059140),(201,15938549880221713530900),(202,26296350424611555318595592),(203,66801195282510481150058631),(205,139104932757556),(206,1860038328989327398),(210,7969961825924879138961),(213,1873545278305673241),(214,8458388794210214603648135489921109),(215,12913153249393488019533),(216,9445746394417000456352),(217,7010483408622471749767),(219,12684992564),(220,70124560519169264784408616),(222,9798992004),(228,103366039732276),(229,12483674284),(230,140750441906321),(248,7181353014),(253,1013406682913538184),(256,1720513058646966366),(257,12953264180),(260,140753059029157),(261,945823066162499755558559875088),(263,1139534415010627648),(264,16980287681),(265,139104933036072),(268,2535558721303479567159450054754309),(270,1315079681447624741),(272,3837314618985766264854),(273,97867541938228),(274,95118829854760),(276,968391028141760564),(277,11073388584),(278,11074052136),(279,100615448461398),(280,11611185204),(281,11074052148),(282,774709854475821097),(292,8458074326608199993859334662881300),(293,100617059360808),(294,96218475716648),(295,100616522227752),(297,136354408931537),(304,1012719580152844824450391343129),(308,1044925283235307560),(309,609136623999638260204197675048),(311,846774597487591476),(315,792724803009544232),(316,1044931881714614312),(318,1044926384022028328),(319,1000329907432677491013017133096),(320,1044931881580167208),(321,8191210147224979947652),(322,940872212109517221909569691701),(323,9335115478367206867108),(324,103365100077108),(328,53331616055328),(330,37783027477041820805316652),(331,210015110045743),(332,12953575596),(338,1932097572630437905),(341,16980091054),(342,12282388532),(343,3210116303933598277654),(344,12550823988),(349,695760084589329389408634708000),(350,12685000756),(353,3568538477255042852988783921808678113652244500),(355,1720443783642538031),(356,1153045212618424492),(360,12819341489),(363,12685107252),(364,138548733771828),(378,11879702568),(382,9445872504002122743953),(383,819690320177823768),(385,16980090932),(388,14832804046),(389,12953460776),(390,11879456808),(392,1387199398966370324),(395,25692072013785569656250385),(399,1002769214664167623753611198530),(400,103366375276596),(401,139098488995880),(402,12013690932),(405,1139540462862188716),(406,5192913390456902671064312612036649),(414,1107986123714625588),(415,9445854480808056922164),(416,103366039601204),(417,12819292332),(418,3210102786536572616711),(419,1008889889078911009),(422,12483698833),(427,968391031027605556),(429,104465886920854),(430,1540284404713332743),(432,8191178623127905370262),(433,13023869716791220813832),(435,97868145918004),(437,1396149423549374502),(439,126941712344346214680379418),(440,136903559659584),(441,990909030103818292),(443,1107986125392363572),(444,619045283134129908060538306600),(445,1121513415471693864),(447,140754468700334),(450,999899734134145169),(454,32038895677780574549164076),(455,136905708208168),(456,945823670625571699057339252780),(459,391858251249369095),(460,97866468073524),(462,114860939934234693262360653),(463,106114818875444),(464,12953559092),(465,31434469571377318393446417),(469,124807187562548),(470,1139508573870653492),(471,124805576818740),(473,1117010918040322100),(477,1013430326977044532),(483,140752589643984),(484,1396161518378606633),(485,106115691372596),(490,2695479),(500,9076766458802043297844),(504,981902930562629780),(510,32039670540121858879045636),(513,1153049061781774481),(514,1333122667058069511),(515,1139540462862303411),(520,136903694671912),(524,116561924366468),(531,14429610036),(533,1121500773102043188),(534,14362984647),(535,999917327058567313),(539,932349589020999830),(540,102762605791365006471888902),(542,139104932782233),(543,959349193935314996),(545,138555177050236),(552,1042443439169092310567747649540),(553,436896998315261972),(555,15053020595190753755202),(557,12483698728),(558,81373725884456),(559,563010433540956247),(562,2040001),(563,139102986403904),(565,117112150016204),(568,307041169708493863709477290050),(570,9298167925025503092800),(575,1153045214430617745),(576,116560514154520),(577,129755525840936),(582,13209409045029043445839),(583,15101239449),(585,609131789255725604258800877700),(587,14094852772111974023247),(589,1878068120661958733),(590,2535563673064042631638959589335065),(591,136903694753832),(592,140754200477736),(593,99135754568062822179479577),(594,9076770979996205965462),(596,10268082216),(597,9187451444438664134793),(599,136904298405928),(604,9298167936027263213632),(606,9297978736457355173913),(614,70124560519167615516966952),(617,9298113859840010592280),(620,402911936814869313761059798915892155318276),(629,436896998315532343),(631,1107986125325435030),(637,19647332181198188323217428),(638,8744716073670656098356),(641,1013428125940678801),(643,4612122917624860950560),(647,7708216962828134863759848115609620),(650,12282339380),(653,16980123808),(654,973058653721318497156032217154),(659,89464347867006408832720904),(664,657605269384101928),(677,841870561897551867150017929268),(680,11363757328498583478292),(682,11946467380),(683,262470491963666838499881066517),(685,490934144717930540),(696,77380587638368628798521519),(697,89464347776934416285474824),(698,9445872500154771898583),(699,53332153114689),(709,31435023104301719850483720),(722,1860038328989442089),(723,15101075639),(733,1843393),(740,16644841536),(743,549492487162028064),(744,3210102794234831904775),(746,1117009817857687604),(753,77379554494590914934702240),(755,58337386136381010359820311),(756,6936846554941240811728777253167113),(773,123159664861280),(775,614061784652414411177441099801),(778,1908776),(779,16712015912),(780,1860047125753815062),(782,4021795574921199894572),(785,210013902258241),(786,4612109404625277739030),(787,4612109404625479065625),(788,1724939137402552407),(789,31434469634434311320240136),(792,200118431744044),(799,10330568516987066195975),(812,227054990278678),(821,10330559522983360274449),(825,990910129816936500),(836,127557644689572),(840,2535563670948496279326200072478766),(841,193520556802127),(850,123159664394264),(854,12581147871118228906022),(856,262469585601321002307013746712),(861,16980385844),(862,1157564209300668468),(869,4612122919274396745760),(877,139104932864213),(884,1630351),(888,1108005919353659542),(890,1787965337157812228),(891,574472487149460182266731077652),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,8117526774614707970100),(897,15385147558008749203476),(898,309517049787042104611669819408),(901,391859902127546423),(902,3547445),(903,1751958533056086060),(904,1860038327513047078),(905,1769972931565568044),(906,3318029),(908,100615582687284),(909,119856499327016),(912,3547409),(914,14352044320389790793794),(921,8117414167029421744180),(927,3514649),(928,3547417),(929,3186971),(930,1139507474359001140),(932,139100503089204),(937,3350817),(938,54500498020118270004728277602044026898),(939,3252517),(940,1711436586065436741),(941,3350821),(945,3547433),(946,3481897),(948,3547447),(949,14499618272979467206722),(950,14794766178158820032578),(951,1783483730447679532),(952,14942340130748496445506),(953,1819512527466643500),(957,4501501007122907193382),(959,9335169517714041733273),(960,968391030155190324),(963,4612100396326377136148),(969,6896281736338511092681136326983686),(975,12101532540045590077457),(976,25389877416324768745963524),(978,4612100385330925314080),(984,3547457),(987,2535563673064337779544138807844889),(989,3318111),(993,3449161),(994,3481929),(995,3514697),(998,15385147566805177770004),(999,14610298737421724516418),(1001,11363757329598632009769),(1002,1711436584052023349),(1003,963850593599782998),(1004,262472305868950137102397882384),(1007,103366374359080),(1008,9298118361792853803060),(1012,2810153),(1014,188574633541694),(1016,3837314625583305908231),(1018,940872213290171893021227204652),(1019,8215069165220513699564082417418244),(1021,37783433282878050243330084),(1023,7748189985644835847037650700091454),(1025,1878034033922203674),(1031,3514721),(1032,51177427936563469212387987541813526534),(1036,3449191),(1037,3481959),(1045,1116993323170717828),(1046,1860053722890649650),(1049,8560266648430977515572),(1050,959346444350824488),(1052,129661205300309603727384597),(1055,37781330218940160975093792),(1060,529896369865665727575628357657),(1061,1153060608667197628),(1069,1112516665537757236),(1070,28412966809694823700963348),(1082,968391031631585332),(1084,1153045214430109791),(1085,986405429000274068),(1088,548888),(1089,14094753692918695297071),(1097,139104932757692),(1098,13208364209915493277737),(1100,3579060199205053571097),(1101,123709488275508),(1103,106390084249001693230407705),(1106,1116972981668618280),(1107,40878142403238241188206586426852376601),(1110,14027382918),(1111,1121518367436087446),(1112,7859236316688711581841),(1117,1153058408905498777),(1118,27808430103891370167140360),(1119,118211393020049),(1121,2072825),(1122,1000352270420319868178512683025),(1124,136905708019752),(1125,53332153114679),(1126,435607954788752551007933974169184330989574),(1127,31435650392705808942235656),(1130,968374537145409671),(1131,8458299659202765941071749430304821),(1132,968378385771675814),(1133,9298113876332685008950),(1134,2029326515486129856532),(1136,139099228020788),(1137,103367253191132154259890201),(1139,8117414157132810461236),(1144,37783433282871452972195881),(1145,4612122915424361177113),(1153,12618009843414642122777),(1162,123622995615119366364069913),(1170,7932820611758059298951),(1172,16979746868),(1173,210013231210558),(1175,136349240836228),(1196,210014908981327),(1198,188022797295698),(1199,10268876852),(1200,1139548160517644476),(1204,16711688345),(1206,210015110283326),(1209,14021056788617746849869),(1210,227055460081726),(1211,28412966809682178847457300),(1212,28412966809682178847457288),(1214,16980295766),(1216,3383639),(1217,2810185),(1218,3468379736411123925000),(1219,3383607),(1220,2547993),(1221,18740379584583234373206036),(1223,3416445),(1227,15237402456538739040278),(1228,945823065719922027822490066988),(1229,140754468946140),(1230,6247190149987231109247751772323846),(1231,1117010915356762244),(1232,1544786353395785750),(1233,84633883995295628587638792),(1235,1130524467246309524),(1237,127557644099636),(1238,1531274456680013844),(1239,3383679),(1242,1153060609405583580),(1244,16711688375),(1248,846766899831668787),(1250,37783433354935644885319712),(1255,391859901388996628),(1256,1013427024415604872),(1257,70427898945374173921443892),(1258,2941271),(1259,26297272815877679992971289),(1260,3416405),(1263,1139547607807819828),(1265,127558516842548),(1266,3137845),(1267,2892097),(1268,90169886793780),(1271,3449173),(1273,188574432346206),(1278,1992356458997280194564),(1281,117109934825524),(1282,436896996973273129),(1283,462804790350056342200316459122524237955092),(1286,115461898521152839534247998),(1289,262470492037476332793191841836),(1292,26297272838395678129823769),(1293,138546787024920),(1295,1107986125593690175),(1305,139102651064473),(1307,3416373),(1313,29319845709414273399390228),(1315,11363433067675876794373),(1316,37782510954681564624494617),(1322,123709488152729),(1323,3383655),(1330,3579060199205053571094),(1331,122113314174702018944639008),(1334,1121512867729408024),(1335,1715904446934171668),(1337,4612100396326712680468),(1338,37782326356633689086378022),(1340,1396151622304153638),(1341,959370085729984564),(1343,4612100385331395133472),(1349,10921215642752396894246),(1350,3449175),(1351,3137879),(1353,31435650392705809076453384),(1357,83572547723273),(1359,122060555886739),(1360,47832447131673),(1362,37783433305410893599178784),(1365,990910679573217332),(1366,1540284404713799750),(1368,75264709114053204440154264),(1370,986405427121127564),(1372,462801633109047799366691630839095225425926),(1375,138555176222816),(1377,14295687315),(1378,4501442454832206561312),(1379,2535563671855190409825249164050436),(1382,210022761750653),(1383,3121495),(1384,3514711),(1386,22951977047),(1387,1153058408099946548),(1388,17614096554156082120619024945135108102),(1391,1139533865390080096),(1392,208915598639164),(1399,4612100385331260874784),(1401,37783433305411993916112928),(1402,29319919527919614054105110),(1403,3579082729299831341076),(1406,28412966809694825110355993),(1411,1261090910939324424),(1412,15089999660526313381934),(1413,574472488588427835350440443989),(1414,10330424401798520537095),(1415,3579082729299831734292),(1418,4612100396326712680473),(1419,1261090910939324436),(1425,1711498158918287452),(1427,25994340335139282386731012),(1428,436899197338763296),(1430,32040039493021579400593414),(1431,1612349146718290007),(1433,1477228511097069593),(1437,1153060609405395137),(1443,8707709976289488437393),(1444,3210116312179935485972),(1447,102815344263220),(1448,8191223667918795579534),(1452,1044942876696543284),(1453,31434469634430462425440264),(1455,18740379517029239962648584),(1456,999917328870719671),(1458,3579060210200169848857),(1461,26297162157928486757777430),(1462,1013427026428895380),(1465,123314344747336099095494722),(1466,10330424401798990340103),(1467,32038895686787773938122796),(1468,29319845718424221567590425),(1470,1139535514053419196),(1471,123709286457428),(1472,1540284404713824326),(1476,1022632168037982294221770792998),(1477,114861382656092460143779884),(1478,1261030437799796758),(1481,136904768676053),(1484,29319919505397767626555414),(1485,31435023104301719850500104),(1486,1121517267924459716),(1488,1261030437799796756),(1489,32154218092820564943392167222132992806042644660230),(1491,945853788350218387),(1494,3579082717203525869585),(1495,136904768675993),(1496,136904298913945),(1498,117110941712436),(1500,135800693096500),(1501,15975159621249294188566),(1504,123709488275639),(1505,10367633169960086642720),(1507,89464532510094128935411720),(1509,26297272838396777641328665),(1511,9445854497302006898841),(1521,10920940892388331929625),(1522,32039855016569794759639046),(1524,15237506058023544078358),(1525,140754468921564),(1526,1139528367697231896),(1528,1153045212618424485),(1530,1153058410315129045),(1531,1544748417559986184),(1533,3910993503941745344556),(1535,1117010917370028164),(1538,8338919220998489505940),(1539,4095582550115855319084),(1540,12101532530699741241369),(1541,1927609368179474524),(1544,136904768684215),(1549,8597155632980245651604),(1555,1107986125592977431),(1559,16980287540),(1561,1139515171947372722),(1562,4501501007123108519977),(1565,1787965337627672585),(1571,122609976647877),(1572,54500498020118270004719266001252843526),(1573,3210102798083458146326),(1574,1765453937969848326),(1575,1139528367697559616),(1578,7969714099905478295606),(1579,9445746396616224137249),(1580,15053034108739421659202),(1587,17181909238),(1589,71947000835528008480213431446415867929),(1590,9335065929974743187604),(1593,1261043631469527057),(1594,126034427818946618084982790),(1595,972878135564640404),(1596,210015110414398),(1600,140754200363191),(1601,1396149973036507155),(1603,1585320401255964704),(1605,10805051408),(1608,136354408882380),(1616,136353871487108),(1618,136354543165644),(1619,210013029539887),(1624,12654934847413067112486),(1626,529902414494705247877689942041),(1627,1711436584052072507),(1628,1612345847780139015),(1632,31435465893740974772355080),(1634,25636462686),(1635,210013029621815),(1637,990910129817288852),(1638,1441255788969967648),(1639,12101532530699875459097),(1640,14094897806459651350560),(1641,1441220604597854240),(1644,12101532540045589946385),(1645,10920940888539839766533),(1646,114859316620756203868667949),(1649,4611978782643293782038),(1651,959382182504931380),(1653,4612122915424159850521),(1655,869294795519344656),(1656,1720442134375030846),(1657,1261061223655587857),(1660,14905446628855839596585),(1662,31435650401713008196976648),(1663,257511175503540295367743766536),(1664,208919893876828),(1669,19647332235236435579535368),(1676,1333095729023189017),(1679,7674638256168252850309),(1682,8191286718314249896081),(1685,4612122918174616682528),(1687,14942340134597927993410),(1688,14610298741271156064322),(1690,136349105725449),(1699,15089828501747556081668),(1702,210015110414430),(1703,99143871166979901547937796),(1705,936844940499099788),(1712,421967748591690496340042742049644080152580),(1713,3136315816840482070533),(1714,11806479192864682352657),(1715,14020088513050138124341),(1718,1585320401456799761),(1722,9335065929974743072916),(1729,436896996973273113),(1732,16711950549),(1733,1139547609419489463),(1739,10920940901734180749329),(1740,118757524643975),(1743,119861063303365),(1745,423386195876323335),(1746,139103120875733),(1756,16980582646),(1757,115465033783040500491018265),(1762,1261043631469543441),(1763,15237433991081509568534),(1764,1544791853369966630),(1783,1153060609606721729),(1787,188022327025683),(1790,8301967182757513920662),(1794,1121523864859762841),(1803,14942245541958624911366),(1807,3394592769463074103316),(1810,11806353092075787198481),(1811,1720443783441031223),(1817,11437373174605322559513),(1819,1013428677710028948),(1824,9335174025162765574357),(1829,139103792021668),(1830,1261037034399776773),(1832,188022327492630),(1835,188022998622275),(1838,1441187618577842208),(1841,1130525566757953671),(1843,71939277585323846295208070),(1846,15385147574503101579341),(1847,1153058408100192409),(1849,9076798003793396162695),(1853,77380439978843247753199768),(1856,732948758678933967724783665156),(1862,262470492037476332793527459884),(1863,9445854497302006997205),(1866,1153058409375506585),(1874,4612122914324849532953),(1876,1261089810957910024),(1877,14020088513049064284205),(1880,1585320401322909713),(1885,4021678473083544305710),(1887,14020088513049064382509),(1890,999917878961578119),(1891,2535563672762512274618840083185730),(1893,67073900716079),(1895,16711950551),(1899,136905708339393),(1906,1153058409375604949),(1907,262472003526792244406432153644),(1910,1022438075987951764),(1913,58488567378209363114481932416573603872),(1923,1134986279256858705),(1926,32038895664264827462000656),(1930,14647097636781151133702),(1937,67103352950413652806238343),(1943,123314344747334449559617602),(1946,14647106643980540108804),(1952,15089733919008555704326),(1954,1585320400853245984),(1956,116561924366485),(1957,869299194304921745),(1960,1711436585126027349),(1966,2150098845719631791806633023258628),(1967,257520847020840731086673985561),(1969,1153045214564941969),(1975,1819512527936544812),(1978,139104865665236),(1981,14942159951025246642182),(1984,12102005421854888894481),(1987,824242854582845526),(1989,1012738318503120915942388940804),(1991,16711868569),(1994,1720442135247331383),(1996,1711473419906539573),(2000,124826092322162294569361431),(2001,1711436585125814331),(2003,9076667379610442629270),(2006,11363487112520941248532),(2010,13023815693936053395461),(2011,119688268305299409180672066),(2017,1010196854899879905402200621122),(2018,12101532534548031938567),(2020,8818336396435833102476),(2021,200118431744061),(2023,1139528367697477686),(2025,136903425753172),(2032,136354543149262),(2037,7231862348606625349765),(2039,14905446628856040955950),(2044,1585335794821341216),(2050,436896997912608790),(2052,136349710737540),(2054,16711950552),(2056,3136189716049103593478),(2059,869294794445946934),(2066,1008906931979452512),(2067,15089819494548301324294),(2071,7969952822022145548340),(2074,8191327264458080379030),(2075,16711950489),(2082,479138343962291101425352928635105040498720),(2084,114859759342613973703311405),(2090,136351724003460),(2119,4612122915425703395350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d40398097003d 0x2ac2d3891705d6 0x144a38003129e 0x24f405c892d12a6) (w 0x99a00fc02300f6 0x1d8c14d83df1eba 0x3bc07b83610f62 0x2b845398189108e)) (q (w 0x2e400f855d1fc2 0x24f402583870282 0x24b403982eb00f6 0x7dc002894712a6) (w 0xc4a785a7122e 0x8c30880130156 0x2b0c03e89d0803f 0x253c00980ab0282))) (q (q (w 0xc1c0fd407b8006 0x2a7c1c2807d0132 0x124438240978282 0x102427984470d9e) (w 0x12244ec87c510a6 0x18d43f587ef15a2 0x1654652895d0136 0x1ec49e84d7012e)) (q (w 0x256c3508953125a 0x4c05581f70efe 0x184400289470842 0x7c43884d10046) (w 0xe12011c003129e 0x50465280b100ce 0x134401185871fc2 0x253c0fb801f10e2)))) (q (q (q (w 0xe00980ab0006 0xa62009c68d0941 0x7e06581cd074e 0x1a2011c0750b15) (w 0x25a448940698436 0x25a448c407b9116 0x25a448640979122 0x23444340ab910a)) (q (w 0x2e64618948816b 0x43c29d81df0271 0x1042065c8910187 0x5440de40d38a82) (w 0x105c01c85f081b7 0x12ec5494039845a 0x98479740f78ad2 0x40e03a81810a0e))) (q (q (w 0x187c7cc8be91079 0x43e4c7818a8217 0x338c2d081d102fd 0x2502089c12b0c4e) (w 0x47c4424139996a 0x191c4f9895c823f 0x141b8413b8b46 0x15a43d241418006)) (q (w 0x173a0bfc1d5093a 0x2c5c13f41818b3e 0x15843b88137002e 0x6040bf83870ad2) (w 0xb0a00bc6a103aa 0x1ea42cc84bb0e1a 0x1c0c5798aa5108e 0x6041c3801715c2))))) (q (q (q (q (w 0x1eaa00bc6a103aa 0x4de26088c508a2 0x1fc0498ab50e35 0x4dc43581e10307) (w 0x3d0461d803f0fae 0x1c9422b87cf0f6a 0x15a42b085570ee2 0x7540c08ac3070e)) (q (w 0x3ac07880e90d42 0x5fc47e868d002e 0xc05c89350282 0x4de002891f1286) (w 0x1dc461d8b0704fd 0xaec2cc84bb0f9e 0x4dc53f8af3154a 0xe1c0c0801701d6))) (q (q (w 0x23f434681d50d42 0x250c05c814102fe 0x5e0018005123e 0x21341f08c571c4d) (w 0x32446b855d0f52 0x19e434688fd077a 0x250437285371d1e 0xe1c30b86a1002e)) (q (w 0x24d40a080030172 0x279c7584017800a 0x250c48f87b68193 0x1400180b9002e) (w 0x403400140178282 0x5fe0d885e2826f 0x250409bc537026d 0x140018935002e)))) (q (q (q (w 0xb241468060802f 0x185c1a4818f97e2 0x5642a0830b0dce 0x14001890f093e) (w 0x1447e801709da 0xc002890f1372 0x3d8c56686628343 0x19ac43584d1061a)) (q (w 0x2fc2ae8739109a 0x185c07a86a1162a 0x13b40d081390dca 0x5c00180050172) (w 0x16a4201800a8343 0x15744358f6308fe 0x1b941c38b15062e 0x184c05c81410272))) (q (q (w 0x5c27680050342 0x136419a40178006 0x1cf410b8a370eca 0x19ac1d180690e72) (w 0x184407a81d105d6 0x4ac0ca406980ea 0x146c0e7885c8273 0x21b443988630b3a)) (q (w 0xc4401e4141802e 0x2bf43f982370e1a 0x7a01ec59d1206 0x2afc488801f83da) (w 0x1c40a0830d007a 0xc30b813900be 0x218201ec0170842 0x23d42ce801f0292)))))) (q (q (q (q (q (w 0xf400b890711fe 0x1c40e9802c803f 0x244448988630b3a 0x32040008465002e) (w 0x5c09580030c2e 0x1b3c34f899a807b 0x214c1da82db0c8a 0x2b444d080af046e)) (q (w 0x240c07c858f15fa 0x119448889190b3a 0x5c09584210006 0xf6074803d061a) (w 0x241c47a8b3b0425 0x185c640801f007a 0x1b9c48c401f8006 0x150424f40f98db2))) (q (q (w 0x4ac4c54139921a 0x1b0c31d82988283 0x5c07c8141120e 0x241a0a0c3b50006) (w 0x73c0a0803d1bde 0x23241fa83ed0cea 0xdf430b8c810616 0xf600180f9003e)) (q (w 0xf448c858f08cd 0xc07c801f06fa 0x1400181590272 0x18644718dc6803f) (w 0x2faa01ec59d1302 0x110c1078e8f0b02 0xc30b80f9003e 0x4e62328002803f)))) (q (q (q (w 0x1e0c3b488530039 0x1fcc3f58ad10e6e 0x3b2c0958903007a 0x23d42ce8421003b) (w 0x1a8409c89111226 0x185c6408001002e 0x7201ec01f0006 0x13ba00ec6a10b3a)) (q (w 0xc3414080e302d6 0x38c03f853081c7 0x5440c181bc81c7 0x2b0c4318c8b01c6) (w 0x46406d80e28283 0x2b0c43181411916 0xed401c83788283 0x4844d789750402))) (q (q (w 0x13046b68b99100e 0x504210859d03a6 0x108400e88f50d1a 0x244c4848617000a) (w 0x243448880170006 0x7c001803d0dce 0x160c0bf85da803b 0x243429b81e5003f)) (q (w 0xc00e86e50272 0x150430b818e803b 0x142768159093e 0xc4dc830b0006) (w 0xe2c12280568073 0x2dac3f5840d0706 0x387c72889cf1432 0x4ac07a804b0842))))) (q (q (q (q (w 0x242426b8315072e 0xe400b88f51226 0xe60018013003a 0x26bc416868d0299) (w 0x1f7409088f50bfe 0x2c3c5b2859d1092 0x244435084f515ee 0xe437286e708ea)) (q (w 0xac02584d701ea 0x5c0018005003a 0x19342648e66803b 0x1c6c00580af00f2) (w 0xc3417e8da506fe 0x21b42ca8abf0b1e 0x10846e285190226 0x1cfc0958617000a))) (q (q (w 0x1da442a8dbb1296 0x5c719879715a2 0x36ec49b8003003a 0x1e5c3b48ad110aa) (w 0xe600b801d1c66 0x17c038871b10e5 0xbd42b8899a807b 0xc30b858f06fe)) (q (w 0xe447d890700af 0x16743658080815f 0x75448080170002 0x23fc057801d070e) (w 0x16044da40398072 0x162400a40819d1e 0xc30b86330102 0x1a8446b8790802b)))) (q (q (q (w 0x3a3c33c83871c66 0x5c00186170a6e 0x24e40894081803a 0x7400a8abf0102) (w 0x5c01c85b70006 0x5477288fa802b 0x4c00186170072 0x252c08940158006)) (q (w 0x12c752803991fe 0x275a040c017003a 0x17a2057c04b070e 0x1fac4268165092e) (w 0x3d426b80bf0e72 0x2c542b1856b0d42 0x3d8c43041138096 0x44c06281d10b2a))) (q (q (w 0x15740578901017e 0x3d426b86a1162a 0x400e80170096 0x57a00ac0150102) (w 0x1ea439c83e1184e 0xc00980148103 0x241c44c8abe802b 0x2fe21080c6815f)) (q (w 0x4066890111fe 0x5436c86e5015e 0x31e00e8003002e 0x2bc06381d50071) (w 0x5437286d9003a 0x38a01cc003002e 0x48443981e11586 0x7540b489770292))))))) (q (q (q (q (q (q (w 0x152423840af8b3a 0xb457a8b99007a 0x24c44ab804b200a 0x2b52016c4210b3a) (w 0xf945d18ca7151e 0x3643d388071fde 0x48413f89750522 0x368c07580f10df6)) (q (w 0x2bc016859d03aa 0x255c49881d50842 0x7430b8005157e 0x5c00a86e50db2) (w 0xb600180390d1a 0x26044d78e571331 0xcd40e587830536 0xd6c18983270496))) (q (q (w 0x16744bb812106be 0x359c150820a807b 0x1ec44c7885307ce 0x1fcc3f58ad10216) (w 0x14644bc80a9088a 0x1a841c383d71732 0x167452483b90842 0x89401882808153)) (q (w 0xde4284845b0396 0x1a0434383270496 0x2a4090835f06b6 0x15a41da803d01d2) (w 0x34ac2838a490aba 0xe1c34686170b3a 0xe401684210d42 0xf600b8003003a)))) (q (q (q (w 0x25dc0af85a302cd 0x7840b6871a8153 0x37140b1886d00be 0xf5c2ca85a302ce) (w 0x248c4a580a901d2 0x4092057c3870842 0x1c413f886d106a 0x368c4bc86fb00be)) (q (w 0x3c407580af01b2 0x252c49184210152 0x11e453f40a9870e 0x1bec3e7827f138a) (w 0x59c0b2806b1876 0x1ae35085a10b46 0xee413f8f7b0279 0xe1c03580d9077e))) (q (q (w 0x271462c8a7e80d7 0x3d0437d827f01b2 0x494094806b01e2 0x248c4a580a90242) (w 0x5437286d9007a 0xc01c868d002e 0xb4350801d070e 0x185c0ac80051562)) (q (w 0xe434680150dca 0x640de402d8006 0x409408c8182807b 0xd1c0698ac301c6) (w 0xe434681cf02b2 0xb40ea80050c2e 0x7400180150dca 0x23d410888fa802b))))) (q (q (q (q (w 0x5402584bd1542 0x3f4081401d802e 0x2a8421081811202 0x400a801d0d42) (w 0x3f3a00ec0170b3a 0xb655088f50422 0x12cc2df8b230cc1 0x1fbc4c787c5199e)) (q (w 0x16fc35c40398fd6 0x1f144238ccf00d7 0x2a619a87890e1a 0x1bd44ba8783148d) (w 0xe0c1c5810716ee 0x19c40ad80a98152 0xd744ae8df70a32 0x191432486e70072))) (q (q (w 0x117c47a890119de 0x1a843088aa10842 0x740e9802d097a 0x400a8003000a) (w 0x43200ec0170b3a 0x23d447f8fcf0b02 0x5c00180051542 0x405c2ef402d802a)) (q (w 0x23ec2ca84b30a6e 0x1d415789791736 0x2a8447f84210c22 0x7e29b801e815f) (w 0x295c4d6848d1f6d 0x1cdc37a89d91302 0x5942c5840d0e72 0x7c47d80f51692)))) (q (q (q (w 0x2bc09281290bce 0x108430880750002 0x5455088ff1202 0x2be00186e7002e) (w 0x3eda063c1cf003d 0x1f144d68ccf096e 0x25743f587ef13b2 0x1d3c066c1dd165a)) (q (w 0xd14092840d0dea 0x135c07a82af1692 0x1b9c05780c711f6 0x108447a890111fe) (w 0xb425e86111542 0xc00b8001002a 0x2fc070401d803a 0x75444c8901005b))) (q (q (w 0x1b6c47d40af8002 0x2fe47f804b157e 0x2a84069cd8911fd 0x5c00a801d015e) (w 0x168c38240e18006 0x1a43c3858b012a 0x407088fb01ea 0x2404210861100ea)) (q (w 0x2bc55080bf070e 0x740018017002a 0x11fc019800a80d3 0xf1c204855d0cee) (w 0x3d45a4878718ce 0x31c43088fb09a2 0x2fc1c3806903a2 0x2bc55088ff0dca)))))) (q (q (q (q (q (w 0x5400e80170006 0x1b642c7814e803b 0x2fd2019c003002a 0x26e400e40698dca) (w 0xec409a40af8006 0x1b642c7884b017f 0x1aa063c6330006 0x1f1416e8ccf0022)) (q (w 0x1fac3f78039131e 0x3722008c5190fe6 0x19c41b28aad046e 0x2a2035c3130cde) (w 0x56c09481250c92 0x184422f86470206 0x167421086a101fa 0xf441a680388153))) (q (q (w 0x2a4338806b155a 0x19141a480110242 0x184422f86470206 0x167421086a101fa) (w 0x1f54755870e8023 0x333c6a785bf0f6a 0x1fac3f7898f0f8a 0xe603a85191c9a)) (q (w 0xed456888531419 0x2a4338806b155a 0x184434683490242 0x244c484859d0842) (w 0x74c43180110072 0x3f432486470206 0x244c48c86a108be 0x167401980af1212)))) (q (q (q (w 0x13b4001801d0d1a 0x5c21080150c22 0x2bc03489108023 0xc00e868d0022) (w 0x395c4c18b328023 0x18a4662403987f2 0xb4054c61f0c42 0x18440ea859d0072)) (q (w 0x299c2378770805b 0x1cfc3e287af1666 0x1d45cd81630e7a 0x168c2d084210c22) (w 0x233408787a881c3 0x3840b381250252 0xe1c01685a10b46 0x333a04ac075012a))) (q (q (w 0x210c3e18b3302ee 0x18442d085a30316 0xee42ad40e18842 0x1d64441896d178e) (w 0x1d8c4c788531ace 0x1fcc3f58ad10f62 0x108430889850a32 0x1972075c6a1070e)) (q (w 0xc1c31b80991f92 0x19c453740f1851a 0xe1c56a895d0316 0x2f1c441881081fb) (w 0x1d8c38687cd10a6 0x1fcc3f58ad10f62 0x27946a64103870e 0x3f43388647066a))))) (q (q (q (q (w 0x4a40ad810312ba 0xe1c016861100ea 0x2540e880e101d6 0xcc55f8095870e) (w 0xb403a84ed0006 0xce00b80150022 0x7434680691245 0x1a44a540e18006)) (q (w 0x4401680e10066 0xc00e868d002a 0x362c6274011802e 0x243425c8b788067) (w 0xc2108033015e 0x5642a0801d002e 0xb42db80050022 0x2b7a016c015002e))) (q (q (w 0x2432015c02b041e 0x188459740339372 0x2b542468c0708ae 0x260452b813f0aa2) (w 0x59439c8737146e 0x108430880750046 0x108430880cc8047 0x1bfc01186f50e9e)) (q (w 0x49426b8345081a 0x3d45a4840b055e 0x1a64dc89128047 0x2d2403483f90045) (w 0x54001803301ea 0xb40158169003a 0x760088005002e 0x224c0018589017d)))) (q (q (q (w 0xb449b8003002a 0x2540b440238022 0x1449c891b0046 0x5c00e802d0022) (w 0x2572008c01500ea 0x135c0258b2d0206 0x1b9443c40238c22 0xae4a580a910de)) (q (w 0x49401583f90045 0x18441578b49068a 0xe1c0c687870aba 0x4402584d701ea) (w 0x5400b800300ea 0x1a72008c01d005a 0x5663386771c82 0x1a7429d846510fd))) (q (q (w 0x5e00880030c2e 0xc37380c310fd 0xc05580170022 0xc544ce40178022) (w 0x15c4488387003b 0x25d4096812f0f06 0x21f42ce83bd14ca 0xc30b8e951902)) (q (w 0x1400880b5002e 0x1b6400880ca8047 0x1e0c00e402b8006 0x29944ba812d025e) (w 0x2d42ce8387077a 0x21f200ec0050022 0x44001801d0186 0xb600b80230056)))))))) (q (q (q (q (q (q (q (w 0xc6407d81510079 0x3374394827f0676 0x284c3b68771054e 0x220c4b68561050a) (w 0x2b8435b839d12b2 0x1c344c7880710a6 0x1fac4c08ad10f62 0x1a341c388810fe6)) (q (w 0x4405a859d0006 0xd1a019c6a1000a 0x9fa01ec1cf01c6 0x3646958181063e) (w 0x2b5428c8121007a 0x1a842ce84210b6e 0x38144458ac30066 0xac1c3802d0d1a))) (q (q (w 0xc30b88810046 0x1400880b5002e 0x47c00e8fd28047 0xc00880170046) (w 0x184c3738014802f 0x541968096802b 0x21fc37389b910fa 0x4405a80031102)) (q (w 0x105c11a4015800a 0x19dc2f785ed0412 0x3e404b8bcf0c66 0x7600186130022) (w 0xe741e082950fe9 0x117c3e98055028a 0x1e0c403801d0d42 0x304447a85a5107a)))) (q (q (q (w 0x544b4853b0c26 0xc2ce86111102 0x560028011016a 0x7643f89b910f9) (w 0x4400180150155 0x3747d64015802e 0xa1430e86f501ae 0x1adc1ce85610f9e)) (q (w 0x1c344c788070d72 0x1b43f987eb1302 0x2204075851900ca 0x192435083870b3a) (w 0x2d4210845f0c8e 0x8e30880050022 0x86c397851d0ff5 0xae44089fd0262))) (q (q (w 0x201c06b839d0509 0xac120819d107a 0x220456a8aad09be 0x1a841c38a050b3a) (w 0x108422f86470c92 0x18440028011016a 0xee44b6402b8046 0x260456880d710a6)) (q (w 0x1a841c3859d0056 0x4405a845f0c92 0x1fb2015c611000a 0x19c40358aad076a) (w 0x224401181210056 0x281443e868d018e 0x221444586110842 0x167400a80170006))))) (q (q (q (q (w 0xb60028011016a 0x2814483858f0179 0x4405a859d015a 0x20c63b4033800a) (w 0x1b6443981e71b32 0xc29d80331cde 0x4405a859d015a 0x158456c4033800a)) (q (w 0x201c570839d1972 0x1fbc4c0898f1036 0xc643238aad0fd6 0xac22f866f0ce2) (w 0xcc1c386a10046 0x18442108a050152 0x167400a80171102 0xb40028011016a))) (q (q (w 0xae502811e8047 0x5400b80030046 0x560028011016a 0x1400881370d49) (w 0x315c41f40178006 0xef453a80550aba 0x8e11f8387062a 0x221200bc015002d)) (q (w 0x1a9400b802d96fe 0x560028011002a 0x3aac35a82c70ab5 0x263c73688530faa) (w 0x2e0435087eb15a2 0x2d4025856709ae 0x108400a80050022 0x5e0028011016a)))) (q (q (q (w 0x5427680450591 0x21fc18586170dca 0x1400b86a5095e 0x1ac2019c0110006) (w 0x12bc01ec88b1102 0xcc00180170d4a 0x1400880b5002a 0xcc009887c8067)) (q (w 0x5c35284af0dca 0x4e00180050022 0x191c4ae89d51129 0x1dca019c6110b46) (w 0x23c1e083c311e2 0x12c35080331f6e 0x1bec79a823f00f6 0x1844210809f025a))) (q (q (w 0x17444408d630006 0x2d400a84d7062a 0xce00980050022 0x744b488bb11e9) (w 0x5c35286e50066 0x7600180050022 0x14008803d0169 0xcc29e80228067)) (q (w 0xc372804b003a 0x5400b86a50026 0x8e0088005016a 0x1c34019c98f0a1d) (w 0xf635087c90f82 0xce3508a370065 0x16540ed8f810bb9 0xcc3d480c514ce)))))) (q (q (q (q (q (w 0x7943088421007a 0x5c35286e50026 0x209422b87530aba 0x7409d85630ee2) (w 0x2204350800309ae 0x2d4025856b1116 0xce00a80050022 0x263c20282171715)) (q (w 0x3f143e487c10ec6 0x209401984f11e2a 0x15ac2b18fb70ee2 0x4c308888b1102) (w 0x1a8426b801d0276 0x4405a80150096 0x9042934033800a 0x404420584410fb2))) (q (q (w 0x2b5472884f30eaa 0x1d8c4c089ef0f86 0x211c41e884301de 0x4ec0198ae114e6) (w 0x5c26b88810d42 0x54025801d070e 0x2d4210888b0046 0x4c0088611000a)) (q (w 0x5c3528003206e 0x592001c0050022 0x2522002c07103a6 0x16b4024401192fa) (w 0x22fc02383f08027 0x5e1a188d8802b 0x3f0a00ec5b31a49 0x15d40a940238ad2)))) (q (q (q (w 0x15ac2b187fe8067 0xd0c21b81ca807b 0x11605884c900ce 0x11e43d88b10015) (w 0x24c1a181b30379 0x2b0c0c38ab50132 0xe147768c048093 0x12418485b51b3e)) (q (w 0x15603b81bc8093 0x15e0018a3305b1 0x8ac22e8bb9028d 0x8a4270852f022a) (w 0xc0c4b040658006 0xc0c27e40698006 0xdea034c00300d2 0xc191406b8006))) (q (q (w 0x1b6456b4071940a 0x1d2448240778006 0x234001807700e2 0x31b44d3806880e3) (w 0x182c29c85811aea 0x1a6001811500e2 0x15c03489df122d 0x15e001820305b2)) (q (w 0x6f200ac1550029 0xa0402787e113d2 0x185418589ab04f2 0x9da034c0030456) (w 0xc17a824d00f2 0x1de21381bc80e3 0x105c6238b6100b2 0xab41a1868f09c2))))) (q (q (q (q (w 0x5745c640598006 0x2c2438b9c80f3 0x12ac2528c4701a2 0xb7409086f1115e) (w 0x3d7c5af84b31e0e 0x138403a8611114e 0x14b4345838f047e 0x2afc02b889103aa)) (q (w 0x20e48c83bd12b6 0x2e4c1d0811b13a5 0xc4ad852d09c2 0xdc0068492812b) (w 0x2540418907055a 0x256c296868b071e 0x226c4a7400d8006 0xc617800c806f))) (q (q (w 0xc617895a801b 0x9ac12787e08107 0x1a3415687df0176 0x25600186170456) (w 0x246204bcd83157d 0x254483809700d2 0x15c448800d0172 0x140402d40698106)) (q (w 0x4841bb833d09de 0x3044210807512f2 0x16740ea80690c26 0x2e46c189070d1a) (w 0x15c4488abf001a 0x16e00180831232 0x1a402d89b90979 0x20c05c80571122)))) (q (q (q (w 0x360018c2f001a 0x2c0de85531ce5 0x21d41148bb90202 0x454032852f0ce6) (w 0x2d4001822b111e 0x16e00184a880af 0x75c0b888a510e1 0x189405b8121039e)) (q (w 0x245c2ce86a1077a 0x454144810106fa 0x223c001822b001a 0x2d3c0e5406580ae) (w 0x1a94247888e80d3 0x2ed402b850d00ca 0x21c202bc0030456 0x5cc07381d700fa))) (q (q (w 0xdf40cf819915de 0xc24252867b04de 0x14bc8178673022a 0x40d2032c00309c2) (w 0x306c2f5865b04a6 0x1dec322830900ca 0x1a844cf823f0c22 0xd5c33983bd022a)) (q (w 0x34270852f0452 0x1bb402b808d0006 0x245c00686b30b6e 0x234001803680cb) (w 0xc21f403780ca 0xc08a804100cb 0x33c31288710242 0x245c006859d077a))))))) (q (q (q (q (q (q (w 0xc4c10a826e80fb 0x160c65285d88107 0x2c262853903ee 0x45471b80030776) (w 0xc03e80070a72 0x1e4478057006e 0x2e00183a1008d 0xc0038203111d)) (q (w 0xde4c38b88800f 0x6f420b807f1fd5 0x78407881cb00e2 0x8ac08d8427169e) (w 0x88a02bc0030c2a 0x2ed203ec3250212 0xa5c3b9407f8006 0x26bc3b88cd32092))) (q (q (w 0x1efc2b487b1131e 0x233c2cc87c90f82 0x1e840128cfd19b2 0x21c469a84c1000a) (w 0x4276812700ae 0x6041de89530692 0x1c00686a103aa 0x15c69a40958006)) (q (w 0x75404a8163012f 0x41248224095800e 0x204c14b892b19a6 0x1d044c789af0f5e) (w 0x25439c87370e7e 0xef44a983490002 0x3435081d50302 0x3fe43484095800e)))) (q (q (q (w 0x313204cc92b07c2 0x359401082e30e26 0x1ec43908e5d19a6 0x11242fc8f948043) (w 0x9401087c910aa 0x34d426080050f42 0x13b4093805710e2 0x6044a983490002)) (q (w 0x1c00686a103aa 0x1a002c003012a 0x140b14021812e 0x16010800703aa) (w 0x1ebc40982970131 0x1cdc39f8741135e 0x14010c6a10302 0xf5c0ea83bd0dda))) (q (q (w 0x254c1a480010d66 0x164a7800d000e 0x32846488b510109 0xa4c1e781b905aa) (w 0x18413c89ab0502 0xd2400289170616 0x1854344800702b2 0x9da002c0030456)) (q (w 0xc02f8d35061a 0x1fe03f891680af 0xc4a3889b0009 0x14479800c800b) (w 0x1f2042c94f000e 0x21403f407d8006 0x282042c0030456 0xf840b1837d10f6))))) (q (q (q (q (w 0x265c0f287a70e6e 0xc08d812b077a 0x29ec43d80a2812b 0x62a04bc0030236) (w 0x168c2d0809706fa 0x13b404a81cf0c4a 0x16dc4a983490002 0x1cdc6e28871107a)) (q (w 0x340958421132e 0x8ac1de8007000a 0x8ac03f8003010a 0x11cc30e40058006) (w 0x5bc7fc8d2e80ff 0x1d9c4c38711101e 0x2d7c0b2815d0ebe 0x8fc308862b0042))) (q (q (w 0x75403a83490002 0x34042c003077a 0x1444d894f12a6 0x7204ac003000e) (w 0x22c4005819702fa 0x113c43884b3061e 0x943e381bd0f3e 0x5743d087670032)) (q (w 0x1d41a4800109da 0x184411f889b129e 0x78c08d887b084e 0xc09381210742) (w 0x3a342cc8ef28033 0x3fe41a7829d0782 0x204c189805304ce 0x261c52b89af0eca)))) (q (q (q (w 0x1cdc39e874104de 0x60446e8165042a 0x8fc03a83490002 0x9600186a10c22) (w 0x132400e80670531 0x74c438800b0162 0x254c0908019004a 0x253c0f183a10236)) (q (w 0x346200cc0031136 0x261c3b283530106 0xc11f87370e7a 0x347c6508190803b) (w 0x324405884c900ce 0x21c418788b10016 0x78c00c801d19e6 0xe8444d894f0236))) (q (q (w 0x3404a89170006 0x2a844a38007000a 0x1e02002c005000e 0x13c0de40078006) (w 0x2e14082791356 0x9e413e82d10099 0x22c02e4019849e 0x944059842d008e)) (q (w 0x6a40c281cb0312 0x5440f285830236 0xc2c005401d8006 0xc115807d0c2a) (w 0x21c403281568017 0x1c64415859d015a 0x45400389470176 0x144828203122e)))))) (q (q (q (q (q (w 0x2db435240258006 0x241408a8007004a 0x1e001888f000a 0x280c49786150031) (w 0xab411587df00fa 0x960018005120a 0x1644388ce71759 0x94137837d002a)) (q (w 0xd9c5e0894f09c2 0x46c0028905055a 0xa943b340478006 0x21c46658d970aba) (w 0x11c10a801500b2 0x1844156811b06ce 0x24145e0894f004a 0x564a38003000a))) (q (q (w 0xe7c7d38a0317fd 0x251c3478015122e 0xc0028905055a 0x11417d8008802b) (w 0xd9c03280490686 0x191409081e10236 0x167422f89790c1e 0x4442868611055a)) (q (w 0x2414210800d0b6e 0x9403a8015000a 0x24ba004c003000e 0x160c156801d0e66) (w 0x7600181e51586 0x37f4141846b06e5 0x46c00781e50b06 0x135432c40458006)))) (q (q (q (w 0x58c20b87010e6e 0xaf4022812120aa 0x3c1a18ca5003a 0xab408d83670b06) (w 0x1434012807502b2 0x24140888007002a 0xc004894f000a 0xc00289050baa)) (q (w 0x2d4003c179000b 0x21430f8c348013 0x2ee2007c6a10c22 0x14115838f0236) (w 0x19e455540158006 0x250437285830d2a 0x140068613001e 0x1c47e80150006))) (q (q (w 0x1954266401d8012 0x88c25085ef0562 0x342c0748bb9075e 0x320c7fc8d311876) (w 0x1e9c3d78987101e 0x1a841de80b707c2 0x6f40ea800d1286 0x1403e86171356)) (q (w 0x20cc1be80030456 0x23f4000822b0c2e 0x1400e85371282 0x3c0018009000e) (w 0x23f400e85371282 0x24002800d000e 0x1400383708013 0x1d8c03c40078012))))) (q (q (q (q (w 0x1332004c8130e82 0xc15e82d705ea 0x1f40de80151066 0x1430b89ab0456) (w 0x2a6c5ad401d8006 0x7c0e781ef10ae 0x1a94372833f0c22 0x2a84001850d140a)) (q (w 0x7e0038005003a 0x2a842868a050d49 0x1c002801f0a6e 0x1084110401f803a) (w 0x26ac0ef8c54804b 0x21f429d81150c26 0x11600f8003000a 0x2c2405b82191edd))) (q (q (w 0x19243b884571a8e 0x60428380f712f2 0x1d40ea859d08be 0x11e35086110842) (w 0x34480800101a6 0x1400f801d000e 0x2c43f401f808a 0x112a022c00500d6)) (q (w 0x1d7c0368265004e 0x7642e240278f7e 0x3cd437f874f0046 0x16943238807004e) (w 0x10842ce845f01fe 0x4b40978611047e 0x340228611004a 0x7c03d80070002)))) (q (q (q (w 0x2a8400e400d800a 0x2442006c007001a 0x1400580150a6e 0x146c486a48017) (w 0x1c286800b1542 0x23d2003c01f001a 0x7c003800508ca 0x2b0c06d833c800f)) (q (w 0x1a341568a030236 0x160018007000a 0x167401c80a9008d 0x16c44740078c22) (w 0x17cc0d687908017 0x9bc189868514f2 0x2b8435a837d0c5a 0x1a842b385b7000a))) (q (q (w 0x32e43c9400d8006 0x24ac3378671063a 0x26bc4f78a7906aa 0x20f4421876914ae) (w 0x10a00ac3bd108e 0x19c426d8a7907aa 0x102c35082491cda 0x4cc1aa401d8006)) (q (w 0xfc00e879114f2 0x8cc37e84bb037a 0x1ad400687730ab6 0x192400a8cb71d7e) (w 0x8fc3088175186a 0x286c35083bd0ace 0xd8c758400d8006 0x389200fc07305d6))))))))) (q (q (q (q (q (q (q (q (w 0x50c02088710192 0x159c001895f084e 0x2c49e89051436 0x2492011c003000a) (w 0x184400f887103e6 0x101c0de855d047e 0xc0c04e89290466 0xc319895f11c2)) (q (w 0x251c00589050046 0x80c48b400b911e 0xc0058023911e 0x278c34283668017) (w 0x13ac48240398006 0x8c0058005127a 0x2df47a4400b8006 0x8fc0b7402384de))) (q (q (w 0x1060ea86231cba 0x17142e5859900fd 0x245422b404399a2 0xc0c1434045990e) (w 0x15742b3895b0c66 0x18541158005127a 0x2c8c2a540478006 0x12600189d9131e)) (q (w 0x3e5410584bf180d 0x20244268e5d113e 0xe2459480490f52 0x2bbc1de837d0702) (w 0xc350822b03aa 0xa241d58b0a809f 0x13c48b83a100b3 0x254c002893d0d42)))) (q (q (q (w 0xc02386150456 0x120c3428022808f 0x256c31983031c96 0x141158615008e) (w 0x26bc1c840238006 0x1cdc1728d0b0b2a 0x2e8427d80751cc6 0x6f419582bf0a8e)) (q (w 0x7242aa80e90462 0x1b1c20383bd0d7a 0x18cc18189290d92 0x159c025895b128e) (w 0x24f40ac85b70aba 0xc0ea8953000a 0x215402186b4808f 0xe246358813108e))) (q (q (w 0x10e0ea86a115de 0x24f2027c00300b1 0x11c4a980050086 0x2c48280010046) (w 0x26bc3d780408087 0x34bc39b873f130e 0x17143498f45008a 0x128c698404183aa)) (q (w 0x33e437a825f198e 0x320c5ba87f702de 0x1d044d787c31cba 0x202c7da87b10ed2) (w 0xef40208813100e 0x75402380430096 0x8c4a98005127a 0x10e0058001120a))))) (q (q (q (q (w 0x15742b3846712b5 0x1ae2023c005127a 0x263c02cc6b51f96 0x20e4605405d8e72) (w 0x423c57b83c31d76 0x1a844a9812b19d6 0x209402e40658006 0x17147fc8d2f008a)) (q (w 0x15ca022c6930d42 0x3a3411f8d190c22 0x20f43b189af12da 0x1dc44128059108e) (w 0x22202ec0750d42 0x3542c98ec511ce 0x12cc25d805d0a92 0x5642db80050b82))) (q (q (w 0x2eea02ec0030d26 0x2943e4867102b6 0x102c03a84a31982 0x18bc5fd823f0c22) (w 0x24f44a986b50d72 0x19e00186a1000a 0x210c3e186111811 0x1449e840b00ce)) (q (w 0x1ae813843880cf 0x3aa41a982331381 0xfc093823d037a 0x1da43a089ef00d6) (w 0x209402c88471086 0x16f40338d2f08ae 0xbc648805d0b32 0x1140e98871061e)))) (q (q (q (w 0x109c2a380750d26 0x1a840f18065128e 0x8c4a981590b6e 0x256c48b83a1008e) (w 0xbe0018005127a 0x33c430e83c91cd9 0x1ae41548bfb1256 0x11c4a986a10d6a)) (q (w 0x24f44ad89170742 0x263c4098769000a 0xbc40389af1012 0x2c48280230086) (w 0xea011c0030002 0x147ba86e10a8e 0x16dc02189170046 0x286a005c00b02b2))) (q (q (w 0x8e00580031186 0x14055802b0951 0xc3098baf011a 0x2ebc04688cb0057) (w 0xbfa017c00b0c26 0x234015802f0aee 0xc0058613175e 0x18403880768057)) (q (w 0x3ac442b830d04d2 0xdf45708845101e 0x21fc350822b009e 0x232c05a868b1dae) (w 0x2c309888510fa 0xc359800509a6 0x1d841ee8a8a805f 0x106400e8a430bea)))))) (q (q (q (q (q (w 0x11cc20580e9022e 0x18b42ad800d08da 0x3afc35a81e1084e 0x192442b8ae1196e) (w 0x18443bd801f002a 0x21fc1de802f047e 0x2d40ba868b1dae 0x184c00088cb0d42)) (q (w 0x134c005888b10fa 0x1401588850d66 0x2d1a006c0030046 0x66c49f40158c6e) (w 0x5ea00ec003000a 0x2d62011c00305ae 0xa040de81170062 0x109c011845b099a))) (q (q (w 0x184c015c0030456 0x7402580b9005f 0x24544c4816e8063 0x7542b28b730ee2) (w 0x204c3b1815c8077 0x2f9401d8041117a 0x2d7c7af8123024e 0x255c11f86110522)) (q (w 0x75459480750096 0x140cd8003077a 0xc6018801d0006 0x3b5c01889df1231) (w 0x7402580b90d16 0x241a00ec0030c26 0x4002801d0336 0x76001800b001a)))) (q (q (q (w 0x216c1c7802b0a81 0x5642db802b8456 0x3c00180050c26 0x1b9c3458e7a801f) (w 0x184c01540319dae 0x16dc00581590057 0x18a01dc003000a 0x184411f80450012)) (q (w 0xa8c1c640098006 0x21341b58d1900a6 0x1243c88761102e 0x184411f807506fa) (w 0x10e2020c0030d42 0x210c3a089ef161a 0x31d2021c6b90326 0x34640de8761007e))) (q (q (w 0x10c02082150466 0x3c32022c0030d42 0xd4c68c82670636 0x211c15f87690ec6) (w 0x1045a786b90396 0x1a84308823f00ea 0x209c7e540418006 0x409c35a86b90946)) (q (w 0x1d9c01f898f0f8e 0x8cc68c81bd0ec2 0x56c01c8041042a 0x240e9804501d2) (w 0x244c3508175084e 0x243435985b70972 0x2a844878611000a 0x4007803b0006))))) (q (q (q (q (w 0x5643098031003a 0x142db800b001a 0x16dc015800a8013 0x82007c003000a) (w 0x385c5c68bc31ede 0x3b40798007164e 0xae0ea861100c6 0x24c6a9823300d1)) (q (w 0x7c259886103c2 0x109412081bd1526 0x109c01c802b007e 0x1c03188fd01d2) (w 0x75435988db0c26 0x23ec005861100ea 0xc0008901000a 0xc400488f5001e))) (q (q (w 0x16dc0028613003a 0x1e00681590016 0x24da004c003084d 0x2e0038005005a) (w 0xd02006c003036d 0xc137400f8006 0x7e00182ac803b 0x8c2015c0030439)) (q (w 0xc119402d8006 0xee00183028073 0x10aa01fc0030641 0xc19e40418006) (w 0x11e00180a6808b 0xe62027c00306cd 0xc1d940538006 0x18600183a080bb)))) (q (q (q (w 0x1552031c0030a29 0xc35d40658006 0x1a6001871880cf 0x216a035c0031d01) (w 0xc4d1406d8006 0x1ce00183ca80e3 0x286a03bc0030759 0xc08240798006)) (q (w 0x1f6001895e80f7 0x80a03fc0030455 0xc08840838006 0x22600183e8810b) (w 0x2ea045c0030fbd 0xc241408d8006 0x25600187448127 0xca001c00302b9))) (q (q (w 0x10f44a786df0a66 0x1c005804b0022 0x3b3c447401180f2 0x444448bed0067) (w 0x4603c8007000a 0x1b6372806d0941 0x185402d8889111e 0x16e003800500fe)) (q (w 0x1c3528f8f129d 0x5cc060805480f3 0xc4c53c405580fa 0x6643af801d130e) (w 0xe417585d904ce 0x17c0438871115a 0x5cc02a8f23038a 0x50c2d680090dd2))))))) (q (q (q (q (q (q (w 0x14cc0fb807d14aa 0x8fc0418bb1122e 0x1d8c66d40558c22 0x112c27b8ac70f92) (w 0x5cc596808f00be 0x144c3f88121025a 0x1c2c0128cb10d5a 0x40344a986110842)) (q (w 0x7dc1de84d7047e 0x6c563405f80fa 0x144c596808f09ee 0x4bc0968cb10d5a) (w 0x312c4a986110842 0x135c11f853d0276 0x2d41de805f0d42 0x1e444c78cb68037))) (q (q (w 0xda02fc16f19f2 0x15400d4037847e 0x2c008805b00f2 0x6c81b89168037) (w 0x222200dc08300f2 0xce003801b0066 0xdc04780270069 0x8fc350813b077a)) (q (w 0x4b4097842109ae 0x21fa012c611004a 0xcc44380250b76 0x16c00d888b1112) (w 0x4400580070002 0x40245d381bc8017 0x4633d867900fa 0x19c418d8003140d)))) (q (q (q (w 0xf7a00dc34f06aa 0x21543d8876902de 0x1dc422b8b090ffe 0xef411f86490c8e) (w 0x6a012c56b0ac6 0x20f43af87dd2092 0x854024401b8f4e 0x1d9435c8d1906fa)) (q (w 0x9e3c88795131e 0x39b43d690490fe9 0xce3b08765131e 0xcc68c80030ded) (w 0x165420d85290d06 0xc6c0908711006e 0x29e41aa801b0ce2 0x19243238025004e))) (q (q (w 0x24dc0008611186a 0x8fc286894b000a 0x254435083bd005e 0x1a2c76b89111186) (w 0x1c005894f0c26 0x8dc2108bca8007 0x8c22d83bd04f2 0x184c002893700fe)) (q (w 0x244200dc0071542 0xc4a0801b0062 0x1c002894f0c26 0x256a001c00b02b2) (w 0x6e0018ecf00a2 0xbb4426898f2091 0x2c2446283df0ffe 0x1dac3b884570ef2))))) (q (q (q (q (w 0x1a841de86490c8e 0x37c3a188208047 0x3e8c401802f8c62 0xa2018c98f0702) (w 0x1d5c20680910056 0x1dbc6b0871518e6 0xd2c018877300de 0xa612283bd1906)) (q (w 0xd440b0831b00dd 0xef411b80570052 0xa6002893d12a6 0x183420f84351571) (w 0x1dec093866f0ce2 0x4124014835514f2 0x1d044ec898f1032 0x213442788530ed2))) (q (q (w 0x158c0118c7910aa 0x1a8400380010ad6 0xef4002893d12a6 0x3b3c005850d0036) (w 0x340402440238006 0x3712014c6a1131e 0x3d44261883d1f42 0x1bfc1fe862d0fb6)) (q (w 0x10342058be50126 0x15c225844d0812 0x91c2fd86030c02 0x254c0038001046e) (w 0xae002893d0016 0x1dcc2ad87bb035d 0x72018d0490d6a 0x10e4074815b199a)))) (q (q (q (w 0xc6c018884313de 0xd5453c81270626 0xa5c63c86470056 0x254c35080071c4e) (w 0x1e4464187c10e72 0x14286893d0052 0x185400d80031d9e 0x21341de800b00fe)) (q (w 0x6c49e80230052 0x3b3c002807f0c2a 0xf401440238006 0x8c3d387a9135e) (w 0x24f41de80070002 0x185400d8953000a 0xc767850d00fe 0xd44017836e8037))) (q (q (w 0x8e18d83811f46 0x3b3c015c06712b5 0x31ac70b80e4805f 0x2d7c172805f024e) (w 0xd603a83bd19fe 0x10c01983dd17c5 0x29e40ad86710636 0xce35083bd06aa)) (q (w 0x215465b80311c4d 0x261c3b4898f0f4e 0x9401a80330f22 0x184461a86490c8e) (w 0x14340038001047e 0x24f44a986a1077a 0x3b3c00d802f000a 0x5a200dc00b0006)))))) (q (q (q (q (q (w 0x1b2017c00500ce 0xc630a807f000a 0x126c82480231dcd 0x9143d3883d0ed2) (w 0x265c3f987eb151a 0xef42108e511796 0x168426b812b0d42 0x24f44a989470c4e)) (q (w 0xbc00080050062 0x8e00580030036 0x24d201bcaa1128d 0xcc01a403d9542) (w 0x19243238025004e 0x44a18611186a 0xf411f86a1000e 0x2c55080050016))) (q (q (w 0xbc01180370c26 0x6e00580030036 0x8e0018ecf0b92 0x245c4878aa10061) (w 0xc00d80230b76 0x90403540038016 0x162005c75b0dfe 0x6e41384570ac6)) (q (w 0x2e07980ed0015 0x1c47f8ecf1209 0x2fdc6fb40238006 0x2b52012c6ff1a8e) (w 0x9422b801b159e 0xd145a4840d0816 0x1d426b86a10276 0x126c3ac81aa804b)))) (q (q (q (w 0x2c3f48f8a804f 0x2e07680f309ae 0x2f9200dc0270035 0x145c56a8b330252) (w 0x20f442189810f86 0x94076800b0036 0x4ec21080750c22 0x1a8426b89010002)) (q (w 0x241481b803110fa 0x8c7e788fd120e 0xc47f800511f6 0x1ec0de4001800e) (w 0x4046801f00ca 0x22c03f86150032 0xb427740038002 0x3e1c04482ab007e))) (q (q (w 0x4347850d00d2 0x1a3c6dc893c800f 0x66002893f0002 0x82011c0051279) (w 0x5540388041076a 0x1a3c0428ecf126e 0x246c1a4850d03e2 0x29b400180750032)) (q (w 0x6600080050046 0x6f446a8c330395 0xcaa004c01f0012 0x133c2c8809b1aa6) (w 0x18cc0d281e1012a 0xbac438800102aa 0x5a010c00305ba 0x13ec11b80e900ee))))) (q (q (q (q (w 0x1d4042801f19fe 0x5e00180010c22 0x1dc00e80390011 0x1d9c39f8ba101d2) (w 0xed446c823717c6 0x184401d8021002e 0xc00f80050a8e 0x1c4478001010a)) (q (w 0x4a003c02b12b6 0x112004c3b503ca 0x1a3c034882b00fa 0xb400a40138002) (w 0xb741758871085e 0x301a00ac0030002 0x263c407889f12e6 0x4743d487af13b2))) (q (q (w 0xe241c0801507ca 0x2ca453f859506fa 0x1a844968085158a 0x1c2b38013111e) (w 0x287c4a780010032 0x40aa868f003e 0x140c00680148027 0x21c400980010b5a)) (q (w 0x6ba006c00305d6 0x1ad4584855b100a 0x3b1c53f8ebf196e 0x191c4d7898f12da) (w 0x4743d387a90c92 0x7c4042800d07ca 0x24b400c83490a1a 0x16dc00080070d42)))) (q (q (q (w 0x400980090026 0x18c1a140078006 0x554004c0410002 0x3a003c001000e) (w 0x251a006c0e906fa 0x24000400f800e 0xdf407480808013 0xe402380530052)) (q (w 0x25042b38009045e 0x2e463386130dca 0x2d449a800f0d1a 0x4042801f000a) (w 0x14240400f800e 0x3457940138002 0x7c2ce84530ace 0x3602586a10002))) (q (q (w 0xd0c02680110089 0x7ac03e804f02e2 0x7c006860b1056 0x40348007010a) (w 0x1e0078013111e 0x1f0c31f8ad51891 0x20f442187411302 0x3b4005801b108e)) (q (w 0xc03a8421004a 0x12c35084d70276 0x254c000892d010a 0x18440038023001e) (w 0x1940de40038006 0x7c00481510296 0xe0008003000f 0xc4478083122d)))))))) (q (q (w 0x245c02e89468013 0x2e00180010692 0x3d2a001c003122d 0x73c0e9887100c2) (w 0x242dd894f001a 0x400180730016 0x40038005127a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h36 h44 h51 h58 h59 h63 h64 h78 h79 h92 h100 h114 h115 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3755,(R u1 Z7 1),(R u1 Z7 1)⟩,Z823,(R u101 (R u65 Z1692 65) 101),(R u51 Z2607 51)⟩,⟨⟨Z181,Z3926,Z181,Z181⟩,(R Z1041 u92 92),(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨Z488,Z4059,Z488,Z488⟩,(R u120 Z1221 120),Z2158,Z3328⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1504,Z2367,Z3560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z908 u50 50),(R u51 (R u36 Z1773 36) 51),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u78 Z293 78),Z3988,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,(R u121 Z1265 121),Z2218,Z3399⟩,⟨(R u78 Z714 78),(R u78 Z1538 78),(R u63 Z2394 63),Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u51 Z946 51),(R u36 Z1831 36),(R u114 Z2797 114)⟩,⟨⟨Z375,(R Z4012 u60 60),Z375,Z375⟩,(R u21 Z1130 21),(R u36 Z2029 36),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z544 79),Z4124,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1337 u92 92) u122 122),(R Z2271 u100 100),Z3439⟩,⟨(R u79 Z770 79),(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨Z149,Z3902,Z149,Z149⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z421 1),Z4035,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1188,(R u121 Z2093 121),(R u120 Z3305 120)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1391 u92 92),Z2332,Z3509⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1629 u28 28) u64 64),Z2487,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),Z1712,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R Z191 u100 100),Z3931,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1057 21),Z1957,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z495,Z4065,Z495,Z495⟩,Z1225,(R Z2168 u122 122),Z3336⟩,⟨(R u78 Z650 78),Z1515,(R u78 Z2371 78),Z3568⟩⟩,⟨⟨⟨Z61,Z3823,Z61,Z61⟩,Z923,(R u51 Z1785 51),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3992,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,(R u121 Z1277 121),Z2222,Z3417⟩,⟨(R u78 Z720 78),(R u78 Z1542 78),(R u79 Z2412 79),Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,Z957,(R (R u36 Z1840 36) u44 44),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z388,Z4018,Z388,Z388⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R Z3210 u122 122)⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1341,Z2276,Z3447⟩,⟨(R u79 Z774 79),(R u79 Z1582 79),(R (R Z2460 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,Z1196,(R u121 Z2106 121),Z3309⟩,⟨Z596,(R u21 Z1449 21),Z2343,Z3515⟩,⟨(R u79 Z809 79),Z1641,(R u114 Z2583 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),(R u114 Z1755 114),(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z3938,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z3084⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,Z1229,Z2188,Z3341⟩,⟨(R u78 Z702 78),(R Z1525 u14 14),(R u78 Z2375 78),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z927 114),(R (R Z1815 u100 100) u115 115),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1107 85),Z2009,(R Z3155 u127 127)⟩,⟨⟨(R Z533 u15 15),Z4099,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1309 u28 28),Z2255,Z3427⟩,⟨(R u79 Z759 79),(R u78 Z1546 78),(R u79 Z2421 79),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨⟨Z402,Z4023,Z402,Z402⟩,(R u85 Z1157 85),(R u120 Z2057 120),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4139,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1364 u28 28) u59 59),Z2299,Z3473⟩,⟨Z794,(R u79 Z1591 79),Z2467,Z3666⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3915 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1025,(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨Z473,(R Z4047 u60 60),Z473,Z473⟩,Z1213,Z2135,Z3318⟩,⟨(R Z612 u92 92),(R u85 Z1475 85),(R Z2354 u14 14),Z3522⟩,⟨(R u79 Z813 79),Z1656,(R (R u114 Z2591 114) u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z895,(R Z1760 u100 100),(R u120 Z2691 120)⟩,⟨⟨(R u78 Z287 78),Z3984,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u78 Z503 78),Z4077,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3385⟩,⟨(R u78 Z707 78),(R u78 Z1532 78),(R u63 Z2385 63),Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,(R u36 Z1824 36),(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),Z2020,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4118,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1313 u58 58),Z2262,Z3433⟩,⟨(R u79 Z764 79),(R u63 Z1557 63),Z2437,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u101 Z1889 101),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u120 Z3301 120)⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1378,(R u101 Z2317 101),Z3495⟩,⟨(R (R Z798 u14 14) u15 15),Z1609,Z2483,Z3689⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,(R Z1037 u92 92),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨⟨(R Z480 u14 14),Z4052,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u120 Z1217 120),(R (R Z2143 u44 44) u58 58),Z3323⟩,⟨(R Z616 u92 92),(R u85 Z1488 85),Z2361,Z3546⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1666 1) 37),(R u51 Z2600 51),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,Z830,(R u101 (R u65 Z1698 65) 101),(R u51 Z2613 51)⟩,⟨⟨Z184,Z3927,Z184,Z184⟩,(R u21 Z1045 21),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,Z1222,(R Z2164 u122 122),Z3331⟩,⟨(R u79 (R u78 Z645 78) 79),Z1507,(R u78 Z2368 78),Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u57 Z3111 57)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R u121 Z1268 121),Z2219,Z3401⟩,⟨(R u78 Z717 78),Z1539,(R u63 Z2399 63),Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,Z953,(R u36 Z1834 36),(R u114 Z2798 114)⟩,⟨⟨Z378,Z4013,Z378,Z378⟩,(R u21 Z1131 21),(R Z2035 u56 56),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z545 79),Z4127,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1338 u92 92) u122 122),(R Z2273 u100 100),Z3441⟩,⟨(R u79 Z771 79),(R u63 Z1571 63),(R Z2457 u44 44),Z3654⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3903,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u120 Z2910 120)⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,Z1190,(R u121 Z2096 121),Z3306⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1392 u92 92),Z2335,Z3510⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1630 u64 64),Z2488,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R Z192 u100 100),Z3934,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z496 78),Z4066,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u120 Z1226 120),(R Z2169 u122 122),Z3337⟩,⟨(R u78 Z654 78),Z1518,Z2372,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z924 114),Z1809,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z331 79),Z3995,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R u121 Z1280 121),Z2250,Z3418⟩,⟨(R u78 Z721 78),(R u78 Z1543 78),Z2413,Z3616⟩⟩,⟨⟨⟨Z113,Z3881,Z113,Z113⟩,Z967,(R (R u36 Z1842 36) u44 44),(R u63 Z2826 63)⟩,⟨⟨Z397,Z4019,Z397,Z397⟩,(R u21 Z1143 21),(R u120 Z2051 120),(R u63 Z3227 63)⟩,⟨⟨(R u79 Z550 79),Z4135,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1355,(R u37 Z2278 37),Z3449⟩,⟨(R u79 Z775 79),Z1584,(R (R Z2461 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3908,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,Z1199,Z2112,(R u120 Z3310 120)⟩,⟨Z600,(R u21 Z1452 21),Z2346,Z3517⟩,⟨(R u79 Z810 79),(R Z1653 u92 92),(R u114 Z2586 114),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),Z1756,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R u78 Z284 78),Z3981,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1066 85),(R u37 Z1962 37),Z3095⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3345⟩,⟨(R u78 Z703 78),Z1527,Z2376,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z929 114),(R u36 Z1819 36),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u79 Z343 79),Z3999,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1108 85),Z2011,Z3158⟩,⟨⟨(R Z534 u15 15),Z4100,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1310 u28 28) u58 58),Z2256,Z3428⟩,⟨(R u79 Z761 79),Z1548,(R u79 Z2426 79),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z984 u115 115),(R u37 Z1875 37),(R u120 Z2899 120)⟩,⟨⟨Z403,Z4024,Z403,Z403⟩,(R u85 Z1166 85),(R Z2059 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z556 79),(R Z4156 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2304 101),Z3475⟩,⟨Z795,(R u79 Z1596 79),Z2473,Z3668⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3916,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1027,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1214,(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨Z613,(R u85 Z1481 85),Z2356,Z3524⟩,⟨(R u78 Z814 78),(R Z1657 u92 92),(R (R u114 Z2592 114) u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1765,Z2700⟩,⟨⟨(R u78 Z288 78),Z3985,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1076,Z1983,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u78 Z504 78),Z4081,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u57 Z1248 57),(R Z2196 u59 59),Z3388⟩,⟨(R u78 Z708 78),Z1533,Z2387,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z943 51),(R u36 Z1825 36),(R u120 Z2794 120)⟩,⟨⟨Z370,Z4007,Z370,Z370⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,(R (R Z1314 u28 28) u58 58),Z2265,Z3434⟩,⟨(R u79 Z765 79),Z1558,Z2439,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R u101 Z1890 101),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z411 1),(R Z4031 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,(R u57 Z2074 57),Z3302⟩,⟨⟨Z566,(R Z4165 u60 60),Z566,Z566⟩,(R Z1388 u92 92),Z2325,Z3496⟩,⟨(R (R Z799 u14 14) u15 15),Z1614,Z2484,Z3696⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,Z1038,(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨⟨(R Z481 u14 14),Z4054,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u120 Z1218 120),Z2145,Z3325⟩,⟨(R Z617 u92 92),Z1496,(R u78 Z2362 78),Z3547⟩,⟨(R u78 Z818 78),(R u37 (R u1 Z1672 1) 37),(R u51 Z2601 51),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R Z189 u100 100),Z3929,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u78 Z491 78),(R Z4062 u60 60),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u120 Z1223 120),(R Z2166 u122 122),Z3333⟩,⟨(R u79 (R u78 Z647 78) 79),Z1511,Z2369,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u51 (R u36 Z1775 36) 51),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,(R u121 Z1271 121),Z2220,Z3403⟩,⟨(R u78 Z718 78),(R u78 Z1540 78),(R Z2404 u15 15),Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u51 Z954 51),(R u36 Z1837 36),Z2806⟩,⟨⟨Z379,Z4014,Z379,Z379⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R Z3207 u122 122)⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R Z1339 u122 122),(R Z2274 u100 100),Z3443⟩,⟨(R u79 Z772 79),(R Z1574 u15 15),(R (R Z2458 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3904,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u121 Z2100 121),(R u120 Z3307 120)⟩,⟨(R (R Z591 u28 28) u44 44),Z1393,Z2340,Z3512⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1631 u28 28) u64 64),(R u114 Z2579 114),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1727 36),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z193 u100 100),Z3935,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z3029 121)⟩,⟨⟨(R u78 Z497 78),Z4068,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u120 Z1227 120),Z2170,Z3339⟩,⟨(R u78 Z698 78),(R Z1521 u14 14),(R u78 Z2373 78),Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z925 114),(R (R Z1812 u100 100) u115 115),Z2753⟩,⟨⟨Z332,Z3996,Z332,Z332⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨⟨Z528,(R Z4097 u60 60),Z528,Z528⟩,Z1288,Z2252,Z3420⟩,⟨(R u78 Z723 78),Z1544,(R u79 Z2415 79),Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,(R (R u36 Z1843 36) u44 44),(R u120 Z2842 120)⟩,⟨⟨Z400,Z4020,Z400,Z400⟩,(R u21 Z1144 21),Z2052,(R u63 Z3231 63)⟩,⟨⟨(R u79 Z551 79),Z4136,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1358,(R u37 Z2285 37),Z3470⟩,⟨(R u79 Z776 79),(R u79 Z1585 79),Z2462,Z3663⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3909,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1021,Z1905,(R u57 Z2926 57)⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,(R Z1205 u56 56),Z2117,(R Z3313 u127 127)⟩,⟨Z604,(R u21 Z1455 21),(R Z2351 u14 14),Z3519⟩,⟨(R u79 Z811 79),(R Z1654 u92 92),(R (R u114 Z2588 114) u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u114 Z1757 114),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z285,Z3982,Z285,Z285⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R Z3099 u122 122)⟩,⟨⟨Z501,Z4074,Z501,Z501⟩,(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),Z3378⟩,⟨(R u78 Z705 78),(R u78 Z1529 78),Z2382,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z930,(R u36 Z1821 36),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u79 Z344 79),Z4000,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z537 u15 15),Z4114,(R Z537 u15 15),(R Z537 u15 15)⟩,(R (R Z1311 u28 28) u58 58),Z2259,Z3430⟩,⟨(R u79 Z762 79),Z1553,(R Z2429 u127 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z985 u115 115),(R u37 Z1879 37),(R u120 Z2900 120)⟩,⟨⟨Z404,Z4025,Z404,Z404⟩,(R u85 Z1167 85),Z2064,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z557 79),(R Z4157 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2307 101),Z3488⟩,⟨Z796,(R Z1601 u127 127),Z2474,Z3670⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3920,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1031,(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨Z475,Z4050,Z475,Z475⟩,(R u120 Z1215 120),(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨(R Z614 u92 92),(R u85 Z1482 85),Z2358,Z3525⟩,⟨(R u78 Z815 78),(R Z1658 u92 92),(R (R u114 Z2593 114) u122 122),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z905 u50 50),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u78 Z290 78),Z3986,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,(R u57 Z1251 57),Z2205,Z3394⟩,⟨(R u78 Z709 78),(R u78 Z1536 78),(R u63 Z2388 63),Z3593⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,Z944,(R u36 Z1828 36),(R u120 Z2795 120)⟩,⟨⟨Z372,Z4008,Z372,Z372⟩,Z1128,(R u36 Z2024 36),Z3188⟩,⟨⟨Z542,(R Z4121 u60 60),Z542,Z542⟩,Z1331,Z2268,Z3436⟩,⟨(R u79 Z766 79),(R u63 Z1560 63),Z2444,Z3641⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,Z992,(R u101 Z1891 101),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z414 1),Z4032,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,(R u57 Z2076 57),Z3303⟩,⟨Z567,(R Z1389 u92 92),Z2329,Z3505⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,Z2485,Z3707⟩⟩,⟨⟨⟨Z178,Z3924,Z178,Z178⟩,(R Z1039 u92 92),(R u101 Z1933 101),(R u121 Z2939 121)⟩,⟨⟨(R Z484 u14 14),Z4055,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1219,Z2152,Z3326⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1500,(R u78 Z2365 78),Z3550⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1677 1) 37),(R u51 Z2604 51),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R Z190 u100 100),Z3930,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1049 21),(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z492 78),Z4063,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u120 Z1224 120),(R Z2167 u122 122),Z3335⟩,⟨(R u79 (R u78 Z648 78) 79),Z1513,(R u78 Z2370 78),Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z922 114),(R u51 Z1782 51),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3991,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,(R u121 Z1274 121),Z2221,Z3412⟩,⟨(R u78 Z719 78),Z1541,Z2409,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u51 Z956 51),(R (R u36 Z1839 36) u44 44),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z386,Z4017,Z386,Z386⟩,(R u21 Z1140 21),Z2046,(R Z3209 u122 122)⟩,⟨⟨Z547,(R Z4130 u60 60),Z547,Z547⟩,(R (R Z1340 u92 92) u122 122),(R Z2275 u100 100),Z3446⟩,⟨(R u79 Z773 79),Z1580,(R Z2459 u64 64),Z3658⟩⟩,⟨⟨⟨Z152,Z3905,Z152,Z152⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,Z1194,(R u121 Z2102 121),(R u120 Z3308 120)⟩,⟨Z595,Z1447,Z2341,Z3514⟩,⟨(R u79 Z808 79),(R (R Z1632 u28 28) u64 64),(R u114 Z2580 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),(R Z1737 u50 50),Z2647⟩,⟨⟨Z247,(R Z3937 u60 60),Z247,Z247⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨⟨(R u78 Z498 78),Z4069,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u120 Z1228 120),Z2181,Z3340⟩,⟨(R u78 Z701 78),(R Z1524 u14 14),(R u78 Z2374 78),Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R (R Z1814 u100 100) u115 115),Z2773⟩,⟨⟨(R u79 Z334 79),Z3997,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z532,(R Z4098 u60 60),Z532,Z532⟩,Z1305,Z2253,Z3424⟩,⟨(R u79 Z756 79),(R u78 Z1545 78),(R u79 Z2417 79),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R (R u36 Z1844 36) u44 44),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z401,Z4021,Z401,Z401⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z554,(R Z4138 u60 60),Z554,Z554⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2287 37),Z3471⟩,⟨Z777,(R u79 Z1587 79),Z2466,Z3665⟩⟩,⟨⟨⟨Z158,Z3912,Z158,Z158⟩,Z1022,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,(R Z1206 u56 56),Z2122,Z3317⟩,⟨Z606,Z1470,(R Z2353 u14 14),Z3521⟩,⟨(R u79 Z812 79),(R Z1655 u92 92),(R (R u114 Z2589 114) u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u114 Z1758 114),(R u114 Z2688 114)⟩,⟨⟨Z286,Z3983,Z286,Z286⟩,(R u85 Z1069 85),(R u37 Z1970 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u78 Z502 78),(R Z4076 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),Z3384⟩,⟨(R u78 Z706 78),Z1530,Z2383,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R u36 Z1822 36),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u79 Z346 79),Z4005,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1110 85),(R u36 Z2018 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4115,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1312 u28 28) u58 58),Z2261,Z3432⟩,⟨(R u79 Z763 79),Z1554,Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u115 115),(R u37 (R Z1888 u5 5) 37),(R u120 Z2902 120)⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,(R Z1367 u59 59),(R u101 Z2311 101),Z3491⟩,⟨Z797,Z1606,Z2482,Z3684⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,(R Z1036 u92 92),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨Z479,Z4051,Z479,Z479⟩,Z1216,(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨(R Z615 u92 92),(R u85 Z1487 85),(R u78 Z2359 78),Z3545⟩,⟨(R u78 Z816 78),Z1659,(R u51 Z2595 51),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z906 u50 50),(R u51 (R u36 Z1771 36) 51),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u78 Z291 78),Z3987,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z3105⟩,⟨⟨Z509,Z4083,Z509,Z509⟩,Z1256,Z2217,Z3395⟩,⟨(R u78 Z713 78),Z1537,(R u63 Z2390 63),Z3598⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u51 Z945 51),(R u36 Z1830 36),(R u114 Z2796 114)⟩,⟨⟨Z374,(R Z4011 u60 60),Z374,Z374⟩,Z1129,Z2026,Z3194⟩,⟨⟨(R u79 Z543 79),Z4122,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1336 u92 92) u122 122),(R Z2270 u100 100),Z3437⟩,⟨(R u79 Z767 79),(R u63 Z1562 63),Z2450,Z3652⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,Z996,(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1187,(R u57 Z2080 57),(R u120 Z3304 120)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1390 u92 92),Z2330,Z3508⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1628 u28 28) u64 64),Z2486,Z3708⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,(R Z1040 u92 92),(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨(R u78 Z486 78),Z4056,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1220,Z2154,Z3327⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1501,Z2366,Z3551⟩,⟨Z822,(R u37 (R u1 Z1678 1) 37),(R u51 Z2606 51),Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
