import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107986125593821334) (lf 1958123) (lf 131953610063926)) (node (lf 1171471) (lf 14027432133) (lf 9224480056518695862450) (lf 1171471)) (node (lf 13745371906056) (lf 8117540287063797563540) (lf 3293467) (lf 13745371906056)) (node (lf 2751774756) (lf 140202833862863) (lf 3187075) (lf 2751774756))) (node (node (lf 2483200005) (lf 5704818693) (lf 69826572574767) (lf 14227955796)) (node (lf 3422724115) (lf 14027448519) (lf 2056315) (lf 3422724115)) (node (lf 1269909) (lf 136904298930329) (lf 3162411) (lf 1269909)) (node (lf 1917102) (lf 1013431976714764496) (lf 139647641436176) (lf 1917102))) (node (node (lf 10134560903) (lf 5436399685) (lf 62129856946257) (lf 15772418144)) (node (lf 10268876947) (lf 62128917192781) (lf 69827243532351) (lf 10268876947)) (node (lf 417827) (lf 53332555817045) (lf 3293509) (lf 417827)) (node (lf 1974447) (lf 61029808365607) (lf 11274715176) (lf 1974447))) (node (node (lf 22541666230281) (lf 1794253) (lf 67076786634802) (lf 1925244)) (node (lf 10256777027746147745798) (lf 6107603027) (lf 3252619) (lf 10256777027746147745798)) (node (lf 56628540203047) (lf 15101305045) (lf 3211615) (lf 56628540203047)) (node (lf 29140413874196) (lf 9076870067985174806694) (lf 704564) (lf 29140413874196)))) (node (node (node (lf 1106053) (lf 549473243359494170) (lf 68727060930637) (lf 14228676692)) (node (lf 13892722831) (lf 15906480269) (lf 17114800375) (lf 13892722831)) (node (lf 119307280507017) (lf 9003002018649834291348) (lf 3244321) (lf 119307280507017)) (node (lf 11342766245) (lf 17114587343) (lf 92368640737296) (lf 11342766245))) (node (node (lf 11074084997) (lf 14295801989) (lf 110621361578709332567638062) (lf 14228095060)) (node (lf 12013723795) (lf 14966972615) (lf 8523833435) (lf 12013723795)) (node (lf 14966546583) (lf 1794139) (lf 3309867) (lf 14966546583)) (node (lf 3154436111) (lf 123709823844560) (lf 13087473688) (lf 3154436111))) (node (node (lf 13355901063) (lf 5369282628) (lf 7584202832) (lf 139653010145376)) (node (lf 14295441557) (lf 62128917192721) (lf 69827176415294) (lf 14295441557)) (node (lf 29139809902597) (lf 68725987057749) (lf 3162443) (lf 29139809902597)) (node (lf 131953073651856) (lf 60480052543526) (lf 11274993704) (lf 131953073651856))) (node (node (lf 79790579942186610048679940) (lf 1925327) (lf 2007251) (lf 16107143280)) (node (lf 10268893319) (lf 14698586323) (lf 3350935) (lf 10268893319)) (node (lf 88859811120685952352403462) (lf 53332690034775) (lf 3228003) (lf 88859811120685952352403462)) (node (lf 34638307680279) (lf 136905372803303) (lf 1925172) (lf 34638307680279)))) (node (node (node (lf 1597575) (lf 1432213954964701230) (lf 13429788191944845393964) (lf 1925315)) (node (lf 927837190414786694) (lf 6376005711) (lf 17114783927) (lf 927837190414786694)) (node (lf 118757524684936) (lf 52232641372183) (lf 3195173) (lf 118757524684936)) (node (lf 128104447402121) (lf 53332689952801) (lf 116557896908816) (lf 128104447402121))) (node (node (lf 1105927) (lf 6912925767) (lf 140203907735727) (lf 876630)) (node (lf 46730922074131) (lf 1712209) (lf 17114816731) (lf 46730922074131)) (node (lf 14899429518) (lf 6376087635) (lf 3309875) (lf 14899429518)) (node (lf 495430047025643534) (lf 1099008067021586628) (lf 126454038577176) (lf 495430047025643534))) (node (node (lf 22541666164743) (lf 5369266184) (lf 16175145169) (lf 136354877866086)) (node (lf 30238247673875) (lf 132506252353741) (lf 140204511707358) (lf 30238247673875)) (node (lf 11275640964) (lf 12839492374438441861204) (lf 3293515) (lf 11275640964)) (node (lf 3557187603) (lf 131407277777063) (lf 15771959336) (lf 3557187603))) (node (node (lf 92919001325701) (lf 1679437) (lf 2023635) (lf 17046683772)) (node (lf 12282159239) (lf 51132995510293) (lf 3178773) (lf 12282159239)) (node (lf 127005875314855) (lf 69825498701903) (lf 3309933) (lf 127005875314855)) (node (lf 34088551858198) (lf 136905372803241) (lf 17046683700) (lf 34088551858198)))) (node (node (node (lf 1409359877) (lf 1859779) (lf 69826572574823) (lf 17047249022)) (node (lf 360305563516649484) (lf 5302181903) (lf 136905708437720) (lf 360305563516649484)) (node (lf 155037179789339) (lf 51682885550102) (lf 3211559) (lf 155037179789339)) (node (lf 876591) (lf 53332622835744) (lf 15771762704) (lf 876591))) (node (node (lf 2617434119) (lf 56630687883271) (lf 140203773255855) (lf 1015894)) (node (lf 46732801155093) (lf 53331750412305) (lf 8389607516) (lf 46732801155093)) (node (lf 158336117121048) (lf 14832853147) (lf 3350935) (lf 158336117121048)) (node (lf 16040452263) (lf 1099008066618687652) (lf 136349643374616) (lf 16040452263))) (node (node (lf 1140924421) (lf 876635) (lf 1007667) (lf 16108052592)) (node (lf 47832447000599) (lf 1080987069898670224) (lf 3187075) (lf 47832447000599)) (node (lf 56628003282983) (lf 123709890978005) (lf 3244381) (lf 56628003282983)) (node (lf 12282388627) (lf 9076870068535266394278) (lf 139649252048936) (lf 12282388627))) (node (node (lf 9731940485) (lf 6241755205) (lf 2056371) (lf 9731940485)) (node (lf 13745439023113) (lf 50583239688212) (lf 3211543) (lf 13745439023113)) (node (lf 819750800968704134) (lf 12913288357932669026382) (lf 3285391) (lf 819750800968704134)) (node (lf 135252212596902) (lf 909419) (lf 123157516910646) (lf 135252212596902))))) (node (node (node (node (lf 155653) (lf 4228341811) (lf 1925347) (lf 136351656640566)) (node (lf 1216014783430647814) (lf 14832771277) (lf 2040053) (lf 1216014783430647814)) (node (lf 17593863946248) (lf 9003002018649834406036) (lf 3326235) (lf 17593863946248)) (node (lf 22542538801160) (lf 15101321423) (lf 3219847) (lf 22542538801160))) (node (node (lf 4630683653) (lf 1459212463857246212) (lf 69826438291535) (lf 15772319828)) (node (lf 3422740499) (lf 14966989007) (lf 8523849851) (lf 3422740499)) (node (lf 1220749) (lf 136354476007636) (lf 3195179) (lf 1220749)) (node (lf 7315234853) (lf 123709958095064) (lf 92369177608216) (lf 7315234853))) (node (node (lf 11208302727) (lf 4765294601) (lf 62129789829200) (lf 131956428636256)) (node (lf 117108257235091) (lf 7584096337) (lf 69826438225983) (lf 117108257235091)) (node (lf 811043) (lf 68725987057755) (lf 3342661) (lf 811043)) (node (lf 1384593) (lf 56631493189671) (lf 100066832859176) (lf 1384593))) (node (node (lf 1677860873) (lf 1925325) (lf 2023669) (lf 17046683755)) (node (lf 10256777044238822162438) (lf 5704933395) (lf 3260675) (lf 10256777044238822162438)) (node (lf 56628540137479) (lf 15101305037) (lf 3318163) (lf 56628540137479)) (node (lf 29140413874196) (lf 16175145191) (lf 15033172020) (lf 29140413874196)))) (node (node (node (lf 1204357) (lf 69823216705591) (lf 68727060930605) (lf 1597526)) (node (lf 11745222791) (lf 8707854109071898083468) (lf 16712130791) (lf 11745222791)) (node (lf 84122707067016) (lf 52232641470535) (lf 3293473) (lf 84122707067016)) (node (lf 92919941079177) (lf 1843297) (lf 9664102416) (lf 92919941079177))) (node (node (lf 13221568645) (lf 1630279) (lf 110621361574202983892762670) (lf 139652204838996)) (node (lf 7748434236364146507923) (lf 16040714439) (lf 8523833403) (lf 7748434236364146507923)) (node (lf 10335993998) (lf 6376104027) (lf 3326251) (lf 10335993998)) (node (lf 7449468967) (lf 1859683) (lf 116558433779736) (lf 7449468967))) (node (node (lf 13356032135) (lf 43985163288584) (lf 7584186448) (lf 15435915366)) (node (lf 117108257235077) (lf 101553901350691461298487312) (lf 69826371108926) (lf 117108257235077)) (node (lf 10773096719422698307588) (lf 68725987057741) (lf 3195211) (lf 10773096719422698307588)) (node (lf 1466419) (lf 56631426072614) (lf 123156577386536) (lf 1466419))) (node (node (lf 84122371432583) (lf 1794243) (lf 2007219) (lf 139654083887216)) (node (lf 12282175639) (lf 14295916691) (lf 3178761) (lf 12282175639)) (node (lf 100617059377319) (lf 69825498701915) (lf 3309923) (lf 100617059377319)) (node (lf 30239992635415) (lf 136904835915945) (lf 16107044916) (lf 30239992635415)))) (node (node (node (lf 1597587) (lf 1614019) (lf 16175177933) (lf 16107724912)) (node (lf 1187857) (lf 7449747535) (lf 16577781943) (lf 1187857)) (node (lf 118757524668552) (lf 51682885648454) (lf 3227941) (lf 118757524668552)) (node (lf 15637749925) (lf 53332555735073) (lf 9664380944) (lf 15637749925))) (node (node (lf 1543577607) (lf 5839052807) (lf 140203773452495) (lf 1925206)) (node (lf 46732801122323) (lf 6510223439) (lf 68727732019293) (lf 46732801122323)) (node (lf 14899396750) (lf 8255168603) (lf 3211583) (lf 14899396750)) (node (lf 1433767) (lf 1099008067021586596) (lf 10201423896) (lf 1433767))) (node (node (lf 1677795335) (lf 647245) (lf 1085498367919587536) (lf 15436054630)) (node (lf 47830433718291) (lf 123709085556881) (lf 140204243271902) (lf 47830433718291)) (node (lf 1368103) (lf 12839492374438441861196) (lf 3342667) (lf 1368103)) (node (lf 3959873587) (lf 135805324288167) (lf 131952670539816) (lf 3959873587))) (node (node (lf 92919001391241) (lf 5436448837) (lf 2023603) (lf 92919001391241)) (node (lf 819738705199775878) (lf 50583239802948) (lf 3227925) (lf 819738705199775878)) (node (lf 127004935774343) (lf 69825364451415) (lf 3342701) (lf 127004935774343)) (node (lf 30239925518358) (lf 1117024664621465768) (lf 13087719478) (lf 30239925518358)))) (node (node (node (lf 2483101701) (lf 1613893) (lf 62129856897103) (lf 14227783764)) (node (lf 936828446616682632) (lf 7449862223) (lf 1121531563521933528) (lf 936828446616682632)) (node (lf 1269907) (lf 136904298930389) (lf 3227943) (lf 1269907)) (node (lf 876603) (lf 53332488618016) (lf 131951059927056) (lf 876603))) (node (node (lf 4764917767) (lf 12027736550504854511622) (lf 8855513644349823500462) (lf 17046683734)) (node (lf 46732801122309) (lf 6510223437) (lf 8389492828) (lf 46732801122309)) (node (lf 158336117121040) (lf 14967070875) (lf 3178821) (lf 158336117121040)) (node (lf 16040452239) (lf 1099008067021340836) (lf 10201563160) (lf 16040452239))) (node (node (lf 22541666164741) (lf 1486246157188972620) (lf 811091) (lf 16643981419)) (node (lf 47832446984211) (lf 1080987069898653840) (lf 3195139) (lf 47832446984211)) (node (lf 30239321546759) (lf 15101305051) (lf 3277149) (lf 30239321546759)) (node (lf 29140480991253) (lf 8781695141208057757862) (lf 12214255668) (lf 29140480991253))) (node (node (lf 13758505101) (lf 7315497029) (lf 1859795) (lf 13758505101)) (node (lf 18143619768329) (lf 119311307530437) (lf 3277079) (lf 18143619768329)) (node (lf 1035923583082487942) (lf 12913288357382577635406) (lf 3309935) (lf 1035923583082487942)) (node (lf 135252212596886) (lf 876643) (lf 126456051843126) (lf 135252212596886))))) (node (node (node (node (lf 155655) (lf 4228341787) (lf 2056427) (lf 12214829110)) (node (lf 9731956871) (lf 15906513101) (lf 16712114389) (lf 9731956871)) (node (lf 17593863929864) (lf 9002984002601856041108) (lf 3178785) (lf 17593863929864)) (node (lf 2751774728) (lf 17114603743) (lf 3342715) (lf 2751774728))) (node (node (lf 4630814725) (lf 14295867589) (lf 69826438291503) (lf 131955623329876)) (node (lf 3025491222364862709779) (lf 16040730831) (lf 8389615707) (lf 3025491222364862709779)) (node (lf 120956615032972) (lf 136354006204568) (lf 3244331) (lf 120956615032972)) (node (lf 1433647) (lf 123709958095056) (lf 10200973336) (lf 1433647))) (node (node (lf 11208351879) (lf 5436399625) (lf 7584202860) (lf 136354475212896)) (node (lf 14295408787) (lf 6510223377) (lf 69827176546398) (lf 14295408787)) (node (lf 1351717) (lf 68725718605909) (lf 3211591) (lf 1351717)) (node (lf 1974441) (lf 61029808136231) (lf 13087604776) (lf 1974441))) (node (node (lf 2751602697) (lf 1695939) (lf 2056437) (lf 17047576702)) (node (lf 10268893331) (lf 6107619411) (lf 3293443) (lf 10268893331)) (node (lf 88858040197222780681601030) (lf 14832804045) (lf 3342687) (lf 88858040197222780681601030)) (node (lf 3557064724) (lf 16712016103) (lf 15435874356) (lf 3557064724)))) (node (node (node (lf 1597573) (lf 69823216672815) (lf 62129722466349) (lf 15033983072)) (node (lf 13892706439) (lf 1695823) (lf 16712130743) (lf 13892706439)) (node (lf 972861642219094152) (lf 52232641470487) (lf 3326241) (lf 972861642219094152)) (node (lf 11342766217) (lf 53332690051153) (lf 100065222246416) (lf 11342766217))) (node (node (lf 11074117765) (lf 5839118407) (lf 140203907735783) (lf 15033172054)) (node (lf 1220629) (lf 16040714383) (lf 8255135803) (lf 1220629)) (node (lf 122056126677134) (lf 6241869907) (lf 3227955) (lf 122056126677134)) (node (lf 4228243471) (lf 1594332549051342882) (lf 10201251864) (lf 4228243471))) (node (node (lf 1122313) (lf 4698177544) (lf 16175194345) (lf 15772467302)) (node (lf 14295408773) (lf 132506252353743) (lf 140204511772910) (lf 14295408773)) (node (lf 10773132750418740527108) (lf 68725718556749) (lf 3244363) (lf 10773132750418740527108)) (node (lf 3691421747) (lf 60480052314150) (lf 126455112319016) (lf 3691421747))) (node (node (lf 92919001325703) (lf 1925339) (lf 2056439) (lf 16644014200)) (node (lf 100615582834823) (lf 1744981) (lf 3178765) (lf 100615582834823)) (node (lf 127005338443943) (lf 53332690001999) (lf 3342691) (lf 127005338443943)) (node (lf 34638307581975) (lf 16712081641) (lf 16643981364) (lf 34638307581975)))) (node (node (node (lf 106662426886276) (lf 1630403) (lf 131957302051020) (lf 16644595832)) (node (lf 2951623176328392572936) (lf 6375989319) (lf 2039929) (lf 2951623176328392572936)) (node (lf 155035032051730) (lf 51682885648406) (lf 3309861) (lf 155035032051730)) (node (lf 385069) (lf 53332622934096) (lf 123154966773776) (lf 385069))) (node (node (lf 2617319431) (lf 6912794631) (lf 140203773452463) (lf 16107044950)) (node (lf 29138736029701) (lf 7583965263) (lf 68727664902236) (lf 29138736029701)) (node (lf 53328528744465) (lf 4501428942933745877018) (lf 3277119) (lf 53328528744465)) (node (lf 1958063) (lf 1062977070576468132) (lf 15771828248) (lf 1958063))) (node (node (lf 2751537159) (lf 745549) (lf 1007715) (lf 139653412798566)) (node (lf 30238247673863) (lf 132506252353681) (lf 1148555360443678942) (lf 30238247673863)) (node (lf 30239724216359) (lf 12839492372788973043788) (lf 3178833) (lf 30239724216359)) (node (lf 3691405331) (lf 128108608413863) (lf 136350717116456) (lf 3691405331))) (node (node (lf 756683911430455428) (lf 6241787981) (lf 2056419) (lf 756683911430455428)) (node (lf 1253401) (lf 50583239802900) (lf 3326229) (lf 1253401)) (node (lf 127005875364007) (lf 69825364418639) (lf 3211631) (lf 127005875364007)) (node (lf 34088551759894) (lf 1925227) (lf 116560447045686) (lf 34088551759894)))) (node (node (node (lf 4630585349) (lf 5704884293) (lf 62129856897071) (lf 123159530176596)) (node (lf 1204243) (lf 7449731087) (lf 136905708339416) (lf 1204243)) (node (lf 1794203) (lf 123709622493337) (lf 3309863) (lf 1794203)) (node (lf 10994736881380318609442) (lf 123710025212121) (lf 136349106503696) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 127007486173319) (lf 9372026984762365821102) (lf 126458870415456)) (node (lf 10182836929063844724740) (lf 7583965261) (lf 2089087) (lf 10182836929063844724740)) (node (lf 303139) (lf 9224371956933029675162) (lf 3195205) (lf 303139)) (node (lf 1433769) (lf 1892455) (lf 139648178307096) (lf 1433769))) (node (node (lf 1677795333) (lf 1695949) (lf 811059) (lf 16644923512)) (node (lf 47832446984199) (lf 1728595) (lf 3219847) (lf 47832446984199)) (node (lf 56628540153895) (lf 14832853205) (lf 3293533) (lf 56628540153895)) (node (lf 3557179428) (lf 9076843046387410583718) (lf 1597492) (lf 3557179428))) (node (node (lf 13758472325) (lf 7315628109) (lf 1859763) (lf 13758472325)) (node (lf 18143619751945) (lf 121510599237829) (lf 3326231) (lf 18143619751945)) (node (lf 1384489) (lf 140202833862875) (lf 3342703) (lf 1384489)) (node (lf 1107986125593821334) (lf 1007723) (lf 12214689846) (lf 1107986125593821334))))) (node (node (node (node (lf 1161947396767268868) (lf 8254906427) (lf 1941613) (lf 139650191573046)) (node (lf 11745239183) (lf 15906611405) (lf 2007253) (lf 11745239183)) (node (lf 84122774184073) (lf 9003002017000365523092) (lf 3211553) (lf 84122774184073)) (node (lf 2751758344) (lf 17114587355) (lf 83572547584016) (lf 2751758344))) (node (node (lf 10000343173) (lf 117111747289221) (lf 110620845065368920025317422) (lf 136353669906516)) (node (lf 10403111059) (lf 14027448463) (lf 8389615675) (lf 10403111059)) (node (lf 10403111055) (lf 136354476007576) (lf 3260715) (lf 10403111055)) (node (lf 4228243495) (lf 123709958062288) (lf 100065759117336) (lf 4228243495))) (node (node (lf 11208417415) (lf 5436383241) (lf 62129789829200) (lf 15033401440)) (node (lf 10268876933) (lf 7583965201) (lf 69827176546366) (lf 10268876933)) (node (lf 29140078370853) (lf 53332555767885) (lf 3227975) (lf 29140078370853)) (node (lf 1974417) (lf 60480052543558) (lf 116559507521576) (lf 1974417))) (node (node (lf 2751668233) (lf 1794255) (lf 2007267) (lf 136355548954736)) (node (lf 100615582834835) (lf 5839151123) (lf 3326211) (lf 100615582834835)) (node (lf 88859811084653856798556166) (lf 1826911) (lf 3162467) (lf 88859811084653856798556166)) (node (lf 1499191) (lf 15638257833) (lf 876596) (lf 1499191)))) (node (node (node (lf 1204359) (lf 1432179320012849198) (lf 13429734148749316948012) (lf 15436636262)) (node (lf 13892968591) (lf 5436465223) (lf 17114783975) (lf 13892968591)) (node (lf 118757524684948) (lf 47834326425623) (lf 3178789) (lf 118757524684948)) (node (lf 15637749927) (lf 53332690051105) (lf 13087408144) (lf 15637749927))) (node (node (lf 13221798021) (lf 6912860231) (lf 140203907735759) (lf 15435874390)) (node (lf 29138736029715) (lf 8781650092566125265038) (lf 114248139091603012690067514) (lf 29138736029715)) (node (lf 14899429526) (lf 8255152219) (lf 3277107) (lf 14899429526)) (node (lf 7449600047) (lf 1892579) (lf 123155503644696) (lf 7449600047))) (node (node (lf 1140924423) (lf 5369282568) (lf 16175194321) (lf 131956831289446)) (node (lf 1237015) (lf 123709085573265) (lf 140204511772894) (lf 1237015)) (node (lf 11342749829) (lf 12839366271999406669900) (lf 3260747) (lf 11342749829)) (node (lf 3959857203) (lf 131407277777095) (lf 11275165736) (lf 3959857203))) (node (node (lf 84122371432581) (lf 1053962173398220994) (lf 2023651) (lf 139654620758136)) (node (lf 12282159251) (lf 51132995624981) (lf 3244303) (lf 12282159251)) (node (lf 100616656707719) (lf 69825498701911) (lf 3178861) (lf 100616656707719)) (node (lf 34088551858214) (lf 16712016041) (lf 1015860) (lf 34088551858214)))) (node (node (node (lf 1089541) (lf 1728707) (lf 1957999) (lf 1597564)) (node (lf 360297316978098184) (lf 7449731143) (lf 136905708437736) (lf 360297316978098184)) (node (lf 155037179535378) (lf 47834259308566) (lf 3326245) (lf 155037179535378)) (node (lf 483373) (lf 53332622934048) (lf 126453501706256) (lf 483373))) (node (node (lf 4764803079) (lf 56630687948871) (lf 131407143362735) (lf 16643981398)) (node (lf 46730922074117) (lf 62128917192783) (lf 8389607532) (lf 46730922074117)) (node (lf 158331889188880) (lf 14967087323) (lf 3326271) (lf 158331889188880)) (node (lf 11745419407) (lf 1099005867595432100) (lf 131951596797976) (lf 11745419407))) (node (node (lf 13745036271621) (lf 876621) (lf 1007699) (lf 16107044971)) (node (lf 47830433718279) (lf 1080978823360118928) (lf 3162371) (lf 47830433718279)) (node (lf 25841275035655) (lf 12839492374438441812044) (lf 3178845) (lf 25841275035655)) (node (lf 92484965266054652776169490) (lf 9076870068535266394310) (lf 11275305000) (lf 92484965266054652776169490))) (node (node (lf 1207006484530044932) (lf 7315529805) (lf 2056403) (lf 1207006484530044932)) (node (lf 18143619768341) (lf 46734747664404) (lf 3162391) (lf 18143619768341)) (node (lf 127005875298439) (lf 12913153249393756520526) (lf 3244399) (lf 127005875298439)) (node (lf 100617260679318) (lf 893035) (lf 12214517814) (lf 100617260679318)))) (node (node (node (lf 1409392645) (lf 5167947781) (lf 69826572574799) (lf 126458065109076)) (node (lf 1543675923) (lf 4058707078566841466894) (lf 136905574121688) (lf 1543675923)) (node (lf 14698111123) (lf 136903762026649) (lf 3326247) (lf 14698111123)) (node (lf 1925295) (lf 123710025179345) (lf 9664692240) (lf 1925295))) (node (node (lf 9597689991) (lf 113263053914246) (lf 1974385) (lf 15033262176)) (node (lf 10182981044251920580612) (lf 5436448785) (lf 69827243663455) (lf 10182981044251920580612)) (node (lf 319523) (lf 1810525) (lf 3227973) (lf 319523)) (node (lf 1433745) (lf 61029808365639) (lf 426019) (lf 1433745))) (node (node (lf 2751537157) (lf 1679555) (lf 679987) (lf 1015915)) (node (lf 10256632912558071889926) (lf 5839167571) (lf 3227907) (lf 10256632912558071889926)) (node (lf 56627600613383) (lf 123709890928845) (lf 3342685) (lf 56627600613383)) (node (lf 3557179412) (lf 9076870068535266164902) (lf 14227767348) (lf 3557179412))) (node (node (lf 112159850864772) (lf 6241755149) (lf 1728691) (lf 112159850864772)) (node (lf 17593863946260) (lf 9003002018649834406084) (lf 3244315) (lf 17593863946260)) (node (lf 22542605918217) (lf 15101321435) (lf 3252619) (lf 22542605918217)) (node (lf 135252212498582) (lf 1941739) (lf 15772074038) (lf 135252212498582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a257c3fd095d 0x11cc0ff46738462 0x128c26441f783ee 0x19d616f831483ff) (w 0x19de25a845705e5 0x77a33cc4570991 0xc6233dc1cd0172 0x119c1dd467d8462)) (q (w 0x5540f743b5876a 0x14940a5819d041a 0x137c26c84e10a1e 0x2421ddc00709ae) (w 0x36407f467f8376 0x1a0e03181028d03 0x1a161c1837f04dd 0xc02343c45f0629))) (q (q (w 0xc0a180c30908d2 0x7340f8430988ee 0x1a2616f82f488d3 0x1a2e07280e90029) (w 0x127624f84630939 0x172a24fc5830a95 0xc4a346c5c7063a 0xe141d1468f85be)) (q (w 0x1a4e24881fa8d23 0xc4c34ac4570989 0x1a6627c80de8d2f 0x7ba34dc4f901c1) (w 0x78234ec1ad0352 0x122431d469f839a 0x1a8e20c84488d43 0x96c29485630aa1)))) (q (q (q (w 0x123424c46a5833a 0xa6414e86968d4f 0x674274852a8533 0x14ae0b781f6853b) (w 0x177a34bc1d903f5 0x13a427e46a98192 0x185630a801489fb 0x1322355c489092d)) (q (w 0x12440fe46ad8952 0x14a6294819c83fb 0xe8a357c4890931 0xe1409943398672) (w 0x1a2e305868a8d63 0x12e2359c4070765 0xa141d846b58946 0x126a35cc2810d6f))) (q (q (w 0x127c2ba46bb8906 0xc4a35ec42704b6 0xcfc1ca46bf86de 0x1b0e0e681ee8d83) (w 0x1494362c57f09bd 0x14ec11146c7800e 0x1b2612d854909b2 0x112a365c4150761)) (q (w 0x1b142a646cd880e 0x1a62362c25b000e 0x137600384db09ba 0x1b2a367c47909a9) (w 0x7340ee46d18452 0x1b5608e833c8da7 0x3ca273c4e909cd 0x128c25a40a7814e))))) (q (q (q (q (w 0x13a6161839481e7 0x86c1db46d786ce 0x1b6e16183988db3 0x12e236ec48b092d) (w 0x85411f46df8942 0x8fe161839a842b 0x93a370c483092d 0x1b9603386e38586)) (q (w 0xe62373c1cd03e5 0x137c00346e98592 0x4d41cd44df89c2 0x186030810289c3) (w 0x103a375c27b0969 0x96c2a484d90ade 0x1bbe0ba81a08ddb 0x1a7a378c16d0341))) (q (q (w 0x1b1c0ce46f38172 0x1bd6033824e8d8f 0x77a270c2c309c1 0x14940ce46f7839a) (w 0xbd422b84b48a4b 0x1bee033824c8df3 0x1b522a6c54d04b5 0x162237ec4b1070e)) (q (w 0x1a37fc06700c6 0xc5a26bc4d909ae 0x2e434444d981b2 0x1362381c3490e03) (w 0x10140d0470585be 0x1c2606a81028e0f 0x412385c533041d 0xcfc181470d816a)))) (q (q (q (w 0x117c0f9470f815a 0x1c4e06c8711862e 0xc5a38ac229076d 0x19c0c2471788be) (w 0x1c6e02582148e33 0x1c760ef84590971 0xe6238fc0cf03e5 0x8a41804721858a)) (q (w 0x17241b785d88e47 0xbac0ec84808e4b 0x31408d80aa8903 0x4c405381328e4f) (w 0x1ca6075810a814f 0x12da395c0ad021d 0x134085472d8816 0x1582398c0cf0e5f))) (q (q (w 0xdec24fc25b093e 0x1cd60db80908e67 0x112a367c6cf0d25 0x19c0804737858e) (w 0x1cee07581fa8e73 0xc5c39ec45b078d 0x1d06163824e8e7f 0x12623a1c4190989)) (q (w 0x125a3a2c4850636 0x6821f4c48b07d2 0x6d40e44747886a 0x1d2e1f284968e93) (w 0xee23a6c385099d 0x160c29e474f8436 0x1d2e245874a8a7b 0x1a923a8c2ab0879)))))) (q (q (q (q (q (w 0xf2a3a9c423084a 0x120c24c475588b6 0x1d6624185ec8eaf 0x10643adc15d0799) (w 0x1d7e02181108ebb 0x13123b0c1c10341 0x17a434247638946 0xfb433446858bba)) (q (w 0x1d9e16683a68ecb 0xf823b4c35b0745 0x9c087476b8456 0xcfc180476d8222) (w 0x122c1f286ba8edf 0x1dce16382508ee3 0x120c3a5477580ca 0x1dde3aa83168e97))) (q (q (w 0x18d23bcc49103f1 0x10643b1477b8462 0x1dfe1f083f28efb 0x123c1f084750999) (w 0x1e0e10d82508f03 0x1a3c2c1b50999 0x19412844e789ce 0x1e260d981f88f0f)) (q (w 0x12723c5c231062d 0x8c41e6478d87da 0x1a8e16386a28f1f 0x11123c8c15303ed) (w 0x6cc0fb47938832 0x1e5e04482ae8f2b 0x13323ccc4190f1d 0xfb424b479b8e0e)))) (q (q (q (w 0x1e7e0da87068f3b 0x32c089802b0609 0x1d5a3d0c47108c6 0x3ac0874757891a) (w 0x1e9625184c68f47 0x134c26784310e0d 0x134a3d4c48f0f4f 0x19fa268c4d108da)) (q (w 0x11439a44d3855a 0x10ee200843a8cff 0x105221ec4010879 0x10043a8441587fe) (w 0x10461fb84108e6b 0x592207c3f7081d 0x4fc0b44165827e 0x4fe09f816682d3))) (q (q (w 0x10a20b3c14103ad 0xfe421541d787f2 0x109e1fc84268853 0x52a1d6c3fb0759) (w 0x4f40a6414b827a 0x10ae078852a829b 0x1c5239dc48d0e75 0xdd414c4715890e)) (q (w 0x1b4624386d08533 0xeea3a8c3f90ea5 0x139400343bb827a 0x136e26d800689cb) (w 0x672003c4e3000d 0x148c0ce44e38a42 0x676293819c8a43 0x59a291c52d02cd))))) (q (q (q (q (w 0x14c40b345278a5e 0x14b62a4825a82cf 0x96a297c54b04b5 0x154412d45318a9e) (w 0x96e2a9825a8a93 0xeb22a5c5690759 0x15ac1d6454f8ada 0xeb62b383ac8aa3)) (q (w 0x13da257c585095d 0x160427144f78b02 0x14b62c0852c89c7 0x14421d6c5810759) (w 0x160c26d45118b06 0x14862c1852089b7 0x13ca297c5830a5d 0x15fc28944f38afe))) (q (q (w 0x146e2bf851a8a27 0x151a29fc57f0a7d 0x15fc29145478afe 0x152e2bf854a8a47) (w 0x672003c579000d 0x15e4298419d8af2 0x14062b185008a63 0x1502285c5630a15)) (q (w 0x158c2ae45418ac6 0x13962b184e48aa7 0x14da2a4c5630a91 0x14e428b45378a72) (w 0x140e29c85028a2f 0x13d228fc5390a3d 0x14e428644f58a72 0x14e630880148a1b)))) (q (q (q (w 0x52132c2650029 0x84c00a4217842e 0x86610c80148427 0x5212fc25f0029) (w 0x171400a426b84d6 0x158e30480148abb 0x522b3c6170029 0x184c00a45698c32)) (q (w 0x15b630580148ad7 0x522bcc5f30029 0x16a400a457f8c1e 0x160e30680148b03) (w 0x522c2c5dd0029 0x4c13740158b1e 0x36006826e8027 0x153a008c01104dd))) (q (q (w 0x50c2a8426f8286 0xeb60a183ac8a9f 0x7da0a1c1430a95 0x73c363454b8dde) (w 0x77c0a4855183a2 0x4c30a458f83ca 0x16a632e800d0022 0x5c42e2c49307b9)) (q (w 0x17ce11885e48bbb 0xc64173823309bd 0x10642f24609862a 0xbac109460b8bd6) (w 0x183e3cf84d08c1b 0x1b12308c21b060d 0x942309c2e305c2 0x57c36346178586))))))) (q (q (q (q (q (q (w 0x6fc0d0461982b2 0x197606884de837f 0xade15b82c104b5 0xb061fb83f90889) (w 0x10462a485710821 0x7c2362c41f04b5 0x1bbe06886c783aa 0xf2a3a9c45f03e1)) (q (w 0x56c0f9479f82ba 0x197606a865c8f57 0x110a3d6c0670205 0x12dc32f47af8832) (w 0x12d23d8c3f707fa 0x74c23047b387fa 0x1ede25384b88f6b 0x1eca2aac52d0aa9))) (q (q (w 0xec1e547b387ee 0x81c10847b98072 0x1ef625584c88f77 0x4123dfc2b3049d) (w 0x5d410047c180ce 0x1f1601081828f87 0x109a3e3c4ab098d 0x129425c47c98afa)) (q (w 0x34008856c8f97 0x13523e6c6330026 0x7043cd47cf88ea 0xdc41b585488383) (w 0xdc41b5854c8f37 0x1f4e21484448fa3 0x8ea155c2ab09a9 0x5740c047d58a8a)))) (q (q (q (w 0x19740b181f28faf 0x1f66294852509ca 0x1f6e149828f078d 0x1572390c1350e41) (w 0x7023eec0e501d2 0x1aba3efc48f085a 0x6823f0c3210906 0x3a408847858f0a)) (q (w 0xf1a3f2c06b0fc7 0x44a3f3c41b045e 0x13523f4c10f0082 0x19ca269c47909a6) (w 0x7dc0a987558eaa 0x8c43f5c67d019e 0x1fbe1d783b28fdb 0x42a3f8c2df0ce5))) (q (q (w 0x1fd606387f380de 0x1fde07780f10ab9 0xbd23fcc0d90629 0x107c26247fb8172) (w 0x34c06b84e68ffb 0x1ffe2a6825b0c12 0x8b414cc299053d 0x8c4127429f883e)) (q (w 0x13440da81a09003 0x200e0318740836b 0x8fa402c1290249 0xcc417a48078696) (w 0x128c23043318656 0x202e0e684609013 0x4ca406c3210745 0xc0a407c4d10376))))) (q (q (q (q (w 0xb541d24811890e 0x20560c483d89027 0x10bc40bc38109a1 0xe9c15381329033) (w 0x206e15883a4854f 0x134240ec43307c1 0xe24268481f870a 0xc84087442f885e)) (q (w 0x208e039810a9043 0xf1a3cec4830f39 0xc8424e4825882e 0x20a61af8300904f) (w 0x1ba2415c0ad03bd 0x3a408546e9826a 0xce619d8338905b 0xe9219dc4190f49))) (q (q (w 0xbac181482f870a 0x20ce1b083029063 0x20d615182a509a1 0x126a19ec35b0679) (w 0xd24179449b87d6 0x206e1b3881a906f 0x135241cc1ab03ad 0x11e4267483b8922)) (q (w 0xc7c24c483d8d26 0x11fc0fd483f890a 0x210e064810e9083 0x5a2422c1cb03bd) (w 0x1a1c0f948478a36 0xd8c03d81249093 0x21360de81a09097 0xc5a427c49303f1)))) (q (q (q (w 0x123c1eb485185be 0x9f4195825a90a7 0x82c10686a490ab 0x216606c867490af) (w 0x592017c02f02a1 0x216e1e383cb0356 0x9222eec3af0bb9 0x102415e84b504f2)) (q (w 0x93c07d839890bb 0x2cc05d84e690bf 0x44009858090c3 0x21522c0c5b5001a) (w 0x77c25b802109ce 0x7da431c1dd0972 0x19fe33f886581d6 0x4322a8c55103bd))) (q (q (w 0xc8c087486781d2 0x74401284dc90d3 0xbc40ef81e5039a 0x17761f385dc89bb) (w 0x144c06e87ab0295 0x144e294852509ca 0x10ea435c1a30975 0x772156c1bb055a)) (q (w 0x11e43c4443b90d6 0x12440d0878510d7 0x7cc01e83168f0b 0xdbc33a486d81ba) (w 0x21c610d83b490df 0x1aba439c4a508c1 0xcfc35a48758642 0x1a5634a831490ef)))))) (q (q (q (q (q (w 0x134243cc27b0491 0x1d0a43dc41706ce 0x131243ec4a306de 0x1a2243fc4a306de) (w 0x9041ca48818692 0x3b4036810a9107 0x16fc09e81dc910b 0xfbc370413d8282)) (q (w 0x16fe1f788268283 0xc1a370c2310dc9 0xa8c1d4488788ee 0x222e25484609113) (w 0x1052446c0710225 0x12242674287850e 0x21561fb8854911f 0xa7a208c3f70821))) (q (q (w 0x97416c429f86ea 0x11bc1ef42d985b6 0x12243ce42db87b6 0xa7e15a829e87b7) (w 0xf7e1a0834704b5 0x139c448c26f08c1 0x8cc11880db03d2 0x4f4189831503fe)) (q (w 0xbcc16f82211127 0x123424b489585be 0x22660ae81f2912f 0x1ce244dc2b1049d) (w 0x34c18b489d81b2 0x2286118889f85ce 0x1b12451c3250745 0xb9417384c509ce)))) (q (q (q (w 0xf1a362c13d08ae 0xb7430848a58462 0x402308c3130492 0xd40b248a781b2) (w 0x22a6069831482cb 0x22ae297856106f1 0x22b606d81d503e5 0x22be1a686eb05e5)) (q (w 0x4f426b84f10179 0x1a3c148824e9163 0xc7408948b3845a 0x22de21a84d4916b) (w 0x22e607480e50b05 0xf843a3c4010e8d 0xa1c1d848bb891e 0x8c128428785fa))) (q (q (w 0x8b43ff805d0202 0xbf609e80d90632 0x4400680130029 0x22241d140158b32) (w 0x22f61a483949113 0x36406d80dd1161 0x23060d58448917f 0x3823fec4570ff9)) (q (w 0x3860f881ef0072 0x230e25483730989 0x4f41b983750d49 0xb4c167800c918b) (w 0x119c23d8306918f 0xe6413a839688f7 0x1d4609e87509193 0x18622c7c13d0b1d))))) (q (q (q (q (w 0x4f426b4619827a 0x1e09e800689af 0x184a26dc13d09b5 0x4f42734613827a) (w 0x137e09e84de89cf 0x14a2272c13d09c9 0x4f414e4529827a 0x149609e8524853b)) (q (w 0x1482271c13d09c5 0x4f40ce4521827a 0x182609e8608833b 0x1972352c13d0d49) (w 0x4f43ec465d827a 0x1ffe09e87fe8fb3 0x137242bc13d10ad 0x4f42a844dd827a))) (q (q (w 0x218e09e88628aa3 0x144a430c13d10c1 0xacc352413d827a 0x232e24585fa8a27) (w 0x23362db831f0c49 0x233e06080c70c29 0x2346272851d027d 0xf2a469c5310ab5)) (q (w 0x139428a48d5846a 0xb0c22448d78296 0x34008858291b3 0x96a46dc6410026) (w 0x155c1a748dd89ce 0x8446b48df8a5a 0xc4a46bc1dd03be 0x9ba470c375045a)))) (q (q (q (w 0x238e118823310c2 0x22c234cc4db0d31 0xda42a648e5813e 0x5ac0d048e786da) (w 0x87446e416b83ee 0x1dae0a9876a91d3 0x23ae0e680d903e1 0x2e4067810f0b69)) (q (w 0x23b63448675015a 0x1962477c36f03fd 0xb141618599038e 0x23ce1f183d891e3) (w 0x100c20081931029 0xf6402583d68327 0x153240ac4030802 0x8541f048f58286))) (q (q (w 0x23e61e081ee91ef 0x225247dc15d03dd 0x23ea44ac4a306de 0x3b429c48fb839a) (w 0x57438c48fd81ce 0x9440a2874e91ff 0x1d3e20183ff030e 0x86c12682310f99)) (q (w 0x98c0c381450772 0x100c1ff826d04d2 0x71c00a85d100ca 0x2406131826d04d2) (w 0x240e06780b90201 0x54c0ae81f90bfd 0x118c2358065030a 0x98c0e380151202)))))))) (q (q (q (q (q (q (q (w 0x24062e8826d04d2 0x36405688690b69 0x17fc33a8689019e 0x134424883670c66) (w 0xd2435a8665099a 0x188c1c58401080a 0x100440f45b58cc2 0xe744768632920b)) (q (w 0x17a433284d106ce 0x100419f84b90946 0x1312476c6610c46 0x106425184491036) (w 0x198447689050cca 0x240432c85b50c82 0xffc1f983b28b6b 0x17fa320c4870806))) (q (q (w 0x101426684910fae 0xe3435a47d78802 0x128c20c84c50892 0xe941f982869037) (w 0x11241b382b1074e 0x19642438403098a 0x236a143c6610946 0x106433082871036)) (q (w 0x19040a287d70cca 0x9b413482630b6a 0x17444808659077a 0x16d620586a4850f) (w 0x364320c15d0dcd 0x206e20c83cc8faf 0x54c0fb80cf0e7d 0x1d742ff881b9036)))) (q (q (q (w 0x10642e886330462 0x1332480c9010cb2 0xa1c48086650912 0x612143c401080a) (w 0x130c0fa490182ba 0x241e23183b2920b 0xb24484c40b0895 0x3741c288db11ae)) (q (w 0x17a40e6867d01b6 0x12441b386330bfe 0x9a413184cd09a2 0x1014200817d04da) (w 0x9b413481c3002a 0xa1c0e2865904c6 0x8c4124490b8cc2 0x70c3518014921b))) (q (q (w 0x1964131826d04d2 0x242c3328287038a 0xa1c1f2864c850f 0xf5c40a82149217) (w 0x100c13484011216 0x242e143864d0916 0x29a487c48f0999 0x67c0bc81c30122)) (q (w 0x11c099409184d2 0xd9c04880a7808a 0x244606c88488123 0x174403181c30b31) (w 0x1742489c6f5049e 0x51443849158e32 0x17440338187049a 0x196416385990386))))) (q (q (q (q (w 0xffc48982b108a6 0x2122229c22b0802 0x17fc31980d90122 0xb6c1eb81530926) (w 0xa1c326840308a6 0x9a413685810802 0xd9c053409184c6 0x54c0c7884902f2)) (q (w 0x114e2ff80d9033e 0x51c057820b0279 0x842f481cd11d6 0x5540338187114e) (w 0x19941fa81c30ba2 0x1004143864d121e 0x19c3c14871880a 0x147418382bf027e))) (q (q (w 0x139c272836104b6 0x2bc05a820d0c46 0x2b41fa88eb0172 0x1e0c03188a68f07) (w 0x11c423182870bd2 0xc541728849007a 0x1e0e06c8319045a 0x61c15e80210d89)) (q (w 0x1964033874f114e 0x16640e181c70ba2 0xc6418a803d0f06 0x243c33283f51092) (w 0x101420082870c9a 0x17fa362c46301b2 0x9a4136858110e2 0x114416b478384c6)))) (q (q (q (w 0x9a41928361074a 0x1e0c48a487184c6 0x1b141b388710386 0x17fc201845307c2) (w 0x24420082870c9a 0x9a413685811216 0x63c48a46c584c6 0x1b143e6478382a6)) (q (w 0xc9c131826904da 0xf8c32646c59216 0x19ec3114871850e 0x86c1dc84870bd2) (w 0x19c0c3824d028a 0xb1c2cc81c30ba2 0x8ac48988710cb2 0x17fc20183ff0d8a))) (q (q (w 0x9a413685810122 0x121c476467b84c6 0x9340a2821b0772 0x17441d48067030e) (w 0x196416385990386 0xac433d840307fe 0x9a413685811226 0xa1c32683e304c6)) (q (w 0x19822ccc22b0122 0x19941d4833f0d6a 0x1744033874e8d8b 0xac422882d70386) (w 0x114c1f084630d8a 0x243c201826904c6 0x101420082870c9a 0x160404885990f9a)))))) (q (q (q (q (q (w 0x19ec131826904da 0xbf41a5866088a3 0xb941fa88f1072a 0x19941b780d9062a) (w 0x1004143864d121e 0x114446d8633080a 0x9a413685810bfe 0x240c31142fd84c6)) (q (w 0x11ac24382010bd2 0x9340a2821b0772 0x8ac1ff8067030e 0x124c201878307c2) (w 0x174420082870c9a 0x98c134826d0b02 0x244a228c2fd0122 0x71400a8659058e))) (q (q (w 0xf8411584510386 0x9b42c080910f06 0x100c200826304d2 0xa1c32682fd0926) (w 0x51448383d88123 0xbf60c2818702a6 0x11460f9845f09b1 0xed41d884630325)) (q (w 0xbf20c9c40307fe 0x71c00a83ff00ca 0xa1c32681c50ba2 0x98c134826d0806) (w 0xbc1d842fd8802 0x118c20183ff0766 0x62448343b187b2 0x92411582db07ae)))) (q (q (q (w 0x10040c9821b058e 0xa1c326840307fe 0x9b413481c3002a 0x5617e865904c6) (w 0x7ec06788510c65 0x2054311822b02f2 0x118c235848707ae 0x54c0c081450766)) (q (w 0x100c2e883ff033e 0x100400a83b10802 0x56143864d0806 0x23120c4c2e708c1) (w 0x27c44981f10416 0x64e25183f505ce 0x4f4431820b03fd 0x1ad425b827d0326))) (q (q (w 0x64e25181cd07ea 0x64a0cfc14308c1 0x5240a38633053e 0x1964330815b02aa) (w 0x7340ee86f710e2 0x1cc40f94193802a 0x1bdc0568193030a 0x1f320c9c1cd0122)) (q (w 0xcc10583bb115a 0x7cc0f781470292 0x9a41318181030a 0x7be0e683f504da) (w 0x11820c9c1930ba1 0x243c33242638982 0x193420084050326 0x21942ff4193850e))))) (q (q (q (q (w 0x42a0c9c0910326 0x1a5a134c0eb018e 0x242136c53911fa 0x17440c2804d04d2) (w 0xf4c0bb826d02a6 0x54143864d0326 0x133433240918122 0x17fc200840503de)) (q (w 0x64c0a983d30122 0x54143864d0ba2 0x64e06d83148123 0x193400a83e70121) (w 0x1d7a00ac5e9050e 0xd841d24047808e 0x7be17283128123 0x7e2134c6790ce5))) (q (q (w 0x136c34d426d88d6 0xbf60a48186850f 0x1dda1d8c2310ea9 0xec21e9c23901ba) (w 0x12443a643f582ba 0x1006033818687ff 0x5ea201c0b30d31 0x15f20c6c043031a)) (q (w 0x128c25b4405853a 0x8c442f831888a7 0x139428e45398586 0x5743cc459990b6) (w 0x17a60ae878e8ba3 0x17fe339845b1149 0xb0c311c36f0729 0x19360a281868c67)))) (q (q (q (w 0xe5232cc0b90e39 0xdbc3f646618686 0x19e605788dc8ccb 0x131233dc1cf03b9) (w 0x237234bc3710846 0xdcc189469b86e6 0x138c2b746c585ca 0x1d3e46f86b48e63)) (q (w 0x1c9a165c5550595 0x155617581d901de 0xaec12882790735 0xa3c3fe83128e4f) (w 0x1d7e285813a8eab 0x143409d47838a52 0x19c128479984b6 0x1ff613c82750fdb))) (q (q (w 0x137a40ac1a70309 0x112a428c52502b6 0xd2435a48658586 0x129419584b490e3) (w 0x19d407b86889127 0x34c06b84e691b7 0x23c625384b691db 0x108429248fd8d4a)) (q (w 0x14c42ad83529207 0x241e11984de8ab7 0x156a485c233049d 0xd4228490f84f2) (w 0x462228c0d9006e 0x148428c4205840a 0x245620488de9227 0x102425a82750885))))))) (q (q (q (q (q (q (w 0xa4414a8248922f 0x244e489813e9233 0x139a457c2df115d 0xb1c460491b8442) (w 0x247e0158300923b 0x219a391c0cd0e45 0x54c1e6486780d6 0x1d0c22a83c89243)) (q (w 0x6bc22449238832 0x249e1b4825a924b 0xf4a494c0dd09bd 0x6bc1e4492b82c6) (w 0x1c27d492d834e 0xd2425c40e181c2 0x24c6038810a925f 0x24ce02880d70201))) (q (q (w 0x112249ac03d0309 0x239249bc29b0522 0xb7c33a83130076 0x24e614a831691cb) (w 0x139c49dc239062d 0x149c230493d91da 0x11820cdc3fd0336 0xa5c3b14527865e)) (q (w 0x25061ba8313127f 0x24d2409c3851025 0x23b4273831700a2 0x66e1fd819a926b) (w 0xf7a3e5c3450f95 0xe3c1b680ff11da 0x60a4a1c2df05ea 0x65c0b34945807a)))) (q (q (q (w 0xcbc0c38461029a 0x19c11687ff0a2a 0x36447684e504de 0x9e418980d701a6) (w 0x34c06c80070336 0x6540b4416781ae 0x5360c3814d030a 0x59e189823102cd)) (q (w 0x146428a82310299 0x2dc07c84db09ca 0x251e22186568337 0x139428c85150299) (w 0xe8431f494989b6 0xc5c12181009297 0xe3c00e8104929b 0xb7c17b82f51286))) (q (q (w 0xb7c4a682f69287 0x253e19f88a2929b 0x25a4a8c0130b09 0x73c29481850352) (w 0x4ec12c832f08c2 0x61c0a3835300ee 0x41411882410a9e 0x157c27281670486)) (q (w 0x13b426d850711da 0x35c18980d309ae 0xbd417b82790cea 0x1a44331407785be) (w 0xc941fc863f0ec6 0x1dc1a2822d0ffe 0xbd417b833f04f2 0xc4c07a82ed092a))))) (q (q (q (q (w 0x8b412d407785be 0x1d3423c81fc812f 0xf143b185f10922 0x17bc0c2814d02a6) (w 0x2e407c85db0bc6 0x139428c851500ee 0x34c06c80cf09b6 0xb7c189867501ae)) (q (w 0x2dc11082f680ef 0x1de16f807702cf 0xac4148894b04b5 0xc4447686f5064a) (w 0xbb44a6836701ea 0xbdc13c833f0662 0x1dc24a82df05ea 0xd9c17688a28353))) (q (q (w 0x22bc12d42418bc6 0xf161b983750946 0x13b614a82910de9 0x20d4006801112a1) (w 0xc941d382410506 0xbb419483730be2 0x90600a85e306ce 0x13b62f384ed04b5)) (q (w 0x904276825306f1 0x17bc1e2856501ea 0x2e405885e7126a 0x1dc24a82df0352) (w 0x1dc16f816680ef 0x59e1a485ee80ef 0x3640cd82df05ea 0xc4c33a80d701a6)))) (q (q (q (w 0x23b404b419b85be 0x25c01281e4812f 0xd041a383490cbe 0x66c05c82f505ee) (w 0x66e16f86750626 0xbcc13d84bb0bdd 0x2c449a825b07be 0xb7c2f38943016e)) (q (w 0x1dc0cd836906da 0x250c1a4865e8163 0x66c05880b905ea 0x175a03bc2df00ee) (w 0x9e42e78097068a 0xbdc33a83130442 0xb7c2e080b905ea 0xd9c45140b180ee))) (q (q (w 0xcfc17685cb0162 0x1dc2e080b905ea 0x2c624a80f505be 0xbd405883490bad) (w 0xb7c03b85c10172 0x143c28d814c8163 0x61205bc52d0a9a 0x5320cdc46103d6)) (q (w 0xeb4137850f0a3e 0x118419780b68353 0x2de4a480a30352 0x66e137832f0335) (w 0x7ae110822d11b9 0xb7c110822d016d 0x1fc4121803b04f2 0x2de33a82df0626)))))) (q (q (q (q (q (w 0x8840f584e70335 0x36c118824305be 0xc4c05b82790076 0xbd417b867505be) (w 0x149205bc5e705be 0x643e2419b908e 0x6401081868483 0xff41fd8460875b)) (q (w 0xc4c01d869889db 0x1f1610e825a8a1f 0x143e33a82df0a1d 0x96a201c0bb0805) (w 0x82c35647f18952 0x1a7c0a383bb03d6 0xc4c01d81cd01b6 0xbd417b82790cea))) (q (q (w 0x238c44546ad85be 0x2cc16f821d03d6 0x228e0118948908f 0x1ab634f81490d59) (w 0x1a6249ac243030d 0x1ef24a5c03b0176 0x51c1dd47bd8416 0x844a443bb839a)) (q (w 0x1340a981830462 0x2b42ed810b03ee 0x904273826e9293 0x7b40f48461077e) (w 0x128c0ff87631292 0x2dc2d285ef013e 0xc4c01d80cf0162 0x77a0f4c67505be)))) (q (q (q (w 0x1d8c32f494983a2 0x5240f2495187f2 0x254c4a4850e92a7 0xb7c189803b0806) (w 0xeec0ee450f8cea 0x36c35680bb0f7a 0x7a44a8850f039a 0xb7c33a83130076)) (q (w 0x6ac22341e98162 0xebc4294447830a 0x1812287c3e3085a 0x11840e586710d26) (w 0x7ac2a7832f068a 0xb7c0a484e50462 0xbdc06781e504f2 0xb7c189803b05ea))) (q (q (w 0x8b429646ad8cea 0x254613c83530aae 0x2556116823111e9 0x153c230495788c2) (w 0x1ab64a486ac92b3 0x13b424881cb03f5 0x33c35685fd0cc6 0x7a416f80b70cea)) (q (w 0xd341a2854c8d5b 0x17f43c2866292b7 0x90c451495d802a 0x27c4a548a38462) (w 0x1a624afc3131297 0xc4c01d8961813e 0x5a24b1c67505be 0x8b4118825b0a3e))))) (q (q (q (q (w 0x2c41d6896282d3 0x153c29346ad8d5a 0xbd417b827903d6 0x8c416f81cd09da) (w 0x1b0c0bf825092c7 0x2ec0a4869e92cb 0x259c272896292cf 0x9d4103896492c7)) (q (w 0xbc41978353095e 0x5540c2432f8abe 0x87412d84ad027a 0x51c19782f30486) (w 0x77411681cd05be 0x1f14179432f839a 0x1184197895b094a 0xb7c0e684ed11c6))) (q (q (w 0x259c26f84e7045a 0xcbe06d80dd12c6 0x12ea041c1ad0105 0x239405b41ad84f6) (w 0x7a416f8313065e 0xeb435686750162 0x7a4189832f016e 0xcbe16f86ad0cea)) (q (w 0x7aa256c88305e5 0x7ec2fe46ad9292 0x192c0e581cd091e 0xbda441c66309da) (w 0xd1c1ef88610d5a 0x252611682df0682 0xec0678883095a 0xb7c33986750626)))) (q (q (q (w 0x23920f4c32f03d2 0x7a405b80b1075a 0x543b0866a816f 0xcbe11986ac83d3) (w 0x10b40fe804502f5 0x133c26884790862 0xcc12746ad8922 0x87411981ea9107)) (q (w 0x3ac356813291cb 0x251601b89448d5b 0xc5c01c80330305 0x1d843344945928a) (w 0x9ec2254963802a 0x6124b2c2b704b6 0x152c0bd4969809a 0x7dc0998045036e))) (q (q (w 0x2c42dd860501d6 0x11600a80b706ce 0x135a4b5c699062d 0x25442ab831701b6) (w 0x2924a8c27906a6 0x36c18b496d81b6 0x254447384df065e 0xbd417b833104f2)) (q (w 0x73443684ed12ce 0x81c257432f85be 0x1b0c1e6826f08c2 0x5fc0ee4207839a) (w 0xa4414d824f040e 0x15940e68379052a 0x105c2688670840f 0x238c2a7815d079a))))))))) (q (q (q (q (q (q (q (q (w 0xd9c103833308c2 0x73405984e510c2 0xdd43e244af85be 0x73427684af06e6) (w 0x81a257c86105be 0x2242103c86105be 0x7c40ae87c58982 0xc44124489183e6)) (q (w 0xd4c13a82071122 0x157c25782f30656 0x259c05b832f10c2 0x11416f81cd10da) (w 0xf7c10e82f2840f 0x137c103836d11ce 0x2dc19780b310c2 0x73443684ed12ce))) (q (q (w 0x103a022c04505be 0x83c3d24207926e 0xcbe0cc83f912ba 0x14d419781eb12d5) (w 0xb7c0e881cf000e 0xcc417a834d03be 0x6120f5c2df05ee 0xcbe352805502ae)) (q (w 0xd4e1488883062d 0x1ec419784af852a 0x77c4a28147039e 0xcc417a834d03d6) (w 0xc5a0f5c95305be 0x76c4a28699126a 0xcbe05980bb05be 0x137c4ad86991271)))) (q (q (q (w 0x2cc05d82df128a 0x76c19782f30f62 0x1182197c1eb05be 0xc5c47288e30666) (w 0x13b405980bb0d32 0x10b4479455f85be 0x133a216c48f075e 0xcbc2af48838922)) (q (w 0x12bc455455f83d6 0x1f2c0d682df09da 0xcbc178855f0d6a 0x2c405b804503d6) (w 0x15c4371840e9123 0x9ec2a4823300aa 0x22441b683690976 0xbc42af8945028e))) (q (q (w 0x11419784ed03d6 0x157e16f80b1016e 0x13ec14a80df062d 0xb7c430800704b6) (w 0x932003c0b30176 0x1c448c23300aa 0x157c179832b069a 0x2c40f5832f09da)) (q (w 0x7ae16f8045016e 0x13b4178891912b5 0x21b437b80b309be 0xcbe4b382df039a) (w 0x12ea0d6c1ad04b5 0x7340ee8147040e 0xbcc3e581ad04a6 0x1bdc4308573065e))))) (q (q (q (q (w 0x21b42768045016e 0x1160f582df039a 0xc5c3c582430299 0x6b61b68646829b) (w 0x7ae25f841912b1 0x1540c28039062d 0x532197c233040f 0x53604f85150a3a)) (q (w 0xb7c34c88a3062d 0x15240a684bf8046 0xb7c011821d065e 0x147602285ee829b) (w 0x17942f984170eb5 0x36c363455f89a2 0x7560ea82630d8f 0x98e16f854f1236))) (q (q (w 0x139c012801d0305 0x57413148a3915a 0x105c26842639146 0x6823adc75b11e7) (w 0x5436841a1802a 0x152e00a854a8da3 0x32365c0150d95 0x540df400d802a)) (q (w 0x4600a8010837f 0x1d82009c0150025 0x540da4761802a 0x1e1600a8784836b) (w 0x231a426c0151099 0x5437848c7802a 0x5600a816a8de3 0x11820b5c2411161)))) (q (q (q (w 0x90405e47bb8f76 0x1eec363491b915a 0x228c27381550142 0x50c19785370046) (w 0xdbc1b6825b11ce 0x1ecc32f47bb86d2 0xb7c10e87ba9147 0xbc4451817d016e)) (q (w 0x11403b88a3029a 0x5f405b836906da 0x1ca430347bb85e2 0x20dc28e48a38b7a) (w 0x1eee0be82df0f76 0x1dc3d987cb0299 0x11425782f10a3a 0x12be16f817d016e))) (q (q (w 0xc5c23082430351 0xb7c25f809f0142 0x8c0be804500ee 0x11405b814d0666) (w 0x6a6257817d00ee 0x12bc0d489611271 0x11401185e7016e 0x6a616f817d00ee)) (q (w 0x13c42968295040d 0x1400080bd0bce 0x255440488aa817b 0x22c418b80a1052a) (w 0x179c05e83ad12c2 0x6a4179832b069a 0x1dc02282df0a3a 0x2f63dd817d016e)))))) (q (q (q (q (q (w 0x6a606e8233062d 0x1ad445583330971 0xb7c45f8317052a 0x1eec0be8045016e) (w 0x1ecc01182f1017a 0x5f402285ef05e2 0xd342f74207843a 0x22c2121c32b1156)) (q (w 0x50c0ad81d5075a 0xf144ad84f51236 0x2dc03b804505be 0x2dc12185ef02fa) (w 0xbcc3dd817d008a 0x2f616f80bd040e 0xa5414882070491 0x2f60be80b7017a))) (q (q (w 0x2f20eac4a70f69 0x2f60be80450bce 0x134409986ad0559 0x16942ed85f101d6) (w 0x1342f9824c840f 0x16942ed80eb0216 0x81c1b98375029a 0x2dc1b3804500ee)) (q (w 0x2f41de80ad02fa 0x11403b816a829b 0x57445683d302fa 0x1142f3814d017a) (w 0x342c240bd82fa 0x21408e811b029b 0x162c358812f05a6 0x22cc18b8065019e)))) (q (q (q (w 0xb7c455828d052a 0x179c2f180b706ce 0xe940be80450be2 0xcc419f834d0bc6) (w 0x11416f888105ea 0x2f40be80b706ce 0x5ae0be80450bde 0x682103c0f103ed)) (q (w 0x90e0fb8133036e 0x16942ed833181d6 0x1524197826287a7 0xdd41b982df078a) (w 0x179c1a6817d016e 0xb7c34482f707a6 0x2f41b3804500ee 0x14740be80b702d6))) (q (q (w 0xcc0c2404582fa 0x2de42b88aa80ef 0x15fa05ec0130acd 0x5ae00680130022) (w 0x98e02280b10b45 0xcbe2f887fb0b79 0x21841e9c1cd10d9 0xb7c0da832e895f)) (q (w 0x440a6432f86ce 0x10c40d0414d8026 0x13c127443189a2 0x21844728137009f) (w 0x12fe05989650a1a 0x7341e9843b11ad 0x170405987850b86 0xb7c2ec85d705ea))))) (q (q (q (q (w 0xd9c0da44f5808a 0x14760e2866a8a1b 0x8fc1c884bf0be1 0xbcc07a836d06d2) (w 0x143419784f50a3a 0xd4c26f432f85be 0x102c29288ab11ca 0x12ec0d28333094e)) (q (w 0x17c405981a10972 0xbcc011832f043a 0xb7c28686710a3a 0x20f2197c68909ea) (w 0x4ca199c49101d6 0x3ac349882309a6 0x15721a9c491110a 0x169a25fc00d0026))) (q (q (w 0x12ba269c5db0172 0x1ee442d44f585be 0x1ab622c81dc8a3b 0x2f23dac29d04dd) (w 0x4fa05ec00d0022 0x2e42f147bb8786 0x1ab425c47cb8b5e 0x202615681328d5b)) (q (w 0x18f2411c48f116d 0x7e40a98171079a 0x124445582950536 0x20f60678692906f) (w 0xcac1a4834d1155 0xa54436c32f10b7 0x21342e047058e0a 0x211441b4885808a)))) (q (q (q (w 0x1f2c38285f90656 0x172c1a688850b5e 0x20de1978349008a 0x160a295c0ed0a55) (w 0x160a458c0c1018e 0x46c090808b1262 0x33c09781330342 0xb7c4368295062e)) (q (w 0x20dc02285cb06ce 0x18f241bc32f0692 0x8144b6486d8bba 0xbdc01284df0d8e) (w 0xf4c0e684f503c2 0x16ea102c50305be 0x16ea281c8850172 0x156a281c5031286))) (q (q (w 0xbdc13c832b035a 0xcbc28187cb05be 0xd4c2eb41ad906e 0x81441b860486a7) (w 0xdb41ef83470a9a 0x140e442832f0656 0x31c2eb842b0acd 0x11428183530182)) (q (w 0x191c1b38837035a 0x218417b41ad906e 0x22ac1bc82790aca 0x17742d843538656) (w 0x1e1442685c28857 0xdc1a94503808a 0xd4e48c82510492 0xac41a982f103bd))))))) (q (q (q (q (q (q (w 0xb7c1c5833f074a 0xcbc4428503039a 0xd4a0d6c1ad06ce 0xcac455829109ba) (w 0x1eec2304353869a 0x5c41e6865489bb 0xc5c06781f702a6 0xb7c42d82950536)) (q (w 0x6b42ec8607065e 0x177432a4503808a 0xa541a983168acb 0xb7c2f883d31156) (w 0xcbc1a4834d0656 0x19c40d685030e0a 0x236c34c41ad835a 0xc4c1cb80230076))) (q (q (w 0x19d4344809f05e6 0x59e0d6816705be 0x19d426980cf0029 0x16ea197c2631102) (w 0xb7c19783538ff6 0x33c00a8604865f 0xd2413184d38cea 0x59e0d68167065e)) (q (w 0x1692197c2df0959 0x12b60d6816710b2 0xc4c2568949065d 0xb7c0b3867501ba) (w 0x2b44344167835a 0xe2c24a82ed0d12 0x175a197c675019e 0xcbc1a4804509a6)))) (q (q (q (w 0xc4c4a485ee895b 0xd2416f867501ba 0x6b40b384ad065e 0xcbe067867482cf) (w 0xcd2256c11b025d 0x8c443644d3894a 0x21642fc83130456 0x172c0d682df0b5e)) (q (w 0x21a2281c167008a 0x1254176852b1162 0x14ae19780450b96 0x17e40e6882b10d1) (w 0x1254176832f0a56 0x22140b381ad0a06 0xe1440781a082cf 0x23944718872865f))) (q (q (w 0x140e116895b05e6 0x19d4197c0cf065d 0x12fa0b3c167035a 0x59c2f844bf8022) (w 0x8ac11885648a57 0x181c18980450bb2 0x137c281456585be 0x36c1e981cd0176)) (q (w 0x19d416f85650626 0x140e0b381ad0a56 0xbdc17a834511c9 0x159406d83130a06) (w 0x59c0d6867505be 0x11220b3c1670ce2 0x69c09f41ad883a 0x14ae45686c70a07))))) (q (q (q (q (w 0x213a2b2c34512ad 0x83426e470582e2 0x13060f881f30982 0x80c23083bf0a9d) (w 0x20b21dfc4a3098a 0x39425644dd80da 0x4fe0d5813e895b 0x88417b80190499)) (q (w 0x203e11088e88f77 0x932416c421098d 0x20de11983170066 0x159242dc27504a1) (w 0x222a2b2c2df0946 0x12a42ad487384de 0x1ca2440c2370e86 0x1c13a8251009a))) (q (q (w 0xb7c41b82f7015a 0x3d40b38373110a 0xbdc1d187ca8e53 0x59c1b7836705be) (w 0xbb424a8325067e 0x1c1a686048f97 0x221416f883705ee 0x1f2c39480f506e6)) (q (w 0x1e16f82f302ce 0xcc2394c1a303b9 0xdcc48747cb86ce 0x20de0b3836f06ea) (w 0x159647281d10ac9 0x42c25680710af1 0x7440f1488b89ba 0x3042bc8031101e)))) (q (q (q (w 0x1cb40a5888b018e 0xc5c06781c50c02 0xd9c02282210aca 0xdcc1ba84a3115e) (w 0x22140b383c50a2e 0x1c17887cb05be 0x1f2c30281670d6a 0xc5c067824283c7)) (q (w 0x22bc1b983670aca 0x1112121c2df0946 0x90c00343c58842 0x59c35a8167110a) (w 0x90c41b80068487 0x78c16f888506a6 0x253c3fd40078486 0x78c00385f90b4e))) (q (q (w 0x221424a82df05da 0x1e0b3836f06ce 0x98c1b383310b85 0x256a003c045000e) (w 0xbcc05980bb09be 0xefc10741e385ee 0xd1429785490a66 0xa5c0d784a3115e)) (q (w 0x1ad416f83130ec6 0x90e003816703fe 0x156a131c1710ca5 0x2e44a5435390e6) (w 0xb7c33a82f70626 0x7da1dfc007110a 0x59c4b1888104c6 0x19d4067838b04f2)))))) (q (q (q (q (q (w 0x19a2131c2df0626 0x14843854517838a 0x90c00382628ab7 0x17742bf4263877e) (w 0x2743b6811100da 0xc8c06780f50d32 0x125417682210462 0xec1158263077e)) (q (w 0x1c33a82df0626 0xd043ff842a8e17 0x2384115823110da 0x9e411082df0626) (w 0x1c1df82630e16 0x90e121860502ce 0x19d2131c51b0a99 0xbd43fd800712be))) (q (q (w 0x90e442824305be 0x22bc0f183450ac9 0xefe16f88e10946 0xec44281670bae) (w 0x90c33a82df0626 0xbd2215c007008a 0x2c4442842b0806 0x19d416f83130076)) (q (w 0x1f12003c0070486 0x8c426081f10a3e 0x2c60e682df0622 0x96c121c2750491) (w 0x1eec06d84e7101e 0xf4c02280b1062e 0xdcc442800705be 0xd4a058c16706ea)))) (q (q (q (w 0x4fc2654353839a 0x20c04c413f8d86 0x9fc1288069027e 0x146409c835304ea) (w 0x136c277850909d6 0x2ec27a84df09ae 0x8c4470804505ee 0xf4c3478167077e)) (q (w 0x221433a80db05be 0x139c4394069800e 0x8c40348221101e 0xf4c0e6816711c2) (w 0x19d406d868f05be 0x1532034c007110a 0xf7c1a38341040a 0x59c16f88e100d2))) (q (q (w 0x2c4003888510b2 0xdcc1ba880e80d3 0x2cc1e982f302ce 0x1c16f806905ea) (w 0x211c3474083910a 0x1a417982f50106 0x59c16f83d3039a 0x192a003c007110a)) (q (w 0xfec1fc88a50e0a 0x11840e685fd0396 0x22141fd82df07fa 0x1e00380450b9e) (w 0xf62022c6d90499 0xfbc35540698e6a 0xb7c3c540838906 0x2c615681308133))))) (q (q (q (q (w 0x1b7209cc34905e9 0x3a430a413f87d6 0xe0c2d4416781ca 0x9d61c385a8840b) (w 0x15e213fc2770491 0x1b43f142f781ca 0xd1e1f8849c8683 0x239a1a9c3491129)) (q (w 0x122c24d43bf89be 0xfae20c88a487bf 0x16121f8c4090b69 0xd8c00943fd81ca) (w 0xb7c179440386b6 0x17ac351858a8857 0x17940e2848b837e 0x120c04185f1027e))) (q (q (w 0x162a041c0070bda 0x2304468449b837e 0xdf41c085a88983 0x9d61c482748997) (w 0x402275c063049d 0x105c16d44ef80a6 0x147e219821489eb 0x159620c82310e7d)) (q (w 0x15a217bc0e905ed 0x1c722bcc0e901ca 0xd1435245b5815a 0x1cc42074675869a) (w 0x1aae16188bc8d1f 0xea2058c48f0161 0x2c43a646d985a2 0x20d42d484b10672)))) (q (q (q (w 0x13441d183a70506 0x47409240b1870a 0x1c2e28d88e68673 0x93a27ac22b09e9) (w 0xc841d34731858a 0xeee0a483ba8f77 0x17ea3e2c0dd1275 0x1b7624b86dd091a)) (q (w 0x1b8a0e0c44d0381 0x4d4030444d80ca 0x1bcc0bf810080c3 0x2e406c81cd03e6) (w 0x1ce605c87388de7 0xf623e5c08b0341 0x1a41ee4435886a 0xa9e1c182a680d3))) (q (q (w 0x123c0d086f10869 0x13d60a984f4886b 0x4421f1c3e30fdd 0x9dc20846f181d6) (w 0x14602881028823 0x1b8a3f1c6730c9d 0x202441d47ef80aa 0x1ec14547fb81d6)) (q (w 0x20260a381dc80f7 0x185241bc0550309 0x6ec47b484780d6 0x632045c08f0116) (w 0x3ac17b418d8366 0xfc61fb83f085ef 0x14aa045c1b70115 0x82c3e34005800a)))))))) (q (q (q (q (q (q (q (w 0x5a611981688a57 0x25523aac2910ea9 0xb044b2485987f6 0x21b615083d68583) (w 0x21ce15e805f11b9 0x802440c373101d 0x812442c46d08f2 0x21cc126420586fe)) (q (w 0x101421448738492 0x222e08e812e880b 0x1e2244ac14903c1 0x4323c4c46f08fa) (w 0x23c0bc48af80de 0x11bc23e81fa811f 0x213c23e843482f3 0x3a41fe443582e2))) (q (q (w 0x22ce06b831487fb 0x68245bc2cf0741 0xbf426d48bf82ea 0x231c04d48db8a0e) (w 0x4ca04dc11d024e 0x236c09d41278112 0x1e603c809a918f 0xdcc17284a90669)) (q (w 0xcd60e781de8137 0xc62254c4f50d29 0x13d606e81f3007a 0x89400880130425) (w 0x14c08146958452 0x237616e831491b7 0x142471c2730499 0x35c46d405181ae)))) (q (q (q (w 0x7340a3813c91b7 0x13e163804e827b 0xdcc472c2e50629 0x135c27880be91d3) (w 0x1124206890289e3 0x10362a682bd0896 0x23de278802103b9 0xc520c9c2e70325)) (q (w 0x240e278896105ce 0x1b0a487c09f09e1 0x160a48dc20d02aa 0x1852498c0c30196) (w 0xa9400849358452 0x3743d549398502 0x132418681ea8f57 0x82c25587c703e2))) (q (q (w 0x7343d583bb09ca 0x1f1e14e87c883d7 0x1f260e688f70ded 0x1cfa47bc2e90605) (w 0x116c18948f391e6 0x18606c80609277 0x232a4a1c0630b39 0x18c39848cb891a)) (q (w 0x252623b82fe8e63 0x1c4a4a5c87b0e7d 0x205a389c15d0462 0x36447944398872) (w 0x253e18f849c91e7 0x25461668383074d 0xc624a9c0d90205 0x23ce06c88f306ce))))) (q (q (q (q (w 0x18424aac20b0a51 0x64c27849578462 0x1d0c22b867292b3 0x257e162859a92bb) (w 0x17324b1c177109d 0x234c1aa49658866 0x234e02d88ec86ab 0x109a4b5c05b0e19)) (q (w 0xfca213c4c5035e 0x5141dc83b5075e 0x112c0c3821b080e 0x14ea3c3c0650f0e) (w 0x147418c496d89ae 0x25be339823108b6 0x251a494c0db1251 0x88a4a3c3f707f2))) (q (q (w 0x25c61278249003a 0x25ce4b8853f11cd 0x23ca4bac0210295 0x2bc27349778462) (w 0xc2c1e34979816a 0x20e41e5497b88b6 0x8c437d483992f6 0xf34067879092fb)) (q (w 0xba437e497f8e7e 0x26062f988f28dfb 0x22a23a9c7530f15 0x22842cc48a985ce) (w 0x8e439f45998462 0x7b41e6423981ae 0x1c6c1ec49838e7e 0xb0c4a3471b87ae)))) (q (q (q (w 0x11ac34949478cae 0x261e34a82fe930b 0x26261fd83f9078d 0x13c2428c15510a1) (w 0xe824c5c4df12b6 0x22da4c6c37f06b2 0x9ec20748b78706 0x1f6c148893a931f)) (q (w 0x214432e81f29277 0x26460e680af016a 0x6824c9c3850369 0x118c13647c38f86) (w 0x26561be888284db 0x1dfe11584170efd 0x265e1d788bf07c1 0x235a37ec35d0df9))) (q (q (w 0x6407f49998816 0x20c354499b8206 0x12c216499d8bc2 0xd7c17f404b8a1e) (w 0x2564481499f8d2a 0x25661a1825a9207 0x1e1a4d0c37511bd 0xdbc4ae49a3858e)) (q (w 0x269e1f283b6934b 0x26a61f28483112d 0xd9c1b783330c55 0x3ac3c883b09357) (w 0x1e464d589a90c3e 0xc84353846b03f5 0x1e4430e49a9891a 0x1e4630d80eb1352)))))) (q (q (q (q (q (w 0x26a625384a507e1 0x1d5a4d5c3670761 0x9b424c49ad8642 0xdcc339426d891a) (w 0xcac189449985ca 0x9e412149af85ca 0xdde24f83768487 0x92224fc1ed0cf9)) (q (w 0x3823edc7db045e 0x3860e680b30176 0x26c605982e305e9 0x19da4d9c22d0631) (w 0xc0233bc21d0812 0xa0c1d149b586c2 0x26e61b083a2936f 0x22ca4ddc3590745))) (q (q (w 0xd3c27282e506e6 0x154c05a80b9015e 0x26f620384b69167 0x19da4dfc4090969) (w 0x6e421e4677869a 0xee20dcc3dd07ae 0x2b43b743d7882a 0xf5e0a883d6882b)) (q (w 0xf5a21ec3210d4d 0x10fc24186cb07de 0x1dbe12f82130432 0xf5a4e0c84d0ab9) (w 0x97c1098219087e 0xc4a109c9c102fa 0x84a10cc2e51126 0x1f340038563090e)))) (q (q (q (w 0x1854135825f04ca 0xda41ca42138ede 0xc744da425f8586 0x158e22b831687af) (w 0x1d8a30ac6b70d95 0x15b235bc937083e 0x136a073c0e701da 0x1c2c0c9476f815e)) (q (w 0x14c2cc470b800a 0xd2c1cd459980ba 0x121435349b58576 0x12343ce49c18636) (w 0x27160df85a09387 0xc624e3c1450da5 0xd9417f49c986da 0x14c01c81029397))) (q (q (w 0xd941ae800c939b 0x1b661af86d8939f 0x1712384c0530e11 0x2a42b445c5875e) (w 0x2a62ee80490e0a 0x17763568855096d 0x53c2ec894509ce 0x7443438317052a)) (q (w 0x5140ee845908be 0x17c4067863b0ce2 0xa542ee4705802e 0x1a1c05a8317127a) (w 0x79422c845f03a2 0x2a432a845983ba 0x33c2f8870502a2 0x2a631d8671028a))))) (q (q (q (q (w 0x19540c180f908b1 0x11c410087c302a6 0x72c0568487060e 0x7740f2802f067e) (w 0x51433885f10d5a 0x249c1cb402f8bb2 0x18ec426802e88b3 0x17c2017c62b0152)) (q (w 0xbe0178607138e 0x181a054c14f0af1 0x62c0a281f70da6 0x17c406480a90216) (w 0x2a601785bd0c56 0x42c026864d0bb1 0x2a6054802f0b7a 0xbc2de80c90c55))) (q (q (w 0xbc2bc85bc8bbb 0xa436988a28d5b 0x177401781450d5a 0xbe2ee80a90be2) (w 0x1340bf871f0219 0x9ce13982228153 0x177624388f70d29 0x1ab624183af134d)) (q (w 0xf5a382c35d0605 0xac30643d78192 0xf5c3f481130606 0xc84064860d86c2) (w 0xa8c141814c8e3f 0x89441442a3866e 0xb4c167814c866f 0x17842f9875c8f87)))) (q (q (q (w 0x1dc42f286af0be2 0xc8424186a70bb6 0xfb42f585bf0b82 0x20c2ef45bf904e) (w 0x13363a484cc8107 0x1a9e18f84850d5d 0x1d2616682d10299 0x122e2f283ed0915)) (q (w 0x178424e831b0105 0x225c2ed40838916 0x120c24587131053 0x17942df85a50b82) (w 0x93a041c0830bc2 0xb542f9858b00ca 0x21dc1d2448b8562 0xb0c45e85ee90ab))) (q (q (w 0x228e1f6894e90ef 0x1eb406c883d0bb5 0x177c35385a5026a 0x17041648479117a) (w 0x6f41b385eb099a 0x6fc0da858b0382 0x125c0d089930bc6 0x17b424485ef0eb2)) (q (w 0x26a425c41c18bc2 0x6840d284978976 0x1d6641a83a68d4f 0x17c42f7887f0bc1) (w 0x1e3430547ad8382 0x17c42f683bd0f5a 0x1dc42f2478d8382 0x177a3c6c5ed0f1a))))))) (q (q (q (q (q (q (w 0xfb441447ad90ee 0x17041f485e50e26 0xc7c2d28485038a 0xfa62f6878d0bc2) (w 0x17c42f783530bc1 0xfa61f485df0382 0x17b41f489c30bb5 0x1694390849a87d3)) (q (w 0x17ac3c687ad063e 0x17c42f0836f07d2 0x20a1f4c5ed0382 0x17b40e085f10e96) (w 0x1c041c3e90bc6 0x14c26f41c18bc2 0x1c2ef43e980ba 0x1e3618e849b8bc2))) (q (q (w 0x1eb6287804b0429 0x7cc0f885190a05 0x53414686a69053 0x177c141833f06ba) (w 0x1a9e2f785e1000e 0x134241ac3610bc5 0xa8c35385eb089e 0x17c431188348547)) (q (w 0x178400385df0546 0xa8e041833f0562 0x15c04a801f0209 0x15e29f8970803f) (w 0x92204ac4270991 0xdc415984c5052e 0x94401b823a852f 0x267426e44278492)))) (q (q (q (w 0xe9c15183a2889f 0x1376065891e8993 0x532041c4950105 0xd7436a414d86be) (w 0x1b5629f82228d4f 0x1a0a19cc35d0671 0x9cc1264683826a 0xfa42a64835849e)) (q (w 0x5361ac814c907b 0x1dba43bc065026d 0x11e40fc476f816a 0x24ea0fcc49109aa) (w 0xb9c439428f851e 0x6c34f487385ca 0x14b2386c70d016a 0x9cc203853b0432))) (q (q (w 0x86c0a28025076a 0xc4c22d851c84e7 0xaa4155451d8632 0x9541a842ab842a) (w 0x84c2b5435186ae 0x88c01281868427 0x81a1abc52d0a76 0x7da2b5c21302ee)) (q (w 0x17b247bc1770092 0x1c2f0478d8f1a 0x249e2ef891f8bda 0x272a49dc8f70425) (w 0x8f440e493d88fe 0x134a11ec1770926 0x992269c2e1068a 0x12fa132c0c30196))))) (q (q (q (q (w 0x1c4240ec35906be 0x6a2388c037006a 0xd0c289494588be 0x144e46483970732) (w 0x26760f8850303e5 0x128422a882509a9 0x3cc10f827e904b 0x1d44294824309ca)) (q (w 0x23e40ea421f884a 0xdcc10f830d03a6 0xfe40ff86c70ea6 0x87a13fc92b0462) (w 0x130c0c9867305ca 0x8c4495827f0416 0x9dc43c421f87f2 0x1d8a13fc24301e6))) (q (q (w 0x26523a9c1ff035e 0x12340fd48798962 0x1c7e242871e91f3 0x1e32353c2e90d4d) (w 0x124c4cb45bf8b7e 0x1f1e1fc87c68f1b 0x16624cac22d1391 0x5f44d1459980ce)) (q (w 0x3c004893a932f 0x24ee00682128013 0x118204dc1150135 0x252276c4ed11ea) (w 0x1fc42be825b06e6 0x114c0d186d28fe3 0xfc41a780f291eb 0x3ca2abc52d0aae)))) (q (q (q (w 0xcac25c49a391be 0x1a424e1c4a5134f 0x20c24e3c3610636 0xa5449f4831818a) (w 0x26fe13c89be927f 0xa4614982910ec5 0x27260d381af0799 0x18e21c3c3871115)) (q (w 0x222e18e8629000e 0x2f24ddc37f1375 0x1dc432949cb86c6 0x36444b860493a3) (w 0x18e424188270b76 0x194a44bc5d707de 0x120c2eb8099027e 0x4fe31c88970c52))) (q (q (w 0x18e44ae897b0f15 0x194c35786710832 0xc6c1a3866907be 0x225c24185d7027e) (w 0xd1e1bf8768827f 0xe8c1b3867313a1 0x18a416f83210506 0x1812141c6390e3e)) (q (w 0x1dc421e86531202 0xb3c2cf80650906 0xc8409f8283017a 0x272a05ec321068e) (w 0xea43dd837f0706 0x18e205ec321017a 0x4fc05e85bb0e26 0xd1e3a586528507)))))) (q (q (q (q (q (w 0x11e434942838506 0x1e7433443df87fe 0x203c1b9895c87ff 0x19c437a83ff056a) (w 0xa0c302848d07be 0x16ec4be865f0462 0x34c06b813f017a 0x18e43298099019e)) (q (w 0xc6c31480bd0b76 0xef41f286dc817b 0x1d5c1418483017a 0x23e205ec2830c0a) (w 0x47419e413f819e 0xa0e09a859e823b 0x1cea19ec2ab1175 0x1c33643df83b2))) (q (q (w 0xf921ffc0bd07cb 0x10f62eb83f5068e 0xd9c1b781b50ce1 0x10f61ff8647087a) (w 0x726266886b0391 0xf9424684cd837e 0x191a36ec43d0c0a 0x4fa38fc3ff10de)) (q (w 0x2e41f2871f108a 0x19c421e86050bde 0x1d4085413f8dba 0x194a005c00b0182) (w 0xac01489a50d5a 0x191c1f280c70216 0x2c2b3402987fe 0x194c0bb81f68017)))) (q (q (q (w 0x191c21e8605134a 0xa400540c187fe 0x19a433881bf0182 0x16ec21e860501d6) (w 0x12343ce86dd027e 0x2e1f2843d0c0a 0x2a014c14909cd 0x222c087400b909a)) (q (w 0x4fe01987108183 0xa541aac32b06a9 0xffe005863887cb 0xb8c407443d8c52) (w 0xb8e17c82f505c2 0xbd607f88d30209 0x1d4a17cc3430d69 0x1aa430846ad86de))) (q (q (w 0x9a40f680de8dbb 0x152427d857b03ae 0xa3c16182bb0a62 0x1ee445281ab0dba) (w 0xec422d82e505ce 0x3d42f386730632 0x20e2134c2310bbe 0x128441d44fb88b6)) (q (w 0x9ec49484b50bb6 0xaec1278249003a 0x15d42bb852f0696 0xda41b683670bce) (w 0x68213dc36f0be2 0x22142674531834a 0xd9c20b83cd02a6 0x176c248878b019e))))) (q (q (q (q (w 0x17c42d2823109b2 0x248444246dd86de 0x1b7413d883b03ae 0x1e2c2ed80cf0a62) (w 0x169411885ef09b2 0xdbc2f8836d06ce 0xfa415d824e84f7 0x13ec2ba85770a5e)) (q (w 0xdbc1b6836904f6 0x169445082310bce 0x1f041c986b484f7 0x15ec011851d03ae) (w 0x15243ff824d0a36 0xaec2cc81ab0a9a 0x217c06c83c7051e 0xc641d8845b05ca))) (q (q (w 0x16942f3827b0ce6 0x1d3a13dc5ef0462 0x1c2f3827f0846 0x8c41e382e50bde) (w 0x238c127439388b6 0x15d42bb852f07d2 0x23cc0b241d783ae 0x7402984db0a32)) (q (w 0xa4c3ed824f0dea 0x179c1c985f103ae 0xf1c0d582e705ca 0x59622d82310796) (w 0x75e20e81590791 0x7c2149c22d0f7d 0x89c18043938e2e 0xf2615886f4844f)))) (q (q (q (w 0xe6220ec0ad0209 0x236c27344fb8566 0x15de3b085ea8a3b 0x40410180a10a45) (w 0xc2c188854d09da 0x1d8c46184c7122e 0x179c11583e1082e 0xebc2f784a3077a)) (q (w 0x9fc36283568143 0x1c621abc0670df6 0xd5c050852382a6 0xa7c42685c100ce) (w 0x17bc24981e70bce 0x15dc04185ed000e 0x1ad2050c5e10be2 0x20c493435785e2))) (q (q (w 0x1666075854a8aef 0x10d2050c0a10b4a 0x9ca21ac0a107ce 0x1bec0c182b5057a) (w 0x54c00380670dea 0x179c42983d90456 0xebc2e080a10926 0x17b42d285ef0bd6)) (q (w 0x9ce21a80830bc2 0x2843ef80090429 0x161425884808013 0x5141db87150d2a) (w 0x17140a981770306 0x9cc21980670012 0x1f7c1d785c10926 0x169449384870142)))))))))) (q (q (q (w 0x802139c4350106 0x124c2c281d901de 0x1204007856a8903 0x2843ef827307a2) (w 0x3c29183e0801f 0x17042d283af0926 0x105c3c0400f886a 0x101c38c844502a6)) (q (w 0x54c45d43d18b4a 0x12061d781450306 0x8a424083d10771 0x17ac03383af001e) (w 0x121c05087df0b4a 0x10d42e08083124e 0x2415484d0801f 0x284139800f079e))) (q (q (w 0x5d438382aa8013 0x124c216804b0a1e 0xc5c02f8698801f 0x2744488873049a) (w 0x1b4436585850436 0x5dc10a825d051a 0x179c42983d90456 0xebc2e080a10926)) (w 0x10d40f38927090e 0x12e04185e10bd6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,8120885333),(4,127005875175476),(5,8322211925),(6,119860593524869),(7,140203907670199),(8,119860593524871),(9,119860593524883),(10,12282306710),(15,2951623180726640427013),(20,15089675365617135403014),(23,139649050722388),(34,9003056067339631509512),(35,118758464233607),(37,72544330872018955653251096),(39,62127104729095),(40,391835709717291015),(43,1787975236923785286),(48,3579060193706555678737),(52,628947897750361596845895303334),(59,22542538694663),(60,8301732974134400450693),(61,8707854109071898083473),(65,2039860),(69,1108012517094187151),(71,7637771794018120884358),(72,123709958037712),(74,110621398517234025747955790),(75,262470492369517728866528059396),(76,56630687997974),(77,85233956170207278378991634),(80,139653480374324),(83,14899536007),(84,534836343844368509610429292553),(88,9408956502255955804280),(91,2150173131189928839054456491794476),(94,16711950460),(96,8301723966385591124089),(112,212951378718396210410770571270),(115,824242854582845526),(121,69827377856604),(142,1126023616800710866),(147,122059683446929),(156,563003285440184340),(158,17614035657403322253988199937570127876),(159,47832446869511),(160,16712122537),(161,26643054691),(165,1315075283132653572),(166,1013431426489106484),(178,299615343230472908725201305625),(179,1116976830361927800),(180,262470492369517728868474404903),(181,1035947774888738918),(188,15235211414),(196,549493036447842323),(198,15436406921),(201,51682885427219),(205,262474118076966323544475885574),(206,1806001728584532012),(207,1787996129121157170),(208,174),(212,47834259185671),(214,62129319837743),(218,2089182),(220,628947897750361596845895565510),(223,145),(224,696372),(228,9408947495053882097808),(234,563003834994483255),(235,508963389318750249),(241,309517049491880686983496245254),(244,17046683760),(245,21103786607840336615563641015282843652),(247,51683154124870),(251,12282282134),(252,1148548761762848934),(254,1148518522240155798),(255,69827377741886),(258,1117016417612955768),(259,12282282119),(265,131951194325124),(266,13826056326),(267,116008275722372),(268,563009333156831302),(271,38388006958739093010702380),(275,8117540287063461625989),(284,495452589698260999),(286,9408879933364500881543),(287,62128917282848),(288,22542538678277),(289,6241755206),(301,1837526928123871308),(303,508960090381574231),(305,1328620170231005260),(306,959380530352267398),(308,4949452683153506217203681769193524),(309,120406322233476),(310,136903694672038),(311,27381252195),(314,1148554259388268664),(317,5608314658197328289844),(319,69827377602630),(321,648586522572103705),(323,3172948079714691497988),(327,56630687965263),(328,69827377635407),(329,53332153065480),(331,572024229395554372),(332,38387453479846891496267846),(334,1842030525603495980),(335,69826572378191),(337,14832771124),(339,123709555335318),(342,131957436235919),(347,15053052129185513554001),(352,15053052124237241368645),(357,277330608876325199904686833680),(364,131956429430928),(365,1071984270166769830),(369,3911124121526621863942),(378,15089828488004130512916),(379,84122774044726),(380,69827377766491),(382,29139809665029),(384,990910679573102740),(388,9261364524272049627284),(407,17114603543),(408,14899667097),(409,140202632208537),(410,3959857172),(411,1013428677710028948),(412,120410818642060),(413,572025879736934462),(414,77078245480481981757440134),(416,118758598451335),(419,16711123046),(424,1567320846489067604),(425,4686035998007800537143),(426,37480611545690228369506380),(427,572025877857607701),(443,32040076422541273759072332),(451,17114554518),(457,391851654649405462),(470,2751635461),(472,56631157776422),(474,129757942939812),(477,2576128480483544409433133333757958),(479,262472608284899501991146864644),(482,69826572550191),(484,114903663058969),(489,391858251249393671),(491,123709353918617),(493,17114800369),(495,136901479833747),(497,1099010816069132452),(498,37480611545690228369489991),(500,218254735982601),(501,572019281996038231),(504,37783101318059662709833774),(506,463922444504588329),(510,84122774044724),(511,1015893),(512,2751758361),(513,123709890871443),(514,311994441502579288907440308268),(518,119688342123808048571596858),(519,1639371844329504812),(520,4575283472122811891756),(522,972894630654484501),(526,81915763957768),(531,12027736550504988786756),(532,13503584176538181550126),(533,50583374045252),(535,17114734799),(536,17114734814),(540,140202833731759),(541,563000534513369133),(542,1736828),(547,4169450593401734242312),(550,508960088904769553),(551,92919001309236),(552,391843405828792327),(553,8523849836),(556,1010191112170172821290177101856),(564,34088551882774),(573,1022438075987951764),(581,72846267147480135132151849),(587,563012082002935854),(588,69825901322327),(589,14228070452),(590,16712007896),(591,3800452665382124576807),(596,574473998380395573308752715798),(598,14899421331),(599,123615875171915710570340373),(607,981897982156013608),(608,279805279438555332391464910852),(612,123709958062132),(613,9408956494009484279928),(614,1148553161017319592),(616,17114710238),(617,563001636575420442),(619,213856219611140),(620,391858252256043033),(621,216055242866692),(622,8117540287059971874949),(623,218254266122244),(624,508960090381033489),(625,1751958533056086060),(626,222652312633348),(627,224851335888900),(628,62128917299292),(629,43985162936337),(630,36876001039406278252265522),(631,13745371906055),(632,3099161102320341663748),(633,3252501),(634,423386197420032007),(635,3186967),(637,53332622827552),(638,3350807),(640,3318043),(641,10847144917140509089798),(645,3318049),(646,2089055),(647,140203907670214),(648,3219749),(649,309517049934656576951461183520),(651,11342413936),(653,3252519),(654,15089828483055858368516),(655,1148549312122773638),(656,1769972931565568044),(658,1783483730447679532),(659,441403896880578610),(660,1819512527466643500),(661,69826370822199),(662,1751958535203831884),(663,1769972933713313868),(664,47),(667,3350847),(668,4169428084752600719385),(670,3219781),(671,3252549),(672,3318085),(675,3252551),(676,1824016129241759820),(677,15503646870),(678,1783483732595425356),(679,27112816739),(680,32038489781849259799265284),(681,3318109),(682,14295687315),(683,172884213875445636268416144114595807051822),(685,3910993502292410744876),(686,756685010740740136),(687,77077507502553466004733993),(689,67625804152854),(690,572019281995948054),(691,80273342496892),(692,1143994578694602878),(694,80273342496854),(699,1736756),(700,1143998428126150782),(703,1035908187637710950),(704,981897982155882520),(705,1008886589873487968),(706,80273342496820),(711,32038489781849261208666118),(716,15503646873),(724,1117012568181407864),(730,81922005631029),(735,123709622001716),(738,1044962120432017574),(744,4685981958110806728745),(750,8117540287063529136276),(756,495452589698506793),(761,126449676247092),(767,60480052510807),(772,1787980734951243780),(773,1080990362929848372),(774,9003024536647970791572),(775,17114816734),(776,604181237950323938583386914886),(777,32039670540121858879045636),(778,9003092099439347245252),(779,62128917086216),(780,262474420308376188456381071364),(785,572010485164728400),(793,572019281593335895),(800,463901001746030614),(806,11073298440),(812,563000536660877337),(814,1787959290313760772),(816,563003286044237904),(818,824228557710172247),(825,56631157776466),(826,309517049787042102961060036652),(827,68727060734029),(828,2150158270771006059676888792612868),(829,3959857188),(830,56631157776406),(831,927842138821099663),(832,391843406298685460),(833,53327991848977),(834,123710025072692),(835,51682885394454),(836,50583374045204),(837,84122774044758),(838,8006643616846426308648),(839,33853944816841031409844268),(840,140202833838296),(841,140200014921878),(842,119861063303365),(843,572024229798355023),(845,2576128491667288945098401473675268),(846,30239925592079),(847,30240126828564),(848,136905774579798),(849,69826572509201),(850,32039854985043497118449708),(851,137453853434069),(852,84122639433780),(853,563012082338611285),(854,572025878663061551),(855,140204444647640),(856,140202833264782),(857,1099005867595169901),(858,8523849820),(859,69827377897551),(860,1099005867595538637),(861,136905708339416),(862,277332120402588647808677019694),(863,572010484829143110),(864,121502545199184),(865,34088551882790),(867,47832917008403),(868,32039855012066195602448388),(869,9003092099439347204292),(870,15905726544),(871,9408947493956987838614),(873,3691421732),(874,1787975236655292420),(875,122603130593372),(876,1085491219751674061),(877,62128917299232),(879,16845348956),(880,4169428084752130580505),(881,62128917102600),(882,508960088904769561),(883,30240126844950),(884,508960090515251217),(885,563017029805252677),(886,33853944816848729333661740),(887,34088551653395),(888,118759537975432),(889,3210116305033915342873),(890,43985163067417),(891,3691421716),(892,563009333223923732),(893,38487470710809),(894,17114554581),(895,92368640614409),(896,414379000178581529),(897,4612122915425703338009),(898,9002997515050207035540),(900,30238717452295),(901,262474119515960996574936760339),(902,247727118711201797),(903,9002984002601855197205),(905,463918594066292761),(906,1044959372659425413),(908,2751774745),(909,9076870068535266394318),(910,68725651185684),(912,53332622385169),(913,120960776315013),(914,1144006670839177256),(915,53331481591816),(916,59926940893229),(917,118757524684821),(918,68727664943149),(919,84122707066889),(920,53331011772433),(921,38085074455495893823635532),(922,1144046262788087982),(923,7584186385),(924,382835108136296470),(926,60480052420678),(927,495452589698629654),(928,62127104729096),(929,572024230469492830),(930,136905708282069),(931,17114718439),(932,1085491219885858868),(933,2040039),(934,140204511772897),(936,38387490413869084560539692),(937,69827377741871),(938,572019280922157135),(939,16711876791),(940,1148541614937538767),(941,9408839333338694475817),(942,4685981958109665878057),(943,222657547345936),(944,241),(945,69827377872990),(946,136904835039344),(947,1085491220154351823),(949,9076870067985173766183),(950,118757524684933),(951,1769943792292634630),(953,62126970511368),(954,62126970707985),(955,463918595072901142),(956,140200014921894),(957,131948912369735),(958,572025879736934494),(959,5030646720749089049756153724919879),(961,32040076255883895471611920),(962,2089143),(963,614092012815738930975381725201),(964,15235211439),(965,56630687973398),(966,130857387475127),(967,60480052453414),(968,1121512867729973332),(969,69826572550247),(970,12282355862),(971,8781650092566125265041),(972,32040076400016677880995856),(973,14942434715138039472204),(975,463924642386993193),(976,1112507869511753861),(977,118759537975444),(978,69827377872958),(979,140204243296478),(980,140203907670238),(981,391843407506776071),(982,140203907670222),(983,572019282331623504),(984,107),(985,8389484636),(986,3911169165218134999084),(987,8389361723),(989,1121520017173250201),(990,69825297080375),(992,22542136057876),(993,1013429776952729652),(994,463918595878346759),(995,33854018585804027250196524),(996,3099300731501378945030),(997,1171591),(998,119860593524822),(999,1148553160883462366),(1000,14610393321811267543116),(1001,110621361583211282659131438),(1002,14462706768234515324934),(1003,3800421122591875735577),(1004,17614360175956980570034520299795529732),(1006,756688860172288040),(1007,17114734823),(1008,140204444491929),(1009,8855473044873840091218),(1010,118757524643975),(1011,62129319985231),(1012,118757524668551),(1013,824215362966577222),(1014,43985028849689),(1015,508960088904769543),(1016,1010197459584191178946355249228),(1017,689133216293068933),(1018,84122707042437),(1019,824251100920053800),(1020,423386199232012313),(1021,77078245453459833969107097),(1022,51132458410009),(1023,262471701406067351385574416388),(1024,56630687957000),(1025,62127104794641),(1026,1004423673317326988),(1027,563012082338471968),(1028,29140413947945),(1029,549493036112338997),(1030,1121520017173348505),(1031,32039855016569794759639046),(1032,990910679573217428),(1033,1148550411231920273),(1034,34637770727432),(1035,140203706294479),(1036,140203907621071),(1037,55313042229331244914237510),(1038,8302030245798761267240),(1039,17114710241),(1040,1121520012542263444),(1041,1148555359436914863),(1042,9408947485154250383430),(1043,136904768757913),(1044,118478493705750165850341382),(1045,9999654962),(1046,572024230469156911),(1047,140202833838288),(1048,1098999269854716051),(1049,9003024536647971258516),(1050,1459212463454093316),(1051,2751774727),(1053,1148555359906676919),(1054,32039854985043494903627785),(1055,136905708183705),(1056,135254091686038),(1057,118761551241366),(1058,12012920852),(1059,74959046177398833338679416),(1060,423386197419933718),(1061,1013422626436186257),(1062,169),(1063,127005875388582),(1064,262460819782225059435908317188),(1066,1013431975908728957),(1067,314468809833471633321831620652),(1068,445905846972022855),(1069,51132458631176),(1070,563017031214538822),(1071,3579091732649788776471),(1072,1842018980395655174),(1073,2535603289866083888252071090208774),(1074,7584186465),(1075,972861642084851847),(1076,9150593983434970022036),(1078,74357719601440902302277839),(1080,69827377766485),(1081,2292174754798166345977996750692358),(1082,1148554810553540761),(1083,1297059234885861385),(1084,140202833830071),(1085,17113669727),(1086,4686036006804967399511),(1087,572025879535558743),(1088,2576128491667288976624701799546886),(1089,140204511576247),(1090,138000991568022),(1091,9261364524271848161428),(1092,123709823844559),(1094,972870438513442949),(1095,140204511797470),(1096,47833319546887),(1097,68726725271643),(1098,238718270792957957),(1100,463901001544704022),(1101,14026326024),(1102,391843406902665236),(1103,47833453633555),(1104,56630687506451),(1105,136905372639385),(1106,60480052543575),(1107,391843405828882440),(1108,51682885181459),(1109,38085074460002242498510924),(1110,47832447107091),(1111,7969682573058819367045),(1112,1008890439170834528),(1113,8214690355266556165292223898001429),(1114,1013427024415588488),(1115,1013430876934627473),(1116,1008890439305035872),(1118,563003286044188752),(1119,15503646887),(1120,62127776063527),(1121,69826371084375),(1122,314468810017979606455237853228),(1123,237700507322684549345761624070),(1124,53332622811168),(1125,136905774383158),(1126,9187559531922454118424),(1127,1116976830227726456),(1128,30829305680793252013326340),(1130,56631425810439),(1131,1955580075986521309190),(1132,7584202849),(1134,116004785676310),(1135,32040076413534074370113612),(1136,69824827506767),(1138,51683154124822),(1139,14610298741271156154444),(1140,69825095983126),(1141,391847256133115929),(1142,1842020078028251140),(1143,572025878663061566),(1144,8389492795),(1146,572025875844210733),(1147,127006949171335),(1149,463904850171043881),(1150,309517654729589774191440543788),(1151,56628540153881),(1152,56628540153864),(1153,28412966872728175315566596),(1154,4685972946511357853718),(1155,1787976885586771972),(1156,68727060693037),(1157,47834124582919),(1158,56630687957060),(1159,3099161103420054618116),(1160,423386197419933721),(1161,262474118076930293647676858374),(1162,2535581007852477025574502607257678),(1163,563017031214809165),(1164,6375989316),(1165,571987392802971689),(1166,62125561405457),(1167,16643694644),(1169,572019281996005414),(1170,62127776194607),(1171,16644735028),(1172,1787976884513071108),(1173,56630687752199),(1174,56631426015279),(1175,68727664812117),(1176,8265100695865148883040),(1177,391835709247488007),(1178,9150544435592261845112),(1179,7584079951),(1180,1076480171736342663),(1181,8855419053362740609158),(1182,9002984002601520496819),(1183,69827377619015),(1184,572025877991931983),(1185,1116971880478351369),(1186,47832447213575),(1187,16107004001),(1188,9261364524272049627332),(1189,9408303400586131849238),(1190,391859898503315476),(1191,136904768659609),(1192,132506252411087),(1193,391843406298685448),(1194,122106193731488467680346156),(1195,604181237950323943531659059280),(1196,123315045764145496264917068),(1197,14610384314611744284750),(1198,572019281996005463),(1199,1080943082923106385),(1200,1992356458997481521156),(1201,127005875388551),(1202,9408915951713541472296),(1203,382836208453361669),(1204,9194250278),(1205,238713322386694149),(1206,178671847522308),(1207,10847149437785720930344),(1208,1459212464125739078),(1209,262472608284899506393354698822),(1210,1315075283132653589),(1211,1148474535667228697),(1212,1842001386330562566),(1214,463918594938707993),(1215,824219211861254214),(1216,77077506966625110347644953),(1217,4058747614811174461495),(1218,140204175712406),(1219,73752592545788292178264270),(1220,7181492294),(1221,2535563671855190409825249164050436),(1222,1013430327178862800),(1223,1639371844329447468),(1224,8052379073469495423900540716916757),(1225,2089185),(1226,53332153065494),(1227,9150684070817994973201),(1228,309519165997378108338374590470),(1229,17593863946245),(1230,88859811125191751070040070),(1231,604182749292372207810809282765),(1232,2576128491969815615468933743280204),(1233,2576175537318491760643687724990540),(1234,572019281996030039),(1235,68727664795739),(1236,4612240023311276949550),(1237,122602459422758),(1238,136904298651801),(1239,51133398310982),(1240,50583239565331),(1241,51682885623830),(1242,68725986926624),(1243,1013431976446271693),(1244,123709958062293),(1245,123709756735701),(1246,15905824890),(1247,563017031214538821),(1248,136904298897591),(1249,8389386331),(1250,17046683664),(1251,140204444491989),(1252,56629546967087),(1254,21442624430087),(1255,121510330744965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c1ea82a903f1 0x284007800901ea 0x85407681f682eb 0x3c02583d502ea) (w 0x1e3400480f50142 0x22ba004c0a10e8e 0xb9c06f400f818e 0xec433984fd0072)) (q (w 0x12e15d839104b6 0x1782050c28f04b5 0x9dc25a40df8be6 0x17c20bac34b072a) (w 0x199413480cf130a 0x179419f83490cfa 0x25ca134c5ef0012 0x1c2f38273871a))) (q (q (w 0x17b400485f30486 0x9a413d42a98106 0x17942f082a90db6 0xccc2f842698012) (w 0x242f2836f04f6 0xb0c2f082a986ce 0x9a613483970736 0xb9402580f504f5)) (q (w 0x19cc33e828f0586 0x17940f385e7072a 0x12e2f082690012 0x124441289bf12e5) (w 0xdbc15482490be2 0x17bc02583670722 0x179c2f080070be6 0x242f280830bda)))) (q (q (q (w 0x17cc3f5404b84d2 0x12c1c780090bca 0x7da025c5e104d2 0xc740758111031a) (w 0x10bc0a683a4831b 0x242458927070a 0x1704041804b0bc6 0x5943394269838a)) (q (w 0x122c21f885506ce 0x6342d282690be2 0x7142e085ef0bca 0x2402585e3124e) (w 0x5962f080830bda 0x11e41e681530ef1 0x134444180df082e 0x25fa06fc0090bca))) (q (q (w 0x59430585e10be6 0x37a004c0090bca 0x178c00485f1070a 0x213426640098096) (w 0x137c0ad88368097 0x25b206fc0090bb6 0x25c409f805f0326 0x596116829306da)) (q (w 0xebc10d81510771 0x5c02f85f30c2e 0x153429f80df12e2 0x179c0c983950686) (w 0x176c2e082c302ca 0x6bc0fa40df8012 0x7541f8815511b2 0x25c418588590622))))) (q (q (q (q (w 0x37c1b488e70a7e 0x179c432840702ca 0x242e085db05da 0x12ea06fc2c3090e) (w 0x37e06f834b0812 0xd9c21787ad0abd 0x6362f080090bb6 0x7d6115850f0be5)) (q (w 0x116c3cf87df0bc9 0x17ac0c681f50626 0x242e085db01be 0x178c2bb85e10be2) (w 0x63649f86bc81bf 0xb0c20f890910ad 0x1af4159816483eb 0x7fc0ba81f507ea))) (q (q (w 0xdbc356887f05f2 0x179c06f84a30bc2 0x242e085e30bb6 0x37e2f7857705da) (w 0xec20b2c3f108a5 0xc3c23041f5893e 0xb9c3c5870a84d3 0x92a13dc92909ce)) (q (w 0x4119813f0446 0x37e42680de851f 0x26042ed42a98b7e 0x942155c5e50012) (w 0x1f7c155430f80ba 0x632155c5f10bc2 0x19f43a9827105ca 0x1a1418a83190ec6)))) (q (q (q (w 0x3642f783a506ce 0x37c21f85e70bc2 0x63615580090bb6 0x402199c68501bd) (w 0x8842a6865d06ae 0x176c03185e7043a 0x119408e43578012 0x178445380ad060e)) (q (w 0x24fc1ab85df05d2 0x944127821b0bde 0x162c19480630666 0xac416a82d10e92) (w 0x242ed80df031a 0x354277418d8556 0xaac35a85ee85ab 0x1a120c6c18d067e))) (q (q (w 0x37c15484c90db2 0x17b424d818d0b4a 0x1a4406f418d8106 0xd841d442ab8546) (w 0x37c2f080070bbe 0xaae15580830bda 0x1c2ef839d0121 0x17b415585e101be)) (q (w 0x17c406f882f0106 0xcce20b84488123 0x17ac158835789a2 0x1d1c268439d831a) (w 0x2441cf839c879b 0x2462f882ab01be 0x169415486a9066d 0x155c172831501b2)))))) (q (q (q (q (q (w 0xd9c34287bd04e2 0x107c210838b0bce 0x176c06f80070bbe 0x20c2f685e10012) (w 0x2442f7818d0bd6 0x265c3f2858a8553 0x177c243844f0b82 0x17ac04185ed000e)) (q (w 0x32c08642ab831a 0x30c087439d80de 0xe761ce8585073f 0x32c44689970b81) (w 0xe742c5839f0b0a 0x1c2ef84870556 0x6342f580830bda 0xabc04783e08557))) (q (q (w 0xc14151814d08e2 0x32c44682290602 0x105c15583fd01d2 0x177c24380090552) (w 0x20c2f685e1000e 0x20ca047c3af01be 0xf9c2e0889d015a 0x105c1f082db08e2)) (q (w 0x37c00385df090e 0x178404185ed075e 0x24420a6c0090bb6 0x5340a982a3920a) (w 0x178404785a501b2 0x23e04880090bb6 0x1a520a6c0d90545 0x1a9c18387c30f2e)))) (q (q (q (w 0x265c056858b06c2 0x11c41f385c1113a 0x54c1f082db08da 0x23c18e85a5029a) (w 0x177c20b8487075e 0xaa42f080df000e 0x17ac04880090bb6 0x23e04185ed031a)) (q (w 0x230c1ba840b1345 0x7040a6c5e1118a 0x245c105820d0ec6 0x176c2f3808f0f4a) (w 0x17ac06f838b0012 0x2442f784a3031a 0xe2c2f3814c811f 0x128c48b814d81be))) (q (q (w 0x1d8c3d2820d0416 0x2440c6860b0bd6 0x23c48f80090bb6 0x13b2047c5ef0106) (w 0xe4c2ab830d03a6 0x1784003837304fe 0x8ac06f838b0bce 0x108425183bd011e)) (q (w 0x17ac00485db083e 0x20c2f681ff031a 0x7bc2f041d38122 0x179c13f81c10aae) (w 0x23c11580df0716 0x17ac048841f0842 0x74c261820b031a 0x37e04880090bb6))))) (q (q (q (q (w 0x6342f5814d0ec5 0x82c106891f0122 0x176c25189170f4a 0x6342f580910012) (w 0x20e2f7808301be 0x115426389830bc1 0x182c047822b078e 0x176c0c680830bca)) (q (w 0x602004c0910012 0xe043b3408382aa 0xd641be83a2811f 0x37e13c86ea8123) (w 0x133a0a6c4df0819 0x1eaa0c6c48f0962 0x13d448141c1928a 0x7be1af822683a7))) (q (q (w 0x84a151c0e50425 0x171a062c0cd018a 0xaa62e585c90e06 0x60a155c7510f8d) (w 0x3541dd869f01f2 0x1b0c320820b01a2 0xdfc08e40d182ba 0x7fc0ba885681ab)) (q (w 0x6c208ec4a311ea 0x83434e842502c2 0x6c63ca81a082c3 0x18aa0c4c1d10311) (w 0x7da157c63b000e 0x187a020c0430082 0x7921bfc62f000e 0x60a1c9c4530346)))) (q (q (q (w 0x156c0ff439d828e 0x6ec0248132879f 0x19e20ddc735042a 0x2bc46b43d1816a) (w 0xa5439943d583be 0x2f605e864687c3 0x14720c6c37d0319 0xbd41fec0b5015e)) (q (w 0xd0c159825b05eb 0x102e1cb83991192 0x2392212c0b91299 0x26cc3ff442d86d2) (w 0x344e78226886b 0xa8e151810e844f 0x113e06e82330631 0x23f2240c29f10ad))) (q (q (w 0x209c316448b8e5a 0x136c3ea449b8b5a 0x21844ad82e2893f 0xb8e405826f0286) (w 0x12c619089b70f75 0x1c1225dc433102d 0xd541cc44c385d2 0x4c6043813086ab)) (q (w 0x24ea264c00d042d 0x100c1ad84cd8022 0x4c266435b86c6 0xe6c11f895e86c7) (w 0x132600884c88807 0x2272266c6e50cd1 0x7cc0aa85251322 0x20d2267c1cd01b2))))))) (q (q (q (q (q (q (w 0xdf41b144ef8466 0x13f61a787b286fb 0xea41d182d306f9 0xea639484b686fb) (w 0x133e0e68809099d 0x202437b89910a49 0xd84418451d839a 0x1b644a884be8a47)) (q (w 0x1a8c2ec44bf9376 0x17340df89930b12 0x157e3b085d30e96 0x22222b5c81d130d) (w 0x26942e4457786c2 0x157c2e5874b0b9a 0x16222c2c7610ba6 0x168c390858b837e))) (q (q (w 0x171c2af85cb063e 0x16962c285d90a1a 0x19cc2c2850d0bb1 0x16943a585cd05be) (w 0xbb415445858b92 0x203a154c0090abe 0x10ac3e2867306d2 0x17242e182df0526)) (q (w 0x43c089804d01d6 0x173c38e80ad0166 0xd242c2874b0b9a 0x172c15485a30012) (w 0x16d408942a98abe 0x12142c286ae8b4b 0x1df2154c2a90b8e 0x174c3a585cd0e4a)))) (q (q (q (w 0x17642af85cb0ec2 0x22154c5d70552 0x324397455f88d2 0x36418885a3049e) (w 0x175400385c7019e 0x249424b45858552 0x174c16185850abe 0x10c42e4836d0bae)) (q (w 0x1622218c5d906ce 0xb142e98497838e 0x10c621883950586 0x222afc0c90b45) (w 0x98a2c2c0f50f92 0xc64343899d045a 0x16142d180d90a72 0x64c22787610ba6))) (q (q (w 0xd2c1a185c90b9e 0x98e2eb84310692 0x266c081813f04f5 0x14fc147413f81b2) (w 0x1f743e58132851f 0xa3c13d80170aba 0x96c09f85a3095a 0xdb41c6838f11ce)) (q (w 0xd241a5826306ce 0x175c2e484310686 0x7c2d1413f8b9e 0x21404685890cfe) (w 0x15743fb81330102 0xff407f401f802e 0xcc42d1408191da 0x96c2aa801f0102))))) (q (q (q (q (w 0xe3c1c685cf06da 0x171c004834b0656 0x170c1b385d70692 0x71c2e9401f8b92) (w 0x1732046c2c30103 0x152c090846b12ae 0x10d2090c12b03f6 0x3ac3fb85a3002e)) (q (w 0x4820e3c5cf019e 0x170c24881a1010e 0xd242e3833f011a 0x175c1a1834b038e) (w 0xc1a043c5c3003e 0x11ac23f80750056 0x7dc349810b0086 0x162439085a30192))) (q (q (w 0x7c19f81c7010e 0x171c1a583430b86 0x7e2e485d70692 0x175403ac0070b91) (w 0x259426a40878552 0xe5412783670462 0x162418382c5139e 0x10c2ae87f50056)) (q (w 0x11ac23f81d9009a 0x1a4c0fb810b08f2 0x12442d180c901d6 0x171c2e4801f0b86) (w 0xe24093402b810e 0xe5c09a84968087 0xc12043c7a706ce 0x162a046c46508ee)))) (q (q (q (w 0xac04385d309c2 0x4fc2e18491003e 0x2d4080401f8bb2 0xe141ab402b80ba) (w 0x21e2ec801f0b96 0xe941ad84390341 0x172c1c280870562 0x21e21f85d9003e)) (q (w 0x17341d282311135 0xe1421787a9103a 0x172404385d30bb2 0x1a342d186ff0b96) (w 0x221a090c2ed003e 0x2074409412788ca 0x7c2e581211032 0x12fc04385d30bb2))) (q (q (w 0x21c2e9801f0b96 0x1d603a85c6803f 0x7e15485d5003e 0x1fe130807f0671) (w 0x245c1ba820d0aad 0x230c3b187a50a56 0x108422440878946 0x1af428c896e8243)) (q (w 0x228441e413f8a5e 0x7ee1b684fa838f 0x98e1b282250601 0xfa213dc45f0751) (w 0x32c0f7428f9142 0x245c12d41ef863a 0x14a43a9842106e6 0x139428a814b0cf6)))))) (q (q (q (q (q (w 0x1cb406b80d311da 0x141c09d43058946 0x245c224852f058e 0xa7c3a9842106e6) (w 0x9fc46243318946 0x14d410781ff0622 0x73c4cc4339833a 0x414198833911e2)) (q (w 0xa7c396830500ba 0x35c06980d90946 0x173c0048305016a 0x1a6a182c01f053e) (w 0xcc613f8319113e 0x128c39681cf07a9 0x2bc08c80a48673 0x14041b9830b03a2))) (q (q (w 0x1494294860909be 0xcc412281210672 0xa7c02984a30e5a 0x4660d18792814b) (w 0x68e06f82bd04a1 0x21cc27680a3062d 0x91412384df1392 0x20b4090840d122e)) (q (w 0xa7c25181990842 0xa7c0b2805f00aa 0x1394051819e82cb 0x91448485290a4a) (w 0xc4c4ae8753062a 0x59412c82e506e6 0x28e02f80550946 0x596313874b0c3d)))) (q (q (q (w 0xdda0ccc7610c69 0x128c26381ff0536 0x1541788550833f 0x18c4127824900be) (w 0x24fc30d884d0b92 0x2447a86750522 0x17dc318820d0416 0xd340cf861b087a)) (q (w 0x10f4318838b068a 0x24fc127419f8c36 0x197408042f18522 0x128c0cf84b88663) (w 0xbbc230419f887a 0x129c43084b904de 0x7cc428815b02ba 0x1bdc05d80b31012))) (q (q (w 0x10f43188009039a 0x21342e4861b0bee 0x2ee0cf82af065e 0x2ea0cfc84d0b91) (w 0x1dfc1da42ef8f0a 0x1124127846702a6 0x61410d8145080e 0x61c39b82c7132e)) (q (w 0x10fc24a80650ee6 0x1dac127432f82fa 0x184c0f14357830a 0x66a02ac055048e) (w 0x15409084490832 0x6040c3803500be 0x6fc2c940358cf6 0x1e4a0cdc32f00ab))))) (q (q (q (q (w 0x51431783f30d66 0xd4231846f0926 0x125439686b70336 0x10fc05d81e70c62) (w 0xabc251861b0cee 0x2421e817d05de 0x51c0f24035833e 0x3c4077856c8177)) (q (w 0xd601a819881df 0x66e1ae836506c5 0x22520cfc20b0775 0x23fc31741e3816a) (w 0xe043ac42ef8e96 0x7dc023826486b7 0xcfc25c4265821e 0x39c06588b509ba))) (q (q (w 0x18e4251803504ca 0x63c0bd42658c76 0x126c13680470366 0x18b413286370e96) (w 0x12f401a831d01ea 0x324261418f8c5a 0x18c42ab82710f9a 0x107c316831d05da)) (q (w 0x245425c41b38842 0x18c40c781b311e2 0x128c243841f05da 0x18b431c80350332) (w 0xbfc0738840831f 0x9941b1869503de 0x121c1b0818f0652 0x12f421f8035063a)))) (q (q (q (w 0x66420c862f0926 0xfc2b6418f8c5a 0x1e8c099876d0186 0xd9c18e80eb0de2) (w 0xd431c818f0ec6 0x540e4418f8c5a 0xd7c0f7837d01ce 0x12441ad887906c6)) (q (w 0x63c31d4015863a 0xd40cc843f002a 0x26b431b40158c5a 0x183200ac62d002a) (w 0xdbc49140e7863a 0x21242548318831f 0x21e43f80868367 0x6020e4c8570f49))) (q (q (w 0x23242a64181828e 0x7be05a80f709be 0x3040bb80c30acd 0x5ec30282f703ee) (w 0x3ac0fb876d008e 0x191c30285bb063a 0x1c642eb40478c52 0x1d542084047808e)) (q (w 0x18e446184450892 0x30428b80468183 0x8340d381af07fe 0x61a023c1a5032a) (w 0x9f420740c1828e 0x6963cd8512832b 0x17dc00480cf0c81 0x1c42e480151042)))))))) (q (q (q (q (q (q (q (w 0x1d2c317862d004e 0x31c1908112804f 0x442013c38b004e 0xc84345826592d2) (w 0x542fb815d004e 0x1d2c31785c90716 0xfbc24d40158c6e 0x18dc07a838b002a)) (q (w 0x9e20c88d8802b 0x18bc0cc80150c5a 0x18e2136c6370e96 0xd9c2c982c9117a) (w 0x20fc30d81b5037e 0x664136863b0d42 0x5600a862d0c6e 0x6be0d581af0d85))) (q (q (w 0x6760ce85350421 0x23c2108c1af0891 0x15420cac197032a 0x51c0a4845d03ae) (w 0x16ea136c1e503be 0xba426442838506 0x11bc3e742c985d6 0x8dc39e831285d3)) (q (w 0x2042194c36d0836 0xb2618082810592 0x40402e80a50011 0x174c1c585cf060a) (w 0x17242eb801f097e 0x2074164855f015a 0x177418040a58aee 0xc52164c577103a)))) (q (q (q (w 0xe842d18367060a 0x15ac16e838b0192 0x15dc40e8261090e 0x17242eb84bf0ba6) (w 0xd8a164c2c9014a 0x12fc2bb82c9131a 0x36410740a5814a 0x1fc41728537062a)) (q (w 0x23942ab42c98d7a 0x7c3b182c9060a 0x8c411685cf0bae 0xc164e188de8593) (w 0x128c25c827d0592 0xc742d1801f08a6 0x173c176838b0bae 0xb262e480a5045a))) (q (q (w 0x9f44e1830b09d9 0xd6e00f84a30972 0x242bd88b303bd 0x25600f838b012a) (w 0xd6c04a83390011 0x128c25c827d0406 0xc742d1801f08a6 0x8cc118822d0bae)) (q (w 0x1d4a04ac0a50b92 0xbb411685cf060a 0x128c25c827d0716 0x17242eb801f08a6) (w 0x268204ac0950592 0x7c1c582ed0b9e 0x173c14f88de814b 0x114c13e838b05da))))) (q (q (q (q (w 0x7c25184b9135e 0x174a101c5c90bae 0x25604a82030ec2 0x2540ff89c30149) (w 0x128c22984b904fa 0x2562e485d7003e 0x94107867b0011 0x14cc28186171222)) (q (w 0x14bc3ff851b07d2 0x173c31983430a9a 0x5d40ff88a90d5a 0x2542e5836f0946) (w 0xbe435e40a58bae 0x173c1188233014a 0x128c0ba86ad10fe 0x172c2eb893f06de))) (q (q (w 0x7bc0ef40a5812a 0x7bc159885e83df 0x117c17280d70012 0x22a405286bf0632) (w 0x2542e585cf06de 0x12f400f40a5803e 0x7be07581b0803f 0x173c14f811d0b86)) (q (w 0x175c2e587250b46 0x7d409f42038bb2 0x8a403f413f8d7a 0xb7424383070d2a) (w 0x80c09f828d11c2 0xb14311833f0686 0x32400485cf0126 0x1ab443f80a50b46)))) (q (q (q (w 0x1764251817503fe 0x175c04a85cb0e4a 0x18cc1a1820280ff 0x2405285d70102) (w 0x162404a85cb0bb2 0x131a00fc01f00fe 0x7c2e4407f835e 0x2061ba8742803f)) (q (w 0xaa42ea801f00e9 0x87415d8248803f 0x24e01d86e680eb 0xe6361803908d1) (w 0x2562d4874b02d5 0x1e2a052c2a510d9 0x83403f413f85ce 0x5ae1a9800a80ff))) (q (q (w 0x6be133826105ad 0x12543c38463065d 0xb2c02b41f582fa 0xdd414c40578a9a) (w 0x12e2101c2910846 0x186446a420f8e1e 0x73c0e8814904da 0x7460ef81e508ba)) (q (w 0x25520f2c3490df1 0x592106c20d11ea 0xef43a5866d0692 0xf6428f83dc84c3) (w 0x17d400385f684cf 0xa66161895e84db 0x193a154c06d003d 0x1f8431e850d0d56)))))) (q (q (q (q (q (w 0x223a159c3db0e96 0x143433942c58c1e 0x7a159c2b305be 0x1802164c1cd1132) (w 0x6fc3b0858d0d46 0xacc3a585fb0c0e 0x1652165c3210eae 0x1d840df86430d46)) (q (w 0x1d2c165863d0c92 0x269430342cb8566 0xacc3a581ef0bf6 0xdbc3b087e285bb) (w 0xb7c3a582dd03d2 0xb22165c2cb0566 0x8842a68929109a 0xda41b6842b043a))) (q (q (w 0x198c16f80090ce6 0xd2416582b310fa 0xb741a9865485bb 0xb7616582b30e96) (w 0xacc16e816b03d1 0x194480416b8596 0x6fc42685a1003e 0xb2c159874b0caa)) (q (w 0x1d842e8864283d3 0x7c0b5874b0c7a 0x5ae165884d03d2 0x57416480cf04c9) (w 0xace00f80090642 0x193c16ec29f05c5 0x1d2c3b082b30c96 0x6a40b581e90946)))) (q (q (q (w 0x213400482cb05be 0x520b5c495002a 0x2e24a816b0016 0x19c44a789a50ec9) (w 0x2f4242831f0d5e 0x543a5843d0ca6 0x125400a416b892a 0xace1b783f483d3)) (q (w 0xacc0e2c1c5003d 0xfb431588270c3a 0x59431281e907b6 0x2c3c885f5092a) (w 0x12244d2862a83d3 0x540f481650282 0xfbc413861d092a 0x5740c741418016))) (q (q (w 0xd9c1fa418f803e 0x63c31582c50597 0x5940a0801f03d2 0x5400587910bea) (w 0x1d74315418f892a 0x8c40c7861d10ea 0x120c0a0801f002a 0x1e442fa849502ca)) (q (w 0x84a005c1e90016 0xc7c06180cb0682 0x1fa415140c38016 0x30c005831f111a) (w 0x10449840c3887e 0xc7c2fc87a30de2 0xd8c17b82a68283 0x203425887a106b2))))) (q (q (q (q (w 0x1df41b381410e8a 0x10fc005831f02d6 0x59610786f68283 0x12540a085d10029) (w 0x52061c0c3003e 0x125420c80c310fe 0x1b0426e40c382d6 0x39400a857f06de)) (q (w 0x44c42182c3092a 0x1d2c06180c90fd2 0x2520a0c00b063e 0x26ec2bb8095933e) (w 0x50431e874508e2 0x121424a874b0186 0x193a061c00b063e 0x30c005874b1146))) (q (q (w 0x84c44682c88283 0x3ac07280e90c02 0x2442180c9019e 0x504061800b063e) (w 0x39a061c00b1146 0xfbc00f40e78192 0x1db4020856881d3 0x181c07586f107be)) (q (w 0x2c242831f0d5e 0x57413240418186 0x1d2c06186550082 0x2c242831f0d5e) (w 0x33c1644141803e 0x243a586550282 0x121418f86af0186 0x15e2020c0410016)))) (q (q (q (w 0x1abc08981110196 0x30c0058485063e 0x15a42bc839e8283 0x1040a0806d00e2) (w 0x2c242831f0d5e 0xb9c3e4400b8186 0x1f4a020c1cd0f56 0x15f423084a31352)) (q (w 0x734292829d0286 0x1024195885880db 0x75437b84b91206 0x7343d584a711e2) (w 0x55412281848187 0x8c4061806d0422 0x52402081cd1012 0x1924203845280db))) (q (q (w 0x8c431e850f07c6 0x18f2061c1450456 0x67c32487a90eb6 0x14ec41a817f0d86) (w 0xc5c1b380db09ae 0x52424380c30626 0x7343d5861d0c7e 0x67c3ef86488283)) (q (w 0x20d431e817f0d86 0x135c061853b0f3e 0x50422d82e7090e 0x18743d586d30292) (w 0x30e0e6863f000e 0x1eba0a0c29b0f8d 0x84487416b8812 0x89a0eac039031f))))))) (q (q (q (q (q (q (w 0xfe420240cd819a 0x83e1fb868e83d3 0x1bb2113c46b1279 0x123c133426587ee) (w 0x80e11b820284cf 0x4f204ac4870129 0x2e4070413d8292 0x6f60de801e81c3)) (q (w 0x7a0e1c1c3003d 0x1cc00f423787ce 0x1c6038801e80e7 0x7a0c8c191003d) (w 0x5cc00f416d82da 0x5c60b8801e82e7 0x7a0a7c14f003d 0x5bc00f418b8316))) (q (q (w 0x5be0be817a803f 0xfca0a8c17d02a1 0x1c043417b82fa 0x5f621f8996810f) (w 0xf720fac43f03e9 0xdb4431429b82e2 0x5741fa8455115a 0x73449582310f3e)) (q (w 0xa6e249829a8547 0xee2153c17103ed 0x1d8410942c9890e 0x8c401588d085ef) (w 0x2c2d842f9807a 0x5c43bc43058e96 0xa6c47b82148627 0x16744a18740842b)))) (q (q (q (w 0x70c32882310643 0x16e431b81c50cce 0xc821a0c31b063a 0x104c3338353837e) (w 0x194418e85b90462 0x5421adc31b0c6e 0x48c23d4151805a 0xa2c24381510772)) (q (w 0x8c4190866705a2 0x194418e85b90682 0xc6c1af82250c6e 0xb4c03d412386b6) (w 0xd7c112835b0246 0x48e2a1883480f7 0x15342a182b512e1 0x17402983e909ce))) (q (q (w 0x19c4a9863680bb 0xe141e642d18b72 0x11fc20e83068643 0x19c06788bf0402) (w 0x16e416886030926 0xd7c1128487063a 0x19c081831b00f6 0x80618d831d0b72)) (q (w 0x51410a86d30c05 0x80411b8009076e 0xc6c112848704ba 0x932100c07b075e) (w 0xf742a1822b0446 0x85c018817309ce 0x2bc183847105d6 0xbb405680fd016a))))) (q (q (q (q (w 0x180a168c1cd03c2 0x5140a782d1042a 0x97411b8009076e 0xebc243822504e2) (w 0xa2401683b884bb 0xa1432683b8805b 0x544145428580ce 0x114c33741518772)) (q (w 0x544203866d105e 0x80412e83af050a 0xd7c112848700f6 0x1ee18d831d0b72) (w 0x8062fb867d0bf5 0x36426c83c30dcd 0xb1c0fa425d88b6 0xaf415a854c850b))) (q (q (w 0x86c448825109be 0x40405680af0602 0x1dda144c02b00ce 0x11ec164428b8462) (w 0x158c10d89bd05a3 0xbb4017823112fa 0x2d42c783388683 0x25d40ef435b8002)) (q (w 0x144429081cf0cf6 0xd641af858086bb 0xdc01d810086bf 0x3a424486ba806f) (w 0x3b400f81f686cb 0xebc0a7871481db 0x1d042ca414f846e 0x46c3e582f686fb)))) (q (q (q (w 0x1e921c0c12f0266 0x23d4118821f1306 0xe3600486470bf2 0x1340c8818b0089) (w 0x7c498810b090e 0x8c4075817903ee 0x2c32280070c3a 0x13441a4045871a)) (q (w 0x14fc00380eb0216 0x8c413f84990a9a 0x2c32286470406 0x17c0c341798c7e) (w 0x3240bc41878292 0x114003861d030e 0x5e6004800b0c8a 0x67c272805f0305))) (q (q (w 0x24ac47d88ad041a 0x1140bc85f902ba 0x116323863f0012 0x17e02285990c79) (w 0x1ef410586c710c5 0x11820bcc1cd0946 0x5e414e826f0082 0x30c0e08643053e)) (q (w 0x23d402280f50c7e 0x17c2fc807f039a 0x2c32286470946 0x684045812a8187) (w 0xbac08d80ab08e6 0x32408582a90b06 0xebc061814f1172 0x2430e80450c7a)))))) (q (q (q (q (q (w 0x202c0bc87b48157 0x2447a807f07a6 0x18fc05582df1282 0x17c2fc80450946) (w 0x70c2ca40458c8e 0x1f7c3218449058e 0x2ae0e2864280bf 0x30e01280230d3d)) (q (w 0x15d421489990885 0x8b411980c309b6 0xb1c3b9809d049e 0x1c403985830b2a) (w 0xef4298804d0552 0x191c0e687df0c86 0x1ce00480450c92 0xebc1ec841700bd))) (q (q (w 0x114324848f046e 0x33c458810a80bf 0x17c0a981730dce 0x1bda02fc00900e6) (w 0x1b4a039c6d3031e 0x1eac00380f5031e 0x1bdc0e6800b0c8a 0x13c2095c05f0012)) (q (w 0x1eac07a86d30292 0x2c3228007039a 0x3d431f806c829f 0x2c32280070c8e) (w 0xb9c18b82950da6 0x4ac37b814f0326 0x1f7c321800900be 0x245a02fc0450c92)))) (q (q (q (w 0xa5418a412b83d2 0x24dc321414f862e 0x26cc02286490fbe 0x19ec014825a82f3) (w 0x122a014c3f10812 0x8cc01488f10256 0x115c17382e51012 0x4ae18a86870632)) (q (w 0x61e48481e90885 0x91435281690739 0x23c44498187057a 0x6464e183f08317) (w 0x6440e789c309d9 0xc2c0c589a90812 0x17c1de85310c7e 0x11432487df0c86))) (q (q (w 0x22420c5c6470012 0xa42a680010daa 0x90c24540018812 0xb9c1728001096a) (w 0x4ac0c583170ac6 0x14c431f800702f2 0x191432383bd0012 0x19243ef86430016)) (q (w 0x11f419e4029808a 0xc4c076817108f2 0x24c43f940ed891e 0x16540ec81770b06) (w 0x33c197869303ee 0x3b400380290c3a 0x1f7c321805f0bf2 0x19240058645091e))))) (q (q (q (q (w 0x26ac26a4029808a 0x11e40a9878f082e 0x1924248869303ee 0x17e014863d008a) (w 0x17e40e687ab00e5 0x1c07a80cf00be 0x17e00586450012 0x17c014828b0c79)) (q (w 0xd9c20b81f880e7 0x3b611883190e7e 0x19042fc807302a6 0x24022864900be) (w 0x3b202fc0290c7a 0x11432481f7019e 0x2da039c0290c7a 0x21ec18c40b790ba))) (q (q (w 0x11432481f11306 0x18f41188009039a 0x10ec1ae40ed8052 0x22ac1bc82430ac2) (w 0x18fc1868461094a 0x2429880450c8e 0xa431e823100be 0x21744cc848a8257)) (q (w 0x4ac339845705ca 0x14c4323863f0836 0x18f4118805f0012 0x58c0e683c10052) (w 0x2ac06d80090c7a 0x1cc2fc802901da 0x235a095c05f02a6 0x4ac1e384550752)))) (q (q (q (w 0x58c11880ed01b6 0x191c03985f9039a 0x17c014863d0012 0x10fc055407382a6) (w 0x6a446b40ab80be 0x1cb422e805f115a 0xf2c22d800908aa 0x18f432380730462)) (q (w 0x1244367405f8052 0xd9c067805f0bf2 0x105c22d86730f16 0x114324878f0796) (w 0xa431e823100e6 0xa405586428053 0x5c411b85c48053 0x16e02d82fc808b))) (q (q (w 0x17e11882cb0eb5 0xd8a039c7130c01 0x1d32055c4bb031a 0x3b6247831308f2) (w 0x34009801105ed 0xc7436c8091001b 0x4e2f485b08023 0x32048c31d074d)) (q (w 0x1b641d182cd06b2 0x1ffa048c31d0122 0x19cc22f82e503c6 0x26ec1c1800c8257) (w 0xaa403882f682a7 0x58e014862c80e3 0x1dca0bbc32d0a4d 0x6434f405980b2))))))))) (q (q (q (q (q (q (q (q (w 0x6606186170036 0x71a00dc1bd0341 0xca4486824f01be 0x320bcc2310586) (w 0xd20c5c3870086 0x58c2d7418d800e 0x6416184c08323 0xc4c23e829a837b)) (q (w 0x7140248266838b 0xc4c23e817103ee 0x3940384049846e 0x792038c10f0226) (w 0x8cc02740e58172 0x26d447386da838b 0x76648186f6838f 0x146c00280bf0ded))) (q (q (w 0xe3c25c400589e6 0xf4c27a810308ae 0x1b9c0d388d108a2 0x1fba05fc0b5015e) (w 0x72c41541e5846a 0x1254075869310d2 0x29c0db816e83d3 0x1fec07588850266)) (q (w 0x5be253892e814f 0x21443738077050d 0x137c3db852480ef 0x202403b41b79362) (w 0x17dc0b781cd12ce 0x10f41a489b103d2 0x1c316863101ea 0xf8437240778036)))) (q (q (q (w 0x4e420482e10d56 0x16b405c843d01ca 0x18c425e862d00ee 0x1de0c6801b000e) (w 0x2403b80070c69 0x63c0bf86e680ef 0x105c1ab86f70da6 0x18a2072c2c311b2)) (q (w 0x7a42fa413980ee 0xda4330418d80ee 0x1c6416188c102d2 0x23c4223818683d3) (w 0xa4c11881e90812 0x61e16180670dca 0x12f40c685ab0c52 0x6c30e86250c42))) (q (q (w 0x3920c6c0770c36 0x187c0e687ab075e 0x1eac27886f681cb 0x123c07241f7839a) (w 0x3d409c82a30c3e 0x189430d861d031a 0x39600d80770c42 0x16ac03081bf0b21)) (q (w 0x186c00d818d01ca 0x264c00480770c3a 0x19409b839a80c3 0x7344044077848e) (w 0x4e6198852481cb 0x63603382930255 0x5920fcc76100c1 0xe40de41658942))))) (q (q (q (q (w 0x1352123c6ef0d86 0xe6a133c2c30666 0x1974373428786aa 0x65c13288f08517) (w 0xa6e492819c852b 0x108c1178455078d 0x108446c42a38d2e 0x150411182968553)) (q (w 0x19ec2b8814904ca 0x128c0cb88f1032a 0x15120cbc3430696 0xeca11dc23b0ede) (w 0xb4c0064265846e 0xd243124297859e 0xab426842cb8cd2 0x8bc11a83d0859b))) (q (q (w 0x960128222859f 0x1ba4169c1bf0b39 0x88418742e18b72 0xc3620b83568443) (w 0x5aa187c1590309 0x5ae1b5879b056e 0x167215bc2270019 0x18dc1b786e90386)) (q (w 0xc562dc866f0cce 0x18dc06c85650ca1 0x1c6c0dd81b88663 0x5b40d040a5814a) (w 0x8dc15282a105b6 0x11b406a869482db 0xebc1d280a502da 0x1b2c10282fb046e)))) (q (q (q (w 0xebc11b848700f6 0x191419f83250662 0x16e4333866f062a 0x24e415082da814b) (w 0x185435c81af05ae 0xd9c0d940d5875e 0x84c06c80d50742 0x70c39184870a46)) (q (w 0x148c11b821302e6 0xcfc24387230662 0x18dc333866f0c8a 0x354212862681ab) (w 0x16e4052863701b2 0x106440d40a5862a 0x10dc10a40d58462 0x124c0b8806907b2))) (q (q (w 0x1942034c3af046e 0x19bc31b806901aa 0x29605286030cce 0x5b632d82ed11bd) (w 0xe8447682b10441 0x5b431383250132 0xd9c195824304b6 0x2694118895d0c8a)) (q (w 0xa7c19f865b0ca2 0xb820b6c5b90c6e 0x199c31b866f06de 0x1ff447488de82e7) (w 0x6be14f86f301b2 0x1d8a0d9c27910b5 0xb4c03382c7061a 0x124c0d988df06e6)))))) (q (q (q (q (q (w 0x6bc17683af0c06 0x199c033866f053e 0x23b20d7c65b0c6e 0xd1412d873900b6) (w 0x189c02dc34d053e 0x196c0b68173035e 0x199c31b866f0cda 0x16a2052c5b9014a)) (q (w 0x12e204ac09500f6 0x19bc33684a3014a 0x5b63808626814b 0xdcc0ff87530ab5) (w 0x25e41f4890a82e7 0x239c340825b015e 0x364161838f132a 0x25623b8094835f))) (q (q (w 0x6ce32883670799 0x113c4bc899504b5 0x196c0dcc0d90dee 0x6ee31b85b90c06) (w 0x36432d89b311bd 0xbb40dd86370c06 0x2ac32241bb8b72 0x6cc0dd82710696)) (q (w 0x6ce328866d014a 0x258c2d48695044d 0x1bf42aa8213047a 0xe2c19383af0e46) (w 0x2c20ddc0a5067e 0x85632280ab00f6 0x6cc0ddc0a50376 0x1ec13141b38ca2)))) (q (q (q (w 0x1fe43014237815a 0x31409342718c6e 0x20bc23c828112c6 0x9e6055848f0e9a) (w 0xcac19681bb04e1 0x6ce32885b90366 0xc9413080b10c89 0x2c605286510366)) (q (w 0x1ee4dc807b0155 0xc2204ac0951105 0x208c0d040ab88ca 0x592055c0ab0367) (w 0x10cc26a846508ee 0x123c05680ab0336 0xe5438e83670c06 0x199c32283270586))) (q (q (w 0x2c4328866d014a 0x132c11b871c82cb 0x19b4052816500f6 0x189a03dc0b10ca2) (w 0x2c4336807b0cb2 0x8f449a407b8b72 0x10cc26a82e9011a 0x2b42aa80ab0336)) (q (w 0x29424783270e3a 0x12ec04a416586ce 0x294328816510f2 0x13a4333409586ce) (w 0x194404a80a5042a 0x16e431b807b02da 0xd4a03dc0b10cda 0x25631b86670462))))) (q (q (q (q (w 0x16e2052c22703f9 0x99203dc07b012a 0x25620383af090e 0x59a03dc76100f5) (w 0x2c608881130196 0x22a065c6410c05 0x22e247882308ea 0x19841a5872d0901)) (q (w 0xdbc25181ff09d2 0x237418341118586 0x1b7c26a4113844a 0x180a0b6c48f02cb) (w 0x18dc337865b0222 0x6ee333807b03de 0x1ec32880a70195 0x32e09381b2814f))) (q (q (w 0xcfc0cd843302d9 0x42c0b382290196 0x32e03d80a70192 0x32c19182610b49) (w 0xe2c0dd807b014e 0x4cc04581a08197 0x22e06480ab0212 0xcfc0cd843302c9)) (q (w 0x4ca055c48f0116 0xfe08388cf007e 0x3ac30184af0e39 0x87412d803f021e) (w 0xc8c13082df05e6 0x29c06580ab0c4e 0x196c1b3836906da 0x6ec03d838b0c6e)))) (q (q (q (w 0x59a01fc66d0036 0x42c13a880500fa 0x1f603d81bb0196 0x6ec03d80ab014d) (w 0x18dc2438112814f 0x32403e80a704ea 0x13a419f83490c4e 0x6ec333807b007e)) (q (w 0xfe3b0866d0036 0x1f6035806f042d 0x1a52053c3110899 0x1c541db8213023e) (w 0xab417486d3028a 0x542065c48702f6 0xbac03e82d90d9a 0x22c13a8225060e))) (q (q (w 0x1344008651075e 0x189c24380c90216 0xe2c067833f0692 0x18dc333807b0586) (w 0x21402180ca80fb 0x29c09781330b3a 0x199c06784e906ce 0x1b5c05540858c6e)) (q (w 0x33c04280c90216 0x21603e807b0cce 0x214191872b0e39 0x196c088866f00fa) (w 0x6c01f80cf00f6 0x19b431b86670716 0x180c0f7807a807f 0x211a01fc761007e))))))) (q (q (q (q (q (q (w 0x46c17b407d80de 0x1161158044810b 0x257416f84a305b9 0x22e336865b06ce) (w 0x29e14f86a305c5 0x180c16f81a90115 0x128c053408b8c6e 0x12b2053c2df0352)) (q (w 0x1f408d884b040a 0x1ec32d80a70b3a 0x180c333803f0c8a 0xc74421407d8c6e) (w 0x2ae01f864500f6 0x42c04580c70701 0x22e055862700f6 0x22c03588cf00f9))) (q (q (w 0x2ac31380a70b3a 0x1ec31b865b0cda 0x264c33786670c06 0x2c2035c03f0c8a) (w 0x1ec18e836109ba 0x68203ec03f0c8a 0x1e442582050262 0x29c2ce80c700de)) (q (w 0x196c0b3807d0c4e 0x19b403d86030c6e 0x19ba037c03f0c8a 0x1ac333806f1326) (w 0x7bc3b0803f0c8a 0x2c2de403f80f6 0x1be00585ba80d7 0x127203cc00b0b55)))) (q (q (q (w 0x16b203dc31b01d2 0xe141664015802a 0x22e067807d8d62 0x29e20c89830675) (w 0x16da055c36500d5 0xd1c01f40b18016 0x18e437080bc818f 0x1bc063803f0036)) (q (w 0x81a037c669007e 0x7e2aa82f7003e 0xdac39682cf0b1d 0x8d416181ad0946) (w 0x2f40da863a817b 0x18c43a5862f100e 0x93c1b3803f00de 0xb0c1cc80670586))) (q (q (w 0x2f409a8054817b 0xdbc0da865480ab 0xb0c1cc874b06ce 0x31e0df8596817b) (w 0xfc3a580bd026a 0x15600d80550dc2 0x19c11881bf06f9 0x154316874b0c7a)) (q (w 0x13aa02ac01b007e 0x1dec0df859b0532 0x190c01f874b0c9e 0x6d403540bd80aa) (w 0x540c8836f007e 0x14b2065c0bd06ce 0x16cc4b8853b0652 0xd2c16186610462))))) (q (q (q (q (w 0xbb43a585b109d2 0x1bc0c880150196 0x32e05e803f063e 0xfc18289a50155) (w 0x32c05e8191002a 0x4943c4802c8157 0x3434a80c505ee 0x3c409481a10336)) (q (w 0x155416281b10712 0x121437e83f50b4e 0x16c44d285bd0a1a 0x2f40c880150e96) (w 0xfc005803f0156 0xbb44668070805b 0xb401f85b70192 0x2140964071817a))) (q (q (w 0xa644338089001e 0x13400688010712 0x19ac067810d04c6 0x3240e682b31132) (w 0x1e8c300400f8b6e 0x1d2c3278071001e 0x3242618191002a 0xb446684850b6e)) (q (w 0x3e17680bd007e 0xd8401f831b0745 0x1ec007402d801e 0xbbc01f404d807e) (w 0xcdc05686f680e3 0xfc18d802d02a6 0x27042fb402d801e 0x1d2c4e085fa810b)))) (q (q (q (w 0xd9c1e483a08113 0x8c418d836112ba 0x271c30340898112 0x3c04280891382) (w 0xb6016803f009a 0xc142e889c700d5 0x2c4e085a6810b 0x1340168015010a)) (q (w 0x1ea016c00f007e 0x193c05889c100e6 0x18d401f800f0e96 0x1434035400f805a) (w 0xc144d282df0ce6 0x1540c8801500f2 0x2c2016c00f007e 0x189431a803f0e02))) (q (q (w 0xb400786430596 0x1644351862a805b 0x17d424681bf0096 0x6c3a5861f0e26) (w 0x3c01f861b00f2 0x164c351863a809b 0x17dc24681bf0096 0x1d2c00d862f00e2)) (q (w 0x16c3444055807e 0x17ec465804b0caa 0x2e43a5864b0de6 0x2574040888080b7) (w 0x1f430340718946 0x33c069897d00e2 0x1d2c38980990bfa 0xb4499806f007e)))))) (q (q (q (q (q (w 0x16c02680b90036 0x1bc026801b00aa 0x33c0d84071807e 0x16c038809900e7) (w 0x134037803f00aa 0x22c035404d8036 0x2c2d385d10c82 0x1592005c3050e96)) (q (w 0x12c0d8806b019e 0x54005848d060a 0x6c016803f009a 0x26403986008017) (w 0x1d2c327801b0fae 0x18d401f800f0c4a 0xfc00580b10016 0x23b4091400b8ec2))) (q (q (w 0x16f404a8452801f 0x244c14540158b62 0x197427f402d8a4a 0x8241b58469022e) (w 0x8425587bd0416 0x7340ef80af0da6 0x2bc08c87d8807f 0x73436981df0042)) (q (w 0x7340b084190a56 0x1560b5877c809b 0x16e20f83710989 0x1ae31780690bed) (w 0xde0298037049d 0x1472037c053049d 0x6c1548947007e 0x68c0f485f6807f)))) (q (q (q (w 0x251c01f86050946 0xfe00d80670dca 0x258a038c47f12c5 0xc0405680c5108a) (w 0x18e421e8633067e 0x86c24a8653064e 0x2c00d80670c2e 0xd6c3644073807e)) (q (w 0x7fc1a1855b00f3 0x2424154861709d2 0x128c03381a30586 0x1a9203dc6e5127e) (w 0x24fc03d836b00f2 0x128c48488710346 0x251c01f81e700e6 0x19c30b82c30dca))) (q (q (w 0xf9201fc01b0552 0x1b6c11f87270172 0x1ce37280670f82 0x6c0df81f50b41) (w 0xfe01f82c30016 0x102a03cc03b0475 0x1ee4a3863506de 0x1f609a81bf0b35)) (q (w 0xfc335866900f6 0x9c31d403f8036 0x6c01f86e50462 0xdbc13f812a804f) (w 0xa8c33486350ef6 0x251c01f80270cd6 0xa142ca40278036 0xfe321800b037e))))) (q (q (q (q (w 0x1e0a03dc8151059 0x1cb405c8081866a 0x21603384a300f6 0x9e00d8027007d) (w 0x14a421380250cf5 0xdbc1a4853f0a8e 0x1b6c1cd87d10f36 0x161a012c2c3136a)) (q (w 0x16dc161800b03ea 0x9c00d85af037e 0x6f417c806e804f 0x36405781f3124a) (w 0x18e40e682470dee 0x90a01fc2c30c0a 0x8fc0fd8287008a 0x70c14140458586))) (q (q (w 0x194c31c804500df 0x9c03082ed007e 0x252201fc00b128e 0x2464133821b08ca) (w 0x12f43178733091e 0xd9c4da894700c2 0x8fc1a1833f0db6 0x26d40d740458016)) (q (w 0x22611f83430db6 0x25634183110e61 0x25404cc1c30b19 0x251c19380450112) (w 0x1b6c0138495007e 0x70c2c940458016 0x10ec14d4089826a 0x1edc16181cd048e)))) (q (q (q (w 0x251c25e838f0132 0x9c01f8045026a 0xd0c1a581b88157 0x224055809909d2) (w 0x11409a803f128e 0x86c07780a4808b 0xa3448c80cd001a 0x18bc39981710dfa)) (q (w 0x314181400d897a 0xc4c078846b08fe 0x2540638099854e 0x9c1938061001a) (w 0x26d40228947092a 0x8fc1a1833f0db6 0x165a006c03f0016 0x9c024803f8386))) (q (q (w 0x360068135008a 0x1bdc06c80bf11d5 0xcfc2014045839a 0xc9c03081c30132) (w 0x18040058027092a 0x2960e1859a812b 0x19a40228095026a 0x36006864f0c6a)) (q (w 0x229c4bc842d0581 0x18140e0829301b2 0x11603386170c72 0x2b4219808d1075) (w 0xc4414481010336 0x251c030836706d2 0x19c30b821b0dc6 0x10c15b40958016)))))))) (q (q (q (q (q (q (w 0xc0406280f112c6 0x1bf404a84e9067e 0xa0c3298639008a 0x9c193806100e6) (w 0x185c10d8947092a 0x10e005800d00ce 0x1eda022c9470a39 0x112039c335082a)) (q (w 0x17da022c2c30422 0x2564a38045030e 0xc0417f80710189 0x20ec062808c80e3) (w 0x66c1c48433047a 0x18bc1d7848700e2 0x1cc04a81e7030e 0x12f430b821b0086))) (q (q (w 0x1254013832700c2 0x2c006894700ce 0x102c05783be8087 0x25ac3e089b500a2) (w 0x18d4334807d00a3 0x3600689470086 0x8c41948243050d 0xbb431c823f0586)) (q (w 0x344a3802700c2 0x10e334806f0016 0xd0c399841b0891 0x251c4da86db047e) (w 0x1be31a80890586 0x5e40e380fb0ac5 0x14e41278369051e 0x1cc405282310586)))) (q (q (q (w 0x12f4021806f0462 0x10e0068947004e 0x1be31c82310999 0xe00180e30055) (w 0x9541a5837b09d1 0x15842a180030446 0x114290829d09f2 0x6b4117821b00e6)) (q (w 0x1b9448481e50c2e 0x19c17686350586 0xe440c64045928e 0x8c402886f50576) (w 0x251c021806f008a 0xc9c03084bd001a 0x360058495004e 0x364384876f1051))) (q (q (w 0x17e2021c1cd0dee 0x18b402180458092 0xb9445540518c7a 0x136418c82b5057a) (w 0x1b9c0d382f9049e 0x36447580af01fa 0x144022806f8dee 0x18b431f8643097a)) (q (w 0x116006863d004e 0xcbc028c1bf0b29 0x9c022863d091e 0x116005800d0c86) (w 0x1f9c172872d016d 0x97426c867d0ac6 0x1c611880d911d6 0x1ce118894b0cf9))))) (q (q (q (q (w 0x114118880300a1 0x3600686430c5a 0x2642d380190009 0x239c2d88495064e) (w 0x1b6c19f85b3136a 0x16ec2db82c30736 0x9c03082ed0b5a 0x11600685af0016)) (q (w 0x239c028c4090895 0x142409b81c503b2 0x161618019000a 0x16cc00280490b4d) (w 0xbb42dd85af0b6e 0x2c01385ad00c2 0x1600680450b62 0x1f240e589630b4d))) (q (q (w 0x12cc17b818909da 0xc2c22587231062 0x25cc19f81430466 0x7ec1cd81c706d2) (w 0xb0c2d989b50db6 0xbb42dd84870b62 0xc5c03686d2808b 0x7dc02080db029e)) (q (w 0xd0c12f40198032 0x112c204852e8083 0x8b44b840498a0e 0x141c29e804904a6) (w 0xcbc09b80448093 0x10402485b1091e 0x16cc2d682c30b76 0xc9c002800b05da)))) (q (q (q (w 0x1842d785b7092a 0x16005800d004e 0x144127801d0d91 0x141948231121a) (w 0x16b416185bb0082 0x342db85b30b5e 0x2c013806105da 0x2bc029849e800b)) (q (w 0x3601580ff0206 0x91400680790209 0x1a4302400d856a 0x1fc19c802c803b) (w 0x128c39687090e1a 0xae0348606804f 0x142c06180590275 0xcd416a8529005a))) (q (q (w 0xb6251807f11ea 0x83401e804f0ebd 0x3dc37381f111a2 0x1fc01680b5015e) (w 0x1aa016c1cd0946 0x1aa013c63b004e 0xe2c013863b005a 0x24fc33a81b6804f)) (q (w 0x200c1108121006e 0xcd4251872d058e 0x9c00240378172 0xcd409c40278c72) (w 0x1b4c0ad819e8083 0x2bc07b86e703e2 0x1060e681e30082 0x5da01bc0370109)))))) (q (q (q (w 0xf41a7818303b6 0x50c26f8553106a 0x19c29285290a7e 0x68c39684b9015e) (w 0x343f6403d80ce 0x101c164821b0df6 0xebc33d88f1028a 0x1f0405c861b007a)) (q (w 0xf2006c62f12d6 0x1163968081016a 0x110401888630ec5 0x1bec3f6856d127e) (w 0xebc164821b0452 0x73c33d88f1028a 0x20405789bd008a 0xcbc01b861b0aaa))) (q (w 0x3402085f70926 0x19c251872d00f6 0x9c31d800b0c5e 0x1ec431c80050716) (w 0x48412289c8801b 0xcd4082804d0ab6 0x9e251872d0676 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1393950400650893811374437990091773318988636178),(1,84023517546420924298870789),(2,131956428963893),(3,8120885333),(4,52),(5,983093),(6,628946081114469218645698846745),(7,26297235944888287109382148),(8,9408924968811421614233),(9,69518842933483376707182616),(10,628937921308084330698723622936),(12,20771479608897131142617965826664636440),(13,40),(14,9372026980356936089640),(15,117110270361640),(18,172884213875445638082063100918227829882912),(19,2576175538829649066666827129757716),(20,123155570753623),(21,9372026980357070307368),(22,172884213875445638082026103847288578514969),(23,139649050722388),(26,123709286195286),(28,34088551882759),(30,93547249999298835289946083367054047928785252567392260),(31,126450682626064),(33,30830818381368988665118745),(35,4686031507602916499503),(37,140204243288247),(38,38387564214363323697111065),(42,1010281480482142292326793142369),(43,2271892347914856051129993424060432),(45,572024230469443663),(46,2292174755704897595169913910214665),(47,1148474535667228713),(52,1144046262251085864),(55,20937633108369943395145432562328150041),(56,2535581006945671980395787584970777),(57,140194645467158),(58,53332018831430),(59,87046238094972701852762121),(61,4686022496002326732808),(65,30239724216356),(67,314474553374970580061945258039),(69,1148549861811691543),(71,1148550411231887567),(72,1085491220154327193),(73,319785813670150151),(75,262470492369517728866528059396),(77,85233956170207278378991634),(80,123314344774356047726518348),(81,38388006967737494226149385),(83,38388006967746292265566263),(84,534836343844368509610429292553),(93,29140078370836),(96,29140078370824),(104,38387305946409104467894297),(106,824228558381310039),(111,68727664648261),(112,25995041347460474903633926),(114,30240126902313),(115,134155519828121),(118,1148544913673478184),(121,69827377856604),(142,2576175536713696800435846708125749),(144,69826572320815),(145,1837514832153214980),(158,2150150837085366486082543937691666),(159,56630687481875),(160,33854018585813373099032620),(161,26643054691),(165,1315075283132653572),(166,2576145826152495624817026944516100),(169,1013432526202118348),(177,15033639008),(180,262470492369517728868474404903),(183,68725986992187),(184,127005875298344),(185,314474552821469166011251343404),(186,563017030140936269),(187,53882311630898),(189,1117024664621465641),(190,1117026855590109201),(192,29140078370854),(196,549493036447866899),(197,140201423978641),(199,3099219650765100589062),(201,51682885427219),(202,1639378991356551227),(203,2576175538527085525350891032846377),(204,917590),(206,4649056922773817245740),(207,2576128481994701683951419802140678),(209,563017031214538760),(210,67294743462148079762474585885774282784),(219,2535563671553217339956758638018564),(223,145),(224,47832447131655),(225,1187880),(226,62128245579783),(228,2576175537922954643422806941294636),(232,34156065577756802240815124),(233,232759024621528839717696741380),(234,207992666979528472166138044437),(235,508963389318750249),(245,21103786607840336615563641015282843652),(247,1499289),(250,544997682687844369),(251,215426956307248636475016888324),(252,17114497145),(253,53332153065504),(255,69827377741886),(256,1035927976162017302),(257,572025879065714767),(262,122106193817080500637327413),(263,4132561606655657492524),(264,508950742049398831),(268,563009333156831302),(271,38388006958739093010702380),(284,495452589698260999),(288,22542538678277),(308,4501446954582133850135),(309,120406322233476),(310,116560447348790),(311,27381252195),(313,262472608284926529640654798918),(316,77077876478043214218698935),(317,563017029201076269),(319,69827377602630),(327,1787985682753593353),(328,69827377635407),(329,53332153065480),(330,4612190471068911763515),(331,123709689569425),(334,1842030525603495980),(335,69826572378191),(341,2576143351783574328584661903982636),(343,139652204839033),(356,1062973771169169572),(359,262474421489111940855482228757),(360,8707854111820072910996),(376,69827377618952),(378,15089828494601804316697),(380,1764745439023238241396491630592018),(382,29139809665029),(390,74357461319936292107395080),(391,56628003282952),(400,17114652897),(407,1107952036370259985),(410,3959857172),(412,314474553079579449162203340806),(413,572025879736934462),(416,345763442882077277980503196504808394792982),(424,1567320846489067604),(431,8302030245798761136152),(443,32040076422541273759072332),(447,126458065264742),(457,572025875709927444),(468,563017027187785773),(470,2751635461),(472,56631157776422),(482,69826572550191),(486,17114652894),(487,314474552821482660866946351148),(491,123709353918617),(500,218254735982601),(501,572019281996038231),(512,2751758361),(518,119688342123808048571596858),(519,1639371844329504812),(534,53332421566486),(542,1736828),(553,8523849836),(556,1010191112170172821290177101856),(564,34088551882774),(588,69825901322327),(615,32039744214495517106053145),(616,17114710238),(617,563001636575420442),(619,213856219611140),(623,218254266122244),(625,1751958533056086060),(627,224851335888900),(630,36876001039406278252265522),(631,11953882019111395975172),(635,3186967),(638,105181158474429108314603596),(640,3318043),(645,3318049),(648,3219749),(649,309517049934656576951461183520),(656,1769972931565568044),(658,1783483730447679532),(660,1819512527466643500),(671,3252549),(676,1824016129241759820),(678,1783483732595425356),(679,27112816739),(685,3910993502292410744876),(689,67625804152854),(767,60480052510807),(776,604181237950323938583386914886),(825,56631157776466),(829,3959857188),(837,84122774044758),(842,119861063303365),(850,32039854985043497118449708),(854,572025878663061551),(858,8523849820),(863,572010484829143110),(868,32039855012066195602448388),(873,3691421732),(876,1085491219751674061),(881,62128917102600),(883,30240126844950),(891,3691421716),(908,2751774745),(918,68727664943149),(927,495452589698629654),(936,38387490413869084560539692),(937,69827377741871),(944,241),(945,69827377872990),(954,62126970707985),(958,572025879736934494),(961,32040076255883895471611920),(967,60480052453414),(972,32040076400016677880995856),(973,14942434715138039472204),(975,463924642386993193),(978,69827377872958),(980,140203907670238),(981,391843407506776071),(984,107),(987,8389361723),(990,69825297080375),(992,22542136057876),(995,33854018585804027250196524),(996,3099300731501378945030),(1007,17114734823),(1025,62127104794641),(1028,29140413947945),(1039,17114710241),(1042,9408947485154250383430),(1047,140202833838288),(1050,1459212463454093316),(1058,12012920852),(1063,127005875388582),(1064,262460819782225059435908317188),(1070,563017031214538822),(1073,2535603289866083888252071090208774),(1075,972861642084851847),(1083,1297059234885861385),(1084,140202833830071),(1085,17113669727),(1087,572025879535558743),(1096,47833319546887),(1102,391843406902665236),(1104,56630687506451),(1106,60480052543575),(1109,38085074460002242498510924),(1110,47832447107091),(1113,8214690355266556165292223898001429),(1115,1013430876934627473),(1122,314468810017979606455237853228),(1123,237700507322684549345761624070),(1128,30829305680793252013326340),(1132,7584202849),(1140,69825095983126),(1141,391847256133115929),(1143,572025878663061566),(1144,8389492795),(1155,1787976885586771972),(1162,2535581007852477025574502607257678),(1163,563017031214809165),(1164,6375989316),(1165,571987392802971689),(1166,62125561405457),(1173,56630687752199),(1174,56631426015279),(1177,391835709247488007),(1183,69827377619015),(1187,16107004001),(1196,123315045764145496264917068),(1200,1992356458997481521156),(1203,382836208453361669),(1208,1459212464125739078),(1211,1148474535667228697),(1212,1842001386330562566),(1214,463918594938707993),(1220,7181492294),(1221,2535563671855190409825249164050436),(1223,1639371844329447468),(1225,2089185),(1235,68727664795739),(1239,51133398310982),(1240,50583239565331),(1242,68725986926624),(1249,8389386331),(1250,17046683664),(1252,56629546967087),(1254,21442624430087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb3c148805d049d 0x128c48b877d06ee 0xc605780b90832 0x1df401380379386) (w 0x13dc001814a804f 0x78428385050a22 0xb1c22e82350276 0x156c090892d1392)) (q (w 0x128c396833b009a 0x1df401b8335004e 0x141c586390c76 0xcd42ad4003801a) (w 0x9c4d38030804f 0x344251872d00f6 0x18ec033833b0efa 0x141c580030c72))) (q (q (w 0x144c98631001a 0x36248804a8007 0x9e0b88845109d 0xc632986f70c0a) (w 0x231a01bc2fd09bd 0x18140698493065e 0x1f0444e89330202 0xe2c329803100ce)) (q (w 0xc60058003000a 0x19c41f5845d03bd 0x114a018c0030062 0xa7c00386b5122a) (w 0x68c04b40418016 0x18c40180170202 0xe4c0b9803f003e 0xcd432a85fb0946)))) (q (q (q (w 0x5cc02040178dee 0x7e19a838b0726 0x5c00f80270c0d 0x1a413640178dee) (w 0x2c37b801706fe 0x247438c40178f62 0x7e28485250276 0x7c12b825909f9)) (q (w 0x40406980370ab2 0x19c3e080bb1266 0xcd4003838b002e 0x262403840178016) (w 0x27242ad401f8462 0xfe19a833b0726 0xfc020c1c30b41 0x7c11888031312))) (q (q (w 0x75a022c38b002e 0x121c1db87830756 0x5ec157802f0436 0xfc4be87c10176) (w 0x2624401801f008a 0xcd400b83bd0462 0x141c584950062 0x5e0058003000e)) (q (w 0x93c0e282bd0f31 0x11c07e88d105f2 0x23ac02188e90dce 0x197c05780b501b2) (w 0x194c00e800b053e 0x23a4105814c803b 0x2d406c88eb0382 0xda00fc29f015e))))) (q (q (q (q (w 0x2c003853f09de 0xbe03380af016a 0xc627f809b0819 0x150c41a826f04d1) (w 0xbd408184ab039e 0x156409d83510062 0x124c197802f0a12 0x74033801f0c0a)) (q (w 0x197c05780b5000e 0xe2c0058653053e 0xc0028671002e 0x25e407c8122803b) (w 0x8c420c82390e7e 0xc0038671003a 0x7600b80b50016 0x93200fc02d0085))) (q (q (w 0xb6364854d120e 0x23a40b980d70671 0xb2017c4a30e5a 0xc600580070346) (w 0x153429284090789 0x1cb402983e90672 0x7c01780310946 0x5da00fc29f0946)) (q (w 0xf445981cf0a9e 0x2d400384b90062 0x68c03d829f015e 0x7c00584a300ce) (w 0x7e3d880af016a 0x198c015806f0085 0x2712015c01f0caa 0xabc24a848702fa)))) (q (q (q (w 0x7400f802b0016 0x141c58003002e 0x9fc02e8030803f 0x1c251829f0932) (w 0xae00582311312 0xbe11888030082 0xbc033800f0681 0x8c401582af06c2)) (q (w 0x2d4057801d003e 0x1c0028017015a 0x12001c00b0006 0x1e92001c0031326) (w 0x3e2ad81ff0282 0x193c37b80270c01 0x4ec15f824a802f 0x82c462850b01be))) (q (q (w 0xea41e6866b041a 0x158c02989cd06ce 0x69c17c88d10632 0x73406c88eb0dce) (w 0x19a432786570716 0x5e00b80af016a 0x5c30080ed00d1 0xc31a80050c9e)) (q (w 0x1edc2b98194802f 0x22740e084cf12f2 0xc4413f854c803b 0x14940b9875306ea) (w 0x7c190866a803f 0x2ec08080d3006e 0x19c3278933066a 0x7e32b8669003a)))))) (q (q (q (q (q (w 0x6140ed815710c5 0x19c3a983750802 0x15c2013c4a3015e 0x23c40ca827d1166) (w 0x128c00e84b9001e 0x3e03380c1004e 0xd8400782790cd5 0x1894327838b003e)) (q (w 0x19a400e8601000e 0x18d400b86570016 0x18d2007c003000a 0x27243d240178006) (w 0x9fc1c987510d4a 0xcd411882030932 0x25dc0068600803b 0x2d4147802c801b))) (q (q (w 0x126413f801d0a9a 0x7e45082310406 0x19a400f800d0cd5 0xc32b8017000e) (w 0x169a001c00b001e 0xc842de400d80d2 0x5e00185ac801f 0x16ac36981450029)) (q (w 0x2c00b84bd000e 0x12f400680030b76 0x1400780030b62 0x16ea006c0030b62) (w 0x3542d3400f8006 0x16dc2dd8231014e 0x5600b8003001a 0xef4002808b00e5)))) (q (q (q (w 0x542de8017001a 0xcc4b0400d8006 0x2464127873f0046 0x8c445582b50836) (w 0x17fc2208610802b 0x23a42764015802a 0x7ac17380db003f 0x114c36984090292)) (q (w 0x8e14f84a3039a 0x123c19781bf0b0d 0x16dc2d380230b7a 0x2c2d8800d0b66) (w 0x9e00180170b76 0x68c03d88c5079d 0xae251872d0146 0x262c4b082e7003d))) (q (q (w 0xebc164821b1122 0x5140a484070812 0xcd433d88f10f6e 0xa7c251802b039e) (w 0x16c400685b30b6e 0x5c00385ab0b76 0xc01381e70016 0xa5c1af882e803f)) (q (w 0x16f440f88790866 0x124c1978587003e 0x16c400685b7004e 0x1400b80070b56) (w 0x19ca00fc0030016 0x106c22a845b10c6 0x574009879f115a 0x342d981cd0382))))) (q (q (q (q (w 0xc2db800f077a 0x4e00f80170462 0x1cfc4e4809f0001 0x7420c833b08a6) (w 0x2c003829f0932 0x26bc00a40018462 0x12e425b80ad067e 0x2094396885d03a2)) (q (w 0x8c4002838b070a 0x124400385ab090e 0x3c00b80010b7a 0x16dc2d9800d003e) (w 0xc00985a70016 0x21fc31f40018ec2 0x7540f8400387f2 0x160e6820b0cf6))) (q (q (w 0x9fc101821f0391 0x1afa006c4990462 0x1eda007c4a304f6 0x141c43b4013832e) (w 0x144c3e385210526 0x1ab41b7887f0026 0x14a200ac00b000e 0x2c00386ad0026)) (q (w 0x19418786a4802f 0x5c13f8057052a 0x1264101827f0a92 0x5e118800b000e) (w 0x83c4b882190141 0x150c118800b000e 0x1dc127401d853a 0x7415d834b0492)))) (q (q (q (w 0x7611885290a16 0x9cc0c7815f0761 0xcd43db867b0696 0x7e118800b000e) (w 0x9e3c7887b0761 0x304007806500ad 0x1264101827f002e 0x5e118800b000e)) (q (w 0x1164015c34b12b1 0x51420382d0805b 0x1edc33d88f1067e 0x4dc15c82aa805f) (w 0xe5c1ca876309a6 0x138c28285290f36 0x121c07380008063 0x58c00580350067))) (q (q (w 0x54c04840378002 0xcc014403d8db2 0x77a014c001006e 0x407a81dd031e) (w 0xde0e680dd0067 0x8400080f503a5 0x860e681df03ba 0x3d401b813f0f91)) (q (w 0x201fc92b0002 0x4f4369404183de 0x197c1b787bd0326 0x18e4021c01b1236) (w 0x841b387a8808b 0x6c334805f0ca6 0x18e4022867105da 0x2364247830c808f))))))) (q (q (q (q (q (w 0x1b9c0bf8653075e 0xb0c01b86d3007e 0x18e4176801b008e 0xfe30280450ce2) (w 0x1a5201ec31d0079 0x1f2404e822904d6 0x1dd42cf8867116e 0x3241eb83610436)) (q (w 0x418e82ed01ea 0x19a400d81cd0f56 0x18e40008163007a 0x94201fc605007e) (w 0x3cc207898f04ee 0x692015c2f10056 0xac0328137136a 0x138c14e850b0ade))) (q (q (w 0x407a80130a52 0x4dc01240138036 0x14a414e850b00aa 0xcd2012c00101ea) (w 0x1600080f5000a 0x6c48d80e50025 0xb0c0fa80248027 0x128c002801300b6)) (q (w 0x6c07282ed1236 0xca009c6310016 0x960e684690072 0x8a4112868b0315) (w 0x164c012819d005e 0xbb424a848702fa 0x4064863101ca 0x2c00d81990c76)))) (q (q (q (w 0x4c0cc82c30422 0xc6449f811c8027 0x137c12081ed085a 0x140c985250dee) (w 0x246c477836f0006 0x7343d5838b01ca 0xd2c14a40038036 0x10b40ce836d0f6e)) (q (w 0x39401b80250042 0xb2010c0030036 0x19409b89b503f6 0x139c26b8505030a) (w 0x55404188ad0292 0x1eac00080f50042 0xbb4009801b039a 0x6c00080f50032))) (q (q (w 0x192a00cc2ed0026 0x198c4a388a50fbe 0xc00c83f907f6 0x7da009c2ed0026) (w 0x50c0c486f7075a 0x128c48d80050a4a 0x3d400d80e5001a 0x4c01440058002)) (q (w 0x460478010801b 0x5a2006c00d007d 0x3c0c084b90686 0x407a8017002a) (w 0x5d435684a30036 0x17f4000816306de 0xfc251800d0bee 0x343008001007a))))) (q (q (q (q (w 0x117c404801c801f 0x19cc1d881ab003e 0x6c07a85ff0402 0x58c2fb85fd007e) (w 0x3c30387df0bf6 0x4e00686010002 0x74452845d1011 0x13440ac801f082e)) (q (w 0x4c1b3802700e6 0x6c07a87df0bf6 0x181c2fb85fd007e 0x40b18601001e) (w 0xc740084013801a 0x180400786070026 0x1632007c00d0002 0x1254243817d037e))) (q (q (w 0x34005800f0036 0xc2007c43d001b 0x1b9c01d811500ea 0x14a442881b70a02) (w 0x5bc4b3891b1362 0x18c430d863b0692 0x3c07281f901ea 0x34136800102c6)) (q (w 0x18aa008c00b0036 0x3c00880070006 0x9b40fc800102c6 0x3401a800b001a) (w 0x188400240118016 0xabc1368011000e 0x2c006800f03f2 0xe407086f6800b)))) (q (q (q (w 0x2c006861b04da 0x214404986e2801f 0x1b4c0a3819f0152 0x82c0ef80ad0166) (w 0x140e68323001e 0x186c4b3863102c6 0x125413681f90c76 0x34000800b0036)) (q (w 0x18ac0018042801f 0x40b1800f000e 0x2c006826d03f2 0x6005800d006a) (w 0x10f404384190045 0xabc00080070c42 0x340fc826d000a 0x24020800b0036))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h15 h28 h33 h36 h44 h52 h58 h59 h64 h78 h79 h81 h92 h95 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u86 := (R u94 (R u88 (R u85 Z1104 85) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1393 u95 95),(R u101 (R u85 Z2742 85) 101),Z4061⟩,⟨Z300,(R u101 Z1932 101),(R u121 Z2945 121),Z300⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2165,Z3447,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R Z1011 u24 24) u28 28) u52 52) u148 148),Z2416,Z3866,(R (R (R (R Z1011 u24 24) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u36 Z1727 36),Z2815,Z4118⟩,⟨(R u1 Z414 1),(R u101 Z1985 101),Z3105,(R u1 Z414 1)⟩,⟨(R u94 (R u78 Z703 78) 94),Z2268,Z3517,(R u94 (R u78 Z703 78) 94)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u93 93),(R Z2483 u80 80),Z3917,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u93 93)⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z1819 36),Z2862,Z4136⟩,⟨(R u78 Z486 78),Z2025,Z3227,(R u78 Z486 78)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2330,Z3639,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2607,(R Z4017 u90 90),(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z158,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4159 u126 126)⟩,⟨(R Z534 u15 15),(R u57 Z2070 57),Z3322,(R Z534 u15 15)⟩,⟨Z954,(R u78 Z2368 78),Z3752,Z954⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2646,(R (R Z4040 u90 90) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1470 u30 30) u157 157),Z2767,Z4082⟩,⟨(R u79 Z335 79),(R u101 Z1941 101),(R u121 Z3026 121),(R u79 Z335 79)⟩,⟨Z600,Z2169,Z3471,Z600⟩,⟨(R u88 Z1016 88),(R u79 Z2428 79),Z3900,(R u88 Z1016 88)⟩⟩,⟨⟨(R u65 Z64 65),(R u114 Z1758 114),Z2830,(R Z4122 u126 126)⟩,⟨(R u65 Z446 65),(R u101 Z1995 101),(R u57 Z3117 57),(R u65 Z446 65)⟩,⟨(R u79 Z763 79),Z2276,Z3524,(R u79 Z763 79)⟩,⟨(R u21 Z1141 21),(R (R Z2487 u80 80) u128 128),Z3927,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R Z2884 u24 24) u52 52) u64 64) u184 184),Z4140⟩,⟨(R u78 Z498 78),Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z498 78)⟩,⟨Z897,Z2341,Z3661,Z897⟩,⟨(R u88 (R Z1231 u86 86) 88),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4024 u107 107),(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨Z162,(R u101 Z1896 101),(R u121 Z2933 121),(R Z4163 u126 126)⟩,⟨(R u79 Z543 79),(R u121 Z2096 121),Z3328,(R u79 Z543 79)⟩,⟨Z962,Z2383,Z3769,Z962⟩,⟨Z1353,Z2678,(R Z4045 u90 90),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1577 u15 15) u32 32),(R Z2778 u50 50),Z4094⟩,⟨(R Z349 u69 69),(R u37 Z1960 37),(R u121 Z3038 121),(R Z349 u69 69)⟩,⟨(R (R Z616 u80 80) u92 92),Z2188,Z3489,(R (R Z616 u80 80) u92 92)⟩,⟨Z1025,Z2444,Z3907,Z1025⟩⟩,⟨⟨Z88,(R u36 Z1773 36),Z2841,(R Z4127 u107 107)⟩,⟨Z463,Z2011,(R u121 Z3143 121),Z463⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u37 Z2287 37),Z3560,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨(R (R Z1154 u24 24) u151 151),(R u114 Z2588 114),Z3933,(R (R Z1154 u24 24) u151 151)⟩⟩,⟨⟨Z149,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u88 Z2904 88),Z4151⟩,⟨Z515,Z2051,(R (R Z3261 u95 95) u128 128),Z515⟩,⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R Z2352 u14 14),Z3668,(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨(R u57 Z1245 57),Z2627,Z4029,(R u57 Z1245 57)⟩⟩,⟨⟨Z181,Z1905,(R u121 Z2937 121),(R Z4167 u126 126)⟩,⟨(R u79 Z555 79),Z2135,Z3412,(R u79 Z555 79)⟩,⟨Z971,Z2390,Z3816,Z971⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2691,(R Z4049 u90 90),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1704 65) 101),Z2811,Z4102⟩,⟨(R (R Z377 u24 24) u136 136),(R u37 Z1971 37),(R (R Z3101 u92 92) u128 128),(R (R Z377 u24 24) u136 136)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3500,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1052 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1785,Z2852,(R (R Z4131 u107 107) u126 126)⟩,⟨Z475,Z2020,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z475⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u101 Z2311 101),Z3613,(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1168 85),(R u114 Z2592 114),Z3937,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u37 Z1885 37),(R u57 Z2925 57),Z4155⟩,⟨Z522,(R Z2062 u100 100),Z3318,Z522⟩,⟨Z943,Z2356,Z3745,Z943⟩,⟨(R u121 Z1277 121),Z2642,Z4033,(R u121 Z1277 121)⟩⟩,⟨⟨(R u78 Z284 78),(R u37 Z1910 37),(R u121 Z2941 121),(R u78 Z284 78)⟩,⟨Z567,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424,Z567⟩,⟨(R Z983 u81 81),(R Z2406 u15 15),Z3823,(R Z983 u81 81)⟩,⟨(R (R Z1389 u92 92) u95 95),(R u37 (R u21 Z2716 21) 37),Z4056,(R (R Z1389 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1458 21),(R u101 (R u85 Z2745 85) 101),Z4062⟩,⟨(R (R Z326 u5 5) u15 15),(R u101 Z1933 101),(R u121 (R u114 Z2974 114) 121),(R (R Z326 u5 5) u15 15)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2166,Z3449,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u79 Z2417 79),Z3868,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1737 u33 33) u50 50),Z2823,Z4119⟩,⟨(R u1 Z420 1),(R u101 Z1986 101),(R u57 Z3106 57),(R u1 Z420 1)⟩,⟨(R u94 (R u78 Z714 78) 94),(R (R Z2270 u100 100) u107 107),Z3519,(R u94 (R u78 Z714 78) 94)⟩,⟨(R u21 Z1083 21),(R (R Z2484 u80 80) u128 128),Z3922,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1822 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨Z489,(R u36 Z2028 36),Z3231,Z489⟩,⟨(R u21 (R u1 Z849 1) 21),Z2332,Z3641,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2610,Z4018,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z1892 101),(R u121 Z2930 121),Z4160⟩,⟨(R Z538 u15 15),(R u57 Z2074 57),Z3323,(R Z538 u15 15)⟩,⟨Z956,(R u78 Z2370 78),Z3756,Z956⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R u114 Z2674 114),(R Z4041 u90 90),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1566,Z2768,(R Z4084 u107 107)⟩,⟨(R u79 Z343 79),Z1957,(R u121 Z3027 121),(R u79 Z343 79)⟩,⟨(R (R Z612 u80 80) u92 92),Z2181,Z3473,(R (R Z612 u80 80) u92 92)⟩,⟨Z1018,Z2435,(R Z3901 u90 90),Z1018⟩⟩,⟨⟨(R u65 Z65 65),Z1765,Z2832,Z4123⟩,⟨Z455,(R u101 Z1996 101),(R u57 Z3118 57),Z455⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u37 Z2278 37),Z3525,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u21 Z1142 21),Z2488,Z3929,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R (R Z2885 u24 24) u52 52) u64 64) u184 184),Z4148⟩,⟨Z500,Z2035,(R (R (R Z3236 u59 59) u64 64) u191 191),Z500⟩,⟨(R Z906 u50 50),Z2343,Z3663,(R Z906 u50 50)⟩,⟨Z1235,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025,Z1235⟩⟩,⟨⟨Z172,(R u101 Z1898 101),(R u121 Z2934 121),Z4164⟩,⟨(R u79 Z544 79),(R u121 Z2100 121),Z3351,(R u79 Z544 79)⟩,⟨Z967,Z2385,Z3773,Z967⟩,⟨Z1355,Z2682,(R Z4046 u90 90),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1692 65) 101),(R u114 Z2791 114),Z4096⟩,⟨Z353,(R u37 Z1961 37),(R u121 Z3040 121),Z353⟩,⟨(R (R Z617 u80 80) u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3491,(R (R Z617 u80 80) u92 92)⟩,⟨(R u88 Z1028 88),Z2450,(R Z3908 u107 107),(R u88 Z1028 88)⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1774 36),Z2849,(R Z4128 u107 107)⟩,⟨Z469,(R u36 Z2016 36),Z3166,Z469⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u37 Z2290 37),Z3608,(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨(R u88 (R u85 Z1156 85) 88),(R u114 Z2589 114),Z3934,(R u88 (R u85 Z1156 85) 88)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 Z1873 37),(R Z2906 u128 128),(R Z4152 u126 126)⟩,⟨Z516,Z2052,(R (R Z3262 u95 95) u128 128),Z516⟩,⟨Z936,(R Z2353 u14 14),Z3670,Z936⟩,⟨(R u57 Z1248 57),Z2629,Z4030,(R u57 Z1248 57)⟩⟩,⟨⟨Z184,(R u37 Z1906 37),(R u121 Z2938 121),Z184⟩,⟨(R Z562 u107 107),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415,(R Z562 u107 107)⟩,⟨Z972,Z2394,Z3817,Z972⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2698 u100 100),Z4052,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1712,Z2812,(R Z4114 u107 107)⟩,⟨(R Z401 u80 80),(R u37 Z1972 37),(R Z3102 u92 92),(R Z401 u80 80)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2261,Z3501,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1057 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3914,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1791 u33 33),Z2855,(R Z4132 u107 107)⟩,⟨Z479,(R u36 Z2022 36),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z479⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z2317 101),Z3632,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1171 85),(R u114 Z2593 114),(R Z3938 u126 126),(R u85 Z1171 85)⟩⟩,⟨⟨Z155,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2926 57),Z4156⟩,⟨Z528,(R Z2063 u100 100),Z3319,Z528⟩,⟨Z944,(R u78 Z2359 78),Z3746,Z944⟩,⟨Z1296,Z2643,(R Z4034 u90 90),Z1296⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1911 37),(R u121 Z2942 121),(R u78 Z288 78)⟩,⟨Z570,Z2145,Z3427,Z570⟩,⟨(R Z985 u81 81),(R Z2408 u15 15),Z3824,(R Z985 u81 81)⟩,⟨(R (R Z1390 u92 92) u95 95),(R u37 (R u21 Z2719 21) 37),Z4058,(R (R Z1390 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1461 21),(R u101 (R u85 Z2746 85) 101),(R Z4063 u126 126)⟩,⟨(R u79 Z331 79),(R u101 Z1934 101),(R u121 Z2975 121),(R u79 Z331 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2167,Z3469,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R Z1014 u24 24) u28 28) u52 52) u148 148),(R u79 Z2418 79),Z3872,(R (R (R (R Z1014 u24 24) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u114 Z1755 114),Z2824,Z4120⟩,⟨(R Z429 u137 137),(R u101 Z1987 101),(R u57 Z3111 57),(R Z429 u137 137)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z2273 u100 100) u107 107),Z3521,(R (R u78 Z719 78) u80 80)⟩,⟨Z1129,(R (R Z2485 u80 80) u128 128),(R Z3923 u90 90),Z1129⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1825 36),(R (R (R (R Z2881 u24 24) u52 52) u64 64) u184 184),Z4138⟩,⟨(R u78 Z492 78),(R u36 Z2029 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z492 78)⟩,⟨Z883,Z2335,Z3644,Z883⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2613,Z4021,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1894 101),(R u121 Z2931 121),Z4161⟩,⟨(R u79 Z539 79),(R u57 Z2076 57),Z3325,(R u79 Z539 79)⟩,⟨Z957,(R u78 Z2373 78),Z3757,Z957⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u114 Z2675 114),(R Z4043 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1571,Z2769,Z4086⟩,⟨(R u79 Z344 79),Z1958,(R u121 Z3029 121),(R u79 Z344 79)⟩,⟨(R Z613 u80 80),Z2183,Z3475,(R Z613 u80 80)⟩,⟨(R u88 Z1021 88),Z2437,Z3902,(R u88 Z1021 88)⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1770 36),Z2837,(R Z4124 u107 107)⟩,⟨Z459,(R u101 Z2000 101),(R u57 Z3124 57),Z459⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z2281 37),Z3557,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1143 21),(R (R Z2511 u33 33) u50 50),(R Z3930 u107 107),(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u88 Z2892 88),Z4149⟩,⟨(R u78 Z503 78),Z2045,(R (R Z3259 u95 95) u128 128),(R u78 Z503 78)⟩,⟨(R Z908 u50 50),Z2346,Z3665,(R Z908 u50 50)⟩,⟨(R u57 Z1239 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4027,(R u57 Z1239 57)⟩⟩,⟨⟨Z175,(R u101 Z1901 101),(R u121 Z2935 121),(R Z4165 u126 126)⟩,⟨Z546,Z2117,Z3372,Z546⟩,⟨Z969,Z2387,Z3774,Z969⟩,⟨Z1358,(R u114 Z2684 114),(R Z4047 u90 90),Z1358⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 (R u65 Z1698 65) 101),(R (R Z2803 u86 86) u126 126),Z4098⟩,⟨(R Z375 u136 136),(R u37 Z1969 37),Z3052,(R Z375 u136 136)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1044 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z1775 36),Z2850,(R Z4129 u107 107)⟩,⟨Z473,(R u36 Z2017 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z473⟩,⟨Z795,(R Z2299 u173 173),Z3610,Z795⟩,⟨(R u88 (R u85 Z1159 85) 88),(R u114 Z2590 114),Z3935,(R u88 (R u85 Z1159 85) 88)⟩⟩,⟨⟨(R u36 Z151 36),(R u37 Z1875 37),(R u57 Z2923 57),Z4153⟩,⟨Z520,Z2057,(R Z3263 u95 95),Z520⟩,⟨Z941,(R Z2354 u14 14),Z3689,Z941⟩,⟨(R u57 Z1251 57),Z2630,Z4031,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z190 u100 100),(R u37 Z1907 37),(R u121 Z2939 121),(R Z190 u100 100)⟩,⟨Z565,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3420,Z565⟩,⟨Z980,Z2399,Z3820,Z980⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2700,Z4054,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1723 36),Z2813,Z4115⟩,⟨Z406,(R u37 Z1974 37),(R (R Z3103 u92 92) u128 128),Z406⟩,⟨(R u79 (R u78 Z648 78) 79),Z2262,Z3505,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2462,Z3915,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1810,Z2856,Z4134⟩,⟨(R Z480 u14 14),(R u36 Z2023 36),Z3211,(R Z480 u14 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2325,Z3633,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2594,Z3939,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u36 Z156 36),(R u101 Z1889 101),(R u57 Z2927 57),Z4157⟩,⟨Z532,Z2064,Z3320,Z532⟩,⟨Z945,(R u78 Z2362 78),Z3747,Z945⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2644,(R Z4037 u90 90),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z291 78),(R u37 Z1913 37),(R u121 Z2943 121),(R u78 Z291 78)⟩,⟨Z576,Z2154,Z3430,Z576⟩,⟨Z989,Z2411,Z3825,Z989⟩,⟨(R Z1391 u92 92),(R u37 (R u21 Z2720 21) 37),Z4059,(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1462 21),Z2753,Z4064⟩,⟨(R u79 Z334 79),(R u101 Z1939 101),(R u121 (R u114 Z2980 114) 121),(R u79 Z334 79)⟩,⟨Z593,Z2168,Z3470,Z593⟩,⟨(R (R (R (R Z1015 u24 24) u28 28) u52 52) u148 148),(R u79 Z2424 79),Z3895,(R (R (R (R Z1015 u24 24) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1756,Z2829,Z4121⟩,⟨(R u65 Z443 65),(R u101 Z1988 101),(R u57 Z3112 57),(R u65 Z443 65)⟩,⟨(R u79 Z761 79),(R (R Z2274 u100 100) u107 107),Z3522,(R u79 Z761 79)⟩,⟨(R u21 Z1140 21),(R (R Z2486 u80 80) u128 128),Z3924,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1831 36),(R (R (R Z2882 u24 24) u52 52) u184 184),(R Z4139 u126 126)⟩,⟨(R u78 Z496 78),(R u36 Z2030 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z496 78)⟩,⟨Z894,Z2340,Z3645,Z894⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4023,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 Z1895 101),(R u121 Z2932 121),Z4162⟩,⟨Z541,(R u57 Z2080 57),Z3327,Z541⟩,⟨Z959,Z2382,Z3765,Z959⟩,⟨Z1341,(R u114 Z2677 114),(R Z4044 u90 90),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1574 u15 15) u32 32),(R Z2776 u50 50),Z4090⟩,⟨(R u79 Z346 79),(R u37 Z1959 37),(R u121 Z3036 121),(R u79 Z346 79)⟩,⟨(R (R Z614 u80 80) u92 92),Z2185,Z3488,(R (R Z614 u80 80) u92 92)⟩,⟨(R u88 Z1022 88),Z2439,Z3905,(R u88 Z1022 88)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1771 36),Z2840,(R Z4126 u107 107)⟩,⟨Z462,Z2009,Z3129,Z462⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u37 Z2284 37),Z3559,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u21 Z1144 21),(R u121 (R u114 Z2516 114) 121),Z3931,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z148 36),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u88 Z2895 88),Z4150⟩,⟨Z512,Z2046,(R (R Z3260 u95 95) u128 128),Z512⟩,⟨(R u114 Z925 114),(R Z2351 u14 14),Z3666,(R u114 Z925 114)⟩,⟨(R u57 Z1242 57),Z2626,Z4028,(R u57 Z1242 57)⟩⟩,⟨⟨Z178,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4166⟩,⟨(R u79 Z550 79),Z2124,Z3385,(R u79 Z550 79)⟩,⟨Z970,Z2388,Z3810,Z970⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u114 Z2688 114),(R (R Z4048 u90 90) u126 126),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1703 65) 101),Z2806,(R Z4100 u126 126)⟩,⟨(R (R Z376 u24 24) u136 136),(R u37 Z1970 37),(R (R Z3100 u92 92) u128 128),(R (R Z376 u24 24) u136 136)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3496,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1046 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1782,Z2851,(R Z4130 u107 107)⟩,⟨Z474,Z2019,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z474⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z2304 101),Z3612,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1167 85),(R u114 Z2591 114),Z3936,(R u85 Z1167 85)⟩⟩,⟨⟨Z152,(R u37 Z1876 37),(R u57 Z2924 57),Z4154⟩,⟨Z521,(R Z2060 u100 100),Z3317,Z521⟩,⟨Z942,(R Z2355 u14 14),Z3742,Z942⟩,⟨Z1256,Z2641,(R Z4032 u126 126),Z1256⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u37 Z1908 37),(R u121 Z2940 121),(R (R Z272 u5 5) u14 14)⟩,⟨Z566,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3422,Z566⟩,⟨Z982,(R Z2404 u15 15),Z3821,Z982⟩,⟨(R (R Z1388 u92 92) u95 95),(R u37 (R u21 Z2710 21) 37),(R Z4055 u107 107),(R (R Z1388 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u36 Z1725 36),Z2814,Z4117⟩,⟨(R u1 Z408 1),(R Z1983 u167 167),(R (R Z3104 u92 92) u128 128),(R u1 Z408 1)⟩,⟨(R u79 Z657 79),Z2265,Z3506,(R u79 Z657 79)⟩,⟨(R u85 Z1068 85),Z2466,(R Z3916 u126 126),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1813 u100 100) u107 107),Z2859,Z4135⟩,⟨(R Z481 u14 14),(R u36 Z2024 36),Z3225,(R Z481 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2329,Z3635,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2606,(R Z3983 u90 90),(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u101 Z1890 101),(R u57 Z2928 57),(R Z4158 u126 126)⟩,⟨(R Z533 u15 15),(R u57 Z2067 57),Z3321,(R Z533 u15 15)⟩,⟨Z946,Z2366,Z3749,Z946⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2645,(R Z4039 u90 90),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u37 Z1914 37),(R u121 Z2944 121),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2164,Z3445,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z992,(R u79 Z2412 79),Z3854,Z992⟩,⟨(R (R Z1392 u92 92) u95 95),(R u101 (R u85 Z2736 85) 101),Z4060,(R (R Z1392 u92 92) u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
