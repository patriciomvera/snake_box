import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2589280 : Store4 := (node (node (node (node (node (lf 155653) (lf 15503843527) (lf 17249050865) (lf 155653)) (node (lf 117108257235091) (lf 14698586323) (lf 3391829) (lf 117108257235091)) (node (lf 29140078370853) (lf 6376054863) (lf 123159530176596) (lf 29140078370853)) (node (lf 26941055115281) (lf 131957436235982) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 11208302727) (lf 181425459019852) (lf 3227913) (lf 11208302727)) (node (lf 47830433718291) (lf 120960574849172) (lf 3473761) (lf 47830433718291)) (node (lf 6912532487) (lf 1153045214564941984) (lf 6912532487) (lf 6912532487)) (node (lf 846777897163571364) (lf 1007715) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 92919001325701) (lf 5436465223) (lf 3424553) (lf 92919001325701)) (node (lf 1261021641035644936) (lf 16846135515) (lf 3457393) (lf 1261021641035644936)) (node (lf 828755251310133384) (lf 13208337187768711561254) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12819325083) (lf 1126035161941164210) (lf 12819325083) (lf 12819325083))) (node (node (lf 7674638256168252833928) (lf 62128917192721) (lf 3408183) (lf 7674638256168252833928)) (node (lf 855771900466610318) (lf 14832853205) (lf 3408255) (lf 855771900466610318)) (node (lf 15906218125) (lf 16175177901) (lf 15906218125) (lf 15906218125)) (node (lf 12819316910) (lf 1711436586065690716) (lf 12819316910) (lf 12819316910)))) (node (node (node (lf 2483101701) (lf 15503777927) (lf 3162371) (lf 2483101701)) (node (lf 10268876933) (lf 14698569875) (lf 3359063) (lf 10268876933)) (node (lf 11611218085) (lf 15101321423) (lf 11611218085) (lf 11611218085)) (node (lf 132503030800529) (lf 62129856946257) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13356032135) (lf 5436448837) (lf 3408153) (lf 13356032135)) (node (lf 5838659603) (lf 1540282755446358038) (lf 3309923) (lf 5838659603)) (node (lf 95668787273862) (lf 23757373539) (lf 95668787273862) (lf 95668787273862)) (node (lf 846777897163456660) (lf 811059) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 11342585993) (lf 14966989007) (lf 3244331) (lf 11342585993)) (node (lf 720660063086346376) (lf 1810525) (lf 3252619) (lf 720660063086346376)) (node (lf 12483674284) (lf 1108016365720846502) (lf 12483674284) (lf 12483674284)) (node (lf 1423171021246464044) (lf 17249001657) (lf 1423171021246464044) (lf 1423171021246464044))) (node (node (lf 12013707411) (lf 15101206733) (lf 3522871) (lf 12013707411)) (node (lf 1318945) (lf 139103322218701) (lf 1179664) (lf 1318945)) (node (lf 4228243471) (lf 1135039063399170220) (lf 4228243471) (lf 4228243471)) (node (lf 1679557) (lf 141304224653501) (lf 1679557) (lf 1679557)))) (node (node (node (lf 11074084997) (lf 14027382981) (lf 3293443) (lf 11074084997)) (node (lf 117108257235077) (lf 1531270608053633044) (lf 3490135) (lf 117108257235077)) (node (lf 12148121765) (lf 1843297) (lf 12148121765) (lf 12148121765)) (node (lf 12550840499) (lf 13577312605488510992432) (lf 12550840499) (lf 12550840499))) (node (node (lf 22541666230281) (lf 7315497029) (lf 3522841) (lf 22541666230281)) (node (lf 14429659287) (lf 999917328870719638) (lf 3457383) (lf 14429659287)) (node (lf 57727112241161) (lf 15839543460) (lf 57727112241161) (lf 57727112241161)) (node (lf 170427658059798) (lf 2023651) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 11611021453) (lf 16040845519) (lf 3457327) (lf 11611021453)) (node (lf 155035032051730) (lf 68725987057749) (lf 3375485) (lf 155035032051730)) (node (lf 7315234853) (lf 62129454243881) (lf 7315234853) (lf 7315234853)) (node (lf 16980091067) (lf 2056315) (lf 16980091067) (lf 16980091067))) (node (node (lf 1220629) (lf 15101206673) (lf 3260741) (lf 1220629)) (node (lf 1319057) (lf 14832804045) (lf 116560312827956) (lf 1319057)) (node (lf 12819226791) (lf 62129856897071) (lf 12819226791) (lf 12819226791)) (node (lf 1613957) (lf 1139548160517701820) (lf 1613957) (lf 1613957)))) (node (node (node (lf 13221798021) (lf 114362498449544) (lf 3514795) (lf 13221798021)) (node (lf 117110136283269) (lf 120960574963908) (lf 3318163) (lf 117110136283269)) (node (lf 3154452519) (lf 1585320401457348640) (lf 3154452519) (lf 3154452519)) (node (lf 1387141674136125476) (lf 141303419347121) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 92919001325703) (lf 15906480325) (lf 3178789) (lf 92919001325703)) (node (lf 1253401) (lf 6376104027) (lf 3309933) (lf 1253401)) (node (lf 101716168335525) (lf 57731273252903) (lf 101716168335525) (lf 101716168335525)) (node (lf 12416524441) (lf 2056403) (lf 12416524441) (lf 12416524441))) (node (node (lf 9731956871) (lf 62128917192783) (lf 3473717) (lf 9731956871)) (node (lf 1794203) (lf 123709890978005) (lf 3506557) (lf 1794203)) (node (lf 12684992677) (lf 1639371844329504812) (lf 12684992677) (lf 12684992677)) (node (lf 16980091053) (lf 16980599003) (lf 16980091053) (lf 16980091053))) (node (node (lf 46732801155093) (lf 6107603027) (lf 3293515) (lf 46732801155093)) (node (lf 15100813457) (lf 6510338139) (lf 1884262) (lf 15100813457)) (node (lf 16040583343) (lf 132507192058063) (lf 16040583343) (lf 16040583343)) (node (lf 1630279) (lf 7449862207) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 141838207991812) (lf 13893165191) (lf 17249050849) (lf 141838207991812)) (node (lf 12147925139) (lf 14295916691) (lf 3424597) (lf 12147925139)) (node (lf 29139809902597) (lf 123710025195735) (lf 123159664394326) (lf 29139809902597)) (node (lf 62125695639569) (lf 131957436039342) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 13355786375) (lf 1695949) (lf 3211535) (lf 13355786375)) (node (lf 1677910023) (lf 1761367) (lf 3490145) (lf 1677910023)) (node (lf 127005338443943) (lf 1153045214564843680) (lf 127005338443943) (lf 127005338443943)) (node (lf 846777897163571348) (lf 1007699) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 10268778629) (lf 6375989319) (lf 3522857) (lf 10268778629)) (node (lf 1261025489527685128) (lf 16846151899) (lf 3482023) (lf 1261025489527685128)) (node (lf 828759099802157192) (lf 13208364209366475784230) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1548349) (lf 2023655) (lf 1548349) (lf 1548349))) (node (node (lf 1204243) (lf 15101206735) (lf 3424567) (lf 1204243)) (node (lf 999887088542466190) (lf 16980353243) (lf 3441023) (lf 999887088542466190)) (node (lf 4228259887) (lf 139104396091565) (lf 4228259887) (lf 4228259887)) (node (lf 1613893) (lf 1711436586065690684) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 127008023109831) (lf 3187075) (lf 4630585349)) (node (lf 12147957909) (lf 1744981) (lf 3408215) (lf 12147957909)) (node (lf 99517145063557) (lf 14967070935) (lf 99517145063557) (lf 99517145063557)) (node (lf 434227) (lf 62129856913489) (lf 434227) (lf 434227))) (node (node (lf 1122313) (lf 6241787981) (lf 3424537) (lf 1122313)) (node (lf 5838659591) (lf 1540278906820018198) (lf 3342691) (lf 5838659591)) (node (lf 1384489) (lf 1892579) (lf 1384489) (lf 1384489)) (node (lf 4228177943) (lf 679987) (lf 4228177943) (lf 4228177943))) (node (node (lf 11342651529) (lf 16040730831) (lf 3260715) (lf 11342651529)) (node (lf 828750302635278484) (lf 53332555817045) (lf 3449251) (lf 828750302635278484)) (node (lf 4094042157) (lf 1071983720075411622) (lf 4094042157) (lf 4094042157)) (node (lf 1423205656064114732) (lf 2097398) (lf 1423205656064114732) (lf 1423205656064114732))) (node (node (lf 10403111059) (lf 16174948557) (lf 3178813) (lf 10403111059)) (node (lf 53328528744465) (lf 15101305037) (lf 1245208) (lf 53328528744465)) (node (lf 7449600047) (lf 1957999) (lf 7449600047) (lf 7449600047)) (node (lf 13758931077) (lf 1153060609606910172) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 13221568645) (lf 13356277897) (lf 3326211) (lf 13221568645)) (node (lf 12147925125) (lf 1531274456545656852) (lf 3539287) (lf 12147925125)) (node (lf 12148056197) (lf 53332690051153) (lf 12148056197) (lf 12148056197)) (node (lf 12148170899) (lf 13577312605488242360368) (lf 12148170899) (lf 12148170899))) (node (node (lf 9739988966106397196292) (lf 14027432133) (lf 3162395) (lf 9739988966106397196292)) (node (lf 14429642899) (lf 1108007568553951382) (lf 3539303) (lf 14429642899)) (node (lf 10920940892388331929636) (lf 15168209060) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 170428463366166) (lf 2023635) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 13758505101) (lf 16040714383) (lf 3375413) (lf 13758505101)) (node (lf 155037179789339) (lf 68725718556749) (lf 3391869) (lf 155037179789339)) (node (lf 7315365933) (lf 1941613) (lf 7315365933) (lf 7315365933)) (node (lf 12685058221) (lf 1024123) (lf 12685058221) (lf 12685058221))) (node (node (lf 46730922074131) (lf 16174948497) (lf 3162443) (lf 46730922074131)) (node (lf 1843361) (lf 16980353237) (lf 1736788) (lf 1843361)) (node (lf 11745419407) (lf 7584211023) (lf 11745419407) (lf 11745419407)) (node (lf 14295867589) (lf 1153060608667254972) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 7231862348606289805445) (lf 13289160840) (lf 3547567) (lf 7231862348606289805445)) (node (lf 7822230218758660702340) (lf 120960574963860) (lf 3375457) (lf 7822230218758660702340)) (node (lf 2751782919) (lf 1585320401457250336) (lf 2751782919) (lf 2751782919)) (node (lf 1387141674136125460) (lf 1153054011731837104) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 10268778631) (lf 13758931085) (lf 3227941) (lf 10268778631)) (node (lf 18143619768341) (lf 6376087635) (lf 3342701) (lf 18143619768341)) (node (lf 101716168335497) (lf 61029808136231) (lf 101716168335497) (lf 101716168335497)) (node (lf 101716906541208) (lf 1859795) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 13892722831) (lf 53331750412305) (lf 3506485) (lf 13892722831)) (node (lf 990879889287708812) (lf 139103322218715) (lf 3539325) (lf 990879889287708812)) (node (lf 15906218149) (lf 1639378441399271468) (lf 15906218149) (lf 15906218149)) (node (lf 1564735) (lf 16980598971) (lf 1564735) (lf 1564735))) (node (node (lf 46732801122309) (lf 5704933395) (lf 3342667) (lf 46732801122309)) (node (lf 10805780625) (lf 6510338135) (lf 1966192) (lf 10805780625)) (node (lf 16040452239) (lf 132507192058031) (lf 16040452239) (lf 16040452239)) (node (lf 56630687948871) (lf 210014909087838) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1106053) (lf 15503909063) (lf 17248952545) (lf 1106053)) (node (lf 14295408787) (lf 14698602707) (lf 3490133) (lf 14295408787)) (node (lf 1315075283132653572) (lf 15101321435) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 97318524493969) (lf 131407076245678) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11208417415) (lf 14631420108) (lf 3522835) (lf 11208417415)) (node (lf 47830433718279) (lf 52232641470487) (lf 3514795) (lf 47830433718279)) (node (lf 127004935774343) (lf 1153045214430625952) (lf 127004935774343) (lf 127004935774343)) (node (lf 828761849185206420) (lf 1007667) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 11342520453) (lf 100949364644900102929432590) (lf 3162411) (lf 11342520453)) (node (lf 1261025489527668744) (lf 14967070875) (lf 3539313) (lf 1261025489527668744)) (node (lf 163831125229612) (lf 127008828350631) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723570860085) (lf 2023639) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 82814444134824463330082835) (lf 16174948559) (lf 3473719) (lf 82814444134824463330082835)) (node (lf 999903581619568790) (lf 139103322218709) (lf 3506559) (lf 999903581619568790)) (node (lf 7449485359) (lf 16980484301) (lf 7449485359) (lf 7449485359)) (node (lf 178125984538628) (lf 1711436586065559612) (lf 178125984538628) (lf 178125984538628)))) (node (node (node (lf 4630814725) (lf 127008023044231) (lf 3227907) (lf 4630814725)) (node (lf 14295441557) (lf 1531274456545771588) (lf 3424599) (lf 14295441557)) (node (lf 12148088997) (lf 14967038159) (lf 12148088997) (lf 12148088997)) (node (lf 483379) (lf 62129856716849) (lf 483379) (lf 483379))) (node (node (lf 22541666164743) (lf 7315529805) (lf 3473689) (lf 22541666164743)) (node (lf 10268893331) (lf 1540282755446259734) (lf 3359079) (lf 10268893331)) (node (lf 22542605918217) (lf 15906414757) (lf 22542605918217) (lf 22542605918217)) (node (lf 170428463464486) (lf 1666398938913718322) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 6198790635083801870468) (lf 14966972615) (lf 3309867) (lf 6198790635083801870468)) (node (lf 828750302635278472) (lf 68725718605909) (lf 3187075) (lf 828750302635278472)) (node (lf 7315267629) (lf 1108012517094375590) (lf 7315267629) (lf 7315267629)) (node (lf 12685107381) (lf 2015416) (lf 12685107381) (lf 12685107381))) (node (node (lf 12013723795) (lf 14027432081) (lf 3547567) (lf 12013723795)) (node (lf 158331889188880) (lf 16980386013) (lf 1376296) (lf 158331889188880)) (node (lf 91277957943850287122137102) (lf 7584211047) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1745093) (lf 1153060609606910140) (lf 1745093) (lf 1745093)))) (node (node (node (lf 11074183301) (lf 13960265924) (lf 3350935) (lf 11074183301)) (node (lf 14295408773) (lf 121510330785989) (lf 3440987) (lf 14295408773)) (node (lf 810742502202318980) (lf 53332555735073) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12550824083) (lf 141303419363537) (lf 12550824083) (lf 12550824083))) (node (node (lf 9740061023700435124228) (lf 14832771277) (lf 3277083) (lf 9740061023700435124228)) (node (lf 14429642887) (lf 1108003719927611542) (lf 3178861) (lf 14429642887)) (node (lf 10920940888539839889416) (lf 15839297700) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12416622761) (lf 2023603) (lf 12416622761) (lf 12416622761))) (node (node (lf 13758472325) (lf 8781650092566125265038) (lf 3391797) (lf 13758472325)) (node (lf 1269907) (lf 12839492374438441861196) (lf 3416479) (lf 1269907)) (node (lf 11879686309) (lf 68727060930637) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971885) (lf 1007707) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801122323) (lf 1728595) (lf 3244363) (lf 46732801122323)) (node (lf 10805780625) (lf 16980353229) (lf 1753174) (lf 10805780625)) (node (lf 16040452263) (lf 7449927759) (lf 16040452263) (lf 16040452263)) (node (lf 13758931077) (lf 8255299679) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 2617319431) (lf 13960265864) (lf 3383707) (lf 2617319431)) (node (lf 1237015) (lf 117112082825364) (lf 3408225) (lf 1237015)) (node (lf 6912548903) (lf 1585320401323032608) (lf 6912548903) (lf 6912548903)) (node (lf 1387137825643986964) (lf 1085498367919390896) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 11342520455) (lf 15906480269) (lf 3375401) (lf 11342520455)) (node (lf 18143619751945) (lf 104576584825608357357961242) (lf 3285391) (lf 18143619751945)) (node (lf 101716168319113) (lf 13208364209916567371846) (lf 101716168319113) (lf 101716168319113)) (node (lf 4228358203) (lf 1859763) (lf 4228358203) (lf 4228358203))) (node (node (lf 7674566190327676371080) (lf 62128917192781) (lf 3522869) (lf 7674566190327676371080)) (node (lf 990895282853200020) (lf 15101305051) (lf 3359103) (lf 990895282853200020)) (node (lf 12684992653) (lf 16980517101) (lf 12684992653) (lf 12684992653)) (node (lf 516155) (lf 16846119099) (lf 516155) (lf 516155))) (node (node (lf 10268876947) (lf 6107619411) (lf 3457359) (lf 10268876947)) (node (lf 15100813465) (lf 6510338127) (lf 2064508) (lf 15100813465)) (node (lf 1450033) (lf 132507191861423) (lf 1450033) (lf 1450033)) (node (lf 56630687883271) (lf 210014909087806) (lf 56630687883271) (lf 56630687883271))))) (node (node (node (node (lf 9798992004) (lf 14430036103) (lf 141304157569248) (lf 9798992004)) (node (lf 117110136283283) (lf 14430134419) (lf 3539285) (lf 117110136283283)) (node (lf 1315079681447600132) (lf 15101321431) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 132503030849705) (lf 1974385) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13355901063) (lf 1679437) (lf 3375385) (lf 13355901063)) (node (lf 5838675991) (lf 1540282755446358086) (lf 3539297) (lf 5838675991)) (node (lf 127005338427527) (lf 1859683) (lf 127005338427527) (lf 127005338427527)) (node (lf 846776247694688404) (lf 811091) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 10268844169) (lf 14027448519) (lf 3195179) (lf 10268844169)) (node (lf 101715094462613) (lf 9224371956933029675162) (lf 3359091) (lf 101715094462613)) (node (lf 1433773) (lf 1108016365720846534) (lf 1433773) (lf 1433773)) (node (lf 68723570810925) (lf 16577781975) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10134659219) (lf 14027448465) (lf 3506487) (lf 10134659219)) (node (lf 999903581619536014) (lf 15101305045) (lf 3539327) (lf 999903581619536014)) (node (lf 3154436111) (lf 16980484269) (lf 3154436111) (lf 3154436111)) (node (lf 14295867589) (lf 141304224653533) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 10000343173) (lf 1035945575865442438) (lf 3252619) (lf 10000343173)) (node (lf 99516071190661) (lf 1531274456545771540) (lf 3473751) (lf 99516071190661)) (node (lf 11342749829) (lf 1008928926708973774) (lf 11342749829) (lf 11342749829)) (node (lf 417811) (lf 13577312605488510992464) (lf 417811) (lf 417811))) (node (node (lf 22541666164741) (lf 6241755205) (lf 3490073) (lf 22541666164741)) (node (lf 10268893319) (lf 1108007568553951430) (lf 3424615) (lf 10268893319)) (node (lf 26940786663433) (lf 15839543492) (lf 26940786663433) (lf 26940786663433)) (node (lf 170428463464470) (lf 2056439) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 9731940485) (lf 16040714439) (lf 3326251) (lf 9731940485)) (node (lf 828750302635262088) (lf 53332555767885) (lf 3219847) (lf 828750302635262088)) (node (lf 4094009381) (lf 1108016365720617126) (lf 4094009381) (lf 4094009381)) (node (lf 139100906021045) (lf 2097336) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7748434236364146507923) (lf 16175079633) (lf 3178821) (lf 7748434236364146507923)) (node (lf 1319065) (lf 139103053717709) (lf 1474612) (lf 1319065)) (node (lf 11879702695) (lf 62129856897103) (lf 11879702695) (lf 11879702695)) (node (lf 14295801989) (lf 1153060609606779068) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 13221666949) (lf 114362498449544) (lf 3449251) (lf 13221666949)) (node (lf 14295670933) (lf 117112149942421) (lf 3277149) (lf 14295670933)) (node (lf 1368103) (lf 1585320401457348688) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 141303419347153) (lf 1482805) (lf 1482805))) (node (node (lf 9731907719) (lf 15906513101) (lf 3244321) (lf 9731907719)) (node (lf 963853893275631750) (lf 1108007568553853078) (lf 3244397) (lf 963853893275631750)) (node (lf 10920940892388331929608) (lf 61029942616103) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12416622745) (lf 2056419) (lf 12416622745) (lf 12416622745))) (node (node (lf 1215997189231337478) (lf 1712209) (lf 3424565) (lf 1215997189231337478)) (node (lf 1532059) (lf 12839492372788973043788) (lf 3441021) (lf 1532059)) (node (lf 15906250925) (lf 68727060930605) (lf 15906250925) (lf 15906250925)) (node (lf 16980091061) (lf 1007675) (lf 16980091061) (lf 16980091061))) (node (node (lf 46730922074117) (lf 5839167571) (lf 3260747) (lf 46730922074117)) (node (lf 15100813465) (lf 1826911) (lf 1835104) (lf 15100813465)) (node (lf 12819226767) (lf 7449927727) (lf 12819226767) (lf 12819226767)) (node (lf 14295801989) (lf 8255168575) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 4764917767) (lf 13960249480) (lf 3178761) (lf 4764917767)) (node (lf 1677910035) (lf 990909030104334484) (lf 3440993) (lf 1677910035)) (node (lf 6912598055) (lf 1013431976714698912) (lf 6912598055) (lf 6912598055)) (node (lf 101716973625493) (lf 1153054011597390000) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 9731907717) (lf 8707854109071898083468) (lf 3408169) (lf 9731907717)) (node (lf 1261025489527685140) (lf 14967087323) (lf 3375473) (lf 1261025489527685140)) (node (lf 792726454291169416) (lf 13208364209916567371814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12819341499) (lf 1728691) (lf 12819341499) (lf 12819341499))) (node (node (lf 7674638256168252850312) (lf 53331750395921) (lf 3359031) (lf 7674638256168252850312)) (node (lf 990895282853150860) (lf 139103053766869) (lf 3383707) (lf 990895282853150860)) (node (lf 15906349229) (lf 16175177933) (lf 15906349229) (lf 15906349229)) (node (lf 516143) (lf 2072701) (lf 516143) (lf 516143))) (node (node (lf 99516071190675) (lf 14430150867) (lf 3375445) (lf 99516071190675)) (node (lf 1351717) (lf 6376087639) (lf 117661971955796) (lf 1351717)) (node (lf 26941189333009) (lf 131407143362735) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430101703) (lf 210014908956734) (lf 14430101703) (lf 14430101703))))))
set_option maxRecDepth 65536 in
private def p2589280 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a282c2f307e1 0x10ae215849f8996 0x1e416880bf0632 0x24c08581a88a0f) (w 0x14261e983fe8217 0x1a285c2770551 0x66a286c03b0086 0x14460c5850f80f2)) (q (w 0x117a289c4df0911 0x1456213845f89be 0x1274269c4d509a5 0xc6428cc3e10a2f) (w 0xb401780028a37 0x77c08c81ac8a3b 0x10e42248105028a 0x1024206840b081e))) (q (q (w 0x29c05f41198006 0xfae1ae83ea8a3f 0x6ba290c513084d 0x138c23383ff074a) (w 0x123424884170832 0x14961d582a88a47 0x5c293c085000d 0xa6a294c2990536)) (q (w 0x9dc14743b98772 0x14b626f84dc8a57 0x14be05680af000d 0xac615883b3056d) (w 0xade04c81ef0539 0xf32298c1b909d9 0x100c27b4533836a 0x11fa29bc4fd0a6b)))) (q (q (q (w 0x126a29cc48909be 0x137626e853b89be 0xeb620e84c70759 0x13da263c4cb08ad) (w 0x14fe066853d81ee 0x150625884c3091d 0x1274240c4d50901 0x14ee29d84888a87)) (q (w 0x8141a64545854e 0x128e25284a28a8f 0x120a2a4c53109d5 0xc1c159454b8996) (w 0x153e1d183fa8a9b 0x127226cc4d907c9 0x79c14c455189aa 0x155610382b08aa7))) (q (q (w 0x6b22abc0ef0199 0xa820b3c16902ce 0x3bc071416983ce 0x156e13783248ab3) (w 0x12fa2aec18b0339 0x11e22afc4ad09be 0x514110844d0932 0x158e0c981a28ac3)) (q (w 0x113e0a28415089d 0xa6a2b2c3c50799 0x75c1f7456784fe 0x15ae179829a8ad3) (w 0xb842b6c2f10449 0x86c119821c8adf 0x15ce26a84548ae3 0x1212103c2070569))))) (q (q (q (q (w 0xc1c1584575894a 0x15e626f84ac8aef 0x15a2226c44d0289 0x12b419e457b85da) (w 0x131c26b457d883a 0x14a62b78528898f 0xa822bfc4c707c9 0x1c17881e7012a)) (q (w 0x14a41408283044a 0x5a617881688b03 0xa822c1c281044a 0x14340f3821f046a) (w 0x8d61408283044a 0x8d4286c1ed0539 0x2440408006846b 0x11c0644081846a))) (q (q (w 0x8d611b832e808f 0x22406742378466 0x8e611c83688b0b 0x38412682c5061d) (w 0x80404040e181ce 0x7b419940818052 0xc3e1ee83c0858b 0xf7629480970b05)) (q (w 0x1232294c2ef0aa5 0x160e27185538996 0x132c2314587854e 0xffc0d6846389c6) (w 0x162e264840c8b13 0xcbc199815b06d1 0x73c0ea81488b1b 0xc2c58474839f)))) (q (q (q (w 0x146418b41d58442 0x145e28b83e48a33 0xa9a2c5c18b0331 0xd4c197458f85f6) (w 0x36417182c68b23 0x16561b2832e8b27 0x5222cbc18b0359 0xffa0e8c1d103b2)) (q (w 0x7040f041d989ba 0x104a071c0e701c6 0xe6411c40e7882a 0xcc40a1833302ae) (w 0xc5a0abc1b5021a 0x12420e0c4e50946 0x8e623381e1894a 0x7921ccc03f043d))) (q (q (w 0x11cc209c40b08de 0x1ac05b44158442 0x1c041856280d7 0xf822ccc10b0ac7) (w 0xf0c1e545918b22 0x15462a884548b37 0xf822a2c5450631 0xa3c241841709ae)) (q (w 0x145e28b83188b3b 0x6c22cfc0e901c1 0x62c15682398472 0x168e17d85a1814e) (w 0x13ba2cfc3110b3d 0x106c21845a18b42 0x1696130831a8863 0xf84149854b09ad)))))) (q (q (q (q (q (w 0xcc4199835303c6 0xf941d1828e8b4f 0x105c20c84d7090a 0xa22bc45708b6) (w 0xa3a242c40f081a 0x135c1d584170906 0x120e22b83e50336 0x9dc14785390b1d)) (q (w 0x8c611883e08b53 0x11cc20584b506b1 0x127c22044738442 0x110e20d84428883) (w 0x1a234c41b08d1 0x42e0d1810b0326 0x15720d1c1230291 0x106c22e449f80f2))) (q (q (w 0xe9422b819a8837 0x1126224814488af 0x88222ec3a90359 0x7340a4455d88ea) (w 0x42e0da810b03a6 0x12840e6c4c30981 0x115426a842883a7 0x12861b3833088ab)) (q (w 0x6ce0d985150185 0xa260c4810851 0x1662205c40b0812 0x104c20444d5836a) (w 0x8e415544098006 0xa3c26080be8827 0x78c1d285908a2b 0x1344233828d0362)))) (q (q (q (w 0x124420e841908fe 0x9dc05382ab0912 0x7e41688345022e 0xd16275820509ea) (w 0x13f22c8c3c30a65 0x42c0944345868a 0x166605180c28217 0x11fc14780710215)) (q (w 0x29c1558489083a 0x42e13b802903f2 0xe2c1c6813709d9 0x42c18b80bd0246) (w 0x126c21e85a90632 0xfec2d08489083a 0x45c05381b1074a 0xbec248841908ce))) (q (q (w 0x163c246841709c6 0x37205ec1f904ee 0x1c4074859f00d6 0x5cc28e80c10186) (w 0x103c09484ed081a 0x8840eb847509aa 0x2f416482cf0596 0xe940c783fb06e6)) (q (w 0x29c29181b103b6 0x13ac01481170b42 0x109c17d840109f6 0x105c2718489083a) (w 0x124420c8467091a 0x81427a82770b1e 0x1512035c1f9068a 0x9dc2c740bd85f6))))) (q (q (q (q (w 0xf0c03583ca8217 0x76e10284fe80d7 0xf721a2c1e9065d 0xcca1b9c0290402) (w 0xdcc279438b83ee 0xf0c1e6437380d6 0x45c0fc85a2871b 0x1ac1b984f109d6)) (q (w 0x372035c06b03b6 0xa42c041db81aa 0xf76266843286e7 0x1ae035820106e5) (w 0xa620fbc1f70541 0x354037437383da 0x103e0db84ee881b 0x105e1e183cd00d6))) (q (q (w 0x38220cc4df0879 0x119c0d8809d01de 0x62c0858491094a 0x5c404084f509e6) (w 0xf340dc812902e6 0x7e41e18117040a 0x105c03583110052 0x2060dc83cc80d7)) (q (w 0x33a0b8c27f0565 0xf320b9c1b90096 0xc1c18f4417836e 0xf0c0dd83cc883b) (w 0x11d6021821e8867 0xd32244c36d07f5 0xaba246c3c30656 0xa3a181c2850606)))) (q (q (q (w 0xe0a248c50b0a72 0xddc2b044d5849e 0x157c19e437586ea 0x130c258433d8722) (w 0x106620c84ac8963 0xf3a256c0430b09 0x22c0d444df880a 0xfb61ae83ec89e3)) (q (w 0x68228ec0230699 0x39c0014539877a 0x1516104821c81cf 0x9521c8c36d0721) (w 0x132c257405b80b6 0xd161af834484ab 0x1242257c32b068d 0x60c27d449184ee))) (q (q (w 0xf2a2afc4e90997 0x10440014581878a 0x19621280648007 0x512208c4450289) (w 0x112c0a24425888e 0x5b6228816c828b 0x882222c4770441 0x11ec110444788f2)) (q (w 0x91623e82448443 0xca215ec4950579 0x12a4194444b8956 0x5b6261816c8653) (w 0x10ba122c4c30489 0x11b4032442f894a 0x1046266841080cb 0x1082212c4cf0849))))))) (q (q (q (q (q (q (w 0x132421d44218992 0x114625e84708877 0x11120a2c4bd0289 0x12640014445897a) (w 0x111e24c84468007 0x139c236c469035d 0x4340c981a488e3 0x11de291850a834b)) (q (w 0x75613d827903a9 0x121213cc4570905 0xa142c9427b813e 0x1ba22bc3d90616) (w 0x3540c982870166 0x12e41ad406f8106 0xbe418c4479888e 0x80c10b447b8596))) (q (q (w 0x11f608d81b0842f 0x120e027803f00c1 0x9ea24ac25d0639 0x2d42aa427b8146) (w 0x72623581c88933 0xac2103c0b5040d 0x7740d644a5861a 0x1dc062418d831a)) (q (w 0x1cc16b41ad805e 0x15742228485092e 0x1116102834685af 0xff2254c02d0b31) (w 0xdac1fd44ab87ae 0x12f61e985168973 0x111a261c4690965 0x89217cc2fd05f2)))) (q (q (q (w 0xc62223c30b061a 0x7fc11244c985a2 0x133e0438006899b 0x155613681eb043d) (w 0x163e0ff830d055d 0x4a22c9c2670439 0x16661a6834702ea 0x8522aac03f0aa9)) (q (w 0xa722cfc21d0026 0x150c14745a1810e 0xa1c00345a38632 0xc6426e83fa8b53) (w 0x16ae1e983fa89bb 0x1a2d6c24b0705 0x17c0308059009e 0xc24131832280bf))) (q (q (w 0x10c04780ce80c3 0x33e058854c811f 0xcd2184c0210a39 0x14ec154451d86be) (w 0xec003453b8632 0x16be1d883328a9b 0x4461b081110661 0x1ae1a3806b0691)) (q (w 0x1a2d8c32b065d 0x7b415040838106 0x7660ec83188b67 0x16d61e1832b00d5) (w 0xa622a0c5410681 0x160c24445b784fe 0x20e04980828b07 0xae615c82bb051d))))) (q (q (q (q (w 0xf0215dc0a70555 0x62c0cd45b98656 0xa6400b829a8b77 0x16160208584802f) (w 0x7da2dec36b0b69 0x7b414f41f7812a 0x16fe1008346853f 0x111619583c70889)) (q (w 0x124a2e0c15b0229 0xf14159446d88da 0x171607a80468b87 0x9fc15780270565) (w 0xa141124027878a 0x15c415a82b10492 0x8401283c5043a 0xf1420283ca804b))) (q (q (w 0x171e1ae83308ae3 0x1692294c27f0a51 0x2342b545c981d6 0x1736132821e8b97) (w 0x12622e7c30d0931 0x9a418f45d1860e 0x5860b083688ba7 0xcca2eac2830a19)) (q (w 0x7b410a45d78656 0x57e0af83688bb3 0x16e22edc4030795 0x942cc45b98786) (w 0xcac10283c5091a 0x2360468566804b 0x16da260c4c10181 0xc2c15945dd83da)))) (q (q (q (w 0xa1415945df850a 0xccc2e0832e8bc3 0x12c06645c18776 0x179605385488bc7) (w 0x16a22f3c5250361 0xf1c15882b3041a 0x4340c881a08b53 0x42e0fd810a8323)) (q (w 0x17a603c856909dd 0x146e16883d30a35 0x5642f5c0190229 0x16a0acc331065e) (w 0xf4c26e405b84ce 0x1ec07345ed85a2 0x9a411245ef80ea 0x522131c2630be3))) (q (q (w 0x11a424341bf837e 0x17d60e383e48be7 0xaa220cc419067d 0x8e4154454f8a9e) (w 0x118e23183fc8473 0x169a262c4c50725 0xbec1fd45a780e2 0xb4429545f787a6)) (q (w 0x125616784948a57 0x16c2124c2490649 0xb4413c45f983c6 0x58611e816084f3) (w 0x1aa11ec27f0b85 0x3c402f406b8786 0xd2c1d8834e80bf 0xb2c16782208697)))))) (q (q (q (q (q (w 0x112e22583ac869f 0xf3a2e1c0a70921 0x160427a45fb8802 0xebc1e545fd8802) (w 0x17fe0eb840107da 0x180622f85130bcd 0x148605f85210a15 0x58c22ec45d067d)) (q (w 0x264267416382ca 0x884166828c82cb 0x6c2267c0e70812 0xa320c7c0a9031e) (w 0x134c24082d30462 0x92612483208463 0xe3c1c9814d08f1 0x5dc0ae81be88f3))) (q (q (w 0x3942ac80db01ba 0xf5417f83fa81cb 0xbfc180856082bb 0xc6c115831882ef) (w 0xf1420083ca837f 0x1566001844c8457 0xe72301c3b306e5 0x107a0aac15b02aa)) (q (w 0x29c290439d8816 0x6c41d4833e883f 0x181623485218af2 0xddc0ef84630b2d) (w 0x8341a64463823e 0xa82106c3c7024a 0x6ba048c1ef0122 0x165a303c18b014e)))) (q (q (q (w 0x10c40604597823a 0x182e1ab85608c13 0x4da156c0a70559 0x17ac19740318062) (w 0xe7401945eb8662 0xe7621d84488067 0x15820d0c3b50341 0xecc2e5437186e2)) (q (w 0x149423843b3879a 0x161c244443b8a46 0xab617d82ac88e3 0x2fa25ac4110969) (w 0x294073452384f6 0xf4c24440a18142 0xe4c0a6838e814b 0xd42108448829b))) (q (q (w 0x9dc1184035829e 0xe861d0833e8463 0x72a210c36d0912 0x1212292c41108d6) (w 0x1ec24245878156 0x183617582248b97 0xdc02f460f85ba 0xf441fd405f800e)) (q (w 0x10221f8c3f10c23 0x2c20a4409845e 0xae415580c10486 0xa3c148822f0a16) (w 0x3dc2ad424384ee 0x5fe0bf84488557 0x4660c581010231 0x6ac0e5814b0265))))) (q (q (q (q (w 0xa3c20482908297 0x125c22881e48357 0xeb20e5c22f05aa 0xb342ae422f8652) (w 0x6040bf42b985a6 0x60617684f682ff 0x112a16ac3a507c1 0x6c40d7811d07ee)) (q (w 0xfd41b6822e85db 0xca61b38114845f 0xcc097818d02fd 0x5440834033890a) (w 0x4be20881c8820f 0xcc203fc07f000d 0x6a0a8c10906c2 0x12c2ab401b809e))) (q (q (w 0x636171822482ff 0x3ec18d826109d1 0x340d540fb81d2 0x39606a80e48393) (w 0x120414881c90339 0x28412082208393 0x1dc18d847b037e 0x392050c2fb0176)) (q (w 0x1dc07340e5815a 0x53c082407380e6 0x6fe26a834881cf 0xa9a110c1d30725) (w 0x784251850b0142 0x54c09740a184ee 0xf840de816b025f 0xb4428485ab07ca)))) (q (q (q (w 0x1394210415387a6 0x90624781e10962 0x54a084c1090941 0x122c0f084d309ca) (w 0xd220a9c2fb0a16 0x150415d42a786f6 0x10bc0f0824285c7 0xd9e23084670902)) (q (w 0xeb608681d709e1 0x64429c84a10291 0x5040a1816f039e 0xf3c1d881568287) (w 0x50a025c0810096 0xeb40254143821a 0x55e30484928097 0x5be19881e902bd))) (q (q (w 0x137c1d881a10666 0x182a0c8c10d079a 0xb4427e41cf86aa 0x29c0a984fc8663) (w 0x12c0c884eb09ee 0x54e20183ce8097 0x64600380830349 0x6420d2c1d70ac5)) (q (w 0x12c0a1803d008a 0x24260404b89de 0x2c14840098522 0x12e0da804a8323) (w 0x13ba0d9c02b0365 0x7a419a404b8096 0x68c15343ad86be 0x91c10741a38292)))))))) (q (q (q (q (q (q (q (w 0xd2a107c21b043e 0xd9c303424786d6 0x15d412142a7814e 0x114c22d8513085e) (w 0x1e41fac5110487 0x1e405383f487ef 0x43c0f885ae87eb 0x10be07785848813)) (q (w 0x1a225c07d000d 0x14c405780ad085e 0x112c06540ad8256 0x14fc07b80410072) (w 0x4ac29880ad09ee 0x2dc002809a815b 0xb342b0409b80ce 0x3400440af85a6))) (q (q (w 0x77c2088439020a 0xd9c1218607093e 0x29c1fb81c5038e 0x9dc27580790013) (w 0x14dc056804b0256 0x5ac25a8358801b 0x17d42fb8509038a 0x8c427283e507c2)) (q (w 0x142c24581e109a6 0x2b617d83d305a2 0x5fa05bc17f09d5 0x152427580ad013a) (w 0x170a056c04b0256 0xe1c17d80ad00f2 0xb44188804b080e 0x1672056c00d09fa)))) (q (q (q (w 0x9dc1e985f70712 0x14b424e831705a2 0x9dc147847f0902 0xbec2e1410585a2) (w 0x412166c07905a2 0x98418e410585f6 0x150c18b438981d6 0x70c28843f7851e)) (q (w 0xc94182860c8823 0x10be13780610646 0xf3a225c4550a21 0x2b4228c12b0a92) (w 0x4ac13b8008815b 0x13f402580ad00f2 0x2b60fc82468013 0x10520e4c5730391))) (q (q (w 0xa441478001059e 0x142a123c4810392 0x7f4209441588da 0x70c06f44558242) (w 0x6f40a7852488cf 0x11fe17d800c88db 0x178a0b9c08902e5 0x13ec07d81730a5e)) (q (w 0x144c24d854909d6 0x24200812b0a16 0x16c2004c47f001a 0x152405b40fb87d2) (w 0x260958009013a 0xa44005801d0069 0x6c40608511093e 0x11a4218841b0902))))) (q (q (q (q (w 0x124c24581dd03be 0x107c285847701d6 0x2403c818b014e 0x4ac13b800d08fe) (w 0x74c18d40098096 0xbd40c6400d871e 0xd60048450803b 0x45c01580ff0281)) (q (w 0x106c0d880c1093e 0xaa424984690862 0x29c0c5807904ee 0xdd430840b785f6) (w 0x127c0e1814f07de 0x78420d84e50a22 0xb2416582cf0926 0x105424882a903ba))) (q (q (w 0x62c03c827705f6 0xfbc20d84108283 0x124415482c90926 0x1aa0b9c07904ee) (w 0xedc1e884e50972 0xaa40b984f903c2 0x2dc2f282fb0282 0xf3a05bc12b04ee)) (q (w 0x3a4030418d8012 0xba416d8515044a 0x112c28f41d38592 0xc841f780e90386) (w 0xebc0b982f703a6 0x13dc03c82770796 0x2401a80b702e7 0x12c0c6812b0bca)))) (q (q (q (w 0x12e0818118806b 0x66205bc0ab08a9 0x165c0ee804b0296 0x62c23484430836) (w 0xcc2ba81908233 0x674099813508b6 0x10fc2cb81dd0096 0x4740c581c908c2)) (q (w 0x94412980e28067 0x38424640e386fe 0xe0c0ba817902f6 0x52e2cd84f881c3) (w 0x1c2e083b50819 0x32401d80430796 0x42c1a7828d03c6 0x46407784870926))) (q (q (w 0x65c17d8239013a 0x17bc038811d09d6 0x2dc03d840b08d6 0x1d413b818b09da) (w 0xc9418285f08217 0x60429e83210492 0x52c1ef810b09ee 0xca085c03509d6)) (q (w 0x2dc17d82390152 0x5e608e82770316 0x120414781cb0521 0x63c11c846105fe) (w 0x62c13b80010152 0x47408581790066 0x62c276814b016e 0x601a83df04ee)))))) (q (q (q (q (q (w 0x13ac27781b7079d 0x167c29740018002 0x8041a580e30496 0xef41dd840c8217) (w 0xec0218347000e 0x8e404e80c901c6 0x42e100810b022e 0x8941048055000d)) (q (w 0x5d406c80d5091a 0x741c180dd01be 0x62c17d82770216 0x38c070410b8b6a) (w 0x42c0f880fa81c3 0x31e07080c70a5e 0x3bc20182a30b6a 0x429a840109d6))) (q (q (w 0x98408c84c481c7 0x102c274846b0996 0xcc038807b0b8a 0x2dc11c809d0152) (w 0x38c27c836d023a 0x13b420084fb04ee 0x62c29a82fb006a 0xf3400083df09d6)) (q (w 0x38e275841709de 0x2a406580710065 0x3bc05b8239013a 0x47417d84eb0316) (w 0xec03f403384ee 0x23c29780cd0196 0x98411085a480ff 0x3a407a84e90996)))) (q (q (q (w 0xdb401984ef00fe 0x38c1e183c909f2 0x13ec27584ed05f6 0xd400084010a6a) (w 0x139430883ee8003 0x142c24881e10592 0x23e03c82a68067 0x127c218812d0181)) (q (w 0x142c12182390926 0x1e413b80a70316 0x3d60ab850a81c7 0x113c06082ed084d) (w 0x6c424f8101025a 0xd9c12181dd03be 0x9dc053818b011e 0x6c2047c0e300f2))) (q (q (w 0x38e053818b06ce 0xd4000808f09d9 0x34e1ee80d2811f 0xd3207dc5350795) (w 0x17a408b801d049e 0xfec1d283d10472 0x9dc19585b506d6 0x1ac27c401d85f6)) (q (w 0x15a41b5836d076e 0x12440eb82c90066 0xce2ff84fb05f6 0x12241fd85bd09f1) (w 0xbec28581e109ca 0xb412c82d68217 0x14ec18d849508f6 0x10c403b82770186))))) (q (q (q (q (w 0x142c289849b0926 0x17e414640c385f6 0x89208cc2c907ce 0x35c06c814906fe) (w 0x37c06e805300a2 0x14629a85b50232 0xe9427c811d0471 0x75c13b810b00a2)) (q (w 0x142c245848101d2 0x30c07584e905f6 0x17fc27d8071014e 0x30e29a83df09da) (w 0xf5c03280d308dd 0x42c0d581e5074a 0x124414882cf0596 0x124c2ff84fb04ee))) (q (q (w 0x122c240802d005e 0x30c27680f50a16 0x14d400082fb006a 0x29c04784ef0796) (w 0xe942c1402d8002 0x17fc11c850b09f6 0x9dc04784ef05f6 0x13b41e184f9023a)) (q (w 0x401680a7006a 0x23e03c80e280cb 0x13dc047857b09dd 0x13e408e80650a6a) (w 0x13b401683af0786 0x31a000c0350002 0xa8c1c685b501de 0x13b2016c4010622)))) (q (q (q (w 0x13e41a880358102 0xf2c20084fb005a 0x105c27784eb0002 0x26c028402d89d6) (w 0x122c07084e90902 0x142c07480eb0386 0xa2c053841f07ea 0x65c05c83110546)) (q (w 0x9dc17d85b500f2 0xb427c83cb0802 0x1094211805680a3 0x127c123814f048a) (w 0xce4245848f0596 0x3ac18a81bd023e 0x105428584910486 0x107c1fa80b70472))) (q (q (w 0xbec13b818b014e 0xdb4016805780f2 0x1441e5840109f6 0x7401940518002) (w 0x29c28581e109ca 0xe9411c401d85f6 0x30c07a81310216 0xbec000827709da)) (q (w 0x14cc05385ff09f6 0x14427784f9003a 0x14cc276401d805a 0x17fc27d801d06a2) (w 0x76000805109de 0xd4427d85ff0375 0x7600e80fa805b 0x13ec1ae815907d9))))))) (q (q (q (q (q (q (w 0x15240dc81b706a2 0x13ac1d883af0792 0x13ea019c3c309f2 0x5fa028c3510bf6) (w 0x14427684090a5e 0x13e400084eb0066 0xb2019c01d0786 0x5040b9402d8256)) (q (w 0xb427681b509de 0xf0c27c80010792 0x7401980a70172 0x23c2ff84ee805b) (w 0x41a8811d09f6 0xcc00e83c309f2 0x15c19b823880a3 0xbec05382770316))) (q (q (w 0x50c01e81a480af 0x102427b805709de 0xb402884ed02a6 0x741e184f90066) (w 0x46c11c40018002 0xca4199401d8156 0x44c199402d865e 0x43c2eb403383e2)) (q (w 0x127418b405183e2 0x196273842080af 0x2062bc852d0841 0x1442047c1bf0699) (w 0x26e21c849f01ce 0x522061c1e90b29 0xde42df40c786c6 0x16002811481a7)))) (q (q (q (w 0xdc2056c1170159 0x14c11f40d786de 0xd940f482f504da 0x386080819881bb) (w 0x133a071c11f02c5 0x1f407240e783aa 0x3d6201859a81cb 0x31a07dc2770b45)) (q (w 0x7441f783f307b6 0xee01d821c818f 0x672080c4c30681 0xea420941038206) (w 0x1232085c0a705c6 0x86a08cc209024e 0x10042cd411b83e2 0xf9c00a85b2824f))) (q (q (w 0xb141e5832f005a 0xbbc112401583da 0xa0c2b5402d85be 0x120c02f412d810a) (w 0x4c621580be80bf 0x256027809501bd 0xe2a0a0c32b0589 0xaf20a1c32b021e)) (q (w 0x52e17f827d07aa 0xab430080ad0a9d 0x53e04281da815b 0x4fc0c2832b011d) (w 0x49409f81890786 0x3fc04a814f000e 0xbcc0cd819d0386 0x144c29680ac812b))))) (q (q (q (q (w 0x13a2056c2fb014e 0xac07480eb012a 0x109c22980c1017e 0x13cc07a84f7015a) (w 0x13bc0c58001014e 0x89204ac4eb0866 0xa0c00340ad83e6 0x87c14d820903de)) (q (w 0xc24003413f843a 0xa8400983bb0506 0x4e1e1813f0536 0x16b209fc0f509ed) (w 0x79c1a3822506fe 0xa8410883bb0502 0xf0c17980130ad6 0x13cc093809500e2))) (q (q (w 0x92c11240138002 0x16602c805c812b 0x11f202ec2330129 0xa9411740958156) (w 0xf5c25581af07fe 0x14b4025800303ba 0xa62025c18b012a 0x40204ac2df0502)) (q (w 0xeac20981b1074e 0x99410e40ab8216 0x2ae05380aa8203 0x572085c11d0101) (w 0x2a42c3414f86da 0x55e0f6821882a7 0x566132826b0449 0x2fa0aec32d034d)))) (q (q (q (w 0xe140aa40bf80f2 0x5560a3822304d6 0xd241a380290251 0x58e1d8858c8053) (w 0x1dc062800b0525 0x127424084a70862 0x4840fe80aa8017 0x4861e184ae8157)) (q (w 0xd6a070c1c701c1 0x23a0b9c44f0976 0xbac2e9408f8786 0x5ee03a85ca82f3) (w 0xf8a0bfc1dd0955 0x5861a9816108ce 0x42a0c0c0b10aed 0x12c4032410b86a2))) (q (q (w 0x1662032c46508d2 0x8d42c641858786 0x16601b8058831b 0xad415f824d0159) (w 0x63e1e3827f0b52 0xf1c1a38251055d 0x93c12882b08323 0x69614185a08333)) (q (w 0x3920d5c0d501b5 0xc2c05640e581de 0x6de1cb821e835f 0xa6a0dcc2e10535) (w 0x12f2043c283010e 0x22406441bf85f6 0xc2c26682b48113 0x5c613f852902e2)))))) (q (q (q (q (q (w 0xd4412080650bcd 0x5c0034065823a 0x81c2c780b3005a 0x5c613f83c502e2) (w 0x100c17286030795 0x11a412a845c8393 0x3ee16880fa8397 0x74626d860509a1)) (q (w 0x6ba018c1830061 0x72c2714183861a 0x14220d7c3fd09ce 0x72e17d80a70876) (w 0x1a415982c30781 0x1b41e0406980ce 0xa6c14e82c1031e 0xcac1e3827f00d2))) (q (q (w 0x1b61af85b080d3 0x1782098c1310639 0x16c20c7c3c50162 0x2cc00341d386c2) (w 0xcac0ba834c83ab 0xe041c183c7040a 0x16e0cc805a83b7 0x1560f58055047d)) (q (w 0xa7a0f0c32b0419 0x55a0f2c283010a 0x1a0abc03d0406 0x159c013823d00ce) (w 0x42200bc27f002e 0x84c2eb40278656 0xcac09d813d069a 0x9b402c40678786)))) (q (q (q (w 0x426144830e80b3 0x1a09ec38b000d 0x74a09ec13d0226 0x11d408a41d383da) (w 0x5040f681d303cf 0x7ae135821e83a7 0x105a097c1bd025d 0xc2c0c741bd878a)) (q (w 0x6461058190831f 0x1b2047c32b011d 0x154c154406d83d2 0x122426e84e30176) (w 0xcca05dc2fb06da 0xcac2a341f383e2 0x14c02c420d878e 0xbc03b80c080b3))) (q (q (w 0x1de0b9838e805f 0x222060c13b0439 0x67c0a040898086 0x4741b681ae8277) (w 0x67e1a8839082e7 0xdca109c1790999 0x166a10cc28105b2 0xbec0324221880e)) (q (w 0x101c1e54065814e 0x170400882c48447 0x4bc1f2422f8776 0x4461958110825f) (w 0x9e2119c33b0559 0x131c2fa423580f2 0x106c08140e181c2 0x14ac248848702a6))))) (q (q (q (q (w 0x9dc00e82d102f6 0x8b41ac41038316 0xb440a9c3f70b3a 0x8c41168056847b) (w 0x39a02bc2d106b2 0x135c12d825f0a96 0x146c1f0851901da 0x8f403a807b00ae)) (q (w 0x740818437096e 0x9dc1e982fb01c2 0x89200ec2d10316 0xbec07d405780c2) (w 0x5ac00f855880c3 0x1ec0ec81c7038a 0x6fc2f6853b00ea 0xbec03080bd07a6))) (q (q (w 0x1a00fc2d104ee 0x38c0b640618ba2 0x77c0b38377023e 0x2242a680c8817b) (w 0x38e10182148113 0x3b619182bf0649 0x13542d6803b0251 0xcac1e18029011e)) (q (w 0x89201dc59b080a 0xa242dc408f8212 0x40e1b485ea81f7 0x140a084c1f50449) (w 0x140a08fc0130806 0x79400341678002 0xb3427e416b83ee 0xe542d6416d8002)))) (q (q (q (w 0x5d401081bf843a 0x86195848d030a 0x8340338123037d 0xa8404c81ba8247) (w 0x2e421940918122 0xd2c02e821c8133 0x82401e81250436 0x15241c6412582d6)) (q (w 0x6fe203858082eb 0x14020bac12b02e9 0x1354010416782ce 0x166c19583c30052) (w 0x7a40f385d68053 0xec0a3810304d2 0x10141e184170656 0x5d427b813f0b36))) (q (q (w 0x105c277403b89d6 0x400a84f28207 0xcac0ba83c309ea 0x51c1b285ea802b) (w 0x2c40cc8383044a 0x16d420b8015031e 0x5d41e184fd0656 0xc4411040158076)) (q (w 0x5601d801507be 0x5209fc18f0449 0xe540e941d980da 0x5d420b803b00d6) (w 0xcac00a83c30796 0x74c00e84f283a7 0x49c20b84fd09de 0x13b401d83c309ea))))))))) (q (q (q (q (q (q (q (w 0x7600a838702ea 0xcac0358379027d 0xec00a81d9003a 0x7605884a4802b) (w 0x6e200ac01509d5 0xc242a2403b8502 0x4fe2c8802480d7 0x1c1ec819301f5)) (q (w 0x30c08c837f044a 0xcac2da80330052 0x4fc0b381270b22 0x1a014c59b0806) (w 0x52202cc55500b2 0x444036837b011e 0x6140c9824f080e 0xcac01983c3000e))) (q (q (w 0x3ec104802081f7 0x166c2c883110b6a 0x48207dc4ef0052 0x98c2cf40218042) (w 0x1c02981aa8223 0xc7c18282250aaa 0x36a029c0f904e2 0x13406a821f0476)) (q (w 0xc141128055000e 0x8442d8404d863e 0x14c0798161009a 0x122c269860f0106) (w 0x7e410082090576 0x9dc00a85910172 0x13d42c884f30042 0x166c20384fd07a6)))) (q (q (q (w 0x13da014c4ef0052 0x3ec2cd8029080a 0x86a014c4ef027e 0x15b2026c2090612) (w 0xa5402681850402 0xf0c2c883bb0502 0x7b40d28006809b 0x13602682b70412)) (q (w 0x1342cd85910041 0x242010c4ef0052 0x1741a3404d83de 0xa6c15083bb0502) (w 0x17641e183cd0276 0x14c104800680a7 0xa40108087009a 0x13bc2c883c3079a))) (q (q (w 0xefc14b815c8043 0x13cc00084f48053 0x6b40398522809b 0x1409440538952) (w 0x93c1bf848d0272 0xa42002c021032e 0x1a405640558be6 0x7840a185b7000e)) (q (w 0xe340c881bb005a 0x166c08f827f0656 0x840cb80150172 0x1404a8224805b) (w 0xcac0a081ed0186 0x16d40dd8027071a 0x5405c802d071a 0x13fa016c021032e))))) (q (q (q (q (w 0x65c093801303b6 0x16d400a80b90042 0x17601680f50a02 0x82c12580c10919) (w 0x14040dd85b500ba 0xb427f838d01ea 0x2e401081970026 0x78c02a402d802a)) (q (w 0x2742eb81170362 0x664002848d04ea 0x1e40c5820b0322 0x6ec013832b005a) (w 0x2e41c68021032e 0x49c2da81db002a 0x2e40cb801309ea 0x262002c0150042))) (q (q (w 0x4e00a8021032e 0x162cd80050a69 0x81401281230889 0x101a012c59b071a) (w 0x16c2002c59b000a 0x6ec033859b036e 0x5405c8021032e 0xe540904027871a)) (q (w 0x654047402d8422 0xb403580070346 0x6ec0288151004e 0x166c002806d01a6) (w 0x2e41e1832b071a 0x1600a8021032e 0x4c27980090b35 0x864092400989ea)))) (q (q (q (w 0x65c1c681bb05ce 0x1400a80b90042 0x13ba002c0250012 0x2cc1594009836a) (w 0x2d40034013850e 0x2ec08240158166 0x861e982d104ee 0x96266830d00b5)) (q (w 0x7da013c3c50605 0x704052402d85e6 0x1561d184dc80a3 0x13ba00ec1ff0039) (w 0x22c277405b812e 0x19e0d384ee80bb 0x13ba034c1a909dd 0x434277406b8126))) (q (q (w 0x1ce08984ee80db 0x452043c1970375 0x75c277408b832e 0x24629c84ee811f) (w 0x1702037c06f09dd 0x5942774093832e 0x2660d084ee812f 0x13ba03fc07f09dd)) (q (w 0x6f427740338066 0x2ce0d284ee815b 0x13ba05ac13d09dd 0x65c11740838106) (w 0xa601484ee8173 0xd441b684190269 0x18603780608177 0x25c05a83bb0a19)))))) (q (q (q (q (q (w 0x2cc10a821f0046 0xd5c1ce81068047 0x600084fc812f 0x2d626681010449) (w 0xe82060c159043d 0x165c23281af0962 0x99c10b40d3823a 0x3c05c850c81ab)) (q (w 0x892007c1ed008a 0x1c1a2803d0b9a 0x7941dd82810126 0x2e60f6829903ee) (w 0x24c003826502ad 0x24e0f68283044a 0x36e112826501c5 0x36c04985270a19))) (q (q (w 0x7b405c82f105c2 0x24c00780c08127 0x3e0f680b905c2 0xeec06d8033000d) (w 0x16c0b4850d0076 0x3e0f6800f0166 0x175201dc5790685 0xdc06a4085810a)) (q (w 0xbec1b6854e8127 0x144c17d854e8167 0x14b405940b98a5a 0x143c04740b38a26) (w 0xfec1f883a50386 0x13c03580de8183 0x3560ea82b2809f 0x102a06dc3c50bb5)))) (q (q (q (w 0x26a04fc09f0146 0x147204dc09f0836 0x13b204fc2250212 0x1542d1406d80da) (w 0xe601c84ec80ab 0x2050c2fb0141 0x3c402c401f803e 0x28e0c484ec80b3)) (q (w 0x13b206fc18709d9 0x10427640498092 0xf601e84ec8083 0x13b2071c10f09d9) (w 0x242764045808a 0x22e095808a8013 0x22a043c12b010d 0x3c6197833302b6))) (q (q (w 0x3c401ac3c50069 0x17f427e40f5815a 0x1427c40f989f6 0x21e043856481f7) (w 0xf6022803d000d 0x7aa080c1550115 0x10f409b410783d2 0x3c61dd80f08213)) (q (w 0x4261a880810211 0x3c60f680f10531 0x1a00cc0190115 0x107201cc0390082) (w 0x7c400d404184c6 0x1de06b80768037 0x6a045c0dd09d1 0x11b40ce401b807e))))) (q (q (q (q (w 0x53403b40d78336 0x106c29680c080ef 0x34253849b06a6 0xdb417e82590636) (w 0xdf411b8224801b 0x115c1cf839b076e 0x30606f835d07d6 0x37e26685930449)) (q (w 0xcd41dd80e301a9 0xf140f483650186 0x11408d40d58932 0x43e0c185b6821b) (w 0x892089c2c90bb9 0x6419741158616 0xd741f583b70b8e 0x37401282248033))) (q (q (w 0x100400c402588ae 0x1c266810c8033 0x84a06ac49901aa 0x4361838181031e) (w 0x38e1db80e303e5 0x43e27982c9021d 0x43c08bc33109ed 0x45c279410f8456)) (q (w 0x51c00c80c0822f 0x45c20082c9018e 0x5e164810f002e 0x3fc2e48551093d) (w 0xd9406e833509d2 0x6617b844703d2 0x21c009845701a9 0x13ec27583c50032)))) (q (q (q (w 0x30602c80de8033 0x44c279801909ed 0x177408b4017802e 0x5fc03b40198592) (w 0x15e429681cd017a 0xdb4229845908be 0x5e00b801880ef 0x1c14280e3058d)) (q (w 0x1744020801301b2 0xb2400cc3c501e6 0xcf200bc017060e 0xcd41998353064e) (w 0x167c10f81f90022 0x7e42be401183e2 0xe4c0138327097e 0x4412b8263031a))) (q (q (w 0x21c00b401183e2 0x202013c035002f 0x10622980770626 0x3942af82f70211) (w 0x3240158089008e 0x47427d82c900e2 0x35a023c0b101f6 0x34c0ef80470082)) (q (w 0xdb4077818b023a 0xf7c07d84fb06a2 0x23427982cf0596 0x23408b822b0592) (w 0x5c16484f7004e 0xc4429e810c804f 0x26a00bc017004e 0xc7409884a70016))))))) (q (q (q (q (q (q (w 0x15fc2dd402780f2 0xc64005827a8083 0x112422682f90a0e 0x7140e384488017) (w 0x1c624080e6808f 0x11ec11482fd08e5 0xa4c1f084c9063a 0x10c424084d3094e)) (q (w 0x40203bc3d30852 0x10e08383ad0086 0x334065807d0071 0x7140e3800a8073) (w 0x2e1e9804108c6 0x9e0758261004d 0x115c01380c109d1 0x12640098007008a))) (q (q (w 0x9e1e2817109e6 0x111c02a80eb0115 0x13cc03c802705ee 0x13e427b836d02e2) (w 0x9e0df800509d6 0xb7400384cd0221 0x17440bc80190026 0x9c1e280f3060e)) (q (w 0x4e04384fb002e 0x442af82710731 0x157a008c35103e2 0xac099821f04da) (w 0x3fc25980bb0886 0xd941938335067e 0x7a41b683510186 0x33c1dd80f48033)))) (q (q (q (w 0x7a400c84070022 0x47400e818f044a 0x13ec1b683c50796 0x46009803501f6) (w 0x2d2009c57109ed 0x89c015809d0bbe 0x1dc00580c5017e 0x8d40e38079070e)) (q (w 0x120c00a85de8017 0x28c1398107016a 0x3a407584e90092 0x5c00784f30016) (w 0x3e400284f9078a 0x21c1518011070e 0x2e27580110026 0x740c780430449))) (q (q (w 0x440058005006a 0x7ec18084708017 0x1d403d804a8023 0x11a420d85bb0b16) (w 0xf4c1f284db09a2 0xf8c18081ce8027 0x136c052814f02fe 0x66c229841b0a5a)) (q (w 0xf4c1b6818b08c6 0x7600584f4802f 0x7b404a80930449 0x126c2e484e900b2) (w 0x13f409680a70166 0xecc275402785f6 0xbcc0b580270a92 0x13d407d84f709fa))))) (q (q (q (q (w 0x13d400084f30016 0xb407840278016 0x13cc27e82f3004e 0x13ec00584f50002) (w 0xa641dd818c804f 0x3c2015c1ed043e 0x72427e402d83ee 0x13d400084f3004e)) (q (w 0x80c2b740278016 0xf4015821b041e 0x2c00281ed010a 0x88a015c02707be) (w 0x7b401682f102c6 0xd6013802b07be 0xd4173802d0055 0x5dc0fd84708057))) (q (q (w 0xf4c13b82d3015e 0x16741aa8176805b 0x7140e3802d0922 0x9dc1e9801708c6) (w 0x1c201ec0a7006b 0x11c4270825d03fa 0x17dc03a807b00a2 0xdb408282fb0022)) (q (w 0x3ec168827707a6 0x2c27a802b09e6 0x14ba020c4f7004e 0x14c401cc039095a) (w 0x10602084fa8087 0x13aa015c02b09e5 0xe62a480f30072 0x1427c803d004d)))) (q (q (q (w 0xac00584f500f2 0x52a01cc0410072 0xa3c06881cf0a96 0xd401680a90b3a) (w 0x51421a82770022 0xf4c2318017038e 0xd441b680d303ba 0xae40238012802f)) (q (w 0x9dc05b8011090a 0x1ec1e984630316 0x7407d801700ea 0x13ec013802b0072) (w 0x2e411986008027 0x13ca00bc2fb0a26 0x13da013c013001e 0x9c00e802b82da))) (q (q (w 0xd6079842e805b 0xaa016c02d0026 0x4c013802d080a 0x54a00ec4eb003a) (w 0x1124227817b0976 0x474070858903ba 0x2dc23180e90086 0x62c1e982fb003e)) (q (w 0xb441c3827701f6 0x400e801309ee 0x2e013800b09ea 0xaac07682eb00ad) (w 0x2c202826f01fa 0x1412005c01d0026 0xf32009c00b011e 0xa8200ec00b0012)))))) (q (q (q (q (q (w 0x23c2b580130052 0xee400582f300b6 0x4e00582f300b6 0x6341dd805b0539) (w 0x3c00581ed0046 0x117c290400f8026 0xbf418984788027 0x157200fc36d0216)) (q (w 0x169a011c34f00a6 0x9e00580690122 0x32a014c00f09e5 0x103c02e80ef0a5e) (w 0x40c1d880330016 0x173c08a402b8016 0xd1401980070932 0xac275402d8016))) (q (q (w 0x2740d9821e8057 0x27c19a85df072e 0x163c003807303e2 0x2c01683bb040e) (w 0xa400080f88073 0x70c05084d8807b 0xbec05380270922 0x242b284f507a6)) (q (w 0x9e00582d100da 0x7e41fc803b09a1 0x70c157851707ca 0x1ac04f80670616) (w 0x81c2c7800700e6 0xe41de83bb064e 0x2c1e9806f005a 0x1ac00d403985a2)))) (q (q (q (w 0xeec103800700e6 0x3ac274806f005a 0x4741e285810072 0x1427c8029004e) (w 0x4bc16a401b8016 0x5c11c81df09a2 0x29c1e982fb0396 0x6c27a82770016)) (q (w 0xb4427c8027023a 0xf401580050052 0x101c1e7401789f6 0x103c00780ad009a) (w 0x5c1c383110016 0x1104018400f89d6 0x427a401b8712 0xdc01f80068003))) (q (q (w 0x9e0478406800f 0x1594000802109e9 0x1427c800b0012 0x8600780170052) (w 0x7a013c00b004d 0xd44213842d039a 0xb3c1658022803f 0x361648351001a)) (q (w 0x13a402780150049 0x7c00680e901d6 0x9c16482cb059e 0x42c08387080e) (w 0x3600583110052 0x37a00ac00b00dd 0x13a400a800708ae 0x101c00c800d0036))))) (q (q (q (q (w 0xe1c18880010b02 0x1e1a8811d0052 0x1c1ef81bf09e9 0x13e41c3831100ca) (w 0x3c00b8021000a 0x1e0058066800b 0x262006c00b00e5 0x2c03f400f8016)) (q (w 0x5e0058032802b 0x20a00cc00b081d 0x2c04b401b8016 0x860058060803f) (w 0x1b2004c00b0011 0x1427b400b8016 0x8e2028034800b 0x5600c80f70029))) (q (q (w 0x1a00cc0230009 0x5c19a83bd02be 0x5e400d800d03e2 0xc1c2e880f30042) (w 0x1e00c800501b6 0x67a006c01909f5 0x5e1a88133003e 0x113415c835707c1)) (q (w 0x5ba001c003090a 0xec42d7800f0806 0x2c004801d079e 0x26002800d070e) (w 0x5f4031827100bd 0x5c00184e901e6 0x10f425f802f0062 0x4c0558011084e)))) (q (w 0x5427580a703a2 0xd440b981dd03be 0x3ec13b811d06da 0xa400083d309ea) (w 0x3400380050012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2589280 : (runProg 5 (evenMask 217) (s2589280,get4 s2589280 0) p2589280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h96 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s2589280 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1797 100),(R u124 Z3301 124),(R u1 Z5 1)⟩,⟨Z489,(R u121 Z2096 121),Z3708,Z489⟩,⟨Z894,(R u63 Z2399 63),Z4115,Z894⟩,⟨Z1194,(R (R Z2853 u117 117) u127 127),Z1194,Z1194⟩⟩,⟨⟨(R u65 Z117 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3353,(R u65 Z117 65)⟩,⟨Z516,(R (R Z2169 u108 108) u122 122),Z3761,Z516⟩,⟨(R u27 Z956 27),(R Z2484 u108 108),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1336 u122 122),(R u57 Z2923 57),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z181,(R u37 Z1959 37),Z3510,Z181⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z2310 101),Z3829,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1039 u116 116),(R Z2618 u59 59),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u85 Z1487 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z405,Z2031,Z3574,Z405⟩,⟨(R u79 Z771 79),(R u78 Z2362 78),Z3882,(R u79 Z771 79)⟩,⟨(R u85 Z1112 85),(R u114 Z2792 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z3179 u58 58) u64 64),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1801 100),Z3317,(R u1 Z38 1)⟩,⟨(R u78 Z496 78),(R u121 Z2109 121),Z3716,(R u78 Z496 78)⟩,⟨(R u114 Z922 114),(R u79 Z2417 79),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1227,Z2862,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1906 37),Z3433,(R u65 Z130 65)⟩,⟨(R u27 Z528 27),(R (R Z2193 u44 44) u59 59),Z3773,(R u27 Z528 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R Z1340 u122 122),(R u57 Z2927 57),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1986 101),Z3521,(R u100 Z186 100)⟩,⟨(R Z613 u108 108),Z2329,Z3854,(R Z613 u108 108)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2642 u116 116),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u124 Z3085 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u100 Z2048 100),Z3579,(R u65 Z440 65)⟩,⟨Z777,Z2369,(R (R Z3903 u32 32) u96 96),Z777⟩,⟨(R u21 Z1143 21),(R Z2803 u117 117),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z3199,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z1845 100),Z3325,(R u65 Z64 65)⟩,⟨Z500,(R (R Z2141 u44 44) u58 58),Z3722,Z500⟩,⟨(R u114 Z927 114),Z2435,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u121 Z1268 121),(R Z2881 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z158,(R u37 Z1911 37),Z3439,Z158⟩,⟨(R u79 Z545 79),(R Z2218 u108 108),Z3789,(R u79 Z545 79)⟩,⟨Z999,(R (R (R u114 Z2589 114) u116 116) u122 122),Z999,Z999⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2936 121),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 Z1998 101),Z3540,(R u78 Z287 78)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2341,Z3873,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1083 21),Z2654,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u78 Z1536 78),Z3105,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨Z459,(R u100 Z2055 100),Z3637,Z459⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z2373 78),Z4039,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1166 85),Z2813,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z3209 u122 122),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u100 Z1867 100) u116 116),Z3337,(R u65 Z71 65)⟩,⟨Z505,(R (R Z2164 u108 108) u122 122),Z3756,Z505⟩,⟨(R u27 Z941 27),(R (R Z2458 u44 44) u64 64),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2900,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z175,(R u101 Z1937 101),Z3488,Z175⟩,⟨Z565,(R u37 Z2278 37),Z3816,Z565⟩,⟨Z1017,Z2604,Z1017,Z1017⟩,⟨(R u124 Z1440 124),(R u121 Z2940 121),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u79 Z331 79),Z2019,Z3568,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2356,Z3878,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1107 85),(R (R Z2776 u50 50) u53 53),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u78 Z1546 78),(R u121 Z3137 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨Z475,(R u57 Z2070 57),Z3668,Z475⟩,⟨(R u79 Z812 79),(R u63 Z2385 63),(R (R Z4072 u32 32) u96 96),(R u79 Z812 79)⟩,⟨(R u85 Z1170 85),Z2838,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1765,(R u63 Z3231 63),Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u100 Z1798 100),(R u124 Z3302 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z491 78),(R u121 Z2100 121),Z3710,(R u78 Z491 78)⟩,⟨Z897,Z2409,Z4124,Z897⟩,⟨Z1201,(R (R Z2856 u117 117) u127 127),Z1201,Z1201⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1889 101),Z3384,(R u65 Z118 65)⟩,⟨(R u27 Z520 27),Z2170,Z3762,(R u27 Z520 27)⟩,⟨Z969,(R Z2486 u108 108),Z969,Z969⟩,⟨(R Z1337 u122 122),(R u57 Z2924 57),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u100 Z182 100),(R u37 Z1969 37),Z3515,(R u100 Z182 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z2316 101),Z3830,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1041 u116 116),(R Z2620 u59 59),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1500,(R u124 (R u121 Z3027 121) 124),Z1500,Z1500⟩⟩,⟨⟨Z406,(R u100 Z2042 100),Z3575,Z406⟩,⟨(R u79 Z772 79),(R u78 Z2365 78),Z3883,(R u79 Z772 79)⟩,⟨(R u21 Z1131 21),Z2794,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1712,(R (R Z3180 u58 58) u64 64),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1808,Z3318,(R u1 Z39 1)⟩,⟨(R u78 Z497 78),Z2117,Z3718,(R u78 Z497 78)⟩,⟨Z923,(R u79 Z2421 79),Z923,Z923⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2865,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z141,(R u37 Z1907 37),Z3434,Z141⟩,⟨(R u27 Z532 27),(R (R Z2194 u44 44) u59 59),Z3774,(R u27 Z532 27)⟩,⟨Z989,(R u121 (R u114 Z2516 114) 121),Z989,Z989⟩,⟨(R u27 Z1358 27),(R u57 Z2928 57),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u100 Z187 100),(R u101 Z1987 101),Z3522,(R u100 Z187 100)⟩,⟨(R Z614 u108 108),Z2330,Z3861,(R Z614 u108 108)⟩,⟨(R u21 Z1078 21),(R Z2643 u116 116),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u124 (R (R (R Z3099 u108 108) u116 116) u122 122) 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z2049 100),Z3598,(R u65 Z443 65)⟩,⟨Z795,(R u78 Z2370 78),(R (R Z3925 u32 32) u96 96),Z795⟩,⟨(R u21 Z1144 21),Z2806,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u100 Z1751 100),(R Z3205 u122 122),(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z1848 100),Z3327,(R u65 Z65 65)⟩,⟨(R u78 Z502 78),(R (R Z2143 u44 44) u58 58),Z3724,(R u78 Z502 78)⟩,⟨(R u114 Z929 114),Z2437,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u121 Z1271 121),(R Z2884 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z163 u36 36),(R u101 Z1932 101),Z3441,(R Z163 u36 36)⟩,⟨(R u79 Z551 79),(R Z2219 u108 108),Z3792,(R u79 Z551 79)⟩,⟨(R Z1011 u28 28),(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2937 121),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z2000 101),Z3563,(R u78 Z288 78)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2346,Z3874,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1085 21),Z2753,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u78 Z1543 78),(R u63 (R u57 Z3106 57) 63),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨Z463,(R u100 Z2056 100),Z3661,Z463⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z2374 78),(R (R Z4068 u32 32) u96 96),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1167 85),(R u63 Z2814 63),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u114 Z1755 114),(R Z3210 u122 122),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3339,Z87⟩,⟨Z509,(R (R Z2166 u108 108) u122 122),Z3758,Z509⟩,⟨(R u27 Z944 27),(R (R Z2460 u44 44) u64 64),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2907 u116 116),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z176 100),(R u101 Z1938 101),Z3491,(R u100 Z176 100)⟩,⟨Z566,(R u37 Z2287 37),Z3817,Z566⟩,⟨Z1023,Z2613,Z1023,Z1023⟩,⟨(R (R Z1441 u91 91) u96 96),(R u121 Z2942 121),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u79 Z335 79),Z2020,Z3569,(R u79 Z335 79)⟩,⟨(R u78 Z719 78),Z2358,Z3879,(R u78 Z719 78)⟩,⟨(R u85 Z1109 85),(R (R Z2778 u50 50) u53 53),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1553,(R u121 Z3138 121),Z1553,Z1553⟩⟩,⟨⟨Z479,(R u57 Z2074 57),Z3670,Z479⟩,⟨(R u78 Z814 78),(R u63 Z2388 63),(R (R Z4075 u32 32) u96 96),(R u78 Z814 78)⟩,⟨(R u85 Z1171 85),Z2839,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1782,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u100 Z1799 100),(R u124 Z3307 124),(R u65 Z19 65)⟩,⟨(R u78 Z492 78),(R u121 Z2102 121),Z3713,(R u78 Z492 78)⟩,⟨(R (R Z906 u17 17) u50 50),(R u79 Z2412 79),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1214,(R (R Z2858 u117 117) u127 127),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z128 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3410,(R u65 Z128 65)⟩,⟨Z521,Z2183,Z3763,Z521⟩,⟨Z972,(R Z2487 u108 108),Z972,Z972⟩,⟨(R Z1338 u122 122),(R u57 Z2925 57),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u100 Z183 100),Z1983,Z3517,(R u100 Z183 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z2317 101),Z3832,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2636,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1507,(R u124 (R u121 Z3028 121) 124),Z1507,Z1507⟩⟩,⟨⟨Z429,(R u100 Z2043 100),Z3577,Z429⟩,⟨(R u79 Z773 79),Z2367,Z3885,(R u79 Z773 79)⟩,⟨(R u21 Z1133 21),(R u114 Z2796 114),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z3181 u58 58) u64 64),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1811,Z3321,(R u1 Z45 1)⟩,⟨(R u78 Z498 78),(R (R Z2138 u44 44) u58 58),Z3719,(R u78 Z498 78)⟩,⟨(R u114 Z924 114),(R u79 Z2426 79),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2869,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z149,(R u37 Z1908 37),Z3436,Z149⟩,⟨(R u79 Z539 79),(R (R Z2195 u44 44) u59 59),Z3784,(R u79 Z539 79)⟩,⟨Z992,(R u114 Z2586 114),Z992,Z992⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z188,(R u101 Z1995 101),Z3524,Z188⟩,⟨(R Z616 u108 108),Z2335,Z3866,(R Z616 u108 108)⟩,⟨(R u21 Z1080 21),(R Z2644 u116 116),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u78 Z1532 78),(R u124 (R (R (R Z3102 u108 108) u116 116) u122 122) 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u65 Z446 65),(R u100 Z2050 100),Z3620,(R u65 Z446 65)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u78 Z2371 78),(R (R Z4019 u32 32) u96 96),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1154,(R u63 Z2811 63),Z1154,Z1154⟩,⟨(R u114 (R u100 Z1752 100) 114),(R Z3206 u122 122),(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R u100 Z1865 100) u108 108) u116 116),Z3328,(R u65 Z69 65)⟩,⟨(R u78 Z503 78),Z2148,Z3737,(R u78 Z503 78)⟩,⟨(R Z930 u81 81),Z2450,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u121 Z1280 121),Z2893,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R Z164 u36 36),(R u101 Z1933 101),Z3446,(R Z164 u36 36)⟩,⟨(R u79 Z556 79),(R Z2220 u108 108),Z3810,(R u79 Z556 79)⟩,⟨(R Z1013 u28 28),(R (R (R u114 Z2593 114) u116 116) u122 122),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u124 Z1435 124),(R u121 Z2938 121),(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨(R u78 Z291 78),Z2009,Z3564,(R u78 Z291 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z2353 u14 14),Z3875,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1103 85),Z2767,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1544,(R u63 (R u57 Z3117 57) 63),Z1544,Z1544⟩⟩,⟨⟨Z469,Z2064,Z3665,Z469⟩,⟨(R u79 Z808 79),(R u78 Z2375 78),(R (R Z4069 u32 32) u96 96),(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),(R u63 Z2823 63),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u114 Z1757 114),(R u63 Z3225 63),(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3341,(R u1 Z91 1)⟩,⟨Z512,(R (R Z2167 u108 108) u122 122),Z3759,Z512⟩,⟨(R u27 Z945 27),(R (R Z2461 u44 44) u64 64),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2908 u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 Z1941 101),Z3508,(R u100 Z177 100)⟩,⟨Z576,Z2299,Z3823,Z576⟩,⟨Z1029,(R Z2615 u59 59),Z1029,Z1029⟩,⟨(R u21 Z1449 21),(R u121 Z2943 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z401,Z2025,Z3570,Z401⟩,⟨(R u78 Z720 78),(R u78 Z2359 78),Z3880,(R u78 Z720 78)⟩,⟨(R u85 Z1110 85),(R u114 Z2790 114),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u121 Z3150 121),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u78 Z486 78),(R u57 Z2076 57),Z3684,(R u78 Z486 78)⟩,⟨(R u78 Z816 78),(R u63 Z2390 63),(R (R Z4077 u32 32) u96 96),(R u78 Z816 78)⟩,⟨Z1182,Z2842,Z1182,Z1182⟩,⟨Z1785,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z1785,Z1785⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z1800 100),(R (R Z3314 u96 96) u127 127),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z495,(R u121 Z2106 121),Z3715,Z495⟩,⟨(R (R Z908 u17 17) u50 50),(R u79 Z2415 79),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1215,Z2859,Z1215,Z1215⟩⟩,⟨⟨(R u65 Z129 65),Z1905,Z3432,(R u65 Z129 65)⟩,⟨(R u27 Z522 27),(R (R Z2191 u44 44) u59 59),Z3764,(R u27 Z522 27)⟩,⟨Z981,Z2488,Z981,Z981⟩,⟨(R Z1339 u122 122),(R u57 Z2926 57),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1985 101),Z3519,(R u100 Z185 100)⟩,⟨Z594,Z2325,Z3833,Z594⟩,⟨(R u85 Z1060 85),(R Z2641 u116 116),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1518,(R u121 Z3039 121),Z1518,Z1518⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z2044 100),Z3578,(R u65 Z434 65)⟩,⟨(R u79 Z775 79),(R u78 Z2368 78),Z3886,(R u79 Z775 79)⟩,⟨(R u21 Z1141 21),(R u114 Z2797 114),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u100 Z1749 100),Z3198,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1817 u97 97),Z3322,(R u65 Z63 65)⟩,⟨Z499,(R (R Z2140 u44 44) u58 58),Z3721,Z499⟩,⟨(R u114 Z925 114),(R Z2429 u127 127),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2880 u64 64),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z155,(R u37 Z1910 37),Z3437,Z155⟩,⟨(R u79 Z543 79),(R Z2217 u108 108),Z3787,(R u79 Z543 79)⟩,⟨Z995,(R (R (R u114 Z2588 114) u116 116) u122 122),Z995,Z995⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u121 Z2935 121),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1996 101),Z3525,(R u78 Z284 78)⟩,⟨(R Z617 u108 108),Z2340,Z3868,(R Z617 u108 108)⟩,⟨(R u21 Z1081 21),(R Z2645 u116 116),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1533,(R u124 (R (R (R Z3104 u108 108) u116 116) u122 122) 124),Z1533,Z1533⟩⟩,⟨⟨Z455,(R u100 Z2054 100),Z3632,Z455⟩,⟨(R u79 (R u78 Z804 78) 79),Z2372,(R (R Z4035 u32 32) u96 96),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1156 85),Z2812,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u100 Z1753 100),(R Z3207 u122 122),(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u100 Z1866 100) u108 108),Z3333,(R u65 Z70 65)⟩,⟨(R u78 Z504 78),Z2152,Z3746,(R u78 Z504 78)⟩,⟨Z936,(R (R Z2456 u44 44) u64 64),Z936,Z936⟩,⟨Z1288,Z2899,Z1288,Z1288⟩⟩,⟨⟨(R u100 Z174 100),(R u101 Z1934 101),Z3471,(R u100 Z174 100)⟩,⟨(R Z562 u91 91),(R Z2221 u108 108),Z3813,(R Z562 u91 91)⟩,⟨(R Z1014 u28 28),Z2601,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u124 Z1436 124),(R u121 Z2939 121),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z2011,Z3566,(R (R Z321 u5 5) u15 15)⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z2354 u14 14),Z3876,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1106 85),Z2768,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u78 Z1545 78),(R u63 (R u57 Z3118 57) 63),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨Z474,(R u57 Z2067 57),Z3666,Z474⟩,⟨(R u79 Z810 79),Z2382,(R (R Z4070 u32 32) u96 96),(R u79 Z810 79)⟩,⟨(R u85 Z1169 85),(R u63 Z2824 63),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u114 Z1758 114),(R u63 Z3227 63),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3351,(R u1 Z103 1)⟩,⟨(R u27 Z515 27),(R Z2168 u122 122),Z3760,(R u27 Z515 27)⟩,⟨(R u27 Z954 27),(R Z2483 u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1328,(R Z2911 u116 116),Z1328,Z1328⟩⟩,⟨⟨(R u100 Z180 100),Z1957,Z3509,(R u100 Z180 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z2304 101),Z3826,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1038 u116 116),(R Z2616 u59 59),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u85 Z1475 85),(R u121 Z2944 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z404,Z2026,Z3572,Z404⟩,⟨(R u78 Z723 78),Z2361,Z3881,(R u78 Z723 78)⟩,⟨(R u85 Z1111 85),(R u114 Z2791 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3158,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨Z488,(R u121 Z2093 121),Z3707,Z488⟩,⟨Z883,(R u63 Z2394 63),Z4114,Z883⟩,⟨Z1188,Z2851,Z1188,Z1188⟩,⟨(R u100 Z1796 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2589280 ok2589280)
