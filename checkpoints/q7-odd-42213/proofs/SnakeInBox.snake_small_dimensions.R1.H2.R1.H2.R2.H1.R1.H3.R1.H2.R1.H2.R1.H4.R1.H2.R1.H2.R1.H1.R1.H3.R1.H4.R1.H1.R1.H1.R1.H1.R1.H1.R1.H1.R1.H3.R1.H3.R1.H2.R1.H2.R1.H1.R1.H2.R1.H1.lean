import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2755183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 7315234853) (lf 123709085573265) (lf 1720444884832075870)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 6510338135) (lf 3162411)) (node (lf 120409073885339) (lf 106115557187741) (lf 16712016103) (lf 3473751)) (node (lf 1351717) (lf 1859779) (lf 2023635) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 2785362) (lf 3227907)) (node (lf 15944596496389) (lf 4228276247) (lf 140202699612375) (lf 3522869)) (node (lf 121508719763613) (lf 1564735) (lf 8389500973) (lf 3506533)) (node (lf 6912548903) (lf 180325276237832) (lf 17114783959) (lf 11274616856))) (node (node (node (lf 13355901063) (lf 15772155968) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 9076798002144061571222) (lf 3293455)) (node (lf 1677910035) (lf 1531963) (lf 123709890961617) (lf 3522881)) (node (lf 10551960982613441822734) (lf 140200686117051) (lf 17114718383) (lf 3342703)) (node (lf 1333091880732508168) (lf 7315529805) (lf 9187586568371679461560) (lf 98966515908636))) (node (node (node (lf 79174032212100) (lf 16912449603) (lf 79174032212100) (lf 79174032212100)) (lf 106114751766673) (lf 139103322218715) (lf 3440927)) (node (lf 18143619768341) (lf 68723839311931) (lf 1892455) (lf 3342667)) (node (lf 53330676293657) (lf 106115691421873) (lf 130857454665904) (lf 3219847)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 68727732019261) (lf 12885426211)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 14027432081) (lf 14093884496544365527102)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 1387141674136125476) (lf 69825364451415) (lf 3309867)) (node (lf 981886983818403986) (lf 139100906021021) (lf 136355080093864) (lf 3318163)) (node (lf 3557105701) (lf 6912925767) (lf 2056371) (lf 9664225296))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 2785300) (lf 3350935)) (node (lf 1677893637) (lf 170428463464470) (lf 1843297) (lf 3473719)) (node (lf 8117414155484147122316) (lf 4362592303) (lf 15906480301) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 3080313) (lf 1597464))) (node (node (node (lf 22541666164743) (lf 14362001475) (lf 22541666164743) (lf 22541666164743)) (lf 35737416605713) (lf 136904298930391) (lf 3326229)) (node (lf 5838675991) (lf 8254906427) (lf 1013431976714698912) (lf 3293511)) (node (lf 6509830173) (lf 139650863194286) (lf 131407143362735) (lf 3424627)) (node (lf 128104984289447) (lf 15906513101) (lf 8523849851) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 12953460905) (lf 123709890863261) (lf 3227941)) (node (lf 10330320810210796666888) (lf 35738221977629) (lf 1612345298024710182) (lf 3211601)) (node (lf 123708011454621) (lf 106115288670369) (lf 1007667) (lf 3441021)) (node (lf 1925293) (lf 16040714439) (lf 1711436586065690684) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 712787) (lf 1148555360443547838)) (node (node (lf 10403111059) (lf 16912449643) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 6376054863) (lf 3211569)) (node (lf 10477894764999764770828) (lf 106115557073053) (lf 876643) (lf 3473761)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 9224480056518695862450) (lf 126453501706256))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 1540282755446358038) (lf 3514795)) (node (lf 3557007381) (lf 106115288703145) (lf 193520556818464) (lf 3178813)) (node (lf 6375612439) (lf 69823350956079) (lf 69826438291535) (lf 3178861)) (node (lf 1035923583015338118) (lf 1925325) (lf 136905775456441) (lf 876568))) (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 11215908654132681342992) (lf 1794139) (lf 3473689)) (node (lf 188435) (lf 12685107355) (lf 843875) (lf 3424585)) (node (lf 4362346513) (lf 35738356162593) (lf 16040960177) (lf 3375481)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 8523833403) (lf 15771861020))) (node (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 1008927827197264028) (lf 3309863)) (node (lf 1261025489527668744) (lf 68723839311901) (lf 127008828350631) (lf 3391829)) (node (lf 303139) (lf 869299194036617376) (lf 1666398938913718322) (lf 3359103)) (node (lf 1925307) (lf 1712209) (lf 1139548161054703836) (lf 15033720928)))) (node (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 5839151123) (lf 3162371)) (node (node (lf 15944596496403) (lf 138555109113976) (lf 15944596496403) (lf 15944596496403)) (lf 9002857885867424759956) (lf 140202833862875) (lf 3391797)) (node (lf 121506840682651) (lf 139100905971885) (lf 1925347) (lf 3375461)) (node (lf 810742502000967812) (lf 963883583311200390) (lf 17114800375) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 119311441748167) (lf 3195149)) (node (lf 99516339626117) (lf 105565532881064) (lf 123710025212065) (lf 3375425)) (node (lf 6375858199) (lf 8523341883) (lf 17114718439) (lf 3211631)) (node (lf 26940786663433) (lf 1794243) (lf 136904835801273) (lf 17046683672))) (node (node (node (lf 1677860873) (lf 1597547) (lf 1677860873) (lf 1677860873)) (lf 12953460911) (lf 14967070875) (lf 3391773)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 195720318304292) (lf 3162443)) (node (lf 53328528777241) (lf 1441187619047702560) (lf 130857723298000) (lf 3473785)) (node (lf 385069) (lf 7449747535) (lf 17114816731) (lf 11274616867))) (node (node (node (lf 82209907356971112272592904) (lf 15033262176) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 483379) (lf 1826911) (lf 3424553)) (node (lf 6107389979) (lf 95507501207548606221221916) (lf 8781695141208057757862) (lf 3539285)) (node (lf 1351843) (lf 680003) (lf 2007251) (lf 3473791)) (node (lf 4094042157) (lf 5436448785) (lf 9335178535360133824700) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14027448465) (lf 1720444884832075838)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 837768498751226002) (lf 69825498701903) (lf 3195179)) (node (lf 102265051635858) (lf 139101174472891) (lf 15638257833) (lf 3490135)) (node (lf 29140078370853) (lf 1630279) (lf 2023603) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 22817685524) (lf 3252619)) (node (lf 29139004497941) (lf 4228177943) (lf 140202699579599) (lf 3359031)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 13429788191944845393964) (lf 3539301)) (node (lf 56627600613383) (lf 22012280840) (lf 16577781975) (lf 12080021528))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 9076770979996205891734) (lf 3457297)) (node (lf 47830433718291) (lf 4228358203) (lf 123709890961569) (lf 3547567)) (node (lf 1318945) (lf 140200686117039) (lf 16040714415) (lf 3482023)) (node (lf 1333091880732491784) (lf 7315496973) (lf 1121531562716496056) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460909) (lf 123709890977949) (lf 3490079)) (node (lf 13745439023113) (lf 33539064504349) (lf 61029808136231) (lf 3391821)) (node (lf 53330676293649) (lf 106115691389105) (lf 129757943038128) (lf 3375485)) (node (lf 1433773) (lf 14966989007) (lf 208915598884972) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 15101206673) (lf 140203773386943)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125460) (lf 6376087639) (lf 3326251)) (node (lf 119859250946194) (lf 106115557138605) (lf 1925227) (lf 3375457)) (node (lf 2751766533) (lf 5839052807) (lf 1859795) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 1761367) (lf 3416479)) (node (lf 3556974613) (lf 170427658059798) (lf 53332689952801) (lf 3506487)) (node (lf 8117414157133615890572) (lf 532543) (lf 139104127393965) (lf 3457383)) (node (lf 127005338443943) (lf 1695949) (lf 3080313) (lf 14362001432))) (node (node (node (lf 1677795335) (lf 14362894422) (lf 1677795335) (lf 1677795335)) (lf 35737416572945) (lf 15034163414) (lf 3375385)) (node (lf 1677910023) (lf 3959840795) (lf 1013431976446263456) (lf 3342663)) (node (lf 2214797329) (lf 139650796044462) (lf 9372022478413690945710) (lf 3506547)) (node (lf 101716168319113) (lf 14027432077) (lf 8389615707) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 11879653521) (lf 139103322218653) (lf 3309861)) (node (lf 1261025489527685140) (lf 68723839311925) (lf 1612349146650951718) (lf 3293521)) (node (lf 123708011454609) (lf 869299194305118384) (lf 811091) (lf 3473789)) (node (lf 1532079) (lf 16040845519) (lf 208915598770236) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 745555) (lf 1148555359906676926)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 103916265447603) (lf 8523604055) (lf 3244337)) (node (lf 10478020867438799962132) (lf 139101174472877) (lf 1007723) (lf 3490145)) (node (lf 99517413531813) (lf 118211393151111) (lf 16980582645) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 1540278906820018198) (lf 3522821)) (node (lf 3556941829) (lf 136902151184565) (lf 1585320401457250336) (lf 3277117)) (node (lf 6375858209) (lf 8523358271) (lf 69826438291503) (lf 3244397)) (node (lf 1384489) (lf 1695939) (lf 136905775325369) (lf 1925144))) (node (node (node (lf 1677795333) (lf 15436636262) (lf 1677795333) (lf 1677795333)) (lf 106114751783081) (lf 12765696389844703002650) (lf 3490073)) (node (lf 5838659603) (lf 12819325083) (lf 1053968771877191842) (lf 3457353)) (node (lf 6510092321) (lf 35738221944865) (lf 16040927441) (lf 3408249)) (node (lf 8560118005452542083208) (lf 1695823) (lf 17114833147) (lf 136349911810076))) (node (node (node (lf 113261375774854) (lf 138552827412566) (lf 113261375774854) (lf 113261375774854)) (lf 434227) (lf 1135030266232520860) (lf 3326247)) (node (lf 1269787) (lf 33538661785629) (lf 131407143297191) (lf 3424597)) (node (lf 319523) (lf 869298094524989600) (lf 2023669) (lf 3383707)) (node (lf 1053944579064430754) (lf 6510223439) (lf 1139548161054703804) (lf 15435874339)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 14698602707) (lf 3187075)) (node (node (lf 29138736029715) (lf 139654620758136) (lf 29138736029715) (lf 29138736029715)) (lf 9002839869819446395028) (lf 123710025162959) (lf 3424565)) (node (lf 121508719730843) (lf 139100905971869) (lf 2056427) (lf 3391845)) (node (lf 1368103) (lf 1035941177349128326) (lf 16712130791) (lf 10469212184))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 122610110881991) (lf 3244301)) (node (lf 85771907383428) (lf 136352328261812) (lf 123710025179345) (lf 3408193)) (node (lf 6375858191) (lf 516143) (lf 16040911055) (lf 3244399)) (node (lf 26940786647049) (lf 1925339) (lf 1121531563521933528) (lf 10469269532))) (node (node (node (lf 2751602697) (lf 1925315) (lf 2751602697) (lf 2751602697)) (lf 11879702673) (lf 14698569883) (lf 3440925)) (node (lf 712727) (lf 1548349) (lf 23891558436) (lf 3195211)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 130857723297968) (lf 3506553)) (node (lf 876589) (lf 6375989319) (lf 17114816699) (lf 11275624488))) (node (node (node (lf 82209907429036952849072140) (lf 15772418144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 417811) (lf 69825498701915) (lf 3457321)) (node (lf 10404369013426366930962) (lf 95509714830349899919622172) (lf 9076843046387410583718) (lf 3359063)) (node (lf 1368227) (lf 811075) (lf 2007219) (lf 3506559)) (node (lf 3288702989) (lf 6510223377) (lf 1139544861982818492) (lf 16643981347))))) (node (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 15101206733) (lf 1720444884831944766)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6510338127) (lf 3244331)) (node (lf 119857237680274) (lf 103916399665309) (lf 136904835915945) (lf 3539287)) (node (lf 3020234789) (lf 5839118407) (lf 2056419) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 22817685524) (lf 3293443)) (node (lf 1946361877) (lf 1396149972701069334) (lf 1008928926708973774) (lf 3408183)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 16980484301) (lf 3359079)) (node (lf 6912598055) (lf 180325276237832) (lf 2039929) (lf 12885426200))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 9076798002144061472918) (lf 3522833)) (node (lf 1677910023) (lf 4094124083) (lf 1013431976714764496) (lf 3211591)) (node (lf 2214830105) (lf 105565935583406) (lf 140203773452495) (lf 3359091)) (node (lf 97318121824421) (lf 1495254455284244492) (lf 1121530463204868280) (lf 10469531676))) (node (node (node (lf 9887797121271134814221) (lf 17046683715) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686289) (lf 139103053766813) (lf 3522847)) (node (lf 18143619751945) (lf 68723570860085) (lf 1612349146651181126) (lf 3490125)) (node (lf 106113677893777) (lf 106115691389089) (lf 1007715) (lf 3391869)) (node (lf 1417379) (lf 16040730831) (lf 1711436586065690684) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 1008921229322190992) (lf 1148555360443678942)) (node (node (lf 10403094675) (lf 16643981419) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 8523604059) (lf 3457327)) (node (lf 1286173) (lf 106115557138589) (lf 893035) (lf 3408225)) (node (lf 3557138469) (lf 6912794631) (lf 1859763) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 7449468943) (lf 52232641372183) (lf 3449251)) (node (lf 29139004465157) (lf 170428463366166) (lf 193520556818512) (lf 3522871)) (node (lf 4228128795) (lf 8523358271) (lf 1135037413930401964) (lf 3506535)) (node (lf 127004935774343) (lf 1679555) (lf 3080313) (lf 15033171992))) (node (node (node (lf 2751537159) (lf 15033172035) (lf 2751537159) (lf 2751537159)) (lf 11215908654132681343016) (lf 16644776150) (lf 3408153)) (node (lf 47830433718279) (lf 94905178124558541550665754) (lf 1013430876934635680) (lf 3375433)) (node (lf 4362346521) (lf 1581121) (lf 16040960233) (lf 3539315)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 8389615675) (lf 126454307012636))) (node (node (node (lf 918828892453707908) (lf 14362173526) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 139103053652125) (lf 3326245)) (node (lf 1261021641035644936) (lf 35738221912093) (lf 131407277777095) (lf 3342673)) (node (lf 105563922071696) (lf 869299194305118368) (lf 811059) (lf 3506557)) (node (lf 1925295) (lf 16040714383) (lf 139105067180253) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 679955) (lf 1148553160883421374)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 6936804533563976614036) (lf 8523604047) (lf 3326257)) (node (lf 10478020867438799912972) (lf 139101174472861) (lf 1941739) (lf 3514795)) (node (lf 99517145063557) (lf 127007486173319) (lf 16712114357) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 1540282755446259734) (lf 3547567)) (node (lf 83417800140907063963435012) (lf 136901614280873) (lf 193520556703776) (lf 3309885)) (node (lf 6375563287) (lf 516155) (lf 13503516619794991923246) (lf 3309933)) (node (lf 26940786663461) (lf 1794255) (lf 136905641238713) (lf 16643981336))) (node (node (node (lf 2751537157) (lf 876611) (lf 2751537157) (lf 2751537157)) (lf 11879702697) (lf 14967087323) (lf 3522841)) (node (lf 5838659603) (lf 12550824091) (lf 7315677221) (lf 3490121)) (node (lf 18143888220177) (lf 11806208975238779502624) (lf 16040927409) (lf 3424633)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 16980599003) (lf 138548935098396))) (node (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 1135028616763637916) (lf 3375401)) (node (lf 6107144219) (lf 68723570810925) (lf 9076870068535266394310) (lf 3473749)) (node (lf 417827) (lf 1597507) (lf 2056437) (lf 3408255)) (node (lf 1417261) (lf 5436465169) (lf 1139548161054572732) (lf 15436374118)))) (node (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 14430134419) (lf 3195139)) (node (node (lf 1677893651) (lf 139654889193596) (lf 1677893651) (lf 1677893651)) (lf 9002857884217955877012) (lf 140202833862871) (lf 3473717)) (node (lf 103914654638229) (lf 139100905906333) (lf 1941613) (lf 3424613)) (node (lf 3154452519) (lf 5436399625) (lf 16712130775) (lf 286744))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 9076798002144061571270) (lf 3326221)) (node (lf 1237015) (lf 136351858458792) (lf 123710025179297) (lf 3440961)) (node (lf 10551960982613844508694) (lf 8523341871) (lf 16040911023) (lf 3285391)) (node (lf 1333091880732508196) (lf 1053962173398220994) (lf 1121531563521933496) (lf 10940022812))) (node (node (node (lf 2751668233) (lf 16643981379) (lf 2751668233) (lf 2751668233)) (lf 106114751766697) (lf 16846119067) (lf 3522845)) (node (lf 5838659591) (lf 35738222026805) (lf 195720318304292) (lf 3244363)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 1071986469257216176) (lf 3539321)) (node (lf 483375) (lf 7449731143) (lf 16846119099) (lf 12080021539))) (node (node (node (lf 82209907429036952849072136) (lf 136354475212896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959840787) (lf 6510338139) (lf 3506473)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 9076870068535266164902) (lf 3408215)) (node (lf 1466531) (lf 1630403) (lf 2056439) (lf 3539327)) (node (lf 7315267629) (lf 12396644407632502292496) (lf 2089087) (lf 16644333688))))) (node (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 123709085556881) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 8523620447) (lf 3260715)) (node (lf 119859250954395) (lf 139100906021045) (lf 16712016041) (lf 3391835)) (node (lf 29139809902597) (lf 6912860231) (lf 2056403) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 22817685524) (lf 3326211)) (node (lf 29138736029701) (lf 170428463464486) (lf 1144036915530088654) (lf 3424567)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 16980484269) (lf 3408231)) (node (lf 6912532487) (lf 22012362760) (lf 3080313) (lf 548888))) (node (node (node (lf 1140924423) (lf 139650862661696) (lf 1140924423) (lf 1140924423)) (lf 35737416605737) (lf 9076798001593970114710) (lf 3178773)) (node (lf 204823) (lf 8254890043) (lf 1013431976714764448) (lf 3227975)) (node (lf 4362346525) (lf 139650863194298) (lf 140203773452463) (lf 3391859)) (node (lf 101716705222823) (lf 14832771277) (lf 2056315) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 139103322218701) (lf 3178789)) (node (lf 10330320810210796666888) (lf 35738221977645) (lf 1612349146651181094) (lf 3178833)) (node (lf 123705863938193) (lf 106115557171361) (lf 1007699) (lf 3416479)) (node (lf 1532077) (lf 14966972615) (lf 208915598884924) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 1728595) (lf 1148555360443678910)) (node (node (lf 14161191059) (lf 16644923512) (lf 14161191059) (lf 14161191059)) (lf 11363464594523139899412) (lf 69825364418639) (lf 3178801)) (node (lf 33537050976269) (lf 139101174472885) (lf 909419) (lf 3440993)) (node (lf 3557072901) (lf 98531217821735768159698950) (lf 1728691) (lf 123154966773776))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 1540282755446358086) (lf 3482023)) (node (lf 1946329093) (lf 1396149972701069334) (lf 1585320401457250336) (lf 3391803)) (node (lf 4228128791) (lf 4362592303) (lf 1957999) (lf 3539303)) (node (lf 783718705347707014) (lf 1794253) (lf 3080313) (lf 15435874328))) (node (node (node (lf 13745036271621) (lf 15033983072) (lf 13745036271621) (lf 13745036271621)) (lf 11215841098488869093392) (lf 16644833497) (lf 3424537)) (node (lf 5838675991) (lf 12819341499) (lf 1859683) (lf 3408201)) (node (lf 6509830169) (lf 35738356260913) (lf 16040960209) (lf 3252619)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 8523833435) (lf 10469859356))) (node (node (node (lf 9961593105863934074886) (lf 15772336214) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7084346957107568115856) (lf 1135030266232520908) (lf 3211559)) (node (lf 1261025489527685128) (lf 68723839311917) (lf 128108608413863) (lf 3375445)) (node (lf 123156108116112) (lf 869299194305052832) (lf 679987) (lf 3539325)) (node (lf 1532067) (lf 8781650092566125265038) (lf 139104127525053) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 6107619411) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 9002857885867424759972) (lf 123710025195735) (lf 3375413)) (node (lf 103914654638235) (lf 103915996946589) (lf 1958123) (lf 3539297)) (node (lf 774711505958748292) (lf 127008023044231) (lf 16980549813) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 12617996332616565440534) (lf 3383707)) (node (lf 99516339626131) (lf 136902151184553) (lf 123710025212121) (lf 3350935)) (node (lf 6375530511) (lf 8523341883) (lf 13503584176538449985582) (lf 3342701)) (node (lf 22542605918217) (lf 1925327) (lf 136905641107641) (lf 16912449560))) (node (node (node (lf 22541666230281) (lf 1925187) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783057) (lf 14832853147) (lf 3244315)) (node (lf 188423) (lf 16845856923) (lf 23891640418) (lf 3539273)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 15906709713) (lf 3449251)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 16980598971) (lf 139648446742556))) (node (node (node (lf 44533509529617) (lf 126458870415456) (lf 44533509529617) (lf 44533509529617)) (lf 3557187603) (lf 1135030266232406172) (lf 3408169)) (node (lf 50029725442067) (lf 68723570810909) (lf 9076870068535266394278) (lf 3490133)) (node (lf 811043) (lf 581699) (lf 2007267) (lf 3441023)) (node (lf 3288703013) (lf 6510223437) (lf 1139548160517701820) (lf 1335403)))) (node (node (node (node (lf 9592469058911473827845) (lf 105565196386356) (lf 9592469058911473827845) (lf 9592469058911473827845)) (lf 3288719375) (lf 14698569875) (lf 3219847)) (node (lf 3556941843) (lf 9002857885867424645268) (lf 140202833862863) (lf 3506485)) (node (lf 121506840682645) (lf 7084401006900703232156) (lf 8389501005) (lf 3457381)) (node (lf 2751782919) (lf 22012362822) (lf 17114783975) (lf 1335320))) (node (node (node (lf 11208417415) (lf 12885778496) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 3211535)) (node (lf 1677910035) (lf 136352328261800) (lf 123710025113761) (lf 3506497)) (node (lf 10551960982613844475918) (lf 1040447) (lf 17114718415) (lf 3309935)) (node (lf 1333088032240467976) (lf 1679437) (lf 1121531563521802424) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 9224371956933029675162) (lf 3359007)) (node (lf 10134634630) (lf 35738222026781) (lf 23891640356) (lf 3293515)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 130857723101360) (lf 3187075)) (node (lf 876591) (lf 7449862223) (lf 2072701) (lf 12080930868))) (node (node (node (lf 114909770817673) (lf 138553498501216) (lf 114909770817673) (lf 114909770817673)) (lf 12550840499) (lf 69825498701911) (lf 3522857)) (node (lf 120407060603027) (lf 106115557187765) (lf 9076870067985174806694) (lf 3424599)) (node (lf 1859747) (lf 1728707) (lf 2023651) (lf 9663873040)) (node (lf 4094009381) (lf 15101206735) (lf 69826438225983) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227e0a3832b06b1 0x1c3a450c389085d 0x12c4451c64f0eae 0xa542bd829e914b) (w 0x15ee05c8195052b 0xcfc453c5c90c09 0x22ae20884309153 0x178c456c5670841)) (q (w 0xd041a181f2915f 0x22ce2b386049163 0x10d245ac7670e35 0x3bc32586370df6) (w 0x17da45cc481116f 0x10d22fbc5fb0aea 0x2ac14545fb8902 0x10f245ec2731177))) (q (q (w 0x1bea45fc5a10946 0x230e36688c18ee6 0x2316274856d0555 0x18bc318872b0d56) (w 0x18be21a87010e06 0x1a8a463c3890342 0x232e32588c98ee6 0x9cc07588cd8552)) (q (w 0x22a2468c0ab119f 0x1d9c3b248d3890e 0x178c46bc70d11ab 0x33c07548d98962) (w 0x16042c3860c91b7 0x237e168810a91bb 0x192a470c1230256 0x239621888e39182)))) (q (q (q (w 0xaa2473c05901de 0x1aac474c6050ad2 0x1c0c31686310eee 0x15bc21848eb8dfe) (w 0x23be13982a891db 0x174c2f848f181b6 0x23d6208842291e7 0x1dc247bc5a10881)) (q (w 0x72c14c48f98ee6 0x36c21941cb853a 0x10c247ec41111f7 0x104406d849311d6) (w 0x10fc2c0844491ff 0x1116051828a887f 0x6c22fdc0c90bf5 0x164c4794901846a))) (q (q (w 0x20bc418883311e7 0x16542cb88989207 0x241e26884e4920b 0x1d4232cc7670cb1) (w 0x24262d587710ee6 0x1bba485c5d30be9 0x196a486c6fb0ee6 0x1aea487c69b0eae)) (q (w 0x15cc2e149118ece 0x171615b85c38b8a 0x18fc489c7610db5 0x165c485463f8752) (w 0x1dcc3854915861e 0x109248cc771122f 0x1d142b8491b921a 0x1d5c34d47458c6e))))) (q (q (q (q (w 0x247e15a85c2923b 0x248639587430e01 0x1bc2491c56b09b5 0x249e38689258ece) (w 0x10bc48bc9170df5 0x24ae38a87129253 0x244434c492d8d7e 0x1e9415b87b4925f)) (q (w 0x164c2df49318f42 0x24d63ab86f29267 0x24de3d082b10f49 0x181249cc5d30be5) (w 0x1dcc35c493b865a 0x24fe46486b8927b 0xd5435e891d0521 0x250e2c182989283))) (q (q (w 0xa9a4a2c25d03e5 0xdca112c229044a 0x1a8c153422984d2 0x2526139828c928f) (w 0x252e2cc859d10e9 0x25362ca85931061 0xd724a7c5890be5 0x9a42ad4951927e)) (q (w 0x16ac318875a92a7 0x1c2436f49558e26 0x255e0f083a90d12 0xa624acc59d0b7d) (w 0x9a41b5495b8502 0x257e18785f492bb 0x1bcc21449618b2e 0x446088865b0c5a)))) (q (q (q (w 0x196e0f086290d15 0x1d4a345c5790885 0x16ac4b1c6990ece 0x10ba4b3c94912cb) (w 0x15b426d49699166 0xc6c2cb85f492d7 0x25be2eb81f292db 0x7ca4b8c32106b9)) (q (w 0x1d9c34c4973840e 0x1ff442f801692eb 0x25de29285f690bf 0x1c5434f497988da) (w 0x1094146897b8dee 0x1c7c3a186f492fb 0x136c4c0c42512ff 0x261649384b49307))) (q (q (w 0x109a49ec93d0ee1 0xa3e14789878ade 0x1bda4c2c9850851 0x16642de49898e2a) (w 0x263615a85bc9317 0x17da4c7c26903ad 0x1d5c3aa49918a3a 0x26562d489938d7a)) (q (w 0x24943a9499786ba 0x266e10581f29333 0x1c644cec7730e49 0x26862e78604933f) (w 0x13124d1c5d508bd 0x11941de49a588ce 0x1a2634481e0934f 0x7524d4c5990b7d)))))) (q (q (q (q (q (w 0x11ac4b649ab835a 0x107c07f845e935b 0x26664cc85a6935f 0xd624d8c8b30861) (w 0x1a8c15549b3927e 0x24743b449b58c6e 0x26de3ab8768923b 0x179c15388c90ec5)) (q (w 0xa9a4dcc5c9065a 0x1ae41ac49bb865a 0xcb44d982a6937b 0x244648887649367) (w 0x1d9c33b49bf86b2 0x1af24e0c1bd0d32 0x1c1233cc6790eae 0x270e35684370c6a))) (q (q (w 0xa2a2eec5dd0b21 0x54c25849c58ade 0xea44898738938f 0x1c0c4b449138a6a) (w 0x1aac31686310eee 0xcb423f82a70d4e 0x1ddc3ab86fe9393 0x15bc49d842f0dff)) (q (w 0x272623f89c90ad2 0xd724e5c59b0b75 0x273e0a989cd8666 0x1c3c4e8c7570da1) (w 0x275625983a513a7 0x275e0d781c70ac1 0x1a9a4ecc5d30c19 0x27763bb89db8eae)))) (q (q (q (w 0x15824efc605054e 0x16c3bf49e18462 0x27963a7862093c7 0x7ca4f3c0030d0a) (w 0x229a4f4c3070632 0x279436e49eb8666 0x179a4f2c3a90006 0x9cc14449ed91ae)) (q (w 0x27c62b284d893df 0x1b3a4f9c47f085d 0xa9a4fac6f10ece 0xc740f949f784e6) (w 0x11b44d3431d8612 0x27e60c484da934f 0x189a4fdc9190c09 0x15ac26b46278c52))) (q (q (w 0x1bc438d84210c53 0x1dc446949fd8c56 0x28063b189ff8c6e 0x5ec0d74a038bc6) (w 0x281e3ba88d2940b 0x18b43bb85350c05 0x277c15384830d4e 0x1dec49584ac8d4f)) (q (w 0x1c0a504c8d3090e 0x28363558a0b8e2a 0x2dc4ad4a0f885e 0x28460c481bc92b7) (w 0x1092509c32d13ed 0x17542c84a158ad6 0x28660588422942f 0x175c1de852b03e5))))) (q (q (q (q (w 0xc742fb85f50baa 0xcfc153452b934e 0x18c4355819b04e6 0xe0c23f842f0e06) (w 0x27243d24a1b8822 0x1e8c2ca85bd0566 0x66c2cd83831436 0x14742ad4a1b89de)) (q (w 0x287e1f88560943b 0x1724501ca1d1405 0x9c424389de9443 0x1a9a511c5d50b22) (w 0xea436d861f0e72 0x1ec44ef847b0906 0x244a30fc32d0f4e 0x1814301847b0906))) (q (q (w 0x108437786370ee2 0xef41df861f0ade 0x1e9c3d887b31446 0x1bbc210461f865a) (w 0xa9c353c6a30c6e 0xcb430f85670ad2 0x8c451087b706fa 0xad43d281af0432)) (q (w 0x5ec27087a30566 0x13c427980430336 0x1eac2dd84390722 0x13bc2cd85bd1436) (w 0x1edc295879a8c3f 0x28863d982eb05d2 0x1e6c29589b90f6d 0x6ac51089b302b6)))) (q (q (q (w 0x66c0bd834d0572 0x288613982850f66 0x277a511c5c90bcd 0x28962e48487067e) (w 0x156c28e818909bd 0xa9c35186370e32 0xadc0d78231067e 0x9cc51087a51262)) (q (w 0x66c0bd837d0b4a 0x1eac1c884f30086 0x13bc2cd85bd1436 0x12d230fc7b90c3e) (w 0x66c4dc48d791ae 0x1bcc210856f05d6 0xbac2f387690c5a 0x14744a94a1b8b92))) (q (q (w 0x164c50087b692a7 0x6ba510c7b90c3e 0x14742ad823104d2 0x10c510817b0bc6) (w 0x1e942e484f309de 0x1edc2ca87a31436 0x187e3dc861f0b26 0x18dc17581531379)) (q (w 0xa9c0d986a31262 0xc8411a85c3035e 0x183430787a30876 0x5ec2d285750b2a) (w 0x179a4dec0430336 0x1e8c31b82eb0ec6 0x6cc15a86a31262 0xc8411a81af054e))))))) (q (q (q (q (q (q (w 0x16ec2de843b0c2a 0x15bc20887ab137a 0x66c0bd85a50ace 0x1bcc2104a1b8086) (w 0x179c510c7690c5a 0x10ec30685c7144f 0x24c43d182eb0896 0x12a42d281b3056a)) (q (w 0x16ec279861f1436 0x28a6277859b0b7a 0x18541f3843b0731 0x5ec1be81af046a) (w 0x13cc30f8a290086 0x28a6277859b0b76 0x1c0c31886ab13ed 0x1eaa515c321085e))) (q (q (w 0xe0c1398a2b137a 0x16543d18a1b0336 0x15d4306860f08f2 0x13cc30f859b1452) (w 0x24b41ac49bd89de 0xad43d14a1b8962 0x1eac0d784111456 0x183c21d8479046a)) (q (w 0x174c2dd85bd0c1a 0x66c0bd83830b26 0x26f43db4a298086 0x13bc2cd861f1452) (w 0x24a4258461f89e6 0x26f62b784209253 0x18ac35186f1054a 0x12c4385870d0c6e)))) (q (q (q (w 0x11e40cd814f018e 0x1bbc21442a58642 0xe62514c6a30c6e 0x10442174a2b86fa) (w 0x16ec21d84a4945b 0xa9430785750bb2 0x13bc254859b07ce 0x179a152c61f09e6)) (q (w 0x24bc1ac4a2f937e 0x14a41de492f8516 0xdf42b0855b07c2 0x6bc0f981c71463) (w 0x17642ed82350b7a 0x183430a851b0aea 0x10c0bd859b054a 0x12c2152c4f309de))) (q (q (w 0x82c2ac49ed93da 0x245c2584a338ac2 0x28de21d860c946b 0x28e62de85c30aea) (w 0x10ec51dc5750b75 0x10d251ec6150c1e 0x17642524a3f941a 0x1564519852c9483)) (q (w 0x29161f383989487 0x71c0d74a478c1a 0x291430a4a498462 0x292e2ed81f2948b) (w 0x275e4f0817b13ad 0x15824f0ca0d0555 0x22e21ccc39907c2 0x1b5245cc14f0192))))) (q (q (q (q (w 0x293e33e8a4d8e2a 0x3c432ac6350ca9 0x66c1398a2494a3 0x294e0b089cc944b) (w 0xfc43c280590741 0x178c28e855904d6 0x28062e483831402 0x280a52aca1f0969)) (q (w 0x165427984ef1402 0x294a368c6d10b92 0x254c50e881f0482 0x172435e87690bc6) (w 0x280605287c092a7 0x20cc4a9862d0da1 0x1b4627984ef0b2a 0x158438683f10969))) (q (q (w 0x5842f187650c56 0x20cc40f8a1d0b92 0x16f415a82b7038e 0x13cc277859b0da2) (w 0x254e2ca898c8da3 0x108a4c6c9350ed1 0x294e2f38a038ace 0x18b431887690dee)) (q (w 0x22f434dc69b0d3e 0xa37bc84705d6 0x251a310c6230c42 0x1fc0eb46238c6e) (w 0x1034109820f06e6 0x156c1f083c90a5a 0x225c2ef84a90ac2 0x289427982b704d2)))) (q (q (q (w 0x289437b84ef0da2 0x108a03fc6d10156 0x1da42b7862d0de6 0x18b634d85e70516) (w 0x1b4621489f50741 0xa32379c40d0ab1 0x8c41b746f7930e 0xfc42ac4947846a)) (q (w 0x15841e4852c944b 0x78c1188a578ab6 0x177c0bd8817035e 0x90450e84d694b3) (w 0x19f421081c10ad6 0x18ac31886f10e36 0xe8c38dc6cf0daa 0x28760cd8a5900ba))) (q (q (w 0x287252cc4870961 0x13cc27780430706 0x1fe30f82a500fe 0x1772152c05701dd) (w 0x1741d14a1d8836 0x2ac175862c94b7 0x297e120835c94bb 0x10a2530c70d14b1)) (q (w 0x18d433f4a63812e 0x299631a86ac8cff 0x18dc2b786a31375 0x6ac0f94a678842) (w 0x29ae055894894d3 0x29ac350c6350d41 0x279c0f04a6d8df2 0x29be05280f093cf)))))) (q (q (q (q (q (w 0x12d2538c51d0bc5 0x1a6c1454a7393a6 0x2ac53ac5690d37 0x78252eca5d05d6) (w 0x15b415346858d0a 0x29e64c6842294ef 0x1bba53dc56509ad 0x50c0784a7d93fe)) (q (w 0x1b7636e83a894ff 0x7ca540c2ff03e5 0x179a541c317060a 0x1bc43b284210ace) (w 0x274c1cf4a858c56 0x2ac4c24a87896a 0x28dc2dd4a899062 0x2a2251bc5930ba6))) (q (q (w 0x28dc4228161143e 0x6bc4a982b7038e 0x5ec51c8a3d046a 0xc544a34a1f8086) (w 0x56442387d70a56 0x225c0bd814302c2 0x2a1c1f889d6946f 0x22742c985bd146e)) (q (w 0x10c1c1837d143e 0x28de0f38344943f 0x287a544c04501e1 0xe4427984ef0b36) (w 0x1a643b3864c943f 0x2a3645a86ce9517 0x19da547c3c70ab1 0x2ac1464a91916a)))) (q (q (q (w 0x31c19f88d09527 0x14ac3e18159152b 0x164c0bd837d1082 0xd741208a54952f) (w 0x1a8c31b86b90e16 0x58419682731376 0x287c0d5819b152e 0x13cc30f839100fe)) (q (w 0x2944c24a5589de 0x275c3e083f1152f 0x207c0b085bd0a56 0x166c1be8a55105a) (w 0x13cc277804302f6 0x6ac2c9861f0722 0x164c15b85bc8a57 0x29544a9852a94ab))) (q (q (w 0x26ea295c59b09de 0x1b4a4a8c32d12a2 0x295632886d38e86 0xa0a500c0ab1401) (w 0x295407842838126 0x2a6e4fa84249533 0x1dc44dd85691275 0x12cc38586370d46)) (q (w 0x53c54a477182c2 0x18ac3788428953b 0x2a8635e835c953f 0x2a8e02e80590f05) (w 0x2a9607888a30969 0x1c5a553c0c70559 0x26ec35684b50c6a 0x10e42dd463584e2))))) (q (q (q (q (w 0x1ab646580f08873 0x164c554c59b0b79 0x2ab654a88069557 0x50c556805d0da1) (w 0x17bc4d389471402 0xdf4159828308be 0x6bc0f681eb0706 0x2ab62ea804302f6)) (q (w 0x18d43e180a50da1 0x17431a88088da3 0x5643e146358da2 0x269c31a86d182c2) (w 0x2ab415c82930bea 0x14941de85d50b22 0x10ec4eb855b07e2 0x66c2cd838306fa))) (q (q (w 0x7b42c9839109e6 0x10c0bd81af0462 0x1fc50f852b1556 0xa4e27784f10c3e) (w 0x3ba278c5690c09 0xa4c2dd452b9196 0x10e42c984ef0b36 0xa4e277859b0b26)) (q (w 0x2a9a21cc9250c99 0x186400146358d46 0x121c3b846198c36 0xd74120856107e2) (w 0x186e19681610d72 0xcb430d86370c69 0x287c27984ef0336 0x18d654e894c8c37)))) (q (q (q (w 0x16f41598a9d1061 0x287c277859b0c6a 0x2a9a30dc61b108a 0xa4c30d4635867e) (w 0x2112149c61f00fe 0xab455482b30656 0x10cc38186310d56 0x13bc0cd8383019e)) (q (w 0xa4c439861f0822 0x10cc46086968c37 0x18c620880cf14d6 0x194433dc7430cf5) (w 0x18c61c186308ee3 0x33c46d88e30865 0xe0c0b089a78822 0x21cc30d88310156))) (q (q (w 0x206a50fc61f0526 0x287c42282b70312 0x20c414988730c62 0x17ea30dc61f0c36) (w 0x186c55446318706 0x2784219461b89de 0x287e067827313c3 0x18dc325814f11b5)) (q (w 0x18c431bc0ab0df6 0x187c439861b129a 0x146c525461b8526 0x108c21c80ea8c3f) (w 0x292e21c84228c63 0x3ba555c0570f19 0x1fc30d4aad8196 0x186e3ab864e80ff)))))))) (q (q (q (q (q (q (q (w 0xd74075864f8d7a 0x2ac619582ac955f 0x28d623f8a3513e5 0x2922559c5d30c1d) (w 0x112c2dd4a4982f6 0x13bc2cd807f0b26 0x27ca03fc4a90526 0x2a2c14642938822)) (q (w 0x2ad602980f093e7 0x10ca55bc2730555 0x193c0774ab98ade 0x2aee02e80ee8c9f) (w 0x2af62e4832d145d 0x178a55fc0c701dd 0x3c2315c62b0eca 0x6240df4765814e))) (q (q (w 0x2b0e03380829583 0x2b0252aca5501dd 0x293e02e8a5b149e 0x1a8c562c7730ce9) (w 0x2b1e19f88fe8d47 0x1a6a564c0db13c1 0x27da34dc2f70162 0x25c2114acb8656)) (q (w 0xfec38984b4959b 0x283421947138e2a 0xc2c5404acf855e 0x291651e8a449503) (w 0x16f451c8575148d 0x6bc11a8a449473 0x2916021837d02f6 0x187a50fc411143d)))) (q (q (q (w 0x2b4628d85d91462 0x24fc1564ad382f6 0x2b4c523493f86ba 0x13bc5248a450356) (w 0x10c1be84f30b36 0xab446580ea948f 0x20ec063814d0156 0x1832569c49d104e)) (q (w 0x5ec0cd8ad315a2 0x183251eca3d0642 0x1eb424e84491476 0x6ac15b8a47147a) (w 0x166c5248a4512a6 0x1fc27984ef0086 0x10c1be859b1472 0x2b2a51cc4f309de))) (q (q (w 0x22f434c87670d4a 0x207415b884705d6 0x16ec2c9889d149e 0x1a661c1859b0b86) (w 0x1a642248a1f10e9 0x11241cc46998706 0x16540d785bb0462 0x5ec34c883312a6)) (q (w 0x10c3dc888106fa 0x13cc03f8a390336 0x269a1ccc59b09de 0x17aa277c0a502ae) (w 0x19fc0de44f39442 0x287e3b987188d33 0x18b251cc4931275 0x36c5674a3b85ee))))) (q (q (q (q (w 0xf242ad4a3d867e 0x14ac5534a458ac2 0xcb4523c0c70a57 0x2b461c8844a949f) (w 0x10d2569c05d0381 0x2a0256ac3890926 0x2b5e1b8836d04ae 0x22c256cc0a511e9)) (q (w 0x2b6e1b6837304c2 0xa5a4acc44912b1 0x82c2f98589040e 0x2b7612c8370840f) (w 0x1dda56fc43901d1 0x14042de4ae18eae 0x27d41d34ae38b36 0x2b9656f842493eb))) (q (q (w 0x2562573c145014a 0x26dc38e4ae98b2a 0x2bb624d843c95d7 0x2bbe20d84970879) (w 0x2bc622384bd0885 0x7ca579c91b1155 0xdca180c3010622 0x29e42f34af584c6)) (q (w 0x2486490843294f3 0x79c13f8197052d 0x2be60b4837295ef 0xe8a57dc7670e4d) (w 0x14cc4ab4afd951a 0x15ac2744aff8a62 0x2c0e28085c29603 0x10ca582c8c30745)))) (q (q (q (w 0x10441c488f5121a 0x2c2624988a8960f 0x1c04157856f086d 0x1cb42744b0b8d52) (w 0x1c0e381856d0e2a 0xa3e05882f7051d 0x1c0e2198703159d 0x2c2a57ac30b15e9)) (q (w 0x2c2e19f80db0926 0x2636213898d0bd1 0x1c8238ec7570e39 0x25fc26b4b0d8e2a) (w 0x2c4628e85f2961f 0x1caa394cae10e51 0x2bec378472b8e86 0xffc24d84ca8de3))) (q (q (w 0x101423484cc95c3 0x125c23184c695f7 0x1c9656287249627 0x13fa562c90d0841) (w 0xc844534b158706 0x137c57585e8962f 0x1bd434e828e9633 0x1c7e3a1871e851f)) (q (w 0xa6258dc23106e1 0x2c4426f4b1d8b12 0xa7c14c81810b12 0x66c1c184fa9623) (w 0x1d564db8754963f 0x17244dbc5a70bce 0x1bfe37f88aa9643 0xa52591c909114d)))))) (q (q (q (q (q (w 0x6ba592c0210046 0x224a0d7c235007e 0x287c37d4b278be6 0x13441c4843309b6) (w 0x287e04b82948df7 0x25ca4a7c94f052d 0x1bfc58449738466 0x25ca37fc0db0926)) (q (w 0xdcc14c829f04fe 0x1c5436a83a4853f 0x2c263ba86028dab 0x13fc594c5850c1d) (w 0x22c456e4b2b8b3e 0x2cb629c860c95bb 0xa597c3c90999 0x167c27b46278c4e))) (q (q (w 0xdc411d855e9663 0x127421f4b3384b2 0x2cde02d83a6966b 0x2ce616d832106d9) (w 0x10c259dc72709cd 0x2cfe2088b3d958a 0x23da5a0c4d109cd 0x2a6c1d148f7893a)) (q (w 0x1b0636186c09537 0x18325a1c40b0109 0x13442744b458976 0x17da5a4c389168f) (w 0x187c3074b4b841e 0x2d3e5868652969b 0x20256fcadf0851 0x136a01ec03b007a)))) (q (q (q (w 0x3a42b58653161a 0x2ea040c14515ce 0x7ca074c00d000a 0x2bca573c3130606) (w 0x1b0c3324af38822 0x28e62e48a388ccb 0x187a586c333132d 0x2d4630a86110a82)) (q (w 0x171c15483210c21 0x14542f94b538ad2 0xdb414c829f0b12 0x15f430a429f861e) (w 0x8340cb46138c26 0x5ec0d74025804a 0x960bc8024835f 0xe6a106c5170a95))) (q (q (w 0xe04269439b86fa 0x6c60bd81b089a7 0x65a296c5150a59 0x5e40cc419782f2) (w 0x152e0bd89008333 0x25ca141c2d50505 0x1434291461582f2 0x6a60b981a88a47)) (q (w 0x6421c7c377071d 0x143c29b419182e2 0x14d628785348a6f 0x2ac2480c0c915a9) (w 0xc64103497381b6 0x28c60f48a30840f 0x2bda51dc0b11475 0x5345274ad583de))))) (q (q (q (q (w 0x2bde2878afe949f 0x2c42040c0a50101 0x18940014aff8b2e 0xe30e80028c4b) (w 0x78200fc633003d 0x1a0c0f0461d8d02 0x78634381e08c67 0xb32117c68d045d)) (q (w 0x1b641d442cd8d5e 0x1a0e36d83a88d03 0xea2343c6df0751 0x1b8c1e243a98dc2) (w 0xf1637283c48d1b 0x15c2229c70708a5 0x1d242b846af8e8e 0x1b6e3a685708db3))) (q (q (w 0x197a2b8c74b0ae1 0x1d9c166465f8ee6 0x1a363b3868c859b 0x1aba229c76708a5) (w 0x1d0c32146af8ece 0x8be3a1822e8c87 0x194a36cc7570db1 0x1c5433146538e2a)) (q (w 0xf1638a83c48cc7 0x191232ec6c30cb9 0x1b0c00f46458d86 0x18763af861c803f) (w 0x18e2340c75f0d01 0x1d8400146398ec2 0x18ce3b086328007 0x19a2341c7610d05)))) (q (q (q (w 0x1d3c36346698e9e 0x78639e81e08d87 0x1b22320c7090c81 0x1c2437546c78e12) (w 0x189638486248d93 0x19b2343c7090d0d 0x1adc339466d8d6e 0x192635b86488ce7)) (q (w 0x1a5231ec6b70c79 0x216c00b46958d6e 0xece1d980168d6f 0x5a1bfc37f002d) (w 0xdd400b46df90b2 0xdf61be801686eb 0x5a1c0c381002d 0xee400b43ad875a))) (q (q (w 0x1b8640680168773 0x5a371c837002d 0x219c00b46e590c6 0x1c1e42580168dd7) (w 0x5a384c853002d 0x213c00b47158f52 0x1d0e41180168e7b 0x5a3a3c78b002d)) (q (w 0x541de40178f8e 0x1d263f483bc802b 0xef2005c00b0779 0x1fe43a440118022) (w 0x1ade3fc86b6877b 0xa0a269c17f09a5 0x1fdc36f428382fa 0xdd63f383748dbf))))))) (q (q (q (q (q (q (w 0x1b821c0c17f0701 0x1f8c37146e18fb6 0x1b9640086e48dc7 0x1c1a375c8050dd5) (w 0x1fd438447078fda 0x1c563cf87148e13 0x1d0a39ec7f10e79 0x1e043a347438fbe)) (q (w 0x5e3de80168e8f 0xd7a103c597040d 0x25ac1444749932a 0x279a3a6c1890e97) (w 0x1d3213bc27704ea 0x217a3a6c975116a 0x223c0058011002a 0x1d5e45a84d88e9f))) (q (q (w 0x1d7e19580db0551 0x1df43b0ca650551 0x1dce19f88f08ecf 0x1e062d489630515) (w 0x264c1ac478b84e6 0x1f1e19987a98b56 0xe2441447e985d2 0x140c29c855a8ff3)) (q (w 0x184411d8344901b 0x1882411c5d313b2 0x10c421a84190716 0x212e4ca889e906f) (w 0x213e17582f10f81 0x22aa429c3ff0989 0x31c154485991d6 0x218e10a808490b7)))) (q (q (q (w 0xd7a433c0bd0885 0x9c14b489f85b6 0x25ae56a827f12c7 0xdb4103823303e6) (w 0x2792103c29f06e6 0x10a214fc4150826 0x2a641d34993814a 0x2a6621c842893cb)) (q (w 0x2c460528ad581e2 0x136a539ca73074d 0x15ac14a8b558302 0x2d5e2148421012e) (w 0xa2a5acc925116a 0x2d6e4ba8925130e 0x17dc2fa820b12dd 0x18b653a862c8417))) (q (q (w 0x81a4b7c5d30c21 0x65a103c30f0b2e 0xa640138a75841e 0x17dc2fa8589052e) (w 0x9fc4b58298804f 0x2d76060862092d7 0x110a4d0c47b1341 0x2840784b5f8b0e)) (q (w 0x2d8e0d08b4096c3 0x7025b2c47d0961 0x23a25b3c0ef0546 0x2d9a5b4c33f018e) (w 0x189a5b3c67f0caa 0x3bc054809d0196 0x2740754b6b81e2 0x1243134b6d8182))))) (q (q (q (q (w 0x2dae5b68b6b00a2 0x11ec4d089190961 0x2dc613d82a896df 0x19ec3ac4b738182) (w 0x11ec2584b758b5e 0x2de62d0896e96ef 0x1d3a5bdc0bf01d5 0x2acc5bc83eb0942)) (q (w 0x15bc1544b7d8b42 0x23245c0c42316ff 0x3ac326864b124a 0x175c2fa4b83818e) (w 0xbf40f086b2970b 0x2e1e23c89d885fb 0x17d25c4c1a109d1 0x24e45be8b8b879a))) (q (q (w 0x2643124b8d8ba6 0x4400a86e28133 0x15a41534b8f8016 0x2e4e02e83a69723) (w 0x2ab219cc3390c09 0x32c5ae4b958092 0x2e5e332813c96bb 0x1c2c53288f911d1)) (q (w 0x17944484b998e2e 0xbe25cdc50d0a26 0xc841b746b18d62 0x2e7e28985e2973b) (w 0x180a5d0c5cd0bcd 0x10825d1c21d0442 0xafc14a4ba586f2 0x1a043988522974f)))) (q (q (q (w 0x14340fe83c11753 0x2ea62868ba89757 0x87410d8b911745 0x2ebe30e868e975b) (w 0x1a043734bb184a2 0x2ece1bb8a5a8dcf 0x19545dac05d157d 0x2de25dcc75d176f)) (q (w 0x144426c4bbb8642 0x16bc0a78bb8977b 0x2ed60a78bb49773 0x2efe12886950751) (w 0x2f0610e821b0559 0x2e7a5e1c21d054d 0x5c40df4b9f8a1a 0x7e42f54bc582e6))) (q (q (w 0x147c4fe4bc78a42 0x2e861708ba09793 0x178a5e5c5390abd 0x2e9a5e6c51f14f6) (w 0x53c2584ba78302 0x2f4601a84e8979f 0x2f4e110821b1681 0x2f5630985391111)) (q (w 0x2f5e02880a901e1 0x13643acc71f0eb1 0x13925ecc4d10b5a 0x1f525edc3db07be) (w 0x2f425eec30f061a 0x19543ae4bd18066 0x2f862d680ef17bf 0xa9a5f1c6210d25)))))) (q (q (q (q (q (w 0x14e42b04be58642 0x2fa626884d697cf 0x17d25f5c05d037d 0xc3c5f6c29d0b12) (w 0x143c3004bef8b2e 0x87c09f4bf18a26 0x2f7c2d7421f843a 0x2fb62cb8bec97e7)) (q (w 0x2afa5fac5390c25 0x13445e84bf78caa 0x2fee02e83a497f3 0x17925dec50d1779) (w 0xd625fec52103f2 0x29ec2f24bff864e 0xb84192835894f7 0x300e1fd83a69803))) (q (q (w 0x6fa4f8c9f117f9 0x149c0cb4bfd8342 0x62c02881c2980b 0x3026197835c980f) (w 0x3aa605c32b06b9 0x2fcc0754c0d8ca6 0x30465ba81c0981f 0x13f2609ca4d0eb5)) (q (w 0x3aa60ac5a10a72 0x25c5d34c17818e 0x42a5d3c0f10386 0x940cb8129000e) (w 0x4a605e843e804b 0x6cc32a867f174d 0x30663ae85ae974f 0x27f25c7c841171d)))) (q (q (q (w 0x120c3024c1b8782 0x143428884d6983b 0x30862e88602983f 0x2762611c0c70555) (w 0x149c49c4c258a7e 0x7ca613c5970632 0xf044574c2992d6 0x30ae3a08534915f)) (q (w 0x2ffa616c51d0ac5 0x91c3444bff85c2 0x443834c2f8486 0x30c643780150016) (w 0x274e25989d3074d 0x2e4a619c8f90c09 0x30d625a870f13a2 0x30de5d089111801))) (q (q (w 0x30ee23e8c3992ae 0x19e40e04c3d87ee 0xb6c5114c3f86ba 0x30d41eb8c3c9883) (w 0x22343fd8243048e 0x30f65dc884310ba 0x148461c819d1845 0x179c2f585690b96)) (q (w 0x232445a88d5179a 0xf5c1af86b90d76 0x6741948c3e9873 0xfdc61c82ef1876) (w 0x30f402e8c3507ae 0x210c42e888d0ff6 0x2edc38b4c359772 0xab25dbcc350962))))) (q (q (q (q (w 0x30d619580c714ca 0x227e360889f174d 0x30a25d3c4130841 0xf1c2f84c2993d2) (w 0x8cc3a785250abe 0x276430784a10946 0x174c6138c290a82 0x226444787fd0b42)) (q (w 0x1af41ac4c29920a 0x2843124c398c36 0x24ec2e882fd185e 0x2e540788243048e) (w 0x227c47c835916e6 0x1c2c3608a650caa 0xcb424384b10e2e 0x17415f8c291136))) (q (q (w 0x22343fd81b3050a 0x2edc421887110ba 0x31c52a489f9772 0xfdc5df4a55874e) (w 0x2f1c5e084b507f6 0x186c46a88c90e1e 0x1214077864d0c96 0x217444680c708fa)) (q (w 0x2d425dbc05d069a 0x2f2c4434bbf9162 0x178c0d083f10a3a 0x1c3c5a981c1096a) (w 0x186c46a88c90cf6 0x3bc326864b0ca2 0x1c9639281c09797 0x14e444381a116c6)))) (q (q (q (w 0x31c5e54c298a5e 0x2efc131805d176e 0x226c43885a108f2 0x2ee444f87fd111e) (w 0x2edc6138898976f 0x223c3fe8479177e 0x227c44d88710b42 0x1b4c1d34bb79772)) (q (w 0x3bc1fd8bcb8ca2 0x7f40fb89f09877 0x1a0a4f8c8d5116a 0xcd4348813d01f2) (w 0xfdc4f88bb104a2 0x87c25783fb07e6 0x192c30d865f0e1e 0x1fec06380ef0c9a))) (q (q (w 0x1741a6885d111a 0x9644588b4c81f3 0xe4427f421f84c6 0x14a42c285d90e9e) (w 0x223c3fe8bbf0c1a 0xe0c1d149f18b42 0x1d3c29488b11656 0x157c4f884a10946)) (q (w 0x66c0d083f1110e 0x1b4c38781c1095e 0x87c328861b0cf6 0x1ff444785a11852) (w 0x3e602e80f9157e 0xc3c61388b11719 0x2edc07c8899120a 0x21c444787fd1136))))))))) (q (q (q (q (q (q (q (q (w 0x6fa07cc89f1772 0x13440d084db1522 0x27c624380f8913f 0x1742578bf70e2d) (w 0x190439f8534969b 0x6742b4806f0c12 0x18d415480310342 0x197c46488f9027e)) (q (w 0xcfc06380ef0c96 0x27c45a683fb07e6 0x13a2018c05d01f2 0x6842688b6307ba) (w 0x2f41c1843e81f3 0x3bc46586348c83 0x13d411b81f293e3 0x149c2c285d709f6))) (q (q (w 0x12ba5a6c5f70bea 0x31c4f84b8d87e2 0xdaa5dbc1a113e3 0x27744694bb98642) (w 0xc2614c63517ef 0x26fc5114031829e 0x30f64928420937f 0x18845b588cb16e5)) (q (w 0x2b52465c6dd0752 0x2a1435d4b6b812e 0x27a429385f29887 0x10406f4c4583e6) (w 0x2f5c3104c47887a 0x2c62624cb9516da 0x2c660c282ef0a42 0x13da625c0df0885)))) (q (q (q (w 0x140429c860d0b0a 0x18342c284f4989b 0x1404626853900fe 0x3146532872e989f) (w 0x1a1a517c2f1145d 0x1b72629c48308f6 0x277a23dc48308f6 0x2e6a4efc5d104f2)) (q (w 0x2de45b3876b069e 0x307c44a87230e3e 0xd525b3c32d0642 0xcac52346798cf2) (w 0x315618d8bec9737 0x2f1462bca9109b5 0x70a5e2c17102ee 0x1b1c3198c2f030a))) (q (q (w 0xe8c1f9838f0d8a 0x194433d86d31726 0x2f1419182a301de 0x1b1e0cf819d0342) (w 0xfcc1fb80a91195 0x232e5b78a7315aa 0x1b4c52d4c59978a 0x10841c786f518b7)) (q (w 0x2a4001829f0d8a 0x2b541f983f7013a 0x2e6c0cf81a114e6 0x6d426d4bc5978a) (w 0x1b3c36088b506ba 0x2f141bd8bb30dae 0x2252363cb9b0d8e 0x1c6462688f90c06))))) (q (q (q (q (w 0x143c60f8b671106 0x66c0d086c70a26 0x1b1e018859d1736 0x162418b8b6b0539) (w 0x1f0c3f1861116a2 0xc8452343179622 0x227c0c08317148f 0x16742ca8c4f107a)) (q (w 0xc5c4f88846862f 0x18cc0c284da862f 0xe3c27d86c5099e 0x2e4c1d183f30706) (w 0x193432888b50da6 0x66c19b82a301de 0x232c0cf819d0342 0x20f42808c4f108e))) (q (q (w 0x20fc18b81a1033e 0x167436387e1106a 0x219a151c05d0062 0x1df430343178706) (w 0x219e45a8c1e8d8f 0x11e406388a501dd 0x232e18d8978914b 0xa8e02e88a50545)) (q (w 0x13440d0872509d1 0x1aac32980e68e4b 0x1dc63b880ee81cf 0xcb462c48a58382) (w 0x32c0cf852a96cf 0x2945c14b6796ce 0x98c12c81f296d7 0x146c3068896978b)))) (q (q (q (w 0x5f40bc8296989b 0x60450f8ad498b3 0x3bc5ac864c98bb 0x145c6264c5f818e) (w 0x2e4c1fd8790989b 0x19443e686d302ca 0x31c4f880ef0342 0x1745888bc506e6)) (q (w 0x221462e889e98c3 0x25ac62c805d18c2 0x2edc3e64c5d8366 0x3174186805d1622) (w 0x318661388b098bb 0x25c631c5890535 0x150456a860f0302 0x1ef40f988b1113e))) (q (q (w 0xc2c3eb87cd0fa2 0x2c4462f830d05fe 0x1d0429b4c5f80ba 0x16f42808c5e98cb) (w 0x16742ca82a30566 0x16f42808c5d0062 0xa8c159859d0b2a 0x5941b942a38062)) (q (w 0x317e362838e98bb 0x319e05e8383088d 0x31a64f685c70c1d 0x31ae5ac82db1509) (w 0x1e52636c26d06e5 0x53c1514c6f84da 0x1ae446482a88547 0x2446488835e98e3)))))) (q (q (q (q (q (w 0x10a2550c61b1541 0x14642694c73924e 0x31de0d08c2898eb 0xa6263cc1a1187d) (w 0x6840de496392c6 0x2e2e5c5893898f7 0x180263ec41d06fd 0x180248cc4b11232)) (q (w 0xacc2df4c7f8b92 0x114431f806e9903 0x12941fd83f307ee 0x4fc1c183e7074a) (w 0x313c29c847909fa 0x67c32f86d310d6 0x19440cd81a1033a 0xcac077852b0c96))) (q (q (w 0x21b442484a9018e 0x1be2cc805d02c2 0x183a09fc53f1485 0x1bc41c463f8a82) (w 0x44a037c2a30062 0x6845cd465f8cba 0x21ac41c805d02c2 0xa8c03780310a02)) (q (w 0x21241968b6680df 0x21d402e816110da 0x1be151883900de 0x21aa5b3c5990b75) (w 0x16f42cd894b18ee 0x1bc15982a30b2a 0x11e46344c778062 0xc2c5408bbf0a82)))) (q (q (q (w 0x87a634c36b05b6 0x16645238c690aaa 0x291e15987ed10de 0x6845238c2910e9) (w 0x31dc280886b00ba 0xc4151806f029e 0x258c6028296948f 0x30162be85830be6)) (q (w 0x16fa351c6a3037d 0xc3c6028c298896 0x6cc2548a4710e6 0x1bc15982a30b2a) (w 0x1b2c1c740318062 0x291e02c8c028547 0x300e1cf83db0965 0x300a634c66d0321))) (q (q (w 0x9146044c0387e6 0x320e052842298ef 0x12d2642c9550961 0x2f4c1ae4c8792aa) (w 0x147c26b4c898652 0x31c19582a89917 0x12ca647c56f191b 0xe7a648c3f3090a)) (q (w 0x2f6c2594c93871e 0x32564c4842097b7 0x2ebc1274c978e42 0xca40d282a6975f) (w 0x326e0d382aa9933 0x1a24342862516ba 0xf641ea84e4993b 0xd7a5edcbdb193f))))) (q (q (q (q (w 0x128421e4ca18492 0x329610081909947 0x2e92653c7530b55 0x31c5584ca99332) (w 0x32ae05484289563 0x159430b852f09cd 0x23544ce85e70b8e 0x32b62d387530ea2)) (q (w 0x13da657c567136d 0x16642fe84f50732 0x32c617585e48733 0x13b4659c3e90735) (w 0x32d6048810a89db 0x11ce23b83af08e5 0x57c23bc3fb0965 0x32e63578774996f))) (q (q (w 0xd1e1a381eb0691 0x329a1a4ca750be5 0x15ac4c64a7598d6 0x2624213498d8aca) (w 0x135c2b389809977 0x87a4c0c98d0bd2 0x27524c6c59f0a72 0x245c2184cbd8712)) (q (w 0x154449c49178962 0x2acc2a08ae706d6 0x32fe29385f68aa3 0x110c22083e70735) (w 0x330e2ce841d1983 0x331657a88b106d9 0x228246bc8d70bd5 0x1fc27b4b019602)))) (q (q (q (w 0x12042594cc789ea 0x2b144504cc982a6 0x2b163a885a69143 0x19261f986490751) (w 0x1542665c99d1691 0xfc42af4ccd98c2 0x27ee4fd84b0999f 0x170a668c2011751)) (q (w 0x19a436e4cd38896 0x1b3a66bc19119ab 0x16644b74cd996b2 0x3376394860299b7) (w 0x109266fcb0f0849 0x2f1c1af46298c52 0x180a671c2ef19c3 0x339e2e48ce59212))) (q (q (w 0x169a674c0cf0865 0x266421047598eb2 0x8a6158822899d7 0xdcc1b682d30c29) (w 0x33be4928ba499db 0x16ac678c8c90ea1 0xa2a67ac2a919e7 0x303434f4cf784e6)) (q (w 0x110267cc28b181b 0x167422d845901be 0xbac2fa886099f7 0x1be435088bd05b6) (w 0x16dc3d380ab084a 0x24467d45b786f2 0x116c22e85b70882 0x16de2ce845708b2))))))) (q (q (q (q (q (q (w 0x1f140a2805d1621 0x115c22c845d135e 0x1bd43698bb288af 0x11761bc80ab084a) (w 0xadc3d38cfd9016 0x33ea2dbc5b7106a 0x1e9c15a880b08ae 0x2e9222bc5b71042)) (q (w 0x58406380ef0872 0x115c224884d00ba 0xad441a87a71016 0x115e2db88210566) (w 0x53c0778c5b0ca1 0x11244268377018e 0x2c422dbc7a700ba 0x2a640754b1182b2))) (q (q (w 0x33ee052815918b7 0x110467fc09101bd 0x340622d859d08b2 0x4f2681cc3d0d75) (w 0x121c3be8665067e 0x16dc6804d0591a6 0x75413387889a0f 0x1982684c04500b2)) (q (w 0x53c09e80ef0c36 0x3424063833f090e 0x111c1cd850500fe 0x112442687a719fe) (w 0x116422d83b501e6 0x341c40584570b3a 0x1b0452f46619a02 0x10a402286f903aa)))) (q (q (q (w 0x297e0b080a51622 0x2084430831b0af5 0xdd40638a951a0a 0x1fc52f87c501fe) (w 0x33fc223839b0a0a 0xed407987a702c2 0x115c2ce845908b6 0x20d41968d071016)) (q (w 0x112468040ff8cc2 0x3aa07fc0ff109a 0x313c1cd44578caa 0x167422c83b50cc3) (w 0x112442680ff10ca 0x33fc22340ff9a02 0x116422d859d01fe 0x116e67786fc81ff))) (q (q (w 0x9cc3af4a5f99d2 0x341605180ea9a03 0x202a683c16101d5 0x342615a80ef00ba) (w 0x23aa685c0ab0849 0x202a686c47f065a 0x140428388511712 0x1cac687c37b06ee)) (q (w 0xddc22d88fa9a23 0x344e42488fb86f2 0xddc67440ff81fe 0x25ec1454d1586f2) (w 0x245a68bc0b11432 0x346606d84810292 0x3fc68dcca910b9 0x2b164608ac481ff))))) (q (q (q (q (w 0x2cb268ec40b0991 0x2e5c3824b2d8b3e 0x2e5e1bc8377086e 0x184a609cc130745) (w 0xdd268fc53f093e 0xffc690c0150016 0x3496058828a9a47 0x2e22693c3150bed)) (q (w 0x348a694c37b06ee 0x33b414a4d23880a 0xb44186810699db 0x33a2695c85719da) (w 0x29462d4ac5958a 0x31c19082a89a5b 0x34c65328c8c9a5f 0x1c12699c5d31359))) (q (q (w 0x24945304d358ec2 0x54c530c3790842 0x344437a4d37906a 0x34ee1bd89f89a73) (w 0x24a234cc6990e45 0x202c018853f170e 0x258c5c582b50016 0xde442b83770636)) (q (w 0x2e1e2e985990b26 0x2ac5c5c0c718b5 0x5845c388211a7b 0x20d469b88650f4e) (w 0x171c3a24b87820a 0xb6c2fa837b06f2 0x1be437786a1117a 0x164c1bc80ab084a)))) (q (q (q (w 0x175c0854d3784e6 0x2e1c1ba4d3f8bea 0x2e1e07f8ca910ba 0x237c2c9846b1a7d) (w 0x33c0ab8d2c91bf 0x213446f81049a5b 0x32a442e80ff170e 0x237c16a810a91bf)) (q (w 0x46467648df81fe 0xa0c4af82b30172 0xa0e18a85930b12 0x42a5c3c2b312c5) (w 0xc5408c836d05a6 0x33b618a85931a7e 0x1be435081891525 0x1e9c40580ab084a))) (q (q (w 0x20841398ced056e 0x215c18a8283170e 0xdd42c980ff06f2 0xa0e654885d11be) (w 0x2572549c4010995 0x1a843914ced856e 0x13746a0c28d1a7f 0x33b4405837b0312)) (q (w 0x28c2c985f30a3a 0x2e1c41087a704e6 0xb5416882d705a6 0x237c14187c50212) (w 0x21742c980ff06ea 0x51462d41099952 0x1f143d380a5018e 0x8cc4cd40fd81fa)))))) (q (q (q (q (q (w 0x215c3f3836d06e6 0xa0c08c81068507 0xb5605589a68507 0xacc15b8cfd1041) (w 0x17cc07e87a70506 0x12c207ec5930bea 0xcac141c0c71732 0x213443288df82c2)) (q (w 0x266e23c849b0946 0x111c2248ad109a5 0x167442b899b0882 0x266e2c985f489a7) (w 0x164c2ce84d30b21 0x24c0488095106a 0x134e3d38857002a 0x24e40b08a6110c9))) (q (q (w 0x266c23383cd109a 0x20d42c984d30f4e 0x56c51a886489a7 0xf3442687c51272) (w 0xde41bb846708da 0x31d24cdc99b0b26 0x16642c8860d0a8a 0x24a451a847910ca)) (q (w 0x54c2c9837906ee 0x269a494c093012a 0x243c0894a35814a 0x28d43d3490f8516) (w 0x213423587c5028e 0x164c2fa83771252 0x134c424899b002a 0x3f642b80fd106a)))) (q (q (q (w 0x134e3a286970515 0x124c5cb814d0f4d 0x24a619680f301b6 0x126c00a8979020d) (w 0x24a442484490882 0x24a6048809510ae 0x199409e80c70f4d 0x219424386050efa)) (q (w 0x24a44268153109a 0x199643280f3065a 0x216a494c2b30531 0x1abc352499b84e6) (w 0xdec1bc87a71336 0x29944784a6184e6 0x208419f8a60972f 0x219433288351252))) (q (q (w 0x15f42e385d70ba6 0x24c046859301fa 0x24e18a8106811b 0x264a07ec3791a2d) (w 0x198c34f4665924a 0x31c0a688bd027a 0x41c18d88210656 0x254079844108f2)) (q (w 0x167416882db0122 0x46c69b8820820f 0x197c37c411b8636 0x46c3e280a51326) (w 0x41c224884d02a6 0x1f12083c2db01e6 0x22f4410831b09de 0xddc68a87050d42))))) (q (q (q (q (w 0x41e083884905b6 0x1e9c08380931069 0x3fc084808d05a2 0x243a046cca910ba) (w 0x24e13982f70146 0x1d12083cb6710c9 0x183441085c704e6 0x3444694880b12a6)) (q (w 0x214437786f5133a 0x111c1f48391174a 0x16741bd83790946 0x219453e8ba48213) (w 0x32a442e8cff0212 0x4260468861109a 0x46e35782731041 0x237209ecc7106b1))) (q (q (w 0x202a277c4a30a7e 0x258c15a87a700de 0x179c41082db170e 0x26243a2876d04e6) (w 0x21942e48ba50dde 0x163c20e837f09de 0xde43f381090af2 0x2134654885d06f6)) (q (w 0x426424808d10c2 0x25604a8661088d 0xb5e16b82d30c21 0x32d404a44ef8b3a) (w 0x234c43284ef0216 0x1bbc47c88490b3a 0x256430884d174a 0x1c34258814f0f4d)))) (q (q (q (w 0x11e44268ba5124a 0x92c1ae4095812a 0x3fc08480948217 0x23ec0468ca910ba) (w 0x42642b8d22812b 0x21241958a0f11e1 0x11e41bc8377093a 0x172465c89ea89df)) (q (w 0xde423c84ef10ca 0x296a32fc27306f6 0x34a4330c72d149a 0x141c47dc80b0fcf) (w 0xacc08d490f86ee 0x1cac3bc89eb106a 0x17241bd83790e4e 0x208432f88348237))) (q (q (w 0x34a440582b5056e 0x20d208dc4790236 0x27ac41080971a56 0x24943bd8273084a) (w 0x10bc37e8a0b0d5e 0x170c22484bd1092 0xde41bb890f0236 0x46e23c85c906f6)) (q (w 0x28b41398a0b0ae1 0x11242ca88491042 0xde41bb8b0315c6 0x39468444bd86f6) (w 0x109413983a31042 0x195449286af0da6 0x33c38286fd0e02 0xddc2248849085e)))))))) (q (q (q (q (q (q (q (w 0x3962e4837b06f2 0x1c6415b8d3b1015 0x9cc32f8745106a 0x3942dd85951042) (w 0x21442cd8501097a 0xdec1bc84790236 0x297c42440e58b92 0x46e1bc83770892)) (q (w 0x2c0c28388fb10a1 0x12f61bb811b0b86 0x166c32fc5010b75 0x23ee1788abc8ef3) (w 0x24c41082b3106a 0x13140a181190f8a 0x12f408d80f30996 0x10da049c10901ca))) (q (q (w 0x3fc04940e5819e 0x1e9c04a8ca910ba 0x392046c08d10c2 0x266a049c37906ee) (w 0x1b6c53280e5867e 0x17241bd837904e6 0x3fe0b484c881e7 0x345208cccff11ed)) (q (w 0x2ac08c88491236 0x1e9c1bc85bb0af2 0x25404688650b32 0x246a08ccca910ba) (w 0x11244248d150156 0x6246a0443786f2 0x141c40544bd9a76 0x10dc08c80ab097a)))) (q (q (q (w 0x2543d3882104e6 0x214208ccca910ba 0xad440585010fce 0x10de2ca837712b2) (w 0xddc3968a0b19d1 0x10dc4248d0f06f2 0x33a44618bb2886f 0x254c224880b1092)) (q (w 0xde41bb84370b76 0x3ba21bc5950b32 0x10dc08c44bd829a 0x2543d3808d10ca) (w 0x1cba046cca910ba 0x25669481a1186a 0x110208cc50110a1 0x2e92020c43d0082))) (q (q (w 0x34a408c44379a72 0xd7236dc99d0233 0x283e195890f82a6 0x20d452fc1611a79) (w 0xadc410884d0f4e 0x16ec2de89530892 0x1e9a530c5930b3a 0xddc530880b0fce)) (q (w 0x298617588bc8fcf 0x254c15b8821106a 0x202c37c86a10b7a 0x2e94377899d1a52) (w 0x17862f084d694fb 0x208445e82730e8a 0x1bd42ca86a10e3e 0x2e9453e86f90dde))))) (q (q (q (q (w 0x16741bd83790f4e 0x2e962ce85ba94fb 0x1f9c4304c718b26 0x16ea3f3c43714fa) (w 0x2e9253ec59d0892 0x254c4104ba58aee 0x16740a78a95196b 0x202c0d68c1510ca)) (q (w 0xe5c5d287a70b6e 0x16de2bb8a7d109a 0x1b3a5d2c5790b75 0x1741d18c1599de) (w 0x6b440583770f4e 0x21441cb85b709f6 0x167404684370fce 0x10de20284cc811b))) (q (q (w 0x342a2dbc59b189d 0x14e41cc47e786f2 0x3ba627c5770733 0x16544944cb980b2) (w 0x2360468d129253 0x33d24e4c1a11391 0xbdc1454ced8ad2 0x2360468d1a99df)) (q (w 0x33f62be85870081 0x33ba597cb2f0bed 0xcfc5914cef84e6 0x343e0a683589a17) (w 0xc3c1144d138656 0x42600881089a47 0x16b43ae80c708ad 0x34860088d2088af)))) (q (q (q (w 0x4261ff88570211 0x18d2690c8571a41 0x8cc2af4d2b94ca 0x34e624b89a29a6f) (w 0x34ee24b849b1a41 0x117a69ec32d06ad 0x3f26a0c4990bb2 0x218407ec7c505ee)) (q (w 0x1dca6a1c46708d2 0x24ba3b9c0db1386 0x141c2e149c385d2 0x167428385ba9a8b) (w 0x24c0678d349a8f 0x351c15c4d4984e6 0xcb46a4884912b2 0xa141a684ef10ca))) (q (q (w 0x11e4654885d0f4e 0x266c02b80e689df 0x31c4ac82b71016 0x39c6a4884881cf) (w 0xd9c48540e788f2 0x39c19f88651352 0x5a43c487c50146 0x50c277883502d6)) (q (w 0x164c23384c5099a 0x39e654885d0f4e 0x212422dc45b0125 0x11e40798865093a) (w 0x39c6a184c510c2 0x129a073c7a704e6 0x165415989591352 0x1e9a079c3af0756)))))) (q (q (q (q (q (w 0x192c684445b88b6 0x31c0a6880b0db6 0x16744ac85bb056a 0x3cc41a845b1092) (w 0x3ce23c85950f4e 0x202a22dc069024d 0x25642dd82b50232 0x267468a88490b3a)) (q (w 0x29421386ef1182 0x3cc26284690f8a 0x1e9c07388210b2a 0x39e654885d06f2) (w 0xaa2079c1690571 0x118c07e44a7865a 0x13be19f860881fb 0x1ddc07e84c508f2))) (q (q (w 0x348443285c90db2 0x9cc297853b0a72 0x164c41088611486 0x166c28085bb0b2a) (w 0x1b661bd837910ae 0x126436dc77310c9 0x1dce23c837906ee 0x1dcc690849f0db5)) (q (w 0x212423c837906ee 0xcb408346db9a76 0x299439582ad0232 0x33c04987050e02) (w 0x202c3d388350342 0x20842ca82b50566 0x11e469d88490db6 0x1e9c04a88348127)))) (q (q (q (w 0x25615a82b31016 0x28c02b86ad1845 0x6840b587c50f12 0x50c40582b901e6) (w 0x3ce3d3882104e6 0xa2c2c982eb10c1 0x1be442486a114fa 0x20d40558427134e)) (q (w 0xddc3d380f3056e 0x50c654885d06f2 0x27e2079c82104e6 0x141c4058d29133e) (w 0x132c04a882101e6 0x1b64428837b0126 0x24e654885d01ce 0x26a44248b0b10c9))) (q (q (w 0x27e4410859512b2 0x684393872b116a 0x170c283880b1a52 0xddc36c88510126) (w 0x39c654885d06f6 0xfc460a83a08127 0x25602e83770126 0x1e9a073c41b0081)) (q (w 0x9cc07e4095812a 0xad43b9882081e7 0x34ec42480fd9a8a 0x117c0798860820f) (w 0x15d42bc85931042 0x23428385bb12a6 0x1702079cca910ba 0x41c07941198a0a))))) (q (q (q (q (w 0x2544058ca910ba 0x28ea079c0930212 0x21843e288210b92 0x170c2308463056a) (w 0x234084850708be 0x15f404a880b0126 0x3cc2cc88650b02 0x3482046cca910ba)) (q (w 0x212404683e301fa 0x25440580f30b3a 0x10140498ca910ba 0x46c3d3408d8126) (w 0x236654885d011a 0xa62049ca650d8d 0x208204ac5830b66 0x1e9c3f3844b123e))) (q (q (w 0x1024034808481e7 0x249421580f281fb 0x34543808d110dfa 0x202a079c08d0f4e) (w 0x1c0436980f31766 0x3b2079c7a71a2a 0xacc2de41078872 0xc441041098b2a)) (q (w 0x23442680f308ba 0x1f9c65a411b8f4e 0xadc1b9437b8a0e 0x3c40a18161106a) (w 0x195445e80ab05b6 0x1e2413586f90d42 0x1bd436983a107f6 0x3cc424859d06f6)))) (q (q (q (w 0x23442683770f4e 0x141c65a811b1016 0x21242ce811b1016 0x141c4a9408d81e6) (w 0x66c55888348743 0x6040eb81d1056e 0x9ac1d0882114d6 0x23402280590f12)) (q (w 0xdec37c8a650d42 0x167408d880b0a0e 0x346c3d380f31092 0x3ce1398444811b) (w 0x46e42a87e5175d 0xd620e8c1b30a11 0xe6c21e437b82b6 0x11760a98358884f))) (q (q (w 0x14da2d9c41b0881 0x164c2de45c1844e 0x1b1e62785bc8d5b 0x1ab236cc1470fd1) (w 0x127430646db8a02 0x1dde24f8c248ee7 0x4fa3c4c31b0539 0xaaa09fc3ab07fe)) (q (w 0xe5c63e47a791da 0x1f162d1843f0882 0x13d23f2c2531289 0x6dc1d147e78b3e) (w 0x13f23f4cb490712 0x255a428c5390b3e 0x207a42ac337067a 0x29405587c312da))))))) (q (q (q (q (q (q (w 0x25162e488d8923f 0x246251dc31b0f85 0x2cc31349198b92 0x5438a4b0b813e) (w 0x2ebe3d9800b0022 0x2ece230841b1a71 0x33c60ac8ed0551 0x7ca612c8c11192)) (q (w 0x17d42f88213059e 0x31f60a28d04989f 0x328a13bc2770515 0x179a651c5a10836) (w 0xc542f94ca985ea 0x22aa65ac5770b0a 0x10446744d058902 0x1aac3ce8d099416))) (q (q (w 0x200c3f989bb0712 0x5d40b985990b36 0x1aac50588aa9a23 0x346e47880db1a2b) (w 0x1fba690c5390fe5 0x104437d4d2992b2 0x18be1c4862e8df7 0x34e60b985050fe6)) (q (w 0x18ba69dc5010211 0x30e4075462f890e 0x248649084e89873 0x350e02e83891171) (w 0x5dc0b9838909d1 0xbc40a387a89a8f 0x5dc0b884da9a93 0x353623c8cac9a97)))) (q (q (q (w 0x2f7e2d58bdf01e1 0x24e26a7c05701e1 0x12744b74d518a4a 0x33c41554d538b42) (w 0x35560ba81730b5a 0x355e15580cf0fd5 0x35563ce80c71aa9 0x10441908389159d)) (q (w 0x1fcc26180cf06da 0x166c2e1895f0fd6 0x424159857d0b3a 0x165c0ba8173061e) (w 0x257e6aa87fb0f3a 0x25642de8d110fd5 0x1eec0ab8a6e959f 0x26ec40185d3135a))) (q (q (w 0x19d433e88c90ca6 0x5c40ba8173037e 0x1e7456782b50fb2 0x1fec2cb895f0fc2) (w 0xad43ec805d1aaa 0x165c4af87e1159e 0x1eee6aa87fb0f3a 0x6fc33a88c91561)) (q (w 0x1e740b8817300ba 0xacc4ac8d5692bf 0x19d4464895f0fc2 0x5d40b9805d037e) (w 0x1fec3ce859702e2 0x3424396495f9aaa 0x1fac537cb490712 0xad428289590fe6))))) (q (q (q (q (w 0x1fec3dd895f0fb2 0x165c0b9879d1aaa 0x200c31787f28f77 0x18be0b985990b36) (w 0x336c5328321055d 0x11fc5a488030e5e 0x141469c87f308f2 0x5d40b9862f0b7a)) (q (w 0x1fbc15a8597019e 0x141c2de462f8f76 0x18bc3f5859d12bf 0x2d22317c2b50b2e) (w 0x1e72567c7010e56 0x282c149462f8c5e 0x1fcc1c48d470e5a 0x16742cd88030fd6))) (q (q (w 0x2e6a149c5bd0b32 0x1f840b0817300ba 0x1f64149879d0566 0x165c3dd87ef0c5e) (w 0x14046a387f28527 0xa4e14986a90e56 0x5cc14980db0555 0xc43ce429382ea)) (q (w 0x18bc3ec87bb0fde 0x35543fd42938526 0x2aca149c2930c5f 0x1fee29c87bb8b3e) (w 0x1654684c50114f9 0x200c1c18b349a23 0xaac4dd84e9017a 0x5d40b988c9133a)))) (q (q (q (w 0x19d45f54b3582ee 0x112468887f3166a 0xad43ec817102e6 0x1f863ce82b30fc2) (w 0x1fba3f9c9dd0c05 0x1f643ce87e100de 0x1be21582b50566 0x185c3f0c587088d)) (q (w 0x2cd622489a88fdf 0x16f428380310fb1 0x167421585950f3a 0x16540378d2900de) (w 0x5d420886ae80df 0x1ffc2e4817782ee 0x33c15586a50526 0x5cc03787eb0f3a))) (q (q (w 0x3484306429382ea 0x11e467485c70712 0x1664455841102ee 0x282c35282931006) (w 0x1e7406782ab0d56 0x5d40b9806f0fd6 0xfec25a406f8c5e 0x5d605e844682e7)) (q (w 0x2a020bbc15501e1 0xa4e6628af515ba 0x18be27b83e91455 0xa223ecc46b0be9) (w 0x150457347eb92ca 0x200e1f184cc8fff 0x1b1a4b2c14f0965 0x14041cc46c78a02)))))) (q (q (q (q (q (w 0x1a7438f8d4a8733 0x1f743ce817114d6 0x33cc4fb406f80de 0x1e760228a7e82e3) (w 0x25e23eec467165d 0x164c49c4a7f862a 0x2cbe2cc810895bb 0x331a363c59f0d8d)) (q (w 0x16545c34beb8b36 0x2562b98094970f 0x31da661c00d1985 0xedc09f4c7782a2) (w 0x28be0ad8a2e827f 0x9a602c5731809 0x56454b40278b2e 0x31162cb8c44952f))) (q (q (w 0x13e627c857f09f9 0x259a27ec5971999 0x13444fc457f8312 0x1bc0508098998b) (w 0x28602e89e28133 0xb0c0438bd113cd 0x6f41468289043a 0x19fc35089f70556)) (q (w 0x1bc0d0827314ca 0x6f40fc828893c7 0x9cc33f86a113c6 0x134462b49e38342) (w 0x6414649e78312 0x23413986a113c6 0x278c39184da93c7 0x6844f381bf198f)))) (q (q (q (w 0x2d8c287818909a2 0x2d8c2878cc6999b 0x331e26881a1037e 0x1082688c18f0519) (w 0x348620889f593ea 0x1e94694c0cf15e5 0xad429380249a73 0xc6c14e82990bee)) (q (w 0x1f0c2c485d50bae 0x25c2c980a5123e 0x247c23587c2923f 0x247e41d87a5014a) (w 0x351e2ea846512d9 0x1c845f6898914c5 0x134444f84d70302 0x352e02e85f70a3a))) (q (q (w 0x13dc1f0839513ad 0x1f8c6a5883d169a 0x20242a185931082 0x20f21cac7a5056a) (w 0x1e941ca85011a96 0x1ab21cac2b51012 0xe5401389d78a0e 0x16142eb852703e6)) (q (w 0x1f8c4b685f70afa 0x1e921cac31b1082 0x20240d08b490062 0x140441e8b590e4e) (w 0x34e26a5c31b0a0e 0x25441c80970902 0x352c2de85c30b3a 0x202204ac31b0b26))))) (q (q (q (q (w 0x2543d282b50062 0x2e3c1ca846b1076 0x2cf204acd471196 0x120459ec411019e) (w 0x20ec3d280951a73 0x232c5c7839508d6 0x1b2439a40959a8e 0xf040c2852307fa)) (q (w 0x5545c984db09ae 0x1bd456a86d30e3e 0x2d221cac99300ba 0x1bc60d088f50de2) (w 0x12a448f83950f49 0xeac1da83d308e2 0x202404a87c30bbe 0x140441e84d10a0e))) (q (q (w 0x1c7c3f484da872b 0x1bbc37a899d0da6 0x1fa626884110842 0x1b4452380630221) (w 0x18f423380f71076 0x1cc439b8b8f0c32 0x6145d4852308a2 0xf041ea838d0316)) (q (w 0x2e4c52d84db09ae 0x29437a86d30e3e 0x20d41ca87a51326 0x202404a87c30bbe) (w 0x140441e84d10a0e 0x9f42b840f780de 0x27a430c82190c3a 0x17c42fb87310b8e)))) (q (q (q (w 0x61428e8523053e 0xf041ea838d0316 0x2e4c52d84db09ae 0x1bd44c486d30e3e) (w 0x21043f187a51326 0x164c2ef8835107e 0x3b2088c06f09a2 0x3dc088427d818e)) (q (w 0x141c40480950f86 0x1e9a07bc501107a 0x33a2088c8c91182 0xe561c484111236) (w 0x166c2ce883d1072 0x1f0c05280f712a6 0x33a2228c7a5012a 0x1741c480ed11c6))) (q (q (w 0x3b23d3c0cf0c7b 0x1044067805d1496 0x1f0c48fc0a51237 0x114440487a5012a) (w 0x29f4018883a812b 0x114440480951072 0x25607b85930f4a 0x3de1468d3f09b5)) (w 0x114607588e31155 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,15975042508414978686981),(18,4462669911486872404462748424183956),(19,9335043396581497151656),(24,815204864639705113),(30,6494006103054195196039),(32,9076798002144061571207),(55,35),(63,1121523314164293729),(64,162145531181842440),(70,67),(73,1400689310483333182),(74,1139547607808778304),(76,14942159953224739758086),(80,9664012297),(114,170432825565209),(115,9076798003793396162695),(116,10470203527),(121,1387141674135953433),(123,441381903896182804),(124,196819494232105),(126,7563957791726800871560),(127,8302034753246813757597),(131,1535741218305245192),(132,1121531562716307637),(133,11806208975237504303121),(136,1860038328989302806),(140,75264709168100248393285801),(141,20251647521559262446026768),(148,999917878962077719),(158,2398355985747843219478),(159,1148556459015676111),(184,66524614664230),(185,193520556310545),(186,9076798001593970114583),(187,10330307299411780313096),(200,10773132750418941878276),(203,94569275629700),(204,98967590576260),(212,10847144907794660253702),(215,105014636109975),(216,126455515504774),(229,73751411787513494880026761),(232,136355080093737),(240,14794766160564486242338),(259,626468389160121849206078193824),(261,626471412987466033258678304930),(262,1144045712428351662),(271,77078097870502242115002530),(274,170427658133519),(276,869298094323605664),(279,128452426897000134244352014),(315,419245489656327939787882393938688118669316),(318,153933305774088),(321,4685909895567288565785),(327,1909594965038891037),(329,77077654945955001257967776),(330,846777897163456660),(335,262468376417292007190525165572),(337,15053002578593220976646),(338,10330361346455935041553),(358,126035017979635242799349786),(362,391851654045237273),(363,1148553159809392795),(382,2515281252579394438835855339831324),(384,8633945525139679756445),(395,9076770979996204851223),(398,9335106447525364908189),(412,1720444884831944763),(419,17047224511),(420,76473782561643824523026564),(442,80273342496835),(445,11806353092076257116189),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(455,12027736550504854511622),(458,56630687506452),(460,140204444541154),(461,126457663250566),(464,136905707921577),(468,15053020595190753755202),(470,923326993851793540),(473,932334193106534532),(476,986377388634980484),(478,119860593524899),(482,1932103619139182604),(531,609136020754362200886062203014),(539,1013430876934611104),(540,2793753),(543,999917878962077846),(546,11363464594523139842073),(552,3468379716618840883220),(553,15385134048311459332122),(555,66522601168916),(557,66498484090639526938230929),(558,1441205211435089980),(569,138553499295900),(571,1585320401456857105),(573,119688342092277903713206338),(595,1396185707835703318),(606,1261043631469543432),(617,36875853429412795251048468),(630,131407277514886),(631,1720444884832075870),(632,1720444882952634419),(633,68726725165116),(636,1071984270166769830),(638,631425893670486598186979205282),(657,1639378441399271468),(661,2287567419519688425480),(662,138554371571884),(666,1648378493358686254),(667,1648386740299874350),(677,126456656355462),(680,5172640920948995331881740969377954),(696,1927607717301207090),(701,6936804533563372576901),(703,66524010586132),(729,9076798003793396162710),(731,1148554809681100897),(736,1648386740299874343),(737,136904768684216),(738,1121523865061171369),(750,74357940935341590908985522),(752,1603350195075825725),(763,139104060407996),(765,1540284404713701401),(777,140203706269886),(778,1053947328648847525),(780,14351864145614343290884),(781,3449113),(782,14352044302795457003554),(783,1148555905367113890),(784,14647012050793696116740),(785,227053312294950),(786,14942159955973048942596),(787,15089733908562725355524),(788,195735887642644),(789,229256563998828),(790,68723503702036),(791,609136625549358436973200851078),(792,369312763308326932),(793,14499618255385133416482),(794,170432825442329),(795,1544788004340932633),(796,3219725),(798,31133049957863237821317140),(799,1148555360443285679),(800,999917878961037335),(801,3481873),(802,3547409),(804,83722024154955344087973954),(807,1445673074249875464),(809,3514649),(810,3547417),(812,3416349),(813,15089914065743839068194),(814,3547421),(815,1121531563521925336),(816,197367035142169),(817,3514655),(818,27984633881),(820,3252517),(822,3350821),(825,3350823),(828,10957658747848140128288),(829,3481897),(831,3547433),(832,14352044320389790793794),(833,14499618272979467206722),(834,14610298719827390726178),(835,14942340130748496445506),(836,14905446625006743552034),(837,9076901584935490994326),(838,1878060423610736652),(842,3350833),(844,1607811458002108452),(845,68723033915421),(848,3547445),(849,1400642026651025416),(851,2547794),(854,1139547611433074872),(855,1878068121400131634),(856,117268165960611931365933084),(859,129202415255684),(864,3547457),(865,3252551),(867,140204444541112),(868,3318097),(872,864776896871931929),(873,3481929),(874,235850613440520),(876,572023677492043805),(877,1139547611433066680),(878,14610298737421724516418),(879,80273342496875),(880,756685010740740136),(881,864771401797632064),(882,1134987379439861884),(883,12433582936723997425730),(885,1143994578694602878),(888,56630687637524),(889,71939794175231499481743504),(891,1531393201653710868),(893,56630687596566),(895,8523849815),(897,31133049957879183223078934),(899,963850593599782998),(900,1035908187637710950),(905,235851753979921),(906,80273342496792),(909,12139029584758299738120),(910,3449189),(911,3481957),(914,463909247747694600),(916,3137895),(917,3481959),(926,1008886589873487968),(929,810728206269186100),(930,1860053722890649650),(931,657604719426961424),(932,544971293066657824),(933,1603450796161540132),(934,229252201357353),(935,1117012568181407864),(938,3121529),(939,229255422951460),(940,2924665),(943,170430141308978),(944,238048428572694),(946,10330415389651463372805),(947,210560637878294),(952,1337586683192983560),(953,9408965512754617917655),(955,1148557009711014095),(956,136905574113496),(960,544968543817842708),(964,76473560916982665657426068),(965,66524480446484),(974,1261096415543894036),(979,3800421137434477273108),(980,544971293200973856),(989,1148557009174192318),(994,69823657410009289765077124),(995,572023677492101152),(1004,9335178535359395365021),(1006,9335065929974206136480),(1008,9261373532570748764310),(1010,8633945523490613698722),(1011,9408911461862038323398),(1012,6912925737),(1013,544968543817842724),(1015,631423777755100336306609701014),(1017,1400689311288770622),(1020,1035926876180766772),(1021,140204712976574),(1023,77078356129422873676193954),(1025,8302039256846978113696),(1030,1148547662855143593),(1041,9408979023552426016954),(1051,983027757818548724375484547076),(1061,66524816048157),(1063,810733703222796349),(1064,1148545463832068262),(1065,1013431976714764495),(1066,2576128490155799620174094440693794),(1068,572008835561537558),(1069,170428463464473),(1071,1116972980930379896),(1073,71636529450430094686429320),(1075,3416171),(1103,56627600588808),(1104,56631157776466),(1105,2892057),(1106,14508622639543973983731720),(1107,1720444885033271358),(1108,210015244755038),(1109,188022797295638),(1110,2785403),(1111,1711554783766782029),(1112,9408893426020367302818),(1113,1720444882952806462),(1114,3416421),(1115,28412966809682178847457288),(1116,436896997308571656),(1117,1387141674136125465),(1118,169328817643545),(1119,9408812373322977894598),(1120,3383639),(1121,2810185),(1122,13209264929290070573078),(1123,463922444504473622),(1124,3383607),(1125,139101979713693),(1126,154485544861718),(1127,2287634973514098982932),(1128,279252316102795286),(1129,210015244755041),(1130,3416445),(1131,4612172460518827065376),(1132,4612235516962065334304),(1133,1261055726567235604),(1134,140203706269907),(1135,572010485298765849),(1136,66498963579883003948712076),(1138,1265563178176757782),(1139,28412966863725374375903249),(1140,14094708658023879393302),(1141,1544804497485185046),(1142,1540282755446104086),(1143,170428463489046),(1144,170430141284405),(1145,1148557009912430812),(1146,22817726484),(1147,9408852906269715611798),(1148,3383679),(1149,572025876515127325),(1150,22951944262),(1151,8523538494),(1152,1540300898461999129),(1153,71334740735372763992096820),(1154,134702322122872),(1155,196819964190790),(1156,3137657),(1157,1148557009576755388),(1158,2810197),(1159,1441205211435089968),(1160,1715907196182986784),(1161,274854729019115366590001463342),(1162,1148557007965921461),(1163,3579091736498884837398),(1164,4686036005155297280032),(1165,47831507476500),(1166,3121461),(1167,47831507509273),(1168,31133455808773400576704534),(1169,23891435556),(1170,3416405),(1171,2892117),(1172,9187347846801680384148),(1173,3514721),(1174,2892097),(1175,19647332235247982129446932),(1176,833231906056503320),(1177,1139547611432943800),(1178,3449173),(1179,833265441161150488),(1180,1148557009576886460),(1181,1720444884831944769),(1182,3137857),(1183,2398355979149968146454),(1184,160950945671151468505186172948),(1185,9113790554088039424148),(1186,4686036004055785652256),(1187,869298093920936096),(1188,169328347742228),(1189,136905774579798),(1190,136905640345652),(1191,76473561164686144063316132),(1192,4685765756189017423904),(1193,1121531562716209321),(1194,2891897),(1195,2150158270771006118241827568320546),(1196,1121530462735098040),(1197,9002857885867424587923),(1198,869299194305118377),(1199,1121531563521540265),(1200,1139548159443738805),(1201,9002857885867424759941),(1202,1585320401457250329),(1203,66524010545172),(1204,115465033918152339079348286),(1205,9002857887516893552808),(1206,1139548159443640477),(1207,1148557009710989502),(1208,1441256888481480736),(1209,170430141308966),(1210,3416373),(1211,139102986543292),(1212,139101979771037),(1213,2793781),(1214,369324309858254868),(1215,2924885),(1216,1711436585125773332),(1217,53881572982804),(1218,53331682918420),(1219,22817431572),(1220,3514709),(1221,1148554810553598136),(1222,9408893446911222489250),(1223,8560158546095726952584),(1224,139102986403949),(1225,22817251353),(1226,2629753),(1227,544971293200875552),(1228,2793593),(1229,170428463489049),(1230,3383655),(1231,2941285),(1232,1720444883154198590),(1233,9335052421375286984858),(1234,9335065933273479381197),(1235,391851652635893780),(1236,1148554810553467064),(1237,70126220762169645747732615),(1238,1139548159779184797),(1239,9224371956933029240979),(1240,115465033918152339079282710),(1241,4685765761686709780512),(1242,227052506890262),(1243,68727665008700),(1244,4686035980413802266662),(1245,1396185707835703334),(1246,2785331),(1247,4686035980413936566304),(1248,1391638675888324644),(1249,19647332203721134262427668),(1250,1387154318989631508),(1251,193520556818497),(1252,38387195238940657773453353),(1253,1121530463204991192),(1254,1441221704109391904),(1255,1441221706257014832),(1256,3449161),(1257,436900846270414856),(1258,3579091732649788833800),(1259,1139547611432681641),(1260,1148557009711120606),(1261,3449143),(1262,3137847),(1263,572008833883791398),(1264,3210102802481169088534),(1265,8783169755489636316294748169338889),(1266,360305564053569544),(1267,163284389371945),(1268,9335106447525834768546),(1269,1720444885033271361),(1270,4612235510914549776416),(1271,169328817643556),(1272,571978045544669192),(1273,1265540635704983572),(1274,5503582216),(1275,170428463489062),(1276,195719646847017),(1277,4686022487209387999264),(1278,3416172),(1279,227057674985569),(1280,98966515687445),(1281,22818021396),(1282,95668787273862),(1283,228706942427233),(1284,69827377766480),(1285,3514711),(1286,2810167),(1287,175928370536496),(1288,1333094629981364262),(1289,1396185707835727910),(1290,22817824788),(1291,76473634987712128990462130),(1292,186922480082973),(1293,3579091724402914983968),(1294,74357940935341591244529842),(1295,846777897163456533),(1296,3121234),(1297,208915733127228),(1298,130857723297873),(1299,68727664689212),(1300,2547732),(1301,117661570228358),(1302,188022797295686),(1303,4612235510912603635741),(1304,8781695134059420057773),(1305,130857454665901),(1306,391851652635926553),(1307,105565935485101),(1308,1720444885033214017),(1309,9334917296341484306460),(1310,4685864852974482112550),(1311,1400671166997774358),(1312,9408970004258610659534),(1313,9298230998519359602892),(1314,130857454641328),(1315,180326416719889),(1316,101716705206406),(1317,18858262548),(1318,3514697),(1319,571992889354297352),(1320,1950076232515354632),(1321,1711554783766609940),(1322,43982612799496),(1323,9298230998519359340716),(1324,193522570108960),(1325,180324604911641),(1326,68723839246361),(1327,53330676457497),(1328,1387177409069359129),(1329,2785429),(1330,3547447),(1331,1860173571604095014),(1332,70730683680981960566825122),(1333,169328347742233),(1334,187470289600537),(1335,56630687612953),(1336,208923115102330),(1337,53331682918408),(1338,101167217483897),(1339,170430946590758),(1340,563017029134024724),(1341,1711563579860025404),(1342,1121530463204942039),(1343,139101979811997),(1344,8633945525140149616802),(1345,8633927506343123763357),(1346,27985420348),(1347,53331683229728),(1348,1261083214357930004),(1349,2531609),(1350,2924873),(1351,1071986469257322701),(1352,2924841),(1353,8302034751047723122833),(1354,69822545395737),(1355,53331682893849),(1356,2301972),(1357,45084674523144),(1358,69825498357785),(1359,3416084),(1360,1265547233580154912),(1361,92368640614409),(1362,3579028655863706583048),(1363,170428463366169),(1364,1121530463204991160),(1365,7895855029175781105673),(1366,1261025489527570439),(1367,19647332181193240051105812),(1368,170428664692761),(1369,1148557009711120574),(1370,1261025489527668741),(1371,170427859386390),(1372,1540278906014556182),(1373,1261030437799796758),(1374,572025876515356704),(1375,153933775577096),(1376,1333094629511577608),(1377,62870636653085369849487502),(1378,544983389171138585),(1379,1040471),(1380,391858252256002086),(1381,170428664815654),(1382,22818234450),(1383,188573157089318),(1384,1040454673789214919),(1385,1333091880732508185),(1386,17593863929864),(1387,579414276066945884368210755729),(1388,186922815430681),(1389,631420149317281386353048944785),(1390,1148557009912430780),(1391,144128933447761928),(1392,1013428677844263072),(1393,136905574113464),(1394,3025410157021814226952),(1395,9335106449725394895010),(1396,1121520016703291573),(1397,3121509),(1398,74357239914028594649227462),(1399,9076811514592278274246),(1400,74357239909522245437104278),(1401,51682885156884),(1402,869295895300382880),(1403,2576140873485644109582156943425570),(1404,8301904131263823216797),(1405,1013428677172789405),(1406,23958437896),(1407,13135221294553368010900),(1408,108211478892378172974219302),(1409,136904701575352),(1410,23018913800),(1411,56630687481876),(1412,1873567272162672702),(1413,15089733919009159684102),(1414,572023677492002848),(1415,22885007458),(1416,53328260309000),(1417,8302021240249377882269),(1418,9076870067985174544455),(1419,1720480069539831902),(1420,563017027993051177),(1421,7121298997547902492832),(1422,9261364506677715837076),(1423,9076843046387409543207),(1424,69827377963068),(1425,572025880273731646),(1426,846777897163235461),(1427,9224471044921998409852),(1428,1148553160883462334),(1429,9408911461310067622054),(1430,140204511650014),(1431,1148554809747972277),(1432,9408911461862038323366),(1433,8707800057628622971040),(1434,9408961008054606422200),(1435,180325276000273),(1436,869295893890195517),(1437,1873557925038669862),(1438,6308945945),(1439,6308945942),(1440,196819964190758),(1441,8301827554674377588872),(1442,77078245480485829981446353),(1443,196819494158374),(1445,1139531664621674661),(1446,42041825443645932683549921937397874850),(1447,2924825),(1448,9408947485158747242658),(1449,11438129878859730870294),(1450,23892107362),(1451,1603468396938592437),(1452,229260792365237),(1453,229252201357332),(1454,14647012050794166018052),(1455,9261373529272213880982),(1456,10330320812410021150725),(1457,196819964190761),(1458,193520556793888),(1459,1148554810553598168),(1460,1720545490481430553),(1461,34087008182297),(1462,153933775577107),(1463,572010485097414688),(1464,170428463235091),(1465,170428463259667),(1466,2433145),(1467,1585336894333083680),(1468,1148557008100319422),(1469,1261025489527668755),(1470,77078356169944825700270200),(1471,170429872848918),(1472,1531394301769203732),(1473,34087008149524),(1474,1139544860908814523),(1475,9187347846801680384133),(1476,1612345298024710185),(1477,2147688468),(1478,1585381974309847072),(1479,981897982156210240),(1480,170432557203494),(1481,180325276000281),(1482,1261030437799796743),(1483,238050106392629),(1484,1589840493758890006),(1485,292754868647698440),(1486,869298093987987519),(1487,25502392427),(1488,208915598417979),(1489,1720444884831576111),(1490,1121531562716496083),(1491,2785371),(1492,37480722203628425615786028),(1493,37480722203630075017445425),(1494,1720545490481061935),(1495,119860593524760),(1496,262462633281657466569179283472),(1497,1139534415481462938),(1498,153938137784345),(1499,4685936888025981329416),(1500,869298094524989503),(1501,1148557008100319295),(1502,23891632164),(1503,77078097852481246535712930),(1504,170427591024662),(1505,1396143375564267558),(1506,1053948428160475298),(1507,208915598286893),(1508,27985420365),(1509,18858246152),(1510,208931101057101),(1511,193520556818457),(1512,1612345298024325127),(1513,196819493986351),(1514,9408974506756511072358),(1515,1261030437799796741),(1516,66527702081572),(1517,108211847827261846859669536),(1518,869298644079050780),(1519,544953148775759880),(1520,544953148775776264),(1521,11252811141231138619396),(1522,170437120507942),(1523,1148545463832150192),(1524,23891640423),(1525,9187550532977523703905),(1526,9335043396581295685780),(1527,9335043399330074755220),(1528,210015244607582),(1529,2302073),(1530,140203236507838),(1531,170982581968993),(1532,196819493773319),(1533,1477224662940590105),(1534,1333122117302255624),(1535,11806488233050628382752),(1536,1441220604597854240),(1537,1585447395251576864),(1538,9335164993771436155048),(1539,1333091880732401669),(1540,1441187618108071968),(1541,175926222913568),(1542,1391629878721429524),(1543,544953148775776276),(1544,544961945942671368),(1545,25300615176),(1546,12618969113984703643670),(1547,153933775577108),(1548,3539065),(1549,27985059917),(1550,14093884496543492988990),(1551,2916459),(1552,1720444884026376251),(1553,170427658059801),(1554,1860038328989499417),(1555,140204712566957),(1556,9187586568371142574264),(1557,1837529677708247086),(1558,127557308907629),(1559,122105418783587037975224354),(1560,981902380337037398),(1561,1860056473280430142),(1562,238048629800985),(1563,68723839295520),(1564,19647332235236435579551764),(1565,3578812479233100750856),(1566,3416146),(1567,19647332181198188725927944),(1568,208919893893245),(1569,21542969404),(1570,76473782516606729610182818),(1571,74357129233564152391458962),(1572,119996218070693340615278617),(1573,74356907868128918665052294),(1574,135255702618238),(1575,626473226745193404664540151970),(1576,2941239),(1577,122408425186410819356295234),(1578,9335043392731864080532),(1579,19932135460),(1580,1098981675520925859),(1581,17593863946260),(1582,7121289990348714778769),(1583,14462706768234515324934),(1584,77078356106882335416688802),(1585,9261364504478491115668),(1586,1837537924649435182),(1587,9076798001593969074199),(1588,15089670863666976956420),(1589,229260523905149),(1590,869298094524858513),(1591,129205569724432),(1592,1139547610493419735),(1593,2891796),(1594,1884387),(1595,175926222905361),(1596,31132238211055851418157064),(1597,1333122117772058660),(1598,1261037034668236822),(1599,1720444885033402462),(1600,9187586568370605531317),(1601,186922479886361),(1602,66526963810336),(1603,66526963695648),(1604,13209309965286008807456),(1605,195721459155021),(1606,170428664791065),(1607,170429872873497),(1608,193520556695584),(1609,99143944944950097314693126),(1610,3514450),(1611,2924626),(1612,1396172513696170031),(1613,1396172512689307655),(1614,3456759802610970293227335504126470134083764228),(1615,1612345298024800335),(1616,11806208974138261110801),(1617,1148538315999994054),(1618,10773389459995748507652),(1619,3407993),(1620,1711436586065240109),(1621,22817218565),(1622,5172623582532897679578209060356134),(1623,68727597588540),(1624,14020088513050138124341),(1625,131407076188294),(1626,1139540463332106397),(1627,1585320401456799761),(1628,1261025489527685137),(1629,28790374420),(1630,31133418946813199999303688),(1631,139102986404013),(1632,74357424381469331744276614),(1633,9187514495383337353363),(1634,195719982391337),(1635,13209201878894146560036),(1636,1585320400987488321),(1637,227056064061478),(1638,196819494019113),(1639,130857722839121),(1640,37480722203628425615786021),(1641,1121523865598214328),(1642,10810269458237556883522),(1643,17614096554156082120610028742137651204),(1644,180882280743093),(1645,1148557009912316094),(1646,1616862093402554430),(1647,59380205240340),(1648,114859759342582637286236192),(1649,14020966716623856967712),(1650,572024231006421054),(1651,572025880273862718),(1652,1540278906820018201),(1653,991314),(1654,67628085788694),(1655,1387177408263856148),(1656,3088695),(1657,2547833),(1658,66524614639638),(1659,169328817643540),(1660,18135842874288826065534996),(1661,53328260309014),(1662,1130525566757953671),(1663,10403111046),(1664,170430141308981),(1665,2629714),(1666,188022998622230),(1667,10330613566177009647636),(1668,1121530463137833175),(1669,69827377963102),(1670,12655038445049581412374),(1671,1441187619047702553),(1672,1387137825643855877),(1673,175926223011865),(1674,170980367065110),(1675,369328158350393373),(1676,53332153090077),(1677,51682885484597),(1678,1013431976714305681),(1679,140202833731774),(1680,5839126536),(1681,1139516820744904864),(1682,1387141674136125469),(1683,1139540462862344349),(1684,51682885181460),(1685,238052790550553),(1686,47833118122009),(1687,170437120507929),(1688,238048629899289),(1689,1148557008301367453),(1690,188570405322774),(1691,1071986467646464175),(1692,6510272537),(1693,1121531562649198773),(1694,1441221704109490224),(1696,9408852908469007302810),(1697,463924093771915289),(1698,136903694680233),(1699,139102919237789),(1700,563016478237376541),(1702,5172623572859093027907298769993766),(1703,10330361346455935025169),(1704,1148557009576632508),(1705,1148557008301646014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755183,get4 s2755183 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755183 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238e2b4856f14f1 0x1bc127811b17c5 0xb0c16282a68237 0x29de53b84e694f3) (w 0x13925a4c221043a 0x17da5f1c4d10712 0x10c218cc5270632 0x31c67a4d3f8186)) (q (w 0x352e1c4843299eb 0x111a6aac8c319d1 0x2d26abc5a10836 0x356603786190c8e) (w 0x13e26adc2690399 0xcfc4d84d5d8a8e 0x148a4d8c0db0926 0x15ac26d84d70402))) (q (q (w 0x2c00a87469abf 0x131a6b0c7950022 0x3746ac48039006 0x11ac2fc4d6381aa) (w 0x168424e84469acb 0x101423484c89acf 0x35ae17785e69ad3 0x1802650c15d1941)) (q (w 0x10c26b6c5cf0912 0x180a6b7c0c90916 0x9d445d4d7199da 0x35ce06484bc9177) (w 0x2bda6bac9fd0ea5 0x1bc30c4af780de 0xe03780028c33 0x189a14fc06f053d)))) (q (q (q (w 0x1bc310462780de 0x189603786248c43 0x196a344c06f0d11 0x1bc342465b80de) (w 0x1876037861c8d0b 0x782319c06f0c65 0x1bc41b41e180de 0x255e0378956906f)) (q (w 0x2ec2617c06f185d 0x1bc17e4bb180de 0x31260378c4885fb 0x32725aec06f16b9) (w 0x1bc42a4c9d80de 0x9de037827690ab 0x158a037c06f1615 0xccc6874b0b87e2))) (q (q (w 0x189433881a89a1f 0x35e631286889aef 0x35ee29a86210e75 0x121c19981531435) (w 0x35f6055892e9437 0x2762037c06f0751 0x11244994d7f8b32 0x16642cd888a9b03)) (q (w 0x361606784509b07 0x4439e4d87814a 0x362643d80150016 0x2eba6c5c6270751) (w 0x30ba6c6c46d08ca 0x363e1ac835f0646 0x257257cc30115f1 0x36461a687a1126e))))) (q (q (q (q (w 0x2acc22a83eb175d 0x24e448a83cd177e 0x1e7c630830f0b2e 0x1d42613cc270f66) (w 0x1eac0d085ad1996 0x309c2cc85a10f6a 0x31843fd8d910f5e 0x309e187879f0f66)) (q (w 0x139a665c16506dd 0x36464ce82ab0ada 0x1d743a88d9394ca 0x365e19088f09b2b) (w 0x14cc19e87f313ed 0x175423847f3834a 0xa326ccc5f30bee 0x1c7c6624d9b8312))) (q (q (w 0x2aca6cec4290dea 0x8c0e747ff8ffe 0x84c095402383aa 0x5ec5344d9f842a) (w 0x2bf657e84d694d3 0x36863e2839b087d 0xc7a6d1c14d1b09 0x18826d2c1e303d6)) (q (w 0x13ea6d3c685018a 0x36a62d181ad072e 0x14d2043c0871ab1 0xba46924dab8442) (w 0x36b620884209a4b 0x34ea58ac19b1629 0x33c1544d3b8b36 0x1be45328daf84e6)))) (q (q (q (w 0x36ce2128db18642 0xedc1d88baf0156 0x2faa6dac4110776 0x36de28c85170a02) (w 0x21ec2248db510dd 0x2c0c69d882d1b6e 0x16c6374db586c6 0x624120867f0386)) (q (w 0x9a440b4c199832 0x36d44478c1918df 0x1a8449286f69833 0x13fa37bc75d0ea6) (w 0x10c27a4db78336 0x36e628c851709ee 0x2eba679ccf3054d 0xe5c4378411158a))) (q (q (w 0xeec1db83b10706 0x30c43458296958b 0xab40de80cf0302 0x16b43ae8a650cfe) (w 0x7240d78817175e 0x90456284ff0336 0xeec1db83b10a2e 0x223c6dc83210a32)) (q (w 0x6045668294835f 0x249415381bd0ade 0x1d743a98a650cfe 0x66c0e488170b5a) (w 0x1a2e447882d0482 0x1a2c27f83970899 0x146428b8db9035e 0x224a0d7c82d0642)))))) (q (q (q (q (q (w 0x1a2e447859714ea 0xa642c8808f0d6d 0x23e28c851b12c6 0x306441683630d15) (w 0xd840d7808f1b6a 0x36d460c882d06c6 0x23c2cf834a811f 0x33d2047c1f103da)) (q (w 0xedc1d88baf0642 0x223c04782710776 0x36c381408f9b6a 0x1a2e0d08cf2835f) (w 0xeec1db84a51899 0x2b160d08c108e07 0x17ca345c2730d15 0x27041464c198b26))) (q (q (w 0x27da4e0c2730342 0x52c0784cf38342 0x2a9e0d08aa699eb 0x16b43ae8a6518de) (w 0xedc1dd8baf0642 0x31be04788850762 0x306628a851b1831 0x20b45c38197052d)) (q (w 0x23241538cf304e2 0x7a40d081c10cea 0x205c02b8321102e 0x229c2468af6970f) (w 0x2ac4e04db58c06 0x2e1c2ca882d0312 0x9b41348d61102e 0xeec5d783630482)))) (q (q (q (w 0x23c44283b1076e 0x23e1b08c6f111e 0x7021b0c14b01dd 0x16c56249c18342) (w 0x9b46b088170482 0x2b161d883bb076e 0x12b25c3c0ab01d9 0x19540764c6f890e)) (q (w 0x36ee2cc860e9ac3 0x6840c489e70379 0x205c12082b3105a 0x31ec4f388169b7b) (w 0x31ee40b82410312 0x362234cc69909b1 0x16544ac8baf0062 0xec41db83bb1862))) (q (q (w 0x36fc63d882c9b7f 0x2b144478dbd102e 0xe2402e8724958b 0xeec1db83b1175e) (w 0x9a41208817158a 0x292652485c2958b 0x31ee56285011109 0x28ac43d84491491)) (q (w 0x13dc27a8db917d6 0x14641db851718f6 0x292656288850b36 0x44263dc59f0c1d) (w 0x99c3ca4dbd819e 0x2fec1d2881700b2 0x16b4695875c9b7f 0x31ec44b84f90336))))) (q (q (q (q (w 0x145c0478ac5110a 0x2ebc524888f0a36 0x37061d883b70776 0x36fa6e1c0cf0869) (w 0x16b43ad8a4d144a 0x292444785170a2a 0xeec5d78dc10706 0x22aa6dfc3b1076e)) (q (w 0x16b43a888c1019e 0x225c2498a49111e 0x23c562888518f6 0xeec5d7851b0a2e) (w 0x205a047c3b1076e 0x13fc0cd81c915a6 0x9040478c310b46 0x16b43ae867f0a32))) (q (q (w 0x36fc28b8ac5110a 0xeec5d78a49111e 0x205a047c3b1076e 0x23c1c1826914b6) (w 0x223c2d6875b149a 0xedc1dd8baf1492 0x17242f1408f8762 0x2b1632d8c2a9493)) (q (w 0x30ae27b8db91409 0x1d4a6dfc03f1409 0x51c5864a9f953e 0x371620585589b83) (w 0x145428b8beb10f6 0x26c44374dc78a32 0x37126e4c8970b46 0x9bc6e5c5150a2e)))) (q (q (q (w 0x373604781ed03d2 0x16bc3ae86c1139d 0x373e0a98996939f 0x9044e7c9cf112d) (w 0x371c4478dcd10f6 0x21040f681e904de 0x167c6154dc7811e 0x7b428c85171b8e)) (q (w 0x371e0a68b0c9857 0x1d4c6e6c9251b59 0xc8463d4dd18b52 0x15bc4dd82a7112e) (w 0x168c27f819b0842 0x145c28d8dd110de 0x1d7453288410a32 0x223c2d48753124a))) (q (q (w 0x374e0478c2b0a02 0x374c1c18a5b0f65 0x223c2d4875b149a 0x30ae40b8c2b0a02) (w 0x9ac3ca4dd38a06 0x223a6ebc1631bab 0x145c6e98beb139e 0x210443d82410a32)) (q (w 0x13c415349cf811e 0x1d743a88a6511f2 0x1eca6edc5ab1bb3 0x1d74360835d02c2) (w 0x167c30b83210b56 0x374c5f5888f139e 0x146428b851b10f6 0x273e04788410482))))))) (q (q (q (q (q (q (w 0x1f4405c80b70d6d 0xd5c16d82f1052a 0x276430b88930642 0x90428b851b0b3e) (w 0x71c0d6808f1082 0xab205bcc2b038a 0xcb46ec835d0262 0x9040cd80b7112e)) (q (w 0x2994360808f1082 0x2dfc67440b78eba 0x23043ae8a65019e 0x167c6e440b98ea2) (w 0x146428b80b709ee 0x2de3a888f91182 0x1f4427b85731ac9 0xbac174819b1126))) (q (q (w 0x146c1ab89f705b6 0x90428c85150a2e 0x2994360808f1082 0x225c2cf8616838b) (w 0x145c28d8321065a 0x1d740e2882c8c2f 0x185c4e785ab016e 0x30ac281808f1082)) (q (w 0x2c0c2248a2a816f 0x13dc6dc84f5038e 0x2dc447859b0a0a 0x30ac28c83b70a2e) (w 0x23e44b440b7939e 0xcb42d587511182 0x167c2cd8897111e 0xe5c4378dd309ee)))) (q (q (q (w 0x210428c85170086 0xe0c05b8479011e 0xe5e1958dce838b 0x2dc120849d10f6) (w 0x376a30bc08f1082 0x185c44b86b7865a 0x2dc23c808f1082 0x145c28c84f70336)) (q (w 0x170c44746178b46 0x374c27b81c70c2e 0x168c61585190a2e 0x71451580b70876) (w 0x374c27c41c5876e 0x1adc44746178a2e 0x13d43f3859b112e 0x145c30b819b0392))) (q (q (w 0x30ac04788410a32 0x2de0e280b708f2 0x10a20e2c15d1ba9 0x375c1ae41c9850e) (w 0x185e0a689968a33 0x1ade0ff820309b1 0x265c13581510f29 0x23c42082410656)) (q (w 0x146c2d0877292d3 0xd1430747738a2e 0x7b428b851b139f 0x2dfe2cc808f03e2) (w 0xe7a615c969111e 0x33a438086d3144a 0x1ecc43784110712 0x223c28a85170892))))) (q (q (q (q (w 0x359605b888512d2 0xec428b826b0de5 0x196a379c515076e 0x1bca6dcc2dd05ce) (w 0x344464e46f39aca 0x69446489751acb 0x1aec16e82e70182 0x35f446889510d72)) (q (w 0x90442b850b06ba 0x23c42080b7110a 0x20b40e280ab04e6 0x23c42085c3056a) (w 0x225c3798841065a 0x23c4b4888f1856 0x17461f41c58f66 0x68419687b302c2))) (q (q (w 0x145c2ac840b10f6 0x221442082410a2a 0x7a41378817016e 0x32f2285c1ed011e) (w 0x71428546f388fe 0x215e02084268a17 0x255a4a8c6270d95 0xc84487496985de)) (q (w 0x243e04788410482 0xe5a580c3891601 0x9bc6e5887b0482 0x21040f681e9038a) (w 0x1b044874c2b811e 0x183c2568717121f 0x146c2cc860d08f2 0x14542ac83f10a2e)))) (q (q (q (w 0x21ec615888f0a2e 0x9bc28588971b96 0x23c0f681e9038a 0x16bc487875c838b) (w 0x21bc0d08b0083d3 0x183c30985a108f2 0xd72137c5170a36 0x7a4137450b82c2)) (q (w 0x16bc3a888c1133a 0x2dc4428b7f111e 0x21bc1c48a2c83d3 0x183c30985a108f2) (w 0x2dc44285170a36 0x9be2d787511182 0x1b0413783210a31 0x210412085af0eba))) (q (q (w 0x9be0f48817011e 0x205c1378507111d 0x178a0f4c1c503d2 0x3744437426f8b96) (w 0x7a60f4887b0ee6 0x53428cc0c9116d 0x223c2cc89ce921f 0x7b428b851b03d2)) (q (w 0x2b520f4c08f03e2 0xc402e882d0156 0x232455341ed82c2 0x68419681c10cea) (w 0x90440b87b300ba 0x2dc442808f1082 0x71428381e9112e 0x15cc2c18296816f)))))) (q (q (q (q (q (w 0xd740a687b2838b 0xcb4120875d0d82 0x23c42081e9112e 0x23e05b888f0b5e) (w 0x2c9a05bc05d0385 0x145428d82db05d6 0x7c632d874083d3 0x156a33ac5c90bc9)) (q (w 0x273e04785150a2e 0x11c2580c2eb1435 0xec61dd83b10952 0x21bc1b88db111e9) (w 0xec443d84490986 0x23c2df80b10f66 0x164c28d85150be2 0xc3c41683150fa2))) (q (q (w 0x262447a43b19832 0xa2c5bfc69f164f 0xc5416d87d10162 0xec4139859d10de) (w 0xec660c830f105a 0xdc260cc501139d 0x1b340a188f9162e 0xfc45fd805d0de6)) (q (w 0x141c2af8389102e 0x273c04785150a2e 0x10ac3818b1788fe 0xc343e847038952) (w 0x20b445a8cc48fa3 0xfc45c980310d9e 0x1c0c283855f102e 0x23c28a85170f66)))) (q (q (q (w 0x22141d88893139e 0x1fa440b47039832 0x306444289cf0a0e 0x1c0c43d895910de) (w 0x1e5402d889e97f7 0x157c40b840b0312 0x23c28a85170a0e 0x30644428c2b939e)) (q (w 0x21ec5fd8595105a 0x2c5c3d947038e06 0x166c44283b11126 0x166444b859d10de) (w 0x1b5439643b18e06 0x6843ca84e900b6 0xe2440b83f10816 0x145428b85070abe))) (q (q (w 0x21ec26889cf011e 0x1674442886f0762 0xdca1d8c7030b36 0x23c0a181590fa2) (w 0x1c0e0558b5a8dab 0x1f4626b8a8d073d 0x224e4e78507102d 0x146c2cc84a50c19)) (q (w 0x12a41dd83b70a2e 0xedc4e48896876f 0xe2444983b11082 0x273c280888510de) (w 0x16c1258724876f 0xedc43d840b0f2a 0xec4420886f0712 0x273c28088851126))))) (q (q (q (q (w 0x23c28a85170abe 0x10ac0f687b2876f 0xedc1d888411126 0x1654615882c83db) (w 0xedc0f6887b12b2 0x7b64e78501110a 0x1d9a1d8c3891391 0x33c4f588eb11da)) (q (w 0x28842f143b7865a 0x1740d086a28777 0x1ecc67986a38312 0xc840f682b3105a) (w 0x14044428507102e 0x7a41ac4725939e 0x1c5c01886c1105a 0x5844ea84b30712))) (q (q (w 0xc8462684790b6a 0x157c1f88501110a 0x1c94420808f0a2a 0x7b42d888970c1e) (w 0x205c02e85170a36 0x14623b3c9cf0a0e 0x1e54437815d0712 0x1d9c43d840b0ee6)) (q (w 0x157c626847900ba 0x141c40b808f0a2a 0x1c944208501110a 0x7b42d888970c1e) (w 0x1ecc28b851b139e 0x146e0c482888a33 0x16c60d089e71581 0x1c960f682b3105a)))) (q (q (q (w 0xc441681e91435 0xfc42da81610de6 0x14540f685170abe 0x1743928841011e) (w 0x205c28088850f66 0x7a628c89cf0a0e 0x92c0ae832d18f1 0x7a443d840b0f2a)) (q (w 0x221402e87251082 0x141c280855f102e 0x273c04785150a2e 0x10a20f4c7b30a32) (w 0x146649281ed8156 0xfc443d86d5190d 0x2a9a36ac1e9111e 0xac436a46f38642))) (q (q (w 0x1b540f6882c8dab 0x223c2d38753124a 0x145428b855f03d2 0x2e4c40b46d5811e) (w 0x29342af83f10daa 0x145c04785a70eb6 0x7a444788410a2a 0x1d6c52683a68dab)) (q (w 0x7a444783f10b5a 0x157c205879500b2 0x1b5404785150a2e 0x329426b46d58f66) (w 0x9d4144472589b6 0x1dce13c82a68ecf 0x189240bcc350eb9 0x148466b482d97f2)))))))) (q (q (q (q (q (q (q (w 0x61412381c29083 0x1b9e37383fc90df 0x136a442c09d01d9 0x102c3ca48938316) (w 0x225e0b0815d10f6 0x12d243dc4b510f5 0xc34848eb87ee 0x272612780530096)) (q (w 0x102c3ca8059074d 0x2934495887b07e2 0xfc444b85ad0eb6 0x145428b86d50abe) (w 0x1ecc0f4888f011e 0x7a6055878a811f 0x1882193c3271841 0x189a28ac685033e))) (q (q (w 0x189a28bc0c3019a 0x18cc33746d5806e 0x288a3d9c1a90f2b 0x11ac693487b85d6) (w 0x1d745328d00911f 0x273e205855e912f 0x26c647c88c11361 0x1d7a4eac56509cd)) (q (w 0x230424080db11da 0xd5c0da89f691db 0x88c11584e693cf 0x2c5e0a987a8951b) (w 0x146a5fdcccf0965 0x30662d4875d0d42 0x1ccc2914c2184e6 0x278c0df4c2b8c42)))) (q (q (q (w 0x10824f1c18909a2 0x26f41534c359246 0x31e64928a62989b 0x188254fca9f0b4d) (w 0x6143444ca58166 0x333e18d87d8997b 0x1f344448d331115 0x11ac62a4d3390ee)) (q (w 0xab41a881c098ab 0x35f65ca819f0092 0x2e3a51dc30f1475 0x339a6d8c46308d2) (w 0xdc0df4dc98642 0x374e18780269b97 0x3b26eac5cd0bc9 0x180a6ebc0c900ba))) (q (q (w 0x249447a4dd9865a 0x144c658883e9bb7 0xba41484ddd8a1a 0x7843594ddf8312) (w 0x1cdc29141e185f6 0x1ace1c283a885f7 0x3786173818d0521 0x37526f1c2790d11)) (q (w 0x309c3dc4dd585c2 0x70a613c7a30f6e 0xce26f2c019003a 0x173c1d443398ba2) (w 0x174416186049bcf 0x1d9e17287669bd3 0xc96192832f0d09 0x1d12197c6c907f9))))) (q (q (q (q (w 0x1f3a364c2a70592 0x372a6f5c87908d6 0x372e06c8433005e 0x13aa6f6c0d90865) (w 0x17fe0d08cf30bfe 0xe8a6f7c53918f5 0x13aa6f8c38b009a 0xe2c6f64df38342)) (q (w 0x2dc606a8b709bdb 0x7ca458c08f1161 0x23c52b41f3811e 0xc76047831c94af) (w 0x2a02541c08f1505 0x23c1804a81811e 0x290e0478a428603 0x2b9a30ac08f0c29))) (q (q (w 0x23c4f44ae7811e 0x2b5e0478ad693d3 0x81a005c08f0015 0x23c56d4207811e) (w 0x82e047820a95b7 0x52008c08f0021 0x23c5a64015811e 0x87e047821e969b)) (q (w 0x2efa622c08f1889 0x23c27e4bbf811e 0x1546047855089fb 0xa4a5e2c08f1789) (w 0x23c6304293811e 0x2636047898c98c3 0x1f92627c08f189d 0x23c57c47e5811e)))) (q (q (q (w 0x29a60478a6895f3 0x1d12047c08f0ffd 0x9e436447ff84f2 0x37d65cf88908d93) (w 0x1ffa6fbc30d06d9 0x2c3a147ff8b9a 0x358e0468d628e87 0x1ac26fcc3290d11)) (q (w 0x5437246b18c3a 0x32f63128cbc9bf7 0x2c00a80110e11 0x37fe2c2860c9bfb) (w 0x8a618681690451 0x38061ed83d7073d 0xdcc701c30b1161 0x22c41b64e0586e2))) (q (q (w 0x3814129825d1502 0xdcc18888b09c0b 0x352a703c26906e2 0x443a14e09921a) (w 0x2572705c0150e87 0x165c1878c5918c2 0x2c00a86e092bb 0x383626884d88dc3)) (q (w 0x383e2c1827f1045 0x17dc2b9854f13b1 0x153e26485d30bea 0xa224a1c5731285) (w 0x1b542194e118ad2 0xcac06d897316e2 0x122e248848b0752 0x124600580111bf5)))))) (q (q (q (q (q (w 0x1b5616e82e70d11 0x209a6fdc2f10f7d 0x2d1a709c7ad0156 0x136a2e0c9070b82) (w 0x2c43d14e1589a2 0x184a70bca010f36 0x5a47024e198a5e 0x38760a8877e9c37)) (q (w 0x7ca2a7c31d0a9d 0xdba70fc25504be 0xfa43064e2184d2 0x2acc1f584a49c47) (w 0x11945c7496f92de 0x5400880169c4b 0x3243db4e278016 0x38ae2e584529c53))) (q (q (w 0xa224b8c24112e1 0x1b82716c2e7031a 0x88c0d446e18022 0xc3c58e89609c5f) (w 0x89c0d44b1d8b2e 0x27405486269c63 0x38d611585349c67 0x352a71bc3ff0991)) (q (w 0x18bc27d4acf959e 0x1f4c05287b48c5f 0x1f5c05287b89c73 0x1f2c05287ac9c77) (w 0x38fe0a989169c7b 0x288a554c5051551 0x37343524a219442 0x390e29e84f69c83)))) (q (q (q (w 0xffc722c4630e9d 0x391e26584c71ad2 0x392620084070e9d 0x230421280a90915) (w 0x192c4928bc91192 0x1644738d730c9a 0x122e0a680cf0822 0x127c24c84690e9d)) (q (w 0x102c473ce47099a 0x10e446d4e4782ce 0x122c72387968873 0x10ac3da848b889a) (w 0x1ff444d8e1b1086 0x386e37f808d1ba2 0x34120b9c16302e5 0x120471f4e4781b6))) (q (q (w 0x392e20880db1c7f 0x120448b814f0f69 0x104470d887d01b6 0x55c21c4e1b9ba2) (w 0x104471c87b50846 0x203444344398fa6 0x1bf41ad8d4b0482 0x13cc635851d0d76)) (q (w 0xcac0a38dd10822 0x1f4c44d82f101b6 0x164572435b9ba2 0x36c71c87b50f2e) (w 0x210c702814302d6 0x226c3fe841106b6 0xd6e6e88e1b0dfe 0x1f4c1ad8d1910f9))))) (q (q (q (q (w 0xd6e6e884111c36 0x157a279c40b0999 0x55c3184d198a86 0x386e3da87d31c72) (w 0x22aa726cc3d0e19 0x386a686c47f1a1a 0x23fc44d85d3199e 0xcac06d8dd10822)) (q (w 0x104470484209c37 0x241470d887c9c13 0x36c71f8dd11132 0x124c59f4e1b8822) (w 0x210c06d895d1136 0x245e0a789169c7f 0xd6c70d8e3f1131 0x376c352435b9ba2))) (q (q (w 0x393e02c87969c37 0x275a4afc59912bd 0x2bfa728c29b0b06 0x325c26d4aff992e) (w 0xd6a64bc41109a2 0x66c0e943a18742 0xe7c2978a249ca7 0x360a512c38917c6)) (q (w 0x29ec28e8a251442 0x33a2510c2db0822 0x28843db88890712 0x2674369871f0eda) (w 0x1bbc37a89891182 0x141c2cd8411084a 0x160c14d8097038a 0x28861ad83a10b2a)))) (q (q (q (w 0xea2512cc970f5d 0x15b43b04a7b9c66 0x12c58247618df2 0x8646bb8ded0716) (w 0xaa413882991506 0x33c2088e41055a 0x35866b087049cab 0xc3441e832d1ca9)) (q (w 0x27405489430f9a 0xaba72ac097014a 0x215433986031c62 0x1224290851f0752) (w 0x33a445584df070a 0x230447c871f1bda 0x1bbc37a856d14ca 0x395421289830df2))) (q (q (w 0x33c37d8d830b92 0x16540468411144a 0xabe2cd818102f2 0x1edc44480cf0df5) (w 0x6cc2cd8181055e 0xabe1ad83a11442 0x1bba1d0c44b1a89 0x1f3405284251362)) (q (w 0x10442be8d83135a 0x1ebc4eb85951552 0x39424d8c5951552 0x30aa510c595012e) (w 0xe7c06a801b0782 0x1b4c6f68d4b0746 0x1bbc37a82011182 0x604510842519be))))))) (q (q (q (q (q (q (w 0x13442ef8411192e 0x2341ad89b10712 0x26c60678e0881ab 0xe8208cc59b0231) (w 0xabc1ad842b01aa 0xabe2be89d681ab 0x23fa1adc5690c05 0xe6441448ff865a)) (q (w 0x289606a87a29443 0x20a43fc8b051a95 0x35437f88329857 0x2b3c0c08e528dff) (w 0x288464bc4110df6 0x15dc51280cf0a0e 0x374406a882f0dfe 0x118c23480149443))) (q (q (w 0x1141cc8c2a9c63 0x33c2bb86ff1442 0x10446e8882f144a 0x2b8c41446ff81aa) (w 0x20bc0678507192e 0x30aa510c0d51ba2 0x1bfc510804515c6 0x20bc4188a25019e)) (q (w 0x1bfe20880d51ba2 0x245a510cb0f0841 0x141c0e949178902 0x30ac0c0819b008a) (w 0x20bc20886fb159e 0x20ca0e9c8291ba2 0x33c0e946fb958e 0x1bfc2c98aa90f46)))) (q (q (q (w 0x3566e880d5105e 0x262a0e9c4111141 0xc5440f46ff8b26 0x89c30148a18f82) (w 0xac447f8842944b 0x23fe06a82b51ba2 0x226c43e842b0915 0x210c6e887b50872)) (q (w 0x10e66e882b50562 0x174c6678d2d0fa5 0x210c21c89051132 0x226c43e87b50562) (w 0x23447f8dd1056a 0x24346f6443981aa 0x136a245c4110842 0x10e23b0c4210ec2))) (q (q (w 0x1ed40678411122e 0x10e66e880d5056a 0x2c1247fcaa101dd 0x33a2486cded0716) (w 0xb46bb4917960a 0x6a40ec81909543 0x19ac33882ad0ec2 0x1bd43128a650e3e)) (q (w 0x3824210848b0df2 0x274054848b8822 0x6cc3d180cf011a 0x14c24547618872) (w 0x299432a8b7301da 0x10443b084230df2 0x6cc3d180cf011a 0x102c3c2448b8872))))) (q (q (q (q (w 0x2c165e580ee8ec3 0x122a587c1671a39 0x20bc15b881f0656 0x35621c80d51ba2) (w 0x313a21cc23b0639 0x336c245c9d90476 0x2b725e5c5990ba6 0x2cb44434c2b8a4e)) (q (w 0x174c59f8e0908f2 0x333e2348e44992f 0x347624c849f0e9d 0x11c2722c4791659) (w 0x150452b447188aa 0x1d0a728c3010622 0x382a3a1c4631c62 0x3b2729c46108ce))) (q (q (w 0x2dfc45e4e558096 0x395e1758a8496ff 0x278272cccdd1681 0x24361c5890d005a) (w 0x368a72dc19b0555 0x299464c4e5d8902 0xcac35388f09cbf 0x188419246a78822)) (q (w 0x398e6e887b49cc3 0x13ba732c14b0f2d 0x124c4558a0b0ef6 0x4cc5cb44ef8192) (w 0x108c57986310df2 0x4ce06480ab0822 0x34525cbc469175d 0x33c19f88f10926)))) (q (q (q (w 0x2dfe0558b7e9a2b 0x399e06a86a70f49 0x1be2734c14d01d5 0x23246804a5194a2) (w 0x5340758d018c96 0x170a735c0ab0192 0x28343af4e6d8a0a 0xcac46848fd91fa)) (q (w 0x1a9c06a4a0d829a 0x381e0b48e068d4f 0x3512704c0db1c11 0x14745854e6f856e) (w 0x1bbc4608e469617 0x73a723c4110842 0x662738c17902f6 0x50c54a4e738046))) (q (q (w 0xb6c5dc8dae9ceb 0x2dfe0558b7f1c36 0x2ee6067814f08a1 0x39de23f8e1b8156) (w 0xe6270dc4811c35 0x69c6bc4e798aee 0x34d669a88aa9cf7 0x39f623084670e9d)) (q (w 0x7ca253c273094d 0xc8c6fc4e7f8a4e 0x368e2498da29bf3 0x782740c1610c61) (w 0x3ec0a04e8383fe 0x50606d8d3481f7 0x2762742c64b01d5 0x28b45f184790a5e)))))) (q (q (q (q (q (w 0x104461e86fd0e4e 0x23f2743c3890b32 0x11b471248fd8712 0x24c421583a09c4b) (w 0x3a2625485a50366 0xa1470b80db160d 0x164c55487af01aa 0xdcc2eb87e49d17)) (q (w 0x164c18a81690fb2 0x1e7c3d287ad1d16 0x3a242d281b31262 0x2bce0558af28fcb) (w 0x2bcc23c8db30c21 0x2ac20885d30b32 0x36ce055839495e7 0x1f9606a81330fc9))) (q (q (w 0x10ba663c99d198d 0x2324460899d0bfe 0x3a26119820a8bff 0xe243d081a11479) (w 0x28f613987e50822 0x1044745c18912f9 0x1f62747c2731d1b 0x2b8c3d74e91862a)) (q (w 0xcfc69a4e938b26 0x28f651e8e929a6b 0x12a4749c44b0cbd 0x13da74ac59b0856) (w 0x251c40185490b72 0x175c1e881f3175e 0x367c09585850baa 0x5a4447846b0fb2)))) (q (q (q (w 0x385c18a8e951c26 0x1e7c1428593012e 0x152651e87af0b36 0x3a560cf838b13c1) (w 0x3a3a745c2731d15 0x28f42d289310a92 0x17fc38c8cc48a93 0x24c42a484110712)) (q (w 0x15263d285a5147a 0x2cda2ffce4d0959 0x11e40a04a3d87f6 0x151430789d90642) (w 0x242c6c685990f5e 0x164c1428e17062a 0x331a0a0c2730ba6 0x136439187190cfe))) (q (q (w 0x14740a084d10312 0x385c2c983151272 0x11e468d4141850a 0x136630789d90642) (w 0x5043d04b378ba6 0x1f943d087b91d1e 0x155410f41418a92 0x2b260d08ac88aab)) (q (w 0x2cda364c8c90d91 0x1f0c71285990a7e 0x174c2c985f50162 0x174c2a384d8966f) (w 0x20f41c48ac889b3 0x20242cc827309b2 0x2cdc18e84110fca 0x3a3c3f180b10f86))))) (q (q (q (q (w 0x15240a08809108e 0x1fa441441418fca 0x81c261802689b3 0x24cc2258207861e) (w 0x3014159879f0856 0x1f943d182b3061e 0x25440f45498282 0x5060a085490fd3)) (q (w 0x1e14152c15f0549 0x1f0438281650caa 0x50c0678d871156 0x2b262158e928a93) (w 0x50259bc4a90b26 0xacc6144cc79cee 0x231e06788c69a37 0x10ac68d8829100e))) (q (q (w 0x331c23f85930952 0x2cde0a087e5166e 0x3a326c3c56d1305 0x1e52726c2730156) (w 0xcdc19e81a9031a 0x1a846d782ab14d6 0x109448686f914ca 0x9cc06780ab0822)) (q (w 0x22aa3cac4e11c9a 0xe54409490d9ac2 0xe563ca80ab1c9a 0x1e5606484931219) (w 0x209c22582b31265 0x7cc4a38e429ac3 0x223c2c285d71b3e 0xc543ec846b02d2)))) (q (q (q (w 0xacc2dc87df1402 0x164c57180970b26 0x23d232fc5930cbe 0x16fa083c05d020e) (w 0xc3c62c8e77840e 0x1743ca4e8d8566 0x33c567465f8cbe 0x2bfa3cac8290342)) (q (w 0x10443ca82b3061e 0x1e9c4144aff812e 0x358432f8aff1d1a 0xe542c984110856) (w 0x2bfe1598e768cbf 0x197c40387db1022 0x1f9459b83950b26 0x231c41443958282))) (q (q (w 0xc3c602465f88fe 0x166c32f88c78566 0x331c1ca81410fca 0x24a404b8bb88cbf) (w 0x331c32f8807061e 0x160c0a087e508fe 0x514228465f872a 0x502228c0c90926)) (q (w 0x231c3ca4b379a2a 0x34d23cac59b0822 0x2942284cc78926 0x5043f287949a2b) (w 0x11423cacb37072a 0x26b449487bf012e 0x1e544038811061e 0x15f42c1865f166e))))))))) (q (q (q (q (q (q (q (q (w 0xe560a087e5072a 0x502228c4811771 0x33c579465f9c36 0x20cc18789288f2b) (w 0x218a579c5890ba6 0xd8c458804507e2 0x53c4b780ef095e 0x195438582a50f0a)) (q (w 0x10c423287051182 0x12043ef8a010a92 0x104421582b31066 0x17d42f980cf0952) (w 0x30a404b8af30b26 0x197c25485930856 0x28022a4c141072a 0x5042a48315061e))) (q (q (w 0x201a228c14108a2 0x10ac32f84511a36 0x114625487e50b26 0x166470d88c71065) (w 0xe540a087e508a2 0x1526726814088a3 0x20144408aff1065 0x164c748465f8b26)) (q (w 0x218c500891a90c7 0x13f2579c5d3104e 0x2bcc159830f18b2 0x5043f285930cbe) (w 0x15262a48451072a 0x33c3eb80a50c79 0x16646c1888110c6 0x50420885490afa)))) (q (q (q (w 0x19322a4c451072a 0x2940a280eb1bb6 0x174c06488630f7e 0x11442a4881d1022) (w 0xe560a087e5072a 0x2022228c52f17d5 0x1f940a080ab020e 0x1fa40a080c9072a)) (q (w 0x1dec5f84107872a 0x50623f88ab1416 0x50444a87950f61 0xacc27e4395820e) (w 0x50444a83951056 0x506083883f0fee 0x50408380cf0f61 0x14342088cde8283))) (q (q (w 0xe563d880ab0a22 0x25c0528deb1639 0x143420882b319be 0x20aa2a4c7b10a22) (w 0x20fc0a08549072a 0x13bc3d84141820e 0x143c0a08599112a 0x22c2083c1070a26)) (q (w 0x2a2c07641418a4e 0x13be06d8b3e872b 0x24e22a4c42b0895 0x158231ec7fb0282) (w 0x36c663465f8a76 0x398a3cac2730ef7 0x5042ad47e5820e 0x5064c685390ff6))))) (q (q (q (q (w 0x13da3ddc5470f75 0x1c3425647f78a8e 0xa140d982bc90c7 0xac40838e3e95e7) (w 0xc4c45887ba95ff 0x364c37747bb95ce 0x257259bc4230df2 0x4cc3f2495d8562)) (q (w 0x4ce6e88107105e 0x12ac23c84cb10f9 0x2e4c455814307e2 0x193436786fd01de) (w 0x10ac2268411187a 0x1f9408380cf00ba 0x206457f81328fcb 0x4ce6e881070fca))) (q (q (w 0x1f961f8826b0ac5 0x167c0f98a690fed 0x29a629285628fef 0x41c0998dd11085) (w 0x2cb425b890a820f 0x8242ad41338ba6 0xb6c50d4aff8a4e 0x15d4080845e9773)) (q (w 0x8c42ad4c298af2 0x1bfc3dc4237846e 0x24f427846ff8572 0x13c619689b306b2) (w 0x17e24a0c24b1281 0x27ba2fcc5d508ca 0xe0c3e849b38d42 0x21443e8c3f10a3a)))) (q (q (q (w 0x8cc11a85610ab6 0x133c57f82cf03e6 0x14041cc85390ff6 0x41c1a686fe95ff) (w 0x1ee474387ae8dff 0x3a2c05586ff0a02 0x2b8a37fc7950822 0x1bfc26c8cc78572)) (q (w 0x1bfe2c98107069a 0x9cc66388fd1025 0x201c2c98107069a 0x104464a46ff8dfe) (w 0x30bc0ce8a1091fb 0x372c31086250d0a 0x2cc21086ef1182 0x19f42088e8b013e))) (q (q (w 0x15b414482dd1c5a 0x23f434f872113f2 0x41c0c4888d10ba 0x1bfe37f882f1032) (w 0x3ba47ec6250da9 0xb3c18f40498092 0x331e1398d24992b 0x702144c1830511)) (q (w 0x37474a4d1b809a 0x34d62c98d5081bb 0x36026abc4a11aad 0x164c3ec4d618b3a) (w 0xa7e1bc829e8fb3 0x356220bc4171add 0x2340434d59811a 0x35be1588e04810f)))))) (q (q (q (q (q (w 0x28326b1c0c91ac5 0x6945a44a0d818e 0x153e235854e9693 0x1b6a6c0c3151ca1) (w 0x112c5b346db8b36 0x1ee26c1c5930a02 0x109437c86551bae 0x166c5644d938822)) (q (w 0x33c722890c9593 0x4ca486c5d300ba 0x1e7c2808b6715fe 0x364c2c98ac9121a) (w 0x11e461287a08267 0x174c3fd8b2d0642 0x207420884250dde 0x1bc440e41338266))) (q (q (w 0x3974083490d9116 0x104474088769593 0x35fa57fc0cf020e 0x2cdc6c9c4790a5e) (w 0x68406784111a52 0x55c5724aff95fe 0x1e9c57f84a91a66 0x10442ef805d019e)) (q (w 0xcac0d747a7820e 0x6be3d781a10712 0x243408384110f4e 0x55c4d687be8f4f) (w 0x41c56489a71022 0x204c1c487a10ba6 0x1bfc099890d0f4e 0xec43bc87ae8267)))) (q (q (q (w 0x164c215844b0f5a 0x1e9e48d81070763 0x224c4c1819d1979 0x15a42b285d11376) (w 0x14746e280a0921b 0x133c0cd8cdf0382 0xe0c29784f509f2 0x1be433f8a2d0c12)) (q (w 0x109437788f91182 0x6dc4dd49a78822 0xf0466f84df0ada 0xe7c02a86270752) (w 0x1b4c37c8a651536 0x6de21286f50e3e 0x161428e89e90be5 0x13e427d8cdf0a7a))) (q (q (w 0xab4154819b0ada 0x123c0db8383085a 0x1be45328b710912 0x23046f68107065a) (w 0x6de20884250dde 0x92c2b0840b0efd 0x18244d3852f0482 0x2dc46f6890d036e)) (q (w 0x299446088f90e3e 0x109437c86ef0dea 0xcb404685930822 0x166c3d8879f020e) (w 0x1bc43d741b78a02 0x6de48d87a7036e 0x6dc0838da30f41 0x39fa099c6ff0266))))) (q (q (q (q (w 0x6de2fa85f70bae 0x144466f46f1863a 0x41c20886a70a1a 0x41c3d886a68f4f) (w 0x269e44a86a6921b 0x3c2099c7a70265 0x1ed23d3c15d00b2 0x2b1c44d4a2d829a)) (q (w 0x13a2564c1331537 0x36c64b4ae598a2 0x4ce0998ac915ff 0x192a564c15701d5) (w 0x61c14649b5936a 0x56c0b0879a851b 0x2940548d62966f 0x15c0ae88fe96e3))) (q (q (w 0x2b3e0d08ace91ff 0x2dc4686881d1116 0xa142c984110ef2 0xec43dc4b71820e) (w 0x112c0838b710f42 0x2b3c43b43b18856 0x33c2c984110ef2 0x112c1d887ad1022)) (q (w 0x2a6c099842b0dfe 0x1e7c05287bc8763 0x2b3e72581068f7b 0x29945538d8310ed) (w 0x35fc23c88ab0e0a 0x36244b7853f0642 0x38f40678d471196 0x20442cc842b0f5a)))) (q (q (q (w 0x1bfc567887d0266 0x83c01243b18762 0x351c2fb8bed0bae 0x9623589ad0636) (w 0x22ae3d080a50f7d 0x25c0128ac71c75 0x25be37f83b10266 0x10c2567c4010991)) (q (w 0x1cac5058b631b26 0x6844b986a90d56 0x104405280cf0f9a 0x8cc2b04431820e) (w 0x1de425b84bb189e 0x2cb43fd85390a02 0x26b43de85d30b26 0x10c40d7472b8ba6))) (q (q (w 0x41c20888ab0e56 0x1bfc4b785d3135a 0xd120d7c3b10266 0x6bc57f43b1859e) (w 0xd5617683548863 0x6be0d784311535 0x10c62858c250d71 0xcb429980931931)) (q (w 0x1bfe2c98b668127 0x6bc395c82b01a9 0x6ba099c1330156 0x1f32099c133121a) (w 0x1c9a486c7af014a 0x143c4418be310ce 0x164c0838aa90d4e 0x6bc09982b5020f))))))) (q (q (q (q (q (q (w 0x4cc57f8a9b0267 0x387c51887f68267 0x1fde6e88132835f 0x7ca433c8970b55) (w 0x225e2cb89e9170a 0x5fc40285391661 0x15dc2fa496f82f6 0xba450d49738b0a)) (q (w 0x2a6e15c86da9463 0x106406188e501d5 0x239612189568187 0x82a57fc53d0ac1) (w 0x2f7a105c36f04ae 0x3a241b9425780ba 0x83c0cc4b3186da 0x7ca011c1cf0046))) (q (q (w 0xadc55441998466 0x16140bf8c4e96e3 0xb7c1768688970b 0xb8c179868897c7) (w 0x9d613a828a85c7 0xb9c14881f706bd 0x18f63dd863c97db 0x70a3ddc26d0ac1)) (q (w 0x5843d44c978496 0xddc1bc842e997b 0x12c1c588b686f3 0x2cc60b48b30916f) (w 0x22da024c0cd0091 0xc5459840cd819a 0x2cc60ae8cb8916f 0x129266fc2231aed)))) (q (q (q (w 0x20da686c3ab075e 0x27da06cc62101b2 0x1e6a694c33d033a 0x9cc28d4d3386f6) (w 0x267e4cf8ccc8a37 0x33da056c0ad1a21 0x23c2666c0eb1516 0x28fe19f80db147e)) (q (w 0x358e13482b106d5 0x1d4453288c11829 0x16b260ac5ad0eba 0x23244764d839b2a) (w 0x78c0f3834a91db 0xc4c458808e83cf 0x364c61588b09b27 0x78c51b4c2b8b32))) (q (q (w 0x365629f8d7e946f 0x341a6d1c1111d09 0x15ac5724d079516 0x13ea4f0c9e10556) (w 0xe643fa4ae59cb6 0x231c2df47f582fe 0x2f1468c48c78566 0x2cb2181c30315ce)) (q (w 0x2b9c0db4dc58932 0xc3c1588296836f 0x28fa573c17902fa 0x10142624a3f8926) (w 0x376e13c8d789b97 0x35ca537c1a114dd 0x375a702cc250c96 0xef41bf49f393e6))))) (q (q (q (q (w 0x1d7c2b78d4a9baf 0xcb42498e048ebf 0xc6618c88969c37 0x278a487c493121d) (w 0x1a224f1c67f0342 0xfcc1d44e3f866e 0x5140774e5187ee 0x363a72dc05d019e)) (q (w 0x90c1ae4e5d97c6 0x3974194c3291cc7 0x325e02d8c969cbb 0x216619f80db10b1) (w 0x383670681b51681 0x398a5ecc51d17b1 0x5246424e638662 0x3a060a487d69cef))) (q (q (w 0x3a161f882410abd 0x1f7a450ca3b1141 0x6846c14a3b98b2 0x20dc06980d898b3) (w 0x3660c581bc81a7 0x225241bc05116c1 0x91c1af4b6197e2 0x38d43004bf185da)) (q (w 0xe0c2168ae48c03 0x29c04d8626885b 0x2e365c6856095cb 0xea271ac405175d) (w 0x14c1d14e87877e 0x106620c8d3e9d13 0x1d7e46080cf0ebd 0x13d427b80431455)))) (q (q (q (w 0x27a45a588968087 0x26455a8624912f 0x7e0c5801e9457 0x1f8a55acc330ea1) (w 0xf440414ae795ce 0x1e8c53788068107 0x154661585509697 0x30ce127861d0d1d)) (q (w 0x2d9a69fc32d1039 0x260a73cce790a02 0x260e0c480f70ade 0x16a2745c44916cd) (w 0x25fc5f447558eaa 0x15e421e4e8d8852 0x3a460b484c69d1f 0x1446288850f09c9))) (q (q (w 0x18a28ac19d0a29 0x2d7415540638786 0x9cc04d80a70a2a 0xcf40d28e589d27) (w 0xa2c48e85e89cb3 0x25f274ac2f70162 0x8d458d4e97830e 0xb4408b81029637)) (q (w 0x2d3c3d34e998122 0x1eac43580a517d2 0x31c441c87c90f1a 0x17c428e87790aae) (w 0x3a6e2ea84610b26 0x40c21f800d0735 0xe6a006c2d11d32 0x15cc42b42d18082)))))) (q (q (q (q (q (w 0x2fa2006c00d0bea 0x2ac5ef47598eb2 0x1e343d5882500b2 0x15cc62385b290af) (w 0x106c5d981170bea 0x11842ea89af098e 0x26bc3fb8856935f 0x131c0a1816d12da)) (q (w 0x1184262840b0baa 0x16cc0208cfe90af 0x106c5d9800d0b46 0x1fdc1da87ab001b) (w 0x131c42b81690baa 0xed40064c4788c2 0x118426381690baa 0x1e3402c89e4801b))) (q (q (w 0x5a470b8c47001a 0x1754205885712c2 0x13141f884c70286 0x5b242bc7f708c2) (w 0x1314263840b001a 0x16ea006c9af08c2 0x45c22f85570b02 0x170a08bc4c5098e)) (q (w 0x102c2ab8e9b06ce 0x11842c985f10bea 0x17d42f881170baa 0x175400688710b26) (w 0x1fdc23084c5098e 0x319c1d2400d90ae 0x1d6c32a8a4d01de 0x52c3c341178eba)))) (q (q (q (w 0x15c5ef43a5829a 0xc4e1898cbe88bf 0x21c22c0c7f71049 0x1fdc3f641338266) (w 0xd9e1b385f690af 0x157a4d7c14517bd 0x2a8c5ef49e587d2 0x32fe02b8360988f)) (q (w 0x276267fc7f71861 0x441cd4e998b42 0x10147054e9b87c2 0x3a7e058857e9d3b) (w 0x32549c49b1525 0x15cc7474ea1892e 0x2d7e2be8b5e9d1f 0x1f9a751c00501bd))) (q (q (w 0x3ca752c5450722 0x6407540f385ee 0x2e843424ea781de 0x3544124ea999c6) (w 0xbd41444eab9056 0xb401784e88513 0x25a2756cbf901de 0x25a646a8a851742)) (q (w 0x265c2d58cf11781 0x9e40168d7899e3 0xaa41568ea701de 0x29945b9865519e2) (w 0x2eb2678c5ab0eba 0x163c21e49099212 0x374441c45838b06 0x11462288c7e9d5f))))) (q (q (q (q (w 0x92c02d86790385 0x5a4180836c8cf3 0x3ace2248d449d63 0x263a3f5c2eb0fd5) (w 0xac46ad498f8a0e 0x3ad6018880e9ab7 0x2e4c4034eb7904a 0x3aee50a89829d73)) (q (w 0x3af60bd817f09f5 0x382a75fc9f10f45 0x39c2760c4a30942 0x1b243194e7184d2) (w 0x5ec007862e8d93 0x127474c417b82fe 0x18be1968d7082ff 0x327c761c387073d))) (q (q (w 0xf6e1ed8956993f 0x3292349c693049d 0xfdc4ab4ca5813e 0xe342754ec5896a) (w 0x10542114ec7834e 0x3312765c09f1d93 0xf841cd499f933e 0x3b3e65784229d9b)) (q (w 0x1f7c18785971475 0x3b4624284ac9477 0x3aea639cc730959 0x1e243ef4ebb8156) (w 0x5f404b80ab0f7a 0x165c3ef478982f2 0x3aea3c4c0ab0f12 0x344a3dec18914da)))) (q (q (q (w 0x353a536c75d0d82 0x264426b4d4f82ba 0x1674224843c9323 0x3b4e1778df89d77) (w 0x3b5613982eb0279 0x2dcc154804b1bb5 0x186c4ed80ef1d4e 0x274054862493b7)) (q (w 0x2e1e02e8b869bb7 0x10276bc49d1d75 0x125c0204ed98936 0x176c0d787e69db7) (w 0x14e428185850bb2 0x159451041af965a 0x31c15247e78ace 0x28863f385e2854b))) (q (q (w 0x17aa76ec09b0005 0x345a76fc6bb11aa 0x1fdc208889d05ee 0x3b8628085609a2f) (w 0x30d25edc4d117b5 0x26aa771c925116a 0x1dc40e1405f80be 0x68426886988387)) (q (w 0x26ae0d08ab68d33 0x222a4f9c27313e5 0xe244f04ee594de 0x26d407749e18342) (w 0x10f2773c04b034e 0xfac21f4ee987d6 0x1745fe43eb87d2 0x18840258aac97fb)))))))) (q (q (q (q (q (q (q (w 0x12c01980ee955b 0x1743b88ac09dd7 0x168c1c88aec8ee3 0x80c0fe87489583) (w 0x3bb6172851495db 0x1faa777c56d1919 0x25ac5e247eb84e6 0xb6c2b589909de3)) (q (w 0x249445a8703084a 0x17862b285e09323 0x42a17dc65b05f5 0x90c285410b82a2) (w 0x338c6248685064a 0x1b0432a88d51802 0x11e425887170e1a 0x142e0b0882b1042))) (q (q (w 0x1a1c4ab8c2f1811 0x12d45b283f707e6 0x1afc38b8ba119c6 0x1934329865511aa) (w 0xfcc5d386dc8cb7 0xd72604c92507ee 0x1c5c3608ce3064a 0x2e846178c09096a)) (q (w 0x2d94728432591aa 0x189c192870d096a 0x2f5c55d80c50c4a 0x58432d8c4916da) (w 0x196e4578c86864b 0x382a604c5ab105d 0x11541f18e51878e 0x36f458f84349de7)))) (q (q (q (w 0x382a58fc0cf1182 0x1ca6dec4070802 0x33745b1423d847a 0x1da438e8be899bb) (w 0x201c28084d88ed3 0x10409f839a89b3 0x15e42da8e8f165a 0x13fa77ac59d0aea)) (q (w 0x141c15c4dff9bfe 0x3be602e8b109def 0xec62cc83b11565 0x7ca77dc2b90b79) (w 0x3bdc7454efd8476 0x16644a684491266 0x3b02499c8310b02 0x8cc4118eff948a))) (q (q (w 0x141c2c081eb0476 0x382a119c8310b32 0x11b42328ec11b2a 0x365470b8b829b2b) (w 0x25343ef8233189e 0x1e8c0b083210ba6 0x209c40f88310b02 0xec469a42339266)) (q (w 0x31321d8cec10c16 0x1cbc3938a65124a 0x20a429781a116c6 0x3bec1d885011afe) (w 0x8cc40383210b32 0x8ce4188581129a 0x369423685251205 0x7ac4118ec11a6a))))) (q (q (q (q (w 0x16642fe85a50466 0x382a0f5c8310b02 0x1f7c615423388ca 0x33ea0f5c83103d6) (w 0x7ac6a98827018e 0x1f043d188310b02 0x336c7608d35063a 0x20c42c081eb0fbe)) (q (w 0x240e49587208763 0x7ac55985410761 0x33720f5c8310b32 0x1cbc53281a11722) (w 0x1fdc41843b196c6 0x2e462838c709267 0x30ae0f5832d1065 0x54c3d184870505))) (q (q (w 0xa0e0f588331856 0x275a534c40914d1 0xa0c40f8c2b856e 0x24cc412859d1062) (w 0x1745288992989b 0x385c0ac8c4d100e 0x22cc2104a518f82 0x249447c832d189f)) (q (w 0x336e258870d0e16 0x702528ca510f45 0x9040cd84d71522 0x158427c851d099e) (w 0x2a46280855917d6 0x14f4378846d0465 0x3bea119c7df0a76 0x2534626859d069a)))) (q (q (q (w 0x337649988250a02 0x1b3c54883f11d71 0x147457e89fd0706 0x8cc5f584cf196a) (w 0x1e8c02e8a510a02 0x25344188cdd103e 0x1e12119cc4d100e 0x3ae451e83f10f76)) (q (w 0x2d8c297871b100e 0x1c6e403805d0342 0x2fa475c83f31755 0x22d452681c1174e) (w 0x1c9c396867f124a 0x16e40d0871b0e5e 0x17411988291042 0x1c6e62688070f46))) (q (q (w 0x12ba396c16518d9 0x28f43698711090e 0x1cb43c2815f07f6 0x20cc40f88a10e36) (w 0x201c528810d03d6 0x1c6e3d18831189a 0x2fa45ed88eb1751 0x2674388886f174e)) (q (w 0x1b4c33f8925116a 0x1b3636b86cf0d9a 0x249445a8d5f0849 0x1cd471980f10c9a) (w 0x2e9a3ddc6870752 0x1eec5bb8927924e 0x296c1f983f7071a 0x1c6c0b086cd1d72)))))) (q (q (q (q (q (w 0x20ac41087a300ba 0x8cc41481eb1066 0x13a2366cc4d100e 0x1b5a38dc4d10cc2) (w 0x1c8a3ddc1a11a56 0x2a4628e84d71a56 0x157c2c38ee91c15 0x9b454885f30bf2)) (q (w 0x3ae451e83f10f0a 0x68438d83830f76 0x207c4508a7f0f46 0x20a426886cd0506) (w 0x201c528810d0466 0x24cc412859d189a 0x7ac419894d1062 0x394c21b8e0a8467))) (q (q (w 0x3afa141cea115c2 0xffc74e45f98286 0x11242fc82828d9b 0x7ac41987a300ba) (w 0x8cc41388310b02 0x11245c841eb8342 0x201c11988271062 0x7ae418858103d6)) (q (w 0x2092141cecd0995 0x7ac41487f71a12 0x20c44a68233104e 0x133424b8dbc83d7) (w 0x11a47054233898e 0x8cc2318a930bf3 0x1d0c263423382ce 0x369a3a1cae11ad2)))) (q (q (q (w 0x2db46b58ba10152 0x180c29987a701de 0x1af447c88d50c36 0xccc1ae86b90d76) (w 0x7ac41588210b92 0x8cc3c2805902ba 0x29f23ddc8290f46 0x127415c85071dea)) (q (w 0xe8a450c1eb0bbe 0x274430d80ef062e 0x1de41ae85790d7a 0x1640ae859d0f76) (w 0xccc3d182330f0a 0x1eee5d38956862f 0xfe41fa892517fe 0x276c582864d0d7a))) (q (q (w 0x92412280c701de 0x5740f5882b1042 0xc5c19987a300b2 0x228441982330f0a) (w 0x125c3664245903e 0x2af218bc4c7099a 0x9143e0884f02ae 0x7ac40f88a11066)) (q (w 0x51455f42458f46 0x125c2fc484f8f46 0x5a45708743062e 0x17e619f8b82862f) (w 0x1f0442786650c99 0xc5e403805d062e 0x199612287a3056e 0x132c26383e11ca1))))) (q (q (q (q (w 0x176475d85bf06ca 0x184c30688dd0aea 0x5344e645bf893a 0x213e15b8e6c8e87) (w 0x161c67e84ed1dad 0x112433289a889db 0x3a3c0208cb29143 0x127445085791cf2)) (q (w 0x16fe224859d0b7e 0x2286224866512b1 0x174499c14515a9 0x1e8c759831694a3) (w 0xc5e45085b50892 0x112418b86650b85 0x3bf22daceab062f 0xb3c2b185610426))) (q (q (w 0x22861c683a28427 0x1e8c3c28e1708bd 0x117e0a1816b02d2 0x2702548c51d17d1) (w 0x2a145844b6d80ae 0xdcc1b882db0642 0x66c59d4b098b92 0x14bc28e802313fa)) (q (w 0x8e26885610ac6 0x263c59dc71f16a9 0x16f42bb8bea931f 0x18fa5aac59b0a02) (w 0x15d42cc863f8686 0x2f6e6e686fc9723 0x2cf64128b3d0f45 0x209c1a08bc515f1)))) (q (q (q (w 0x2cf423c84810c22 0x20945c885750b32 0xdca1a0c7df105e 0x350c4144b3d8aaa) (w 0x20bc28386c7100e 0x16642de87a31723 0x5a459e4c4d905e 0x16f43ef8c4d104e)) (q (w 0xdc259ec82f0b32 0x16642de81690aaa 0x2cf41808343105e 0x2e442de4b3d8fbe) (w 0x2cf4413882f0b32 0xd0641283410f46 0x2ca62cc8b2917d5 0x145259ec30106dd))) (q (q (w 0x2d147704b9184f2 0x14e44c68e790b0a 0x1f7c53788290732 0xadc40388250b32) (w 0x2d1641783410f46 0x8541b28459024d 0x2ca477983e3094a 0x295c7708d810ab6)) (q (w 0x14e42db898d0a02 0x209c0f585df0fbe 0x1164537882888b3 0xadc40387a3168a) (w 0xd0641788250682 0x16dc4c685011dfd 0x16fc41387df0a72 0x7dc5238bb088b3))))))) (q (q (q (q (q (q (w 0x19ec3698bfd0382 0x14ac32883350676 0x31c0d0805d1576 0x1164414834d1056) (w 0xd042df8827029e 0xfec52a4b45905e 0x3604396878500b2 0x201c15b82690a0e)) (q (w 0x16fc413814f168a 0x1e8c41783410fbe 0x1bd4022898e8683 0x13443d189931622) (w 0x16fc41384591052 0x116641783410f82 0x1f044c7cef90f45 0x209c22c88070682))) (q (q (w 0x26d222cc82f0b7e 0x15bc5ca80cb033e 0xadc4c78806936b 0x20bc2df882708b2) (w 0x1f0222cc3410f82 0x116441283411cb6 0x263c2da8806931f 0x2b6422586f90caa)) (q (w 0x20941a087c1105e 0x13621a0c7a308b2 0x2d2a26cc5c31a8a 0x39e441484d9056e) (w 0x1164412882f0682 0xcdc19e86b08683 0x1c2c29088f90c0a 0x1724258894513da)))) (q (q (q (w 0x11661a6882b029e 0x2e9a26cc38314b5 0x224c14f45b5924a 0x14743b48a20928b) (w 0xadc5aa855b1052 0x263e0f5850704d2 0x2c240a184871231 0x20cc4c789198a5e)) (q (w 0x7ac13482b70682 0xc043e0498f905e 0x20cc22c87a293db 0x121c41781eb0682) (w 0xd0441987a31df2 0x20ca22cc98f100e 0x2c0a42cc34110b2 0x209a4c7c4490cca))) (q (q (w 0xc5e4178459062e 0xc5c412849310b1 0x374418bc3411066 0x209c6a684b08683) (w 0x23c0a1845f1062 0x1bcc1b5837105b6 0x16843ef82bd0342 0x29941a088251066)) (q (w 0x169c3ad892b0eba 0x20a42d281b30f46 0x2db43c2408f862e 0x19fc047824104da) (w 0x1e8c41485a70eba 0x53c642408f862e 0x1e8c23c849d104e 0xd044128833062e))))) (q (q (q (q (w 0x5144f6837288b3 0xaf40638be10286 0x17422c8bbf03c6 0x16843d1808f131a) (w 0x6cc2d287df1066 0x23e1a08825062e 0x39e65180e70735 0x8f21a0c7551491)) (q (w 0x12c310423d87da 0x385c21443ed80a6 0xf8446e88be88b3 0x15bc61e43e587ca) (w 0x2664767445f8552 0x16ac6768ab48de7 0x11623aac33f018e 0x326a22cc753124a))) (q (q (w 0x3b04596485997a2 0x1d562438754917f 0x1bc42fb8c291cfd 0xc744bc8e0b08ca) (w 0x306c63749ed8fbe 0x2ad61368cca9443 0x2b6629f84a31d31 0x120c581c3f30959)) (q (w 0x180630086049613 0x2c5a5a2c56b0841 0x26644c94b178656 0x1b6108806c9697) (w 0x846054829f0841 0x1f1a5b6c5a1177d 0x9b44e74bd182c2 0x16847608040939f)))) (q (q (q (w 0x31b623e8956989b 0x2f3a637c1ff09bd 0x126c7054bcf890e 0x1643b04c9b892e) (w 0x7e41ae4761874e 0xcb46788bd1196b 0x16bc3ae86c102c2 0x57e0af8cb89997)) (q (w 0x33c265cc5750c19 0x300c4204cdd83f2 0x2fa426d8a5b1d12 0x195445a86d30e2e) (w 0x2106268864d0ca2 0x122e2e9848b0c21 0x2862122c2451669 0x1c5c35080b1138a))) (q (q (w 0x6624e2c70d124a 0x29c76e4a1985a6 0x18342ed8e1e9a57 0x8240cc4d438ac2) (w 0x6c4b34199859e 0x3b2104c765014e 0x28c3e44d459546 0x35fe4128d4d8f56)) (q (w 0x365605f80c51cc1 0x17726d2c56b01ed 0x304c2d4441f883e 0x106c50b45dd80ba) (w 0x1d0c0a6864e942f 0x304e3fb87aa8c9f 0x1e3a6d3c7f7101d 0x2c44714dbd82a2)))))) (q (q (q (q (w 0x1a6c3e948e38d36 0x35d42d7469b9132 0x38ae2098e2a9aeb 0x21ee3a988d510f5) (w 0x5da728c16b1525 0x4c38a41778146 0x216a72dc00f0012 0x299449289bd937a)) (q (w 0x39862d6875d0ea6 0x396e45883211cb6 0x26664cc87890851 0x235467181911dc5) (w 0xaa471782aa9cdb 0x18646ed8ec89c5f 0x12c02986670cd6 0x84610884289cff))) (q (q (w 0x7c66d5890903e1 0xbbc1ab81fd0bc9 0x17962c9813283fb 0x1de2744c59316e1) (w 0x165c5734e9d8b26 0x18e102806295cf 0x2e12574c2b315d1 0x11ac5874b858aee)) (q (w 0x225e0bc88969d57 0xf9275fc41b1db5 0x164c46343e58946 0x22de23588b6918f) (w 0x238a109c1990425 0x143c56248e385ee 0x15462c98550958b 0x34a47fc24b11fd)))) (w 0x33c6d140d386f2 0x2d3675e8b4c86f3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(6,1139534415682822360),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,15975065026413115539461),(17,70125372211944454601646183),(18,9335065910730269368468),(19,9335043396581497151656),(24,815204864639705113),(30,6494006103054195196039),(32,9076798002144061571207),(33,74357719601440902302318798),(36,10330568516987066195975),(47,70126220762169645747806343),(49,1207024624592855044),(54,918838238302544004),(55,262470492037476332792856092678),(63,1121523314164293729),(64,162145531181842440),(65,71636529581036133147615374),(67,15717068780757343856017412),(70,67),(71,869293692585148457),(73,4685936917165254262831),(74,1139547607808778304),(76,14942159953224739758086),(80,9664012297),(86,1387137825643929605),(91,1333091880732491801),(92,1697904892972613657),(97,3468379716618840866835),(102,423386195876323335),(105,1788117074863382532),(106,92915846799412),(108,1333091880732508165),(110,391858250913751047),(114,170432825565209),(115,631423777459952433327488295118),(116,10470203527),(121,1387177408263856153),(123,441381903896182804),(124,196819494232105),(125,47525620721578902731620965680362438670),(126,7563957791726800871560),(127,8302034753246813757597),(131,1139547607271809111),(132,1121531562716307637),(133,1441187619047546897),(136,1860038328989302806),(139,7647077554179324191286882767937544),(140,9187577554024525136041),(141,1176501089039917271056484411686916),(148,999917878962077719),(153,139104865665144),(158,2398355985747843219478),(159,1148556459015676111),(160,9408979015856448610466),(175,1261061223655587857),(184,66524614664230),(185,193520556580881),(186,9076798001593970114583),(187,10330415388002196004872),(189,1108013067185864867),(191,1148557009174143191),(200,10773132750418941878276),(203,94569275629700),(204,105016045478050),(212,10847144907794660253702),(215,1148544913472037026),(216,126455515504774),(219,9335151500565344010402),(225,14508622630536774728990728),(226,1112492474403037348),(228,186921070796837),(229,73751411787513494880026761),(232,136355080093737),(233,6912983127),(240,307041168638452088749129302044),(243,17047216301),(244,66524480446489),(245,136901278269492),(246,22817447961),(248,51510161002300194946891851045225766956),(249,102266259734690),(254,114859759342613973703311405),(259,626465669962511965875279823010),(260,10330721645971466559493),(261,5132053810961085260637156010098833),(262,1144045712428351662),(264,12544263394569050333190),(265,1044949475578585250),(271,9408947493955041632418),(274,170427658133519),(276,1013416031178530973),(279,128452426897000134244352014),(281,68010047315135620071956532),(283,129757942767783),(286,16040190086),(290,5172631016823517081704727695491124),(299,544958097047887892),(311,208915598770267),(314,1387141674538803220),(315,51177427936563469212387987540404125700),(318,153933305774088),(321,69521536662592224731857030),(324,11363757328498919055401),(326,11363433067675876753413),(327,1909594965038891037),(329,9408708773487171616928),(330,846777897163456660),(335,3911083585281550499844),(337,15053002578593220976646),(338,1261061224729354257),(343,1139548711145636009),(358,126035017979635242799349786),(360,609136020754362200886062203079),(362,391851654045237273),(363,1148553159809392795),(369,14905446626656480772125),(381,37480722275684918933962796),(382,307041168527758110209454997532),(384,869298643609600157),(385,76473265890690621108625570),(393,139102986444973),(395,106114952658996),(396,1139531664151920802),(398,1139514621251829917),(402,37782843009586240235577369),(403,1720444884026400827),(404,1441187618040913952),(407,14942295089804420415504),(412,210015244501051),(416,69827377963116),(419,17047224511),(420,76473782561643824523026564),(426,96716463925149484414402589),(429,1720444884026376243),(432,1261021641035620360),(435,9335115471768325136545),(442,80273342496835),(444,3468379719917845553172),(445,11806353092076257116189),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(455,12027736550504854511622),(458,1391626030229389320),(459,66526963572784),(460,140204444541154),(461,126457663250566),(464,1121519466880368809),(466,105562780213273),(468,15053020595190753755202),(470,923326993851793540),(472,572017632728301609),(473,932334193106534532),(475,4686035996358532931609),(476,986377388634980484),(477,68727664902226),(478,119860593524899),(482,1932103619139182604),(493,2150170653798176453410861072367660),(498,1148536666665394383),(501,1076479072627450006),(502,1787965337627672585),(523,188022595969049),(524,1540282755445891091),(527,74357940935341589365407891),(531,609136020754362200886062203014),(534,6288156113757567189795192640692274),(536,29319919505389520752607257),(539,1013430876934611104),(540,9335128966624020021405),(543,999917878962077846),(546,11363464594523139842073),(552,7748497032860723172618638864425054),(553,15385134048311459332122),(555,66522601168916),(556,25301516444),(557,66498484090639526938230929),(558,1441205211435089980),(559,229268978647062),(568,1008928926910218396),(569,138553499295900),(571,1585320401456857105),(573,119688342092277903713206338),(581,77078356160953570572337314),(584,1135026966690889852),(595,1396185707835727894),(606,1261043631469543432),(617,36875853429412795251048468),(620,180333261955097),(630,5172635970095348083144870864814295),(631,770135),(632,4685896368825353682976),(633,1013430876934242449),(636,1071984270166769830),(638,77078356160925530475372706),(645,552175663795285164246731923481),(648,196819762864198),(650,262463237744544753136515039236),(651,15089828501747556081668),(652,27984830489),(653,169328817643561),(657,1639378441399271468),(661,2287567419519688425480),(662,138554371571884),(666,1648378493358686254),(667,1648386740299874350),(676,15034163287),(677,126456656355462),(679,631425892895669293448812560541),(680,77078356174465467019624610),(682,9408947491206262562978),(696,1927607717301207090),(701,6936804533563372576901),(703,66524010586132),(704,139102583685172),(705,999917878962077875),(728,56628405936136),(729,9076798003793396162710),(730,3416155),(731,1148554809681100897),(735,77078208492409443856056372),(736,13504629019898135822406),(737,136904768684216),(738,1121523865061171369),(750,66525151436825),(752,195721459359805),(754,139104664338552),(763,139104060407996),(764,69821136052244),(765,1540284404713701401),(767,53332622852176),(768,115465919361883271307444302),(777,140203706269886),(778,105015844151461),(779,544971293200875545),(780,1751936540138848260),(781,3449113),(782,1751958533056086060),(783,1148555905367113890),(784,1787965337157812228),(785,227053312294950),(786,1823994134176776196),(787,1842008532686258180),(788,195735887642644),(789,229256563998828),(790,68723503702036),(791,14093884495994609475606),(792,369312763308326932),(793,1769972931565568044),(794,170432825442329),(795,1544788004340932633),(796,3219725),(798,9408979022453518377122),(799,1148555360443310255),(800,999917878961037335),(801,3481873),(802,3547409),(804,83722024154955344087973954),(807,4685765755087962161160),(809,3514649),(810,3547417),(812,3416349),(813,114860497212376374477168672),(814,3547421),(815,1044962121103302832),(816,197367035142169),(817,3514655),(818,75263934278739564852314164),(820,3252517),(822,3350821),(825,3350823),(826,1711437685778645052),(828,19647332235241384120156177),(829,3481897),(831,3547433),(832,14352044320389790793794),(833,14499618272979467206722),(834,1783483730447679532),(835,14942340130748496445506),(836,1819512527466643500),(837,544992183921844265),(838,1878060423610736652),(841,14610042008051426590736),(842,3350833),(844,486445387826405412),(845,9298275991627162361906),(848,3547445),(849,1400676112518160409),(851,92915846799425),(854,1139547611433074872),(855,1878068121400131634),(856,262462633392378466706752110620),(857,123314344715807602564980802),(859,195719646912557),(864,3547457),(865,3252551),(867,140204444541112),(868,1022657253322652385856062849062),(870,1013429776953016372),(872,864776896871931929),(873,3481929),(874,14905446628856040955950),(876,572023677492043805),(877,139104932913336),(878,14610298737421724516418),(879,80273342496875),(880,981897982156013608),(881,864771401797632064),(882,1134987379439861884),(883,262472305868950137102397882384),(885,1143994578694602878),(888,9335151500564068843677),(889,68727597400084),(891,207261498900500),(893,139650057035828),(895,1148557009912398040),(897,229252201357337),(899,963850593599782998),(900,1035908187637710950),(905,235851753979921),(906,80273342496792),(909,463909247277907993),(910,3449189),(911,3481957),(914,13135396885451952685060),(916,3137895),(917,98967388610612),(918,869298094524833937),(926,1008886589873487968),(929,1441221704109391897),(930,1860053722890649650),(931,657604719426961424),(932,544971293066657824),(933,1603450796161540132),(934,229252201357353),(935,1117012568181407864),(938,69827109330969),(939,229255422951460),(940,8121057383),(943,15238406777399262322713),(944,99140219184584045160202265),(946,10330415389651463372805),(947,1387177408666705956),(948,25569362023),(952,1955539540290803277846),(953,170428463538214),(955,1148557009711014095),(956,136905574113496),(957,8523538482),(960,544968543817842708),(964,139099159863317),(965,66524480446484),(970,8523538485),(974,1261096415543894036),(979,1261043631469527057),(980,544971293200973856),(985,262474118076930293647676858374),(989,841831266126312759962680803372),(990,3557105689),(994,69823657410009289765077124),(995,572023677492101152),(1000,130306155274338),(1004,9335178538108174434461),(1006,9335065929974206136480),(1008,9261373532570748764310),(1010,1062977066750845009),(1011,1007724),(1012,1139547607807819828),(1013,563016478237302820),(1015,631423777755100336306609701014),(1017,572024229797994543),(1018,140204443983974),(1019,2072663),(1020,1035926876180766772),(1021,140204712976574),(1023,1860055372158091323),(1025,1013430876934627488),(1030,1148547662855143593),(1035,207262304223257),(1041,9408979023552426016954),(1046,122416947568645027024486404),(1051,10330361346456203501573),(1056,3133424859191373293144382799165410743295410201),(1061,66524816048157),(1063,1121523315305357481),(1064,1148545463832068262),(1065,1013431976714764495),(1066,314468809833471633322033012780),(1067,16980295843),(1068,13209264929291949719559),(1069,170428463464473),(1071,1116972980930379896),(1073,228704928907344),(1075,66526292484149),(1079,1333101226849804296),(1085,1697926886896181301),(1090,1261021641035636744),(1095,1139540463197888669),(1097,195719646748677),(1099,1139531664151920805),(1103,56627600588808),(1104,180326819233799),(1105,2892057),(1106,14508622639543973983731720),(1107,1720444885033271358),(1108,210015244755038),(1109,92369446043669),(1110,2785403),(1111,1711554783766782029),(1112,1148524020670759074),(1113,1720444882952806462),(1114,3416421),(1115,76473561115149296941154461),(1116,436896997308571656),(1117,1387141674538803225),(1118,169328817643545),(1119,77078245412919189777580084),(1120,3383639),(1121,2810185),(1122,13209264929290070573078),(1123,9335174016364457664680),(1124,3383607),(1125,139101979713693),(1126,154485544861718),(1127,2287634973514098982932),(1128,279252316102795286),(1129,210015244755041),(1130,3416445),(1131,4612172460518827065376),(1132,4612235516962065334304),(1133,1261055726567235604),(1134,140203706269907),(1135,572010485298765849),(1136,66498963579883003948712076),(1137,8389042205),(1138,17614096554156082120668583234478899241),(1139,631424381738367772256143384696),(1140,14094708658023879393302),(1141,193520556679200),(1142,227055661408321),(1143,170428463489046),(1144,170430141284405),(1145,1148557009912430812),(1146,22817726484),(1147,9408852906269715611798),(1148,3383679),(1149,572025876515127325),(1150,2150098845719558045365482201071620),(1151,2398355975300804952081),(1152,1540300898461999129),(1153,2924897),(1154,134702322122872),(1155,196819964190790),(1156,1396185711593791535),(1157,1148557009576755388),(1158,126454307012629),(1159,4685864846377076596744),(1160,1715907196182986784),(1161,274854729019115366590001463342),(1162,1148557007965921461),(1163,391858252255797256),(1164,72240438993945642058883169),(1165,47831507476500),(1166,3121461),(1167,47831507509273),(1168,31133455808773400576704534),(1169,23891435556),(1170,3416405),(1171,2891867),(1172,9187347846801680384148),(1173,3514721),(1174,2892097),(1175,19647332235247982129446932),(1176,833231906056503320),(1177,15944596488200),(1178,3449173),(1179,833265441161150488),(1180,1148557009576886460),(1181,1720444884831944769),(1182,3137857),(1183,2398355979149968146454),(1184,1318510146938072798469287737196561),(1185,1112492474403037332),(1186,881445348121346223503504121862),(1187,869298093920936096),(1188,169328347742228),(1189,136905774579798),(1190,136905640345652),(1191,76473561164686144063316132),(1192,1472713363241877508),(1193,1121531562716209321),(1194,2891897),(1195,262470492037476332793191841836),(1196,1121530462735098040),(1197,9002857885867424587923),(1198,1148557006153883817),(1199,1148554810553204905),(1200,1139548159443738805),(1201,9002857885867424759941),(1202,1585320401457250329),(1203,66524010545172),(1204,8458074321772422896898226222800942),(1205,9002857887516893552808),(1206,1139548159443640477),(1207,127558852305022),(1208,1441256895997812768),(1209,139103456428220),(1210,3416373),(1211,139102986543292),(1212,139101979771037),(1213,2793781),(1214,369324309858254868),(1215,2924885),(1216,1711436585125773332),(1217,53879626866708),(1218,53331682918420),(1219,22817431572),(1220,3514709),(1221,1148554810553598136),(1222,1148544911525945506),(1223,9187519003930767294516),(1224,15385724089129326813204),(1225,22817251353),(1226,2629753),(1227,544971293200875552),(1228,139099160649753),(1229,170428463489049),(1230,3383655),(1231,6912647209),(1232,1720444883154198590),(1233,9335052421375286984858),(1234,9335065933273479381197),(1235,1144007222541082689),(1236,1148554810553467064),(1237,1396172512890789910),(1238,1139548159779184797),(1239,544951499508318216),(1240,6912925721),(1241,238048294379556),(1242,373821311207809031),(1243,68727665008700),(1244,4686035980413802266662),(1245,1396185707835703334),(1246,186937780977689),(1247,4686035980413936566304),(1248,1333122117772058632),(1249,19647332203721134262427668),(1250,194067829268509),(1251,193520556818497),(1252,1338760365869130634451910846971913),(1253,1121530463204991192),(1254,1441221704109391904),(1255,1071986468787331217),(1256,3449161),(1257,436900846270414856),(1258,1612356293946564646),(1259,1139547611432681641),(1260,1148557009711120606),(1261,8539156906375245376196367035342870),(1262,3137847),(1263,572008833883791398),(1264,463918593730748438),(1265,15976492714780099256361),(1266,1062963875161890992),(1267,792375319292019495444523851813),(1268,1139514621721690274),(1269,1720444885033271361),(1270,76472749372834513304133684),(1271,169328817643556),(1272,571978045544669192),(1273,3209972182148117110804),(1274,5503582216),(1275,170428463489062),(1276,195719646847017),(1277,4686022487209387999264),(1278,3416172),(1279,227057674985569),(1280,98966515687445),(1281,22818021396),(1282,95668787273862),(1283,228706942427233),(1284,69827377766480),(1285,3514711),(1286,4362510361),(1287,175928370536496),(1288,1333094629981364262),(1289,1396185707835727910),(1290,22817824788),(1291,76473634987712128990503090),(1292,860284847150874779),(1293,69825498456124),(1294,74357940935341591244529842),(1295,846777897163456533),(1296,1878194567183605837),(1297,208915733127228),(1298,14093884496541143916583),(1299,68727664689212),(1300,2547732),(1301,1002816059063645395572853194758),(1302,136347495440417),(1303,4612235510912603635741),(1304,572010483352510493),(1305,130857454665901),(1306,391851652635926553),(1307,12886466733),(1308,1720444885033214017),(1309,1139516820946182196),(1310,180326416850961),(1311,69824827408437),(1312,9408970004258610659534),(1313,1135037963552030924),(1314,130857454641328),(1315,180326416719889),(1316,208915733127276),(1317,18858262548),(1318,3514697),(1319,571992889354297352),(1320,22541934731284),(1321,1711554783766609940),(1322,43982612799496),(1323,1135037963551768748),(1324,193522570108960),(1325,180324604911641),(1326,68723839246361),(1327,53330676457497),(1328,1387177409069359129),(1329,2785429),(1330,3547447),(1331,1860173571604095014),(1332,1139538262832316561),(1333,169328347742233),(1334,207262304403481),(1335,56630687637529),(1336,208923115102330),(1337,53331682918408),(1338,101167217483897),(1339,13209264933140576059430),(1340,170428396429350),(1341,262470492037476332790977044486),(1342,1121530463204942039),(1343,139101979811997),(1344,869298644079460514),(1345,851279847053607069),(1346,27985420348),(1347,53331683229728),(1348,1261083214357930004),(1349,2531609),(1350,1612345298024652847),(1351,1071986469257322701),(1352,23892697191),(1353,8302007728900203085969),(1354,69822545395737),(1355,53331682893849),(1356,2301972),(1357,9335174024610727755944),(1358,69825498357785),(1359,991252),(1360,252559716987521837668862337028),(1361,92368640614409),(1362,3579028655863706583048),(1363,1396172513494769689),(1364,1121530463137497257),(1365,7895855029175781105673),(1366,119996218070688392208859140),(1367,19647332181193240051105812),(1368,170428664692761),(1369,1148557009711120574),(1370,869299194304897169),(1371,170427859386390),(1372,1540278906014556182),(1373,1261030437799796758),(1374,572025876515356704),(1375,153933775577096),(1376,8523409190731657134287),(1377,62870636653085369849487502),(1378,4095636594410358423596),(1379,1040471),(1380,10330469431197724491796),(1381,170428664815654),(1382,22818234450),(1383,8302034753246746378385),(1384,1040454673789214919),(1385,1333091880732508185),(1386,17593863929864),(1387,58337681387915715420618897),(1388,140204712845519),(1389,77076142290422957662797969),(1390,1148557009912430780),(1391,144128933447761928),(1392,1013428677844263072),(1393,136905574113464),(1394,15089733919008555704326),(1395,1139510222869782592),(1396,1121520016703365301),(1397,3121509),(1398,544995482657988640),(1399,9076811514592278274246),(1400,74357239909522245437104278),(1401,136351857418281),(1402,869295895300382880),(1403,314470321470415540720478142508),(1404,68009198625294443101831325),(1405,1013428677172789405),(1406,59380205142024),(1407,1044962121103048879),(1408,572025878662881333),(1409,193520556818511),(1410,360305564053585928),(1411,56630687481876),(1412,193522570109007),(1413,127555160875089),(1414,572023677492002848),(1415,1013431976714281105),(1416,53328260309000),(1417,8302021240249377882269),(1418,9076870067985173766183),(1419,66526963572796),(1420,563017027993051177),(1421,869295894897680544),(1422,9335043399330276221076),(1423,1022612829947960112727198457881),(1424,69827377963068),(1425,572025880273731646),(1426,846777897163235461),(1427,28790415380),(1428,77078208550965587410927713),(1429,9408911461310067622054),(1430,140204511650014),(1431,1148554809747972277),(1432,1261043631469543441),(1433,8707800057628622971040),(1434,9408961008054606422200),(1435,85768417058849),(1436,869295893890195517),(1437,28522618978),(1438,58337681351883070110957725),(1439,6308945942),(1440,196819964190758),(1441,8301827554674377588872),(1442,2785379),(1443,196819494158374),(1444,1612459097813557295),(1445,8120410137),(1446,626472017819364788885371011260),(1447,2924825),(1448,9408947485158747242658),(1449,11438129878859730870294),(1450,1121527164602613857),(1451,1603468396938592437),(1452,229260792365237),(1453,229252201357332),(1454,1787965337627713540),(1455,1130522268155822230),(1456,210023767433310),(1457,196819964190761),(1458,193520556793888),(1459,1148554810553598168),(1460,1720545490481430553),(1461,34087008182297),(1462,9408839394919600980130),(1463,572010485097414688),(1464,1121530463137570985),(1465,170428463259667),(1466,2433145),(1467,1585336894333083680),(1468,1148557008100319422),(1469,1261025489527668755),(1470,77078356169944825700270200),(1471,7121271971546185244697),(1472,1531394301769203732),(1473,34087008149524),(1474,1139535515060002990),(1475,1261037035473543190),(1476,1612345298024710185),(1477,2147688468),(1478,106394253821198330204241952),(1479,981897982156210240),(1480,262463237486290336104581316612),(1481,180325276000281),(1482,1261030437799796743),(1483,8302030248547540246552),(1484,1589840493758890006),(1485,292754868647698440),(1486,869298093987987519),(1487,25502392427),(1488,208915598417979),(1489,1720444884831576111),(1490,1121531562716496083),(1491,2785371),(1492,37480722203628425615786028),(1493,37480722203630075017445425),(1494,1720545490481061935),(1495,119860593524760),(1496,32038895664264827462058000),(1497,1139534415481462938),(1498,153938137784345),(1499,4685936888025981329416),(1500,103912372445249),(1501,1148557008100319295),(1502,23891632164),(1503,9408947485158948569250),(1504,170427591024662),(1505,1396143375564267558),(1506,106115355779234),(1507,208915598286893),(1508,27985420365),(1509,77078356174464369454448802),(1510,208931101057101),(1511,193522570108953),(1512,4686017983607814455321),(1513,196819493986351),(1514,9408974506756511072358),(1515,1261030437799796741),(1516,130300248907812),(1517,2809943),(1518,869298644079050780),(1519,544953148775759880),(1520,544953148775776264),(1521,14905446628856040898589),(1522,170437120507942),(1523,1148545463832150192),(1524,23891640423),(1525,9187550532977523703905),(1526,96725429056282854917668884),(1527,9335043399330074755220),(1528,11806208965891655467037),(1529,2302073),(1530,140203236507838),(1531,170982581968993),(1532,196819493773319),(1533,106394253839212728713723936),(1534,1333122117302255641),(1535,11806488233050628382752),(1536,1441220604597854240),(1537,1585447395251576864),(1538,9335164993771436155048),(1539,1333091880732401669),(1540,206724830494772),(1541,175926222913568),(1542,1391629878721429524),(1543,544953148775776276),(1544,544961945942671368),(1545,16980295704),(1546,544987237797314582),(1547,153933775577108),(1548,544968543817842729),(1549,27985059917),(1550,14093884496543492988990),(1551,2916459),(1552,66524480446505),(1553,170427658059801),(1554,1860038328989499417),(1555,869264005636980760),(1556,9039904516195933970589),(1557,1139547611432755369),(1558,127557308907629),(1559,14905446628855839596585),(1560,981902380337037398),(1561,32038674262801896899411984),(1562,23893540900),(1563,68723839295520),(1564,19647332235236435579551764),(1565,3578812479233100750856),(1566,3416146),(1567,19647332181198188725927944),(1568,208919893893245),(1569,21542969404),(1570,9335178503470605254818),(1571,6198754593635351863316),(1572,14647975838707683164185),(1573,74356907868128918665052294),(1574,631414709962848949953109221428),(1575,1720561983155847230),(1576,2941239),(1577,122408425186410819356295234),(1578,9335065910730000933012),(1579,19932135460),(1580,544996034963906582),(1581,17593863946260),(1582,7121289990348714778769),(1583,14462706768234515324934),(1584,9408978994413287415970),(1585,9261364504478491115668),(1586,1837537924649435182),(1587,9076798001593969074199),(1588,15089670863666976956420),(1589,229260523905149),(1590,2150175607069564678944540112306220),(1591,195720318001197),(1592,1139547610493419735),(1593,53332622835732),(1594,1884387),(1595,175926222905361),(1596,3416213),(1597,1148555359906750654),(1598,1261037034668236822),(1599,1720444885033402462),(1600,9187586568370605531317),(1601,186922479886361),(1602,66526963810336),(1603,66526963695648),(1604,13209309965286008807456),(1605,195721459155021),(1606,170428664791065),(1607,170429872873497),(1608,193520556695584),(1609,99143944944950097314693126),(1610,7084410015749225414812),(1611,1333101226581327889),(1612,1396172513696170031),(1613,8302039254097393516596),(1614,421967749342159459622477478531062644752388),(1615,1612468993418608719),(1616,11806208974138261053457),(1617,1148538315999994054),(1618,1787965339506745350),(1619,3407993),(1620,1711436586065240109),(1621,22817218565),(1622,5172623582532897679578209060356134),(1623,68727597588540),(1624,14020088513050138124341),(1625,131407076188294),(1626,11806208975238846586912),(1627,1585320401456799761),(1628,1148553161353314526),(1629,28790374420),(1630,4464548950739855573017),(1631,1261030437330010129),(1632,74357424381469331744276614),(1633,9187514495383337353363),(1634,195719982391337),(1635,169329153187869),(1636,1585320400987488321),(1637,314473343895676561435438293014),(1638,2213847997219260776468),(1639,9150598491985956544632),(1640,37480722203628425615786021),(1641,1121523865598214328),(1642,10810269458237556883522),(1643,17614096554156082120610028742137651204),(1644,180882280743093),(1645,572010485298765856),(1646,20106723535092572172644965863586471958),(1647,252559717614711136174987067396),(1648,114859759342582637286236192),(1649,14020966716623856967712),(1650,572024231006421054),(1651,572025880273862718),(1652,1540278906820018201),(1653,991314),(1654,67628085788694),(1655,1387177408263856148),(1656,2454434025279855001534227944775702),(1657,1396172513494868009),(1658,1261021640901402632),(1659,169328817643540),(1660,18135842874288826065534996),(1661,53328260309014),(1662,1130525566757953671),(1663,1139530566855147724),(1664,154487222706229),(1665,2629714),(1666,188022998622230),(1667,11400524722452163641364),(1668,1121530463137833175),(1669,69827377963102),(1670,123160269340877),(1671,1441221704109490201),(1672,1387137825643855877),(1673,175926223011865),(1674,69824827072537),(1675,9371513490829813891101),(1676,1062963875161702575),(1677,1333091880732508167),(1678,9408956494009484279928),(1679,140202833731774),(1680,5839126536),(1681,1139516820744904864),(1682,1387144422915194909),(1683,1139540462862344349),(1684,1396185707030372393),(1685,14499438108649850052614),(1686,47833118122009),(1687,170437120507929),(1688,238048629899289),(1689,96719821390206233500680216),(1690,1148557009912176828),(1691,1071986467646464175),(1692,6510272537),(1693,136904701386933),(1694,1441221704109490224),(1695,1144006668691431464),(1696,9408852908469007302810),(1697,631423777755145376151845019810),(1698,10330933365181262250004),(1699,139102919237789),(1700,563016478237376541),(1701,1540287703248683030),(1702,963856087936049173),(1703,10330469437794794242065),(1704,1148557009576632508),(1705,1148557008301646014),(1706,1481732111664201753),(1707,1148538315932745878),(1708,15717068780756244143063044),(1709,7121258456904314945672),(1710,9408884439712303276198),(1711,1639505985754783820),(1712,1139547610023649464),(1713,869299194305093801),(1714,28320028682343656479866480340505785003864641142802),(1715,9408852905719624155286),(1716,1013431975707672733),(1717,1711436586065338413),(1718,1720444884026613847),(1719,9408708771837098868896),(1720,14093884495994609451030),(1721,1261055728781828104),(1722,991340),(1723,252559716987521837668862312452),(1724,262463237744553761983627837444),(1725,274853519207743932435632537604),(1726,767612295198056690791179534343),(1727,963869286773473301),(1728,77077581158981454863286429),(1729,544996034963882006),(1730,423386195876323348),(1731,45083399585812),(1732,1008926177124515936),(1733,262470492037476332790507159556),(1734,1139532215585316888),(1735,122113314174702019414401056),(1736,15238406781248626540566),(1737,9408979023550479835298),(1738,262463238002884740209696759812),(1739,170437120811061),(1740,76473561164705936614850716),(1741,1387137825644027924),(1742,56628405936148),(1743,8744747577974843482260),(1744,549710667369995814319500083332),(1746,373827909485625364),(1747,139102583586856),(1748,8560329705974398263431),(1749,1648378493358686257),(1750,2785367),(1751,1396163717401845785),(1752,8302030241949530955840),(1753,56630687735833),(1754,63473212974271282552515532387802103852),(1755,9076870067985174806567),(1756,15089914069593136472110),(1757,1148555360645005502),(1758,1008885487811174433),(1759,95668787273879),(1760,572023677492002845),(1761,1540282755446259737),(1762,1148555359436939483),(1763,572023677492002841),(1764,860257356205727854),(1765,1013431976714764493),(1766,3416151),(1767,544988885588361264),(1768,991319),(1769,9335043399330276221096),(1770,1711436585125814331),(1771,65894242622850078675615876),(1772,1720444884832075841),(1773,1823994134646661126),(1774,1711473419906539573),(1775,11363487112520672714772),(1776,1387144422915153940),(1777,1819512526996881452),(1778,1333091880732368901),(1779,123315119627687931564097602),(1780,1720444882952626235),(1781,1139532208941039644),(1782,188022327492615),(1783,140204511649982),(1784,180325745762311),(1785,1612349146650951721),(1786,25503432811),(1787,7121298997548305088669),(1788,1819512527936544812),(1789,6198808639032118452264),(1790,1035947774888738918),(1791,77078097870500594793889958),(1792,22012485711),(1793,9408708777335999340706),(1794,3468379734763265794056),(1795,77077322904561673680732317),(1796,843863),(1797,981897982156111924),(1798,108211995432745131888222249),(1799,9408979010356273127603),(1800,1387176309222187044),(1801,123157382692885),(1802,23891599396),(1803,12080873493),(1804,140202632265839),(1805,572004985794142216),(1806,79169199546392),(1807,102266461036706),(1808,869299194304995488),(1809,9408965512753544028359),(1810,9335047910077265846336),(1811,981897982155915292),(1812,138546787311639),(1813,1878069770399211546),(1814,1387144422915194925),(1815,93702598165043754723098630),(1816,1013431426018943123),(1817,1842008533156143110),(1818,1013429776953229336),(1819,1013431976714690720),(1820,136349911810069),(1821,139648446742549),(1822,123155772080149),(1823,14905541226988338266156),(1824,2547799),(1825,9076843046387410395302),(1826,140204511649887),(1827,794711),(1828,9150598490336890331256),(1829,6510272577),(1830,47832312913945),(1831,1116971880478351369),(1832,8302007728900203356305),(1833,9335065932723052249140),(1834,1261021641035644935),(1835,229256563531829),(1836,572024230268166191),(1837,1148524020670759033),(1838,122113314174702018139258909),(1839,1950115267862741039),(1840,8120680473),(1841,11806488200064071442464),(1842,1116971880478416921),(1843,864784044301934616),(1844,1261043631469543444),(1845,47833118318617),(1846,8458557174604086020810862133248004),(1847,136903694753961),(1848,1044941228771451043),(1849,574459795457739315134428659877),(1850,88519209295897),(1851,66526963810333),(1852,140204444541144),(1853,2150190453584585906418744278794244),(1854,9335169517714511872120),(1855,1531384956188827657),(1856,1144000075715584033),(1857,307041168638452088749129244700),(1858,130857722060849),(1859,15053466460350761779266),(1860,1139547610426122409),(1861,9408961008055076266199),(1862,7248601108),(1863,1103503968993730758),(1864,8302034753247350628509),(1865,65969227100266819955268136196873854997),(1866,4612235516959112183837),(1867,3025504746359159422981),(1868,1148557009174118615),(1869,1035947775090065607),(1870,139104932913368),(1871,66524010586141),(1872,1139534415481471191),(1873,10134634629),(1874,9408884439714182652111),(1875,1261025489527685125),(1876,980563370873363782897716543520),(1877,1139534415682314385),(1878,108209191496115228321718279),(1879,117660630065216),(1880,68009198652320438912565405),(1881,1121520016703291561),(1882,7896021707445729148953),(1883,7895963121617172070425),(1884,12101874852650738417689),(1885,9187491980683735875782),(1887,9076811514592278274183),(1889,180326819823695),(1890,58488181990141856815126896510853546016),(1891,196819964190727),(1893,22817447955),(1894,126457864577158),(1896,193520556703823),(1897,14905532219789217882173),(1898,4611978786491584479254),(1900,74357239914028594649227399),(1903,176480005750844),(1905,3416100),(1906,9371981886633818791961),(1907,3800254476759400103943),(1909,1261029338288168967),(1910,20771337532983820851159295846537904132),(1911,170430946615321),(1912,604173076778866513572361732258),(1915,1121524413206306996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755183 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b9a6d1c0b31d2d 0x2e7c7544e978196 0x264605589909d53 0x3af63db80ab1061) (w 0x33c26e2c5d91b89 0x3fa678c14d05de 0x2a143a94ec188c6 0x32861778ca09d93)) (q (w 0x161430f823109ed 0x122430042318b3e 0x12266f387410752 0xbd433a820113dd) (w 0x1d4c46a875d0d42 0x379e28381088c03 0x28e651c893d1a1d 0x3c407780cb1c65))) (q (q (w 0x189c7198b7a9d9f 0x2dee76780530096 0x6f2767ceaf1085 0xf6456241bd9786) (w 0x31fc2568af70456 0xbdc2224bc39646 0xb1416182a8888b 0x37de1598df6858b)) (q (w 0xd7208cc2b50231 0x376c6178d8f1da6 0x1954360804911b6 0x14405480ec8093) (w 0x363e04b8d4491b7 0x13ce235816709e5 0xb6c445814d0f8d 0x221c7558979093a)))) (q (q (q (w 0x21ac27987af0892 0x29fc41e44f38fee 0x126c75544f389e6 0x1fdc43584f31bfa) (w 0x13cc24b8eaa89e7 0x21aa279c7f710d6 0x3a6c75d47c78fee 0x3b4e6fe849b098a)) (q (w 0x1f642fb85870a4a 0x1124750846b023a 0x10146fe411d8f8e 0x11ac08e84cd1006) (w 0x4763e384491d42 0x238409180911985 0x3aea091c449097e 0x161c0918cfd0736))) (q (q (w 0x11ac1e483cb0be2 0xeac2248ea10b26 0x204c0c489408247 0x2ac44583330a0e) (w 0x13143d78143093a 0x13cc3c8846b099a 0x164c224859d0b76 0xc5441e82db0f8e)) (q (w 0x214a1e5c31b1052 0x48c6fe84bf8936 0x1124750846b0796 0x3b4a08ec11d0f8e) (w 0x17dc2c385250892 0x1124750811d0fb2 0x109a08ec7c708d6 0x161c2be83ab19fa))))) (q (q (q (q (w 0x52c0638be08247 0x221c3d783cb80b2 0x4762798791023a 0x1ea2213c6010b55) (w 0x1d22279c2eb02a2 0x2ce4145460185d6 0x2cd23ecc2730552 0xa142bc8e8b1dee)) (q (w 0x50c19088d091c3 0xf841f484cb0c26 0x39e41cd4941893a 0x2f42cc80411282) (w 0x238475d844911ee 0x206a470c49d069a 0x25d453581891cde 0x31c2248c7d0c9a))) (q (q (w 0x25063ea88e1108a 0x5a424883e50995 0x1124748846308d2 0x21144a08b39893a) (w 0x17456a494191c2 0x2cd415a881b1bfb 0x50c737c1eb129a 0x28da769c7d5014a)) (q (w 0x8ec08181f31d22 0x183430882d70122 0x16cc20d85d91a82 0xf942ce88010922) (w 0x246224849d098a 0x40e24e84491b95 0x11a46fe80a50fa9 0x154c28384c51036)))) (q (q (q (w 0x167430684491d16 0x25044a6423b893a 0x8ee3db81430476 0x38c43db89411da5) (w 0x33f447b80df0206 0x11241d5823b0b0e 0x163c5604103893a 0x6040d0829d1112)) (q (w 0x15c12581c30a56 0x253459a82b51036 0x31c470832b03d6 0xf9426581430f6e) (w 0x1e6424e84490922 0x132c0b3811f0242 0x2ce4248884507ca 0x15e24e844908c6))) (q (q (w 0x1edc57489410b7d 0x55c4708e6e823f 0x1f54052811f108a 0x15e04887b700ae) (w 0x24626383c70995 0x112424e80570206 0xa7c1f688a080af 0x104c20a8c9f0dba)) (q (w 0x16944828ebc8207 0x4861688e8e823f 0x1edc0e1ca0d1299 0x8ec2e288448477) (w 0x141c58388730892 0x211211dc11f1036 0x70e22481c3109e 0x230458f842d19d1)))))) (q (q (q (q (q (w 0x9cc37c86ef14ca 0x70c4398411084a 0x141c4a685770ae6 0x47c11d88890f6e) (w 0x31c3db411f9036 0x38a4439411f823e 0x299407280d48387 0x22744448d4b0e0a)) (q (w 0x10443db895f15c6 0x21cc08f881b1122 0x35640d8eb30386 0x20c20e1c50714f9) (w 0xadc15a8845141a 0x35640d80d50f6e 0x1edc195805d1c09 0x315a11dc47901aa))) (q (q (w 0x9e428a886f030a 0xb4615482ad0ada 0x3543db805d1c35 0x7d42a3861e87db) (w 0xc846fc86110c26 0x2224168838b0c4a 0x246c48b80a9013a 0x1edc0678a6f00ba)) (q (w 0x200443088911c82 0x22742cc823b01aa 0x32ea11dc41107da 0x16146db43ed8ad6) (w 0x22240d08a4e885b 0x1edc06a805d0ef2 0x21cc02b889d0892 0x1ef44a640578476)))) (q (q (q (w 0x3543db80570477 0x31c35182aa80af 0x21cc574883104e6 0x15c42287b714de) (w 0x32022a3c0d50342 0x21143de81eb129a 0x151c444859b00ae 0xa522a3c7b701aa)) (q (w 0x37dc1b9896b0c2a 0x1f545ee81690b7f 0xacc48d8097014a 0x21cc11d87bd03d6) (w 0x15c42285470892 0x15e3db80d50366 0x231206acd8712f9 0x1d743a88a65133a))) (q (q (w 0x151e0d085a70477 0x2245b982c90d5d 0x199c30e861904f2 0x2fa400e82010e4a) (w 0xb2645a84d11c2a 0x171653286c113cd 0x1a8e02b8dd11131 0x30fa34cc1850d31)) (q (w 0x14e459446af8496 0x23163858cc89003 0x21fa470c0ab1b09 0xc02351c6a31c8e) (w 0x23de0ea83731636 0x313a4a0c57518c5 0x23e41968753124a 0x23a24a6c4870ea2))))) (q (q (q (q (w 0x30460748e9867e 0x1b0472e86250132 0x16bc3ae8655106e 0x13c127483782ae) (w 0x189404c868f17be 0x27344848be30c3a 0x32c06086c114ca 0x332c3ae82df05da)) (q (w 0x13e0b085af17a2 0x266046820911f9 0x332c0658837009d 0x1d046d5404f811a) (w 0xc9c60e81a90ce6 0x6a617e82c714f2 0x339c1708c1d03e1 0x23e43ae8a650b92))) (q (q (w 0x7e419685af0ea2 0x7e43a888f90352 0x23466580cb0132 0x2dcc36089cd1212) (w 0x1d7432a832d14ca 0x13c0b08bd10b5e 0x26619f885a809f 0x50c0ab82931071)) (q (w 0x1740528ad50fda 0x70474283a68353 0xb1e1ce89848413 0xa6c307827117c9) (w 0x1743d5429b9282 0x19ec5f4851d0412 0x1aa445a81a10da6 0x227c0c0829b0d4a)))) (q (q (q (w 0x10a214dc1a100ba 0x19ce39083279312 0x1bd433f86d30411 0x2fa428e84290df2) (w 0x209414d80970ce6 0x6843d587bd00ba 0xa52104c5fd1296 0x2d8c541872718f2)) (q (w 0x6a429785410f92 0x20940c087ed0412 0x310414b41a98312 0x26243a2876d04e2) (w 0x21b4214829f0dde 0x241a104c5c909a2 0xa6e29883870cc2 0x20943398c8b0411))) (q (q (w 0x82614d84d10f7a 0xdca298c15715a9 0x5a4186896b178a 0x6a443a46618fda) (w 0x385444981810412 0x11343de88250b2a 0x19cc52d838d09a2 0x20942ca8ae310d6)) (q (w 0x3c20d4c44d0f7a 0x1b5c32a8209829a 0x20e20d4c05d0352 0x20942ca81a90cc2) (w 0x11340d9844b0f7a 0x11ac18d80268353 0x1ef441281a910e6 0x1f220d4c1b30896))))))) (q (q (q (q (q (q (w 0x14c2330c1a914a2 0x34c437c467b80ba 0x135c2b6856b084a 0x1f2418d85f70a3a) (w 0x19cc3de88250cf6 0x20e433d87c908d6 0x209443986610566 0x1986226844b0f7a)) (q (w 0x18e40018065003d 0x3045e683fd0dd2 0x296c0ab803507aa 0x3b46a7886f1726) (w 0x19fc369876d01e2 0x1be437a89890caa 0x12a4330867300ba 0x7e21488490896))) (q (q (w 0xacc0d489330f91 0x113402e801f1072 0x16fa00fc7bd104a 0x5a418685950566) (w 0x2f0403b825080cb 0x67c0e081bf03ee 0x18845ae869516f6 0x296c1ea86dd0752)) (q (w 0x2f245268ba71726 0x299432a867f124a 0x16a43ae87530eb6 0x94439806510e2) (w 0x21b4424803110d2 0x2a404b805d0366 0x1f240558825013a 0x38ca032c839014a)))) (q (q (q (w 0x5746a780ef006a 0x2e4c1ea83a90dce 0x24945e48a4d174e 0x16bc2ee87530eb6) (w 0x38416841a980ba 0x2afc054809d00ba 0x21bc6fc865514ca 0x21b46ed805d0cfe)) (q (w 0x32c6be42519092 0x19fc32a8a6504a2 0x82632a805d0412 0x94640187dd1861) (w 0x1f24018802510d1 0x25c05580a5104a 0x175412845bf8366 0x7c6fe8143135a))) (q (q (w 0x209418d846b0b7e 0x21c2128c8730f7a 0x6cc02e88c7135e 0xc443482510f92) (w 0x16fc00f87bd104a 0x19ec41c401f90e6 0x21a412887c9003e 0x209443985bf0062)) (q (w 0x322c4a2401f8f7a 0x195413e42518ad6 0x9f602e84290df2 0xf5401a82510841) (w 0x1be43918b9314b6 0x21b403282090dae 0x322c53d4035803e 0xa8a128c4d1071a))))) (q (q (q (q (w 0x2d1464542a39c66 0x57412588a48b7f 0x16fc34186e907fa 0xf5412882a3006e) (w 0x1c8c5c98a5b174e 0x82401886d70df2 0x7c13e8065006a 0x212402e87bd104a)) (q (w 0x30dc40f401f90da 0x3b7c1af4035862e 0x19612382ef0a42 0x82610a83d10a59) (w 0x22d429086b70ce9 0x1cfc2e0421591aa 0xe6c577427d8d0e 0x58425a45c19c16))) (q (q (w 0x112453788248c73 0xae436385c31052 0x198641783170366 0x112474783830e35) (w 0x29bc412849d166a 0xc5c0d982b90342 0x19842808829105e 0x1fe44874661905e)) (q (w 0x20cc18b881f00ba 0x84233ac4e10cc2 0x1b3c0d18695924a 0x2bf452d871b0a3e) (w 0x2c120d1c4d100ba 0x5341258c2f065e 0x326c05e83bf0c9e 0x68c1c18ebb0886)))) (q (q (q (w 0x19944ac85790536 0x19d4412859d0892 0x20bc254805d1056 0x19844198317103e) (w 0x21bc5d388e48347 0x1dd433f892515a6 0x21ba14dc05d0efa 0xcc44ab8b270cfa)) (q (w 0x12243018d6d1c66 0x13ec297819b0536 0xe0c2e4805d09ea 0x145c076429b8716) (w 0x19cc37c88930caa 0x1744108e3311ea 0xea42da8774865f 0xa6c267832f0912))) (q (q (w 0xe2c41488211056 0xcbe28f83ba8537 0xcbc14d8d5514b5 0x10ba14dc5c90822) (w 0xe142478a5b1186 0x263c41284110536 0x68c41485010b36 0xc5c40f86611066)) (q (w 0x52c62441a3905e 0xf5436e86e70537 0xe8c5e48ba71726 0x12a402e88211056) (w 0x1d4c492875d0caa 0x68c2d4875b149a 0x133c6db81be8347 0x1bea0dfc8930316)))))) (q (q (q (q (q (w 0xae453788290d8e 0xcc62d283170366 0x4f2217c47f076d 0xaa209ec2e104f2) (w 0x122646488c11572 0x1cac40383310f45 0xccc681810a8663 0x123e2d28317103e)) (q (w 0x141c74783e91485 0x11021f4c4490386 0x23fc24780bd081e 0x2094224859d0f46) (w 0xc5c40f83330662 0x32e4122448f8b4a 0x201c24788330a7e 0x118c3c28e0b07d2))) (q (q (w 0x177c2d283170466 0x326c262859d03d6 0x8ce19888250892 0x7ac2ef83b508e9) (w 0x20942248c9b098a 0x1702119c2330662 0x16747058ebf131e 0x91619888250892)) (q (w 0x199475942338466 0xfa619888250892 0x3002090c5790241 0xccc0d188a7127a) (w 0x11e424e8833029a 0x263c33289590242 0x169418b881f03d6 0x2094224859d0f46)))) (q (q (q (w 0x201c11983ab0662 0xffc12241a387d2 0x1a220d1c1a3080a 0x15a469842339bb6) (w 0x54c25888d90e2e 0xcc62428956848b 0x1e8c5e784871731 0xc5c40f832d017a)) (q (w 0xeae0d188270b4a 0x328a1f4c47913f5 0x11d61da8e790736 0x16ca247c48713f5) (w 0x172419683ab07d2 0x207c0a9859d03d6 0x68c41385a5062e 0x20cc626847487d3))) (q (q (w 0xebe20d83af07d2 0xd743c287130d7d 0x1e8c0b0824104d6 0xc5c40f81a3104e) (w 0x2bdc72c43e98b4a 0xd424182ef12ae 0x5845b789fb137e 0x1724410882b0f46)) (q (w 0x169418b881f065a 0xd60d1882703d6 0x11d61968153091d 0x68c413848f8b92) (w 0x169418b881f03d6 0x15e406f8cc089f7 0x16742838e7916ce 0x13ec4198005000e))))) (q (q (q (q (w 0x145e2838b6689f7 0xe4c00883bf0069 0x330c21f882906fe 0x20cc1d587c50882) (w 0x13ec2ce87df0a2e 0x145c4194035875e 0x12c438588f913d6 0x1e8c0b0803508f2)) (q (w 0x169418b881f03d6 0x350a01ac1a3104e 0x39e40908ecd0a7e 0x10422083ab1066) (w 0x15e42ce87df1d1e 0x39b21d7c0350a0e 0x1c5c386866b0d82 0x2e0c4e38ddb0152))) (q (q (w 0x54c3d180290656 0x207c4108e790736 0x209c0d985a5062e 0xf9c23c81eb0346) (w 0x5843d14029875e 0x20cc2e4832d13f6 0xc5c40f81eb0052 0x11e40d188270b4a)) (q (w 0x32244ed4029875e 0x148441486c1133a 0x39e438b870b0e1e 0x20cc25882450656) (w 0x2f41d587a302a6 0xebc23c80290886 0x208441580350af2 0x207c0f581a3104e)))) (q (q (q (w 0xa62ce85a5062e 0xd62ce8ba50881 0xa440383250f45 0x68c41388211056) (w 0x169418b881f03d6 0x68c69c88268053 0x35aa014c029104a 0x91617782471222)) (q (w 0x1142014c0290f45 0x12c4385850111f2 0x207c0d1882702c2 0xeae0f585a5062e) (w 0xea21d7c70d11d5 0x121c1d5444396f6 0x20cc0d188270f46 0x1c2c5c643ab8732))) (q (q (w 0xc842188c250482 0x16dc29c880108f2 0x7ac412842f1066 0x68c41387a302c2) (w 0x14042d28317103e 0x29141f48806885f 0x200445f850b0642 0x207c0f585b70a72)) (q (w 0x68c41385a5062e 0x5844fd43e98a02 0xc5c40f81a3104e 0x121c0f585c90b4a) (w 0xfa441981a3104e 0xc5c40f83330b0a 0x16141f488330b4a 0xeae3d183ab085e)))))))) (q (q (q (q (q (q (q (w 0x1e121d7cbc9075d 0x147452386390fca 0x24941dd86d30e1a 0x172c5d384130dea) (w 0x207c0f581a3104e 0xa42dc85a5062e 0xfcc1c38a868053 0xc96192880687d3)) (q (w 0x7ac410882b0052 0x207c0d188270f46 0x2b52014c5a5062e 0xb1e1c68e33058e) (w 0xea4163884116f5 0x20ac1d783e90052 0x209c3d181611042 0x169418b881f0346))) (q (q (w 0xa61d5882903d6 0x29cc386804b0d29 0x8a163c1610c72 0x1e14192850704d6) (w 0xfa416383f107f6 0x20844158029075e 0x68c41387a302c2 0x7ac2d28317103e)) (q (w 0x16da011c3ab1052 0x8c604402988f2 0x1b2c1ea838e8347 0x38c71983a3074e) (w 0x39fc2b5872481c7 0x7ae078842500a6 0x1d62163c46b08b1 0xb1c2fb83178a3a)))) (q (q (q (w 0xb1e011882f0b56 0x30046718c8912ad 0x23ac6488442864b 0x58c23b43ab96ca) (w 0x1d74360832482c7 0x1d444ce875311aa 0xf042f143258b5e 0x53c1d543c1895a)) (q (w 0xaac63384e88757 0x10842b7840f0ad6 0xeaa218c1a1085f 0x19543d188211056) (w 0x16ac3ad892b0eba 0x1146011882f104e 0x1166134850317cd 0x12a4410882b0351))) (q (q (w 0x1e8c2d5875d0caa 0x8c4178807103e 0xf6410841a988a2 0x14bc0df82d10196) (w 0x6fe02e832d16e6 0x306c0df88ad0c05 0x20a42d184d91d72 0x209419688211056)) (q (w 0x1d7433f8a651ba2 0x23e43a988b5124a 0x16ac3ad8a4d0ea2 0x1e8c011882f103e) (w 0x224c5ae41bf900e 0x90c2b682790d0a 0x27044dd82ad03ee 0x1740df81a117fa))))) (q (q (q (q (w 0x299419688211056 0x1d4c45a875d0cfe 0x207c3d188070b56 0x16020dfc023105e) (w 0x20c2168c45102fe 0x20cc29c82d10352 0x68440b41a9837e 0x20bc3d181bf8b52)) (q (w 0x201c0d488290046 0x55c0f541a9903e 0x27b43e08a0103d7 0x1e8c40f88211062) (w 0x14fc2a081a90366 0x1d7432a8451093a 0xb463a988b5124a 0x322c48383870421))) (q (q (w 0x24943d1882b09a2 0xe1e4148ec7116a 0xf6668980c719e1 0xe1a01dc03b0361) (w 0x1d444ce87530a5e 0x20a20d1c1a305a2 0x1d7453287510ebe 0x8c41788250b56)) (q (w 0x1e8c40f81a30363 0x207c0d887a28347 0x22d4548855e8363 0x17643a98e1f0d9a) (w 0x168430685ab0bb6 0x1f7c0d181b1093a 0x6a4011882f08a2 0xfc43b041a39052)))) (q (q (q (w 0x2fa428e855f0363 0x22d441482d188a2 0x16ac3ad8a4d0ea6 0xe1e011882f0f46) (w 0x9ac4e6815d0f09 0x207c0d487a30482 0x1d74360838708ef 0x20cc011882f0b56)) (q (w 0x38421243878346 0x180c16d85670f52 0x249447c82c70c5e 0x339c3a987511062) (w 0xcb41c3852f0b56 0x114441481a31066 0x1e8c011882f103e 0x32c0718a028347))) (q (q (w 0xb1e196862f0c06 0xb1c29781b10ac1 0x249447c8a4d08ee 0x1d4c3a8875b0d82) (w 0x20843fb85ab0eba 0x140c27087a308a2 0x20bc40f81a90346 0x3844c341b18046)) (q (w 0x89c4e689bb055a 0xf7c1968ac503e2 0x23e40fe88a71742 0x1b04532892511aa) (w 0x339c3ae87530ea2 0x6c441885c90b56 0x20bc40f882b065a 0x68c27087a30046)))))) (q (q (q (q (q (w 0x1584120861681c3 0x371429c86cd0656 0x68c28180e11066 0x20bc40f87a30352) (w 0x10a2070c4510046 0x2e9c64f827d04a2 0x134464588211056 0x52c08b41a39052)) (q (w 0x1b343c2841b00b2 0x114424e83f10816 0x68c41841178b42 0x22d4492853f1ca6) (w 0x26743ad8a4d0ea6 0x1f7c0d785ad0ea2 0x20bc6e88825093a 0x23c40388330046))) (q (q (w 0x2934168845101c2 0x16b43a9875b116a 0x12740d7882904d2 0x8c4178dd1104a) (w 0x23c40388330fbe 0x115a047c45101c2 0x132450081a38286 0x16b4047811701fe)) (q (w 0x20cc6e88825093a 0x8c417845101c2 0x38619f8e60811f 0x8e011882f011e) (w 0x3722047c0cb1ca9 0x8c3d141178a5e 0x1640a58be08047 0x6be14f84248353)))) (q (q (q (w 0x6c64c480b10851 0x9a418785971de1 0x249447c8c4e83e3 0x946258870d0e16) (w 0x22bc3128019074d 0x2e8c4ab86890852 0x35c0988bff161a 0x1d6c526892501a2)) (q (w 0x17243ae86c103fa 0x123424a875311aa 0x16ac3a888f9114e 0x1d74532845f0666) (w 0x7f619985ab0ea6 0x674532867f0379 0x9f60588cee837b 0x9041368aab1381))) (q (q (w 0xb465408022858f 0x1eac1c3c0ab153d 0x117e00f87aa88a3 0x13666918477901e) (w 0xf62274c30f0045 0xf662d5875d0d82 0xc040118d7f19ed 0x13ee16d87ed1502)) (q (w 0x142e24c849f1861 0x4228bc0a50de5 0xdba2c0cebf1db2 0xb32130c30b04c2) (w 0xb362e88279066e 0x27ba2d9c1610e91 0x2a822dac6a10b8a 0x9ec5c845b98676))))) (q (q (q (q (w 0x171635188728b83 0x174618781f106e5 0x75a30bc0cf0fb1 0x2ac316462f84ce) (w 0x1a5c46480e48cc3 0x19d60558d9c8ccb 0x2ac33ec14f1715 0xa2448e8ca88d2b)) (q (w 0x1ade5fb80e48d53 0x9cc0518c0d0889 0xcfc4fd46cb818e 0x6945a4822e8d9b) (w 0x1ba619e82250a66 0x14cc0d28bad045d 0x26da112c33d044a 0x22a2117c2e50b9a))) (q (q (w 0x3a0a2e6c0e513ba 0xaac15482c50446 0xaac1118e7a8df7 0x14b2111c27311de) (w 0x11542664713879a 0x2ac37b471b8996 0x1cae6e888748def 0x21aa39fcdd10f91)) (q (w 0x32fc3c647499ba2 0x1bca3afcdd1101e 0x4b471546f385ee 0x37a425883c11786) (w 0x23e42e484871646 0x80c3ad892b0ea2 0x169c3a988d51492 0xf066228022825b)))) (q (q (q (w 0x30fa3b0c7f710d1 0x22ea3c2c05d029a 0x107c00a47a385ba 0x1f062248ea0883f) (w 0x35723e2c05710fd 0x101c26647d98356 0x1f763fb87c8880f 0x1f7e6d387bd1825)) (q (w 0x1aca298c0a50a61 0x1c7c61a46b39c66 0x1a7634f89890d3a 0x3523f2c0310045) (w 0x218a06ac9830ad6 0x1ef43d247f99dc6 0x1a7c1f689f89007 0x2c414782910e3e))) (q (q (w 0x1ee2147c18905ee 0x161463d42918f7a 0x13321f6c3990a72 0xff238dc71b172e) (w 0xe1471986ed179a 0x1db452d8b931be2 0x1bd44c486d30e3e 0x11fc2ff43fd82ba)) (q (w 0x1b0c649447f8822 0x120c23d804d0da6 0x10842ff89f50dea 0xcbe23f85c9065e) (w 0x11ee27c81c71489 0x25ca06ac18901a9 0xe4427c447f9772 0x29743f245ff8a76))))))) (q (q (q (q (q (q (w 0x1bb615a8aa88d87 0x205e01188078b2a 0x211c15b81690c2d 0x1aac34f88bd05d6) (w 0x2ac68b8b270fae 0x9cc3fb86a30f72 0x21d440380230896 0x213c4d388468c2f)) (q (w 0x1de230bc61710ea 0x373432648078b2a 0x185c40e805d1ae6 0x211a40fc7b910ea) (w 0x207240fc81f1a76 0x207c011861701aa 0xa240de86849043 0x108434e87670df2))) (q (q (w 0x37465282730312 0x1fdc3518895011a 0x9cc30b881d0822 0x21d4410881f0046) (w 0x1ffc14486888c2f 0x1c8c38c86a1037a 0x6f60c4827309b6 0x213a3ffc5931395)) (q (w 0x1e741b9481f8892 0xa2c0c082db03ae 0x1be432a86a114d6 0x9a43dc80ab0852) (w 0x1e762828273056e 0x211a410c1ab1c85 0xa4440e879d14be 0xc9c34f479d8f72)))) (q (q (q (w 0x211a413c8bd104b 0x1ee474e811f14ba 0x220422481c3103e 0x185c148881d0f3a) (w 0x4662ca81188523 0x8c2ca8d090c2d 0x254c011479d8522 0x20ae28289529053)) (q (w 0x22043dc8031103a 0x166c14880230f3a 0x73a148c6170856 0x295a30bc1ab04a6) (w 0x20be135879d946e 0x3382418c3211001 0x193432988d50d7e 0xc8c09e483385de))) (q (q (w 0x210647688c4906f 0x3762427ca1b0521 0x66c47c84f70a5e 0x172451189b90ec6) (w 0x218e563829089ef 0x22a615b86c70f56 0x22a43d587b11ccd 0x1b1c24782909153)) (q (w 0x46422487ad056a 0x1b6c3db41199152 0xc7208cc2b50232 0x122c2fa843b0fb2) (w 0x14142cd85d30dfe 0x11fc41046ff8b26 0x164c282859b0de2 0x22a43cf86ff0522))))) (q (q (q (q (w 0x1bfe73c829088ff 0x1f6645484491cf1 0xa4427b85770ef1 0x14142cd84490fb2) (w 0x8c17582731152 0x1b0422e47d98232 0x1f643d6876f08bb 0x208608c802305d6)) (q (w 0x159c22e86f90841 0x1f643d688210bce 0x20c408c802305d6 0x1f643d68b010522) (w 0x1f6608c80230a0a 0x1c5a3ffc4490ffd 0x12b4639828708ba 0x5cc3bf48218ff2))) (q (q (w 0x158435584031256 0x14ec0cd81c71426 0x1ab408c80230bfe 0x1edc3ff87ad0b36) (w 0x5ce28288a90fb2 0x1ffc3d68d8d08fd 0x270a23fc5051152 0x11fc3cd8b371c2e)) (q (w 0x8c139832d02e6 0x1edc3ff87ad0232 0x46628288a90fb2 0x10ec250847b175d) (w 0xa4429c85b715b2 0x1eb43568e9d0232 0x166c3ec87b70ffe 0xa4208cc8a90a0a)))) (q (q (q (w 0x246414841738732 0x1eb413486c716aa 0x1e94744881f0f6e 0x169408c89311152) (w 0x38d438d41198366 0x1e6c0b48b1315c2 0x1eb45748023051e 0x1eb223dc1190f42)) (q (w 0xa4223dc47b0892 0x6f426783990f2a 0x368c06e809f0c4a 0x424011827301aa) (w 0x1ec4046859b0a02 0x1eac20881190f42 0x342460940dd88f6 0x3743e287ad0b26))) (q (q (w 0x112456387aa81bb 0x165415c41bd8f5a 0x11ee28087790b86 0x1614306847909dd) (w 0x1eac14883990a72 0x166c23d8449037a 0x37606e87ad0232 0x23415485c10559)) (q (w 0x11ee4038022837b 0x11fe04682f51dd9 0x27ea277cb570045 0x1706243833f0292) (w 0x1f6656d8e0315ad 0x133c28e87570d49 0xe6429c855b1b2e 0x2b1c148898d1002)))))) (q (q (q (q (q (w 0x6243d2879f01ba 0x140408c87a10046 0x374a3abc7a51a76 0x2ec450847ff8566) (w 0x1b3c23f8d29147a 0x146c3b386a50cee 0x172434e86a91dc6 0x2cc04f818904e6)) (q (w 0x1fc721469d81aa 0xc545a686f112e6 0x1fe280859b0b26 0xd944588d9f0ab5) (w 0xfb43638539131a 0x1fc3db869d0522 0x1ec406a80971c2e 0x424011879f0f42))) (q (q (w 0x14043d281190b36 0x1284237407f81ba 0x14e44c685b7148a 0x11fa237c5010952) (w 0xa42354c09f0166 0x1ec43db846f0d3a 0x37408c879f0f42 0x42401187570f56)) (q (w 0x1fc2cd87a50a02 0x9b4201856088df 0x363451e853b0efe 0x3547718e170d9e) (w 0x8c03f846f0312 0x3742cd85010212 0x1fe3d281190f42 0x290a014c0290521)))) (q (q (q (w 0x16dc686884107e2 0x3742ef84a90a72 0x218c28087ab00fe 0x2004148446f8f56) (w 0x374190832d0d3b 0x2b123abc50100fe 0x25423b3cbff1cc6 0x13402a838f082a)) (q (w 0x12ac1d3839f065e 0x180c60e8b190ece 0x1b3c04685c9114e 0x11e44e340558eea) (w 0x12ae14885b7065f 0x1fc270870d00aa 0x4643d087b10eae 0x15606e846f0856))) (q (q (w 0x1a044958b090521 0x163432386ab0732 0x145414e80b5054e 0xbc404b856f082a) (w 0x35ac0c0801d05b6 0x10845d385e11742 0x3b8c5428bc90852 0x15449288b511aa)) (q (w 0xa143ab807f011a 0x4643d087b10b2a 0x27fc35c405581ba 0x1afc49584ab01ba) (w 0x15606e807f00aa 0xd3408c82b90d8d 0x8c175884f00fe 0x15603f80dd00aa))))) (q (q (q (q (w 0x11d2237c46d11e5 0x1fc56c82910fce 0x1543db80dd1826 0x398c16f89568957) (w 0x2cdc1bd8bf111d6 0x2fac4b98d8d0f36 0x1f9c58486030a5e 0x4643d087b1011a)) (q (w 0x12ac02a87b70a02 0x1dd44d0870d0d76 0xdee06e875700fe 0x34d42db84a1175d) (w 0x374255837b0522 0xdee02a87b71826 0xdec16d831b1a65 0x37403f89fd0d76))) (q (q (w 0x1543db87570046 0x17c41e3840c86f7 0x156c2ff858504b6 0x14f411b8beb0ab2) (w 0x12ae28085930952 0x17cc14885c708e9 0x147425589e915ba 0x1fc3cf802306f6)) (q (w 0x1edc06e8c130b26 0xa1454d40dd80aa 0x1edc03f834d01ba 0x375a02ac11900aa) (w 0x37ec40d407f8016 0xbc43e440dd9012 0x3ad443441199072 0x11d6052867a86f7)))) (q (q (q (w 0x3c2203c167080d 0x1b3c0778b9501c6 0x38e02e808d0c9a 0x1954078c0c70979) (w 0x12f63fb88388957 0x2b640cd8a4f0521 0x232c6a38d890bfe 0x204402e84750f96)) (q (w 0x8c28086db056a 0x15423d84491076 0x191e0a680548bc3 0x156c0cd82410f09) (w 0x135c21d851d09f2 0x161426783210c1a 0x166c1cc853907da 0x14aa33dc50100aa))) (q (q (w 0x13d40cd858b02ea 0x2f5c6bc417589f2 0x2ffc7318b73172a 0x2343608a650caa) (w 0x14bc0ba458b865a 0x27ac6ec838308f2 0x162c36b877d14b6 0xa442e4832d048a)) (q (w 0x191c07188b50cf6 0x166c270881100ba 0x11ec22488790856 0x38e28087c500aa) (w 0x89c11080c7127d 0x37641ef8ba1158a 0x1dbc3be8d6b13d6 0x1e9a0bac32d0b92))))))))) (q (q (q (q (q (q (q (q (w 0x16343c781cb012e 0x6b46d4805f03aa 0x1f2c4ad857b0e7a 0xd6412082db05e2) (w 0x5d4360865506ba 0xa440a6832d09c2 0x140407182b50d8e 0x1124011859500aa)) (q (w 0x20ec2f087c508f6 0x11ea02fc47b0892 0x5d602f80e38896 0x1be41fe88370091) (w 0x33c046891b0842 0x14ec37040498822 0x13246b484631486 0x116a0d6c1670816))) (q (q (w 0x28cc52182131432 0xa4429c83ed17ce 0x6b423c84b7076e 0x177c02a840b02ce) (w 0x37b435941ad8a02 0x23045d388f519d2 0x193432589251792 0x1c920e5c411011a)) (q (w 0x19c40248e2f0ada 0x13840548ddb0cd6 0x1be4532838b019e 0x1546d686f50e3e) (w 0x6b43c14049811a 0x1a9c3ed81ad8f7e 0x2cc469680491236 0x154067847b0396)))) (q (q (q (w 0x5ec15a81ac8093 0x1b4c52d850115c6 0x2cc402484330e02 0x8c2ca859b0396) (w 0x34b420880cf08f6 0x144c1dd404980aa 0x12620880490a1a 0x38cc20b8bcd0751)) (q (w 0x1bd44c4871f0eda 0x33a46f683851b5a 0x246c208808d0dfa 0x20fc40b88091b9a) (w 0x203a024c0550092 0x154024801f0dda 0x203a024c0230b2a 0x1f143fb801f1056))) (q (q (w 0x8c02a859b0092 0xa42024c05f02ea 0x17e190832d07da 0x5d641d84491071) (w 0x27620bdc14d0a55 0x1220d6c5450946 0x8a024c0231a76 0x152423d41cb9a76)) (q (w 0x1a720eac0490952 0x2e8c4e642138a02 0x192c32988f90d7e 0x120c4ab83a916f6) (w 0x26fc4fd82ef05c2 0xcb42e483af16de 0x202440a881b02c2 0x124011808d0062))))) (q (q (q (q (w 0xede0ea81cb00aa 0x1934325892514cd 0x2eb453c82fc8777 0x23e44e6835903f6) (w 0x1c2c3608a650d1a 0x23ac1fb87170e1a 0x14741dd8b7b0752 0x13d40cd85850be6)) (q (w 0xf4c568853b0bfe 0xcb4370881516de 0x232c6a381610062 0xedc2ef80950636) (w 0x2342cd85010896 0x12a423d80230b2a 0x1540ea810d0092 0x205c02482130396))) (q (q (w 0xe0c23c8dfe812b 0x192c0cd8489184a 0x1740678abb0a56 0x31c120893e83ab) (w 0x2144370819b148a 0xdec21d84a10946 0x8c40481610a92 0x25419084a908f6)) (q (w 0x14040e58055102e 0x7ee02485b70a72 0x7ec018814f03a9 0x124011859b0a72) (w 0xc602a80950642 0x107c03fc01100fd 0x254018834683ab 0x12a407140318396)))) (q (q (q (w 0x1f9402a40958092 0x25604a842b0092 0x1b742588b770051 0xfcc0298b5d0e1a) (w 0x2c4467d892507ee 0x1b440468993152e 0x1efc40a80550396 0x205c04a80490062)) (q (w 0x249402a81ed0053 0x164c5b887de8063 0x31c73440498052 0x20e405580310c9a) (w 0x15401487f70092 0x12633288bc8063 0x15204ac2dd0f65 0x2042071c029153a))) (q (q (w 0x3a2407181cb8f7a 0xc422480550052 0x7b6506883a81c7 0x38c0188449153a) (w 0x3442071c0550052 0x7ee02987651516 0x63c109cda512f9 0x1aac32980ec876f)) (q (w 0x204474481ec8777 0x15401884490f7a 0x297c02a41ed8052 0x16da1fec1ed0052) (w 0x34d4018844908e2 0x174c2c985f503da 0x38920f6c0e30522 0x164c2fa81ed0c7a)))))) (q (q (q (q (q (w 0x6b42e984e10fea 0x166c01880e30522 0xb6c413403187fa 0xa402a80ab0062) (w 0x22f40638d068063 0x7b605381fa81c7 0x35120fdc3951b35 0xc474e43959496)) (q (w 0x29c02881fa8063 0x564365802880a3 0xadc31743fd80aa 0x16440d87990a0a) (w 0xc402a804500ba 0x29ac42281811622 0xff4193869f1a4a 0x154051803104e6))) (q (q (w 0x28c21443278052 0x9cc222869f1312 0x1f1402a802907fb 0x23ba193c031064e) (w 0x104c36e885516ba 0x2c242f185710a3e 0x1c34532808d0b92 0x34444c4876d124a)) (q (w 0x1a84535818d04e6 0x107e05584290df2 0x11fa0fdc05d03f5 0x53c0fd87710136) (w 0x316a0fdc273018e 0x7ec3a644338156 0x1adc14841fb8c9a 0x94c73986168877)))) (q (q (q (w 0x305a22dc1e30356 0x1a5401444718286 0x7ec55d447b80aa 0x9cc063814f00a2) (w 0x3944207839480a3 0x1ef401441fb9582 0x4a40fd439580aa 0x2bec370849b0722)) (q (w 0x2ac0b48b13072a 0x4a622480550052 0x72c09487bd0f7d 0x3172094c02900aa) (w 0x2a540b941cb84ce 0x15dc0e5878f0296 0x116c3e5830116e2 0x141440f82b71ce2))) (q (q (w 0x15401482850252 0xbac50088268253 0xa402a82850f86 0x9cc17584f682e7) (w 0x36c473a84c68397 0x17320e5cac10396 0x15dc2bc81cb08f2 0x1542cd85010ef2)) (q (w 0x1f140b984490052 0x1e9a0b9c1290062 0x1bfa0e5c0ab0c9a 0x1520b9c44902e6) (w 0xa441d82eb0cc2 0x4a40b980310f8a 0x2be2094c32708f6 0x141415b845b04d2))))) (q (q (q (q (w 0x1fb4142801f101e 0x15401483270f92 0x180c14841738252 0x17c2b08be70a5e) (w 0x159c282826b0816 0x1e3400f8425101e 0x23e432989890f4e 0x2ac45e86970d3e)) (q (w 0x5cc41c82eb00aa 0xc409488730052 0x103415b882e80bf 0x144521880f07c6) (w 0xc443980291a1a 0x14e4363805510da 0x17c43488010b6e 0xa421d85010252))) (q (q (w 0x17c434803110e6 0x27ca028c12900aa 0x2343428e930312 0x33c46482ab033a) (w 0x514666405f84e6 0x9cc144805e8253 0xa43ca805080bf 0x71c3ce41738522)) (q (w 0x14e4363803116e2 0x10d41c188510aee 0xc846d786ab1416 0x2cb423c802907da) (w 0x14406783990b0a 0x71e0b9850100aa 0xf8c20682090079 0x1584522855b0976)))) (q (q (q (w 0xae4502898d06ca 0xe0c4288235038e 0x36bc3558a0b086a 0xfb4596832108f2) (w 0x39e436385390b0a 0xc401482850732 0x13840b987f5019e 0xa6280805500a2)) (q (w 0x166430884ed0c25 0x482018c49d0892 0xf62ba8e8f1c46 0xad40114051893a) (w 0x5ce1968ed480ab 0x24ba0e3c5930b75 0x2bba0fdc273065a 0x11a420342678b3a))) (q (q (w 0x2a4c58986e10523 0x2a8c61d42b58892 0x234401142b98f06 0x1cb455a82b30642) (w 0x53c3df83110572 0x102c3c1432799f6 0xd9446884cb0296 0xf44d480230642)) (q (w 0x20442248ae90062 0x1f6c5df8029064e 0xc34011403d8b3a 0x42434a802286cb) (w 0x14474543958b32 0xe662cc80290892 0x2ad21cac3950f41 0x8c3df88b1061a))))))) (q (q (q (q (q (q (w 0x10cc67d83270572 0x1f6c3d0814f018e 0x204215cc49d1022 0x203a193c399072a) (w 0x1c452043959b66 0x2efc2a0823f1b76 0x66c55a83110602 0x9cc6d782ab0642)) (q (w 0x8fe13680cf0b32 0x8fc01182b30fb1 0x19540af878302ca 0x1f6c2fd870514ca) (w 0x33c01488130712 0x28d211fc811101e 0xa4409838902b2 0x203c408823f0f7e))) (q (q (w 0xa41ca8812847f 0xa4c0a18a3487c7 0x1f6c1f180230566 0xa4409880f0712) (w 0xfb6159829287c7 0x5a41f683950045 0x1f6c11f83e30f7e 0x8fe3d080291026)) (q (w 0xc9c3d080c70079 0x207201ec23f0572 0x8a11fc03d153a 0x202c1d542b98566) (w 0xc9e386864d102a 0x175437084030605 0x206c2c985f10bee 0x14743ed83bf0a3e)))) (q (q (q (w 0x81416582fa8607 0x25d408a81130516 0x8c05183270cb2 0x1ffc10c82db02b2) (w 0x349c0db85f70f7e 0x1f6c40a881b0b26 0x121c36641138a3a 0x44c0dbc5c9029e)) (q (w 0x206a089c03d103a 0x5da102c7ff0a3e 0x291c3df86d70caa 0x206c3c18aa31a4e) (w 0x8c28e851f0606 0x1e82089c113040a 0x44c5f441779326 0x5dc37a871f0f42))) (q (q (w 0xa440985df08e6 0x253a089c7bf1022 0x164c11f8023061e 0x28ac37482e282ef) (w 0x8c0608273117a 0x14740c081770566 0x267438f8be909b6 0x1bd453286550d42)) (q (w 0x33ec02586f90dde 0x20544058b111326 0x204c268803d103a 0x5de3d081590052) (w 0x8a102c0071d45 0xf440e82b3153a 0x336452342cb8f42 0x8fc39680230f06))))) (q (q (q (q (w 0x5dc3df83150596 0x5de40d88110f42 0x2a143c182db0e59 0x234c504877507f6) (w 0x5dc089803d103a 0x107c01141139022 0x134408989310566 0xd3440a881102ee)) (q (w 0x207401488130b4a 0x1a940724113807a 0x2a8c1d341778a32 0xf40bb881c847f) (w 0x8c1a685a51262 0x2a8c56a42b38566 0x5a40b587a11156 0x74a165c1130286))) (q (q (w 0x74e01488130926 0xb0447c8af70c11 0x14845e284130d2e 0x3a542af84d30516) (w 0x1efc10680b105ee 0x13341e684691666 0x9cc37083bf080a 0x172423c8497067e)) (q (w 0x2b84011881b0242 0x16745748d6112b2 0x1f6c40581d3101e 0x204c268803d103a) (w 0x44c15982cb0052 0x1cb46c789288243 0x1dec0118271061a 0x1efc38286550f2a)))) (q (q (q (w 0x204c68a89010192 0xacc01e881d0052 0x484224880f0f42 0x63c07b403d8226) (w 0x20645a587a08227 0x157c2e38a708243 0x19541d541d38c1a 0x8363ad892b0eba)) (q (w 0x202c3d0828b8b56 0xace01e8819102a 0xb6c18681e90045 0xb2e4b180228583) (w 0xb8e02980a701d9 0xdbc1b8830d0579 0xf41e5881885f7 0x98415e83708607))) (q (q (w 0x6940d3823284c3 0x98419089bc8467 0x1d743a98a65124a 0xc0c3c1816b0b5a) (w 0x12743ed8b6d04c6 0xf440c8dd1101e 0x1e841598811103a 0xace50f802284c3)) (q (w 0x8a096c12d1641 0x374440742bd926e 0xc360a388fa8607 0xad2193c32b07b1) (w 0x119c21b42b582ce 0x26921cacae10dc2 0x2b6437083d9880a 0x1e2c01143e3893a)))))) (q (q (q (q (q (w 0x22ac2fb82db061e 0xc3e53f84670a4a 0x101e2a08d370c1d 0x40c1d485cb144d) (w 0x1934367872716f6 0x107e1f484d1150a 0x32245bd8c651681 0x10ce35d864d0e4e)) (q (w 0x1084108856f1d2d 0xb841198433124a 0x2a41f4841f05de 0x204c40a880b0cfa) (w 0x1e840b085fd0052 0x1c9220fc03d1012 0x22d45d38cab19aa 0x8cc5584433924a))) (q (q (w 0x202221ac32b1706 0x206a21bc03d02a6 0x107c40e443b875e 0x206c01e8809091e) (w 0x10d220fc4370876 0x4f432588331192 0x10d221dc0c70656 0x1b0453288d519c6)) (q (w 0x10ec1d587170e1a 0x4f619580c7027a 0x39e1da84a101cd 0x3842140c2810045) (w 0x2bb41af8cb103ee 0x1dbc529435f85ce 0x197408a44358df2 0x64c0114115886a)))) (q (q (q (w 0xa5e14b80228327 0x8a14cc2990045 0xc2c01142ff85fe 0xa7614e80228617) (w 0x8a14ac2950045 0x165c01144358b2a 0xac615880228877 0xc7a0cac1950045)) (q (w 0x9fc011431f850a 0xc16182802284ff 0xaea183c3070045 0xc6c01142bb850a) (w 0x116e48280228637 0x8a239c96d0045 0x2bd4011447b9506 0x122659280228907))) (q (q (w 0x8a25dc9e90045 0x232c01144c796b2 0x13b648a802289a7 0x8a27bcbdd0045) (w 0x26b4011450197de 0x13f627e80228a0b 0x8a2a2cc050045 0xa4c0114027804e)) (q (w 0x152663080228527 0x8a2b8c9610045 0x351c01141098212 0x15ee53a80228aef) (w 0x8a2c5cb2f0045 0x315401141c5838a 0x16561428e128b1b 0x385a2cbce0f0045))))) (q (q (q (q (w 0x35bc011459b850a 0x16ee69180228b6f 0x8a114c2290045 0x250c01145cd963a) (w 0x17ee4ae80228bc3 0x8a103c2070045 0x231c0114025804a 0xa161428c948bff)) (q (w 0x8a30bcd630045 0x2b9c011462f912e 0xc6618c80228c7b 0x8a323cd5b0045) (w 0x379c011465995d2 0x19866fb80228cbb 0x8a332c9410045 0x7c401145d18ba2))) (q (q (w 0x136626c802283e3 0x8a338c7d90045 0xdec011467b98d6 0x8e1f6802286f7) (w 0x20e21f6c45710e1 0xfb20b2c165191a 0x11fa33ec145014a 0x33dc4b380d1030e)) (q (w 0x136223fc8ef13ee 0x19f439f445188a2 0x169422881691826 0x1eac2d2867c88a3) (w 0x388226cc1690e7e 0x9cc0f482db1a5e 0x16ac3ae8a6509b2 0x8a439f467d8f56)))) (q (q (q (w 0x2994154856f1906 0x16ac3a989250eba 0x1cac19f867d0f56 0x1fb433e84d90b6e) (w 0x1eaa114c7ab018e 0x212443686dd0536 0x8a4407875d0caa 0x14bc4e7878d07be)) (q (w 0x292428e85c90c06 0x229c246875311aa 0x1d4447c84510b8a 0x6e403c429b8b56) (w 0xa9c09b813100f6 0x30f41e1856f0552 0x1914532829b115e 0x8a440789250eba))) (q (q (w 0x14bc4e7878d114e 0x17243a888f90c06 0x1d4c46a8a490a3a 0xcfc22885c50b56) (w 0x1ee06387aa80f3 0x16ac3ae8a65058a 0x10540578514826f 0xd3435884210852)) (q (w 0x1d4c492884910da 0x67410181370b56 0x11fa0dcc229101e 0x11442e281b90d52) (w 0x16ac3ae86a114ca 0x6e64368229101e 0x32c6ed86b505f1 0x15bc21187ab014a)))))))) (q (q (q (q (q (q (w 0x6e44fb82a7055a 0x2994424834d0406 0x16ac3a989250eba 0x1ec67640cb826e) (w 0x11442e280cb0bc6 0x32e2d5875311aa 0x32c03d8ced136d 0x21aa03dc4510b8a)) (q (w 0x32e3f681a1131a 0x21aa09bcab50ebd 0x171c15581a11bde 0x11442e285e70ad2) (w 0x1d4c46a875d14ca 0x1cac114880f0b56 0x6e603d832100f2 0xdbc11480cb101d))) (q (q (w 0x1ec19081b905b6 0x32e03c872b09b2 0x1eac64181370e7d 0xb6c06582ab0ade) (w 0x1d7432a8a650372 0x8a42d58753124a 0x21aa065c07b0642 0xdbc3d5898d058e)) (q (w 0x1d7433f84d90fda 0x1cac114880f0b56 0x1e603d832100f2 0xd9439f85170f55) (w 0x11442e2807905b6 0xcd419d868880f3 0x34406541378c4a 0x2cc0c389668373)))) (q (q (q (w 0x35c0dc8137030f 0x32c15080790512 0x1a84114880f00f6 0x212443685ab0eba) (w 0x2d6a03cc4510b8a 0x266a03dc7530166 0x19d443540cb8642 0x203c15c81b98052)) (q (w 0xeec1554229856e 0xa36053828c8537 0x2fa4150c97f1325 0x233a162c5f30a3a) (w 0x3534063833f028a 0xeee4a582f98f92 0x3b4238804511ed 0x39435586530156))) (q (q (w 0x203c2838269018e 0x8a43f681b90776 0x22dc17c43bb9296 0x16942f287ed0452) (w 0xbe42a8887485f3 0x21ca17cc2290fda 0x9fc2c843c387fa 0x346c31243fd8bb6)) (q (w 0x118c58744518a2a 0x2bac4c0447f8932 0x17246da449997d2 0xa9c2b68b8889b3) (w 0x1d445328517933a 0x128430645918eba 0x1a8a2f2c5a10bb2 0x216409b460d8fee))))) (q (q (q (q (w 0x19162b78415054e 0x37ca2c8c1a10b21 0x16444ce83211c32 0x52452c467d8ea2) (w 0x67c06b82aa8d1b 0x1a7611487aa8d2f 0x12c41fb847d0d0d 0x1c7c70a469f896a)) (q (w 0x2acc0cc855a8d47 0x89c11581708333 0x1aa64a685aa8d4f 0x57a359c99506ad) (w 0x35340b2878d018e 0x59613987ab08e2 0x34bc0b284fb06dd 0x1a8432a8a6504e6))) (q (q (w 0x5963d585a90eba 0x17ec158857b10e5 0x9a403c886902ca 0x32120b2c5411072) (w 0x396c27dc61308f2 0x17ee3f685b70286 0xc2c14a809707d9 0x1e443485fb0326)) (q (w 0x16dc0a182b10b4a 0x25921f6c7ab0fda 0x11e42b085b787e2 0x11e42db45fb8c26) (w 0x16dc18b855e8b6f 0x17ec281886b0c26 0x1d6c532892b1a5e 0xfb413985ab0eba)))) (q (q (q (w 0x9a40b2807910d2 0x3ada0b2c7ab1072 0x1f2218bcd2f04e6 0x13ec0a1815905f6) (w 0x1d7453285a5062e 0x2f8218bc7ab0b5e 0x2143e48045028a 0x32fc3c6816b05f6)) (q (w 0x184c28580c707a2 0x19542af880f0b4a 0x21a43d585af0eba 0x15b426b4317862e) (w 0x299445a83171a5e 0x1eac2d7875d0ea6 0x16da18bc55f0a3a 0xf462d4875b1256))) (q (q (w 0xf4443484050a15 0x266c1bd43d18c26 0x1d743c68a650816 0x31c5f985af197e) (w 0x203c3d583d10642 0x21ac5ba82c686f7 0xb1e40787ed131a 0x1eac163837b062d)) (q (w 0x6840638d82858f 0xb1c297853910d6 0x1eac41c8165101e 0x381c1e187c882cb) (w 0x1eac32e850719a6 0x1a743f685990aa2 0xb1c00f880e858f 0x20e43d5816510e2)))))) (q (q (q (w 0x1e43aa886882cb 0xb1e40781b910e2 0x189a18bcd1d0995 0x5ac623437b805e) (w 0x3fc26488ab0286 0x2064181849b07fe 0x1e9a181c7a1007a 0x7dc4f743c38156)) (q (w 0x99c75f839a87a3 0xe7a133c59d0892 0x32d43d4439b87ee 0x13140918e9a87db) (w 0x2752091c587087a 0xc9227dcba30436 0xed4133432582a6 0x2dac3d042678052))) (q (q (w 0xed601e88090666 0xce4fb803311dd 0x10a2285c92b0755 0x101c18e4551994a) (w 0x268c08088228b6f 0x10e42fb45fb8942 0x10e6235817f1aa6 0x22d414b81811c29)) (w 0x25e423286e08c4f 0x65d9216 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(6,1139534415682822360),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,117653515870233),(17,9408960980012831604788),(18,9335065903582705516596),(19,9335043396581497045044),(20,2040039),(24,9408961002007292469438),(25,170428463489031),(26,9187523505881194619030),(29,126455515504777),(30,136902151045160),(32,9076798002144061571207),(33,74357719601440902302318798),(36,69823015329817),(39,314473343895699096476005498905),(40,77078097902025242631143639),(42,136901614182452),(43,138555177050236),(47,8377397775155182643885397751701529),(49,1207024624592855044),(50,562985690569449504),(54,918838238302544004),(55,262470492037476332792856092678),(60,1013427576855535702),(61,207261968801797),(63,981900731069595794),(64,162145531181842440),(65,71636529581036133147615374),(67,15717068780757343856017412),(70,67),(71,153933305774087),(72,1013431976446238880),(73,4685936917165254262831),(74,17614339910880350967769306588158156806),(76,170432825540633),(80,9664012297),(86,1387137825643929605),(91,1333091880732491801),(92,1697904892972613657),(97,3468379716618840866835),(101,170437120532505),(102,423386195876323335),(105,1788117074863382532),(106,3557105684),(108,1333091880732508165),(110,9298023796647515365416),(112,8523816985),(113,3578961117264337903636),(114,170432825565209),(115,9408947489558740271319),(116,10470203527),(120,153935990169608),(121,1387177408263856153),(123,441381903896182804),(124,196819494232105),(125,47525620721578902731620965680362438670),(126,7563957791726800871560),(127,8302034753246813757597),(129,59489605704199404844635794627845365764),(131,1139547607271809111),(132,1121531562716307508),(133,1441187619047546897),(136,1860038328989302806),(137,441381903896051717),(138,4611956251999162499084),(139,1076465322825851001),(140,7896071240446439505981),(141,1176501089039917271056484411686916),(142,1139537164662710374),(143,9298280544162104180776),(144,136350716461085),(145,5091493946537434346100435472548055),(148,2213847995569993334804),(150,572025880273756226),(153,139104865665144),(155,32038969473756369778688004),(158,309517050156031021034179395609),(159,1148556459015676111),(160,9408979015856448610466),(175,1261061223655587857),(177,1585320401457127441),(178,140202094542912),(184,66524614664230),(185,4686035980413332357142),(186,9187455935386055524416),(187,8523259929),(189,2398355973651537510408),(191,1148557009174143191),(195,66524010586117),(200,10773132750418941878276),(201,95119098552372),(202,92919806599220),(203,94569275629700),(204,631425893670504636228209975458),(209,88518806413332),(212,66522131382289),(214,9408979023553030185167),(215,102762605728309659993948164),(216,28790136861),(219,69827377766425),(220,9187442366310171090969),(222,93695662009124756369096708),(223,544992184123072537),(225,1121530462735098025),(226,1112492474402897972),(227,1139547611433074904),(228,186921070796837),(229,1873533182671003665),(232,136355080093737),(233,940911507954759504569386270845),(234,4990076945549834728880645088960690),(240,307041168638452088749129302044),(243,17047216301),(244,66524480446489),(245,59157542524960369586311090327848689684),(246,238718270189019141),(248,9334921797192064974900),(249,102266259734690),(253,4685765761686911057940),(254,4686036011203214983233),(258,1237125),(259,626465669962511965874407358516),(260,16913375373),(261,5132053810961085260637156010098833),(262,1697915340145049625),(264,12544263394569050333190),(265,29140413874196),(266,1878070871991271469),(271,9408947493955041632418),(273,51509735027119074660960467526392889348),(274,128462463042712374295805999),(276,9187442425142901915673),(279,68727597391925),(280,631425288912419899384035377314),(281,262474420603587145679784583189),(283,129757942767783),(285,1697913689065439254),(286,16040190086),(287,1477273046418587673),(290,4612235493319075242016),(296,572010485298741280),(299,544958097047887892),(304,106114147401768),(307,136904298946775),(311,208915598770267),(314,1387141674538803220),(315,51177427936563469212387987540404125700),(318,169333179719709),(319,12550823988),(320,12013690932),(321,69521536662592224731857030),(322,7084410015748688412725),(324,11363757328498919055401),(325,544993835538202649),(326,11363433067675876794373),(327,68723033841693),(328,1013428677172764817),(329,9408708773485896532020),(330,846777896022474804),(331,9002857885867223318580),(332,9002857885867223187508),(333,1844845557902167146504),(334,9002857882567748780084),(335,3911083585281550499844),(336,23958102041),(337,252565762797351157964472492038),(338,1261061224729354257),(343,1139548711145636009),(344,106115288604724),(345,846777896021688341),(346,75263934274210124822356008),(348,136902151184436),(349,136352328261685),(350,833201118925619224),(352,869298642468413465),(354,76473782561643820159836185),(355,64684652549269674892107801),(356,567642497759152476131348413207435041480710),(357,9002857885867223064628),(358,1878070867628875802),(360,869298643609600052),(362,391851654045237273),(363,1148553159809392795),(369,1261037034399776773),(380,5132066198220676641644846783045657),(381,74960522115100158217945245),(382,307041168527758110209454997532),(383,106115557187636),(384,869298643609600157),(385,8302025738899726598184),(386,103916399468596),(387,139100906020916),(389,106115557072948),(390,69827377504285),(391,76472860048802502356705320),(393,139102986444973),(395,631424381738367772259096199288),(396,1139531663682060340),(397,139100905775156),(398,1139514621251829917),(399,7084401006900166230069),(402,20771641868175774113672695066319667265),(403,4612231012260845723673),(404,1441187618040913952),(407,193529012559937),(408,2150175607070007400802309141545004),(412,210015244501051),(416,69827377963116),(419,17047224511),(420,76473782561643824523026564),(426,96716463925149484414402589),(429,1720444884026376243),(431,7708108024104677745792057365340192),(432,1261021641035620360),(434,106115556941876),(435,9335115471768325136545),(442,80273342496835),(444,3468379719917845553172),(445,15089756444153048276996),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(451,8120606745),(455,12027736550504854511622),(458,626465669999509053855686197288),(459,66526963572784),(460,1148554809748234455),(461,180326417145926),(464,1121519466880368809),(466,105562780213273),(468,15053020595190753755202),(469,12987768894067814449177),(470,923326993851793540),(471,68725986926624),(472,572017632728301609),(473,932334193106534532),(474,9187235223266427928605),(475,29140413743109),(476,986377388634980484),(477,75264745926459507545120793),(478,119860593524899),(480,9335178503470135394356),(481,1261043633348616209),(482,1932103619139182604),(485,8120377361),(488,1387141674136117293),(492,1139534415682797773),(493,2150170653798176453410861072367660),(497,631425892895651302143604097064),(498,1148536666665394383),(500,56631359037472),(501,1076479072627450006),(502,11806461178467313885216),(510,77078097897519442973646900),(515,9408965512754483560623),(523,188022595969049),(524,1540282755445891091),(527,1135044006570106920),(531,572025880273395757),(534,9261373541367915528231),(535,886467838261088853576098045990),(536,886467838261088853576098045993),(537,8458027277632635682348054924820505),(538,16712114228),(539,1121488672701874209),(540,77078356115907128467931293),(541,16980549684),(543,999917878962077846),(545,693278461854797997441164771353),(546,11363757328498918924313),(552,67298171142317284704763489997499285508),(553,15385134048311459332122),(555,66522601168916),(556,1148544912532709545),(557,134698496884788),(558,1950111969327956028),(559,14362001449),(567,9408979025202633089181),(568,153942432620564),(569,1139548159443443764),(570,35736879603737),(571,14362673238),(573,851275997957562420),(575,1148541614735728785),(577,869295894763405364),(580,846777894210412596),(581,77078356160953570572337314),(583,69827377766465),(584,1135026966690889852),(588,563009333961916436),(595,1396185707835727894),(597,238048629694472),(605,1139514621251829812),(606,139102583783488),(607,1013430876934693071),(611,229260792365108),(617,139101979516980),(620,7748194943147648823083879971110956),(628,139101174472756),(630,1148557007965921332),(631,1603468396938592308),(632,4685896368825353682976),(633,4612230989720588820497),(635,869298640253255708),(636,1071984270166769830),(637,115465624213971494951591983),(638,77078356160925530475216948),(640,9335043399328933773364),(642,1139548159778988084),(645,15828567481419085398041),(648,196819762864198),(650,262463237744544753136515039236),(651,124833028320445410897633318),(652,27984830489),(653,169328817643561),(657,1639378441399271468),(661,2287567419519688425480),(662,138554371571884),(664,35736074264584),(666,1648378493358686254),(667,1648386740299874350),(674,9335164993771436048436),(675,544992184458616854),(676,9408978994413287260212),(677,126456656355462),(679,631425892895669293448812560541),(680,1788115973472428038),(682,9408947491206262562978),(696,1139548159443738676),(699,139102919041076),(701,101163459354676),(703,66524010586132),(704,74357239914028594649202823),(705,999917878962077875),(709,1148554809747972148),(710,9335065901383682261044),(712,1697913689065635881),(714,123151745196053),(715,9408979010356273111092),(717,10469416981),(728,56628405936136),(729,4464548950739721256985),(730,15975173135897138208809),(731,5172640922157994947488110506950813),(732,252559717614711136174987091972),(733,1139516819939524660),(735,195735887781965),(736,69827176439837),(737,136904768684216),(738,16913186940),(742,9335043399330275950644),(744,9334921797191058325556),(750,66525151436825),(752,1112492474402766900),(754,140203706245335),(763,139104060407996),(764,69821136052244),(765,5172640920948109820624304470491293),(767,9335174016364457558068),(768,4612230989719984799776),(774,1015895),(777,140203706269886),(778,105015844151461),(779,869299194304995380),(780,1751936540138848260),(781,3449113),(782,1751958533056086060),(783,1148555905367113890),(784,1787965337157812228),(785,227053312294950),(786,1823994134176776196),(787,126039519552710958685937716),(788,195735887642644),(789,229256563998828),(790,68723503702036),(791,1139531663682084916),(792,369312763308326932),(793,1769972931565568044),(794,170432825442329),(795,1544788004340932633),(796,1585320400517603353),(798,1139503625396551732),(799,1148555360443310255),(800,999917878961037335),(801,3481873),(802,59489240620826539114568158078287790084),(803,7121204412059384610868),(804,83722024154955344087973954),(807,4685765755087962161160),(809,3514649),(810,3547417),(812,1121520016703365172),(813,114860497212376374477168672),(814,631425893596573518352721616936),(815,1044962121103302832),(816,9187347847899782553652),(817,3514655),(818,1130504672546816052),(820,3252517),(822,3350821),(824,77076142272396464391069748),(825,2924564),(826,56628405936153),(828,19647332235241384120156177),(829,229260523446324),(830,13909993571534684864553),(831,3547433),(832,14352044320389790793794),(833,14499618272979467206722),(834,1783483730447679532),(835,14942340130748496445506),(836,1819512527466643500),(837,544992183921844265),(838,193522570108957),(841,14610042008051426590736),(842,6509994009),(843,170427658084359),(844,486445387826438185),(845,9298275991627162361906),(846,1121513967912951894),(847,122416726221243987513589792),(848,3547445),(849,28522111012),(851,66527902998575),(852,69827109331009),(854,1139547611433074872),(855,19647332149671341664116744),(856,262462633392378466706752110620),(857,544971293200973872),(859,572025878662783001),(864,3547457),(865,4612122914874605248537),(868,1022657253322652385856062849062),(873,3481929),(874,14905446628856040955950),(876,572023677492043805),(878,14610298737421724516418),(879,80273342496875),(880,981897982156013608),(881,864771401797632064),(882,1134987379439861884),(883,262472305868950137102397882384),(884,128461577598996836237328431),(885,1143994578694602878),(888,9335151500564068843677),(889,563016477431799828),(891,207261498900505),(893,6287854018300656283507998377345046),(897,229252201357337),(899,963850593599782998),(900,1035908187637710950),(905,138554371711148),(906,80273342496792),(909,68010047283624716532949016),(910,3449189),(911,3481957),(914,13135396885451952685060),(916,3137895),(918,869298094524833937),(926,1008886589873487968),(927,117658214146076),(929,1441221704109391897),(930,1860053722890649650),(931,657604719426961424),(932,126458199482470),(933,1603450796161540132),(934,229252201357353),(935,1117012568181407864),(938,69827109330969),(940,8121057383),(944,139103255052384),(948,25569362023),(953,170428463538214),(955,1148557009711014095),(960,544968543817842708),(964,139099159863317),(965,66524480446484),(977,1387144423317872665),(979,1261043631469527057),(980,544971293200973856),(985,262474118076930293647676858374),(989,841831266126312759962680803372),(990,3557105689),(992,1139547610023682263),(994,138555176222816),(995,139103657705574),(1000,130306155274338),(1006,139102583488540),(1007,139102583586869),(1008,9261373532570748764310),(1010,436896446344929305),(1011,1007724),(1012,1139547607807819828),(1013,563016478237302820),(1015,631423777755100336306609701014),(1017,572024229797994543),(1019,2072663),(1020,53332622835748),(1021,140204712976574),(1025,105557411668009),(1030,1148547662855143593),(1040,3579091732649453535285),(1041,9408979023552426016954),(1042,2531348),(1043,32988905807892),(1044,1121531562716110900),(1046,122416947568645027024486404),(1049,1265580219130290208),(1051,562985691508899862),(1061,66524816048157),(1065,1013431976714764495),(1066,314468809833471633322033012780),(1067,16980295843),(1068,13209264929291949719559),(1069,170428463464473),(1071,1116972980930379896),(1075,66526292484149),(1079,1333101226849804296),(1085,1697926886896181301),(1090,1261021641035636744),(1095,1139540463197888669),(1097,195719646748677),(1103,56627600588808),(1104,180326819233799),(1105,2892057),(1106,14508622639543973983731720),(1107,1720444885033271358),(1109,92369446043669),(1112,1148524020670759074),(1113,1720444882952806462),(1114,3416421),(1115,76473561115149296941154461),(1116,436896997308571656),(1118,169328817643545),(1120,3383639),(1124,3383607),(1126,154485544861718),(1127,2287634973514098982932),(1128,279252316102795286),(1130,3416445),(1131,4612172460518827065376),(1133,1261030437330010117),(1134,140203706269907),(1135,572010485298765849),(1136,423386197285666841),(1137,8389042205),(1139,631424381738367772256143384696),(1140,1720545490481430550),(1141,193520556679200),(1143,170428463489046),(1144,170430141284405),(1145,1148557009912430812),(1146,22817726484),(1148,3383679),(1149,572025876515127325),(1150,2150098845719558045365482201071620),(1151,2398355975300804952081),(1153,2924897),(1155,196819964190790),(1158,126454307012629),(1161,274854729019115366590001463342),(1163,391858252255797256),(1165,47831507476500),(1167,47831507509273),(1168,31133455808773400576704534),(1169,23891435556),(1170,3416405),(1171,2891867),(1173,3514721),(1174,2892097),(1176,833231906056503320),(1178,3449173),(1180,1148557009576886460),(1181,1720444884831944769),(1187,869298093920936096),(1188,169328347742228),(1194,2891897),(1195,262470492037476332793191841836),(1196,1121530462735098040),(1203,66524010545172),(1204,8458074321772422896898226222800942),(1207,127558852305022),(1208,1441256895997812768),(1209,139103456428220),(1210,3416373),(1211,139102986543292),(1212,139101979771037),(1213,2793781),(1218,53331682918420),(1220,3514709),(1221,1148554810553598136),(1222,1148544911525945506),(1224,1878140147598794777),(1225,22817251353),(1227,544971293200875552),(1228,139099160649753),(1229,170428463489049),(1230,3383655),(1231,6912647209),(1232,1720444883154198590),(1236,1148554810553467064),(1237,1396172512890789910),(1240,6912925721),(1241,238048294379556),(1242,373821311207809031),(1243,68727665008700),(1248,1333122117772058632),(1250,194067829268509),(1251,193520556818497),(1252,1338760365869130634451910846971913),(1254,1441221704109391904),(1255,1071986468787331217),(1256,3449161),(1257,436900846270414856),(1259,1139547611432681641),(1260,1148557009711120606),(1261,8539156906375245376196367035342870),(1263,572008833883791398),(1264,463918593730748438),(1265,15976492714780099256361),(1266,1062963875161890992),(1269,1720444885033271361),(1271,169328817643556),(1272,571978045544669192),(1275,170428463489062),(1278,3416172),(1282,95668787273862),(1283,228706942427233),(1285,3514711),(1286,4362510361),(1287,175928370536496),(1288,1333094629981364262),(1289,1396185707835727910),(1290,22817824788),(1291,76473634987712128990503090),(1294,74357940935341591244529842),(1296,1878194567183605837),(1297,208915733127228),(1298,14093884496541143916583),(1300,2547732),(1302,136347495440417),(1303,4612235510912603635741),(1304,572010483352510493),(1305,130857454665901),(1307,12886466733),(1308,4686035992508765798425),(1309,1139516820946182196),(1310,180326416850961),(1311,69824827408437),(1314,130857454641328),(1315,180326416719889),(1318,3514697),(1319,571992889354297352),(1322,43982612799496),(1323,1135037963551768748),(1325,180324604911641),(1326,68723839246361),(1328,1387177409069359129),(1329,2785429),(1330,3547447),(1332,1139538262832316561),(1334,207262304403481),(1335,56630687637529),(1339,13209264933140576059430),(1340,170428396429350),(1342,1121530463204942039),(1343,139101979811997),(1346,27985420348),(1348,1261083214357930004),(1350,1612345298024652847),(1351,1071986469257322701),(1354,69822545395737),(1356,2301972),(1358,69825498357785),(1361,92368640614409),(1362,3579028655863706583048),(1363,1396172513494769689),(1366,119996218070688392208859140),(1367,19647332181193240051105812),(1368,170428664692761),(1370,869299194304897169),(1371,170427859386390),(1373,1261030437799796758),(1374,572025876515356704),(1376,8523409190731657134287),(1377,62870636653085369849487502),(1378,4095636594410358423596),(1379,1040471),(1380,10330469431197724491796),(1381,170428664815654),(1382,22818234450),(1383,8302034753246746378385),(1385,1333091880732508185),(1386,17593863929864),(1388,140204712845519),(1391,144128933447761928),(1392,1013428677844263072),(1394,15089733919008555704326),(1400,74357239909522245437104278),(1401,136351857418281),(1403,314470321470415540720478142508),(1404,68009198625294443101831325),(1407,1044962121103048879),(1409,193520556818511),(1410,360305564053585928),(1412,193522570109007),(1413,127555160875089),(1415,1013431976714281105),(1418,9076870067985173766183),(1419,66526963572796),(1424,69827377963068),(1425,572025880273731646),(1429,9408911461310067622054),(1430,140204511650014),(1432,1261043631469543441),(1435,85768417058849),(1437,28522618978),(1438,58337681351883070110957725),(1439,6308945942),(1441,8301827554674377588872),(1443,196819494158374),(1445,8120410137),(1447,2924825),(1448,9408947485158747242658),(1449,11438129878859730870294),(1453,229252201357332),(1454,1787965337627713540),(1455,1130522268155822230),(1456,210023767433310),(1457,196819964190761),(1458,193520556793888),(1459,1148554810553598168),(1460,1720545490481430553),(1462,9408839394919600980130),(1463,572010485097414688),(1465,170428463259667),(1468,1148557008100319422),(1469,1842126183651868697),(1470,77078356169944825700270200),(1471,7121271971546185244697),(1472,1531394301769203732),(1473,34087008149524),(1474,1139535515060002990),(1475,1261037035473543190),(1476,1612345298024710185),(1479,981897982156210240),(1481,180325276000281),(1482,1261030437799796743),(1485,292754868647698440),(1486,869298093987987519),(1487,25502392427),(1489,1720444884831576111),(1491,2785371),(1492,37480722203628425615786028),(1493,37480722203630075017445425),(1494,1720545490481061935),(1495,119860593524760),(1496,32038895664264827462058000),(1497,1139534415481462938),(1498,153938137784345),(1499,4685936888025981329416),(1501,1148557008100319295),(1502,23891632164),(1504,170427591024662),(1506,106115355779234),(1507,208915598286893),(1508,27985420365),(1509,77078356174464369454448802),(1513,196819493986351),(1514,9408974506756511072358),(1516,130300248907812),(1517,2809943),(1519,544953148775759880),(1520,544953148775776264),(1523,1148545463832150192),(1524,23891640423),(1526,96725429056282854917668884),(1530,140203236507838),(1532,196819493773319),(1533,106394253839212728713723936),(1536,1441220604597854240),(1537,1585447395251576864),(1539,1333091880732401669),(1541,175926222913568),(1543,544953148775776276),(1544,544961945942671368),(1545,16980295704),(1546,544987237797314582),(1548,544968543817842729),(1549,27985059917),(1551,2916459),(1552,66524480446505),(1553,170427658059801),(1554,1860038328989499417),(1555,869264005636980760),(1556,9039904516195933970589),(1557,1139547611432755369),(1558,127557308907629),(1559,14905446628855839596585),(1560,981902380337037398),(1561,32038674262801896899411984),(1564,19647332235236435579551764),(1566,3416146),(1569,21542969404),(1573,74356907868128918665052294),(1576,2941239),(1577,122408425186410819356295234),(1580,544996034963906582),(1581,17593863946260),(1583,14462706768234515324934),(1588,15089670863666976956420),(1590,2150175607069564678944540112306220),(1591,195720318001197),(1592,1139547610493419735),(1594,1884387),(1595,175926222905361),(1598,1261037034668236822),(1599,1720444885033402462),(1602,66526963810336),(1603,66526963695648),(1604,13209309965286008807456),(1605,195721459155021),(1606,170428664791065),(1607,170429872873497),(1608,193520556695584),(1611,1333101226581327889),(1612,1396172513696170031),(1614,421967749342159459622477478531062644752388),(1615,1612468993418608719),(1616,11806479192864682352657),(1618,1787965339506745350),(1619,3407993),(1621,22817218565),(1622,5172623582532897679578209060356134),(1623,68727597588540),(1625,131407076188294),(1627,1585320401456799761),(1628,1148553161353314526),(1630,4464548950739855573017),(1634,195719982391337),(1635,169329153187869),(1638,2213847997219260776468),(1639,9150598491985956544632),(1640,37480722203628425615786021),(1641,1121523865598214328),(1643,17614096554156082120610028742137651204),(1645,572010485298765856),(1646,20106723535092572172644965863586471958),(1647,252559717614711136174987067396),(1650,572024231006421054),(1651,572025880273862718),(1652,1540278906820018201),(1653,991314),(1654,67628085788694),(1655,1387177408263856148),(1657,1396172513494868009),(1658,1261021640901402632),(1659,169328817643540),(1660,18135842874288826065534996),(1662,1130525566757953671),(1663,1139530566855147724),(1664,154487222706229),(1666,188022998622230),(1669,69827377963102),(1671,1441221704109490201),(1672,1387137825643855877),(1673,175926223011865),(1676,1062963875161702575),(1678,9408956494009484279928),(1679,140202833731774),(1680,5839126536),(1682,1387144422915194909),(1685,14499438108649850052614),(1690,1148557009912176828),(1694,1441221704109490224),(1695,1144006668691431464),(1696,9408852908469007302810),(1700,563016478237376541),(1704,1148557009576632508),(1705,1148557008301646014),(1707,1148538315932745878),(1708,15717068780756244143063044),(1711,1639505985754783820),(1712,1139547610023649464),(1714,28320028682343656479866480340505785003864641142802),(1715,9408852905719624155286),(1716,1013431975707672733),(1717,1711436586065338413),(1720,14093884495994609451030),(1721,1261055728781828104),(1722,991340),(1723,252559716987521837668862312452),(1725,274853519207743932435632537604),(1728,77077581158981454863286429),(1732,1008926177124515936),(1733,262470492037476332790507159556),(1734,1139532215585316888),(1736,15238406781248626540566),(1737,9408979023550479835298),(1738,262463238002884740209696759812),(1740,76473561164705936614850716),(1744,549710667369995814319500083332),(1752,8302030241949530955840),(1756,15089914069593136472110),(1758,1008885487811174433),(1759,95668787273879),(1760,572023677492002845),(1761,1540282755446259737),(1762,140203236532443),(1763,572023677492002841),(1767,544988885588361264),(1768,991319),(1770,1711436585125814331),(1772,1720444884832075841),(1773,1823994134646661126),(1774,1711473419906539573),(1775,11363487112520672714772),(1776,1387144422915153940),(1777,1819512526996881452),(1778,1333091880732368901),(1781,1139532208941039644),(1783,140204511649982),(1786,25503432811),(1788,1819512527936544812),(1792,22012485711),(1796,843863),(1798,108211995432745131888222249),(1802,23891599396),(1806,79169199546392),(1807,102266461036706),(1810,9335047910077265846336),(1811,981897982155915292),(1814,1387144422915194925),(1815,93702598165043754723098630),(1819,1013431976714690720),(1820,136349911810069),(1821,139648446742549),(1822,123155772080149),(1823,14905541226988338266156),(1825,9076843046387410395302),(1826,140204511649887),(1828,9150598490336890331256),(1829,6510272577),(1830,47832312913945),(1831,1116971880478351369),(1832,8302007728900203356305),(1835,229256563531829),(1836,572024230268166191),(1837,1148524020670759033),(1839,1950115267862741039),(1842,1116971880478416921),(1845,47833118318617),(1848,1044941228771451043),(1850,88519209295897),(1851,66526963810333),(1854,9335169517714511872120),(1856,1144000075715584033),(1857,307041168638452088749129244700),(1859,15053466460350761779266),(1862,7248601108),(1863,1103503968993730758),(1865,65969227100266819955268136196873854997),(1867,463898251557543943),(1868,1148557009174118615),(1871,66524010586141),(1872,1139534415481471191),(1874,9408884439714182652111),(1875,1261025489527685125),(1876,119697677108564912152887328),(1877,1139534415682314385),(1878,108209191496115228321718279),(1879,117660630065216),(1880,68009198652320438912565405),(1888,8302034752697057943709),(1889,180326819823695),(1890,58488181990141856815126896510853546016),(1892,25301065788),(1893,22817447955),(1895,136353804714048),(1896,193520556703823),(1905,3416100),(1906,9371981886633818791961),(1909,1261029338288168967),(1911,170430946615321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755183 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1284370852508dd 0x164c32e83091046 0x9842d0841f15b2 0xb6c58b43098bfa) (w 0x984404865d08df 0x2b6418488190bfa 0x98423788088cbb 0x11be18488190bfa)) (q (w 0x25e437084650bf5 0x2b6432e857908de 0x11be2fe82610b42 0x1a042fdce011605) (w 0xbbc00e81910cce 0x2a145e484291dc6 0x2e9c237881b1cae 0x1d6c4928a4d1256))) (q (q (w 0xc2440c85af0ea6 0x20542fe82611012 0xa1c63443099016 0x2e9c21483a9003a) (w 0x14843a989251dc6 0x2c8458485af0a3e 0x107c40c89550682 0x11be40588151036)) (q (w 0x199c1d3802f0c31 0x6441cdcc1b0736 0x80c00e84151752 0x27f45848ee30842) (w 0x31ba32ec925174e 0x197421446818406 0x3b8a32ec9250bbe 0x197435ac9250392)))) (q (q (q (w 0x148c65287328cbb 0x2c245108ba88d8f 0x202c3a5818d13fa 0x24ac45a875d0d42) (w 0x1d4c4928ba70eb6 0xe6c39246cb8b5e 0x13545d4801d082a 0x27f458484290842)) (q (w 0x177c4928ba7116a 0x1b2c6ba8ee30402 0x1d6c526892b0cba 0x177c40585af0ea6) (w 0xe6e184881d08de 0x110a081c8eb0205 0x1e840b0844391d6 0x26244958c9f174e))) (q (q (w 0x1c643908655133a 0x202c40a84db0e46 0x204c268803d1012 0x1b2e1cd88190052) (w 0x1c8432a892b0885 0x25c4c244438e46 0x2ea42c483f7053a 0x2fa428e82010be6)) (q (w 0x34fc0b08b6f0886 0x15dc37087a107a6 0x202c40a84d30636 0x202423785930bbe) (w 0x20640148813007a 0x604184881d0736 0xce422e877c8887 0x314c0498db90c3a))))) (q (q (q (q (w 0x148c39887370e6a 0x121c410409384e6 0x205469f809307ee 0xf440485df1016) (w 0x117640e80291026 0x2ac0b081030849 0x26744c4892b0f42 0x11745f487190e42)) (q (w 0x1b2c221818f031a 0x2024237880b102a 0xa440984d1007a 0xc2440e839b1032) (w 0x24c21b88ea8207 0x385410084431a7e 0x1b4c45a871117d2 0x204c40481030d9e))) (q (q (w 0xe6c40c8029007a 0xc2440e846f0bbe 0x206a049c80b102a 0x214c23587a114ba) (w 0x99c22486e10936 0xe52081c0931022 0x1c0c3d0418f9d42 0x16bc3a983098d6a)) (q (w 0x40e1df81031032 0x11ac18d82bf004d 0x16bc3a98bc91036 0x24c40880291032) (w 0x3b8c0c0858c804f 0x147c492881b14c6 0x20442d787590ea6 0xfe452a43958126)))) (q (q (q (w 0x1e843c18aa302ba 0x204c1ca8819056a 0x24c4088103004e 0xb245c04027869a) (w 0x6940d389251192 0x2cc4295864d0c96 0x14640e5410382ba 0xcac063810282bb)) (q (w 0x1e0c3d08aa302ba 0x20444058815056a 0x104c5d441038126 0x24945ad842505d6) (w 0x104c6578ba882bb 0x24940ae82870842 0x57610085af0ea6 0x19b4392801d0851))) (q (q (w 0x327c0ae8ba70752 0x22d44ce8a4d1c2a 0x1d4c3a8875b124a 0x40c40c85af0eb2) (w 0x9c405881509a2 0x6c1c783a28207 0x19b436287250002 0x136c20983a90d06)) (q (w 0xf541d140018ad6 0xb4155415d874e 0x64433386190056 0x804000815d0036) (w 0x15ac20a84db09ae 0x10ac40588150ade 0x22d43ae8a65004e 0x16bc3ad8a4d0ea6)))))) (q (q (q (q (q (w 0x40c40980291032 0x69618d85f6804f 0x1d4c49280270841 0x204c01488190b5e) (w 0x395c3a940278206 0xc2401341cb8b5e 0xa440c85af0ea6 0x206a013c1031026)) (q (w 0x35a418784791a16 0xf440c826102d2 0x24c40880271012 0x2c3c1f8823e8207) (w 0xc0c37084971d82 0x20642d7875b149a 0x9c40487a1007a 0x8fe08180931022))) (q (q (w 0x135405583d30865 0x10a440d86e10a3e 0x11ac2318d751dc6 0x24943d08103047e) (w 0xf440c85af0ea6 0x202c40a80271012 0x33a2013c0931022 0x10441c487a117b6)) (q (w 0x374440c80291026 0x9e013880f0127 0x14c5ae863b00c5 0x14c462d811500b2) (w 0x37424c87a102ae 0x9c3df880b1036 0xf440480291026 0x50c1da881c80c7)))) (q (q (q (w 0x1efc031818f07c6 0x203c1338449004e 0x18e01388ab0126 0x2ea2049c0271155) (w 0x2fa426d820116ca 0x24941fb871f0e1a 0x24c21489850dea 0x107c0ad85df07d2)) (q (w 0x1efc40580631022 0x134401e8809004e 0x75201ec0291026 0x31d41fe8a1d08ce) (w 0x165c29c88230916 0x16843bb817f0876 0xf40904063893a 0x7aa013c0270f7e))) (q (q (w 0x95c013403d814a 0x119c4bb4093828a 0x51453286fa81bb 0x259c22b87810eba) (w 0x40e13980c70b4e 0xbe203cc7f700f1 0xe4422341158776 0x166c21441218b46)) (q (w 0x11ac0b48e36831f 0x16b43a98925031e 0x13aa0eacc130936 0x2842d841eb8c82) (w 0x35843d78e511262 0x304c3da80290892 0x2b3a050c1d5069a 0x52c3e9879708d6))))) (q (q (q (q (w 0x75654a8143028a 0xc8442d80ab1451 0x126c0ea889b16f2 0x75605082730266) (w 0x9c15b8d610229 0x75408ac7f70f7a 0x1ad43a941d58142 0x10046f584c8847f)) (q (w 0x115c3c98143028a 0x2ac24d81030796 0xd342ef84a900f2 0x11da050c1d50142) (w 0xeec4eb41d58fee 0x754438869d0f56 0x4cc15b810684c3 0x1d3a083c26103aa))) (q (q (w 0x29fc75581d5892e 0x5140a587d30f2e 0x41c3da80a1152a 0x12744588b7884c3) (w 0xad4130889a856b 0x1ff40508e7d0626 0x1ef45d74261820e 0x4545d742b5880a)) (q (w 0xd9c26641158142 0xad408a84670a4a 0x35840e187c1004e 0x41c13085930892) (w 0x166c67b41078142 0x149453f85f705b6 0x16b43ae86a108ce 0x307c0814115820e)))) (q (q (q (w 0x1d4c45a834d0bbe 0x40e08385ad0156 0x15cc4a38e430f5d 0x17d42ab81f317d2) (w 0x3fc080851d12e6 0x63c0b4888f062a 0x125c5d985d50626 0x40c3cf8baf08c2)) (q (w 0x1d4c45a89250142 0x45403c81070b5a 0x2b0409140a1820e 0x40e2c3857d0936) (w 0x2d7a083cad50f69 0x541de837d01be 0x40c29285810016 0x15c42fb857d0b0e))) (q (q (w 0x40e75080a109d2 0x2ebc2dd80a50125 0x126c25c8e7d1c4e 0x11ac75080a10cb2) (w 0x3682049c10308ce 0x2c00a83bd01be 0x5e414e41158022 0x9861d980bb02fa)) (q (w 0xad61f585090ac1 0x15f42f689e50879 0xa7415883690692 0x107421d84e90532) (w 0xda42a242818502 0xad62748441056a 0xc845c18e8d0f5d 0x17cc28e82b50c2e))))))) (q (q (q (q (q (q (w 0x25c04584410afa 0x13a420e8ac10502 0xffc05086590876 0x24c08a8ae10286) (w 0x22e750810308ce 0xa6414e82b10691 0x98467e83930b06 0x10ec274808b0176)) (q (w 0x24c08a846b0142 0x22e750810308ce 0x191a05dc36903e1 0x185c0ca84890a96) (w 0x2ec2b085090562 0x81421f83eb0722 0x2b840458009000a 0x13a4049811507fe))) (q (q (w 0x119c75080a10cb2 0x5142fc408b8206 0x137a05dce390127 0x147414b81810ce6) (w 0x15c42fb80970b12 0x16ec15884c30b9a 0x22c050843b09d2 0x25c0128e388207)) (q (w 0x940a58106804b 0x9c32c87b500ba 0x28408186590f2e 0x1d3c11c8082822b) (w 0x3924264849b0696 0x82c2ea85d706c6 0x13a427685710bee 0x5ac32c87fd0876)))) (q (q (q (w 0x11ac0a287d28107 0x81c01281070106 0x1ff43da805d022a 0x9c04580a10cb2) (w 0x48448640258206 0xa9c05e81a10852 0x10842b7840f0552 0x11ac01383210107)) (q (w 0x1d74532808b096e 0x40c2d68753124a 0x11443444107804a 0x6147714115811a) (w 0x379419e8337022a 0x20c20a84291c76 0x354c1b782410842 0x249445a8c1f020e))) (q (q (w 0x1d743a98a650cfe 0x9c05084e90b5a 0x130c23580250206 0x389a041c08b096e) (w 0x11840418baf1696 0x20e012846b08ce 0x135c280856b1599 0xc4c292800b032e)) (q (w 0x17dc28e85710baa 0x2494050808309d2 0x40c2d68753116a 0xe44578408b804a) (w 0x142b080df0a12 0xffc5e28543000e 0x5e424d81971c6e 0x25c280862f041e))))) (q (q (q (q (w 0x15f427485f70cb2 0x20c2b885d70b0e 0x18a404581030142 0x16b43a98925116a) (w 0x20c2fb851d004a 0x202002c0a109d2 0x5ac0c0878d00b2 0x9c2c485bb052e)) (q (w 0x31c3ee801f058a 0xa415c886b116e 0x304c03c87ed0266 0x13a421d87f7000a) (w 0x189c32640058142 0x2941628ac90b12 0xabc23940078876 0x15400387c908d6))) (q (q (w 0x1425e80c70fee 0x1e60980290f8e 0x17dc28e8eef09ad 0x23401e873f08d6) (w 0x24943ae865514ca 0x12f42d68753116a 0x1c6098133000a 0x8dc0e740078366)) (q (w 0x14740c08e1f0a0e 0x13441508be909b6 0x1fb4014805510d6 0x944258870804b) (w 0x20e43e487ab0976 0xb6c00287f70fda 0x1e003831b060e 0x1425e8a0d1825)))) (q (q (q (w 0x8fc3814007800e 0xdc1d140258ea6 0x29bc3e3402d805a 0x4cc609801f0052) (w 0x1d7200fc007004e 0x1eac2d4805d0956 0x7c00280271d5e 0x23c2003c7f7000e)) (q (w 0x1a8c37a4037866a 0xcfc467403d8852 0x27da03cc14f018e 0xcf446488f9144a) (w 0x8f424f81d28103 0x2b0c042803900e6 0x1eb43bf840b00ce 0x50c0a981510482))) (q (q (w 0x1d7436087a906ae 0x1e6c2d4875311aa 0x324434f40399a92 0x12c46488c6c80e7) (w 0x16e02d86ae8107 0xe9c1cf801906f5 0x640178d588117 0x38fa00cc3a7073e)) (q (w 0x331a017c33d084e 0x18ac3a940df8d42 0x40e67585ab0ace 0x1f9200fc5a5003d) (w 0x6cc00f88690fbe 0x8946b241078f56 0x1bd453286a111f2 0x45613986f90dde)))))) (q (q (q (q (q (w 0x1372090ca0d0f55 0x147421486f50e3e 0x71404b85f30302 0x15441485e10afa) (w 0x141c2c984d10242 0xa44358107004e 0x2ac413412185b6 0x5e402a8cd282f3)) (q (w 0x1eac08380270a0e 0xe82083c121003e 0x20e43d58229003e 0xb1c3d54121820e) (w 0x5e422585fe82f3 0x41c41c816510ea 0x33e200fc121003e 0x3b242d541078156))) (q (q (w 0x157c2978ce48243 0x6160eb802682f3 0x65621d84e90531 0x13a427683cd1271) (w 0x60414b41c58876 0x816134802683af 0x1bd2103c25906e5 0x17242e0420b9676)) (q (w 0x8a66288b88844b 0x8de49a871d09dd 0x9a11ccdd110f9 0x26744f1423d8a0e) (w 0x9663508948847f 0x16a43a981891dc5 0x3a942c28b2c84c3 0xf246c482698946)))) (q (q (q (w 0x263440684590a06 0xa0629c85e50fe2 0x16142238dbf09fd 0x2fd459688dd0686) (w 0x167c29c84a30722 0x1e3c1e587ac8533 0xa76294855f0812 0x50c0a282fb0f95)) (q (w 0x1eb402e80c717c2 0x2634014887d004e 0x396a150c7f10502 0xa646c482a1053a) (w 0x21f429c82810bca 0xa063f8898d0052 0xe0c596842d0559 0x1d7405c847914ca))) (q (q (w 0x14e43d685ad182a 0xc84014887d0b3e 0x2e6140886901b6 0x1d44088c0db0221) (w 0xf9c595819b0b5a 0x14e405c8bf508f2 0xa443e828110d2 0x183c2ec8bf5094a)) (q (w 0xa0429c859f0172 0x183c4b88a448173 0xa76458836e8533 0x30c2150c3df1589) (w 0x21aa157c455079a 0x5343cd42b58052 0x5343d642c5828e 0x54c6de42c782a6))))) (q (q (q (q (w 0x1e346e887968593 0xbee0a6879e85f3 0xc0e3e981570f69 0xc1e23585270349) (w 0x25e424b849b175d 0xef2184c31b1d56 0x39c2187c4970936 0xbec12b4313856e)) (q (w 0x48a17dc79f0fc6 0x11ac28284d3061e 0x11243e08475002e 0xbec3fe80290b3a) (w 0x1f8c3de87e50e7a 0x1834383879f0f12 0x5e2091c6e5004e 0x266437241798a3a))) (q (q (w 0x45421442fb8f3e 0x7ec46882dd0182 0x1f8c3cf81610666 0x4561398213031a) (w 0x34d42f8846d063d 0x174c56c83bd0a4a 0x1cf43c48115100a 0x70c3848a171052)) (q (w 0xa42c9859d0a0e 0xe0436f82fb0ffa 0x7bc0be81e506ea 0x215c091879f0dca) (w 0x141c18941158dca 0x1e242bf87e48247 0x1ef415c8a3a8387 0x1c0a0e1c1c30ffa)))) (q (q (q (w 0x1d6c526892b0cba 0x48c42f85ab0ea6 0x1c540e180270c7a 0x1cf41a683750c1a) (w 0x70e3728115000a 0x1cf40a7878908ad 0x1ef40e241e5800a 0x48c50b8027077a)) (q (w 0xe040f287fd0b26 0x1c1c2d08ad902fa 0x70c402879f0c1a 0x115a08ac6e5022a) (w 0x142c3ad4123829e 0x1d7432a86df06ea 0xa1c212417d8b5e 0x37e426f8d5f0f52))) (q (q (w 0x300c3438ba90e6a 0x24ac52688b511d6 0x1d4c4928ba70eb6 0x1d7435082731c5a) (w 0x5f45d741c38b5e 0x4541d983ad0772 0x55c2a7801682fb 0x1c540558c0f0286)) (q (w 0x359c0bf80bd0a82 0x33fc1bf837d093a 0x4541d983ad0772 0x5f439e80050dc6) (w 0x11ac4c841578dca 0x16b43a986d9002e 0x1437181570dd6 0x2ebc372817d0e7a)))))))) (q (q (q (q (q (q (q (w 0x4541d983ad0772 0x716506871482af 0x1ef40f2cc2b004d 0x16740e286e30e2a) (w 0xee467f81570e9e 0x4541d983ad0dca 0x71602a89d682af 0x1f9439e84491895)) (q (w 0x167438a81c5004e 0xee467f837f06fa 0x4541d983ad0dca 0x1fa0e2c1570c1a) (w 0x4c08a407f802a 0x47e2c9811e822b 0x7c20f7c1690cc1 0x167c0d641f19476))) (q (q (w 0x39e2d080e6835b 0x6920fdc5931795 0x28ec27e41a588d6 0xc3e0a68c0a85f7) (w 0xa8a189c5331cb1 0x143c48942a386ee 0x1462d08050862b 0x13ea089c0b30225)) (q (w 0x23409b42218442 0xc7e2688eac826f 0x9a12ec25d004d 0x64c013425f84be) (w 0x94e12980268327 0x9a199c503004d 0xac401342b7856e 0x9ae13580268563)))) (q (q (q (w 0x9a12ac255004d 0x15401341ab8356 0x73e0e7802680ab 0x2812013c1cd004d) (w 0x6cc0cb41cd8366 0x6ce0d982be832f 0x5f60e2817d10bd 0x5343a18cdd1a1d)) (q (w 0xd6215fc32d018e 0xafa1a4c99719ba 0x1bac2d5875d0d82 0x1cf400280630dc6) (w 0x55c1ba86df02fa 0xeb41d983b919fe 0x71442f86e5022a 0x1f940c841578e2a))) (q (q (w 0x32ac214866d0156 0x2a141d48ee30d02 0x22d44928ba71792 0x6464d9875c82fb) (w 0xbc405a86490031 0x1084542818b0112 0x24947718ba70852 0xac09b40899792)) (q (w 0x3b8c0e48a848057 0x4de65380b5924a 0x8f42e141c582ae 0xd8e33a87148393) (w 0x217c0c486f70b5d 0x1c541b187090052 0x25bc1be84f486c7 0xd9e37583810a72))))) (q (q (q (q (w 0x1145f48b0b074d 0x60437a81850e3e 0x146401e84290d9e 0x29743718205056e) (w 0x8f438a80ab02ae 0x217c1b180290e12 0x168c1b341c5838a 0x26c438a43638666)) (q (w 0xd9e42f80290e12 0x1cf4371848f0dd5 0x15453e81091316 0x71421a8157047a) (w 0x217c1b387070b3a 0xdde0a686e286d3 0xda43f2873d0cb2 0x217c1b387070e2a))) (q (q (w 0x31c38a437b838a 0x19341a78a8486fb 0xdf407788a50a56 0x1964371805d06f6) (w 0xda43f281a10e7a 0xa438483670e0e 0x71438a815710be 0xd9c5f0871486cf)) (q (w 0x30ca1b4c715018e 0xdf66b5837b9746 0x1b7c1ba83270dc5 0xdfe38a836702ae) (w 0x2141e7836500d9 0xac40b584c906e6 0x102c02281c506fe 0x17402c874704d6)))) (q (q (q (w 0x1baa036c71506d2 0x1b423c849d1a16 0x1cb2036c36702ae 0x52c00b874706ca) (w 0x1b40e28715028a 0x7040cf8210802f 0x2e4c0ae86e700ee 0x1742548bc9174e)) (q (w 0x1d4c492875d0cfe 0xdd42d6875b149a 0x1b40ab87150dbe 0x5c1b381c50562) (w 0x5e036871506ee 0x1cf421581c50fc9 0x3aa2036c715002e 0x21618f8c890c42))) (q (q (w 0x214384804f06c5 0x32ac0b08429013a 0xdd403682b10dc6 0x195436081c50dbe) (w 0x1d4c46a89250eba 0x1cf42d58751133a 0x55c38a8367002e 0xd9c0e2857a809f)) (q (w 0xd9a027c04f02ae 0x13e02787071ba2 0x9ac036c1671685 0x13fc0e68332810b) (w 0x2cb429c858509ea 0x2234014888282af 0x2b44bd8caa839b 0xac41b540ad84e6)))))) (q (q (q (q (q (w 0xd8e24388de863f 0x7ca1b4c0290f5d 0x370a1bac25f04aa 0x7521bbc8710712) (w 0x50c14141d58936 0xd474780bd02e6 0x47c4f584790082 0x8f453e8579086a)) (q (w 0xd6224859d0052 0x54008800b06cd 0x16940488ae104ce 0x112425f40418892) (w 0x47e1e385f68123 0x32720b9c2b91351 0xd6c42d4283882a 0x1d743a88a6511f2))) (q (q (w 0xb221adc5a9067e 0x34447e42c984d6 0xa4704887686cf 0xe0612981f286ff) (w 0x8e213ac2e504e9 0x4c43d4423986fe 0x30bc6fc87728263 0xbbc28a437f848e)) (q (w 0x8f4356438f85c2 0xe5611e898a8727 0x241c63f8a8d07b5 0x17242688af70c06) (w 0x20ec14088768737 0x66408f42819102 0x12846c485250ab2 0x167c3f88b2d0a72)))) (q (q (q (w 0x279208fc1ad0ba6 0x16846c941ad87c2 0x157c0c08bd8873f 0x1e3c15884090cca) (w 0x2f8404b83cb00ba 0x5140638d8908ae 0x18fc2a084a10946 0xb445b68bc50f96)) (q (w 0x1fc418582ff06ca 0x1eb42d080b910ee 0xcd40c68c9c85ff 0x1f2c18082191336) (w 0x3cc4f7809b014e 0x1a8417f8cf704e6 0x1eb42d6875d14ca 0x1fc443c884d05b6))) (q (q (w 0x86605c887710fe 0xc8455a81a90f1d 0x11143e58a6511de 0x9cc2d3875d0d42) (w 0x115a0d4c7ad018e 0x396c0a181930566 0x814158831f0526 0xa159c7ad0fe2)) (q (w 0x1ce40a18ea7172a 0xc8410f853706de 0x14bc1ee822b04f6 0x151c62c82ab055a) (w 0x16b43ae865514ca 0x8ae063821f8342 0x21340d487ad0566 0x168405c88770fe2))))) (q (q (q (q (w 0x101a0d4c87f0432 0x35442f884bb078e 0x86621d85d30a4a 0x2cb42cb8c75142d) (w 0x10ec10c8d890942 0x168456c85d30fe2 0x21da155c87f0ec2 0x2de459683210d16)) (q (w 0xace2e987610942 0x308217fc0b101a9 0xbfc3e5897905b6 0x2b6415582b31b12) (w 0x47a155c87f0ec2 0x30a4245411f8666 0x168425084651046 0x1ccc2918be88567))) (q (q (w 0x25e416d8cf7194a 0x38b41598d89077e 0x21343e5827310b2 0x1a845328ad90fe2) (w 0x26743a988b50eba 0x134441d85ad0ea2 0x1d84155811f10ee 0x1d743508cc710fe)) (q (w 0x179208fc83b0b5a 0x86425d8b8f0a82 0xbfe1cf8ad90b42 0x456004800f0229) (w 0x2e3c29281990bed 0x168429c83330bca 0xb5c1a2419995b2 0x2ac22b42d78a82)))) (q (q (q (w 0x327c6684301829e 0xd162688be91c2a 0x3a7c2fb8333151d 0xa1629287c3050a) (w 0x25e40cc82db1831 0x28dc139828508da 0x168410c85390ff6 0x1d7411f87508333)) (q (w 0xa160c98e5a847f 0x4421d0c7e50f6d 0x1a5c36341118902 0x35426f874d0d02) (w 0x1d4c53288b50312 0x12441df85a90eba 0x9cc4308bf50946 0x3562e285390bca))) (q (q (w 0x2914248844f07c9 0x14e41998be70bca 0xa521d6c5c5040a 0xa16158831f050a) (w 0x33aa0c8c1910b4d 0x390a1d9c1891246 0x29da1dac3330356 0x26743ae8a650342)) (q (w 0x5400b43b98ea2 0x119c230800b0022 0x156c3e885608777 0xed412a84f9099e) (w 0x6ae19981ab0a7a 0x844016838d168d 0x20fc2688bc9193e 0x15cc65c4255924a))))))) (q (q (q (q (q (q (w 0x2f9c5198230877b 0x8403042318a72 0x18600d83a68043 0x7120b5c16b0ce1) (w 0xefe00580150022 0x241a1e3c1691ad1 0x17946ab852f0706 0x18442ec83be8793)) (q (w 0xefe2d0849d1a3e 0xffc29f81d10ac1 0x2f446e8d66879b 0xee415683830a5e) (w 0x299424e81a10cfa 0x5a459e43cf8eba 0x1e4402c836087a7 0xdc02f43618f5e))) (q (q (w 0x44005804e806f 0x461ff800b802a 0xccc1028be7148a 0x359a00ac5391b8a) (w 0x167c0ab84ff007e 0x2cb42c2853911ba 0x14a42af403f893a 0xe44005805f880a)) (q (w 0x3c0e24157807e 0x2a0e2c0130012 0x2a5444e43db95c2 0x8e611c886887bb) (w 0xf7e43083ab0f6d 0x78619a833b03c1 0x23419580c70691 0x33f4659843c8693)))) (q (q (q (w 0x168430886130b0e 0xd165d3834487c3 0x177c0468c1f0385 0x70e2d58753116a) (w 0x70a1a2c8eb0689 0x86400541c382a6 0x168456c80e707c7 0xd121f2c5df022a)) (q (w 0x1eac435884902c2 0x113c2ef81c307ca 0x22d44928dd10b4a 0x29343a8899d0ea6) (w 0x70e2d7875b1256 0x24ac3ae865507bd 0xd1644885af0eb6 0x24943d78ba70649))) (q (q (w 0x16bc3a988d5173e 0x196c5cf808d0516 0x16bc3a988d5124a 0xc966438c8507ae) (w 0xc9200ec01d19ad 0x70e0e18345058e 0x1e92192c3f31da1 0x70c41a883f0516)) (q (w 0x37e441682228387 0xbac1af83590646 0x213443c83268647 0xf941a2c87f0f5a) (w 0x21a422787ad070e 0x16940e1883b1ba2 0xd260a683488387 0xeea1f3c3d90015))))) (q (q (q (q (w 0x2a1f5c48b0eee 0x10e415983f98a4a 0x7a43db879b0eee 0x16bc3ae86a1198e) (w 0xff62d081c50386 0xff4200c0070b89 0xeec2fb43fd8386 0x2eca203cad90a4e)) (q (w 0x150400581f305a6 0x5fc56c80dd080e 0x28343db44079aa6 0x7141fe82db080e) (w 0x7160e184010386 0x7dc65284f30d25 0xc841fec3570066 0xc8c0a18d69077e))) (q (q (w 0x27c3d7879b1932 0x9cc530878b13de 0x23544ce808d1bba 0x1ec3608a650d42) (w 0x16bc3ae87530ea2 0x238c0e1849d05d6 0xbac1fe407b838a 0x16ac3ae8a650d82)) (q (w 0x1e2c64c832b0fd6 0x374442482eb04e6 0x1d242d5875d14ca 0x1eda03dc1c500f6) (w 0x18c44881c58692 0x4542d7875d0d82 0x85a08ac07b0386 0x1764005852900d6)))) (q (q (q (w 0x347c5a886110326 0x3502035c5a1093a 0x106c23185e505ae 0x157a10bc5a1093a) (w 0x2c205852d0a7e 0x90410b8d690efe 0xd5c3cd814302a2 0x2d44190884b0f52)) (q (w 0xe210bc5a1093a 0x85c2d081e30656 0x16ac3ae86c10bbe 0x327c00e84288073) (w 0x2f245d384d11dc6 0xbbc3d88925011a 0x1ec0e187af0072 0x29343a8899d0ea6))) (q (q (w 0x7608a85ab0eb6 0xe600e8a6d0b55 0x77c029804b0235 0xc9c07883cb061e) (w 0x14fc0e9411b811a 0xc845b9811a83bf 0x1d7432a8a650d82 0x97c035411b8b56)) (q (w 0x168424e811b16a2 0x1ac3e7832680d7 0xffc0ef406b811a 0xb84035411b8016) (w 0xe416d82ef05e2 0x45403d81c3003a 0x240078016803b 0x220c1a440178026)))))) (q (q (q (q (q (w 0x70c00b801c8073 0x1b041a487aa803b 0x7443685ab0eba 0x12741f5401d9ba2) (w 0xe1c031406b8b42 0x18e2d28ecf0fc6 0x1d444ce82550ea5 0x21142d3875b149a)) (q (w 0x7441e87a500c6 0x396c1b6401d8386 0x2c4379406384ba 0x35c0d3823a80f7) (w 0x29fc0c740b1871a 0x24943db8ad90016 0x45618085a70ea6 0xf940c7c89107bd))) (q (q (w 0x1d6c32a892b022a 0x39e07385a70eba 0x39a08ac28b0f5d 0x742d2844f026e) (w 0x69c158857a834f 0x742d2844f01ce 0x6a401283e481cf 0x113c07387ad0b4e)) (q (w 0x9600e85fd0b4a 0x5a41b2806306e5 0x9741c040638562 0x39e308836f0bb6) (w 0x69e00b839f080d 0x23bc05e83c90235 0x1e6c1e383d30642 0x16843d787b704fa)))) (q (q (q (w 0x12745b681e3040a 0x39a08dc1a7002e 0x7a416d84710196 0x23544ce811b0156) (w 0x1d4453286550d42 0x16842d5875d0ea6 0x740128017093a 0x152c010802681cf)) (q (w 0x5ac1b5828501d2 0xac4031830b0326 0x2db4073801d040a 0x74012849d002e) (w 0xd346e88164802f 0x285a00bc01d002e 0x4642f5401d8b2e 0x962e985048043))) (q (q (w 0x4c004800f009d 0x3e5a587d48013 0xd22009c8790691 0x1eda013c75d0d82) (w 0x1284005404f829e 0x1e6c03d87b680c7 0xdc41298eb080f7 0xfb404a40e782d2)) (q (w 0x283c58b821b0066 0x1b0456581530656 0x2562d5875d14ca 0x2c52282c90531) (w 0x3a62e98ad90bca 0x3a443f88910129 0x13842d5875d0d82 0x5c19985390b3e))))) (q (q (q (q (w 0x17945c740958396 0x14e44228ad90332 0x5c0048095026e 0xabc5c28042812b) (w 0x9ac2b0855b0806 0x1d6c49581630f1a 0x276423c85a70356 0x18342e288690ff6)) (q (w 0x5c19985390b3e 0x3abc04a81cb0087 0x10140054095812a 0x16141188ea501d3) (w 0x4666e2849d165a 0x1c3a98e570b89 0x25400481190b56 0x46476780170666))) (q (q (w 0x242d28333012a 0x4e46424095802e 0x9a4005411b825e 0x3912097c5390bca) (w 0x24ac2f184ad0b8e 0x16ac3a9875b11aa 0xfc428e812f0b8a 0x2f9c2ad8a450282)) (q (w 0x81429c83330172 0x5404a80170012 0x2a04ac017012a 0x2b6410c81378bca) (w 0x50613f82968273 0x2244013c0270b55 0x14e409c87b7108a 0xfcc00c41638b3e)))) (q (q (q (w 0x2a1420a800105e2 0x24942df84210852 0x2341454001916a 0x16ac3a988d51bea) (w 0x10ac27080008033 0x37d43ad8a4d011a 0x4e42d5875311aa 0x4e400c859f0a72)) (q (w 0x60b1859f0a72 0x5f4526892b0bf5 0x15ec3a9875b057a 0x58c000883f0b4e) (w 0x23421580950012 0x4e41a24001802e 0x5c2cf80950a72 0x6000883b0012))) (q (q (w 0x430680431071 0x374400c87aa8087 0x8e402180010bbe 0x291409740018002) (w 0x6610285390666 0x23d2021c0170002 0xb6c4928285012e 0x147425a88d70e1a)) (q (w 0x156c0a183ad07e2 0xa4c17d816517ce 0x81429c83330172 0x41a682b10086) (w 0x5c2cf80090b4a 0x1ddc1f14001812a 0x50c09380208087 0x1d4c36088d50532))))))))) (q (q (q (q (q (q (q (q (w 0x37442d28ecf0eba 0x16ac20285590a3a 0x37bc10482d3059e 0x8c42ac83750e26) (w 0x2c2028a451466 0x46402185c5027e 0x2429c83331b8a 0x404a80170b3e)) (q (w 0x600b8001002a 0x3a9c5f0809b0b71 0x48c4cd80c71846 0x19545328273029e) (w 0x184200bc5ab0eba 0xc8405e83830fc2 0x299467989ab0cfa 0x2112021c5a10eba))) (q (q (w 0xd9c2da4095838a 0x2b2c195819d11de 0x49e1398a650d2e 0x6f419a833b0d09) (w 0x222402e89c0825f 0x2e546ed8256827f 0x5f66f2842882c7 0x64e13d84150e89)) (q (w 0x666569817d071d 0x3a4a041c8eb0105 0x266c09780ed066a 0x1fec43b412f818e) (w 0x27c28a41c390fe 0x15fc5088e2d038b 0x1d74350867f011a 0x72e13981870b56)))) (q (q (q (w 0x2de456c821900c5 0x2ef40e240638b42 0x6242bf8a110586 0x1a8433f808d0a36) (w 0x16ac3a988b50eba 0x6420e2c001030e 0x22d40e281830d02 0x60e00085ab0ea6)) (q (w 0x13dc55a82a50f31 0x1edc4228b4b001e 0x18340b2818300c6 0x1d7432a83210012) (w 0x3e19580010b56 0x249476581870055 0x1a8413982890ea6 0x2adc0e085ab0eba))) (q (q (w 0x8bc76582890a2a 0x2994046818704e6 0x24943ae86a10cfe 0x1d4c46a85df1bea) (w 0x19fc0be402b8b56 0x16ac3a989250eba 0x2d941988c8482fb 0x23419d86b10292)) (q (w 0x24ac5e481210586 0x23542ef8df50eb6 0xae01585ab0ea6 0xac09082030205) (w 0x3e007832b0002 0x70c434823f00c5 0x16ac004860d10fe 0x6a2015c8790002))))) (q (q (q (q (w 0xcac41d41038bfa 0x177c6e888690206 0x3e190800f0056 0x1d7433f813f0f6d) (w 0xdba090c0010b52 0xb6c3d7890d0346 0x20f42f383c704c6 0x26743a988d516c6)) (q (w 0x2d4400085a90ea2 0x14e429785c70012 0x18442ec800b0c26 0x37440b2849d0b42) (w 0x14e4090813f9a3e 0x5946a9849d0c26 0xc840078dd10656 0xe0c05e87ee801f))) (q (q (w 0xee42c882ad0a5e 0x1d7453285a10342 0x3c16389968243 0x2de40908bd48307) (w 0x29fc73b87cc8323 0x3520d1c889107a 0x467981a30ff6 0x1284251800b08f2)) (q (w 0x354031818e81ab 0x4004802b0322 0x24ac3ae865514ca 0x145206ac5a70eb6) (w 0x2340b8822f1d96 0x23542ef8df5124a 0x1eba0b8c5a70ea6 0x5c45fa80010fca)))) (q (q (q (w 0x17f4090828102fa 0x3542d380011ba2 0x5c2090c00f0306 0x31c3d741a3830e) (w 0x7166ac84288387 0x31c06880d70292 0x5f40de8479190a 0x2994000800f1bea)) (q (w 0x1d4c46a89250eba 0x20ea0a4c5df0b4e 0x4840d181490206 0x40c180d50bbe) (w 0x35c0e24121801e 0xc9c0be81bd01a2 0x1d4c4928a65011a 0xaac17882eb10f2))) (q (q (w 0x3c0008357069a 0xe5c2d3875d0d82 0x1d4c45a83b28293 0xee20d1c5a70002) (w 0x1edc41e8e990a5e 0x43f285fd184e 0x4e41d041c58b4e 0x240d181c50a72)) (q (w 0x7162d08dd10002 0x68c09c8bb50f6d 0x168400481c50c16 0x169c3ae86550002) (w 0xc945e48d8a8347 0x23406880d7174e 0x1d6c49581c5924a 0x1d4c46a85df1bea)))))) (q (q (q (q (q (w 0x3c0d1817d0b4e 0x37d40be81bd0002 0x48400781a30bbe 0x23543ae8a650002) (w 0x7a60a485a70ea6 0x6a410bccf30a91 0x5240f4883b0502 0x4842d3875d14ca)) (q (w 0x3c00080090bfa 0x52616e81ca8243 0x4840b28dcf10d1 0x352090cdd1001e) (w 0x3566e881650346 0x178a0d1c2730511 0x33b20e5c9b70406 0x3540be81cb038a))) (q (q (w 0x60c09081db001e 0x24ac3a988d50002 0x18a0bec5a70eb6 0xa040d48e5b19e6) (w 0x1d74532817d1076 0x7d40c181650b4e 0x400485fd0242 0xf9a090cdd1001e)) (q (w 0x12742d08777001a 0x5f617586b2801b 0x347c30885d90015 0x75a0c1c49d0b42) (w 0x5243db80b70366 0x14e459683bd0b12 0xd342d288891122 0x101c1e7849d0cfe)))) (q (q (q (w 0x1d74360835705b6 0x2400780010b52 0x35a43e640b78242 0x127430981830a72) (w 0x1ebc5b981988293 0x2a0c1c08d1106 0x17c107803f035a 0xa5c30a819703c6)) (q (w 0x16242ed81b30596 0x14e46e28b2d077a 0xbc40a48183093a 0x16941e780b702fa) (w 0x249433f8a65069a 0xb6c1ae81430ea6 0x16a43ae86c106ae 0xfe00780010242))) (q (q (w 0x21b404683270f55 0x48401f80070b8a 0x200c17f40079ba2 0xfe00481a7080e) (w 0x16a424e813f0321 0x17e0008dd102ca 0x70c0de88db0f5d 0x220c41e8e5b03ea)) (q (w 0x2c540e040b78002 0x16843d2805d14b6 0x14e43ad8a4d0cfe 0x17c05b8b2d0b0a) (w 0xf3c3ae8a650caa 0x127400780010b52 0x4846e8800702ca 0x26341a181568293))))) (q (q (q (q (w 0x14e46e281491cb6 0x299432a805f016e 0x5942d4875d079e 0x246e88121000e) (w 0x72003c00f0002 0x86409c800b0c16 0x1edc56c80630876 0x234093400f8fca)) (q (w 0x760c385ab0eba 0x3834441405f8002 0x17c05bc50d0a1e 0x1d4c45a8751133a) (w 0x17e00080070b56 0x242d08c75001e 0x3e1a68dd10002 0x224c39c86450d91))) (q (q (w 0x3e45b184d10a6e 0x3c435886d0342 0xd3412182470556 0x299404680070bfa) (w 0x26743a988b50eba 0x374400085ab0ea2 0x3a7c0fc81e0801f 0x1d7435080070a36)) (q (w 0x1eda090c0010b56 0x2dc09087e500c6 0x1c00480d50642 0x1d444ce8753116a) (w 0x3c0b280010b56 0xc8410b400f9ba2 0x21dc155802b10fe 0x1d745328009001e)))) (q (q (q (w 0x2ada007c0010b56 0x3b2c0b885150236 0x29940468187045e 0x177c6fa89250eba) (w 0x16ac3a988d5178e 0x23436180888057 0x37d46e8875b149a 0x16ac3a988d50bbe)) (q (w 0x2de04681148113 0x134444986450841 0x37d45e380b70342 0x1d74532808d000e) (w 0x1d4c46a88b5124a 0x42d58751133a 0x2e9c34340b78bbe 0x20ec1bf8bc901f2))) (q (q (w 0x21dc43481030342 0x3c2ef80b710f2 0x299404680071ba2 0x26743a989250eba) (w 0x3e00085ab0ea2 0x16d4292835317f5 0x179419084790016 0x2b643fd81391d32)) (q (w 0x2de29c859f0482 0x2dc448801d0741 0x374400780070012 0x16ac3ad892b0eba) (w 0xcbc596401d8002 0x3c00e85c50ba6 0x762d5875b1256 0x35419087fb031d))))))) (q (q (q (q (q (q (w 0x1d7432a800f003a 0x762d5875b1256 0x400e80b90555 0x8745d8401d801e) (w 0x6d42b78a79054e 0x3b8c2108a85147a 0x37d45e38089124a 0x1d6c53288d5149a)) (q (w 0x16ac015875d0ea6 0x742ef80070002 0x25a40dd815c8057 0x24941218ee3174e) (w 0x1d4c5e4875b149a 0x21e443482810b5e 0x374400e802b109a 0x138400380010bfa))) (q (q (w 0x744616400f801e 0x17c21d401d97d2 0xae007800900d6 0xf3c1bf835102c5) (w 0x222444887b70342 0x2994003808d0056 0x3c2d4875d0caa 0x307c04a402b8002)) (q (w 0x22d4015853902fe 0x16a43ae87530d82 0x3c200800f069a 0x1edc185822a8057) (w 0x168404685fd0086 0x127401f884516da 0x246e8802b02ca 0x10e000800f0b52)))) (q (q (q (w 0x78c29c8dc502ad 0x17c021888880bf 0x127401f884516da 0x4004802b02ca) (w 0x3c6e880070482 0x11a40ef800a8057 0x32b201fcb0f08fe 0x6841e78321069e)) (q (w 0x16a424e85a10f5e 0x10c0df80388087 0x16a43ae86c10056 0xe600780070002) (w 0xe44005840503a5 0x161430f823509fe 0x3714596805f0c26 0x1d4c46a80390a72))) (q (q (w 0xac12080090b52 0x3c24e85a1000e 0x102c120801c8073 0x1c12585a505f2) (w 0x42d78753116a 0x7601c800f0e92 0x2f244ab804502b9 0x841378dd500da)) (q (w 0x14e42af851d0412 0x1d6c46a8a4d003a 0x177c12085af0ea6 0x91c121834d0056) (w 0x102c6e8884910da 0x92c2d2803905f2 0x7600780070002 0x5a41888b9d079d))))) (q (q (q (q (w 0x12743d287af16da 0x1e1c1b2821e8043 0x19542d085fd06c2 0x84063808d0eba) (w 0x746e881650b5e 0x40038241001e 0x102c01f40398012 0x31c1e58b870072)) (q (w 0x1c12080090042 0x195424e85a10056 0x16bc3a988d50eba 0x374400e81650002) (w 0x10c43d74021801e 0x1d74532849d0b42 0x1d444ce8753124a 0x740b280010b5e))) (q (q (w 0x4fa01cc00f1ba2 0x59401583cf0642 0x3c2d78dd1003a 0x70c076402b8002) (w 0xe402e802b121a 0x16bc3ae86550042 0x17c5b640218002 0xe0c2ee402b893a)) (q (w 0x187c11a84ff0f4a 0x184c2c2802b00be 0x9040048539165a 0x12742d08001000e) (w 0x3c6e8801d02ca 0xf3400540018042 0x9940b3847f1ad2 0x3e02c89c8800f)))) (q (q (q (w 0x14c31286d504ed 0x303c5ef80c5017e 0x1d7435086c117da 0x7dc6fc401d8b5e) (w 0x32444758d8a8043 0x53c171809b16ca 0x195406380b10246 0x16bc3ad892b0eba)) (q (w 0x4e36080128073 0xe600b85110071 0x26c6ca800f17c1 0x235400e835f014e) (w 0x1d4c10e86c10d42 0x16ac30087a90eba 0xccc08c403f85d6 0xe7401c40438012))) (q (q (w 0x31c0a78be10966 0x1d6c4958751133a 0x53401f40398b56 0x12cc1f981ae807f) (w 0x1ae00087b880bf 0x3a0c3c5406d890e 0x1b4258408992ce 0x1b62d3875b1256)) (q (w 0x23400088950419 0x121c5b0805e812b 0x2f7c029804b012a 0x249400080ab11d6) (w 0x24ac3a888f90ea6 0x12e03685af0eb6 0x17e289850f1bb1 0x181a036c1530095)))))) (q (q (q (q (q (w 0x1ba04ac33d0d4e 0xcfc04489a10066 0x254037c3f7025a 0x2c2424384ad0672) (w 0x23e4495806d0f62 0x1d743a8875b14ca 0x234086806b0b5a 0x3a02044c04b029e)) (q (w 0x22424380b18002 0xfcc03740b78096 0x6c419c8095095a 0x23400080b716c2) (w 0x1d4447c875d14ca 0x2c42d5875b1256 0x12e025808900da 0x1af435f861b0a15))) (q (q (w 0x1be068862080db 0x2261ac87030d75 0x23cc0fd84a107f1 0x31c204ac00915b2) (w 0x47443b40b1847a 0x214c13380e8816f 0x2e6224849d098a 0x2a2205fc7bd0f69)) (q (w 0x9ac0ea80fd145a 0xf0c3cb8eab02ce 0x1932068c7b50156 0x1ed405f80d11322) (w 0x3a8425f800a81a3 0xadc2e140d587b2 0x13c1ee40e9847a 0x31c14d404f8f6e)))) (q (q (q (w 0x3e613981a100ba 0x233c172833b12ad 0x31c1d48ae5199a 0x2b9417a8ccc8207) (w 0x40e06383a90206 0xbcc46482830c61 0x192c056833b066a 0x31c63e88cf020e)) (q (w 0x28c0ac885d111a 0x21f444382730fa6 0x1e443e40ad8f6a 0x226c3da87d30146) (w 0x2df2056c0ad0032 0x1e4467889b0642 0x2ac53f80c7029e 0x1e63da887d015a))) (q (q (w 0x1e5c72783fb1549 0xb9417a8684820f 0x1f409d84ae822b 0x1e5c0a78e4f07f6) (w 0x2ad430e868f049a 0xc8419d86430e2e 0xb9417a86510caa 0x333407588cf05b6)) (q (w 0x31c0a7834d111a 0x2b443e87b50156 0x2eea03cc0791132 0x12c4044889b08f2) (w 0xba44e281611462 0x210c3e98a5d1132 0x1f643e87b500f2 0x14944bc84090b6d))))) (q (q (q (q (w 0x2b642e982b30e9e 0x226454e889b0b42 0x5840558a5d020e 0x1f4004887d1086) (w 0x1ed43de87b500f2 0x1e5c7278cf480f3 0x2260558a9880fb 0xdb45c383211199)) (q (w 0x1ed45798273018e 0x2b416d8b5a815b 0x1f4c5c381690c9a 0x1444c88e3018e) (w 0x22c2056c7b50156 0x240f941078012 0x46e004831c8233 0xb42090c00908f5))) (q (q (w 0x2425d41238012 0x4ee00483c0824f 0x2be209fc0090525 0x246c041498012) (w 0x56600486f082af 0x15520b1c0090631 0x245b641718012 0x5fe00485d082fb)) (q (w 0xa72011c0090045 0x2410c41838012 0x39e00480e6830f 0x8c20c7c00907a5) (w 0x240b541918012 0x4e6004813882d7 0xaa031c00900c5 0x1434d40098012)))) (q (q (q (w 0xae13980791086 0x23c68886210229 0x1954350808116e6 0x10a437c86ef14ca) (w 0x1724055862d04e6 0x23e190885d111a 0x19c07680450109 0x60c044807d018e)) (q (w 0xb6c1b7808f1136 0xac0b480ab0c5a 0x81403c80051132 0x210a015c7b51086) (w 0xae0158079015a 0x1be203eca5d1131 0x1f4c3da899301be 0x342047c02b0113))) (q (q (w 0x23c015807908d6 0xae3da802b00fa 0x3b0a03cc825198d 0x121c66d407d87e6) (w 0x1aea056c153011f 0x54c19583591cae 0x35c03740d185d6 0x2dcc3d18c9c80df)) (q (w 0x37e1398a650d42 0x327208ac5950851 0x9cc0c986e904ea 0x60e4ce80ab0b92) (w 0xa41b48a9d1115 0x36642018e248327 0x17dc1358a690ac6 0x2fa416d87870a3a)))))))) (q (q (q (q (q (w 0x1b4c38f88bd148e 0x10a437c86f50d42 0x7942c987a50156 0x13c254823d0b3a) (w 0x2d4503404f8326 0x2d434a87b8816b 0x2c2027c02b009e 0x167421581e502ea)) (q (w 0x1a840c681828327 0x44c07b8a650307 0x2ac37c86ef0dea 0x220443c811509a2) (w 0x3a422487ad10ee 0x66604682730052 0x1be437781830de9 0x146421482130d4a))) (q (q (w 0x211c26880ab0226 0x6643d2883d107e 0x1f140148273011a 0x13e015804f0326) (w 0x612089c69506d1 0x103201dc1cf0076 0x158c045853f1d0e 0x1dfc10783fb0ab6)) (q (w 0xdac3968ba7020e 0x1ec40ab898900fa 0x166c04f87210d9e 0xf426d8ee30156) (w 0x44c268803b0302 0x8142548029011a 0x262c2ba859d0c7e 0x1e9201ec23d056e)))) (q (q (q (w 0xea01ec03d0d2a 0x18fc08a84d10416 0x262c224857510ee 0xa415b820501d2) (w 0x2d9a01dc23d0b3a 0xec0ba883b00a2 0x10ac11e804f007a 0xda201dc02b0052)) (q (w 0xac01d899f0f7a 0xf605580e28077 0x2d7437c8e5f0d09 0xb740f6842918b6) (w 0xf413980ab05ce 0x2341b1888b112a 0x37a01ec1610052 0x29944ce86e9031a))) (q (q (w 0x1bbc37a83b701ee 0x1654139832d0df2 0x213443c811509a2 0x2c4224888110ee) (w 0x1f12027c03d0052 0xf601e804f14ba 0x288c3b188f90069 0x11240e3805705d6)) (q (w 0xf43dc80ad0f5a 0x1ef401ac59d047a 0x1e6a01ec02b0076 0xf6a027c59b1bbe) (w 0x99c027829102ce 0x1dfc05687ad0892 0x1c8c33f86a1192e 0x1ebc3dc8189198a))))) (q (q (q (w 0xac0148035007a 0x283401d40358076 0x13e06887b6807b 0x36342cd80790f35) (w 0x13e0278ad9012a 0x19e43cd81670efd 0x50c0c482eb051e 0x10411e87b70642)) (q (w 0x12741cc800d0062 0xf402787ad0892 0x36015803b006a 0x32da015c0a30251) (w 0x63a018c15f1146 0x18dc1bb403595fe 0x21c424087b5110e 0x30c66f403b801a))) (q (q (w 0x53c06488cf06f2 0x24ac257403d8902 0x34ac3378e2f0d56 0x2f9c1f881ed007a) (w 0x9cc35b80cd1136 0x1ed40a780c910ba 0x1fdc44c84e10902 0x210c102800d10e2)) (q (w 0xda01dc03b0666 0x193432589751192 0x1fdc44c803b1576 0x1ed40a780c9111a) (w 0xaa01bc00d10e2 0xe2416a402b85ee 0xee3da800d10e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,1769950938648330244),(2,16980385985),(3,5172628536712198169291481456713769),(4,9408879932815282020528),(5,14631420108),(6,14429388853),(7,163422896224259110650868023305),(8,123709689569484),(9,15975889240675899154457),(10,1148544913673560104),(11,36573769616019020579143705),(12,1148544913002471464),(14,2454434025279854961002930810069012),(15,139104932773974),(16,14905446628856175140901),(17,1148554807130456116),(18,1148557008301170740),(19,66527567552537),(20,2040039),(21,562979092425809942),(22,22012026887),(23,122106193817088749860282421),(24,436900842579345425),(25,170428463489031),(26,574474001996470880395448418461),(27,1116958684795633717),(28,36573585135067484601516057),(29,1116958685198196768),(31,309521583738395428196832313369),(32,1121520017173307552),(33,1148544913673740328),(36,69823015329817),(37,8120967221),(42,136901613223976),(43,138555177050236),(45,2398355975301677449233),(47,210015244607553),(48,180325275967493),(49,1148557007630352436),(50,562985690569449504),(53,8456708120),(54,1445713761012301849),(55,218257487486980),(57,14943448025054197596192),(61,1134992876124938264),(62,180326819962959),(63,119860929085644),(64,1860056473280094255),(65,871541827770093120966097207328),(66,8301741978034784763944),(67,15717068780757343856017412),(68,1116978477548445749),(70,67),(71,69825498456096),(72,1121520017039089871),(73,69820934725652),(76,170432825540633),(80,139103321989173),(90,69827377766453),(91,1139537160098857056),(92,1148554809278431447),(93,9150287691928849063961),(95,136347495342121),(101,170437120532505),(105,1788117074863382532),(106,9335065933273747882199),(108,1333091880732508165),(110,139103322087612),(112,8523816985),(114,170432825565209),(115,8301904132363334688808),(116,136903694753832),(120,153935990169608),(121,1387177408263856153),(124,463899901428965396),(125,47525620721578902731620965680362438670),(126,7563957791726800871560),(127,8302034753246813757597),(129,20771337592410081520240224394729955334),(131,140200686117036),(132,1121531562716307508),(133,1441187619047546897),(136,227055661408294),(139,1076465322825851001),(140,12483674284),(141,139100905914525),(142,1139537164662710374),(143,77077286006536938063659061),(144,103915527053364),(145,106115557081140),(147,139100905914420),(150,572025880273756226),(151,51513264173817750102818541214703353860),(152,4464539943540600832023),(153,139104865665144),(155,1148548761293275340),(156,9408979023553499947060),(157,1139548157161881652),(158,309517050156031021034179395609),(159,1148524020200898612),(160,9002857887516893413428),(164,8301904129064263073949),(172,1139544860908699805),(174,22012354568),(177,139102986289204),(178,140202094542912),(181,9408852893623250985012),(184,1148553160547639473),(185,9408961008054002262068),(187,8523259929),(188,62870636445898893853302846),(189,2398355973651537510408),(190,1148539965200146604),(191,1139516820946157620),(195,1148557009710850100),(200,1148555909259911376),(202,9334921797192131969076),(203,94569074032681),(209,1387177408263987241),(210,1139540463197593652),(213,135255433797672),(217,136352328261673),(219,69827377766425),(220,9187442366310171090969),(222,93695662009124756369096708),(228,136903694680104),(230,8053940326),(231,8560118009300832780328),(232,136355080093737),(234,9150598493086072537208),(243,17047216301),(245,886432171481282662989432143895),(247,9187491964739139117108),(248,1139516820946296884),(254,4686036011203214983233),(258,12953460776),(259,869298094524981408),(260,16913375373),(264,12544263394569050333190),(266,1878070871991271469),(272,14094924830806597050415),(273,51509735027119074660960467526392889348),(274,69827377766429),(276,1400676115538296873),(281,262474420603587145679784583189),(283,231459815620660),(284,15034138720),(286,16712015912),(290,4612235493319075242016),(296,572010485298741280),(300,238047824478228),(302,106114751766568),(304,8120606761),(307,136904298946775),(309,11879456808),(314,1387177408666705940),(319,12550823988),(326,11363433067675876794373),(328,1013428677172764817),(330,846777896022474804),(331,9002857885867223318580),(333,1844845557902167146504),(335,3911083585281550499844),(336,4095636603756207259692),(337,30830781591473527273463814),(344,106115287646248),(346,136903559790678),(347,136902151184424),(348,136902151184436),(349,136352328261685),(351,96718751587158889660424217),(352,869298642468413465),(354,10469515297),(355,15032918049),(357,9002857885867223064628),(358,1878070867628875802),(369,1261037034399776773),(382,307041168527758110209454997532),(385,1116978477548445729),(386,103916399468596),(387,1139534412393979956),(388,76472860093818705877041176),(389,106115557072948),(390,69827377504285),(391,175926222913561),(393,69827176489007),(394,33551455035463848864268334),(395,631424381738367772259096199288),(397,139100905775156),(399,7121298999746991915048),(403,4612231012260845723673),(404,1441187618040913952),(409,15638257704),(412,210015244501051),(416,69827377963116),(419,17047224511),(420,1441218408326111257),(426,96716463925149484414402589),(429,69827109437465),(433,69825498456089),(434,106115556941876),(436,16710942744),(445,7748194942241065057763209997778960),(446,520014597561169297225731320656811996282896),(457,1139547611432681512),(458,1148554810553204776),(461,520010942184180883871266988864324699111468),(466,105562780213273),(468,15053020595190753755202),(469,12987768894067814449177),(471,68725986926624),(472,572017632728301609),(474,1108012517094187048),(477,1139534415615680718),(482,1932103619139182604),(488,1387141674136117293),(493,8302016736649750872224),(496,9408875427566454497470),(500,56631359037472),(512,15101247612),(523,188022595969049),(524,1540282755445891091),(531,572025880273395757),(535,886467838261088853576098045990),(538,16712114228),(541,16980549684),(553,15385134048311459332122),(557,134698496884788),(559,14362001449),(568,153942432620564),(577,869295894763405364),(583,69827377766465),(595,1396185707835727894),(611,229260792365108),(617,139101979516980),(620,7748194943147648823083879971110956),(628,139101174472756),(632,4685896368825353682976),(642,1139548159778988084),(651,124833028320445410897633318),(664,35736074264584),(666,1648378493358686254),(667,1648386740299874350),(680,1788115973472428038),(701,101163459354676),(709,1148554809747972148),(714,123151745196053),(715,9408979010356273111092),(717,10469416981),(729,4464548950739721256985),(750,66525151436825),(763,139104060407996),(774,1015895),(777,140203706269886),(785,227053312294950),(786,1823994134176776196),(792,369312763308326932),(793,1769972931565568044),(794,170432825442329),(796,1585320400517603353),(807,4685765755087962161160),(809,3514649),(810,3547417),(812,1121520016703365172),(815,1044962121103302832),(817,3514655),(820,3252517),(829,229260523446324),(831,3547433),(834,1783483730447679532),(838,193522570108957),(844,486445387826438185),(846,1121513967912951894),(848,3547445),(852,69827109331009),(864,3547457),(873,3481929),(874,14905446628856040955950),(878,14610298737421724516418),(883,262472305868950137102397882384),(905,138554371711148),(909,68010047283624716532949016),(911,3481957),(914,13135396885451952685060),(916,3137895),(918,869298094524833937),(938,69827109330969),(948,25569362023),(965,66524480446484),(979,1261043631469527057),(985,262474118076930293647676858374),(989,841831266126312759962680803372),(990,3557105689),(994,138555176222816),(1010,436896446344929305),(1011,1007724),(1012,1139547607807819828),(1017,572024229797994543),(1020,53332622835748),(1049,1265580219130290208),(1051,562985691508899862),(1061,66524816048157),(1066,314468809833471633322033012780),(1069,170428463464473),(1075,66526292484149),(1079,1333101226849804296),(1085,1697926886896181301),(1090,1261021641035636744),(1097,195719646748677),(1103,56627600588808),(1104,180326819233799),(1107,1720444885033271358),(1113,1720444882952806462),(1114,3416421),(1116,436896997308571656),(1120,3383639),(1124,3383607),(1130,3416445),(1133,1261030437330010117),(1134,140203706269907),(1136,423386197285666841),(1139,631424381738367772256143384696),(1140,1720545490481430550),(1141,193520556679200),(1148,3383679),(1149,572025876515127325),(1151,2398355975300804952081),(1153,2924897),(1163,391858252255797256),(1165,47831507476500),(1167,47831507509273),(1168,31133455808773400576704534),(1170,3416405),(1171,2891867),(1173,3514721),(1174,2892097),(1181,1720444884831944769),(1188,169328347742228),(1195,262470492037476332793191841836),(1196,1121530462735098040),(1209,139103456428220),(1212,139101979771037),(1220,3514709),(1225,22817251353),(1230,3383655),(1240,6912925721),(1242,373821311207809031),(1251,193520556818497),(1254,1441221704109391904),(1255,1071986468787331217),(1256,3449161),(1257,436900846270414856),(1261,8539156906375245376196367035342870),(1263,572008833883791398),(1264,463918593730748438),(1271,169328817643556),(1272,571978045544669192),(1275,170428463489062),(1278,3416172),(1285,3514711),(1286,4362510361),(1287,175928370536496),(1289,1396185707835727910),(1290,22817824788),(1291,76473634987712128990503090),(1302,136347495440417),(1303,4612235510912603635741),(1308,4686035992508765798425),(1310,180326416850961),(1311,69824827408437),(1315,180326416719889),(1318,3514697),(1319,571992889354297352),(1323,1135037963551768748),(1330,3547447),(1335,56630687637529),(1342,1121530463204942039),(1363,1396172513494769689),(1366,119996218070688392208859140),(1367,19647332181193240051105812),(1368,170428664692761),(1370,869299194304897169),(1374,572025876515356704),(1379,1040471),(1380,10330469431197724491796),(1386,17593863929864),(1388,140204712845519),(1391,144128933447761928),(1392,1013428677844263072),(1410,360305564053585928),(1412,193522570109007),(1424,69827377963068),(1425,572025880273731646),(1429,9408911461310067622054),(1430,140204511650014),(1432,1261043631469543441),(1435,85768417058849),(1439,6308945942),(1445,8120410137),(1447,2924825),(1449,11438129878859730870294),(1454,1787965337627713540),(1457,196819964190761),(1458,193520556793888),(1460,1720545490481430553),(1465,170428463259667),(1469,1842126183651868697),(1471,7121271971546185244697),(1473,34087008149524),(1481,180325276000281),(1485,292754868647698440),(1489,1720444884831576111),(1491,2785371),(1493,37480722203630075017445425),(1494,1720545490481061935),(1495,119860593524760),(1499,4685936888025981329416),(1504,170427591024662),(1508,27985420365),(1513,196819493986351),(1524,23891640423),(1532,196819493773319),(1536,1441220604597854240),(1537,1585447395251576864),(1539,1333091880732401669),(1544,544961945942671368),(1549,27985059917),(1551,2916459),(1553,170427658059801),(1554,1860038328989499417),(1555,869264005636980760),(1561,32038674262801896899411984),(1564,19647332235236435579551764),(1566,3416146),(1569,21542969404),(1576,2941239),(1583,14462706768234515324934),(1594,1884387),(1595,175926222905361),(1604,13209309965286008807456),(1605,195721459155021),(1606,170428664791065),(1607,170429872873497),(1612,1396172513696170031),(1615,1612468993418608719),(1616,11806479192864682352657),(1618,1787965339506745350),(1630,4464548950739855573017),(1639,9150598491985956544632),(1641,1121523865598214328),(1651,572025880273862718),(1654,67628085788694),(1655,1387177408263856148),(1659,169328817643540),(1664,154487222706229),(1666,188022998622230),(1669,69827377963102),(1673,175926223011865),(1676,1062963875161702575),(1678,9408956494009484279928),(1680,5839126536),(1682,1387144422915194909),(1694,1441221704109490224),(1712,1139547610023649464),(1717,1711436586065338413),(1720,14093884495994609451030),(1721,1261055728781828104),(1722,991340),(1723,252559716987521837668862312452),(1725,274853519207743932435632537604),(1736,15238406781248626540566),(1752,8302030241949530955840),(1760,572023677492002845),(1762,140203236532443),(1763,572023677492002841),(1768,991319),(1772,1720444884832075841),(1776,1387144422915153940),(1777,1819512526996881452),(1788,1819512527936544812),(1796,843863),(1802,23891599396),(1806,79169199546392),(1820,136349911810069),(1822,123155772080149),(1829,6510272577),(1830,47832312913945),(1831,1116971880478351369),(1842,1116971880478416921),(1845,47833118318617),(1850,88519209295897),(1867,463898251557543943),(1872,1139534415481471191),(1876,119697677108564912152887328),(1877,1139534415682314385),(1890,58488181990141856815126896510853546016),(1905,3416100),(1906,9371981886633818791961),(1909,1261029338288168967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755183 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x102c2268291062d 0x5a401d814b0f2e 0x28fc44d802b0fa6 0x1444c87b50192) (w 0xe24421803710fa 0xee443800d10e2 0x14d40ee822d01f5 0x182406986570e76)) (q (w 0x1df417184170832 0x299432586631416 0x3941c28c250d56 0x32451f802b067e) (w 0x5444d84930b92 0x34438803b09c2 0x21f400288990f6a 0x5605f8843006e))) (q (q (w 0x34438848111c1 0x1ed400a887d02c2 0x3409988988057 0xee0448014806f) (w 0x543da8d011ae5 0x132a01ec00d10e2 0x28e4438404f889a 0xdc17587b5001a)) (q (w 0x34740274015802a 0x226c01d816701fa 0x174205826b002a 0xac01e80451c9e) (w 0x215200ac7b5001a 0x974083402b87ee 0x22640028842806f 0xf600f88728077)))) (q (q (q (w 0x13e00a800d0371 0x340b2804910e9 0xb6c73a83728093 0x1a740b288750092) (w 0x540068839040a 0x3a2024c04f141a 0xadc5bf404f8896 0x1460248015040a)) (q (w 0xa441e89b10091 0x1247358051002a 0x144726804880a3 0x1460a287c28093) (w 0x1ebc03cce090f55 0x12400a8029001a 0x20fa00ac04b001b 0x22544488dd9000a))) (q (q (w 0x4ba024c5130a1e 0x1a8432a8a650346 0x22e110801c8113 0x220204ac0050f6d) (w 0x2340068001002e 0x2841a48846802f 0x1b040068001113a 0x1d740bb80170147)) (q (w 0x225200bc00d0b5e 0x5c287800106b6 0xd200bc7bd001a 0x229a01ac561022e) (w 0x211a056cce70542 0x3bac08140b18002 0x53c23e848511d6 0x444a8c230072))))) (q (q (q (q (w 0x19545328273011a 0x16ac3ae875b1256 0x32c1b74039801a 0x22040b482c1017f) (w 0x1a8407987d70072 0x8142d5875d14ca 0xe600680010162 0x1a84139828d0111)) (q (w 0x219402e85a90eba 0x5c00088950072 0x220201cc00d02ee 0x225419340898002) (w 0xe4006800110ca 0x4200bc177002e 0xb6c05f4011880a 0x19545328cf708e2))) (q (q (w 0x8142d3875d0d42 0x5dc055800d0162 0x5340458dc68073 0x169c3a888f9133a) (w 0x1d4447c805f001a 0x5c01c800d0b4e 0x72045c0ab011a 0x1d444ce86c11912)) (q (w 0x7600685a70eba 0x2c6006811f1101 0xe400b814d0039 0x2fe0008894803b) (w 0x76006808b003a 0x32f2061c00110c9 0x1b544f785b30042 0x2c40b08e970c4a)))) (q (q (q (w 0x299413980a31932 0xd342d3875d0d42 0x29c00680c3017e 0x30c00e803f0136) (w 0x5c01c808b017e 0x3e400b401d801a 0x2b200bc0ab003a 0x2040b4836f0642)) (q (w 0x28413a85c900f6 0x81402587ad012a 0x1d74350878b05b6 0x1ee42d4875111f2) (w 0x3400b87a50002 0x1d740ff8258803b 0x7400685a90f16 0x9ac70e835c803b))) (q (q (w 0x6043d981cf175a 0xaec01982dd0336 0xcb43c58a131292 0x1ebc19987b10b4a) (w 0x1a8453286c1069a 0x16a43a888f90eba 0x3400b80010f72 0x1a846f04021803a)) (q (w 0x7401085ab0eba 0x543d6401d801a 0x8600b8015812a 0x27da01cc047074d) (w 0xe46bb8625005e 0xd41f8840b0efe 0x166c2ca809f0166 0x842e480810096)))))) (q (q (q (q (q (w 0x7419987b1011a 0x1d745328751040a 0x1ee42d4875b149a 0x5c3d787a50002) (w 0x4c449d4021801a 0x1d74532832d094e 0x342d4875111f2 0x137c2b28287005f)) (q (w 0x46c2fb851d09ae 0x166c2ca846b0356 0x743d785a30096 0x1ee42d48753116a) (w 0x8400b87ab0002 0x21ec3db401d801a 0x43dc85a9003a 0x760068021002e))) (q (q (w 0xd617383d11a79 0x8201cc2eb1641 0x76006801d10ce 0x5600b80150f49) (w 0x5c00080b50f71 0xcc2a84021801a 0xb6c0b4836f0642 0x33bc67b86850f36)) (q (w 0x1fcc3d8808d04ea 0x5c00087b90b92 0x24943ae86a114ca 0xce00685a90ea6) (w 0x2cc6528bf90445 0x1ec40468685013e 0x43dc85c90fe6 0x26743ae8a65002e)))) (q (q (q (w 0xfe00685a90ea2 0xb9416681350551 0xcc01f83370672 0x43dc80210f5a) (w 0x5400b87a5040a 0x1d4c3ae8a6504e6 0x742d4875111f2 0x159c61e4021801a)) (q (w 0x14742fb82db005e 0x1eb43cd846b17d2 0x1ee4139804b1a4a 0x1d7435080170002) (w 0x842d48753116a 0x5c3db800d003a 0x43dc80210072 0x3200ec017001a))) (q (q (w 0x43dc8015084e 0x5600e8017001a 0x1b0400e86a10069 0x1ee400a85a90eba) (w 0x98400b800d0002 0x2dc3e6400d801a 0x12443c40159112 0x7628f8be8802f)) (q (w 0x21d2010c4010471 0x134450402f8002 0xd646485168067 0xab4154819d1bc5) (w 0xfe05f83488073 0xfc046805f057d 0x1d4447c875d0d82 0x11e006816a807f))))) (q (q (q (q (w 0x27842b6856f1241 0x3642024c3890342 0x15a4311404b9192 0xbc451783590d72) (w 0x22541a4404d82b6 0x23245e0895680bf 0xd7432588331802 0xcac1d5806d16ca)) (q (w 0x12c431c83d7018e 0x50203dc16111d6 0x334a040c00d060a 0x3415c81090b3a) (w 0xf6306803c8117 0xa5a04dc06d1a25 0x3415c409f801a 0x28e006830a8143))) (q (q (w 0x10d2053c00d0529 0x3421d40ab801a 0x2c6006827e815b 0xc6a059c00d09d1) (w 0x3422d40b5801a 0x30e0068120816f 0x120a064c00d0245 0x3409340cb801a)) (q (w 0x34600684c6819b 0x134a069c00d0275 0x3417e40df801a 0x39600687e481c7) (w 0xb2a074c00d027d 0x342bd40f3801a 0x3e600687e881ef 0x21a07dc00d0b15)))) (q (q (q (w 0x346134087801a 0x41e00685048207 0x58a084c00d0b2d 0x3432c4113801a) (w 0x45e0068724822b 0x5fa08dc00d03dd 0x340f8411f801a 0x48e006867a8243)) (q (w 0xd92011c00d0045 0x3402a4127801a 0x4a6006823680ab 0x652097c00d0561) (w 0x340d24131801a 0x4d600683068267 0x5ca09dc00d0611 0x340c3413f801a))) (q (q (w 0x55e006831e8283 0x4e2031c00d00c5 0x340124139801a 0x960a8805a801b) (w 0x6f201ac1a10069 0x234193405b80de 0x1741638b9a82a3 0x8cc527415b8342)) (q (w 0x3004177809d001e 0x53455e8b83061e 0x20cc119400f865a 0x28b45c180f11802) (w 0x8cc318415f911a 0xcac063817a82c7 0x35ea0b5c05d0342 0x2dcc0cf819d092a))))))) (q (q (q (q (q (q (w 0x18d45b488db1ae2 0x195453280c7067e 0x16ac3a888f90eba 0x2ee05d87d282e7) (w 0xd20baca6f10e1 0x21c21141778706 0x5ee086856719da 0x22620bfc0551ac1)) (q (w 0x3d422941838f8a 0x3d62e7848d0826 0x12a060c0c11109 0x4543d2404b83d6) (w 0x267402541858f6a 0x61e15a88708097 0x21c2044c08910f9 0xdc1b9402f805e))) (q (q (w 0xde093816901ce 0x39e195814706b9 0x65a0a3c06b0f69 0x3943d2418981e6) (w 0x63e35487ac831b 0x20605881890101 0x16ac3ae86a90025 0x80c34c4013831e)) (q (w 0x123c4ef80e3048e 0xec40d0853309e2 0x1eda058c487065a 0x121c12840e3891e) (w 0x63e00987b48313 0x4c0c7836310f9 0x80401588b28027 0x10842568b091dc6)))) (q (q (q (w 0x20ec41f8ba71aea 0x1d4447c8753124a 0x121c2d4875b1256 0x4c421883b011a) (w 0x2cc10281568027 0x4c604b81308057 0x3420c7c53b03a1 0x4b43a987b70166)) (q (w 0x4c046812f0b5a 0xa8c212412d8eaa 0x2f2410a89568327 0x216c13c856d0ea6) (w 0x89c5b4848d092a 0x1d4447c80c71ae2 0x1d745328635067e 0x4c421141958b56))) (q (q (w 0x9c42b7819510fe 0x21e4426833f10b6 0x1d4c492875d14ca 0x4b409787ad0b56) (w 0x224c0bd412d8026 0x23a430280d70aca 0x1d745328487067e 0x23e43a988b5124a)) (q (w 0x35e07285a90ea2 0x24ac06b868d0f35 0x35e07285a90eb6 0x213419f8aa702e5) (w 0x16a43ae8a650f5a 0x5ce50a88928263 0x35e09680d70261 0x226443e81b70f69))))) (q (q (q (q (w 0x322c48188ea825b 0x4b606b812c8263 0x47c19081430311 0x35c097887d0056) (w 0x1ed4072812d0026 0x1e92009c0d710fa 0xcfc128402b81c6 0xae243802b029e)) (q (w 0x8f402a859d0b79 0x1e9a06bc0130156 0x2dcc1bd8aad0152 0x1a943268775139a) (w 0xbbc06886850d76 0x172455e82db05c2 0x213418982c7065a 0x1543d685c910f2))) (q (q (w 0x1f14009802910ee 0xae009802b1076 0xac00f859d0725 0x4c027801300aa) (w 0x8a4156402b81ae 0x110421e80bd0706 0xb1c058404f8342 0xa43d7810d0f62)) (q (w 0x634009802b01ca 0x2cdc04740b18056 0x23e01580b1031a 0x1dfc51e80d10d9d) (w 0x2c609380a10e5a 0x2bc14f40bd81ca 0x1c844c484210852 0xfdc2af851d17d2)))) (q (q (q (w 0x14bc24384af07e2 0x1c9c03e803316c6 0x3440a1870f0d9e 0x2cc08f81210252) (w 0x1e6c3d882250f6e 0x2f405080290f5e 0x394009802b011e 0x56c43b408f8056)) (q (w 0x1eb400980290167 0x2f6015808f1076 0x1cb43c7814b176d 0x1740148877024e) (w 0x2f405087ad0056 0x1eb2009c08f0026 0x4c71e87cb0126 0x722009cac7011e))) (q (q (w 0x2fa408e402b80aa 0x25cc2be851d076a 0x2d408381330226 0x3a841ed408f88d6) (w 0x45c5d58060817b 0x13445f48c9f1c2a 0xeec260865e80c3 0x168c19981ab0226)) (q (w 0x5b405e80610f5e 0x19a4348824f00ea 0xb7c06e86850c66 0x9045d682db05da) (w 0x23407a80e71096 0x1d7453286c1069a 0x29343a888f9133a 0x22d4047879b0eb6)))))) (q (q (q (q (q (w 0x4c3db85a90ea6 0x16a43a888f9002e 0x18600984a90bfa 0xb7c121805b0d09) (w 0xcb44258dc105da 0x23e2d4875d14ca 0x62c26f856502f1 0x370404782411126)) (q (w 0x1dfc09d840b0f36 0x1b04196808d0216 0x16a43a988b50eba 0x1d4447c80170026) (w 0x1edc2fe80610b52 0x5e00984a90042 0x5c3d8808d03f9 0x17bc1ff8d18802f))) (q (q (w 0x178a010c0cd0776 0x24400540618ed2 0x23e133846b01be 0x14bc304872916c5) (w 0x5b42e3825b0abe 0x101429284cd0be2 0x2440898479175e 0xac13380ab01aa)) (q (w 0x23c01487af0892 0x5dc1f740918026 0x34c5f480710e32 0x1c62f982d90a3a) (w 0x86066825b0041 0x842f9854d00e1 0x161c2c7841d020a 0x126c570804f02da)))) (q (q (q (w 0xd1c04883bb07fe 0xac133859d0bfa 0x1ebc268844914fa 0x4c04780ab0052) (w 0x59c570871a8043 0xc343cd40718816 0x15c012877f00e2 0x1ebc0d0832d0042)) (q (w 0x1ed401484490056 0x4c1a680170f56 0xe8c00d84da802f 0xa9c15484e300de) (w 0x8541cd86dd04f2 0x125467384d1003a 0x299419f8b23091a 0x26743a988b50eba))) (q (q (w 0x1d6c526875111f2 0x79c0ab401b8b52 0x6c3d7401d8146 0x339c2978a570666) (w 0x2542ef87b1011a 0x4c102801d067e 0x36402d401d8bfa 0x1b740ec819d1746)) (q (w 0xd02010c33f062a 0x6c01040258a3e 0x342c6738495091a 0x17243d8808d067e) (w 0x23e43ae867f14ca 0x7401285a90ea2 0x5c00987a5012a 0x4c00b87ab030a))))) (q (q (q (q (w 0x52200dc0e1002f 0x4bc0b48127040e 0x2d3c598401d840a 0x3aac443879717d2) (w 0x15f428e81d5076a 0x4cc4bc815912e6 0x2dc23580b5020e 0x86254818302fe)) (q (w 0x24944648c8f0849 0x38e4564864d0c96 0x5fc06380210fa6 0x27a010c4a90306) (w 0x16240d980f3032e 0x2d409a8107011e 0x2edc00a4025800a 0x12a43e9802900ba))) (q (q (w 0x91c1aa40158026 0x1afc0b98c1f037a 0x194c49288b51192 0x294564864d0c96) (w 0x940a680c7002a 0x12a40c1832d0042 0x6c00b8013016e 0x5407c8842802b)) (q (w 0x12a400d8183000a 0x7c43840158026 0x4c2548183002a 0x147c26c40158036) (w 0x299446a877d0bc6 0x2342e48aa70d4a 0x276c35e401f865a 0xc4c030800f0a42)))) (q (q (q (w 0x31c196808d0b92 0x24943dd400f802e 0x306c1fa821b0492 0x2c14527864f0c9a) (w 0x2343cb8e4f1662 0x31c5168837111a 0xbbc47c837a8043 0x2abc0758c390c96)) (q (w 0x40409240258b92 0x14ec06181190016 0x824033855d0a7a 0x102c199808501fa) (w 0xdf2033c16704d6 0x193432588d511f2 0x31c2e480f10c9e 0x333c29d855c80df))) (q (q (w 0x11404280670412 0x9ac012809700de 0xccc01080750816 0x177c009800f110e) (w 0x28b441b832d111a 0x5400b801b018e 0x8447d87d28043 0x8600a801b145a)) (q (w 0x17407881230c99 0x5c1a680258366 0x2ea010c0150042 0x64a022c013003a) (w 0x2641d1856f07aa 0x194449288c90da6 0x2c140cf864d0c96 0x1744f880ef176e)))))))) (q (q (q (q (q (q (q (w 0x15bc04c4067818e 0x192c49288c9084a 0x1be06380ed0c9a 0x3fc095806903a9) (w 0x1a609381690816 0x1c4c4e7818f0ac5 0x2ad40f38069199e 0x4c20585fd024e)) (q (w 0x1bc04b8e3904da 0x177c033814b0f2e 0x84421804500ba 0x8600d8017002a) (w 0x1164928bc90421 0xe8c1ea8421136a 0x193432889250da6 0x1a602e80ef160a))) (q (q (w 0x70400181a118bd 0x5a001c08d180e 0xa44005406780ce 0x19c0a183a515c2) (w 0x11240158115002e 0x1be009802104ce 0x4c22480670055 0xb14028402b8042)) (q (w 0x45400b806f0056 0x2e4a010c0130042 0x3144e8804507ea 0x42c47f86bb0d7a) (w 0x14671c8ad48057 0x3c00a40679c9e 0x6c010818710da 0x7a007c017029a)))) (q (q (q (w 0x53441b800f048a 0x61c00a85c9002e 0xd2a007c01b0042 0x46c10380cb0102) (w 0x2840b48127003a 0x17f4063800f1072 0x6c43880ab002e 0x24a007c0210026)) (q (w 0x3c3e48017014a 0x38e456f400f8042 0x3e563800e8027 0x3c03580550f69) (w 0x5e007806a802b 0x285a00dc00f028d 0x504305800b0212 0x2b409c806315b2))) (q (q (w 0x31d41a6800b8b42 0x16a200fc89b09c2 0x226200dc01b007e 0x6c0078871003e) (w 0x5407b801b8c1a 0x54400d40158f6a 0x7e00780bf002a 0x30cc5e98c511781)) (q (w 0x2234046813c8043 0x5400d8161003e 0x1640af8b9a807f 0xbbc010832b029a) (w 0x2234046830f1a26 0x540a680c7106e 0x58a010c01f0036 0x2ac45a9856f1ad6))))) (q (q (q (q (w 0x1aec46488d5191a 0x53441b80210d72 0x223400d808d018e 0x54438849d0b42) (w 0xfc044801f1136 0x9a00ace09001e 0x400b800f112a 0x3b1200dc7b5002f)) (q (w 0x1c5c63b8c011942 0x121432986550d7e 0x5840188b3108fa 0x2f04619401f818e) (w 0xbbc38b830f14ca 0x1ec036801f05c2 0x223404680c70136 0x10c044801b1132))) (q (q (w 0x221c2cf85390272 0x5c44d8871002a 0x7e725801b801e 0x36c5968479167d) (w 0xccc6e280110322 0x7c43e889b110e 0x3c00b801b002a 0x5600787b88023)) (q (w 0x5e02a80ab072a 0xe4c44e401b8022 0x4401e859d00aa 0x1540558395001e) (w 0x8cc56a401f8022 0x139c030839d0a42 0xea429b85cb09ca 0x2dec31c8c890e82)))) (q (q (q (w 0x193438687271802 0xfa41d781230d76 0xa444a888b09a2 0x584046801100aa) (w 0xe54007801f0036 0x7e00880550156 0x22044ac89b110e9 0x3c05580291116)) (q (w 0x8602a80ab072a 0x46008801b003e 0x195443288950755 0x16ac3ad892b0eba) (w 0x3c44d800f0f72 0x745a587d68037 0x3c00888470f72 0x3c44d801b1102))) (q (q (w 0x1e5c3678a468037 0x21f4093872d01a2 0x45c039866a803b 0x1bd4492871f0e1a) (w 0x38e4009842900a6 0x221c26880c7003a 0x223407480190286 0x21f4421812f10ba)) (q (w 0x6c00080110f6a 0x1bbc4608d048027 0x443e84110842 0x4c43880cf0036) (w 0x4e00d80010f6a 0x11c3cb815500cd 0x4c01b87d30f6a 0x40088843025e)))))) (q (q (q (q (q (w 0xe5442340138036 0x4400980ab00aa 0x8f40454011801e 0x4a008c0110026) (w 0x12a40104017802e 0x4600b80130022 0xc8459540138652 0x192c0888c250336)) (q (w 0x22e429c80ef0706 0x5d4443814f0902 0x5e008842b018e 0x222c0088a6f01c9) (w 0x22200cc00f1102 0x6e008800f01ca 0x1d74360805f028d 0x3c44d88470b5e))) (q (q (w 0x7e02d86dc803b 0x4c041892712ad 0x440a980651802 0x10a444980868043) (w 0x249445a82ad071a 0x1ae435d88c9006a 0x226409883e90042 0x221c00584d10342)) (q (w 0x54c42e888d18ea 0x7400088430656 0x6ec4e940278022 0x8424283f30ff2) (w 0x440a983af141e 0x62c601801e8043 0x3b8c4e8892b174e 0x1af435f88c9124a)))) (q (q (q (w 0xebc01086b90d76 0x14e409c889900ca 0x210c0a9832b004e 0x1684000885d111a) (w 0x7e0868011003a 0x2c0d0804d1131 0x44218c75110e 0x82013c011003a)) (q (w 0x4e444c82f11886 0x210c19580270a72 0x1684000885d111a 0x400f87d3003a) (w 0x740008871003a 0x74000887d0036 0x443e88431c96 0x943da401f803a))) (q (q (w 0x12a4421800d0306 0x4400e8001003e 0xc0c02e8050801b 0x4421800d0f6a) (w 0x1ee2006c011003a 0x3c014888b02d6 0x3c00688470022 0x2674492842e803b)) (q (w 0x68435c86bb1192 0x1ebc3db80210022 0x7e04687ad0f62 0x7c012c0e50165) (w 0x44215859d0052 0x8449689c6803f 0x2343d687b10f6e 0x8401280108043))))) (q (q (q (q (w 0x10ac014801f08f2 0x340148c750016 0xc84027401f803a 0x86008861311ba) (w 0x7c41d842b0319 0x2d743cd401f8022 0x3aa444982ad05e2 0x11a4532801306b2)) (q (w 0x1cbc35c87630e32 0x14fc5b1804b00fe 0x684010804f0a5e 0x4e008849d09a2) (w 0x1f340b3802b0f21 0x7343d7805d0a62 0x4c00885a50052 0x50c133808d0b3a))) (q (q (w 0xf8419080b90082 0x15c224849d0052 0x7c0148c750016 0x1f0a005c00d003a) (w 0x2e429f8db11326 0x14bc02586ef0f4a 0x12742ce84d10042 0x2c41e801d0342)) (q (w 0x3400f84490052 0x4422f800b8022 0xe200ece090027 0x1a9433b886f1bf2) (w 0xe141c58625008a 0x246c48b809d0152 0x2c208803d00ba 0x33c2d281cd011a)))) (q (q (q (w 0x34014801d0f5e 0x20f2009c0110026 0x20e400680291c12 0xd34005c00b0026) (w 0x5a4473889a801b 0x2202009c00f0016 0x5443a80e5022a 0x76008800b001e)) (q (w 0x10242018553026d 0x3240688726803f 0x2c297854116c6 0xfdc1e240218022) (w 0x17a4057810f053e 0x1f401984210852 0x1c7c36789890ed6 0x2fa43f389fd0e42))) (q (q (w 0x7c0b740258022 0x84012851d0abe 0x59405881710f36 0x2841b48e0901d2) (w 0x51c3d6859901f6 0x2c3d880150206 0x56007800d0022 0x3940148dd11135)) (q (w 0x3c00a88810032 0x17400b40198022 0x400a887d0036 0xa6a00bc0110032) (w 0x27c063809704e2 0x6840508127014e 0x17443b889f0302 0x112c21580e50052))))))) (q (q (q (q (w 0x6400b80ab027e 0x6e008800b002a 0x17400d8e3d15a9 0x8c215814301ca) (w 0x5c055813f0896 0x2c00880150032 0xda408a8078802b 0x3c0058015028e)) (q (w 0x30440168002802f 0x30433f8dd10bba 0x29340ae875d0caa 0x5c02e85a90eb6) (w 0xe00780111136 0x2dec00180770dcd 0x2e9c5c9815d0752 0x19544928bc9149a))) (q (q (w 0x16a43ae87530eb6 0x225444e889b00ba 0x5400284a9011a 0x2c0078011002e) (w 0x1a40038e648007 0x5f413180c70012 0x4446803b002e 0x4400a8003093a)) (q (w 0x142002c00d0016 0x17400287d3028a 0x440018001002e 0x34841f88012800b) (w 0xbc226891b1c72 0xc000805d000a 0x3c0088017002a 0x5c772801c8003)))) (q (q (w 0x3c00880010052 0x12448f87cc8007 0x31c011816502d2 0x401481150006) (w 0x2c0088015002e 0x1a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h46 h50 h52 h58 h59 h64 h76 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),Z2046,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,(R u121 Z1271 121),(R u15 Z2389 15),Z3517⟩,⟨Z654,Z1529,(R u120 Z2678 120),Z3721⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3321⟩,⟨Z470,(R u27 Z1353 27),Z2420,Z3570⟩,⟨Z713,Z1553,(R u50 Z2771 50),Z3782⟩,⟨(R u27 Z945 27),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R u121 Z3037 121),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2219,Z3388⟩,⟨(R u27 Z515 27),Z1447,Z2472,Z3619⟩,⟨(R u15 Z750 15),Z1583,(R u120 Z2841 120),Z3825⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1908 37),Z3102,Z3944⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4099,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1222,Z2358,Z3463⟩,⟨Z566,Z1504,Z2594,Z3670⟩,⟨Z796,Z1634,(R (R u120 Z2910 120) u128 128),Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3167,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u120 Z2053 120),(R Z3237 u59 59)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1310 u28 28) u58 58),Z2394,Z3524⟩,⟨(R Z669 u69 69),Z1536,(R (R Z2697 u100 100) u114 114),Z3756⟩,⟨(R u50 Z898 50),(R u36 Z1773 36),(R u121 Z2941 121),Z3904⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u21 Z1143 21),(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3328⟩,⟨(R u42 Z474 42),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2435,Z3577⟩,⟨Z722,(R u27 Z1558 27),(R u120 Z2795 120),Z3787⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z149,Z4083,Z149,Z149⟩,Z1196,Z2255,Z3420⟩,⟨(R u15 Z519 15),(R u21 Z1462 21),(R Z2485 u128 128),Z3649⟩,⟨(R u15 Z781 15),(R (R Z1604 u79 79) u91 91),Z2851,Z3837⟩,⟨Z1022,(R u101 Z1934 101),(R u57 Z3106 57),Z3951⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,(R u120 Z1226 120),Z2370,Z3491⟩,⟨(R Z587 u44 44),Z1512,(R (R Z2618 u52 52) u59 59),Z3690⟩,⟨Z819,Z1649,(R u57 Z2925 57),Z3876⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R (R Z3183 u46 46) u58 58),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),(R u57 (R u42 Z2067 42) 57),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),(R u15 Z2400 15),Z3546⟩,⟨(R Z693 u46 46),Z1540,(R u37 (R u21 Z2719 21) 37),Z3761⟩,⟨Z904,Z1808,(R u121 Z2945 121),Z3911⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨(R u42 Z478 42),Z1431,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3598⟩,⟨(R u15 Z731 15),Z1562,Z2823,Z3810⟩,⟨(R Z988 u91 91),(R u101 Z1892 101),Z3087,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,(R Z1206 u56 56),Z2276,Z3436⟩,⟨(R u27 (R u15 Z524 15) 27),(R u85 Z1481 85),(R u57 (R u50 Z2490 50) 57),Z3654⟩,⟨(R u15 Z785 15),Z1614,(R u120 Z2889 120),Z3858⟩,⟨Z1038,(R u101 Z1941 101),(R u57 Z3118 57),Z3956⟩⟩,⟨⟨⟨Z336,Z4130,Z336,Z336⟩,Z1235,(R Z2377 u106 106),Z3505⟩,⟨(R (R Z591 u28 28) u44 44),Z1516,Z2636,Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u128 128),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩,⟨(R u85 Z1073 85),Z2011,(R Z3205 u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u57 Z2080 57),Z3317⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,Z1337,Z2411,Z3564⟩,⟨Z701,Z1544,(R u101 (R u85 Z2745 85) 101),Z3775⟩,⟨(R Z934 u114 114),(R Z1813 u100 100),(R u121 Z3026 121),Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4069,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),Z2198,Z3373⟩,⟨Z502,(R (R Z1441 u76 76) u91 91),Z2465,Z3614⟩,⟨(R u15 Z743 15),(R u15 Z1569 15),(R u120 Z2837 120),Z3820⟩,⟨Z995,(R u101 Z1898 101),Z3098,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4093,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u120 Z1217 120),(R u101 Z2317 101),Z3452⟩,⟨(R u15 Z530 15),Z1496,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨Z790,(R (R Z1629 u28 28) u64 64),(R (R u120 Z2906 120) u128 128),Z3862⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z3143 121),Z3981⟩⟩,⟨⟨⟨Z375,Z4135,Z375,Z375⟩,(R u57 (R u27 Z1248 27) 57),Z2382,Z3510⟩,⟨(R u15 Z634 15),Z1521,Z2643,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R u121 Z2933 121),Z3884⟩,⟨(R u21 Z1078 21),(R u36 Z2024 36),Z3209,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u120 Z2047 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R Z1282 u91 91),Z2390,Z3519⟩,⟨(R (R Z665 u69 69) u79 79),Z1530,(R u120 Z2680 120),Z3722⟩,⟨Z894,Z1765,(R u121 Z2938 121),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3322⟩,⟨Z471,(R u27 Z1358 27),Z2425,Z3572⟩,⟨Z719,(R u27 Z1554 27),(R Z2777 u56 56),Z3783⟩,⟨Z946,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R u121 Z3039 121),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2220,Z3395⟩,⟨Z516,(R u21 Z1449 21),Z2474,Z3620⟩,⟨Z777,Z1588,(R u120 Z2842 120),Z3830⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1915 37),(R Z3103 u128 128),Z3946⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1223 120),Z2359,Z3465⟩,⟨Z567,Z1506,Z2613,Z3672⟩,⟨Z797,Z1637,(R (R u120 Z2911 120) u128 128),Z3873⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u120 Z2057 120),Z3257⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1311 u28 28) u58 58),(R u15 Z2395 15),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,Z2700,Z3758⟩,⟨(R u50 Z899 50),(R u36 Z1774 36),(R u121 Z2942 121),Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),Z2170,Z3331⟩,⟨(R u42 Z475 42),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2444,Z3578⟩,⟨Z723,(R u27 (R u15 Z1559 15) 27),Z2799,Z3789⟩,⟨Z969,(R u101 Z1889 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4084,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1199,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3432⟩,⟨(R u27 Z520 27),(R u21 Z1464 21),(R Z2486 u128 128),Z3651⟩,⟨(R u15 Z782 15),(R (R Z1605 u79 79) u91 91),Z2858,Z3840⟩,⟨Z1029,(R u101 Z1935 101),(R u57 Z3111 57),Z3952⟩⟩,⟨⟨⟨Z293,Z4126,Z293,Z293⟩,(R u120 Z1227 120),Z2371,Z3495⟩,⟨(R (R Z588 u28 28) u44 44),Z1513,(R (R Z2619 u52 52) u59 59),Z3694⟩,⟨Z823,(R Z1654 u128 128),(R u57 Z2926 57),Z3877⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),(R u57 (R u42 Z2070 42) 57),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1315,(R u15 Z2401 15),Z3547⟩,⟨(R Z694 u46 46),Z1541,(R u37 (R u21 Z2720 21) 37),Z3762⟩,⟨Z920,Z1809,(R u121 Z2973 121),Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3338⟩,⟨(R u42 Z479 42),Z1433,(R (R Z2460 u44 44) u64 64),Z3602⟩,⟨(R u15 Z734 15),(R u15 Z1563 15),Z2824,Z3813⟩,⟨Z989,(R u101 Z1894 101),Z3088,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4090,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1213,(R Z2299 u46 46),Z3437⟩,⟨(R u15 Z525 15),(R u85 Z1487 85),(R Z2537 u114 114),Z3656⟩,⟨(R u15 Z787 15),Z1620,(R u120 Z2891 120),Z3859⟩,⟨Z1039,Z1958,(R u121 Z3132 121),Z3958⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4131,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2378 u106 106),Z3506⟩,⟨Z618,Z1517,Z2639,Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u128 128),(R u121 Z2930 121),Z3881⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R Z3206 u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3318⟩,⟨⟨Z462,Z4166,Z462,Z462⟩,Z1338,Z2413,Z3566⟩,⟨Z707,Z1545,(R u101 (R u85 Z2746 85) 101),Z3776⟩,⟨Z936,(R Z1814 u100 100),(R u121 Z3027 121),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),Z2201,Z3375⟩,⟨(R (R Z507 u76 76) u106 106),(R (R Z1443 u76 76) u91 91),Z2466,Z3615⟩,⟨(R u15 Z744 15),(R u27 (R u15 Z1570 15) 27),(R u120 Z2838 120),Z3821⟩,⟨Z1001,(R u101 Z1901 101),(R Z3099 u128 128),Z3941⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4094,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u120 Z1218 120),(R u101 Z2320 101),Z3454⟩,⟨(R u27 (R u15 Z531 15) 27),Z1500,(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3663⟩,⟨Z793,(R Z1630 u64 64),(R (R u120 Z2907 120) u128 128),Z3863⟩,⟨(R u21 Z1048 21),(R u37 Z1969 37),(R u121 Z3144 121),Z3982⟩⟩,⟨⟨⟨Z377,Z4136,Z377,Z377⟩,(R u57 (R u27 Z1251 27) 57),Z2385,Z3512⟩,⟨(R Z643 u5 5),Z1524,Z2644,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R u121 Z2934 121),Z3885⟩,⟨(R u21 Z1079 21),(R u36 Z2029 36),(R Z3210 u128 128),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),(R u120 Z2051 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1288,(R u15 Z2391 15),Z3521⟩,⟨(R (R Z666 u69 69) u79 79),Z1532,Z2682,Z3724⟩,⟨(R u50 Z896 50),(R u36 Z1770 36),(R u121 Z2939 121),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3325⟩,⟨(R u42 Z472 42),(R (R u27 Z1362 27) u28 28),(R Z2430 u79 79),Z3574⟩,⟨Z720,(R u15 Z1556 15),(R u120 Z2793 120),Z3784⟩,⟨(R u27 Z954 27),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3052,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1190,Z2221,Z3399⟩,⟨(R u15 Z517 15),(R u21 Z1452 21),(R Z2482 u128 128),Z3644⟩,⟨(R u15 Z778 15),(R (R Z1600 u79 79) u91 91),Z2849,Z3833⟩,⟨Z1016,(R (R Z1931 u34 34) u46 46),(R Z3104 u128 128),Z3947⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4101,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u120 Z1224 120),Z2365,Z3467⟩,⟨Z576,Z1507,(R (R Z2615 u52 52) u59 59),Z3677⟩,⟨Z817,Z1638,(R u57 Z2923 57),Z3874⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u28 28) u58 58),(R u15 Z2398 15),Z3540⟩,⟨Z671,Z1538,(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u50 Z901 50),(R u36 Z1775 36),(R u121 Z2943 121),Z3908⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1145 21),Z2188,Z3333⟩,⟨Z476,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3579⟩,⟨(R u15 Z727 15),(R u27 Z1560 27),(R Z2804 u114 114),Z3791⟩,⟨Z972,(R u101 Z1890 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4085,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1204 u56 56),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3433⟩,⟨Z521,Z1470,(R Z2487 u128 128),Z3652⟩,⟨(R u15 Z783 15),Z1606,(R u120 Z2886 120),Z3841⟩,⟨Z1036,(R u101 Z1939 101),(R u57 Z3112 57),Z3954⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4127,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),Z2375,Z3496⟩,⟨(R (R Z589 u28 28) u44 44),Z1514,Z2626,Z3696⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1655 u128 128),(R u57 Z2927 57),Z3878⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),Z3192,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R u57 (R u42 Z2074 42) 57),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1335,(R u15 Z2402 15),Z3551⟩,⟨(R Z697 u46 46),Z1542,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨Z923,Z1810,(R u121 Z2976 121),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4065,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨Z480,Z1435,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3603⟩,⟨(R u15 Z737 15),(R u27 (R u15 Z1565 15) 27),(R Z2829 u56 56),Z3816⟩,⟨Z990,(R u101 Z1895 101),Z3093,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4091,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u120 Z1215 120),(R u101 Z2304 101),Z3439⟩,⟨(R u27 Z528 27),(R u85 Z1490 85),(R u50 Z2548 50),Z3658⟩,⟨Z788,(R Z1627 u28 28),(R u120 Z2892 120),Z3860⟩,⟨Z1040,(R u37 Z1959 37),(R u121 Z3137 121),Z3959⟩⟩,⟨⟨⟨Z353,Z4132,Z353,Z353⟩,(R u57 Z1242 57),(R Z2380 u106 106),Z3508⟩,⟨(R u15 Z622 15),Z1518,Z2641,Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R u121 Z2931 121),Z3882⟩,⟨Z1076,(R u36 Z2018 36),(R Z3207 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3319⟩,⟨⟨(R u42 Z463 42),Z4167,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1339,Z2414,Z3568⟩,⟨Z709,Z1546,Z2753,Z3778⟩,⟨(R u27 Z941 27),(R u36 Z1825 36),(R u121 Z3028 121),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),Z2217,Z3380⟩,⟨Z512,(R (R Z1444 u76 76) u91 91),Z2468,Z3616⟩,⟨(R u15 Z747 15),(R u27 Z1571 27),(R u120 Z2839 120),Z3823⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R Z3100 u128 128),Z3942⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4097,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1219,(R u101 Z2322 101),Z3458⟩,⟨(R u27 Z532 27),Z1501,(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3665⟩,⟨Z794,(R (R Z1631 u28 28) u64 64),(R u120 Z2908 120),Z3864⟩,⟨(R u21 Z1050 21),(R u37 Z1970 37),(R u121 Z3150 121),Z3983⟩⟩,⟨⟨⟨Z378,Z4138,Z378,Z378⟩,(R u57 Z1254 57),(R u15 Z2386 15),Z3514⟩,⟨Z650,Z1525,Z2645,Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z3886⟩,⟨(R u21 Z1080 21),(R Z2035 u56 56),Z3211,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1305,(R u15 Z2392 15),Z3522⟩,⟨(R (R Z668 u69 69) u79 79),Z1533,(R u120 Z2691 120),Z3735⟩,⟨Z897,(R u36 Z1771 36),(R u121 Z2940 121),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3327⟩,⟨Z473,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2434 u79 79),Z3575⟩,⟨Z721,Z1557,(R u120 Z2794 120),Z3786⟩,⟨(R u27 Z956 27),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4078,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1193,Z2222,Z3412⟩,⟨(R u27 (R u15 Z518 15) 27),(R u21 Z1456 21),(R Z2484 u128 128),Z3645⟩,⟨(R u15 Z780 15),(R (R Z1602 u79 79) u91 91),Z2850,Z3835⟩,⟨Z1020,(R u101 Z1933 101),Z3105,Z3948⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,Z1225,Z2369,Z3488⟩,⟨(R Z586 u28 28),Z1511,(R (R Z2616 u52 52) u59 59),Z3689⟩,⟨Z818,Z1644,(R u57 Z2924 57),Z3875⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),Z2064,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1313 u58 58),Z2399,Z3545⟩,⟨Z688,Z1539,(R u37 (R u21 Z2716 21) 37),Z3760⟩,⟨(R u50 Z903 50),Z1791,(R u121 Z2944 121),Z3909⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨(R u42 Z477 42),(R (R u27 Z1367 27) u59 59),(R (R Z2457 u44 44) u46 46),Z3591⟩,⟨(R u15 Z730 15),(R u15 Z1561 15),Z2806,Z3792⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z152,Z4086,Z152,Z152⟩,(R Z1205 u56 56),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3434⟩,⟨(R u27 Z522 27),(R u85 Z1475 85),Z2488,Z3653⟩,⟨(R u15 Z784 15),Z1608,(R u120 Z2888 120),Z3854⟩,⟨Z1037,(R u101 Z1940 101),(R u57 Z3117 57),Z3955⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1229,(R Z2376 u106 106),Z3500⟩,⟨(R (R Z590 u28 28) u44 44),Z1515,Z2630,Z3707⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1656 u128 128),(R u57 Z2928 57),Z3879⟩,⟨(R u85 Z1069 85),Z2009,Z3204,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R u57 Z2076 57),Z3263⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1336,Z2409,Z3563⟩,⟨Z700,Z1543,(R u101 (R u85 Z2742 85) 101),Z3764⟩,⟨(R Z932 u114 114),Z1811,(R u121 Z2979 121),Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R Z2196 u59 59),Z3341⟩,⟨Z491,Z1438,Z2462,Z3613⟩,⟨(R u15 Z742 15),(R u27 Z1566 27),(R Z2830 u56 56),Z3817⟩,⟨Z992,(R u101 Z1896 101),Z3094,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,Z1216,(R u101 Z2311 101),Z3445⟩,⟨(R u27 (R u15 Z529 15) 27),(R u85 Z1493 85),(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3660⟩,⟨Z789,(R (R Z1628 u28 28) u64 64),(R u120 Z2897 120),Z3861⟩,⟨Z1041,(R u37 Z1960 37),(R u121 Z3138 121),Z3960⟩⟩,⟨⟨⟨Z373,Z4134,Z373,Z373⟩,(R u57 Z1245 57),(R Z2381 u106 106),Z3509⟩,⟨Z625,Z1519,Z2642,Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R u121 Z2932 121),Z3883⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),(R Z3208 u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z4035,(R Z61 u34 34),(R Z61 u34 34)⟩,(R u21 Z1132 21),(R u121 Z2109 121),Z3320⟩,⟨(R u42 Z469 42),Z1340,Z2416,Z3569⟩,⟨Z710,Z1547,(R u50 Z2770 50),Z3780⟩,⟨(R u27 Z944 27),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R u121 Z3036 121),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,Z2218,Z3384⟩,⟨(R u15 Z513 15),(R (R Z1445 u76 76) u91 91),Z2470,Z3618⟩,⟨(R u15 Z749 15),(R u27 (R u15 Z1572 15) 27),(R u120 Z2840 120),Z3824⟩,⟨(R (R Z1013 u28 28) u52 52),Z1905,(R Z3101 u128 128),Z3943⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,(R u120 Z1221 120),Z2325,Z3460⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1503,(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3668⟩,⟨Z795,(R (R Z1632 u28 28) u64 64),(R (R u120 Z2909 120) u128 128),Z3866⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),Z3158,Z3984⟩⟩,⟨⟨⟨Z397,Z4139,Z397,Z397⟩,(R u121 Z1268 121),Z2388,Z3515⟩,⟨Z651,Z1527,Z2646,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),(R Z3895 u76 76)⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),Z3231,Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
