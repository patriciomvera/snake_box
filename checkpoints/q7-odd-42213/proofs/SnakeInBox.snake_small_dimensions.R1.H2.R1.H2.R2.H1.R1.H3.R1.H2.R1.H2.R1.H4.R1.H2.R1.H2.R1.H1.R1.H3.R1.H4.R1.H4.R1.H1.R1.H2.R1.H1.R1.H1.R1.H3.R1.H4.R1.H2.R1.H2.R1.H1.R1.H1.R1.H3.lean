import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874371) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 7449862223) (lf 2056437)) (node (lf 11342585993) (lf 11879653521) (lf 123709622509781) (lf 17249050849)) (node (lf 13745439023113) (lf 2072757) (lf 140202699612375) (lf 3211591)) (node (lf 417827) (lf 12027736546106338197510) (lf 7047258153) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 16913170516) (lf 2483101701) (lf 2483101701)) (lf 128655344124076) (lf 14027448465) (lf 16980549845)) (node (lf 2951695242168969052168) (lf 3557064724) (lf 14967087323) (lf 3211529)) (node (lf 155037179535378) (lf 17114325179) (lf 53332488618016) (lf 3178845)) (node (lf 125905692598437) (lf 14027366537) (lf 1941739) (lf 15435874339))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 14698602707) (lf 16980599003)) (node (lf 1220629) (lf 12953526441) (lf 16980353243) (lf 3309861)) (node (lf 14966546575) (lf 17248559281) (lf 57731139018789) (lf 3211631)) (node (lf 96218610196615) (lf 745539) (lf 9298226494919463764140) (lf 139649252048936))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 9003002017000365523092) (lf 69827176415294)) (node (lf 10268876933) (lf 12550824091) (lf 69825498701911) (lf 3162419)) (node (lf 10805780625) (lf 11953940561512599404548) (lf 56631493189671) (lf 116557896908816)) (node (lf 468400752277372936) (lf 6241755205) (lf 17248936173) (lf 117660629778496)))) (node (node (node (node (lf 286727) (lf 1597547) (lf 286727) (lf 286727)) (lf 385069) (lf 14966972615) (lf 2056439)) (node (lf 112709673787525) (lf 3959857203) (lf 123709622509721) (lf 1157564759124213952)) (node (lf 13745371906056) (lf 69823350956079) (lf 14967038159) (lf 3162443)) (node (lf 55528357437477) (lf 15503909063) (lf 1908967) (lf 10201423896))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 1712333) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 12148056213) (lf 14967070875) (lf 3195157)) (node (lf 14698111123) (lf 2089151) (lf 8302034753247350751392) (lf 3293533)) (node (lf 125906229502117) (lf 1044953874766020804) (lf 1941613) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 15435915366) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 51132995510293) (lf 141304224768237)) (node (lf 29138736029701) (lf 106115288703129) (lf 139103322218701) (lf 3227943)) (node (lf 122058542678170) (lf 565315) (lf 486445941139210276) (lf 3342703)) (node (lf 127004935774343) (lf 1679555) (lf 13503516619794991923246) (lf 116560312827956))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 6308945990) (lf 9445881521099734106334)) (node (lf 117108257235077) (lf 16980123835) (lf 12913153249393756520526) (lf 3309875)) (node (lf 15100813457) (lf 15369674949) (lf 468430992672604198) (lf 126453501706256)) (node (lf 92919941079177) (lf 14832771277) (lf 15638077617) (lf 12885778496)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 16040714383) (lf 2056419)) (node (lf 9731956871) (lf 12148170899) (lf 14564368537) (lf 3227907)) (node (lf 119309428007049) (lf 140200686117051) (lf 1843297) (lf 3293515)) (node (lf 29140078338053) (lf 127008023044231) (lf 15638241449) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 14027432081) (lf 16577781975)) (node (lf 7674638256168252850312) (lf 1107989974287270054) (lf 53332555767885) (lf 3277079)) (node (lf 1810587) (lf 35738289045536) (lf 9445746396616225063072) (lf 3318163)) (node (lf 1026915284316102788) (lf 1044953874766020744) (lf 15906676941) (lf 116559507521576))) (node (node (node (lf 13355786375) (lf 2064491) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 50583239688212) (lf 9445872513900345131228)) (node (lf 10182836929063844724740) (lf 4228341811) (lf 14832804045) (lf 3162411)) (node (lf 35736342700049) (lf 1630403) (lf 9003074085041039229092) (lf 3309947)) (node (lf 1035923583082487942) (lf 1925327) (lf 16040911023) (lf 126455917625396))) (node (node (lf 11342520455) (lf 11879702697) (lf 119311441748167) (lf 9445881518900173848766)) (node (lf 14295670933) (lf 12953493677) (lf 140202833862875) (lf 3350935)) (node (lf 15100813465) (lf 125907840311429) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 101716168335497) (lf 13758931085) (lf 1153052362329948336) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 53331750395921) (lf 1859763)) (node (lf 13892968591) (lf 29140480991253) (lf 6376104027) (lf 3318163)) (node (lf 972878684850651272) (lf 12953575599) (lf 53332622934096) (lf 3244369)) (node (lf 88255274378863047984037892) (lf 15638077639) (lf 893035) (lf 1597475))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 1417357) (lf 15101206673) (lf 8523833435)) (node (lf 3422724115) (lf 135252682358950) (lf 139103322218715) (lf 3326235)) (node (lf 1220749) (lf 35738289045536) (lf 15504023779) (lf 3195245)) (node (lf 56627600613383) (lf 745549) (lf 15906480301) (lf 126455112319016))) (node (node (node (lf 1122313) (lf 17047715966) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 9003002018649834406084) (lf 69827243532351)) (node (lf 117108257235091) (lf 1532083) (lf 1826911) (lf 3309867)) (node (lf 1319065) (lf 55531042086981) (lf 9003074085041038983332) (lf 98965710602256)) (node (lf 26940786663433) (lf 1679437) (lf 140203773452495) (lf 139650057355316))) (node (node (lf 10268778629) (lf 11879686313) (lf 1108007568621101266) (lf 141304359002305)) (node (lf 1252013892092182534) (lf 16980123821) (lf 15101321431) (lf 3260741)) (node (lf 123705863905425) (lf 56630687948871) (lf 1908841) (lf 105563317338136)) (node (lf 101716168319113) (lf 6376005711) (lf 1007667) (lf 15033172035))))) (node (node (node (node (node (lf 155653) (lf 15436636262) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 14027448519) (lf 2007267)) (node (lf 11342651529) (lf 12953460881) (lf 14564384981) (lf 17249050817)) (node (lf 18143619768329) (lf 2072749) (lf 14967070935) (lf 3227975)) (node (lf 811043) (lf 14430101703) (lf 15638257893) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 15101206735) (lf 16980549813)) (node (lf 2951695242168969035784) (lf 12416622757) (lf 14832853203) (lf 3293449)) (node (lf 1269907) (lf 17114325179) (lf 123710025113761) (lf 3195229)) (node (lf 99517145063557) (lf 14564237449) (lf 1958123) (lf 1925155))) (node (node (node (lf 2617319431) (lf 15772450916) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 14430134419) (lf 17114816731)) (node (lf 29138736029715) (lf 12953526425) (lf 123709890928845) (lf 3326245)) (node (lf 14966841487) (lf 141300197695665) (lf 486445941139456068) (lf 3244399)) (node (lf 127005338443943) (lf 876635) (lf 1957999) (lf 105565196386356))) (node (node (lf 22541666230281) (lf 35737416622097) (lf 9003002018649834291348) (lf 69826371108926)) (node (lf 12147957909) (lf 16845856923) (lf 69825498701903) (lf 3195187)) (node (lf 12953329817) (lf 14295867589) (lf 61029808136231) (lf 117657408552976)) (node (lf 468400752277356552) (lf 7315497029) (lf 17248936169) (lf 123158187999296)))) (node (node (node (node (lf 548871) (lf 1925315) (lf 548871) (lf 548871)) (lf 368675) (lf 16040714439) (lf 2023651)) (node (lf 11611021453) (lf 3557187603) (lf 14564384921) (lf 3162371)) (node (lf 17593863946248) (lf 1432179870104240174) (lf 17114587351) (lf 3195211)) (node (lf 29139809902597) (lf 14430036103) (lf 15638257833) (lf 15771828248))) (node (node (node (lf 4630683653) (lf 14362173526) (lf 4630683653) (lf 4630683653)) (lf 486415151055273996) (lf 14027432081) (lf 17114783975)) (node (lf 7674566190327676371080) (lf 9002839869819446395028) (lf 9224371956933029675162) (lf 3277077)) (node (lf 14698373275) (lf 17114325167) (lf 9445746397716005191840) (lf 3342685)) (node (lf 125906229436549) (lf 972891882010476680) (lf 1639370194860933196) (lf 105564391079976))) (node (node (node (lf 4764917767) (lf 15772467302) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 6174711876) (lf 17249050875)) (node (lf 46730922074117) (lf 101716973658265) (lf 15101305037) (lf 3260711)) (node (lf 999903581619568782) (lf 581699) (lf 130307497681061) (lf 3252619)) (node (lf 11745419399) (lf 1925325) (lf 13503584176538449985582) (lf 117659824472116))) (node (node (lf 9731907719) (lf 11215908654132681342992) (lf 6308945942) (lf 9445881521099734106302)) (node (lf 117110136316053) (lf 1532085) (lf 12913288357932669026382) (lf 3211583)) (node (lf 15101075617) (lf 14295801989) (lf 495453140528185382) (lf 9664552976)) (node (lf 101716705222823) (lf 15906513101) (lf 1153052362330144976) (lf 15772155968)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 876591) (lf 8781650092566125265038) (lf 2056403)) (node (lf 11745239183) (lf 1532083) (lf 15101272217) (lf 3252619)) (node (lf 828750302635262088) (lf 12953575599) (lf 53332690051153) (lf 3342667)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 15638241449) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 1417381) (lf 1843409) (lf 2023655)) (node (lf 7674638256168252833928) (lf 135252682408114) (lf 1567305453124927564) (lf 3293463)) (node (lf 1319061) (lf 4362584112) (lf 1859683) (lf 3342687)) (node (lf 1026919682631049348) (lf 1044953874766004360) (lf 15906676909) (lf 117659019165736))) (node (node (node (lf 11208351879) (lf 2064619) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 121510599237843) (lf 2089087)) (node (lf 10182981059645083369476) (lf 8254906427) (lf 16980353237) (lf 3195179)) (node (lf 53328528744465) (lf 1728707) (lf 8707908163813707907236) (lf 83572547584016)) (node (lf 1384489) (lf 1794243) (lf 17114718415) (lf 12080472116))) (node (node (lf 84122371432581) (lf 12953460911) (lf 122610110881991) (lf 9408965512754617893054)) (node (lf 117110136283269) (lf 1581237) (lf 15101321435) (lf 3178821)) (node (lf 12953329809) (lf 125908377182341) (lf 9076870068535266394278) (lf 10200834072)) (node (lf 128105521160359) (lf 8707854109071898083468) (lf 1153052362061512880) (lf 14228676692)))) (node (node (node (node (lf 106662426886276) (lf 126458065109076) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 1513254010252525584) (lf 1728691)) (node (lf 927837190414786694) (lf 3557179428) (lf 8255152219) (lf 3326211)) (node (lf 972878685320454280) (lf 140200686117039) (lf 436900847076114464) (lf 3260753)) (node (lf 88255274414894044026257412) (lf 15638143175) (lf 909419) (lf 14227767331))) (node (node (node (lf 13221798021) (lf 16913268832) (lf 13221798021) (lf 13221798021)) (lf 1941677) (lf 14430150867) (lf 8523833403)) (node (lf 3422740499) (lf 12953526453) (lf 15101305051) (lf 3178789)) (node (lf 1810573) (lf 4362469408) (lf 1053968771944571074) (lf 3309933)) (node (lf 10846892702916925472774) (lf 876621) (lf 139104127590605) (lf 11275165736))) (node (node (lf 13745036271623) (lf 16040452239) (lf 8117540287063797563540) (lf 69826438225983)) (node (lf 12147925139) (lf 1532059) (lf 53332690034775) (lf 3326251)) (node (lf 1319057) (lf 46734412128261) (lf 1892455) (lf 105562780467216)) (node (lf 26940786647049) (lf 5436448837) (lf 140203773452463) (lf 12885450816))) (node (node (lf 11342520453) (lf 12953460909) (lf 1108004270019068102) (lf 17249067233)) (node (lf 1252047976952643590) (lf 2072769) (lf 140202833862863) (lf 3293509)) (node (lf 123708011454617) (lf 47834057990151) (lf 7047274597) (lf 10201096216)) (node (lf 128105521225897) (lf 7449747535) (lf 811059) (lf 15033983072))))) (node (node (node (node (node (lf 286725) (lf 876611) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 14966989007) (lf 2007251)) (node (lf 6198790635083801870468) (lf 7084346957107568115856) (lf 119311441764505) (lf 141304224555201)) (node (lf 18143619751945) (lf 1564735) (lf 17114587355) (lf 3293511)) (node (lf 1351717) (lf 15503843527) (lf 15638257893) (lf 125354526933016))) (node (node (node (lf 1409392645) (lf 123159664394326) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 14027448465) (lf 16443547861)) (node (lf 97316511015049) (lf 12416622741) (lf 16846135515) (lf 3326217)) (node (lf 1532059) (lf 1564847) (lf 141302345490593) (lf 3244381)) (node (lf 125906229469349) (lf 15638143185) (lf 1925347) (lf 2064419))) (node (node (node (lf 4764803079) (lf 16913301604) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 14698569875) (lf 17114816699)) (node (lf 46730922074131) (lf 12416524441) (lf 139103322218709) (lf 3162407)) (node (lf 104464343318670) (lf 9445602264933327044768) (lf 486445941139456036) (lf 3285391)) (node (lf 11342766215) (lf 12175328519692063703106) (lf 69826438291535) (lf 12080144436))) (node (node (lf 9739988966106397196292) (lf 35737416605737) (lf 1761367) (lf 141304358887615)) (node (lf 14295441557) (lf 12953542837) (lf 69825364451415) (lf 3227955)) (node (lf 15100813465) (lf 15369609413) (lf 495453140528414790) (lf 123154966773776)) (node (lf 97318121824421) (lf 7315628109) (lf 17248936145) (lf 125357211287616)))) (node (node (node (node (lf 286739) (lf 2064451) (lf 286739) (lf 286739)) (lf 483373) (lf 13893165199) (lf 2023635)) (node (lf 13758505101) (lf 11289668610479358230546) (lf 15101272277) (lf 3187075)) (node (lf 17593863929864) (lf 1432213954964701230) (lf 17114587343) (lf 3244363)) (node (lf 55528894308389) (lf 15503777927) (lf 15638257833) (lf 16912678936))) (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 15101206733) (lf 17114783959)) (node (lf 7674638247921714299016) (lf 12819308723) (lf 1810525) (lf 3162391)) (node (lf 1269901) (lf 1581121) (lf 9445746397716005126304) (lf 3211615)) (node (lf 810742502202318980) (lf 1044949476048404616) (lf 1639370194860736556) (lf 11274838056))) (node (node (node (lf 4765048839) (lf 16913317990) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 6174711828) (lf 16980599021)) (node (lf 46732801155093) (lf 106115288604825) (lf 16980386013) (lf 3309863)) (node (lf 122058542678158) (lf 811075) (lf 130307497435301) (lf 3187075)) (node (lf 15503581351) (lf 1695939) (lf 17114718439) (lf 123157382692916))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 5839044630) (lf 9445881521099733975230)) (node (lf 12147925125) (lf 16980074677) (lf 12913288357382577635406) (lf 3277119)) (node (lf 10805780625) (lf 15369543813) (lf 495452590436827174) (lf 15771762704)) (node (lf 97318121824393) (lf 14832738501) (lf 1153052362330144944) (lf 16913006656)))) (node (node (node (node (lf 1597573) (lf 117661971955796) (lf 1597573) (lf 1597573)) (lf 876603) (lf 1712209) (lf 2056371)) (node (lf 13892722831) (lf 1466515) (lf 1008925627905638552) (lf 3260675)) (node (lf 972865490711117960) (lf 1581247) (lf 53332690051105) (lf 3178833)) (node (lf 55528894275589) (lf 14564253893) (lf 1908905) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 15101206673) (lf 2023639)) (node (lf 1204243) (lf 135252279705766) (lf 1567303803656110156) (lf 3326231)) (node (lf 14832377997) (lf 4362584096) (lf 6913040483) (lf 3342691)) (node (lf 1368103) (lf 647245) (lf 16980484301) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 17046683755) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 119311307530389) (lf 69827243663455)) (node (lf 10268876947) (lf 549473243359494170) (lf 16980353229) (lf 3244331)) (node (lf 53330676293657) (lf 1859779) (lf 9003056068993060733092) (lf 9663963152)) (node (lf 26940786663461) (lf 1925339) (lf 17114718383) (lf 15772057652))) (node (node (lf 9731907717) (lf 11879702673) (lf 9076798002144061571270) (lf 17249067261)) (node (lf 47830433718291) (lf 16980123829) (lf 123710025162959) (lf 3195205)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 101716705222821) (lf 1695823) (lf 1153051262549885104) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 14227955796) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 15101206735) (lf 9224480056518695862450)) (node (lf 1187857) (lf 3557179412) (lf 8255168603) (lf 3350935)) (node (lf 7969822190145161560200) (lf 17114341567) (lf 53332622934048) (lf 3293521)) (node (lf 99517413531813) (lf 14564253833) (lf 876643) (lf 15033172003))) (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 14698586323) (lf 13946306040904549089338)) (node (lf 10403094675) (lf 12416622761) (lf 139103053766869) (lf 3227941)) (node (lf 990879889287708812) (lf 12953575601) (lf 1876069) (lf 3342701)) (node (lf 10847144907794593103878) (lf 745551) (lf 139104127590573) (lf 15771959336))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 9003002018649834406036) (lf 69827176546398)) (node (lf 14295408787) (lf 2056379) (lf 69825498701915) (lf 3178801)) (node (lf 1581217) (lf 55531042021381) (lf 61029942616135) (lf 9664225296)) (node (lf 468400752277372964) (lf 6241787981) (lf 140203773255855) (lf 13087801408))) (node (node (lf 92919001391241) (lf 11879686289) (lf 1108007568621101254) (lf 17249067201)) (node (lf 1253401) (lf 1482925) (lf 15101321423) (lf 3342661)) (node (lf 303139) (lf 56630687883271) (lf 57731273498665) (lf 13087473688)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 8188084274) (lf 15301640259))))) (node (node (node (node (node (lf 548869) (lf 1925187) (lf 548869) (lf 548869)) (lf 8560118009301034107016) (lf 16040730831) (lf 2007219)) (node (lf 9731940485) (lf 1466419) (lf 15101272279) (lf 17248821441)) (node (lf 17593863946260) (lf 69823350956091) (lf 140202699579599) (lf 3342663)) (node (lf 29140078370853) (lf 13893165191) (lf 128108608659625) (lf 126454038577176))) (node (node (node (lf 4630618117) (lf 125358687682646) (lf 4630618117) (lf 4630618117)) (lf 7315267629) (lf 15101206733) (lf 16443547829)) (node (lf 97317584773257) (lf 101716973625493) (lf 14832853147) (lf 3178773)) (node (lf 1794203) (lf 17114325167) (lf 9445746397716005191888) (lf 3277149)) (node (lf 125905424130181) (lf 15638143113) (lf 2056427) (lf 17046683683))) (node (node (node (lf 2617368583) (lf 139653278580836) (lf 2617368583) (lf 2617368583)) (lf 7449468967) (lf 1744981) (lf 16846119099)) (node (lf 46732801122323) (lf 106115288703145) (lf 15101305045) (lf 3211559)) (node (lf 122056529363086) (lf 1597507) (lf 468429893160960036) (lf 3309935)) (node (lf 15503532199) (lf 1695949) (lf 69826438291503) (lf 13087703092))) (node (node (lf 9740061023700435124228) (lf 35737416605713) (lf 52232641372183) (lf 140203773386943)) (node (lf 99516071190661) (lf 1581243) (lf 69825364418639) (lf 3277107)) (node (lf 12953329809) (lf 13758931077) (lf 495453140528414758) (lf 125353990062096)) (node (lf 101716168335525) (lf 6241755149) (lf 17248886961) (lf 126456722931776)))) (node (node (node (node (lf 548883) (lf 2064579) (lf 548883) (lf 548883)) (lf 876589) (lf 16040845519) (lf 2023603)) (node (lf 13758472325) (lf 1482931) (lf 123709622493337) (lf 3195139)) (node (lf 101715094446217) (lf 12953575611) (lf 9371954918371161194702) (lf 3260747)) (node (lf 55528088969221) (lf 127008023109831) (lf 1908965) (lf 139648178307096))) (node (node (node (lf 10000343173) (lf 16913186902) (lf 10000343173) (lf 10000343173)) (lf 1450157) (lf 123709085556881) (lf 2089207)) (node (lf 7674638256168252850316) (lf 104465954128038) (lf 53332555817045) (lf 3211543)) (node (lf 14832328845) (lf 35738356162593) (lf 9445746397715736690848) (lf 3244383)) (node (lf 1026919682631073957) (lf 1044953874094915720) (lf 16980484325) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 139653412798566) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 5704810516) (lf 141304224653533)) (node (lf 46732801122309) (lf 864792845361676440) (lf 139103053717709) (lf 3326247)) (node (lf 1318945) (lf 1614019) (lf 9003074085041039229124) (lf 3219847)) (node (lf 15503515783) (lf 1794255) (lf 16040911055) (lf 125356405981236))) (node (node (lf 10268778631) (lf 97318524493969) (lf 51682885550102) (lf 9445881521099197104318)) (node (lf 14295408773) (lf 2072763) (lf 123710025195735) (lf 3326271)) (node (lf 12953329817) (lf 125908377247941) (lf 131407143297191) (lf 16912613392)) (node (lf 128104984289447) (lf 15906480325) (lf 1071986469257216176) (lf 139650862661696)))) (node (node (node (node (lf 1597575) (lf 123159530176596) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 53331750412305) (lf 1859795)) (node (lf 13892706439) (lf 1482805) (lf 1794139) (lf 3293443)) (node (lf 972878685320454292) (lf 17114341567) (lf 53332689952801) (lf 3211601)) (node (lf 88253503491431971867082756) (lf 15637995717) (lf 1925227) (lf 548899))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1712273) (lf 2056315)) (node (lf 1543675923) (lf 135252682408102) (lf 123709890978005) (lf 3244315)) (node (lf 1810593) (lf 35738289045536) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 56628003282983) (lf 630851) (lf 16980484269) (lf 125355600674856))) (node (node (node (lf 891803995215036551) (lf 17047576702) (lf 891803995215036551) (lf 891803995215036551)) (lf 12819226767) (lf 121510599237781) (lf 69827243663423)) (node (lf 99516071190675) (lf 1564859) (lf 9298167940976811344076) (lf 3260715)) (node (lf 53330676293649) (lf 1613893) (lf 9003074083391570215076) (lf 92368640737296)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 16040714415) (lf 16912908340))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 999917878962176198) (lf 141304359002337)) (node (lf 47830433718279) (lf 1581229) (lf 140202833862871) (lf 3227973)) (node (lf 15101075617) (lf 1630279) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 97318121808009) (lf 5436465223) (lf 1007715) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 15772319828) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 1712335) (lf 16980549861)) (node (lf 44533509398537) (lf 29140413874196) (lf 549490837760466970) (lf 3178761)) (node (lf 155035032051730) (lf 1564859) (lf 53332622835744) (lf 3342673)) (node (lf 95119098552453) (lf 15637995657) (lf 1007723) (lf 15301640227))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14295916691) (lf 17114833147)) (node (lf 945853788618653843) (lf 12416622745) (lf 14832853205) (lf 3260709)) (node (lf 14966595727) (lf 12953575585) (lf 55531981545509) (lf 3162479)) (node (lf 11745435815) (lf 876623) (lf 139104127393965) (lf 16912810024))) (node (node (lf 13745036271621) (lf 1450033) (lf 9002984002601856041108) (lf 69827176546366)) (node (lf 117110136283283) (lf 16845889723) (lf 53332690001999) (lf 3211569)) (node (lf 1843361) (lf 11953868503918561476612) (lf 61029808365639) (lf 13087408144)) (node (lf 468396903785332744) (lf 7315529805) (lf 9372022478413690945710) (lf 116561118134336))) (node (node (lf 10268844169) (lf 12953460905) (lf 1108007568553951430) (lf 141304358772929)) (node (lf 18143619768341) (lf 16980025517) (lf 17114603743) (lf 3162439)) (node (lf 319523) (lf 12027664488512300269574) (lf 7047274537) (lf 116558433779736)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 2023669) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a231ec59f0c79 0xada42dc37909be 0x41a157c2af0c1e 0xa3c15942b7819a) (w 0xc4418d822090bb 0x189c31483748623 0x2186066829c90bf 0xc9c33582550571)) (q (w 0x218e17783030442 0x154e2a986030ab1 0x15ca12dc25b0135 0x19a22acc60f0c32) (w 0xf5a432c60d0c26 0x116a433c4fd09e6 0x117222dc4630c0a 0x188432884638c26))) (q (q (w 0x188431f865090d3 0x11dc306847c90d7 0x11f627a838308ef 0x1b2a436c36b08bd) (w 0x16bc3e746cb8e8a 0x16bc40c486f8fae 0x182432848719042 0x20ec0b587ec90e7)) (q (w 0x21de0b2811a90eb 0xc3e18783190441 0x1f2243cc5350ac9 0x1d3c385487b8922) (w 0x21fe1c5805690fb 0x71c440c329055d 0x18bc19482b29107 0x1eac2c987e4910b)))) (q (q (q (w 0x22262c98784910f 0x1f7a445c5af0a9d 0xb143d5488d8922 0xb043bc488f8586) (w 0xaca447c88f0eea 0x22143f748918c6a 0x22561c4847a9127 0x147a44bc4f908f1)) (q (w 0xd8c22c489989c2 0x227624987e29137 0x88244fc4931079 0x22860ce81a51086) (w 0x20ca451c38b08ed 0x1abc07c48a58af6 0x6760ce8220914f 0x44a454c0e30225))) (q (q (w 0x22b607188ab82b2 0x116a13bc2770441 0x5bc08948af86c6 0x22ce0ac81469163) (w 0x1aca45ac4330a61 0x1cc438846998d32 0x1ace10b83c50db2 0x22de2d185d50441)) (q (w 0x6a45cc1c50569 0xc1415948bb8716 0x58c18e8344917b 0x85c34e86da917f) (w 0x230631782b28db7 0x532461c1c5055d 0xa5415948c5863a 0x23262fd8546918f))))) (q (q (q (q (w 0x1f22465c1590229 0x1172466c0e301ca 0x1ea2467c4d30c42 0x1ad2468c2bf058a) (w 0x234e07c86b58d3a 0x1eea46ac22d0441 0xe2c23d48d7858a 0x236e09180be91b3)) (q (w 0x237e06e88dd852a 0x15da470c2950035 0x6fc15748e38c66 0x239e190822091cb) (w 0x1f0a474c3150565 0x22ea475c7cd02f6 0x14d42a348bb86a2 0x23be27c847691db))) (q (q (w 0xad2478c6390cc1 0x812479c60d0c36 0x18bc15a48f584f2 0x1b6636c821691ef) (w 0x23e62c681c90409 0x17aa47dc40b0bbd 0x238415a48fd87de 0x23860e38633071a)) (q (w 0x102425083ed07ad 0x19421f6c52f0a62 0x218e43188ff8c0e 0x4a622281290955) (w 0x17d2480c27f0689 0x2312481c5b704f2 0xad2462c16b09fe 0x9fc10249058c6a)))) (q (q (q (w 0x134445749078b2a 0x242e03f81149213 0x243620a80590765 0x143a487c0e10239) (w 0xda42aa49118952 0x2456323861c9227 0x19a248bc18503b9 0x1d2c34849198c7e)) (q (w 0x247600886d51237 0x118248fc2ff0441 0xbb448f4921895a 0x4448d870c923f) (w 0x1854339491b878a 0x6760ce82aa9247 0x11a2492c74b0e19 0x1304255492789c2))) (q (q (w 0x16ec2a74929824e 0xbbc18182209257 0x1a6e34e869a925b 0x88234ec291017d) (w 0x2174155831f0466 0x6340ee492f851e 0x24ce14982209263 0xf5a49ac185053d)) (q (w 0x17cc2f684030b72 0x8c42f5493786a2 0x17ac2e082318be6 0x24ee32282209273) (w 0x24f61a282f7061d 0x4249fc4150a41 0x1702348c6930d22 0x17062f685f307d6)))))) (q (q (q (q (q (w 0x42a349c1250291 0x110448a494180c6 0x251636d87489287 0x251e0e689330565) (w 0x197a4a4c28f0fa9 0x494110494b860a 0x247648e8216824b 0x85a4a6c5f90539)) (q (w 0x53c08646d58daa 0x1c3638683c4929f 0x882172c2e50441 0x672175c2fd05d6) (w 0x6762d3861505ba 0x141416ec1270955 0x56c05949518c86 0x2556066829e92a7))) (q (q (w 0x113a4abc5bd0aa1 0x17e4330495986ae 0x2576258844a92b7 0x1a2e346868b0021) (w 0x24ea346c3170cd5 0x1414339493b8b4e 0x258609383d692bf 0x25124b1c63f0cd5)) (q (w 0x198412485c9060e 0xdcc2aa49458cba 0x259e194867292cb 0xaca4b4c0c90219) (w 0x9f4057496b850e 0x25be1b9845a92db 0x25c63d984e10f81 0x25ce21f82950c39)))) (q (q (q (w 0x19ca46fc43f11bd 0x71c3d543238646 0x25de0a7851e92eb 0x5124bcc4d308b9) (w 0x56408b497b8246 0x25fe05e814692fb 0x18724c0c43b08f1 0x1cb2170c2e305c2)) (q (w 0xb8e27683c510fa 0x26a191c6450645 0x9a419d44ed84a6 0xca4491888490fb) (w 0xb9617882e49307 0x5340a4840d12c1 0x14a24b0c35110ce 0xd5c22d498589f2))) (q (q (w 0x26262fd8544930f 0xfac2f6498b853e 0x24c05843eb8be6 0x11042778474931b) (w 0x18d4221847a931f 0xbd442982e49323 0xb9c17b82209327 0x265627f866c85cf)) (q (w 0x1bd24cbc5350acd 0x15415a46f58e9e 0x17142e386b29333 0x267629c85729337) (w 0xacc4cc825103a1 0xb9a4cfc47b056a 0x14c249ec93d04e6 0x219a4d0c4c9084e))))) (q (q (q (q (w 0x14ba433c7c70faa 0x243a4d1c42309ea 0x92c1a2490f80f2 0x269e049825c934b) (w 0x26024d4c1cd0561 0x93446a49818902 0xd14127866a91ab 0x1a6c00849ab8622)) (q (w 0xc4c4d282b08d37 0x26b60e782b4934b 0x5324d7c31305c9 0x24405849b18126) (w 0xc9e19388e69367 0x239e31381ab0555 0xa3c42e82510569 0x26de319885c936b))) (q (q (w 0x11324dcc37708d1 0x8cc15549bb895a 0x26fe18282ae937b 0xc9c42e49c1836a) (w 0x271629a85689387 0x270a497c9b5125d 0x25420949c38c5e 0x272649d866a938f)) (q (w 0x272e21985890761 0x8824e6c4c508b9 0x258a4e7c2f905d2 0x19aa4e8c9cf049e) (w 0x14e42b849d38c2a 0x275e1c689ca93ab 0x19c433685d51275 0xf1449286f693b3)))) (q (q (q (w 0xa3c442492586c2 0x1944308855693b7 0x19bc304867093bb 0xd411a81b08cdf) (w 0x96e208825a8ce3 0x177a276c05309d9 0xd441c945df8b46 0x14ee1aa853a8727)) (q (w 0x217a1bac34f06e9 0x121c23e485f869e 0x23ee2d188fa88fb 0x16aa4efc2bf13b5) (w 0x16642d645ab8b32 0x6ee0bf81ba8b5b 0xa320dec17f0379 0xd241b0428d8302))) (q (q (w 0xdfe1a5837e86c3 0x65a1c0c34b0701 0x166c2e5419782fa 0xd7e1a4835e8b97) (w 0x14da2e4c59b0b91 0x5f40cc45378b3a 0x66e0be819a8333 0x244a47cc07111f1)) (q (w 0x187c4ab49138c4a 0x2596312896492af 0xfb24eec61f13b9 0x18cc4a343ed869e) (w 0x24de10d8936928f 0x25820cec6010339 0xd44470496182be 0xd061a089d091c3))))))) (q (q (q (q (q (q (w 0x218a4cdc59b1335 0x1a5c00848638c7e 0x1a3e34780108d2f 0x85a008c6950021) (w 0x1b4c10b46958da2 0x85e36b82168da3 0xa32369c6e50519 0x1b8c14646d78dce)) (q (w 0x1b96374828c8dc7 0xf12146c6e10519 0x1c2c1e246e18e12 0x1ba638783c48dcf) (w 0xf12384c7110789 0x1cd429b43c58e26 0x18f63a8863c8a6f 0x1b12356c74d0d59))) (q (q (w 0x1d3437f46c58e9a 0x1c2e3a6873e8dff 0xa3234ac74d0d29 0x1d34370428d8e9a) (w 0x1aa63a786a88dc3 0x1ce2387c74f0e45 0x1d3c34747118e9e 0x1b463a786d08d1f)) (q (w 0x1b9a371c74f0dc5 0x1d2c35e46e78e9e 0x1b263a586c88d7b 0x1c0a37bc74b0ded) (w 0x1d2c36947038e96 0x1afe3a286be8da7 0x1c6a37cc7450df1 0x1d1400847138e8a)))) (q (q (q (w 0x85e3a282168023 0x1a8a374c7450dd1 0x1cc437d46a38e62 0x1c1639887048df7) (w 0x1ca238dc7310e39 0x1cc434b471d8e62 0x1c2639887088d2f 0x1b0a377c6f10ddd)) (q (w 0x1bc435c46c38de2 0x1b3e37886ce8d73 0x6a352c6f10d49 0xf3400d46f19016) (w 0xd4e1a9801a879b 0x6a1a7c34f0035 0x202400d47238f32 0xd1e1a3801a8e53))) (q (q (w 0x6a1a8c3510035 0xf2400d435586aa 0xf4e1e9801a8793 0x6a398c7af0035) (w 0x1fcc00d47358ffe 0x1cfe3ee801a8e73 0x6a3a2c80f0035 0x1fdc00d474b9026)) (q (w 0x1d3e401801a8e9b 0x6a3a8c77d0035 0x1f1c00d477d8ff6 0x6e3af801a8f33) (w 0xf5a00cc01907ad 0x5c1eb4015802a 0xf5e0c18536802f 0xd0229bc947055d))))) (q (q (q (q (w 0x18d44cf433d867a 0x1d7e31788628683 0x262a3d7c5fb053d 0x541a947c7831a) (w 0x21942e987dd802e 0x6342a447f3887e 0x634464829a8fef 0x1fcc27d87dc8ff7)) (q (w 0x10fc21e85a10b6a 0x1884262845d10d2 0x1fce03789d68fbb 0x1ffe14582891239) (w 0x200e150829d0316 0xaac4de80310361 0x10cc1b683b29013 0x18cc2ba480b8b1e))) (q (q (w 0x8b40d9480f838e 0x7242c688f90406 0x218e19388c09027 0x219621985950761) (w 0x166411383e30d65 0xaaa434c5450a8e 0x2326311828f0346 0x23ce47981c506a5)) (q (w 0x13ec47cc4230a4d 0xac419088d4928f 0x162c2ac82050406 0xc860e3862f0b9a) (w 0x15662e6858b0ab1 0x17344c5c1c70ae5 0x27460c6829a933f 0x273c19e831b0689)))) (q (q (q (w 0xcf618983448637 0x151a4f0c35708c1 0x6e448e49e3830a 0x18fc336491d836e) (w 0x23c626e88f093cb 0x279e00886b101f5 0x27a60bf817d03b9 0x190428184411251)) (q (w 0xa4422180be9253 0x23a2148c0db0246 0x23a631a828f0576 0x112a4f5c0c1089d) (w 0x137428e49ed895e 0x142c4f249ef895e 0x27924f9c62d13e3 0x142c33949f58c5a))) (q (q (w 0x27e6257851c93ef 0x19e4285831d13e9 0x27f6241845c93f7 0x150c2a2818f06bd) (w 0x1b8439084b493ff 0x280e0ad875a9403 0x281606f80f3068d 0x1cfa44dc4cf1135)) (q (w 0x281e00a80170032 0x215c00a80170e95 0x21c03a80b29413 0x283633c89e49417) (w 0xc2a4d9c06b1365 0x2ca507c6ef0c76 0x21c03a80150842 0x284e15d82b29423)))))) (q (q (q (q (q (w 0x5421580890165 0x110c220835300ea 0x94c0e8856f08fe 0x5343398091012a) (w 0x18b428583290572 0x60c2a2879e942b 0x5745014a1782fa 0x10ec24184789407)) (q (w 0x286e18a83449433 0xddc1c488791099 0x287e2848476943b 0x197a510c4371415) (w 0x112a511c2410486 0x90c3314a258692 0x26cc39f4a278482 0x1d6c21b8a0b0522))) (q (q (w 0x5540a7825f11d2 0x26cc3a24a2982a6 0x1dbc14884371416 0x167c2cd865e9457) (w 0x28be060810c945b 0x174085804903bd 0x53c0a98a2a9463 0x11fc3098a149457)) (q (w 0x287431a828f02b6 0x1c2c4f785cb10b2 0x106c38b87150dce 0x1fb413482610ede) (w 0x147426c83f911d2 0x21444298a2b0a42 0x74c22583590602 0x1b7a385ca2504be)))) (q (q (q (w 0xf7c13585ad0e22 0x1cdc2d646df844e 0x1840ef4a158dc2 0x28562cc8a14943b) (w 0x1a5436e4a2b844e 0xac2a4426b84d6 0x106c37087148dbb 0x1b9c1a689fe9467)) (q (w 0x28d620d87170dea 0x1bf251bc2270b59 0xd24015835f0d36 0x1a2c35380d29473) (w 0x28d42ce89fe9477 0x1c5c37a8711146e 0xc944d34a358836 0x8842e881cd134f))) (q (q (w 0x28643b0881f1036 0xbfc1768a3d8c6a 0xf6c1ef85430a6a 0x286251ac25f146a) (w 0x9a43ef8a3f8c6a 0xfe426c84dd146a 0x290633a8918946b 0x19d4521c32913c9)) (q (w 0x291631a8a191046 0xac0864a4789b2 0x292e3168a189493 0x1c2c4748a35148d) (w 0x28d6514851d0a42 0x247a523c6ab01a5 0x16742a24a4d839a 0x27d633a89f4949f))))) (q (q (q (q (w 0x294616886d30da9 0x293642b8a4d109d 0x294e2d18255123d 0x28fa52ac5c90cbd) (w 0x147451a882109b2 0x112a385c70b1452 0x1c6c20d4a2986b2 0x28fe0258568946b)) (q (w 0x295e121823f132d 0x296603080cb0219 0x159252dc5350a89 0x2922200c3fd0802) (w 0x2dc34d4a4980c2 0x76c0c7810d0216 0x28fe0248a3e94bb 0xca4316850b0cd9))) (q (q (w 0x297e3f687ef0c7e 0x29860c7802b0a8d 0x2162531c3db06bd 0x17342f94a658a16) (w 0x29a629a854294cf 0x287236ec18f0db9 0x1cdc39e868b14ba 0x1fb43f5891e943b)) (q (w 0xee420d4a5d9326 0xf9450a4a6b877a 0x21a64348545041a 0x29b61f083e50a91) (w 0x1c9c537c0c50969 0x29c638686e90d22 0x29ce40686830fb5 0xaec53ac3010fd9)))) (q (q (q (w 0x29e631a82b894ef 0x26d253dc43b13f9 0x297631a8a5d14ee 0x12d439386f906bd) (w 0x27fc224854294ef 0x1cdc35680fa93ff 0x29fe1f28a2a94fb 0x28f612f84491479)) (q (w 0x1acc10b84b1148d 0x265c51e85430b3a 0xbb419a865b060e 0x42c08680b705fe) (w 0xa5c0ed81d5031e 0x994130826902aa 0x28f6271849909b2 0x1b9c183874114a9))) (q (q (w 0x296c2fb859d0d66 0x28f4523ca6d0a8a 0x12642718a7f142e 0x297413282610e16) (w 0x28dc36d873c947b 0x166c32e4a558b32 0x12bc0694a818b3e 0x27fc2fb865c81a7)) (q (w 0x1bf406986b307f6 0x295410b86db0d56 0x43405b8335060e 0x5f40ed818f0216) (w 0xf741328261052e 0x1aae54081550a3e 0x295453f830711e1 0x296c2fb89449507)))))))) (q (q (q (q (q (q (q (w 0x2a0e5408a830a8a 0xc1c2fb8a550a89 0x2a0c1fd86630cba 0x3ec0834a8387ba) (w 0x1ab437d835f0892 0x151c51b87370e76 0x140068183142e 0xf743558a311506)) (q (w 0x5543858a3d0a3e 0x3652e826504c2 0x197c2e4853513fd 0x1d0437b83070c76) (w 0x28f6373870d0d66 0x29ee410862914f5 0x4340608a3d0962 0x138c53f8a4703b6))) (q (q (w 0x9840aa84ad0932 0x28f63d2885104ca 0x291e183863b0cc1 0x28f428f86ab1505) (w 0x554385800d0f4a 0x3652e826504c2 0x76c51b8a7d0215 0xd341db85470a86)) (q (w 0x34005800f0692 0x1fba006ca5d02aa 0xb8a355c6750d06 0x112451c42e38932) (w 0x1fb433e8858947b 0x23a452f46ab8d56 0xf942a148e98d56 0x29942e6866e94bb)))) (q (q (q (w 0x29da53ec859109a 0x344744a778892 0x162421b85ee91d3 0x21643b7884d0b9a) (w 0x97c2d483011507 0x2a1e1c48570950b 0x14cc544c5cd0b12 0xc042a18859109a)) (q (w 0x291453d4a8b8892 0x12b431a8a851516 0x14d451f4a458182 0x21641948a7c94f7) (w 0x1b9c2ce89fe94fb 0x1bd438880d3146e 0x34e20d87170d52 0xae45268a5313ed))) (q (q (w 0xcd41828635051e 0x294c4b1464b8c96 0xcd418282b9149a 0x29ec31a8a7d051e) (w 0x299452246a993ce 0x2dc4f38a7b0c96 0x9a4006870b0d52 0x42c08680b7031e)) (q (w 0x192e474815503b6 0x1264171859d10d1 0x28dc2a442e394da 0x1c5c37a871106be) (w 0x147c069841b018a 0x1840838a6d05c6 0x1c7453740d38216 0x152451b873b143a))))) (q (q (q (q (w 0x76406983bd14ee 0x28c4085810700c2 0x12bc37340d394da 0x15242a28a630b3a) (w 0x1c5c37a8711146e 0x6f21afca6d0836 0x1cf43638a3714b6 0x43405b869b0d1e)) (q (w 0xd7c28f46a983be 0x10dc1d642e385c6 0x1dc42c4838906bf 0x14cc2a246f5909e) (w 0x16241c485a90ae2 0x21644268a830b9a 0x21a612f86350602 0x21a24ffc3050669))) (q (q (w 0x28761fe8869938a 0x287428f83f710d1 0x28c435481d905c6 0x9a413080d314da) (w 0x6f2069c29702aa 0x14d40ecc7370d8a 0x77c2a48547146e 0x29b406980611492)) (q (w 0x34385864b1462 0x34e474826102aa 0xb8e316867513e1 0x19d431f85a90ca1) (w 0x1e9c50b864b8c46 0x192c2a146a98f4a 0xd241a6880d1022 0x12b400686a901a6)))) (q (q (q (w 0xfec32e400d8e16 0x293a069c4e30a3e 0xa3c509464b8b32 0x1c2e05b8a3a8d53) (w 0x2112434c03b069d 0x3600688e98602 0x112a4f8c02903bd 0x5c39a4a1387b6)) (q (w 0x19ca50ec0150032 0x1840f14a318b9a 0x120c44a4a45831e 0x16241d64a498876) (w 0xcea527c437149b 0x18d4354400d801a 0xae40da81e094df 0x29f61798a7494ef))) (q (q (w 0x9cc110400d801a 0x2a1607884609507 0x1982545c15514e9 0xbcc5454a8d860a) (w 0x1fac503400d801a 0x2a2e31d865e940f 0x104a547c5d31231 0x25421285cf071e)) (q (w 0x6d415c4a918a12 0x2a5600c83509527 0x172254bc1550675 0x26cc39a4a998e92) (w 0x23a254dc4371416 0x2a6a006c00d0b02 0x17342b94a9b82b6 0x99436c4a9d8b12)))))) (q (q (q (q (q (w 0xc044174a9f84c2 0x2a8e18483389543 0x2a962e881cd0ae5 0x2792006c00d1541) (w 0x5c3a64aa1864e 0x2a9e4168019002a 0x15c2554c6ed0619 0xe242e6847f0c2e)) (q (w 0x18443394aab8b12 0x2aae3188aaa955b 0x19b2557c63511b1 0x18fc33a82ff064e) (w 0x2ace0da81de9563 0x276255aca470d65 0x272255bc67d0622 0x19f413d82730622))) (q (q (w 0x2ae63a385c89393 0x2aa55dc3890761 0x2af604a842502b6 0x1c2255fc5d10aed) (w 0x1c32560c4e309ba 0x15da561c4e309ba 0x2822562c5cf070a 0x11fa504c8570032)) (q (w 0x14245034ac78c2e 0x9ec5414ac98a06 0x2a0e55982b484f7 0x168c2d3866910ad) (w 0x11fc30b85749567 0xe0c1c58a949597 0x2b3613a80ae952b 0x11d2567c3670765)))) (q (q (q (w 0xec2568c3830a12 0xec2569c43700ea 0x14ea56ac06b086e 0xcc1d4453b8b4a) (w 0xdd41d440338762 0x2b6606f845e95af 0x21aa56dc3750755 0x2ba56ec5b5099e)) (q (w 0x19aa56fc2750126 0x26a2570c5d50656 0x295c19c49a9864a 0x1006200851e95c7) (w 0x1592572c04d06fd 0x100620083fb07ee 0x172a573c2870bf9 0x99c19d4ae98e82))) (q (q (w 0x2bb60df82b095d7 0x267a544c62d1511 0x32c228499f8b16 0x170c2b3445186ba) (w 0x4435880f895df 0x13f420e852e95e3 0x51c12b809a95e7 0x10241c94af58292)) (q (w 0x1e4073811c95ef 0x2be63178962823b 0x194257dc6810ca1 0x18bc18d4afd8b5e) (w 0x273c13d833c8637 0x18cc4d6427b85d2 0x18ac2e689c8935b 0x225e24488969393))))) (q (q (q (q (w 0xaba57fc5b10be9 0x19e418d4b018396 0x9542b781d08637 0x19e44b1456f80aa) (w 0x9ee341827a9607 0x26ae17b89ab05cd 0xd82582c06f06a5 0x19ca583c68b0de6)) (q (w 0x26f40d84b0984b6 0x2c2e0a7851c8363 0x2c22586c43d08c1 0x6a42a84b098c2a) (w 0x3843984b0f8b66 0x14e42a84b1181aa 0x38403981129627 0x2c5e21d847a962b))) (q (q (w 0x113258cc1b5055d 0x8a450a4b1b819a 0x10ec22c4b1d8a8e 0x12341b48458963f) (w 0x2c8e21985f49643 0x14ba473c0ed11cd 0x2c9e2438b258866 0x113a594c4990899)) (q (w 0x2cb61a48b2b819a 0x2cb43e282f51019 0x2c9e27c8b26965f 0x1872598c68702ee) (w 0xe422e4b338a72 0x17543374b3588b2 0x10cc2438526966f 0x3bc1b5845a9673)))) (q (q (q (w 0x2cf61b487fc9677 0x1a0459fc4390a59 0x28c63158a309683 0x2d0e08a807f0eb9) (w 0x17645a2c3850ae1 0x2640a64b478c56 0x2d2e2c085469693 0x2d3631585cd0cd1)) (q (w 0x4525a7c34b124d 0x18c45434b518922 0x2d561a5846c96a7 0x2d5e2e984fb0cdd) (w 0x2d6600c8015068d 0x6345a54b5b8846 0x117a5a5c34d0692 0x6b25aec62506d2))) (q (q (w 0x9fc45f4b5f846e 0x20c08c48bf8cfa 0x2256318889496c3 0x20025adc42d16b5) (w 0x113c3f84b63938a 0x174c286866e96cb 0x16d40198ad696cf 0x2b5e5918433090e)) (q (w 0x27325b4c4330a51 0x55428e4b6b8c42 0x2dbe0b0890a96db 0x1f60b0807d0225) (w 0x2d6a0b0c2690671 0x16bc2a84b5b900e 0x2dce0af852a96e3 0x153a5bac4d90a4d))))))) (q (q (q (q (q (q (w 0x188444d4b7786d2 0x2de621d84831137 0x25e631080e512f1 0xeca5bdc43b090a) (w 0x1bc08a4b7d883e 0x2c2e2568b0a96ff 0x2bf25c0c5091145 0x121c4514afd8c3e)) (q (w 0x3943f84b8389f2 0x14a25c2c0c1089e 0x10cc2964b87884e 0x2e2e13f85f49713) (w 0x11725c6c0630219 0x5c5ad4b8f945e 0x14c4320842d0846 0x201c34085af0ca2))) (q (q (w 0x2e4621f845c96b7 0x2d66403801716b1 0x202a5c9c24d0be1 0x10fc5ae4b9580f2) (w 0x2e6627e8528972f 0x136423484f90fe9 0x20c1d84b9b8696 0x18c41c48576973b)) (q (w 0x132c0af8528973f 0x2e8e22084789743 0x22525d2c0d9068d 0x3a45d24ba78886) (w 0x20260418808974b 0x2ea6218808d0165 0x153a5d5c41f0be5 0x14825d6c3690a72)))) (q (q (q (w 0x1162486c10d121a 0xda41d44baf89a6 0x2ec61c1841f0b1e 0xf325d9c5d70bd9) (w 0xda458f4bb580de 0x26445da83ae963f 0x2ed64038a9516b2 0xd1c14a80d5017d)) (q (w 0x110423c8aaf0952 0xeca254c635176a 0x12a62548bb58852 0x55c19c830514ed) (w 0x225c3fc4a7784d2 0x15fc16187db14ee 0x110c44a88010682 0x1eb43ae8347052a))) (q (q (w 0x164041807f00de 0x11e21a0c6350952 0x18d4254c4410a06 0x29dc2148b5894ef) (w 0x1e41d983af0806 0x3ac5b243418682 0x1894072845e94ef 0x153c30f880c88bf)) (q (w 0x1554018834696cb 0x181c30c8295009e 0xad25dbc2b3055e 0x2d7c2a74bb9852a) (w 0x2d7e30286170aaa 0x1bc1a3829511b6 0xafc162810f00f2 0x2eee21983b2821f))))) (q (q (q (q (w 0xd2422780c11195 0x2ef422f87f0977b 0x3a4465445f821e 0x2ef43f8845f16be) (w 0x43e15f82c5021e 0x4642aa80c11269 0x2edc14386070c32 0x20443178329110a)) (q (w 0x1fd4087834b124e 0x277c408445f8682 0x117c3e2846909c2 0x1fe41a087f50696) (w 0x5945c281168683 0x43e08783410692 0xd061a480c114ed 0x2e5a22fc1c70405))) (q (q (w 0x1bc08d48cb81b2 0x2e160b8811694ef 0xae2087c58f021d 0x55c19d4b978652) (w 0x201c1938536976f 0x2d9611b8b64977b 0x4925dfc48b0fe9 0x19cc0a48b650bb6)) (q (w 0x187c31f81590aaa 0x18cc4038329101a 0x49626c85850a72 0x11a22edc48b021d) (w 0xd2c2ed87f5024a 0x43c5a78bbe824b 0x1fe2092c1251022 0x43c09285db8926)))) (q (q (q (w 0x2d961438a78824b 0x195c23485fd0fea 0xd341a583050cb6 0x2f0e161827a9783) (w 0x18fc2d786750ca1 0x18bc4b34bc58c3e 0x13642e1863f178f 0x11a42b2880d1022)) (q (w 0x2f261a6834b124e 0x19b433985e10a9d 0x221430a86070c32 0x204426c862f0652) (w 0xb141a5892708d2 0x2f242bc857f0f5a 0x124c24587f90fea 0x43e0928801021e))) (q (q (w 0x4960da81c716c5 0x138440885cd1305 0x2004234863309b2 0x6d444049838696) (w 0xd2c49389c51022 0x1ff44c18b638af6 0x2d2c3d64983821e 0xafc16287c51797)) (q (w 0x43c3fe8983179b 0x12842688b589307 0x11e423d840908b6 0x1fd424286350876) (w 0x2c2c22c4b599306 0x266402886070236 0x11ec26c8b59174a 0x18d4242843b08f2)))))) (q (q (q (q (q (w 0x1ff44c187f5179a 0x20c5e54485821e 0x46418087c51333 0xd2422780c1101a) (w 0x1eb2585c7f1179a 0x15ec2c08801038e 0x12142458b0a96b3 0x43c3fe89830fea)) (q (w 0x10cc04183b2890b 0x43c3fe85810f5a 0x1ff24c1c4850ff2 0x176a4ccc10f1332) (w 0x266443b45db890a 0x176e2ed84850ff2 0x176c4ccc2c51795 0x260a2edc10f0ffa))) (q (q (w 0x188422c49838af2 0x71c15a4b0b898a 0x3ac31482aa974b 0x1fe424989829797) (w 0x26d41754485890a 0x151c0c282ab0bfe 0xd341a488070682 0xafc147810f0ffa)) (q (w 0x43e24285db0f8a 0x24bc30689cd1019 0xd0640380eb0c52 0xad2092c34b0249) (w 0x266408d44858c32 0x14a41b483a10ffa 0x1314248810f02ca 0xd021d0c80d1736)))) (q (q (q (w 0xe843e24341857e 0xaba1a0c4910682 0x2d2c3d682c5024a 0xca408783690ffa) (w 0x249c5bd87f4824b 0x1fe41a581251022 0x1fd2092c80d0682 0x204449789270c6a)) (q (w 0xafc07589bd1386 0x1fe409287c5051e 0x1884403834b0682 0x23842ba4125901a) (w 0xad440087ad0c32 0x1ff45ac857b0b02 0x15e4087836906d6 0x15ec59e4341824a))) (q (q (w 0x43c1a086331002 0x160459e4341824a 0x4941a082c50f5a 0x189c1554125821e) (w 0xe8c0894341851e 0x43e0ac810f022e 0x124c1d0c0830235 0x202640481188bb7)) (q (w 0x43a4c1c4931709 0x4943f8834913d6 0x2a3a4cccbcd021f 0x3e45aa49eb89f6) (w 0x2c5ad84890fea 0x112c25680fd001e 0x4943f8834902e2 0x12264cc87fd0c3e))))) (q (q (q (q (w 0x1222547c2d30665 0x203425987210d5a 0x1fe422583c1076e 0xede09287f10692) (w 0x1d7a1e0c6c90379 0x203440385af0cea 0x4943f8844b095a 0x12264cc87fd0692)) (q (w 0x1f6c0a781571685 0xd2422780c10586 0x4943f883b7021e 0x43c16187db0676) (w 0x8d611a81ac8d5b 0x249c3fa848b0d59 0xedc1a584891022 0x20444938bbe8d5b))) (q (q (w 0x242c1db834b0912 0x1ab4134875d02da 0x1f6c1a4844f0182 0x43c16287ad0586) (w 0xd1a087c1250fe2 0x69c15c838d052a 0x2ef416781e7101e 0x16142aa854f046e)) (q (w 0x496317810f0a72 0xb3a1dbc2870535 0xedc46082b903ce 0xcb40878555030a) (w 0xede408862f052e 0xae42e181b50ad9 0xd2c30886190ce6 0x2c62244c62f069a)))) (q (q (q (w 0x15e42c98569059e 0x4944008489076e 0x249c40883690652 0x136414b832d069a) (w 0x1fd4087834b08d2 0x12343fc41258c4a 0x2cb43f88125076f 0xae2092c10f0ef6)) (q (w 0x249c40883290ab2 0x18cc0e3848d0ff2 0x1dec1a58b2d0fe2 0x15665a587ad021e) (w 0x17f407f82d30669 0x1b1c3688289053a 0x151c12381930376 0x20042bd89c50aca))) (q (q (w 0x4943fe8b4b0ab2 0x20143cb834b08da 0x1dec1a683490016 0x2042092c7f5021e) (w 0x136431b8655178e 0x294419a42d38b86 0x156600788050f2e 0x99419c8bc10619)) (q (w 0x1b8c36586eb0376 0x2c2ac820d0dae 0x2e12381b5001e 0x1fe4227848d0fe1) (w 0x17f4005815501fe 0xd2c2b2856905a6 0x43c3bd834d0692 0x13841db87f08017))))))))) (q (q (q (q (q (q (q (q (w 0x22140608811089e 0x1ff415e81a50682 0x2c2bf857b0f5a 0xd241a5846d08d2) (w 0x4943e2828f0fea 0x3e3178b968017 0xc9418f82fd0441 0x1f1414788070572)) (q (w 0x2c4008633024a 0x73440382ea85a7 0x200409287c505a6 0xd02005c4830016) (w 0x2032092c2bd034a 0x2cb43e282d38602 0x43c3bd800b0fe2 0x14e424488008017))) (q (q (w 0x153c11b8ab6876f 0xda431288071226 0x248c00744898c5e 0x15a42b281b50b86) (w 0x12242bc85851002 0x204418a862f076e 0x1fe4234892709b2 0xd2c241848d0fea)) (q (w 0xede00587db069a 0x1dec1db8b2f0fe1 0xede00587db021e 0x12260878b2f0ef5) (w 0x15661a683490a8d 0x200431989af0561 0xa3c403857b16b2 0xc4c58046558576)))) (q (q (q (w 0x61415582e5140a 0x18a415d86550ab2 0x1fc43fe8807051e 0x220c40842e58912) (w 0x1fe45b189271002 0xb04241848d0fea 0xb943e28b4b0f5a 0xedc3fe84890fe2)) (q (w 0x2e1a5800b0fb6 0x5c00a80190e71 0xde449342e5903e 0x9de1368276876f) (w 0x12260e182710409 0xe4a2acc6330561 0xea41d9840b00a2 0x1956315857080a3))) (q (q (w 0x1ab61f284990789 0x15da3cbc6311491 0x6b22bbc5cd0c56 0x91c0dd403b8076) (w 0x203a441c5650ad2 0x10844e349238a72 0x26be081851e9333 0x271e06380cf0d35)) (q (w 0x5400b80190ea1 0xc9448f4a058f16 0x107421380169493 0x2be61938af89603) (w 0x8ec597c2d70441 0xb0c1574b3d8ca2 0x1ffc14e4b4389da 0x2c7e3128b1e8fff))))) (q (q (q (q (w 0xa84145802d15e1 0x248a578c449053a 0x18544d245878b0e 0xb0c33f82e71356) (w 0xfdc1c049238c5e 0x1e44092879e934b 0x1e424d5c57f0af6 0xbcc3ca4b598b2a)) (q (w 0x16b438886a096b7 0x285c2a383e300ca 0x77c134858f0f3e 0x24002817f13d2) (w 0x1e44105818302fa 0x165ad85790b2a 0xbfc57c8aef0f41 0x1e8c0bf86750b12))) (q (q (w 0x263d285790306 0x1e8438d84010835 0x147c2d685890e76 0x18c105818302aa) (w 0x15e40be817f03be 0x9ec36f89768417 0x1e543d282110f46 0xf8c10587950576)) (q (w 0x151c2a284e100c6 0x1e7c00689e903be 0x1400487a70b1e 0x5f40bf85950f22) (w 0x17c2002c5790306 0x16242d487a115de 0x5fc2c7879f0a8a 0x1a042bc818302fa)))) (q (q (q (w 0x15e44f4825f0866 0x2d64002879d0f4a 0x2631989a8800b 0x82e06b80e70e45) (w 0xaba108c7a305d5 0x8440df86df864a 0x269c3aa4711857a 0x159c12f82690b86)) (q (w 0x5fc179879513d2 0x26ac38887910306 0x19c238dc6330f42 0x2b42f783ad0a9a) (w 0x1641bb8755086e 0x27a40ef856904d2 0x1e440c1817d02fe 0x26ac388800516b6))) (q (q (w 0xaac12a82530496 0x18cc3d0828f0bfe 0x26722a6c9b50e36 0xa3c0044671839a) (w 0xddc1af87548e37 0x164031835f86ae 0x5fc0ef844f0ad2 0x1e762bf818302fa)) (q (w 0x1e6c07980df0e45 0x72c10587730f3a 0x30438d87a10dbe 0x1c443c880050a9a) (w 0x9a402c835e8417 0x27a40ef844f0ad2 0x5fc2bf80f10f36 0x1e44002818302fa)))))) (q (q (q (q (q (w 0x30415d87950e22 0x16a42a2435f8416 0x19c42f7879f0a8b 0x9a43aa85d1086e) (w 0x60c0be89e904be 0x1744338454d8c66 0x18cc2a685810f3e 0x141af854d8f42)) (q (w 0xaec3ca87110f22 0x16bc3d2435f8416 0x17bc2d48a5b0f3e 0x9a42e18755086e) (w 0x5fc4f4856704be 0x144d5818302fa 0x1e541af87110f22 0x1e542a6820b0576))) (q (q (w 0x1e44002820b0576 0x2a22002c2110e22 0x120c5ae417f8a72 0x18ac4b141838876) (w 0x1a94032420b8b9a 0xd7e29c8a868423 0x1a722a6c14f0671 0x22aa388c43f0246)) (q (w 0x15fc2b3471b8106 0x1d5624384788e47 0x24020e1c1c3157d 0x1b40894773862e) (w 0x18941b484608f23 0x1e6e2e98baa8f2b 0x22d23cec2930561 0x1e860b8879f8926)))) (q (q (q (w 0x1e9626687a38d02 0xa6a3d3c0830225 0x604002879302fa 0x5f60608986800b) (w 0x26320c0c5d5139d 0x20c08a426f84de 0x22d620285308f27 0x12d2480c6390bf9)) (q (w 0x13845b6496387ba 0x10cc246853092ef 0x26761fb8926930f 0x2712338c6330ce1) (w 0x10b42fa49a98af6 0x122c44a49ab8b6a 0x10ec31089fc93d3 0x14ba50bc4d313fb))) (q (q (w 0x27320bcc1790872 0x273621d86210902 0x1dea543c2c31279 0xd341eb410f821e) (w 0x1dee596810e87af 0x2c7a105c6750415 0x12444654abf8906 0x2bbe2458ba69197)) (q (w 0x1fca464c2bd1191 0x19ec4a347f38926 0x2c7e2bd8996928f 0x267a53dc57b14f5) (w 0x1894590499f8c56 0x2c5e31a8b169643 0x22e2596c4931729 0x162c24448b98c6a))))) (q (q (q (q (w 0x2d662418bb08913 0x70a356c5990d59 0xb143c841c38b16 0x2d6e2bd8a5a8f23) (w 0x204a3eec67b0fb9 0x18bc55848138026 0x248e0b789229563 0x2b5a5b1c15102c1)) (q (w 0x1c44094ad78d02 0x284e1ee8a129027 0x2db62bf8581107d 0x2dee25784b10789) (w 0x15ec29a818d0a8d 0x2e560ca829e970b 0x2e5e0dc805d03bd 0x2462583c005160d))) (q (q (w 0x19ec59f4b9b8cee 0x2e9e13e85f4967f 0x18bc5214bab8b6e 0x28764218a1c9487) (w 0x18fc5d8c62f0c39 0x10cc2468526977b 0x1e344ef8858977f 0x2dc51c4bc18fae)) (q (w 0x2f36002810d0216 0x80a5e7c0f508d5 0x1f025e8c06d038a 0xde448d4bd38b02) (w 0x14235846901ea 0x2f5625685209237 0x3425ebc39508b9 0x346002868b0d4e)))) (q (q (q (w 0x66a353c2cb0f4d 0x6c45e54bd9844a 0x16b20d8c0eb0c52 0x8a62a385430452) (w 0x5c00a80190035 0x22d42954bdb8eda 0x10b4265852c916b 0x12062408b0a97bb)) (q (w 0x2baa585c0cd0f8d 0x8e45974bdf82a2 0x524459813d04ae 0x18c41c4898e8473) (w 0x4c0358ada84af 0x18e4272865c9167 0x2b6e3838380931f 0x290a597c28910c1))) (q (q (w 0x185c2304be18cee 0xf7428e4be38c06 0x144a243dd8a3e 0x266e002899a928b) (w 0x2472401c0051005 0x14345491d800a 0x4600280108d17 0x1a6a347c0050d1d)) (q (w 0x14348469b800a 0x1a5e00286968d23 0x1b6a36cc0050db1 0x1436a46db800a) (w 0x1a5600286948dab 0x85a368c0050da1 0x144f34217800a 0x2ad60028ab493cf))))))) (q (q (q (q (q (q (w 0x2942359c0050d65 0x1454f4a51800a 0x9ae002826a953f 0x29c251ec0051479) (w 0x1451d4a71800a 0x1c2e002870a9477 0x295251cc0051471 0x145784a55800a)) (q (w 0x1ffe00287fe95e3 0x1cc2002c005138d 0x71410249c781ba 0xb143c64be580da) (w 0x258c374872697cf 0xd7e2c2835e97d3 0x1aca5f5c6970db1 0xf745f6ca3304ce))) (q (q (w 0x8b42f74bef8a3e 0x1a2c34f4bf1846e 0x6ea5f9c0670d3f 0x198a5fac6d50d92) (w 0x13843314bf789ce 0x5400b877c97f3 0x17aa5fdc8390032 0x11e25fec5b50852)) (q (w 0x30062218bff8c6a 0xa7a601c5af0be9 0x6045814c05831a 0x81401881fe8303) (w 0x23fe30a88fe9607 0xaca4dac2bf1369 0x186c3068c078586 0x476164811c9813)))) (q (q (q (w 0x2aa2453c68f114d 0x64c14d4217842e 0x302e245890a9553 0x1c32606c0b701a1) (w 0x1722607c4df09b6 0x6fc4994c118486 0x19ca431c2af10c6 0x18cc5d24933864e)) (q (w 0x3a4248845a974b 0x9fc3de40e986d6 0x45c3c54c138b02 0x17aa60ac0c1019a) (w 0x305e2d085a30866 0x1684312858516ed 0xa0c3b64b778b4a 0x306e07281169833))) (q (q (w 0xe0260ec0e30f15 0x287260fc70d0e06 0x35408b4c21831a 0xa7c2a88c209847) (w 0xf441e582870c0e 0x30862d285a107aa 0x153a60cc0631831 0x16942d083690c4a)) (q (w 0x1544179803a984b 0x16942d0821b0a9e 0x1a0c4294c278b1e 0x30ae2c7854e9853) (w 0x11e2616c0cd0211 0x6d41584c2f8916 0x30ce30f88529863 0x1ef2613c843184e))))) (q (q (q (q (w 0x2c640ee4c359832 0x6342be831504be 0xbcc3ea87bd184e 0xb0c61a8a04986f) (w 0xf2c12f818d03c6 0x1ef42be83d507a2 0x1f52613cc27186e 0x9fc61b8c270576)) (q (w 0x6344a485588577 0x25260f081e3036a 0x249a613c62b0cd5 0x18cc2b88c3586ee) (w 0x169c18a8c2710ae 0x168c2d28b53105a 0x305c5fd82bb1096 0x30de1e583d107aa))) (q (q (w 0x30e615d85891095 0x1a6c56d4c37986e 0x30ee319857295b7 0x30f615d86331095) (w 0x181c4aa81850aa1 0x1aa415987d5050e 0x16942d08b77103e 0x304c60c894896ef)) (q (w 0x1ef461e8b77143a 0xc5461b834304be 0x281415d884b1872 0xd0e1e583d107aa) (w 0x18cc2d185a51315 0x212c61c83431293 0x8744c943438576 0x154401d854e9317)))) (q (q (q (w 0x16942d0821b0077 0x168c2d28c3a96ef 0x301a60cc2bb1096 0x1544603c5ff0c0e) (w 0x7740c2818d1086 0x168412f8c19036a 0xd0c13f87bd062a 0x301c5bb4c198b4a)) (q (w 0x9fc60c8c131086 0x30e41a18297062a 0x301e07081128687 0x1aa2463c8c70de1) (w 0xaec42583150c66 0x20b215dc3430faa 0x18cc2b8434388d2 0x214a354c5a30b4a))) (q (q (w 0x304e21c85eb0d02 0x86c14285a10b46 0x20b260cc2bb043a 0xe2461bc377124e) (w 0x30e660c883910ae 0x168c2d384d912cd 0x16945a9834292cf 0xddc61c89670b46)) (q (w 0x18c461b88568687 0x306441c83430c56 0x30660ad814c8687 0xe601c80bd06a1) (w 0x45407080d506a1 0xd0c35440bd82da 0xa3c15f81b08687 0xd0e2c483428363)))))) (q (q (q (q (q (w 0x87442188a10aa1 0x87e2d285a1043e 0x2522240c43b0901 0x21da1a1c3430b12) (w 0x2fd2354c0830926 0xa043b648a19552 0xcca61cc157186f 0x30ee15d87eb04be)) (q (w 0x30da61ec2c5055d 0x1fac61e878b02a2 0x97c19d83050576 0x30de61d82bb0fd6) (w 0x46261fc4ad0895 0xc1415c4c418916 0x311630d87549887 0x87e4218627043d))) (q (q (w 0x311e2bd8c251085 0x45a624c07f0761 0xd3a625c0e3057e 0xea4569899115aa) (w 0x33442f87d495a7 0x207c1ba844f0aa2 0xd5c2d285a10796 0x217e096814486eb)) (q (w 0x16842d18c131071 0x30dc10e821b050a 0x24402b4ad58576 0x1b52626c06b1827) (w 0x247434889970b8e 0x31341be86f1016a 0x6240c7892706ee 0xdac42185350a8e)))) (q (q (q (w 0xa144038597184a 0x1384523821d0436 0xd0c42587bd0afe 0xaec3f58ad5186e) (w 0xc043ea4c4f86ae 0x112c1be8b7b000a 0x207c49383b7089e 0x201c2cb8357189e)) (q (w 0xa1421b85eb0d12 0x168c2d0821d0436 0xd0c42586530a22 0x313e15d8ad5186e) (w 0x188421f897f1241 0x1e2c24a86f112ee 0x1fc05280a700ea 0x1a241d68c4d0752))) (q (q (w 0x86c14284370bd6 0x143c2d185a1043a 0x14441ea83d10ca6 0xaec3f58ad5186e) (w 0x3062053c82d189e 0x30d40534921860a 0x3082053cad5105a 0x2ddc0d78c0b0182)) (q (w 0x181c14787d5059e 0x1ef410d8a79055e 0x2b4c1c586f0835f 0x302c24580d501c2) (w 0xc1419c81550f16 0x1fac12f815b035e 0x30dc142843715aa 0x29c10e82bb0436))))) (q (q (q (q (w 0x6be2458c48814f 0x1924bfc18b03c5 0x19d4429469f8d3e 0x168c21b85eb15a7) (w 0xa1405388570b42 0x87410d82bb186e 0x2b560aa8338814f 0x169c31783290cd5)) (q (w 0x3543784c198b46 0x29c2f38c189843 0x39c53b86f09833 0x1af436a4c3581ae) (w 0x18bc1948994986f 0xa740608c0a9893 0xa3c3ea82cf189f 0x26fc0ad82b9050e))) (q (q (w 0x86c1428c3b060a 0x30ee31a82bb043a 0x30ec0fd89bf0665 0xaec3f580a704be) (w 0xae418283329877 0x314615d87eb04be 0x261a629c30110a5 0xb3c1574c55898e)) (q (w 0xc140a8876d0502 0x1fac12f83330676 0x315e629878b0576 0x53405280e516a1) (w 0x30ec1ea83d10a1e 0x214a052c14f1832 0x2942478531098a 0xcec0a78333060a)))) (q (q (q (w 0x29615d87eb04be 0xac247c0c7114d 0x11a4225844d0096 0x14c426c84ad08d6) (w 0x201c24980fd02f2 0x7ec14285e90bce 0x87410d82bb014e 0x19420bccc3b105a)) (q (w 0x143c0a488530262 0xa14052881f02f2 0xc140a782af03f6 0x31442ff83330676) (w 0x86c2f385e918ae 0xf541e8821d0b4e 0x1f5461d825f0b42 0xaec3f580a718a6))) (q (q (w 0x163c42140a59832 0xa3c3ea829b031a 0x29414380a70f7a 0x742052c0a70b2a) (w 0x2c5a053c04f03da 0x15420bcc1d100aa 0x16942d081ef03ca 0x7ee31281ed814a)) (q (w 0x2a5a0bcc48302f1 0x17a615d87eb04be 0x17a441c816918a9 0x2e143ea81b10f16) (w 0xd5c1b485e71086 0x10dc05383ab0762 0x154009821b050a 0xaec052821d03a2)))))))) (q (q (q (q (q (q (q (w 0x6c61a1884b0f7a 0x1e2c0aa89210671 0x123424888390a1e 0xf541e886530362) (w 0x1fac10d828504be 0x5e40e880530576 0x6c61a1821d014a 0x169c1948ad30cd5)) (q (w 0x215c1eac62f0b46 0xddc43241b18362 0x29c0da848d1352 0xd0c42580a5043a) (w 0x7ee0d881fb1086 0x20e412f8bb70ed9 0xa0415d87eb03f6 0x22cc0e841b18362))) (q (q (w 0x26a41bb8865050a 0xaec1e5821b0a7a 0x29405381b51096 0x10cc0d8821d0686) (w 0x1f542928c1483f7 0x7ac10f8c01089e 0x1540e883930de2 0x305c5dd83b106ae)) (q (w 0x7ec421858f1016 0x29405383d10866 0x6c440f8343043a 0x7bc0f2855283f7) (w 0xdb41ba878a83df 0x210c0f281ef0926 0x15e42bf857b0f7a 0x2941a1884b0b42)))) (q (q (q (w 0xcea10dc1fb0362 0x54415d87eb04be 0x1db40fd84930f16 0xa1615d87eb0502) (w 0x7740c68c530fa9 0x86c12f81b50f7a 0x154a1e5c0a5050a 0xf2c421858f06ea)) (q (w 0x74400981b10b42 0x7740c28343043a 0x97c05281b50f7a 0x1e2a0d8c21b050a) (w 0x20e40fd81b10926 0x1ef448b85508363 0x16942d0821f0c4e 0x14f405281b504be))) (q (q (w 0x187c0f68b7683f7 0x7ee2c781fb10a6 0x15fc3de8c3303d9 0x7b61a1884b03f6) (w 0x6c412f8c390675 0x231a0fdc2bb0fd6 0x7ec3de421b962a 0x2940da825f1262)) (q (w 0x212c0f688430af6 0xafc45441ed8686 0x1fac0a781550f16 0xd0c05280a70576) (w 0x7b43ea833b043a 0xaec3f581b104be 0x29e0aa8c1c814b 0x3d444186970d99))))) (q (q (q (q (w 0x7b60c282a08363 0x1a320fdc4e10a31 0xa162d185a70c5e 0xa1215dc5950bd9) (w 0x11dc41642858cfa 0x54c28f84d909c2 0xe641d284370eda 0x168c2f884150bda)) (q (w 0x20e41a1c0a50b42 0x10cc3f5828510ae 0x2942d085a30be2 0x24437842858f16) (w 0x171432e4375816a 0x30a4142439989c6 0x1a5c54f42858fd6 0x62413281e2874b))) (q (q (w 0x2c41ba869a8797 0x201c02c806100ba 0x2a7c0f04375814a 0x201c2cb8697123a) (w 0xf2c53d80b714c2 0x143e29a810b021a 0x422292c9bf0669 0x151a2f3c0f5018a)) (q (w 0x26a22f4c18f06ba 0xf12346c1b906fa 0x10e43b6480b89ce 0x22a60aa81511072) (w 0x1c7c0ad8a0b06e9 0x143c031876d0836 0x1384523851f07ba 0x163c42185350802)))) (q (q (q (w 0x2942f785891096 0xdd60aa85a10b46 0x1c3408380bb0d21 0x29644f780cd12aa) (w 0x1492287c8070b2e 0xf8c287881f02f2 0x6345c28b5b172e 0x20b400687d5059e)) (q (w 0x212c29a840106ea 0x17bc2c785891086 0x2942d0821d0b46 0x19d442b87bd065a) (w 0x1a0441c828502aa 0x29c20bcc78b10a6 0x434023802507ce 0x18c05080a303c2))) (q (q (w 0x1db424c84e304d2 0x105421b85210a3e 0x1ef4403859702f2 0xa140aa867510ae) (w 0x1e2c42986811072 0x2d4c44c882c804b 0x15fc2f7884b082a 0x16842d180250af2)) (q (w 0x215c3de80a50b4a 0x20e414281550cea 0x963c588530d02 0x94023c4330be1) (w 0x28605285a10b46 0x19442ff83431565 0x148428f84ad09b2 0x105445480a11072)))))) (q (q (q (q (q (w 0x168c2d380250be2 0x1e2c14280a50b42 0x29ec10f402590a6 0x33406587d514e2) (w 0x207c25888070b2e 0x42c08680c113fa 0x2d4c42584ad10a6 0x207a050c5a30b4a)) (q (w 0x18d41b08a19089e 0x1c0c1bf88830a6a 0x2b0c53886c90dee 0x136424c88070b2e) (w 0x28e270882d09c6 0x207c6128a691085 0x28c25883e107ca 0x212c050805f00b6))) (q (q (w 0x138c270882d16a6 0x148428f876d0932 0x16542f78415086e 0x2942d285a10b46) (w 0x55433a885703a6 0x28e42986811072 0x2dec0028925089d 0x87c40f87d50962)) (q (w 0x16c425857b188e 0x2845a9876d00be 0x201c2d28597086e 0x168c05285790bde) (w 0x138c270882d0b42 0x1054290851f0932 0x55405185790bde 0x19d434088571072)))) (q (q (q (w 0x214c05285a10b46 0x168c14280250576 0x963c580a50b42 0xd7a050c4871309) (w 0x10d429440a38c62 0x87e12281e082f3 0xa1623580ff0899 0xaee07a80f70d35)) (q (w 0xd0e37487270965 0x1234294435f89ce 0xf9e1f0834286eb 0x259a287c2c11435) (w 0x149627088570c5e 0x1b623c5c6351301 0x11b240fc309060e 0x124c08b489994f6))) (q (q (w 0x168c34080469153 0x20e442980a50b42 0x20e61ff83c4808f 0x15aa429c0ef12dd) (w 0xe9c45648b3836a 0x30d440443a7804a 0xa3c15f858f074e 0x55c3b643a7804a)) (q (w 0x11c20a84370a3e 0x17bc0ac83a69013 0x2942d085a31012 0x188c012804709c2) (w 0x11c42b85110d12 0x20242f843a7865a 0x2942d085a3074e 0xe9e023885709c2))))) (q (q (q (q (w 0xe9e1d3898b0fd5 0x1a7a456c8090bdd 0xa840f1828b0056 0x201c0ab832f0536) (w 0x1a7e023802501fa 0x1a7c19d826514a9 0xf8c3468a470612 0x210c5c2818d16b6)) (q (w 0x17bc2c4884b0b1e 0x168c05284e11012 0xa6a34fc0470b42 0x210c0c6869f12b6) (w 0x168c40485ef0b1e 0x11c27080a50b42 0x1ef41d387d510ae 0x1a7e0ac8024874f))) (q (q (w 0x22b2403c5f70acd 0x2942d085a30b2a 0x215c1d3804709c2 0x744319821a874f) (w 0x5341578b4300a6 0xf4410e82c3062a 0xd1210dc02502c6 0x9416180a51852)) (q (w 0x1fac0128163062a 0x2dda1d3c3a7115b 0xf541d349178c3e 0xf5603b8c06874f) (w 0x247612282490acd 0x13c03982910de1 0x55c05381130eda 0xcd40238025029e)))) (q (q (q (w 0xafc42e82b5060a 0x20b431a8025051e 0xa1c54940a7874e 0x310242ec29b03ba) (w 0xa7437880c100ee 0xabc1438295038a 0x1a22490c2c50566 0x16842d185ed122e)) (q (w 0x163c0238511014a 0x29c3ea818d1086 0x28d248bc7eb0f7a 0x2a7c069851f07ba) (w 0x21742fc832f04d2 0x215c52389170536 0xe9c41686350b2e 0x29c3ea8047060a))) (q (q (w 0x169c4fb87bd0fd6 0xe9c41686350b46 0x18d40128921060a 0x29c3ea83a7105a) (w 0x27da069c7eb060a 0x313a2cbc5a30b4e 0x165c2d3c85712b6 0xe9c4168635004a)) (q (w 0xcd40ab876d029e 0x29c3ea80d3008e 0xca42d345978fd6 0x53c0ab876d0b2e) (w 0x20b40128047066a 0x1fac05387d5074e 0xe5c23d40a781a6 0x210c2ab85510916))))))) (q (q (q (q (q (q (w 0x168414d8185031a 0xe9c41680250b4a 0xacc3ea82870c0e 0x18d460482c314de) (w 0x29c1d3882d004a 0x165e18280d38f7a 0x22c22d3c2f3014d 0x231c03b829d0182)) (q (w 0xabc15981c5050e 0xe9c41683050c6a 0x29c0128597059a 0x2d822cbc5a70faa) (w 0x122c08b49178916 0x30419f80251243 0xc5c42b895b053a 0x20b401282c301a6))) (q (q (w 0x1f542cb80a7074e 0x38446340d38b4e 0x9416682af038a 0x22c219fc3150c6a) (w 0xabc0e288c700ee 0xc5401282cd0c6a 0x34c1d3882d067e 0x302c3b64077814e)) (q (w 0x11c012814f02ae 0x7f41438934814f 0x29416281c51172 0x2372069c02500da) (w 0x10541d5433f8886 0x26c0708b6e8b2f 0x87424588a30de2 0xe9c416802507a2)))) (q (q (q (w 0x534091807709b2 0x1364182869f0292 0x5843b6409b80ee 0x1e407080bd014e) (w 0x300445184770de2 0xe9c41680250916 0x3082053c07709b2 0x58210ec02501c2)) (q (w 0x26c053416182ae 0x86a04dc7eb0f7a 0x1de03b809b09b2 0x9416580e3122d) (w 0x26e03b83a7105a 0x245c06080d30439 0xe9c4168025058a 0x187c2a8407780ee))) (q (q (w 0x26c03b87d4814f 0x20b4292880880ef 0x15fc42585ef16a6 0x16942d085a30f7a) (w 0x11c03b8579014a 0x35448b882c8137 0x55c28f86f10a4a 0x10dc103876d034e)) (q (w 0x210c2f78083082a 0x25245f2884b0af6 0x2942d085a3058a 0x11c03b8579004a) (w 0x422012c8ad0136 0x782023c05d01ee 0xe040228077809a 0x2960258c0c8137))))) (q (q (q (q (w 0x34e087846b08d2 0x86e00f818f03c5 0x78a10ec4ff17c1 0x3fc19d43a7805a) (w 0x784082833a87a3 0x16861be846c8a4b 0x112a2d1c2bb0d36 0x1bf41e283610932)) (q (w 0x784020846c8b4b 0xcca0dcc1b906fa 0x150a2d3c6e505a2 0x1c341ac844b0d5a) (w 0x11ac23683fd093a 0x169c2fe859f07a2 0x32c2d186970d22 0x127629a81b9018a))) (q (q (w 0x127624e83d116a9 0x1a7e1ac8a5d0895 0x1ab641e8ab11075 0x167c10a86d70bf9) (w 0x26a41ff85ca8daf 0x28dc5ad81d5132e 0x1bc652b873d0e92 0x1b641e284e5148d)) (q (w 0x7544cb859b0b8a 0x1cf43788a3716b6 0x98413285a30d2e 0x32c169876d8d1a) (w 0x1ef629a869f018a 0x12cc3eac49b0bf9 0x168c34b872b0b4e 0x192c0eb89968fd7)))) (q (q (q (w 0x12cc39086e10b36 0x11ac2368b2907fa 0xa5c3f580f50bce 0xd7422683e10692) (w 0x75e3468535089e 0x22623f5c3011099 0x544033480986fa 0x210e18087be905b)) (q (w 0x2ca41fe8a2b16b5 0x179c235846d03b6 0xf841a4876d01ea 0x179e227835d089a) (w 0xe920ebc1d70fd5 0x213c07a80f7148e 0x212426c84ff08d6 0x10340488392874b))) (q (q (w 0x2132425c3ad0162 0x20d40b483a51682 0x75c13485e70ed2 0xd742268349095a) (w 0x1cac25941d7889e 0x11b423482bb1652 0x113422783e10692 0xeb42198494874b)) (q (w 0xef42594857875e 0x12cc1de83809133 0xaec383872b115b 0x215c02c810901ee) (w 0x22c607e846506ee 0xd241ab8447074a 0x113c1ae844d07c2 0x75e0eb85890ab6)))))) (q (q (q (q (q (w 0x147c463c9a508d1 0x179c0ed864b181e 0x43422683e1152e 0x3d415d87070d22) (w 0x55408380f70692 0x75c2f3c44f06ba 0xa5c24e81d79086 0x1da3dec1d70f7a)) (q (w 0xaec34d846d00ba 0x11b41fe809a80ef 0x1dc38383d108d6 0x14a246ec0c50196) (w 0x13640af89178016 0x1fe423484ad0866 0x24d646e834b144a 0x13fc194867b0cdd))) (q (q (w 0x82a4a4c8590b9a 0xc044a449678652 0x259c41a49498fd6 0x291c4a4883b107a) (w 0x11a41c083bf0daa 0x26066088a8a92df 0x1ab24c2c81f09ce 0x1b52356c0251292)) (q (w 0x167436b4949930a 0x262c4a486ac9317 0x1c1c3a4896f09b2 0x1a6c34886970022) (w 0x99406280cb052e 0x260436a494984c2 0x17dc32f496f8e86 0x1d241e28c110d3e)))) (q (q (q (w 0x17ec34f86e69303 0x18ec2e482d50e82 0x1ae436d81211516 0x1ab42728a2d1302) (w 0x42c26c83fd065e 0x3dc02e846b08da 0x98413280c51292 0x136448b4121926a)) (q (w 0x11a4256843302ea 0xd2c51287f90eba 0x1ef449a82690242 0x1a7c3b6412183ae) (w 0x32c5e48535093a 0x12bc38642d5818a 0x11a41ee851d07ee 0x284c290449d8a3e))) (q (q (w 0x137c60786ad96f6 0x1a44008898b093a 0x1ae60aa80f70576 0x42c26f805d15b5) (w 0x55435c846b08da 0xa5c09082d505a6 0x210c0eb80c50196 0x2dec51483c48243)) (q (w 0xff456d41d78d36 0x29f216ac0c50196 0x289c10f41218242 0x147c31d830b0206) (w 0x10d4580825a8207 0x524296866f024e 0x5ac27f867f118a 0x8fc0de421f804a))))) (q (q (q (q (w 0x1b8212dc1df03c6 0x12cc1d2872107fa 0x113422783e11652 0x41c15d8b7a8cff) (w 0x1d76226851509be 0xaec34d805d0211 0x1ef602681de8edb 0x231607b805d08da)) (q (w 0x5dc34284cd1711 0x1fa44c78342922f 0x19745078662926b 0x3c3f7893516f6) (w 0x77c0da81b70ac6 0xde45838023005a 0x11a41a580f701ea 0x1fa4226844f07c2))) (q (q (w 0x3d4583493588d6 0x11a44a4c34b01ee 0x6d42ba498187c2 0x8c01681df0b0a) (w 0x1f9c31985391302 0x27de3f2846906ee 0x113c4fb828f1269 0x1b5249ac46b089a)) (q (w 0x78c11f86c904ca 0x8c01681df04b6 0x3dc5408a471302 0x1c3c38288ac93ef) (w 0x96c0aa86c70d9a 0x2604011802d14b2 0x22b6147800e8e1f 0xcbc3318a0f90b2)))) (q (w 0x77c0f181b50ac6 0x2c1c011802d14b2 0xc0438783e10696 0x113422783e1126a) (w 0x11ac07b80f508d2 0xe1f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,127005942497455),(5,1777731),(6,8412530502476195242009),(7,17114218662),(8,1805979735667294212),(10,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(18,235),(25,1044953874766020741),(28,896324638145159302),(29,604186074354943536044875022504),(35,391835709247488007),(40,72241878047170970334658756),(59,8295763045718276325522842784514052),(62,828755250437587089),(77,98531291680769657035685929),(80,1013430876867526816),(81,130857387729111),(82,21460868502577773818322948),(83,9335115478367811158180),(94,7969889740290744451206),(104,19949194593122984313012228),(105,3468379727613890043908),(116,120960574496901),(129,3545991370447754962224260249163822806729957399),(135,548888),(142,7969862734087149789317),(144,54710091912000628987699225),(146,125906229469332),(148,1126021967399051411),(176,436884902143926289),(188,8302034753247350358161),(190,990910679572062229),(191,140203236565207),(192,9408979023553231331518),(193,125908511531156),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(206,9261094286851111723156),(215,8560257638483614703761),(216,141574580437447695475963824553650510938116),(220,3837386685925183266823),(221,1324083581899038726),(222,1324114368627269638),(225,1108012515215138985),(235,17614319707707675723291174294605840388),(236,1643869942170574854),(246,11073396756),(247,8707894634869595381927),(253,572010485164728400),(261,140204712976574),(264,15089544747482167164932),(267,4649056922773817245740),(269,3837377657284981858309),(270,17114833121),(271,1148541614803132606),(276,13429698115553714602052),(280,1153052362061512877),(282,810740302977540228),(284,70730351792704423048978580),(299,1040455223679320279),(301,88859885123832280323784710),(309,32038895664264827462058000),(311,7674633757517434462344),(315,1053948428160475305),(317,1139539361538703520),(322,3468402264857574121497),(326,1751932144374407186),(328,14429888659),(343,12752191654),(347,382835107532316694),(349,15089828501747556081668),(361,1482819),(362,252568483138699707912049303558),(366,1126021967399051474),(368,9076897086833086128283),(369,140204712845502),(370,981901280825409620),(371,15705055406),(373,15704957102),(391,128655814025388),(392,1148546560793501868),(397,9408979016953410027680),(400,9408893446910618443912),(401,1148553160883421371),(403,140203437580460),(414,9445602261634255282336),(415,14429618323),(416,1031425481885646996),(417,32040076413534073967444034),(419,80273342496835),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(431,2576128491969815615468933743214658),(432,1459221259950268420),(442,8302034753247149424800),(447,1468220762757849094),(448,1468229558850871302),(457,1035945575865442438),(460,572024229798355023),(464,972878685924491417),(466,29017429787064378566279172),(467,3837233542096905895941),(475,572013784035156047),(480,1787985130246430726),(482,15053020595190753755202),(484,112709740839044),(485,3837377666631099293704),(486,113809252466820),(488,292760365736058901),(489,120406322233476),(490,828755250907390085),(491,224307217989731),(494,53332622811168),(499,32040076413534073967386690),(501,1153052362061488304),(502,633896030576569881606447734944),(512,3837386691975785865248),(552,454914145603756037),(557,990910679573102740),(559,8560329682881567031432),(561,9261364524272049627284),(571,122060287959238),(574,15101255887),(576,1139534415213011140),(578,135255165436070),(580,1040432680737775752),(583,210469755910001258964296187908),(590,980480551227332701892322541600),(596,135254628827351),(630,113260906021007),(647,1153027619291472032),(658,31434469602905265436565525),(667,1053969319149895852),(669,15436906723),(674,1067410293070250020),(678,88515048620080),(681,1062977070777794724),(684,1040435979876712614),(695,131404995559591),(699,1148545463832068262),(707,127008962560169),(715,972886384317628497),(720,56630687481863),(721,123616465476724470424158212),(722,8275485591804860788177345702281220),(723,14905261974123822055442),(725,200118431940684),(726,200118431744044),(736,633901471222454571343560442028),(740,1648378493358686254),(741,1648386740299874350),(749,1013411082570825881),(751,1144045712428351662),(755,2109620691987370612871331911507988),(756,3837377684775725506565),(798,1819523526945357882),(805,58830852235300),(810,9408911461862038323398),(823,1153061708313116862),(824,1071984270167023791),(831,2150173131189818190109711517515780),(837,1751936540138848260),(838,463926292795170823),(839,1769950938648330244),(840,1787965337157812228),(841,122058542899360),(842,1751958533056086060),(843,1823994134176776196),(844,3318039),(845,1842008532686258180),(846,945855437886095507),(847,468429893161099341),(849,3318025),(850,3350793),(851,815244452025278612),(852,123707407540377),(853,17248010304),(854,1010191112170141291144915992608),(857,262470492037476332793191841836),(858,3350807),(860,16118654228997379007134762639298805764),(862,3252517),(863,3285285),(865,3350821),(866,3186983),(868,3252519),(869,3285287),(871,3350823),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,1801498681397379090),(876,1819512527466643500),(877,1842030525603495980),(878,3984965149810598518789),(879,12349464742),(880,14352044320389790793794),(881,1769946542883889170),(882,1819486138784964626),(883,14499618272979467206722),(884,14794766178158820032578),(887,3350847),(888,1010197157057574858760332386345),(890,76774722528260949912895504),(891,3252549),(892,3285317),(893,3318085),(895,3187015),(897,3252551),(898,3318087),(900,14942340130748496445506),(901,25389877416324768745963524),(902,14610298737421724516418),(903,31905143272497996687267312564569317396),(904,117110136275091),(905,3285329),(909,101166412406932),(910,3318109),(913,495452590436589606),(916,80273342496875),(920,756685010740740136),(922,1026900988382969956),(924,954843394345042004),(927,864771401797632064),(930,138548264091780),(933,1143994578694602878),(934,963850593599782998),(935,1035908187637710950),(936,684627416702812184),(938,1108009218291196114),(942,2150175607069896760870261315764228),(943,9445881522748330426588),(950,1012661248707172562111654150148),(953,9445881489759491399840),(957,5704802357),(958,1008886589873487968),(965,123709958054101),(968,761196308224704647),(969,972870438983245972),(970,1031445275242807444),(971,15503909077),(972,810728206269186100),(973,1153061707910340784),(974,1107989974488645798),(975,1153045214430232729),(976,140752589652121),(977,139103322210457),(978,16980385945),(979,828755250907390100),(983,54429382639636),(990,3837242545447534395399),(995,3984965149811403989012),(1002,53882311630898),(1006,9408979012007151444116),(1013,15436521574),(1017,127008693756039),(1019,3984965149812410720297),(1021,468429891147571241),(1023,262463237560086321246666539012),(1025,262463237560086321248075939846),(1027,554003234286264358),(1028,56631627538439),(1029,1010197459362780703868869771330),(1031,1044962122311188649),(1033,8523422683936004055175),(1039,14905541226988472623148),(1046,653651987263137681299793297412),(1052,123314529255307582965866562),(1057,12148080680),(1061,4706088545150464891001834642219144),(1065,1031445275444158597),(1067,70125593698984025629327496),(1069,56631359103055),(1070,74355948137451205400272932),(1071,104464343220365),(1072,46732801359897),(1073,9408893424370630099113),(1074,1013428676703101064),(1075,1013432525396541492),(1076,108312969494662),(1077,9445881522748330311893),(1078,9002984002601855647877),(1079,130304208306228),(1080,130306355789908),(1081,9445872512251077689564),(1082,138549270413376),(1083,1013428675763445896),(1084,495453140528439366),(1085,977380085454241844),(1086,35736879628305),(1087,968365188880334983),(1088,17114267814),(1089,88859885128367218314510342),(1090,17114267826),(1091,1049444273005002792),(1092,1049431632111239192),(1093,9335151507164830122180),(1094,977386682524008512),(1095,101709120864280),(1096,118210252177586),(1097,864792295471300672),(1098,127008090284242),(1099,1108009217821393049),(1100,1567305453124837452),(1101,1139529467276443853),(1102,977386682524106816),(1103,1144033612632408160),(1104,2150185499406392676243147325759494),(1105,122060287959175),(1106,1026943867390058592),(1107,2435078316766309433348),(1108,1013411081966788756),(1109,101165338624136),(1110,17114243238),(1111,990910679573176468),(1112,21194137887087461830310050987996463217170375147524),(1113,752161617890566214),(1114,9445746396616225054880),(1115,140203773083820),(1116,968375086901174407),(1117,118210855846020),(1118,135252279705663),(1119,1148524020200972441),(1120,140200484733106),(1121,104465954054279),(1122,3837314603041572462599),(1123,12027736554903505084422),(1124,1139510222869659781),(1125,125908376821907),(1126,84122639433780),(1127,1139529467276443796),(1128,101715093651496),(1129,1841985443277717510),(1130,1053947328648847525),(1131,101715094102056),(1132,1108004270019068039),(1133,115460667506835),(1134,17282032966410737762718691202156404757),(1135,1745043),(1136,1040440927678963844),(1137,1071984270166769830),(1138,104465954103465),(1139,1031425481885761669),(1140,15302303844),(1141,6641553030194527731764),(1142,468430992873914404),(1143,123709555400902),(1144,69825498669118),(1145,950360687787524228),(1146,8560118007651766681736),(1147,140200082030758),(1148,9445746397716005191887),(1149,1144045712428294318),(1150,9445804950007913750725),(1151,1153060608667254963),(1152,69825565777970),(1153,9445872504002324045993),(1154,118209849475238),(1155,869295894495019144),(1156,118761551667348),(1157,972865490711117969),(1158,574469467454236214166309511188),(1159,972878685320454277),(1160,9371954918370892693659),(1161,1044961022799683748),(1162,74357940935341590908985522),(1163,139103322226881),(1164,9445881522749001547998),(1165,17614360265099242864697709635766894596),(1166,468430992672546863),(1167,139103925870766),(1168,968375085693083796),(1169,1148546562941001881),(1170,262473514794756239832709087236),(1171,69825498636358),(1172,16980336855),(1173,76473561146694288360972484),(1174,16980459694),(1175,9076897091229387759764),(1176,3837377660034230853670),(1177,77078245480485830585467052),(1179,77380034150470326601253037),(1180,633901471222454571343560704204),(1181,140204578291884),(1182,1153050160420815008),(1183,114905475416096),(1184,184665178586136593),(1185,74357940935341591244529842),(1186,314473646127153998484904353836),(1187,1148541614803321039),(1188,247614304797877565876598923268),(1189,105011884277870),(1190,8254824468),(1191,88512363921416),(1192,140202498285778),(1193,936845489248239752),(1194,382835108740366361),(1195,9335097462319832473764),(1196,13221142548),(1197,69825297104947),(1198,53332018831428),(1199,9408965512754617868478),(1200,1053966021554659518),(1201,1567303803656110161),(1202,8560320698775009263749),(1203,17114833127),(1204,238708374114467845),(1205,135252682407987),(1206,7674624745369370738828),(1207,8032148671856337681366504849129516),(1208,9371909852130196578344),(1209,9224480056518695886995),(1210,1040437078246555688),(1211,4685909894469454929945),(1212,1139529467276443801),(1213,104464343261326),(1214,118759605084308),(1215,3837161484502867968005),(1216,247616421045323247577817341956),(1217,123707407409300),(1218,549957119701172210641203032638279221911596),(1219,1153045214430666912),(1220,486445941139071012),(1221,219909506629650),(1222,7674638264415596716168),(1223,69826371084375),(1224,118761685827731),(1225,12953493678),(1226,9445881521099733999806),(1227,495453140528439334),(1228,1071978770998018193),(1229,314470321470415540720478142508),(1230,572010484829134927),(1231,140203236540585),(1232,9445872500154570481824),(1233,9445746394417134690464),(1234,1468229559052197894),(1235,1071953480082833553),(1236,56631627399206),(1237,9445872504003465158832),(1238,127005942497415),(1239,3579091732646768861193),(1240,999903582626250897),(1241,936845490254913671),(1242,135252078354585),(1243,127006345199797),(1244,13355434071),(1245,14831755284),(1246,9002839869819446468756),(1247,12349390911),(1248,12348547111),(1249,1148546560189440172),(1250,468430992873930790),(1251,7859069662060277170216),(1252,1148546563343655089),(1253,1040455223477846152),(1254,1139534415213011092),(1255,139103925969070),(1256,55528894382121),(1257,9445881518900173586611),(1258,9076870068535266418886),(1259,1040455223477338247),(1260,9445881518899099844780),(1261,17114267829),(1262,77380587570812985120686244),(1263,17114243225),(1264,9003002017000365129797),(1265,743151119899574340),(1266,9445881522749001416894),(1267,3173137230899041058820),(1268,127008023134361),(1269,9445881522749001441487),(1270,53332421550148),(1271,572010485097603104),(1272,3837107435808439205893),(1273,1153061709319692478),(1274,1148557008100319422),(1275,1416238894521019099867199541717582060886106135),(1276,436900847009046560),(1277,140204712845505),(1278,1139531666433941652),(1279,12818325536),(1280,32039965719555534293139522),(1281,10805051408),(1282,981897982155882520),(1283,981897982156210240),(1284,1144034165945630846),(1285,936845490254913669),(1286,9408979023552426025150),(1287,138550613164158),(1288,70730204146703035830247557),(1290,4021795574921199894572),(1291,139102651064468),(1292,135254830145749),(1294,1026940575633997924),(1295,118761685901510),(1296,96767761850501),(1297,69827176046639),(1298,6174711875),(1299,69825296998447),(1300,55531511914573),(1301,4021795574921199894577),(1303,81915763957768),(1304,1148555359436914878),(1305,32039854998555396720312336),(1306,1824002384541089808),(1307,200118431744049),(1308,3099395315889445421062),(1309,25389877416323669033009156),(1310,3431436709216217350150),(1311,468430992672219143),(1312,1148557009711120606),(1313,140754603188446),(1314,3837377657284981891077),(1315,69825297129531),(1316,139103925952693),(1317,140202632470741),(1318,1040445876421034120),(1319,1040440378728259720),(1320,32038858743756181790359570),(1321,139104261415079),(1322,4021732513529488326700),(1323,468430992873758767),(1324,382828510462550021),(1325,486445941273698340),(1327,1153039714992767040),(1329,1459212464192790532),(1330,138553432137854),(1331,9445881511203122577584),(1332,486445941273698372),(1333,184724061036560),(1334,468429892825489444),(1335,118210453553333),(1336,17614157431096058850378155918396276740),(1337,17247526976),(1338,12886384704),(1339,972878685320454279),(1340,118210252128422),(1341,56631627014151),(1342,1482816),(1343,4021809092317285990449),(1344,8523702366),(1345,74355727109816730387775496),(1346,9003002017000365523125),(1347,1153050160420618393),(1348,140203236540631),(1349,69826370846779),(1350,105011884277854),(1351,67624327667760),(1352,127008023109777),(1353,135252682358823),(1354,8634058129426028748932),(1355,53330676416537),(1356,1837529677708247086),(1357,1026917481862799460),(1358,1148553160413692070),(1359,14905446628855839596585),(1360,77380661434359820412764332),(1361,571992890025566240),(1362,1108013067185963183),(1363,981902380337037398),(1364,55528894382125),(1365,140203236507863),(1366,9408947493957323702462),(1367,118761685926023),(1368,1148557008905683125),(1370,21103644601263457654040081686669410348),(1371,9408947491757964665004),(1372,1819515279198765102),(1373,8560329700476840444040),(1374,113809185407112),(1375,125908847091925),(1376,122408425186410819356295234),(1377,119688342092277903713206338),(1378,1108013067185807526),(1379,1108010317802823878),(1380,1004420928095387712),(1381,74357498236003469619675302),(1382,7674633752568625479820),(1383,8560262142083711697029),(1384,1108004270019068111),(1386,436884902143983641),(1387,626467785988668793330532401328),(1388,73752444949314404689027219),(1389,30830486412040401280090116),(1390,1153061709319676109),(1391,936844940499099788),(1392,1153061709118619823),(1393,31435871794158843363450912),(1394,1468220762757849127),(1395,12013486178),(1396,1765480330611507246),(1397,35737148063761),(1398,9076653869361316356265),(1399,127008022667411),(1400,230282539526695490887193124870),(1401,1153045214162182304),(1402,8191282198221545406598),(1403,1035950524204638342),(1404,9445881522748464644268),(1405,9335178535360133865692),(1406,1153060609606852828),(1407,9445777926760882086064),(1408,1053966022494265479),(1409,8560118009301034123397),(1410,950343643813716100),(1411,30225949706249592599789572),(1412,631423777164660390964994629766),(1413,32644834507272614469509145),(1414,9003002020299101733012),(1415,9003056068993060610221),(1416,756688860038086696),(1417,9003074085041173471396),(1420,12752191527),(1421,50583239565337),(1422,2211040168855196347782115659120706),(1423,60480052568102),(1424,1031448024491663570),(1425,1153051262550024368),(1426,1153045214564909216),(1427,140752589611168),(1428,52232909922324),(1429,46733808017433),(1430,125909182128261),(1431,46733204037657),(1432,15101255873),(1433,75566940623003906559590578),(1434,9003002018649834406021),(1435,1153061707239112879),(1436,1153045214564942039),(1437,120960776315013),(1438,633901773896676369865131942062),(1439,9408852909568585629841),(1440,9335065933273747423377),(1442,9076870068535266394319),(1443,1148545463832297679),(1444,999912929481842848),(1445,55529833930793),(1446,1153061709118496990),(1447,69825498636355),(1450,5839020054),(1451,1153061707440578750),(1452,125908511531215),(1453,59380540940324),(1454,1031443076219551892),(1455,70126147096801536703266948),(1456,972878685924434068),(1457,292768063391211537),(1458,118210252030003),(1459,140754602811582),(1460,1013431976714764448),(1461,9335065929974743187604),(1462,126459138875433),(1463,118757524668561),(1464,9335151507164830122148),(1465,1153045214564942040),(1466,9445746396616225063007),(1468,139102651064525),(1469,123314344747336099095494722),(1470,1044953874698895496),(1471,972865490711117959),(1472,118761685901447),(1473,15101255815),(1474,463926291520200745),(1475,8302034753247350726816),(1476,1153045214564941984),(1477,9445795942808658911401),(1478,184665178586120209),(1479,604181238061297200769406279688),(1480,9003002018649833898131),(1481,9445804952206936891567),(1482,454892702778163205),(1483,3837386660635610390535),(1484,8302025743848535875744),(1485,9408979023553500029150),(1486,8560262142083242205337),(1487,1071984270166909094),(1488,1013431976446263501),(1489,1108007568822436055),(1490,127005942497449),(1491,9445795942808658747537),(1492,923334691372802184),(1493,9445872504002324045969),(1494,9003074085041173471445),(1495,9335151498367663227076),(1496,9408965511654300860594),(1497,9445795942808591663279),(1498,1044953874564677768),(1499,53330676416529),(1500,135252279607443),(1501,1044958823105200264),(1502,9408979022453182972082),(1503,1153045214564942037),(1504,138546921242648),(1505,1139539361538506905),(1506,140204712960220),(1507,140204511707358),(1509,7859141737249454194841),(1510,25390246427772384673071110),(1511,51682885181459),(1512,8560118005452407775367),(1513,1144006672785416293),(1514,121502545084448),(1515,73752592523266994566897812),(1516,10773348927599706152964),(1517,981897982155816976),(1518,1153045214564819104),(1519,35737148006417),(1521,1022438075987951764),(1522,8560118009301034016903),(1523,138550881624088),(1524,262471399174598938578800705602),(1525,262463237744553761983627837444),(1526,17614096561584327188230061121174118446),(1527,144295842370696156140246925981062556663840),(1528,1071984268623061157),(1529,19948751844240868136501252),(1530,32038674249289998237229062),(1531,572017631654699070),(1532,572017632325853246),(1533,1008926177124515936),(1534,1153060608801571021),(1535,122060287959250),(1536,122060287959187),(1537,9445872504003733618864),(1538,454892702778335252),(1539,828750302635163781),(1540,116011430297753),(1542,19949194593124084025966596),(1543,119687567288493311217205314),(1545,891803995416363143),(1549,972894629849727129),(1551,262474119257666047147430658054),(1553,972878685320454291),(1555,9445881521099197178046),(1557,1099008066820260036),(1558,382835107062530056),(1559,1108007568553951385),(1560,1107989974287269927),(1563,1319612968828518444),(1566,104464947396761),(1567,14831755332),(1569,135251876954175),(1570,1108009218291196083),(1572,140754603163873),(1573,118759403815065),(1574,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c0f082090379 0xf4249ac25b17b2 0x3dc34b8a47153e 0xc341984a1381ea) (w 0x2f640cd820d0412 0x6d41808a0e8413 0x29d4509820903be 0x4437586c11316)) (q (w 0x3fc080868f0d2e 0x48414b870f0196 0xd2c23580f701ea 0x2dec28e420988d2) (w 0x8261798208841b 0x3d4198c349160d 0xd0c2738a0e8e1f 0x6d428a830110a2))) (q (q (w 0x8c01681df0692 0x11c1f0870f14b2 0x1134090844f1652 0x22b43f74a0f8412) (w 0x10d42c783ac915b 0x249442088370ed6 0x16403080630a2a 0x424083837707fa)) (q (w 0xd241f08a0f08da 0x11342278b2906ae 0x12ca507c2090242 0x1a2c3908691181e) (w 0x32c06280111316 0x1a2e24c829701ee 0x1c8654f83070669 0x286e2758a7507a2)))) (q (q (q (w 0x126434583b50962 0x262c39680ff0412 0x31434786970022 0xa5c07b8a0f0196) (w 0x28b607b870e8d17 0x262c39680ff1435 0x3dc34786970022 0xee41ed8521052e)) (q (w 0x1a2c2258a2d076a 0x31406582090242 0xb4c1798a0f01fe 0x1a6c5ec88c485a7) (w 0x2312345c6c300ee 0x262c35f80110336 0x158c32f419b841e 0x2a7c19781df0c76))) (q (q (w 0xcca31dc6c117b2 0x169c2b085fd0cb2 0x1a5c56d863b03c2 0x1af44b7463b87fa) (w 0x8941308bd9065e 0x18ec1be88c50136 0x1c1c23683fd0216 0x17f204dc19b0d16)) (q (w 0x14942d386590ac2 0x1a5c56d87210672 0x149604d805d020a 0x66c39984eb14ea) (w 0x32c0628b550d16 0x11b41fe82970242 0x283c104849905a6 0x11b41fe819b16f6))))) (q (q (q (q (w 0xb4c5aa868b0412 0x48450780cb018a 0xee42d24561852e 0xff429243b989d6) (w 0x3145aa819b08da 0xff40cd83b90196 0x2d54345873308da 0x82453a80cb018a)) (q (w 0xa5c0908a0f05a6 0x1fb40128ab08337 0x82427087ef09b2 0xf6c1b042098336) (w 0x66c10481550a42 0xb4c5aa868b0dfa 0x48450780cb018a 0x4862b0844b052e))) (q (q (w 0x66e0ef8bd903c1 0x2c1a090c2f30241 0x484421420987c2 0xb4e0118b068243) (w 0x4241fe80231249 0x8c08643b988da 0x11343ae851509d7 0x2ca41dc4525889e)) (q (w 0x113422783e108d6 0x169610e87be8ac3 0xa8231dc6ad0789 0x1cb63e186ad831a) (w 0x1b944c785631261 0x1d761e18a47153e 0x1ab4421c8850fb1 0x17f4143872d0eba)))) (q (q (q (w 0xef424d8adb0a6a 0x1cb61a586970966 0x1d7633d84ff1711 0x113c1f080f70e59) (w 0xd2c3b6872b089a 0x260423580f508d2 0x1cb6226844f08d6 0x1f5c3e6821d0fb1)) (q (w 0x231615087c28edb 0x27dc507c5630cc5 0x11a419782a10eda 0x113c226846b118a) (w 0xb452c81df03c6 0x113c396835d0046 0xca433d89948e5b 0x210c3ec860f0c2a))) (q (q (w 0x1f4c3e187cd1426 0xb3c39680cd0196 0x484234834b08d6 0xbec3eb460f81fa) (w 0x210e00c87988e5b 0x11ac4c086ad0e59 0x1cb2462c44d089e 0x12ca462c8c5019a)) (q (w 0xa8439649958786 0x284e1bc86b293ef 0x32c227802d13ed 0x183e090860f118a) (w 0x113c1a487d30cfd 0x2c2c2cc867e918b 0x2316462844f0692 0x11c3e9870f0771)))))) (q (q (q (q (q (w 0x119c1d2470f8692 0x167414585fc874b 0x4242b082d30b3e 0x11c462870f074a) (w 0x113c1f083491652 0xe96090860f089a 0x1f4c15d880b0ed9 0x98429a896e8e1f)) (q (w 0x207c38783d10d3e 0x1db41e584e509ce 0x3dc08086970d22 0x3343e987c5018a) (w 0x2316272876c8e1f 0x99454f89850ed9 0x1c242d180770e82 0x1f4c3e283c50dce))) (q (q (w 0x53c5a04077918a 0x174134810b0eb2 0x1a7c29a82d511ba 0x1c3c23683fd00ee) (w 0x31426c87d7099a 0x1de06687cd0f8a 0x276216ac6970dc9 0x245c3eb46e585ee)) (q (w 0x1f3426c80770f86 0x2d043ac4077819a 0x57c1e882690e1f 0x23163e687d7099a) (w 0x57c04d80630e1d 0x13343e280770eda 0x136446287cd0fae 0x183c3e180cd018a)))) (q (q (q (w 0x1cb41d280cd0242 0x1de09083a5019a 0xb3c440835f0fb1 0x1c39687d301fa) (w 0x11341f0860f1652 0x113c01681df036a 0x1dc03081210196 0x32c227802d0542)) (q (w 0x40c5fb400780ee 0x82c3ec40778cba 0xffc3e1831500ee 0x1bac2f387d1134a) (w 0x260448d870716f6 0x3dc07a82bb0d1e 0x11ac3e984690696 0x1f5c25884af089e))) (q (q (w 0xbec3e14077889a 0x1dc52c81550137 0xfdc28f40778fae 0x3fc15d83c50207) (w 0xd2c03b80cb0fa6 0x25721d2c46b08d2 0x27e41d285e786b2 0xe96235807701fe)) (q (w 0x112c28d83db160d 0xe9449a837916f6 0x1a3c34b86c70d82 0x32c07f81010576) (w 0x3dc07a87d300ee 0x1de234834b08d6 0x246c1fb89af04b5 0x1a3c2cc8b7b0d8e))))) (q (q (q (q (w 0xd74585818d0576 0xd2c23580f701ea 0x12c4257844f08d2 0xa821d2c0cd089a) (w 0x183e4a4851b805a 0x113422784b1074a 0x11ac2348077019a 0xc5450687d680ef)) (q (w 0x42c31581550f86 0xaec2d1805d0fa2 0x136460783c50d22 0x13843ec84db09be) (w 0x1f4c29280c50196 0xe962f387c500ee 0x290a2f3c1550a41 0x1f0c3eb86c18cf2))) (q (q (w 0x2dec22583db0bce 0x3141d2868b078a 0x1f4c3ec85250196 0x138426f84d90f8a) (w 0x1c090807709b6 0xa1c1678884874b 0x214442a85fd0d82 0x334292859f0b3a)) (q (w 0x136427083a50ef6 0x3f4090800700ee 0x1de0c982a0800f 0x1984331849b1071) (w 0xaec34b83a5903e 0xf84066835d00ee 0x2522345c0f701ea 0x1f04345851b07c2)))) (q (q (q (w 0x1eec3d687ab0b4a 0x1ea4066844d089e 0x1c090846b08d2 0x1c3e17d87be8d83) (w 0x1c3da80070d82 0x41c022882c8d83 0x1a9415d846d0212 0x16941af87c0905b)) (q (w 0x113c1f087bb0f5a 0x1b0459487b5089a 0x48400387a9019a 0x16960aa849c86bf) (w 0x1f02360c94d0cb9 0x1eac18a86c10416 0x2dec3dc83ff0b4a 0xd7415d86911236))) (q (q (w 0x11a4257844f07c2 0x3dc07a844d0f7e 0x3341af852508d6 0x4843d687bb0f52) (w 0x11ac234860f000e 0x113c1f0835f0a4a 0x1eb43dd80cd089a 0x48609080070f52)) (q (w 0x1ddc1afc3010f19 0xe043828ab88b4b 0x229c05d85fd0a6a 0x43c330898f0612) (w 0x183e1de84690096 0x183c360ca750f85 0xd7423581210936 0x20e608783428c1f))))))) (q (q (q (q (q (q (w 0x124c4878a770e9d 0xa3c159863302ca 0x6240ee48c5857e 0x1b341d28a9f037a) (w 0x1a043cf43a5948e 0x20d415f89b691bb 0xc1445380b5118a 0x20e41ff837917ee)) (q (w 0x12c1f08121021e 0x23161ae846b08d2 0x23143e687a30fad 0x12b4090860f0b4a) (w 0x169a307c44f089a 0x2ec34b869b0de2 0xcca2d3c5350bfa 0x9a40ee81bd048a))) (q (q (w 0x1a9429f825b00ca 0x2ec38385fd0d9e 0x43c2d38adb0702 0xf84234853f8096) (w 0x5442145a794ea 0x22d429889a11602 0x1f64249867702e2 0x16942d387cd0fae)) (q (w 0x4841de84970936 0x941ae84ad08d6 0x1bc633d8b888b4f 0x1e3c3aec15f0eb9) (w 0x183c25681210f06 0x7544cb4843889a 0x75651585cb16b6 0x20e245ac9df1079)))) (q (q (q (w 0x20e6227844d07c2 0x213c31989b5123d 0xafc4e148c5804a 0x10cc1d44917804a) (w 0xbfc48b49498b12 0x124c0b28c4a922f 0x2f0448b88c492bb 0x210c41c83790242)) (q (w 0x183c226844f0b4e 0x183c3b684690242 0x183e33d87a08b4f 0x20e63bb82f50f19) (w 0x35c421c06f0e89 0x124c08e81170236 0x476164817b05ea 0x47608e82f51075))) (q (q (w 0x1f343eb88eb11b9 0x48441c811d823a 0xc7410f42c9865a 0x169a10fc7830f1e) (w 0xb2622684ad0592 0x17f405d80110dad 0xd74164859f0b3a 0x12c2278121021e)) (q (w 0x17f2164c46b08d2 0x126c4c783810abe 0xef62598381877a 0x1bcc37b86ff0e4a) (w 0x43c58383610176 0x11ac234804b07c2 0x16bc2c785f48b4f 0x18cc50787e68daf))))) (q (q (q (q (w 0xa3c15782b5060a 0x11a43e181b5057e 0x6f41c08a12856b 0x1b4436386d50da6) (w 0x291c1328a9f0e0a 0x78c0ef823f056a 0x169c0018023005a 0x11a402583e1021e)) (q (w 0x25743b645a788d6 0x23da37bc76d116a 0x18fc57e46ff857e 0x20e634c80f88e4b) (w 0x2dba2d3c5a70ded 0x169c22746f78926 0x48416485a5089a 0xcb4256811c8b4f))) (q (q (w 0x1b143618934823b 0x1b0e1b086f30dfa 0xbcc3e689230fb1 0x4742d346c5804a) (w 0x47622681210b4a 0x215433d872510a1 0x210422684ad1502 0x476164811d106e)) (q (w 0x2fda164c1210b49 0xfdc1ff851f065e 0x169e52382610d66 0x1bce1bc81b70d65) (w 0x2fdc18483c10da9 0x7843798c1f07fe 0x29d452383cb0b4e 0x12bc23584690096)))) (q (q (q (w 0x169e13285a68783 0x2dec3528bb700c9 0xe9245ac10f06f2 0xc2403286a50d46) (w 0xffc28f8bf702ae 0x169c45a8c1f07ee 0x11ac234804b14ea 0x19608783c1095e)) (q (w 0x15d418286190571 0xffc319858917ee 0x6d43798c1f0fa2 0xddc1f083cb03c2) (w 0xe9652384690096 0x147c0ab8a4f0eb1 0x22d460f87d107ee 0x1f0c2d383a500b2))) (q (q (w 0xf841ab810f00ca 0x11ac234804b06ee 0x752032c35d095e 0x9843848c1f0e8e) (w 0xe961808bc083ab 0x1c2429f8a8f0c79 0x1941d243c1821e 0x10dc52687d08a7f)) (q (w 0x7543ac885b00fe 0x1f420eac37704d2 0x1f5c1e0885b12ce 0x14fc3e181d50fb2) (w 0x43c1ae82c900ca 0x12c1f083570242 0x196257846b08d2 0x249435a800301f1)))))) (q (q (q (q (q (w 0x12bc1f0810f16f6 0x1b0c10886fc83ab 0x8c1d3421186c2 0xfdc28f81570422) (w 0x12c2d381d510b6 0x11ac23483e1095e 0x153a108c6c1021e 0x1f4429c858510de)) (q (w 0x1f5c3e7861f10b6 0x19410883a503aa 0x11a402583570242 0xffc60f406588d6) (w 0xb26179872c8423 0xe9616183170565 0x2142032c2c900c9 0x47403287d30602))) (q (q (w 0x15d2032c44d089e 0x2a34159411d839e 0x77a1d3c6090c6e 0x303400f8029056a) (w 0x11ac234804b021e 0xad609080650ef2 0x78a1e0c01f13e1 0x1e3229fc01f0052)) (q (w 0x20e454f45a7857e 0x12c05b853f0c7b 0x2a0452386a5914e 0x2dc090810f056a) (w 0x11ac234804b00ca 0x1f8c44e852a856b 0x1fbc0b284ff0cf6 0x1b0625687e30ef2)))) (q (q (q (w 0x17c2361c28f0dfd 0xae433383270476 0x10e40ba8b3f0cf6 0x1e3c3a9828f0c5e) (w 0x2162333c0250f06 0xc0433386c38d86 0x77c12f8269036a 0x34c00f80290a7e)) (q (w 0x16742fe4667895a 0x16242bb46ff8b3e 0xad433386c08aef 0x1e3215ac0650242) (w 0xad2361c3010d86 0x229a15ac29705e6 0x43c23584690096 0x11a401580a485e7))) (q (q (w 0x296087846b0896 0xa5c41cc0650242 0x61c15042b5856a 0x43c067848e913b) (w 0x12c08786a4916b 0x1f4c3e18a47016e 0x11a415a812100ca 0x18e41e246a588d6)) (q (w 0x2316331866107fe 0x12c46ec10f114d 0x18e41ff834291d7 0xa7248bc6610cc6) (w 0x24d617989238516 0xa824aec18d160d 0x123a49ac9350316 0x33c23584690096))))) (q (q (q (q (w 0x10cc2c783a8891f 0x945e149678926 0x260606788a692df 0x123c49a49858096) (w 0x33c179448f821e 0xb0c45442f3818e 0x1f34352817b0182 0xad409080650eee)) (q (w 0x96a0bdc121091e 0x1ac437386cb10b6 0x1b2412d42b58d5e 0x96e0ef86d50de6) (w 0x27b425882b501f1 0x7c01580290896 0x12c540810f01a6 0x19423580b708d2))) (q (q (w 0x484247817b0242 0xad629c865482f7 0x211a247c5830b9a 0x229a352c833043a) (w 0x1b26025810f0316 0x23ac011863d03c5 0x12c364829f0512 0x43c0c5895c8c7b)) (q (w 0x113422782a107c2 0x1b2623584690096 0x1a9430f85af0aad 0x126c2fe853306ae) (w 0x1e344b388448aaf 0xddc1ab85571076 0xd822abc18d030a 0xf8425987270df2)))) (q (q (q (w 0xa2c14f818d0aae 0x113422786c90006 0x5ec090806508d2 0xeee1dd89948aaf) (w 0x2be2364c62f0571 0x9419346f3804a 0x16bc2c78552864f 0x1c9e26687e28df3)) (q (w 0x8aa44cc3b51131 0x43c4c0422b8b56 0x12c2ab80b70242 0x23722d5c46b08d2) (w 0x11a402588a9816e 0x1bdc3ac48eb88d6 0x9a433387cd0eee 0x23ac015853f0896))) (q (q (w 0x155c060817b0242 0x1b1410f46678b56 0xac22584ad0d82 0x155c0bd812111d6) (w 0x113a10fc6670b56 0x2142104c44d0412 0x155e42a8841178a 0x16ae3f687250fc9)) (q (w 0x11ac23489230c79 0x155e25685570892 0x18f658382d312fd 0x21543f483170d91) (w 0xa240da823f04b6 0x227414f81df050e 0x2c1c169863d0316 0x43c22485571246)))))))) (q (q (q (q (q (q (q (w 0x12bc23584690096 0x12c45a425b8962 0x113a2abc46905a7 0x1e1212dc25b05e6) (w 0x1462333c7e512de 0x2dc0678b0707b6 0x43c12d844d0896 0x87c23584690096)) (q (w 0x1f5a12dc12102f6 0x1b063ec87cf178a 0xa40ef81b50d86 0x5ec09080d3003e) (w 0x5ee12d8065095a 0x5ee0bd825b1071 0x943c7816f150d 0x11ac16986ac84b7))) (q (q (w 0xb4e0bd812108d2 0x8fc02581d9146d 0x17a436e81df0a6a 0x34c00f80290436) (w 0x5ec10f81210962 0x11a423582d300ca 0x112c1ae80d2803f 0x1940bd8121003e)) (q (w 0x2f14352401f85a6 0x183c3c64029895a 0xa625680291076 0x1132032c289153d) (w 0x19d452140298052 0x1b2402981d081a7 0x19bc30a85d50b9a 0xa7a0bdc62f0cda)))) (q (q (q (w 0x40c5863d00ca 0x76638489250006 0xa426f80d310a2 0xf8459484d9021e) (w 0x2772014c44f089a 0x16bc34081ed83da 0x7b62d781ec8437 0x86c41e84df03b1)) (q (w 0xa442a8859108e 0x2ca425683e106ae 0xa6087844d089e 0x20da0ecc4d901a5) (w 0x182c550421f899a 0x163c37c854f0466 0x19d401285af0c3e 0x183e2498b2485a7))) (q (q (w 0x5ee194817b0299 0x18f626c867b02e2 0x25404880150e89 0xf6c29081570ede) (w 0x2144224892507b2 0xad2352c0251076 0xdf41d6884d0bca 0x1dba15ac58f06ee)) (q (w 0x78412f82691442 0xad423680490082 0xfc3a2836d00f2 0x1a942258b7b000a) (w 0x5340bd81270246 0x136c19481590292 0x211431e883b09be 0x43c0ec88510f1a))))) (q (q (q (q (w 0x7c01480cf09b2 0x190450442b58242 0x2f742968afb0846 0x1796266868102e2) (w 0x97c23681b9114d 0x10dc1d6884b06ee 0x55c427877100fe 0xf6c2a785210a72)) (q (w 0xd5c22489250b1e 0x211c42a878f021e 0x6e623284db09be 0x14e44278a3f0b41) (w 0x163c1b6854f0a66 0x14091803f0e96 0x112c2568b7b0472 0x20f426f81590372))) (q (q (w 0x211c30f85af0bca 0xad43c7885510b2 0xa406080cf018e 0x7c26c8121021e) (w 0x1c7444c4029804a 0x16b450a873b09be 0x1f1c594889d14da 0x1e820dcc18d089a)) (q (w 0x1143de42b5899a 0x179602081de8b43 0x15cc1bb81b508da 0x28c42c486110caa) (w 0x1a44346884d0b9a 0x192c26c8359181e 0x18f419487fb1076 0x6340ec878d0c5e)))) (q (q (q (w 0x7c0dc80c7019e 0x179231ec121021e 0x1262d0846d0092 0x20f426f84db03ae) (w 0x18f43c788590f4a 0x192c0dc80cf018e 0x4840878029031a 0x86c4284029803e)) (q (w 0xf841a188371082 0x113422784ad06ae 0x1686067892483af 0x17960b286810c1d) (w 0x24b45fd83251691 0x940ac8239024e 0x1640888a828c7b 0x2fec20f83ad0752))) (q (q (w 0x11b41bb863d0982 0x182c30c8049114e 0x163c37c854f030a 0x1794419861f0b5e) (w 0x57c5c44111821e 0x1e0c34084cd0bcb 0x4461ab83d90222 0x1dac304826910b9)) (q (w 0x5945a08afd060a 0x87c32f86810532 0x1e2441b86ff1082 0x168210fc59f0b36) (w 0x33c060810f0222 0x19045ed4111818e 0x14b43b3842315fa 0x182634081651682)))))) (q (q (q (q (q (w 0x9a419d814f0c1d 0x7c26c86810c12 0x136431e844b095a 0x182622584ad003e) (w 0x18243c186810bc9 0x112c256834307b2 0x30426c821f0222 0x138427284e703ae)) (q (w 0x4840878029003e 0xab446d87448223 0x45c4b08b5f00de 0x124c4b38b2d022a) (w 0xd5c2d083d90b1e 0x211442880c1052e 0x45e012883b02ca 0x112c256849316d1))) (q (q (w 0x1e3441d8165022e 0x48408781d70222 0x139c27284e109b2 0x28a2088c029003e) (w 0x1a6c08bc3c514da 0x192c02480cf018e 0x139c088818d0372 0x484087802909ca)) (q (w 0x58c0bd4029803e 0x5ee12d87ee8223 0x7643f681110f19 0x44626c86ab02f6) (w 0x5ee34086830fc5 0x108c32082fb140d 0x199c2968afd085a 0xbec3f141b982ca)))) (q (q (q (w 0x87e17d877883af 0x1c9a0dcc1d70372 0x6e60bd81b905f6 0x20ec43a8687150d) (w 0x13840dc87ed0f1a 0x6e601284d90222 0x48400f80290221 0x139427381168223)) (q (w 0x12435680050222 0xa40dc818d0c96 0xa600f8121021e 0x20f201ac0350469) (w 0x19dc3f141118d0a 0x4443f741178cf2 0x13944054111822e 0x18bc18b866c822f))) (q (q (w 0xff407c846c8373 0x1400883c50d62 0x4606380cf021e 0x20f211acb890f05) (w 0x1f3212dc6750d02 0x207c54542ad8d02 0x1826308854e8b43 0x1e3441d85a71305)) (q (w 0x34c3ec463d8fae 0x14e42c1854e8ccf 0xc4601283108cf3 0x1d7a110c0250441) (w 0x941f64685804a 0xc3e012830e87db 0x24ba29bc0250a6d 0x942e046a5804a))))) (q (q (q (q (w 0x1b0e012892c8b83 0xb9a175c02505d5 0x9449c42e7804a 0x1bde01288d48d8b) (w 0x247a37fc025139d 0x941904727804a 0x5601280148643 0x6200bc025002d)) (q (w 0x945084019804a 0x1e860128ab68ebf 0x9ea3dec0251391 0x9418d427b804a) (w 0x202e012893c8637 0x292241cc0251529 0x9459e485d804a 0x9de012827691ab))) (q (q (w 0x8e246dc0251601 0x944994239804a 0x606012818091d7 0x342012c02510c5) (w 0x543cc40d1821e 0x2f04180866690c7 0x138426c8029000e 0x269a00fc1d3003e)) (q (w 0x247e0e682750ba2 0x19b2496c3010eed 0x38c31e492f864e 0x1c014878d0fae) (w 0xc0431ec1d3003e 0x1f3415682b49267 0xa431e89330eee 0x1e00f81d3000e)))) (q (q (q (w 0x282200fc0190e89 0x1d3a014c427083a 0xad600a8019002e 0x18f600381210ee9) (w 0x3141ac85a30789 0x1144226844b144a 0x143e13f850e88a3 0x24ce3e18b1b0ef1)) (q (w 0x24d63ec8b1b0f1d 0xbc61a282f10621 0x9b6178826d1325 0x2eea178c67d0ee5) (w 0x2d821a2c0830b2a 0x57413647738926 0x216431e82c70cfa 0x19bc2ea82e684db))) (q (q (w 0xb1e26c831d0cfa 0x218a136c26d126a 0x1542337c019002e 0x218e2c881a10b66) (w 0xb1e00382c70f81 0x9b416382cd117d 0x6842d9855284db 0x9b442c42c78b22)) (q (w 0xca4012426d8fda 0x221430a866c804b 0x276249cc62f0652 0x2c240a6493d864e) (w 0x1e44194888500fa 0x64398407d8c5e 0x9dc19e4791802a 0x9b213bc2e90dfe))))))) (q (q (q (q (q (q (w 0xc0449942e985f6 0x2cda136c26d05d2 0x56403e433d8656 0x1c3d580c112bb) (w 0x1c447844d0fde 0x9b407e82e909b2 0x1e14404878684db 0x2026066800505d3)) (q (w 0x178e33985e300a1 0x119424a83571462 0x3142d14961888e 0xeca4bfc7770fa2) (w 0x1d4c04084370b2a 0xd5c2f3852102ae 0x2bb449d49818896 0x105431789610c2a))) (q (q (w 0x267c404897e9307 0x260c16389610c22 0xd5c20a83db078a 0xca44c0862f0056) (w 0x289426d84df09b2 0x125431e844d0896 0x2026288844708ca 0x6fc0e3819d0bc5)) (q (w 0x10541ab84650562 0x145c4ff862f051e 0x30426c88091302 0x125431e844d0896) (w 0x676288844708ca 0x422f1c2bd0c79 0x267c4bf80cd05d2 0xac26c89610c22)))) (q (q (q (w 0x14f449240118c5e 0x10541ed83c50022 0xac51284db09be 0x1134194863d0896) (w 0x26040ce85110bc6 0x1194223863d092a 0x28fc44140118a22 0x30426c895c833b)) (q (w 0x44003844d0f7e 0xb143df42e984da 0x9b4003801105d2 0x1a6c022846c8023) (w 0x55406282bb0216 0x4426c893885d3 0x178e15f85e28023 0x179c17483db0789))) (q (q (w 0x1134225802b144a 0x1a9e0ac86a68bcf 0x1e32008c01110b1 0x9b426f84db0bce) (w 0x9b4162801084db 0xeb2008c0070f7e 0x2041d6426d8b2a 0x5400b801e8bcf)) (q (w 0x1e4e2498792803f 0x20263c180cd0f99 0x24e62f189db10b1 0x2576249808310c9) (w 0x1e345f3817100f9 0x1f5c22680c1019a 0x1efc42c883b1272 0x4626c80070022))))) (q (q (q (q (w 0x5c62c885af0aa5 0x21da49cc3010021 0x21de41e889f0106 0x14b21a2c4930689) (w 0x3343c2496182be 0x764008497f8f9e 0x2606162871a8023 0x24d422689838182)) (q (w 0x1c49c80110f82 0xba606582e88023 0x1bc249ac5e313b5 0x1bc625684d902be) (w 0x236c49cc0790e61 0x49c2498529022a 0x14924c9c2390246 0x34c3eb499585d2))) (q (q (w 0x42a49ac93509b2 0x9e4110405b80b6 0x34c3c6499f84e2 0x269a4d7c0cd134f) (w 0x1dec26c89af0a4a 0x2f1441949a7926a 0x20ec256867f06ba 0x1e0c40487f9089e)) (q (w 0x24d414b8011134e 0x2f9c03e87be926b 0x1a4203ec0fd0f7e 0x269e227835d1246) (w 0x230c14a80e10e89 0x564194888500fa 0x34c07e87bf17ce 0x1bc400384d9126a)))) (q (q (q (w 0xc7c110407d8022 0x14d444146f1864a 0xb1444f83a0926b 0x216417a87d8913f) (w 0x5dc13b49af8fde 0x334292883d0222 0x1f043f782c1135e 0x1e3c42c8811000e)) (q (w 0x26545bd411180fa 0xc0442c417789be 0x211a292c07d04ef 0x12b433f835d0436) (w 0x20440bb883d10b2 0x113c1ab807d0022 0x44429287d9019a 0x1fba088c07d0f1e))) (q (q (w 0x16545f2417785f6 0x230c182833904be 0x260407080d50e96 0x4440bb82c50a2a) (w 0x1f400387c110b2 0x59441e40118022 0x86e03e81110022 0x1f040888011113d)) (q (w 0x4610d807d000e 0xac0258285114d 0x112c51284690a3a 0x1f6235844d016e) (w 0x276c088c72d0f85 0x178c16087c28437 0x113a10dc63d0436 0xa1617482bb09d6)))))) (q (q (q (q (q (w 0xa1428f83f716f5 0xd2c2d2815505d3 0x1f410d846b08d2 0xbec3c6407d8022) (w 0xa5c4998b1b0437 0x149610d87788a2b 0x246c38389a50a3d 0x53c08680230576)) (q (w 0x246a2d2c46901ee 0x71c4aa87e7005a 0xbc44498881050e 0x3dc3bd844f0b4a) (w 0x18f429280cd08d6 0x1f428a84b1095e 0x1642cb42f18022 0x1f9a292c10d0a3e))) (q (q (w 0x221c2c6835d1236 0x4340a9875a8b2f 0x165c1d780590102 0x11a41ab83770582) (w 0x33407b877b089e 0x12c4178888f08d6 0x440038515095e 0x111c23284950c7a)) (q (w 0x1132178c07d0a22 0x11a40258515916a 0x269c44445a588d6 0x1422783570752) (w 0x127420a83f716f6 0x111c23284950a3e 0x11a41bb877b0a22 0x2042ca83ae893b)))) (q (q (q (w 0x1d4c45a844f06ae 0x18f42d2849d02ae 0x14442238465092a 0x11ac234804b06ee) (w 0x1276008807d05e2 0x12740aa82e91635 0xbc4235877b08d2 0x113203ec01100fa)) (q (w 0x13c49c40a5814a 0x1134060816f0226 0xc5c1d282af052a 0x1c44787ab0c5e) (w 0x53c3d342e981fa 0xbc622680c10a3a 0xba21d2c4c1140d 0x3f4003888f05e2))) (q (q (w 0x1efc0b7831a85d3 0xc6e07e888f0f56 0xc6c07e888f117d 0x16dc342449d800e) (w 0x19fe01285a58cea 0x12b418d849d0fda 0x3f4003888f05d2 0x21e2174c01100fa)) (q (w 0x1434503431b8b86 0x1c7c20d449d8a0a 0x55c00283db07ee 0x113428c844b014a) (w 0x11a4025810f0a3a 0xc043d440a588d6 0x1c7e21b87588d0b 0x2112396c3ad02ae))))) (q (q (q (q (w 0x6140d08a1516b6 0x9e4426820710b6 0x9411183210b2a 0x20c07e810f17ce) (w 0x12c425780070f7e 0x3f400882e9014a 0xa4c549402580fa 0x17543dc8221132e)) (q (w 0xc9c379820b0b86 0x19d439285a50f6e 0x3f405284ad0c5e 0x1f400882e9000e) (w 0xb1433f4207804a 0x4417480a5095a 0x81c012807d01fa 0x1c344d381d4804b))) (q (q (w 0x296091823880fb 0x1db2103c4ad0eb9 0x179a11cc02513b6 0x178c3b642e9886a) (w 0x2fea11cc0250472 0x17ca190c5050a1a 0xa722d2c4330b2a 0x1c96442867f850e)) (q (w 0x1c3da87e30582 0x7cc33f86c88ebb 0x4340a887648cff 0x19fc1d780590102) (w 0x20ca33fc44f06ae 0x1c92364c8350b0e 0xddc194875d0cfe 0x12543c1880908d2)))) (q (q (q (w 0xa5c0088465088e 0x9400387b50472 0x1c9607e88b48cff 0x113c07e87f915e1) (w 0x11a40258725089a 0x8e4012867f08d6 0x81c22640258022 0x19fe06688b4840f)) (q (w 0x4423584690096 0x9601282070472 0x17b2103c2951749 0x8e62c585cd04f2) (w 0x2162392c0170f21 0x943f7802505f6 0x14741428b7a8ebb 0x9dc3ec428582aa))) (q (q (w 0x5542924277804a 0x1194223883d092a 0x113c1ab846906ee 0xcca3b6c78f019a) (w 0x1dc36c8a57123a 0xa242fd82090d2e 0x3dc07a80cd053a 0x1e3c13b881108d6)) (q (w 0x1e46008875d004a 0x5442c985e70ee1 0x8c1ae810d108e 0x125c014879106ae) (w 0x14441f083770686 0x33400387c1089e 0x20443b6846906f2 0x1e3c3ae82771636))))))))) (q (q (q (q (q (q (q (q (w 0x22c2014c011004a 0x161c2c6884706ba 0x1db42888029109e 0x2c6c22783e106ae) (w 0x11a41bb8277019a 0x1f0400884470f1e 0x1d740128811000e 0x9de1478ba48053)) (q (w 0xa4003871b0f81 0xa416580e3004a 0x179e01280070f82 0x11ac01480fd0aad) (w 0x4401285e70fb2 0x20441bc807c8aaf 0x12bc22783e10096 0x1864407407d889a))) (q (q (w 0x1db62c68ba50ebb 0x213c2ab80fd00f9 0xddc01482c50eda 0x179c3ec846b08d2) (w 0x9400387c10022 0x1c3e082c510ee 0xf12008c0250052 0x27bc1ee82bb07ee)) (q (w 0x138407f80cb0a3e 0x29f408840258696 0x1c9c37888e48053 0x8142c881b280fb) (w 0x16442f6411183fa 0x2dfa2abc7cf10de 0x133405245e78926 0x45403c873102ca)))) (q (q (q (w 0x1efa052c4930bce 0x1e4600385e78d0a 0xbac37885ff15d9 0xa3c0d182fd0556) (w 0x11241ae882c90b7 0x26f403e4877800e 0x32c34d407d8c46 0x21dc1dc4881818a)) (q (w 0xa3c03e878c8773 0x21de13b87ea80fb 0x21da443c0c50b46 0x221c1e2869f0a6a) (w 0x139403e88e90196 0x178c1a5801109ce 0xee41e24887824a 0x1394227844d07c2))) (q (q (w 0x44236834b09ce 0x2226112833a8773 0x1f41dc88870f21 0x1e44014846d0bc6) (w 0x21e432d83348773 0x119c07f88e90fd6 0x113c1a483e6910f 0x9dc03e8887089a)) (q (w 0xa41dc85e3024a 0x139c27284e10f22 0x13841a143b98022 0x139c272844d07c2) (w 0x44060844f0692 0x1a9c3c843b98772 0x30f2443c3b90d4f 0x227e0df88938de2))))) (q (q (q (q (w 0x7f6393824d03f9 0xee61dc80e3110d 0xcda443c8d316f5 0xcde33185c717de) (w 0xc2432b81bb132d 0x14d42fe8337116b 0x12bc07c81d50176 0x1a9e07186a6866f)) (q (w 0x14d41c08a7f0a85 0x23a4383837907a2 0x32c44087eb05aa 0x291c092807d04ee) (w 0x112c234804b0696 0x11ac22780b70182 0xf4629a869e80fb 0x1a9c3c885e300f9))) (q (q (w 0x1f601483b90022 0xde429a890108a1 0x22a4092887711d2 0x127a228c0c10096) (w 0x178c228449f916a 0x11ac234802b0892 0x2dc01582d50022 0x12c1a58a470f22)) (q (w 0x44014846b08d2 0x8aa228c3b900fa 0x17f41468a510e6e 0xcbc31c898f0abe) (w 0x43448b83430612 0x9c43b837906be 0x291c011835d005a 0xef2013c3e10696)))) (q (q (q (w 0x1a6c16a87070e56 0x11a4025834b148e 0x11a401387908457 0x11341f0822b0d4e) (w 0xa41dc846b08a2 0x9e2f1807d0022 0x11ac01380f506bd 0x229a013c3b90d4e)) (q (w 0x554086428d8d72 0xa34011835f0687 0x1144013835f01ea 0x12c1a586a700fa) (w 0xa41dc846b08d2 0x1f341568b88804f 0xa36174875880fb 0x1364266815f00f9))) (q (q (w 0x1f5c00884e10f9a 0xedc44342e9804e 0x1db43b987d10f9a 0x1ea43e280fd11a2) (w 0x11a40258377000e 0x11ac22780b70182 0x9c17480110896 0xf64433807c86bf)) (q (w 0x2b6c1c0891b00fb 0x1c1c395815f1132 0x32c44087cd05aa 0x1f5c1af8777004a) (w 0x113c22580b7095a 0x12c52380270f8a 0xa4174846b08d2 0xbc43e6435f8022)))))) (q (q (q (q (q (w 0x1ea406084490ee6 0x1cb419b42f1800e 0x3f40258a470b2a 0x2dec35a86cf0106) (w 0xde41ab895d0f9a 0x11ac1bb876d0fa2 0x2344178844d0f8a 0xd7c00387a908d2)) (q (w 0x44014802705d2 0x5442c9828c85e3 0x8c1ae810d0f9e 0xd5c1bb87cd0456) (w 0x112407a87a908d2 0x554081422b87c2 0xf12081c469050a 0x1a3c3638adb093e))) (q (q (w 0x16343ae82b8850b 0xde43e88633038e 0xd644628305050a 0x1adc08f888106ee) (w 0x1134025802b0d22 0x11a43e281030456 0x3d4003835f0f52 0x11ac01382f10eee)) (q (w 0x4401482e9148e 0x47c03e8360823f 0x2204266815f0dfa 0x1f34115844d0056) (w 0x1f5c17887770206 0x11ac234804b06be 0x1f14008802905d2 0x8d2013c007004e)))) (q (q (q (w 0xa5c066880902be 0x113c06088aa8053 0xa203ec2c50106 0x3343c680298d02) (w 0x138426c8027089e 0x47e03e84ad0022 0x8ae14b8809089d 0x1f4115811f0895)) (q (w 0x1f600884e1004e 0x47e34084230a59 0x112c06084ad1325 0x18f43da8165089e) (w 0x138426c800700fa 0x1a1c405407d8022 0x1bc434982208457 0x1a1c34087ec846b))) (q (q (w 0x59416285da850b 0x139c27283e6851b 0xba600884e10692 0xba422680c10e35) (w 0x8aa178c07d058a 0xba403e422b82be 0x11342668028866f 0xcdc58d87830f1a)) (q (w 0x4427084d9004e 0x304052402985e2 0x5943df82e9089a 0x1f4014863d0f6a) (w 0x4400384d909c2 0x33406389848053 0x1dec235844f08d2 0x182203ec029004e))))) (q (q (q (q (w 0x2bf42c885af0c3e 0xba628d8208814b 0x11241a4868b01ea 0xd2457882f18096) (w 0x11a401380110096 0x2ff219bc02908d6 0x281c36189ab049e 0x16545c484f309fa)) (q (w 0xd7e3f6828502be 0xb040af82851015 0x1f419b84ad06be 0x2c0c0d981fe850b) (w 0xd7e470876c866f 0x1db40a7851f1069 0xd24578427b84f6 0xede07e83818096))) (q (q (w 0x1d121dcc31f0ded 0xedc23443bd81aa 0x1f4014802708d6 0xbc61788782876f) (w 0xd24178810315e1 0x40e23584690096 0xb0418a88e50dfd 0x9ea178c83b0fc6)) (q (w 0x307c3f3884d07ee 0x2043ad427b86ee 0x165c292885702a6 0xd5c23284470ef2) (w 0x11a402583770692 0x2474185445188d6 0x25542fd828912b6 0x1bbc10d891b005a)))) (q (q (q (w 0x1db413d837916f6 0x12bc228804b0692 0x11ac234837705e2 0x119424a80110206) (w 0xf841db8285088e 0x9c014807d0892 0x1c22882c1000e 0x119424a83e10892)) (q (w 0x40c17884af088e 0xa141db802700fa 0xbca008c0110052 0x442268b1b0052) (w 0xe0403e4011804e 0xa423584690242 0x9c28a8011004e 0x11ac234804b0242))) (q (q (w 0x2122008c0290022 0x1b2c0dd856704ee 0x16742cd82131316 0x216a013c7d30f76) (w 0xa605a872901da 0xdf442085871091 0x65c236864b06ee 0x9c35f800101ee)) (q (w 0xa43dd820f1316 0x20dc46186a90f12 0x197432f84e1060a 0x1c3dd859b0b3e) (w 0x9e00887d30bc6 0x6d40e385671091 0xac2014c59d0b36 0x1c3dd80290652))))))) (q (q (q (q (q (q (w 0x9c03ec8550c5e 0x443e985e3051e 0x21544df865e804f 0xa42cd859f043a) (w 0x23dc42a40ed8f76 0x3b441b410389c2 0x1eec01488510206 0x167c2fe8287000e)) (q (w 0x1f2076c0110b3a 0xa1c2cd80ed0cba 0x442ce859f0bfa 0x20b439583ba80fb) (w 0x3b640281090046 0xae42b286331091 0x197c18280ed08ce 0x166c41b821d10aa))) (q (q (w 0x113c58d8029050e 0x214446b8789019a 0x17f403e82c10fd2 0x9c00387bb0b3a) (w 0x2152013c0110b3e 0x9c270807d801e 0x1c3dd8029050e 0x442ce859f0bfa)) (q (w 0x9c32e807c804f 0x167c2fe82870052 0x443dd859d0b36 0x942344007800e) (w 0xaa40fe401188d6 0x9e0d08956804b 0x47a03ec5d10ae5 0x1a0457e40ed89fa)))) (q (q (q (w 0x16bc2c885508207 0x12ec26580188243 0x7f62ee8672832f 0x2e6a107c4cd16e5) (w 0x154a10dc5d90c56 0x48213dc5b106ca 0x17542ab42858a72 0xbc617786c3133e)) (q (w 0xbce25c84c90cdd 0xeba1bdc37b08d1 0xdb42a943819372 0x113a1dbc593034e) (w 0x182c2aa402d805a 0x5641ea43bb8bfe 0x114613c85ee8893 0x10cc4ae83ed0689))) (q (q (w 0x127e463851887db 0x17d228ac3250571 0xb4104451b8852 0x12c44924525853e) (w 0x113c22680030aaf 0x42ab45878a4a 0x165e61b81988aaf 0xf9e22783e70899)) (q (w 0x2eca22fc58d08bd 0xbbe17786c3133e 0x8822c6c05f12d1 0xae430c829300fa) (w 0x113a03ec6330de2 0x20442542e985d2 0x70e0e186c28bb3 0x176e31f8ae10d85))))) (q (q (q (q (w 0x78a1d2c4d50749 0x103c4f245dd84be 0x25022f1c63f0cd6 0x54c5c6460982a6) (w 0x1a2e2e788e28c7b 0x301a137c08104dd 0x6ac2aa469380f2 0x14383469f86da)) (q (w 0x20ca002c44d093e 0x2dc224fc7b50b02 0x2f4c42346a78c3e 0x1f3c2c087a88d53) (w 0x189c0d282848d6b 0x1ade06a87a6850b 0x1b5a35cc0c112b1 0xa2c10446bf8866))) (q (q (w 0x84432e46cb8ef6 0x17e4493835b095e 0x113c2928209089a 0xd2c23442098ef6) (w 0x113c2758b068423 0xb040df833686b7 0xd5c4dd80a4866f 0x82436444eb889e)) (q (w 0x14942fc865d0aba 0x2a0407b80f506ee 0x1dec003846b08d2 0x1496119803a8413) (w 0x1b5e29c86c98aa2 0x1f943f3861f0b5e 0x15e40e985810afe 0x81413c88928def)))) (q (q (q (w 0x15e42bd87e7038e 0x256a383c083000e 0x15044aa82871886 0x33400384e1089e) (w 0x1c2bc807c8e37 0xbec003857b0fce 0x1a2e1c2868a8e5b 0x1f8c21989030e59)) (q (w 0x1cb64ba86330e36 0x267c16c82d70ab1 0x20c4478975040a 0x1bdc3d585790ef2) (w 0xbec003857b0fce 0x15e42bd87e70e5a 0x1c37b87ab0f86 0x6fc088455985f6))) (q (q (w 0x223c361830304e2 0x1f942d783b70e5b 0x1eac3bc80830ab2 0x1d7617d80070dee) (w 0x1f943ae80cd09d5 0x1bdc3d587c30ab2 0x1272275c2fb000e 0x15e45a685cd17fa)) (q (w 0x1c27587ef0c7e 0xbbc1d2455985f6 0x15ec3f285ab0b5e 0x1eac2bc85590fce) (w 0x1c27587ef0dee 0x16dc11c42ef85f6 0xe961b2892a8473 0x1c1a177c30105dd)))))) (q (q (q (q (q (w 0x16043d58779111e 0x18cc38d44eb800e 0x15ec3f3858112ea 0x1aac0bd84eb000e) (w 0x13ae17d87c305de 0x1f9c29c83030075 0x1c2bc81d30afe 0x13ac3f285af0c3e)) (q (w 0x334104455985f6 0x1de4041872c8413 0x1a043e183b70412 0x138427587e50b5e) (w 0x1eac17786ab02f6 0x17ba104c2fb0ab2 0xaf413b42ef84e2 0x826180820884ef))) (q (q (w 0x17b2275c1cd0d85 0x26322acc5b7045e 0x173c5a245ab84ea 0x1c1e20f866e8def) (w 0x1b0c18185d50de5 0x1cb62be8a5a8e37 0x1d760ee86f11631 0x1db601d822d0aa1)) (q (w 0x2c4a3b9c6f10299 0x108405547918b06 0x1fae07a82e88157 0x201620e84fd0a4d) (w 0x43229bc6f10a6d 0x20b6031880982a2 0x113a190c3211485 0x155e2c3844d0aae)))) (q (q (q (w 0xea2c3c5050e49 0x42a425c6510c22 0xa24359485780ba 0x14560e6851490b7) (w 0x1354215808d07e5 0x14522ddc5bb06ca 0x121c12b45158c66 0x21de16288c284af)) (q (w 0x1a2a13dc58f04f5 0xf8451e468b8b12 0x223e1628bd0910f 0x26aa453c67713d5) (w 0xb145f248ab8d02 0x48630f8120916b 0x1afa34fc6270d3d 0x18cc55246bf8d02))) (q (q (w 0x1bde2c486f6917f 0x23aa461c22714a9 0x18c456548c58c5e 0x235e1a58ada91a7) (w 0x1c6a1f6c49307d9 0x874190471b8cea 0xd261a489248643 0x176a470c34b183d)) (q (w 0x1afc56b45db8cea 0xe9e30a83a691d3 0x92372c31d0dc9 0x19d41784025854a) (w 0xbc616286b6854b 0x1b9235bca811289 0xc0415246e58cfa 0x13cc25c8526854b))))) (q (q (q (q (w 0x23de0b28af291d7 0x240620f85d70be5 0x17aa48bc3870759 0x163c445405180a2) (w 0x17ac12787269117 0x1bc44d882349237 0x246e48d86be846b 0x42a492c04f0759)) (q (w 0xcd2495c06302a2 0x1641d6493382aa 0x143419581fc9273 0x2ae04a80aa83fb) (w 0x812137c43704dd 0xbb4393899f037e 0x1edc2bd87b89283 0x15fc41a494596da))) (q (q (w 0xc0416749578f6a 0x424aec209065a 0xae24bac4e11502 0x7342e885f3049a) (w 0x260631980070af2 0x26163e0857f109d 0xc9a48dc4331235 0x19d410585cd0ab2)) (q (w 0x197433f894c8ab3 0x11ac493804b07fe 0x12bc470494d89c2 0x11ac02580050962) (w 0x1384493894d11c3 0x262c3d2849e9317 0x156c07e810f1082 0x263600386b5128a)))) (q (q (q (w 0x262c4c9c7a50f69 0x1aa44c685810f76 0x15e415f86b50ab2 0x156c4ae80fd021e) (w 0x28724c6c007128a 0x15e4292499591d6 0x16bc3c88539000e 0xafc29249a58c3e)) (q (w 0x187c29c879112ba 0x1c2bc898d0b5e 0x262c3d289568a4b 0x3f408787d11092) (w 0x19fc2ab49a7800e 0x15744c7865d0bf2 0x249c4a6846b0096 0x264c2abc00709c2))) (q (q (w 0x269c2bf87bb11a2 0x43c15f871b130a 0x263429e895d01fa 0x262a292c0070a4a) (w 0x2e62468c4e11502 0x3fc068495d883a 0x1428e802b016e 0x2354256844b089a)) (q (w 0x15dc32a82510c06 0x11a41a583770096 0x82c2ad857908d6 0x19d45a684d90b9a) (w 0x1600389450c7e 0x13c450e85810e49 0x2ff4002849f114e 0x19d42e68b4d0c56)))))))) (q (q (q (q (q (q (w 0x1c4a285790c7e 0x262c18086b4800b 0x13844938a810696 0x1c4a2855b093e) (w 0x5445d5876681a3 0x3d41f0835b0a6e 0x11c2b0844f089a 0x16044bf88410f0a)) (q (w 0x1a044a285250af2 0x1ad43bd80d10866 0x82400380050d52 0x113c2a082a0808f) (w 0x11c3ba87b7019a 0x3443d280070d6a 0x11e00380050d52 0xa3c4c082ff0441))) (q (q (w 0x1a044a2804705da 0x1435480d10866 0x11e4d28005800e 0x34629c88bf0e4d) (w 0xcc2023c301008d 0x146405b804b07b6 0xb4c26c846b08d2 0x1134225802b06ae)) (q (w 0x255c4c28bc5095a 0x1429e8007008e 0x157447087d085a7 0xbb61a5800707fe) (w 0xbfe30586190565 0xc142d7861f0d92 0x14942bc82ed0cc6 0x13845408927000a)))) (q (q (q (w 0xb4c003804712ae 0x15fc39242d38602 0x12e426485d3056a 0x26142198bc50bd6) (w 0x11c34085af0af2 0x11e1698005000e 0xc140a782db0295 0xccc19d8221081e)) (q (w 0x8bc12785df0822 0x10cc35f85eb04be 0x16bc30f85790dae 0x11c48d86530d02) (w 0x142d782d30d02 0x1600382090af2 0x1f2023c77b11a1 0x15e4181824f838e))) (q (q (w 0xc9a169c005000e 0x8e633a820b0472 0x93e0038579049d 0x1c2bc84331206) (w 0x213a16dc681000a 0x1f42176c8470af6 0xbb2198c7cf0af6 0xb4e00382d30e36)) (q (w 0xfb21ffc8a51069 0xaec08b43ed82ca 0xd74458846d08d2 0x113c226835707c2) (w 0x1c2bc8447019a 0xb1447a41178ef6 0x45c3c180831126 0x156c2bc8047106e))))) (q (q (q (q (w 0x198a023c007038e 0x170c32ac2b9060a 0xddc2ba88e30c32 0x1b262708633124e) (w 0x71c00385790f9a 0x11c36488328daf 0x1c2bc81c70dae 0x11e16d82d3000a)) (q (w 0x15ec424898b1069 0x1c02383310ef6 0x155c41942db85a6 0xb6c3bd883f1082) (w 0xb4c00380470662 0x45c146878685b7 0xb4c002857b1092 0x144400380470662))) (q (q (w 0x3dc3f5411785b6 0x25fc3c282d38ac2 0x1408b884107da 0x1c02383310ef6) (w 0x93a023c2db0d02 0x11c0028539004e 0xd7a08bc0070af2 0x227c361424f858a)) (q (w 0x3342568bc50f1e 0x153c1ab844f0896 0x187c0038579004e 0x1faa013c0050b5e) (w 0x55408681070082 0x8243bd853d019a 0xd7e16282fe85b7 0x1b0a1f6c5db0f1d)))) (q (q (q (w 0xb6c1f6835f064a 0x9e00280270c16 0x11c013871b1079 0x97c49f85f4804f) (w 0xa943ec435f8676 0x14023853d004e 0x11340ea844e804f 0x2a04235804b0cfe)) (q (w 0x138416d8927129a 0x33416941d58a7a 0x5c2152c77b0a7a 0x113c1ab82a1030a) (w 0x15742344171800a 0xa944c1878285a7 0x5c400281d5106e 0xd6a0b8c027008e))) (q (q (w 0x5544ba80f507ba 0x138423589270096 0x564178879883ab 0xc140ea877710ee) (w 0x1f14493855d0cc6 0x14f43e684e1000e 0x1f441db8209004e 0x11c2d78171022e)) (q (w 0x9c43614027800a 0x1402380270d7e 0x1e142bd8786800b 0x1c2bc86c8804f) (w 0x20c2444047838e 0xc0400241178e4e 0x6400a8354800b 0x5643c94171802e)))))) (q (q (q (q (q (w 0x82648f86c283ab 0x41a152c28b053d 0x6543ff42db81ea 0x231a178c0770542) (w 0x3dc235435b8e0a 0x10c0de43ed86b6 0x12263208650837b 0x155e06e843f119d)) (q (w 0x15860e7838d1899 0x1eaa11dc23b10d5 0x86436145db85f6 0xb3c3c9c5370daf) (w 0xa74182896a8fd7 0x1a0c3d5483f866a 0x229602488dc913f 0x1f1a453c2611545))) (q (q (w 0x161448947c78b02 0x101405848b18a72 0x882463c095029a 0x1414337424d849a) (w 0x14e40d38964919f 0xd541a8880e91a3 0x235602288d6901f 0x1ffa46bc30905e1)) (q (w 0x151a3ffc2a10326 0x184c57d48dd8046 0xa72470c5b51136 0x222415048f58512) (w 0x185c5eb8be29113 0x13140af89869237 0x5c00c834e923f 0x1b221b7c37306de)))) (q (q (q (w 0xc0c03e4373838e 0xcea4a6c1c70b16 0x1faa4b2c26902a2 0x13ac36447eb929a) (w 0x57c08f44eb8b12 0x1fae17d87ea929b 0xb7242bc0f710ad 0x25ae2698641087a)) (q (w 0x2352390c7210675 0x42c235846d09be 0x12f4267866e91ab 0x25fe272846a92eb) (w 0x11aa43ec15710f9 0xb1410348a99152 0x260621f8460840f 0x59434084c50f3d))) (q (q (w 0xfc61f884608f3f 0x6344c1c98913a1 0x2bf432888330b52 0x1fec06089e0930b) (w 0xa824c4c6210d5a 0x5f60c687fb02fa 0x30f24c5c6db1531 0x58c4b7498d838e)) (q (w 0x1e4630f879092df 0x264e150828b1471 0x188425e843d08b1 0x2b7424e8a42934b) (w 0x20c483449d85f6 0x70408849a7859a 0x514488814c8223 0x1f620e0c093118e))))) (q (q (q (q (w 0xc440c049118602 0x8bc2f8418185f2 0xdba188c4050b6e 0x29657e80a50c82) (w 0x26121b7c64115f9 0x16de31089890c26 0x184c2fd854515f5 0x1314310898913a2)) (q (w 0x26162c08545831a 0x188423080c103d9 0xc8656e83209313 0x18bc37983111231) (w 0x13c44b543118ba6 0x13c45df49198f82 0x131448c8545108e 0x26ae2788b4c9233))) (q (q (w 0x193448c86a9128a 0x28744c287248c9b 0x131424689469233 0x1aa42a287c0928f) (w 0x24644a386a9908e 0x1aa2326c5b50c9a 0x193632684c510d6 0xb7218ec31d16cd)) (q (w 0x4cc3ee46a989e6 0x251e4758a088fbb 0x10cc47588e1140d 0x26162628621091a) (w 0x253626284fd1299 0x1bfa4d7c4911135 0x5c1a949b1837e 0x86e27d821a9373)))) (q (q (w 0x104a0c0c62f0301 0xc043e649bd812e 0x2a7c0248696937f 0xa84144828b0056) (w 0x63432589d10ff6 0xbec3f249c38b02 0x127c26985b69393 0xc043e749cf8f6a)) (w 0x45421f8b0493b3 0x9dd88ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,6980034645),(4,127005942497455),(5,1777731),(6,8412530502476195242009),(7,17114218662),(8,314468810091798113996593373205),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(15,138553096519884),(18,76471605562105904776781960),(19,1035953268822188056),(20,92919940604008),(22,46731727372293),(25,1044953874766020741),(26,98967322140813),(28,896324638145159302),(29,604186074354943536044875022504),(35,8523156940216337096789),(36,468422192754098183),(40,633896635297797160746805231812),(45,144128933447737351),(50,122105418783584289330438185),(59,55528894341140),(62,127558852378790),(77,139100301033524),(80,1013430876867526816),(81,130857387729111),(82,77380587539282839457087657),(83,9335115478367811158180),(85,932333093527847048),(94,7969889740290744451206),(104,1139538264577581237),(105,17114833118),(116,120960574496901),(118,1139534415548506272),(129,1139548160047980764),(135,548888),(136,3732409078685243293086793719668868),(139,9335092933978173546649),(142,9076843046387410583687),(143,9335065933273747808416),(144,1139536614974103716),(146,125906229469332),(148,1126021967399051411),(176,436884902143926289),(184,124809201172684),(187,139654956302400),(188,8302034753247350358161),(189,141304223498304),(190,66498890031568349148127273),(191,140203236565207),(192,17114833089),(193,125908511531156),(203,123709890871443),(204,10773348923201055662084),(205,722988418703555085364703068164),(206,88859885128367218314510359),(215,8560257638483614703761),(216,141574580437447695475963824553650510938116),(220,1153061709118423233),(221,1324083581899038726),(222,1324114368627269641),(224,5152286701149666042906179533938824),(225,1139545961158721705),(234,123706400776340),(235,139103254085696),(236,17114832991),(246,77380587539282838314983444),(247,8707894634869595381927),(253,572010485164728400),(254,1148555360443424943),(259,127004935659667),(260,16980435089),(261,140204712976574),(262,1010191112170181827389920133152),(263,1153060607929073880),(264,6308945987),(267,4649056922773817245740),(269,1148557008704381135),(270,17114833121),(271,139098421985304),(272,12483674284),(276,13429698115553714602052),(277,15101075640),(280,1153052362061512877),(282,122057334718609),(284,140204712976553),(285,9445881522747256512685),(294,105015844151468),(295,127004935659652),(299,127008694296791),(301,141304223744096),(309,32038895664264827462058000),(310,936857587298934920),(311,96218610139281),(315,15503630505),(317,15369609380),(322,1139537714687156393),(326,15100879001),(328,14429888659),(338,29139474219027),(342,1157564204535513140),(343,12752191654),(346,1035947774888738918),(347,382835107532316694),(349,15089828501747556081668),(355,125907236135081),(356,1581108),(361,499957289911566423),(362,19949416080169151068422148),(365,391830761445163027),(366,1126021967399051474),(368,9076897086833086128283),(369,140204712845502),(370,981901280825409620),(371,1581230),(372,30226281734124973798342662),(373,1482926),(374,1144040764491153513),(375,8781713156155114905769),(376,32040260759357278010900486),(377,9335065932723052249140),(383,15235268792),(391,12953575596),(392,140754603188431),(397,1076417492459233350),(398,140754602811585),(400,1153061709319676000),(401,1148553160883421371),(403,17114325164),(408,1035953270701236276),(411,574473094121388438569734209705),(414,140754602934447),(415,14429618323),(416,1031425481885646996),(417,436884899660726280),(418,123708212846745),(419,80273342496835),(420,32040223973969267557703684),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(429,14942322118549614239750),(431,77379960363427504128008224),(432,1459221259950268420),(439,1153060608197492955),(441,8560329674632410701911),(442,8302034753247149424800),(445,51682885623815),(447,1468220762757849094),(448,8560262135482011074647),(457,1035945575865442438),(460,572024229798355023),(464,972878685924491417),(466,9335151507164830122189),(467,138001058357342),(475,129757741392005),(476,12819243173),(477,1112516666678870180),(478,1134991228737208452),(480,468396903785209861),(482,15053020595190753755202),(484,112709740839044),(485,3837377666631099293704),(486,113809252466820),(488,468430992874053709),(489,120406322233476),(490,828755250907390085),(491,224307217989731),(494,53332622811168),(499,32040076400020526306181140),(501,1153052362061488304),(502,14942322118549614239769),(504,73752592523266994969149581),(511,1035953273654026336),(512,3837386691975785865248),(548,101166412406917),(552,8781713156155114889385),(557,990910679573102740),(559,1040432680335081608),(561,9261364524272049627284),(571,122060287959238),(574,15101255887),(576,1139534415213011140),(578,135255165436070),(580,9445872510601273245915),(583,140203236565190),(590,1153061709319675968),(591,1026943871617933408),(596,135254628827351),(629,1139537707841364055),(630,113260906021007),(647,140750441750688),(650,15503605935),(653,1153051262549860528),(658,1139512421825306709),(667,15503655084),(669,15436906723),(671,468400752277233669),(674,76472860084782366611382313),(678,88515048620080),(681,1062977070777794724),(683,139102718173331),(684,140204712984807),(688,15503335559),(695,131404995559591),(699,140203236311206),(707,9408843893572164190248),(710,238708374114541573),(715,262473513614020486333089488900),(720,122106193749526506361020460),(721,123616465476724470424158212),(722,1153052361591488681),(723,138550881722392),(725,936844940499099784),(726,200118431744044),(731,42540427869410668184249657636258488361),(733,139103590523025),(736,77380550686333686760472748),(740,1648378493358686254),(741,1648386740299874350),(748,4706088545150464891001835246321809),(749,139099495727144),(750,797194311400980488),(751,1144045712428351662),(753,9445881522749001294014),(754,140752589668572),(755,11274715176),(756,3837377684775725506565),(772,436871705521209361),(775,1153045214564450457),(797,1010191112170163812991410651168),(798,436871705521192977),(805,58830852235300),(806,633901773084934050680629346357),(810,9076599816266760175710),(819,1139532763596046388),(823,981897982156111924),(824,1071984270167023791),(828,1099008066954502340),(831,382835106928304134),(834,139099495628840),(837,15503843494),(838,463926292795170823),(839,1769950938648330244),(840,1787965337157812228),(841,101165808427141),(842,1751958533056086060),(843,1823994134176776196),(844,3318039),(845,1842008532686258180),(846,945855437886095507),(847,1044961022799421573),(849,3318025),(850,1108019661101244564),(851,1139538264443338916),(852,1126023616666493138),(853,17248010304),(854,55528894308372),(857,262470492037476332793191841836),(858,1026919682362122292),(859,38387896237737305700835372),(860,13221666901),(862,3252517),(863,139103590686896),(864,990890882524545076),(865,2072750),(866,77380550686333686760734924),(868,8560329672983143260247),(869,30226281675577079130800132),(871,3350823),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,2072749),(876,1819512527466643500),(877,1842030525603495980),(878,3984965149810598518789),(879,12349464742),(880,14352044320389790793794),(881,1769946542883889170),(882,140204243140801),(883,14499618272979467206722),(884,14794766178158820032578),(887,3350847),(888,1564844),(889,1153061709319880876),(890,76774722528260949912895504),(891,135255434215631),(892,139103590449316),(893,3318085),(895,16980123822),(897,3252551),(898,3318087),(899,981899631423553588),(900,14942340130748496445506),(901,25389877416324768745963524),(902,14610298737421724516418),(903,12953387048),(904,117110136275091),(905,3285329),(909,2089213),(910,3318109),(911,114911045124112),(912,14905541226988472442912),(913,495452590436589606),(914,981897982156013608),(915,16980025518),(916,80273342496875),(918,486445391383175204),(920,756685010740740136),(922,1026900988382969956),(924,954843394345042004),(927,864771401797632064),(930,138548264091780),(933,1143994578694602878),(934,963850593599782998),(935,1035908187637710950),(936,684627416702812184),(938,1108009218291196114),(942,6789176495438848925732),(943,8043699247229109936261),(950,604186074354943536044875063464),(953,122057334718606),(957,5704802357),(958,1008886589873487968),(965,123709958054101),(968,1139540463600836772),(969,16980435128),(970,1031445275242807444),(971,15503909077),(972,810728206269186100),(973,1153061707910340784),(974,1107989974488645798),(975,139103322153113),(976,1148553159809441964),(977,139103322210457),(978,16980385945),(979,828755250907390100),(983,54429382639636),(990,140203236270257),(995,486444288650321940),(1002,53882311630898),(1006,9408979012007151444129),(1013,139103724535960),(1017,127008693756039),(1019,3984965149812410720297),(1021,468429891147571241),(1023,262473816140654821465296781316),(1025,262463237560086321248075939846),(1026,1153045214430691535),(1027,554003234286264358),(1028,292747721016745992),(1029,140750441873568),(1031,8560329674633686073476),(1033,8523422683936004055175),(1039,14905541226988472623148),(1046,292756517445337105),(1052,981902929958592644),(1055,9076626782334220501012),(1057,1134991228535906436),(1061,42540427918933106160482617329886527656),(1065,1031445275444158597),(1067,391835709717291015),(1069,2150158270771006118239079124811820),(1070,16980107445),(1071,104464343220365),(1072,46732801359897),(1073,1099004218327802025),(1074,1013428676703101064),(1075,1013432525396541492),(1076,108312969494662),(1077,9445881522748330311893),(1078,9002984002601855647877),(1079,130304208306228),(1080,130306355789908),(1081,9445872512251077689564),(1082,138549270413376),(1083,104464947290247),(1084,495453140528439366),(1085,977380085454241844),(1086,53330676359185),(1087,968365188880334983),(1088,15089819494548301324294),(1089,88859885128367218314510342),(1090,17114267826),(1091,418872699906048006),(1092,292763115857379348),(1093,1139544861513105604),(1094,977386682524008512),(1095,1044928033289609351),(1096,118210252177586),(1097,94569342746777),(1098,127008090284242),(1099,1108009217821393049),(1100,191321466445903),(1101,1139529467276443853),(1102,29140078370836),(1103,1157564203729944616),(1104,2150185499406392676243147325759494),(1105,122060287959175),(1106,257517823820730872190019452932),(1107,571992889958408224),(1108,3468379712220525805572),(1109,1139538264174731440),(1110,864790645398552640),(1111,990910679573176468),(1112,127008962683044),(1113,752161617890566214),(1114,1044931881915850887),(1115,140203773083820),(1116,968375086901174407),(1117,118210855846020),(1118,135252279705663),(1119,127558852821167),(1120,140200484733106),(1121,490934144717955118),(1122,1148555359906676908),(1123,7637807827212716613768),(1124,1139510222869659781),(1125,125908376821907),(1126,84122639433780),(1127,9408843893572164288564),(1128,8560329707623531487365),(1129,8560329703775375245478),(1130,252569087675220828595817693188),(1131,2576128493479902852715309802094598),(1132,1108004270019068039),(1133,123709689569415),(1134,3837377684772436910085),(1135,1745043),(1136,76473561115164142496030925),(1137,1071984270166769830),(1138,104465954103465),(1139,1031425481885761669),(1140,76473118393303624419164336),(1141,9445872500154771898576),(1142,468430992873914404),(1143,123709555400902),(1144,69825498669118),(1145,950360687787524228),(1146,3959857172),(1147,1153045214162182297),(1148,9445746397716005191887),(1149,1144045712428294318),(1150,9445804950007913750725),(1151,1153060608667254963),(1152,1153049061848645807),(1153,9445872504002324045993),(1154,118209849475238),(1155,869295894495019144),(1156,118761551667348),(1157,972865490711117969),(1158,574469467454236214166309511188),(1159,972878685320454277),(1160,139654956302388),(1161,1044961022799683748),(1162,74357940935341590908985522),(1163,8560226112736332939399),(1164,5132014198391907843783021036896309),(1165,9003033546046249164948),(1166,468430992672546863),(1167,140754468741333),(1168,968375085693083796),(1169,3556933651),(1170,8560226107788530868359),(1171,69825498636358),(1172,16980336855),(1173,292756517445353489),(1174,139098421887000),(1175,9445881521099733975212),(1176,3837377660034230853670),(1177,53330676531225),(1178,88859885128368867581952006),(1179,77380034150470326601253037),(1180,1044949476048404489),(1181,140204578291884),(1182,1153061708849987756),(1183,114905475416096),(1184,9335097437577800917128),(1185,74357940935341591244529842),(1186,126459139391593),(1187,5192925808547644700060492230131838),(1188,1040455223477846212),(1189,105011884277870),(1190,139103322153167),(1191,88512363921416),(1192,140202498285778),(1193,936845489248239752),(1194,382835108740366361),(1195,1035951070872674400),(1196,13221142548),(1197,69825297104947),(1198,1013430876934627488),(1199,9408965512754617868478),(1200,1153045214564942032),(1201,1567303803656110161),(1202,35736879570961),(1203,1031448023015129241),(1204,238708374114467845),(1205,139103120875733),(1206,7674624745369370738828),(1207,16980123801),(1208,9371909852130196578344),(1209,9224480056518695886995),(1210,9335047913926496256052),(1211,4685909894469454929945),(1212,1139529467276443801),(1213,104464343261326),(1214,118759605084308),(1215,69825095983126),(1216,9003002016999425605779),(1217,3984965149811403989028),(1218,77380587521264592187031616),(1219,1153045214430666912),(1220,633901773121805020832730742837),(1221,33551602663459632861003820),(1222,127006345076889),(1223,69826371084375),(1224,118761685827731),(1225,25390246427783931290222598),(1226,5192923325111779756708510089969764),(1227,495453140528439334),(1228,1071978770998018193),(1229,314470321470415540720478142508),(1230,572010484829134927),(1231,12483698857),(1232,9445872500154570481824),(1233,9445746394417134690464),(1234,1139531116745236676),(1235,106114214838425),(1236,56631627399206),(1237,9445881521098727366875),(1238,127005942497415),(1239,1139527817807634585),(1240,139101174309031),(1241,936845490254913671),(1242,135252078354585),(1243,127006345199797),(1244,8043730788922128744580),(1245,14831755284),(1246,8781650092566125265031),(1247,139103254085684),(1248,12348547111),(1249,30528586976011525214838825),(1250,468430992873930790),(1251,7859069662060277170216),(1252,139103522553920),(1253,1040455223477846152),(1254,1139534415213011092),(1255,5192923325111742849687566508884021),(1256,55528894382121),(1257,9445881518900173586611),(1258,9076870068535266418886),(1259,1040455223477338247),(1260,139103522553908),(1261,17114267829),(1262,604181238061297173289736765572),(1263,17114243225),(1265,743151119899574340),(1266,9445881522749001416894),(1267,3173137230899041058820),(1268,127008023134361),(1270,53332421550148),(1271,572010485097603104),(1273,1153061709319692478),(1274,1148557008100319422),(1277,140204712845505),(1278,1139531666433941652),(1279,12818325536),(1280,32039965719555534293139522),(1281,10805051408),(1282,981897982155882520),(1283,981897982156210240),(1284,1144034165945630846),(1285,936845490254913669),(1290,4021795574921199894572),(1291,139102651064468),(1292,135254830145749),(1294,1026940575633997924),(1295,118761685901510),(1297,69827176046639),(1299,69825296998447),(1301,4021795574921199894577),(1303,81915763957768),(1305,32039854998555396720312336),(1306,1824002384541089808),(1308,3099395315889445421062),(1309,25389877416323669033009156),(1311,468430992672219143),(1312,1148557009711120606),(1313,140754603188446),(1314,3837377657284981891077),(1315,69825297129531),(1317,140202632470741),(1320,32038858743756181790359570),(1321,139104261415079),(1324,382828510462550021),(1327,1153039714992767040),(1329,1459212464192790532),(1330,138553432137854),(1331,9445881511203122577584),(1332,486445941273698372),(1333,184724061036560),(1334,468429892825489444),(1335,118210453553333),(1336,17614157431096058850378155918396276740),(1337,17247526976),(1339,972878685320454279),(1340,118210252128422),(1341,56631627014151),(1344,8523702366),(1346,9003002017000365523125),(1348,140203236540631),(1352,127008023109777),(1355,53330676416537),(1357,1026917481862799460),(1358,1148553160413692070),(1359,14905446628855839596585),(1363,981902380337037398),(1364,55528894382125),(1365,140203236507863),(1366,9408947493957323702462),(1367,118761685926023),(1370,21103644601263457654040081686669410348),(1372,1819515279198765102),(1373,8560329700476840444040),(1374,113809185407112),(1375,125908847091925),(1376,122408425186410819356295234),(1377,119688342092277903713206338),(1378,1108013067185807526),(1379,1108010317802823878),(1380,1004420928095387712),(1382,7674633752568625479820),(1383,8560262142083711697029),(1384,1108004270019068111),(1386,436884902143983641),(1388,73752444949314404689027219),(1390,1153061709319676109),(1391,936844940499099788),(1393,31435871794158843363450912),(1394,1468220762757849127),(1395,12013486178),(1396,1765480330611507246),(1397,35737148063761),(1399,127008022667411),(1401,1153045214162182304),(1402,8191282198221545406598),(1403,1035950524204638342),(1405,9335178535360133865692),(1406,1153060609606852828),(1407,9445777926760882086064),(1410,950343643813716100),(1414,9003002020299101733012),(1415,9003056068993060610221),(1416,756688860038086696),(1421,50583239565337),(1422,2211040168855196347782115659120706),(1423,60480052568102),(1424,1031448024491663570),(1425,1153051262550024368),(1427,140752589611168),(1429,46733808017433),(1430,125909182128261),(1431,46733204037657),(1432,15101255873),(1433,75566940623003906559590578),(1434,9003002018649834406021),(1436,1153045214564942039),(1437,120960776315013),(1440,9335065933273747423377),(1443,1148545463832297679),(1445,55529833930793),(1446,1153061709118496990),(1447,69825498636355),(1451,1153061707440578750),(1452,125908511531215),(1453,59380540940324),(1454,1031443076219551892),(1455,70126147096801536703266948),(1457,292768063391211537),(1458,118210252030003),(1459,140754602811582),(1461,9335065929974743187604),(1462,126459138875433),(1465,1153045214564942040),(1466,9445746396616225063007),(1468,139102651064525),(1469,123314344747336099095494722),(1470,1044953874698895496),(1472,118761685901447),(1473,15101255815),(1474,463926291520200745),(1475,8302034753247350726816),(1476,1153045214564941984),(1477,9445795942808658911401),(1479,604181238061297200769406279688),(1480,9003002018649833898131),(1481,9445804952206936891567),(1482,454892702778163205),(1483,3837386660635610390535),(1486,8560262142083242205337),(1487,1071984270166909094),(1488,1013431976446263501),(1489,1108007568822436055),(1491,9445795942808658747537),(1492,923334691372802184),(1494,9003074085041173471445),(1495,9335151498367663227076),(1496,9408965511654300860594),(1498,1044953874564677768),(1500,135252279607443),(1502,9408979022453182972082),(1503,1153045214564942037),(1506,140204712960220),(1507,140204511707358),(1509,7859141737249454194841),(1510,25390246427772384673071110),(1511,51682885181459),(1514,121502545084448),(1517,981897982155816976),(1518,1153045214564819104),(1519,35737148006417),(1521,1022438075987951764),(1523,138550881624088),(1524,262471399174598938578800705602),(1525,262463237744553761983627837444),(1526,17614096561584327188230061121174118446),(1528,1071984268623061157),(1529,19948751844240868136501252),(1530,32038674249289998237229062),(1532,572017632325853246),(1533,1008926177124515936),(1534,1153060608801571021),(1535,122060287959250),(1536,122060287959187),(1537,9445872504003733618864),(1538,454892702778335252),(1540,116011430297753),(1543,119687567288493311217205314),(1545,891803995416363143),(1549,972894629849727129),(1553,972878685320454291),(1555,9445881521099197178046),(1557,1099008066820260036),(1558,382835107062530056),(1559,1108007568553951385),(1560,1107989974287269927),(1567,14831755332),(1570,1108009218291196083),(1572,140754603163873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260a24ec49d02ed 0x21ae0c6886b0b52 0x12405b8a390ff5 0x141ee86ad08d6) (w 0x27724c1c18d0b02 0x1de44eec49101d2 0x1ab4060846b01fe 0xbec269814f0c42)) (q (w 0x1f0a4f0c4e11306 0x27c617d89eb8602 0x272424e85db13c2 0x176c4e788328bb7) (w 0x161a2edc5db137e 0x2b741948a4316ce 0x5644ee49cf8f82 0x278631086ad0182))) (q (q (w 0x2e1439683e30e19 0x30c42780490d22 0x27843c787eb0192 0x136c269886b0d5a) (w 0x192c5a5829709be 0x1e3a325c581031a 0x554269886b13c2 0x273c2c0864b1306)) (q (w 0x233c521464b8bb6 0x244456e83010622 0xa645ad43118c96 0xa6619d82f11186) (w 0x249c23585fd0096 0x14d42008be90c72 0x291c5408b4f000a 0x13841ee851d0a3e)))) (q (q (q (w 0x8f427589450f72 0x3944ee464b8d86 0x53c0aa877510d7 0x192e26986210c96) (w 0x256a454c53f1151 0x10c4548c0511ae 0x5544e1893103c6 0x192c2c0818d1306)) (q (w 0x192e2708a81169e 0xf2a454c0610795 0x294416a818911ba 0x1f4429a85fd0176) (w 0xc24025830109d6 0x18e4478892708d6 0x14741ee899d17d2 0x2a045a780050a3e))) (q (q (w 0x1a142c084e1148e 0x23344ee44eb8c96 0x134c31083010eee 0x192c275814f02aa) (w 0xc462ed80050622 0x1e1407284d313b9 0x13ae310814f02aa 0x1d9a325c15910d5)) (q (w 0x92c54d833b04d2 0x237c32582cf055e 0x2fa436188f1060a 0x147c1ee84ad133a) (w 0x188400282970a3a 0x1edc3fe8841065a 0x211c4ec84e109d6 0xc462ed83110e36))))) (q (q (q (q (w 0x127c3da85b7137d 0xc4626983111066 0x2bf430983691311 0xbe42c7884a893f) (w 0x27ac2d7862105ea 0xbe618884d3093e 0xcec20a825f0be1 0x2f1448844eb8a3e)) (q (w 0x1ddc43d89788b6f 0x19742e184eb02aa 0x2bf431b86130b5e 0x1424f85b709c2) (w 0xc4417c84d30602 0x13ae13a822085f3 0xbe44df849f0621 0xac45242f989a6))) (q (q (w 0xa84145846b01fe 0xc463fd818d13a2 0x127e248807f0765 0x16de31084d30c95) (w 0x28d22edc0590bb9 0x147c1ee881f133a 0xcec1328269066a 0x12445ae45dd89c2)) (q (w 0x144444f82f88c6f 0xa1e14388c08c97 0x29a22c6c58d14d5 0x1fac08087b9179a) (w 0x1eb4002829705e2 0x1a143ba81550f76 0xc24523833b1186 0x11ac493804b11e2)))) (q (q (q (w 0xf7428f899d17d2 0x192c4bb87bb02aa 0x25c400287ad0f82 0x119428882f90cea) (w 0x1a162db87750f6e 0x1a142bd835b1571 0x249c23583090096 0x26745f488f1131e)) (q (w 0x5544bb83dd0a3e 0x1f044b885b70eea 0xbe400284650cea 0x1edc3dd87ad0a22) (w 0x29b4500435b8c96 0x1fec44382a08d0b 0x12c07a89f1031a 0x138428e892708d6))) (q (q (w 0x1f942db87790b02 0xbe4341835b0d56 0xc444f847fd8a22 0x1f9427085810ffa) (w 0x144417c86830d56 0x264c3fd47fd86b6 0x29c23fdc18d13a2 0xaec083810b00ba)) (q (w 0x21ae03089689097 0x147a43dc37910f1 0x13843554887933a 0x14640ab8a32913f) (w 0x1ff40028a010a3a 0x77436781bc914b 0x17240c483cb0e92 0x63c16a43cb8d6e)))))) (q (q (q (q (q (w 0x158c2fe81dd0176 0xcbc18883cb0a6a 0xc2423584690096 0x63e54088548177) (w 0x6242fb85350d6d 0xf9453683e10a86 0xc4642583c485ab 0xaec29086090835)) (q (w 0x1b841e283110e2a 0x63c10888a48623 0xcbe28882f90cea 0xf2e48880050ff5) (w 0xf2a1f2c3ed1571 0x12c0c785810bba 0xbe433a846908d6 0xf2e1ad87fd0a22))) (q (q (w 0x18e447880bb131d 0xf2c0aa878f148e 0xd6c2c087fd065e 0x144417c86750b6e) (w 0x171443d40bb8422 0x1e3c18087eb0f0e 0x1ff405d83cb02aa 0x19d42db835b0b02)) (q (w 0x1fda05dc51105f2 0x14643bb83df07b6 0x5543c782d50602 0x1ff405d83b507ba) (w 0x19d42db835b0b02 0x1b7205dc51105f2 0x184522810d1456 0x2442030c5810622)))) (q (q (q (w 0xf6c2a442d5831a 0xb54342852107be 0x204442a815500c2 0x138426f84db0f1e) (w 0xbe400286750176 0xd6c2c087fd0a22 0x138444340618b6e 0x1e140aa85dc8177)) (q (w 0xbe433a88470b6e 0xd6c3fe88410a22 0xc043f5406180c2 0x144434182f885ab) (w 0xeb40c285da8623 0xda42c786f90bde 0x263c23485c306ee 0x147428f841517d2))) (q (q (w 0x1aac3f484e1110e 0x1434185af14e6 0x192c030851105f2 0x197412485c8865f) (w 0xed61b4849e86b7 0x12441e5c0e508b5 0xcbc44f83dc87bf 0x1f9a197c51105f2)) (q (w 0x188434185af175a 0x192c19785790afe 0xbe6030851105f2 0xf2a07cc28b01f1) (w 0x1841b4849109a6 0x1b0c09c8ade865f 0x163c21b854f17c6 0xf2e1b486210b5e))))) (q (q (q (q (w 0x1de40a9875b09a6 0x53c030832f0622 0x19414d42f985f2 0x434150877680cb) (w 0x2f8c02c80c10552 0x1be42a783ad030a 0x11a41bb83690b1e 0x147425686210b5e)) (q (w 0xcbc030851f082a 0x3c415086c08553 0x153c0c28be30182 0x134c1b4858f0df2) (w 0x138429e86210b5e 0x702154c0610552 0x53c1e541c184ea 0x55426981570ea6))) (q (q (w 0xbe41548061065e 0x1c4c5758a6a80c3 0xaa635786b10da2 0xb1417cc4910741) (w 0xcbe3418b8a8623 0x124404185930765 0x134c5e243a186d2 0x101c5ea80a48797)) (q (w 0x9fc19785ed082a 0x2962d785910d06 0xd7a17cc14f05f1 0x16bc5e28675095a) (w 0x101e2678a0686bf 0x127220dc3291319 0x185c1d2445b8cea 0x464060883e893b)))) (q (q (q (w 0xc4224fc2c50c5e 0x116a188c06102b2 0x30c34d445b8ca6 0xc4410f44cf8192) (w 0x1bfc48183368a87 0x294341827f0b2a 0xcde28f8415014b 0x15262c983690759)) (q (w 0xaa407cc0f90bf9 0x11a4184855f0096 0x126c478898f08d6 0x147428f810f17d2) (w 0x1e3c523888707ba 0xa5c3f587870e36 0x150c1888789000a 0x1e3a154c311125a))) (q (q (w 0xc4415484e103b2 0x176e13786c28553 0x55c3a9814f00c2 0xaa618885430552) (w 0x1bb434787130b19 0x17f4144830b0dd6 0x9242af80f701ea 0x23c44c7846b08d2)) (q (w 0x5dc4438be90936 0x63c28f851d07ba 0xaa422d80050422 0x1f0c19b80608493) (w 0x2943f342498492 0x1fac28f841500c2 0x26e2052c2490622 0x141430e8249802a))))))) (q (q (q (q (q (q (w 0x178c2ea822105b2 0x25cc18289e50cd6 0x2f1411d853b1266 0x1fac310867515ba) (w 0x18bc31f82a90622 0x8ee052851d095a 0x6564b4819511b9 0x1bf439e8a630451)) (q (w 0x8a629a81950d36 0x207c19bc9690d2d 0x2a6c3b38bdf013e 0x23c446f833b04be) (w 0x63c28f8211108e 0x7a43058484813f 0x15242a9854f03f2 0x165404f85af06d2))) (q (q (w 0x3dc11484150c42 0x11ac07a8be906ee 0xf740c7821100c2 0xde4154851d0a3e) (w 0x29aa04fc469000a 0x1b4c528871917be 0xbbc36141e98bfa 0x14d40f4422990de)) (q (w 0x263c18485c30452 0x16545f4849b11e2 0x2ec28e851f082a 0x1423580f5148e) (w 0x27c3ec821107ba 0x294030823b031e 0xc242e4409f8552 0x1d1c5f488f1131e)))) (q (q (q (w 0x8ec42780bb07da 0x14741ee809f1092 0x1405282110a3e 0x27e18887eb0552) (w 0xaec01087af0339 0x1b3c083810d08ce 0x32406185a2814b 0x76404f40a5814a)) (q (w 0x76605283c4833b 0xc942eb809904b9 0x282436181bf04e2 0x138426c806112d6) (w 0x20440ec83d9013e 0x1840e9819d10aa 0x27c26d84df09c2 0x138426c86670552))) (q (q (w 0x34c427419d813e 0x27c26c84e1033a 0x27e18083110fd6 0x1d6c361814f04dd) (w 0x54c0aa806105f6 0x249a04fc2a9013e 0x45a0cec98f0aba 0x15ec3f241178596)) (q (w 0x12744d741d98fce 0xebc2018393002e 0x124404183a1134a 0x241a0f4c3690c42) (w 0x27c0ec80831362 0x11940f48061058a 0x7a604f857900c2 0x76604f82fb03b1))))) (q (q (q (q (w 0xb0418789b10561 0x8ee169898e8453 0x97628e83dd1401 0x1d6a137c4e1110e) (w 0x9bc0a781530bb6 0xf2c3f784e10476 0x1f6c3f487e70ef2 0x153c30586190452)) (q (w 0x7642d78369058e 0x184310800503d2 0x101a0ecc09f0af2 0x1cfc43480e9134a) (w 0x1a2c4d3845f1026 0x81c2488083022e 0x1fba08bc1c7058a 0x45c3f582f506e6))) (q (q (w 0x76411c809f0af2 0x93c3f5411780c2 0x45c0f4c8d1050a 0x27c2bc806103b2) (w 0x223c13c81b2822f 0xecc06c834f116a 0x12b420a80e90232 0xbb4270851d0a3e)) (q (w 0x45c2bc8331093e 0xb1417c80830922 0x20c4a08061013e 0x27c2bc8061058a) (w 0x3a600a835281b3 0x263c11d830907c9 0x2d3c28f826f11e2 0xbb427080bb1502)))) (q (q (q (w 0x9c0aa80050e36 0x36608b809f01b2 0x182c17f81e70571 0x30415041178c32) (w 0x6ce269811997c6 0x1be42a786f1022d 0x15e43108369058e 0x18406c85af013e)) (q (w 0x117c0cf889281b3 0x81c4098083101e 0x27c2bc87eb058a 0xc0403080d9038e) (w 0x15e403080d903d2 0x6140d94061813e 0x3660c28118813f 0x4663f285450f85))) (q (q (w 0x67e39683e30ff5 0x140c68b850d1a 0x1be404f854e8367 0x20cc2d783690b1e) (w 0x1ed431087cd0366 0x20d44ab830100c2 0x15143b3409f80c2 0x5ac3d541b38eb2)) (q (w 0x7640b5811883b3 0x13143408987128a 0x163c0284119813e 0x462028c5af06d2) (w 0x123421980510602 0x466232809f0d02 0x7663d486810c99 0x23ac57d85b51231)))))) (q (q (q (q (q (w 0x59416783a7100a 0x123431087a903b2 0x2efc26c89870866 0x76619684c50d02) (w 0xcec13481690365 0x1a044c3814f03b2 0x188447041b3898a 0x28120ecc48d098a)) (q (w 0xc040d941e991d6 0x10cc02889450232 0x119404f8681091a 0x27e21e895080a3) (w 0x1840bd894d1309 0x6ce0b589868233 0xbec08c806103ad 0x1b1c145868e8233))) (q (q (w 0x247432c81bb0bfa 0x1842db878283af 0x7a2114c79f040f 0x7642468433100a) (w 0x81c1148681098a 0x96c190883c83d3 0x2f7c3b2420780c2 0x1a5c1d6881f086e)) (q (w 0x11a453d80f506ee 0x8a641b87f908d6 0x265c43c837d03ad 0x14d43fc82290cb6) (w 0x165400e807b06d6 0x17e4450423983a6 0x265c43c865d06fa 0x11a2127c309060e)))) (q (q (q (w 0x30c16d426f8ac6 0x1d940a881950d2e 0x237c3be81c51826 0xd5c11442858ff2) (w 0xbc40c980c90a8e 0x16543fc8285103e 0x9bc2b4837d06ee 0x74c41b8309049e)) (q (w 0x26043be42298a6a 0x1da142c0710746 0xdf40eb8bf50192 0x14d432d899710f2) (w 0x20220ebc309060e 0x20414287650182 0x8e40eb822900b2 0xa160e988370ff2))) (q (q (w 0xaa615e88e50e4d 0x1d9421f8151171d 0x16403880810efa 0x75c11c82850452) (w 0x134c0e987f9106e 0x188418282a90f9a 0x3d45f541d780c2 0x11ac2e38aa914f6)) (q (w 0x8a63318a4712b6 0x8e620f84290029 0xddc2368a7b0361 0x14d421e8239075a) (w 0x3bc230836b003a 0x16540e9807b06d6 0x8a40648b94803b 0xf641e241b192b6))))) (q (q (q (q (w 0x25c0a88017014a 0xddc60980570eca 0x26f202bc8370ff2 0xf645fd8387083e) (w 0x220c2e186c70dce 0x13944b5805710f2 0x7140d884d909ce 0x237c3be803f00e2)) (q (w 0x1fe40e98621003a 0x75c0308535106e 0x15e42e82a8803b 0x15c3e684d30039) (w 0x760308833040e 0x10cc4c387dd128d 0x2534262848d03b2 0x4640f4801d0d02))) (q (q (w 0xf8c14c405780a2 0x64c07f854716b6 0x1a5c2fe881f05e2 0x15a41be846b01ea) (w 0x2a04127865704de 0x25e18483070a6a 0x10cc0058b750421 0x8440ca80968017)) (q (w 0x2efc4c384d9029e 0x2a040d840978a6a 0x10b44b58bda814b 0x5445a0811f0a5a) (w 0x29426c8335029e 0x2c04b8681098a 0x219a005c4c50d02 0x13140ec8bbf0552)))) (q (q (q (w 0x169204bc3050d02 0x198c19c85c304be 0x2efc4c384d9029e 0x13140e9800b012e) (w 0x15c028801d0d02 0x2652005c11903d2 0x12340ec8433100a 0x2c02bc681098a)) (q (w 0x4640f48051003a 0xffc2bd80568017 0x11ba005c0610016 0x5e200ec0f706fa) (w 0x45c2a9405782ea 0xc942d785930a9e 0x2c31083690d86 0x1a0448f400b80a2))) (q (q (w 0x2e0058061106a 0x146204840d0295 0x2e00585b705a9 0x18627b848708e9) (w 0x22fc2b889370441 0x309c30886430c8a 0xc5c33e85cd0f7a 0x2962bf8564812f)) (q (w 0x5c00a80190e51 0x34e28580d281ff 0x466415885110aa 0x30ba08fc2530d85) (w 0x53408f8a790c36 0x197c26c830502b2 0x166c2cf88511502 0x1364540411f8c6a)))))))) (q (q (q (q (q (q (q (w 0x16742cd872282f3 0x3344e6881c8327 0x11f441541958182 0x75e2e789d48363) (w 0x1cca0ecc3891091 0xefc274830b0dde 0x7a61e18213042a 0xac2103c4871801)) (q (w 0x1c9c01781bf004a 0x22e410387291192 0x961478635057a 0x3fe25c84c901fd) (w 0xc1415c81cd0e4d 0x18d42cd859f0cbe 0x252c53c4207851e 0x81c4248193036a))) (q (q (w 0x1eec147859b0b3e 0x23fc1594025804a 0x210416786810b5e 0x1f4c2cc81d30f8e) (w 0x18d46224207865a 0x121c43242119056 0x71c424856d06ee 0xacc15c81f1036a)) (q (w 0x7a410387bb0422 0x65432f818f060a 0x166c2cf80250fa6 0x144432986350b3a) (w 0x20ac08c811f0f12 0x5e40d8885101fe 0x22f432f40258232 0x3fe31a859b0b3e)))) (q (q (q (w 0x6d40c980d11091 0x34428858f0572 0x197c15e83050f76 0x18d42cd859f01fe) (w 0x20dc3c4828f1056 0x11fc0c981d881a3 0x3fc157861b036a 0x167c32f83050c6a)) (q (w 0x194c0c784d90b36 0x53404986fe82f3 0x21440bc82cf02ce 0xc143dd863d0ed6) (w 0x3342cd859f0cbe 0x136431a8a19103a 0x1e243e98653031e 0xddc563812082f3))) (q (q (w 0x21242bd856d1082 0x6d40e3802903ce 0xa631a859d0b36 0x21440148ae714f1) (w 0x167c32f83050b3a 0x194c0c784d90b36 0x9441b80d102f2 0xa64158119023e)) (q (w 0x11fc42483770ad9 0xabc30d81b5038e 0x16740bc802901fe 0x167c32f83050c6a) (w 0x3440c784d90b36 0x20dc08c811f0ca6 0x1542012c82b004a 0x7742b381850a66))))) (q (q (q (q (w 0x346343850e8053 0x1f8207fc4b916e5 0x179208fc7df0016 0xb0447241798972) (w 0x64e020810c831f 0xae20cac28b05d1 0x13bc0bc405580aa 0x1f2400287ca82f3)) (q (w 0x6e627881b88363 0x23e20ecc38308e9 0x201c32f41e989ea 0x13d424381d883e3) (w 0x3004019835283b3 0x10741c181d91146 0x81e27a8635090e 0x2522108c4871345))) (q (q (w 0x5415a834f1072 0x85624380170032 0xb92114c63508f5 0x21ca127caa7000a) (w 0x13bc07f42538bfe 0x186316806081ff 0xaca04fc4bf013d 0x18d43788a7903d6)) (q (w 0x9be03f875883d7 0x75a142c3151121 0x8aa0ebc631070a 0x1142b4422b8586) (w 0xa6653d810b0086 0x11d2154c2631465 0x1f8215ac35106a6 0x5ac06842cb800e)))) (q (q (q (w 0x14005881681a3 0x1f2c00581b085a7 0x1cb411381dc8363 0x16bc3c842278312) (w 0xb6e15f8bca85ab 0x51a174c4cb170d 0xbbe23b8af5081a 0xbc62b38ae50ac9)) (q (w 0x42217ac15f0141 0xc5415c42f98086 0xc4621a80a08617 0xc8614786231779) (w 0x1a5a1d0c3fd06fd 0x2a121d1c0c50196 0x2ec21d7c629095a 0x18a458643bf851e))) (q (q (w 0xf9621583ac8787 0x1a603980690e99 0x2b8a039c0c30d1d 0x1d2a1f6c535123a) (w 0x120c21d8aaf01ba 0x60e4118183006e 0x101e26884bf0029 0x225442782ed11d9)) (q (w 0xd5c423843b030a 0x2b409f80b285db 0x60c24182ec815b 0x18a456c413f9046) (w 0x21643108bae8307 0x120c411813f0876 0x2c42c413f9046 0x4fc411883105db)))))) (q (q (q (q (q (w 0x60e21f8182827f 0x2e8a1bcc37908d1 0xe244a4440d89de 0x117e25f845c88b7) (w 0xa821bac4c706e9 0x2e8400f4461844a 0x20bc31a840d08fa 0x119e2198493000e)) (q (w 0x1fcc37b81970e89 0x213429c8b2d0c66 0x119c2c0857f108a 0x1efc26c81650a52) (w 0x25620b2c4330926 0xddc02589670cfe 0x2bbc417846908d6 0x65e3f98b2d0e8a))) (q (q (w 0x1c23384f9105d 0x21140cb884c88cf 0x59423385810afe 0x19ec53341658f7e) (w 0x119e2dc851a832f 0x11be41c83830029 0x128420283e90cdd 0x126e0708114890b)) (q (w 0x11ea24ec4c10cdd 0x2de450c850308de 0x10c456f449f8876 0x19bc27ac08d09df) (w 0x19ba287c15b0bae 0x1b92211c423085a 0x17442e0442d8a16 0x1f5a28dc2e705ee)))) (q (q (q (w 0x18b42164529800a 0x14ee2148afe885b 0x19e2139c2730dfd 0x54c08645438b62) (w 0x151e12f85ee8a8b 0x11da2b6c63508fd 0x16360a987770916 0x10843e6875917aa)) (q (w 0x6c42428415083a 0x13343e644038806 0x1666256893e8843 0x100e1f484030939) (w 0x1f3224ec15d0291 0x54c38f45998b32 0x16663e685990eee 0xbba2cec48b17fd))) (q (q (w 0x56424588a3086e 0x12b420a81fb0f96 0x166425387cd090a 0xbbe20183e909ae) (w 0x1664242862d185d 0x100c1f484d70946 0x1f2a177c2ef0fb2 0xbbe3e482ef0a52)) (q (w 0xbbe17784bb0845 0xbba201c62f0f41 0xbbe1f48707097e 0x11da211c5b30cf1) (w 0x12043e6448589b2 0xf6c1ac85190f92 0xd5c3eb81b107c2 0x128e49481b08903))))) (q (q (q (q (w 0xb7628f84d905b9 0xe2435a86310385 0x19ba0e1c3310362 0xdbc33743319252) (w 0x14ec2fa82ef083e 0xdbe0e185af0af2 0x107c253c4a30cdd 0x7e443f44d78852)) (q (w 0x23cc090879903ce 0xedc2b686170886 0x1ea40e181b10b5e 0x75c20887d10afe) (w 0x128c237866f081e 0x70c2d784d70bde 0xae2090c5790362 0x177c12a825984b2))) (q (q (w 0xe9430586190a72 0x135c2f78121078e 0x187c2bc836f0cea 0x19ba090c1c30b5e) (w 0x1f4212ac5030a12 0x1ea43b6857f0a72 0xab40bc436f8af2 0x7aa0bcc1b10f9a)) (q (w 0x7ae13c899f0526 0x187c2d7812106de 0xbca090c1b10386 0x70e0d8810308fa) (w 0x2f20f5c1eb0361 0xc140b0875904de 0x1f342b481b514f2 0x11ec0e183770716)))) (q (q (q (w 0x1ea40d8848b0242 0x2afc5ac89748387 0x70c3e8426f8362 0x186430b85330a72) (w 0x7ac3b6860b0c22 0x1f0c2c785af0c3e 0x30c401441c384e6 0x147418287d90cb6)) (q (w 0x187c0aa8ad506be 0x76417940298b5e 0x6c425680290f9a 0x182c16787a904be) (w 0x14e43e886170c32 0x16bc2c7861f0eda 0x1ddc09082730f86 0x2a5c3e640298386))) (q (q (w 0x1db430880290206 0x97c2c785af0c3e 0x9cc3e181c30eee 0x24a4237402983d6) (w 0x1ddc21b81af0b76 0x6c40ab81550eb2 0xa435f87cd0b1e 0x1d642dd83308207)) (q (w 0x289c5f683f5082e 0x1f1452383dd0a3e 0x27bc19d81b10fa6 0x40c2c7835f0fb2) (w 0x1f2401486bf0f9a 0xac1a441c384de 0x144c225844d07b6 0x1b0a015c4e30fa6))))))) (q (q (q (q (q (q (w 0x7660d889290a1e 0x99c13185a10d65 0x10dc0ec85ee83d7 0x1f4c3e281eb0eb2) (w 0x17bc214870683b3 0x2b0449481d90b86 0x1f1401585210962 0x138c4f781b10fa6)) (q (w 0xcec1af87d90386 0xa435f87cd0206 0x16bc2c7826f0f92 0xbbc244402b8a7a) (w 0x14ec2fa89010cde 0xac3e186830dfe 0x187c2d7858f0052 0xae24388ee8053))) (q (q (w 0x40e040808d12a5 0xfca0e1c0791609 0xcea047c367011e 0x1f642578a4717da) (w 0x1364285851d0a3e 0x10042b4824715ea 0x2843e6815710f2 0xddc09087d30f8a)) (q (w 0xe243e885350706 0xf643ac80290f9e 0xbec3e18b790f92 0x135404787990246) (w 0x24a423784290b6a 0x2ba20ecc1b10716 0x147425786e7156a 0x91e3168a4083d7)))) (q (q (q (w 0x2854348835d14d1 0x91c3ec89ef1586 0x170c5ef81eb09b2 0xa6443c840107da) (w 0x57c0ac87cd0eee 0x1e6405a81d9029e 0x13543e487c3011e 0x10a42da8b7905f6)) (q (w 0x1f14494846f07b2 0xe2c1bb81210fa6 0x6c41c487d10a6a 0x2d63ac80290f9e) (w 0x10cc24382f30a4d 0x7660d887cd055a 0x11bc0f5c6351745 0x17c42f985b50736))) (q (q (w 0x2d421b86830506 0xa43e788790b86 0xe243e8812106ee 0x2e8c237426f8362) (w 0x9ce0d886350b6a 0x88418f82930571 0xbbe31a827504fa 0x17c42f9839b04e5)) (q (w 0x6d405a843705de 0x21e42e185350ad2 0x4841bb80290f9e 0xbce0d883890fa2) (w 0xd640aa8a3305b9 0x11c424b87c90eee 0x29a423784830916 0x16d4324864f04e6))))) (q (q (q (q (w 0x2743e987c50b52 0x1f0c17985c5016a 0x170c12387d904de 0x1f3c1c181d910f2) (w 0x1f4409083770052 0x6c2137c1b10712 0x27bc51941eb83d6 0x2cc256814f0a42)) (q (w 0x2de404487c907e6 0x1e640f5846f07b2 0xe6c1cf83971802 0x1f14177826f0bde) (w 0x10dc04e838b0fa6 0x14d42b481b5016a 0x170c12387d90b8a 0x1f3c1c181d910f2))) (q (q (w 0x1f4409083770052 0x802044c1b10712 0x204140859513c6 0x2740da89c4813b) (w 0x2041d983570a6a 0xa43e781210b2a 0x10dc1c487d106ee 0x6c40448473016a)) (q (w 0x9d40e882ee813b 0x2d40d883890716 0xc6c2f940b3813a 0xddc01487cf0242) (w 0x10dc0d883890fa2 0x266a0f5c0b3016a 0x11bc0c48481092e 0x16a42da8b5b14d2)))) (q (q (q (w 0x29452385c30bde 0x1a0c33a87c30fb2 0x4843e280b303d6 0xe243e8853506ee) (w 0x10dc01487cf0362 0x1ea404484d9016a 0x954044409d813a 0x23405640a58362)) (q (w 0x22405a8437014a 0x226059809d073e 0x1f341e384f903b1 0x10840f4409d8362) (w 0xab40bc809d0cde 0x2760d887cd090e 0x6c43ec850b0ccd 0x2b62458484814b))) (q (q (w 0x56c059cadf0d85 0x10a443e8759011a 0xeb205ac7a9013a 0xfc038888112b2) (w 0x626221856c82f3 0x2b43bb81790f32 0x136426e84e3078a 0x2240d887d30f8a)) (q (w 0x2fb2056c595013a 0x291c519833b04c6 0xa0408141d98a3e 0x147c0ec84170eb2) (w 0x1f143bb815513de 0x40e21483d90fa6 0x2b4081848b1739 0x2d42ca84d5011e)))))) (q (q (q (q (q (w 0x10a42da8b790f92 0x27404481b107b2 0x23e04d84a7014a 0x170c3e8853505e1) (w 0xfd423289991522 0x2962e982468137 0x2b60d880890ad9 0x2d604785090361)) (q (w 0x23c0d885090159 0x40e58e8a68815b 0x1e6403d83ad06ae 0x1f4c3e283c502f2) (w 0x1c5c53541798a6a 0x54c16880b90dc6 0x27bc2fe8519089a 0x18e425784dd11e2))) (q (q (w 0xa6405b80fa8173 0x1d642c686090c7a 0x1c0c3d4809b8136 0x1ba438681790d62) (w 0x2943ec83d10172 0x11943e987c5016a 0x107c1fa80890242 0x6c421d87c90886)) (q (w 0x1bdc3e88535013a 0x2b4306808f0c2e 0x2963bb80290f9e 0x1ac438182550135) (w 0x1f4c3e286e90e1a 0xfd41e3808908ca 0xf443d487770a6a 0x48405285950f9e)))) (q (q (q (w 0x2740d8843b0f92 0x185c37b87d10052 0x26e056860d011e 0x2962e98507048d) (w 0x14d43bb80b90135 0x1f4405287d90f9e 0x183404786170dee 0x2b421d87c90052)) (q (w 0x40a04dc09d0362 0x70c1d5835713da 0x14d41e8809b0916 0x10ec37b87c90fa2) (w 0x2b430686170886 0x27404783f5083e 0x48401487cf0112 0x75a014c1b10f8a))) (q (q (w 0xd6c33040898b06 0x26e0ad8234811f 0x9fc17382f70221 0x1b603682cd0026) (w 0x152204ec6351771 0x12aa056c071070e 0x1f5a01cc4590072 0x22dc46240298052)) (q (w 0x1ce0648072816b 0x17cc3348645133d 0xb5c117824c8173 0x180c2ff8a9c8207) (w 0xddc45982b88223 0x48623c84770c36 0x5e64ae84f3003d 0x6c6406800b0fe1))))) (q (q (q (q (w 0x75e319838d0239 0x7663138539161d 0x111448a41e98b0a 0x1bdc45f801f0442) (w 0x189c14785b10c66 0x14e40eb869f0e8a 0x19c20f4c1e90b0a 0x7ae31981cd04b2)) (q (w 0x15441f786f70031 0x26dc15182018aaa 0x111431385390c66 0xa9c100422f85ae) (w 0x191c16f869d136e 0x18cc117861d05c2 0x806313828f0a72 0x882117c627161d))) (q (q (w 0x14e4100822f03d6 0x14e40eb41eb851e 0x1ce4292874c8403 0x8be15e81eb0402) (w 0x2614780090e4d 0x14e4004869f045d 0x7ac10087448013 0x2629c869f0012)) (q (w 0xda42a785af03d1 0x2631385390012 0x47631983910239 0xd3c1b885cf0029) (w 0x6ac2d7874483d3 0x250c0f485550a9e 0x15c40e681d90442 0x189c14786330aea)))) (q (q (q (w 0x14e4004811d03d6 0x262c280090712 0x6ae3bf80050f01 0xb3a0e6c03507e5) (w 0x76615c82af051e 0x108a0f4c4911835 0x2ed2100c62506d2 0x163c053422f86c6)) (q (w 0x189459940a78b5e 0x91e33e831c846b 0x63a126c4f90f15 0x124c47b418f8626) (w 0x96630f83a484ab 0xc420dcc6430371 0x163c29d426f82d2 0x9d6243845a84e7))) (q (q (w 0x127204bc62f012d 0x166c4c542a3862a 0x89e2be8226854f 0xaa2152c0c30549) (w 0xa62109cbed0426 0x15ec42242998af6 0x3343eb42a9909a 0x3040ea42ad8f1a)) (q (w 0x1e341a28357089e 0xb1c03e41d5800a 0x1c2bc844f06ae 0x75407e82ad038e) (w 0x26ea168c0050012 0x21d43078b89055a 0xb5e002851109b2 0x9ea115c22b0559))))))))) (q (q (q (q (q (q (q (q (w 0x7a0e6c5b1039a 0x73430086050d52 0x11341ab84ad0a9e 0x15e40b282ad089e) (w 0x18cc37b8433000e 0x243eb82d10a72 0xb3c29b42dd800a 0x59600287d702ca)) (q (w 0x62c0ca837b0691 0x214429e82a1053a 0xf8424b8005101a 0x8ac16b844f089a) (w 0x1efc0b2832d0d0e 0x7c00487d705a2 0x18cc37b80050b62 0x59629c82dd0b66))) (q (q (w 0x25820c5c3650a85 0x26aa0cac4bb09e6 0x2162115c67b0c86 0x30fc29642d1800a) (w 0x1eaa16bc339029e 0xd5c16b87e70afe 0x97c13c822d0aa6 0xc1419385b31646)) (q (w 0x6e432184f10cda 0x1d5a0dcc67b0c5e 0x16cc22842d78136 0x52419286f10bbe) (w 0x1efc279815f024e 0x15e4002884d0afe 0xf3c0b28433000e 0x10cc00385790372)))) (q (q (q (w 0xb1c49e414982ca 0x2e42e9801f06ca 0xc9c3ce40b98c5e 0xb1c4cf81f503ca) (w 0x7c1b2827b04e6 0x19ec31780b909f6 0x139411d40b98866 0x30409282ac8373)) (q (w 0xf9c273837883cb 0x216414681b903ca 0x5242bc85110172 0x15fc3df880d10a2) (w 0x140038165109a 0x4241ab89388173 0xddc0038579089e 0x2e4154414988da))) (q (q (w 0x1efa0b2c007000a 0x7540dcc8450b02 0x75605c8007000a 0x146a0f2c8fd0d89) (w 0x1c2bc80b9000a 0x6e4343827f02ca 0x8ee05c8005000e 0x2e400380050371)) (q (w 0xb761ae844e851b 0xb7e07b82bb1102 0x255440f849912b5 0x1cac3eb82230966) (w 0xb7c13b807d0d2e 0x15041ac80f501ee 0x113c0a4844d06ba 0x15e40e3880d10a2))))) (q (q (q (q (w 0xab20a4c005000e 0x14443f6814904ee 0x3f40b28433000a 0x2114146823b03aa) (w 0x15ca05cc0b9000a 0x18ac308893b0496 0x52427f8b4c8293 0x15e42e6867b032e)) (q (w 0x21640b28433000e 0xb420a4c0b9000a 0x19ec11840b98172 0x5940a480b90b9a) (w 0x2e600385790866 0x22412b83650429 0x8a20a4c55b04ea 0x20d20b2c35106a6))) (q (q (w 0x20620cbc833170a 0xc6417341d5800a 0x8a606e8b90842b 0x206a118c4391599) (w 0x8ee41480050016 0x83e340820f09f2 0x83e10784870475 0x239412bc8630441)) (q (w 0xa4c12b427585fe 0xa4c13a42578c32 0x2c3d842758566 0x62c00f42778f7e) (w 0x126a146c6010c86 0x131c59d42d180f2 0xb86174846e85bf 0xbbe09384bb0955)))) (q (q (q (w 0xbce21e84b71641 0x1dba17bc5e10ce5 0x2144008431182a6 0x4605c883b09c2) (w 0x12c43488c0f0701 0x3d407b80590046 0xd5c083810d089a 0x15e44068851089e)) (q (w 0x119422380fd092a 0xc4e05c883b000e 0x12c1fb84af14e1 0xf7428f846b0a3a) (w 0x20ec406885108d2 0x235218cc0cb0172 0x136c31d82bb0b46 0x32c062831909be))) (q (q (w 0x20ec40688510626 0x181c13a40c58172 0xfac282801e84eb 0x91c17385d5067a) (w 0x54c3b785790506 0x20ec06281550fda 0x1fb433e80070172 0x2e441d80c502aa)) (q (w 0xddc21b83a88577 0x15e42278357124e 0x111c07e8495000e 0x3140a9876f08ca) (w 0x216400880b91076 0x11c41d40118576 0xc2440140478172 0x15c444e85c317f2)))))) (q (q (q (q (q (w 0x11ac1bb804b0cfe 0x14e400487d7124e 0x18cc02387bf0372 0x1c2bc880d10a2) (w 0x2e441d885909c2 0x21dc1de87a6808f 0x2fe418281590892 0x2e441d89270aba)) (q (w 0x1c2bf87bf058a 0x11c42680110f1a 0x5bc405404790b2 0x1e3402387ed0586) (w 0x22fc17340478022 0x2e402386890af2 0x1efc2bf884d0a72 0x1d12062c0070372))) (q (q (w 0x1e9c06a80e300da 0x314166816f07aa 0x1e3405c80470d12 0x35c3a240478022) (w 0x445f3406d81ce 0x221413a82a8818b 0x1c317841b0652 0x31402380110f1a)) (q (w 0x13641468bc68023 0x123c5a3837708d2 0x15fc42685cd0a72 0x11c00887bf0372) (w 0xf92008c0070af2 0x1e4421404786ca 0x190c282866c80f3 0x15bc49281d0818b)))) (q (q (q (w 0x1d400481ac81af 0x21340dc82011162 0x1e52073c7bf0afe 0x240d68037097e) (w 0xeb41c2801f087a 0xda4100818b01ce 0x6e42bc86251162 0x1efc21b857f109a)) (q (w 0x1104281856c81cf 0xe24023801f02df 0xb9c3f640478112 0x7ac156810d02aa) (w 0x16403580750e8a 0x5242e8883b008e 0x2084008882f0146 0x21342bc878d01ce))) (q (q (w 0x11e0dc87bf0afe 0x2082051c389035d 0x28c4178011076a 0x6e42bc8437008e) (w 0x11e3df857f109a 0xa4c323843d0469 0x22fc37b8221003e 0x62c10085390c66)) (q (w 0x4441080a38c4a 0x6e43df857f109a 0x122c04240e78af2 0x9ec1d683a90062) (w 0x18f2042c3650852 0x11044f4878d055a 0x75c0048085003e 0x52441d80a31042))))) (q (q (q (q (w 0x39c41783890112 0x213429c80470ede 0x1efc2bc81b90afe 0x4543888078808f) (w 0x8e41d5407981d6 0x12440ac8078810b 0x28e2458a7680f3 0x20ba073c28f1209)) (q (w 0x1e441080110146 0x2482051c0fd0b4e 0x3f4051806d0b4e 0x1e44108011105e) (w 0x58c0f4406d82b2 0x9f427540798586 0x3ae03d8ace8147 0x11dc1c5807f0179))) (q (q (w 0x2d7c0188912817b 0x16cc5d341498c2e 0x6be34381b282c7 0x95a0d9c08b12d9) (w 0x162404b41b98c0e 0x2f624580bc83af 0xb7a0f4c15f06e9 0x2042a441eb891a)) (q (w 0x10dc4d94235886e 0x6e415942578506 0x13fc0f4418f831e 0x7a624382e08373) (w 0x148c2da81030be1 0x173410d8b4d154e 0x86e31f820b0456 0x8ae25c84c9154d)))) (q (q (q (w 0x9d627884fb154d 0x75213ec3c11475 0xb6405f41d58016 0x28741108735087a) (w 0x51404a80930122 0x56c04580870272 0x287205fc08d025a 0x287209cc4f309fa)) (q (w 0x2fa146c5090a06 0x211205fc08b0de2 0xa3415dc827000a 0x2fe05f8819011a) (w 0x1cd4323813b0251 0x24c0488a1d0442 0x21c046808b012a 0x2fc0ad814d017e))) (q (q (w 0x2112043c08b0de2 0x287205fc0930d86 0x128405783e9080a 0x4e2094c13d0206) (w 0x1641a18833085e 0x40c3f280a9015e 0x30406a8785042a 0x56c05f81470252)) (q (w 0x512043c123010e 0x21c091815b017e 0x10c42da83f2810f 0x228c03a82b48153) (w 0x10d424389910756 0xb6a057c6310712 0x4441040bf851e 0x3bc4364123905e))))))) (q (q (q (q (q (q (w 0x4e6230826a8253 0x14aa09dc4f305dd 0x130c4574147898e 0x9ae1c383a8842b) (w 0x15b2146c483093d 0xe2401542b58a12 0x16241c480328057 0xb0e26181ae8067)) (q (w 0x7a166c2fb0245 0x1a1c57942d985f6 0x13c15742db891a 0xb640b582da85bf) (w 0x12dc0d7416b859a 0xea20b5c2cd02d6 0x11bc00b8019069e 0x18d42438207081a))) (q (q (w 0x5ae598816a835f 0xb3210ac48d0429 0x5ae0b58b310586 0x11fa036c06d0f19) (w 0xb4c41242c388de 0xa3631a828c859b 0x28e20eac1d5104d 0x3401442d987c6)) (q (w 0x132c25d8014801b 0x173c1c788e285b7 0xbbe07886a485c3 0x1d2a008c0050021) (w 0x11aa189c07500d6 0x10f422f431989b6 0x24c195814a8637 0x109c20e8a068297)))) (q (q (q (w 0x107446d80e8863b 0x143f0431f884e 0x13e4413432b8fbe 0xecc21f831e8663) (w 0xbce1b482f31642 0x12f4310803908b9 0xebc01440398c82 0xcf62868586863f)) (q (w 0x9da1a1c0b90f61 0xd163d982778022 0xd6e1c1848b143d 0x2e7a1aec383143d) (w 0xfd41bf435f8b12 0x3c6078802886c7 0xd9e2ea8b930cd5 0x287a071c0e30051))) (q (q (w 0xdbe254872508de 0xa721b8c5090e49 0xcec120888910b6 0x2c40e4379866a) (w 0x234059437b90a2 0x1a04076819505ca 0x2ce26681690872 0xa20b4c2fd0051)) (q (w 0x36c01442ab8556 0x37e06f802881b7 0xa2079c0f30051 0x18a401442e58c46) (w 0x68e0d1802885fb 0xa215ec2bd0051 0xa3c01442bf857e 0x6960d28028851f))))) (q (q (q (q (w 0xb3a0d4c1a90051 0xa5c0d642cf852e 0xc061808028835b 0xa21c0c6a50051) (w 0x277c01442eb85d6 0xe1e3938028870b 0xa2148c2910051 0x294c014438f94de)) (q (w 0xe5e4ed80288723 0x2d7a1cdc8e70051 0x494014439f852e 0xd061a08028824b) (w 0xa21d2c9b50051 0xa5c01d43af915a 0xed634f80288077 0xa21dbc2970fd5))) (q (q (w 0x60c01443bd877e 0xd614b80348307 0xa21dfc3c30051 0xa5c15643218642) (w 0x73614b81cc855b 0xa2004c0090051 0xa5c0a440e781ce 0x2fe05f80288293)) (q (w 0xa2036c06d0051 0x8c227402985de 0x33c01682a08047 0xa5e2438aba805b) (w 0x2f720a5c14b05d5 0xbec08f42ef82be 0x93441743c188ca 0x47a1e1c8211076)))) (q (q (q (w 0x47e17d87df049a 0x20941e2c28d102d 0x20ea08fc3c3023e 0xf043f683c382d6) (w 0x344023411f823e 0xb046228284808f 0x1d52068c4f90c6a 0x2ba142c12309f2)) (q (w 0x18c3b7844f06ae 0xab402981e103a2 0x186c6048a790f1a 0x11c06887bf050a) (w 0x18d41c784f9029a 0x48c41d87ed10ea 0x47c17d8047888e 0x7440f980ea815f))) (q (q (w 0xe2430d8a790566 0x11e41a9831d01d2 0x11f46008ba308ee 0x13e431a84871706) (w 0x11c057832b0fc6 0x904122811f088e 0x11e182823d0612 0x2be1b285b11855)) (q (w 0x346037848b0229 0x3ae07080d50791 0x154a08fc2370359 0xeca0f9c593034a) (w 0x20ba11bc58f0472 0xb9c10c85d50de6 0x18da11ec7e10cfa 0x163c1d9428581ca)))))) (q (q (q (q (q (w 0xda446581c30922 0xfa420f8248855b 0xf7c15688cb087a 0xb32142c28506d2) (w 0x5245ae42ad898a 0x5261b4807b005e 0x62e1e3818b0725 0x2bc0388b7d002d)) (q (w 0x185c21e839f06a6 0x189422c88530452 0x2b2114c58f06d2 0x9241cf8353083e) (w 0x2b62c78369087e 0x9ae00b841f04d5 0x10dc00d81531219 0xd443a8877d0752))) (q (q (w 0x2b45ae80c101ba 0x9ac26384ad050a 0x163c11484d1097e 0x52411b431d86d2) (w 0xda411484bf063a 0xed41e641498b1e 0xc6c30b824904d6 0x1894078890916ba)) (q (w 0xda40a481830b1e 0x27c0fd87708293 0x60e0a9876317b6 0x281404f81fb0f1d) (w 0xa1429081830f02 0x3c41df41838906 0x8a6188878c83f7 0x1e3a11bc437050a)))) (q (q (q (w 0x281428f84e1013e 0x13843b8426b8f02 0x27c4b8863d0ec6 0x10f43ca80c10a3e) (w 0x60c11b826b095a 0x1054214841f086e 0x8de14281490906 0x5c4489811f0a9d)) (q (w 0xda431282370472 0x47e20f84290b1e 0x5c00c8353063d 0x7ec20f84290472) (w 0xda40c184ad023e 0x10a421b84150292 0x28bc3ca411f883e 0x185c03184bd02a6))) (q (q (w 0x1e043d98aa70ec6 0x47c2d7800b0a9e 0x163c14283690c4a 0x10a421b81490906) (w 0x54c3b1411f883e 0x60e114800b0f02 0x1be40f980d90a9d 0x163c1b486250b5e)) (q (w 0x138404f885883e7 0x12b40f9882f003e 0x10a420a85210a3e 0x10dc0c1811f083e) (w 0x47e14281490906 0x7ce21f843d0491 0x47c0fdc2cd1075 0x47e0a4848d0906))))) (q (q (q (q (w 0x245a11bc48303f5 0x9261e6823980e2 0x9ae13f867d04e5 0x8de0a4848d046d) (w 0x9ce06285e112bd 0x13e1d6804f0571 0x104c19180990441 0x154a04cc5d30a1a)) (q (w 0x24ba0d4c5b30352 0x1f0419e832705ee 0xc463058aac85ef 0x1e32056c43d0159) (w 0x120c3c0831b8016 0x8a218ec2850292 0xdcc28e814f0bb2 0xc7e13f882f09c2))) (q (q (w 0xc3c16083bb031d 0xa14223831f027e 0x47c0a484830b1e 0x63e1b482c7046e) (w 0x1e6c187c4bf003d 0x163c0c7867d04d6 0xcba0c7c27f095a 0x47c2c7818f0b5e)) (q (w 0x9c447d83ac831f 0x1a242fa85eb03ee 0x7bc0fa82b083ef 0x174c268817083df) (w 0xc9c25f81ef0bde 0x154c305861903ee 0x163c312854f0cf2 0xda4163811f091a)))) (q (q (q (w 0x7be0a4818f09a6 0x7c11c88df0e89 0x92418741f5894a 0x7d42a5862512e6) (w 0x134c0f785b1034e 0x69e1b4858f023e 0x7d641789770fd9 0x111c0d3862f027e)) (q (w 0xc740a484ad0906 0x63e0c7823709a6 0xeb4097813500a1 0x237c1aa807b007a) (w 0x12fc0b8403d8472 0x244c22b86f1007a 0xb1c0f785b1031e 0x47c0a4858f06d2))) (q (q (w 0x174c28688c4807b 0xd52028c4bf02e2 0x95c25f88df0ebe 0x1fb40a782290506) (w 0x12b427089770a3a 0x4bc0288858825f 0x1e343088483105e 0x1be448985530b66)) (q (w 0x8dc2c7836904f6 0x1472028c149050a 0x20bc2708abd0306 0x120c0d68031006a) (w 0x4fc2568285007a 0x52411b844700a2 0xf402881ad080e 0xb3c30a82b2806b)))))))) (q (q (q (q (q (q (w 0x102c20484030ce6 0xc9c31784bf002a 0xc41d6818b006a 0xda431281ad0026) (w 0xa1408f84830b1e 0xd601e80510292 0x19f433282cf0565 0x4bc1858688825f)) (q (w 0x153c2fa860b0c32 0x16cc1168bf101ae 0x189401a82190402 0x47c246858f06d2) (w 0xf40288149050a 0x7d43c6403589a6 0x151a01ec859095a 0x6d42b381dd0b86))) (q (q (w 0x14cc2bf86f103b2 0x153c0c287b30c16 0x16bc37c800b0476 0x241648125007a) (w 0x47c24182850c4a 0x6a40a48457046e 0xf61b4858f006a 0x237c04c80550e89)) (q (w 0xef41da84a5003e 0xa3c0a484530c4a 0xda42c781a9064e 0xf41e580350c5e) (w 0x52a028c5b1023e 0x55428e84d9026e 0x4c443e878d0ede 0x194c028861105ee)))) (q (q (q (w 0x115c09281a90c5e 0x12b401a803d0796 0xa142c78149046e 0xb243f685b106d2) (w 0x14601a803d0796 0x134425f81fd02e1 0x1442a7861105d6 0x18bc1b4858f0c4a)) (q (w 0x231a01ac03d006a 0xb3c0b8828302ce 0x184417f82730ede 0x1efc48985530c7a) (w 0x163c1428369035a 0xf2c194862f046e 0x27c124801e807b 0x163c1b4803d11be))) (q (q (w 0xe74060811f0796 0xf2c142878d0292 0x12ac09580b4807b 0x7a028c6430a0a) (w 0x47c1e5803d0132 0xd40a4845500a2 0x45c0e6401f8c5e 0x189400f80af04f6)) (q (w 0xca401a811f06d2 0x2bdc2e98310803f 0x9ec48983ad002a 0x4c01b802f1162) (w 0x163c1b48051003e 0x115401a811f0906 0x17d200fc3290292 0x18641168bf1025e))))) (q (q (q (q (w 0xb1c2d9854f0aa6 0x163c14283690c4a 0x7e00f862f023e 0x6a017c055009d) (w 0x8d402c87510a8a 0xa1406e8351075a 0x6b411b80c1023e 0x18941b4854f0b66)) (q (w 0x6e2c78913006e 0xddc01ec927105d 0x6b400d8071075a 0xdc09f85af0b66) (w 0x189422389130a9e 0x8dc08f858f06d2 0x6e0a48483003e 0x6c01a836901b1))) (q (q (w 0xbe378802e803f 0x186430580dd06aa 0x7c2a985b301de 0x47c2c783690036) (w 0x231401e813e8037 0xeb41bb8af70816 0x16cc37b80130062 0x184c0f980ad0b5e)) (q (w 0x244c2a780af0c1a 0x111c00d8be30f2a 0x120c2c783690c4a 0xd411b811f0292) (w 0x10fc01783528027 0x2f8c3ca83b50c1a 0x163c0d48035023e 0x3c4009828f06d2)))) (q (q (q (w 0x10cc1ba40138026 0x7e33d8b568037 0xa2017c50306e1 0xa617e8635057e) (w 0x271a01ac4d30f7d 0x27f459a802f1146 0x1884241889b006a 0x9dc3d9843b0f7e)) (q (w 0xde0268bf4806b 0x1eb43dd83fb0425 0xa6c1128596807b 0xcec01e865d0bf2) (w 0x1eec4f7851f07ba 0xf601a87b1148e 0x1b0c04d84f5005d 0x443d987bf0606))) (q (q (w 0x1d5c017c0350f62 0xb401e804d82ae 0x5643df83090602 0xcd201ec0350f62) (w 0x1dd40ac803d009a 0x94c3098896807b 0xf43da868115f6 0x1efc3d9861f0b5e)) (q (w 0xd43d887750022 0x13e459c403d8a7a 0x92c2c785ee809b 0x10542d785c30d86) (w 0xc140ec81550a3e 0x3f419683450c6a 0xc02027c7bf007a 0x14632e85f910c2)))))) (q (q (q (q (w 0x554028804f0669 0xd43d8803d0f7e 0x136340804c807b 0xd143df803d0f6a) (w 0x13e38787aa807b 0x2f143df403d807a 0xf601e80518f82 0x15618080cd06f1)) (q (w 0x5ba04cc0110f65 0x22439240ad8712 0x2b42c2853904b2 0x99c16b40898f7e) (w 0x8fc40340ad8446 0x1a0459c40b59446 0x764595839081af 0x84c24583db0eea))) (q (q (w 0xc1c2f786350242 0xcd412f83050cb6 0x10541fc85170676 0x1eac26c87ad0f76) (w 0xd43d884dd0e1e 0x1dd405e875681b3 0x1b6a05ec15502ae 0x2dec0568309060e)) (q (w 0x2f4290833b066a 0x35c3da80d909c6 0x163c38785af0f56 0xf426c87ad0f76) (w 0xd43d880890f72 0x10cc17a40898f7e 0x1d5c0ad802e815b 0xc1c19d82130832)))) (q (q (q (w 0x1ed426e84e3017a 0x1eac01e84d9015a 0xcd43dd87ad0e1e 0x136405687b5017a) (w 0xbe38787ab007a 0x1dd401d86170b39 0x12c402a83030602 0x187c2d7802f0a42)) (q (w 0x137427180bd0f7e 0x1c3c3d580ad0f6a 0x1eb43dd80890af2 0xf426c80350f62) (w 0xd43d8809900a2 0xee01a8342805f 0x11341ed80cb0691 0x27bc28e84e30896))) (w 0x12b429e87bb0a42 0xd43d88155005e 0x7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,6980034645),(4,15504023604),(5,16980287575),(6,8412152194057900466201),(7,17114218662),(8,712789),(9,1876181),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,123709958037664),(14,463922444504342535),(15,140202833731774),(17,46730586431493),(18,876630),(19,1035953268822188056),(20,118211795427380),(21,15503990999),(22,5704687621),(23,125908846706728),(25,1040450275608494213),(26,14295564328),(27,32039153918680209994088487),(28,626464763342037829934531534982),(29,123706333126696),(30,69217201850956770013675545),(35,69825431330863),(36,468422192754098183),(38,139103322210519),(39,11274813480),(42,42038985524970851180717482400423346201),(43,1013431976714764433),(45,144128933447737351),(48,1148541614467727558),(50,122105418783584289196154916),(52,7895895594564756512854),(54,16911859736),(57,14499438108649850052614),(59,55528894341140),(60,14295769241),(62,127558852378790),(66,8043753302521682133125),(67,125354191757412),(71,13503588686185123004494),(75,140203303690433),(76,117659019157544),(77,14899576977),(78,118209849376915),(79,17114554581),(80,1013430876867526816),(81,12483698833),(82,140204712845519),(83,139103590695076),(84,9335043405928150999180),(85,932333093527847048),(87,134155788370125),(89,1139534415011127380),(90,4685968447862754123823),(92,15100207189),(93,572010484829118496),(95,117108995465268),(98,1153061708849963198),(104,968361891083747463),(105,17114833111),(107,1139534415682830551),(109,10000425012),(111,117107988783156),(113,10268876852),(115,118209849376820),(116,8043730788922128744582),(117,112710210723974),(118,1139534415548506272),(120,14295408692),(121,117107988668468),(124,84024845910152614923919366),(127,9445872500154771898583),(129,1564849),(135,548888),(136,140204176105638),(140,8456593494),(142,1044962122311327879),(145,16913187028),(148,1098997070630109317),(156,262462633281675482617090310160),(157,137454054760658),(159,139649050722388),(163,9445746397715736731808),(176,436884902143926289),(177,9445777926760881823889),(178,972895726811005060),(180,1417268),(181,1843393),(187,139654956302400),(188,76170628674978484984578208),(189,141304223498304),(190,66498890031568349148127273),(191,140203236565207),(192,17114833089),(196,122060220711059),(201,144128933514870791),(202,140752589643984),(203,69521647351997886754103337),(204,10773348923201055662084),(205,722988418703555085364703068164),(206,4685945929314459148375),(207,2109625644956342821478427317796870),(209,92919806599220),(210,125905424130100),(213,1139528367697231896),(214,774711505958502453),(215,8560302678328850612356),(216,5839159363),(217,936843840987472014),(220,140202833780944),(221,1324083581899038726),(222,1324114368627269641),(224,628941247698933842577433174152),(225,116008745582729),(234,139103523487844),(235,17114652865),(242,77380550686333686760734917),(244,8302034752147771941024),(245,15101239429),(246,77380587539282838314983444),(248,4685968447862754230310),(249,117112150016204),(253,15034138720),(259,127558450077903),(260,16980435089),(261,140204712976574),(262,1010191112170181827389920133152),(263,139103657795686),(264,1153045214095073440),(265,2150158271677774314969489882955825),(266,123709353992340),(267,4649056922773817245740),(269,633902378470208089878615564374),(270,17114833121),(271,139098421985304),(272,12483674284),(275,463926289976598566),(277,9335065932723589333078),(279,1044953875101622408),(280,8301823051074750234764),(285,139103657705574),(286,140202094542912),(291,17114456257),(294,15101255893),(295,9335034403677772824780),(298,140752589545625),(299,106113610686599),(301,141304223744096),(302,262472608248019529044683407392),(310,936857587298934920),(311,123709823836305),(314,9408852910117939150934),(317,15369609380),(318,2109578592655568337670221215186950),(322,15369674905),(323,140200484732979),(326,16980304085),(327,1466420),(328,14429610036),(331,8560329705424642769032),(332,3800484196624749502471),(337,14899749018),(338,29139474259987),(339,4095636594410358423596),(340,138553902006377),(341,9002839868169239298100),(342,1139532216122646624),(343,12752191654),(346,118211594543302),(347,382835107532316694),(349,125358687682645),(350,12416524340),(351,12416393268),(353,9076798003243573199052),(356,1581108),(357,963875880353570880),(358,139103255052384),(359,864792844556238901),(360,118757994471557),(361,139103254085719),(362,139103724937380),(364,4021768548371941965830),(365,123709890871429),(366,55531041619973),(367,104465953792135),(368,1044962121573064870),(369,140204712845502),(370,16980549684),(371,1581230),(372,1013431976446238880),(373,1425460),(374,139652271947863),(375,140752589668557),(376,98531513050719486512644174),(377,70126147159865128042274952),(380,175654130839355399),(382,16443416628),(383,15235268792),(384,2072628),(393,1143994579432841342),(396,53332421566486),(397,117108189618200),(400,1148557008368713780),(408,1026944425064693846),(411,1002751381052680664796064972806),(415,14429618323),(416,1031425480744665140),(419,80273342496835),(420,32040223973969267557703684),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(429,14430101657),(430,14497276111),(431,130857387614374),(432,1459221259950268420),(433,1468287283748200454),(435,77380661420849021664755887),(439,9076770979995802992680),(441,8560329674632410701911),(444,2150158270771006118245676328681492),(445,7181361236),(447,1468220762757849094),(448,1108019661100974132),(450,17114013748),(451,16979968052),(459,17114267700),(460,572024229798355023),(461,1031425481684066356),(464,1468225711097044998),(465,14942245541958624911366),(466,135251675521076),(467,138001058357342),(471,864782396376481844),(475,139103724306485),(476,12819243173),(480,139094060073024),(481,16913014880),(482,1139533865456238676),(484,112709740839044),(486,113809252466820),(489,120406322233476),(491,224307217989731),(494,53332622811168),(502,3837386693622905561120),(504,73752592523266994969149581),(511,1035953273654026336),(512,3837386691975785865248),(515,121510330744965),(518,1108009218089877719),(534,17114521793),(561,9261364524272049627284),(563,1153049061714428077),(567,119861197504711),(571,122060287959238),(574,15101255887),(596,135254628827351),(615,15089733919008555704326),(630,113260906021007),(631,923334141616988300),(650,15503605935),(667,15503655084),(671,468400752277233669),(678,88515048620080),(683,139102718173331),(684,140204712984807),(688,15503335559),(694,122060220809414),(699,140203236311206),(718,122060220809369),(725,936844940499099784),(726,200118431744044),(731,16980287641),(733,139103590523025),(740,1648378493358686254),(741,1648386740299874350),(755,11274715176),(756,3837377684775725506565),(772,436871705521209361),(798,436871705521192977),(810,9076599816266760175710),(837,15503843494),(840,1787965337157812228),(841,101165808427141),(842,1751958533056086060),(843,1823994134176776196),(844,3318039),(849,3318025),(851,1139538264443338916),(853,17248010304),(854,55528894308372),(860,13221666901),(862,3252517),(863,139103590686896),(865,2072750),(868,8560329672983143260247),(869,30226281675577079130800132),(871,3350823),(872,1769972931565568044),(874,1783483730447679532),(875,2072749),(876,1819512527466643500),(877,1842030525603495980),(879,12349464742),(883,14499618272979467206722),(888,1564844),(890,76774722528260949912895504),(892,139103590449316),(893,3318085),(897,3252551),(898,3318087),(900,14942340130748496445506),(901,25389877416324768745963524),(903,12953387048),(909,2089213),(910,3318109),(912,14905541226988472442912),(914,981897982156013608),(916,80273342496875),(918,486445391383175204),(920,756685010740740136),(922,1026900988382969956),(924,954843394345042004),(927,864771401797632064),(930,138548264091780),(933,1143994578694602878),(934,963850593599782998),(935,1035908187637710950),(936,684627416702812184),(942,6789176495438848925732),(953,122057334718606),(957,5704802357),(958,1008886589873487968),(969,16980435128),(971,15503909077),(977,139103322210457),(978,16980385945),(1002,53882311630898),(1021,31435797930627401569869830),(1023,262473816140654821465296781316),(1027,554003234286264358),(1039,14905541226988472623148),(1046,292756517445337105),(1067,391835709717291015),(1071,104464343220365),(1072,46732801359897),(1076,108312969494662),(1077,238713322386694149),(1080,130306355789908),(1086,53330676359185),(1089,88859885128367218314510342),(1092,292763115857379348),(1093,1139544861513105604),(1094,977386682524008512),(1100,191321466445903),(1102,29140078370836),(1107,571992889958408224),(1108,31435797845041965414162437),(1109,1139538264174731440),(1117,118210855846020),(1129,8560329703775375245478),(1132,1108004270019068039),(1135,1745043),(1137,1071984270166769830),(1140,76473118393303624419164336),(1143,123709555400902),(1144,69825498669118),(1146,3959857172),(1156,118761551667348),(1157,972865490711117969),(1159,972878685320454277),(1165,9003033546046249164948),(1169,3556933651),(1171,69825498636358),(1172,16980336855),(1173,292756517445353489),(1176,3837377660034230853670),(1177,53330676531225),(1178,88859885128368867581952006),(1191,88512363921416),(1194,382835108740366361),(1196,13221142548),(1197,69825297104947),(1198,1013430876934627488),(1201,1567303803656110161),(1202,35736879570961),(1207,16980123801),(1211,4685909894469454929945),(1213,104464343261326),(1214,118759605084308),(1215,69825095983126),(1223,69826371084375),(1224,118761685827731),(1232,9445872500154570481824),(1236,56631627399206),(1238,127005942497415),(1248,12348547111),(1252,139103522553920),(1253,1040455223477846152),(1254,1139534415213011092),(1256,55528894382121),(1257,9445881518900173586611),(1259,1040455223477338247),(1267,3173137230899041058820),(1271,572010485097603104),(1273,1153061709319692478),(1274,1148557008100319422),(1277,140204712845505),(1279,12818325536),(1281,10805051408),(1284,1144034165945630846),(1285,936845490254913669),(1291,139102651064468),(1311,468430992672219143),(1314,3837377657284981891077),(1315,69825297129531),(1317,140202632470741),(1320,32038858743756181790359570),(1324,382828510462550021),(1327,1153039714992767040),(1330,138553432137854),(1339,972878685320454279),(1340,118210252128422),(1341,56631627014151),(1348,140203236540631),(1355,53330676416537),(1357,1026917481862799460),(1359,14905446628855839596585),(1363,981902380337037398),(1365,140203236507863),(1367,118761685926023),(1376,122408425186410819356295234),(1377,119688342092277903713206338),(1378,1108013067185807526),(1380,1004420928095387712),(1384,1108004270019068111),(1386,436884902143983641),(1406,1153060609606852828),(1416,756688860038086696),(1421,50583239565337),(1423,60480052568102),(1427,140752589611168),(1429,46733808017433),(1431,46733204037657),(1432,15101255873),(1437,120960776315013),(1453,59380540940324),(1457,292768063391211537),(1458,118210252030003),(1461,9335065929974743187604),(1462,126459138875433),(1468,139102651064525),(1469,123314344747336099095494722),(1472,118761685901447),(1473,15101255815),(1474,463926291520200745),(1483,3837386660635610390535),(1488,1013431976446263501),(1492,923334691372802184),(1495,9335151498367663227076),(1511,51682885181459),(1517,981897982155816976),(1518,1153045214564819104),(1519,35737148006417),(1529,19948751844240868136501252),(1533,1008926177124515936),(1534,1153060608801571021),(1536,122060287959187),(1537,9445872504003733618864),(1538,454892702778335252),(1553,972878685320454291),(1558,382835107062530056),(1572,140754603163873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d41b784d50f7d 0x1ec404c802f0916 0xf601e8775006a 0x130426a80a50e49) (w 0xf43e0802f0f7e 0x13c01a87b10132 0xf401d87b4807b 0xb6c26581ae8077)) (q (w 0xbc2c78433040e 0xec3d9803d0f6a 0x45435c83aa805f 0x236424584430386) (w 0x1cc201dc48b0716 0x18d401d8b11067e 0x1efc49487250852 0x1ec4245835d05a2))) (q (q (w 0x2b5201dc159006a 0x179a01ec81f0426 0xec3ba844d019a 0xf2027c0350f62) (w 0x1a8c40f403d8e12 0xfec20b866300ce 0x1dc16e8041007a 0x179c06682b7021a)) (q (w 0x1eb43dd8513148e 0x5544f7802f0f6e 0x1ec425887750f56 0x138c02a402f806a) (w 0x12c43df802f0a3e 0x1eb43dd89ef009e 0x1ec438787ab02aa 0xee01d8775006a)))) (q (q (q (w 0xec3e080d30f7d 0xf6266804c8077 0x28425d81e908ed 0x13624384f902be) (w 0xec3da804f8866 0x14606782dc8077 0xd43d8803b0131 0x8444d08a08806b)) (q (w 0x6aa01dc48701fe 0x2cc3b040558016 0x21ac34b87208113 0x119402a878c8133) (w 0x72c1928a7880ab 0x208c0028830815b 0x1d8400287628167 0x33e5cb8098817b))) (q (q (w 0x190407680af154d 0x187c2668afd0c22 0x1e8a06cc15f0d02 0x3b634082550456) (w 0xbaa08bc1a50069 0x80c01a411f8b56 0x4962e8835e8243 0x4ae284850317f5)) (q (w 0x10ec5bc803908dd 0x99436d40398716 0x229c19a833b060e 0x5546248824825f) (w 0x1d8c05c87608263 0x4de02a8780826b 0x1d920a4c1690de1 0x1e0a0a5c75302aa))))) (q (q (q (q (w 0x1b20b7c15102ae 0x3a423c41718602 0x11f424382e90952 0x15b2074c4f91706) (w 0xa44074418386a2 0x8c2074c14f0c6a 0xbac378809310be 0x6a0c5c14f02d2)) (q (w 0x18341f8418f89fa 0x5045ed82b9027a 0x13b400d84f30286 0x3c417e84c7051e) (w 0x5060a48144827b 0x504093821517b5 0x5c40a880f1029e 0x62c09a818f027a))) (q (q (w 0x3a40b88151029e 0x3a4180883a81d3 0x222a074c17102aa 0xdcc01a41358c3e) (w 0x5060058744827b 0x5043a68483175d 0xd4c3a2834f0c42 0x50e58d87388283)) (q (w 0x504127848b02c9 0x1d141e683c907a6 0x1054136802e8293 0x1364145851f180a) (w 0x16402082c313ce 0x41c028810d089a 0xd1c17d873f02aa 0x1cd4008835306a2)))) (q (q (q (w 0x3341aa834f026a 0x52431a87510e72 0x1d141e98141049e 0xd2017c3cd0792) (w 0x6bc35680518b2a 0x1cd4017877d0866 0x3341aa834f026a 0x93c0a487510e72)) (q (w 0xf341e483d30282 0x50c3a8402f8e8a 0xde20a1c1410292 0x60439f81550802) (w 0x15ec0a184b1095e 0x1843a7877d0a6a 0x334017874b1512 0x4d439a81490ea2))) (q (q (w 0xd3c1a383550e52 0xf4c127835306a2 0x1ce41e683c90e8a 0x440d8402f8282) (w 0x50e008837a80c3 0x4aa0b8c4f704e9 0x5bc0a5412b89f2 0x59e0b382568297)) (q (w 0x23a2043c0871535 0x19dc10d416f849a 0x2d612180b48303 0xa62011c0cb0045) (w 0x9e401a40cb8a6a 0x63e13f80348317 0xd20d2c5910069 0xb0401a41a78b16)))))) (q (q (q (q (q (w 0x6ae14080348353 0xd20d7c2710069 0x20c01a40818102 0x1c603880348107) (w 0xd20d1c1a30069 0xaf401a41b1858a 0x6fe0df80348387 0xd20e4c1c90069)) (q (w 0x68401a41c7838e 0x1ee03d80348343 0xd20e5c1e70069 0x71401a41cd83f2) (w 0x7660ff8034838b 0x74201ac2050069 0x74c0d641d183a6 0x74e0e982ce835b))) (q (q (w 0xf341e98183049d 0x1d141a983c90282 0x340e183a68307 0x140c184d90256) (w 0x18740a487510e72 0xf341e9824f0c6a 0xb9414783c90282 0xd4c1aa83210e96)) (q (w 0xd5409a8745005e 0xd2002c745069e 0x71c2ba402f831e 0x18bc4e982b08283) (w 0x50631981408307 0xc5415781bf05cd 0x1243fd41e78352 0x7be42b80988093)))) (q (q (q (w 0x7d6243835111dd 0xa7a0fbcb1f1089 0x8606481090042 0x120fcc6f114f1) (w 0xc601881cd013a 0xd82017c1a9005d 0x237c00241cd87c2 0x7fe219829683fb)) (q (w 0x10e53d80431859 0x11e2100c3a30899 0x8ea101c47f072a 0x81e2328205876e) (w 0x37607780dd0009 0x116022804b0211 0x238a025c4071675 0x742077c38d0392))) (q (q (w 0xa5404e82b304a2 0x726169883a813b 0x88c0c382650eb9 0x84e08b83408423) (w 0x20d210cc5811261 0x16042bf88330012 0x76270801c8437 0x4d2111c01307fd)) (q (w 0xfa41b341358a72 0x18fc2da8651070e 0x1c6c41d422585ca 0x1442e680ee8453) (w 0x8ae009884481df 0x8b6223842d0245 0x60e2ea81bf0305 0x7d2118c0130551))))) (q (q (q (q (w 0x12e400a80170032 0xd5c59541f58992 0x7b606681ed046b 0x5400c80170009) (w 0x7c3368643002b 0x51a00bc62d09ee 0x154200cc4ff091a 0x51e30f85bd0342)) (q (w 0x39e0e181c501cd 0xe5a11bc2cb0fbd 0x6c408d42398386 0x83e107884c8237) (w 0x19ec00f80c50029 0x8fe04a8014818b 0x46a0c1c18305cd 0x46e245808302b2))) (q (q (w 0x279a121c71b0f19 0x43401180411246 0x554124c0cd056e 0x1dec23282430497) (w 0x194c3558a5e8487 0x46c1148243049f 0x90e365829c8237 0x43408380410046)) (q (w 0x28621980a084a3 0x10cc33d815f0a5d 0x46c129c48709ee 0x46c06988208237) (w 0x46e38d812281a7 0x46a11dc23b1099 0x87409140d381a6 0x95638d8820843b)))) (q (q (q (w 0x220a0cac1950029 0x95e29a80cb06fe 0x7a2069c0d30471 0x15c0ba83b10976) (w 0x15e24384350102 0x153a0bac5010029 0xa1c14e41e9834a 0xc5c0d481828473)) (q (w 0x3002069c0d30cfa 0x1ac0028189073a 0x31c226418380ea 0x10cc0b8852e818f) (w 0xd820c4c6771342 0xa2c2278c050962 0x9ae1b0844e84b3 0x3c2ea805303a1))) (q (q (w 0x18b4309861b0ce6 0x5640a68aab0b3a 0x194c1718a650f1a 0x8a454b800f8236) (w 0x8f2029c0d3060a 0x746008814d849e 0x8b2127c22d0fd9 0x8f43558a5f13f6)) (q (w 0x14e329801100a6 0x25e04b817f0fc9 0x24c40f182450379 0x10b43f341bd831a) (w 0x15e42bf8581012e 0x2941128174812f 0x296316867513ea 0x19b432182ef0029))))))) (q (q (q (q (q (q (w 0x7c33d862d09ee 0x13fc17780c4803f 0x18bc029867b060a 0x8a456a800e80a7) (w 0x5d602980c581a6 0x194c35589f3049d 0x5d6194817503c7 0x3120e8c31503a1)) (q (w 0x14c0ba823d0652 0x7440f140c5800e 0x5c2a68bdc82eb 0x14c19484f70cf6) (w 0x4c419c4017818a 0x48c31f80ed0f02 0x19ec0038053002e 0x7c11e4017818a))) (q (q (w 0xca40628017000e 0x5fc2ac8844802f 0x7e06985810af2 0x34a029c0530665) (w 0x4411e4097812e 0x5c0298097812e 0x85c597800e802f 0x99413080250ca6)) (q (w 0xcd40aa800e80a7 0x5c003822900a6 0x12007c32901a6 0x26c0d98a0b0122) (w 0x299421b829102b6 0x97c32980a50ede 0x34c007801704d2 0x3e08d81750652)))) (q (q (q (w 0x10dc42686751805 0x2db404b82690ed2 0x34c00785790afe 0x48a00bc01704be) (w 0x5c2bc801f0ab2 0x874129800f801e 0x122007c255001e 0x5ac3ef4017831a)) (q (w 0x1261fa8014803f 0x14e2858a4b001d 0x56c5d4823f0161 0x25e21280148123) (w 0x2960d58ba90122 0x142409684ef0029 0xc94049809b028a 0x24a40ad86c30606))) (q (q (w 0x6cc28487728137 0x2560ad8425012a 0x2c631a809d0e95 0x29e2052c15b0149) (w 0x3160e381410c32 0x1bc411082930565 0x4b628180148237 0x4c606882d10009)) (q (w 0x46a024c5bb0091 0xbfc1578147037e 0x134425f80148237 0xf3c1c18084828b) (w 0x216025807b06d6 0x2abc568804b0009 0x120c21d863511be 0x51e25480148097))))) (q (q (q (q (w 0x121c23e840d0029 0x22ac237816e82eb 0x3fe243868101fe 0xf320b7c6f10235) (w 0x1804231417f9702 0x6ce21981b88357 0x1f20dcc15300b5 0x17c34b407d838e)) (q (w 0x7460f581fc80bf 0x78e19a8bdf103d 0x15dc088891b0ae5 0x14431785cd038e) (w 0x70619281c08223 0x2112049c09312f5 0x120fec78d050a 0x1f82038c07b00e2))) (q (q (w 0x1dec3f8407b85f6 0x159401b8566842f 0x87603d882e806f 0x30406689cd1045) (w 0x73e0e782ae8443 0x89642780531051 0xc408e86191359 0x63c0d4802f03b2)) (q (w 0x20ba017c1c7034e 0x8ea018c85900a6 0x20d208ec465027a 0x2b0c047413d841e) (w 0x5343f7408f8e86 0x2094029883c829b 0x2d41848ad4841f 0x8a6114883c845b)))) (q (q (q (w 0x8f63fa80531021 0x222110c0530441 0x884114423f8016 0x64c08342218062) (w 0x91600f88168327 0x11d41d8844300e1 0x18c4243843309f2 0x209a127c389034e)) (q (w 0x1f9a129c84700a6 0x1ea12ac84d05f6 0x1f7a136c2550f2e 0x9b6136827185f6) (w 0x9ce417802f0fd9 0x292136c25504da 0x234c28180818102 0x54c17d81c70eb6))) (q (q (w 0x1ec1c481a70492 0x29612a826d04e6 0x954127802f0fc5 0x532017c0a5043a) (w 0x92440d40a585f6 0x93e0aa823b0096 0x9b60d3830300f9 0x234c0c584670259)) (q (w 0x1a240e3807d05c2 0x69c288838904da 0x1f4136882e80fb 0x1f6329832d049e) (w 0x18642e184d90ca9 0x71c0a0835f11a6 0x4b61c48631034e 0x1a045fe85d10d85)))))) (q (q (q (q (q (w 0x10cc3408ac5032a 0x20bc41281c70c66 0x1f409e81a7025a 0x494361407d805e) (w 0x24ca092c225038e 0x494418820b060a 0x1644a74125844a 0x14c11081ff0076)) (q (w 0xee018825b0452 0x20c400781810031 0x494114825b0076 0x1f41128031034e) (w 0x1e5c3f84019805e 0xbe40087f50ef6 0x2142ab817f0029 0xee4948b790906))) (q (q (w 0x20200cc02f0031 0x1f60a5802f9252 0x1fb2042c07113ad 0x2140e8412582d6) (w 0x4740e4848d11be 0x119411d81a70246 0x51406e8110810b 0x3760e3868b01de)) (q (w 0x2162077c1b30391 0x8ec091808501ba 0x6600c8465040e 0x3040668a171035) (w 0x3760a88088810b 0x10407d82590401 0x43440d86990df6 0xa34390886b020e)))) (q (q (q (w 0x21412a813d02aa 0x119401280191002 0x25e2158096810b 0x5456481830155) (w 0x16fc4ac83f28157 0x25c04580ab09aa 0x1d6c4948a030a6e 0x74c3ef80cd0c7a)) (q (w 0xac3f1408b85f6 0xae3cb808b05f6 0xf7428e826b12c5 0x17f431c86590a3e) (w 0x30140ed83d715aa 0x10404c828b054a 0x4bc4358107021a 0x554390871d0df6))) (q (q (w 0xcb40e987928117 0xae04280190056 0x1bd2042c05302ed 0x554086805912b2) (w 0x1e5c41180cd105a 0x25e2328053044a 0x121c4c883131395 0x20b43b88097107a)) (q (w 0x2143cb8823019a 0x6401582250712 0xb9a015c46500a6 0x158400282950a2a) (w 0x5cc14184371416 0x2084066863d0ede 0x21341e187ed0f2e 0x21601587ed0032))))) (q (q (q (q (w 0x264401985610009 0x20ec3b78487086a 0x334042808b105a 0xc41c487971042) (w 0xac4068851109a 0x814015c01908ca 0x256c12081388067 0x6d460282190512)) (q (w 0x162400986c9108a 0x138409188510c7a 0x1cac25a4085905e 0x133c4bf851d07ba) (w 0x77c02e8101020a 0x21140da818d0b02 0x2142c480130d92 0x203411d801909c2))) (q (q (w 0xac41780110246 0x5ac0e440858066 0x1fb4015882f010a 0x2f3c0f740858066) (w 0x2d8a045c4e102aa 0x15840e7876f060a 0x74c04581c903a2 0x8ec00c8085065a)) (q (w 0x20bc0918851101a 0x8ea042c02b0066 0x21442c802b03ae 0x6f204bc0330fda) (w 0x1a5c366833500ca 0x21140c68581054a 0x55442b886b0026 0x48c428880d0032)))) (q (q (q (w 0x25c0158033105e 0x48c042885901de 0x660158033105e 0xf84257802d0691) (w 0x17e41cc844f089a 0x95a015c0cd10c2 0x2dec37386cf0e02 0x27bc200844d0962)) (q (w 0x242019c535004a 0xbc3ad40659252 0xcc015402f82a6 0x90a019c0cd004a) (w 0x8c02080330af6 0xbec01782b7021a 0xec10b8271019a 0x79c0a640238032))) (q (q (w 0x4c41340238046 0x8e011807a805f 0x8e01180110781 0x6345c28b97033d) (w 0x15fc00989c90067 0x10600c8023088e 0x9c406686ad0055 0x8c0208465004a)) (q (w 0x50c012402b8032 0x119401580a480f7 0xac17d82368057 0x64011857f0082) (w 0x1a6449180fa8047 0x222408381930db2 0xad2015c15511ea 0x5423788690886)))))))) (q (q (q (q (q (q (q (w 0x14cc0f480af0d4e 0x1a5c01f81b9147e 0x187c028815503c6 0x1a5c065881910e2) (w 0x24a4040876103c6 0xac06680c90186 0x85c2328155045a 0x64011807b051a)) (q (w 0x5423782b48083 0x216353827b0c2e 0x2bc10185090029 0x7e430c861b03d2) (w 0x2140d0816f0396 0x21c430f86351252 0x15e42bd824b1032 0x119414682170082))) (q (q (w 0x208a020c0190046 0x10411e803b0492 0x8c0aa846500a6 0x42c0f180668083) (w 0x1cc4f386970d42 0x30c00988270196 0x554116802b0192 0xba033c00b0fea)) (q (w 0xbe00580670af6 0xae40a80cd0055 0x2f402c833703c5 0xddc02880810762) (w 0x97420a8497124e 0x7405d8bcf0a3e 0x8b4015801109c2 0xae017821702aa)))) (q (q (q (w 0x16610b824b1029 0x138405d819d04b9 0x125401580590022 0x554288802f042e) (w 0x1ec02080190046 0xbe0a1882a8057 0x166005871b1061 0x164033c00f0165)) (q (w 0xae020802b00b3 0x1062bf82a5019d 0x29c3b380a3010d 0xc1415982ff0526) (w 0x20b408681db0672 0x18d40c6818502aa 0x163c4948084810f 0xa3404380cd1032))) (q (q (w 0x74c0208185031a 0x6403d8155065a 0x85a043c02b0046 0x2052043c087051a) (w 0x75400986f9046a 0x22c0208185031a 0x1fd204bc07b02aa 0x64043809700c2)) (q (w 0x2c2043c02b0046 0x10ec2418129155e 0x1241a440978c42 0x113c25884af04a6) (w 0xa2c0638929180a 0x20b40c989e70ee2 0x25c41180cd056e 0x156c23280530232))))) (q (q (q (q (w 0x12602c815510d6 0x21c02480610479 0x8c196802b03a6 0xe423b40238032) (w 0xae5bc84830256 0xbec0bd8b270fc5 0x11402189a88073 0x53c01c4043819a)) (q (w 0xac12284650492 0x2e4005801e8073 0x91200fc2cd043a 0x7c01580390ef6) (w 0x2cac37d81cc803f 0xae06686d9089a 0x15fc5cb86cb12a9 0x11c0f84039819a))) (q (q (w 0x11e2bf85c7036e 0xdc44185c506fd 0x3ec01085fb0093 0x1c1434c80030002) (w 0x23d436886c70db2 0xbe42b44001804a 0x1a5c001c045147e 0x414e85fb0516)) (q (w 0x647a80250db2 0xc4f38bf30211 0xa842fd828b0322 0x44448151053a) (w 0x1b6438280488003 0xf12001c6d10d8e 0x1cba010c023007a 0xff417884e90e06)))) (q (q (q (w 0x198c2fb86390aca 0x1162e383090cbe 0x2001c0770005 0x11940228021019a) (w 0x8600c8023003e 0x12624681a505e5 0xe29a88f50005 0x1c040f983631269)) (q (w 0x1cc5b589090d8e 0x12441380030182 0x7ac0388005007e 0x2054266848d0aae) (w 0x17a001c2cd005e 0x41c086819301ea 0x1a5c07b805a807f 0x78c01f80c90186))) (q (q (w 0xc005808901ba 0xe166802f003e 0x11419c800b01b9 0x7c00180b50612) (w 0x1140004003859a 0xc05c8001819a 0x8c00f8021059a 0x88c40b40038032)) (q (w 0xbe0d786c28043 0x156c010804581fe 0x6400185790046 0x12606682508043) (w 0x10cc23e81f50a61 0x53c03e84870d02 0x8c00f80210092 0x8600c80030af6)))))) (q (q (q (q (q (w 0xb340ea802f0d7d 0x8c001857b0042 0x9343f840038032 0x1843bd87f90fea) (w 0x4a404e80048043 0x188421d8635155e 0xf42ad88170906 0xf604a8014805f)) (q (w 0x2340cb83570151 0x24a401e84d50b76 0x7b4198403d8eca 0x1a0423e81f501ae) (w 0x334416803d08ca 0xf62ad801f005e 0x17a402182a50d2d 0xf402cc18d0a6a))) (q (q (w 0x334597889d0db2 0x1ec0238021005e 0x8fc06c402f8afe 0xce201ec1d5059a) (w 0x54413481e11382 0x15fc017803d00c6 0xce2bf8033003e 0x16416680d903a9)) (q (w 0x334597889d0db2 0xbc16680330172 0x15fc0e9804700f6 0x8400f832d0006) (w 0x208a001c0190046 0xbe029883d049a 0x149c0b881330429 0x20c433b81890866)))) (q (q (q (w 0xb3400582ad091a 0x282017c02f00ce 0x172a019c4cd029e 0x80438e87491132) (w 0xfb436c86db006e 0x22242bd85350086 0x2cc41e80330092 0x464010844701a6)) (q (w 0xbc06688f50022 0x9bc3b84021803e 0x2cc416883d099a 0x111c0668021001e) (w 0x8c00f8003005e 0x12c41040038032 0x6fc01a401f8006 0x6a446f82e700e2))) (q (q (w 0x63c02880030fda 0x8600188210fda 0x14400981e50759 0x249c2e1807106ee) (w 0x97420a898f11be 0x55434480bb0a3e 0x21444068021065a 0x138441085110ca6)) (q (w 0x86001801f105e 0x59c21b8a0b0009 0x57431e876f0506 0x2034428808b0fda) (w 0x2e1416c872c8047 0x8c0098845031a 0x745e7802111be 0x208400f882f09c2))))) (q (q (q (q (w 0x1fb200ec0190006 0x92c00fc00303ce 0x740088003101a 0xa8c09380908043) (w 0x111c09184d90306 0x1972011c4370506 0xbe2e381b7100e 0xae01c81870055)) (q (w 0xbc01580430ffd 0x1fb40168023165e 0x1dbc40688510afe 0x9aa011c0cd0c7a) (w 0x8040c6802b8962 0x1c8402081930df6 0x84011815514b2 0x203400c801d019a))) (q (q (w 0x5e200ec00310a2 0x1c4028801b045e 0x1234263815f11be 0x5f4422401b9076) (w 0x8c400d84c70026 0x642ad8821091a 0x6e001801d1076 0x1fb42238b310245)) (q (w 0x13e402b40219076 0x15ec02481510ede 0x203401080010af2 0x111c09180111076) (w 0x13e45d081748003 0x494416876f086a 0x48c24380010c6a 0x20ec00d8447019a)))) (q (q (q (w 0x60018019003a 0x1dbc1f6803f0db1 0x22240098081108a 0x5542ad823111ea) (w 0x21444068031013e 0x7da00dc859001e 0x1b1c3a081bb0b96 0x32c1f6840100e6)) (q (w 0x6c00988450a6a 0x8c4406801f02aa 0x42ad8859001e 0x20ea00dc0190006) (w 0x3c00d801d8366 0x6e001800110b2 0x211400a83d9002d 0x27c0088013048e))) (q (q (w 0x3c11887ed001e 0x6400d88590ab6 0x5e00180010062 0xc3414489d10455) (w 0x2a5a00cc859001e 0x1bac19a801904c2 0x74c42b823900e6 0xca400b832d02aa)) (q (w 0xc400d8859101a 0x3c00e80030002 0x6001800110b2 0x52001c00f1045) (w 0x25740d581f30276 0x57c263848d042a 0x20940258816802b 0x1e340288044802f))))))) (q (q (q (q (q (q (w 0xe2406240198002 0x100432d820c8037 0x1e140138535006e 0x1e1c3c486db021e) (w 0x72c5b2829a803b 0x14f4042811b0332 0x1a5435d801b003a 0xcd431a8305060e)) (q (w 0xb419d826704c6 0x1dfc04087530296 0x1e3c3c4803b1252 0x1e0c3c6805100a6) (w 0x87c00087810032 0xc6a00cc0010f1a 0x443bf80190002 0x1e0a00cc0190002))) (q (q (w 0x409b8001009e 0x21f410487528037 0x7600d80190002 0x2b04523802f0d29) (w 0xd642d687370e76 0x1e4c3c38b8516b6 0xbec3bc81d30422 0x16040c68789021e)) (q (w 0xa343bf80530f1e 0x400c801b0f1a 0x7e00087810f0a 0x9a40b089c103b9) (w 0x1e1c2bf809b0ea6 0x24a40428185003a 0x163c17d877903a6 0x1e0400c801b003e)))) (q (q (q (w 0x402a80010f1a 0x7ec076882e8003 0x6e07280008033 0x76245835b028d) (w 0x20ba00dc01b0029 0xee401a401f8b6e 0x71402882af0242 0x1a4c08980d50292)) (q (w 0x40d881590106 0x8e3d288168043 0xb44068833f02c9 0x2082013c00102b2) (w 0x10a41d5402d8d86 0x2b4016844f06ae 0x22ec0378aaf0c36 0x7406a80e101d6))) (q (q (w 0x9c06080010c6a 0x76000848b0096 0x200fc001003e 0x6400040278b6e) (w 0x1a40e04019803a 0x84361887d0ec6 0x40ac801d03f6 0x7400f8814805b)) (q (w 0xbe43e8020803f 0x1b0a019c01d03f6 0x3c00e807f0382 0x24a01ac00102b2) (w 0xc0c361802d0de2 0xcc05e800102b2 0x4007896f046e 0x74417801f088e))))) (q (q (q (q (w 0x7c2888018803f 0x394248890a8033 0x7ec017876f02da 0x400e80190016) (w 0x1bc002401b8036 0x223446f82d1022a 0x403c815901ca 0x6e00d8019000e)) (q (w 0x17241be855f01f1 0x263c18c8639124e 0x4bc12e86990e92 0x55c45380bb0e42) (w 0x842708035017a 0x2074007882303f6 0x7400080fd021e 0x64003801b1042))) (q (q (w 0x14440118000803f 0x208400c80070036 0x7c00c80070036 0x44b78236803f) (w 0x6c00f801d1042 0x7f200cc019000e 0x407e8581004e 0x6b2000c0190042)) (q (w 0x4d416a836d0466 0x7411d80010246 0x6e00c80210afe 0x400d82bb1031) (w 0x8400e80190b02 0xa200cc27d0003 0x40c16f401b8002 0x7140e181d90242)))) (q (q (q (w 0x6d400c401d8002 0x7e00083008033 0x38c0ac82910261 0x25f2010c0010916) (w 0x8e000848b01c6 0x9e000815b023d 0xa603580750009 0x5a2016c0010555)) (q (w 0x4078402f8002 0xd600080de8067 0xbf201bc00101e5 0x414740398002) (w 0xf600083808077 0xe1201fc00105d5 0x414840418002 0x1160008a508087))) (q (q (w 0x32023c0010e15 0x41cd400d8002 0x14600083a48093 0xeba02bc0010335) (w 0x400440598002 0x16e00080be8013 0xb2202fc00100d9 0x406d40638002)) (q (w 0x1a600082be80cf 0x68a035c001022d 0x4074406d8002 0x1c600081c280df) (w 0x39a039c0010425 0x410d40758002 0x243c61180048003 0x3c418407794ee)))))) (q (q (q (q (q (w 0x124033800480f3 0x7403880730076 0x1b0a00ec06b034a 0x2082024c63500a2) (w 0x1d4a033c013003e 0xcec00e82690136 0x12602f806f0092 0x7e432f81b5100d)) (q (w 0x10dc2f981630b86 0x2b540b0825f0ede 0x163c00e857f0076 0x201c1cc8b7a80d7) (w 0x17cc02e85c30402 0x1dbc35e843700ae 0x9a454f86db0daa 0x7429e825f04ca))) (q (q (w 0x20340338465004a 0x29e40da833b0b1e 0xec0358305060e 0x1bc0338a59114e) (w 0x20ec344801d0afe 0x1ae0248653065a 0x802039c06f0669 0xae37d83a30056)) (q (w 0x1ee1a5834d0ad1 0xac35e805d00ad 0x14f41328a9f0daa 0x19c2328025003a) (w 0x29e40da807b0676 0x229c01d8305060e 0x15fc037806714b2 0xae0248073003a)))) (q (q (q (w 0x201c2b583a10cb9 0x15c2f7805d0b86 0x1d9438286bd086e 0x9941348a9f0daa) (w 0x9400e853d04be 0x29e40da833b0b1e 0xec19a8305060e 0x19c52c88a708ca)) (q (w 0x16bc00e857f00de 0x76024806b0056 0x74004801f1099 0x10c01480648013) (w 0x7c018401d886e 0x2602784650012 0x4c012c01f0245 0x7c3f640098012))) (q (q (w 0x1da004c0630012 0xfa009c49102b2 0x27fc159402b80a2 0x843bf800d00e2) (w 0x18d4037803b0096 0x1b401640318012 0x4a016c039006e 0x6fc361401380d2)) (q (w 0x1c436b86f1055e 0x4c3c0800d105e 0x4e0048031102a 0xb400280350079) (w 0xe401d807100ea 0x4c00b40058c6a 0x1400687788027 0x1f7c3f187e10036))))) (q (q (q (q (w 0x17a002c0090026 0xbc3784013803e 0x1c431a803b0566 0x4c00dc00d002f) (w 0xac3c140138012 0x97c00e402b8c6a 0x20ec4b2833b0eca 0x4c015801700de)) (q (w 0x1a401187788027 0x4c3f1801b0ef2 0x1422380250012 0x6fc36f400580c6) (w 0x17a009c03f00e2 0x11200bc0050016 0x1f542348563044e 0x14d427088f1131e))) (q (q (w 0x554008825c8037 0xa9c45486908023 0x18e44c7801b011e 0x2ec4bb83dd0022) (w 0x229c42b8bcf148e 0x2114428880d0b02 0x2c004815509c2 0x4400587ec8023)) (q (w 0x460098005002e 0x1400884650049 0x754422401180c6 0x72400240178012) (w 0xcc00a40058022 0x10cc02680048023 0x7c4174015800a 0x440024015802a)))) (q (q (q (w 0x1600a8465004a 0x143c080530f1d 0x208c09f805a802b 0x5200dc0050f1e) (w 0x10400d40158082 0x10dc0148026803b 0x5400e8054803f 0xbb400640158036)) (q (w 0x540048013000a 0x6c008883c8037 0x14fc0234011800a 0x4c31e860904d2) (w 0x7649580128037 0x237c00d801f0edd 0x215c02980170b02 0x4c006800b02aa))) (q (q (w 0x18400a80110012 0x240098015001a 0x3dc00c80588017 0x1d6c31e8609016e) (w 0x4c3ed88df003e 0x2c3f28581000a 0x4c00a800d00c6 0x2914023400b8012)) (q (w 0x1d944168269003a 0x215c3fc88df003e 0x1f8c03788330002 0x54005820f00c6) (w 0x6cc00480050026 0x600280030022 0x4c004800d041d 0x111c0004003800a))))))))) (q (w 0x14010878e8017 0x160400380790006 0x140058001108e 0x1e402780090026) (w 0x4c4238581000e 0x24002800b0002 0xb001e 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h60 h62 h64 h75 h78 h79 h81 h91 h94 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4089,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨(R u100 Z186 100),(R u120 Z1227 120),Z2250,(R u120 Z3304 120)⟩,⟨Z567,(R u94 (R u78 Z1545 78) 94),Z2420,Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R u60 Z2662 60),Z3930⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2044 100),(R u121 Z2978 121)⟩,⟨(R Z378 u136 136),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3352⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u91 Z1592 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨Z922,(R u100 Z1857 100),(R u101 (R u85 Z2736 85) 101),Z4003⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨Z459,(R u91 Z1425 91),(R u78 Z2365 78),Z3495⟩,⟨(R u79 Z765 79),(R u94 Z1647 94),Z2557,Z3820⟩,⟨Z968,(R u37 Z1882 37),Z2804,Z4033⟩⟩,⟨⟨Z155,Z1187,Z2168,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),Z2388,Z3553⟩,⟨(R u79 Z808 79),(R Z1735 u36 36),Z2610,Z3907⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u120 Z2887 120),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4093,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨Z286,(R u57 Z1242 57),Z2256,(R Z3313 u124 124)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1562,(R u79 Z2426 79),Z3661⟩,⟨Z896,(R u100 Z1799 100),(R u120 (R u100 Z2679 100) 120),Z3934⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2982 121)⟩,⟨Z400,(R u94 Z1331 94),(R u101 Z2317 101),Z3413⟩,⟨(R u78 Z651 78),(R u91 (R u79 Z1598 79) 91),Z2483,Z3747⟩,⟨Z927,(R u100 Z1865 100),Z2753,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z2135,Z3186⟩,⟨Z473,Z1432,Z2369,Z3501⟩,⟨(R u79 (R Z773 u75 75) 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨Z972,(R u101 Z1890 101),(R Z2829 u56 56),Z4039⟩⟩,⟨⟨Z172,Z1199,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3258⟩,⟨Z500,(R u94 Z1530 94),(R Z2404 u15 15),Z3560⟩,⟨(R u79 Z812 79),(R u100 Z1752 100),(R (R Z2618 u59 59) u179 179),Z3911⟩,⟨Z1018,(R u101 Z1933 101),(R u120 Z2904 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨(R u79 Z331 79),(R u121 Z1271 121),(R u100 Z2264 100),Z3321⟩,⟨Z611,Z1583,Z2435,Z3668⟩,⟨Z900,Z1811,(R u120 Z2686 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨Z404,(R u91 Z1389 91),Z2340,Z3427⟩,⟨(R u94 (R u78 Z707 78) 94),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2487,Z3756⟩,⟨(R Z932 u81 81),(R u100 Z1869 100),(R u120 Z2791 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4158 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3205⟩,⟨(R Z480 u14 14),(R u21 Z1458 21),(R u78 Z2373 78),Z3517⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),Z2589,Z3871⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R u120 Z2839 120),Z4043⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1215 120),Z2198,Z3262⟩,⟨(R u78 Z504 78),(R u94 Z1537 94),Z2411,Z3613⟩,⟨(R u78 Z816 78),Z1757,Z2641,Z3917⟩,⟨Z1023,(R u101 Z1938 101),(R u120 Z2909 120),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2026,(R u121 Z2943 121)⟩,⟨(R u79 Z346 79),Z1296,(R u37 Z2278 37),Z3326⟩,⟨(R Z615 u75 75),(R u79 Z1587 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩,⟨Z906,(R u100 Z1850 100),(R u37 (R u21 Z2710 21) 37),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 (R u85 Z1110 85) 94),(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),(R u91 (R Z1393 u75 75) 91),Z2358,Z3449⟩,⟨(R u94 (R u78 Z714 78) 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3811⟩,⟨Z946,(R u37 Z1875 37),(R u120 Z2795 120),Z4027⟩⟩,⟨⟨⟨Z141,(R Z4167 u62 62),Z141,Z141⟩,(R u85 Z1170 85),Z2164,Z3227⟩,⟨Z489,(R u94 (R u85 Z1478 85) 94),Z2382,Z3524⟩,⟨(R u79 (R u78 Z804 78) 79),Z1729,Z2593,Z3901⟩,⟨Z995,Z1905,Z2849,Z4049⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1221 120),(R Z2219 u75 75),Z3294⟩,⟨(R (R Z533 u15 15) u27 27),(R u94 Z1541 94),(R u79 Z2415 79),Z3637⟩,⟨Z821,Z1782,Z2647,Z3925⟩,⟨Z1029,(R u37 Z1960 37),(R u57 Z2925 57),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨(R u100 Z187 100),(R u120 Z1228 120),(R u100 Z2251 100),(R u120 Z3305 120)⟩,⟨Z570,(R u94 (R u78 Z1546 78) 94),(R u79 Z2421 79),Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R u120 Z2674 120),Z3931⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u120 Z2045 120),(R u121 Z2979 121)⟩,⟨(R Z379 u136 136),(R u94 Z1325 94),(R u101 Z2307 101),Z3357⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1595 79),Z2470,Z3743⟩,⟨Z923,(R u100 Z1859 100),(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z462,(R u91 Z1426 91),Z2366,Z3496⟩,⟨(R u79 Z770 79),Z1650,(R (R Z2562 u58 58) u178 178),Z3821⟩,⟨Z969,(R u37 Z1885 37),Z2806,Z4035⟩⟩,⟨⟨Z158,Z1190,Z2169,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R u85 Z1493 85),Z2390,Z3555⟩,⟨(R u79 Z809 79),(R u100 Z1749 100),Z2613,Z3908⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2890 120),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4094,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1045 21),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R u100 Z2258 100),Z3317⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1574 u15 15) u27 27),(R u79 Z2427 79),Z3663⟩,⟨Z897,(R u100 Z1800 100),(R u120 Z2680 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1102 u30 30) u150 150),(R u100 Z2050 100),(R u121 Z3036 121)⟩,⟨Z401,Z1338,Z2325,Z3417⟩,⟨(R u79 Z660 79),(R u79 Z1599 79),Z2484,Z3749⟩,⟨Z929,(R u100 Z1866 100),(R (R Z2774 u56 56) u62 62),Z4019⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u94 Z3188 94)⟩,⟨Z474,Z1434,(R u78 Z2370 78),Z3503⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1672 1) 37),Z2574,Z3854⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),(R Z2830 u56 56),Z4040⟩⟩,⟨⟨(R u100 Z174 100),(R Z1206 u56 56),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3259⟩,⟨Z501,(R u94 (R u78 Z1532 78) 94),(R Z2406 u15 15),Z3608⟩,⟨(R u79 Z813 79),(R u100 Z1753 100),(R (R Z2619 u59 59) u179 179),Z3912⟩,⟨Z1020,(R u101 Z1934 101),(R u120 Z2906 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),Z2009,(R u121 Z2940 121)⟩,⟨(R u79 Z334 79),(R u121 (R u91 Z1274 91) 121),(R u100 Z2267 100),Z3322⟩,⟨(R Z612 u75 75),(R u91 Z1584 91),Z2437,Z3670⟩,⟨Z901,Z1817,(R u100 Z2689 100),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u120 (R u100 Z2054 100) 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z405,(R u91 (R Z1390 u75 75) 91),(R (R Z2353 u14 14) u62 62),Z3428⟩,⟨(R u94 (R u78 Z709 78) 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2488,Z3757⟩,⟨(R Z934 u81 81),(R u100 Z1870 100),(R u120 Z2792 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4159 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2144,Z3211⟩,⟨(R Z484 u14 14),(R u21 Z1462 21),(R u78 Z2374 78),Z3519⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2590,Z3895⟩,⟨Z989,(R u101 Z1898 101),(R u120 Z2840 120),Z4044⟩⟩,⟨⟨Z178,(R u120 Z1217 120),Z2201,Z3263⟩,⟨Z505,(R u94 (R u78 Z1538 78) 94),(R u79 Z2412 79),Z3632⟩,⟨(R u78 Z817 78),Z1758,Z2642,Z3920⟩,⟨Z1024,Z1957,(R u120 Z2910 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4117,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2944 121)⟩,⟨(R Z349 u69 69),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3327⟩,⟨(R Z616 u75 75),Z1588,(R (R Z2457 u44 44) u176 176),Z3692⟩,⟨Z908,(R u100 Z1852 100),(R u37 (R u21 Z2716 21) 37),Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4139 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 (R u85 Z1111 85) 94),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨(R u1 Z420 1),(R u91 Z1421 91),(R u78 Z2359 78),Z3488⟩,⟨(R u94 (R u78 Z717 78) 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2537 u81 81),Z3816⟩,⟨(R Z957 u27 27),(R u37 Z1876 37),Z2796,Z4028⟩⟩,⟨⟨Z146,(R u85 Z1171 85),Z2165,Z3231⟩,⟨(R u78 Z491 78),(R u94 (R u85 Z1481 85) 94),Z2383,Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),Z1730,Z2594,Z3903⟩,⟨Z1001,(R u37 Z1906 37),Z2850,Z4065⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1223 120),(R Z2220 u75 75),(R u120 Z3298 120)⟩,⟨(R (R Z538 u15 15) u27 27),(R u94 (R u78 Z1542 78) 94),Z2416,Z3639⟩,⟨Z822,Z1783,(R u60 Z2649 60),Z3926⟩,⟨Z1033,(R u37 Z1961 37),(R u57 Z2927 57),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1040,(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨Z188,Z1229,Z2253,Z3306⟩,⟨Z576,Z1553,(R u79 Z2424 79),Z3649⟩,⟨Z883,(R u100 Z1797 100),(R u100 Z2676 100),Z3932⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u120 Z2047 120),(R u121 Z2980 121)⟩,⟨Z385,(R u94 Z1326 94),(R u101 Z2310 101),Z3359⟩,⟨(R u79 (R u78 Z647 78) 79),(R u91 (R u79 Z1596 79) 91),Z2471,Z3745⟩,⟨Z924,(R u100 Z1861 100),(R u101 (R u85 Z2745 85) 101),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4146 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z463,(R u91 Z1428 91),Z2367,Z3498⟩,⟨(R u79 (R Z771 u75 75) 79),Z1657,(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),Z2823,Z4036⟩⟩,⟨⟨(R Z163 u36 36),Z1193,Z2170,Z3246⟩,⟨(R u78 Z498 78),(R u94 Z1527 94),Z2394,Z3557⟩,⟨(R u79 Z810 79),(R u100 Z1750 100),(R (R Z2615 u59 59) u179 179),Z3909⟩,⟨Z1016,(R u37 Z1913 37),(R u120 Z2893 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4099 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨(R u78 Z288 78),(R Z1256 u27 27),(R u100 Z2260 100),Z3318⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),(R u79 Z2428 79),Z3665⟩,⟨Z898,(R u100 Z1801 100),(R u100 Z2683 100),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨Z402,(R u91 Z1368 91),Z2329,Z3422⟩,⟨(R u94 (R u78 Z705 78) 94),Z1606,Z2485,Z3752⟩,⟨(R Z930 u81 81),(R u100 Z1867 100),(R (R Z2777 u56 56) u62 62),Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4152 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u94 Z3193 94)⟩,⟨Z475,Z1437,(R u78 Z2371 78),Z3505⟩,⟨(R u79 (R Z775 u75 75) 79),(R u37 (R u1 Z1678 1) 37),Z2586,Z3866⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R u120 Z2837 120),Z4041⟩⟩,⟨⟨Z175,Z1213,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3260⟩,⟨(R u78 Z502 78),(R u94 Z1533 94),(R Z2408 u15 15),Z3610⟩,⟨(R u78 Z814 78),(R u100 Z1754 100),(R (R Z2620 u59 59) u179 179),Z3913⟩,⟨Z1021,(R u101 Z1936 101),(R u120 Z2907 120),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),Z2011,(R u121 Z2941 121)⟩,⟨(R u79 Z335 79),(R u121 (R u91 Z1277 91) 121),(R Z2272 u124 124),Z3323⟩,⟨(R Z613 u75 75),(R u91 (R u79 Z1585 79) 91),Z2439,Z3689⟩,⟨Z903,(R u100 Z1846 100),(R u120 (R u100 Z2692 100) 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),(R u100 Z2055 100),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z406,(R u91 (R Z1391 u75 75) 91),(R (R Z2354 u14 14) u62 62),Z3430⟩,⟨(R u78 Z712 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3774⟩,⟨Z936,(R u37 Z1873 37),(R u120 Z2793 120),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z2147,Z3225⟩,⟨(R u78 Z486 78),(R (R Z1470 u30 30) u157 157),(R u78 Z2375 78),Z3521⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2591,Z3898⟩,⟨Z990,(R u101 Z1901 101),(R u120 Z2841 120),Z4045⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1218 120),Z2217,(R u120 Z3292 120)⟩,⟨Z516,(R u94 Z1539 94),Z2413,Z3633⟩,⟨(R u78 Z818 78),Z1763,Z2644,Z3922⟩,⟨Z1026,Z1958,(R u120 Z2911 120),Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,(R u85 Z1068 85),(R u100 Z2042 100),(R u121 Z2945 121)⟩,⟨Z353,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3328⟩,⟨Z617,(R u79 Z1589 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨Z920,(R u100 Z1853 100),(R u37 (R u21 Z2719 21) 37),Z3999⟩⟩,⟨⟨⟨Z87,Z4140,Z87,Z87⟩,Z1129,(R u121 Z2096 121),(R Z3129 u62 62)⟩,⟨(R u65 Z437 65),(R u91 Z1422 91),Z2361,Z3491⟩,⟨(R u78 Z719 78),(R u94 Z1634 94),Z2541,Z3817⟩,⟨(R Z962 u27 27),(R u37 Z1879 37),Z2797,Z4029⟩⟩,⟨⟨Z149,Z1180,Z2166,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z492 78),(R u94 (R u85 Z1482 85) 94),Z2385,Z3545⟩,⟨(R u79 (R u78 Z806 78) 79),Z1732,Z2600,Z3904⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),Z2852,Z4066⟩⟩,⟨⟨Z184,(R u120 Z1224 120),(R Z2221 u75 75),(R u120 Z3299 120)⟩,⟨Z565,(R u94 (R u78 Z1543 78) 94),(R u79 Z2417 79),Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2651,Z3927⟩,⟨Z1036,(R u37 Z1969 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1041,(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨(R u78 Z284 78),Z1235,(R u100 Z2254 100),(R u120 Z3310 120)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1557,Z2425,Z3651⟩,⟨Z894,(R u100 Z1798 100),Z2677,Z3933⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4125,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1080 21),(R u100 Z2048 100),(R u121 Z2981 121)⟩,⟨Z396,Z1328,(R u101 Z2311 101),Z3412⟩,⟨(R u79 (R u78 Z648 78) 79),(R u91 Z1597 91),Z2482,Z3746⟩,⟨Z925,(R u100 Z1864 100),(R u101 (R u85 Z2746 85) 101),Z4015⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1142 21),Z2117,(R u121 Z3150 121)⟩,⟨Z469,Z1431,(R u78 Z2368 78),Z3500⟩,⟨(R u79 (R Z772 u75 75) 79),Z1659,(R (R Z2565 u58 58) u178 178),Z3824⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),Z2824,Z4037⟩⟩,⟨⟨(R Z164 u36 36),Z1196,Z2188,Z3257⟩,⟨Z499,(R u94 (R u78 Z1529 78) 94),Z2399,Z3559⟩,⟨(R u79 Z811 79),(R u100 Z1751 100),(R (R Z2616 u59 59) u179 179),Z3910⟩,⟨Z1017,(R u37 Z1914 37),(R u120 Z2903 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4100 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1048 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨(R u78 Z291 78),(R u121 (R u91 Z1265 91) 121),Z2262,Z3319⟩,⟨Z605,(R u79 Z1582 79),Z2429,Z3666⟩,⟨Z899,Z1808,(R u120 (R u100 Z2685 100) 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4131 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u85 Z1104 85) 94),Z2052,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z403,(R u91 (R Z1388 u75 75) 91),Z2330,Z3424⟩,⟨(R u78 Z706 78),Z1614,Z2486,Z3753⟩,⟨(R Z931 u81 81),(R u100 Z1868 100),(R u120 Z2790 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3198⟩,⟨Z479,(R Z1446 u124 124),Z2372,Z3506⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2588,Z3868⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R u120 Z2838 120),Z4042⟩⟩,⟨⟨(R u100 Z176 100),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261⟩,⟨(R u78 Z503 78),(R u94 (R u78 Z1536 78) 94),Z2409,Z3612⟩,⟨(R u78 Z815 78),Z1755,Z2639,(R Z3916 u62 62)⟩,⟨Z1022,(R u101 Z1937 101),(R u120 Z2908 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2020,(R u121 Z2942 121)⟩,⟨(R u79 Z344 79),Z1288,Z2276,Z3325⟩,⟨(R Z614 u75 75),(R u91 Z1586 91),Z2444,Z3690⟩,⟨Z904,(R u100 Z1847 100),Z2700,Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u120 (R u100 Z2056 100) 120),Z3105⟩,⟨(R u1 Z408 1),(R u91 (R Z1392 u75 75) 91),Z2356,Z3445⟩,⟨(R u94 (R u78 Z713 78) 94),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2511,Z3810⟩,⟨Z943,(R u37 Z1874 37),(R u120 Z2794 120),Z4026⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4161,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1169 85),Z2156,Z3226⟩,⟨Z488,(R u94 (R u85 Z1475 85) 94),Z2376,Z3522⟩,⟨Z797,Z1712,Z2592,Z3900⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120),(R Z4048 u62 62)⟩⟩,⟨⟨Z181,Z1219,(R Z2218 u75 75),Z3293⟩,⟨Z521,(R u94 (R u78 Z1540 78) 94),Z2414,Z3635⟩,⟨(R u78 Z819 78),Z1765,Z2645,Z3923⟩,⟨Z1027,(R u37 Z1959 37),(R u57 Z2923 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2977 121)⟩,⟨Z372,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2299 u41 41) u173 173),Z3351⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨Z921,(R u100 Z1854 100),(R u37 (R u21 Z2720 21) 37),Z4001⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨(R Z455 u75 75),(R u91 Z1423 91),(R u78 Z2362 78),Z3493⟩,⟨(R u79 Z759 79),(R u94 Z1635 94),Z2551,Z3818⟩,⟨(R u91 Z967 91),(R u37 Z1880 37),Z2799,(R Z4032 u62 62)⟩⟩,⟨⟨Z152,Z1182,Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z495,(R u85 Z1488 85),Z2387,Z3546⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1734 u36 36),Z2606,Z3905⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),Z2858,Z4068⟩⟩,⟨⟨(R u100 Z185 100),(R u120 Z1226 120),(R Z2222 u75 75),Z3300⟩,⟨Z566,(R u94 Z1544 94),(R u79 Z2418 79),Z3642⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R u60 Z2656 60),Z3929⟩,⟨Z1037,(R u37 Z1970 37),(R u121 Z2930 121),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
