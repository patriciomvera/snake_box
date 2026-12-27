import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772155968) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1925327) (lf 2023603)) (node (lf 684626317392527492) (lf 1450033) (lf 120960776290452) (lf 3260675)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 53332689952801) (lf 3342675)) (node (lf 1297089473536073744) (lf 35738289143840) (lf 16712016101) (lf 12886237248))) (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 483375) (lf 15906480325) (lf 140754200477912)) (node (lf 13892968591) (lf 106114751733905) (lf 136354476007576) (lf 3244315)) (node (lf 18143619768329) (lf 1548349) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 15101075617) (lf 811075) (lf 68726792429613) (lf 1925283))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 14966989007) (lf 68727664902236)) (node (lf 10403094675) (lf 12550824083) (lf 1567320846489067610) (lf 3244331)) (node (lf 1269907) (lf 16980091067) (lf 1062975421309026468) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 16040714415) (lf 16644374648))) (node (node (lf 13356032135) (lf 7449485359) (lf 14027448465) (lf 7382745150)) (node (lf 10268876933) (lf 846776247694688404) (lf 16980353229) (lf 3178821)) (node (lf 12819112091) (lf 4362592303) (lf 8781695141208057757862) (lf 13087473688)) (node (lf 56628003266567) (lf 57179302821896) (lf 1153052362330144976) (lf 13087719478)))) (node (node (node (node (lf 548871) (lf 1597526) (lf 548871) (lf 548871)) (lf 128104447402121) (lf 1679437) (lf 1859795)) (node (lf 112709673787525) (lf 106114751783081) (lf 52232641470535) (lf 3350935)) (node (lf 10256777044238822162438) (lf 4094124059) (lf 53332622835744) (lf 3293533)) (node (lf 1843361) (lf 106115691323553) (lf 1117020816129425576) (lf 1597603))) (node (node (node (lf 1409392645) (lf 15301640278) (lf 1409392645) (lf 1409392645)) (lf 1532077) (lf 8707854109071898083468) (lf 1024123)) (node (lf 2951623176328392572936) (lf 1466419) (lf 8255152219) (lf 3178789)) (node (lf 17593863946248) (lf 35738221977645) (lf 59930162274341) (lf 3285391)) (node (lf 303139) (lf 1859779) (lf 15906676941) (lf 16912769148))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 13893165199) (lf 141304224653501)) (node (lf 7748434236364146507923) (lf 33538661834773) (lf 139103322218715) (lf 3178801)) (node (lf 14698373275) (lf 12953559213) (lf 61029808365607) (lf 125353990062096)) (node (lf 125905692598437) (lf 56630687948871) (lf 16040960209) (lf 12080144436))) (node (node (lf 13745036271621) (lf 4228243471) (lf 15101206673) (lf 17249050849)) (node (lf 10268876933) (lf 34638307581975) (lf 53332690001999) (lf 3162443)) (node (lf 855771900466610318) (lf 106115691405495) (lf 1908841) (lf 126454038577176)) (node (lf 100617059377319) (lf 630851) (lf 1153052362061512880) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 6241755205) (lf 16712130791)) (node (lf 13758734477) (lf 12953460911) (lf 51682885648454) (lf 3227925)) (node (lf 12282175639) (lf 4501284810151336230938) (lf 9445746397716005191888) (lf 3293535)) (node (lf 12953329809) (lf 1153027620231151776) (lf 876643) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 16643981398) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 7449747535) (lf 1007675)) (node (lf 7674638256168252850312) (lf 3959873587) (lf 4501428942933745877018) (lf 3326245)) (node (lf 7969714099905612644488) (lf 11658630518499585720364) (lf 486444291670442020) (lf 3187075)) (node (lf 1351843) (lf 6778560517) (lf 139104127590573) (lf 1376323))) (node (node (node (lf 2582715319200744800263) (lf 138553901154406) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11611185293) (lf 6510223439) (lf 1139548160517701820)) (node (lf 1243006692703223812) (lf 32988906012692) (lf 15101305037) (lf 3178813)) (node (lf 12684894357) (lf 139100905971885) (lf 495453140528414758) (lf 138548129792016)) (node (lf 99517413499013) (lf 113263053914246) (lf 17248919785) (lf 125356405981236))) (node (node (lf 9739988966106397196292) (lf 12819243183) (lf 5839151123) (lf 17249018049)) (node (lf 1482901) (lf 34088551759894) (lf 6376054863) (lf 3293515)) (node (lf 999903581216882830) (lf 12953575599) (lf 8121032805) (lf 138548666662936)) (node (lf 127005875314855) (lf 876635) (lf 1007667) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 1925187) (lf 1597575) (lf 1597575)) (lf 385069) (lf 14027432133) (lf 141303956299993)) (node (lf 11745239183) (lf 11879686313) (lf 16711950553) (lf 3277079)) (node (lf 819738705199775878) (lf 16845873339) (lf 9445746397715736690848) (lf 3228003)) (node (lf 12953329817) (lf 1597507) (lf 1925347) (lf 15436374118))) (node (node (node (lf 11074117765) (lf 15033262176) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 7449862223) (lf 1135045110511911098)) (node (lf 5570207763) (lf 12550840499) (lf 1810525) (lf 3309863)) (node (lf 972865490711117960) (lf 12953559227) (lf 130307497435301) (lf 11275468816)) (node (lf 1351717) (lf 15369543813) (lf 7449927727) (lf 15302197348))) (node (node (node (lf 11208351879) (lf 16913358972) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 6510223377) (lf 7449862207)) (node (lf 10268876947) (lf 103915996881045) (lf 16980386013) (lf 3211583)) (node (lf 990895282853200020) (lf 1564735) (lf 127008828350631) (lf 98966247473176)) (node (lf 8412490009117514285188) (lf 7047094343) (lf 17248919729) (lf 136351522422836))) (node (node (lf 84122371432581) (lf 12819226767) (lf 1728659) (lf 3187075)) (node (lf 47830433718291) (lf 1107989974220161190) (lf 123160269373646) (lf 3293521)) (node (lf 53330676293657) (lf 1581121) (lf 128108608659625) (lf 12080930868)) (node (lf 127005338427527) (lf 1794253) (lf 67076786634802) (lf 123158187999296))))) (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1794243) (lf 2056419)) (node (lf 756688309476966532) (lf 35737416622097) (lf 118761350267028) (lf 3293443)) (node (lf 47832446984199) (lf 1531963) (lf 53332555735073) (lf 3178845)) (node (lf 1319065) (lf 35738289045536) (lf 15638241449) (lf 548899))) (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 13758931085) (lf 136905708339416)) (node (lf 927837190414786694) (lf 12953460905) (lf 1794139) (lf 3326235)) (node (lf 18143619751945) (lf 35738222026805) (lf 15504023779) (lf 3342701)) (node (lf 106113677861009) (lf 1614019) (lf 13429720636300764741676) (lf 16643981347))) (node (node (node (lf 1105927) (lf 15301697636) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 16040730831) (lf 68727664902204)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 1567320846287716428) (lf 3260715)) (node (lf 1532059) (lf 106115557138605) (lf 1062977070777794724) (lf 13087408144)) (node (lf 10773348923200854310916) (lf 6912925767) (lf 131407143362735) (lf 16912810108))) (node (node (lf 7305658333200028598407) (lf 4228243495) (lf 15101206733) (lf 17249050873)) (node (lf 12147957909) (lf 103366241058964) (lf 1826911) (lf 3227973)) (node (lf 12819112087) (lf 4228341815) (lf 9076843046387410583718) (lf 10201251864)) (node (lf 56628540137479) (lf 57179973926920) (lf 1153052362330144944) (lf 12214517814)))) (node (node (node (node (lf 548883) (lf 15033172035) (lf 548883) (lf 548883)) (lf 97318121808009) (lf 5436448837) (lf 1859763)) (node (lf 11611021453) (lf 97318524493969) (lf 52232641470487) (lf 3293449)) (node (lf 10268893331) (lf 8254890043) (lf 53332488618016) (lf 3342685)) (node (lf 10805780625) (lf 141300197744817) (lf 1925227) (lf 704547))) (node (node (node (lf 2483200005) (lf 15435874390) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 1695823) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 3691421747) (lf 6241869851) (lf 3195173)) (node (lf 17593863929864) (lf 68723839311925) (lf 486445941139456068) (lf 3309935)) (node (lf 319523) (lf 1613893) (lf 15906676909) (lf 12080971828))) (node (node (node (lf 2617434119) (lf 15435915366) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 16040845519) (lf 1153060609606910172)) (node (lf 1220629) (lf 29140480991253) (lf 15101305051) (lf 3211569)) (node (lf 12550627475) (lf 139101174472877) (lf 56631493189671) (lf 126453501706256)) (node (lf 99517145063557) (lf 56630687883271) (lf 17248936145) (lf 13087703092))) (node (node (lf 1140924421) (lf 7449600047) (lf 1008921229322190992) (lf 17249050817)) (node (lf 12147957909) (lf 34088551858214) (lf 6510338135) (lf 3195211)) (node (lf 999887088542466190) (lf 12953575611) (lf 66527500755045) (lf 10201423896)) (node (lf 96218610196615) (lf 745549) (lf 1153051262549885104) (lf 12214689846)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 7315497029) (lf 16712130743)) (node (lf 918828891648401540) (lf 11879702673) (lf 51682885648406) (lf 3277077)) (node (lf 100615582834823) (lf 12819341499) (lf 8302034753247350751392) (lf 3318163)) (node (lf 15100813457) (lf 9445602264933595480224) (lf 1007723) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 16912449622) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 6375989319) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 14967087323) (lf 3211559)) (node (lf 972865490711134356) (lf 11658900736126696767532) (lf 486445941139210276) (lf 3219847)) (node (lf 1368227) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 1597608))) (node (node (node (lf 10134560903) (lf 16643981419) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 6510223437) (lf 1153060608667254972)) (node (lf 1243022085866012676) (lf 29140413874196) (lf 16980386013) (lf 3277117)) (node (lf 12684796045) (lf 16980091061) (lf 468430992672604198) (lf 10200834072)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 15906709713) (lf 126455917625396))) (node (node (lf 84122371432583) (lf 12819226791) (lf 6107586579) (lf 17248821441)) (node (lf 12147925125) (lf 105015642742935) (lf 12913153249393756520526) (lf 3342667)) (node (lf 1318945) (lf 12819325111) (lf 1621361843598311524) (lf 1376291)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 811091) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 1597547) (lf 1335443) (lf 1335443)) (lf 368675) (lf 14832771277) (lf 141303956185305)) (node (lf 13892722831) (lf 106114751766673) (lf 15101272217) (lf 3293463)) (node (lf 1253401) (lf 12819325083) (lf 9445746396616225063072) (lf 3309923)) (node (lf 15100813465) (lf 565315) (lf 2056427) (lf 876579))) (node (node (node (lf 13221601413) (lf 15772418144) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 7449731087) (lf 2072701)) (node (lf 5570224147) (lf 12148170899) (lf 68725987057755) (lf 3326247)) (node (lf 155035032051730) (lf 139101174472891) (lf 1062977070778040516) (lf 98965710602256)) (node (lf 29140078338053) (lf 1026932878448541828) (lf 13503516619794991923246) (lf 15436415078))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 12396644407632502292496) (lf 8188182622)) (node (lf 12147925139) (lf 103366241173668) (lf 16980353229) (lf 3309887)) (node (lf 990895282853200012) (lf 4362592315) (lf 131407143297191) (lf 100065759117336)) (node (lf 8412526040113556504708) (lf 5436399625) (lf 15906513073) (lf 138550545711156))) (node (node (lf 92918464454789) (lf 16040583343) (lf 14832836805) (lf 3195139)) (node (lf 30238247673863) (lf 1107989974220161174) (lf 1843297) (lf 3162451)) (node (lf 53330676293649) (lf 35738356260897) (lf 16712016103) (lf 12214255651)) (node (lf 127005875298439) (lf 1925325) (lf 2056439) (lf 125357211287616))))) (node (node (node (node (node (lf 548869) (lf 138551351017536) (lf 548869) (lf 548869)) (lf 92919941079177) (lf 1925339) (lf 2056403)) (node (lf 9731940485) (lf 35737416605713) (lf 120960373522580) (lf 3318163)) (node (lf 10256632912558071889926) (lf 4228358203) (lf 53332622934096) (lf 3195229)) (node (lf 1319057) (lf 35738154827808) (lf 136904835899561) (lf 1597475))) (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 14832738445) (lf 140754200363224)) (node (lf 1187857) (lf 11879653521) (lf 6376104027) (lf 3293473)) (node (lf 17593863946260) (lf 68723839311931) (lf 1876069) (lf 3211631)) (node (lf 123708011454617) (lf 1630403) (lf 13429788191944845393964) (lf 16644333688))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 14966972615) (lf 68727664771132)) (node (lf 14161207443) (lf 1482805) (lf 1567320846489067596) (lf 3309867)) (node (lf 1794203) (lf 12953559221) (lf 1892455) (lf 9664380944)) (node (lf 99517413531813) (lf 5839052807) (lf 1076488969238724782) (lf 100067638165556))) (node (node (lf 1122313) (lf 3154436111) (lf 123709085556881) (lf 141304224751841)) (node (lf 1253525) (lf 1499191) (lf 53332690034775) (lf 3293509)) (node (lf 10403111055) (lf 4228309039) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 10846928735012479320070) (lf 57179973910536) (lf 1071986469257216176) (lf 123157516910646)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 6241787981) (lf 1728691)) (node (lf 13758505101) (lf 11879702697) (lf 47834326425623) (lf 3326223)) (node (lf 100615582834835) (lf 4228341811) (lf 123710025179345) (lf 3211615)) (node (lf 12953329817) (lf 869299194305052832) (lf 893035) (lf 1335382))) (node (node (node (lf 4630683653) (lf 876630) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 5436465223) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 6376087635) (lf 3227941)) (node (lf 119307280507017) (lf 68723839311917) (lf 486445941139456036) (lf 3342703)) (node (lf 417827) (lf 6778626117) (lf 16980484301) (lf 12215189558))) (node (node (node (lf 4764917767) (lf 15772467302) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14966972559) (lf 1153060609606910140)) (node (lf 29138736029715) (lf 33538661720085) (lf 16980353243) (lf 3227955)) (node (lf 12684845197) (lf 16980123837) (lf 61029808136231) (lf 15771762704)) (node (lf 125906229469349) (lf 127007486173319) (lf 17248936113) (lf 12080300084))) (node (node (lf 1677795333) (lf 4058562945784431820814) (lf 1728595) (lf 141304224555201)) (node (lf 12147925125) (lf 34088551858198) (lf 6510338127) (lf 3244363)) (node (lf 999903581619568790) (lf 106115691372719) (lf 7047274597) (lf 15771828248)) (node (lf 127005338443943) (lf 647235) (lf 1007715) (lf 15772074038)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 7315628109) (lf 16577781943)) (node (lf 1216014783430647814) (lf 106114751766697) (lf 47834259308566) (lf 3326229)) (node (lf 12282159251) (lf 12685107379) (lf 9445746397716005191840) (lf 3342687)) (node (lf 15101075617) (lf 1153027620231053472) (lf 1941739) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 7449731143) (lf 16980598971)) (node (lf 1204243) (lf 92484965266054652776169490) (lf 14967070875) (lf 3227943)) (node (lf 972861642219094152) (lf 11658900734477227950124) (lf 130307766132933) (lf 83572547584016)) (node (lf 1466531) (lf 15369609413) (lf 1957999) (lf 1376342))) (node (node (node (lf 11208302727) (lf 16644923512) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 5436448785) (lf 8255299679)) (node (lf 10268876947) (lf 32988905898004) (lf 1843421) (lf 3309885)) (node (lf 846764701211852940) (lf 16980091053) (lf 495453140528185382) (lf 10939990040)) (node (lf 125906229436549) (lf 5436399685) (lf 15906709681) (lf 12080472116))) (node (node (lf 92918464454791) (lf 11745419407) (lf 12470404365078690807826) (lf 1157563659344150720)) (node (lf 1237015) (lf 135801968320663) (lf 15101321435) (lf 3178833)) (node (lf 35736342700049) (lf 12819292335) (lf 15638257893) (lf 1376419)) (node (lf 100617059360903) (lf 1695949) (lf 811059) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 1597587) (lf 1597587)) (lf 483373) (lf 15906513101) (lf 1153058410315186392)) (node (lf 11745222791) (lf 12953460909) (lf 16711884953) (lf 3326231)) (node (lf 18143619768341) (lf 16845889723) (lf 1859683) (lf 3342697)) (node (lf 12953329809) (lf 581699) (lf 1941613) (lf 1925155))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 4058707078566841466894) (lf 68727732019293)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 68725987057741) (lf 3162411)) (node (lf 155037179535378) (lf 12685107381) (lf 1062977070778040484) (lf 100065222246416)) (node (lf 55528894341157) (lf 1630279) (lf 16040911055) (lf 1376363))) (node (node (lf 11208417415) (lf 3288719399) (lf 15101206735) (lf 8188182590)) (node (lf 1220755) (lf 103366241173652) (lf 1810637) (lf 3326271)) (node (lf 990895282450497676) (lf 35738356211759) (lf 9076870068535266394310) (lf 105563317338136)) (node (lf 1368103) (lf 57179973926980) (lf 17248886993) (lf 105565330604086))) (node (node (lf 92919001325701) (lf 16040452239) (lf 14564237461) (lf 3227907)) (node (lf 47830433718279) (lf 1107986125593821334) (lf 53332690051153) (lf 3227987)) (node (lf 1297071879269580816) (lf 35738356162593) (lf 15638257833) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 1695939) (lf 2023651) (lf 126456722931776))))) (node (node (node (node (node (lf 155655) (lf 704579) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 1053962173398220994) (lf 2056371)) (node (lf 95117487743109) (lf 1369121227842879504) (lf 120960776175764) (lf 3326211)) (node (lf 10256777027746147745798) (lf 4094124083) (lf 53332622934048) (lf 3277149)) (node (lf 1581217) (lf 141300197744829) (lf 16712016041) (lf 1335363))) (node (node (node (lf 4630585349) (lf 15033172054) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 15906480269) (lf 2056315)) (node (lf 44533509398537) (lf 12953460881) (lf 6241869907) (lf 3326241)) (node (lf 13745371906056) (lf 68723570860085) (lf 59930162520101) (lf 3244399)) (node (lf 1335331) (lf 1728707) (lf 16980484325) (lf 16912449571))) (node (node (node (lf 2617319431) (lf 136354743648356) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 16040714439) (lf 68726725247036)) (node (lf 12013756563) (lf 33538661834789) (lf 15101305051) (lf 3326251)) (node (lf 12550627475) (lf 139101174472885) (lf 61029808365639) (lf 123154966773776)) (node (lf 95119098552453) (lf 6912794631) (lf 17248936173) (lf 105565196386356))) (node (node (lf 1677795335) (lf 7449468967) (lf 14027432081) (lf 141304224751809)) (node (lf 99516071190661) (lf 30239992635415) (lf 6510338139) (lf 3342661)) (node (lf 12819030159) (lf 11732417495893935570990) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 10847144907794593103878) (lf 647245) (lf 1153052362329948336) (lf 125356540198966)))) (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 7315529805) (lf 1126035161941164210)) (node (lf 11610988677) (lf 106114751783057) (lf 52232641372183) (lf 3178773)) (node (lf 10268893319) (lf 8254906427) (lf 123710025113761) (lf 3244383)) (node (lf 15100813465) (lf 1153027620231151792) (lf 909419) (lf 15033172003))) (node (node (node (lf 4630814725) (lf 1925206) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 6376005711) (lf 1007707)) (node (lf 7674638256168252850316) (lf 3557187603) (lf 6376087579) (lf 3309861)) (node (lf 720660063086346376) (lf 68723570810925) (lf 468429893160960036) (lf 3252619)) (node (lf 811043) (lf 5167947781) (lf 16980484269) (lf 12886278208))) (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 1712209) (lf 1153060609606779068)) (node (lf 29138736029701) (lf 32988906012708) (lf 1810651) (lf 3277107)) (node (lf 14832607387) (lf 12685058221) (lf 495453140528414790) (lf 136349106503696)) (node (lf 125905424130181) (lf 126457663250626) (lf 16040730801) (lf 123157382692916))) (node (node (lf 1677860873) (lf 11879702695) (lf 6107619411) (lf 17249018081)) (node (lf 1220741) (lf 30239925518358) (lf 6376087639) (lf 3260747)) (node (lf 999903581619536014) (lf 12953575607) (lf 8121032807) (lf 136349643374616)) (node (lf 100616656707719) (lf 745551) (lf 1007699) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 876611) (lf 1335431) (lf 1335431)) (lf 1044931881915941000) (lf 3984911095072614285324) (lf 2039929)) (node (lf 9731956871) (lf 97318390276241) (lf 51682885550102) (lf 3211543)) (node (lf 12282159239) (lf 12685107355) (lf 9445746397716005126304) (lf 3162467)) (node (lf 10805780625) (lf 1153027620096835744) (lf 1958123) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 5302181903) (lf 16846119099)) (node (lf 1543675923) (lf 12282405043) (lf 9224371956933029675162) (lf 3260711)) (node (lf 972865490711134344) (lf 106115557187765) (lf 128108474179749) (lf 10939924496)) (node (lf 1859747) (lf 13758931077) (lf 7449927759) (lf 15033761888))) (node (node (node (lf 13355786375) (lf 16912449643) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 53331750395921) (lf 8255299647)) (node (lf 99516071190675) (lf 99517816152213) (lf 15101305037) (lf 3162431)) (node (lf 990879889287708812) (lf 9298023808194401697964) (lf 128108608413863) (lf 11275534360)) (node (lf 6641602578041397330052) (lf 4765294601) (lf 17248919761) (lf 15772057652))) (node (node (lf 92919001325703) (lf 16040452263) (lf 1794259) (lf 3162371)) (node (lf 30238247673875) (lf 855784546461073558) (lf 15101321423) (lf 3211601)) (node (lf 53328528744465) (lf 864796144299327662) (lf 136904835916005) (lf 12080021539)) (node (lf 127005875364007) (lf 1679555) (lf 679987) (lf 12885606464)))) (node (node (node (node (lf 873787397950718084) (lf 16643981379) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 14832738501) (lf 140754200477928)) (node (lf 13892706439) (lf 11879686289) (lf 136904298930329) (lf 3195163)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 6913040483) (lf 3178861)) (node (lf 15100813457) (lf 680003) (lf 68726792429645) (lf 1335403))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 3288702989) (lf 14027448519) (lf 68727732019261)) (node (lf 10134659219) (lf 12282388627) (lf 1567305453124927564) (lf 3195179)) (node (lf 155037179789339) (lf 139100906021045) (lf 1044961022799544484) (lf 105562780467216)) (node (lf 55528894275589) (lf 5839118407) (lf 16040911023) (lf 1925288))) (node (node (lf 13355901063) (lf 4228259887) (lf 123709085573265) (lf 8188051518)) (node (lf 12147925139) (lf 99517749035156) (lf 2072797) (lf 3350935)) (node (lf 990895282853150860) (lf 4362592311) (lf 9076870068535266394278) (lf 10201096216)) (node (lf 56628540203047) (lf 43985163288584) (lf 17248886961) (lf 12214362166))) (node (node (lf 92919001391241) (lf 8781505959783715618958) (lf 120960776290500) (lf 3252619)) (node (lf 47832447000599) (lf 1107989974220062870) (lf 53332690051105) (lf 3277139)) (node (lf 1297089471455625232) (lf 35738289143856) (lf 136904835915945) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 1794255) (lf 2023635) (lf 12885778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124242ec3c30921 0x194242fc3c909d2 0x218e190886189be 0xbde17b860105fd) (w 0x3b40e8834f05c5 0xbfe15b82fa83a3 0x219607681cb05c5 0x552433c6290cbd)) (q (w 0x197a434c24f04a2 0x108c049486b8bde 0x21be1a282dc90db 0x70a438c4bd0a0d) (w 0x3433b86790d52 0x1804305855e90e7 0x21de07f812490eb 0x12042d3803f0775))) (q (q (w 0x11dc319864b08fe 0x21ee037812890f3 0x101a43ec5f105d9 0x124a43fc4f709ea) (w 0x181424048818bee 0xaac17648838c96 0x42c087801e910b 0x1ade39486b6910f)) (q (w 0x2012444c5fb0c95 0x4da445c83f032a 0xdc411b488d831e 0x147c2a7436b86d6) (w 0x223e075848086e3 0x224641e81951005 0x1eda449c7330dd5 0x17cc24848958936)))) (q (q (q (w 0x2266314865a912f 0x124444dc5ef0cb5 0x227e314865c913b 0x7140e68845046d) (w 0xd7c32f48a18362 0x20d2452c6291147 0x1ccc34f48a78ad6 0x22a634b81048d3f)) (q (w 0x4ba455c60105b9 0xa5411b48ad8306 0x22c615582d2915f 0x996134826505d5) (w 0x5aa459c2a3072d 0x3ac3e248b58306 0x22e62d38652916f 0x1bc2342c6850d35))) (q (q (w 0x8941f986c50e26 0x22ee30986208d37 0x22f606f82bb05b9 0x227245fc0df003d) (w 0xe3a21bc4370876 0x714171443b8546 0x23061ac82fa913b 0x1b1a461c3470c9d)) (q (w 0x1242363c2250d12 0x7bc17b48c590d6 0x23260f78062918f 0x193a465c5f50a5d) (w 0x18d411b48cd86a6 0x23460c18130919f 0xb72469c4df0901 0x1a2434e48d5856e))))) (q (q (q (q (w 0x235e12482368d3b 0x20863d28821003d 0x138627085ad0ca5 0xafc46cc1410191) (w 0x159246ec0dd11b7 0xb7246fc1f10c2a 0x7a417b48e186a6 0x1f3c0d287c691c7)) (q (w 0x209c0d287f691cb 0x66c0cc87f891cf 0x23ae1af838291d3 0x23b6151866b072d) (w 0xbf2477c62f0cbd 0x892478c5ff0c1a 0x111c2e246c58d8a 0x23d615185e891e7))) (q (q (w 0x124a47bc2a30729 0x202444348f990d6 0xadc47048878f1a 0x6641a6839691c3) (w 0x22fe07988be91f7 0xbaa47ec6290c89 0x38409c48ff86be 0x12d625a84f89203)) (q (w 0x240e0b78169088a 0x24161f988930e49 0x24261b089078b76 0x23fc485c5f11145) (w 0x19f2487c4eb121b 0x244600686c10e5e 0x1d6a489c351046d 0x244a487c1f1121e)))) (q (q (q (w 0xd842dd4913867e 0x245631488670cb6 0x19c43ae890f0ead 0x18443b1861f03ba) (w 0xcac321490f8aae 0x246615582ce922f 0xb7a48dc5ed0a59 0x13ac248491d856e)) (q (w 0x24860a284b6923f 0xbaa491c5f505d5 0xd5411b49258556 0xc6c1bb43418682) (w 0x1a1a0b5c16f02d6 0xaec06446878d12 0x14f42ec82168d13 0x167432045d9839a))) (q (q (w 0xdcc1278236924f 0xadc17f82df05ba 0x24ae15e860e9253 0x1902496c2bd046d) (w 0xd7c492492f8c52 0x24ce308861e9263 0x141a49ac3690721 0xe941e8493782f2)) (q (w 0x24ee2ab89329273 0x13ac49ec0ff092d 0x25061408384927f 0x6140b649438bd2) (w 0xe541a4836a928b 0x4a24a3c187072e 0x19f4006494981ea 0x10742d9467d8cfe)))))) (q (q (q (q (q (w 0x5b233fc5e30bd2 0x1b1c396494b8286 0x253e2ce85e4929b 0x19024a8c0f50249) (w 0x24b417d49538826 0xb6a4aac1b303ee 0xaec00f4957856e 0x8da4acc2dd10ca)) (q (w 0xd6432e495b83da 0x257e276865e92bb 0xf82488c9110449 0x74c4ab49618242) (w 0x259622c850a92c7 0xb424b3c3ab0a7d 0x1b0411249698be2 0x25ae2f6852a8d83))) (q (q (w 0x8da376c6ed07e5 0xcf411b4337866e 0x25664ac896d869e 0xb724b7c5ef0c89) (w 0xd40414971807a 0x25d612782dc92e7 0x187a49dc6631275 0x31c16149778cc6)) (q (w 0xb0e042815e818f 0x1ce24bcc143063d 0x16c429e497b80de 0x25fe2f8865e92fb) (w 0x19de33c86770019 0xe3233cc0cb05b9 0x3fc24a498186de 0x2616190838c9307)))) (q (q (q (w 0x7f24c3c0f5092d 0xe324acc1b312b2 0x7c43d749898322 0x26360a284069317) (w 0x263e07a80cb0249 0x9ac2dd835b1299 0xbba4a6c65b0cbe 0x12e424049918556)) (q (w 0xf7a4cac0cb1327 0x266624289978756 0x25624cdc0ff05dd 0x7c40f683d10802) (w 0xe940d98061117e 0x183c236891e92b3 0xb7412782370632 0xef40fe82b7123a))) (q (q (w 0x156403081b30c22 0x17dc17741fd8f7e 0xef44cfc495133b 0x125a4d0c7ad01fe) (w 0x26843da49a389d6 0x7743da81fd03ee 0x6cc03088bf121e 0x14fa0fec959074a)) (q (w 0x17dc24a48bf8772 0x267e07f899e92b3 0x1fc24d0c0cf0255 0x24e24d2c833127e) (w 0x3d448149a780c2 0x26a617582ef06b2 0x26a24d5c14102b1 0x1fdc0c389a70892))))) (q (q (q (q (w 0x13ec155893f1262 0x26a61de81dd121e 0x50c31c80c70c1d 0xffc224844502e2) (w 0x11b407a8359134e 0x13ac48f849710ce 0x26944d487ed0fc6 0x15640d98611077a)) (q (w 0x31e0fe893b121e 0x19120b8c08b015d 0x14121ffc2d10be2 0xdbc481455989d6) (w 0xef44d187b4934b 0x7c427d89a501ea 0x1841d283d10892 0x2ba1e8c0c7030e))) (q (q (w 0xf443d749a3853e 0x121a1e8c0c703e2 0x24ec3e149a58772 0x121249dc0c703e2) (w 0x13ac3da49a98196 0x26be19588fc935b 0xafc30749b19276 0x1c9448a49b388f2)) (q (w 0x26b41f986eb0e66 0x12f425d87b10f7a 0x10ac2a2893b1362 0x24ee2758506922b) (w 0x23724d8c0dd11b1 0x24543d548dd88f2 0xf443d5491583fa 0x1f121e8c1fd122a)))) (q (q (q (w 0x7c406387cd133e 0x243c1de81dd07a2 0x262c3ee40c783fa 0x184063893883fb) (w 0xf4603c80ac818f 0x188a487c0f5025d 0x155c3088915893a 0x1fc05840c7818e)) (q (w 0x262e0a281588aaf 0x1c361f988930e19 0xd5a1e8c08507a1 0x9d40514317862e) (w 0xcde1a183369127 0x8da2abc2a50aad 0x189219cc3390692 0x11244c649b58932))) (q (q (w 0xe9443f816f02da 0x26de24c8622931b 0x17cc2a749b98c22 0x25c44ab49bb892a) (w 0x2640584971856e 0x26fe24c8620937b 0x26de308857b136d 0x18442bb85230ac5)) (q (w 0x270e28f85509383 0x271602f806105f9 0x271e2db85b90d35 0x157a4e4c5f30aa5) (w 0xd416f49cb8a46 0xce24e6c0e70272 0x273e1ca839706da 0xa4411b83391269))))))) (q (q (q (q (q (q (w 0x21fa49ac9cf053a 0xdaa43fc7cb0fae 0x273e1c88397053a 0x14524e8c4d70a35) (w 0xef42b349d38996 0x275e1ac886693ab 0x276609b80330265 0xdaa4edc0e305c5)) (q (w 0x27761c883970536 0x8da4efc09904fd 0xe5c1b4836d053a 0x7dc17c49e18722) (w 0x27964e4849493c7 0x125a4f3c6730bc5 0xd417149e98786 0x50c0ac49eb8066))) (q (q (w 0x27be2d3864c93db 0x12524f8c64d10b1 0x9c446b49f38786 0x27d602b856291af) (w 0xf924fbc60b05b5 0x182c16f49f98756 0x1a1e343800c93f7 0xcda4fec291066d)) (q (w 0x27fe1cb839506da 0xb7a500c09902dd 0x9dc17c4a0383aa 0xbfc13982fc940b) (w 0x18544f14a07856e 0x282e30a82fe9413 0xbda4bac97505bd 0x11a40594a0d86b2)))) (q (q (q (w 0x284601c815e941f 0xf0c509c51f0aa5 0x24a65038928942b 0x2aa50bc3c307c1) (w 0xe5250cc05500b2 0x120250dc19506d6 0xcec11b4a1d89a6 0xdc2414a1f8696)) (q (w 0x288e1b782f69443 0x27f64ff89fd13c1 0x27fe1a1829d072d 0x289632586030a81) (w 0x289e01c825103b1 0x224a436c03b10d9 0x6c4513489380b2 0x18e62cd8638944f))) (q (q (w 0xf3a2e2c5970b89 0xe941e943cf874a 0xeee1d183ba87a7 0x7fa100c1b30401) (w 0x16542d941ff8366 0x7660d881d88b67 0x76a0ebc1b103ad 0x165c47941db8362)) (q (w 0x28a630982fe91e7 0x235a515c6130c3d 0x38c43748d78362 0x16962c685a490df) (w 0x7922d1c58d0b45 0x6ac0f341e58356 0xad60d682b483cf 0xeca23ac39f08e9))))) (q (q (q (q (w 0x6a40e043b38736 0x16ee2c785ba8383 0x70a290c5910a41 0x65c1e841c38352) (w 0x28562b68a1487a3 0x26324aac61512a9 0x6444ee498d8312 0x21e6201887893bb)) (q (w 0x271a21bc4f1086d 0x6a443949c78b1e 0x1a0e341800c90e7 0x3233dc67b0019) (w 0x1af4112400d8d02 0x1af635f82248d03 0xad2112c6c30449 0x1b3c15a46bf8d9a))) (q (q (w 0x1b0e37483f2856b 0xfca366c6eb07e5 0x1bc41f946cf8dde 0xfce37983f28dd3) (w 0x11d2375c6fd08e9 0x1c0423a46ef8dfe 0x11d637d84748de3 0x1482379c7190a41)) (q (w 0x1c5c29046fb8e36 0x1b5e39886d68a43 0x1b0a340c7310d01 0x1cc423a46c38e62) (w 0x1486398852088eb 0x1c12355c7330d55 0x1ccc33d46fd8e66 0x1af639986bc8cf7)))) (q (q (q (w 0x1a42366c7330d99 0x1cbc35646918e5e 0x1ad639786b48d5b 0x1afa371c72f0dc5) (w 0x1cbc37546bf8e5e 0x1bce39786f28dd7 0x892006c7290019 0x1ca436742258e52)) (q (w 0x1a2e389868a8d9f 0x1b92352c7130d49 0x1c4c37c46e58e26 0x1bfe38987088df3) (w 0x1a0a380c7130e21 0x1c4c37446838e26 0x1b7636f86dc8dd3 0x1ac2346c6df0d19))) (q (q (w 0x1b7c35146b18dbe 0x1aee36f86ba8d47 0x1a9a34ac6df0d29 0x207400f46a78dbe) (w 0xff61fe801e8dbf 0x7a1d3c3a7003d 0x1e1400f43a38746 0x1c2640d801e8e0b)) (q (w 0x7a1ccc399003d 0xea400f43a5874a 0xfde1fb801e8753 0x7a201c403003d) (w 0x204400f47118f66 0x1c5e3fa801e8e27 0x7a38cc825003d 0x1f8400f471b9012)))))) (q (q (q (q (q (w 0x1cbe40a801e8e53 0x7a398c761003d 0x1f2c00f4733901a 0x7e3a1801e8ec3) (w 0x101a00ec01d080d 0x5420347438f12 0x6600c8406802b 0x1b7a203c7a10e85)) (q (w 0x69c38246df8f42 0x1c263cf87088e0b 0xea21ccc7870731 0x6bc37d43a9836e) (w 0x14860d785208df7 0x1c42379c1af0de5 0x1e5438947118eea 0x1c5e3c087168e27))) (q (q (w 0x1c6a38cc7a90e31 0x1df4394471b8f1a 0x1cbe3cc872e8e53 0x1cca398c7550e61) (w 0x1de43b047338f22 0x7e39b801e8e87 0x21e239bc95505ed 0x16142ec476187f2)) (q (w 0xabc15689108bb3 0x25d401a81d88f0b 0x74410478985be 0x1e8642a80150032) (w 0x1ece0f886150ac5 0xb7a3e5c2ab05a1 0x1fd60e687e18576 0x163412084130d35)))) (q (q (q (w 0x1f4a404c52d0a5e 0xf1433e480d8786 0x2046249849708e2 0xadc40ac1cb05bd) (w 0x20762b887e69037 0x223c412c4790745 0x15c43e84879890e 0x25562b888489223)) (q (w 0xe52516c1f10abd 0xeac2424a2f86da 0x159c2da865c9463 0xb6a519c6030c4e) (w 0x289c0af4a35807a 0x6e42974a3785c6 0x193c12688ce9473 0xa3c11b424d8ca6))) (q (q (w 0x3dc33e429b8536 0x28ee1ac838c919f 0x17e2477c4e711dd 0x19642844a3d8cae) (w 0x4240068698947f 0x290615982ec801b 0x17dc1764a4381ee 0x291e31a864e948b)) (q (w 0xcd619a82250da5 0x1cfa524c24903b1 0x3c42404a4b830a 0x3cc2404a4d89be) (w 0x6400e8716949f 0x17c41754a51802a 0x25c04580aa94a7 0x233e07d88ce94ab))))) (q (q (q (q (w 0x16342c9864310ad 0xcc6368833094af 0x108c52cc03b0775 0x296e078815f090a) (w 0x17e252ec5930c81 0x18b43224a5f8562 0x97c130865c94c3 0x29962da85e694c7)) (q (w 0x1634361871f0b49 0x9745298a6294cf 0x1a043644a5384be 0x1bd636186f494d3) (w 0x277a2d2c2410b49 0x1afc36049df86ea 0xbc2535c30d0d7f 0x2972536c25f04ba))) (q (q (w 0xc945304a5d8b1a 0x102c4b5864094df 0x1342a94a718b3e 0x98412e89c294e7) (w 0x29de28f852c94eb 0x29e621984390a9d 0x29ca53dc34711a9 0xb42974a738096)) (q (w 0x29fe28f852a94fb 0x14ca540c34712ad 0x130a541c411082a 0x193a542c6cf0e0e) (w 0x1c8a543c2e10c0e 0x16962c685a50d8e 0x2a262c9858f0cb5 0x2a2e1ad86310cbd)))) (q (q (q (w 0x29ca546c4150a55 0x10c432d4a8f8a3e 0x190a548c4ed0a12 0xe02549c5a1047a) (w 0x149c2fc4a9586b6 0x25ac32145278c7a 0x2a6622883e2952f 0xf9254dc0410745)) (q (w 0x246c5494a9d88b2 0x64389491b8b42 0x1c62549c015003a 0x3c42424a9f81e6) (w 0x2a8e1ac865e9543 0x294254dc1b11535 0x6e42994a519002 0x2a9e39385ba954b))) (q (q (w 0x2572554c6310cb9 0x1c842d1495d8b6a 0x1cb42dd47218dd2 0x2a561928a949557) (w 0x157a556c3610705 0xe3a557c5bf03ee 0x2a2c34d4ab186da 0x2ad631a86509567)) (q (w 0xf82485c90b05d9 0x3c446a4ab78762 0x16745324ab9868a 0xa9c0c8839294cb) (w 0x2af62da865a9577 0x158c2ae8277046d 0x193c2d786030c6a 0x107c1dd4abf8ca6)))))))) (q (q (q (q (q (q (q (w 0x37c560c4810906 0x10bc28340118022 0x2b162df85649587 0xeea563c3ab07c1) (w 0x139c3744ac9802a 0x139c3764acb89da 0x58c0564acd89da 0x115c285416382ce)) (q (w 0xa74148823682cf 0x2b3e22c8508853b 0x2b460da81b105b5 0x242a569c34505c5) (w 0x28d416e490b86be 0xa4c04c80ae946b 0x278e1ba89e295ab 0x2b5e078896d05b9))) (q (q (w 0x2a7256cc0970155 0x19c0944a9d80de 0x2b7607882e095b7 0xeb456fc59f0a55) (w 0x2b8e21083ba95c3 0x2b961ce839b07b9 0xf72573ca790a11 0x2b0c2854ae98782)) (q (w 0x29a653482869587 0xbaa575c0650421 0xd761ae8aed83be 0x233c577c1e305dd) (w 0x2bc636286c10d06 0x2bce218842d0a9d 0x21438b4ae795ce 0x2bd605880b3012e)))) (q (q (q (w 0x2bde03a807b0e2d 0xc60588031015d 0x70257cc2850709 0x1c7c2d14afb848a) (w 0x5dc5674afd8d02 0x2c0608181e695ff 0xb72581c0f505ed 0x19943104b0581c6)) (q (w 0x42c0878710960f 0x2c2e334864a9613 0x192a586c4d3090d 0xa745174b0f8b4e) (w 0x27864f0833b143e 0x27d2588c43f1271 0xdc38849f580aa 0xbf402a81349627))) (q (q (w 0x2c5e2ce852a962b 0x27820fac1f505ed 0x1e409c49e18cd6 0x2c6e04c81689633) (w 0x1c42310c6670c41 0xf042a74b1d80e6 0x2c862b787ba963f 0x2c8e020853703b1)) (q (w 0x2c9609980530271 0x76616f897503b1 0x7744e4c9c910b9 0x27a41ac80f505ee) (w 0xf0c2b78867164f 0x16ac0e9853c9653 0x18442bd861e9657 0x1574063855e965b))))) (q (q (q (q (w 0x2cbe291853c818f 0x14ea598c5810c3d 0x2812599c5770a46 0x45c3884a0584f6) (w 0x77450a4b35822a 0x27060fd89c0966f 0x179a59cc6631661 0x1740ff4b3b889e)) (q (w 0x15dc29180c6967b 0x15dc30f4b3f8c22 0x3f43434b418c22 0x1bb41f9881101f2) (w 0x10de21b843c9687 0x10f62d388891671 0x7fa5a2c3ab08fd 0x134c3294b4784de))) (q (q (w 0x258e1a789629693 0x2aa5a5c0ed1405 0x13942834b4d8496 0xbaa5a8c4bb169f) (w 0x1d025a9c1ab035a 0x113c23483df00de 0x260a5aac39b073a 0x227a5abc39f073a)) (q (w 0x235a5acc5b506b2 0xc6e1cb83910636 0x12025adc6290bf1 0x240201fc47f007e) (w 0xaec54d4b5d80fa 0x4925afc2e305ba 0x2d7c2424b6182f2 0x2d8e5ab880696bf)))) (q (q (q (w 0x1ec25b2c0c10731 0xaac2fc4b678b0e 0x1d7a5b4c3a1073e 0x3a45b24b6b9306) (w 0x2db624d888e96cb 0x145a5b7c34d0c9d 0x5ba5b8c66908d2 0x7341714b738142)) (q (w 0x2dde1ce891e96eb 0xc2c52f4b79873e 0x2df65bc880696f7 0x113c2894b7f9016) (w 0xe7424a4b8195ca 0xdc0984b83873e 0x3d424d8b65090e 0x2dfc403818f1706))) (q (q (w 0x2d940a0839896cb 0x7400a839896cb 0x13545b24b8588ba 0x1941f04b6596fe) (w 0x2e2612981d6970f 0x23ea5c5c34d0ca5 0x6340994b8d8546 0x2e162318b84971f)) (q (w 0x2dca5c8c5390909 0x284c4094b7389ee 0x18fc43088229727 0x18fe2ce86270642) (w 0x1d7a5cac6ad0385 0x2d963ef8b6516c6 0x4aa5cbc35f06fd 0x6341c84b9980de)))))) (q (q (q (q (q (w 0x2e76275865e9737 0x2e7e0c5807f025d 0x28725d0c35f0701 0x107c2414ba38932) (w 0xcac1c04ba58902 0xa6e14d8392974f 0x201a5c2c8191709 0x2eae2718ba98922)) (q (w 0x201a5d6c39f073a 0x18925d7c0f51706 0x15ec30e4b6796ce 0x68428b4bb18c22) (w 0x2ed626884869767 0x2ede03282a50421 0x14525dcc5a70a79 0x2de44054bbb8312))) (q (q (w 0xe7c1ce8490977b 0x2f062c08624977f 0x14425e1c4e30a21 0x14d430e4bc589ee) (w 0x2c364418b0d0bfe 0x2f1e2d385ad0775 0x8525e4c4eb1149 0xdac1c64bcb80ee)) (q (w 0x4c403b87b0979b 0x126c5e7c0e5021e 0x2df44058b650336 0x2df6302864e96cb) (w 0xe7c1ce8b6516d5 0x1f7a5b2c8070fbe 0xa8c2f54b6396c6 0x2d8c24d875e96d7)))) (q (q (q (w 0x1fcc452882297a3 0x146c27186730cd2 0x645c24bd38a26 0x2f565aa8bd2970b) (w 0x118c22e84f51709 0x2f5e40c851b0a2a 0x75454d80df10f1 0x175c29e853b179e)) (q (w 0x1d7c5eb878717a6 0x2f443ef818917aa 0x18245e8888e979f 0x6245ea4bcf979e) (w 0x1f7c5e88bcf0ebe 0x2f562c187b0979f 0x63c3af4bcf979e 0x2f6623c848097af))) (q (q (w 0x1be422d806f17ad 0x13ec1f483ed0d5e 0x9142278bd30382 0x14bc2958ae507c2) (w 0xe745e7880f0ae2 0x1f7c1d0839b000a 0x1abe26a82c517a2 0x2f3e10782730729)) (q (w 0x2e1622e88191709 0x230a5ebc5230a7d 0xe741f04bdb8cda 0x2f7e0328bdd8736) (w 0x2f8623184d717a5 0x2da43138bab096d 0x11dc5b2839f073a 0x2f8426a8bd3170a))))) (q (q (q (q (w 0x2f4435787c90312 0xe7c5ad46af8fbe 0x181432547df8742 0x2d6e20c841d08fe) (w 0x135c5b2c1890a25 0x2eae1af82ec970b 0x2f4e07f8bd18556 0x19bc3578b67103d)) (q (w 0xe625b3c6af103e 0x132c25b4be181b2 0x2f8e2bf8622896f 0x1d7a5f2c5870c49) (w 0x207c5b3849f16c6 0xcac16746af8d5e 0x2d9e0748be096c7 0x2ca5f0c47d05bd))) (q (q (w 0x178a5f3c467011a 0x1e0c5344be98886 0x17042f14a69902e 0x1dc03e839897d7) (w 0x1abc5bb880a97db 0x235a357c807073e 0x85417e82f7057a 0x204c3d881f10426)) (q (w 0x2dde35788190ade 0xbf25f7c0e50905 0x1ec40f88bed057e 0x2fb6357856f1026) (w 0x204a5f8c0eb05bd 0x7c41094bf38c2a 0x2fde309862297eb 0x4ca58ac1131629)))) (q (q (q (w 0x66c4054bf98336 0x2ff61ac837e97f7 0x2dda5ffc1f10f61 0x19a445c4b7797da) (w 0xe7432c8ba897db 0x1a2c35c4ba9873e 0x1405381e500e2 0x1635782e50012)) (q (w 0x126c405891f100d 0x2e4a038c39f073a 0x2452345c1dd03e2 0x19bc3124b938af6) (w 0x300e269847e9803 0x2fea602c1f105f9 0x4dc1cf839d123e 0x184c48a4bfb97be))) (q (q (w 0x2f7e5ef8136980f 0x184c604c5871229 0x2ff65fe82f69817 0x2b940ee8267000a) (w 0x204c5ee854f0aa6 0xe841ce85690afa 0x1a2a002c11b0d5e 0xdfa345c6af073a)) (q (w 0x83c606c3590502 0x14bc0dc868b05ee 0x15c435783a10736 0x1ec4605881f000a) (w 0x2d9a002c7f30d5e 0x694099813700ee 0x1a2e3d88b7f0936 0x39446a4005800a))))))) (q (q (q (q (q (q (w 0xc84357832b0f92 0x2d9c34587f296cf 0x160448a4005800a 0x2f54407468b8c26) (w 0xaa41684bd5800a 0xd643e48c0f85f6 0x4d41c080cb01d6 0x5cc3578bdd00ca)) (q (w 0x207c5bb807117be 0x203c5b386af0d16 0x2fea5b3cbd5000a 0x201c409856f00e2) (w 0x1a2c40f8b670c2a 0x2d9e3578005101e 0x202c3a0845915c9 0x1fcc5ef81a50346))) (q (q (w 0x2fcc5bb474196ce 0x2d9e35785690ade 0x207c5b380710e81 0x1440786af0d16) (w 0x1c40c78b80800b 0x144118bad09a6 0x2d9c40f400596fe 0x142b4891500e3)) (q (w 0x1a2c30980708d17 0x165d780050d5e 0xb7a038c57b12ed 0x75a345c1cd01ae) (w 0x13ec250474184a2 0x15bc2a94b67800a 0xe740ee81f11026 0x153a5bbc6af0742)))) (q (q (q (w 0xe841ce8b7f8ade 0x16c0c4816e9703 0x157c2b184471272 0x19545c088130af2) (w 0xc04154860b0bf2 0x138c35783a1073e 0xca45344bad96ee 0x17e41c18381055a)) (q (w 0x16e45d4806f0242 0x15bc5c083e10caa 0xe7c1ce86151026 0x1d7c35783a10736) (w 0x1be435c4a69800a 0x1bc0f2845b1753 0x154c57283e10b72 0xfb41ce856f1702))) (q (q (w 0xfa41d0839b0012 0x143af86af05ca 0xfb62d5853c87d3 0xfa440985230af2) (w 0xdd41b982370392 0x202c3d88a69175a 0x1abc40c878716ce 0x125407a84910c2e)) (q (w 0xfa6403839d073e 0x7c4140857d0421 0x18fc2fc4a698d5e 0x6e45348385058e) (w 0x14bc29580650242 0xe7c1ce857107c2 0x143af83a10736 0xe741cf84950f62))))) (q (q (q (q (w 0x47418783808c7f 0xc8c15682d10bf2 0x6f40f286b30d7a 0x284c2a7852f04ce) (w 0x203c31f88130ad6 0xe7c1ce849507d2 0xe6c00488170f06 0x1d7c35782e50742)) (q (w 0x1afa187c807000a 0x1e0c5358381060e 0x1abc172800b102e 0xad435b81e487d3) (w 0x2c00483e9043a 0x258413386af05ca 0x153c2a986550bf2 0xe841cd839f073a))) (q (q (w 0x12442b780050ebe 0x201c1cf839d092a 0xadc17e400b861e 0x204c30a830f0f92) (w 0x2ffc07a86af0016 0x125400588130d5e 0x2e403839f073a 0x288a15ac1cd1239)) (q (w 0xe7424a8b7701ea 0x14fa187c6af073e 0xc3c403439b88fa 0x2e00587f30f62) (w 0x22ba187c88105dd 0xa342f143e98512 0x18fe32983410b7e 0x1ade0f6828d0429)))) (q (q (q (w 0x158235fc61505f1 0x12941f9480f9272 0x18544954817882a 0xd8c1b2869a915f) (w 0x187624c861c9257 0x7924b0c04103ad 0x29a62a7855304ce 0x1422535c5230f65)) (q (w 0xb7a572c3e30242 0xd0455a4b6781e2 0x743984ab5846e 0x2dde3b680150032) (w 0x3fc5c0c88105d9 0x2ebe1898236975b 0x2f56327864b04ae 0x190c0158687102d))) (q (q (w 0x2f7e167864505a2 0xb425f9c11105ed 0x43c46847858f0a 0x2fee197864491a3) (w 0x2bf2535c57914d5 0x190c20a8527048a 0x2e543604afd8c8a 0xb3c1228646972b)) (q (w 0x13c24a4bff865e 0x23e2608c10305de 0x2d8a609c35f09d6 0x1dca60ac1a9035a) (w 0x14c085870500fa 0x12745c7818d0272 0x306660a8776982f 0xbba60dc6cd1151)))))) (q (q (q (q (q (w 0x4e260ec1ad0356 0x45c3824c1f831e 0x308e07687049843 0x25b2612c3c30aa5) (w 0x6ac6124c27834e 0x12e447e4c25835e 0x2052615c4851853 0x30943c5481581e6)) (q (w 0x15a43b9857d0f2e 0x278e30a89e2985b 0xbf40f780db1845 0xcc1094c2f856e) (w 0xbcc019cc210396 0x308a179c0bf185a 0x2fc17982f900ba 0xca179c2b7185e))) (q (q (w 0xbcc61680bf05ea 0xbd63ce8c268067 0x83a611c2b705b6 0x308c0f482f704e2) (w 0xbda611c033185a 0x1c12613c1e906ea 0xbdc18f81ef0182 0x714613823706e6)) (q (w 0xcc611803d05b2 0x1e740d382f30bf6 0x4546104033856e 0xbd40f4837505ee) (w 0xadc16e82df0396 0x7dc4e540338066 0xce01987728183 0xb7a179c89b0925)))) (q (q (q (w 0x7438242f58c1a 0x189218fc0150032 0xc84328489b893a 0x307607f8c1c9397) (w 0x1412610c41307b9 0x1b3c3774c238972 0x30be338861e985b 0x30c62bf8c250f2d)) (q (w 0x30ce48a860117e1 0x30d631484eb0cb5 0x1c1423c81410d11 0x3d4456807d00ee) (w 0x6ac019877b05de 0x1d4c0758773035a 0x1e2c019877b183a 0x22b60f68ac48067))) (q (q (w 0x2b162b0843f101d 0x24e25e6c18d1799 0x4ba61bc55f088e 0x1c1261cc11300ee) (w 0x4bc17e807d057e 0x44430a81f11872 0x30ee2b78c249873 0x30e661d8c390f2d)) (q (w 0xa8c3b94c3d8ee6 0x6645a98359071a 0x66461e4c3f8efe 0x305c3d14c3d8efe) (w 0xc8461f877b187a 0x39460a82cf0efe 0x6b401987770352 0x69c0c38934982b))))) (q (q (q (q (w 0x306260bc6710f3a 0x305c3bf4c198066 0x133c18f4c179832 0x24e218fc79d09ba) (w 0x157c10a85bd13ea 0x148c0f88a6b0546 0x15c43cb87930ee6 0xbda61ec5690ade)) (q (w 0x84c10a831b0716 0x24e4032815900be 0x128422383e10342 0x12042af83bd0756) (w 0x7c42918a6b090a 0xe2e61b87b28637 0x28c42974c3f93ea 0x6a43ce831b0f26))) (q (q (w 0xc6e3d18c3d035e 0x1e4c29783ab0905 0x157a3c9c1af0352 0x1e4c2918a6b088e) (w 0xc6c26a831f0942 0x1dcc3cb81f10afa 0x17e42368c3d184a 0x32c60c877f035e)) (q (w 0x1e8c16982cf0642 0x30540d481ad182e 0x1e5a18dc0330eee 0x1e8c18d86151876) (w 0x266c3bd431b982e 0x6ac60a87530636 0x2e4a18dc629035a 0x6b4169431f8c22)))) (q (q (q (w 0x1e4e01987770352 0xb524cdc5691861 0x193c24083210196 0x134c30e85fb0bfe) (w 0x1ddc0d486650932 0x2e4e18d87a70066 0x24f260ac4df0c9d 0x305e275893d8786)) (q (w 0x12743bd87970ea6 0x187c31286130c22 0x30525c9cb930f1e 0x18142424c158642) (w 0x1e9c3318b929833 0x266e3b9899b0636 0x52e23c814b0191 0x1dc1f487050582))) (q (q (w 0x69c097838d00fa 0xc843b9818d0f3a 0x6b43c980cb059e 0x1d4c01987770352) (w 0x309614589bc9727 0x24c43bf4c3180fe 0xbbc1ac80f51726 0x1ddc0d681ab16a6)) (q (w 0x2df450e41ab8066 0x146a50ec49b09a6 0x60c3a94b538882 0x1e8c3c980cb1872) (w 0x6ac3bd87531336 0x11bc31785f88357 0x130a3a9c1af035a 0x6ac3b944c3881a))))))))) (q (q (q (q (q (q (q (q (w 0x24de27589368357 0xb3c31386691829 0x6b40d480330eee 0x1dcc1e68a6a96fb) (w 0x1c1461d80190f2e 0x121401d84230776 0x1e745be85f908da 0x57c60e877b035e)) (q (w 0x6240ac81450282 0x32c18d87a709be 0x6b40d482cf0642 0x1e8c01987770f26) (w 0x6be3c781ab1336 0x21b2382c1ab126e 0x9641b784850536 0x194c0a1877b0c0a))) (q (q (w 0x57c0ac8c1d0c9e 0x69c3c980cb069a 0x134c33681ab0f3a 0x69e0ca831b0f4e) (w 0x124c36b836710d5 0x141c199811d0da2 0x13ac3c98c1d059e 0x1c143bf81a70f1e)) (q (w 0x87c10d81a9035a 0xcc3bb831b0446 0xd9c47c41a78356 0x1bfc2618509023a) (w 0xccc36886d50dae 0xc6c111821f0436 0x17bc48f421b89d6 0x1b0c10fca91085a)))) (q (q (q (w 0x1424261840d0e06 0xb3c10d81790447 0x13ac3c98753183a 0x1e6c3c181a9035a) (w 0x6ac01987770636 0x18540604033834e 0xce01981ae8183 0x14220d3c2bd12f1)) (q (w 0x5e41c241a9889e 0x6b603e81388357 0x178c2f584430b89 0xce019878a835f) (w 0x86e2d684630bd5 0x1bea002c0050ebd 0xe84379429b8742 0x14861d085208637))) (q (q (w 0x284a36acb570009 0x15ac4e146f38ad6 0x1c162b58a8e8df7 0x2d6a063c611018d) (w 0x2d54002441b8836 0x10f6331843c8ea7 0x205a35bc57d0d6d 0x15f4456475f8b1a)) (q (w 0x1d8626687608ee7 0x18923bbc56b14ed 0x3ac43c477b8cca 0x1e0e1448bce8eff) (w 0x246a3c5c5fb1465 0x61457a478f8476 0x18fe2be863e8f27 0x15862b085fd0ac9))))) (q (q (q (q (w 0x422b2c2bb0d15 0x12643bd401188f2 0x1dee2068a708d17 0x2e423cbc1c51501) (w 0x193c3298a870c0a 0x1e6e078835309be 0x1814242804115c5 0xd4c4668a870ca6)) (q (w 0xb4a3cec4df01e2 0x161c4bb47a3837e 0x205e2c387ae8f4f 0x1ff243cc4210ca5) (w 0x3fc30f861113d2 0x1a2c3fc87f709d6 0x198c40b8a2b0fba 0x198c40b889b0eba))) (q (q (w 0x11c407c84948d17 0x28aa456c3c3102f 0xc1457848cd8b0e 0xcc17782ed03be) (w 0xc1418382ea9237 0x97c491855092f3 0xf0c2a7492384c2 0x28c2509c51f1337)) (q (w 0x28ce24883dd08da 0x2a4a538c0ff024d 0xd443294a77908a 0x11c0f24a938b5e) (w 0x2d5607c849295eb 0xbba5abc18302dd 0x2c625adc1010566 0x69409c4b1981ce)))) (q (q (q (w 0x13ac4f44b7d8936 0x2e4e1dd84849723 0x9f42e083cf00c5 0xf3e0cc88b280c7) (w 0x18a42758aa30719 0x19ac42c8199179f 0xa8c1a2882f079e 0xb8c0e282a3179a)) (q (w 0xf3e075834515a2 0xae40e283e91799 0x20ec07582dd05c6 0xf3e1a283cf0f22) (w 0x3076087810b0e65 0x7a61cc0eb15a5 0x1d3400c8015003a 0x2d4e5a985149877))) (q (q (w 0x145a61ec4d90ca1 0x141226bc46309ae 0x1bba620c4a7095a 0xcb432246ef895a) (w 0x2be60ba8af89887 0x56413c8255175d 0x9e60b688b502ae 0x4606f87f50021)) (q (w 0x1fd631784ef0cb5 0x1a6a43ec87d0cb9 0x22d601984ef09e2 0x2ebe232845f0029) (w 0x141a622c6090909 0x2532623c509081a 0xcc4e3494d8066 0x20260198808938f)))))) (q (q (q (q (q (w 0x19ea33bc0330ced 0xcc343467b8066 0x19f6019867c8d0f 0x1b12341c0330d05) (w 0xcc36346c58066 0x1b0601986c08d8f 0x1af2340c0330d01 0xcc11246bd8066)) (q (w 0x20460198810844b 0x2aca006c0330019 0xcc34d4ab38066 0xcd601983348d37) (w 0x233a2d2c0330b49 0xcc57848cf8066 0x2d0e0198b4295e3 0x1e12495c0331255))) (q (q (w 0xcc5ef47858066 0x2bf60198afc97bf 0x1a6a019c0331729 0x12743b14b9588a2) (w 0x312e33188cc9893 0x313634186b903cd 0x1c1e26186cf0e0d 0x792627c6830d89)) (q (w 0x2dc53986830d72 0x16ec33e872698a3 0x217448f8435078a 0x3156142869a98a7) (w 0x148c0f885790abd 0x316622c875098af 0x316e36086b503c9 0x7400a80190e65)))) (q (q (q (w 0x1a1c1f94c5d9076 0x11441df83dc98bf 0x77c1b2892498c3 0x21e620f887898c7) (w 0x319610a8035041d 0x57a633c6070c95 0x256a634c25904ae 0x31ae2b0895b8366)) (q (w 0x31b63618703097d 0xac43944ab8956 0x1242439c2cf05a2 0x22a2637c4f1077e) (w 0x6f416748a98cf6 0x13a427286ec98e3 0x31ce13085ba89cb 0xbdc17d81e91259))) (q (q (w 0x1854602492d8c26 0xaac07f82ec980b 0x31de0f8856698eb 0x315a63cc2a30f7d) (w 0x13ac4334c578c2a 0x16542cd864c98f7 0x15e02b893898fb 0x157a516c6151459)) (q (w 0x1842ae4c7f8aea 0x27142b340618abe 0x32062cc859703f6 0x159a641c1f10f7d) (w 0x180451a4c859272 0x4dc05f8138990f 0xbe459e82fa9913 0x2df60748b7c967b))))) (q (q (q (q (w 0x4ba645c3270f95 0xf0c1ee4c8d81ca 0x1854641855e991f 0x1582641c5970b32) (w 0x3fc1874c91877a 0x77441784eb1927 0x2aaa64ac5970ac2 0xef44c34c978d8e)) (q (w 0x18542b38c998602 0x327643088589937 0x260a64fc4eb15fd 0x14ea650c2ef0bee) (w 0x17e24b0c53d12c2 0x4042494ca38172 0x35c07386de994b 0x17402c8b56994f))) (q (q (w 0x12e4328885880b3 0x166c236860e80bb 0x16c0b54b578b32 0x8c40c28ca980be) (w 0x13ac07f890a9957 0x32be2be87be995b 0x1d32658c4eb105d 0x32d60bd8cb3854a)) (q (w 0x192a65bccb11075 0x14f265cc5950b36 0x8d411888451142 0x28b211ac5990b2a) (w 0x203a450c5990b2e 0x1d3420085611956 0x1fb41af838302f6 0x16642cb8caf1142)))) (q (q (q (w 0x31e4400883b0502 0x25fc1754a2d8f7e 0xd7c51681dd1957 0x1efc45087ed196e) (w 0x28b663c8801195e 0x23fc19082a905b5 0xa040ee8203172e 0x32de63c88010f7e)) (q (w 0x260e07f8a451305 0xe0c0b98ca9101d 0x165c65b856106be 0xa042cc84010462) (w 0x203e63c880105ca 0xc841958c3d10b1 0x32de2cd8ca986fe 0x31e440082810b2a))) (q (q (w 0xd7c516880f0fae 0x1efc2be8c791002 0xd6465487d6901f 0x17c64082f7056e) (w 0x18540f885671272 0x166c516880f0fda 0x16642ca84010b2e 0x1efc63c88010502)) (q (w 0x1fb41af88c4901f 0x20044178caf1142 0x203c27187bf18f2 0x90c35e4a2d877a) (w 0x185463b4c818d66 0x158263bc5990b2e 0x2432654c597195e 0x31dc3f68ca903ba))))))) (q (q (q (q (q (q (w 0x138c3df8c791002 0x20ea407ca2d101e 0x243663c8801196a 0x2c1442c832b0fad) (w 0x28b60ba876d187a 0xc8448682a50e9a 0x166c1af8b970706 0x31e440082810b2a)) (q (w 0x166c5164ca98c02 0xe0c19086010b2a 0x28b663c88010502 0x13ac283886700b9) (w 0xc84516883b121a 0xdfc41785950b36 0x31e440082811966 0x24360ba8cb280bb))) (q (q (w 0x31e44008bf30eda 0x2004140838506b2 0x12e449b4a2d98f2 0x216461e86511076) (w 0xc842ca859b0656 0xb744c782f69967 0xc841bd8cb30fae 0xd645f9876d145a)) (q (w 0x32a43f6882f00ba 0x1763008c791002 0x4924c7c3211609 0x263c3b680ff0cf2) (w 0x31e4400832106f6 0xc841958c9c8cf3 0xe12516c5950b36 0x2fcc3b68a2d121a)))) (q (q (q (w 0x2004140835f0fda 0x32dc516c35918f2 0x31e440082810b2a 0xa0465a8382960b) (w 0x2c1441d8c791002 0x2002516ca2d160b 0xbe2606cc79181a 0x2e5c3f68c9d856e)) (q (w 0x31e44008281181a 0x303651687d700ba 0xbf45ab80f513e5 0x20bc407884d056e) (w 0x32ce1e189829953 0x21344c786790eda 0xb5c1094679901e 0x3d407f876d025e))) (q (q (w 0xa041c182ed02e6 0x19e41548c791002 0x20bc6068ca90fda 0xb5e02e8a2d0fae) (w 0x1db265ac46f0921 0x1b7c065807714e2 0x19410589eb05c6 0x82c1af82d68417)) (q (w 0x32a43f686790576 0x20044178c0d0642 0x28b43eb805d18f2 0x90c123852c80bb) (w 0xb5e0bc83828417 0x2172296c35917e5 0x19bc41d467990d6 0x32a62788bde945b))))) (q (q (q (q (w 0xbf265bc6630c49 0xf0c4e44cbb8222 0xf2c08189e49393 0x17602e87be93cb) (w 0x283607a8a0d10d5 0x17465ec5870f7d 0x330630082da997f 0x1db43df890d0705)) (q (w 0x1d3415287be921b 0xc8419589f09987 0xdfa4f8c5950b36 0x31e44008281131e) (w 0x330e0ba8cc2998b 0xbdc1ac8cc51219 0x243663c88010502 0x1d345a582a50b11))) (q (q (w 0x321c190838502ea 0x1db408b81150dbe 0x32fc02e880f0502 0x4444868c791002) (w 0x2d5c4f94cbf921a 0x213448680f5197e 0xe12486c82f101e 0x1f5c14089f11986)) (q (w 0x177c3b68c791002 0x2ff25abc90d00ba 0x177c5ab811113e2 0x17448687d70502) (w 0x2c0a486cc791002 0x33143b64b0386b2 0xf0c58289830fae 0xd7c407882f109a)))) (q (q (q (w 0x31e4400890d0fda 0x30343df490d8f7e 0x1fb445a88a4960b 0x216415b832515c2) (w 0x27c4105864d0fae 0x284c2dc8b050642 0x177c2c188450a3e 0x20642ca858b0b36)) (q (w 0x2434417880f109a 0x200402e85690f7e 0x80c29e405d98f2 0x1742cc8595040e) (w 0x81e363872c8407 0x1efa2efc3c3105d 0x2854422490d846a 0x774407884d0406))) (q (q (w 0x1763df882f00ba 0x178a101c6290c85 0x203e2ca859700ba 0x198c40749f18ce2) (w 0x301c45287ec960b 0x27c458288591002 0x203c516882f09d6 0x2ff61e1898696af)) (q (w 0x29a4606c6830d71 0x179427581a898f3 0x126441d882f02f2 0x200402e85950b2e) (w 0x188c5ab876d13e2 0x2d5e1af8b9c8353 0x184c3f6882f145a 0x200440786290352)))))) (q (q (q (q (q (w 0x6a6582885913e2 0xb52407c4bb138d 0x32f40d449f18372 0x28b61a283968353) (w 0x2c1642e85f31335 0x31f25cec0e50265 0x6745164c7d869a 0x17420083fb08d6)) (q (w 0x177e2ef83e2945b 0x113c65ec74d00de 0x330e07f882e997f 0x16542cb8caf0bc5) (w 0x1b44674caf80ba 0xbb42a68acd07c6 0x162c492889f10d6 0x2bc2662c2ab1032))) (q (q (w 0x31c4663c0cf019a 0xd8c1c9832105a2 0x17e40c88cc506b2 0x21643148ae118c6) (w 0x28b43eb82ab18fa 0x162c2c188450a3e 0x15a4235844f1032 0x10042f1884d1076)) (q (w 0x1742ca85970bce 0x28b640087bf07f6 0x67463ec36f0729 0x179c200846b0fda) (w 0xfec02e85950b2e 0x75a516c801145a 0x11a465e41d7807a 0x113c657884d145a)))) (q (q (q (w 0x165c2f185e70ad2 0x28b63b6805d0b2a 0x32be2cc85950a75 0x22c416882430d81) (w 0x162c036811f119e 0x20ba65ec2ab1032 0x332664a83bd127e 0x2b3437684bb0a09)) (q (w 0x328a566c8190b16 0x233c33e81270566 0x85a651c3e50762 0x328c03283d71472) (w 0x20641e383c1159a 0x15ac570862900ba 0x28e60d488550a3e 0xf8c0ee80650429))) (q (q (w 0x8d42b58a390de6 0x165c02e85e5089e 0x2154664884d0b2a 0xcbc63842358352) (w 0x1a6c4e38b1e9473 0x310466283631472 0x162c28f85f915c2 0x18a463182ab1032)) (q (w 0x2c7e0d488550ade 0x322e08f8c8b1979 0xb3c066832f1235 0x77410881b91162) (w 0x1940368c8b05de 0x211465783ab07ca 0xaac631856f163e 0x20642c582350fae))))) (q (q (q (q (w 0x165c02e85e5089e 0x2154664884d0b2a 0x2ca211ac7bf0352 0x2ca6417891b89d6) (w 0x6a442a8c83109a 0x19cc41d82350fda 0x8d6400866b10b2 0xabc09380bb0bf1)) (q (w 0xf941d8867d019a 0x26164c282d09907 0x1d3406682af033a 0x320c036806f0cfa) (w 0x20641e383c1159a 0x147c570862900ba 0x1ad45664c8b909a 0x153c03385b714d2))) (q (q (w 0x147c5708c8b07c6 0x322e3f6836f109a 0xb442fc80cd0dd5 0x196c37689c7061a) (w 0x13f425d85a110ce 0xe3419088fd0c86 0x114422c874d033a 0x1fb41b7891b1916)) (q (w 0x18a402e88190b16 0x2154426851f15c2 0x1a1c378419d8352 0x1f2c47e80cd0976) (w 0xd645214c8b9032 0xc84193838d15e2 0xf5429781bf1916 0x17440c858b078e)))) (q (q (q (w 0x28e46318b1f182e 0x147c31482ab0bf2 0x33c6454caf830e 0xd644774c8b8f96) (w 0xc84193838d0d36 0x32bc37981e31916 0x2b8402e88190b16 0x2c7c2288c63182e)) (q (w 0x18a415585f91472 0x6a442a81870a3e 0x2c7e06787a29473 0x21342b48a390339) (w 0x6a45948854833b 0x14bc57d852a9473 0x328c03683d715f7 0xf1c1e08acd0d5a))) (q (q (w 0x147c57086291032 0x2d404b86de9653 0x72c0c8867d0162 0x16dc106874d159a) (w 0x78c032806d00de 0x1bcc1f1854f03ba 0x2b8402e88191652 0x1f5c51c87ed0a3e)) (q (w 0x1a6a05ac1a910aa 0x17e432282b10416 0x16e437686eb09fa 0x290c44f88ef10ce) (w 0x6441a2838d06b2 0x2d422884590e9a 0x1f5c51c87ed182e 0x211428f8ae1033a)))))))) (q (q (q (q (q (q (q (w 0x162c2be8583109a 0x1774314805d1032 0x20ec33588590ad2 0x33462f40b58ce6) (w 0x177615682ce833b 0x200411a80b50f7d 0x13b42db865a816b 0x1db405a8a2c846b)) (q (w 0xde427d8674816b 0x28b60d480b50c76 0x6a442a856f0bbd 0x228466187ec8bbf) (w 0x5d409485df109a 0x113c234874d00de 0x1742ca85970bca 0x4a43828c828bbf))) (q (q (w 0x1af4365828700de 0x2a541c28a630d82 0x168428f88190b16 0x6a442a832b0c86) (w 0x48c3c24a398c52 0xf8c2dc806d00ce 0x28e441783c31426 0x190c2d088190b16)) (q (w 0x217251cc32b0c52 0x31b441784a5094e 0xcac47e8a3915e6 0x147c57088190b16) (w 0x16e43c78c4e9473 0xd7c44f83831486 0x1e3e54a88190b16 0x1b403384ef18bd)))) (q (q (q (w 0x284c1f18a330b6e 0x3c441783c3115a 0x2b8440c858b09aa 0x29a2566c7d70a3e) (w 0xf6c3c7845b1752 0x2b84036806f00ce 0x31423c7c51f15e6 0x3fc1f085b90762)) (q (w 0x20bc1e18a151426 0x20643c781290256 0x12423c7c8450a3e 0x2ca61e1846f09de) (w 0x116c37b86cd105e 0x2b34579878f02ea 0x211428f8ae11472 0x15a42be8583109a))) (q (q (w 0x20ec40c858b0bbe 0x1bde340871e8bbf 0x1efa37ac6f508b5 0x2d43b68a2d0bbe) (w 0xafc08a89b08bbf 0x11a43a6478f88f2 0x26c60bc81751076 0x15a4516c469197d)) (q (w 0x179c3df857d109a 0x16542cb805d0bc6 0x2b3665885089473 0x113c4d88a391076) (w 0x16542cb85df0bce 0x177e3b680b500ba 0x114c1f284110a15 0xeb4546850a9473))))) (q (q (q (q (w 0x21744174a8d88a6 0x141c5428507094e 0x147c5738a8d1962 0x2a360bc88190b16) (w 0x160c2f2844f1599 0x1742ca8597108a 0x19c33d86ca959b 0xf8c573c28700da)) (q (w 0x290c1de8a53047a 0x325405283830702 0x1fb4227846b06be 0x21342be88a10bca) (w 0xfec2cb8acd151a 0x17440c85950802 0x2164334883b02f2 0x2a342b88acc951b))) (q (q (w 0x2154334883b02f2 0x192a546c8590352 0x28b441d850b0972 0x15f422789b1109a) (w 0x2a342f185e70ad2 0x2d42ef88590f7e 0x1742ca85970b36 0xd6c55440b58eda)) (q (w 0x166c1a98c3c8bbf 0x11c433e459b8b2a 0x18ac25286408edb 0x3e407e86869363) (w 0x18b41938642945b 0x21341de8c76951b 0x2ea62698cb8959b 0xbdc61ec05f1271)))) (q (q (q (w 0x31de20081f118ee 0x19f2641c179174d 0x3f456d4c8b878a 0x1240238ca095b7) (w 0x12844694c9581fe 0x79c35e86b29943 0xd841ad86c49947 0x166e2cd8858995f)) (q (w 0x224c6538b9f03fd 0xbdc0b7861500b2 0x444200823105fe 0xad44224059816a) (w 0x7740f786f3194e 0x224e05a81a910aa 0x263c47e84b916d9 0x21341e1889311e2))) (q (q (w 0x44415b87bf180a 0x224e417859b016a 0x2e7c09780770145 0x38c05a84010462) (w 0x8c611880b502d6 0x77403e81cb0419 0x42c08782f10dbe 0x63c3df823101ea)) (q (w 0x138c1af80b500ba 0x200444987ed114a 0x19cc1ca420d8b36 0xdbc05a81a500ba) (w 0x23c61a2838c9127 0x2d40d2805d06b2 0x329e07180b4931f 0x2d40d2849b0265)))))) (q (q (q (q (q (w 0x168434d4cb1994e 0xe5c190864315c2 0x99c50188450ce6 0x1b7c15485f50562) (w 0x42c08782ed05e2 0x13bc6538cb101ea 0x263c433865d0872 0x18a402e88190b16)) (q (w 0x224c3f680b5034a 0x836417859b041a 0x20ec42c86691751 0x263e0c780b48b37) (w 0x121a5d4c0d50169 0x126c05a4cb1806e 0x1b7a65ec83b1973 0x276409980771752))) (q (q (w 0x63c3df8cbd026e 0x276641d80b50222 0x197421c84a518d9 0x27643f6835f114a) (w 0xcac32188fd082a 0x162c400859b0c52 0x20ec10687d71032 0x269607789a48b37)) (q (w 0x4e4085807d0dbd 0x32e43df8b8f164a 0x2d40d287cb0196 0x224c3f6820d0fae) (w 0x224e03988d0841b 0x50401d886d0dbe 0x394243815902be 0x32e405a822b09aa)))) (q (q (q (w 0x2d40d2820d0642 0x2d2106c83b0b36 0x774178422b8222 0x1f400886de8b37) (w 0x263c3df8b250272 0x20ec05a8cb9194e 0x21542b8890c8dbf 0x2152486c5690352)) (q (w 0x263e10681a90ade 0x219c02581011951 0x18a4195893105da 0xd7c2f1866910b2) (w 0x20642ca858b0b2e 0x1fb4155883b00ba 0x1efc4c7884d1142 0x1b7c3eb820d0ad2))) (q (q (w 0x16542cb89e68dbf 0x8342b4883b00ba 0x200436f882e841b 0x11643a6420d841a) (w 0xd6433c46df8a12 0xadc602884d00b2 0x13e427587bf0456 0x834202840109f6)) (q (w 0x5cc0c586de80b3 0x2d410684eb00b2 0xe0c62a874c80b3 0x5cc0c58435188e) (w 0x23bc1188267123e 0x3d4655886b0cc2 0x1643f6890b06be 0x20642c583791516))))) (q (q (q (q (w 0x100427d84f9016a 0x1efc10684eb080a 0x1641e7880080b3 0x83427d80b50f7e) (w 0x62e2f6855080b3 0x31dc0ee89c91099 0x2b32115c0b517e6 0xd64435891f10ba)) (q (w 0x8c610684eb0456 0x19ec19481bb059d 0x15340f386b30d7a 0x21ac330891f04ce) (w 0x24c41af81010206 0x20642c582ab1216 0x101610684eb1516 0x1efc20282310fd9))) (q (q (w 0x8aa118c0590fae 0x8ae10684eb06de 0x11c4360869101a1 0x18a43218afd048a) (w 0x1f2c16788590056 0xe341ca83210cd6 0x162c1ac836306ca 0xaac05a811b00ba)) (q (w 0x21342be85e28b17 0x21ac42c885d0cd6 0x8ac3f6858b10ce 0x1742ca8597031a) (w 0x1643eb820d09d6 0x8c440080b50f7e 0x59e25e816680b3 0x2792115c1030cf9)))) (q (q (q (w 0x9ac2a8423183c6 0x5cc478458b84c6 0x1b7e0cc8b9c8d23 0x1f5a02cc059105d) (w 0x22843f6890d080a 0x15a42b7884d0f7e 0x6a442a882f00b2 0x4bc07a830e880b)) (q (w 0x13ac10a80cb03ba 0x6e40d1807f1162 0x21142f2853d08d6 0x20041e787d70ae2) (w 0xfec2cb882f080a 0x1742cc85950802 0x1fb410684fb016a 0x15bc42687bf1142))) (q (q (w 0x1642b481a910aa 0x1a1c1e5849480b3 0x12a42fc405d945a 0x68e21a8898816b) (w 0x190a0d4c4f10922 0x189c32d420d8b42 0x18b432143fb8ca2 0x10161af865c8803)) (q (w 0x1b4a2cac54d05e1 0xb522cbc333044a 0x8322ccc329037a 0x38c470420d865a) (w 0x100619284008da7 0x17ec3138aa305f5 0x2a1c2ce8aa48e9b 0x16442fc47bf8ca6))))))) (q (q (q (q (q (q (w 0x18bc1f947d78b26 0x198432f84350fdb 0x1d6453d875a9003 0x18c4182865e9033) (w 0x118c00c80a2905f 0x145c0b7845d08d2 0x1ba414d40a380b2 0x20ee1a687dc8537)) (q (w 0xe4a2eec3270bb9 0x104c3234845869a 0xc844f88a24909b 0xf8a42ac5a71172) (w 0x19ac3fc4859808a 0xe43a048a18cd2 0x6d40d982f88e83 0x23c64e582d091c3))) (q (q (w 0x125205ec1010179 0x19a43e7490d8202 0x272e0898718931f 0x1f924ecc6030a75) (w 0x15d429d49e58cd2 0x29060808a4093cf 0x8da4f3c52313cd 0x1641b5423780b2)) (q (w 0x1cde02c873686d7 0x251a494c0591251 0x16433f494780b2 0xd0602c83408cff) (w 0xcda4b6c05912d9 0x16419c433780b2 0x263602c898c8673 0x27f24e7c059139d)))) (q (q (q (w 0x16446b49fd80b2 0x277602c89dc91af 0x287a50dc0591435 0x1644894a1f80b2) (w 0x5602c80149227 0x62126c0590499 0x16400e401980b2 0x29ee02c8abe803b)) (q (w 0x2b5a543c0591591 0x16414e4aa580b2 0x278602c89e0853b 0x2f5249ac0591269) (w 0x1641f44abf80b2 0x18fe02c863e87d3 0x2eba55ac0591569 0x16413c4ac980b2))) (q (q (w 0x2b3602c8bcc84f3 0x31aa496c0591259 0x1644ad4ad780b2 0x1405b88a880b3) (w 0x2bf6085871892b7 0x1d92316c62d14bd 0x1d0a52fc18d032a 0x45c17b4b8f802a)) (q (w 0xcc634083309753 0x2ebe00a801d0e51 0xa4c5e6c5bf13bd 0x2dc439e4bd583ee) (w 0x7400c872e98ab 0x61c5254c6b802a 0x31de1518c7c9497 0x286a608c2ab1821))))) (q (q (q (q (w 0x27fe33982a313fe 0x2e3e00e8019171d 0xfb62c181c907d9 0x80263ec0f50265) (w 0x16ac2a1420180ee 0xe322d5c5830392 0x1c42653c36b07d2 0xe52654c015003a)) (q (w 0xd1c4594cb987d2 0xe441b483e89167 0xfa45174cbd872e 0x28be65e833b143e) (w 0xb3a65eca7314d1 0x15e45eb4cbf8be2 0x21cc11d837e97af 0xca43624cc3859e))) (q (q (w 0x4543894cc58646 0x332e65f86449993 0x333608183c50929 0x333e0da81b105bd) (w 0x145a668c51f0a5d 0x4c3944cd38312 0x23c3944cd58036 0x5640a18141046e)) (q (w 0x158a66accd502be 0x1a6a66bc6bf0c16 0xc941c04cd98652 0x2f5e0e68bd699b7) (w 0x5941a0828b0155 0x3376042815702be 0x231a66fc0990155 0x38439948c78226)))) (q (q (q (w 0xa6411b4ce181aa 0xd0466a4ce3851a 0x50c11b4cd58efa 0xd040af81590116) (w 0x339e0e6895699cb 0x33a61ba8373046d 0x28ba675c51f14d1 0x1b4c3d54ced8342)) (q (w 0x31a43284cef8f5a 0x9e60a0827898d3 0x33c606d80ed0e61 0x31c24e5c9cb0fe1) (w 0xafc6024c718652 0x32a600c8ca899e7 0x8da5d7c019175d 0x15f43d9436986d2))) (q (q (w 0x301267acc050c16 0x27b411b4cf7856e 0x98c0f349ed8682 0x2d6e5ad8a4119f3) (w 0x329a67dc1f10d7d 0x33f60ac8ca78286 0xe3421282a10125 0x329c1b58cfd02aa)) (q (w 0x33f60ca87e4994f 0x1ea2459c66d1165 0x2ea2540c1b11502 0x19b46764cff83de) (w 0x340602c855e99db 0xdaa13cc10b04f1 0x2e6c1cb8295852a 0xcec1f48a1a9737)))))) (q (q (q (q (q (w 0xdb41b44d038696 0x341630a8a0686d3 0x2aae0f386bb1555 0x341e08a81170e65) (w 0xe12684c1150e61 0x10341ee4d0b8476 0x9e600d82789a1b 0x33a2687cce917e5)) (q (w 0x34464898957038a 0xf92689c26b0b75 0x7cc66a440d881a 0x17242b04cd583da) (w 0x345e12282ce9a2b 0x346632e8c7306fd 0x346e334845d0a2d 0x8da68ec6731269))) (q (q (w 0x23da4a5cce91296 0x201268fc36f0ce6 0xdfa690c6730cd2 0xd046344d2394c6) (w 0x182c180837519d2 0x30143cc4c698c06 0x169c4ec4d25836a 0x31da4eccb0f0b06)) (q (w 0x222e27d888b1a42 0x31de35e86d906cd 0x2fe2693c2ab0fad 0x24743bc4bf98222) (w 0x4544104d298362 0x30dc2b14d2b822e 0xf82696c57f186f 0xdd417c496792ce)))) (q (q (q (w 0xcc612383309a5f 0x19bc4664d3184d6 0x161c1468c649a67 0x34de02b82149a6b) (w 0x9ec22382370532 0xbdc2bf88750f66 0x184c17e82bd0c16 0x24ce2bf89329a73)) (q (w 0x1d3a4bec1c912f9 0x43c4104d3b80de 0x22746534d3d8216 0x157a432c34510ca) (w 0x11943d0489d8b7e 0x5ec4b2446588be 0x19a4234851a92cb 0x34fe27b87a0994f))) (q (q (w 0x179a6a0c4f71a35 0x1544104d438b82 0x351e20783dc9a8b 0x2c3a52ac07514a9) (w 0x160c29e4d498cd2 0xd4c4ed4d4b8b4e 0x42c39449db839a 0x30062c38c009a9b)) (q (w 0x138c42e449f893e 0x1f403b87189a9f 0x38c4b682e29aa3 0x19742da855e9aa7) (w 0x32de2c38cb69aab 0x8da5f1c61117c5 0x71411b4d5784b6 0x356616e82e30572))))) (q (q (q (q (w 0x10c3414d5b92da 0xa5c52a4d5d8e66 0x357e00781da94ab 0x21ea6b0c25b1899) (w 0x2a043c04d6382ea 0x35962918d4a9503 0x22726b3c5af06d5 0x34da6b4c23700b2)) (q (w 0xaf443a844719c6 0x33d60f88c0519ea 0x245a691c3611a45 0x49a69bc32b12d2) (w 0x35b607e8d6b80ce 0x158257ec10f15f9 0x7c469c4d6f8b6a 0x35ce5e987f09ae3))) (q (q (w 0x34b26bac67d0e1d 0x33a44964d2d83e2 0x35de19587ca925b 0x35326bcc5fd0a7d) (w 0x45c38c4d4d821e 0x16143114d7b822a 0x35fe1908a3a9afb 0x1e8237bc6f70b45)) (q (w 0x111c02b4d8188ba 0x36161ba83009b07 0x34b26c3c4630a35 0x28aa696c1170c26) (w 0x5140ab4d898b0a 0x36362c2861e9b17 0xe5a6c7c27b0cfd 0x363a6c8c1990672)))) (q (q (q (w 0x6cc1074d8f844e 0x78c6274d938362 0x35be1de8d6e9b2b 0x200a6cbc17b159d) (w 0xca40e14d998cd6 0x32ba6cdc2d105a6 0xa844c04d9d8d06 0xcec1b58cb89303)) (q (w 0x2e6e0c68b9b0696 0x182c15e889d046d 0x32e630a8ce90602 0xc146cfc2430b2d) (w 0x35340708cdc9b43 0x29ea6d1c07f0efa 0x352a53dc7730682 0x1e445cd4da58362))) (q (q (w 0x251c14a83909b4f 0x79a14ac1951a06 0x9c41264c819902 0x36a622983e49a07) (w 0x1116222843f0a2d 0xbf26d5c05b1271 0xd2c0ed4dad817e 0x19346b3838e9b5f)) (q (w 0x36c62d381da871f 0x35926d9cd931735 0x2f2c49c4d65839a 0x2b5c2d3843f0ece) (w 0x287c2df85e90bc6 0xd2c02c82a31b26 0xda435f4bcb8676 0x36d615b81f10f2e)))))))))) (q (q (q (q (q (q (w 0x33f23cbc79706d1 0xdbc4704cfd81fe 0x1642e1855e9b6f 0x18cc31a8a51046e) (w 0x8da2e1c7810bf6 0x2abc3298db98b5e 0x36ee32786030c6a 0x36f62d7824b0bc5)) (q (w 0x24e24dec2931379 0x35042b08cb9022e 0x36fe1a0818903ee 0x14f26e0c1a7046d) (w 0x17f44f78961049e 0x160433185a70bf6 0x2584124853c93df 0x37160ee8d6e9b87))) (q (q (w 0x197c32d835b138d 0x18d455782369b8f 0x16fc6df4dc98c06 0x1d541a084d91b7f) (w 0xd546df4dcb86aa 0x15d45974dbf8682 0x373612c8154965f 0x331239bcce90e6d)) (q (w 0x33a46e04dcf8d06 0x25826e0c6510b62 0x1a6a6e8c64b0c06 0x7dc6c24dd3855a) (w 0xb0e07082c29b0b 0x32126c2c6151b09 0x276050809d04fa 0x353213ec2b71029)))) (q (q (q (w 0x19a410d4d4d8222 0x36960db8da48437 0x1692557c615155d 0x1445445a58482) (w 0x2f615980bc9153 0x356a68ec1a11a39 0x2b446ac4d5b999e 0x24a6667892895a3)) (q (w 0x272445c3791115 0x16fc031409d84ea 0x9d60ef892280c7 0x2d6a3a6c6070e99) (w 0xd8c5544923800e 0x2d6e2be8cf49553 0x20022e1c6030b85 0x7c466a4801873a))) (q (q (w 0x33560c28da2999f 0x31a24a6ca891299 0x4c66e4c698bfa 0x29ee2be8a7a99bb) (w 0x14e45af800f15c5 0x181c328860d090a 0x3c417184df05ba 0xfc1dd400f86a6)) (q (w 0x11fc21086250a6a 0x134c32584990bfe 0x14e633289bf0bf6 0x284a3cdc79b0f39) (w 0x11c405e479d8ada 0x284e0c28a54817b 0x9e24ffc19513fd 0x61c43240d581aa))))) (q (q (q (q (w 0xa56336829484f3 0x2002031c27700c5 0x44466a42779512 0x21961a08dc09003) (w 0x337252ac1b718d1 0x18440384b5f830a 0x27064e289c080e3 0xbe2634c43f0ab9)) (q (w 0x18d46dc4cd599d2 0xd0466ec64f0ca6 0x18d44be823699eb 0x352a432c8650c06) (w 0x5d45cc4d59839a 0x17ec30383009b47 0x34fe27a8d3e9b73 0x29ac5ad84471879))) (q (q (w 0x28044a54c3d98ae 0x5140b64a0199d2 0x375603c81309b83 0x145a22fc45f0a2d) (w 0x2ec26ebc1891a7e 0x244c5684bb18cc6 0x376e2b887b89bb3 0x19824b4c37b12d1)) (q (w 0x13ac48f8cab1b8a 0x132427a85149bbb 0x37861af8ddc9bbf 0x378e2fe860b05f5) (w 0x25826f2c35f0f59 0x25862918b2f049e 0x20da6f3c56f1081 0xd6433048a7914e)))) (q (q (q (w 0x158430585b50602 0x124c1de80f50ac6 0x37a62758615123e 0x36942d384d90c7d) (w 0x4446f14deb8cd2 0x37be2b787d29bdb 0x8da6f8c56f0fd1 0x1e62523c913148e)) (q (w 0x379a6f9c7950ad6 0x15c43b34de78ae2 0x1adc02b8ad69beb 0x1e5235bc22f0b7e) (w 0x180c3274ad78ae2 0x87419188729bef 0x37ee33187c09bf3 0x21ac32d8a911211))) (q (q (w 0x37f66df8dba9213 0x25326ffc2af05a5 0x11e446c4e019522 0xb540df878491b3) (w 0x3f42494e038b32 0x381e65783809c0b 0x2b1a704c6650c39 0x25845f64ac7877a)) (q (w 0x32a2705c5750b4e 0x234a706c4cd09b6 0x2e2a707c0dd08f2 0x16fc2f44b8b89be) (w 0x384e01e84869c23 0xa3e1c9828f0499 0x247a3a6c4eb0e99 0x11441ed8b4308de)))))) (q (q (q (w 0x311c2848e1580da 0x26b470cc12b1c2f 0xa3a70dc7b10f7a 0xa441c94e1d869a) (w 0x387270fc34d19ea 0x1ebc39c836f09be 0x5dc0bc81730eea 0x1cf441d89dc9c43)) (q (w 0x5dc71087dd0efa 0x19424eece1b02f2 0x386e39b83410b5e 0x38860da81b305f9) (w 0x1cdc113874d1c35 0x49407a84df0eea 0x386e10f85088e9b 0xc023a6c74d0f59))) (q (q (w 0x19ac3d74e238552 0x1d340bc89dd1c4b 0xda40fb8e228e9b 0xc841a58a1f05a2) (w 0x1d343ab49dd8c2a 0x388e2d78b488e9b 0x95c1c08c671181 0x1cdc2698e230642)) (w 0x3d471087af0f6e 0x8c18c2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(5,14563614787),(6,25994340335139282386731012),(7,2072757),(8,118759403888787),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,7674638256168252850309),(25,32040223829836485148057604),(31,120960776290437),(43,13826056329),(44,1040433780048076967),(46,1012666085185398941849200246788),(48,9076870068535266394247),(49,1076456528276422791),(56,16980582631),(78,1108012517094187151),(81,5192853998656006587547736383684758),(90,441403896880578610),(94,391843405895991315),(96,8781695141208258961583),(99,9187550532977523703905),(106,999920074293977235),(165,842270996920696979),(177,7674705805214861066376),(179,563003284902903825),(181,67102467358087024095707278),(184,7674638263316085088398),(197,554003234286264358),(206,17614096554156082120614521895129235460),(209,68725785616455),(211,1126004373065261239),(212,68725315878991),(213,436884902009765913),(214,7969754636150751002757),(215,9445795942810135167150),(224,1315079681447600132),(225,1315106069726666756),(232,12148121733),(235,810742502202318997),(236,8412530547011919970436),(237,1026919682631049348),(242,1324087980348203014),(243,1324114368627269638),(250,855784546259615879),(254,1040437078246555702),(255,1035923583082487942),(256,69519950026403262925840521),(257,8389492796),(259,1652879341253935148),(261,468429893160902701),(262,563017030409134125),(269,1139538264174731440),(271,436896998047211552),(273,2515281263461055165612601863847968),(274,1806001728584532012),(277,119989097627488584571437060),(280,468430991934283783),(282,67077122302031),(283,102266259734690),(294,77380587498732848208527522),(306,30239925592079),(314,468430989786751023),(315,1837520330114523198),(316,869294245227544724),(318,100617462030469),(327,5192923322692747408753945948192913),(330,1139534413736255650),(333,262474119626695511910847709250),(334,106115355779234),(346,1031424932129874068),(353,8117414157133347430533),(363,436884902143983641),(377,60479448473622),(378,116010624778388),(379,104465886920854),(383,1107989974220185750),(391,423386197419933718),(395,9298023808193998979227),(397,218259904036963),(399,16711999641),(408,32947139582506186584784942),(410,37480611392548597437677612),(411,869298644079460514),(412,106115557081250),(416,139100905914530),(430,463906499438460975),(436,869299743725289634),(437,106115691282594),(440,495453140528439366),(453,609136625549358419928757354630),(455,77380587633843586546925730),(460,80273342496835),(461,8560320698775277699221),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(473,1459221259950268420),(477,125358017388676),(487,1008912431551160473),(488,936832844864536709),(489,126457663250566),(500,869296994543542434),(502,125909249401001),(505,15053020595190753755202),(507,923326993851793540),(509,9335115471767988977758),(510,932334193106534532),(511,563000534983155732),(512,68726725025851),(513,986377388634980484),(514,67077591801911),(515,119860593524899),(518,468425493705162760),(525,1153060607324987597),(539,4058707082415199346758),(541,1153027620231151785),(542,139104932896988),(546,9445746396615621009568),(559,77379554490089513927573649),(562,9150598490336890331256),(570,1751949738842415122),(591,136904298537113),(597,32040076413527476763377691),(602,123160269275291),(603,9224385468831423414426),(609,1567320846287716433),(619,1153045214564819104),(624,140754468577468),(626,119687567288493311217205314),(656,213861857525859),(659,37782953708079925550268453),(662,100616455266367),(668,16980582625),(683,7674606730971398152334),(684,53332488675408),(688,1071984270166769830),(690,1031423831812808851),(709,468430992672546863),(714,4095641094161963606038),(715,37480611406061045989883948),(716,454899300049461268),(717,91813382119446),(721,1639370194458083372),(722,4575283464424686755886),(725,125907236135081),(729,1135037413527748780),(733,1648378493358686254),(737,5132071145749814730407088525484096),(738,131407076245678),(748,77682671420237203461447816),(750,68723436593188),(751,7382507579),(782,1153058410315186401),(784,1139547611432943809),(790,563003834994483255),(796,138555311210682),(799,77380587570814084632092834),(827,1751936540138848260),(828,56631157776446),(829,1769950938648330244),(830,1787965337157812228),(831,77380550686333686760472748),(832,1751958533056086060),(833,1823994134176776196),(834,3318039),(835,1842008532686258180),(836,7748447747163028619411),(837,139104932593728),(838,3350799),(840,869299193835290657),(842,3350805),(845,262470492037476332793191841836),(846,3350807),(847,3219739),(849,3350811),(850,3318049),(851,3350817),(853,3219749),(854,3252517),(855,1491011),(856,3350821),(858,3252519),(859,8560329694976597655721),(861,3350823),(862,1769972931565568044),(863,1040435979809603750),(864,1783483730447679532),(865,14352044320389790793794),(866,1819512527466643500),(867,1842030525603495980),(870,14499618272979467206722),(871,14794766178158820032578),(873,139100503318681),(874,5839020087),(875,3187007),(878,3350847),(879,118760209064086),(881,3252549),(882,3318085),(884,14942340130748496445506),(885,1787978535861379090),(886,14610298737421724516418),(887,1801492083522560018),(888,1837518131762454546),(889,544992186539229222),(890,262472305868950137102397882384),(891,32947139744644019507281964),(892,3318097),(893,544996034964398118),(894,3219805),(895,3318109),(896,3318111),(898,544992186538844167),(899,307041169708493862060008505410),(900,80273342496875),(902,12950091770787864870978),(904,92368775725188),(905,1026900988382969956),(907,864771401797632064),(908,1134987379439861884),(909,80273342496854),(912,269902968788186869195566759980),(916,819735405523927094),(919,1035908187637710950),(920,684627416702812184),(921,1008886589873487968),(923,1040432130780577942),(928,98967322140813),(929,810728206269186100),(934,626467481543275773175718658068),(937,15101206595),(943,15053034108739421585474),(944,140754468692184),(950,14647106653327127003140),(953,1108012515215138985),(955,544994935452770340),(957,563007134804615245),(959,66498889887485050399801476),(961,77379812613877415105822880),(962,2150098844208105591415719610859524),(964,8412530547011919970441),(965,1130530513351917630),(967,1499283),(969,62871226962398830050476096),(971,76471679394125893476884642),(973,17181941941),(974,60480052568151),(976,1117012568181407864),(977,454892702778163205),(979,139104933036201),(985,8560329705973257527465),(991,5192923322692562900758818080989252),(997,32989040254996),(1003,7181320242),(1007,8389156914),(1008,99516809379987),(1014,15053097165180512075842),(1018,7382720599),(1024,76472675419210187302641718),(1028,17282012711237326575327518455906025508),(1030,1035926876180766772),(1031,2535576054278599099717986134999084),(1032,14647138180723541983236),(1034,99517749076101),(1035,47833453633555),(1036,76471679218466258032164888),(1037,824258248953725061),(1038,1026920778719633462),(1040,1116972980930379896),(1042,950367834143244420),(1047,6308732987),(1053,1139514621787897910),(1058,9445872482560639369376),(1062,563000536124137532),(1066,77380587539282838314983444),(1068,468418346409451527),(1070,56631157776466),(1071,463924093772251215),(1072,139105000063164),(1073,139105000063037),(1074,626467786025539745885078233250),(1075,8389378110),(1076,779213455983067284),(1077,6308913214),(1078,108313439240333),(1079,106115020243097),(1080,563003286044123168),(1081,247607957346947703477347958790),(1082,1071984270166614182),(1083,391843406298685460),(1084,1153060606586691772),(1085,17593863946257),(1086,60477300727830),(1087,1013432525396541492),(1088,51682885394454),(1089,9445872506202152960148),(1090,34088551882774),(1091,84122774044758),(1092,1153060609405583580),(1093,9298172429180926763132),(1094,1013428673683046536),(1095,990910679371653273),(1096,1116981226327769152),(1097,972861642084851847),(1098,119308287156320),(1099,54432134520902),(1100,8389509214),(1101,140754200363161),(1102,9076843046387410395302),(1103,8389509182),(1104,141304223498304),(1105,67076518060087),(1106,68725785501751),(1107,8486529217774857560160),(1108,1992356458997280194564),(1109,135802303979668),(1110,56630687506451),(1111,9224412492627606724791),(1112,30240126828564),(1113,9335065917328211648672),(1114,262472003526792244406432153644),(1115,819739254820618292),(1116,1153060608197492924),(1117,140754200232119),(1118,12617949331),(1119,1044961022799282309),(1120,5192923326017256487669831821426711),(1121,9445872513898734166197),(1122,51682885550142),(1123,855784545856987271),(1124,59848580340445931772117127),(1125,468429891147554852),(1126,140754199961769),(1127,14647012062339038109700),(1128,972861642084778119),(1129,139102718148756),(1130,103366375415956),(1131,105015844151461),(1132,97866602414227),(1133,945856537129287827),(1134,12282151059),(1135,8781695141206178586793),(1136,135252682399907),(1137,855784546259771542),(1138,6641553030194527731764),(1139,725163659089330240),(1140,88520954478656),(1141,35737819283488),(1142,1139516821214666912),(1143,6510305342),(1144,76473782525632611971645460),(1145,131407076188334),(1146,9445804950007913652393),(1147,1153027620230996128),(1148,51682885484566),(1149,1153060605781213337),(1150,8389361724),(1151,35737819299878),(1152,972865490711019653),(1153,8265037665812069138574),(1154,13540387581146570522690),(1155,274854729019115366590001463342),(1156,166075409397408088658612079603809931239456),(1157,51681409032214),(1158,391858252256043027),(1159,720660062952030231),(1160,1026919679208005684),(1161,1139514621721690274),(1162,136905708339353),(1163,563017030878896181),(1164,32989040255012),(1165,6752071347458483691607),(1166,100617461989524),(1167,53332153090118),(1168,1126021967399051474),(1169,1324114371378864147),(1170,34088551882790),(1171,130300517498972),(1172,1107986125795016852),(1173,262470492037476332793527459884),(1174,9187302802008508219542),(1175,8389492828),(1176,35737819324454),(1177,140754200354985),(1178,1153027619761176736),(1179,436899747228819481),(1180,13826056326),(1181,53332488675360),(1182,463922444504588313),(1183,436896997308817433),(1184,97311141625888),(1185,77380034150464820049575968),(1186,999903581216882833),(1187,140750441808034),(1188,83015275585544),(1189,67102135280663800927486102),(1190,4501464972829403914284),(1191,1071984268623085677),(1192,83015275585556),(1193,563017029805252677),(1194,1135032458745421929),(1195,103366375415972),(1196,47833453846550),(1197,1992356458997481521156),(1198,16040583290),(1199,67076719501374),(1200,71335183686970743228629160),(1201,125906363785389),(1202,53332488495121),(1203,70126147164337933826703368),(1204,4538191810746502094868),(1205,554002134774620228),(1206,103915996954786),(1207,68725651431484),(1208,103366375415941),(1209,756695457309204614),(1210,99517749108884),(1211,139104933036264),(1212,33539064520742),(1213,92368640614409),(1214,9335097462319832473769),(1215,6308741171),(1216,7121289989798489227409),(1217,391851654649405465),(1218,58337681351875366213795860),(1219,83019436843078),(1220,869299194305052817),(1221,990912327162527892),(1222,1013422079700615318),(1223,1157564204535513140),(1224,30240126844950),(1225,118761349873757),(1226,118761349423125),(1227,108307264618504),(1228,8117513229723180253192),(1229,495453140528414807),(1230,45633423851542),(1231,391851654179504153),(1232,238708374114467845),(1233,7674624745369370738828),(1234,125908847100037),(1235,13826056359),(1236,120960373522453),(1237,990895282853150867),(1238,11275083871),(1239,68725651284021),(1240,68726725271643),(1241,1126035161940942995),(1242,140754200363233),(1243,16711999713),(1244,136904768807137),(1245,4058752127208035762198),(1246,936844940499099784),(1247,140754200477921),(1248,75264709109552351511199879),(1249,495453140528439334),(1250,1107994922022486151),(1251,33551491928950896100589612),(1252,468430992404308006),(1253,76167972019532010070442038),(1254,7969808689242353901701),(1255,1153027620096721056),(1256,9445746394416664912032),(1257,9445746397715938082976),(1258,9076870067985174544455),(1259,12818817118),(1260,9445872502353862099113),(1261,1139536611954204825),(1262,5132021616359666952859180178251796),(1263,8781474434586324025489),(1264,1139516820879065248),(1265,127005875388591),(1266,1157564204669730870),(1267,129757876101316),(1268,56631157776406),(1269,103366240837765),(1270,76472675441738631538278548),(1271,9335174033409303806120),(1272,90713736257556),(1273,56630687973398),(1274,9076843046387410083975),(1275,124807187701924),(1276,108308875313160),(1277,124806717800596),(1278,9445602261084834906272),(1279,1013416031178530978),(1280,67102135271651103980306577),(1281,1031423832416747653),(1282,1108016912255041711),(1283,1107986125795221654),(1284,1040435979809603759),(1285,1040435979809628310),(1286,824249997582819351),(1287,8301827554674377588872),(1288,8117414159882596286597),(1289,95119098388615),(1290,56631627538470),(1291,468430991934390280),(1292,6494006103054195196039),(1293,9445746381770133438626),(1294,9445872500152691007636),(1295,1139516821281816738),(1296,972892978166177925),(1297,106115154362518),(1298,77380587570812985120686244),(1299,125355601207437),(1300,1121500773102297238),(1301,140754200363191),(1302,15089828501747556081668),(1303,77380587377132908953485472),(1304,120960373129285),(1305,66496380783476466768281670),(1306,103366241173637),(1307,68916889132202542184530068),(1308,468427692728123400),(1309,869298093987987519),(1310,499953440211329074),(1311,499952890321297440),(1312,47832917008403),(1313,34088551653395),(1314,45633893752854),(1315,77380587498728999716487330),(1316,1026918033095172228),(1317,10805051408),(1318,139102718148789),(1319,990910679371653253),(1320,981897982156210240),(1321,3691388975),(1322,626466274536057191738836697236),(1323,16912310332),(1324,125358017388685),(1325,8412706204990915911840),(1326,8389484636),(1327,106113677393944),(1328,68725651243067),(1329,8187682863),(1330,1153035865628205165),(1331,37480722203628425615786028),(1332,88859885128367218314625030),(1333,1040457421293019305),(1334,30239858483222),(1335,68725651284027),(1336,391843405828882440),(1337,468430992672219143),(1338,468430992873758767),(1339,1026940575633997924),(1340,468430992672809039),(1341,633901773749043862782241743010),(1342,3837377684772437008389),(1343,486445941273698372),(1344,824258248550875200),(1345,468429892825489444),(1346,37480611536681379444654146),(1347,1026940575633998021),(1348,876638),(1349,6308765755),(1350,68726724976693),(1351,468430992873545735),(1352,67076719501344),(1353,1153060607593193645),(1354,68723839295520),(1355,4612172464368527114300),(1356,468427692862652424),(1357,108312969494662),(1358,468427692124086289),(1359,9297974246605583335548),(1360,120960373522613),(1361,12818792542),(1362,99517749117090),(1363,1783486482179801134),(1364,7382458423),(1365,4095636594409553059846),(1366,35737349513248),(1367,1044962122311065775),(1368,9445602263833748308143),(1369,2150168177918171692144604718940204),(1370,9335115471767049961634),(1371,468429891281420293),(1372,12953510069),(1373,1153027620231151761),(1374,16040018014),(1375,77380587633858430155210914),(1376,1026939476390346884),(1377,53332488609824),(1378,71939646596776409890603142),(1379,109414628261896),(1380,1013429776952729733),(1381,14942340134597927993410),(1382,7121289985950399873177),(1383,53332622442513),(1384,846776247426293908),(1385,106115020128404),(1386,936844940499099788),(1387,125355265302633),(1388,6493974569610130817159),(1389,47830903496711),(1390,103366241173668),(1391,4612154448320548937796),(1392,563007134804754509),(1393,130307430326404),(1394,31435650401713008331137047),(1395,163422896224259102404061036553),(1396,468430991464718404),(1397,8560081976655523119113),(1398,463904850171019311),(1399,463901001544548359),(1400,144296838723706290810476723457673614475268),(1401,468430992672694351),(1402,1324087980348203017),(1403,7084310912915574169664),(1404,292766964148019217),(1405,88255422209552704338296836),(1406,1134991228871409788),(1407,53332622385169),(1408,88859811269309688327757847),(1409,100616454529047),(1410,495453140528382039),(1411,1139547611433017560),(1412,92369245626500),(1413,1139548160517742812),(1414,5192923331458787924176897320837268),(1415,1153060609606852828),(1416,14027382918),(1417,887301495367737478),(1418,74356907723996135383269511),(1419,1067410293070250052),(1420,7969808679346279424133),(1421,7010550965915685666961),(1422,6198795139783477764228),(1423,454892702778204165),(1424,126455112474729),(1425,1049447026616762533),(1426,972865490711117959),(1427,55312193634059060834254911),(1428,6912958551),(1429,1044961022799421613),(1430,17181909223),(1431,129757876101284),(1432,140754200477925),(1433,1121526065091354820),(1434,100616589467780),(1435,91816133959767),(1436,139104933036261),(1437,1153052362329686097),(1438,74357424264358147099312296),(1439,1121527164602982497),(1440,140754200355045),(1441,2150168177918503742550628370685956),(1442,120960776290373),(1443,1035925232349929606),(1444,1153060608667295932),(1445,125906229543045),(1446,57128128270896396512624776),(1447,436899747497435168),(1448,563003285842878496),(1449,9445746396616225054880),(1450,423386199231766547),(1451,549492486692151351),(1452,16040583293),(1453,1040432130579251350),(1454,972870438983245957),(1455,626464157034160845534719443077),(1456,436884899660742676),(1457,562985691106394148),(1458,1013431976714764496),(1459,12148162724),(1460,67074706038837),(1461,9445795942808658911401),(1462,1013430876531761305),(1463,1153060609606779073),(1464,9335065933273747423377),(1465,8301967182757513920662),(1466,1031427680908943508),(1467,981897982155882520),(1468,6510272579),(1469,441397847553171511),(1470,1013416029299212421),(1471,544996034964373574),(1472,423386197889835030),(1473,5839020054),(1474,1013431976446263501),(1475,75323526398020),(1476,1067452079008948356),(1477,140754468831425),(1478,1153060605781155993),(1479,981897982156111924),(1480,56631359102998),(1481,8412706204991989383300),(1482,2150175605558518084890695901233196),(1483,35738154885168),(1484,17593863929873),(1485,9445872482559229968537),(1486,118757994471574),(1487,761192459732680849),(1488,35738154885152),(1489,1139547610023608468),(1490,118761350340756),(1491,562985691710398496),(1492,104465886920839),(1493,35737819299862),(1494,423386197889835033),(1495,981897982156128310),(1496,139104932913368),(1497,9445746397716005126337),(1498,1013428677173084308),(1499,8560050449808729710601),(1500,1139538264443338916),(1501,1153045214564942040),(1502,15033098307),(1503,6308945987),(1504,140754200338648),(1505,9445746396616225063007),(1506,9445746396616225063119),(1507,139104127328388),(1508,563003285574262839),(1509,5192923326320926833658784505430040),(1510,8523220017554390302865),(1511,58337607564899076207812695),(1512,35737819324438),(1513,391848905400557593),(1514,127005875363985),(1515,1040457421158785193),(1516,120960775782547),(1517,9335178524913699397813),(1518,6979870728),(1519,170161456337575601869779096912309474443270),(1520,977389433182896292),(1521,136904701575337),(1522,140754200232105),(1523,923334691372802184),(1524,9445795942808726134960),(1525,9445795942808591663279),(1526,1139536614907412668),(1527,118761350267033),(1528,99517749035161),(1529,104465886920857),(1530,8560329682331811217544),(1531,136904768684215),(1532,1013428675696337044),(1533,563017029805056045),(1534,83020040880215),(1535,563000534513369133),(1536,136904298922153),(1537,1139534415280095428),(1538,1040432131183288470),(1539,136904768413849),(1540,136905707823257),(1541,136901479964825),(1542,1328598175166021636),(1543,74355948493288903081893908),(1544,391858251249393671),(1545,436896996973273110),(1546,140754468945981),(1547,463924093772029977),(1548,138003474841748),(1549,17614096554156082120619024945135108102),(1550,1008890439305035872),(1551,1013428673683030152),(1552,490949539357368390),(1553,121502545199184),(1554,7674633757517434462344),(1555,100617059377302),(1556,14832083004),(1557,945863683820462140),(1558,262470492332655769768214151186),(1559,136905708339393),(1560,7674633757517434527889),(1561,1121523862712123545),(1562,68726859505751),(1563,9076843046387410321542),(1564,106115020128409),(1565,981897982155816976),(1566,1040457420286271650),(1567,609136625549358419928757354633),(1568,53332421533776),(1569,563017029805154349),(1570,124809335308436),(1571,53332622811168),(1572,136903760986136),(1573,139104932520105),(1574,30830043577577798159613956),(1575,262463237744553761983627837444),(1576,17282053276049279438216880597648973828),(1577,2251587654785923644575542805676036),(1578,626465670147101002701392494608),(1579,1071983720276615337),(1580,1134986279256858705),(1581,32038674285319895036256262),(1582,1008926177124515936),(1583,262470492037476332790507159556),(1584,468427693399597124),(1585,56628540252207),(1586,1044931881915957381),(1588,74357719601440902302277839),(1589,1035947774888738918),(1590,32040076413534073967444034),(1591,5839142991),(1592,454899300049502253),(1593,1648378493358686257),(1594,391847256133115929),(1595,32038895686787773938122796),(1596,2109625644049131934423140899274756),(1597,68725987008574),(1598,972865490711117847),(1599,9076870067985376362662),(1600,262474118187664802384907116550),(1601,4612122903329531928601),(1602,74357719596934552553308294),(1603,135802303979653),(1604,972865490711109768),(1605,14647106646730057334788),(1606,87971199107208),(1607,468430991934488644),(1608,1071984270166507591),(1609,423386197419933721),(1610,391843405828792327),(1611,33551602663459632861003820),(1612,609126650398519927660924878935),(1613,4827785482278566801817606686490711),(1614,1107989974220185766),(1615,53332152623121),(1616,9335169517164017418388),(1617,32040297616812779986280454),(1618,423386199232012307),(1619,9335065932173967360145),(1620,119860593524904),(1621,51681207705638),(1622,436896996973273113),(1623,1819512527936544812),(1624,990910675210543237),(1625,463918594536169497),(1626,51683154124870),(1627,139104932790441),(1628,70126220757663846895992982),(1629,1107986125593821337),(1630,88859885128367218314625047),(1631,67623992074276),(1632,135802303979684),(1633,2028404388097684947838993942331398),(1634,14905446628856040955950),(1635,144296838723706290810587421937615168020501),(1636,8412539539365485903972),(1637,563000534983155748),(1638,47834259185671),(1639,626467483461813756522984013878),(1640,468430992873914404),(1641,1153045214564942032),(1642,9076622340864987152546),(1643,74357498235990273802297510),(1644,17614096554156082120668584884350394414),(1645,562985691710447648),(1646,9445872497403912110242),(1647,6494042131851214160008),(1648,1008890439170834528),(1649,102266461036706),(1650,76472675441733133845823633),(1651,1031427681043259561),(1652,105015642783906),(1653,88859885128368867582066694),(1654,9335065917328345866402),(1655,1139503074969567284),(1656,815235105438089240),(1657,1040432130579153043),(1658,1153060607593136290),(1659,1040432131384615062),(1660,1324114369768120326),(1661,1040435979809603753),(1662,58337386136381010359820311),(1663,104465886945415),(1664,609138438975003871658716266665),(1665,77380587498734498214191266),(1666,1040432131384664214),(1667,1008906931979452512),(1668,6752192961143177773080),(1669,292766964148117536),(1670,468425493705179204),(1671,824253300950188185),(1672,76471605571119701638324386),(1673,1648378493358686271),(1674,8744801653059497803942),(1675,490925348289396781),(1676,110621213959702601924067388),(1677,9335065933273747808416),(1678,123708011634850),(1679,1013416031312748704),(1680,141302344679488),(1681,67074571862063),(1682,824251651481321574),(1683,58829375463477),(1684,100616253898804),(1685,1116993323036344440),(1686,9187519004478375534743),(1687,1107986125593895078),(1688,274855635860936928313903366196),(1689,136904298651817),(1690,1121492525825441925),(1691,563009331411722260),(1692,75264155491024371621052566),(1693,1116971880478351369),(1694,1116976830361927800),(1695,1117016417612955768),(1696,1139534415548506272),(1697,9445795929614452129967),(1698,9150337241971252297848),(1699,490949539155984452),(1700,1139548160047980764),(1701,1139536614974103716),(1702,84122774044726),(1703,122602459422802),(1704,9297920205609078169724),(1705,815247201072857241),(1706,74357498236005665353973822),(1707,102266125434927),(1708,1139536614974202025),(1709,99517480640660),(1710,1002799137054100239357063610372),(1711,1026919682631049351),(1712,52894268041190080233127940),(1713,35735805804561),(1714,1139537714687156393),(1715,1139541010806202530),(1716,609136625549358421578226147490),(1717,13745371906055),(1718,47830433693703),(1719,1044962118283944007),(1720,9187518980837935956118),(1721,76169041809058655195537433),(1722,1580799754298769412),(1723,562985691240636436),(1724,1112516666678870180),(1725,1135007721545826428),(1726,1121531562515169449),(1727,869291495843684413),(1728,9150598490336890814584),(1729,16040648841),(1730,1040432131183337622),(1731,9445746396616225038496),(1732,1153058409173934249),(1733,990912325283381388),(1734,1153058410315161769),(1735,77380550659309887489966255),(1736,9445602257236074447001),(1737,127555161366691),(1738,17614360195764928077432756408097587204),(1739,53332622712849),(1740,1157564209099112512),(1741,88255274473445787856699396),(1742,262463238002884740209226858500),(1743,37480611406061045989883941),(1744,37480611406062145702838309),(1745,35735805788177),(1746,139103590228131),(1747,77380587516749994960035936),(1748,468427692728418312),(1749,13826056335),(1750,9076622340864584360083),(1751,76472970675221550867980420),(1752,9335119953376310501508),(1753,77380587552778792448893081),(1754,76473081355682694657548450),(1755,135252883726499),(1756,1130507972356915350),(1757,5192923330552204266951963582062754),(1758,9445872507302469673133),(1759,626467786099349260520025153698),(1760,999919526551486614),(1761,71335183677961894102442152),(1762,1044962114592628775),(1763,302088502893881115386365616172),(1764,626473529050426283464194359458),(1765,626467786099349243477192015896),(1766,8744603462786767601812),(1767,2150098845719558045365482201071620),(1768,5192923327529889708908190853595304),(1769,2150158270771006118239079124811820),(1770,65287897906426778783719557),(1771,77380403053827703516528760),(1772,9334867748498441519252),(1773,125355600846953),(1774,70126220370307544059985975),(1775,9445872500154771898528),(1776,70126220370307544060010551),(1777,124807321936022),(1778,100066832949311),(1779,126459139006569),(1780,70126220757660543729983570),(1781,1139537714687516841),(1782,124807321936025),(1783,1035926878462746676),(1784,1035927977974374454),(1785,1035953269560516713),(1786,1026904286045216792),(1787,1153060608063275196),(1788,247607957531442167461877792774),(1789,141304224088184),(1790,5192923330552204266954714508615842),(1791,29139474219027),(1792,36876001070938071840948256),(1793,2150185501824687082370019671310342),(1794,423386199231766535),(1795,14905446628855973773344),(1796,1139547611433074913),(1797,76473081517835373604405416),(1798,139103053660328),(1799,16980312211),(1800,9445777927860393476271),(1801,990910678431998085),(1802,2150175606767665287957705822248969),(1803,262472608248006008347109302281),(1804,262472608248006008347109302292),(1805,436900846740561952),(1806,633901772789642017668414570641),(1807,77380587498735597859913888),(1808,135252212474006),(1809,1153060607928795309),(1810,141304224088128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3446086690f6d 0x1cda460c1250f5a 0x57a633c6151c42 0x388a713c08501de) (w 0x1dd439b83550cd2 0x59456480ac8e6f 0x3bc0328157028a 0x3d459a8127010a)) (q (w 0x5d426987390e6e 0x5cc3a687af0f6e 0x5ba0b2c7ad1182 0x2c239bc4f70136) (w 0x230604d816f0882 0x193c12681f71b71 0x1d343db424d8726 0x9340d98db88e9b))) (q (q (w 0x6cc180424d8c9e 0x185412689dd036a 0x25ea126c0f506de 0x1dd433684d3051e) (w 0x934093836f069a 0x65433684d30f56 0xe5a0b2c1650e9a 0x1eb2126c3911a06)) (q (w 0x34e20b2c75702ca 0xa3e0f885451a4a 0x83c632825303b5 0x9c613882368723) (w 0xe2a3a6c5b505e5 0x26821c5c1f10c2a 0x23c6ab4ac980da 0x5640af8cc50286)))) (q (q (q (w 0x340e01080ef0d06 0xda43268253041d 0x301417b86070712 0x24ca1c4ca2f03e2) (w 0xd8466c4c058cce 0x11bc43582d11522 0x2a2c62385f70bde 0xe2a66cc4eb1bd2)) (q (w 0x34966dd8df7002e 0xe14095828115d5 0x37a41cf8cd895d7 0x7c40bc84eb1512) (w 0x27c64f88aea873f 0x189c6dc895d0abd 0x32e42d786510c06 0x2d7c3a34cd98c2a))) (q (q (w 0x49c077817500ca 0x336407a8d07024a 0xe7c3c881f109be 0xd041528bcc873f) (w 0x5e40ba87910e8e 0xc8416a81b915d6 0x24221cfc1f1073e 0x311c6f485ef08de)) (q (w 0x1f243e7817909d6 0x7c42a2839f0faa 0x148c0e788be873f 0xe7e1cf81649213) (w 0x16d42b088751931 0x17bc435865b06b2 0x2bae30a84eb1bd2 0xe7c3fc8b5f83e2))))) (q (q (q (q (w 0x134c692439f82ca 0xc843348bcd8c2a 0x2afa4f8c1f113e2 0x84461f8603036e) (w 0x36141ac837f0502 0x2afe0f886150602 0x84428b85cf0ac1 0x125403284e3077a)) (q (w 0x173e2fb81271102 0x6e42e780f5157d 0xc8416882d50552 0x2afe0f884d9179a) (w 0x1ece1d483a50f65 0x1ecc67481c717e9 0x2afa5e6c117022a 0x27c64f881730cd2))) (q (q (w 0x1de430a86691bf9 0x36f24f8c9f109a6 0x185465c830112ba 0x4940b985ce92bb) (w 0x17c40dc895d01ea 0xc8416882d50552 0x7c430a86691b76 0x27c43e384d30f02)) (q (w 0x380a1cfc39f02ca 0xdec70145cf998a 0x15f40b2495d86c2 0x18bc258439f873e) (w 0x232a4f8c4ef08de 0x2afe0df87a30762 0xe225fac4190775 0x5cc09280f513ba)))) (q (q (q (w 0x1f3a1c4c66b145e 0x33b40f8838915d6 0x18541cf8db70afa 0xc84126438982ca) (w 0x13d410d8bae873f 0x64c62a8d41054a 0x27762698da30e7a 0x277261fc0270a5d)) (q (w 0x385a4eec7dd0afa 0x4ac3f586af09d6 0x1f744ee87e502f2 0x17a24eec1650712) (w 0x2dc423484e30e9a 0x5cc037873d0546 0x19b42be8125024e 0x20ec327474d89a6))) (q (q (w 0x350410d8baf0c66 0x134c3a68cfd0546 0xde42be84fb0cda 0x2e2c6b38e1e8e9b) (w 0x1df40b9866b09be 0x1d343f284eb1c32 0xe2435787eb13ba 0x1a7c09f438982ca)) (q (w 0x36ea09fc493095e 0x1d54334857d1b96 0xe24269875b0c2a 0x15f4575474d82ca) (w 0xab416849dd83e2 0x1d944ee875a98ab 0x5961c481650e9a 0xd642b3860b0d7d)))))) (q (q (q (q (q (w 0xbcc43583bd0b6a 0xe2630a8493092e 0x21ac2da89d50921 0x3254640474d8cc2) (w 0x1f2c1b283630ffe 0xbb41778bd114e2 0x275607f82ab1162 0x21f42da8c911305)) (q (w 0x166e07f859b01fe 0x32561af8c818afa 0x5942a289d50f8e 0x2f409f86b293ab) (w 0xc1462681e708e2 0x1f2c131806700da 0xaac63a82ef14e2 0x2f607f82e50d5e))) (q (q (w 0x134c33687791c39 0x32662388c4c827f 0x1f3c275830f0926 0x32041ac8365027e) (w 0x1b403781730e76 0x1abc538812500ce 0x2f44ea80ff05ca 0xbca09fc54502ca)) (q (w 0x24fc18789d59b8a 0x33f606e87429903 0x151409f80bd0f55 0x3744d5413f82ca) (w 0x124c1b28c989357 0xb943578bad061e 0x342c16a4c9981fe 0x3fc6404d0b8652)))) (q (q (q (w 0x102434d4c8189d6 0x13bc278826716ee 0x1e2c451865d079a 0xb9435786270c66) (w 0xf360ee835f0ed6 0xf343c5c6690c9d 0x40c0808d030e62 0x6244d58bd11262)) (q (w 0x1dac3aa82e50d5e 0x137c19483230642 0x21ac2be8de0879b 0x1d743b2835f09d6) (w 0x1d743e583cd0eae 0xf3609f875902ca 0x1d543e58a5f073d 0x13ec33684d30eb2))) (q (q (w 0xe7e1e6813f02ca 0x14d42da897d1a01 0xfc23f865b15c6 0x17ec30286270c6a) (w 0x194e32786531bee 0x113c2de857d11e9 0x133426d850516ee 0x13ac25086530972)) (q (w 0xc841e687570eca 0x4fc3ac839f0f96 0x21ac6ee416582ca 0x13c24b439f89d6) (w 0x23d608182ef0ca7 0x5961e6866b02c9 0x2d4c28d841b16ed 0x134c27d8a5f1bbe))))) (q (q (q (q (w 0x2f4458089309a03 0xf3460287569603 0x33d209fc13f02ca 0x35520b2c1b303da) (w 0xf362fd86030c4e 0x172410880570ac1 0x15f428b8d1b0bb6 0x5c671821a8b93)) (q (w 0x12142de8939150e 0x18d4319855f0ac6 0x134c2fd86030c0a 0x357c49c4d258afa) (w 0x145c68a8d1b0b92 0x6449c45c98afa 0xed42b1855f088e 0x18d4319848500b2))) (q (q (w 0x15e429185fb0c0a 0x17a408b8b1080b3 0xd5414685bf1972 0x15f46dd8a7b19ea) (w 0x111e26f81f10c2a 0x326a53dc7e50f22 0x180c3038627157a 0x2eba551c6271546)) (q (w 0x172427a8407088e 0x193c1aa81891a82 0x134c692864b0b5a 0x32c26981651bd6) (w 0x2dc2223ca7b027e 0x2a1c2424a7b8326 0x1eb255ec6050c66 0x192c2e987751b7e)))) (q (q (q (w 0x350428b8abd0c9e 0x382c269818909ae 0x32c2718b1189a6 0x3d41c44baf827e) (w 0x1eb41a08c6703ee 0xe8a64dc3550eea 0xed42038019003a 0x326c2704d158772)) (q (w 0xe9c2424c9b9952 0x6400a8a87003a 0x13d464d4a87880e 0x4fc0658b1109ee) (w 0x326e0fb8cf49623 0x350430581171909 0x18540c489e318ce 0x32162df81f7044e))) (q (q (w 0x111c3db8baf1621 0x169c1468390888f 0x137c31f8cf502ca 0x15f45af857d0efa) (w 0xd546334165888e 0x2a8c1c4864f01ea 0x2a8e0d98c9a86ab 0xd52588c1790701)) (q (w 0x137c3d684eb1546 0x1eca0b2c44702ca 0x47c5c14355822a 0x10d4553444797ba) (w 0x204624b82f31022 0xe2c1a0811719b1 0x12844698609113a 0x7c42be84df0c2a))))))) (q (q (q (q (q (q (w 0x19a44f287b70f22 0x27960b2813f0196 0x157c1a085c70ca1 0x2a9e3028609113a) (w 0x2a9c39e8185199d 0x12844698aff0bfe 0x137c3be857d09f6 0x2a9e27580cb13ba)) (q (w 0x1fd4477836118a5 0x2d0e2288b4308de 0xbec623835904ed 0x124c07a811d145a) (w 0x234c306846d123e 0x33c06584a1177e 0x1eb430a84eb09f6 0x13ac5a14277954e))) (q (q (w 0x59413b89e4954f 0x6841264165827e 0x27960c48d1a84ef 0xeca5a1c12307c9) (w 0x321467a4b838dc2 0x1f143bc8baf89a6 0x27743d54c6782ca 0x1f3c64dc7c5190b)) (q (w 0x263a633c16518ce 0x5960b28c671936 0xbcc249826b10d5 0x11dc49048119022) (w 0x17224c7c4df0c66 0x33d431f84e3044e 0x228424b8deb0312 0x3134640804f0ff2)))) (q (q (q (w 0x1abc07f85450afa 0x137c0ee878105ca 0x13846a08abc8b93 0xd942e487ae89c3) (w 0x3fc63a8bd105de 0x172606780cd0556 0x17243e38c950f55 0x26622e4c165027e)) (q (w 0x19b426c8517089e 0x125c0b984e31942 0x11c027846d0252 0xb943578c4d1822) (w 0xd9415580ff05de 0x33406780cb18ea 0xd3433682769333 0x17242a2899884ef))) (q (q (w 0x326255ec13f02ca 0x194e07f830f0ca6 0x37ac32781ed1a49 0x134c335834d19ea) (w 0x32c2be8c810f9e 0x172455e87ab0ef2 0x14220b2c13f02ca 0x13ac5448a39154e)) (q (w 0x59603881648b93 0x35724a1c3211285 0xc846628e271356 0x2ec2553c1851072) (w 0x12842434abd8932 0xec01b80ac9823 0x13bc237849298cf 0x1b0435a8b00992b))))) (q (q (q (q (w 0x5943aa8bae9603 0x1a3c0684baf8cd2 0x1382347c0050cee 0xc8460a818917da) (w 0x404347802b059e 0x1d6c1558bd10206 0x134c09f80cb175e 0x138633481650eb2)) (q (w 0xd2c2ed836b0729 0x2ddc319864f0c96 0x19a43aa851708c6 0x176e26981951a82) (w 0x287c14e85bf0bcd 0x16b45858b490c6a 0x176c27a850d16ee 0x1d740ca8d011a82))) (q (q (w 0x594269875509c2 0x13860b287650cd2 0x1436347802b059d 0x33922edc4711949) (w 0x27743ab464b830a 0x2f1c4304baf82ca 0x121c30282cf0642 0x137c46980210056)) (q (w 0x13ec25080cb0d1e 0xaac27588f50bb6 0x4fc2708baf0eb6 0x2d7a09fc1650eb2) (w 0x138655e87650afe 0x1a3c4ad84710925 0x4fc2708756975f 0x35bc48f44e182ca)))) (q (q (q (w 0x23fc435866103ba 0x1d745e3c35f09d6 0x2af43b2857f180a 0x13843ab875b0556) (w 0x4fe09f81650eb2 0x2b2270c10d19e5 0x189c4784abd812e 0x32a2478c65f12fe)) (q (w 0xe8c6014bed88c6 0x5400e8407074e 0x2d4c3b084630032 0x19a424d84d30a36) (w 0x4fc60ac18f180b 0x4445ad87b69933 0x24a64dc13f0f22 0x9446d842298452))) (q (q (w 0x1dc1e6821110c2 0x1ccc3db857d19c6 0x26ac0af8d030286 0x1419084df02b2) (w 0x3943c888390236 0x40c1af8a41027e 0x1f9449881dd17a2 0x14343e542519936)) (q (w 0x60c12843cd8556 0x2f445208103079a 0x1f9409f811b06be 0x2e6c3db42519936) (w 0x4fc12888a10ff2 0x1f3a128cc990f22 0xe7a128c2511932 0x11dc23f450d86be)))))) (q (q (q (q (q (w 0x113c6474c99899a 0x169c2ba8960991f 0x137c0c3824c92c3 0x17fc30682f8849b) (w 0x9361a6824c9937 0x5ba650c4590e95 0x2644608169096a 0x23060e282da896b)) (q (w 0x10ec1c7836b0c0e 0x18821c7c3470546 0x17dc42e443b893a 0x32963ba829c8c43) (w 0x32941ca877506d5 0xe5a652c34b0676 0x634652864d0baa 0x127421d86250bf6))) (q (q (w 0x175659b82f88877 0x83c6328daf0c99 0x137c5b743918722 0x10f423d853a8c9b) (w 0x127465b4b6f8b4e 0x27643198d14994b 0x18cc58749d9961e 0x2ccc2de847b1a2a)) (q (w 0x11ee5d885a7167e 0x11fa599cd6d0f09 0x32c42a4bb18c0a 0x112c2f34855890a) (w 0x121266cc45d1a36 0x350a0ebc54103ae 0xcee19d8a1f053a 0x18141a38a310f7d)))) (q (q (q (w 0x287c66e47bf9186 0x287e3c8824c9187 0x276426684db18b9 0x338c5f58236899b) (w 0x169c301863512fa 0x2afc59944db8b06 0x2112518c2d5037a 0x211663a8359032a)) (q (w 0x2cce6db85fb0c99 0x6c40da834705b5 0x220c2d68a8697d7 0x13d44904cdd8ec2) (w 0x33ce269863308ee 0x134c24d80eb19b9 0x16d43ce87fc99bb 0x338c10d85e70afa))) (q (q (w 0x16b42318b0b0c6a 0x1e042698cf314a2 0x13dc4f24a518ff6 0x29640ab49e589a6) (w 0x136c4ec4a59890a 0x27663028c0289b7 0x38225e2c45d1789 0x2c345d14c038bf6)) (q (w 0x2762586c49909a6 0x134c5a4864f0a6a 0x101e20383a68a6b 0x134c32785351805) (w 0x13dc28c45358932 0x2a4c52349d988ba 0x1e9c2fd8390948f 0x8521c8c5870546))))) (q (q (q (q (w 0xd8c3624ba3854a 0x34063cd87aa9807 0x27a442e82e910d5 0x1edc4d68d259392) (w 0x9343d74d398ad6 0x99c64b4d438eea 0x21ac330891f086a 0x2a241af89311516)) (q (w 0xaac69c8c7109d6 0x35566388c5a9a73 0x16e45478d578bee 0x28543ce89e910ba) (w 0x2a3e5458a890ad6 0x240c2b34d5d89d6 0x33d404e85bf06ea 0x137c55180e514aa))) (q (q (w 0x4fc30a81110306 0xb143ba87bb0f5a 0x1edc6a18d391aba 0x1dda2b3cd010f72) (w 0xe1470185a50596 0x15a4647833a8597 0x37443dd83ab1a2a 0xd2c1a3896103ae)) (q (w 0x22e430186050c66 0x75e3ba85a7161e 0x159c2d38b8b0f5d 0x3d40ee8db88677) (w 0x27a44e483590f5a 0x26b43dd865f1146 0xb144b08b210c4e 0x12121a5c8b9161e)))) (q (q (q (w 0x340216cca2505b2 0x159c19d84df0696 0xd2e14982368677 0x1a3a19dc33b0f6d) (w 0x44451145678bb6 0x28960fd86be9447 0x121252acbb10c9d 0x3c09f4aa381d6)) (q (w 0x13ec712833a9763 0x6f44658c70991f 0x2a3c465c3d5129a 0x18bc48f88a319de) (w 0x142410f870708de 0x1ec431d8c470a0e 0x2c72680c9ad0f7a 0x44446e84b500f2))) (q (q (w 0x2e5c1bf87ad06b2 0x6423080b080f3 0x514388808d00e6 0x564161815f1356) (w 0x13434742c381ca 0xb3c48f80b7037e 0x25fc47c886b11e2 0xd4c03c87ab06fa)) (q (w 0xa4c16183210c92 0x5ec39c864b0132 0x26b426f877502e6 0x39408d84fb0676) (w 0x19242b88d008c93 0x2532324cc8f0f72 0x11bc317832910ba 0x2c761ea853291e3)))))))) (q (q (q (q (q (q (q (w 0x23c419a8243048e 0x142410f8a8b0f7a 0x247c477836102f2 0x23c63ab87b908de) (w 0x1ec470180cf18a5 0x314e3ab80f90f7a 0x3c417181b91639 0x169462987ab06a6)) (q (w 0x1fd454588f1070a 0x247c02688ef06c2 0x87c383846f0926 0x1ef40bc8c470a12) (w 0x18ec3d88c8f126e 0x19243ab87b9135a 0x296210fc7b90ae2 0x386a2d2c477028a))) (q (q (w 0x2141dd464989d6 0xfec2da85e491e3 0x15d429189611b86 0x344c32d4a598b4e) (w 0x314e2f7886b163b 0xf82680c6e90e56 0x21741e1846d168a 0x17cc65e8496968b)) (q (w 0x33ba689c85d0786 0x1eec4518a59058a 0x1c1c23784a910ba 0x1410f863b08a2) (w 0x12e45448c470236 0x14242278c8f0a0e 0x7ec2b04a59935a 0x217438887bb0aea)))) (q (q (q (w 0x237427d84a1134a 0x12442da80f5077a 0x1eb423787f50926 0x1d5c3248cad0e0e) (w 0x87c30b863b0f7a 0x296425c8bbf191e 0x26b42848507188e 0xdf433c87ba91bb)) (q (w 0xc841a9807912c2 0x87c27d82930586 0x394325809902e6 0x5ec39c877509be) (w 0x12d203ccc8f11ba 0x1e43ab421f8526 0x1e664788dd02f2 0x311c38383d91969))) (q (q (w 0xb0e32485070a12 0x2e6a03cc9ad00f1 0x277442048dd8cd6 0x19ac5c649618fce) (w 0x30c46724a5980f2 0x228c3c0873f01ca 0x18ec0c18a850c5e 0x116425c811b000a)) (q (w 0x2a2452c8b8d80f2 0x113c62385071c36 0x2842354c318a12 0x16b413f85e90132) (w 0x18fc14681ed0b7e 0xe7c1ac84df19ea 0x13ec3c087fd0afa 0x2c02050cd2500f2))))) (q (q (q (q (w 0xd7c194866104ce 0x2a2454583cd1262 0x26ac0478716879b 0x7b41a089ed02be) (w 0x11ae26f878103e6 0x113c2e58c911465 0x16fc1a083fa8b97 0x34021fdc5b50b8e)) (q (w 0x114c22889ed88de 0x15841de8a330922 0x137c072846b07f6 0x1e043fe80a10afa) (w 0xaac69288f5079a 0x296408d800500f2 0x30c40b98a890bb6 0xfee00787c68143))) (q (q (w 0x99c42e8c6f1555 0x32ac330886b0206 0x2841fd835f1216 0x1a1408240a194b2) (w 0x27a402584710d72 0xfee4e4885d1a26 0x11bc35986fd0985 0x2832235c85d1a26)) (q (w 0x272442e89e903ba 0x130e3ee89dd0ffa 0x18bc4b088cb0921 0x311c383846b08de) (w 0x2a2470d85090a0e 0x1ad411a86ec8dfb 0x217468985ef08de 0x29f44ad48cb9512)))) (q (q (q (w 0x31c42cc81bd0bea 0x124c248894d009a 0x25aa4adc46f0c5e 0x25742cc865f14ce) (w 0x1341ea8105016e 0x1c9462984930922 0x2a1436686990a0a 0x2a24002895b0d9e)) (q (w 0x11c402288a887ab 0x31bc24b83e30762 0xf5422883bf18c2 0x1437e88cb12c2) (w 0x6f42f6894c87ab 0xf0c4b08a830a56 0x141420a841107ba 0x130c1ea83e708a6))) (q (q (w 0x22dc5cf43d58236 0x277465043e78e7a 0x124c07a8b9f07ce 0x232c072870708de) (w 0x14242838c4708b2 0x2a2408d80051c36 0xf9c4ee874a8a57 0x8440843e7973e)) (q (w 0x141f380f51a9a 0x5ec07283fb0236 0x18ec1ea84c30a56 0x28452c811b00f2) (w 0xf9e072864a87ab 0x2daa1fdc801173d 0x30f43e9452b8cd6 0x25042f245998f8a)))))) (q (q (q (q (q (w 0x1fd44a685b50652 0x2a2454284a90986 0x1144235852b0b32 0x14242838c47089e) (w 0x160c08d80050c76 0x11ae6d289db0b4e 0x2846d288dd0985 0x28ca254c07907aa)) (q (w 0x130e1e188cb08a6 0x18fc0f685cb1849 0x1cf43f4807f0c96 0x1d2a2ccc0e509be) (w 0x166461e83fb87f6 0x1426f80e50986 0x36942d385830236 0x11ac0b984a902f6))) (q (q (w 0x28605083d500f2 0x1584145827b0969 0x333c03f864b1002 0x1df43f4873d0af2) (w 0xf3c3fd43d581ca 0x8ae080822a88d7 0xf8c1ee80270765 0x28627580a08953)) (q (w 0xf9e3be83e70e79 0x130e25486e309c9 0x166666680471339 0x8c434784711219) (w 0x33434345cb8786 0xb46d4463f819e 0x1b43598a710d9a 0xf0c1df8c4d03ce)))) (q (q (q (w 0x1bf602782e50d5e 0x1d621c7c66b071d 0x34943b44707801e 0x28427582c5027e) (w 0x1bf2454c0a10e0e 0x125c249826308de 0x2eb4544830f0bb6 0x1bf627588a901fe)) (q (w 0x1da4454cc471195 0x1445bc2c5027e 0x243605086fd09d6 0x1cc40f78bfd05ed) (w 0x1e5c13e80df0ed2 0x1d543ac88191b6a 0x1d6c03c875d09d6 0x27823cbc0a10dfa))) (q (q (w 0x1d743cb890d02e6 0x1bf4050875b0eaa 0x1437e88b68f2f 0x37c39848198142) (w 0xbdc47181ef1bb2 0x342245bc27d0eaa 0x22de13e88b719fe 0x13ac05088190e0d)) (q (w 0xb3c0158bae8e0f 0xf2c40cc37b05a2 0x2436440849711f2 0x17cc4358a731031) (w 0x1da442e890d0bee 0x1c1c37e813f0eb2 0x3c27580a10f2e 0x2efc37e88ca8e0f))))) (q (q (q (q (w 0x38544a44797988e 0x19ac461836d11c6 0x1ff43cc88131096 0x311c37e87e900f2) (w 0x1c1c28384b90a12 0xdb63cb80a1027e 0x20664d081bf187d 0x4ac4d080cd0b91)) (q (w 0x311c2848bbf1c2a 0xdb43cb884b0fa6 0xdb6050813f0e0e 0xdb22e4cdd305a1) (w 0xe321b6c00f09d6 0xa843948a1306d6 0x1cf426f8e271356 0x1e43be87dd1076))) (q (q (w 0x5dc0bc81730dfa 0x23b2150c70706da 0x2d1237ec173069a 0x16d425082f30242) (w 0x1e5e15281e913be 0x1e4c50985d71569 0x3bc06e871715ee 0xa943cb8ce519ea)) (q (w 0x1bf43c0873f09be 0x28403c84fb0c2e 0xdb40bb817902e6 0x26022ebc2a10e0e) (w 0x175c3fe874b069a 0x28403c813f09d6 0xdb40bb817902e6 0x28600782a10e0e)))) (q (q (q (w 0x4fc3b442a18ade 0xa8c3358db286db 0x1e41b680a10ad2 0x15c43fd45d78542) (w 0x386c3ff8b8c8dfb 0x14242278c470a0e 0xdb42eb87dd09d6 0x266405e45d78542)) (q (w 0xa843f487d30e0f 0x175c08d81650c2e 0x1e5c15087fc8f2f 0x175e2eb811b02ca) (w 0x107620e84190a75 0x2842b482ab178d 0x175c0508de7103a 0x14241ec88c48f2f))) (q (q (w 0x20ee3f484eb06be 0xc8426f805910c1 0xaac45882cf0196 0x2842b4852312fa) (w 0x27b4248405980f2 0x19242848c4707b2 0x6e402c87eb09d6 0x1e5c2d3883b165e)) (q (w 0xa842eb86af0142 0x1f1428687d280b3 0x175c050856900b2 0x11ac3b340598542) (w 0x1d741a389f687b3 0xf644ed81cd1ab2 0x1e41ecc4fb0ae2 0xe3a235c0590142))))))) (q (q (q (q (q (q (w 0x32022ebc7fd0f32 0x1e42eb80a10ad2 0x1df41c787dc8baf 0x1e423585d7071f) (w 0x1432235c2a100b2 0x20ec286c0a10ad2 0x175e23582a10142 0x175c3ad89db1039)) (q (w 0x175e02c80a100f2 0x1fa42b88d650fcd 0xa8423585d7195a 0x16602c80a100f2) (w 0x11ae3fe856b0ff5 0x2e2a2ebcde70141 0x169c2b787fd0cd6 0x1bf22ebc0a10bae))) (q (q (w 0x175c09f80a114b2 0x19ac5e583968f2f 0x218c16743978546 0xe5c3e385c30556) (w 0x25f429d81b9076a 0x14942d38523165e 0xf640b985690f2e 0x175c03c80a100b2)) (q (w 0x1df446e87dc872f 0x1e41ec813f072e 0xe3a1cbc5d70142 0xe5c08d81651902) (w 0x2842b480790bae 0x23d42ed83cc82cb 0x15bc3e982ab09d6 0x594050805902f2)))) (q (q (q (w 0xa844ed8768871f 0x1e46f38df1071e 0x1640b281790142 0xef4435891e8543) (w 0x12d41ea84eb06b2 0x1fc15283e7103a 0x143439e84df1002 0x28403c84fb027e)) (q (w 0x1640b2817b02e6 0x16600782a10a8a 0x1ecc63282a30df9 0x7c42b48b5b0226) (w 0xd520b2cad709c2 0x9f45408cf7022e 0x15a431d8165027e 0x1e402c85d70142))) (q (q (w 0x5946d28c3c82cb 0x59602c80790bae 0x33a44718cff1991 0xb0a150ca93148e) (w 0x5ec1fd42c389d6 0x212c26f80e50586 0xb94050863b0ade 0x1402c807902ca)) (q (w 0x2de416143558236 0x1da2161c4eb1512 0xb0c0bc838f8ade 0x594050863b06aa) (w 0x2842b48b5e82cb 0x16603c805902ca 0x230c14882271435 0x164450833b09a6))))) (q (q (q (q (w 0x2f4c3d640798f5e 0x1edc3d58c150eae 0x1643db40a180b2 0x28740b9894282cb) (w 0x3ac602845d0b82 0x260a161c66919ba 0x1eb419dc3c306be 0x59416187570f76)) (q (w 0x134c3348a470142 0x1dd403c80a102ca 0x1eba03cc6170b12 0x19a403c84d303ae) (w 0x21545c740a182ca 0x336428b8d1508c6 0x2e5c451828109c6 0xc841af838102e6))) (q (q (w 0x18cc31386691692 0x134c2d38b0b0c0a 0x2840b280790f5a 0xa040b98cd883af) (w 0x19a41af8b970702 0x75c16c8d150f5a 0xc8430286330142 0x134c3348b491616)) (q (w 0x1e603c85a702ca 0x5943ba8d1d0f5d 0x346c54340a180f2 0x138c4c7818909ae) (w 0xc845188a8f0196 0x1ef43d8866909a6 0x1e7450a82670f56 0x181c66a41d78f72)))) (q (q (q (w 0x2d2432785af0bf6 0x1ee450a81dd03ae 0xb943ba87bb0eae 0x28460a866909a6) (w 0x1e6590816500f2 0x350403781930e71 0x21541d58d1507c2 0x1eec3ab87ab0786)) (q (w 0x352431986050cd2 0x59460a807909a6 0x19a43cd40799642 0x1e60b280790143) (w 0x145a0b2c1950f5d 0x28b437341d78326 0x1fe44508da68587 0x1e402c876500b2))) (q (q (w 0x22844f28a5085b3 0x1d5414a435580b2 0xb6403c8c150eba 0x228450f87f8872f) (w 0x21121eac059079b 0x2ccc3be43d98546 0x1de21ecc3d9052a 0x1e41ec829517d6)) (q (w 0x16445083d5072e 0xf541aa8078872f 0x19644f44355872e 0x122c2fc43978f3a) (w 0x147c3ce86790caa 0xd7c5e882ab07ab 0xf9e52289f287b3 0x28541f382e707a9)))))) (q (q (q (q (q (w 0x103c53342e786be 0x4f21eaca7f07ba 0xab40f28311000e 0x271c35c8cc50d46) (w 0xf541d686e907e6 0x8e433c84ef0caa 0x7745f98d0f06b2 0x1e7450a82670b6e)) (q (w 0x1f943c888390786 0x16441a82e70c76 0x3ac6138dd8800f 0x1f9408880070f9e) (w 0x16441a879105ce 0x1402c88a70eca 0x3054003c07906aa 0xf661ec876685cf))) (q (q (w 0xb9c1ec80a10eb1 0xe5a173c355000e 0xf6628f83c3197a 0x1c1442e8d570eb1) (w 0xd6c1cb8659116e 0x28543ad876b06b2 0x118c5bb43fb8b72 0x6243348d410a2e)) (q (w 0x1e72270c4d3131e 0x138c27043fb87f6 0x30543b383fb0cf2 0xb9c003835500f2) (w 0x2d14036867a800f 0xf6432c87050d66 0x1284456879d072e 0xb9e405811b0c2e)))) (q (q (q (w 0x196c1e585f11aa9 0xd841ad89c306e2 0x12443828d5687f7 0x3762270c54d092e) (w 0x341c39988e301be 0x14363c8827d19fe 0x16426f833b05cd 0x1c146068cbc85cf)) (q (w 0x8401f846d13e6 0x33a201fc3c30a3e 0xeac18083d50472 0x120424385ff0c1a) (w 0x2afc553874687ab 0xf540658da31462 0x13bc0ee803f1a0e 0x19e450a85b90b6e))) (q (q (w 0x12841e188ad0f3a 0x20e4405811b0c2e 0xfe19d87e50f22 0x31c438280f9189d) (w 0x2a2c4bf88f90b72 0xf564bf8b1f0cc2 0xb9c02c863b007d 0x14341ba8d10807f)) (q (w 0x137c01f42e78f22 0xcec3f282e70f9e 0x367201fc059106a 0x124c440847118e2) (w 0x1ddc20982ca85cf 0x173c0de811d0a5e 0x1a0c2fc8caf198a 0xf2c17380f9091a))))) (q (q (q (q (w 0xfec32b84e10aa6 0xd6c28f833b1512 0x19643ce42cb86c2 0x2064067895c85cf) (w 0xb9c54482cb0002 0x2f0c5df42cb8a3e 0xb2c173c7530016 0xf5654483d48597)) (q (w 0x1bc6d18c510251 0x122c09243fb82ea 0x189c16382cd0bf2 0xc84191864f1012) (w 0x147c1c1838114ea 0x118c4c78c3a858f 0x5d45b88d1b0a2e 0x13c427782c702e6))) (q (q (w 0x19a426983d509c6 0x19a4173863b0596 0x1c1460642c789a6 0xb2e456839707b2) (w 0xb2c166c06d156d 0x134c33482e70786 0xfec01683e08597 0x29ec39d806f1b46)) (q (w 0x19e450a85b909c6 0x1e6c28f880d0f3a 0xb2c269866905ce 0xd5401f833b058e) (w 0xb42163c079000e 0x1af433d8329019e 0x344c07e85f70d66 0xb2e45689e910ba)))) (q (q (q (w 0x3f462d832915f1 0x29ec4dd85550e92 0xf0c16584e30cb2 0x210c33482e70676) (w 0xa82165c36106b6 0x29da150c79504fa 0x62426b898f1a82 0x1f44165867909c6)) (q (w 0xcec16387e70542 0x1e401f84d30cd2 0x1e6f38355000e 0xfe07e83cb092d) (w 0x31e2150c47116a9 0x3522163c3c3115a 0xb2e6d284d309b6 0xb9e4dd82e90aa9))) (q (q (w 0x16416c88a10595 0x52a16cc00700f2 0x14ec11b8a9b057a 0x238c6708d4b12fa) (w 0x4440a5c8c71bda 0x1e441ac835f0fca 0xd562d3858300b2 0x25f422785570125)) (q (w 0x180c39983dd013e 0x57c20483af18ba 0x3544c788611a06 0x60c45a868309be) (w 0x37e41908329198a 0x3941188a411986 0x20e429282ab06ba 0x169c2c183c30f22))))))))) (q (q (q (q (q (q (q (q (w 0x1641aa867909c6 0x160c3c8814a86ab 0x2e1c10b414b8b4e 0x338c2d581c90756) (w 0x4440a5837319d2 0x1e442c183550fca 0x1643b280590786 0xb64002800700f2)) (q (w 0xb2e33482ca8297 0x52e00380790296 0x52c3b289db0f9d 0x16403c80070ade) (w 0x52e00380790596 0xa8c2958be90999 0x1fe42c185a71142 0x219216cc33b00b2))) (q (q (w 0x26946838583184e 0x137c3c886170942 0x46c16c80590fca 0x27a432c89ba85b3) (w 0xe5e07f898306ab 0x1c0a582cb05b1 0xab46fc400780f2 0x16460a88368297)) (q (w 0x1c1a16cc0070ed2 0x1fa21e5c11b0c2e 0xf2e3cc83cb19da 0x8dc43b8ab10fd1) (w 0x18d406588c107d2 0x2f6c3df81730c0e 0xf2c3e988b3068e 0x134c3cc80790cda)))) (q (q (q (w 0x1c4208059106e 0x135c543434785b2 0x33c40884e3131e 0x6246a086690196) (w 0x11a461243cb89a6 0x368c093874b00ca 0x33d43fe88130796 0x19a426981890f32)) (q (w 0x16b46798c6a8797 0xf2c07a8db91616 0x33d46a081e906ea 0x62426987990cd2) (w 0xd1c3fe8bd30fd2 0x1e402c883705b2 0x2843e942d9800e 0x164003883705b2))) (q (q (w 0x20dc16580788143 0x28600380a100b2 0x28216cc4f518d5 0x1c41b82cb1bce) (w 0x157a003c05900f2 0x1a03cc55d134e 0x1e007805904a2 0x144a02cc35f0b35)) (q (w 0x8bc52340a182e6 0x185464e42338466 0x2dc347425183e2 0x1f0421d87ae868f) (w 0x198c6cc43cb800e 0xf6600387c087ab 0x37ec003889b0f81 0x198c1e543e9800e))))) (q (q (q (q (w 0x19e21e5c3e90b12 0x1eec4d683fb86be 0x22ec3d683cb0f6e 0xfa42c48663093a) (w 0x1c1ea8d428797 0x1d5c4d6893c87ab 0xfa61e587b70f76 0x104e14386810d91)) (q (w 0x26b42b681791151 0x1eec3dc87b10eae 0xfa41e583d50f6e 0x1c29c87c08797) (w 0x2f5432543cb8796 0xf2e5d883ca87ab 0x60c09c8b251625 0x137c0728e0f090e))) (q (q (w 0xf2e1ec83cb093a 0xf6631883630cbd 0x1ffa1f4c4eb07f5 0x179a21dc7d5122e) (w 0x19cc5d944cd940a 0x16442c78b7e89af 0x11ee331847a89b7 0x138627a84c70a25)) (q (w 0x1436579842f112d 0x158c2de89c51271 0x77c4e1452b8abe 0x13262648bba8a5f) (w 0x12122abc0070fed 0x9ec1bb458993f2 0x170e003878c8b5f 0x19b43c68a2f0f69)))) (q (q (q (w 0x28bc3e045d7832a 0x126458346558f4a 0x65433686550c26 0x9da2ebc5d7000e) (w 0x19563c6827789a6 0x195e09480230249 0x19b619683251169 0x2eba351c60d1749)) (q (w 0x27ec45f45678ace 0x12ec1f946b983aa 0x13ac49b8c470e0f 0x5e436386291522) (w 0x11c02485528e93 0xe0a382c7050252 0x11c627479794da 0xbc432b81290562))) (q (q (w 0x1e5e521879705da 0x13bc3dfc4f118d9 0x20260888a0a9003 0x2fda40cc6711269) (w 0x65468f483b8b0e 0x319414c8ce89087 0x215619b8ad0908b 0x1f32431c5b30bc9)) (q (w 0x2e2429d4865800e 0x364a435c5810a7e 0xa8c6c948778b0e 0x127c1f48790912f) (w 0x353471048a18eea 0x4c00d87290c26 0x1e3438b88a1002e 0x228600d8013002e)))))) (q (q (q (q (q (w 0x1e64308857b186d 0x1e940db81b31142 0x2cba450c755002e 0x170c3d448a78b4e) (w 0x6cc00b8c369153 0x135428948b3836e 0x1e440c78ac50936 0x219c1cf85b509c6)) (q (w 0x5c0db81b3113e 0x22cc30a872906be 0x1e6438b88a90f1a 0x22a600d80170026) (w 0xcac3bc80e505c1 0x22de0d881b50642 0x22ee23784a50921 0x1dd2461c4111a19))) (q (q (w 0x22a645487990afa 0x13ca462c41518d9 0xd7c43e470d8e1a 0x6c40da8bf0918f) (w 0x6dc0d8853c9197 0x23b62758c6c91bb 0x16842dc85b71566 0x167446e87130f3a)) (q (w 0x23f432188bb082a 0xf0c3cf87870c52 0x5c00387a9116e 0x27a247cc0130036) (w 0x160c388490d85d2 0x228445488f90f2a 0x5c009801b0e2e 0x28466d47958eaa)))) (q (q (q (w 0x1e444e38caf0936 0x22ec27e85a10dd2 0x1e1c32286430972 0x2b843ce88b70f3e) (w 0x15bc286844f0a3e 0x138c1e180070f52 0x22ec2d08ab28143 0x18a432286430142)) (q (w 0xf0c3cf87870a1a 0x99c28f8ae1116e 0x1ea42b7879d142a 0x9c2e540a1800e) (w 0x232c3a18e0307ba 0xf0c05083e3008e 0x99c3c388b70f3e 0x15bc3ca879d142a))) (q (q (w 0x1c3d487551152 0x5c009801b0e2e 0x11c433d45cb9142 0x2bd462886b3092a) (w 0x232c3a18e030b96 0xf8c1ee8027008e 0x1e7450a82670142 0x15bc45b87950a3e)) (q (w 0x1e1c00387a90786 0x4c00d87170f3e 0x22843aa88a9002e 0x2865798ae8804f) (w 0x5c009801b0e35 0x1e1e46587788b97 0x1502013c0270b95 0x6de0db81b10b4e))))) (q (q (q (q (w 0x15523cac4330d35 0xf8a3cfc1e3078e 0x1b7c01348a18ade 0x116445046df8eaa) (w 0x2e7c097801f00ca 0x126c3c883c301ca 0x4c00d87750dbe 0x9c3aa818d002e)) (q (w 0x22861d58a168dbf 0x1e943aa849d1739 0x9c3aa818d0dbe 0x22a644b80268dbf) (w 0xd5245bc659092d 0x3d415582ed0786 0xd562b485cb0dbe 0x1c422e5c8970ee9))) (q (q (w 0x4c00d83551152 0x353417b4355802e 0x6c1aa872906de 0x1d540d980170026) (w 0x2fc43aa4355804e 0x6d40d883550ef2 0x1b7e2c3889686ab 0x22a60d881b516cd)) (q (w 0x320a465cadd0ef1 0x135424348f986b2 0xc8419588ca926b 0x13ca465c1b1036a) (w 0x30e401347158e2a 0x381249ec1b10eaa 0x12fc341846f09de 0x1bfe37f80cf019a)))) (q (q (q (w 0x2a82222c4451271 0x15fc48a49418972 0x14224a1c611027e 0x12745f749498916) (w 0x126c072848692b7 0x257625c84bb18ba 0x125249ac49b1269 0x35e42b144958bde)) (q (w 0x1c6a4b0c5750a46 0x19ea4b5c07700fa 0x19c163497d819a 0x12f428542c780da) (w 0x94c0d7450b88a6 0x384a0d7c2270492 0x19c459842498082 0x16a429d49818c26))) (q (q (w 0x267627484969333 0x269e033804b0251 0x270e26e84cf0029 0x361a4e2c4df08fd) (w 0x137c24249db89a2 0x29a435d875e93bf 0x91c12083848ebf 0x19c07d812893cb)) (q (w 0x27e656285e893db 0x57a06ac18301a9 0xeca18bc157062e 0x19bc5e04a058816) (w 0x11743378510941b 0x286e151820e942f 0x24d250ec4cf0901 0xdc412493581ca))))))) (q (q (q (q (q (q (w 0x24d459281390902 0x17aa412c19b09aa 0x2ed250fc5a90b06 0x32b43ac4a2f876a) (w 0x28c63d587db194a 0xf2a522cb390fb5 0x1f6c3098a451896 0x1f4459b839094a3)) (q (w 0x1e9c2c385fd16de 0x199c4a187d3196e 0x29443e28a310f8e 0x27bc52243918fb6) (w 0x1f343ed83910796 0x11742318b8e8723 0x1f3c29c87da8f4f 0xf1c1f043918722))) (q (q (w 0x27be19c83929287 0xa8c3388779128d 0xa4419c4a318fb2 0x251c0c38291939e) (w 0x28c651887aa948b 0x279a160c2c10191 0x19f2528cd150b52 0x1f3a52cc06d00ce)) (q (w 0x113c3e6855909aa 0xa40954a678972 0x12a2014c0690152 0x29cc57740698dc6) (w 0x29b658e865e8153 0x114432d843507b9 0x34c444c44ed89da 0x219c47e83050c82)))) (q (q (q (w 0x7241b54a778c52 0x1464533851494f7 0x299e0bc8ba08a33 0x16dc42e876d0dd9) (w 0x3a4510476d89d6 0x2a060748cb09443 0x33f209ac0e50269 0x162c32e4a8381de)) (q (w 0x1a6c1968366950b 0x197c44c826b105e 0x1b6e37486db0c52 0x2482547c67313b5) (w 0x7c41084921899e 0x133c6c54a938afa 0xf4c01c8a929543 0x2c404b809b0e86))) (q (q (w 0xe0a01cc2a50166 0x1e5c53383d3847a 0x21ea553c17906be 0x8f43cb487b82ee) (w 0x29d43828c4e8f2f 0x33c4be4a758a3e 0x10b6216850c92fb 0x9c6189824b04e1)) (q (w 0x268406780251161 0x20bc13582068a1b 0x13bc3fa886714da 0x10fc431482f8c52) (w 0xa343b986b707ea 0x161c063860b154a 0x1fc5d148638c22 0x12442f98cbc9557))))) (q (q (q (q (w 0x2242144ab1892e 0xfac2604089876e 0x1c41144c1898a 0x30413d8300898b) (w 0xb72060c61503ee 0x282a13dc2b70626 0x30e061827b018a 0xc7446a80bf1415)) (q (w 0x1854061860f0632 0xb8205fc2b70a46 0x14f412b80c381be 0x148c0fb823703a6) (w 0x31605f801b056e 0x185406282b71b59 0x14f412b82e0818b 0x45406041f783a6))) (q (q (w 0x2fc06281f7046e 0x2fe15b85230036 0x3063d481b1114d 0x11dc68a89990031) (w 0x17c180831d0c1e 0x8dc15b855b1272 0x22cc2918aaf1656 0xe8a02fc5bd0c2a)) (q (w 0x1c42062c53f117e 0x7ec06281d514d6 0x148c05f805f0ac6 0x31202fc6151166) (w 0x15740fd83a503aa 0x22cc05f85230abe 0x17e2ba805f0c2a 0x98421c84a5120d)))) (q (q (q (w 0x295c1bf865f0cba 0x18a448b84150c76 0x32a205fc32b11fa 0x235a062c4c709a2) (w 0xc1419841d5857a 0x346420a890483ef 0x129431488fd0c86 0x219c21c86290c8a)) (q (w 0x232c58841fb913e 0x75e23481d684f7 0x2e52189c11d0701 0x311c28385090976) (w 0xbb467c82ee863b 0x31cc52982068663 0x24bc1d78d46840f 0x271c36288c30d06))) (q (q (w 0x90432143af8b72 0xbaa2adc32d06fe 0x122c158862d0a92 0x29041f384ef075e) (w 0xb94357858f10ce 0xeba1f3c2310786 0x19642ed885d08de 0xf0c11883e706c6)) (q (w 0xebe17286af0b1e 0x10c42d183b107b9 0x30821f3c58f0dd2 0x1576461892f081e) (w 0xf9c21888590cf9 0x124423784710d36 0x22d43918899092e 0xf9e36286c70d82)))))) (q (q (q (q (q (w 0x18b6433826b1131 0x2a0a42cc5791211 0x3ac678490581e2 0xd0e1a188c09213) (w 0x2c3239bc1930e6d 0x199429a48c18cca 0x1ae607986b88a6b 0x2482446c49b1119)) (q (w 0x161c555492188ee 0x222e2eb888a9273 0x7da126c66b0499 0x163c64b41f78b1a) (w 0x29ae2fd8dc89333 0x2672500c1851401 0x89c35b499d877e 0x2a0e0668dfe8d6f))) (q (q (w 0x14aa51bc0f1146d 0x15ac382452b8c2a 0x1b6e54486da8e0b 0x1fda53ac56b14e9) (w 0x2142555c7e3172e 0x93c0af4ab78ade 0xc5a3a0c741062e 0xda467d4ac590da)) (q (w 0x10ee2c6843a95af 0x132e26584f519a5 0xc8456ec59d0405 0x2bbe1968af895d3) (w 0xa6e3eb829b0bf1 0x1cb41f984ef14d9 0x91448c47d78fda 0x19123f6c32f0406)))) (q (q (q (w 0xbb2315c62b094a 0x144a182c307060a 0x3745ec430788ba 0x2d4c16c851495ef) (w 0x213c332849909b2 0x31aa16cc82b000e 0xb6428784c908ba 0x213c24c86650836)) (q (w 0xeea16cc82b000e 0x54452a853510f2 0x199416c851b01de 0x1c427849909b2) (w 0x161c30e41519056 0x120446085ff0796 0x213c332849902a2 0x54626c882b000e))) (q (q (w 0x22620d1c4330345 0x8da16cc431085e 0x106e30582bd07da 0x1552217c0070f85) (w 0xf82218c26304d6 0x3702219c3e3140a 0x13d44e944c98306 0x1f0c24c8c008a1f)) (q (w 0x12de0a284b68a6b 0x307a43cc54d05e5 0x7c429548c18936 0x206c08689ca8a57) (w 0x9fa4e5c2e51252 0x15d40fc856100b6 0x288430689cc80b7 0x16224e6cafd03f3))))) (q (q (q (q (w 0x1a2462c8955029e 0x1fc23c8565117a 0x53e03287c31aa2 0x2db22c4c0450b31) (w 0x4ca263c477098e 0x3ac0c788c1139a 0x35422ccc83f0936 0x1f0c07581390022)) (q (w 0x53c09740118306 0x127442d859901d6 0x304a0a7c1830022 0x20cc2cc814f01ea) (w 0x20141e787c2829f 0x53e2cc84fb029e 0x1fc407589cb0f85 0x2c9c33c40eb829e))) (q (q (w 0x2adc1e7c3c309d6 0x20cc075861510a2 0x216c2cc814f0fe2 0x373a008c011093a) (w 0x3ae17286af0a1a 0x79c35d872d18e5 0xc2c4bc85df12be 0x257c103414f866a)) (q (w 0xd7c314889f064a 0x3ac11e814f047a 0xb943578aa701f6 0xd7c52188eb14a6) (w 0x29fa075c17914ce 0x109c2d9414f8ad6 0x82c101420784b2 0x12ec53b420b8b42)))) (q (q (q (w 0x13ac316425989d6 0x109e0728a328617 0x1a6433c82e90209 0x109c21684530d9e) (w 0x17cc237847114e6 0x1f5442e84971392 0x109e1e1811b0f92 0x166637686b51561)) (q (w 0x2b9407f842d08a6 0x13ac42e849708de 0x1d642b787c90faa 0x16dc2cc46898786) (w 0x1f243ea855d072e 0x153c23788650fb6 0x153e2b785f30786 0x15742db88a31835))) (q (q (w 0x11bc2f783c30ade 0x34c093459988e2 0x1f5c34a80d3945a 0x1f243ea855d102e) (w 0xeb43bd83e48bdf 0x1dee1df8a988d33 0x121a460c95905d9 0x62428c43b7876e)) (q (w 0x23343e288a509c6 0x28c43e383910932 0xd2a4aac66f0c2e 0x353c28b429f853e) (w 0x25660c489d08697 0x1f124aac9550f55 0x1f1c1c889cb9792 0x25543e786171462)))))))) (q (q (q (q (q (q (w 0x20ee3d5883b0f9a 0x20ea4e6c4bd0dd1 0x2d7c3e7483b893a 0x1eac3e6857b12aa) (w 0x1f3c1c887cd1396 0x185c51887c712aa 0x219c1ac85d49397 0x2f2427587c513a3)) (q (w 0xe444aa87cf0f9a 0x1f4c30b8a310f8e 0x2bea4e9c7d11396 0x1ac42b6851f059a) (w 0x1f545618adf07e6 0x2d3c2b6851f0f92 0x28c43e3839102f2 0x1ac64aa87cf0c2e))) (q (q (w 0x4a2274c4e90a0d 0x1bb451688ad14b2 0xeb41d884e907e6 0x1f243ea8b4f0d62) (w 0x1f1c4aa87cf02f2 0x1a1a274c6171462 0x8346e34a0595b6 0x1ac425d862909d6)) (q (w 0x1d641c887c915be 0x1f1c4aa87cf1076 0x15b428f86171462 0x1f4c3e6880d0fa2) (w 0x1db461a46b19396 0x12ec24289050086 0x1f3c3e487d50972 0x18344e587d30722)))) (q (q (q (w 0xeac4aa87cd13a6 0x1f4435883b1075a 0x203441d875909d2 0x1f444e587d30f9a) (w 0x1ac63598ab089d3 0xee40f7878f0e85 0x24b420d85ab05fa 0x13ac4c38779184e)) (q (w 0x1f143d589550f9e 0xe44406862916ae 0x28c43e389550f9e 0x1f3427489cb0c2e) (w 0x1f145e487cc89d3 0x1f1c1c884e90c26 0x25543e786171462 0x13a64f282028723))) (q (q (w 0x311c3a484bb0db6 0x2a541858a910a0e 0x16ae275862902f2 0x18a449781f70c89) (w 0x1d2643a830083ef 0x3d43d5857d03e2 0x68c1ac85b5092e 0x1f6c30a88671132)) (q (w 0x1db6278811b027e 0x1ba42048921171d 0x138c42187c7195e 0x22643fa865d0472) (w 0x22742da85bd046e 0x181c30582bd10ea 0x18543e487d50ef2 0x7c42be876d0c52))))) (q (q (q (q (w 0x20ee08d813f0fb6 0x19741ac8a250715 0x15f430a855f0b6a 0x1044298492d83e2) (w 0x167c01086410382 0x22d408a87430d5a 0xd841808a250d82 0x1f243ea835906b6)) (q (w 0x706314820d0c2a 0x2a4c03289110bdd 0x1db42a28021038e 0x1f6408d813f0fb6) (w 0x317a180c2990722 0x10c488855d059a 0xe443ec87c90faa 0x1f4408d813f0fb6))) (q (q (w 0xdc01c4531877a 0x1d0c2428301158a 0x12dc3c789050f4e 0xef440b85310312) (w 0x70432e85b511be 0x24b430186090a3a 0x138c41d81f10afa 0x1f44106894d09de)) (q (w 0x18a42a287c70eda 0xe608d813f0fb6 0x18a401c85231259 0x20ec08d813f0fb6) (w 0x22c4d140399086 0xc0646282028383 0x13543e780390f55 0xe63e68c850f9e)))) (q (q (q (w 0x23f410184bd0b45 0x1b1c18e872306f6 0x13ac54588670616 0x1eac3bc8b5a8a63) (w 0xe601c87590222 0x310a070c0e11ba9 0x20342ae88b518da 0x197427883611bde)) (q (w 0x1f542ef88990fea 0x1f6c31487cd0f92 0x13ec1c887d910ca 0x29cc2cc45df8072) (w 0x27a442e85f30a9e 0xe443ec87c90faa 0x19b463688fc8a9f 0x153c391c4ef0bdf))) (q (q (w 0x1f546f7880d0aba 0x21943ed84fb0f92 0x16e43e683910fb2 0x177c01c87d30b6e) (w 0x247c02585988a9f 0x37bc40689e91392 0xb942d580390fa6 0x1f3427587d50f92)) (q (w 0xe443ec88650fb6 0x1f6c3e684eb1132 0x16661c887d910ca 0x153e2cc854f0f9d) (w 0x1a7402584710209 0x14041f989c910ba 0xeac49a410588a6 0x974130855488e3)))))) (q (q (q (q (w 0x1902280c4310706 0x103e25e8505081e 0x1f4c25c8def084d 0x109e1c887d90072) (w 0x1e7450a826715e9 0xf8c35a86e30952 0x1f243ea84fd09ca 0x15bc40688c305ca)) (q (w 0xe443ec80390fa6 0x109e21386888aab 0xe43e987cd0aaa 0x1f322aac3910fb2) (w 0x15562aa850709d6 0x11bc082811b0d11 0x141442e89e9085a 0x15bc17287c90faa))) (q (q (w 0x1f342aa80390fa6 0x1f3427583910fb2 0x13fc21387cc820b 0xe443ec8555020a) (w 0x1f1a01cc0390fa6 0x1f3c3d5854f1086 0x2b2c44c40398072 0x109e0d18906820b)) (q (w 0xe43e28c810eb1 0x141648689c8885b 0x19428481731919 0x1f4c2be842d0ef6) (w 0xefc24b80f50f56 0x2f2412c8505120e 0xd9461a8629081e 0x1f143ea87c910ce)))) (q (q (q (w 0x13ac43287db0072 0xe443ec87cf0f9a 0x30d4282890708a2 0x219c12c8365081e) (w 0x18a427587c90faa 0x1f6c01c87c51792 0x1f341c887d910ca 0x12ec49342598f9e)) (q (w 0x30d42da89070bca 0x11441cf862906ca 0x1f243ea844f08a6 0x15a45e487c70546) (w 0x1f3443287db0ade 0x1eac3e780390f8a 0xe443ec82591bde 0x37bc2b4839e8a9f))) (q (q (w 0x1f6401c87c504b2 0x15563e787cd0722 0xa8c56686b70671 0x12ec483842b085a) (w 0xd942ac840f186a 0x148c1f6854f0aaa 0x15a44888def0ade 0x18a45e487c704b2)) (q (w 0x1f3443284eb0fb6 0x1f143e487d50ef2 0xe443ec87cf0072 0x1943bd42598f56) (w 0xefc24b80f5025e 0x153e0c78258885b 0x15561c888650fb1 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(3,16979533911),(5,14563614787),(6,25994340335139282386731012),(7,2072757),(8,138550613057660),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,12886237208),(20,2951623180726640427013),(24,7674638256168252850309),(25,32040223829836485148057604),(28,12282396724),(31,463922444504342535),(43,13826056329),(44,8560329629548272869401),(45,71939609694261269792940167),(46,1012666085185398941849200246788),(47,127008962437301),(48,9076870068535266394247),(49,1076456528276422791),(52,14647183223867581235270),(56,16980582631),(60,9076870068535266394318),(68,8707854109071897665669),(78,1108012517094187151),(80,468430992672677956),(81,5192853998656006587547736383684758),(84,3837386691972967055367),(90,441403896880578610),(94,3763527634444456501268),(95,4612145421877625995317),(96,127008962273404),(97,846776247694688403),(98,123709890871464),(99,9187550532977523703905),(105,8296188897091790514343010029862916),(106,122060555886739),(112,7969714099905612619909),(117,3911169164119093207065),(130,122408351417453870964113474),(154,118757524684936),(159,1139537711398584407),(165,30225580753349873957486598),(167,544994935452770372),(168,139103657795686),(177,7674705805214861066376),(178,123706333732928),(179,563003284902903825),(181,67102467358087024095707278),(184,7674638263316085088398),(197,554003234286264358),(206,17614096554156082120614521895129235460),(209,8389255239),(211,1126004373065261239),(212,68725315878991),(213,436884902009765913),(214,7969754636150751002757),(215,1153049063392125093),(219,139103590449315),(224,936843840987472014),(225,1315106069726666756),(232,12148121733),(234,860288146155643045),(235,1153045214564941969),(236,8412530547011919970436),(237,1026919682631049348),(242,1324087980348203014),(243,1324114368627269638),(250,855784546259615879),(251,4612100384781706362926),(252,7969808679346279358597),(253,37782843032104238372601916),(254,1040437078246555702),(255,1035923583082487942),(256,69519950026403262925840521),(257,8389492796),(259,138554371768461),(261,563007134804754477),(262,563017030409134125),(269,1139538264174731440),(271,67706856449385149200736392),(273,2515281263461055165612601863847968),(274,1806001728584532012),(276,918837137985609860),(277,14647106643980540108804),(280,468430991934283783),(281,1153060607593242805),(282,67077122302031),(283,102266259734690),(292,120960775921797),(294,16980123810),(296,1040435979809628329),(300,15033860148),(306,30239925592079),(312,105016045478050),(314,468430989786751023),(315,139103321989282),(316,869294245227544724),(317,6014201571313411670041),(318,100617462030469),(327,1121523313090568342),(328,1153027619358523552),(330,1139534413736255650),(333,2474706541639984282934696663859250),(334,106115355779234),(335,102266460979345),(336,51682885181459),(346,1031424932129874068),(352,7748474768760792842387),(353,11990775497364351410180),(355,257522661627167861782427672585),(357,139103590686889),(358,468429891281559557),(363,436884902143983641),(364,8389271631),(371,33249297426088228964261943),(377,60479448473622),(378,116010624778388),(379,104465886920854),(383,1107989974220185750),(384,309517049897758602798748418108),(386,33539064520726),(387,8302034753247350743200),(389,68725987008559),(391,423386197419933718),(393,2398355985746165424149),(395,623988277804270929959900577932),(397,218259904036963),(398,2535563673064706714421764238442528),(399,16711999641),(408,10847144912743133528070),(410,37480611392548597437677612),(411,869298644079460514),(412,106115557081250),(413,463918594737496089),(416,139100905914530),(417,869294245831614633),(419,108099036849946628),(421,633893310308972252761967747154),(426,10939588632),(430,463906499438460975),(436,869299743725289634),(437,106115691282594),(438,9334863232799689334808),(440,495453140528439366),(452,8523220012051395698710),(453,8560329705972250779782),(455,1035911485299957784),(456,16711581748),(459,3837386685926659776537),(460,80273342496835),(461,8560320698775277699221),(463,8560329635047307460663),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(471,37783027508572517164310572),(473,1459221259950268420),(475,990910679035838597),(477,125358017388676),(485,139103523110999),(486,139103254085696),(487,824215913326452823),(488,936832844864536709),(489,292768064733552672),(490,76473081477279883321311377),(492,6308716599),(499,170159296342104737022644839128318173626412),(500,463924093772111927),(502,125909249401001),(505,15053020595190753755202),(507,923326993851793540),(509,463922444504670263),(510,932334193106534532),(511,563000534983155732),(512,68726725025851),(513,986377388634980484),(514,67077591801911),(515,65894242622850078675615876),(518,468425493705162760),(519,563017030140936269),(521,3910970979345934680080),(525,8449433042908752453794),(526,1044961022799651021),(531,2535576055185477918358896565043246),(534,396187059444626621045548965967),(535,92367299223639),(536,468430990793498671),(537,11953958589105315053572),(539,4058707082415199346758),(541,864790092891242603),(542,139104932896988),(546,9445746396615083819142),(547,468422194498838549),(559,77379554490089513927573649),(562,9150598490336890331256),(565,8486529200182671515712),(568,15100747845),(570,1751949738842415122),(573,1139547610426417249),(586,67625804152854),(591,136904298537113),(596,11953958589105986699334),(597,32040076413527476763377691),(602,554654568070324189892155941000),(603,1126023616800710866),(608,191323345518685),(609,17614380562366242903174474958121779266),(610,68177841807427),(611,123709756448921),(612,999919526551429270),(613,140752589643984),(614,633899657759821052573258219695),(619,1013431976714698945),(621,66527634972742),(624,1013430327178821792),(626,119687567288493311217205314),(628,562985691576115232),(630,549496335654051908),(640,3837386676580475330592),(642,3837386689776091390007),(645,68725986926624),(646,247727118711201797),(647,1153045214363582624),(652,77379554490087313092378676),(656,213861857525859),(659,37782953708079925550268453),(661,8560329705972250853545),(662,100616455266367),(663,4058752127208975163439),(664,309517050045350568136861556780),(666,138555177050236),(668,16980582625),(679,98966852280372),(682,16980017204),(683,139101106806848),(684,53332488675408),(685,563017027993190445),(686,68726456688710),(688,1071984270166769830),(690,1031423831812808851),(691,3468379712220525805572),(708,47832446869511),(709,468430992672546863),(714,4095641094161963606038),(715,37480611406061045989883948),(717,8560329629548071542809),(721,1639370194458083372),(722,8412706209939791806612),(727,1076465876877131958),(729,1135037413527748780),(733,1648378493358686254),(737,16979878009),(738,131407076245678),(740,17614096554156082120646062487361650708),(741,15570837667),(743,8194355953691415560143200380420102),(746,74355948493304299130757207),(747,139103321989303),(748,77682671420237203461447816),(749,51682885427219),(750,68723436593188),(759,170158797678759939629068888231138476695598),(782,1153058410315186401),(784,56631157776435),(789,68725852823612),(790,8389378095),(796,138555311210682),(799,15089733919008555704326),(804,53332153065504),(805,9335043388883439091857),(806,140754468946113),(809,3763559177234168356868),(810,139103321989206),(811,17593863946245),(822,2535563672459985595237813312790574),(827,1751936540138848260),(828,56631157776446),(829,1769950938648330244),(830,1787965337157812228),(831,77380550686333686760472748),(832,1751958533056086060),(833,1823994134176776196),(834,3318039),(835,1842008532686258180),(837,139104932593728),(838,3350799),(839,108097937136992260),(840,869299193835290657),(842,3350805),(844,563007134804582408),(845,262470492037476332793191841836),(847,3219739),(849,118761014583444),(850,3318049),(851,3350817),(853,3219749),(854,3252517),(855,1491011),(856,118478567708923435212652598),(858,3252519),(859,1044962120968822953),(860,127558718234757),(861,3350823),(862,1769972931565568044),(863,1040435979809603750),(864,1783483730447679532),(865,14352044320389790793794),(866,1819512527466643500),(867,1842030525603495980),(870,14499618272979467206722),(871,14794766178158820032578),(873,139100503318681),(874,5839020087),(875,3187007),(877,309513422898871268334912380982),(878,3350847),(879,136902151053475),(882,3318085),(884,14942340130748496445506),(885,1787978535861379090),(886,14610298737421724516418),(887,1801492083522560018),(888,1837518131762454546),(889,544992186539229222),(890,262472305868950137102397882384),(891,32947139744644019507281964),(892,3318097),(893,544996034964398118),(894,1026926276277772352),(895,8214613602077204696530230297436181),(896,3318111),(898,36573806527539157284364295),(899,1010196854899879905402200621122),(900,80273342496875),(902,262472306053458114634320543810),(904,92368775725188),(905,1026900988382969956),(906,15052975561944064507982),(907,864771401797632064),(908,1134987379439861884),(909,80273342496854),(912,269902968788186869195566759980),(913,20771337607270500332280575331316277294),(916,819735405523927094),(919,1035908187637710950),(920,684627416702812184),(921,1008886589873487968),(923,1013423728363749521),(928,623988277804270927761212965012),(932,609138438975003851867305590934),(934,74357461319966529617059902),(937,15101206595),(943,148380394030805228115620728096892842852358),(944,140754468692184),(953,1108012515215138985),(955,544994935452770340),(959,66498889887485050399801476),(961,77379812613877415105822880),(962,2150098844208105591415719610859524),(963,10939998260),(964,8412530547011919970441),(965,1139548159779504316),(967,1499283),(969,62871226962398830050476096),(970,2150170653798176453410861072367660),(971,17613609744134922034277388468646780950),(973,17181941941),(974,60480052568151),(975,495453140528062471),(976,1117012568181407864),(977,454892702778163205),(979,1013429776953016372),(985,574474000446768720772995268740),(991,262472306053471627632829890626),(997,32989040254996),(1003,123314344769850798227685442),(1007,8389156914),(1008,99516809379987),(1014,68723168157741),(1024,32040076422542923093606466),(1028,1040435979809628313),(1031,2535576054278599099717986134999084),(1032,3763559177234906529796),(1034,99517749076101),(1036,1121502422369583264),(1037,824258248953725061),(1038,1026920778719633462),(1040,1116972980930379896),(1042,1013428674287050900),(1047,309517050119110522834740813868),(1057,123708011634857),(1058,70124745018136300864422021),(1062,563000536124137532),(1066,7121258459653295325332),(1068,127008962322565),(1070,56631157776466),(1071,463924093772251215),(1072,139105000063164),(1073,41875732776545441840859784664675795041),(1074,139100301500468),(1075,8389378110),(1076,779213455983067284),(1077,75264081897717705106325636),(1078,108313439240333),(1079,106115020243097),(1080,563003286044123168),(1081,247607957346947703477347958790),(1082,1071984270166614182),(1083,136901010202787),(1084,3800452665382661316630),(1085,53327991848977),(1086,60477300727830),(1087,1013432525396541492),(1088,51682885394454),(1089,9445872506202152960148),(1090,34088551882774),(1091,84122774044758),(1092,1153060609405583580),(1093,1013416031312748668),(1094,123705327009928),(1095,990910679371653273),(1096,1116981226327769152),(1097,972861642084851847),(1098,119308287156320),(1099,127556302217379),(1100,8389509214),(1101,140754200363161),(1102,9076843046387410395302),(1103,8389509182),(1104,887266308109557768),(1105,67076518060087),(1106,68725785501751),(1107,139103724937380),(1108,1482915),(1109,135802303979668),(1110,56630687506451),(1111,9224412492627606724791),(1112,30240126828564),(1113,135255501365411),(1114,262472003526792244406432153644),(1115,499947392092069910),(1116,1153060608197492924),(1117,51133398310982),(1118,12617949331),(1119,1044961022799282309),(1120,391851654649405462),(1121,57180846399558),(1122,32947139726638968994381890),(1123,60477502054422),(1124,59848580340445931772117127),(1125,89618586804285),(1126,140754199961769),(1127,14647012062339038109700),(1128,972861642084778119),(1129,139102718148756),(1130,103366375415956),(1131,105015844151461),(1132,97866602414227),(1133,945856537129287827),(1134,129757943210147),(1136,135252682399907),(1137,855784546259771542),(1138,6641553030194527731764),(1139,725163659089330240),(1140,88520954478656),(1141,35737819283488),(1142,262472003748216235231944474690),(1143,6510305342),(1144,1026932878448140429),(1145,131407076188334),(1146,423386197420032007),(1147,1153027620230996128),(1148,7047219239441146486809),(1149,1153060605781213337),(1150,8389361724),(1151,35737819299878),(1152,972865490711019653),(1153,8265037665812069138574),(1155,274854729019115366590001463342),(1156,99515802632216),(1157,51681409032214),(1159,720660062952030231),(1160,1026919679208005684),(1161,1139514621721690274),(1162,136905708339353),(1163,563017030878896181),(1164,32989040255012),(1165,6752071347458483691607),(1166,100617461989524),(1167,53332153090118),(1168,16779034843),(1169,1324114371378864147),(1170,34088551882790),(1172,1107986125795016852),(1173,262470492037476332793527459884),(1175,8389492828),(1176,35737819324454),(1177,140754200354985),(1178,15101100185),(1179,436899747228819481),(1180,1121489227089125521),(1181,53332488675360),(1182,12148039704),(1183,436896997308817433),(1184,115461875736669),(1185,468430990658830343),(1186,999903581216882833),(1187,140750441808034),(1188,3579060209102335770647),(1189,67102135280663800927486102),(1190,4501464972829403914284),(1191,1071984268623085677),(1192,83015275585556),(1193,563017029805252677),(1195,103366375415972),(1196,1153045214162190541),(1197,136903292125337),(1198,539804124335290324980006101083),(1199,67076719501374),(1200,8523427195233286537380),(1201,125906363785389),(1202,53332488495121),(1203,70126147164337933826703368),(1204,4538191810746502094868),(1205,761192459464155222),(1206,103915996954786),(1207,68725651431484),(1208,103366375415941),(1209,756695457309204614),(1210,99517749108884),(1211,139104933036264),(1212,33539064520742),(1213,92368640614409),(1214,14499438108649850052614),(1215,6308741171),(1216,136904567169207),(1217,391851654649405465),(1218,58337681351875366213795860),(1220,869299194305052817),(1221,990912327162527892),(1222,1013422079700615318),(1223,16980361435),(1224,30240126844950),(1225,118761349873757),(1226,118761349423125),(1227,108307264618504),(1228,4095636594410358423596),(1229,495453140528414807),(1230,53332153065494),(1231,391851654179504153),(1232,238708374114467845),(1234,125908847100037),(1235,21442624430087),(1236,120960373522453),(1237,120958896832659),(1238,11275083871),(1239,68725651284021),(1240,68726725271643),(1241,1126035161940942995),(1242,140754200363233),(1243,16711999713),(1244,136904768807137),(1245,4058752127208035762198),(1246,936844940499099784),(1247,140754200477921),(1248,75264709109552351511199879),(1249,14832746629),(1250,139102718148804),(1251,33551491928950896100589612),(1252,468430992404308006),(1254,1002769214664167623753611198530),(1255,1153027620096721056),(1256,609121814252258361360761208919),(1258,70126220356796744439488534),(1259,12818817118),(1260,1153045214162182304),(1261,1153045214162165920),(1262,1040432130578718807),(1263,139102315380884),(1264,1139516820879065248),(1265,127005875388591),(1266,59927746158624),(1267,129757876101316),(1268,56631157776406),(1269,103366240837765),(1270,30238717452295),(1271,77378373754329416970027168),(1272,50583642497050),(1273,56630687973398),(1274,9076843046387410083975),(1275,124807187701924),(1276,633897239760711477156027613318),(1277,124806717800596),(1278,9445602261084834906272),(1279,1013416031178530978),(1280,8191178622027722571921),(1281,1031423832416747653),(1282,123615875086319827846053892),(1283,1107986125795221654),(1284,1040435979809603759),(1285,1040435979809628310),(1286,136904567431384),(1287,8301827554674377588872),(1288,8117414159882596286597),(1289,95119098388615),(1290,56631627538470),(1291,9187491980684071469263),(1292,6494006103054195196039),(1293,1044941227764793508),(1294,120411020476564),(1295,9445764404416926318761),(1297,106115154362521),(1299,125355601207437),(1300,1121500773102297238),(1301,140754200363191),(1302,15089828501747556081668),(1303,1031448024223162516),(1305,66496380783476466768281670),(1306,103366241173637),(1307,8412706192895818137760),(1308,468427692728123400),(1309,869298093987987519),(1310,499953440211329074),(1311,499952890321297440),(1312,47832917008403),(1313,34088551653395),(1314,17181450402),(1315,9445872497403442348194),(1316,1026918033095172228),(1317,10805051408),(1318,139102718148789),(1319,990910679371653253),(1320,1040457422635385037),(1321,3691388975),(1323,16912310332),(1324,1787965337627672585),(1325,8412706204990915911840),(1326,8389484636),(1327,106113677393944),(1328,68725651243067),(1329,8187682863),(1330,1153035865628205165),(1331,436884902009823257),(1332,88859885128367218314625030),(1333,76473819401112416920371362),(1334,1648384540672770126),(1335,68725651284027),(1336,391843405828882440),(1337,468430992672219143),(1338,1349339381350536310497796526711815125044707332),(1340,468430992672809039),(1341,8449478085501760348322),(1342,3837377684772437008389),(1344,990910675546087557),(1345,29139474259987),(1346,4501501007125659009071),(1347,8412706209390170570900),(1348,876638),(1349,6308765755),(1350,68726724976693),(1351,1013428677173059744),(1352,67076719501344),(1354,68723839295520),(1355,4612172464368527114300),(1357,108312969494662),(1358,468427692124086289),(1359,9297974246605583335548),(1360,120407261872268),(1361,990907379897245849),(1362,99517749117090),(1364,7382458423),(1365,864791189785116720),(1366,35737349513248),(1367,1044962122311065775),(1368,88859885128365020432351286),(1369,2150168177918171692144604718940204),(1370,9335115471767049961634),(1371,1135033558257049705),(1372,12953510069),(1373,1153027620231151761),(1374,7674566190327542120583),(1375,468429890140667909),(1376,1026939476390346884),(1379,109414628261896),(1380,29139205824517),(1381,14942340134597927993410),(1382,7121289985950399873177),(1383,53332622442513),(1384,846776247426293908),(1385,106115020128404),(1386,936844940499099788),(1387,69822587350213886613987490),(1388,6493974569610130817159),(1389,47830903496711),(1390,15905824828),(1392,563007134804754509),(1393,130307430326404),(1394,31435650401713008331137047),(1395,163422896224259102404061036553),(1396,15906349181),(1397,8560329682331609342039),(1398,463904850171019311),(1399,562985690569318417),(1400,144296838723706290810476723457673614475268),(1401,468430992672694351),(1402,1324087980348203017),(1403,14765719699),(1404,292766964148019217),(1406,1134991228871409788),(1407,53332622385169),(1409,100616454529047),(1410,495453140528382039),(1412,92369245626500),(1415,1153060609606852828),(1416,436884902144081945),(1418,74356907723996135383269511),(1419,1067410293070250052),(1420,7969808679346279424133),(1421,7010550965915685666961),(1424,126455112474729),(1425,1049447026616762533),(1426,972865490711117959),(1428,6912958551),(1429,1044961022799421613),(1430,17181909223),(1431,129757876101284),(1432,140754200477925),(1434,100616589467780),(1437,1153052362329686097),(1438,74357424264358147099312296),(1439,1121527164602982497),(1440,140754200355045),(1441,3837283092687386517525),(1443,1035925232349929606),(1445,125906229543045),(1446,57128128270896396512624776),(1448,563003285842878496),(1452,16040583293),(1454,972870438983245957),(1455,8560329682331810668631),(1456,436884899660742676),(1457,562985691106394148),(1458,1013431976714764496),(1460,67074706038837),(1465,8301967182757513920662),(1466,1031427680908943508),(1469,441397847553171511),(1470,1013416029299212421),(1472,423386197889835030),(1473,1747451636101980164),(1474,1013431976446263501),(1480,56631359102998),(1481,8412706204991989383300),(1483,35738154885168),(1484,17593863929873),(1485,9445872482559229968537),(1488,35738154885152),(1490,118761350340756),(1491,562985691710398496),(1492,104465886920839),(1493,35737819299862),(1499,8560050449808729710601),(1500,1139538264443338916),(1502,15033098307),(1503,6308945987),(1506,1153045214430691535),(1508,563003285574262839),(1510,574474000741979680196495859848),(1511,58337607564899076207812695),(1512,35737819324438),(1513,391848905400557593),(1515,1040457421158785193),(1518,6979870728),(1519,170161456337575601869779096912309474443270),(1520,977389433182896292),(1521,136904701575337),(1522,140754200232105),(1523,923334691372802184),(1526,1013429776953229480),(1528,99517749035161),(1530,125358352932996),(1531,136904768684215),(1532,1013428675696337044),(1533,563017029805056045),(1534,83020040880215),(1535,563000534513369133),(1537,14905446627756126617644),(1538,139103321718937),(1539,136904768413849),(1540,136905707823257),(1541,136901479964825),(1543,74355948493288903081893908),(1544,9150593987835902230676),(1545,436896996973273110),(1546,16980385945),(1547,463924093772029977),(1548,138003474841748),(1550,1008890439305035872),(1553,121502545199184),(1555,100617059377302),(1556,14832083004),(1557,945863683820462140),(1558,262470492332655769768214151186),(1559,136905708339393),(1561,1121523862712123545),(1562,68726859505751),(1565,981897982155816976),(1568,53332421533776),(1569,563017029805154349),(1570,124809335308436),(1571,53332622811168),(1572,136903760986136),(1573,139104932520105),(1574,30830043577577798159613956),(1577,1648373545019531342),(1578,32989308690452),(1579,1071983720276615337),(1581,32038674285319895036256262),(1582,1008926177124515936),(1584,468427693399597124),(1585,56628540252207),(1587,7674732831760427630725),(1588,74357719601440902302277839),(1589,1035947774888738918),(1590,32040076413534073967444034),(1591,5839142991),(1592,454899300049502253),(1594,391847256133115929),(1595,32038895686787773938122796),(1597,68725987008574),(1598,972865490711117847),(1599,9076870067985376362662),(1600,8560329635047307403289),(1601,4612122903329531928601),(1603,135802303979653),(1604,972865490711109768),(1605,14647106646730057334788),(1606,87971199107208),(1609,423386197419933721),(1610,6107619350),(1612,139102919524548),(1613,116011228913830),(1615,53332152623121),(1617,32040297616812779986280454),(1618,139104932405401),(1619,9335065932173967360145),(1620,119860593524904),(1622,436896996973273113),(1623,1819512527936544812),(1625,463918594536169497),(1628,70126220757663846895992982),(1629,1107986125593821337),(1631,67623992074276),(1632,135802303979684),(1633,2028404388097684947838993942331398),(1634,14905446628856040955950),(1635,144296838723706290810587421937615168020501),(1637,563000534983155748),(1640,468430992873914404),(1643,74357498235990273802297510),(1645,562985691710447648),(1647,6494042131851214160008),(1648,1008890439170834528),(1649,102266461036706),(1651,1031427681043259561),(1652,105015642783906),(1653,88859885128368867582066694),(1656,815235105438089240),(1657,16980386011),(1658,1153060607593136290),(1659,1040432131384615062),(1663,104465886945415),(1666,1040432131384664214),(1667,1008906931979452512),(1669,292763115857379348),(1673,10847153946333620658230),(1674,125908712800453),(1675,490925348289396781),(1678,123708011634850),(1680,141302344679488),(1681,67074571862063),(1682,468430992404308023),(1683,58829375463477),(1684,100616253898804),(1685,1116993323036344440),(1686,9187519004478375534743),(1687,1107986125593895078),(1689,136904298651817),(1690,1121492525825441925),(1691,563009331411722260),(1693,1116971880478351369),(1694,1116976830361927800),(1695,1117016417612955768),(1696,1139534415548506272),(1698,9150337241971252297848),(1701,1139536614974103716),(1702,84122774044726),(1705,815247201072857241),(1709,99517480640660),(1712,52894268041190080233127940),(1713,35735805804561),(1716,609136625549358421578226147490),(1717,13745371906055),(1720,9187518980837935956118),(1721,76169041809058655195537433),(1722,1580799754298769412),(1723,562985691240636436),(1725,1135007721545826428),(1726,1121531562515169449),(1727,869291495843684413),(1728,9150598490336890814584),(1729,16040648841),(1732,1153058409173934249),(1733,990912325283381388),(1734,1153058410315161769),(1735,77380550659309887489966255),(1736,9445602257236074447001),(1737,127555161366691),(1738,17614360195764928077432756408097587204),(1739,53332622712849),(1741,88255274473445787856699396),(1743,37480611406061045989883941),(1744,37480611406062145702838309),(1745,35735805788177),(1749,13826056335),(1760,999919526551486614),(1761,71335183677961894102442152),(1762,1044962114592628775),(1763,302088502893881115386365616172),(1766,8744603462786767601812),(1767,2150098845719558045365482201071620),(1771,77380403053827703516528760),(1773,125355600846953),(1777,124807321936022),(1778,100066832949311),(1779,126459139006569),(1783,1035926878462746676),(1784,1035927977974374454),(1785,1035953269560516713),(1786,1026904286045216792),(1787,1153060608063275196),(1792,36876001070938071840948256),(1793,2150185501824687082370019671310342),(1795,14905446628855973773344),(1798,139103053660328),(1799,16980312211),(1800,9445777927860393476271),(1808,135252212474006),(1811,990895282853126277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c3d384770901 0x39426a886709c6 0xe43e2835f04b2 0x1f1c2a785550fb6) (w 0x155624d82588a9f 0x16544c1454f8a9e 0x3fc3ed889f0b33 0xe443ec87cd10ca)) (q (w 0x1f4c1af80390f8a 0x1d6401c87c70f8a 0x166c3e645ab8a9e 0xe43e387c506be) (w 0x16ac2be854f0eb2 0x11bc213454f8f56 0x22644f4862d0812 0x138c43f8493092e))) (q (q (w 0x3fc3ed81950a2e 0x1f243ea87cd10ca 0x1f1412c854f0ce6 0x109e1c887d90072) (w 0x11dc3e689a914e1 0x1cec03783e50756 0x109c22784690f4e 0x109e01c87c504b2)) (q (w 0x21fc2d5c463143d 0x19cc48887ab0546 0xe443ec82590a9e 0x32c6c545df884e) (w 0x1cec049806f14e2 0x65428b84690f4e 0x1f143e6885907da 0x37bc29185df0072)))) (q (q (q (w 0x24443d582a30b56 0x19cc1c887d9084e 0x35aa01cc2590a9e 0x136412c439181f6) (w 0xc844e744278072 0x109c3ed86290c8a 0x153c3398779032a 0xe601c84b904b2)) (q (w 0x155428c8a8f10fd 0x153c1bc88e50ce6 0xe43ac825909f6 0x7e60fc877e8073) (w 0x254a12cc5711051 0x22f454f44118822 0xcde3d4833710aa 0xd0c1b48d7b05ed))) (q (q (w 0x1c3d482b704fa 0xda41cb87f086d3 0x1dc44288ab70786 0x20fa1b4c0070022) (w 0x1c3d484eb13fe 0xadc1a18ad6884f 0x1ea407888548687 0x1a4432b4519800e)) (q (w 0x176c1ac804f189a 0x208c5c084971926 0x443b880ff0a8a 0x15562248daa8a9f) (w 0x96c14484270a9d 0x1ea41a187f10a32 0xf0c4cf4343800e 0x443b881dd10a2))))) (q (q (q (q (w 0x109e1a18369000e 0x1fc40f481ef066d 0x1c1a18369084e 0xd0e06f8a9e866f) (w 0x2caa1b4c0f715e1 0xc42213c5230aea 0x146631882b106c6 0xe6e4fb839b05c5)) (q (w 0x159a2a7c5ff1251 0x133c4c5456791ea 0x53458d83388b57 0xef4460414d830a) (w 0x5e409545df8ac2 0x119c2d684288caf 0x2e005881e8853 0x2fc2268c4d1076d))) (q (q (w 0xa444a34689856e 0x1a462a6893e8523 0x12da34ec5b50cfd 0x9d413644b789ea) (w 0xd9413285b903be 0x99628688ce83bf 0x2982136c36515d9 0x98c6cf4275864e)) (q (w 0xc1617782ed060a 0x221417782631b29 0x2d1c66f46e38556 0x27f401c473b83fe) (w 0x15402982f68e87 0x1db655c80388eb3 0xcbc101824505a9 0x20cc19b87c28ef3)))) (q (q (q (w 0x1dee0088770866f 0x1dfe4338d7f11f9 0x209a3d3c0071055 0x1c41447ab800e) (w 0x1f1e25e880e8f8b 0x21a429e82571b99 0x1f363318b408f93 0x1f943d6866f1b19)) (q (w 0x30d43f847cf8c22 0x1f3c06385b50f9a 0x1f363f185770a46 0x14aa0cec0cf0339) (w 0x3043e1841b8836 0x3062918577155e 0x36242e68d930835 0x106e2918577155e))) (q (q (w 0x17c01c82a916c5 0x18444e0452b8372 0x45447c82fa8b9b 0x10429585cd0746) (w 0x18442e3853b0a7a 0xe42bb8523018e 0x18444598b4100be 0x12743ab452b8aee)) (q (w 0x15dc063841b0a56 0x15dc5fb80c10a46 0xa3e696828e8183 0x3063e6847b0181) (w 0x148c063841b0f5d 0x1f344c080c10aee 0x31e29a883e8183 0x1eda23dc189062d)))))) (q (q (q (q (q (w 0x306060852b936e 0x1f34060841b18ad 0xbe4305828e8183 0x83a147c1f10c22) (w 0x2812127c24b049e 0xfcc09280cf019a 0xcb4363441b933a 0x17361b78ba88aef)) (q (w 0x35c414788451a0d 0x1edc0f887910af6 0x1f362bd89b90fca 0x1d6a3e7c96d02bd) (w 0x1f462bd8611122a 0x1eb43e9c6711265 0xe041b08e028fab 0x32bc64147d98656))) (q (q (w 0x1f6406780cd0d06 0x1f66106817915b6 0x18a43f586af0fc6 0x1fd62df88628fb7) (w 0x20360788d5b044e 0x18ec3be87db0072 0x1f443d680c10fce 0x1f463ea87dd0f9a)) (q (w 0x18443e889770fe1 0xefc1f347d18af6 0x278c55247d5929a 0x27743fb47db856e) (w 0x2cb433887af0f9a 0x21143d9480f8fa2 0x35c408a8117051e 0x1f440f8857b0f1a)))) (q (q (q (w 0x1f444ee828f8f6a 0x198c3e188178f9a 0x1f643dc483b965a 0x205c3d886290f7a) (w 0xa3c41d880f0182 0xc7c3ab40c18f9a 0x3060608817051f 0x18443e888b30fb5)) (q (w 0x30606080390af6 0xc7e308857b185d 0x16ca3e6c1ed1139 0xaec06145b384ae) (w 0x38403983a68187 0x26c5a640738262 0xbd424040e1862e 0x171c29e4131893a))) (q (q (w 0xe40788ad28fa3 0x544e183b68fb3 0x57c0b0815c876f 0x125a0aec4dd0122) (w 0x1d720b0c103078a 0x7341cd47db9792 0x14944bb880c901f 0x1d942bf87550c22)) (q (w 0x1f42406cbe30932 0x1d9c2918b3f039a 0x1d94499857f101a 0x1f6a3e8cbe30932) (w 0x1f4409f87710ce2 0x2f8c3b184990eca 0x184448a80c11266 0x16d420247d18afe))))) (q (q (q (q (w 0x205e23b8a1c901b 0x101a147c7d1051d 0x92417a4407802a 0x188a124ca4f01e6) (w 0x2f823e8c6110af6 0x2f5c0e68d69062a 0xc562918427101e 0x1e44213c96d0071)) (q (w 0x182407c7d10932 0x2b440798733101a 0x1fe43e6880f117a 0x12642bd86290182) (w 0x3ce30880390fa2 0xfd421f85b30bc9 0x1dcc14685bf0d6e 0x182c07882dd101e))) (q (q (w 0x18ec295831501e6 0x15ec3c880390c22 0x31a079c7d10932 0xe2079c0f300e2) (w 0xc7c079452b801e 0xa3c64080c081e7 0x1f44596861b01e6 0x89c18a87f4863f)) (q (w 0x18442bf8d5b1166 0x1f44079800f01e2 0xc7c3da400f8072 0x3c401c400f801e) (w 0x89e00c840681e7 0xa4218aca591341 0x1dd418fc1870ce2 0x15fe1958ba0880f)))) (q (q (q (w 0xc7c3fb45b382f2 0x20cc060800f0b66 0x26dc413878d00e2 0x1b0c5c14071851e) (w 0xcbc68b86428c23 0x3042bd8c808c37 0x1fe235bc071051e 0x1f4c3db477397a6)) (q (w 0x30400789b90ee6 0x15ec03886b7051e 0x1c606f87e0801f 0xbe2060c4d515ed) (w 0x33a44b980850e76 0x24a44ba8117166a 0x184c0078775123a 0xe206fc185056e))) (q (q (w 0x26b4283428f868a 0xc6618c8638868b 0x143c54789d91951 0xe22bdc37902ca) (w 0x28d401c46399282 0x1b406781268d6f 0x2a841a480928e77 0x1dce1fc81870b56)) (q (w 0x1f3605880310105 0x13f4366872514d9 0x26ac38847d188a2 0x13a465747d39c4e) (w 0xcac65f891689d3 0x1fd620a87be8fc3 0xd646f281110991 0x245c47e87f510ce))))))) (q (q (q (q (q (q (w 0x131c31480390656 0x19cc65487af0946 0x1ec4289851508c6 0x1f0c06288950f7a) (w 0x131e3db818f180a 0x1b3448386b31a25 0x8e4211847a8993 0x266449a80e51012)) (q (w 0x1324237885d0f76 0x63c60287bd0f62 0x19409a447b8812 0x11ec0d182d907c6) (w 0xd6c1b0835f06b2 0x4444338a8f0f5e 0x63c60287c31132 0x219c54787af1bca))) (q (q (w 0x131c27184f51952 0x30143e180c5112a 0x3ca09ac7b7031e 0x1eba23dc7af0656) (w 0x1eb2263c407195a 0x2bfc39c84c701be 0x1ed408d80f30072 0x1eb43098928898f)) (q (w 0x131a3fac0f501fe 0x137424344c7935a 0x25d42ff86231646 0x12743518ba517e2) (w 0x3cc01c84c70eae 0xf8c2b687b8898f 0x296424284fd076a 0x1254376846d0c8a)))) (q (q (q (w 0x1ec44ce89f3092e 0x22b41e184090f7a 0x1bb418a8a2c8d47 0x10243de87b107e6) (w 0x217c2288948862b 0x5e419586a3062a 0x22b426e84070f5e 0x5e45a8800f0f76)) (q (w 0x296218ac4070f5e 0x61455e46a38f62 0x113c0538739011a 0x1ec435184e50a12) (w 0x19407c84090f7a 0x1ebc1958179070a 0x1c44092812b080e 0xc5406580ef01ba))) (q (q (w 0x29e20387af02f2 0xedc57b88d10e21 0xfe41fa80e509ba 0x1940538757093a) (w 0x1ee42b683e0862b 0x121c1d583b50786 0x1eec18a80e509ba 0x29c3ab849d001e)) (q (w 0x29e3e184c70f6a 0xffa071c0e30071 0x28a401c43158656 0x342c3e38c34876f) (w 0x3cc641893b06b6 0x3c3dd87b10f6a 0x101c3d781790196 0x131e3e180e50eae))))) (q (q (q (q (w 0x138c59a88a50f59 0xaee15d803889cb 0x12741e884e50265 0x5ec0bc87390eae) (w 0x1134220850702e6 0x1f0c25c84b31952 0x131c05384070f5e 0x7e409c44b389c6)) (q (w 0x5e43ab849d164a 0x101c3d7877502e6 0x14dc0ec41f98072 0x17fc30681d98c46) (w 0x4c4124888f090e 0xbd2098c039093a 0x17fc243824903b2 0x76601c84810c1a))) (q (q (w 0x4c43ab87f513d1 0x138c00787bb0072 0x1a1c32483f28493 0x3e456d8657019e) (w 0x2d4428384bd0836 0x192437642f582f2 0x106c07c82f514b2 0x5e45a88507097a)) (q (w 0x1ef43d8849d0eae 0x14de20387af09c6 0xfcc51680cf1a15 0xd8425d84bd0d36) (w 0x1ec41a28c8306b6 0x1ebc0bc842b0f7a 0x12f420d46a3880e 0x5e43518b510a0e)))) (q (q (q (w 0x1ebc27187bd0f62 0x342c2e446a3880e 0x1ec41c0838504be 0x172620387af0f7a) (w 0x1724404c4bb0a0d 0x138c20387af0656 0x2e9a2e4c4e3188e 0x843888b151bca)) (q (w 0x21c41f9869501a2 0x124c40485c9016e 0x1ebc27187bd0f62 0x10ac30685ff080e) (w 0x11b423c86a30eae 0x1ca2e4c7b50902 0x5ec39c8c6709ca 0x1a8c3ab85c902e6))) (q (q (w 0x11e4654844d0882 0x14dc243848108ee 0x1f0c3ba84b30492 0x131c05384070f5e) (w 0x17dc30d40738f6a 0x28040188b348493 0x1ce40c2809b08c2 0x8e41c28281050a)) (q (w 0x1ec421586e9195e 0x12f425d87750f7a 0x1eec20387af0cf2 0x3d44a24031801e) (w 0x1d5c17a841b12f6 0x32a440b8145093a 0x19e41ac8de50062 0x1ebc3de87b1135a)))))) (q (q (q (q (q (w 0x1eec25e84bb080e 0x25ea018c7b5001e 0x229409487ad01be 0x1d5c20387af135a) (w 0xa164568a5881bf 0x4c43ab87f501bd 0x29c01880df8072 0x12e426387b500e6)) (q (w 0xcac06f40318f86 0x1ed420387af0062 0xc63e184b9098e 0x32a4540803b01c1) (w 0x121c40b87110fa6 0xb1424e80d51126 0x5e40fc87390eae 0x12e4018817302f6))) (q (q (w 0x1cc05384070f5e 0x1f0c4d78031898e 0x2c22039c4070f5e 0x1cc01c81331632) (w 0x1ce40b984c7093a 0x1ebc0bc875702f6 0xc60188345080e 0x1f3a039c9710071)) (q (w 0x25c38840a781e2 0x92c12b81710112 0x5040a1833906ae 0x1dd40ab815f0c96) (w 0x9c40b44089811a 0x14c14f814302b6 0x1c4404b8abd015e 0x2b5404480ef01ba)))) (q (q (q (w 0x1342029c08d0eea 0x3702044c49b01d2 0x68407a836f09ea 0x376003885681ab) (w 0x37e1e1856f072d 0xe1448b823b197d 0xe2070c32913ca 0x71401c40e9869e)) (q (w 0x4c6437803881e3 0xe20adc2db0071 0x74401c417185be 0x74617f8038838b) (w 0xe20fcc2dd0071 0xb8c01c424b85c2 0x3b6076803884af 0xe206dc0db0071))) (q (q (w 0x39c01c40d781ae 0x72e0e5803881cf 0xe214fc2b70071 0xcf401c42b78572) (w 0xb6e19f80388573 0xe20e6c1cd0071 0xb140ed41d383a6 0xb76162835683b7)) (q (w 0xe216fc3530071 0x255c01c42e186a2 0xbd6494803885c7 0xe217fc5d90071) (w 0x27ac01c433d923a 0xd164ba8038867f 0xe21a7c9130071 0x280c01c4351940e))))) (q (q (q (q (w 0xd5e4fd803886a7 0xe21cbca4d0071 0x296c01c444d8f12 0x131e46a80388967) (w 0xe2268caa50071 0x2dd401c44e592c6 0x17265a580388a6f 0xe22ecc8150071)) (q (w 0x159401c42b5856a 0x1a8e45580388acb 0xe2388cc330071 0x9f401c47898f36) (w 0x1e6e660803884fb 0xe23e1cc870071 0x282c01c46d38da6 0x1f4e67880388f9f))) (q (q (w 0xe23faccf70071 0x22f401c480d9a0a 0x20566738038901f 0xe213cc2790071) (w 0xb146e1483b9aa6 0x9461288038908b 0xe21b6c2c506d9 0x8cc01c4855946e)) (q (w 0x216652380388467 0x21aa35cc6b90071 0x22a401c485f858a 0x4fe162813e90c7) (w 0xe218bc2c5062d 0x24f401c48659546 0x17e02f803890d3 0x10ea3a0c2c50e81)))) (q (q (q (w 0x2cac01c443b858a 0x21be484803890d7 0xe2008c0110071 0x1a2401c481b9036) (w 0x1dee3bd80388d13 0xe219bc3370071 0xe6c01c454f8a9e 0x30e06180388737)) (q (w 0xe21a1c3430071 0x29c01c407180e2 0x14e16280528073 0x6543c686730521) (w 0x219c21c870c814f 0x1c6a148c6290cba 0xc7a162c117022a 0xae4125470d8f1a))) (q (q (w 0x126c4124871856e 0x15de1928576904b 0x1c7c34182cd0b45 0x271c34086c51362) (w 0x15340f182b10aba 0x227c2dc82f105da 0x78e2b788671486 0x23f4101862b1189)) (q (w 0xc3c4ea84968b47 0x1ecc127833e8d03 0x45408b8ce9179a 0x93e0f887f504a2) (w 0x227a128c6671735 0x1c3c279433f9256 0x17e432f84ad0dd6 0x19f462386ec8ccf)))))))) (q (q (q (q (q (q (q (w 0x155a387c0cf023a 0x20cc1e687e30bae 0x20fc445842e879b 0x175e00387f1100a) (w 0xaf417d43cd879a 0xd941e6471f846e 0x18040b843cd86c2 0x1f3623487cc8f67)) (q (w 0x80610b8201041d 0xa1c04a84570051 0x330c1948ca28053 0x137c41940958296) (w 0x2b2c18e414b8656 0x1fd6548869a88af 0x5c243fc0a7104d 0x127c3da488b8552))) (q (q (w 0x25ac17f449f9062 0x24e43a242ff8aca 0x24c45d381dd02f6 0x20c41af849f104e) (w 0x188a17fc83105fe 0x46c17f85fd1892 0x20c217fc8310b0e 0x2d74560449f9812)) (q (w 0x17fc30c818301ca 0x1fdc41882ff093e 0x20c42c3889a85ff 0x11e456042ff85fe) (w 0x20c465288328bfb 0x302c41842ff85fe 0x23da17fc2ff0fc6 0xa8c0cc8d911b1e)))) (q (q (q (w 0x8063c182008c47 0x1e3433885870c45 0x188e418863b05fe 0x20c417f878d04a1) (w 0x80453d862284a3 0xa8c338858711ee 0x184c17f800f0f1a 0x9444198831093e)) (q (w 0x8063da82ff031a 0x946133826b1249 0x14da135c2bb11b1 0xbfe19087b501c6) (w 0x25ac1408583042d 0x2aaa24fc1cd0aca 0x38c19e82ff06f2 0xbfe3da849f039a))) (q (q (w 0x38c14785370f69 0x1fda17fc2ff0fee 0x134c3d5414b8296 0x11e423b8226867b) (w 0x68c2a68906844f 0x324c49f8a8905e6 0x24bc1b284bd0976 0x13ac17286af18f6)) (q (w 0x21e4329449f81fe 0x13ac07f8c93127e 0xbca2b2c0cf0a6f 0x6ac63642f389d6) (w 0x1ec43de8dc70482 0x18a43228203082a 0x1ac2311c8990b6e 0x8dc12d866d0d7a))))) (q (q (q (q (w 0x13540c481590286 0x15bc2ae85310f6e 0x1dd43de80df0786 0x74c19683250f62) (w 0xde4190847b04ae 0x74e3dc842f0656 0x17c2ba80590f59 0xd7c2cc84048a63)) (q (w 0x74c2d1459981fe 0x13c43d887bd0f3a 0x74e2178c351132 0xcb462d8b210aa5) (w 0x12442f9846f0c46 0x74c32c83c3007e 0x15143de836106b6 0x74e21786290b32))) (q (q (w 0x2c842d1855d0cd9 0xf0c27584f10b72 0x15140e98867113e 0x74e21787b10f7a) (w 0xc84195853110a9 0x12460e987bb085e 0x1ef40c484d50b46 0x1edc278842f0f62)) (q (w 0x13a41c0459989d6 0x15ee339857a89d3 0x376c30a852300f1 0x188e4ed8ca880f3) (w 0x135427b8189060d 0x143e2878622860f 0x39409a8a2f1bb5 0x4d618387b509f6)))) (q (q (q (w 0x1ee46ed820d0fa9 0x74c10187bb14a2 0x1ef409a87570922 0x10240c480c50f62) (w 0x2e142718a8b0c5a 0x18a41838ca908c6 0x15ec3d787b5085e 0x3946d18756818b)) (q (w 0x11a440b87390196 0x1ebc0c480c509c2 0x27943ea40c58af6 0x80c1ad8599082a) (w 0x97c31481d311fa 0x1d5c3d887bd06fa 0x1ed421780c50936 0x18a43ea41358f5e))) (q (q (w 0x148c42285e4860f 0x16843dc857500be 0x167444c85b5060e 0xd6c2cc87bb082a) (w 0x348c0e988fd0406 0x1ce42348de50c52 0x1ef409a838502ea 0x31424d87570f62)) (q (w 0x4d63d787b5085e 0x1d5c09a859910cd 0x1ed421780c50936 0x11f43a041358f5e) (w 0x16740c48b2f13ce 0x1d5c00382030a62 0x1ebc3da842f0936 0x4d46ed8b2109aa)))))) (q (q (q (q (q (w 0x62426a8491018a 0x31424d87570f5e 0x19cc4e741358f6a 0x4d40ca83210eea) (w 0x124c07f836686fb 0x241c3eb846f0dba 0x10bc1bc88990923 0xf0c1df87bd0f62)) (q (w 0x13863158c6c8927 0x18a432284150926 0x126c3ab837d0406 0x1ef43d884fb085e) (w 0x1ed406283bf026a 0x1ec43de84e08927 0x18a4322841509f6 0x1cac37f82d08a63))) (q (q (w 0x1dd453686730e86 0x1eb429884fb0f62 0x10540b28363061a 0xdf410186290c8a) (w 0xde4217849b0eae 0x1ed41e183bf026a 0x13843164165818a 0x10541df81650926)) (q (w 0xdf410186290c8a 0x1ec427d87b5085e 0x1ef43df41658f7a 0x1c0a186c4fb0f62) (w 0x3fc25f83670dae 0x1054186862d092e 0x13ec24d87570406 0x19140b288bb06f2)))) (q (q (q (w 0x31409a862906fa 0x179a062c7b5085e 0xa7406a842b17da 0xc0c2da87ad18da) (w 0x31444c83d9092e 0x59445d8673061a 0x191420a859d0eea 0x10bc1be82030c52)) (q (w 0x1ef43d884fb0f6a 0x18ac18640c5826a 0x191420a80c510ce 0x10bc314837d0406) (w 0xc9c32240c58f6a 0x241c25d849103ee 0x1ec43de83790786 0x103c433830b186a))) (q (q (w 0x10bc0d184eb0c52 0x241a06ac0c50f6e 0x1ebc49b81d30976 0x1ec43de81a301aa) (w 0x13ac207830b186a 0x10bc31480c50f6e 0x74c324890681ab 0x30d43d887bd02f2)) (q (w 0x18a4275840f0616 0x1c3c1684135885e 0x15a403c41658db6 0x114411a8ae50f76) (w 0x1ebc3b681650856 0x17dc23780fd026a 0x24fc48f84970f5a 0x16d4150840f01aa))))) (q (q (q (q (w 0x1ef461a862909d6 0x3143db842f0f62 0x356024868680f3 0x1344504891b0f75) (w 0x1edc071834519d2 0xa7c3ba842f018a 0x4d63d680790eae 0xa3c15b829d0719)) (q (w 0x219c1ac818d0262 0x10bc3ba87af09d6 0x1e43ab80c50f6e 0x1edc21781351792) (w 0x119c0294131818a 0x1414264405389ba 0x1dca09ac9070ade 0x376c2428d150772))) (q (q (w 0x10ac637846d085a 0x156425c84bb026a 0x2946cb87af08b2 0x60c07287b10f7a) (w 0xc2c61a80790eae 0x26b4314840f10ce 0x59621780c50f6e 0x16ac55080f50299)) (q (w 0x10ac1df8ca9092e 0x1d5c0c180e50eea 0xc244cc414d80f2 0x27c442e8bfb0c8a) (w 0x53409a846f0976 0x4c43d887bd00a6 0x30d403c87570306 0xd64314840f0616)))) (q (q (q (w 0x10bc06287b710ce 0x3143db89ad0f5e 0x4d2029c1650e72 0x12ec20788670f7a) (w 0x4c4314832b11fa 0x3143db8c350616 0xc1a09ac7b1085e 0x17dc597861b1bb6)) (q (w 0x4d411a81a90f76 0x245c25c859d0e82 0xde419588fd1516 0x18a4185840f00a6) (w 0x1ec43de8183135a 0x3143db842f000e 0x1e43ab80e50262 0x2a543fa40538f6a))) (q (q (w 0xe1425e84bb0482 0x23f448b81791a46 0x202203cc6290656 0x94432e40c589ce) (w 0x4d626a81d88263 0x89c1e1899708fd 0x113c231875712f6 0x1454288818f0326)) (q (w 0x1ed400787bb142e 0x14c3e0866f0932 0x4d20b2cc29029b 0x1ebc0b2847b0656) (w 0x14c3e08499080e 0x14d4269814c826b 0x4d602987c1026a 0x137c3da843d0795))))))) (q (q (q (q (q (q (w 0x1f0409a87b70062 0x112c2f0413580a6 0x169c21e8e0d0882 0x1f0433181350b02) (w 0x5363da83cb00a6 0x4d427b81890a1d 0x53401887b70932 0x1edc33780530f82)) (q (w 0x14c3e0814d0062 0x14e11d89188063 0x62a09ac3d30701 0x227a0a6ca6304ba) (w 0x12c44241658b72 0x17c45ff404b924a 0x76627686ec83a7 0xc214ec1b919a1))) (q (q (w 0x13dc22f42898512 0xc2600386548543 0x20c2186c7a50499 0x1e9413b437d93d2) (w 0x1e840078c6a84ef 0xa8c43b82948773 0xa561848031061a 0x1e22184c44318d1)) (q (w 0x14e4401430d8cd2 0x1e842318958877f 0x134c3348761178a 0x126c5e9876e87a7) (w 0x2f921e9c53907a6 0xf4c41886650932 0xefe14a83bf061a 0x290c333863115e1)))) (q (q (q (w 0x334405081bf06be 0x31c427d82e50d5e 0xaac1ae851f105a 0x2862b882950aae) (w 0x1a0c2e78cc50625 0xb9435788851486 0xec41af83d3905a 0xa542ab835d0142)) (q (w 0x15c4155851f0152 0x101e30288d28143 0xc8407288610936 0x220a215c59d05a2) (w 0x32c269849b0cd2 0x11c40a7859d0856 0xc3415580a10ec6 0x328a050c3bf0f8a))) (q (q (w 0x30543b1442b8096 0x1014313878a885b 0x24c40258ca304a2 0xc8419184d906be) (w 0xa542ab82ab18e2 0x12c1e94251905a 0x24c4555835f04ba 0x10b412882d1019e)) (q (w 0x155c15582e50142 0xc341df87c5052a 0xc4050c3bf000e 0x208422083d084a3) (w 0x5bc0a2814109f2 0xd94098416f82d2 0x203c35b88208263 0xa7c3d28c27084e))))) (q (q (q (q (w 0x9f4695429599fe 0x1d44104295852a 0x131a186c03100f6 0xf4619083bf81e6) (w 0x28ca1e9c321098d 0x22d44a682d90346 0x7ec25c859f06b6 0x3cc1e988fd0406)) (q (w 0x8342a2876b000a 0x1d74314805f0ece 0x10b41e88d22885b 0x1d5a1e8c6290eba) (w 0x1d541e88569049e 0x16dc4768dc6849f 0xf46314879d041a 0x1d9c15ac2b50061))) (q (q (w 0x1447e88bb07a2 0x1d741e1855d0ed6 0xf4c12787690ade 0x1bd4034424f81e6) (w 0x13c421b40698dda 0x1dc21e8c2d90b6e 0xc2127c007049e 0xfb401841c98392)) (q (w 0x160c01843d38a46 0x10b62ae8aca87db 0x1914190832b077d 0xefe314836f0eba) (w 0xcac127c24f0ec5 0x13fc636442f8eba 0x10bc1c08203082a 0x227c2db83bf094a)))) (q (q (q (w 0xd643b5800510ce 0x93a1dfc36f0eba 0xefc3ae8005017e 0x19121dfc36f06b2) (w 0x2054018442f932a 0x7c60f88030886f 0xf941ee802301a9 0x11061af80be81ab)) (q (w 0x110e07b80fb0ced 0x112e1b287ed1805 0x28203fc07f0061 0xc2050c0310596) (w 0x13400644519896 0x119e331878888bf 0x76c01e80411831 0x52c45c864f035e))) (q (q (w 0xde4331800f0642 0xf623380310b0e 0xc462589190fc5 0xf60dc8467007a) (w 0x176410781eb0e35 0x8cc42c860119c6 0x198c3c6861f00e2 0x34d41a0414b8b0e)) (q (w 0x23fc06581dd1726 0x193c2d683210f96 0x10f42fd85ff1112 0x161c331878d12ee) (w 0xf426f814b0556 0xf60188c4b0fc6 0xf40a5c70d0fed 0x6be1658030807b)))))) (q (q (q (q (q (w 0x2ab2119c57d0061 0xfcc274857714c6 0x5ec0b380c50dd2 0x72c01841678c52) (w 0x85e10b80308397 0xc2078c0f10061 0x1614018407780ee 0x7ce0f980308597)) (q (w 0x7e20e6c1cd0061 0xd543cc443d8c16 0xaee15d817088df 0xc8456640d781ae) (w 0x21a4071827888e3 0xc213cc0310236 0x35f401841ed83da 0x13c416c8a3288f7))) (q (q (w 0x10be21787ca88ff 0x20920d6c1ad0061 0x84c018449381ca 0x131e21c89988427) (w 0x13262f8897f080a 0x12c1a3c02b068d 0xbe40f4842689c3 0xc2274c29f11c2)) (q (w 0x45408b873104fa 0x25c464803089ef 0x38c24d8bf889f3 0x1d641a28ce88a0b) (w 0xd4441d450f853e 0x39c09780350f66 0xde408d802702e6 0x236c39940e78222)))) (q (q (q (w 0x38c097854f0a1e 0xbd2288c11b004e 0x5cc28845158c26 0x39c088850506f2) (w 0x1d2c48d874481cf 0x44097817b00fe 0x134440681730da6 0xde408d8027053e)) (q (w 0x144607380e30222 0x143c1ba809902dd 0xa7c26885110e9e 0x14141bc811b004e) (w 0x14540b9812f02f6 0x39e08880e701c6 0xdd454d811703e9 0x13443c784850f66))) (q (q (w 0xa7c26a80f310c6 0x238c018416f8bfe 0x141602a8abc83eb 0x7e41ba84e90061) (w 0xa7c079886309a2 0x5e43a3416f82de 0x5ec3b244e98e6a 0x284c3db450f82ea)) (q (w 0x109c0e2880f0e66 0x1e440e8835119d2 0x9bc22680aa8a23 0xbe4268827d0132) (w 0xd4c0e2808519d2 0x341c13ec0ed0157 0x14463c8829f0a22 0x1ecc19080411855))))) (q (q (q (q (w 0x17fc68380ed00e6 0xbdc13784b48083 0x206c6748427089a 0x3b41a981c50f86) (w 0x1d6425a4073853e 0x1e3c14983750e66 0x104039829f09a2 0x1e4428887ab107e)) (q (w 0x13a41bc824f02f2 0x5cc0b780e70a1e 0xb8c46b8a188083 0x36c213808b0e66) (w 0xd44674837301da 0x184c1db851505fa 0x1ce14f8791107a 0x284c50c8a4905c5))) (q (q (w 0x1f4c21384e50116 0xbf41a88ce901da 0x1dbc30983b70a2a 0xa7c0398179004e) (w 0x13a4020817306f2 0x2aa039c0e70a1e 0x1dbc3e987310c26 0x9f2055c29f004e)) (q (w 0x1e4441e8d070c26 0x45c08a80ab02f2 0xa7c28784e900e6 0x104073817306f2) (w 0x7a413787cc80e7 0x2b2055c099022e 0x3b41a98085089a 0x12dc6958465052a)))) (q (q (q (w 0xbe464d85fb0c26 0xa7c1ba80990156 0x2b614f84d08157 0x233459e808302c5) (w 0x3c30982e302a6 0x1e9469484690cde 0x2ac05680130362 0x39c0b9829f022e)) (q (w 0x13da041c0730082 0x19bc4df40ab81ce 0x5d43a780ad8c26 0x1cc02080830156) (w 0x2ae0f780308107 0xbf407680db003e 0x5d43a786130a2a 0x54e0418041053e))) (q (q (w 0x145417e80ab0fa5 0xa7c0a9876f0c26 0x39e041804101ce 0x2cc40ff8a270a09) (w 0xb8c234866f1a66 0x388417e8351084e 0x5cc14f800f0c26 0x54e073808300e6)) (q (w 0x1d6469f808d1579 0x25c0e08ce91402 0x1e820b1c4690f4a 0x7fc25b8ad5011a) (w 0x1cdc14a85fb0bfe 0x11a40e887cf05ee 0x203c410416f82c6 0xdd46748427038a))))))))) (q (q (q (q (q (q (q (q (w 0x54c3d2816302de 0x104039808301ce 0x33fc018404182e6 0x20e07882e280e7) (w 0x53a073c3eb09e5 0x1c8a0a7c59f0822 0x197443385b90b6e 0x36c0ac41538c52)) (q (w 0x1c3f141638282 0x1e94625877c82df 0x70600383cb04a2 0x171401885870bc1) (w 0xe8c116800f0cde 0x19cc0ca80a283df 0x1a0438b835909c6 0x1e642be80590b36))) (q (q (w 0x46c07f80df0232 0x28e38d8729045a 0x297c24d86730a35 0x46627d8755004e) (w 0x208408c80a30061 0x107c1fc83f503de 0x28e1d184210832 0x2a2c1f383c3060d)) (q (w 0x46427885a28233 0x232c10682031a46 0x18a427d88430f02 0x1e9208cc0310ae2) (w 0x1c240518119015a 0x1c6438984090732 0xe8c38d83b50382 0x2b610880308147)))) (q (q (q (w 0xeec1f685cb0745 0x28c1dd41198146 0x23720e0ca0d0147 0x1c6446583ed15ba) (w 0x7be1d18781000e 0x7bc3d284990381 0x28c1d181190e36 0xc45db83e08147)) (q (w 0x158c54e83bd003e 0x6cc54d83ab0752 0x46605187330746 0x225a0e0c5870061) (w 0xc423780270afa 0x2aca116c3a303ff 0x18a42758a91018a 0xe2c6408728818b))) (q (q (w 0xf841e187990afa 0xea40c880b300ca 0x2fd401882a30746 0xeac54e801f0846) (w 0xeec0518733045a 0x167c06241918e36 0x6ac54b824104be 0x1e040bc88cb04f6)) (q (w 0x1c2400387190322 0x1c4c1d183ab0732 0x1c6c0518733045a 0xa94037801e818b) (w 0x6cc54d80650422 0x1e940188587045a 0x1cba0c8c3a3018a 0x3143d2800f1142))))) (q (q (q (q (w 0x31638d81910746 0x1c4c007856d0e5d 0x2d7c3be4191818a 0x20846f980311902) (w 0x8b406285690322 0x28c39983a30e36 0x232c50d8716818b 0x1c640d980310406)) (q (w 0x16741d48a9b1772 0x15a406283a311ba 0x1ea46a580308323 0xa6c05c80d4845b) (w 0x12ec3e882c907e6 0x16744978203097a 0x1e1c597862909da 0x14943aa835508de))) (q (q (w 0x1ca424f871a81ab 0x2cbc08c859d0c2a 0x3140c88a9b0aea 0x1a1a08cc0a30e66) (w 0x3340678a591286 0xc841f986ed0496 0x24bc10184bd0976 0x16740658629046a)) (q (w 0x35408c872f036a 0x28c39980c50322 0xe641d58a9b0746 0xfb446e40d58e12) (w 0xe8c06280d50233 0x24bc2ce811881ab 0xf9208cc0c50746 0x844032812b0a06)))) (q (q (q (w 0x4640188583054a 0x2a7400f81b31536 0xeac0c880c50746 0x3540ff80a30e66) (w 0x2a6c1d4822d0746 0x1cca051c0c50746 0x312c3948cad04a2 0xc438d85c30f4a)) (q (w 0x28c0db80270f02 0x46c0ff40c58e32 0x1e9436f803081ab 0x31638c80c50b86) (w 0xc208cc719049a 0x1c6c00387a1194a 0x3141fb840307fa 0x119c3d041918e32))) (q (q (w 0xfdc1fe8403000e 0xf2a0dac719018a 0x32b439941b790be 0x312c39489c50932) (w 0x1c3d081b5036e 0xff41d380a30752 0x1c6406283f70806 0x64439881190e2e)) (q (w 0x32c4ef40c58e36 0x64628784e88233 0xa820dac5930875 0x16fc02d41b78326) (w 0x7fe2c686f680b7 0x241a108c5b90a5d 0x1634390422d8b1e 0x536130814c8483)))))) (q (q (q (q (q (w 0x348a127c4a312b9 0xf241e8425f8c52 0x9be2b783ae84c3 0x1c1213dc5710d31) (w 0xfbc417427d8a3e 0xa5614b80308527 0xc214bc2990061 0xa8c01841c7838e)) (q (w 0xa6e2bc80308533 0xc2150c2a50061 0xa2c018428d851a 0x1f603e80308517) (w 0xc203dc07b0061 0x824018407580ea 0x7a60f480308413 0xc20f5c1eb0061))) (q (q (w 0x81401841cf839e 0x83e1078030840b 0xe02018c2150061 0x14ea10ac3830f2e) (w 0x73429f42a387da 0xb2614c8030854b 0x2a12183c1f10ac5 0x353409743518b72)) (q (w 0xfb429f43538e62 0x1ca449f873286ab 0x189430984990786 0xff420183b90c3e) (w 0x70438d81b107ee 0x18e449d438b9042 0xe8e0d883a70146 0x1bb40658a590cad)))) (q (q (q (w 0x12e425e85b7090a 0xe8c541893b186a 0x1ccc38b817916a2 0x1c6c1c5866f0ce2) (w 0x28c06287090732 0x100c1dc83a70372 0x20840d883f707fa 0x24641a387ca8717)) (q (w 0xebe4f9871a8747 0xeba1dbc0b90d1d 0x24640df83b70746 0x147c15580a90f96) (w 0x3121d1c11b0ade 0x121425c84710c8e 0x1f8438b829901ca 0x6e40e4859d074e))) (q (q (w 0xfb41aa853b0362 0xebe06283a90146 0x6643bf84eb0e35 0x31419587170532) (w 0x1c6c25c8558876f 0xee61d380a3090a 0x7e00f845901ca 0xc9c1db824f0d35)) (q (w 0xfdc05187090732 0x2b841a8820b07fa 0x18a411a851f0ae2 0x93e1d78713018a) (w 0xe8c394891b0e35 0x1c4c062872f049e 0x76c10b424f875e 0xee422780b30116))))) (q (q (q (q (w 0xa8403f80e5032e 0xebc1278233003e 0x7c49a8732803f 0xd4a00fc0a301aa) (w 0x1fc09780f51826 0x1ccc4b28c3b0306 0x120c432849b0972 0xe9c1fb840307fa)) (q (w 0x38c38b80270e36 0x46c051801f04f2 0x9e1f682a4803f 0x256a06ac615060d) (w 0x3c23783a70146 0x7e08d801f1042 0x7fc701803f1299 0xab412f81a9116a))) (q (q (w 0x91431e84150bee 0xc5469b82d105aa 0x31438483990656 0x65e38d801f0e62) (w 0xdbc0edc2990729 0x1ca2122c7cb0e52 0x1cc41ac836f18ea 0xe4a127c71b003e)) (q (w 0x914183c3210532 0x1c5c0ca8673049e 0x299444c4197832e 0x2aec27183210406) (w 0x31423482a703ae 0x2ba42f342458ce6 0x138c44c85b50726 0xc5633980c50a2e)))) (q (q (q (w 0xc5422e8463150d 0x93c12287730532 0x9160cb81a10196 0x25842e9834b0e5d) (w 0x6c40d9853f0a82 0x914242846d074e 0x28c33981a1088a 0x65c065871b0752)) (q (w 0x5d45778e068363 0x32bc0a980be8367 0xcac47e8203082a 0x834151871282a7) (w 0x167420a86ff02a6 0xcac31488fd0406 0xe640cb81b10e2e 0x3141d480a30e12))) (q (q (w 0x1c6c00f873109f6 0x220430d415389aa 0x1b644be86bd01fa 0x18a4067853706ce) (w 0x65e27588670616 0x65c458877918ed 0x13ac433830b0bba 0x1cc438d81530e66)) (q (w 0xe6438480c5003e 0x1e1407e8880832f 0x32c60841b185a2 0xc8447e84b90362) (w 0x1c4c0de81bf071a 0xea4051829906aa 0x219c1ac830b0c2e 0x1c2438d84eb030e))))))) (q (q (q (q (q (q (w 0x54c39980c50732 0x65c0dc801f0e62 0x388440c41978e2e 0x1ca407a81870c26) (w 0x7c398893f092e 0x13ac007872f0786 0x70430f41b18e36 0x6c441041bd8ce2)) (q (w 0x54c3998717032e 0x314384839900f2 0x7c39881530e66 0x19fc129820e82a7) (w 0x28542da81dd0bc6 0x1c5c14c8671186a 0x7040138713195a 0x31431d83a90146))) (q (q (w 0x1cc4007872f02a6 0x7043124197803e 0x1ccc0d8c4990cde 0xe2c1714197832e) (w 0xe9c201860f0632 0x1ca414f861310c6 0x31431d83a9032e 0x54c410801f0e62)) (q (w 0x298c20941978e36 0xac413384c8848b 0x65a127c2ed05e2 0x22cc1d242538ae2) (w 0x8cc1d4861501aa 0x19cc0ca81da81ab 0x1641ac87330e2e 0x354394859b1902)))) (q (q (q (w 0x7c398871b0466 0x3fc45b88c081ab 0x65628f899b0786 0x1b3c1f9869301a5) (w 0xb1c1f18af31652 0x22b457082cd032a 0x54c38483990786 0x94c06a872f0a3e)) (q (w 0x1c6c062801f0e62 0xf6421a8490803f 0xc2c61a893f081e 0x18a42758bc918f6) (w 0x1014106824e818b 0x1c4a069c62906be 0xea40a98027003e 0xec60c401f8146))) (q (q (w 0xa840cf8a0e8147 0x31320cac08501ab 0x93e02783c30e76 0x94e0f882330159) (w 0x21c14a807b0165 0x1ec3c78718810f 0x64c05980af012e 0x2be055801e812f)) (q (w 0x184c6f182f71366 0xa8e1f685e48327 0x8da163c5b706e1 0x150a166c297051a) (w 0x17aa171c5a9076a 0xc5614c867307da 0x2df218cc2031065 0x44c00f434b80fa))))) (q (q (q (q (w 0x1dc21a9cc89026e 0x182c3a64355800e 0x3d417b82fd06b2 0xd9e30a81f10712) (w 0x1774168802b0385 0x1aac35e8327055a 0x12402681268713 0xcac47481588093)) (q (w 0x42c00f404d8642 0x51c160438b821e 0xb060e58688828f 0xa6c29181cf117d) (w 0xe561338ca2839f 0x2f9a1a9c90106a5 0x1dc67043998542 0x6b21d1c133026e))) (q (q (w 0xe8c0878c1d19c2 0xc2087c49d0306 0x6b617b82fd03aa 0x85a0eac1e9046d) (w 0x4340cb43a3852e 0x102c37a410d8226 0xf8c1668b3a8227 0x16d44e380470606)) (q (w 0x28543ce820d19d6 0x167412083c30c52 0x1aec636892f1886 0xf0c594855d07e6) (w 0x984314879105ca 0x20e440583790cea 0x43c41e87ab107e 0x10142ad826e808f)))) (q (q (q (w 0x18a402387e506be 0x43c41e87ab107e 0x9bc173889e808f 0x20fc3f287ed0786) (w 0x9e4087883d0f56 0x259a173c0470ff2 0x4bc0328209040a 0x2ac3798ce1106a)) (q (w 0x4446f182f703ba 0x20f41e1818d06de 0xb9c02387f9021e 0x11e087883d0ade) (w 0x7c4405852d017d 0xa7c65d4205906e 0x11c41b81f10c2a 0xb9e0f88a228413))) (q (q (w 0x82410287f9106e 0x20f43d5883f008e 0x2740b44205821e 0x1f24300836b046e) (w 0x11e40a081470192 0x39409780770e66 0x63414d81cf183a 0x1e4440584410ff2)) (q (w 0x1eac41f82050fca 0x20dc291810f107a 0x1840f7409d808e 0x73415280d70f66) (w 0x9e4291829b039e 0x1fe420285b501c6 0x20dc314809d04f2 0x20fc10287e5008e)))))) (q (q (q (q (q (w 0x186087883d0f56 0x1a0c0df83b10a65 0x202c03088351246 0x1b0435a86c5008e) (w 0x1fb441c86290262 0x1eac41f82050fca 0x20d42b8810f107a 0x276087883d00c2)) (q (w 0x18a42cf88b514d9 0x8da0a3c6c70e5a 0x50c047838d0512 0x1340af873306b2) (w 0x10c02580e51356 0x80c25c8321013a 0x20e43c881470c82 0x4c43f68061106a))) (q (q (w 0x11043fc818d0c52 0x1eac41f80471016 0x8143f2810f107a 0x1e8c0df8a7c809b) (w 0x17cc24b822b0ae2 0x1340d484f10346 0x18441a88390d82 0x18a409882ab0fda)) (q (w 0x20fc10287e51016 0x136087883d0f56 0x13c4520804b17bd 0x1341ec8363064e) (w 0x18a441c880b0556 0x1eac41f82050fca 0x8b2026c10f107a 0x101411084010b3e)))) (q (q (q (w 0x97c4cc409d8c52 0xd7c314855b080a 0x18a42ad8998828f 0x27c62e41a989e2) (w 0x8dc0478091003e 0x57c0ac81450286 0x3172047c79102c6 0x51400f809f09ba)) (q (w 0x8a2048c16b0282 0x5b40aa8377084a 0x5fc01080a50122 0x167c1f986a70d0e) (w 0x5ac04784b9125e 0x34c1c180f50206 0x38c0d4825b14a6 0x2740a383210306))) (q (q (w 0x290427184ef09e2 0x1fe41af88a3080a 0x18441a804d04f2 0x18a402382050fca) (w 0x20fc08d88391016 0x11e087883d0f56 0x1360f882330061 0xb6017802d1161)) (q (w 0x2b62017c32718a9 0x65c14a808b00ea 0x1860c2878f1402 0x83a047c1ad0425) (w 0x592048c2f904e2 0x162c3ca409d86c2 0x271c32e83711132 0xfa04fc6290a3e))))) (q (q (q (q (w 0xa6447d403f89d6 0x8dc0788216821f 0x303a0a2c1eb00aa 0x7b444e414781ea) (w 0x2c5c2f141558466 0x16fc0aa828d0a3a 0x6844f741638466 0x5160a2820e82cb)) (q (w 0x7400c8015003d 0x5200cc45d002b 0x16c4fc401d93b6 0x148c11985bf03da) (w 0x2020b5c29902ca 0x85c107803703e6 0x8cc29181cd004e 0x16c40e4853c804f))) (q (q (w 0x1dc03e81528103 0x6b40e380ae82db 0x5fe15f816c815f 0x209a041c2e10105) (w 0x6d442b4197808e 0x6a668583688343 0x6b60bc80410eb5 0x7a05ac4a70169)) (q (w 0xa340a2821700fa 0xfb4071883b10e2 0x214206bc1cd01ae 0x26c00a415182a2) (w 0x1abc13281248137 0x3c41d141c985ca 0xbc197803283d7 0x1d920f7c7cb1162)))) (q (q (q (w 0x42c0b64205832e 0x56a085c1330272 0xa540594209856e 0xc2114c1850116) (w 0x996119828d03da 0xa5635a89230cf9 0x7744c880e5121d 0xafe539800c854b)) (q (w 0xace15980b705dd 0x91e32282470c81 0xaac1ae81a916c1 0x1bc57341a982f2) (w 0x55c0a0815285c3 0x1374046807500f6 0x6a20a9c2a117ce 0x5e428687cb0646))) (q (q (w 0x4c00b801e8353 0x5dc5cc40138036 0x6e52c83e0802f 0x2a32181c8cf1321) (w 0x1b9a120c21d0482 0x19ac087435d8d2a 0x2a540b38244821f 0x19f405b8d9a86d3)) (q (w 0x2f9c04d80b086e3 0x118400a409b830a 0x2c61508be70136 0x19821bbc16d025d) (w 0xe321d1c65b12d2 0x368416943a58532 0xaf40ea43a785a2 0x75617d82f70472)))))))) (q (q (q (q (q (q (w 0x2c21d4ca730211 0x180c04040b1830a 0x211c2d38651156a 0x52040c0130682) (w 0x178c30185c1083a 0x2b3c3a743af8bd6 0xee603a84f8876f 0x32ba1e4c9a70aa5)) (q (w 0x756009835903aa 0x33a438f43cb8702 0x3943b443d18026 0xfae03a801e87cf) (w 0xe621fbc35f0521 0x4c18f439980fe 0x2c3c2d383ae863f 0xa2e1458cde875f))) (q (q (w 0x6761e083c70339 0xeda126c0130499 0x18cc1d743b782ee 0xfe60e7801e875f) (w 0x34721fec0131489 0x133c00a44038026 0xcbc360440b89ba 0x4c11b4413864e)) (q (w 0xdae009836a846f 0x109a1a0c0130681 0x4c19c44198026 0xd3e009834e8673) (w 0x278220ec01309a1 0x4c674441f8026 0x108e009894a8843 0x29aa212c0131971)))) (q (q (q (w 0x4c67a44278026 0x10ee0098a00886b 0xf52222c0130c95 0x4c13843d58026) (w 0xe6009803884e3 0x35a226c0130925 0x4c03040d78026 0x5ae009816a80c3)) (q (w 0xb320b2c01302c9 0x4c0a242cd8026 0x4e0098090828b 0x4cc048c0d902d9) (w 0x18b463b40d9826e 0x1d3a09bc4ef10ce 0x7c463f43b7876e 0x13ac1be44618a46))) (q (q (w 0x119e418884f08cb 0xfd61fa845d1bad 0xdf626b84e306f9 0x1dcc55080a31241) (w 0xdf42318d3f0f42 0x1dbc69d81270196 0x28e33984d507ea 0x1354051846906f9)) (q (w 0x119c41e8891109e 0x8cc34040a39006 0xdf641887ef09d6 0x18540f8823319ad) (w 0x173403d801e88bb 0x1d3c15381f1009a 0xdf43b7878f10f6 0xff2051c8030146))))) (q (q (q (q (w 0x28c41e82a78ce6 0x19cc0ed40a39006 0x61c19c838c83b7 0xa6417b81e906fb) (w 0x3fc3f7836f01ea 0x20c4401876f0146 0x19cc70881648147 0x7d61ba81f482cb)) (q (w 0xfb44d280811a56 0x3262040c4df0a4a 0x26c0598be711e2 0x14240c2844f061a) (w 0x1fbc7078081076e 0x18d41b981a68103 0x20414682cd0682 0x20c465684eb0fde))) (q (q (w 0x28b2040c85b02f2 0x12f41f9841b1592 0x5e4314893b046a 0x2ce18680b08137) (w 0x20404dcb510135 0x5e42508853103e 0x213c3b780a3107a 0x7c457540819062)) (q (w 0x8cc5e487ef034f 0x28c418813f10b6 0x1e82040c83d0102 0x211a1b9cd3f131e) (w 0x179c1f685b50f3a 0xdcc2d6821b08c6 0x134c21a83f5051a 0x4fc42780810cd2)))) (q (q (q (w 0x1fba09fc83110b6 0x86e051813f0afe 0x16ac31b825505b9 0x2dca12ac9211542) (w 0x8e470342dd86ea 0x9543d082dd0846 0x28b434183f30812 0x32c06680f501fa)) (q (w 0x207c09581291342 0x18ec3b7837910a6 0x86c04081890656 0x13bc09f80a309c6) (w 0x108a16ec83109e2 0xdce11489bd1a56 0x19469d819508d2 0x138c3b7821b05ba))) (q (q (w 0x2ca10dc0810312 0xde4065878f04aa 0x21c03042dd8146 0x49c07a80618876) (w 0x20c45e987ef05ba 0x624271813f0c76 0x5d43a7808108d2 0x21e051876f0436)) (q (w 0x1943f7819506e5 0x1d3c234808717a6 0x20c40c4821b02ea 0x138c04080a30ede) (w 0x23f44628642810f 0x54c69f421b8c52 0x1a0c0d9874f05ba 0x4ac06580cf019a)))))) (q (q (q (q (q (w 0x18ec429881f15b6 0x1fbc04081890656 0x1dbc09f8087114a 0x65216ec8310146) (w 0x65608a8d2b061a 0xc32030c18900c1 0x18469f8be70f1e 0x1d3c23482a1032a)) (q (w 0x22943f782dd02ea 0x21c051813f0ede 0x10ea030c0810312 0x2c4114819509ea) (w 0x28c09f88a50fde 0x34ec2348065010e 0x186040876f00c2 0x32ba040c1f10849))) (q (q (w 0x240a043c38115f2 0x43c03040a38aaa 0x65642d813f9006 0x2842114c4651061) (w 0x8cc13282170672 0x34f425c8229109e 0x63414c80e5025e 0x8a6314864500c2)) (q (w 0x12140ab834910d9 0x55e0a084791356 0x1fc3a784591846 0x634072822902da) (w 0x200c030883109d6 0x26ac1bb4195832a 0x6341a684df01ca 0x200c42d80f500c2)))) (q (q (q (w 0x1fc0ab4229832a 0x12e4072812f02da 0x8a447e8061031a 0x4be401819501ea) (w 0xe320cac4b50889 0xa64030818d13ae 0x13ac09783211006 0x4be418813f10b6)) (q (w 0x1aec38e857307b9 0x15841de893103ce 0x14941f683fb109e 0x11dc24283ab0776) (w 0x16bc1398085089e 0x96c14589bd0162 0xe6403f8195045e 0x365c3a782a1088a))) (q (q (w 0x40c07a82e509d6 0x216c07284df17a2 0xde441884fb0306 0x4bc5e48061025e) (w 0x5fc04741039062 0x185411981f105fa 0x4be2758678811f 0x4440c1878f06ed)) (q (w 0x40c3f7813f81ca 0x137c1ea410380c2 0x6561ba821e82ff 0x2c210fc4df0889) (w 0x50400f422980fe 0x9ce1538802845f 0x34fc5508d810a25 0x66c24d80890076))))) (q (q (q (q (w 0xee072893509aa 0x34f444680c102d9 0x40c41e849b0076 0x2441a9403b80c2) (w 0x18624d818f17f2 0x20ca044c2010ec5 0x60c085403d807a 0x394060c49d0123)) (q (w 0x242085c7710207 0x2ac2e6409181ca 0x7a0cdc78f003e 0xf9c0604201822e) (w 0xea060c00f0ed2 0x25440ea414b8296 0x12f425d86e90702 0x18a40bc82350656))) (q (q (w 0x2c2145c32b11fa 0xb7603d80851542 0x1c6c0d98745030a 0x1ba41f9863f0086) (w 0x1e3c19584bd0976 0xa2c0658629046a 0x52c2d987e30c26 0xec007882b007a)) (q (w 0xcac47e8807105a 0x6ce01d803d0296 0x17fc309842f0fc5 0x209c33784990c3a) (w 0xcac0e086290366 0x52e0a5803b007a 0x6ce2fd86630c99 0x1fe43fe8c170fb9)))) (w 0x517 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(3,16979533911),(5,16644776003),(6,25994340335139282386731012),(7,2040039),(8,138548733771828),(9,74357498046830842310082724),(10,14631420108),(11,53327991832593),(12,123709689569484),(13,119989724834808638916993042),(14,9445746395516713418912),(15,9798992004),(19,8523427183135705661492),(20,3390080791251400998552736499807778050679029765),(22,37936842579973),(23,68723436593172),(24,127555161342088),(25,32040223829836485148057604),(28,990887586271690804),(29,16643981365),(30,16711123030),(31,463924093771784199),(32,100609676443681),(35,123155570753623),(36,39034340671495),(37,34088551882759),(38,127005875372168),(41,270246217769164845),(43,13826056329),(44,8560329629548272869401),(45,8523427190833897922695),(46,1012666085185398941849200246788),(47,127008962437172),(48,123707340300341),(49,1076456528276422791),(52,17614380562365940487211595967660310544),(56,11007057972),(57,12752183431),(58,9731907719),(59,10268778631),(60,37782843009586240235675673),(61,9731907717),(62,10268778629),(63,10268844169),(64,1044962119425294486),(65,139100503253044),(67,122105418783588136345870353),(68,8053768216),(71,1040432129505411125),(72,14496768053),(74,1182078347344515516690720959719303668396343302),(75,623989789551854771601973280892),(77,20771337624602265345131657250776285209),(78,68726389481519),(79,20771337627079959329048766247447511084),(80,16980385847),(81,1008915730689949846),(83,15101075542),(84,3837386691972967055367),(85,12282290311),(86,1044931881714614408),(87,609136623778232288175509880968),(88,14630920328),(89,1117012564154392696),(90,53882311630898),(94,3763527634444456501268),(95,4612145421877625995317),(96,136896043196440),(97,103365100068916),(98,309517050119137544431699681305),(99,138555176222816),(105,4612145441119079424022),(106,123704790057096),(107,15369183284),(108,972865490711134261),(109,10000425012),(110,68177841971287),(111,544992185599582233),(112,562985691106353184),(113,10268876852),(115,12913153249393488019533),(116,12684992564),(117,3911169164119093207065),(118,10000310324),(120,11611185204),(121,1220660),(129,16711360565),(130,122408351417453870964113474),(133,1135044003616956440),(134,824242854582845560),(135,16980123801),(137,262472305868950137101928120336),(140,139102315380757),(151,56631359103038),(152,67073900716079),(154,35738289020960),(155,309517049713264126168895242284),(159,12282175541),(162,8560127016499953066036),(163,74355948493239424588636180),(165,65976469463065),(166,57181517258799),(167,4612235524109293625421),(168,126458937704550),(169,923325894474473525),(170,135255434215599),(171,8117436675131148755088),(173,103366039732276),(174,923342939589288084),(176,51682885427207),(177,77380329293848260450754628),(178,70126220946834824267022512),(179,37782843009592837372649489),(181,9445773423162395467966),(182,84122438541365),(183,139100435718198),(184,97867541938228),(191,1139537711599878289),(197,554003234286264358),(200,1008889889078911009),(201,9224493537627877851268),(202,67706598194968117267013768),(203,15033639008),(205,12953510020),(206,2150190460838805019495259122638869),(208,138551350878261),(209,8389255239),(211,1044962119424680023),(212,2150190462954056241911740909166612),(213,436884902009765913),(214,5608247083309310836769),(215,16980418785),(216,2040033),(217,139104933044417),(218,105561505751093),(219,1153045214430617745),(222,16712122561),(224,2040041),(225,1315106069726666756),(226,11610923060),(227,11611185285),(228,14646962521644095184916),(229,11074052148),(230,15369281588),(231,15504023685),(232,1107989974219931700),(233,563017579560869933),(234,122110584403403014039674943),(235,1153045214564941969),(236,8032136292456018700123838591041602),(237,123708011692192),(239,468430989786759215),(241,20771641868175772969848449060229554198),(242,1324087980348203014),(243,1324114368627269638),(244,12282355879),(245,127554959769652),(246,15503581351),(247,309517050045161398259471777796),(248,15503646887),(249,15503515783),(250,12282355862),(251,4612100384781706362926),(252,103366039601204),(253,37782843032104238372601916),(254,1040437078246555702),(255,4021840609816753848364),(256,100615448576132),(257,8389492796),(258,15033171992),(259,138554371768461),(260,103366643712052),(261,563007134804754477),(262,563017030409134125),(263,127555161342116),(264,468430992873807919),(265,127554490237064),(266,262463238002880242657853120534),(267,127555161325704),(269,37782843005095835620360252),(271,139099899068561),(273,2515281263461055165612601863847968),(274,1806001728584532012),(275,14161658060),(276,14630985873),(277,14647106643980540108804),(278,33551455035463848864268334),(279,10402971780),(280,468430991934283783),(281,1908967),(282,67077122302031),(283,12483674284),(288,309515236287600690278674423861),(290,4501482967434757767184),(291,68727664771117),(292,563017029201076269),(293,846774597487591476),(294,2072769),(295,1764745442952505436582666146332690),(296,139103523577911),(297,1040432131049029768),(298,76170517976484247296442421),(299,103365100077108),(300,125352446599254),(303,68723839303727),(304,68726389661775),(306,15503581320),(309,82473305399348),(310,56628540227631),(311,37783396474979188746936364),(312,12819341489),(313,136354542321728),(314,68725651234869),(315,1139547060267655288),(316,12953264180),(317,563016480653418504),(318,4464575992126815543303),(322,14647178713120188342281),(324,12953460911),(325,69521499633977389276987417),(326,1450159),(327,12953559092),(328,309517049897745089800708833342),(329,37782843032117983744335916),(330,119989651124392437494104068),(331,1450157),(332,1581233),(333,15638257893),(334,743151120033816644),(335,12282388532),(336,1450129),(337,1071986469055889584),(338,6161933180681136300085),(339,1843393),(345,30239120072723),(346,125906363514932),(347,12550823988),(348,12685107252),(349,90169886793780),(351,2109625644049722230233499940569092),(352,100615582687284),(353,11990775497364351410180),(354,100615448461398),(355,468430992874004550),(356,127556302192776),(357,16712016101),(358,1523889),(363,436884902143983641),(364,8389271631),(365,139100906020916),(366,87970863521925),(367,16980090932),(368,19949084011750378711433225),(369,127558718431396),(371,127006546518169),(377,60479649800214),(378,1107986123714625588),(379,104465886920854),(383,125904349741108),(384,309517049897758602798748418108),(385,119988322814696794364256260),(386,307041168638452087100130238486),(387,1153027620230922301),(388,9076843046387410673871),(389,68725987008559),(391,423386197419933718),(393,2398355985746165424149),(394,1062975421242015937),(395,623988277804234894565006475317),(396,138545713561660),(397,218259904036963),(398,2535563673064706714421764238442528),(399,2040001),(408,10847144912743133528070),(410,37480611392548597437677612),(411,1135013217291935796),(412,12953559214),(413,463918594737496089),(414,139103052963936),(415,2535573579304956571697381873475628),(416,16980091054),(417,1134989028707237940),(418,97868145918004),(419,166646381895917574),(421,123708011389061),(423,139100905914420),(424,549496336056860719),(426,684615321202122776),(427,124805576818740),(430,2662677),(435,127005874700375),(436,20771662150583563675529328729151340576),(437,12953575596),(438,9334737104521325355032),(440,65968862002038674012030362176821706756),(446,106115624206510),(452,118781573940592283442593836),(453,10268893316),(455,1035911485299957784),(456,30238247649287),(458,33551602663448636805144582),(459,139102718148660),(460,112710680518801),(461,8560320693825529217076),(463,8560329635047307460663),(465,4058707070318759125012),(466,106115624304800),(467,307041168638461093199873425428),(468,688326097714452092432729432082),(471,633901773933515812068243407023),(473,1459221259950268420),(476,891813341600817287),(479,7047480478460130828312),(484,31435871780650791246962695),(485,1000329907432677491013017108512),(486,558512880690389039),(487,824215913326452823),(488,1107986125325435030),(489,15504023725),(492,6308716599),(500,463924093772111927),(501,80274080735364),(502,1908965),(505,15053020595190753755202),(507,2535563672762327775647406762762295),(508,127008962134150),(509,463922444504670263),(510,2097345),(511,563000534983155732),(512,68726725025851),(513,15101075639),(514,67077591801911),(515,139105067008148),(517,1810638),(518,468425493705162760),(519,563017030140936269),(520,68727664648261),(521,14610384314609596538926),(524,12685000756),(525,17614238560737193540154000016945651734),(526,11946803252),(527,139101174423712),(528,12819292332),(530,8560329682332012560534),(531,9335183032362355581100),(532,9335043405928150999180),(533,2150187976495581556580910224474151),(534,1002769214664199151150361526338),(536,468430990793498671),(537,11953958589105315053572),(538,140754468700334),(539,125906699345972),(542,124807187431476),(544,4612145421877625937973),(545,14351864157159685283844),(547,468422194498838549),(549,14905532219789083598901),(550,1843353),(552,16980582583),(555,67294702850284430108386867537387028512),(558,127006882119863),(559,25994524856640257776566276),(560,1108016365720871095),(565,8486529200182671515712),(570,1751949738842415122),(573,136905708314840),(575,66496380878057556501192774),(586,67625804152854),(596,11953958589105986699334),(597,32040076413527476763377691),(601,8412706204990915739700),(602,554654568070324189892155941000),(603,137454054760658),(608,191323345518685),(609,17614380562366242903174474958121779266),(610,68177841807427),(611,4095636603756207259692),(613,140752589643984),(614,633899657759821052573258219695),(621,66527634972742),(624,18740379584585983085174805),(640,3837386676580475330592),(645,68725986926624),(652,32989308706842),(656,213861857525859),(659,37782953708079925550268453),(661,2072628),(668,16980582625),(683,139101106806848),(684,53332488675408),(685,563017027993190445),(686,68726456688710),(688,1071984270166769830),(690,3579060193707360985109),(691,28412966742138079974432772),(699,15089999660526313381934),(703,562985691240636448),(708,47832446869511),(714,4095641094161963606038),(715,37480611406061045989883948),(717,8560329629548071542809),(722,8412706209939791806612),(725,120409141018772),(733,1648378493358686254),(740,125906027847732),(746,74355948493304299130757207),(747,4575337518617277759542),(749,51682885427219),(750,68723436593188),(751,589329584920522066768989446166),(759,170158797678759939629068888231138476695598),(766,1026939472229589124),(776,262473514794756239832709087236),(781,563017027187785773),(782,1153058410315186401),(784,56631157776435),(789,68725852823612),(790,8389378095),(799,15089733919008555704326),(804,53332153065504),(806,140754468946113),(810,139103321989206),(828,56631157776446),(829,1769950938648330244),(830,1787965337157812228),(832,8560329633398039961622),(833,1823994134176776196),(834,3318039),(835,1842008532686258180),(837,139104932593728),(838,3350799),(839,108097937136992260),(840,33551491960482140067782681),(845,262470492037476332793191841836),(846,77380550659309886483300463),(847,3219739),(849,135802303709236),(850,3318049),(854,3252517),(855,1491011),(858,3252519),(859,103366039478324),(860,127558717841460),(861,3350823),(862,1769972931565568044),(863,1040435979809603750),(864,1783483730447679532),(865,14352044320389790793794),(866,1819512527466643500),(867,1842030525603495980),(870,14499618272979467206722),(871,14794766178158820032578),(874,5839020087),(881,17614360195764928077464281604348329988),(882,3318085),(884,14942340130748496445506),(885,1787978535861379090),(886,14610298737421724516418),(887,1801492083522560018),(888,1837518131762454546),(892,3318097),(893,544996034964398118),(894,1026926276277772352),(895,8214613602077204696530230297436181),(896,3318111),(899,1010196854899879905402200621122),(903,1182071540700742911100902374766373612128714758),(904,1121523861571182644),(906,15052975561944064507982),(925,29138736037893),(932,609138438975003851867305590934),(937,15101206595),(940,104465886683271),(943,148380394030805228115620728096892842852358),(955,544994935452770340),(956,68723033874452),(957,138546787024920),(962,2150098844208105591415719610859524),(967,1499283),(969,62871226962398830050476096),(973,135802303840308),(974,60480052568151),(975,495453140528062471),(977,454892702778163205),(979,139103656943718),(985,135800693096500),(994,139103522725988),(995,309518561313305554164122075180),(997,32989040254996),(1002,93547249954697345225313555255399836172108117173452844),(1004,12953354292),(1005,58034047714703893663768600),(1007,8389156914),(1014,68723168157741),(1024,32040076422542923093606466),(1028,563003286044237856),(1031,12617670708),(1032,3763559177234906529796),(1038,1026920778719633462),(1040,1116972980930379896),(1062,563000536124137532),(1072,139105000063164),(1075,8389378110),(1077,1044961022799355956),(1079,81922609283096),(1080,102815344263220),(1081,247607957346947703477347958790),(1082,1071984270166614182),(1086,60477300727830),(1087,12952797270),(1090,34088551882774),(1091,84122774044758),(1093,90169886015539),(1100,8389509214),(1101,140754200363161),(1103,8389509182),(1106,68725785501751),(1107,139103724937380),(1110,56630687506451),(1111,9224412492627606724791),(1112,30240126828564),(1114,262472003526792244406432153644),(1120,391851654649405462),(1121,57180846399558),(1122,32947139726638968994381890),(1123,60477502054422),(1127,14647012062339038109700),(1139,725163659089330240),(1141,35737819283488),(1143,6510305342),(1145,131407076188334),(1146,423386197420032007),(1150,8389361724),(1151,35737819299878),(1157,51681409032214),(1162,136905708339353),(1163,563017030878896181),(1164,32989040255012),(1165,6752071347458483691607),(1167,53332153090118),(1170,34088551882790),(1173,262470492037476332793527459884),(1175,8389492828),(1176,35737819324454),(1179,436899747228819481),(1181,53332488675360),(1183,436896997308817433),(1190,4501464972829403914284),(1191,1071984268623085677),(1199,67076719501374),(1207,68725651431484),(1212,33539064520742),(1214,14499438108649850052614),(1217,391851654649405465),(1218,58337681351875366213795860),(1220,869299194305052817),(1222,1013422079700615318),(1224,30240126844950),(1225,118761349873757),(1228,4095636594410358423596),(1229,495453140528414807),(1232,238708374114467845),(1235,21442624430087),(1237,120958896832659),(1240,68726725271643),(1242,140754200363233),(1245,4058752127208035762198),(1251,33551491928950896100589612),(1252,468430992404308006),(1254,1002769214664167623753611198530),(1256,609121814252258361360761208919),(1259,12818817118),(1266,59927746158624),(1267,129757876101316),(1268,56631157776406),(1270,30238717452295),(1273,56630687973398),(1274,9076843046387410083975),(1301,140754200363191),(1302,15089828501747556081668),(1308,468427692728123400),(1309,869298093987987519),(1310,499953440211329074),(1311,499952890321297440),(1313,34088551653395),(1317,10805051408),(1321,3691388975),(1323,16912310332),(1324,1787965337627672585),(1326,8389484636),(1327,106113677393944),(1329,8187682863),(1331,436884902009823257),(1332,88859885128367218314625030),(1334,1648384540672770126),(1335,68725651284027),(1336,391843405828882440),(1338,1349339381350536310497796526711815125044707332),(1340,468430992672809039),(1345,29139474259987),(1348,876638),(1349,6308765755),(1350,68726724976693),(1352,67076719501344),(1354,68723839295520),(1358,468427692124086289),(1364,7382458423),(1367,1044962122311065775),(1368,88859885128365020432351286),(1369,2150168177918171692144604718940204),(1371,1135033558257049705),(1375,468429890140667909),(1376,1026939476390346884),(1379,109414628261896),(1381,14942340134597927993410),(1389,47830903496711),(1392,563007134804754509),(1393,130307430326404),(1397,8560329682331609342039),(1399,562985690569318417),(1400,144296838723706290810476723457673614475268),(1402,1324087980348203017),(1404,292766964148019217),(1406,1134991228871409788),(1409,100616454529047),(1410,495453140528382039),(1415,1153060609606852828),(1416,436884902144081945),(1428,6912958551),(1431,129757876101284),(1441,3837283092687386517525),(1452,16040583293),(1458,1013431976714764496),(1460,67074706038837),(1469,441397847553171511),(1480,56631359102998),(1483,35738154885168),(1493,35737819299862),(1500,1139538264443338916),(1502,15033098307),(1503,6308945987),(1506,1153045214430691535),(1508,563003285574262839),(1511,58337607564899076207812695),(1512,35737819324438),(1513,391848905400557593),(1518,6979870728),(1523,923334691372802184),(1530,125358352932996),(1533,563017029805056045),(1534,83020040880215),(1535,563000534513369133),(1539,136904768413849),(1546,16980385945),(1547,463924093772029977),(1558,262470492332655769768214151186),(1562,68726859505751),(1568,53332421533776),(1570,124809335308436),(1574,30830043577577798159613956),(1577,1648373545019531342),(1581,32038674285319895036256262),(1584,468427693399597124),(1585,56628540252207),(1590,32040076413534073967444034),(1591,5839142991),(1594,391847256133115929),(1595,32038895686787773938122796),(1598,972865490711117847),(1601,4612122903329531928601),(1605,14647106646730057334788),(1606,87971199107208),(1610,6107619350),(1613,116011228913830),(1615,53332152623121),(1617,32040297616812779986280454),(1619,9335065932173967360145),(1622,436896996973273113),(1623,1819512527936544812),(1625,463918594536169497),(1634,14905446628856040955950),(1635,144296838723706290810587421937615168020501),(1637,563000534983155748),(1645,562985691710447648),(1653,88859885128368867582066694),(1657,16980386011),(1667,1008906931979452512),(1669,292763115857379348),(1673,10847153946333620658230),(1680,141302344679488),(1682,468430992404308023),(1683,58829375463477),(1685,1116993323036344440),(1687,1107986125593895078),(1696,1139534415548506272),(1698,9150337241971252297848),(1702,84122774044726),(1712,52894268041190080233127940),(1713,35735805804561),(1721,76169041809058655195537433),(1722,1580799754298769412),(1723,562985691240636436),(1725,1135007721545826428),(1729,16040648841),(1739,53332622712849),(1741,88255274473445787856699396),(1745,35735805788177),(1762,1044962114592628775),(1763,302088502893881115386365616172),(1767,2150098845719558045365482201071620),(1779,126459139006569),(1784,1035927977974374454),(1786,1026904286045216792),(1787,1153060608063275196),(1792,36876001070938071840948256),(1793,2150185501824687082370019671310342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac1798691061d 0xa2c18f803a85e7 0x704515814b001e 0x2c439f428b8076) (w 0xf42186c06500de 0xa8410b8195015e 0x2bc03d83ea815f 0x45c16e801e815f)) (q (w 0x1e3c39f8a4b015e 0x3bc10080ae832b 0x1e3c39f81951496 0x24fc3ee8613193e) (w 0x3c3fe81c10786 0x19c43fc814b0076 0x26d20cac03b0516 0xec0e081950cde))) (q (q (w 0xa2e0a58bd3032b 0x5a403d8075045d 0x2640978359096a 0x5c07a873d030a) (w 0x3c3f48179024a 0x6540a587e50076 0x15b44e4407b851a 0x1f9c1d78b0e8133)) (q (w 0x25f435981e50132 0x10d412d828d00f6 0x1abc0e08adb09be 0x6540bc800f0fd2) (w 0x52c3f284eb0076 0x26a03dc28b0fe2 0x3c3f4814b0d5e 0x65401d81790fd6)))) (q (q (q (w 0x1ee14587e500f6 0x62425b8bc50039 0x18742fd85ff09aa 0x1ec01d84990382) (w 0x7601d81c11456 0x6540078bd30fd1 0x1f9203dc03b0296 0x1abc2bf87eb0136)) (q (w 0x74331866f1ae6 0x1ec0ca803b0296 0x5e45e987e480f7 0x74337819500f6) (w 0x2ba03dc03b0296 0x3d43a881850f1e 0x2660bc8125002e 0x1a0c07a81d50cf1))) (q (q (w 0x5e456d80cd019e 0x208c04c8b9109d6 0x3c063885110ae 0x19bc33181950382) (w 0x1ec309814b003a 0x840c940998076 0x75417d86830c0e 0xd6420d80f501f2)) (q (w 0x320c4048adb097a 0x212c41b84eb1276 0x26e309800f1026 0x85a097c1470249) (w 0xb3411b81c7006e 0xaf40f48193090a 0xbec17b86070c1a 0x4bc0658b9101ea))))) (q (q (q (q (w 0x24ec64184b906b2 0x26c19586130382 0x74337807b0132 0xde0a5803b032a) (w 0x1940c282550161 0x138c6b181290e8e 0x125c09280cb06f2 0x1a0c1e540b18786)) (q (w 0xcac095806d025f 0x51c067812e828f 0x2c407a80f901fa 0x26c01b880b1072) (w 0x52c00e866f0cc6 0xcac01d807b0c26 0xb7201bc099032a 0x1e3c0578d0701de))) (q (q (w 0x184c0b9811b0322 0xdc0bc81c100f6 0x65401d801d0cde 0xde01d80c1003b) (w 0xec33881030eb9 0xc7c3ae407b803a 0x70403d8625093a 0x1d6a03dc01d0076)) (q (w 0x70444d8a2b07d2 0x22403d80370076 0x740854099803a 0x22204dc03b0cc6) (w 0x1d6a058c01d07d2 0x7401d80b10206 0x642058c03700f6 0x752057c173015e)))) (q (q (q (w 0x19e449d8235139a 0x2ca424b80f5015e 0x18a427583c309f6 0x184c603876b0f1e) (w 0x1404c809b0162 0x1ec01b803b0382 0x130a01bc01d0112 0x17f400f407b89fa)) (q (w 0x740d882048113 0x193200ec0370076 0x32c3fb8833080e 0x14a437581d8806f) (w 0x18a425e84bb0a4e 0x1abc15588fd0406 0x2f201dc91905ca 0x79c4bc40998aca))) (q (q (w 0x19ec19986b30442 0xc1422180f70da2 0x26e12182e50d5e 0x104c057cca30605) (w 0x26c31483270262 0xe4416987a30486 0x2c617286af0556 0xb9435780af0d81)) (q (w 0x30618982d0815f 0x221409e88cf0d41 0xf641b1831109ce 0xac17286af0c62) (w 0xaac16880cd1232 0x17e4620847481df 0x40e0e186a90a42 0x42e033804907c5)))))) (q (q (q (q (q (w 0x4be1e3806707c5 0x1cea0a3c7a710a1 0x1fda084c0030212 0xcbc057414b8caa) (w 0x1e120b4c7cb0722 0x616095806700da 0x70a0a5c14b1065 0x322c1f041098212)) (q (w 0x10ca0c9c6110dda 0x2cbc3f341958586 0x47c0ca41c38fd2 0x219c263889e823f) (w 0x11541ef419598ee 0x1a940e3c4110302 0x123c2ae86ec83ab 0x1b0409b862d09e2))) (q (q (w 0x1a6c218889e826f 0x2ca42ae8779138e 0xbc1e1856f04c2 0x2ffc04f41d9803a) (w 0x31b40c985f704ea 0xfcc067828500ba 0x2ca42ae81d90dda 0x22b41e1856f04c2)) (q (w 0x12341f0405d803a 0xb401285f90662 0xaac0f7831b0002 0x1f2c20986b51162) (w 0x3ac12687fc8327 0x20d20f3c83710a2 0x5dc3d1883f114e 0xaac037812b0136)))) (q (q (q (w 0x22c40dc83910f96 0x5de12688328137 0x1d1a04dcda30135 0x165a110c73f01d6) (w 0x23fc492897906ca 0x884150820f03ba 0x22c412181b90136 0x26e11982ab0f96)) (q (w 0x27b44758a531899 0x2943fb819111fe 0x358410f41918556 0x23fc1af883f0096) (w 0x64411087f701d6 0x26c06580cf019a 0xaac35781e702ee 0x284419409b8fc6))) (q (q (w 0x26e3f1809b0143 0x6e412982970101 0x1b407a800d1506 0x4ac092806500ce) (w 0xf820bbc23305ca 0x4aa0c8c12908be 0x19ac0328173006e 0x20cc3fb82c9083e)) (q (w 0xeac54e8744806f 0x137c065848702fe 0x201c01b817902ee 0x51c0f882331066) (w 0x26c30b84a1104e 0x42c7014037803a 0xeac22783210232 0x58c2f486091bee))))) (q (q (q (q (w 0x96c14685bf02aa 0x19a441484d9086a 0x201c0a58833035e 0xdc0a882330c2a) (w 0x25201bc82d0136 0x23ac521804b04ba 0x474155835f1262 0x9343fb409597a2)) (q (w 0x201c45880950137 0x8dc11388ae812b 0x118455784270b7a 0xed404a87e30c2a) (w 0x229c1e989e70372 0x20cc41485230b4e 0x20ac00e85710ad2 0x1fc201bc82d006e))) (q (q (w 0x740a38099034e 0x34841fe8804812b 0x25441f87f117a6 0x42e00e81470466) (w 0x2140458d7b0101 0x8cc23482a1012e 0xe0c1418cc48233 0x1a0c11c8caf010e)) (q (w 0x33407a80fd0102 0x368c0ba8d631342 0x1d42043c23300de 0x100c40280870232) (w 0x1c04a883f0216 0x51c11984c501ba 0x204201bc01d006e 0x139c19f40878e76)))) (q (q (q (w 0x142c5488a6d0b76 0x140c08140958c52 0x246447e80cf019a 0x1fb415586290f96) (w 0x1bbc1f78c5281bb 0x3340b441038dd6 0xc6c2fc81030006 0x3741938413044a)) (q (w 0xaac1c48725012a 0x37631481310fda 0x1c94393897d0391 0x4c43f6809513da) (w 0x2c401d40958c52 0x742b880f7023a 0x2c616c8a6c8077 0x13c2ae83e31596))) (q (q (w 0x5a4057872d0246 0x26441b1844b0d8e 0x25401d873b110a 0x13e41680dc8077) (w 0x13c2b8882d0075 0x7409884410fda 0xdc41386af0c52 0x13e61685268077)) (q (w 0x25619785a10405 0x66a01dc03b0fc5 0xa64164820f006a 0x20ac0f882330fee) (w 0x209c403882d00f2 0x1fda01ac0370076 0xdc220803b814e 0x2d640b240a7806a))))))) (q (q (q (q (q (q (w 0x1f8a057c6730bd2 0xd2053c6af014e 0x1241f040dd8076 0x14a452c85711c06) (w 0xb5436081ff055e 0x105412f877905a2 0xcac47e8629122e 0xb140404049803a)) (q (w 0x3de11983d3039e 0x12fc1f7862b1299 0x20a410686c70e16 0x20ac05f835b01ee) (w 0x23f412f8415100e 0x20b406e832b122e 0x13ec01b8629014e 0x19c0e34035806a))) (q (q (w 0x93c278892b0d4a 0x21c2258683134e 0x33c0668c951322 0x3fc63a81311072) (w 0x18a404c80bd0fda 0x15840f6837c8133 0x16d41ac80f50146 0xa640c38867010e)) (q (w 0x1f7411984eb186a 0xdc04c87e90fca 0x24aa04cc6af006a 0x1fb4314844b03aa) (w 0x295c33983068147 0x269c0b980a3036a 0x313412784f100ce 0x32544c8808706b2)))) (q (q (q (w 0x31d409880cf019a 0x18a431d80bd01fe 0xbc0ca40a389f6 0xa9c3ee40a78ef2) (w 0xdc35780990146 0x264c47e4099806a 0xe340f483211936 0x28e1b7818706fa)) (q (w 0x8cc57540bd8532 0xb943fe87f903fa 0xdbc12d837c81bb 0x163c61a883881ef) (w 0x29c06580bc8207 0x37414c82e501ee 0x7430b84a10206 0x29e04c8035006e))) (q (q (w 0x1bf455f867d026d 0x3e404083d30ff6 0x6d417280f501fa 0xbc3bc82330fe6) (w 0xa843c940bd803a 0x194037873f08d2 0x1ff43c780bd024e 0x231413a40bd8806)) (q (w 0x266444f40f7951a 0xc0412340f998ee 0x13c407b80f9065e 0x1d2207bc62909de) (w 0x21c2da835901ea 0x21e30a889910ce 0x157c2b08ac71889 0xf14516805081f3))))) (q (q (q (q (w 0x9a420483f30c7e 0x16f444f801504c6 0x3e2028c0cf0b6a 0xc3402884610dfa) (w 0x13bc27880f704aa 0x62426a808709c6 0x8cc30a80bd0196 0x6d43fe81fd0fe6)) (q (w 0xb9405384fb0806 0x7401b863b0132 0x1e43f24051806a 0x21e1bc81b50d5e) (w 0x91402481ab1015 0x6d46d18779005e 0x266314832b06f2 0x109441a81cf1a0d))) (q (q (w 0x8cc0f88239041a 0x1e437f8837195e 0x10541bc81b5017e 0x18a448b832b11fa) (w 0x2645de8bd3010e 0x3254637821a810f 0x38430d811d0bee 0xd6c02486ff195e)) (q (w 0x10541bc81b5017e 0x18a448b832b11fa 0x2efc2718b648133 0x13ec04c800b0ea6) (w 0x23f425c8617010e 0xd4028801d0656 0x26c4194035806e 0x14619380ee806f)))) (q (q (q (w 0x27a043c2ab198d 0x2b842fc809988e6 0x1cec37181ef0a3e 0x1fb43148b69010e) (w 0x74155856f03be 0x140c0ff892e8137 0xb43d183e508a6 0x72404d88cf0242)) (q (w 0x15bc0ef86c1010e 0x18a45b487ed0556 0x1bc2028c01d00a2 0xba409280cd0c7e) (w 0x227c3cf855109fe 0x164452e8a891a4e 0x15bc02883f10b1e 0x14600e862916d2))) (q (q (w 0x24bc44c85470169 0x115437481ff1362 0x1e8c1f083e50782 0x233c0908181005a) (w 0x1b0404d86a50392 0x15bc0ef802f0d8a 0x18a45b487ed0556 0x16dc255409b803a)) (q (w 0x9d45548519082a 0x26c0438327151a 0x1fb45b480511072 0x742b782ab03be) (w 0x4bc08440518c52 0x2b2c49784530b3e 0x1ab444f88670f8e 0x1b143608c770d0a)))))) (q (q (q (q (q (w 0x1de4017882d0ade 0xea40934087803a 0x1b14360868514b2 0x2a0c16985f506a2) (w 0x26e416801d0ade 0x227c2fa83591309 0x26c04385b906a2 0xa64314856f1496)) (q (w 0x1de4017801700a2 0x5e00e8037006a 0xe842a9835118b5 0x1de400b839d0012) (w 0x18a400e856f005e 0xd401b8051105a 0x219c1e3842c802f 0x15bc3628c770d06))) (q (q (w 0x142c2088b42810f 0x139c0ce409b88a6 0x16e444f88990862 0x742b786290136) (w 0x12ec0278240813f 0xab42ee8a8d04ea 0x1bb4308801a809f 0x2545fd84bb033a)) (q (w 0x26c06680cf046a 0x21c00e856f0c52 0x8d4416809f009e 0x18a404d80cd019e) (w 0x28a00dc01d0ade 0x32c00d86af0016 0xa6400e8617002e 0x209c01a803700a2)))) (q (q (q (w 0xe8a005c7f70076 0xf042a6845b01ce 0x296401683e507c2 0x2bc437c87010392) (w 0xc8c66281a90d82 0x24c43578a430486 0x77c1af88b10f96 0x20b42b782e50556)) (q (w 0xb5a00bc01d1b46 0xa1c28f86fb147a 0x316c35686cb1b36 0x6e00e86c10d7a) (w 0xde0a6836105ad 0xc8c15780bb0035 0x368c4168185001a 0x19c6858125002e))) (q (q (w 0xdc0bc812b00da 0x5e403801d0ade 0x54c046847d0851 0x11a40db84cb002a) (w 0x19a40c484d9194e 0x368c41988270e8a 0x5e0058035002e 0x33c53389ed1b9d)) (q (w 0x15bc01b8179019a 0x1b941d9401b803a 0x32bc51c819114ea 0x6ac58882e106b6) (w 0xdc0bc80cd019e 0x74416801b0ade 0xf1c13e8432809f 0x1b04372868314b2))))) (q (q (q (q (w 0x13c1918cc500a3 0x5e406680cf105a 0x13e00e856f006e 0x29a42a883db147d) (w 0x19c4be86b303ca 0x4a2033c01d0ade 0xb3c2fa8067057e 0xca409a81ab0476)) (q (w 0x33c416801b009e 0x15bc01b8179019a 0x30200dc807003a 0xd7c5d5804b1b9e) (w 0x33406782ab03be 0x1a0c1e38432806f 0x32bc1708a750dca 0xe041c283cd06b6))) (q (q (w 0x12bc09e404f8ade 0xab454586310622 0xa1c365869f0d7a 0xb1c22d406786fe) (w 0x4bc1f08433075a 0x1b9437c8683078e 0xdfc0a6806680db 0x5d4091806d195e)) (q (w 0x33c00e856f009e 0x1443624087819a 0xf341c140518ade 0x742b78051029a) (w 0x7846ba84f28137 0x17b4317818b14f2 0x33142dc86610cba 0x5d4091837b00da)))) (q (q (q (w 0x15bc04383230136 0x334067801d105a 0xc8c04d40878036 0x105c258819c8137) (w 0x15441eb83db0cb2 0x130457a8a690276 0x1c2c35986a10252 0x18fc4be867d001a)) (q (w 0x334067801d0ade 0x341e383c8801b 0xb3c2f885f50bee 0xe144f2823b047e) (w 0x15bc4168037026a 0x741948219043a 0x54c6a08014801b 0x209c3a2833d19e6))) (q (q (w 0x2be4419800d02e6 0x32c00e80870652 0xd400580170036 0x1ad4675400d900e) (w 0x1b040ff839d0012 0x35dc01787790092 0x80c20a809d0ade 0x5e00e832b11fa)) (q (w 0x6e04e8a9500a1 0x48c033806d195d 0x2742b7801b02ea 0x5c06680cf0656) (w 0x23ca024c01d00f2 0xb1403a83b900c6 0x11a4042801f0546 0x20a43c783170542)))))))) (q (q (q (q (q (q (q (w 0x5cc41387e30e8a 0x8e4070820d15de 0x151403c80370092 0x18a431d83790ade) (w 0x80c2ce88fd0972 0x3400b80cb0656 0xd4005801d105a 0xab40708c5a806f)) (q (w 0x1f7c5b485530246 0xe7400483a117ba 0x2743148017006e 0xd42b7882d001a) (w 0xe9a005c00b003a 0x272433c85f704c6 0x7642b784eb123e 0x3600e83c309b6))) (q (q (w 0x175a00bc007107d 0xf0c26d81d9001a 0x1c3a006c01d01be 0xfc58289e90b6e) (w 0x136c456856f09d6 0xde00e8b290786 0xdc02e85d70039 0x37c1e184db001a)) (q (w 0x88c49b400d803a 0x1fc201fc4eb02f2 0x26341dc404982de 0x2342108d7b003e) (w 0x11a404b808b010a 0x1c3a8878f0542 0x368c01f80170092 0x3406f8b2903b2)))) (q (q (q (w 0xfe00e83c309b6 0x13e00e809b009d 0x1ddc2fb811f13e5 0x27941c2823b059e) (w 0x33c456804f0652 0x136c2b7803700ba 0x44a027c01d0786 0x27a41f083e309e2)) (q (w 0x13c0ba811d0246 0x2ca4006803f006e 0x741e184db0ade 0xde2ab8804801b) (w 0xbc133877918b5 0x1314223899b0aa6 0x3400483a10daa 0x15bc00583c309b6))) (q (q (w 0x22c2004c01d006a 0x1d8a005c7cb0486 0x14c5cb400d8012 0x13c449540358652) (w 0x16240b0804b04f6 0x6fc3608293052a 0x22c401787cb0326 0xfe00e86290262)) (q (w 0x2664347802d18c1 0x30d42ed83d911ea 0x18a409882ab09d6 0x226424483dc809f) (w 0x16d422785270a52 0x2cbc2f185eb0ece 0x246410181b90b3a 0x1dc43b4823311fa))))) (q (q (q (q (w 0xaac006800906da 0x16ac0ae801880a3 0xc841c9836b015e 0x1d9452f867300a2) (w 0x1401f80cb009e 0x1dc43b482330ed6 0x24006829906da 0x11746c188748033)) (q (w 0x7c41b7804d0d7e 0x1d7414c82330eb6 0x122c05883de807f 0x942fc8331091a) (w 0xcc18d8001005a 0xaac458802f0d82 0x4c41c486b30e4a 0x8c1ef40338c52))) (q (q (w 0x8ac0d182d9005a 0xf643408a6d0d82 0x5aa027c6290262 0x1d9444f83590ce6) (w 0x13c27884eb0b76 0x4c41c487250066 0x18a400c8df50ae2 0x1dc4119876b000a)) (q (w 0x1da401f875d06da 0x1fb400e800d0012 0xdb43b88769007e 0x1f5200cc009001a) (w 0x18a40ff88b50ae2 0x45c08a83f88067 0x8e404a80810ece 0x1d6c1ad84150066)))) (q (q (q (w 0x2fc47e820304be 0x8cc3b580050882 0xdb43b8832b0ed2 0x7400680190012) (w 0x153422981048033 0x41c1f083e51322 0x40168025007f 0x742b780050006)) (q (w 0x17e404c8682804b 0x7bc28f80a915c2 0x1af43628697004a 0xaac00288b1005e) (w 0x742b7862918c6 0xb4011803e804b 0x742b780050006 0x152c21688988047))) (q (q (w 0xacc05c85f90a92 0x742b782ab0c52 0x3440008022805f 0x8943628693005e) (w 0xbb2011cc63000a 0xaac1b185dd09c2 0x1af434b8022805f 0x2a52011c025005e)) (q (w 0x12ec559869b09fe 0xcfa012c629046a 0xf0c2ae826104de 0xbe00e856f1652) (w 0xf3c3b28a5f03b5 0x14017875b06de 0x15bc00683550ed6 0x243ae801d0032)))))) (q (q (q (q (q (w 0x1d942278314807f 0x167437083cf0952 0x80c361875b0ece 0x1fb404a855d1652) (w 0xf0c3b5800504c2 0xd5401f832f0eba 0x7400480190ade 0x6ec347403f801a)) (q (w 0x8c400589190202 0x2e197801d0ade 0x23f404e80250435 0xf0c130855d1652) (w 0x96195801d0ade 0x27cc4b788c300f5 0x742b783c313d2 0x14603d8620809f))) (q (q (w 0x15bc1e183ff05a2 0x1446654053803a 0x15bc1e1834710e6 0x13c02980b7003a) (w 0x21341ee405d800a 0x92031c453097a 0x241aa876b000a 0xfc00e8019001a)) (q (w 0x18a4124891e804b 0x641aa80250786 0x9600e800d0012 0xcac1308b290435) (w 0x2c24a861a80cf 0x19a005c3c30556 0x341aa803f004a 0x1dac002801d0032)))) (q (q (q (w 0x105401940098012 0x80c47e825f06b6 0x52c413400d83f6 0xd7c21589308033) (w 0x660038018804b 0x2fea019c4bd0e0d 0xec413403f83a6 0x65c60a883280db)) (q (w 0x24088808e80eb 0x11043f140799056 0x2408d800500f2 0x240cb80750076) (w 0x1d604a800c8077 0x2203cc49b0121 0x1e4023407b81ca 0x2201dc03b0012))) (q (q (w 0xd2c1c5804781b2 0x20609f87e280f3 0x1fc64640858012 0x35346cb873d0306) (w 0x73c14d84eb034e 0x2142a2803b0012 0x1241958074810f 0x21c27583670fce)) (q (w 0x684004811b000a 0x21400385450076 0xb4203ac01d06f2 0x2408d82cf068e) (w 0x1d14072821e810f 0xe0c0bd88330012 0xc8c012825b04ba 0x23fc025882d010e))))) (q (q (q (q (w 0x151401d8885006a 0x2fc03a835f0556 0x1514004811b000a 0xe7a012c07506be) (w 0xec1af80250466 0x159a012c0750a8a 0xb3c01580090236 0xca015c2ab05a2)) (q (w 0x1ac2ac83df0346 0x1418e817d08b2 0x1a9436380090236 0x1fb4544830b0d8a) (w 0xa5401684eb07b2 0x2014185802b0826 0x1c004811b000a 0x13ac54482ab11ea))) (q (q (w 0xe92016c01d0076 0xac0c683590642 0x1ae00484eb10ce 0x8cc14c8a3b073d) (w 0x634275802b0642 0x9401680090076 0xd9c3ee402b8a8a 0xac2a2803b09d6)) (q (w 0x2f3c01d402d804a 0x240cc82990a8a 0xe1c2f44075805a 0x15c224843f04fe) (w 0x9942df81ed0ac2 0xa6411980750672 0xd9c3f8402d805a 0x1c275802b005a)))) (q (q (q (w 0xae00e85450076 0xb601580250fed 0x24bc2de8309129d 0x182c0ab84b90816) (w 0x11e40a080c90c02 0x1f40b6807f110e 0x39414c82330056 0xa9401840578012)) (q (w 0xa64119800900ae 0x24016818d005a 0x2408788328063 0xb601680310056) (w 0xb43fb82e70fc5 0x9600480250056 0xaac0048c7d05d9 0x69424d80788057))) (q (q (w 0x4fc3f4402d832e 0x342018c0250012 0x4022843306ba 0x14401f4001816e) (w 0x14c000805d010e 0x141e1804f00c6 0x65a000c0090236 0x1fb4137403f80c2)) (q (w 0x7461a87fd0fba 0x1684594869a808b 0x2a2c6f8800104c2 0x2f241958031122e) (w 0x684185840f008a 0x2408d800509d6 0x18a400e8007004a 0x1f74005802e8003))))))) (q (q (q (q (q (q (w 0x2408d80050ffe 0x163420a88008017 0x1410188fd10ce 0xd7c19580090236) (w 0x19a017c03b0016 0xec005802f0fd6 0x2408d80050002 0x126c0c7802a8003)) (q (w 0xd7c33c84eb032e 0x51c024880500f6 0x1c01280090002 0x2ca43664001803a) (w 0x16dc2ae8ab10d66 0x1fac6f888990786 0x74275806b0fd2 0x94004811b000a))) (q (q (w 0x2e0048001005a 0x11a015c4eb1a49 0x65c24d834b15fa 0x51c024818d0056) (w 0x24000800b156e 0x600e8007004a 0x2e00082e50061 0x2c01f891b0039)) (q (w 0xfa005c0090002 0x51c0048001079e 0x94003800b156e 0x13fc1484001803a) (w 0x23f44338415094a 0x46c00283810406 0xd7c195882d0012 0x8a005c001010a)))) (q (q (q (w 0x318c41680090236 0x94000882b0fda 0xd2c44380468047 0x8c41388e70936) (w 0x24000800b0fee 0x2e00080090102 0x218416685d10159 0x6e42fc86270c9e)) (q (w 0xdc445881430a3e 0x2dc05d815902da 0x41c0c189ab0006 0x94415811b000a) (w 0xd7c0258bd10556 0x24072893103ba 0x4005883309be 0x331436086850d5a))) (q (q (w 0x12c04383210646 0x1fdc1af803517a2 0x20ac155826d105a 0x2408780250002) (w 0x6000800b1066 0x2c000813f0091 0xf3a000c01d0012 0x2ca44e340038ade)) (q (w 0xd5c5dc40098f3a 0x38c00081cd07da 0x2e00080110002 0xfb406f859b028d) (w 0x2c3b8883306be 0x4940558b028023 0xc8406583430702 0x1240208437056a))))) (q (q (q (q (w 0x400587710022 0xd0c15d801e8023 0x1ae4107821700aa 0x40e683ed0532) (w 0x20140e687d8803b 0x429580010022 0x8e000852a8023 0xb7c1cb860d0495)) (q (w 0x2082012c00101e6 0xb6c06d828d028a 0xad41f685c9069e 0x32b43f7829f086e) (w 0x20f2015c001039a 0x2c3b7802b035e 0xae008885b1062 0x128400081cd0049))) (q (q (w 0x440158802804b 0xac13b80248057 0x46008800b10b6 0xad400980ab0685) (w 0x734309829f086e 0x31a009c0010596 0x744024025995a 0xf400987f1004a)) (q (w 0x14ac008800b0ee2 0xbfc3b1400b8002 0x406b40118002 0x4400587db0027) (w 0x3cc4388236803b 0x1674200899904b6 0x13c43b48b2f07a6 0x227c2ad886704de)))) (q (q (q (w 0xd7c00581cd0c52 0x11343b7875d0002 0x1f64008801d040a 0x9aa00ec001039a) (w 0x68c23f40258002 0x59c66d82448057 0xd7c16b81790ab6 0xb631482e50d5e)) (q (w 0xb4017c7d90fed 0x7344168827046a 0x40058629003a 0x209c075802e805b) (w 0x740e6802d105a 0xda416b402d8002 0xd7c0bc855b12be 0xbe31482e50d5e))) (q (q (w 0x312018c0010fb1 0x3fc17286af05e6 0xc844c48026806b 0x1fe41b582030532) (w 0x2cbc02c83d30b3a 0xd41f680df106e 0x2c0e6811b0206 0x32c44540278002)) (q (w 0x1940ee8a7105de 0xfb414c8217041e 0xee00080ff039a 0x9e01680270039) (w 0x92c049860b10d5 0xc8401080a502be 0x23ac1c0801b048a 0xb8c17286af152a)))))) (q (q (q (q (q (w 0x18a42ad81cd07da 0x3cc005835f1486 0x15dc38a401b8002 0xa8c2ce83191362) (w 0x6c0ba874508d2 0x135443882cd0312 0x13ec0e6863b01e6 0x16d404e88a5105a)) (q (w 0x2c31484050b6e 0xaa40ad401b8002 0xc944cc826705d6 0x73400d81fb0642) (w 0x156c17286af105a 0x18a4202843906be 0x1b4000800b114a 0x6e00e802709f6))) (q (q (w 0x163c15883c50729 0x2eac460855b05e2 0x18a406f835f080a 0x8da010c00b01fe) (w 0x7c10482cd00b6 0xd6410183210186 0x73c1e9859b0b3a 0x2c06f87fd165e)) (q (w 0x8400083ed039a 0x6e00e801b0076 0x20c2010c0311005 0x2f2400540278036) (w 0xb600d883d004e 0x83a01dc00100e1 0xa6435c82171a8a 0x40e6803b07da)))) (q (q (q (w 0x7340168020807b 0x2ca010c0010036 0x407980c30b56 0x746598026805b) (w 0x18042b1403f86be 0x208407981f30496 0xe041de83210186 0x177a022c0011306)) (q (w 0xb42e3841903da 0x5d43a784d503ae 0x219c271804502e6 0x213c2918b2f039e) (w 0x2c1f6835f007e 0x6c01380ff039a 0x760008021003a 0x6c00e803d1005))) (q (q (w 0x13ec08180348037 0x31b4208840c803b 0x8b42b78d128043 0x40c01984bb0d76) (w 0x103c28386490616 0x18a427d84eb186a 0xbdc055886e804f 0x2c3ad82b5077e)) (q (w 0x1d7c321402d8002 0x12542f9896f0872 0xf0c4f980431376 0xe3c190886f13d2) (w 0x10dc15a80f50ed2 0x4c3ad802d00be 0x400880050016 0x157454a869a8023))))) (q (q (q (q (w 0xf0c28082611652 0x4600d80108027 0x9a016c01b0fc5 0x46c01887dd035a) (w 0x1f9400581cd0d5e 0x6c008802d0002 0x4c196821a806b 0x21d412540139652)) (q (w 0x80c0f685bf0642 0x70c1e9859d046e 0x21c400585250fd2 0x41f681cd01e6) (w 0x15740ba8068807b 0xf459483c30026 0x2c3f586af0a4a 0x40e680310fba))) (q (q (w 0x3cc00584fb0056 0xf2005c00109aa 0x6c016800b0ade 0x1d62005c0350022) (w 0x2ac107821304e2 0x407982b48023 0xfb4008400b8016 0x10dc01d85c91042)) (q (w 0x6c3f7829f039a 0x1eca005c0010016 0x2c0e6847b01e6 0xa340a240118002) (w 0xe6c00084190572 0x73401d801f0022 0x400582cb0d72 0x4600080e88017)))) (q (q (q (w 0x712009c00102e1 0x40e8401b8002 0xd600081f8805b 0x3ca01dc00104ad) (w 0x406d403d8002 0x10e00080ec807f 0xada022c001053d 0x417a40478002)) (q (w 0x13e00084188097 0x12ca028c0010689 0x419a40538002 0x15e000828e80ab) (w 0x1ada02dc0010839 0x4351405d8002 0x186000871080bf 0x203a031c0010f35))) (q (q (w 0x40fb40678002 0x1ae000877a80d3 0xe2036c001066d 0x407140398002) (w 0x1d6000827880e3 0x72a03cc0010879 0x4020407b8002 0x20600080f08083)) (q (w 0x7aa041c0010105 0x412540858002 0x600082c0810f 0x227c192832d098d) (w 0x197a046c1fb10ce 0x7a047c62f094a 0x15c01a40918086 0x25602382368127))))))))) (q (q (q (q (q (q (w 0x169204bc0c710b5 0x1d141148399099e 0x20cc314895f02ce 0xd7c41680230306) (w 0x1f8c3b1800b00e2 0x32ba04cc7f70d5e 0x9141c1836108ae 0x2a541068a9102ce)) (q (w 0x1b3a04dc6290a16 0x1b2434686870052 0x5e423a86f10dde 0x2dec28f80ea8053) (w 0x18c41ec8a910052 0x23bc07d823d00aa 0x8541c08a4314a6 0x20b41af802f05ae))) (q (q (w 0x1abc0bc87e31052 0x209c3fb800b0132 0x19c02e801e8053 0xfe01f8090805f) (w 0x10c009c07b0025 0x2ac1a0802e80ab 0x20c21082f703d2 0x26c419402f808a)) (q (w 0x20a402a82c5005e 0x1044168045100e 0x1fdc413800b0052 0x17604082368053) (w 0x15c0c3836b0719 0xd402382370512 0xf401880570102 0x10c03d803a806b)))) (q (q (q (w 0xd40144043803e 0x11e01e80928053 0x34ba021c0670085 0x2ac01f405783d2) (w 0xf4560406785fa 0x1c5e4806a8107 0x24600588470ff6 0x13ac00383fb1005)) (q (w 0xa2049c06b0052 0x1f1c03440999792 0x226410883630416 0x13ac401846b10ce) (w 0x151417286af0052 0x26404dc00b0a3e 0x24601480910126 0x1fec401809b006d))) (q (q (w 0x2c0148091195a 0x24e011806a8123 0x994042809500b5 0x4b401240858466) (w 0x1f403b8089003e 0x1ff40058071010a 0x24c3ed80291792 0xda00fc0910052)) (q (w 0x32b44014025995a 0xdc00e8024806f 0x1aa00ec029003e 0x434017401f800e) (w 0x7c3b787ef0002 0x7e00e802900d6 0x96005891b0fcd 0xd6c105840f0011))))) (q (q (q (q (w 0x13ac2b5851f10ce 0x1401280098c52 0x1cf40bd8026804b 0xde3f4808500fe) (w 0xde01b8041004d 0x185402283bf05f1 0xdc3b4875b03e2 0x1ff2012c005004a)) (q (w 0x943ee891b06ce 0x275c17b402589d6 0x43402d84eb03d2 0x1fbc3b780450002) (w 0x74014801f004a 0xc1b381468003 0xba001c4eb0092 0x1fbc02280551a56))) (q (q (w 0x74001885b003f 0x83470040038052 0x1f743f381790012 0x2c31484eb0d5e) (w 0x5e45de80268013 0x246c06e40258052 0x7400480250052 0x2600180290002)) (q (w 0x17fc5718bf50999 0x12e42508481090e 0xf402d828d1276 0x2c022802900aa) (w 0x2440187ef02f2 0x46c001863b0cea 0x2012000c01d0002 0x242c3454003995a)))) (q (q (q (w 0xc01480ff09d6 0xe00080290126 0x1754022837500b5 0x1fc442880450c26) (w 0x8c005800f1092 0xe00080030052 0x2600580550105 0x1842ff807b1581)) (q (w 0x7624e8071122a 0x2c0e080990eba 0x1ff2011c0030002 0xa40118bc9182e) (w 0x8e0018001001e 0x274200ec00b0039 0x1d6c012c0450c26 0x3c27587670ed2))) (q (q (w 0x760e0801d0016 0x1864146869d1869 0x1804004805b00a2 0xf40e0863b0bfe) (w 0x2ff402540098016 0x2c01e88410fce 0xcc35d8d12804f 0x1fac3f4856d046a)) (q (w 0x24ec31484eb0d5e 0x9c02d8057005f 0x114017403389d6 0x3c00480270066) (w 0x2600e84eb02f2 0x1fec3ee80250ff9 0x3c01484eb0012 0x8c00180010016)))))) (q (q (q (q (q (w 0x200c00388048003 0x1e036885a8007 0x11c03d860d1581 0x12840058031007a) (w 0x6f2004c00100ea 0xc7c004401d8366 0x1f1442440018002 0x812004c00b108e)) (q (w 0x20f400788370676 0x3e0008029002e 0x20f400784510fc9 0x441f8029002e) (w 0x3c00e87f8801f 0xa400b883d107e 0x1654069400f8002 0x3fc1af88c71182))) (q (q (w 0x1fe41028835002f 0x7600580290002 0x15468381f500b5 0x743f28001008a) (w 0x601a8001001e 0x22007c00b1051 0x2c00088490a72 0x7615387fa8013)) (q (w 0x4cc09c807d0715 0x1c4000849b031e 0x9600587670047 0x99c2a682b11331) (w 0x156c1788bab09e2 0x3fc4528983080a 0x3c012862906be 0x8040fa40098012)))) (q (q (q (w 0x11402a805b0f1e 0x2400587e7001f 0x260058001003a 0x76000844d0ec5) (w 0xa72012c0a10001 0xaa434180870762 0x29bc19085f90d8a 0x23c31584ad01f6)) (q (w 0x2740a783f703c6 0x219c00084fb0a3e 0x290c4168807007a 0x18a41af855b003a) (w 0x22c11b40278012 0x5640ba81430e8a 0x298c190803911d6 0x7404681fb04b6))) (q (q (w 0xf426a862906be 0x20b440380010312 0x1fdc0128259004e 0x427d887f0016) (w 0x194140804c803b 0x3d402081290706 0x7c417c835905fa 0x1f8a012c0450c2a)) (q (w 0x56200ec01d001e 0x13c11b80150292 0x22c2f285bf0b7a 0x8cc06a8be7040e) (w 0x2c0cf82a108d2 0x740d88830802b 0x1e44fa401d8002 0x8cc042804300be))))) (q (q (q (q (w 0x9bc10d87690642 0xac452840509de 0xf400784d50eb6 0x18a43b5800509f6) (w 0x18a410683550002 0x74004802306aa 0x8c153875c800b 0x37d2002c001000a)) (q (w 0x1600280230016 0x1600280230edd 0x15340a3823300b1 0xd7c43e82f11306) (w 0x72011c04901fe 0x371a00bc009002e 0x53c04e8b290bde 0x83400e800109f6))) (q (q (w 0x172013c0090c52 0x18240a1808702aa 0x14c0ac85ff0c1a 0x9c00687e90642) (w 0xf40c484d50056 0x834357801d0002 0x2c3f580090c52 0x1bc00a873e8013)) (q (w 0xd94034802100ca 0xac3fe82330b36 0x13ec01e84d501be 0x18a400085570ffe) (w 0x2072006c0ff192a 0x2c00e8023002e 0x740078022802b 0x3c00b80088043)))) (q (q (q (w 0x946f340098042 0x260058009002a 0x13ec00c80070005 0x1fcc006801c8007) (w 0x1c00787dc800f 0x1bf400082a70012 0x2c0048001054e 0x7400080090006)) (q (w 0x32cc00e4003800a 0x371444f400786be 0x213c11988c105e2 0x25c128801e8013) (w 0x2e005800109f6 0x3fc1af80070011 0x7400280030016 0xb403d8d2a800b))) (q (q (w 0x1cc01f805f0076 0x7d40098d2a800f 0x1cc003803f009e 0x34ac0334007808a) (w 0x4400d80630076 0x11400384210102 0x9cc00180050fde 0x40d880010006)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h63 h64 h78 h79 h92 h100 h106 h107 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨(R Z189 u100 100),Z1182,(R (R u106 Z2166 106) u122 122),Z3323⟩,⟨Z528,Z1393,Z2444,Z3706⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2684 120),Z3988⟩⟩,⟨⟨⟨Z35,Z4098,Z35,Z35⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u79 Z346 79),Z1225,(R (R Z2274 u100 100) u107 107),Z3445⟩,⟨Z570,Z1500,Z2511,Z3816⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1678 1) 37),Z2771,Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R (R Z2352 u14 14) u42 42),Z3521⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1536 78),(R Z2592 u122 122),Z3904⟩,⟨(R Z904 u20 20),(R u36 Z1771 36),(R u120 Z2842 120),(R Z4031 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1133 21),(R u120 Z2047 120),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z496 78),(R Z1339 u122 122),(R u78 Z2375 78),Z3632⟩,⟨(R u79 Z753 79),(R u63 Z1562 63),Z2643,Z3927⟩,⟨Z955,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2906 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4084 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,Z1905,(R u121 Z2942 121)⟩,⟨Z286,Z1213,Z2181,Z3328⟩,⟨(R Z538 u15 15),(R u21 Z1455 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u79 (R u78 Z807 78) 79),Z1640,(R Z2697 u100 100),Z3992⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4125 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1062 85),Z1957,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z375 u136 136),Z1235,(R u37 Z2284 37),Z3488⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1511,Z2560,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),Z4014⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z3199⟩,⟨Z455,Z1294,Z2358,Z3545⟩,⟨(R u78 Z654 78),(R u78 Z1540 78),Z2607,Z3910⟩,⟨Z922,Z1782,(R u120 Z2888 120),Z4036⟩⟩,⟨⟨Z152,(R u21 Z1143 21),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨(R u106 Z500 106),Z1358,Z2387,Z3661⟩,⟨(R u79 Z771 79),Z1580,Z2647,Z3933⟩,⟨Z967,(R u37 Z1874 37),(R u120 Z2910 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u37 Z1910 37),(R u121 Z3027 121)⟩,⟨(R u78 Z293 78),(R u120 Z1217 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u79 Z544 79),(R Z1470 u157 157),Z2482,Z3755⟩,⟨(R u79 Z811 79),(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),Z4000⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4130 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z404,(R u57 Z1248 57),(R Z2299 u173 173),Z3496⟩,⟨Z613,(R Z1521 u14 14),(R (R Z2566 u58 58) u178 178),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),Z2797,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4152,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1108 85),(R u36 Z2016 36),(R Z3209 u122 122)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3598⟩,⟨(R u78 Z709 78),Z1544,(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z926,(R (R Z1813 u100 100) u107 107),(R u120 Z2896 120),Z4042⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1157 85),(R u57 Z2080 57),(R u120 Z3308 120)⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2399 63),Z3668⟩,⟨(R u79 Z776 79),(R u79 Z1587 79),(R u36 Z2661 36),Z3938⟩,⟨Z971,(R u37 Z1885 37),(R u57 Z2925 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z3084⟩,⟨(R u79 Z334 79),(R u120 Z1221 120),(R u106 Z2261 106),Z3427⟩,⟨(R Z562 u107 107),(R u85 Z1482 85),Z2486,Z3769⟩,⟨(R u78 Z815 78),Z1659,(R u101 (R u85 Z2745 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 Z1972 37),(R Z3155 u127 127)⟩,⟨(R u1 Z415 1),(R u121 Z1268 121),Z2329,Z3505⟩,⟨(R Z617 u92 92),(R u78 Z1529 78),Z2586,(R Z3900 u20 20)⟩,⟨Z883,(R u106 Z1758 106),(R u63 Z2824 63),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u36 Z2029 36),(R u63 Z3231 63)⟩,⟨(R u106 Z489 106),Z1331,(R u78 Z2371 78),Z3608⟩,⟨(R u78 Z720 78),Z1553,Z2636,Z3923⟩,⟨Z932,(R u36 Z1824 36),(R u120 Z2900 120),Z4047⟩⟩,⟨⟨Z178,(R u85 Z1169 85),(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨Z516,(R Z1389 u92 92),(R (R Z2429 u107 107) u127 127),Z3694⟩,⟨Z796,Z1606,Z2677,Z3984⟩,⟨Z981,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨(R Z191 u100 100),Z1190,(R (R u106 Z2167 106) u122 122),Z3325⟩,⟨Z532,Z1447,Z2450,Z3742⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u101 Z1938 101),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z349 u69 69),(R u120 Z1226 120),Z2276,Z3449⟩,⟨Z576,Z1501,(R u121 Z2516 121),Z3817⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),(R Z2776 u56 56),Z4011⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1282,(R (R Z2354 u14 14) u42 42),Z3522⟩,⟨(R u79 (R u78 Z647 78) 79),Z1537,(R Z2593 u122 122),Z3905⟩,⟨(R Z906 u20 20),(R u36 Z1773 36),Z2851,(R Z4032 u20 20)⟩⟩,⟨⟨Z139,(R u21 Z1140 21),(R u120 Z2051 120),(R u120 Z3301 120)⟩,⟨(R u78 Z497 78),(R (R Z1340 u92 92) u122 122),Z2382,Z3635⟩,⟨(R u79 Z756 79),(R u63 Z1566 63),Z2644,(R Z3930 u107 107)⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2907 120),(R Z4055 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4085,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1027,(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨(R u78 Z287 78),Z1214,Z2183,Z3357⟩,⟨(R u79 Z539 79),(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u79 Z808 79),Z1641,Z2700,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),Z1958,(R u57 Z3111 57)⟩,⟨Z400,(R u57 Z1239 57),(R u37 Z2285 37),Z3489⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1513,(R (R Z2562 u58 58) u178 178),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u120 Z2792 120),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R Z3205 u122 122)⟩,⟨Z459,Z1296,(R u78 Z2359 78),Z3546⟩,⟨(R u79 Z656 79),Z1541,Z2610,Z3911⟩,⟨Z923,Z1785,(R u120 Z2893 120),Z4037⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1144 21),(R Z2059 u100 100),(R u120 Z3305 120)⟩,⟨(R u106 Z501 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3663⟩,⟨(R u79 Z772 79),(R u79 Z1582 79),Z2649,Z3934⟩,⟨Z968,(R u37 Z1875 37),(R u120 Z2911 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R u121 Z3029 121)⟩,⟨(R Z296 u69 69),(R u120 Z1218 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨Z546,(R u85 Z1475 85),Z2483,Z3756⟩,⟨(R u79 Z812 79),Z1656,(R u37 (R u21 Z2720 21) 37),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4131 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u121 Z3137 121)⟩,⟨Z405,(R u57 Z1251 57),(R u101 Z2304 101),Z3500⟩,⟨(R Z614 u92 92),(R Z1524 u14 14),(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1737 u42 42),Z2804,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u36 Z2022 36),(R Z3210 u122 122)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3602⟩,⟨(R u78 Z714 78),(R u78 Z1545 78),(R (R Z2618 u59 59) u179 179),Z3920⟩,⟨Z927,(R Z1814 u100 100),(R u120 Z2897 120),Z4043⟩⟩,⟨⟨Z172,(R u85 Z1166 85),(R u57 Z2083 57),(R u120 Z3310 120)⟩,⟨(R u106 Z505 106),Z1384,(R Z2404 u15 15),Z3670⟩,⟨Z777,(R u79 Z1591 79),(R (R Z2669 u20 20) u56 56),(R Z3981 u20 20)⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1045 21),(R u101 Z1933 101),Z3095⟩,⟨(R u79 Z335 79),Z1222,(R u106 Z2262 106),Z3428⟩,⟨Z565,(R u85 Z1487 85),Z2487,Z3773⟩,⟨(R u78 Z816 78),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z4005⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u37 Z1974 37),Z3158⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2332,Z3506⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1530,(R Z2588 u122 122),Z3901⟩,⟨Z900,(R Z1761 u100 100),(R Z2829 u56 56),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R Z2035 u56 56),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R (R Z1336 u92 92) u122 122),(R u106 Z2372 106),Z3611⟩,⟨(R u78 Z721 78),(R u63 Z1557 63),Z2639,Z3924⟩,⟨Z934,(R u36 Z1825 36),(R u120 Z2901 120),Z4048⟩⟩,⟨⟨Z179,(R u85 Z1170 85),(R u106 Z2154 106),Z3319⟩,⟨Z520,(R Z1390 u92 92),Z2435,Z3697⟩,⟨Z797,Z1609,(R u120 Z2678 120),Z3985⟩,⟨Z982,(R u101 Z1892 101),(R u121 Z2935 121),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4077,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1018,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨(R u78 Z284 78),Z1196,(R (R u106 Z2168 106) u122 122),Z3326⟩,⟨(R Z533 u15 15),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2688,Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R (R Z3104 u92 92) u122 122)⟩,⟨Z353,(R u120 Z1227 120),(R u37 Z2278 37),Z3473⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1504,Z2541,Z3820⟩,⟨Z822,(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),Z4012⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1288,(R (R Z2355 u14 14) u42 42),Z3524⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1538 78),Z2594,(R Z3908 u107 107)⟩,⟨Z920,(R u36 Z1774 36),(R Z2858 u127 127),Z4034⟩⟩,⟨⟨Z141,(R u21 Z1141 21),Z2052,Z3302⟩,⟨(R u106 (R u78 Z498 78) 106),Z1341,Z2383,Z3639⟩,⟨(R u79 Z761 79),(R u63 Z1571 63),Z2645,Z3931⟩,⟨(R Z957 u20 20),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2908 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨(R u78 Z288 78),(R u120 Z1215 120),Z2185,Z3390⟩,⟨Z541,(R u21 Z1458 21),Z2466,Z3752⟩,⟨(R u79 Z809 79),(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4127 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨Z401,(R u57 Z1242 57),(R u37 Z2287 37),Z3491⟩,⟨Z600,Z1515,(R (R Z2563 u58 58) u178 178),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1724 36),(R u120 Z2793 120),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R Z3206 u122 122)⟩,⟨Z462,Z1305,(R u106 Z2361 106),Z3557⟩,⟨(R u78 Z705 78),(R u78 Z1542 78),Z2613,Z3913⟩,⟨Z924,Z1810,(R u120 Z2894 120),(R Z4040 u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1154 u151 151),Z2064,Z3306⟩,⟨(R u78 Z502 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2390 63),Z3665⟩,⟨(R u79 Z773 79),Z1584,(R u36 Z2650 36),Z3935⟩,⟨Z969,(R u37 Z1878 37),(R u57 Z2923 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u121 Z3040 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u79 Z550 79),(R u85 Z1478 85),Z2484,Z3757⟩,⟨(R u79 Z813 79),(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z3138 121)⟩,⟨Z406,Z1256,(R u101 Z2317 101),Z3501⟩,⟨(R Z615 u92 92),(R Z1525 u14 14),Z2579,Z3895⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1755 106),Z2806,(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u36 Z2024 36),(R u63 Z3225 63)⟩,⟨(R u78 Z486 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 (R u78 Z2368 78) 106),Z3603⟩,⟨(R u78 Z718 78),(R u78 Z1546 78),(R (R Z2619 u59 59) u179 179),Z3921⟩,⟨Z929,(R u36 Z1819 36),(R u120 Z2898 120),Z4044⟩⟩,⟨⟨Z173,(R u85 Z1167 85),(R Z2086 u42 42),(R Z3313 u127 127)⟩,⟨Z512,Z1387,(R u79 Z2412 79),Z3689⟩,⟨Z794,(R u79 Z1596 79),(R u120 Z2674 120),(R Z3982 u20 20)⟩,⟨Z979,(R u101 Z1889 101),(R u57 Z2927 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R Z3099 u122 122)⟩,⟨(R u79 Z343 79),(R u120 Z1223 120),(R u106 Z2265 106),Z3430⟩,⟨Z566,(R u85 Z1488 85),Z2488,Z3800⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1672 1) 37),Z2753,Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R Z1983 u167 167),Z3166⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),Z2343,Z3517⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1532 78),(R Z2589 u122 122),Z3902⟩,⟨Z901,Z1765,(R u120 Z2838 120),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R u120 Z2045 120),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1337 u92 92) u122 122),(R u106 (R u78 Z2373 78) 106),Z3612⟩,⟨(R u78 Z722 78),Z1558,Z2641,Z3925⟩,⟨Z936,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2902 120),Z4050⟩⟩,⟨⟨Z181,(R u85 Z1171 85),(R u106 Z2158 106),Z3321⟩,⟨Z521,(R Z1391 u92 92),Z2437,Z3701⟩,⟨(R (R Z798 u14 14) u15 15),Z1614,(R u120 Z2680 120),Z3986⟩,⟨Z983,(R u101 Z1894 101),(R u121 Z2936 121),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4083 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨Z285,(R (R Z1205 u20 20) u56 56),(R (R u106 Z2169 106) u122 122),Z3327⟩,⟨(R Z534 u15 15),(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u79 (R u78 Z806 78) 79),Z1636,(R u120 Z2691 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z3105⟩,⟨Z372,(R u120 Z1228 120),(R u37 Z2281 37),Z3475⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1507,Z2548,Z3821⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z4013⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1293,(R u106 Z2356 106),Z3525⟩,⟨(R u78 Z650 78),Z1539,Z2606,Z3909⟩,⟨Z921,(R u36 Z1775 36),(R u120 Z2887 120),Z4035⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),(R u120 Z2053 120),Z3303⟩,⟨Z499,Z1355,(R u63 Z2385 63),Z3641⟩,⟨(R u79 Z767 79),(R Z1574 u15 15),Z2646,Z3932⟩,⟨(R Z959 u20 20),(R u37 Z1873 37),(R u120 Z2909 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z290 78),Z1216,Z2188,Z3412⟩,⟨(R u79 Z543 79),(R u21 Z1462 21),Z2470,Z3753⟩,⟨(R u79 Z810 79),(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4128 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z403,(R u57 Z1245 57),(R u37 Z2291 37),Z3495⟩,⟨(R Z612 u92 92),Z1518,(R (R Z2565 u58 58) u178 178),Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1725 36),(R u120 Z2794 120),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),Z2011,(R Z3207 u122 122)⟩,⟨Z473,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2362 78) 106),Z3559⟩,⟨(R u78 Z707 78),(R u78 Z1543 78),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨Z925,(R (R Z1812 u100 100) u107 107),(R u120 Z2895 120),Z4041⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1156 85),(R u57 Z2076 57),(R u120 Z3307 120)⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3666⟩,⟨(R u79 Z775 79),(R u79 Z1585 79),(R u36 Z2655 36),Z3937⟩,⟨Z970,(R u37 Z1879 37),(R u57 Z2924 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u92 92),(R Z1931 u166 166),Z3052⟩,⟨(R u79 Z331 79),Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2485,Z3765⟩,⟨(R u78 Z814 78),(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 Z3150 121)⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),Z2325,Z3503⟩,⟨(R Z616 u92 92),Z1527,Z2583,Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1756 106),(R u63 Z2823 63),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2026,(R u63 Z3226 63)⟩,⟨Z488,Z1322,(R u78 Z2370 78),Z3606⟩,⟨(R u78 Z719 78),Z1548,Z2630,(R Z3922 u20 20)⟩,⟨Z930,(R u36 Z1822 36),(R u120 Z2899 120),Z4045⟩⟩,⟨⟨Z175,(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨Z515,(R Z1388 u92 92),(R u79 Z2417 79),Z3690⟩,⟨Z795,(R Z1601 u127 127),Z2675,Z3983⟩,⟨Z980,(R u101 Z1890 101),(R u57 Z2928 57),(R Z4069 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R u101 Z1936 101),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u79 Z344 79),(R u120 Z1224 120),Z2268,Z3443⟩,⟨Z567,Z1496,(R u57 Z2490 57),Z3810⟩,⟨(R u78 Z818 78),(R u37 (R u1 Z1677 1) 37),Z2770,Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1079 21),(R u101 Z1985 101),Z3167⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R (R Z2351 u14 14) u42 42),Z3519⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1533,(R Z2591 u122 122),Z3903⟩,⟨Z903,(R u36 Z1770 36),(R u120 Z2839 120),(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),Z2046,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 Z495 106),(R (R Z1338 u92 92) u122 122),(R u106 (R u78 Z2374 78) 106),Z3613⟩,⟨(R u78 Z723 78),(R u63 Z1560 63),Z2642,Z3926⟩,⟨Z954,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2903 120),Z4051⟩⟩,⟨⟨Z184,Z1180,(R (R u106 Z2164 106) u122 122),Z3322⟩,⟨Z522,(R Z1392 u92 92),Z2439,Z3703⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2682,Z3987⟩,⟨Z985,(R u101 Z1895 101),(R u121 Z2937 121),Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
