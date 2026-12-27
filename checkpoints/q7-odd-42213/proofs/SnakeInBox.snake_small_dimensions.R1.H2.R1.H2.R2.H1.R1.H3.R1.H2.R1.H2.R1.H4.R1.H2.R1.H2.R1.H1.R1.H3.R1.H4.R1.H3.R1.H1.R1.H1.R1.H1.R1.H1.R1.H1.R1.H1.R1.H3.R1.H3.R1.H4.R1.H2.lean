import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139653278580836) (lf 286739) (lf 286739)) (lf 16040452263) (lf 105181121531399715726983244) (lf 3309867)) (node (lf 114910844559501) (lf 12819325083) (lf 127008828350631) (lf 3424615)) (node (lf 1261021641035644936) (lf 1908935) (lf 679987) (lf 138548666662936)) (node (lf 25841275035655) (lf 14698586323) (lf 9445881518900173848766) (lf 11275165736))) (node (node (lf 2483200005) (lf 97318390276241) (lf 53332690001999) (lf 3506497)) (node (lf 7748434236364146507923) (lf 4228341791) (lf 1117020816129425576) (lf 3359091)) (node (lf 1286173) (lf 1925327) (lf 2040055) (lf 139648446742556)) (node (lf 10920688686960707141640) (lf 14295802005) (lf 3293443) (lf 139650057355316))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 53332690051153) (lf 3359055)) (node (lf 99516071190675) (lf 1614019) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 123156108116120) (lf 8707854109071898083468) (lf 17114833147) (lf 11275624488)) (node (lf 1532077) (lf 16711868569) (lf 3211543) (lf 16913031292))) (node (node (lf 9731907717) (lf 1107989974287171734) (lf 1603340847750348836) (lf 3293533)) (node (lf 17044108140551) (lf 8412670172895966150788) (lf 140203773452495) (lf 85772107743256)) (node (lf 55528894275589) (lf 13893165199) (lf 140754468831452) (lf 1925155)) (node (lf 15906218125) (lf 14832853203) (lf 3227941) (lf 15772336214)))) (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 3288719401) (lf 121510733455517) (lf 3391797)) (node (lf 7674638256168252850312) (lf 1126004372998078618) (lf 9076843046387410583718) (lf 3178861)) (node (lf 153933305774088) (lf 1613961) (lf 2023635) (lf 92369446043676)) (node (lf 10847144907794593103878) (lf 14698569875) (lf 141304358969569) (lf 139649252048936))) (node (node (lf 11074084997) (lf 3959857203) (lf 53332689936415) (lf 3227973)) (node (lf 46730922074131) (lf 8523341855) (lf 876643) (lf 3252619)) (node (lf 6241361933) (lf 1679437) (lf 16577781975) (lf 12080021534)) (node (lf 101716168319113) (lf 1540282755446358038) (lf 3449251) (lf 14362894422))) (node (node (lf 11208417415) (lf 101167217918100) (lf 193520556818512) (lf 3391829)) (node (lf 86321931657349) (lf 1613893) (lf 139104127393965) (lf 3473791)) (node (lf 417827) (lf 7449747535) (lf 17114816699) (lf 1597475)) (node (lf 1925295) (lf 1745049) (lf 3424537) (lf 123159530176596))) (node (node (lf 11342651529) (lf 16711622837) (lf 1062977070778040516) (lf 3408225)) (node (lf 47830836371463) (lf 12027664488512300269574) (lf 7449976913) (lf 92369177608216)) (node (lf 95119098552453) (lf 6510223439) (lf 1720444884832075838) (lf 2031779)) (node (lf 3288719375) (lf 68725987057755) (lf 3309863) (lf 125359358771296)))) (node (node (node (node (lf 1597575) (lf 16912449643) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 139103053717709) (lf 3178813)) (node (lf 5570224147) (lf 434221) (lf 15638257893) (lf 3285391)) (node (lf 17044376608787) (lf 630851) (lf 2056371) (lf 116558702215196)) (node (lf 15503532199) (lf 1531274456545771588) (lf 141304157634784) (lf 117659824472116))) (node (node (lf 1105927) (lf 12550840499) (lf 69825364418639) (lf 3293511)) (node (lf 46731190542357) (lf 17114325167) (lf 1925347) (lf 3309947)) (node (lf 34636696838159) (lf 6241755205) (lf 141303956185273) (lf 15033171998)) (node (lf 8560118005452542083208) (lf 122609976631447) (lf 3178761) (lf 15302418532))) (node (node (lf 1122313) (lf 12819308723) (lf 15504023779) (lf 3539285)) (node (lf 99516339626117) (lf 11953940561512599404548) (lf 8523735143) (lf 10939924496)) (node (lf 1859747) (lf 5302181903) (lf 8389501021) (lf 14228414548)) (node (lf 1417261) (lf 2039961) (lf 3162395) (lf 15772319828))) (node (node (lf 112710479126669) (lf 101716973658265) (lf 1892455) (lf 3514795)) (node (lf 118207768879251) (lf 15503909063) (lf 1657385143260282928) (lf 116558433779736)) (node (lf 125905424130181) (lf 14027448465) (lf 141304358985919) (lf 17046986878)) (node (lf 7449468967) (lf 53332555767885) (lf 3424553) (lf 16644833376)))) (node (node (node (node (lf 1089541) (lf 16913465468) (lf 1089541) (lf 1089541)) (lf 401449) (lf 1826911) (lf 3375425)) (node (lf 10403111059) (lf 1024045) (lf 15638257833) (lf 3457393)) (node (lf 10404369013426366930962) (lf 1695949) (lf 1126035161941164210) (lf 10469859356)) (node (lf 8486285992611741450374) (lf 14295916741) (lf 3219847) (lf 12080472116))) (node (node (lf 4764803079) (lf 1482805) (lf 140202699612375) (lf 3244363)) (node (lf 46732801187861) (lf 565315) (lf 7315693645) (lf 3441021)) (node (lf 10551960982613777399830) (lf 15906513101) (lf 8389615707) (lf 2031646)) (node (lf 483363) (lf 1843415) (lf 3457297) (lf 1925315))) (node (node (lf 9739988966106397196292) (lf 855785096216887446) (lf 59930162274341) (lf 3473751)) (node (lf 7822122132367603810436) (lf 14295801989) (lf 8523735087) (lf 117657408552976)) (node (lf 29139809902597) (lf 14966989007) (lf 1153060609606910172) (lf 15033720928)) (node (lf 11879686285) (lf 6241869907) (lf 3359007) (lf 123159664394326))) (node (node (lf 9961593105863934074886) (lf 483355) (lf 1612349146651181094) (lf 3424613)) (node (lf 14429642887) (lf 127008023044231) (lf 1007699) (lf 126454038577176)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 9445881521099734106334) (lf 116559507521576)) (node (lf 12819243183) (lf 53332555702301) (lf 3162411) (lf 15301697636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 114910844690577) (lf 16845889723) (lf 131407143297191) (lf 3457383)) (node (lf 153933305790484) (lf 1630345) (lf 1666398938913718322) (lf 139648178307096)) (node (lf 56628003282983) (lf 14295916691) (lf 9408965512754617893054) (lf 15771959336))) (node (node (lf 4630683653) (lf 97318457409704) (lf 69825498701911) (lf 3522881)) (node (lf 1220629) (lf 8523341883) (lf 1925227) (lf 3391859)) (node (lf 6241361947) (lf 1794243) (lf 17114783975) (lf 286750)) (node (lf 1333088032240467976) (lf 990909030104334484) (lf 3326211) (lf 14227767363))) (node (node (lf 11208302727) (lf 101716973740197) (lf 1585320401457348688) (lf 3440975)) (node (lf 99516339626131) (lf 1630403) (lf 139104127590605) (lf 3383707)) (node (lf 1335331) (lf 1695823) (lf 16980599003) (lf 12080021539)) (node (lf 1925293) (lf 1843413) (lf 3277079) (lf 17046683715))) (node (node (lf 92919001325701) (lf 1107989973884518550) (lf 130307497681061) (lf 3342685)) (node (lf 47830836387863) (lf 1630279) (lf 140203773452463) (lf 10200793112)) (node (lf 88253503491431971867082756) (lf 16040845519) (lf 2089087) (lf 1335403)) (node (lf 1433647) (lf 14698569883) (lf 3309861) (lf 16644751446)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 139103053766813) (lf 3473717)) (node (lf 1204243) (lf 483381) (lf 9076870068535266164902) (lf 3309933)) (node (lf 10268893333) (lf 1908873) (lf 2023603) (lf 98966515908636)) (node (lf 11745435815) (lf 8043744303020015894674) (lf 141304224751841) (lf 12080144436))) (node (node (lf 11074183301) (lf 3557187603) (lf 69825498701855) (lf 3342661)) (node (lf 46732801122323) (lf 69823216705567) (lf 1007723) (lf 3449251)) (node (lf 990879889489084556) (lf 5436448837) (lf 2023655) (lf 548894)) (node (lf 6789194545579406164104) (lf 1540278906820018198) (lf 3482023) (lf 15033172035))) (node (node (lf 13355901063) (lf 828761849185206420) (lf 193520556802128) (lf 3424597)) (node (lf 99516339658901) (lf 55531042086981) (lf 1067481769849749676) (lf 3506559)) (node (lf 1351843) (lf 5436465167) (lf 9372081034554964132026) (lf 1335363)) (node (lf 1532067) (lf 2040033) (lf 3473689) (lf 125358553464916))) (node (node (lf 86321394720901) (lf 12416524441) (lf 1062977070778040484) (lf 3440993)) (node (lf 10256524826167014998022) (lf 12027736546106338197510) (lf 7449747505) (lf 98966247473176)) (node (lf 125905692598437) (lf 6510223437) (lf 1720444884831944766) (lf 16912449571)) (node (lf 7449485359) (lf 53332555816989) (lf 3326247) (lf 126458870415456)))) (node (node (node (node (lf 1335443) (lf 16913358972) (lf 1335443) (lf 1335443)) (lf 3288703017) (lf 121510330736797) (lf 3277117)) (node (lf 82814444134824463330082835) (lf 434205) (lf 128108608659625) (lf 3375473)) (node (lf 50029859676187) (lf 745551) (lf 1859795) (lf 117658213859356)) (node (lf 127004935774343) (lf 1531274456545771540) (lf 3162371) (lf 123157382692916))) (node (node (lf 1006706695) (lf 12148170899) (lf 52232641437727) (lf 3342663)) (node (lf 29138736029701) (lf 139650796044462) (lf 2056427) (lf 3375485)) (node (lf 52228882882575) (lf 7315497029) (lf 1153058410315186360) (lf 15301640222)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 3227913) (lf 15436636262))) (node (node (lf 22541666164743) (lf 12819308711) (lf 8634112179769926238370) (lf 3359063)) (node (lf 117108525670533) (lf 14295867589) (lf 7449927759) (lf 98965710602256)) (node (lf 1351717) (lf 7449862223) (lf 1711436586065690716) (lf 14362001443)) (node (lf 368677) (lf 1117015867253227672) (lf 3244315) (lf 16644735060))) (node (node (lf 918828892453707908) (lf 136901614280873) (lf 61029808365639) (lf 3539297)) (node (lf 10268893319) (lf 15503777927) (lf 202317522141232) (lf 117657945423896)) (node (lf 125906229502117) (lf 14027432081) (lf 141304358953199) (lf 98967321215016)) (node (lf 7449600047) (lf 68725987057749) (lf 3457321) (lf 138553498501216)))) (node (node (node (node (lf 1409359877) (lf 17047683198) (lf 1409359877) (lf 1409359877)) (lf 3288670225) (lf 53332690034775) (lf 3408193)) (node (lf 12013723795) (lf 1024029) (lf 16712016101) (lf 3482023)) (node (lf 120409073885339) (lf 1679555) (lf 17114800375) (lf 15771861020)) (node (lf 1384489) (lf 14295916693) (lf 3227907) (lf 15772057652))) (node (node (lf 2617434119) (lf 3557187621) (lf 140202699579599) (lf 3260747)) (node (lf 46732801122309) (lf 581699) (lf 7315693613) (lf 3473789)) (node (lf 10551960982613777399822) (lf 15906480325) (lf 8523833435) (lf 16912449566)) (node (lf 10994736881380318609442) (lf 16711950551) (lf 3522833) (lf 2031683))) (node (node (lf 9740061023700435124228) (lf 1107989974287270054) (lf 1603340847750594628) (lf 3490135)) (node (lf 1237015) (lf 15369543813) (lf 69826438291535) (lf 9664552976)) (node (lf 55528894308389) (lf 16040730831) (lf 140754468946156) (lf 15302156388)) (node (lf 15906250925) (lf 8255152219) (lf 3408159) (lf 125358687682646))) (node (node (lf 113261375774854) (lf 1007675) (lf 1612345298024710182) (lf 3457381)) (node (lf 963853893275631750) (lf 8486466157489704943750) (lf 1007667) (lf 10201423896)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 9445881521099734106302) (lf 117659019165736)) (node (lf 16040468655) (lf 68725987057693) (lf 3195179) (lf 15772450916))))) (node (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 105181121517887267174711324) (lf 3227955)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 9076870068535266394310) (lf 3506535)) (node (lf 1261021641035644936) (lf 1712325) (lf 2056439) (lf 10469269532)) (node (lf 56627600613383) (lf 14698602707) (lf 141304359002361) (lf 16644374568))) (node (node (lf 4630814725) (lf 97318457409680) (lf 53332690001951) (lf 3547567)) (node (lf 15944596496403) (lf 4228243487) (lf 893035) (lf 3424627)) (node (lf 1946329101) (lf 1925339) (lf 17114783959) (lf 1335326)) (node (lf 1333091880732508168) (lf 1761367) (lf 3350935) (lf 14228676692))) (node (node (lf 10134610055) (lf 101716973625493) (lf 193520556818524) (lf 3178833)) (node (lf 117108525670547) (lf 1728707) (lf 139104127590573) (lf 3408255)) (node (lf 303139) (lf 5436465223) (lf 16980598971) (lf 12080930868)) (node (lf 1433763) (lf 16711950549) (lf 3375385) (lf 17047249022))) (node (node (lf 11342520453) (lf 12416622761) (lf 130307766132901) (lf 3318163)) (node (lf 47830433718279) (lf 56630687948871) (lf 1076488969238724782) (lf 10200834072)) (node (lf 88255274414894044026257412) (lf 14966972559) (lf 69826438225983) (lf 1925283)) (node (lf 3288719399) (lf 1810525) (lf 3211559) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 2031723) (lf 1204359) (lf 1204359)) (lf 3288719377) (lf 139103322218709) (lf 3506485)) (node (lf 1543675923) (lf 483357) (lf 9076870067985174806694) (lf 3342701)) (node (lf 6789122479188201341064) (lf 1044949476048404616) (lf 2056419) (lf 10469531676)) (node (lf 127005338443943) (lf 1744981) (lf 141304291885280) (lf 13087703092))) (node (node (lf 13221666949) (lf 11289668610479358230546) (lf 69825364451415) (lf 3211591)) (node (lf 15944596496389) (lf 11732696719070832476190) (lf 1941739) (lf 3187075)) (node (lf 990878240020267148) (lf 6241787981) (lf 2023639) (lf 14227767326)) (node (lf 8560118009301034123428) (lf 1540282755446259734) (lf 3547567) (lf 15033983072))) (node (node (lf 13356032135) (lf 99517749035156) (lf 1859683) (lf 3473749)) (node (lf 99516071190661) (lf 55531042021381) (lf 1135037413930401964) (lf 3539327)) (node (lf 1368227) (lf 6375989319) (lf 2072701) (lf 1597603)) (node (lf 1925307) (lf 1843353) (lf 3490073) (lf 126458065109076))) (node (node (lf 95117487743109) (lf 16711622825) (lf 1044961022799544484) (lf 3473761)) (node (lf 10256777031044682629126) (lf 15503843527) (lf 202317522370640) (lf 10201096216)) (node (lf 99517145063557) (lf 6510223377) (lf 1720444884026638398) (lf 16912769148)) (node (lf 4228243495) (lf 68725718605909) (lf 3375401) (lf 15033262176)))) (node (node (node (node (lf 1597587) (lf 17046683755) (lf 1597587) (lf 1597587)) (lf 401453) (lf 139103053717661) (lf 3277119)) (node (lf 10134659219) (lf 1024053) (lf 16712016103) (lf 3408241)) (node (lf 50029859659795) (lf 745539) (lf 1859763) (lf 123155772080156)) (node (lf 15503581351) (lf 1531270608053633044) (lf 3187075) (lf 125356405981236))) (node (node (lf 1543577607) (lf 1532083) (lf 69825364418591) (lf 3162443)) (node (lf 46730922074117) (lf 516145) (lf 1941613) (lf 3391869)) (node (lf 52231030431767) (lf 7315628109) (lf 2056315) (lf 15435874334)) (node (lf 8560118009301034107016) (lf 1761493) (lf 3211535) (lf 1925187))) (node (node (lf 22541666164741) (lf 12416508055) (lf 1876069) (lf 3408215)) (node (lf 117110136348821) (lf 15369609413) (lf 7449927727) (lf 13087408144)) (node (lf 29140078370853) (lf 7449731087) (lf 141304224768237) (lf 14362632278)) (node (lf 892973) (lf 1794139) (lf 3277083) (lf 138552693194836))) (node (node (lf 1171471) (lf 1116994424494424216) (lf 61029808136231) (lf 3375461)) (node (lf 14429659287) (lf 127008023109831) (lf 202317387923504) (lf 123155503644696)) (node (lf 125905692565637) (lf 1728595) (lf 141304358887615) (lf 11274838056)) (node (lf 7449468943) (lf 53332555767837) (lf 3506473) (lf 139653010145376)))) (node (node (node (lf 2483101701) (lf 401425) (lf 69825498701915) (lf 3440961)) (node (lf 14161207443) (lf 11658900732827557789724) (lf 15638241449) (lf 3506545)) (node (lf 119857237680274) (lf 1794253) (lf 16712130791) (lf 16644276252)) (node (lf 10920688686960707141640) (lf 117112149942421) (lf 3252619) (lf 16644472884))) (node (node (lf 4764917767) (lf 3557187605) (lf 1008928926708973774) (lf 3293515)) (node (lf 83418980840616371454885892) (lf 680003) (lf 8389501005) (lf 3506557)) (node (lf 10551960982613777367054) (lf 15906611405) (lf 8523833403) (lf 17046683678)) (node (lf 1433773) (lf 2040023) (lf 3522835) (lf 2031811))) (node (node (lf 9731907719) (lf 1107989974287270038) (lf 1603340847750594596) (lf 3539287)) (node (lf 17044108140563) (lf 125907840311429) (lf 69826438291503) (lf 16644177936)) (node (lf 55528088969221) (lf 14966972615) (lf 140754468946140) (lf 15436374118)) (node (lf 11611185293) (lf 6241869851) (lf 3522847) (lf 126458199326806))) (node (node (lf 44531361898505) (lf 4228341811) (lf 1612349146650951718) (lf 3539301)) (node (lf 1253401) (lf 1630405) (lf 811091) (lf 15771828248)) (node (lf 8412526040113556504708) (lf 6107619411) (lf 9445881521099733975230) (lf 123156577386536)) (node (lf 12819226791) (lf 68725718556749) (lf 3244331) (lf 16644866148))))) (node (node (node (node (node (lf 1204357) (lf 16644882534) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 139103053766869) (lf 3375413)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 9076870068535266394278) (lf 3539303)) (node (lf 153933305790472) (lf 1908933) (lf 2023651) (lf 10940022812)) (node (lf 10846892702916925472774) (lf 14430134419) (lf 141304359002337) (lf 138549740404776))) (node (node (lf 10000343173) (lf 1466419) (lf 69825498701903) (lf 3178821)) (node (lf 29138736029715) (lf 8523341871) (lf 909419) (lf 3506547)) (node (lf 6241361941) (lf 1053962173398220994) (lf 2089207) (lf 11274616862)) (node (lf 1333091880732491784) (lf 1540282755446358086) (lf 3416479) (lf 14362001475))) (node (node (lf 11208351879) (lf 101167217918116) (lf 1585320401457348688) (lf 3375445)) (node (lf 117110136283283) (lf 1859779) (lf 130307497500845) (lf 3441023)) (node (lf 319523) (lf 6376005711) (lf 17114816731) (lf 548899)) (node (lf 1532079) (lf 2040021) (lf 3408153) (lf 117661971955796))) (node (node (lf 11342585993) (lf 12416622745) (lf 130307497435301) (lf 3375457)) (node (lf 47830836371475) (lf 56630687883271) (lf 1144045712696787118) (lf 10939990040)) (node (lf 99517413531813) (lf 1712209) (lf 1720444884832075870) (lf 2031651)) (node (lf 4228259887) (lf 53332555817045) (lf 3227943) (lf 139652339056726)))) (node (node (node (node (lf 1335431) (lf 2031851) (lf 1335431) (lf 1335431)) (lf 401455) (lf 139103322218653) (lf 3522869)) (node (lf 1812111379) (lf 1024059) (lf 136904835916005) (lf 3211631)) (node (lf 1269787) (lf 647245) (lf 2056403) (lf 13087506460)) (node (lf 11342766215) (lf 51132995510293) (lf 141304291852512) (lf 116560312827956))) (node (node (lf 13221798021) (lf 1482931) (lf 52232909938719) (lf 3227975)) (node (lf 29139004497941) (lf 17114325179) (lf 1958123) (lf 3219847)) (node (lf 990879889489035404) (lf 7315529805) (lf 17249018089) (lf 14362001438)) (node (lf 8560081976655523119240) (lf 14967038151) (lf 3383707) (lf 15301640259))) (node (node (lf 7305658333200028598407) (lf 101167217803412) (lf 6913040483) (lf 3490133)) (node (lf 117110136316053) (lf 11953868503918561476612) (lf 1957999) (lf 83572547584016)) (node (lf 1466531) (lf 7449731143) (lf 8389615725) (lf 14227767331)) (node (lf 1053944579064430754) (lf 16711950489) (lf 3522841) (lf 14227955796))) (node (node (lf 95118293082253) (lf 16711622809) (lf 1062977070777794724) (lf 3490145)) (node (lf 10268893331) (lf 13893165191) (lf 202317522370608) (lf 13087473688)) (node (lf 125906229469349) (lf 12396644407632502292496) (lf 141304358985967) (lf 17046683683)) (node (lf 3154436111) (lf 51133398294557) (lf 3408169) (lf 15772418144)))) (node (node (node (node (lf 873787397950718084) (lf 17047576702) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 139103053652125) (lf 3350935)) (node (lf 14161191059) (lf 368669) (lf 136904835915945) (lf 3441009)) (node (lf 10404369013426501156891) (lf 12175328519692063703106) (lf 1728691) (lf 125354795368476)) (node (lf 15503515783) (lf 1531274456545656852) (lf 3195139) (lf 126455917625396))) (node (node (lf 2617319431) (lf 1466515) (lf 69825364353055) (lf 3195211)) (node (lf 46732801155093) (lf 21475344432) (lf 8389501029) (lf 3416479)) (node (lf 10551960965571011592206) (lf 14832771277) (lf 8523849851) (lf 876574)) (node (lf 385069) (lf 16711868629) (lf 3326223) (lf 1597547))) (node (node (lf 22541666230281) (lf 12013854871) (lf 55531981545509) (lf 3424599)) (node (lf 117110136283269) (lf 15369674949) (lf 8523735119) (lf 116557896908816)) (node (lf 55528357437477) (lf 100949364644900102929432590) (lf 141304224768221) (lf 15033172003)) (node (lf 11879686309) (lf 6376104027) (lf 3326235) (lf 139652204838996))) (node (node (lf 25840603766799) (lf 516155) (lf 1612349146651181126) (lf 3391845)) (node (lf 14429642899) (lf 127007486173319) (lf 1007715) (lf 125354526933016)) (node (lf 125906229436549) (lf 5839167571) (lf 140204578824383) (lf 13087604776)) (node (lf 11879702695) (lf 68725987057741) (lf 3522857) (lf 126459138850916)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 53332690034719) (lf 3473729)) (node (lf 14161240211) (lf 1564735) (lf 16712016041) (lf 3539313)) (node (lf 119859250946194) (lf 1695939) (lf 16712130775) (lf 138548935098396)) (node (lf 1333091880732508196) (lf 14832803989) (lf 3260675) (lf 138550545711156))) (node (node (lf 4765048839) (lf 3557072917) (lf 1843297) (lf 3342667)) (node (lf 86321931657363) (lf 811075) (lf 68726792429645) (lf 3539325)) (node (lf 88521223381137) (lf 15906480269) (lf 114248139091603012690067514) (lf 11274616867)) (node (lf 1417379) (lf 1761433) (lf 3277077) (lf 16912449603))) (node (node (lf 11342520455) (lf 1107986675349635222) (lf 1603336999258325028) (lf 3277149)) (node (lf 47830433718291) (lf 125908377182341) (lf 110621361574202983892762670) (lf 138548129792016)) (node (lf 55528894341157) (lf 16040714439) (lf 139105000063196) (lf 876579)) (node (lf 15906218149) (lf 14967087323) (lf 3178789) (lf 14362173526))) (node (node (lf 10035389090457605734408) (lf 8254873627) (lf 128108608413863) (lf 3359079)) (node (lf 13745439023113) (lf 1712327) (lf 811059) (lf 16644243480)) (node (lf 1368103) (lf 5839151123) (lf 9445881521099197104318) (lf 125355600674856)) (node (lf 11745419407) (lf 51132995575837) (lf 3260715) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a29fc4ab0a7d 0x1c7240ec2e50842 0x207e149855f082a 0x96612c850b04c1) (w 0x1724130c6ab0cd5 0x208e117825c9043 0x15aa412c16d049d 0xddc1d448278a6e)) (q (w 0x154c27c83909053 0x20b627c856a9057 0x19da417c4990619 0x20ce34a88318d6e) (w 0x17142d786530759 0x109441bc107106b 0x20ee21283ac9073 0x1ad241ec6c30ca5))) (q (q (w 0x2106334883f8d6e 0xfdc421c4450aa6 0x1540014845897e 0x1454243484780a6) (w 0x13442b448498a16 0x213641e85c49097 0x14041d4484f8752 0x214e1bb839290a3)) (q (w 0x1acc42ac6c30d81 0x9340d4824890af 0x154c41f86948353 0x38c41d485989da) (w 0x216e22784769077 0x21763ce83c70f1d 0x217e1e883c90fa5 0x218637f83c70de1)))) (q (q (q (w 0xf343f8485f90be 0x1bd2432c3d110c7 0x219e43286ff0796 0x21a632986c30c8d) (w 0x15042ae486b874e 0x21be361866690db 0x21ce22488718d82 0x1a862d786a10a05)) (q (w 0x17ea43ac58710d9 0x1a6c32c48778d5e 0x1adc32448798d06 0x194a43ec66910f7) (w 0x16bc303486f90de 0x2206178848890ff 0x1884337c6710cdd 0x192e355864a9107))) (q (q (w 0x156a442c4f90acd 0x1fec0e748878a82 0x22260a5816702de 0x3aa445c6c30c31) (w 0xf443ce40eb8b82 0xf9425a855e911b 0x8a42b382ac911f 0x1b0c349489189f6)) (q (w 0x1a5244ac67f1127 0x199c22448978d6e 0x1804332863c9133 0x97a44dc1bb062e) (w 0x8cc124489d831e 0x180a450c0c7113f 0x972301c1bb0b4a 0x20b41d348a38a4e))))) (q (q (q (q (w 0x229e0c78258914b 0xada027c18f009d 0x220c15b48a9853e 0x4cc09884491107) (w 0x4ce0eb81ce8263 0x5a455c6b70c11 0x18323dec7690f7a 0x904456c64f0ce2)) (q (w 0x1f8a458c395115f 0x1932459c3bf07a2 0x117c1ca867b0d36 0x22de43e844a916b) (w 0x644245c52b0915 0x22ee15781ce9173 0x1b0245ec4b70ded 0x230615b88bf9116))) (q (q (w 0x193a45bc8b7072d 0x1614299464f8ce2 0x5340d848c38a36 0x12d42b048c58296) (w 0x2326361867e918f 0x97a465c53b0ad5 0x97a466c5090a2e 0x102c19348cf8a4e)) (q (w 0x234e280839491a3 0x21d2300c6010375 0x224c36048d5881a 0x6ca46bc5691127) (w 0x157246cc4990326 0x22fc42548db881e 0x237e296825e91bb 0x1e42470c22f0491)))) (q (q (q (w 0x9a437548e38526 0x1adc2f748e584de 0x17c4355861c91cf 0x23ae16b846c91d3) (w 0x195a476c4250dc5 0x23c636388ef8d56 0xaa415b48f3874e 0x160247bc6e311eb)) (q (w 0x15042bc48f984a6 0x23f6354859a91f7 0x22f247fc0030bfa 0x77c26648bd88d2) (w 0x6d2480c46908da 0x240e26681db03be 0x1a5c482c6ab0be1 0x18e2483c19f0d2f))) (q (q (w 0x23f618b800311fa 0x8dc28c857104b9 0x242635486388ae3 0xe9a485c22f0495) (w 0x21f41c8490d8846 0x24462618468921f 0x1ea468c41711a1 0x56c22f41ff83fe)) (q (w 0x2456438856a9227 0x245e154842b0892 0x2822d1c5a50b45 0x13f422d45a58466) (w 0x169c32486770722 0x246606180168cef 0x246e117824901a2 0x111248ec2350a31)))))) (q (q (q (q (q (w 0x22f248fc5a70cd2 0x19c432d48bd896a 0x248633384448cb7 0x194c1d3492387e6) (w 0x248e1bb89230b5e 0x1bcc38088ed05c6 0x23b61e386f105e2 0x15aa44fc0c3113d)) (q (w 0x186447b49258a6a 0x1c0c1d386530b5e 0x23de10c83770b0a 0x73a493c15b033d) (w 0x3444704929846a 0x64447b86e89257 0x23b42c287030846 0xf1c37882f10de6))) (q (q (w 0x16bc49048f785c6 0x24b61d389218ca6 0xe4a497c5430a31 0x73a498c3f50172) (w 0x150c2a283270992 0x132646885610aba 0x234637e814d032a 0xfcc29b88bd0aa5)) (q (w 0xbb417e88d10e02 0x23dc240847f0586 0x191c49886e10d66 0x108c1d386530b5e) (w 0xf1c378837705c6 0x22f44728532917b 0x22f647b847f0a3a 0x1c0c45e82f10de5)))) (q (q (q (w 0x14cc1d788f8917b 0x14cc129857a875f 0x23dc45e88ed0a82 0x22f6241847f0a3a) (w 0x1e52468c87d0889 0x12d425b8469052a 0x247c35a48ed8aa6 0x14d417e83f311da)) (q (w 0x9a42c0857b0832 0x248441d48ed84a6 0x1474476853291ef 0x23b6240848308fe) (w 0xebc47cc3c70f8d 0x247e10c82b6875f 0x15ec1ae85470879 0xe9429982530b02))) (q (q (w 0x11fc21f851d075e 0x73a1d7c8ed0906 0xa5442e45498a92 0x20e6071883891db) (w 0x173a476c26911d9 0xdb422445cf8b5a 0x147447685329267 0x2c438548ed88fe)) (q (w 0x192e32586b8926b 0x24de2ce859b0005 0xe4c49cc8691219 0x239c324493b86ee) (w 0x904280839291cf 0x154a49ec6090c92 0x12dc22d493f896e 0x108c490890c9283))))) (q (q (q (q (w 0x248e21189229287 0x9a417182f10f22 0x147447682950a66 0x9a43d048ed88fe) (w 0xebc14a853311da 0x41a1d7c47f0a3a 0x36c08148ed80ae 0x251e1998552928b)) (q (w 0x5340ca892904b9 0x252e11782469293 0x1462130c2610be1 0x252411a85f18506) (w 0x25260ca814d039e 0x73a2fbc5ad0bed 0x16b4307418d831a 0x183e47f81ba8b5b))) (q (q (w 0x242a47fc1731295 0x2dc49e494d84d2 0x54c164846c929f 0x2dc324894f072e) (w 0x254614a8772929f 0x160a2fec5fd0375 0x192c1c94953853e 0x13e42a9464b8aa6)) (q (w 0x191c359839312ab 0x13ec280864a92af 0x256e27b845a92b3 0x1a624aec639062d) (w 0x257e33686998d36 0x160a4b0c44b09ea 0x171a4b1c29f0832 0x259608486090d6e)))) (q (q (q (w 0x9024b3c219124d 0x169c304864911a6 0x234e01582488c13 0x24d24b4c0b70481) (w 0x9a44a54935816e 0x25b630e82b692d7 0x11aa4b7c2691045 0xb241ca4971898a)) (q (w 0x13ec2b5497388da 0x25de43d85c692eb 0x25e62ca85930005 0x25ee2d386490725) (w 0x54c4b5497d8b8e 0x2606051824892ff 0x25ac124802b1231 0x67a48cc22f04d2))) (q (q (w 0x19242d382190bde 0x1c7c1fa83770726 0x8bc3c389811232 0x534161819104d2) (w 0xbc43f2804d02fe 0x1a6c2f9497f92fe 0x1cea4c1c5cb1303 0x259c16849859076)) (q (w 0xc2c985950c4e 0xe54029805501be 0x17b432381090206 0xfc405b83770b8a) (w 0x56c23687fe930f 0xb8c4c2498982a6 0x169c4c3893c930b 0x261432986550b5e))))))) (q (q (q (q (q (q (w 0xbf40c887871312 0x5fc4bf879f016e 0x1f9445e848108fe 0x25fe3df876b05e2) (w 0xeb24c2c3f50889 0x1094394498981b6 0x26362d689689317 0x5c04b80950ae1)) (q (w 0x9a44b582490056 0x109447b4571845e 0x1526259854891ef 0xb0c394814d0ae1) (w 0x23dc240804d0a3a 0x1c824c7c2e307e6 0x263c3d089190536 0x263e026814d0586))) (q (q (w 0x25de1c989770205 0x263e1718923131d 0x26460a2814912d1 0x1c4a4c7c295131d) (w 0xb0c48c89938536 0xa543c8804d029a 0xbc44bf83af131e 0x53448c43af917a)) (q (w 0x1f6a4bfc7131233 0x2dc4a7893d02b6 0x111409a872e927b 0x186c3348103056e) (w 0x86449e85a70b8e 0x120423f81910ef6 0x2dc171893b016e 0x1f9c47b873c9277)))) (q (q (q (w 0x24ee2c282e31276 0x16bc329883b0e79 0x1f0c0c88789130e 0x24ec2c2817f0ede) (w 0x26444c3493d85c6 0x191c1ca82b90c0e 0x16a4a7c377016e 0x16542d8894f06da)) (q (w 0x7c15c80030b26 0xe5422480df01ca 0x199c08181091322 0x16bc2e286070c8e) (w 0x24f4211890d0ca6 0x2dc0bf82e306ee 0x2441ca493d9276 0x189c2e082d101da))) (q (q (w 0x17e42fd85950b32 0xa9c15482910376 0x40c4b382b70546 0x17142f686190c8e) (w 0x1540298219016e 0x253e35585c88123 0x261e15b81030c3a 0x263e39782a901ba)) (q (w 0x1724081813101d9 0xd5c224866b0b52 0xc5c21384d706d2 0x16642ce85c10c72) (w 0x263c42385970b36 0x14c04885af0c82 0x1e9c3a987df016e 0x1cba048c2e30432))))) (q (q (q (q (w 0x187415b81318552 0x24408485c90b52 0x1f9c0c8877b0432 0x24ec1f883e7127a) (w 0x2462c2817f016e 0xadc2ccc2a90e51 0x16bc3b986190432 0xddc48686530322)) (q (w 0x170617187910f42 0x92406d80a30205 0x186415b829f12de 0x243432985af0b8a) (w 0x246c38487210432 0xb0c0c8822f04d2 0x1340a6851d05c6 0xebc2c280910b82))) (q (q (w 0x19061bb88bd05e2 0xfd447b89430e79 0x161417183770c82 0x186a320c8bd075e) (w 0xa7c10c82b712f6 0x17040c8896f0ef6 0x19042c2851d0122 0x2c41fa83af05e2)) (q (w 0xd04193491b917a 0x77417f82fd05da 0x91c2a185550aae 0x8bc13489490a32) (w 0x1204161891b06ea 0x147445e80910b82 0xbc432085850fc2 0x54c0ce41dd875e)))) (q (q (q (w 0x1dec1238219108e 0xdec0c8822f04d2 0xe4c3a987a702fe 0xc5c31c859d0b36) (w 0x112c213841d06d6 0x192433585f3088a 0x172c2d385a90b56 0x36c08185c70b92)) (q (w 0x1e9c04885c103ba 0x19042c287e70fbe 0x2c41fa83af05e2 0x1704320897f117a) (w 0x13416185850122 0x24645e82f1075e 0x24c20eec5410af5 0x243217fc3f511a2))) (q (q (w 0xa4c389455586ee 0x1c822abc7e10992 0x155440b84c90526 0xb8c16185c10aae) (w 0x9a412981dd029a 0xbb42998483032a 0x11fc28e83af0122 0x1c822abc65305e2)) (q (w 0xddc26485a79262 0x7743f388170f42 0x14740ca826904a6 0x16ae28e8533029a) (w 0x15641bb83e51285 0x170625684b30fc2 0xd244b484fb0acd 0x18e4168831702b6)))))) (q (q (q (q (q (w 0x16542ce86c70c4e 0xf9c2c9859b0b52 0xe5432b844907e2 0x250c06f8055108e) (w 0x1c241bb85550846 0x1c2c382870d0e32 0x238a2c9c9350e26 0x164c1fa84450846)) (q (w 0x132449a81030212 0x6440ca82690b82 0x53417182c30b56 0x24417685330906) (w 0xbc423f851d075e 0x191c30385c5117a 0x2462ab85af0cce 0x1f4426482930e21))) (q (q (w 0xb0c42e82ed078e 0x1474299814d04d2 0xebe0ca809108fe 0x1cb2264c88b0ca5) (w 0x1cb22abc2e31076 0x16bc30c82b70552 0xbc43e385570ca6 0x1f5c0c887790432)) (q (w 0x22f404883af0b0a 0xb7c23643af878e 0xfec47b872c85bf 0x155c17887c68aaf) (w 0xf1c3ea88bd05c6 0x1c422abc3af0122 0x13416185571232 0x1f522abc091078e)))) (q (q (q (w 0x155c3c783af052a 0x1ab42e840918122 0x155e212873a875f 0x164e1d6886f0891) (w 0x1e22048c3c70121 0x14622cac77b0846 0x1c2a2cdc383046e 0xfd438f459d8536)) (q (w 0x2461e880908b53 0xeb22d5c6c30bd9 0xaa42b545af9242 0xa1c14285188b83) (w 0xa1e04e838a850b 0x17262b3889309dd 0x14ca2e8c4d90416 0xa543f9463984de))) (q (q (w 0x7741e587930c83 0x120c28e825304d2 0x11fc28e85330122 0x120e134853288ff) (w 0x11fc324c3cb0fe9 0x12d4277447f8122 0x19ae04886488caf 0x41a386c5f7033d)) (q (w 0x17ce2f9869b0b96 0x16143204847834a 0x24423f866b0b12 0x19042b887928c83) (w 0x134161851d029a 0x11fc33585890902 0x1b0c33a447f8122 0x15c621a85c08903))))) (q (q (q (q (w 0x170612084ff08b9 0x1462320c8d709dd 0xc9425887b9050e 0x3c07d42878966) (w 0x13f423b466b8026 0x159a45ec3ab1117 0x120436048d189a2 0x224e44984f28903)) (q (w 0x1aac36348d78ace 0x6ec43b85e491c7 0x70415948778312 0x114424448f7837a) (w 0x3ea48cc51d091e 0x25aa48dc007000a 0x1ef2469c22f11a6 0x16ac329492181ee))) (q (q (w 0x20a443483928ca7 0x24ee071872c90d3 0x40249ec5cf0201 0x21e41d5494992fa) (w 0x5ec123447d88fa 0x97a4bdc1c10462 0x93a4bec04b009a 0xd7c273497f82a6)) (q (w 0x136c26e889a931f 0x2656228848689bb 0x11da4cbc83309dd 0x1aac33c499989ee) (w 0x1b0643f86c08cf3 0x235a43fc8e30d01 0x1a6c34148d78a6e 0x16ae2d5867e8d07)))) (q (q (q (w 0x19fe26782e30919 0x20a233dc69b0cf5 0xa412748e391e2 0x133c242499b804e) (w 0x267e26887cc933b 0x91a099c1f90265 0xcfc03949a18a2a 0x168e2d180029347)) (q (w 0x92a45dc2b11175 0x80412d49a582ee 0x1504158857b134f 0x7f412f49a98a4e) (w 0x15b24d5c22f1046 0x26ac0e749ad917e 0x11e24d7c5050a8a 0x14ac41149b1889e))) (q (q (w 0x5fc14f82589367 0x13ba4dbc56d136b 0x225c27749b989a2 0x133c2c146b58d6a) (w 0x188e3128622912f 0x208a4ddc29f04b5 0x23c41d449bd9176 0x14dc478c4350ae2)) (q (w 0x26f629389bc937f 0x3624e0c0970a31 0x96a4e1c00d000a 0x21fc2b649c58092) (w 0x1a063558680938f 0x21a24cec2e31339 0x18942ee486986ee 0x272629b85708bbb)))))))) (q (q (q (q (q (q (q (w 0xb4418b89090c51 0x272415488c08c53 0x15fc28285809213 0x160621a88268aff) (w 0x152a023c04703fd 0xb0c17d41ff8966 0x139625784e485f7 0xe2a229c2c708a5)) (q (w 0xb04170438b858a 0x6660a6819885c3 0x132a273c4af09cd 0x12b426644cb895a) (w 0x5ee0a5817a899b 0x5f20bcc14b02f1 0x14844b7417d8296 0x120e29084828a97))) (q (q (w 0x263a099c14b0265 0x1294260496f895e 0x61e0a381868983 0x8b20c4c1470311) (w 0xae416841498292 0xb4615d82e8845b 0x58a174c2bb05d5 0xae41674163828a)) (q (w 0xbae25384de859f 0x23620b2c14502c9 0x9a446944df80be 0x2366256890291a7) (w 0x13720e5c1cb12f5 0x168400144dd894e 0x165e2cb80028b43 0x24a001c59f0005)))) (q (q (q (w 0x17e40dd40938b7a 0x16f62fd81ba8b3f 0x5220ddc5ff0375 0x18d418b41498c0a) (w 0x17ee31b83168bf3 0xc5a2ffc63b062d 0x18fc18b46058c7a 0xd5e3218356862f)) (q (w 0x140a31ac6a30a05 0x1a9c28146378d4a 0x14fe358853e8a07 0x18d22ecc6c30bb1) (w 0x1a6c2dc46358d6e 0x18de35586368b73 0x16ea2e6c6710b99 0x189404945bb8c4a))) (q (q (w 0x167e356859e8127 0x165a2fcc6ad0bf1 0x1abc2de45978d5e 0x17ee35785fa8b7b) (w 0x17822d9c6a90b65 0x1aa42f345e18d52 0x1896354862e8bcf 0xa0a4c6a90291)) (q (w 0x1a440dd40038d22 0x17fe34885fe8377 0x1982317c6650c61 0x19942d046318cca) (w 0x181633286048b43 0x175a2dbc6170b6d 0x185c2f545d78c2e 0x185e3dc80168bd7))))) (q (q (q (q (w 0x5a18fc31f002d 0xb0400b42c5858a 0x18ee3a480168583 0x5a31ec7b7002d) (w 0xb1c00b42c38586 0xc6e18d8016858f 0x5a191c323002d 0x1ec400b463f8eee)) (q (w 0x19863d280168c87 0x5a332c7c1002d 0x1ea400b46718f8a 0x1a6e3d980168d23) (w 0x5a351c6ef002d 0x1e3400b46a58f5a 0x1aa636a80168d4f 0xc9a00bc70f002d))) (q (q (w 0x1d341934015802a 0x2e00583268d57 0x1aaa008c011064d 0x1d9430b43278eca) (w 0x114e0a884528c2f 0x18f231dc1430c75 0x544163463d8ec6 0x18fe3a0863e858f)) (q (w 0x1982321c75b0c85 0x1db433246618ea2 0x19c63b886708ccb 0x1a6a348c7550d21) (w 0x1b9c351469b8eba 0x1a963ac86a48d47 0x1aa2353c7450d4d 0x1c1c00b46a98da2)))) (q (q (q (w 0x17060ad85c0802f 0x1ef2355c15b08c1 0x203c0058011002a 0x3cc07787bc8d5b) (w 0x1ac629584888d5f 0x26dc4d846b78322 0x7e411246c389a2 0x6c40eb817c8da3)) (q (w 0x1b560c9849909be 0x228a377c5110491 0x10bc30247079176 0x13443cb470f8866) (w 0x1d360b6824a8e93 0xb122cec2950b39 0x13d23adc8cd031e 0xdb40d386978d2e))) (q (q (w 0x11723aec21b00ae 0xf9422247658cf6 0x1e3601582468eef 0xb3a0e5c1cb0462) (w 0x113c43b47a58c4e 0x69c22e82a7006e 0x17dc33c82b7033e 0x154c35f86b90c46)) (q (w 0x1ad42a947a98a6e 0x15f42bf8535099e 0x117427b85528d6b 0x4da3d6c831107e) (w 0x1ce403c811501ba 0xdac18b85b5126e 0x180c2de85fd0832 0xdc35a84f50692)))))) (q (q (q (q (q (w 0x13bc14f81ed00aa 0x1a5415b819f034e 0x1eb430d85db0bde 0x1d743d4881b0a4a) (w 0xa6410c84b70ece 0x45640687bb051e 0x4de1bd837911f9 0xadc27781f30c05)) (q (w 0x14e43118699062e 0x22da1bdc6510c9a 0x69a2dac3f50162 0xdac4b046b58bee) (w 0x226a3d8c4b90f53 0xde40ab81ed04ee 0xe4c0d381a5056e 0x253c43d89810c3a))) (q (q (w 0xde608485c70b96 0x4da3d9c1df0995 0xdec35047b780a6 0x15402981370726) (w 0x8644ab895906f2 0x614307437b896e 0x15042be460f8306 0x1f0626784ee8f73)) (q (w 0x1f1611881cb0491 0xc5a43bc41d1195 0x198245bc36906d6 0x12e427648cb8186) (w 0x255e05681089207 0x223e225888f09e9 0x146220fc41f0889 0x11342c182630762)))) (q (q (q (w 0x67c22e84cf02fe 0x14b425d815709de 0x13cc2b284488763 0x129425384ee889b) (w 0x51c0a2819e92b3 0x51e2e7869e828b 0x1136339869f0899 0x3b607680030b85)) (q (w 0x69405a80a90076 0x5142e78109020e 0x1543db45c38bee 0x1a2c26047b78726) (w 0x21c4222468b8c0a 0xf9c20e887712f7 0x2a407085a2931f 0x42408385c3016a))) (q (q (w 0x107422245c38b9e 0x67a4e4c3e7136f 0xf9446349cb8312 0x273e1f3841e939b) (w 0x274605480dd0205 0x20b41c949d38b46 0x19a4333887b10aa 0x10e435649d5888a)) (q (w 0x14c4e8893693af 0x257445b85c300aa 0xdac1b485cf139e 0x28c0a9824c93b3) (w 0x27762a2855c93b7 0x15724efc2a90e71 0x1ce23bbc777124a 0x19bc3bb89258856))))) (q (q (q (q (w 0xadc30c862110aa 0x10fc2c7881b13be 0x2c43db83788eef 0x113c175437987ea) (w 0x12ec0ab84ef08ba 0x19f434f86030d1e 0x273c4ec88b70bf6 0x184a175c36b06d2)) (q (w 0xec4309c29d0376 0x19b42fb88310d32 0xbac347c6730cd2 0xde439c82a1054a) (w 0x153411c836906d6 0x1f8c3dd880d0ece 0x1ddc2a08563045e 0x2a42d142eb853e))) (q (q (w 0x170c081805500a6 0x1a7c18b81350b9e 0x1a3c44789cf0892 0xa7c2a0854d06f2) (w 0x272a09ac2a50542 0x16d4081845901c2 0x179c308829d0162 0x13cc2fe859f09a6)) (q (w 0x20c434c83b109ea 0x19a433685cf0bee 0xa7621484490ce6 0x4d21bcc3f10f61) (w 0x1ce415082a5053a 0x153411c829f05d6 0x1f8c3dd880d0ece 0xde43bb8541045e)))) (q (q (q (w 0x4244ed81a6826b 0x22da14ec905129e 0x14c39c89cf13a6 0x19bc447829d00aa) (w 0x187c310894f0d32 0x1d9c09a82b70c3a 0x150411787bb101a 0x276439c41358eee)) (q (w 0x21ec34c8669111e 0x150409a86510c9a 0x20343dd87fd0eee 0x16fa09ac7d30ece) (w 0xfac4db40038006 0xec619e855c85d7 0x16d631189df056d 0x4d42dfc3b50fc5))) (q (q (w 0x113c2688476826b 0x2c00886708c23 0xdac225468f902e 0xaae155856a8eef) (w 0x1ede02980e1020d 0x1efa09ac2190269 0xae415f87af1282 0x272e1f9844a936f)) (q (w 0x14e413d8603116d 0x1eb24e9c5530896 0x274a3d6c4b707e6 0x55c27782b703e6) (w 0x256441f87ad096e 0x14942c149d387e6 0x1a7c30f89d293b3 0x170c2f789810ce6))))))) (q (q (q (q (q (q (w 0x168c0298181034a 0xdec0ae86030152 0x22dc2c881150532 0x154c27b853904f6) (w 0x1eec4068767087e 0x1f8c4b0836906f2 0x206a08ac819096e 0xadc14f85650afe)) (q (w 0x111426784190b22 0x188c34c866f09de 0x45435f86bb0d7a 0x45640c84b7087e) (w 0x24820c0c29b0e39 0xed43e9427b81f2 0x1ff43f1811506f3 0xde208ac219026a))) (q (q (w 0x1f8c40c811507e6 0xae41c84115826a 0x8bc1264135857a 0x170e2fc86448acb) (w 0x8c16785a30c55 0x12a422e46458572 0x9f40a485fc8953 0x12fc16586768293)) (q (w 0xcac4ad855284fb 0xc05e44bf897e 0x2f601e847a8007 0x7960f581e51361) (w 0x7ae02a80b50211 0xe4c1cb82cb026d 0xd4c23b4135826a 0xec05e434d869a)))) (q (q (q (w 0x19de227845a817b 0x1186198833508c1 0x197c05480a50809 0x1aee4ae85ff126e) (w 0x1af612685110ab9 0x1afe25584a70acd 0x2486151853d0ad5 0x7a60f381e90279)) (q (w 0x4e24adc33508b5 0x12d42ac49d38232 0xd242b349db8a82 0x12a24f0c4270892) (w 0xbc16044a9894a 0x54008864293c7 0x1540d349e58016 0x173408149e782ba))) (q (q (w 0x4244c181a693d3 0x27ae14f856a9307 0xada4f1c14b13c5 0xcbc41549ed854a) (w 0x18944ae432b8656 0x82410886009057 0x2c008869093df 0x15aa4f8c7e1002a)) (q (w 0xab24f9c61910aa 0x248444d42ad8c2a 0x27de42a856c93eb 0x1ab24d6c9ad056d) (w 0x157a4fcc4170816 0x133c2b349fb8a8a 0x25ee4bd882693fb 0x23840e5c1cb0565))))) (q (q (q (q (w 0x5ea4ffc54b1356 0x2806134894b11a6 0x1edc4e881eb126d 0x280e1f2812a8f6f) (w 0x2816213841d0c09 0x281e213841d12b9 0x28261fa80b113a9 0x1a3a505c87b0729)) (q (w 0x199a347c817002a 0x161444349f793ee 0x5fc06d8846941b 0x283e117825b1046) (w 0x13d2508c0a311c1 0xfcc2224a13896e 0x285e1fd8444942b 0x28660a7814b048d))) (q (q (w 0x42450dc8210891 0x35406b8016943b 0x288645b844a943f 0x111a511c0c70585) (w 0x31c50f444792be 0x28964a7896c943f 0x452229c4b108a5 0x21f41c94a27877a)) (q (w 0x922514c44510fb 0x77c2af478d8f1a 0x28b610284e49457 0x28321d8c3b11419) (w 0x237415b4a2f8996 0x21c42b348dd8a6e 0x3541244871888a 0x4dc27b864a9463)))) (q (q (q (w 0xa3c051836906f6 0x9244b082990f62 0x1f1c1f98219096e 0x1f7c3d38753078e) (w 0x14c02a8269045e 0xa7c14e896c86f7 0x14841bd8219141e 0x1f6c3f28269045e)) (q (w 0x1a4214ec115144e 0x23dc04a825b0092 0x9a4117852113fe 0x161450088d30492) (w 0x9a4117819b0906 0xdee513829d022a 0x28042ad81df12d5 0x26b23d8c5850a82))) (q (q (w 0x1cbc4b6c42b0552 0x864507c4d113ff 0x1f9c24a87dd1467 0x289c0cd81150f62) (w 0x27b208ac29d06f6 0x79415b420d841a 0xa761a6844883cb 0x11da1a6c03f05a1)) (q (w 0xa741bdc349068a 0x289e2148448853b 0x158c242847f090d 0x32c124447f8a36) (w 0x134429b85c8946b 0x12dc29b8640946f 0x28e629381dc8c83 0x13ca51dc6cb0ad9)))))) (q (q (q (q (q (w 0x13e41d44a3d8d32 0x111443783a8947f 0x290e1b684f49483 0x2582522c4251481) (w 0x15b2523c21d06da 0xaa42158a4989a2 0x13cc4af844a9497 0x25e4313822c949b)) (q (w 0x2946262855e949f 0xd3c26c853d1135 0x21541d3856d0ad6 0xe041d14a53907a) (w 0x295e28e853294ab 0x2462428091090d 0x112251dc65b1475 0x20f41d44a59884a))) (q (q (w 0x123c228846894b7 0x269e10289a694bb 0x152a52fc1971231 0x27161178521138a) (w 0x245c33384f914b5 0x1240cc4a5b8892 0x245648a84448093 0x147424784510121)) (q (w 0x298e26b856694c3 0xeb4532c87908ed 0x2506227894094cf 0x22f2534c51b0f71) (w 0x117245ec83d1192 0xdf45204a6b889e 0x1462536c3e90836 0x27a43064a6f88a2)))) (q (q (q (w 0x2616211898493d3 0x148c27082ed0909 0x119e23383a294e3 0x236a539c4150abd) (w 0x1c3433e4a758a82 0x29de275856c8e1b 0x199c36582b70892 0x197441e865b0c46)) (q (w 0x29a253cc5550846 0x16b41204a698b0a 0x29f619d84ca94f7 0x116e22d883309d9) (w 0xae415e80b70729 0x15e4516857c9067 0x28253fc51b145b 0x3c40608233070e))) (q (q (w 0x3c6228846c8143 0x13c2540c21909e5 0x21cc2b64a838d32 0x2a1e2128444950b) (w 0x26b2544c1910361 0x69a545c21909a2 0x64412f4a8d847e 0x2a461f2855e951f)) (q (w 0x622549c3d10f75 0x5bc4854a958bce 0xe84236490b84ca 0x19603281b08743) (w 0x4400580150cc1 0x7ec2734a978fa2 0x5bc118824683f7 0x2a6e17285549533))))) (q (q (q (q (w 0x121254ec52b04b5 0x14ac48e4a9f8a46 0xfcc29b8842923b 0xbe01781789543) (w 0x11dc23d81f1030d 0x2a8e22886b683e3 0x2a961f9853710e1 0x2a9e05580bb0b45)) (q (w 0x2c00880150d45 0x22ec51c4aa98dfa 0xac01381aa9473 0xae0668248804f) (w 0xba2551c4931545 0x220c4994aab868a 0xa6c3824aad843a 0xadc47481448e0b))) (q (q (w 0x23a639f81458432 0x2abe1bb83f31481 0x18de31b86c70ad5 0x1c8a558c0e30e45) (w 0x21541d484f90ae2 0x25431d4ab3907a 0x152c4e288d30492 0x46255ac269045e)) (q (w 0x1c8c09c81238246 0x17fc32e85d50bba 0x20b443b83490752 0x1d1c0dc80010ada) (w 0xcb455a829f0ebe 0x2acc33384450892 0x17540914ab38846 0xcb41a583dd0bfe)))) (q (q (q (w 0x6e40008449088a 0x4f409c875f0e8e 0x1b3436585dd0cde 0x9c41240018856) (w 0x10424f81b2804f 0x1d5c0008ab28247 0x148424f85330b16 0x3dc3a9800184d2)) (q (w 0x9a401381230c76 0x1c8c3b788e901b6 0x26ac0fe81f90562 0x9e14f82690a42) (w 0xa7c15980010f89 0x3e43a9872301b6 0x8bc12480950c76 0x158c01388d304d2))) (q (q (w 0x22ec0b387b08003 0x8bc0a18761048e 0xa0c4e0412384d2 0x73c31d84530373) (w 0x50c0b3818f0322 0x50e290822f0ec2 0x1dbc000825f0396 0x92446982470a42)) (q (w 0x48c134822f004e 0x40b788e88003 0x9a4117829f048e 0x254469863a8003) (w 0x9a4000854b138a 0x6134822f0492 0xe4c1f983cb0ead 0xddc08185c710f6))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c31d80f90ea6 0x43b580d501a2 0x1c1404a80a301b6 0x8bc12480010ed6) (w 0x5bc0a1400184d2 0x1cfc14f8144804f 0x234c123825f004e 0x14844d5822f0492)) (q (w 0x6000854b04d2 0x600083d10dc9 0x2272013c0d70e99 0x994470412381f2) (w 0x516132894a8287 0x1d9a0e5c8551059 0x6544ca40018002 0x175625a845c83fb))) (q (q (w 0x42231dc8850751 0x5cc4b8470580ae 0x1cfe1b384488e47 0x23423a3c9c708f1) (w 0x159a3a6c5370846 0x214a3abc5370846 0xb5c1d1475f87e6 0xcfc0f084ca8ec3)) (q (w 0x1dae034810c867f 0x14ca3b7c3f10eed 0x2096290826d093e 0x173405b8ab10205) (w 0x43a189910c1a 0x63b383d10dca 0x1d3a372c5210a65 0x1012000c001078e)))) (q (q (q (w 0x13e44864743865a 0x7f23a7c9e1068a 0x43b341fd8a56 0xeb433f863a8003) (w 0x22160ed84ca90a7 0x14ca44ec8ad0725 0xef43a9453384da 0x151448e40018002)) (q (w 0x22b643f88d08ea7 0x1bb2000c0010ecd 0x9a44e246ed9526 0x20ce41986ec8ecf) (w 0x29ba048c51d0121 0x14b409148e98a3a 0x26461fe827c8247 0x1b521d8c5410761))) (q (q (w 0x129434546d5800a 0x26562118a5a8d17 0x1b521d8c5850761 0xcb425f46d580be) (w 0xcae1fe832a897f 0x27063c280670db9 0x27163c2805f0f79 0x271e1f383f1062d)) (q (w 0x119a489c44f1225 0x15742b086bd0a1e 0xe8a233c0d5082a 0x158428781df14fa) (w 0x105406a855d0d7a 0x5860b082408d7b 0x14ca527c001149d 0x114c28c45338a42))))) (q (q (q (q (w 0x2136426882894b7 0x13643004a6f8206 0x8ac11485670b42 0x12ec22c824109f6) (w 0x1fec4f24a938002 0x1504293851893cb 0x9c61388a349563 0x23f251ac0df0751)) (q (w 0x20a41d380df05ca 0x35c51148fd8002 0x288c17e83a29447 0x14941c283b29567) (w 0xff44a38390956b 0x1f9a4a3c83f10f6 0x1cf255bc42b084a 0x2ade55b872f0846))) (q (q (w 0x146255cc4e30915 0x23ea2b7c5730ade 0x13e453145738b0a 0x298e41885c091f7) (w 0x21cc4684abb8b5a 0x224e449856c957b 0x117419984bb1135 0x159a55fc00108be)) (q (w 0xea2560c53b085a 0xba2561c0e3085e 0x144c1d14ac58c66 0x2b260718106958f) (w 0x2b2e224832d0889 0x183a26ec00109b9 0x44bc460f8002 0x165e000859692f3)))) (q (q (q (w 0x168a09bc001026d 0x449b45a38002 0x168600085a0926f 0x180a300c0010c01) (w 0x42fe46038002 0x167e000859e8bfb 0x6ea2dec0010b79 0x409a41bb8002)) (q (w 0x3b600080ec826b 0x226a4fac00113e9 0x40a4489b8002 0x27be00089ee8293) (w 0x1eda309c0010c25 0x435d47b78002 0xe00080028d77 0x294a322c0010c89))) (q (q (w 0x45534a538002 0x2a9e2ff865e8003 0x23c09c47438e86 0x3a41d4408f811a) (w 0x6442498486959b 0x56c3bd4acf88a2 0x62c0e74ad18fb6 0x1414288854504be)) (q (w 0x113c268874695a7 0x16c64bc85b08e8f 0x5840ad805b80b6 0x179c0c34ad58482) (w 0x146c2b945e78bfa 0x2b6621189d495af 0x2b6e20d83e71451 0x1a9256ec4230ad9)))))) (q (q (q (q (q (w 0x1fbc00a800b0022 0x2b862d1831695bf 0xb2c046803d068a 0xe9c41484430046) (w 0x23bc33783930722 0x1b1436386cb10f6 0x2aa2011c42306ee 0x902571c4170816)) (q (w 0xa40d64ae582b6 0x12642434ae78366 0x632574c5150a16 0x99c4d5418d829a) (w 0x3ae2cb80ea95d7 0x25722cbc0e314dd 0x24a2576c4210836 0x96412e89298316))) (q (q (w 0x1c1a577c26d0a42 0x2692494c2591252 0x160a4d2c0cd04ce 0x14ac5474af19176) (w 0x9e1328026951f 0x156a579c0d70745 0x2b3a57ac4ad0966 0x1342424af78a56)) (q (w 0x25c30b4af9890e 0x12cc3c682490a32 0x189417446178962 0x2bd44094afb92ba) (w 0x2bfe29b884a95fb 0xdba320c4d10c81 0x12412e436f8b86 0x1c3422e404984b6)))) (q (q (q (w 0x1c362118a368b87 0x2622562c5a31589 0x12344c4c26305c6 0x29cc38d4b018a56) (w 0xbc2344b039026 0x12c425681c308d6 0x2c161bf8634805f 0x1462086c0c90219)) (q (w 0xa5457e4b0786ea 0x1fec444846a95fb 0x12c425681cd0392 0x20f442a88a4839b) (w 0xa4c14a8b029113 0x1172452c4ad0966 0x97a581c1d303aa 0x2c26290822f050e))) (q (q (w 0x2c2e14582910c05 0x8ac3074b0d938e 0xa6444d4b0f8452 0x2c4e10388a89623) (w 0x88a2d8c5b100b1 0xfb42a942238336 0x183c0cf45538a72 0x2c5e26a889a962b)) (q (w 0x2c6625884ad08d5 0x2c6e49385ab1361 0x2bf62418afd0f35 0xa7c0cc87470399) (w 0x5fc1c5854b001a 0x8bc5848519050e 0x205c19281c90966 0x1fbc04888050b0a))))) (q (q (q (q (w 0x12c42578afd0b16 0x24cc56a41c98a42 0x173c2d6866f0212 0x1b0c27d86870d0a) (w 0xb3447e428791a2 0x21ec47783f1072a 0xa1c36286c70046 0xddc56d87b50946)) (q (w 0x29bc06f80e501b6 0x2342011c423016e 0x16b442a896909f6 0x54c1ca86510c8e) (w 0x1fec2348b190592 0x7243cd80b70046 0x108c1e387d106ee 0x24440284ad074a))) (q (q (w 0x161440b84b1095e 0x162c3f783d10dfa 0xef43f0402395fa 0x22943cd40238046) (w 0x26320e4c02304d2 0x1114438867309f6 0x22dc25c8960850f 0xf94143841d140a)) (q (w 0x60c2af86010c06 0x2c6c0ad828b0522 0x1e0c01782190ff6 0x1f44134826d0f36) (w 0xf4437e80230392 0x205c048880509a2 0x12cc2c585850fde 0x12c425684a3095e)))) (q (q (q (w 0x1634011cafd0f6a 0xe2a017cafd087e 0x185c1e380c30246 0x8bc50085190492) (w 0xc9425981c308aa 0xa6c38d851b0962 0x2852091c0231026 0x188c33482b712c6)) (q (w 0xddc1c8865110f6 0x1f441f983bd0fc2 0x1e0c1648219078e 0x48c3fd81cd08d2) (w 0x8c40984ad0966 0x1fbc28d84b1095e 0x1e6a091cafd0b12 0x204c09181c9852a))) (q (q (w 0x1fba017c02f0046 0x9a401781238796 0x8e01188130392 0x1b2427782b51095) (w 0x12dc46486830d26 0x1e0a017c53709a2 0x29fa0e4c023093e 0x10fc1928321087a)) (q (w 0x7362598023092a 0x12dc0e6870d102d 0x72410c8af51026 0x126c3fd8495100a) (w 0x1e6a0e6c7e10046 0x66c0e182951402 0x7342c288130392 0x1b0a0e1c0230936))))))) (q (q (q (q (q (q (w 0x232442a8a4101b6 0x1114438866709f2 0x1634548842309a2 0x1f840e681c3102e) (w 0x201421f84ad0966 0x8c24d87fb092a 0x2342091c123077a 0x9a43cd41c391e6)) (q (w 0x14c457a41c9852a 0x48a011c0230246 0x8e01188130392 0x48e21384db0acd) (w 0x117a0e4c22b01d9 0x22da0e6c15d059a 0x214412043218c06 0x11241f488b6864b))) (q (q (w 0x3942d1441d888a 0x15449b44a381be 0x8e011880e895b 0x1122257c53711a1) (w 0xcb427a44b1916e 0xa9c15186008967 0x14c64cc884a89b7 0x11e22c4c377128d)) (q (w 0x1344468861789ee 0x18e031810c8d0f 0x4360f681f308f1 0xd4e1a9834709e5) (w 0x1b0e19584bd09e9 0x1b26165895b0721 0x17fe2ff865f0805 0x41a201c3130805)))) (q (q (q (w 0x69a32fc0e500a6 0x128c4e346fd80ae 0x1c6e01f81a28e1b 0x293a3c1c17f0911) (w 0x74c0d3479b8572 0x1f4600f8a4e8f6b 0x202a3f0c60f12cd 0x1fbe12f852b0a4e)) (q (w 0x29d23fdc0e30e51 0x11cc35048058b0e 0xc4c1ed8ac105d2 0x99c470431390aa) (w 0x233a409c0cb101f 0x2a542fe481784ce 0x1a1c4da8a48914b 0x23f601189ae91e7))) (q (q (w 0x9724a3c1970911 0x256e282853513d6 0x8600d8021034d 0x13b24b1c22f102d) (w 0xaaa4c6c345069e 0x149c13142ab8a7a 0x84c10585fc935f 0x84e19a84c08417)) (q (w 0x26d61fe83ed12b9 0x29d6148828b1629 0x29fe15082a50bf9 0x293a187c30f0805) (w 0x100e1c983950662 0x68a38dc0390e35 0x1c6c1d5803b006a 0x2a4619984f48e37))))) (q (q (q (q (w 0xf5c2ff83350965 0x2a4418b435386a6 0x8ec35044b3916e 0x2b5628684689523) (w 0x24020e7c023039d 0x8c09949018046 0x22ee01188ba8267 0x1c1a4dec0231379)) (q (w 0x8c00547078046 0x4601180108017 0x28e200ac0230029 0x8c5774a398046) (w 0x2bc60118af095df 0x24a20c6c0230319 0x8c56949298046 0x1bb404680ea8047))) (q (q (w 0x3ae00586a6811b 0x2292569c183033d 0x28c40748a583da 0x1eb40e9816295eb) (w 0xae43b7862895fb 0x5400880ea9613 0x2c00a863e81d7 0x2c6601c83aa8c7f)) (q (w 0x3c258ec0670619 0xa4430040f18926 0xa6c38444938516 0x1bd405b8792963f) (w 0x2c8e05181429643 0x1baa592c44f08bd 0x24d649a86e10172 0x2c9e3ca80b70ded)))) (q (q (q (w 0x20be1b882ed105d 0x2ca60a6866b04bd 0x205a4dac5e11369 0x262c3c94817831e) (w 0x2cb607181029657 0x512453c0f3114d 0xe9455b414582de 0x2cc605d808c965f)) (q (w 0xbec1ae835f0af1 0x7741b1843c85f7 0x22ec49445798f72 0x1c2440987729253) (w 0x53c0a688ce8e13 0x2cce19c830c919f 0x1b8406180d10d45 0x1fee3fd86ea8d47))) (q (q (w 0x13ba59ac65b074d 0x4431f4b3789aa 0x2ce61668ae08c7f 0x2a3a59dc0e30e79) (w 0x145435b4b3d845e 0xc5a59fc499151e 0x272456584a3068a 0xaec21180b50892)) (q (w 0x2d0e0c88a9c9683 0x168a5a2c289039d 0x1b225a3c0a9016a 0x1b26418887b089e) (w 0x14ac551896f159d 0x2d2626c84ee959f 0x61a5a5c1df039d 0x115c5274b4d83da)))))) (q (q (q (q (q (w 0xe541208331004a 0x1d144a6876888af 0x25bc2434b4f8296 0x2c437f4b518912) (w 0xf2c3ce4b538e3a 0xc325abc14316ab 0x257c2794b598592 0x2d5c0a18b2a96b7)) (q (w 0x2d5e21287389657 0x28c5954b5d8fe2 0x2d8607285a096bf 0x1ca25b1ca1116a9) (w 0xaac4e94b65937e 0x22dc2eb87290552 0x1bac05484491392 0x177433386cb07a2))) (q (q (w 0x20a432e883d0cb6 0x175e090878b01b6 0x9644e9c20512dd 0x64459f8a8f15d2) (w 0x20a45a083a695d3 0x2cfe1bb865b0cde 0x2cfc365868511e5 0x22343758ae90f2e)) (q (w 0x2d7c5b187930bae 0x175e508879d0ac6 0x175c5a0c3d11269 0x293a2ebca110f3a) (w 0x177c1078afd0d86 0x24dc4bc82990bfa 0xe441478aaf01ca 0x19b443d883f0d32)))) (q (q (q (w 0x1e7c1f98a150cd2 0x2d424f85330b0a 0x1e4c44686eb0152 0x1e2c0cd837716aa) (w 0x175c508879d0f42 0x38c4df439196be 0x1b0e21a87388baf 0xf7450ac3310bfd)) (q (w 0x4e41ca856d06aa 0x177443d86cb027a 0x195432d89bf0552 0x21a441487390cba) (w 0x293e3dd837701b6 0x196c34186cb11e5 0x1ce407188290cb2 0x1b0c5278b3d100e))) (q (q (w 0x1bfc1e98121087e 0xe941c688e10196 0xfd443e4a4f8722 0x218c43ec377130a) (w 0xd540198ae090c7 0xe542b6801f0222 0x1b2c0808139027a 0x196c2e785dd10f6)) (q (w 0xffc1f7865d0caa 0xaa407188691052 0x218c37f8739086a 0xe441bb8a4f0e3a) (w 0x59c12340338f76 0x63c12d88bb0223 0x50c06180d10f7a 0x206c2938769045e))))) (q (q (q (q (w 0x205c3de48638066 0x238406680c10d5e 0x246c06c4817845e 0xe941c68095130b) (w 0x293c0888928949f 0x206c43188170286 0xce11787690066 0x2b62088c22f04e1)) (q (w 0xf2c398427187e6 0x1d9c14f8271102f 0xddc1d289bf01f6 0x135c55f486381b6) (w 0x15b427b853b09b2 0x20c436585710556 0x10d441486550cb6 0x26fe37686f70dc6))) (q (q (w 0xd9c10384231125 0xf2c18681b30e62 0x22d426882c9093e 0xddc3998735089e) (w 0x265403e80789127 0xcc418b85ff0b6e 0xf740fa83550572 0x4e409e83950ada)) (q (w 0x177443d86cb0202 0x197432a865b0b9e 0xddc21a88691052 0xc64170882e80f3) (w 0x6cc24586d103f6 0x1e4449807d892e 0x25f4020829f137e 0x3ec0188767031e)))) (q (q (q (w 0x5140a9816710c6 0x238406180d112d6 0xe441d2838d01b6 0x4440908521045e) (w 0x17c2080c5630066 0x344159875b058e 0x5340c788e10186 0x4042a589ab04be)) (q (w 0xcc290822f0ac6 0x20450188688203 0x1b4455b82810106 0xc340d987f50266) (w 0x22d4164849f0796 0x54c1bb83a5089e 0x20403e880a8103 0x25f402088bb1002))) (q (q (w 0x59c07d8767031e 0xe941c6896b028a 0x3440618521045e 0x1f61d2866b01b6) (w 0x19c44b581671379 0x1f412f814d031e 0x4040a180c301a2 0x148411783910222)) (q (w 0x42c4c2407d8066 0xe941c688e1012a 0xf3c56f408180fa 0xc8c18d831f10fa) (w 0x5e06680c1002e 0xa6c13883cb0e29 0x4061e587f28107 0x20e041871f10fa)))))))) (q (q (q (q (q (q (q (w 0x114c04b88fd0a31 0x25ac0a280d902ce 0x238400b808311a6 0x97c14f814d031e) (w 0xe340408b3d0a96 0xcc290822f0722 0x6e4338401780fa 0x59c2298929039e)) (q (w 0x924469896b028a 0x26ac12f814d031e 0x5c0408b3d0a96 0x5e11780330a42) (w 0x24ca019c3d10dd5 0x108c369882910de 0xf2c5738793043e 0x1e203ec79d093e))) (q (q (w 0x36c01887290552 0x2061e5879280f3 0x63c35380c91235 0x36c1bb8b648107) (w 0x226c58187948223 0x136427b83db15ee 0xcc4267874909ae 0xe542b6856b0556)) (q (w 0x196c43d88310d96 0x10d443488290caa 0xa7c394878b06ee 0x36c099c0170722) (w 0x5a424f80648287 0x1e4353807d039e 0x8d408883d10dd6 0xe440a1825b046e)))) (q (q (q (w 0x5c3ce85210e8a 0x21b2032c0db0242 0xfcc3cf80798b0a 0x21a41f283cb0f26) (w 0x50e59587a100fb 0x5c3ce839100ca 0x1b2c343416981b6 0x20a432c865b0d06)) (q (w 0x14cc2c587930846 0x36c24f81110f3e 0x6443cb81430f3a 0x1e741c8816902fe) (w 0x1e4a088c0db002e 0x1f4394842516aa 0x1e8406d807d8f3a 0x20c00b839100ca))) (q (q (w 0x5c1d28111012a 0x194099825880cb 0x21244e986b68107 0x97c28a8259092e) (w 0x175c01941118a42 0x5c3ce83770e52 0xd9c58e86d28267 0xb2417184491266)) (q (w 0x23bc3378395074e 0x1b1c365849f10f6 0xddc2118a490d8a 0x1e4c1e787fa8287) (w 0x1e5c041829f0286 0x1e741c885630222 0x20e0328259002e 0x1e7403e80e30065))))) (q (q (q (q (w 0xe4404187290f42 0x74444d407d802e 0xa9c15183f115de 0x50c5208adb053e) (w 0xb942c587930846 0xddc24f847d0a66 0x1d243cb87450f16 0x1940bf81330f3e)) (q (w 0x1f40c8879d0722 0x642d04083802e 0x8dc0e886a709b6 0x50c14f825d15de) (w 0x1bac3c980df01ca 0xe4404183d10796 0x1e7429087450f16 0x6443cb818f00ca))) (q (q (w 0x1ca2032c01700fa 0xe4c43d8669150e 0x1e4c2c2879f07e6 0x1e8424f83cb0a66) (w 0x1e741c8837700ca 0x21f40404065802e 0x16142ce879e80fb 0x1f43d0849f0a66)) (q (w 0x5c032879d0e16 0x125c52b40178722 0x1f60a287fc80cb 0x20e13682650f39) (w 0xb2c2ff4017802e 0x1bfc5a989768267 0x5a626889988287 0x73a0dcc4c5039d)))) (q (q (q (w 0x7dc54c89a112e2 0x13320fbc1b1036a 0x996236846b0676 0x28ba138c93715d9) (w 0x23140fb42ab8762 0x24f432e41f782de 0xd5615388268677 0x93c1188167039d)) (q (w 0xb942c943918492 0x25da23ec42106d2 0xb8c0f8459d87e6 0xd9c4e3830d0bd6) (w 0xe54224829d0592 0x20f443d86830cce 0x13ba0f8c6550cb2 0x41a14ec4f50692))) (q (q (w 0x38c39c4349944a 0x5a2ebc6ff0b6f 0x83c5a445f1852a 0x1b4617183a68cd7) (w 0x191a369c1910221 0x1c2e1ca88b51522 0x20623adc4a3062d 0x1fee00b8797852a)) (q (w 0xf442c888278796 0x9642ba884890c7 0xb0a437c191151e 0x2e443e489392fa) (w 0x21be24b886e918b 0x2dc2ab85970e75 0x1fcc4318701002e 0x165a2abc8270be2)))))) (q (q (q (q (q (w 0xb2450545f1884a 0x218e26b889a904f 0x24f61fe83ed1135 0x192a4b8c2370f79) (w 0xddc29b875709d2 0x2154334844307e6 0xddc1c9864710f6 0x112a221c42307e6)) (q (w 0x24dc53f475786da 0x1961368064930b 0x155e3fd85571049 0x64435b83030365) (w 0xb9c1728ae08ff7 0x26fe2b1858e9333 0x2bdc567820504b1 0xa4c38e49d38322))) (q (q (w 0xd2c0fa89f49407 0x1774365813d0ada 0x20a4196865d0cb6 0x108c1bb8995148a) (w 0x26fa0fac2a9131e 0xdb427949bf879a 0x100c01283949417 0x2896455887b0482)) (q (w 0x1b7409f806b025d 0x20f43338a5906da 0xddc522882907ca 0x1c74035c0c9084a) (w 0x1abc39c842505fe 0x32600b80db06ee 0x18d409c827f0a7d 0x197432a86050bba)))) (q (q (q (w 0x21a4414847d07e2 0x4be1bb8adb084a 0xe9c26988ef06ad 0x168c4cc88b7062e) (w 0x21ec3648395059a 0x1bc36e427f86ee 0x43c1b683e50256 0x19a409d8a59088a)) (q (w 0x10943dd827f0bb6 0x24b2037c37715b6 0xb8c18083a703e2 0x39c0378075009e) (w 0x201c113844f025e 0x63c36a829f04be 0x2fc3de8031114e 0x8e40cd876b0146))) (q (q (w 0x149c22a80690f76 0x1ce421282ff0e3a 0x155c00b83770a9a 0x3243b4881b1252) (w 0x220c52c404f8fe2 0x229c4b888a280df 0xdb410e806f053e 0x206c027813f0dba)) (q (w 0x1ce421282ff0e3a 0x5c3f883770192 0x1804311820c809f 0xdb452c828b0ce6) (w 0x39c09f85a10dba 0x64035806301d2 0x109417f871d009e 0x1eec00b83770e72))))) (q (q (q (q (w 0x3243b4892903a2 0x155c40d85870fe2 0x243c52c406f937e 0x157c39c836d07ca) (w 0x6d416482210dba 0x24a4262816b08de 0x12742a0876906ee 0x1a4064806f0ffa)) (q (w 0x26fc40d85870fe2 0x1bfc13586ff0aae 0xe54099839280d3 0x2ce2037c87b0526) (w 0x87c0e740758596 0x2b6c25840bf8442 0x3261bb82910c06 0x155c2c386c31035))) (q (q (w 0x13fc27d870a821f 0x4be11580750257 0xc5c2fe84b90cd5 0x16b40b085a3126e) (w 0xe5432882910516 0x2c64082407580ea 0x4ce07285c70caa 0x136a087c10f0fe1)) (q (w 0x1dbc138416b8b42 0xe4c166870c836b 0x13d20f8c377072a 0x2d5c0874221841e) (w 0x1bc34a8074821f 0x136c31b406f825e 0x16841c9829108ae 0xe9a03ac395059a)))) (q (q (q (w 0x1d4303883d0626 0xe4c16684a30c66 0x37c05b8377072a 0x15aa03ac53b01ca) (w 0x2154148816102d6 0x1d432886470b5a 0x14ec07280df016e 0x89e26c89ac80eb)) (q (w 0x9c630084db041e 0x5c05b85970e71 0x1112034c069021e 0x16b433481610e1a) (w 0x2dc0f8865110f6 0x9fe2f88738821f 0xa2c22c82210c01 0x5844b483950b42))) (q (q (w 0x16b443d86990522 0x112433986690cda 0x2dc1bb810f06d2 0x1f42087c0e501be) (w 0x280a110c0e501be 0x1b0c40d8313900a 0x2d5c3f88557002e 0x1fc41e686fe86af)) (q (w 0x1ce414881f4879b 0x7d640d80170f76 0x158c21f806b009d 0x5c05c871d0e72) (w 0x1572035c26b03ea 0x1504434845787ca 0x14fe10e8a4288b3 0x155c0fa806908b1))))))) (q (q (q (q (q (q (w 0xbfc38e406b80d6 0xd5c03586fe83eb 0x176409d406b879a 0x1dc10681190c32) (w 0x168449b86010ba6 0x3a4148828b131e 0x4fc36e87390552 0x206c462871d0f76)) (q (w 0x1daa03bc0bb0156 0x28c03b811984d6 0xaca09dc01701b6 0x1514011825d037a) (w 0xf942ae85050a22 0x9ac39c82a913aa 0x1da42ab881b0276 0x2072011c0db00d2))) (q (q (w 0x271c4cc84d314ca 0x4ee1bb83f107ce 0x46605180db0231 0x24a40e88a7f1559) (w 0x1ce4074826b126e 0x1c7408c813f0dba 0x5c05580b90176 0x8c06d87690f76)) (q (w 0x1c74031804e8233 0x5c1bb826b05fe 0x8c06d8563087e 0x13d41f289da809f) (w 0x19b443d86990726 0x8741b684490cd2 0xbfc38e813f0dba 0xddc0118119009e)))) (q (q (q (w 0x1ac0348557002e 0x8e37f8357079a 0x180a027c2a91491 0x245c0e788b703c6) (w 0x158429a8545098a 0x18e3b487bb0aba 0x36c05180770ed5 0x18c1f28a4115b2)) (q (w 0xaa44c782910516 0x5c1bb85630e72 0x8c3fe80690aae 0x1bfc135835710ce) (w 0x102c45d857880c7 0x1504443855d098a 0x7d43b4852700d7 0xddc1d280631036))) (q (q (w 0x1ff40348557002e 0xd5c433843f0046 0x18e21a85968047 0x165c21784331429) (w 0x25dc2e3887b072a 0x48439c80e30206 0x1eec2ab854d06ee 0x280c00b8023016e)) (q (w 0x21cc2b34069802e 0x13ec09784d706d2 0x3941bb8adb021e 0x1de05b842314de) (w 0x8c05b827f00d1 0x2b542ac4023802e 0x1cc2034c4c305aa 0x46637a810f80c6))))) (q (q (q (q (w 0x5c11c83d11642 0x155c2c585850fea 0x1614597413f8046 0x7d62ab8023027e) (w 0xaa44ca8a7711e9 0x1b8c1e8802284bb 0x188c09f825d04d7 0x20a432d86cb0cba)) (q (w 0x83c4b6425d83ea 0xa2c2d0860109b2 0x1b4a13fc0e90522 0x1a1c1e886f904da) (w 0x196432d86830d96 0x2cc401e803b074e 0x8c2c2837704fe 0x1bb40fa813f0aae))) (q (q (w 0x36c00b80bb0156 0x1a2c335427f84ba 0xda42d18603059a 0x1a4c1ca8449116e) (w 0xfc452986470cce 0x2b6c4ea82910516 0xddc15480e901ce 0x4fc2ab854d002e)) (q (w 0x2d6c49942ff83ea 0x9aa1abc36d043a 0x97413f86ed05fe 0x9ae1e8870284bb) (w 0x8c2ab858504ba 0x1a1c5a68a4884bb 0x22dc1b485eb15f6 0x19a42aa84491596)))) (q (q (q (w 0x21ec41e88c910aa 0xa9c064427f8c8e 0x2154339828b12ea 0x171c2e285cf144a) (w 0xe54201801f0212 0x2b6c0cd807704fe 0x29bc06f80e506ee 0x4fc0fa825d016e)) (q (w 0x21ac419413f802e 0x5c1bb813f0576 0x2cec537413f83ea 0x8c2ab8585027e) (w 0x5c0fa825d016e 0x4fc4128022827f 0x1dbc4e78998827f 0x257c22441f5874e))) (q (q (w 0x27f4048425d89da 0xbfe457839284ff 0xe3c2b084b50d55 0x125431c43cd87ca) (w 0x14ec4cc442f8a3a 0x299c32a86c90c6a 0x116622783771052 0x21541d480db11e5)) (q (w 0x70a2abc83d1192 0x156627d822b1332 0x15ec1b1c3630f71 0x56c14345798a82) (w 0x1b3455d86c4850f 0x158429a84b50ace 0x108c14383e50aba 0x13fc45a4287816e)))))) (q (q (q (q (q (w 0xcee19d88288ba7 0x19342d6867b0b81 0x80412c45db8ca2 0x3ae1ef80ea8bd7) (w 0x1b2c1ca8a930b81 0x14c2d6887b1062 0x197432a865b00aa 0x2dc1bb83a90676)) (q (w 0x9e41d781168c67 0x8b411580930c4e 0x14c43d83950806 0xf9c32e865500aa) (w 0x21a41d4833b07e2 0x2dc2f8842306ee 0x26c4114860e8127 0x176c46486a10976))) (q (q (w 0x170208bc44f0c8e 0xda435d422d918e 0x11243b789c900a6 0x2d41bb81071482) (w 0x20f4333865d0b9e 0x1ba21d7c4231052 0x22740b0463787a2 0x263457d46398176)) (q (w 0xb342e986388cd7 0x5dc23646398176 0x138c243468b85b6 0xb6c0b880f08d57) (w 0x232442a868681e3 0xe4c4e685c08d0f 0x1706455887b1062 0x22d416685a30275)))) (q (q (q (w 0x4ee1bb844f02b6 0x1aaa1f0c3e10715 0x63629181cf031a 0x1ce2355c2d51221) (w 0x18c39446bb80c6 0x1b4e59687388d93 0x90236ac03d1589 0x2dc514470b92ea)) (q (w 0x1dae2ed83928e1b 0x24323dcc5f10e65 0x23401e80bd10f2 0x2f62f88726811b) (w 0x1e243e8c0630e4d 0x159c15184dc90d7 0x176c40044dd8ad6 0x13842ed89e490e7))) (q (q (w 0x220e28e88730ae6 0x259c24a82ed0f05 0x156c400868f0a1a 0x147444184b5141a) (w 0x1ba441c6510bee 0x69c37a803701be 0x864217896702b6 0x10b43f487ab0fda)) (q (w 0x106444184230862 0x15341bb83a70756 0x191c41e86510bee 0x10bc3868702913b) (w 0x1c3437b48a78fea 0x1dac3f4842f115f 0x10644538a0d096a 0x220e1bb83931106))))) (q (q (q (w 0x28a23b5c3770ed5 0x1e0a453c3770846 0x156c2868967092a 0x17dc28e876b096a) (w 0xb8c1bb83930ca2 0x10bc21188ae8f07 0x220c3c188af8fd2 0x1e0e1bb8393113a)) (q (w 0x2aa2441c42f0e05 0x1b54414489d885e 0x247c30c883d074e 0x138414f85730832) (w 0x11c41bb88830af2 0x15ce1a186ed0a3a 0xea236ac42f164d 0xfc01e89270ca6))) (q (q (w 0x1bb410c8943158a 0x10bc59048f38846 0x15cc36a88f3121f 0x2ec055889d0686) (w 0x1e0c2388377016e 0x1f0c40a87e08ae7 0x175450647839016 0xbfc14584ff0f06)) (q (w 0x193433d85f702b6 0x17561c986510522 0x40c0f580df0e66 0xe4c32885cf0be2) (w 0x78386ee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(16,1333091880732368901),(17,1116985623434682453),(19,959366238378991749),(21,828761849185116293),(23,1616862093603823717),(25,136901277679640),(35,13825794191),(36,74357424264358696855126184),(39,1720444883556876319),(45,19948751844240868136501252),(49,4685864854621132103700),(50,140754200354985),(52,9445872504003733717197),(53,5192928284428498092627729614913693),(55,95044010285570931401813143518541071045204104735506438),(58,1416241616613679266014717156336724665646129175),(59,2576128493481046649939167097036825),(60,140204713124060),(62,136351589933156),(64,136901278040116),(65,12416524340),(70,172880558194198798053904980178857837633540),(71,10551960982613777358867),(72,9187550532977523703905),(73,172880059713393209700962161196229319663638),(80,968373436022988947),(94,50778463484024624500645908),(95,837766848812695697),(100,479135186863251997270617925702222740832276),(117,8228243265655498244148),(118,25994340227052891329839108),(120,127008962322565),(128,138555176222816),(134,1612345298024652847),(135,67704531803807354697490452),(136,76775977064510340285644950),(138,8412530502476195242009),(139,31149614140813834617723018584753427633041483907076),(140,67705454280627576560590868),(145,14093884496543895789647),(149,30528513261094473682018324),(151,144296506903552031992552388359303886700550),(152,117656267702335),(153,15348082927575582801927),(154,6896281739058667973788143892611076),(155,262468981064678267941168398340),(157,9683596973185151172178752848948597795726389559302),(159,92915846799445),(161,74959156884855732812005398),(162,15369412777),(163,3023129),(164,32038858743756181790359570),(176,11363649242107861958661),(177,10773132750418941878276),(178,10773348927599370608644),(180,1612358493842235462),(181,314468808947960346194156240900),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(192,16644276349),(195,1324083581899038726),(196,1324114368627269638),(198,631419546256495266526410383522),(204,1035923583082487942),(212,815249400431542409),(218,58488181990143368304528380913181048836),(220,9335119980315284979874),(221,1806001728584532012),(225,38387896242240905932324934),(228,212945635988693620552458354692),(229,1860056471401291838),(230,13134536697925339521029),(231,102266259734690),(238,9445881522749001547966),(242,13209309965288424849455),(244,10551960975468025602070),(245,1261054627659587589),(248,462801633332184017079218392570527962292244),(250,32156849593005652289588398806787894425953862041604),(251,76473118411300978417803400),(253,139654017433777),(254,1071984270167023791),(255,1144052860663316666),(261,1783483730447704105),(262,175925014814737),(265,13429788191944442880044),(272,247614304797868557028076740617),(273,97318457409577),(275,572008833883701295),(278,7221300467344781963859570448474132),(300,104465954029718),(302,495455339148984400),(304,2892073),(306,9298203974172413362340),(309,139654687866904),(312,14905541226990418739244),(317,136353871487108),(318,15385147562958699274317),(319,7748497032860723172618638663098462),(322,1108009767241474203),(323,348491183138546081552337113889777431945241),(334,202317387915312),(341,1148557009912365228),(342,14757962747159198941214),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,124804368744580),(359,1459212463857246212),(360,1468220762757849094),(367,8560320698775009263749),(368,1026937276964839556),(372,1468229558850871302),(373,1585336894333083677),(381,633902378359595182179548192902),(383,27808430166953311500271636),(391,12839492374438441771036),(393,1148557009845231669),(395,15053020595190753755202),(397,923326993851793540),(399,932334193106534532),(400,262472608100405034161413668908),(401,986377388634980484),(402,846844077627690162641904517140),(403,119860593524899),(405,14021056788617746849869),(413,28412966877232324765974536),(415,15906668685),(420,279249566853939208),(422,1468220762757849127),(425,7464233775313633912863685140152348),(426,1720444885033271343),(427,60479649857553),(433,77380661434359820748185790),(439,262472305868950137102397882384),(444,16644759636),(445,1612345298024800335),(453,981902380739747986),(456,6789217066326523396244),(464,8560320698775009263765),(471,172884047579947010287395558667343909535765),(472,140204713124045),(486,7221171720668393537435652585758741),(496,995413179621859474),(513,6896266878942124250284575321800708),(526,123323420671528301392281666),(527,1585320401323122719),(535,140754200354969),(545,4686035998007800537108),(547,1661881595122647120),(550,15938558890169411821616),(553,15436906723),(555,140754468946013),(556,11601895931596800531194301118002146881505887141892),(557,4058770140507771895876),(560,1603336998922854436),(563,9445872502353392214173),(574,463924093772226582),(575,9408961004756541432034),(576,3137893),(577,140754200363189),(581,1071984270166769830),(585,222108462784558),(593,15089828501747556081668),(596,195720251220004),(598,119988322751631005075972102),(599,1720444885033345118),(600,123323420585954960468557890),(601,8276134274198908866357629110730800),(607,14021128846212858519629),(608,13429788191944442740780),(612,2810177),(613,130307430383788),(614,138554371571884),(621,1819524075560099884),(622,7748194942240954539450896461873196),(623,1040432680804884615),(626,131407076245678),(627,139654017433774),(641,1927607717301207090),(664,115465624213971494951764030),(665,140754200363177),(671,202317388062737),(676,1148555905367113890),(677,136901949825174),(681,1711436585126027349),(682,12618144956902162473030),(683,124828379849043371237236818),(684,1416241616945986262485065935356494581961482244),(690,12148048020),(695,9482775003198496850098),(696,1720444884831887391),(697,191585055379633638208826681846482395661435542851461161),(700,9445881522749001294014),(703,1153061708313116862),(704,14093884498192089202719),(708,15385147574503235821645),(713,3579091736498750930966),(714,9371909852130196578344),(715,3468379745756301697044),(716,98964569841716),(717,1126035161941188755),(718,37782510914158511343714324),(719,1751958533056086060),(720,1823994134176776196),(721,1842008532686258180),(722,7748447747163028619411),(723,841875999259555773766445973557),(724,9297861642867715055701),(725,2941225),(726,3547445),(727,3579091739247999762454),(728,19948161548430509430849540),(729,3252489),(730,238060911452208),(731,136345280520215),(732,3481873),(733,3547409),(734,1769972931565568044),(735,16644743254),(736,8458398706491145397265988627800084),(737,32644723813277031559643172),(740,4686022494357153366064),(742,3514649),(743,3547417),(744,4686022493256701829161),(745,30528513261094473547677716),(746,23112771396152834413625063054300438109276826910724),(747,136349643104279),(748,3383583),(749,12581165902558564524052),(750,3547423),(752,3252517),(755,32038674249289998237229062),(757,1076464776895651990),(760,3579060210198559006740),(761,163279154626568),(763,3547433),(764,14352044320389790793794),(765,14499618272979467206722),(766,1783483730447679532),(767,2515281263158786803703400460992540),(768,1819512527466643500),(769,1842030525603495980),(770,14942340130748496445506),(772,15384967400829044949012),(775,2150190453584585897409895756611588),(776,1612358492500041798),(777,37480611379034499618013212),(779,1612356293946564646),(785,3547457),(786,3252551),(788,262473514794756239832709087236),(791,3318087),(792,3318109),(793,172881056715537018568187460706670771118102),(794,1878068121400131634),(795,136900472274968),(796,30528771529030001079123973),(797,115465033918161135642271766),(798,80273342496875),(799,981897982156013608),(800,4686036001307274756144),(801,1026900988382969956),(802,3099395315889445421062),(804,139654687866976),(805,37783433354950489835978772),(807,3514709),(809,2810153),(811,202326045212720),(813,3514711),(815,1261055727171215367),(816,954843394345042004),(818,1134987379439861884),(821,7464194161232598119096429232799750),(823,3514721),(824,1143994578694602878),(827,1603340847884836932),(828,3449189),(829,3481957),(831,9076838540034976899143),(832,3449191),(833,3481959),(835,1860056472005361702),(837,1044961022799421573),(839,1144034165945630846),(840,963850593599782998),(843,163284725137456),(844,3481969),(845,1035908187637710950),(848,1860053722890649650),(849,6678405983748827086872),(850,1008886589873487968),(851,810728206269186100),(852,657604719426961424),(853,1139538264443338957),(854,136354073264332),(855,136349710737540),(856,1044962122311188646),(858,1950085029682249736),(859,1044962122311188649),(861,9150157065547073921044),(862,9445872501803636400285),(863,210015244607582),(864,3137845),(865,136347965448279),(868,54406347747512935403167764),(872,1540340480276619346),(873,1261144240944259092),(874,633900564269808393146088464405),(882,140754200363192),(886,548888),(887,138001058799764),(894,10920688686960572833809),(898,1261030437329993745),(899,9408668237791386419350),(900,756688853527756828),(901,945879281988037223644999745556),(902,29319919527918515347955737),(903,122407650373614628820762655),(909,103374078441400680801665031),(913,9335097462319832539309),(927,193528073035870),(929,20605184100368234344513846969725632540),(931,4685936921015491215398),(932,1035926878865449012),(934,14093884498193163231319),(935,945892588104301574292467490895),(937,1139537714486067387),(939,193520556802065),(941,2150158273491163044391430960373764),(942,3984933591627522580497),(943,12544348973408069525524),(944,1031445275242807444),(946,1914089222039158820),(947,136901949825159),(949,267425577257180178227812179988),(951,193520556744781),(955,193520556802125),(961,23112771396169782577643942339169371938850380914708),(966,101167217918085),(971,16913465397),(973,3689691126247949647876),(978,1747442840008957956),(980,486442092244607024),(982,15385147562959034818596),(984,9408979025202096021672),(985,130307430383781),(986,1333091881000968200),(987,119996218156275477900419097),(988,68912461503745603183779860),(990,136349240836228),(992,202326179414064),(994,1026923531727184040),(1000,50779570288669047073742868),(1015,6789203551128319410278),(1021,8560329705972317946025),(1026,140204712927389),(1031,12147957908),(1033,12147990681),(1035,16710893598),(1038,12618036870511105556559),(1039,9335178537559157022773),(1040,2892057),(1041,1107989974287294614),(1042,17181909161),(1043,1878109352213757972),(1044,1540282755446382614),(1045,12064648055249806393410),(1046,1720444882952806462),(1047,8523328114940160647304),(1048,3416421),(1049,186922681524277),(1050,1265563178176659478),(1051,3468379737509561810952),(1052,3579060201952221798408),(1053,12618009843414641926169),(1054,3383639),(1055,3416445),(1056,3121505),(1057,4612235516962065334364),(1058,4612235513113774637133),(1059,1771072099553237975048),(1060,1071984270166614182),(1061,1720444884832018494),(1062,1265563178176782358),(1063,1265563178176757782),(1064,1540282755446104086),(1065,63477573991950504935607605853692813334),(1066,3383679),(1067,3137917),(1068,4612235518062315143248),(1069,1612349146651205702),(1070,12080283700),(1071,688152),(1072,10201235480),(1073,2576140874392338474293128824471596),(1074,1253472),(1075,786456),(1076,3468402264857574031380),(1077,76772988043397618513158164),(1078,140754603188444),(1079,77682892871240829503873174),(1080,4686022494356415168604),(1081,844351881994457686975585787924),(1082,140204712927452),(1083,1720444883154198590),(1084,2941271),(1085,3416405),(1086,4685909891720541347860),(1087,3137895),(1088,9076843046387410722982),(1089,9445877016949343371288),(1090,130307430383793),(1091,140754603188460),(1092,15237582613719651237950),(1093,1612349146651058246),(1094,12080848948),(1095,111234163051921926785728560),(1096,7748667831708851914846762539794462),(1097,74356280539201229489848452),(1098,3023207),(1099,9408965512753543889007),(1100,226505905651792),(1101,262470492037476332793191841836),(1103,101167217746067),(1104,117110337872019),(1105,1148522370933604502),(1106,32040297639337375192899590),(1107,4685909894469455093780),(1108,21476401200),(1109,3416373),(1110,1616862093402497118),(1111,2854834345035456339140784555348402525985980469),(1112,25692699239112873404039188),(1113,1253462),(1114,30528992889958886600376340),(1115,15053020599039849799746),(1116,1071984270166769833),(1117,140200551743650),(1118,15237506057473788264470),(1119,3137857),(1120,25703202864),(1121,1148557009912398008),(1122,4685909891720541544477),(1123,140754468700269),(1124,3383655),(1125,64079746868077093224218708),(1126,116010826121366),(1127,140200081907862),(1128,1720444884832018526),(1129,16711590021),(1130,140204712927445),(1131,4686036005155095838768),(1132,76171071437359852419358856),(1133,1153060609606819997),(1134,572025879065509936),(1135,968375086901149846),(1136,12349513876),(1137,1724930340168572950),(1138,136901613223960),(1139,2793769),(1140,9224493560170953719986),(1141,1044961022799683748),(1142,1261030437330010129),(1143,3449175),(1144,4686022481711024300054),(1145,11601806721809361966727107914126269657694213390340),(1146,175930383663135),(1147,17047216301),(1148,136903559659604),(1149,1720444882952806479),(1150,76473819184912146277613718),(1151,125906430894253),(1152,9298203974172413624516),(1153,1657385142790520909),(1154,3449129),(1155,1661854653530554404),(1156,572025877991653407),(1157,125906229469332),(1158,12618144956902162448454),(1159,633900564269790378747310546965),(1161,13134545706772720951337),(1162,4686022487209388245054),(1164,1121523316177813670),(1165,117657945956485),(1166,1126026915603955899),(1168,210015244501051),(1169,4686035998007800537158),(1170,136347965464671),(1171,10920927384338698674214),(1173,101167217746053),(1174,3579091739247999860806),(1175,9335160511064878760114),(1176,12544222866021097578525),(1177,193520556818449),(1178,810733705034899477),(1179,1787965337157812228),(1180,12581251468754743345222),(1181,954810955395702807),(1182,2535563671855448907461402672087084),(1183,1711436586065633372),(1184,1603350193733673028),(1185,4685909894469455069254),(1186,153941761531924),(1187,9076843046387410583687),(1188,27808430166937916458303496),(1189,12349513892),(1190,136901345706132),(1191,3449113),(1192,98967321813032),(1193,9408965512754617892927),(1194,1711436585126035539),(1195,1261023840260128773),(1196,24696938544),(1197,115461676867482286417764446),(1198,14610298737421724516418),(1199,3023201),(1200,486442092244631600),(1201,1148517421923115158),(1202,169876224376840),(1203,1333121018595975206),(1204,11363577184513824161817),(1205,16711590052),(1206,572017632325533727),(1207,139654017376430),(1209,841869352861222924863956205588),(1211,3394583760612538630164),(1212,1751936540138848260),(1213,4686035998008270356542),(1214,1107994922089595015),(1215,101167217672229),(1216,3481897),(1217,1771072098453726330888),(1218,262463237929012188374643032068),(1219,279249566853939220),(1220,846825343151766330858523050071),(1221,810701265616691252),(1223,572010485097603134),(1224,1878069770868924493),(1225,117658214178902),(1227,196270208417840),(1228,2150190460839210870385628521054212),(1229,101167217582213),(1230,9076843046387409870919),(1231,1035944471051493460),(1232,124806919266468),(1233,1067447680156934276),(1234,1031423832416788613),(1235,1108016912322150575),(1236,9445881522744840306863),(1237,1107986675551035542),(1238,572017632124321840),(1239,1148522370530853014),(1240,1612349146651205670),(1241,1040435979876737174),(1242,88558428450222707931988034),(1243,195729983045699),(1244,1657394489109307440),(1245,1107986675349635135),(1246,9408668239440653861014),(1248,136348636086288),(1249,954848893111279751),(1250,1116972981131706408),(1251,123314344747336099095494722),(1253,1585335794821406800),(1255,1585320401255964703),(1256,1261054626988498963),(1257,9371986446864805601430),(1259,9408956492909435797708),(1260,9408965508355497582782),(1262,140754468700347),(1263,16644038719),(1264,14094897809210108289103),(1265,108312969494662),(1267,10920927381589449711621),(1268,169876224393236),(1269,1720480069539807326),(1270,175925082054687),(1271,1819512527466668073),(1272,981902380337037398),(1273,1445725307562344510),(1274,63473212927221098099327446318045315116),(1275,1589840494832894014),(1276,1139547059999326365),(1277,139104060407995),(1278,1720506457818873950),(1279,7895778481180013936688),(1280,1121521663688933544),(1281,16644276277),(1282,122408425186410819356295234),(1283,119688342092277903713206338),(1284,38386973864499874327928857),(1285,1657385142521823249),(1286,140204713124076),(1287,7895778477331723239472),(1288,12349513749),(1289,1657393389127729200),(1291,1585335794821480477),(1292,12349513891),(1293,154487894032464),(1294,3579091732646768836616),(1295,959366236432547868),(1296,123323420585954960334340162),(1297,7859209291242790887558),(1298,69288037731723697135179020372218626054),(1299,1585320400517718047),(1300,3579091739247865643028),(1301,1139548159443574949),(1302,77380661420849021262217422),(1304,959367887847833757),(1305,7895778477331723239465),(1306,12617996332616565071891),(1307,4686036004056188305456),(1308,9445881522748464136354),(1309,1544804498559189054),(1310,233653603532848),(1311,1540298698834763798),(1312,3579091739247999860758),(1314,3579082729299630088214),(1315,59380138213393),(1317,1720444883556900895),(1318,495449291499372592),(1320,1139548160047939757),(1321,562167573797991605099480959979389916266540),(1322,990912328840544404),(1323,1153058409375654072),(1324,1585320400987488287),(1325,9224480048822248685746),(1326,1121526065091354820),(1327,1121523316177813639),(1328,1121527164602982497),(1329,126041880375618785197236244),(1332,1148557009912316094),(1333,1603340847884836900),(1334,563003285842878486),(1335,3468379745755899019284),(1336,1148545463832297679),(1337,1139548160517644445),(1338,49183586034495471698888844787342000132),(1340,4685909891720541683774),(1341,1950087779065298964),(1342,130307430326444),(1343,1783483730783207455),(1344,202317522141225),(1345,1914090322020401200),(1346,4685968444013859700798),(1347,1585320401323089951),(1348,8560329682881567031432),(1349,572013783833624617),(1350,10920711208807335895048),(1351,1040432680939102358),(1353,34896786078917436165541591087193280535101471506436),(1354,1787985130246430726),(1355,981901280825409620),(1357,103367843513969610435764303),(1358,1040435979876712614),(1359,9408911461862038323398),(1360,4686036004055785652309),(1361,127008962560169),(1362,4686036005155297280085),(1363,12876304794493026664514),(1364,981897982155882520),(1365,1468229559052197894),(1366,53332622688273),(1368,1148557008368713906),(1369,66498779337645340180627590),(1370,9408839397120100843670),(1371,139652338819167),(1372,9408884439712303276198),(1374,4686022490508124471376),(1375,59152795997940253360276976861945643044),(1376,1720444884026613847),(1377,12617982821817683009561),(1378,30830486412040401280090116),(1379,1022438075987951764),(1380,1261055726500126728),(1381,193520556818509),(1382,12617996332616565121031),(1383,1144041314314469545),(1384,8412679160296561352741),(1385,10920936388789107236900),(1387,1148557009912447198),(1389,3579078225700204462100),(1390,14093884489946423287870),(1391,1008926177124515936),(1393,9335047910074916995096),(1394,11363649242107862130708),(1395,8560118009301034123397),(1396,1144041311294529686),(1397,1107985025880760470),(1398,119687567288493311217205314),(1399,9187334327205899813014),(1400,77078245480485829779751074),(1401,8117526774614708363397),(1402,12147957781),(1403,130857387729065),(1404,9076870068535266394247),(1405,262474119257666047147430658054),(1407,1720444885033345086),(1408,6937173413731375992848760355668055),(1410,15385134050510213890067),(1411,1126035161940901971),(1412,7139670654000441053934441030262788),(1413,224857241853998),(1414,262472608211103519599787155502),(1415,2150190453584401461496005454520324),(1416,309517049676330112222436474926),(1417,21476401329),(1418,402911936794586905668454704529741002719236),(1419,2251609940426824538008949281472556),(1421,33249260523574189116170278),(1423,92369446740008),(1424,8264952076524132671509),(1425,12148088853),(1426,1603338098971279396),(1427,8412526029114077519893),(1428,9076761955752373149848),(1430,1261055726500126740),(1432,25691629156803867679301638),(1433,8744801638765108428936),(1434,1932095923027591238),(1435,1657384043412848687),(1439,8701468188776658409987367395074069),(1440,1121495273731432469),(1441,1040435979876712617),(1442,75564874290398735776366746),(1443,15089819494548301324294),(1445,1067455377946484898),(1447,10939957300),(1448,76775866388575340004229286),(1449,1116978479696093205),(1451,136345952182359),(1452,1044949476047913029),(1453,194071184932912),(1454,136354475008087),(1456,122406949266701350246432772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc11586390ba9 0xf4437b45d582b6 0xddc3c185d50fc3 0x8ac08b4783914e) (w 0x18e417f84d109f6 0x1fb43f5815b0baa 0xe4c3c187e90f56 0xf4437c411786ee)) (q (w 0x249c2d5847a8f07 0x227605b826a8b57 0x19f40c285b10d69 0x12d453585c3148e) (w 0x113c10c889d141a 0x1bb405580bb0f06 0x2dc433815b016e 0x20a432981a68d6b))) (q (q (w 0xd5c173808d0b62 0x864268894312da 0xddc2118783089e 0x2dc37680ab0176) (w 0x2dc35a886702b6 0x1ad61e88b26811b 0x22ec2bc408d811a 0x15cc04681169223)) (q (w 0x2361f2840b082e 0x15841d884b510e5 0x45c2a18572822f 0x45e1bb83930aba) (w 0x1daa2b9c377115d 0x45e08b8573118e 0x170404886950f81 0x15043fa8219092a)))) (q (q (q (w 0x15842ae84b50a1a 0x1bda439c3770f83 0x21cc3f4842f0f72 0x135c41981f08f73) (w 0x29bc14385db094e 0x19aa0f8c423096a 0x1a5438d890d12b2 0x8642e085ef0caa)) (q (w 0xfc41f381f10dda 0x12d40ad847106ee 0x133c14f8b0083e3 0x13bc1a9856b02fe) (w 0x195434a86c512ce 0x1fb410c85c10bde 0x144429a81f10f56 0x15842ae84b50a1a))) (q (q (w 0x100a0f8c54d06ee 0x1b142e7887b03d6 0x14d413f42878d9a 0xa1c2ae827f8a1a) (w 0x1bdc04980e501be 0x1fa424a842f0846 0x45c3dc81f10f5e 0x24e046812106ee)) (q (w 0x614350822b0275 0x113c53585c30cea 0x202c3e188150432 0x12d429a85410fea) (w 0x56c1bb85610aba 0x200208bc3770baa 0x19aa09dc11710da 0x1c6c486895911a2))))) (q (q (q (q (w 0x195434a86c51066 0x8642e085db0bde 0xddc21183f107ce 0x1a5427745c382b6) (w 0x86426885c10bab 0x14d43b585c30fd6 0xddc2b0855d096a 0x12d429a85c88b87)) (q (w 0x1cca2e4c5610aba 0x1fdc10c84d112da 0x4ec2e1866b8fd2 0x220a049c08d0126) (w 0x20f438d413b90da 0x19f433a80010bee 0x135c47983cd138e 0xddc21185c9094e))) (q (q (w 0x2dc37680ab0176 0x13ca1e6c21902b6 0x23cc1b484d7088e 0x243a350c4230432) (w 0x11c436a813b079a 0x21b444e413b816e 0x172236ac08d0126 0x108c10c83cd09a2)) (q (w 0x1b5433580b710ce 0x23604680930276 0x176a049c2530915 0xa4c3908a0d096a) (w 0x4ec14987168277 0xe4c1f287c08277 0x1c5a1e6c3770276 0xf34335c7e91262)))) (q (q (q (w 0x1c521e6c3770276 0x1ee645386d58526 0x1ee41f2829303e1 0x1c5c1fa857283e3) (w 0x2341e681f10fd2 0x19ac1f2811683e3 0x45e1bb813b0726 0x45c3dc83e50b85)) (q (w 0x1fa44628716879b 0x2340f88117079a 0x1752046c08d1682 0x45e2b085c1096a) (w 0x772046c3cb0119 0x265c53541f189ca 0x2f605e8636879b 0x1df22b9c4250e4d))) (q (q (w 0x2f605e85c18796 0x2f42e1c0b70c6d 0x2adc2cb408d811a 0x9ac05ec3a50e7a) (w 0x16142c585d58fea 0x1afc24084a88cd7 0xae415f88b48903 0xddc0ad848100ee)) (q (w 0x18c39980778846 0xa445298618857f 0x12a621188f50552 0x12a43dcc3d10dc5) (w 0x120445383f107ce 0x1bb410c842302b6 0x2afa3e0c2bf06ee 0x294c33d8a9b0546)))))) (q (q (q (q (q (w 0x904303860b107a 0xb340c184bb0ab2 0x134445a8b1b079a 0x120410c8377089e) (w 0x229c1f383f10846 0x1f043f0455982b6 0x215454942bf857e 0x1944323812b0b5a)) (q (w 0xe4c3b582ff0c72 0x259a095c15b06ee 0x97c366817f0bee 0x9c2303c51112b6) (w 0x9c606f80e50b42 0xb344f388e70729 0x8a414882708c73 0x198c187806f00ea))) (q (q (w 0x39406f84a30256 0x1fb43d5854d0c66 0x1be1bb82190c72 0xbfc43d8133025d) (w 0x10b421883770726 0x1a54418846080eb 0x10b403a83530bfe 0x1eac037854d0862)) (q (w 0x1be0ad82190fda 0x1bd203ac5a10925 0xafc3f4806f07a2 0x1be2c581210cd6) (w 0x4ae09d85a70fe9 0x1c5c03b83d10dc1 0x1bc09586d5118a 0x2342c2858b06ee)))) (q (q (q (w 0x1de2c2826a80df 0x28f432c412b816e 0x271c45b83a909ae 0x1bb41bb80011662) (w 0x4be1f38423016e 0x4ce2f786550e35 0x1b1c2fb88ef0e35 0x1364431413b8d9a)) (q (w 0x13dc09d856704e3 0x20c422f82910516 0xf9c254812f0266 0x8641bb838f07e2) (w 0x1bb4211815b0902 0x8a4300412f816e 0x2cc40c184bb08b2 0x25b458d83cd0b42))) (q (q (w 0x1a844a184d105ce 0xddc2118481025e 0x2dc37680ab0176 0x2c82097c21902b6) (w 0x162c097813387a2 0x234037812b0d6a 0x170c435863680df 0x1be046858500de)) (q (w 0x73c1a181e31135 0x1514262868f011b 0xa2c2ae85610a86 0x1dc43e188150522) (w 0xfc424d806910da 0xddc56d870d07ca 0x19a40f581b48257 0x21ec07280df0b9e))))) (q (q (q (q (w 0xddc1c989770ca2 0x78c2a281b8825f 0x1814249855d0ac2 0x205409783e507e2) (w 0xddc56d87710f86 0xf94097413b8842 0x150439587370aba 0x4ae09584250276)) (q (w 0x150409dc4571451 0x6d6095837704d6 0x1ee20dcc3771451 0x4ae09581b5084a) (w 0x1cc4071845712ed 0xddc32485410796 0x19ac037812b10ce 0x2b8c26289108257))) (q (q (w 0x1b9c2a0855d0ab6 0x2dc28d83d1126a 0x4ac03780b704d6 0x1de09580b700ee) (w 0x4ae2c2854108ad 0x1df409585730e19 0x1dc3c483cb0c6e 0x181426d407786ee)) (q (w 0x1afc2b3856b09ae 0x20ca095c535050e 0x6d61bb82bb1272 0x37c148812b0ab9) (w 0x2b6c1f283f101ca 0x108c1bb870d14de 0x234554412b836a 0x15842a18545098a)))) (q (q (q (w 0xfc41f380690aba 0x9ae37386fb07ca 0xddc148828b1452 0x1be215fc1b50846) (w 0xbfe26784d114c2 0x4ac24d83d1057d 0x23431f412b88aa 0x15842a18545098a)) (q (w 0x1e04148828b0aba 0xf941f880690e82 0x108c1bb870d15b6 0x126c0958637036a) (w 0xadc0f5816a80d3 0x2362e786230432 0x4ae07280530675 0x219c03483cb021d))) (q (q (w 0x1a6037807700d2 0x16841d484db1475 0x2ac05d83771662 0x43e21180b70dda) (w 0xd448686530339 0x290401dc03d0076 0xbfc135896d021e 0x1bb41bb83d10df6)) (q (w 0x86424d8423016e 0xf61458291047e 0x18da0b5c96d021d 0x2dc43380b7007a) (w 0xf603b806f00d2 0x100c11081591305 0x1afc0468651072a 0xfc406f8291050e))))))) (q (q (q (q (q (q (w 0xddc386812b14de 0x1a610c81b50846 0x22dc33682131505 0x32456d8a290d12) (w 0xddc153859f0c06 0xa440da84230a9a 0x25b4371408d8516 0x1a410c83d105fe)) (q (w 0x271c514406988aa 0x84e046860309ae 0x191c08482210729 0x88653783770b8a) (w 0x232135c29114a5 0x6d414882b510c6 0x12c2046c2a70546 0x23413542878c06))) (q (q (w 0x1c3456d83f10442 0x18dc0da842306ee 0x1a622a80690f02 0x108c1bb82910425) (w 0x23615382a3036a 0x162c03483d10231 0x2b04153828680d3 0x196c33386cb0ada)) (q (w 0x43c01d83a9107a 0x8fc148828b12da 0xddc1e886fb05fe 0x86421180b70dda) (w 0x124c26c816a821f 0x1bb405580bb0b42 0x18da08cc291016e 0x4cc03480b7021e)))) (q (q (q (w 0x1dc01e858b00d2 0xddc09d403d80de 0x1a64c587a10a82 0x15e41d880eb0ab9) (w 0x150415b829f14d2 0xf4034406f8a36 0xea2034c03d0102 0x11241f388b70946)) (q (w 0x188441e866f088a 0xddc03780b50c32 0x1baa037c78b0f32 0x8640378077911a) (w 0xf43d087731316 0x1a601e808100d2 0x136a037c6c900ed 0x3fc15b85a10f6a))) (q (q (w 0xebc31085f501ca 0x153459f80a9016a 0x1ca203bc4230432 0x1bac217874912da) (w 0x1e2c3cc806f00ee 0x1dcc03480810432 0x1b243d04069807a 0xca037c0330b0a)) (q (w 0x1e2c3cc806f00ee 0x16143d0858b0f26 0xce01e877300d2 0xf650684c51175) (w 0x183a034c57903e1 0x83c249406f81be 0x20627181fc80ef 0x1ab411a811b0511))))) (q (q (q (q (w 0x131426181cf1176 0x15043b480810abe 0xadc15280c881d7 0x2604337861f0193) (w 0x43e14584250bea 0x46e1528a9514fd 0xe5411582cd0b61 0x186c455887b0482)) (q (w 0xdc08d8aad056e 0x17c40878967034e 0x109410c815b0522 0x29c4075410f86ee) (w 0x43c3fe84510922 0x1ce42128a2907ca 0x1c743dd880d08e2 0xddc3ce87850526))) (q (q (w 0x134c58b410f8066 0xdcc03883408267 0x1c626182d5082e 0x1a74311866f0191) (w 0x4cc25a84ef0d3e 0xfc4148828b0abe 0x10945148adb07ca 0xddc08788070e72)) (q (w 0x8643ce87bb101a 0x3262a080330f0a 0x32450188050fe1 0x326019881b0f3a) (w 0x69c14880370235 0x188c2fb82b712ce 0x2087c15b0432 0x29644e788b7159a)))) (q (q (q (w 0x1094087865d0ce6 0x1eec40683770e72 0x27e4075400188e2 0x1ff4228849114e2) (w 0x1c7440d87850002 0x6019879d0172 0x17d441e866f03e9 0x2e621283770bda)) (q (w 0x2e4075c23f14e9 0x203400088070e72 0x2ec3c282190f76 0xcc3ce80c90156) (w 0x1e7406480b710ce 0x9c408b40018066 0xfc41f382910516 0x8641bb88a707ca))) (q (q (w 0x29e44ce89ac8173 0x14ac39c82a90846 0x2e43fe84510922 0x163c10c87bb101a) (w 0x2a2a05cc563087e 0x2e44038559011a 0x8643dd880d0846 0x1ce40318866811b)) (q (w 0x1e743c28001011a 0x16d432e408d8066 0xddc08c803b0752 0x8fc2118219101a) (w 0x1e740008785011a 0x23405b88670066 0x1b72000c0330f3a 0xf8c1c5403b955a)))))) (q (q (q (q (q (w 0x2474144808d813e 0x10e455a409f846a 0x9e11780268173 0x20ba05dc22f1349) (w 0xaf409b40c980ce 0x4661be8ac2822f 0x2b1209bc52715e1 0x53c594413b8576)) (q (w 0x5ae05b8b30829f 0xe420dac26d10dd 0xae431441f19432 0x84e15d8afa83eb) (w 0x2662110c4990ff5 0x129c099423f8576 0x9ae1be8ada8267 0x12ca15fc51112b5))) (q (q (w 0x8407542ff8572 0x3ae23386bc8043 0xbfa187c0e31489 0x125446142ff92b2) (w 0x6f415987668677 0x1f143d88a010ce2 0xace134889f1256 0x230c338897d14bd)) (q (w 0x24ac44f82b3091e 0xace11782690a3a 0x1fd41fa812f1451 0x1c841e883cb0e06) (w 0xddc3d887c3102a 0x25c3a9412f8566 0xf444d380d9039e 0x5cc461864914c2)))) (q (q (q (w 0x2864097848f08a2 0xe34124878d1296 0xacc11782690a3a 0x36419d878881b3) (w 0x1c0a06cc03304d2 0xf2c2ea40bd817a 0x233c085814e825f 0xf43d8410b969e)) (q (w 0x16144d480490216 0x8bc29082690472 0xcc1d2812f007b 0x1254241404981b2) (w 0x11241a2813a81b3 0x23bc33781eb0aaa 0x1b3436386cb0b9e 0x28ac500410b8846))) (q (q (w 0x133c5148a6107ca 0x252c085856d057e 0x36c06f89b3053e 0x9a41bb812b14de) (w 0x1d9a085c42308e2 0x238450086a311ee 0xf44134856310fa 0x247404b831e8257)) (q (w 0x23840e788d30a8a 0x139c52f8919029a 0x298439189a712de 0x42c095848f08a2) (w 0x9a411785210ac6 0x3642c587308217 0x42c433810b00c6 0x1cd2085c0330092))))) (q (q (q (q (w 0x36c2a5829f1516 0x4ae21185f114de 0x25f42e4852f0619 0x1a8c1f282c900ba) (w 0xe4c1ca86cf06ce 0x1a4c1ab8a8111c2 0x155c10c84d10c8e 0x1484134837710fa)) (q (w 0x1e0c1e88423045e 0x18c40b812b8256 0xcc085812b10ce 0x21f43be410b8092) (w 0x1f443748709079e 0x12401982390216 0x42e36884848093 0x20942c280bd0fe9))) (q (q (w 0x162c41240bd87a2 0x5a05ec049017a 0x19c5ac412b8f32 0xb8c43d86db072a) (w 0x70c362836706da 0x12ac40186bf157a 0x2ba409f842306ee 0x127c2118a6f01b6)) (q (w 0x18e03187310ac6 0x9b4031858b0a65 0x1bec09f4063893e 0x12403183d1025f) (w 0xbbc1864049817a 0x2f621a804e80c7 0x12437f86bb1035 0x20340118000829f)))) (q (q (q (w 0x134409d41c38092 0xa5c13842b389ae 0xfbc365856d051a 0xea4434865b07fe) (w 0x75427742bf86ee 0xe5416682b283ab 0x39c41e887b074e 0xafc30c861b01d2)) (q (w 0x1e1410c89ad056e 0xaa43dd880d06ee 0x1c7440680231036 0x70c0a787391026) (w 0x14ac08540e78092 0x201c41e84510922 0xadc26784d10c32 0x1f43c28219135a))) (q (q (w 0xaa41bb80e70ffa 0x1240e187391036 0x12440d8739086a 0x114c1f08ab080fb) (w 0x5cc0ef81970abe 0xac06082470f7a 0x99c4b189bd0492 0x8bc39c80e30dfe)) (q (w 0x1243b4838d074a 0x36c03e85410386 0x204c2f886fe8057 0xddc51483f50e3a) (w 0x12439c84250386 0x1242cb86fe81cf 0x221c3e28b4a81d3 0x3a413389a9048e)))))))) (q (q (q (q (q (q (q (w 0x8bc024876908aa 0x42e03e85870386 0x1abc12381731379 0x1ff407482670176) (w 0x8bc02487690216 0x50a05dc07d0386 0x221c0ef894b04ce 0x15f445d855d07ca)) (q (w 0x161c46d80bb0832 0x149c39c80e70fe2 0x15040e1876906ee 0x8c015804900fa) (w 0x1c2a015c049101a 0x186c36680499156 0xaa410c82b7021e 0x2154024407d82b6))) (q (q (w 0x2382024c6190c36 0x39e05180bb84d2 0xca074c0570691 0x184a019c02b01ce) (w 0xadc10482111242 0x2cfc31086cb13be 0x153437f80b70162 0x108c3c2880d0056)) (q (w 0x39e57a802a8163 0x206c058810b8002 0xf2058c0330fe2 0x41d2858501b2) (w 0xddc522403d8162 0xe341d283d28163 0x11fa01ec10b007a 0x42e228848f09c2)))) (q (q (q (w 0x50e39c80e311e1 0x157440285351036 0xddc37f8b53081e 0x39c019803d0056) (w 0x132441440e78002 0x38c21a82a9056e 0x161c40d86ff0e72 0xf407387850432)) (q (w 0x185c42540338066 0x28c4078032807b 0x2fa000c0010056 0xce12d81b3046a) (w 0x4aa05fc12f0001 0x401580bf016e 0x2c8c01540bf87a2 0x180a015c001017e))) (q (q (w 0x205fc215041e 0x6015880d0046 0x36c011c0b70205 0x39e1a1813a8057) (w 0x133c131829f0ad9 0x36c244848b0a2a 0x215448683a905c6 0x4ae211852b107a)) (q (w 0x1572097c9dd039d 0x8d40c6414f8a1a 0x64445d8a9d0a2a 0x70e1028ace831b) (w 0x29ea108c62f05d1 0x1e3c3bc867302b6 0xf9420a84450f96 0x2cb4071884e857f))))) (q (q (q (q (w 0x22ac418822c8593 0x8b42e386d2845b 0x24c2bc42e9881a 0x102c54b84e105da) (w 0x14ac2a083b10aba 0x8ac073409394ae 0x105c15f8943152e 0x43c783e50816)) (q (w 0x1b1413f40e78846 0x39a19dc22d0aba 0x108c19d82bf0a02 0x15438880930fae) (w 0x8644c1829300a6 0x1f4c3c7877902b6 0x39e00084710f96 0x40c40d80db0c0d))) (q (q (w 0x8b42ae85c70a82 0x1e74149871d082a 0x9d43c287fd16ae 0x39e29580e7078e) (w 0x1cb215fc84f0205 0x16143eb842300fa 0x1f3c3e9878f0ef2 0x39c00084710f96)) (q (w 0x197445583248677 0x2cb4071810f0b8e 0x20540ad8ab70e7a 0xc9623883a51002) (w 0x902024c049056d 0xd0611580df13d2 0xa444f784db0091 0x10121a4c15b0516)))) (q (q (q (w 0xc4418a892d0526 0x18c42d082bb057a 0x260c1a4805300aa 0x56c1a082190902) (w 0xaf621180010a9a 0x1242d082a70925 0x15402984230682 0x136c11386008623)) (q (w 0xdfc06f82be844f 0x16841458226857f 0x14c02a831102aa 0xc4621182bf0432) (w 0x173431088f50e65 0xa4411343158432 0xc4408443498516 0xaf43d787f9062a))) (q (q (w 0xaa43934315864a 0x16543c4801d0092 0xd4e41a8102864b 0x168201cc0e50072) (w 0x1e043ba8349064a 0x582192c5950f12 0x586280882d0d82 0x16840b082c90e4d)) (q (w 0xc9410782b50926 0x1e2415f87810eea 0xe61d285950072 0x181455583d9074d) (w 0x1dc1a441618c5e 0xf6407283a8856b 0xad40b0c60502c2 0x1114565844906d2)))))) (q (q (q (q (q (w 0x17142e7883d0ce6 0x1e242ca80390212 0xc543ba87810efe 0xe623883a50b0a) (w 0x249a18ac8ab14c5 0x17bc192c2b703da 0x168424983150c36 0x207c0298055096a)) (q (w 0xd262a083411306 0x1ff42c7815b0432 0xe440687bb0f0a 0xacc4444039887e) (w 0x108c15b89ad0c32 0x14c02a85990567 0x5821c8c7a10432 0x1114565822706d2))) (q (q (w 0x19cc13f8921111e 0x55c41e88550d32 0x260c2e285cb0b9e 0x1e6423883910212) (w 0x108c15f82190f16 0x1dcc3ca85850f42 0x39c19d80390f3a 0x186c25c83148073)) (q (w 0x10b421882b7062e 0x16842d182b509b6 0x8643f687ab0fea 0xf0c3e940e78522) (w 0x14c02a80e70796 0x40ad83411306 0xf2c3f440e78432 0xf2c3e441578ffa)))) (q (q (q (w 0xba219dc7d304ff 0xcec1e387f10b0e 0x55e000815701ce 0x1e143bc83c50ef9) (w 0x1e3c1e2879285d3 0xe417481570f3a 0xd2440d40398002 0x1ff415e815b0432)) (q (w 0x125440687bb0fa6 0x12543c241578002 0x1e720abc157057b 0x55e0ab82e9892a) (w 0x1ff43f8831301cd 0xba415e8157092a 0xdc0c440398072 0x9042748890806f))) (q (q (w 0x22ac18a8855089a 0x56c2f785ed0bee 0x259c01b81a681cf 0x16f430a85e501ce) (w 0xa4402482a70376 0x8640ad807d0516 0x16f42f280368093 0x1262118048806f)) (q (w 0x105402480790e05 0x1bc437d82930dc2 0xda024c4710002 0xadc145829103da) (w 0x17bc4b381a70432 0x103411680378c36 0x86402486f50b16 0x1bdc37d86f102b6))))) (q (q (q (q (w 0xe437f86eb0dd2 0x1c4201cc00108e2 0x42c282930126 0x2b041434049891e) (w 0x173c42a86730522 0x42415182a70b8a 0x1f62118311135a 0x1f3c10c80490fae)) (q (w 0x133c00083c70f46 0x86403e404994c2 0x1241e3833a80fb 0x1ab2024c0390002) (w 0x1514049c91d0702 0x7f424281cf05da 0x77c355852b0ed2 0x114416b846911d6))) (q (q (w 0x24c0e740e78922 0x206c2a0808114e2 0x77c07384cf00fa 0x1aac16b88eb08d2) (w 0x1eec40684510922 0x1f600087d30ed2 0x1f4049c3c30fe1 0xe402480010fa6)) (q (w 0x1261e387788073 0x217400080390f0a 0xe600088610002 0x40a03ecb5b0891) (w 0x109407184491042 0x55e2d188b681cf 0xada0c4c34f0275 0x8b626d807780ee)))) (q (q (q (w 0xa1e228849111d5 0x28fa15ec3590111 0x124a174c571086a 0x2b2c22484d902c2) (w 0x19cc31d88fb088a 0x173c41e88550256 0x108c06d81030b8a 0x9b446187d715d2)) (q (w 0x1f3c3e987c9092e 0x64400084710f46 0xc460328a0282c3 0x64413681b50221) (w 0x38c18887390223 0x2d5a0dac41501b6 0xf1c39c431180ca 0x40c2e78673150e))) (q (q (w 0x1ce20dac3e5036a 0x36c0718a8f04da 0x215442943138a22 0x206c08185c5107a) (w 0xc442a0831300ca 0x644295814f0aba 0xc461ee88b6829f 0x22120ddc1bb0559)) (q (w 0x126418681af05a6 0x1b74551815300ce 0xd9c1b682e30482 0x109452c883b10a2) (w 0x163c2a0855f0e72 0x17142e7883d0ce6 0x53c1e385b70206 0xe40b08191036a))))))) (q (q (q (q (q (q (w 0x101c20886ac829f 0xab603286d2836b 0xab436989450221 0xe40a7860d0b9a) (w 0x53c1e387f0829f 0x442e803902c2 0x5862c58064829f 0x21d429a85711035)) (q (w 0x43e9840d0aba 0x1ce459685c510aa 0x72c2e242ad82c2 0xaa421a8b2d0592) (w 0xab42c3881b0e72 0xe601c814f02c2 0x53e0ef81db035d 0x133c24588491311))) (q (q (w 0x13e44168567053e 0x20f429584230256 0xb0c35b412b90aa 0x70c57b41cb858e) (w 0xa3414b86008387 0x8b40db849283b7 0x2a72116c5a1036f 0x133c14f848d0a2a)) (q (w 0xeb431d882d05c6 0x14ac41e88550752 0x401c885e855b 0xb2620a855c8073) (w 0x144429a89fd1601 0x20f442a89eb0a1a 0x2b2439c43138a6a 0xcee0d385f50b9a)))) (q (q (q (w 0x29c05980530459 0x404987d28693 0x64418982c8869f 0x14ec0a143138846) (w 0x6dc1b4860506fa 0x18643338acb0892 0x20343dd871d0626 0xd3c01c80af0846)) (q (w 0x6dc5b081068287 0x2cc30c85c50692 0x38c1744313814e 0xc4c41e88550e72) (w 0x50c40687bb0f0a 0x50e00087d30072 0x29c05980e50459 0x158c1e1858e845b))) (q (q (w 0x43e941438286 0x16ec33941438286 0x14c0c442e980fe 0x62608383ad0c76) (w 0x14ca0a1c1430f39 0x50a088c4970222 0x2c4c0194359878e 0x24cc02886d70366)) (q (w 0x18642e28667020e 0x1f2409580db0846 0x9b40b081910222 0x147400083590ea2) (w 0x2a32019c143092e 0x58608385cb1302 0x173431083490432 0x1afc05380b30312))))) (q (q (q (q (w 0x108c1d682bb10aa 0x413f4189907a 0x24140aa819c8577 0x1684159861d09b6) (w 0x62407280ff045a 0xc4c24a812b02fe 0x2cc23882190576 0x1de43e787a3014e)) (q (w 0xe40a183590002 0x442e40338066 0xa5c146822681ff 0xcc07f412b8432) (w 0x195a07fc81b0067 0x1504164414383e6 0x1d60f6807482ab 0x132a0c4c0af0e39))) (q (q (w 0x1d841698a73029e 0x126420a85410746 0x53e20a83a30612 0x26ba0cec2d30745) (w 0xbcc16185751236 0x144c1c186b7090e 0x64424c814f0a2e 0x53e3b481550a46)) (q (w 0xa9424980530b41 0x188c2e782b7020e 0x4ec029816082ab 0x19cc41d8a5906d2) (w 0x1ce407181550cba 0xe940a787850432 0x29c05980a308e2 0xe40c487bb101a)))) (q (q (q (w 0x43e9834f01fe 0x10f209dc3c701ff 0x19ca0a7c319063a 0xf943e58a87021e) (w 0x9fc21f855d00d6 0x11c41d280650ef2 0x15043a887cf0a3a 0x2bc388872d0b0a)) (q (w 0x3fc01987d70072 0x1e74019c13b0002 0xcc000878f078e 0x1961be83a88073) (w 0x1bc41e380390dfd 0xe9a01cc0390002 0x1ae416856d0cfe 0x112a07fc3270589))) (q (q (w 0x82415b410f87f2 0x55616c8af28277 0x1c9a09dc2a70275 0xbac3024161950e) (w 0x155a095cacb0256 0x43a0c4c8d109f2 0x2a9c202410f86d6 0x8b60ca8ab88413)) (q (w 0x255a13fc0550945 0xb9442d42b380aa 0x1d3c22442bb89a6 0xeaa164c855107a) (w 0xb4e25185a306fe 0x22da16cca870e65 0xc26224844507d6 0x168a189c4d11581)))))) (q (q (q (q (q (w 0xc32193c0b3014e 0x7da1a4c49d05ae 0x21540c441f7893a 0xd3e10785e68313) (w 0x23aa1acc6050925 0xb9c1d64391893a 0xdfc51a43ad81ca 0xf3e10d86fc875f)) (q (w 0x39402982e7106d 0xf861af84e487a7 0xf8e40683bd0fbd 0x28341d884650f65) (w 0x12121d8c48312d6 0x12dc55043eb892a 0xd1c27e83a687df 0x1094396434786f6))) (q (q (w 0xfe625b84ee86f7 0x1e421ffc04d04c5 0x19da201c78f0002 0x454b44059062) (w 0x135c2b6440d93e2 0xbd454f440f884e 0x6c08142f589c2 0x15042c7401b820e)) (q (w 0x45a213c5610abe 0xe5c1c98035003e 0x130201ac1030212 0x240a1cbc6030d1a) (w 0x123c236442d86d6 0x10e604a80fa885f 0x10f613684971511 0x11360a681510911)))) (q (q (q (w 0x115e3aa852905e2 0x1a628d858500d1 0x25b222cc2a90e49 0x119e10c846189a2) (w 0x1d2c168c82b05a1 0xd3423b447f8ec6 0x18ac167434d88f2 0x4c00487bc8903)) (q (w 0x13dc3b2448d801e 0x41de8690894f 0x1982254c8eb0ea2 0x4c0048001078e) (w 0x260a255c48d001e 0x4c25444b18432 0x5440a5800f0012 0x25ac3a241518936))) (q (q (w 0x12a63b6814b052a 0x19c35444b3891a 0x4c103821d035e 0x5340a5800f0012) (w 0x123410c8741093e 0x125425584568297 0x54415541af891a 0x11fa0a8c48d037e)) (q (w 0x11dc23c836b007e 0x134427b8add09e6 0x1dc443b840f1096 0x12cc0d7869b02a2) (w 0x1a6430c88551192 0x4c0a582b70c3e 0x1dc20a5c00f0012 0x52c14f806908b2))))) (q (q (q (q (w 0x12340e284b3035e 0x1a41e2875880d3 0x41dd86908297 0x4c254814b0ea2) (w 0x1a43ac800f0012 0x3c00980090f7a 0x3e1de87bc8013 0x2882034c2950cc9)) (q (w 0x8bc558414b939e 0x2a405a85a082a3 0x121410084e6835f 0x14c25641bf8912) (w 0x68c11582290416 0x68e0ad8ae5124e 0x19320e2c49b1201 0x8061c9864b094e))) (q (q (w 0x1ef2034c40d00d1 0xc8c0078069078e 0x1a6004831f0636 0x18f41e380170cc1) (w 0xc7c191800f13e2 0x1ef403480090636 0x12542b78a56802f 0x192c330420b87d6)) (q (w 0xddc33042ab878e 0x253405183c70556 0x82c34d8a6b02a6 0x1ae433c87c503fe) (w 0x8bc28c8535127e 0x190c25b852104d2 0xb0416386ad038a 0x3c4f882c50586)))) (q (q (q (w 0x2418d831f0646 0x153400b80690d4e 0xfcc1e58ade802f 0xc7c19183c70cc2) (w 0x1ef400b80090636 0x10341e386ac802f 0xc8c00780170cca 0x5e004831b063e)) (q (w 0x1a6227810d03c9 0xd02086c00b002d 0x1f5a0e2c0a702b6 0x82e40d81e5878e) (w 0x112a155c5f3034d 0x17418642c587ee 0x1144217431b85e6 0xd0653f82b68647))) (q (q (w 0x100a058c0e30161 0xeee3cf83c7077a 0x17ec503853b11a1 0x260a1e2c62d0c4a) (w 0x23720aec15d016a 0xfcc0dc43eb8552 0x23b41b68a1a8373 0x52e301814a8807)) (q (w 0x21541e2c3c50699 0x5c41c8440d9192 0x6360eb818c82e3 0x134446488550a61) (w 0x10be2158448881f 0xece28b82570765 0x14b411b80f704bd 0xe0c06283a288af))))))))) (q (q (q (q (q (q (q (q (w 0xfcc05840c585ae 0xe8e20286948163 0x226a202c89509d9 0xa94588434b8696) (w 0x139a22cc28f056e 0xe8c277447f840a 0x13c43f86108747 0xd161a28346809f)) (q (w 0x2612164c4230591 0x24da1a3c0dd01c2 0x1e6a06ec0dd01c2 0x12361ca83930662) (w 0x129e29582f3128d 0x12a60b9896b1031 0x94c45d847f090d 0x8bc295809f0492))) (q (q (w 0x92412a85a48957 0x8141314255845e 0x7f6295819503fa 0x1144358835f0955) (w 0xe0c28781c10026 0x922102c097070e 0x27a129c22f04a6 0xe1c1c1850f08a2)) (q (w 0x94c10284868957 0x114429580970956 0x14642a48b50840b 0x14ac228822f040a) (w 0x94e0e081c70026 0x2544d9824504c9 0x1514141825304aa 0x7041028519050a)))) (q (q (q (w 0x70611784510a56 0x12a2102c29b0e21 0x9344b580c30302 0x6540e781730e46) (w 0x704009822f08a2 0x14642bb847e84a7 0x8bc04a809704c6 0x94c24386b106be)) (q (w 0x93204bc52b08a2 0x150c00a425582e6 0xbf448042658d56 0x146413281ff063a) (w 0x73c04081fd013a 0x121c1af809704aa 0x4c0e082530d62 0x4e11784510a56))) (q (q (w 0x12c17b81fd09cd 0x14ac0cb86b1090e 0x1a4204bc451045e 0x4c04b86610002) (w 0xb0a04bc4510d16 0x5340cb81c18d16 0x11442958487090a 0x2345a2414d8026)) (q (w 0x2ac42a084e31176 0x8bc2288723012e 0x129c4f1408d829a 0xc74266890108d6) (w 0x14ac2a485190716 0x234009822f08a2 0xb425382c0812f 0x11440b9825508da))))) (q (q (q (q (w 0x1ac20ffc013045e 0x534228819712de 0xb0c18f81be829b 0x4c228852b029a) (w 0x133204bc1ff012e 0x5dc236846b05ba 0x7fc0468451012e 0x1ac402581c0811b)) (q (w 0x1144046819503fa 0x2360048013045e 0x25e23682df0581 0x12140cb82c302ee) (w 0x240098451090e 0x5a0a6c52b011a 0x11b204bc09702ee 0x14640b98255073a))) (q (q (w 0x98c4b785771176 0x65c358804b03fa 0x4c1178451012e 0x534295808d0012) (w 0x14ac17c8946811b 0xb44f1824c829b 0x5dc007402d8582 0x14ac226802d08da)) (q (w 0x2340a68013045e 0x4e04682f108a2 0x15a2016c385125d 0x34400b408d9182) (w 0x437940c38186 0x43bd414d8de2 0x124400941bf8ef2 0x1f4c00087e28027)))) (q (q (q (w 0xacc32f89368383 0x7fe2c283b083fb 0x3a2129c4a5072d 0xcb43a140e9842e) (w 0x57602a815c842f 0x95621a88e30b01 0x99638080b70f3d 0x129c161809b1539)) (q (w 0x2a8c4e981910386 0x22ea04dc00908a2 0x43e541c38012 0x134443842838fb6) (w 0x14dc49f42858846 0x124416d846c8583 0x114424888808587 0x1edc4ae42dd8a52))) (q (q (w 0x4fe408813e85bf 0x171c0a9887b12e5 0x99217bc1091306 0x22c217cc0a30176) (w 0x17dc01043858ba6 0x19cc164438b8cfa 0x20621cbc5c50b9e 0x2ac1c5439d8796)) (q (w 0x56c1bb8385164a 0xe2e0558020870b 0xbfe2d1826b05fd 0x193c1c983e706b1) (w 0xbfc11582410c1a 0x249c40e81830716 0xddc2f786550d2a 0xe1416682cb02b6)))))) (q (q (q (q (q (w 0x4cc58d41838432 0xe4c1148b0f07ce 0x12ec43d88ab15ca 0xbfe0ad883114d6) (w 0xd6615d88791039 0x19bc4148a8702d5 0x842f685f5107a 0x2ac1c7893715da)) (q (w 0xb2c1bb818305fe 0x8610c8385059a 0x840c282e70b55 0x1ffc24a8809089e) (w 0x1fcc40c87bf1022 0x126c3c38219073a 0x16a451440ab9032 0x238438080a30196))) (q (q (w 0xeec134837701c6 0xe743f984251032 0x60e1e8870082d7 0x19744ae85cf0f6e) (w 0x290441483e707e2 0xd6439d842502d6 0x1efc408849b0ffe 0x1e1c1ce87f306ee)) (q (w 0x2022055c8190156 0x2ae40c80ab092a 0x1c7c469889f0cc9 0x28a41b383f50636) (w 0x100c36f837701ce 0xf44380878701c6 0x206405583bb04d2 0x5ae1ce87f3084a)))) (q (q (q (w 0x2cb40b588270b8d 0xf44380837705f2 0x1eda0b5c73b1032 0xfc432e895d0b9e) (w 0xc3c414847d07ce 0x202439d842501c6 0x20441e8870102d6 0x1fcc40c83770f7e)) (q (w 0x20620b5c787073a 0x14c4c142cb87a2 0x8610c815b0042 0x39417cc053108d) (w 0x207458442ff830a 0x21ec41e8673072a 0x5642e385c50b9e 0x9ac1bb84b10212))) (q (q (w 0xd663b7875a8637 0x20f43348023103a 0x1944323887b0b9e 0x11f40fa438586ee) (w 0xe4c24683f101be 0xc6c02a8385072a 0x994135802105fe 0x204440482cb0e02)) (q (w 0xe743f983770f7e 0x1e1c0b582390432 0xda4073873a8043 0x5ac05b839d0fe6) (w 0xc5c0e285a284cb 0xccc3d441c583ea 0x2dc13581c507e2 0x19a41ac8022838b))))) (q (q (q (q (w 0xe54328887b0b9e 0x14c02a8265038a 0x8641bb87bf1022 0x1fcc05b826b0f0e) (w 0xbda0e2c16b073a 0x12c40ad87ff08a2 0x8641bb80b7038a 0x843c3816b0156)) (q (w 0x8609f88190306 0x2ae16a8b3308d1 0x168c09fcaed0611 0x237a0b5c003126e) (w 0x9fc0844183845e 0x22dc16241c58206 0x1074210841b062e 0x9ae2fc87a484cb))) (q (q (w 0x29fa13fc7b70681 0x2c439442c58f6e 0x98613083ce8597 0xb2217bc8bf0275) (w 0xb2630c86210cde 0xbfe20d837d1259 0x1baa007c0f7001d 0x1e4c1dd83d10596)) (q (w 0xef43c8885d0796 0x152448e42cb8f3a 0x15042c8431b839e 0xebc00d823e8667) (w 0xd06212883b01c6 0x93a0f0c1e11345 0x1f521acc9a10742 0x10ec4eb438587ea)))) (q (q (q (w 0x5a60b488d08717 0x1f521c7c6ef0595 0x28921cec7e50042 0x278427d84f915ca) (w 0x2b2c4e887b712ba 0x40c07089cf0856 0xec61158b048743 0x1c42007c0f9001d)) (q (w 0x8221ddc3f307f6 0xa54165441d9596 0x11361e886f08877 0xe262a3838911d1) (w 0xc6c0bc809d15dd 0x297419184c71176 0x2041c4801505aa 0x4c24784510216))) (q (q (w 0xa541ce4081846e 0xef400982cb078e 0x1c140a384f0813b 0x1cba085c21906da) (w 0x188c2e782b7058a 0x1e9c27882910d3e 0x1edc39741478432 0x259211bc7a70b9e)) (q (w 0x140408b896900a6 0x257411b8651072a 0x51c1b5836903ea 0x64176800b07aa) (w 0x133c3e380b70f4e 0x1514157809e8033 0x6541b881cf09ce 0x1b6400c8489061a))))))) (q (q (q (q (q (q (w 0x5343e380b70216 0xa425a83bd037e 0xb0c52e815302ea 0x133c22a851d05b6) (w 0x1aac01c80090122 0xb2c228809d091e 0x8644ff40198026 0xe426781bf0fce)) (q (w 0x5c04083bd0026 0x27400480910032 0x66228848f094e 0x9b407888c30135) (w 0xf8c04e848f0032 0xf4404e80130072 0xf2c3ec4019878e 0x2741e880390103))) (q (q (w 0x6600c8013077a 0xc0c0fd818d0879 0x1adc243822106be 0x9b424b80090a3a) (w 0x23dc5a140918322 0xb84064409b8a2a 0xc6404d82251236 0x269c5a1857509ce)) (q (w 0x7c40be409b8a2a 0xb1c04a88f7013b 0x26c57381ad09be 0xf1c0c889a70aea) (w 0x44429983d10a3a 0x24428a8b43077a 0x27204dc26d092e 0x6cc04a81d703f2)))) (q (q (q (w 0xc0c48d81cb087a 0x2d0c04d88b905e6 0xef408880910a2a 0x9b424b800907a2) (w 0x6da048c0190322 0x1a5c1e74095940a 0xebc0fe409b8436 0x14e420d8842813b)) (q (w 0x32614c8602813f 0x40c414829b0005 0xebc33985cf0036 0x3c62228667107a) (w 0x1bcc14a80390e01 0x44614a87868217 0x244374877b0066 0x45e13482cb04de))) (q (q (w 0xcc0a3c3c70739 0x23e4165829502eb 0x9a416580b704de 0x6362d1826482fb) (w 0x1efa0d6c2950ffd 0xb2c3d382950066 0x9bc0ba82ca836f 0x714132417584d2)) (q (w 0xb2c14a81748397 0xe84167417584d2 0x283422f80ed0fce 0x12d425c84ff0456) (w 0x22ac418831515ca 0xf8c30c861b10aa 0x2604452896683af 0x3b411582410c16))))) (q (q (q (q (w 0x40c0eb82b7068e 0xa543f283e30432 0x14c02a82910516 0x8ac03a40ed8962) (w 0x188457281a3056e 0x172c2e688ab1302 0x14c02a82190b8e 0x260430d832480eb)) (q (w 0x8ac120860b1156 0xa2c10c89790b3e 0xd1c0e441a38522 0x188c2d682b715ca) (w 0x68c31380ed0ce6 0x15402980750206 0xa441f182190962 0x5d456887db00eb))) (q (q (w 0x6423881b702fa 0x9a4165826f0122 0xb2c137810b022e 0x56c01b40ed84d2) (w 0xef407640378432 0x42e08a82ca81db 0x6b208bc03f0235 0x1f6c1e387cb0002)) (q (w 0x5d61e880388237 0xf1c11c8295073a 0x2dc03a417d877a 0x56c23883d10de6) (w 0x1f1c3d380190236 0x1d60be83bd078e 0x1d408881750ef5 0x1d61de80910472)))) (q (q (q (w 0x6fc3bc83ef0f0d 0x1dfc2ca8789078e 0x1ba405887268223 0x4443d887870092) (w 0x1bca024c3d10ef6 0x362088c11507a2 0x27ca06cc14d0b1a 0x136c11382b70a7a)) (q (w 0x260c02a80530b42 0x28044b581d102a6 0x108c47080a3057e 0x1f3c3d187d70432) (w 0x1254241858d0002 0xf1c08883d101b2 0x122a06cc2cb0092 0x65c3b382f30aea))) (q (q (w 0x120c10282490186 0x80208ac22f092a 0x25ac12481530146 0xfcc1bb84b7045e) (w 0x21ec33482d88237 0x46c50883f30ebe 0xf1c08a411b8042 0x1ec40a387b10236)) (q (w 0xb2c02480d90222 0x6407683bd00ea 0x1d9a00cc3cb0122 0x1a940518987053e) (w 0x1cc4469824901c6 0x1bd414d8715113e 0x8bc3be821907a2 0xf1c3e440498fb2)))))) (q (q (q (q (q (w 0x3663f9800100eb 0x10ec1de87d90092 0x3b61de87d88093 0x1d402487f30002) (w 0x12600c83cb0122 0xa543f9803901d9 0x12413782690596 0x2a5a00cc3cb0032)) (q (w 0x232a024c40b082e 0x8203ac71101a2 0x226a048c001052a 0x1d7c01041118656) (w 0x31c12641158002 0x106c032411b8466 0x51e148827080cb 0x1eb20bac29b0dc1))) (q (q (w 0x1054389417d92fe 0x2e00580fe832f 0x1c6207fcb1f0f0d 0x1ca0d1c8110536) (w 0x1ce044808503b2 0x5600a80110219 0x1dea005c0110015 0xef43e34011877a)) (q (w 0x27dc222410d878e 0x102c20b8014835b 0x101c2088014836f 0x1c144108756837f) (w 0x75e13982ca8393 0x4ca0ecc03f069d 0x7c627784f5065a 0x2164359836b0819)))) (q (q (q (w 0x113c26884b7127e 0x10141e241f58a6e 0x48c0fa83f70882 0x12dc29b844f095e) (w 0x14dc1f982848247 0x48e268812283eb 0x85425d815f0799 0x2a1418881ac82bf)) (q (w 0x177409c82790c06 0x25b4366820f042a 0x1344154842b1496 0x48c42b82c0835b) (w 0x7ee27c88708247 0xb2a10dc78d0595 0x3fc14a80d581aa 0xe9400840ff8a9a))) (q (q (w 0x89612482ca8443 0x1e1c16580ff0175 0x254207fc787052a 0x58205dc7870176) (w 0xfcc08a887b0cd2 0x32c16541158ef6 0x2ec05181148197 0x1e1c11080ff0ef2)) (q (w 0x3fe11782ca8177 0x3c208ac2330595 0x3c621285af05ce 0xb2a0b0c1670595) (w 0x92c1654167848e 0x89e41182ca8443 0xb2a115c2690595 0x93416540cf819e))))) (q (q (q (q (w 0x8ce12782ca845f 0xb2a068c0d10595 0x31c16540c18182 0x33606682ca818f) (w 0xb2a06bc0d70595 0x5b41654237848a 0x6a60d482ca82db 0xb2a122c2670595)) (q (w 0x8c416542438486 0x5be0b782ca8463 0xb2a0b9c1730595 0x8e413a417782ee) (w 0x5e611c8178848f 0xb2a124c8e10595 0x25ac165424b9296 0x93e49582ca849b))) (q (q (w 0xb2a132c4830595 0x26f416542679336 0x9c64d582ca84d3 0xb2a139c9a10595) (w 0x28c416542758aca 0xa1650f82ca84f3 0xb2a157c7670595 0x28416542c191fe)) (q (w 0xb0e48582ca8143 0xb2a163cab30595 0x288c16540eb81d6 0x9e01382ca859f) (w 0xb2a16acaeb0595 0x258c16542d991fa 0x5160a282ca85b7 0xb2a170c89f0595)))) (q (q (q (w 0x1a2c16542ed901e 0xce11c80328607 0xb2a0fbc1f70595 0x8e401c41ff83fe) (w 0x8e645082ca8073 0xb2a0a8c1510595 0x30c1654097812e 0x4e00982ca8187)) (q (w 0xb2a0c1c1830595 0x46c165431186b2 0x5560aa82ca8237 0xb2a03ac0750595) (w 0x14044b4417d82fa 0xb2e00f801d072a 0xc6e3e980190f99 0xc8e22784d10699))) (q (q (w 0xc9620484130029 0x15fa1a6c6230129 0xcce29185830666 0xd3e18d80010fb9) (w 0x154c49e827d1135 0x32213ec4b7107e 0xcdc35640c9851e 0x914113433787be)) (q (w 0x20f44a7809c86b3 0x27d204ec6190c3a 0x215433982eb1596 0xa5c2e285cf072e) (w 0x29415f43898276 0x157c0a18602857f 0x86418482b7051a 0x150414b844507ca)))))))) (q (q (q (q (q (q (w 0x19cc40d8a171032 0x172c2e783890d32 0x1eec406809d03fa 0x4010409d857e) (w 0xa4c0cb87e48043 0x283c3f34143852a 0x12740b7846e832f 0x1cbc1f587e68713)) (q (w 0xe5e1f98122872b 0x2e1c183810015 0x18e18f805f00c5 0xc34021804104c5) (w 0xc7c02583fe863f 0x9c06387bc863f 0x2a1c39c40278586 0xe8645d857a8587))) (q (q (w 0x18ea1e2cb570fc5 0x97a1efc83d10aa 0x10402f8043048e 0x10e20a87968083) (w 0x2b1c06980410f79 0xf2416b8043018a 0x2402020c5150a0e 0x27140628413082a)) (q (w 0xa40ef81790336 0x10418588eb08d2 0x118c13a404185ae 0x11bc0a9833a8087) (w 0x6a43c282190086 0x104c20a89010087 0x1bfc16b80c5022a 0xed43f180510792)))) (q (q (q (w 0x34e185804101aa 0x105448085150085 0xf2437f82d70826 0x3541da87e300a2) (w 0x1b72021c30b0082 0x54c25a89c50eba 0x23ac234830300ba 0x34c0218ac7012e)) (q (w 0x241e1830b0fe2 0x3541e486ff05ae 0x10e50180418082 0x9e3c2805f004d) (w 0x49c09282e90ead 0x16e403f40d386da 0x4240e485cb0252 0x1fe10c836d01a6))) (q (q (w 0x394337810f02d5 0x69c15580ad0bea 0xe3408d81530962 0x86437f880d0f76) (w 0x1743de80ad8116 0x9c03f86dd00c2 0x1bfc020871d00a2 0x206a013c0430792)) (q (w 0x9c2df40418e9a 0x10e14d8818804f 0x1c72013c0270125 0x163c06a855d0086) (w 0x233428285270ec2 0x12c02680ff1126 0xf0c004800d000a 0xe0c1808096801b))))) (q (q (q (q (w 0x3416782c7158e 0x892006c2d70012 0x10a026c5170736 0x10e1258465084e) (w 0x10a03fc10f027d 0x1d8406a871d0786 0x67c146806e8087 0x173c2fb82970206)) (q (w 0x12c427a80550d3e 0xc442138153096a 0x1eec10c829b1032 0x35438e80a3101a) (w 0x7dc19c88d880df 0x201a069c2d70712 0x34c3c2806f0026 0x1d84021830d06ce))) (q (q (w 0xf2437f82d7009a 0xed43f183c3004e 0xe7c124400d801a 0xe7c117400d801a) (w 0x5bc1c885150087 0xdc404d86dc809b 0x1be177830d06ce 0xdc436e80570159)) (q (w 0xf2437f804d0f0a 0x55a04dc3c30fe2 0x2b44b0805300aa 0x1d7436e8087040e) (w 0xc34171836105fe 0x1bc04b808b0136 0x10543f1871d03c2 0x118c26683b5036a)))) (q (q (q (w 0x10c0a9817702e6 0x1bfc3dd82d70012 0xf94013880d0792 0x1343c283c30fe2) (w 0x23aa021c33d096a 0x163a037c5150486 0x22e1ae835f026e 0xdc422582610db9)) (q (w 0x156c045830d06ce 0x22e3f883e5036a 0xcdc2c88a2d0081 0x21541e786dd06e2) (w 0x112c33986670bee 0x1fc440383e506ce 0xc940c040419032 0x206c23087388137))) (q (q (w 0x86404d82ef05f6 0x2064020830d0b22 0x201c1da87e30116 0x1434228815302e6) (w 0x10c234846f0a0e 0x1bfc16b800900de 0x1fc400680270792 0x10602687850786)) (q (w 0x1eec39c80e301e1 0x201c40c83e50fe2 0x1f8c1e183c90dfe 0x10e0208491076a) (w 0xa5c2fb8ad30bf9 0x111404e8673051a 0x105438e821916ba 0x54c1da87e30086)))))) (q (q (q (q (q (w 0xf9440683c90dfe 0x1343c283c30fe2 0x9d40208491100e 0x4640dd4041873e) (w 0x13bc4dc84d50266 0x20641468427096a 0xa6c15b8297021e 0x20f434c86210ce6)) (q (w 0x17142e585cd0b9e 0x86421f880d0f76 0x5941468b148087 0x13610c85f5052e) (w 0x178c026866f00fd 0x71406f81fd0b42 0x1e1402182b30206 0xa1c01888070106))) (q (q (w 0x31c11b871d0f7a 0x115405180d501ae 0x1bfc006880d0f76 0x1041da87e30792) (w 0x20645368458801b 0xc7c23287390abe 0x1124565829f06ce 0x20f43118667056e)) (q (w 0x11f45ab83a90cba 0x143c40687bb05ae 0x201c28483750432 0x1ef43c283b50fc6) (w 0xe0c28b822f02ee 0x16dc020800d0ec2 0xf2437f83b50fc6 0x2ac1ad800a8087)))) (q (q (q (w 0x25c1798af9061a 0x142416b80090922 0x5bc1c8404d8706 0x1d84563804d0086) (w 0x10401382d7001a 0x197c193400d8126 0x4641a04041838a 0x1363cb800c8087)) (q (w 0x20f4464888b074d 0x1be21084d305ca 0x1734337801b0319 0x12f44aa830e80ff) (w 0x1094565884107ee 0x25e1e485d68117 0xb8c339873f0691 0x25c00d83530b9e))) (q (q (w 0x1bfc00680b3004e 0x12c204dc0930792 0x26c3c2805502b2 0xf2437f800d0166) (w 0x26e2df809316ae 0x40c2e786730585 0xf9420a871d015e 0x24c02683b50fc6)) (q (w 0x2ae1e486ff001a 0x2b2c3658ac10411 0xea452086670cb6 0x11f421184d107be) (w 0x12740b88062815b 0x1302031c2d70012 0x86434684ef0522 0x5403187850082))))) (q (q (q (w 0x112436e836700e2 0x1eec22a8acb1266 0xed43f180930a9a 0xf2437f804d001a) (w 0x10634986670b8a 0x177426789530271 0x150432e85090082 0x1d8456383d507ba)) (q (w 0x28c10b881b0086 0x29640d6847d1596 0x38c2128b2d150e 0x48420a80c50e72) (w 0x20343dd82d7071a 0xcc40380930a9a 0x17141da87e3009a 0xf2437f800d0cce))) (w 0x20c00d1406 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,207993875794555023565875363844),(4,163),(5,117112150016204),(6,136354811519028),(7,14429642884),(8,136900472651816),(9,15504023604),(10,14631420108),(11,9798992004),(12,2040039),(13,153933305790469),(16,8322211925),(17,1261054628464893974),(19,136354811519113),(21,1261090914496323609),(22,9335160511064878801074),(23,1616862093603823717),(25,9335092916379678318617),(26,6896712543703496560642099014475796),(27,15348168506968719663145),(28,1139537709519003701),(29,1116971878935412798),(30,115465624213971494951698470),(32,1855619401288237269),(35,13825794191),(36,9335047913376740253780),(38,138555109974229),(39,4685936921015491280927),(45,19948751844240868136501252),(50,1540284404982276118),(52,1612464595372122159),(53,63477573991950504935607605853692813374),(55,1860043277463117903),(56,1139536613564719249),(57,515044717463179285298995593348),(58,7822090597270244720668),(59,1819630178432172085),(60,140204713124060),(62,495449291633590320),(63,71282386837639178132926640196285513734),(64,136903559741526),(65,12416524340),(69,4612122915425166286873),(70,572024230267830320),(71,10551960982613777358867),(72,5839167541),(73,16644743264),(74,792320012448562785433919438901),(75,136353736744983),(77,136354811518981),(78,982999348172499781774869766169),(79,4612172460519632625751),(80,968358592548855860),(85,1117018616502067222),(86,172884047579961868590255400330846506549270),(88,4612122915425703157785),(92,1148538315932745878),(93,1135044006570106920),(94,1720444883556818975),(95,224857241894961),(96,84122639949876),(97,86321663098932),(99,117107988783156),(100,224858517356590),(101,86321931657268),(102,84122639835188),(103,117108257234996),(104,86321663090740),(106,117108525670452),(107,117107988668468),(108,1121519460839850071),(110,14647012049144898576388),(115,3579060207449779937300),(116,279245718563242001),(117,1153060607123234868),(118,136904230830166),(127,1466420),(128,138555176222816),(133,8412152194057900466201),(134,16710811732),(136,4237604392511168465614293986215336967884095532),(139,32040297675368920990933023),(140,1540281106178498585),(145,2576175536713918192893777844813890),(149,7139722649295479787338479968788509),(151,9445872497402972569762),(152,117656267702335),(153,33551491928950896100589612),(154,6896281739058667973788143892611076),(155,9408965508355497230498),(157,175930383654953),(161,995413179687944245),(162,15369314356),(163,314470321581096005162735452213),(164,32038858743756181790359570),(165,58488181990142461536291120857374621727),(166,1139528367697231896),(167,123160269340877),(168,1148557008368713780),(170,990909030103818292),(174,3726625135248686653445),(175,495452590638014509),(176,95119098552372),(177,10773132750418941878276),(178,10773348927599370608644),(179,101167016476724),(180,14094924830806597419078),(182,92919806599220),(185,125905692565556),(186,85772108537880),(187,125905155432500),(189,1026915284316102788),(190,1032497608812508673511202136116),(192,16644276349),(193,968375086095712308),(195,1324083581899038726),(196,15237839337041427152983),(203,9371909816396068601904),(204,1035923583082487942),(206,990909030104408212),(209,16912711787),(215,14942245541958624911366),(219,139103053660317),(220,4612122919274128515092),(221,38085074311363110877102110),(223,139103053717710),(224,139104865665236),(225,17114325164),(229,58491711198742370810111272034475646996),(230,13134536697925339521029),(231,102266259734690),(234,202317521879085),(235,136901614182452),(236,32039153918681859261530151),(237,222108462727197),(238,9445881522749001547966),(242,139654687866964),(244,10551960975468025602070),(245,1261054627659587589),(248,7464194160325571712986632149139500),(250,4686036001307006525525),(253,4685968444013859799123),(254,983009019209995691254937231378),(255,140204713123892),(256,309517654545131344502293037076),(258,116558702551124),(260,2515281262251981731506388558430236),(261,17046683732),(262,175925014814737),(264,1824013929413140486),(265,32040297760945562395926534),(267,2515281262251981731508037960089628),(269,101167016222772),(272,828760198978109492),(273,97318457409577),(274,101167016345652),(275,1107989974287040564),(277,16711622708),(278,1148545463832068271),(279,97867541938228),(280,12550823988),(281,101166076821556),(284,117110337593396),(287,262474421489161483201370275844),(290,12416393268),(291,1116994423688986677),(292,12349243444),(293,12349374516),(294,16711450676),(295,101165606936628),(297,37480722248663321169739820),(298,38388006850642804671242262),(300,104465954029718),(302,495455339148984400),(306,140754200363060),(307,101164264759348),(308,9408668234492180348980),(309,262470492258846274375257702404),(312,1107986675148177460),(313,124806919127092),(316,959367887646335028),(317,136353871487108),(318,69288544843963013175657633678134460460),(319,53174799168554637821224831493932834841),(321,1139536064413335652),(322,959348643239198748),(334,202317387915312),(341,1771072098453726347272),(342,1022608294704956338390071697430),(343,136901949448244),(346,1819524075560353845),(349,1612345298226176079),(350,67405252188283597323616392),(351,423386195674996755),(352,125906430828596),(354,5679337158002905140103077129609241),(356,1445725305884565583),(357,841892317138354110433968857093),(360,262470492332633250670230126598),(361,1012738318503066872746860396548),(362,1107981725869457460),(364,76473819184907197804101684),(365,1148509174713466932),(366,127008962699430),(367,46525130010744942251767831227258888217),(368,101165607051316),(373,1585336894333083677),(374,10268868660),(378,9408884439714182652111),(379,210564999929897),(380,1771072099553237975047),(388,123323420585954960468361245),(393,1720444883556851799),(394,15385071001762416369684),(395,15053020595190753755202),(397,14227914836),(399,74357498132406382861107335),(400,262472608100405034161413668908),(401,108210888704659154067439694),(405,14021056788617746849869),(409,77078171657476889766510782),(415,15906668685),(418,13209409044479287631951),(419,262463237929012188375112933380),(420,8449568166842102784136),(421,2150158271677700482952799449350159),(422,1072094461327058727561121513525),(423,1139537163924963430),(425,3468379737509561810964),(426,1720444885033271343),(427,60479649857553),(428,1107989972206665780),(433,77380661434359820748185790),(439,262472305868950137102397882384),(444,16644759636),(445,954816453692547156),(450,9298113844446847803421),(453,1148554259388358860),(455,138001058529332),(458,9371909828491099160624),(459,2576175536713918192893777442152514),(462,138552828133500),(464,77380661420849021798678690),(465,4058770141607484751920),(470,12618036868861837647879),(471,1540282755445891091),(472,15385134050510213914643),(473,9076798001593164652711),(477,954848891298914397),(482,136353803935839),(486,4058770141607484588068),(489,3800452665380647936007),(495,15237582622516214161430),(496,131407076188334),(497,876630),(508,1657393389731881008),(513,3579091711206292111377),(519,1860056472005165118),(526,479138177808791629520348145696749822427164),(527,1585320401323122719),(531,1139547061006106844),(534,1657385142790660173),(535,1585336894332993567),(540,963853893275656326),(545,4686035998007800537108),(547,1661881595122647120),(550,136903425425432),(553,15436906723),(555,118209849376915),(556,6490680590218210865775342847918111),(557,4058770140507771895876),(563,572013784034779167),(574,463924093772226582),(576,1837514832556367876),(585,222108462784558),(593,15089828501747556081668),(607,14021128846212858519629),(613,130307430383788),(622,7748194942240954539450896461873196),(641,1927607717301207090),(671,202317388062737),(681,1711436585126027349),(700,9445881522749001294014),(708,15385147574503235821645),(713,3579091736498750930966),(717,1126035161941188755),(718,37782510914158511343714324),(719,1751958533056086060),(721,1842008532686258180),(726,3547445),(727,3579091739247999762454),(729,3252489),(731,136345280520215),(736,136900472733736),(742,3514649),(743,3547417),(744,4686022493256701829161),(748,3383583),(749,12581165902558564524052),(750,3547423),(752,3252517),(755,32038674249289998237229062),(757,1076464776895651990),(763,3547433),(766,1783483730447679532),(768,1819512527466643500),(770,14942340130748496445506),(772,15384967400829044949012),(775,2150190453584585897409895756611588),(776,1612358492500041798),(777,37480611379034499618013212),(785,3547457),(791,3318087),(794,1878068121400131634),(800,4686036001307274756144),(802,3099395315889445421062),(813,3514711),(815,1261055727171215367),(823,3514721),(832,3449191),(833,3481959),(835,1860056472005361702),(844,3481969),(853,1139538264443338957),(855,136349710737540),(865,136347965448279),(882,140754200363192),(886,548888),(899,9408668237791386419350),(903,122407650373614628820762655),(931,4685936921015491215398),(944,1031445275242807444),(951,193520556744781),(955,193520556802125),(961,136904633532440),(971,16913465397),(988,16710352920),(1015,6789203551128319410278),(1035,16710893598),(1038,12618036870511105556559),(1040,2892057),(1042,17181909161),(1048,3416421),(1049,186922681524277),(1052,3579060201952221798408),(1053,12618009843414641926169),(1054,3383639),(1055,3416445),(1058,4612235513113774637133),(1059,1771072099553237975048),(1062,1265563178176782358),(1066,3383679),(1071,688152),(1074,1253472),(1083,1720444883154198590),(1085,3416405),(1099,9408965512753543889007),(1100,226505905651792),(1101,262470492037476332793191841836),(1105,1148522370933604502),(1108,21476401200),(1109,3416373),(1110,1616862093402497118),(1113,1253462),(1115,15053020599039849799746),(1117,140200551743650),(1118,15237506057473788264470),(1121,1148557009912398008),(1124,3383655),(1127,140200081907862),(1128,1720444884832018526),(1130,140204712927445),(1131,4686036005155095838768),(1134,572025879065509936),(1138,136901613223960),(1142,1261030437330010129),(1143,3449175),(1146,175930383663135),(1147,17047216301),(1148,136903559659604),(1154,3449129),(1155,1661854653530554404),(1156,572025877991653407),(1161,13134545706772720951337),(1162,4686022487209388245054),(1165,117657945956485),(1169,4686035998007800537158),(1170,136347965464671),(1177,193520556818449),(1179,1787965337157812228),(1181,954810955395702807),(1184,1603350193733673028),(1188,27808430166937916458303496),(1191,3449113),(1198,14610298737421724516418),(1199,3023201),(1203,1333121018595975206),(1206,572017632325533727),(1211,3394583760612538630164),(1213,4686035998008270356542),(1217,1771072098453726330888),(1219,279249566853939220),(1223,572010485097603134),(1224,1878069770868924493),(1225,117658214178902),(1231,1035944471051493460),(1238,572017632124321840),(1239,1148522370530853014),(1240,1612349146651205670),(1242,88558428450222707931988034),(1243,195729983045699),(1244,1657394489109307440),(1245,1107986675349635135),(1248,136348636086288),(1249,954848893111279751),(1253,1585335794821406800),(1255,1585320401255964703),(1256,1261054626988498963),(1260,9408965508355497582782),(1263,16644038719),(1267,10920927381589449711621),(1270,175925082054687),(1273,1445725307562344510),(1276,1139547059999326365),(1277,139104060407995),(1283,119688342092277903713206338),(1284,38386973864499874327928857),(1285,1657385142521823249),(1286,140204713124076),(1289,1657393389127729200),(1294,3579091732646768836616),(1299,1585320400517718047),(1300,3579091739247865643028),(1305,7895778477331723239465),(1307,4686036004056188305456),(1308,9445881522748464136354),(1312,3579091739247999860758),(1317,1720444883556900895),(1318,495449291499372592),(1320,1139548160047939757),(1322,990912328840544404),(1324,1585320400987488287),(1325,9224480048822248685746),(1333,1603340847884836900),(1334,563003285842878486),(1335,3468379745755899019284),(1337,1139548160517644445),(1342,130307430326444),(1343,1783483730783207455),(1344,202317522141225),(1346,4685968444013859700798),(1347,1585320401323089951),(1358,1040435979876712614),(1360,4686036004055785652309),(1362,4686036005155297280085),(1363,12876304794493026664514),(1371,139652338819167),(1374,4686022490508124471376),(1381,193520556818509),(1384,8412679160296561352741),(1387,1148557009912447198),(1407,1720444885033345086),(1411,1126035161940901971),(1413,224857241853998),(1414,262472608211103519599787155502),(1421,33249260523574189116170278),(1430,1261055726500126740),(1434,1932095923027591238),(1435,1657384043412848687),(1439,8701468188776658409987367395074069),(1443,15089819494548301324294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10e21184d107bd 0xdac3b080a301cd 0xebc1d4823f06ea 0x19439c84251076) (w 0x24c04d880d0156 0x1f8c0268033100e 0x34020883d076a 0x1f8c2db83c90dfe)) (q (w 0x1061e486ff076a 0x18e1da80970fc5 0x28c38e84150ec1 0xea4081829306ea) (w 0x112433985cf00c6 0xebc2d1880d116e 0x201c1d687bb0136 0x10420c804d0066))) (q (q (w 0x3404983b50fc6 0x1ce2019c3c90dfe 0x1f8c41e80330232 0xce1e486ff076a) (w 0x2cb453f80a7126d 0x86415b82910e72 0x18e40687bb0cbe 0x1c410483d50029)) (q (w 0x25e2a6838d0242 0x2bc08184a30611 0xd241ae80970e3a 0x20343dd80630f0a) (w 0x134006809b004e 0x2b2c22285c50c32 0xda41b389330dba 0x1bfc01986670892)))) (q (q (q (w 0x10641da87e30792 0x8ba006c0930082 0xf1c3c2402782e6 0x1e1405d85c08067) (w 0x443c240418a9a 0x10401987790042 0xce01f85e68023 0x9f2020c21503a9)) (q (w 0x1b141078215051e 0x18e06782ec809b 0x7c25c85a30901 0x184204bc45f08ba) (w 0x22ec1b1409b915a 0xf2055ca390a4e 0xf626888c910aa 0x2be23c81d908ed))) (q (q (w 0x1c7a05dc1450021 0x1f9a062c3bb070a 0x4d2000c7d70002 0x6dc25a83430bb6) (w 0x1e42ad871307ca 0x2dc4c1829300a6 0x16141e387c702ba 0x2b4451987e70a82)) (q (w 0x1f743ef87db0216 0x1bcc00882190032 0x126c46140cf9166 0xd3434f40cf819e) (w 0x34e10c8a8100fa 0xda422086050569 0x13441f883e701a6 0x37e0fd8a2881a7))))) (q (q (q (q (w 0x187443d894f0069 0xd606f80950c36 0x643ee80cf032d 0xd204ac0110432) (w 0xdac1b4810d016e 0x8643d387df149a 0x134445986f30022 0x23e201ac0190fba)) (q (w 0x643ee801101a6 0xd601a87df0f4e 0x1f9c3e3814300f1 0x33e04a822b006a) (w 0x1c4c03c8579036d 0x188c15b8293053e 0x161400882190d3e 0xf945838a2881bf))) (q (q (w 0x157420c825108a6 0xe8456b81dd098a 0x283425a84ef099e 0x161406780b701be) (w 0x8ac01a87e70a82 0x86400c8755012a 0x148400888b30de6 0x25641280358102)) (q (w 0x18bc19140cf8b0a 0x7bc1a881870bd2 0x1a0412f80db027a 0x1b1c0bf803f0bba) (w 0x292c02787470d9a 0x3fc3ed872f156e 0x1f740cd8521028a 0x1f9c09881d70032)))) (q (q (q (w 0x162c3ec8035019e 0x2c2c45b4035812a 0x2a144c7820f007f 0x1cbc55b82a912da) (w 0x13443f387a70fbe 0xd41e587d9021a 0x643ee80cf0fce 0x13e07a82d4806b)) (q (w 0x1f2204ac2310511 0x44c4ae40cf86f6 0x3960d8801081bf 0x3c607a824504d1) (w 0x1ce2087c0190fb9 0x22dc5134113877a 0x4561488b0b1136 0xaa024c4150091))) (q (q (w 0xa1403a402b8b9e 0x46e491802080eb 0x82092c50b0765 0x162401041278886) (w 0x4c60dc80208253 0x82058c0b10041 0xae413541358536 0x50e00c8332827f)) (q (w 0x27a0a2c423167d 0x2d4165409f87d2 0x566467870682af 0x584008416b81fe) (w 0x5be24f801082c3 0x420b8c4990021 0x87c008417384da 0x19e033801082f3)))))) (q (q (q (q (q (w 0x4202fc05f0021 0x20c008416d82da 0x61e0c580108107 0x420c5c1930021) (w 0x63c008418d8322 0x6460d58010831f 0x662008c1b30021 0x66c0bd41938336)) (q (w 0x65e0cd84a082f7 0x2b20ccc19b048d 0xfa420f40ad8042 0x41400e82408337) (w 0x1a140b440b38166 0x13ac21741058d96 0x5a6154856d11ea 0x261c22481e90695))) (q (q (w 0xc8209ec13d139e 0xa4409ec13d054a 0xe2c19489cf0892 0x19cc14581691036) (w 0x173c2ec88550c42 0x203401185c50b9a 0x5a605b84190f76 0x273c15282a10229)) (q (w 0x42c041816a822b 0x226c03881d1022a 0x273c49983690dba 0xca43dd880d0892) (w 0x45615282a101b6 0x109c04184c30215 0x1fc40e8829102d6 0x182404182268353)))) (q (q (q (w 0x7ac084801f003a 0x173c0d48347016a 0xa7c08a86730cd2 0xc644fc87bb101a) (w 0x112200fc7f101b6 0x273c2e285d9027a 0x45608185cf0ce6 0x4f60dd870f0c01)) (q (w 0x97c14f851500d5 0x63415680db04b2 0x1ae42a883d0a56 0x3be07980ef002d) (w 0x3ce066816d0465 0x8d412c8187039d 0x1c520d4c7071176 0xf443f841ab8536))) (q (q (w 0x5c45d82ae835b 0x92a0d8c16d02c2 0x3e40c141b382c2 0x6ca07cc083031e) (w 0x2fc18b41b38106 0x6d61b48a26817f 0x17f20dbc21d1415 0x38406e805b041a)) (q (w 0xa2c419815713a2 0x15440f840e18522 0x44427a41b987da 0x1bd2088c553053a) (w 0x17ac09b41c5835a 0x4920dec1bd0562 0x96445189d907c2 0xa4413f4125837a))))) (q (q (q (q (w 0x124435541bd8432 0x273c16f41c988a2 0x1dda0eac76f036a 0x84c16941d787ee) (w 0x7661b4836b116e 0x11620f0c0f506b1 0x66c10c81d7036a 0x3d607a86e28337)) (q (w 0x16b443d80e10045 0x19cc33486230b9e 0x7a605b8449143a 0x21ec4a781570211) (w 0x186c30e80dd1156 0x257405f8077130e 0x1de05b828b0c0a 0x1dc214836903d1))) (q (q (w 0x1eec1d283e30226 0x10a458640dd877a 0x44c152803f03d2 0xf8c1f883e701ba) (w 0x1bfc1de87bb074a 0x2fa06ec3bd077e 0x51c54289ad06d2 0x3741bc40bf8516)) (q (w 0x277c05f40dd877a 0xf9c3dd880d1036 0x2fe1da87d307e2 0x109c25a8315006d) (w 0xb201bc0b7087e 0xbd400a80b904ae 0x114424881c905ba 0x1ff2016c2f10a52)))) (q (q (q (w 0x201c406802d006e 0x20641da87d3017e 0xb606e83e5052a 0x181403b82a50925) (w 0xac34f40378852 0xde01b87388057 0xf9c3dd880d005a 0xb61da87d307e2)) (q (w 0xd1c03e836900ed 0xa4414581150266 0x2e610c80b702ba 0x133c092802b09dd) (w 0x109c09b88bb096a 0x242a0843f14a2 0x1c400f803a8057 0x1ff4015838b02d2))) (q (q (w 0x203421f83a50172 0x11c407e81990f76 0xf9439c85250432 0xfd438e83f107ce) (w 0x34c40d82951032 0x3741da802d0fa6 0x203401b880d0f76 0x1f4c1f883e70f76)) (q (w 0xefc37f401f876a 0xfa00fc3bd003e 0xae1b48077054a 0xef400f83b90fe1) (w 0xb633781d4803f 0x79c34380330209 0x199c337853d0976 0x2af412e807d150a))))))) (q (q (q (q (q (q (w 0xaf2019c4d10892 0x273c015403786ca 0x422015c76f0896 0x16b443d802301c2) (w 0x19cc33486230b9e 0x1f4c05b87390056 0x1eec406801f076a 0x6f2011c7f10dfe)) (q (w 0xac33986230b9e 0x7c1da87d30e72 0x1fc437f87bb101a 0x240e7401f8046) (w 0xae00482d88047 0x2aa01dc009025d 0x24078403f8012 0x1de00481b080e3))) (q (q (w 0x7a004c0090351 0x244c129401f8772 0x7e1df801e8157 0x133c31188a903b9) (w 0x2de2258a4d0ce6 0x116a00fc3bd003d 0x82410b83350662 0x13e432d881c8173)) (q (w 0x108c172809b020a 0xcc4196845a817f 0xb94218809a81a7 0x2a9c20040dd8a6e) (w 0x34e19a80d281c3 0x841eb842301c1 0x2e614980b881c3 0x8a44d880690bcd)))) (q (q (q (w 0xb9c31186350d02 0x26c36686c50d8e 0x2e429d83d90626 0x34c0af802101c2) (w 0x2cd2034c4d1089e 0x26e04d810509f2 0x69a069c2e50862 0x17dc41883b1012e)) (q (w 0x2c6c36686c5030a 0x8640ad853b0626 0x113c06980690172 0x201c268800d0ffa) (w 0x206401080390382 0x7c3f1880d0f76 0x10b2034c2951036 0xad204bc36b088e))) (q (q (w 0x20343dd86050d86 0x70400687fd01a6 0x2e600f87e31036 0x2e436180970125) (w 0x13440e0800d0ffa 0x1f8c01c88071036 0x1a640c8069003e 0x105425a83c3084d)) (q (w 0xa4c11d871d14d6 0x343fe844f0c6a 0xdf418986c51062 0x70440380690a76) (w 0x1f8c40d88190072 0x9409f4069803e 0x1a614a8068804b 0x1f8c40380390f2d))))) (q (q (q (q (w 0x7c1e24039803e 0x18d411e81028127 0x19432e86550b9e 0x113c10483db07b2) (w 0x2ca032c29308fa 0x19cc11f85cf0b5a 0x1114280837d06fe 0x19603285af1482)) (q (w 0x6c1d7853f00b5 0x20f434c8967020e 0x11d417385cf0bee 0x164c33986670cda) (w 0x12e41b58acb04ba 0x20343dd809300ca 0x1ff41c6801f0fc6 0xda444c401b801a))) (q (q (w 0x16dc00d405b80de 0x6e14a801f0fc6 0x6c037c0910fa5 0x1bfc00f87e30072) (w 0x6c46a87f08037 0x1f8c037879700d2 0x225c278401b803e 0xada01cc5350a9e)) (q (w 0x1a629b821913e6 0x1f8c03783c90035 0xaa4034401b803e 0x10c2e24069886a) (w 0x230c3ea406f8206 0x2460b78173078e 0xa5401083c70e21 0xa4c00f87130036)))) (q (q (q (w 0x25e45986f28127 0x5201ac0350fc9 0xf1c00d40b386e2 0x191414880aa8173) (w 0xa9c151865f1372 0x19d434980a706d6 0x1bc03e89ad0b8a 0x8426884230086)) (q (w 0x8442f406f8432 0x29e20e844480fb 0x10c056866706fa 0x11f404880010846) (w 0x1e8c3e780930242 0x843ea8019069e 0x24ec00f801b006a 0xd401080b90f92))) (q (q (w 0xa0a021c01f0036 0x283406784c500ca 0x12405b803f06d6 0x146c2c2807907ca) (w 0x1f3c049806f0002 0x1f2402182190f46 0x2e43ea8019069e 0x7c00d80350042)) (q (w 0xd401080b91276 0x53201fc01f0036 0x2e43ea803f07a2 0x7c00d80350042) (w 0x6e14a801b0796 0x2ca00fc18704b5 0xd14224403f86e6 0x1222021c89b0842)))))) (q (q (q (q (q (w 0x2ea024c18b0096 0x6c031404b8036 0x641ca87dc80c7 0x1be0bf89ba80cb) (w 0x8a006c3c70019 0x1734016407993f6 0xa9c0a48502805b 0x2a40a2829908e6)) (q (w 0x49c08d897b154a 0x6c1bb85370846 0x24e01080348123 0x17602e8061002d) (w 0xadc13f828f0375 0x19cc26a86230b9e 0xa6410c89cb149a 0x208413f406187e6))) (q (q (w 0x86401686210336 0x6c0b340ab8532 0x2ce00d8220815b 0x8ba05bc01b0449) (w 0x6c11940b98036 0x34e00d80d48177 0x31a060c01b0181 0x6c06640c78036)) (q (w 0x35600d80d6819b 0x3fa06bc01b02c5 0x6c0b240e18036 0x3fe00d817681e3) (w 0x932082c01b0495 0x6c47241098036 0x45600d824e8227 0x99a08dc01b04c9)))) (q (q (q (w 0x6c13841218036 0x4be00d8272824b 0x184a09bc01b071d 0x6c001413f8036) (w 0x42e00d810a8007 0xaba0a2c01b04f1 0x6c10d41478036 0x53600d82c08293)) (q (w 0x3aa050c01b0141 0x6c01540eb8036 0x55e00d82da8057 0xb820adc01b0491) (w 0x6c176415d8036 0x58e00d81fe82bf 0x5420b2c01b0471 0x6c00941518036))) (q (q (w 0x59e00d81828027 0x1d20aac01b02a9 0x6c0be40758036 0x5de00d824482d3) (w 0x32a0bec01b0455 0x6c06140cb8036 0x34600d80d08187 0x5b204ac01b0129)) (q (w 0x6c0b5416d8036 0x1c600d807082d7 0x582041c01b0105 0x6c02741618036) (w 0x3ce00d80f2809f 0x1da0c1c01b0365 0x6c07c40778036 0x9e00d802681f3))))) (q (q (q (q (w 0x206200dc01b03c1 0x24c0e041018202 0x43c3f1418b873a 0xef400687d2821f) (w 0x13cc19782d08333 0x103c34c81851372 0x187c29d8437007a 0x23d404689ad0c32)) (q (w 0x23626882190552 0x4c3dd88070e72 0x61602583a507c6 0x1c60bb814d00e1) (w 0xfd414b86730295 0x344081871d0b9e 0x3c07f80b90146 0x9dc4f680e101b6))) (q (q (w 0xb43108219056e 0x6641d283e30f76 0x61440d80710dfe 0x178453f40d18096) (w 0x67c02a81d301e2 0x3444d7817f034a 0x18842fa82b7053e 0xf8c0708455005a)) (q (w 0x1eec10c8199074a 0x206c03886ff0096 0xb63f88739030a 0x9e07080a3004d) (w 0xb61de83b90059 0x1bfc09880a302bd 0x714212800d0fa6 0x2da038c02d012e)))) (q (q (q (w 0xfcc51480d18146 0x5f4226802106ee 0x340e2842500e2 0x1c6016809701c2) (w 0x840af80cb0301 0x25c00687d30dfe 0x1c603883cb005a 0x1f4c40388dd0315)) (q (w 0xb4009800d0552 0x44204bc04b0432 0xa6443d883f0d32 0x172c15282a10aa2) (w 0x2cb44c389770b8e 0xe2078c37701c6 0x8fc20c81290656 0x1a6408c83a90756))) (q (q (w 0x187c41e887b107e 0xddc07186190c36 0x183c17c89368073 0x27b414782990bfa) (w 0x2a401381c30072 0x201c40680f1016a 0x38c40d85270f76 0x25c3e987e30316)) (q (w 0xb4009800d0432 0x1f1a013c04b00e2 0x4c00687cd017a 0x23d430c8855005a) (w 0x43a01cc04b0432 0xe404988dd1212 0x12c01682a90432 0x188c22c4039804e)))))))) (q (q (q (q (q (q (q (w 0x29041d483f70cba 0x116204bc0e314da 0xdfc045807f0c42 0x11f453683d3012e) (w 0x12c10c87c9019e 0x4c3e687a30f9e 0xe7403887c701c6 0xe43eb8163005a)) (q (w 0x42201cc00d004e 0xf2c01c407f82a6 0x2ac0404039804e 0x12c03883e30f4e) (w 0x9c01680390126 0x1eac06880f08103 0x8640be80e10fda 0xb404980b10096))) (q (q (w 0x1c401c8081004e 0x1cba013c0270796 0x1cb2016c027005a 0x49a006c00d004e) (w 0x1ce201cc0e101a2 0xfcc0484071804e 0x22e0fa80208103 0x5f401c8027102d)) (q (w 0x246016800d00e2 0x25e03880270f71 0x22dc4238053168d 0x96c536859d02fe) (w 0x5340ac81c301b6 0x148410c80e100c2 0x841bb807102fa 0x1cac39b800d012e)))) (q (q (q (w 0x1cd402580910e7a 0x205c01680270026 0x5a006c071004e 0x5a009c1650292) (w 0x2ca013c0c701aa 0x5a016c0d502da 0x20c07c802d02ca 0x42c37f404b81c2)) (q (w 0x3402580630fe2 0x8a025c7e30fa6 0x28405d828102c2 0x18607980170182) (w 0x33408288f702f5 0x14b40bb801b02b6 0x45400b4071801a 0x3e4041809182ba))) (q (q (w 0x5dc07c8060812f 0x14b437f804f0036 0x6c2b180708037 0x2494504401b8dfe) (w 0x42c04b871d13be 0x3402587f10036 0x5b405d401b8fc6 0x12e0b2801701aa)) (q (w 0x242027c0a302b5 0x2da030c17301f2 0x245414f81470186 0x43204bc0e10a6e) (w 0x43c3ed87df072e 0x3403087a7006a 0x1c4c1fd812280c3 0xd408787db0fbe))))) (q (q (q (q (w 0x6c03083bd0f4e 0x18600d80ed001a 0x56c09289c30325 0x56a050c0f502ce) (w 0x16cc02c40a98196 0x281c0d081cd036e 0x1d1c2f686750d26 0xf340bf84b9007a)) (q (w 0x51c0a98167053e 0x244056800f0062 0x3841db86f1022a 0x1be410c844f09a2) (w 0xf8c08980a90dee 0x18400d80190dda 0x34030810b001a 0xf61e0801a8063))) (q (q (w 0xf41db84670141 0x44c018851f0032 0x1be2018c01b00c2 0x642b1803100e2) (w 0x184085801b00c2 0x2343984031801a 0x1fac3f687ab00c2 0x6e00d80190062)) (q (w 0x1f64018c10b0de5 0x34030801b1166 0x20c0c7804a8037 0x1fdc04087ca807b) (w 0x2572025c00d0ff2 0x2b2c01080a703fa 0xa9c15185fc80b3 0x19bc43b805880c3)))) (q (q (q (w 0x18841648855129e 0x17f409d86190c3a 0xa5c21182bf051a 0x108c04e829700c2) (w 0xd5202cc80d0f76 0xa3c021406185ee 0x1b2c47786810cde 0x25c1f484dd0d8e)) (q (w 0x1f3c3d1831b0e22 0xa64030817d0072 0x108c14d804b108a 0xe629b80190036) (w 0x1ff2021c07d0035 0x78c0ed404b801a 0x111430283e50076 0x2fc1b5866705d6))) (q (q (w 0x20c21180330312 0x270404440618306 0xd9c01d81f90406 0x11240a086dd07ca) (w 0x2a743338933088a 0x1c74030880700d6 0xf40c187bb101a 0x10c07e881901d6)) (q (w 0x158c2c784230106 0xee00d804b01c2 0x1c7201ec0630dfd 0xf440c80eb00b2) (w 0x6c2b1858f0076 0xee00d80210fa6 0x20c01ec1450e39 0x10e01d829b01c2)))))) (q (q (q (q (q (w 0x226c26b836911ad 0x211404f8299051e 0x17443dd880d0432 0x108c021804b096e) (w 0x10e01d85370036 0x12c25b8aa10fa5 0x6c211803b0086 0x42021c3c70077)) (q (w 0x29f403c818702f2 0x19c222830d07ca 0xd9c17186d70cce 0xcc04d83570312) (w 0x108c0b9816f0306 0x644cf87cf073a 0xec049831b0f96 0x34021801b074a))) (q (q (w 0x4ac020813e8023 0x199c34982a70546 0x5f402d8189135a 0xc6c4cf80110432) (w 0xe9404987cf0f46 0xec00c801b0846 0x5bc37240118086 0x15342c6803b02e6)) (q (w 0x1e0a019c5630022 0xe400c844d0116 0xec02180110066 0x3643f840118036) (w 0x2bfa00dc0110036 0x232442a89b100de 0x643f584d10036 0x14840be80e10fd2)))) (q (q (q (w 0xce00680110fe2 0xcc33a807f14d5 0x12dc3f880190fd6 0x3400887e90036) (w 0xac0c68a5a8023 0x5c1c380f708ae 0x20c07c81830292 0x6e00680e10a5a)) (q (w 0x41a015c29b0079 0x14c0d74033909a 0x4a01cc03314de 0x4e0be80e1028e) (w 0x1f8a01dc3b90021 0x2ba01ac03b006a 0xa7c320828f0532 0xbc4d8817f04b6))) (q (q (w 0x43c29084d1089e 0x1f6c04180350fc6 0x34070803b0fbe 0xd403287e2805f) (w 0x158c01d802f0432 0x167c2ef80d6805f 0x1f4c1e18010806b 0xac01dc02f0042)) (q (w 0x28da015c08301c2 0x203421a88d1009a 0x37425b85370f76 0x343fe803b005e) (w 0xf601587d30e72 0x1f4c01d8255005d 0xa7c12f80db0056 0x384041818d04b6))))) (q (q (q (q (w 0x1ce401e88070a56 0xec034802e8057 0x42015c7390056 0x166a008c02b0796) (w 0x7a015c017026e 0x149c04180e10562 0x149c013802a803f 0x70c0b08104804f)) (q (w 0xb4013818f04b6 0x9e293808301c2 0x5840b6827b0011 0x26008881b0106) (w 0x604015c0c30175 0x206404180f90012 0x2ea004c7e30036 0x63c0b080170182))) (q (q (w 0x20c357815702d6 0x20c07980111036 0x63c015401b8dfe 0x3840b5825f02c2) (w 0x35a016c5270106 0xf3417282cd136a 0x4cc34988bd0746 0xfb425b828f0372)) (q (w 0x2cda017c02107fa 0x7414780350d32 0xe4c4a482010c9a 0x28c10384b7005e) (w 0x7440b080bb0322 0x63c02f825b0386 0x1eec406808301c2 0x6c1bb80210a4e)))) (q (q (q (w 0x9c3e987fd0012 0x4423884531036 0x254011401d801a 0x4dc04c81610386) (w 0x7421c80170056 0x3f41d2801f005a 0x20c40d873901c6 0x60400880090036)) (q (w 0x206c01387d30042 0x44004847108a6 0x4d438e4017801a 0x5c002816d0056) (w 0x206c01387d30106 0x44004847108a6 0x3cc0774005801a 0x5b409080e48013))) (q (q (w 0x2200bc18d0106 0x5c400b40098106 0x201c0c687ef001e 0x3e008808301c2) (w 0x4bc21c81710091 0x2400785270176 0x2a7440d81c302c2 0x384403818d0fde)) (q (w 0x1600880050106 0x12004c0b10e65 0x1da007c01103ca 0x140b9810902ba) (w 0x9c3ea8205002f 0x64229800f02c6 0x46a007c00d000a 0xef40b780010b1a))))))) (q (q (q (q (q (q (w 0x24a000c011000a 0x400b83bd1326 0x14007843f071a 0x2600680088033) (w 0x2dc051807f0401 0x6e25b837701c2 0x24c0ba80190012 0x3140b983bd07a2)) (q (w 0x10fc0008163002e 0x6007838d000a 0x43fa83cb0009 0xf2c0d5400f8022) (w 0x3c0b18101002e 0x29aa000c001000a 0x12dc4a082bb004a 0x3e0708144800b))) (q (q (w 0x1f6200bc0110415 0x4006810b076a 0x38c05189868033 0x4c14f873b016e) (w 0x86440c80e102fa 0x76000885f0032 0x4e40da8acb01bd 0x17644a7866f03fa)) (q (w 0x186430e8621014a 0x109410c82b7130e 0x20e200fc00101c6 0x38c14b8847022e) (w 0xda410840258002 0x28c073835303b6 0x98c18f80fa804f 0x11ec15b817f053e)))) (q (q (q (w 0x196417186230d06 0xea401f830d0cba 0xdd41c0839900ba 0x114c0cb81510b36) (w 0x3f410c8471089e 0x149c0708541074a 0xae006800102c6 0x2a1c0da83dd014d)) (q (w 0x18842ec866f0272 0x86415b801f0c32 0x7e00080e3084a 0x71c0238223010d) (w 0xc741b9811f04c6 0x1c48d80290632 0x77c096817b0996 0x105453980b9067e))) (q (q (w 0x3400080e101a6 0x1ec0228262800f 0xc14039822d008e 0x29540aa830705fa) (w 0x149c07080150016 0x109c0ef80228017 0x138c08e82890172 0x53c0ce81430706)) (q (w 0x3840df800b063a 0x149c003814102c6 0x654111400b8a82 0x21448d806d04c6) (w 0x50c1b2803700e6 0x38418c84e106e2 0x5600081410a4e 0x14c00a80270015))))) (q (q (q (q (w 0x1c38e802500a2 0x201c00f829f054a 0x38c20186dd0056 0xe9407e8219084a) (w 0x20343f885270a82 0x740b187bb0ffa 0x442f80170032 0x54c05c4007801a)) (q (w 0x2e00082190556 0x740b180070e71 0x17640474007802e 0xadc4c386190006) (w 0x42c07184250432 0x22da001c001001a 0x257c52c40158192 0xc15280151426))) (q (q (w 0x38c005805300aa 0x27c14d80e10432 0x3400084b70216 0x75c00281d88007) (w 0x19bc4f3865f1426 0x20c4482894f0d32 0x187c310883d1192 0x27c30c861b0c3a)) (q (w 0x3400084b70216 0x7b448383f8800b 0x2e40dd815303e6 0x1415b82770532) (w 0xa6c38e80d30006 0x86440687fd0f76 0x442f80e1000e 0x72a001c00d0022)))) (q (q (q (w 0x20c44a7866f136e 0x28c30d861d0c42 0x4c14f80b7056e 0xc0be800f0346) (w 0x153442f82190216 0x3400080e1000e 0x5f400781aa8007 0xf0c00380030fe2)) (q (w 0x1f5c0b187d28007 0x2da003c0110006 0x3840be814700ea 0xa6c00282b7053e) (w 0x8643e480070faa 0x1e8c3e587cf10be 0x3400080030fa6 0xe00187d30796))) (q (q (w 0x4006810b0fe1 0x13d425f836e800b 0xa003c4b7053a 0x22cc37f400b871a) (w 0x28c0b44005800a 0x109454381310cd2 0xfcc3fe81770e72 0x3e00680030042)) (q (w 0x3c37f80ab0e71 0x1401087bb101a 0x1600180010fe2 0x10fc432400f8772) (w 0xa644c8813c8027 0xcc2e382a1054a 0x38c02b88ed01d2 0x4600080110006)))))) (q (q (q (w 0x20fc34c8119000d 0x186c30f883d1062 0x10cc13e40078c32 0xb1430085c70072) (w 0xadc14789ed0532 0x38c10c8011000e 0x1ce4003c0010006 0x1ff440680130dfe)) (q (w 0x62c3f1843f0f76 0x3c001800b001a 0x2e1de8005800a 0x1ccc212804f1451) (w 0xfcc459837704de 0xc002800b0126 0x9bc00d400f801a 0x2c04983f31166))) (q (q (w 0x6b40078003000a 0x1f6c00486f6801f 0x34007800b0fd2 0x3401840098006) (w 0x5f400d40018002 0x14005809307e6 0x600580010006 0x7143ec80070e61)) (q (w 0x2400087ed0f56 0x140058093001e 0xf2c00240018006 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4147,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1168 85),Z2350,Z3524⟩,⟨Z395,(R u85 Z1487 85),Z2636,Z3787⟩,⟨(R (R Z587 u16 16) u44 44),(R u108 (R u100 Z1852 100) 108),(R u57 Z2928 57),Z3938⟩,⟨Z942,(R u121 Z2096 121),Z3262,Z4028⟩⟩,⟨⟨(R u1 Z43 1),Z1220,Z2387,Z3618⟩,⟨Z455,(R u32 Z1556 32),(R Z2695 u120 120),Z3833⟩,⟨Z671,(R u101 Z1896 101),(R u121 (R u91 Z3029 91) 121),Z3960⟩,⟨(R Z1012 u52 52),(R u108 Z2158 108),Z3325,Z4049⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),Z2437,Z3680⟩,⟨Z488,(R u101 (R u65 Z1692 65) 101),Z2778,Z3880⟩,⟨(R (R Z826 u79 79) u96 96),Z1957,(R u121 Z3132 121),Z3982⟩,⟨(R u85 Z1062 85),(R u108 Z2259 108),Z3424,Z4100⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1392 91),(R (R Z2567 u52 52) u58 58),Z3747⟩,⟨Z517,Z1763,Z2849,Z3918⟩,⟨Z903,(R u101 Z1997 101),(R (R Z3210 u94 94) u122 122),Z4006⟩,⟨(R u85 Z1112 85),(R u101 Z2307 101),Z3491,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1187 32),Z2362,Z3564⟩,⟨Z404,(R Z1496 u94 94),Z2644,Z3810⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u108 (R u100 Z1859 100) 108),(R u121 Z2937 121),Z3943⟩,⟨(R Z962 u27 27),(R u121 Z2109 121),Z3296,Z4033⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2391,Z3635⟩,⟨Z463,(R u32 Z1563 32),(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u30 Z691 30),Z1905,(R u121 Z3039 121),(R Z3964 u79 79)⟩,⟨Z1029,(R (R Z2193 u44 44) u59 59),Z3333,Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1337 u94 94) u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3708⟩,⟨Z496,Z1712,Z2799,Z3884⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),(R u121 Z3144 121),Z3990⟩,⟨(R u85 Z1068 85),(R u108 (R u100 Z2264 100) 108),Z3434,Z4115⟩⟩,⟨⟨(R u100 Z187 100),(R u91 Z1424 91),(R Z2588 u122 122),Z3759⟩,⟨Z530,(R Z1787 u36 36),(R u56 Z2862 56),Z3922⟩,⟨Z921,(R u56 Z2019 56),(R (R Z3233 u59 59) u64 64),(R Z4012 u60 60)⟩,⟨(R u21 Z1132 21),Z2332,Z3505,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1193 32),Z2372,Z3598⟩,⟨(R u1 Z421 1),(R u32 (R u30 Z1511 30) 32),(R u100 Z2676 100),Z3823⟩,⟨Z619,(R u37 Z1874 37),(R u121 Z2941 121),Z3950⟩,⟨(R u91 Z971 91),(R (R Z2138 u44 44) u58 58),(R (R Z3316 u96 96) u120 120),Z4040⟩⟩,⟨⟨Z88,(R u121 Z1268 121),Z2399,Z3649⟩,⟨Z472,(R u91 Z1597 91),(R u101 (R u85 Z2745 85) 101),Z3871⟩,⟨Z741,(R u37 Z1910 37),Z3096,(R Z3972 u79 79)⟩,⟨Z1039,Z2209,Z3351,Z4088⟩⟩,⟨⟨Z141,(R u91 Z1368 91),(R u121 Z2516 121),Z3715⟩,⟨Z502,(R Z1735 u36 36),(R u56 Z2811 56),Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1971 37),(R u30 Z3178 30),Z3996⟩,⟨Z1076,(R u108 (R u100 Z2269 100) 108),Z3441,Z4119⟩⟩,⟨⟨Z288,Z1434,Z2594,Z3763⟩,⟨Z542,(R u100 Z1799 100),(R (R u56 Z2883 56) u64 64),Z3929⟩,⟨Z925,(R u100 Z2044 100),Z3241,Z4016⟩,⟨(R u21 Z1142 21),Z2340,Z3510,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4165 u60 60),Z35,Z35⟩,(R u56 (R u32 Z1200 32) 56),Z2382,Z3614⟩,⟨(R u65 Z443 65),(R u32 (R u30 Z1515 30) 32),(R u100 Z2683 100),Z3829⟩,⟨(R Z643 u5 5),(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122),Z3955⟩,⟨Z985,(R u108 Z2145 108),Z3320,Z4044⟩⟩,⟨⟨(R u1 Z92 1),Z1288,Z2420,Z3665⟩,⟨Z478,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3876⟩,⟨(R Z747 u16 16),(R u101 Z1934 101),(R u57 Z3111 57),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u21 Z1053 21),(R u108 (R u100 Z2254 100) 108),Z3395,Z4094⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1388 91),Z2560,Z3721⟩,⟨Z507,(R u100 Z1753 100),(R u56 Z2815 56),Z3908⟩,⟨Z897,(R u101 Z1986 101),(R Z3205 u122 122),Z4000⟩,⟨(R u85 Z1105 85),(R u37 Z2281 37),Z3460,Z4124⟩⟩,⟨⟨(R Z323 u5 5),(R u30 (R u21 Z1455 21) 30),(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨(R u91 Z558 91),Z1811,(R u57 Z2924 57),Z3933⟩,⟨Z930,(R u57 Z2070 57),Z3258,Z4023⟩,⟨(R u85 Z1157 85),Z2344,Z3517,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),Z2353,Z3525⟩,⟨Z399,(R u85 Z1488 85),Z2639,Z3789⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u108 (R u100 Z1853 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3939⟩,⟨Z943,(R u121 Z2100 121),Z3263,Z4029⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1230 u96 96) u120 120),Z2388,Z3619⟩,⟨Z459,(R u32 Z1557 32),Z2700,Z3835⟩,⟨(R u30 Z681 30),(R u101 Z1898 101),(R u121 Z3036 121),(R Z3961 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2168 u122 122),Z3327,Z4081⟩⟩,⟨⟨(R u65 Z117 65),Z1316,(R (R Z2456 u44 44) u64 64),Z3683⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),Z2796,Z3881⟩,⟨Z830,Z1958,(R u121 Z3137 121),Z3983⟩,⟨(R u85 Z1064 85),(R u108 (R u100 Z2260 100) 108),Z3427,Z4101⟩⟩,⟨⟨Z181,(R u91 Z1393 91),Z2574,Z3749⟩,⟨Z519,Z1765,Z2850,(R Z3919 u79 79)⟩,⟨Z904,(R u101 Z1998 101),Z3211,Z4007⟩,⟨Z1129,(R u101 Z2320 101),Z3495,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1189 56),Z2365,Z3568⟩,⟨Z406,(R u32 (R u30 Z1501 30) 32),Z2645,Z3816⟩,⟨(R u108 Z595 108),(R u108 (R u100 Z1864 100) 108),(R u121 Z2938 121),Z3944⟩,⟨(R u91 Z967 91),Z2112,Z3302,Z4036⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2392,Z3641⟩,⟨Z469,Z1569,(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨(R Z721 u94 94),(R u37 Z1906 37),(R u121 (R u91 Z3040 91) 121),(R Z3967 u79 79)⟩,⟨Z1036,(R (R Z2194 u44 44) u59 59),Z3335,Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R Z1338 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3710⟩,⟨Z497,Z1729,(R Z2802 u120 120),Z3885⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1962 37),Z3155,Z3991⟩,⟨(R u85 Z1069 85),(R u108 (R u100 Z2266 100) 108),Z3436,Z4116⟩⟩,⟨⟨Z284,(R u91 Z1428 91),(R Z2589 u122 122),Z3760⟩,⟨(R Z533 u27 27),(R Z1788 u36 36),(R u56 Z2869 56),Z3923⟩,⟨Z922,(R u56 Z2025 56),(R (R Z3234 u59 59) u64 64),Z4013⟩,⟨(R u21 Z1133 21),Z2333,Z3506,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1195 56),Z2373,Z3602⟩,⟨Z429,(R u32 (R u30 Z1512 30) 32),Z2677,Z3826⟩,⟨Z622,(R u37 Z1879 37),(R u121 Z2942 121),Z3951⟩,⟨Z972,(R (R Z2140 u44 44) u58 58),Z3317,Z4041⟩⟩,⟨⟨(R u1 Z89 1),(R u121 Z1271 121),Z2400,Z3651⟩,⟨Z473,(R (R Z1603 u79 79) u96 96),(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z742,(R u37 Z1911 37),(R Z3100 u122 122),(R Z3973 u79 79)⟩,⟨Z1040,Z2222,Z3353,Z4090⟩⟩,⟨⟨Z149,(R u91 Z1372 91),Z2537,Z3716⟩,⟨Z503,(R u100 Z1749 100),(R u56 Z2812 56),Z3901⟩,⟨Z883,(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),Z3997⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u108 Z2272 108),Z3445,(R Z4121 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1435,Z2606,Z3764⟩,⟨(R u91 Z546 91),(R u100 Z1801 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3930⟩,⟨Z927,(R u100 Z2050 100),Z3242,Z4017⟩,⟨(R u21 Z1144 21),Z2341,Z3512,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4166 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 Z1201 56),Z2383,Z3615⟩,⟨(R u65 Z446 65),(R u32 (R u30 Z1516 30) 32),(R u100 Z2687 100),Z3830⟩,⟨Z654,(R u101 Z1890 101),(R u121 Z3026 121),Z3956⟩,⟨Z989,(R u108 Z2147 108),Z3321,Z4045⟩⟩,⟨⟨(R u1 Z102 1),(R u30 Z1293 30),Z2425,Z3666⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3877⟩,⟨(R Z748 u16 16),(R u101 Z1937 101),(R u57 Z3117 57),(R Z3979 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2255 108),Z3399,(R Z4097 u60 60)⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1389 91),(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨Z512,(R u100 Z1754 100),Z2823,Z3912⟩,⟨Z898,(R u101 Z1987 101),(R (R Z3206 u94 94) u122 122),Z4002⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),Z3462,Z4125⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u30 (R u21 Z1456 21) 30),(R (R Z2618 u52 52) u59 59),Z3780⟩,⟨(R Z560 u79 79),Z1817,(R u57 Z2925 57),Z3934⟩,⟨Z932,(R u57 Z2074 57),Z3259,Z4024⟩,⟨(R u85 Z1159 85),Z2345,Z3519,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2354,Z3557⟩,⟨Z401,(R u85 Z1490 85),Z2641,Z3791⟩,⟨(R (R Z589 u28 28) u44 44),(R u108 (R u100 Z1855 100) 108),(R u121 Z2935 121),Z3941⟩,⟨Z946,(R u121 Z2102 121),Z3291,(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1232 u96 96) u120 120),Z2389,Z3620⟩,⟨Z460,(R u32 Z1561 32),(R u37 (R u21 Z2710 21) 37),Z3837⟩,⟨(R u30 Z688 30),(R u101 Z1901 101),(R u121 Z3037 121),(R Z3962 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2170,Z3328,Z4082⟩⟩,⟨⟨(R u65 Z125 65),Z1328,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3689⟩,⟨Z492,(R u101 (R u65 Z1703 65) 101),Z2797,Z3882⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R u121 Z3138 121),Z3984⟩,⟨(R u85 Z1065 85),(R u108 Z2261 108),Z3432,Z4102⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1422 91),Z2580,Z3756⟩,⟨Z521,Z1782,(R Z2855 u120 120),Z3920⟩,⟨Z908,(R u101 Z1999 101),Z3231,Z4008⟩,⟨(R u21 Z1130 21),Z2329,Z3500,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1190 32),Z2367,Z3569⟩,⟨(R u1 Z408 1),(R u32 (R u30 Z1503 30) 32),Z2646,Z3817⟩,⟨Z612,(R u100 Z1867 100),(R u121 Z2939 121),Z3947⟩,⟨Z969,Z2117,(R (R Z3314 u96 96) u120 120),Z4037⟩⟩,⟨⟨(R u65 Z70 65),(R Z1256 u27 27),Z2394,Z3644⟩,⟨Z470,(R Z1579 u27 27),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R Z722 u94 94),(R u37 Z1907 37),(R u121 (R u91 Z3041 91) 121),(R Z3970 u79 79)⟩,⟨Z1037,(R (R Z2195 u44 44) u59 59),Z3339,Z4086⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1339 u94 94) u122 122),Z2488,Z3712⟩,⟨Z499,Z1732,(R Z2803 u120 120),Z3886⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),Z3158,Z3992⟩,⟨(R u85 Z1073 85),(R u108 (R u100 Z2267 100) 108),Z3437,Z4117⟩⟩,⟨⟨Z285,(R u91 Z1429 91),(R Z2591 u122 122),Z3761⟩,⟨(R Z538 u27 27),(R u100 Z1797 100),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3926⟩,⟨Z923,(R u56 Z2031 56),(R (R Z3236 u59 59) u64 64),Z4014⟩,⟨(R u21 Z1140 21),Z2335,Z3508,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2374,Z3610⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1513 30) 32),(R u100 Z2681 100),Z3827⟩,⟨Z631,(R u37 Z1882 37),(R u121 Z2943 121),Z3952⟩,⟨(R u91 Z980 91),(R (R Z2141 u44 44) u58 58),Z3318,Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R u121 (R u91 Z1274 91) 121),Z2401,Z3661⟩,⟨Z474,(R u32 (R u30 Z1608 30) 32),Z2753,Z3874⟩,⟨Z743,(R u37 Z1913 37),Z3105,(R Z3974 u79 79)⟩,⟨Z1041,(R u108 (R u100 Z2251 100) 108),Z3384,Z4092⟩⟩,⟨⟨Z155,(R u91 Z1375 91),Z2541,Z3718⟩,⟨Z504,(R u100 Z1750 100),(R u56 Z2813 56),Z3905⟩,⟨Z894,(R u37 Z1974 37),Z3186,Z3998⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2276,Z3446,Z4122⟩⟩,⟨⟨Z300,(R Z1446 u96 96),Z2613,Z3775⟩,⟨(R u91 Z548 91),Z1808,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3931⟩,⟨Z928,Z2064,Z3246,Z4020⟩,⟨(R u21 Z1145 21),Z2342,Z3514,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u32 Z1202 32) 56),Z2385,Z3616⟩,⟨(R u65 Z447 65),(R u30 Z1525 30),(R u100 Z2689 100),Z3831⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1891 101),(R u121 Z3027 121),(R Z3958 u60 60)⟩,⟨(R Z1010 u28 28),Z2152,Z3322,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u30 Z1294 30),(R Z2430 u79 79),Z3668⟩,⟨Z484,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3878⟩,⟨(R Z749 u16 16),(R u101 Z1939 101),(R u57 Z3118 57),(R Z3980 u79 79)⟩,⟨(R u85 Z1060 85),(R u108 (R u100 Z2257 100) 108),Z3410,(R Z4098 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1390 91),(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z513,Z1757,Z2824,(R Z3915 u60 60)⟩,⟨Z899,(R u101 Z1995 101),(R (R Z3207 u94 94) u122 122),Z4004⟩,⟨(R u85 Z1108 85),(R u37 Z2285 37),Z3467,Z4126⟩⟩,⟨⟨Z360,(R u21 Z1458 21),(R (R Z2619 u52 52) u59 59),Z3783⟩,⟨Z565,(R u108 (R u100 Z1846 100) 108),(R u57 Z2926 57),Z3935⟩,⟨Z934,(R u57 Z2076 57),Z3260,Z4025⟩,⟨(R u85 Z1166 85),Z2346,Z3521,(R Z4145 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4151 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2361,Z3563⟩,⟨Z402,(R u85 Z1493 85),Z2642,Z3792⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u108 (R u100 Z1858 100) 108),(R u121 Z2936 121),Z3942⟩,⟨(R Z957 u27 27),(R u121 Z2106 121),Z3293,Z4032⟩⟩,⟨⟨(R u65 Z63 65),Z1235,Z2390,Z3632⟩,⟨Z462,(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3840⟩,⟨(R u30 Z690 30),(R u101 (R Z1904 u69 69) 101),(R u121 (R u91 Z3038 91) 121),(R Z3963 u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3331,Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1336 u94 94) u122 122),(R (R Z2459 u16 16) u64 64),Z3707⟩,⟨Z495,(R u101 (R u65 Z1704 65) 101),Z2798,Z3883⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R u121 Z3143 121),Z3989⟩,⟨(R u85 Z1066 85),(R u108 (R u100 Z2263 100) 108),Z3433,Z4114⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1423 91),Z2586,Z3758⟩,⟨Z525,Z1785,(R Z2856 u120 120),Z3921⟩,⟨Z920,Z2011,(R (R Z3232 u59 59) u64 64),(R Z4011 u60 60)⟩,⟨(R u21 Z1131 21),Z2330,Z3501,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4157 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 (R u32 Z1191 32) 56),Z2371,Z3570⟩,⟨(R u1 Z411 1),(R u32 (R u30 Z1504 30) 32),Z2675,Z3820⟩,⟨Z618,(R u37 Z1873 37),(R u121 Z2940 121),Z3948⟩,⟨(R u91 Z970 91),Z2135,(R (R Z3315 u96 96) u120 120),Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1265 91) 121),Z2395,Z3645⟩,⟨Z471,(R u91 Z1592 91),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R Z723 u94 94),(R u37 Z1908 37),(R u108 Z3095 108),(R Z3971 u79 79)⟩,⟨Z1038,(R u108 Z2201 108),Z3341,Z4087⟩⟩,⟨⟨Z139,(R (R Z1340 u94 94) u122 122),(R u57 Z2490 57),Z3713⟩,⟨Z501,(R Z1734 u36 36),Z2806,Z3895⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1970 37),(R u30 Z3167 30),Z3995⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2268 108),Z3439,Z4118⟩⟩,⟨⟨Z287,(R u91 Z1430 91),(R Z2593 u122 122),Z3762⟩,⟨(R u91 Z541 91),(R u100 Z1798 100),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3927⟩,⟨Z924,(R Z2033 u36 36),Z3239,Z4015⟩,⟨(R u21 Z1141 21),Z2336,Z3509,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4161,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1199 32),Z2375,Z3613⟩,⟨(R u65 Z441 65),(R u32 (R u30 Z1514 30) 32),Z2682,Z3828⟩,⟨(R Z642 u5 5),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3953⟩,⟨(R u91 Z982 91),(R (R Z2143 u44 44) u58 58),Z3319,Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R u121 (R u91 Z1277 91) 121),Z2402,Z3663⟩,⟨Z475,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2764 56),Z3875⟩,⟨(R Z746 u16 16),(R u101 Z1933 101),(R u57 Z3106 57),(R Z3975 u79 79)⟩,⟨(R u21 Z1044 21),(R u108 Z2252 108),Z3390,Z4093⟩⟩,⟨⟨Z158,(R u91 Z1381 91),Z2551,Z3719⟩,⟨Z505,(R u100 Z1752 100),(R u56 Z2814 56),Z3907⟩,⟨Z896,Z1983,Z3187,Z3999⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z3449,Z4123⟩⟩,⟨⟨Z308,(R u30 (R u21 Z1449 21) 30),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨(R u91 Z554 91),Z1810,(R u57 Z2923 57),Z3932⟩,⟨Z929,(R u57 Z2067 57),Z3252,Z4021⟩,⟨(R u85 Z1156 85),Z2343,Z3515,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,Z2386,Z3617⟩,⟨(R u65 Z450 65),Z1553,(R u100 Z2693 100),Z3832⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1894 101),(R u121 Z3028 121),Z3959⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 Z2156 108),Z3323,Z4048⟩⟩,⟨⟨(R u1 Z104 1),(R u30 Z1305 30),Z2435,Z3670⟩,⟨Z486,(R u37 (R u1 Z1678 1) 37),Z2770,Z3879⟩,⟨Z814,(R u101 Z1941 101),Z3129,Z3981⟩,⟨(R u85 Z1061 85),(R u108 (R u100 Z2258 100) 108),Z3417,Z4099⟩⟩,⟨⟨(R u100 Z177 100),(R u91 Z1391 91),(R (R Z2565 u52 52) u58 58),Z3746⟩,⟨Z516,Z1758,Z2832,Z3916⟩,⟨Z901,(R u101 Z1996 101),(R (R Z3209 u94 94) u122 122),Z4005⟩,⟨(R u85 Z1109 85),(R u101 Z2304 101),Z3488,Z4127⟩⟩,⟨⟨(R Z379 u16 16),(R u21 Z1467 21),Z2630,Z3784⟩,⟨Z567,(R u108 (R u100 Z1849 100) 108),(R u57 Z2927 57),(R Z3937 u60 60)⟩,⟨Z936,(R u57 Z2080 57),Z3261,Z4026⟩,⟨(R u85 Z1167 85),Z2347,Z3522,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
