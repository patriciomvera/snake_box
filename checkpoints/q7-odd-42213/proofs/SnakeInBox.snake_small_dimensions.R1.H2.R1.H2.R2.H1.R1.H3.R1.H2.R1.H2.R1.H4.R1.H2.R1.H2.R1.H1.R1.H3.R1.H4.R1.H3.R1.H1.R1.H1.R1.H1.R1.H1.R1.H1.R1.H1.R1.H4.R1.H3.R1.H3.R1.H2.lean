import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683755) (lf 57349) (lf 57349)) (lf 3288719377) (lf 139103053652125) (lf 3424565)) (node (lf 112710479126669) (lf 68723570860085) (lf 128108608659625) (lf 3424615)) (node (lf 120407060603027) (lf 56630151028807) (lf 2023603) (lf 98966247473176)) (node (lf 1333091880732508168) (lf 8781650092566125265038) (lf 9408965512754617893054) (lf 125355600674856))) (node (node (lf 2483200005) (lf 417811) (lf 1843297) (lf 3473729)) (node (lf 172051) (lf 139100905971869) (lf 1925347) (lf 3506545)) (node (lf 303139) (lf 1477224663142154308) (lf 3080313) (lf 13087506460)) (node (lf 385069) (lf 123709085556881) (lf 3326211) (lf 13423370312))) (node (node (lf 581639) (lf 846777897163571348) (lf 55531981545509) (lf 3162443)) (node (lf 46730922074117) (lf 8523341855) (lf 1957999) (lf 3391869)) (node (lf 55528894275589) (lf 1925325) (lf 17114816731) (lf 13422362654)) (node (lf 7315234853) (lf 990909030104334484) (lf 3375385) (lf 138551887888456))) (node (node (lf 40133852274697) (lf 4228358203) (lf 1612345298024710182) (lf 3342687)) (node (lf 204819) (lf 1613893) (lf 7449976881) (lf 10939924496)) (node (lf 2751782919) (lf 13758931085) (lf 1153060609606779068) (lf 15033720928)) (node (lf 3154436111) (lf 16711950489) (lf 3326247) (lf 139653010145376)))) (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (lf 401449) (lf 53332690034719) (lf 3359031)) (node (lf 1171471) (lf 8389107765) (lf 136904835899561) (lf 3178861)) (node (lf 1279038238836817932) (lf 1468216364308684806) (lf 1859795) (lf 123155503644696)) (node (lf 92919941079177) (lf 6510223439) (lf 141304224751841) (lf 136350717116456))) (node (node (lf 11074084997) (lf 837768498751226002) (lf 193520556818512) (lf 3227973)) (node (lf 14161240211) (lf 516155) (lf 7315693645) (lf 3424627)) (node (lf 1351843) (lf 1477224663142137864) (lf 17249018089) (lf 125354795368476)) (node (lf 1532077) (lf 5704933395) (lf 3482023) (lf 15436636262))) (node (node (lf 11208351879) (lf 417831) (lf 1603336999258325028) (lf 3342667)) (node (lf 46732801122309) (lf 17047216302) (lf 8523735119) (lf 3506557)) (node (lf 99517413531813) (lf 1794243) (lf 2072701) (lf 15435874334)) (node (lf 15906250925) (lf 135254830104774) (lf 3490073) (lf 126458065109076))) (node (node (lf 79791760533807327459983364) (lf 12819341499) (lf 131407143526599) (lf 3473761)) (node (lf 253971) (lf 46734143692805) (lf 202317522141232) (lf 109960827043856)) (node (lf 6912532487) (lf 8707854109071898083468) (lf 69826438225983) (lf 1335403)) (node (lf 91277957943850287122137102) (lf 8255168603) (lf 3457321) (lf 136354743648356)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 69825364451359) (lf 3522871)) (node (lf 113261375774854) (lf 68723570810925) (lf 1117020816129196200) (lf 3285391)) (node (lf 8117414157133615939724) (lf 15503794375) (lf 17114800375) (lf 15771828248)) (node (lf 97318121808009) (lf 6510223433) (lf 3162371) (lf 109963242962996))) (node (node (lf 11074183301) (lf 1387141674136125460) (lf 17248821457) (lf 3227975)) (node (lf 29138736029715) (lf 516127) (lf 68726792429645) (lf 3424633)) (node (lf 1351717) (lf 647245) (lf 8523849851) (lf 136349911810076)) (node (lf 1925295) (lf 1728659) (lf 3178761) (lf 17047249022))) (node (node (lf 40133315338247) (lf 136901614280873) (lf 1062977070778040484) (lf 3391829)) (node (lf 99516339626131) (lf 21475344444) (lf 69826438291503) (lf 3408255)) (node (lf 125905424130181) (lf 5436448837) (lf 208915598884924) (lf 16912449566)) (node (lf 15906349229) (lf 1745049) (lf 3522847) (lf 138552693194836))) (node (node (lf 92918464454789) (lf 16845889723) (lf 9076870068535266394310) (lf 3342691)) (node (lf 1677893641) (lf 125907840344261) (lf 1007667) (lf 9664552976)) (node (lf 127004935774343) (lf 7449747535) (lf 1720444884026638398) (lf 16912449571)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 3195179) (lf 15772467302)))) (node (node (node (lf 1089541) (lf 1466419) (lf 17114603743) (lf 3350935)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 876643) (lf 3408241)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 2089207) (lf 10469228572)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 3227907) (lf 15772057652))) (node (node (lf 73735) (lf 101716973740197) (lf 13060772241828668530722) (lf 3408201)) (node (lf 15944596496389) (lf 8523341855) (lf 130307497500845) (lf 3539321)) (node (lf 55528894308389) (lf 1486246157188972620) (lf 8523833403) (lf 1335326)) (node (lf 3288703013) (lf 186922681647124) (lf 3277077) (lf 126457259802696))) (node (node (lf 22541666164741) (lf 136351858458792) (lf 1892455) (lf 3539285)) (node (lf 99516339626117) (lf 1614019) (lf 131407143362735) (lf 3539327)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 141304224653533) (lf 1597603)) (node (lf 3288719399) (lf 2040009) (lf 3309861) (lf 15033262176))) (node (node (lf 110512261177481) (lf 1548349) (lf 9076870068535266164902) (lf 3457381)) (node (lf 828750302635262088) (lf 7822338331541218279556) (lf 1666398938913718322) (lf 10200793112)) (node (lf 26940786663461) (lf 16040730831) (lf 9445881521099734106302) (lf 13087604776)) (node (lf 16040452239) (lf 139103322218701) (lf 3326251) (lf 16643981419))))) (node (node (node (node (node (lf 1161947396767268868) (lf 17047576702) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 401455) (lf 8265136760400524181660) (lf 3473717)) (node (lf 112710479093893) (lf 68723570860061) (lf 136904835915945) (lf 3457383)) (node (lf 120409073885339) (lf 43435608825863) (lf 2056419) (lf 13087473688)) (node (lf 1333091880732491784) (lf 1712209) (lf 141304359002361) (lf 126455112319016))) (node (node (lf 4630683653) (lf 12550840499) (lf 193520556818512) (lf 3506497)) (node (lf 221203) (lf 139100905906333) (lf 2056427) (lf 3539313)) (node (lf 319523) (lf 12101424440460528091144) (lf 3080313) (lf 109961632350236)) (node (lf 483373) (lf 1008921229322191048) (lf 3350935) (lf 14228676692))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 59930162274341) (lf 3195211)) (node (lf 46732801155093) (lf 69823216607263) (lf 8523735143) (lf 3416479)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 17114816699) (lf 14227767326)) (node (lf 7315365933) (lf 1728711) (lf 3408153) (lf 139651399532616))) (node (node (lf 40134926016521) (lf 4094124083) (lf 1612349146650951718) (lf 3375457)) (node (lf 2080579591) (lf 46734412161093) (lf 7449747505) (lf 92368640737296)) (node (lf 6912548903) (lf 15906611405) (lf 1139548160517701820) (lf 15301640227)) (node (lf 7449468967) (lf 1117015867118911640) (lf 3375401) (lf 126459138850916)))) (node (node (node (lf 1597573) (lf 3288670225) (lf 69825498701903) (lf 3408183)) (node (lf 96216999387271) (lf 4094009373) (lf 128108474212521) (lf 3309933)) (node (lf 86322065875085) (lf 1468229558850871302) (lf 1859763) (lf 125354526933016)) (node (lf 128104447402149) (lf 53331750395977) (lf 141304291885280) (lf 138549740404776))) (node (node (lf 13221568645) (lf 1482805) (lf 193520556818512) (lf 3293509)) (node (lf 945853788618653843) (lf 4228341791) (lf 7315693613) (lf 3252619)) (node (lf 1368227) (lf 14027399367) (lf 17249018041) (lf 126454307012636)) (node (lf 1925293) (lf 1522266157712302098) (lf 3514795) (lf 1597547))) (node (node (lf 13356032135) (lf 516135) (lf 1603340847750348836) (lf 3244369)) (node (lf 83418980840616371454885892) (lf 4228358193) (lf 8523735087) (lf 3539325)) (node (lf 125905692598437) (lf 1925339) (lf 68727732019261) (lf 876574)) (node (lf 12684992677) (lf 1843413) (lf 3522841) (lf 14227955796))) (node (node (lf 79791760605864921497911300) (lf 12685107355) (lf 131407143526567) (lf 3490145)) (node (lf 253959) (lf 55531042086981) (lf 202317387923504) (lf 116557896908816)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 1720444884832075870) (lf 1925283)) (node (lf 11879702695) (lf 14967087323) (lf 3506473) (lf 138553766936676)))) (node (node (node (lf 1335443) (lf 97318457409704) (lf 69825364353055) (lf 3391803)) (node (lf 6493974569610265067656) (lf 68723570745373) (lf 1117020815994978472) (lf 3309935)) (node (lf 8117414155484147122316) (lf 13490512007) (lf 16712130791) (lf 136349643374616)) (node (lf 128104447385737) (lf 53331750363153) (lf 3187075) (lf 116560312827956))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 9445746397716005126304) (lf 3293511)) (node (lf 46730922074131) (lf 1040447) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 29140078370853) (lf 745551) (lf 8389615707) (lf 138548935098396)) (node (lf 1532067) (lf 14698569875) (lf 3211529) (lf 116561655005256))) (node (node (lf 22541666164743) (lf 136901614280857) (lf 1044961022799544484) (lf 3424597)) (node (lf 86321931657349) (lf 175926021685296) (lf 110621361574202983892762670) (lf 3441023)) (node (lf 125906229502117) (lf 7315529805) (lf 208915598770236) (lf 17046683678)) (node (lf 15906218125) (lf 1843401) (lf 3178789) (lf 139652204838996))) (node (node (lf 110510650499205) (lf 12550824091) (lf 9076870068535266394278) (lf 3375461)) (node (lf 153933305774088) (lf 125907571875973) (lf 811091) (lf 136349106503696)) (node (lf 783718705347707014) (lf 6375989319) (lf 141304358887647) (lf 16912769148)) (node (lf 11745419407) (lf 139103322218715) (lf 3244331) (lf 136354877866086)))) (node (node (node (lf 1409359877) (lf 434227) (lf 140202833862863) (lf 3375425)) (node (lf 7674638256168252850312) (lf 139100906021021) (lf 1007723) (lf 3441009)) (node (lf 123705863938201) (lf 1646665) (lf 2023655) (lf 10940022812)) (node (lf 8560118005452542083208) (lf 114912858284177) (lf 3252619) (lf 136351522422836))) (node (node (lf 2617319431) (lf 103916265447589) (lf 15504023779) (lf 3424585)) (node (lf 29139004497941) (lf 8523341883) (lf 139104127393965) (lf 3187075)) (node (lf 55528088969221) (lf 1695949) (lf 17114833147) (lf 11274616862)) (node (lf 4094042157) (lf 1531270608053633044) (lf 3162391) (lf 13422649416))) (node (node (lf 40133852209157) (lf 136351858458776) (lf 61029808136231) (lf 3211615)) (node (lf 117110136348821) (lf 1630403) (lf 1076488969238724782) (lf 83572547584016)) (node (lf 1368103) (lf 15906513101) (lf 141304224653501) (lf 13422362659)) (node (lf 4228259887) (lf 1646745) (lf 3326245) (lf 15772418144))) (node (node (lf 7379454317793297612932) (lf 4094124085) (lf 9076870067985174806694) (lf 3539301)) (node (lf 50029725442067) (lf 8412634141899923931268) (lf 2056439) (lf 10200834072)) (node (lf 10920688686960707141640) (lf 16040714439) (lf 9445881521099733975230) (lf 109962437656616)) (node (lf 1450033) (lf 123709890863261) (lf 3457327) (lf 16644923512))))) (node (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (lf 3288703017) (lf 1826911) (lf 3506485)) (node (lf 918828891648401540) (lf 4094074925) (lf 128108608430249) (lf 3506535)) (node (lf 119859250946194) (lf 56629748359175) (lf 2056403) (lf 109961363914776)) (node (lf 97318121824421) (lf 53331750412361) (lf 141304359002337) (lf 11275165736))) (node (node (lf 4630814725) (lf 12148170899) (lf 193520556818512) (lf 3522881)) (node (lf 679955) (lf 1135011022429847708) (lf 1941613) (lf 3359091)) (node (lf 417827) (lf 1477220814650114056) (lf 3080313) (lf 116558702215196)) (node (lf 10994736881380318609442) (lf 1728595) (lf 3416479) (lf 15033983072))) (node (node (lf 9597689991) (lf 846776247694688404) (lf 1603340847750594628) (lf 3244363)) (node (lf 46731190509573) (lf 12819316910) (lf 7449927759) (lf 3441021)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 16846119099) (lf 15033171998)) (node (lf 11879686309) (lf 1827015) (lf 3424537) (lf 123159530176596))) (node (node (lf 40134926082057) (lf 8254890043) (lf 135805726957799) (lf 3408225)) (node (lf 253977) (lf 55530505183301) (lf 202317522370640) (lf 98965710602256)) (node (lf 56627600613383) (lf 14832738445) (lf 1153060608667254972) (lf 15302156388)) (node (lf 4228243471) (lf 1794139) (lf 3408169) (lf 15301697636)))) (node (node (node (lf 1204359) (lf 401425) (lf 53332689936415) (lf 3424567)) (node (lf 113809185431687) (lf 8389107757) (lf 136904835670185) (lf 3342701)) (node (lf 103914386137229) (lf 13893181639) (lf 1728691) (lf 126454038577176)) (node (lf 101716705222823) (lf 5436448841) (lf 141304291852512) (lf 139649252048936))) (node (node (lf 11074117765) (lf 33538661720085) (lf 23623114832) (lf 3342661)) (node (lf 1220629) (lf 8523341883) (lf 8389501005) (lf 3375481)) (node (lf 1466531) (lf 13490495625) (lf 1153058410315186360) (lf 10469859356)) (node (lf 1433763) (lf 1745107) (lf 3547567) (lf 16644595832))) (node (node (lf 891803995215036551) (lf 170428463464486) (lf 130307497435301) (lf 3277139)) (node (lf 86321931657363) (lf 175926021685296) (lf 7449731119) (lf 3359103)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 208915598884972) (lf 1925150)) (node (lf 11611185293) (lf 1745097) (lf 3293467) (lf 15772319828))) (node (node (lf 92918464454791) (lf 16845873339) (lf 127008828350631) (lf 3514795)) (node (lf 1252017190694174726) (lf 55531042021381) (lf 1007715) (lf 123154966773776)) (node (lf 96218610196615) (lf 5436465223) (lf 1720444884832075838) (lf 16643981347)) (node (lf 11879702671) (lf 14832853203) (lf 3522857) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 97318457409680) (lf 12913153249393756454942) (lf 3277117)) (node (lf 7674566190327676371080) (lf 95509714816837451367415836) (lf 893035) (lf 3342703)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 2040055) (lf 138548666662936)) (node (lf 6789194545579406164104) (lf 5436416017) (lf 3195139) (lf 123157382692916))) (node (node (lf 13221798021) (lf 11363464594523139899412) (lf 1859683) (lf 3342663)) (node (lf 46731190509587) (lf 4228243487) (lf 139104127590605) (lf 3473785)) (node (lf 55528357437477) (lf 876623) (lf 8389615675) (lf 139648446742556)) (node (lf 1925307) (lf 1744981) (lf 3326217) (lf 123158724870216))) (node (node (lf 40133852209159) (lf 136901614182553) (lf 1062975421309026468) (lf 3473749)) (node (lf 99516339658901) (lf 21475344432) (lf 140203773452495) (lf 3473791)) (node (lf 125906229436549) (lf 7315497029) (lf 141304224768237) (lf 11275624488)) (node (lf 8707709976289488437388) (lf 2040033) (lf 3195173) (lf 125359358771296))) (node (node (lf 92919001325701) (lf 16845856923) (lf 8781695141208057757862) (lf 3391845)) (node (lf 10805780629) (lf 125908377247941) (lf 811059) (lf 139647641436176)) (node (lf 1035923583015338118) (lf 7449731143) (lf 141304358887615) (lf 17046986878)) (node (lf 16040452263) (lf 123709890977949) (lf 3260715) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 17114587355) (lf 3408193)) (node (lf 7674638256168252833928) (lf 103915996946589) (lf 1941739) (lf 3457393)) (node (lf 123705863938193) (lf 44535120453701) (lf 2039929) (lf 92369446043676)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 3260675) (lf 138550545711156))) (node (node (lf 4764803079) (lf 101716973625493) (lf 1876069) (lf 3457353)) (node (lf 46731190542357) (lf 69823216705567) (lf 1067481769849749676) (lf 3219847)) (node (lf 29140078338053) (lf 1679555) (lf 16980599003) (lf 12080021534)) (node (lf 7315267629) (lf 186922681532436) (lf 3211543) (lf 15772221512))) (node (node (lf 40134925950981) (lf 136351858360472) (lf 1612349146651181126) (lf 3244383)) (node (lf 7822122132367603810436) (lf 1728707) (lf 1144045712696787118) (lf 85771570872336)) (node (lf 3154452519) (lf 14832738501) (lf 1153060609606910172) (lf 13423108168)) (node (lf 7449485359) (lf 2039961) (lf 3211559) (lf 136354475212896))) (node (node (lf 9887797121270329483268) (lf 4094124061) (lf 136904835916005) (lf 3359079)) (node (lf 10404369013426366930962) (lf 8412670172895966150788) (lf 2023651) (lf 10939990040)) (node (lf 1333091880732508196) (lf 16040845519) (lf 9445881521099197104318) (lf 116559507521576)) (node (lf 3288719401) (lf 139103322218653) (lf 3375413) (lf 16912449643))))) (node (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (lf 401453) (lf 69825498701915) (lf 3522869)) (node (lf 918828892453707908) (lf 4094074909) (lf 136904835899593) (lf 3539303)) (node (lf 1286173) (lf 56630151012359) (lf 2056371) (lf 116558433779736)) (node (lf 101716168335525) (lf 5436465225) (lf 141304358969569) (lf 15771959336))) (node (node (lf 10000343173) (lf 12550824083) (lf 23623114846) (lf 3547567)) (node (lf 12013756563) (lf 1564735) (lf 8389501029) (lf 3391859)) (node (lf 811043) (lf 1477224663142154248) (lf 3080313) (lf 123155772080156)) (node (lf 1433773) (lf 6107603027) (lf 3449251) (lf 15302418532))) (node (node (lf 11208302727) (lf 846777897163456660) (lf 1603340847750594596) (lf 3293515)) (node (lf 46732801187861) (lf 17047216314) (lf 7449927727) (lf 3473789)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 9372081034554964132026) (lf 15301640222)) (node (lf 12685025453) (lf 2023623) (lf 3473689) (lf 125358553464916))) (node (node (lf 79790579942186610048679940) (lf 94905178124558541550665754) (lf 128108608413863) (lf 3440993)) (node (lf 204807) (lf 55531042054213) (lf 202317522370608) (lf 13087408144)) (node (lf 6912598055) (lf 15906480269) (lf 2089087) (lf 15436374118)) (node (lf 7449600047) (lf 6376087635) (lf 3424553) (lf 15772450916)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 69825498701855) (lf 3473719)) (node (lf 113811198713999) (lf 8389107741) (lf 1117020816129425608) (lf 3211631)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 1126035161941164210) (lf 10201423896)) (node (lf 101716705222821) (lf 6510223437) (lf 141304157634784) (lf 13087703092))) (node (node (lf 13221601413) (lf 1387141674136125476) (lf 17248821471) (lf 3211591)) (node (lf 15944596496403) (lf 516143) (lf 8389500973) (lf 3408249)) (node (lf 1859747) (lf 8560226109437932765320) (lf 2056315) (lf 15771861020)) (node (lf 1532079) (lf 1794259) (lf 3383707) (lf 16913031292))) (node (node (lf 1122313) (lf 101716973658265) (lf 1062977070778040516) (lf 3375445)) (node (lf 99516071190675) (lf 175926021685296) (lf 69826438291535) (lf 3383707)) (node (lf 125906229469349) (lf 1679437) (lf 1711436586065690684) (lf 16643981342)) (node (lf 15906218149) (lf 2040021) (lf 3522845) (lf 136353669906516))) (node (node (lf 92919001325703) (lf 12819325107) (lf 131407143297191) (lf 3539297)) (node (lf 1253401) (lf 11953940561512800755716) (lf 1007699) (lf 125353990062096)) (node (lf 127005338443943) (lf 6376005711) (lf 1720444884831944766) (lf 16644333688)) (node (lf 16040468655) (lf 16846119067) (lf 3162411) (lf 15435915366)))) (node (node (node (lf 873787397950718084) (lf 97318457376912) (lf 12913288357382577569822) (lf 3326269)) (node (lf 7674638247921714299016) (lf 103916399665309) (lf 909419) (lf 3375473)) (node (lf 10551960982613777399822) (lf 15503777927) (lf 17114783975) (lf 139648178307096)) (node (lf 8560118009301034123428) (lf 6510223377) (lf 3219847) (lf 125356405981236))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 6913040483) (lf 3375433)) (node (lf 46732801122323) (lf 8523341871) (lf 139104127590573) (lf 3506553)) (node (lf 29139809902597) (lf 876635) (lf 8523833435) (lf 286750)) (node (lf 1053944579064430754) (lf 186922681647172) (lf 3293453) (lf 125357748158536))) (node (node (lf 40134925950983) (lf 101716906541208) (lf 1062977070777794724) (lf 3490133)) (node (lf 99516071190661) (lf 21475328048) (lf 140203773452463) (lf 3506559)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 141304224768189) (lf 12080930868)) (node (lf 1433647) (lf 1843353) (lf 3227941) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 9224227824150620029082) (lf 9076843046387410583718) (lf 3424613)) (node (lf 12416393365) (lf 125907840311429) (lf 679987) (lf 85772107743256)) (node (lf 1384489) (lf 7449862223) (lf 9445881521099734106334) (lf 98967321215016)) (node (lf 16040583343) (lf 139103053766813) (lf 3309867) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 483379) (lf 17114587343) (lf 3440961)) (node (lf 1204243) (lf 139100905971885) (lf 1958123) (lf 3482023)) (node (lf 123156108116120) (lf 44535120437257) (lf 3080313) (lf 98966515908636)) (node (lf 8560118009301034107016) (lf 114912724066449) (lf 3293443) (lf 139650057355316))) (node (node (lf 319495) (lf 846777897163571364) (lf 59930162520101) (lf 3490121)) (node (lf 29138736029701) (lf 8523341871) (lf 1135037413930401964) (lf 3375485)) (node (lf 55528894341157) (lf 1794253) (lf 16980598971) (lf 1597470)) (node (lf 4094009381) (lf 14295802005) (lf 3277079) (lf 136352864600136))) (node (node (lf 22541666230281) (lf 1531963) (lf 1612349146651181094) (lf 3318163)) (node (lf 2080579603) (lf 1859779) (lf 7449976913) (lf 9663922192)) (node (lf 56628003282983) (lf 15906480325) (lf 1153060609606910140) (lf 14228414548)) (node (lf 4228243495) (lf 16711950537) (lf 3309863) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 8389107771) (lf 128108608659657) (lf 3408231)) (node (lf 102814874558611) (lf 1630279) (lf 2023635) (lf 92369177608216)) (node (lf 1333088032240467976) (lf 16040714383) (lf 9445881518900173848766) (lf 123156577386536)) (node (lf 3288719401) (lf 139103053717661) (lf 3391797) (lf 16913358972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a405c2b105a1 0x203e2e2880d8d66 0x204606c814d048d 0xeda409c5310add) (w 0x15ba40ac54d09de 0x1b0c33a481789de 0x21240dc6991033 0x30c118408586c2)) (q (w 0x182240fc21b103b 0x208e2e088218d9e 0x1994412c6c30d81 0x14c02c8002904f) (w 0x20ae261856c9053 0x13fe27f85050aed 0x43c08a826b0209 0x20b629d855c84d7))) (q (q (w 0x1afc417c6cf0d99 0x153441286989063 0x2ec118483389ca 0x7c40ba4835850e) (w 0x20b62c1882c906f 0x1ab241cc43708b9 0x20ee29186cd0d9e 0x190a41ec6c30c39)) (q (w 0x14ec2b0483f8d7a 0x1b3436786629083 0x13e2422c42b1087 0x1e22352c5af0d4a) (w 0x1802423c24f04a6 0xf6c3da48498d66 0x20842fe484b87ae 0x213e2798448909b)))) (q (q (q (w 0x1994428c6c30ca1 0x2156188847690a7 0x188c42bc66d0cd5 0x17fa42dc42b10b3) (w 0xb36166885d907a 0x194a42fc6650851 0x214c21248618d66 0x9543cd4425877a)) (q (w 0x157a423c8470eee 0xacc2b748638a76 0x219e367861a90cb 0x186a434c5851081) (w 0xb54126886b9042 0x21be0a481b690db 0x7860f281e10499 0x8ca0f2c6090499))) (q (q (w 0x160c3e148718436 0x1b3c34b48738f82 0x21de43582d490eb 0x19ac29185ab0d6d) (w 0x17dc32f86468cd7 0x90243cc1a50672 0x168c2fc487b844a 0x1b0c35745f9834a)) (q (w 0x21fe291887d8bfe 0x1994216488190e2 0x221615085609107 0xb52443c2a705a9) (w 0x222e215888990b2 0x5a446c6c30bfd 0x18123d6c76f0f5a 0xeec11986570cda))))) (q (q (q (q (w 0xf6c1ee87be911f 0x19e434f86549123 0x225622483bb1127 0x1c2a44bc8530859) (w 0x219c3664899894e 0x226e44b83bc90cf 0x227628885830a59 0x1d1244fc2510a59)) (q (w 0x12942b2411b8236 0x228e35986b09143 0x229e29088a58c3e 0x214435748a985aa) (w 0x19f6367867c9157 0x14dc2b748ad8ce6 0x22c629e83f0915f 0xeea459c3f70699))) (q (q (w 0x17dc0d248b589ee 0x21d643a86cc8bef 0xfc245bc3fd1109 0x20aa080c3b30202) (w 0x169430543b390ce 0x1ce439f80169173 0x21ae43582d08e7f 0x212611888490d89)) (q (w 0x154a45dc6b30d89 0x82416b48bd894e 0xacc104886c917f 0x230e159824c9183) (w 0x21ae159886b0499 0x129425384510e15 0x231e40586f8918b 0xb4441ec83d0d81)))) (q (q (q (w 0xb5a465c5531193 0x1acc30f48cd841a 0xac43a148cf8bce 0x234e1af84be91a3) (w 0x21aa46ac5450a1d 0x13dc11848d7850e 0x236e09888c491b3 0x13aa46ec2b10df1)) (q (w 0xe44104817d11b6 0x169c2d485e70d3a 0x236e30f86210b53 0x1be246fc2b905a9) (w 0x1acc31d48e18572 0x15da472c66711c7 0x1acc30648e78a76 0x15bc12686d30c1b))) (q (q (w 0x23ae03186da91d3 0x17cc476c6ab0b31 0x73c25f48ef8006 0x67a478c44f08a6) (w 0x23ce25f81c9039e 0x6da07fc0ff0225 0x1acc2f348f5853e 0xa6614c88f491ef)) (q (w 0xce400188ed0c89 0x10b4413855091db 0x21be437824291eb 0x111a47cc21b045d) (w 0x225c1db48fb89da 0x19443618638912f 0x23fe1db88fd8642 0x114438582e7112d)))))) (q (q (q (q (q (w 0x85c10a81850392 0x1bda0c2c1eb0722 0xfc438083f711ae 0x8440db82730446) (w 0x1c5c388815b0256 0x14f428782190b06 0x7ac23683af0a26 0x4ac0f5818502e6)) (q (w 0xf3c38384670096 0xacc436418588da 0x8640ad88c0842f 0x5c080808690db) (w 0x113c0a8814b0ab2 0x13c385809708a6 0xc8419382e105ce 0x225e29e82ff05b6))) (q (q (w 0x18dc0f2c5af03c9 0x1bfc15988971183 0x12c0ad812b10da 0x8641c8846d08ce) (w 0x225e0ad821690db 0x103c37c49018432 0x1b6c10689009207 0xf3c383818510da)) (q (w 0x14f428785830e2e 0xc541a683af0a26 0x61623682db0e22 0x113a436c9030855) (w 0xb9c3858901896a 0xacc16a490585c2 0x242625a8450920f 0x89c485c53f0a1d)))) (q (q (q (w 0x52c00b81b7121b 0x12d4227845105ee 0x244627a824c921f 0xeda489c21b0499) (w 0x23fa48ac5a50ca2 0x1c1c482839105fe 0x614233846d079e 0x169c333886c830b)) (q (w 0xe8c48283210c76 0x119c21082ff030a 0xc6c1e7870708da 0xe442c18717062a) (w 0xa6c15181b6830b 0xa8e20088b28537 0x614436c1f30121 0x15ba0c2c3150096))) (q (q (w 0x103c21588b39086 0x238647086f911ff 0x1c5a47fc2b911fd 0x2386277839111c2) (w 0x23822d0c5a30b41 0x234a0c2c1850b06 0x11440cf84530392 0x143a2d1c251029e)) (q (w 0x6a42c582290a82 0xebc17c8007097e 0x23862d1834d11e2 0x89c28785430b15) (w 0x54448bc0170786 0x12e41af81b708a6 0x4ac21082db11c2 0x245c0db49198096))))) (q (q (q (q (w 0x114448bc14b02a2 0x4ac21082db1232 0x226a48cc7110096 0x245c229491b815a) (w 0xb6c17082e70e16 0x1c44025812b0842 0x62448c870a922f 0x13bc2a688c5094e)) (q (w 0x169432886c1076e 0xbfc48b83210c72 0x62638387150636 0x23161db84f70499) (w 0xedc48bc4f30889 0x24662d286510cea 0x144c0b783910311 0xf3c18a846d08ce))) (q (q (w 0x199c2d486688313 0x56c1c88715085a 0x62437f846d08ce 0xb842274185830a) (w 0x16a611c82568313 0x6160c283110e09 0x5c43dc0d110f5 0x4e40be48119022)) (q (w 0x247e298854c923b 0x612490c2b31225 0x114c3854185878a 0x249629e850e9247) (w 0x6da493c0c70771 0x14f429f834d0976 0xa8c14d85650ac2 0x82446d82d48547)))) (q (q (q (w 0x23a246dc2b30e0a 0x143c10c88e99206 0xacc47449298a7a 0x1b34481856e91d3) (w 0x13dc1db864f0b5e 0x24a41a6890511d2 0x248a474c2b30e22 0x24161db82e105ce)) (q (w 0x182411c85af0c9e 0x13c4297824d0a1e 0xb6c15988e909de 0x94437f88db0e2a) (w 0x1c1c236815b0e02 0xc443828315079e 0x119c289852d0786 0xa8c37b48db830a))) (q (q (w 0x1c4414482870e2a 0x4ac12b816f10d6 0xb6c10d822b02b6 0x119c289852d062a) (w 0x236e38b88db030a 0x1534474c8270859 0xa2435f85509247 0x94430487010b5e)) (q (w 0xa9c0f88173049a 0x13dc29683c50afe 0x12c0ad812b09de 0x169c32989049253) (w 0x15dc29785510d8a 0xa2418883c50e0a 0x11b412881870e02 0xf3c38388db1252))))))) (q (q (q (q (q (q (w 0x119c289852d08de 0xf142bf4905830a 0x4ac0b981f11253 0x236c482892b8096) (w 0x24160c2851308de 0x109c496c85905a1 0x24c61e28576925f 0x241438a49338a76)) (q (w 0x144c0c288db1266 0xa24118418588de 0x8c442e82d091b7 0x30c10d828910bb) (w 0x182448949058f2e 0x10b249ac6bf0b5e 0x24e63c889378722 0x169433289350622))) (q (q (w 0x114448249358d82 0x24d42a684a5094e 0x113c1448796920b 0x15342a884a5094e) (w 0xb141388930926b 0xb52138c92903e2 0x144c13849318412 0x6340b9427188de)) (q (w 0x150c0db418d83d6 0x86c144886a9277 0x17ac1048180927b 0xe44193863f0b56) (w 0x153a4a0c065127f 0x19b431f4943895e 0x153a4a3c5eb128b 0x24f43c9494989c2)))) (q (q (q (w 0x172a3c9c15b04a2 0x24f607985cb8b5a 0x1940ad82ff127d 0x1ecc3c9877d127f) (w 0x61418883cf0fa6 0x119c289852d04e2 0x252e17383b68f27 0x10b24a6c0bd0e3d)) (q (w 0x2546332894f8706 0x14b40c382b31209 0x56c289879f0a62 0x1b12482c46d08ce) (w 0x15341de895390c2 0x114422984a505c2 0x154427783b892ab 0x16ac362865712af))) (q (q (w 0x16ae30086050b4e 0x18060618289103e 0x119c289889f120a 0x166c2cc80028c0b) (w 0x4e44aa87ec8caf 0x8c411b84f10262 0xee2482c2890b56 0x1b1427b85a70ca6)) (q (w 0x16ae2d585510462 0x11b423389050f19 0x61406182710c0a 0xa242d549058f26) (w 0x14c43c981850186 0x129c2a645ab920a 0x151c1f780aa920b 0x8f40aa850f002e))))) (q (q (q (q (w 0x2ae0d881af0472 0x1524095817304ae 0x25043c042398a5a 0x248a1f7c15b047b) (w 0x1e342988391094e 0x13cc25384449247 0x16943288675076e 0x194192863912ab)) (q (w 0xfbc173892312b3 0x129411c845087df 0x2052491c5310a9a 0x114422984a505c2) (w 0x248c3cf81730156 0x152409586510d82 0x1144469845292b7 0x5cc11c81a70362))) (q (q (w 0x1524025812b05b6 0xfbc23685130786 0x61413887930c0a 0x1e4211cc2ff08ce) (w 0x129c3db43ef8622 0x257611c831111a7 0x1dec4afc2b31261 0x169430e831112c3)) (q (w 0x14c44ae854d0d82 0x9c43c986050472 0xc443e1495d830a 0x9c411c895d12c7) (w 0x231632988c492bb 0x114c2d3860b05c2 0x2ac15986c50b4a 0x5cc1e1892312b6)))) (q (q (q (w 0x14b44ae896307de 0x1e4c30285ab0472 0x4ac28982db04e2 0x11b4233804b02b6) (w 0x2312055c549030a 0x1b142d785a70c12 0xebc46a42398d7e 0x1e44173879684e3)) (q (w 0x16ae170845307df 0xef2302c1fb05a9 0x20342f34793815a 0x16b42f6480d885a) (w 0x18462d686108bdb 0xc8a460c2b31181 0x5a462c42d11ca 0x5bc0db48d5844a))) (q (q (w 0x1524210858a9247 0xc9a055c5670156 0x2576032895b8722 0x181a4b1c0c310e1) (w 0xba43db45ad8b5a 0x23bc0d2460785da 0xac1af82f891df 0x53c2d1845108a6)) (q (w 0x151c0d7817292cb 0xec4112833f0a1e 0x114401a801705f2 0x12c09582db089e) (w 0x259e472842c8a8f 0x17c1cb880d02f5 0x5ee4a086e90412 0x1b8c1c880611189)))))) (q (q (q (q (q (w 0x7ac04b817b0ef6 0x151c2a181b703e6 0xd041ab83610a1e 0xbe403d83b1044a) (w 0x4c40a78153002e 0x113c22882e1006a 0x56c09582ff05b6 0xe443bd43578096)) (q (w 0x7ac04b817b085a 0x6dc1b3835b03e6 0x56c0958543097e 0x25743c6417b893a) (w 0x18e4332817b0f86 0x14bc2a686c10b4a 0x1ec1d882250a1e 0x4c40a98155002e))) (q (q (w 0x12c09582ff05b6 0x12fa0bdc4a50a92 0x114c1af8173034e 0xd5c24e896502f6) (w 0x1524025812b05b6 0xd5e300877682f7 0xd5c4a086010f21 0x150c113850e8a8f)) (q (w 0xb8427789348eef 0x1b04328889b0772 0x203621686650b4a 0x6dc00b827901fd) (w 0x5441b183670aa6 0x114c47884a5039e 0xc8a07fc549089e 0x1c7c07f82e101e2)))) (q (q (q (w 0x18ec40680ad017a 0x199c2d285a70d82 0x1e641c8842d0cca 0x4ac16d86010f22) (w 0xbfc0ad85470096 0x2ac0bd854702de 0x119c0ad851305fe 0xc441da818508da)) (q (w 0xb9c47e83bc81ff 0x5ee3e187ed0722 0x226a191c6010309 0x17cc0d245478722) (w 0x1664157859b0be7 0x56c02a8003049a 0xb9c3f287630c0e 0x15440e1827f01e6))) (q (q (w 0x13bc27b83a90a9a 0x194436085c50772 0x16bc2d285a70c12 0x10b433186650cce) (w 0x160238fc3911136 0x13c4297824d054e 0x169c30486c50a9a 0x194e32786530b5e)) (q (w 0x1d8e2a689530771 0x1afc1dc84ef0a99 0x13dc3b1464f8c9e 0x1014329476389e2) (w 0x19442d28665084e 0x23b2406c15b0a26 0x3cc21680390712 0x1b042d285c30cca))))) (q (q (q (q (w 0x13bc1d383a90a9a 0xef41dc860705d6 0x129c3ad87bb101a 0xbfc0bd871f0f6e) (w 0x11120bdc31108de 0x191419c460789da 0x614055817a8e3f 0xa5c0db417b81fe)) (q (w 0x53446a429d853a 0x154a406c2470482 0x129c465483d907a 0x200c3f38581054e) (w 0x129c11c8552918b 0x1c8c2c082e7054e 0x231414e87350e52 0x9b4437423984f2))) (q (q (w 0x203411c84a30a0e 0xb6c0b78251078a 0x12c0ad812b0a26 0x154211cc31108de) (w 0x194436083b709de 0x79c269426d8b4a 0x187434c82d509ce 0x14cc2a686c10b4a)) (q (w 0x1a3c1c4838f0672 0x166c32285950b2e 0x1a7c34e45978b32 0x13ac347c6690c8b) (w 0x10142c0469d885a 0xb54213852f054e 0x1b0430f86670a9a 0x17942f385a50b4e)))) (q (q (q (w 0x1a742cb88290302 0x1d6c3bd88d30412 0x259c4ad45978f76 0xc822f3c0650722) (w 0xb9c3adc42d11ca 0x179c3c0886f8722 0x56c28984590b2e 0x1e3417389588b2f)) (q (w 0x8e42cb87c30fda 0x2b4188846f05fe 0x1d6a11cc0bd0166 0x8e43c883ef0722) (w 0x3fc191817b0156 0x2ae188818505fe 0x1fb207fc2e70641 0x21ca0bdc7eb0b06))) (q (q (w 0x1f020bdc17b10de 0x1faa11cc7c31266 0xc8e17f893310de 0x8e4191886f0fd9) (w 0xb120bdc2ff02f6 0xe4407f43238352 0x179e07287508b2f 0x30c3cf82511019)) (q (w 0x3943a94873815a 0x11bc289817a918b 0x12e4228417b8622 0x150c0c3834d036e) (w 0x7c42bb81730a82 0xb6c2968929078a 0x238225cc04b0256 0x114c1af82f90056)))))))) (q (q (q (q (q (q (q (w 0x1ddc0db48cb88a2 0x232c0a8814b002e 0x25043c5816f0786 0x1f043ff88090972) (w 0x108428982ff05b6 0x119c025815b0256 0xc54188846d08de 0x6dc1d8890c8eef)) (q (w 0x232e0a8814b002e 0x156c17088731135 0x5bc465845108a6 0x1f0c1c889410f1a) (w 0xbfc16d85831006 0x12c0ad812b0a26 0x1ddc188846d08ce 0x151a439c3b502f6))) (q (q (w 0x1e7c22980c305c2 0x144c296889f030e 0x17fc36185c28f3f 0x1e7c49f878c91a7) (w 0x1ddc43982391266 0x11bc233851302f6 0x5ee18883b508da 0x159411d81cb02ad)) (q (w 0x113c01a82f906ba 0x8ee0c385a88473 0x8f211cc4b50471 0xd3411c82ff10de) (w 0x8ec287853d0946 0xed40ad812b05b6 0x258211cc52d030e 0x1dec104817d119e)))) (q (q (q (w 0x14b41e181870472 0x11b4233815b0a26 0x2ac0bd83150622 0x24720c3c131030a) (w 0x22d411942398412 0x1cea11dc5ff0ca2 0x14ac0c3423d91fe 0x1dde05e87228b53)) (q (w 0x258430f860d1185 0x143c3cfc2190c1b 0x1e7a439c15b0aaa 0x6240ac479f82b6) (w 0x90405680310776 0x86c2d287910ca2 0x18340d3861d09ee 0x143c2ab817312c2))) (q (q (w 0x4ac28988730f3e 0x14bc11e403182b6 0x103c39d41898a1e 0x198c306c42b047b) (w 0x86412686090b5e 0x6260ad82b30312 0x62203dc02900f5 0xe440ad82ff1282)) (q (w 0x16a428983c30062 0xc44055817b030e 0x12c233846d030a 0x61e0e582408063) (w 0x524112890b036d 0x244c45c823a8313 0x13d446141cb8186 0x169430486750892))))) (q (q (q (q (w 0x3fc31b86390b5e 0x1e5c15981ca8477 0x213446141cb8476 0xfbc11dc21b12c6) (w 0x72e1c8815b0396 0x113a11dc23b0f21 0x232c1a0849d05f2 0x56c0e5823a87df)) (q (w 0x624251850e8397 0x5c1f781cb044a 0x4ac28982ff05b6 0xed423684670096) (w 0x6260b781310622 0x6240a681510395 0xbfc09883c30062 0x614055817b0622))) (q (q (w 0x62606182328063 0x72e11f85570a1d 0x56c11dc27910d5 0x155e43b88c287df) (w 0x20340fd8027033d 0x4ac16d83ef112e 0x86411280170096 0x12c09582db0396)) (q (w 0x72e34f863c804f 0x199c49b43ef8b8e 0x1e422d4c5c50b4e 0x16bc30485a91242) (w 0x30c4a645a98b82 0x18f42d480f28c7b 0x29e05382288b53 0xe4407f821b1181)))) (q (q (q (w 0x19d637486ef0dca 0x16a414d807f03a9 0x1b96108819f009e 0x155e15981fb0aad) (w 0x89c00b8071033e 0x6dc29f850f0432 0x25a372c2db0dca 0xd9c1ad80710aae)) (q (w 0x6a411384bd002e 0x1c610c815b0256 0x29c25d83f10699 0x15542878071036e) (w 0x4ac16d86e50ab2 0x244236846702b6 0x6da038c04b02de 0x12dc1f8850f04e6))) (q (q (w 0x11441a685590aaa 0x1c433a435b921e 0xb6c025815b06b6 0x119c236816f004e) (w 0x1d32038c2ff0256 0x1c603884bb81ca 0x15563cc821b042d 0x1e5c2d3863b01fd)) (q (w 0xb5410d861f0f22 0x3ca2abc2b3042e 0xd6c2ab43ef87de 0x1c410683970aaa) (w 0xb6c1e283c3004e 0x12c0ad812b05fe 0x5bc18a831108da 0x512013c51308ce)))))) (q (q (q (q (q (w 0x16c42e9806b0b2e 0x48400185910b26 0x17f431b80f30312 0x81c10685af0b82) (w 0x85c07080e70c12 0xacc061821b1226 0xd6e072873c80e3 0x21922aac091012d)) (q (w 0x182436688c309e2 0x10ac33185578b5e 0xc429580268b4f 0x9e0c280ab02f6) (w 0xa8c10d88d70e45 0x56c09587bd0f22 0x16ae2d5889a8b5f 0x16ac2d4805b00e1))) (q (q (w 0x8ea038c3910c7a 0x128c3cc855f0436 0x16bc03882a3093a 0x5dc0b78027113e) (w 0x4ac28982ff05b6 0xc44236846702b6 0x614055817b062a 0x8f42d340278062)) (q (w 0x56c1c882ff1282 0x9c0c280ab02f6 0x1941f7895a804f 0x1c6407842c8063) (w 0x1664414423b81e6 0x12dc22842a38b36 0x1666072874087df 0x9e0c28311004e)))) (q (q (q (w 0x30c489882301e5 0x230c278856e8b37 0x164c2c880028b4f 0x164e12888108b23) (w 0xa1413d820311dd 0x85c02a805b01c2 0x1e7410d859b10d6 0xacc296878b04a2)) (q (w 0x144c17f858b1282 0x159c233815b0842 0x1dc43fe83110f82 0x614055802702f6) (w 0x169432883b8804f 0x5ee15887508157 0x24ea2cdc69f0bd1 0x1acc2e245a98946))) (q (q (w 0x15e22d7c61f0b57 0x4ac0c645c58a76 0x17f602d80f2831b 0x12c31bc12b02e5) (w 0x5bc14e85928ca3 0x3943a145938256 0x1b9646882d48ceb 0x16962d286c10a99)) (q (w 0x3ca360c2890a9d 0x19d40c246ef817e 0xac438c4027804e 0x1dc649e866e830b) (w 0xe8a013c3cf004d 0x464049809b0102 0x1e4642c842c8747 0x1b3c2f1479785aa))))) (q (q (q (q (w 0xf7401346098c12 0x1e7e1588752804f 0x143a406c2b11225 0x196a13ac27504e6) (w 0x105c407c339107e 0x5cc12a852c9023 0x20a629888649047 0x208a1f0c3e10fc1)) (q (w 0x4ac1f0892903e2 0x3943a243e18096 0x153a41fc4191047 0x86c06182891092) (w 0x1f143ef87d5094e 0x14bc25c83d50f2a 0xf3c41f85770946 0xf5438444b99266))) (q (q (w 0x227c18a84b9107f 0x11b423385131256 0x1f8225cc02708de 0xf8425c884987aa) (w 0x144c233846f004e 0x1a7c2e380f287c3 0x212225cc1810bd2 0xd7c22845e9804e)) (q (w 0x6044a383249093 0x1142426c06505ce 0xf3c3e24859894a 0x25a439c0270186) (w 0x113c376807b06ce 0xb841c1839508a6 0x19b431f8325064e 0x6041a687d50bd6)))) (q (q (q (w 0x1f140328541109a 0xf141e787b50b02 0xb6c17f85130622 0x119c38481770fb6) (w 0xf74104846f08da 0x7c40f981eb062a 0x4ac0bb815b02e6 0xf842f485870096)) (q (w 0x194c1de407b804e 0x2f41e284a705ce 0x25943e287270faa 0x144c0ad83cf0b26) (w 0x11b4233804b05b6 0x160c3ef87db08de 0xc443da807b0efe 0x9c1f085e90b0e))) (q (q (w 0x161c405874480f7 0x8c42ff86c30c3a 0x1e54144821b10e6 0x161c2c187df00f6) (w 0x1ee01383e10bd2 0x9c03d83dd0e11 0x1ee1f085e90b0e 0x1d120b9c6cf0ce5)) (q (w 0x13d422341f3901a 0xf8603284b8864f 0x8fa233c0650301 0x7242af8507038a) (w 0x11b6261856a838b 0x1b4a0b9c1730d99 0x10ec23b44b98d66 0x6da2c9c51308fa))))))) (q (q (q (q (q (q (w 0x22ec33b45e989ae 0xb9c42783ba8bff 0x19402f86e88ca7 0x1a1633686848d9b) (w 0x18fa367c2e108a9 0x4c4123463f8d0a 0xdee1bd84dc8d0b 0x1172426c6b30d35)) (q (w 0x1acc33b487389da 0x21de44984448cef 0x1a0a25cc4b90d01 0x129c2a746838d3e) (w 0x130417f847a9127 0x19e634f8678912f 0x18ea45cc0d5048d 0x18ee19484eb109a))) (q (q (w 0x154445dc8bb0d61 0x232e29888c18a3e 0xee2468c0ad0d09 0x8fa455c51f1156) (w 0x142c12148d58a16 0x238628d847a91af 0xca22d0c5a10005 0x6bc15248e580c6)) (q (w 0x219e433857091fb 0x90a47fc43708bd 0x21343584187830e 0x213626184e68d63) (w 0x1602342c2790d09 0x189c312490b8982 0x243e29885508c4b 0x36006800501b9)))) (q (q (q (w 0x174206ec6b30d01 0xae445445d18c4e 0x1fd4147872a8d03 0x1f041478722923b) (w 0x15f427d857e9253 0x1f0417387ea89f7 0xb40e681588afb 0x2160178084805b)) (q (w 0xb20e6c04910d9 0x4b4114402d8252 0x136e24f84da8453 0xbf218cc2db0631) (w 0xb6417c42fd85b2 0xbee16c82fa85f3 0x13720bac12b02e9 0x127425e44dd893e))) (q (q (w 0x12fe24e84be897b 0x55a0acc12902b1 0x4ac41b41578252 0x29e13980a68aff) (w 0x12ca139c49f06f5 0x48c0b5437b892a 0x50e090814282d7 0x10e2259c49709a5)) (q (w 0x4840a244398932 0x51e0908146828b 0x23ca0e2c29f0389 0x167c00144d3893a) (w 0x16562ca80028b3f 0x692001c59d0005 0x17c40d2459d8bde 0x6962fa81a48bdf))))) (q (q (q (q (w 0x99a0f4c5fb03d1 0x190419c42678c26 0x17d632183388be3 0xce22fdc6470671) (w 0x19341d543398c92 0x10e633884388757 0x13e2309c6a709f1 0x1b0c13344f98d52)) (q (w 0x184e361861284cf 0x13e20f4c69f03d1 0x19b42e444f98d66 0x173e31385ce8b93) (w 0x16722ddc6bb0b75 0x1aec2f8459d8d76 0x175635e85d48be3 0x17ba2cac6bd0b29))) (q (q (w 0x1af42fa45ef8d7a 0x175e35585d68beb 0x18c2313c6ab0c51 0x1a4400146298d56) (w 0x69634881a48007 0x17322dbc65f0b6d 0x197c31545cd8cbe 0x18c632f86328c57)) (q (w 0x17ea2cfc65f0b3d 0x18642ed45fb8cbe 0x178630c85e08bb7 0x185a2dac6190b69) (w 0xd0c00b46178c32 0xb7616e80168687 0x5a16cc2d9002d 0xb6c00b46198f56)))) (q (q (q (w 0xb7e16f801685b7 0x5a19ec33d002d 0x1de400b43498692 0x19063d380168c67) (w 0x5a321c7a1002d 0x1ebc00b46478f46 0x19363d880168c93 0x5a32fc7a9002d)) (q (w 0x1e9400b466d8e06 0x1a463c780168ce3 0x5a34fc6e7002d 0x541a640178e42) (w 0x1a9e3ac834c802b 0xd32005c00b0699 0x1dac35340118022 0x29e09680a6869b))) (q (q (w 0xb7a30cc7690c31 0x49c21c42df825e 0x10e63aa8632824f 0x190a319c7650c81) (w 0x1d7c32346418eba 0x191e3b986488c87 0x197a324c7750c99 0x1bf4336464d8ece)) (q (w 0x19b63b086708cbf 0x1a7a338c7570d21 0x1c6c00b46918dc2 0x168e24485a2802f) (w 0x1eb234fc8a705ad 0x1fec0058011002a 0x19dc193822e8d4f 0x153c36586c50b5a)))))) (q (q (q (q (q (w 0x8c2193c139094e 0x1aa610d852110fa 0x1aae29188a505a1 0x7dc16246b38572) (w 0x1aee29d88e70af6 0x1af63f682e70f85 0x202a361c20d1151 0xac43a046e1914e)) (q (w 0x180c33c84468dcf 0x4e4193822f09da 0x3943a74703894e 0xc9c27887028e43) (w 0x1c0e29c8864864f 0x129c3acc83d05ad 0x13b42a6475d8412 0x1dae40c8825088e))) (q (q (w 0x17cc32b80df0e9d 0x60c0ef80590076 0x18742f282d502fa 0x824253876d0ed6) (w 0x1fe43ae827f051a 0xea41d388ec8ebb 0x139c0f385f88ef3 0x1894322833905aa)) (q (w 0x195632c86550a66 0xca23c7c0bd0779 0x2f444d47a18722 0x154c41389368f47) (w 0x1e9e4b383288f4b 0x1ea6254838f0d39 0x4d40ef826110f1 0x60416b82d5074e)))) (q (q (q (w 0x166c30f83b90306 0x170c2e385ab10a2 0x4c422447ab81e6 0xedc05684f3048e) (w 0x214440c87af877a 0x209e02987788f63 0x1de41dc86550d49 0x1d8c3d5805900a6)) (q (w 0x193e25382090c9e 0x8c232ac4050791 0x1d8e4468851116a 0x57e0af816511dd) (w 0x5f20b2c53b0af5 0x82437247ab82b6 0x20de07086568dcb 0x1b9241ec3110791))) (q (q (w 0x1b9629386b90c4a 0x101c457486d8f9e 0xe241c78338914b 0x23ce45285a111db) (w 0x12f4495c5070ac5 0xb403f8081048a 0x12a42724933822a 0x24ee05c80f2926b)) (q (w 0x109a49ec16311fd 0x92c0c0493f8812 0x125424b84e69283 0x48c090817c929b) (w 0x25062f689408243 0x3cc1dc8059104d 0x1a2c1bd4827817a 0x39c2d049598bf6))))) (q (q (q (q (w 0x257607980c10166 0x258602c80530b41 0xce24aec0e112ba 0x210c21349658816) (w 0x16824b3c407114a 0x60409d816101c2 0x258607089610306 0x484293859b0d69)) (q (w 0x1ac429349698eda 0x109a358c7f9129a 0x14640b2496b880e 0x924220861292db) (w 0x12f2124c1830302 0x205c1dc496f86c6 0x19943318851105e 0x3c41244971884e))) (q (q (w 0xedc1f480c105de 0x23b41d384270772 0x17b42e5895d0c5a 0x215c35788510d72) (w 0xe3c1c885270d6e 0x215c3588969085a 0x3c643685270d6e 0x1d3a124c2b10e9d)) (q (w 0x215c4ae88ed127e 0xb5430f86230b56 0x18b63fc876d0492 0x1e5a358c8570859) (w 0x18b6316895d8492 0x185614a81a50c29 0x3c643680f10c59 0xf0449981d30109)))) (q (q (q (w 0xffc06d8563022a 0x4540168244810b 0x212016c3ff01b6 0x16e2016c02d0a0e) (w 0x8406580e70006 0x172c079818301c2 0xd8404340858bda 0x3ec05781088197)) (q (w 0x23b42db859f00fa 0x17e42fb805900a6 0xaa415789410516 0x173c31282d505ae) (w 0xe5c4a685ed0242 0x384479407d871e 0x1e7c16a40fb8566 0x21402c805301f6))) (q (q (w 0x18941da822b00fa 0x17b409086ad105e 0x1ad4322894d0d72 0x1adc42b842d0a4e) (w 0xd417d40538a4e 0x14e02980f080fb 0x1ae4312818505a9 0x5dc1d6802d0a4e)) (q (w 0x250415185f2805b 0xaa407dc2af010b 0x189416b828b05aa 0x42607085ed0242) (w 0x19144a6802d0d72 0xb607885270d6a 0x91c1e6835f00f9 0xffc06d85630782))))))))) (q (q (q (q (q (q (q (q (w 0x14ec1d6825d023e 0x1f60bb842101de 0xb208ac16308c1 0xb6078805300fa) (w 0x14e160840f0ae1 0x1efa03ec5ed12c1 0xa8e1c88185879a 0xce2042c2bb0109)) (q (w 0x38404288a500fa 0x10b43378663105e 0x12ac25484cb0992 0x1fe43b684eb09d2) (w 0x1ac4350407d8fd2 0x201c151807d010b 0xa8e1b1856080fb 0xf0425282e10c75))) (q (q (w 0xbee1ff80db0ac6 0x10b2084c7f90211 0xbec39881090cde 0xf343df80650722) (w 0x1f61d6807d0a76 0x10ac337862511bd 0xb403e4109881e 0x2bc2cf402d81e2)) (q (w 0x2be1c4842c80fb 0x13aa078c7a9104e 0xe4419481830886 0x9e434f42fb80ca) (w 0xf343e74363805a 0x1db417d87bf01e2 0x191442b87e90ff2 0x21442d588f711c6)))) (q (q (q (w 0x187430f86210c46 0xa841b1873105ae 0x932016c02d04f2 0xb9c19440f189e2) (w 0x129427242fb80ca 0x10b22dbc86306c7 0xaf42b745b9871e 0x125424b84e4857b)) (q (w 0x18b607388368b9f 0xb231dc82f0b81 0x153c3fe402d8412 0x1daa350c4950936) (w 0x5ec16a46b1894e 0x5ee29386b90c4a 0x9fc14680e101f5 0x18940bd82d705aa))) (q (q (w 0x253435c85ed0242 0x82429386b50c8a 0x126c2a640fb805a 0x5ee29a85508243) (w 0x14642c042838506 0x209e12e82468f3f 0xa343278131015a 0x9e427682650eba)) (q (w 0x5dc07785530a9a 0xe243d487f90eda 0x193e40284a70d3a 0xa9c2b484fb100d) (w 0x1304202858f05aa 0x191442b84e7084e 0x1b2c36386c90c4a 0x201425384210c9e))))) (q (q (q (q (w 0x6141c8869c8c9f 0x1fa4253864f0f9e 0x82401680fb100a 0x76c0ee856c805b) (w 0x126c24b856c81f7 0x193e49f8740830b 0x76c0ec80f101f5 0x1d7624c84468d93)) (q (w 0x4ac24f81f50531 0x48624a81208f53 0x246241bc1bb0aa5 0x5ea436c4b105d6) (w 0x10423048f384fe 0x7740ec88fe8083 0x16406080f291ff 0x258633c86b49267))) (q (q (w 0x25a621b8525088e 0xee41de82eb0ef1 0x25d61bb845c92e7 0xfc020497786e6) (w 0x25e62e586b88083 0x11124bdc2a70499 0x141c2b0497d886e 0xc44238497f848a)) (q (w 0x260e21b80409303 0x1d724c2c27905a1 0x181c2a7475d892a 0x261e01a82d88c0f) (w 0x262613f82ab05a1 0x18ca052c0a50771 0x262e00580150022 0x261a41bc1bd106d)))) (q (q (q (w 0x102c2b749878252 0x263e15a82d4931b 0x264624a84990889 0xb6a4c9c5390ad9) (w 0xd4c40a4995802a 0x8142fb499786a2 0x233c0c0499983fa 0x189416848cf85aa)) (q (w 0x26761d383b69337 0x15c22d7c5af01e5 0x219c16a499f905e 0x17fe2ff844490cf) (w 0x195a4d0c7b10cc9 0x268e07180df1266 0x17ea4d2c2e10649 0x1c7a4d3c40b080e))) (q (q (w 0x178a4d4c40b080e 0x267c33141e583ca 0x169e41785a69357 0x15c24d6c6d90ae1) (w 0x160c43149af8982 0x8241c8888a90c7 0x16624d8c40f0572 0x129448c49b380ca)) (q (w 0x250416a49b590c6 0x25043378936936f 0x24da4dcc2091283 0xb524ddc62310ae) (w 0x26cc10489bb1372 0x15dc40149b38b32 0x4a411f49b98946 0x127c4dc49bb825a)))))) (q (q (q (q (q (w 0x26f617f83c89373 0x26fe1e4850908ed 0x27063d8827904d9 0x26524e1c8190889) (w 0x10a24cac30d0626 0x14cc2a644298d1e 0xa342578758938b 0x11c40fa86368eb3)) (q (w 0x58c46749c788ee 0x109c42983b89393 0x27360fb84da9397 0x218a4b6c96d11ce) (w 0x12f443142a38546 0x14c41d982d4939f 0xb41ec89b28767 0x109c421856a805b))) (q (q (w 0x103c15c88669367 0x204e421881293a3 0xe1419083730855 0x806100898e93a7) (w 0x109a4eac4090e75 0x19ac21649d78cd6 0x276e47f82d493b3 0x11124bac30112e9)) (q (w 0xc2a258c2e50962 0x2776194832100aa 0xc224bbc9770855 0x18ac34549df8086) (w 0x59c126468b85de 0x18b42f949e1855e 0xdc41b6845c93c7 0x10aa4bbc97713cb)))) (q (q (q (w 0x7040a149e7881a 0x27ae357852293d3 0x27b617680c10779 0x11ca460c4ef1181) (w 0x14442b3847100f6 0x27be42b86b680f7 0xb424f8c3930855 0x14c441949f38566)) (q (w 0x6bc16449f58986 0x27044f542c7858e 0xb9c19242c985ce 0x27ae25284569383) (w 0x10aa4fbc4a50889 0x27e61c8851f13de 0x11724fdc39709d5 0x15c24fec4c50602))) (q (q (w 0xae420789ff8986 0x21604284e89403 0x23b2501c2e71135 0x50c216893f0bb6) (w 0x23a42a94a0585da 0x11c4013847291d3 0x11f421d844e804f 0x28261ec877a940f)) (q (w 0x9a459c8b3084d 0x282e289847d0876 0x2836289847d0a59 0x100a507c4c90ad5) (w 0x21d42724a118676 0x284e288816490eb 0x15b24a7c94f065d 0xb9c1de44b98972))))) (q (q (q (q (w 0x285e21b8446942b 0xb5a3d2c4ad0f49 0x15b241bc28d106e 0xee250cc5311076) (w 0x4941264a1b87ce 0x208435641238246 0x143a50ec523024b 0x86c1184a1f8876)) (q (w 0x288e15882d49443 0x252616789490ad9 0x258629089610889 0x145c26a830f08e1) (w 0x93c0a78246861f 0x289e14482d0944b 0x9aa514c6b90a45 0x146c4c040838106))) (q (q (w 0x28ae15886c284d7 0x245629189150d5d 0xf02516c0c70461 0x14ec45b4a2f889a) (w 0x5ce0b98444916f 0x1e3a509c5831425 0x1122518c61d10a2 0x22f2519c6030cf2)) (q (w 0x24dc33288bd904a 0x21443328936946b 0x28e6159856c946f 0x12f251dc2b31055) (w 0x8245114a3d86be 0x111440d84e4947f 0x15dc4e6857a9037 0x230a521c5111483)))) (q (q (q (w 0x8c2522c6870c22 0x292610d8a47850e 0xb3a525c43b08a5 0xac44544a4d8566) (w 0x250e1468942949f 0x2946106839509d1 0xb3a529c1d1097d 0x295e13c8a558412)) (q (w 0x154a52cc20909d1 0x18444d64a5b8512 0x29762708444935b 0xbe42ad8033048d) (w 0xf3c22984511212 0x15c252fc251029e 0x4c422b4845908a 0x298e15382d094c3))) (q (q (w 0x219a532c2b30d55 0x1a7a533c2090986 0x29ae1048a698512 0x29b60a780cf0485) (w 0x114a2bbc4190aed 0x5432143bf877e 0x29be3e680110016 0x43e1fd8081021d)) (q (w 0x11c2538c1ef09b9 0xafc43c4a738a2e 0xd40ab4a758576 0x2586253896094ef) (w 0x168253cc4ad0a99 0x197a53dc0b70192 0x1c440058011002a 0x74413481b694fb))))))) (q (q (q (q (q (q (w 0x136a53fc5610aba 0x111a540c1f906fe 0x39439b4a83894e 0x2a1e30d82ce950b) (w 0x22a2544c2e70891 0x25e40794a8b854e 0x2a3602789798a46 0x1bea547c15307dd)) (q (w 0x97237dca8507ba 0xac439b4a8582ee 0x1bec3b68a1d0246 0x1bee1cb842c8247) (w 0x1cde28784690791 0xbe23b6c43b1301 0x14141e4498186be 0x2a4e1c9842c9523))) (q (q (w 0x12f254ac2791141 0x15820e9c36703a6 0xffc2b04a9787fa 0x2a6e15c82d09533) (w 0x166e2cd8603045d 0x49629081251019 0xbe2301ca1d1225 0x144c0134035806a)) (q (w 0x28762898a1e804f 0x29b2087c11d021d 0x14ec1514a1f849e 0x256624a89588547) (w 0x1d624b6c51912d9 0x146c39b4759840e 0x297e2448a5e8e6f 0x11d623a84fd08f1)))) (q (q (q (w 0xa8a23cc225143d 0x4e444042a38b06 0x48c05c807c943f 0x25fc2828a2e80fb) (w 0xa841ff85610aca 0x28f41e040b981b6 0x25fc2b28505039e 0xffc06d82a1110a)) (q (w 0x1b34475870492ff 0x23ae428894a8d9b 0x984050804111dd 0x5f4119822f03b6) (w 0x18442f685ad1226 0x23be09181630436 0x23bc0be81bb045d 0x58c10d85ed0b5a))) (q (q (w 0x79c0f2817c91df 0x79649e816311fe 0x8c02080a10b3d 0x223440c82330892) (w 0x4e421b821b0bca 0x6c11948ff8246 0x23be10d85ad11de 0x23bc33d84e1088d)) (q (w 0x17dc47f817f02fa 0x86c0f2843702c6 0x48c49e84970272 0x7960a0823282ff) (w 0x221233dc58511cd 0x8ca29ec53d07ee 0x98c12648859466 0x244422f426384c2))))) (q (q (q (q (w 0x7760ee81db11df 0x22aa47fc7e71315 0x12a4222491189e6 0xb9627982e51317) (w 0x1464517c3af0791 0x29b60f184b29467 0x11d20a3c5d3028d 0x23ec4494a9d89ae)) (q (w 0x11ec24f85e891f7 0x160c47345e98a2e 0xef41748778953f 0x2a8609184ad0772) (w 0xf22551c3fd0ac5 0x13a2552c5190832 0x283a553c1d903c6 0x6f44ac4a0f89de))) (q (q (w 0xeaa554c4e509d2 0xfc07643ab87ce 0x12ac43c40ed849a 0x48c224844706aa) (w 0xf9e10e881c86ab 0x57a40ec9190d5d 0x48c2c8415f8246 0xe09180028b23)) (q (w 0x1de22cac1230b29 0x48c2d047798246 0x195e09186568b43 0x17da2cfc1230b3d) (w 0x48c2fc45f78246 0x17ce09185f28bf3 0x17ba2cec1230b39 0x48c0d245ef8246)))) (q (q (q (w 0x25ce0918972834b 0x266243cc12310f1 0x48c30a49998246 0x268e09189a28c2b) (w 0x278a316c1230c59 0x48c53a49e38246 0x48e0918a7a94eb 0x29ee1e783d10e25)) (q (w 0x5aa555c3dd0e0d 0x109a2efc59f0bbe 0x11fc3b64aad90ae 0x2abe2cf85f68edb) (w 0x2aae28e8a7b1555 0x24be20782b9125d 0x652558c0c310b9 0x266c36c4ab380ee))) (q (q (w 0x2ade2c885b0956b 0x167c2ec406b80d6 0x144454f4ab9828a 0x2aee1c884e8953f) (w 0x5400580110cd9 0x168419c4abd8fb6 0x10041fb8a7c957f 0xb5c15489989583)) (q (w 0x1154385499985a2 0x2b0e28584a5094e 0xa60ce8029032d 0x30c562c0bb0e49) (w 0x248e0958922958f 0x8455c4ac988ea 0x139255cc22f0462 0x20bc264856b06de)))))) (q (q (q (q (q (w 0x2b2e35a86450d5a 0x146c0b8831708ed 0x28b61438a2c959b 0x157a567c2e3157d) (w 0x1142568c49d0946 0xd042278035806a 0x60a569c4a1093a 0x12c2384ad58272)) (q (w 0x128424f804b88e6 0x2b660b1891295af 0x114256dc5311055 0x119c09887bd090e) (w 0x121e250849d02fa 0x21e256ec3cf15a5 0x14442bc4adf895e 0x58c0c04ae19006))) (q (q (w 0x86c2cd818295c7 0x29dc227459b8272 0x12740d58a7788a2 0xae43a641ab8942) (w 0x2b9e1b78abe95cb 0x1ae435686110b4d 0x8b41de45a78a46 0x2bae572880295d3)) (q (w 0x111a576c0210285 0x15da577c1bf0386 0x15de24f84a30a32 0x17e2578c2c50af1) (w 0x18d2579c27b050a 0x2bd61ba83090b42 0x17ca034cab700d1 0x12ec3884af78bae)))) (q (q (q (w 0x2be603281828977 0x21e257dc5f90d29 0xb9c2a34afd898e 0x2c0611682d695ff) (w 0x2c0e3cc80c30a8d 0x6d40d8851115e1 0x18da578c4a3093e 0x18de289847315ae)) (q (w 0x2b5e49b83d90f79 0x2b5c582c3d50fb5 0x9e4168862310ae 0x2bc440182b315a2) (w 0x8245434ad78ffe 0x22b40bf4a879042 0x18da0bfc139142e 0x128625081b1093e))) (q (q (w 0xc9c148828102fd 0xacc570417f894e 0xc9e24f84a3054e 0x2ac431bc3cf0f99) (w 0x86c12a8711064e 0x2b5c12887990512 0x6ac0bf87e684ab 0xb20bfc7870f32)) (q (w 0xb5430f88f7090e 0xf7c3de41ab8412 0x1f6c10488cf00ca 0x5fc12987110356) (w 0x1e1c25087f102c6 0x5fe56b832704aa 0x14b20d5c5310a9d 0x24da0bfc17f0a2a))))) (q (q (q (q (w 0x94e17382a11342 0x94c3cc80c31135 0x1f9c17387a30e5e 0xf643de8add0722) (w 0xf7438883cf0f9a 0x14ac0bf85890fb6 0x10842c5825382fe 0x28455c425582fe)) (q (w 0x5a410d8ad90462 0xa2449089431126 0x1b642d686110a62 0xacc56d86d1104a) (w 0xf7e1598ada864f 0xb9c49b89550cc9 0x1f6c1ec87bd090f 0x5fc12987ff0b0e))) (q (q (w 0xf64569417f8c6e 0x9540bf87e7079e 0x27844f1417f960a 0xb9c1508b0284a7) (w 0x1f3420187db0e22 0x15741e783d507ba 0xd2c1a084a315a2 0x1ef424487e7093a)) (q (w 0x18da12ac17f091a 0x199440c844505ce 0x12343de83910856 0x1ffc25387f1086e) (w 0x101424487e704aa 0x5fc24184a31486 0x15dc3ed4341868e 0xe4421143418682)))) (q (q (q (w 0x139c165882a868f 0x209434b86d51126 0x129c33f867d0d06 0x5ca165c5310986) (w 0x2b943e68adb05ce 0x129c1a08803079e 0x12343de82550ffe 0x1fc424487e7086e)) (q (w 0x1e1c294817f0906 0x103c3a6417382fe 0xd0610c824c84ab 0x222c15385290af1) (w 0x8240bf849f0946 0x1ef41c8851102e6 0x14a44dc434b87b2 0x14442b3834b080a))) (q (q (w 0xd2e575817f82fe 0x200c1a582551115 0xf643de839102fe 0x21e20b9c1730412) (w 0x252a0bfc4ab0952 0x2c1212ac54d12a6 0x4e4117417382e6 0x12363b889368697)) (q (w 0x127621b81391505 0x18b2250c2e70775 0x27a4222452980b6 0x133c2b545778892) (w 0xb9c3b145878816 0xbb422446378186 0xe2c216413b8276 0x1cbe15689928e23)))))))) (q (q (q (q (q (q (q (w 0x195a3b8c5f911d9 0x13aa3c3c5f302c2 0xa9c27d47998412 0x1f361a9837a8f7b) (w 0x11b23f3c1bb10f1 0xb9c4b047f18a62 0x81c16747ff886e 0x13a40de84e49117)) (q (w 0x22b610188789127 0x29e22eec5ef0bb9 0x28624a9c6af104a 0x17740b549618986) (w 0xadc15685f68bbb 0x21ce439882a9343 0x20aa25dc3d70975 0x12ec3ed49b98a72))) (q (q (w 0x1f6e14488be8977 0x24c24f4c4ed08bd 0x29e629386b90c4a 0x5e616781791225) (w 0x117a541c5b910f1 0x16fa0efc1df03ce 0x12ea001c0ed0006 0x149c35b8857084e)) (q (w 0x1ada0b9c1730ff6 0xba41de45bf955a 0x2ab60e184ea8ff7 0x213a568c2e70f61) (w 0x13dc493484f85ce 0x128c3cf4ad3945a 0xb140b98405093e 0x6c43a6840f1006)))) (q (q (q (w 0x5ce25d8173036a 0x2b4a0d8c20d05a9 0x195a0dac5ad10a2 0x4d42fb449f8192) (w 0xdbc27441358bf6 0xa3c2a844a386ee 0x1d362c281648977 0x60a401c2eb076d)) (q (w 0x14d42a7405f80be 0x126c24b8a388a9f 0x125424d86c095a7 0x1cf6061873c95af) (w 0x1bdc38a8585116d 0x22de38087090e2e 0x153a4d7c9af08e9 0x8244a6454f84fe))) (q (q (w 0x99613286a495bb 0x1a9600d80210305 0x2b861b6837509c9 0x2b960998285046d) (w 0x15c215ec5390579 0x12dc22a4aeb8996 0x1f541fe872895e3 0xaac15a85f28e53)) (q (w 0x2c160b184629607 0x29e2583c3510859 0x12dc0ab4b098562 0x2c2e1598a7882af) (w 0x168a0dbc173036d 0x5cc14d45a382e6 0xa760b9829c8537 0xa62478c17311e1))))) (q (q (q (q (w 0x5cc005429982e6 0x460b980108017 0x265200ac1730029 0x5cc53f499582e6) (w 0x2b260b98ac894ff 0x9920b9c1731245 0x4843fe4265843e 0x2c3615785f69247)) (q (w 0x1a163b586850aa5 0x19323b5c4a70895 0x2c3e00580150022 0x147c35788250d09) (w 0xdbc1904685894e 0x4a41214b1186e6 0x5421c4b13825a 0x88c35d4b158016))) (q (q (w 0x1cf437c4b178a02 0x2c66278822e8e7b 0xb3a525c4811495 0x2c6e1178ab90372) (w 0x2c7613d82850bed 0x2c7e38480c30f29 0x1122590cb190aa1 0x2c5c1214b23886e)) (q (w 0x1bdc0638700964b 0x130427d4b278c7a 0x2cae08d87189653 0x46415886c30dd9) (w 0x292e0a78a4a965b 0x33606680d30cd9 0x1582069c22b0e79 0x4fc117466d8532)))) (q (q (q (w 0x6e416b413f850a 0x29b415789128e7b 0x4458a4a6d8966 0x2cbe26384e8962b) (w 0xabc598c2031151 0x2b3e1748ace9667 0x2cd605980c10b41 0x200a59bc4cb0ad9)) (q (w 0x2cac07c480390a2 0x139a595c0ad018e 0x6fc0a24b398996 0x2cf611982311677) (w 0x147c356882f1471 0x11dc1398472967f 0x1c9c05e87089683 0x242e202890a9687))) (q (q (w 0x2a5a420c5831081 0x52c1f74a978b12 0x28de51b894a87df 0x6da45cc2a11171) (w 0x24a42a94b45896e 0x2d1e4c084509253 0x2d2606a829d048d 0x273a5a5c6250d45)) (q (w 0x214c4a549cf8546 0x2d36298890490a7 0x26025a7c1b909cd 0xce22984510066) (w 0x13f627e85010486 0x14062888583113d 0x91c1118149036d 0x168a4c0c29d0482)))))) (q (q (q (q (q (w 0x59c22f432d865a 0x12b456f44c7898e 0xfd41fd801495bf 0x21de43b83b696a3) (w 0xd525a5cb4b05a9 0x13041b1435589da 0x177a5a9ca0b140e 0xdc42734b55954e)) (q (w 0x80c16a437189d6 0x2d660fb829a96af 0x12240a784fd113d 0x135428b867a96b7) (w 0xfae1f5840296bb 0x21da5adc25116b5 0x80c59c487785ce 0x27ae17089ea9673))) (q (q (w 0x2c6e31285ad1635 0x5d23b1c0250ec5 0x11041dd4b5f83d6 0x2d8e32b8b0296c3) (w 0x2caa2d7c5af05a1 0x2bdc0a24b2b809e 0x2d9e2ea85b296cb 0x2aba5b4c4cb10cd)) (q (w 0x27ea5b5c2a9055e 0xaa458649fb841a 0x27fe15c89fe961b 0x108a214c42909c9) (w 0x13d422e485390a6 0x15e41be816496db 0x191455d41658a76 0x2dc627a889496df)))) (q (q (q (w 0xd525b2c1bf16c9 0x15c42b784cb0992 0x55c2294355857a 0x135c2394157889e) (w 0x2c00886408adf 0x2cec40f4b73802a 0x234c11b496392c6 0x6dc0b9856e91a7)) (q (w 0xbc4480456f8a2e 0x2540f682129203 0x167c58e41ed813a 0x8e430489129677) (w 0x2d12304c2af02ba 0x10042ae4b458a7e 0x274437c4b75896a 0xd4e1a9895893a3))) (q (q (w 0x1592533c2b314cd 0x2d1614d8561168a 0x140abc2f902ad 0x2de610d8a2c96ef) (w 0x256a2b4c56909d1 0x80c58e495b80ae 0x251e4a387a096f7 0xda257ec4c515f9)) (q (w 0xbc4200839f0102 0x4cc11742f1896a 0x2df602b818086d3 0x86c15982cd0461) (w 0x32e01780ca96ff 0x1db2519c41d1465 0x146c4df476d8a36 0x26065898980937f))))) (q (q (q (q (w 0x5fa56fc49515bd 0x125c57e417f892a 0x7760b381dc95fb 0x28f243dc2a110f5) (w 0x14341e0844d039e 0xffc12085070ac6 0xf0615080db048e 0x2a8205cc0b912fd)) (q (w 0x3943a5444d892a 0x18603080f292ff 0x12ca51ec1c309cd 0x4dc1194aa195f6) (w 0x2c4e29b887895f7 0x6c24a3c9470305 0x1ea5c0c3970f22 0x1ee21d847d09aa))) (q (q (w 0x1c723bbc7770e09 0x20aa5c1c6ff017a 0x26b44f04b8593d2 0x1caa4d6c2b309a2) (w 0x17e25c3c70d017a 0x2cea5c4c2070406 0x9ec55c4b8b8192 0x2da42fb41a38346)) (q (w 0x2ae613d82851342 0x2ae25b4c2b90e75 0xbfc4d24ab996f6 0x2e360328978934b) (w 0xb525c7c2b71151 0x26845bdc2d116f6 0x2e4e10389a09723 0x2e5613e828b0bed)))) (q (q (q (w 0x2e4e1688b9305ad 0x2e445c981a11639 0x2e5e10e82309723 0x1cf6142873d046d) (w 0x2dfe142820716fd 0x52580cb010305 0x26142b041018202 0x18942f68b00930b)) (q (w 0x2e6607287189603 0x27be28f89ef126d 0x2e6e15f815d1225 0x5a5cec0570b3d) (w 0x1eb4291887d1492 0x21f609c8446802f 0xd2a367c4a50d9d 0x86c1a542cd859a))) (q (q (w 0xc8e0d383229493 0x2d72469c8d301e5 0x2e544cc441b8836 0xabc0fe82d49333) (w 0xec03441fd9332 0x26664dd875680d3 0xb5c16882071619 0x2d764fc877a9377)) (q (w 0xb5a02cc0591275 0x1242102c28b040a 0x4c422a84570876 0x13ac0c182e1094a) (w 0xc6c105806311ca 0xe7c1cd8b1480c7 0x24ee1578b5691cb 0x2e7e2fd89bb172a))))))) (q (q (q (q (q (q (w 0x4a40958ab30d21 0x2ace0098009001e 0x26ea5d0cb951375 0x2e7a5d1c5fb163a) (w 0xa1c3554ba58b72 0xd8e1b1844e974f 0x2132227c1b91099 0x18944634ba9840e)) (q (w 0x68a463c51f0d72 0x82c02f41a3843a 0x824527874480bf 0x1f42fe859e8417) (w 0x17f61af856280fb 0x7f2527c1ef0331 0xb420fec6250b3e 0x22bc1aa4bab972a))) (q (q (w 0x22be159878c86ab 0x1f925d6c2e712a9 0x121423b487d90fa 0x13dc44a4baf8622) (w 0x221609c82e7110a 0x1eea44ac8bb0a41 0x20ca45dc5cf0722 0x12542c187fd0722)) (q (w 0x26425d8c4970936 0xe941e44bb385ce 0x2ede46c83b8976b 0x11c23c3c15d0f0d) (w 0x25b2328c4730ca2 0x13dc0554bb98b0a 0x4b4097850e8157 0x2ef640c897c9777)))) (q (q (q (w 0x19ea4bec2e712f9 0x13242b8467b8a32 0x7c1de4bbf8816 0x19bc2e580c101e6) (w 0x29ca5e0c66510a2 0x17ca539c4d5062a 0x1d325e1c83711e6 0x25ca3a6c5190832)) (q (w 0x25ce4f680f30072 0x15942b1853b0b19 0xa46148836893db 0xee401c801f0ef1) (w 0x1b2201cc0f3077a 0xe5403143699076 0x17e4346837a80c7 0x1a361c78934872b))) (q (q (w 0x1d0a49ac47d08a5 0x14cc56f4bc5925e 0xa241674bc78a6a 0x134e01584d29793) (w 0x2386097812b11c1 0x2aca5e5c2b10e71 0x2032559c1fb041a 0x2a1e14482b1150e)) (q (w 0x1dbe37e83dd0edd 0x9ca1d6c3ad1775 0x146c2398477035a 0x6620d6c12b025e) (w 0x4ac09480770c0a 0x294434886b90c4a 0x2400986b50c8a 0x24c421c4bbb801e))))) (q (q (q (q (w 0x2435c86251776 0xe52498c00f0026 0xc8407f820705c6 0xaa41c88abb09ca) (w 0xa9c3a68761055e 0x1ad449889450c8a 0xeb43af851f0d6e 0xbfc26081ad0a76)) (q (w 0x1dcc28d847708e6 0x19043b4812f0256 0x6b6009800f0012 0x139419089eb0ec9) (w 0x1d840948391175a 0x1ad41eb89450c8a 0xbfc29386af0d6e 0x11cc260875f08ee))) (q (q (w 0xf44095812f0a36 0x4c00780090c82 0x190a0d6c767035a 0x3c009800907a2) (w 0xeb629d83ac9263 0xe4427586cf0641 0x4c24084390412 0x4bc094800f0012)) (q (w 0x27ac2cb863293d7 0x251400780090026 0x148c35a86450d6e 0x203e40784148b2f) (w 0xbfc2cb83d70ec1 0x6b43b388e11262 0x4c00780090c82 0x19ee20c867a8b2f)))) (q (q (q (w 0x1d5425384810ec9 0x1d841c88a5909ca 0x149c35a864507ae 0x103c39c47658982) (w 0x20bc1eb87610ae2 0x13043ba85270d5a 0x23863ba82b30b2e 0x1da44fc8b111745)) (q (w 0x120431984a90406 0x93c33884e50ece 0x29643aa8abb1566 0x4c004800f0722) (w 0x120431982e7133a 0x1d841c88a590eaa 0x21444a2864507ae 0x1abc35b86b50c4a))) (q (q (w 0xeb43af851f0d72 0x19043b2877311c2 0x3c26080130012 0x1d9c0d6859708ca) (w 0x8245e588a8835b 0x4ac28d8baf0872 0x3c0048013025e 0xc82095c1ad0ece)) (q (w 0x1b8439c412f8602 0x9141d6c279035b 0x1d5c3b78129025a 0xeb407b89988253) (w 0x3de37e876f0252 0x1ce2094c4b508a9 0x1ae4308812d901a 0x4ac21c81630a42)))))) (q (q (q (q (q (w 0xeb6009800f0012 0x86c05b80c90005 0x119615881b08007 0x464312873f0d22) (w 0x147429180170d72 0x5e009800f0012 0x4440d880810d21 0x5c39f81050562)) (q (w 0xa1c3b9871b0802 0x6cc35482790512 0x148435c8625067e 0x5e009800f0012) (w 0x2c742cf81690259 0x260c0a241118ed2 0x1da42f985d70cae 0x4b65e582ce8233))) (q (q (w 0x6e408c82a905a1 0x23e431283ad02ee 0x5c05b80c90222 0x1ab433e821b13c2) (w 0x148435c85ad0c22 0x1dbc07b89310256 0x324088812d0dfa 0x18444f08017016e)) (q (w 0x4ac29086b90c4a 0x1bf43b7821b1262 0xf6c18c401781ee 0x446007834d1466) (w 0x2a0a08cc1ad0edd 0x1ab441782b3114a 0x9ec14286b710ae 0x148c35c861113c2)))) (q (q (q (w 0x86c09583d70ec2 0x1bf43b781190ed2 0x2dc24f412d81ee 0x4b42678052835b) (w 0x116439f81110eea 0x1d8429186ad105e 0x4c00b812b07ae 0x1dbc37e800f0012)) (q (w 0x10b41c58878802f 0x190439c8769127e 0x278400b836b07b6 0x1ae435b861110ae) (w 0xa141eb87610a46 0x3dc10d811904f6 0x24009876f0256 0x195a004c6fd001e))) (q (q (w 0xc14231400f860a 0x2d2c55d401382d2 0xe445d6885e802f 0x3de3228aa880a7) (w 0x44617184ad1029 0x46622f89df08b9 0x1cfa095c0e50e71 0x4ac004412d81ca)) (q (w 0x6ce0b184668257 0x2522167c8c11155 0x19221a6c5310566 0x2a921c5c5190566) (w 0xeb609582dd05b6 0xc6c231c51d07c5 0x8a45ad89ce893f 0x15e413785830646))))) (q (q (q (q (w 0x19a432284e50982 0x160c28784a5126e 0x3bc24f86a710c6 0x14ec28c82dd05be) (w 0x2af41c8831b076a 0xd2419e8343075a 0x19544fc449f8256 0xb6c1ee87ad0a1f)) (q (w 0x15e628c812b05ba 0x9e42bc849f0cbd 0xb54104843905a2 0xcf41a183ad157a) (w 0x197a24fc12b0692 0x127c5b983db025a 0x4ac1a4833d0686 0xf342878640893f))) (q (q (w 0x146409582dd05b6 0xcf41a183ad157a 0x1a9a287c12b0692 0x127c321850f079e) (w 0x4ac1a4833d0686 0xe4432a842a893f 0x2af416d83d90c82 0xd2419e8343075a)) (q (w 0x215c09582dd0a32 0x1eb2287c49f0c46 0x187c451850f0a46 0x27e4320449f893e) (w 0x21e433585b88a1f 0x229c16a89890406 0x275c3ac8409081a 0xeb455e86190e7e)))) (q (q (q (w 0x4ac1a4833d0686 0x10e22bcc49f0c8e 0x23fc10488f10912 0x19943128bad05aa) (w 0x190432189370cde 0xd0c16f83d9079e 0x4ac16c8349067a 0x127c1d68abd0c8e)) (q (w 0xd241a185790d4e 0x1cfa1d6c12b067a 0x11121d6c3ad0562 0x143c3d6431d863a) (w 0xf5c1ee83db157a 0xd0c19e812d14fa 0x101421cc12b0692 0xf5c2dc8abc893f))) (q (q (w 0xb541b9820710f2 0x19f442b89e108ba 0x13b41f486250c22 0x1ae435686b709e2) (w 0x20ec290882b1326 0x4b453e86190986 0x4ac1a48343067a 0x4b61d686490872)) (q (w 0xeb616e82db0791 0x193409685150d4d 0xcf424f83ad0a36 0x4b609583490686) (w 0x4b41c5849f0791 0x4b609582dd05b6 0xb6e05980c10b3d 0x11dc23881f509b9)))))))))) (q (q (q (q (q (w 0x1c7c314811885bb 0x13bc2768876867b 0x140c1ae85fc8687 0xd0e1a1854c8693) (w 0x223451680c71169 0x77c4ed438b90a2 0x209459041df886e 0x213c1db43ad911a)) (q (w 0x2e821f4c8511032 0x127e070843980fa 0x5a287c20902f9 0x8245e445798412) (w 0x17f61e687d28b2f 0x1c5a30cc3d10fa5 0x186630c8633918a 0x19060e181bd0d3d))) (q (q (w 0xa4e14984af0aa5 0x1992257c43b1269 0x21720dac66f036a 0x115a05dc21b0176) (w 0x21e04380cb06ce 0x2762065cb0305a9 0xc340054367932e 0xfec0414643932a)) (q (w 0x7e40484083867e 0x7e625c893c8123 0x12e6362867712f9 0x19dc22284f304a9) (w 0x95629889050d8a 0x20cc34c84ed1385 0x95a324c4a709ca 0x11b2326c52d07ba)))) (q (q (q (w 0x18a42fa89a90a6e 0x25dc19e446d8c5e 0x3c40fc433d8b72 0x24f4343861102c6) (w 0x7e617183b681e3 0x1c4030465590f2 0xd6c38040618726 0x23ba1adc3dd00e3)) (q (w 0x285a06ec61101ba 0x19c6255884d0372 0x19f433b831d1071 0xc7621b86bf0d8a) (w 0x1144229835f09a5 0xe2440844d382a2 0x1b6406e86d28d23 0x11b408c40dd8ada))) (q (q (w 0x17fa236c67d105e 0x225448f45ff89e6 0x2461bf80908dfb 0x1c0602d80550cad) (w 0x130c33e882f10e5 0x1ce655b80668e37 0x1c239fc4ef1471 0x39c59a475787b6)) (q (w 0x1d8620c8bb88ebf 0xc2a19ec96b0679 0x1d961908329007a 0x102c3b3c3850845) (w 0x10ec2408acc8ed3 0x1dce39788788edf 0x21e23bacbbd0d31 0x6fc22547ad8812))))) (q (q (w 0x20ee2a08a409073 0x15ec53f81f711cd 0xe144f3484d8a76 0x31c46c8926909f) (w 0x1994428866f0b5a 0xf141e3858090e7 0x20644128606878f 0x130c3ba84e68c0f)) (q (w 0x10ec24083ee8eeb 0xbc1b082f887df 0x129c48b84a0805f 0xd8640c885105ce) (w 0x1bbc05f801d1101 0xddf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,767548516318237553721939763206),(4,1335320),(5,119860593524869),(6,954848893111279751),(7,14647178705423942434820),(8,119860593524871),(9,1612349146650976263),(10,119860593524883),(11,495449290224156720),(19,9187550532977523703905),(20,8560118009301034123397),(22,1026920227352682521),(23,116561655931021),(24,3578997151558109700116),(25,70126147164364328548991125),(26,584377824689863854081204355269),(28,841883855432524203454439301140),(32,196819494387719),(37,9076870068535266394247),(41,4612140935322375200841),(44,1261030437598470149),(47,1333088032106160145),(48,436889297707237393),(49,7464738912279247193432719708463121),(52,21762103707197362225094660),(53,21762140573662811898560516),(56,12080840756),(61,1148554809681158351),(62,122414069741441198682423302),(65,68009641239055373968752773),(66,60479649742896),(67,70126146921143557438939268),(72,16040190086),(82,186922681139219),(83,12081062043),(85,229253879062548),(87,23623114831),(92,1153060607123431581),(93,279256165802811417),(101,14611262516536061296671),(102,8264848494286016135264),(105,684593876161511445),(110,4686022494356817559590),(118,93702007689089410251554834),(120,4685968447312864198697),(123,1052286514151715392830902485068),(125,1720444884831576111),(127,12101519022650443767878),(128,75566055071188231870718099),(132,572010484359102495),(135,8301958157414907936913),(136,14021056788617746817097),(138,1612345298024710185),(140,108210888628097960200749128),(141,725165861937872926),(144,25502392427),(145,1842018980395655174),(146,66524010561567),(147,224307217989731),(148,9335083949870273822884),(149,163),(150,9798992004),(151,12101528027100852330564),(154,2150185509078721687464053985058853),(157,13134536697925339521029),(159,1387164214124494893),(161,10773132750418941878276),(162,10773348923201055662084),(163,14315123789751604518916),(171,42041541452770861791971978035911262340),(172,1026915284316102788),(175,262474420308376188456381071364),(178,9445881522749001294014),(181,10847144907794660253702),(185,1040433780048076967),(186,126455515504774),(188,96725502829752199701405733),(189,208915598377019),(191,4021845121114304888878),(194,210015244607550),(195,828761849185280148),(196,11363577184513824161817),(198,101716705206406),(209,93090977724882706120196102),(210,1806001728584532012),(213,1711437685778645052),(214,1787975784867209222),(216,21475344401),(217,10920936402533069692953),(218,194069506990109),(219,102266259734690),(226,9445872477612233072813),(229,3481929),(230,13825794191),(233,15906668685),(238,1612459097813557295),(239,1612464595372122159),(240,170427658133519),(242,11363649242107861958661),(244,128452426897000134244352014),(246,62870489056614781230874760),(249,1396239036230049830),(252,1531270608053706825),(254,130870130867690763435687940),(256,175925014814737),(258,175924880678941),(261,123153423269929),(267,69822344200230),(276,102266662445202),(284,1333121018595975206),(285,436893145997934600),(286,756674562896945192),(292,16643981375),(297,767554864691446073563885543428),(298,38388006945227194482892868),(305,170428396429350),(306,1860040527677202491),(307,126035017979635242799349786),(309,1071984270166999241),(310,1878069769795043388),(312,1108009767845454002),(313,139654017376430),(314,1108009767241474203),(321,208915598368797),(328,11363757328498919055401),(329,208915598254109),(332,1139514621721690274),(333,1139514621251829917),(334,851279847053607069),(337,1148557009912176828),(350,1720444882952609823),(355,2080959),(356,55617265986644105547653193),(357,1616862093603823717),(358,30527664611779644701933609),(359,563016479579537428),(364,887298196832829572),(365,1824004580007124998),(366,76775866388575340004491462),(367,124804368744580),(370,1603336998251765833),(376,9335083938325132976273),(380,954875284611965060),(381,99135643833552435346219033),(382,1026937276964839556),(391,9408884439714182586569),(396,1035941177416278150),(398,115154243088435036375621705),(401,1564845),(403,69827377815605),(406,623997043881729379004184961193),(412,1837526928123871308),(414,7261974186282408453385529269690440),(416,170436315299878),(417,14020088505353087131721),(419,193520556818505),(420,1139535514053419196),(421,11363649245956354228265),(422,14095024016102882517052),(425,37480722248671019294900268),(426,7748761920290215230126924461539359),(427,6641584539998018142233),(429,16711581748),(432,15385147562958229413908),(433,111229735725244657940938832),(435,114860497212376374477234253),(436,1396185711593791535),(440,202317387915312),(445,13429788191944442740780),(453,1878047778421514269),(458,307042076882518952194490089516),(465,4543769842966944693432111093366920),(469,1801492083388342290),(470,1878069768117198884),(473,572025879065509936),(479,8560320698775009263765),(480,1139527816062607517),(483,1148555359906488510),(495,210015244755047),(496,2693440830086247030804),(499,11363577188362718978073),(500,15385039467770274152484),(501,8265145769249046364316),(503,1139537714687090857),(525,1148557008704381135),(530,3579091735399239286804),(532,495455339148984400),(540,6491064351629762000221026100854790),(550,841837009667694601015975378950),(551,13577375654783446523941),(561,1008922878186553465),(562,21475090449),(563,10920801280799883444249),(566,68623971420794794678277014218022158408),(570,1071984270166769830),(572,1031423831812808851),(579,563005485268770889),(582,436889297707237384),(590,13134644787066249322537),(591,792366253861054931667605725190),(592,12544240880419607224340),(593,202316515500080),(599,1121523316177797284),(600,13134644785966536564809),(601,13503584176538181550126),(604,14056905429558061867081),(605,208915598884893),(606,130307430383788),(607,138554371571884),(611,196819494387759),(617,76170886956420411069636741),(621,131407076245678),(622,139654017433774),(636,1896082519909613618),(637,1153061708313116862),(638,611612505554079163135789801636),(639,1153061708313116883),(640,9408979025202364457129),(647,162730472685604),(660,218257957265417),(670,1153060607526084765),(675,436895897998622740),(679,208915598770235),(682,515045322516465967765447049350),(683,227057674731558),(692,13577375647635077586992),(695,631419546256495266526410383522),(699,881501563282706316697627066372),(700,495449290224156713),(702,9298185943824139460677),(703,126456656355462),(707,14093884496543895789647),(712,213856219611140),(713,1121523316177813670),(714,216055242866692),(715,1441220604396478505),(716,13422362649),(717,3726512548007251353608),(718,1751958533056086060),(719,222652312633348),(720,224851335888900),(721,76171514145718916993065096),(722,229256563998828),(723,572023679438274598),(724,1148555905367113890),(725,3449113),(726,3547445),(727,279256163923689480),(730,3350793),(731,111230621286068629181153360),(732,23623114829),(733,3186967),(735,25300836446),(738,9445881522749001547966),(740,3514649),(741,3547417),(742,3318043),(743,24696938576),(744,3547423),(746,3219749),(747,3252517),(749,3350821),(750,262474118076930293647676858374),(751,30829305680793252013326340),(752,3350823),(755,16912449561),(756,631419243840446821342454792354),(758,3547433),(759,1769972931565568044),(760,1751958535203831884),(761,1783483730447679532),(762,1769972933713313868),(763,1819512527466643500),(764,1842030525603495980),(765,1824016129241759820),(766,139651466641492),(767,1715930838434734148),(768,68725181423641),(769,66524614664230),(770,21476286526),(771,15385147566807593812028),(772,55528894357545),(774,12987264502454421159976),(776,3547447),(777,1878068121400131634),(778,307041168527758110209454997532),(779,3350845),(780,17046683732),(786,3547457),(787,3252549),(788,3252551),(789,3318085),(790,26642423812),(792,3318087),(793,17046896766),(795,126034243319974085320417305),(797,3137817),(798,810733700538114069),(799,2941257),(800,8121065517),(801,981896882443313314),(802,3481969),(803,1134987379439861884),(804,563010433339490372),(806,9445854497302006628520),(807,1585377026507497544),(808,74357719601440902301991080),(809,107606942186582415551791124),(810,56494339979131811446129347817724297260),(811,218254266122244),(815,684627416702812184),(821,2891897),(822,77380587633858429484122274),(824,13578406989543475290157),(826,14227767321),(827,3449189),(828,3481957),(829,140204713033953),(830,3383655),(832,69827108929567),(833,3481959),(834,6789217052029919109221),(837,13466573575556983988228),(838,1657385142790660173),(839,3023201),(840,311992930013231858695421919262),(846,59380138115120),(847,8120664112),(848,208924121587772),(850,1333091880732368901),(851,1117012568181407864),(852,66524480446484),(853,8120680508),(856,229256563826724),(857,69827109027871),(861,9445881522749001416890),(862,9371972920119111884869),(864,1711436586065690677),(865,8120680465),(868,1720545490481061935),(870,900803498021822473),(871,1031448570488528965),(880,8120664095),(882,116556353404969),(883,13422362687),(887,1261074419674193925),(893,23623114769),(894,69827377963116),(896,1787969185918369801),(897,210015244501051),(904,193520556679241),(909,1860056472005165118),(911,1783483732595425356),(912,16643981337),(916,9335079443514820132892),(919,210015244632123),(923,9224448524174210252978),(924,12090143720935419795259396),(926,1441321209106374676),(927,210015244632147),(934,140204712927422),(939,13490356276),(940,1024045),(941,436893149219569732),(942,195720251220004),(943,224855832338453),(944,1148557008637272270),(945,126033652911562739270451205),(946,99143944944946798645551172),(947,1585320401457242185),(948,1585336894332985417),(949,1603350193599184932),(950,130857387729097),(951,127008962322567),(952,32040113293506473359687724),(953,7748194938614287743050455615651884),(954,4685959440113609506864),(955,7379400274594278998037),(956,32039670540121858879045636),(963,32038674240281149647765508),(967,1531270607113789465),(968,21542740048),(969,186926976639044),(971,53331683164208),(972,202317387923497),(975,1148555359906676926),(976,1477234008990973960),(977,3579051200253008257049),(978,563003284903239740),(979,436893149219553288),(980,1139542110049312935),(981,1333157302144147492),(982,2150175607069564678940141260472351),(983,881516073602662532766835056708),(984,126037453499358650271703108),(990,1153061708313116735),(998,13429788191944442781740),(1005,175930249486377),(1011,262470492037476330044412796974),(1016,1720444885033345118),(1021,1531270607449260037),(1023,4612231010613927256137),(1025,1878056575655624781),(1029,21475328031),(1030,170427859386399),(1031,32040076422541273222184990),(1032,38085074455495893286748190),(1033,1589840495839526974),(1034,14021056788619290386500),(1035,1720444882952806462),(1036,3416421),(1037,4058770140507771895876),(1038,1697916439925268548),(1039,1387155418501259289),(1040,3383607),(1041,15033171993),(1042,3416445),(1043,74960337607122626161082516),(1044,210015244755038),(1045,1720444884832018494),(1046,1148557009912430812),(1047,3383679),(1048,3137917),(1049,563017031013466192),(1050,1387137825643929625),(1051,208928685137965),(1052,13134568224770857869357),(1053,77380661402825826122817742),(1054,1108012516826038473),(1055,136899398991896),(1056,1148557009912299708),(1057,3137889),(1058,4685968444013859700798),(1059,833250051756556328),(1060,8560320698774472663204),(1061,10268442696),(1062,77380661434359819607441570),(1063,1585320400450560031),(1064,3416405),(1065,30528956037004786034933833),(1066,9076843046387410608294),(1067,3514721),(1068,1044961022799282285),(1069,176478126587984),(1070,279256165802983444),(1071,228704928907344),(1072,3449173),(1073,1148557009912430780),(1074,210015244730462),(1075,572017632124321840),(1076,1148557008301686972),(1077,69823015305254),(1078,1878069770868924493),(1079,454916894383218758),(1080,169328347742228),(1081,1589817401732931613),(1082,210563859578960),(1084,32039854985043497118449708),(1085,1139511872942481555),(1086,107602810147447198309589033),(1087,2531449),(1088,66524010545172),(1089,27918082128),(1090,30528992889953937791459348),(1091,21476401200),(1092,23689936944),(1093,175926021685293),(1094,3416373),(1095,25692699239112873404039188),(1096,10268639304),(1097,202317522141229),(1098,3121273),(1099,9076838540034976899143),(1100,1026904286313685016),(1101,436895898468384788),(1102,1148557009912398008),(1103,9445854497302006636713),(1104,1153060607593250925),(1105,3449209),(1106,1720444883154198590),(1108,8120680496),(1110,32039854985043497118474284),(1111,139649251532840),(1112,9335052421375286984858),(1113,572024229395677246),(1114,1531270607113969684),(1115,45943830283361617287807000),(1116,9334881263145278742681),(1117,202323562160225),(1118,229256563826748),(1119,21475328041),(1121,170432825540646),(1123,83571004375064),(1124,25568985148),(1125,69827377963068),(1126,21475328017),(1127,279249567927812104),(1128,846777897162416149),(1129,2213847999418284015624),(1130,1022420481855627428),(1131,1022418282630906004),(1133,1387177408264028180),(1134,10201063448),(1135,175930383663135),(1137,3449161),(1138,8043721778971679006760),(1139,9445881522749001547998),(1140,563009333559427132),(1141,1878056575655624777),(1142,1837526928593731665),(1143,13209264933140576059430),(1145,25502392379),(1146,563017030140821564),(1147,3449129),(1148,169328817643556),(1149,114861087508179586625536036),(1150,1135011021691650204),(1152,9335097462319832735945),(1153,684616968859017240),(1154,208915598884965),(1155,21475876912),(1156,9335097462319832735908),(1157,9408965512751395758175),(1158,9335160511064274591891),(1159,208915733127228),(1160,66527097954324),(1161,170428463489062),(1162,66526158405700),(1164,1878060425020088388),(1165,671089676497059908),(1166,1135033560404377661),(1167,208915733127276),(1168,170432825565222),(1169,25503432811),(1170,9335160511064878760114),(1172,114857250923208616981659720),(1173,1139540462862303411),(1174,23689936956),(1175,69825498415135),(1177,1261054627659587589),(1179,23623114825),(1180,1585377032077582388),(1181,2621487),(1182,1612349146651205673),(1183,193520556793887),(1184,3578997147710288896008),(1185,208915598884909),(1186,3514697),(1187,29319144656560684773179400),(1189,1531279404348096585),(1190,24696938544),(1191,106394032320669958513164385),(1192,27918999649),(1193,207266331443277),(1194,1878069770868924484),(1195,14021056788617746677780),(1196,37480722248671019093557292),(1197,12101501001654193168391),(1198,1116958684795764784),(1199,21475876905),(1200,572025880273805374),(1201,762659319474357767117593583620),(1202,123315119551121791237439564),(1203,69825498669118),(1204,544994935452770340),(1205,193522570109019),(1206,9445881522747927675086),(1207,130307430523052),(1208,4685909895568832315412),(1209,841883855432596264896902144020),(1210,13208332681420103868489),(1211,13209454080476299665487),(1212,66522131365896),(1213,170437120507942),(1214,13134568225872584286281),(1215,876569),(1216,6789217066326523355284),(1217,196819494412295),(1218,11807069267783719813182),(1219,108312969494662),(1220,175930249535519),(1221,1603336999258398788),(1222,14093884496543492988990),(1223,175925082054687),(1224,195720251220036),(1225,1720444884026376251),(1229,29058646076),(1230,186923084324932),(1231,1860056472475123774),(1232,1819524075560099884),(1233,14647975849153043619865),(1234,1477290092405530632),(1235,14942434715138039472204),(1237,1589840494832894014),(1238,572013783833526319),(1239,945856316234855744563084771390),(1240,572010483889283103),(1241,572024230268117086),(1242,1032519071120181582840877195332),(1243,1950234563733430280),(1244,1720444883556614203),(1245,222122824515644),(1246,135254830104647),(1247,1044962122042753190),(1248,12101519022649973981192),(1250,208915598770267),(1251,74357498236005667501834374),(1252,463904849701183496),(1253,436900846606368788),(1254,131407076245695),(1255,9408979025202096079020),(1256,5608382216040029224984),(1257,12987985061900918005828),(1258,756658070088278056),(1259,8120967262),(1260,8120967248),(1262,812187196989004174504355201049),(1264,170431214927919),(1265,3910970977696532865028),(1266,1612345298024800335),(1267,1585320400517718047),(1268,1612356293946564646),(1270,9335169523762027266236),(1271,8120967241),(1272,1585320401457192977),(1273,21475876924),(1274,572025879401390160),(1275,1603411766250586180),(1276,66526963810377),(1277,202317388062737),(1278,1612345298024783945),(1279,1720444883556876319),(1280,1720444883556900895),(1281,3726679198787797852180),(1282,479135186944389062720407051003895610646559),(1283,1121526065091354820),(1284,136900472537128),(1285,1121527164602982497),(1286,1153058409308528824),(1287,1720444882952806479),(1288,8265136760400524206236),(1289,1148557009912316094),(1290,1531279404348022804),(1291,1603340847884836900),(1292,572025880273862718),(1293,1531276106215890964),(1294,9224493560170953719986),(1295,544991083806138388),(1296,169328817643540),(1297,21475229727),(1298,8449455562006065258644),(1299,175930249560117),(1300,3539065),(1301,8120426513),(1303,135254830178502),(1304,1445702214193750041),(1305,17114554566),(1306,563005485268672572),(1307,454916894383292489),(1308,210015244730478),(1309,210015244730471),(1310,1657385140105904173),(1311,21475172383),(1313,77380661420850670529659086),(1314,197370860421158),(1315,1387137825643929620),(1316,1387164214594281513),(1317,1040457421158785193),(1318,175930383761456),(1319,72241877799447149084442760),(1320,202317522083857),(1321,138554371571901),(1322,175926021685289),(1323,175934544527401),(1324,202317522141225),(1325,208915598770229),(1326,13134581735571753304113),(1327,636377653938286083873711759529),(1328,1062977070777794597),(1329,21476401212),(1330,8523817020),(1331,69825901346857),(1332,68727597342768),(1333,68727597342761),(1334,110628150043578852197384245),(1335,981901280825409620),(1336,139654017433777),(1337,1148545463832297679),(1338,38387305887874955239481388),(1339,71335183677961894102401192),(1340,8120680489),(1341,14295171096),(1342,981897982155882520),(1344,16040902799),(1346,136351858229289),(1347,562979093231222815),(1348,13134536697925339783204),(1349,12818784304),(1350,75324666880020),(1351,9335097462319832539309),(1352,138005219885254),(1353,193520556646417),(1354,1153060607592603709),(1355,9335178538108174434461),(1356,9445872513898264363165),(1357,175930383761439),(1358,9408884439712303276198),(1359,1148557009912447198),(1360,311994441502579288907440308268),(1361,9335178530961348853917),(1362,140202833756358),(1363,202315508604967),(1364,911161349673182041492402323532),(1365,16710795288),(1366,1657368647431487533),(1367,32038674249289996760563716),(1368,3136225748696426758169),(1370,25703202876),(1372,14905541226990418763829),(1373,1657385142522028080),(1375,32039854985043494433767428),(1376,9335047910074916995096),(1377,59243969834169127742054424),(1378,7822122094977765023765),(1379,954848886466486293),(1380,71939646596761015184359593),(1381,1697926886695206991),(1382,1044962122310951047),(1383,262470492295739760873408970758),(1384,126037453499358650271703113),(1385,25636626539),(1386,10920927384338698674184),(1387,208915598762037),(1388,1396172513494868009),(1389,1720444885033345086),(1390,24696938537),(1391,4612176960270029504558),(1392,202317387915335),(1393,1333122117772058632),(1394,1387137825308483604),(1395,262472003637495232341699772420),(1396,12544168813478311010341),(1397,1720444882952634415),(1398,10773132750418941878293),(1399,1603336999258267693),(1400,9335083949869669654692),(1401,1842030525804879918),(1402,4095501482570561929220),(1403,1319612968828518444),(1404,10920801280799883427865),(1405,11363433067675876753413),(1406,4095641104608263618604),(1407,454916894383218708),(1408,15975119085003753037832),(1409,1783483730783207455),(1410,1612349146650951721),(1411,193520556679237),(1412,8120508447),(1413,8523817001),(1414,222108462866476),(1415,1035947774888738918),(1416,1477232909882040388),(1417,314473948358500805854194155564),(1418,981897982156013608),(1419,9445881522747390468275),(1420,1387176309222187044),(1421,8782530965129594421658007711662086),(1422,1819512527668027438),(1423,8264952076524132671509),(1425,1603338098971279396),(1426,633902378470167534939766292628),(1427,810733705034899477),(1428,1153061707239112815),(1429,455608179411777897988442202121),(1430,67705786457160230516817951),(1431,1657381293090275375),(1432,8120680495),(1433,991279),(1434,1842018978516606982),(1435,1720444884831682607),(1436,202318663221295),(1437,32038784961280735921094660),(1438,762659319474213650280250245124),(1439,69827176636526),(1440,76775866388575340004229286),(1441,8264843990133075779605),(1442,77380587539282836839481501),(1443,574473397570472579475550011524),(1444,55617266207344130883035289),(1446,208915733127269),(1447,1657385143259996197),(1448,1013431426018943123),(1449,111230362923552012587769936),(1450,911154699474099272590018265092),(1451,21475344431),(1452,9335128966624020021405),(1454,7379454300748182700072),(1455,126455716831366),(1456,102762421355449467036540948),(1457,32038858707716387775758340),(1458,262473513724754995070386872324),(1459,2400521),(1460,92367500075048),(1461,3910993494593413103620),(1462,1612349146650951731),(1463,1914090321282146352),(1464,30528513261094473547677716),(1466,9445872513899338244253),(1467,42041541452770861791971978035911262343),(1468,169330495365149),(1469,1819630178432172085),(1470,10920801280799883444231),(1471,69822545502228),(1472,6510067729),(1473,6198808653876867432469),(1474,115465624213971494951698470),(1475,8486204919017993052181),(1476,224857241894961),(1477,262468980252908922211569647622),(1478,544975689837912084),(1479,69827108929583),(1480,1819630179841818677),(1481,1819630179841818684),(1482,1819512527667970077),(1483,1387141674538803220),(1484,10469212185),(1485,1396185707030372393),(1486,14942191485018731257860),(1487,11806393638217872670749),(1488,1819630178432040989),(1489,96717976684280812918972462),(1490,106397278519729434342834205),(1491,66524614664221),(1492,1657394489109307437),(1493,14906410421716353663005),(1494,1878069770868924489),(1496,9482775008688068108361),(1497,1603340297994674249),(1498,135254830006355),(1499,12545173125540996358164),(1503,1720444883154100286),(1504,194069506760709),(1505,14611532850166615588910),(1506,954832946501156924),(1507,563017580701925422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8a43bcb090f15 0x195a453c0df01c6 0x2492455c0df01c6 0xbdc09448c1875e) (w 0x4b2094c1550016 0x2bc217bc0d101b2 0x2074293415382a6 0x894096481d85ce)) (q (w 0x55612381550482 0x164416d83a90941 0x15402d85d30bb2 0xff42c2884c918b) (w 0x2f0c1018b2e91b3 0x23c60e182d291c3 0x20a1cac4950729 0xb9c1f44083800e))) (q (q (w 0x4860908bc287d3 0x18a1aac75d06a9 0x30c3ce406382ee 0x1294530479d8e2a) (w 0x20941708a5b075a 0x2c09643ad8512 0x292c0a78b4691ff 0x69c47e49178876)) (q (w 0x103c160884491fb 0x249629985508583 0x14a43afc75f01e5 0x1682294c71f0672) (w 0x1d7c02d805501c2 0x11fc17984528ebf 0x10ec23f885485e7 0xacc06e48558a36)))) (q (q (q (w 0xacc55a8a38924f 0x24d64d1871e9263 0x1d224a4c7010be5 0x265e386899581ca) (w 0x6bc109499987ae 0x130c07842138352 0x214440c865281e3 0x223e5b8888e8ca7)) (q (w 0x26a616a81bb0d55 0x5e6308862502f1 0x2c724e1c28515ed 0xe4442946098c12) (w 0x276e05683b890a7 0x1f0243bc8770ea1 0x15f43d849df87b6 0x1f4429186af0fd6))) (q (q (w 0x27ae13c831b07a2 0xdc1de840d159d 0x276c32383a9084e 0x11e451280ad01ae) (w 0x24fc168827913d6 0x1ae431287fd0562 0x1adc42b86af10a2 0x1d441e887d10a46)) (q (w 0x11e612789df10ee 0x11e623c83d70fbd 0x11e4323c3dd1009 0xe9c1d48ace88f3) (w 0x7f24edc3bd0772 0x10b43d3866f00ae 0x191c23c887683fb 0x22945df8ba488f3))))) (q (q (q (q (w 0x1adc312882f10ae 0xacc29386b90d5a 0x21de3778b3a8c8f 0x5ac2f088ed13b1) (w 0x20bc452861504c6 0x39c43b81bb0d5a 0x384312890706d2 0x1ae42e582b30c22)) (q (w 0x11643238a650a4e 0x263456f854c90ef 0x209443b853104fe 0x229430883690d5e) (w 0x241c15986ad105e 0x299429386b90c4a 0x4ec3bc454d932a 0x13a209dc4f30962))) (q (q (w 0x1adc42b84231216 0x109a258c6b50c8a 0x268c0654877880a 0x129c4e288ec8197) (w 0x164c4d284ae9217 0x60457c815b0262 0x263603288e311ee 0x269615c840f1165)) (q (w 0x167a25cc4b90685 0xa3c51a49df81d6 0x29644c6869a93d7 0x8241c88a0b0982) (w 0x18b449d85f2931b 0x19bc31287591782 0x24dc332882511e6 0xe14180875a9277)))) (q (q (q (w 0xf2423785808eb7 0x28b629d858e88df 0x1c0407980e31669 0x213c06f83390e3e) (w 0x118251ac93f0e22 0x29061d284f3137a 0xbba530c2af0b39 0x23b44ce8a1b0046)) (q (w 0x1d6409085f90c4e 0x2ccc2dc8427085a 0x2a0e27781f894ff 0x24e2559c40715bd) (w 0x148c35b88570eae 0xd6e1ad879b0f2a 0x3fc25082ff1769 0x1adc4a286af10a2))) (q (q (w 0xd6e1eb835a8eaf 0x20ea023c04702e9 0xd6c0384175868a 0xd6e05a8aae80e3) (w 0x17a21b9c37308b9 0x15042bd45e9862e 0xaec13347958a2e 0x91a10fc539043e)) (q (w 0x207a133c8d5077e 0x5e447c43bf90fe 0x24b449b41798b5a 0x205c5078a748f37) (w 0xc8444b84e8903f 0x5d620e81749077 0x13440b381dd03d1 0x18b243fc2bf03c2)))))) (q (q (q (q (q (w 0x1b240f448978dde 0xd440738ae683d3 0x3cc1d483a7003e 0xee43c78427085a) (w 0x214435c85cb017a 0x148c35b88570d5e 0x29d61b7842c9273 0x6aa057c0af12e5)) (q (w 0x18f456241ab912a 0x11e438a463d80e2 0x190e32183c8912b 0x25ce26e81a714ed) (w 0x10ec525832d122d 0x9ec1f3432d88fa 0x2abe27886c087cf 0x287255ac3d50fbd))) (q (q (w 0x2a721f6c54507da 0x269c5c8454582de 0x2ade14685f8953b 0x902557caaf0461) (w 0x12944314abd853a 0x28dc17385fe958b 0x129c1ec87050686 0xb403845ff8e16)) (q (w 0x2214279888e959f 0x217e1f4885e910b 0x2e0a1abc22b06ad 0x23ea447c0ad157a) (w 0x23ee2538819104a 0x19e419480570275 0x1be209dc2e70396 0x4e44424679934a)))) (q (q (q (w 0x1004537488585ce 0x18045674a6f87ee 0x236a55ec7810e16 0xcec5bb48db8436) (w 0x10ec13984dd138e 0x18ce1ee863284e7 0x7f24a4c0e11291 0x28dc3d383a900ba)) (q (w 0xac2d1405d8722 0x227c48b8a4b14be 0x7f623e843b0a26 0x26ec58e8b0d16ad) (w 0xac444445a38b3e 0xbd452982669113 0x99e21d8451095e 0x120c21d84d30659))) (q (q (w 0x6c01e873885eb 0x21bc3d3889b0752 0xfc001432d946e 0x16b449082330007) (w 0x134e10d82b30c22 0x7f41ea85ff0e11 0x2aac1ee83b507b2 0x227433c86328bff)) (q (w 0x1c2412885ff0e2a 0x19e624183dd07aa 0x19e4277890310a5 0xf54384889d0c66) (w 0x1c2c12885ff0e2a 0x1c1455583b503fa 0x7f624183dd07b2 0x15841e285450535))))) (q (q (q (q (w 0x144c2c1853b109a 0xf6438245458906 0x86c001824c8bff 0x1c414488c88007) (w 0x281c44c467983fa 0x266c32c83b705c2 0x296c2a884a509de 0x7f403882890cf2)) (q (w 0x284a33cc8dd1556 0x9be20e88c104de 0x12d4416835d140d 0x1ec2b7826f14fa) (w 0xfbc21d84830a26 0x14fc1138a1c86bb 0x8cc0758b8a844f 0x86c2d684d3045e))) (q (q (w 0x134e39f83b68467 0x8cc32c87398db2 0x6dc23981d70982 0x27c1d8822702e6) (w 0x281c09882e1130e 0x120c28984b51212 0x1c3c55581fd00e2 0x18cc1f7876f0876)) (q (w 0x2433c871506ba 0x15c448187088e7f 0x130411986d907aa 0x5cc0db847303ae) (w 0x197c04f83b1044e 0x120c289813102a2 0x10ec38780711556 0x18cc15983ef0ede)))) (q (q (q (w 0x215204fc00906ba 0xec417c822702e6 0x11ca429c3ef000e 0x22660b981b7149e) (w 0x2a5c2608a0b0e11 0x1bdc277829b1472 0x21441c586d9076e 0x56c490860b0c22)) (q (w 0x22640d7853f1682 0xb84429865f0056 0x18cc39f809f095e 0x10ec3b783ef06ba) (w 0x241da84830a26 0x1c540fe80711556 0x214439c409f8cf2 0xd76490860b0c22))) (q (q (w 0xe2e37b81b50859 0x2b0420f84d5153d 0x1c141c8838b0a8a 0x1c40048aab07b2) (w 0x1c541ea870903fa 0x8b4496438b8cf2 0xb9c42f8423084a 0x24840ad89be8847)) (q (w 0x1e8401e8778884b 0x72c4a582e50282 0x183c428881907d2 0x101420584250c16) (w 0xe4443782ff0846 0x18cc2ff82b305ce 0x2aac04f870b0716 0x1c2438781fd00e2))))))) (q (q (q (q (q (q (w 0x27e1ee848307aa 0x50625382e70c0d 0x4b20e5c3dd107d 0x2e0058011002a) (w 0x1ebc038401587f2 0x31e063888483fb 0xd0c1bb813b0d8d 0xb9c0298a370c92)) (q (w 0x9ca029c391094e 0x11f4289807b09b2 0x9ce42484ae8277 0x14e38780531555) (w 0x1c121a1c3dd0df1 0x282c1ec84c10af2 0xac404f86ff157a 0x17fa1bbc3dd0396))) (q (q (w 0xddc1ee86ff00a6 0x72c1a1809f1556 0x88c1f68a7c80a7 0xa6433681b70546) (w 0x227426b8257151e 0x282c03d853b0b06 0x1c2c38a843b08fa 0x240e5809f07ba)) (q (w 0x8244e8434380a6 0x130404f86330dfe 0xd0c38581cb1416 0x274c259434387ba) (w 0x29240eb877b002e 0x223413c829b125e 0x215c30f88e30c3a 0xdde15882d50c46)))) (q (q (q (w 0x2dc0648b9d0c11 0x4e444282cd128e 0x1df2166c2b30436 0x21321c5c77b05ce) (w 0x229443c43ed8b06 0x18cc1598bbf1736 0x1e6425284a910c6 0x208441786a30eba)) (q (w 0x9e4142827b1032 0x166c2f285e30bda 0xe44104813915aa 0x4d209cc3430396) (w 0x13b42758447071e 0x2294432870302fe 0x132441788190c8a 0x187431084970996))) (q (q (w 0x82416a88670c36 0xb9c16641358566 0x129434c8798859b 0x1be2211c863136a) (w 0x82421186330212 0x17437b82a10722 0x72c1a1870705ce 0x1c3c04f86ff0e0a)) (q (w 0x1c402983dd0e2a 0x1a541bb86f880bb 0x15c31981230846 0x8241c88139059a) (w 0x17406388850dee 0x72c22c870705ce 0x14c38a870f0012 0x27c1ee86ff0e0a))))) (q (q (q (q (w 0xf6428e8a7b0686 0x14e18b84748013 0x1e02008c01111fd 0x2202bc7d5005a) (w 0xfd4008405d9046 0x952008c3fb16a2 0x39439d409f894e 0x39c2dc8abe818f)) (q (w 0x10ec13941099266 0xf54411412388fa 0x23420e5c0090273 0x5041b0876b04f2) (w 0x239a12ac2e71032 0x27a139c4d5083e 0x101c19c409f85ce 0x1d7c08888290816))) (q (q (w 0x172c4288825105e 0x10b433786650cc6 0x14ac05c42cd8722 0x238c4ee43438782) (w 0x18d419c866705c6 0xe444b3875f126e 0x5aa1bbc2b3177e 0x21e42f0826301ce)) (q (w 0x1c4410182070672 0x188c337890705a2 0x2efc1bb85c90b96 0xacc4b38821105e) (w 0x1c444b2842a82d7 0x5ac2e086630ebe 0x1e143be89670722 0x263401643778566)))) (q (q (q (w 0x1c422c837707eb 0xd0c1bbc1cb0012 0xfd403843fb80e2 0x1df2211c0090396) (w 0x1e143c583cf059a 0x240e583fb0846 0x14f41518b14859b 0x1e2c2c182730542)) (q (w 0x1e141e7877d1276 0x240e580710a26 0x72c03883f507f7 0xb3616686330012) (w 0x9c16f817100a5 0x10144cf40538906 0x13c07989bf0b82 0xb7e0b88317033a))) (q (q (w 0x162a1facacd05ed 0x21ec09644758542 0xa423b858b062e 0x26040b781ef09ae) (w 0x135c23a402987ea 0x1cda1fac9810482 0x11d6210858b0ae6 0x644538837f0099)) (q (w 0x18cc11f82b305be 0xbdc23a85830542 0x11ac23483f5015a 0xa4281850b0a12) (w 0x227c12884210982 0xb34241851300e2 0x14a014c0090396 0x72c03880d901a2)))))) (q (q (q (q (q (w 0xa841e3858a809b 0x61c12081af1592 0x140c285804d1302 0x72c2108029004e) (w 0x144c038889f04a2 0xb1a014c2cd0906 0x23ec3a340538aea 0xb4430e80e50ea2)) (q (w 0x90409882790542 0x9c026850b11ae 0x94444f80531416 0x1c400485130906) (w 0x9e01482a70396 0xb41fd83770c65 0x2401381cb00e2 0xb60e58a0b079e))) (q (q (w 0x9c153857907f5 0x72c01680290982 0x2d4a013c029058e 0x28541de805705c2) (w 0x199433488510c8a 0x10840388391126e 0x9c38e80bd0396 0xf3c211877d0012)) (q (w 0xb633189368053 0x136392872d02d6 0x6145ca80e700f9 0x172c48382d10406) (w 0x38449b866f0c4a 0x134159802d105e 0x18cc1e7817708b2 0x240e580270052)))) (q (q (q (w 0x53c13382f4805b 0x136241807104a2 0x27ac3e8857d0f45 0x1f1a029c3910636) (w 0x14c3f287eb1276 0x1404004804d079e 0x1c40148483005a 0x1cb449d404d8396)) (q (w 0xf3c02687250e66 0x120c01685010012 0x72c01380710052 0xa62648ade804f) (w 0x9c016c5990011 0x1363128a62804f 0x1eca013c3d9004d 0x1dca029c3cf07b2))) (q (q (w 0x2efc103820309c6 0x25ac2dc842d120e 0x1b44332861d0566 0x3464d5842680af) (w 0x1772016c3d90059 0xa1c05d416b83b2 0x10ec01a8a068177 0x5cc2c9403588fa)) (q (w 0xd40ab83c5096e 0xb418d833f1162 0x143423e843b079e 0x8ac1148007014e) (w 0x30c5e240a7804e 0x9e40ce804f11a6 0x29c429583ef02e6 0x25cc2b181310c66))))) (q (q (q (q (w 0x12d4091882d0aba 0x8ac28380a70016 0x10ec1e78009004e 0x1772053ca0b08fa) (w 0x6ec13d803f0f96 0x241c16888c30312 0x1b6431286110b5a 0x14bc10d82b31472)) (q (w 0x5dc0eb83c3143a 0x4c431984dd05ba 0x12d4091882d12e6 0x116405388c10016) (w 0x9c11580090a26 0x10ec50584c1079e 0x21444ed40a788fa 0x2a02bc72d00ae))) (q (q (w 0x15a0abc3f70802 0x15e15980bb01ce 0x15c39282870f35 0x18cc15980d10816) (w 0x10ec01683ef0ade 0x282c260812b08fa 0x2405381570c7a 0x15e1e780270456)) (q (w 0x193444e855912e5 0x24077851304ae 0x11f421d80270456 0x17450580a700ae) (w 0x9bc005405787aa 0x29dc32884b509ba 0x10ec013822b0a26 0x1760d781a908fa)))) (q (q (q (w 0x55c15980bb0e4d 0x13741e28a0b07e2 0x9bc13a863305ba 0x9c0048513075e) (w 0x6bc23e843b07aa 0x89a053c0570a7e 0x281c0a882d90762 0x29c00584b50246)) (q (w 0x4ac02b805d0ede 0x1584295819e80af 0x21ac10b827903f6 0x7d40db853f0436) (w 0xcec01a84b70256 0x4b40a884af0056 0x164c0ad876f0762 0xc54238813b0c66))) (q (q (w 0xc6c23e843b0a26 0x9c11583cf005a 0x1baa02ec05700f6 0x25c1ae8217041a) (w 0x1742ac8a0d031a 0x12bc170802f0056 0x86c1d8812d02a2 0x1ec319833b006a)) (q (w 0xde4260859302b6 0x11c409d876f06fe 0x11f421d8513062a 0x8ac1e7802d0636) (w 0xdf41e48057004e 0x11f402b831508e2 0x1772017c5130876 0x1de201ac2d104f6)))))))) (q (q (q (q (q (q (q (w 0x30c57f405785ca 0x72c013800900bb 0x3943a3402d805a 0xbc004802d00f7) (w 0xbe33a8008805b 0x2172016c3cf005a 0x179c00440a784f6 0x1804004402d805a)) (q (w 0xba004c02d004e 0x10ca004c009079e 0x94403840278742 0x18c40dc89a0805b) (w 0x46456d8a1709ce 0x279441786770c8a 0x20cc35f86c50d8e 0x130c1658437169a))) (q (q (w 0x11b2017c531094e 0x241441986bf071e 0x14c421b84c3094e 0x211205dc5310b0e) (w 0xacc26189ad0ee2 0x4ee0b1850e8247 0x2d320b9c2a914c1 0xcf205dc0bb1062)) (q (w 0x17042e5867d0cde 0x130c16041858986 0x63627789b2830f 0x2e0c3c78b070071) (w 0x64637f87850e3a 0x13d42798b610311 0x1abc42886b90b5a 0x2d3c22341cb8186)))) (q (q (q (w 0x103c2df41d98956 0x8a60618038844f 0x1cea06dc0db00e1 0x209432288e11156) (w 0x19943348bc10c4a 0x1bfc1c889370cde 0x1e0c3c283dd1412 0x9463c5877d0012)) (q (w 0x94212bc3dd0dfd 0x3540384251879e 0x896112807081ab 0x13a2133c85103f1) (w 0xb52137c4cb01f6 0x191435c86250ad2 0x6e458c42758d6a 0xa1432082d70d82))) (q (q (w 0x196436589568583 0x5260a48070858f 0x1c211fc23f00e1 0x90403842438486) (w 0x91612280708483 0x1c2123c24700e1 0x33c03840d981b2 0x35e06b8070819f)) (q (w 0x1c2127c24f00e1 0x88c038414d829a 0xa5e14b80708447 0x96a0a7c14f00e1) (w 0x8ac12c425b8456 0xa86150807084b3 0x1c214fc29f00e1 0x714038429d853a))))) (q (q (q (q (w 0xa6614c8070838b 0x1c2165c8d500e1 0x1ec403842cd91ae 0xb76413807085b3) (w 0x1c216fc7a900e1 0x2e403842f5944a 0xb2616480708173 0x2c7a1aec68500e1)) (q (w 0x2c5c03843778456 0xdfe1158b2686fb 0x1c21d8cb4900e1 0x2c9403843c389fa) (w 0xf1e45c8070878b 0x1c21e0c3c100e1 0x8ac3ce43ef90f6 0x4a609480708457))) (q (q (w 0x1c217bc2f700e1 0x54c038415582aa 0xfc623c807082a7 0x1c21fac89500e1) (w 0x2b4403843fb911e 0x95612a80708847 0x2eaa038c34300e1 0xd0e159890706d2)) (q (w 0x79617688b503c9 0x741dd84f70311 0x243e44369803e 0x10ec17944478f9e) (w 0x32409b888085e7 0x3243b1823688d3 0x11ae35c85ad0d5e 0x85a236c0bf15f5)))) (q (q (q (w 0x16e210bc1670406 0x167c09189a71782 0x39c5bf8b1d04f6 0x259c0618ab101c2) (w 0x11d639789e28247 0x271413080fb0fcd 0x20940d58acb09ce 0x286435a86450d5e)) (q (w 0x14844a986ad105e 0x28b427d40fb8a62 0x21e20d5c5170b02 0x129c41289c510da) (w 0x88c14b824488f3 0x11f613f8ab6852f 0x120e3c38b7d0b3d 0x2aba257c4d50355))) (q (q (w 0xf7a259c88d104a 0xf7e29086ad105e 0x19f412684f50229 0x58c35c86ad0c22) (w 0xa9c5948b0489b3 0x136635684d90cfa 0x2eda217c42f0791 0x177226ec88d10a2)) (q (w 0x16b40d18b1b050a 0x3c615980f08347 0x20bc41589931625 0x80c1038387071a) (w 0x25f43ba881b0ce6 0x13ee261843705ce 0x13f62788a4513d1 0x58c49340dd81ba)))))) (q (q (q (q (q (w 0x129c25c45018986 0x1d6c18280568973 0x15e173886f1296 0x9b205dc4b90175) (w 0x9021d6c289075a 0x180a281c2a101aa 0x13a40f1c1e303ce 0x89c29141e783fe)) (q (w 0x1426112824083ff 0x1682287c0c70dfd 0x103c15e4513807a 0x14ae1e8850e857b) (w 0x14f63c681ff0e75 0xfb204bc1fb012d 0xf543bf43ed8a22 0x14fe4ff873a8a23))) (q (q (w 0x151629086ad105e 0x81c11781c109cd 0x9ec5cb4559850a 0x81c47884e68abb) (w 0x31e06382568ad3 0x2c522a2c5450f12 0x20b420f841d096a 0x275c3c4825107da)) (q (w 0x15162a2878d0eaa 0x1dfc2b7c3d70a1d 0x25e22a2c5450af3 0xadc57545938e02) (w 0x16fe1eb877e8b37 0x1e222e4c1b911f1 0x15143c1800916ba 0x1dfa2f0c50f0b7e)))) (q (q (q (w 0x243c4866b084e 0x15143c185e107a6 0x146c2028a2e8a8b 0x2d140c845e18622) (w 0x172c3bf87550b1a 0x215c35788510d72 0x1df43c485230d6e 0x2c541b58a730a56)) (q (w 0x11fc004843b1202 0xf4c42a876d03ea 0x6462a285e107b6 0xe9442883fb0771) (w 0x148c1e486af0a1a 0x6443c5835704ba 0xc440fa83db0dfe 0x10143aa876d10aa))) (q (q (w 0x243c4851b0a8a 0x1dea0c8c52b0efa 0x2412ec78913de 0x1dfa0c8c5790322) (w 0x27643c4435793de 0x6c415381aa87f7 0xd0a0d8c0090842 0x30c001434380fa)) (q (w 0x178631787648007 0x13a427281bd0bdd 0x203c20a838d0cb6 0x18940e18a9a8bff) (w 0x3a303c51f0d72 0xca4190801b0752 0xb8c1c683bd076e 0x2b7c30385f3072a))))) (q (q (q (q (w 0x251435788510f0a 0x14ac3be851f0d6e 0xe345d48878801f 0x1e142ff800f09ca) (w 0x147c35a86450986 0x1514208873a801f 0x10f42a2823d001e 0x3e0c887830f12)) (q (w 0xe1c170843506c5 0x19140078b1112ea 0x1adc35a867d128a 0x1e24248851f0d5a) (w 0x1e0c261831b0a8a 0x16244c2400f8322 0x2b6c2b6878b0a5e 0x20bc35186250986))) (q (q (w 0x3a1b1cb690d2e 0x151411e877f07aa 0x16261ea8788801f 0x264c36988a30a3e) (w 0x17fe15687830986 0x1ab4303c82f0e5d 0x2aa2304c7890a46 0x1b5c32288570e22)) (q (w 0x9442a4872f0daa 0xe44203840b0c12 0x1e0c26185ff0efe 0x9bc55389e88bff) (w 0x1ab4417867d0986 0x2562137c6b50c8a 0xd8c1018b390766 0x6840c88783087a)))) (q (q (q (w 0x25643228b388767 0x1e2428f8a190d6a 0x1e0c261838d0766 0x104411e877f0342) (w 0x3c39d82c30826 0x10f42a281910bfe 0xd8c10184e88343 0x684137851f0f12)) (q (w 0x17fc007823d0efe 0x1e0c2a2843d0986 0xf4c3bf400f8322 0x104420983388343) (w 0xadc2fc873b047b 0x1e144a98adb04c2 0x15440e186ad105e 0x1abc412891f0a62))) (q (q (w 0x6443c185450a42 0x13b431781188587 0xd8e4c9856d0bde 0xd8c13783531671) (w 0x1ae431282b90ad2 0x1914356882f0cfa 0x104420984c30d6a 0x1e1429082c30e76)) (q (w 0x6443c18545087a 0x28243c44191801e 0x1cea007c00f0322 0xf641fd4191881a) (w 0x22aa137c3d30efe 0x172c38f80390182 0x148c35788510d72 0x1cec204826f071e))))))) (q (q (q (q (q (q (w 0xf4c3bf85450f0a 0x14ac3be83db0dfe 0x1dfa137c3d90f12 0x9bc2a283d30322) (w 0x9be4f787888323 0x644161c77b04a2 0xd4c1f6825c86a7 0x1014007878d0322)) (q (w 0x3e2bc87550a8a 0x1dfa0c8c03f1225 0x9762b785490586 0xb0e3bd856f06ad) (w 0x1304272868f126d 0x1e244318a9f094a 0x2c5420f83910586 0x3c1fb84010542))) (q (q (w 0x1e2c2b7877f0ef6 0x47c0f642c384ba 0xa8c079829f009e 0x100c2e5836506b2) (w 0x146449b81750cde 0x2e0c03086e30012 0xf7437f852b0efa 0x1dec007877f0b06)) (q (w 0xb0c12e878b0ade 0x1dec2b7877f04de 0x1df40da8936809f 0xa6c56240618a56) (w 0x2a7c26081f709ca 0x191428f87891426 0x24dc33386691146 0x100458a841f0722)))) (q (q (q (w 0x13c030871d07ee 0x15bc3bf800f0eaa 0x3e12e878b0ef6 0x243c18a010e75) (w 0x20bc451851f0f12 0xe4430686630cce 0x1e343bd856f0efe 0x6b44ed400f801e)) (q (w 0x1863648b94809f 0xe208fca3113e5 0x2e920dac3bd06a2 0x148c35c862513aa) (w 0x19ac213842d06de 0x3a0f6c7850e3a 0x912007c50f07b6 0x296c502425d8f26))) (q (q (w 0x129c4aa86b10eb2 0xe5c4ec426f904a 0x2a7c1bc89cc853f 0xfec00482511426) (w 0xb0e1c183d30efe 0x1e2413c82a304a1 0x1b8c312829f119a 0x10ac58a88e50cde)) (q (w 0xb0c202841f083a 0xa7e1e9877f0706 0x2822161c0ad0489 0x137c50b43518636) (w 0xb7431a81310232 0xe411480ad166a 0x2064428878513b2 0x1adc42b85b90d5e))))) (q (q (q (q (w 0x1ab433e84371306 0x1df429386b90b96 0x3c3c087890a56 0xd4e1b5831b0dfe) (w 0x24fc43c825f0589 0x1b8c04782030e76 0x6c41c089a905aa 0x1e0c25784d5054e)) (q (w 0x189414f878506a6 0x1adc42b85b90d72 0x1dfc1a887890a4e 0xc341b583db07a6) (w 0x23c11482a0811f 0x1ae42e5878506d6 0x215c2dc86af10a2 0xd443c485270d6e))) (q (q (w 0xf4c3bf852b0efa 0xa82047c3db0dfe 0x2ba0d8c279077e 0x3c3c087850186) (w 0x1abc42886b90b96 0x1df429386b710ae 0x172c057430d8a56 0x215c35788510d72)) (q (w 0x15521a9c5270d6e 0xcfc08281af0426 0x12f4003800500e6 0xb7408981cf02b2) (w 0x1b8c0e98353015a 0x55c0d886fb0ac6 0x1e043c2853b011e 0x1df429386b710ae)))) (q (q (q (w 0x1e24007830d0a56 0xf4c3bf829f06a2 0x1a42003c3db0dfe 0x10b4213826f138a) (w 0x16e43578825094e 0x1ce29386b710ae 0x1cc3c58877000d 0x1e2429386b710ae)) (q (w 0x159c1e9877f06a2 0x1df400787810f0a 0x1ce29e80078a56 0x2e4c0ec872f0529) (w 0x189434b86d50c2e 0x1a0c06188ed134e 0x10b421386870cfa 0x25ac2dc833d015e))) (q (q (w 0x214421b81850986 0x76443c408f9032 0x1cbc203840b0d1a 0x20bc29f864503be) (w 0x198c33486250cfa 0x1e0421b87850cde 0x23c057c4c3001e 0x14ac3be87851032)) (q (w 0xcf2047c00f0f02 0x130c04786650cfe 0x9443c18549086e 0x1e1403987890012) (w 0xc6c083800f0f02 0xf6c37f80070f1a 0x8b425040078342 0x26a41aa88170c2a)))))) (q (q (q (q (q (w 0x1e1439d82b91536 0x206442886b90c4a 0x20bc2cd87030d5e 0x14ac3be85270d5a) (w 0x1dec083800f0f02 0x11e2039c549000e 0x250c2a78b391596 0x1abc41284a70a62)) (q (w 0x1282047c6b50c8a 0x13cc0e581430042 0x206442884450896 0xe2c4ce41058d5e) (w 0x1c29386af10a2 0x14ac3be800f0f02 0x5fc15b8b308227 0x2ce457b810482b3))) (q (q (w 0x149c35a864502b2 0x11c417f89c082b3 0x11140828435118a 0x2514357881910a2) (w 0x17d42f041058d6e 0x146c08284a909be 0xab441584c10f06 0x1e140ac85390e5e)) (q (w 0x1adc4a286ad105e 0x1e04295877d0a4e 0x12ac40e4105801e 0x414588807282b3) (w 0x124c1c5811302b2 0x1e2c35b89450a3a 0x1c3bd8527011e 0x14ac3be800f0f02)))) (q (q (q (w 0x22bc2b840738f0a 0x20bc1c584c91622 0x159c35b89450d5a 0x3c3c0877b0a4e) (w 0x26740bf408f8a56 0x1cbc27284e90406 0x15dc05b85a0820b 0x10d4544801d142a)) (q (w 0x18bc31a84710baa 0x130c3c187650a36 0xf417f81050982 0x14ac3be83290642) (w 0x16fa082c00f0f02 0xe2c04781050722 0x2064428851d0926 0x2514356882f0d5e))) (q (q (w 0x149c35a86450d6e 0x1e04003877b0a56 0x1ce03986ff001e 0xa8455189370efd) (w 0x27c4033408f8ef6 0x165438f85b31622 0x2852082c0b7035a 0x30c082411390a2)) (q (w 0x12a4428899d0226 0x1d345ac8564820b 0x44e1fe85850cf6 0xe44190803d0209) (w 0x56606481e4820b 0x44c3bf87a1020a 0x129c3c5853b011e 0xe2c3aa8785094a))))) (q (q (q (q (w 0x1abc42886b90b5a 0x149c35b8857128a 0x1c3bd852b0efa 0x1cc3c6800f0f02) (w 0x1dec295877d103a 0x1ce0078781000e 0x2ba047c9b51105 0x1e3449b86651032)) (q (w 0xe4412882a1011e 0x243c087830716 0x1dec0398789001e 0x1444295877d000e) (w 0x1622057c0730f12 0x17412b410580e6 0x3c3c0852b0efa 0x1e2405781050efe))) (q (q (w 0x1e003877b00e6 0x14bc27689f70ac5 0x1760e18838801f 0x1ce4288ae907d1) (w 0x74057c30b1381 0x176c31785770002 0x2a241d383390bea 0xdb44e0400189e6)) (q (w 0x28441f641058652 0x242c1817512da 0x1c0f641138a2a 0x1e2bc80c70f12) (w 0x2a00ac3f30029 0xfe41f989db06d6 0x1abc1738072818f 0x1a9c0048b0e80e7)))) (q (q (q (w 0x2b1c1bf8706830b 0x1eec5d987e48343 0x6c624185f6835f 0x18442e580e10685) (w 0x147c35c80e70c4a 0x1f6070807c8397 0x1ce35780730c6d 0xee01d80431381)) (q (w 0x177a021c1910bb9 0xaa40d841d98322 0x9ec3c341df855e 0x157c4b7856083cb) (w 0x84e3ed871483db 0x130c33e882f1709 0x95e1e9870484a3 0x21e447683870e12))) (q (q (w 0x139c27282030bf2 0x23ca137c70f15fa 0x8ba14ac6af104a 0x6b40a2830716da) (w 0xb2a14fc5d70192 0x213c3d642ad84f2 0x6c28942b7884e 0x134a16ec3290642)) (q (w 0x1ab441786af10a2 0xc2e10d8834860f 0x174c07080e70b21 0x1f4a194c963061b) (w 0xca219ec8090c02 0xca629186b90b5a 0x148c27785a50d5d 0x209440a433f922a))))))))) (q (q (q (q (q (q (q (q (w 0xd14201434390a2 0x6344e5433b8676 0x116c5b785c6831b 0x19401883e101e6) (w 0x21d42b640318412 0x85c159812286a3 0x67c00341238436 0xd4e2858240833f)) (q (w 0x1f540a7c14f000d 0x33c112824286ab 0x33e067850886af 0xd6617383931135) (w 0x7f21b2c50d047d 0x9da0fec8610cee 0x19f44fe42778446 0x23a42768663178e))) (q (q (w 0x288a1b6c8f5085a 0x1014104839110b6 0xe4442f43818e9e 0xbd412381310fd2) (w 0x10141c08007108e 0x18e440c8b228703 0xbfc18b80ff0fe6 0x4c428682e70792)) (q (w 0xbd412382410fd2 0x8243cb42f5849e 0x1d3c15882f5000e 0x1f743e783810722) (w 0x14641eb83d11122 0xa4c141835a85eb 0xe06283824086b7 0x1a037c06f000d)))) (q (q (q (w 0x364122419b8336 0x384073806a81b3 0x2f4167438b92f2 0xbe01787b8872f) (w 0x28f21d9c3a50c85 0x10242c088790982 0x215c3228427080a 0x1adc35a8389071e)) (q (w 0x2a1f0c52713b2 0x279a1f9c41d083e 0xa14579887911da 0x4960b1812487ef) (w 0x5d21fcc3ff14dd 0x145c13941758a32 0xfee0048a4284e7 0x6aa1ffc4971541))) (q (q (w 0x132c01441ab8012 0x100614484b28053 0x22b2201c51708dd 0x3041b441bd837a) (w 0x846108800686d3 0x1a0a4c149000d 0x120400344118912 0x111624580068827)) (q (w 0x1a237c485000d 0x1dc003420f841e 0x1e603c800680ef 0x1a03ac075000d) (w 0x534003406d80da 0x5b60b68006829b 0x1a0b7c16f000d 0x52c003417182e2))))) (q (q (q (q (w 0x5460a880068297 0x1a0c7c18f000d 0x62c00341938326 0x93e12780068317) (w 0x1a016c02d000d 0x6540034197832e 0x6760ce8006832b 0x1242003c199000d)) (q (w 0x5dc12c419982ee 0x96609882c282ef 0x167a23cc14f08a5 0x1fba240c2db014a) (w 0x262241c7f90012 0x222a022c09d008a 0x2cb408d4099850a 0x19410489c8813b))) (q (q (w 0x13d44bd879e8237 0x19f458281150982 0x1c9a08ac1631042 0x33605680cd148e) (w 0x121606b814d048d 0x12260cf8b5f0335 0x21c2245c38d12b1 0x4b2248c0250046)) (q (w 0x1bc03a819306ae 0x9fc14687868327 0x128412c8a888927 0xcae1958a3284b3) (w 0xa644ed837d0585 0x4ac5bc8013029e 0xc8c13481ec8587 0x58c47741ed858a)))) (q (q (q (w 0x1ab433e86b90c22 0x9cc00a884c84d3 0x1fac039852484e7 0x25f2191c7d10e2a) (w 0x2a92250c70b094a 0xbfc26084af89fe 0x9a620c84d904d2 0x52c03f821103a9)) (q (w 0x12dc0a5845083ab 0x7240e7819e8297 0x12ce2cf8b7a839f 0xa7c2eb84f51679) (w 0x2bf443c85f313fa 0x12f65c48338853f 0x16e449f827b07ed 0x1ee43a086ab13c2))) (q (q (w 0x184410d89ef0dce 0x22ec35b88570d72 0x132e29086b50c8a 0x2ab2269c9ef0f65) (w 0x12441de44ff8376 0x214435c85ad0192 0x12ca284c5210d5e 0x2034158816901d2)) (q (w 0x1ae428486110c4a 0x1f143eb87450a42 0x123a265c4cb0fb2 0x6760ca819d029e) (w 0x98c27a897710f1 0x1aac0ce815b049a 0x24fc59981fb040e 0x147451182b10b72)))))) (q (q (q (q (q (w 0x19f435c86110c4a 0x22ec35b88570d5a 0x98e29386b50c8a 0x28ac13180770dd1) (w 0x27bc3a087b9049e 0xd5411f42638996 0x86427a84f704b2 0x7ec0ce815b049a)) (q (w 0x147435582d504f2 0x214435c86110c4a 0x1ed429286af1032 0x1bb403b82b1049e) (w 0x98c3e287451456 0x384259419d8996 0x304177899c84b3 0x14740ce83e284c7))) (q (q (w 0xd564118708833b 0x2362259c73d13c5 0xf5c0ce44cb8832 0x80c14a829e8a1f) (w 0x18942358a690582 0x1ab433e86b90b5a 0x44414488bd124a 0x149c357882510a2)) (q (w 0xff41bc8432852b 0x10642c287610cf6 0xefc4e18962853f 0x1ff438a850907ce) (w 0x16b4095843d0996 0xc8a160c5270d72 0x106409582c111b2 0x184410d89e10a32)))) (q (q (q (w 0x2d92160c5270d72 0x1aa41f380730a12 0xdfc39686f71102 0x86c30889e10582) (w 0x149c35c85ad16f2 0x1ce287819d1332 0xe1c10184cd09d1 0x5142e985f10b3a)) (q (w 0xf9c20082370382 0x1c340a081110186 0x2094144892510a2 0x2b5c144846b052a) (w 0x209435c85ad00e6 0x149c35786b50c8a 0x24444fe40738a1e 0x1ba408e829e846f))) (q (q (w 0xa9c5d386c30e46 0x1c1214ac7c10e9a 0x1cc14a83d70c02 0x298c3a64073833a) (w 0x2e84073807c852b 0x202c14a875080fb 0xa5629386b90c4a 0x7dc2af82c30941)) (q (w 0x1d3433d836b0982 0x22dc2c2853b0ec2 0x106421085670e2a 0x53c1be82448583) (w 0x25f405680bd0e52 0x157c00984a5018e 0x14ec33d88690982 0x179c20c84210b0a))))) (q (q (q (q (w 0x19f414a82790582 0x1abc42888190d5a 0xf5c29386b90b5a 0x31c4bf870e818f) (w 0x1cc0ce899907ae 0x22c0368092818f 0x4ac14e82f7021a 0x204046800a8127)) (q (w 0x2a040c0450136 0x20604083a1073a 0x26c03f808b036d 0x2040ba8431008a) (w 0xf22022c12b00da 0x14641a283af0632 0x2a4217843280ff 0x20c08783a1025a))) (q (q (w 0xd6a041c00b0632 0x13c427689e10082 0x27141374041818a 0x8dc01b844c8117) (w 0x1abc42880ad05ee 0x27f2046c6ad0cfa 0x24542fd809b89e6 0x278417085f7133a)) (q (w 0x23412282191586 0xa3c13f86f70116 0x4444638279051a 0x1c343ff870b029e) (w 0x214435c86110e1e 0x1ab433e86af104a 0x22e29386b50c8a 0x25e4103805b114d)))) (q (q (q (w 0x229a046c6ab0d3e 0x1aac34f80c1040e 0x1abc41286a1011a 0x9da046c5490a4e) (w 0x11404085430206 0xbdc036811d0126 0x136c1bc80948103 0x9dc3cf810b1502)) (q (w 0x83c14e81b70b52 0x47403680810422 0x1b7c17b84190256 0x189446680e514c6) (w 0x6da036c5270d72 0x1141088081841e 0x1d1c36f814f052e 0x47436f40458256))) (q (q (w 0x2a607286de8127 0x149c35c8625119a 0x4403f80828183 0x106434f84bd06d6) (w 0x214408889250a32 0x233404980c10552 0x1abc41286a101ca 0x149c35c86250a92)) (q (w 0x24c0368141008a 0x1abc04580e5119a 0x1aac29386b90c4a 0x1140468718808b) (w 0x164a022c08b072e 0x39c2fb85f305b6 0x9fc070806d9666 0x114072874b051a))))))) (q (q (q (q (q (q (w 0x1cc0ce850f0116 0xc7c1dd4045818e 0x1fe2cc870480e7 0x1160ce804507ae) (w 0xf5c041c6750e0d 0x116022819d0117 0xfd2046c9fd15bd 0x6c44040938bce)) (q (w 0x30624887a1003a 0x279a063c3db0089 0x12f416b41038712 0x2dec15a82ab07ee) (w 0x18942dc81030bf6 0x1adc42b893f0d72 0x17ca086c5270217 0x38c455806b0402))) (q (q (w 0x1cf41f3836901be 0x43437c406b8186 0x2ccc2f940df8e1e 0x18942d6873d01c7) (w 0x27ea087c5230d72 0xe2c316810f092a 0x37c06186ef07ce 0x191435c85ad0b96)) (q (w 0x11418d85230d6a 0x1ae42e58896821f 0x43c1aa41118a46 0xac4069410f818e) (w 0x43a0bac8db144e 0x278a087c04507a6 0x1aac34f82a9040e 0x1ae42e586ef1666)))) (q (q (q (w 0x9ec4f1419d8a42 0x2ccc377819d050a 0x1ae42e583db0e0e 0x43c3e580450a42) (w 0x75625b81d4821f 0x1e7a100c41d0015 0x6dc0f881f507e6 0x53c00382f103aa)) (q (w 0x7c603c853b088a 0x17da11bc28f072d 0x1de416d89bb04ca 0x25a417684ab0716) (w 0x1abc40c86251646 0x1ae44c18b33086e 0x9be28f86ad0cfa 0x9de4bc801d0715))) (q (q (w 0x10dc1768a5d08b9 0x3ac38585a10612 0x18a412f81f101d2 0xce438f88790dee) (w 0x80c2dc8279173e 0x40c36d81fb0376 0x39451186e1127e 0x206435c86250636)) (q (w 0x4ac356867d0d5e 0x147c35b88570df6 0x4ac04081f08377 0xeca040c2a103aa) (w 0x28cc1dd800b083e 0x25e41c58313003e 0x20414b80ad05ee 0x1be43a3814f05e2))))) (q (q (q (q (w 0x214428c831b0dbe 0x1bec095851f0d5e 0x7e28f86b710ae 0x7c37c89390e31) (w 0x26ec5778aec803f 0x9bc13b82db0bb2 0x1be42dc89771306 0x1abc40c86b90c4a)) (q (w 0x1adc42b86ad0cfa 0x6ec00f84370a3e 0x1bec06380450636 0x43c28f86b710ae) (w 0x39420b8426803f 0x1c3c08c86290cba 0xcd419b84970932 0x1adc42b86ad0cfa))) (q (q (w 0x7c04940818a3e 0x11418d85670102 0x31c1aa80c7021e 0x29fa00fc0c7132e) (w 0x215c42886b90c4a 0x23cc2a489230d6e 0x20628f86af104a 0x2ccc09040c78636)) (q (w 0x9414681430bae 0x1ac4253855312aa 0x209435c8625018e 0xd52063c51f0d5e) (w 0x7c063811987b6 0x262a00fc10f008a 0xf4c02240c785d6 0xa3c02082ce821f)))) (q (q (q (w 0x142c12e40418976 0x129422b845105c2 0x7e087801e8377 0x43e428882512ad) (w 0x7c02283db0105 0x11613c81ba803f 0xb9c588899d1021 0x7563a0874713f2)) (q (w 0x251442885b90216 0x20640d786b710ae 0xa0f8c5230d5e 0x1e8401e80b716d6) (w 0x30417380ff0eae 0x251435c85ad0c22 0xf609f85230d6e 0x2a9c0338387015d))) (q (q (w 0x16442ef86350b62 0x28ac01d80e90b42 0x1f540ac8745101a 0x7c2057c7b50077) (w 0x2bc20981f18ace 0x16b4308841308b2 0x251435788510d72 0x148c35a86450d6e)) (q (w 0x9764f78740815f 0x1ad432288bb0216 0xc5c048425f8a46 0x2460e6847308ee) (w 0x1ae42d6821b0079 0x216201ec3910a46 0x80c07c84e7031e 0xc5c0d183a3019a)))))) (q (q (q (q (q (w 0x11dc07480770982 0x56c0c886ed08e6 0x24440682b11456 0x184410d84590e8a) (w 0x10f404e87d90b5a 0x145c21d8a730876 0xec2d68b790e4e 0x191412f87b50e12)) (q (w 0x18442d68851128a 0x1ae435786b70d6a 0x7c22c80af0a46 0x1ae42e586ee8077) (w 0x10f40f8409d8a46 0x3943a2809d0652 0x5d438a403b8076 0x4ac5bc86f70996))) (q (q (w 0x189400f803b0a2e 0x149c1eb86b90b5a 0x2854194403b8076 0x149c35788510a12) (w 0xec07287410186 0x4b40a882f28077 0x2c0db83af121a 0x10ec23789010296)) (q (w 0x27642a816f02e2 0x2be1ed80df0e11 0xabc088894d0be5 0x67c0ad81fb0c06) (w 0x6fc0988a8d0336 0x19141f383bf1102 0x149c35c86b50b5a 0x96c05780c308de)))) (q (q (q (w 0x7c01d83db0a3a 0x2bc1e9803a815f 0x3041c88b548077 0x1adc4a286b90b5a) (w 0x2be29186b50c8a 0x5240c585e90259 0xf1c24283530446 0xa8406a850307de)) (q (w 0x156c12340cd849e 0x53c228803301bf 0x135c02540f98876 0x88c0a4812d036e) (w 0xfbc1e3848506a6 0x145c15080d50a06 0xc3c04e404b849e 0x27623785170876))) (q (q (w 0x139c0488383012d 0x27b425281d309ca 0x9ac18784c102ae 0xa8423785170a3a) (w 0x91a04bc09d00f2 0x114c019835f14a6 0x10ec209814f08a2 0x1294170833e8223)) (q (w 0x10ec0a7845108a6 0x242410083c48293 0x53c07c8a730066 0x1eda07cc43b0826) (w 0x193c5cf415193de 0x109c4ec85b906de 0x189409883e90e46 0x1abc40c81af0d72))))) (q (q (q (q (w 0x215c09580cd02a2 0xfc407c851f0d6e 0x7c1ed803b049e 0xe44173883a82eb) (w 0x63e111823e8317 0x8441078299036e 0x6540fd818b0dd2 0x4b414c84848317)) (q (w 0xd5c0c5817102de 0x251428b86fb02ea 0x1ad432286b710ae 0x4ac0a881930a3e) (w 0xec12783f101f2 0x20bac01f07b6 0x21e4391826505ce 0x40c37089a9173e))) (q (q (w 0x75459982b1127e 0x5440ba8435018e 0x189435684590ace 0x215c4a288510d72) (w 0x1abc40c81af0d6e 0x93c1ed80f90a3e 0x7c01d83f1019a 0xfa435740cd8256)) (q (w 0x2d9c03341758a3e 0xdd42558a510286 0x7407f8ae10606 0x4161738105070e) (w 0x4144a582e50001 0x1ed43ea82e702ea 0x3bc22c80cd0003 0x191435b894510a2)))) (q (q (q (w 0x1abc40c81af0d6a 0xf6c1f880f90a3e 0x33600f803b049e 0xb7c24280cf0259) (w 0x93c238847702e2 0x4c415686e0820b 0x10d40638a8903aa 0xe4407f82ff020a)) (q (w 0x214412785170ace 0x20640d786b7128a 0x7c01d851f0d5e 0x2e7c49f81d4818f) (w 0x109c2dc89d906de 0x159c0a880c70e46 0x251442886b90c4a 0x20640d786b710ae))) (q (q (w 0xf6c07c851f0d5e 0x7c01d804b049e 0x6bc06680010256 0x214440c89450c8a) (w 0x147c35786b70d6a 0x93c1ed83f101f2 0xec00f845901de 0x1c2a025c4630003)) (q (w 0xcac00540c780f6 0x362066c39b073e 0xd2422482fd0262 0x10d4066832f05c2) (w 0x11bc03c80970a16 0x7c025809d0622 0x191435788190256 0x25e01d82a10d6a)))))))) (q (q (q (q (q (q (w 0x31c04b80a90db5 0x148c35b88570df6 0x12c095801f013a 0x1e44a740978002) (w 0x1b72066c6db0153 0xb8406689390152 0x2a629186b710ae 0x16e42138a75173d)) (q (w 0x3345cc86f6819b 0x11bc04b80a9133a 0x214435c86250622 0x1adc42b86fb0d5e) (w 0x4025801f0a46 0xb8403c832e812f 0x173c4c886f10706 0x11bc37d80c7012e))) (q (q (w 0x7c025809d0622 0x215c35788190256 0x148c35a86450d6e 0x24c00083550002) (w 0x104c0a440018076 0x3541ae81508097 0x129c4944079849e 0x93c03c81510592)) (q (w 0x148c35788250a92 0xdc203cc51d07c6 0x174c2f8859d0406 0x27142a98aef0286) (w 0x25542538441004a 0x2064385886d0d62 0x1524412892311e6 0x189c4858262804b)))) (q (q (q (w 0x4842fc81b510f2 0x2ccc1b388370712 0x172c3128025085a 0x1adc42b88510d72) (w 0x248c47986b50c8a 0x152429186af104a 0x12c03c831b07b6 0xd0a012c03b003e)) (q (w 0x2025c4a505c2 0xb143ca4025804a 0x2c0d381a9083a 0x11e4539835f097e) (w 0x10ec209814f08a2 0x15242c7803b003e 0xc3203cc51d0002 0xa3457687090042))) (q (q (w 0xb9c1b0824f0896 0x1f5412a84a70282 0x401d87b500f2 0x9429186af1032) (w 0x9ca000c0250232 0x9620c85170b0a 0x7c01d80010126 0xa9c20140798256)) (q (w 0x148c35c8611049a 0x864283850d02b6 0xbe40158245000e 0xd7c25f81c903a2) (w 0x53c22884530066 0x24e00f843b0826 0x1c2a04bc2550e15 0x2cc036409d975a))))) (q (q (q (q (w 0x5041b0828d04fe 0x20640d7809d00f6 0xf5c1e9851f0d5e 0x24c1e983d700fe) (w 0x10641e9802500f2 0x401d801f0256 0x41ed84d28003 0x1c4414682b6803f)) (q (w 0x18943708b331312 0x147c35b88570d72 0x400f87c48077 0x404580010106) (w 0x8241c884b08003 0x12741d68746803f 0x1b640c87490ea2 0x1ad43228add0219))) (q (q (w 0xa9c00f40798a46 0x18443a4874115b2 0x7e29d85230d72 0x20e1ca833107fd) (w 0x7e28c8079003d 0x17cc1ed862d0df1 0x4ec1548133026e 0x86c3a489e115b2)) (q (w 0x2b7435c85ed0c22 0x1e429186b50c8a 0x2b9407140798002 0x30c1f389330c5a) (w 0x148c35c85ad0b96 0x403c801e8117 0x1f5c0b181f2803f 0x148c35c8611003e)))) (q (q (q (w 0x1e40cc401f8002 0x434357851d00da 0x148c35a864515ba 0x15ea036c001003e) (w 0x136415382ff1522 0x146435c861115b2 0x2b8c595837680f3 0x58c10488db150e)) (q (w 0x7c03687d70fbe 0x5dc35c85ed0b5a 0x7e000851d0a46 0x292036c30512b5) (w 0x2a2c3a64093816e 0x2a62f38714813b 0x2a409280d311b5 0x106403c858507ae))) (q (q (w 0x149435c85ad003e 0x27400f40798002 0x1fd200fc0010412 0x1ae4312801f0fb6) (w 0x7e03c80010a4e 0x6ac2608abb0e89 0x1e61048a55054e 0x139a048c0910745)) (q (w 0x13043448a590f9a 0xaac09981ab0b3a 0xd2c11782a7056a 0x2282059c20914aa) (w 0x135c2b984e70536 0x27e43a240c78982 0x79c041879881a7 0xe4455d828504f6)))))) (q (q (q (q (w 0x11642b3803d00f2 0x1ae4312801f0a2e 0x191456e810d0412 0x1d0400085270d6a) (w 0x191456e810d07b6 0xf600085270d6a 0x26413d80e90361 0x203415880b302ba)) (q (w 0x1d141048add0436 0x7c1ed87b50a12 0x19142f686110c4a 0x149c35c85ad0d6a) (w 0x824534803d0002 0x434069403d8002 0x149c35a864515ba 0x4fc05b81e480f3))) (q (q (w 0x287c52481590472 0x214435c85ad0bda 0x20e10d85270d5e 0x31c03c876d0e81) (w 0x1d4438c874702ae 0x82400f812b021a 0x101435c85ad16f2 0x191456e8083083e)) (q (w 0x1e600085270d6a 0x12d41588a570ac5 0x1f543a2853b02ae 0x189403c87df0e4e) (w 0x2c35c85ad16f2 0x2b74041841d083e 0x429386b50c8a 0x18ac177826c80f3)))) (q (w 0x2dc0648b0d03be 0x236c14882890b2e 0x2c1a7808300f2 0x82401e841f083a) (w 0x17b431286af15ba 0x1ad432286b90b5a 0xf610d80010a4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140201960611880),(1,11437364165756665970709),(3,8560081975006121230376),(4,2040039),(5,14631420108),(6,954848893111279751),(7,107603732989098573951705156),(8,123709890871453),(9,1612349146650976263),(10,139103322218702),(11,495449290224156720),(15,9408875422062519951413),(18,1148557008704381090),(19,77379554490089513793355921),(20,4686036005705858367546),(22,136901613223976),(23,69520613897496540633407560),(24,3800466168482948653076),(25,70126147164364328548991125),(26,53171270019373130313200885239491387398),(28,841883855432524203454439301140),(29,4612231012262926163999),(30,77077286096624873529581621),(32,7708202108152126344522807630274589),(33,51509735024641985656570093448408137767),(34,841869352860943671450489298996),(35,126455515504777),(37,1878131349962858581),(38,29059702844),(39,983027153798351774230358958086),(41,16710795336),(43,7221379650167043433495904542859268),(44,1261030437598470149),(46,1603336997245001773),(47,1333088032106160145),(48,1000371015595913800335485181981),(49,911223011752837792160704438289),(52,21762103707197362225094660),(53,462837194379552333850478846253904693501961),(54,12101528036446298251271),(55,84121834545192),(56,1139547609217867828),(57,102761830983075715038216201),(58,84121834528808),(59,84122371432488),(61,15301640217),(62,96724396223273307088330777),(63,13423018056),(64,4612231008964391379016),(66,60479649742896),(67,70126146921143557438939268),(69,4464589494131014049817),(70,7261412156064148412021916324806702),(71,5172640921853623062224923334934596),(72,2743307479841812034822263125835551987995910280),(73,186922681409555),(75,8458329360996856775659395091955736),(76,175926021627949),(77,1612345297018150985),(78,1148557008300875824),(79,572025878931480649),(82,186922681139219),(83,279255616047169556),(84,16912679036),(85,229253879062548),(87,2454424131129010927875989008695302),(92,1153060607123234868),(93,38388006936221095813718101),(96,99143280947737883534860293),(101,6491064351630204731094241795891225),(102,12987949038052909465629),(103,846777895284269108),(104,572017632325910590),(106,86321931657268),(107,84122639835188),(109,117108525670452),(110,572017632728301606),(111,77682819030195499271618612),(118,93702007689089410251554834),(120,69825901404201),(123,1052286514151715392830902485068),(125,4686036011203483762794),(128,75566055071188231870718099),(129,193520556695583),(132,58491711151697928975909271038547140626),(133,1697915340144943135),(134,544993835538096159),(135,1878069769794977812),(136,623991603715478062227486310440),(137,631425893781122042577760305308),(138,124830999840710013705830441),(141,463910897954660377),(143,4685855838077974716441),(145,38387305946432196359659545),(147,224307217989731),(148,76473007717344430653481012),(149,163),(150,9798992004),(151,12101528027100852330564),(154,572012684523585577),(156,16710893593),(157,162734633459748),(162,10773348923201055662084),(163,14315123789751604518916),(165,9335097462319832473640),(166,90718635196456),(167,125905154768936),(169,9335083949869669654580),(170,8449455563653923258420),(171,139103053660317),(175,262474420308376188456381071364),(178,9445881522749001294014),(181,262474118076943804446558969862),(182,96218475716648),(183,127005338427432),(185,213862125658156),(188,1950092727538851881),(189,208915598377019),(191,4021845121114304888878),(194,981897982155620454),(195,572013784035098655),(196,11363577184513824161817),(198,4685968444013859741716),(199,846779546632224820),(200,170428463489031),(201,8597011484801921089576),(202,6789194543930004275240),(203,8560118009300832780328),(205,8560118003803140194344),(206,544993833055068185),(207,8560118009300698333224),(208,954848893110493205),(210,1806001728584532012),(213,9408911461311812714686),(214,1787975784867209222),(215,1603406825092112469),(216,49183585960216651305650352748297863172),(217,10920936402533069692953),(218,841883855432524205103840960532),(219,102266259734690),(221,841869352861051788079726764084),(222,32947139699609123953262641),(226,9445872477611964604468),(229,4686017988556153397273),(231,8744801627218558124072),(236,6287799535640337815085868449415172),(238,1612459097813557295),(239,6003855708034443660023908958093316),(240,170427658133519),(241,66527902998575),(244,8620969961438410949266135018946574),(246,9445872513899271020718),(252,1531270608053706825),(254,127246379318929297907417140),(255,69827109330975),(258,175924880678941),(261,123153423269929),(265,11807051197846651215896),(267,69825900986415),(271,1878070867628875802),(273,12550823988),(274,12013690932),(275,207266465456159),(276,841883855432524203454439530521),(277,9297843628468399939605),(281,8782597827190822185155259372077074),(283,563016479579283481),(285,436893145997934600),(286,15053115179580162408479),(287,846777896962129972),(288,846777896961998900),(289,828760198978109492),(290,846774597487591476),(291,846777896022474804),(292,16643981375),(295,101715093651496),(296,1860056472005099558),(297,767554864691446073563885543428),(299,123705259261976),(300,96717976558166276034314244),(302,109959283744798),(303,109959283744821),(307,1878047779361235017),(308,113950704380186145956806697),(312,1108009767845454002),(314,1697926884883038256),(321,208915598368797),(329,208915598254109),(332,1139514621251829812),(334,851275997957562420),(335,9408979014756534059165),(336,139100905775156),(337,1148557009912176828),(350,1720444883153936415),(355,1945623764205535252),(356,55615199933282455378272308),(357,1022420481855488052),(358,1022418281489924148),(359,563016479579537428),(364,126037453499314668732710964),(366,123624766480036293507194898),(367,1139542110049198132),(370,1603336998251765833),(378,631424380373024951038085365812),(379,86321663098932),(380,954875284611965060),(381,99135643833552435346219033),(387,1697926885889712196),(389,169328347684889),(398,115154243088435036375621705),(403,69827377815605),(406,2048763556029065551254825178693648),(412,1837526928123871308),(413,1008927826794635420),(414,9372081013107238281241),(416,170436315299878),(419,193520556818505),(422,14095024016102882517052),(424,4686022494357153251390),(426,15033630816),(427,828752501658509364),(428,3726679198787327655953),(433,520010942184143745670088373410682905149484),(434,950362887817560116),(436,102770058244427991996243973),(438,37782732329129495096688686),(440,202317387915312),(441,13208364209366475989071),(445,13429788191944442740780),(448,1130506872912248884),(458,37480722248663321169739820),(465,4543769842966944693432111093366920),(469,1801492083388342290),(470,15385629518489786687541),(472,55617007907890002828402740),(480,1139527816062410804),(481,611612505554079163135789662260),(483,9334881253798960111668),(495,69827377963111),(496,2843685336057190216833653983767630906288095263),(500,1878056575655551012),(501,8265145769249046364316),(502,9408979025201693687970),(503,1139511871331786804),(505,17114587340),(506,138546787024920),(507,58488181990141856741317402218348265503),(508,1139532215585316948),(509,9445881521099935301838),(520,136904835899432),(521,128108608659496),(525,1148557008704381135),(529,126037453499314668732751924),(530,93700311349837535273541685),(532,495455339148984400),(535,1157560359265648838),(540,6491064351629762000221026100854790),(547,116556286443604),(551,13577375654783446523941),(562,21475090449),(563,10920801280799883444249),(564,544982287713116165),(566,11363433067675876794373),(570,945824577467564397567550889988),(572,8560320698773867495464),(574,1842040974185308206),(576,14943393970308964728836),(577,8053940326),(578,6936804518167793008680),(579,563005485268770889),(580,70126183868674899044253736),(581,307042076661112990063823233068),(582,436889297707237384),(584,169329421623301),(585,37782842847442908009873412),(591,792366253861054931667605725190),(593,202316515500080),(599,9445881514501254922438),(601,6491133676271408610728752405708804),(604,563006585048834121),(606,3911115110478942519345),(607,138554371571884),(611,196819494387759),(617,954873080286290004),(621,131407076245678),(622,1878047777884643348),(636,1896082519909613618),(637,314469414886789854731180777534),(638,572024780023980070),(639,202315508719661),(640,69827176489001),(660,693278461854829523738739417113),(675,436895897998622740),(678,38387859362267956112588825),(683,227057674731558),(684,13578190807412156809261),(686,169328750534676),(692,1657500592115269677),(699,881501563282706316697627066372),(702,9298185943824139460677),(703,126456656355462),(707,14093884496543895789647),(714,216055242866692),(716,13422362649),(717,210015244501039),(719,222652312633348),(721,96717976517628931115892740),(723,572023679438274598),(725,3449113),(726,3547445),(727,279256163923689480),(730,3350793),(731,111230621286068629181153360),(732,23623114829),(733,3186967),(738,9445881522749001547966),(740,1387141674136117293),(741,3547417),(742,3318043),(744,3547423),(747,3252517),(750,262474118076930293647676858374),(758,3547433),(761,1783483730447679532),(763,1819512527466643500),(764,1842030525603495980),(765,1824016129241759820),(766,139651466641492),(768,68725181423641),(769,66524614664230),(770,21476286526),(771,227057674862651),(776,3547447),(777,1878068121400131634),(778,307041168527758110209454997532),(780,17046683732),(786,3547457),(790,26642423812),(797,3137817),(799,2941257),(802,3481969),(803,572023680243867677),(809,15385039467770273890324),(810,56494339979131811446129347817724297260),(811,218254266122244),(824,13578406989543475290157),(826,14227767321),(829,140204713033953),(830,3383655),(832,69827108929567),(837,13466573575556983988228),(846,59380138115120),(847,8120664112),(850,1333091880732368901),(853,8120680508),(857,69827109027871),(861,9445881522749001416890),(862,9371972920119111884869),(868,1720545490481061935),(870,900803498021822473),(871,1031448570488528965),(880,8120664095),(882,116556353404969),(887,1261074419674193925),(893,23623114769),(894,69827377963116),(896,1787969185918369801),(904,193520556679241),(909,1860056472005165118),(911,1783483732595425356),(912,16643981337),(919,210015244632123),(926,1441321209106374676),(934,140204712927422),(939,933481146749892305992202919956),(940,1024045),(941,463924093235306564),(943,1842126184927272985),(946,99143944944946798645551172),(947,1585320401457242185),(948,1585336894332985417),(950,130857387729097),(955,7379400274594278998037),(956,32039670540121858879045636),(968,21542740048),(971,53331683164208),(973,53331213402172),(975,1148555359906676926),(977,3579051200253008257049),(978,563003284903239740),(979,436893149219553288),(981,1333157302144147492),(990,1153061708313116735),(1016,1720444885033345118),(1021,1531270607449260037),(1025,1878056575655624781),(1029,21475328031),(1030,170427859386399),(1031,32040076422541273222184990),(1032,38085074455495893286748190),(1033,1589840495839526974),(1035,1720444882952806462),(1036,3416421),(1037,4058770140507771895876),(1039,945824577319936425974219505708),(1040,3383607),(1041,15033171993),(1042,3416445),(1044,210015244755038),(1045,1720444884832018494),(1046,1148557009912430812),(1047,3383679),(1054,1108012516826038473),(1056,1148557009912299708),(1057,3137889),(1058,4685968444013859700798),(1061,10268442696),(1063,1585320400450560031),(1064,3416405),(1067,3514721),(1070,279256165802983444),(1074,210015244730462),(1079,454916894383218758),(1081,1589817401732931613),(1084,32039854985043497118449708),(1086,107602810147447198309589033),(1087,128461577598996836237328431),(1088,66524010545172),(1089,27918082128),(1091,21476401200),(1092,23689822239),(1094,3416373),(1096,10268639304),(1097,202317522141229),(1101,436895898468384788),(1102,1148557009912398008),(1106,1720444883154198590),(1108,8120680496),(1109,218255138693124),(1113,572024229395677246),(1115,45943830283361617287807000),(1117,202323562160225),(1119,21475328041),(1121,170432825540646),(1125,69827377963068),(1127,279249567927812104),(1134,10201063448),(1135,175930383663135),(1137,3449161),(1139,9445881522749001547998),(1140,563009333559427132),(1141,1878056575655624777),(1142,1837526928593731665),(1145,25502392379),(1146,563017030140821564),(1147,3449129),(1148,169328817643556),(1150,138551150108828),(1152,9335097462319832735945),(1154,208915598884965),(1155,21475876912),(1159,208915733127228),(1164,1878060425020088388),(1165,671089676497059908),(1166,1135033560404377661),(1167,208915733127276),(1168,170432825565222),(1170,208915598630972),(1173,1139540462862303411),(1175,69825498415135),(1176,69827176546364),(1177,1261054627659587589),(1178,5679337159514763458467751157555225),(1179,23623114825),(1181,4612163453319907975193),(1182,1612349146651205673),(1183,193520556793887),(1184,3578997147710288896008),(1185,208915598884909),(1186,3514697),(1188,32039227705656504832172041),(1192,27918999649),(1196,37480722248671019093557292),(1198,1116958684795764784),(1199,21475876905),(1200,572025880273805374),(1203,69825498669118),(1205,193522570109019),(1208,4685909895568832315412),(1210,13208332681420103868489),(1214,13134568225872584286281),(1223,175925082054687),(1226,15435874329),(1227,15436284006),(1228,15436882022),(1230,186923084324932),(1233,14647975849153043619865),(1234,69827176439839),(1235,14942434715138039472204),(1236,175929981124653),(1239,945856316234855744563084771390),(1240,572010483889283103),(1243,1950234563733430280),(1244,1720444883556614203),(1246,135254830104647),(1250,208915598770267),(1253,436900846606368788),(1255,9408979025202096079020),(1259,8120967262),(1260,8120967248),(1263,222653185146884),(1264,170431214927919),(1265,3910970977696532865028),(1271,8120967241),(1274,572025879401390160),(1276,66526963810377),(1278,1612345298024783945),(1280,1720444883556900895),(1281,3726679198787797852180),(1287,1720444882952806479),(1290,1531279404348022804),(1292,572025880273862718),(1293,1531276106215890964),(1296,169328817643540),(1297,21475229727),(1300,3539065),(1301,8120426513),(1305,17114554566),(1306,871594416375427377095636148249),(1307,454916894383292489),(1308,210015244730478),(1309,210015244730471),(1311,21475172383),(1312,13208976764337075675174),(1318,175930383761456),(1321,138554371571901),(1322,175926021685289),(1324,202317522141225),(1325,208915598770229),(1330,8523817020),(1331,69825901346857),(1333,68727597342761),(1334,110628150043578852197384245),(1337,1148545463832297679),(1340,8120680489),(1341,14295171096),(1345,1531291498975961161),(1346,136351858229289),(1348,13134536697925339783204),(1353,193520556646417),(1354,1153060607592603709),(1356,9445872513898264363165),(1358,96718751519599949393788981),(1362,140202833756358),(1363,202315508604967),(1364,911161349673182041492402323532),(1365,16710795288),(1369,314474552932176656450661597230),(1370,138555176222816),(1372,14905541226990418763829),(1373,1657385142522028080),(1376,9335047910074916995096),(1379,954848886466486293),(1383,1026874044844417049),(1385,25636626539),(1390,24696938537),(1391,4612176960270029504558),(1398,10773132750418941878293),(1401,1842030525804879918),(1402,4095501482570561929220),(1404,10920801280799883427865),(1406,4095641104608263618604),(1408,15975119085003753037832),(1409,1783483730783207455),(1412,8120508447),(1413,8523817001),(1414,222108462866476),(1416,1477232909882040388),(1417,314473948358500805854194155564),(1422,1819512527668027438),(1433,991279),(1434,1842018978516606982),(1435,1720444884831682607),(1436,202318663221295),(1437,32038784961280735921094660),(1438,762659319474213650280250245124),(1439,69827176636526),(1440,76775866388575340004229286),(1441,8264843990133075779605),(1446,208915733127269),(1466,9445872513899338244253),(1469,1819630178432172085),(1471,69822545502228),(1472,6510067729),(1475,8486204919017993052181),(1478,544975689837912084),(1479,69827108929583),(1485,1396185707030372393),(1487,11806393638217872670749),(1489,96717976684280812918972462),(1494,1878069770868924489),(1496,9482775008688068108361),(1503,1720444883154100286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40451983170259 0x1e600585410016 0xf4072870f0219 0x2b7404586f88107) (w 0x429386b50c8a 0xf41aa8083007a 0x139a041c3d7007b 0x19141048a55152a)) (q (w 0x149c35c86b50c4a 0x1d3400a84c1054e 0x7c2c2841b0cf6 0x32a00ac001007a) (w 0x172c31282090e7a 0x1ff429386b90b5a 0x400a87150456 0x29ac000401f8106))) (q (q (w 0x1d4200fc01f007b 0x5601e801f002a 0x7e21d847f1201 0xf6c0008b0904b9) (w 0xf60008b090e8a 0x139c0e18b330c29 0xa9c130879f0982 0x189410488bf05aa)) (q (w 0x149c35a86450d72 0x149c35a864515ba 0x20e29d80150002 0x286c221813b170d) (w 0x75c43c8395133a 0x12942b1833b09b6 0xa9c3cf84c109ce 0xb541b7827904fa)))) (q (q (q (w 0x16e44ec88bf040a 0xf40418107084e 0x1ae42f686250412 0x1adc42b86af10a2) (w 0x149c35a864515ba 0x2902045c53b0002 0x9f405283b902be 0x2f402c88bf040a)) (q (w 0x22c3eb87090106 0x172c312803d0a32 0x19f435788510d72 0x1ad43228add0d5a) (w 0xe6202cc0010a4e 0x192c02f8af906e2 0x268c27f81bf0386 0x82438487450196))) (q (q (w 0x1ad432285ed0b96 0x149c35c8625117e 0xfcc1a789d700bf 0x2b7401e8059080a) (w 0x429386b50c8a 0xdec345899c80b3 0x139c1c481c312b2 0x24d2041c4e91576)) (q (w 0x20c2628751127e 0x1a7c499843d0b72 0x1f7c38a87f5159e 0x215c3228add00b2) (w 0x1adc35a85cb10a2 0x82429386b90d5e 0x16601e8001002a 0xa9c13082b507c1))))) (q (q (q (q (w 0x149c35c862505aa 0x5f403481828107 0x1c2c37b8443016a 0x8c3bb801f159e) (w 0xf944ce8a1b0016 0x55c21380831022 0x135427384a50ac6 0x6ac1c883890982)) (q (w 0xb5413c82a7085a 0x14642b388bf0b72 0x18941048059007a 0x1abc42886b90bda) (w 0x1ad432286fb15ba 0x429386b710ae 0x275a00fc53b002a 0x20f200fc01f080a))) (q (q (w 0x2e341dc87b5074a 0x12942b181571686 0x6ac26084d509ce 0x1abc428853b0a32) (w 0x22fc13c86b50c8a 0x189410482d5054e 0x8e38485270d72 0x1f641f9834f00bd)) (q (w 0x16401e80010046 0x7e01e80a9003e 0x15ec29789050101 0x276415384050722) (w 0x82428c82d5084e 0x1adc42b86b90c4a 0x163c29386af104a 0x7c2a480010a3a)))) (q (q (q (w 0x267436789c4803f 0x2c32011c82510a2 0x22fc16a828d0902 0x1abc42886250412) (w 0x1ae42e5893301ce 0x7c105403d8a3e 0x1661eb801f8002 0x106426a8315095d)) (q (w 0x1a6104809c80bf 0xca040c0bd1719 0x2c2400040838596 0x1f02045c0590df2) (w 0xf404ec7f50366 0x1ae42f6820915ba 0x429086b50c8a 0xf4c045801f053e))) (q (q (w 0xa9c134408b803e 0x1041fa85850e9a 0x1844387870d0dee 0x19f435788250d72) (w 0x1c8a059c5210d5a 0x27411b872b0366 0x17b405980690412 0x54034c5210d72)) (q (w 0x22c000801f00b2 0x60a045c01f07a6 0x4c40568a5900e6 0x1e7c11f82410982) (w 0x17b4282850d074a 0x191435788510d72 0x552039c2090d6a 0x1eac23d409d85ee)))))) (q (q (q (q (q (w 0x1cc11f85750262 0x1ae42f685190a1a 0x1ce28c842f0412 0x1e2059c3170832) (w 0x106402f8011004e 0x9e404e80050166 0x1ae431282b114aa 0x10ec000801f0a42)) (q (w 0x1b6c37c80150116 0x1c1445b809700c6 0x1abc21080150ace 0x1adc4a286b90bda) (w 0x7c29086b50c8a 0x402c8a85020e 0xc5c03940118a3a 0x1064165824705ee))) (q (q (w 0x1ae42f68af90262 0x92c52a40278412 0x119c013805f84f2 0x1ae42f68625002a) (w 0x824045801f0a42 0xd9455240278002 0x18e12382f7062e 0xa7452a84d70f79)) (q (w 0x9c098806304f2 0x824511874115f2 0x189420c80150256 0x7c29086b90bda) (w 0x402c8a850116 0x9c2008c0110a3a 0xf4c00840278446 0x3140d84011803e)))) (q (q (q (w 0x295416782af016a 0x17b43128209051e 0x209414982830d72 0x1bdc38a85210d5e) (w 0x94000870f0e0a 0x20439940638256 0x642498a5480e7 0x89409680e10496)) (q (w 0x17c123823f001a 0x8242338af90262 0x189403982370e5a 0x9429086b90bda) (w 0x22c00880630256 0x1645428015003e 0x1c8a006c51d0002 0x9400687c1046e))) (q (q (w 0x22c00880630256 0x7c1e9801f00b2 0x82446e82d4801b 0x4629386b90c4a) (w 0x47410486cd136d 0x149c35c805f8c4a 0x7c02c800d00d2 0xf200ac001002a)) (q (w 0x1ad4322807315ba 0x1eec01e40638a4e 0x9402f80630f82 0x340958011002a) (w 0x7c02c85270d72 0x3600f83d30002 0x77c008c6a50ff5 0x343728000802b))))) (q (q (q (q (w 0x1c4442785fa8003 0x5cc0a3400d927e 0x96140817a803f 0x12ca01ec3d10001) (w 0x1fa02cc21b13c2 0xf41aa803d13de 0xee01d86f8807b 0xf600083cd0079)) (q (w 0x1bbc510827b00b1 0x41e5803c80b3 0x14644de8114807b 0x1945808b8c80bf) (w 0x18e29386b90412 0x22408b80a301f9 0x195c0508b3c80d3 0xef4248859480e7))) (q (q (w 0x64407680030b7a 0x1772001c0930436 0x28c05740798132 0x14e413d821f1056) (w 0xacc356882f0d5e 0x1ae43088921007e 0x64459d403f8a3e 0x18445cd82b302f2)) (q (w 0x20bc35c8ad300ff 0x87405340818d5a 0x16ac42b8a348113 0x3ca045c61f0c46) (w 0x223442885ab06d2 0x2dec30e861f1156 0x24e06185fb0e3e 0x2234055813d0469)))) (q (q (q (w 0x2bcc16b861d1156 0x23b438f84bd10f2 0x1a204bc0c30712 0x19bc2e683a30ba2) (w 0x17dc1b5840d00ee 0x80c25e86f307ee 0x41c21081fb041a 0x29b2034c2850ff2)) (q (w 0x215c00681030d26 0x186c3118afd1042 0xa140348a23002e 0x86c18d808910ba) (w 0xf6c389400d8ff2 0x18942d6873c80d3 0xe142678844813b 0x1c8438940a18816))) (q (q (w 0x1f3c053c3d10147 0x19bc02685c48157 0xe44214842b0982 0x9e41ec85830f66) (w 0xfb442084a5080a 0x4ac28a87d3105a 0x2be2098450809b 0x19ba059c4110a59)) (q (w 0x1c8403440c79602 0x160c5ba83f28197 0x34e095853b07da 0x25a06cc9b10e91) (w 0xe2404982b50556 0x1c5c069870a8127 0x34e4cc87d6812f 0xeec071c4ef1055))))))) (q (q (q (q (q (q (w 0x170c2e08851105e 0x18b438082e901e6 0x85c04485f301c2 0x30c10d82b316fe) (w 0x3e626183508113 0x7a207ec63b0e5d 0x3fe15f81e1154e 0x38431285cb0871)) (q (w 0x16c2d1410181ce 0x27407980e701c2 0x24dc33785cb0c4a 0xacc073825880b7) (w 0x10b449f8092813b 0x1ac07941038b72 0x18942e585ad10a2 0x1ae081866f0cca))) (q (q (w 0xa62081c12b036d 0x4ac1d841058256 0x44e0958112821b 0x214441780e30771) (w 0x1f3a071c5c30b82 0x3bc53d842d10e6 0x1f741c882870146 0xf5c06587310f7e)) (q (w 0xe1409741158146 0x201c0c3874e822f 0x1efc3ee83910fe6 0xcc4199800c8233) (w 0x9ec2f9804f035a 0x26416889e102d2 0x1fe410d82b1101a 0x214433786110c4a)))) (q (q (q (w 0x2ac1c8842d0cca 0x1fcc08a80a30e9e 0x1f7408c85670f7e 0xa140278b02801b) (w 0x238c45f82d500da 0x1994333862510a2 0x21421684c50cde 0x3410480ab0e9e)) (q (w 0x1f743f987f90722 0x210c3b4400d8f7e 0x99c43c404f8b0e 0x284277866509a2) (w 0x109c068828504f6 0x24bc15c89a512ce 0x32c006406d881e 0x277a006c0a307ae))) (q (q (w 0x25c455c80c9016e 0x1d3c158840f125e 0x28c1e887cf0ff2 0x242055c7dd100e) (w 0x146c21d841314e6 0x285411683e88123 0x7ec37980910fd2 0xac45118b8105a2)) (q (w 0x1994428866f0c4a 0xf443e7874f085a 0x2ac0518115001a 0x363df87dd0722) (w 0x3403b84650de5 0x1d3c216866f0c4a 0x1efc3ee80a30722 0x246444842c801b))))) (q (q (q (q (w 0x242055c813068d 0x1d3c048c2090722 0xf5c00687dd0f7e 0x3da006c0cb0146) (w 0xb8c334840b080e 0x632051c18d05ce 0x2a7450740cb881e 0x2aa201cc3b90072)) (q (w 0xe438684c313fa 0xee456984f3074e 0x214433e882f0c8a 0x198c33486250b96) (w 0x10b4171866f0cca 0x1d0a01cc3911136 0x1ecc068c391030e 0x341e780090f92))) (q (q (w 0x30c501803881ef 0x1b437c40398722 0x2401c870f0e1a 0x48c3dc406d8a92) (w 0x2403687050f76 0x1f5a036c00d01ee 0x1f643da87c50112 0xf3c004806d0e12)) (q (w 0x8a2036c00d07aa 0x19f417183b90136 0x198c44d85cb10a2 0x30c1c8866f0cca) (w 0x20043e187d3126e 0x1b438b87f70fc2 0x341ea83cf0012 0xa2429888f480db)))) (q (q (q (w 0x2263d987d10722 0x1c5201cc6010071 0x2401c870d064e 0x26e30087c08073) (w 0xf3c04480390e0a 0x1f7a01cc06d001a 0x1c243e280898c02 0x341ea83cf0072)) (q (w 0xcf438b403980da 0x341e7806d0072 0x10b4051889a8073 0x1f2c02d406d8722) (w 0x17640a2818880b7 0xee424084ff09ee 0x16b442884dd0c8a 0x19bc332866900aa))) (q (q (w 0x24dc11d82e705d2 0xf3c02d83911136 0x9e42db4055801a 0xa9c47382d10982) (w 0x18943228165083e 0x134337866907f2 0x159c28a8583126e 0x6f416b404d8722)) (q (w 0x23d449284ed13fa 0x941448a5b0f4a 0x198c31288250cfa 0x1f2449b866f0cca) (w 0xe4406187cb0012 0x2b1c061804d0fa2 0xe400683cf00aa 0x27f44f08ba2804b)))))) (q (q (q (q (q (w 0xee427b84f3074e 0x189430888510cfa 0xb8c33786650cc6 0x1c34387889b085a) (w 0x1361c8800d0012 0x13045bd80130b3d 0xfcc0b288e7054e 0x1c2c04b8b7502ae)) (q (w 0x1c3438785670a2a 0x342c1853b0012 0x214440c867d00ae 0x19bc33286630c4a) (w 0x24386870f085a 0xeb202ac391001a 0x10b438586650822 0x1c3402a87150972))) (q (q (w 0x3241c8800d0012 0x2aac02681a1016e 0xe400683cf004a 0x1eec0358740804b) (w 0x341e787b30186 0xd52012c0250e0a 0x96006802507aa 0x24dc0188209018d)) (q (w 0x17a018c0650f92 0x9e41d282a307e6 0x170442884dd0772 0x19429d80f30b86) (w 0x30c246404d8186 0x1712018c0650062 0x19bc2608625110e 0x82402ac42d010a)))) (q (q (q (w 0x15e28a85830722 0xe4401887910425 0xc600483cf00ae 0x24c20483a71395) (w 0x82402a838f0e82 0x30c3dd85150b06 0xc438287b30136 0x1340444031879e)) (q (w 0x1c243da87c50fae 0xf5401c80250062 0x960068009079e 0x126c40082b301f1) (w 0x7dc0f64031892a 0xe629d874d0cf6 0x2d34261831d13e9 0xf74006404d894e))) (q (q (w 0xf640064025804a 0x103c09a400d804a 0x67a02bc749004b 0x2ba023c197008e) (w 0x78c07f405b8876 0x20bc35c86110436 0x148c35a86450d5a 0x20044f1405f801a)) (q (w 0x6e40ed82b30552 0x189434f88f905a2 0x1ae42e586ef0b5a 0x10a035c00d0a46) (w 0x248456989070d92 0x1ae430886250566 0x3429186ad105e 0x200459989e28113))))) (q (q (q (q (w 0x1ac142827b0112 0x148c35c85cb0dde 0x64403c406b801a 0xacc01f892100be) (w 0x1c3c38487170722 0x1ae4308862500d6 0x2aea01fc00d0a46 0x1ae430881e303ba)) (q (w 0x1ad432286ad0cfa 0x67202fc00d0a46 0x2c4073859f163a 0x22ec02c89e1017e) (w 0x1844312821b0636 0x191435c85ad0b96 0x1ae00685230d6a 0x844f181c1089d))) (q (q (w 0x8610d88f90462 0x1f7c2978a9907c5 0xc9c51c858d0e4e 0x1cbc01082790616) (w 0x1f843ec84c310fe 0x86c18d851d00d6 0x19f435c85ad0c22 0x1ad432286ad105e)) (q (w 0x86006803f0a46 0x22945df817f00e5 0x1cbc2f985d70566 0x17c44984e50026) (w 0x1c5c1c880c10986 0xfc010870f0e12 0x19f441789450c8a 0x1ab435b86b50b5a)))) (q (q (q (w 0x3410d85230d72 0x1324205856a8043 0x17e0ff86f8807f 0x82035c25f0019) (w 0x32010c00d00c6 0x86010870913de 0x18e3b282dd0c69 0x86006803d0041)) (q (w 0x1bbc072809d0ea5 0x1ae42e58625001a 0x200203cc00d0a3e 0x22624d84971472) (w 0x1e203fc0e100fd 0x147c356882f0112 0xf40064079801a 0x2ccc006407980f2))) (q (q (w 0xacc04c8191006a 0x1844312821b1186 0xd6006851f0d72 0x10541c682dd0cc1) (w 0x2144588899d101e 0x24e35b89450d5e 0xf438b870f0069 0xee204bc00d00f2)) (q (w 0x175c38380730192 0x15642f983cb09de 0x86c4f080131472 0x1ae42d686110e1e) (w 0x191433e86af10a2 0x20bc010872f0d6a 0x1c5c261851f0d5a 0x25c03c800d007a)))))))) (q (q (q (q (q (q (q (w 0x17ec40187068027 0x17dc1e584ef0a6e 0x1c3c10d89e11472 0x20bc39786b90c22) (w 0x206433884c30d5a 0x191401e87170d5e 0x27f4006851f0d6a 0x19f40108013086e)) (q (w 0x1e4006851f0d5a 0x1e437c4013812e 0x1c5c00982090d02 0x4e03c800d007a) (w 0x21f2010c03d0fed 0x1fa039c4950932 0xf43a9407988da 0x26601e87e0812f))) (q (q (w 0x200204dc21b04a5 0x1d9c2fd409d807a 0x28e388896b134e 0xf4057c05f0e2d) (w 0xa142e48a4c816f 0x18440ec86028183 0x31e00685270d72 0x2482064c5fd0f85)) (q (w 0x18442ae82b30086 0x3429386b90b5a 0x2c415980c68087 0x25a021c043017e) (w 0x2fe00680b181ca 0x2fa063c03d0fd9 0x2e3c00640438086 0x263c04b40bf8406)))) (q (q (q (w 0x18940218203017e 0x10e00685270d72 0x126c24b8b3f0139 0x26ba021c00d0086) (w 0x2484212815b080a 0x20bc35c86110566 0xf343e440bf8d5a 0x1a7c00640f38186)) (q (w 0x10e0218285040e 0x220435c813700fd 0x1ee401080f30a46 0x1e203fc00d0fde) (w 0x28a403cc21b0b5a 0x3401e87bb0f86 0x1ca079c0130086 0x2fc03c881908fe))) (q (q (w 0x148c18886b90d5e 0x4c021807f001a 0x10e00680b101e6 0x304168827b0135) (w 0x322039cad30566 0x1cc04e80590186 0x172c30886250dde 0x1ab441786b90b5a)) (q (w 0x4c006803d0a46 0x13b41b940438086 0x2b4c51c83630ae2 0xf43e140598566) (w 0x1e601e873480e7 0x16203fc0010fa5 0x4c12b409b8182 0x3405b80430e12))))) (q (q (q (q (w 0x10e1eb80138086 0x10c04c87d90069 0x7fc0064035801a 0x2de1e88012813b) (w 0x4c07780030e85 0x18442d686af10a2 0x3429082b30d72 0x42a04ec0b7013a)) (q (w 0x3401e85211002 0x276006809d012e 0xc94277845b1471 0x167c248801d0776) (w 0x1f1205fcb1d045a 0x1aca061c01307ae 0x8cc261809b017e 0x4c07780e90186))) (q (q (w 0x1abc42885ad0c4a 0x2b4c05b86b7128a 0x86c43f8921105e 0x1ab433e809d006a) (w 0x184415981910d6a 0xd600685210d72 0xacc01a80030185 0x16b4308801301de)) (q (w 0x2dc35788510d72 0xe0068521013a 0xc04e80430131 0x2940404003801a) (w 0x17cc3e28469035a 0x5840bc827b07a2 0x3044908b9b0566 0x189400980990fb2)))) (q (q (q (w 0x214435c85ad0c22 0x3400185210d5e 0xc1ed806a8007 0xe00983d70026) (w 0x1852006c103004e 0x191c532854d1372 0x2a2009c0030566 0x1c445cf402787a2)) (q (w 0x2efc45280b90dee 0x1c3c28e87090b1a 0xc01e87170566 0x20bc35c86250796) (w 0x147c35b88570d5a 0xf4401383cd0e0a 0x10e1e68598806b 0x774009406b806a))) (q (q (w 0xacc2a682d51352 0x19f435c86110c4a 0x149c356882f15a6 0x163405c87268103) (w 0x72c04083cb0006 0x149c356882f15a6 0x9c058803d0a3a 0x1aa040c03500d6)) (q (w 0xf04393409b93de 0xc28e81cb150a 0x1ab441780890796 0x9c1e8803d0a4e) (w 0x26c040806b006a 0x9c1e58098804f 0x1c8453d80278136 0x2ca013c027079e)))))) (q (q (q (q (q (w 0x1c1201ac003005a 0x9c38787130076 0x1c2201dc3d1079a 0xee1e8803b0796) (w 0x1c5a035c2cb08a1 0xfc5594081807a 0x14c43dd87b501f6 0x1fc415d82bf079a)) (q (w 0xfe01389610986 0xf343dd854d0f69 0x148c356882f007e 0xf7c2a6403f8162) (w 0x1ad432288bb0137 0x208c18d80270a46 0x26204ec03b007e 0xec01f809d13de))) (q (q (w 0x16c06d891c807f 0x271410c84a5048a 0x49c1d584150c26 0x11f426481a50cc2) (w 0x38459b827904fe 0x28e44a180e512c2 0x2b4c159834d1052 0x15241da843d0a62)) (q (w 0xc4128027029e 0x189435784210162 0x147c356882f0d72 0x9e053803b007e) (w 0x189451f8907012d 0x9c10485210d72 0x1d22013c3cf014e 0x11448f403f934a)))) (q (q (q (w 0x4b403a8488808b 0x1c4c00080ae813b 0xc013824f014b 0x4140c781028153) (w 0x67c0cd81c502da 0x412057c00300de 0x1d4242819b02de 0xd5c057812d013a)) (q (w 0x33439140758006 0x20ac5418aa8815f 0x2ce1c88bbf0986 0x2bc05980cd0e55) (w 0x1ae431282b3114a 0x1ab441786af10a2 0x1ad432286b710ae 0x1ab44178ad30a3e))) (q (q (w 0x9c21e84d30a3e 0x2bc4f78072815f 0x6540ad8250815f 0x21421681fb0cc6) (w 0x1efc26182b30722 0x64c05787f3100e 0xf1c1ed80750826 0x1634054814f07ea)) (q (w 0x243a057c0030842 0x1cd2022c003008a 0x25d2020c0210082 0x154c1a38adf09da) (w 0x8401188f30aa2 0x9e41a687d300e6 0x434166824703ae 0x1ae4312802701aa))))) (q (q (q (q (w 0x20bc33e86af104a 0x147c35b88570d5a 0x28ec48e40218006 0x20bc2a485311196) (w 0x1f4a011c51f0d5a 0x22ec01080230082 0x1844412867d0c8a 0x1ae435786ad0d6a)) (q (w 0x2aea010c0270a3e 0x209432288f3037a 0x2ac36886d5080e 0x12b402784c31056) (w 0xacc298839113ea 0x1fe440387bf0fe6 0x2bc2a481110042 0x2a41ed814f004e))) (q (q (w 0x9e41b640218006 0x354086824703ae 0xc3f987bf0722 0x19f4263808c8047) (w 0x198c27685330a6a 0xa3c474842d11ea 0x4443f980230e62 0x1efc1c8814f07ea)) (q (w 0x8e00180270002 0x5b434e81050375 0x1bc0cf819b03f6 0x21440a78357013a) (w 0x106001842d0cca 0x107c20e82cd0251 0x15fc096858101ae 0x13040fd819502da)))) (q (q (q (w 0x53c1ab84e509d6 0x13e001853b0a32 0x10d420f841d0251 0x15fc22f812d0b02) (w 0x6540ad816d03ea 0x14640a781fb09c2 0xb4a046c0030a76 0x414027808d0492)) (q (w 0x19bc312835704f2 0x19a432286630cfa 0x1040c987f3085a 0xc01387cf029e) (w 0x40c252804e811b 0xef4170815308aa 0xb2c1238223015a 0x1040c9808d047e))) (q (q (w 0x19a4322866510a2 0x9c3e7814f085a 0x1d2020c0030722 0x104c02d803301be) (w 0x1efc01180410876 0x9c1ed80210002 0x29400180a9029e 0x288c04b4021804e)) (q (w 0xa2020c2090047 0xa648f8a1911e6 0x18940208b0b0041 0x10601085270d72) (w 0x130c280816309f9 0x118457a845e809f 0x93409d84f5003a 0x3a4410867d11ee))))))) (q (q (q (q (q (q (w 0x233c30d861f01d6 0x58c10482b11446 0x2360208068803b 0x2343df839112b9) (w 0x8601080410412 0x67c0e381cf00d5 0x19d2020c003029e 0x2cd4476406b804e)) (q (w 0x275c216840b036a 0x172c569896b01ce 0x20bc35788510d72 0x148c35b88570d5a) (w 0x8403580b1011b 0x2a64b58528814b 0x8605287210041 0x12e229804b08a1))) (q (q (w 0x12c122860b0681 0x29601380330006 0x2a2041c083048d 0x188c2d588570e22) (w 0x2aac01040a98c3e 0xc01380828157 0xb34170891a8107 0x20c2ad845108ae)) (q (w 0xf7401a87050722 0xfd40a7802d0822 0x942057c0030a2a 0x1ee2059c2b302c6) (w 0xb5430d80b301b2 0xacc1ec80af0412 0x2de01080ab0012 0xe4402ac58300a9)))) (q (q (q (w 0xf6428a87050e2e 0xf64057820907ba 0x2ac01083f5016e 0x7437c40af8006) (w 0x2e61ec8020816f 0x3d408789510129 0x21c1118243015a 0x1240868103042a)) (q (w 0x67c020819b03d6 0xd5c04e800500de 0x1044016814f0012 0xb32002c0030042) (w 0x1994025810f015a 0x143828391085a 0xb4208808304f2 0x160018021029e))) (q (q (w 0x1d02020cbb10f75 0x13e200ec7b9003a 0x8841d4813b024e 0xabc00a801f0bf2) (w 0xb5400888f30a96 0x17b44288825117e 0x199433384950c4a 0xe44216869d0cde)) (q (w 0x7400187590412 0x2e40028009087a 0x160558021015e 0x53c01684110105) (w 0x2efc08440118006 0x20bc2d5885701c2 0x259c30d861f0c46 0x5610482b3120e))))) (q (q (q (q (w 0x1c8a00ec06b0009 0x2b4c5df811f0152 0x186c22b882f05c2 0x162c168855b0542) (w 0x9e421085670566 0x22c405401f8006 0x10413c87c10ea2 0x108400882a10b16)) (q (w 0x9c0a783c30a5a 0x1260018411005a 0x104024893b0b31 0x1421082a10b16) (w 0x9c0a783c30a5a 0x2e40088411005a 0x106001801d0042 0x41433781d70201))) (q (q (w 0x20042c58735126e 0x12600184210f86 0x24dc05682c70f81 0x189411188570486) (w 0x71c16b82a50c46 0x227447e804703f6 0x7400f80410092 0x441e1852d04f2)) (q (w 0x240a7802d0822 0x9c00280b90042 0x1944a0401d8006 0x742cc82090236) (w 0x1fda00ec0050172 0x4401a889d003e 0x1fd40a7802d0822 0x120c3dc893b0a2a)))) (q (q (q (w 0x2401387c90a3a 0x1543fb40118006 0x14540088209002a 0x1ee41c8893b0fea) (w 0x2e400e84830f92 0x8428e8009004e 0xc11f4005800a 0x5600182448023)) (q (w 0x88a00ec003048d 0xc150401f8006 0xd600181048043 0x1852020c00305b1) (w 0xc16f40478006 0x12e0018ace8093 0xfba02ac0030591 0xc038406b8006))) (q (q (w 0x1c6001857680df 0x108a043c00307e9 0xc06a408b8006 0x27600182f6812b) (w 0xb2054c00308f1 0xc0a7402d8006 0x2be001824e8157 0x33a05cc00303f9)) (q (w 0xc1c040bf8006 0x30e001814c8183 0x64a064c00305e9 0xc24240cd8006) (w 0x3560018aec819f 0x652001c0030221 0x35e159815b0c0a 0x104c03a855b0105)))))) (q (q (q (q (q (w 0x16e05580af00b6 0xe01380af0005 0x1abc42888250089 0x11601386750a46) (w 0x1ab431280d704a1 0x147c3eb80cd0d72 0x1f742c6805b00ea 0x2ac05783dd07b6)) (q (w 0x16e00282b30ace 0x122a03ac0051095 0x139c29b85690946 0x140430d869714b2) (w 0xacc05984c314ce 0x2c2c3ee40838412 0x1d404187d70012 0x1c24043805b087a))) (q (q (w 0x29e4001405b800a 0x28643eb84c10eda 0x15241ee87dd12c2 0x1438482b300b6) (w 0xf5c02dc0051046 0x20e013870700eb 0x1c12059c3d300b5 0x59c32a40cd9096)) (q (w 0x94427785370602 0xacc2b4882b0e36 0x1abc42886b90c4a 0x130c39786b50c8a) (w 0x35e29086ad105e 0x1ab44178089019a 0x1404180b30a42 0xf5c38640b38ace)))) (q (q (q (w 0x52059c05b0166 0x5bc46180350432 0x1844260847302b6 0xb8429086b9060e) (w 0xf4c20980a90066 0x9c059843b0a36 0x20c02d80870156 0x2ce1eb87128107)) (q (w 0x20e02d808307aa 0x20c03a83df0e19 0x1d602d83d50166 0x114438984a50df9) (w 0x10ec1e984130006 0x2ac041854900ea 0x162001c05b07aa 0x15a43a1816701ae))) (q (q (w 0x18941598ad304a2 0x1ab4417867d0d72 0x9c29386b50c8a 0x16600184c301ca) (w 0x16602c89950005 0x16c1ea87210005 0x7c00a405980b2 0xf9440740158206)) (q (w 0xc840058557071a 0x11cc17f831502b6 0x146c26084c908e2 0x2c2b484748017) (w 0x1ae431282b31672 0x1adc4a286ad105e 0x22407286b50c8a 0x166428f86ad105e))))) (q (q (q (q (w 0xb842528003000a 0x11441af82f90032 0x159c1e980270156 0x10ec20980a900b6) (w 0x340c2400b80b2 0x11c4239831502de 0x52006c51b08b2 0x1a00ac04902de)) (q (w 0x3400a8b4103de 0xf5400588050296 0xbe401580330a36 0x9c055845106be) (w 0x2a402d856707a6 0x1e02c843b0826 0x1143e782b30149 0x294c0d38b4102b6))) (q (q (w 0xd7c0038549097e 0xf4c20984510152 0xc02c843b0a36 0x159c01380ab07aa) (w 0x1e585800380b6 0xc002804f01a5 0x2400380b28007 0x1c82005c05b0006)) (q (w 0xc00580070012 0x1e07280b28007 0x1f72005c07f0f9d 0xf5c38b400d8132) (w 0x2c400180270002 0x560018005001a 0x5400280b30019 0xe00a87210006)))) (q (q (q (w 0x5638980010e2d 0x1c2200cc3dd0005 0x1d14002801901ca 0xe00183d5000a) (w 0x28c16880611151 0xf4402f40058566 0x2b4c04d80128033 0x9d441782070406)) (q (w 0x147c1c889f90d5a 0xc00c804b0086 0x3ac2ee4013814e 0x28042d3859b040e) (w 0x103c01288df057a 0x20bc35c86250566 0x1f2c3a185210d5a 0x4c3e780030f8e))) (q (q (w 0x208c1e887088027 0x102009c0130f8a 0x16ec2e940198042 0xea40e080d501da) (w 0xef448c83e909ee 0x7e1738851076e 0x1417380190e31 0xa404383db0e82)) (q (w 0x1ae430886250e8e 0x1adc42b86af104a 0x20bc15988a5044e 0xc05785230d5a) (w 0x148c356882f15a6 0x148c35c862512be 0x148c11386f90026 0x1b8413c808a800b))))))))) (q (q (q (q (q (q (q (w 0x1abc3a283db0f6a 0xc38480af0faa 0x4c0028b0b0a46 0x962ec8070800b) (w 0x4c002808d1045 0x1994308801e800b 0x13bc475401f8cde 0x9e45984270cca)) (q (w 0x1e5c2078209003d 0x1efc1c88027085a 0xacc3f4801300d2 0x4e00180050fba) (w 0x24642cf843f0049 0x2d4028881907d2 0xd643d38665018a 0x7e17383931526))) (q (q (w 0x1600287210025 0x27409680c30039 0x7617281f88027 0x9617584a91231) (w 0xce425e80fd0ebd 0x259c05084a9002e 0x1fd415984fb0986 0x1f443fe87eb0f82)) (q (w 0x1c32013c003010e 0x2aac387870b0176 0x1eda014c0030012 0xc3f287c71276) (w 0x111c02680528057 0x1eec01740338a3a 0x240158033013e 0xf6400480270052)))) (q (q (q (w 0x9e00283cf07ba 0xf643e2809f0f69 0x9c3ea8ab5079e 0x12013c003000a) (w 0x61c3a34029879e 0x1edc1c880090fc6 0x19a017c00307b2 0x194c368401b8036)) (q (w 0x4441580ad0262 0x158c495852f0182 0x1cbc45284bc8023 0xdac34d86d31576) (w 0x12a40088ac10172 0x130c159881b094a 0x1c3c38282e70722 0x166421b80210e0e))) (q (q (w 0xf64014802f07ba 0xce002802d004e 0x24dc02386070cc5 0x5c01882070f36) (w 0x3740b380330722 0x41c2a482b30986 0x244cb80270ace 0x1200bc00507ba)) (q (w 0x141ec870507ba 0xc14106801a8067 0x21bc04287a700da 0x2844b383390b6a) (w 0x34417384fb0952 0xe4426185490566 0x159c01983910062 0x140138029005e))))) (q (q (q (q (w 0x28dc277803e8037 0x2400d87b90f92 0x14014802f07b2 0x130c06587408037) (w 0x3bc3d987b90eee 0x1c62018c00907b2 0x61c3a182e70f46 0xce01780310722)) (q (w 0x1cac3e480bd1405 0x6c01883910066 0x14014802f0012 0x2c4c51c4017802e) (w 0x1041b586d10e5e 0x12ac0b3801102ae 0x13ec06e84a50952 0x843e282e70566))) (q (q (w 0xf643da87d900de 0x243eb84c30faa 0x2522008c003005a 0xacc49885af0a72) (w 0x38c30e849e8037 0x59c00d82790082 0x13ec06e84ab02d2 0x2d0c17384c30566)) (q (w 0x4439383cf0f8a 0x1f643eb83dd0e12 0xb41ec87b50faa 0x140048027002e) (w 0x15c3f140118006 0x440018009009e 0x3c40084017800a 0x2400b87d70faa)))) (q (q (q (w 0xf5c002c003000a 0x5e1e980048023 0x138c07480630ead 0xb9c35b89450d02) (w 0x1084069851b0992 0x21944158405000a 0x20bc173800f1472 0x1abc35687071032)) (q (w 0x14841e5802107fa 0x1c2c38986f70e0a 0x5c15c8087000a 0x12007c0110006) (w 0x8f440b401b8796 0x1c1c17383b705ca 0x206441785f90036 0xa2c13e820310a2))) (q (q (w 0x1acc34086af0d5a 0x1c3c38987050a42 0xc15c80110e16 0x1be2007c017001e) (w 0x3e007800507ae 0x1c2c38984a70df9 0xf54001800f0022 0xc03d400f800a)) (q (w 0x2674049881e8023 0x1741de8025076e 0x394357881910a2 0x1084356882f0112) (w 0xb9c0078567000a 0x6c33a85990d56 0x148415980e1002e 0x3a008c00f0022)))))) (q (q (q (q (q (w 0x12007c0110e42 0x1c4a002c00f07aa 0x31a007c02d015e 0xc3f480050006) (w 0x2bc040800e8023 0xf4438b400f800a 0x140404017800a 0x67c0fd8a228037)) (q (w 0x1cc2478a890262 0x28ac37a807707b6 0x400a80af086e 0x1abc40c86b90c4a) (w 0x1164008800b0a42 0x1d4c00180050076 0x9e002803b0002 0x8403580c90025))) (q (q (w 0x4e0028807015e 0xc1433280250ef1 0x21bc3ad842d018a 0xe441738a370a8e) (w 0x4e04a8012804b 0x9400685850071 0xf6c3df80130e62 0xc40387f90022)) (q (w 0x2c00a8027000a 0x5600280870076 0x54014c0050161 0xb43908014805b) (w 0x744ce8338802b 0x172c42888190ebe 0xb9c49b866f0cca 0x27f431f8116803b)))) (q (q (q (w 0x1a200ec437003a 0x12e4005402d804e 0x5401687bf14f6 0x4600280270022) (w 0x42006c3d70019 0x4439080050162 0x5600280968023 0x3e00280b1001d)) (q (w 0x5aa013c0050c31 0x13dc096824d006e 0x9e413e83b7017e 0xac44058a231352) (w 0xb413c80ce805b 0x6403c80151016 0x1abc312861110a2 0xf6c35e85250d72))) (q (q (w 0x1fb40088801004e 0xc002801b001e 0xf6c02a8072802b 0x5440483d10016) (w 0x1400787ed0036 0x3e01e80290006 0x4c4028bad1105 0x1efc22383910fd2)) (q (w 0xc389801107b6 0x1cc400f832c8027 0x29ec22382e70026 0xf6c3df87e90722) (w 0xc00787130022 0x140078713001a 0xf74006c00f0e42 0x460028717001f))))) (q (q (q (q (w 0xfea009caab0019 0x1584151833b07d6 0x23a00ac5830a76 0xe4401286f70042) (w 0xf54382870905ce 0x1c34387808707b2 0xc385800d0012 0x6e1ec800c8033)) (q (w 0x6400d84b90e09 0x3c386870b0026 0xc00680090022 0x461e7800c801f) (w 0xa8c0d483f30d75 0x3a009c021139e 0x4a008c0110cea 0xc00685830a2a))) (q (q (w 0xf642cc800e8027 0x1af400e4019801a 0x2440087f70fda 0x3400883d9001e) (w 0x6e00180050032 0x1fac3fe857d0039 0x1c6200ec0030fea 0x206440581af00fa)) (q (w 0x19bc33286250b96 0xd420281d70856 0x4c00a811304f2 0xed40048391003a) (w 0x441ec800f0842 0xc006801b0032 0xed4243802a8027 0x3c00980190636)))) (q (q (q (w 0x3c00681390022 0x3e001804b001b 0x148435c86250045 0x46002800d0412) (w 0x4e00b803d14f5 0x56002800f0fc1 0x5401e804b0fb9 0xf3c00ac003001a)) (q (w 0x3c55540138026 0x14009800b0f8a 0x1400583cb001f 0x2c1ea800e8017) (w 0x201a007c3b50017 0x1c4a002c0050022 0x1400780011122 0x2440064011802a))) (q (q (w 0x14000874f0027 0x1400087dd001e 0x1a008c00f0022 0x443a7800f0002) (w 0x600780050002 0x2dc386400587ba 0xc00680090096 0x1e002800106aa)) (q (w 0xc02580130df1 0x137c17d400f801a 0x19f44a2897d127a 0x17942f185eb1032) (w 0x82403281630302 0x343ea87090fae 0x2400780030016 0xf540008005000e))))))) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h27 h28 h32 h33 h44 h46 h52 h56 h58 h59 h64 h79 h107 h108 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4160,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1190 32),Z2375,Z3566⟩,⟨Z288,Z1507,Z2677,Z3787⟩,⟨Z651,Z1771,(R u121 Z2938 121),Z3923⟩,⟨(R (R Z1014 u28 28) u52 52),Z2009,Z3263,Z4026⟩⟩,⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1251 27) 57),Z2435,Z3617⟩,⟨(R u11 (R u1 Z408 1) 11),Z1545,(R u101 (R u85 Z2745 85) 101),Z3831⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3948⟩,⟨(R u21 Z1044 21),Z2052,Z3327,Z4080⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R Z1337 u122 122),Z2551,Z3661⟩,⟨Z474,(R u27 Z1572 27),Z2806,Z3874⟩,⟨Z903,(R u101 Z1892 101),(R u121 Z3143 121),(R Z3969 u79 79)⟩,⟨(R u21 Z1083 21),(R Z2168 u122 122),Z3432,Z4112⟩⟩,⟨⟨Z159,(R u21 Z1449 21),(R (R Z2618 u52 52) u59 59),Z3757⟩,⟨(R u27 (R u11 Z515 11) 27),Z1712,(R u56 Z2863 56),Z3899⟩,⟨(R u27 Z944 27),(R u101 Z1938 101),(R Z3207 u122 122),Z4000⟩,⟨(R u21 Z1141 21),(R u108 Z2268 108),Z3506,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4167,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2386,Z3572⟩,⟨Z300,(R u32 Z1513 32),Z2688,Z3810⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z1787 u33 33) u43 43),(R u121 Z2942 121),Z3931⟩,⟨Z1018,(R u56 Z2019 56),Z3302,Z4031⟩⟩,⟨⟨(R u65 Z64 65),(R Z1282 u91 91),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3635⟩,⟨(R u65 Z450 65),(R u32 (R u27 Z1554 27) 32),(R u56 Z2765 56),Z3837⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1844 u44 44) u52 52),(R u108 Z3095 108),Z3953⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),Z3335,Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u27 (R u11 Z1355 11) 27),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨Z479,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u56 Z2814 56),Z3878⟩,⟨Z920,(R u101 Z1898 101),Z3158,(R Z3974 u79 79)⟩,⟨(R u85 Z1106 85),(R u107 (R Z2222 u75 75) 107),Z3437,Z4117⟩⟩,⟨⟨Z163,(R u85 Z1475 85),Z2632,Z3761⟩,⟨(R u27 (R u11 Z524 11) 27),Z1727,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3906⟩,⟨(R u27 Z956 27),Z1957,Z3231,Z4007⟩,⟨Z1154,(R u37 Z2290 37),Z3512,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,Z2398,Z3579⟩,⟨(R (R Z352 u69 69) u79 79),Z1518,(R Z2698 u120 120),Z3823⟩,⟨Z721,(R u107 Z1799 107),(R u121 Z3026 121),Z3935⟩,⟨Z1027,(R u56 Z2028 56),Z3317,Z4038⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1311 u28 28) u58 58),(R u108 Z2478 108),Z3645⟩,⟨Z462,(R u32 (R u27 Z1559 27) 32),Z2770,Z3860⟩,⟨Z883,(R u37 Z1873 37),(R u57 Z3106 57),Z3958⟩,⟨(R u85 Z1068 85),(R u121 (R u107 Z2106 107) 121),Z3351,Z4102⟩⟩,⟨⟨Z148,Z1435,(R Z2589 u122 122),Z3708⟩,⟨Z491,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2824,Z3882⟩,⟨Z925,(R u37 Z1906 37),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z3979 u79 79)⟩,⟨(R u85 Z1111 85),(R u108 (R u107 Z2253 107) 108),Z3467,Z4122⟩⟩,⟨⟨Z179,(R u85 Z1488 85),Z2641,Z3774⟩,⟨(R u11 Z567 11),Z1750,(R u57 Z2925 57),Z3912⟩,⟨Z972,(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64),Z4013⟩,⟨(R u85 Z1166 85),Z2325,Z3519,Z4149⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R u107 Z2414 107),Z3613⟩,⟨Z403,Z1533,(R u37 (R u21 Z2719 21) 37),Z3827⟩,⟨Z814,Z1814,(R u121 (R u107 Z3037 107) 121),(R Z3940 u79 79)⟩,⟨Z1038,Z2033,Z3321,Z4045⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1316,(R Z2511 u33 33),Z3653⟩,⟨Z470,(R u32 Z1563 32),Z2798,Z3864⟩,⟨Z898,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3118 57),(R Z3962 u79 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3417,Z4107⟩⟩,⟨⟨Z155,(R (R Z1442 u91 91) u96 96),Z2594,Z3715⟩,⟨Z502,(R u101 (R u65 Z1692 65) 101),Z2851,Z3886⟩,⟨Z932,(R u101 Z1933 101),Z3198,Z3992⟩,⟨(R u21 Z1130 21),(R u108 (R u107 Z2257 107) 108),Z3495,Z4135⟩⟩,⟨⟨Z186,Z1500,Z2645,Z3780⟩,⟨(R Z612 u75 75),Z1760,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3919 u79 79)⟩,⟨Z990,(R u101 Z1987 101),Z3259,Z4021⟩,⟨(R u85 Z1171 85),Z2369,Z3525,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4161,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u56 (R u32 Z1191 32) 56),Z2377,Z3568⟩,⟨Z291,Z1510,Z2682,Z3789⟩,⟨Z654,Z1772,(R u121 Z2939 121),Z3927⟩,⟨(R (R Z1015 u28 28) u52 52),Z2011,Z3291,Z4027⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3618⟩,⟨(R u11 (R u1 Z417 1) 11),Z1546,(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3949⟩,⟨(R u21 Z1046 21),(R Z2058 u120 120),Z3328,Z4082⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),Z2560,Z3663⟩,⟨Z475,Z1573,(R u56 Z2811 56),Z3875⟩,⟨Z904,(R u101 Z1894 101),(R u121 Z3144 121),(R Z3970 u79 79)⟩,⟨(R u21 Z1085 21),(R u108 (R u107 Z2198 107) 108),Z3433,Z4113⟩⟩,⟨⟨Z160,(R u21 Z1452 21),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R u11 Z517 11),Z1723,(R u56 Z2869 56),Z3900⟩,⟨(R u27 Z945 27),(R u101 Z1939 101),(R Z3209 u122 122),Z4001⟩,⟨(R u21 Z1142 21),(R u108 Z2275 108),Z3508,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1201 56),Z2390,Z3574⟩,⟨Z332,(R u32 Z1514 32),Z2689,Z3816⟩,⟨Z702,(R (R Z1791 u33 33) u43 43),(R u121 Z2943 121),Z3932⟩,⟨Z1019,Z2022,(R (R Z3314 u96 96) u120 120),Z4032⟩⟩,⟨⟨(R u65 Z65 65),Z1288,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3639⟩,⟨(R Z455 u75 75),(R u32 Z1556 32),(R u56 Z2766 56),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z1849 108),(R u108 Z3097 108),Z3954⟩,⟨(R u85 Z1064 85),(R (R Z2086 u33 33) u43 43),Z3337,Z4093⟩⟩,⟨⟨(R u65 Z130 65),(R u27 (R u11 Z1358 11) 27),(R (R Z2567 u52 52) u58 58),Z3691⟩,⟨Z484,(R u32 Z1608 32),(R u56 Z2815 56),Z3879⟩,⟨Z922,(R u101 Z1901 101),Z3167,(R Z3975 u79 79)⟩,⟨(R u85 Z1107 85),(R u108 (R u107 Z2250 107) 108),Z3439,Z4118⟩⟩,⟨⟨Z164,(R u85 Z1481 85),Z2633,Z3762⟩,⟨(R u27 (R u11 Z529 11) 27),Z1729,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3907⟩,⟨Z959,Z1958,(R (R Z3232 u59 59) u64 64),Z4008⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3514,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1230 u96 96) u120 120),Z2402,Z3591⟩,⟨Z400,Z1520,(R Z2699 u120 120),Z3824⟩,⟨Z722,(R u107 Z1800 107),(R u121 Z3027 121),Z3937⟩,⟨Z1031,Z2029,Z3318,Z4039⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),Z2485,Z3649⟩,⟨Z463,(R u32 (R u27 Z1560 27) 32),Z2778,Z3861⟩,⟨Z894,(R u37 Z1879 37),(R u57 Z3111 57),Z3959⟩,⟨(R u85 Z1069 85),(R u121 Z2109 121),Z3352,Z4103⟩⟩,⟨⟨Z149,Z1436,(R Z2591 u122 122),Z3710⟩,⟨Z496,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2832,Z3883⟩,⟨Z927,(R u37 Z1908 37),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z3980 u79 79)⟩,⟨(R u85 Z1112 85),(R u108 (R u107 Z2254 107) 108),Z3488,Z4123⟩⟩,⟨⟨Z180,(R u85 Z1490 85),Z2642,Z3775⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1754,(R u57 Z2926 57),Z3915⟩,⟨(R Z983 u91 91),(R u37 Z1969 37),Z3245,Z4014⟩,⟨(R u85 Z1167 85),Z2358,Z3521,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1239 27) 57),Z2416,Z3614⟩,⟨Z404,Z1536,(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨Z816,Z1818,(R u121 (R u107 Z3039 107) 121),Z3942⟩,⟨Z1039,Z2044,Z3322,Z4047⟩⟩,⟨⟨(R u1 Z91 1),Z1325,(R u121 Z2516 121),Z3654⟩,⟨Z471,(R u27 Z1566 27),Z2799,Z3866⟩,⟨Z899,(R u101 Z1889 101),(R u121 Z3132 121),(R Z3963 u79 79)⟩,⟨(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),Z3422,Z4108⟩⟩,⟨⟨Z156,(R (R Z1443 u91 91) u96 96),Z2613,Z3752⟩,⟨Z504,(R u101 (R u65 Z1698 65) 101),(R Z2855 u120 120),Z3895⟩,⟨Z936,(R u101 Z1934 101),Z3199,Z3993⟩,⟨(R u21 Z1131 21),(R u108 (R u107 Z2258 107) 108),Z3496,Z4136⟩⟩,⟨⟨Z191,(R u32 Z1501 32),Z2646,Z3783⟩,⟨Z625,Z1761,(R u121 Z2935 121),Z3920⟩,⟨(R Z1010 u28 28),(R u101 Z1996 101),Z3260,Z4022⟩,⟨Z1182,Z2370,Z3540,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4165,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1193 32),Z2382,Z3569⟩,⟨(R Z296 u69 69),(R u32 Z1511 32),Z2683,Z3791⟩,⟨(R (R Z670 u69 69) u79 79),Z1775,(R u121 Z2940 121),Z3928⟩,⟨Z1016,Z2016,Z3293,Z4028⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3619⟩,⟨(R u11 (R u1 Z421 1) 11),(R Z1550 u96 96),Z2753,Z3833⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1842 u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3950⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,Z3331,Z4086⟩⟩,⟨⟨(R u65 Z115 65),(R Z1339 u122 122),(R (R Z2562 u52 52) u58 58),Z3665⟩,⟨Z477,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u56 Z2812 56),Z3876⟩,⟨Z906,(R u101 Z1895 101),(R u121 Z3150 121),(R Z3972 u79 79)⟩,⟨(R u85 Z1103 85),(R u108 (R u107 Z2201 107) 108),Z3434,Z4115⟩⟩,⟨⟨Z161,(R u21 Z1456 21),Z2625,Z3759⟩,⟨(R u27 (R u11 Z518 11) 27),Z1724,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3901⟩,⟨Z946,(R u101 Z1940 101),(R Z3210 u122 122),Z4002⟩,⟨(R u21 Z1143 21),Z2276,Z3509,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1202 32) 56),Z2391,Z3575⟩,⟨Z333,(R u32 Z1515 32),Z2693,Z3817⟩,⟨Z714,(R u107 Z1796 107),(R u121 Z2944 121),Z3933⟩,⟨Z1020,(R u56 Z2023 56),(R (R Z3315 u96 96) u120 120),Z4033⟩⟩,⟨⟨(R u65 Z67 65),Z1305,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3641⟩,⟨Z459,(R u32 Z1557 32),(R u56 Z2767 56),Z3858⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 Z1859 108),(R Z3100 u122 122),Z3955⟩,⟨(R u85 Z1065 85),(R u121 (R u107 Z2093 107) 121),Z3339,Z4098⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2586,Z3703⟩,⟨Z486,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2816 56),Z3880⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z3976 u79 79)⟩,⟨(R u85 Z1108 85),(R u108 (R u107 Z2251 107) 108),Z3447,Z4119⟩⟩,⟨⟨Z173,(R u85 Z1482 85),Z2636,Z3763⟩,⟨(R (R u11 Z534 11) u43 43),Z1732,(R u57 Z2923 57),Z3909⟩,⟨Z968,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),Z4011⟩,⟨(R u85 Z1158 85),(R u101 Z2307 101),Z3515,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1232 u96 96) u120 120),(R Z2404 u43 43),Z3602⟩,⟨Z401,Z1525,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z723,(R u107 Z1808 107),(R u121 (R u107 Z3028 107) 121),Z3938⟩,⟨Z1036,(R u56 Z2030 56),Z3319,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R Z1313 u58 58),Z2488,Z3651⟩,⟨Z466,(R u32 Z1561 32),Z2796,Z3862⟩,⟨Z896,(R u37 Z1880 37),(R u57 Z3112 57),Z3960⟩,⟨(R u85 Z1073 85),Z2117,Z3359,Z4105⟩⟩,⟨⟨Z150,Z1440,(R Z2592 u122 122),Z3712⟩,⟨Z497,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2849,Z3884⟩,⟨Z929,(R u37 Z1911 37),Z3186,Z3982⟩,⟨Z1128,(R u108 (R u107 Z2255 107) 108),Z3489,Z4133⟩⟩,⟨⟨Z181,(R u85 Z1493 85),Z2643,Z3776⟩,⟨(R u108 Z604 108),Z1755,(R u57 Z2927 57),Z3917⟩,⟨(R Z988 u91 91),(R u37 Z1970 37),Z3246,Z4016⟩,⟨(R u85 Z1168 85),Z2359,Z3522,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R u107 Z2420 107),Z3615⟩,⟨Z405,Z1543,(R u101 (R u85 Z2736 85) 101),Z3829⟩,⟨Z818,Z1819,Z3052,Z3943⟩,⟨Z1040,Z2046,Z3323,Z4048⟩⟩,⟨⟨(R u1 Z92 1),Z1328,Z2541,Z3656⟩,⟨Z472,Z1569,(R Z2802 u120 120),Z3868⟩,⟨Z900,(R u101 Z1890 101),(R u121 Z3137 121),(R Z3964 u79 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3424,Z4109⟩⟩,⟨⟨Z157,(R (R Z1445 u91 91) u96 96),(R (R Z2615 u52 52) u59 59),Z3753⟩,⟨Z507,(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),Z3896⟩,⟨(R u27 Z941 27),(R u101 Z1936 101),(R Z3205 u122 122),Z3994⟩,⟨(R u21 Z1133 21),(R u108 (R u107 Z2259 107) 108),Z3500,Z4138⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1503 32),Z2675,Z3784⟩,⟨(R Z643 u5 5),Z1763,(R u121 Z2936 121),Z3921⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1998 101),Z3261,Z4023⟩,⟨(R u32 Z1187 32),Z2371,Z3563,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2385,Z3570⟩,⟨(R Z298 u69 69),(R u32 Z1512 32),Z2687,Z3792⟩,⟨Z671,Z1784,(R u121 Z2941 121),Z3929⟩,⟨Z1017,(R u56 Z2017 56),Z3296,Z4029⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1280 121),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3620⟩,⟨(R u65 Z449 65),Z1553,(R u56 Z2764 56),Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3952⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3333,Z4088⟩⟩,⟨⟨(R u65 Z117 65),(R Z1340 u122 122),(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨Z478,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u56 Z2813 56),Z3877⟩,⟨Z908,(R u101 Z1896 101),Z3155,(R Z3973 u79 79)⟩,⟨(R u85 Z1104 85),(R u108 (R u107 Z2204 107) 108),Z3436,Z4116⟩⟩,⟨⟨Z162,Z1470,Z2630,Z3760⟩,⟨(R u27 (R u11 Z520 11) 27),Z1726,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3905⟩,⟨(R u27 Z954 27),(R u101 Z1941 101),Z3211,Z4004⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3510,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,Z2392,Z3577⟩,⟨Z336,(R u32 Z1516 32),(R Z2694 u120 120),Z3820⟩,⟨Z719,Z1797,(R (R u121 Z2945 121) u122 122),Z3934⟩,⟨Z1026,(R u56 Z2025 56),(R (R Z3316 u96 96) u120 120),Z4037⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1310 u28 28) u58 58),(R u108 Z2467 108),Z3644⟩,⟨Z460,(R u32 (R u27 Z1558 27) 32),(R u56 Z2768 56),Z3859⟩,⟨(R u85 (R u65 Z875 65) 85),Z1867,Z3105,Z3956⟩,⟨(R u85 Z1066 85),(R u121 (R u107 Z2102 107) 121),Z3341,Z4100⟩⟩,⟨⟨Z141,Z1434,(R Z2588 u122 122),Z3707⟩,⟨Z488,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2823,Z3881⟩,⟨Z924,Z1905,(R (R Z3180 u58 58) u64 64),(R Z3978 u79 79)⟩,⟨(R u85 Z1109 85),(R u108 (R u107 Z2252 107) 108),Z3458,Z4121⟩⟩,⟨⟨Z175,(R u85 Z1484 85),Z2639,Z3764⟩,⟨Z565,(R Z1735 u33 33),(R u57 Z2924 57),Z3910⟩,⟨Z969,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),Z4012⟩,⟨(R u85 Z1159 85),(R u101 Z2322 101),Z3517,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1233 u96 96) u120 120),(R Z2408 u43 43),Z3604⟩,⟨Z402,Z1532,(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨(R Z748 u16 16),(R u107 Z1811 107),(R u121 Z3036 121),Z3939⟩,⟨Z1037,(R u56 Z2031 56),Z3320,Z4042⟩⟩,⟨⟨Z88,(R (R Z1314 u28 28) u58 58),(R u57 Z2490 57),Z3652⟩,⟨Z469,(R u32 Z1562 32),Z2797,Z3863⟩,⟨Z897,(R u37 Z1885 37),(R u57 Z3117 57),(R Z3961 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3378,Z4106⟩⟩,⟨⟨Z151,(R (R Z1441 u91 91) u96 96),(R Z2593 u122 122),Z3713⟩,⟨Z499,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2850,Z3885⟩,⟨Z930,(R u101 Z1932 101),Z3188,Z3984⟩,⟨Z1129,(R u108 (R u107 Z2256 107) 108),Z3491,Z4134⟩⟩,⟨⟨Z184,Z1496,Z2644,Z3778⟩,⟨(R u108 Z607 108),Z1757,(R u57 Z2928 57),Z3918⟩,⟨Z989,(R u37 Z1972 37),Z3258,Z4017⟩,⟨(R u85 Z1170 85),Z2365,Z3524,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),(R u107 Z2425 107),Z3616⟩,⟨Z406,Z1544,(R u101 (R u85 Z2742 85) 101),Z3830⟩,⟨(R (R Z826 u79 79) u96 96),Z1831,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3944⟩,⟨Z1041,Z2050,Z3325,Z4049⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R Z1336 u122 122),Z2548,Z3658⟩,⟨Z473,(R u27 Z1571 27),(R Z2803 u120 120),Z3873⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z3138 121),(R Z3968 u79 79)⟩,⟨(R u21 Z1081 21),(R u108 Z2158 108),Z3427,Z4111⟩⟩,⟨⟨Z158,Z1447,(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u11 Z513 11),(R u101 (R u65 Z1704 65) 101),(R u56 Z2862 56),(R Z3897 u79 79)⟩,⟨Z943,(R u101 Z1937 101),(R Z3206 u122 122),Z3996⟩,⟨(R u21 Z1140 21),(R u108 Z2266 108),Z3505,Z4139⟩⟩,⟨⟨Z287,(R u32 Z1504 32),Z2676,Z3786⟩,⟨Z650,Z1765,(R u121 Z2937 121),Z3922⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z2000 101),Z3262,Z4025⟩,⟨(R u56 Z1189 56),Z2374,Z3564,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
