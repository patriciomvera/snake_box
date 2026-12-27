import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2689711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 16443416757)) (node (lf 11342520455) (lf 12819243183) (lf 51682885550102) (lf 3195163)) (node (lf 12147925139) (lf 8254890043) (lf 123710025162911) (lf 3318163)) (node (lf 14832279693) (lf 13893165191) (lf 68727060930661) (lf 548899))) (node (node (node (lf 873787397950718084) (lf 15301697636) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 123709085573265) (lf 68727664902204)) (node (lf 918828891648401540) (lf 62125695672361) (lf 14832853203) (lf 3227943)) (node (lf 47830433718291) (lf 8389107765) (lf 1153045214564941984) (lf 3187075)) (node (lf 8191210140627843104918) (lf 876623) (lf 8855504637150434525356) (lf 16912769148))) (node (node (lf 11074183301) (lf 876603) (lf 6107619411) (lf 901214)) (node (lf 97316510998665) (lf 1466419) (lf 12839492374438441861196) (lf 3195205)) (node (lf 1253401) (lf 1597507) (lf 15906676933) (lf 138548129792016)) (node (lf 15100813465) (lf 7315529805) (lf 62129856946225) (lf 117659824472116))) (node (node (lf 13355901063) (lf 11879686309) (lf 414377900465750036) (lf 3178761)) (node (lf 10403111059) (lf 103915996881045) (lf 14832804045) (lf 3211601)) (node (lf 155037179535378) (lf 15369609413) (lf 1892521) (lf 1335454)) (node (lf 55528088969221) (lf 5436465223) (lf 2007251) (lf 15435874371)))) (node (node (node (node (lf 548871) (lf 126458199326806) (lf 548871) (lf 548871)) (lf 56628003282983) (lf 62127843434513) (lf 8389615707)) (node (lf 92919001325701) (lf 12819226767) (lf 1108007568553951382) (lf 3178785)) (node (lf 12147957909) (lf 12685107355) (lf 1008928926708973774) (lf 3309923)) (node (lf 990895282853200020) (lf 118211393151111) (lf 68727060930605) (lf 14228414548))) (node (node (node (lf 4630585349) (lf 15435915366) (lf 4630585349) (lf 4630585349)) (lf 26391030841352) (lf 14027432081) (lf 141304224768189)) (node (lf 96217938927759) (lf 3288670225) (lf 16846119067) (lf 3195179)) (node (lf 5838659603) (lf 12685107381) (lf 6913040483) (lf 10939924496)) (node (lf 2214797329) (lf 1695949) (lf 62129856897103) (lf 116559507521576))) (node (node (lf 1543577607) (lf 1925293) (lf 14698586323) (lf 17249042656)) (node (lf 7674638247921714299016) (lf 483379) (lf 139103322218715) (lf 3342661)) (node (lf 17593863946260) (lf 811075) (lf 61029808365607) (lf 98966247473176)) (node (lf 319523) (lf 7315628109) (lf 62129789599792) (lf 12080472116))) (node (node (lf 22541666164743) (lf 11611185293) (lf 121510330671253) (lf 3326217)) (node (lf 46730922074131) (lf 9002839869819446395028) (lf 1826911) (lf 3162451)) (node (lf 14698111123) (lf 15369543813) (lf 1974441) (lf 1597598)) (node (lf 55528894275589) (lf 7449731143) (lf 2023603) (lf 1597547)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 62128917192721) (lf 16980599003)) (node (lf 11342585993) (lf 3288719401) (lf 1794139) (lf 3293473)) (node (lf 117110136316053) (lf 16845889723) (lf 53332690051105) (lf 3309933)) (node (lf 105014032031895) (lf 1712327) (lf 110016824881924623630630956) (lf 15301640227))) (node (node (node (lf 4630683653) (lf 16107044971) (lf 4630683653) (lf 4630683653)) (lf 12416589993) (lf 16175079633) (lf 9445872513900345131196)) (node (lf 927837190414786694) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3326251)) (node (lf 118207768879251) (lf 16980091061) (lf 59930162520101) (lf 13087408144)) (node (lf 1297089471455625232) (lf 1794255) (lf 7449927759) (lf 126455112319016))) (node (node (lf 2617434119) (lf 1925307) (lf 14698569875) (lf 3195139)) (node (lf 1204243) (lf 12550824083) (lf 16980353243) (lf 3342663)) (node (lf 101715631349911) (lf 1859779) (lf 56631426072614) (lf 117657945423896)) (node (lf 1368227) (lf 15906513101) (lf 1007699) (lf 14227767363))) (node (node (lf 9739988966106397196292) (lf 15906218125) (lf 1098995421161226388) (lf 3277077)) (node (lf 46732801155093) (lf 409638) (lf 6510338135) (lf 3178845)) (node (lf 12684894363) (lf 1630279) (lf 909419) (lf 15302115428)) (node (lf 99517413531813) (lf 4058707078566841466894) (lf 1859795) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 15101206735) (lf 68727732019293)) (node (lf 11611021453) (lf 7583703087) (lf 6376087635) (lf 3309861)) (node (lf 117110136283269) (lf 4094124085) (lf 53332622835744) (lf 3285391)) (node (lf 105014031999119) (lf 630851) (lf 139104396091621) (lf 1925283))) (node (node (node (lf 11074084997) (lf 138554572243056) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 1728595) (lf 9445872510601273245884)) (node (lf 2951623176328392572936) (lf 132503030833297) (lf 68725987057741) (lf 3178813)) (node (lf 118208171532435) (lf 491568) (lf 59380406698020) (lf 125353990062096)) (node (lf 88521357598865) (lf 1053962173398220994) (lf 1080995317913796782) (lf 138549740404776))) (node (node (lf 10134560903) (lf 7315267629) (lf 51132995510293) (lf 3293443)) (node (lf 1812127763) (lf 32988906012708) (lf 139103322218701) (lf 3260747)) (node (lf 828746454143238280) (lf 55531042021381) (lf 1892581) (lf 10201423896)) (node (lf 29140078370853) (lf 15906611405) (lf 679987) (lf 15033172035))) (node (node (lf 92918464454791) (lf 7449485359) (lf 52232641372183) (lf 3227927)) (node (lf 10182981059645083369476) (lf 101716973658265) (lf 12913153249393756520526) (lf 3162463)) (node (lf 10805747853) (lf 12027664488512300269574) (lf 1958123) (lf 16107421808)) (node (lf 125906229502117) (lf 16040714439) (lf 16980549845) (lf 125358553464916))))) (node (node (node (node (node (lf 155653) (lf 138552693194836) (lf 155653) (lf 155653)) (lf 1368103) (lf 1712209) (lf 16577781975)) (node (lf 84122371432581) (lf 11879702671) (lf 122609976631495) (lf 3244315)) (node (lf 14295408787) (lf 549472143847866394) (lf 123710025097375) (lf 3342687)) (node (lf 14832607373) (lf 15503909063) (lf 62129722662989) (lf 1335363))) (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 132505178595473) (lf 68727664771132)) (node (lf 1216014783430647814) (lf 3288702993) (lf 14832853147) (lf 3309863)) (node (lf 1677910023) (lf 8389107757) (lf 9445746397716005126304) (lf 3219847)) (node (lf 8191210140627843104910) (lf 745539) (lf 9298240007368015970476) (lf 98967321215016))) (node (node (lf 13221666949) (lf 10994736881380318609442) (lf 5839151123) (lf 8188182622)) (node (lf 114908697043081) (lf 434227) (lf 12839492372788973043788) (lf 3227973)) (node (lf 18143619768341) (lf 565315) (lf 9003074083391570215076) (lf 10604445720)) (node (lf 15100813457) (lf 6241755205) (lf 62129856716849) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 50583239688212) (lf 3211529)) (node (lf 7748434236364146507923) (lf 6936804533563976614036) (lf 16980353237) (lf 3244369)) (node (lf 10671579283) (lf 13758931077) (lf 1974501) (lf 11275583528)) (node (lf 29140078338053) (lf 6376005711) (lf 2007219) (lf 15436636262)))) (node (node (node (node (lf 548883) (lf 14362173526) (lf 548883) (lf 548883)) (lf 2751782919) (lf 62128917192781) (lf 8389615675)) (node (lf 10268778629) (lf 16040583343) (lf 1108003719927611542) (lf 3211553)) (node (lf 14295441557) (lf 16845873339) (lf 1008928926708908190) (lf 3342691)) (node (lf 990895282853200012) (lf 127007486173319) (lf 62129722466349) (lf 14362001443))) (node (node (node (lf 1409392645) (lf 15772467302) (lf 1409392645) (lf 1409392645)) (lf 26391030824968) (lf 132506252353741) (lf 141304224653501)) (node (lf 113810124972175) (lf 7583703081) (lf 9224371956933029675162) (lf 3244331)) (node (lf 5838659591) (lf 16980091067) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 53328528744465) (lf 1679555) (lf 62129856897071) (lf 117659019165736))) (node (node (lf 2617319431) (lf 1433763) (lf 14295916691) (lf 17248944352)) (node (lf 7674638256168252850316) (lf 417811) (lf 15101305051) (lf 3211591)) (node (lf 13745371906056) (lf 1614019) (lf 61029808136231) (lf 10201096216)) (node (lf 417827) (lf 6241755149) (lf 62129655382064) (lf 15772057652))) (node (node (lf 13745036271621) (lf 15906218149) (lf 1098999269653364932) (lf 3244303)) (node (lf 46732801122323) (lf 9002857884217955877012) (lf 53332690034775) (lf 3227987)) (node (lf 102815008776339) (lf 117111747289221) (lf 131956832239784) (lf 14228373588)) (node (lf 88253503491431971867082756) (lf 5302181903) (lf 2056419) (lf 1925315)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 6912532487) (lf 12396644407632502292496) (lf 16980598971)) (node (lf 11342651529) (lf 26941189333009) (lf 6376104027) (lf 3326241)) (node (lf 12147925125) (lf 16845856923) (lf 53332689952801) (lf 3342701)) (node (lf 122606218076311) (lf 14027382921) (lf 110016382146554406048989228) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 16108052592) (lf 4630814725) (lf 4630814725)) (lf 11879653513) (lf 15101206673) (lf 9445872513900345000124)) (node (lf 927837191354310790) (lf 97318524493969) (lf 68725718605909) (lf 3178801)) (node (lf 87421443301511) (lf 16980091053) (lf 55531981545509) (lf 116557896908816)) (node (lf 10805829785) (lf 1925327) (lf 7449927727) (lf 11275165736))) (node (node (lf 4764917767) (lf 1053944579064430754) (lf 1744981) (lf 3227907)) (node (lf 1543675923) (lf 1482805) (lf 123709890928845) (lf 3162443)) (node (lf 6789122479188201341064) (lf 1613893) (lf 60480052314150) (lf 123155503644696)) (node (lf 1466531) (lf 14832738501) (lf 1007667) (lf 14228676692))) (node (node (lf 9740061023700435124228) (lf 8707709976289488437388) (lf 9003002017000365523092) (lf 3293461)) (node (lf 46732801122309) (lf 409622) (lf 6510338127) (lf 3277149)) (node (lf 10403094669) (lf 56630687948871) (lf 876643) (lf 15436333158)) (node (lf 125905692598437) (lf 14027448519) (lf 1728691) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 16174948559) (lf 68727731888189)) (node (lf 13758505101) (lf 62125695688721) (lf 8255168603) (lf 3326245)) (node (lf 7822230218758660702340) (lf 8389107771) (lf 53332488618016) (lf 3309935)) (node (lf 122606218043535) (lf 745549) (lf 139104396091597) (lf 16107044899))) (node (node (lf 13221568645) (lf 876589) (lf 5839167571) (lf 8188182622)) (node (lf 2951695233922430500872) (lf 132503030800529) (lf 68725718556749) (lf 3195197)) (node (lf 118208171532423) (lf 491552) (lf 55531914428452) (lf 126453501706256)) (node (lf 123705863954585) (lf 1679437) (lf 1080995317913600174) (lf 12080144436))) (node (node (lf 11208302727) (lf 4094009381) (lf 50583239802948) (lf 3318163)) (node (lf 3422740499) (lf 32988906012692) (lf 15101305037) (lf 3293515)) (node (lf 828750302635278472) (lf 11953868503918561476612) (lf 15504023721) (lf 15771828248)) (node (lf 55528357437477) (lf 15906480269) (lf 67076786634802) (lf 15033983072))) (node (node (lf 9731907719) (lf 3154436111) (lf 51682885648454) (lf 3277079)) (node (lf 10268876947) (lf 12416614568) (lf 123710025195735) (lf 3211615)) (node (lf 14832378005) (lf 12027736546106338197510) (lf 1925347) (lf 16912728188)) (node (lf 125905692565637) (lf 13893165199) (lf 16980549813) (lf 126458065109076))))) (node (node (node (node (node (lf 548869) (lf 123159664394326) (lf 548869) (lf 548869)) (lf 3154452519) (lf 62128917192783) (lf 2056315)) (node (lf 92918464454789) (lf 16040468655) (lf 1108007568553951430) (lf 3277083)) (node (lf 117110136283283) (lf 12819341499) (lf 122610245099679) (lf 3162467)) (node (lf 846764701211852940) (lf 14430036103) (lf 62129722662957) (lf 1597603))) (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 26391030841380) (lf 15101206733) (lf 563017030879117372)) (node (lf 87420906365063) (lf 7583703085) (lf 14967070931) (lf 3326247)) (node (lf 47830433718279) (lf 68723570810925) (lf 1153045214564843680) (lf 83572547584016)) (node (lf 8191210140627843072142) (lf 876635) (lf 1957999) (lf 11274838056))) (node (node (lf 13221798021) (lf 1417379) (lf 102157552558725185994768402) (lf 141304224686305)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 12839492374438441812044) (lf 3260741)) (node (lf 13745439023113) (lf 581699) (lf 1892455) (lf 10939990040)) (node (lf 123705863905425) (lf 7315497029) (lf 62129789829200) (lf 125356405981236))) (node (node (lf 1122313) (lf 15906250925) (lf 121510330785941) (lf 3227913)) (node (lf 1220629) (lf 9002857885867424759972) (lf 16980353229) (lf 3293521)) (node (lf 12550660251) (lf 15369674949) (lf 16175112361) (lf 12080889908)) (node (lf 55528894341157) (lf 7449747535) (lf 2056439) (lf 876611)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912548903) (lf 53331750395921) (lf 1007707)) (node (lf 92919001391241) (lf 8781505959783715618958) (lf 1108007568553853078) (lf 3244321)) (node (lf 99516071190661) (lf 12819325107) (lf 1843297) (lf 3178861)) (node (lf 990895282853150860) (lf 127008023044231) (lf 68726792429645) (lf 14362632278))) (node (node (node (lf 2483134469) (lf 131956831289446) (lf 2483134469) (lf 2483134469)) (lf 11879653541) (lf 123709085556881) (lf 139104127525053)) (node (lf 96217938911367) (lf 62125695639569) (lf 1810525) (lf 3260715)) (node (lf 10256777027746147745798) (lf 12685058221) (lf 1876069) (lf 98965710602256)) (node (lf 6509830169) (lf 1794253) (lf 7584211023) (lf 123156577386536))) (node (node (lf 4764803079) (lf 1532079) (lf 14698602707) (lf 3162371)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 139103053766869) (lf 3227975)) (node (lf 17593863946248) (lf 1630403) (lf 60480052543558) (lf 13087473688)) (node (lf 811043) (lf 3984911095072614285324) (lf 9445818464107209818288) (lf 131953475846196))) (node (node (lf 22541666164741) (lf 12684992653) (lf 990909030104334484) (lf 3178773)) (node (lf 29138736029701) (lf 9002857885867424645268) (lf 6510338139) (lf 3277139)) (node (lf 981886983952621714) (lf 125908377182341) (lf 1925227) (lf 14362591318)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 2056403) (lf 16107044931)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 12396716465226540220432) (lf 16846119099)) (node (lf 6198790635083801870468) (lf 62125695688745) (lf 6241869907) (lf 3178789)) (node (lf 14295408773) (lf 9224227824150620029082) (lf 53332622934096) (lf 3211631)) (node (lf 105014032031887) (lf 114362498449544) (lf 110016824881924623630434348) (lf 15436374118))) (node (node (node (lf 9463472261) (lf 16912449643) (lf 9463472261) (lf 9463472261)) (lf 12416524425) (lf 16174948497) (lf 9445872513899808129212)) (node (lf 1187857) (lf 132503030849681) (lf 53332555767885) (lf 3211569)) (node (lf 118208171548823) (lf 12819316910) (lf 59930162274341) (lf 117657408552976)) (node (lf 10805829777) (lf 1794243) (lf 110620845065368920025317422) (lf 15771959336))) (node (node (lf 4765048839) (lf 3288703013) (lf 51132995624981) (lf 3252619)) (node (lf 3422724115) (lf 29140480991253) (lf 139103322218709) (lf 3195211)) (node (lf 720660063086346376) (lf 55531042086981) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 1859747) (lf 15906480325) (lf 811091) (lf 14362001475))) (node (node (lf 9740061028098481635332) (lf 1433647) (lf 1098999269653250196) (lf 3326229)) (node (lf 10182836929063844724740) (lf 3355754518) (lf 6376087639) (lf 3293533)) (node (lf 12684845197) (lf 56630151012359) (lf 1007723) (lf 1294443)) (node (lf 99517145063557) (lf 14966989007) (lf 9224480056518695862450) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 14027448465) (lf 68726792364093)) (node (lf 11610988677) (lf 3288703017) (lf 4501428942933745877018) (lf 3162407)) (node (lf 1237015) (lf 68723570860085) (lf 1153045214564942032) (lf 3342703)) (node (lf 7010483411371519295630) (lf 647235) (lf 139104127590605) (lf 16107462768))) (node (node (lf 11074117765) (lf 483375) (lf 6107603027) (lf 999534)) (node (lf 2951695242168969052168) (lf 1080961229026328744) (lf 12839366271999406669900) (lf 3350935)) (node (lf 711652314142883974) (lf 393248) (lf 486444291670442020) (lf 15771762704)) (node (lf 123705863954577) (lf 5436448837) (lf 1974385) (lf 13087703092))) (node (node (lf 13355786375) (lf 7315234853) (lf 50583239802900) (lf 3326211)) (node (lf 10134659219) (lf 29140413874196) (lf 16980386013) (lf 3342667)) (node (lf 828750302635262088) (lf 11953940561512599404548) (lf 1974503) (lf 131951596797976)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 2023669) (lf 15301640259))) (node (node (lf 92919001325703) (lf 7449468967) (lf 51682885648406) (lf 3293463)) (node (lf 99516071190675) (lf 12416516248) (lf 123710025195679) (lf 3244383)) (node (lf 14832607393) (lf 14430101703) (lf 2056427) (lf 11275624488)) (node (lf 125906229436549) (lf 16040845519) (lf 16443547861) (lf 14227955796))))) (node (node (node (node (node (lf 155655) (lf 125358687682646) (lf 155655) (lf 155655)) (lf 25841275035655) (lf 53331750412305) (lf 1024123)) (node (lf 9731907717) (lf 12819226791) (lf 999917328870719638) (lf 3326235)) (node (lf 10268876933) (lf 12685107379) (lf 122609976598687) (lf 3228003)) (node (lf 990879889287708812) (lf 127008023109831) (lf 68727060930637) (lf 14227767331))) (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 22542538801160) (lf 16174948557) (lf 68726725247036)) (node (lf 113809185431687) (lf 62125695672337) (lf 14967070875) (lf 3162411)) (node (lf 5838675991) (lf 11658900734477227950124) (lf 1153045214430625952) (lf 10604380176)) (node (lf 1318945) (lf 12175328519692063703106) (lf 7584211047) (lf 13087604776))) (node (node (lf 7231862348606289805445) (lf 1532077) (lf 14430150867) (lf 17249042672)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 123709890978005) (lf 3293509)) (node (lf 18143619768329) (lf 680003) (lf 61029808365639) (lf 92369177608216)) (node (lf 303139) (lf 5167947789) (lf 62129789829168) (lf 126455917625396))) (node (node (lf 13745036271623) (lf 12684992677) (lf 117112149942421) (lf 3293449)) (node (lf 29138736029715) (lf 9002857885867424759956) (lf 9298167940976811344076) (lf 3342673)) (node (lf 14698143899) (lf 14295801989) (lf 1876137) (lf 1294403)) (node (lf 55528357404677) (lf 6375989319) (lf 2023635) (lf 1925187)))) (node (node (node (node (lf 1106053) (lf 131955757547606) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 62127843418129) (lf 1007675)) (node (lf 10268844169) (lf 1450033) (lf 9076798001593970114710) (lf 3277089)) (node (lf 117108257235077) (lf 12819325083) (lf 53332690051153) (lf 3195245)) (node (lf 122606352326807) (lf 14027382981) (lf 68726792429613) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 138553901154406) (lf 2483200005) (lf 2483200005)) (lf 11342749833) (lf 132505178579089) (lf 9445872513900345131228)) (node (lf 113810124955783) (lf 7583703057) (lf 53332555817045) (lf 3309867)) (node (lf 87421443301523) (lf 139100905971885) (lf 59930162520133) (lf 9664225296)) (node (lf 6509830161) (lf 1695939) (lf 7584210991) (lf 125355600674856))) (node (node (lf 2617368583) (lf 1925295) (lf 14430134419) (lf 3187075)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 14832853205) (lf 3293511)) (node (lf 17593863929864) (lf 1728707) (lf 60480052543526) (lf 116558433779736)) (node (lf 1351843) (lf 14832771277) (lf 1007715) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 15906349229) (lf 1098999269653364884) (lf 3227925)) (node (lf 46730922074117) (lf 3422871575) (lf 53332690001999) (lf 3342675)) (node (lf 10805797013) (lf 8412670172895966150788) (lf 893035) (lf 15033679968)) (node (lf 88255274414894044026257412) (lf 7449731087) (lf 2056371) (lf 16107724912)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 12396716473473078771728) (lf 2072701)) (node (lf 9731940485) (lf 3288719377) (lf 8255152219) (lf 3227941)) (node (lf 14295670933) (lf 1548349) (lf 53332622934048) (lf 3244399)) (node (lf 122608365592731) (lf 647245) (lf 110016824868412175078228012) (lf 1335403))) (node (node (node (lf 10000343173) (lf 16913358972) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 132506252353681) (lf 9335178535360133824700)) (node (lf 44533509398537) (lf 97318390276241) (lf 68725987057749) (lf 3309873)) (node (lf 118207768879239) (lf 4094042145) (lf 59380406698052) (lf 123154966773776)) (node (lf 15100813471) (lf 1925339) (lf 132507192058063) (lf 131952670539816))) (node (node (lf 9597689991) (lf 4094042157) (lf 46734814781461) (lf 3260675)) (node (lf 5570207763) (lf 33538661720085) (lf 15101305045) (lf 3244363)) (node (lf 828750302635278484) (lf 46734412128261) (lf 16175128805) (lf 126454038577176)) (node (lf 1351717) (lf 13758931085) (lf 811059) (lf 14362894422))) (node (node (lf 84122371432583) (lf 3288719399) (lf 1761367) (lf 3211543)) (node (lf 10182981044251920580612) (lf 311318) (lf 6376054863) (lf 3342685)) (node (lf 14832328845) (lf 56630687883271) (lf 1941739) (lf 1925278)) (node (lf 125906229469349) (lf 14966972615) (lf 16980549861) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 132506252353743) (lf 68727664902236)) (node (lf 13758472325) (lf 26941055115281) (lf 14967087323) (lf 3211559)) (node (lf 1677910035) (lf 4094074925) (lf 1013431976714698912) (lf 3252619)) (node (lf 8191075032088930599054) (lf 745551) (lf 139104127590573) (lf 16912449571))) (node (node (lf 13221601413) (lf 876591) (lf 5704933395) (lf 999518)) (node (lf 2951695242168969035784) (lf 1080961229026328720) (lf 12839492374438441861204) (lf 3178821)) (node (lf 963857191810515078) (lf 4026925088) (lf 59380406452260) (lf 131951059927056)) (node (lf 10805780625) (lf 6241787981) (lf 62129856946257) (lf 116560312827956))) (node (node (lf 11208417415) (lf 7315365933) (lf 46734747664404) (lf 3350935)) (node (lf 10403094675) (lf 32988905898004) (lf 139103053717709) (lf 3178833)) (node (lf 155035032051730) (lf 14295867589) (lf 16175128745) (lf 138548666662936)) (node (lf 55528894308389) (lf 1695823) (lf 2056437) (lf 15302418532))) (node (node (lf 10268778631) (lf 11879702695) (lf 47834259308566) (lf 3326231)) (node (lf 117108257235091) (lf 4094124083) (lf 123710025162959) (lf 3293535)) (node (lf 12684796045) (lf 15503843527) (lf 1941613) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 14966972559) (lf 16443547829) (lf 15772319828))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ee1b984ef08f5 0xbb241ec4e30c6d 0x18fa171c2e30bc6 0x10ec23e42ed8c0e) (w 0x187c2e8845a907f 0x210e2e8863e9083 0x140c0d280610801 0x934140828502da)) (q (w 0x211e1eb80a0908b 0x18d631c85df0c69 0x52231cc0f105b5 0x814178484981e2) (w 0x1a5435581ed0486 0x1934329864f0caa 0x49c0a4484b801a 0x213e2d3863c909b))) (q (q (w 0x61c0c6830902d9 0x214e2e982f290a3 0x176423e48558c7e 0x11d42f0846c90af) (w 0x11d62f6846e88db 0x8242cc2c305e5 0x123242dc12f0266 0xdf4243c4870bce)) (q (w 0xd9c238448d89fe 0x190a42fc11910bb 0x16643fc46438b9e 0x18ba430c8011006) (w 0x44423748638bca 0x190e321854c90cb 0x18a433c7230da9 0xe0c2454869870a)))) (q (q (q (w 0x21b6303863a90d7 0x18ea437c5010911 0x21ce23d88718ba2 0x117a43ac35f08d5) (w 0x181c31e48778876 0x2196300886490f3 0x18a43dc385090d 0x1c8c340487d8432)) (q (w 0x21fe2f482e68d03 0xb72440c6770259 0x9ec17848838586 0x22161af846c84f7) (w 0x149a443c1b3033d 0x166431a48898862 0x196e32d867c9117 0x19f62fd85f90f7d))) (q (q (w 0xe9c35787010db5 0xb3c173488d8486 0xfac1f78872911f 0xfbe1c2802087d7) (w 0x1ac6121865f0d61 0x11ba439c5e10915 0x175c29d4891888e 0xcc42fd86329127)) (q (w 0x225e0d98762912b 0x22663d582f90f81 0x19e244dc1b302a9 0x42c3df46798e3e) (w 0x169c320489d8212 0x22862fc846e913f 0x197c33f48a389c6 0x22962f086328cff))))) (q (q (q (q (w 0x1394453c59b0c69 0x22ae1c2848a9153 0x1dba1f7c34d07dd 0x18d2456c1c10366) (w 0x13ec43d48af8afe 0x22ce0e081549163 0x18fa45ac501090d 0x174c31f48b78c1a)) (q (w 0x22ee30884aa9173 0x147245ec5010ec5 0x176422f48bf89b2 0x1abe35782429183) (w 0x12aa461c4dd1129 0x19020b4c45102d2 0x210c23e48c58b4a 0x1d843b48020918f))) (q (q (w 0x4d409b81310ed3 0x1f5c42d876c9193 0x221242dc8c90f1a 0x23c0aa48cb89c2) (w 0x233e3038622919b 0x15fc468c6070c41 0x2356274863e91a7 0x142246bc10702b9)) (q (w 0x6741fb88d9894e 0x13c423d48db834a 0xe9c433871491bb 0x194a470c5b511bf) (w 0x3435588e38e3e 0x3447186d691cb 0xcc11348e3874e 0x23a616182d891cf)))) (q (q (q (w 0x14e2475c71f0dad 0x134425548ed8b9e 0x23c60b384aa91df 0xbc2477c16711dd) (w 0xb0c17848f38bae 0xcac199825291eb 0x23de0ef853a8657 0x6940cf830f0669)) (q (w 0x197632f865c861f 0x14da32fc2cf01c5 0x223a47cc45b0baa 0x77c112488f8202) (w 0x23f6303861e91f7 0x14fa47fc6110be9 0xc8416d490183be 0x241607889038586))) (q (q (w 0x1882483c2ab0679 0x170431049098b12 0x24360d6833c9217 0x194e32a86530019) (w 0x195616e85d908b9 0x1db2487c1ad120d 0x47417b491189e2 0x245619086229227)) (q (w 0x220a48bc3c50c3d 0x2394121491981e2 0x246e2e982da91cb 0x247648a832101e2) (w 0x1aac121491f8f46 0x11742e8861e8d57 0x248e2e785369243 0x94a36bc6d7074d)))))) (q (q (q (q (q (w 0x188a492c32d0652 0x24a622d89278ba2 0x2254495c5ef05d5 0x23ee15588fa925b) (w 0xbc2497c0f105b9 0x193400649319172 0x48c0a6464d8c9e 0x24ce16182f48c9f)) (q (w 0x11fa2e1c5c30a31 0x3b40a749358bb2 0x24e60b18188926f 0x189249dc5d30c45) (w 0xb0417446258c0e 0x24fe04180c6927b 0x11ba4a0c1b30ef5 0x59c0c4494389c6))) (q (q (w 0x251e09a877a928b 0x12224a4c0df033d 0xc94310494b888e 0x219c37d494d8b12) (w 0x25c49f4867874e 0x253e049815c927f 0x147a4a8c2a9067d 0xd4c23649538a02)) (q (w 0x255e1f9851e92ab 0x14e24acc44708e1 0x257616e895b8bae 0xb924afc4850f81) (w 0x99431885ef04c2 0x258605480cc84cb 0x15aa4b1c5a70c75 0x12124b2c3950862)))) (q (q (q (w 0x187a4b3c44d09f6 0x25ae29b89698b9e 0x2232360c7230d81 0x15324b6c5b10b66) (w 0x169c2e3496f8b4e 0x25ce2e7854c92e3 0x150a4bac4250a4d 0x13fc29242e185c2)) (q (w 0x136c2934977883e 0x235e04588d692f3 0x55a4bdc5810c41 0xb8a01bc15b006e) (w 0x59418a497d8212 0x25fe1a98394862b 0x20da4c0c43b08b9 0x169c3fd49838c62))) (q (q (w 0x44423849859002 0x26263018554930f 0x262e3008447130d 0x121a32ec65d0019) (w 0x294066498d89f6 0x17fc0fe82e8931f 0x264e294854e9323 0x46008800f027d)) (q (w 0x154209fc03d0319 0x98415e49958a52 0x265e055840084c3 0x14824ccc4d508dd) (w 0xec238499b89d2 0xe9c47586c2933b 0x17ac2a148eb86ba 0x9a4100499f8c5e))))) (q (q (q (q (w 0xfc423403d807a 0xf60e7803c84d3 0xdba2dcc5790b71 0x15e42dd436f8696) (w 0x16862bb85a08b77 0x8022d1c5770b45 0x73c0ff4201839e 0x165e2b7859683ff)) (q (w 0x164a2cac56f0b29 0x15bc2c845938ade 0x8560e482148b23 0xd72222c3470889) (w 0xd141bc435d8686 0xdee1a2837a86f3 0xd6a0f5c1c703d5 0x15c42da435b8686))) (q (q (w 0x14ae2b9852a8b6b 0x7ba0f6c1c703d9 0x6fc49f41ef838e 0x24fe3008986908f) (w 0x9924c3c5f7133d 0x13dc1f54265865e 0xfae2b8896c865f 0x212a422c2831089)) (q (w 0x1964006484b838e 0x1946328800c8cb3 0x90a006c6570019 0x1aa412146578d4e) (w 0x90e35682428d4f 0xe9a354c6d3074d 0x1b641d346ad8daa 0x1b5636d83a68da7)))) (q (q (q (w 0x11121d3c6dd074d 0x1bb422246d98dd6 0x1b7637784448db7 0x14aa222c6e90889) (w 0x1c2c29546e98e0e 0x1bb6384852a8dd7 0x1a72295c7050a55 0x1c8437c469d8e42)) (q (w 0x195e39086568ddf 0x1112354c7210d51 0x1c8429544458e42 0x1aee39186ba8a57) (w 0x194237cc7230e1d 0x1c8c35346518e46 0x1ab639186ac8d4f 0x19ba332c71f0cc9))) (q (q (w 0x1c7c34b466f8e3e 0x1a8638f86a08d2f 0x1b32361c71f0d85 0x1c7c36c46cd8e3e) (w 0x1ba638f86e88db3 0x32362c7190d89 0x1c64121400d8e32 0x1b4e38c86d28487)) (q (w 0x19ca333c7010ccd 0x1c0434846738e02 0x1b1e38086c68d23 0x1b92367c7010d9d) (w 0x1c0437a46e58e02 0x1bfe38086fe8deb 0x1b5232cc7010cb1 0x1af434d46d58e02))))))) (q (q (q (q (q (q (w 0x1a1e35e86868d37 0x19a2352c6bd0d49 0x1af433a46698d7a 0x1a4e35e86928ceb) (w 0x8235ec7eb0041 0xd3c01043af875e 0xd2e1a58020869f 0x82380c7e90041)) (q (w 0xd3401043418682 0xd461a88020869b 0x821d5c3ab0041 0x1e9c01043b5876a) (w 0x1c1e3ef80208e0b 0x82384c7d30041 0x1fbc010470b8fe6 0x1c663eb80208e1f))) (q (q (w 0x8238fc7e30041 0x1f6c01047218e9a 0x1d363de80208e47 0xee2010c7310041) (w 0x1e141dc401f803e 0x5600a83b88e63 0x1cc200dc01b0771 0x1e6435e43b98f32)) (q (w 0x1c063cb87008d7b 0xd421a0c7830681 0x734375435183aa 0x1bb60e686ec8dd7) (w 0x1ba2295c1cd0a55 0x1df438246e9839a 0x1c1e3c987068e0b 0x1c2a384c7890e11)))) (q (q (q (w 0x1e74387470b8f42 0x1c663c687188e1f 0x1c8238fc7950e3d 0x1e3c39147218e8a) (w 0x1cc63bf874c8e47 0x992010c7290041 0x5c42242658bf6 0x1d360ef895c8e53)) (q (w 0x189c3c2c57f0a85 0x11c425685f10f33 0xb623d3c5fd08da 0xd3a3dec1df1126) (w 0x11bc236844b06ce 0x23923e9c5f909aa 0xb623ebc2c7058a 0x9bc31947db92b6))) (q (q (w 0xb0c16d426f8b42 0x1f342d387c68fbf 0x1fa6157833c8fc7 0x1472137c26f0c5d) (w 0x112c1a547eb883e 0x1fce0ef82d88fdf 0x1fca422c35308e5 0x18f2449c97b0ba6)) (q (w 0x17ac30285550b4a 0x257602082e492b7 0x6324b6c6bf06b5 0x25a429c499f807a) (w 0x10fc21e88e292d3 0x268e13585a09343 0x188a4d2c8c105b5 0x83c47249a79236))))) (q (q (q (q (w 0x47c32949a98412 0x26b61c185549357 0xe9a4d7c4ed116d 0x1c224d8c4050816) (w 0x3640b049b38202 0x26d62c185c481b3 0x264a4dbc5ed0915 0xb2447249b9841a)) (q (w 0x195c35c832691cb 0x15bc2b885c69377 0x7240e38224937b 0x141422688ee937f) (w 0x4e407148ef8c22 0x58c16789c1889e 0x50c17949c38202 0x1b543888596938b))) (q (q (w 0x3a4091865c938f 0x27260a7814d01de 0x272e08f80e90291 0x272403680690cb9) (w 0x24ac31b49c99396 0x273616582f29257 0x39422f49cf823e 0x274e257845a93a3)) (q (w 0x275625784ed0a2d 0xbca4ebc3d90b41 0x3433849d98bb2 0x276e08b846e8ce3) (w 0x277622385fb09c6 0x14dc29c81e106b5 0x122430288d493bf 0x278e106855093c3)))) (q (q (q (w 0x41608281190681 0x13a44f2c11d10a9 0x21d24f3c4850916 0x14a44b749e989be) (w 0x27b604b80ce93d7 0x22324f7c5d305e1 0x14542d6860f096a 0x27c64d786410c7e)) (q (w 0x33a4f9c20b05e9 0x263a4fac097010e 0x12b422e498f80f6 0x146a4fcc63713ef) (w 0x14e43c849fb8816 0x26aa4fec1c7039a 0x4ec43d49ab8246 0x280625b88fc93ff))) (q (q (w 0x1fc4501c5810a6d 0x28161a183490fba 0x20d2503c4b70a35 0x28262b785750c42) (w 0x2802505c60712f5 0x12dc4b44a018b02 0x18044ed4a0d8b02 0x15d430f4a0f888e)) (q (w 0x22ae09d88aa9423 0x121a509c2c90bb5 0x182c3114a158a0e 0x217e300885e942f) (w 0xb8a50cc58111f9 0x75c0728a1b85fa 0x287e13c863c943b 0x28861a3834308b5)))))) (q (q (q (q (q (w 0x89c0e480510c99 0x3bc0748535029a 0x105422e845b00de 0x1c4435486e5087a) (w 0xf041f185950e1a 0x15bc510851b0a2e 0x18f2511c259035a 0x1b9a512c5750ae2)) (q (w 0xaa420a4a279392 0x1441134a27944e 0x289a514c069029a 0x23e41aa89fd1442) (w 0x146c28b83e31446 0x1652511c90f035a 0xf04513c6a90e1a 0x289a515c56f04b2))) (q (q (w 0x28b612c8a278ade 0x28be13b89ef143d 0x173c29485b50c75 0x28ce018853e9463) (w 0x105436fc6a90dbd 0x1ab41a489de946b 0x28de20a86e10d82 0x28e630183830909)) (q (w 0xbc251dc2590b29 0x195c10e8a3d8592 0xd0c1a4870d0a76 0x15bc51385950f02) (w 0xd6c32e86c8947f 0x238a364c3430062 0x14fc2b9834903c2 0x28fc4fe86c90a6e)))) (q (q (q (w 0x53427680d30246 0xa7c149840d029e 0x15cc4ef429380de 0x1b0437c8a3b146e) (w 0xbc214fc4150dc2 0x14dc29f85d7043a 0xa7c1de83c10d83 0xa4e1f184ed0526)) (q (w 0x1be60a6822105e9 0x146c511890f0525 0x14e2149c1ad0a2e 0x16d431e48e38ae6) (w 0x288e2eb855093fb 0x284251bc27705ed 0x1e6c4464a118ade 0x18f42d285cd0fda))) (q (q (w 0x185c147831b0c92 0x163412b8607143e 0x233c276861f0afe 0x2844487850d0c0e) (w 0x1e6e28d83e30806 0x23e251dc2570c4d 0x285a520c58d06aa 0xef44b54a438636)) (q (w 0x19c407c496b8b1a 0xa4c0d6879a81f3 0x19c60d685168527 0x14c2a842938526) (w 0x9e413b8992948b 0x1b4077814e948f 0x292e29485389493 0x117423183551341))))) (q (q (q (q (w 0xfb42a64a4d9442 0x1445224a4f87ce 0x784018853a948b 0x294e294853694a3) (w 0x14fa519c1e11465 0x130a52ac3c30792 0x1b4c32986f301d2 0x35c22244c38dae)) (q (w 0x286a52bc455092a 0x116429b4a598662 0xf2451649df93be 0x1ab438a89fc94b7) (w 0x14e452585cf0ae6 0xbf449e4a5d94aa 0x8740a782f101ca 0x296c52e81d70446))) (q (q (w 0x86c0a0849309e6 0xa440d68293121e 0x15c431d493d8bf6 0xc5c19d4a5f8aea) (w 0x53c0728a1b14c3 0x86c0a081d70446 0x26bc52d4a63835a 0x14e42e7863e94cb)) (q (w 0xf943204a6594ca 0x14645318a6514cf 0xa4c487893d14c7 0x14a44ef493d835a) (w 0x1b0c307863d0b6a 0x1ab436b888d0e2a 0x200c300889093bf 0x53c07289df096a)))) (q (q (q (w 0x13cc52d8a5d0446 0xa440d684ad0926 0x1e7e3cf8835053a 0x298a52dc60f0c7d) (w 0xa4c487893d0f3e 0x28fc29b479f835a 0xd0c1a483990746 0xa4414e879f073a)) (q (w 0xf2429b479f921e 0x24b62fd892c927b 0x291251fc6011005 0x15fc3174a658a52) (w 0x14641f2863a94d3 0x15bc4714a6b89e6 0x163c12b862091c7 0x34c09180f894db))) (q (q (w 0x88c0f0814d029e 0x297430e833a94df 0xb4c0d68a6b14de 0x181c50f84b1096e) (w 0x29c650787d094df 0x180422381171089 0x71c0e687870a76 0x186429885da838f)) (q (w 0x14c64918620839b 0x29b2022c0450695 0x29ba3c3c58f11da 0x1e7c25b8a71038e) (w 0x71e4878293095a 0x71c25b8a0f0ff1 0x11542ed4293895a 0x884106814f0dda)))))))) (q (q (q (q (q (q (q (w 0xb2419d82f10602 0x88614e82910d5e 0x88222ac0690c9d 0x29244e584550cb2) (w 0x1e4441089dd0ff2 0xa4c0d688270fba 0x252c3fc4221838e 0x193e01782268527)) (q (w 0x1b440f814f041a 0x47c14986590c06 0x11543ee8791023a 0xb2c03686588527) (w 0x1abc14986f9029a 0x11543ee87911042 0xc6c4ee88268527 0x6b43fc82930676))) (q (q (w 0x28a2149c29d0522 0x1aac32c869703de 0x8344fe46f98d5e 0xb2419d82f10602) (w 0x272c4e486f90e3a 0x13a41f182931492 0xa4414e85170a36 0x1e4441082d3035a)) (q (w 0x6c38342938fba 0x28ea37cc015003e 0x884149479184b2 0x8aa0e3c90f038e) (w 0x21aa110c1e100da 0x71c19e4293888e 0x1e7e2fd8a3e838f 0x8aa476c0e50291)))) (q (q (q (w 0x71a491c14f143a 0x267c50d41c7835a 0x1160e78044933f 0x248a4e4c4e9090d) (w 0x1b8a491c21b0282 0x293420a80e90ca6 0x272e510806900de 0x272c4918317119d)) (q (w 0xf8c5248a411422 0xef41e088f893bb 0xcfc35d832691f3 0x1054120823b0dc2) (w 0xcfa11dc06f1396 0xb4c11d8923062e 0xf8c4ee88f91492 0x243c4df851b0a2e))) (q (q (w 0x9061b889c88477 0x13cc31f46bb823a 0x15bc2b985369247 0x2726307863c937f) (w 0x108c2db83870801 0x1c1a211c5070156 0x7c1a645b78276 0xef41e088409397)) (q (w 0x1b5438885929083 0x27f638e85b493bb 0xcea50ec6cd0dad 0xa743574a298636) (w 0x28a419e8a3b8522 0x12e42588a6b0daa 0x277c0a74a3f8c0e 0xa445168a5d0446))))) (q (q (q (q (w 0x45c52c49df853a 0x296652a81d7145b 0x298c24984f313bd 0x29644efc33d147e) (w 0x86c0a08a3f1022 0x28fe40587d50f16 0x201c28b879b0679 0xef4360479b838e)) (q (w 0xcf41548a2b053e 0x146c1f184ed0f36 0x243c2298a3f0a2e 0xa7e0e388070faa) (w 0x1f543c584b513bd 0xf8c51a46c19016 0x145c28d88f90552 0x1fd44ea86c10476))) (q (q (w 0x202c3ea890f053e 0x1c620e3c1c7100e 0x203400f80150036 0x71e0d681c68477) (w 0x18da14fc43d08b5 0xfa42a846c18c26 0x1e2e10685291372 0xde23cdc4471471)) (q (w 0xdc424349df8da2 0xf8c28b4a2b823a 0x28fe08b84709473 0x296627984ed0da9) (w 0x297627984ed0dad 0x146a4e9c43d13a5 0x73c1724a63881a 0xe144e54a6d83a6)))) (q (q (q (w 0x6c38749cb86fa 0x217a537c833003e 0x182430f4a71888e 0x29d61c1848694e7) (w 0x29de1be85070909 0xd340e988ff0771 0xcc417548ff86a2 0x25764ae82e694f3)) (q (w 0xde253dc0590729 0x29f62798a5d0d9a 0x32a53fc44f069d 0x312540c2b50152) (w 0x179c2374a83814a 0x2a1608b82ea8bcf 0x1f42523ca470679 0x12642ed4a879442))) (q (q (w 0x293e52785189513 0x1c42545c05506f1 0x1c462c9835d0d8e 0xbc251cca390a35) (w 0x84c17a4a8d8422 0x1aac32c89ab151f 0xf842a64a918d5e 0x293e5278a9387ca)) (q (w 0xdd61ba82130aa1 0x192254ac25d03d5 0x3bc2314a978a1a 0xc843104a9986b2) (w 0x2a7608482e69537 0x140c54fc4190a49 0x2a8e2d385c49543 0x31a552c5a710d9)))))) (q (q (q (q (q (w 0x19143174aa78302 0x2aae26a846c9553 0x14c2556c5990c5d 0x12b42904aaf8b02) (w 0x2ace09a886e9563 0x14da557c321155d 0x10442e54ab58afe 0x2ae603f834e956f)) (q (w 0x27fa55dc13302b5 0x1640ae4abd89d2 0x1afc1ae4abf82ae 0x183c4464ac18c9a) (w 0x190431f83e90b5e 0x41c3824ac388f6 0x111c2454ac581f6 0x2b260808704958f))) (q (q (w 0x18ea565c12708f9 0xcbc1f84acd8b5a 0xfc62bf85c4865f 0x11aa567c44708d5) (w 0x135431a4ad186ca 0x2646089899095a7 0x61a564c1131591 0xcfa0c7c18f0326)) (q (w 0x239256ac3230f22 0xbdc17989cf0422 0x106453d848c91cb 0x131c23484d30036) (w 0x126422e4ad7870a 0x49c23f44998926 0x2b6e1a3834515b3 0xd0c1a380f108bd)))) (q (q (q (w 0x2b7e30387f095bb 0x224a570c1670ecd 0x181c2ed48938642 0x2b9609a876695c7) (w 0x10e235804308dd 0x112573c4b71441 0x2ba617182e7059e 0x18f2575c1ad0291)) (q (w 0x1f52485c3391216 0xd1c22f4aed91ba 0xd1c5714aef8686 0x1f42578c2c30692) (w 0x2bc43dd860115ce 0x2bd656d87d495e7 0x11b257bc4310a39 0xd0257cc11506ce))) (q (q (w 0x18da57dc0df022a 0x14dc3ee4afd94c2 0xd0c2bf859915ff 0x29843194b018692) (w 0xd241a185369607 0x2372583c581160b 0x1aaa584c347068a 0x216418c812d0cf2)) (q (w 0x2c00487e50f02 0x1f943c089ba9617 0xcf412b8a2f1616 0x284a586c1410676) (w 0xd241a38b0f8602 0xb0402282ea9623 0x176c300898b1386 0x181c3dd87d1113a))))) (q (q (q (q (w 0x28bc5868b0b15ce 0x1f540a08349068e 0x2c4419e8257062e 0x20c0aa4b0d8676) (w 0x58c1a08083820e 0x4d40d381af0e5e 0x1f543ec8767161a 0x255a586c7d91612)) (q (w 0x27c428495789fe 0x21463f38341002a 0x2c4e28f84250029 0x2c5609a8501091a) (w 0x2c5e27f84190a3d 0xd0458a810710a1 0x1d9a428cb170fce 0x109428f8b158a02))) (q (q (w 0x1f9c58b8851003e 0x2c6658287dc90a3 0x1d9a428c1c110a1 0xd1423f4b1b8376) (w 0x21dc3e84b1d868e 0x22c0aa80e5021e 0x2c6c58e811d0686 0x2b8458688510faa)) (q (w 0x21440b1834090a3 0x541a048518ece 0x12b45104b1b803e 0x2c7c26b87d0963f) (w 0x21465868851163f 0x552586c1630ecd 0x180c2454b218116 0xd241a188f69647)))) (q (q (q (w 0x17f41b28470964b 0x1e9e1b287a6964f 0x1f52594c09302b1 0xd1408e8ae508fe) (w 0x180c4354b2b868e 0xd241a289e290d7 0x20f62fc883c93c7 0x11c2596cad90fa9)) (q (w 0x17fc2238b2f86da 0x6dc58b8b129663 0x2b9c25687d90a02 0xd0459887d1150e) (w 0x1f543f3876702c6 0xd02589c74b15b6 0x37e58980df0226 0x1d9c0b18b2f0681))) (q (q (w 0x1f442fe844715f6 0x1f5406f87bb15ba 0x2b8a06fc74b15b6 0xd241a387bb0586) (w 0x2b6c53887d49627 0x1fc4428874b1626 0x2cc6218851e965f 0x12b43ec8501036e)) (q (w 0x2cbc3e88a8715ce 0x2c1c3f68adb0faa 0x1d9c57080df0fba 0x37e3f888510e96) (w 0x37e06f8b0d0681 0x25be301896f0fc1 0x2bd2597c5f91331 0x17e426a8043088e))))))) (q (q (q (q (q (q (w 0x7d417e4af58682 0xcc4599c2e705d6 0x17843a58add0f76 0xd0c1a389d10be6) (w 0x4744374b358fa2 0xb0416682f302da 0x3941988b330bd2 0x1eec3ea85fb08be)) (q (w 0xd0c1a38add15b6 0x2bd43a587d1166a 0x37c428874b15c2 0x26ea437cb0d0682) (w 0xcec5178b1104ae 0x2bd656e8ae1867a 0x6b430b87e50f02 0x2bec4514b0d8e96))) (q (q (w 0x1f4458487d5088e 0x37c43787d9161a 0x6cc3b340df90a2 0xd1c30285da90a3) (w 0xd40aa486f8692 0x55257dc107031a 0xfdc2454b0d823a 0x6e44664b338912)) (q (w 0x6e40468152966b 0x11bc1e98470966f 0x1f844f187a49673 0x2cee154833c93c7) (w 0x176a59ec4e905d9 0x1842444b3f8586 0x1fc0ad4061890a 0x2d0e1c484869683)))) (q (q (q (w 0x123a5a2c9ff0ecd 0x138c5434b478276 0x6dc2904b49895a 0x2d362568a869697) (w 0x2d125a7c4f105d9 0x11bc256851709d2 0x2cf43f84b45888e 0x2d142ee85f900c2)) (q (w 0x27a25a2c1ad088e 0x2d4622389e98bf2 0x1f943c08ae715e9 0x2bf257ac74b035a) (w 0x26ec58082c310de 0xcec5178b1104ae 0x185c3f28781067a 0x192432584e30bf2))) (q (q (w 0x1f443a581ad0a1a 0x2c2c4dd4af595ea 0xcec5178b1104ae 0x5043f28781067a) (w 0x17e408589429603 0x2c02588c4471617 0x3940aa4b018c2e 0x2c443e88b5388be)) (q (w 0x69c0d7872f00ee 0xd0c1a386491602 0x19263ea81370a1a 0x2c061a1834716a5) (w 0x2d4e1a48347167d 0x37c584864915e9 0x2bd658887f08c93 0xe2459c84a30035))))) (q (q (q (q (w 0x121c088860110ca 0xbb45a984e90f76 0x111c09b87e70c0e 0x1f417d486595ea) (w 0xcc40b88b0102ae 0xd0c22f80e501be 0x17dc57f4af5868e 0x18257fc3490686)) (q (w 0x18cc2f2860511aa 0x2bfe31a857f15fe 0x2bfc452c5ed1149 0x12b406f813715ea) (w 0x1f4457387f11442 0x219632480df10ca 0x2194510cb090fa9 0x2bd656d81c690cb))) (q (q (w 0x1eea57fc50713fd 0x17e42fd87d115ba 0x2d5457987f096ab 0x1f4408b8b4495e7) (w 0x1eec56d87d515ce 0x21943a580df15e2 0xe142474b458fe2 0x5b409d85ed0bca)) (q (w 0x235425480170c26 0x2d3444a44a98c0a 0x2d363e88add0f76 0x12a45a684e31605) (w 0x1d2c06f8af3035a 0x28845a2864910ca 0x19262fb8aac8953 0xd1c1a2899b08f5)))) (q (q (q (w 0x12a43ec81c109ba 0x1dc39480cc90cb 0x94c05080af0866 0x6341ed82710036) (w 0x3c3f387830c56 0x5940b381c109ba 0x266e15783388c57 0x2bf431b81b1062e)) (q (w 0xce2510c7d909ba 0x14ec10a82d7145e 0x17dc3ee8b2513d6 0x23d4437862b1442) (w 0x19d434980f50586 0x130437886f70d3a 0x1fb40728a870ece 0xd14432864510ee))) (q (q (w 0xd0c0058009000a 0x37c1d183990692 0x50430b84a90fb2 0x1fc0aa400588a6) (w 0x42c3b381330013 0x37c0e080050fa2 0x1d2a002c4a90fb2 0xd1c1a2800515b2)) (q (w 0x17e456e87d0800b 0x2c62005c6330f76 0x1e04570462b8b3a 0x13e442a46938fca) (w 0x1bc437786930286 0x2b74543845f0982 0xd0c1a3839d08a6 0x1821ccc3a30732)))))) (q (q (q (q (q (w 0xe643e8844712de 0xd241a286450fda 0xe663ea86170fb2 0xe762f285ed00c1) (w 0x148446181710015 0x1d2c1ce839909ba 0x12a43ec80050faa 0x12a43ec8b1501be)) (q (w 0x18aa005c0050faa 0x174580439d8afe 0x18dc2ee85e10916 0xc4c3e88137073a) (w 0x6c26e8b110612 0x140427f81c102da 0x21ec00b87e7094e 0x143ea800b026e))) (q (q (w 0x1625487d901be 0x1d9c005c50113fd 0x121a00bcadb0faa 0xc2609b8385167a) (w 0x39443b810b0fa1 0x1d2c18487d50686 0x4cc3b34309802e 0x70403f830902aa)) (q (w 0x143f880170e96 0x1606f84a90fb2 0xe5200bc4250a3d 0x21e206fc42506c2) (w 0x6dc3b343098b4e 0x191417687f08627 0x10c428f852709d2 0xe8e1b2846c873b)))) (q (q (q (w 0xc4c1ce44a98222 0xb3c22780e28c57 0x6a34ec13101fa 0x18aa377c48d1162) (w 0x6c58d462b963e 0x155c2b289e28f03 0x1e063f387808fcb 0x1bba432c1371685)) (q (w 0x1fc09b838501be 0x15642b389e281bf 0x22c62258b268ddf 0x2cb42238ad708d5) (w 0xd1c3f38345020a 0x25be281851e9187 0x10643a587670376 0x1f4c1af801b15b6))) (q (q (w 0x2c1c3f884d51556 0x1e0c22384490faa 0x28863ee87ed0fce 0x28844cc8b070fe1) (w 0x288630087dd0fda 0x1f8245dc4fb1175 0x6c27f879b13d6 0x2c1c3ea87f11176)) (q (w 0xd7c234846715b6 0x444082874b1186 0x1f9c1a286011442 0x1fb437787dd000a) (w 0x2bbc3e841058c56 0x552082c0e5020a 0xcc40c444679656 0x2c1c3f8831309ba))))) (q (q (q (q (w 0x1437787dd020a 0x552082c62b0fda 0xd1c4e8446980ca 0xe72315c7d10686) (w 0x1d2c54384ad0382 0x4143e887bb15ba 0x28401a8466873b 0x13ec27f87808143)) (q (w 0x147c274847b0faa 0xd1c1a280a10866 0x26c4cd872e8143 0x62413683170142) (w 0x2a1c25681c1030e 0x1eec0028add0e96 0x1fb4082862b0fa2 0xf5c050439d873a))) (q (q (w 0x11b40c481870666 0xe7426b80050216 0xe6408183408143 0x14044cc80430a42) (w 0x2b643ea8767088e 0xd142fc80a10e96 0xe7426b850d068e 0x61c13682688143)) (q (w 0x394219846d0312 0xc8459e82db0a3e 0xb0c00280a10fe2 0xe7426b81050f76) (w 0x21bc31b40a18626 0x41616187df062e 0x147a134c08b0729 0xc8c48443138382)))) (q (q (q (w 0x136c0db851e8733 0x119e0938858873b 0x1722315c4cb0955 0x113c435472f8556) (w 0x10bc04d80ce8ecf 0x2b9c0d686928f03 0x1f8656e80a10fb2 0x15a43d287e515e9)) (q (w 0x2bf23f2c0a10fb2 0x17f4302859909c6 0x6b43f087d115be 0x1eec05087d916a6) (w 0x2ad457e486f8fca 0x181c3f885f909c6 0xd241a1886f0fba 0x18140d687e10fa2))) (q (q (w 0x1eec05087d916a6 0x138c23547e18fca 0x1f4450787ba8fcb 0xd1c072845f020a) (w 0x2b6c3ea8b050afe 0x1fb41a18a0516aa 0x41637787dd0fc2 0x2d5456d88910fa9)) (q (w 0x1f843f686ef140a 0xcc4495486f820a 0x21bc3e88add0f76 0x2d54582857f020a) (w 0xd2429d81d7140a 0x1f743f087ed0686 0x1bbc5028b490dde 0x278a082c7e10fda))))))))) (q (q (q (q (q (q (q (q (w 0x1f623f0c5690aba 0xe52437c0a11612 0x4dc243807f07ea 0x4dc09883409187) (w 0x138c57887f09213 0x266657281549257 0xd024cdc1050e96 0x262c4cd803b00fe)) (q (w 0x145c3ea81a70d3a 0x141a3834508f6 0x1d2c08880a10fb2 0x21ec1a0499b820a) (w 0x111c34e885f1212 0x13a4082874b000a 0xd1c1a28aed1336 0x24ac3dd80a10fb2))) (q (q (w 0x116c3e8469d895a 0xd0c1a384ad0d3a 0x414254874a8d3b 0x2b9c3ec485f8d3a) (w 0x1f843f640a18142 0x2843e8885f140a 0x2863f88b130fe2 0x266408288510e95)) (q (w 0x1f4422f80e50126 0xd1c59287a51622 0x284082874b0686 0x1a4a3f0c86f0faa) (w 0xcc40848189034e 0x1a74082874b000a 0x1f843dd80a10c2e 0x2860888890800b)))) (q (q (q (w 0x2b3a002c0050fb9 0x1bbc002410586ca 0x1a4e2268488800b 0x55a34ec0ff1161) (w 0x15fc2e546ef8382 0x127c285474b8c6e 0x13542fc846a8fc3 0x21461d6850a8fdb)) (q (w 0xcea42fc4e90a3d 0x215c17a486f8642 0x5400f870890af 0x1c2243dc7ff0036) (w 0x29fa448c0fd021a 0x180c2438489071a 0xe34052887c9163 0x3ec083870890fb))) (q (q (w 0xf2424983a69213 0xa4e30182929257 0x1c9a4cbc41d132d 0xcac3604999835e) (w 0x3cc32e46c184a6 0x12dc494499b81d6 0x6c00f872093a3 0x25224f1c75b002a)) (q (w 0x113445d494981ba 0x109400d48bb8992 0xb8431b4a058832 0xb862f885e10bda) (w 0x29ba510c30504a5 0xb6a537c833002a 0x17f408247d78fae 0x226e099889a820b))))) (q (q (q (q (w 0x21d253fc4590fbd 0x27cc0f64a8789a6 0x1aac32c86970256 0x15423f46978d5e) (w 0x231a556c12b05ea 0x5e406448c789e2 0x15fc29c40c9819a 0x2b3e366871682f3)) (q (w 0xbc2438c87108f9 0x2820e4c1cb0392 0xba20e5c5fb09aa 0x111c5934ad78be6) (w 0x21f603c887c95b7 0x2cda56ec5930c41 0xd942394adf85f2 0x7044444ae18bfa))) (q (q (w 0x22be18b88ae95cb 0xf6e1ed82710b41 0x27ea573c09302a5 0x13c428a49fb896a) (w 0xc5c271863295db 0x2bc6072895495df 0x552577c5f915dd 0xfd42934af38126)) (q (w 0x2bf6278867095eb 0xf24580c3bf0b95 0x2c1620185189607 0x23424a1c0e51285) (w 0x4c43b34b078642 0x228622388a08ecf 0x17e44a14b1389c6 0x1bb61a486ec9287)))) (q (q (q (w 0x1baa374c3490dd1 0xd2429546eb8692 0x14ae08888908693 0x2b42050c6010141) (w 0x4ec43e48918bfa 0x24ae2b7892a90fb 0x1ca2520c4bb1481 0x15bc4e347298762)) (q (w 0x2c560d48b3a938f 0x1e1a4adc5e512b5 0xefc47c478784aa 0x25ae1df896a91f3) (w 0x220a420c4bb1081 0x12d41d34b1983be 0x14a447b4b1b895e 0x45c23a889491ef))) (q (q (w 0x63258fc5f909c6 0x2cae31a8b2587b6 0xb72596c20d11e9 0x1a41134b3783d2) (w 0x724560420f841e 0x184426888949583 0x2d0e2198526967b 0x2d16221812108fd)) (q (w 0x153a5a4c2ff05e1 0x2d3613c88f391e6 0x1be25aac1270295 0xbe454e46f99046) (w 0x53406986c8953b 0xbd25abc1c9029e 0x116a5acc1290596 0x3d25adc4bb122e)))))) (q (q (q (q (q (w 0x2d760e4864d0cda 0x7ba573c2f915cd 0x3f40ab41ef84aa 0x49c42b4b5f8262) (w 0x2d862d2828c90af 0x2d7257acaf50a41 0x2d8e09381290256 0x17225b2c4dd0c6d)) (q (w 0x2b325b3c27704fa 0x9644e34acd8ba2 0x188a5b4c5c50b92 0x9b45104b6b8646) (w 0x221c0c381890512 0x14409641878342 0x121a136c2f305e2 0x2232144c05900ba))) (q (q (w 0x14ec29c83c50b0a 0xe0c4b348878392 0x13d431d49678c06 0x214c31e4a218c1a) (w 0x2dbe368837a96db 0x147a5b8c35708bd 0x13dc4464b7393ee 0x18e25bac1c909ea)) (q (w 0x108400a4b77858a 0xefc28b4b79885a 0x7241f54b7b8a32 0x27c60e489f087d7) (w 0x19324d4c1c91351 0x724006464d8392 0x19460e48650801b 0x19724d0c1c91341)))) (q (q (q (w 0x724329465d8392 0x19660e486588ca7 0x1ac2357c1c90d5d 0x72435546b18392) (w 0x195e0e486568d57 0x90a353c1c90d4d 0x72452642438392 0x22360e4888c949b)) (q (w 0x26ea51dc1c91475 0x72426149bb8392 0x3e60e480f88987 0x26aa364c1c90d91) (w 0x72454849ab8392 0x2b0e0e48ac29523 0x1f5a472c1c911c9 0x7244cd47d78392))) (q (q (w 0x7260e486969337 0x85234bc1030e09 0x1f825bec6590d46 0x1aba1fbc48b07ee) (w 0x194c38b47e18cb2 0xa8c4464b7f8b6a 0x19825c0ca350547 0x77c5c1c0730c9a)) (q (w 0x1a625c2c2dd166e 0x9c5c3c1ed0cb2 0x3c44978b850446 0x2e1627b86408447) (w 0x1c8a5c4c4f10c81 0x206400f80150036 0x2e3632e83a69717 0x2e3e27284d113c5))))) (q (q (q (q (w 0x2e4617a85d70a9d 0xa2609b828902a9 0x2e4e35486f10979 0xb6416d802f170d) (w 0x2e5613e88f4970f 0x12ec259888d10f2 0x17125cbc325063a 0x2e662d6863b07c6)) (q (w 0x1b5a5cdc0d316b9 0x16d2275c4ef09d6 0x43c2364b9d84f2 0x17e43184b9f86ce) (w 0x14825d0c5770afa 0x3944414ba389ae 0x23d408e821f02a6 0x2e9603282c305e6))) (q (q (w 0x1d6a5d3c15b0eb5 0x1b341bd4ba98212 0x17ec3184bab8dae 0x2ebe08e8858975b) (w 0x5725d8c0fb02ad 0x2e325d9c15b01ba 0x6ac28d4bb58256 0x2ee6078814a976f)) (q (w 0x13dc1e086df0825 0x21c42e48a2109e2 0x1f9c2b685a712e2 0x21c625688ce8dbf) (w 0x18ec20184e90a49 0x20cc2d386070b92 0x15dc1b285429443 0x22325ddc5fd0af6)))) (q (q (q (w 0x83442b45898b12 0x2ef609a877690af 0x253a5dfc20d0451 0x19745b7494f8222) (w 0x26b630189ac96df 0x2b625e0c83d106d 0x11f25e1c2f50bb2 0x12b428d4bc58252)) (q (w 0x15742b082bc978f 0xd325e4c24f0492 0x6fc0aa810701f6 0x49c4ec8ad89797) (w 0x2f3622387ec93b3 0x13542fc84470085 0x20cc15d873c979f 0x192c184898297a3))) (q (q (w 0x6bc39e82bb1066 0x20ac2bb857d1032 0x2a344464bd39792 0x18341e0825f1526) (w 0x17244e485d30b9e 0x15b42d3884f12e2 0x2f24415828f0fce 0x20dc19087ca9527)) (q (w 0x6a43ad8b65153a 0x2a4c41982bb0e7a 0xce419e831717a6 0x177414785770afa) (w 0x11e436f4a9d8bd2 0x213c32085cf0a9a 0x1cf415d88330b4e 0x1b7e5e4882b051e))))))) (q (q (q (q (q (q (w 0x15f418b83211781 0x4c435e4bc18aee 0x11e417b4bd3826e 0x7aa5ebc99517ab) (w 0x97c29c4bd9805e 0x4d40a94bdb84b6 0x1af25eec2f90212 0x1ac25afc07d16be)) (q (w 0x2c6c5efc319063e 0x2f8e190833897c3 0x288e1068a2305e1 0x2f961bc865d0da1) (w 0x220616586511101 0x2f9e30484b30c3d 0x215e1068bd710ad 0x178419c831716c9))) (q (q (w 0xa3c2bb857d0912 0x69c0d68ba697af 0xce25d3c28f067a 0x2f8c3e582e5062e) (w 0x17cc40c8bd7106e 0xa3c2448ba70bc2 0x2062116c22d0466 0x8ce1198501174e)) (q (w 0x8b61198a9d0459 0x20ac119c3711445 0xb9254ec7b51792 0xb925d3c5dd0bd2) (w 0x2e9c24782c10bc2 0x89418b87cb03ae 0x2a7419c82f1165a 0x8b43da820d051e)))) (q (q (q (w 0x24c254ecbc91056 0x83454e8ba789d2 0x2f24415822d0f6a 0x2a7610682f6845b) (w 0xcf454981a917a1 0x1d6c54e87b50672 0xa3c116811d026a 0x24c2116cbc91056)) (q (w 0x4d41068a230482 0x8b411882fd0f6a 0x8b65e4882b0eee 0x15f418b83211305) (w 0x1b7c40649838aee 0xafc05a82bd045a 0x2d62b48249049e 0x8345118bd51261))) (q (q (w 0x20ac05a87b5057f 0x2d6116880d1792 0x2232116c6b10e39 0x15b451385ab8b56) (w 0x6b45d446df8fce 0x2ea6184882a9527 0x1ffa5e4c1d705bd 0x23439e4bd18142)) (q (w 0x16142c1888c97ab 0x13c4243880c97af 0x53428c811d09d2 0x1ed439e806f0356) (w 0x100c2b48391086a 0x2d42bb85790b9a 0x75c2a14be99032 0x10602081fe97d7))))) (q (q (q (q (w 0x2fb629d8a950a6d 0x2fbe06880a50d79 0x1f8254bc617152d 0xcf44e785b30f0e) (w 0x28a43f3856d10f2 0x2fce26b895297e3 0xa7a5fac69903d5 0x195c386429f8966)) (q (w 0x76c14e822a97ef 0x3345f7865c97f3 0x1f9c032806d00d2 0x28ec1144bef816a) (w 0x1f9c2b686591352 0x2fe453280d314a2 0x26a6294814d029e 0xc840ef80f105bd))) (q (q (w 0x1b40348bf094a3 0x20ac3da8a291352 0x270c3e54bf18eb6 0x2c3ff86bd14a2) (w 0x2d44fa877717e6 0x29460d4873d034e 0x2fee0f083590a75 0x20325fec4f7074d)) (q (w 0x1ed45f88a51057e 0x208c3ad882b1032 0x206421885630aba 0x29464198569152e) (w 0x15e42e6843117d1 0x20cc52880b50aee 0x27d45f74a518eb6 0x1cf420a86e7036a)))) (q (q (q (w 0x2dec3bb89a900de 0x293c2788a5b0a32 0x20ac2b188230a52 0x6b441980b50aba) (w 0x52406d86529353 0x2754078892f0dae 0x2a5e3f3856d1492 0x2a5c3ff8bc10675)) (q (w 0x23dc525820f078a 0x26a40e387cb03be 0x208c4158529149e 0x6b43da85630aba) (w 0x294441b86451032 0x130a107c75b1066 0x53c027802b0796 0x1bc05e80bf0452))) (q (q (w 0x1cf424984f30552 0x100c21a851b0a32 0x1ed43f3856d041e 0x20dc3228819035a) (w 0x13e3ad883314a2 0x13c05ec4310b99 0x20cc05a85770af2 0x1d6c419804f17d2)) (q (w 0x1f2c198883c809f 0x20cc2b4804e817f 0x83e07889a4809f 0x150c5dd83530ffe) (w 0xc5c19887cb03fe 0x15f412485f716ca 0x9263ad857b0aee 0x104c37089c90d4d)))))) (q (q (q (q (q (w 0x264c2c283e10412 0xf04124882313d6 0x15b42d389710b92 0x27d402787b50556) (w 0x206421981a7016a 0x9263ad81a90e7a 0x22322e6c43310bd 0x160c2d785ad116e)) (q (w 0x15b42e585c90b0a 0x13c52d82ab0fce 0x18ec13e86b08b0b 0x2fbc3068bf90452) (w 0x104c37086e70d5a 0x27d43bb87e70ada 0x206421981a7016a 0x1b8652d81a90e7a))) (q (q (w 0xf861f08acd08f5 0xef43ff8901017d 0xf84370858311f2 0x156441185cd0b0a) (w 0x13c15585770afa 0x10cc4a9880d1056 0x1ddc26e81a90e7a 0x2fe40c81a70eb6)) (q (w 0x2fa1f0c33116c9 0xf8205fc7b50492 0x9262bb857d0bf6 0x1ed415580bf0679) (w 0x124c17640bf809e 0xc6c2d7896b111a 0x171c2e58b990c3e 0x1f9c2b6858112f6)))) (q (q (q (w 0x21e21f0c6070732 0x156441145858b7e 0xf8602782ab07c2 0x69c1f08a211055) (w 0x13c3da82ab0b7a 0x2fc41b8647067a 0x1ed440c85bd0556 0x8342a940bf809e)) (q (w 0xf8c2d685c887c3 0x17361df8b928aa7 0x1f2a370c4330a3d 0x24343ad46e78492) (w 0x1aac1058652934b 0x28861e4851a9353 0x1ed405f82ab1349 0xaac19c40bf809e))) (q (q (w 0x484092865c934b 0x182c18e862094a3 0x1b9a566c88d152f 0x15844154bbb863e) (w 0xc8c152833897d3 0x2fc612c85c497df 0x2fa25ffc561017d 0x2fa602780bf113e)) (q (w 0x1b9a437c1ad10dd 0x1bcc2604c0181e2 0x5841814c038da6 0x301e1e18c02980b) (w 0x20dc3ad84670dcd 0xcdc10746e79032 0xefc1e483c30b96 0xa9414c86ae9813))))) (q (q (q (q (w 0x1aa42d685531392 0x302426086f10dea 0x126402787e70ada 0x9243e58c0117d2) (w 0x2fa640c88370eb6 0xc642d68a4d1095 0x18f402880331776 0xbc4179892f05b6)) (q (w 0x9242ec85d10f96 0x273c5f4845d08c6 0x300402787e70ada 0x2fa63ad8819106e) (w 0x9243e582c30445 0xcec19e87e91776 0x48c08f804f0fce 0x1d6c6008149029e))) (q (q (w 0x2fa640c883717d2 0x40c35e80791505 0x6a43bb873d02fe 0x2fc3ad80b5034e) (w 0x2f3c23783170676 0x13542fc84470c6e 0x1b9c4068be90ffe 0x206441b85770afa)) (q (w 0x17ec3258630817f 0x14342de85770afa 0x6b4027833b062e 0x14411146e78eb6) (w 0xb0c47a8849029e 0x1b9c3f487cb01e2 0x6b419e89cf054a 0x20dc027875b0fce)))) (q (q (q (w 0x12c5e14223817e 0x2e82373c127009a 0x16f419d83170c96 0x1d6c0d6804f0a1a) (w 0x20dc05f82230ffe 0xe9c4e7865c817f 0x1d6e353869e8447 0x13c05f8bff1751)) (q (w 0x2fe3ad8214809f 0x6dc3bb475b8b5e 0x25ce4b9884e9507 0x187a124c249106d) (w 0xc6c5ba85871602 0xe643f3856d0672 0x2c06303863d0b5e 0x2c042e08ab10c3d))) (q (q (w 0x18f430b85bd0c8e 0x194a558c4e90c0e 0x894114812b004e 0x2e7413e82f716b2) (w 0x1b5c35687150b6a 0x2d6a580c7e70ada 0x23c0584ba18876 0x93c088815500ae)) (q (w 0x93c187804f0766 0x2dfa5d4c04f0376 0xb2c102820b0046 0x4cc17982f70d7a) (w 0x1ffc5d4811d025e 0x1f9c15f8b011742 0x181c31e83ed09d2 0x1ddc0dd8ab109ea)))))))) (q (q (q (q (q (q (q (w 0x2ac612482ed009e 0x2b7c0a9807d0161 0x13c17c83b3049e 0x93c027830f0212) (w 0x2240fa82368163 0x4cc17b86bd0406 0xbe4058811d025e 0x1ddc0dd8ab10f6a)) (q (w 0xbb4274804f016a 0xe0c41542378492 0x2ac624383711446 0x8dc40682ed09d2) (w 0xdc5af42498492 0x9243da82f902b6 0xde0278237101a 0xdc124cbbd009d))) (q (q (w 0x13c0e08237101a 0x8de084804e806f 0x15e405ec6450179 0x2b7e41b80b50aee) (w 0x24e25afc60f109d 0x13c18b84dd01f6 0xabc5ea815496ff 0x13c3ef833901ca)) (q (w 0x2ea616182f3023a 0x1bc42ed860d0981 0x21dc32685330786 0x39459b88831302) (w 0x17dc03e889b1046 0x137457d8b650d7a 0x2f045bf87ff0876 0x15dc2be8ba9062e)))) (q (q (q (w 0x2a0c41b804f0fce 0x4743bb8adf1066 0xb0c17981290256 0x21de40c80370f96) (w 0xc640ee81df1095 0x2e9419c822b1776 0x21dc3da82fb0556 0xb0c179812b0252)) (q (w 0x15b456f88331506 0xdc3e5804f0fce 0x20ca43bc8371032 0x1d6c32040bd817a) (w 0x208c1b884e913d6 0x17842fb89e70912 0x2eec18c8b650bba 0x15f410d8ba9062e))) (q (q (w 0x14408e85770ada 0x1f2c47a82c305e6 0x20aa3adca83006e 0x1ed459689ad935a) (w 0x80c2bd85790eb6 0x2f401b87cb11ea 0x15e441b8877101a 0x2d640c80b50aee)) (q (w 0x24ac028899b1725 0xbcc31e83ed0926 0xb0c47a82ed0fbe 0xc8431088cf0792) (w 0x1f9c2b680b50c0e 0xde40c80370f96 0x2eb205ac6031295 0xbb419c8837062e))))) (q (q (q (q (w 0xaac32585770afa 0x13c42de80370a1a 0x58c35e40bd806e 0x68439e8023014a) (w 0x69c0d78651061e 0x2c042da8b7b0e2a 0x26bc10288dd07d2 0x1ddc49888430c82)) (q (w 0x215408e812b0252 0x9441278335057e 0xecc28685090fce 0xdc2788477076e) (w 0x1cf205ec7b5017a 0xfa45bd833d0546 0x9f446e81a70372 0x210c32089af0162))) (q (q (w 0x215408e87771262 0x13c3f3856d14b6 0xedc1d9850d0a12 0x2f401b84f108ee) (w 0x2b0c20589f08163 0x16bc5e0831f0ffe 0x210c32089af0672 0xdc27887e70ada)) (q (w 0x1ed405887cb0556 0xb6418f86de817b 0x22e432089af1076 0x23dc52583c51086) (w 0x158c415882303be 0xdc2788a5b0aba 0x1ed417680bd1066 0x2c43e5803709e2)))) (q (q (q (w 0x6862e7854e817b 0xb62127c5a712c6 0x1a9c328831f03c6 0x9f42a582150d3e) (w 0x4ac421864111ba 0xb0c42a88f50252 0x13c452d87e70ada 0x1f2c05e821b006e)) (q (w 0x12e453140b18162 0x78e0878158817b 0x1ddc39e81351199 0xcec0d381af1526) (w 0x2c44068037009e 0x23d410e82d884a3 0x1f2c10ec2c30672 0x3433d425184a2))) (q (q (w 0x34c01782a384da 0x216447a82d900a2 0x2f743e582c30fbe 0x6bc3bb873d011a) (w 0x5043f3833b034e 0x2c44068037009e 0x94612887b5011b 0x15e4101820d1359)) (q (w 0x12dc4dd43b38af6 0xcf428b82570522 0xede3da80370ada 0x69c0d788cd0e79) (w 0x2f42284c037009e 0x142428b83b7095a 0xdc02783b31692 0x20343e582370f6a)))))) (q (q (q (q (q (w 0x13c5de82510162 0x2ca21d9c0b1101a 0x8dc17181f517a6 0x94418b80b1101a) (w 0x13c3e583b305f2 0x178421c89f8846f 0x20aa1d9c5770afa 0x3941d9886b165a)) (q (w 0x1b7a1dbc7b50ffe 0x14a4525854d149e 0x208c1b8882b03be 0x17842fb848b10d6) (w 0x12b425786370bba 0x15f4284851716f6 0xc5c058880d0aee 0xc8441b8319063e))) (q (q (w 0xdc1288bc10ffe 0x2c440683b7046e 0x2f041908837062e 0x9243da823704a2) (w 0x192a124c0b1101a 0x122c2ee89830ad2 0x1af401b850d070a 0x39408380fb0766)) (q (w 0xc5c058880d009e 0x2f043ff8321106e 0x5540d98776806f 0xdc02783b38126) (w 0x2ebc124823704a2 0x2ac44064237846e 0x8de11b84e90162 0x1ed2124c1af1675)))) (q (q (q (w 0x12dc4674237846e 0xbe40848b2884a3 0xeca1dbc237009e 0xedc3e5808d006e) (w 0x20345de8237009e 0x194a01bc04f0162 0x76c357404f81e6 0x4940a5408d8daa)) (q (w 0x15411440b180d2 0xece0d487e8846f 0x20fc23d80531735 0x8aa1dbc0050876) (w 0x11fa0f0c02503c2 0x1426528865d06ee 0x15b61aa893d08b5 0x294424c86f70981))) (q (q (w 0xf0c1a1847f08f6 0x15de21d845d08be 0xe9c2bcc66900e5 0x11fc03482368af7) (w 0x272211bca510cba 0x19a627b857d973a 0x15f638b857d0d55 0x19a651d82ab0cd1)) (q (w 0x267a33dc8f90a35 0x1d8a35ec33109ba 0x50435e86df836e 0x1cf62c786208d7b) (w 0x2e323adc35508b5 0x8344dc8b590ae2 0x87c47186ac8eef 0x2dbc1bd8b590d96))))) (q (q (q (q (w 0xf0c1ac86e70eee 0x117422f8b550932 0x10ec56c83e7000a 0x2dba3dac127107e) (w 0x1f2e07480ef07ce 0x1f2c3f3c20b05ed 0x143e5c7b510ae 0x49c41f843b15b2)) (q (w 0x6a4373857a8fff 0x2d5424c83c306b2 0x1422e845f109a 0x20fc21d8ad907ce) (w 0x2dac472457b824e 0x126c3d686bd0f72 0x194c1d384eb0926 0x14a41bb85090ada))) (q (q (w 0x2b641f380050a5a 0x394093883f0876 0x1ecc2bd80e901de 0x145b743778ffe) (w 0x10ec56c83e70d7b 0x3a40778127107e 0xddc3ff87b30af6 0x15ee02a82f686ef)) (q (w 0x10ec0938ad906ee 0x1ffe30b84c086ef 0x1aa2406c06f0455 0x13042bb86f107ce) (w 0x117422f83c30932 0x294458d45778876 0x117428884ef0292 0x15411348198876)))) (q (q (q (w 0x494034847f1047 0x10ec3e58ad89057 0x88a3e5c127107e 0x12641e183590dce) (w 0xf9c22e845f16aa 0x49c41f843b15b2 0x1b9e37884c08447 0x20fa419c1211581)) (q (w 0x181431d4837824e 0x182c56e484d8c6e 0x12cc354888d0e1a 0x21de305862090af) (w 0x239609083431581 0x1b9e35488570dcd 0x104c2b185c51061 0x15c441086c30dc6))) (q (q (w 0x1444475835d0ade 0x5241f3806d00de 0xf0c093847f0296 0x117422f84990686) (w 0x104e41b83770876 0x8dc32e81ef1055 0x82c5b742378d36 0xf9c58e82bf05ee)) (q (w 0x20dc371c43b08fe 0x104c07780e9024e 0x89c0f782288827 0x20ae0148ac083df) (w 0x52c1f3802911d5 0xa40a7485788fe 0x117c22e88190a22 0x49c42b48198876))))))) (q (q (q (q (q (q (w 0x1e941bb88370932 0x117422f83c30f66 0x215a1bbc4130876 0x117c1e1883f0932) (w 0x49c47cc43b08ba 0x24f62a582f69257 0xf9c5b7898396da 0x20fc3d2857b135b)) (q (w 0x3a4077843b08fe 0xdde209812706ee 0x2c43e488e510ad 0xb1c2ed44138686) (w 0x23e441585750ae6 0x2c4419457b8296 0x2c4209857b0686 0x117c1e183430932))) (q (q (w 0xddc3da843b08ba 0x13d45fe40b1906e 0x3c43dd87ca8827 0xbdc105837a8af7) (w 0xf9c09386d1057e 0x15ec11b843b15b2 0x10ec07480f10f76 0x181c5d083a6846f)) (q (w 0x20da2bdc4f509ee 0x2c60588377046e 0x2c4077806d16a9 0xc7c0f282de8163) (w 0x14a4571857683cb 0x13432e837b058e 0x2944366847f0296 0xf0c27b83a70dae)))) (q (q (q (w 0x117c1ac849908ba 0x1ecc3d2843b01e2 0x20dc05883770f46 0x3c43d987a51256) (w 0x8de1bb80b10f46 0x3c411b8819106d 0x2c43d187a50f66 0x125c31f423786ee)) (q (w 0xdde191873c858f 0xe9c2bbc3e91709 0x14c00281290cba 0x1cf61ac843b08f6) (w 0x1cf23dac6451111 0x1174163883f0786 0x1c2a163c43b08be 0x1ddc5b7473d80fe))) (q (q (w 0xe942b985db01b6 0xd6416385750742 0x117422f83c3000a 0x20fc21d847b00a6) (w 0xe860948ac0858f 0xdec2ed86cf0dd9 0x1b9a1cfc39f092e 0xe96259888d0636)) (q (w 0x2b0224bc31b10ed 0x1b9e415820d11ce 0xbbc1cf85771755 0x20ac5608033044e) (w 0xf0c02981290dce 0x1441f843b08f6 0xb1c21d845d08be 0xe7e15589bc858f))))) (q (q (q (q (w 0x193a163ca5f058d 0xbc1154577804a 0x8b45ce464f804a 0xedc32782ab053a) (w 0x190449883e904fa 0x297c21d847b057e 0xb1e163823714b6 0xede2ba85730bb5)) (q (w 0x7160dd81c50e4d 0x1b9e2b788fd1069 0x1aac51d831f0671 0xe9a3bbc6530cb2) (w 0x190431f83e90c1a 0x220c0ef8ac08f97 0x20fc23d80530252 0x10ec22e845f0786))) (q (q (w 0x7744414819800a 0x1dda40cc8191057 0x1452d88f5040a 0x20fc21d847b00a6) (w 0xb1c07580f314be 0x2e6a163c2c71032 0x16bc3204777800a 0xb0c0ec884a9033)) (q (w 0x294031483383be 0x1bcc362835c906f 0xd22362c3c30982 0xd7447586bf06e6) (w 0xf0c362861b0bb6 0xa8414a86aa8693 0x12ec25986d69097 0x21de26e881290af)))) (q (q (q (w 0x239611282050d55 0x20aa473c4dd0ef5 0x28ec472482b81e6 0xb0c16c831f0632) (w 0xc5c5e4898691cb 0x261e18b8bc891f3 0x23e62cc88f91115 0x208a4dcc4dd15c9)) (q (w 0x1241134823809a 0x208e411847f00a2 0xce419d82a90361 0x2c0c60149bd85ae) (w 0x1b124f3c5530926 0x117422f849909e2 0x2392362c43b1056 0x194c32c83b7137a))) (q (q (w 0x1b14075864d0d12 0x1421d82c3155a 0x13c411b82c71056 0x124c2604689858e) (w 0xd5420944c194aa 0xb0c1db84c108b6 0x266c37b81df0876 0x2c6c3ad4413800a)) (q (w 0x194c20984ef09d6 0x77c44180eb1336 0x20ac1db8aad0d12 0xb1c002843b0586) (w 0x13064cd857a8827 0x12ec1a483a108fd 0x117c24c82db096e 0x2ab41db882b08ba)))))) (q (q (q (q (q (w 0x14260843b0586 0x2ab41db8413058e 0x23d21a4c43b0586 0x196435783a1840a) (w 0xb64075831d064a 0x2ab41a481df1106 0x104c161882b076e 0xb1a1a4c0050876)) (q (w 0x19143e6441389e2 0x1b1c34c44c18f86 0x12402881ef06ba 0x23ac00083e708fe) (w 0x1447544eb8002 0x1b1609489cc8d13 0xcc01486690455 0x1b541d3871b0cba))) (q (q (w 0x1b1451284f709d6 0xbbc23f4669857e 0xcc014822706f6 0x1bb436285db0cba) (w 0x89a363c4f70876 0x2d6432e80330052 0xf0c24c86688def 0x1421d845d08be)) (q (w 0xaac3278b5c8cd3 0x8341bd475b800a 0x1b8e36286e291cb 0x23ae002803116c6) (w 0x1c54327829d0d4d 0x15c43ad85b516ba 0x2db4164820b040a 0x26f600282f305ee)))) (q (q (q (w 0x26ec34781b10675 0x1ba42ed860f0486 0xaa417783b70afa 0x193c1138291053a) (w 0x1d6c5b18025005e 0x1b1415f89bd0256 0x19a4002843b09ee 0xbbe11b82c70692)) (q (w 0xcaa129c03704a5 0xdc492432b806e 0x5601b8014876f 0x7a00dc0370035) (w 0xdc4e5401f806e 0x37e01b80de8afb 0x1b02334c0371409 0xdc5bc468f806e))) (q (q (w 0xde01b81868d83 0x3d20c3c6cf06f5 0x104a3adcb590aee 0xf9c5d544138436) (w 0x272e32e857a924b 0x2afc0ab812f0e15 0x18f41508b9c939b 0x2d74164864f16ea)) (q (w 0x81438d86c50bb6 0x1d6c36a86e90416 0x181c25d88570cea 0x141a4843b0af6) (w 0x86c16384930162 0x1ba63058a128543 0x1bdc366820d0d8d 0x1bde00a87308d8f))))) (q (q (q (q (w 0x215c36a84eb0d8d 0x141a4843b0af6 0x86c16384f709ea 0x172a275c4bb0c0e) (w 0x15c415046c78556 0x23ac15f863d08b6 0xb1c21d84f70c0e 0x117a150c21b0692)) (q (w 0xa8421d845d09d6 0x13c417742a1944a 0xa8610d82c70542 0xbbe114804908fd) (w 0x14bc07a80d50bb5 0x181c2bd88fd0cea 0xb1c21d845b06b2 0x86c05880050692))) (q (q (w 0xbba06ac9810542 0x195c51d83e7040e 0x2d7433686730d52 0x2492103c00501ea) (w 0x4a45ac847f041a 0x2904002843b000e 0x86c16384930542 0xb1c00289ca800f)) (q (w 0xd6406a80070436 0x4ac3f342ef8542 0x301435342ef85de 0xcec0d8868b0d02) (w 0x2d740f082910552 0xd2429d88230bae 0x124c25b80b1000a 0x117c003821b058e)))) (q (w 0x163c30c843b05de 0x78606a861d0542 0xbc0e682c9040d 0xd24058858f03c2) (w 0x86c16384931482 0xbbc22f80d5000e 0xf0c2a10876 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,37782842991583387940364307),(4,720660063086346375),(5,123709487833223),(6,1805979735667294212),(8,117658348609669),(10,119860593524869),(11,1013431976714674336),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(27,4503239674595355770090327448404116),(30,125355601207437),(32,810742502202318997),(33,1098999269653364869),(34,108312969494662),(39,119989023840511190087385094),(48,1108007568553951367),(65,720660063086321797),(70,17614319690372888063741565640026431525),(80,990910129817165977),(88,756652571858640921),(90,1040453574143418518),(94,563003284902903825),(95,262474118076930293647676858374),(100,7674638250120938897544),(106,4612163450571263221801),(108,155037179535383),(111,1031448024155627655),(124,25389877416323669033009156),(130,125908847091925),(159,8117414159882596286597),(180,1126021967399051411),(188,130298906689572),(195,1824013929413140486),(199,8228238736213790589068),(208,67627347927078),(226,123705863905296),(227,8412530502476195242009),(228,144296340689158281091032394228289358675972),(229,9335065929424987136153),(230,37782953708079925550268453),(240,4612176969066726727721),(241,7859141721854412128389),(242,55528894341140),(245,10773132750418941878276),(246,10773348923201055662084),(247,88255274414892394825711620),(255,810742502202318980),(256,1026915284316102788),(259,79327295530846381236522309116292382079242194431131652),(263,382843355748802585),(266,10847144907794660253702),(270,4026966057),(272,454889953395154949),(273,32040260853950463713943572),(278,1652879341253935148),(281,13355507753),(283,92364815900697),(285,981902380337037398),(288,118207567093831),(289,1806001728584532012),(292,6509895697),(295,62129319952422),(296,68725986992188),(297,102266259734690),(304,1080961229026295973),(306,9445872477612233072813),(308,936857587298803845),(310,1252047978764632082),(311,633901773896676373164203933900),(317,3355828239),(324,8191322730618124664967),(329,127008023158934),(335,68725584339012),(336,54981420556329),(337,25994340317125433633062916),(351,6912925737),(355,756656420283916329),(368,626468994951359375908892221589),(369,846777897163456660),(374,1024094),(375,4612163447822349803561),(388,8389533799),(391,8191138083033805144206),(393,1013431976714698905),(394,9224227824150620029087),(405,139100905914530),(407,4058707082415199346758),(416,80273342496835),(420,756652571858739241),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(429,1459212463857246212),(430,1459221259950268420),(439,1026937276964839556),(442,56631426146311),(443,68727664844845),(444,1468220762757849094),(445,1468229558850871302),(460,68727664943149),(462,1013431975909367967),(463,7584178217),(464,3557154857),(465,125908847075476),(466,1393949039022843949600712671279358296499535916),(467,15053020595190753755202),(469,923326993851793540),(471,932334193106534532),(473,7583506449),(474,986377388634980484),(475,103915996954786),(476,119860593524899),(493,131957302001805),(496,60480052314153),(501,33551491928950896100589612),(503,968383332164452484),(504,130299712094288),(507,609134207402548785087855706262),(521,53332153114665),(529,8892371093253319286929),(546,14351972260597132320786),(554,22542136057863),(563,5838905369),(564,720660063086346249),(566,120960574849172),(570,1130537661654278292),(579,122060220711062),(582,123709488226454),(587,8389492795),(588,52232909922324),(596,1031445275242569881),(608,9482765963555997745204),(609,168797668150216573936684183442075429158916),(644,1012666085185398941849200246788),(661,815235655193903188),(664,563009333827764284),(681,62128782958640),(694,454917444139106381),(699,22542538678277),(700,15089616805076205092868),(701,123315045764144396350693442),(702,8043748802220791185540),(706,68727060930641),(708,20771479616327491572077834781940203566),(712,13429788193594314358828),(713,13429734148748914294828),(714,13429788193594314162220),(715,13429788191944442740780),(720,1080994217999302828),(721,1135039063399170220),(725,18777597050402363529304283675741339692),(730,13503521126143398363182),(731,68916704534140921744228452),(732,131957436235950),(733,131957436039342),(737,4169464113549619372064),(742,262472305979671137240172052546),(755,1112523263144796308),(786,68726725247036),(789,9224385468831423414426),(794,1153060608667254972),(796,382838957232504857),(801,60480052510790),(804,9445872513900143747292),(806,1751936540138848260),(807,26391030702085),(808,1769950938648330244),(809,1787965337157812228),(810,414377898519330836),(811,1751958533056086060),(812,1823994134176776196),(813,3318039),(814,1842008532686258180),(815,7748447747163028619411),(818,3252489),(819,3318025),(820,123709689569415),(823,3252501),(824,53332622934041),(828,3252503),(829,3726679202636424126496),(830,139104663273524),(831,3350807),(835,3350811),(836,32040223973969267557703684),(839,76473561164703735578198178),(840,3318049),(841,1108007568822427798),(843,7859069662060277170216),(845,3350821),(846,125908376821907),(848,3252519),(850,3350823),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(861,118203875909655),(862,3763487110841554223108),(864,1013429776952729733),(865,3252549),(866,712723),(867,62129655382057),(868,3099395315889445421062),(870,3252551),(871,3318087),(873,14794766178158820032578),(874,14942340130748496445506),(875,14610298737421724516418),(876,14647120165776485146642),(877,14757800630218742456338),(878,15052948535398095282194),(879,123706333732904),(880,1013431976714305681),(881,3505273233904391864324),(882,3318097),(883,16912310364),(884,68726054076475),(885,224307217989731),(886,222108194734179),(887,1013411081497002132),(890,3318109),(891,65894058146388948185825332),(892,1026940575633997924),(895,3318111),(896,80273342496875),(898,756685010740740136),(899,1026900988382969956),(900,954843394345042004),(901,1134987379439861884),(903,1080944183911415920),(904,33853944789819434383802372),(908,963850593599782998),(911,1035908187637710950),(912,684627416702812184),(913,1008886589873487968),(916,557135889458790364289495687303),(919,62129789599785),(920,810728206269186100),(926,9297848144166145523836),(933,626473226745130336672335659056),(934,486444288650321940),(947,127008022667411),(948,86871217586308),(955,1918569482702643314692),(960,8892253978219376681096),(962,9003042556542897651821),(963,68726255132717),(965,56631627472937),(968,68725651152941),(972,604183958513249628683049336892),(973,127008492937429),(975,134702322122836),(979,8449568142649491169340),(986,1139543211977179296),(990,454900949786730537),(997,15053020597389642752066),(1001,9335065928322052685958),(1003,2150098844208105591415719610859524),(1005,486444289120182308),(1007,4026966036),(1008,262463237744553761983627837444),(1009,1080990366486618164),(1010,1139544860439232708),(1012,7583563793),(1013,9445818456959444811983),(1014,1139534415078768836),(1015,7859263343234412232836),(1017,454896551270432809),(1023,12840073338790372655180),(1030,216195324518277137),(1036,7584071727),(1045,46732801286149),(1049,2150098843603642659086558461739012),(1051,59847953106111429574983815),(1053,463924093772251215),(1054,1139548160517644476),(1055,51682885672982),(1056,68725181653069),(1057,770131),(1058,9003002017000365129797),(1059,936832844864536709),(1060,382835107532316694),(1061,14610330271413866733609),(1062,76473561164703736517214302),(1063,8188207207),(1064,1008928925903593630),(1065,1007638),(1066,770070),(1067,119688268305299409180672066),(1068,434198),(1069,84122774044758),(1070,1098995421160833157),(1071,1013430876397371487),(1072,8744711522236567945300),(1073,9445872512251077689564),(1074,999917328669024391),(1075,12950091770787864870978),(1076,7932847631706153353351),(1077,127008023134358),(1078,8389509214),(1079,68725986730009),(1080,14832083004),(1081,1108020212937572502),(1082,1098999269653364941),(1083,1139536064882180192),(1084,1024110),(1085,981901280825409620),(1086,8523364128893101547655),(1087,9113790554088039424148),(1088,25994340321629033595977732),(1089,3557064724),(1090,120960574922900),(1091,18777495625973433720823837405930176548),(1092,1153054010859290784),(1093,9445872508951536042172),(1094,262470492037476332793191841836),(1095,1098981675520925843),(1096,125908847075538),(1097,563012082606710825),(1098,1153060609606779061),(1099,92369782513704),(1100,7896039713597162946600),(1101,716156463324659847),(1102,84122639433780),(1103,7584145502),(1104,1139531666433941652),(1105,139102516822164),(1106,1153060607593439420),(1107,9445872508950931939516),(1108,1153060609002676412),(1109,1108003719927292039),(1110,10805780576),(1111,1153060607592603709),(1112,8523395679379461947524),(1113,1013394038865428616),(1114,1013428126947205270),(1115,770139),(1116,770099),(1117,1139534415481462938),(1118,1013432526134640680),(1119,9445872500154973159629),(1120,46733808001044),(1121,7933032305682778628231),(1122,1957982),(1123,6510272534),(1124,118207768879236),(1125,14295867540),(1126,720660063086346385),(1127,8389361724),(1128,8389492796),(1129,15905824828),(1130,1826938),(1131,101165808427141),(1132,1008928926440472731),(1133,554661822473859659052858130574),(1134,53332153090118),(1135,13540387581146570522690),(1136,2271904730338006202848682145497134),(1137,7181475876),(1138,12027628455864977121286),(1139,123709890478204),(1140,4026966052),(1142,81915763957782),(1143,139102919516319),(1144,9224371956933029675167),(1145,7382818854),(1146,434214),(1147,463926291520200745),(1148,633901773564567414845756317716),(1149,508962286787174438),(1150,8389492828),(1151,42041825443638678169279933591151755396),(1152,486444289657053225),(1153,8389042196),(1154,68725181423641),(1155,7583637536),(1156,954847243642388564),(1157,68727664943164),(1158,6509953049),(1159,62128916865049),(1160,117658348167263),(1161,1237030),(1162,68727664771125),(1163,563017029805252677),(1164,46732801245209),(1165,67623992074260),(1166,563000536660877337),(1167,54407860551667615931891737),(1168,563009333223923732),(1169,8188076111),(1171,68725651431484),(1172,563000536661000252),(1173,32040223960462316294840340),(1174,77380587498732848476881044),(1175,382835108740366361),(1176,770086),(1177,3557081110),(1178,47833453846550),(1179,238708374114467845),(1180,8117414157133750108307),(1181,68725651243059),(1182,61029808136214),(1183,959382182505652377),(1184,138549270880380),(1185,139102516822037),(1186,8117553784115428581524),(1187,1135025313866244220),(1188,8191075032088595030158),(1189,1108007568553975958),(1190,563017031214342189),(1191,7859141737248850182297),(1192,32988100558865),(1193,8302025743298779676831),(1194,120960574455877),(1195,8302025743298712887456),(1196,1098996520874180756),(1197,138004213055654),(1198,9002857885867424759941),(1199,74357129206533206764601396),(1200,62870636662092569238446216),(1201,67077793439838),(1202,69521647356557570065367176),(1203,127008694296791),(1204,563009333827960868),(1205,68726255394893),(1206,1747442840008957956),(1207,8302025739450421870751),(1208,62129655570480),(1209,62129789788230),(1210,1153045214430601376),(1211,9445818456958974943392),(1212,1153045213625295008),(1213,563017031214735420),(1214,846777897163456665),(1215,114362497957957),(1216,50583374045204),(1217,6912794646),(1218,1080990368634101844),(1219,103914922221588),(1220,8781690634858913120422),(1221,968391031027835033),(1222,1013430327111630998),(1223,7674638256169192398983),(1224,1031425481885761669),(1225,60480052568102),(1226,56631627399206),(1227,8781650092015765151889),(1228,86871083065377),(1229,15089819494550180372486),(1230,9002970490149545255045),(1231,564567155771003225575670349972),(1232,262468981064678267941168398340),(1233,1080994217999302821),(1234,7583793193),(1235,563000534983155732),(1236,2150098843603384418182525842767876),(1237,1787965337627713540),(1238,28714607950755580897968132),(1239,794715),(1240,123314603042287727034376258),(1241,7822234720708013883476),(1242,508967237811044429),(1243,1130538760830238870),(1244,1153060609002840217),(1245,37480611392548597437677612),(1246,252563343986346105794459770898),(1247,7181475908),(1248,7932901679850289528979),(1249,118209647992979),(1250,27490005491733),(1251,307042076661112988414421516332),(1252,901179),(1254,623977396291208191541576237180),(1255,204819),(1256,563003285440069692),(1257,53332421550148),(1258,53332421550112),(1259,1080994217999442092),(1260,5839044633),(1261,1098999269653364917),(1262,2271899778577775274351287710793772),(1263,1837515932202229766),(1264,1130538760830337174),(1265,981897982155882520),(1266,1237086),(1267,307043285808320562872864751664),(1268,139102516822221),(1269,62129320009798),(1270,7674638256168252801157),(1271,1007654),(1273,27490542338055),(1274,936845490254913669),(1275,121501739794452),(1277,508960089911697440),(1278,15053047628335000698926),(1279,122060220391559),(1280,563012082607071317),(1281,563012082607079492),(1283,563003285440167968),(1284,16912310332),(1285,68727060865084),(1286,4612194980717128228900),(1287,120960709206197),(1288,8389484636),(1290,968387732626989206),(1291,68725651243067),(1292,68727060865116),(1293,6936791015617329299604),(1294,12064648055249806393410),(1295,8187682863),(1296,490945691066671136),(1297,6912786473),(1298,107),(1299,307042983687519092713074475052),(1300,8389091360),(1301,122060219670551),(1302,9335011867534740979864),(1303,401455),(1304,110620845020329074924044334),(1305,486444287844851717),(1306,277330608654923736974124138512),(1307,3288719382),(1308,53332488609824),(1309,1819512527466668073),(1310,483366),(1311,1098995421161226421),(1312,68726255427661),(1313,8389361723),(1314,56631425687559),(1315,56631627210784),(1316,382828510462550021),(1317,59380540940324),(1318,262473817100029646078455365636),(1319,463924644199129120),(1321,59380540940356),(1322,55531578957860),(1323,1751951388109856789),(1324,14942340134597927993410),(1325,770107),(1326,14610298741271156064322),(1327,876638),(1328,1548320),(1330,56631627014151),(1331,6308896847),(1332,9445872513900345000045),(1333,67076719501344),(1334,1098981675520925859),(1335,1080983771162443888),(1336,118211795656837),(1337,68726725247067),(1338,127008492937366),(1339,1108003719927685279),(1340,9335151479123860553876),(1341,936857587298787463),(1342,262472608284894998395076755462),(1343,418881499220639797),(1344,72845455265533977341075596),(1346,9002970478057132277924),(1347,1099002018432434381),(1348,549493036985049138),(1349,1468220762757849127),(1350,6912622639),(1351,56628204453895),(1352,17614360195764927892965315670062546948),(1354,10773389459995748507652),(1355,68726724976693),(1356,454914145603756037),(1357,68727664902197),(1358,6912548886),(1359,1153045214564835488),(1360,1153045213557817503),(1361,62129655570512),(1362,68727060881502),(1363,66800826099900788803485832),(1364,76473782561672966145056988),(1365,1139534415078654100),(1366,47834259144711),(1367,563012082606833717),(1369,9076811512392851906713),(1370,130298906689604),(1371,508966138030718993),(1372,7785255666367503343748),(1373,6789122482486937452679),(1374,118208171401311),(1375,828750302635262087),(1378,756688860038086696),(1379,1108003720128938134),(1380,815243901531111464),(1381,51682885648409),(1382,20771378196846996932004104412875571244),(1383,3006791),(1384,1099004217925476562),(1385,9445872506202488479932),(1386,68725651120160),(1387,9002961468658854166676),(1388,47834259308569),(1389,125908511531156),(1392,1031445275242807444),(1395,6678482550991082406036),(1396,73751743860435318383739014),(1397,53327991848980),(1398,53332488675408),(1399,1153060609606721597),(1400,120960573808661),(1401,761196308224721044),(1402,1153045214430617760),(1403,1153054010859307228),(1404,14765695109),(1405,8117414157133347471493),(1406,53332488675353),(1407,118211392823431),(1410,114905475432480),(1411,8389492789),(1412,6510272579),(1413,139102516822169),(1414,720660062952030231),(1415,53881573187643),(1416,139102651064473),(1417,139102651064468),(1418,2751668241),(1419,1013430876867518624),(1420,55528894308372),(1421,123314344747336099095494722),(1423,140754468642997),(1424,720660063086346373),(1425,1040449725517054102),(1426,72544293960510362747142292),(1427,125908377288852),(1428,828755250437603476),(1429,633901773527669423098173849748),(1430,6912647209),(1431,1139534415078768788),(1432,1085491220154384544),(1433,1108003719927685270),(1434,716156463458975889),(1435,454892702778163205),(1436,1098995421161300116),(1438,140754468692149),(1439,67076786634805),(1440,828750302635278471),(1441,1153045214430232721),(1442,47833453633555),(1443,74357129229057803179778183),(1444,4094124070),(1445,1153045214564941983),(1446,56628137549862),(1447,8389402711),(1448,139102651064525),(1449,8187830325),(1450,47830433693704),(1451,25390246427772384673071110),(1452,5838782483),(1453,563017029335531597),(1455,7584145467),(1456,7010555477762455486575),(1457,3210030734989714432004),(1458,9335178535360133865660),(1459,62127776063527),(1460,2515298598550835422096582739853378),(1462,901142),(1464,382851053470777349),(1465,68010268644528307246350356),(1466,262472003526792244406432153644),(1467,382838957635182617),(1469,53332622811168),(1470,252559716987521837668862312452),(1472,18611342099260499994968268333337944110),(1473,19948751844240868136501252),(1474,7382687823),(1475,2028404386586195586886435954900998),(1476,7382769751),(1477,1008926177124515936),(1479,1139532215585275928),(1480,60480052051990),(1481,262472305979671137239970709570),(1482,7449518127),(1483,309517049787042102961597030453),(1484,67077793480783),(1486,13503521126143398363185),(1487,120960574496901),(1488,563017029469773901),(1489,1153045214564884640),(1491,1826854),(1495,1237045),(1496,828750302635278483),(1497,828750302635253896),(1498,2150158273491163044391430826115076),(1499,436899746758729745),(1500,382835107062530056),(1503,56628070391816),(1506,51682885648403),(1507,121502545084448),(1509,60150036960040899428024454),(1510,1139534415213011140),(1515,2292182188181463838263381710028846),(1516,10773132750418941878293),(1517,55531914371117),(1519,1842030525804879918),(1520,2150175606465360032561456914800686),(1521,8389042224),(1522,25994783133581884581265412),(1523,68726725238869),(1525,9003074083391570214949),(1526,88255311515560969450618884),(1527,8389533741),(1528,508967236401504301),(1529,8302003224201131196575),(1530,14905203422929881440260),(1531,1643872141999194156),(1532,55528357437448),(1533,454917444138770437),(1537,307041169819187842248950251586),(1539,307041169819187842248950194242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689711,get4 s2689711 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689711 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28cc18d8323040d 0xbbc22f81e10a62 0x10ec06a8493000e 0x86c1a482c70162) (w 0x2dca003c2a11482 0x12dc40b84310382 0x26fc508883108b2 0x10ec0038759073e)) (q (w 0x86c16384e90162 0x6c38f40078542 0x1b8a06ac015003e 0x141ac8355176a) (w 0xb1c27b84f50542 0x29520f0c21b0d8a 0x26f46018b63005e 0x1b140f0845b08be))) (q (q (w 0x104c27a84f7057e 0x141a482c70876 0x1c150821b0162 0x2c61cf8830800f) (w 0x1d1a003ca25000d 0x11720f0c007046e 0xb0c556420781e2 0x1bda150c99b046f)) (q (w 0x1e62163c01f0036 0x7c38242ef86a6 0x177443f4349802a 0xa8621d82a0873f) (w 0x189a209c097008d 0x174c16c44eb8642 0x2e1c12a83388a5f 0xc7c357461985b2)))) (q (q (q (w 0x14bc31146278632 0x19ce294853a8a5f 0x19d60d981bf0e4d 0x14fa340c43b15b1) (w 0x2a4062468b8b02 0x88e111892a818b 0x62404c816504a5 0x117a371c32b031a)) (q (w 0x2b403146f78786 0x58c01b4217842e 0x1276304849c806f 0x1aba3adc1630e61) (w 0x6c23cccb870632 0x6c1a440bb8176 0x1f9e14c833c8693 0x85201bc12f006d))) (q (q (w 0x2db417b854b04fa 0x116c15289e69047 0x1c742bd83570b6a 0x1a9435686510d4e) (w 0xb2402a82150d3e 0xbcc17b854b04fa 0xd5e21d847f16da 0x13dc27a84f10f4a)) (q (w 0xda418c0070d8a 0x1df44c0887f895a 0x116a475c1e1000e 0x10ec475803110fe) (w 0x21fe0f080070efa 0x8c43f80090e09 0x13a43d2857b0cba 0x1eb40f087630376))))) (q (q (q (q (w 0xda43fc00709e2 0x22c38281bb09ba 0x6ec3be800902aa 0x13a40f0887f0f72) (w 0x1c3b184f10f5a 0x20c408e812b0212 0x1a8a004c1e10d8a 0x152c13e8215030e)) (q (w 0x1c320893107d2 0x20fc21d847b00a6 0x208a004c009006f 0x3bc02a86510d3e) (w 0x88c34089cf05ee 0x1c3ec8753024e 0x3bc32e418789e2 0xbc54a41e181d2))) (q (q (w 0x1d5c294853b0a6e 0x1c1ab46a38eaa 0x1427b84f509e2 0x2e7419c43578d8a) (w 0x1a2c2a2861d1047 0x1a8e3aa86a30a7e 0xc8c31082590671 0xe9243fc6071063)) (q (w 0xbaa1d2c3090b66 0x2dd41608275076e 0xe9437686e90bb6 0x1a8c29685ff03ee) (w 0x10ec018802f08b6 0x1d142788009000e 0x197434d8879024e 0xd5c09586c50af6)))) (q (q (q (w 0x181c5d086d50e36 0x21fc00284f709ea 0x1a6e2b38754874b 0xe9422f86a386b2) (w 0x2421d857b0cba 0x4ac09386c5000a 0xd5434d43a586ae 0x15ee018865d074e)) (q (w 0xe040408217061d 0x58c4f18721015e 0xeec011818902ce 0x300c5b181b70662) (w 0x10ec2bd845b095a 0x13d427884e90012 0x1b14002818709ee 0x1d7c3a1812b023a))) (q (q (w 0x2061ab8127074a 0xe9c0c3c6a30cb9 0x2044c0845f0786 0x1b141ab81270256) (w 0x13d4004843b000a 0x4ac0c3408189ee 0xe9c1ab82230d8a 0x260422f83430786)) (q (w 0x2421d808101ca 0x18f2040c4f709ea 0x22b457341878b5e 0xd5c00484f1023a) (w 0x2604081090102 0xda040c5290ad9 0x1bcc3ff40098012 0x10c429086d30c8e)))))) (q (q (q (q (q (w 0x117c5b984ad0786 0x6ec57980e51302 0x1f0c08e81270e92 0x13c427a84f706ae) (w 0x1e8c01b876509d2 0x1c21d80090f76 0x85e411863c8013 0x88e322841f0a45)) (q (w 0x301a1abca1f0671 0x13c41a184f709ea 0x15b62d785c6874b 0x3ac079865310ad) (w 0xbca2bdc45f08b6 0x2ec19e469b88f2 0x1e6205dca2f04f6 0x20413dc619063e))) (q (q (w 0x1a7c03a80bb042a 0xefc1e5868d0cc2 0x194c32686510cb2 0x117c2bd80f31806) (w 0xefe16188f5000a 0xefc1d28b9714fd 0x4a427b84f5000a 0xb0c11b869b08fe)) (q (w 0x1a0421d8009000e 0x2416184f10d36 0x2ec13d43a5806e 0xf1c1de80050586) (w 0x13dc1d3807506aa 0x81c00384f109ea 0x1a3432c82a108b6 0x3cc32686610ca6)))) (q (q (q (w 0x11740758005046e 0xdc004843b074a 0x140c1114007944a 0xde278883e8013) (w 0xcc44be4075824e 0x1c1c09787708177 0x88e50f856c840f 0x162211bc27504a5)) (q (w 0x136c00f42758b0e 0x2ecc398427b8996 0x9f431e42a191ae 0x172c1f285c6874b) (w 0xf1e0258b7c877f 0xb1a1e5c4dd1695 0x14ea21dc4c909b2 0xa642b642d585aa))) (q (q (w 0x12ec259888c8af7 0x14ce299845e8b13 0x146a30ccbf70b25 0xfaa330c1ab0822) (w 0x6bc3f44681896a 0x1a6e05580cc8d1b 0x1a8e22f8c0708b9 0x2ada376c5ad1709)) (q (w 0xfac32146f3855e 0x1e660b1818a8c87 0x1e723f4c5e901c5 0x77441947ff8aca) (w 0x20ce0ef85389047 0x22bc3a6483f8a52 0x99c0ff485785be 0x1344272834883ff))))) (q (q (q (q (w 0x21fe15a896084cf 0x18da038c1af00e1 0x31a457c61109a2 0x140c28e48eb883a) (w 0x196431349258832 0x23ee10288fa9257 0x258631986050c7d 0x9ba034c0690299)) (q (w 0x189a4bec62f07a2 0x16a42d549818532 0x10a404d83dc8b53 0x16ae2ce836109ca) (w 0x5b24cdc1d905b1 0x42c48444a7894e 0x26e632289b89213 0x26824dec1b717e5))) (q (q (w 0xbe44a74347868e 0x9d62b78274929f 0x16a24d0c56f17ad 0x8445a645a98ae2) (w 0x1f2e1a287ca937f 0x26b2443c8e3110d 0xcc44474345868a 0x297c3e5488f8bf6)) (q (w 0x13f4264851c8f97 0x16b42d386bc91c7 0x16d656785b48d7b 0x23aa4d6c1dd05b9) (w 0xb2435548eb8156 0x279e0db85229397 0x1da24b7c41912dd 0x77c42b49f1803e)))) (q (q (q (w 0x27e640c86ae90af 0x79416f81e90fad 0x1f5e210851e83cb 0x260619d89810679) (w 0x2ac0d283f50199 0x284e1408252940b 0x189c0b2809d046d 0x45432c8189031a)) (q (w 0x189c0f2409d8046 0x8de014853a83cb 0x166c4f485ed1551 0x28ce03c88368a77) (w 0x1d2e18b83370e95 0x1cc2162c2c505b5 0x217c42a4a518206 0x2bac3e184dd0866))) (q (q (w 0x1cb40938149034e 0x2d5423387a300de 0x40c49c406f8ac2 0x24e6210887a90bf) (w 0x9f44f183bb1119 0x18f41c584f509ee 0x1814308895b0c7e 0xe2e1018759000a)) (q (w 0x15fc3ae857b017d 0xe2c3198b650c8a 0x4a404e88230e42 0x217c42c88f50256) (w 0x1d140028545036e 0xc5c3a185f90eb2 0x1d3c271831f0632 0x13c431f438b800e))))))) (q (q (q (q (q (q (w 0x157c3254a638c0a 0x1d4c531863314ff 0x1d3c2fc831709c6 0x15643aa4a83800e) (w 0x2a0c3a38b191527 0x1d2444187df0716 0x154240406f80de 0xcfa1c5c12b05ea)) (q (w 0x17b44484481855e 0x1f6e0ef87da9507 0x11f254ac1ad0675 0x4940344aad8872) (w 0x49609388c680d3 0x1b14327820b01f1 0x15843d182ab05ee 0x1409380070f9a))) (q (q (w 0x3e603784670aba 0xb0c0ef81d90391 0x5a400f41c9800a 0xdfc20e840083b3) (w 0xec0634ab18156 0xa645be4ab7807e 0xce447a812b0556 0x110423e4ac190b2)) (q (w 0x6dc4b74ac389ea 0x2aac224835f0036 0x1bc07287d308de 0x1d4c26a85f90e8a) (w 0x2b3e00380f90e9e 0x193407bc66d01ed 0xbc16c466d800a 0x2b765778ad98cda)))) (q (q (q (w 0x2b3e07c8acf0e85 0x1b14531838b15b9 0x1d3c037864b0586 0x13c42868749000e) (w 0x2f12037c0f9159e 0x6d437140f98886 0x1be2ae806e8717 0x1ba371c0d30cd9)) (q (w 0xabc3954acf8216 0x2940634add8556 0x1da40dd8af295bf 0x22ce04488b295c7) (w 0x2b8c03e88ad02a9 0x1bc597844b1166 0x1bba459c2fb159e 0x1bbe03788b30216))) (q (q (w 0x2e7c39848b3975e 0x13543b2812f0266 0x1bbe03786ef1166 0x1f7c16c802f1581) (w 0x4a642c81290586 0x2cac2f6854108e5 0x4a418b86330c6a 0x192c08588ad09c6)) (q (w 0x206c2fc80050a8a 0x220c36288228253 0x27ce09589f29167 0x1f0a459c2c31166) (w 0x4a603786ef0252 0x2b0632284d51111 0x15fc3ed4acf8382 0x2b8e324862f1026))))) (q (q (q (q (w 0x215c3de80e51089 0x2bc416f48458bf2 0x1ac44fe47bd8f7a 0x1cdc154864e93fb) (w 0x22cc0a9866d00ee 0x1c8c2af87ad05f6 0xc64271885f013a 0x5040028007062e)) (q (w 0x42c3b7878f102e 0x4ac08e86c500de 0x2b643ef409d90b2 0x22b404e4ad98586) (w 0x2164362812b15b2 0x1bbc0378141000e 0x2b3c037409d8252 0x276094809d0f86))) (q (q (w 0x4a600385610f51 0xaac459864f0cd9 0x1ff400288010252 0x21640958ad90632) (w 0x1ed400381410d8a 0x1fdc3df806f09ba 0x1bc0e08007013a 0x4a6003809d0fee)) (q (w 0x11aa336c2c30fe5 0x1bbe2fc84cd0892 0x1ed6161820d05e9 0x28140ce88d90349) (w 0x11242fa48b38152 0x23660e981d50772 0x17e442285ed15c5 0x24061a98900940b)))) (q (q (q (w 0x2b3e2f6857f08e6 0x281418b86330c6a 0x28162fc885701ca 0x17b42eb81791551) (w 0x13542fc88450fe6 0x2b3c319417983be 0x3940bc831715a6 0x5e626a85f910ae)) (q (w 0x23e242bc5ed08d5 0x23e62fc847301ca 0x1062a1804108e5 0x222459781a711d9) (w 0x106428e447389aa 0x2b3e1dc834e91db 0x2232057c0af0801 0x2c7c3e14ad984fa))) (q (q (w 0x2b96148833c95c7 0x11bc0aa844b1571 0x4bc1a54ae7973e 0x2e7c573846d0266) (w 0x2bbe58f874895cf 0xdea578c1170e91 0x152c13e83e90b6a 0x190445c82f111ba)) (q (w 0x13c4463812b1086 0x2274573412b8b7a 0x2c7c3bf87650e92 0x138c573437b8bf2) (w 0x281457145b58216 0x138c09588130f5a 0x17b41b288f8940b 0x296c41148f98c92)))))) (q (q (q (q (q (w 0xb0c07c82d913e6 0x298c32449f394be 0x94a324ca0509c6 0x23e450242b5856a) (w 0x1926271864915c6 0x1df43b185b50e8d 0xcec0d681a70bf2 0x1c4f9837a91f3)) (q (w 0x6b40d38b0909e2 0x138c18b88f90676 0x13c42fc896086f7 0xe521bdc37b09c6) (w 0x215c31948f9811e 0x83412748578bf2 0x2586536877e849f 0x1024f9c20d1721))) (q (q (w 0x18bc2f585ed06ca 0x1062fc89710afe 0x21143ed85ed14d1 0x10440a45eb8bf2) (w 0x1f0c2f58813013a 0xaac18b8b1f0666 0xdec3d686491036 0x27604e88148083)) (q (w 0x27ca020c4e30081 0x25c404e45eb8b4e 0x1eb440d82ab0afe 0x1f0c324837b05a6) (w 0xdec2718b1f0c6a 0x263c38240418082 0x20f204ec1b513ea 0x20321bdc4e3164a)))) (q (q (q (w 0xcc44cf46498552 0x11b23edc4e3022e 0x20f61b2880d8216 0xd22422c285132d) (w 0x20f24c7c429083a 0x13c4127499f89c6 0x1e740d985b493e7 0x192a502c5f90ef2)) (q (w 0x10628680410256 0xdea2dac5f90b69 0x19d408585f908ea 0xcec18b8a050822) (w 0x145c25685190256 0x11f421c8b0a8257 0x1040498155023a 0x267c09581a70216))) (q (q (w 0xdee0d985b48257 0x1a6a095c4f10255 0x29fc58f45b5883a 0x152c3ab806f0ceb) (w 0x24c4421864108f6 0x4ac020850d09e2 0x7a411b4041824a 0xa429f412b926e)) (q (w 0x541a74237804e 0x1eb459687c288f7 0x5e43aa469b902a 0x2c7a0bcc6450e8e) (w 0x2ab4239499f8c8a 0x49c26a8af709d2 0x5e43a444738c8a 0x10434d89b908e6))))) (q (q (q (q (w 0x205415f87ac82f3 0x2c7c0bc44738082 0x2aa20bcc4730c8a 0x166423984d51506) (w 0x18f20bcc5f902f2 0x17e429d44738b66 0x238c4f1453b89aa 0x238e0bc856a8d37)) (q (w 0x150c31b89870f45 0x3942f885ed05c2 0x2b740de896e930f 0x15fc2ce89710692) (w 0xe8c3778763130e 0x135447183651122 0x1042fc87ad0f6e 0x2ba4c3c2bf02f2))) (q (q (w 0x2be2d283810a06 0x1d5a41ec4d51079 0x2054471883d08ce 0x2ba41ec9870082) (w 0xd3c2e380d50cd2 0xb8408c857f0b3a 0xaac3b9883d0f8e 0x22441d186ef0896)) (q (w 0x20b426a88e306ca 0x261c40a87b10f2a 0x1dba057c04102f2 0x10408cc78f06f6) (w 0x190423c8b6c82f3 0x1bbe2d382e193d6 0x46602081190ea5 0x20f602088ad1581)))) (q (q (q (w 0x216408e810b15e5 0xb82471c041115a 0x1de2170c7cd0fc6 0x6ec0e2833d055e) (w 0x238c170894f034e 0x71608c80af107a 0xb8656081bb0ee1 0x19042e784790a99)) (q (w 0x20942d38b6d0c7a 0x71608c81c505c2 0x14ec21889250d35 0xb8626a86450e86) (w 0x1d5417086ef0eb9 0x25c208cc119038a 0x260c4ec41c5854a 0x1b8208cc119024e))) (q (q (w 0x159c05742e18386 0xdec3b940af8232 0x46605787570f2a 0x2aac224835f0035) (w 0x46229dc7d31146 0x25bc29d411988ce 0x4643e38117036e 0x205426a87950ee6)) (q (w 0x4a4057c041015e 0x192439b41198082 0x1f6c51681b503ae 0x5e43a9806f0ede) (w 0x10602080af0f5a 0x10405786750231 0x18dc4d182ea8083 0x4644cf804082f3)))))))) (q (q (q (q (q (q (q (w 0x5e41ea86368a77 0x2aac2f685f30662 0x46426a85f9165e 0x46408b80410a76) (w 0x7f41b685428083 0x2bc2ac80408233 0xac432b86b28083 0x12dc08287fc815f)) (q (w 0x5e641a86e7095a 0x78a1b6c8331041 0x15c42a741e38116 0x178424243d58ae6) (w 0x192610289a88a77 0x19d627e84c70a3d 0x164a34dc5030fad 0x26ac17a4593878a))) (q (q (w 0xb0c07380ed0c92 0x1f4e10889928ddf 0x9c4135816f008d 0x16841c78393069a) (w 0x17742fb848500c2 0x3840b886330c6a 0x10c4448897c82df 0x17e422484c90c22)) (q (w 0xe3e240880e84d7 0x172a240c4c91695 0x1a4a3ebc80f055e 0x168412287d702de) (w 0x12ac0b886350afe 0xeb413785dd0bc2 0x5be30880070806 0xc5c0b888bb071d)))) (q (q (q (w 0x18440b785f70c66 0x14742188007034e 0x18d20b7c4c90a42 0x100c290817107e2) (w 0x10cc39f873b0b4e 0x22ec4b3851d0862 0x1474219816f0e6a 0x1daa0b7c0070992)) (q (w 0x1204264851d04d6 0xa2c19a416f82de 0x74c0ea85f482e3 0x1efc00387c084d7) (w 0xeb60038708871f 0x643c683f18082 0x1212240c01d0026 0x13fc47644c986fa))) (q (q (w 0x132627f84c88b43 0x1da22fac4ff153d 0x157406a473f8a02 0x13742d047d794de) (w 0x8ec003887a8b43 0x20ce2f885548fb7 0x172241ec603090a 0x2f32451c5a7055a)) (q (w 0x6c00f83b90696 0x1b0621686c110f6 0x5ba431c5dd10c5 0x177429d416f89f6) (w 0x22ee464815a8a77 0x26da464cab30ed1 0x21cc31748e38bca 0x142a317c8e310c6))))) (q (q (q (q (w 0x1296243848b094a 0x142e27985ad0c81 0x960a680250291 0x2dd20f3c1e70a71) (w 0x1aaa29cc3230636 0x33a431cad51486 0x2932439c4350572 0x2a640a4814f0092)) (q (w 0x23b6325863491c7 0x266a492c08f0e59 0x17b44f0494f864a 0xa41a3497d8bca) (w 0x53c231845d0092 0x1342a849838292 0x1546532814d0096 0x261e14b82991469))) (q (q (w 0x1f824cdca370679 0x940a682c90096 0x273c4cd82f305ee 0x17a42f984848097) (w 0xd341a78484933f 0x13d427b8b929347 0xcc4438870a9353 0xcc43854871862e)) (q (w 0x21c4050870913a2 0x21c61a98719062e 0x165e35887130b2d 0x2542389c40b1369) (w 0x1043fb49b58352 0x2fac16f49b7800e 0xe8c56880e50be2 0x188c31084ad0afe)))) (q (q (q (w 0xe3a4f0c3650bfa 0x892502c7c10082 0x28b60ed8a4b04b2 0xbc402680db17c9) (w 0x8344df8bbf05ee 0x7540e88988809b 0x227430082ea81b7 0x74c18b83210efe)) (q (w 0x740098709039e 0xf245c949898032 0x297e58887a0946f 0x2db2433c86709f1) (w 0xff4531c487023a 0x1c641c1855d0b76 0x169443c87a107e2 0x64009801d0496))) (q (q (w 0xe0c06d4a698f2a 0x2e742c688de81b7 0x1c1c19c862112f6 0x262427b84f50ab2) (w 0x1e5c3c1800705da 0x1e84303879510f2 0x4c00e801907e2 0x29b63ca80db0f1a)) (q (w 0x29be23684ad0c49 0x1c3a534ca6914d9 0x77c4bd877d0ad2 0xb7c2e989e10e0e) (w 0x394088873105b6 0x278600c8013003a 0x1c3c2b482bf0e09 0x27843d3870712f6)))))) (q (q (q (q (q (w 0x73c00387091312 0x641f887a10c0e 0x1d145348013003a 0xd4c29a8a6e8f4f) (w 0x341ba86d293c3 0x73424a80d70db6 0x233c29487970f06 0x7a44f085310b1a)) (q (w 0x262438482c311d2 0x39400c801d0026 0x29a452f89890fbe 0x7400987190e12) (w 0x2c1c3d0400d8032 0xd942a1857f1622 0x73c00687930bfa 0x7438c870903aa))) (q (q (w 0x1e3a006c0190026 0x24fc175887109ae 0x1dfc29586010142 0x74c3848447001a) (w 0x4c00e8719039e 0xb24446400d8032 0x124c25d8291053a 0xce4178887907da)) (q (w 0xcc43d082ed119e 0xc5c17c8705041a 0x73c0e982eb05d2 0x3453487970f06) (w 0x4c3bf87450f4e 0x1dfa174c01d0032 0x2cc43c743758212 0x1c3c25684b7034e)))) (q (q (q (w 0xc24467833b09d2 0x64009801d05da 0x1e840e782e3062e 0x244c245449594d2) (w 0x1c14106899506e2 0x17fc383849505f2 0xba42ee85e10bf6 0x4c00e871906ea)) (q (w 0x1dfc3d3800d0032 0x150a174c74514d2 0x7540e783610b3a 0x11341dc43618bee) (w 0x946190825086eb 0xa8a00bc4db002d 0xa8e16180eb01e6 0x29643e589af0c85))) (q (q (w 0x1e0c45486450f1e 0x223224ac3bb0f2e 0x173c306854d07ce 0x1e0c42785a7113e) (w 0x1ac424a879d0f2e 0xc6418f87a10c4e 0x1e5c3ef83170642 0x12561618a8d0776)) (q (w 0x14ae47a82130545 0x3453484950f06 0x12563a287a705d2 0x343c1852b0fbd) (w 0x1d1453487a705d2 0x55c57982fa8a57 0x5742b382fa8c87 0x2c5c1ca818106de))))) (q (q (q (q (w 0x33c06680b307f6 0x640098433011e 0xa3c15780210496 0x100c3ce85a70b92) (w 0x13ec0b7851f0c8a 0x4c53483b911de 0x70426e801d0032 0x255c5d784868167)) (q (w 0x13740e080b309fe 0x1722059c2d308a6 0x169c4d889fb066e 0x9b21fdc7970f06) (w 0x1ffc3838081087e 0x2cb4446877d07f6 0xc7c3588783135e 0x2a34313865b0632))) (q (q (w 0xc843d080b30f1e 0x1e5c1618a69001a 0x1e9c38c84950a56 0x64009801d0e8a) (w 0x3ac027400d85d2 0x361ef800c809f 0x1e841dc88ef0ed1 0x1254174852b0642)) (q (w 0x4c00e87a70e32 0x1172006c00d0032 0xee2059c0eb087e 0x25d2174c5050a0e) (w 0x216c24343fb89a6 0xe1c1ba88fe892b 0x64009801d0aaa 0x1dfa0e8c1d503a2)))) (q (q (q (w 0x223454b8375950a 0x188430f83170972 0x1e5c3c181cf03a6 0x36c1fe879a8a57) (w 0x7417487688da7 0x130a174c0190026 0x171438384ed0b06 0x52401285190a36)) (q (w 0x1df420881ab0ace 0x2e442f580210426 0x121c08e813d132e 0x342d3814105d2) (w 0xdf4369871f0b72 0x1e0c12585bd07be 0x1c645a886170f2e 0x6400e801307e2))) (q (q (w 0x414325826e85d3 0xba41dc84cd0c22 0x14342de8b510bf2 0x7400983f10e32) (w 0x23bc3b041058032 0x7400983f10e32 0x1e0c53e426f8032 0x27ec5b442e98f2e)) (q (w 0x265c01084110356 0x1e4c1b083b906fa 0x1e0c00c8013003a 0x15417443618c2e) (w 0xd844f587131326 0x13a427684f30ec2 0x16e42d3826f113e 0xfc438c824b0b7a))))))) (q (q (q (q (q (q (w 0x151400c801d0026 0x29e43bf426f801a 0x73c0e980e501e2 0x1e0c50e837885d3) (w 0x2a2c2a643618f2e 0x17ec3bf45838a9e 0x1cc2174c0f105d2 0x1c1417481c71632)) (q (w 0xfc42ac87070ac2 0x4c00e826f0f2a 0xff424a45b98032 0x36c2dc87450b76) (w 0x1e2413787950706 0x16f41f88719020a 0x6400e80130496 0x9be54a800c820b))) (q (q (w 0x1a5432b81ad0fcd 0x96c30f81eb0c16 0x1c0778a0d038e 0xbac3008789096e) (w 0x74c3bf826f062e 0x340728797039e 0x4143d085810a5a 0x14fc256895484b7)) (q (w 0x74009870912d2 0x2784298426f8032 0x3c4384826f05ae 0x4143d0858104b6) (w 0x39400c801d0026 0x12c4539425b801a 0x10e441d8509074e 0x168c1dd83d915c2)))) (q (q (q (w 0x1e3438f85430afe 0x2b6c2ac85fd06ca 0x3c407680e70e12 0x64009801d048a) (w 0x1e5c3c181d5039e 0x150a137c0e50f42 0x1e840ea836511a6 0x74c2ff82eb062e)) (q (w 0xbbc49443d9839e 0xc5c1ec8789096e 0x9bc3bf85ff05d6 0x394006825b0f26) (w 0x7540e781d30b7a 0x187a12dc1050f42 0x118c2e883530f0a 0x7540e784b708ba))) (q (q (w 0x1c2408b83d884df 0x4143d085ff04de 0x96c00c801d0026 0x174c30d82da84df) (w 0x101414a852a85df 0x25342d485c50b8e 0x2a5c47e84b105de 0x150c2bf85a30776)) (q (w 0x159c1b2871f0e0a 0x9142de85590bfa 0x1e843c181d5039e 0x9bc398825b020a) (w 0x75600c801d0026 0x1c1428a884b0aa5 0xd742b384050d86 0x118c21e80330d12))))) (q (q (q (q (w 0xc743cb865508ba 0x12dc4908587134e 0x9bc39881d50f12 0x74009825b0f26) (w 0x75608287a10032 0x1c12122c4b71241 0x74009800d121e 0x47c5c1426f8032)) (q (w 0x53c02482370de6 0x343c181ad0292 0x1e8412d81d50b02 0x416137821b020a) (w 0x11b20eac5ed11b1 0x6dc3b0425b89ae 0xc5c190837484df 0x36a1bac1cf03a6))) (q (q (w 0x1774264824b0b76 0x131c29040db8bc2 0x1d842808b4a8497 0x185c32388cf095a) (w 0xabc0d4833e87b3 0x1e3c2de83d8880b 0x159c17e43d9820a 0xb4c2ff89610282)) (q (w 0x1f8224ac3d9062e 0x1f9c091811f046e 0x1e5c3c18149029e 0x172c20189528a13) (w 0x14240d383370ec2 0xc8c18d81050f1e 0x14262c08921095a 0x1e5222cc45911f9)))) (q (q (q (w 0x16f422c8a5301b6 0xbac2c081050f1e 0x73c0e9850901ca 0x4c00e8707062e) (w 0x1e241ec84950032 0x26c21680ce81b7 0x16940e882350462 0x1814427863d0f2a)) (q (w 0x746082878f0386 0x117c28f848312fd 0x9ac21c84330122 0x1e8426e878903a2) (w 0x746082878f0386 0x174424d83e30d45 0x169c427889f0b8a 0x180c31b871f0afe))) (q (q (w 0xecc01081d10bca 0x5043cb878305fa 0x1e3c3d082e909ba 0x4c00e8789020a) (w 0x17ec19889610032 0x36e16980db0f42 0x36c0e8c4d7141d 0x36e00681050f1e)) (q (w 0x11bc4b7835f03a9 0x70c26b876108da 0xbac18b84050042 0x1c3848601022e) (w 0x36c3c681cf03a6 0x64009801d001a 0x242a0e7c1050f1e 0x179c0e741d38c0e)))))) (q (q (q (q (q (w 0x1c24300811709ae 0x1e3c06d878d000e 0x6400e8013020a 0x16f43238b4281b7) (w 0x1e3c3b081bd095a 0x41446784050042 0xfc43d0800d0642 0x7400980db0e62)) (q (w 0x111c46441cf8032 0x1cc419081d283ab 0x6400e801301b6 0x6f426e895281b7) (w 0x1e3c1d980210866 0x340e78719020a 0x1e8400c801d0026 0x254a06dc76101b6))) (q (q (w 0x155438f41058866 0xbdc2d285a70406 0xd44247811d16da 0x73e06d834f069a) (w 0x843b484dd0209 0x22d2118c1a70352 0x278c3b48235826a 0xebc1a683b50462)) (q (w 0x1c7a118c0db0756 0x1c2c0e783090c06 0x122a0e7c73f0462 0x8c606d834f069a) (w 0x116c01882a30eed 0x173c2e88a4508ba 0x227c4278b6d0a22 0x21e43858b110e12)))) (q (q (q (w 0x8c4301871f0b4e 0x2e2c0d689e310b6 0xebc1da8341039e 0x73e23b80db0756) (w 0x140432085c31715 0xf9c1bc423189d2 0x173c357854d0d9e 0x169c44f884f1392)) (q (w 0x8c424786030e3e 0x12c08e81230ed2 0x1c0419e82a50532 0xebc1a683b50682) (w 0x11dc06d834f0756 0x279424541cf839e 0x13a406d834f069a 0x180c44f871e8463))) (q (q (w 0x121a118c4e90462 0x213c2e982f3023a 0x9ae11880db069a 0xd3c1a6885b091d) (w 0x9ac38f429988ee 0x278c11882990c06 0xed41d783ab039e 0x3bc32c41cf81b6)) (q (w 0x135c448423181d2 0x8ec1a780070e12 0xed41d583af039e 0x224c383426b81b6) (w 0x1fb43ed426b84d6 0xd3c1a5826b0e16 0xed41d583af039e 0x16043a6426b81b6))))) (q (q (q (q (w 0x17f407287070533 0xd3c1a5846b08da 0x1c38483f10e16 0xeac1d781cf0476) (w 0x1c7a174c0db076a 0xa6437c855913e6 0x8ec1f8870b01ca 0xebc1358b8b039e)) (q (w 0x9ae06d83b50756 0x1c1c2c081df12d1 0xba4256826b164e 0x1c241f8870b069e) (w 0xebc0e7823b000e 0x9ae06d83b50756 0x2e0a14cc5fd08d5 0x53c0a485510242))) (q (q (w 0x13bc44641218a52 0x12c414d82a705d3 0x198405e85cb0a32 0xba214dc1ab0822) (w 0x146413c84b90962 0xa9e2e285cb0a36 0x2d5c5c180e70241 0x14a452985510256)) (q (w 0xa6c20585610e3e 0xfc43858581152e 0x1c041a081cf0476 0x36c1d583af076a) (w 0xa9a090c26b0e0a 0x1c0409085cb0f0e 0x1c2c2c08a970682 0xebc0e7823b07e2)))) (q (q (q (w 0x48606d83b50756 0xbbc288814308f9 0x16044bd86250ba2 0xc8448d897a8537) (w 0x11b42fc870b01ca 0xd2c14c870708d6 0x13aa14cc0db069e 0x17e4383870b0b02)) (q (w 0xa9e14c84ad0bfa 0x2e2c09083210535 0xeac1d781cf0476 0x159c38380db076a) (w 0xfc4385810b0e42 0xebc1da81cf0476 0x9ac38280db0756 0xd2c23884d708a6))) (q (q (w 0x36c1538299069e 0x73c003823a8243 0x36c1d583af076a 0x1c22090c1210e12) (w 0x4843988007147e 0xeac1a781cf0476 0x36c1da834b075e 0x9ac30083ac84d7)) (q (w 0xeac1d781cf0476 0x48439880db076a 0x73e27f80608243 0x21b211dc4fb00c1) (w 0x2b7a135c5530b5a 0x24ec3f9429980f6 0xa9e0d789508537 0x17ec2f7862905cd))))))))) (q (q (q (q (q (q (q (q (w 0xbbe1558be285d3 0xd461fc83fd090d 0xf6627084cf0029 0x6121f8c2f91651) (w 0x5b206ec0dd01c2 0xc7432443f98946 0x253c07380ed0817 0xb0c17a888311d2)) (q (w 0x145c1f1841485eb 0x13ec34944158a36 0x120e267846e88b3 0x20da12dc10b04b5) (w 0x29446d88b304fe 0x13ae26b851e892b 0x574237803b0fdd 0x70426b825b157e))) (q (q (w 0x210428d403b8216 0x4c4245425b896e 0x15f41be801489df 0xfd41e782c68a13) (w 0x4d43b24511893e 0x14c60838b208a57 0x1d922aac5ad0b11 0x1344163457d8a02)) (q (w 0x297430689628b53 0x16e636586cd0d5a 0x22c409d81391345 0x171e0e185268b77) (w 0x12f613a84bd0c3d 0xdc41c189eb0f8d 0x179e16486488bc3 0x257a30dc13b0ec9)))) (q (q (q (w 0x160a314c4e909e2 0x138423545b98b72 0x198628387648cab 0x121a349c4470909) (w 0x6ac3a4852b8a56 0x1f0c3968bc70357 0x14442018419083a 0xf3c2d483f3140a)) (q (w 0x10644b382c68b53 0x1b3e57687c28d47 0x12b420182c70832 0x14443cd87c1079e) (w 0x1b4c26386ce8da7 0x12b4201879b0f82 0x128424246cf8a22 0x139c30185110706))) (q (q (w 0x1c3e086a30b52 0x12861e786cf0f7e 0xe4628883910a55 0x16a43e783090f99) (w 0x1f0a250c4a10f8e 0x10d4218872d176e 0x100c1c887490942 0x135c3e14391895a)) (q (w 0x1f0400387bf15da 0xe4625684030722 0x1ac05c802b029d 0x2e62c086c68057) (w 0x2a3a250c5a712e5 0x141c16344e7948a 0x13040b745118a0a 0x1cc2295ca050f86))))) (q (q (q (q (w 0x15643f145a98272 0x281447787648d47 0x1b4e09a8b348d9f 0x1f1a36dc5630d45) (w 0x298c1b883830942 0x1f3436d864109d2 0x281236dca050ac6 0x28142f084e914c6)) (q (w 0x178632086db0f8a 0x14dc3d183550119 0x221c4d085610f7e 0x4742e7860d0526) (w 0x1eec42a8a5b0c7e 0x16b42d787c50f92 0x16f450285e10fc6 0x29d43f1408d8db6))) (q (q (w 0x13a42de8a050bc2 0x80c41e4713811a 0x13a4389811d05ee 0x1f8c1c185a5011a) (w 0x23650285bd0bc2 0x265a2f0c08b1571 0xea4428435186a2 0xd8c04f83dc8e27)) (q (w 0x10c421d851c813f 0x2343e687c30982 0xdc451187a287bb 0x15a450283830f8e) (w 0x1d9221dc08d0f9a 0x15f41ee47458a22 0xf7650287c30752 0x14ac1ee85a1058d)))) (q (q (q (w 0x28143e1808d0982 0xa643ad818a87bb 0x924396809b036a 0xcac3cc418b862e) (w 0x6d414c8a810e62 0x62c153872d0136 0x109c3bf84e5013e 0xf7404687cd0b36)) (q (w 0x16a204fc7a30eca 0x2f6a0c5c48713fe 0x8e619382391462 0x8e419f82971701) (w 0x1ab451a86b90e2a 0x8e628c8a5b0d52 0x2343e68569013d 0x27c36782c6813f))) (q (q (w 0x1f1c54e87a2813f 0x121c301811d0ad2 0x10ec50284e90c52 0xa9e1ee808d0f9a) (w 0x1f243dd88b70471 0x27c1ef808d0f8a 0xf7430b86db16f6 0x10ec4cb872d0356)) (q (w 0x23141ee8a05013e 0x28143308765054e 0x296431f41ab813e 0x13444686af0c1a) (w 0x2fec5168a3d132a 0x1f243dd87a3041a 0x10e4040852908ee 0x2343e6855d0f8e)))))) (q (q (q (q (q (w 0x28140d584470f7e 0x1f141ee809f07be 0x2343e685690db6 0x23604289ec8103) (w 0x27e29283910a41 0x6ae077834708b5 0x195211cc38d1645 0x17743b2851106be)) (q (w 0x111c1c2848b090e 0x43c4ce42a78c36 0xa9c08a8a50858f 0xd1e2708744864f) (w 0x27021c8c13b0b51 0x22143a2416b82d6 0x6d43b24347868e 0x122425187e887bb))) (q (q (w 0x1d940c583910a12 0x1dfc15383670e62 0xe420c5c347088e 0x17743b2848906ce) (w 0xd1c223818b08de 0xbdc1648ad88317 0xbb4276887905e6 0x163417684f3054f)) (q (w 0x233c47e811d04be 0x12b424487cf0f8a 0x11b42ee85f90bfa 0x1eec3e1818b08e2) (w 0x135c1a384470f92 0x12ac07083b48317 0x184223850906ce 0x17742ef853b0912)))) (q (q (q (w 0x1dfc0c5846f08da 0x1d92030c347088e 0x1224236836b0722 0x18459c83470bba) (w 0xc9c03084e1088e 0x38626788f080c3 0x2a540c5c2570679 0x6b41a3c04b064f)) (q (w 0xc141318a128723 0x3b4013888284c7 0xa41ad4427926e 0x195c38685908053) (w 0x13141cd84be86b7 0x1fc402087d08877 0x128e00387f68913 0x12fe06d85630f39))) (q (q (w 0x1e72260c1210e1d 0x137c31b40db81b6 0x40408984c0898b 0x10f4259849c8a23) (w 0xfb424988e0893b 0x18fc31e82790b82 0xf2430b8a090672 0xc8446786071536)) (q (w 0x3fc08783ae8a43 0x131c26983488a57 0x16bc4b58538898f 0x2e630380b912f6) (w 0x237a2c8c55d0981 0x233c31082170792 0x181c31184930c0e 0x85e43c82ed07da))))) (q (q (q (q (w 0x7f417382cf0241 0x1dfa2cdc2e30bfe 0x21bc1ba85a18c02 0xc842d045a9952a) (w 0x50c19d437586ea 0x6ae0d584628b43 0x8b65ce8a2f0459 0x5aa2e0c1650345)) (q (w 0x17fc08c416b85a2 0x8ee226823a8233 0x13ba082c1bd0209 0x1124070444d889e) (w 0x113e2fc84c481c3 0x165a262c4210d81 0x180c2dd44ef8ade 0xd6e2b7835a8b2f))) (q (q (w 0x261a2ddc57113f9 0x218a30dcb81047e 0x1415146219422 0x132c27e89e68547) (w 0x195600a84c08c53 0x23a2330c16702c6 0x1ae619288d104ba 0x1aa437886070979)) (q (w 0x1b0625b8622897b 0x182630484930c45 0x53c0a6812303c1 0xcf4152804a8d9f) (w 0x1374198818c854b 0xbfe17f82f28db7 0x191a378c64515a5 0x107e57a851f083e)))) (q (q (q (w 0x1fea387c42d01a9 0x1dca38ac0070082 0x70c262873192a6 0x131638a880909ba) (w 0x13143a2c8ef0ee5 0x2022262c7151012 0x1c3a3a2c0070e8a 0x14043b9470f8842)) (q (w 0x1d1438787308eb7 0x1c40481c309ba 0x1c3e24c88668387 0x20220e1c1c30989) (w 0xf2c3b944c58e2a 0x1cc63ad84c48797 0xecc3ab43cb8796 0x147c06a83f3046a))) (q (q (w 0x13743b981b711de 0x20b426281c30e76 0x3520e1c3cb0c8a 0x13140e184ff09f6) (w 0x1dcc0db80168387 0x21b20e1c1c30e62 0xcfa1e5c3e507c6 0x98c0d143e58642)) (q (w 0x98e4a48163030a 0x1cc63dc80410f51 0x92a038c1ad00e1 0x135c370424b89fa) (w 0x1d6e4a388108e8b 0xaac1108bf90c91 0x1dfe00b85088443 0x21ca315c1670c55))))))) (q (q (q (q (q (q (w 0x22c39e47838132 0x1e8426b8ae68e7b 0x1dec0dd86010222 0x58c32f4785903a) (w 0x4440aa873d0896 0x4d446388108cbf 0x1dec3c2865f023a 0xe456b465f9282)) (q (w 0xb1e3008111058e 0x1d6a39ec1a7067d 0x1d6e32f8803000e 0x1c408894707e1) (w 0xfc6084865f1006 0x20ba3c2c1371681 0xe0c41947879446 0x1694417886b0c06))) (q (q (w 0x24c43208203041a 0xdc41c187868f1b 0x1d6c3c684e9090e 0xfc43dc80071022) (w 0x24aa1f8c65f1006 0x2e7232fc005084e 0x26ac5be87170556 0x123a38bc123000a)) (q (w 0x8c385838d1066 0x80c27485a50e2e 0x2d2452d89c91246 0x273c4dd89c30602) (w 0x20bc301883504ae 0x197c3e7877b023a 0x20d440883910246 0x28bc4e78a95000a)))) (q (q (q (w 0x1c5e09281ad067a 0xdfc00f801b11fd 0x17942f6861112b6 0x19f428d84ad0c66) (w 0x16f44fd89b10c96 0x1ab438e83bb173a 0x854011869f0d4a 0x2724491820316fa)) (q (w 0x1c5c4dd83011692 0x95c4d783170a1a 0x141c881230cbe 0x2a544e7833d145e) (w 0x187a1bfc545035a 0x8b444682750972 0x181c43c831b1246 0x142a2837f045b))) (q (q (w 0xcf412b89af145e 0x8b21bfca95035a 0x95c4d78a2f000a 0xe24519873a845b) (w 0xeec5ce80d5055e 0x1a9438f86ad0e3a 0x2df410a80230d3e 0x2d244e489230406)) (q (w 0x1c5c4dd88ef0602 0x1f1c3d889c3045a 0x26bc09288090ee6 0x48c32f811d04ae) (w 0xcf451780050722 0xdfc0d68a95139e 0xe9c33f826c8047 0x4962ec843d087e))))) (q (q (q (q (w 0x80e2c78bdb11a1 0x8b649287850541 0x1f3a150c0611409 0x1aa44b6437f8102) (w 0x1d940db85268b1f 0x25ac44684b10f86 0x1b1c2b684ad0806 0x2fbc24b8b991432)) (q (w 0x1eec3e486470c0e 0xdfc2c086170b7a 0x6b450345278556 0x197e49a82f28c23) (w 0x27a1b5c36b08d9 0x27e2748765036e 0x25e215ac2b90569 0x8c435742b9836e))) (q (q (w 0xe140478bca8cfb 0x178c31b469f890e 0x13a40db84ea8bc7 0x28143e7876505da) (w 0x26ac15346a580c2 0x19c427687bb0dae 0x1eec4ee8a990f92 0x1f2433884f309da)) (q (w 0x118a153c7bf096e 0x2d6c1e285d9138a 0xa9c30384b704b6 0x181c311861f04be) (w 0x8b2153c7bf096e 0xa9c396874907ba 0x1e8c17d85bd0492 0x8b63e1837f071e)))) (q (q (q (w 0x1f3a153c03106b9 0x1f1404086a310f2 0x1e8c11687cd0a4e 0x1845a787c0845b) (w 0x1f3c11687c300c3 0x1f3a116c22d0542 0x1863e1808100c2 0x16f450c86a30f89)) (q (w 0x1f32150c0810f9e 0x12dc43c82a10ad2 0x2043e780610f7e 0x1a92030c7c3045a) (w 0xbda040c0610862 0x8b61068a231456 0x15f4116855d0f8d 0x2043df80070f82))) (q (q (w 0x2062b487a300c2 0xbb2150c12705ed 0xdfc30b8647013e 0x1422030c08100c2) (w 0xf9c2a640818772 0xd761e18916813f 0xdfe10689ef0c79 0x1fcc313866700e1)) (q (w 0x82c11588fb0586 0x1c60ef82ab044a 0x196c038800304d9 0x202c16187f30c4e) (w 0x1c6155833d11f6 0x6a115c11f1521 0x2ac20e7c23b039e 0xc42c7423b8b4a)))))) (q (q (q (q (q (w 0x183c1648302871f 0xf7600387f88787 0x191445f45278082 0x81e09982068afb) (w 0x1c1c224830701c5 0x2a405286f904a6 0x6763c9819d0156 0x1be4070830b04a5)) (q (w 0x1e4c055819b0152 0x231a070c09b0132 0x25c0bf819d023a 0x26c0ba81b50132) (w 0x13f428186f88337 0x4ec09c8706860f 0x204c0cd88070617 0x67407081a3060e))) (q (q (w 0x25c04d8099036a 0x1be2070c17502fe 0x209a0bfc5070a0a 0x201c293819b969e) (w 0x676183881302fe 0xc5c54a87451025 0x6740cf82070eaa 0x38418283350152)) (q (w 0x25c04d81b502ea 0x30e061840081c3 0xe24143828b00c6 0x59c09d801b034a) (w 0x6d442f81890e0e 0x5fc05480e1012e 0xc2c0cf41758136 0x6d40bf817502ee)))) (q (q (q (w 0x5d605480970136 0x135c4138b4f1025 0xa3c5b0417789c6 0x3320cec90d1712) (w 0x204a182c4210e52 0x17c3aa8305033a 0x6c0c8820700b2 0x2a40bb885f0e0e)) (q (w 0x26c04b80e1036a 0x174061405f82ce 0x18c1f980cc80bb 0xa1c145828100ba) (w 0x59c00d805f034a 0x5dc42f81890e0e 0x38404b809b036a 0x17e0ba88070152))) (q (q (w 0xa32061c4cf1289 0x64c24a80c100b6 0x66a02dc0a9032e 0x16c0c480c189c6) (w 0xc1c4098175100e 0x38406186f907fa 0x16e02f809b036a 0x16c38380c110bd)) (q (w 0x201c02f83071026 0x25c04d81b502ea 0x5ac2db405b81c2 0x5940cf8b4f100e) (w 0x5fc5a7880680bf 0x135c413881300be 0x94c0b2818909c6 0x25c04c879300b6))))) (q (q (q (q (w 0x38406186f90156 0x67a02dc09b036a 0x1840b981b5175e 0x40c38380a5022e) (w 0x201a02fc09700b6 0x18402f817f08ce 0x16c08581170eaa 0x201c1ee805b8136)) (q (w 0xc5202fc09b02fe 0x18540b482d10306 0x29437c82530e0e 0x2643c980ab0152) (w 0x30602f80970136 0x201c18280371025 0x1be4383813b00b2 0x59c0b18253023a))) (q (q (w 0x3040d185c1034a 0x26c04c81b50f26 0x17c02d87f9012e 0x1d5403a8806806f) (w 0x18c40982070276 0x17406683f30842 0x94c0b882870502 0x1c40340598f26)) (q (w 0x934187813b00bb 0x132c28f405980b2 0x6d421980751026 0x1fe403a881300be) (w 0x201c04d86f900b6 0x67c103813b0eaa 0x6d402c86f902ce 0x16c3fc80970136)))) (q (q (q (w 0x16604c803700be 0x58c0cf813900b9 0x1fe40da80590e0e 0x16602f809700b6) (w 0xc3407181810955 0x94c38384510622 0x2a405281950df2 0xdc02c81990156)) (q (w 0x26404d809700be 0x108414c40378f26 0x6dc26584db0df2 0x31c043870680b3) (w 0xdc21080cb04c6 0xc1c26586f90156 0x1643c981b709b6 0x4dc11c4037806e))) (q (q (w 0x16e16585e680b3 0x130202ec07f1575 0x1c401405f81f6 0x2a6452640639022) (w 0x12dc22e40a5896e 0x45408184c08153 0x30e08a885c8183 0x2702063c4fd0c55)) (q (w 0x40c0b1894b0bd2 0x29dc1ec40e18272 0x13040618af90bba 0x30e22389ff01c2) (w 0x104070c0071001 0x59618e8a1681c7 0x11b20b3c1df05e9 0x5a6256861d1202)))))))) (q (q (q (q (q (q (q (w 0x118c01985350e21 0x13020b5c8831242 0x5c6298815500fe 0x238a0b9c4d31109) (w 0x2ba44ac41759472 0x38c41c41778c02 0x1d3c003875082ff 0x202400387fa8303)) (q (w 0x234412e82de8307 0xfc43af4191864a 0x65e284848e832b 0x20120ccc0070ed5) (w 0x149c403419b936e 0x19cc1e28028833b 0xc645bb40299496 0x68e0038804833f))) (q (q (w 0x5a20d2ca591301 0x77c4b4874d01ca 0x81e09d823882d3 0x1ef211cc3230d61) (w 0x12b414d424d83be 0x224c401424d849a 0x71c03042638ff2 0xa061fc8184838f)) (q (w 0xa1e26884e510f5 0x26ca145c905038d 0x2104446428d8226 0xb4626e85c68537) (w 0xb7e00a83d906d5 0xa8a17ac94d1599 0x23d416e82a380a2 0xbc2182c2c310b2)))) (q (q (q (w 0xa8e16182f30546 0x1302183c1350edd 0x68c3fb430b826e 0xbcc02d82f68347) (w 0xc8410e405b800a 0xc2e18588b0861b 0x102a0bbc17700c1 0x22c2187c005064a)) (q (w 0x2852185c30b0262 0x3cc1874311826a 0x1124241430f81d6 0x4260848060862b) (w 0x11ea19ac2490e65 0xdae21284190cd2 0x1d8a1c4c015159d 0x6c32a43d98272))) (q (q (w 0x136c13d84cb07bb 0xf7600f83dc84f7 0x273c22a8a490fc1 0xfce0028a2915ca) (w 0xe221dbc3b700c1 0x16b413a43898036 0xff6279851487f3 0xf72200c0bf05e1)) (q (w 0xf72205c4d109ca 0xf72228c4cd09be 0x1bbc355447b884a 0xb0c002894f0fbe) (w 0x12562c48a188907 0xd46284850706a1 0x182255c1350ec5 0x84c33e44cd92ba))))) (q (q (q (q (w 0x19c36742118422 0xc461be831089a7 0x27fc24381390e09 0x27fc38244df94e2) (w 0x14d600387aa8a4f 0x1d8a1fec3cb07f9 0x169c5b645b78016 0x230a2e3c1270b83)) (q (w 0x14cc497437d86fa 0x14ce07885d70baa 0x1cc22f3c0f11305 0x10442bc45e9800e) (w 0x15643d744119362 0x283c03045798b02 0x187611a87628c2b 0x18208bc11700c1))) (q (q (w 0xc8408b41d183a2 0x1956215857c8c57 0x1ac395898f0139 0xd22333c7a50ca6) (w 0x127e24f86698a0e 0x145a167c2cf00c1 0x287c2e446718962 0x1043fe467d8b5e)) (q (w 0x83415046a3906a 0x1ea403682208d4b 0x1541a288010ff2 0x15742ac85610592) (w 0x197c17982f70d8a 0x49c3fe87d110aa 0x210c2a588dc8443 0x2a0419543459712)))) (q (q (q (w 0x18a443d88a90136 0x1e2421b86450012 0x24e2004c4dd037a 0x119c3a7432b885a) (w 0x24240c78b348daf 0x18428886da831f 0x26c14c818f0dae 0x6f426e869b07ba)) (q (w 0xcac28087f50012 0x6f426e86e109fa 0x63e09b82928013 0x182195c32d00c1) (w 0xb9403041f183e2 0xb9e173806085cb 0x182088c11100c1 0xb8c03042eb85d6))) (q (q (w 0x46e169811a85c7 0x182089c11300c1 0x3f403041018202 0x436086806081fb) (w 0x182196c5fb00c1 0x17fc03045fb8c02 0xbe617c80608bff 0x1820fac1f500c1)) (q (w 0xca403042cd859a 0x7de0fb80608653 0x1820fcc1f900c1 0xb4c17d41fd83fa) (w 0xcc6198806085f7 0x247a300c89500c1 0x262c030469b85a6 0x99613280608daf)))))) (q (q (q (q (q (w 0x182370c9c300c1 0x286c03046f98f3e 0x1c5e49680608e23 0x182254c4a900c1) (w 0x2ba4030471d9592 0x1cb64c880608e53 0x1820e5c1cb00c1 0x284030473194e2)) (q (w 0x1d1659e80608143 0x1823a4cb1f00c1 0x2ec030439f873e 0x1d3644780608177) (w 0x182094c2d30251 0xb4c03741198232 0x190e169864280df 0x1820ffc2d303fd))) (q (q (w 0x144403042d385d2 0x14462cd806085d3 0x1822cdc6db00c1 0xb1c03043f187e2) (w 0x6560ca8060858f 0x182146c28d00c1 0x137c03046db93b6 0xd644608b3680c3)) (q (w 0x295c06b80f686b3 0x2f9c11182f481af 0x290430385811732 0x220c187822681ef) (w 0xbd64d5814a844f 0xc3e26784e107b9 0x27c226fc0ed1359 0x6623adc01b002a)))) (q (q (q (w 0x106423d41998082 0x1d9618b82ea88f7 0x1e1e166832905d5 0x150a11cc31b0471) (w 0x11b42f8810f03fe 0x16f41ee410f88d6 0x29ec56341ff8fae 0x40c39f446b870a)) (q (w 0x1774235817315f2 0x10941af8447150e 0x3fc00683aa8f1b 0x252a07fc141173e) (w 0x26f4081878d027a 0x2a1c2ee846b01fe 0x5cc212835f088e 0x1164040848a81ff))) (q (q (w 0x20626481cf027a 0xe14246898d0035 0x4f60e880ff175e 0x130421889bd0ed1) (w 0x40e0818af9027a 0x4f60ec84fb003d 0x10c44de81d50101 0x73c2ef84c9027a)) (q (w 0x3fc223846f0bba 0x1304081846d06ce 0x177c2368367027a 0x11bc2ee81cf0992) (w 0x20607f84470206 0x20bc40f8a191059 0x20626b808081ff 0x1ea2081c5691001))))) (q (q (q (q (w 0x15743fd8569045a 0x182451b413d8a02 0x26120e7c8cf11a2 0x7462a28879027a) (w 0x1fea0eac5690f51 0x1a943fd41d98aba 0x1fea1b3c7f50aba 0x8863fa85c70442)) (q (w 0x884400836703a9 0xbb44188b7483ab 0x48c4ef42218c0e 0x16cc54a83910472) (w 0xbb443c83e70fee 0x1f443fe8a2303a2 0x1fea0e8c1d508ee 0x4f43fb43678aae))) (q (q (w 0x7441868367038e 0x4f60ea84770f52 0xaec43e808d0e11 0xcf40d48733086e) (w 0x1fec2de85bb145e 0x1fdc0db86071062 0xc6c29081d50dc2 0x8c43c83ed039e)) (q (w 0x1ff43e882ed0436 0x21455b8412811b 0xa34055842103ea 0x41443e827b0e12) (w 0x23440083b30e66 0x14843fb81b70dc2 0x7543e887fd0046 0x412042c7fb0436)))) (q (q (q (w 0x1ccc47e87f7095a 0x98c1d98581038e 0x2143d4813d1002 0x1fe40ea84770c2e) (w 0x2163fd85590ed6 0x2362a2898510f1 0x16f43b581030279 0x5aa042c085011a)) (q (w 0x181c25b846306ba 0x40e140818c811b 0x41603f813702a9 0x4f608380fb0755) (w 0x117423183c50249 0x28c206802a82d7 0x19ac52e865d0562 0x111436c86dd0d66))) (q (q (w 0x28e535888c8057 0xb9a0e8c5a7101d 0x168a0eac3310212 0xb3c17342638c5a) (w 0xa06084815c84f7 0x4b215dc85b02a5 0xbc417b80530596 0x16ec33c820d1446)) (q (w 0x42c59340538d56 0x150c138804686cf 0x6cc008404783f6 0xd3417d81e302ba) (w 0xd941ca83810a56 0x111c34e85e10ace 0x98c1754011897e 0x11c00881fd0232))))))) (q (q (q (q (w 0xe04295834d0746 0x17c42f985fd0752 0x12fc2f08563072a 0xe22008c3650d3a) (w 0x1a74224801109c2 0x14ba008c365101a 0x207208cc1d70642 0x150c08c881115da)) (q (w 0x100c2f080470b46 0x12fc1b58465095a 0x106c2fe83650be2 0x1a7422483cf0712) (w 0x1452023c4470022 0x228c39b41199222 0x78e3d688151036 0x11c1a7889b0232))) (q (q (w 0xe2420d841d0ab2 0x111c2568465079e 0x441b584030bc2 0x203434e8449097e) (w 0x43c227404786ca 0x17f41c4845107a2 0x18da08cc4490bda 0x17b427185fd021e)) (q (w 0x1cd415685ca821f 0x15fc02087ab101e 0x158c08c841d021e 0x100c2238365008e) (w 0x11e2b3869d0022 0x12b42018aed03c5 0x4662d3837e821f 0x43c3d58809101e)))) (w 0xe2420d841d0ab2 0x159c02384a9079e 0x1124223801106d6 0x461b3869d097e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,712789),(4,9335065927772095520852),(5,123709487833223),(6,1335320),(8,15369674905),(10,119860593524869),(11,123709957972128),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,477437642104176665),(18,17593863946245),(20,11953954086056383250441),(21,377482864082491331404900584657306482925553001512281084821499688402950),(27,8412728729034420265060),(29,9003024534996757266585),(30,125355601207437),(32,16980287575),(33,1098999269653364869),(34,108312969494662),(37,3911007005393234894870),(38,255041642875921918515747299332),(39,14647097636781151133702),(41,18611443550924110667645999363486195736),(44,1040449725516685447),(45,477405752508727300),(46,828750303037956231),(47,1080948033208762500),(48,549710365064717908869487427624),(49,138552828133500),(52,391835709717291015),(55,1139537709519003701),(56,529872492695226070266752081944),(58,53332153114649),(64,15101255893),(65,720660063086321797),(66,116556621840409),(70,37783064370525569305378836),(78,62870636630566821218623528),(79,495452590437032015),(80,990910129816936500),(81,20272877111325525395355467232955432992),(82,2535563674273743300080222297292806),(84,563003285440184340),(87,277330607474187983474303238160),(88,16107003945),(89,50583239565331),(90,1040453574143418518),(92,2535581008456939957900914641616937),(93,1139511871801598004),(94,563003284902903825),(95,262474118076930293647676858374),(96,131955690741894),(97,1080985970789752991),(98,53199193144132843315757192),(99,1126023616599310495),(100,7674638250120938897544),(106,1035947774888738918),(107,28110698524368806397255684),(108,155037179535383),(109,1966243),(110,846764701010518156),(111,1031448024155627655),(112,131955623329879),(113,139104327958615),(123,37783101304554911611502645),(124,6308945939),(126,84122639949876),(127,9298240003519321784412),(128,10000425012),(129,56826376431345802895573132),(130,968361891083747463),(132,10268876852),(134,84122639835188),(136,117108257234996),(137,10000310324),(139,14295408692),(140,7584145449),(141,7822104116319625445429),(144,80273342496881),(146,262469283369942666991620341784),(148,1139537705760907317),(149,3726683684792017559557),(158,923326994321678470),(159,8117414159882596286597),(178,68725651234869),(179,309517050082104426002456453142),(180,64379912066941720128299049),(181,2211045117894827650794531774988308),(183,1153060607929049303),(184,8855157815443671122066),(185,123709353992340),(186,262473817284528615862038634516),(187,64987621964039613358063668),(188,1135033014608027745),(191,131949717749847),(192,117661972496408),(193,126458200227942),(195,8188207151),(197,4094009376),(199,1040449725718012039),(200,68723033874452),(202,138546787024920),(203,609133602755144512689226924182),(204,16979837015),(205,139103255052384),(206,139103523487844),(207,46733204037657),(208,67627347927078),(209,123159665344608),(210,279806488991811963850456473632),(213,262471096758649569837196713990),(225,139103657795686),(226,62129655570477),(227,8412152194057900466201),(228,2150150837085292667578302660231172),(229,9335065929424986906676),(230,37782953708079925550268453),(231,309517049897767606699468275772),(232,1080981565763018838),(233,8389533756),(234,9335151480773127905332),(236,132505379061844),(240,15089819494548301324294),(242,1000287592003346619396503273478),(243,486444291670253573),(245,10773132750418941878276),(246,10773348923201055662084),(247,88255274414892394825711620),(248,95119098552372),(250,92919806599220),(251,125905424130100),(252,125905692565556),(255,119860593524838),(256,1026915284316102788),(257,68726255534125),(259,1040449725516734599),(263,382843355748802585),(264,2150190459327278751536607739977749),(266,10847144907794660253702),(267,4612190479866615316540),(270,4026966057),(272,37782842964555741587259438),(273,67077793480751),(275,309517049491786097645614039048),(277,17614360195764927892965315670062587908),(278,122060219932713),(280,14942245541958624911366),(281,13355507753),(282,1013428126947205273),(283,59380405968901),(284,1842040974185308206),(285,8523395674981214068847),(288,118207567093831),(289,1806001728584532012),(290,563009333559468052),(292,6509895697),(293,9445746396066267529375),(294,7858875980883054469161),(295,62129319952425),(296,68725986992181),(297,102266259734690),(301,563003285440143392),(304,1080961229026295973),(306,9445872477611964604468),(307,1139532215585407016),(308,936857587298803845),(309,68727060684848),(310,1252047978764632082),(311,15100829857),(314,309519165997544756919495245870),(317,9002857885865209913396),(320,828750302635163700),(323,1139532215988371540),(324,8191322730618124664967),(325,68913383840948738905677849),(326,954845043612090420),(329,127008023158934),(332,7674566198024459092103),(333,20771337592412197324946041076980236332),(335,68725584339012),(336,5838782489),(337,387356300755009557),(338,4169441578504891342870),(339,1459221259950268437),(346,1085469776657268881),(348,1153045213625295007),(349,55616491349508645069029462),(351,6912925737),(354,32989308690452),(355,7859141721853539688500),(358,12550823988),(359,12013690932),(360,1153060607928959121),(361,9482766002593492795444),(362,3726683693039764267029),(367,981901830580764805),(368,123709958094993),(369,846777896022474804),(370,9002857885867223318580),(371,9002857885867223187508),(372,131951395651636),(373,9002857882567748780084),(374,1024094),(375,68727060471849),(378,14647012045846028025860),(380,101716168220724),(381,12416516149),(383,4094124054),(386,387356300755107864),(387,1008924524299870304),(388,8389533799),(389,72544072572557129944342660),(390,8389042217),(391,131956228137166),(392,118211392823449),(393,1013431976714698905),(394,134155117174932),(403,53329334108185),(404,12685107252),(405,12684992564),(406,16980549684),(407,4058707082415199346758),(408,16980090932),(410,954842292349993001),(416,80273342496835),(418,463924094242054183),(419,3911146629076311285782),(420,981897982156013608),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,539806844529100956085009957009),(427,8187772975),(428,454910295165534213),(429,37480832969673354212917292),(430,68727664648261),(432,49267047950581860596768774),(438,8412201745201760739369),(439,1026937276964839556),(442,117108928127037),(443,68727664844845),(444,1468220762757849094),(445,1139527814586032281),(446,968387732492722311),(447,7382818857),(452,981900731069595794),(453,76472675441733133778714769),(455,262470492258846274375257702421),(460,68727664943149),(462,1013431975909367967),(463,1112492474402766900),(464,3557154857),(465,125908847075476),(466,8187666471),(467,15053020595190753755202),(469,923326993851793540),(470,954843394345042007),(471,932334193106534532),(473,7583506449),(474,986377388634980484),(475,103915527094324),(476,119860593524899),(479,62129655373872),(481,4027015194),(483,252559716987521837668862337028),(485,8389271631),(490,7181492262),(492,968366288996032552),(493,131957302001805),(494,131956026753228),(496,60480052314153),(498,68723033899040),(501,33551491928950896100589612),(503,968383332164452484),(504,138548733771828),(505,37782842955530948468539417),(507,609134207402548785087855706262),(508,309519166071417308204323258414),(509,1153045213960839328),(510,68725987049551),(512,262474118076948309145966411782),(514,62126433706001),(517,139104328851662),(520,18777495616067495222806115129147572228),(521,7231862348606625349765),(522,101553901355201108105232400),(527,9298172445126328705184),(529,8892371093253319286929),(531,29139205824517),(541,1567320846489067604),(550,1108003719121936531),(554,22542136057863),(563,5838905369),(564,720660063086346249),(566,120960574849172),(569,8188125231),(570,1130537661654278292),(573,131956496613585),(576,16980295843),(577,309517048569435383161589932057),(579,122060220711062),(580,68175560081475),(582,123709488226454),(586,20771479608898339994623588610886451244),(587,8389492795),(588,52232909922324),(590,563001636575420442),(591,67405768872782237457965096),(592,7584145478),(593,123159530176599),(594,74357203016031898994720918),(595,1004404982089474194),(597,968366289130283048),(606,170159960956082823346942273597896275738670),(607,1876131),(608,131951194325124),(609,168797668150216573936684183442075429158916),(610,139103657705574),(611,8302030245798761267240),(614,9002857885867223064628),(617,123615801299343533007839239),(623,238718270792998917),(627,56631425908743),(629,1013431976244936864),(631,37480722248663321169739820),(644,981902929958592674),(645,7584096335),(648,69217939977452939333476404),(656,68726322380853),(659,67103315845255772675014696),(664,87971199107205),(665,454917993894682649),(666,117659019157544),(668,309517049860838085356178350126),(669,134705074331846),(680,3800484196624749502471),(681,62128782958640),(682,20771479621279251839931340023090495532),(694,62129655119919),(699,22542538678277),(700,8523152435518272020520),(701,7584186415),(702,9335137992517187403981),(705,12027772588649064611918),(706,68727060930641),(708,2535563671855448907461402672087084),(711,262470492258846274375257702404),(712,127003392000132),(713,13429734148748914237484),(714,13429788193594314162220),(715,8523395679379462021252),(717,9335065899184054960180),(720,32987026743317),(724,959356339216982041),(725,139103590523025),(730,7637744768021773295752),(731,1013428124933742632),(732,18777576767992760172867338799126511682),(733,33854018585804027250196524),(736,7584145430),(737,4169464113549619372064),(742,262472305979671137240172052546),(753,9335178530961013309619),(755,262471096758649569836190138393),(756,92367298945064),(757,62129319518230),(762,1153045214095073440),(765,16443416628),(767,16443547700),(768,1153060609606778932),(772,68725852823612),(776,563003285440167961),(778,120960709206068),(780,277331515939669825596911108140),(781,2271892346101135253292024943034417),(782,8302003215952109576232),(784,1783494178089844768),(786,68726725247036),(787,1819512527668027438),(788,1153045214363517087),(789,117107988602941),(791,77380587570808036982833302),(794,1153060608667254972),(796,382838957232504857),(801,720660063086346293),(804,262463237744544753136515039236),(806,1751936540138848260),(807,26391030702085),(808,1769950938648330244),(809,1787965337157812228),(810,1139543211977195725),(811,1751958533056086060),(812,1823994134176776196),(813,3318039),(815,5839044630),(816,8855365009064680710278),(818,3252489),(819,540404623703455505093457346839885973102598),(820,67405658192317795200655400),(822,55529364168745),(823,3252501),(824,563003286044237856),(825,56631627382820),(826,8302021238599640678559),(829,3726679202636424126496),(830,67077793251375),(831,3350807),(832,2251602510973310830817941712748588),(835,3350811),(836,32040223973969267557703684),(837,563012082606833700),(838,7584096273),(839,76473561164703735578198178),(840,3318049),(841,1108007568553976006),(843,7859069662060277170216),(845,50779496524210751244927001),(847,8191322731717636309137),(848,3252519),(849,68176902283348),(850,56630687637529),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(860,8389042221),(861,118203875909655),(862,4169464099250867585028),(864,563017030140862524),(865,3252549),(866,712723),(867,62129655382057),(868,3099395315889445421062),(870,3252551),(871,15089819494548771119112),(873,968361341327933585),(874,14942340130748496445506),(875,968391031027605556),(877,1098999269653364788),(879,123706333732904),(880,118208171499572),(881,3099161103420054618116),(882,3318097),(883,16912310364),(884,68726054076475),(885,224307217989731),(886,7584014415),(887,8052379075887457743594241323638805),(888,9335137998564702724284),(889,62129655521297),(890,3318109),(891,418881500093194260),(892,134698496589876),(895,3318111),(896,80273342496875),(898,756685010740740136),(899,1026900988382969956),(900,954843394345042004),(901,1134987379439861884),(903,2150173131189781296628164591108116),(904,6936732466622344888372),(905,123160269267102),(906,139103656788055),(907,77380587498732847335899188),(908,963850593599782998),(910,756686660007526440),(911,1035908187637710950),(912,684627416702812184),(913,1008886589873487968),(916,73751743860435316169031732),(918,1031425481684066356),(919,62129789599785),(920,118211795263540),(926,10805018672),(927,8302039254093500825732),(930,140754468692020),(932,140754468642868),(933,626473226745130295438434869281),(934,139100570148916),(941,119860593524894),(946,9002812838873819226164),(947,127008022667411),(948,86871217586308),(955,1918569482702643314692),(959,68010268689594547740885152),(960,8892253978219376681096),(961,1085462628690698376),(962,968375085693083783),(963,1098981124422664244),(965,56631627472937),(968,68725651152941),(973,127008492937429),(986,56628405936150),(1001,60480052568111),(1005,981902380739707084),(1007,4026966036),(1010,1139544860439232708),(1011,7583686688),(1013,9445818456959444811983),(1036,7584071727),(1041,262463237744585285533027155974),(1045,46732801286149),(1048,8389607469),(1051,59847953106111429574983815),(1055,486445391383273513),(1057,770131),(1058,67103020832468479694332049),(1059,936832844864536709),(1060,382835107532316694),(1062,76473561164703736517214302),(1063,8188207207),(1065,1007638),(1066,770070),(1067,9445872497405590012092),(1068,434198),(1069,84122774044758),(1072,8744711522236567945300),(1074,999917328669024391),(1075,262472306053458114634320543810),(1076,7932847631706153353351),(1078,8389509214),(1079,68725986730009),(1082,1098999269653364941),(1083,1139536064882180192),(1084,1024110),(1085,981901280825409620),(1087,72845455265533977341075592),(1088,25994340321629033595977732),(1089,3557064724),(1091,2292162378722577750530310229311524),(1092,1153054010859290784),(1093,9445872508951536042172),(1094,262470492037476332793191841836),(1099,92369782513704),(1100,7896039713597162946600),(1102,84122639433780),(1103,7584145502),(1104,1139531666433941652),(1106,1153060607593439420),(1107,9445872508950931939516),(1108,1153060609002676412),(1109,1108003719927292039),(1110,10805780576),(1111,1139544861982810300),(1112,8523395679379461947524),(1116,770099),(1117,7932928701997742358660),(1118,1013432526134640680),(1125,14295867540),(1126,720660063086346385),(1127,8389361724),(1128,8389492796),(1130,1826938),(1131,101165808427141),(1134,53332153090118),(1136,2271904730338006202848682145497134),(1138,12027628455864977121286),(1139,123709890478204),(1140,4026966052),(1141,7637672709877039988872),(1142,9335133494965008302268),(1143,139102919516319),(1145,7382818854),(1146,434214),(1147,463926291520200745),(1148,936857587298803857),(1150,8389492828),(1153,8389042196),(1154,68725181423641),(1155,7583637536),(1158,6509953049),(1162,68727664771125),(1164,46732801245209),(1166,563000536660877337),(1169,8188076111),(1171,68725651431484),(1173,262463237855265752722788368388),(1176,770086),(1177,3557081110),(1182,61029808136214),(1185,139102516822037),(1191,562979093835259945),(1193,8302025743298779676831),(1197,138004213055654),(1202,69521647356557570065367176),(1203,127008694296791),(1207,1013430876330262687),(1208,62129655570480),(1211,9445818456958974943392),(1214,16846086294),(1217,262471096758649569834780794900),(1218,1080990368634101844),(1223,981899629007347752),(1226,56631627399206),(1227,8781650092015765151889),(1228,86871083065377),(1229,3154378774),(1231,122060220711091),(1232,279807395833728110513388732462),(1234,7583793193),(1236,262472306053471625983361122370),(1237,1787965337627713540),(1239,794715),(1240,123314603042287727034376258),(1242,32988100501521),(1243,139103254085719),(1244,139104395993241),(1245,37480611392548597437677612),(1247,6912614447),(1251,307042076661112988414421516332),(1252,901179),(1253,1783483729977917484),(1254,623977396291208191541576237180),(1255,204819),(1256,563003285440069692),(1257,53332421550148),(1258,53332421550112),(1259,1080994217999442092),(1260,5839044633),(1268,139102516822221),(1271,1007654),(1274,936845490254913669),(1275,121501739794452),(1276,14905478176595635552300),(1277,508960089911697440),(1279,122060220391559),(1280,563012082607071317),(1281,563012082607079492),(1285,68727060865084),(1292,68727060865116),(1295,8187682863),(1296,490945691066671136),(1297,6912786473),(1298,107),(1299,307042983687519092713074475052),(1300,8389091360),(1302,463926289976598566),(1303,401455),(1306,277330608654923736974124138512),(1309,1819512527466668073),(1310,483366),(1312,68726255427661),(1313,8389361723),(1314,56631425687559),(1315,56631627210784),(1316,382828510462550021),(1317,59380540940324),(1319,463924644199129120),(1321,59380540940356),(1322,55531578957860),(1324,14942340134597927993410),(1325,770107),(1326,14610298741271156064322),(1328,1548320),(1330,56631627014151),(1331,6308896847),(1333,67076719501344),(1338,127008492937366),(1339,1108003719927685279),(1348,549493036985049138),(1349,1468220762757849127),(1350,6912622639),(1352,17614360195764927892965315670062546948),(1353,127003794374680),(1354,6510051353),(1356,454914145603756037),(1357,68727664902197),(1360,1153045213557817503),(1361,62129655570512),(1362,68727060881502),(1363,66800826099900788803485832),(1367,563012082606833717),(1370,130298906689604),(1374,118208171401311),(1375,828750302635262087),(1376,1139543211977121952),(1377,6107619350),(1378,756688860038086696),(1381,51682885648409),(1389,125908511531156),(1390,92368641335345),(1391,62870046294216368882516103),(1394,3154452512),(1397,53327991848980),(1399,9445872493553204494360),(1400,959350293513273368),(1403,1153054010859307228),(1405,8117414157133347471493),(1406,53332488675353),(1407,118211392823431),(1410,114905475432480),(1413,139102516822169),(1414,720660062952030231),(1415,53881573187643),(1416,139102651064473),(1417,139102651064468),(1418,2751668241),(1420,55528894308372),(1421,123314344747336099095494722),(1426,72544293960510362747142292),(1429,633901773527669423098173849748),(1430,6912647209),(1433,1108003719927685270),(1435,454892702778163205),(1439,67076786634805),(1442,47833453633555),(1443,74357129229057803179778183),(1444,4094124070),(1447,8389402711),(1449,8187830325),(1450,47830433693704),(1452,5838782483),(1453,563017029335531597),(1455,7584145467),(1458,9335178535360133865660),(1459,62127776063527),(1462,901142),(1464,382851053470777349),(1466,262472003526792244406432153644),(1469,53332622811168),(1470,252559716987521837668862312452),(1473,19948751844240868136501252),(1476,7382769751),(1479,1139532215585275928),(1482,7449518127),(1484,67077793480783),(1486,13503521126143398363185),(1489,1153045214564884640),(1491,1826854),(1495,1237045),(1496,828750302635278483),(1500,382835107062530056),(1503,56628070391816),(1516,10773132750418941878293),(1519,1842030525804879918),(1520,2150175606465360032561456914800686),(1523,68726725238869),(1526,88255311515560969450618884),(1527,8389533741),(1528,508967236401504301),(1530,14905203422929881440260),(1533,454917444138770437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689711 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe22023c4d50335 0x2b6a087c44b0892 0x45c23641e3822e 0x10c427541fb86ca) (w 0x140c0db841e83fb 0xd943d742638ec6 0x11b40eb83530d16 0xf9418b862b0e22)) (q (w 0x17a43a381a9080a 0x10426b826284e3 0xe72131c0810f56 0x98c1a4842b11aa) (w 0x1eac2f486070ec6 0x13f40fe42ad8102 0x7f63b181b7055a 0x1ebc2378aaf0bf5))) (q (q (w 0x11b41d1810f06a6 0x1ec2156c4c702e6 0x14742bc84e9154a 0x131c020864711a2) (w 0x7f43db82ad0c56 0x2043d585e904c6 0x2b74085827086cb 0xab41b284330e56)) (q (w 0x7f43db8263098e 0x7f604087ab0bd2 0x17a40fe8b4f0f59 0x96451480a284c7) (w 0xd5c19f84b90962 0xc844678a9b035a 0x13b433840a38c0e 0x7f405187ac84e3)))) (q (q (q (w 0x19a2051c7b30f4a 0x35c0e641fd8a0a 0xb5206bc2d903d2 0xd4c22980d70bae) (w 0x11bc2fe87af08da 0x1d1c0858447095a 0x23443ef82630f56 0x181c48a83210146)) (q (w 0x1eac27086148147 0x142403040d784c6 0x1eac3be80d703fa 0x1852030c0a304c6) (w 0x98c3d58061099e 0x1ee2030c7630146 0x1a5a051c06109c6 0x10c3b181fd13fe))) (q (q (w 0x17e44f480a31142 0x1eac22380610f72 0x22f43d6404384c6 0x28e18c82c480c3) (w 0xc5c19882a305b5 0x18fc45c86050c6e 0x10c3d480070f72 0xbb43dc85f70b32)) (q (w 0x1ea206bc89f0f6e 0x1ee20e6c0430a6a 0x18e419841e985da 0x18ec42685d3062e) (w 0x7f419383ea83fb 0x1e940d689d516f6 0x7a452d85990bee 0x1ea406b889f0f6e))))) (q (q (q (q (w 0x140457b40d78086 0x1eb40fec6450ec6 0x1edc0e681e901ae 0x44c0c640d7913e) (w 0x95447441cd812e 0x35c2ac87b083d3 0x95607882a281af 0x169c33e8b670341)) (q (w 0x62e0c5833a84c7 0x13a421886df0a3d 0x10c3d484b70f5a 0xa8c18487b68547) (w 0xa8e2ac87b101ae 0x1d1c07286d30e55 0x96c3088463035e 0xf141e086fb09f2))) (q (q (w 0x186435383970736 0x1ea452184770f66 0xc2423987630086 0xa8c31188fd04be) (w 0x1ec406b852d0c0e 0xdc4250425f8ab2 0x18dc2f285ed090a 0x2a2c0d042a38f6e)) (q (w 0x1a9c31e84a10d96 0x17142bd81c507c6 0x1ecc4e482a30afe 0x169c18b847709d2) (w 0x1b2c2c142a38f6e 0x272431e86a70b9e 0x287c13b81a0855b 0x35c2b182a28343)))) (q (q (q (w 0x1ee42fb85590f62 0x1ecc156427784be 0x13ba151c5a708ee 0xe5c1f185c51392) (w 0x154a151c5a70546 0x117216ac3e317e2 0x1b0c2ea845b054e 0x169c2878a5d0b72)) (q (w 0x1eb439e8952854f 0x9642e48403054e 0x11dc3d287b30b16 0x1ea42d382d50ec6) (w 0x18f20e2c1c50086 0x25c41e089c70936 0xa8c13181a107c6 0x6863d285a7038a))) (q (q (w 0x1a7a0e2c64515ed 0x6bc3a3872b026a 0x1eb419d877d035a 0x9dc0d087b7038a) (w 0x35c274852d0ec6 0x97c3dc85590f62 0x35e02187a90a6a 0x68647a805110b1)) (q (w 0x11741de80ef0d11 0xef44c1425988b6 0x1034395425f88c6 0xa3c028809d0356) (w 0x1b8419e82f105e6 0x176412f80f108ae 0x1eac20184f304b2 0x2bf428d89d50a2e)))))) (q (q (q (q (q (w 0x12b429687b30ec6 0x10c3d481ad01ae 0x1b8408287048357 0x4d40d985310212) (w 0x94413387b884b3 0x1eac06b831104b2 0x1d1c02187a9000e 0x1ea20d5c7630356)) (q (w 0xd22131c043000e 0x1eb406b84db0996 0x149c3b142678356 0x1cb413187ab07b2) (w 0x142424684ff133e 0xbf426d84cb04ce 0x98c3d580d70efa 0x1ee213bc1ab0f5a))) (q (q (w 0x10c3d484dd0d36 0x6ac3d680d7095a 0x9a213bc2770e8e 0x1234098870506d2) (w 0x132c13385090832 0x1eac13b80df09b6 0x35c0d587ad04c6 0x1d9446740d78efa)) (q (w 0x235c1ca804505f6 0x267c56287050116 0x13fc432853b0262 0xd242848419091a) (w 0x137426d84cb0f72 0x37e0e0877d095a 0xe4c0d5c9530ec5 0x2b1425581550c3a)))) (q (q (q (w 0x37e2db80df0382 0x4f2131ca010f71 0xd2417d86430f0a 0xc4412887b911de) (w 0x1df43b18259026a 0x10c3d480df0f5a 0x186c48640df912e 0x146c5208a4304a3)) (q (w 0x6b428b84f313aa 0x29942ae87b084b3 0x28d43298067029a 0x1ebc3d287b314ba) (w 0x6b44ea85bd01ae 0x19e27980430f52 0xf0422d85d50a79 0x1c440eb806706aa))) (q (q (w 0x3a412c87b90662 0x145c28d80e501e2 0x1ecc2568a9902ea 0x16f406b87af0f4a) (w 0x1d1c02187a9035a 0x1034033414d81be 0xf40c681b50e56 0x3c407483310e22)) (q (w 0x145c28d87b901ca 0x1ecc12c8a9902ea 0x16f406b87af0f4a 0x37c3a3814d035a) (w 0x942033c0430f52 0x1ecc2878a5b14ce 0x6b44ea85bd0f4a 0x10c3d484b50e8e))))) (q (q (q (q (w 0x2f7c14b890c81d3 0xd6419d804900e6 0x6b40788849029e 0xa3c4e7866684a3) (w 0x5240a78049121a 0x297433282510dc2 0x3a428c84f31636 0x6b425b87b911de)) (q (w 0x37c3a38067096a 0x10c3d480d70f5e 0x9663b187b30f4a 0x6340da84d30e55) (w 0x3bc2618711007a 0x1994128825901ca 0x13cc52e8b1b14c2 0x12dc25a80e90a32))) (q (q (w 0x1e943d989d500ce 0x1ea40d680d70f5e 0x53406f87470086 0x13740fe403d8ec6) (w 0xb9a033c03d0f5a 0x233c38e831705fa 0x1dfc29d899f123a 0x6dc4a984ad0996)) (q (w 0x1df43b185010016 0x37c3a380430f52 0x1ee401e87ad0862 0x16fc525400b80ce) (w 0x1c4436881d70b06 0x260c2f380e503c2 0x27ec3d287b30a36 0x10c3d485290aa2)))) (q (q (q (w 0x1d1c0d680d70f5e 0x62c58789ba807b 0x4740cb833b0872 0x1b540f0814903ca) (w 0x154401e84af1636 0x1df43d98529148e 0x11dc06b87af0f4a 0x6b402187a913f6)) (q (w 0xec41d486170e8e 0x3445c1403d87be 0x2b741578763013a 0x53c024890d051e) (w 0x3c429988490256 0x1ea406b87af0f4a 0x1ab2033c1ad0086 0x198c28c85c507da))) (q (q (w 0x8dc25780730822 0x5240a781750092 0x1424422407393f6 0x13942058261093e) (w 0xcc4595809d0e22 0x3c44c781b50dc2 0x1bcc039872b01ca 0x35c3db87af0efa)) (q (w 0x1d1c286800b0c96 0x1ea43b188ef01be 0x1ce3d987a50086 0x179424f803d0045) (w 0x18d431884e50816 0x37c3a38331065a 0x1434005864b0f6e 0x2c1201ec7b30ec6))))))) (q (q (q (q (q (q (w 0x1e943d98067034a 0x19e02187a913f6 0x19c039857f0079 0x37c3a3800b0f6e) (w 0x1ebc02187a904c6 0x6b400587b701ae 0x1ee201ec0df0e8e 0x1ebc25684dd1432)) (q (w 0x16b443c406781ae 0x1e943d989f90daa 0x9ac43340738f6e 0x1841708add00e6) (w 0xe645f384970976 0x1ea43d287b31432 0xf43d684770086 0x1edc06b87af0b02))) (q (q (w 0x19c3dc86070016 0xf43d6800b0f6e 0x2b740d4833c80c3 0x19e27482e10e56) (w 0x1ec44b3847b0355 0x137436f8067113e 0x1edc01e87ad00c2 0x2e06f87470016)) (q (w 0x18da01ec0f306b1 0x18630285cf156a 0x19e077823117e9 0x10c3d4800b0a69) (w 0x10e26c88a68017 0x2b02004c0090e65 0x275c31940738376 0xe9447a409d8c62)))) (q (q (q (w 0x16c427b832e81a3 0x192c57740d78796 0x47c091864c81bf 0x4ae2b2800a81d3) (w 0x6f43a889b50e69 0x222c18b876d00e6 0x1312039c64509aa 0x15fc1a98a530aba)) (q (w 0x69c53086f110ae 0x191426a88071112 0x2c0398ac08293 0xcf2039c1490aca) (w 0xe9c19d8239143e 0x181c0d780bd04e2 0x5262b1836e817b 0x2a0a6c36f06f9))) (q (q (w 0xff4092414f83ee 0x3f413d4125800a 0x177c2f782e681fb 0x57401c84c082eb) (w 0x1f40054039957e 0x65e0988bb080fb 0x13020d2c7670b21 0xfb42dd41ab8ad2)) (q (w 0x22e40fbc63d03cb 0x161c55141fd8ba6 0x94601786e2846f 0xcac04c80dd0205) (w 0x26643b740dd848e 0x1c940d687368207 0x6a40d78752848f 0x16341ae8a52835f))))) (q (q (q (q (w 0x16c429c81ce84b3 0x181c31e82ed0b66 0x58c0808188839f 0x12b42c288fc8203) (w 0x58e0d384030a46 0xa1a021c6450085 0x8d43ad426189c6 0xeac1da83af069a)) (q (w 0x98e21a88f8846b 0x2c11a82490e45 0xd341a582630042 0x3c436442678982) (w 0x220c08f8123078a 0x77c41f87b511ee 0xb4404a4269838e 0x1c8c322843112ca))) (q (q (w 0x1c7c23b84c104d2 0x8cc390800b0e0e 0x15f204ac00b0e3e 0x204218836f0e7e) (w 0x1c1c04a82690e46 0x1c7c39084770016 0x13042b184c10aba 0x1ac416484e6812b)) (q (w 0x2fec1d3804d06c2 0x14a4516878b132a 0xa7c2b187071482 0x8341a983410e02) (w 0x11dc260855d0e3e 0x2c04087090696 0x340a080950e16 0xd2a026c1ab0696)))) (q (q (q (w 0x25bc1dc423384de 0x1d8425682330cea 0xdd42608431119e 0x1e82119c35f0696) (w 0x13438c82330082 0x13438c83ad0696 0x8ce47b81c6809b 0x154451380670149)) (q (w 0x97429481ad149e 0x69c5278a2680cf 0xc5c231818d096e 0x19c107811b01e2) (w 0x19cc529825d0466 0x1c7c0a0852913a6 0x484260855d001a 0xd2c1a983410e02))) (q (q (w 0xf5c1e983bb0e0e 0x1c24026872306de 0x296c32b4067875a 0x1654513870d09da) (w 0x2941e08a20814b 0x4840d68a47149e 0x97429483410e02 0xd4c38f8a530ce6)) (q (w 0x157402687230e0e 0x182433840a58982 0xcfc15886b50d5a 0x2f40d68a4706ea) (w 0x9742c681ad149e 0x14a4339823314a6 0x48405285910e3e 0xd2c1a983410e02)))))) (q (q (q (q (q (w 0x19c383804d0e46 0xd2a052c34b001a 0x16a4385411b801a 0x46c033834b0082) (w 0x12fc052804d0e46 0x50404a404d8696 0x6ac3858481001a 0xd3c02687e480cf)) (q (w 0x29638585f900ce 0x2943ed81ab04cd 0x19c1d783ab076a 0x1f6c2b480948237) (w 0xebc1d583b5014a 0x130408d870b00ce 0x2562b4800a80cf 0x1222052c5010389))) (q (q (w 0x1c351411b800e 0x6ae218847a831b 0x91a0e2c1170519 0x6fc04141af835e) (w 0x45608a82de8107 0x752107c5fb0db5 0x36c18541d5865a 0x8ce2d987d281b7)) (q (w 0x163a123c57111c1 0xd0c1c7425d8686 0x9a60798b3684cf 0xd5a137c5af07f1) (w 0xdcc06b42718c0e 0x7260ee81c881af 0x93213bc5290aa1 0xadc005416982d2)))) (q (q (q (w 0x7c60f8800a84f7 0x2a143c55b0015 0x157c005428d8ace 0xa7e2b0800a852f) (w 0x2a151c2b30015 0x24c00540918122 0x226044800a8127 0x2a03cc0790015)) (q (w 0x86400541f583ea 0x7ce0f9800a8433 0x2a117c22f0015 0x86c100400b85f2) (w 0xa9e10d82fc8403 0x15aa157c21b0579 0x86c17d42b38436 0xcec12b804a8437))) (q (q (w 0xb24029404b867a 0xade2b184c080a7 0x1c7a15ec0950981 0xaf42608b2d0aba) (w 0x341a7847085a3 0x13408885fb0282 0x3411a42d585a2 0xb541d687190282)) (q (w 0x98c1248020846b 0x13426082350e46 0xaf40a0800d069a 0x865ba863e801b) (w 0x252026ca1f015d 0x13042ae871f045a 0x7f2057c7690a02 0xbcc17b82c904fa))))) (q (q (q (q (w 0x291c329862083fb 0x71c15e423584ee 0x2bc39182d108ee 0x2be15b800d0e42) (w 0x98e05780070e31 0x2fb213bc2970981 0x9c5aa425d84ba 0x3439082d117b2)) (q (w 0x2d5215bc0af0e32 0xadc339802904ce 0x1aa434c86bf04ba 0xb4438083410daa) (w 0x964294820304c6 0x9dc38f80d70c0e 0x1c84057871900ce 0x13d45654029801a))) (q (q (w 0x3439080290882 0x7f2014c0af0e32 0x35e303863d06ee 0x48401481270d4a) (w 0x1c84057871900ce 0x13042b18707001a 0x52c01382dc801b 0x17ec175402981da)) (q (w 0x2be14a856c80cf 0x13cc287867d1119 0x7b2090c6070972 0x195c09686950006) (w 0x189c18c831f0cb6 0xbcc10982db05ba 0xe16182f104aa 0x15e06780570195)))) (q (q (q (w 0x32e3af80410e9d 0x5a203ec07d0019 0x4bc00640cf8b02 0xc84126412f8266) (w 0x3c456d87f68267 0x904250414b81ca 0x156440a4169913e 0x7f600582e283db)) (q (w 0x80e1068ba70459 0x43608681f505c5 0x73a109c08902b9 0x206c2b1881304b2) (w 0x181c40b87d90612 0x11dc0cd881d000e 0x9060e98216839f 0x93600380110fed))) (q (q (w 0x86303858d0041 0x20740e787d90a41 0x91a12cc4770336 0xc6c24b81d30b1a) (w 0x8f6303863d047a 0x18f40e982710b75 0x7f212ec6071062 0xd7429f80b903ae)) (q (w 0x20c411085bb0042 0x206a010c4f70c0e 0x42401085af0aba 0x13dc11e825d062e) (w 0x96431f863d09ea 0x73c40a824d1026 0x207440b87d90c0e 0x220a010c4770336)))))))) (q (q (q (q (q (q (q (w 0xb1205cc0330062 0xf9c23e41cf863a 0x28f451d41fd88fe 0x8f627f87ea8443) (w 0x7c00d80150019 0x5200dc977002b 0x9ca00fc24b0a06 0x7ce0f9809904f6)) (q (w 0x32010c0211009 0x70c41740898112 0x26c05383dc8387 0xbda02bc057019a) (w 0x52053c1430422 0x167c0f942118156 0xefc14d85ca83e7 0x704140424b97ce))) (q (q (w 0x4c00c8262849b 0x249c0544259803a 0x2c12640a9896e 0x9643c4425d8126) (w 0x98e010875284b3 0xb92122c0f10489 0x2dc19e4267859a 0x1420383a70d9e)) (q (w 0x20da05bc40d035a 0xe3410c80790276 0xc7430586c080f3 0x194c0b286aa8433) (w 0x2d1a0b2c0050166 0xbaa138c4c107de 0x9c209fc113027e 0xb3c253425984b2)))) (q (q (q (w 0xa0c1574271859a 0x9de174851084e7 0xa06165843f0bb5 0x3a40a2869503dd) (w 0x193c5aa40e98aee 0x164c312406d80da 0x27420a2c4b713a2 0x253a018c0a90062)) (q (w 0x42417541ef8586 0x51c16081d70ea2 0x83417b82f1044a 0x96c20a4147977e) (w 0x1b943868145066e 0x12dc52186af0cae 0x8c408f8aea828b 0x51212dc0050cb2))) (q (q (w 0x12dc3c882a90522 0x3d4069805a828b 0x105419b80a90062 0x290433786e50516) (w 0x290c35586af0a5a 0x1c1548291028a 0x12dc3c886170dce 0x2a617a86aa8063)) (q (w 0x34e14e8323067d 0x7400980190019 0x28a405e804c8027 0x1e0410880cc8033) (w 0x2e54320401d836a 0x118c05c8650809b 0x68413682550cee 0x2f605982c3000a))))) (q (q (q (q (w 0xe8410e81a11255 0x6cc09a815a819b 0x5162f785e281eb 0x190a108c2790b75) (w 0x14c4006426d8366 0xd4400a4279820a 0xa2e00988ef0b56 0x147a14ac0810ff1)) (q (w 0x2ebc0b4429b8356 0x7ce19981f2853b 0xade210842d0029 0xaf604988d71175) (w 0x14040db88ef0535 0x5bc11e80148537 0x312162c6450caa 0x16bc2aa40c58546))) (q (q (w 0xaf60e082bc859f 0xb4627084cf0029 0xb5618e83250d55 0x4c12942dd9356) (w 0xb7e00983b684a7 0x1422173c013075d 0x4c45842eb8026 0xbe6009868e85eb)) (q (w 0xdea17dc0130715 0x4c2cb42fd8026 0xad600982b48617 0xea09ec0130279) (w 0x4c1f7403b8026 0xc9610d87848027 0xb0c4e7819f1521 0xb9e57f82e6864f)))) (q (q (q (w 0x13b452c89b1046d 0xcae2ef8474846f 0x5c2197c24710d9 0x271c05741938326) (w 0xcce20e8014815f 0x2fa1a0c5630ea9 0x168416d43438342 0x5844d586828693)) (q (w 0x296c18184ed10b2 0x23a401780050c1e 0xbe16182db01ce 0x18ea0b0c2371549) (w 0x120a11bc5ad09e6 0x13144174303805e 0x26004876a8697 0x47e42c811f0199))) (q (q (w 0x2a2057c0af1119 0x1c06540a9839e 0x70e0e18814839f 0xd362b7857306d9) (w 0xd22017c31d005d 0x2a3417981a11256 0x39e07380ed0586 0x3b61618a8d0455)) (q (w 0xce2115c9b71039 0x9420f4c31f03d2 0x240c47481a104aa 0x23d218ec32110b2) (w 0x232c00a431f8686 0x70a1a1c5070a0a 0xf1a1a4c023053e 0xa044998bb90052)))))) (q (q (q (q (q (w 0x1e6c24787fd023a 0x176c21c863b09d2 0x202c16183830c06 0x8fc2b885731052) (w 0x119c00283490aea 0x3c458987fa8053 0x6a4004423f81ca 0x220c0ee811e8013)) (q (w 0x7760028829047e 0x1416184df023d 0x47c2ac834c823f 0xcca0eec02903ba) (w 0x454006423f8852 0x81c53b81390a0a 0x180c22382930f36 0x2c642ac8826822b))) (q (q (w 0x1dec08a880301e2 0x45601481dd105e 0x1bc405811f0051 0x2042014c1150696) (w 0x454014806f88ce 0x456477801c8053 0x7a419d831901d9 0x109c0028a2510b2)) (q (w 0x23ca076c029035a 0x18fa08fc5b30412 0xf341d3860d1512 0xb0c2d88549082e) (w 0x173c04f41dd91ea 0x289431e82ad0c82 0x7740d48426813f 0x10ec04f85a706b6)))) (q (q (q (w 0x1bd405c8b37005a 0x189c5ef86590dca 0x2a344e781a10146 0x7a407388830fbe) (w 0xb623b8a250586 0xb205cc14b1025 0x1bf2016c02901da 0xf9c2c184f90d9a)) (q (w 0x19042e7860d0a9a 0x210a0a5c5b30c7a 0x1bfc22f843d09f2 0x27c35780330b62) (w 0x28940f48919064e 0xce0cf80f10296 0xa40768477005a 0x27c03981d0805b))) (q (q (w 0x66c23381e90fea 0xcf40208008833f 0x66c0cf89bf0296 0x2400380328013) (w 0x1401480ed005a 0x2e8c1fd801e8013 0x2074040806e803f 0xb600480ed1006)) (q (w 0xb400387f10065 0x26004802901da 0x27d4006807b00ad 0x15bc12287fc8053) (w 0x9bc09088fc805b 0xce43c82ed135e 0x2202bc3430185 0x1404061406f90de))))) (q (q (q (q (w 0x3b63b988090ff6 0x52090c29f1029 0x25bc195810f018e 0x2e2063c4d702e6) (w 0x6dc06340b98102 0x394040876d018f 0x2423380f1010a 0x1f640738120821f)) (q (w 0x1be037810f102e 0x1be03789030011 0xcfc3b681a7003d 0x158c40786470556) (w 0x185c1908133100e 0x7e004806f0102 0xb52073c9050109 0x87c47a410f8dde))) (q (q (w 0x7c07340a98152 0x2a448c401f8012 0x3c40c8882b0742 0x59c16e866c81cf) (w 0x43a078c2c309be 0x220a087c303005e 0xe843038b530152 0x2a616184df0d72)) (q (w 0x2a408780b91009 0xe843038b5301e2 0x5e440540b98d72 0x185c05c834d102e) (w 0x205c07387f68173 0x1bbc05440e7800a 0x39c017802d0d56 0x2e400283a10d72)))) (q (q (q (w 0x119c004801f00de 0x7e11f80288013 0x24014c0950eb9 0x8f40218014805b) (w 0x542ee8874805f 0x141c28288ab061e 0x111c02b80c30182 0x29640af849c8087)) (q (w 0x161c35782750d0a 0x34411b80b30486 0x12dc10c86b911fa 0x243ac80050c0e) (w 0x1be0f4809e80af 0xa7c3ab85a7151a 0xb6004802d0586 0x13c400382ed0195))) (q (q (w 0xc2406540a98012 0x2e63ab8009000e 0x2543ae802d053e 0x15c3a7402d8012) (w 0x2cb42ae875680af 0x332060c009005a 0x1458c80eb01e6 0x30e01680090eb2)) (q (w 0x93c3da86bb07c1 0x1564065c7570b4e 0x3043ae80c30eaa 0x1d4c01680810e9e) (w 0x4cc1a040c18012 0x6043a881cf005a 0x2a4a068c0090182 0xb4068875d019e))))))) (q (q (q (q (q (q (w 0x3040c08751039e 0x3443ae80b90012 0x2e600480c10ea2 0x220a060c0090639) (w 0xb40ef84471286 0x220c07580cc819f 0x1d7c067874f007a 0x143aa81df0182)) (q (w 0x243a8802d0eb2 0xf6004875d0ac6 0xf601e80a90171 0x2e43a1804300ad) (w 0x10e01e80090b7a 0x1d440218b130ebd 0x30c3a740438012 0xb458c80e50086))) (q (q (w 0x32c0048a930012 0xb401e80090ea2 0xb417781ce8087 0x26004803d0086) (w 0xb601089b91021 0x240a0831d0385 0x10e14f8808807b 0x2201ec29f0079)) (q (w 0x42c0044057860e 0xb6412882da8153 0x9b205cc0090282 0x3063bd8009175e) (w 0xbb42b783c91351 0xc8400288d1119e 0x32e5a784530187 0x104060c0a90181)))) (q (q (q (w 0x25440740cb8196 0x2a340f4809f0b4e 0x32c067c8090586 0x1c06140cb853e) (w 0x24c2068cb4f0187 0x1282073c4f1068a 0x2004075c89f08f2 0x66c00488591372)) (q (w 0x18c1a5800701ce 0x32e065829f01a2 0x32e065829f019d 0x33e00481410639) (w 0x302068c0cb08ee 0x34406580091622 0x1bc05186808183 0x20bc12a80bd151a))) (q (q (w 0x240a080051006 0x26bc0f482c308ee 0xfaa078c29f0196 0xc64188887b0776) (w 0x1405c876b11de 0x2f843ef40b98012 0x16c405c8255017a 0x5040028a8d00de)) (q (w 0x11dc1618a250012 0x26bc0d0885903d2 0x2af4026406f8196 0x190c06a831f027a) (w 0x6cc18888ef0146 0x1bc3fd877304aa 0x7a442c811d01e2 0xa7c51280090182))))) (q (q (q (q (w 0x11dc06780cb08ee 0x25441c404d8196 0x1fdc4dc880080df 0x11841e48a528173) (w 0xa04306888d06aa 0x189c1348659087e 0x2e43ef80a30006 0x3942d8854900de)) (q (w 0x14321809f053a 0x7a451280c10282 0xf41618a8d11ea 0x22b442c811d0342) (w 0x240658477009a 0x17c321400381a2 0x2201ec0090a62 0x5241ca404d8c86))) (q (q (w 0x13a438985190806 0x3ec0838013090e 0x56c0d3815901ea 0x2a4001821b0012) (w 0x24001821b02b2 0x86c054815880bf 0xaca037c0090006 0x1dec1ca862f0a82)) (q (w 0x145c28c84b70806 0xcd4009848709d2 0x6fc0bd80fb020e 0x56c0d3815901ea) (w 0x1bc001821b0012 0x532009c05f0c96 0x1c4c0d2805f8ab2 0x56407a8107094a)))) (q (q (q (w 0xa4c30180030436 0x4c0048a750706 0x9243934013975e 0x3ec02681b30006) (w 0x3404780090262 0x24009808b00fe 0x1aac0278b188027 0xa4c18c88130fee)) (q (w 0x82c40a821d0ab2 0x23d41d08b2d00ae 0x14009881703d2 0x2ebc0ab40138006) (w 0x4c0e080030436 0xc94001404d8012 0x4c004800d0382 0x2402680fb020e))) (q (q (w 0x1294389805e8027 0x3c09b818f05ea 0x1dea007c3830c06 0x136009876d0082) (w 0x2400982fd1021 0x6cc46b89cc80af 0x2402b80410152 0x136001821b009a)) (q (w 0x136026830d0005 0xc59685570989 0x15e00980630026 0x15c0ce81df0609) (w 0x240a087f5101e 0x13400980630006 0x16ec1f488dc80af 0x2cb452d86411086)))))) (q (q (q (q (q (w 0xe8402b84f103d2 0x4c00480210006 0x89c16b808c80af 0x19240b289330092) (w 0x20ac1d088cf0166 0x202c3fa84b70432 0x8402b81ef000a 0xc009804d0012)) (q (w 0x240108057169e 0xb440740578026 0x131409480130012 0x14340018063165a) (w 0x17e009804d00ae 0x143402f80c3019e 0x12d4057405780ae 0x26bc28580bd0632))) (q (q (w 0x140f48071043a 0x8402b80030282 0x1343fa880b0012 0x49459f405f8026) (w 0x23f40b086eb0b0e 0x86407b86af0d62 0x17c0f78607096e 0x1440587f50742)) (q (w 0x8402b80030282 0x17e009804d0012 0xaac066864f1105 0x13c452d80f90392) (w 0x17c00387fd0742 0xc00480050042 0x8602b8013009a 0x1d2c2078409015d)))) (q (q (q (w 0xa040d886050c1a 0x208c0ce86eb0bee 0x1a4402788831632 0x2f7c31384dd0d56) (w 0x82c10e833d0632 0x2cb447a82ab00c6 0x202c3fa831d03d2 0x15c0048141000a)) (q (w 0x13401083a10a1a 0xf2009c0030026 0x216410d811d00ba 0x243b581bb0006) (w 0x15c00980070b7a 0x32001c04d0042 0x13a4116400980ee 0xfc427180a08027))) (q (q (w 0x113400640218006 0xf63018059070e 0xc286864b0e91 0x2c0a780ba809b) (w 0x78c408404f8006 0x2d7c4dd40578006 0x17e0018a950046 0x1be0d68127068d)) (q (w 0x20e42e082870695 0x15c09384770ac6 0x1af2038c0110ebe 0x27644e782f700aa) (w 0xaac036812716da 0x1c42b1883900db 0x15e008875f00ae 0x5a2038c00303c5))))) (q (q (q (q (w 0x1de2d38b6d023a 0x13203fc00301bd 0x7ea026c0570ac6 0x1c402680470006) (w 0xc3a4404780ae 0xc241438756809b 0x4ac00880470eba 0x22e3c3825280af)) (q (w 0x19a046c26f1059 0xbc411282c103ae 0xc6c10885bb040a 0xafc10b8831062e) (w 0x181c00288790ae2 0x1c43a8409f8006 0x13dc578809e80e3 0x1c402385bd05da))) (q (q (w 0x15643ab40718006 0x44038875d109e 0x4602b80470c0e 0x20c449180191219) (w 0x663038005035a 0x2b9451481f705d9 0x78c40740578c0e 0x241c038c0030ac6)) (q (w 0x2a608b80c68147 0x181c42780ed1029 0x156402385bd08a6 0xa3403880a3035a) (w 0x7f447240718022 0x194c2218b59168a 0x28e09380050d9a 0x28c35585630161)))) (q (q (q (w 0x28a4012806901a6 0x9602381271336 0xc3bc80a91035 0x940d6856300da) (w 0x46146801100e2 0xb42012c2750d8d 0x111c10786e105ce 0x4c17640478006)) (q (w 0x1b42034c7fb0027 0x29141bc812d0cfe 0xbdc2d885470596 0x8341bf8a2305e2) (w 0x28e00180ba80e3 0x23f443c89af0119 0x1a425b8a430026 0x65400880050ab2))) (q (q (w 0x4d414540698006 0x92410187730e76 0x1b840b8408d8ab2 0xc09a81090366) (w 0x4ec03d88688153 0x994157827f0506 0x23bc198801f04ee 0x1d0c0d381af0e9a)) (q (w 0xa9c3ae82ab067a 0x192c1468069011a 0x1a6001850d0ac6 0x23f443c8a4304dd) (w 0x1564404408d896e 0xce418b8147015f 0x1a440782ab067a 0xc2b1828d0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x227c2ac871480d3 0x445a7806301c6 0x1a42b184f108ee 0x1d43fe806e80d3) (w 0x1ec0644075800a 0x1ccc0568435056a 0x7140fc8b1505f2 0x51430982d305ca)) (q (w 0x17fc19886350c6e 0x218440180030022 0x1dac2de852d010a 0x265c19a40ad8022) (w 0xdfc51185a506e2 0x13a43b585570ff6 0xa9c05684ad0a2e 0x50400881ad0256))) (q (q (w 0x200c056826100d2 0x4409582a7010a 0x2e72056c0690282 0xc044e4820d14d6) (w 0xcf419d8a3b0442 0x2c638d81ad144a 0x2b422a8a4904b6 0x1a409585bd035a)) (q (w 0x542838258815b 0x1c5c2f2859d0226 0xcc430088ed114a 0xc00886e111de) (w 0x214401850d0c96 0xc0a780110ed6 0x2a9c142808a8167 0x8fc4cb80ab0b6a)))) (q (q (q (w 0x13940f981b505d6 0x53c2ff88ef0816 0x1ccc27480030122 0x2cc256868d0a2e) (w 0x2144018801035a 0x200448380110ed6 0x22e0d680110fea 0x85403585a70561)) (q (w 0x1a8432986b70d9e 0x29ac52e8a591636 0xc0452d89c91692 0x95c25b84b51376) (w 0x1adc158406b8006 0x2dc0f082311362 0x145c28d84f304be 0x28bc12b812300d6))) (q (q (w 0x2754025833b139e 0x1ae0d68a25067a 0xaac05840ab8116 0x292412d81ad067a) (w 0x6b404580ab08aa 0x1a40028075015a 0xca413340698022 0x42401c40758006)) (q (w 0x3201cc0030176 0xb9203dc07b010e 0xc17140878006 0x2ae00181168117) (w 0xcb2056c00303d5 0xc2fd40b18006 0x2de00182cc8167 0x227205cc0030661))))) (q (q (q (q (w 0xc44c40bb8006 0x30600182de817b 0x992061c0030dad 0xc37040c98006) (w 0x33600186f88197 0x71a067c0031375 0xc26640d18006 0x356001861481a7)) (q (w 0x1cc206fc0030e51 0xc05040e38006 0x3b600187448143 0xe7a078c0030eed) (w 0xc3a640f38006 0x3de001859a81eb 0x5da07cc003058d 0xc0ca40fb8006))) (q (q (w 0x42e00181ca820f 0x442084c0030211 0xc174410f8006 0x44e00181cc8223) (w 0x75208bc0030f0d 0xc00541218006 0x3f600180fc8017 0x5d206ec00301b9)) (q (w 0xc0fa41258006 0x40600181008253 0x432095c00303e1 0xc12e410d8006) (w 0x4ce001824c825b 0x51a033c00300cd 0xc09f413d8006 0x3a600180e8827f)))) (q (q (q (w 0x9c2018c0030061 0x20c00440038006 0x14a004c10902aa 0x16cc2d882f11062) (w 0xf54003860706fe 0x2ec40064083841a 0x17602e88d7025e 0xc8c0f241478376)) (q (w 0x85c17688790636 0x140457d80da8293 0x2e43bc81c1026a 0x156441640db89ba) (w 0x53637b845c8297 0x53e30684930c7d 0x17640a18b5b0e1d 0x520acc2f105ee))) (q (q (w 0x137414d415b9542 0x52c101828c82bf 0x219c197414b8ac6 0x3820b0c4bb0966) (w 0x158c0a5880f0022 0x6dc314815a81c3 0x1a410181ec8297 0x18cc07889f682b7)) (q (w 0x2e430285d110a6 0x41c0ad804e82cb 0x7b2027c0690ea6 0x1a4070804f0612) (w 0x17540a68866809f 0xf842a7849907ce 0x17ac07485a7049e 0x13c14681ed041a)))))) (q (q (q (q (q (w 0x443fb881708ee 0x1a4296800501c2 0x13e03480110346 0x384074c0770385) (w 0x7845b8406980d2 0x13e437d87030ca2 0x18342a683e710ce 0x227c09185cf0ba2)) (q (w 0x169c5b6863d139e 0x1a1c06c82f2829b 0xe9c164831b0786 0x26141bf40d9911a) (w 0xb0409f415b8ff6 0x4c409b82f3001a 0x42426e8155023a 0x1a62ac806882ab))) (q (q (w 0x59e10289ef030d 0x191c2fa801703fd 0x124427480e10b7a 0x69c0b186c704de) (w 0x13a44d2833d0636 0x1443c864705da 0xaac30b804f0b7a 0x1a4303828d109e)) (q (w 0x15640ad401781c2 0x4414680e10b7a 0x1c08c80ae8023 0xa3400b80e10022) (w 0x5e06081848023 0x452027c2b90295 0x1a621a80cb00f6 0xcea057c0130ee5)))) (q (q (q (w 0x5b40c283170206 0xffc1fa8117108e 0x1a4c022803f02a2 0xf41c38b33089a) (w 0x41c057860300b2 0x2cc271831505a2 0x2c061810f088e 0x57201fc7430142)) (q (w 0xf407d80f902fa 0xb4404a80af00b2 0x41c050810f088e 0xfc3a184471616) (w 0xf63b5876d0ef2 0x35201fca250031 0x34401f877b09c6 0xf43b6876b0022))) (q (q (w 0x38c023403d8ede 0x200403881d8807f 0x11e03e8152808b 0x32c08481b30252) (w 0x16600581350146 0xfc40080450129 0x1c42ae8808808b 0x1f63a8880f017a)) (q (w 0x1d4403e81b300b9 0xfc01e4045808a 0x6b4068802a80fb 0x14a4011402b8022) (w 0x296c535802b161e 0x48c12b80cf0c1e 0xcec4e78a2f135e 0x214015c90d0096))))) (q (q (q (q (w 0x1403e87f90ffa 0xf402281ad01a2 0x64015404b8022 0x6b402588071016) (w 0xf4022800501a2 0xfc3fb40198022 0x6601e8019100a 0x3ca015c0d30401)) (q (w 0xf60ab8b3302fa 0x37c006817d0425 0xb4401e81370262 0x28408784470166) (w 0xca01ec00b0186 0xce2c08bef092e 0x1d54019807f020d 0x4400285bd0eb2))) (q (q (w 0x860578020808b 0x111c30183f70169 0x11401e80210142 0x38c00640218032) (w 0x8409b8131007b 0x8600c8045007e 0xfc3ba81690045 0xa92022c01101a2)) (q (w 0xf2025c0050eea 0x474025813b0272 0x8a01ec1ad008a 0x82011c05f0612) (w 0x22010c019007a 0x1ccc09a81b90196 0x8a004c76b0d1a 0x3440d6818b0fce)))) (q (q (q (w 0x1ff4004874f0047 0x2600880190042 0x202c019804d020d 0x202c0118011100e) (w 0x16f432580090fea 0x260088019000a 0x1fdc402803f0edd 0x91c4e440098012)) (q (w 0x1c42ae87728033 0x41a010c779012a 0x8bc0a9402380b2 0xc5c07281b30116) (w 0x187c467892302d6 0x28940118607096e 0x240108135000a 0x3c2019c0290016))) (q (q (w 0x193c17b82290092 0x524491816b040a 0x181c25b861f0062 0x9e2018c071144a) (w 0xf609a80cb0212 0xa64006403f8366 0x2e3c217809b0226 0x23bc0da8423002a)) (q (w 0x1c943ab80cb0172 0xc4083803f0eba 0x84002824900e2 0xf200ac0330012) (w 0x543a9876f115a 0x3c03b8772802b 0x2e408680fd001a 0x26bc04681070162))))))) (q (q (q (q (q (q (w 0x234011400f8016 0x211a007c9af001e 0x3406e801f04e6 0x4144668767047e) (w 0x1c9c3b980ed0212 0xcf40d3868d0b7a 0x23408380a90556 0x16f4325800f0232)) (q (w 0x244d78015000a 0x2743098252801f 0x44058827b0546 0x2e40da80cb003e) (w 0x256a010c74311de 0x32404e82af04fe 0x2e4058801f0706 0xa9c3ab80238022))) (q (q (w 0x41c47780210232 0x1c9404680cb036a 0x1a344d7800f0e86 0x1400a85bd0c96) (w 0x16f4054400f8012 0x54007876f0ea6 0x5625a867a801f 0x14010c0d100d5)) (q (w 0x25440d40338022 0xf6004800f0066 0xfcc39b80691039 0xcf40c5828f0552) (w 0x2dc0158074807f 0x50c02d402b8022 0x29041f6870f01de 0x181c176837710f2)))) (q (q (q (w 0x30401580b1103a 0x10d43c1887f04a6 0x69c0d780cb00f6 0x1401e82a7007e) (w 0x1dbc40d88130282 0x240078a250066 0x198400b402b8022 0x104c47580c506c6)) (q (w 0x340888129012e 0x6d4477801e802f 0x28a4167401f8196 0x7c40e8a1910f2) (w 0x204c19e818b051e 0x441d987370b7a 0x69c0658016803f 0x16f403c8091003e))) (q (q (w 0x5e40a83b30e6e 0x7e06588ef0045 0x16045f7831b0495 0xcf40d3801f103a) (w 0xaac0b382a7134a 0x192c0a08005002e 0x1cdc3b785bd1026 0x53400888150766)) (q (w 0x3c512802b0066 0x272007c0050012 0x2c05181250256 0x5e00880b90212) (w 0x3d4086885b008d 0x7e084800b0172 0xc5c049810d0575 0x7c03186070d82))))) (q (q (q (q (w 0x1db422981090366 0x192a00fc8050016 0x2fec0b288090aba 0x24c42e78051041a) (w 0x7c403863f10aa 0x2c400787510012 0x1c400c40238022 0x62c00a82ab019e)) (q (w 0x1f5419d833d15ca 0x4440389af1016 0x1cbc11d840a802b 0x1574325880f1656) (w 0x2e4058813d1012 0x134417d40198022 0x203c21a887f003a 0x23c00c828f0556))) (q (q (w 0x5428981090372 0x41c01184e909e6 0x1db400f82490e6a 0x3c3a88009100a) (w 0x12dc50c8030802b 0x1f543a8801f002a 0x3c4028009100e 0x20143ea80210022)) (q (w 0x26008800f0012 0x2d3c004400f81ce 0x140c6806e802b 0x41c02080088033) (w 0xd2a00cc0090032 0x2004007801d8aba 0x24003801908ee 0x170c5c4400f802a)))) (q (q (q (w 0x2427881ad121a 0x33c4d2401f801e 0x173c443801703b6 0x142c52d863f135e) (w 0x1ff400f81cf1032 0x1400c80630ff2 0x16f432584f108ee 0x2400380cd001e)) (q (w 0x674413400f8022 0x5400740178022 0x3c1158008801f 0x197c49e80d6802b) (w 0x98c409812716da 0x44004800f08ee 0x175c1794019802a 0xbfc25e835d1406))) (q (q (w 0x11dc13181271586 0x2e6440b87d908a6 0x242c082231416 0x181c00788130032) (w 0x242518011002a 0x21dc0524009801e 0x243b880110a1a 0x209c0088825100e)) (q (w 0x11dc00b400f8022 0x4c04a400f801e 0x444038825001e 0x2400582bc802b) (w 0xbdc0848b0c8033 0xcf411481a700ca 0x640a48291040a 0x20843ee8755002a)))))) (q (q (q (q (q (w 0x660088807001e 0x28bc13e81590679 0xbb41f680090a1a 0x16ea00fc6070c7a) (w 0x143400f81611486 0x20c441087dd002a 0x2431e82ed07da 0x4400786070032)) (q (w 0x440048807052a 0x56005803a801f 0x6604f84f705d9 0x1dc4010c0ab018d) (w 0x3c00480070ff2 0x204039400f8022 0x203c085875c8047 0x543a840238046))) (q (q (w 0xae00480b30102 0x834119805305e1 0xbb443c83ed0ae2 0xc6007860706ee) (w 0x75c05582c100cd 0xc5c102822505e2 0x15c10b8149066e 0x21e42b883770062)) (q (w 0x8c08386070056 0x8e00780050012 0x622015c02d0ea1 0x70401c82c50006) (w 0x2e4090810901ea 0x2400584dd00b2 0x2e4076802e8007 0x6a016c64509ba)))) (q (q (q (w 0x1d7200dc64502de 0x24001802d805a 0xac4074003820e 0x704454801a8057) (w 0x20b200dc6450172 0x24101801b01b6 0xac0838003005a 0x222001c0090a1a)) (q (w 0x7040998289032e 0xbb4274800b0212 0x1db200dc0030012 0x6c0058009028e) (w 0x9c02488808037 0x814114822505e2 0x52406b8291004f 0x289400180050026))) (q (q (w 0xae00d8013801e 0x15c06b8337004d 0x1404182410292 0x2894001860706ee) (w 0xac3fa800f0036 0x6e01480038046 0x6c00180130ea1 0x80c2ae81c28007)) (q (w 0x4e004850d012a 0xbdc51689ab1395 0x83408f8bfb05e2 0x8d200dc0050a52) (w 0x14a407786e9014e 0x524387843d029e 0x143400f8a4101b2 0x15c417683ed0012))))) (q (q (q (q (w 0x181c418800510f2 0x7e001800f139e 0x2400f80810109 0x4e00980238006) (w 0x25400d855d0305 0x2440880730fea 0x4c405800f0006 0x1fd4010876c8007)) (q (w 0x4c0018009003e 0x203c0af87788007 0xc41c80090006 0xe001880f0046) (w 0x1d3a009c201010d 0x6e00480070042 0x2200fc0b30075 0x6c3a14023825a))) (q (q (w 0x276200dc0030046 0x2db415080d70a96 0x8e0018127001e 0x27642a582970695) (w 0x11dc0938b6d05ee 0xa60108008804f 0x6c01180270005 0x11dc15f801c8037)) (q (w 0x64001401d8006 0x9e153810f0033 0x72014c0290e85 0x1d0a013c01b004e) (w 0xa200fc009003e 0x24013801f028e 0x2ec2348228803f 0xc6c108811d040a)))) (q (q (q (w 0x18f406b814909ee 0x1c15f82ed0482 0x3c001860706ee 0x1d3c3fe876b0376) (w 0x240038005003e 0x8c001801b003a 0x52007c01b003a 0x43c059817f0032)) (q (w 0xc00480071002 0x8c3ae4015801e 0x3c001817f002a 0x182007c1190007) (w 0x13a41ca863f06a6 0x216c4be401580f6 0x3dc592803516ca 0x22b405c810902aa))) (q (q (w 0xc2de850d11ce 0x44004876d0162 0x4ba00cc1070e86 0x2c940b88145027e) (w 0x2e426e81090202 0xc2de80090376 0x1d4200dc0110162 0x41c004801b02be)) (q (w 0x124427c40198032 0xcf40d385250356 0x8e4381812d0556 0x16bc2d684e903a6) (w 0x143443c82ed0ae2 0x185c32380090006 0x6e00c80030b7a 0x16bc18d83230929)))))))) (q (q (q (q (q (w 0x1d3c43c88d11732 0x1d543ac80810b02 0xc004801b0ea2 0x4400c8607000a) (w 0x143414f80e88033 0x13a00dc0030012 0xecc3bd87410866 0x642de80090c8e)) (q (w 0x57c3b8401d8006 0x5200fc0110012 0x239c39382e101ea 0x34a00ac0090162) (w 0x54280830b133e 0x241c189670356 0x269418b81c30162 0x3c00e801f0766))) (q (q (w 0xa9c00180090a1a 0x3e00c81410036 0xc6c2c4829f01fd 0x16bc2d6883103a6) (w 0x20404288790ae2 0x185c00285bd0012 0x4400183090c0e 0x148a00ac00f0032)) (q (w 0x1dc439c82b7006e 0x1b1c27c85810922 0x8e40d381630e06 0x15c42d789a5067a) (w 0x21e41d9826b09d2 0x143400a82ab05da 0x185c32380190012 0x4400185bd001e)))) (q (q (q (w 0x1fd40a68042801f 0x24286876d0042 0x202c3ea80190006 0x5140094015801e) (w 0x3456f83db0132 0x3d4219807b0226 0xc2de80b109ba 0x360088009037a)) (q (w 0x1b1c24984950b99 0x9ac5f78a190636 0x34408858105da 0x1db40b389a5062e) (w 0xaac1d982a70e6a 0xc004850d002a 0x201c3ea80190282 0x36008800f1016))) (q (q (w 0x3e32b86950159 0x169c00680eb16d9 0x64c0c440138006 0x137408481010626) (w 0x240dd80030b7a 0xc5c3638403002b 0x6ec02e800b134a 0x73c00481070332)) (q (w 0x6aa00cc00d0006 0x560048015115e 0x6e00686ed0005 0x73c0cc800b028d) (w 0x2e0068009020e 0x2fc5be89a103cd 0x1542d785d70592 0x2b0c5b682f305ee))))) (q (q (q (w 0x46c005812713b2 0x6c3628013031a 0x3423b80170006 0x6642bf80148017) (w 0x41c0e78019062e 0x334005806d134a 0x1e001800d000e 0x3c2eb80010801)) (q (w 0x2dd41ae8a550a6e 0xc6c19185710b5e 0x23f4468887905da 0xc24303800d0b02) (w 0x207a000c0070006 0xc1848001053e 0x92000c011000e 0x269419e831b02c6))) (q (w 0x9ac2d784e909ea 0x4155887905da 0x16f4323800d0012 0x1400386170006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,Z2009,(R u121 Z2982 121)⟩,⟨(R u100 Z177 100),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443⟩,⟨(R u78 Z491 78),(R u21 Z1456 21),Z2415,Z3756⟩,⟨(R u78 Z715 78),(R u100 Z1798 100),Z2764,Z3989⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4142,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),Z1195,(R u101 Z2307 101),Z3501⟩,⟨Z516,(R u32 Z1513 32),(R Z2484 u108 108),Z3866⟩,⟨Z773,(R u37 Z1880 37),Z2802,Z4014⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1057 21),(R u57 Z2076 57),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z391,Z1235,(R Z2353 u14 14),Z3633⟩,⟨Z565,Z1659,(R u116 Z2579 116),Z3916⟩,⟨(R u78 Z816 78),(R u37 Z1908 37),Z2863,Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),(R (R Z2142 u58 58) u170 170),Z3351⟩,⟨(R u65 Z443 65),Z1331,(R u78 Z2373 78),Z3690⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R u116 (R u100 Z2683 100) 116),(R Z3962 u15 15)⟩,⟨Z899,(R u37 Z1959 37),(R u121 Z2933 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4126,(R u1 Z11 1),(R u1 Z11 1)⟩,Z943,Z2021,(R u57 Z3111 57)⟩,⟨Z181,(R u85 Z1169 85),(R Z2219 u108 108),Z3469⟩,⟨(R u78 Z497 78),(R u85 Z1481 85),(R Z2429 u127 127),Z3773⟩,⟨(R u78 Z720 78),Z1809,Z2768,Z3996⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z2050 100),Z3188⟩,⟨Z334,(R u32 Z1199 32),(R u101 Z2322 101),Z3519⟩,⟨(R u27 Z528 27),(R u78 Z1532 78),(R u57 Z2490 57),Z3899⟩,⟨(R u32 Z794 32),(R u101 Z1889 101),Z2812,Z4023⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1064 85),(R u121 Z2096 121),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨Z402,(R u57 (R u27 Z1248 27) 57),Z2358,Z3641⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2607,Z3923⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4044⟩⟩,⟨⟨Z149,(R u85 Z1108 85),Z2161,Z3359⟩,⟨Z463,Z1338,Z2382,Z3697⟩,⟨(R u78 Z651 78),(R u100 Z1754 100),(R u116 (R u100 Z2692 100) 116),(R Z3968 u15 15)⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z2938 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z954 27),Z2031,(R u121 Z3137 121)⟩,⟨(R u100 Z186 100),(R u32 Z1187 32),Z2276,Z3473⟩,⟨Z501,(R u85 Z1488 85),Z2439,Z3816⟩,⟨Z762,(R u116 (R u100 Z1850 100) 116),Z2775,Z4001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u116 Z1033 116),(R u100 Z2054 100),Z3206⟩,⟨(R Z349 u69 69),Z1205,Z2332,Z3525⟩,⟨Z542,(R u78 Z1545 78),Z2548,Z3905⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1895 101),(R u63 Z2823 63),Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1073 85),(R u121 Z2109 121),Z3319⟩,⟨Z406,(R u121 Z1280 121),(R u78 Z2365 78),Z3651⟩,⟨Z597,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u57 Z2924 57),Z4081⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1112 85),(R Z2167 u108 108),Z3417⟩,⟨Z475,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2388 63),Z3742⟩,⟨(R u78 Z700 78),Z1765,(R u37 (R u21 Z2716 21) 37),(R Z3973 u15 15)⟩,⟨Z920,(R Z1983 u167 167),(R u121 Z2942 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u100 Z2042 100),Z3166⟩,⟨(R u78 Z287 78),(R u32 Z1191 32),(R u37 Z2287 37),Z3495⟩,⟨Z505,(R u32 Z1501 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z767,(R u37 Z1874 37),Z2790,Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z2064,Z3210⟩,⟨(R Z375 u136 136),Z1224,Z2343,Z3598⟩,⟨Z551,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z808,(R u101 (R Z1904 u69 69) 101),(R Z2854 u127 127),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1080 21),Z2135,Z3325⟩,⟨(R u1 Z417 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3666⟩,⟨(R Z615 u108 108),Z1732,(R u116 (R u100 Z2676 100) 116),Z3934⟩,⟨Z894,(R u101 Z1939 101),(R u57 Z2928 57),Z4085⟩⟩,⟨⟨Z173,(R u21 Z1133 21),Z2188,Z3425⟩,⟨(R Z484 u14 14),Z1434,(R Z2404 u15 15),Z3750⟩,⟨(R u78 Z708 78),(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),(R Z3977 u15 15)⟩,⟨Z927,(R u101 Z1996 101),(R u121 Z2978 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,Z2011,(R u121 Z3039 121)⟩,⟨Z178,(R u85 Z1158 85),Z2207,Z3445⟩,⟨(R u78 Z492 78),(R (R Z1470 u31 31) u157 157),Z2417,Z3757⟩,⟨(R u78 Z717 78),(R u100 Z1799 100),Z2765,Z3991⟩⟩,⟨⟨⟨Z35,Z4143,Z35,Z35⟩,Z1001,Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 Z1196 32),(R u101 Z2311 101),Z3505⟩,⟨(R u27 Z520 27),(R u32 Z1515 32),Z2485,Z3868⟩,⟨Z774,(R u37 Z1882 37),Z2803,Z4017⟩⟩,⟨⟨(R u65 Z70 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R (R u63 (R (R Z3237 u31 31) u59 59) 63) u191 191)⟩,⟨Z392,(R u57 (R u27 Z1239 27) 57),(R Z2354 u14 14),Z3635⟩,⟨Z566,(R u37 (R u1 Z1666 1) 37),Z2592,(R Z3919 u15 15)⟩,⟨(R u78 Z818 78),(R u37 Z1910 37),Z2869,Z4041⟩⟩,⟨⟨Z139,(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3352⟩,⟨Z455,Z1335,(R u78 Z2374 78),Z3691⟩,⟨(R u78 Z645 78),(R u100 Z1751 100),(R u116 (R u100 Z2685 100) 116),(R Z3963 u15 15)⟩,⟨Z900,(R u37 Z1960 37),(R u121 Z2934 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z944 27),Z2025,(R u57 Z3112 57)⟩,⟨(R u100 Z182 100),(R u85 Z1170 85),(R Z2220 u108 108),Z3470⟩,⟨(R u78 Z498 78),(R u85 Z1482 85),(R Z2432 u127 127),Z3774⟩,⟨(R u78 Z721 78),Z1810,Z2769,Z3997⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4149,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z2051,Z3199⟩,⟨Z335,(R u32 Z1200 32),Z2325,Z3521⟩,⟨(R u27 Z532 27),(R u78 Z1536 78),Z2511,Z3900⟩,⟨Z795,(R u101 Z1890 101),Z2813,Z4024⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1065 85),(R u121 Z2100 121),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨Z403,(R u57 (R u27 Z1251 27) 57),(R u78 Z2359 78),Z3644⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2613,Z3926⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1914 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4045⟩⟩,⟨⟨Z152,(R u85 Z1109 85),(R Z2164 u108 108),Z3385⟩,⟨Z469,Z1339,Z2383,Z3701⟩,⟨Z656,Z1756,(R (R u116 Z2695 116) u124 124),(R Z3970 u15 15)⟩,⟨Z904,(R u37 Z1971 37),(R u121 Z2939 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z956 27),(R Z2033 u36 36),(R u121 Z3138 121)⟩,⟨(R u100 Z187 100),Z1188,(R u37 Z2278 37),Z3475⟩,⟨(R u78 Z502 78),(R u85 Z1493 85),Z2444,Z3817⟩,⟨Z763,(R u100 Z1851 100),Z2776,Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 Z1034 116),(R u100 Z2055 100),Z3207⟩,⟨(R Z352 u69 69),Z1214,Z2335,Z3545⟩,⟨Z543,(R u78 Z1546 78),Z2551,Z3907⟩,⟨(R u78 Z804 78),(R u101 Z1896 101),(R u63 Z2824 63),Z4028⟩⟩,⟨⟨(R u1 Z103 1),(R u85 (R Z1075 u69 69) 85),Z2117,Z3321⟩,⟨(R u1 Z408 1),Z1288,Z2366,Z3661⟩,⟨Z612,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3931⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R u57 Z2925 57),Z4082⟩⟩,⟨⟨(R Z164 u36 36),Z1128,Z2168,Z3418⟩,⟨Z479,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2390 63),Z3746⟩,⟨(R u78 Z702 78),Z1782,(R u37 (R u21 Z2719 21) 37),(R Z3974 u15 15)⟩,⟨Z922,(R u101 Z1985 101),(R u121 Z2944 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u100 Z2043 100),Z3168⟩,⟨(R u78 Z288 78),Z1192,(R u37 Z2290 37),Z3496⟩,⟨Z509,(R u32 Z1504 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨Z768,(R u37 Z1875 37),Z2793,Z4009⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1048 21),(R u57 Z2067 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z376 u136 136),Z1227,Z2346,Z3599⟩,⟨Z556,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z810,Z1905,(R Z2856 u127 127),Z4036⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3326⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3668⟩,⟨(R Z616 u108 108),(R Z1734 u36 36),(R u116 Z2677 116),Z3935⟩,⟨Z896,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u78 Z486 78),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2409,Z3752⟩,⟨(R u78 Z710 78),(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),(R Z3979 u15 15)⟩,⟨Z928,(R u101 Z1997 101),(R u121 Z2979 121),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4124,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),Z2019,Z3105⟩,⟨Z179,(R u85 Z1159 85),(R Z2217 u108 108),Z3446⟩,⟨Z495,(R u85 Z1475 85),Z2421,Z3765⟩,⟨(R u78 Z718 78),(R u100 Z1800 100),Z2766,Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z2048 100),(R (R Z3182 u64 64) u190 190)⟩,⟨Z331,(R u32 Z1197 32),(R u101 Z2313 101),Z3506⟩,⟨Z521,Z1518,(R Z2486 u108 108),Z3895⟩,⟨Z775,(R u37 Z1885 37),Z2806,Z4020⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1061 85),Z2086,Z3304⟩,⟨Z400,(R u57 Z1242 57),(R Z2355 u14 14),Z3637⟩,⟨Z567,(R u37 (R u1 Z1672 1) 37),Z2594,Z3921⟩,⟨Z821,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨Z141,(R u85 Z1106 85),Z2150,Z3353⟩,⟨Z459,Z1336,(R u78 Z2375 78),Z3694⟩,⟨(R u78 Z647 78),(R u100 Z1752 100),(R u116 Z2686 116),(R Z3964 u15 15)⟩,⟨Z901,(R u37 Z1961 37),(R u121 Z2935 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z945 27),Z2026,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z184,Z1180,(R Z2221 u108 108),Z3471⟩,⟨Z499,(R u85 Z1484 85),Z2435,Z3810⟩,⟨(R u78 Z723 78),Z1811,Z2770,Z3998⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4150,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u116 Z1028 116),Z2052,Z3204⟩,⟨Z343,Z1201,Z2329,Z3522⟩,⟨(R Z534 u15 15),(R u78 Z1543 78),Z2541,Z3901⟩,⟨(R u32 Z796 32),(R u101 Z1891 101),(R u63 Z2814 63),Z4025⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1066 85),(R u121 Z2102 121),Z3317⟩,⟨Z404,(R u121 Z1268 121),Z2361,Z3645⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3927⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1931 u166 166),Z2909,Z4046⟩⟩,⟨⟨Z155,(R u85 Z1110 85),(R Z2165 u108 108),Z3412⟩,⟨Z473,Z1340,(R u63 Z2385 63),Z3703⟩,⟨(R Z670 u69 69),Z1758,Z2700,(R Z3971 u15 15)⟩,⟨Z906,(R u37 Z1972 37),(R u121 Z2940 121),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R Z2034 u36 36),(R u121 Z3150 121)⟩,⟨Z188,Z1189,(R u37 Z2281 37),Z3488⟩,⟨(R u78 Z503 78),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨Z764,(R (R u100 Z1866 100) u108 108),Z2777,Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 Z1035 116),(R u100 Z2056 100),Z3208⟩,⟨Z353,Z1218,Z2340,Z3546⟩,⟨Z545,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2560,Z3908⟩,⟨(R u78 Z805 78),(R u101 Z1898 101),Z2829,Z4029⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),Z2124,Z3322⟩,⟨(R u1 Z414 1),Z1296,Z2367,Z3663⟩,⟨(R Z613 u108 108),Z1729,Z2646,Z3932⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u57 Z2926 57),Z4083⟩⟩,⟨⟨(R Z165 u36 36),Z1129,(R Z2169 u108 108),Z3420⟩,⟨(R Z480 u14 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3747⟩,⟨(R u78 Z705 78),Z1784,(R u37 (R u21 Z2720 21) 37),(R Z3975 u15 15)⟩,⟨Z923,(R u101 Z1986 101),(R u121 Z2945 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,(R u100 Z2044 100),Z3178⟩,⟨(R u78 Z290 78),(R u32 Z1193 32),(R Z2299 u173 173),Z3498⟩,⟨Z512,Z1507,(R Z2482 u108 108),Z3825⟩,⟨Z771,(R u37 Z1878 37),Z2796,Z4010⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1050 21),(R u57 Z2070 57),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z378 u136 136),(R Z1230 u96 96),(R Z2351 u14 14),Z3613⟩,⟨(R Z559 u91 91),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3913⟩,⟨Z812,(R u37 Z1906 37),Z2859,Z4037⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3670⟩,⟨(R Z617 u108 108),(R Z1735 u36 36),(R u116 (R u100 Z2679 100) 116),Z3936⟩,⟨Z897,Z1957,(R u121 Z2930 121),Z4087⟩⟩,⟨⟨Z175,(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428⟩,⟨Z488,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2412,Z3753⟩,⟨(R u78 Z713 78),(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨Z929,(R u101 Z1998 101),(R u121 Z2980 121),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4125,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,Z2020,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u100 Z180 100),(R u85 Z1166 85),(R Z2218 u108 108),Z3449⟩,⟨(R u78 Z496 78),(R u85 Z1478 85),Z2426,Z3769⟩,⟨(R u78 Z719 78),Z1808,Z2767,Z3995⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z2049 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z333,Z1198,(R u101 Z2317 101),Z3517⟩,⟨(R u27 Z522 27),(R Z1525 u14 14),(R Z2487 u108 108),(R Z3897 u15 15)⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R u63 Z2811 63),Z4021⟩⟩,⟨⟨Z87,(R u85 Z1062 85),(R u121 Z2093 121),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨Z401,(R u57 Z1245 57),Z2356,Z3639⟩,⟨Z570,(R u37 (R u1 Z1677 1) 37),Z2606,Z3922⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨Z146,(R u85 Z1107 85),Z2152,Z3357⟩,⟨Z462,Z1337,Z2376,Z3696⟩,⟨(R u78 Z648 78),(R u100 Z1753 100),(R u116 (R u100 Z2689 100) 116),(R Z3967 u15 15)⟩,⟨Z902,(R u37 Z1969 37),(R u121 Z2937 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4129,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z2027,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u100 Z185 100),Z1182,Z2222,Z3472⟩,⟨Z500,(R u85 Z1487 85),Z2437,Z3811⟩,⟨Z757,(R u100 Z1845 100),Z2771,Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u116 Z1031 116),Z2053,Z3205⟩,⟨Z344,(R u32 Z1202 32),Z2330,Z3524⟩,⟨Z539,Z1544,Z2547,Z3904⟩,⟨(R u32 Z797 32),(R u101 Z1894 101),(R u63 Z2815 63),Z4026⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1068 85),(R u121 Z2106 121),Z3318⟩,⟨Z405,(R u121 Z1271 121),(R u78 Z2362 78),Z3649⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3929⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R u57 Z2923 57),Z4048⟩⟩,⟨⟨Z158,(R u85 Z1111 85),(R Z2166 u108 108),Z3415⟩,⟨Z474,(R u27 Z1355 27),Z2387,Z3706⟩,⟨(R u78 Z698 78),Z1763,(R u37 (R u21 Z2710 21) 37),(R Z3972 u15 15)⟩,⟨Z908,(R u37 Z1974 37),(R u121 Z2941 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R Z2036 u36 36),Z3158⟩,⟨(R u78 Z284 78),(R u32 Z1190 32),(R u37 Z2284 37),Z3491⟩,⟨(R u78 Z504 78),Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨Z766,(R u37 Z1873 37),Z2778,Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4159,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,Z2057,Z3209⟩,⟨Z372,Z1220,Z2341,Z3550⟩,⟨Z547,(R u32 Z1620 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u78 Z807 78),(R u101 Z1901 101),Z2838,Z4030⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1078 21),Z2126,Z3323⟩,⟨(R u1 Z415 1),Z1305,(R u78 Z2368 78),Z3665⟩,⟨(R Z614 u108 108),Z1730,(R u116 Z2674 116),Z3933⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2927 57),Z4084⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2170,Z3424⟩,⟨(R Z481 u14 14),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2399 63),Z3749⟩,⟨(R u78 Z706 78),Z1785,(R u101 (R u85 Z2736 85) 101),(R Z3976 u15 15)⟩,⟨Z924,(R u101 Z1995 101),(R u121 Z2977 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z291 78),Z1194,(R u101 Z2304 101),Z3500⟩,⟨(R u27 Z515 27),(R u32 Z1511 32),(R Z2483 u108 108),Z3854⟩,⟨Z772,(R u37 Z1879 37),Z2797,Z4013⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1052 21),(R u57 Z2074 57),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z379 u136 136),(R Z1232 u96 96),(R Z2352 u14 14),Z3632⟩,⟨(R Z564 u91 91),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3914⟩,⟨(R u78 Z814 78),(R u37 Z1907 37),Z2862,Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2372,Z3689⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1749 100),(R u116 Z2680 116),Z3938⟩,⟨Z898,Z1958,(R u121 Z2931 121),Z4088⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430⟩,⟨Z489,(R u21 Z1452 21),Z2413,Z3755⟩,⟨(R u78 Z714 78),(R u100 Z1797 100),Z2753,Z3984⟩,⟨Z930,(R u101 Z1999 101),(R u121 Z2981 121),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
