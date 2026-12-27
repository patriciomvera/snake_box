import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 57349) (lf 1482805) (lf 1585320401457250336) (lf 3408231)) (node (lf 927837190414786694) (lf 11732696719070832541742) (lf 139104127590605) (lf 15771861020)) (node (lf 999887088542466190) (lf 6241787981) (lf 69826438225983) (lf 138550679928886)) (node (lf 10920940888539839889416) (lf 104576584825608357357961242) (lf 3391797) (lf 139654889193596))) (node (node (lf 1122437) (lf 101717107974313) (lf 57731139018789) (lf 3359091)) (node (lf 1745053) (lf 581699) (lf 7449976913) (lf 15302156388)) (node (lf 15100813469) (lf 8707854109071898083468) (lf 3187075) (lf 2031811)) (node (lf 1925295) (lf 68725987057693) (lf 3440961) (lf 1925295))) (node (node (lf 11208417415) (lf 12819325083) (lf 13208364209916567142438) (lf 3539325)) (node (lf 12282159239) (lf 8412670172895966150788) (lf 2040023) (lf 117659019165736)) (node (lf 55528894275589) (lf 53331750395921) (lf 3408145) (lf 126458199326806)) (node (lf 15906349229) (lf 139103053717709) (lf 3342667) (lf 15906349229))) (node (node (lf 1187977) (lf 68723570745373) (lf 15638241449) (lf 126453501706256)) (node (lf 14698127515) (lf 127556637982856) (lf 8523833435) (lf 126455917625396)) (node (lf 56628540153895) (lf 186922681647172) (lf 3309863) (lf 16644866148)) (node (lf 3288703017) (lf 123710025162959) (lf 3211615) (lf 3288703017)))) (node (node (node (lf 1335429) (lf 169328347856932) (lf 123710025113761) (lf 3539303)) (node (lf 6493974569610265067656) (lf 17114325167) (lf 1957999) (lf 11274616867)) (node (lf 1318945) (lf 7315497029) (lf 1720444884026638398) (lf 14362001475)) (node (lf 8560118009301034123428) (lf 122060556427418) (lf 3522869) (lf 8560118009301034123428))) (node (node (lf 1613957) (lf 136901614297257) (lf 13134568226422339960868) (lf 3449251)) (node (lf 12147990661) (lf 1630403) (lf 1657385143260282928) (lf 1925283)) (node (lf 319523) (lf 7449747535) (lf 3293443) (lf 17047249022)) (node (lf 4094042157) (lf 105181121531399715726917660) (lf 3547567) (lf 4094042157))) (node (node (lf 1122313) (lf 4094124061) (lf 7047274597) (lf 3441023)) (node (lf 14429642887) (lf 12027664488512300269574) (lf 2089143) (lf 11275165736)) (node (lf 99517145063557) (lf 15101206733) (lf 3211543) (lf 138552827412566)) (node (lf 4228259887) (lf 1826911) (lf 3473749) (lf 4228259887))) (node (node (lf 24740957921293) (lf 139100905971885) (lf 876643) (lf 10940022812)) (node (lf 981886983818403986) (lf 12175328519692063703106) (lf 2072701) (lf 138550545711156)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3457321) (lf 15772467302)) (node (lf 401449) (lf 17114603743) (lf 3473761) (lf 401449)))) (node (node (node (lf 1597575) (lf 1499191) (lf 1013431976714698912) (lf 3285391)) (node (lf 1237139) (lf 1441185969645944864) (lf 8523735119) (lf 12214255651)) (node (lf 6509830161) (lf 14027432133) (lf 141304359002337) (lf 15301640259)) (node (lf 8560118009301034107016) (lf 53332555816989) (lf 3473719) (lf 8560118009301034107016))) (node (node (lf 2617319431) (lf 16711622837) (lf 127558718357668) (lf 3309947)) (node (lf 47832446984211) (lf 55531042021381) (lf 1007699) (lf 16912769148)) (node (lf 1368227) (lf 14027448519) (lf 3449251) (lf 126458065109076)) (node (lf 7315234829) (lf 139103053766869) (lf 3293509) (lf 7315234829))) (node (node (lf 9731907719) (lf 4094074925) (lf 1621353597059760168) (lf 85771570872336)) (node (lf 1515681) (lf 15503909063) (lf 17249018089) (lf 139649252048936)) (node (lf 125906229436549) (lf 1008921229322190992) (lf 3391773) (lf 15033262176)) (node (lf 12819243183) (lf 69825498701911) (lf 3408215) (lf 12819243183))) (node (node (lf 918828891648401540) (lf 1564735) (lf 1941613) (lf 10469531676)) (node (lf 10478164998020239958028) (lf 1695939) (lf 1711436585126035516) (lf 116560447045686)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3195179) (lf 2031723)) (node (lf 97318390276241) (lf 17114587343) (lf 3195235) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 1396146124410372118) (lf 6913040483) (lf 3441009)) (node (lf 1745043) (lf 175926021586976) (lf 110621361574202983892762670) (lf 14362001443)) (node (lf 1319057) (lf 15906480325) (lf 141304291885280) (lf 1925187)) (node (lf 1532077) (lf 68725987057749) (lf 3211583) (lf 1532077))) (node (node (lf 4765048839) (lf 4228341787) (lf 61029808136231) (lf 3416479)) (node (lf 12282159251) (lf 15369674949) (lf 679987) (lf 100066832859176)) (node (lf 29139809902597) (lf 16040714383) (lf 3178761) (lf 138552693194836)) (node (lf 11879686285) (lf 123709890928797) (lf 3195211) (lf 11879686285))) (node (node (lf 11342520453) (lf 8389107757) (lf 16712016103) (lf 116557896908816)) (node (lf 1270064576834273307) (lf 15638077639) (lf 140754200363192) (lf 116560312827956)) (node (lf 1368103) (lf 6107619411) (lf 3178789) (lf 139653010145376)) (node (lf 1450033) (lf 12913288357932669026382) (lf 3539287) (lf 1450033))) (node (node (lf 11745239183) (lf 8523341879) (lf 8389501005) (lf 123155772080156)) (node (lf 10805797015) (lf 1925339) (lf 140754468700348) (lf 126456051843126)) (node (lf 1384489) (lf 1794139) (lf 3326251) (lf 17046683755)) (node (lf 3959857203) (lf 53332555735073) (lf 3424613) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 33538661834789) (lf 1585320401323032608) (lf 3424615)) (node (lf 82209907429028706310520840) (lf 12819325111) (lf 139104127590573) (lf 16644276252)) (node (lf 999903581619568790) (lf 7315529805) (lf 1720444884832075870) (lf 139650191573046)) (node (lf 10920940892388331929608) (lf 14967087323) (lf 3424565) (lf 10920940892388331929608))) (node (node (lf 13221568645) (lf 12416639157) (lf 13134568226422340206660) (lf 3391859)) (node (lf 1482885) (lf 680003) (lf 7449976881) (lf 15435874339)) (node (lf 123705863938193) (lf 1695823) (lf 3195139) (lf 16912449603)) (node (lf 1532067) (lf 68725718556749) (lf 3473729) (lf 1532067))) (node (node (lf 13355901063) (lf 104466222637210) (lf 13208364209366475784230) (lf 3359103)) (node (lf 14429642887) (lf 1630279) (lf 2039991) (lf 123156577386536)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 3457297) (lf 14362173526)) (node (lf 15906218125) (lf 139103053717661) (lf 3375445) (lf 15906218125))) (node (node (lf 11342585993) (lf 95509714816837451367415836) (lf 16712016041) (lf 16644177936)) (node (lf 120409073885339) (lf 127557309087880) (lf 8523833403) (lf 12080472116)) (node (lf 56627600613383) (lf 1531274456545771588) (lf 3375401) (lf 138553766936676)) (node (lf 26941055115281) (lf 15101321431) (lf 3318163) (lf 26941055115281)))) (node (node (node (lf 1597573) (lf 169328817643556) (lf 141302345474257) (lf 3211625)) (node (lf 7674566190327676371080) (lf 1144019321196298414) (lf 8523735143) (lf 11275624488)) (node (lf 2214830097) (lf 5167947789) (lf 14093884496544365527102) (lf 14362894422)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3359031) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 16711622839) (lf 130307766132933) (lf 3187075)) (node (lf 14295670941) (lf 1613893) (lf 1657385142991847472) (lf 2031651)) (node (lf 417827) (lf 6375989319) (lf 3326211) (lf 117661971955796)) (node (lf 3288702989) (lf 123709890978005) (lf 3178821) (lf 3288702989))) (node (node (lf 22541129293831) (lf 8389107771) (lf 57731273498665) (lf 3473791)) (node (lf 1237129) (lf 12027736546106338197510) (lf 1892567) (lf 15771959336)) (node (lf 125906229469349) (lf 14027432081) (lf 3162395) (lf 139652339056726)) (node (lf 7449485359) (lf 53332690034775) (lf 3490133) (lf 7449485359))) (node (node (lf 9887797112474236461060) (lf 139100905906333) (lf 1007723) (lf 92369446043676)) (node (lf 1286173) (lf 1695949) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 88859811084653856798556166) (lf 52232641372183) (lf 3506473) (lf 16644882534)) (node (lf 3288670225) (lf 14967070935) (lf 3490145) (lf 3288670225)))) (node (node (node (lf 1335443) (lf 34638307581975) (lf 1153045214564941984) (lf 3342703)) (node (lf 1269907) (lf 175926021685296) (lf 8523735087) (lf 12215148598)) (node (lf 1319069) (lf 14832771277) (lf 141304358969569) (lf 15302418532)) (node (lf 10994736881380318609442) (lf 68725718605909) (lf 3506487) (lf 10994736881380318609442))) (node (node (lf 4764803079) (lf 16711622825) (lf 1062977070777794724) (lf 3342715)) (node (lf 47832446984199) (lf 11953940561512599404548) (lf 1007667) (lf 17046683683)) (node (lf 1351717) (lf 14966989007) (lf 3514795) (lf 14227955796)) (node (lf 90673421238059478307602444) (lf 139103053766813) (lf 3211591) (lf 90673421238059478307602444))) (node (node (lf 11342520455) (lf 4094074909) (lf 136904835916005) (lf 92368640737296)) (node (lf 1515657) (lf 14430036103) (lf 17249018041) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 3440925) (lf 15772418144)) (node (lf 16040468655) (lf 69825498701903) (lf 3424599) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 4228341815) (lf 8389501029) (lf 13087506460)) (node (lf 14832345243) (lf 1794255) (lf 141304224653501) (lf 117659958689846)) (node (lf 127004935774343) (lf 1540282755446259734) (lf 3244331) (lf 2031851)) (node (lf 97318457409704) (lf 9371954918371161194702) (lf 3342691) (lf 97318457409704)))) (node (node (node (lf 4630585349) (lf 1396149973036613654) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 12147990675) (lf 175925887369248) (lf 140203773255855) (lf 14362632278)) (node (lf 1843361) (lf 15906611405) (lf 141304291852512) (lf 1597547)) (node (lf 1925293) (lf 53332555767837) (lf 3350935) (lf 1925293))) (node (node (lf 11208302727) (lf 8254906427) (lf 13208364209916567371846) (lf 3441021)) (node (lf 1237127) (lf 14295801989) (lf 1666398938913718322) (lf 11274838056)) (node (lf 55528894308389) (lf 1712209) (lf 3326217) (lf 139652204838996)) (node (lf 15906250925) (lf 139103322218701) (lf 3244363) (lf 15906250925))) (node (node (lf 1122437) (lf 8389107741) (lf 15638257833) (lf 117657408552976)) (node (lf 1270064576834265106) (lf 127557309087940) (lf 8523849851) (lf 117659824472116)) (node (lf 30239724216359) (lf 1744981) (lf 3227941) (lf 126459138850916)) (node (lf 26941189333009) (lf 123710025195735) (lf 3391835) (lf 26941189333009))) (node (node (lf 13892722831) (lf 8523341871) (lf 8389500973) (lf 125354795368476)) (node (lf 12819112091) (lf 1053962173398220994) (lf 139104060407996) (lf 12214689846)) (node (lf 26940786663461) (lf 6376104027) (lf 3457325) (lf 17047576702)) (node (lf 3557187603) (lf 1585320401457348688) (lf 3457381) (lf 3557187603))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136125476) (lf 141302345490653) (lf 3457383)) (node (lf 82209907429036952849055752) (lf 17114325179) (lf 1067481769849749676) (lf 138548935098396)) (node (lf 999903581619536014) (lf 5436448781) (lf 1720444884832075838) (lf 14227767363)) (node (lf 10920940892388331913224) (lf 14832853147) (lf 3473717) (lf 10920940892388331913224))) (node (node (lf 1155205) (lf 136901614297269) (lf 13134568226422340206628) (lf 3539315)) (node (lf 1745029) (lf 811075) (lf 1657385143260479568) (lf 15436374118)) (node (lf 15100813457) (lf 5436465223) (lf 3227907) (lf 16913031292)) (node (lf 1925307) (lf 51132995575837) (lf 3506497) (lf 1925307))) (node (node (lf 13356032135) (lf 1548349) (lf 1071984270166769830) (lf 3383707)) (node (lf 14429905047) (lf 56630687948871) (lf 2089191) (lf 125355600674856)) (node (lf 99517413531813) (lf 15101206735) (lf 3391763) (lf 15772336214)) (node (lf 1433647) (lf 139103053652125) (lf 3391829) (lf 1433647))) (node (node (lf 1384585) (lf 139100906021045) (lf 893035) (lf 138548129792016)) (node (lf 14698111123) (lf 127557309071496) (lf 8255135803) (lf 15772057652)) (node (lf 56628540203047) (lf 186923151433796) (lf 3408169) (lf 139653278580836)) (node (lf 401453) (lf 140202833862863) (lf 3375457) (lf 401453)))) (node (node (node (lf 1204359) (lf 12685058213) (lf 141302345375905) (lf 3178861)) (node (lf 7674638256168252850312) (lf 4228358193) (lf 7449927759) (lf 12080021539)) (node (lf 53328528777233) (lf 7315628109) (lf 1153061708313116862) (lf 15033172035)) (node (lf 8560118005452542083208) (lf 53332555817045) (lf 3408183) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 12416622761) (lf 129757943210180) (lf 3219847)) (node (lf 954862087519223940) (lf 55531042086981) (lf 1657384043480219696) (lf 2031779)) (node (lf 811043) (lf 7449731143) (lf 3350935) (lf 123159530176596)) (node (lf 7315267629) (lf 139103322218715) (lf 3227973) (lf 7315267629))) (node (node (lf 22541129293829) (lf 68723570860085) (lf 7047274537) (lf 3506559)) (node (lf 1515671) (lf 14430101703) (lf 1892535) (lf 16644374568)) (node (lf 125905424130181) (lf 123709085556881) (lf 3277083) (lf 125359358771296)) (node (lf 7449468967) (lf 69825498701915) (lf 3539285) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 851282596235411612) (lf 1941739) (lf 98966515908636)) (node (lf 51131384602653) (lf 1679555) (lf 1711436586065690684) (lf 12214362166)) (node (lf 100617059377319) (lf 1540282755446358086) (lf 3522857) (lf 138553901154406)) (node (lf 401425) (lf 17114587355) (lf 3514795) (lf 401425)))) (node (node (node (lf 1597587) (lf 1396149973036711974) (lf 1153045214564843680) (lf 3375473)) (node (lf 1286291) (lf 175926021685280) (lf 69826438291535) (lf 1335363)) (node (lf 10805813393) (lf 15906513101) (lf 141304224751841) (lf 15435874371)) (node (lf 1433773) (lf 51133398294557) (lf 3522871) (lf 1433773))) (node (node (lf 2617434119) (lf 1116994424628740264) (lf 1892455) (lf 3375485)) (node (lf 1252030384766599174) (lf 14295867589) (lf 811091) (lf 17046986878)) (node (lf 29140078370853) (lf 16040730831) (lf 3547567) (lf 15772319828)) (node (lf 11879686309) (lf 123709890928845) (lf 3227975) (lf 11879686309))) (node (node (lf 1122439) (lf 8389107765) (lf 15638257893) (lf 98965710602256)) (node (lf 101165808402568) (lf 15503777927) (lf 16712016057) (lf 12080144436)) (node (lf 8412526037914533249156) (lf 6107603027) (lf 3490077) (lf 16644833376)) (node (lf 12819226767) (lf 69825364451415) (lf 3473751) (lf 12819226767))) (node (node (lf 1171471) (lf 8523341883) (lf 7315693645) (lf 116558702215196)) (node (lf 14832345229) (lf 1925327) (lf 140754468831452) (lf 123157516910646)) (node (lf 8486322024707362447522) (lf 12617996332616565440534) (lf 3260715) (lf 16912449643)) (node (lf 97318457409680) (lf 1843297) (lf 3375461) (lf 97318457409680)))) (node (node (node (lf 4630618117) (lf 11437260579116744491030) (lf 1876069) (lf 3482023)) (node (lf 1286277) (lf 1597507) (lf 1076488969238724782) (lf 15033172003)) (node (lf 15100813457) (lf 14832738445) (lf 141304157634784) (lf 1925315)) (node (lf 1433763) (lf 68725987057741) (lf 3375425) (lf 1433763))) (node (node (lf 11208351879) (lf 8254873627) (lf 13208364209916567371814) (lf 3473789)) (node (lf 1499287) (lf 15369543813) (lf 2089209) (lf 13087604776)) (node (lf 55528088969221) (lf 6510223439) (lf 3178765) (lf 123159664394326)) (node (lf 15906218149) (lf 123709890863261) (lf 3260747) (lf 15906218149))) (node (node (lf 11342520453) (lf 33538661785629) (lf 16712016101) (lf 123154966773776)) (node (lf 10537361555) (lf 114362498449544) (lf 8389615707) (lf 123157382692916)) (node (lf 56628003282983) (lf 1531274456545771588) (lf 3211559) (lf 15301697636)) (node (lf 3288719401) (lf 140202833862875) (lf 3277149) (lf 3288719401))) (node (node (lf 11745222791) (lf 69823216705591) (lf 68726792429645) (lf 126454307012636)) (node (lf 14966841505) (lf 1679437) (lf 1153060608667254972) (lf 15772074038)) (node (lf 26940786663433) (lf 8255152219) (lf 3522861) (lf 16913465468)) (node (lf 3959873587) (lf 1585320401457348640) (lf 3539301) (lf 3959873587))))) (node (node (node (node (lf 1106053) (lf 169328817643570) (lf 141302345490641) (lf 3506535)) (node (lf 114910844690577) (lf 12819292335) (lf 1135037413930401964) (lf 139648446742556)) (node (lf 999903581216882830) (lf 6241755205) (lf 1720444884831944766) (lf 14228676692)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 3506485) (lf 6789194545579406164104))) (node (node (lf 1351813) (lf 12416639145) (lf 13134550210374361710628) (lf 3252619)) (node (lf 1745077) (lf 1614019) (lf 1657385143260479536) (lf 1335403)) (node (lf 303139) (lf 6376005711) (lf 3252619) (lf 17046683715)) (node (lf 1053944579064430754) (lf 68725718556701) (lf 3522881) (lf 1053944579064430754))) (node (node (lf 7305658333200028598407) (lf 4094124085) (lf 1908841) (lf 3408255)) (node (lf 14429642899) (lf 56630687883271) (lf 2089175) (lf 126455112319016)) (node (lf 125905692598437) (lf 14027448465) (lf 3522835) (lf 16644751446)) (node (lf 3288719399) (lf 9298167940976811278492) (lf 3424597) (lf 3288719399))) (node (node (lf 15944059559941) (lf 139100906021021) (lf 909419) (lf 139647641436176)) (node (lf 14698373275) (lf 647245) (lf 114248139091603012690067514) (lf 16644472884)) (node (lf 56628540137479) (lf 14765695172) (lf 3424553) (lf 15435915366)) (node (lf 3288670225) (lf 15101321423) (lf 3408225) (lf 3288670225)))) (node (node (node (lf 1335431) (lf 103366442524836) (lf 1153045214564942032) (lf 3309933)) (node (lf 10109185075051814371347) (lf 4228358177) (lf 7449927727) (lf 12080930868)) (node (lf 6509830173) (lf 7315496973) (lf 141304359002361) (lf 15033983072)) (node (lf 8560118009301034123400) (lf 68725987057755) (lf 3424567) (lf 8560118009301034123400))) (node (node (lf 1543577607) (lf 136901614280873) (lf 129757943210148) (lf 3277179)) (node (lf 1237015) (lf 46734412128261) (lf 1007715) (lf 16912449571)) (node (lf 1351843) (lf 7449862223) (lf 3416479) (lf 125358553464916)) (node (lf 7315365933) (lf 123709890977949) (lf 3260741) (lf 7315365933))) (node (node (lf 1188959098322862084) (lf 68723570860061) (lf 7047258153) (lf 3539327)) (node (lf 12416458903) (lf 13893165191) (lf 1761463) (lf 138549740404776)) (node (lf 125905692565637) (lf 15101206673) (lf 3293467) (lf 126458870415456)) (node (lf 11879702695) (lf 53332690001999) (lf 3359063) (lf 11879702695))) (node (node (lf 112710479126669) (lf 1135011022429847708) (lf 1958123) (lf 100066027552796)) (node (lf 10478164998020239958042) (lf 1794253) (lf 1711436586065559612) (lf 13087719478)) (node (lf 96218610196615) (lf 1540282755446358038) (lf 3162411) (lf 139653412798566)) (node (lf 97318524493969) (lf 14967038159) (lf 3539297) (lf 97318524493969)))) (node (node (node (lf 873787397950718084) (lf 1396149973036711958) (lf 1153045214430625952) (lf 3408241)) (node (lf 1482899) (lf 1441185969645944864) (lf 69826438291503) (lf 14228414548)) (node (lf 15100813469) (lf 14832738501) (lf 141304291885304) (lf 15436636262)) (node (lf 1417379) (lf 53332555767885) (lf 3277117) (lf 1417379))) (node (node (lf 4764917767) (lf 8254890043) (lf 57731273252903) (lf 3391869)) (node (lf 1237139) (lf 15369609413) (lf 811059) (lf 98967321215016)) (node (lf 55528357437477) (lf 14027448463) (lf 3383707) (lf 16644735060)) (node (lf 12685025453) (lf 139103322218709) (lf 3342663) (lf 12685025453))) (node (node (lf 11342520455) (lf 4094009373) (lf 128108608659625) (lf 100065222246416)) (node (lf 1270046982634954770) (lf 8486466157489704943750) (lf 141303956185273) (lf 13087703092)) (node (lf 8412526040113556504708) (lf 5704933395) (lf 3522845) (lf 138553498501216)) (node (lf 16040452239) (lf 69825364418639) (lf 3490135) (lf 16040452239))) (node (node (lf 9731956871) (lf 4228309039) (lf 7315693613) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 1794243) (lf 140754468831420) (lf 125356540198966)) (node (lf 8486322024707295297670) (lf 122060220711062) (lf 3309867) (lf 16913358972)) (node (lf 3691421747) (lf 53332690051105) (lf 3391845) (lf 3691421747)))) (node (node (node (lf 4630814725) (lf 855785096552431766) (lf 55531981545509) (lf 3539313)) (node (lf 1482909) (lf 565315) (lf 1144045712696787118) (lf 15033720928)) (node (lf 10805813393) (lf 15906480269) (lf 3162371) (lf 2031683)) (node (lf 1532079) (lf 53332555702301) (lf 3408193) (lf 1532079))) (node (node (lf 13355835527) (lf 12685107355) (lf 13208337187768711561254) (lf 3506557)) (node (lf 1761431) (lf 125908377182341) (lf 2040039) (lf 116559507521576)) (node (lf 55528894341157) (lf 6510223437) (lf 3293453) (lf 125358687682646)) (node (lf 12684992653) (lf 139103322218653) (lf 3293515) (lf 12684992653))) (node (node (lf 11342585993) (lf 68723570810909) (lf 136904835899561) (lf 125353990062096)) (node (lf 12550643867) (lf 1044949476048404616) (lf 8389615675) (lf 125356405981236)) (node (lf 30239321546759) (lf 186923151433810) (lf 3227943) (lf 15772450916)) (node (lf 401455) (lf 15101321435) (lf 3293533) (lf 401455))) (node (node (lf 13892706439) (lf 69823216672815) (lf 110016824868412175078228012) (lf 10469859356)) (node (lf 855771900466610318) (lf 5436448837) (lf 2089087) (lf 16644489270)) (node (lf 10920940892388331929636) (lf 8255135771) (lf 3375413) (lf 17047683198)) (node (lf 3691405331) (lf 12986944728738600452128) (lf 3359079) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb2273c46b09cd 0x141a3c1c2c5079e 0xd4c1b7478589b6 0x1e2625885068f0f) (w 0x17da3c5c45b05bd 0x1e3e30b878d8c72 0x162a3c8c6450b9d 0x18e431b47938c8a)) (q (w 0x8523cbc5e70f2b 0x50c0c9827f02b6 0x148429385590ae6 0x1e66002851f0a4a) (w 0x85a3cdc48b0a09 0x19242c985070966 0x174c2eb85310a66 0xf9c1ef82fa8f3b))) (q (q (w 0x1e861a9835e8f3f 0x5a3d1c6450c85 0xdda3d2c0b70176 0x185a3d3c3e1059a) (w 0x46c06a47a98f2a 0x154631c85508f57 0x8cc3d6c46309b1 0x1ec637485150f5f)) (q (w 0x1ece37386dd0d6e 0x1ed62e786450b85 0x17923dbc6390b3d 0x1eee32187b98c8a) (w 0x188425d47bd8802 0x8c436646218a6e 0x18a42c147bf845a 0x181430e85d48f83)))) (q (q (q (w 0x153430885bc8f87 0x18e42e247c585d2 0x173a3e4c5e70f8f 0x1ee61b685cf8f72) (w 0x16943e5c5ed0bd5 0x1edc2c047cd8802 0xdfc11e80da8f9f 0x14bc2c0820881b7)) (q (w 0xdfe31485c6847b 0x154e07883630aa6 0x1b9a15ac2b506cd 0x1efe3df86b70466) (w 0x5140a5875f034d 0xb4c1bb47d1825e 0x1f5613c85068fa7 0x16723ebc22f0f59))) (q (q (w 0x152405a47d98c8a 0x19b40538674816b 0x1f6e08981008a93 0x13ea3eec58b0429) (w 0xa023efc38b08e2 0xa0625981f90a06 0x1f8625e84c10e95 0x1f8e35f80a70d6d)) (q (w 0x17fc3f2c6450c29 0x1b9c05387368fcf 0x155629985548fd3 0x1fae39c80a70dd1) (w 0x1fb637580a70e75 0x16fa3f7c5e50801 0x64c17485770bc6 0x1fce16980168fe3))))) (q (q (q (q (w 0x15e60c9852d0af1 0x1b623fac171043d 0x15262a4809f0142 0x1fde170831105c5) (w 0x16023fcc1b5034d 0x1c8400b47fb8c72 0x8cc37f47218d5a 0x17b42c347fd844e)) (q (w 0x200610487ff8b96 0x20160fb880386c2 0x201e2fd861d0b91 0x190a404c42706c2) (w 0x1f3c14d47d98fb2 0x20362f685ca9017 0x6323f9c2a90fe5 0x13f2407c12f0262))) (q (q (w 0xf6c3e9481188e2 0x20561f183769027 0x17d440bc6450bfd 0x206e27085069033) (w 0x64a40ec4b906c1 0xfa420a45778aee 0x1f94321481f8236 0x20861c284128fcb)) (q (w 0x63a411c7e50a09 0xdba412c45b02e6 0x14bc2c647898f12 0x1e92413c581042e) (w 0x20a605f869b0e16 0x1e92415c3a101e1 0x18ea3d2c7070d2e 0x20b627787c18f82)))) (q (q (q (w 0x4ec0f4880b0415 0x20be3e782069017 0x18d2418c1e90535 0x8c436c48338f26) (w 0x8ac11886d2906b 0x20e61e487d4906f 0xa5241dc2790429 0x1edc31b483d8b3a)) (q (w 0x1592420c295107f 0x5fc421c5810c72 0x4ec0f4844f040a 0x159c31485a0908b) (w 0x212618c8486908f 0x10c2425c82f0535 0x4cc0bf484d8572 0x174e31485d2909f))) (q (q (w 0x214e1b688518c92 0x163e32486290b1d 0x15cc42ac6270a49 0x6f42434857800a) (w 0x64242cc42d0862 0x216e24381bb037a 0x159a42ec269034d 0x99442e45678c52)) (q (w 0x1442a85ba84cb 0x18dc277485585d2 0x1e5c277485d8a5e 0x21860fb820490bf) (w 0xdb2431c6270b75 0x14dc3ee486587a2 0x3841d983888a6f 0x219e240842c8fbb)))))) (q (q (q (q (q (w 0x852434c4b70429 0x9ac0d3486b83ee 0x4ec213426784ce 0x14ae296852a84d7) (w 0x64421881bb1091 0x14b6117814b085e 0x17dc1ae84b50845 0x175a2fbc52f0b8a)) (q (w 0x21b62c988498bda 0x113c437c13b02fd 0x21ce13c886a90e3 0x100a43ac39b06bd) (w 0x1ee41fe47978f2e 0x21de12a82068f73 0xdb243cc4730ded 0x2104277487b86a6))) (q (q (w 0x21f63e782949083 0x217c1fe487f840e 0x22062e783fc90bf 0x862441c83f09d9) (w 0x11ec276488590da 0x128c276488784aa 0x222e1a184009113 0x18ea446c47309d5)) (q (w 0x12c41af488f86fe 0x18ec2e5889189de 0x160c2c385310a66 0x149c29280048a67) (w 0x14c42e3835e8a4b 0x13bc103863b0972 0x1ed443245278a66 0x40a298c35306be)))) (q (q (q (w 0x14d42b6458381be 0x165629a85948adb 0x64a2e3c5350b11 0x14cc10345cb90ae) (w 0x64a449c4b310af 0x223c1af45738ae6 0xba244bc4eb112b 0x20fc27845bb8b76)) (q (w 0x186e30e861a9133 0x100c256889b8bd2 0x1d8c2878764913b 0xfb40708388913f) (w 0x21c60f488709143 0x169c25685350c3d 0x37e06f82428a6b 0x141a121c483085d))) (q (q (w 0x229641d88a38966 0x147e290851f0009 0x148629785c506bd 0x1714297859f0535) (w 0x22a643a8684914f 0xff22b4c61d0ad1 0x22141b848ab8736 0xf444408864915b)) (q (w 0x22be1a988649103 0x1a1a2e2c7b70b89 0xcec17247b790ea 0xafe15f84309163) (w 0x13b2459c4b906e1 0x12cc27748b584aa 0x160431b88b7840e 0x18ac2a5452f8a5e))))) (q (q (q (q (w 0xdcc2e784008a97 0x1b041e886d08b03 0x18fc2c388b68c6f 0x22ee1cd88809173) (w 0x158a45ec39b0d09 0x162e2c588bf8c8a 0x1362460c1e70cc9 0x46406a48c38466)) (q (w 0x215a463c061118b 0x21f4102485784be 0x17b42d2829a90fb 0xa6a2d2c4030bd6) (w 0x21b41b845eb83ce 0x46433348c9843a 0x23363f284a69197 0x124c0ee88cf8a06))) (q (q (w 0x234626d87d483bb 0x223c1ae48d387a2 0x235e2b6817e91ab 0x17d242bc3a710ad) (w 0x12dc21245f58c8a 0x17e446dc20911b3 0x18ec2d486290b12 0x208c25345898c82)) (q (w 0x10ec257850a9047 0x237625a843a8a17 0xd7a46fc48b0a05 0x17d432148e1874e) (w 0x190e3f284aa8beb 0xd7a3f2c6290c91 0x13ba471c7870f6a 0x1fc244ac3a7112a)))) (q (q (q (w 0x10fa24bc495092e 0x1f9c21d48e5896a 0x18a430c47e7894e 0x1fc230cc603094e) (w 0x11ec13e827f07aa 0x141428183270606 0x185432484ab094e 0x17fc30186450c52)) (q (w 0x122c26d81610882 0x186630c843c84ff 0x129a01dc03b01a9 0x181c21f46458f1e) (w 0x175e2eb84b70bda 0x23222f6c4af0875 0x3a22ebc3710bae 0x105a07fc0ff07be))) (q (q (w 0x239e1dd878f8692 0x108a2fcc6290bf1 0x1f943014807900e 0x1b5c372879e8fcb) (w 0x181630e86048f3f 0x13b22ffc8bf0bfd 0x18742fd48bf88e6 0x8601080d48bf7)) (q (w 0x1cc2472c8e506e1 0x7443fc48e98916 0x27c47086828ff3 0x13ac3d484ac91d7) (w 0x23be18f807291db 0x23b2295c52b0009 0x1e408248ed89b6 0x23ce1d384ee91e3))))))) (q (q (q (q (q (q (w 0xa5c47ac7d90a11 0x106421e48f78916 0x564138821e91f3 0x23f624584a691f7) (w 0x13ba2d3c5a90b4d 0x1f9428448ff89b6 0x180e31486029203 0x238a314c33105c9)) (q (w 0x218c2d648e386a6 0x5d22d6c2b305d2 0xaa416b41758262 0x1276237849c85af) (w 0x5da160c2a70581 0x11bc24f41778262 0x1216236848488df 0x54a243c46d090d))) (q (q (w 0x4bc0aa4153825e 0x55e097815682ab 0x11fa24fc12f0ff1 0x4a40b4447f88ca) (w 0x5ae094816a82d3 0xb22159c29f0565 0xa8416542c98542 0x126623384988597)) (q (w 0x50a20dc4690835 0x15c4124143824e 0x2096236885a8ff3 0xa0224bc467092d) (w 0x113413f428183ee 0x1e66093879884ff 0x12294c5290009 0x151404740058a46)))) (q (q (q (w 0x23e2a3808e8a47 0x64a2a2c56f0325 0x15d40c945478ae2 0x15be2bd81b28327) (w 0xba20d9c57d0365 0x16f417445718b72 0x15ee2df82e88aeb 0xe02174c5c105d1)) (q (w 0x17cc20d43818bb6 0x106e2f8841a8afb 0x12ea2dcc6230975 0x18bc27344bb8c4a) (w 0x16fe31984e68b7b 0x148a273c63109cd 0x18e41c045238c72 0x16e631c85b88703))) (q (q (w 0x15ba2a1c61d0a85 0x16a42ab456f8c3a 0x23e2d4808e8aaf 0x15120d9c5a90365) (w 0x18b400245458c56 0x151e3168546800b 0x106a2b8c62d0ae1 0x189c2ad441b8c5a)) (q (w 0x157e313855e8ab7 0x16ba2d4c6270b69 0x18440c945af8c22 0x15d630885748327) (w 0x153a29fc5e30a7d 0x178c2d8454f8bc6 0x16d62f185de8b63 0x15ea294c5e30a51))))) (q (q (q (q (w 0x166c29d457b8bc6 0x166e38e80168a77 0x5a178c2f1002d 0x1c6c00b42a7854e) (w 0xa7614e80168b83 0x5a154c2a9002d 0xbdc00b42ed85da 0x176e35e801685ef)) (q (w 0x5a2efc713002d 0x1c9400b45e38e0e 0x17ce39480168be3 0x5a308c70b002d) (w 0x1c5c00b461d8dde 0x189638780168c47 0x5a313c6d7002d 0x5417d40178ce6))) (q (q (w 0x2e00582fa802b 0x166a008c01105f5 0x1a9c2e042fb8d52 0xa7634a829c8b37) (w 0x106a2bec12d0af9 0x1a2c2ed441b825a 0x176e35085de8b83 0x17c22efc6970bc5)) (q (w 0x1ad42f945e38d62 0x17ce34d86108be3 0x188a308c6930c39 0x1a7c312461d8d4a) (w 0x189634786268c47 0x14b200bc669002d 0x4ec46d452d88be 0x18ae09d84288c4f)))) (q (q (q (w 0x18b612982550d09 0x18be0fd81f90b95 0x18c610582070272 0x2c00880150e41) (w 0x14bc2cf46338ee6 0x94c1d3829b0c73 0x30405c87208cd3 0x17e446c82048ce7)) (q (w 0x13b4320863b0b8e 0x1a2e09d844f08e6 0x13e234ac595042d 0x55a34bc4850382) (w 0x1fe4353c18d036a 0x1b82354c17308b6 0x96c33646b18916 0x1a5c27a46bd84aa))) (q (q (w 0xac403385528d2f 0x30405c85c08aa7 0x1bbe3ce87868daf 0x2e606080b90c49) (w 0x1c1e2c285fb0849 0x113c3458205095e 0x1a2c25984730276 0x1c2e27187d48d17)) (q (w 0x2152387c027041d 0x12121abc35706aa 0x13e4107831b037a 0x2074103431b89ee) (w 0x149a389c7fb0f8e 0x58c2e545279126 0x58421e45cb82ba 0x206a38bc4190916)))))) (q (q (q (q (q (w 0xcfc174471b879a 0x58447c471d867a 0x100c3ef84ac8e4b 0x4a4093817e8e53) (w 0xfae1f587dc8fbf 0x183e2bd860f08fd 0x1d823eec1ff042d 0xf341fe481b889e)) (q (w 0x20461c58810879b 0x165a20fc41f0b71 0xf320c9c2630326 0x58421f42638722) (w 0xb722cbc419079b 0xf0415a481d859e 0x1064245843a90ab 0x218e259821490b7))) (q (q (w 0x17c2449c15f0431 0x23663bd800b0022 0x108a46dc33f0805 0xa94388872308e6) (w 0x136c45f4903853e 0x241e23584ea920b 0x13ba1f7c3ef06ed 0x93e127890989be)) (q (w 0x31e06380c90e41 0x3260e481cb0a09 0x72e151829f06b9 0x242e0fe827d0429) (w 0x241a486c4690849 0x6a4278490788ca 0x11f415685f6921f 0x244e12589089223)))) (q (q (q (w 0xd7c1b282ad06ad 0x106421143578396 0x11ac233850286cb 0x108e1868422922b) (w 0x176a486c4651219 0x245e00580150022 0xdda487c1ad121d 0xc0c2fb49198792)) (q (w 0xb0c48c42ff85fe 0x246e27185049233 0x5400580110be5 0x211c0c1491d8e8a) (w 0x23d414c48478532 0xf141d98632923f 0xbf617e86329243 0x1822214c1370851))) (q (q (w 0x96c42049238b2a 0x220c14a48418742 0x1dec00a88d89107 0x1e4c3d188a491b3) (w 0x249628784f6914b 0x85a493c3a107f9 0xffa494c59d0f26 0x226414d43ff9136)) (q (w 0xb82495c25908f6 0xb6a496c7f70582 0x213a011c2e30046 0x1f241af492f8ace) (w 0x129a498c3fd0f93 0x186c21288f902f6 0xff43dd85029267 0x24d626d85028f77))))) (q (q (q (q (w 0x85219ac33508dd 0x22aa49bc27702ca 0xd1420a48ab821e 0x20249dc3e71273) (w 0xf7c081810103aa 0x136c467408185e6 0x1e5445f41d58916 0x3d403948cf8c8e)) (q (w 0x2340dc8025063a 0x136c41140258116 0x1542e040f588e6 0x27436b80d5012a) (w 0x10ae2158696863b 0xdba36bc38b0825 0x191a2e7c3fd0b9e 0x194a411c4db10ba))) (q (q (w 0x12b208fc31d023e 0xd0c44e431d8686 0x2ec06a485d83da 0x1460288119127b) (w 0xaca49fc48b0a11 0x13c24a0c51f0b56 0x138c3f847978f2e 0x1424283832d0926)) (q (w 0x250e3c887a306da 0x10ea229c4530859 0xdce1b987c38f86 0x12aa4a2c2b906cd) (w 0x1f9428249478676 0x106422484249293 0xf2c1ac85ce9297 0x243c14d494d871e)))) (q (q (q (w 0x7dc103490f84b2 0x254613c8726929f 0xd9a4a9c2550d15 0x144c4a849558052) (w 0x24c14e49518826 0x1e724abc38512aa 0x104a3cec3d104f2 0x222428249598236)) (q (w 0x167c32386350526 0x7dc12a85b90c42 0x9e426d82a50546 0x96c46a88fe9113) (w 0xa8c0708671074e 0x14544ac495b853e 0x22bc4afc70d12bb 0xf4445549618542))) (q (q (w 0x1e442f2895f1157 0xe1c070867112c2 0x256e4ad8723070a 0x255e4ad89570e09) (w 0x1c9a0e5c3a70395 0x130438484bd12ae 0x256e3ff820692af 0x257e28681d70209)) (q (w 0x10424b0c0a30539 0x25961a78963823a 0x1c7a4b3c34f0821 0x7dc43b495792ae) (w 0x25a619d841090ef 0x25ae00a800b0539 0x25b620a83370209 0x25be15282a10799)))))))) (q (q (q (q (q (q (q (w 0x13ea4b0c09312c1 0x1a542ec49718786 0x25ce052829c8d2b 0x94c1b185c50529) (w 0x1c3a4bac29f0546 0x9e44ba86d50462 0xe6c087823f0e4e 0x27433880e9097a)) (q (w 0x25d622c87148e1f 0x9ae152829f04d5 0xa7246bc8d70bf9 0x1c7c4b987050e1e) (w 0x2a387c6ed12ae 0xefc4ae83e711ce 0x1c6411f80e9022e 0x46c49d423f8a2a))) (q (q (w 0x13e41dd800b12bb 0x1c3c3868515047e 0xa7438f89570e32 0x18842bf8206847f) (w 0x8fe049823e853b 0x1c22387c9290529 0x79c14c49578982 0x25de25e872692e7)) (q (w 0x25e6424864d11a1 0x258644489610da9 0x10ea4bdc4bd0e3d 0x122c3cd897d8fca) (w 0x1c9a4bfc2a50542 0x8fc391897b12c2 0x12fc38a423f8dda 0x1c8c26d897f12c3)))) (q (q (q (w 0x240c40c896e92f7 0x171c10449038d76 0x240e231890292df 0x24fa242c3190909) (w 0x11344bf498184f2 0x9e4480843a9307 0xa8428787270916 0x4842094985854a)) (q (w 0x262613c8216930f 0x14b4388498b83ee 0x25fc35d844900ae 0x222413c86d51306) (w 0x1454393872309b6 0x20ea4c6c7190a26 0x2646304898f8b2a 0x122c4c184430966))) (q (q (w 0x9e40b082a50542 0x1aea4cac6bb1327 0x13644c989978466 0x1c54386898d1333) (w 0x8fe376823f097e 0x1c5411f84631329 0x240a11fc6ed097e 0x25da481c44708ba)) (q (w 0xae4216423f847e 0x26061e88980931b 0x12f4393886510a2 0x247a428c2a30542) (w 0x3540c7810903b2 0x110c05781590426 0x19242e9860306ea 0xa8c150848b1302))))) (q (q (q (q (w 0x84e1e88233054a 0x12fc38a8851047d 0x8fe37684c10e12 0x7dc428c253040d) (w 0x8fe11f871e9303 0x1f4a4cdc2d505c1 0x20823e9c0c307c6 0xd242084387870e)) (q (w 0xd2415b82dc9043 0x267e08d8416933b 0x204e3d388130021 0x1c6638c801112d5) (w 0x30c169899d1025 0xeb41c4481380aa 0x26761ed838892d7 0xa4a4adc95b06c1))) (q (q (w 0xf7c38c49a184f2 0x269618883669347 0xb5a4d3c11b0821 0xb9416d84c100aa) (w 0x240e25f87151206 0xbac4d383bb062e 0xdb43da81ca934f 0x1c8c33884c10e12)) (q (w 0xed41dd83bd0e0a 0x269c1e482a30542 0x1c4415b89028397 0x25ec25f87150892) (w 0x12f4393827905d6 0x72e0e5899f0a2a 0x145439388890e45 0x72c37647b58a26)))) (q (q (q (w 0x5844cb41cb8e3e 0x1c9c38a848b0886 0xa9415084bd097e 0x240e25f871e9113) (w 0x136c2dc86011111 0xa8e0fb82a50546 0x1c5438f89990dd9 0x222638f89771206)) (q (w 0x1c7a481c81f0e4d 0x1bb448189950466 0x264c3d686ba92f7 0x1c7c376890312f6) (w 0x222638f888912ea 0x83c0e0c1c1090d 0x1c44117814b085e 0x260c22384490d76))) (q (q (w 0x240e39184db12fe 0x1ed436a827912c2 0x1bb40e585130e4e 0x72e38f88890a2a) (w 0x12fc39389930e29 0x1c7c444c6ed097a 0x25d619989a292c3 0xa8c1c483ad0e45)) (q (w 0xd143d686d50e32 0x72c11f86ed0fae 0x12f439389610d76 0x240c36a423f8e3e) (w 0x102c20687b512a2 0x72c376823f0a2a 0x12fc38a84bd0e4e 0xd240e589750e3e)))))) (q (q (q (q (q (w 0x264c39341cb8396 0x116435d8715097a 0x8fe46186ed08c6 0x8fe11f88890d75) (w 0x13c2151c1e90955 0x194109471984aa 0x1c544c2844d0d76 0x13fc28c83d1097e)) (q (w 0x1bb411f81cb0e1a 0x1ed630d84a88427 0x111c22c89850e29 0x13fc1e885190426) (w 0x1bb411f81cb0e1a 0x14220e5c95712ee 0x4cc21942138f7a 0x1bb60878294847f))) (q (q (w 0xddc02a833305b9 0x7b414d47158186 0x72e0e5871e9113 0x352481c10f10fd) (w 0x255e060895180aa 0x1eaa4b0c1e90525 0xedc1b3497580ca 0x25ee26181ca92ef)) (q (w 0x1c7a4bfc06501a9 0x542ef497b92f6 0x260e39a80110016 0x261604b80a30bbd) (w 0x83a4c9c1d308dd 0xb1445749958296 0xc341bd82e8932f 0xae01581529333)))) (q (q (q (w 0x26723ddc4db0f75 0x904074499d875a 0xd141a480108483 0x18be31782069347) (w 0xad2120c2410201 0x224c0a142b5876a 0x15cc294855b0166 0xce424e48938aee)) (q (w 0xc9416541d783ae 0xce62278424864b 0xa4a24ec57b09cd 0x7a43ef49a78b3a) (w 0xe8412d885e8fbf 0x61e0db81869353 0x10f20dbc4bf0d45 0x130c35549ab8916))) (q (q (w 0x26be0328190935b 0x26aa4d8c2c3008d 0x2644223812d0252 0x136425f86b30d46) (w 0x4ac0948515097a 0x1eaa096c9ad0d22 0x4b435546a3815e 0x4b411886aa825b)) (q (w 0x26ae11884d8825b 0x1a242c885690fbd 0x1a264d584470fae 0x4a441d84bd0d65) (w 0x1a4434487df8256 0x14ec0274689935a 0x1a2634486aa8a77 0x1a624d9c50f0d55))))) (q (q (q (q (w 0x122c28483d10982 0x1aac0db812d0d3a 0x4a441d85950c9e 0x26b434882790256) (w 0x4b634489b30d66 0x1a42344c9010879 0x6da34cc9ad0fbe 0x136c13c85050916)) (q (w 0x165432784bd0d66 0x1abc4d686910d32 0xf44281412d825a 0xe643d041b789b6) (w 0x4b609686aa8d33 0x163234ec39711b5 0x12f43598873047a 0x1aac093812b0252))) (q (q (w 0x1a42093c12d0d1a 0x49e35581270986 0x1592094c3bf09f1 0xfa4209412b847a) (w 0x8f61998416825b 0xd7a346c4e10b71 0xb0c17046918ffe 0x1abe1cc85268d57)) (q (w 0x1f9446f46b384aa 0x15f6152857c8fbf 0x2612152c2a50835 0xc4c4d2441b814e) (w 0x236e23289988fcb 0x216a38bc44d0e2d 0x1c354485b8892 0x183e232860e8d53)))) (q (q (q (w 0x24aa420c10f1081 0x112c392490183ca 0x1aa602b86a88e4b 0x24b217fc30105fd) (w 0x1c82495c2e10052 0xba24c2c6cd00ae 0x25ba4ccc38d072e 0x7dc095496f83ee)) (q (w 0x128c212412b8276 0x5fc2fec96f0bfa 0x10640b0844b0256 0x1c92095c7250276) (w 0x584225817f0bfa 0x50410445fd8832 0x2506093894092df 0x9141af87ff0415))) (q (q (w 0x269627a84f70716 0x13bc447c88f11c1 0x10f24d6c4b30972 0x1d7c48b486990d2) (w 0x14c0b8818c922f 0x3400380ac9367 0x15c42f083d8936b 0x41c08980e887b3)) (q (w 0x7fc10c40e9820a 0x73424c41078162 0x2ec05b86228ae3 0x8f611e84128bc3) (w 0x26de0e381cd0955 0x129425581ad0c1d 0x1ef63de88de835b 0xa4a4dcc25909dd))))))) (q (q (q (q (q (q (w 0x24a613c81f71252 0x26ee020804506ed 0x1fc2321c6430a11 0x109c212830908ee) (w 0xf5428149bd824e 0x16dc16549bf89c2 0xf541eb87f09383 0x169c14949c3824e)) (q (w 0x120c27a49c58c82 0xc041fe49c78d2e 0x49c13f49c98802 0x125e093849684ff) (w 0x172a318c1270c61 0x49c28f45cb824e 0x1609380048a3f 0x1492295c1270a55))) (q (q (w 0x49c2944525824e 0x15de09385768a53 0x15ca2bcc1270af1 0x49c2a24573824e) (w 0x151e09385468a8b 0x1fc21abc12706ad 0x49c0c947f1824e 0x250e09389428327)) (q (w 0x224a317c1270c5d 0x2543904127824e 0x14c0b8818e9127 0x273625f86f89397) (w 0x27439049cf8986 0x15840b549d1812a 0x14a42bb49d38a52 0x26be23189ae93ab)))) (q (q (q (w 0x106424584490d11 0x14e628f853893af 0x276626184bd0e05 0x5a62b9855f02d1) (w 0x12722afc3d70a11 0x1f1c2dc835706fa 0xf2c1c6893086af 0x276e1e88508893b)) (q (w 0x12f44eec4bf0edd 0x2c008862293bf 0xba24f0c753002a 0x148432349e38a56) (w 0x43c49349e586a6 0x279e25b843c924f 0x27a62ca88170432 0x10ca4f5c13b0411))) (q (q (w 0x1405a414f829e 0xf3c1e585ba816b 0x1fec1d388b693db 0x11b427b48b78f2a) (w 0x16ec2d482ca93df 0x16a604880d48597 0x1e6a4f8c16110d5 0x122c07a49f389b6)) (q (w 0x27de23d87f093eb 0x4aa4fcc45d09b1 0x10924fdc563102e 0x27ec0bf48d791ae) (w 0x16b400f820a93fb 0x270629589c093ff 0x25c63bb89710d01 0x10b2500c133085d))))) (q (q (q (q (w 0x11b40cd842f0056 0xee020803a8057 0x10604e80950551 0x6843af87d1085d) (w 0x1a020cdc46d034a 0x1eaa3e8c6e5013e 0x28160328a03817a 0x914129825512e1)) (q (w 0xcec256446d88da 0x281e13b87f092e3 0xa4a504c36b0435 0x11244fa4a0b8f9e) (w 0x7dc417829293eb 0x283e12a8a0d84f2 0x9be107809f04dd 0x112c0b0813b13f9))) (q (q (w 0xb2429585b693fb 0x13e29c804e8593 0x14e616380b311c9 0x13aa2adc55b0ae5) (w 0x1f422dbc4dd0726 0x2fc1bb47d184b6 0x2846084829891cb 0x184a504c5951411)) (q (w 0x123c3f84a138af2 0x21bc2ff88f8942b 0x27c425f87688bff 0x8cc11886cb0dca) (w 0x1e4c0f489a690df 0x914119886f0d96 0x27bc25e877b04f2 0x21be11586fd0eee)))) (q (q (q (w 0x4ec4a588190255 0xac3af84730257 0x1da411886cb0dca 0x1bf44378233097e) (w 0x1b9240cc4d90456 0x169c14a846d014e 0x1424340864f021e 0x130c37e82790142)) (q (w 0xf4425f87690916 0x143c3bd84c10e8a 0x11b640c85150ea6 0x84049805505f5) (w 0x1a04089810301aa 0x1f2c3c388ab015e 0x1424324864d0ba6 0x130c37e828b04f2))) (q (q (w 0x122c0d281a10e6a 0xbd41f984bf0ed2 0x13043a283d105f2 0x14543a9850f0ef6) (w 0x1d7a0d0c46d1032 0xac37281e913fa 0x8cc11886fd0d96 0x12fc3b481a10456)) (q (w 0x6860f486ca8057 0x20641fa802b0a31 0x171c43b41a5897a 0x9e44f982f58c9e) (w 0xa4c0cd81a085f3 0xbe43e8419b917e 0x12fc3b484c30dfa 0x6943a985130ef6)))))) (q (q (q (q (q (w 0x66c40c802b0eee 0x169c3ca82f90dca 0x9e44f9864f0c8e 0x12fc26187690dfa) (w 0x1d4c289877b09b6 0xac3bb8819034a 0x66e0ac88728057 0x18f440b85f91265)) (q (w 0x68620c86350c76 0x22fc253828d0f35 0x18143ca86150c96 0x122c2398601102e) (w 0x118c36541a589b6 0x11d43f842fb8056 0x205c38b43f388ee 0x1a0642988de88db))) (q (q (w 0xc6c2d382450525 0x27d437286090eee 0x1bf413c89fd0e2e 0x12fc26884c30ed2) (w 0x1dec17d81e90056 0xac22e875f097a 0x134609d820485f7 0xae01584d505f5)) (q (w 0xa4a17dc9c5117d 0x61226ac9f30fb2 0x109a0f0c13703c2 0x246a213c13d0562) (w 0xbfc25646cb84ea 0x7a425642ff88ea 0x1bf626d88de8dcb 0x149239ac71d0801)))) (q (q (q (w 0x151c2ae47458066 0xc0618084ac8ea7 0x15da3a9c75302d5 0x1e6a3afc27b04ea) (w 0x4d431847698bda 0xefc09647778416 0x12bc21e477b8242 0x206624588df0fa3)) (q (w 0xd7a429c0b30a49 0x14e2437c5791332 0x1a743f8453982ce 0x25ca48dc277051e) (w 0xac3b949338222 0x1dce09b85768057 0xc9c25549a78af6 0x108c1ae4327865e))) (q (q (w 0x17741d4432f855a 0xc941b644238aea 0x27be01c8180864b 0x25024fec4df09d9) (w 0xc1c4a04a17853e 0x28662e588709283 0x286e232846b1169 0x4ec50ec2530415)) (q (w 0x94409f820a943f 0x288e14788a29443 0x27f20bdc17b11f1 0x5743f84a258496) (w 0x8dc3104a27858a 0x206447d893e9453 0x11ac234862091f7 0x23c614488f088d3))))) (q (q (q (q (w 0x15ca515c0370169 0x94410541db83b6 0x13841744a2d826a 0xcb62848507065a) (w 0x4ec0fb81350f31 0x28be03b80468f33 0xea42ee85af0565 0xc3423f45af860e)) (q (w 0x76e0f181da8bbb 0x78e37a83bf0cdd 0x76c0e3804f0301 0x5fc4bd85250ae6) (w 0x18820e3c97b0b96 0xd82272c57309ca 0x16fa4a0c35f1282 0x188211bc37d046e))) (q (q (w 0x13aa11dc2150476 0xefc33f45bf8966 0xcc4f74a318ea2 0xd401781808067) (w 0x12b2017c03306e2 0xc3418040338612 0xc06193837b0846 0xce38e803305d1)) (q (w 0x1882184c3090c1d 0xefc20942038406 0x4d412e820a864f 0x71e0fc81c684bb) (w 0x6023eec0b10fb9 0x41c295801f0036 0x28ce241815293df 0x14b20d3c02b034d)))) (q (q (q (w 0xac133452d8056 0x2166015885884cf 0x99224fc02b093d 0xac00542658056) (w 0x4601580108017 0x204a00ac02b0029 0xac4d148138056 0x268e0fe86208057)) (q (w 0x13c0be890b03b5 0x8ea027c97b0a4a 0x7f4514417d83fa 0x8ee05b85e283b7) (w 0x1892485c4df1345 0xcac1ec49a38016 0xf6613b85768657 0x1842514c7c70f41))) (q (q (w 0xac51ac00b002a 0x28e600a85e2946f 0xd241a2802b0016 0x1dce29487729477) (w 0x1872193c11b064d 0x28f600580150022 0x268a51fc3150d2d 0x129a4d1c0150022)) (q (w 0x542e04a418c36 0x10642124a438016 0x291e14481a6948b 0x2ec03f82410209) (w 0x115e22b84308483 0x28e600580111471 0x292612382510aed 0x412525c25b0cd5))))))))) (q (q (q (q (q (q (q (q (w 0x1314142850d03ae 0xa244af41d7834e 0x2bc355837092bf 0x75e4af81d68d57) (w 0x2936089811b0cf1 0x293e08981190ca1 0x352528c2510fe1 0x3043fa4a5380a6)) (q (w 0x295604e86108feb 0x69a52bc09d0bc5 0xa42143c2870506 0x1e443c1429183b2) (w 0x5bc03e804694b3 0x222e088888a94b7 0xdb21c0c4dd0701 0x7c4a04a5d9092))) (q (q (w 0x94409f820494bf 0x15c413b886a840b 0x4452145718932 0x28d60088a349487) (w 0x5aa530c2b113c5 0x2ec4a8416b839a 0x46c032893c839b 0x1f1c20c832e927b)) (q (w 0x138446f432f8f1a 0x6b2531c2c50846 0x89c5024a658676 0x326064829294cf) (w 0x127a534c493094d 0x1fd44d989cb0506 0x21ac0b585088507 0x127e28987ac82d7)))) (q (q (q (w 0x1b9a4d9c89b0955 0xc1c21149cb8986 0x22ac1cd87c894d7 0x61c1074a6d86a6) (w 0x1fd40b88287028a 0x28c04b872100a6 0x96c44a41878d5a 0x118c0c747f589b6)) (q (w 0x61e2618186912b 0x2124302864d1031 0x14540944a6f8baa 0x61e0c389ca8253) (w 0x1b824e5c10912fd 0x51c1214a71897e 0x8a411086e68487 0x22fa0c3c1870443))) (q (q (w 0x1fd434142298f52 0x2dc05d8720917f 0xf444bc878694e7 0x29d61d7863292f3) (w 0x25d453bc0a314e5 0x96c44784f094f3 0x1a0c23983a706a6 0x29e43aa488f813e)) (q (w 0x29f61f3863294f7 0x202211c2ad0845 0x9cc14b408181ca 0x11dc23a85a70fe2) (w 0x7b4201889d0bde 0x29dc082489d8686 0xa2444e866300f2 0x1ab41228265038a))))) (q (q (q (q (w 0x69c0f8808c94ef 0x100c14482850676 0x1f1c03b85e7020a 0x28c1af872114e6) (w 0x11c442e8663012e 0x1943568a7709f6 0x9940e2889c94ef 0x217423884fb048a)) (q (w 0x1ab453b81190cc6 0x29de03b8024913b 0x100c19d83430cc6 0xd7c39087c70bce) (w 0x29fe1a980970146 0x198c1a187c90805 0xfb431947c98232 0xf241e7889c9503))) (q (q (w 0x12743e385e707fa 0x43c0328a7f06be 0xd4c04f86830736 0x43c536877f0f92) (w 0xd4c04f86830736 0xf443ce87868f93 0x72c3e48a7a913b 0x198a3e4c77d0dfe)) (q (w 0x223c3e44a7f83da 0x9dc14847c9830e 0x6c423087f10322 0x20ac12784f1061e) (w 0x14c2d385570c7e 0x23ac39085cd101a 0x25342e783cf0146 0x27c341825b021e)))) (q (q (q (w 0xd4c1cc814b012e 0x36c1e787c48363 0x249c27784f1061e 0x179c31f882b01de) (w 0x17343e3880d0aae 0x96c08788eb093a 0x6c4058809f0d06 0x72c1a98a7b0732)) (q (w 0x1f243b081870dfe 0x6c624585ec81b7 0x5bc127c2651329 0x1c840298461031a) (w 0x52c04b86ad0146 0x1f243b080db0efa 0x116c16a892a81b7 0x6440e7824e82df))) (q (q (w 0x194230824f831a 0x2dc30842918296 0x173e49e85e2861f 0x14aa2f6c0530be1) (w 0x1f163c182e90a72 0x1f2602c80530bc5 0x9e431a87a313e5 0x253616082e4911f)) (q (w 0x73c495804502ed 0x19423189af031a 0xcc44a64995897e 0x14624a6c92d05d6) (w 0x10c06a84bd0236 0x524496894d05ae 0x12fc26c852d132a 0xda41ad846300ca)))))) (q (q (q (q (q (w 0x267a4d7c0db030e 0x267e34b84f5062a 0x1d3a53dc5a70c3d 0x10ba541c67d14da) (w 0x203c1274a8589e6 0x251c172424f8296 0x202440b82ab0c2a 0x1d6420c885b0916)) (q (w 0x216c33e49478e9e 0x22042ea839b0c0a 0x1ca2440c35310ca 0xb9430d85e70676) (w 0xd7c15585c90f8e 0x1a1c20c839b1012 0xd4c4a388810ede 0x22ec33d47298a2a))) (q (q (w 0x42439487650e9a 0x3540ec809f041a 0xb5c0228043031e 0x524496894d0586) (w 0x13644ca85150266 0x19425f84bd049e 0xda41ad89af08c6 0x36e06d818706a6)) (q (w 0x175a106c58d042d 0x10422ebc2c702ce 0xb043c547298056 0x74c4c9833505d6) (w 0x5cc3fc82d5088a 0x205c3e2405780ae 0xadc0e041d38f22 0x83c0e0c431085e)))) (q (q (q (w 0x10f2160c14b08c6 0x27da175c48f02ca 0x14543d6433588f2 0xebc1de80148f17) (w 0x220604e866c8ff3 0x16a405d86250fea 0x127c375811b12ea 0x217a24fc06506a6)) (q (w 0x35408481130d7a 0xf444bc84db015e 0x201c1ae48bb8732 0x1a9e353818e86bb) (w 0x22ec403c4bd0dd5 0x1b9c032849f0dba 0x36c37481870da6 0x127e06d86e70f16))) (q (q (w 0x19b445dc11301a9 0x1f2c3c388ab015e 0x24fc324864d0ba6 0x19425f86e104f2) (w 0x1b9c25e86eb07a2 0x127c36e81870da6 0x16a431240db81b6 0x129a0c3c121013a)) (q (w 0x18ca194c4ad0652 0x11143b5449f9142 0x25e600d8360928f 0x36a4c9c1df0531) (w 0x142a06dc1790f7e 0x175442486050c9a 0xb141eb849506da 0x142e04b8720892b))))) (q (q (q (q (w 0x2a024d7c3bd14e9 0xeec4d149f787e2 0x5044024a75875a 0x18bc13d80c89503) (w 0x171c1058a210282 0x1c4c2cf86470b9a 0x77c53440c986c2 0x29a6161836c8c5f)) (q (w 0x48406a80950f91 0xb9419882d68f93 0x12242224a8785c2 0x202410185c29513) (w 0xb141b9420386c2 0x128c45a437387ae 0x167c32085050526 0x15fc3fd85c70f46))) (q (q (w 0x128e0fb8279040e 0x2bc413c827040d 0x2a2e38081f712ea 0x10ca546c4ff0a2d) (w 0x2a3e230814d057a 0x2a34548c4c90efd 0x4415b82de9527 0x1c844c2803f00fe)) (q (w 0x95413c8826930b 0xcac3c3482783ee 0x2284015432b86e2 0x149c390838b0822) (w 0x4841f4809d012a 0x215c3418a8d0efe 0x95454986ff03ee 0x2952450c0db0efa)))) (q (q (q (w 0x19ba52ac0bb016e 0xd4c4138a550fea 0x17c2413c0af01b6 0x274546c5a90176) (w 0x1a1c11980650242 0x209c38181f710ae 0x25d2413c0db0986 0x9542514a938466)) (q (w 0x209c54944a389b6 0x295a413c8a10a26 0x214434280bb016e 0x9e410b858d0ff6) (w 0x2bc261870103ee 0x2a2a52bc78101b6 0x1f24380862d04f2 0x295c06d82330986))) (q (q (w 0x228428988270f02 0x38439487208f93 0x24c08d809d01e6 0x3ce15e84308127) (w 0x2ec1874729829a 0x2ec05b85f0861f 0x22863e4851c904f 0x21723e4c7c90a31)) (q (w 0x12f43e4485d8222 0x44c4bf47c99142 0x214252bc2331143 0x7dc43a87ff8ffe) (w 0x2a4e0e781769517 0x146254ac191031a 0x1f0438c4a97897a 0x12aa54cc3a710a2))))))) (q (q (q (q (q (q (w 0x1fc254dc33b03b2 0xe4c3f84a9d8922 0x128444b4a9f8746 0xe641a984db036e) (w 0x1f1c3d185e707f6 0xe641a9835f0b86 0xd0c20141b787a2 0x181432688fa8943)) (q (w 0x1d52550c5d51092 0x1bfa551c227140a 0x36c3be8aa30946 0x2382553ca91154b) (w 0x160a3ffc1f70ffe 0xfa436b4583850a 0x1a0c09082070a66 0x2a9c37f81f70ffe))) (q (q (w 0xd4c3aa8aa50efe 0x36c3be82550f92 0x149e12a85268a67 0x14ca192c32507f5) (w 0x36c3be82550d5e 0xf761ee86328a67 0x261a357c7fb10a1 0x1f243d747ff87d2)) (q (w 0xb144f145338a66 0x15740b547c9858e 0x1abe357858c91c3 0x29cc04e82170d06) (w 0x7dc13c8975015e 0x278e06d8a050dfe 0x27404a82830e41 0x278c27f851a8507)))) (q (q (q (w 0x15dc09f89bc93c7 0x18142bd84e305d6 0xe5c1c6878d0b72 0x238c1b985d10baa) (w 0x7dc1e883530f0e 0x1f121b9c48b0832 0x174c301896f09c2 0x19242e3832f0b72)) (q (w 0xd4c49f864f0c8e 0x2c420c81f707a2 0xd0c255437386e6 0x2a9623082828f8b) (w 0x8244a0801f06c1 0x251a553c7fb0f8e 0x56416184890872 0x91c10344898a12))) (q (q (w 0xcbc2dc85750b7a 0x14cc27483530ff6 0x16f620c80db03ee 0x9cc21c83f3094d) (w 0x85c49b821906e2 0x16f42c685d10c2e 0x7dc1a983cf0796 0x274539494781b6)) (q (w 0x2f437f8a8b0d06 0x1daa554c35301b6 0x1c7c4a38aab898a 0x278c54849478efe) (w 0x7dc2de820c955b 0x7b414c45bd81b6 0x2aa44504aaf8222 0x2ab437f8a8b0d06))))) (q (q (q (q (w 0x278c3bf85110eaa 0x278e1a980db0a66 0x2c413b81651191 0xd5c2958579058a) (w 0x25bc1af8247046e 0x16e41978205040e 0x13a41a987fb0f8e 0x106406d81f70a66)) (q (w 0x16e61cb85ac86af 0x2a9c1b0835f0006 0x152c2ac48c98f8e 0x91c0a1838d01b2) (w 0xc058852304a2 0x2a9c103820906be 0x2a2c0fb87fb0f8e 0x14d4149455986a6))) (q (q (w 0x2a26544876a9553 0x274c325861b136d 0x157413c887302d6 0xa3410b49b7800a) (w 0x36c0fb836b128e 0xd84211835e851b 0x108e3fd87c710a2 0x2982020c6ad0081)) (q (w 0x94c4ad89d3855a 0x5bc49580410d06 0xdac42d876b08b6 0x21cc10b87dd006a) (w 0x1074211858d0c02 0x7dc38f835306b6 0xf541eb827900ca 0xd7c00f85ae806b)))) (q (q (q (w 0x1f1c428820906c2 0xd4c10b858d0ff6 0x6e4038404183ee 0x259c20880f70692) (w 0x62c1df8093013a 0x91412981330d06 0x1940fb895b100a 0x944184436b8236)) (q (w 0x198c0f68293095a 0xaac172833b069e 0x185c439815906d6 0x2c4553859f0b1a) (w 0x1d8423080410166 0xf241eb83d5006a 0x1c7c29984e906a6 0x9e403280db03ee))) (q (q (w 0x24fc47043098eaa 0x5042ca87a3000a 0xd8440285cd0b86 0x116c45845af84f2) (w 0x1c7c0bc876b136e 0xba434686469163 0x1a3620c8495127e 0x2124470c2c310f5)) (q (w 0x22c422d85931256 0xac4295868d0ed6 0x10742d782ab055a 0x1c7c0bc835306b6) (w 0x2c405980db03ee 0x21ea2d7c2790dde 0x174432388730912 0x122655384610b1a)))))) (q (q (q (q (q (w 0x2cc05885af0ec2 0x1dfc13c83090dde 0x14cc1a987550a22 0x278c3fe81f70e3e) (w 0xbf2184c06501b6 0x4143f880e100f6 0x1c7c13882730206 0x16f40b7876a85fb)) (q (w 0x25404e82fd0e42 0x7940ef8663019a 0x1c7c1ad894703da 0x2a2c341811300ca) (w 0xd4c06d89e30ffa 0xf441e583cf0792 0x1292066c41d0612 0x10642c686170ae2))) (q (q (w 0x11d4156835d0bee 0x184c4cc871d05d2 0xd761588a8085fb 0x2c417e85718a56) (w 0x36c1a980cd0166 0xf3c4f187fd0e3e 0x33618483d10796 0x16542f3891b042d)) (q (w 0x17343e38251048e 0x16be0fb836112b6 0xd7c2dcc0010b71 0x17de1a987c70ab2) (w 0x38419b88670c65 0xb0c081810505be 0x85c1b886ab04e2 0xaac2fb858d0ba2)))) (q (q (q (w 0x44c032871f0b5e 0x1ff4545868303ee 0xd4c06d817913c6 0xc241e583cf0792) (w 0x3343b084610a66 0x7c40f781a68b5f 0x85433181590316 0x246c0f8c6ad155e)) (q (w 0x201412882470266 0x17de0fb871f12b6 0x198c0a388f1034d 0x7c63568aaf03e2) (w 0x1dc0f280830cc5 0x261439087f10676 0x64157801b003a 0x15ca03ac0750e3e))) (q (q (w 0x14ac292803303ca 0x41407080dd00ea 0x9c413982770206 0x179c30b85f703e2) (w 0x15642cf858d0a82 0x2bc05980b10b06 0x3343b084610b5e 0xf441e783cb0efe)) (q (w 0x44c032871f0792 0xc24545868303ee 0x36c0bc89e30ffa 0x21b4432403386a6) (w 0x279424a832d02d6 0x36c0bc835305d2 0x20e34a878680eb 0x33608887cd155d))))) (q (q (q (q (w 0xc9420c816509c9 0x1e442f38215040a 0x170c3e385950b8e 0x33206ec1f70b9a) (w 0x10e40b540cd8686 0x1e443d188af0a12 0x165400288730aba 0x20142e685c30282)) (q (w 0x2cc13c835306c2 0xd7a0b2c89d0162 0x5644d8416b81ba 0x1744157c21510f6) (w 0x5bc3b583570b1a 0x25404e872100ee 0x33405780b30cc6 0x19438f835b0106))) (q (q (w 0x7dc1a98a8b0d06 0x13fc01987fd01b6 0xc241fa89e30a36 0x8143a94325883a) (w 0x16542e383570432 0x5e43c385d90ba2 0x275221cc0db03ee 0x256c40282510282)) (q (w 0x44414d414183ee 0x1fec2b7859f00d6 0x4fc23b81e50b0a 0x14f42b982511442) (w 0xab4158851f0a4a 0x2a2c21c80b10282 0x1602035c35301b6 0xe42bc828f0e3a)))) (q (q (q (w 0x171c10c8205040e 0x1e1c1c685d90b2a 0x9dc03580b311c6 0x7dc38f832504e6) (w 0x13fc01980db0ffa 0xc241fa89e30a36 0xabe03b82ae8283 0x1564390858d0ba2)) (q (w 0x2cc3318095013a 0x5e404180cd015e 0x2a2c34180650e3e 0x1cd2192c1f706a6) (w 0x9441478579093a 0xaac170443986a6 0x21ec161843912b6 0x19438f85d10bce))) (q (q (w 0x9dc13981f706a6 0x156c0a144e58ffa 0x81c104800104a2 0x9dc27287fb0ab2) (w 0x1d84230832504e6 0x7dc18480330282 0x36c0bc89e30ffa 0x80c06440338e3e)) (q (w 0x7ec4e984b70966 0x15cc23a862e8193 0x25bc295852505d2 0x173412882470b8e) (w 0x5064e9836112b6 0x50e1b08a6b06bd 0x32421186170281 0x50619386828193)))))))) (q (q (q (q (q (q (q (w 0xf5413c84230419 0x80e0fb835307ae 0x83640686d706bd 0x1a0c42885870236) (w 0x2a8c37f81f7064e 0xcc29980db06a6 0x18ca184c7550792 0x18ca192c3ad0776)) (q (w 0x239c209893b075a 0xb1c45644238236 0xa341b8416782ce 0x17342e185950f22) (w 0x7dc1a9836112b6 0xf443bf84c90dfe 0x23c25d428d81b6 0x9cc29284e701b2))) (q (q (w 0xd4c20c85bd02ce 0x36c0fb853309d2 0x15ec2ba854d1556 0xa3415682b113da) (w 0xf3c38f83531516 0x1dfc26486ff0796 0xbf2047c0db07a2 0x2cc05885710e3e)) (q (w 0x1dfc26486ff011e 0xc241e883cf0796 0x23e38f80db06a6 0x262c37f87fd1409) (w 0x1dfc3c385d90b2a 0x23c264828d81b6 0x239c3aa42fd8eaa 0x21441f481408613)))) (q (q (q (w 0x7dc3c385d90b8e 0x36c14682fd0dfe 0x1d5404780330a66 0x24ec1ef86328283) (w 0x46c1848327051b 0xcb443d42fd8eaa 0xac43c887a30a56 0x21444ad857f055a)) (q (w 0x2c417e868304a6 0x1bfc0fb82790166 0x36c1a9877f14ce 0x23c019871f0a66) (w 0x13240a0c1410eaa 0x2144106858685fb 0x46c1f4877b0d06 0x50417e86ff03ee))) (q (q (w 0xcc29980db06a6 0x2a843b541418eaa 0x27433987210d52 0x262c37f87fd012a) (w 0x29b42ec86830b2a 0x36c100877f0f0e 0x7b418e420d883a 0xc76264820c85fb)) (q (w 0x8241b08237083d 0x8142bc88e3040e 0x9cc13b85c70f8e 0x1e1c04185d90ba2) (w 0x13fc18e86ff03ee 0x13a406d8353041a 0x8160a0808f0a66 0x27404a8a530e41))))) (q (q (q (q (w 0x8363bf8a6d0d06 0x26da11bc27906e5 0x1c74248855f0b1e 0x36c0bc838d1332) (w 0x1d218ec52b04f2 0xdcc18e835f01ba 0x1429585610b66 0xab415885290a4a)) (q (w 0x59413c80b30162 0x36c0bc83530ffa 0x83203ac77f0e3e 0x29b434180750226) (w 0x1e0a03ac0af0efe 0x26643e4848d0f86 0x8361a98397071a 0x1bfa18ec27307b1))) (q (q (w 0x9cc06e43d98992 0xfec49b871d00d6 0x8342c685e706be 0x14940fb841906ae) (w 0xd7400285b30a56 0x224a035c35301b6 0x1c8206ec09d0d52 0x19404a809d02de)) (q (w 0x2c4341806b0ed6 0xd6c1ec8a8b0166 0x107438f80db06a6 0x504102807509fe) (w 0x9e4020406b811e 0x108c3aa404187aa 0x23e0f688f680eb 0x46c03a83090519)))) (q (q (q (w 0x14cc01980758eaa 0x1a0c34888508283 0x127a0b7c38b077e 0x99c144850d0936) (w 0x1ab427a84f90902 0xaf431482e0840b 0x18cc539805908c2 0x1d8410283c50766)) (q (w 0x1bfc545868300d6 0x14cc1e8877f0992 0x36c0a083c90066 0x120c27b420d86a6) (w 0x257c2c18267034e 0x1a0c089820d051b 0x1dfc26486ff1516 0x36c1a983c907a2))) (q (q (w 0x1d8401986ad0a66 0x1bfa106c14100d6 0x29b434187fd154a 0x2a440a0806b0ec2) (w 0x1c7c24443578dfe 0xd4c106806b0ec2 0x2c4059827903ee 0xd5c0a080db113a)) (q (w 0x13d424089f6841b 0x11843944205840a 0x27dc1468a730767 0x8343bf8205078a) (w 0xd5c54586830226 0x1ab429980db06a6 0x50403587610066 0x1c4c52f820a8067)))))) (q (q (q (q (q (w 0x167c035c7fb0f8e 0x120427a41418536 0x8362618032840b 0x295a101c2030081) (w 0x143c3ac8203015e 0x1454386820d0dea 0x36c29984e90066 0x94c4e5887e851b)) (q (w 0x2bc14683578cf2 0x7dc38682330406 0x83437a827901b6 0x1454287875909d2) (w 0x2282146c0330a66 0x9e411986ef015e 0xd5c28a850f0eb2 0x9e437780af0466))) (q (q (w 0xa3410686f503ee 0x143c28a80db0eb2 0x1c0a146c5330066 0xf4428783578986) (w 0x107e2998033051a 0x19404e8a8d12fd 0x2a2c34381130466 0xd4c06d841f0847)) (q (w 0x14cc287828d07a2 0x29544bf441f8066 0x130c3378233149e 0x238c1cd80331116) (w 0x1e1c3c885e5051a 0x26cc4454489883e 0x19ba24dc34303da 0xcc536820d14ae)))) (q (q (q (w 0xd5c24480af051a 0x83601985330a1e 0x1e1c2ec85951315 0x122606d820d083e) (w 0x8cc0668a4f12fd 0x2bc20f8033093f 0x9e41468a6d0912 0x66c0c6441f841a)) (q (w 0x20142e681330b2a 0x107c211419b86c2 0x143c06d8353041a 0x83614680330a66) (w 0xca146c4c30df1 0x15f2106c20d0f5e 0x5ac174441f8a56 0x149415685b31332))) (q (q (w 0xd740b280050a56 0x2cc13c83d106a6 0x1002002c89d0162 0x1a1a0b5c4a51136) (w 0x205c2fe42e9897a 0x12264fd82090afe 0x1e62252c1f70276 0x22141b744bb8272)) (q (w 0x59e059816689cb 0x170c2ca81db0975 0x20041af41db8b9a 0x4e420f81da89cf) (w 0x17342e382070412 0x12fc33e41db83ee 0x165413c89f0883f 0x13c406897889ef))))) (q (q (q (q (w 0x8240bf81810b0e 0x15944f8827d0976 0x7dc4bd8aa70b1a 0x23ea027c4a502c2) (w 0x205c3d1836f015e 0x1f24340427d8f22 0x289a286c4b303f6 0x117437b451f89c6)) (q (w 0x14f63c9817c8a67 0x150643289bf0f91 0x1b841af846d0b85 0xc6c36f86b70da6) (w 0x13e41c584c3097e 0x1504058878688db 0x109c245835307a2 0x1e3419788490c96))) (q (q (w 0x1c5c30086070c0a 0x2022197c41906a6 0xeb451b4541896e 0x153620984151276) (w 0x189a2adc3ad1485 0x17342e485c70bf6 0x97612e86308abb 0x82a06cc54b01b1)) (q (w 0x7e42e5454b8b8e 0x205c310847711f2 0x158620c85c30aba 0x25aa06cc0d90b55) (w 0xd821c3c3df070e 0xb54390456f8842 0x34c04e80951256 0x15d6348896e8ae3)))) (q (q (q (w 0x13922bec07d034d 0x15d22c0c0b302be 0x10c22a0c2b10a82 0x10c22bac42d1466) (w 0x1c820a8c2bd02a2 0x194407405780ae 0xaf40a684568b57 0x16be04a85f088af)) (q (w 0x17f22d9c2c31259 0x4ec2c885690c0a 0x205c3d188188b7b 0x15fc3c981068bef) (w 0x7dc0b38207009e 0x189a310c35302c2 0x1f1c3c6835f1022 0x27a42e146278ff6))) (q (q (w 0x25b2314c35f0b9a 0xcb4432462f87ce 0x14ac2bf87910f46 0x7dc1a9835d0412) (w 0xf4413c86ef0162 0x37e06f81a6865b 0x14ae13c85bd13e1 0x4a63a781290cf9)) (q (w 0x11c42fd844b1489 0x4ec10589a50b0a 0x1a063ec88a28ce7 0xab42bf838d03a5) (w 0xd74402820909ce 0x49a0e9c1f706a6 0x27c449b810704e6 0x173409a81390b2a))))))) (q (q (q (q (q (q (w 0x7dc1a9835f09ce 0x239c2ad468d82c2 0x9d424b455b9276 0x291a24bc5070a06) (w 0x288c4984285850a 0xd7c2e187a307a2 0x1de450c450386a6 0xce2283c76f0e4e)) (q (w 0x12dc283892508e2 0x4ec10584e7048e 0x28b42e485fb0ada 0xce61af85cd0b8e) (w 0x7ec19c844f0a81 0x1d9219cc13b09ce 0xd4c19c8507897a 0x82c28184e68d23))) (q (q (w 0xd4c1af85cd0b8e 0x17dc4df851e8d2b 0x1134245833f11be 0xfec34a813b0eb6) (w 0x14c41e882a1122a 0x179c2e187a30d22 0x17342e38a2d0f8e 0x15821fdc35306be)) (q (w 0x139c24584b303f6 0x113409d83390a82 0x1d3438687510e9e 0xfee1a9835f07f6) (w 0x10fc0e282c70c61 0x1d6c2e58267089a 0x7e43ae86a10e22 0x4e409d84b703f6)))) (q (q (q (w 0xfec122820b040e 0x170c2e38817145a 0xfee1a9835f0b9a 0x14ac28fc4c30de9) (w 0x193c49f45618e9e 0x12fc1fd44f789ee 0xfe437243fb8716 0x13d4238844f1016)) (q (w 0x1734122854a8d23 0xce609d835f0672 0x82c2c2861b0d22 0x19cc3a7454b8276) (w 0xd4c27c82450a96 0x129a348c5070a97 0x12441f946ab8c2e 0x9d413d86e50956))) (q (q (w 0x113c405829307f2 0xf441c6891503d2 0x161430d857f0f46 0xd7c4bd87fb0b3e) (w 0x4ec1058587101a 0xc0453146d786a6 0x1d3c0f4844f10b6 0xd8415686d70ea2)) (q (w 0x186c406897b06be 0x16142c388170f46 0x13e4122820b0afe 0xc0627483530276) (w 0x4d401b85c70c61 0x1a5429888e30b9a 0x1b5e1e8835306be 0x61400f89970b59))))) (q (q (q (q (w 0x1242b687130f22 0x22c30f86170c2a 0x11c418f8315094e 0x1c443ae84f50d2e) (w 0x122c24d865f03d2 0xe5c1c683d1089a 0x99c0e280790dae 0x197c08a84f9048a)) (q (w 0xf44226848b0936 0x1a84388874d0eb6 0x12fc34883010eba 0x157200fc3fb01d6) (w 0x1a1c227892508e2 0x4ec105824504a6 0xa6a03cc5cd0b8e 0x19ec0f48253021e))) (q (q (w 0x17342d380790e9a 0x1d3443a867a80f3 0x19e42e38a1c84cf 0xd4c1af86950b9a) (w 0x99c1c5854a863f 0x99e1a9807906be 0xe2c180839b0ac1 0xc06133813b063e)) (q (w 0xc7e3a68a6d0cf5 0x7c25f82670602 0x99e08b8416803f 0x1aaa180c2450ce5) (w 0x113c27e862708e2 0xd4c245830107f7 0xefc4cf430183d2 0x19cc4ef44fd803e)))) (q (q (q (w 0xce41c584f9048a 0xce628384bf06a6 0x9ac12985cb0cf9 0x119423b88710416) (w 0x7e42b685c70bf6 0x17342e4855d03f6 0x4ec1af84e70a82 0xd3c33041f9889e)) (q (w 0x202c084810b082e 0xe2c180867d04a6 0x1bda0fcc35303f2 0x94c310826b8986) (w 0x1d743ad867b089a 0x13f419c84bf03f2 0x19144a5401f803e 0xc0625e86d083f3))) (q (q (w 0xc0426182370d71 0x1b2425f86c70892 0x290a11bc6c50d76 0xc9c473823d07be) (w 0x322193c3bf022e 0x15fc27087930fba 0x59c428829d092a 0x130c35c81f704f2)) (q (w 0x19ac12984bd0da2 0x1b1c20c8449064e 0xd4c11b86c3097e 0x1b1435d86c909d2) (w 0x255c2d7401f803e 0x326089822b013a 0x16f40b0810703a5 0x32438141d38276)))))) (q (q (q (q (q (w 0x113c25f876f03a6 0x227c3ac87270ef2 0x326287851509d2 0x8de48a85f51219) (w 0xd4c0fb85810659 0x4ec34a839707a2 0x12ac24882ca864f 0x15a430d8865005e)) (q (w 0xfe42bf85850f22 0x4ec0f4880b0416 0x9d44de4339889e 0x1e444a185fb132e) (w 0x1434104857f0b0a 0x7e4158815d08ee 0x106424588090bfe 0x113c11b81e906a6))) (q (q (w 0x1a541c6839707a2 0x25430e44e18276 0x2f4115802112ae 0x12fc27086f90226) (w 0x4ec2278237064e 0x35211bc97b07a2 0x13a193c22b017a 0x7dc44e81670162)) (q (w 0x293c03083270dee 0x1134245849b0cbe 0x8dc3ae84bf0eb6 0x13e075835307a2) (w 0xa4c0ad85291491 0x167c43987dd005e 0x1fec3c987910ad2 0x9e4104857f0b0a)))) (q (q (q (w 0x4ec1a981f706ba 0x8240fd81c6805f 0x270a0e3c5630afe 0x71c3d1827d0d96) (w 0xab40b1815d08ee 0x20242ff81f90562 0x8ac3a784190916 0x113c01786f5097e)) (q (w 0x1c343a881e90276 0xd4c064804f0e9a 0x1edc3ac404f8a2a 0x138420f407980f2) (w 0x32653686710cf6 0x42c32e8061064d 0xbc40586f50212 0x19e40f4844f04a6))) (q (q (w 0x3243a6870d0ea2 0x14541a9804f00f2 0x21aa027c01f0a1e 0x9dc0ad88710b16) (w 0x3262498a9c80f3 0x47a11bc59f0525 0x1b1c224848b0936 0x18dc36284bf0456)) (q (w 0x1b0c536866b06d2 0x16544db411f8da2 0x157c210864f06e6 0xb9c19e8491065a) (w 0x140b280b30162 0x1ae41ae8279113a 0x1aec3648353023e 0xda436186370d8a))))) (q (q (q (w 0x1454287804f0da2 0x8fc4d24005803e 0x7e1028481062e 0xa6c14f87130b3d) (w 0x213c218404f8282 0x256c2c282ab0ad2 0xe2c27c8245040e 0x1134346816103ee)) (q (w 0x12f44ef877906ae 0x7a420e835308ba 0x37a08fc00512f6 0x37e27d8483050e) (w 0x179c14c82770871 0xaca0a0c2470b3e 0xc058852301b2 0x5043e38aa706c2))) (q (q (w 0x12740fb8a8b048e 0x212c1a98931072e 0xabc2f8400383ee 0x27404a858d0ba2) (w 0x20c05780b1154e 0x1840fb872706a6 0x1e4447082e081b3 0x81c4ad857f0556)) (w 0x199c03080d9051e 0x1c9c2c080030222 0x2a2c34381e90ef2 0x6cc1f706a6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075624587687612708885578812771066477543430),(2,76473745596087082513244213),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,633901773232526013265198334005),(16,101165808402565),(17,127557309087877),(18,8154397717272777048200),(21,123709689569415),(23,172881056776401578539692467303461429837865),(25,9150346227178059522133),(26,2765522456601845538301939844172166859732738101),(29,101166278246535),(32,21104009699493417871500546526459371542),(39,2028451434957038707147371884724230),(40,12349218951),(43,42208019478226786686130367369223225476),(53,8458012418423302872950506252288006),(58,140754468929632),(60,454893802491338793),(64,68010157747885589478375558),(65,28412966877252667945926678),(71,38387195225416114324635665),(73,1117016417545461915),(90,2435213424755130548228),(92,824257697989820468),(99,136353871487108),(100,314470321581096005162735452204),(102,53332622688273),(108,345765434959382468826989866428273518878761),(109,6235476935654773530676),(110,74961924238790944835838109),(111,626466878998989526398349361309),(116,67103426624814250410000526),(121,127558718095493),(122,38388006954236044078727216),(127,4564094339509986466142754654273678),(131,1396163716931960851),(143,5192923331456536975470415330058281),(147,28317776298909169624835092882556359134184931999748),(148,76473745605105277890986012),(149,3984960646211910934569),(150,1153061707440685216),(161,56494705102122083274512523221138948124),(167,8707908163811694452869),(168,127558718234757),(169,810742502202318980),(170,1026919682362613892),(171,1026919682631049348),(179,3800421137435417001991),(180,262460819745340580137078677510),(181,33249445004549917436936224),(183,626472621581248701529483288626),(186,1035927981531660455),(187,1035927981531652230),(189,886398317425758372751909134373),(190,124833028297934009629335590),(195,68008866565876269909590068),(201,307041168527758110209454997532),(205,38551344259594473663749687125303812149),(208,115154243088435586265817129),(210,13245334270802591015013),(211,102266259734690),(214,61147003097275227364555517762478899266),(216,13208440781555660283974),(217,130870204740245898366582796),(219,572025878663061589),(224,1135034664815665316),(227,68457391975863814498378228632561696772),(229,1491011),(230,12349341831),(233,144297005627761394798537525490788721926185),(234,38388006945228844958466096),(235,77380661294707545201705110),(237,3802449937406207079913780417741906870249078790),(238,38387896264764402096791593),(240,10920940921525658525704),(241,9335047896876683018268),(248,16071280927896886090103477837132235023421031033423277234511922),(252,33249445004553216441319460),(257,172884047579944536825242499694486127812630),(262,761166618121920597),(265,38387453493361538668937248),(272,101717107875892),(276,1661896990164557884),(283,228702579818544),(285,1134990128218931324),(286,1153045214430617760),(288,67103426701361150826791047),(289,1139538264442904745),(295,76473118411300978417803400),(302,6247244621162532862840330309050374),(305,12987079838376621506589),(306,1139514621721690274),(307,1153045214430625949),(309,136904499298358),(311,9297996783847522795684),(318,8377090783555639093826377032065106),(319,21104029996760417319555382555177254953),(320,945882303675396962261567692846),(321,9150629996840839618717),(322,140200551743650),(326,136904633532470),(328,9335083926778918805666),(334,4501446951832616607794),(337,1657385142991847465),(338,216060880781411),(339,887298196832829572),(340,896305396087570564),(345,1459221259950268420),(346,15101239501),(351,1044961021926867077),(352,9298280535363260162217),(356,25994783133581884581265412),(357,262474119257666047147430658054),(363,1035945575865442438),(372,136899667673116),(373,13208337187768711438383),(374,923326993851793540),(376,932334193106534532),(378,210564865777717),(379,986377388634980484),(380,572025879065452597),(381,4612235513111425548336),(382,1657384043480358929),(383,126044093966893233981726768),(384,136900472979496),(388,9445872512798215635040),(391,100065692647478),(397,9445872501801958703285),(398,1819512527802261548),(399,68917036562010252407136341),(402,1139547060267884750),(403,136901479891080),(404,1657384043480211504),(405,465527215438950560121555613528082893783062),(407,172881056776406534531532793925617888714793),(410,309517956961044677848063229998),(412,95042366051627443905183277172869965553074764008300585),(434,13134568226422474448964),(437,2821381866274285367979866652445826586522345525),(447,3449173),(448,126035128804232467466305562),(451,1153060607929049248),(473,15369314437),(486,108202698242201285109932073),(492,17114791990),(494,9408956494009484296396),(501,139102919516317),(503,118211393142934),(505,269902968825080357342314709038),(509,348491185025003296058301641716412862300201),(511,13614134027244725207072),(525,12147802196),(529,5152348584548853302180057631350837),(531,107598235323386772274356229),(532,107598382910851808959504425),(533,77380587575318783771377861),(540,3925075450783760361640902047375131089886945326),(553,1121526065091354820),(555,127008962322565),(564,227056332455986),(566,348491185613292233344458930257890003009588),(567,139654017433774),(575,13429788191944442740780),(578,130307430326444),(579,138554371571884),(580,31133566345106710497402916),(586,38387232159450403762200638),(587,7748194942240954539450896461873196),(588,13503584176538181550126),(589,495453140125728785),(590,3579078225700204462112),(591,75261867946100856682168348),(592,1585320401322639377),(593,69827377422389),(594,463926290647785513),(605,421971238626495623837783361260723659489286),(616,11363649245956354228265),(618,4686036001304657494064),(624,2576121065840810937657517702291497),(626,28412966863738020437475350),(635,38387195225416113989263401),(641,38386973855493776128581683),(643,136904499511396),(645,136351589646468),(655,136904230830134),(656,229254349103186),(658,1787965337157812228),(659,68725651447861),(660,1823994134176776196),(661,4685936921012873895977),(662,9298280535363058737288),(663,1878069770264739893),(664,4685909894469455093830),(665,1121524412534521910),(666,1445714860993806384),(667,1860020734655873062),(668,108211478896886720403791879),(669,1841981044291584004),(670,15237452002731508555814),(671,3318029),(673,3481873),(674,1751958533056086060),(675,1769972931565568044),(676,5637570588),(678,633901772974240070492627402806),(679,3318043),(680,3416349),(681,2048751176628746425861783922286597),(682,3514653),(683,3547421),(684,69288037761435769936337489603378610182),(685,77380587521268987683143720),(691,3449129),(692,3481897),(694,3547433),(695,12544258903614411128869),(696,74961961145814082540478621),(697,1783483730447679532),(698,76473118411307575420452996),(699,1819512527466643500),(700,1842030525603495980),(701,14942340130748496445506),(702,837764099563708551),(704,28412966863738020437499911),(705,9408839379524223475862),(708,14056905430107817418788),(711,3137847),(714,3547447),(715,108202698242202934377373737),(717,80273342496875),(722,3579082725449863135264),(723,3547457),(724,101165808377992),(725,127555698237603),(726,262473514794756239832709087236),(728,3318085),(729,8560316187473632854087),(730,3318109),(731,1711436585126027349),(732,17614299425298978950484433854215503879),(733,14610298737421724516418),(735,1711436585126035507),(736,756685010740740136),(738,2793793),(739,3547445),(743,76170628499310057272410236),(745,3449175),(747,257522661221316971963724513287),(749,1026900988382969956),(750,13429788191944442880044),(751,954843394345042004),(752,123155436830816),(753,1134987379439861884),(757,1441184868859117585),(758,9371707178055021658238),(760,1143994578694602878),(761,963850593599782998),(763,15237582619218283315238),(764,3449189),(765,3481957),(766,886454532439467932373360123940),(767,272378244514577812723161440294),(769,3449191),(770,3481959),(775,307042076661112988414421516332),(776,819735405523927094),(780,33249445004553216239992870),(781,3481969),(782,1035908187637710950),(785,1008886589873487968),(786,810728206269186100),(788,2231322579063089544568692460011542),(789,107598382910851808959569961),(790,138548934582325),(791,9445746389467654258838),(792,6247244621162532862840330510475270),(793,136354073264332),(795,9371909852130196578344),(796,1445724206037172277),(801,38387453524886736060530736),(820,4612068853535994019869),(832,1445725305683034163),(836,314470019275912684102266372134),(837,563005482785480745),(838,17614360279955127799072612647803723817),(842,38386973855493776128516132),(843,1153060608130384076),(844,1531292599292977237),(846,1585320400853245984),(849,123707407269911),(851,574473093789347041394067308676),(852,8523422683936004055175),(855,170977615298589),(856,1035926878865449012),(857,68725986992181),(862,98966516506685),(869,210015244632123),(875,172881056634402428393423637493631265652777),(886,1441205211233746973),(887,38386863152510234679238678),(894,1720444885033345118),(899,11400574283493642354724),(901,1720444882952609847),(903,2287666511357552099350),(905,1878047778421571637),(906,968387732627292295),(907,13208440770560342286377),(908,1711436585126035509),(909,1720444883154198590),(910,15053020599039849799746),(912,136349240836228),(914,13208364209366676987945),(930,14647034586384019038212),(943,1819524075560099884),(948,945894393560854487196821405758),(953,17614319630945720442027993338986151940),(955,762603103169254499858438758406),(961,12618036870511105556559),(962,1720444885033271358),(963,1540282755446382614),(964,115465033918152339079282710),(965,1139547610023395497),(966,3416421),(967,1153045214430601376),(968,3383639),(969,3383607),(970,3416445),(971,37782916796576829731733536),(973,1720444884832018494),(974,12655038445049581330454),(975,1013432525396541492),(976,186923151450197),(977,3383679),(978,116558367064148),(979,123709488226454),(980,3121521),(981,123707407384712),(982,140754199969961),(983,17181909161),(984,9187491957590903980084),(985,810716109090488360),(986,1914090322020401200),(988,29319919527919614859722784),(989,38388006954232195318513696),(990,38387896242242555669512224),(991,12415565864),(992,3121461),(994,13577299091390355341329),(995,3416405),(996,2150190460839210870385628521054212),(997,3514721),(998,1445708813008764960),(999,2629941),(1000,13208422760010325221414),(1001,15101255815),(1002,1720444884831944759),(1003,140754199945385),(1005,999885439275024526),(1006,1396163717401862163),(1007,1616862093402497118),(1008,16711139414),(1009,92364614303784),(1010,14295900365),(1011,33249445004553216240173104),(1012,16643686452),(1013,138546787287092),(1014,139646433132596),(1015,1855536379099480096),(1016,262470492037476332793191841836),(1017,968383332164452484),(1018,572025877857714205),(1019,127557107761288),(1020,1013431426018943123),(1021,3416373),(1023,1153061707440685213),(1025,3136315825087020679204),(1027,136901278285876),(1028,31435797993682746101760036),(1029,454896551270359072),(1030,3514709),(1033,125909182636167),(1034,123709488152726),(1035,3383655),(1037,136354743525417),(1038,936862535100989575),(1039,140754602959056),(1040,1013431976714674336),(1041,1724948484660625468),(1042,76171071437359852419358856),(1043,139648111247486),(1044,10134519894),(1045,85838345315539250143535116),(1046,1391681012522254396),(1047,176475643224114),(1048,175925887311904),(1049,3121463),(1050,1121512867863625780),(1051,136901613240372),(1052,1720497661725851703),(1053,1396185707164614694),(1054,226503556562976),(1055,3121473),(1056,563017030140674077),(1057,2531625),(1058,3726512548007385571366),(1059,31434358922440823179313160),(1060,3514711),(1062,127558718496932),(1064,169328347856925),(1065,119989097627488584571437060),(1066,16980287693),(1067,562996686222671901),(1068,1135034664815788228),(1069,1612358492500041798),(1070,486445940870971409),(1071,37783433305411993916112928),(1072,1387141674270367780),(1073,1396183508611162150),(1074,12618144956902162448454),(1076,886458763938104537795170590758),(1079,56494339996462971996124667818021339180),(1081,1396185707164639270),(1082,1531277205324840989),(1083,169333179736117),(1084,1026920778988101686),(1085,1540282755446382662),(1086,2287666510258040504352),(1087,279256165802983456),(1088,98964972404764),(1089,4612235516959716245536),(1091,1711436586065240109),(1092,175925887238161),(1093,193520556818449),(1094,1711436586065633372),(1095,1715941285405974583),(1096,14021056788618216644668),(1098,9187307307807158878344),(1099,4612235516961729716306),(1100,1445724207111176252),(1102,4685909891720541560854),(1103,9482747975546707083364),(1106,15237582613717973393446),(1107,187470759460896),(1108,102767992528886347565015122),(1109,12987079838376353505309),(1110,26297162157928486757777430),(1111,12618144956902162473030),(1113,1540278906014556182),(1114,1711436586065690677),(1115,15385147554160458506269),(1116,1927609366165815349),(1117,101165607075976),(1118,9297861642867715055701),(1119,9150287691929185067090),(1120,1134986279256465449),(1121,140754200363177),(1122,101165137272968),(1123,12349259921),(1124,4649849670234526966816608124662051079144751110),(1125,139648782286864),(1126,1724939137671036976),(1127,1724947384947744828),(1128,1720444885033271351),(1129,14093884498192760496183),(1130,1715922041267961924),(1131,267426484283635801780595769380),(1132,1144034165945630846),(1133,15053034108739421585474),(1134,13208364209916567248966),(1135,1720444884832018526),(1137,423388948346871830),(1138,14899929286),(1139,1153060607928934560),(1140,1035944471051493460),(1141,12544902962344274600018),(1142,38388006945228844220153904),(1143,1067447680156934276),(1145,14020088513048594579485),(1146,1445725306757038142),(1148,13208364209916567396390),(1150,13577375654783514107952),(1151,1711437685778513980),(1152,68725651120160),(1153,3578947606465455996957),(1154,1711437685778587708),(1155,208915598762076),(1156,1711436584052031547),(1157,15237573608719084118071),(1159,14020966716625668907040),(1160,126035128849273411609469005),(1161,208915598639163),(1162,210015244607582),(1163,1026940575633997924),(1164,118207567093831),(1166,981902380337037398),(1167,4685968442362444513312),(1168,1139547059999326365),(1169,2941239),(1170,1148557009912430780),(1171,1585335794821480477),(1172,4685743240939995267094),(1173,1044960472104222856),(1174,8560316187477793636484),(1175,15532901661179784798246),(1176,3579091739247865643040),(1177,1441205211233591313),(1178,1720444885033402462),(1179,1396172513025081391),(1180,1153045214564835488),(1181,140752589545632),(1182,123707407540359),(1183,1720444883556876350),(1184,841829452995864776645932007428),(1186,15369732309),(1188,1616862093402554430),(1190,8560316187478397616260),(1191,169328817659957),(1192,101165808402567),(1193,68726255165481),(1194,14765695109),(1195,101167351988359),(1196,140752589668572),(1197,3136315825087490465842),(1198,17181712591),(1200,175926021685289),(1201,1013431976714698897),(1202,123709958094993),(1203,1013431976714305681),(1204,1013431976714305617),(1208,1657439569086054448),(1209,1441185968370745361),(1210,123707407540374),(1211,139103322153156),(1213,67),(1214,14130701413602044952646),(1215,101166412464278),(1216,169328482099229),(1217,981901280825409620),(1219,1153045214564941981),(1220,1396185707164614678),(1221,1396185707164639254),(1222,129757943210197),(1223,1950128461331185702),(1224,1616862088905768998),(1225,175926021578784),(1226,75264044941172565968494756),(1227,103367843513969610435764303),(1228,123314344747336099095494722),(1229,1044962120297414791),(1230,1139534415481462938),(1231,1153060608130425052),(1232,1441221703773904944),(1233,981897982156111924),(1235,17614319690372888063741565640026431525),(1236,4612235510914549547037),(1237,140754200363189),(1238,4612100396326377119773),(1239,1117016417478754461),(1241,1589831148581290032),(1242,116560313417863),(1244,1711436586065559597),(1245,122060220457095),(1247,1720444884026613847),(1248,30830486412040401280090116),(1249,2576128491667288936085707345477676),(1250,209461126332464),(1251,1153060607593382061),(1252,1585320401457225760),(1254,136901412306998),(1255,16710942774),(1256,16644284550),(1259,4685936921015491215398),(1260,16711139382),(1261,14093884489946423287870),(1262,139654687866982),(1264,1008926177124515936),(1266,210562651447381),(1267,13208364209916566986790),(1269,1387164214124494889),(1271,556753465871342752221904209435695251767302),(1272,11437445230550093045801),(1273,1720444885033345086),(1274,4686036001307274756144),(1275,140204377366732),(1276,140754200338616),(1278,1711436585125773371),(1279,51177428020752459749913281373636362293),(1280,129757943210021),(1281,123707407655048),(1283,2150158270771006118244577152786476),(1284,130869725246509817381969958),(1285,169878707732528),(1286,571990141716308016),(1287,572025875844210736),(1288,175932665479216),(1289,1652879341253935148),(1290,2251609940426824538008949281472556),(1291,3689691126247949647876),(1293,208915598762037),(1295,1387164214124421149),(1298,208915598770235),(1299,144296839210555928168030771995941166981159),(1300,229254349119573),(1301,2619734925730520383492),(1302,169328347815977),(1303,7305658333200229924999),(1304,1139532208941039644),(1306,981897982156128310),(1308,1135026966690889852),(1309,1135030815786934396),(1310,1035947774888738918),(1311,9445872506752445677777),(1312,1914090322020597808),(1313,981897982156013608),(1317,756690507694317608),(1318,10805313564),(1319,10804756496),(1320,2150158270771006118243477641142318),(1323,136900540342422),(1324,15237474528977861886031),(1325,7305698876042572267655),(1326,1932095923027591238),(1328,17614319690375003757757909580850020358),(1329,34894767857393082219737992989214444870743651532828),(1330,61148727136755672392880617003284004930),(1331,15100993705),(1332,1540340480276619346),(1334,572010484829167645),(1335,12655038448898946088998),(1336,136901278089268),(1337,16644235396),(1338,9335065932723052249140),(1339,8154397717272776999047),(1340,1117016414995521705),(1341,3023169),(1342,1117016417613070540),(1343,16644177969),(1345,69521499471817567128707157),(1346,9482765992151152566436),(1347,8560325195776425787526),(1348,9150630004536279687270),(1349,3579051201351647666205),(1351,129757741392005),(1352,16644497534),(1353,1035927981732978822),(1354,574473698252265855907775185030),(1355,141304157642976),(1356,4612172453919945277469),(1357,1657439573716615272),(1359,2535563671855448907461402672087084),(1363,8458012418423302872946657760264198),(1364,3984965138267136032816),(1365,17114792038),(1367,175928370511889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c14c869d140d 0x16e41b041418b3e 0x5963e388c906be 0x1a7413b827314a1) (w 0x2772102c2990536 0x179c10283f70d1a 0xf3c1e581650b3e 0x130c38181f701b2)) (q (w 0x1c9c3bc81e908ba 0x47c28a850f0eb2 0x366002841d06a6 0x1c603881990515) (w 0x28aa06cc0d90601 0x25ec34a85310272 0xfe430b84a8823f 0x12a20ccc04f00d6))) (q (q (w 0x169c30d829b07f2 0xdc43285d90baa 0x6664bd83530332 0x165423484bb0169) (w 0x17342e18139006e 0x1a5429888e30a06 0x91c27c838b06be 0x25ec1e88353048a)) (q (w 0x47c2d389a0806f 0xd4c1af88e30b9a 0x2a9c11b40b587a2 0x1be40fb82790166) (w 0x25ec1a981990916 0x11342458a40823f 0x22741b789cd0baa 0xe2c27a8471023e)))) (q (q (q (w 0xf441a98037016a 0x24fc4e640b583d2 0x170c14780b10f46 0xe2c1af893111c6) (w 0xf441a9824509f2 0x10c40138574823f 0x47c0ccc95b0556 0x130c25f80b503f6)) (q (w 0x2d622e841d06a6 0x2cc49f85590c8d 0x1ae43638279113a 0x107405a84c3097e) (w 0xa4a05ac97b07a2 0x2c4553859f006e 0x7dc13c889d0166 0x13e201bc97b06a6))) (q (q (w 0x18c208fc4c303c6 0x78e1498a2d04f6 0x47c1c58a310d19 0x91412984f90252) (w 0x18bc1c38a34823f 0x9c413c80af0dea 0x174408482930f0e 0xd4c035804f0b3e)) (q (w 0xb1c537836c8253 0x160211bc44d02c6 0x8fe11b828d03ee 0x8fc09481fb0331) (w 0x130c1a9801f03d2 0x25ec22e84bf023e 0xa8a094c41d016a 0xa3420a844d0676))))) (q (q (q (q (w 0xa4c13c85010dea 0x13c2cf86170212 0x7a41e4897b00d6 0x1bd408d854c809f) (w 0x2cc058804e80d7 0xf240f4806b1252 0x130c00f811f0252 0x10741a9845d097e)) (q (w 0x1406c897b016a 0x24ec1c38a42809f 0x1b0c22e801f0236 0x141a980b5009e) (w 0x17743da401f81b2 0x24c4306871d0bd2 0x15142bc8439093a 0x13a41a9827b051e))) (q (q (w 0x91c128897b07a2 0x191c1fc8520809f 0x122c49f8643123e 0x2734035c1e9089a) (w 0x24c205ac3d106a6 0xa3c2bc84911332 0x2d413d804f809e 0x10741a98251048e)) (q (w 0x1bec0f4897b07a2 0x195c03082e0823f 0xd8444582c30556 0x1e4440687cb10ca) (w 0xf441a9857f0b0e 0xa0438986468253 0x16c42cc84910566 0x1d7c2a387f10002)))) (q (q (q (w 0x4a451682070c62 0x9ec36b8397071a 0x1bec08f80b504ea 0x11744bd83d10986) (w 0x12444374001883a 0x944123815b03b6 0xa4c43989150a12 0x2a9c2cf858d0c8e)) (q (w 0x22742c084f70162 0x7a400081f704f2 0x25ec1e8841d06a6 0x1b1c323893e8003) (w 0x2c405984bf154e 0x1ae40fb8279113a 0x10741a980010986 0x13a000c97b07a2))) (q (q (w 0x25ec1e8835304a2 0x15d2027c27b04ea 0xd844a082ab0032 0x160427b80b103b6) (w 0x1bd40fb82790dde 0x1b0c20e83530986 0x2d622e87510e1a 0xa8c25383030c1d)) (q (w 0x94c0ed8142823f 0x167c2c6829313e2 0x10405880b3154e 0x130c37a81f704f2) (w 0x7a405a83d707aa 0x4361870d0ea2 0x145420e84e906a6 0x600280d9003e)))))) (q (q (q (q (q (w 0x1dcc0bf4005900e 0x7e29c82eb084e 0x5f43c685670fba 0x16843c98791102e) (w 0xd4c149859d0b3e 0x1060b0841903d2 0x1b84369827900d5 0xf441a984bf0986)) (q (w 0x104c473879e816b 0x193c25b898e81b3 0x362094c5090d12 0x1b7408d893b14ea) (w 0x435b8005016a 0x145405a86dc800b 0x1adc002850f0dd6 0x171c51640018002))) (q (q (w 0x2d651f84f4800b 0x171c30d8a2d023d 0x3660f485cd0b92 0x7dc13c8a0b10a1) (w 0xf5406c8142823f 0x1d7c554414387ae 0x187a0bec57b0c1e 0x7a4255817d000a)) (q (w 0x5f61558574800b 0x105c20a83bb0f3d 0x2aaa0ccc11b0a2a 0x8fe00086cd089a) (w 0x21d4129810f114d 0xa1e2468a148503 0x1c7c3b881d307b1 0x74e37386cd0ed6)))) (q (q (q (w 0x129c3f88a590c29 0x37c1438471038a 0x914128824709f6 0x1c4c3c189fe81bf) (w 0x16742cf87910ff6 0xa2e1a9849d0536 0x1bfc0fb81670005 0xe2c1cb828b01be)) (q (w 0x1ab438f87711262 0x12743b082810d06 0x179c102400386a6 0x1bfc0fb81650b3e) (w 0x127400183cf0992 0x1b340f4871f0ee2 0x74c3b583530dce 0xe000823f098a))) (q (q (w 0xf141a5806f0641 0x22ea037c481056e 0x1a341fb84e5015e 0x1bfc11a81f702c2) (w 0x44433180610992 0x1a0c38f87710006 0x1b9c36681e90502 0x13140e9876b06a6)) (q (w 0x1d2001c001047e 0x104a03ac7550a22 0xc03a40df87ba 0xa6a001c0010efe) (w 0x9141a181110f9a 0x120403784fb0cc6 0xf241f889f71242 0x91c06483fa82cb))))) (q (q (q (q (w 0xe3419c824504a2 0x4ec34a838b072e 0x1bfa064c1e906a6 0x32401b81d3899a) (w 0x7a438f8771086a 0xde27f83f50a36 0x186c1fc89970359 0x15fc2c2828b0f22)) (q (w 0x1b5c3bb8397071a 0x8dc035827b009e 0x1dac226848b09c2 0x13a41a983d1006e) (w 0xde0f4871f0ee2 0x7a4227802f03a5 0x1b3400187710e3e 0x82a017c0010dce))) (q (q (w 0x2cc0ed404f9416 0x1bfc13c87dd1316 0xd842e68595099a 0x1a0c04e85750556) (w 0x1c7c3b8835304a6 0x10d437386cd0006 0x4017876108aa 0x2740be895a8193)) (q (w 0x1b9c26686ff03ee 0x47c37f417d88aa 0x3240be8683099a 0x1b3400181e906a6) (w 0x401787610dce 0x326340887e805f 0x216c4df86cb144d 0xac40e388170f46)))) (q (q (q (w 0x20240b1847708ea 0x4ec20c85ff03f2 0x7a438f877106a6 0x122c366844d0dce) (w 0xc000802f0ed6 0x13a41a9814282fb 0x26fc16280d88287 0x170c3c887a306da)) (q (w 0x26fa0d6c48b089a 0x18341d4847f119a 0x9ec3af85450b6a 0x15140ae8182838f) (w 0x11fc16e860d0092 0x186c1b684a70586 0x192c19d856d0ba6 0x24fc321864f0c92))) (q (q (w 0xd7c1558307038e 0x91c0a181ad06c2 0x13a41a9825304a2 0x71e245844d03d2) (w 0x1e443d18a6306d9 0x16742bf81e283a7 0xd841af830703a6 0xd4c0a18237035a)) (q (w 0x122c22681e909d2 0x13c09c85ac8287 0x184331404f892a 0xb0c19d810b05ba) (w 0x167c1b682a30536 0x16143fd87910c36 0x13c13d87770afe 0xd7c1558307072a))))))) (q (q (q (q (q (q (w 0xd4c11b81ad06c2 0x7a438f877109d2 0x12027c48b089a 0xd7c183838b12d2) (w 0xf5406c811b06c2 0x50c02783c907ae 0x1134245817d038e 0xdc3aa802f0ed6)) (q (w 0x1c7c3b884e906a6 0x400186e70d9a 0x1605e830e8007 0x692017c23312fd) (w 0xa844e040378892 0x2060068080809f 0xb0206cc22d0521 0xe9c4d641438f16))) (q (q (w 0x69615082ca82fb 0x29e2006c00d0481 0x119419a41ad845a 0x74e23283f2838f) (w 0x175a0edc2a10f91 0x119c14341e38166 0x8de1ac849c840b 0x17f20fcc44903f1)) (q (w 0x11340d0423f8276 0xc6421584d88343 0x14541db84f506ce 0x50e11781428483) (w 0x32128c25f116d 0x95c0a0400d85e6 0x169c29e829b0283 0x17342e187c7079e)))) (q (q (q (w 0xe6c11b835f1262 0x1dca11bc353021e 0x41c0bf8539084e 0x1e4440b853d0bf6) (w 0x170c2e485950ada 0xe2c0e2835f0b9a 0x145418d899f04ca 0x27c34382370eb2)) (q (w 0x1064225823103d2 0x1de435a83530eca 0x1284333423782c2 0x17c42b580510f96) (w 0x83c099809702fe 0x10bc49785a08503 0x914279829b050f 0x1a1c087839b0502))) (q (q (w 0x7a43ac8151013e 0x8c44fc8515089a 0x1c0c0b0823708ba 0x8de0e5876f0da2) (w 0x7a140c3531261 0x205c29e85fb020e 0x17242ca856d0f22 0x5841a985cd0b86)) (q (w 0x12f411b401f8832 0x8de00084bf0986 0xa2e536809f0cdd 0x26fc253827503a5) (w 0x169c3d1861b0526 0x17342e185c90646 0xeec0e2835f146a 0x7a4245838b075a))))) (q (q (q (q (w 0x14cc4cf824504ca 0x13644fc831b088e 0xa2c37a8515106e 0xd4c34984bf0df2) (w 0x692145c1cb0402 0xa3e0af828d860e 0xa46100823108d9 0x29b433d867f065d)) (q (w 0x1d44020874c853f 0x26ac1228447053e 0x9e41a98a830522 0x27bc46d4041813e) (w 0xd7c1b085950ada 0xa8600f86090c32 0x7a41af85c50525 0xa44122899f0716))) (q (q (w 0x10613c83530082 0x1c5c24582a113ad 0x12540f1875103d2 0xd4c20c844b053e) (w 0x2a0c18f816104f2 0x10604f80410a2a 0x1ae1a983d100d5 0x26aa094c48b0251)) (q (w 0xa2c25f804108ba 0x411b84c30396 0x2bc463866083c7 0xf4444e80cd0462) (w 0x1aa148c2790e9e 0x284406a406b84f2 0x15a402a80bb0b46 0x4cc04b817f0c46)))) (q (q (q (w 0xa1c149429f841e 0x7a414f824509e6 0x8c40a8806b089a 0x78c28a829102c2) (w 0x72c25f804108ba 0x8dc261828b04f2 0x130c35c40418002 0x46c2ad899e80d7)) (q (w 0x27c3358a6d0d86 0x194a0f1c23113f2 0x227406680af118e 0x78c28a86c307a2) (w 0x104118806b04f2 0x832000c2370002 0x8cc00040418892 0x1e2c211875880d7))) (q (q (w 0x276403584bd0dd6 0x22ba035c00106a6 0x33616186490ba6 0xecc089800501a9) (w 0x19437c84490dee 0x1bec337820d097e 0x147c1198a6d0986 0x1ac00082330f16)) (q (w 0x29b4057849e83c7 0x8de13c83d1113a 0x1f1c553856f0411 0xa1e2ec85d10b8e) (w 0x120416b805106a1 0xb84172842d0662 0x11240cd874d0556 0x1d443a78065041a)))))) (q (q (q (q (q (w 0x8cc25f84d90a2a 0x118c1a98369046e 0x66e000806b03c6 0x222c0578a4f005d) (w 0x174c3e5836f1156 0x1ac428486490c9a 0x66c3d984bf07a2 0x13a403581e304f2)) (q (w 0x1ae000817906a6 0x1bdc37d844901b5 0x16ac06c84c3139e 0x1ac231822f0402) (w 0x112444f419b8002 0x12fc3b789ab01b2 0x13a435a877901b6 0x1ac23184bd0402))) (q (q (w 0x33449f41e38002 0x27c0a48a83125a 0xd6c25f8065132a 0x3361e883f5045e) (w 0x118c0668065049d 0x11243a640cd845e 0x1a7c3a780db01b2 0x12fc26c85150ea2)) (q (w 0x8440f18279019a 0x1ac100822f0336 0x1dfa000c00108c6 0xf7c53e406b80ea) (w 0x1a0c5368a90819b 0xcc22387550506 0xc11380010ee2 0x3720cdc00314ce)))) (q (q (q (w 0x2a2c341835b0ae2 0x1bfc373841d06a6 0xc01984470336 0x37600087550ee2) (w 0xcc06e84490ed5 0x37600087710006 0xb0c0ac84371511 0x191c43288730a12)) (q (w 0xd4c2ac82870b1a 0x9e40fb84470e3e 0x227405880b307a2 0x43b8803302f2) (w 0x5940378a7e83c7 0x15f4390406f93ee 0x9c408283b30486 0x1ab404a858303e2))) (q (q (w 0x16342cf80650226 0x1c7c0fb81670ab2 0x111c262876b02f2 0x1dfc03787710066) (w 0x3743b0800303c6 0x1d541a98a8b0d06 0x4373819b0dfe 0x86421b837080df)) (q (w 0x16342e8806f015e 0x59c0bc871f0ab2 0x78c3bf84c50ed6 0x1dc4019875501ba) (w 0x1bfc37381f70006 0x1be1a980010336 0x2c41438a691255 0x19401a80830166))))) (q (q (q (q (w 0x111c38f835b09d2 0xfd43b880030066 0xd4c37381f700de 0x66c37f8279083a) (w 0xfd4000806b0002 0xcdc237403580de 0x11c52d82e3088a 0x151a035c2d502e6)) (q (w 0x283427181e503be 0x27443418253053a 0x29cc30582a500d6 0x1dc421a845708a2) (w 0x1d840fb844702f2 0xb82035c0650efe 0xdac3ed82ab007e 0x24fc0ac83c90126))) (q (q (w 0x9e42c6864710e6 0x1bba041c9d100ca 0x283206ec2790406 0xf24129896514fe) (w 0x191c041893f0d06 0x1ac3b58167154e 0x2bc13c8033088e 0x5bc01a80dd0162)) (q (w 0x1dfc001835303ee 0x1c7c373806f07ea 0x66c37f84e90ee2 0x1bc1fa80750002) (w 0x29b434140038002 0x43bf8003013e 0x13a01ac0010eaa 0x129a035c4910916)))) (q (q (q (w 0x255c285406f835e 0x88c05e811b0042 0xd84158806a8107 0x1ae3c887c706da) (w 0x437f80830005 0x27c3414083806a 0x1674035859e81bb 0x9e41a98299123e)) (q (w 0x3fa035c0b30162 0x7cc4b2819f03a2 0x234012808b0372 0x25c051872100ee) (w 0x9608d8061069e 0x186c1b082ff14c1 0x168c1eb83d50f8e 0x42c14c806b0b3e))) (q (q (w 0x27c34180250cc6 0xd4c05780b10166 0x9e4001871f0ee2 0x20c3bf844f03d2) (w 0x1ae00086cd006a 0x1c5c17f815f0349 0x205c30d821b06e2 0x167c2d187930f22)) (q (w 0xf5c22783530b3a 0x13a045c6ef07aa 0x86c3ee837102be 0x29cc2ca87910032) (w 0x942e685c3003e 0x42c076866306be 0xa64149809f0d06 0x1ac37783d70116)))))))) (q (q (q (q (q (q (q (w 0x1b340f4844f006a 0xc38f877106a6 0x43bf808304f2 0x2a404d80568033) (w 0x29b40d68754803f 0x11243b5801f0d06 0x64019822d088e 0xc3b8835b083a)) (q (w 0xa3200cc0010efe 0x1f541b0835f06fa 0x1e443d187c710f6 0x16742cf84910916) (w 0x198c0858299123e 0x1bbc05780b3004a 0x7a413c877106a6 0x21200fc6830d9a))) (q (q (w 0x6c1c5801d12d2 0x150c1b0835f1282 0xa642cf85a30f8e 0x2cc01286630216) (w 0x1c7c1a980af0162 0x1a0c08d86cd03d2 0xd84147835e809f 0x1e443e3821b06e2)) (q (w 0xa642ce859f0f26 0x29cc01286630216 0xd4c3b5845502a2 0x1a0c36681e90ee2) (w 0x186c5328410804b 0x18a42c8838b074a 0x584245844d0436 0xf5c1ea804f004a)))) (q (q (q (w 0x1c7c1a9801f0792 0x1b3408d876104f2 0x36401a809f0d06 0x1ab427480190ec2) (w 0x43bf80830006 0x7e491843e8033 0x9600c800107b1 0xd4c498810f01b9)) (q (w 0x37201ac0030002 0x401a804f8736 0xa2407440358006 0x6401a807480af) (w 0x9cc0a0406b8002 0x1a0c08782990536 0x17343e385a7013e 0x20e0f4871f0ee2))) (q (q (w 0xd4c041804f06bd 0xf3c1e580030002 0x64012807500d6 0x5fa012c0010d9a) (w 0xb54517404f889a 0xd0c390866302e6 0x179c20180970146 0xe6c3b5835f0f8e)) (q (w 0x1d843418449021e 0x1d403280d9013e 0xcc3568353015e 0x400180190ee2) (w 0x1c8401681a480d7 0x25c05183710d3a 0x170c3e387910bce 0x1124087839b06be))))) (q (q (q (q (w 0x36404f87610d06 0x1dc401986ad06a6 0xf3c012806b0006 0x1d400080350796) (w 0x1262000c0010032 0x38408140039426 0x9611e80de8033 0xc94019c3e51271)) (q (w 0x1d542888309004a 0xd60648294804b 0x1e6a035c493123d 0xb5415440758fa2) (w 0x1d7c03585768107 0x104c3f2879e80d7 0x22e4d98400810b 0x41204dc53f0aed))) (q (q (w 0x1154426407b80f6 0xec41e086328153 0x3261a482e48167 0xafa06ec1e50ebd) (w 0x95c2bb40df829a 0x37414d40e98492 0xd3c17240dd852a 0x4ec09a812681db)) (q (w 0x1e742c7878881ff 0x4161e882791316 0x7a412b824900d5 0x7dc07f406b81ba) (w 0x194a06ec2110396 0x253a07fc1e903da 0x28433c41278b8e 0x210c105414184a6)))) (q (q (q (w 0x57e06a8049030a 0xd9a0b2c2531015 0xe24319416f8762 0x66e129866e830b) (w 0x22b410c84b5003d 0x6961a2840e803f 0x1d620d6c349081d 0xe7c20141af897a)) (q (w 0x746050866a8373 0x15ea0f1c0a10d0d 0x1ae4e4806b04c6 0x7c646f84b104f9) (w 0xa6c14a81e50639 0x6e619f81b883e7 0x26fa101c4770851 0x9dc4c9420d8916))) (q (q (w 0x3a62bd81f301d2 0xae4032846105c9 0x8b605888528437 0x7c2074c1b901d1) (w 0x20c17041f18f46 0x37c03280990572 0xc54188842c8107 0x2a4097808281bf)) (q (w 0xb5c42a80108107 0x86c0b782e10662 0x17b2054c2b900ca 0x259a0b7c0d50132) (w 0xf7c51e41238246 0x43c0888650845f 0xa6c3e784d0846f 0x1ae2121c10f04a6)))))) (q (q (q (q (q (w 0x1dc2124c6d104f2 0x1f9a127c767097e 0x217a12bc1e9089a 0x114a131c3a104be) (w 0x7a4121427d8572 0x15a4500817e8487 0x11cc22784a68507 0x2d40a88720850f)) (q (w 0x2d20a8c7d305b2 0x9b2144c3ad128a 0xddc27c89c702a2 0x267407c80e501ce) (w 0x103c209811705de 0xa2439b40e5875a 0x4072874681cf 0x3961d6840f01ce))) (q (q (w 0xa64073ca7b0951 0x1bcc24581ed04f2 0x130c3f0865b0e82 0x11c419d84bf0982) (w 0xa5a07cc3ad09ea 0x9e40f6848b01ce 0x1bc432c87310e76 0x12fc25e84c30512)) (q (w 0x91423880f90002 0x42407284f909ea 0x104c08e840f0676 0x1abc4c540e5875a) (w 0x1b2073c6ff03ee 0x436d406d8136 0x1e341b2409b8db2 0x47638389ea81f3)))) (q (q (q (w 0x260a0a8c3e11271 0x270a136c91d0002 0x1092144c2590496 0x19243c6860302f6) (w 0x1bf424581d50c8e 0xbea0bdc4730832 0x1bc20eac27909b6 0xa4a145c6f30002)) (q (w 0x65c137428d84aa 0x1f420d1c1a3025e 0x1814327879b089a 0x5844f885910b2a) (w 0x2a5402f81f484df 0x4bc00781970312 0x1842097c19d0262 0x2400981318986))) (q (q (w 0x420d4189801e 0x1a6c00782310346 0x118c09741978982 0x62410884350466) (w 0x9bc2e0412f8d5a 0x122c0c48279025e 0x2400781970c4a 0x17c2097c6ad0026)) (q (w 0x4c356812f097a 0x1a92004c00f0012 0x263568009097e 0x1e3a007c3bd1041) (w 0x112c0bd4013876a 0x136c11484a6825f 0x62623984490916 0x20520cbc3ab0825))))) (q (q (q (q (w 0xe4c277419d817e 0x8a623c84ea8347 0x2162137c4c10e41 0x254c48b828f88ba) (w 0xbc415382f70c66 0xa46274800905da 0x9b214bc9530bb5 0xa9c14885e312ee)) (q (w 0xbdc17682f104de 0xa3c14b42918012 0x9bc153826d0bc6 0x2417b82ed05e2) (w 0x16fc257811c852f 0x113c09d8589111a 0x13a414785db08e6 0xa9c1b3838b05da))) (q (q (w 0x4c208ec2970012 0x11742ba413183ee 0x5c0988243122e 0xd9c08e85e30786) (w 0x5e410082a7052e 0xbb4178829113c2 0x5e390800905ee 0xb6c170806306a1)) (q (w 0x118c03282e080c7 0xa9c00b85c10c66 0xbb417882f70552 0x1042ef40178012) (w 0x18740a183670bb6 0x12fc16d80630816 0xaa4153859b0fae 0xbdc231826f123a)))) (q (q (q (w 0x189400482ed05e2 0x1c5a020c721002e 0x12f430e85f1006e 0x1042e08611097e) (w 0xbb4274828f0bb6 0x1c842618009054e 0x178c053826c8083 0xbc417b826f0082)) (q (w 0x5c312800905da 0xf9c08d800c802f 0x1061a582de801b 0x11cc44687a90951) (w 0x25c05185f280c7 0x14c02c85f2823b 0x2e00580168263 0x90e1a4802b002a))) (q (q (w 0x20c2096c5130259 0x17aa136c4f1107e 0x106446b426f8222 0x25140aa429182c2) (w 0x9bc4654297804e 0x94c10587fb0b3e 0x4cc36880a10d0e 0x1a1c129815e84df)) (q (w 0x111c41380a103d2 0x1b44052826f0266 0x5540a981bd131a 0x13a0afc201014a) (w 0x94c0f1404f83d2 0x5fc2b287fb10c2 0x1b440b081e9089a 0x9be12a887c83c7))))))) (q (q (q (q (q (q (w 0x6f40f1827d0edd 0x804099815502a6 0x9c0af822b0e06 0x556100829682a7) (w 0x236400680990be1 0x5541dc83ab076a 0x1dfc05281530eb2 0x294413816e82a7)) (q (w 0x22220aac2330236 0x82c0afc7fb0b3e 0x144333823704a6 0x2942f880a10d0e) (w 0x1d6411981330132 0x1fb40a9877f02aa 0x11ec27841538e76 0x42c14d415584c2))) (q (q (w 0xd24412416f84b6 0x78e15e8a8f05ca 0x8de13c81f710fd 0x1e0213ec4bd0e75) (w 0x9f425e87590482 0x2644ab85e2852f 0xa7608d8241014a 0x28340f680510cc9)) (q (w 0xa5c05280990bc6 0xd6c3f5862d07ea 0x1c0214bc2410142 0xa5e1208297053a) (w 0xd4214ec6bd04d9 0x9e426a429f8666 0x12fc37081e9100e 0x662150c7bf0d7a)))) (q (q (q (w 0x46c28a83b7010a 0x1af441188d0810b 0x1b7c0bd86e08333 0xf24375845d08b2) (w 0x1adc08d8415103e 0x1b8c26c844701b6 0x130436d80010dd2 0x1ac40f5806282f7)) (q (w 0xd3c22c86df0caa 0x1adc26d833b08ba 0x1b8c26c844701b6 0x130436d80010dd2) (w 0x2232031c80702f6 0x27e426d86df111e 0x12fc36986eb0dc2 0x1b6426184bd052e))) (q (q (w 0x284150406380c6 0x18c04286e9106e 0x186c4b8881e82f7 0x13c40ea863d0dd6) (w 0x24e44d142a188e6 0x46c1de83af0f3e 0xcec47686ea8547 0x1af415182670ffe)) (q (w 0x1b7c239844f0542 0x18c3df81e9106e 0xa8622f88c280c7 0x1ba426082970135) (w 0x1ba4042809a8547 0x9fc504864e810b 0x11340f489f30252 0x1adc0b086e30daa))))) (q (q (q (q (w 0x1b6c25f86e10542 0x12f437582790982 0x130404284c30da6 0x11344f3883a810b) (w 0xa3a13fc48b02c2 0x61a147c2b50572 0x42435e802f0176 0x63c0ec829909aa)) (q (w 0x1943df85a702b2 0x1924301827f0d6e 0x9e44f9864f0b2a 0x144c37585150dd2) (w 0x69c0e281c68543 0x7b407181470952 0xde41c4842f015a 0x268c41285a90caa))) (q (q (w 0x10342058345069e 0xb8c3fb833b080e 0x7f422182c3058a 0x1b54347821d096e) (w 0x1a8c325861b0916 0x180c13f86b700ca 0x27cc32785950c92 0xa3c15086e904f2)) (q (w 0x117c26086db0766 0x180c13f86b70f7e 0x27cc32786490b2a 0x1ba428986eb04f2) (w 0x1b4a042c0850a2a 0x29c404280ad8986 0x7640138190810b 0x252439240e380b2)))) (q (q (q (w 0x20dc13c86b1034f 0x1b8404286df0f7e 0x12f437584db097e 0x23e40b080ac838b) (w 0x21436f8449006e 0x63409981f883fb 0x7f435b805901c6 0x112401b88f902b2)) (q (w 0x1bac0e286b108e6 0x1b8404286df097a 0xedc4aa40e3897e 0x4ce37484c10136) (w 0x34420b40e381c6 0x54406787a6838b 0x54626b8062819f 0x7f6375851300c5))) (q (q (w 0xa7210ec89902dd 0x6240fe427f8212 0x21436f81e90d7a 0x16c1c58007030e) (w 0x116437084630d6e 0xe2c0a8813301c6 0x54609980e3010a 0x48433683a704fd)) (q (w 0x22341d3888083fb 0x1bac26d86b10342 0x1b6423981fd025a 0x116405286b70dc2) (w 0x1b7c09980e308c6 0x1baa071c151010a 0x214031413387d2 0x26a0a8c4050716)))))) (q (q (q (q (q (w 0xda40a886e9076e 0x7f61f186da82a3 0x255c312415182a2 0xf240cc80ac84ff) (w 0x1e8c41c41998266 0x4cc26d888d0c6a 0x1b6a147c0850dbe 0x1b4c2a484cf0f42)) (q (w 0x223431d837f051e 0x21436f819901d6 0x9fa0ccc13309b6 0x1b4c41b8121012a) (w 0x1af4467427f81c6 0x21436f84db11a2 0xa3e05681330792 0x96454f429d8142))) (q (q (w 0x3d40ea84910496 0x113c0f481dd04f2 0x11cc26d87bf03bb 0x11cc26d81dc8543) (w 0x664056829d0db2 0x21436f83c90266 0x7f20eec6d50dc6 0x61a06dc6e301b6)) (q (w 0x112437080650d52 0xa840ee86b701b6 0x2b4147829d0db2 0x21436f86e30daa) (w 0x36e0cc81330792 0x21406880b5082d 0x1ba428a82a302a2 0x21405a40db81b6)))) (q (q (q (w 0x87205ac0db081e 0x1ba423986bd074e 0x195433681ed016a 0x1b7c20981250242) (w 0x2d636c80db010a 0xe2c04280630dd1 0x33c1514063816a 0x18c2748a750136)) (q (w 0xe2c0bd4063816a 0x18e03180db12b2 0x2d63df8717106d 0x1c5c0c4827f0d79) (w 0x18403286b701fe 0x145437486e1006e 0x1b7c03185130dd6 0x76444a40cf810a))) (q (q (w 0x9e40b089f50d6e 0x33c3d580b90da6 0xdc47c8159016a 0x1ba437086b10892) (w 0x21436f80e30a2a 0x18e03185130dd6 0x18a042c0ff02dd 0x9e44eb4063897e)) (q (w 0xd6c260809a816b 0x218c0d3409b8dd2 0x1c94304859502c2 0x33e26086da8173) (w 0x9e4226812907a2 0x1b840b080630dba 0x20dc35b84bd0dd6 0x58409440db897e))))) (q (q (q (q (w 0x2b4071c44d04f2 0x1b7425f86e107a2 0x1b6437480db0482 0x12f437586b70136) (w 0x251434b40ad819e 0x1ec405640cf90aa 0x3fe0bc87be81b7 0x2d40ac80a50d4d)) (q (w 0x3fc03280a90dbe 0x1b8406d86dd07a2 0x1b4c26086db097e 0x1b6405684c308c6) (w 0x12f437586e90136 0x165430188688137 0x36e1cc8280815b 0x141432780ad0c91))) (q (q (w 0x3fe22c84d8815b 0x130c37588d30da5 0x1da2094c09b097a 0x4ce24588170f46) (w 0x1ca0a8c3c911c9 0x3e430b4073837e 0x5ee13c893281f3 0x18620c3c4db04c5)) (q (w 0x9e424580ad095e 0x112407c84a68333 0x8cc36740f98916 0x1d7c186857a834f) (w 0x141427684ef07ae 0x1e8c32089bf126a 0x6fe26d857f0b8e 0x285a0eec10f1351)))) (q (q (q (w 0x7f61b0835f060e 0x98e35f80010d81 0x1d1a0bec17d10ad 0xe0213fc7370002) (w 0x194a140c3550726 0x79c0b74085810a 0x2640528016851f 0x72418187f0853b)) (q (w 0x244c14d829509e2 0x46c19342a1921e 0xeac1da86328547 0xa4c41f88fe854b) (w 0x362149c27904b6 0xed40d640d98012 0x20e2308082835b 0x75a0bec25f02f9))) (q (q (w 0x20c05441d78012 0x2a622582908107 0x78a10ec25b0439 0x43c074405d80ba) (w 0x78e48382a081d3 0x13ba035c10f00d5 0x3ca148c4dd06f6 0xebc4c340f388aa)) (q (w 0xa9e13c80ac8543 0x104a154c10b12e5 0x14541df823d045e 0xd1451e422f8ed6) (w 0x8bc20480e5047b 0x1cc43b585150fca 0x145413387410002 0xf8c117c76b077e))))))))) (q (q (q (q (q (q (q (q (w 0xfac11e841084cf 0x8f611783bf022e 0x8f41f083db1479 0x45c007422f845e) (w 0x8a2117c22f04ce 0x44c00c4229860e 0x65e1ef81968033 0x1d8c367852b0ed9)) (q (w 0x8f622e846308b2 0x424090862d10fd 0x31454a426783ee 0x178c0148027150e) (w 0x32c048892b0086 0x32e4ba86ce8123 0x173a157c7ad0d9d 0x17437482670b52))) (q (q (w 0x19413c84630286 0x1c0423182970122 0x144c3c084bf0986 0x69c36780cb055e) (w 0x27c425f876c80bb 0x1a14428857f0f26 0x28ec51c8417077a 0x8c437481f700ba)) (q (w 0x1e04115870104f2 0x230408f4091897a 0x1054342862d069e 0x17404883df0542) (w 0x8ac38084bd0f02 0x46c49d82310dd2 0x1d8c252876c8123 0x1ba402e89f901fe)))) (q (q (q (w 0x178a065c4c30e02 0x28c07fc055012e 0x2ec2f1411f8196 0x28c08f85a90f56) (w 0x246048811b0196 0x18b2065c0210bc5 0x1c042f18929013a 0x2bc05e80bb016e)) (q (w 0x1740f485130f02 0x255c065411f8122 0x1f403840cb8456 0x6412287db01ee) (w 0x178c4da8a0d01c2 0x1c0404082010f02 0x6426980208033 0xd241a780810196))) (q (q (w 0x1740f485131476 0x24420684070816 0x3fa00cc35b023e 0x8c4038c0d50042) (w 0x28c11d407d8136 0x26c03e80818176 0x66048840d0032 0x18aa03ec0810135)) (q (w 0x1d8c03c844f03a6 0xaac15e83d507ae 0x16c16182e506ea 0x2ec05b85e30046) (w 0x1c8c3a48353047a 0x7a449482470032 0x21242c6878d00ba 0x2f4380898b0b26))))) (q (q (q (q (w 0x2bc289878100fa 0xa0a00cc0bf0122 0x5840f4819908e2 0x14ac2c88763089a) (w 0x8f425f876d13e2 0x144c3c0805d04f2 0x130c38040238122 0x46c03840238046)) (q (w 0x64011809b0462 0x1ce426982968033 0x2e200cc0910032 0x113447e40238916) (w 0x3841d7838880b7 0x1c61d5894480bb 0x1df203cc0190ef9 0x11343b6407d897e))) (q (q (w 0x1db2040c6cf00fa 0x1224367407d80fa 0x6c0fe409183ee 0x15a440681070302) (w 0x15fc2c285870f26 0x59c0b088030412 0x204048835303ee 0x6e374807d0d9e)) (q (w 0xc7410a8aa70b19 0x4d409d81f70eea 0x2c439181390a52 0xd4c0fb816702c2) (w 0xaac1b040918d9e 0x15a40c1804905c2 0x16342c881e90f8e 0x24400f82190586)))) (q (q (q (w 0xd4c0fb81610102 0x4ec3b1877d08ba 0x1ba403e801b0d9e 0x7e15b80408037) (w 0x24c2020c09f1151 0x178c0288665021a 0x27c05180970d0a 0x1df404f88bd0462)) (q (w 0xd4c03c87570036 0x169c2f380e880fb 0x10434285cd0f8e 0xd4c3918775013e) (w 0x1f41e583cf0036 0x1df200dc0790eae 0x6e00d87010986 0x6c3d78079152d))) (q (q (w 0x13043be401b8efa 0x29c39c801b0e92 0x1e606189508083 0x27f203ec1ed02dd) (w 0x2061258275138a 0x246247815d0879 0x1e4c3c888b3042d 0x32e1d382928163)) (q (w 0x43c12d83a10b49 0x3a61cc89e481c3 0x1b7404d81290a92 0x3de26086db00c6) (w 0x1bac3e583d1124d 0x26c09484bd0c9a 0x130436d80630dba 0x9e4376406381ee)))))) (q (q (q (q (q (w 0x96c0f184028137 0x70c47740f78742 0x18e03186e681ff 0x196a08fc25f129d) (w 0x2bc557802f0232 0x12cc28a82170e7a 0x192c4f9879b0e92 0x4a613c85a30b22)) (q (w 0xb0c0c78a9b05c5 0x186c21e885b02b2 0x1eb423181290c0a 0x9e405c86c100ca) (w 0x2e620c84490916 0x5a094c1b111bd 0x1ce205bc1cd016e 0x36a09ac7490036))) (q (q (w 0xf7c02e40db87a2 0x97c1d3882c80bb 0x25c03c80168277 0x12cc45a40798146) (w 0x5be00c87568287 0x81a0c0c0010e79 0x11c449241438286 0x4340c34199848a)) (q (w 0x69e0f48286830f 0x6c600086990035 0x1fc207bc29101ed 0x94c48141c38472) (w 0x3a607488d283c7 0xfba0c0c1810e59 0x27c03141fd817e 0x109419f89a68413)))) (q (q (q (w 0x1c2c0e984af095a 0x1e3430d871b0faa 0x119c24984910f46 0x247c2ce859f0b46) (w 0x7a410881cb0532 0x94c01a41d384f2 0x440054035821e 0x4652586ce8017)) (q (w 0xef43fc83af0015 0x2e00a800a842f 0xe8c15688d51119 0xec41e0800a802b) (w 0x9bc2388a008433 0x85a11dc2551106 0xce289812d0066 0x1eac08d80a3016d))) (q (q (w 0x9c54a412d80c6 0xbc05e893d016e 0x12fc11980650236 0x1454072402788c6) (w 0x6b40d2800a805f 0xbe28a83b7005e 0x79423b813f03f1 0x411980b881cb)) (q (w 0x146426084c30516 0x4fe27f80270f5e 0x212027c161009d 0xaec5434085869e) (w 0x53e0dd814e834b 0x18a0d6c2ef0d2d 0xec40d640a7814e 0x1ee1f8807a835b))))) (q (q (q (q (w 0x1c520f2c2cd03f9 0x12fc36641f9859a 0x2ac03141fd8d8e 0x2ae274801104aa) (w 0xf2c1e781ab0385 0x249c41580ef0392 0x179c2aa82950536 0xe8429788b90b3e)) (q (w 0x3dc49341ab84aa 0x27c3358011021e 0x18fc3c1852700c6 0x20342d387910bce) (w 0x6c42e685c30f8e 0x1b3c35d83530732 0x3c204fc4bf0d8e 0x179c2aa8403060a))) (q (q (w 0x43c0d5852f1172 0x2ac050866b0742 0x1aec04f86bf0fc6 0x1b0204fc6cf0d92) (w 0x27e04f80ab8982 0x3de19f84790f2d 0x6ae26e838f10bd 0x6c623e83410f2d)) (q (w 0x70e2e686411121 0xe9c0e1855701e1 0x5160a280628387 0x18a118c23100c5) (w 0x25c0314225844a 0x28e0518062812f 0x18a0a4c14900c5 0x52c03142238446)))) (q (q (q (w 0x8d610082348297 0x18a0abc20102ad 0x83c031420184d2 0x8f62968062841f) (w 0x18a122c26500c5 0x106c031424791d6 0x36606c80628497 0x18a132c9ab00c5)) (q (w 0x1e403140418082 0x18e08e806280f3 0x47639b84bf0e61 0x18e06a805500c5) (w 0x1d02133c25b04d9 0x20c2134c11d0002 0xd14121426d8c72 0x2a7c48887f08487))) (q (q (w 0x9be23987950b6e 0x3da141c3d10bed 0x12c40ee40f7873a 0x1fec3ca8142850f) (w 0x92e0e6824a8287 0x23ca00dc0010035 0x9e4011429184be 0xa4e26186f28047)) (q (w 0x1d0401380230d81 0x12f43a5873f097e 0x1f4214bc7470526 0x2b4150c4b31322) (w 0x18143e842ad84f2 0x21cc2458591015a 0x11343f080ad84f2 0x12fc3a086c102c2))))))) (q (q (q (q (q (q (w 0x130c37989f90462 0xa9e0b082a6855f 0x136c226848b0526 0x145428987490e96) (w 0x12fc3a086c1055e 0x8f2157c747052e 0x1d2417c80970262 0x1d2c26c86f30a2a)) (q (w 0x8cc25e845f0986 0x12fc3a08297055e 0x13a428c81318e8e 0x8f63a387af09fe) (w 0x8f414bc7e10e8d 0x4fc06c873e847b 0x12fc3a084bd0e96 0x295a06cc35b0e8e))) (q (q (w 0x1cfc33b83b31052 0x1f8413c813f03c6 0xd6c3a384bf0e82 0x3640fb81310e7a) (w 0x1cfa06cc23d0e92 0x1d2c23180830172 0x1d2406c872b097a 0x8cc25f8741047a)) (q (w 0x2e63a382930e8e 0x1cf40bd88a50b39 0x2e436081610262 0x3663a384bf0e82) (w 0x1d1a09fc2050fa1 0x11343a041e38986 0x2e43608747097e 0x7fc16483cc840b)))) (q (q (q (w 0x20ec025804d096e 0x1e4c40b8205108e 0x5ec06c859d07a6 0x78c379816104f2) (w 0x1cf425f87410e12 0x196c0f381090262 0x1d2c05c86c10232 0xa5a025c747097a)) (q (w 0x78c3798161015a 0x1b043a384bf0e82 0x12fc3a0844d0172 0x13605c86c10e8e) (w 0x12c03180a31051 0x12e3a3804d0462 0xf1a026c10f04d9 0x97c02640638626))) (q (q (w 0xffc255404d8742 0x4340f5848b07a2 0x1d543b586630d06 0x2a05cc04b0d9a) (w 0x1c41da802b103a 0x5c02a89450572 0x266a015c0a50132 0xe0c031407188aa)) (q (w 0x7e41bb82dd0432 0x18e02a80c305a6 0x2162061c0d10201 0x1184041821b0626) (w 0x26400b802b00c6 0xae40508945014a 0xe1406180508107 0xfc1a8800b0706))))) (q (q (q (q (w 0x5c01583310086 0x251418980a50132 0x864026877c807f 0x10e36686830eaa) (w 0x13240ba819f00ad 0x2e43bf8a73008e 0xbcc1a38333066e 0xb84223845d0086)) (q (w 0xe2c053833b007e 0xac031805500e2 0x25140528099002e 0xfe04182b90142) (w 0xb7422e82cf0085 0xac041803f05ca 0x29c04c801700aa 0x251405280a10572))) (q (q (w 0x10e2d3828e807f 0x1361e8848b0f75 0x171c0b1815d04b9 0x13bc30086410882) (w 0x97c24584db0a5e 0x205c46e836c80ab 0xf3c24682c50f22 0x18e25e86cc80af)) (q (w 0x94c3df81190495 0x92455782950ca6 0x1c6087835b00c6 0x1b32041c2430821) (w 0x190444340b98982 0x30e26d85c7037e 0x130c35c82f9014d 0x34636684bf0d8e)))) (q (q (q (w 0xc0206cc4c30d99 0x1b32068c6cd01a2 0xbc00c410d8602 0x1c2017c6cd01a2) (w 0x1b1c49f864f0b4e 0x2e431b86d1097e 0x364124802f0d86 0xbe0e886cd00c6)) (q (w 0xedc0d682430389 0xfc36682410a2a 0x1bb412980a680e3 0x193c05085a70cd6) (w 0x12fc3638279127e 0x1ae4366802f0792 0x1b3418080710d86 0x49c327407181b2))) (q (q (w 0xf2436882490f0a 0x1c43678255005e 0x130c05384bd0d72 0xbe4104402f8d9a) (w 0xe9c33584c30d72 0x1bf4323879511fe 0x822038c02f0d7e 0x1b34038801104aa)) (q (w 0xe40b4407189d2 0x6c05c86c08073 0x43401786bf00e2 0x174041407183fa) (w 0x27c36181170792 0x2e401782630d9a 0x214208408380e2 0x13bc32085a70236)))))) (q (q (q (q (q (w 0x20c3358011074e 0x1b0c03186d109b6 0x98c00d86cd013e 0x1c41e480b90d82) (w 0x11a008c02f0d7e 0x3a400d404780fe 0x1c6359801a80c7 0x191c3cd84c30491)) (q (w 0x12f4008838b1452 0x12fc363801b09b6 0xbc35f86cd0602 0x2142008c6cd0156) (w 0xd8c25c84b10276 0x672017c8b9101a 0x3fc27d407f85a2 0x234044834d00e6))) (q (q (w 0x20e3ef885a80e7 0x122c40b87a300e9 0x21626e81a280eb 0x22639d80010e95) (w 0x4203ac0750ac5 0xc5416e408d8322 0x52c008409f8632 0x2e608c86628157)) (q (w 0xa42029c0530021 0xfc37b40d189b6 0x9c345801081b3 0x3a60c68010804f) (w 0x1fd207fc4bf0e81 0x4244ab410d86a6 0x25c00b41178446 0x10208bc1170146)))) (q (q (q (w 0x1cb40c0873d021a 0x36e06d801a821b 0x6a048c44d0121 0x119c0014131836e) (w 0x4ee12a81428007 0x3720a1c2470fd1 0x97c01740dd8272 0x52e1198010805f)) (q (w 0x514008415d89b2 0x58e22f8010828b 0x420bac4630021 0x116c008417b88c2) (w 0x6460f78010831b 0x4202fc05f0021 0x164008406580ca 0x5260a4801080b3))) (q (q (w 0x420cec2270021 0x5b4008419f8442 0x5ce0b9801082db 0x420a3c1470021) (w 0x5c4008414d829a 0x63e0c7801082e3 0x8d2008c18b0021 0x113402a417982f2)) (q (w 0x1934303812880ab 0x62e41781f28253 0x5a0d1c0070349 0x3062d480d50182) (w 0x3720d2c053002d 0x41c49b804f04e6 0x16143c98569042a 0x13e0b081f70afe))))) (q (q (q (q (w 0x4ca008c1d90021 0x3763d1893f1232 0x5a060c0a50181 0x2342d4803b029a) (w 0x8ec0ec8109031e 0x9e426d81f7141e 0x37606e859c8267 0x7a422680750305)) (q (w 0x57e0af820680eb 0x6b60fb867904a6 0x19e20a0c141046d 0x3a2086c209021a) (w 0x2a1a0dbc08d1526 0xda400380298052 0x1e0ba8065097e 0x24b405380a10359))) (q (q (w 0x14620d6c17500ca 0x6b425e82b90302 0xb8c17080870cba 0x6dc01d80450212) (w 0x3a404684c30dea 0x574032814b097e 0x4cc00d403b82ea 0x2ac01f87590e5a)) (q (w 0x5d4032814b097a 0x4ce1b480070076 0x6d40ab810d035d 0x253416b8045031e) (w 0x1940a584bf125a 0x5020c0c03b02ea 0x63c0bb81cd0212 0x29c0ab8195036a)))) (q (q (q (w 0x4cc0c084bd0eb2 0x1940a584bf0dea 0xda4003803b02ea 0x29c08640078986) (w 0xaa42ce879313e2 0x35452681190cba 0x2ec014403b84f2 0x1d6437a803b0bc2)) (q (w 0x1d3c1b484bd0986 0x147a014c007097e 0x12fc3a787590046 0xa422e874d097a) (w 0x9e403a4029800e 0x1bd40b084bd0eb2 0x1d3c01480490986 0x6a014c007097e))) (q (q (w 0x1d3401f872d10ee 0x1fec2b48605047e 0x7dc41d858d0b22 0x8ac37a81610462) (w 0x12fc3a780070052 0xa60278876800f 0x30a003c007035d 0x1c3aa403b8916)) (q (w 0x11340b080ac800f 0x14c02c80168093 0x6ec0de808c80a7 0x8040a2820e80eb) (w 0x1c39e40ad833e 0x4260f687c48187 0x1160748045036d 0x2a079c14d01e5)))))))) (q (q (q (q (q (q (w 0x5cc00b400b87da 0x4ce04e87a4821b 0x75a09fc161027d 0x2422005c07b0016) (w 0x534046407b849a 0x1dfa0a0c05902f6 0x133c37f4145898e 0x5ce52780d482af)) (q (w 0x1bc20bbc4cb0ed5 0x8bc3a741818986 0x67e024866e832b 0x31605780c501cd) (w 0x39e3b683990e61 0x7242fb80390251 0x17943e584e308ee 0x1ef40b5808b0426))) (q (q (w 0xe6224848b0802 0x1763d3805d0c65 0x504219814f090d 0x24122408b82f6) (w 0x53e00482848283 0x1b2004c0090fe5 0x3c411c801d0616 0x167c2aa829501de)) (q (w 0x94445c81ed03be 0x1dc44808669005e 0x4fa036c77d04a6 0x13bc278808508f2) (w 0x1804320815500f6 0x1bfc4a782510b8e 0x1ee226825f0e3e 0x94c08782370289)))) (q (q (q (w 0x216341875502ae 0xf8c19289650cc5 0x8dc3be87a70216 0x51412982f9018a) (w 0x1daa062c683010a 0x214062807f80fe 0x254029408582ae 0x27c27a405381aa)) (q (w 0x248431980950012 0x1df40f283eb013a 0x19426786ff05f2 0x1240ab4095810a) (w 0x131c3bf851b012a 0x3c02e40958ed6 0x25409080bf07c6 0xa62007c4cb010a))) (q (q (w 0x1f0408f405d81ba 0x17c076408581a2 0x27e2528764812b 0x27a007c4c1001d) (w 0x37c066409f8092 0x2972062c4170826 0x20e04181290962 0x1fba068c0cd12c5)) (q (w 0xa6a02bc057067a 0xb3c02340dd8a6a 0xd613c8034808f 0xd406fc0a10d05) (w 0x1dfc1e8877d04fe 0x234a076c00f0e8e 0x1d1c3bf80ed05ea 0x21540c240ed801e))))) (q (q (q (q (w 0x2cc10f80fd01f6 0x1c843be8171008e 0x3043418099030e 0x36c39b80a1014a) (w 0x1d1c3bf83d10222 0x2f4032819d001e 0x198a023c0ed0dfe 0x67405e8047118a)) (q (w 0x11e03280ed0dfe 0x1cdc01f880b0ec1 0x1dfc087825314da 0x11e023800f0e8e) (w 0x1c404cc0a10e6d 0x3c3a380470d06 0xe8414387b8808f 0x15ec0c540b3821e))) (q (q (w 0xf2c12981f7017b 0x6343b540c1879e 0x3b609385ee81b7 0x1dc438f80c10372) (w 0x94c37f800f0e8e 0xe4419e80bc81df 0x7dc1fe81b90802 0x94c07640bd84a6)) (q (w 0x1dc438f80ef017a 0x7dc0af40bd8dfe 0x2f406f40ed84a6 0xc7426f8840817b) (w 0xa72077c57b0fe2 0x43c06f405180a2 0x1c43a340bd817a 0x1c605e8737001e)))) (q (q (q (w 0x11e03884c9008d 0x18ca038c10f02c9 0x46c0cb895d0026 0x198c03b80728027) (w 0xa7450681d903da 0x4c28b83b7014a 0x1d54341811b04a6 0x6a009c77f008e)) (q (w 0x1940098737010a 0x1bfc00787470efe 0x4ec2cf40138d06 0x11cc4b2866300fa) (w 0x11c3aa802b0ec2 0xa94006829c80e7 0x943be83e900e6 0x4c3aa86830236))) (q (q (w 0x5ec04a400d808e 0xaac08587610cc6 0x2a64017806d08e6 0x1df40068737074e) (w 0x1a0c08d8013004a 0x1bfc0fb80470eaa 0x4e0f6828c801b 0xf414681470021)) (q (w 0x40c0808271029e 0x128c3bf83e90126 0x274443b87fb0b3e 0x4840bd809d14e6) (w 0x26400d80470eaa 0x1d1c37f800d00ca 0x4c3314011801e 0xe2c081812304e2)))))) (q (q (q (q (w 0x19041f487190126 0x4ec2e3877f0b3e 0x48437f88770946 0x2622009c0470eaa) (w 0xcaa01ec9051066 0x149c2e883a30726 0x1c7c00d83530276 0x4c057803d0ee2)) (q (w 0x954008876108e6 0x1d1c00680990036 0x11c37f81f7001e 0x461d3802e801b) (w 0xaf40a680c90115 0x194501401382f6 0x11c3aa800d033a 0xbe1db827e801b))) (q (q (w 0xf63b0802b0e6d 0x9fc405802b0ec1 0x104c28b82530216 0x1d54006800f0236) (w 0x1b63418663008e 0xac3fd8a1f0ec1 0x42c14d827f0b3e 0xd2420b851704a6)) (q (w 0x1d54007811b019a 0x3433181eb008e 0x1902036c68300da 0x97c26d84ef0086) (w 0x1b41c5802f0efa 0x1d54006800f0d06 0x10e331877f008e 0x340bc81cd13a1)))) (q (q (q (w 0x1b602387550242 0x104c20b83490199 0x428b895d042e 0x10c039c1210132) (w 0x11c3aa800f0e8e 0xbc42a80d08087 0x10c1a7800f04fe 0x1daa017c0470eaa)) (q (w 0xb94161845500aa 0x20341b182ab05ba 0x1cdc1a983a71172 0x97c34587610056) (w 0x1c7c341802f0efa 0x1d1c3bf800d0ee2 0x11c3aa834f001e 0x1d1a017c04300c2))) (q (w 0x11c3aa800f00e6 0x19a401e402f805e 0x943be810b12a6 0xbc02387550236) (w 0x1a0c331800d03d6 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,38085258954455229361668140),(2,10134519862),(3,15033172055),(4,118210855846020),(5,633902376662242493929675210897),(6,16643432488),(7,1761333),(8,562996687229329437),(9,76170776257918477337141288),(10,4612235513112969232461),(11,9798992004),(12,138555177050236),(13,8322211925),(15,8560320687229130383496),(16,101165808402565),(17,572013784303329321),(18,1148557009844699232),(19,9187491927349770289205),(20,37782843036619382200901673),(21,15369773269),(23,17047683125),(25,1148554809277939869),(26,4685909895566818975773),(27,1616862093603823717),(28,21103644623549703608238214155182866464),(29,6267579042081187684208907964088373),(30,136349912006709),(31,1876181),(32,16912449588),(34,574473698805677192465142054952),(35,16643792949),(36,572013781216305193),(37,1753174),(38,38388006922706997792661536),(39,93393430738892324237385769),(40,14295695505),(41,828750302903713832),(43,31435871776160389450555424),(44,9195003944),(45,13577375654783446548521),(46,532359556296890492513157513248),(47,9731907624),(49,572010484829167671),(50,1122344),(53,58492522500078277034101282820262797341),(54,136351656943669),(55,13577299091387939422253),(56,454916892235472925),(58,8744801627218558124072),(60,118209849327668),(61,5030488229662646450173225996722205),(62,175930249289745),(63,136354543100006),(64,572025879401029680),(65,38387232159458101148966982),(66,4686035991408583024669),(68,1144053407936053374),(70,8560118009300698333224),(71,38387195225416114324635665),(72,1612345298024521769),(75,1204276),(77,11806488217657130016797),(79,9371972866788032946217),(81,1089588),(83,1744948),(84,32644797613767974040444964),(85,125905154768936),(86,1139511322648936488),(88,15237402456538739040278),(89,4612122919274128392221),(90,4685936921015491158054),(91,101165808410756),(92,16644317200),(96,17614238573116593933007803866857865245),(97,15034138720),(98,77380403085357849851429024),(99,136353871487108),(101,4686035991408582983709),(103,140754468700373),(108,117110202990646),(109,136355079045160),(110,3984965138267001716768),(111,16644743196),(112,563003285104361501),(113,572013783833567273),(114,495452590638014509),(115,9298194957618987671645),(116,8560118003803140194344),(118,247727118711234577),(119,170158797699029966205144363584085859598365),(121,127008962027560),(122,38388006954236044078727216),(123,563003284903133216),(124,4685959440113609506864),(127,136903559790678),(130,4685909891718528278550),(131,1396163716931960851),(132,1657385142991986705),(134,1040423332942479400),(139,12281348129),(142,14227914836),(149,3984960646211910934569),(150,123707407269940),(151,4686036001307275018281),(152,69825498636373),(153,116558769872980),(154,138552828133500),(160,139100905914420),(161,1531360221137092660),(162,16644759678),(164,90718635196456),(165,16711622696),(167,17114325164),(168,14430027871),(169,139649050722388),(174,140754200363048),(177,136904835899432),(179,3800421137435417001991),(180,262460819745340580137078677510),(182,100617059360808),(183,138555176222816),(185,828744803935289360),(186,16712015912),(187,16644759654),(189,15638241320),(190,68725181423645),(192,136903425425462),(196,4686036001307274739760),(199,8560118009300832550952),(200,97318524297256),(201,307041168527758110209454997532),(202,1139537160098857056),(204,1148557009911390269),(205,819740898182479925),(207,55011880748630405911224348),(208,14056914439506230026281),(209,8560325195777566638213),(210,80273543823400),(211,1657393389731881001),(213,4612122919274396745760),(216,309515538777373061912037949457),(217,130870204740245898366582796),(219,574473698252265853157117050920),(224,1135034664815665316),(225,4612068857383210950668),(227,37782953658532082238308398),(229,1491011),(230,12349341831),(233,314468205776475773916842106912),(234,4686036000205011607600),(237,262474421489161483201370275844),(238,563017030140936221),(240,10920940921525658525704),(248,1022594089789506725320602665047),(257,13134550210372348256297),(260,1286196),(262,1720444883556851799),(263,103366442385460),(270,4612172457767900258321),(273,12416639028),(274,136901614297140),(276,1711436586065436741),(278,14647106643980540108804),(280,16711622708),(295,876646),(299,4058770141607283441705),(306,140754200363060),(307,4612172457767430520861),(308,1139537163924963430),(309,136904499298358),(310,4612100382582011928608),(311,567611759361752436411184634296069907660844),(318,136903425769556),(319,139104865665236),(320,15385147559110341468186),(321,124826276816636177120157734),(324,2576175536713622981926657091674158),(325,1139528367697477686),(334,1745030),(335,1008928926104912016),(336,38387933167259749374681126),(337,136904298651784),(339,38387896273771601955577897),(342,4685968447862754172966),(372,136899667673116),(380,572025879065452597),(382,1657384043480358929),(398,1819512527802261548),(404,1657384043480211504),(447,3449173),(578,130307430326444),(587,7748194942240954539450896461873196),(588,13503584176538181550126),(589,495453140125728785),(593,69827377422389),(618,4686036001304657494064),(643,136904499511396),(658,1787965337157812228),(667,1860020734655873062),(669,1841981044291584004),(679,3318043),(680,3416349),(681,2048751176628746425861783922286597),(694,3547433),(697,1783483730447679532),(701,14942340130748496445506),(711,3137847),(715,108202698242202934377373737),(723,3547457),(729,8560316187473632854087),(733,14610298737421724516418),(764,3449189),(769,3449191),(780,33249445004553216239992870),(781,3481969),(792,6247244621162532862840330510475270),(857,68725986992181),(894,1720444885033345118),(903,2287666511357552099350),(930,14647034586384019038212),(943,1819524075560099884),(969,3383607),(970,3416445),(977,3383679),(981,123707407384712),(991,12415565864),(995,3416405),(1012,16643686452),(1014,139646433132596),(1019,127557107761288),(1033,125909182636167),(1037,136354743525417),(1043,139648111247486),(1048,175925887311904),(1050,1121512867863625780),(1051,136901613240372),(1054,226503556562976),(1056,563017030140674077),(1058,3726512548007385571366),(1069,1612358492500041798),(1070,486445940870971409),(1084,1026920778988101686),(1099,4612235516961729716306),(1119,9150287691929185067090),(1128,1720444885033271351),(1140,1035944471051493460),(1146,1445725306757038142),(1152,68725651120160),(1157,15237573608719084118071),(1167,4685968442362444513312),(1174,8560316187477793636484),(1183,1720444883556876350),(1193,68726255165481),(1198,17181712591),(1200,175926021685289),(1202,123709958094993),(1213,67),(1214,14130701413602044952646),(1216,169328482099229),(1220,1396185707164614678),(1239,1117016417478754461),(1244,1711436586065559597),(1245,122060220457095),(1249,2576128491667288936085707345477676),(1255,16710942774),(1261,14093884489946423287870),(1276,140754200338616),(1291,3689691126247949647876),(1293,208915598762037),(1298,208915598770235),(1302,169328347815977),(1339,8154397717272776999047),(1346,9482765992151152566436),(1352,16644497534),(1355,141304157642976),(1365,17114792038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x11543b584c900f5 0x1cdc00882ab05ca 0xe2c4a987610056 0x1a0c00683e912ca) (w 0x943be8061069e 0xbc3aa803d024a 0x1324036400d808e 0x142006c00d005e)) (q (w 0x3c02540118296 0x2340ec80dc804b 0x5d4032833f08ea 0x94c22480c10296) (w 0x54c01f8765013e 0x1dbc3bc87030e76 0x12fc0e5801b07a2 0x12fc01a876e805f))) (q (q (w 0x443334035801a 0xfc39d40118e76 0x26a01ec049013e 0x10e245827911ea) (w 0x94c02180ed0021 0x6c01a803d001a 0x46012800d005e 0x9ec30a81690505)) (q (w 0x195c047810904ea 0x35414e8119005a 0x52c03281a3000a 0x1124072807102ea) (w 0x1bc424580d90336 0x4437d87030df2 0xbc00d84bf001e 0x46087800d004a)))) (q (q (q (w 0x44017c4bd0019 0xd601f875a8023 0x4401ec4c30019 0x10e0ba815c8023) (w 0x10c1d0825f04d9 0x4401784e90a32 0x5ca008c10f001a 0x122c082849b015e)) (q (w 0x1940a5868707a2 0xfc33d8449097a 0x3c33b801b0cea 0xbe00684bf0cfa) (w 0x27c09581991089 0xfc33d802f02c2 0x19dc00d86850cea 0x3425f867d001e))) (q (q (w 0xbe4174402f83ee 0x3401784bf0cfa 0x11e261866e805f 0x30c008800d005e) (w 0xf5c0e34011801e 0x14628a8042805f 0xedc0674055801a 0x12f404440618a2a)) (q (w 0x9a4038c04900db 0x3c02a80610516 0x441fa816f097e 0x1d9202ac03d001a) (w 0xac030c6f705f2 0x12fc25e8027006a 0x154006825f0022 0x12f4042876e8057))))) (q (q (q (q (w 0xd625f86f90e62 0x1943d58013104d 0x12f427482f90296 0x4c00287aa80e7) (w 0x13a4039814b00ca 0x144c0214005806a 0xd400280610027 0x44006802b004e)) (q (w 0xa8a002c05504be 0x44002800d00ca 0x1be4251876e800b 0x1de40278980804f) (w 0x5f4378403585f2 0x9425e8027006a 0x154015800d097e 0x1a1a002c03d000a))) (q (q (w 0x12fc33e82f90026 0x4402a800d008e 0x130c0cf4011800a 0x19f400884bd0d0e) (w 0x1600684bf000a 0x9e44c4858f13b5 0x12008c48b03ee 0x4403640138142)) (q (w 0x60439c84bf04d2 0x34007804b0036 0x2bc08980528023 0x34002814b0022) (w 0x9a4396818100e2 0x6c25f80130e72 0x46007800d0096 0x14402480330111)))) (q (q (q (w 0x65405081810242 0x6c00883f50032 0x3425f800f0096 0x4cc0294011800a) (w 0xa200cc1130296 0x130c37880190e66 0x1400684bf0e62 0x3c02580110026)) (q (w 0x4400780c30d66 0x14c04e80b68033 0x1400681210296 0xbe40c040258032) (w 0x1be2013c4bf0e62 0xae25f84c30946 0x125c09c81db12f9 0x82c25b81fb1386))) (q (q (w 0x136c01d8207145a 0x9d413d848b089a 0xd612a81e909aa 0x180401a89c30501) (w 0x95c21d80d708f2 0x18c43af82c70a9e 0x81c51684b703f6 0x9d413d848b089a)) (q (w 0x95401d81e909aa 0x834017805a806b 0x18f43d1861b0dfa 0x286c01a402f8c6a) (w 0x135413d8275005e 0x7a412a80270056 0xa4381402792f6 0xcc3b784c30ef2)))))) (q (q (q (q (q (w 0x9402580270242 0x3ac00684bf001e 0x640098011000a 0x361e581aa800b) (w 0x29a007c1a900dd 0x122c1534011800a 0x66058883c8027 0x9600b8059036d)) (q (w 0xa7a013c0050f7d 0x26ec17187f7010e 0x9404680e9008a 0x132c0bd806500f2) (w 0xfd400280ab012e 0x822014c04b004e 0x12cc29b402b800a 0x96c42082950b3a))) (q (q (w 0x1134009402f821e 0x58422682a08027 0x1dac019c48b0026 0xa40a280358996) (w 0x3ba014c7470dfe 0x3844808277067a 0x432017c10f005e 0x1d4217403b81e6)) (q (w 0x2a01ec0050156 0x53c0fa8119003e 0x9402280bb007a 0x23407481cf0076) (w 0x2ac04b817b00ca 0x18c3bf87bf000a 0x9fc28e87370dfe 0x141fa803f06d2)))) (q (q (q (w 0xbc0ad80ee8017 0x240407b800d067a 0x7a4087825b01c2 0xbe0158682803f) (w 0x6c1cc800b003e 0xfc39b87710dfe 0x83a005c0290396 0xf4407180ab150a)) (q (w 0x130425e804b0112 0x1401f845d04ca 0x20d4020803f023a 0x27e2014c005007e) (w 0x9f41fa84ff0a32 0xa4274803f106a 0x12a014c0050016 0xa400d803b8982))) (q (q (w 0x1411840298016 0x10654b89f8807b 0xa427483f5007a 0xa2c02040298016) (w 0x20dc1fa803f0982 0x2e00280290016 0x25a014c01b0095 0x140514041800a)) (q (w 0x11e00287e8808b 0x502024c005106d 0x140a1404f800a 0x14e002819280a3) (w 0x1fb202ac005041d 0x1403c4059800a 0x186002822280b7 0x2aa036c0050449))))) (q (q (q (q (w 0x140a4406f800a 0x1ce002811680e3 0x4b203ac0050159 0x204c0124005800a) (w 0x1bc013804102f6 0x1de2608754804b 0x1bc0b181c100a9 0x10400b4055804e)) (q (w 0x46c037c1cd008a 0x1da03dc03d00f3 0x2c06140778016 0x132c012807780ee) (w 0x942608034804b 0x9c0328004804b 0x472042c077006b 0x1d1a019c03f0066))) (q (q (w 0x26bc062408781fe 0x1a0c22a812112ba 0x13a427f85170ed6 0x136c00981e90196) (w 0x9404280330052 0x484037408b80ee 0x22c25f867d007a 0x136c00981e90196)) (q (w 0x1dc04280330052 0x4c08e4025804a 0xce01a87548027 0x22402a40778016) (w 0x1dc01f84c1097a 0x940a24055804a 0x19c50b40778e8e 0x1f1c08380f106c6)))) (q (q (q (w 0x167c23c87930aa2 0x1f4085821d0b3a 0x6c12d83a706a6 0xd3c53b896480cf) (w 0x5c01680670cc6 0x7a420e804101a6 0xfa4022811b00de 0x2aac0b0802b0d06)) (q (w 0x1d5403b87370efe 0x15401f800b004a 0x5a012c4c1002f 0x2c01280c300f6) (w 0x960248078802f 0x2c00b86f50dfe 0x5e01f87368017 0x22fa016c4cf0015))) (q (q (w 0xfe1a9801b0056 0x132016c02d0095 0x5a024c01b0732 0x2c548802d007e) (w 0xba005c00b0986 0x17406d4017821e 0x198c00481ed125a 0x1bc08c8041008a)) (q (w 0x2c05f802700ca 0x1dac16881508013 0xd6c004802303a6 0x1d5400b82790ec2) (w 0x11240bb40098016 0x2c3b086ff0012 0x263a384cf008e 0x5e13080690385))))))) (q (q (q (q (q (q (w 0xab2004c03b0011 0x1ba016c48b02c2 0xd6c023402f8226 0x2400d8046807f) (w 0x1360058760808f 0x241e881dd01bd 0x1cda023c04709b6 0x11e00480470262)) (q (w 0x216a02ac4490105 0x3a430180710b66 0x24fc03281590c92 0x1cbc1e88279016a) (w 0xa408e81750296 0x440048369008e 0x13c27d405d8016 0x5b40c8818e809f))) (q (q (w 0xb7c1c58485009e 0x19642f2805f07fa 0x126c0f8833b0586 0x1d4039803900aa) (w 0x52c0ba805d0de2 0x23a4399813507a2 0x4743978449097e 0x241b480470052)) (q (w 0x14a01cc00b0022 0x9d4418806b001e 0x16742f2861504f6 0x1cc02b81f1123e) (w 0x38c0f486f100da 0x47447484490072 0xa439787330e0a 0x12fc00483d106d2)))) (q (q (q (w 0x3e0058011008e 0x13a428c8043008d 0x4a01cc4ff001e 0x136c008800900c6) (w 0x1bda009c039001e 0xf44097804900e6 0x4c0c089cf0016 0x11c008800f0072)) (q (w 0x1c004400f8012 0x840d24009801e 0x2fc020800f81aa 0x16a009c0270236) (w 0x22010c03d0236 0x1e201cc02700f2 0x22023c00900c2 0x206c016804b00fe))) (q (q (w 0x2408d806f004e 0x12602386ff0016 0x2c37b802d0eb5 0x12c0108008809f) (w 0x11406340098092 0x472007c041001e 0x13a010c6f1005a 0x1d8425f875b089a)) (q (w 0x8a4144402d8016 0x4bc0c481a10122 0x122c20c803701f2 0x270a01bc6fb0df2) (w 0x9bc32388d1002a 0x5612c84930922 0x1bfc13c81d501ea 0x136c1a981cb0ee2))))) (q (q (q (q (w 0x6c23981e90102 0x24008844f0042 0xda020c039005a 0x11cc26d81e90396) (w 0x4422780210036 0x12fc01c802d0012 0x93c00a40378082 0x9e401181d501ea)) (q (w 0x136c2398081006e 0x113c010801b06a6 0x4401c81e9005a 0x2602381cb0012) (w 0x4439b81450051 0xbf405c40158012 0x96c278863d0c36 0x11cc1cc802b0d06))) (q (q (w 0x1cdc224804d002a 0x9c026800f0022 0x4c3aa400f8e8e 0xba007c747001e) (w 0xb140594013804e 0x5c18e401b879e 0x5e12d81ff0e1e 0xc7425987951371)) (q (w 0xdc400c81670ba2 0x8b400b81db0a4a 0x154c0d8857b0b76 0x43c006839906a6) (w 0x1ba006c01b04b6 0x1a0c00686630232 0x540e587550026 0x9c37f8771009a)))) (q (q (q (w 0xd4007803f0e6e 0x340048a90801b 0x3e0048058801b 0x4e3a3800d02ed) (w 0x13c431d837f00a1 0x11cc015868304b6 0x47401483530732 0xda40068761007e)) (q (w 0x36019800b0026 0x1428c40138076 0x52c00780010086 0x12f40328013001a) (w 0xd4c44b4001801a 0x16239846b0e86 0x113c22684bf0eb5 0x3600580011036))) (q (q (w 0x24008827d0e6d 0x131c004877e801f 0x60c3a285968027 0x16342b28601020e) (w 0x4dc09e826f0ae6 0x1864247848d0152 0x34239841902c2 0x18d200ac00f0002)) (q (w 0x106400a8a251216 0x423981e906a6 0xc429d4015801e 0x80c309817f003a) (w 0x126409b81b303c2 0xca413982770006 0x17e430d8961034e 0x18ec31e85a70ada)))))) (q (q (q (q (w 0xe9c10e84f10c82 0x34015868304b6 0x1bfc00a847303d2 0x1d8438f87470052) (w 0x3c00480010ee2 0xe9c13340038016 0x1cc239802b0d06 0x1d8400980290006)) (q (w 0xe005800f0002 0xbc33d40138982 0x1cfc1cc803d003e 0xc014875d0e9a) (w 0x2c10881cb0026 0x5200bc00f0002 0xe6400282110396 0x4c014804b000e))) (q (q (w 0x1ba002c00f002e 0x198408a8019807a 0x11cc00f885d0cfa 0x93c04380e7001a) (w 0x72c00b80050e9e 0xa427484bf0422 0x3c00080030026 0x9ac00140058022)) (q (w 0x217432b400d8016 0x3c005839910f2 0x112c00c81190986 0xa40258007001a) (w 0x400280030026 0x13243b74007801e 0x2400184bf0df2 0x12a002c005000e)))) (q (q (w 0x141c00140078026 0x1862005c0090016 0x72c003801508ce 0x106422581610422) (w 0x4c014847303d2 0x6000800f0016 0x12fc00084bd0edd 0xa000c0090006)) (w 0x8005004a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h56 h58 h59 h60 h64 h74 h76 h79 h100 h108 h120 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1288,(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨(R Z349 u69 69),(R Z1579 u15 15),Z2796,Z3956⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),Z3231,Z4063⟩,⟨(R Z1013 u28 28),Z2299,Z3564,Z4167⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1422,Z2557,Z3833⟩,⟨(R u76 (R u74 Z498 74) 76),(R u37 (R u1 Z1672 1) 37),(R u56 Z2862 56),Z4002⟩,⟨(R u76 Z816 76),Z1957,Z3318,(R Z4098 u60 60)⟩,⟨(R u85 Z1068 85),Z2345,Z3616,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),(R Z2619 u59 59),Z3879⟩,⟨(R u76 Z546 76),Z1763,(R u123 (R u121 Z3028 121) 123),Z4024⟩,⟨Z903,Z2026,Z3393,Z4126⟩,⟨(R u85 Z1111 85),Z2372,Z3670,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1520,(R u100 Z2689 100),Z3911⟩,⟨(R u79 Z648 79),(R (R u100 Z1868 100) u108 108),(R u57 Z3117 57),Z4043⟩,⟨Z945,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3505,(R Z4145 u60 60)⟩,⟨(R u32 Z1193 32),Z2413,Z3752,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2470,Z3792⟩,⟨Z400,(R u79 Z1599 79),Z2806,Z3981⟩,⟨Z777,(R u37 Z1911 37),(R (R Z3236 u59 59) u64 64),Z4083⟩,⟨Z1037,(R (R Z2325 u105 105) u125 125),Z3570,Z1037⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1429,(R Z2567 u58 58),Z3861⟩,⟨(R u74 Z502 74),(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2883 56) u64 64),Z4008⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),Z3325,Z4102⟩,⟨(R u21 Z1078 21),Z2353,Z3620,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R u32 Z1503 32),(R u56 Z2648 56),Z3883⟩,⟨(R u79 Z556 79),(R Z1787 u36 36),(R u123 (R u121 Z3038 121) 123),Z4028⟩,⟨Z923,(R u100 Z2048 100),Z3424,Z4131⟩,⟨(R u21 Z1131 21),Z2382,Z3712,(R u21 Z1131 21)⟩⟩,⟨⟨Z261,Z1544,(R u37 (R u21 Z2719 21) 37),Z3942⟩,⟨(R Z669 u69 69),(R u37 (R Z1888 u5 5) 37),Z3158,Z4048⟩,⟨Z957,Z2170,Z3512,Z4149⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u79 Z2418 79),Z3761,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,(R Z2483 u108 108),Z3823⟩,⟨(R u74 (R u65 Z434 65) 74),(R u32 (R Z1627 u28 28) 32),(R u56 Z2814 56),Z3985⟩,⟨(R u32 Z797 32),(R u101 Z1932 101),Z3293,Z4087⟩,⟨Z1041,Z2333,Z3577,Z1041⟩⟩,⟨⟨(R u1 Z91 1),(R u76 Z1436 76),(R (R Z2591 u113 113) u122 122),Z3871⟩,⟨Z528,Z1732,(R u57 Z2924 57),Z4014⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z3333,Z4117⟩,⟨(R u21 Z1086 21),Z2361,Z3639,(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1511 32),(R (R Z2671 u36 36) u60 60),Z3896⟩,⟨(R u76 (R u74 Z603 74) 76),(R u100 Z1799 100),(R u123 Z3083 123),Z4033⟩,⟨Z929,(R Z2061 u120 120),Z3452,Z4135⟩,⟨(R u85 Z1157 85),Z2388,Z3718,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,Z2753,Z3947⟩,⟨(R Z697 u10 10),(R u101 Z1894 101),(R (R Z3184 u58 58) u64 64),Z4054⟩,⟨Z970,(R (R Z2194 u44 44) u59 59),Z3519,(R Z4156 u60 60)⟩,⟨Z1220,(R u79 Z2428 79),Z3767,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1365 u28 28) u59 59),(R u57 Z2490 57),Z3828⟩,⟨(R u76 (R u74 Z489 74) 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2832,Z3997⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1937 101),(R (R Z3314 u96 96) u120 120),Z4092⟩,⟨(R u85 Z1062 85),Z2341,Z3608,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1461 21),Z2613,Z3875⟩,⟨(R u76 Z541 76),(R u100 Z1752 100),(R u57 Z2928 57),Z4018⟩,⟨Z897,(R u101 Z2000 101),Z3351,Z4122⟩,⟨(R u85 Z1105 85),Z2368,Z3663,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1515 32),(R u100 Z2681 100),Z3907⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1850 100),(R (R Z3104 u108 108) u122 122),Z4039⟩,⟨Z936,(R u57 Z2076 57),Z3488,Z4140⟩,⟨Z1182,(R Z2406 u15 15),Z3724,Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1560 32),(R u56 Z2767 56),Z3952⟩,⟨(R u79 Z751 79),(R u101 Z1901 101),(R (R Z3207 u122 122) u125 125),Z4058⟩,⟨Z989,Z2276,Z3525,Z4160⟩,⟨(R u57 Z1242 57),Z2450,Z3778,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1293,(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨Z376,(R u79 Z1591 79),Z2797,(R Z3958 u60 60)⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),Z4064⟩,⟨(R Z1014 u28 28),(R u101 Z2304 101),Z3566,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u76 Z1423 76),(R Z2562 u58 58),Z3835⟩,⟨(R u76 (R u74 Z499 74) 76),(R u37 (R u1 Z1677 1) 37),(R u56 Z2863 56),Z4003⟩,⟨Z818,Z1958,Z3319,Z4099⟩,⟨(R u85 Z1069 85),Z2346,Z3617,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u89 89) u125 125),(R Z2620 u59 59),Z3880⟩,⟨(R u76 Z547 76),Z1765,(R u123 (R u121 Z3029 121) 123),Z4025⟩,⟨Z906,(R u56 Z2031 56),Z3395,Z4127⟩,⟨(R u85 Z1112 85),Z2374,Z3707,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1525,(R u100 Z2693 100),(R Z3915 u60 60)⟩,⟨Z654,(R (R u100 Z1869 100) u108 108),(R u57 Z3118 57),Z4044⟩,⟨Z946,(R (R Z2142 u10 10) u58 58),Z3508,Z4146⟩,⟨Z1194,(R u79 Z2415 79),Z3756,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2475,Z3794⟩,⟨Z401,(R Z1601 u96 96),(R u56 Z2811 56),Z3982⟩,⟨(R u32 Z791 32),(R u37 Z1912 37),(R Z3237 u59 59),Z4084⟩,⟨Z1038,Z2329,Z3572,Z1038⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1430 76),Z2579,Z3866⟩,⟨(R u74 Z504 74),Z1712,(R (R u56 Z2884 56) u64 64),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z3327,Z4114⟩,⟨(R u21 Z1079 21),Z2356,Z3632,(R u21 Z1079 21)⟩⟩,⟨⟨Z147,(R u32 Z1504 32),Z2651,Z3884⟩,⟨(R u76 (R u74 Z593 74) 76),(R Z1788 u36 36),(R u123 (R u121 Z3039 121) 123),Z4029⟩,⟨Z924,(R u100 Z2050 100),Z3441,Z4132⟩,⟨(R u21 Z1133 21),Z2383,Z3713,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z269 u5 5),Z1546,(R u37 (R u21 Z2720 21) 37),Z3943⟩,⟨Z671,(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),Z4049⟩,⟨Z959,Z2188,Z3514,(R Z4151 u60 60)⟩,⟨(R u56 Z1201 56),(R u79 Z2421 79),Z3762,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1358,(R Z2484 u108 108),Z3825⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2815 56),Z3986⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1933 101),Z3296,Z4088⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2335,Z3578,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u76 Z1440 76),(R Z2593 u122 122),Z3872⟩,⟨Z532,(R Z1735 u36 36),(R u57 Z2925 57),Z4015⟩,⟨Z883,(R u101 Z1986 101),Z3337,Z4118⟩,⟨Z1102,Z2365,Z3644,Z1102⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1512 32),Z2675,Z3900⟩,⟨(R u76 (R u74 Z605 74) 76),(R u100 Z1800 100),(R u123 Z3085 123),Z4034⟩,⟨Z930,(R u57 Z2067 57),Z3454,Z4136⟩,⟨(R u85 Z1159 85),Z2390,Z3719,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1554 32),(R u56 Z2764 56),Z3948⟩,⟨(R u74 Z704 74),(R u101 Z1895 101),Z3199,Z4055⟩,⟨Z972,(R (R Z2195 u44 44) u59 59),Z3521,(R Z4157 u60 60)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2429,Z3774,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1366 u28 28) u59 59),Z2511,Z3829⟩,⟨(R u74 Z491 74),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2852,Z3998⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1939 101),(R (R Z3315 u96 96) u120 120),Z4093⟩,⟨(R u85 Z1064 85),Z2342,Z3613,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1462 21),(R Z2615 u59 59),Z3876⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1753 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4020⟩,⟨Z898,Z2011,Z3359,Z4123⟩,⟨(R u85 Z1106 85),Z2369,Z3665,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u32 Z1516 32),(R u100 Z2683 100),Z3908⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u100 Z1865 100) u108 108),(R u57 Z3106 57),Z4040⟩,⟨Z941,Z2117,Z3491,Z4141⟩,⟨Z1188,Z2409,Z3735,Z1188⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1562 32),(R u56 Z2768 56),Z3953⟩,⟨(R u79 Z753 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3209 u122 122) u125 125),Z4059⟩,⟨Z990,(R u37 Z2278 37),Z3531,Z4161⟩,⟨(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3780,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1310 u28 28) u58 58),Z2464,Z3789⟩,⟨Z379,(R u79 Z1595 79),(R Z2802 u120 120),Z3959⟩,⟨(R u79 Z775 79),(R u37 Z1909 37),(R (R Z3233 u59 59) u64 64),Z4081⟩,⟨(R Z1015 u28 28),(R u101 Z2311 101),Z3568,(R Z1015 u28 28)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1424,(R Z2563 u58 58),Z3841⟩,⟨(R u76 (R u74 Z500 74) 76),(R u37 (R u1 Z1678 1) 37),(R (R u56 Z2880 56) u64 64),Z4004⟩,⟨(R u76 Z821 76),(R u37 Z1959 37),Z3321,Z4100⟩,⟨(R u85 Z1073 85),Z2347,Z3618,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R Z2643 u113 113),Z3881⟩,⟨(R u76 Z548 76),Z1782,(R u123 (R u121 Z3036 121) 123),Z4026⟩,⟨Z920,(R u100 Z2042 100),Z3403,Z4128⟩,⟨Z1129,Z2375,Z3708,Z1129⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1533,(R u37 (R u21 Z2710 21) 37),Z3916⟩,⟨(R u79 Z657 79),(R (R u100 Z1870 100) u108 108),(R u57 Z3124 57),Z4045⟩,⟨Z954,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3509,Z4147⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2416,Z3758,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u74 Z1331 74),Z2481,Z3810⟩,⟨Z404,(R u32 Z1608 32),(R u56 Z2812 56),Z3983⟩,⟨Z792,(R u37 Z1913 37),(R Z3261 u125 125),Z4085⟩,⟨Z1039,Z2330,Z3574,Z1039⟩⟩,⟨⟨Z88,(R u76 Z1434 76),(R (R Z2588 u113 113) u122 122),Z3868⟩,⟨(R u74 Z510 74),Z1729,(R (R u56 Z2885 56) u64 64),(R Z4012 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),Z3328,Z4115⟩,⟨(R u21 Z1080 21),Z2358,Z3635,(R u21 Z1080 21)⟩⟩,⟨⟨Z153,Z1507,(R u56 Z2654 56),Z3885⟩,⟨(R u76 (R u74 Z594 74) 76),(R u100 Z1796 100),(R u123 (R u121 Z3040 121) 123),(R Z4031 u60 60)⟩,⟨Z925,Z2052,Z3446,Z4133⟩,⟨(R u21 Z1142 21),Z2385,Z3715,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1547 u96 96),(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨Z687,(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4051⟩,⟨Z967,(R (R Z2191 u44 44) u59 59),Z3515,Z4152⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u79 Z2424 79),Z3763,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1363 u28 28) u59 59),(R Z2486 u108 108),Z3826⟩,⟨(R u76 (R u74 Z486 74) 76),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2823,Z3991⟩,⟨(R u79 Z805 79),(R u101 Z1934 101),Z3302,Z4089⟩,⟨(R u85 Z1060 85),Z2336,Z3579,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1442 u96 96),Z2594,Z3873⟩,⟨(R (R Z533 u12 12) u15 15),(R u100 Z1749 100),(R u57 Z2926 57),Z4016⟩,⟨Z894,(R u101 Z1987 101),Z3339,Z4119⟩,⟨(R u85 Z1103 85),Z2366,Z3645,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u32 Z1513 32),(R u100 Z2676 100),Z3901⟩,⟨(R (R u76 Z616 76) u108 108),(R u100 Z1801 100),(R u123 Z3087 123),Z4036⟩,⟨Z933,(R u57 Z2070 57),Z3456,(R Z4138 u60 60)⟩,⟨(R u85 Z1169 85),Z2394,Z3721,(R u85 Z1169 85)⟩⟩,⟨⟨Z300,(R u32 Z1557 32),(R u56 Z2765 56),Z3950⟩,⟨(R u74 Z715 74),(R u101 Z1896 101),(R (R Z3205 u122 122) u125 125),Z4056⟩,⟨Z984,(R Z2196 u59 59),Z3522,Z4158⟩,⟨(R (R Z1232 u96 96) u120 120),Z2435,Z3775,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1367 u59 59),Z2541,Z3830⟩,⟨(R u76 (R u74 Z496 74) 76),Z1659,(R Z2855 u120 120),Z3999⟩,⟨(R u79 Z812 79),(R u101 Z1940 101),(R (R Z3316 u96 96) u120 120),Z4094⟩,⟨(R u85 Z1065 85),Z2343,Z3614,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1467 21),(R Z2616 u59 59),Z3877⟩,⟨(R u79 (R u76 Z544 76) 79),(R u100 Z1754 100),(R u123 (R u121 Z3026 121) 123),Z4021⟩,⟨Z899,(R u56 Z2019 56),Z3372,Z4124⟩,⟨(R u85 Z1109 85),Z2370,Z3666,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1517,(R u100 Z2687 100),Z3909⟩,⟨(R u79 Z645 79),(R (R u100 Z1866 100) u108 108),(R u57 Z3111 57),Z4041⟩,⟨Z943,(R (R Z2138 u44 44) u58 58),Z3500,Z4142⟩,⟨(R u56 Z1189 56),Z2411,Z3746,(R u56 Z1189 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1566,Z2770,Z3954⟩,⟨(R u79 Z760 79),Z1905,(R Z3210 u122 122),Z4060⟩,⟨Z995,(R u37 Z2284 37),Z3534,(R Z4165 u60 60)⟩,⟨(R u57 Z1248 57),(R (R Z2458 u44 44) u64 64),Z3783,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2469,Z3791⟩,⟨Z399,(R u79 Z1596 79),(R Z2803 u120 120),Z3960⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R (R Z3234 u59 59) u64 64),Z4082⟩,⟨Z1036,(R u101 Z2317 101),Z3569,Z1036⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u76 Z1428 76),(R Z2565 u58 58),Z3854⟩,⟨(R u76 (R u74 Z501 74) 76),(R u101 (R u65 Z1692 65) 101),(R (R u56 Z2881 56) u64 64),Z4007⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3322,Z4101⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2348,Z3619,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z139,(R u32 Z1501 32),Z2647,Z3882⟩,⟨(R u79 Z551 79),Z1785,(R u123 (R u121 Z3037 121) 123),Z4027⟩,⟨Z922,(R u100 Z2044 100),Z3410,(R Z4130 u60 60)⟩,⟨(R u21 Z1130 21),Z2379,Z3710,(R u21 Z1130 21)⟩⟩,⟨⟨Z258,Z1536,(R u37 (R u21 Z2716 21) 37),Z3917⟩,⟨(R u79 Z660 79),(R u37 Z1873 37),Z3129,(R Z4047 u60 60)⟩,⟨Z956,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3510,Z4148⟩,⟨(R u32 Z1199 32),(R u79 Z2417 79),Z3759,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1336 u89 89) u122 122),(R Z2482 u108 108),Z3816⟩,⟨(R Z429 u10 10),(R u32 Z1609 32),(R u56 Z2813 56),Z3984⟩,⟨(R u32 Z793 32),(R u37 Z1915 37),Z3291,Z4086⟩,⟨Z1040,Z2332,Z3575,Z1040⟩⟩,⟨⟨(R u1 Z90 1),Z1435,(R (R Z2589 u113 113) u122 122),Z3870⟩,⟨Z512,Z1730,(R u57 Z2923 57),Z4013⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),Z3331,Z4116⟩,⟨(R u21 Z1085 21),Z2359,Z3637,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1510,(R u56 Z2660 56),Z3886⟩,⟨(R u76 Z597 76),(R u100 Z1798 100),(R u123 (R u121 Z3041 121) 123),Z4032⟩,⟨Z928,(R u100 Z2055 100),Z3447,Z4134⟩,⟨(R u85 Z1156 85),Z2387,Z3716,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,(R Z1550 u96 96),(R u101 (R u85 Z2742 85) 101),Z3945⟩,⟨(R Z694 u10 10),(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),Z4052⟩,⟨Z968,(R (R Z2193 u44 44) u59 59),Z3517,Z4153⟩,⟨Z1214,(R u79 Z2426 79),Z3764,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1364 u28 28) u59 59),(R Z2487 u108 108),Z3827⟩,⟨(R u76 (R u74 Z488 74) 76),(R (R u32 Z1630 32) u64 64),Z2824,Z3996⟩,⟨(R u79 Z807 79),(R u101 Z1936 101),(R (R Z3312 u96 96) u120 120),Z4090⟩,⟨(R u85 Z1061 85),Z2340,Z3602,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1456 21),Z2604,Z3874⟩,⟨(R u79 (R u76 Z539 76) 79),(R u100 Z1750 100),(R u57 Z2927 57),Z4017⟩,⟨Z896,(R u101 Z1988 101),Z3341,(R Z4121 u60 60)⟩,⟨(R u85 Z1104 85),Z2367,Z3651,(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1514 32),Z2677,Z3902⟩,⟨(R (R Z639 u5 5) u15 15),Z1817,Z3096,Z4037⟩,⟨Z934,(R u57 Z2074 57),Z3458,Z4139⟩,⟨(R u85 Z1171 85),Z2399,Z3722,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1558 32),(R u56 Z2766 56),Z3951⟩,⟨Z721,(R u101 Z1898 101),(R (R Z3206 u122 122) u125 125),Z4057⟩,⟨Z988,(R (R Z2218 u105 105) u108 108),Z3524,Z4159⟩,⟨(R u57 Z1239 57),Z2439,Z3776,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1388 u89 89),Z2551,Z3832⟩,⟨(R u76 (R u74 Z497 74) 76),(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z4000⟩,⟨(R u76 Z814 76),(R u101 Z1941 101),Z3317,(R Z4097 u60 60)⟩,⟨(R u85 Z1066 85),Z2344,Z3615,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1481 85),(R Z2618 u59 59),Z3878⟩,⟨(R u79 (R u76 Z545 76) 79),Z1758,(R u123 (R u121 Z3027 121) 123),Z4023⟩,⟨Z901,(R u56 Z2025 56),Z3378,Z4125⟩,⟨(R u85 Z1110 85),Z2371,Z3668,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1519,Z2688,Z3910⟩,⟨(R u79 Z647 79),(R u100 Z1867 100),(R u57 Z3112 57),Z4042⟩,⟨Z944,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3501,Z4143⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u79 Z2412 79),Z3747,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u79 Z344 79),Z1571,Z2778,Z3955⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),Z3211,(R Z4062 u60 60)⟩,⟨(R Z1011 u28 28),(R u37 Z2296 37),Z3563,(R Z4166 u60 60)⟩,⟨(R u57 Z1251 57),(R Z2459 u64 64),Z3784,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
