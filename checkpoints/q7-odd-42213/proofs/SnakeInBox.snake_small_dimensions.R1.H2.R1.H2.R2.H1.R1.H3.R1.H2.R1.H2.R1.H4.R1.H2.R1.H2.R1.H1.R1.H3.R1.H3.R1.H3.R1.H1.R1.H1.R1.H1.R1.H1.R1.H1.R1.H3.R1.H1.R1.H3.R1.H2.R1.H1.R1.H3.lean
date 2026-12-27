import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 15906250925) (lf 51132995510293) (lf 3187075)) (node (lf 112710479093893) (lf 1387141674136010772) (lf 123709890928845) (lf 3359055)) (node (lf 47832446984199) (lf 4362575921) (lf 128108608413863) (lf 85771570872336)) (node (lf 319523) (lf 1925339) (lf 62129856946225) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 14227955796) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 1540282755446358086) (lf 3490073)) (node (lf 14161191059) (lf 104465886920854) (lf 794719) (lf 3293533)) (node (lf 119307280507017) (lf 1728707) (lf 136905372803303) (lf 100065759117336)) (node (lf 125906229502117) (lf 1695823) (lf 1007667) (lf 1597608))) (node (node (node (lf 2617368583) (lf 16644833376) (lf 2617368583) (lf 2617368583)) (lf 106114751783057) (lf 123709622509721) (lf 3211569)) (node (lf 46732801122309) (lf 11658617006051033448476) (lf 1013431976714764496) (lf 3408231)) (node (lf 102265051635858) (lf 1026937276495052932) (lf 1958123) (lf 98966515908636)) (node (lf 127005875364007) (lf 16040845519) (lf 16712007896) (lf 123157382692916))) (node (node (lf 1677795333) (lf 3959873587) (lf 9224371956933029675162) (lf 3350935)) (node (lf 117110136348821) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3359091)) (node (lf 204817) (lf 7047012361) (lf 1957999) (lf 12080021539)) (node (lf 385069) (lf 1080987069898670284) (lf 210014909087838) (lf 16644489270)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 1531274456545656852) (lf 3293443)) (node (lf 96216999387271) (lf 99517749035156) (lf 15101304989) (lf 3424597)) (node (lf 118207768879239) (lf 1153027620231151792) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 1368227) (lf 7315529805) (lf 13577312604388730732592) (lf 876579))) (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 122610110881991) (lf 3178789)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 778327) (lf 3490145)) (node (lf 118757524684948) (lf 6778626117) (lf 132506789388457) (lf 116558433779736)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 1666398938913718322) (lf 15302197348))) (node (node (node (lf 10134560903) (lf 131956697071716) (lf 10134560903) (lf 10134560903)) (lf 132503030833321) (lf 136903762026649) (lf 3473717)) (node (lf 117108257235091) (lf 103916399665309) (lf 1153045214430691536) (lf 3539303)) (node (lf 6241624093) (lf 6912925767) (lf 62129722662989) (lf 13087506460)) (node (lf 8486322024707295297670) (lf 6510223439) (lf 1007675) (lf 131953475846196))) (node (node (lf 92918464454791) (lf 12148170899) (lf 53332555767885) (lf 3375433)) (node (lf 7822230218758660702340) (lf 4362592311) (lf 130307497435301) (lf 3449251)) (node (lf 794641) (lf 1477237857751449608) (lf 7584211023) (lf 12885426211)) (node (lf 1433773) (lf 6107603027) (lf 1720442135247568958) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 119311307415701) (lf 3514795)) (node (lf 936828446616682632) (lf 1396149973036711974) (lf 8265136760400524181660) (lf 3359063)) (node (lf 819738705199775878) (lf 140750441906352) (lf 1908841) (lf 126453501706256)) (node (lf 55528894341157) (lf 14027432133) (lf 132507057660081) (lf 16107044899))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 999917878962176150) (lf 3309863)) (node (lf 46731190509587) (lf 16845889723) (lf 123160269373646) (lf 3228003)) (node (lf 1269787) (lf 55531042086981) (lf 1080992019110461608) (lf 126454038577176)) (node (lf 10846928735012479320070) (lf 100949364644900102929432590) (lf 1859795) (lf 16107503728))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 132504104607913) (lf 1117012018962530456) (lf 3408183)) (node (lf 86321931657349) (lf 12953559221) (lf 15504023779) (lf 3285391)) (node (lf 990895282651873428) (lf 127008023109831) (lf 16175177957) (lf 125354795368476)) (node (lf 128104447385737) (lf 7584096337) (lf 17248919741) (lf 13087719478))) (node (node (lf 92919001325701) (lf 6863008549520194945170) (lf 12839366271999406604316) (lf 3490121)) (node (lf 47830433718291) (lf 516155) (lf 1892455) (lf 3359103)) (node (lf 4362313745) (lf 1695949) (lf 110620845065368920025317422) (lf 1335363)) (node (lf 1532079) (lf 14430150867) (lf 17248952545) (lf 12885778496)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 990909030104334484) (lf 3522835)) (node (lf 1204243) (lf 105015642742935) (lf 53332690001999) (lf 3490135)) (node (lf 1677910025) (lf 680003) (lf 7584161893) (lf 10200834072)) (node (lf 125905692598437) (lf 14832738501) (lf 9445818464107209818288) (lf 12080971828))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 11215908654132681342992) (lf 123709622509781) (lf 3260715)) (node (lf 46730922074117) (lf 35738222026805) (lf 1585320401457348688) (lf 3457381)) (node (lf 10404369013426366930962) (lf 125908377182341) (lf 909419) (lf 16644243480)) (node (lf 127005338443943) (lf 14027448463) (lf 141303956185305) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 2031723) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 104576584825608357357961242) (lf 3522871)) (node (lf 117108257235077) (lf 103915996946589) (lf 57731139018789) (lf 3457393)) (node (lf 237593) (lf 1035941177349128326) (lf 16175177901) (lf 131951865233436)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 140754267504828) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 1387141674136125476) (lf 15101305051) (lf 3244363)) (node (lf 47830433718279) (lf 106115691372719) (lf 13208364209916567371846) (lf 3473791)) (node (lf 6510092313) (lf 1695939) (lf 131407143362735) (lf 14362001443)) (node (lf 4094009381) (lf 14430134419) (lf 141303956250817) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 12684992677) (lf 1531274456545771588) (lf 3195139)) (node (lf 918828891648401540) (lf 103915996881045) (lf 15101305045) (lf 3490127)) (node (lf 100615582834835) (lf 1441187619047702576) (lf 127008828350631) (lf 10939924496)) (node (lf 417827) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 15772319828) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 1540282755446358038) (lf 3522841)) (node (lf 10403111059) (lf 855784546461073558) (lf 6376087639) (lf 3318163)) (node (lf 119307280490633) (lf 1859779) (lf 132506789404841) (lf 105563317338136)) (node (lf 125906229436549) (lf 5436465223) (lf 811091) (lf 14228455508))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 136903762043033) (lf 3309873)) (node (lf 83417800140907063963435012) (lf 106115557187765) (lf 1153045214564942040) (lf 3424615)) (node (lf 119859250946194) (lf 1630279) (lf 1925347) (lf 100066027552796)) (node (lf 127005875298439) (lf 14966972559) (lf 140754200363224) (lf 125356405981236))) (node (node (lf 1677860873) (lf 3691405331) (lf 1810525) (lf 3375425)) (node (lf 117110136283269) (lf 1564735) (lf 13134568226422339960868) (lf 3391859)) (node (lf 532505) (lf 5436383241) (lf 7584211047) (lf 12080930868)) (node (lf 368675) (lf 1080978823360118928) (lf 210014909087806) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 119311307530437) (lf 3326211)) (node (lf 113261375774854) (lf 846776247694688404) (lf 14832804045) (lf 3473749)) (node (lf 118209782161559) (lf 140750441922748) (lf 1044962122311188646) (lf 13087408144)) (node (lf 1466531) (lf 6241755205) (lf 141303419363565) (lf 1925155))) (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 119311441649815) (lf 3227941)) (node (lf 1220629) (lf 12685107355) (lf 778319) (lf 3514795)) (node (lf 972861642219094152) (lf 6778691653) (lf 136904835899561) (lf 117657945423896)) (node (lf 1368103) (lf 7449731143) (lf 2056419) (lf 15436415078))) (node (node (node (lf 11208302727) (lf 16644866148) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 136904298930329) (lf 3506485)) (node (lf 99516339626131) (lf 12685107381) (lf 1859683) (lf 3178861)) (node (lf 86322065875085) (lf 5839052807) (lf 62129722662957) (lf 116558702215196)) (node (lf 92919941079177) (lf 7583965263) (lf 2056411) (lf 16644472884))) (node (node (lf 92919001325703) (lf 12550856883) (lf 53332555767837) (lf 3408201)) (node (lf 7822230220957683957892) (lf 4362592303) (lf 1062977070778040516) (lf 3187075)) (node (lf 794689) (lf 1477237857751433224) (lf 7584210991) (lf 12886237248)) (node (lf 1417379) (lf 5704933395) (lf 17249018097) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 990910679573217476) (lf 3547567)) (node (lf 936845489248256140) (lf 1396149973036711958) (lf 1826911) (lf 3408215)) (node (lf 963853893275631750) (lf 1597507) (lf 62129454243941) (lf 131951059927056)) (node (lf 55528894275589) (lf 14832771277) (lf 141303419314385) (lf 16107462768))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 62126769446959) (lf 972895731106496662) (lf 3326247)) (node (lf 46732801122323) (lf 12550824091) (lf 122610177982670) (lf 3375461)) (node (lf 1946378259) (lf 55531042021381) (lf 1117020816129425576) (lf 10201423896)) (node (lf 10847144907794593103878) (lf 14027448519) (lf 1859763) (lf 2031784))) (node (node (node (lf 13355835527) (lf 16644882534) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 1117015867454570648) (lf 3424567)) (node (lf 99516339658901) (lf 106115557073053) (lf 8634112179769926238370) (lf 3375473)) (node (lf 990895282651824268) (lf 127007486173319) (lf 132507057823949) (lf 126454307012636)) (node (lf 128104984289417) (lf 7583965201) (lf 17248788669) (lf 116560447045686))) (node (node (lf 92919001391241) (lf 1482805) (lf 12839352759550854397980) (lf 3539273)) (node (lf 3691192343) (lf 4228309039) (lf 57731273482279) (lf 3383707)) (node (lf 6510092317) (lf 1679555) (lf 132507192058063) (lf 1597603)) (node (lf 1532067) (lf 14698586323) (lf 17248952513) (lf 15772155968)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 990910679573102740) (lf 3178773)) (node (lf 1543675923) (lf 104465887019174) (lf 6510338135) (lf 3539287)) (node (lf 1677893641) (lf 811075) (lf 132506789404901) (lf 10939990040)) (node (lf 99517145063557) (lf 15906480325) (lf 9445818464106941382832) (lf 12215189558))) (node (node (node (lf 1543577607) (lf 15033262176) (lf 1543577607) (lf 1543577607)) (lf 106114751783081) (lf 136903762043093) (lf 3309867)) (node (lf 46732801155093) (lf 35738221977645) (lf 123710025212121) (lf 3506533)) (node (lf 102814874558611) (lf 1026937276964839618) (lf 876643) (lf 10469269532)) (node (lf 100616656707719) (lf 14966972615) (lf 140754200363224) (lf 13087703092))) (node (node (node (lf 7305658333200028598407) (lf 2031851) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 14967087323) (lf 3391803)) (node (lf 117110136316053) (lf 12685058221) (lf 13134568226422340206660) (lf 3482023)) (node (lf 237585) (lf 7047012421) (lf 15906676941) (lf 16644276252)) (node (lf 1044928033423917192) (lf 132506252353741) (lf 140754267373756) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 1387141674136125460) (lf 123709890977949) (lf 3260747)) (node (lf 47832447000599) (lf 105565935583406) (lf 13208364209916567371814) (lf 3506559)) (node (lf 6510092305) (lf 1794255) (lf 1080995317913600174) (lf 14362632278)) (node (lf 7315234853) (lf 14698569875) (lf 141303956119745) (lf 14228676692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 1531274456545771540) (lf 3227907)) (node (lf 918828892453707908) (lf 103366241173668) (lf 15101305037) (lf 3375445)) (node (lf 118207768879251) (lf 141300197744817) (lf 131407143297191) (lf 11275468816)) (node (lf 811043) (lf 1679437) (lf 13577312605488510992432) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 131955623329876) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 1540278906820018198) (lf 3326235)) (node (lf 14161207443) (lf 4228358203) (lf 778331) (lf 3375457)) (node (lf 84122707067016) (lf 1613893) (lf 136904835915945) (lf 10201096216)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 811059) (lf 14362673238))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 106114751766697) (lf 136904298930389) (lf 3375413)) (node (lf 86321931657363) (lf 106115557187741) (lf 1153045214564942032) (lf 3457383)) (node (lf 1286173) (lf 5839118407) (lf 2056427) (lf 105563585773596)) (node (lf 6715398561535624495238) (lf 16040714383) (lf 2056315) (lf 126455917625396))) (node (node (lf 9739988966106397196292) (lf 12282405043) (lf 53332555817045) (lf 3408193)) (node (lf 6641530511650192507012) (lf 4362592315) (lf 130307766132933) (lf 3506547)) (node (lf 794649) (lf 1477237857751449668) (lf 62129856897103) (lf 12214255651)) (node (lf 483363) (lf 1728595) (lf 210014908956734) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 121510599237829) (lf 3350935)) (node (lf 1187857) (lf 103366241058964) (lf 14832803997) (lf 3490133)) (node (lf 118209782145171) (lf 1153027620231151792) (lf 1071984270166769830) (lf 116557896908816)) (node (lf 1859747) (lf 7315497029) (lf 132507192107185) (lf 1335403))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 122609976533143) (lf 3211559)) (node (lf 15944596496403) (lf 16845873339) (lf 123710025195735) (lf 3539297)) (node (lf 118757524684936) (lf 5704818693) (lf 136905372803241) (lf 123155503644696)) (node (lf 56628540203047) (lf 5302181903) (lf 2056403) (lf 1376363))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 1117015867454570708) (lf 3522869)) (node (lf 117108525670547) (lf 12685107357) (lf 6913040483) (lf 3309933)) (node (lf 846763051944411276) (lf 56630687948871) (lf 13429734148749316948012) (lf 117658213859356)) (node (lf 128104447402149) (lf 6510223437) (lf 2056379) (lf 105565330604086))) (node (node (lf 84122371432581) (lf 12282388627) (lf 51132995575837) (lf 3424585)) (node (lf 1237015) (lf 532543) (lf 1062977070778040484) (lf 3219847)) (node (lf 4362313753) (lf 745549) (lf 7449927759) (lf 548899)) (node (lf 1532077) (lf 6107619411) (lf 17249018081) (lf 125357211287616)))) (node (node (node (node (lf 1335443) (lf 2031683) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 990910679573217428) (lf 3383707)) (node (lf 936845489248256136) (lf 1396146124410372118) (lf 53332690034775) (lf 3424599)) (node (lf 963870385950048390) (lf 565315) (lf 7047274597) (lf 16644177936)) (node (lf 10773348923200854310916) (lf 15906513101) (lf 9445818464107210014928) (lf 2031651))) (node (node (node (lf 13221798021) (lf 16644751446) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 999917878962077846) (lf 3195179)) (node (lf 29139004497941) (lf 16845856923) (lf 1843297) (lf 3391845)) (node (lf 3959660571) (lf 125908377247941) (lf 1117024664621449384) (lf 15771828248)) (node (lf 100617059377319) (lf 14966989007) (lf 1728691) (lf 100067638165556))) (node (node (node (lf 11208417415) (lf 16107044971) (lf 11208417415) (lf 11208417415)) (lf 8855234388183685070992) (lf 6376104027) (lf 3473719)) (node (lf 117108525703317) (lf 12953559213) (lf 1876069) (lf 3408241)) (node (lf 778303) (lf 127008023044231) (lf 132507057823917) (lf 10469859356)) (node (lf 792726454291169416) (lf 62128917192721) (lf 15906611389) (lf 117659958689846))) (node (node (lf 684626317392527492) (lf 33538661834789) (lf 12839366271999003951132) (lf 3162443)) (node (lf 5838675991) (lf 516151) (lf 61029942616103) (lf 3408255)) (node (lf 4362280977) (lf 1794253) (lf 132507192058031) (lf 14227767331)) (node (lf 1053944579064430754) (lf 14295916691) (lf 17248821441) (lf 131954281152576)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 1761367) (lf 3375385)) (node (lf 82814444134824463330082835) (lf 104465887019158) (lf 6510338135) (lf 3391835)) (node (lf 1261021641035644936) (lf 1614019) (lf 136904835916005) (lf 11275534360)) (node (lf 125906229469349) (lf 13758931085) (lf 1007715) (lf 12886278208))) (node (node (node (lf 2617319431) (lf 15772418144) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 119311441764505) (lf 3326251)) (node (lf 46731190509573) (lf 35738221977629) (lf 141302345490653) (lf 3539301)) (node (lf 120407060603027) (lf 954875284410613892) (lf 1007723) (lf 10940022812)) (node (lf 127005875314855) (lf 16040714439) (lf 17181909224) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 16644964464) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 14967070931) (lf 3277117)) (node (lf 99516339626117) (lf 12685058205) (lf 13134568226422340206628) (lf 3506545)) (node (lf 532509) (lf 4765294601) (lf 15906676909) (lf 1376291)) (node (lf 1044931881915957384) (lf 123709085556881) (lf 137454792966332) (lf 12214689846))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 14832853205) (lf 3293515)) (node (lf 47832446984211) (lf 105015844192430) (lf 13208337187768711561254) (lf 3539327)) (node (lf 1335331) (lf 1925327) (lf 1974385) (lf 15033172003)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 1157561459784024256) (lf 14362001475))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 1531270608053633044) (lf 3252619)) (node (lf 1171471) (lf 103366241173652) (lf 123709890863261) (lf 3391829)) (node (lf 100615582834823) (lf 106115624304816) (lf 1071984270166999238) (lf 98965710602256)) (node (lf 1351843) (lf 6241787981) (lf 13577312605488242360368) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 16644735060) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 1540282755446259734) (lf 3522847)) (node (lf 12013756563) (lf 94905178124558541550665754) (lf 6376054863) (lf 3408225)) (node (lf 972861642219094152) (lf 5704884293) (lf 136905372803301) (lf 13087473688)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 679987) (lf 15033761888))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 123709622493337) (lf 3391797)) (node (lf 99516071190675) (lf 12953559227) (lf 1153045214564909264) (lf 3506535)) (node (lf 6241361941) (lf 6912860231) (lf 1941613) (lf 10469531676)) (node (lf 8486285992611741450374) (lf 1712209) (lf 1007707) (lf 12080472116))) (node (node (lf 84122371432583) (lf 12550840499) (lf 51133398294557) (lf 3547567)) (node (lf 7822122132367603810436) (lf 4362592311) (lf 130307766132901) (lf 3252619)) (node (lf 532497) (lf 1477237857080344584) (lf 62129856897071) (lf 12215148598)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 210014103650366) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 121510599237781) (lf 3449251)) (node (lf 792713258540826760) (lf 1499191) (lf 14832738461) (lf 3539285)) (node (lf 118209782145159) (lf 140750441922736) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 1351717) (lf 7315628109) (lf 141303419363505) (lf 1925283))) (node (node (node (lf 13221601413) (lf 14362173526) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 999917878962176198) (lf 3227943)) (node (lf 46730922074131) (lf 12819325083) (lf 123710025162959) (lf 3195235)) (node (lf 118757524668552) (lf 6778560517) (lf 1117024664621465828) (lf 125354526933016)) (node (lf 56628540137479) (lf 7449731087) (lf 2056371) (lf 1925288))) (node (node (node (lf 10134610055) (lf 15772467302) (lf 10134610055) (lf 10134610055)) (lf 106114751733905) (lf 1008925627905638552) (lf 3359031)) (node (lf 117110136283283) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 990878240020267148) (lf 56630687883271) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 128104447402121) (lf 7583965261) (lf 16846266557) (lf 12214362166))) (node (node (lf 92918464454789) (lf 12550824083) (lf 12839366271999406669852) (lf 3457353)) (node (lf 30238247673875) (lf 4228341815) (lf 1044961022799544484) (lf 3416479)) (node (lf 6509797401) (lf 12175328519692063703106) (lf 7449927727) (lf 1597475)) (node (lf 1433763) (lf 5839151123) (lf 17249018049) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 2031811) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 972894631594852500) (lf 3326217)) (node (lf 936845489248239752) (lf 11437260579116744491030) (lf 6510338139) (lf 3473751)) (node (lf 1253401) (lf 581699) (lf 7584161895) (lf 85772107743256)) (node (lf 99517413531813) (lf 14027432077) (lf 9445818464107210014896) (lf 2031779))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 999917328870719638) (lf 3244331)) (node (lf 46731190542357) (lf 1548349) (lf 6510338141) (lf 3424613)) (node (lf 6107144219) (lf 125907840311429) (lf 893035) (lf 131951596797976)) (node (lf 96218610196615) (lf 16040730831) (lf 137454121795762) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 16108052592) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320592) (lf 8255152219) (lf 3506487)) (node (lf 99516071190661) (lf 12953559197) (lf 55531981545509) (lf 3441009)) (node (lf 10551960982613441822734) (lf 963883583311200390) (lf 16175177933) (lf 15771861020)) (node (lf 1044931881915957412) (lf 132506252353743) (lf 140754267504860) (lf 123157516910646))) (node (node (lf 756683911430455428) (lf 29140480991253) (lf 123709890978005) (lf 3195211)) (node (lf 30238247673863) (lf 106115691405495) (lf 61029808136231) (lf 3441023)) (node (lf 6509764625) (lf 1925325) (lf 132507191861423) (lf 14228414548)) (node (lf 7315267629) (lf 14698602707) (lf 141303956250849) (lf 16644571200)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 91277957943850287122137102) (lf 52232641470535) (lf 3408153)) (node (lf 10134659219) (lf 100617260679318) (lf 6510338127) (lf 3277149)) (node (lf 119307280507029) (lf 1630403) (lf 128108608659625) (lf 98966247473176)) (node (lf 125905424130181) (lf 15906480269) (lf 1007699) (lf 1376323))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 136904298930391) (lf 3457327)) (node (lf 46732801187861) (lf 11658630518499585654812) (lf 9445746397716005191888) (lf 3359079)) (node (lf 120409073868947) (lf 1026932878448541828) (lf 1941739) (lf 11275567132)) (node (lf 127004935774343) (lf 13893165199) (lf 17181909208) (lf 117659824472116))) (node (node (lf 1677795335) (lf 3557187603) (lf 14967070875) (lf 3309885)) (node (lf 117108525670533) (lf 12684992669) (lf 13134550210374361710628) (lf 3539313)) (node (lf 794653) (lf 7047094343) (lf 8855504637150434525356) (lf 1376419)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 140753327849660) (lf 131953610063926))) (node (node (lf 112711552868493) (lf 11363464594523139899412) (lf 14832853149) (lf 3342667)) (node (lf 5838921751) (lf 1581121) (lf 13208364209916567142438) (lf 83572547584016)) (node (lf 303139) (lf 1794243) (lf 62129856946257) (lf 15033720928)) (node (lf 12685025453) (lf 1744981) (lf 3162371) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa7242fc3490841 0x66c146486184ca 0xf9c211486381ba 0x219e2cf85e490cb) (w 0x1b5435ac6ef0d69 0x21ae1ce808290d3 0x21b612d80bb04f5 0x19a4437c6f30d21)) (q (w 0x193e379864e90e3 0x178a439c5b30a11 0xcc19f48758ac6 0x175c20984150aa2) (w 0x50a43bc3f30b96 0x53e0a781530556 0x179443cc5a10525 0x183c30886f70cae))) (q (q (w 0x108a43dc6950d32 0x16b420a487d8b4e 0x96c149487f8bae 0x1012441c0ff1103) (w 0x35c00c488587ce 0x1bcc3784887818e 0x222e07f84249113 0x21ec211488d87ce)) (q (w 0x223e1f380ff0952 0x169c15e80b504f5 0x17bc2f687ea9123 0x225626684f89127) (w 0x1a1244bc0db0829 0x16a244cc6910de6 0x1992370c6150dc2 0x1bcc352489b8dde)))) (q (q (q (w 0x101a44fc6f1113b 0x1b4c2c348a19132 0x1b1436d86969147 0x229e2d184de914b) (w 0x1a9c454c6ef0d0d 0x1fdc29587ec9157 0x227434848ad8f3a 0x1aa635586a8913b)) (q (w 0x1a2244dc89b0c8d 0x192c13e46898dd2 0x1782457c68d0c22 0x22ce21088b18b3e) (w 0x7d245ac2e90bc9 0x9140fa48b7832e 0x87410c82909173 0x87612883108433))) (q (q (w 0x9f245dc39f0bb9 0x1bcc36948bd84b6 0x23062a885de917f 0x2092461c0db0255) (w 0x19f2462c7c901b6 0x79c1b7863b0d46 0x23260dd829e918f 0x33c465c269050d)) (q (w 0xeb41d788b2919b 0xebe1288308875b 0x18f2459c2d10bb5 0x105231ec1e70c1a) (w 0x219c21048cf87e2 0x234e0dd82a091a3 0x176a46ac5a509bd 0x17340fa48d785ba))))) (q (q (q (q (w 0x236e2b185e691b3 0xa1a46ec48d0829 0x7f40fa48df84ca 0x191e377864691c3) (w 0x205e3cb88170031 0x238e24785570bbd 0x239634686ab0c95 0x96c457c8af080d)) (q (w 0x1ae436d868a91cf 0x23ae26f840711d3 0xa1a476c1bd0a19 0x6d415048ef85ba) (w 0x1a36355868c91e3 0x23ce0c3818903b5 0x1afa47ac5470bbd 0x23de35986bf8de6))) (q (q (w 0xa7a47cc5c70bc9 0x172c23048fb8b6a 0x23fe24284be91fb 0x101a480c5510b2d) (w 0x18ec0f349038b4e 0x1bc645f86f08c77 0x118245fc48911ad 0x108a1fdc3fb027a)) (q (w 0xa7c3b3490590ce 0x23ba483c1890316 0xb5c18848ef84ca 0x242e17482909213) (w 0x243606880c50031 0x4ba487c0ab0255 0x1274210491181a2 0x1bdc34c88d09227)))) (q (q (q (w 0x194c32b860f0c22 0x183e174849b0522 0x184637b86e90d29 0x169c45a86958842) (w 0x183e24d860f0b42 0x194a468c6e90cd9 0x1812329c6f70dd2 0x1431b89158dce)) (q (w 0xb2c16d81f4922f 0x19e248dc2871233 0x24561b78005122a 0x9e245bc8b70511) (w 0x994144491d84b6 0x1a1c377866a923f 0x248e0b587229243 0x156c27649258bde))) (q (q (w 0x24a62d28290924f 0x7d2495c25b0521 0x22a166c2cd05be 0x193c33442298452) (w 0x182e306860a85bf 0x183630a86911225 0x195c496c6ab0d31 0x232e06588ca925f)) (q (w 0x24c617185c50bc9 0x23ba499c26b03e9 0xba4495493581ba 0x24e62e585b6926f) (w 0x24ee23580bf0809 0x249649285010b79 0x108249ec32b0fd9 0x10ec2dd493f87ce)))))) (q (q (q (q (q (w 0x250e49784269283 0x1e6a4a2c92f0529 0x1aac33849478c1e 0x188e30986228ce3) (w 0x1d024a4c32b0805 0x1814002494b816e 0xadc43646058c0e 0x101444c89128c0f)) (q (w 0x884184494d87ce 0xcac3e1494f844e 0x254e19587d892a3 0x25563da81bd0f31) (w 0x6240e089330539 0x255e01a83409267 0xa124acc0ab0811 0xac42db495b84ca))) (q (q (w 0x1966309865892bb 0x7d24afc2690031 0x17e43e449618372 0x22f605d88bc92c7) (w 0x79a309c6130c99 0xf441b2464d922e 0x18de31b81e6922f 0x7d24b2c67906dd)) (q (w 0x257a164c2d90592 0xb6614682870336 0x15142d782ad116d 0x1b6636d86d8916f) (w 0x257e195851906c9 0xa1a4b3c6b50cd5 0x5e43ce49698062 0x80e101828692d7)))) (q (q (q (w 0x16f24b6c0bb04f9 0x5bc3a2496f8bd6 0x25ce2f785bc92e3 0x19ba4bac1790fe9) (w 0x2ec4a5466f8db6 0x248649084069297 0x54a492c1651249 0x18c382497780f2)) (q (w 0x25ee2ae84ec92f3 0x25c24bec325080d 0x16842f2497182f2 0x2606454861e92ff) (w 0x17fe30085ff0009 0x109a300c86f0c89 0x60c4b6498381da 0x1a44212496d82fe))) (q (q (w 0x185620286850c2a 0x244a307c60f12a9 0x5e43f3495587ce 0x261e2f7879c930b) (w 0x6240dc891905b1 0x714132891a85b3 0xce4277491b8312 0x262e21d85c09313)) (q (w 0x24a4c6c31f06ad 0xce420d498f80f6 0x264e24d87a49323 0x1eda4cac4490b81) (w 0x6ac3df85ef0c1e 0x14042e084430686 0x251c3d2460f924a 0x246c0e0879d0886))))) (q (q (q (q (w 0xd0c0d585ef05b2 0x1704221835706fa 0x1640c488870a02 0x16f4307831f124a) (w 0x11ac4a642d98a02 0x19a44af460f817e 0x246e22185c0910f 0x2424a3c9250a02)) (q (w 0xff42db494d80da 0x6f40b58986932f 0xf824ccc5010b7a 0xe5e04a808f072e) (w 0x265a1f0c2f5111d 0x15740fa82b30276 0x133c2d485c50bba 0xdbc33c86e70d62))) (q (q (w 0x11a4166890d02a2 0x1fb43a2846308ca 0x1b944af893b0972 0x1aac33486850d4a) (w 0x255434886990de6 0x6e41e8825b07ce 0x1f343fa87e70936 0x1e743b487e30fe2)) (q (w 0x16f42f585ef0fd2 0x13c40c4816b132a 0x249428185010686 0xdec1be899905b2) (w 0xc7c4a383570742 0xfc4218413b80b2 0xad415985b685b3 0xad607684248567)))) (q (q (q (w 0xd5e14b892f0849 0x170a1bec4490b75 0xe6c27645018896 0x19e61f884168a07) (w 0x1792358c6f30d65 0x113a486c4a905da 0x16742f4492586a2 0x4408945e989f2)) (q (w 0x2dc3a14947802a 0x266622285be932f 0x139e2ec84e70509 0x16fa4cdc09f01cd) (w 0x7f4142499d887e 0x267e10085d90b5e 0x161a4d0c5630bc1 0x1ba437b49a38de2))) (q (q (w 0x14842fb85bc934b 0x7a40f682fa934f 0x1474268850a9353 0x2400381129357) (w 0x26be2fd899c935b 0x25a6132896912b5 0x229e19588a7080d 0x10124d8c10d102d)) (q (w 0x7d24d9c8651132 0x101a162c2c505a6 0x229421249b5927a 0x69c14249b789fe) (w 0x1b024dcc1ed04ce 0x16414f49bb8dde 0xef42bd49bd80ae 0x15b42b788c6937f))))))) (q (q (q (q (q (q (w 0x270e43883669383 0x1b5a4e2c4d10a11 0x12c09649c78dd2 0xf9c1a486149393) (w 0x272e43485848c2b 0x169435586c709f9 0xbe416246998d32 0x13e2162c30f0622)) (q (w 0x1a641ab49cd8b3a 0x1ba435b4357884a 0x1ade47484da8d33 0x1b0a4e7c5470bb1) (w 0x1a5c21049a5934a 0x1b1636d86c493a3 0x101a343c9bb0d0d 0x241a4ddc3e712a2))) (q (q (w 0x12bc26349078216 0x11ec26149d387ae 0x2264201447b895a 0x1ae636d86b893ab) (w 0x275e09680270251 0xa324ecc51d0b81 0x15c28749db81a6 0x19b64e3866c93bb)) (q (w 0x176c4e3c5af050d 0x100c20384630156 0x16bc4e784e293bf 0x273e1468287031e) (w 0xbdc17c824d03e9 0x7d24f0c30b0622 0x15442ec49e385ee 0x137c358869093cb)))) (q (q (q (w 0x13341a4832b084a 0x1ac611188e08d23 0x1ac2470c04d0a15 0xc44143828d04ce) (w 0x27a606d841693cf 0xdaa4f5c5b30509 0x16cc14449ed87a6 0x27a61f889e893df)) (q (w 0x124f8c3950991 0xaa417d460b8c16 0x27d60d1828893e7 0xa7a4fbc22b0535) (w 0x27e61328861044e 0x13ea4fdc5cd03ea 0x27e44f949fd899a 0x80c14449ff90c2))) (q (q (w 0x280617182a08407 0x8841504a038356 0xd2426684fc940b 0x28263088422940f) (w 0x27fe13289ff050d 0x26de2b18349136d 0x16da505c5fb0b7d 0x15414d4a0d8142)) (q (w 0x28464d285e6941f 0x1bfa361c6e90d85 0xa3c48346e987a6 0x285624184149427) (w 0x285e16a82c703e9 0x281617c8a05061d 0x212a4d9c3e71365 0x15842874a1989a2))))) (q (q (q (q (w 0x189e33386269437 0x279c2d7853f0bb1 0x279e168830b050e 0x45250ec0ff0fb5) (w 0x21aa50fc26504d2 0x144114486b805e 0x8a60c5827080a3 0x134a138c31f06b1)) (q (w 0xc7419d43598646 0xff619083fc8677 0xcfa19ec31d0679 0xc741a0433f863a) (w 0x7160c481c48683 0x71a0e4c1890391 0x15042bd41c78312 0x157e29f855e89a7))) (q (q (w 0x6920d3c187034d 0x61c0d441a5830e 0x15ee18e89568353 0x1ac24abc43d13d1) (w 0x15044df46b1830e 0x153e29b854e937f 0x6c22a6c5370a99 0x6040d941b18302)) (q (w 0x15c629c85708367 0x652267c53b099d 0x1454503419582fe 0x26662f6899893d3) (w 0x26e24cfc2db133d 0xdfc43b49b983e6 0xeb625383ac90ef 0x27024dbc517136d)))) (q (q (q (w 0x182400249c18a72 0x1630180048c13 0x79a04ec6190139 0x18e40f346038c6a) (w 0x87e31f821e83cf 0xdba153c65b054d 0x19dc1b746198cea 0x18e633d836e8c6b)) (q (w 0xdba31fc67d06dd 0x1a041d8436f8cfe 0xec634183b08cb7 0x133a22cc69d08b1) (w 0x1b8c2d444cf8d5e 0x16a637285a88ceb 0xa9a32dc6f30cb5 0x1bbc22c42a78dde))) (q (q (w 0x19d6377867488b3 0x188210fc6db043d 0x1aac1d846218d56 0x276333809c8763) (w 0x1230cc6eb0c31 0x1bb430140058dda 0x18d637686348c07 0x18aa267c6ed099d)) (q (w 0x1b9c317462b8dce 0x79e36881e68c5f 0x1a8231cc6d10c71 0x1a8c30446678d46) (w 0x18fe351863e8c13 0x18ca312c6610c49 0x198430b46338cc2 0xde61bc80188c2f)))))) (q (q (q (q (q (w 0x62190c3210031 0x1dbc00c431d863a 0xc4e18980188cc3 0x6218fc31f0031) (w 0xdcc00c43238646 0xdfe1bf801886e7 0x6233bc7a10031 0x1fec00c467b900e)) (q (w 0x19fe3f280188cfb 0x62340c8130031 0x1f4400c46838ffe 0x1a8640580188d3b) (w 0x62351c7270031 0x1eec00c46ab9006 0x1b4638580188d5f 0xe0a00cc7490031))) (q (q (w 0x1dcc1c14017802e 0x3600683828db7 0x1b6a009c0130705 0x6341ac43838f1e) (w 0x19860be866086b3 0xc8a189c7710625 0x6142674323831a 0x19de3af8676899f)) (q (w 0x19f233dc7830cf5 0x1dac33f467d8eee 0x1a063c986808cff 0x1a72341c77b0d05) (w 0x1e1c350469d8ece 0x1a8e38d86a28d43 0x1aba355c77f0d55 0x1c0c36846af8ec6)))) (q (q (q (w 0x6639e80188da3 0x21da36dc9330541 0x145434846e386ea 0x41c081867e8d23) (w 0x97c12e864c8dcb 0x4c00b881684bb 0xc72326c85b001a 0x205a373c1070206)) (q (w 0xa4a375c1070206 0x142a376c2e701fe 0x196414946ef837a 0x176a381c6fd0de7) (w 0x16b4385c55f0416 0x21fc20a841b0736 0x88c12b47278906 0x32406c86768e93))) (q (q (w 0x1dbe1a487c48ecf 0x1dce3e485630f89 0xa223c7c25b0dd9 0xc823d0c2650336) (w 0x175a3ddc8fb0376 0xf5c25f470b8e16 0x41c08186ae897f 0x90412589e28fa3)) (q (w 0xc3a3f2c3110616 0x285c12087fb85f2 0x8b404747ff8fca 0xc414248038446) (w 0x202e4dc8267100f 0xc2c4cf822303ea 0x2452409c9e70622 0x102243bc3eb07d2))))) (q (q (q (q (w 0xf441b54915816e 0xa340c784de9267 0x102420180ab0b46 0x278e103855e9373) (w 0x281e45486b51371 0x191c454890304f5 0x176c10088d89207 0x10ec2df42018bbe)) (q (w 0x204e168881291b3 0xa1c0188207034d 0x177c2ed85af050a 0x99c4058286834f) (w 0x92c12081f49017 0x288607786048497 0x161247cc49711f1 0x1b7a511c5370a72))) (q (q (w 0x92c38a46df8c46 0x153a512c79710b6 0xa4a2a7c63f0d9a 0x3be077826384c6) (w 0x212513c4650805 0x12842f3439d873a 0x38420a4a2985ea 0x158c27c4a2b891a)) (q (w 0x5c33f4a2d899a 0x23a517c00d0026 0xbc42f24a3180f6 0x61426e87809467) (w 0x3dc5104a3582fe 0x28de07982929443 0x178a4d8c10f1361 0x100a51cc213042a)))) (q (q (q (w 0x153251dc319062a 0x186629b86190d96 0x237a022c04509f9 0x10c02246cb85a2) (w 0x11626684da8087 0x11ca51ec2d112b5 0x181434f80af015a 0x1782056c9650c72)) (q (w 0x1792239c53d0a72 0x136a51fc2e50b92 0x151c2eb4a41871e 0x291601a831c9487) (w 0x2912523c1c10545 0x124c21a4a45830e 0x28be3f98a2e9493 0x136a524c3431491))) (q (q (w 0x178a525c5370a76 0x7042844a4d8b92 0x4c3414a4f8aea 0x29464188017001a) (w 0x231a529c9b10861 0x17342ee4a3f947e 0x295e2b085e094ab 0xcfa52cc3430869)) (q (w 0x296e20a84170732 0x176252ec009019e 0x19643644a5f8b9a 0x18fa148c29114c3) (w 0x289a531c49f092e 0x10ec20a4a2787d2 0x1ad45254a6587e2 0x93412181f494cf)))))))) (q (q (q (q (q (q (q (w 0x62c0c38284849b 0x29ae39e82cf14d3 0x29b6331864f0525 0x142c283822b0389) (w 0x29c6455840894df 0xa1a1acc54306b1 0xfe41904807900e 0xede1db84d294e7)) (q (w 0x29d631b862f0365 0xcfa53bc2e70525 0x1a342014a798736 0x6bc14a4a7b8d76) (w 0xe9c1d184f894fb 0x29fe1a183648747 0x2a0618b831506c9 0x15c1dd842d1319))) (q (q (w 0x2a0e0518142885b 0x16fa1fec0a507f9 0x940424a858886 0xa1a012c093012a) (w 0x17b42df4a8781a6 0x2a2e2fa89e69513 0x1544546c5f10bad 0x2a462258a88951f)) (q (w 0x175a20dc4830835 0x3c03b4a938aa2 0x275c094812d01d6 0x285c12687fa952b) (w 0x17a254bc9e1058e 0x1bec2f34a9985c6 0x2a7608581289537 0x238254fc3b31319)))) (q (q (q (w 0x184c13f48e18096 0x286c2f34aa1831e 0x2a8e43784229437 0x1cfa552c59f0845) (w 0x17cc54b4aa7891a 0x2aa623589b2952f 0x16fa555c06d025d 0x21bc4324aad8bde)) (q (w 0x2ac62f585be955f 0x2ace08588fb0865 0x10c455ac3bb04e1 0x13e255bc3f90866) (w 0x4ba2b2c565068e 0x1cfa55cc1290092 0x17244634abb85ae 0x179c2f283ab0ad6))) (q (q (w 0xeae43788890842 0x275619589d510bd 0x2af62aa81a109d9 0x16f255fc0bf1365) (w 0x4ec2844ac18a42 0x24b454d413b8a0e 0x13b254dc85f0ac6 0x149c2de4ac389a2)) (q (w 0x147426884ea958b 0x27de11789f6958f 0x19da564c3f10865 0x2182565c0e3019e) (w 0x2b12507c265141e 0xcac48a4acd8bd6 0x2b3e02a81c6922b 0xa6c04f80550ced))))) (q (q (q (q (w 0x134409d4ad1853a 0x14742de4ad38a3a 0x2b5e2f788d895ab 0x196a56cc1fb0c31) (w 0x21bc2b48345075a 0x229427c43ad9112 0xc4256dc4270cb7 0x1bc42c14add8496)) (q (w 0x2b8619588ea95bf 0x1ac2571c06313d9 0x177a358c95b05ee 0x1adc2034ae58906) (w 0x26da573c32b0d6f 0xcac20449b787ce 0x133428984dc95d3 0x2bb607d842495d7))) (q (q (w 0x1052577c4d10b6d 0x2442578c4130066 0x10fc5444af380e2 0xa1c1348a4495eb) (w 0x2be620c8af7851a 0x2bee24d82e910f5 0x2bb407d85ef0fc6 0x1e7a57ec3170632)) (q (w 0xd941e888110a5a 0x19bc18a83170a22 0x20142b08ad295ff 0x1bec404895f0bce) (w 0x2bb2580ca9b0cde 0x22ca581c319062e 0x239413d4b058bde 0x225e223889691cb)))) (q (q (q (w 0x222e18c83171115 0x2c1e2f883df0989 0x53a584c19d0519 0x3418940818102) (w 0x2fc13d4b0b802e 0x2c3e10381a4961b 0x176a588c2d70bbd 0xb441464b1385ae)) (q (w 0x2c5e24685dc962b 0x22fa379c6f30d35 0xf6426348bf8bda 0x2c6e30986bc9633) (w 0x2c7621883bb0865 0x10c258fc44b0251 0x96c51b4b218876 0x2c8e2228a14946f))) (q (q (w 0x2c9620a8399082d 0x170a593c4430221 0x1e7a594c44b0bf6 0x14842dd4b2b8a4a) (w 0x2cbe28e85ba965b 0x196451bc2f5146d 0x2c0c05d88a09663 0x10fc22287fd0ff2)) (q (w 0x1e7a599c3150632 0x15c2184b358a56 0x117c0a14b37885e 0xc5418b89168287) (w 0x110c0bc872488bf 0x1f8c2f688010b82 0x2cda48bc5bd0bde 0x16ea59cc3f10876)))))) (q (q (q (q (q (w 0x2cf621f8b3b8bee 0x2ec0c789ef0f71 0x1ad420384df0156 0x1c9422f866b1152) (w 0xc6421d84430ff2 0x2cfe402831b062a 0x13b25a0c43f0b81 0xcf42774b438aa2)) (q (w 0x160a5a3c927168b 0x2742434c4db10d2 0x274618c831715fe 0x2dc3a382dd13bd) (w 0xc6459987b9080e 0x2c0c34988a9062a 0x2bfe400844b0e4a 0xc5418c80bb080d))) (q (q (w 0x1fe42f68afe9607 0x2cce29385c295ff 0x16ea5a4c5c50ce9 0x106e43f841b09ca) (w 0x2372272c06b03b9 0xfc421e887f81aa 0x176c15581409697 0xaae4f885de8283)) (q (w 0x19d24f8c5f50985 0x19643764b4d84b6 0x9a41fc80a8969f 0x2c2a5a8c105018e) (w 0x89c1874b0b8026 0x154452f4b5383ae 0x2c2e4078b0a94bf 0x23f25aac4d109dd)))) (q (q (q (w 0x239420348fd895a 0x2d5e59b831e91cb 0x104c5acc5ad0bad 0x29d21c8c391072a) (w 0xc406876d046a 0x203612d8a768007 0x8de11b83d30b0d 0x1c2a1e9c0c90625)) (q (w 0x2a2440a4a7588f2 0x2d6e29285c094ef 0x13e436386711501 0x158c18d83170a2e) (w 0x111457f87fc96bb 0x12d440a8a77087e 0x1afc5164a778f9e 0x144418b8a810cd2))) (q (q (w 0x201453b880107a2 0x1e7c29288090a56 0x2d7e2f78aff8b7a 0x1a5c49683d11601) (w 0xc5c22484210ff2 0x1702580c49b0632 0x2bf43928b0113a2 0x29dc400849b05d2)) (q (w 0x2d7c3f187cf15fe 0x145c4388a8093a3 0x2bf618c83d110be 0x168411980031215) (w 0xba42f18a4d0b0e 0x2cfc2e040038f9e 0x2b4c3fe85250276 0x19c436e80030ac2))))) (q (q (q (q (w 0x19cc32c86691112 0x27442f787e31502 0x2bfc1e88b5d1012 0xe3cf8a771002) (w 0xcf42e880330519 0x262c27784ed124e 0x144448b4673833a 0xe4e887fd0006)) (q (w 0x16f21e9c0d907a5 0x17ac3cf86dd8a5a 0x472001c0031022 0x14b44b747cf9302) (w 0x36c21e88ce922f 0xe0018814919f 0xa7a4c0c3f70861 0x2c3c27549d184da))) (q (q (w 0x6f40ed4a7789de 0x2bfe2e088149503 0x2004587c49b15f9 0x2cd457f4b3f9522) (w 0x13ba59ac81515ff 0x20243cf84d1033e 0x204422f8afd0a22 0x112c400849d159a)) (q (w 0x109434b866f102a 0x2cd40768319062e 0x40c189810b0ffa 0x2c0257ec003020e) (w 0x162c36d881105c6 0x1ff42de813b040e 0x147456384ef1002 0x2cd4407844b0886)))) (q (q (q (w 0x2054268800315fa 0xc6418b89128b17 0x145c566881095fb 0x2b3458788109603) (w 0x112c22188010ffa 0x2cd42c58809102a 0x117c30686688b17 0x201418c83170a32)) (q (w 0x2cd628885c0961f 0x16fa587c58b161d 0x118c5214b5f8892 0x9dc33a4a4389b6) (w 0x175c3dc85c516c3 0x2ac2a3818f123e 0x101c26d84df08c6 0xc645af87f91476))) (q (q (w 0x17ac001831b062a 0x1a1435989130d26 0xc5c3068319062e 0x25ba306c5150632) (w 0x183440487f98a42 0x20145878811102a 0xf445ae458b8b16 0x2cac29688091022)) (q (w 0x205422185c10f3e 0x20022c5c58b0ffa 0x20542c58a3b9522 0x2c3e02c83d28b17) (w 0xa7a595c4830825 0xcc0954b63837a 0x1345594b658056 0xdd4258404b8096))))))) (q (q (q (q (q (q (w 0xf4c1fa8b249567 0x20240e1833f0626 0xc6c18b81ab09fa 0xc4e288858b0006) (w 0x2c2a1e9c52d1329 0x105459283bb08fa 0x10f41f884310866 0xc4c4ec88088777)) (q (w 0x244c34b86c509fa 0x112418d8319062e 0xeea189c1ab132a 0x1ff41f88433161e) (w 0x20042c58b650626 0xc4e40a84491522 0x23ec43f81730e8d 0x2ab440087e30626))) (q (q (w 0xc40a84491522 0x14444ca88148627 0x2cfc40443138626 0x1ff41e985251022) (w 0xc4ca83130216 0x2042189c79f102a 0x17044048527167e 0x162c5b2834113b2)) (q (w 0x200422582b50626 0xad618c831715fa 0x200422f87f91021 0xc5e34b866f1522) (w 0x2044566860d1009 0xc5c4048a3b08be 0xad615a86970cde 0x110c5b28aff0681)))) (q (q (q (w 0x162c15a87fd0216 0x2cd415ac0030626 0x14545808804862f 0xf4e540879e8777) (w 0xc1a0857b0056 0xeec40485110b16 0xf4a1a0c313056a 0x1444001802b006a)) (q (w 0x9ac11781f487a7 0x6f40cc829f0542 0x1e7c001880f0ee2 0x1b9c19e839b09da) (w 0xd0456984d107a6 0x112c40083bb1012 0x1dc415a8511062e 0x2054189858b0006))) (q (q (w 0x6740638288856b 0x2a609e80a88627 0x13ba09ec19d123d 0x21f414a43178822) (w 0x3400b867c8683 0x19f21ddc8230026 0x29ca1e9c0c701ae 0x104621a843106aa)) (q (w 0xa1222fc22509a5 0x22e22bdc19d04ce 0x8fc2cb458b8476 0x18362ef82cd0aea) (w 0x1b9e0dc823f03b9 0x6923a3c4450b75 0xb743a241a5806a 0x13f410d81b08ffb))))) (q (q (q (q (w 0x1344377480589f2 0x159628b85649013 0x203e16b85f30bbd 0x20460fa82cd14a9) (w 0x22e605980c10c15 0x3400980170d45 0xfdc47e4a3b8e6a 0x21f414948fd88f2)) (q (w 0x2956437864f01f6 0x752539c6590d1d 0x9ea57ec031004e 0x147c404425d84ba) (w 0x2bfe24d89049013 0x146426f4b0185d2 0x158456987810656 0x1da43c882e90bce))) (q (q (w 0x6140bf85ef12de 0x196437e86510d6a 0xf9c24d885f0f0a 0x2192585c657125a) (w 0x220c07f8657125a 0x17bc0b58768961f 0x2c942f6877c964b 0x193c3318302964b)) (q (w 0x60c0c0890b05d2 0x2cd62f587908cc7 0x16e42248b0b0ee9 0x1a461f386909617) (w 0xd244f488a5084d 0xa1c04f8660967f 0xa6c0da891912d2 0x1e2c0be8861141e)))) (q (q (q (w 0x2bf43d04b6584ca 0x2da659f878496cf 0x14ac29284a90f02 0x12408781dd0ef2) (w 0x2da25b5c0ed0302 0x1c625b4c1810a4a 0x19840818b6d82c6 0x1da43ae8b6716d6)) (q (w 0xbe44fc82270446 0x19840838b6c96cf 0x25a41328287013e 0x5f43c58b671232) (w 0x17bc358831096d7 0x2d9c48c8b6b0ed2 0x2832358c17d0f16 0x7d433083590562))) (q (q (w 0x5f40cb81bb037a 0xa7c3ae82650f16 0xa1414389690d62 0x5f43c58b671232) (w 0x6743ae466184ca 0x2d9c48c82850cc2 0x5f6132878b02fa 0x5f60be8b650eb9)) (q (w 0x6140c0834909f9 0x19862b184fa89fb 0x137a358c10f1191 0x6140bf878b8656) (w 0x1e82506c7811193 0xbe44784b6581ae 0x5f60be879491e3 0x108a4e2c1c11389)))))) (q (q (q (q (q (w 0x12c09648b19162 0x2d9e2f68a848097 0xa225b5c483119d 0x2a243ca4b6d8b6a) (w 0x12142af85d896df 0x2dbc225879496e3 0x2dce2f6879496df 0x16f25bac7950b7a)) (q (w 0x26643ba4b778a22 0x1b1c4968aed07ce 0x1e143bc89e90692 0x14ac292899d0f02) (w 0x2dcc3ca8b750eba 0x1d940c08b6f0e32 0x126c59f4b6f82fa 0x16f424d8b68967f))) (q (q (w 0x2dce29585bc96d3 0x1d9407d8b690f02 0x2dd65b7877d02fa 0x232435986bf0cc1) (w 0x14b43c087850f22 0x16f43ba852b0a4a 0x6045ba877911b2 0x25142114661830a)) (q (w 0x19865bb866091b3 0x1dd402e84491185 0x1b1c338895f06d2 0x27a41a483d101da) (w 0x1e043c2879116d2 0x144429585250a5a 0x1de45b7877d0302 0x16f43308719150a)))) (q (q (q (w 0x1e52330c7950eba 0x2cd43ca48c38bde 0x195436284fb0ac6 0x6140c181811216) (w 0x1c624a2c8c30ed2 0x17042218b3582f2 0x126c3bc875d0a4a 0x242c32c86fd0bce)) (q (w 0x2dbc3be81830302 0x19842f7876905d2 0xb025b4c17d0eca 0x23e40b9863f0cbe) (w 0x242c33186590dfa 0x7940f181830302 0x1df413987890eda 0x5f43b282e916de))) (q (q (w 0x1da451a85810a92 0x17ac3c885690bde 0x158456987810cc2 0x78e5b7877d16d2) (w 0x78c35e86591215 0x60c0c085ef0ed2 0x1e54330817d0eca 0x5f43b289450f0a)) (q (w 0x145c3c841e38cc2 0x19ca0f2c6610bd6 0x144428c878109a2 0xb0633085eb0f22) (w 0x2c2c58080fb0e31 0x1df42e082c10ef2 0x24b4288866116de 0x1bf40f287850cae))))) (q (q (q (q (w 0x6040c1890b0cb2 0x1d740f1817d0eca 0x230c330417d8f2a 0x78c0be876883c7) (w 0x78e50884fa82fb 0x1cea0f2c39b0679 0xb0c2bd42c182de 0x14241de898c8587)) (q (w 0x41c03581248b03 0x198647b88c88cbf 0x157a331c26b0535 0x4a21cfc39f041a) (w 0x127425c4673889a 0x198427e46bd87a2 0x149429587850f02 0x1e543ae85bd0a22))) (q (q (w 0x176a27ec795164a 0x17b43a346618912 0x1d9627e87750e8f 0x123458b85ad0831) (w 0x5e43b4473b8e76 0x1d963b2877d12e6 0x1dd43b289950e31 0xc9439d476589fa)) (q (w 0x2ac05a82b70a8e 0x9f413c8a3509be 0x1b2436086130d6a 0x14943c0878513d2) (w 0x5fc0c181810a56 0x1dd40be8761030a 0x60e3b2851109fa 0x1cee38c8b2516bd)))) (q (q (q (w 0x1d7427e87750306 0x13f624685da8307 0x27c43b2c3b50991 0x1e262e386748edb) (w 0x1d720c1c1830f29 0x14444c548c3922e 0x1de2464c1830ef2 0x1df247bc1831316)) (q (w 0x104c595848d0582 0x1b0435a84df064a 0x1e043c2856309f6 0x232447b852b0a4a) (w 0x6140bf81810eba 0x10ec1f888c30f22 0x5fe39d81830ef2 0x1dd4288852b1419))) (q (q (w 0x2cd43be418182fe 0x1de42e0843f0886 0x1ae43ae81810306 0x6044b941858c92) (w 0x6143b486490d72 0x25b43b041818eba 0x6040bf877502fa 0x60c542877882fb)) (q (w 0x5f60be8719164a 0x243a0bfc071025d 0xd419e418180ba 0x61624282aa8307) (w 0xaae1f884391429 0x2682160c2d711c5 0x5f43ca4719934a 0xad615a872482fb))))))))) (q (q (q (q (q (q (q (q (w 0x2c8218dc31b099d 0x2c0c15a44cf87e2 0xf4e06d83d28e4b 0xe42160c5f30581) (w 0x148c37343918726 0x1b8e23e86e28dcf 0x2ada39dc5131459 0x14dc2a7475d801e)) (q (w 0x1d8611d8b528a9f 0xeb23b4c5f50ffd 0x148c30643ad894e 0xc4e13483128c1b) (w 0x2a6a3bac3f514b9 0xf2c1d647798936 0x1df60cb8a3c875b 0x1e06232846906dd))) (q (q (w 0x38416e89c711ad 0x2d842034785891a 0x1e561cf81528f23 0x64c13e47ff8bbe) (w 0x16f4296879c9187 0x1a1c4f448c98bd6 0xe6e1cd85de91c7 0xd06327886f0681)) (q (w 0x252420388b90f01 0x2c6c26f48f782fa 0x1144261490f84fa 0x251606b86e488a3) (w 0x18524b6c52b03ad 0x24a427d49f181f6 0x84e10a82131253 0x133410ac34909f1)))) (q (q (q (w 0x1ac0dd81da941b 0x28b61a484249423 0x168c194854909b5 0x17fc30d80c2946b) (w 0x35c55540c382fa 0x41406381288c37 0x36c0cd8b1494bb 0x112427288169557)) (q (w 0x8ec06d828704d2 0x11240db8816956f 0x2c0e06d828704d2 0xc1c08a822f13b9) (w 0x2adc0e8852f024a 0x10f4555823b1606 0x16cc46f8b090892 0xb44146828704d2))) (q (q (w 0x216c0fa411581b6 0xa1c1338a69022a 0x36c168828d032e 0x8742f981158892) (w 0x241208ac2d1022a 0x222407f84a905ea 0x16d452d49dd90de 0xb4406d8b09050e)) (q (w 0x130a08ac1151556 0x40406147658eca 0x161a52dc0fb01fa 0x2caa108c2110436) (w 0x7dc2a74aab8872 0xc0a2a7c5830b0e 0x29b6174825b14da 0x231a4d1c9a30bcd))))) (q (q (q (q (w 0x137c26e838d0a96 0x128c2f0438d82fa 0x129c46344dd8b8e 0x175a55bc17d0946) (w 0x1062581c70b0aba 0x17ac2dd4b0b8b62 0x27060be89c08b77 0x122ffc17d0bfd)) (q (w 0x5f443b400582fa 0x182e0be860a90ef 0x1822302c17d0c09 0x5f431d460982fa) (w 0x18f60be863c8c77 0x180a31bc17d0c6d 0x5f40f3460382fa 0x28fe0be8a3e83cf))) (q (q (w 0x2b2463c17d118d 0x5f451040ad82fa 0xeae0be83aa9443 0x22e212ec17d04b9) (w 0x33433b417d82fa 0x1ce421e88349173 0x10ec224872a962b 0x31440b4b15962a)) (q (w 0x1cc403987109637 0x206422187289643 0x1cdc2248824964b 0x3140688816966b) (w 0x182431881b296a7 0x2da622d84b096c3 0x10c30486310361 0x2c54592409b8136)))) (q (q (q (w 0x2c96439829e8363 0x13440de851f0a11 0x2dd603981d496df 0x173414f81b503e9) (w 0x144c0f14b798b5e 0x179a0f1c4cd0ac6 0xf444d14b7b894e 0x2dfe1e8858696fb)) (q (w 0x4b25c0c52b0b81 0x2bcc375881700d6 0x2b862668ae09707 0x5c00680130d55) (w 0x182c1b74b85907a 0x123c23f8a3a970f 0xf241a283649477 0xfe408684308793))) (q (q (w 0xe661cc839a9713 0xe6e0ee802903ad 0x1cda5c5c5af0bad 0x2d43a546e98dd2) (w 0x82c0a94b8d8176 0x6244b0420d841a 0xb625c7c50d12c3 0xd5428542d98216)) (q (w 0x12544b24b91837e 0xaf458644958932 0x2c361938b868933 0x2e4e12d80fb0525) (w 0x21bc25480f50845 0x15142ec4b958d0a 0x60c2764b978a7e 0x14fc1bb84eb1733)))))) (q (q (q (q (q (w 0x1344c64b9b8a86 0x2e7e32c8882973b 0x4ba5d0c21b0365 0x1de25d1c12d013e) (w 0x4045c34ba587ce 0x188c08e4ba781fa 0x296652c84fe9753 0xa725d5c5a50429)) (q (w 0x4ba567c29b159e 0x3ec2134bad81b2 0xa8c1a18982975f 0x13b40d284ea9307) (w 0x2ec60688124834b 0x4b202ac0551391 0x11b44b249c98216 0x30e30280c308ce))) (q (q (w 0x2bc2555c3f11555 0x10c25d9c48307e2 0x17b42de443191f6 0x2224433885e91f7) (w 0x226c1814bb590de 0x257c2bf8a0c9137 0x208c1f38948976f 0x1641384bb98906)) (q (w 0x211c438895e9777 0x2e6c1e8834910be 0x4ec427882307ce 0x17ac42b85430a82) (w 0x20f448d88310936 0x15064ca85bd0bda 0x15042a1c1790e69 0x17b441e89730fe6)))) (q (q (q (w 0x6ac49b45418b7a 0x2d7c22584909737 0x1d5a1bbc38106ee 0x16fc1bb873502de) (w 0xf9c5ca89148703 0x111421f88231062 0x1d5c2318381107a 0xb5c2df83770e6a)) (q (w 0x151429f85d7172e 0x14ac3d743778bde 0xdde2a08377108e 0x1aa435e8bb91079) (w 0x283436086c71152 0x20f21c0c56308c6 0x20c44ce8a850a86 0x14fc2a285d70702))) (q (q (w 0x213c1bb87f30a22 0x215c29588470a4a 0x240a1c0c5410a5a 0x259c1b2453f8176) (w 0x5ac3f9454189b6 0xe042f6883d06ee 0x3b455143778f5e 0x152c2a488c68703)) (q (w 0x151643e87028a87 0x85234ac6951341 0x1a5437b85a30d86 0x1a561a485631342) (w 0x2eba354c32b080d 0xcac48147038936 0xb9452647358176 0xe942b485868eaf))))) (q (q (q (q (w 0x3c407c860a8f5f 0x208e02b898c8fe7 0xd921c3c3870b11 0x18ea1d2c3a50752) (w 0x21d2172c2eb05ca 0x19643c743a9939a 0x20c631681b28f1f 0x20f62fa84891621)) (q (w 0x54a423c0df1321 0x167427d484f805e 0x21f62b189a110af 0xcf24d0c0711761) (w 0x63c0ea49cd8056 0xcac5034aa38356 0xdde1bb885a972b 0x216e1988a410805))) (q (q (w 0x11c631c869f08e1 0x178231cc2d10ff9 0x215234fc5dd0b8a 0xba42f147fd8b06) (w 0x10941ae811c9483 0x19da1aec3e7080e 0x79c32e4b978346 0x64414041e7857e)) (q (w 0x34c47742bf8576 0xcb41a28b868cbb 0xb442fa8310975f 0x21f450188da9763) (w 0x27ee1bb89fa9407 0xc2a5dcc1c30a15 0x7d2498c5db1262 0xa7c17b82f90312)))) (q (q (q (w 0x2e1a5dec377053a 0x2f605e846708da 0x2782519c5c91465 0xddc3ec88490f06) (w 0x1c7c365872093c3 0x1d0c16b87cc977f 0x20ec24487549783 0xc9c1a58bae9787)) (q (w 0x11c41c78386864f 0x1b821c3c7af08aa 0x62414d427584ea 0x16ac27544558316) (w 0x1ebe05880bc8dc3 0x7d2131c0fd04c5 0xddc36d41f586ee 0xb361bb82cc8db7))) (q (q (w 0xb12164c3770591 0xddc50b42c586ee 0x24661bb8918942f 0x204a006c3770019) (w 0xddc3f2481386ee 0x8061bb82008fcb 0x4a125c3770495 0xddc00b401386ee)) (q (w 0x9361bb824c802f 0x1da254bc377152d 0xddc56e476986ee 0x162e1bb858a95bb) (w 0x2042306c3770c19 0xddc5c7481186ee 0x25861bb8960971f 0x204a1bbc37716f1))))))) (q (q (q (q (q (q (w 0x2ebe1688b7994d2 0x3400b80130d41 0x276099809c978b 0x13b2099c8991459) (w 0x155629481990aaa 0x22660c581870511 0x2f1e00680170ced 0x80416185cd16e1)) (q (w 0x87411d899f0b16 0x162a161c2d11762 0x2dc6188830b05ee 0xb1c50b858b0ff5) (w 0x10c4024bb196e2 0xde03c8036900b 0x2f2611a854b0b11 0x1f025aac51f16a9))) (q (q (w 0x10925e5c72d0176 0x133426f44258696 0x1c5c05f871e979b 0x2ec397494b9296) (w 0x1f42af4bcf8f86 0x1f60a985dd00f6 0x2832212c1010849 0x6745aa4bd18d0e)) (q (w 0x6244a3829e97a7 0x234e08388d2928f 0x2f5611f824903e9 0x256a5ebc8090fdd) (w 0x65c5de4bd9833a 0x2f7616b8b7097b7 0xa342d7819d00f9 0x1e6203ec2dd050e)))) (q (q (q (w 0x2f7e3cd873f0cba 0x1c7a4cbc9970e41 0x3743514be181ea 0x2725f1c7170196) (w 0x64413c409d84be 0x1240ea42798576 0x2f9e1368b6297cb 0x7d25e3c013178d)) (q (w 0xccc5c34be985ee 0x1ac226812c97d7 0x2dc45028a1697db 0x2fbe1328b6296e3) (w 0x2fc65b185b30ddd 0x1c8a5f9c2170365 0x16bc45d4bbf977e 0xa1c03e81970106))) (q (q (w 0x1f6431828d02a6 0x28f2041c5f50585 0x271c45942c3830e 0x17d45ee486385a2) (w 0xbe617c8be89177 0x2c325f4ca690105 0x18cc0d94b0d865a 0x2bc05c860a8367)) (q (w 0x182e2b585e2815f 0x18ce48c822303a9 0x1ad445484cd10b5 0x20244df8b6e97eb) (w 0x28e651c830297ef 0x1e1a4e1c9c30841 0x270a5fcc18b16c6 0x148c5f849c38692))))) (q (q (q (q (w 0x1c6c45d872297e3 0x2fee13980bb1296 0x2a4c29485510dc1 0x2f5e5eb89b48dc3) (w 0x179a384c1690e11 0x21325d0c92b1742 0x14e40d581bd09f6 0x247c3b14bfd8a76)) (q (w 0x22944f44bff830e 0x16042854c01945a 0x1ce2601c5250b03 0x1f42602c75b016e) (w 0x142a603c44b15e6 0x2ac4774c09937a 0x2d965b286ea9817 0xcac4e1805d0249))) (q (q (w 0xf9c5b28bef10a6 0x3014606c13d1096 0x303e05584a91816 0x16dc1fe837514e9) (w 0x17b42de852506b2 0x9941ff85c5122e 0x1bec09e841d121a 0x27fc0768865125a)) (q (w 0x6253ac2ff0156 0x41c08186ab02e6 0x1d3c05b872c9823 0x302c53a8c1102d6) (w 0x303c48f89ff0336 0x29d625482ff0156 0x1f0c21088a50e75 0x149429587c50ede)))) (q (q (q (w 0x245c2f687c90b7a 0x29d43e584a907ce 0x302c0b587c09817 0x2941904a7594ea) (w 0x1b92605c3590b6e 0x2ef44ff46e58d96 0x1b92101c2650406 0x1d12372c91f0336)) (q (w 0x1b945df80b705a2 0x99414388ef0406 0x2c7a372c0ab051e 0x1441cd49ff980e) (w 0xb1404b83b90b72 0x1c1c1278079011e 0x1f440388af302d2 0xb143bc896280a3))) (q (q (w 0xa7412287c505c6 0x1abc1368bbd16c6 0x1f04028812500e2 0x1461f3865f13fe) (w 0x2ab2122c5fb17b9 0x144122829d889e 0x1edc055841d07fe 0x112c0bf87d080a3)) (q (w 0x57c3e0417f963e 0x1443a0894b02fe 0x2ac5ff86e50f96 0xe2c238405194ea) (w 0xb160b1873882ff 0x30321dcc8ef01a6 0x5b439c46e58952 0x1b963ad86e50e0f)))))) (q (q (q (q (q (w 0x2b82319c2830c65 0x2f644ad884b031e 0x1ac46981bb0c66 0x31c5f7881710a6) (w 0x1e5c1f38b6501ae 0xee43ad86e50e0e 0x65c14243b980a2 0x1b964d680e68c67)) (q (w 0x2f940894707813e 0xb240da829b0446 0x15a41c647d184ca 0x179c2ce85c70ad6) (w 0x1ad437d890d1466 0x1cdc4328693125a 0xad439789170952 0x258e2f6844e871b))) (q (q (w 0xe3617181630719 0x2f640c78113141e 0x23bc06582dd12b6 0xee432e841d01da) (w 0x1eec191895c93ff 0x80c06580dd05f6 0x27e414f81890376 0xbfc13289ff10c2)) (q (w 0x32c14187d08f77 0x640af86aa8507 0x66c08181071522 0x3b41c647d1923e) (w 0x1f4448f818f027a 0x302a1c6c3b90f76 0xa6c0da81bd116e 0xa1c0cd838d141e)))) (q (q (q (w 0xe36132813d123e 0x16fc0b985ed1709 0x641bf837306f2 0x27c08380d7023e) (w 0xffc1c6809f0dca 0xe363dd83b9083a 0x7cc22ac2fb08a9 0xe3617f838d03de)) (q (w 0xde40b98a911709 0x31c00c837f06e6 0x17dc36e46e581ae 0x22de58684068fa3) (w 0xd6405089fb0b6d 0x256c5ec80e7032e 0x80c372891912d2 0x27e414f81890376))) (q (q (w 0x9941ff838d17de 0x26b21c6c7bb0772 0x41c07343b981ae 0xa1a372c09f000e) (w 0x22a435447bb9232 0x27ee4328693135b 0x26d24ffc19705f1 0x12a443286931152)) (q (w 0x2d9607683e714eb 0x2d9417c8a0f0225 0x256c5ec8197083a 0x32c069841d0506) (w 0x29ae535876a8507 0x6ec4ad89ff0cfd 0x21844fc829f0592 0x32c06e8a6b0506))))) (q (q (q (q (w 0x994028814511de 0xee440b4283871a 0x10741ff809f0dca 0x256a1dcc7f70d96) (w 0xee44ffc2d117b6 0x29d21dcc2650fee 0x29ae07683e7027a 0x251404f86e50225)) (q (w 0x251620e83ff14d6 0x25a4073811f1559 0x2514365809f05a2 0x7d2073c3b907fe) (w 0x65c1ac80a112ba 0x25a44ad8bd90cfe 0x21845f787bb1232 0xa7c0dd818913f2))) (q (q (w 0xa0c07389ff04ca 0x39e0288265071a 0x1f043e282ed0ef1 0x10740838c071806) (w 0x14ac60087c2823f 0x115c0b584708507 0x179c2f2838b0ad2 0x24b445486fb080e)) (q (w 0x12a44d988650d26 0x245c3e487b907ce 0x39c02882e30f96 0xee6076838d828a) (w 0x1f2408f81630e3d 0xee414d85b3122e 0x47e07387cb07ce 0x24b436286fb10f9)))) (q (q (q (w 0x1f0424d88650d2e 0x16f448b85ed0f92 0xf9c3e580ed0506 0x47c0d581bd0f8a) (w 0x17b4330411f81ce 0x47c1c682a08507 0xee65ce81dc871b 0x26fc1de81f50492)) (q (w 0x149443986ef045e 0xa7c13585b30542 0x115e45488b68493 0x2e943e08a9117c1) (w 0xe3417189170f92 0x1d8c20e82490f8a 0x47c15080e70f96 0x1f0c47189ba823f))) (q (q (w 0x17b44aa87c0871b 0x14ac36385bd125a 0x6ac3b7838d09fe 0x1f2c48b87730f8a) (w 0x39c08f8051037a 0xe36343873a823f 0x1f143b787c31376 0x16f43e485250a56)) (q (w 0x5cc3e085ed0fa2 0x1f2c028811f0e82 0x17bc5ee411f81ce 0x101a27fc7b70ec6) (w 0x14ac3e1895117a2 0x17bc48b85bd0ee6 0x19863e583e70f8a 0x17ec3e0849b1551)))))))) (q (q (q (q (q (q (q (w 0x6f412485bd01da 0x1f2c20e86610a4a 0x13fc3a087b70ec6 0x14407387cb023e) (w 0x39e29285bc80a3 0x142208fc19912f5 0x1f3c20344ff8aea 0xf641ee864c8cc3)) (q (w 0x1dbe12787148d0f 0x214c3488aa31801 0x1b9e11f83e70dce 0x15d45c78a9f0b35) (w 0x63c0e8869110a6 0x205c13480c70512 0x8fc373807100d6 0x1e5c20e89190596))) (q (q (w 0x8fc2bb859883a3 0x205a11fc9190baa 0x2bec432459980d6 0x17c40e846e78936) (w 0x1dce173888e83a3 0x4ce1f381331291 0x1f23dcc7730fc1 0x20c42047bb81a6)) (q (w 0x8723e7c7f70f2e 0x1eea10ec2d10be6 0x6cc3c047bb85a2 0x236c2b4856b052e) (w 0x1ce20d9c5e712fe 0x1d6c3dd887d82ca 0x1eee10e846308d6 0x1ac02780950e29)))) (q (q (q (w 0x287c1e383d50b16 0xa1c33984b904ce 0x26cc43780ab0d4a 0x1e5c20e83ff10ca) (w 0x2174168849b096a 0x1fdc3dd887d043a 0x1ee407f804f8f9e 0xd7210ec0510fc2)) (q (w 0x195c4548621125a 0xc6c41843d58ca2 0x154429484ec8637 0x1eee16e89da8f73) (w 0x15ec4f5897b03e9 0x76c0ef82211232 0x1f3e2968b3a8af7 0x1eba418c9dd0d09))) (q (q (w 0x2524203842516f6 0x1b14454892d0df2 0x158c39d86c10d8e 0x16f23d7c2e90692) (w 0x8452d488f9126 0x21bc20384df145a 0x19ac33488a90d6a 0xf9c266834906ca)) (q (w 0x7d41338a868043 0xb2414648b78592 0x5cc3e642c981a6 0x1eba471c7430fae) (w 0x20e43f5883f0656 0x1fba3d7c3e70e9e 0x2b624a2c75302e6 0x137c26d83c90e76))))) (q (q (q (q (w 0x2fd433786c5144e 0x1a4c34b88a90d6a 0x2514266834910be 0x1ebc24d83e70656) (w 0x14943d7c00311c6 0xa3416887bb0a5a 0x1ac60149519522 0x25bc3d781b903b6)) (q (w 0x24641688a9112a2 0x107444c828d13de 0xe3420348998f76 0x1f6c4a987df0692) (w 0x162c188438d87ce 0x17bc534828504ce 0x117c283495185a2 0x6fc18f83790646))) (q (q (w 0x48c47981df03b6 0x25443d785250b82 0x35c06387bb122e 0x25164a288388f5f) (w 0x1ebe44c8a910f5d 0x20dc4a881730fd9 0x1ebc3dd87511522 0x137c4b3895e8f5f)) (q (w 0x139244cc4cd0692 0x14246018951844a 0x22dc54381b90b66 0x17bc471895d85ba) (w 0x22643ed85250b7a 0x254c3eb87df07a2 0x226648b8a91083a 0x238e4e788e913bd)))) (q (q (q (w 0x77411e817b0e21 0x6dc0358ab90b72 0x2a1c13486a111c6 0x1fbc4a282dd116e) (w 0x65c0c383e71072 0x30a2dcc32b0336 0xd9c4a483a5003a 0x21bc338868d127e)) (q (w 0x3f408086b30d76 0xd24570869109be 0x7619583e7099a 0x16e416885ef11c5) (w 0xc1f3832b003a 0x63c08b821d00a2 0x16e653d84de8187 0x65c44c8a910185))) (q (q (w 0x8743d78187031e 0x61c4ae40c380a2 0x2f2338c525032e 0x1acc43783ad084a) (w 0x132c04c88eb09be 0xf9c20e8c030d56 0x5c438740998656 0x26403581dd047a)) (q (w 0x158428440998a4a 0x132c44481718bc6 0x25242dc86850b3a 0xb2c48c89610132) (w 0x65c0c7818707ce 0x245c41f832b0336 0xba420e86710e9e 0x14942de85ef0fd6)))))) (q (q (q (q (q (w 0x254443940999522 0x9a40fa89610d56 0x61c04c828704ce 0x1494548819b032e) (w 0x16e645589488133 0x1aee3ac81730fe9 0x1ad41d586d51791 0x19a453f48b78d66)) (q (w 0x152c26583ab0a16 0xba445b84e309be 0x11ac23484650c72 0xf4424d832b07ce) (w 0x138e45586bc8757 0xf9c35d83ab1292 0x65c0c782cb12c2 0x15e41dc850a8757))) (q (q (w 0x4ec0fa8961044a 0xeac14385b304ce 0x245c0cb81870132 0x19c429285bd0bde) (w 0xc44c80c3083a 0x1ebc0cb818f030e 0x1af204cc051043a 0x1d4c41c885108d6)) (q (w 0xba40df81708187 0x295a0b8c7eb0d56 0x17bc0b8813b0936 0x1a9c06185250b7a) (w 0x132c34288a91112 0x2b8447584070b3a 0x226448b83e70656 0x2ac06980c71522)))) (q (q (q (w 0x65c0c781870132 0x14410e87af0336 0x210c17a87788133 0x2a4441b841d0ce2) (w 0x244a061c9171092 0x1d420b8c6bd113a 0x2a4441b815f0186 0x1ebc04c87d907ce)) (q (w 0x13b204cc21d00a2 0x30e14689ef0ba2 0xeae0ce88f30af5 0x1c40358323168d) (w 0x14ac0ce83130756 0x26610e83ff0132 0x1afc576873b0e6d 0xd24203868510de))) (q (q (w 0x27b22bdc3e70656 0x18e634580630cde 0x2832338c1ab03b5 0x184443a47af914a) (w 0x2ea434d4611945a 0x265c16e88e29133 0x19bc5db489d8156 0x101c342868b0d7e)) (q (w 0x245c3ef889d0d6e 0x39c3ed84cd0692 0x227619583e70bda 0x1f6a2ddc52d0b75) (w 0x46c1c648a596b6 0x16ec45284f11386 0x227422787d70936 0xf9c20e83ff0e42))))) (q (q (q (q (w 0xb743a9411b8656 0xe3605580b711c6 0x1cc41c68831080d 0x17b4073832b07ce) (w 0x10945bd80bc871b 0x22a449686f91292 0x1cec36086c70d8a 0xd241f382e90ac6)) (q (w 0x1c5c48b87370162 0x238c16882dd0e46 0x17b419583e70156 0x1532058c003071a) (w 0xe242bf86090d9a 0xd9c1b280fd003e 0x19bc2128a2d141a 0x1a2c0fd886f0d7e))) (q (q (w 0x2c420386b70d0a 0x133419583e7003a 0x87404c838d0692 0xa2200ec0510006) (w 0x136c05585471716 0x118c45486b5080e 0x1a440998693031e 0xd2400e80fb15da)) (q (w 0xf9c2f6838d099a 0x761958099043a 0x11a405c834b0159 0x289c20383650792) (w 0x1a5c454866f1292 0x126c1e888650d26 0x20e4398885101f6 0x8200fc32b07ce)))) (q (q (q (w 0x15ec0b883d1028e 0xcac1f3872d0e6e 0x1e0441f40218692 0x283405783a70afe) (w 0x1b1420384db06ca 0x6bc45486b50cde 0x4cc60086930d2e 0xd2401080fb15da)) (q (w 0x16ec5ad801f099a 0xcac08d801d089e 0xc1f3841d07fe 0x7604c821d00a2) (w 0x1d4445f82dd138d 0x1fb200fc0ab016e 0x22fc582875102da 0x153c1b1811c8043))) (q (q (w 0x158c34a84dd094e 0x842e289171092 0x1a5c36c869b0c46 0x210c516892d0df6) (w 0xe2c07d85ed01ce 0x22a44f8840708c6 0x39c4218a2d0d26 0x7c1f380fb0bda)) (q (w 0x1a542ce8ada803f 0x210c24d85630692 0x20dc2dd8b5b1092 0x1cbc07d801f089e) (w 0x10741ff801d0fb2 0x26410e80510006 0x13b401981e4803b 0x258c2de401f89de))))))) (q (q (q (q (q (q (w 0xffc00e852b0b82 0x7604c821d083a 0x861a781af06ad 0xa34133819703e9) (w 0x6b427d4099850e 0x238460140ad8ace 0x2c60c78670815f 0x2e61f386911802)) (q (w 0x7402883e10f69 0xeb433483c8803b 0x2f6521840280a3 0x24b436286fb0bd1) (w 0x129c2b684210d2e 0x112c2df411b869a 0x1f3a099c6dd107e 0xf5c11f41478896))) (q (q (w 0x796128885c82e3 0x22a44ef82db03a1 0xf9c25488650d26 0x1c4035832283a3) (w 0xc4c29483ab0f72 0x147c00f41fb833a 0x2c244f5801e843b 0x1b145d58292847f)) (q (w 0x28b434d86970cb2 0x1a4c45487908627 0xcac1f38a2d0d22 0x9dc26f4357899a) (w 0x22a435a8675080e 0xef45ea83b884ef 0x2d8c5f8826b10e6 0x64c4734363837a)))) (q (q (q (w 0x9741758a38871b 0x184c14082bf0326 0x240c33286f50d1e 0x2ac35b425d880e) (w 0xafe02f811c8503 0x922175c5610a19 0x9d434243a7837a 0xdba13ac40711d6)) (q (w 0x40c33d44dd8fe6 0x112c5798b1f1572 0x2ac05f8bcf0ea2 0x274440b44fb84e6) (w 0x49432f8071039e 0x1884346835c8a9b 0xd76322864b10de 0x6f4601457b90da))) (q (q (w 0x15c33ac4d10ce3 0x2ec07d857a8d23 0xb8c2ce86108af7 0x6ac36282a1042a) (w 0xf9c51689b70d2e 0x27a442942158ac6 0x217a308c1ab037a 0x26f418f46c78f5e)) (q (w 0x1b761f389d48d9b 0x12541e4887110c9 0x3040be86050f02 0x217a059c4690166) (w 0xf261f3832b1142 0x76c0e4c2210391 0xb9c587479183be 0x2a023e7c49d0f5f))))) (q (q (q (q (w 0x2c445e47f38a3e 0xf541ae851f052a 0x2c612d80bb1096 0x196a1aec26d102d) (w 0x1a541a4885f0b3a 0x20c62b1849b0cb7 0x24b436286fb1405 0xc1433148718d2e)) (q (w 0x2afc3ad43058b16 0x1a3c0aa8b9e913b 0x2ec1f384051366 0x24bc376415581ea) (w 0x158c50646ed911a 0x229607688649143 0x22ae296852510a1 0x1d4a24ac62f0929))) (q (q (w 0x9160738787048a 0x22de0c3818903ad 0x170a45fcbdd0ea1 0x1e0c45f48e18a56) (w 0xd345c348bf8fb2 0x216c238434d869e 0x179c2ce85c70ad2 0x1ad437d8949121a)) (q (w 0x2194349892d1152 0x153407684a905da 0x741f380ab017e 0x16cc287434f902a) (w 0x3b41a1856116c6 0xbb443284210bce 0x1a1443788890952 0x14bc0de834f080e)))) (q (q (q (w 0x1fdc19584d507ce 0x21042f8885d0bea 0x11c64d288da869f 0x1674486454d9142) (w 0x63c35a86fb09be 0x21945408693125a 0x12a419580ed0242 0x26841ae8b6290b7)) (q (w 0x40c42d8b8286bb 0x2fc3ad865f06ba 0xd0c17548a18156 0x222421085e705d7) (w 0x2284203868510de 0xbb42a68853037a 0x1fdc42e834f0952 0xf9c42085f50be2))) (q (q (w 0x270a1a7c32b003a 0xcac1f383c90302 0x168413c41818936 0x184c13b86fb147e) (w 0x24b42b7856d0fee 0x11a4232869b0d26 0x1b7442f86c70be6 0xf9c429852f099a)) (q (w 0xcac26a8815003a 0x1b1e081835c8a9b 0x11342a68b83001e 0x1d6c1ff841d096a) (w 0x15361a7849d02be 0x60402e80ed0171 0x126c19583e71386 0x17cc0b587f68173)))))) (q (q (q (q (q (w 0x13943638b828303 0x6f40c085fd060a 0x57c3ad80b910a6 0x107425a844d0f2e) (w 0x1ce41a7854d07fe 0x60649089328173 0x2e41a7c3e10fc1 0xd2443884208173)) (q (w 0x2fdc11782a089cb 0x139442981bd16de 0x236c429454d90ba 0x67c49687f30df6) (w 0x3b4375886500e2 0x217425482ed0a9a 0xf9c2fa85f10fee 0x1b1e0b588408bfb))) (q (q (w 0x17cc2a681031705 0x57c3ad86c70fee 0x113442083e70936 0xffc20e87390bfa) (w 0x22243168ba08bfb 0xcb432280050c9e 0xba412d88e704fa 0x212c2fe834e8dbb)) (q (w 0x268458d40b98172 0x57c3ad45fd8ce6 0x22863e787e090e3 0x9ec13e82bb0329) (w 0xc9e232832691d7 0x1bd2198c33117d5 0xccc1c647898f12 0x162636c8588871b)))) (q (q (q (w 0x2e82379c6f310c9 0x22244aa85e709ee 0x1449b862d10de 0x1a3c34281930cb2) (w 0xba41f3840711ce 0x1637380fd0202 0x1fdc2fa849b1081 0x168413a825c89ef)) (q (w 0x97612f83310b4a 0xd9c1e7806109b9 0x101c345866f06ca 0x18607883e7161a) (w 0x17d412fc1630fed 0x2e40b280b91082 0x11e4242864c8173 0xcc607f87e084eb))) (q (q (w 0x1741ae89c310a5 0x17142ce80bc86cf 0xf9c19580b9121a 0xe6c2c6850c89bb) (w 0x148c30686eb085a 0x1372216c79706ba 0x24b445486b50df6 0x137625488650d26)) (q (w 0x1ffa2d2c3e713f5 0x242424482d704a2 0x1aa405580bf0eb6 0x1fdc43286931152) (w 0x2e400e83e709ba 0x137642084a909aa 0xd9e32f83670249 0x2ac25483e70662))))) (q (q (q (q (w 0x3b419580bf0eb6 0x18b600e873909ba 0xb8c5b185b31435 0xd0c1a482a110a6) (w 0x1afc44484210c22 0xcac203868510de 0xcc4076861187ce 0xcc631684dd0952)) (q (w 0x19cc081844d1705 0x2ac25a841d07fe 0x137600e80bf0eb6 0x2cc1b5803f06c9) (w 0x228426e85a4807f 0x5a438a40b3803a 0x1d6c484824f09bb 0x219434988a91276))) (q (q (w 0x2cc3fb85a587ce 0x12a439c80b9003a 0x2fb440b40b38662 0xffc33989a1018a) (w 0x5cc3ad84b5083a 0x2dc43f0462d81da 0x18b43fb80ff0f2e 0x2e419880b301da)) (q (w 0xd2437640b38e72 0x2a3c2d587b88663 0xbb42b185e88c5b 0x12241a4862d10ba) (w 0x214c42080bf0eb6 0x236a339c7e10fe6 0x18b442e86e785da 0x24b437d89b308c6)))) (q (q (q (w 0x1b1437d867310ca 0x214c4328697125a 0x1bac038819f0fe6 0x19ce39c87e11082) (w 0x1b84429821510b9 0xd9c32f832506ba 0x2ac05f875b0912 0x2dba10ac7e107ce)) (q (w 0x1b9c42985e70ac2 0x118c19286e110ba 0x1bec10a89b3080e 0x2194349892d1152) (w 0x19cc3f083e705da 0xdda10ac7391082 0x1544546862d0332 0x21bc42f885286bb))) (q (q (w 0x10142ca86850ae6 0x1d6c32680bf07ae 0x118c2448479090a 0x1534294855106ba) (w 0x854076879707ce 0x12a43d788410fc2 0x2cc42580b9003a 0xb5c11d8200842b)) (q (w 0xd342f443679212 0x8c5aa88530ac6 0x21740a4827f031e 0xe2c23383250dc2) (w 0x2fc04e89b3080e 0x20541f383670eb6 0x7412d80b31096 0x22a434d861305ea)))))))))) (q (q (q (w 0x1bec34b86c50d26 0x1f8407f8865125a 0x1fdc3cb80b91762 0x2272011c2150952) (w 0x3fc01184630912 0x1fdc2548bb10fc2 0x1e5c00e8841042a 0x2ce0b580238172)) (q (w 0x169210ac7971761 0x8543f0849b01fe 0x7401180b30fee 0x2ce0b180238172) (w 0x2cc3fb80b90429 0x10741ff8450869b 0x118c2498841022e 0x11460ac875a8717))) (q (w 0x79a0aac38b02a9 0x52415281e783f2 0xa5443688bd042e 0x1bcc34d86590c26) (w 0x3ec0aa88651366 0x2e41a687e104b6 0x2cc00e80230176 0x42f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,137490195032269961346437697360122012409876),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,6235476935654773530676),(15,8560320698774942154901),(16,257522661221316971963724513287),(17,74959636293042663605313560),(18,62871669684270893469147278),(27,59243416400319521383055493),(31,29961965646352615361240853768541505356980319076373),(33,13208337187768711176199),(34,13134568226422474448964),(37,7969961814377993781383),(39,74960079298617863175667734),(40,4169432588351758262340),(42,118758464233607),(48,10323037394717444201683115529471369147576372854790),(62,72543666591046429775732884),(64,66498963782544987180384389),(65,1013416031178530978),(76,6936791018916199809172),(77,487301631484059928958990654722889727778820),(78,130869245478018421174206483),(84,66196437058138960729112723),(86,108203030288100962167349295),(87,616564265785070718620582330505),(88,337598492872013218135671239753800972705814),(89,74959636293042663605313601),(92,77682634256467102534393941),(94,59157542465594859727381856095409160260),(97,9482671414906488914068),(115,140754200354985),(119,1396149973036507155),(138,959372835650085017),(141,3837386685927465279550),(143,1044961022799356073),(153,9445854454965506801760),(157,9187550532977523703905),(158,1031424932129874068),(160,9445858986602882359442),(161,122608030015634),(163,1121528813467279513),(167,8117549263472565567628),(170,5192910905812038121131851819425817),(184,5192893613643994928375507268739234),(190,15089819494550180372486),(191,262472305979671133940831764508),(192,279805884528857123838264246280),(193,116561924366501),(194,1153045214162165948),(202,1315106069726666756),(210,71335183677961894102401192),(211,9445759907413227905192),(212,1026919682631049348),(216,1121515609998917656),(217,34896808360606323505534741430454048011914066444294),(226,819750800968704134),(227,1035923583082487942),(228,1035927981732978822),(232,2854832985567462696439116885927113957378129942),(241,4169428086951623770150),(242,1116998822339616880),(243,32038895677780574146437148),(250,102266259734690),(253,1085493416425758873),(256,9445723861023284641954),(257,100617461874836),(262,1067474069576982676),(264,13577312602188096593959),(265,886458763716739078921877053478),(266,1153057857002201257),(267,74959636293042664209309781),(268,1396146124410445839),(270,69823915709460669174939797),(271,128452426897000134244352014),(276,837769598330101906),(283,13577312605488242237457),(287,70126147101300738351243428),(290,633900564048289839928513970204),(292,616563962926232836933973983382),(293,869296994543485073),(294,1085473625552068770),(302,9683608123556587200722353470192595818596018585606),(303,16644571161),(305,1396163717401862163),(312,126457663250566),(314,136354543149262),(315,8458066893528130193255825274339381),(316,11363649248705133297709),(320,368938776541550601683381928004),(321,1126036811141316765),(328,1616826354777866278),(334,9187487472685860528280),(339,126035017979635242799349786),(341,123709488275604),(345,124258908332187),(346,548888),(351,1261021641035644935),(352,132504910045341),(353,106115154485411),(354,16644243521),(356,6678505071188846551193),(358,103915527094429),(364,8191327264458348617881),(367,2695479),(370,1819512527936544812),(373,1044962118283944007),(380,869299743725289634),(386,77680605177708426292412578),(393,272378244514514778272236494870),(395,70126147164367078200475797),(397,3763586205428398481414),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,2150175606465433851065698460647442),(408,3800421139085355573298),(413,125358554316997),(414,116561924366468),(415,125358017388676),(416,15237433991081509568534),(423,136351656370261),(427,36876037982436770821087254),(428,15436906723),(430,596756318240751955725606207638),(433,596757225156450573984237633686),(435,9445723863771526742173),(439,15053020595190753755202),(441,923326993851793540),(443,9261089778303346426006),(444,932334193106534532),(446,1153058409375506585),(447,986377388634980484),(448,1860069665540857938),(449,119860593524899),(451,61146779980866066734346384698002243612),(454,30528513261087326856183813),(456,1153040266158547149),(459,72543814246061062355009672),(460,140751247286460),(461,1044931881915957381),(462,887303695062114436),(463,131957302001805),(465,13208337187768711651407),(466,1477237858758156356),(467,75264155630643656852258966),(468,945894393044345653132953960510),(469,1044961019779424392),(470,227056735150159),(471,9445818439365111021737),(472,129661352860747545828704270),(475,131957436063918),(476,70125593671962976278880422),(477,981901280825409620),(484,3800484194429417725972),(489,815235655193903188),(490,11474266673745844420628),(496,5839167543),(509,9224371956933029240979),(510,981902380739747991),(520,69823657410009289765077124),(525,633900564196007928050386378900),(530,1540278906819895303),(534,2854832985567584494899117007232619887165907078),(536,8191327264456335212694),(552,16644276249),(554,864793395318866083),(555,69288159438561626722828486922081550342),(556,126035018123768025208995866),(559,131957436039345),(568,1616854395545960510),(569,25636462686),(573,9445746396066469306525),(586,89162190343223924555874370),(588,11363577191111095369757),(607,77380144799411771899838671),(615,1121518367436087446),(617,131957436039342),(622,16644178017),(625,1535789601850622039),(626,453131393266117320857893920850),(627,77380476876837741833658546),(635,1157561450052116544),(637,5050884559976009691785406655668245),(638,1153058957856047261),(639,8892375605650314879142),(640,1153058409375604889),(641,8560320698774472663204),(671,15384967400829514850329),(672,32644834507279763107266628),(673,2292182188181463838263381710028846),(674,115767265224433358701256726),(679,61146779990769587196180854342714753090),(682,1085493419445690537),(687,1080994217999302828),(690,1612350795918622799),(696,13503521126143398363182),(701,3210116307782828728345),(704,8560329705974331129990),(708,15680241428791619616816),(709,869296994543542434),(716,9150346253019401756804),(722,42540326380594949406314205540069580822),(724,1927607717301207090),(732,1589826199973699666),(733,136905372663977),(766,5030592243528567645566645780529286),(767,1751936540138848260),(768,2810165),(769,1769972931565568044),(770,1787965337157812228),(771,11364045576467592421401),(772,1823994134176776196),(773,1720442135448633391),(774,633898146602650137418580377757),(775,3579060210201176481821),(776,5030490718842643071174972145311764),(777,3547445),(778,3800443658184345960468),(779,3350793),(780,33853944744784538091667500),(781,972877035583185029),(784,3514649),(785,3547417),(786,3350811),(787,3547423),(789,3252517),(790,8892362091552495181988),(791,3252519),(793,846776247694762153),(794,14499618272979467206722),(795,1783483730447679532),(796,12581188422206975320081),(797,1819512527466643500),(798,1842030525603495980),(799,14942340130748496445506),(803,3416373),(806,136354073264332),(807,3383607),(809,3137847),(812,3547447),(813,34156213156240482691113042),(814,100617461932185),(815,824251650810216583),(816,25692699239097478362071048),(817,104466155495590),(819,3318109),(822,3023177),(823,3481929),(824,75264155684703895750516870),(826,75264155698214694632628358),(827,92368775725188),(828,972895731307806868),(829,1026900988382969956),(830,954843394345042004),(831,864771401797632064),(832,1080944183911415920),(833,963850593599782998),(835,1117016417277452433),(836,3449173),(838,3514709),(840,616563963479774787227524341911),(842,4501514517924541087831),(844,3449189),(846,819735405523927094),(847,14094375442785053294686),(848,1035908187637710950),(849,684627416702812184),(852,1531279404348096532),(853,1008886589873487968),(855,810728206269186100),(856,968374537145360519),(858,3416421),(859,267426484283635822124312592404),(860,3481957),(861,1080969474155085921),(862,1585329197751697495),(863,3383655),(865,3449191),(866,3481959),(867,16644833345),(869,106115154485396),(870,7342628397935618048132),(872,657604719426961424),(876,3481969),(877,1040435979809554582),(878,1137465965419734829310546706954667163362934790),(879,3023129),(880,9445818459158333653161),(881,1153054010456604885),(882,7822243731756700311687),(883,1720437186975481921),(884,1080947483116970008),(885,1116993323170717828),(887,8560329705973257527465),(888,3137905),(889,28412966877252667945926678),(897,12618009843414642122777),(899,7896161312440799387797),(900,105562780737600),(901,9445858997602831007948),(908,1616859344019447902),(914,186922681524277),(915,77380107919436072361828500),(922,15385039467769401614361),(925,1612350795918647366),(931,136904768757973),(932,8855301951524280041616),(939,210014103412795),(942,1035946675980648595),(944,9445777906967457898660),(946,1153045214430691535),(947,959359089875525766),(948,1013416031312691345),(950,9445746396616225054913),(951,1116998822339616784),(953,47834460594231),(954,1026939476591943827),(956,4169428084752130916414),(958,869295345544569001),(960,123314344747336099095494722),(962,140751784026269),(964,1724932539460239410),(965,13134550210374361849892),(967,1950106471769759797),(968,70126183859670450447646854),(970,72544293960510362747117716),(976,824258248953725061),(989,99516809453721),(999,3579060210200840953909),(1000,136905372737705),(1010,9445602263833748193425),(1020,16712081639),(1021,1153027619761291439),(1022,111230030337156604477898832),(1023,77380107919433321703252116),(1025,860283745827127432),(1026,886453928013460644046087569431),(1027,103366241173637),(1028,1040457421293019305),(1029,1026924081684324520),(1030,1396151622304178198),(1031,1085497267333898397),(1032,8707854090377985540253),(1033,9445759892569351061666),(1035,136349240836228),(1041,117661570228375),(1048,4169432591650964299858),(1054,129757473153181),(1059,8449599696438547423365),(1063,8117454704923425013893),(1067,13208422760010325221414),(1069,2587200899995608716651675048411758380154789953),(1071,1540287703718486098),(1072,104465887043734),(1073,1153042463839395988),(1074,1540282755446382614),(1075,210013029818430),(1076,279807698323500494243930701892),(1077,108313439240333),(1078,11363577188362450542617),(1079,3383639),(1080,16644276321),(1081,1071984270166614182),(1082,1720442135448969278),(1083,262468981064678267941168398340),(1084,1396183508611162134),(1085,1544786353395785750),(1086,16644243553),(1087,972894631594533017),(1088,1396149973036736534),(1089,1396163717401862197),(1090,1531274456680013844),(1091,15200626079025605509190),(1092,3383679),(1093,188022327369783),(1094,1540278907021344823),(1095,136904767701056),(1096,11363568183911840456729),(1097,141303955062848),(1098,13208364209916567396422),(1099,8302025742199402438809),(1100,1544748417559986184),(1101,1391648023146627120),(1103,3137889),(1105,15200626083974682902576),(1106,1540314091997552725),(1107,107606942200102011332231188),(1108,3416405),(1109,1121524411662205030),(1110,128105990357056),(1111,25692699239112873404039188),(1112,14094852763866106617878),(1113,1153058958325850293),(1114,1720442134173589559),(1115,127555161366691),(1116,7859069666459330330756),(1117,8301904128514037399709),(1118,11363577185613537116185),(1119,77379665039921522263113756),(1120,1153054011127726268),(1121,11363649242107861958661),(1122,8855126288044705611828),(1123,262470492037476332793191841836),(1124,136905372467264),(1125,103366241001619),(1126,117110606307475),(1127,990910129817165977),(1128,3449161),(1129,855784545856987271),(1130,13134550210372348305444),(1131,1153058958325751965),(1132,28412966863738020437475350),(1133,1720437186975481918),(1134,972894631594533012),(1135,103366375415956),(1136,1153058409174204585),(1137,5192762378698952973751538871320644),(1138,25692699239116721896177684),(1139,25692699239113973116993556),(1140,2924885),(1141,762659319474267695125717221380),(1142,8781695141206178586793),(1143,100617461932180),(1144,869295345141883030),(1145,127554691555464),(1146,140752253845613),(1147,462801633332184016474644802299873380966406),(1148,210013231210558),(1149,16712007905),(1150,123709756727450),(1151,9445746397715736690893),(1152,9445818464106941554864),(1153,15384967400829514850324),(1154,14094852755069543628822),(1155,968374536138596406),(1156,140750441808029),(1157,1396151622304153638),(1158,210014908899393),(1159,257522057164172478927826354196),(1160,972863841443577989),(1161,1540284404713799750),(1162,12544240884268098887705),(1163,16712081577),(1164,103915996954786),(1165,136904768675993),(1166,1387141674270367780),(1167,100617461989524),(1169,105563317608472),(1170,69823731201487537983512728),(1171,1044961022799618212),(1172,886458763938104537795170590758),(1173,1396149973036736550),(1174,3514711),(1176,14094465514777936887902),(1177,12101573076292473487368),(1178,100617461932165),(1179,1396151622304178214),(1180,124259512500402),(1181,12544222866021097578525),(1182,1026926273861558336),(1183,1540282755446382662),(1184,1153058409375523029),(1185,1400671166997774358),(1187,963870937517940888),(1188,1531279404817883218),(1189,810733705034899477),(1190,7674534665130284777605),(1191,1153027620096827559),(1194,1540284404713824326),(1195,968391031027835033),(1196,1531305793096949828),(1197,103366375415972),(1199,12101573074642400837702),(1200,1040433780048076967),(1201,9482747969505299431576),(1202,14610298737421724516418),(1204,103366375415941),(1205,105564391350297),(1206,9187509969790390550692),(1208,105563586043929),(1209,16712007873),(1210,1080969471202172953),(1211,8117414155483744444549),(1212,92368640614409),(1213,1044961022799356068),(1214,1531332180906229780),(1215,210013029646387),(1216,999919528296767638),(1217,846811137941312940441556729943),(1218,954868680629059609),(1219,141303955652672),(1220,8560320698775009263749),(1221,136904768676053),(1222,117661570228358),(1223,7674638263315883761806),(1224,8449599696438547349637),(1225,117659019255903),(1226,136904768659609),(1228,16711950549),(1229,7822122132367738052740),(1230,140754200305879),(1231,140749636509869),(1232,761194658957279365),(1233,34156213156235533949059120),(1234,3137895),(1235,136905372786913),(1236,12886466733),(1237,1121523316177813670),(1238,1878056575655624724),(1239,136904298913985),(1240,1117010917370028164),(1241,3468402264857574031380),(1242,102767107247278954608328724),(1244,7221379674952900441184299689615428),(1246,109413689344135),(1247,131957435981998),(1248,33551491928950896100589612),(1250,8781695141208258961583),(1252,972895729294188680),(1253,13171484235866900856880),(1254,116561924366473),(1257,9445818456959042117839),(1259,118757524684933),(1260,136904701681880),(1262,27716673591),(1263,102768140246985460593344580),(1264,77379665039931968429260854),(1265,1080994217999302821),(1266,1153058959735431356),(1267,1153027619626958996),(1268,1612345298226176038),(1269,124807187701924),(1272,31133234447846164322787348),(1273,105565935607982),(1274,1031423832416747653),(1275,131403921899695),(1276,100617462079638),(1278,13208364209916567396390),(1280,100616455241791),(1281,945894395627069972385255710814),(1282,1153027619761283222),(1283,1032498818955718821412696924228),(1284,1724930340168548374),(1285,136904298922177),(1286,13208364209916567396439),(1287,104465887043719),(1288,8560113501852780404871),(1289,118209782243481),(1290,1013428677710069908),(1291,106115557081250),(1292,136354945851492),(1294,1035927976699158551),(1296,14647012062339038109700),(1297,1657386792460812336),(1298,1116998822943662096),(1300,210014103674935),(1301,972894631594729629),(1302,1540287703248683030),(1303,981897982156210240),(1304,6494033123002691993736),(1305,25636356155),(1306,13134590744420476936269),(1307,170427993727001),(1309,995408777883877400),(1310,106115154485412),(1312,1720442135247331383),(1314,108312969494662),(1315,8523251546600273993878),(1316,972895727079120967),(1317,1603340298196131908),(1318,210014103388219),(1319,8892375605650314944687),(1320,981902380337037398),(1321,74961592143371466979074180),(1322,15237433991081979469849),(1324,7261652348774667755357265938145318),(1326,972895729159970963),(1327,1153054011127464123),(1328,2941239),(1329,14942340134597927993410),(1330,1121517267924459668),(1331,1878059875465732164),(1332,12617949347),(1334,2398346975800010866710),(1335,70126220951332925597876358),(1336,1589821251701473300),(1337,2793783),(1339,70126147164355531113824388),(1340,130307430326404),(1342,11437445226701466550279),(1344,8560329682331811217544),(1345,119859250946199),(1346,140754200223897),(1347,846776247694631065),(1348,16711950552),(1349,1013416031178473620),(1352,16711950489),(1353,1153058959735431388),(1354,534854176681308411147693768848),(1355,132504104657058),(1356,945894395922037728631644209222),(1357,4169428083102863474750),(1358,972895729294188692),(1360,15975623494759893843988),(1362,1540298698834763798),(1363,121510330433564),(1365,123709488275652),(1366,16711876801),(1367,1860038328989687830),(1368,16712081624),(1369,123160269275341),(1370,126458804101254),(1371,262472003526792244406432153644),(1372,118757524668551),(1373,106115557031964),(1374,8892375604550803300525),(1376,140754200436967),(1377,1062977070912282788),(1378,140754200436965),(1379,1121526065091354820),(1380,972895731307823254),(1381,959366237707739270),(1382,16712081637),(1383,8486358058452854882472),(1384,7010587004609248796804),(1385,1121527164602982497),(1386,140754200355045),(1387,136903627808961),(1389,272378244514564324466885181462),(1390,9445602263833949520017),(1391,14130714927699797540944),(1392,31435871794169839821815828),(1393,12101573076290526978065),(1394,1153051262080164028),(1395,32644834507279763442909204),(1396,1531279404817883156),(1397,13134590746619634556964),(1398,12617964804669589348377),(1399,1126026915805282482),(1400,990910679573217413),(1401,972870438781919365),(1402,16711950551),(1403,887312492832915590),(1404,66498779337639292866560134),(1405,12654903331561725681686),(1406,792726454291046533),(1407,14094852756718811070486),(1408,115465033783040500491018262),(1409,9445858997602294005933),(1411,1085491220154384529),(1412,1031427680908943508),(1413,1022438075987951764),(1414,262470492295739758674184388614),(1416,1153051261744455837),(1417,1153058958325850269),(1418,119311306506264),(1419,1126029663510429853),(1420,9445746397715736682641),(1422,972895731106570390),(1424,8486263457566811160592),(1425,1121520016569286804),(1426,8781695141205171814550),(1427,75263639126312641648279686),(1428,1121523865665151129),(1429,1013428677710069956),(1430,1153058409979633880),(1431,1153058409308528856),(1432,238047958835225),(1433,1153058409979617496),(1434,9187559531922454118424),(1435,999917878962176135),(1436,1121518367436087431),(1438,1121528813937500375),(1439,3800484196078684782614),(1440,136904768757975),(1441,1085495068914892964),(1442,70126147164364328817426564),(1444,1878139039900123186),(1445,118211795460249),(1446,15385134050509878386741),(1447,1950106471769759794),(1448,968373436022988947),(1449,1116979029519540358),(1450,1040457421158686884),(1451,549710667370013849059780083844),(1452,140753327849683),(1453,136904701575337),(1454,62129319837763),(1455,140754200207513),(1456,30830043577577798159613956),(1457,1040432131183288470),(1459,136904298913945),(1460,123160269398222),(1461,1013428127954018457),(1462,116010624778388),(1463,1071983720276615337),(1465,140754200338601),(1466,6494015113553259995281),(1467,17181909097),(1468,9445759892569820930216),(1470,34156213156237184156024880),(1471,13577312605488242499632),(1472,136904567357609),(1474,1008926177124515936),(1476,999917878961954963),(1478,954848886466486293),(1480,8560329705974398263431),(1481,11437373172956055117849),(1482,126037453485805520191979605),(1483,8449424029661579591814),(1484,71335183677961896250147013),(1485,1396207698068299829),(1489,118757524660360),(1491,2150158273491163044391432973639684),(1494,972894627769155717),(1495,1153046861885907112),(1496,1153027619761234082),(1497,1013428677844312197),(1498,1860043277261791294),(1500,8560329705973257527431),(1501,126457663250599),(1502,869295345343234198),(1504,851280389426561052),(1505,121503216304156),(1506,1035947774888738918),(1507,119860593524904),(1509,8264952076524132671509),(1510,13134550211474074664996),(1513,1040457421158785193),(1515,56496206213384737306448047274243653652),(1516,1031427681043259561),(1518,9445602261084029599901),(1519,756688853662072860),(1521,6678405983748827086872),(1523,1040432130579153043),(1524,1013416031648391337),(1527,1040432131384615062),(1529,1324114369768120326),(1531,8855477612800871088297),(1532,824251651481321574),(1533,557128332270352583780077051925),(1534,13208693008427788361832),(1537,75264155684703894810968198),(1538,1116978479696093205),(1540,70126220951324678992216199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc171876f0619 0x1d6c16b849d0de6 0x1f8412d80fb02de 0x2cc3fb8217042a) (w 0x8e00e80b90046 0x216c0838675106d 0x20e429283a716b6 0xf9c20e82ed1536)) (q (w 0x58c39640b38efe 0x20fc44980b30173 0x12a401185ed0bd6 0x1f5c3b988928167) (w 0x2ce01185ed0166 0x5ac0594215893a 0xa961a58364842f 0xf4435e8401007d))) (q (q (w 0x19bc35282170fea 0x17bc432869710de 0x85405980230bd6 0x1fba01fc01d056a) (w 0x1fd43e683a709ca 0xd3607682170ed6 0x17bc1f3841d007e 0xe2e10a80230bd6)) (q (w 0x1fbc5eb8691074d 0x1fd43e689b51062 0x1a4c45482170ed6 0x17bc1f3841d10ca) (w 0x85405980230bd6 0xf9c20e834d0716 0x85401185eb0bde 0x189409c8156869b)))) (q (q (q (w 0x6cc3c080010082 0xbd45198569052e 0x26cc000c4651452 0x203449d87f5007e) (w 0x196431388a90df6 0x219434d8693125a 0x8c2f585ef07ce 0x96c15a82150166)) (q (w 0x76a01fc01d069a 0x1a3c0c786591736 0xfa020c40711ce 0x1fba01fc34d01fe) (w 0xffc418844f16b6 0x17b408b83e7083a 0x17bc10b85eb0fea 0xfe059803f0046))) (q (q (w 0x2ce48b81330e6d 0x39c2e1844b1071 0x4e654888388267 0x55e01f80b30045) (w 0x196a0d9c01d0176 0x39c09c42158ac6 0x85c0738730842f 0x8c1f38215042f)) (q (w 0x12a400e80bb007e 0x22ac2de41b38366 0x6ce0b581b2869b 0x22a433782a511ed) (w 0xcac1f386930d2e 0xe2e4558132854b 0x1c94203816d02fd 0x28b430a86931152))))) (q (q (q (q (w 0x2dcc424417f87ce 0x58c0ab4401922e 0x10041e4834c82af 0x126c01181b3007e) (w 0xcac002415782ae 0x58c10b40058936 0x8c1f384a9042a 0x55e0b58157007e)) (q (w 0x171445486b50179 0xf9c51683570d26 0x2f20d9c4cd0656 0x22a435a82770b8a) (w 0x22542b3809a817b 0x6cc05e86c113d2 0xd241f3832b099a 0x13ec41b409b8182))) (q (q (w 0x15fc44a427796e6 0x2f433586c112be 0xd3619584cd0d6e 0x182436086311009) (w 0x64c05e80f101f2 0x2b8419584cd0366 0x3c61a480bb07ce 0x1f343eb852b1651)) (q (w 0x9de04d82770fb2 0xd5e5b98a91106d 0xad41f38277069a 0x9de10b83490166) (w 0x2dcc5fd834d0e5d 0xd2413b87210e5a 0x2ce1f380b3042e 0x1fb210bc44f0b7d)))) (q (q (q (w 0xcac05e4277917e 0x2dcc13b40bd899a 0x217c3078693017a 0x9de24d83e70692) (w 0x1f6c3f787871761 0x125213bc0e704ee 0xd9442f8805079a 0x2f433586930d82)) (q (w 0xfc13b80b2869b 0x1de442440b3803a 0x1d44484825105ea 0x1a4c05e8b730fda) (w 0xfc1f3860f1226 0x9de1a4801d0166 0x1c421e4c0ff0365 0x1d4c484824f02d2))) (q (q (w 0x108c34988a91276 0x9dc3f78a1d093a 0xfc073801d07ce 0x28a213bc0b3051e) (w 0xf3624d80ff1412 0x1a4c233809d08ad 0x1854010811b0d36 0x252c07f82f5111a)) (q (w 0x7413983e70e2e 0x39c3988349056a 0x17342c54021807e 0x8416b82830622) (w 0x9dc38d87230e5a 0xd5a010c03f0166 0x8400e803f0792 0x39c09c80b304ee)))))) (q (q (q (q (q (w 0x860108277007e 0x76c185852b1369 0x6ac02e82b7031e 0xa5408e886d117a) (w 0x196431186131152 0x1bcc34d869305c6 0x96c05d83e70846 0x12d410b409d81f6)) (q (w 0x2ce1ff841d022e 0x1a6c2ed86130c0d 0xf9c4d9842308c6 0x12a404e42778176) (w 0x27600e803f0042 0xd5e5d881591781 0xd5c1e4cb730f05 0xd242108693017a))) (q (q (w 0x158c54c435787ce 0x2dcc2c588490612 0xd5c2ed85cd122e 0x1bec20284630792) (w 0x24b445480bd0d8a 0xf9c21086930d2e 0x27425483490176 0xd5e01f8021003a)) (q (w 0x1f8c2de80f11159 0x8400e809d06ae 0x56412240f1807e 0x85c07387ef0fb6) (w 0x3c41ff841d022e 0x8601f8021013a 0x1ec401fcacd0f51 0x3c61118200813b)))) (q (q (q (w 0x1c7410bca910f4d 0x10141938406848b 0x192c437868d1226 0x1d42193c3e70c8a) (w 0x12e21abc75315aa 0x1e1c54b43c98b72 0x1a9c35e44018a42 0x23dc0be88a90f02)) (q (w 0x14415289130696 0x14619583e707a2 0x5f63ed851d0fb1 0x14843d480510f61) (w 0x16f415a87ab0a3a 0xd2e01082450042 0x118c2358abb1261 0x1eac29087b10d7a))) (q (q (w 0x1a1445488890d4e 0x16f41f3832b080e 0x147442844218936 0x101224ac9e108af) (w 0x1622271c3e709c6 0x24c42ef86f90a8e 0x12541e884e308c6 0x100416b89090462)) (q (w 0x16f40be849b06ae 0x1484293884282fb 0xd5c22b884886af 0x10840be846b09c6) (w 0xf841a582450b7a 0x2f4349417d8042 0x27205ec3e710be 0xf9c24d80bd1062))))) (q (q (q (q (w 0x1c7410b817d0042 0x276010879d0042 0x238a05ec2d10f31 0x20c43e4417d8656) (w 0x1e6210bc7c50f82 0x99c273424596f2 0x29a44cf81f50b9a 0x914566851d042e)) (q (w 0xf9c18583110446 0x1c7454880bd0b7a 0x843ce809d0042 0x2fc23584e2813b) (w 0x844c3809c817b 0x101c26b87a8813b 0x16a430988a9117a 0x171434d8693125a))) (q (q (w 0x3ec12d827710ca 0xa7210bc0bb07ce 0x27408b841d07fe 0x92c1864245896a) (w 0xd2e04f829e853b 0x16a21abc89910c9 0x24b401e82f30636 0x236437984d50b8a)) (q (w 0x85c13b886506ae 0x96c07d80bb07ce 0x13c42f7879b0952 0x1c1431c8406807b) (w 0x1ec43d487690656 0x1474290844f0ebe 0xffc01e85bf0b7a 0x17bc08b83e7083a)))) (q (q (q (w 0x2264516403d8176 0x1734171829c842f 0x18c2ed8b930e0a 0x85c23182b707aa) (w 0x1e6c07d89f10af6 0x17bc1f387ab0ebe 0xd5a01ec03d0176 0x2c3210bc0f50952)) (q (w 0x18c10b4277862a 0x1d7c3d387690e0a 0xc4a01ec0bb007a 0x1eac3d8856305ea) (w 0x3ec409851d159a 0x1e643af879b0b7a 0x85e01e85ef07ce 0x25a456881a105f1))) (q (q (w 0x9943658a3d1026 0x1e643af829d85a2 0x91401e82170bde 0x1bca01ec09d0042) (w 0x2b3a04ec4a905ea 0x1e7210bc29b129e 0x11ca010c021007a 0x126c432892d0df6)) (q (w 0x2cc399403d8042 0x4940e987ac8167 0x2ac05f87551212 0x2134418885483a7) (w 0x2112122c51d159a 0x74c122831595ce 0x14ec29b83e70b7a 0x1fc42f780b30bde))))))) (q (q (q (q (q (q (w 0xf601e80ed0042 0x21140be832b0501 0x14ec29b83e7048a 0xf43e382d10b7a) (w 0xf601087f10bde 0x1eb2059c44b1559 0x5f6573884516e6 0x17bc29d853707ce)) (q (w 0x74e05987330176 0x2ac05b8bc310c5 0x14ec29b83e702fa 0x20ec05987330bde) (w 0x5f40e987c682fb 0x843f8803d1076 0x8428889728043 0x5f65bb8020807b))) (q (q (w 0x74e56985610799 0x1f341d381070ce1 0x14643f684d103a6 0x841f3841d0f3a) (w 0x9162f587f50ed6 0x914140c5170fdd 0x840be85eb0fea 0x101a01ec03d0e46)) (q (w 0x184c45488bd09b2 0x3ec432869b0d26 0xf20bec0bb07ce 0x84288888f02ca) (w 0xf607f809c8043 0x279a04ec46b0eb5 0xe04094424581a6 0xf218dc0ab0d4a)))) (q (q (q (w 0xc6c271438184b6 0x1eca18dc3e70d7a 0x1f821e6c0210046 0x12241b343d59762) (w 0x169407f83d486cf 0x10063cb849b0f66 0x2fc3b08aa10d35 0x1d6c15b8a1710ca)) (q (w 0x944484831101fe 0x1f8412d87b30952 0x843cb8511152e 0x9fc0c78b548843) (w 0x26cc2038149064a 0x22a41b3875b017e 0x219434d86930c26 0x12a43f080ff04b6))) (q (q (w 0x14643d9884b1762 0x1004420842110ba 0x526010879707ce 0x9fe096806b0bf9) (w 0x1f82000c25b0001 0x189c37d80010dd6 0x219434d892d0cb2 0xc6c579827f01da)) (q (w 0x113405e87b30eb6 0x17d427b885d1082 0x10741ff81490be6 0x60108739056a) (w 0x2f6425851910b9 0x8442980010799 0x20c0af88408003 0x1e5c122875b0f66))))) (q (q (q (q (w 0x2c240ce801e8107 0x14643d9884b09a2 0x17cc04141498a22 0x1f2c168814910ba) (w 0xffc39c88530002 0x772000c3cd0042 0x1c7a041c8f30b16 0x216400041498702)) (q (w 0x145c0f240018042 0x43d980230622 0x24020f2c02110b2 0xc3c425885d045e) (w 0x162c28885150a2e 0xb1c50b87b30046 0x1e5c42c800103ca 0x145c41841e58042))) (q (q (w 0x17cc2fa885d1082 0x401083e703ca 0x55624d81548003 0x5f41ab805d0161) (w 0x8c05d80fb02aa 0x3ec02740b190b2 0x55617c829a809f 0x5f613281bd0efa)) (q (w 0x176a0f2c55f0bb9 0x118c34984f31692 0x96c4d9886511b2 0xf5405d83e701f6) (w 0x8442c80230f2e 0xbe2122c4a90002 0x564000427f8efa 0xc6e01082d70eb6)))) (q (q (q (w 0xc6c12280b110a5 0x1ecc1ea80010042 0x2c601087970f96 0x84122c1651081) (w 0x2c605885f50002 0x8fa18dca5f0499 0x13c000423f833a 0x601087b30162)) (q (w 0x214c000817d0fc1 0x144411f884b0a2a 0xb441ff87b30046 0x843cb88590162) (w 0x7d2000c0210fee 0x4ec2ba85730706 0x15642d585cb0b9a 0x15640fa40218aae))) (q (q (w 0x2c62bb8594809f 0x17720bec16d0e9d 0xbaa11fc5cb08fe 0x6ac28642eb8356) (w 0x179c1a1890b0ac2 0x21bc444891312fe 0x126c34786850cb2 0x4e4398435785d2)) (q (w 0x13b41cc81828273 0x17ac4f285ab09d6 0xd320c1c5270aa2 0x1eac1a481b3099a) (w 0xf9c2de85110a42 0xcac3cf87ad0bd6 0x58c00041b3851e 0x2a441b3c71d069b)))))) (q (q (q (q (q (w 0x2f1a0d9c1b30f4e 0x1f3c00043cd8b96 0x1eaa1eac1b30f36 0xf543d389a70662) (w 0x40d9879b04b6 0x2b0a0d9c03f0f32 0x6cc3d943318a36 0xf564e58aea8367)) (q (w 0x175a1e6c3cd0e15 0x1cc2200c55b091e 0x10862b0856315a6 0xb821cac3950e15) (w 0xe542eb42e18552 0x11363e787de872b 0x1c22bc33d14ed 0x18607c8060892b))) (q (q (w 0xd141e583ad110d 0x184c461806481f3 0xec347861704ba 0x101c0bd878110ca) (w 0xcac07c82a50302 0xf4424d83e70a32 0x1ea201dc4e308ca 0x1e9c01d806595aa)) (q (w 0x45c3d8879f0f5a 0xee00083671522 0x2a4438e806102fd 0x8543d384a70946) (w 0x1eac1a485171062 0x1e7c3d683e70076 0x14201dc0010f62 0x1eb43d380650a32)))) (q (q (q (w 0x1c7454887b10f3e 0x122426140518176 0x8543d384930896 0x1443d585171062) (w 0x2ec05f871d0e7e 0xee1f387b10076 0x1e9c028c16b0001 0x6cc3cc803b0bda)) (q (w 0x18606889768077 0x9ea032c03b0f65 0x3e612d82e91136 0xb62017c02f0739) (w 0x10e45d9417f887a 0x6ce28c8a348303 0x251a12ec31910ed 0x29a404c42a58316))) (q (q (w 0x8629080208133 0x84a16cc5370a85 0x145c34a4213835a 0x1f616e807c8633) (w 0x8521b3c5f51025 0x148c1b142158a2e 0x5c62f8817086c7 0xe1a1cec51307a9)) (q (w 0xb7446543879446 0x2be40038a7887ab 0x17742da841909d2 0xa3424682870b5e) (w 0x2832003c2dd01c2 0xb445f444a78a2a 0x20e40b9875289af 0x2a440b987a689b3))))) (q (q (q (q (w 0xd3438e83e117be 0xee01d82730002 0x176c2ef85cd009d 0x14ec18a404f859a) (w 0x55a18ac1570a6e 0x2bb41b084e39496 0x1a14345886f0d72 0xf9c19586a90cc2)) (q (w 0x41c33a436181f6 0x14ac18a44e5874e 0x229218ac3e70a22 0x1f7c41f83a70936) (w 0x17ac2f688510f26 0x146434285bd10de 0xf9c20e86a90a2a 0x20da1d3c001062a))) (q (q (w 0x5ac41f44e782d6 0x13ce0008acd09d3 0x139633a801109c9 0x145c27280510271) (w 0x170422784e709e6 0xd341d3841d062a 0x1f5a09cc00107fe 0x23ec000813902d6)) (q (w 0x213209cc001062a 0x215441d84e51062 0x2b9c48b8a91108a 0x14dc29d87330fba) (w 0xf9c20e813902ae 0x1cb209cc34d0002 0x13ce15a871f000a 0x13ee3e287f90f91)))) (q (q (q (w 0x141c585eb107d 0xad428a851909f6 0x41a6813909e6 0x1aa434586b909c6) (w 0x1600083e70656 0x16ec39885170e6d 0x210a1c5c44f16b6 0x20fa279c7f9159a)) (q (w 0x427d84f3089a 0x13d42f3444d851e 0x24b432c86fb126e 0x20fc24d89550d36) (w 0x11341a489170f92 0x14000813905d2 0x13ce1c087c2889b 0xf9c1ab897d16a9))) (q (q (w 0x17fc31488ea86af 0x2c841938041065a 0x1b740c78357109a 0x1bcc0bd810101fa) (w 0xba415a83e704b6 0x74c3e2417b8936 0xc541f384f302f6 0xcf4015804082f7)) (q (w 0xffc5aa8927064a 0x128c13b402b89a2 0xeb41318425127e 0xd6c322864f10de) (w 0xac0c788e704fa 0x20ec3e0883904b6 0x113428b817b106e 0xba41a6831507ce)))))))) (q (q (q (q (q (q (q (w 0xec00280010272 0x126c37a8472800b 0x14ec3e3883b169a 0xf9c00281570a7a) (w 0x1601d81390002 0x1c5c1078489009d 0xe3407e849916c2 0x203449b842504b6)) (q (w 0x184c437871f0e36 0x1a1409987370cb2 0x1aa428a85190d1e 0xad4000831507ce) (w 0x17b425a8139069a 0x12d409981488057 0x118c44240418bda 0x192c192868d0dc2))) (q (q (w 0x60c15b827b11ca 0x1c7c397873704b6 0x10428b83e707fe 0x140439981570056) (w 0xd3409c80050bda 0x16000803b062a 0x30c2e0812312c5 0xae1d5819d16e6)) (q (w 0x1eec3ac87f909b1 0x78430c84e1031e 0x11a431a86cf0ae2 0xd141af859d0972) (w 0x23e423988b50bce 0xcac24d81731226 0x1a9c34586b91112 0xba428c85151152)))) (q (q (q (w 0x1a14437888b0002 0x20fa020c3e70d52 0xe2c02088390ff2 0xe9c28a851906c2) (w 0x138c00083ff083a 0xcac354868b0d72 0xac273800107ce 0x418a83ff083a)) (q (w 0xec18a800511f6 0xd3439c40058002 0x3b45574041800a 0xf9c35486110d0a) (w 0x12a403287e10187 0x1b1c0004133800a 0x208a0a4c0050273 0x2dbc4048363077a))) (q (q (w 0x118c19286e082f7 0x1a4c4548405080e 0x17c40bd885310be 0x12a43cb83e7083a) (w 0x4cc42580650fc2 0x52400287cb0702 0x263411788d28293 0x2dbc4048bf70af2)) (q (w 0x52442e821510a6 0xe043f081331096 0x1f2c1f3841d0952 0x106002804100ca) (w 0x1974032c1730eb5 0x4ce00080050082 0x1409981790e71 0x143f088410002))))) (q (q (q (q (w 0x52600287b28267 0x1ecc00284a90185 0x9d2061c0050fc2 0x6745ec862d02e2) (w 0x30c42581490f2e 0x4cc00287e10082 0x67410e813c8267 0x85442984d10f66)) (q (w 0x1f8425483e707fe 0x212c099885d0082 0x161f080050186 0x2f4c1d589271399) (w 0x742020c4d1033a 0x7ec425832b01fe 0x10442940c38be2 0x144428c85171096))) (q (q (w 0x4ce2e388c68083 0x1c5a05bc0b70e7d 0x49a0a4c17302f2 0x2dc38e412780da) (w 0x5c61ec84c4816f 0x2cb201dc03b0f65 0x1445e5417b8bd6 0x2ddc00e4183800a)) (q (w 0x17b401d80bb0f8e 0x55a0f0c0050306 0x17b40f0873316ee 0x60e01d80010306) (w 0x139c42a809b1099 0x1444295852d02ae 0x45c15a80050b7a 0xe0401d80e70002)))) (q (q (q (w 0x13943eb409b8306 0x1464273816b1072 0x60c01d841d09d2 0x78604d85eb0002) (w 0x40f0851709d1 0x11ca0f0c09b0bd6 0x215424d83d115be 0x55c29b85391076)) (q (w 0x401d81e1043b 0x26e1c0809b0bd6 0x14643e284e50f85 0x78648b87c90a2e) (w 0x2b3427d85150f85 0x74c3e143158afa 0x1f2428b85190f8a 0x740f087b5062a))) (q (q (w 0x107404d87c10f8e 0x2a4401d818307ce 0x14441f401d8306 0x16f42f5821d0a32) (w 0x1074015800109ce 0x7601d801d07fe 0xf441a4832b0a81 0x20ec42a884d108a)) (q (w 0x14b40ab85370a76 0x7428885250a56 0x23ec00ec0010076 0xcac53386c08057) (w 0x14e44268845094e 0x39c015851102ae 0x400e85ed16e6 0x8cc31e40018076)))))) (q (q (q (q (q (w 0x246404c401d846a 0x14600081388057 0x10b41cd85910989 0x18341b181bd0dd6) (w 0x26e2f884890f2e 0x1b8431680350dd5 0x214c28a884b06ba 0x14443cb865f0136)) (q (w 0x1f8201ac5f10912 0x8c20e80350702 0x14405f875b10b2 0x2ec39c80ab0076) (w 0x263201ac001000a 0x20245b78bf70af2 0x146442587e10cbe 0xe0442e851710a6))) (q (q (w 0x8c05d8739006a 0x14055803b10b2 0xd600087cb083a 0xa1c3f082590079) (w 0x1405582dd11de 0x2fba01ec0350002 0x30c0e887e101da 0x1454429832b0be2)) (q (w 0x212c42c802300a2 0xf4602803b03f6 0x160008035000a 0xd4002804110b9) (w 0x216401d83ff0046 0xb8c2f340018002 0x14342d985610546 0x108c1a180ed0a16)))) (q (q (q (w 0x126c43788891226 0x8e2d585da800b 0x1eca01ac0ed1019 0x43d1403b8bd6) (w 0x20743a38836807b 0x1d1c3d340419096 0x1f9a028c7b30f46 0xfd446e409b92e6)) (q (w 0x5943d340c3819a 0x4e600087a31332 0x1bfc0c1c2d70fc9 0x1c6c0af81690e2e) (w 0x74e2468b1083a3 0x166a09cc1390e39 0x90410041e18aea 0x4e43d941fb861a))) (q (q (w 0x62c0c4829e8273 0x9661258092843b 0xeea18ac4fd0e2d 0xc42193c479090a) (w 0x922078c30b01e2 0x9260de84f117f2 0x149433880570ddd 0xe6c10381a88617)) (q (w 0x88c0fa420783ae 0x63414d82a9065b 0x75c18581ff0b66 0xcf60de85250492) (w 0x5941a2c1630fd5 0x1edc0bc87c0869b 0x8601085da86af 0x39a1adc1790f99))))) (q (q (q (q (w 0xd7e12f835d8bda 0xd321b0c5250e8d 0x39a1afc13906be 0xe0612283638bde) (w 0x1e5c1c088bb08a1 0xd8c3f0438186c6 0xd7e09c835f0702 0x158428688731305)) (q (w 0x167c43385e105c6 0x2224437849b000a 0x120c244874a800b 0xc8c18f86ee8703) (w 0x94c1ef81e08717 0x23520f0c5f1009e 0x94e0c988c3065e 0xe3648684a91549))) (q (q (w 0xb8c28785b30535 0x22c443383430ac2 0x21bc4448423084e 0xd8c491872c874f) (w 0x1ce41d6c35d0757 0x2d8209cc13906be 0xbac458435f87de 0x1fda175c7030682)) (q (w 0xeea1efc16306c2 0x2adc262838507b2 0x172c45a860b0926 0xae40fc82830b8a) (w 0xc13d827d056e 0x4410825b051e 0x78441282e90bda 0xe043a586470dfa)))) (q (q (q (w 0x20340b686510cb2 0x1f9c3bb870d0a4a 0x47403183df104e 0x78609c800101f6) (w 0x7e63fb83610fcd 0x78430e864f101a 0x78609c80fb0002 0xd0421182f306bd)) (q (w 0xa3c001886f14aa 0x7841a6427d81f6 0x21bc44482ea83c3 0x1792141c49b01f6) (w 0x12a4175c6590dfa 0x176c17185c51726 0x120c3cb85f503f6 0x11421a6c001104e))) (q (q (w 0x18c38a834d05ae 0x17d407380fb023a 0xd7e4ee861c869b 0x7841b18245069a) (w 0x1d1c1ab41e18272 0x1f2c3de852506c6 0x1e720f0c00103c2 0xd5e0f0834d82c6)) (q (w 0xf321b0c1e10f65 0x1484264876507ba 0x1c1422284830a3a 0x47403187a300a2) (w 0xe0625a800101f6 0x4e41c0835f0271 0xd841ab85ef03c2 0xb8c1758b9286bf))))))) (q (q (q (q (q (q (w 0x12342ed81fb0b8a 0x5bc382873f05ae 0x1d7c07d811d00c6 0x18e24d80010f46) (w 0x11c3d4825304f9 0xd0438185110a3a 0x191c35a886f0506 0x126c031861f0c3a)) (q (w 0x1e9c2f780fb09e2 0xd841ab813903c2 0x11e0f0879906be 0x18e2e2849b1169) (w 0x78615d823501f1 0x1c72129c0470e71 0x439487470a4a 0x230c300891284fb))) (q (q (w 0x86c2868b610686 0x24dc13181010356 0xa3c00184f1101a 0x86e2b082e904b6) (w 0x9ec15b82bd0629 0x1cbc10d86510c8e 0x219c2f3856115a6 0xba424d825b00c6)) (q (w 0x18e29280010e52 0x1c8c031878f0df9 0x94c13e872d0e3a 0x18e09c80470e3e) (w 0x2c0408080fd0c11 0x195c323892d1186 0x18ec397821b0ca2 0x17242b5842103c2)))) (q (q (q (w 0xc45a88670bce 0x126c12d8733051e 0x1bf207ec52505d2 0x1cb412d80fd169e) (w 0x17ac38e87370e46 0x94c13e871f00c6 0x1c72031c0470272 0x11c129806306c6)) (q (w 0xef4009898c808f 0x258419a850b0a12 0x16b42e685cb0832 0x18e241851f09a2) (w 0xe0c00980170639 0x209a07ec339066a 0x6f400241018002 0x1ffc2ae8062800b))) (q (q (w 0x7ea031c83d0bb6 0x54c106886b05f2 0x176c2d6841905ae 0x1d6c16b848d03a6) (w 0x43f08797104e 0x97c02380b50156 0x4e42fa82448273 0xe3209cc7cb04be)) (q (w 0x196437e8657125a 0x1fdc07d81e1901a 0x18a0fdc1390f96 0x18e24682d70bea) (w 0x21ec32c86fd15fd 0xbd424d80fb1726 0x209c20e80631082 0x17d407840638002))))) (q (q (q (q (w 0x1eca10dc2d7041b 0x7ec055875b00c6 0x18e02380b50272 0x16b420c884f14f1) (w 0x12340e988c10bb6 0x17cc413875b05ae 0x2ac00080b500c6 0x18e3e581fb008e)) (q (w 0x21bc292838d111d 0x141ad41399112 0x3d41b185250272 0x63c19e8b16800b) (w 0x146426d84df0a8e 0x13445858041064a 0x92418585ab0996 0x1d1c3eb874f107e))) (q (q (w 0x1435981650a4a 0x2d40558001083a 0x1d3a002c063008e 0x12020c48d12e2) (w 0x2d43a38041122e 0x18c1b18525008e 0xd740bc881a800b 0xd8c00080050fce)) (q (w 0x2cbc393400580c6 0x1e9c020c5ed088a 0x18c02380ab0273 0x148402841fb800a) (w 0x14031800103f6 0x144002896a80a3 0xc24553820080a3 0xa941d381c1142e)))) (q (q (q (w 0x219c17185ef083a 0x222424d886f0846 0x2d407a81390f36 0x2aec07840f58156) (w 0x118c2f7841d054a 0x7ee3cd86a50d7a 0x1e4c3ac81830e25 0x17bc0bb81fb0fbe)) (q (w 0x2d4055813901ea 0x11c03180510ff2 0x1400087a3000a 0xd8c0f087ea800b) (w 0x18c00287a701f6 0x11c05580630082 0x2bec329890480a3 0x2d624d82e9101a))) (q (q (w 0x74a028c16500a1 0x17ac24682d70042 0x18c3fc80508043 0xd8c0f081f880a3) (w 0x206c3d1800101f6 0x144000800500c6 0x1f9c1b187a281eb 0x3ec03180f5016a)) (q (w 0x160008051000a 0x106222817b0081 0x17bc028c2d701e1 0x1d0424681790f6e) (w 0x1ef402087c10ec6 0x1f040b780ab0002 0x2ac00087bd0082 0x16002804700c6)))))) (q (q (q (q (q (w 0x1d7a031c3fb002d 0x440c4818d1806 0x4e6002873881eb 0x439480410755) (w 0x11c09c80ab0e3a 0x40c5f34041800a 0x143c1e2805a808f 0x364355405b86a6)) (q (w 0x26a43a441398192 0x786038859883a7 0x2caa044c089011d 0x5c1c18321063a) (w 0x1b8c1ed8013001a 0x111c24184c90eca 0xcfc59541f98be2 0x8065ad87a283f7))) (q (q (w 0xc3c1888227142d 0x11f41f98412848b 0x3fc4a1888284a7 0x7b417e426385ea) (w 0x1124556427b83d2 0xc84072841884fb 0xe0c00b800d0026 0x98a141c55b01fa)) (q (w 0x1c72131c7ab0692 0x98a15dc73f02b2 0x98e25082bb0042 0x1d7c3cd82f9042d) (w 0x203c2ed85590b5e 0xaec246802105ae 0x16ac4f2402184c6 0x865af8020842f)))) (q (q (q (w 0x2a4a131c48d1625 0x15cc20680fd0b96 0x5ec2a88ad3158e 0xaee4f185d882f7) (w 0xbae4648acd175d 0xa1c14685af0575 0xb440d3848b081e 0xb4414241a78b7e)) (q (w 0x7ea15dc1870316 0x2220fdc48315e2 0x2261bf806780ce 0x39217ec4470ed9) (w 0x157c5724315813e 0x1c2c2d782d10c66 0x19c18e433d8906 0x285c01780c90482))) (q (q (w 0x2c0c131841515e2 0x172c1f982530bb6 0x13241c883e30c9a 0x1e5c241844705fa) (w 0xe442d681fa805f 0x106a033c483072a 0x2caa0fdc4450906 0x120c07e828316b2)) (q (w 0x94e1c183208483 0x211c2d684010026 0x3f41208b2b0186 0x145c3d542418906) (w 0xa043fa42838f62 0xbf61fe85b68503 0xd063a9816f0e61 0x3fc43d85451209))))) (q (q (q (q (w 0x167c10a435385ea 0x93c0ea42158632 0xc3c1168a168633 0x93c03980950622) (w 0x6245ba86d0812b 0x540058011030e 0x14dc29c87fc845b 0x168c20f84f886af)) (q (w 0x9fc2f983ae86bf 0x67451e427f85a2 0x20c17b866286c3 0xaee15d876285ef) (w 0x8521a9c4a906a5 0xe2430c43818952 0x20fa1c2c04506ca 0x8940ec43898702))) (q (q (w 0x8965af87b283b3 0xe362f585f30fed 0x8521cac2150fe9 0xe34429885d09ee) (w 0x126c1ca87ee874f 0xe9c44985ef072b 0xdf43d9438d871a 0x264c10a87b0874f)) (q (w 0xeae20e87a70f56 0xe9e1d387b30bd6 0x14cc29885eb0449 0x1e2447c4225874e) (w 0x841d543a787da 0xe343d387b30f3a 0x5e438e40218f32 0x8611280210f4e)))) (q (q (q (w 0x1ce2112c9990f65 0x894010438d9332 0x1ecc5af871c8043 0xf360bc87a6875f) (w 0x841d787b305d6 0xd7c53082928043 0x841d5435f8b4e 0x8611283ab0076)) (q (w 0x1e9a01dc0070291 0x261c3d943ab82d6 0x69c3ce43af8756 0x1ecc1d783ab0082) (w 0x9f43ce41a78042 0x69e1d587b3034e 0xbac290837d0081 0x1ecc1d581a70bd6))) (q (q (w 0x1ecc010c9990042 0x172417785e4834f 0x2704194838485d7 0xbac43385e70236) (w 0x19a410a85150692 0x2e9a08dcbb50d66 0x15b41c28329065e 0x46c37b86c3094e)) (q (w 0x191433486b304f2 0x2d41d38215176a 0xd2412d849b05d2 0xd5a05ac515099a) (w 0xa8208dc85507a2 0x10e421742799776 0x144408d42eb87e2 0x21d45fe8a008237))))))))) (q (q (q (q (q (q (q (q (w 0x144429e8525109a 0xb8c24985e68653 0x1eb2197c2a10862 0x1b4c35f88890652) (w 0x20ec2e088550236 0x110c0858a911562 0x10da08dc7dd10b2 0x2bd442c432984e2)) (q (w 0x17ac0bd4357905e 0xd5c0b2883a82f7 0x46e417811b0e66 0x40c14f81cf0b81) (w 0x1c4035867d04da 0x10ac4de898c839f 0x1424285829f0ae6 0x141c02c81c486af))) (q (q (w 0x11e426140598a12 0x62c0c685b6838b 0x5062e5814086fb 0xe1617c8a4703e9) (w 0xe142ac82d50bbd 0x4fc053843704e2 0xf8c0a0800f0146 0x1da41fb837506f6)) (q (w 0x12b423c84c511fa 0x17d42e58b130bea 0xfdc2e5837d08f2 0x1ef400087be8147) (w 0x1ce44cc8728814f 0x1dec5d887a4827f 0xdf605185f50283 0xe163cb8bb10f65)))) (q (q (q (w 0x11141528bb10f45 0xa962fa83851512 0xdf400080a3022e 0x209c0fc802e8147) (w 0x4fa017c5f50e72 0x4051802f1522 0x2ec440940a386fa 0x7e620e82a4827f)) (q (w 0xc6c12a894f0535 0x17d40d082f90612 0x1da451e826505a2 0x17d4161813f0586) (w 0x2aac53c8ae4827f 0x4345de82d50f46 0x1e9413680090bea 0x39450a425583f2))) (q (q (w 0xa961f884390302 0x1e8c241821b0f4a 0x95609f81f904aa 0xb5c1cc87650705) (w 0x10e455582a50906 0x17d400a877b0eee 0x7e409f8255054b 0x12bc12042558146)) (q (w 0xfc421c818114a6 0x2e245ab42f9906a 0x60412084af05d6 0x28c3d283f10872) (w 0xa9412a87a30bea 0x4fe0fc80a3027e 0x28c2fa836105f1 0x9064cc813f03f2))))) (q (q (q (q (w 0x9560fc89991069 0xb4413f83990679 0x2ec213fc5f50586 0x954555827f054a) (w 0x7e405185f50482 0x1ad4022413f827e 0x206457a88268483 0x77209fc1f9027e)) (q (w 0x1120fcc39b00ea 0x17d45d840458656 0x1ce212acaf50f2e 0x1dec5d8427f95ea) (w 0x4fc00085f504aa 0xa9600087a484ab 0x1eca09fc255027e 0x4fe09f89af04aa))) (q (q (w 0x1dda12ac2a50f45 0x12ca161c77b0002 0x61450b8a050216 0x130c3b284c907c6) (w 0x1da454b80a30bea 0x41dd40a3827e 0x441a42eb94a2 0x28c22087a305f3)) (q (w 0x4fc54885f51762 0xc2650982c28147 0xba051c13f0146 0x2a4408b80a307fe) (w 0x2ec4152402f827e 0x17d401784830612 0x2ec414e40a3827e 0x17d401784830612)))) (q (q (q (w 0x28c40c429d827e 0xc242fa8bb1007a 0xf609f802f0906 0xf4220810b1529) (w 0xc245d88769053a 0x4fc01784830912 0x4c138402f8bea 0x2a143d9403d8766)) (q (w 0x12bc58c40a38bea 0xf7457e8084827f 0x285c04a82451006 0x8b4484812f05aa) (w 0x93c0398311061e 0x1d6a046c5f5011a 0x242404ac71502b6 0x23454285f50476))) (q (q (w 0x56e05185f50882 0x285a0e2c4ad0389 0x2a1422081850f2e 0x2a140ad864d0bea) (w 0x56e22085f5038a 0x12240468a850129 0x11040ad80a30eca 0x1174258408d8bea)) (q (w 0x179a04ac4350866 0xbea051c49f0ad2 0xa7c111826b0b16 0x16d4217415b8542) (w 0xc7c190842e830b 0x1f5400087d28447 0x91629287a2845b 0x13ba14ec49b0429)))))) (q (q (q (q (q (w 0x5ac04d42d58a3a 0x8bc592409b848a 0x9160f481c10db6 0x26e04d8a911035) (w 0x4b2184c9170f45 0x206a0e7c7a3039e 0x112c0d8830f853a 0x26c40f8117039e)) (q (w 0x207a0e7c309104a 0xc24412809b053a 0x206c0e7810b1032 0x27c089409b9522) (w 0x806100881e839f 0x12d422785bb0f45 0x26c14e8825083a 0x107425a844f0402))) (q (q (w 0xd7440f42018136 0x1f4441284a9042a 0x8063d182011036 0xe2a184c5251501) (w 0x6f40ed8a1100e2 0x634285433d808e 0x2bd416143618312 0x1cc12b42c39332)) (q (w 0x440f581d70f22 0x7ae0f78189030e 0x2c00a89070d39 0x5ac3bf42578022) (w 0x2c00a867f15ea 0x2d43bf437d8022 0x1e343b8875f028e 0x5422a869c828f)))) (q (q (q (w 0x7cc0f780110016 0xa2400083d283df 0x1dec0c380110316 0x51c0f7418b86fa) (w 0x1abc1be877b0cfe 0x5400580110316 0x14242b9898c828f 0x51c3c385210a16)) (q (w 0x1e5c1be818d0312 0x149c5a141478022 0x6340c381470f06 0x2d433d41478f2e) (w 0x7ac161852b0efe 0xdf43bd84f10f1a 0x1dc433f81ef051e 0x443cb818b0d5e))) (q (q (w 0x19dc0a380150016 0x1c6c00a800b0022 0x6240088c02816b 0x2d43c38677031a) (w 0x2c00a879706fa 0x154419840b58022 0x6240088580828f 0x61c276418b831a)) (q (w 0x2ad421941eb831a 0x10f41f8810b02fe 0xe8c1a3836483df 0x45af867c83e7) (w 0x542f78a850ef6 0x2d438d80110016 0xb0c3bf43318f2e 0x6340c389268587))))) (q (q (q (q (w 0xbfc0bc80b486cb 0xdf614e86a0816b 0x95c1c1c1650d45 0x95e00a80110016) (w 0x8543c3830b0ced 0x1e5c10e82570ef6 0x2c00a869d0942 0x3d212bc18d0022)) (q (w 0xc6207ac797083a 0xda43af86d100ba 0x1a84198834902ee 0x44005801501ea) (w 0x1dac1e88189030e 0x146434b866f016a 0x69c601879681eb 0x10740c681890022))) (q (q (w 0x109c33e83490f0e 0x5426a80f510ca 0x25b207ac0110016 0x5dc368875f049e) (w 0x4400580150662 0x2d43b58189030e 0x205c07a8783031b 0x3d6008800b002a)) (q (w 0x95c07a80fb0661 0x180c320823881eb 0x2d415d876a84af 0x6360c687968633) (w 0x1ffa1b4ca710971 0xb5c2f7836908c6 0xcac05d816f0e7a 0xf442be877701d2)))) (q (q (q (w 0x9cc3cb80b50ed6 0x2c00a818d0cf6 0x3a608b83190022 0x3942f782d70731) (w 0x9cc2098a65067e 0x10ec08b800b002a 0x39420b438587e2 0xe14245848d067e)) (q (w 0x45c074843b07e2 0x1a0c3cb80b50ed6 0x63418c827301ea 0x396008800b002a) (w 0x1c6c074c4431559 0x3d4341879701ca 0x1dac008800b002a 0xbbc52640b5816a))) (q (q (w 0x2d207ac2d901cb 0x44421b40b58942 0x2d605a82c2831b 0x136a161c3dd012d) (w 0x168c23182d991ea 0x2c05a88168633 0x10ba05ac011002a 0x2bd43264385887e)) (q (w 0x2d41b9837906fe 0xe640b58b848733 0x2d41b9837906fe 0x141c11584d28733) (w 0x42c1c143a38a16 0xe0c25884368707 0xde4190831f096a 0x2e121c1c0b506fe))))))) (q (q (q (q (q (q (w 0xe645178383005e 0x2d41b9837f06f2 0x10cc54281108707 0xc8418f85fb087e) (w 0xdfc1bc8399145e 0x12c41c180b506e6 0x44605a837f06f2 0x44421b8b270445)) (q (w 0x2d41c18321063e 0x14941d14111902e 0xde418f83230afa 0x444528837d016a) (w 0x2d41bf837306f2 0x4440008a508447 0x2d41bf837306f2 0x10429289948223))) (q (q (w 0x2e142228b2a8647 0xde418e837f0446 0x19f405a832106e6 0x14d2088c6770222) (w 0x88e2878507037a 0x2cda088c111102d 0x12b459b4321895e 0xe0e2fc8ac486fb)) (q (w 0x7d21d3c55309d5 0xb621d7cbbd04d6 0x14fc20382b70b46 0x260216cc8a90d6a) (w 0x134416a43bb895a 0xf4e4cc80a685ab 0x2061ba84870101 0x1f14020851d1329)))) (q (q (q (w 0x29c56687c9053a 0xa743e243df883a 0x8448b83230f92 0x8620e80a707be) (w 0x17bc54281650e3d 0x843df816b0f6e 0x29e2218b5a8043 0x10ac12289bf1649)) (q (w 0x19643618928848b 0x8457a87c08647 0x8601087c107a6 0x178c37e83230ded) (w 0x90c50b831a8647 0xc6e25084b88487 0xf4e21d83f1085d 0x158c35f88890751))) (q (q (w 0x10e0218a7c8753 0x2902121c5f30485 0xdc455943df90f2 0x216104808487cf) (w 0x826268851f1721 0xa7a1f6c3550865 0x1b521f7c26d021a 0xf9c19f42418482)) (q (w 0x133c04f831e867f 0x29941e9c3d31672 0xfee1f8843b15e2 0x134a1fecb150829) (w 0x9042c24401845e 0x8da120c5630a26 0x344040440d8a32 0x147c08f40818012))))) (q (q (q (q (w 0x269439d411f89a2 0x12433e44158dce 0xcb220bc09f004e 0x4720ffc2a903fe) (w 0x168c487432d92f2 0x11d41b6846e8833 0x271411782a286db 0xaa446f441b8382)) (q (w 0x107c0528860883f 0x27c43040a18142 0x16dc15682b111be 0x28613284d10142) (w 0x684276820b12b5 0x5426881c103ea 0x9941a540a58142 0x82c14542ad814a))) (q (q (w 0x7d2105c1a109da 0x1424156820b13ee 0x134400a80a1014a 0x7c4fa40a184ca) (w 0x51c3c940a58346 0x82a0a3c187016a 0x99426881a1003e 0x13440e18c088343)) (q (w 0xe2c33b420b84ca 0x134405280a10416 0x4a052c14704ca 0x16dc1f980fd074e) (w 0x263402b82a30562 0x2af40fa82650a0a 0x2940c584d1149e 0x262418e420b8ae6)))) (q (q (q (w 0x202433b42a389de 0x142c0e182a30346 0x62c26880a10416 0x68c151420b814a) (w 0x142428381c3063e 0x2940c580a109a2 0x4460888680855b 0x26fa158c2a30346)) (q (w 0x70c28580570836 0x28413284d10562 0x82c15680a50316 0x6745cb40a5855a) (w 0x62e26880a10546 0x14242c681d70ced 0x62405a879303d6 0x2840c5800b030e))) (q (q (w 0xd545dc418989a2 0x2914165828a8317 0x13ba019c31d0066 0x6840fa8033172e) (w 0x142c40483610382 0x62c0c480a104ca 0x16da019c4d1014a 0xa2c00683f70b9e)) (q (w 0x13bc276801f066e 0x284132831f0346 0xd44268818b0312 0x2d12019c0a50066) (w 0xcc005818706ca 0x1344052818b0312 0x28605a87928067 0x1eca052c3f71271)))))) (q (q (q (q (q (w 0xcc05ac51f0a3a 0x32c06e81108067 0x1ca4000872a8197 0x6260b3870e81bb) (w 0x1e920c5c2f9104d 0x12045e341a18082 0x2fcc14a41a388ee 0x9c421941c18526)) (q (w 0xc9a0e1c6b116c6 0x122458341eb8906 0x7ee2f681fa8417 0x86a138c3f706f9) (w 0x41c025421b8912 0x56e10e815a8097 0x44210ec0bb05b1 0x17e42de4295801a))) (q (q (w 0x2072156c52d0547 0xca2158c82b0002 0x1fa2165c00f021a 0x1aaa16cc7e70002) (w 0x2cf217cc1050212 0xf745e243278a4e 0x10fc23d813f0992 0x44cc881e8653)) (q (w 0x12242f68329105a 0xf6425784c08653 0xca61948852866f 0x172c13181670fdd) (w 0x1c442448765178a 0x214c2f684450652 0xe444168001103e 0x207c42984450bda)))) (q (q (q (w 0x17b4264882d0002 0x207c42984450912 0x214c57a882d0002 0x9ac2aa81f484c7) (w 0xe4c26343298b66 0xd7c189434b8986 0x1be41ef431385d2 0xba436486c50cb2)) (q (w 0x22a435a88a686bf 0xd5e0de835686c3 0x9da1b2c3d10791 0x102420283e907d6) (w 0xdf6132829e84ef 0x1024354838f04b9 0x6f417b438f8656 0x49e068812685ef))) (q (q (w 0x160c2c381f704ad 0x8601087ca83ef 0xb44121880b0499 0xb44010424384a2) (w 0x9c41908012849b 0x98417782a684af 0xc5c14642618b92 0x17c447f427193d6)) (q (w 0xc5e08483ec854f 0xc421d3c0011049 0x442121c2d10486 0x87a066c0df019a) (w 0x8642b781ad0426 0x2bdc33c421385e6 0x43c08681108433 0x1d34000874a821b))))) (q (q (q (q (w 0x20b4000881e843f 0x2a613680a885a3 0xedc26983c5131d 0x5e439043c983d2) (w 0xf7e4ec844907b3 0x14741ef89730f99 0x29611480a487bf 0xd6c114c51d12e5)) (q (w 0xf7c11684430e42 0x10fc116435b93b2 0xd6c3eb83df888a 0xca41ab435b93b2) (w 0x293c5b9858f116e 0x922194c4d10a3a 0x202412282498616 0x147426881bd1702))) (q (q (w 0xc2e1948b80848b 0x1474268813b0f3a 0x4ee1ad838302d6 0xd6c09d82450f39) (w 0x1e9a09dc22902d6 0x10fc0e24229887e 0x8a44ec43298bda 0x10441442298276)) (q (w 0x1042f6882886af 0xfb600088288707 0x68422589950136 0xcc28e822913b2) (w 0x91209dc35b0276 0xd6c09d8b6f0616 0x1bbc21582488277 0x6f414d82a10b66)))) (q (q (q (w 0x5320d0c5250b82 0xc24248802d0062 0x1bc157855f0bba 0x7fc0e982fb1352) (w 0xe14086839b060a 0x17040de80a10876 0xf041bd83710b7a 0x2d8c2d885ab0802)) (q (w 0x8bc4df86ef0b66 0xc6292813b0342 0x1043f481790e55 0x7f40f2414d86ae) (w 0x5340158285081e 0x7fc2f680a1089e 0xc40de80a1060a 0x26fc37785ab0b66))) (q (q (w 0x684117840106e2 0x149409d85bd0b82 0xc610280928057 0x7d40d482a90131) (w 0x1d41c5809f0062 0xe6c0eb81dd0092 0xedc0de80a10056 0x16cc5b18401078a)) (q (w 0x68411789bf0dde 0x2532015c5250276 0x7741c581d3005a 0x11c090810705ee) (w 0x16cc5b1802b067a 0x26fc1db83c50dde 0x6f4050822f0802 0xae0d085250b82)))))))) (q (q (q (q (q (q (w 0x774016809103a5 0x11c09086cd05ee 0xb60de80a1067a 0x11e1ae816b06ad) (w 0x237c02380410fd1 0x16f41828113013e 0x2840ff81bd0a4a 0xecc1df802d0342)) (q (w 0x68402b842b131a 0x92023c5250b82 0xc7c01881a907aa 0x11c1cd81d703f2) (w 0x6840de80a1005a 0x26341df83b306e2 0x15c29285c10856 0xac4768b2510e6))) (q (q (w 0x96292813b037a 0x110c3e981570fa9 0x14641ec87dd132a 0x14943eb83630f9a) (w 0x943ef813b0fb2 0x965ad802507be 0xfec2098af1067d 0xb61ee84c88057)) (q (w 0x952018c4451415 0x1e92023c02515ea 0x11c0d3804995ea 0x2992023c0250276) (w 0x5ac3ce4075891a 0x59438e80e90123 0x1e9204cc0250127 0x4ec04c8255034e)))) (q (q (q (w 0x9402387a7004a 0x11e1008818804b 0x942f58ac10049 0x26629082a2804b) (w 0x1252004c0090149 0x26fc2698a6f06e2 0x6e427f409f89a2 0x111401d872c814b)) (q (w 0x1ca41b1872316b6 0x14944c5872b0082 0xee29289950e52 0x1ca4548816b1035) (w 0xd8c3f3403b8076 0xd8c39140418076 0x149401d8041132a 0x20a42258b5a8077))) (q (q (w 0xec1ff800101ba 0x44e28c8b948083 0x41b1816b0fd1 0x203201dc03b0082) (w 0x124c07685e70ca6 0x106174842f0866 0x4862e6826f15dd 0x25840fa81d90a11)) (q (w 0xec05383ac8277 0x29e08481108077 0x206a0a6c03b0f4d 0x2cc074815787da) (w 0xec38e41a184fa 0x1662698058837b 0x19e24180670991 0x4c00b839905d5))))) (q (q (q (q (w 0x74e2428483001a 0x532053c0a70821 0x820a6c1bd1522 0x41420841bd8432) (w 0xec3ce40a7814e 0x7964dc802083b3 0x1e8a0fccaad03b1 0xa9401d81f90892)) (q (w 0x7660ec80e90076 0x941478579013d 0x76438e409f8a3a 0x140c16a403b8076) (w 0x7e6143802083b3 0x34c30d8ab90731 0x5320fec44314ba 0x53a01dc03b02d6))) (q (q (w 0xcac3d1414d891e 0x7f60fe8020829f 0xa52100c00d04a5 0x4fc10cc0170026) (w 0xea016c02d08f6 0x1ea2114cb5b069a 0x8a2117c7b10a32 0x13440ec4229955a)) (q (w 0x17b456a41d98a3a 0x91601d8117089e 0x10fc3f581630075 0x94e0ab82498452) (w 0x17b400080e70f49 0x1e8a124c24904a6 0x926124881b06ba 0x94e3f5843f0fd1)))) (q (q (q (w 0x1fac010800702f9 0xec1148249088a 0x223c29287a68453 0xd9a124c22905fe) (w 0x2b5404c80a101ce 0x92401082290bf6 0x39e0b2803a8133 0x1c01040998132)) (q (w 0x8060098200800f 0x1e92004c00908ad 0x28dc01d422986c6 0x13a124c0250132) (w 0x87428c8833014a 0x22442318023043e 0x1aa420482b704a6 0xcac39a852506c6))) (q (q (w 0x111440c82550176 0x20ac3bd83831052 0x45c04c8273000a 0x8e45486470076) (w 0x14027c1790fd1 0xec08b809904e6 0x92432880230452 0x45c04c8273000a)) (q (w 0x29612280238076 0x14742688b99158d 0xe8c11583b8843b 0x482114c4d308be) (w 0x7d40df837907ea 0x8a41de85791356 0x1dec3d2811f033e 0x5ec569851d09a2)))))) (q (q (q (q (q (w 0x29401184451052 0x45c04c8273000a 0x6fc3d2411f8076 0x26ac0fa8121063a) (w 0x2b4c3bd83bd0af2 0x9cc00284451052 0x262401d81170132 0x102c268851d12f6)) (q (w 0x294011811f05aa 0x9cc00287a48453 0x91601d81170132 0x4ea124c1f109a5) (w 0x9141248961015e 0x5ec08f897b0452 0x294222882915a6 0x1dec01184d10a3a))) (q (q (w 0x45c04c8273000a 0x123c10c40058076 0xd8c1a2402388fe 0x1421f80e70076) (w 0x260048218814b 0x156c0d281e900b1 0x9414780a50012 0x1421d809904e6)) (q (w 0x26566851d09a2 0x1344012828f00b1 0x5f202cc1f10a3a 0x2b4c23087eb0046) (w 0xacc1d184d30852 0x134421f803b07ee 0xd8c2e681f10a3a 0x14566800900b2)))) (q (q (q (w 0xc741fc8120814b 0x156c0ec8ac7033e 0x16410480a50432 0x2b340a380050012) (w 0x24dc53984068013 0x59440d87eb0176 0x4440cf82d5064a 0x6ac1f2820907f2)) (q (w 0x27c1b180251356 0x45c21f89250a0e 0x10ec28e84d10076 0x2404c8273000a) (w 0x4840c64059959a 0xf040fa820900b2 0x141c2ae822b013e 0xdc4492821d1356))) (q (q (w 0x14740a38acd0012 0x9cc08b828f09a2 0x10fc01d80250132 0x2612004c0050876) (w 0x10ec40d803b06c6 0x10ec3d18005087e 0x26b43284059800a 0x288430281c107d6)) (q (w 0x27e14780030c5e 0xafa052c419115d 0x1cd4510809f0c3e 0xbbc17981e70c6e) (w 0x2ec12d828f0006 0xb7c1b540af8322 0x47e07b805f1102 0x1aa405181b304b9))))) (q (q (q (w 0x196445486b50dfa 0x19b410840a38ca2 0x24ac08c8b6106d6 0x47c05180ef0526) (w 0x5bc1478003015e 0x2ec28c80a507a2 0x28e052819304b6 0x1fb449e87f50a32)) (q (w 0x5e405d825b0fe2 0x1ea40a780a2815f 0x2ec12d87ad0f62 0xd8c11780af05fe) (w 0x2402c87f9015e 0xec04c80050876 0x182a051c4f1004a 0x10242cf83870de2))) (w 0x2be28c832b0d52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,1491011),(2,136904701583574),(3,14295474228),(4,136904701681881),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,15089945617330784911409),(15,8560320698774942154901),(16,1474612),(17,131956228079773),(18,16711999542),(21,5050884559675143507675616865042594),(22,633897843965317322347839201425),(23,15101075639),(24,136904298897601),(25,127008962437301),(26,1396198901975277621),(27,59243416400319521383055493),(29,16711999512),(30,1035947775090065607),(31,136905372270692),(32,534855084482612849236295213109),(33,886458763716739102561779728391),(34,13134568226422474448981),(35,1121513969188003924),(36,136904298528854),(37,972895729294188679),(39,963875879883816985),(40,1153042463839240349),(42,118758464233607),(44,136904701583444),(45,69823804943402543954854023),(48,8117414155484079988869),(49,75566055071188231870718099),(50,136349911621697),(51,9445813955009286176981),(58,1121514519010713748),(62,8855428046815751282836),(64,1013422626637553797),(65,8560158547195238596744),(66,918838238302544004),(68,4442283510990026319052137879928964),(70,123709488111769),(72,12886278241),(73,136903627440225),(74,8265114240752717185174),(76,16711999540),(77,1121512867729973332),(78,1116978476005171285),(79,65965008346695602301915336220285648900),(80,1966243),(81,136904701583457),(82,257522056684557133011378012180),(83,594281042514392541241344729220),(84,66196437080656958865965203),(86,108203030288100962167349295),(87,3791280508163504991587370580582574086198362132),(88,77380144848956864553672879),(89,136904298733721),(90,15638257893),(91,756690509506453525),(92,123155503644737),(94,136355549839465),(97,118761551274131),(101,1080963426908545158),(102,1080981019094589574),(110,117661972496408),(114,210014103363639),(115,16711999585),(116,136903627645081),(119,1396149973036507155),(120,1153042463839453346),(122,63472928983394701167930522031775735854),(124,2398346975800010866708),(126,1031444175731146949),(128,16644735063),(134,1080982120351064196),(136,131951194325124),(137,126037453485810467994304597),(138,959372835650085017),(141,7181353014),(147,7969700589106730508421),(153,304565289076457720656460890156),(156,8265100695865148883040),(158,1031424932129874068),(159,9445746394417134690449),(160,1153039165304528982),(161,122608030015634),(164,85772108308545),(166,8043703740382571544716),(170,7121267469051774681250),(171,123159665344608),(173,824256049930616982),(184,9445746397716005118097),(190,1008892084880941081),(191,999917329071923353),(192,123709488275589),(193,9445602261083559796881),(194,999917878962077875),(196,123154966773825),(197,16644751572),(202,1315106069726666756),(208,136902150922336),(209,1013431426489106600),(211,125358621130839),(212,1026919682631049348),(216,1121515609998917656),(222,65289927318511755197464628),(225,534855084482648918173072826518),(226,1153045214363582679),(227,1035923583082487942),(228,1035927981732978822),(231,963853893275656326),(232,9445602261082888216600),(233,8302030248547539886145),(240,1116985626589282441),(241,4169428086951623770150),(242,7221379674950059629081201264328756),(245,123709890871380),(247,8486470664936548933766),(249,108210962388052657274740804),(250,102266259734690),(251,61146779990770191806619569453269368848),(252,103366039601204),(253,1121522216397873300),(254,616559125119890432827868061748),(255,105016045478050),(256,981900731069595794),(257,100617461874836),(259,71637415128336662732808358),(261,1085491220153868433),(262,1013430875390967970),(264,13577312602188096593959),(265,1052357243690878499665100554287),(266,62129319952471),(267,1153054011127783612),(268,131956026753228),(269,123708011462813),(271,117661972529180),(273,614090803816416130059610931383),(274,15101239464),(278,117661972742198),(283,13577312605488242237457),(287,129757070459037),(288,4169450606049742061616),(289,1153054008711487650),(293,869296994543485073),(294,12953559092),(297,9187455935386055524416),(298,14363033768),(299,8302007728900404772999),(300,62871263900931769836355724),(302,32039670540121858879045636),(303,16644571161),(304,1878034033922203674),(305,126458937974886),(312,70126147123832480853303460),(314,136354543149262),(315,102762605791365006471888902),(316,8486430124843791212694),(317,12819284141),(318,136903493427353),(319,123709487775768),(320,1080990367291875392),(321,131956831748201),(328,1616826354777866278),(334,62129319977047),(338,14362673237),(339,8892344075504450142413),(341,123709488275604),(342,136905372475561),(344,125358688600164),(346,548888),(349,12953346100),(352,132504910045341),(353,8301958167859664355464),(354,16644243521),(356,6678505071188846551193),(357,69521425950599287018021011),(358,103915527094429),(360,126458200227942),(364,117661972824128),(368,7084410015749225414812),(370,1819512527936544812),(380,8265109703064537825376),(382,75566202636138020875944087),(391,8265096170272201564244),(393,272378244514550809818235854870),(394,6641530511650326749316),(395,8523368657784918974599),(396,881490686160090293602974588996),(397,193520556802128),(400,8302007728900404797575),(401,36876296250373396186456102),(403,1121528813736173783),(404,136904298946775),(406,10330933365181262250004),(407,115460385735011465050636398),(408,1335320),(411,8302025743849005637777),(413,125358554316997),(415,1026943875309674628),(416,1035913686403563617),(421,1153045214564909261),(423,136351656370261),(425,712759),(428,15436906723),(431,1616852743728062486),(432,15385052987366054330388),(433,136904701386921),(434,34155881083317010591031378),(436,29319919527918515213860884),(438,1567305453124878364),(439,15053020595190753755202),(441,923326993851793540),(443,9261089778303346426006),(444,932334193106534532),(446,100617462005910),(447,986377388634980484),(448,7584145495),(452,1080987062784229463),(454,123709353558040),(455,6896289168210393001981406527668228),(456,1153040266158547149),(458,8855473088854506528832),(459,72543814246061062355009672),(462,34156213174254881670037540),(463,131957302001805),(466,1477237858758156356),(467,131955623329879),(468,15237519568823499931710),(469,15033761857),(471,7121267466852751392918),(472,129661352860747545828704270),(477,1013430327178879126),(484,8855513612460160688273),(486,123156577132569),(489,75263823593770421912248452),(490,12147990675),(496,5839167543),(499,15034212557),(503,118209782268051),(510,8117526774611486359576),(518,13577312605488040910865),(522,4169428086951623835713),(523,954846144130785364),(552,16644276249),(556,126035018123768025208995866),(568,1616854395545960510),(607,77380144799411771899838671),(615,1121518367436087446),(619,123708011618473),(622,16644178017),(679,61146779990769587196180854342714753090),(687,1080994217999302828),(690,1612350795918622799),(773,1720442135448633391),(781,972877035583185029),(784,3514649),(789,3252517),(795,1783483730447679532),(798,1842030525603495980),(799,14942340130748496445506),(803,3416373),(806,136354073264332),(807,3383607),(812,3547447),(814,100617461932185),(815,824251650810216583),(819,3318109),(823,3481929),(827,92368775725188),(835,1117016417277452433),(836,3449173),(838,3514709),(844,3449189),(847,14094375442785053294686),(852,1531279404348096532),(853,1008886589873487968),(856,968374537145360519),(858,3416421),(860,3481957),(861,1080969474155085921),(863,3383655),(866,3481959),(867,16644833345),(869,106115154485396),(876,3481969),(879,3023129),(882,7822243731756700311687),(884,1080947483116970008),(885,1116993323170717828),(899,7896161312440799387797),(900,105562780737600),(908,1616859344019447902),(922,15385039467769401614361),(925,1612350795918647366),(931,136904768757973),(939,210014103412795),(942,1035946675980648595),(946,1153045214430691535),(947,959359089875525766),(954,1026939476591943827),(962,140751784026269),(965,13134550210374361849892),(970,72544293960510362747117716),(976,824258248953725061),(989,99516809453721),(1000,136905372737705),(1020,16712081639),(1021,1153027619761291439),(1027,103366241173637),(1030,1396151622304178198),(1032,8707854090377985540253),(1035,136349240836228),(1054,129757473153181),(1067,13208422760010325221414),(1072,104465887043734),(1075,210013029818430),(1076,279807698323500494243930701892),(1078,11363577188362450542617),(1080,16644276321),(1082,1720442135448969278),(1086,16644243553),(1087,972894631594533017),(1092,3383679),(1097,141303955062848),(1099,8302025742199402438809),(1103,3137889),(1105,15200626083974682902576),(1108,3416405),(1113,1153058958325850293),(1116,7859069666459330330756),(1122,8855126288044705611828),(1123,262470492037476332793191841836),(1124,136905372467264),(1126,117110606307475),(1127,990910129817165977),(1128,3449161),(1131,1153058958325751965),(1133,1720437186975481918),(1136,1153058409174204585),(1140,2924885),(1144,869295345141883030),(1148,210013231210558),(1150,123709756727450),(1153,15384967400829514850324),(1156,140750441808029),(1157,1396151622304153638),(1159,257522057164172478927826354196),(1160,972863841443577989),(1162,12544240884268098887705),(1163,16712081577),(1164,103915996954786),(1165,136904768675993),(1166,1387141674270367780),(1167,100617461989524),(1169,105563317608472),(1177,12101573076292473487368),(1178,100617461932165),(1179,1396151622304178214),(1182,1026926273861558336),(1184,1153058409375523029),(1188,1531279404817883218),(1189,810733705034899477),(1195,968391031027835033),(1196,1531305793096949828),(1197,103366375415972),(1202,14610298737421724516418),(1205,105564391350297),(1208,105563586043929),(1209,16712007873),(1210,1080969471202172953),(1218,954868680629059609),(1221,136904768676053),(1223,7674638263315883761806),(1224,8449599696438547349637),(1226,136904768659609),(1228,16711950549),(1229,7822122132367738052740),(1230,140754200305879),(1231,140749636509869),(1232,761194658957279365),(1233,34156213156235533949059120),(1236,12886466733),(1239,136904298913985),(1240,1117010917370028164),(1246,109413689344135),(1252,972895729294188680),(1257,9445818456959042117839),(1259,118757524684933),(1263,102768140246985460593344580),(1269,124807187701924),(1273,105565935607982),(1274,1031423832416747653),(1276,100617462079638),(1278,13208364209916567396390),(1281,945894395627069972385255710814),(1283,1032498818955718821412696924228),(1287,104465887043719),(1290,1013428677710069908),(1291,106115557081250),(1292,136354945851492),(1296,14647012062339038109700),(1298,1116998822943662096),(1300,210014103674935),(1301,972894631594729629),(1304,6494033123002691993736),(1307,170427993727001),(1309,995408777883877400),(1312,1720442135247331383),(1316,972895727079120967),(1318,210014103388219),(1324,7261652348774667755357265938145318),(1329,14942340134597927993410),(1330,1121517267924459668),(1334,2398346975800010866710),(1345,119859250946199),(1346,140754200223897),(1347,846776247694631065),(1348,16711950552),(1349,1013416031178473620),(1352,16711950489),(1353,1153058959735431388),(1358,972895729294188692),(1365,123709488275652),(1366,16711876801),(1368,16712081624),(1372,118757524668551),(1380,972895731307823254),(1381,959366237707739270),(1382,16712081637),(1387,136903627808961),(1389,272378244514564324466885181462),(1390,9445602263833949520017),(1391,14130714927699797540944),(1393,12101573076290526978065),(1396,1531279404817883156),(1400,990910679573217413),(1402,16711950551),(1418,119311306506264),(1422,972895731106570390),(1425,1121520016569286804),(1432,238047958835225),(1433,1153058409979617496),(1434,9187559531922454118424),(1435,999917878962176135),(1438,1121528813937500375),(1439,3800484196078684782614),(1440,136904768757975),(1441,1085495068914892964),(1445,118211795460249),(1448,968373436022988947),(1449,1116979029519540358),(1454,62129319837763),(1456,30830043577577798159613956),(1459,136904298913945),(1460,123160269398222),(1461,1013428127954018457),(1462,116010624778388),(1465,140754200338601),(1470,34156213156237184156024880),(1471,13577312605488242499632),(1472,136904567357609),(1478,954848886466486293),(1489,118757524660360),(1494,972894627769155717),(1496,1153027619761234082),(1502,869295345343234198),(1507,119860593524904),(1509,8264952076524132671509),(1510,13134550211474074664996),(1516,1031427681043259561),(1518,9445602261084029599901),(1521,6678405983748827086872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28842e383cf12c9 0x203430583a50422 0x222433786d91216 0x1a3c342868b0cb2) (w 0x64c1478003015e 0x2ec28c832b014a 0x2be174816d04b6 0x17c32b86210239)) (q (w 0xc510809f101a 0x17e05d825b051e 0x259445483e90d51 0x179c1e783cb0dea) (w 0x18dc2b580af1346 0xa3c00182b90602 0x2ec052819105d2 0x27e195851904b6))) (q (q (w 0x203407780f716c1 0x3e432882331216 0xba402f809f0e6a 0x2941b181930fd6) (w 0x20fc19585190f4e 0x1fe405188371076 0xc27880590176 0x9404c825b051e)) (q (w 0x24002843f0076 0x261f8802a800b 0x862002c0050b7d 0x1bf2012c47d0916) (w 0x58c449402b9662 0x16073803b000a 0x8d42a581910739 0x16616780208077)))) (q (q (q (w 0x1e9202fc1650e39 0x26626a81a715ae 0x26412a8a8500bd 0xfe01f87a70bf2) (w 0x402440999332 0xfe04c87a3007e 0x1260d180fd0825 0xc42fd899d04a9)) (q (w 0x594221871c8063 0x143d5829d0f4a 0xfc3d880310f4e 0xccc0c9890e8063) (w 0xae0158a28807f 0x82018c0311559 0x37c45c4099900e 0x1eac00287b2813f))) (q (q (w 0x29607080208147 0x242057c3db054d 0x34c01040918062 0x386430802081a7) (w 0x82073c2690041 0xa1401040ef832e 0x3e6144802081ef 0x8206dc0db0041)) (q (w 0xa3401040fd8516 0x3ae13980ea8233 0x82063c0c70041 0x35c01040cf819e) (w 0x38e071802081af 0x8208fc19b0041 0x99c010412184ca 0x51e0ce80208277))))) (q (q (q (q (w 0x820a7c2730351 0xb6c010417b85ba 0x64e46b8020831b 0x820cbc95b0041) (w 0x247c010419b926a 0x67e4ab8020833b 0x820d1c9df0041 0x246401041a5933e)) (q (w 0x6ce4fc80208353 0x820e0c9f50041 0x28ac01041d993d6 0x7c63d0802083cf) (w 0x82104ca070041 0x1dd4010421d8d96 0x8ae56580208453 0x82117ca0f0041))) (q (q (w 0x225c01042459166 0x9965a880208493 0x82133cb6b0041 0x233c010413d827a) (w 0x9be543802084d3 0x8208ac1150041 0x1e1401042858c36 0xa2632e8020850f)) (q (w 0x2f2a101c2030041 0x9cc4a5428b84e6 0xa4e5f18020851b 0x8214acbd90041) (w 0x2a2c01042a189ae 0x1f603e80208547 0x82153c2c90041 0xf5401042a98f76)))) (q (q (q (w 0xae613982e08567 0xc52103c273040d 0x2334010427384e6 0x32e0658020857f) (w 0x82019c0330041 0x2db401042c986fa 0x90e1218020859f 0x82138c2710041)) (q (w 0x1440f40218226 0xd4c40c4113904e 0xb6e1a7883485ab 0x245201bc0d1006d) (w 0x151c231804511d2 0x1d3216ec5d90bb6 0xb7e3bd821b02b2 0x1932170c5b503f1))) (q (q (w 0x3644c842eb8726 0xbbe12681f881b3 0x6ac2b082070b2d 0x3fc59f420795b6) (w 0x128417a81e285e7 0xf7403f825883c7 0x22c0e1864d00ee 0x11041dd812d163a)) (q (w 0x7b40f483f90f2e 0x42c40b826d177a 0x4a45a9887080ff 0x70e085807f1082) (w 0x7a404582eb131d 0xed41e1898e8117 0x54c0458351086e 0x48c03b80a900f6)))))) (q (q (q (q (q (w 0x1de40b83f90216 0xb4c03b8b530249 0x1fc420815f0eb6 0x7a41f781c70386) (w 0x42c40b826d177a 0x1dc0b48a2480ef 0x1fc4208bbd03da 0x1de085881704da)) (q (w 0x2d4c092807309b9 0x210403b815f0eb6 0x1eca03bc10b00fe 0xffc0a280eb0cbe) (w 0x2894518407b801e 0x14ba03fc1ed0e2a 0x14c2c983c90446 0x81438a807f012e))) (q (q (w 0x20c0ea81690332 0x16cc13583af02b6 0x23c40dd81e117ba 0x1ec3ad87b30d62) (w 0x3c02584411082 0x3e085879700ee 0x210443889a10f65 0x3c08589d70882)) (q (w 0x3e00087e1106a 0x1de4e982750991 0x4ca03dca911069 0xf3c4448875149a) (w 0x1acc11982350796 0xcac022824110d2 0x1fe2b18515099a 0x195419186c510ad)))) (q (q (q (w 0x20e17489370ac6 0x1ec045c16b1051 0x1ae45e640978fd2 0x1dec2f78bb08153) (w 0x1d32075c097106a 0x1dec231846b00a2 0x12e444f8a2880a3 0x56e250856302a7)) (q (w 0x6c441983d100a2 0x1f5455685ef122e 0x14416811701d6 0x25c41a807b1052) (w 0x6a40cb40518f4a 0x6660bd826e81d7 0x6c61fa83f30401 0x2c62e980b10351))) (q (q (w 0x1eca0e1c3530fc1 0x9cc3ae40918122 0x27c11587670cee 0xfc40028b230302) (w 0x1e9a04fc7b30876 0x27e04f81c78122 0x1e9c19483210091 0x1ecc21d83f10122)) (q (w 0x42402f4049813e 0x1d1c1a187a70866 0x1243d48531082a 0x1e7400287ab0f62) (w 0x27c59b84930062 0x2ac41f887b30876 0x1ec2024c7b30876 0x69c14e805f959a))))) (q (q (q (q (w 0x1ecc3d280050f56 0x12611287a70092 0x24621f82150f49 0xeaa04fc0310f65) (w 0x43d2871d16ce 0x1cfa0d3c0490f46 0x17b4048802d02da 0x69c0ba87050afa)) (q (w 0x27c3ce87a50f66 0xf3402487a30002 0x27c3ce87b3034e 0xb605187b300be) (w 0x130a02fc04904a9 0x1e9c3d9843f0bda 0xb601684930942 0x24625284ab06dd))) (q (q (w 0xb6024802d04a9 0x1243d18b670549 0xcb436f8236813f 0x10d409f80ed0e0a) (w 0xc43ce803d178e 0x143d585630506 0x10fc1a584c70f62 0x1e8c15283290bda)) (q (w 0xc9c152403d8092 0x27c38e80b7007a 0x2cca01ec0490f46 0x27e01684bd0976) (w 0x1ec402f84af03a5 0x1e74016845b013e 0xf63d9803d0062 0xf202fc03904ed)))) (q (q (q (w 0xb60e3802d0912 0x25aa01ec0590231 0x14c448d871d0062 0x1ecc016857d000a) (w 0xc45a087a68063 0xb42be80050a62 0x24c3d9402d8f66 0x1662fb899c8063)) (q (w 0xc43d3802d0f62 0x1243d182a50f66 0xc6000807a805b 0x1d92024c23b0059) (w 0x20d2049c5f50906 0x111421c809f86a6 0x9fc06e40938126 0x238401640a38126))) (q (q (w 0x2340d0818a816f 0x28e04984b50146 0x1d6c38a848902e1 0x62c257815902c2) (w 0x4fe05180930bea 0x5c60008af505bd 0x86c10f81590145 0x24c0b8877715ea)) (q (w 0x1caa049c0a3027e 0x114203dc07b05be 0x1ea051c7970436 0x12b4326413f86a6) (w 0x1c54160820b02e3 0x24c0ac81610eb6 0x16409f808d0e72 0xa343944059827e))))))) (q (q (q (q (q (q (w 0x28c39c413f971a 0xb0c2af40a39332 0x172c10c4175873e 0x9ec0ba855b0bb6) (w 0xb5c08e830d00ba 0x1d6c310824f107a 0x56401686570e2a 0x2ec0798a3702c2)) (q (w 0x17d41478275104e 0x26bc05180590126 0x416f40f384fe 0xb5405180f301ba) (w 0x832051c0f30146 0xc40f580590142 0x3ce04980a3011a 0x28c04680b30315))) (q (q (w 0x285406480888167 0x21410c81b10496 0x132406c839107c6 0x285c059844700ce) (w 0x7ac07982c705ae 0x284051808d0062 0x1662fa809300b2 0xaec15180db05a9)) (q (w 0xc602c808d0062 0x16601680590541 0x462042c0e705dd 0x2dcc0164089823e) (w 0x245c03f88328127 0x1d3424485df0a8e 0x266440c882f02da 0xb9c147800306a6)))) (q (q (q (w 0xb4402c899905b2 0x372051c999000a 0x266415880a31522 0x82418c81a28147) (w 0x2ce35a88a90656 0x1ce206cc0a30315 0x120c2ed85ad0492 0x1d6a06cc0a301b2)) (q (w 0x1643fb828702da 0x28c0c580d90146 0x28c2f6809e8147 0x28e1c680dc813f) (w 0x1d6c06cc999043d 0x3cc0b680a281e7 0x1fda051c09f02f6 0x28c3f380f39332))) (q (q (w 0x1fa2051c0590002 0x1d34395805902da 0x25c04f817b0146 0xb6204fc35300b2) (w 0x58c39540a381e6 0x28c1a98059012e 0x12a420a409780b2 0x158c18982148147)) (q (w 0x1c6439d40f381f6 0x1454054868a81f7 0x205a054cae90656 0x23c016806f00d2) (w 0x4f4016408f8462 0x4f62f78738823b 0x1cb20b0c9170059 0x4f609e802f03a2))))) (q (q (q (q (w 0xb20bac29d0e6d 0xa5401641a18a52 0x11628a80448347 0x1242039c0730059) (w 0x1e920d3c37106f6 0x5bc3a641b1922e 0x71e4cc80071052 0x13a0e8c0510e56)) (q (w 0x1cac414844f155a 0xbf2027c1d100a2 0x1f540d481b30242 0x20ac1ac809705ba) (w 0x11e45b985170e9a 0x74440c804f0912 0x1cac002882d0ef6 0xb40d8883300a2))) (q (q (w 0x1fa40b6874c809f 0x1cac02782450326 0x1c1c0ce404f80a2 0x6340bd818f06ee) (w 0x1bd435a80b30f16 0x113c04b87d510ea 0x20ac26681d11032 0x16f45b985bf0a22)) (q (w 0x1dec171804f0b8a 0x20cc0288005105a 0x3aa027c02d0362 0x48414d81b5039a) (w 0x27c22740b38b7a 0x1f540288b730b7e 0x1dec016804f0166 0x13e028872b038e)))) (q (q (q (w 0x38204fcadf0bc5 0x22a059c22f039e 0x13c2f787e90bda 0x22e2f78140809f) (w 0x1cac045802b0fa9 0x6c4419856300a2 0x20a40278005105a 0x58c3f4402b80f6)) (q (w 0xae028872b0056 0x462027c1150059 0xb2045c0d7049a 0x22e04580eb823e) (w 0xb208fc1df0059 0x3bc01640898112 0x1aac063808481df 0x2160458051011a))) (q (q (w 0x4b4035c06b0059 0x506295802c8117 0x21020c9c1bf0059 0x16a0cec05101d2) (w 0x51c016405b8b62 0x674220808a8363 0x21602880850212 0x3e201ec0d30079)) (q (w 0x90a045c0c701ce 0x34c03e419d8be6 0x6fe2218b8080fb 0xf60a3803d10e1) (w 0x212c01086a70635 0x209c42e83d1007a 0x21408a824d01d2 0x1f43ad403d80a2)))))) (q (q (q (q (q (w 0x454074882708d6 0x214028803d08c6 0xab43cb819c807b 0x42c0d9403d807a) (w 0x414084881680fb 0x1a2434c81e4810b 0xf601e802c822b 0xb20a3c1d50059)) (q (w 0x35c04441b98372 0x13417084328113 0x7e2026c1090256 0x401e41c78b5e) (w 0x73e24e881a839b 0x13c01e830f0225 0x2092027c03d0002 0x4027885d04fa))) (q (q (w 0x2e04016404f807a 0x74e16d882683a3 0x4640c382a3009d 0x4bc0148110809f) (w 0x61c0ce40299572 0xb2027c119009e 0x9340274187855a 0xbc01887d2809f)) (q (w 0x13c06d803d0002 0xa740ce88c48063 0x36c40d81170662 0x401e8031009e) (w 0x13c06d8113007a 0xe0441c4031839a 0x13e0df802c807b 0x110c00281050eb9)))) (q (q (q (w 0x40748050833b 0x3a414e8050837f 0x1f4c02c881b0226 0x7360df827d0136) (w 0x73c07f820705e5 0x1454016852d04a2 0xd24566881d099a 0x16440d81cd104a)) (q (w 0x9f4089809b0fa6 0xc407480510bde 0x76c01640e9837e 0x6fe084812c81ff) (w 0x1c5a0e6c51710a5 0x2e20e7c15d02c6 0x5f439641d582d6 0x57400c41db8292))) (q (q (w 0x87a0efc0d7018e 0x786223844102ba 0x59c00c806d0e01 0x2ae4097810302ba) (w 0x15416440198252 0x6406d81df0dca 0x1aaa00cc28903c2 0x5ac0c4405582d6)) (q (w 0x5ac0f887a68313 0x41c081805501ae 0x1ac401640558032 0x34c03981248207) (w 0x5740b581890e9e 0x40a00cc01900aa 0x640ea40558242 0x141c087308207))))) (q (q (q (q (w 0x43414981f083bf 0x1cdc0ef872b021e 0xb140b1802d0fa2 0x40e08181450032) (w 0xa4c087c1bb0059 0x640908203053e 0x40e0b18103028a 0x73a0cbc0ef032d)) (q (w 0x53200cc0190206 0x245c3cb410386ea 0x6ee296802c829b 0x536016814d0221) (w 0xdfc08881610c99 0x73e0a6837906e6 0xda00ac0150299 0x2bd406c403780da))) (q (q (w 0x366090815480db 0x29a0a6c3f90595 0x30401f40a18142 0x29e2ea80b0807f) (w 0xb2058c537071d 0x93c01640c1848e 0x77e128802c82ab 0xb20f0c23d0059)) (q (w 0x1bc016407180e2 0x1a6034802c80df 0xb20dac1b50059 0x72c01641b7836e) (w 0x75e0eb802c8397 0x1fba016c1dd0059 0x776002873101d2 0x1e401b81030675)))) (q (q (q (w 0x5c201bc085020a 0x70c41a4079895e 0x134405a84ec8207 0x4b408381ce82e3) (w 0x3140e741079746 0x42c54e89d70096 0x6fe03581be83cb 0xfc45648b1d04f1)) (q (w 0x7ae039812c83d3 0xf4a0f6c0c9039d 0x5044c541f181be 0x7a608581e883f3) (w 0x8060a08045106d 0xcbc24981ab14b1 0x158c35f88891406 0x236c52483a88407))) (q (q (w 0xce40cf42059112 0xd5402d8094833f 0x35c0e0405b862e 0x3e60d880f8812b) (w 0x28a083cbad020d 0x11c439d40a38692 0x2b2426783430926 0x15c02087d68383)) (q (w 0x8a407380f880af 0x3a405187ea81f3 0x74441b80051072 0x206c4ca81bb107e) (w 0x1ac09c40a38002 0x265209cc129025a 0x440d42078282 0x47c0e480fe8417)))))))) (q (q (q (q (q (q (q (w 0x28c224820a8393 0xe22105c8410147 0x836002883902c2 0x75e14d81ff03ad) (w 0x520efc1df1211 0x73a005c00b0022 0x360068013002e 0x12fa008c48508f2)) (q (w 0xbc3e94013895e 0x2d0a00ac7e700b2 0x1c40e74017842e 0x6340cb421580d6) (w 0x65e1058828831b 0x51a00ec01d06dd 0x1cb20ffc29903fe 0x4ec07b4197832e))) (q (q (w 0x4ec0738142842f 0x7e0ec801e81cf 0x6f2070c10b01c1 0x9a406d85d3009a) (w 0x1bc088413b887a 0x10f40f4406980d2 0x44623e800c80df 0x50e118805d028d)) (q (w 0x6f60b5815f0e89 0x77a0ecc0d1039d 0xe40e741df8be6 0x4f4390403984ee) (w 0x16bc2ee413d8e46 0x866131883883d3 0x6ec4a08b3d1035 0x2bd441b41bb8bd6)))) (q (q (q (w 0x70408680568437 0x20fc2b1803b05ca 0x7e457a821b1076 0x10ec5328af1019a) (w 0x15e002821907e2 0x6ec02b8af51035 0x5ac231836d0cce 0xd41024057828a)) (q (w 0x204201ac2e90c9e 0x1c3c0a381e10182 0x1b4c3c5840d031e 0x20c01a81ab0d66) (w 0x1fc2a389c90fae 0x158c0ce821505da 0x13c41b84cd0a26 0x200441f80b90886))) (q (q (w 0x58400282191076 0x2c231816b00ae 0x4240ec405795ea 0x15c57a81da8173) (w 0xbe422181388183 0x110c40d83f115e2 0xb9418140cd95ea 0x7cc3ab863f003a)) (q (w 0x199433586c10dea 0xec19585631206 0x20fc28884cd0ac6 0x13c55885c1106e) (w 0x2fc233846d057a 0x1441d88390e9e 0x2bd408b82b50886 0x118c02b80c1019a))))) (q (q (q (q (w 0x15e162803b82d6 0x1dc26183db00f1 0x210402b84410be2 0x1de01d846302d6) (w 0x204042844103d5 0x15c0b5884100f2 0x59c38a40798076 0x1e601d80790103)) (q (w 0xd40a5808f1145 0x10d409480530ac6 0x2140e78853039a 0x14e3f0885d0142) (w 0x18ac01b84d50329 0x98448e8637031e 0x83c32882350c8e 0xadc166880d14da))) (q (q (w 0x344093806101da 0x4c43f080530036 0x172c47e89c900c6 0xcdc34383dd00e6) (w 0x13041e3885d10b2 0x20400584411696 0x2104231807900ee 0x6e01d805702d6)) (q (w 0x3201bc9a90571 0x17c405781c50026 0x4e0ae875a801b 0x1c8a00dc03b0036) (w 0x2ab401dc7eb02ca 0x24a029c01b0876 0x5bc3a540578bde 0x1de2b1809e80c7)))) (q (q (q (w 0x2b74374832b10d1 0x15c39784cd0a26 0x176c2ef85cd0a8e 0x158c235871705ae) (w 0x59439887290e6e 0xec2f7800508c6 0x2c00d816100a6 0x2c2f780f080f3)) (q (w 0x285c02487fa8103 0x12600585ef0102 0x10c2b280b10401 0x194436086b90d1a) (w 0x21b439a86490c96 0x96c01f8081056e 0x20dc26680490fae 0x20fc2de85110282))) (q (q (w 0x1cb441c881b0516 0x14c01d85ef00f2 0x584002801b08c6 0x10e43e88408077) (w 0xbc3f0403b8076 0x14e3fb802f80b2 0xec57a803b0036 0x1e621f81d08077)) (q (w 0xff457881bf03d9 0x107441383f1162a 0x64c5a9408f822e 0x554042802d024a) (w 0x2d426e806100e6 0x23c235875b05ae 0x118c00d87f70076 0xec40438396813f)))))) (q (q (q (q (q (w 0x1cc2a783a1068e 0x1bec11887150db2 0x28a45be81690df2 0xf4408b82b505ea) (w 0x2104250885d0ac6 0x27c42981cd001e 0x11a4232885d09aa 0x1fdc4208463011e)) (q (w 0xb2043c03b0036 0x6ac118871500e6 0xbd40f18b7d02d2 0x3c016c5630942) (w 0x23c42e88530a5e 0x6c3fb884108c6 0xec04380bd1096 0x1bdc4688932813f))) (q (q (w 0x171409285e500ba 0xabc2ee823f1506 0x51a02ec1510f2a 0x2d4c091814f0326) (w 0xc1c13d805d01a2 0x128405e82d710ba 0x1740aa84dc80bb 0xa3c425832b05ea)) (q (w 0x23c235875b001e 0xec00d87f708c6 0x1764208087013e 0x2174429852f0059) (w 0x16a016c0bd1096 0x2d4c042806b0326 0x1c4042405b81a2 0xb402d8129025e)))) (q (q (q (w 0x1740f287e1010e 0x118c047846b0eb6 0x23a016c8410076 0xb423181df013a) (w 0x210400d87f70076 0x4a40828214805b 0xb202dc03b025e 0x6c3fb803b011a)) (q (w 0x11ac00487e6805b 0x13c3f5844308c6 0x6c01d802d01d2 0x2e409640098016) (w 0x1d140ce821500b6 0x3a400d84430012 0xb457a803b005a 0x6e0b7875a8013))) (q (q (w 0xb63fb802f0085 0x6a201dc00b03e9 0x2c1bc40438016 0x17600582a680b7) (w 0x60a043c00b01e1 0x2c06c408f8016 0x27e00580a6813b 0x7fa050c00b03e1)) (q (w 0x2c0eb40a78016 0xb6162802c8017 0x1fda057c8711081 0x2bc009802d011a) (w 0x2c5402581ee8027 0x54a025c117083a 0xf44004808d8942 0x214c42e85631082))))) (q (q (q (q (w 0x12c0078826815f 0x1fdc01680af0fc2 0x2d4a025c84102d6 0x17e42c80ab00be) (w 0x4b409480c50429 0x21410a8910815f 0x4a057c0af020a 0x2bc00940b183be)) (q (w 0x2c43fb40af805a 0x210402580b182d6 0x2e622080ae8097 0x1422025c02d0096) (w 0x134405a84ef0396 0xd94201884b064a 0x222402f8867024a 0x1a942b085691152))) (q (q (w 0x12e417a808d0d4e 0x12c00484a1001e 0x4c3fb885d07a2 0xb4057843d104e) (w 0x2864287400f9082 0xa5c43381ab06ca 0x1ab435286591112 0xbd404684b90ac2)) (q (w 0x10ac3f084a104b6 0x2400780ed0216 0x210442e83d10096 0xb4057843d104e) (w 0x2102007c84102d6 0xb405c800f0162 0x4e0318728801f 0x12e397816f0ea1)))) (q (q (q (w 0x158c022821301e9 0x196435f88890d72 0x1a2c24f84970682 0x2ba41b4868f0d0a) (w 0x4fc00983d10656 0x4e147800304b6 0x4c39b816f0eb1 0x6ac0a140138096)) (q (w 0x27f44998587031e 0x19bc36c85630152 0x1a1434583410d7e 0x1161e8832b15d2) (w 0x1d3a009c0050025 0x4e009872d02b2 0x1cba025c1650e51 0x59439b405f82ca))) (q (q (w 0x12c02f804500c7 0x1a40a34045827e 0x6ac387818f02aa 0x5344fe8ae30f16) (w 0x2da435f866f0d72 0x124342868b034e 0x24541958563099a 0x20fc3a788370fae)) (q (w 0x114396881b1072 0x24c21f843b000a 0x4c2f785bd0a22 0x17bc04985bd0a22) (w 0x1c8a009c43b087e 0x4c129804592e2 0x56c3984013883a 0x12603183d102ca))))))) (q (q (q (q (q (q (w 0x1402481650279 0x12e07281f68093 0x161c32182110471 0x1afc36c8a6313fa) (w 0x23c38740698a92 0x19bc51b8ae30fae 0x1024347868b0cb2 0x145c04988370656)) (q (w 0x20e441f88930176 0x12439687eb1036 0x4c21f843b000a 0x1260aa83108027) (w 0x4c007843f03a9 0x3a009c00f0012 0x1fba047c013155a 0x3a057c00502f2))) (q (q (w 0xba403b40b183a2 0x14dc29e811b0fe2 0x37c19f841280ef 0x25c403a848d0142) (w 0x2c44c283f1096a 0x1d60478013001e 0x64434280690d15 0x2a4574836910d2)) (q (w 0x1fb449e8177099a 0xf442b18b5d02f2 0x1d40e880bb0a2e 0x10741e8851700ee) (w 0x3c009808f015e 0x1a604789750012 0x1a6034808f1245 0xd0c076835f0e75)))) (q (q (q (w 0xfc417480410382 0x7543f540418ac6 0x4c0348aad1512 0x5ac0ee4013801e) (w 0x157c0f44069822e 0x944d483e7006e 0x5fc5648b1d137a 0x21fc085806f03de)) (q (w 0x5cc3ac402587e2 0x5ac04687cc806f 0xf4407480690ac6 0x67410a84431392) (w 0x1a600780130012 0x3a4034816b0fe9 0x1f5a034c00f0026 0x20e422180250082))) (q (q (w 0x13c41b883f000a 0x3ea012c0e90fd6 0x9742cf83a5068e 0x1a140d785491292) (w 0x20c01f807f0cd2 0x145c12d82e9006a 0x256201ac32b099a 0x42c101812b0d0a)) (q (w 0x206c19580350fae 0x1fac41b8517004a 0x1a441d8839107e 0x3a422180050012) (w 0x8540278117056a 0x260078013033a 0x22012c09b0fa5 0x26009800f16ce))))) (q (q (q (q (w 0x4e02d81091639 0x2600781610011 0x1f82007c38110a5 0x1bac0924035812e) (w 0xb5c246807300c2 0x1f843ad871501aa 0xb41a9815f02d2 0x1fdc00488350316)) (q (w 0x24081403f82d6 0x3241fa8a148083 0x111c083405b842a 0xb401f88410082) (w 0xfc420844700b6 0x2441a8101005a 0x1d6414e8752805b 0xf601e883e807f))) (q (q (w 0x82c074816b0729 0x106028802d000a 0xfc0b781750681 0xb400280090056) (w 0x14004802b007a 0xf60048041005a 0x10601680090055 0x16e39480e90fcd)) (q (w 0x10400089990029 0x1caa020c02d007a 0x3a439b406180a2 0x5b402040698fea) (w 0x1be4cc80468083 0x25c11640738002 0x24016899900eb 0x1cc0304077807a)))) (q (q (q (w 0xf403b802d0012 0x1b401640418082 0x20201ec041007a 0x1fbc020c2d7091a) (w 0xe04015406d800a 0xe543f5406d80da 0xb4036803c80ef 0x59402d406d8012)) (q (w 0xac000806d1036 0x209202dc009005a 0xf402d87f50082 0x24016802b0002) (w 0x140b588388083 0x16c14e820c80b7 0x24016802b0082 0x1040bc883e80b7))) (q (q (w 0x854097404180b6 0x1cdc59a80c301aa 0xf402d88250082 0x24016802b0002) (w 0x17b405b80668083 0x104016805b888a 0x145c07987d280cf 0x864412801500de)) (q (w 0x10401e8005096a 0xb4015800100ce 0x25c01240158012 0x10400a805b01ba) (w 0xb4004802b0002 0x5602387d28013 0x2600481610059 0x9654985ab1685)))))) (q (q (q (q (q (w 0x1fa2016c00100c1 0x68400b403d80f6 0x1062458110802f 0x4a023c2f11499) (w 0xfc421e80db01f2 0x9a40208009033e 0x4ec54240138012 0xaa403240418012)) (q (w 0x92202dc0090362 0x81c02d88410906 0x2406d81b1059e 0x1a414e80a280cf) (w 0x1fdc46481fb03ba 0xc4009805100ce 0x4e004811701b6 0x5ec0f385b501f9))) (q (q (w 0x742033c009014a 0x10740098739162a 0x1b4003801a80db 0x95a036c00903f2) (w 0x2aac0678817066a 0x210415581810872 0x241f881f900da 0x17c40d0802480db)) (q (w 0x2172012c0090362 0x3e2418025001e 0x210400780330385 0x20d4009873902f2) (w 0x3e3fb800900da 0x21040d880670035 0xbc2298009005e 0x1b40098739001e)))) (q (q (q (w 0x65c5668174801f 0x4c00287311332 0xbe007806d0056 0x2cc02182270015) (w 0x6c409081a3023a 0xfa019c0090282 0x9c42e1403f82de 0x3cc3f58893049a)) (q (w 0x20fc41c87d70a2e 0x2b340038033007e 0x1400981b10282 0x2664036802b005e) (w 0x722007c009001e 0xea009c1cf00e2 0x6940db8043042e 0x24035811f01fe))) (q (q (w 0x3fc0dc8042805f 0x73c00980710112 0xbe004808b005e 0xe2019c05b0e71) (w 0x2405580d7018e 0x16e0db80fe8073 0xcc39c80310fed 0x7c08c40338012)) (q (w 0xce0b28032803f 0x209448d800100a1 0x3c0a08acd0e6e 0xa140e740518066) (w 0x19e00480d31572 0x1fd2036cacd0065 0x144036817900ae 0x13c40c40518066))))) (q (q (q (q (w 0x1ca40078113053a 0x1460198051001e 0x7e004800f003d 0x12d40de81fd0311) (w 0x7a036c00905fe 0x1be00481b10282 0x3fc110805d0379 0x22c009806b023e)) (q (w 0xcc00281b10282 0x12d40ea82ff0012 0x144027802c80bb 0x34c014402d8066) (w 0x6f2014c0090552 0x1c22028c0090062 0x110c0ce805100ce 0x1c8a028c0090062))) (q (q (w 0x118c046405780ae 0x17bc1268563010e 0x19e004872303ba 0xcc02e802d00ad) (w 0x15e000802a805b 0x25c402ec00902f5 0xcc0a0806f12e6 0x2407b402d805a)) (q (w 0x1c600481188067 0x38a03dc009018d 0x2409040818012 0x236004824c8107) (w 0x10a047c0090335 0x240d940438012 0x28600482088137 0x262051c0090439)))) (q (q (q (w 0x2413240998012 0x2a600482b2814b 0xafa003c009000d 0x2404e40af8012) (w 0x2c60048266813b 0x34a010c0090041 0x2406540b38012 0x2e60048284816f)) (q (w 0x27a05dc0090331 0x240d8409f8012 0xc60048030817b 0x71a05fc0090229) (w 0x2402640c18012 0x30e00480ea809b 0x3ba00cc0090031 0x2403e40c58012))) (q (q (w 0x22e004808a80fb 0x472063c0090345 0x2404440c98012 0x32e004818c8113) (w 0x25202ac00900a9 0x2407040958012 0x2600480e6819b 0x4c021806b00b5)) (q (w 0x4e05e808b003e 0x2d401785d1003d 0x20fa00fc0bd02e2 0xbe0168841159a) (w 0x5c00883d7013d 0x68405e85f1004a 0x1e442e4011805e 0xe9a00bc011005e))))))))) (q (q (q (q (q (q (w 0x4400b8833001e 0xb402788408023 0x5f200bc02d0e5a 0xb4420806f00ba) (w 0x1bc4204017802e 0xb400b87eb011a 0x5c0168156802f 0x2540e74017801e)) (q (w 0xd0c21a81850212 0x178c249859d09f2 0x1afc444856311b6 0x2e404281ea804b) (w 0x9436982370e2a 0x13c009808b0a22 0x442b180bd0882 0x7c57a873910a6))) (q (q (w 0x2bd439c87f705d2 0x97a008c01700b2 0x5c03c801100b2 0x168414888568023) (w 0x4d413040138646 0xfa409b8458803f 0x962e384a508ce 0x74a017c0570315)) (q (w 0x24a008c00f0022 0x4600b80110bda 0x443eb80790fc1 0x44007822d005a) (w 0x10c0da800a8023 0x26c401380a68017 0x10c0da809b0536 0x32406380bd0106)))) (q (q (q (w 0x2f400540178022 0x5c0a080c70106 0x105c053400b8022 0x3c0da809b0536) (w 0x32406380bd0106 0x4406380430022 0x2c007802e8023 0x1b1c3fb400b8022)) (q (w 0xabc062803a801f 0x73c03d80a500e2 0x15402180118112 0x73a00bc07d019a) (w 0x154013c0a9011e 0x1544f98010805b 0x1c2008c07d019a 0xee0e7802f8186))) (q (q (w 0xbe0e78081005d 0x2645de80271335 0x20c02a80a30196 0xea013c08d0062) (w 0x2bc017403b816e 0x2104018887c805f 0x1c0a4400f801e 0x114007802b0082)) (q (w 0x3c01580070082 0x110c059804c808b 0x17401d805f009f 0x15600581610152) (w 0x1fb402a81730ea1 0xd8437a40558016 0x21d402cc0ab031e 0x7a42e280c10066))))) (q (q (q (q (w 0x7202dc5190bba 0x1bdc5bf875711f2 0x28ec05f83a10dae 0x151c2a4805b08c6) (w 0xf442b182e910d2 0x1cdc39085190656 0xc02e87290e66 0xb402a8179099a)) (q (w 0x2a40b0803b009e 0x114007802b00ba 0xc0b287308007 0x58401d804f000a) (w 0x3c015805d0152 0x30402c80328007 0x12dc2ee81e90d3e 0x2b4025401d88c6))) (q (q (w 0x8436086d50dea 0x21a42a38177003a 0x1fd426683d10ac6 0x1c8c140893d0f9a) (w 0xc3f887ef0fce 0xb402e803b009e 0x1540b080050152 0x2c007802b008a)) (q (w 0x58403680368007 0xc007802b0292 0x5bc0288722803b 0xac001801d0e8a) (w 0x13c01d4003801e 0x760ce816100ba 0x1bd41a3801f118d 0xce17488db082a)))) (q (q (q (w 0x18f400f86f5008d 0x7e2b180330122 0x16c15b8043041e 0x15242a3846308ce) (w 0xce174807f0a96 0x8140f986850071 0xbe433586c1009a 0x20ec04480a1039e)) (q (w 0x20dc19584cd0a32 0x1bd443a40378016 0x83c00f85c7004a 0xcc01b82b70086) (w 0xba403f85490a96 0x2c41d8801106e 0x7c00b87d6803f 0x67440d801d0e9e))) (q (q (w 0x1441c80410886 0x290200bc161107e 0xe8437a80e50266 0x16c23180230142) (w 0x151c2a4854b035a 0xcac174807f0026 0xb402e881b0fae 0x146441d8801000e)) (q (w 0x1441c8563106e 0x76c0058161107e 0xac00187eb002e 0xc40314003801e) (w 0x19c3904013907e 0x760468086802f 0xc417f8165002d 0x124387401787a2)))))) (q (q (q (q (w 0x118c010866b15c6 0xc4396808d003a 0x206c00588370656 0x9c2888013002e) (w 0x61c2f78ad712e6 0x3c0158003001e 0x1fdc00380648007 0x2e0018001104e)) (q (w 0x6d40878043005d 0x1c0b086ba801f 0x58441240138016 0x107400580570026) (w 0x1c00d40138006 0x4c00bc0310e72 0x6c08080028037 0xbfc0c380688037))) (q (q (w 0x61c003803e803b 0x209200ec01d000a 0x107400e844f1562 0x6c00183e10062) (w 0x32c04e401d8026 0x540c387df001e 0x4c00d841d00ae 0xa007c01d0006)) (q (w 0x15f40b5800500ee 0x44a005c00f0016 0x5c0054013853a 0xa740038340802b) (w 0xc00a80050062 0x4a002c00b001e 0x1400780030002 0xc10688408003)))) (q (q (q (w 0x240a840018002 0x2cc0548029001a 0x1104244805d0176 0x1605880968007) (w 0x1403a80030eb5 0xc3a140058002 0x439c80050faa 0x44030400382ba)) (q (w 0xe39c800305fe 0x40018af500c1 0x14c000400382c6 0xc01e8af50006) (w 0x266401a40038002 0x160008003083a 0xc20e80750001 0x640294005800a))) (w 0x2003c001000a 0x1c001841d00e6 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h79 h92 h100 h122 h123 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),Z2135,Z3318⟩,⟨Z291,(R (R Z1314 u28 28) u58 58),Z2366,Z3680⟩,⟨Z532,(R u16 Z1620 16),Z2630,Z3896⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2863,Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨(R u65 Z441 65),(R (R Z1392 u92 92) u123 123),(R u63 (R u15 Z2392 15) 63),Z3747⟩,⟨Z600,(R u101 (R u65 Z1703 65) 101),Z2678,Z3924⟩,⟨Z927,Z1958,(R u57 Z2925 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4138 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1216,Z2256,Z3546⟩,⟨Z479,(R Z1525 u62 62),(R Z2483 u80 80),Z3786⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1762 u100 100),(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨Z980,(R u101 Z1998 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4041⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1248 57),Z2325,Z3613⟩,⟨Z504,Z1547,(R Z2566 u58 58),Z3833⟩,⟨(R u16 (R u15 Z782 15) 16),(R u36 Z1828 36),Z2806,Z3983⟩,⟨(R u21 Z1044 21),(R Z2058 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨Z332,(R (R Z1338 u92 92) u122 122),(R u126 Z2371 126),Z3710⟩,⟨Z547,(R Z1654 u92 92),(R Z2642 u123 123),Z3903⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R Z2885 u64 64),Z4005⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2201,Z3488⟩,⟨Z455,(R u85 Z1475 85),(R u63 (R u15 Z2401 15) 63),Z3762⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z1724 36),Z2686,Z3929⟩,⟨Z934,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1221,Z2265,Z3568⟩,⟨Z489,Z1532,(R Z2487 u80 80),Z3792⟩,⟨(R u16 Z687 16),(R u36 Z1773 36),Z2765,Z3948⟩,⟨Z988,(R u36 Z2016 36),(R u63 (R u57 Z3118 57) 63),Z4046⟩⟩,⟨⟨Z173,(R u121 Z1271 121),Z2340,Z3652⟩,⟨Z509,(R u63 Z1560 63),Z2586,Z3861⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R u36 Z1843 36) u44 44),(R u63 Z2814 63),Z3987⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),(R u63 (R Z3237 u59 59) 63),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2158,Z3337⟩,⟨(R Z401 u80 80),(R (R Z1363 u28 28) u59 59),Z2377,Z3716⟩,⟨(R Z559 u79 79),(R (R Z1658 u80 80) u92 92),Z2647,Z3911⟩,⟨Z901,(R u101 Z1932 101),Z2901,Z4009⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R Z2219 u123 123),Z3505⟩,⟨Z466,(R u85 Z1488 85),(R (R Z2432 u79 79) u127 127),Z3769⟩,⟨Z618,Z1729,(R Z2696 u100 100),Z3933⟩,⟨(R Z957 u20 20),Z1983,(R u121 Z2942 121),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1226,(R Z2273 u100 100),Z3574⟩,⟨Z496,(R u126 Z1539 126),(R u121 Z2516 121),Z3823⟩,⟨(R Z720 u80 80),Z1808,(R u126 Z2790 126),Z3953⟩,⟨Z1031,(R u36 Z2028 36),(R u126 Z3199 126),Z4052⟩⟩,⟨⟨Z181,Z1282,(R Z2353 u62 62),Z3658⟩,⟨Z516,(R u63 (R u15 Z1569 15) 63),Z2594,Z3880⟩,⟨(R u16 Z791 16),(R u101 Z1889 101),Z2829,Z3991⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R u126 Z3304 126),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),(R Z2168 u122 122),Z3410⟩,⟨Z406,Z1384,Z2387,Z3722⟩,⟨(R u16 Z570 16),(R u37 (R u1 Z1677 1) 37),(R u36 Z2659 36),Z3920⟩,⟨Z922,(R u101 Z1936 101),Z2909,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R Z1203 u20 20),Z2250,Z3522⟩,⟨Z474,Z1501,(R (R Z2456 u44 44) u64 64),Z3780⟩,⟨(R Z643 u5 5),Z1758,(R u37 (R u21 Z2716 21) 37),(R Z3937 u60 60)⟩,⟨Z969,(R u101 Z1988 101),Z3095,Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2299,Z3579⟩,⟨Z500,Z1543,Z2557,Z3829⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z1814 u100 100),(R u126 Z2794 126),Z3957⟩,⟨Z1038,Z2046,(R u126 (R Z3206 u122 122) 126),Z4057⟩⟩,⟨⟨Z284,(R (R Z1310 u28 28) u58 58),(R u126 Z2358 126),Z3665⟩,⟨Z521,Z1584,(R Z2615 u59 59),Z3884⟩,⟨(R u16 Z796 16),(R u101 Z1894 101),Z2851,Z3997⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3308,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨(R Z296 u69 69),Z1331,(R u126 Z2367 126),Z3686⟩,⟨Z541,(R (R Z1628 u28 28) u64 64),Z2636,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨(R u65 Z443 65),(R Z1393 u123 123),(R u63 Z2394 63),Z3756⟩,⟨Z606,(R u101 (R u65 Z1704 65) 101),Z2680,Z3925⟩,⟨Z929,(R u37 Z1959 37),(R u57 Z2926 57),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2259,Z3550⟩,⟨Z480,Z1527,(R Z2484 u80 80),Z3787⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨Z982,(R u101 Z1999 101),(R (R Z3104 u92 92) u122 122),Z4042⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1251 57),Z2329,Z3614⟩,⟨Z505,Z1553,(R Z2567 u58 58),Z3835⟩,⟨(R u16 (R u15 Z783 15) 16),(R u36 Z1831 36),(R u63 Z2811 63),Z3984⟩,⟨(R u21 Z1045 21),(R Z2060 u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),Z2145,Z3327⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1339 u122 122),(R u126 Z2372 126),Z3712⟩,⟨Z548,(R (R Z1655 u80 80) u92 92),(R Z2644 u123 123),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),Z2887,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2205,Z3491⟩,⟨Z459,(R u85 Z1481 85),(R u63 (R u15 Z2402 15) 63),Z3763⟩,⟨(R Z615 u92 92),(R u36 Z1726 36),Z2688,Z3930⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2939 121),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4145 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,Z2268,Z3569⟩,⟨Z491,(R u126 Z1533 126),Z2488,Z3810⟩,⟨Z702,(R u36 Z1774 36),Z2766,Z3950⟩,⟨Z1018,(R u36 Z2017 36),(R u126 (R u121 Z3137 121) 126),(R Z4047 u60 60)⟩⟩,⟨⟨Z175,(R u121 Z1274 121),Z2342,Z3653⟩,⟨Z510,(R u63 Z1562 63),(R Z2588 u122 122),Z3866⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R u36 Z1844 36) u44 44),(R u63 Z2815 63),Z3988⟩,⟨(R u85 Z1061 85),(R u57 Z2074 57),(R u126 Z3301 126),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R Z2164 u122 122),Z3339⟩,⟨(R Z403 u80 80),(R (R Z1364 u28 28) u59 59),Z2382,Z3718⟩,⟨(R Z560 u79 79),Z1659,Z2648,Z3914⟩,⟨Z903,(R u101 Z1933 101),Z2902,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1191,(R Z2220 u123 123),Z3506⟩,⟨Z469,(R u85 Z1490 85),(R (R Z2434 u79 79) u127 127),Z3775⟩,⟨(R u15 Z619 15),Z1732,(R Z2697 u100 100),Z3934⟩,⟨(R Z959 u20 20),(R u101 Z1985 101),(R u121 Z2943 121),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4151 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R Z2274 u100 100),Z3575⟩,⟨Z497,Z1540,Z2537,Z3826⟩,⟨(R Z723 u80 80),Z1810,Z2791,Z3954⟩,⟨Z1034,(R u36 Z2030 36),(R u126 Z3200 126),Z4054⟩⟩,⟨⟨Z184,Z1288,(R Z2354 u62 62),Z3660⟩,⟨(R u15 Z518 15),(R u63 Z1571 63),Z2598,Z3881⟩,⟨(R u16 Z793 16),(R u101 Z1890 101),Z2838,Z3992⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),(R u126 Z3305 126),Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u21 Z1142 21),(R Z2169 u122 122),Z3412⟩,⟨(R u1 Z408 1),(R (R Z1389 u92 92) u123 123),(R u63 Z2388 63),Z3724⟩,⟨(R u16 Z576 16),(R u37 (R u1 Z1678 1) 37),Z2674,Z3921⟩,⟨Z923,(R u101 Z1937 101),Z2910,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1213,Z2252,Z3524⟩,⟨Z475,Z1511,Z2462,Z3782⟩,⟨Z650,(R Z1759 u100 100),(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨Z970,(R u101 Z1995 101),(R (R Z3099 u122 122) u123 123),Z4037⟩⟩,⟨⟨⟨Z139,(R Z4157 u60 60),Z139,Z139⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3591⟩,⟨Z501,(R u126 Z1544 126),(R Z2562 u58 58),Z3830⟩,⟨(R u16 (R u15 Z779 15) 16),(R u36 Z1821 36),(R u126 Z2796 126),(R Z3958 u60 60)⟩,⟨(R Z1039 u92 92),Z2051,(R u126 (R Z3207 u122 122) 126),Z4058⟩⟩,⟨⟨Z287,(R (R Z1311 u28 28) u58 58),Z2359,Z3666⟩,⟨Z522,(R (R Z1603 u79 79) u127 127),(R Z2616 u59 59),Z3885⟩,⟨(R u16 Z797 16),(R u101 Z1895 101),(R Z2856 u127 127),Z3998⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),Z3309,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨(R Z298 u69 69),(R (R Z1336 u92 92) u122 122),(R u126 Z2369 126),Z3707⟩,⟨Z542,Z1641,Z2639,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R Z2881 u64 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),(R u63 (R u15 Z2398 15) 63),Z3758⟩,⟨(R (R Z612 u80 80) u92 92),Z1712,Z2682,Z3926⟩,⟨Z930,(R u37 Z1960 37),(R u57 Z2927 57),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1219,Z2261,Z3563⟩,⟨Z486,Z1529,(R Z2485 u80 80),Z3789⟩,⟨Z671,(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨Z983,(R u101 Z2000 101),Z3105,Z4043⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1265 121),Z2330,Z3615⟩,⟨Z506,(R u63 Z1557 63),Z2579,Z3840⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R u36 Z1839 36) u44 44),Z2812,Z3985⟩,⟨(R u21 Z1053 21),Z2064,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),Z2154,Z3328⟩,⟨Z353,(R (R Z1340 u92 92) u122 122),(R u126 Z2374 126),Z3713⟩,⟨Z554,(R Z1656 u80 80),(R Z2645 u123 123),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2889,Z4007⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2214,Z3500⟩,⟨Z460,(R u85 Z1482 85),Z2409,Z3764⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1727 36),Z2691,Z3931⟩,⟨Z954,(R u37 Z1971 37),(R u121 Z2940 121),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R Z2270 u100 100),Z3570⟩,⟨Z492,(R u126 Z1536 126),(R u57 Z2490 57),Z3816⟩,⟨(R Z718 u80 80),Z1782,(R Z2777 u62 62),Z3951⟩,⟨Z1019,(R u36 Z2022 36),(R u126 (R u121 Z3138 121) 126),Z4050⟩⟩,⟨⟨Z178,(R u121 Z1277 121),Z2347,Z3654⟩,⟨Z512,(R u63 (R u15 Z1563 15) 63),(R Z2589 u122 122),Z3868⟩,⟨(R u16 Z789 16),(R u37 Z1875 37),(R u63 Z2823 63),Z3989⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u126 Z3302 126),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4097 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R Z2166 u122 122),Z3341⟩,⟨(R Z404 u80 80),(R (R Z1365 u28 28) u59 59),Z2383,Z3719⟩,⟨(R Z564 u79 79),(R u37 (R u1 Z1666 1) 37),(R u36 Z2650 36),(R Z3915 u60 60)⟩,⟨(R Z906 u20 20),(R u101 Z1934 101),Z2906,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R Z2221 u123 123),Z3519⟩,⟨Z471,(R u85 Z1493 85),Z2435,Z3776⟩,⟨(R u15 Z621 15),Z1755,(R Z2699 u100 100),Z3935⟩,⟨Z967,(R u101 Z1986 101),(R u121 Z2944 121),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1231,(R u37 Z2278 37),Z3577⟩,⟨Z498,(R u126 Z1541 126),Z2541,Z3827⟩,⟨(R u16 (R u15 Z734 15) 16),Z1811,Z2792,Z3955⟩,⟨(R Z1036 u92 92),Z2031,(R u126 Z3204 126),Z4055⟩⟩,⟨⟨(R Z189 u100 100),Z1293,(R Z2355 u62 62),Z3661⟩,⟨(R u15 Z519 15),(R u63 (R u15 Z1572 15) 63),Z2601,Z3882⟩,⟨(R u16 Z794 16),(R u101 Z1891 101),Z2839,Z3995⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),(R u126 Z3306 126),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2170,Z3432⟩,⟨Z429,(R (R Z1390 u92 92) u123 123),(R u15 Z2389 15),Z3735⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2675,(R Z3922 u20 20)⟩,⟨Z924,(R u101 Z1938 101),(R u57 Z2923 57),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,Z2253,Z3525⟩,⟨Z477,Z1512,Z2464,Z3783⟩,⟨Z651,(R Z1760 u100 100),(R u37 (R u21 Z2720 21) 37),Z3942⟩,⟨Z971,(R u101 Z1996 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4039⟩⟩,⟨⟨⟨Z141,(R Z4162 u60 60),Z141,Z141⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3602⟩,⟨Z502,(R u126 Z1545 126),(R Z2563 u58 58),Z3831⟩,⟨(R u16 (R u15 Z780 15) 16),(R u36 Z1822 36),(R u126 Z2797 126),(R Z3981 u20 20)⟩,⟨(R Z1040 u92 92),Z2052,(R u126 (R Z3209 u122 122) 126),Z4059⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),(R u126 Z2361 126),Z3668⟩,⟨Z528,(R (R Z1605 u79 79) u127 127),(R Z2618 u59 59),Z3886⟩,⟨Z830,(R u101 Z1896 101),Z2859,Z3999⟩,⟨(R u85 Z1103 85),Z2112,(R Z3315 u127 127),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨Z300,(R (R Z1337 u92 92) u122 122),Z2370,Z3708⟩,⟨Z546,(R (R Z1653 u80 80) u92 92),(R Z2641 u123 123),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R Z2884 u64 64),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4121 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨(R u65 Z449 65),Z1470,(R u63 Z2399 63),Z3759⟩,⟨(R Z613 u80 80),(R u36 Z1723 36),Z2684,Z3927⟩,⟨Z932,(R u37 Z1961 37),(R u57 Z2928 57),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,Z2262,Z3564⟩,⟨Z488,(R u126 Z1530 126),(R Z2486 u80 80),Z3791⟩,⟨(R u16 Z684 16),(R u36 Z1771 36),Z2753,Z3947⟩,⟨Z985,Z2011,(R u63 (R u57 Z3117 57) 63),Z4044⟩⟩,⟨⟨Z172,(R u121 Z1268 121),Z2336,Z3620⟩,⟨Z507,(R u15 Z1559 15),Z2580,Z3854⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R u36 Z1842 36) u44 44),Z2813,Z3986⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2156,Z3333⟩,⟨(R Z400 u80 80),Z1341,(R u126 Z2375 126),Z3715⟩,⟨Z558,(R (R Z1657 u80 80) u92 92),(R Z2646 u123 123),Z3909⟩,⟨Z883,(R u37 Z1913 37),Z2894,Z4008⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R Z2217 u123 123),Z3501⟩,⟨Z463,(R u85 Z1487 85),Z2413,Z3767⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1728 36),(R Z2694 u100 100),Z3932⟩,⟨Z956,(R u37 Z1974 37),(R u121 Z2941 121),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1225,(R Z2271 u100 100),Z3572⟩,⟨Z495,Z1538,Z2511,Z3820⟩,⟨(R Z719 u80 80),Z1785,(R Z2778 u62 62),Z3952⟩,⟨Z1025,(R u36 Z2023 36),(R u126 Z3193 126),Z4051⟩⟩,⟨⟨Z179,(R u121 Z1280 121),(R Z2352 u62 62),Z3656⟩,⟨Z515,(R u63 Z1566 63),(R Z2591 u122 122),Z3875⟩,⟨(R u16 Z790 16),(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3990⟩,⟨(R u85 Z1065 85),(R u57 Z2080 57),(R u126 Z3303 126),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4098 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R Z2167 u122 122),Z3359⟩,⟨(R Z405 u80 80),(R Z1367 u59 59),(R u63 Z2385 63),Z3721⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R u36 Z2653 36),Z3918⟩,⟨Z920,(R u101 Z1935 101),Z2907,(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,Z1202,(R Z2222 u123 123),Z3521⟩,⟨Z472,Z1500,(R u16 Z2439 16),Z3778⟩,⟨(R u15 Z622 15),Z1757,(R u37 (R u21 Z2710 21) 37),Z3936⟩,⟨Z968,(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1232,(R u37 Z2284 37),Z3578⟩,⟨Z499,(R u126 Z1542 126),Z2551,Z3828⟩,⟨(R u15 Z750 15),(R Z1813 u100 100),(R u126 Z2793 126),Z3956⟩,⟨(R Z1037 u92 92),Z2045,(R u126 (R Z3205 u122 122) 126),Z4056⟩⟩,⟨⟨(R Z190 u100 100),Z1296,Z2356,Z3663⟩,⟨Z520,Z1580,Z2613,Z3883⟩,⟨(R u16 Z795 16),(R u101 Z1892 101),Z2842,Z3996⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3307,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1154,Z2181,Z3433⟩,⟨(R u65 Z434 65),(R (R Z1391 u92 92) u123 123),(R u63 Z2390 63),Z3746⟩,⟨Z595,(R u101 (R u65 Z1698 65) 101),Z2677,Z3923⟩,⟨Z925,(R u101 Z1941 101),(R u57 Z2924 57),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4137,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2255,Z3540⟩,⟨Z478,(R Z1524 u62 62),Z2482,Z3784⟩,⟨Z663,(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101),(R Z3943 u20 20)⟩,⟨Z972,(R u101 Z1997 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4040⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1245 57),(R u101 Z2317 101),Z3603⟩,⟨Z503,(R u126 Z1546 126),(R Z2565 u58 58),Z3832⟩,⟨(R u16 (R u15 Z781 15) 16),(R u36 Z1824 36),Z2802,(R Z3982 u20 20)⟩,⟨(R Z1041 u92 92),Z2057,(R u126 (R Z3210 u122 122) 126),Z4061⟩⟩,⟨⟨Z289,(R Z1313 u58 58),(R u126 Z2365 126),Z3670⟩,⟨(R u15 Z531 15),Z1606,(R Z2619 u59 59),Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2862,Z4000⟩,⟨(R u85 Z1104 85),Z2117,Z3317,Z4084⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
