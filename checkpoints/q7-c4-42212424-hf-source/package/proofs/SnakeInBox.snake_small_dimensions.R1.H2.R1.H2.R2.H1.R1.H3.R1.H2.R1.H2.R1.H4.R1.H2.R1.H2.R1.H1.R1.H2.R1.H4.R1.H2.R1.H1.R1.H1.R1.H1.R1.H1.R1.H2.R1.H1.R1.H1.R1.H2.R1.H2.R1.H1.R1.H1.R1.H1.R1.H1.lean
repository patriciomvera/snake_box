import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (lf 57349) (lf 13691822212) (lf 3244349) (lf 57349)) (node (lf 29138736029715) (lf 999917878962176198) (lf 1474612) (lf 29138736029715)) (node (lf 8191075032088930599054) (lf 1013430876934635680) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3691421747) (lf 8389615675) (lf 3691421747) (lf 3691421747))) (node (node (lf 13221666949) (lf 181425459019852) (lf 3490135) (lf 13221666949)) (node (lf 30238247673875) (lf 9224371956933029675162) (lf 30238247673875) (lf 30238247673875)) (node (lf 123705863938193) (lf 1071984270166999206) (lf 123705863938193) (lf 123705863938193)) (node (lf 828761849185206420) (lf 3195139) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1140924421) (lf 14966972615) (lf 3211631) (lf 1140924421)) (node (lf 87421443301511) (lf 16980353181) (lf 87421443301511) (lf 87421443301511)) (node (lf 100067236438150) (lf 130857723298000) (lf 100067236438150) (lf 100067236438150)) (node (lf 101717040857240) (lf 3162391) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 43432789811215) (lf 6107586579) (lf 3416479) (lf 43432789811215)) (node (lf 88520954929289) (lf 14967070935) (lf 88520954929289) (lf 88520954929289)) (node (lf 7315267629) (lf 8389599349) (lf 7315267629) (lf 7315267629)) (node (lf 139100905971885) (lf 3162411) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 9798992004) (lf 5839052807) (lf 3162439) (lf 9798992004)) (node (lf 10182728842672787832836) (lf 15101272279) (lf 123157516910646) (lf 10182728842672787832836)) (node (lf 18144022437905) (lf 7315677221) (lf 18144022437905) (lf 18144022437905)) (node (lf 3691405331) (lf 68726792364093) (lf 3691405331) (lf 3691405331))) (node (node (lf 4764803079) (lf 1679437) (lf 3490145) (lf 4764803079)) (node (lf 47830836387863) (lf 68725987057741) (lf 47830836387863) (lf 47830836387863)) (node (lf 434213) (lf 16644907238) (lf 434213) (lf 434213)) (node (lf 30239992635415) (lf 3318163) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 139273) (lf 6510223437) (lf 3391859) (lf 139273)) (node (lf 118208171532423) (lf 53332690001999) (lf 118208171532423) (lf 118208171532423)) (node (lf 162730271342600) (lf 958515) (lf 162730271342600) (lf 162730271342600)) (node (lf 11585104750433446281242) (lf 3408153) (lf 11585104750433446281242) (lf 11585104750433446281242))) (node (node (lf 927837191354310790) (lf 1728659) (lf 100065759117336) (lf 927837191354310790)) (node (lf 7969822190145161560200) (lf 122609976598687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12684992677) (lf 8389566517) (lf 12684992677) (lf 12684992677)) (node (lf 12550856863) (lf 3178801) (lf 12550856863) (lf 12550856863)))) (node (node (node (lf 4630683653) (lf 126457663250566) (lf 3162443) (lf 4630683653)) (node (lf 99516071190661) (lf 16711950553) (lf 1884262) (lf 99516071190661)) (node (lf 53328528777233) (lf 1603345245595533348) (lf 53328528777233) (lf 53328528777233)) (node (lf 12282388627) (lf 14020088509751603462204) (lf 12282388627) (lf 12282388627))) (node (node (lf 9597689991) (lf 15906480325) (lf 3457381) (lf 9597689991)) (node (lf 47830836371475) (lf 123709890977949) (lf 47830836371475) (lf 47830836371475)) (node (lf 11544076420) (lf 1639378441399271468) (lf 11544076420) (lf 11544076420)) (node (lf 170427993604118) (lf 3547567) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 9887797121270329483268) (lf 14027448465) (lf 3424633) (lf 9887797121270329483268)) (node (lf 1253401) (lf 12913148743045081579550) (lf 1253401) (lf 1253401)) (node (lf 163831125229612) (lf 811059) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723570860085) (lf 3195163) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 7674566190327676371080) (lf 118761350267028) (lf 1277980) (lf 7674566190327676371080)) (node (lf 837756402579759250) (lf 53332555735073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7449468967) (lf 25233924212) (lf 7449468967) (lf 7449468967)) (node (lf 1499311) (lf 3391797) (lf 1499311) (lf 1499311)))) (node (node (node (lf 11074084997) (lf 180324605132808) (lf 3342667) (lf 11074084997)) (node (lf 12147990677) (lf 1117015867454570648) (lf 136354475212896) (lf 12147990677)) (node (lf 88521357598865) (lf 1612349146651181094) (lf 88521357598865) (lf 88521357598865)) (node (lf 11363716796102272647188) (lf 139104060407996) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 13356032135) (lf 7449747535) (lf 3457383) (lf 13356032135)) (node (lf 47832446984199) (lf 16980386013) (lf 47832446984199) (lf 47832446984199)) (node (lf 3691307015) (lf 1957999) (lf 3691307015) (lf 3691307015)) (node (lf 101717107974297) (lf 3522833) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 95118293082253) (lf 15101206673) (lf 3539321) (lf 95118293082253)) (node (lf 1261025489527685140) (lf 123710025162959) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12483674284) (lf 2056403) (lf 12483674284) (lf 12483674284)) (node (lf 11658617006051033448476) (lf 3309863) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1543675923) (lf 1540282755446358086) (lf 1294366) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 1585320401323032608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3288719377) (lf 16712007896) (lf 3288719377) (lf 3288719377)) (node (lf 1613893) (lf 3506487) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 141838207991812) (lf 1630279) (lf 3277117) (lf 141838207991812)) (node (lf 15944596496389) (lf 999917878962176150) (lf 123157382692916) (lf 15944596496389)) (node (lf 1318945) (lf 843875) (lf 1318945) (lf 1318945)) (node (lf 3959857203) (lf 2072827) (lf 3959857203) (lf 3959857203))) (node (node (lf 13221798021) (lf 1695949) (lf 3211615) (lf 13221798021)) (node (lf 47830433718291) (lf 1810525) (lf 47830433718291) (lf 47830433718291)) (node (lf 1351717) (lf 1071984270166769830) (lf 1351717) (lf 1351717)) (node (lf 846776247694688404) (lf 3227907) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1677795333) (lf 1712209) (lf 3285391) (lf 1677795333)) (node (lf 118208171548823) (lf 1826911) (lf 118208171548823) (lf 118208171548823)) (node (lf 126455515504774) (lf 130857723297968) (lf 126455515504774) (lf 126455515504774)) (node (lf 136351858475160) (lf 3277079) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 87420906365063) (lf 1522266157846519826) (lf 3383707) (lf 87420906365063)) (node (lf 101715094462601) (lf 122610245099679) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685025453) (lf 991349) (lf 12685025453) (lf 12685025453)) (node (lf 139100905971869) (lf 3244331) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1089541) (lf 56630687883271) (lf 3342663) (lf 1089541)) (node (lf 10182836931262867980292) (lf 16711885015) (lf 138550679928886) (lf 10182836931262867980292)) (node (lf 53328528793625) (lf 7315431461) (lf 53328528793625) (lf 53328528793625)) (node (lf 12282405043) (lf 14020088513050675347548) (lf 12282405043) (lf 12282405043))) (node (node (lf 2617434119) (lf 5436448837) (lf 3514795) (lf 2617434119)) (node (lf 30238247673863) (lf 53332555702301) (lf 30238247673863) (lf 30238247673863)) (node (lf 303109) (lf 1941613) (lf 303109) (lf 303109)) (node (lf 170427993702438) (lf 3326211) (lf 170427993702438) (lf 170427993702438))) (node (node (lf 204809) (lf 6510223377) (lf 3252619) (lf 204809)) (node (lf 118209782210711) (lf 53332690001951) (lf 118209782210711) (lf 118209782210711)) (node (lf 162730942447624) (lf 1007715) (lf 162730942447624) (lf 162730942447624)) (node (lf 1548475) (lf 3473689) (lf 1548475) (lf 1548475))) (node (node (lf 1187857) (lf 14698602707) (lf 1245208) (lf 1187857)) (node (lf 10404368998033204142098) (lf 14967038111) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15906349229) (lf 958517) (lf 15906349229) (lf 15906349229)) (node (lf 1532087) (lf 3211569) (lf 1532087) (lf 1532087)))) (node (node (node (lf 4630814725) (lf 4765294601) (lf 3195211) (lf 4630814725)) (node (lf 10268876933) (lf 15101272217) (lf 2031736) (lf 10268876933)) (node (lf 53328528744465) (lf 1603345246266621988) (lf 53328528744465) (lf 53328528744465)) (node (lf 1482805) (lf 139105000063196) (lf 1482805) (lf 1482805))) (node (node (lf 11208302727) (lf 13758931085) (lf 3506533) (lf 11208302727)) (node (lf 47832446984211) (lf 16980353243) (lf 47832446984211) (lf 47832446984211)) (node (lf 1368103) (lf 16980484301) (lf 1368103) (lf 1368103)) (node (lf 12416639143) (lf 3383707) (lf 12416639143) (lf 12416639143))) (node (node (lf 9887797121271134814221) (lf 15101206733) (lf 3449251) (lf 9887797121271134814221)) (node (lf 18143619768341) (lf 123710025195735) (lf 18143619768341) (lf 18143619768341)) (node (lf 1433773) (lf 679987) (lf 1433773) (lf 1433773)) (node (lf 68723570860061) (lf 3522845) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7674638256168252850316) (lf 120960373522580) (lf 126454307012636) (lf 7674638256168252850316)) (node (lf 981886983952621714) (lf 1585320401457348688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11879702671) (lf 25233924212) (lf 11879702671) (lf 11879702671)) (node (lf 1499295) (lf 3473717) (lf 1499295) (lf 1499295)))) (node (node (node (lf 13221568645) (lf 180325276237832) (lf 3162451) (lf 13221568645)) (node (lf 12147925125) (lf 6376087635) (lf 12147925125) (lf 12147925125)) (node (lf 123705863954585) (lf 1612345298024710182) (lf 123705863954585) (lf 123705863954585)) (node (lf 11363716799950764670996) (lf 16779165918) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 1122313) (lf 14027448519) (lf 3539303) (lf 1122313)) (node (lf 84023517546408279781031942) (lf 15101304989) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6912663591) (lf 201218077605934) (lf 6912663591) (lf 6912663591)) (node (lf 136901614297269) (lf 3178773) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 112710479126669) (lf 1728595) (lf 3187075) (lf 112710479126669)) (node (lf 1261021641035644936) (lf 15101321431) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1417261) (lf 1859795) (lf 1417261) (lf 1417261)) (node (lf 103916399665309) (lf 3326247) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7748434236364146507923) (lf 1540282755446358038) (lf 117658348077086) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 1013431976714764448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1369121227842879504) (lf 16712007864) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 630853) (lf 3522871) (lf 630853) (lf 630853))))) (node (node (node (node (lf 1204357) (lf 5839118407) (lf 3350935) (lf 1204357)) (node (lf 29139004497941) (lf 972895731106496662) (lf 1490998) (lf 29139004497941)) (node (lf 18144022470681) (lf 1884387) (lf 18144022470681) (lf 18144022470681)) (node (lf 3557187603) (lf 2056411) (lf 3557187603) (lf 3557187603))) (node (node (lf 7231862348606289805445) (lf 1794255) (lf 3318163) (lf 7231862348606289805445)) (node (lf 17044108140551) (lf 68725987057755) (lf 17044108140551) (lf 17044108140551)) (node (lf 3557138469) (lf 1071983720075411622) (lf 3557138469) (lf 3557138469)) (node (lf 846777897163456660) (lf 3252619) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1677795333) (lf 6510223439) (lf 3342703) (lf 1677795333)) (node (lf 118209782161559) (lf 53332690034775) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288653861) (lf 130857723101360) (lf 3288653861) (lf 3288653861)) (node (lf 4094124083) (lf 3293463) (lf 4094124083) (lf 4094124083))) (node (node (lf 96217938927759) (lf 1761491) (lf 1179664) (lf 96217938927759)) (node (lf 119307280507017) (lf 14967070879) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879686285) (lf 8121131061) (lf 11879686285) (lf 11879686285)) (node (lf 1135011022429913260) (lf 3309867) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 1409359877) (lf 12027736550504854511622) (lf 3457353) (lf 1409359877)) (node (lf 12147925139) (lf 14564384921) (lf 1753174) (lf 12147925139)) (node (lf 53328528793617) (lf 1603345246266867780) (lf 53328528793617) (lf 53328528793617)) (node (lf 12550840499) (lf 14020088513050675347516) (lf 12550840499) (lf 12550840499))) (node (node (lf 4764917767) (lf 6241787981) (lf 3375461) (lf 4764917767)) (node (lf 47830433718279) (lf 68725987057693) (lf 47830433718279) (lf 47830433718279)) (node (lf 3557072901) (lf 8389501005) (lf 3557072901) (lf 3557072901)) (node (lf 170427993702422) (lf 3350935) (lf 170427993702422) (lf 170427993702422))) (node (node (lf 84122371432583) (lf 15101206735) (lf 3375481) (lf 84122371432583)) (node (lf 118209782145159) (lf 53332689936415) (lf 118209782145159) (lf 118209782145159)) (node (lf 162730942431240) (lf 1007667) (lf 162730942431240) (lf 162730942431240)) (node (lf 12685107355) (lf 3490073) (lf 12685107355) (lf 12685107355))) (node (node (lf 82209907356971112272592904) (lf 120960776290500) (lf 126454038577176) (lf 82209907356971112272592904)) (node (lf 87421711769747) (lf 14966972575) (lf 87421711769747) (lf 87421711769747)) (node (lf 3288719399) (lf 2039929) (lf 3288719399) (lf 3288719399)) (node (lf 1532063) (lf 3244337) (lf 1532063) (lf 1532063)))) (node (node (node (lf 78582687194285503361908741) (lf 5436399625) (lf 3244363) (lf 78582687194285503361908741)) (node (lf 12147957909) (lf 16711884953) (lf 2064508) (lf 12147957909)) (node (lf 88521357631641) (lf 1892455) (lf 88521357631641) (lf 88521357631641)) (node (lf 11363464594523139899412) (lf 139105000063164) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 13355786375) (lf 5436465223) (lf 3539301) (lf 13355786375)) (node (lf 47830836371463) (lf 14832853149) (lf 47830836371463) (lf 47830836371463)) (node (lf 3691372583) (lf 16980484269) (lf 3691372583) (lf 3691372583)) (node (lf 12416639127) (lf 3195149) (lf 12416639127) (lf 12416639127))) (node (node (lf 86321394720901) (lf 123709085556881) (lf 3473785) (lf 86321394720901)) (node (lf 18143619768329) (lf 15101321435) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532077) (lf 13651140117477859147826) (lf 1532077) (lf 1532077)) (node (lf 68723570810925) (lf 3211559) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 7674638256168252850312) (lf 120960776175764) (lf 138548935098396) (lf 7674638256168252850312)) (node (lf 1286173) (lf 1585320401457348640) (lf 1286173) (lf 1286173)) (node (lf 1433767) (lf 25233924212) (lf 1433767) (lf 1433767)) (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)))) (node (node (node (lf 13221601413) (lf 180325276221448) (lf 3359063) (lf 13221601413)) (node (lf 1237015) (lf 6376087579) (lf 1237015) (lf 1237015)) (node (lf 88521223381137) (lf 128108608413863) (lf 88521223381137) (lf 88521223381137)) (node (lf 846777897163571364) (lf 3162371) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1677795335) (lf 14966989007) (lf 3244397) (lf 1677795335)) (node (lf 87421443301523) (lf 16980353229) (lf 87421443301523) (lf 87421443301523)) (node (lf 6912532487) (lf 1958119) (lf 6912532487) (lf 6912532487)) (node (lf 136901614297241) (lf 3195157) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112711552868493) (lf 6107619411) (lf 3219847) (lf 112711552868493)) (node (lf 1261025489527685128) (lf 15101321423) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3288703013) (lf 1728691) (lf 3288703013) (lf 3288703013)) (node (lf 139100906021045) (lf 3457321) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1220629) (lf 1540278906820018198) (lf 123155906297886) (lf 1220629)) (node (lf 1302559) (lf 1013431976714698912) (lf 1302559) (lf 1302559)) (node (lf 11879702673) (lf 16711876792) (lf 11879702673) (lf 11879702673)) (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253))))) (node (node (node (node (lf 1204359) (lf 6912925767) (lf 3547567) (lf 1204359)) (node (lf 29138736029701) (lf 999917328870719638) (lf 117659958689846) (lf 29138736029701)) (node (lf 53328528793629) (lf 7315677253) (lf 53328528793629) (lf 53328528793629)) (node (lf 3959873587) (lf 2072701) (lf 3959873587) (lf 3959873587))) (node (node (lf 1543577607) (lf 14631420108) (lf 3440993) (lf 1543577607)) (node (lf 30238650343447) (lf 53332555816989) (lf 30238650343447) (lf 30238650343447)) (node (lf 368677) (lf 16712016103) (lf 368677) (lf 368677)) (node (lf 1499191) (lf 3260675) (lf 1499191) (lf 1499191))) (node (node (lf 1677860873) (lf 53331750412305) (lf 3482023) (lf 1677860873)) (node (lf 118209782145171) (lf 53332690034719) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288637449) (lf 130857454665904) (lf 3288637449) (lf 3288637449)) (node (lf 8254890043) (lf 3375385) (lf 8254890043) (lf 8254890043))) (node (node (lf 113810124972175) (lf 1794259) (lf 126453501706256) (lf 113810124972175)) (node (lf 119309428007049) (lf 14967038159) (lf 119309428007049) (lf 119309428007049)) (node (lf 15906250925) (lf 1024117) (lf 15906250925) (lf 15906250925)) (node (lf 1135011022429847708) (lf 3326251) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 1409392645) (lf 127008023109831) (lf 3490121) (lf 1409392645)) (node (lf 10537345173) (lf 136903762043033) (lf 1835104) (lf 10537345173)) (node (lf 53328528777241) (lf 1603345246266867748) (lf 53328528777241) (lf 53328528777241)) (node (lf 12148170899) (lf 14020088513050675216444) (lf 12148170899) (lf 12148170899))) (node (node (lf 4765048839) (lf 14832738501) (lf 3391845) (lf 4765048839)) (node (lf 47832447000599) (lf 15101305051) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517413499013) (lf 8389500973) (lf 99517413499013) (lf 99517413499013)) (node (lf 1396146124410372118) (lf 3522821) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 84122371432581) (lf 123709085573265) (lf 3408249) (lf 84122371432581)) (node (lf 6715326495144419672198) (lf 52232909938719) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 483375) (lf 811091) (lf 483375) (lf 483375)) (node (lf 1548349) (lf 3522841) (lf 1548349) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 120960776290452) (lf 86871887822876) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 53332689952801) (lf 120407194837147) (lf 120407194837147)) (node (lf 7449485359) (lf 25233924212) (lf 7449485359) (lf 7449485359)) (node (lf 12282355871) (lf 3375413) (lf 12282355871) (lf 12282355871)))) (node (node (node (lf 9463472261) (lf 180325276237892) (lf 3293515) (lf 9463472261)) (node (lf 99516339626117) (lf 136904298930329) (lf 126458870415456) (lf 99516339626117)) (node (lf 88521357631633) (lf 1612349146651181126) (lf 88521357631633) (lf 88521357631633)) (node (lf 11363716799950764785700) (lf 139104999932092) (lf 11363716799950764785700) (lf 11363716799950764785700))) (node (node (lf 13355901063) (lf 6376005711) (lf 3359079) (lf 13355901063)) (node (lf 47832447049751) (lf 15101305037) (lf 47832447049751) (lf 47832447049751)) (node (lf 6912598055) (lf 138554371571884) (lf 6912598055) (lf 6912598055)) (node (lf 828762948696850582) (lf 3244301) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 112709673787525) (lf 14027432081) (lf 3506553) (lf 112709673787525)) (node (lf 10330320810210796666888) (lf 123710025195679) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532079) (lf 2056419) (lf 1532079) (lf 1532079)) (node (lf 68723570810909) (lf 3227943) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 1761367) (lf 100066161770526) (lf 7674638256168252833928)) (node (lf 85837127663781805736280076) (lf 1585320401457250336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1958063) (lf 3080313) (lf 1958063) (lf 1958063)) (node (lf 102266796621982) (lf 3359031) (lf 102266796621982) (lf 102266796621982)))) (node (node (node (lf 11074183301) (lf 745551) (lf 3473751) (lf 11074183301)) (node (lf 17044108140563) (lf 14832853147) (lf 17044108140563) (lf 17044108140563)) (node (lf 123705863938201) (lf 1071984270166999238) (lf 123705863938201) (lf 123705863938201)) (node (lf 846777897163571348) (lf 3187075) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 73735) (lf 14027448463) (lf 3162479) (lf 73735)) (node (lf 118207768879251) (lf 14832738461) (lf 118207768879251) (lf 118207768879251)) (node (lf 10847144912193109417990) (lf 1958095) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 136901614280857) (lf 3277077) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 918828892453707908) (lf 5839151123) (lf 3391869) (lf 918828892453707908)) (node (lf 1261025489527668744) (lf 15101321375) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4094042157) (lf 137454121795762) (lf 4094042157) (lf 4094042157)) (node (lf 103915996946589) (lf 3522857) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 15944596496403) (lf 1540282755446259734) (lf 126454441230366) (lf 15944596496403)) (node (lf 10805829783) (lf 1013431976446263456) (lf 10805829783) (lf 10805829783)) (node (lf 11879686289) (lf 8389615707) (lf 11879686289) (lf 11879686289)) (node (lf 13758931077) (lf 3178813) (lf 13758931077) (lf 13758931077))))))
set_option maxRecDepth 65536 in
private def p2733475 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c09781df0349 0x10be230842e812f 0xf1c1d9841d04fd 0x126e16583b381ba) (w 0xa0224ec2cb04fd 0x118c20e449f85ce 0xc6c1a881ae883b 0xfde23183f68943)) (q (w 0xe6a22fc46108bd 0x73407944a386b2 0xf1a079c0f901f6 0xd4c13d44a5883a) (w 0xe4c1ac826e894f 0x12ae0c081ac8953 0xe0c1c944ad816e 0x30e0618282895f))) (q (q (w 0xc5a24ec0a90939 0xe0c1cb44b18606 0x12d604a826e8967 0x56225bc45d0825) (w 0x111c20f44b983ea 0x10ac214441f8872 0x10e60f984848853 0xf4225dc3830729)) (q (w 0x6040cc43d188ba 0x66c1a48194897b 0x66e1d483c4832b 0xf9a1a4c36306e5) (w 0xc421d4c151075a 0x78c1cb43c586a2 0x30e17580c287cf 0xf9a25fc46107e1)))) (q (q (q (w 0xdca1f3c2c10706 0x7ac0ac437386ca 0x1306195839883d7 0x10da228c45308a1) (w 0xc6c216843788c6 0xf961f28150885b 0x114e08d82df05fd 0xe6a0a0c1750281)) (q (w 0x112c1d144638706 0x562261c00307c6 0x65a262c1dd03c2 0xd2c18744c78302) (w 0x132e0c581a08993 0xeaa266c1810355 0x63c03d43ab875a 0xfe42158420875b))) (q (q (w 0xd1c0b3834087f3 0x1086145837882cf 0x59e1a08167066d 0xdea0a0c0390281) (w 0x50618e81410366 0x126a18ec3f9035d 0x10ac20743378152 0xf3e1d883ce8683)) (q (w 0xe8e1d283a30005 0xf7a1d2c04b0431 0xec41fd43df8762 0xfd21fdc1ab07f3) (w 0x130c0a843b18762 0x103e0dd84ca87eb 0xc321f1c3e302a1 0x1054110449b8696))))) (q (q (q (q (w 0x77c0ed8158882b 0xa820efc47103b7 0x3be1c282e501de 0xfc61f884610791) (w 0x5a40cf44c381be 0x1036223840c8997 0x43c23844cf8796 0xe7c1ce800289a3)) (q (w 0xe7e22383dc873b 0x43c17a43dd8796 0xc7618e827c89a7 0xcda26ac0ab01b9) (w 0x2a423b43378216 0x135e1a9827c88ef 0x37a26cc04b01b9 0x4a40a444db810e))) (q (q (w 0x137e02c807289bb 0x372270c34d071d 0x5fc03944cf899e 0x139602584dc89c7) (w 0x1ea273c04b01bd 0x994141407b81da 0x88425b842281db 0x7340f242d185a2)) (q (w 0x108e0eb8470839b 0x9d20b4c16903cd 0xd4418741e783f2 0xa441be44b78332) (w 0x35e25280d689d3 0xdea032c06500e9 0xb64140437b864e 0x10e621c8478894b)))) (q (q (q (w 0x4c40ce44eb8152 0x6da0aac155031a 0x68201cc0370072 0x6604880e90032) (w 0xbfa048c42b0865 0xc92074c24d05b2 0x111c21842d98406 0x67c0e581688857)) (q (w 0x25413841698342 0xeac001443184ca 0x10ce024821c8757 0xc620f5c1f103d5) (w 0x132c0d043198606 0x132e16d8282888f 0x81c276c3030635 0x13c60f884c489df))) (q (q (w 0x9ba048c0910799 0x6c13843cd8572 0x12e60f684b889e7 0x10c227ac1ed02b1) (w 0xd9425e4431851a 0x13ae05784ea897b 0xa1d0c3a10005 0xebc00a4003874e)) (q (w 0x5461f08150802b 0x8820e4c3fd0391 0x104c11043a78822 0xf8620b8220875f) (w 0x98a110c4190441 0x11241aa42638836 0x101c1e9435588c2 0xee620383b887a7)))))) (q (q (q (q (q (w 0xf0200ac4070029 0x116c20443c188b6 0x101e22d843e87fb 0xe9a0a8c45b02a1) (w 0x116c13143a788b6 0xed622e83b484c7 0xe821dec45d0779 0x11741d743a188ba)) (q (w 0xf5e22583d6875f 0xf82001c4430005 0x10141ed43e1884a 0x101609484b687b7) (w 0x1026251833f044d 0x65a208c1290625 0x89a209c129078a 0x99c199840905ba))) (q (q (w 0x102615c826f0952 0xdac25f842f0825 0x118c0bb81f68827 0x97c10483a283ef) (w 0x9ca20bc27b04fe 0x7c0ce441983f2 0xdf20aac155031a 0x4f41fa419d8516)) (q (w 0x5540cf4137826e 0x20c06f413d831a 0x55609d83188107 0xf0a0c6c2c705e9) (w 0xeaa18cc0bb0006 0x6b21e1c043007a 0xea41d581870142 0x4ac0938139026a)))) (q (q (q (w 0x6b21d4c14d0296 0x106e05081898312 0xea620d83c30751 0x8021dfc003077d) (w 0x1fc06c43c38046 0x8c41e144258142 0xfe41ef83a88787 0x10fe06584788753)) (q (w 0x71c0a883ff03b1 0xc3c0a281aa838f 0xe2a1ffc34d0696 0x8020e3c391038e) (w 0x9cc119c233003a 0xb42221c09901f6 0xe3a224c38f06fe 0x12ea0e9c1d30702))) (q (q (w 0x62c0e1444b866a 0x5220d1c1a50346 0xf3c01e80dd0056 0x78c221445b87be) (w 0x40c26882650582 0x5ec0a883e883c7 0x78e0f1849482a3 0xc12160c01101bd)) (q (w 0x118c0c5835f067a 0xb0c24282650706 0xcf40aa8490860b 0xe821afc4630672) (w 0xd7c182444383fa 0xbd4161844d086e 0xddc22b842903c6 0x5b40d84305892a))))) (q (q (q (q (w 0x994065828688bb 0x86c23c84850406 0xe8a065c10b0096 0x35406980ab002a) (w 0x6b402983070612 0xfb40e283b506aa 0x5ec0a8841b07d6 0x58422c83f9089e)) (q (w 0xc0958148838b 0x6c420180d50156 0x53c0b681d90836 0x11241bf829b038a) (w 0xd8c0b0832d05a2 0x113c22f83df07f2 0xe2a183c37708b2 0xc2622f842f07fe))) (q (q (w 0xe3c0e2841b04c5 0x5ec0a883e90702 0x113c22f845907f2 0x1002131c32d02c2) (w 0xe3c09581d90746 0x354055834d0292 0x5b420d81b10356 0x87c1318355829e)) (q (w 0xd8c1848161060e 0x113c22f83df07f2 0xbbc065837708b2 0x64c087810b0226) (w 0xb0c1bb84570682 0xcbc0af83908197 0xe940aa820c843f 0xb1c00081fd0176)))) (q (q (q (w 0x3741d780790116 0xcec196804b01be 0xf041fe84070716 0xfa41c081d3077a) (w 0xf3c0bd815107d6 0xd04226843708b2 0xd8c227845f043e 0x115c21482f9046e)) (q (w 0xb41d2400186ee 0x1e4095830b0632 0xf3c06f80dd0292 0x115c1a0845907be) (w 0x102c10683a483a7 0xc2c05581550756 0x5240e980a10256 0xdfc1c5804b01ba))) (q (q (w 0x11641ef83cf05a2 0x115c1a0844d086e 0xd8c1bb844f08be 0x4ac1d14155846e) (w 0x3740a4809f014a 0x55416384150096 0x8dc22c83df079e 0xddc22b842905f2)) (q (w 0x8ac24d838a82ab 0x5b40aa41d3865a 0x74c0c9800102de 0x115c21480cb05f2) (w 0xddc227842f08be 0xefc045400186c6 0xbe4125800082ab 0xc1422b84290196))))))) (q (q (q (q (q (q (w 0xbac23c400186ee 0x48e09181a28197 0xd520b7c10b0871 0x87c22c83df07f2) (w 0xc420d1c44f08be 0x6ac0a281390886 0x7141d7834f04c2 0xe040c38245071e)) (q (w 0x5ec0e3815107d6 0x87c22c83f90346 0x117c0e98113021e 0xbcc0b7844f085e) (w 0x10a4182800105ea 0xd8c0c9837708ae 0x68e0f984788003 0x11520e2c35f0929))) (q (q (w 0xc0c1ba830f0856 0x10c160421f86c6 0x98e1e784d884c3 0x374160c3cf08b1) (w 0x2841d042c786ea 0x61c1f581af0156 0x872168c15102f6 0x13c41cb42ef8616)) (q (w 0x121424a83058706 0xb041bb43078546 0x71606581c48583 0x10dc22c8263014e) (w 0xc1c1b18375089a 0x9ca0f1c00103c6 0x12c10d430984ca 0xcbc0af838c8633)))) (q (q (q (w 0x99404c841886ab 0x764177838c86bf 0x2ac001834d0806 0x53c22e841b0356) (w 0x44c178816f05a2 0x117c22c83f90326 0x115c1a08363089e 0x51c0ae82ad06ee)) (q (w 0x86a001c12b028a 0xb41d38145848a 0x1e404581550776 0x64c00180dd01be) (w 0x11641e782a50552 0xab41bb84570682 0xc22001c12b028e 0x1e40aa402d83f2))) (q (q (w 0x64c0a3c4e70117 0x5ec1eb83ec829f 0x5b41818161027e 0x9840a483110626) (w 0x1b20a7c14f0086 0x66c12380bb00c2 0x4fc1ea83d9075e 0x3c13083110606)) (q (w 0x52406f807902aa 0x64c0a7804702f2 0xf3c0b7845b09b2 0x3aa007c3b907be) (w 0x5ec0e483eb07a2 0xd2c0b0838902a2 0xc44189816d0352 0x51c02182610292))))) (q (q (q (q (w 0x872030c0a1014e 0x37c04582610496 0x116c1318061008e 0xf7c1e782a50326) (w 0x13241aa4061855a 0x7f400a406d865e 0xfac1da83a100a6 0x2ac0a4816d02f6)) (q (w 0xf7c06a80d30142 0x5440c381ac802b 0x44c036801508ba 0xd04001800f00c2) (w 0x11441fc842f08be 0xddc22c844f08ae 0x78c15482a5055a 0x1352000c3630002))) (q (q (w 0x10c0a64003807a 0x12c0a6400f8256 0x37c015808a802b 0x14e025814b01ba) (w 0x11641e783df001e 0x64c156806186ee 0x37c1ee814c8117 0x2ae1a084568143)) (q (w 0x22c18340bb843a 0x64c029408b8002 0x1f40164053801e 0x12c12280df043a) (w 0x109400183a3082a 0x3c02982a70556 0x115c1e783df0682 0x4045837508b2)))) (q (q (q (w 0x48a001c2a306c6 0xb606f814d00fa 0x115c1a0835f0439 0xbac143405386ee) (w 0x9cc03e80db013a 0xf3c029846f04ca 0x86c101821d03f2 0xbc422b83410096)) (q (w 0x1164151810f0216 0x182001c00306ee 0xb2029c0010326 0xb606883cf07be) (w 0xb6016845906ed 0xedc14e805101ed 0x92c1d183ab0442 0x1e40938249048a))) (q (q (w 0x52c17c82f50056 0x37406f800f029a 0xf3c1ef83d30852 0x12c1bb845908ae) (w 0x14c025802d039e 0x102a007c0030002 0x874122820d0752 0x4e40e3830b0432)) (q (w 0xd04087813b026a 0x534093814b08ae 0x117c025845907be 0xb61b18377089e) (w 0xb9c028c33f08c5 0x1860f0844a80a7 0x68c242802d0389 0x113421b810b0326)))))) (q (q (q (q (q (w 0x3c001800106ee 0x19c12880728003 0x124c000848c8007 0x3e03081ea8003) (w 0xb61e383f70361 0x1a203cc13b014e 0x6ec0ce408b800e 0x9c4117820081a7)) (q (w 0x1404680d584de 0x24604880de81d7 0x56426283350729 0xa0401b80ce81ef) (w 0xa2c07580cf8506 0x406980d104ca 0x9c40fc82188247 0x241e5809b081a))) (q (q (w 0x274064820301ba 0xa2c07582830502 0x4025812304ca 0x9c411782268193) (w 0x34c242412384de 0xd5c19040d38002 0x49e193833d0736 0x5041cd8357063d)) (q (w 0x49e1938127067a 0x372095c3f90875 0xa2c137402d805a 0x1e4248414184ca) (w 0x29c21080dd064e 0x34c02580010196 0xba411340798192 0x8ec03840c985c6)))) (q (q (q (w 0xa0402a801b00ce 0xad40648201044e 0x2641388141045e 0x11e423282650516) (w 0x44c085810309a2 0x22000c00100f2 0x5f427a401b811a 0xcfc0b3407982fe)) (q (w 0x34e02d80fa8193 0x50619982bd095d 0xd1a000c0010919 0x29c23d414780f2) (w 0x7ec196830c814f 0x8c4100414b86ce 0x8e411a8316829f 0x586220833a82ab))) (q (q (w 0x5e03a801700e5 0xa020b3c2cd05ed 0x11441b7416f85c2 0x115a0bdc2f5084e) (w 0xa5c1be419b8852 0xd94156817a8353 0x6ae102841482f7 0x9ca0e2c05900ed)) (q (w 0x99414241c784ce 0x28c05683aa8393 0x78e20f831a83b3 0x722106c2b90731) (w 0x2bc13e40cd819a 0x9b4010826e8393 0x21604280d88043 0xbf206cc2930969))))) (q (q (q (q (w 0xcf41cd421d84b2 0x99414680c28463 0xa0c12082848187 0x8bc13842398516) (w 0xa541be422f84de 0x9060c981c08477 0xa0a123c32706f1 0x132a01bc281006e)) (q (w 0xa82130c2650512 0x99c131c2d5070a 0xa1e0df837c84db 0x1da14bc26b006d) (w 0xa0214ec25700b6 0x9ac14142a18422 0xb360b8833a854f 0x8ea168c2b9095d))) (q (q (w 0xb74028423b837a 0x88c12680c880a3 0xbbe14883788193 0xbc6134808d0759) (w 0x2bc183c4a70359 0x562184c41d07ee 0xe5c1c9816b0396 0x216082808482d7)) (q (w 0xbda0b7c26b02dd 0x792086c24b021a 0xcda0abc15302ae 0x67a0e5c04b040e) (w 0x73c260419f812a 0x79e03e81e683cb 0xf32135c3f90999 0x8e2185c2650512)))) (q (q (q (w 0xdac208423984ca 0xc4e1b58404861b 0x1b20e9c36703a5 0x9a4075406d82ba) (w 0x74e11681d281d7 0xc42036c36700d9 0x8b6181812906d6 0x9aa18fc43f0909)) (q (w 0x84c188426b8276 0x5241b5826b086a 0x84e181813b0636 0x89a188c12d0331) (w 0x9f2159c2bd0566 0x28e103825f0146 0x97e1818207062d 0x78619a81e10731))) (q (q (w 0x66e1b7819b05f1 0x6a15ec20704f9 0x92c0cd401b8136 0x2ee05d836e8337) (w 0xb3e05482cf04f5 0x3b218bc1290331 0xb1420a40c5818a 0x4cc16c40ed8592)) (q (w 0x60405781ac8593 0xc86094814c85b3 0x4da196c10901b9 0x65a09bc183030a) (w 0xbca197c12906d6 0x2ac10d42f3854a 0x60e0c181968157 0xe8a199c06d07e9)))))))) (q (q (q (q (q (q (q (w 0x134a09cc3e30272 0x92417c433b855a 0x2e41d142a98552 0xeac105827c8173) (w 0x5b409f41d983b2 0x522105c149029a 0x61c1f2402f805e 0x82e1ea820a830f)) (q (w 0x4fa0c1c1d10305 0x814103822107b6 0xa6014802e827f 0x9f401580270291) (w 0x2f400440278052 0xbe1ab839a8053 0x2f622c83f90959 0x12cc13ec1f50989))) (q (q (w 0x2160548084868f 0x56208fc11f08e1 0x89a0f4c1ef03d2 0xc3a0f7c2e505da) (w 0x93417e42ed8656 0x7260f181c885fb 0x7740fb827d0349 0x30401441a5834a)) (q (w 0xe601c80088053 0x10ca060c2530601 0x79418941e38496 0xcd40f541e5832a) (w 0x94e1f8819483ef 0x9f619a81630685 0x12ea032c17d00c9 0x6f41be431383ee)))) (q (q (q (w 0x6ce0d983228687 0x65a01ec03d01b9 0xa340624323824a 0xb3e12e82ce818b) (w 0x84a1a5c36b0621 0x82409f42138252 0x7d40f680f6827f 0x10dc1cf821281ef)) (q (w 0x4ae095831a83eb 0xc7207bc38301ed 0x72605781c906a2 0xbda09ec1dd0279) (w 0x10bc0f241dd842a 0xdea0f2c129097e 0x9a403d41c18382 0x12c16080de80f7))) (q (q (w 0x84e1e784da8413 0x4b41a581fd0789 0x8561b58316825b 0x872160c3f705b1) (w 0xe8410541218242 0xf6056803c8417 0x222056c0af08ed 0x105a044c39d0776)) (q (w 0x1c205ac3a3016a 0x1f420c421d80c6 0x65216cc1e50826 0xcba0f3c41303ce) (w 0x6fc24043178302 0x118c11e8344837f 0xcd40b182b3067e 0xc4c1c181eb02d6))))) (q (q (q (q (w 0x2f41b9423d83e2 0x56c21e83308627 0x7f40f5830f016a 0x12141a8818503f6) (w 0xc4c19781290826 0x73c23c82cb070e 0x113c21784590762 0xd941ba844d083a)) (q (w 0x7ac1898484861f 0x11e418784bb066a 0xfe420e8306861f 0xc1e1ba8459089a) (w 0x2dc165831386c6 0x9ca198c4790637 0x12c19b414f829e 0x5460b68150866b))) (q (q (w 0x86a129c25301bd 0xd3c095421b899e 0x7241a9831d035e 0x9cc0fc830c8257) (w 0xe4a0e4c3590656 0xcbc1ac835105da 0x4a421782b905b2 0x8340e4839685b3)) (q (w 0x79403e82d9039e 0x113c1d8842f0572 0xb5411841c988b2 0x83609d84ee83cb) (w 0x11f416180b70625 0x83424b80f70462 0xd8c1ba844d086e 0x1840f584890706)))) (q (q (q (w 0xa4c20440618932 0x2340a742d9812a 0x99c13180f1000a 0xb441a38051044e) (w 0xb640e1813d0282 0x160d382b907ce 0x78416c81eb08d1 0xf0c0d2414f8572)) (q (w 0x89c13382d504e6 0xb440a082b900a2 0x3c41368226834b 0xae41f3834700a2) (w 0x4f40d2808d0282 0xc12028c0d10386 0xc1a028c0510572 0x2bc09540f18586))) (q (q (w 0x832095c13b040e 0x121209ec26b0876 0xb420d2c46b0476 0x18424141e183ee) (w 0x12ec13e81ea80c3 0xca4242832b0672 0xc54135821f04be 0x10dc22c812906da)) (q (w 0xc3a0fbc373089a 0x7dc248823103de 0x7de0a08383091e 0x3de24080f70661) (w 0x120407b800f0909 0x3e1b681f700c2 0x18612482ab05f1 0x2d207bc17d02b1)))))) (q (q (q (q (q (w 0x20a058c4170162 0x10c26d40838086 0x2ce05980b88087 0x13bc1d7817102c1) (w 0x72424040b584be 0x124205cc36306e2 0xe920acc4850256 0x2e40074161840e)) (q (w 0x3be13380ee8173 0x5c6054810501b9 0x3c1b68051029d 0x3c1b6800480a3) (w 0x1605c80510172 0x3e13282890501 0x9e2028c1350271 0x2e60aa8237069e))) (q (q (w 0xa0c14282e90421 0x27c05283aa8273 0x424232409f8442 0x5b40a640a588f2) (w 0x426094804b09ba 0xc92023c0470659 0xad4077414f86b6 0x5560ea832281df)) (q (w 0x2d20b6c44703d5 0x10dc0a582bd0536 0xf1c11b842f083a 0xecc06e821b0792) (w 0xfca0a5c2070606 0x9d20bec3ef03ea 0xabc17d41c98576 0x9c20fbc2d303eb)))) (q (q (q (w 0xa4c0e4421b8516 0x117c270832e8393 0x8fc037421f897e 0xb8c153406f80ee) (w 0x8fe132821a846f 0x994011801f0435 0xafc15a8226803f 0x86e10784a48047)) (q (w 0x142060c2b70181 0x554040808703a2 0xec40d784bd098e 0x1460c0836107f2) (w 0x5561b082ad0335 0x3e607c81cd01f5 0x66e156810705e9 0x10b2088c11102a9))) (q (q (w 0x556181822d0276 0x6520d7c08f0391 0x6a20aec15f02ba 0xbc19241a9837e) (w 0x5bc14b8210805f 0x994146828082df 0x7261288226837f 0x31e0c880c7036d)) (q (w 0xa12049c09309e5 0xaca0c8c265006a 0xb3427641b780a6 0x5dc23141cd8962) (w 0x59a0b5c38302d6 0x8d405c4167848a 0x5b60c5816c8173 0xf6041803d0745))))) (q (q (q (q (w 0x87a041c36b0259 0x5cc034412d86ce 0x7920b9c07700e2 0xb6c01b4177870a) (w 0x7d616b81f483cb 0x11341fc84370941 0x4ee09d836f08b2 0x66049835d0031)) (q (w 0x7d4229824d044d 0x24e08d82930182 0x36613382af01b1 0xd9c0fd81d30175) (w 0x51610281448237 0xfdc20e84d70359 0x3de0bf80f683a7 0x5aa0fac05909c5))) (q (q (w 0x2a413f416b836e 0x81609a83fa836f 0xb1a108c2dd05f9 0x43c057804b06c6) (w 0x7de14481f6843f 0x6607280e10031 0x11aa028c12900a1 0x12fc0f340e1837a)) (q (w 0xa8c09640e58252 0x130c10a40e581ca 0x79e0008480837b 0x123a0edc1db01f5) (w 0x123211ac32705de 0xdea126c2470516 0xcd2070c48501c2 0xc9c19e81b30406)))) (q (q (q (w 0x934242837b046a 0x82070c43901c2 0x91a010c0d50046 0xcc0a741b3852a) (w 0x53e0d9846a8067 0x17a053c0af014d 0x17e03a807102ca 0xba038c257028d)) (q (w 0x74c18482030586 0x136401683c70266 0x1192016c04b015e 0x44c23c81ef00e2) (w 0xcf4000802d0216 0x53c11a8481024e 0x6f2000c32701c2 0x69c0e0402d8096))) (q (q (w 0x64c0a780d101c2 0x3dc00b40018002 0x11404380da802f 0x11604c8480805f) (w 0x1c611282e102dd 0x76a03ac18f0901 0x4bc24040998132 0x3de0d0848081c3)) (q (w 0x120204bc0970901 0x25424041278376 0x2360468480812b 0x120204dc09b0901) (w 0x62c240412f8372 0x51e0ef84808267 0x12020a7c40f0901 0x111c24041658862))))))) (q (q (q (q (q (q (w 0x5a60b4848082df 0x55a075c0eb0901 0xbc424041578326 0x6e00d84808317) (w 0x3e20c7c19f0901 0x5b424040f98326 0x36606c848082db 0x120200cc0190901)) (q (w 0x2642404193850e 0x67e04383108133 0x68616a82b10241 0x1ea0d9c26901a9) (w 0x29c243407b80ea 0x15400140a7815a 0x71427a400380f2 0x13a202ac06500f2))) (q (q (w 0x16c10e4065824e 0x660718018815b 0x632071c3690305 0x2ac1b74183854a) (w 0x63a055c3610496 0xcca0c6c133025e 0x42419080e30056 0x426025812909ca)) (q (w 0x5340a4806d02a1 0x9740ec844480db 0x81c21b80b5039a 0x1242051c41d0146) (w 0xc403940b58002 0xac105403180ee 0x20c06d8185026e 0xec41e78129042a)))) (q (q (q (w 0x1394025844f085e 0x662015c45907be 0x22039c081030a 0x53a01cc039019a) (w 0x2b200fc09b003e 0x64409c408384ae 0x50a04dc00104ca 0x12f2056c0c702ea)) (q (w 0xa82008c0130022 0x119a009c2db03ca 0x31e236847f008e 0x3a40fb80c1044d) (w 0xa7411340c18512 0x34e08e80d2819b 0x3a6065810b08d5 0x33201ec07f0079))) (q (q (w 0x27a001c003009e 0xf3c26c81670552 0x10a4085818308b2 0x1164025821308ae) (w 0x5ac24a407f8216 0xfe42558484813f 0xa0c04e837708b2 0x336235828d04ca)) (q (w 0x4a402880730211 0x117c2428181033e 0x113c1ef83b1085e 0x3341b2837708b2) (w 0x1fc0d14051813e 0x3141bb809f08d6 0xeaa039c48f00a2 0xfe40c182210312))))) (q (q (q (q (w 0x27c04e842908b2 0x2fc01b80090016 0x914132828d0506 0x86401f82170492) (w 0x80c039816503f2 0xddc22b8341037e 0x40c10781728017 0x11e4005849108ca)) (q (w 0x78c00c801d0486 0x2fc00482170276 0xdc10181f9013a 0xa340df81650506) (w 0xd8403982650186 0xddc22b8341013e 0x9dc0f3848508d6 0x314235400b80e6))) (q (q (w 0x9dc0f3800b0033 0xbfa005c48f00e6 0x37418c81030486 0x116422b83cf0682) (w 0x32200ec04b06ee 0x86c185836d0652 0x9bc157822f044e 0x2c14481e50036)) (q (w 0x7400c805104ca 0x80c130809d0512 0x34a005c00b001e 0x47414e400f811e) (w 0x6e0bd84708033 0x9941468095045d 0x89c0a08494803b 0xde00582e705c2)))) (q (q (q (w 0x119400781cf01c9 0xa8c17b824b0036 0xb0c22b842905ea 0xb841138377089e) (w 0x11ac146800b05ce 0x22c0fa400f806e 0x23c07c80f302a6 0x11c412b805b057e)) (q (w 0x89c086810708ca 0x11ac16180cb0206 0xddc22b8429001e 0xb84113814105d6) (w 0x11aa007c00b05ce 0xb84113800f003a 0xda007c00b05ce 0x10bc1d883df0212))) (q (q (w 0x10c26c844f08be 0x8240408459079e 0x3a200dc00f06ee 0x6c0f3401d81a2) (w 0x2c13b800f003a 0x2e00582db091e 0x3e238810708f1 0x94403381f503d1)) (q (w 0x1c056401b822e 0x95411340078002 0x12c048401d849e 0x7541f14037845a) (w 0x8dc113403f83a2 0x60410a401b8036 0x14614783428087 0xf2c09b839f09c9)))))) (q (q (q (q (q (w 0x37c01681fd02be 0x4a401b82530142 0x20c00d402d8096 0xc7c23281390136) (w 0x42c08984d108f2 0xa2c13280010206 0x504113401b834e 0x6d411c403780a6)) (q (w 0x6c0164053833a 0x4c091848f00fa 0x674038824100a6 0x11ac24882650516) (w 0x552009c4930002 0x8fc24f81f90406 0x994147808f0042 0x14424280010922))) (q (q (w 0x108c0be81968037 0xdac09481810036 0x42488485092a 0xa3c038803700a2) (w 0x4e24980130002 0x1da00dc06700bd 0xb5400e402180ba 0x1a200ec2fb0602)) (q (w 0x58c02c84df0062 0xb607d80f902ae 0x124a018c0130919 0x4ac2424037816a) (w 0x14e0188051806e 0xdc01881cb0346 0x1760f98052806f 0x7415d810508e1)))) (q (q (q (w 0x2a40a58103014a 0x78424a805d08f2 0xdc05a848f0522 0x124c02980310096) (w 0x4f4242401d88d6 0x123405a801d0476 0x22009c4930026 0xb04226401d8366)) (q (w 0x4a018c01306ee 0x125201bc48d0016 0x14e0098037000a 0x37202ec00b0919) (w 0x1274165810b03ba 0xc421c405f8152 0x8a40d54031806e 0xb0c11380b1036e))) (q (q (w 0xaec0d081210422 0x3f424b8473018e 0xb2034c0a9059e 0x964108822700b6) (w 0x40c23880a50576 0x1f4034848f02ee 0xbc06e80db0206 0x3f404280a900be)) (q (w 0xf3c02983870062 0x10a4226841d08b2 0x4c025837308ae 0x57400a402d806e) (w 0x4ac1ef802b024a 0x4c1bb84590762 0x5404380a2802b 0x58418c80b90456))))) (q (q (q (q (w 0x10dc1a08037040e 0xddc2268457083a 0x562358013005a 0xbca015c0630011) (w 0x8cc07d402d858a 0x92c02080ba805f 0xda018c01306ca 0x4c1b28371017a)) (q (w 0x34018806c8083 0xfc0d680b30022 0xc5c021820501c6 0x10bc1ef83f90252) (w 0xdc22c83b10302 0xd941b8844f08be 0x222006c01300a6 0xd4c0c281fd004e))) (q (q (w 0x4a41978413032a 0xf7c227801501a2 0x113420e84590762 0x46009836506e2) (w 0x11e2006c00d0909 0x3424780410126 0x4fa006c485002a 0xc8426e80ab02f2)) (q (w 0x92c02481fb005a 0x340d3846503c6 0x10a41a0845907be 0xd9401b837108ae) (w 0xdc00284950026 0x1bc01140278026 0x7ac02c817f01f6 0x38c0e7806d0076)))) (q (q (q (w 0x3424a81290022 0x117c22c83b107be 0x113c217808f000a 0x4c1b2803706e2) (w 0x123c013811d00d6 0xba006c471002a 0xaec01b8011039e 0x3408f808f035e)) (q (w 0x4b2006c471002a 0x3d4211848f055a 0xd941b8844f001a 0x4c01b8005092a) (w 0x4414980e48023 0x3402981d7002a 0x4c1b28371089e 0x1e0038038801b))) (q (q (w 0x722008c00d00f5 0x2402680550032 0x1e400180290022 0x340778115012a) (w 0x46103813a8007 0x4e0e982c90361 0x6c40d68135030d 0x1d404680f6802b)) (q (w 0x56c00a4019801a 0x8e01e8208802b 0x43c011806101d9 0xa2c00340238676) (w 0x1e00681270266 0x3da013c00d01c1 0x3404b402f801a 0xde00680448063))))))))) (q (q (q (q (q (w 0x4ca01cc00d00e9 0x340a3403b801a 0xfe006816e807b 0x3aa020c00d02d1) (w 0x340f34043801a 0x14e006818a808b 0x36202ac00d02d9 0x3404c405b801a)) (q (w 0x18e006812e80c3 0x6a2034c00d024d 0x3404a406b801a 0x1be006819280db) (w 0x632032c00d00c9 0x3400f4071801a 0x7e01c8008801b 0x4c201cc05d0925))) (q (q (w 0xd7406a403f807e 0x1ce03e80d680bb 0x10e1328043019d 0x11aa017c03f005d) (w 0x5425c403f80e2 0x1a401b8054802b 0x13400c800880e3 0xba004c0e7009e)) (q (w 0x39c027804d003e 0x35401a80328033 0x9c25c401d803a 0x5fc12b8020803f) (w 0x14c01581008043 0x89c17281c7053e 0x1b425c80210402 0x94400d40218052)))) (q (q (q (w 0x7200dc0210446 0xcf4036801b0012 0x7fc02b80248013 0xb941c282308043) (w 0x7b400b4025844e 0x84012825100ce 0x260368009009e 0x1b400d80190039)) (q (w 0x26004801f067a 0x2200bc29500dd 0x18c02a40098232 0x174017401980da) (w 0x6c01884b88037 0x6e14c81c3006e 0x10541f080b30029 0x46c0a2802d03fa))) (q (q (w 0x1194024824b03c6 0x11641fc846b0006 0xd04227845f085e 0x11e41a484570852) (w 0xe00284950636 0x11ac248800908c9 0x11e400184710222 0x10dc24a820d0636)) (q (w 0x123c246844d000a 0xe242800b0692 0xc249801708d5 0x2c1b6801a8007) (w 0x122c10f84748013 0x540118470802b 0x34402f84790012 0x107422c83cf000a))))) (q (q (q (q (w 0xddc22b8429089a 0x26005848d091e 0x123c00480510089 0x7c401e40038006) (w 0x11c2004c0f5007e 0x10e416580090336 0xd2424a84570852 0x2c247848d000a)) (q (w 0x124a002c003034e 0xc0d38005034a 0x123402f81a2800b 0x107422c83cf0016) (w 0xddc22b8429089a 0x340034009891e 0x1cc24e40078926 0x124400782070082))) (q (q (w 0x4025803b08f2 0x7cc24784eb00d2 0x1c246849300e2 0xc0028009047a) (w 0x8c41ab80128003 0x96c0914003867a 0xc16182dd04f6 0x441fc841d0922)) (q (w 0xd2405b8459089a 0x124c01c847906c6 0x16c149806b0126 0x16235848500da) (w 0x4002801908d5 0x30407f8042800b 0x1e130828905b6 0xd8c24280f10005)))) (q (q (w 0x11340688007014e 0x5641bb845907f2 0x121405780028013 0xfe40ac800905be) (w 0x1441bb8459089a 0x40688007091a 0x1640304003800a 0x11c423281030576)) (q (w 0x2a40b88047058e 0x7cc23c81eb03e2 0xd8c2468459079e 0x124c025800b06ee) (w 0x4002800300ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2733475 : (runProg 5 (evenMask 217) (s2733475,get4 s2733475 0) p2733475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  intro h20 h28 h32 h36 h42 h44 h56 h59 h63 h64 h95 h96 h106 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R (R Z4071 u32 32) u96 96) u114 114)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u120 := (R (R (R Z4075 u32 32) u56 56) u96 96)
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3601,(R u1 Z3 1)⟩,⟨Z462,(R Z2217 u123 123),(R (R Z4035 u32 32) u96 96),Z462⟩,⟨Z772,(R Z2487 u128 128),Z772,Z772⟩,⟨(R u57 Z1239 57),(R u57 Z3112 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3722,(R u65 Z70 65)⟩,⟨Z515,Z2325,Z515,Z515⟩,⟨Z818,(R Z2642 u123 123),Z818,Z818⟩,⟨(R Z1338 u122 122),Z3319,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u36 Z154 36),(R u101 Z1995 101),Z3820,(R u36 Z154 36)⟩,⟨Z543,(R u106 Z2374 106),Z543,Z543⟩,⟨(R (R Z983 u81 81) u84 84),(R (R u120 Z2906 120) u128 128),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1441 u84 84) u96 96),Z3422,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩⟩,⟨⟨Z309,(R u57 Z2083 57),Z3875,Z309⟩,⟨Z596,(R u127 Z2420 127),Z596,Z596⟩,⟨(R u21 Z1080 21),(R u57 Z2947 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1544,Z3517,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u36 Z1774 36),Z3642,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z481 u42 42),(R u106 Z2250 106),Z4056,(R Z481 u42 42)⟩,⟨Z782,(R u50 Z2548 50),Z782,Z782⟩,⟨(R u57 Z1251 57),Z3178,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1905,Z3762,(R u1 Z92 1)⟩,⟨Z519,Z2343,Z519,Z519⟩,⟨(R u50 (R u20 Z898 20) 50),(R (R (R Z2697 u84 84) u100 100) u114 114),(R u50 (R u20 Z898 20) 50),(R u50 (R u20 Z898 20) 50)⟩,⟨Z1355,Z3326,Z1355,Z1355⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u36 Z2022 36),Z3835,(R u36 (R u20 Z160 20) 36)⟩,⟨Z556,Z2387,Z556,Z556⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u57 Z2918 57),(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R Z1470 u31 31),Z3433,(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩,⟨⟨(R Z352 u69 69),(R u121 (R u106 Z2100 106) 121),Z3924,(R Z352 u69 69)⟩,⟨Z617,Z2426,Z617,Z617⟩,⟨(R u85 Z1107 85),(R u57 Z2953 57),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u95 Z1591 95),Z3545,(R u95 Z1591 95),(R u95 Z1591 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1814 u97 97) u100 100),Z3661,(R u1 Z44 1)⟩,⟨Z499,(R u106 Z2261 106),(R (R Z4072 u32 32) u96 96),Z499⟩,⟨Z792,(R (R u50 Z2565 50) u52 52),Z792,Z792⟩,⟨(R u121 Z1277 121),(R Z3184 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1937 101),Z3780,(R u65 Z115 65)⟩,⟨Z525,Z2359,Z525,Z525⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R (R Z2777 u53 53) u56 56),(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3339,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z2047 120),Z3860,(R Z270 u5 5)⟩,⟨Z565,(R Z2408 u63 63),Z565,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2927 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1507,Z3443,Z1507,Z1507⟩⟩,⟨⟨Z401,(R (R u106 Z2167 106) u122 122),(R (R Z3946 u32 32) u96 96),Z401⟩,⟨(R Z665 u69 69),Z2450,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u21 Z1142 21),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3564,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3670,(R u65 Z64 65)⟩,⟨(R u106 Z504 106),(R Z2274 u100 100),Z4138,(R u106 Z504 106)⟩,⟨Z808,(R (R Z2616 u52 52) u59 59),Z808,Z808⟩,⟨(R Z1312 u28 28),(R (R Z3210 u122 122) u128 128),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1961 37),Z3789,(R u65 Z130 65)⟩,⟨Z532,(R u106 Z2367 106),Z532,Z532⟩,⟨(R u20 Z944 20),Z2806,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1423,Z3399,Z1423,Z1423⟩⟩,⟨⟨Z287,(R u120 Z2057 120),Z3864,Z287⟩,⟨(R (R Z588 u28 28) u44 44),Z2413,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2940 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1521 u32 32),Z3505,(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2191 u44 44) u59 59),(R (R Z3966 u32 32) u96 96),(R u1 Z408 1)⟩,⟨Z719,(R (R Z2461 u44 44) u64 64),Z719,Z719⟩,⟨(R u20 Z1188 20),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1712,Z3578,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1765,Z3602,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z470,(R Z2219 u123 123),Z4041,Z470⟩,⟨Z777,(R u57 (R u50 Z2490 50) 57),Z777,Z777⟩,⟨(R u57 Z1242 57),(R u127 (R u121 Z3132 121) 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1889 101),Z3752,(R u65 Z71 65)⟩,⟨Z516,Z2329,Z516,Z516⟩,⟨Z883,(R Z2645 u123 123),Z883,Z883⟩,⟨(R Z1339 u122 122),Z3321,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u20 Z155 20),Z2011,Z3823,(R u20 Z155 20)⟩,⟨Z545,Z2382,Z545,Z545⟩,⟨(R (R Z985 u81 81) u84 84),(R (R u120 Z2907 120) u128 128),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1445 u84 84) u96 96),Z3427,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩⟩,⟨⟨Z331,(R (R Z2086 u33 33) u42 42),Z3881,Z331⟩,⟨Z599,Z2421,Z599,Z599⟩,⟨(R u85 Z1104 85),(R u57 (R u50 Z2948 50) 57),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1545,Z3521,Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z35,Z1785,Z3651,Z35⟩,⟨(R Z484 u42 42),(R u106 Z2252 106),Z4063,(R Z484 u42 42)⟩,⟨Z784,(R u50 Z2560 50),Z784,Z784⟩,⟨(R u121 Z1265 121),(R Z3179 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1906 37),Z3763,(R u1 Z102 1)⟩,⟨Z520,Z2344,Z520,Z520⟩,⟨(R u50 (R u20 Z899 20) 50),Z2753,(R u50 (R u20 Z899 20) 50),(R u50 (R u20 Z899 20) 50)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3327,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u36 Z2029 36),Z3854,(R u36 (R u20 Z161 20) 36)⟩,⟨Z557,Z2389,Z557,Z557⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u57 Z2923 57),(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R u95 (R u85 Z1475 85) 95),Z3436,(R u95 (R u85 Z1475 85) 95),(R u95 (R u85 Z1475 85) 95)⟩⟩,⟨⟨Z353,(R u121 Z2102 121),(R (R Z3925 u32 32) u96 96),Z353⟩,⟨(R Z640 u5 5),(R u127 Z2427 127),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u85 Z1111 85),(R u57 (R u50 Z2955 50) 57),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3546,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1822 36),Z3663,(R u1 Z45 1)⟩,⟨(R u106 Z500 106),(R u106 Z2262 106),(R (R Z4076 u32 32) u96 96),(R u106 Z500 106)⟩,⟨Z795,(R (R u50 Z2567 50) u52 52),Z795,Z795⟩,⟨Z1288,(R (R Z3205 u122 122) u128 128),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1938 101),Z3782,(R u65 Z117 65)⟩,⟨Z528,(R u106 Z2361 106),Z528,Z528⟩,⟨Z936,(R u120 Z2793 120),Z936,Z936⟩,⟨(R u95 Z1372 95),Z3341,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨(R Z271 u5 5),(R u120 Z2051 120),Z3861,(R Z271 u5 5)⟩,⟨Z566,Z2409,Z566,Z566⟩,⟨(R u85 Z1060 85),(R u57 Z2928 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1510,Z3458,Z1510,Z1510⟩⟩,⟨⟨Z403,(R (R u106 Z2168 106) u122 122),Z3954,Z403⟩,⟨(R Z670 u69 69),(R (R Z2456 u44 44) u64 64),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3568,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3697,(R u65 Z65 65)⟩,⟨(R u106 Z505 106),(R u37 Z2287 37),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z810,(R (R Z2618 u52 52) u59 59),Z810,Z810⟩,⟨(R Z1314 u28 28),(R (R u127 (R Z3258 u123 123) 127) u128 128),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨Z141,(R u101 Z1985 101),Z3792,Z141⟩,⟨Z538,(R u106 Z2368 106),Z538,Z538⟩,⟨(R u20 Z945 20),(R (R (R Z2830 u53 53) u56 56) u63 63),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1424,Z3412,Z1424,Z1424⟩⟩,⟨⟨Z288,Z2064,Z3866,Z288⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 Z2414 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1076,(R u121 Z2942 121),Z1076,Z1076⟩,⟨Z1532,Z3506,Z1532,Z1532⟩⟩,⟨⟨Z455,(R (R Z2193 u44 44) u59 59),Z3971,Z455⟩,⟨Z723,(R Z2484 u128 128),Z723,Z723⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z3579,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1770 36),Z3613,(R u65 Z21 65)⟩,⟨Z471,(R Z2220 u123 123),(R (R Z4050 u32 32) u96 96),Z471⟩,⟨Z778,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z778,Z778⟩,⟨(R u57 Z1245 57),(R u127 (R u121 Z3143 121) 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z87,(R u101 Z1895 101),Z3756,Z87⟩,⟨Z517,Z2332,Z517,Z517⟩,⟨(R u20 Z894 20),(R Z2646 u123 123),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1340 u122 122),Z3322,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u36 Z156 36),(R u36 Z2016 36),Z3825,(R u36 Z156 36)⟩,⟨Z548,Z2383,Z548,Z548⟩,⟨(R u20 Z990 20),(R (R u120 Z2909 120) u128 128),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u21 Z1452 21),Z3428,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z334,(R u121 (R u106 Z2093 106) 121),(R (R Z3903 u32 32) u96 96),Z334⟩,⟨Z600,(R u127 Z2424 127),Z600,Z600⟩,⟨(R u85 Z1105 85),(R u57 Z2950 57),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1548 u96 96),Z3524,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1791 u33 33),Z3656,(R u1 Z37 1)⟩,⟨(R u106 Z495 106),(R u106 Z2253 106),(R (R Z4069 u32 32) u96 96),(R u106 Z495 106)⟩,⟨Z786,(R (R u50 Z2562 50) u52 52),Z786,Z786⟩,⟨(R u121 Z1268 121),(R Z3180 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1907 37),Z3775,(R u1 Z103 1)⟩,⟨Z521,Z2345,Z521,Z521⟩,⟨(R u50 Z903 50),(R u50 Z2770 50),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3328,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z172,(R u120 Z2045 120),Z3858,Z172⟩,⟨Z558,Z2391,Z558,Z558⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u57 Z2925 57),(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R u85 Z1481 85),Z3437,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z375,(R (R u106 Z2164 106) u122 122),Z3933,Z375⟩,⟨Z645,(R u127 Z2428 127),Z645,Z645⟩,⟨(R u21 Z1130 21),Z3052,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3547,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩⟩,⟨⟨⟨Z61,(R u36 Z1825 36),Z3665,Z61⟩,⟨(R u106 Z501 106),(R u106 Z2265 106),(R (R Z4077 u32 32) u96 96),(R u106 Z501 106)⟩,⟨Z804,Z2594,Z804,Z804⟩,⟨(R Z1309 u28 28),(R (R Z3206 u122 122) u128 128),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1959 37),Z3783,(R u65 Z118 65)⟩,⟨Z530,(R u106 Z2362 106),Z530,Z530⟩,⟨(R u20 Z941 20),(R u120 Z2794 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u95 Z1373 95),Z3373,(R u95 Z1373 95),(R u95 Z1373 95)⟩⟩,⟨⟨Z284,Z2052,Z3862,Z284⟩,⟨Z570,(R u127 Z2411 127),Z570,Z570⟩,⟨(R u85 Z1062 85),(R (R u57 Z2929 57) u59 59),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1518,Z3500,Z1518,Z1518⟩⟩,⟨⟨Z404,(R (R u106 Z2169 106) u122 122),Z3959,Z404⟩,⟨Z671,(R (R Z2458 u44 44) u64 64),Z671,Z671⟩,⟨(R u95 (R u85 Z1166 85) 95),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),(R u95 (R u85 Z1166 85) 95),(R u95 (R u85 Z1166 85) 95)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3570,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3716,(R u65 Z68 65)⟩,⟨Z512,(R u37 Z2291 37),Z512,Z512⟩,⟨Z814,Z2630,Z814,Z814⟩,⟨(R Z1336 u122 122),Z3317,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u20 Z149 20),(R u101 Z1986 101),Z3813,(R u20 Z149 20)⟩,⟨Z539,(R u106 Z2372 106),Z539,Z539⟩,⟨(R u20 Z946 20),(R u127 (R u120 Z2837 120) 127),(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1430,Z3413,Z1430,Z1430⟩⟩,⟨⟨Z289,(R u57 Z2076 57),Z3868,Z289⟩,⟨(R (R Z590 u28 28) u44 44),(R u127 Z2416 127),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1077 21),(R u121 Z2944 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1533,Z3512,Z1533,Z1533⟩⟩,⟨⟨Z459,(R (R Z2194 u44 44) u59 59),Z3972,Z459⟩,⟨Z724,(R Z2485 u128 128),Z724,Z724⟩,⟨(R u120 Z1218 120),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u50 (R u36 Z1728 36) 50),Z3593,(R u50 (R u36 Z1728 36) 50),(R u50 (R u36 Z1728 36) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u36 Z1773 36),Z3620,(R u65 Z25 65)⟩,⟨Z473,(R Z2222 u123 123),Z4055,Z473⟩,⟨Z781,(R u50 Z2547 50),Z781,Z781⟩,⟨(R u57 Z1248 57),Z3158,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3760,(R u1 Z90 1)⟩,⟨Z518,Z2333,Z518,Z518⟩,⟨(R u50 (R u20 Z896 20) 50),(R u120 Z2678 120),(R u50 (R u20 Z896 20) 50),(R u50 (R u20 Z896 20) 50)⟩,⟨Z1341,Z3323,Z1341,Z1341⟩⟩,⟨⟨(R u20 Z158 20),Z2020,Z3830,(R u20 Z158 20)⟩,⟨Z554,Z2386,Z554,Z554⟩,⟨(R u20 Z1001 20),(R (R u120 Z2910 120) u128 128),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u21 Z1456 21),Z3432,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z335,(R u121 (R u106 Z2096 106) 121),Z3911,Z335⟩,⟨Z611,(R u127 Z2425 127),Z611,Z611⟩,⟨(R u85 Z1106 85),(R u57 (R u50 Z2951 50) 57),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1550 u96 96),Z3525,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1808,Z3658,(R u1 Z40 1)⟩,⟨(R u106 Z498 106),Z2259,(R (R Z4070 u32 32) u96 96),(R u106 Z498 106)⟩,⟨Z790,(R (R u50 Z2563 50) u52 52),Z790,Z790⟩,⟨(R u121 Z1271 121),(R Z3181 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1936 101),Z3776,(R u1 Z104 1)⟩,⟨Z522,(R u106 Z2356 106),Z522,Z522⟩,⟨Z926,(R u50 Z2771 50),Z926,Z926⟩,⟨(R (R Z1365 u28 28) u59 59),Z3338,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z178,Z2046,Z3859,Z178⟩,⟨Z559,Z2395,Z559,Z559⟩,⟨(R u21 Z1050 21),(R u57 Z2926 57),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1500,Z3439,Z1500,Z1500⟩⟩,⟨⟨Z400,(R (R u106 Z2166 106) u122 122),Z3940,Z400⟩,⟨Z648,Z2444,Z648,Z648⟩,⟨(R u21 Z1133 21),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u95 Z1596 95),Z3563,(R u95 Z1596 95),(R u95 Z1596 95)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3668,(R u65 Z62 65)⟩,⟨Z502,Z2268,Z4134,Z502⟩,⟨Z805,(R (R Z2615 u52 52) u59 59),Z805,Z805⟩,⟨(R Z1310 u28 28),(R (R Z3207 u122 122) u128 128),(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1960 37),Z3784,(R u65 Z129 65)⟩,⟨Z531,(R u106 Z2366 106),Z531,Z531⟩,⟨(R u20 Z943 20),(R (R Z2804 u114 114) u117 117),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1391 u123 123),Z3375,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z286,(R u120 Z2053 120),Z3863,Z286⟩,⟨(R Z587 u44 44),Z2412,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1066 85),(R u121 Z2939 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1519,Z3501,Z1519,Z1519⟩⟩,⟨⟨Z405,Z2170,Z3965,Z405⟩,⟨Z695,(R (R Z2460 u44 44) u64 64),Z695,Z695⟩,⟨(R u95 (R u85 Z1170 85) 95),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u95 (R u85 Z1170 85) 95),(R u95 (R u85 Z1170 85) 95)⟩,⟨(R (R u95 Z1600 95) u96 96),Z3572,(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1879 37),Z3721,(R u65 Z69 65)⟩,⟨Z513,(R u101 Z2311 101),Z513,Z513⟩,⟨Z816,(R Z2641 u123 123),Z816,Z816⟩,⟨(R Z1337 u122 122),Z3318,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u101 Z1988 101),Z3818,(R u36 (R u20 Z151 20) 36)⟩,⟨Z542,(R u106 Z2373 106),Z542,Z542⟩,⟨(R Z962 u17 17),(R u127 (R u120 Z2840 120) 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1436,Z3417,Z1436,Z1436⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z2080 57),Z3874,(R Z298 u69 69)⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 Z2418 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1543,Z3515,Z1543,Z1543⟩⟩,⟨⟨Z460,(R (R Z2195 u44 44) u59 59),Z3974,Z460⟩,⟨(R u95 Z756 95),(R Z2486 u128 128),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u120 Z1224 120),(R u57 Z3111 57),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z1756 106),Z3598,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2733475 ok2733475)
