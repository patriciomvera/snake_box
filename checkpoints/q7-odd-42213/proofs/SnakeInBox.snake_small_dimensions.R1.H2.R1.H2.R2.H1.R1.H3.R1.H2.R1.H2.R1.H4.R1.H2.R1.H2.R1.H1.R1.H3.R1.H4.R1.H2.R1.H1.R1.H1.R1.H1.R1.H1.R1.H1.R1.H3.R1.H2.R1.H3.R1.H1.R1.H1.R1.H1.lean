import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2678450 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 33538661834773) (lf 1062975421309026468) (lf 123159530176596)) (node (lf 1543675923) (lf 1564855) (lf 17181884648) (lf 1543675923)) (node (lf 84122707067016) (lf 14966972615) (lf 3457321) (lf 84122707067016)) (node (lf 1333088032240467976) (lf 1810525) (lf 3506533) (lf 1333088032240467976))) (node (node (lf 13221666949) (lf 1396149973036711958) (lf 9076870068535266164902) (lf 13221666949)) (node (lf 10182836929063844724740) (lf 6778560517) (lf 1711436586065690684) (lf 10182836929063844724740)) (node (lf 122058542629006) (lf 6107603027) (lf 3408183) (lf 122058542629006)) (node (lf 7315267629) (lf 16980386013) (lf 3252619) (lf 7315267629))) (node (node (lf 1677795335) (lf 12819325107) (lf 1957999) (lf 1677795335)) (node (lf 117110136283269) (lf 117661570228358) (lf 17249050849) (lf 117110136283269)) (node (lf 125905692598437) (lf 990910679573217476) (lf 3244363) (lf 125905692598437)) (node (lf 7449600047) (lf 15101321431) (lf 92368640737296) (lf 7449600047))) (node (node (lf 9731940485) (lf 1548469) (lf 2023603) (lf 9731940485)) (node (lf 118207768879239) (lf 14027432133) (lf 3227925) (lf 118207768879239)) (node (lf 10847144907794660253702) (lf 8191327264458147414166) (lf 3391835) (lf 10847144907794660253702)) (node (lf 11879686313) (lf 6913040483) (lf 123156577386536) (lf 11879686313)))) (node (node (node (lf 9798992004) (lf 1387137825643986964) (lf 1612349146651181094) (lf 125358687682646)) (node (lf 14161207443) (lf 17248526513) (lf 2056315) (lf 14161207443)) (node (lf 1269907) (lf 16040714383) (lf 3195179) (lf 1269907)) (node (lf 1044931881915957412) (lf 53332555767885) (lf 3457383) (lf 1044931881915957412))) (node (node (lf 4764917767) (lf 100617327796375) (lf 15638257833) (lf 4764917767)) (node (lf 12147925139) (lf 125908377182341) (lf 1153060609606910172) (lf 12147925139)) (node (lf 1351717) (lf 14430150867) (lf 3522871) (lf 1351717)) (node (lf 11879686309) (lf 16980353229) (lf 3375485) (lf 11879686309))) (node (node (lf 22541666230281) (lf 16845856923) (lf 131407143362735) (lf 22541666230281)) (node (lf 30238247673863) (lf 5436383241) (lf 3227907) (lf 30238247673863)) (node (lf 125906229502117) (lf 990910679573102740) (lf 3375445) (lf 125906229502117)) (node (lf 16040468655) (lf 1843297) (lf 92369177608216) (lf 16040468655))) (node (node (lf 9731956871) (lf 2072765) (lf 1859795) (lf 9731956871)) (node (lf 118209782145171) (lf 15906480325) (lf 3473689) (lf 118209782145171)) (node (lf 100616656707719) (lf 9076798001593970114710) (lf 3408225) (lf 100616656707719)) (node (lf 3691421747) (lf 55531981545509) (lf 100067638165556) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 103366241173652) (lf 131407143526599) (lf 1835104)) (node (lf 1220629) (lf 140750240579760) (lf 1007707) (lf 1220629)) (node (lf 120956615032972) (lf 6510223437) (lf 3178801) (lf 120956615032972)) (node (lf 1044931881915941000) (lf 12839492374438441861196) (lf 3211631) (lf 1044931881915941000))) (node (node (lf 13355786375) (lf 1107986125593821334) (lf 68726792429645) (lf 13355786375)) (node (lf 12147957909) (lf 5839118407) (lf 1153060608667254972) (lf 12147957909)) (node (lf 55528894308389) (lf 981902380739747986) (lf 3350935) (lf 55528894308389)) (node (lf 15906218149) (lf 6510338139) (lf 3506557) (lf 15906218149))) (node (node (lf 84122371432583) (lf 68723570810925) (lf 1007667) (lf 84122371432583)) (node (lf 47832446984199) (lf 180325276221448) (lf 3350935) (lf 47832446984199)) (node (lf 1026919682631049348) (lf 1540282755446358038) (lf 3490133) (lf 1026919682631049348)) (node (lf 12819226767) (lf 1585320401457348640) (lf 123155503644696) (lf 12819226767))) (node (node (lf 927837190414786694) (lf 16980091053) (lf 2023655) (lf 927837190414786694)) (node (lf 118209782145159) (lf 1695823) (lf 3227941) (lf 118209782145159)) (node (lf 127005875364007) (lf 15101272277) (lf 3539297) (lf 127005875364007)) (node (lf 12282405043) (lf 1603340847750348836) (lf 1474612) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 9076870068535266394310) (lf 1884262)) (node (lf 29138736029701) (lf 5704884293) (lf 138555311210682) (lf 29138736029701)) (node (lf 10403111055) (lf 123159329751184) (lf 3473717) (lf 10403111055)) (node (lf 1532079) (lf 16980353243) (lf 3482023) (lf 1532079))) (node (node (lf 13355901063) (lf 4094124083) (lf 139104127590573) (lf 13355901063)) (node (lf 117110136316053) (lf 56630687948871) (lf 210014909087806) (lf 117110136316053)) (node (lf 10773348923201055662084) (lf 1531274456545771540) (lf 3457353) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 6376087639) (lf 3408255) (lf 3288719399))) (node (node (lf 92918464454789) (lf 1548475) (lf 1666398938913718322) (lf 92918464454789)) (node (lf 10268893319) (lf 1794255) (lf 3514795) (lf 10268893319)) (node (lf 56628540153895) (lf 122610110881991) (lf 3424599) (lf 56628540153895)) (node (lf 1450033) (lf 1153045214564942032) (lf 98967321215016) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 1432179320012849198) (lf 16577781943) (lf 7674638247921714299016)) (node (lf 1261021641035644936) (lf 14027448519) (lf 3326247) (lf 1261021641035644936)) (node (lf 1035927981531652230) (lf 104576584825608357357961242) (lf 3375461) (lf 1035927981531652230)) (node (lf 12282388627) (lf 130307497435301) (lf 126456051843126) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 29140480991253) (lf 1892455) (lf 125358553464916)) (node (lf 1812111379) (lf 1564847) (lf 17181884632) (lf 1812111379)) (node (lf 118757524684948) (lf 16040714439) (lf 3506473) (lf 118757524684948)) (node (lf 1333091880732508168) (lf 53332555817045) (lf 3539301) (lf 1333091880732508168))) (node (node (lf 13221798021) (lf 1396146124410372118) (lf 9076870067985174806694) (lf 13221798021)) (node (lf 10268876947) (lf 125908377247941) (lf 1711436586065559612) (lf 10268876947)) (node (lf 122058542596238) (lf 5704933395) (lf 3424567) (lf 122058542596238)) (node (lf 4094009381) (lf 139103053717709) (lf 3449251) (lf 4094009381))) (node (node (lf 2751537159) (lf 12819325083) (lf 7449927759) (lf 2751537159)) (node (lf 1237015) (lf 126457663250566) (lf 2105569) (lf 1237015)) (node (lf 99517145063557) (lf 990910679573217428) (lf 3260747) (lf 99517145063557)) (node (lf 11879702695) (lf 14967070935) (lf 100065222246416) (lf 11879702695))) (node (node (lf 11611021453) (lf 16980091061) (lf 2056419) (lf 11611021453)) (node (lf 118209782161559) (lf 14832771277) (lf 3375385) (lf 118209782161559)) (node (lf 10847144912193109417990) (lf 9076798002144061571222) (lf 3277149) (lf 10847144912193109417990)) (node (lf 11879686289) (lf 194620404039779) (lf 125355600674856) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 11363464594523139899412) (lf 1612345298024710182) (lf 1753174)) (node (lf 12013756563) (lf 12752224432) (lf 1024123) (lf 12013756563)) (node (lf 1532059) (lf 8781650092566125265038) (lf 3244331) (lf 1532059)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 3178861) (lf 8560081976655523119240))) (node (node (lf 4765048839) (lf 855784546461073558) (lf 15638241449) (lf 4765048839)) (node (lf 14295408787) (lf 116561924366468) (lf 1153060609606910140) (lf 14295408787)) (node (lf 29140078370853) (lf 14295916691) (lf 3178813) (lf 29140078370853)) (node (lf 15906250925) (lf 9298167940976811344076) (lf 3391869) (lf 15906250925))) (node (node (lf 1677860873) (lf 9224227824150620029082) (lf 16040706222) (lf 1677860873)) (node (lf 47830433718279) (lf 180325276237892) (lf 3252619) (lf 47830433718279)) (node (lf 125906229436549) (lf 1761367) (lf 3391829) (lf 125906229436549)) (node (lf 12819226791) (lf 53332689952801) (lf 98966247473176) (lf 12819226791))) (node (node (lf 96216999387271) (lf 12685058221) (lf 1859763) (lf 96216999387271)) (node (lf 12282159239) (lf 13758931085) (lf 3490073) (lf 12282159239)) (node (lf 127005875314855) (lf 14564384981) (lf 3440993) (lf 127005875314855)) (node (lf 3959857203) (lf 1603340847750594628) (lf 123157382692916) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 99517749035156) (lf 131407143526567) (lf 138553498501216)) (node (lf 29138736029715) (lf 17181425840) (lf 1007675) (lf 29138736029715)) (node (lf 120958896783508) (lf 6510223377) (lf 3375413) (lf 120958896783508)) (node (lf 163831125229612) (lf 15101305051) (lf 3244399) (lf 163831125229612))) (node (node (lf 11208351879) (lf 1107989974220062870) (lf 68726792429613) (lf 11208351879)) (node (lf 14295441557) (lf 6912925767) (lf 8255168575) (lf 14295441557)) (node (lf 55528088969221) (lf 1744981) (lf 3375433) (lf 55528088969221)) (node (lf 15906349229) (lf 53332690001999) (lf 3539325) (lf 15906349229))) (node (node (lf 92918464454791) (lf 1423171021246464044) (lf 811091) (lf 92918464454791)) (node (lf 10268893331) (lf 181425459019852) (lf 3416479) (lf 10268893331)) (node (lf 1368103) (lf 1540278906820018198) (lf 3539285) (lf 1368103)) (node (lf 16040583343) (lf 1585320401457250336) (lf 125354526933016) (lf 16040583343))) (node (node (lf 97316511015053) (lf 1564735) (lf 2023639) (lf 97316511015053)) (node (lf 1253401) (lf 6376005711) (lf 3309861) (lf 1253401)) (node (lf 127005875298439) (lf 14564368537) (lf 3195235) (lf 127005875298439)) (node (lf 12550840499) (lf 130307766132933) (lf 138550545711156) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 34638307680279) (lf 9076870068535266394278) (lf 138553901154406)) (node (lf 46730922074117) (lf 6778626117) (lf 2072701) (lf 46730922074117)) (node (lf 104463940632718) (lf 123159329734800) (lf 3506485) (lf 104463940632718)) (node (lf 12483674284) (lf 139103322218709) (lf 3359091) (lf 12483674284))) (node (node (lf 13356032135) (lf 8254890043) (lf 138554371768524) (lf 13356032135)) (node (lf 12147925125) (lf 56630687883271) (lf 210014908956734) (lf 12147925125)) (node (lf 10773348927599370608644) (lf 1531270608053633044) (lf 3490121) (lf 10773348927599370608644)) (node (lf 4228259887) (lf 6376054863) (lf 3441023) (lf 4228259887))) (node (node (lf 92919001325701) (lf 16980091067) (lf 2056439) (lf 92919001325701)) (node (lf 12282175639) (lf 14631420108) (lf 3547567) (lf 12282175639)) (node (lf 56627600613383) (lf 119311441649815) (lf 3473751) (lf 56627600613383)) (node (lf 1369121227842879504) (lf 1153045214564909264) (lf 100066832859176) (lf 1369121227842879504))) (node (node (lf 936845489248256140) (lf 12819325111) (lf 16577650871) (lf 936845489248256140)) (node (lf 1261025489527685128) (lf 14966989007) (lf 3375401) (lf 1261025489527685128)) (node (lf 1384489) (lf 14967070875) (lf 3391845) (lf 1384489)) (node (lf 12550824083) (lf 1062977070778040516) (lf 1490998) (lf 12550824083))))) (node (node (node (node (lf 1204357) (lf 1387141674136125476) (lf 61029808136231) (lf 1736788)) (node (lf 10134659219) (lf 12819292335) (lf 16510681304) (lf 10134659219)) (node (lf 118757524684936) (lf 13893165199) (lf 3522857) (lf 118757524684936)) (node (lf 1333091880732491784) (lf 68725987057755) (lf 3359079) (lf 1333091880732491784))) (node (node (lf 2617319431) (lf 1396149973036613654) (lf 15638257893) (lf 2617319431)) (node (lf 99516071190675) (lf 117111747289221) (lf 14020088513050138345532) (lf 99516071190675)) (node (lf 999903581216882830) (lf 6107619411) (lf 3473719) (lf 999903581216882830)) (node (lf 7315234853) (lf 14832804045) (lf 3187075) (lf 7315234853))) (node (node (lf 22541666164741) (lf 16845889723) (lf 7449927727) (lf 22541666164741)) (node (lf 30238247673875) (lf 5436399685) (lf 3162371) (lf 30238247673875)) (node (lf 125906229469349) (lf 972894631594852500) (lf 3293515) (lf 125906229469349)) (node (lf 12819243183) (lf 14967038159) (lf 126453501706256) (lf 12819243183))) (node (node (lf 13758505101) (lf 1548461) (lf 2056403) (lf 13758505101)) (node (lf 12282159251) (lf 15906513101) (lf 3408153) (lf 12282159251)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 3318163) (lf 100617059377319)) (node (lf 11879653521) (lf 15504023779) (lf 126455112319016) (lf 11879653521)))) (node (node (node (lf 1409359877) (lf 1387141674136010772) (lf 1612349146650951718) (lf 125359358771296)) (node (lf 14161240211) (lf 140750240579760) (lf 8389615707) (lf 14161240211)) (node (lf 1794203) (lf 1712209) (lf 3309867) (lf 1794203)) (node (lf 1044928033423917192) (lf 68725987057741) (lf 3309933) (lf 1044928033423917192))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 128108541542568) (lf 10134560903)) (node (lf 117110136283283) (lf 125358017388676) (lf 1153060609606779068) (lf 117110136283283)) (node (lf 55528357437477) (lf 14698602707) (lf 3211583) (lf 55528357437477)) (node (lf 12684992677) (lf 1826911) (lf 3416479) (lf 12684992677))) (node (node (lf 2751602697) (lf 1548349) (lf 1007715) (lf 2751602697)) (node (lf 47832447000599) (lf 180324605132808) (lf 3293443) (lf 47832447000599)) (node (lf 810742502202318980) (lf 52232641372183) (lf 3424597) (lf 810742502202318980)) (node (lf 11745419407) (lf 1585320401457348688) (lf 116558433779736) (lf 11745419407))) (node (node (lf 11745239183) (lf 139100905971885) (lf 1728691) (lf 11745239183)) (node (lf 14429642887) (lf 15906611405) (lf 3522841) (lf 14429642887)) (node (lf 127004935774343) (lf 15101272279) (lf 3490145) (lf 127004935774343)) (node (lf 3959873587) (lf 1603340847750594596) (lf 125356405981236) (lf 3959873587)))) (node (node (node (lf 9463472261) (lf 846776247694688404) (lf 127008828350631) (lf 1867876)) (node (lf 46730922074131) (lf 17181409456) (lf 16980599003) (lf 46730922074131)) (node (lf 120958896783500) (lf 123709085573265) (lf 3391797) (lf 120958896783500)) (node (lf 1433773) (lf 139103053766869) (lf 3285391) (lf 1433773))) (node (node (lf 13355835527) (lf 9076653868811560468630) (lf 1639370194458083372) (lf 13355835527)) (node (lf 99516071190661) (lf 5839052807) (lf 7449862207) (lf 99516071190661)) (node (lf 55528894341157) (lf 51132995510293) (lf 3408201) (lf 55528894341157)) (node (lf 15906218125) (lf 6510338135) (lf 3359103) (lf 15906218125))) (node (node (lf 92919001325703) (lf 1423205656064114732) (lf 811059) (lf 92919001325703)) (node (lf 100615582834835) (lf 1695949) (lf 3449251) (lf 100615582834835)) (node (lf 30239724216359) (lf 1540282755446259734) (lf 3359063) (lf 30239724216359)) (node (lf 16040452239) (lf 1585320401323032608) (lf 126454038577176) (lf 16040452239))) (node (node (lf 792713258540826760) (lf 4228341815) (lf 2023607) (lf 792713258540826760)) (node (lf 13745439023113) (lf 7449747535) (lf 3211559) (lf 13745439023113)) (node (lf 819750800968704134) (lf 15101272217) (lf 3228003) (lf 819750800968704134)) (node (lf 12148170899) (lf 130307766132901) (lf 123157516910646) (lf 12148170899)))) (node (node (node (lf 13221601413) (lf 34638307581975) (lf 8781695141208057757862) (lf 2064508)) (node (lf 46732801155093) (lf 6778691653) (lf 68727732019293) (lf 46732801155093)) (node (lf 122056126677134) (lf 1728595) (lf 3522869) (lf 122056126677134)) (node (lf 3288703013) (lf 15101305045) (lf 3391859) (lf 3288703013))) (node (node (lf 1122313) (lf 12819341499) (lf 130307430383788) (lf 1122313)) (node (lf 14295408773) (lf 127008023109831) (lf 17249050849) (lf 14295408773)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 3539273) (lf 99517413531813)) (node (lf 7449485359) (lf 123710025195735) (lf 3506559) (lf 7449485359))) (node (node (lf 684626317392527492) (lf 16980091067) (lf 2023651) (lf 684626317392527492)) (node (lf 14429659287) (lf 7315529805) (lf 3383707) (lf 14429659287)) (node (lf 56628540203047) (lf 122609976533143) (lf 3490135) (lf 56628540203047)) (node (lf 11879702697) (lf 1153045214430691536) (lf 116559507521576) (lf 11879702697))) (node (node (lf 936845489248239752) (lf 1564859) (lf 17248887001) (lf 936845489248239752)) (node (lf 1261025489527668744) (lf 16040730831) (lf 3408169) (lf 1261025489527668744)) (node (lf 22542605918217) (lf 14698569883) (lf 3424613) (lf 22542605918217)) (node (lf 837769598330101906) (lf 1062977070778040484) (lf 138550679928886) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 1387141674136125460) (lf 1612349146651181126) (lf 123159664394326)) (node (lf 14161191059) (lf 17248542897) (lf 17181769944) (lf 14161191059)) (node (lf 118757524668552) (lf 16040845519) (lf 3162411) (lf 118757524668552)) (node (lf 128104447385737) (lf 68725718605909) (lf 3424615) (lf 128104447385737))) (node (node (lf 2617434119) (lf 105015642841255) (lf 128108608659625) (lf 2617434119)) (node (lf 117108257235091) (lf 125907840311429) (lf 1711436585126035516) (lf 117108257235091)) (node (lf 53328528744465) (lf 5839151123) (lf 3506487) (lf 53328528744465)) (node (lf 7315365933) (lf 16980353237) (lf 3219847) (lf 7315365933))) (node (node (lf 1677795333) (lf 12550824091) (lf 1648378493358686254) (lf 1677795333)) (node (lf 47830433718291) (lf 4765294601) (lf 3187075) (lf 47830433718291)) (node (lf 125905424130181) (lf 990909030104334484) (lf 3342667) (lf 125905424130181)) (node (lf 11879702671) (lf 1008928926708973774) (lf 1179664) (lf 11879702671))) (node (node (lf 11610988677) (lf 16980091053) (lf 2056371) (lf 11610988677)) (node (lf 14429642899) (lf 14832738501) (lf 3424537) (lf 14429642899)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 3375457) (lf 127005338443943)) (node (lf 1466419) (lf 1876069) (lf 1376296) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 103366241173668) (lf 128108608413863) (lf 126458870415456)) (node (lf 7748434236364146507923) (lf 17181425852) (lf 8389615675) (lf 7748434236364146507923)) (node (lf 103364428988556) (lf 6510223439) (lf 3326251) (lf 103364428988556)) (node (lf 1044931881915957384) (lf 68725718556749) (lf 3342701) (lf 1044931881915957384))) (node (node (lf 11208302727) (lf 1107989974220161174) (lf 1941613) (lf 11208302727)) (node (lf 10268876933) (lf 1630279) (lf 1139548160517701820) (lf 10268876933)) (node (lf 29139809902597) (lf 14430134419) (lf 3309887) (lf 29139809902597)) (node (lf 11611185293) (lf 53332690034775) (lf 3441021) (lf 11611185293))) (node (node (lf 2751668233) (lf 68723570860085) (lf 1007699) (lf 2751668233)) (node (lf 47832446984211) (lf 180325276237832) (lf 3326211) (lf 47832446984211)) (node (lf 1026915284316102788) (lf 1540282755446358086) (lf 3473749) (lf 1026915284316102788)) (node (lf 16040452263) (lf 12986944728738600452128) (lf 117657945423896) (lf 16040452263))) (node (node (lf 13892722831) (lf 16980091061) (lf 1126035161941164210) (lf 13892722831)) (node (lf 14429905047) (lf 15906480269) (lf 3178789) (lf 14429905047)) (node (lf 100617059360903) (lf 14564384921) (lf 3514795) (lf 100617059360903)) (node (lf 3691405331) (lf 1603336999258325028) (lf 126455917625396) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 131407143297191) (lf 138553766936676)) (node (lf 46732801122323) (lf 1613893) (lf 16980598971) (lf 46732801122323)) (node (lf 120958896734348) (lf 123159329751244) (lf 3424565) (lf 120958896734348)) (node (lf 1532077) (lf 14832853205) (lf 3342703) (lf 1532077))) (node (node (lf 11208417415) (lf 4228358203) (lf 139104127590605) (lf 11208417415)) (node (lf 117108257235077) (lf 6912794631) (lf 210014909087838) (lf 117108257235077)) (node (lf 55528894275589) (lf 1531274456545771588) (lf 3424585) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 6510338127) (lf 3383707) (lf 8707709976289488437388))) (node (node (lf 84122371432581) (lf 12685107381) (lf 679987) (lf 84122371432581)) (node (lf 118207768879251) (lf 1794253) (lf 3482023) (lf 118207768879251)) (node (lf 30239321546759) (lf 119311441748167) (lf 3408215) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 1153045214564942040) (lf 1245208) (lf 8781505959783715618958))) (node (node (lf 936828446616682632) (lf 4228309039) (lf 16577781975) (lf 936828446616682632)) (node (lf 1261025489527685140) (lf 7449731143) (lf 3309863) (lf 1261025489527685140)) (node (lf 1035923583082487942) (lf 1008925627905638552) (lf 3342691) (lf 1035923583082487942)) (node (lf 12550856883) (lf 128108474179749) (lf 125356540198966) (lf 12550856883)))) (node (node (node (lf 11074183301) (lf 1396149973036711974) (lf 9076843046387410583718) (lf 11074183301)) (node (lf 46732801122309) (lf 5704818693) (lf 1711436586065690716) (lf 46732801122309)) (node (lf 122058542629014) (lf 5839167571) (lf 3359031) (lf 122058542629014)) (node (lf 4094042157) (lf 139103322218701) (lf 3506547) (lf 4094042157))) (node (node (lf 22541666164743) (lf 16845873339) (lf 138554371571884) (lf 22541666164743)) (node (lf 14295670933) (lf 127008023044231) (lf 2105597) (lf 14295670933)) (node (lf 95119098552453) (lf 121510599237843) (lf 3195211) (lf 95119098552453)) (node (lf 7449468967) (lf 123710025162959) (lf 3539327) (lf 7449468967))) (node (node (lf 756683911430455428) (lf 12685058221) (lf 2023635) (lf 756683911430455428)) (node (lf 100615582834823) (lf 7315497029) (lf 3178773) (lf 100615582834823)) (node (lf 56628540137479) (lf 9076798002144061571270) (lf 3539287) (lf 56628540137479)) (node (lf 11879702673) (lf 1859683) (lf 117659019165736) (lf 11879702673))) (node (node (lf 1204243) (lf 12819292335) (lf 140753999036632) (lf 1204243)) (node (lf 119307280507017) (lf 14027448463) (lf 3424553) (lf 119307280507017)) (node (lf 1333091880732508196) (lf 9224371956933029675162) (lf 3457381) (lf 1333091880732508196)) (node (lf 1482805) (lf 1044961022799544484) (lf 117661971955796) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba30fc2b3069d 0x11841194621874e 0x168c2b5422b8456 0xf44273c4e70467) (w 0x2741c580f70c47 0x189e0f8822e8c4b 0x18a605d8143042d 0xd42315c48b0975)) (q (w 0x113c25d462d863e 0x15ee2d6857a8c5f 0x138c26e855506a9 0x81a319c0fb0c63) (w 0x84231ac1e9013a 0x16dc2aa463784c2 0x88a31dc5330c73 0x1624293840b08aa))) (q (q (w 0x156c2ae84d709b2 0x18f6159815906aa 0x138c31fc5b70a3d 0x19060f480f70442) (w 0x15a4321c5ad0b55 0xe341e8849f0c8b 0x55410f46478862 0x142c09c819304ee)) (q (w 0x132426384cb09de 0x106a324c001098a 0x138a325c46108d6 0x1144110464d8c72) (w 0x13642dd85270976 0x193e2ac855d09aa 0xd0a328c45706a1 0x882329c4a908ca)))) (q (q (q (w 0xc7c19c465583d2 0x29405a80088caf 0x196e2db85b48cb3 0xd861b0845f06cd) (w 0xd9e13e82830335 0x19762aa85b70a91 0x159a29fc5a70a7d 0x16d62da865f8b6e)) (q (w 0x197419d466187a6 0x13742cd84588cc7 0x19962d185168b37 0x199e2c485990ab5) (w 0x152a334c45307dd 0x19b62b4866b8b5a 0xd3c32fc65f0aa9 0x15b62b7856c8cdf))) (q (q (w 0x822338c48b096d 0x168c2a64673801a 0x136428d82088ceb 0x113c25b46778aa2) (w 0x134c2b483d48cf3 0x1184108467b8a96 0x19fe0f0819a8cfb 0x822340c51f043d)) (q (w 0x15942a2468383d2 0x1a160c982d30a1a 0x120a343c4730905 0x7d4108468988ea) (w 0x22346c0ad0d17 0x98c256468f815a 0xe0412684ac8d23 0x64c268850e8d27))))) (q (q (q (q (w 0x1a5624b819a8a1f 0x145234bc1a90335 0x15bc28d46998b5a 0x19dc19d469b8aa2) (w 0x15fc2cc854e8cef 0x108234ec3ef0676 0x8aa34fc16b08f2 0x19ec19e46a182ca)) (q (w 0x1a8e2b785508cf7 0x12ea2c2c5b70b09 0x11b411846a58922 0x14340c946a788be) (w 0x78409e81908a1b 0x1aae05881068d53 0x16ba356c2690529 0x168c2d746658cca))) (q (q (w 0x1ac633284a28d5f 0xa2a347c0c10d1d 0x41a359c1cb0386 0xba421f46b5815e) (w 0xc041bd83c68d6f 0xd3a1bdc1230236 0x13742aa83c7876a 0xb4c29f85908d73)) (q (w 0x168c2ac453f888e 0x14de2d185368ab3 0xf4c16785918ad6 0x16ec2d185228d77) (w 0x1af625d821f0a47 0x142c35fc5a10991 0x6c421f46c18002 0x642361c3fb07fe)))) (q (q (q (w 0x1b1621f81ab0362 0x1502363c49908dd 0x1afe16980010d7e 0x11bc11782450931) (w 0x191425146c983f2 0x1b0a365c3d50c8b 0x7c410946cd8552 0x1ae635c85488d9f)) (q (w 0x1b462a585ad0a69 0x87a340c4dd0d01 0x9c40cd46d383d2 0x4c41f7425d84ba) (w 0x1b562da84ba84e3 0x1ada267c4d1099d 0xff40c883ff0356 0x2a400444d1828a))) (q (q (w 0x48c1ad84848daf 0x157236cc1cd0396 0x1b6e293855d8ade 0x24345c0a90d15) (w 0x7dc0cd46dd8c52 0x1b8624a846e8dbf 0x1202371c13107e1 0x19bc1e846e588e2)) (q (w 0x1b9e18f834e8cdf 0x88a322c64507a1 0x7a41aa86e98db6 0x14ea375c3b5019a) (w 0x136c276453b8ade 0xb3a376c0fd09db 0x9941b346ef809e 0xcf2378c2950526)))))) (q (q (q (q (q (w 0xa7419b46f3853a 0x19d633a85ae8deb 0x10bc14b849f067a 0xce237bc3fd07fe) (w 0x16bc2a884a3089e 0x145c28d84d509b2 0x132c26480008a2f 0x1bee12686348df3)) (q (w 0x115c26a854d0671 0x145c25182070b5e 0xc7c35c83388dfb 0x72c0e1828c8d73) (w 0x188e31180fc851b 0xb3237fc1970931 0x1c0e2ec8701809e 0x165a382c29d0bd9))) (q (q (w 0xa742fb47078a1e 0xb7e16f849e8e13 0x8ba36bc01f0dad 0x1c360b8870b8dbe) (w 0x2415582d70d91 0x1b261fd83fd0046 0x13fa387c1f1041d 0x91423742338466)) (q (w 0x66c38681f709ff 0x136c282471182e2 0x14a626d85288a0b 0x84431481f50011) (w 0x1c560b3819a8e27 0x178a138c2710bcd 0x14d42bf82710e02 0x152c2a784d309ae)))) (q (q (q (w 0x9c62f8809d067a 0x134c04e85350e05 0x127c0d885ab0dee 0xd6c364842f0e22) (w 0xc742298271090a 0x103c01d8471055e 0xccc245849b082a 0xd5c364427182d6)) (q (w 0x179a26bc48506b6 0x152c26985350e02 0x5ac1578271066e 0x1b2614e861484e3) (w 0x6c41ad83570e21 0x1b241fd83ff090a 0x103c2388271052e 0x452138c38b082a))) (q (q (w 0x27434141158216 0x734085819a8d07 0x6c41b38123023e 0x14720e6c3fb07fe) (w 0x154c34184db89b6 0x27437b833d0252 0xa5c1c5848b0be2 0xd641ad85fb039a)) (q (w 0x4dc30a41cd890a 0x142c26584c90002 0x9dc06480c50326 0x146c10f82230d06) (w 0x154426e84d90a3e 0x93c12881e90a92 0xe2c04e848b0dfa 0x132e0f2828a8993))))) (q (q (q (q (w 0x132426cc6c90679 0x13261c5809d02a6 0x17ea28ec6c10325 0x9c40e685f10992) (w 0x175c20a840f08e2 0x9c613086b2839b 0xaaa264c1490e1d 0xffc00d855185d2)) (q (w 0x1b060a284d107fa 0x12640cc84d702e9 0xcbc0fa82d708de 0xff401180090556) (w 0x1b0a26bc03b07f6 0x5d40cc849905ae 0x3a438847038936 0xcbc0fa846f0e06))) (q (q (w 0xffc0a4814b0012 0x65421f470388e2 0xcf404886cf02ea 0x1c0c14b83f905d2) (w 0x127c2d784d50a9a 0x103c01d842f0d82 0xe2c24d8333082a 0x135a26ac1cd0916)) (q (w 0x73426a83fd028a 0xccc20a840f08e2 0x145c10344d58936 0x142c0c9445188a2) (w 0x127c33a833889af 0x179c36487008a17 0x145e2a584d30a6a 0x13622a0c54105a5)))) (q (q (q (w 0x1b7226cc38b0a2e 0x95c0cd451784c2 0x73428b84d88a9b 0x13542eb803b055e) (w 0x7c436c817489ab 0xd6413085170422 0x153226cc03b090a 0x145e389826b84d6)) (q (w 0x103c23884d90399 0x128a0e6c4d50122 0x152c2d58337089e 0x119c10a44d589a6) (w 0x16b427244d98d22 0x7c10845158a2a 0x6b60d682108a9b 0x12022d5c09d0411))) (q (q (w 0x166429c45af897e 0x22e04581fc8a73 0x16ba360c6d10675 0x1b2620785af88e2) (w 0x1b3e027804b0b81 0x139e07e84e707a9 0x11fa36cc43907f9 0x19ac27246dd897e)) (q (w 0x131c26280008e07 0x131e0278180898b 0x734389c6c90c39 0x134c2a58338839b) (w 0x24431b44d389ca 0x1c3c36b82108a97 0x1b5e0b881f104d6 0x13a4280c5990a01))))))) (q (q (q (q (q (q (w 0x11c41bb84848e2f 0x734199840f0792 0x1c663748352839b 0x16aa38dc09d0d71) (w 0x1c0c07b471d89b6 0x145c0ba471f8672 0x14b629682788a2f 0x88a337c3b50cdd)) (q (w 0x59c28b472183d2 0x1a3e01d868f02d6 0xffa36bc6d702e9 0x13c07d47238552) (w 0x1a3c13886d68e4b 0x9c60e686050076 0x602347c09901f9 0x73430246d78262))) (q (q (w 0x137428f8222839b 0x147e1b5848489bb 0x1c9e0e6840f08e2 0x175c39386eb0c15) (w 0x1bae2fd82af02a6 0x45a393c06300f5 0x2f40cd826500ce 0x39409080090216)) (q (w 0x1cae140837a8e53 0x1ca424c833f08dd 0x484395810b0452 0xc1416c83c90502) (w 0xcfe01d82c10602 0x1ca61aa865f07a5 0x11c4242836b067d 0x7343648415081e)))) (q (q (q (w 0x1c420e6c6eb02e2 0x11ba19fc4650dfe 0x19ba364c32b03f2 0x23a337c385064a) (w 0x17c2375c0ab0212 0x15c20e6c271039a 0x9c61e880910dda 0x11ba376c08d0661)) (q (w 0xdcc24246ff8662 0x1cae1b784848e23 0xdec08482270dfd 0x89e182833f023a) (w 0x22c24c86ed08dd 0xc141bd811d0486 0x22e1b782c105b2 0x111a121c3010581))) (q (q (w 0xc04113433f8e0e 0x12141b782c105b2 0x103c01d84710e22 0x126c0e683c9082a) (w 0x22c24242278e26 0x7fc1e4803b0e22 0xec39582c08117 0x11c4113808b0602)) (q (w 0x126c0e68415081e 0x7f4363408b8e26 0x103c2388710844f 0x91c237437b839a) (w 0x90427f42478492 0xcc411382470242 0xb6418280db01a6 0xdec242836f0582))))) (q (q (q (q (w 0x1054207803b08e2 0x7fc389849b039a 0xd7412142278116 0x22e04582270076) (w 0x402113c65f0799 0x90604880c3007a 0x145a045c08b0be1 0xec32c82610d66)) (q (w 0x92613582108487 0x196412181f102e2 0x22e01d81cd0116 0x73612c82650335) (w 0xcda121c2e907f9 0xd12132c4a70cea 0x16dc2bc435d8652 0x129e06d822e86f7))) (q (q (w 0x9aa27fc2bd06ed 0x145e149828f03be 0xfd625583f5041d 0x121c241845b08c2) (w 0x19661b686868b6f 0x12ac23381a9041d 0x168c2dd465f8356 0x1a1e1b884828ceb)) (q (w 0x11c421283e5083d 0x1bb636882d08d8f 0x15f232cc4c30cb1 0xefc1af457d8d5e) (w 0x7c42a6870e8d5f 0x18b432e83388a9b 0x7cc0a7820e8dff 0xec1184707832e)))) (q (q (q (w 0xc0c22547138072 0x110c22286848e57 0x1cbe229840a8e5b 0x106a398c63b0599) (w 0x19741a9473387ca 0x1cd618f82b30cae 0xa4c14a827f0399 0x19d633a85868e6f)) (q (w 0xcea2c4c5990b11 0xf6a39cc31f0e0a 0xe4c1eb473b8782 0x15f42524393877a) (w 0x103c11843bd87e2 0x16642bf43f186ca 0x41400b8102894b 0x11c421284848afb))) (q (q (w 0x166605882168aff 0xd9c39ec1c30525 0xd9a39fc25f04d6 0x1d06147829503c6) (w 0x77c3a1c06d03ad 0x97c135873f06ce 0x5c4116473f8e82 0x1d1e1d084ac8e8b)) (q (w 0x92a3a4c27b0335 0xa5c1f7474b8216 0x5c00c82168e9b 0x1d46159860a8e9f) (w 0xd4c1f7837b0aa9 0xdee1f082b3053a 0x107a2aac1c50d2d 0x7cc2aa46978062)))))) (q (q (q (q (q (w 0x1d4e14a8211042e 0x84a3aac46b041d 0x133c000475788d6 0x1d6602682d0899f) (w 0x1cf613f873d0459 0x84a3adc1730461 0x73c116475d8296 0x189c0e582308ebf)) (q (w 0xf84204476183e2 0x1d8e23c86268813 0xb320d6c1ad0425 0x70c11546c18d82) (w 0xacc1f0840a8ecb 0x1da626186888ecf 0x8b23b5c3670525 0x168c2c3476d806e))) (q (q (w 0x9fc3b282928b0f 0x1bfe18f86fe8b47 0xd1231dc63b059d 0xa3a3b2c1070036) (w 0x185a3a9c2630ea6 0x11d4313476f853a 0x1dce23a84808ee3 0x18da28fc4730a3d)) (q (w 0x11d425347758162 0x197e136865e894f 0x2386c4790e19 0x141c0c94001899a) (w 0x64e2848192899b 0xb4a283c54305a5 0x151c16945098a8a 0xde62b0837885a7)))) (q (q (q (w 0xf8a2a1c57507c5 0x15cc1f145458aee 0x151e2ce845887c7 0xde222cc59f08b1) (w 0x16b42a343798b5a 0x13ae2b784ea8a8f 0x64a266c5a50999 0x169c1f141938b4e)) (q (w 0x13862d084e087c7 0x150a278c5a109e1 0x165428345438b42 0x62b280008a0f) (w 0x13e2284c5650a11 0x1c3411544f98a62 0x134621584d08a63 0x35606f80d50011))) (q (q (w 0x5ac2b0c479083d 0x15be29482208acb 0x6cc25645738b7e 0xad437c4575887a) (w 0x15de1a88355064e 0x18b22bac5750951 0x78c3a445958c9e 0x167614a828f03be)) (q (w 0x9740ef827f0525 0x30c1b242938b3a 0x168600f820e8b3f 0x66c2d2c70703e6) (w 0xa54147865f038a 0xc8435f45a78ea6 0x1c0c19e45ad8646 0x4a41f7470781fa))))) (q (q (q (q (w 0xcdc0488453042e 0x6c421e470d867a 0x19ac2bd870c8e93 0x1d2617687488e1b) (w 0x118425584ad041e 0xeb41b4477788b6 0x12b40d586948ef3 0x114437e41ab8962)) (q (w 0x11cc1b5848288a3 0x169e13185a68d2b 0x84400f81b1029d 0x12c42568467041e) (w 0x7cc2d28210803f 0x78c0ef819a8b4b 0x1bf606286f883c7 0x3e2352c3b10d49))) (q (q (w 0x102210ec183043a 0x25428e477b82b2 0x874096813302ae 0x23a099c1850306) (w 0x4240fa832f01ce 0xe0c169408f8152 0x1df60f185c2843b 0x3bc3bfc281045d)) (q (w 0x1e0e23d81f10f03 0x1e161c183b107a1 0xd0a3c3c04f0309 0xa741684789817e) (w 0x32437e478b809e 0x1e361c583d48dfb 0xab2129c52b04a5 0x1e3e1a382eb003a)))) (q (q (q (w 0x128a3c8c3c506c1 0x1334288448f891e 0x7c410841db83b6 0x1d0e14287428a23) (w 0x1022014c0290815 0xa20dec1bd0372 0xf841f54027804e 0x1e4e13082168053)) (q (w 0x12a23cac329068d 0xc3c1674797885e 0x1e6e01180088f33 0x6023cec31305a1) (w 0xc4416940118022 0x1e8613984ba8f3f 0x10d22c9c593088d 0x14423d1c5090b1a))) (q (q (w 0x164416847a5817e 0x102a3d3c3d30b23 0xa84166415b82b6 0x1e9613087a48543) (w 0x14323d4c70d0ad1 0x18403d47ab84ee 0xd1417382ac8f5b 0x1405687af8686)) (q (w 0xd1414b82cc8f63 0x2427480c10a72 0x30c07682af01f6 0xdac3d8836306be) (w 0xcda3d8c4730652 0xec428446698cd2 0xec42a047b3876e 0x1a0427d47b5876e)))))))) (q (q (q (q (q (q (q (w 0xd141c082708d03 0x9c6194836b0682 0x1ede194836b0685 0x1c0407d82af0b3d) (w 0x1c0638b80fa8b3f 0x9aa38bc2f9062d 0x1d0439f851703a6 0x30c15783688a2f)) (q (w 0x84407d82cd08da 0x1c3404884e50a6a 0x1ec239fc29d0e0e 0x11a420f47b1809e) (w 0xe2c30e47b986d2 0x1854027873f0f77 0x11cc30282610f7b 0x18123d8c4bf0f62))) (q (q (w 0x1cfc30a47bf8d2a 0x5ec3de801f0702 0x1ec43df8261009e 0x2fc3db473f88e6) (w 0x14dc2cf47b18702 0xf442b8856b09da 0x13c13882970f62 0xeb4239832906d6)) (q (w 0xe2c3d483d084e3 0x181430e829d04c2 0x9c430a84bf0a6f 0x14dc30a4271875a) (w 0x119c3a484aa8a6f 0x3f40488211042e 0xe041e8857109da 0x13c29b8263003e)))) (q (q (q (w 0x1cfc1d682710d2a 0x16441e6401f82f6 0x10cc0cf83bc84e3 0x9dc09981db025a) (w 0x13f42dc84bb04ea 0x1352096c48b09ca 0x1e4a099c70d049a 0x1edc17382ad0046)) (q (w 0xca41b580bf068a 0x14de3dd8604877b 0x17ea2b5c4bf077a 0xf2c30e812d0f06) (w 0xa7438685350f16 0x181430a804f024e 0x12fc1de82610ad6 0x145c2e3412d803e))) (q (q (w 0x7c093812d077b 0x4b631f8220803f 0x107c20c81cf02e9 0x15ae2d082108a2f) (w 0x12da2c8c32f0011 0x1d122cfc3d10b6a 0x2fc1244285850a 0x168603480748493)) (q (w 0x182a17ec2fd0895 0x12c3ce401f803e 0xa6c21883ea8d2b 0x1cfe17482ac8537) (w 0x437e815f0445 0x120a3a2c50d09ae 0xf4a3a4c47306de 0x8421e9c1270626))))) (q (q (q (q (w 0x74403847838162 0x120a08ec11f023a 0xdd423a811f897a 0x15d61f9857483a3) (w 0xb0a3adc4790eb5 0xbc34b478b8062 0x1aee15986ba8d2f 0xf442b3863906a1)) (q (w 0x73c20b81768f3b 0x12fc24147a98076 0x38c35383648f63 0xd8c18082c28d4f) (w 0x11cc19783650f77 0x14406c81048f7b 0x40c01681068f7f 0x84c0d6814e8f83))) (q (q (w 0x1cbe397861e829f 0x22e20c808b0835 0x1f0e30f865d0de9 0x1f1621283e507f5) (w 0xd923afc1d30ebd 0x5cc36347c78652 0x11d43b687708f93 0x78c378476d83e2)) (q (w 0x1b541e8425984b2 0x10941f2808a8dab 0x109424047cb88e2 0x133a3e7c4710f9b) (w 0x15dc3e8c0c70196 0x101a3e9c54105a6 0x102a3eac3550cce 0x9643a047d78cce)))) (q (q (q (w 0xf8414e869c84b3 0x1f6e0f1828a8fb3 0x1d7233ac6750971 0xc943ce47dd8176) (w 0xd4a1d7c385075e 0xf94237479d819a 0x1f860f482068fbf 0x1f8e1a080210685)) (q (w 0x1f9629285890815 0x1e6a35ac05b0d69 0xd1c10b821103ea 0x1f9e34d82068f37) (w 0xd923f4c145042d 0x9a425847eb88ee 0x1fbe1fc83468fdb 0xf6a2b7c56f0abd))) (q (q (w 0x136c2c14315862a 0xd8c180836487b7 0x1fc61ba81028603 0x1fce239836b06c5) (w 0x1fd62cd8513040d 0xd123fbc47108fd 0x120a173c34305ce 0x130c24347f98986)) (q (w 0x10943fb47fb86ea 0x1ff626d82088fef 0xdac1af803906c5 0xd923ffc4730652) (w 0x11c42414801806e 0x201602580fa9007 0xd0a403c3670515 0x1f9c19d48098656)))))) (q (q (q (q (q (w 0x202e0d9843e8fcf 0x3e2406c4290909 0x184087480f8e06 0x2046161835e821f) (w 0x1212409c32d06c5 0x244080481588ea 0xfac1c08796902f 0x1e5e101854687d7)) (q (w 0x8c240cc03b0585 0xc4353481b82d6 0x1c42353c47b005e 0x294109481d88ea) (w 0x7c42a5481f828a 0x208632882228a97 0xd841b182bf0b21 0x724225459188ee))) (q (q (w 0x5140f9820e9047 0x19fe0ee867e904b 0xb02413c4790459 0x20a620d841d08ee) (w 0x1d9c159817d0599 0x9d413b86849057 0x20be1b8847e905b 0x1592418c0230299)) (q (w 0x27c267483387ca 0xe2c26a4835812e 0x334328822089ab 0x181241bc6390c7e) (w 0xb6a41cc09d074e 0x1d4a41dc3a5072e 0x9442514753897e 0x20ce2138832907b)))) (q (q (q (w 0x20fe23182690955 0xd521bdc31f06f5 0x210615987670cce 0xd1a421c29d07dd) (w 0x5c4399474d8e9a 0x19e633c83508e67 0x412422c04901f9 0x10f425546a78d4e)) (q (w 0x1ba41a8439f873e 0x148e29184b88dd3 0x12da423c0910ded 0x41a424c48b076a) (w 0x95c412484b80b6 0x106c18182c0904b 0x213e0fb822c909b 0x10f617781b50879))) (q (q (w 0x12b2428c3b50799 0xbec1ee4853874e 0x215e248854690ab 0x1142399c4790e65) (w 0x76435648598716 0x2176126820490b7 0x22a3f9c3290fe5 0x11e4142408b88e2)) (q (w 0x1f7e23887de850b 0xa4a3dec0070f79 0x11e41f842938982 0xc6c16a831887e3) (w 0x107422e84208633 0x10760fa881e8637 0x16b441a821d066d 0xb34188830f0086))))) (q (q (q (q (w 0xb4a021c09f0596 0x1fba04fc3830712 0x12b425884d908ca 0x87605f826f074e) (w 0x11941a380230e7d 0x9bc34884d90962 0xcea210c3a7017e 0x10f408b44d98f2e)) (q (w 0x14723f7c4b1087b 0x6ec11b8081004e 0x88c0bf8209040a 0x14a428284db0da6) (w 0x8120ddc15903d2 0x136c0dd817f033e 0x67e0ac81e90a0a 0x6f40e0868102fd))) (q (q (w 0x20ddc77b02b2 0x88c00980270102 0x15ec31f820907de 0x7a427e84fb0d32) (w 0x4e0ac813107c2 0x7a426d8673033d 0x160c16383ee804f 0x4c013c181004e)) (q (w 0xf840ac840b0a1a 0x4e09881e90376 0xf840ac80270815 0x135c3968542804f) (w 0x12dc0d381c1046e 0xde42de849f0c56 0x155c2ae86430a8e 0x7bc06780830c5a)))) (q (q (q (w 0x8dc26b4081863e 0x18ac25b81a70382 0x157432185bd093e 0xad406883530aae) (w 0x20e26f84e1098a 0x18ac0d382370f55 0x157432185bd093e 0x69c26b419f8aae)) (q (w 0x9dc2cd85a9093e 0x2820ddc21b046e 0x12ec2dc85470402 0xd3c15985450376) (w 0x1be400084cf033e 0x20e04180d1019a 0x67e266858b0869 0x18ac0d3823704ee))) (q (q (w 0x157432185bd093e 0x204041862d0aae 0xa6414f829d063e 0x20e2a2859a8103) (w 0xacc067821b099e 0xd3c1a8862b056a 0xce20ddc6390cb6 0x16a42a484a30102)) (q (w 0xc7c14e829f0376 0x9dc0d3833e8103 0x128c15882b3046e 0xd3c31584b7093e) (w 0x1a8c31c865b0b62 0xc7c04083370a92 0x4de09b82088103 0xc7c14e86ed066d))))))) (q (q (q (q (q (q (w 0xce434d820c8377 0x12a42558381049a 0x80606686fe837b 0xfba10dc0cd0c79) (w 0x161429c84a51056 0xc7c37a85490a9e 0x18e4410433f87c2 0x19343ce43798c7e)) (q (w 0x33402782b301f2 0xcec41a809e8817 0xf6c1f744e18dea 0x193431643db8412) (w 0x33439a451d81ee 0x8dc11c821e8a87 0x8c1fb82ac843f 0xfde15984068473))) (q (q (w 0x33407c440787c2 0x9a41d087ee8b17 0x19ce15983528c7b 0x7be06781ef0445) (w 0x19ac1c782df066d 0x137c05042df8c86 0xbcc16740a1898a 0x4ea167c2b10dce)) (q (w 0x294081413b833a 0xc4c2e3419d81ae 0xe3e42a83d685e7 0x33406780d10141) (w 0xb4018836089bf 0x1a6e21588148d03 0x1812373c4430c31 0x582376c5d706e6)))) (q (q (q (w 0x8c227bc00109ee 0x33428e477b8c96 0xc3c15882ca8a3b 0x9dc29186d28f57) (w 0x822291c15d088a 0x640c4481f8262 0x6cc08b4019831e 0x20d42a241b5836a)) (q (w 0x107a410c2b3056a 0x215623b816d057e 0x8ac11781650dbd 0xa6435f46df88ea) (w 0x206e23c881a90bf 0x92e231846b0495 0x21860f480cd0441 0x202431c39d07ad))) (q (q (w 0x1b4a040c48b076a 0x27407c486582b2 0x21a627680f890cf 0x11cc3ff83291021) (w 0x9d40d380129023 0x1a640f48865040a 0xfb427d85850c7e 0xf8409884fd0af6)) (q (w 0xde20bfc17f0027 0x3341aa486b819a 0x21be01082aa90db 0x20c61fe883107f5) (w 0x5fa438c0bb0011 0x1ed20bfc1590262 0xacc39748738df2 0x13c627884d68e5f))))) (q (q (q (q (w 0xe1e2468387093d 0x1cba246c03b1001 0xfda397c6390b0a 0x15642c3861f08a6) (w 0xfde1da88490b76 0x15ca2acc0b30205 0x4122b9c64f0ca2 0x4c4102405180a2)) (q (w 0xd601a82c28b0f 0x135a2ddc29d0675 0xed4436464f8dfa 0x200606280f68ca3) (w 0x21b61db8443096d 0xcac0fc80e50dd5 0x131e0ac84c68657 0x1be2375c04f05a1))) (q (q (w 0xe4243ac4d702ae 0x13d21c8c5070ac6 0x13d40b045078326 0x158e00d834889eb) (w 0x21de266852b04a9 0x10c19a82c90799 0xcd6248859a8593 0x60a43cc489096d)) (q (w 0x3e209dc1810276 0x46a163c353058e 0xb1c19d411b8216 0xac435f42c7863e) (w 0x130414a487b853e 0x8ec2cd487d84c6 0x12243d0822e8477 0x9fc0cd47a188b6)))) (q (q (q (w 0x8be117887f84f6 0xb4a008c00d0021 0x208419a48818922 0xc7c14e829910f6) (w 0xa041474335812e 0x7a409586489043 0x8dc25d46498262 0x13e40b148838926)) (q (w 0x58e15882b305a6 0x13e614c82b510f5 0x1032200c83f0801 0x10360ac8865096a) (w 0x8840ac84b30105 0x10e40a640838446 0x7b60f6823a8967 0xd4a11dc26b042d))) (q (q (w 0x10d225ac0d1056a 0x34c004483f834e 0x2216075822a90f7 0x19ca129c4cd04a5) (w 0x19fc14544cd8cba 0x209424b839e8cbb 0x77432f867f0356 0x19fa1cfc26310fa)) (q (w 0x209614a828f04f6 0x221e2e8809d0bd5 0x17c2444c3e107dd 0x1d2445c5d7013a) (w 0x2bc004488d80da 0x42c32e40a38146 0x197609e870e815f 0xe7a447c16b104d)))))) (q (q (q (q (q (w 0x9cc091439f8982 0x15406c81009123 0xa540f083669127 0x19fc3b54895851e) (w 0x96e44a826704b6 0x133a3b5c29f10bd 0x215a42fc0950136 0x69410248578a8a)) (q (w 0x2be0e680ae834b 0xd3a44bc25d051d 0x9a441048998e62 0x226615988989043) (w 0x226e00c81510311 0x215a44ec38309f1 0xa7c14e876b099e 0x227e0ee81cc90af))) (q (q (w 0x1d9a412c8250e6e 0x107a333c6730cce 0x106a3b3c429109a 0x7c431b484d8e56) (w 0x7c40d6822e8c6f 0x22862618824845f 0x94a451c3b50bd6 0x127c11b81c1034e)) (q (w 0xe2c31586710946 0xddc3d841a78916 0x22962a585f084a7 0x197643f826b0cb9) (w 0x2ec05480eb0011 0x1dc43b0865c8177 0x2ee23a86370176 0x1caa31bc4bd0e8d)))) (q (q (q (w 0x10a4325856503a6 0x11d4118846b0456 0x196c2d881a68cbb 0xe2c19c85490d46) (w 0x17cc25f88248e8f 0x228445185eb0e8e 0x2ee45280bb063e 0x1b622f9c4290dc9)) (q (w 0x1f5c3ce41418282 0xc7c26686f48db3 0x13ac2ae82c6899b 0x1d1e29085270cd6) (w 0x83a1f1c3e309e9 0x166227ac22103ce 0x10e40cd459984de 0x1fc4449887a8faf))) (q (q (w 0x1ad61ba86b50162 0x1862412c0b10f25 0x11c406188a186f6 0x40c0838187090a) (w 0x209409483750162 0x16e41da81a6830f 0x1bd435185b10266 0x1c242fa838b063e)) (q (w 0x61c1f380bb0bfa 0x2061c580808267 0x69e09981870c22 0x16c02ac0550011) (w 0x226400684de8bfb 0x137e18f837b0fb2 0x1c5433f85fd031d 0x10a43ba81f303ea))))) (q (q (q (q (w 0x4a409e84df0c36 0xf9c3b783b5104a 0x61c09981a70c26 0xa5c21782648267) (w 0x17d41ff83fd0716 0x1fa435a8757049a 0xc7c2fb842b028a 0x16c26841878162)) (q (w 0x107444987570012 0x204058860d028a 0x4cc05d81870d6a 0x70c058823a80b7) (w 0x10742fe8191031a 0x16c30b842b028a 0xdd408f405b8266 0xb3400680a0823f))) (q (q (w 0x33c06885810a76 0xacc3ec837b07de 0x3614e831f07c2 0x1e0c0fa88930011) (w 0x1664058814304de 0x1e742eb405b80b6 0xacc19d85490c72 0x17ec30c831f053a)) (q (w 0x16c05d87930122 0x130c37240a18c2a 0x28605081338852 0x17ec30880810c39) (w 0x28605d80a1030f 0x2282006c00d0ba9 0x16c099800d019a 0x28409480bb0bf6)))) (q (q (q (w 0x286434855e801b 0x61a006c00d0c29 0x2032006c00d0176 0x27c308418788e2) (w 0xb2c203885f05ea 0x19ac29c85890676 0x199c2ab855b02be 0x175c066879d099a)) (q (w 0xddc0c386190566 0xccc14e85fb073e 0x16c05d831f0696 0x1ada006c615001a) (w 0x85c1ff83fd0366 0x2ee0a2842b0eae 0xffc1fe80210aa1 0x11742618480834f))) (q (q (w 0x51421580bb034e 0x69c10940bb8666 0x2ea0e1c45d08c2 0x12142408377097a) (w 0x3421581450386 0x3602d834b0666 0x85c0f9813d0335 0x2ee135805b8422)) (q (w 0x17ca006c00d0be1 0xfac19b4213897e 0x6fe0df84b88477 0x99625a82b50e61) (w 0xe42165c2ab0d85 0x10e41b342f58532 0x13621c8c4ab051e 0x19cc1bd85570cd6))))))))) (q (q (q (q (q (q (q (q (w 0xdee1f0829d063e 0x151c19d820307dd 0x3e2101c66b0af6 0x110418d439f8082) (w 0xfbe0b5865c87d7 0xae61dd82b90fa9 0x101e066874710c1 0x18e427586a3058d)) (q (w 0x18d4163c5130a36 0x11760b58766883b 0x102225ac87f0dbd 0xc7c3e144098cea) (w 0x994012871889a3 0x27c19b4265856a 0x137e0e6828a89b3 0xa0425a86a103c2))) (q (q (w 0x18422a8c0db096b 0x10ac24245998986 0x89e113861e8bfb 0x17ea2a8c5510bad) (w 0x18742cc85510102 0x33425a85fa8aa3 0xe2c1da86ff0186 0x342a8861d013a)) (q (w 0xa1c42744b58b32 0x19b41e645518cfe 0x11d422e46138672 0x33404e841c88bb) (w 0x185e2148486883b 0x1bfa086c10d0221 0x227c3784111876a 0xf4360461b912a)))) (q (q (q (w 0xdd43f881050122 0x12d625a861a8cbb 0xfaa333c01902a1 0xbd419c43eb855e) (w 0x15bc31642f58676 0x4e627881388adf 0x82e34e84550415 0x13c60af82bb0e31)) (q (w 0x8dc336c1a310ed 0x12d625f84b4846f 0x7462fc81d10c1d 0xa7c14e84cf0a89) (w 0x8ea33ac7e70fea 0x155c244866b0af6 0xa7418f867306f6 0x122411d437b87c2))) (q (q (w 0x80e335857b0406 0x80a11dc693040d 0x96a101c3e1053a 0x1cb443c425b896a) (w 0x1a0c12681a3095a 0x157426d85bd0c6a 0xe041c183890abe 0x15bc37f835104ea)) (q (w 0x7a404e831f076a 0x12b426d86fa8713 0x1bfc1a883810abe 0x9a350c09d063e) (w 0x4bc32446b58b0a 0x13c606884f08c93 0x60235bc85b0305 0x9d432482090592))))) (q (q (q (q (w 0x56443281ef09e2 0x19ac29c85670bce 0x18e4294850509b6 0xf1c2af85570ab6) (w 0xacc0f4831f076a 0xa74061865c83df 0xb26159831f06f6 0x47c22d82690721)) (q (w 0x8ec39a437b8bc2 0xb241bd85e28477 0xd3a164c5c90bc2 0x18fc31c8585081a) (w 0xa3c0e281aa86f7 0xe04278c295081b 0x19761038339049a 0x1ade40b803d0d6d))) (q (q (w 0x221c13483a109e1 0x144c2a4865d0d6e 0x1c64061837b09f6 0xacc0f782c902b2) (w 0x7a40ff825b063e 0x1784238811e83df 0x18da164c5e50b92 0x47c22d837b84d2)) (q (w 0x4c414e86768b93 0x183c3e7860c8cbb 0x174c3e785d48d6f 0xc7c32e86b70b92) (w 0x61236fc2c903d2 0x14a428282210482 0xe0413983370aa6 0x1ab43f7828f03b2)))) (q (q (q (w 0xf9c098829d04d2 0x7a418f85c90d6e 0x10943f742418122 0x175413483a10dca) (w 0x1b7c0488241110e 0xf1a120c1ff0592 0x144c248863909f2 0xc7c10387e70cea)) (q (w 0xce444e833a8593 0x146c31c86a3078e 0x192233ac31f0a26 0x154c2a4852903da) (w 0x11642ae834e83db 0x9541c1849309f2 0x14ac0f683390676 0x4bc26784c50a8a))) (q (q (w 0xb2433a82090346 0x19741da80cf01a2 0x8220f6c31f03d2 0x157c26d82070cda) (w 0x15bc316827504ee 0x7b61da81e903da 0xf1c167833509b1 0x146c31c85390d46)) (q (w 0x7a418f85130a32 0xc441684255906a 0xb3c248833505a6 0x18e42cd8539078e) (w 0x7a418f85490a9e 0x16e435242c9906a 0x27c19b88570ed6 0xc3c31d834e813f)))))) (q (q (q (q (q (w 0xa3c139809f0562 0xc7c080803d0592 0x25c04883b503d2 0x27e06888350186) (w 0xddc2ea857f0ba5 0xccc2a28269013e 0x34441a83c90696 0x14ec16784e0813f)) (q (w 0x13ec281866b0c72 0xa540ec818509fa 0xf412a8205049a 0x2440f4831f0202) (w 0x175212ac29d0262 0x27a164c3771006 0xb2406180d104aa 0x27e199834b0792))) (q (q (w 0x136c147864910b9 0x9d42af81570a52 0x15bc31686e904e6 0x179c0f68097013e) (w 0x126c18f8241076a 0x25e0f781e904b6 0x27e0ab82b50e31 0x17e20f6c40d0e6d)) (q (w 0x7be24086e508ea 0x171c189804d0375 0x9a43f7859d0702 0x13604883e70bf6) (w 0x6ee2fc84250bed 0x6ea120c4250c31 0x25c0f7804d1042 0x1724308825b0bce)))) (q (q (q (w 0x168c44b404d8bae 0x95618987588377 0x9543d0877d0529 0x9342558467092e) (w 0x4c4371820b085e 0x152432d855309b6 0xcec2a784a50a72 0xd442f380c3053a)) (q (w 0xa7419d85490c72 0x1852105c3b5063e 0x7be10581ef0482 0x744238811f0c21) (w 0x25c2eb804d03de 0x80c2ab404d84b6 0x10020e8c31f0c3e 0x9ec43f85550872))) (q (q (w 0x185413486ad051e 0x14e402182970bf6 0x179c2ab855b0cd6 0xed40e882b30c3e) (w 0x13412d8097063e 0x11d41bd85f48087 0x20842fa41d188b6 0x10c08fc1d1023e)) (q (w 0x7b2021c0970bae 0x1ae41c085fb04d2 0x10c02680970566 0x10e04b85d7023e) (w 0x160c2bc85050d69 0x1361f0813107da 0x17c204bc67d0be1 0x169c2f8411f84c6))))) (q (q (q (q (w 0x125c0f983f483db 0x17c40f7c65f0336 0xa3c14a81c503da 0x17ba0e2c2690902) (w 0x17b438285d9067e 0x12b41c083910eee 0x9a40e2847108b6 0x10e25f804304b6)) (q (w 0xcec0be83e90bc5 0x136c33580f90d06 0x155c2ae845909da 0x18b437484890abe) (w 0xc7c06681e90d42 0xccc12941c5813a 0xf2402180f30696 0x80e0f1829083db))) (q (q (w 0x125c13985c504d2 0x1a842ca81270712 0x2741da80cd0a3a 0x90609388448417) (w 0x197412ac4550d39 0xb262fb87090262 0x1972167c09d080d 0xcd60f4809d063e)) (q (w 0x4ac271850f0105 0x20e027868301f2 0x9dc19a8747058e 0x3340f482cf04ea) (w 0xc7c164809d063e 0x4d428342c9813a 0x1a0c13a827702c2 0x14a426d88610446)))) (q (q (q (w 0xa7419d82650aa6 0x7a4066809d063e 0x13b40be80f882c3 0xb1c374855f0d06) (w 0xc7c06681e90c5a 0x284316417d813a 0xcde0be85fa84cb 0xb1c13a82770105)) (q (w 0x3340f482cf0e8e 0xbf2041c09d063e 0xf643638419039e 0x195c1a98381055e) (w 0x1394271866b0c72 0xf9404e831f01f2 0xf9c04185fa859f 0x1162164c3370592))) (q (q (w 0x1574012827707c6 0x1ba42b783e70912 0x714350862d04ca 0x7a4066809d063e) (w 0x9dc0d18138804b 0x2184341804704ea 0x1d1c1638425059e 0xeb420e81610bc6)) (q (w 0x17842ed80cd004a 0x100c04e84bf0592 0xa3c1338530804b 0xbd209cc0c30502) (w 0xeec1dc81618cd6 0x4e407c826509ca 0x27424d831f009e 0x9625f80250bce))))))) (q (q (q (q (q (q (w 0x19ca041c08302f9 0x9cc10140a18142 0x12b443085c1092e 0xe0412687470096) (w 0x3342a1841d0142 0xc7c16485e50bb6 0x4e6012809d097e 0x5f606182810375)) (q (w 0x58427241a384ca 0x13c24d831f01f2 0x5861dc83bb013a 0x31c1a6876b0d81) (w 0xeec1dc81610196 0x27418f804f0346 0x282063c4bf0272 0xa4c2e0804b02fa))) (q (q (w 0x4e406385e50bc2 0x12fc18f809d004a 0x12fc048863c804b 0x1ce2050c4bf0f9a) (w 0x17a4066804f101e 0x12fc1f385a707ce 0xcc4488224818f 0x1b1c28b8153006e)) (q (w 0x18fc31c8353055e 0x99407c83ad09c6 0x334027842507ca 0xce18f85e90bda) (w 0xcc24084250b4d 0xce25f80a1018e 0xde04887530be1 0x2862f7840b0bd1)))) (q (q (q (w 0x21f4147828303dd 0x31e24085a704c6 0x94c01980370142 0x3cc18f834b0666) (w 0x1782019c025097e 0x12fc01985d9018e 0x1cf40d54025804a 0x18dc1d0873708ce)) (q (w 0x9412984bf04d2 0x96c1a5833303da 0x17ea012c04301e6 0x11c425f80430416) (w 0x17a2019c02508ea 0x2861da85ef0436 0xe0404882010bf5 0x28413186910422))) (q (q (w 0x11c4230845b097e 0x9402183b508ea 0xe443bb40a18066 0xcc05085d904c6) (w 0x9422d84bf04b6 0x28619a80828067 0x1a8c10686930671 0xfb42c1858109b6)) (q (w 0x4c41f081bd085e 0xc7c05085f90bee 0x20c0e840c7813a 0x116c25f80c707ce) (w 0xcc012847508e2 0xb1c11d40838086 0x176c2f280cd03d2 0x10c12d809d0106))))) (q (q (q (q (w 0x11d4238845b097e 0x98c3bb4043804a 0xdec2f54083897e 0xe42063c45b0106) (w 0xdec25f85eb04c6 0xcc012845b018e 0x1d1c11140258086 0x1924104403383d2)) (q (w 0x31e28a80f88087 0x4e61fd84b307fd 0x63a0b0c1f7104d 0x1624013417d8cfe) (w 0x68e09885250a02 0x12b20ddc84d083d 0x11e43bd41bd8732 0x7460a983ea838b))) (q (q (w 0x3ea0f6c4970fad 0x7b4258403f807e 0x4e20f6c25d095a 0x7be00181398556) (w 0xcc2100c12b0409 0x27a046c08d06fa 0xdac408409f81a2 0x80e23b87b881a3)) (q (w 0x58a013c131004d 0xc39f4163856a 0x11b41a383f90f36 0xe9c1088467095e) (w 0x82e13780bf042e 0x121c1f987e30559 0xdc422f834105d2 0x1a1c22d839b0952)))) (q (q (q (w 0x874210421b897a 0x896027858a843b 0x9a11dc1c90335 0x138a013c5850a02) (w 0x4bc104425b89ba 0x1b6422a871884bb 0x18c407b4265819a 0x9be21285ae84cf)) (q (w 0x6aa149c3a70fd9 0x66a0d5c29103be 0x2f408b42b582e2 0x9a427842c780c2) (w 0x1592167c4c10593 0xbd6214845d0072 0x81a19ac2e10559 0xc9c27b41eb83d6))) (q (q (w 0xde40e88678866f 0x9dc19b41d18ca2 0x18e441b837906a2 0x196c0e84337819a) (w 0x7461da80cd0c72 0x9d41a883270085 0x7a41118157076a 0xae01583548087)) (q (w 0x164a0abc2a305b5 0xd5433c857705ee 0xcee01c822a85ef 0xcfe13483a709e1) (w 0x18ba01fc0cb007d 0xbdc33c83510382 0xde4015833685ef 0xcfa015c639019a)))))) (q (q (q (q (q (w 0xe841674337897e 0xd2c19b847104a6 0x18e432d82f684a7 0xbde25f82c8859f) (w 0xcfe13b81550da5 0x14c203bc06900ed 0x29c004434790fe 0xc74229874c814f)) (q (w 0xd3e09e820e869b 0x20da1a9c26910a5 0x1a6431f86390086 0x1f92021c4e509c6) (w 0xde638c822308a6 0x3341da80430449 0x99422b83788087 0x20e2db808284cb))) (q (q (w 0x9921bdc4650681 0xdf60ac8265819a 0x9960ac82b304c9 0x121a1c1c3250d7d) (w 0xdec256438986e6 0x1884232878e86f7 0xe9c059843d022e 0x1143e8439184d2)) (q (w 0x12dc0e084468737 0xeee0f987da8743 0x133a053c0b7014d 0xfea1ecc0990126) (w 0xb8618b82e505c2 0x5860be827b02c1 0xa820bec0eb0469 0xaec1aa427b808e)))) (q (q (q (w 0x5cc0be40cb8196 0x10b425f838882fb 0xaee13285d68543 0xe9c134843d0525) (w 0x183c2ea80430122 0x12fc15085e70576 0x172c13285d88087 0x10e15080430bde)) (q (w 0x12fc21687730bf5 0x12fc10e821b0086 0x10c1c882528087 0x40c02b887a8087) (w 0x15e3df80a7020e 0xa741ed84570d39 0x2064115421b8262 0x5560aa8874843b))) (q (q (w 0x2640aa86fd0445 0x1022150c1e90126 0x5d20aec27702ba 0xee20d84190076) (w 0x13c36b81b90309 0x1740c741758262 0xa7401442bb8032 0xf9415a84228053)) (q (w 0xd562348422856b 0xcf218ac3bf0629 0x13b404d80fd001e 0x3e2b4866b0ae2) (w 0x51c1ff801b0315 0x80612882008317 0x45a1c4c42507fd 0x74c0e24391839a))))) (q (q (q (q (w 0xefe0ca81710a62 0x1b121edc1cd051d 0x7c2ef43e38036 0x86c22985ba87d3) (w 0xfb61ce834087d7 0xb0a1f9c3230671 0x2741f542c385f2 0x144c013851887d7)) (q (w 0xf5e17183d6804f 0x25604a809b0001 0x107c20c81cf0895 0x73e02788668137) (w 0xfd614785550529 0xc7c11287030b75 0xfb61b883ec87f3 0xd1205cc0b90421))) (q (q (w 0x8e610b82e70472 0x1194174857508fd 0xd0c1a4865308be 0x19ac2bd866885cf) (w 0x61638081848687 0xd26188838d07a9 0x1d2200c1590e41 0x73217fc07d05fe)) (q (w 0xf0c409440783be 0x56415983788813 0xecc187872886f3 0x57c12d80fa8767) (w 0xc1c1af440b8082 0x1b5a206c4770832 0xb6a20ec04f0e02 0xe961d2839705fe)))) (q (q (q (w 0x108623b82bd0d5d 0xe220aac24f02a9 0xf0c0ab438987ca 0x7a401385868873) (w 0xc9e1938382804f 0x200a1c1c0d706c9 0x61a21ec4c306ea 0x1cac0e2444786de)) (q (w 0x54222ec35b077e 0xc1401a446183c2 0xffc17483e2806b 0xb42174c14707fa) (w 0x11d43c042d1808e 0xffe0ca889a87c7 0x334232c5730c55 0x101c2ce4477876a))) (q (q (w 0xca41af44078e6e 0xeac23fc47306d6 0xb8e171871705b2 0x1226236822906d1) (w 0xf321d0c3a10975 0x632248c3b7061e 0x21520c6c18f08c2 0x1faa230c3e5084e)) (q (w 0x2dc2b14493857e 0x1fcc0428008816f 0x220c13c44a98ffe 0x122c25d86710382) (w 0x43213cc5090a5e 0x49c402410d872e 0x44e0e68112872f 0x77c0f181cd0229)))))))) (q (q (q (q (q (q (q (w 0x1f8c25487b6822b 0x112a0efc32906d6 0x109c0a044ab83a6 0xbac155414187ca) (w 0x119c116401d803a 0x119e06e8104884f 0x12be180878b06c9 0x46e0f1827d0235)) (q (w 0x8d213ec6cf01f1 0x11e40b8873303a6 0x7c411e8210846b 0x12cc04487628967) (w 0x3a41604089810e 0x144404287628967 0x224237823f048a 0x2260f883e508f2))) (q (q (w 0xff40d980a90429 0xf940b8819b0292 0x8c211fc08903e2 0x11e411f81f1010a) (w 0xff40d982148463 0x12cc11a41b38292 0xc0c11881b30336 0x22411f85610836)) (q (w 0x7c41f28479000e 0x52c0d3875c800f 0x5cc38985608113 0x240f883e508f2) (w 0x7c41f28089000e 0x6ce39180088113 0x6ca10ac1f10491 0x5cc0d9c0090296)))) (q (q (q (w 0x22400383e50836 0x8d4395423188f2 0x6cc0b985610072 0x22400381f107ca) (w 0xcb437040078462 0x7c414088268113 0xad2003c007081e 0x95c13581b38ebe)) (q (w 0x7c423c8511035a 0xb6422541ad800e 0x11e40be42318932 0x21fc13584c882fb) (w 0x5cc21181d3046b 0x8b400383e508f2 0x8fe0f8847902e6 0x8d2122c0df0eb5))) (q (q (w 0x92623c87630ec2 0x95c135825f0365 0x92404280090ad6 0x7c423c81ad047e) (w 0x2a44384007800e 0x173401285ce8153 0x177401285de835b 0xbbc17587c48367)) (q (w 0x1cac0cc8498847f 0x18ac0e086708493 0xbbe23a87b0856b 0xd3a181c4bf0e91) (w 0x11d43bf425f84be 0xe0e1978382869f 0x103211ac27f0469 0x37c353440d857a))))) (q (q (q (q (w 0xb8e17d82e281bf 0xeca15cc4430571 0xa741a142fb8562 0xece064840a8687) (w 0xe82205c87f111d 0x22042cb82d30772 0x3ec064885e8743 0x217c40040fb81fa)) (q (w 0x3ec0238041099e 0x3ee43f822c8083 0xa3a1dcc0ab1011 0x1cea207c2610986) (w 0x19ca1ebc3c107ae 0x4b2211c31f0cc6 0xbe416d412d83ce 0x16942aa82168887))) (q (q (w 0x73a23cc40f052a 0x73e18f86730c9a 0x86c2a984550e39 0xfae04e813107d6) (w 0x19da22ac2c10135 0x101433c425584aa 0x63c3548714880b 0x3340ac80328967)) (q (w 0xb5400182ca8067 0x12de1f2809b0a2e 0xb6422483ab0225 0x16943ed411385aa) (w 0x129e14084a68977 0x1daa25ac4b50c35 0xcf419c83210646 0x9842618478897b)))) (q (q (q (w 0x5860b5816088f3 0x3f2260c04f0c45 0xad21cdc0f70736 0xac43cc44c9876a) (w 0xb5416c83aa8563 0x10602082d2899f 0x163c1698435070d 0xf3416e849e870f)) (q (w 0x143c1c342dd871a 0xb741c2853e870f 0xe7e064839e870b 0x10d613184bf051d) (w 0x13660e681151119 0x2203cc06100f1 0x9842f844dd8926 0x98c25f808289c3))) (q (q (w 0x29400440838f62 0x152c08840a5829e 0x1814012861d0716 0xd3a088c6110c16) (w 0xeec108414f8186 0x76a131c0bf04c2 0x2ac00440498092 0x27442c434f817a)) (q (w 0xcfc10f80488777 0x68c01381810342 0x4c4026817f0026 0x199441e401382b2) (w 0x72c0bc40278402 0x13622b871e8093 0xf6a0bcc7c10011 0x3a4004417f8b46)))))) (q (q (q (q (q (w 0x1e942f840e981e2 0x5bc03581d68343 0x5be0c9852c80d7 0xe241fe82a3087d) (w 0x64e0a6842507ca 0x6540d1c44b0075 0x2260fe80888397 0x112a0ebc6d10679)) (q (w 0x8c0ca82ab05aa 0x1f22011c3fb1062 0xfba0fec1730676 0x8c4364421f85ea) (w 0x65c0ca83e508e2 0x20c2155c0070326 0x117410f42f5887e 0xf940b5869b1066))) (q (q (w 0x1ea422e433b884a 0x1b34155800887b7 0x112c39582d50f92 0x1f3c25f842507ca) (w 0x7f60fe82c08557 0x5c422481d30d8e 0xaae2bf836b0556 0xcc404680870225)) (q (w 0x65c118846f07c6 0x112c16a82d905ea 0xf2400384710ebe 0xf94045833b0556) (w 0x21e21287cf097e 0x53416a800308a9 0x1f141c486c30362 0xe21283e508e2)))) (q (q (q (w 0x1cac20f82290201 0x8400d82f5032a 0x22c0038471054e 0x1f3c25f842507ca) (w 0xefc225401b8676 0x6c16580d505aa 0xf2400383770006 0x22c19d82ab0afe)) (q (w 0x10943e784bf07ca 0xc1c244401b810e 0x6c1ed841f0136 0x22c2bf833b010e) (w 0x17ec21283e508e2 0x21bc1d583908037 0x7416a82d90892 0x12ac0fe809a8043))) (q (q (w 0x10941f284710042 0x21e3e784c3097e 0x28c16084cf022d 0x106c20c81cd02e6) (w 0xc00e80870e66 0x11c42e8881d06de 0x15fc003842507ca 0x21e3e784c3097e)) (q (w 0x21c07983770afd 0x1b22046c7cf0986 0x2416c81970932 0xaa40b982c105ea) (w 0xc20d84190546 0xf94238808d0556 0x1f3c25f8007084a 0xe040d381168007))))) (q (q (q (q (w 0x19ac0c0833d0252 0x14f429a81cd0a0a 0x1174166815302e2 0x15fc30083e5055e) (w 0x7414b87cf0986 0x26a00ec4250a3e 0x11c400e84190042 0x178402784bf07ca)) (q (w 0xc28f8601013a 0x1c2f88087084a 0x26a003c7cf0986 0x6c416a834706b6) (w 0x1c3e283890d86 0x15fc3e784bf0006 0x17ec21283e508e2 0xe2fd833b0036))) (q (q (w 0x11ac2b2835b043d 0x5ac238822d0456 0x1542003c429102a 0x10a43b9816b08e2) (w 0x760d7807a8037 0x66c0a8823d00b5 0x1740048085003a 0x640c4818f005a)) (q (w 0xc2417e816b0036 0x1594235881b0956 0xc00381d30e56 0x3fc0b040218852) (w 0x11ac40d802100b7 0x20540e9872b0aca 0x102a003c0070852 0x6c0c482bb003a)))) (q (q (q (w 0xc1417c816b00b6 0x10a440a835b0582 0x1a7c0e2864b0072 0x17ec214816b000e) (w 0x6e23887f8800f 0x124a00ec7650f5d 0xdc43b4402181da 0x6b41f585fe8073)) (q (w 0x175a02dc1b30c12 0x18542f883eb087a 0x21601c86050bce 0x1a2c00480eb0eb5) (w 0x7c4142826b0a9a 0x17ec0038003010a 0x2d406d822e810b 0x11c40f88245014a))) (q (q (w 0x7c30840878bae 0x442043c0870bce 0x7c40a78285042a 0x1812043c0870696) (w 0x43a021c0250086 0x1f6c004810b017a 0x171c140832b02fa 0x23614281cd024e)) (q (w 0xebc32381b902c5 0x23420e81850c66 0xfac30283b50916 0x4c4308814f009e) (w 0x17ec04280870be2 0x10c30e85e70c2a 0x175a046c003000e 0x2362fd808d094e))))))) (q (q (q (q (q (q (w 0xad415883850945 0x14e42b685b31092 0x146428d84db0cb6 0x28e24582050a26) (w 0x7641e982330f0d 0x9343ed828b0b8e 0x13c1da82810146 0x28e2f381310bce)) (q (w 0x1bb423680b30039 0x100c19980a30bae 0x79c021861d0c2a 0x143c1d0401d83ee) (w 0x10c4251824f056a 0x210c371844d0866 0x1a8c3d584a50b62 0x1bd429a85b90a9e))) (q (q (w 0x4c41da829d0686 0x74302838b063e 0x100c021861d011a 0x17c42f386110c2a) (w 0x1c2fd8085010e 0x3a426e401d8006 0x10c0fc83f08087 0xc0441d404381d2)) (q (w 0x1f8c077832906d6 0xdac28f83290086 0x7430585fb08e2 0xb3415783828087) (w 0x37c29a803d0012 0xe2c1a1857d020a 0xdbc07183030c3a 0x18141f5829d0bae)))) (q (q (q (w 0x11c400e860b0086 0x21c2f881310c22 0xc30a85fb010a 0x17c2001c0070bce) (w 0x114c12a4007803e 0xa04442401d8436 0xa74098801c8087 0x21641d87e2803b)) (q (w 0x222043c4c30c2d 0xb540f74005800a 0xf94395844b0a2e 0x21e1b680868113) (w 0x2360b381dd0311 0x28e194836b0681 0x17c4052c0bf0f25 0x35604287ae816b))) (q (q (w 0x11c42eb87110c09 0x20430540df8852 0x84c30e80e38006 0x1fec30340e981be) (w 0x12d406f40ff8b9e 0x37e21480e901fe 0x3a624b81fb0fbd 0x1cac411841707fd)) (q (w 0x111c2eb40ff8136 0x38400440df81be 0x40632c861081c3 0x175a00dc01b0c21) (w 0x6e308801b06ea 0x552070c0e10b21 0x1642085c20504a2 0x179a06bc0e101ae))))) (q (q (q (q (w 0x16fc26d81e9103e 0xbc1aa40e18c56 0x67400482bf0042 0x2441d680e10be2) (w 0x119c2be810301ae 0x11c413984ab01ba 0xbe001836f01be 0xc4c13084bb0b8d)) (q (w 0xa7400e82710be2 0x244233803d0716 0x179c1b780dd0206 0xca401080a6803b) (w 0x35c1d6801d0c0a 0xbc06e857d0206 0x6c1b7857f01be 0xaf406e8790803b))) (q (q (w 0x15fc30a836f003a 0x1d3c0bc401d86de 0x1aac0588261033a 0xc0c00e861c805f) (w 0x1bb43d8861c803b 0x9430540a788e2 0x7405380d78c3a 0x38600e860a814f)) (q (w 0x6c00180810dd9 0x6a070c0a701c2 0x2142071c01d01c6 0x2dc16783810ace) (w 0x41c189805f0016 0x2cc2e380c301b2 0x18141da80570ab2 0x29c07080e30c16)))) (q (q (q (w 0x6c06f8403003a 0x84423682388037 0x11fa00ec261017e 0x175a02bc2bd078a) (w 0x1124044401b8036 0x1094001821908e2 0x29e0ca81928113 0x17c205bc2430711)) (q (w 0x2c42f840df8422 0x1c3412684d48163 0x42409240e18716 0x112c0ea807a81c7) (w 0xfa4303407b9046 0x11c400e8484820f 0x7c2f3401d8be2 0x66401d410f8696))) (q (q (w 0xb5c3ef82490932 0xf9400482cb03ea 0x11c40018219096e 0x6c08786108223) (w 0x120c261857f030e 0x204302410f88e2 0x43c30e81070c22 0x20c2bf84830986)) (q (w 0x61c00d800308e2 0x2da00ec01d0be2 0x1af2041c42507ca 0x1acc01d40b78ef2) (w 0x5b4004403b8836 0x2ec0dd80c1015a 0x2b6046826b0eaa 0x20c1fe880b042d)))))) (q (q (q (q (q (w 0xafc088814b034e 0x13d2083c4b706ae 0x24413985550e8e 0x11e420782950b4a) (w 0x180c30480cd04c2 0x17cc32c801b0006 0x11e2087c4c30f9e 0x6c00183f90122)) (q (w 0x130c3e785f3021e 0x17c4308801d06e2 0x184426185f30bce 0x83c09684e2821f) (w 0x2441398555044a 0x11e420782950b4a 0xdc408785dd04c2 0x130c2f987cf003a))) (q (q (w 0x6c06686110be2 0x184432c860b0006 0x11c40838376821f 0x6c07980030432) (w 0xf9408783c9003a 0x17c43e784bf084a 0x41c1b5860a820f 0x7400d817b003e)) (q (w 0x7e2f385f1021e 0xd9c145874b0cfd 0x118c235825f020f 0x1a2c314800910aa) (w 0x6c079837704c2 0x10a408783c9003a 0x1a5c25941118be2 0x240cc81dd08d6)))) (q (q (q (w 0x2fc34580bb0422 0x10a4056814304c2 0x7c08880ad88e2 0x2b42f8401f8be2) (w 0x3cc00f834b06ee 0x43c1e4801d0036 0x2ee13185c0815b 0x11ac0f9823b0075)) (q (w 0x29414582110352 0xc10c847104c2 0xe5c05d82250122 0x74423284e304e6) (w 0x17c42d7861d076a 0x7c1a58377019a 0x43c1e4801d01e6 0xee001801b015a))) (q (q (w 0x98405285a507e9 0x2b401d842508fa 0x3cc00f834b06ee 0xf2400e85f10036) (w 0x1409c401d821e 0xf2419b8376800b 0x16a00fc01b01e6 0x7c30383710426)) (q (w 0x7400d80f304a6 0x19ac25e401f84de 0xe641d482da8077 0xd64071800880b7) (w 0x26c0ea818b06b6 0x66c41488230956 0x11c40a084610e2a 0x29600f842507ca))))) (q (q (q (q (w 0x20c2002c00505b5 0x29400284370396 0x7fc001821908e2 0xf9400f836b003a) (w 0x11c40d14005884a 0x10941f280030432 0x16c1bf40a58332 0xcb4123809b06b2)) (q (w 0x125c21283e508e2 0x3a2056c01f000a 0x20c0a38009065e 0x29423080ad05b6) (w 0x222002c01f000a 0xdb427f84190426 0xf94238801b01e6 0x740ff836b084a))) (q (q (w 0x1812002c01f000a 0x178200fc01f06d6 0x4da041c60d07d6 0x11e023868f0a2a) (w 0x2262f383eb0c29 0x74002801f0426 0xfac2f340058036 0x149c27580f8803f)) (q (w 0x11e04c8046814b 0x1cfa056c0c7103d 0xb9c149837b017a 0xe9c00284bf04d2) (w 0x31e1f386050177 0x38e1ca83a305b5 0x1425f87f70175 0x180c25f87f68177)))) (q (q (q (w 0x2ee00280c70176 0x7430a8187003d 0x9bc05d80050036 0xe04269827c800b) (w 0x26402280ac803f 0x136c0858222808b 0x21205dc1e90a52 0x15e194836b00ae)) (q (w 0x1ebc05580210011 0x8602b832906d6 0x10342258187014d 0x841f284250f96) (w 0x7fc1b5832900ae 0x1872042c005003a 0x1bf432a40a7800a 0x10c41908541105a))) (q (w 0x122c248849f08b2 0x16c433585690a52 0x4d40f481370d46 0x1bcc2a984db0d06) (w 0x55c38b013a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,1892406),(2,2072807),(3,8412152194057900466201),(6,92914571714612),(7,13023815693936053395461),(8,1333088032240345093),(9,3800484172986658922521),(12,1044931881915957381),(13,1892376),(14,1892404),(15,547220277561607040209082564628),(16,127008895590613),(17,4848080273097439095177472650838181),(18,16979255381),(19,37783433282871452972195881),(20,1603340847884836949),(21,1022569303526504009374862876676),(23,118761685688473),(25,255041945365559174463708405780),(26,15436669071),(27,16978968597),(28,15101239479),(29,15384998935373962969094),(31,10330568516987066195975),(32,693273625967052098186632232985),(33,12282282119),(34,30527332525343722908598277),(35,3726481021159518445573),(36,1035932929870848134),(38,27808430027330176501858324),(40,972861642219069575),(42,761192459464155268),(43,127008023158917),(45,16980353230),(53,71938096854073946101915783),(59,936828446482432135),(60,7674638247921714266245),(61,1076474673976451212),(64,563003285574426679),(65,68917036616036404498440217),(66,127008023158881),(67,127008694263977),(68,1026913079721893913),(69,1071984270166999137),(70,1044962118888399012),(71,14429888659),(74,1824004580007124998),(75,135802303709236),(77,9076843046387410649286),(79,3210102794234831904775),(80,3210116305033915342873),(81,120960709206212),(82,1400633229484130312),(83,1892476),(84,12147925126),(85,309515538814289072455305043993),(86,250079908047615778067237208072),(87,104465282965659),(88,10268876852),(90,14295531572),(91,40878122108445612063436550720383762470),(92,959370086871089305),(93,8782592860015680197878226360614916),(101,12618036868861837647879),(104,1035949974516048078),(106,8412688192243150471316),(107,14362312789),(111,103366039601204),(112,126037194979185259589574724),(113,139103053717710),(125,1107986125593870502),(127,4990064567963310296417945223856297),(128,1761376),(131,1126003272882421929),(134,120410818642060),(138,120958158512268),(141,97316846575758),(142,8191282194922742087814),(143,16980090932),(153,15503990953),(157,732948758531360015135107252228),(171,1031444175731146949),(173,13208332681418425835527),(174,4501501006575768625199),(183,283758665985802284),(186,10920927384338631565337),(191,140750240538774),(195,15503917225),(198,70126110063686956488917124),(207,4021840609816753848364),(208,14295687220),(210,11363685274753373192237),(213,9445872497404046442641),(218,130306893258900),(222,1153060609606770876),(223,1720442132025958439),(225,9113736533434378395812),(230,1548462),(231,31133049971380634846961686),(232,124830151204845509595815961),(235,1481734860644581396),(237,261235719509737488),(239,122060556394709),(241,12483698833),(245,1387141674538803220),(246,1153060608197492910),(256,11363757328498919055401),(257,70126220933327874010955926),(261,16980287669),(270,8486430124843791212694),(274,10330568524684251570196),(275,31133418946815949248544848),(277,104465886920854),(282,125906900672693),(283,558480992504234021),(284,70427898945374173921714324),(287,127008962617485),(288,10330613552982870097937),(293,1022421581635739802),(300,2097297),(301,1265541735216627734),(302,11363433067675876753413),(306,463918594066292761),(307,28412966809682178847457300),(316,945823972414286739894553780278),(317,1477236207812550661),(326,140750106255527),(333,1603350193599430733),(336,8052884153005523859052699559600149),(344,1477234009930588168),(348,463924643528040470),(353,126457864577158),(355,990909028627521669),(356,17181941980),(357,76170886956420412948971652),(359,15237470023728966582276),(360,1477224662806241285),(361,224306412503116),(366,114860939934234693262360653),(367,15385147574503101579341),(368,8560320698775747829966),(369,9298167940976609992911),(372,9298203974172413337733),(375,16980312247),(377,9664471121),(379,2072796),(381,436896997912608790),(383,932341889620869256),(384,9076770979996205965462),(385,16980304025),(394,9445746394417134690449),(396,15034097808),(397,1071984270166769830),(403,3210107310480587538436),(405,14295687315),(410,125358352932996),(415,1396146124611772457),(420,1585335794821341216),(422,107602515472442520020607012),(423,14295408774),(425,140754468946133),(430,972895731307806868),(432,999917878962077846),(435,1564844),(444,3800421122591674408982),(446,3800421130838347161625),(451,7707625164623737894349496530616364),(455,1153045214430691535),(457,1153045214363582679),(459,1261061223655587857),(461,123622995624112820179902484),(463,1261038133911388167),(466,8154420244067006906504),(473,3800277004653611393031),(476,120960776315027),(477,4612122914324513988633),(478,17181351952),(483,1540284404713799750),(491,1153045214162247885),(492,1842001386330562566),(497,14429905074),(501,454910295165706265),(502,123709354033348),(505,1531274456545263635),(506,140750106345637),(507,563010433473847383),(512,11437445226701668032534),(514,945889556972060246200029601814),(515,17181368465),(516,1108005919353659542),(528,8523409190731657134287),(529,3800421139085556629524),(531,1130538759152394406),(538,16980099253),(540,8449613206687674122437),(545,119860794851527),(552,4612100396326377136148),(560,1040457422433755271),(563,118761685459080),(571,4612122915424159850521),(582,9076770979996205637767),(583,1711436584052031547),(584,193520556802127),(596,999917329071644804),(597,16040706239),(599,74357424381469331744276617),(602,11342110805),(606,12544200348022692020230),(608,29319919527894322736472084),(610,213856219611140),(611,10920936392636995239961),(612,1720443783642538031),(613,104466222489745),(614,3800484193329906098198),(616,3800484194429753286741),(619,217707194990636),(620,990895831602266248),(621,3547445),(623,12752126126),(624,1548340),(627,29319845686869884097691656),(629,3514649),(630,3547417),(639,69823731201487537983512728),(640,3481897),(642,3547433),(645,37783433354950489835978772),(646,222105241501740),(655,15571017941),(657,549495783079452719),(660,3547447),(667,138552692973661),(668,3481929),(675,1878068121400131634),(684,118761551241366),(686,3514711),(694,3514721),(699,14648255077280829849604),(701,3416421),(702,118757524684933),(706,3383655),(708,3481959),(716,2105440),(717,1860053722890649650),(719,4501501003276764282912),(720,792713258406576263),(725,11363577184513824161817),(726,3136320334185749331972),(730,3137889),(761,17181761705),(766,135255299915945),(777,29319919527918515348176916),(783,1540287703718486098),(786,309514329740841444447195701270),(787,1107989974220185750),(789,210015110283326),(791,210013029818430),(794,11363577188362450542617),(796,3383639),(799,3383607),(800,18740379584583234373206036),(801,3416445),(802,37783433305411993916112928),(804,767540355810700743991263117318),(807,17531453733450004876681220),(808,12618009843414642122777),(812,1843415),(813,3383679),(815,1153060604975915181),(816,1724931989905735712),(819,574473093641755076055350427813),(821,3416405),(823,4612122917624860950560),(824,210015110414430),(825,1540287703248683030),(829,29319845709414273399390228),(831,12483698857),(832,999917878961578119),(833,11363577185613537116185),(834,3320765255823988736044),(835,140753998979285),(836,17181638839),(837,12617949331),(838,117110606307475),(842,1477234008655077393),(844,3416373),(849,3514709),(856,1391681012522254396),(861,31133418946813199999303688),(869,37783433305410893599178784),(873,1396149973036736550),(874,4501442454832206561312),(877,2810167),(878,139104731594968),(883,15435948111),(885,1477224662806372377),(887,1477224662940590105),(888,2097328),(891,4706086072895540145821421006397460),(892,218254266122244),(894,1787959290313760772),(899,27808430103891370167140360),(901,9076653868811292082326),(903,103366375415972),(904,135255501217945),(909,29319845718424221567590425),(914,1261030437799796758),(915,936845491127328910),(916,29319919505397767626555414),(919,1860043277261791270),(925,1153045214162247888),(928,17181409425),(929,8781474434586324025489),(930,51509674068472335329081600336944316420),(936,14362140743),(938,124807187701924),(949,3320796782121629925382),(950,104465887043719),(952,104465887043734),(953,17181769911),(962,1585320401255964704),(964,990910679573217461),(966,12987070831176964505632),(970,990910129817288852),(971,126035018141776923609833493),(975,1837521980321570894),(977,4021840617514677665836),(979,3579091732649654616072),(982,936845489248256133),(983,8412688192243149996164),(984,16980558040),(985,222657614962764),(986,217709812637772),(987,120960709206164),(989,609136020532996765652402487430),(990,1035946675980648595),(995,9076770979996407218326),(997,130857387728993),(1000,1842020078028251140),(1001,846779399948766841137961050116),(1005,104466222629009),(1006,125906229543045),(1008,1387141674270367764),(1009,990910679573217413),(1016,123705327009940),(1019,140752992379096),(1022,1950087779065298964),(1023,122060220833927),(1027,12617908396),(1041,16040706225),(1045,886464203846024866999950450725),(1046,3320765255824324354092),(1047,1153056760108163285),(1052,1139532205316579349),(1053,14832804046),(1054,14020088513049064284205),(1055,1639370194458083389),(1056,3800484194429417340950),(1059,4706086072895540253909463344054357),(1061,972870438513442949),(1073,1153045214564909269),(1074,11437445230550093045801),(1077,15237433991081509568537),(1078,1720442134777831503),(1081,3579096234046903074820),(1087,12819292332),(1089,210013029638203),(1092,1603338098971279396),(1093,98966247743509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678450,get4 s2678450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1812056c04f0159 0x185400d801d07d6 0x31e0c385e7010a 0x3a613980af0241) (w 0x122c29485bf0972 0x2be05781248217 0x2ba087c25109ad 0x88c36980c304e6)) (q (w 0x112420f81530216 0x3fc27f83070612 0xf240f481ff01e6 0x3a411040af8882) (w 0x1124101810b0186 0x11040f483070612 0x3fe333808c81d3 0x3a42258823032a))) (q (q (w 0x11c405784110826 0x740ff801b0006 0x10a40638085014e 0x59c0ee80fe815f) (w 0x12443b540e9832a 0xc8407c833d0192 0x166c27586a30ada 0xe2c2d585130a36)) (q (w 0x6240948605013a 0xf402e807f03ca 0x7fc079818d0012 0x48a02ec48b03d2) (w 0x640f2828700e2 0xd6c1ac82bf00ba 0x660ff80e90636 0x5c21d82ed0369)))) (q (q (q (w 0x4fc0338191036e 0x9cc07380b6802f 0x78400b828b0012 0x10540b681cd020e) (w 0x122c0f4801902a6 0x11ac23181ff01d2 0x6da00bc3df08d2 0x4fc0c88015039a)) (q (w 0x541b384de802b 0xf141b480e70012 0xc2a00ac16d08d2 0xa2418c824b0232) (w 0xda40f282870cfe 0x10ec18d83c5002a 0x11a400b82d509fe 0x3cc23880af0116))) (q (q (w 0x10a407480c70792 0x29c001801d03fe 0x17cc00280850036 0x740448604802b) (w 0x5604280150036 0x740ff802307f9 0x181200bc42507ca 0x1ff42d94019810a)) (q (w 0x10bc37b849f0252 0xc0f480170916 0x2743e5842507ca 0x5e1c5801d0036) (w 0x214053817b0032 0x208c1454019802a 0x93416582d50956 0x1400b83bb05d2))))) (q (q (q (q (w 0x6c042801d014e 0x543e5842507ca 0x1ec1ac811c802f 0x39c08482e10136) (w 0x2416582d5047e 0x1774230818705d2 0xf240028471002e 0x1f2c21283e5010a)) (q (w 0xd82002c019002a 0xf041eb873b0886 0xc7400f40158186 0x5e2108315071e) (w 0x5400b83d705b5 0xe4c00d801d013a 0x6c041836d0986 0x21c3084015803a))) (q (q (w 0x130c3fb4015802a 0x5400bc61106da 0x540108600802b 0xcd41ee4019802e) (w 0xca41ce83ed00ae 0x64261860506da 0x182c0028015002e 0x56261882e800b)) (q (w 0x135c15086db0aed 0x741128099019a 0x80400d8003000a 0x740f484e30a26) (w 0xb3a00bc0a70006 0x7442128615008a 0x3340f48403002e 0x11dc13b8275076a)))) (q (q (q (w 0x6c053801d000a 0x10a42f340178006 0x814094808c8033 0x171c265824d039a) (w 0x3340f485e7072e 0x6400d801d0006 0x694250401f800a 0x144c00f402184a2)) (q (w 0x5c00c81d109c6 0x6c001847704e6 0x181200bc0a7000a 0x7423880a1002a) (w 0x1844002801b0006 0x5409985e6802b 0xd4200ac0170c22 0x218c1ce83ad069a))) (q (q (w 0xdc4261855f0b06 0x181404880930176 0x22405680450262 0x109400c86110c2a) (w 0x740f480150852 0xc00d8005019a 0xd8a001c017014e 0xd02002c32f01ce)) (q (w 0x10d42f8401582ae 0xeb418e8612802f 0x6e06e81028033 0x76315882d04f1) (w 0x1c9c03a80310585 0xb6a00fc03500c6 0x1843ca82a5021a 0x2fc2f840239076)))))) (q (q (q (q (q (w 0x15e3b885f0808b 0x17c202ec13d0be1 0x189c2f84067841e 0x1d612b85f080e3) (w 0x17c203dc2170be1 0x50c2f8407f8182 0x2160f885f08107 0x17c2043c1f30be1)) (q (w 0x5242f84089828a 0x2360a585f08117 0x17c204dc26d0be1 0x197c2f840a18e1e) (w 0x2b63aa85f0814f 0x17c2047c08f0be1 0xef42f840af8eda 0x2ee3ee85f0816f))) (q (q (w 0x17c205fc1ff1115 0x1a2c2f840c18386 0x39e10585f0818f 0x17c205cc0b90be1) (w 0x1a342f840e98472 0x3e611a85f081e7 0x17c2054c0a90be1 0x3842f8402f805e)) (q (w 0x3fe3c485f081c3 0x1a12081c12b0419 0x193a083c7a302ea 0x4260f48223067e) (w 0x88a085c2750c91 0x26412e40a5814a 0x1b4c13a8108821b 0x131c084c12f0256)))) (q (q (q (w 0x144c28c863f0a02 0x96012861c8223 0x21ac32884050055 0x196c31c83b5019a) (w 0xe6c01f83d88057 0x44e0668266807f 0x18fc32d81bf0da5 0x204012411784ee)) (q (w 0x8e05e80228103 0x46606280c90989 0xba08ec1910bcd 0x2242f3402f86de) (w 0x1562be80548113 0x4861b784730bf9 0x3a2017c02f0c15 0x11b404b871106e6))) (q (q (w 0x17f42f340978172 0x21c26183f48173 0x17ea092c07b01be 0x181404286110102) (w 0xbc09280df012e 0x179a017c0b109c2 0x17ea04bc1e906f2 0x2c630883750d12)) (q (w 0x101c30c82f3044d 0xc7c00183b50bf6 0xe1a058c0b10716 0x20f424884c91106) (w 0xb7c2b385bd0946 0x155c31c855d0c86 0x122c1da83c709a2 0xc1c586190566))))) (q (q (q (q (w 0x1664092c31f005e 0x49430840b18162 0x8240858864824b 0x13f427d86990c7e) (w 0x414048803d0306 0x25c06180cf0fe2 0xc7c04f837502b2 0x18642f3802f03d2)) (q (w 0x130c00186f103b2 0xf625a80b1024a 0x1ef42be80510011 0x1212028c36f0006) (w 0xdbc001817b085a 0xf9c01e860b08e6 0x119c3de8054813f 0x179c1b7800301ba))) (q (q (w 0x15601e860b013e 0x24417980190d01 0x1442be805f095e 0xe2c06e84670036) (w 0x185409086590c22 0x182c239836f0006 0x187200cc055007a 0x64012860b0606)) (q (w 0xc30c40198c0a 0x182c42580968037 0x36406e85fb0012 0x2cc06180db01a6) (w 0x641b9802f0ab2 0xc06840198036 0xf604280fa805f 0xe92028c44502b9)))) (q (q (q (w 0x12743cb405580c2 0x341f084cd0052 0x162429c882b0bce 0x15ec44484230ab6) (w 0x9418f86730aae 0x7842f3400d853a 0x17602e85e68053 0x179a02fc1dd0bcd)) (q (w 0x10ac2f3409783ca 0x16602c85e6813f 0x179a029c0530bcd 0x5942f340838106) (w 0x2ce0b485e68163 0x5da067c1890bcd 0x5ec21640d182f6 0x1c607c807081a7))) (q (q (w 0x8ac14580b10399 0x2058c0ef0502 0x6f204ac09507e6 0x8aa06cc49504d2) (w 0x87206dc0b301e2 0x11ec19487c70602 0x2f605e84a881bb 0xd72078c7bb0f8d)) (q (w 0x34c28f40fb8552 0xca407841058006 0xb401887c681e3 0xc612781ea805b) (w 0x17ea085c0530b41 0x4343e9412184ca 0x49630f8457064a 0x26e04d805d0141))))))) (q (q (q (q (q (q (w 0xc5a050c0970515 0x1f417f81b705ca 0x21c033406380c6 0x3d4277813a80fb) (w 0x123a008c0110232 0xac40924087849e 0x16400440f5809e 0x194085411980a6)) (q (w 0x8e01182db0012 0x5ba032c28101b5 0x8dc10440db8382 0xa040bf410b840e) (w 0x1202095c0ef024b 0x11c37e412d813e 0x4c643f870a825f 0x442099c3c50871))) (q (q (w 0xd6c185411182b2 0x72418c83c50246 0xa440d582db038e 0x7b42588283086e) (w 0x3661c0826901b2 0x9fc256828d084d 0x1202091c26903da 0xe04164413581a6)) (q (w 0x12c3d34137897e 0x48e25f81228097 0x1edc1a7848d0085 0xca4239836b0702) (w 0x185400985fa8273 0xc09c81330c32 0x175c1c080a303be 0x171c093804a8027)))) (q (q (q (w 0x1dc30885d705e6 0x2e419a82ad05d6 0xa5c1a7802d0026 0xdac3db87e3075a) (w 0xe0419481df0146 0x14c024401388e6 0x4a405080cf023a 0x25c31a8683049a)) (q (w 0x1261288102805b 0x4dc00985370c21 0xc3c330886c8027 0x18402c84d88097) (w 0xa7c1684053858e 0x6432c801280b3 0x196c085862e8027 0x15c42b3811709b6))) (q (q (w 0x7a430983cd089e 0xa402f813080c3 0x1de23d80b101de 0x1902051c6b10fc1) (w 0x1bf2058c1e9025e 0x1ecc31283d1001e 0x43a007c4d70a1a 0xc443da40cf849e)) (q (w 0x1be406786450d96 0x122c0f485230766 0x42e37e80ce8207 0x159c2768117072e) (w 0xc4c36583d50ae2 0x20ec08a410f8916 0x1be08d807300de 0xc424f8349020d))))) (q (q (q (q (w 0x190c28085710092 0x139427484ed0d32 0x130407e83b1076e 0x60a018c48b009e) (w 0x190c280808703b6 0x100429185210a4a 0x122c0f4802702b2 0xc8414c87a2804f)) (q (w 0x190c19c833d093e 0x75c02c40498cd6 0xa7c04a4059853e 0x45c351850d067a) (w 0x1ce04e85130a36 0x5201dc03b0a41 0xca4180840901c6 0x21e1b3828e802b))) (q (q (w 0x1bc402f8029039a 0x21b42da849080bf 0x1bc40148086812b 0x122014c269097e) (w 0x1b2c2b4829d04a2 0xe7a043c78d0cf6 0x94428d807309d6 0x11f4051802d049e)) (q (w 0x171c03b82590bf6 0xb62458003024e 0x148c1278251001d 0x17ea007c48b0146) (w 0xc44007807380ee 0x122c04a802d010e 0x175c30c80bf0c3a 0xdac00180130c0a)))) (q (q (q (w 0x3e1b686110052 0x4ac25f82590b85 0x7dc3ed402d897e 0xea03bc28107c6) (w 0xedc01dc1090192 0x5640308683014a 0x49c01681e90222 0xb624d804f09ce)) (q (w 0x9a4016874105e5 0xb60018619097e 0xf3c19182b710e5 0x14e42b883390dde) (w 0x139427484ed0cd6 0x13c38380fd0532 0xec052406180b2 0x4440ac868305e2))) (q (q (w 0x56a01dc05b03d2 0x161419c84bd08a6 0x1394271830f0cd6 0x1c1c07e8061058a) (w 0x1e8c285405b809e 0xa6415b83b10b5a 0x16437586ef079a 0x142a030c48b012a)) (q (w 0x19c419081c1033e 0xc441e5801d0c56 0x14d42b485b900c2 0x25412782510092) (w 0xb430e848b0776 0x186405f83eb00b6 0xc1b586050bae 0x4c007836d0c22)))))) (q (q (q (q (q (w 0x1ebc08c8078801f 0xbc00282e3006a 0xc0ef835f017a 0xca423980b90f62) (w 0xee4011401d812e 0x741e283c31076 0x3bc06e4023812e 0x9cc050402d8502)) (q (w 0x33c08780b10b8e 0x28c0288047049a 0x3c2017c48b03d2 0xd62fd806501de) (w 0x2e430a8003005e 0xbe23987b10c3a 0xbc09380230b8d 0x40c01a40238792))) (q (q (w 0x72017c0990126 0xbc09385c7078a 0x8c048861d01aa 0xc00d86050652) (w 0x11cc05c87b10792 0xf840558072803b 0x7400d861d0c2a 0x3c05c87b10026)) (q (w 0x1eda00dc5d708e6 0x1b7200ec0911072 0x30c00a402381a6 0x560f48159014a) (w 0x11cc00a82ef0bf5 0x740018619009e 0xbdc01d85fa802b 0xc30c804f05de)))) (q (q (q (w 0x8c00a8605013a 0x42a00ac00308e6 0x1f842918027021a 0x122c02781e90222) (w 0x7401685fa803b 0xc30c8031024e 0x1ffc00280088047 0x24407d83450266)) (q (w 0x187419484730046 0x1dc2fd4005820a 0x11442e3801d049a 0x181404e805b024e) (w 0x5430c861d000a 0x4c00d85d70006 0x1600c8101001e 0x14e42b882dd01e9))) (q (q (w 0x13b434c86430c72 0x3e27284e309d2 0x4293855d0195 0x144c010850d0e8a) (w 0x264049802b0b52 0x9dc1da848b03d2 0x46a009c47704ea 0x642eb401580d2)) (q (w 0x17ec09181348037 0xd4c22d802904ca 0x187430283a7097e 0x9400186190036) (w 0x10a00ec0050c16 0x8619580090166 0x25c029811900a9 0x9e02980208047))))) (q (q (q (q (w 0x8e19580230041 0xbec39483d90f3d 0x7a406681130766 0x1ca401382f28053) (w 0x2c01040278702 0x12c16980270fa2 0x19bc01485fb0916 0x94406d400b871a)) (q (w 0x191436a859f049e 0x19bc014848b0016 0x2e1da80030c32 0x28426d824d0fc1) (w 0x4c32882730abe 0x171c01185fb08ee 0xc30c800b024e 0xc30c801d0ea2))) (q (q (w 0x2e30880050c16 0x1bc11680eb01a1 0x1f6c145819903ee 0x4e00184750502) (w 0x1aec337803f0f3d 0x14cc3774021809e 0x54c3d6872f061a 0x1b403587430012)) (q (w 0x4c20381cd0512 0x1b9c01081270b8e 0x122c1fb800f0882 0x17ec14083b50656) (w 0x1d44001861906fa 0x182c0018619003a 0x6c0058611000a 0x3e04f84868017)))) (q (q (q (w 0x117c1f687e30669 0xdc426183dd0d0e 0xdc4261800f073a 0x186400d80390242) (w 0x14305800b0006 0x6c159871a8017 0x1430580030c32 0x126c30885370c0a)) (q (w 0x17a007c00b003a 0x30c09240138986 0x4c01981cf0bf6 0x130c04e80030c32) (w 0x14305800b0c0a 0x2d2002c01b001e 0x1c92005c0050112 0x114074400f8022))) (q (q (w 0xdac194851f09c2 0x39c30e4011800a 0x13cc09d4013800a 0x8600281a0803b) (w 0x15c42768505001d 0x8e008860a801f 0x117c002839d01fd 0x8c132801a804f)) (q (w 0x2e00186190016 0xdc426180270905 0x68400585fa8047 0x1e14020400b800a) (w 0x1ec0568846804f 0xae24584e10053 0x128a014c0050051 0x1394321849f107e)))))))) (q (q (q (q (q (w 0xd243d980270b1a 0x9e248848b07a2 0xb607b804d04b5 0xbe002807500f9) (w 0x564013800f00b5 0xf2406c400f800a 0xc60028036804f 0x32400085010039)) (q (w 0xb402c84e9018a 0xc4c01380310482 0x13c24183e7016e 0x187425f812d02b2) (w 0x1814012860b08e6 0x1400186190016 0x409380b68003 0x6002861d097e))) (q (q (w 0xe2c044809f0055 0x181400d85fb0002 0xf9c00780050016 0x41c580030c32) (w 0x2c302801b0bf6 0xd9c00f8364801f 0x1f6c0f1846d01da 0x1ec01780670152)) (q (w 0x5200ec00509c2 0xd9c004828b01da 0x1384063808b011a 0x11f400e4015800a) (w 0x182c23980150052 0x138405b80810916 0xe2c00781270b8e 0x6c2fd86050002)))) (q (q (q (w 0x600280030016 0xd9a007c00509c1 0x12fc00b86f1014e 0x1406f4015800a) (w 0x76002807a802f 0x1fa00fc0050089 0x140424025800a 0xa6002811e804f)) (q (w 0x23a015c00500ad 0x14003402d800a 0xbe00280ae800f 0x302018c0050175) (w 0x140794033800a 0xde00280f8806b 0x38201cc0050079 0x14044403b800a))) (q (q (w 0xfe0028070807b 0x172020c0050105 0x1404d4043800a 0x60008610800b) (w 0x27c01940458cb2 0x130c132812d007a 0x182c00580030c32 0x17ec00d8001008a)) (q (w 0x2e00780168003 0xfc07280310011 0x9c01b802f08ea 0x3c40340018002) (w 0x94020801c802f 0x7c00540098012 0x2601a80088017 0x5c08c804300c5))))) (q (q (q (w 0x171c04b800f005a 0xa7401d85350d2a 0x184430a80110c0a 0x400c861d0bae) (w 0x6a007c60b002a 0x18440078001000e 0x2cc0148008800f 0x20400986048013)) (q (w 0x9ec193400f800e 0x15ec29c85470536 0x2c2ab855b03ce 0x210432882b902be) (w 0x185430c875107c2 0x122c06683b50696 0x181400d80030002 0x2e0038081001e))) (q (q (w 0x2400284750071 0x1dca002c61d0bf6 0x187406985fb097e 0x18140008003000a) (w 0x2c003834b01ae 0x2601085fa800b 0xe2c30a84d10c31 0x2400080030c0a)) (q (w 0x1c1da800b000a 0x430a40058c22 0x182c32c80048003 0x160118004800f) (w 0x3342fd82810055 0x181400d800d0186 0x1c0018619000a 0x2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h63 h64 h78 h80 h92 h96 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3977 u15 15) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2678450 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1294,(R Z2592 u122 122),Z4115⟩,⟨(R u1 Z408 1),(R u96 (R u79 Z1585 79) 96),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u1 Z408 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1995 101),Z3512,(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2329,Z3782,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1364 u28 28) u59 59),Z2645,(R u65 Z70 65)⟩,⟨(R Z480 u14 14),(R u36 Z1728 36),(R (R Z3180 u58 58) u64 64),(R Z480 u14 14)⟩,⟨(R (R u79 Z774 79) u80 80),(R u57 Z2070 57),Z3574,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1080 21),(R u78 Z2371 78),Z3854,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1484 85),Z2806,(R u36 Z150 36)⟩,⟨Z505,(R (R Z1813 u97 97) u100 100),(R u96 Z3306 96),Z505⟩,⟨Z922,(R Z2164 u122 122),Z3665,Z922⟩,⟨(R u21 Z1144 21),(R u79 Z2415 79),Z3900,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u78 Z1538 78) 96),(R u121 Z2938 121),(R u78 Z284 78)⟩,⟨Z547,(R u101 Z1932 101),Z3415,Z547⟩,⟨(R Z959 u17 17),Z2218,Z3735,(R Z959 u17 17)⟩,⟨(R u96 Z1219 96),(R u57 Z2490 57),Z4025,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1312 u28 28) u58 58),(R (R Z2616 u52 52) u59 59),Z4125⟩,⟨(R u65 Z447 65),(R u96 Z1647 96),Z3105,(R u65 Z447 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z2000 101),Z3519,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1037 u92 92),Z2340,Z3789,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1381,(R u124 Z2682 124),(R u1 Z103 1)⟩,⟨(R u78 Z491 78),Z1758,(R Z3205 u122 122),(R u78 Z491 78)⟩,⟨Z883,(R u121 Z2093 121),Z3579,Z883⟩,⟨(R u85 Z1103 85),(R u78 Z2375 78),Z3873,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,(R u85 Z1493 85),Z2851,Z158⟩,⟨Z520,(R u36 Z1831 36),Z3321,Z520⟩,⟨Z927,(R Z2169 u122 122),Z3707,Z927⟩,⟨(R u85 Z1159 85),Z2435,Z3922,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R u78 Z1542 78) 96),(R u121 Z2942 121),(R u79 Z331 79)⟩,⟨Z554,(R u101 Z1937 101),Z3436,Z554⟩,⟨Z970,Z2222,Z3759,Z970⟩,⟨(R u57 Z1239 57),Z2551,Z4034,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1337 u92 92) u122 122),Z2632,(R (R Z4137 u56 56) u120 120)⟩,⟨Z459,(R u96 (R Z1656 u80 80) 96),(R u63 (R u57 Z3117 57) 63),Z459⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z2022 36),Z3545,(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1041 u92 92),(R Z2353 u14 14),Z3820,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1391 u92 92),Z2770,(R u65 Z118 65)⟩,⟨(R u78 Z497 78),(R u36 Z1770 36),(R Z3210 u122 122),(R u78 Z497 78)⟩,⟨Z898,(R Z2112 u97 97),Z3613,Z898⟩,⟨(R u85 Z1109 85),(R u63 Z2385 63),Z3878,(R u85 Z1109 85)⟩⟩,⟨⟨Z172,Z1518,(R u57 Z2925 57),Z172⟩,⟨Z532,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3328,Z532⟩,⟨(R Z934 u81 81),(R (R Z2193 u44 44) u59 59),Z3713,(R Z934 u81 81)⟩,⟨(R u85 Z1169 85),(R (R Z2458 u44 44) u64 64),Z3931,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1546 78),(R u124 (R u121 Z3027 121) 124),(R Z349 u69 69)⟩,⟨Z558,Z1958,Z3491,Z558⟩,⟨Z980,(R u124 Z2261 124),Z3764,Z980⟩,⟨(R u121 Z1265 121),(R (R Z2567 u52 52) u58 58),(R (R Z4046 u56 56) u120 120),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,Z2641,(R (R Z4150 u56 56) u120 120)⟩,⟨Z473,(R u36 Z1723 36),(R (R Z3155 u117 117) u127 127),Z473⟩,⟨(R u79 Z761 79),(R (R Z2062 u100 100) u120 120),Z3568,(R u79 Z761 79)⟩,⟨(R u85 Z1066 85),(R u78 Z2365 78),Z3830,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1452 21),Z2797,(R u65 Z129 65)⟩,⟨Z501,Z1782,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z501⟩,⟨(R Z906 u17 17),(R (R Z2140 u44 44) u58 58),Z3656,(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),(R u63 Z2394 63),Z3882,(R u21 Z1130 21)⟩⟩,⟨⟨Z179,(R u96 (R u78 Z1529 78) 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z179⟩,⟨(R u79 Z543 79),(R u101 Z1895 101),Z3337,(R u79 Z543 79)⟩,⟨Z945,Z2201,Z3719,Z945⟩,⟨Z1182,(R Z2485 u80 80),Z4017,Z1182⟩⟩,⟨⟨Z402,(R (R Z1574 u15 15) u32 32),(R u121 Z3040 121),Z402⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1985 101),Z3506,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z988 u81 81),Z2299,Z3775,(R Z988 u81 81)⟩,⟨(R u121 Z1277 121),Z2586,Z4058,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1296,Z2594,Z4116⟩,⟨(R u1 Z411 1),(R u96 (R u79 Z1587 79) 96),(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u1 Z411 1)⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1996 101),Z3514,(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2330,Z3783,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1365 u28 28) u59 59),Z2646,(R u65 Z71 65)⟩,⟨(R u78 Z486 78),Z1755,(R (R Z3181 u58 58) u64 64),(R u78 Z486 78)⟩,⟨(R (R u79 Z775 79) u80 80),(R u57 Z2074 57),Z3575,(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1081 21),Z2372,Z3861,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1487 85),(R u63 Z2823 63),(R u36 Z151 36)⟩,⟨Z512,(R (R Z1814 u97 97) u100 100),(R u124 (R u96 Z3309 96) 124),Z512⟩,⟨Z923,(R Z2166 u122 122),Z3666,Z923⟩,⟨(R u85 Z1156 85),(R u79 Z2421 79),Z3902,(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 Z1539 96),(R u121 Z2939 121),(R u78 Z287 78)⟩,⟨Z548,(R u101 Z1933 101),Z3432,Z548⟩,⟨(R Z962 u17 17),Z2219,Z3746,(R Z962 u17 17)⟩,⟨(R u96 Z1222 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4026,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1313 u58 58),(R (R Z2618 u52 52) u59 59),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u65 Z449 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u63 (R u57 Z3106 57) 63),(R u65 Z449 65)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2009,Z3521,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1038,Z2341,Z3810,Z1038⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u92 92),(R u124 Z2688 124),(R u1 Z104 1)⟩,⟨(R u78 Z492 78),(R (R Z1760 u97 97) u100 100),(R Z3206 u122 122),(R u78 Z492 78)⟩,⟨Z894,(R u121 Z2100 121),Z3598,Z894⟩,⟨(R u85 Z1106 85),Z2376,Z3874,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1496,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u36 Z159 36)⟩,⟨Z521,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3322,Z521⟩,⟨Z929,Z2170,Z3708,Z929⟩,⟨(R u85 Z1166 85),Z2444,Z3923,(R u85 Z1166 85)⟩⟩,⟨⟨Z332,(R u78 Z1543 78),(R u121 Z2943 121),Z332⟩,⟨(R u79 Z555 79),(R u101 Z1938 101),Z3437,(R u79 Z555 79)⟩,⟨Z971,(R u124 Z2252 124),Z3760,Z971⟩,⟨(R u57 Z1242 57),(R (R Z2562 u52 52) u58 58),Z4041,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1338 u92 92) u122 122),Z2633,Z4139⟩,⟨Z462,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u63 (R u57 Z3118 57) 63),Z462⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z2029 36),Z3563,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2359 78),Z3821,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1392 u92 92),Z2771,(R u65 Z126 65)⟩,⟨(R u78 Z498 78),(R u36 Z1773 36),(R u63 Z3227 63),(R u78 Z498 78)⟩,⟨Z899,Z2117,Z3652,Z899⟩,⟨(R u85 Z1111 85),Z2387,Z3879,(R u85 Z1111 85)⟩⟩,⟨⟨Z173,(R (R Z1521 u14 14) u32 32),(R u57 Z2926 57),Z173⟩,⟨(R u79 Z539 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3331,(R u79 Z539 79)⟩,⟨Z936,(R (R Z2194 u44 44) u59 59),Z3715,Z936⟩,⟨(R u85 Z1170 85),(R (R Z2460 u44 44) u64 64),Z3932,(R u85 Z1170 85)⟩⟩,⟨⟨Z382,Z1553,(R u124 (R u121 Z3028 121) 124),Z382⟩,⟨Z565,(R u37 Z1960 37),Z3495,Z565⟩,⟨Z982,(R u124 Z2265 124),Z3767,Z982⟩,⟨(R u121 Z1268 121),Z2579,Z4048,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1353,Z2642,Z4152⟩,⟨Z474,(R u36 Z1724 36),Z3158,Z474⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z2063 u100 100) u120 120),Z3569,(R (R u79 Z771 79) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2367,Z3833,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1456 21),(R (R Z2800 u117 117) u120 120),(R u65 Z130 65)⟩,⟨(R u78 Z502 78),Z1785,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u78 Z502 78)⟩,⟨(R Z908 u17 17),(R (R Z2141 u44 44) u58 58),Z3658,(R Z908 u17 17)⟩,⟨(R u21 Z1131 21),(R u63 Z2399 63),Z3883,(R u21 Z1131 21)⟩⟩,⟨⟨Z181,(R u96 Z1530 96),(R u121 Z2935 121),Z181⟩,⟨(R u79 Z544 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3339,(R u79 Z544 79)⟩,⟨Z946,Z2205,Z3721,Z946⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z2486 u80 80),Z4018,(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1580 96),(R u121 Z3041 121),(R Z403 u80 80)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1986 101),Z3508,(R (R Z590 u28 28) u44 44)⟩,⟨Z989,(R u101 Z2317 101),Z3776,Z989⟩,⟨(R u121 Z1280 121),(R Z2588 u122 122),(R (R Z4061 u56 56) u120 120),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1310 u28 28) u58 58),Z2613,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u65 Z434 65),(R u79 Z1596 79),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u65 Z434 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1997 101),Z3515,(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2332,Z3784,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1366 u28 28) u59 59),(R u124 Z2675 124),(R u1 Z91 1)⟩,⟨Z488,Z1756,(R Z3183 u58 58),Z488⟩,⟨(R u79 Z776 79),(R u57 Z2076 57),Z3577,(R u79 Z776 79)⟩,⟨(R u21 Z1083 21),(R u78 Z2373 78),Z3866,(R u21 Z1083 21)⟩⟩,⟨⟨Z155,(R u85 Z1488 85),(R u63 Z2824 63),Z155⟩,⟨Z515,(R u36 Z1819 36),Z3317,Z515⟩,⟨Z924,(R Z2167 u122 122),Z3668,Z924⟩,⟨(R u85 Z1157 85),(R u79 Z2426 79),Z3911,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u96 (R u78 Z1540 78) 96),(R u121 Z2940 121),(R u78 Z288 78)⟩,⟨(R u79 Z550 79),(R u101 Z1934 101),Z3433,(R u79 Z550 79)⟩,⟨Z967,Z2220,Z3756,Z967⟩,⟨(R u96 Z1225 96),(R u121 Z2516 121),Z4027,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1314 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z4133⟩,⟨(R u65 Z450 65),(R u96 (R Z1654 u92 92) 96),(R u57 Z3111 57),(R u65 Z450 65)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2011,Z3524,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1039 u92 92),Z2343,Z3816,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),(R (R Z2696 u100 100) u120 120),(R u65 Z116 65)⟩,⟨Z495,(R (R Z1761 u97 97) u100 100),(R Z3207 u122 122),Z495⟩,⟨Z896,(R u121 Z2102 121),Z3608,Z896⟩,⟨(R u85 Z1107 85),Z2382,Z3875,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1500,(R u57 Z2923 57),(R u36 Z160 36)⟩,⟨Z522,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3325,Z522⟩,⟨(R Z930 u81 81),Z2188,Z3710,(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R (R Z2456 u44 44) u64 64),Z3929,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1544,(R u121 Z2944 121),(R u79 Z334 79)⟩,⟨(R u79 Z556 79),(R u101 Z1939 101),Z3439,(R u79 Z556 79)⟩,⟨Z972,(R u124 Z2255 124),Z3762,Z972⟩,⟨(R u57 Z1248 57),(R (R Z2563 u52 52) u58 58),Z4042,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1339 u122 122),Z2636,(R (R Z4144 u56 56) u120 120)⟩,⟨Z463,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u121 Z3137 121),Z463⟩,⟨(R (R u78 Z721 78) u80 80),Z2046,Z3564,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1060 85),Z2361,Z3823,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1393,(R (R Z2776 u53 53) u56 56),(R u65 Z127 65)⟩,⟨Z499,(R u36 Z1774 36),(R u63 Z3231 63),Z499⟩,⟨Z901,Z2135,Z3653,Z901⟩,⟨(R u85 Z1112 85),(R u63 Z2388 63),Z3880,(R u85 Z1112 85)⟩⟩,⟨⟨Z175,(R (R Z1524 u14 14) u32 32),(R u57 Z2927 57),Z175⟩,⟨Z541,(R u101 Z1889 101),Z3333,Z541⟩,⟨Z941,(R (R Z2195 u44 44) u59 59),Z3716,Z941⟩,⟨(R u85 Z1171 85),(R (R Z2461 u44 44) u64 64),Z3933,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z400 u80 80),(R u63 Z1566 63),(R u124 (R u121 Z3029 121) 124),(R Z400 u80 80)⟩,⟨Z567,(R u37 Z1961 37),Z3500,Z567⟩,⟨(R Z983 u81 81),(R u124 Z2268 124),Z3769,(R Z983 u81 81)⟩,⟨(R u121 Z1271 121),Z2580,Z4056,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1358,Z2643,(R (R Z4163 u56 56) u120 120)⟩,⟨Z475,(R u36 Z1726 36),Z3166,Z475⟩,⟨(R (R u79 Z772 79) u80 80),Z2064,Z3570,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1077 21),(R u78 Z2368 78),Z3835,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),(R (R Z2802 u117 117) u120 120),Z141⟩,⟨(R u78 Z503 78),Z1808,(R u124 Z3302 124),(R u78 Z503 78)⟩,⟨Z920,(R (R Z2143 u44 44) u58 58),Z3660,Z920⟩,⟨(R u21 Z1133 21),Z2409,Z3885,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z189 u100 100),(R u78 Z1536 78),(R u121 Z2936 121),(R Z189 u100 100)⟩,⟨(R u79 Z545 79),(R u37 Z1908 37),Z3341,(R u79 Z545 79)⟩,⟨Z954,Z2214,Z3722,Z954⟩,⟨(R u96 Z1213 96),(R Z2487 u80 80),Z4023,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u96 (R u79 Z1582 79) 96),(R u124 Z3095 124),(R Z405 u80 80)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1987 101),Z3509,(R (R Z591 u28 28) u44 44)⟩,⟨Z992,(R u101 Z2320 101),Z3778,Z992⟩,⟨(R Z1282 u81 81),(R Z2589 u122 122),Z4063,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1311 u28 28) u58 58),(R (R Z2615 u52 52) u59 59),Z4124⟩,⟨(R u65 Z441 65),(R u96 Z1641 96),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u65 Z441 65)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1998 101),Z3517,(R (R Z617 u80 80) u92 92)⟩,⟨Z1031,Z2335,Z3787,Z1031⟩⟩,⟨⟨(R u1 Z102 1),Z1378,Z2677,(R u1 Z102 1)⟩,⟨Z489,Z1757,(R (R Z3184 u58 58) u64 64),Z489⟩,⟨Z795,(R u57 Z2080 57),Z3578,Z795⟩,⟨(R u21 Z1085 21),(R u78 Z2374 78),Z3868,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1490 85),(R (R Z2829 u53 53) u56 56),(R u36 Z156 36)⟩,⟨Z516,(R u36 Z1822 36),Z3318,Z516⟩,⟨Z925,(R Z2168 u122 122),Z3670,Z925⟩,⟨(R u85 Z1158 85),(R Z2429 u127 127),(R (R Z3914 u56 56) u120 120),(R u85 Z1158 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u96 Z1541 96),(R u121 Z2941 121),(R u78 Z290 78)⟩,⟨(R u79 Z551 79),(R u101 Z1936 101),Z3434,(R u79 Z551 79)⟩,⟨Z969,Z2221,Z3758,Z969⟩,⟨Z1235,Z2541,(R (R Z4030 u56 56) u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1336 u92 92) u122 122),Z2630,Z4134⟩,⟨Z455,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u57 Z3112 57),Z455⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z2016 36),Z3525,(R (R u78 Z718 78) u80 80)⟩,⟨(R Z1040 u92 92),Z2346,Z3817,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1390 u92 92),Z2753,(R u65 Z117 65)⟩,⟨(R u78 Z496 78),Z1765,(R Z3209 u122 122),(R u78 Z496 78)⟩,⟨Z897,(R u121 Z2106 121),Z3611,Z897⟩,⟨(R u85 Z1108 85),Z2383,Z3876,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1507,(R u57 Z2924 57),(R u36 Z161 36)⟩,⟨Z528,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3327,Z528⟩,⟨(R Z932 u81 81),(R (R Z2191 u44 44) u59 59),Z3712,(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),(R Z2457 u44 44),Z3930,(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1545 78),(R (R u121 Z2945 121) u122 122),(R u79 Z335 79)⟩,⟨(R u79 Z557 79),(R u101 Z1941 101),Z3488,(R u79 Z557 79)⟩,⟨Z979,(R u124 Z2259 124),Z3763,Z979⟩,⟨(R u57 Z1251 57),(R (R Z2565 u52 52) u58 58),Z4043,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1340 u92 92) u122 122),Z2639,Z4146⟩,⟨Z469,Z1712,(R u121 Z3138 121),Z469⟩,⟨(R (R u78 Z723 78) u80 80),(R (R Z2058 u100 100) u120 120),Z3566,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1062 85),(R u78 Z2362 78),Z3825,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),Z2796,(R u65 Z128 65)⟩,⟨Z500,(R u36 Z1775 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z500⟩,⟨Z903,(R (R Z2138 u44 44) u58 58),Z3654,Z903⟩,⟨Z1128,(R u63 Z2390 63),Z3881,Z1128⟩⟩,⟨⟨Z178,(R u96 Z1527 96),(R u57 Z2928 57),Z178⟩,⟨Z542,(R u101 Z1891 101),Z3335,Z542⟩,⟨Z944,Z2198,Z3718,Z944⟩,⟨Z1180,(R Z2484 u80 80),(R (R Z3936 u56 56) u120 120),Z1180⟩⟩,⟨⟨(R Z401 u80 80),(R u63 Z1571 63),(R u121 Z3039 121),(R Z401 u80 80)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1970 37),Z3505,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R Z2271 u100 100),Z3774,(R Z985 u81 81)⟩,⟨(R u121 Z1274 121),Z2583,Z4057,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1363 u28 28) u59 59),Z2644,(R u65 Z69 65)⟩,⟨Z479,(R u36 Z1727 36),(R (R Z3179 u58 58) u64 64),Z479⟩,⟨(R (R u79 Z773 79) u80 80),(R u57 Z2067 57),Z3572,(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1078 21),Z2369,Z3840,(R u21 Z1078 21)⟩⟩,⟨⟨Z149,(R u85 Z1482 85),(R (R Z2803 u117 117) u120 120),Z149⟩,⟨(R u78 Z504 78),Z1811,(R u124 (R u96 Z3303 96) 124),(R u78 Z504 78)⟩,⟨Z921,Z2144,Z3663,Z921⟩,⟨(R u21 Z1142 21),Z2413,Z3886,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1537 96),(R u121 Z2937 121),(R Z190 u100 100)⟩,⟨Z546,(R u37 Z1911 37),Z3412,Z546⟩,⟨Z956,Z2217,Z3724,Z956⟩,⟨(R u96 Z1216 96),Z2488,Z4024,(R u96 Z1216 96)⟩⟩,⟨⟨Z406,(R u96 Z1584 96),(R u124 (R Z3099 u122 122) 124),Z406⟩,⟨Z600,(R u101 Z1988 101),Z3510,Z600⟩,⟨(R (R Z1011 u28 28) u52 52),Z2325,Z3780,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1288,(R Z2591 u122 122),Z4114,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
