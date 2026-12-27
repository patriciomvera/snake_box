import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2671530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 1728707) (lf 60480052314150)) (node (node (lf 10268778631) (lf 125355600674856) (lf 10268778631) (lf 10268778631)) (lf 1532067) (lf 1695939) (lf 17248919785)) (node (node (lf 46732801122323) (lf 15033262176) (lf 46732801122323) (lf 46732801122323)) (lf 12953460881) (lf 14698602707) (lf 17249050849)) (node (lf 10805797007) (lf 12550824091) (lf 14698569883) (lf 3195197))) (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 15503532199) (lf 8412670172895966150788) (lf 136904835915945)) (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (lf 12684992677) (lf 13758931085) (lf 67076786634802)) (node (node (lf 14295441557) (lf 2064619) (lf 14295441557) (lf 14295441557)) (lf 32988906012708) (lf 117112082825364) (lf 3350935)) (node (lf 53330676293657) (lf 139101174472885) (lf 15101321435) (lf 3162439))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 16040845519) (lf 2023655)) (node (lf 18143619768329) (lf 1107989974287270054) (lf 1108004270019068102) (lf 3293463)) (node (lf 12953329809) (lf 12953575599) (lf 141302345490593) (lf 3342673))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 1044949476048404616) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681342992) (lf 123709085556881) (lf 140754468946156)) (node (lf 155037179535378) (lf 106115288703129) (lf 16711885013) (lf 3326247)) (node (lf 29140078370853) (lf 106115691323553) (lf 59380406452260) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 55531042021381) (lf 9076870068535266394310)) (node (node (lf 9731907717) (lf 136350717116456) (lf 9731907717) (lf 9731907717)) (lf 3288703013) (lf 1053962173398220994) (lf 1153052362330144976)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 1744981) (lf 17249018049)) (node (lf 12819062927) (lf 35738222026805) (lf 1567305453124927564) (lf 3326269))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 12027664488512300269574) (lf 15638241449)) (node (node (lf 13758472325) (lf 116561118134336) (lf 13758472325) (lf 13758472325)) (lf 15906349229) (lf 5436465223) (lf 2023603)) (node (lf 12147925125) (lf 103916265447589) (lf 52232641470487) (lf 3293449)) (node (lf 1319057) (lf 12685058221) (lf 14967070935) (lf 3342663))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 15638077639) (lf 2056427)) (node (node (lf 2951695242168969052172) (lf 15302418532) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819226767) (lf 53331750412305) (lf 1153058410315186360)) (node (lf 17593863946248) (lf 135252682358950) (lf 14564384981) (lf 3326235)) (node (lf 123708011454617) (lf 35738356260913) (lf 1153045214564843680) (lf 3244381))) (node (node (node (lf 22541129293831) (lf 1335403) (lf 22541129293831) (lf 22541129293831)) (lf 385059) (lf 647245) (lf 7449927727)) (node (node (lf 3422724115) (lf 15772319828) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 1712273) (lf 140754468831420)) (node (lf 1794203) (lf 9150449853405299277976) (lf 15101272217) (lf 3260715)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 1062977070778040484) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 125353990062096) (lf 548883) (lf 548883)) (lf 1368103) (lf 15369609413) (lf 9076870067985174806694)) (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 7315529805) (lf 1153052362061512880)) (node (node (lf 10268876947) (lf 16913301604) (lf 10268876947) (lf 10268876947)) (lf 12148170899) (lf 50583239802948) (lf 3187075)) (node (lf 122056529363086) (lf 106115557187765) (lf 6510338139) (lf 3326271))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 13893165191) (lf 2040041)) (node (node (lf 9731956871) (lf 126456722931776) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 7449731143) (lf 1859795)) (node (lf 7822230218758660702340) (lf 846777897163571348) (lf 51682885648406) (lf 3178773)) (node (lf 12953329817) (lf 1564735) (lf 53332690051153) (lf 3260747))) (node (node (node (lf 1543626759) (lf 14227767331) (lf 1543626759) (lf 1543626759)) (lf 101716168319113) (lf 14564335813) (lf 16980484325)) (node (node (lf 97316511015049) (lf 1925187) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 1712335) (lf 2056315)) (node (lf 119309428007061) (lf 16711622837) (lf 136904298930391) (lf 3260709)) (node (lf 319523) (lf 35738289143856) (lf 6913040483) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 2064547) (lf 22541666164741) (lf 22541666164741)) (lf 876603) (lf 745551) (lf 16040911023)) (node (node (lf 3025491222364862709779) (lf 125358687682646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318390276241) (lf 6107603027) (lf 7449862207)) (node (lf 12684845197) (lf 4228341811) (lf 1794139) (lf 3211569)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 1892455) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 15369543813) (lf 16712016103)) (node (node (lf 6198790635083801870468) (lf 125356405981236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 6241755149) (lf 1007667)) (node (node (lf 14295408787) (lf 16913317990) (lf 14295408787) (lf 14295408787)) (lf 33538661834789) (lf 119311307415701) (lf 3260675)) (node (lf 122058542629006) (lf 139100906021045) (lf 6376087639) (lf 3227973))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 26391030841352) (lf 127008023109831) (lf 1925227)) (node (node (lf 11745222791) (lf 16913006656) (lf 11745222791) (lf 11745222791)) (lf 7449468967) (lf 16040730831) (lf 16712130791)) (node (lf 1252047976952643590) (lf 12416606375) (lf 122610110881991) (lf 3326229)) (node (lf 15101075617) (lf 12953575611) (lf 53332622934048) (lf 3211601))) (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 15638143185) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 16644595832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 15101206733) (lf 16980598971)) (node (lf 972878684850651272) (lf 12416524441) (lf 136903762043033) (lf 3211559)) (node (lf 1368227) (lf 35738154827808) (lf 59930162274341) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 12175328519692063703106) (lf 17248936173)) (node (node (lf 945853788618653843) (lf 136353804124246) (lf 945853788618653843) (lf 945853788618653843)) (lf 11879686289) (lf 102157552558725185994768402) (lf 7382745150)) (node (lf 103364831690900) (lf 12819341499) (lf 6376087635) (lf 3227955)) (node (lf 95119098552453) (lf 680003) (lf 61029808136231) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 1859779) (lf 495452590436827174)) (node (node (lf 11342520455) (lf 126455112319016) (lf 11342520455) (lf 11342520455)) (lf 1925307) (lf 1925327) (lf 17248919761)) (node (node (lf 29138736029701) (lf 15772418144) (lf 29138736029701) (lf 29138736029701)) (lf 7084346957107568115856) (lf 14430134419) (lf 17249050817)) (node (lf 14966595739) (lf 16845856923) (lf 1126021967331868826) (lf 3244349))) (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419399) (lf 1630279) (lf 15638257833)) (node (node (lf 11611021453) (lf 16912908340) (lf 11611021453) (lf 11611021453)) (lf 11611185293) (lf 15906480269) (lf 2056439)) (node (node (lf 99516071190661) (lf 16913465464) (lf 99516071190661) (lf 99516071190661)) (lf 32988906012692) (lf 118761551593620) (lf 3178761)) (node (lf 53330676293649) (lf 12953559213) (lf 123710025162959) (lf 3211591))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 101716705222823) (lf 14564253893) (lf 1941739)) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (lf 12819226791) (lf 16040714383) (lf 2023639)) (node (lf 18143619751945) (lf 135252682408114) (lf 1108007568621101254) (lf 3326231)) (node (lf 15100813457) (lf 1564859) (lf 1153045214564909264) (lf 3162451))) (node (node (node (lf 891803995215036551) (lf 15436374118) (lf 891803995215036551) (lf 891803995215036551)) (lf 368675) (lf 1044953874094915720) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 14027432081) (lf 1153060609606910140)) (node (lf 155037179789339) (lf 101716973658265) (lf 14564368537) (lf 3162411)) (node (lf 55528357437477) (lf 141300197744801) (lf 130307497681061) (lf 3260781)))) (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 8412526040113757855906) (lf 11953868503918561476612) (lf 9076870068535266394278)) (node (node (lf 92919001325701) (lf 16912810024) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 1679437) (lf 1153052362330144944)) (node (node (lf 10182836929063844724740) (lf 15301697636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11289668610479358230546) (lf 51132995625029) (lf 17248821441)) (node (lf 14966546575) (lf 35738221977645) (lf 1567303803656110156) (lf 3162431))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 12027736546106338197510) (lf 16712016101)) (node (node (lf 13758734477) (lf 117660629778496) (lf 13758734477) (lf 13758734477)) (lf 15906218125) (lf 6376005711) (lf 2056419)) (node (lf 14295408773) (lf 101716973625493) (lf 47834326425623) (lf 3326217)) (node (lf 1581217) (lf 139100905971885) (lf 14967038159) (lf 3162443))) (node (node (node (lf 1543577607) (lf 1597475) (lf 1543577607) (lf 1543577607)) (lf 128105521160359) (lf 15638143175) (lf 1941613)) (node (node (lf 2951695242168969052168) (lf 15435874371) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040583343) (lf 53331750395921) (lf 1153058410315055288)) (node (lf 17593863929864) (lf 12953526453) (lf 136903762043093) (lf 3326241)) (node (lf 123708011454609) (lf 35738356260897) (lf 9445746397715736690848) (lf 3277149))) (node (node (node (lf 22541666164743) (lf 1925283) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 630851) (lf 7449731119)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 15101206673) (lf 8255299679)) (node (lf 14698111123) (lf 1531963) (lf 136904298930329) (lf 3309867)) (node (lf 29140078338053) (lf 9445602264933595545760) (lf 1044961022799544484) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 13758931077) (lf 15638257893)) (node (node (lf 10268844169) (lf 116560312827956) (lf 10268844169) (lf 10268844169)) (lf 4094009357) (lf 6241755205) (lf 1153051262549885104)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 50583239802900) (lf 3195139)) (node (lf 122058542678170) (lf 12953559227) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 216195324652584968) (lf 15503909063) (lf 16712016041)) (node (node (lf 96216999387271) (lf 12885778496) (lf 96216999387271) (lf 96216999387271)) (lf 4228259887) (lf 7449862223) (lf 1859763)) (node (lf 47830433718291) (lf 828761849185206420) (lf 47834259308566) (lf 3195157)) (node (lf 15100813465) (lf 4362592315) (lf 53332690051105) (lf 3293515))) (node (node (node (lf 2617368583) (lf 14228414548) (lf 2617368583) (lf 2617368583)) (lf 128105521160357) (lf 14027366537) (lf 15906676941)) (node (node (lf 97316510998665) (lf 1597547) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622121) (lf 14027448465) (lf 1007707)) (node (lf 828750302635262088) (lf 12953526441) (lf 123709622509721) (lf 3309861)) (node (lf 417827) (lf 35738289143840) (lf 106993846205060452603936802) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 876623) (lf 16040714415)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 5704933395) (lf 8188182622)) (node (lf 12684796045) (lf 4228341787) (lf 6376104027) (lf 3326257)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 61029808365639) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 16912613392) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 125908377247941) (lf 1908967)) (node (node (lf 1207006484530044932) (lf 126455917625396) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12685025453) (lf 14027432133) (lf 811091)) (node (node (lf 117110136283283) (lf 16643981419) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 118761551708356) (lf 3293443)) (node (lf 1318945) (lf 16980091067) (lf 6376054863) (lf 3260741))) (node (node (node (lf 11074084997) (lf 16912678936) (lf 11074084997) (lf 11074084997)) (lf 26391030824968) (lf 118211393151111) (lf 893035)) (node (node (lf 13892706439) (lf 14227767363) (lf 13892706439) (lf 13892706439)) (lf 7449600047) (lf 14027448463) (lf 16712130775)) (node (lf 1253401) (lf 12819308711) (lf 9076798002144061571270) (lf 3162391)) (node (lf 10805780625) (lf 12953575611) (lf 53332622835744) (lf 3244369))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (lf 8560118005452542083208) (lf 15638143113) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 2064451) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 1712333) (lf 16846119099)) (node (lf 972878685320454280) (lf 16711622825) (lf 15101272277) (lf 3227943)) (node (lf 1466531) (lf 106115691421857) (lf 59380406698052) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 1695949) (lf 17248936169)) (node (node (lf 1220629) (lf 16913186902) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 14430150867) (lf 17249050873)) (node (lf 103364831690892) (lf 12685107379) (lf 8255168603) (lf 3277107)) (node (lf 125905692598437) (lf 811075) (lf 60480052543558) (lf 83572547584016))))) (node (node (node (node (node (lf 286725) (lf 105562780467216) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 1613893) (lf 128108608413863)) (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430754) (lf 1794243) (lf 17248886993)) (node (node (lf 46730922074117) (lf 136354475212896) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 14698569875) (lf 141304224555201)) (node (lf 14966595727) (lf 9224227824150620029082) (lf 53332555817045) (lf 3277117))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 56630687948871) (lf 16712016101)) (node (node (lf 13758505101) (lf 12885450816) (lf 13758505101) (lf 13758505101)) (lf 15906218149) (lf 1062963875027648652) (lf 2023651)) (node (lf 117108257235077) (lf 29140413874196) (lf 1761367) (lf 3211529)) (node (lf 1297089473536073744) (lf 139101174472877) (lf 15101321431) (lf 3227975))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 15637995717) (lf 1958123)) (node (node (lf 1771031555610981269512) (lf 15033983072) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11745419407) (lf 8781650092566125265038) (lf 2039929)) (node (lf 17593863946260) (lf 135252279705766) (lf 1108007568553951430) (lf 3195163)) (node (lf 15101075617) (lf 1564847) (lf 1013431976446263456) (lf 3178845))) (node (node (node (lf 1122313) (lf 876579) (lf 1122313) (lf 1122313)) (lf 483373) (lf 1044953874766020744) (lf 1957999)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 1843409) (lf 140754468946108)) (node (lf 1269907) (lf 106115288604825) (lf 136903762026649) (lf 3195179)) (node (lf 29139809902597) (lf 106115557171377) (lf 130307497435301) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 117657408552976) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 9076843046387410583718)) (node (node (lf 10268778629) (lf 105565196386356) (lf 10268778629) (lf 10268778629)) (lf 7315267629) (lf 5436448837) (lf 1071986469257216176)) (node (node (lf 10182981044251920580612) (lf 15772450916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1482931) (lf 51132995624981) (lf 1157563659344150720)) (node (lf 14966841487) (lf 1423172670715281452) (lf 1826911) (lf 3211583))) (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (lf 26940786663461) (lf 14430101703) (lf 136904835899561)) (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 7449747535) (lf 2056403)) (node (lf 14295670933) (lf 103915996881045) (lf 52232641372183) (lf 3178765)) (node (lf 1843361) (lf 16980091061) (lf 1008928926708973774) (lf 3195211))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 101716705222821) (lf 14564253833) (lf 1639370194860933196)) (node (node (lf 2951695242168969035784) (lf 15436636262) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452239) (lf 1513254010252525584) (lf 1121531562716496056)) (node (lf 101715631349909) (lf 12416622761) (lf 119311441764505) (lf 3178789)) (node (lf 1335331) (lf 35738356162593) (lf 1153045214162190496) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 16644333688) (lf 13745036271621) (lf 13745036271621)) (lf 876591) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 3422740499) (lf 16913170516) (lf 3422740499) (lf 3422740499)) (lf 11879702673) (lf 1728595) (lf 8255299647)) (node (lf 12550627475) (lf 4228358203) (lf 16711884953) (lf 3326251)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 1062975421309026468) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 15369674949) (lf 15638257893)) (node (node (lf 11342585993) (lf 117659824472116) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 7315497029) (lf 1007715)) (node (node (lf 117108257235091) (lf 15772467302) (lf 117108257235091) (lf 117108257235091)) (lf 1466515) (lf 46734747664404) (lf 3227907)) (node (lf 999903581619568782) (lf 139101174472891) (lf 6510338135) (lf 3178821))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 26391030841380) (lf 14430036103) (lf 1908905)) (node (node (lf 11745239183) (lf 15772155968) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 14027448519) (lf 1728691)) (node (lf 47830433718279) (lf 846776247694688404) (lf 51682885550102) (lf 3227925)) (node (lf 12953329809) (lf 4362592303) (lf 53332689952801) (lf 3342667))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 15638143173) (lf 15906676909)) (node (node (lf 114908697043081) (lf 1925315) (lf 114908697043081) (lf 114908697043081)) (lf 26941189333009) (lf 15101206735) (lf 1007675)) (node (lf 972865490711117960) (lf 12953526425) (lf 16711885015) (lf 3326245)) (node (lf 811043) (lf 292768064666468384) (lf 15504023779) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 105564391079976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433773) (lf 745539) (lf 131407143362735)) (node (node (lf 14161191059) (lf 14362173526) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 6107619411) (lf 8188182590)) (node (lf 846764701211852940) (lf 3959840795) (lf 6241869907) (lf 3162419)) (node (lf 88255274414894044026257412) (lf 565315) (lf 61029808365607) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 125907840311429) (lf 15638257833)) (node (node (lf 9731940485) (lf 12080472116) (lf 9731940485) (lf 9731940485)) (lf 11879686285) (lf 15906513101) (lf 811059)) (node (node (lf 10268876933) (lf 16644923512) (lf 10268876933) (lf 10268876933)) (lf 29140480991253) (lf 118761551708308) (lf 3318163)) (node (lf 35736342700049) (lf 106115557138605) (lf 12913153249393756520526) (lf 3293509))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 127007486173319) (lf 909419)) (node (node (lf 13892968591) (lf 14228676692) (lf 13892968591) (lf 13892968591)) (lf 11879702695) (lf 14966972615) (lf 2040055)) (node (lf 18143619768341) (lf 16577454247) (lf 999917878962176198) (lf 3211543)) (node (lf 12953329817) (lf 12953575599) (lf 53332488618016) (lf 3260753))) (node (node (node (lf 13355786375) (lf 15301640227) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 1044953874766020804) (lf 139104127590605)) (node (node (lf 7674638247921714299016) (lf 2064579) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 14027432081) (lf 141304224768237)) (node (lf 7969822190145161560200) (lf 16711622809) (lf 136904298930389) (lf 3260711)) (node (lf 1859747) (lf 106115691389105) (lf 59380406698020) (lf 3178861))) (node (node (node (lf 9731907719) (lf 117659019165736) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 1679555) (lf 17248936145)) (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 14698586323) (lf 141304224751841)) (node (lf 103364428988556) (lf 12819325083) (lf 4501428942933745877018) (lf 3309875)) (node (lf 99517145063557) (lf 1614019) (lf 60480052543526) (lf 9663963152))))) (node (node (node (node (node (lf 548869) (lf 9664225296) (lf 548869) (lf 548869)) (lf 125906229436549) (lf 55531042086981) (lf 127008828350631)) (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 1925339) (lf 17248886961)) (node (node (lf 46732801155093) (lf 16913268832) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 8043744303020015894674) (lf 17249018081)) (node (lf 14966841505) (lf 1548349) (lf 53332555767885) (lf 3309885))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 15503515783) (lf 56630687883271) (lf 1908965)) (node (node (lf 11610988677) (lf 13087801408) (lf 11610988677) (lf 11610988677)) (lf 12684992653) (lf 1695823) (lf 2023635)) (node (lf 117110136316053) (lf 32988905898004) (lf 52232641470535) (lf 3227913)) (node (lf 1319065) (lf 16980123837) (lf 15101321423) (lf 3293511))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 14564335815) (lf 1925347)) (node (node (lf 2951623176328392572936) (lf 15301640259) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452263) (lf 1712209) (lf 1153058410315186392)) (node (lf 13745371906056) (lf 135252682408102) (lf 123709622509781) (lf 3244315)) (node (lf 123705863905425) (lf 1581121) (lf 1153045214564909216) (lf 3195229))) (node (node (node (lf 13745036271623) (lf 1925155) (lf 13745036271623) (lf 13745036271623)) (lf 876589) (lf 1044953874766004360) (lf 7449927759)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 15101206673) (lf 139105000063164)) (node (lf 1532059) (lf 136901614182553) (lf 16711950553) (lf 3244331)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 1062977070778040516) (lf 3342701)))) (node (node (node (node (lf 286739) (lf 123154966773776) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 14295867589) (lf 9076870068535266164902)) (node (node (lf 11342520453) (lf 12080144436) (lf 11342520453) (lf 11342520453)) (lf 4094009381) (lf 6241787981) (lf 1153052362329948336)) (node (node (lf 10182981059645083369476) (lf 136354743648356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12550840499) (lf 51132995510293) (lf 3162371)) (node (lf 104464343318670) (lf 1423171021246464044) (lf 53332690034775) (lf 3277119))) (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 15503843527) (lf 15638241449)) (node (node (lf 1216014783430647814) (lf 125357211287616) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1433647) (lf 6375989319) (lf 2056371)) (node (lf 117110136283269) (lf 846777897163571364) (lf 51682885648454) (lf 3326223)) (node (lf 10805780625) (lf 16980091053) (lf 1843297) (lf 3244363))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 15637995657) (lf 1639370194860736556)) (node (node (lf 79724190736521) (lf 876611) (lf 79724190736521) (lf 79724190736521)) (lf 8781505959783715618958) (lf 15101206735) (lf 1153058409375531192)) (node (lf 101715094446217) (lf 12416622745) (lf 15101272279) (lf 3227941)) (node (lf 303139) (lf 35738221944865) (lf 1859683) (lf 3342685))) (node (node (node (lf 22541129293829) (lf 2064419) (lf 22541129293829) (lf 22541129293829)) (lf 483363) (lf 876621) (lf 16040911055)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 5839167571) (lf 8255168575)) (node (lf 10403094669) (lf 4094124083) (lf 9150593986187843240088) (lf 3178801)) (node (lf 55528894275589) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 10846892702916925472774) (lf 14295801989) (lf 128108608659625)) (node (node (lf 11342651529) (lf 123157382692916) (lf 11342651529) (lf 11342651529)) (lf 3984766962290204639244) (lf 7315628109) (lf 1007699)) (node (node (lf 12147925139) (lf 136354877866086) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 50583239688212) (lf 3252619)) (node (lf 122058542678158) (lf 12685107381) (lf 6510338127) (lf 3195205))) (node (node (node (lf 9463472261) (lf 15771828248) (lf 9463472261) (lf 9463472261)) (lf 22542538801160) (lf 15503777927) (lf 16712016041)) (node (node (lf 13892722831) (lf 136352327729216) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 14966989007) (lf 1126035161941164210)) (node (lf 1252013892092182534) (lf 846777897163456660) (lf 119311441748167) (lf 3277077)) (node (lf 15100813457) (lf 1432179870104240174) (lf 53332622934096) (lf 3178833))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 14564237449) (lf 16980484301)) (node (node (lf 97317584773257) (lf 16643981379) (lf 97317584773257) (lf 97317584773257)) (lf 35737416622097) (lf 14027448465) (lf 16980599003)) (node (lf 972878685320454292) (lf 16711688377) (lf 14564384921) (lf 3162407)) (node (lf 1351843) (lf 35738289045536) (lf 1876069) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 11274838056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417379) (lf 876635) (lf 1076488969238724782)) (node (node (lf 14161240211) (lf 15772336214) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 5839151123) (lf 8188051518)) (node (lf 87971266199692) (lf 4501284810151336230938) (lf 8255152219) (lf 3195187)) (node (lf 99517413531813) (lf 581699) (lf 56631493189671) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 11342766215) (lf 125908377182341) (lf 16712016103)) (node (node (lf 95117487743109) (lf 15772057652) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 15906480325) (lf 679987)) (node (node (lf 12147957909) (lf 2064491) (lf 12147957909) (lf 12147957909)) (lf 33538661720085) (lf 972894631594852500) (lf 3326211)) (node (lf 53328528744465) (lf 12953559221) (lf 123710025195735) (lf 3342661))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (lf 101716168335525) (lf 127008023044231) (lf 876643)) (node (node (lf 927837190414786694) (lf 14362001475) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 16040714439) (lf 16577781975)) (node (lf 13745439023113) (lf 104465954128038) (lf 1108007568621101266) (lf 3277079)) (node (lf 15100813465) (lf 1581247) (lf 123710025113761) (lf 3293521))) (node (node (node (lf 11208351879) (lf 15302156388) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 972891882010476680) (lf 139104127590573)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 15101206733) (lf 139105067180221)) (node (lf 155035032051730) (lf 106115288703145) (lf 123709622493337) (lf 3309863)) (node (lf 1351717) (lf 141300197744825) (lf 55531914428452) (lf 3195245))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 1925325) (lf 17248936113)) (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 11879653521) (lf 14295916691) (lf 141304224751809)) (node (lf 103364831641740) (lf 16845889723) (lf 14967070875) (lf 3178813)) (node (lf 125906229469349) (lf 1630403) (lf 56631426072614) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249621285930a5d 0xcfe19f86a9068d 0x4a410183a9066d 0x249e1868342868f) (w 0x5d2494c4ef0a61 0x1bda495c2a10546 0x1284056492d8d2e 0x24c60838322925f)) (q (w 0x24ce1cf83610661 0x926124824507cd 0x24d635486b30c15 0x24de2d385a10911) (w 0x8a49cc69f0a61 0x146c28e80450232 0x24f6356851c9277 0x5d249fc4ef0a25))) (q (q (w 0x150a4a0c165022e 0x10b429ec53d0d4e 0x1fbc3ae45438b46 0x228c32888988ebb) (w 0x23b432888e29287 0x1bfc37e88ac928b 0x252635186e0928f 0x252e48381b91171)) (q (w 0x21d24a6c1b302b5 0xa124a7c36306c2 0x56a1ddc3bb0782 0x17442fd49518362) (w 0x22842b0889292a7 0x15b42b188ea92ab 0x20e42b0882a92af 0x15a4482495792ae)))) (q (q (q (w 0x159c41749598ada 0x224a4acc9591072 0x6e445b495b8ac6 0x1fe43d6495d920a) (w 0x1f8e3f787e292bf 0x25862b4856311c1 0x22ba4b1c43500c5 0x179a4b2c8750c5e)) (q (w 0x158c45449678ca2 0xd541ac887492d3 0x20841a9882492d7 0x10cc306496d92d6) (w 0x25c6361834292df 0x14fa4b9c4330a81 0x1a5c37949758b4a 0x20841af882492ef))) (q (q (w 0x103c28d4979929e 0x25f6277851492f7 0xa124bfc5691159 0x75c0fb81ff121a) (w 0x260e21a853c9303 0x1d124c2c6d90709 0x1cf409b47458ff2 0x26260d3818e930f)) (q (w 0xcc2367c6310d9d 0x47c0a9498b8d52 0x263e0d38152931b 0xbbc1424991823e) (w 0x265620785229327 0x6424cbc1bd02a5 0x13942e64999834e 0x267632886e89337))))) (q (q (q (q (w 0x21ca38ec71d0e81 0x1d064a7888d06ca 0x11e43b587d50f65 0x87c1a2494f84e6) (w 0x26861888330933f 0x18dc36649a38236 0x269e21a8022934b 0x16ea4d4c3b10685)) (q (w 0x1b924d5c82d0b2a 0x1c843b649ad8742 0x87c19f476d84e6 0xd0a4d8c3bf135f) (w 0x1a742ef49b3862a 0x26de1d686e4936b 0xa124dcc4230a5d 0x69c0aa49bb8db2))) (q (q (w 0x47c0908892937b 0xd3c1ac8872937f 0x118c24d84649383 0x1d0e39087429387) (w 0xa6414249c5826e 0x21b446c8022938f 0x27261ac888491b3 0x23e24e5c6570dd1)) (q (w 0x15024e6c5570ada 0xc5401149cf886a 0x274e360860e93a3 0xcfa4eac3ad0661) (w 0xc344ea49d78436 0x22324ecc12d13ab 0x269a4edc8970392 0x1ad42a049a787fe)))) (q (q (q (w 0x75c0ec825a93bb 0x278632586e893bf 0x278e17e870307e1 0x1bda4f2c5a50a79) (w 0x1ad41a249e78da6 0x1a6437b49e98d4e 0x277e31a89de93d7 0x9ca4f6c69f0a29)) (q (w 0x12fc33b476b8ed6 0x27c624f868893df 0x1b0421b89d10689 0x5ac2c149d18442) (w 0xbcc12f416b8a0a 0x1964179869293e7 0x27de496853093eb 0x76c4fcc6c30689))) (q (q (w 0xe9c1f849fb83b2 0x79c19349fd837a 0x2806095852293ff 0x13fc2448023081e) (w 0x55249dc93b09fa 0xd444114a038126 0x79c1904a0586ba 0x282608e815c940f)) (q (w 0x12f4505c57f0b59 0x17aa506c197031e 0x1b6c35b4a0f882a 0x284e2ca852e9423) (w 0x24ea50ac69f0645 0x7641ff842f0ac2 0x257c3f5493b80c2 0xed450bc66d08f2)))))) (q (q (q (q (q (w 0x286e0ef82349433 0x1c5250ec1a9032d 0x4c3b38a1f8fea 0x288e1d582849443) (w 0x288a512c1e70469 0x289e1988a238732 0x11e40098a1f0f5d 0x28a624985b6943f)) (q (w 0xcca515c7f50f5d 0x5a42c14a2d861a 0x28c632e85e6945f 0xa12519c0a501b5) (w 0x177a1cdc39b075e 0x1c8438f4a3583ce 0x1c8618880f88e3f 0x11e439687f70f55))) (q (q (w 0x1a6c2ed409b8136 0xa84142472d8a22 0x249c19983310786 0xc4c35b4a37861a) (w 0x144420285e69473 0x28f62778a129477 0x27524d0c1171341 0x1b4437b4a3f822e)) (q (w 0x290e18982849483 0x1ada522c12913a9 0x19841424a478dae 0x1b9436b86d90912) (w 0x284a524c39b0dd2 0x29362778a4b8846 0x1782527c1df0649 0xa7c3444a5183ce)))) (q (q (q (w 0x198e34486630d22 0xfc41f783a30775 0xfaa52ac1ab14a7 0x295e14283bb0726) (w 0x4a52cc6b90d91 0x144a38ac7170e2a 0xfb238bc3250d3e 0x64a52dc2c3057a)) (q (w 0x1cc0a44a5d82ce 0x29862808a1094bf 0xd0a531c76d0fe5 0x29960ec82251486) (w 0x1ada533c30d065d 0xa14532831306fe 0x1bd2534c22503b2 0x28841394a6b8762))) (q (q (w 0x29b61028a669443 0x11e23b3c76704e5 0xe4414247af8f5e 0xea41cb82848723) (w 0x26dc3578334872f 0x29c64f6832494df 0xcc2539c1a901c5 0x41c1924a758542)) (q (w 0x29e605182ac94ef 0xcd253dc09d02fd 0xd445334a7d860a 0x2a061a8892694ff) (w 0x1452541c65f0bd1 0x1c3c0094a85880a 0xefc1f3470f8e22 0x10cc52688fa8e23))))) (q (q (q (q (w 0x2a1e2ca86f6949b 0x2a260e781d314ed 0x1fe4545c78d076d 0x512546c4790f5a) (w 0x1bec5264a8f8272 0x190c32486e09523 0x7641ff82251492 0x29365268a91085e)) (q (w 0x298a548c3571155 0x1bdc15d866d0766 0x23a45244a638de6 0x1b1c1ff842f0ac2) (w 0x293430286b903b2 0x15843634605844a 0x2a4e26385ba9493 0x1d32302c6fb0c09))) (q (q (w 0xc345134a958fee 0x15843664a2783b2 0x2a661cf8330952f 0x40c0a54a9b81f6) (w 0x181452688ec953b 0x29360f382368c0b 0x181254fc16502f1 0x28c06f493b9276)) (q (w 0x2a8e17c80de9543 0x21f2552c41f0a45 0xc5435b4aa78b2a 0x59407c4aa989fe) (w 0x13fc18a81191557 0x280620b8a00955b 0x24ec3248aa90046 0x18430383ff03b2)))) (q (q (q (w 0x181630286b90ac2 0x1b32303c19b0b75 0x29c142493b8ada 0x15962b286cc9553) (w 0x63a557c16902f1 0x15b43634ab182ca 0x2ad607981909567 0x159255bc4fb0a7d)) (q (w 0xd74366456586ba 0xe0c1c086b69573 0x11e44af87d08703 0x1f4616280be8707) (w 0xf624afc09702b9 0xe741c84abb85be 0xe4c1d182848723 0xe76039880e8727))) (q (q (w 0x17121d1c3510d91 0x10142914abd8b4a 0x2b060468466957f 0xc94561c69d0bb9) (w 0x2b1e2a586cc958b 0x1b8c3578299065d 0x2d40704ac9853e 0x7d454a87629597)) (q (w 0x167c29d4a9584e6 0x140c2a04acd8a02 0x24841c84acf8d86 0x17442fe4ad18742) (w 0x1e5e3fc879695a7 0x8341974ad58f72 0xd1213cc279061e 0xa8c0bf4ad780c2))))))) (q (q (q (q (q (q (w 0x199c334894e95b3 0x2b762ea860a95b7 0x8a256fc61f0d99 0xd141a18ad70586) (w 0xbac52b4ae18a82 0x173252bca5305ee 0x227c49b4ae389b2 0xbdc1dd49379122)) (q (w 0x172a572c3eb07e2 0x27ec5704ae78b4a 0x13542d185ca95c3 0x28260468a0895d3) (w 0xeea575c2110689 0x2bb61f583f105ea 0xd02167c0b5059d 0x10142524aef844a))) (q (q (w 0x2bce1dc828495e3 0x2ada57ac1670709 0x10142ef4ab78a8e 0x2be632886e295ef) (w 0x18324e3c2bf138d 0xc3c4e34afb80ba 0x2bf61f88331066e 0x183238fc71f0025)) (q (w 0x2bfe2ea86130d7e 0xd12580c2eb0721 0x89c1a24b0380b6 0xfbc1de8390960b) (w 0x2d40cb4b0787e2 0x2c2e05880e09613 0xd12586c2070665 0x2c3e18689270586)))) (q (q (q (w 0x2c4635186d9050a 0xcca589c6c1124d 0xec419f4a7594ea 0xcfa58bc211162b) (w 0xfc0bf4b19857a 0x2c762e885fe9637 0x28da58fc6d10dcd 0x2dc2624a37961e)) (q (w 0x139430d84649643 0x16c02f80d89647 0x194c20885e6964b 0xe941ca8284964f) (w 0x2cae2ea86089653 0x2c661de8b1907dd 0x1b3a596c3bf067d 0x10dc5914b2f8ace))) (q (q (w 0x2cc646684889647 0x103423c8a2b0f31 0x2c1c5808ae49457 0x1b8435585ec9603) (w 0x1abc32186e2960f 0xe841f5833115fa 0xfc151820c95fb 0x24be020892e9667)) (q (w 0x2cca3e8c05f0fa1 0x191433b4b3383ae 0x11061ff84408cef 0x1082283c4010a0d) (w 0x153c2a1442187fa 0x8a60ec82288a87 0x822106c1d70419 0x75c107420983ae))))) (q (q (q (q (w 0x82e0eb820a841f 0x2a024f7c64513dd 0x1af41d14a818d7a 0x2b1e35d8ac68747) (w 0x2cba4e3c1d7138d 0x47c4994b2f8e0e 0x193631d864c9267 0x85a327c63b0c9d)) (q (w 0x74410c421783a2 0xc2e0e9830a8433 0x103227cc3f909f1 0xfdc214440d87ea) (w 0x10ae1fb842a8853 0x102a0f8c1cf03e1 0x18f4336440b87ea 0x174e31f85d28cdb))) (q (q (w 0x7d20f9c1cf03e5 0xeac56441f5839e 0x29963608a649593 0x274213cc28104f1) (w 0x18f456d428187fe 0x29a63608a6893a3 0x4a38dc71b0025 0x1c6400947138e26)) (q (w 0x1c663b182728027 0x9ca3b1c76504e5 0x1de418542738ed2 0x1da63bd830a8ecb) (w 0xc2a3bbc7770615 0x1dd418547798efa 0x1dd63d584788617 0x11e23bdc7ad08f1)))) (q (q (q (w 0x1ecc23c477d8f62 0x11e63da84788f57 0x174a27cc7c309f1 0x1f642e947ad8fb6) (w 0x1e2e3fb878a8ba7 0x1d5a39dc7f70e75 0x1fdc3d047578fee 0x1ec63fb87e88f43)) (q (w 0xc2a38cc7f70e31 0x1fdc3ba430b8fee 0x13e63fb84f88eeb 0x1cca2e9c7f70ba5) (w 0x1fe43c047338ff2 0x1ece3fc87c68f03 0x1c4a3dac7f90fbd 0x1fe43b147138ff2))) (q (q (w 0x1dde3fc87768ec7 0x1c9a3bdc7f90ef5 0x1fd439a47278fea 0x1d3e3fa874e8e6b) (w 0x1e623adc7f50eb5 0x1fd43d247998fea 0x1d963fa87648f4b 0x1e6a3a8c7ef0ea1)) (q (w 0x1fbc3de479b8fde 0x4e3f780128f7b 0x1df2139c7ef04e5 0x1f54394477d8fde) (w 0x1e763ea879c8e53 0x1efa3d3c7d50f4d 0x1f543e647bf8faa 0x1c6e3ea871a8f87)))))) (q (q (q (q (q (w 0x1e423d5c7d50f55 0x1e4c39747918f26 0x1d563c987548e5f 0x1d823a4c7930e91) (w 0x1e4c39547618f26 0x1ce63c987388e57 0x1d2a3c4c7930f11 0x1e4c3b9474b8f26)) (q (w 0x1e4e46a80228ee7 0x8a240c4810045 0xff401144018802 0x1f1e425802287fb) (w 0x8a3e6c8d30045 0xffc01143f387e6 0x100e201802287ff 0x8a23ec47d0045))) (q (q (w 0x21e40114485890a 0x1f6646480228fab 0x8a3edc8bd0045 0x237401147df914e) (w 0x1fbe46080228fd3 0x8a3fac8cd0045 0x231401147f79052 0x20a644880228ff3)) (q (w 0x1222011c8090045 0x213c24440218042 0x6600c84889013 0x202200ec01d0911) (w 0x21ac3c9448990d6 0x1f1e0e687c68f27 0xfca3e6c8690f99 0x77420143f3909a)))) (q (q (q (w 0x20261a989b08807 0x174a3d6c1d50f59 0x20fc3ea45d383aa 0x1f6642f87d88fab) (w 0x1f7a3edc8530fb5 0x21c43f447df908e 0x1fbe42b87ee8fd3 0x1fda3fac8630fe9)) (q (w 0x216c3fc47f7903e 0x20a642188288ff3 0xcfa011c7ff0045 0x1b0c57047ff94ca) (w 0x213e34e83249097 0xc8243cc1e71589 0x1002448c1e7136a 0x147429184ff082e))) (q (q (w 0xc241838a20914f 0x29d401d820c917b 0x8446c48c18666 0x231648e8019003a) (w 0x189c272841908cd 0x233656183209193 0x884469c6c10c19 0x139431a846491ab)) (q (w 0xa3424a894e91bb 0x24762ee85df0c76 0x170a4d8c1fd0665 0x88430549b589aa) (w 0x2b0e039823a94cb 0xba4562c3bd07dd 0x148256dcaed1652 0x2c941a24ae1880a))))) (q (q (q (q (w 0x199437a4aed8d86 0x2cde2a4851e966b 0xc3c59cc043065d 0x2b2415f828504f2) (w 0x9e657e83f107d6 0xcdc57ecb3302fd 0x13cc2788a1e9677 0x2cfe0ef85de967b)) (q (w 0x26ea5a0c9ed0645 0x26ee37486e5053e 0x288610982151441 0x83213cc3a104f1) (w 0xcbc1988043054a 0x2d0e37486e50d5e 0x77c5a2c2110469 0xbd41748284968f))) (q (q (w 0x2d26051828485eb 0x2d2e058807d01b1 0x1f6a4f3c59113cd 0x1abc3734b4d822e) (w 0x2d463568540969f 0xbd436c830f15e9 0x1dfc1c74b5387da 0x73c11a4b558e32)) (q (w 0x14045174b5783a2 0x3e25acc6d70b52 0x5945adc3110a06 0x4c39f4b5d822e) (w 0xd2c1f34b5f8272 0xd2c1df834296c3 0x14525b1c6c3061a 0x66c3884b6581f6)))) (q (q (q (w 0x2d9e2c285108e23 0x2da62c285910b71 0x299a575caeb0469 0x77c19a4b6b8696) (w 0xc345b7c0fb16db 0x231c28a85df16e3 0x2dce1fc83f507f6 0x1cda5bac6d90dc9)) (q (w 0x152428e4b778026 0x2dee27d812d16f3 0x102a5bec2990419 0x2dfe2ed85dd03d2) (w 0xd2c53381df15d5 0x1dd43e2858a95d7 0x1b0c1868aea9703 0x2e0e0d4880495d7))) (q (q (w 0x14725c2c29516a9 0x16a44624b87825a 0x843ef4b898b56 0x38a5c5c019003a) (w 0x2c2a5c6c09d0112 0x1b541db4b0b80fa 0x28c06c4b8f8f22 0xd2c1a14b918162)) (q (w 0x2d861df8b609727 0x2172388c34b0e21 0x2e560e781d50bba 0x2e5e27d85490a7d) (w 0x102a5ccc0fb0a39 0x2e6e11d85e100e2 0x23625cec5ab0a79 0x1bd25cfcb8d1616)))))))) (q (q (q (q (q (q (q (w 0x14425d0c2b3056a 0x1be25d1c3f907ea 0x1f7a5d2c2b3056a 0x13a45c68b5d1616) (w 0xb445d3cb63100a 0x2ea60cf81a10336 0x1c3a59ac6d11669 0x52411b81d100aa)) (q (w 0x1cc08280ff0bb2 0x13c426685130a22 0x1f743f287750f7e 0x16e424884ab0c9e) (w 0x176631d8ba30b7a 0x13a45c68b0b0fd1 0x2ea42ec4bab96ba 0x10b459045d9851a))) (q (q (w 0x195c32c83bb0912 0x13a4381868f0c86 0x6840cd8ba69753 0x9b41704ba7833e) (w 0x2da43ba4bad84ce 0x1edc3e08773175a 0x1bd25d6c3c7099a 0x27525d7c6410c7a)) (q (w 0x52c07d8bb18696 0x12ac2038bad00e6 0x2ece07d814a975b 0xc340ef8231066a) (w 0x9c4136863f123a 0x2db25dac7b90ef6 0x1c7c02a8237061a 0x22cc07d80ff08f2)))) (q (q (q (w 0x1cc16f814b0292 0xcd25b6cbb5099a 0x15411b4bb5861a 0x5225dbc06b0292) (w 0x1f0426680730272 0x2edc009871f0e7e 0x3ec07f8bb503be 0x2eb45b684f10a26)) (q (w 0x101c5ca8ba3075a 0x12ac2ec872d0812 0xb445d385bd0b72 0x67c5d5881a96db) (w 0x2da43bd4ba78336 0x22e416f84cd0f72 0x16f42dc84ab16c6 0x101c5b6891f174e))) (q (q (w 0x2e8c16885d90e5a 0x193c3da87708bb3 0xa342488b6d85c2 0x1dd43ee864e9757) (w 0x18ec1468491175b 0x2eb631d8bac9773 0x202c1d88b351751 0x1c0c5bd83ed0dc6)) (q (w 0x67c0cd83a116b2 0xfb442983ba966b 0xe84381865916f6 0x2cd60cd8b350c86) (w 0x6845d4cb7b1151 0xeec0c68aa09777 0xfb4405885311d2 0x131c1d0870316f6))))) (q (q (q (q (w 0x2eec59a858d0b6e 0x2a865d3819f0336 0x1bca59ac28d1759 0x2e9e34a85d10cda) (w 0xb841328289123a 0x2ef63bd87710fd6 0x2efe17087190edd 0x2a825e0c0330bc1)) (q (w 0x1eda550c5d905a2 0x2dfa3dbc4cd0eea 0x1ee43cb877b07f6 0xa343274bc3899a) (w 0x102c38f879e978b 0xcc25e3c3f50066 0x2dfa5e4c30d0696 0x1ed45e28bc30c7e))) (q (q (w 0x2f0e26687b90f2e 0x894167c3c5059d 0x23a447282850ce2 0x1b0c5cb880b10a6) (w 0x2ed41d583991797 0x77c118814b01f6 0x12442ed85e10ba2 0x2f361688bc3091a)) (q (w 0x22a45e7c6c3172d 0x16342c88bcd05be 0xcc0a54bcd8956 0x17645b18bcc97a3) (w 0x2f3655085b90b7a 0x11e253ec1df14f9 0x177409c863f0e86 0x18fc2ee4bd3976e)))) (q (q (q (w 0x2f5e3b2876697ab 0xb1c5114bd986e2 0x1bd25edc1d90c8a 0x16345e74bdd8cda) (w 0x2a842dc8bcd11da 0xdbc35045d98bb2 0x7440e782369543 0x2f3e3df84cc979b)) (q (w 0x43a56acad50999 0x15c2ff4b7796ee 0xad41588ad297bf 0x1c4082814a97c3) (w 0x2f962e885dc97c7 0x144c28b84071679 0x2b4419b4b3d9746 0x17ea5f3c34b13f6))) (q (q (w 0x2fae2578be98966 0x8325e8c07117a1 0x1545ef4bed8086 0x7a401985de97bf) (w 0x2fc6246840a97df 0x2fce1348bab1729 0x2f025fac5d10bb5 0x288c19a4bc183d2)) (q (w 0x2f9c45c8847116a 0xe845334be7861a 0x247c4598bf78696 0x52c07d8be697f3) (w 0x11c423684cc97cf 0x1dec2c3810e88db 0x39c17087710e66 0x2f9c0a4814b055e)))))) (q (q (q (q (q (w 0xa2411881e917f2 0x2eb2399c31703be 0x17741328bfb892e 0x125c2f04bfd923a) (w 0x3fc2c54bff8926 0x1ebc3be87150f96 0x9941db86f49803 0x1fc45d082e10cda)) (q (w 0x1eac34a878f0ee6 0x177431f877d08f2 0x1ccc5ff8b3517ca 0x1cce2cb85730b66) (w 0x1dce46d87031149 0x14406384990135 0x77c0f48bf916be 0x2cd45e9409b81ce))) (q (q (w 0x2f34073809b17fe 0x1cc16d81490296 0x16c42b985970e66 0x3ac27c409b8b66) (w 0x2c92063c50d0aea 0x4a43ef82231692 0x20141d68b5d176a 0xd2c0ec88b9116a)) (q (w 0x1bdc1d889270692 0x2fe45df836b0daa 0xb440ef81cf0512 0x3ae5d2830d0d86) (w 0xd2227cc28d16d9 0x1cce186850d8d86 0x1dc41b980f10e25 0x58a1b9c2e1177e)))) (q (q (q (w 0x1c4c20580f10b0a 0xedc3c687450f2e 0x5045ca837304ca 0x8dc038806b0286) (w 0x1bdc1d887330422 0x1a7434a869b0c7e 0x2ffc27c85dd0bc2 0x2e940cd819f01d6)) (q (w 0x1a842e8866c81d7 0x1bdc3798bd9095a 0x1b5407387b1018e 0x2efc0a4814b0ede) (w 0xa241188bf905c2 0x31e5d2831703be 0x1fac2c2879717e1 0x1bcc256866d177a))) (q (q (w 0x178434a863f17a2 0x2fcc0638be50bba 0x16ec2478ba51756 0x3c627d8b78818f) (w 0x22e40b1c3ad1769 0x2f9c587834b05c3 0x1cc0a580fb0d86 0x1bdc34a8bfc86e7)) (q (w 0x8441a483b113ce 0x2f341b981df046e 0x16ec06380730992 0xc3404d8ba501d6) (w 0x1dcc04dc5d90d86 0x2dfc28785da818f 0xdce32c83ba81d7 0x4e227cc6af0dc9))))) (q (q (q (q (w 0x2782399c7dd0e76 0x236c45285db0742 0x31c04d83f507f6 0x31e24b8b348137) (w 0x1d16168850f1795 0x9cc2c38737021d 0x1d142ed863f129e 0xf4c37883b315a6)) (q (w 0x2ed41c383ab0732 0x5240a580fb01ce 0x77c118822d03d2 0xb4c16f81a1062e) (w 0x165c2b9858d05b2 0xecc3f58bdc8733 0x1a5431f894f0ef6 0x1d165ff85dd17ca))) (q (q (w 0x165c0638b950732 0xb6416985d90ae6 0x1db43f343998136 0x1bca3b7c63b178a) (w 0x43a3b8c6410c7a 0x1a54379410f8b0a 0x43c4a784ad01d6 0x9cc3b687370f3e)) (q (w 0xe1c1e983b30ede 0x52c07d80e7176a 0x73c11881e90292 0xb64169831703be) (w 0x1dc40d085bb091e 0x31c1d989e6821f 0x1a5453142738ede 0x1dc413985dd17ca)))) (q (q (q (w 0x1a543b785dc84e7 0x12b437c86f30766 0x2a3a139c48f04e6 0x1cec3ce840b0a1e) (w 0x177c5e287dd0fca 0x1400781d5172a 0x123c0878bb704e6 0x6842ec83990b76)) (q (w 0xe6604d82d905a6 0x1bd433685d101d5 0x1fac3cc83b30daa 0x3ae3bd87af129e) (w 0x3ac2c380f111d9 0x1d14118814b01f6 0x6842b98597018e 0x21bc48f82d905a6))) (q (q (w 0xecc36a86f68e6f 0x16ec08782728f2f 0xe644378737021f 0xb6416981a10bb2) (w 0x1ccc0a442738136 0x177c2ed8231178a 0x441fa83fb08d6 0x26c0d08273001a)) (q (w 0x9ce2878bc68137 0xd2c1ccc39f066d 0x1cce24b85da8bb3 0x2f7a39bc4330c11) (w 0x13a423047b18ba2 0x16ec25686f2951f 0x18ec5ea4b498b2e 0x2de65bd88ba96db))))))) (q (q (q (q (q (q (w 0x2dda5bfc30d1725 0x11c1fe4b9381ce 0x1ba432c820c977b 0x2fdc5d887030086) (w 0x38405887d89797 0x52c03281a9171a 0x52a5e8c0e501fe 0x2dbe0358bb716de)) (q (w 0x21745af84e917a1 0x29ca5e8cbe3118e 0x3ec19a84e91666 0x2f440a4814500ca) (w 0x8ac16f881116de 0xc3448883ad05a2 0x2f445e588ae97a3 0x238c48883ad0456))) (q (q (w 0xdcc5a94bd196f6 0x20441d687030dd2 0x66c0d0819f115e 0x243442f891117a2) (w 0x3bc289409b8136 0x743ec4b5381fe 0x14425e8c0190042 0x2d5c5aa4bd3891a)) (q (w 0x2f561eb83d906da 0x2e6c10c87610f3d 0x8d45ff8bb717ca 0xf645ea81e3052a) (w 0x7a4038823a9737 0x2f762a4851a97ab 0x239c2ed84fb080a 0x25ca5f3c63b0c7e)))) (q (q (q (w 0xf5a5f9c4fb0a92 0x2f9c5cdcb9b076a 0x2d243bd4be7862e 0x1a545db82190eb2) (w 0xa5411a8be50bba 0xdb45ab8b5503c6 0x1a825dbc5850b0e 0x2dbc387814501da)) (q (w 0xc343bf850f0a16 0x99c31f838f0bb6 0xc5c5db863b0c82 0x2f541b6838716ae) (w 0x13a430d84608a17 0x142e1da850a96df 0xf641eb838716e6 0x2e4a5b9c09b17ce))) (q (q (w 0x8e40a4814b00aa 0x77c1cc4bb796ae 0x2d8c5d4439981f6 0x2fe63618b7e97cf) (w 0x2b425fec1df0475 0x2f9a568c3a110e2 0x2c43ed4be796e6 0x2e0c0bf4c0396ba)) (q (w 0xeb41158bb51666 0x26ea602c0731172 0x38423082230d0e 0x2e0c058840512c6) (w 0x22d442384f30a2a 0x2d7c21a880509d2 0x4a408b81450fbe 0x1ac0398c0501f6))))) (q (q (q (q (w 0x2114452806500e2 0x8ea602c8b9075a 0x30145b8c14b16e2 0x301604d88b9075a) (w 0x1762603c39f15d5 0x2ff60a580fb17fa 0x2dcc04d8c071809 0x300c0704b7397ce)) (q (w 0x202c2748301171a 0x14825f3c06516f6 0x2d8c5dd4c05825a 0x2ed2603cb731777) (w 0x1a1c2304afd95fa 0xaf405289bb0842 0x13a44b180db01c2 0x1f7c058807d086a))) (q (q (w 0x2d741d68afd0252 0x211c45a88051172 0x258e0cf81a10336 0x258a604c3b10ded) (w 0x2dcc603850916c6 0x2dec4054b738456 0x2ef60eb8bbc980f 0x2edc03981a9180d)) (q (w 0x302e18b8bd516f2 0x4b40948c03032d 0x16341d88afd180e 0xe1c5db80731816) (w 0xf5c5ea8b790b72 0x8ac18b8ba907b2 0x2e2a5bccb730136 0x7045f34b8b916a)))) (q (q (q (w 0x2f545db80731016 0x26c5bd88bb062e 0x1c543dd4b7996f2 0x1cc59e84cd01fe) (w 0x1cb25bdcba300d6 0xe3a396c48d0922 0x22cc3dc83d90f02 0x2dec266827104ce)) (q (w 0xeb445c478180e6 0x1e045b8838707b2 0x12ac3968be3062e 0x1e065ab85bd0b72) (w 0x2ea65bc8b730136 0x247c575c3a115d5 0x1cb42558be316f6 0x17625bdc5bd0b72))) (q (q (w 0x2ff22ecc1df01f6 0x2dcc04d8b5716f6 0x2eec5b9cba916f2 0x1424115896296f3) (w 0x2dee2cb86f692c7 0x2dcc5bc8b6312c5 0x2dce1eb88a492c7 0x2b565f8848d15a9)) (q (w 0x2db42f082b71709 0x2de61b68b57046a 0x133423783b516a9 0x78c1c787850f7a) (w 0xdb42558b5716f2 0xe1c5b8807315aa 0x2f5418b83d907ae 0x2b562de85b90956)))))) (q (q (q (q (q (w 0x37a5bcc6d50de9 0x29aa5c2c0b709ae 0x10e42624ba98cca 0x16ac05b84d70cde) (w 0x2eee1088348976f 0x2a525f3c02107fd 0x1c41088235051e 0x1b0c1868b710692)) (q (w 0xf5c1d8836d076a 0x22bc0d083d9070e 0x2174485809b062e 0x1fcc3364a9592c6) (w 0x2bae575891096e3 0x13a45c68b0b0fb1 0x258c5758a9497fb 0x1b6457a409b8136))) (q (q (w 0x2a560d48bfc92c7 0xdce1f683730d25 0x2bae16982d90ed5 0x43e16c82d3021d) (w 0x1d1411880eb0295 0x3ae16c82d3166a 0x77c3a2c12d02c5 0x165c0754bfd97fe)) (q (w 0x2e6c075c10f0ae6 0x215418b88fb17fa 0x142445588f5117e 0x19c4112860a821f) (w 0x186c5da8a231737 0x52c47980fb0d82 0x77c11885cf0ba2 0x2f0c24685e10bb6)))) (q (q (q (w 0x23ec56a82df1772 0x16e42de84ab0b22 0x215c47b8509021e 0x26c47888ab117e) (w 0xf6428583d6821f 0x22fc42a858701d6 0x12ac3db40eb91ea 0x16e42de872d05be)) (q (w 0x237c5b480eb0f02 0x22ac47a88bf021e 0x1fba075c09b11e2 0x23dc0108019003a) (w 0xd2c1de83e8821f 0xd2c1df83e88a17 0x1e045648bec8f03 0xe841a58bb117ee))) (q (q (w 0x8ac07588fb0e06 0xe7c38840eb8136 0x22ac0cf880d0602 0x26e04d80eb0342) (w 0x273a075c1a9173d 0x1e5c4a747118d86 0x2b2627885108f03 0x1b9a56ac7b70b75)) (q (w 0x1440624b9f8db2 0x1fc433640518526 0x13a40da8372818b 0x1bca1b9c7030602) (w 0xb1c1424bb98cca 0x1aac36c860d0c12 0x2f0e37486e50cb2 0x2fb630d843308c9))))) (q (q (q (q (w 0x2ff626884db1189 0x1b8a601c9cb1189 0x12ac2dc4c078db2 0x3036338860e9817) (w 0x1eaa607c01d1779 0x1eba608c5970b22 0x183a609c5970b22 0x2d9a60ac66f085e)) (q (w 0x16ac5c544f189e2 0x84411c4b678b52 0x306626585bc982f 0xbde17b82eb0509) (w 0x306e0ed81d7065d 0x30762a286b10c19 0x2f9a60fc39f1835 0x37a5f3c42d086a))) (q (q (w 0x104c2334c2185da 0x118a612c4dd1847 0x12224e1c9c30842 0x100c1ff81db148e) (w 0x13a40448464984f 0x30ae1d683349853 0x1192612c0891849 0x1172616c07d09d2)) (q (w 0x117201ec465007a 0x46c28f4c2f8842 0x30ce1d68a669863 0x117a59ccb390661) (w 0x2d406f4c358842 0xf145774c3785da 0x4b41cb833095df 0x30ee18883349873)))) (q (q (q (w 0xf5a61ec6a70a39 0x2fac2dd4c3f97c2 0x310602c842897d7 0x962605cc0b0b79) (w 0x12a42fd4c4380ca 0x2fae5f58c45895a 0x38c058809d0fbd 0x21c3ef4c4781c2)) (q (w 0xb741ec408780f6 0x102408285169893 0x312e33285fc8a2f 0x4da626c4150419) (w 0x1b3a627c0130e7e 0x133c2e54c518ac2 0xb2405f4c538b4e 0x2b3a62ac1930322))) (q (q (w 0x48c0ae4c578866 0x1c04370415d811a 0x316e32886e098b3 0xe5459482f71589) (w 0x5943ea4c5d95ca 0x2c163608b0498bf 0x2bea4bac55312e9 0x194c3494afb80b6)) (q (w 0x318e00c87d498c3 0xcfa632caa710fd 0x1c0c62e4c678446 0x27a64f4854098bb) (w 0x1f52634c0810801 0x746314c6b8622 0x105c6264c638042 0x1c3c3ca840c989b))))))))) (q (q (q (q (q (q (q (q (w 0x31be53a820c98db 0x17a2638c4fd0a41 0x1b22639c655040a 0x1f5263ac6b90c32) (w 0x182a63bc111023a 0x17a263cc6090c0a 0x18943644c7b8baa 0x474042815298fb)) (q (w 0x320627d854098ff 0x148a641c1170fa9 0x1bec63e4c85989a 0x3226108833e990f) (w 0x2eb2645c1070a25 0x321a646c5df0522 0x1172643c6511292 0x146a647c5550866))) (q (q (w 0x15543664c9189f6 0x2b7a64ac62b1927 0x105428d4adf8aaa 0x156c6424c978ab6) (w 0x13943494c858666 0xcfc02f81969933 0x2b6e0e58ada9937 0x2c32536c3a914d9)) (q (w 0x4a46414c9d8252 0x172e27285ca9907 0x15e42894c9f8a9e 0x4fc29945798ae6) (w 0xfd41fc83f712fa 0xfe408385149943 0x142c5794ca387ea 0xdf44e3450b87d2)))) (q (q (q (w 0x327a579c3f107d6 0x11428e4c9f8b4a 0xe9c3724ca58a36 0x32a628a88ba994f) (w 0x22fa166c2cd032d 0xfe428a4cab9426 0x153c2e14cad87ea 0xfd42ed4caf89ca)) (q (w 0x13ac2e44cb187f6 0x24c4034cb38e02 0x32de2178608996b 0x284a05ec0bd032d) (w 0x1cda65cc3f907ee 0xfdc2994cbb8d7e 0x641f94cbd87f2 0x330626a8cbf8042))) (q (q (w 0x28d2661c08d02a9 0x147a662c3fb07ea 0xa941044cc7882a 0x32ae65588c29993) (w 0x27f2665c3a70dd1 0x25c0ac4ccd85fa 0x25ce35f8972999f 0xcda660c4df1981)) (q (w 0xd7c19b4af395e6 0x17942904cd183fe 0x335658e88ca99a7 0x153c32b803d185d) (w 0x1712617cc9909ca 0xd9c4d24c9989ca 0x5fc01b815486cf 0x152c29f4037823a))))) (q (q (q (q (w 0x33660d78a0299af 0xfb266dc6b90d8d 0xb7c1eb4cdd85ea 0x33064688cc099bf) (w 0x1b1a670ccc510ed 0x56a671c6b90c32 0x13ec66b4ce58102 0x1c1c3634cd78d76)) (q (w 0x17a2673c6bb0aa2 0x6b42e34ce98ca2 0x33b619485e899d7 0x179a677c58d0b85) (w 0x15b41b34cf1882a 0x33ce07d832286cf 0x33d62b181270a45 0x25ea59bc4fb166d))) (q (q (w 0x147267bc4fb0a92 0x13ec2a68cf98242 0x33f6268846699f7 0x22fa67fc6ad0dc9) (w 0x16ac4c14d019972 0x341632586e69a07 0x260a683c08102a9 0x22ea684c5a50a9e)) (q (w 0x342e07d85150242 0x1722686c4d90b89 0xbf43494d0f89ca 0x344e5d9851c9a23) (w 0x137c26a801d1981 0x194437085cd0dae 0x2d6a660c8d10e02 0x13fc28e4b5b8226)))) (q (q (q (w 0x32fe00e8cbe9a2b 0x32fa603c651180d 0x17542f54cbf91a2 0x34662d385c49a2f) (w 0x55268dc7051359 0x25c2324d1d80ca 0x146c35686e09a3f 0x183a24dc49b093a)) (q (w 0x1712307c6bf0866 0x4541f94d21835a 0x25c4604115824a 0x138c05280e29a47) (w 0x349e1d6899c9a4b 0x34a634984b90d15 0x1a2a3c1c7350f05 0x2042404d2b8ce6))) (q (q (w 0x34be50988c29a5b 0x34c603f808b07e5 0x3242699c4370c11 0x34b42314c91882a) (w 0x21345f38cbf159e 0x44407c4d2d91a2 0x1c442bf83f3062a 0x1b0c69685010a7e)) (q (w 0x61e0c3815a8aff 0x119a696c3b10691 0x15fe2bf8d3589b6 0xf5c1d88c170691) (w 0x230a69bc2df0346 0xd544528d3712ea 0xc5428189731096 0x20443b880707e6)))))) (q (q (q (q (q (w 0x15fc03280970126 0x140429f457f8d86 0x14042d4853e9097 0x32fa69cc6c31a6f) (w 0x118c25a8d3909b6 0x15fe2bf808d08ce 0x147a654c1271951 0x33242f34cbf8242)) (q (w 0x2aac664c6b10bd6 0x23404083f3062a 0x34e61a78359029e 0x26f269dc4e508cd) (w 0xfd41fc851501f6 0x26f465f88ba937b 0x4942914cbf9a72 0x26f445d8cbf1992))) (q (q (w 0x26f61a783591a72 0x15fe461857f1a01 0xfd40d98d0b02ad 0x15fe4de83f90afe) (w 0xfd41fc80fb1951 0x32a60df8156937b 0x230a2bfc6270afd 0x68c1ec4cbf837e)) (q (w 0x34e62ab88be9a17 0x230a69ec57f1972 0x15fe2bf8d3d0ad2 0x66c0de83b116e5) (w 0x26725b9c153067e 0xc142864d3d8e02 0x14bc35088bf1a7f 0xfdc1d886f10dda)))) (q (q (q (w 0x31726a0c3fb07f2 0x34044614d4386aa 0x33561108cd49a8b 0x223a6a3c6fb0d91) (w 0x35261a7835919c2 0x32e445f854d0a45 0x1740c3833e9a97 0x15046a5811500c2)) (q (w 0x1b0c2a684fb0a7e 0x231c65c88bf1a92 0x25c67041158afe 0x236c4ea888e830f) (w 0xfe428a8cc501f6 0x21da670c8bb07ea 0x8441fb8ce119aa 0x9541688b7299ab))) (q (q (w 0x14542ef80fb03be 0x21dc1a283151a62 0xfd41fc8ce119aa 0x1b0c08a88bb07f6) (w 0x231c65c88bf1a92 0x61c46341158afe 0x45465f41878afe 0x2dcc0c3815a96e7)) (q (w 0x231c662887706b2 0x45446185690afe 0x61e1108344822b 0xcca5b9c1270665) (w 0xfd44de85df03be 0xc342bf88c707f6 0x45608a888f069e 0x27a22bfc1271951))))) (q (q (q (q (w 0x26f6361805b00ba 0xd122b2c6bd0ac9 0x15346a24cbf8d66 0x33ec45f454d8abe) (w 0xfdc2c6852f19ab 0xd6443b4ce187f2 0x114c463815b198a 0x4540d985c5082a)) (q (w 0x15fa229cce10a9a 0x114c447457f869e 0x3352229c54d0afe 0x230c1fc83f71426) (w 0x18646a3445388a6 0x55c22b81528a9b 0x3ec0d381150aff 0x22ec1fa83f90a2a))) (q (q (w 0x25c0ad411588a6 0x562670c56919ab 0x6fc0a94d239a46 0x35166a481149a63) (w 0x154c45f81371979 0x4ec008800d1982 0x1cec6a288c7037e 0x11ac46d85890f8a)) (q (w 0xfd4461851108ea 0x11ae22988bb07f2 0x55223ac75b0431 0x22940cd81a3196a) (w 0xfd428a80fb06aa 0x22ec235811507f2 0x69c68e4cb588a6 0x32d41ec831f0476)))) (q (q (q (w 0xd6443b8355114a 0x22ec1fa851501f6 0x4541a7888f08a6 0x284c45f855707f2) (w 0x32d623583f907ee 0x11ac1fb8a131a71 0x201c0dd8a0307f2 0x145407d8cb505be)) (q (w 0xd5445283f507f2 0x22ec08a835910ee 0x156c461411588a6 0x209c65188bb1a02) (w 0xdbc5eb4453822a 0x233c4248bd907a6 0x35041eb446b8022 0x1da43ae821705b2))) (q (q (w 0x44006846b04ca 0x22ea006c2b90422 0x4f446185150ab6 0x1bac350800d0342) (w 0xfe41fb85fb0bfe 0x45441383fb07ea 0xfe41fb85330a5e 0x201a006c453117e)) (q (w 0xea416f817f0146 0x6b407d813d07ae 0x230c2ad88bb12fa 0xf0c43b8cb9050a) (w 0xd241a683b1078a 0xfd4468884d068a 0xc3445f8115104e 0x232c3608453111e))))))) (q (q (q (q (q (q (w 0x2aa41f94011801a 0x5e40bf816502ce 0x25f40d680fb072e 0x234442688bb0ade) (w 0x22fc362811507ea 0x2aa42ad8d2e9553 0xfdc0088225044e 0x114c44788bf07f2)) (q (w 0xe12006c00d1196 0x34299401182da 0x3645f83f907ee 0x320b6c34d0661) (w 0x7fc51644538a92 0x1cc4034aa9869a 0x1a3416c82ed0476 0x1a84142845108d6))) (q (q (w 0x1aac36886d90bce 0x213431386510dce 0x77c0d083fb11a2 0x236c1d68335040a) (w 0x2aa443b854f1186 0xfd428a80fb001a 0x328c447830d07f2 0x45441384531176)) (q (w 0x17fc2fd82130cca 0xfec1fb8aa910ee 0x145407d8ca3111e 0x22ec1fa8115104e) (w 0x236a235c3f908a6 0x2f5e2ef81df02c6 0x223c1fd846b118e 0xfd428a80fb1946)))) (q (q (q (w 0x22ec08a882707f2 0xfec5eb446b88a6 0x3ec651888f17af 0x209c1fc83f50a2a) (w 0x32d622988bb022a 0xa141f986d90021 0x58c19d8205040e 0x89c46d8397144e)) (q (w 0x1854219860d044a 0x232c65a88c70baa 0xc3428a80fb08d6 0x114c45d8ca3111e) (w 0x2344426800d0d86 0x45441383f507f2 0x15242ad8caa801b 0x2a6a008c3f907ee))) (q (q (w 0x32b4229c34b061a 0x4445d8ca3111e 0x344528115104e 0xf424f8420801b) (w 0x843ed401188ba 0x11ae474801d0032 0x264a513c4251479 0xb9c345499385c6)) (q (w 0x2a6e374839b0ce2 0x1102655c4ef0a65 0x117423384bf00ba 0x125c2b98478995b) (w 0x2fce35f8bf2996b 0x82251cc6c11471 0x179c1508cc1808e 0x1b8435585e91a03))))) (q (q (q (q (w 0x347637d8651133a 0x17ec2ff82b9042d 0x34e62ea88d49a5f 0x16ea590c4d31641) (w 0x4b41994d418282 0xe9c38186e89a8b 0xa141cd8b9e9a8f 0x404084871e973f)) (q (w 0x7401087f69a93 0x726a5c8370032 0xa126a6c4cf09b2 0x1b841548d4f86f2) (w 0xd5419f4d518dca 0x22f41914d538fa2 0x35560498152917b 0xc9c1848035189d))) (q (q (w 0x34e2627c50f0646 0x12a42154d398c2e 0x35662ca89289aaf 0x26c2aa89a51079) (w 0x290437349a590aa 0x21bc1d68c33054a 0x2c3c1d883c3050a 0x1af443381cd1502)) (q (w 0x1af44d2859506a2 0x29b414249a586a2 0x7345408b0f0786 0x26941a886bd10ce) (w 0x290609487c6934b 0x2cba365c5670d95 0x269442c4c3386a2 0xe7c42249a59866)))) (q (q (q (w 0x219c0e683969867 0x35761df88449ab7 0xd4435e86311275 0x24ea4d2c9a5103a) (w 0xc34499493b8d7a 0x358609789b09abf 0x7dc12787030a15 0x219c0e683a117ee)) (q (w 0x2762127c34d10de 0x1ed4392450b869a 0x177c24a80750c9e 0xb7c313885d172a) (w 0x140e88b57046e 0x98c0ea81cf0016 0x358e31a883d0f6b 0xc346b189331089))) (q (q (w 0x2fac2664d63903a 0x186c3f288610f7e 0x7540d085bb0c9e 0x74411b807304c6) (w 0x2eac3034d65839e 0x9a443381cd18ba 0x21141a5884510de 0x165403984951aca)) (q (w 0x2d5c11b85df0bba 0x358c313885d0136 0x73c0e88635107a 0x72440e460783aa) (w 0x74411b807318ba 0x1c1456d87fd039e 0x20f45d5c867039a 0x2164437834b049e)))))) (q (q (q (q (q (w 0x312c347424f8c0e 0x177430d864b10c2 0x73c0e8862710ba 0xb7c3fe84eb03aa) (w 0x21bc3808b5705a2 0x93c422860710b2 0x93c31a883c849f 0x44c09187c6849f)) (q (w 0x312e032814a8c0f 0xd1410f81171481 0xcba520c34d061a 0x358e1a6830d1ab6) (w 0x86c19f82bf04ad 0x358e1a6824f1ac6 0x86c6b2c3c5067d 0x87c07987c69acf))) (q (q (w 0xa141e1833f070a 0x10c19681f71ace 0x73452086a31ac6 0x29061a6830d10ce) (w 0x356a57bcaf70a41 0xd3418683311ace 0xc3454c4a419482 0x199416787fc9533)) (q (w 0x2d5c2fe82d105be 0x7540e88a99108a 0x1b044308a41107a 0x11842f28b329533) (w 0x1ff427480dd0d1a 0x17fc16f80650846 0x73c0e88b57046e 0x93c619883d03aa)))) (q (q (q (w 0xb1c16282bd1482 0x218418683330662 0x17965878a990d82 0x2bba54cc22515b9) (w 0x2bbe1868add8d82 0x10142118a8f0ff9 0x14542ff806500e6 0x73c0e884ef046e)) (q (w 0x46c3e34a8f83aa 0x20745478851025e 0x21546b282230c0e 0x2bbc4308b0f0d86) (w 0x20f412785e501f6 0x192c2ee412f9482 0x2a64346885d0bcb 0xb7c3fe867109d2))) (q (q (w 0x7540e78b5705a2 0x21ba303c8610d82 0x2f9442e87c78ca2 0x1ff4274868d0c96) (w 0x17f416882df0cca 0x7540e781d116ae 0x2114520883d049e 0x2114303812f0696)) (q (w 0x20f4127812f0696 0x291c010412f9482 0x179c5de84110a06 0x3572303c6510bd2) (w 0x54c0dd87fd05be 0x1945ab8927023e 0x20f40e781d1046e 0x2172523c34f1482))))) (q (q (q (q (w 0x15a45f2870d0ca2 0x1a4434684650c96 0x211416f87fd09d2 0x17f421186651abe) (w 0x291c36088610bfe 0x2d5c168824f03aa 0x7444d2823700ca 0x291e520883d039e)) (q (w 0x288c547cb1f0de5 0x73442c870d0b2a 0x1994349812f10ce 0x1cc3fe84e90d1a) (w 0xb440e781d1046e 0x20f4523881d16ae 0x288e4d2824f1482 0x1a4c511870110dd))) (q (q (w 0x2d5c168824f09d2 0x291c40e80730ffa 0x20f40e781d1046e 0x2eac4374a239482) (w 0xec40e083e695df 0x1ff45ab82d10dee 0x8dc523881d00e6 0x290441e81cf03a2)) (q (w 0x4bc43383910696 0x1b9c4374b1f839a 0x21642ca8b1f0da2 0x288c1a5839115de) (w 0x20f40978867039a 0x1f1c5ca4a239482 0x1efc3f847c78c96 0x1bcc5a4866d099a)))) (q (q (q (w 0x6842dd85b9091e 0x1f1c5114aef8b2a 0xa141dc8b7e9447 0x89c303870c963f) (w 0x2fb43378aff0a9e 0x181e36184330baa 0x199430385fd10c1 0x74427486930d1a)) (q (w 0x181e16881d510ce 0xe445b58205163d 0xc3443381cd0c0e 0x1b0c097824f134a) (w 0x139c2a78466825f 0x26c2ef8859080a 0x21543e3812f10ba 0x207403987fd1446))) (q (q (w 0x2d5c11b8065148e 0x93c0ea81cf03a2 0x52a097ca41107a 0x1945e6424f80e6) (w 0x181e1028a828723 0x1ff23e3c72b00e9 0x131c27485bb0346 0x1cde2ea87368ffb)) (q (w 0x54a10ec21d1819 0x8dc41e485d80fe 0x269620a852090c3 0x1b32511c49d08cd) (w 0x1b1a520c6bd06b6 0x2a244204a478ace 0x15a44cd4aff825e 0x1c0458fc1bf1337)))))))) (q (q (q (q (q (q (q (w 0x2dae1c389e096af 0x21ba4afc56912bd 0x2bfc5cac81d16ae 0x2f3604b81529757) (w 0x54a606c065046d 0xe465e6883d0722 0x1084619c6510dcd 0x14240bf80410942)) (q (w 0x108c3da84609ab7 0x13bc2ca852f0ffa 0x21146ad8c0d10b2 0x1b4443781d106aa) (w 0xc841c381d50d42 0x4bc4208391039e 0x2bfc40e8bab09de 0xe441ac883d03a6))) (q (q (w 0xc921c8caff103a 0x4bc42081cf03a6 0x69c1c880fb0f6b 0x1e121c8caff103a) (w 0x1e161c6840d0f36 0x1af41ad86370d91 0xd9e35e83668f37 0x14823fec3870dc9)) (q (w 0x2eae373883d8d5a 0x2ae255fc0fb157d 0xe1c3744ab98d7a 0x2b2e1728aca981b) (w 0x33fe2af8cff0a39 0x141c687830219 0xe441378263001e 0x357636986a08f07)))) (q (q (q (w 0x357e0ea81d309ea 0x358e1e5813713ed 0x1654007800b0b76 0x35ae247858a9ad3) (w 0x35a46b58d630b71 0x1cec3e785951abe 0x1e0c08687310e72 0x2e5442c87b50642)) (q (w 0x3c005800503a6 0x4bc4208391039e 0x2e0d085b8800b 0x156c28e400f8b2a) (w 0x1ce61c8885109da 0x1a8436887010ff9 0x3ec43781d50e72 0x1ed40e981cf0642))) (q (q (w 0x65a0eac12f1082 0x2ce0598739878a 0x3c0eac1d510b1 0x3374497473b800a) (w 0x1ab415583bf0a42 0x5e437286e902ce 0x1ed407d83a702fe 0x21443828867039a)) (q (w 0x7360dc886f0722 0x1e0e272855b0b99 0x14c43c583b71259 0x16e41c6813d0efe) (w 0x21642ca87b50642 0x74c39d8845039a 0x9bc1348263039e 0x736002812f1082))))) (q (q (q (q (w 0x16ec09e83b713ed 0x1e1c3c587c31ad6 0x9a4131838d0efe 0x98e2ca839104de) (w 0x2d2425486971425 0x123c3e2877504d3 0x98c0d085bb1ad6 0x16543da8d5f0642)) (q (w 0x219442481cf03a6 0x1409788410722 0x1b0454c4005839a 0x1600281d4839b) (w 0xf620eac31315e9 0x18c436342638342 0xe4625c867684df 0x218239dc68b0d26))) (q (q (w 0x5540ab806506b2 0x73c3da80fb03a2 0x1442a8557034e 0x1e2e544885083a3) (w 0x1ed632b84df0d25 0x14723fec2d113f9 0x272a422c4fb0a8e 0x1e2c40e4849874e)) (q (w 0x1442a85570a92 0x14723c5c12f1082 0x207457f885109f6 0x74c19280fb03a2) (w 0x1e2c0028855039e 0x209a002c12f1082 0xfec3d64115822a 0x73e1fd85d2825f)))) (q (q (q (w 0x32420e8cca30229 0x155c62b41d38a92 0x1e2e38188488ba7 0x2b7a3d6c6b918f1) (w 0x328408a481d8d72 0x21063618c80904f 0x267a424c6fb190d 0x18ec65a48518d86)) (q (w 0x87630e821c90ab 0x229a42cc35910b9 0x1b0c4f4485d8ab6 0x21961a58b0090c3) (w 0x337a433c70515b5 0x6a4623486f833a 0x267e53a8c84914f 0x2a6a4f4c701185d))) (q (q (w 0x123c3964a898c3a 0x2a663128d1c8e5b 0x270e23180451385 0x2a6e44480951031) (w 0x2b6e641807d1001 0x11e256fc1f717ed 0x28d257fc5850b0e 0x1ab46694a358ba2)) (q (w 0xeb437286e914de 0x846074b01825a 0x11443488673172b 0x127c1068253049a) (w 0x14841988285008e 0x1b5c0eb82a50a3a 0x192435686af0db2 0xeb44db8a6f0dd2)))))) (q (q (q (q (q (w 0x7bc192424d825a 0x854035823684a7 0x303e0028c6c94df 0x30be35e835b0d91) (w 0x1964623c2f90d25 0x31b636b89b698af 0x31e637d86310745 0x2f42640c49f0dd1)) (q (w 0xeac3744bd1921a 0x156c2e14c858cb2 0x39c5e34c8789ca 0x3246002814b0292) (w 0x1732650c1330a61 0x1c2c272855b038a 0x1fc10f825a9947 0x4cc2128a1e996b))) (q (q (w 0x287e00289290a5e 0x42a669c4430a39 0x3376002870f0e62 0x7d21b1c3631799) (w 0x31bc5b94d1d8512 0xa443274c6f824e 0x1a6c6afc5df0bb6 0x6401080229ac7)) (q (w 0xcfa6b4c817003a 0x146a6b6c3bf06a6 0x41c43c4d6f8a8e 0x5b6186816c9ae3) (w 0x353a6b9c19d1891 0x5dc0bc82c9054e 0x2b32153c1931332 0x30d2164c6bf0866)))) (q (q (q (w 0x1bca4ccc01500fa 0x10aa566c6d30b32 0x166c4a74c358f52 0x24c26a7c0050b32) (w 0x1ac42904d75860e 0x16ec24785b89aef 0x1aec37d86c6891f 0x298e0028a629af3)) (q (w 0x28824e8c00513a1 0x1448e4a21800a 0x1c3e002870e923b 0x1c4a009c0050025) (w 0x1438f4713800a 0x1c5600287148e3f 0x1daa38dc0050e35 0x143b6476b800a))) (q (q (w 0x1d9e00287668edb 0x1d8a38cc0050e31 0x1459e4763800a 0x2d7e0028b5e967b) (w 0x253a3c0c0050f01 0x145ec494f800a 0x2bae0028aea97b3 0x2d525dfc005177d)) (q (w 0x141394b55800a 0x30060028c0084e7 0x2e4a5bbc00516ed 0x145e34b93800a) (w 0x1dbe002876e978f 0x22f2627c005189d 0x146a448bd800a 0x352600e87d4800b))))) (q (q (q (q (w 0x9726bdc1190fa9 0x23b26bec07f043e 0x1bec3cd4d7f8df6 0x360e0f689d09b03) (w 0x3616088811d11b1 0x361e6b5877d0f95 0x1daa39bc6150e6d 0xb744a74d898e36)) (q (w 0x16ec2478d8b8f6e 0x23c40f3887c9b1b 0x177424a864e9b1f 0x36460f385d1146a) (w 0x1a8c357821b0689 0xa126c9c6e7173e 0x1abc36c83450436 0xa643464d958d46))) (q (q (w 0x1c3c3914d97854a 0x85a6ccc0770e47 0x1be26cdc7670eb6 0x15545204d9d8b36) (w 0x16142dc4d9f8c6e 0x743fc4da18b1e 0x368e48180210032 0x369632b84db0d11)) (q (w 0x369e28186c30a7d 0x20ea6d4c6510d25 0x60c0bf4dab8dce 0x79c192418382fa) (w 0x97401d82569b5b 0x36c635786e09b5f 0x36ce15582a902fd 0xd0a6dac34f161d)))) (q (q (q (w 0x36de35a86a706aa 0x36e6154829f07d9 0x261a0aec36102b9 0xd3453349878e26) (w 0x280e2ab8a029b77 0x1eba66ec0e719b9 0x19b26dec5930b1e 0x86c5214dbf856a)) (q (w 0xd6c35e833f0686 0x61e36081869487 0x105c09285630a45 0x35861a68d60824b) (w 0x3ec0838157106d 0x191427286889b83 0x19243714dc38c86 0x1ba44904dc58c86))) (q (q (w 0xc0440b4dc78c86 0x372e09381569b93 0x34ce32386451a65 0x10aa6e6c11f106d) (w 0x2ce26e7c7af0f4a 0x79c5e84dd18d52 0x375608881569ba7 0xc1419285e91ba5)) (q (w 0x190c243848308fe 0x79c38b4dd38c8e 0x37260398dc88e2f 0x33c6323864319e1) (w 0x17a4660839f1b8d 0x191c321827b0bce 0x1c0c4904dd78c4e 0x179a6ebcdd71bb3))))))) (q (q (q (q (q (q (w 0x41c0a34ddb8c4e 0x377e2ab853e9bbb 0x32526ebcdd71219 0x372411d4c958d76) (w 0x37861a5889e9b93 0x372644382d11b91 0x37426f1c39f065d 0x8346f14de5873e)) (q (w 0x9ec1868b7f1bca 0x378e6eb85d7077e 0xefc1688c890469 0x227c4438dd703ce) (w 0x37246a54de39bc6 0x120c23f81e706aa 0x375c6f18887090e 0x372617e8de31bc2))) (q (q (w 0x18226ebc4f716ed 0x1c7c61a4de18d82 0x378e3608348986b 0x29926f2c6e71241) (w 0x299636086450c8e 0x33062f48cc10bcd 0x379e323864304f6 0x54a6f4c4f70d41)) (q (w 0x26cc3c94deb823a 0xefc3608b7e9367 0x37be1aa81569bdb 0x240c38384eb0d11) (w 0x191c32186450f5a 0x19143238de09be3 0x1a2438089209bc3 0x190c3228df389d6)))) (q (q (q (w 0x372413f827b0606 0x158c57788369beb 0x1a5c49688e9076a 0x23dc2ca8a13147a) (w 0x3042f884330846 0x9ec1818df51206 0x37de13f8dc9116a 0x37e602280f307fd)) (q (w 0x64a6fdc4331bc1 0x33640ad8df90676 0x37f604981af08ce 0x37fe32186490dcd) (w 0x37fc700c38707b1 0x372445a81a105a2 0x13a44358dfd106e 0x9fc6e4827b0606))) (q (q (w 0x16b427486890e1a 0x1b043058d331bf6 0x190c24384830c8a 0x37c46fa89030c8e) (w 0x372413f827b0606 0xffa699cde11bee 0x6ec0aa811d0222 0xc341a78c6e9bc3)) (q (w 0x34ce30d8d3298df 0x9fc48689810bd1 0xa0e32386430506 0x32924c0c4fb1add) (w 0x186c5324d6f89f6 0x15a44a64a659a66 0xbfc40b494d812e 0x37926f8c1a31a67))))) (q (q (q (q (w 0x37d61c386430c92 0xf426f2c3871bc9 0x372445a82d11bea 0x37ee1ac833e9bef) (w 0x37ec41b819d1a65 0xf641d88dc9116a 0x37d46e488b505a2 0x155c0ac4d339bee)) (q (w 0x37ee2a7853e9bef 0xa542ee4dfd8d6a 0xe2c3b64dff851e 0x24c2324e038712) (w 0xc1c1848a209c0b 0x1a2437d89209c0f 0xc0c321864509d2 0x34cc13f8dc904f6))) (q (q (w 0x2b3c61683fc9c13 0x1082614c45d1852 0x191c321847f0bd2 0x382e0b8818e985b) (w 0x190c3228df31205 0x34cc13f827b0606 0x13dc5104df39b92 0x234431c8a13163a)) (q (w 0x383e05880629c1b 0x19a43b34e1180fa 0x394510871515a6 0x108c70884270f26) (w 0x177c0f181e91c1a 0x33c420b890d0ba2 0x9ec18188d10c72 0x221c2ca879704fe)))) (q (q (q (w 0x37cc6998a65122a 0x38362028dc9116a 0x146ad83ad113d 0x109c07d8aff0352) (w 0x28f4513897d0a22 0x101470688e909de 0x1c3446886390c92 0x9ec18184e90d12)) (q (w 0x16bc322864304fe 0x38246998a65122a 0x14824becdc91be6 0x15bc3c984ff156a) (w 0x24c06880d70112 0x13a42308e1108ba 0x16b413f827b0606 0x34cc2d784870906))) (q (q (w 0x25f46e48df31c12 0xec450e40d191ee 0x284c058892d12fb 0x165406884230882) (w 0x121c24188f70b5a 0x34cc13f827b0606 0x37cc2d78dc914ca 0x280c07d8dd281a3)) (q (w 0x227c1b48de70416 0x9ec286833f061a 0x10d43c9420b910e 0x155c088811d1852) (w 0xf5c0d088371406 0x21ac0d4820b0762 0x37cc45a8e0905a2 0x9ec699830309d2)))))) (q (q (q (q (q (w 0x346068827f1b92 0x1d2105c5571c09 0x6841eb47238e46 0x28f60888792943b) (w 0x44c0918ce50f25 0x30a63a78766956b 0x280a699c3871b8d 0x24826adc32301f6)) (q (w 0x4044c34dc7936e 0x1a1c37089209ba7 0x34606886430c92 0x91602d82450451) (w 0x210611480611081 0x17a26f9c0610a81 0x191c3218247047a 0x1524420423d81a2))) (q (q (w 0x1e5c5aa83d89083 0xb4431c85950342 0x1e0a702cdc9116a 0x20dc7028903036e) (w 0x78c44f866918de 0x1a1c4868a3515a6 0x117c2328405082a 0x9ec18184e9048a)) (q (w 0x23dc1148061002a 0x84411a827f1082 0x221c6e482d101a2 0xf5a637ca65122a) (w 0x16b441b81a112fa 0x31bc2ad85631206 0xc0c16884870906 0x17c6e488b504f6)))) (q (q (q (w 0x9fc06888410452 0x37d41ec448794ca 0x158c41b81a10b5b 0x25f66e488b505a2) (w 0x16ec148857317f5 0x131c2ef85db0b7a 0x68c2318465080a 0x9fc12288d112fa)) (q (w 0x2c7421186670ba2 0x22d456982ff102e 0x34410882471b92 0x299448a823d121a) (w 0x156c46e497d890e 0x2c74211897d1206 0x844243823d121a 0x245413f80d1048a))) (q (q (w 0x2664114448794ca 0x2c7421188dd0606 0x372423f827b0bae 0x3441228211122a) (w 0x1394243827f14ca 0x227c2e08dc092fb 0x90c1418da70a2a 0x8a422087930d36)) (q (w 0x101421180610bfe 0x23246e18d3b08ca 0x13944be890d0c4e 0x34412282110906) (w 0x23a4532891504fe 0xb442d645c1890e 0x20dc0ce8dc9116a 0xbfc40b85c10ad2))))) (q (q (q (q (w 0x371a2d6cdc9116a 0x108444f84610d0e 0x121c32485d703ce 0x844443823500c2) (w 0xc0c12284eb05a2 0x5413d847f1b92 0x34413f85ad0452 0x30b42f7427b94ca)) (q (w 0x190c13d890d0c4e 0x9fc1148015090e 0x221c11a81df14ca 0x16b416880d10422) (w 0x286c2f440159206 0x191c3218283110e 0x175c068821105a2 0x9ec11e8de684f7))) (q (q (w 0x23445d6423d8c4e 0xb446f883d884f7 0x37946e488b5002a 0x221c23fc6430c92) (w 0x34410882d1144a 0xd8a2d6c23d121a 0xd3c4c645c1823e 0x22d40cd81a1106e)) (q (w 0x299406882451b92 0x1bc42dc424584fe 0xdb43b6864995fe 0x9141ec83d70576) (w 0x11fc443823503c6 0x234431c85ad113e 0x12c424388e905a2 0x22d400a8b1d15a6)))) (q (q (q (w 0x245411e890d1b92 0x56068821114ca 0x1b9a068c1a11b99 0x41c4ff423d9c02) (w 0x34cc2b088e9048b 0x20dc1d1889f0d8e 0x1af41ad888706ba 0x11fc6f3890c88ff)) (q (w 0x1b2223fc3a306b6 0x24ea23fc47f0d7a 0x102450f448786ba 0x232654285e68b5b) (w 0x1d7a23fc6fb08fd 0x24ee0998d2f0e36 0xc9a23fc47f1241 0x18c423f497d83be))) (q (q (w 0x1b3e2b686ce88ff 0x16342ca853d11ed 0x13a440b819f0b76 0x131c345844908b2) (w 0x5432186450d1e 0x10c10444599206 0x1a3c2728458931b 0x20dc00a86430c8a)) (q (w 0x27fe08182529333 0x286e07280b10f25 0x29962cb86670de5 0x266645a8dd91331) (w 0x8ea542c71b15d5 0x34ba5fdc1e305b2 0x30b62e887b10a5a 0x1ac0708a1b0e3d)))))))))) (q (q (q (w 0x54468806500e2 0x288457582389437 0x2fbc46886390e36 0x52c5fd87b101ce) (w 0xf4a5f7c5d10292 0x3fc0a34c6f962a 0x10242ef4d338266 0x109c58e4dc183d2)) (q (w 0x166c23c4dc3842a 0x6a45c68a1a9b8f 0x1cc40b84cd0f82 0x1e5c2dd848f17de) (w 0x24342e88beb0b2a 0x1a3430d89150c4e 0x6843218645002a 0x5140768714899b))) (q (q (w 0x2da40838a770f5e 0x1f06468863917c6 0x23a44208df518dd 0x2f9453784950f82) (w 0x227c1b481e7146a 0x2fac26688f70136 0x186c48689150ba2 0x9fc322868d0c4e)) (w 0x221c1e380150c86 0x1c0448189990342 0x11fe41b847f1242 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,436900847075991577),(6,14563614787),(7,436899747228819481),(8,71637415128356456358346950),(9,1805979735667294212),(10,1925297),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(27,972880884343709829),(30,1044953874766020741),(40,151043193563002863555249766407),(67,7084310912915574169664),(77,8412530502476195242009),(89,999895335282286727),(94,999912929481842848),(98,1819515279198765102),(99,4021809092317285990449),(104,8670784948096169680929),(117,9150521906049252991096),(120,14430150804),(135,981902380337037398),(138,548888),(146,14295441541),(151,224307217989731),(174,7969862734087149789317),(177,139100368961684),(181,137453853434003),(182,103366241099924),(193,122608164176012),(195,127005942497449),(230,1071984270167023791),(231,213861857525859),(232,5704802357),(233,15369691349),(234,137451705696443),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(260,810742502202318980),(261,8560257638483614703761),(262,1026915284316102788),(263,1026919682631049348),(267,1324083581899038726),(268,1324114368627269638),(270,1108012515215138985),(276,1035923583082487942),(286,9335178530950610288672),(290,3726625141846561857561),(292,58337681405923517195878537),(294,1153060608130326709),(295,184665178586120209),(297,454892702778163205),(305,436884902009765913),(308,436896998047211552),(311,140754200477912),(313,3431436709216217350150),(316,42540427894171886084087061399695802528),(317,8670460656486131007532),(320,8523292079546072055940),(321,1058473467928977508),(339,70730351531495644661489812),(356,1040455223679320279),(358,1076482369484349600),(359,1071953480082833553),(368,864790645264515136),(378,8633945523490613641361),(379,1053948428160475298),(389,1751932144374407186),(415,12752191654),(419,101167217877125),(433,815244452025278612),(435,16711491737),(441,76473192211793020410151057),(448,1108009767241474203),(449,12950091770787864870978),(456,131407076270254),(457,1053948428361777314),(459,1053946228801650850),(460,869295895299268629),(461,1139539361270186146),(462,8264789916147530276873),(465,140754200363189),(477,1053948428495978658),(505,80273342496835),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(517,1459212463857246212),(518,1459221259950268420),(528,1026937276964839556),(532,1468220762757849094),(533,1468229558850871302),(544,1035945575865442438),(553,12953493525),(556,140753260773401),(565,981901280825409620),(566,184724061036560),(570,1787985130246430726),(572,15053020595190753755202),(574,923326993851793540),(575,1157554310810501272),(576,932334193106534532),(578,986377388634980484),(579,16712007833),(580,119860593524899),(583,53332622811168),(589,9445872495206566863053),(632,53332421550148),(636,140754468438195),(643,981902380739747986),(645,139102516584617),(646,118210252128422),(651,454914145603756037),(670,122060287959238),(673,15101255887),(678,1139547611433066680),(690,136904768659609),(700,52232909922324),(703,887310292400414868),(726,9683596973184652650833104695131647004783415599110),(736,99517145022617),(741,1153045214564909216),(745,127008022667411),(748,106115019087893),(754,130298906689572),(770,1121523314164293729),(771,9335097462319832539309),(775,1071984270166909094),(804,8275497973018716158378332622676000),(806,200118431940684),(807,200118431744044),(817,633901471222454571343560704204),(822,1648378493358686254),(827,131407076245678),(869,1153058410315129016),(871,140754199969945),(903,1751936540138848260),(904,118761685926023),(905,1769950938648330244),(906,1787965337157812228),(907,3726656680787848798228),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,945855437886095507),(913,19948161548430509430849540),(915,3252489),(916,3318025),(917,3350793),(918,55531042119757),(919,3350799),(921,454917444675936324),(922,3252501),(923,1108016365720871127),(924,122057536045198),(925,9445795942810135167150),(928,833250047998459944),(929,3350807),(930,139102516584612),(932,3350811),(933,3350817),(935,3252517),(936,3285285),(938,3350821),(939,3186983),(941,3252519),(942,3285287),(944,3350823),(945,1769972931565568044),(946,1787960941393371154),(947,1783483730447679532),(948,1801471740275482642),(949,1819512527466643500),(950,1842030525603495980),(951,4021732513529488326700),(952,876638),(953,17247526976),(954,14352044320389790793794),(955,1769946542883889170),(956,1819486138784964626),(957,14499618272979467206722),(958,14794766178158820032578),(960,2150168177918171692144604718940204),(961,140752589594784),(962,247610979993587679021211418628),(964,3350845),(965,16980222145),(968,3350847),(969,129202415255684),(971,6308765755),(972,3252549),(973,17181909161),(974,3318085),(976,3187015),(978,3252551),(979,3318087),(981,14942340130748496445506),(982,9187550532977523703905),(983,14610298737421724516418),(984,56631627014151),(985,3219805),(986,9445872504003465158832),(987,32039854998555396720312336),(990,3285329),(991,3318097),(993,3318109),(995,15089544747482167164932),(998,80273342496875),(1000,113260906021007),(1002,756685010740740136),(1004,1026900988382969956),(1005,954843394345042004),(1007,864771401797632064),(1009,3285357),(1012,138548264091780),(1015,963850593599782998),(1018,1035908187637710950),(1019,684627416702812184),(1020,1008886589873487968),(1022,9445872482560236527665),(1023,1053969319149895852),(1028,12953395335),(1038,136904701567160),(1043,47834460610569),(1044,810728206269186100),(1054,138003005079700),(1058,123709488275604),(1060,139104932896952),(1061,1108007568822436055),(1063,54429382639636),(1064,968375086901174407),(1066,15053034108739421585474),(1068,761196308224704647),(1070,1013427025019568262),(1072,972895730301075622),(1074,9445786914167115235488),(1075,76473192180267822750122129),(1079,292768063391211537),(1084,486444288650321940),(1096,454900949786730537),(1107,62871226962398830050476096),(1118,2150098844208105591415719610859524),(1120,68915560935102388437680265),(1122,1117012568181407864),(1124,71335183677961887726321684),(1126,486444289120182308),(1129,1044962122311188646),(1130,1044962122311188649),(1132,1116972980930379896),(1134,1013428676703101064),(1166,2048766033420227578026672261546020),(1170,463924093772251215),(1171,135252682408117),(1172,51682885672982),(1173,779213455983067284),(1174,6308913214),(1175,108313439240333),(1176,382838957232504857),(1177,106115020243097),(1178,1071984270166614182),(1179,1013432525396541492),(1180,51682885394454),(1181,17115798337294675199987862034934972420),(1182,138003206545556),(1183,50583374045204),(1184,846776246486589580),(1185,130304208306228),(1186,130306355789908),(1187,1157564209166024768),(1188,140754468921580),(1189,138549270413376),(1190,123707407540377),(1191,262470492037476332793191841836),(1192,972883634733392008),(1193,60480052568134),(1194,977380083239649332),(1195,119305065365528),(1196,119305065463832),(1197,977380085454241844),(1198,1116981226327769152),(1199,8301863588420205617300),(1200,119307280056404),(1201,1139515171947372722),(1202,1049444273005002792),(1203,1139538264443338948),(1204,977386682524008512),(1205,101715093749800),(1206,101709120864280),(1207,9076843046387410722982),(1208,118210252177586),(1209,127008090284242),(1210,1108009217821393049),(1211,7382745171),(1212,833265441161150488),(1213,118761551708365),(1214,90713736257556),(1215,977386682524106816),(1216,123709488275652),(1217,122060287959175),(1218,9334908288592877338778),(1219,2435078316766309433348),(1220,104463940657294),(1221,1112492474403037332),(1222,810742502202318997),(1223,101165338624136),(1224,101167217713288),(1225,8633945523490613698722),(1226,118761551667348),(1227,869295893421129864),(1228,15771828288),(1229,140752589160601),(1230,140754468774076),(1231,68009936495060140531450004),(1232,103366442524819),(1233,959370087072440467),(1234,125908377288852),(1235,968383332164452484),(1236,135252279705663),(1237,7895891064022731325464),(1238,1153060609606557877),(1239,104465954054279),(1240,6789217068525546537093),(1241,9076856534643485229188),(1242,1153045214564909263),(1243,140754468946101),(1244,109407715909714),(1245,77380587561783242991714466),(1246,972895729361166471),(1247,84122639433780),(1248,101715093651496),(1249,70126110225840184721842312),(1250,1841985443277717510),(1251,1053947328648847525),(1252,101715094102056),(1253,140754468577468),(1254,119307280253014),(1255,1108004270019068039),(1256,33551491928950896100589612),(1257,1071984270166769830),(1258,139100570427540),(1259,104465954103465),(1260,139102516609205),(1261,6641553030194527731764),(1262,1108004270018969779),(1263,101166412488840),(1264,140754468438125),(1265,9334921799391558049952),(1266,123709555400902),(1267,6510305342),(1268,626467785988668793330532401328),(1269,6308741171),(1270,46733808001044),(1271,131407076188334),(1272,9445804950007913750725),(1273,8560118007651766665352),(1274,9445872504002324045993),(1275,51682885484566),(1276,118209849475238),(1277,14429913251),(1278,9445872482560236716185),(1279,454892702778204165),(1280,14497259653),(1281,968361891083747473),(1282,136901613223960),(1283,454896551270432809),(1284,972878685320454277),(1285,1008928926440472731),(1286,8265105224756295368846),(1287,1044961022799683748),(1288,9076816018191502762162),(1289,53332153090118),(1290,45633759518740),(1291,274854729019115366590001463342),(1292,2251609940124593083105291987853375),(1294,436884902143983641),(1295,1182079707477549035912689670677829907248103428),(1296,2150190453584585897409895756611588),(1297,8744801644812892143752),(1298,454892702644117542),(1299,463924093772275791),(1300,436900846270783557),(1301,262473514794756239832709087236),(1302,101167217803412),(1303,137453853434066),(1304,9335097462319832735940),(1305,7674768860557446594696),(1306,463926291520200745),(1307,9076852027745121878164),(1308,1126026915603955899),(1309,71335183677961888196108370),(1310,1058430035071910020),(1311,139100570427539),(1312,136904768684201),(1313,9187532495485310148770),(1314,139100570427525),(1315,1153058410315186401),(1316,1153058410315186389),(1317,109407917236306),(1318,454892702174330888),(1319,90713266470932),(1320,486444289657053225),(1321,77379886400858658216100000),(1322,9445786914167316676770),(1323,9445786914167316562080),(1324,1153058409375654072),(1325,9445602263833211363488),(1326,122058542899360),(1327,184665178586136593),(1328,9076816018191838306482),(1329,36876148667408660526800940),(1330,67077122302031),(1331,103366442524836),(1332,70730683861146837389246631),(1333,12818792558),(1334,125906430894253),(1335,463893304023654407),(1336,382843355278901268),(1337,936845489248239752),(1338,828761849185280148),(1339,382835108740366361),(1340,8707709976289488437393),(1341,846764700809175173),(1342,846776245680496677),(1343,136901815607460),(1344,16711663797),(1345,9335097462319832473764),(1346,2150098845719447346883892655210500),(1347,67076719566910),(1348,77380587570815734637732002),(1349,1765446242529656878),(1350,2150158270771006118245127244169262),(1351,1139540460714180702),(1352,1121513967375269952),(1353,114905475432480),(1354,1026917481862799460),(1355,1121531562716471480),(1356,1139547610291798184),(1357,1116968032187777040),(1358,238708374114467845),(1359,103364831641747),(1360,549493036112388155),(1361,7674624745369370738828),(1362,1031443076219043973),(1363,963862685744357416),(1364,125906229469332),(1365,115460667506835),(1366,1745043),(1367,120409141018772),(1368,104464343261326),(1369,1153058410315186329),(1370,71032361724561154517442709),(1371,1108009218291196117),(1372,136904768684185),(1373,292766963879641105),(1374,1013428677844271264),(1375,118761550553109),(1376,8560262142083107856517),(1377,216195324518277137),(1378,9445602261634255282336),(1379,1121523864994226360),(1380,50583642480708),(1381,7674633757517434462344),(1382,7382720599),(1383,118761685827731),(1384,106115557138606),(1385,60480052568102),(1386,2150175606767775954911349197504528),(1387,1107994922089595015),(1388,846771848775729300),(1389,6678478041343066439696),(1390,127005942497455),(1391,1139516820744937641),(1392,117112082432069),(1393,1153045214162165920),(1394,77379886400860857776226464),(1395,9445746394417134698656),(1396,9445746394417134690464),(1397,14905446628855839596585),(1398,532369834048249402894339637383),(1399,302088200773093159323790680080),(1400,1062963875027189829),(1401,5192876272810820787438569567510676),(1402,1126004373065261234),(1403,7859258812692656046116),(1404,1153060609606852796),(1405,9076843046387410083975),(1406,8412562073858579103892),(1407,123314344747336099095494722),(1408,1153060608197435573),(1409,1107986675349397639),(1410,127005942497415),(1411,9445872506202756776100),(1412,999903582626250897),(1413,936845490254913671),(1414,8449437547608159715461),(1415,135252279730351),(1416,76473819410093777517641890),(1417,127006345199797),(1418,12349390911),(1419,12348547111),(1420,1153027619828392096),(1421,846767450393575557),(1422,56631627399206),(1423,17181712537),(1424,1071978770998018193),(1425,1040455223477338247),(1426,6494006103054195196039),(1427,127558718603469),(1428,9335106449725394895010),(1429,9076870068535266418886),(1430,12953518246),(1431,16711950520),(1432,8634112174270958895206),(1433,125355601207437),(1434,4021795574921199894577),(1435,118211795779732),(1436,846777897163571333),(1437,68915708522567426263744660),(1438,262473817100029646078455365636),(1439,90716488089668),(1440,382843355748802580),(1441,77380587534761645697310888),(1442,91812442480676),(1443,91820294275113),(1444,67076719501344),(1445,792721505079361671),(1446,7822234720708013883476),(1447,139104060145843),(1448,1130538760897487046),(1449,414377896640176147),(1450,3910984495093021786156),(1451,16980385945),(1452,16980336855),(1453,968373436022988947),(1454,14429888659),(1455,3173137230899041058820),(1456,869298094323663008),(1457,14429986997),(1458,81919321194564),(1459,1004420928095387712),(1460,53332421550112),(1461,140754467790909),(1462,7181475876),(1463,1040440378728259720),(1464,1837529677708247086),(1465,7859141737249454194841),(1466,140754468438203),(1467,25389877416323669033009156),(1468,7382483003),(1469,67076719501374),(1470,1026918033095172228),(1471,135252883783861),(1472,32039965719555534293139522),(1473,105563921317904),(1474,932341890627543180),(1475,118761551708341),(1476,1117015317564457080),(1477,981897982156210240),(1478,936845490254913669),(1479,1842039871855124526),(1480,6494033124651959386247),(1481,25389877416324768745963524),(1482,8634058124478226407589),(1483,135254830145749),(1484,118761551708181),(1485,1108013067185963183),(1486,118761685901510),(1487,9335115479463631356066),(1488,8187682863),(1489,6174711875),(1490,6308634671),(1491,13503471579949890650158),(1492,16040583290),(1493,9335115467920235790484),(1494,4021795574921199894572),(1495,876606),(1496,139101174407316),(1497,81915763957768),(1498,103366241058964),(1499,127008023109777),(1500,16040018014),(1501,135252682358823),(1502,108312969494662),(1503,32038895664264827462058000),(1504,486444287844851717),(1505,5192923330552278058437906032722082),(1506,200118431744049),(1507,3099395315889445421062),(1508,106115490029716),(1509,9335079428127563620520),(1510,828755250907390100),(1511,1824002384541089808),(1512,1026940575633997924),(1513,414377900465856589),(1514,454889953395154949),(1515,815232903193067587),(1516,32038858743756181790359570),(1517,1139542110049312935),(1518,118211795894468),(1519,56631425687559),(1520,56631627227183),(1521,382828510462550021),(1522,59380540940324),(1523,70730204196258027511496836),(1524,463924644064911430),(1525,463924644199129120),(1526,1040450275608494216),(1528,1459212464192790532),(1529,15503909077),(1530,59380540940356),(1531,139101174407332),(1532,118210453553333),(1533,454899299512557576),(1534,136354073288824),(1535,55531578957860),(1536,17614157431096058850378155918396276740),(1537,77380587624850132395589752),(1538,117112082825397),(1539,1153060608197230779),(1540,12818792542),(1541,53332488609824),(1542,140754468831293),(1543,30225949706249592599789572),(1544,14942340134597927993410),(1545,14610298741271156064322),(1546,1108013067185807526),(1547,91812442480648),(1548,436899746557460497),(1549,103366442524835),(1550,74357498236003469619675302),(1551,106115221594275),(1552,7674633752568625479820),(1553,8560262142083711697029),(1554,1044953874564259973),(1555,5132058759699407531524040141357188),(1556,1319612968828518444),(1557,1139510223473770644),(1558,88859848225870223514075159),(1559,140754200363177),(1560,7969952822025031950483),(1561,139105000005820),(1562,30830486412040401280090116),(1563,936844940499099788),(1564,70730019589193056174588066),(1565,846776246755033235),(1566,135804183290004),(1567,3800484178484821090336),(1568,1468220762757849127),(1569,8560081976655523119113),(1570,56631426162767),(1571,9445795942808658747537),(1572,292766964148076561),(1573,75318694191124),(1574,959375034069352613),(1575,1886474563802689492889026456379398),(1576,140754200207544),(1577,1153045214162182304),(1578,8191282198221545406598),(1579,9445872504002324045969),(1580,139105000063201),(1581,140754468946149),(1582,9335106449725059252384),(1583,756689958543065128),(1584,9445777926760882086064),(1585,8634058124478226169896),(1586,1008923975550230568),(1587,104465954103431),(1588,7785255666367503343748),(1589,6678527591384127406120),(1590,140754468692149),(1592,120410819035284),(1593,1044961022799421613),(1594,140754200355000),(1595,756688860038086696),(1596,16980582581),(1597,1062977070912282788),(1598,1153058410315161784),(1599,828750302635237509),(1600,1153060606586691772),(1601,815243901531111464),(1602,140754468380845),(1603,140752589668565),(1604,12752191527),(1605,414377900465627161),(1606,269901457557125374614260187202),(1607,9187523510828929777860),(1608,25390246427772384673071110),(1609,1121531562716487864),(1610,136904567349432),(1611,125909182619858),(1612,123709958062240),(1613,999903583230230663),(1614,1031425481885761669),(1615,140752589611168),(1616,423386199231766547),(1617,15101239489),(1618,118761551708293),(1619,140754468946113),(1620,1013428675763445908),(1621,47834460635158),(1622,72241878047170970334658756),(1623,140752589668567),(1624,7248584771),(1625,1139534415682338961),(1626,8560118005452407775367),(1627,9076870068535266394319),(1628,6510272579),(1629,1071984270166999255),(1630,5839020054),(1631,135255165436070),(1632,71335183677961894102401192),(1633,972865490711117957),(1634,55529833930793),(1635,1031443076219551892),(1636,70126147096801536703266948),(1637,140754468831425),(1638,9445872482560236658841),(1639,972878685924434068),(1640,8449478083853298245780),(1641,959382182707110036),(1642,972878685924491417),(1643,136904097587413),(1644,118757524668561),(1645,1153058409375654104),(1646,19949194593124084025966596),(1647,292768063391268881),(1648,1013411082570825881),(1649,140754200355032),(1650,972878685320454279),(1651,136904768757975),(1652,1139538264443338916),(1653,140752589668568),(1654,71335183677961894706487477),(1655,1153045214162190431),(1656,129208187396309),(1657,81917643235378),(1658,117111143178393),(1659,14430150861),(1660,118761551708313),(1661,14430150809),(1662,1044953874698895496),(1663,77380587521264590978752660),(1664,584377824689863841435209760933),(1665,118761685901447),(1666,139104999669869),(1667,972865490711117959),(1668,15101255815),(1669,436884902009765905),(1670,1013431976446238880),(1671,140752589668512),(1672,9445795942808658911401),(1673,7969952822014024818696),(1674,118761551200403),(1675,1044962122512498852),(1676,1013428677374501024),(1677,1139548159779283125),(1678,10773348927599706152964),(1679,8560262142083242205337),(1680,123709958062288),(1681,68916741540235554669666452),(1682,923334691372802184),(1683,140754468774069),(1684,1153051262549876912),(1685,9445795942808591663279),(1686,135251876954175),(1687,10847149439983603220486),(1688,1013411081496985736),(1689,391859898503290888),(1690,1044953874564677768),(1691,135254628827351),(1692,127008962560169),(1693,1044958823105200264),(1694,139103590686908),(1695,118210252030003),(1696,3579091732646768861193),(1697,9335106449723582840985),(1698,959367887847833764),(1699,16980476097),(1700,579421832443704351003906179112),(1701,981897982155882520),(1702,1053966022494265479),(1703,262472003526792244406432153644),(1704,77380587633866126736605346),(1705,7600927857560291246223),(1706,828750302635262097),(1707,1468229559052197894),(1708,53332153114646),(1709,64985666451520366804639794),(1710,53882177339442),(1711,1639365796277354564),(1712,959366238378991749),(1713,1639365795270721604),(1714,12349464742),(1715,12349464745),(1716,981897982155816976),(1717,1567303803656110161),(1718,12953395366),(1719,118761685950597),(1720,3984951630216428855321),(1721,292766964148019217),(1722,382838957635182617),(1723,124808865546388),(1724,1139547610493419735),(1725,7859069662060277170216),(1726,8560118009301034016903),(1727,141303956013140),(1728,16980582569),(1729,2251602512182125906907287949582373),(1730,1116976830227726456),(1731,262471399174598938578800705602),(1732,262463237744553761983627837444),(1733,17614096561584327188230061121174118446),(1734,144295842370696156140246925981062556663840),(1735,8412679160296561352741),(1736,13429693611951067070505),(1737,626468995135682686612894195874),(1738,76473819410093776913637538),(1739,1071984268623061157),(1740,19948751844240868136501252),(1741,32038674249289998237229062),(1742,60478978646078),(1743,16711868585),(1744,436899197473169440),(1745,1008926177124515936),(1746,1153060608801571021),(1747,122060287959187),(1748,9445872504003733618864),(1749,1126029661832413208),(1750,454892702778335252),(1751,8560118009301034123397),(1752,140754468831411),(1753,130303739035796),(1754,135252078354585),(1755,116011430297753),(1756,9445800424966601416864),(1757,103366241099940),(1758,119687567288493311217205314),(1759,1648378493358686257),(1760,454917444138770437),(1761,463926292795170823),(1762,140754468823228),(1763,123314344738327250707513410),(1765,7969952807730373984409),(1767,262474119257666047147430658054),(1768,1112492474403037317),(1769,210469755910001258964296187908),(1770,972878685320454291),(1771,215426957340324857445020123140),(1772,17248903361),(1773,129757741859012),(1774,382835107062530056),(1775,1108007568553951385),(1776,65289336792998573841121414),(1777,127006345150630),(1779,1058473471150293160),(1780,549493036447842323),(1781,828750302635163781),(1782,15503728821),(1783,972883633122779284),(1785,9076770979996205637767),(1786,1925181),(1787,968375085223280776),(1788,7342691439533838475398),(1789,1108009218291196114),(1790,1108009218291196083),(1791,55531914371117),(1793,15089914069593136472110),(1795,2150190453584401461496005454520324),(1797,855787843787800717),(1799,891803995416363143),(1800,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671530,get4 s2671530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c01684991801 0x32c06682390296 0x15cc2cb82df00e6 0x13a42de85bb102e) (w 0x234431c847f098e 0x240c4cc81a1110e 0xb641b89210e02 0xb4029c4e50d1d)) (q (w 0x116400a86430c8a 0xa0a016c837005a 0x41444f8c010f62 0x161c4688639020e) (w 0x52c07d80f111d2 0x191c65d89150292 0x145447440cb8c8a 0x1744361840d172e))) (q (q (w 0x51421480ef1a5e 0x1d6c3cc87a50e2a 0x234431c8c131802 0x23dc2cb858d0ae6) (w 0x2fd448640cd8b2a 0x124c24b88e919e2 0x1b403380cd0b0e 0x23dc65d89150196)) (q (w 0x205c2b985970b2a 0x131c27485bd0b76 0x190c32286350d1a 0x68411580150c8e) (w 0x32e49087011206 0xb406586350d15 0x5432186451332 0x41c5a0402d906e)))) (q (q (q (w 0x3361d98b788197 0x1cda141c54f1579 0x1d2c0d244598d7e 0xe7c5b041a588f2) (w 0x12663b18a8a88ff 0x13362ad84e70b89 0x16f239bc2b70471 0x4d438f474b892e)) (q (w 0x1f2c2c447c18266 0x21062cd88378efa 0x20da474c55b0b89 0x1b0c55b49998926) (w 0xed41d9876a9437 0x2ade1cf83e69517 0x14a55ec56902ad 0x5432186450e02))) (q (q (w 0x11e2029c9211206 0x1c1466549038962 0x2a960958aa497df 0x2642637c2110c01) (w 0xb222dc02d08b6 0x348a4c8c30d1266 0xd3c313845b156a 0x205a22dc02d061a)) (q (w 0x131c27485bb0346 0x69c22d4ab580a6 0x190c3228ab50d1a 0xb40298595002a) (w 0x116c4c888b488b7 0x332e55a868c88b7 0x8ec18480330e45 0xf2c1e68321064e))))) (q (q (q (q (w 0xb409d88d10346 0xb643b748d180a6 0xed44688df507b2 0x2f9424a8dc30f2e) (w 0x189c4868a3503ce 0x2ad4346861b122a 0x190c32280150b2a 0xe2c13d48d180a6)) (q (w 0x27ac4f389250642 0x2f9424a88d1125a 0x245448681e7146a 0x2ad4346861b0c4e) (w 0x165400a86430c8a 0x221c22d889f00a6 0x116e0d3802c84f7 0x332a468c6950bf9))) (q (q (w 0x5432186450c6a 0x9ee13d80530b2a 0x8a43608c7f1365 0x65c19f8d5300be) (w 0x120c13f8355077e 0xe3248ac02d0362 0xfba55ac7190efe 0xb41aa80151bb2)) (q (w 0x22d401681b1077e 0x22c6f5427b84f6 0xadc15d85fc87df 0x2145ae879298ff) (w 0x3440a9881700b6 0x14c016819b0346 0x332e4ea892081a3 0xd141d880d107a5)))) (q (q (q (w 0xb4186834f124e 0x34613d88f70d86 0xc8411a83051775 0x3ec0458df69777) (w 0xc5410f83230f26 0xd641a1833f060a 0x24343138de699e3 0x221c068889f03ce)) (q (w 0x123c5e74d23916a 0xb7c5758b490b76 0xc845dd8699079a 0x1b0c31c87971a46) (w 0x14c1d8827b11ee 0x221c45a80d1113e 0x23dc361802d19e2 0xec4068889f04f6))) (q (q (w 0x27ac6ad4639916a 0x66c13d88f7005a 0x14c1e981a3102e 0x22d4068889f0c72) (w 0x155c222854081a3 0x79c48685ed0bd2 0x191c321832103be 0xc1413d88f7005a)) (q (w 0xd545fc8343113e 0x23dc01686c31b6e 0x18e644380d104f6 0xd8400a819b156d) (w 0x37643474647805a 0x191432385bb098e 0x190e02980150c86 0x190a322c3b10c71)))))) (q (q (q (q (q (w 0x265a321c0d10762 0x26cc045832301f6 0xcfc1a1821f060a 0x9ec47b83b10d86) (w 0x344016864506ca 0x333a321c643113e 0x264406846458aae 0x24362ab81568c8f)) (q (w 0xf8c6e24991805a 0xc8c07d899107b6 0xd5431c892113d6 0x34413d88f7005a) (w 0xf6e323889f0c86 0xcfc10f811d1365 0xefc361802d06ca 0x26cc045899687c7))) (q (q (w 0xd94361833f043e 0x23dc1f183bf005a 0x34606883db04f6 0xb41a7811f1995) (w 0x68c501881687b7 0x14e029802d0336 0x293a068cdf501a1 0x87c4288255060a)) (q (w 0xb403f801506b2 0x956263845e802b 0x1e4c05f811d19b1 0x120c13f85571306) (w 0x163413d88f7005a 0x64c0cb816501a2 0x3442c683b108b6 0x14c66f8816817f)))) (q (q (q (w 0x1e4c046811d1bc2 0x155c6d389830a7a 0x9ec47b802d10d6 0x28f2029c0d10b1a) (w 0x2aaa13fc02d023a 0x116e28183e3862a 0x14a241c1a319bd 0x14e45a8887017e)) (q (w 0x344029858d1229 0x3ec00a827e80a7 0x23dc01683590c8a 0xf6c44f805304f6) (w 0x1ac09a8146802b 0x14e02c8238805b 0x337205fc42b009e 0x13bc494852f00ae))) (q (q (w 0xf0c1c240d1822a 0xa1401081650db6 0x2d405b87d5072e 0x5441f830d0162) (w 0x9fe01a823a84f7 0x1daa1edc71b1515 0x1c6c15b836d051e 0xf5c1ec82390476)) (q (w 0x18e609e813f026a 0x50c0fa828f07b1 0x14ca321c239046a 0x191e3e0871f084e) (w 0x11e420685731591 0x12c65547938f3e 0x85610a84270472 0x28ac3ce8a8b1b39))))) (q (q (q (q (w 0xf4240bc3f5081a 0x21ae3bc837106de 0x101c28888550bb5 0x14cc257857b0f5e) (w 0x41427786391252 0x21ac350864101fe 0x13bc323871b0e2a 0x174410a80ff020a)) (q (w 0xf641b68b54842b 0x4f45fd821307ae 0x233c65e8827163a 0x26da10ac21507ee) (w 0x1e1c1c7457b8e02 0xf6438d836d1bfe 0x174409e87b107ae 0xdd61ba857c904f))) (q (q (w 0x1cce20387330a21 0x190413887690d41 0x192c1d686e88ed3 0x1e5a42accb111b6) (w 0x199c3b584790b32 0x2f941168ad30c7a 0x191c38d87e7178a 0x8b66e182d305b2)) (q (w 0x230c46d870110a9 0x1ccc07f8105045a 0x1a8242ac4ef0ba2 0x21ac2c488878aee) (w 0x227e323871b0f9e 0x18f45b6822f15a5 0x16243e28775116b 0x24a42998579095e)))) (q (q (q (w 0xc5c44f81331a66 0x1024289849307ea 0x370c2e884ef0a2a 0x287c2128be8913f) (w 0x8d40f189d091ef 0x169c598491595a6 0xeb46368d0f1396 0x246400a81ad0e02)) (q (w 0x272c2d38c629243 0x1c041d68c6d1a1e 0x1da4c8c015035a 0x26444454997833a) (w 0x12bc59a8be49323 0x24a429982310af2 0xfd411681331a66 0x145420485130926))) (q (q (w 0x23dc3d749b389de 0x13bc00987150ed2 0x227c49088fe91ef 0x4d43cb8a84913f) (w 0x244c2c689290266 0x248465989189243 0x26cc40988ff036e 0x10241fa889f05be)) (q (w 0x162244fc4ef0a2a 0x1f042bc89218f9e 0x124c1fa85330a5e 0x280e27785130a2a) (w 0x118c23084e50add 0x293e2388588947b 0x2a162c484710855 0x4d43e087a90f9e))))))) (q (q (q (q (q (q (w 0x108c51e8065028e 0x1b14501813b0a4a 0x124c1fa84050a12 0x13bc28a84090a26) (w 0x227e44f861b0be2 0x37fc34a85d115dd 0xf641b6838f04c2 0x14ba555c1a1143a)) (q (w 0x36f455bc5bb1aae 0x2aac4d9823116da 0x52c03985130926 0x1e1c3e087a90e2a) (w 0x4d41fa81330e36 0x145420481a1028a 0xc5c44f89b389de 0x227c43f8991113f))) (q (q (w 0x2b263e08dc69557 0x11e46de8925156d 0x4d43e087150f52 0x6842c281450266) (w 0x102444f88851556 0x144c28a83f50926 0xc5c10a889f89de 0x14a42ac89f10aa)) (q (w 0x1f0438f853300d6 0x14cc25780be80a7 0x18e2555c4ef1252 0x1c4c3ac821904da) (w 0x2aac09f81350472 0x41427780530f52 0x342e24aab81fe 0x13942c681ad156f)))) (q (q (q (w 0x13bc1fb88c30a5e 0x1e5c3b34aef9556 0x13bc297842b08e6 0x2cd66df8b789663) (w 0x1d9c5e2ca8b0b36 0x318e31f876897d3 0x1ea43f98b3117d2 0x1c7c38a871b0026)) (q (w 0x3fc082831709de 0x1d9a598c2d305b2 0x1bd259ac7ed166a 0x11e46df87330d2a) (w 0x1ccc3bd4be98fe6 0x19b41bb87eb0d3a 0x1db40b08b790daa 0x16645d78be90e92))) (q (q (w 0x52425783cd079e 0x4d403589290a66 0xb6407f84ef1662 0x2ada0b0caef05a6) (w 0x14bc27281c30b1a 0x5841fb88c3100e 0x5862778aef05be 0xdde31c879715d5)) (q (w 0x5823a4cbc515d5 0x8b20b0c89f10aa 0x32e42e882150e66 0x85607f810509de) (w 0x16e425485850f5d 0x13bc2dd852f091e 0x2bfc39685bc845b 0x8b42c98dbd0e5b))))) (q (q (q (q (w 0x1f0438a801318c6 0x201e0d084ef026a 0x5242c9806b1869 0x13bc40389290a66) (w 0xfd45eb48558342 0xc5c0b0821510aa 0x227c07f810501f6 0x8561d68afc82c3)) (q (w 0x85242ac1ad1116 0x215443f4ab7835a 0x58444f80fb0bae 0x2bbe203851090ab) (w 0x163c38f8aff08f2 0x24a4299804f0b26 0x21540d088070292 0x3fc0b08877110a))) (q (q (w 0xc5c277889f020a 0x4142578c3482c3 0xb4460b485581fe 0xe7c5b083bf067e) (w 0x2e2a44fc8b90696 0x2cc668789cb0b4e 0x1a843bc837113d5 0x4cc18b85130aee)) (q (w 0x2f1627785d11252 0x15dc2ef8a7d0d41 0x1de253ec0fb0a1e 0x29f46ae869906ea) (w 0xdd62778317075a 0x227e45c81ab113d 0x23dc5e2813f06ea 0x17446e087330e36)))) (q (q (q (w 0x4cc0b0831709de 0x1cda1bac929026a 0x1b541db8141174a 0x1bcc37c81418b76) (w 0xdc43bc47378b12 0x89433889d294fb 0x124c0b08736978b 0x1e343e087cf0a26)) (q (w 0x12c425484710e26 0x4d428a8409186a 0x14bc1ba89290266 0x37b445c473789de) (w 0xac410c4bd79232 0x58a5f4c2370476 0x1d645f481df01f6 0x4fc09981050e26))) (q (q (w 0x24a409a83750e6e 0xdd60b0837517ae 0x12bc2d988b50349 0x34cc299814500e6) (w 0x144c2bc88f70266 0x370c1ba8161062e 0x13bc2e887331b82 0x3fc2cc88f6834b)) (q (w 0x370c6e08733034a 0xdd418b84ef0ba2 0x1f142578774834b 0x124c2bc85891406) (w 0x1cde27785130a2a 0x51445ac7c115fd 0x13bc28985b30b26 0x1c7c0358146982f)))))) (q (q (q (q (q (w 0x242154cab8f82 0x1f0465587a30a66 0x32c62cd84790ef6 0x145424985791166) (w 0x2fda665c4ef0a26 0x332c6588b6d03be 0x102428984930af2 0x32c2665c4ef0a2a)) (q (w 0x124c2048ccb123e 0x13bc28985150af2 0x332e02c82369963 0x333e09a806b0a66) (w 0x14cc3ac813f17d1 0x13bc66788550e26 0xb8266cc0ff020a 0x32c466c81df01f6))) (q (q (w 0xb861ba81a502c2 0xb8465885d919b1 0x6960b08375034a 0xd2c28a83990bbd) (w 0x6941fa83fb114a 0x222a0d2c16109de 0x1f0457f887f1a36 0x13bc28985150812)) (q (w 0x2dfc351888510ee 0x220c2128453077e 0x14bc1df8b7f0d82 0x58443a84ef1252) (w 0xefc64d42e1834a 0xe7c0e28b3b1906 0x58443a834b0bae 0x102460b887f0b1a)))) (q (q (q (w 0xb8444284ef0a2a 0x2d0a1bac1a510ee 0x2bca1ccc3a10e0a 0x2ccc0e281750e16) (w 0x542eb839f066e 0xb841ba80fb18ca 0x58443a85250696 0x1c146874161834a)) (q (w 0x2b3441b41a5838a 0x2e3c37c42e19166 0x17e41708aff0de6 0xac01a82370426) (w 0x4d40998425181e 0x1454249852f07ee 0x24a445984ef0a26 0x7d4132877885c3))) (q (q (w 0x4d40998c0e84cb 0x124c297837587ee 0x1854108860c8bb3 0x17640158035046e) (w 0x108c45886c10baa 0xb8445784ef0a5e 0x24a427785130a2a 0x189c3808da885c3)) (q (w 0x2e3e3808d2695e7 0x8ec2fc83cd0df1 0xac01a8be3046e 0x1d9a632c3f7181e) (w 0x8ec158875b05b2 0xac01a823717d2 0x4d43b887970bb2 0x31962498c649937))))) (q (q (q (q (w 0x1d7c3d987a71509 0x2f8c5f481a10eb2 0x31942ec802b006a 0x144c28a849305c2) (w 0x4d409984ef0a5e 0x194454742e19252 0x77c11b8be90bf2 0x1c4c3ac8163075a)) (q (w 0x22bc277852f07ee 0x8e413082188f67 0x2a165f48d1d03ea 0xdda3d9c7b31171) (w 0xdde09981350e36 0x4fc0098c630f66 0xc5c17080fb020a 0x24a409a813302c2))) (q (q (w 0xb86277852f07ee 0x2cb23d9c3a116c1 0x8dc1088c658696 0x176401580351963) (w 0x13bc49485130a2a 0x227e5d8889e99b3 0xf1c66c80fb027e 0xb860b0892905c2)) (q (w 0x336609983f5181d 0x337e459859b0ee9 0xf342cd8baf0ee9 0x16cc2c487c519be) (w 0x2de42fa86a0975f 0xfd45d745f586de 0x2f8c01580350476 0x15e4016849319b2)))) (q (q (q (w 0x13bc28981610a2a 0xac01a8cb105c2 0x124c016816119b2 0x2ebe27785130a2a) (w 0x2054273862708c1 0x16cc515890b1202 0x12bc032807100e6 0x14cc0a381450846)) (q (w 0x10141fa8493175e 0x13bc28985150af2 0x1e4a5d7c2e102c2 0x4c631871f0b36) (w 0x4d408280ff09de 0x2cc0564793862e 0x5940b387df050a 0x58c0bc803f0546))) (q (q (w 0x22e40d683ad02fe 0x2ce00a8847115a 0xecc36a85f507a5 0x18e468e8aeb046e) (w 0x122c2c381638166 0x3ec170858d0f26 0x13bc0098c63027a 0x1d6438d8753150a)) (q (w 0x41409f80ff0e26 0xc5c0b08135175e 0x1e4e09a8cd88beb 0x4f407d858d02c5) (w 0x1d4c542801318c6 0x4fc38987590e36 0x122c2ca8317026a 0x13bc2fa85110f26)))))))) (q (q (q (q (q (q (q (w 0x3fc08282e102c2 0xf1c44f4163975e 0x2ebc09f80fb02c6 0x6b40068c9882c7) (w 0x58c2ca858d1186 0x3474667416385c2 0x17d63aa80530e3e 0x2ce23c848b0165)) (q (w 0x1d4400981f5199d 0x1bd23c9c26718c6 0x227e11b86d50bf2 0x1d4c68e8aeb079a) (w 0xa3c37783d09963 0x21ac2fb81f50d42 0x1d4c65882390476 0x32c6257871b186a))) (q (q (w 0x34741e6874f1669 0x333c05f828905a6 0x12bc0a48cb1084e 0x1e4c2fa87a90a66) (w 0xf4c2f98aa0817f 0x2bac54586d516f2 0x17dc3504aa185b2 0xf5c321886b0dde)) (q (w 0x1c6c61a87531542 0x190e05f806b0286 0x22cc2c685990165 0xb8429984af01f6) (w 0x3fc0b18cbd0bea 0x13bc18b8baf020a 0x12bc32140b382c2 0x3fc65e87930a66)))) (q (q (q (w 0xb8405984ef020a 0xc5c0b08baf02c6 0x2cc2ca82e08167 0x8dc68e82388167) (w 0xb865d8891082c7 0x2ce5d784530165 0x4cc2fac493181d 0x28cc00e4643826a)) (q (w 0x20046418adb0162 0x2946a44793802a 0x1e4c0bc817f02ca 0x139c0d685a10b4e) (w 0x36a3c9c0151002 0x2b6c058819102de 0x1ce2435c8011906 0x59c052828504f6))) (q (q (w 0xcd40bc817f040a 0x2004273879310d6 0x94015814b033a 0x21dc44583ad0c86) (w 0x6b41868881107e 0x14540b0801510fe 0x24a413dc4ef0a26 0xac60746438166)) (q (w 0x52c0d086428e73 0x24a409981350e72 0x1454249887702c2 0x190e05984ef0a26) (w 0x51c257802b1455 0xac0a547938a66 0x144c60b85b310d7 0x9ec519c4ef0a2a))))) (q (q (q (q (w 0x58432185790f26 0x1454249888510ee 0x9ee05984ef0a26 0x17c1428167031d) (w 0xcfc5368c83057a 0xd2c5e483bf16c2 0x190e00a839f107e 0x124c49485790f25)) (q (w 0x2a8627785130a2a 0x9ec43a81ab0c85 0x58605981611102 0x16f213dc99110fd) (w 0x36f4321caff17a6 0x1c5413d822d0b26 0x13bc09a813d0f82 0x3fc082888510ee))) (q (q (w 0x9ea4c8c0b302c2 0x190c23c427b8166 0x163c0a4804f0e3e 0x21dc43a827b0342) (w 0x58407f8105110a 0x24a42778533095e 0x582059c0b31322 0xe32059c0b308a6)) (q (w 0x79c19383071bfe 0x17e45124161911a 0x2bac3bc8acd04f7 0x1a840b084770f2e) (w 0x11c42bb8c350ba2 0xfdc38d87870b12 0x144c28a8493026a 0x14bc1fb8cab0f9e)))) (q (q (q (w 0x1764494813309de 0x13bc28985151252 0xc1c1458ab482c3 0x22cc4468a77064e) (w 0x26462fc86f88c87 0x190c29783cd1936 0x13bc28a85131252 0x1a6460446438562)) (q (w 0x8dc321823a95b7 0x1024015803517c6 0x586277851502c2 0x41444e83771119) (w 0xfdc4948161020e 0x58605984ef0a5e 0x343c17b85a70911 0x1a843bc836b0f16))) (q (q (w 0xe9c61a83ed0ba2 0x162423885710aee 0xefc1fb871b09de 0x225c45187050372) (w 0x4d43e087cf002a 0x14bc1fb89290266 0x13bc28a85130926 0xa54183838c86ef)) (q (w 0x35c40f38a77064e 0x1c6c3c383c706ee 0x4d429783f70266 0x24a42ec84ef1252) (w 0xdde27785130a2a 0xc0417b80170159 0x5e40bf81670946 0x2fbc1d38db907da)))))) (q (q (q (q (q (w 0x6ac44b88a30e0a 0x3ec0838015077e 0xe9c1f6437786ee 0x228c1df87050c87) (w 0x16225b0c19b112e 0x1c643e18baf88ee 0xa2c1c6877f0f0e 0x2d8453b8327060e)) (q (w 0x253a5b0c2d1078e 0xac45b04bd3884a 0x124c01a82370476 0x1c45f185130a2a) (w 0x13bc0b08377020a 0x227439b41618166 0xdde277851507ea 0x18ec1848cab1b8d))) (q (q (w 0x15e46b881e714ee 0x144c28a849307ea 0x1e4a1bbc37709de 0xfd4016889d19b2) (w 0x280e2968a028e6f 0x190431f83090d41 0x280c0a38aa10e72 0x15e401683770e6e)) (q (w 0x144c28a849307ea 0x2274564437789de 0x2cc1bb81608e6f 0xb4c2e88b3486ef) (w 0x2a2c39b86390e66 0x1c545fd85990b36 0x13bc09a813f0e36 0x41c44e888f01fe)))) (q (q (q (w 0x1fac16c87488e6f 0x1dec3d5864700a6 0x166444e888f08f2 0x200c0cd8cb280a7) (w 0x2aac03582df0292 0x14c39985d110aa 0x228c39b8533095e 0x223c07f858d09de)) (q (w 0x1de2029c107112e 0x69445147378e36 0x225c2c68053111a 0x32cc4014053820e) (w 0x6b431c82df034b 0x225c451889d111e 0x2fc03981a48c73 0x228c4478053035a))) (q (q (w 0x3fc2c68639112e 0x58444684ef020e 0x2fe1bb80b3020e 0x133c27380190159) (w 0x5fc155865d0dae 0x2fbc1d386e50b92 0x2b600a81c50e0a 0x14c44c80bf1146)) (q (w 0xddc07d8107112e 0x14e0b0858d0166 0x15e4003889d1081 0x1454289849302c2) (w 0x14c05984ef020a 0x6964598d4e817f 0x12cc3ac85fb17d1 0x8ec158894f0ec6))))) (q (q (q (q (w 0x378c48942ab846e 0xaac31e85fb077e 0xc1c1e7828b034a 0x29dc19383050d3a) (w 0x8ec10882b1017e 0x124c01a852d046e 0x144c28a8579028e 0x4082807117c6)) (q (w 0x13bc0b08053000e 0x1bcc0a08d9c800f 0x1e344d98d570962 0x176450f87a915fe) (w 0x4d409987c10e26 0x24a444e852f07ee 0x144c2c385850a2a 0x1c0c1f6405389de))) (q (q (w 0x223416883bf074e 0xd40cd81a10476 0x228c029807117c6 0x8b2029c4ef0a2a) (w 0x41438a889d027a 0xfdc099813500a6 0x14e49484ef0a5e 0x287c2548d4117d1)) (q (w 0x1c4c31d8aff0eb2 0x10246b881e70f82 0xfdc49481350266 0x161c2c285150a5e) (w 0x2fe27781070a26 0xc1c14582b11569 0x50619382370476 0x1dc41ba803514ee)))) (q (q (q (w 0x2fc39c814b0342 0x41c28985150b0e 0x4cc09a83f700a6 0x165427789290a5e) (w 0xc9a003c0b3000e 0x240a029c38b03da 0x2a2c37b86f90aee 0x1f040b0c71b017f)) (q (w 0x124c083840900a6 0xdd20d2c1350266 0xf2c4f542ab8926 0xaac01a8a77064e) (w 0x21d40d287390296 0x1454249888510ee 0x14bc43981070a26 0x24a409a813309de))) (q (q (w 0xbda1bbc0070166 0x1a841f6830512c6 0x222c2e88705074e 0x21dc2388577186a) (w 0x4cc2978513107e 0xddc1df81b9026a 0x41c28a84091252 0x2cc277800710e6)) (q (w 0x144c2498589002a 0x10243e087cf10fe 0x13bc43981070a2a 0x1c43b80b31252) (w 0x26ec52d83488bb3 0x1c1437283ed0d46 0xe1c4458639802a 0xd453b8327060a))))))) (q (q (q (q (q (q (w 0x6e41df85d90556 0x20fc494852f06ee 0x21cc08385130a2a 0x1c43f80b309de) (w 0x51402789968557 0x1cac3e08533028e 0x221443b884086ef 0x13bc28985150926)) (q (w 0x21cc08382ab0af2 0x8b2155c0b3000e 0x9841c6422d8342 0x1a6436a83b70646) (w 0x12c411686f31b3a 0x1c5457f878d0f0e 0x10243e087130e36 0x13bc289852f0a2a))) (q (q (w 0x28cc49481350266 0x221443981070556 0x8b600380b310ee 0x27ac25882bb1519) (w 0x29dc34c83070de6 0xdd40a580350342 0x4cc09a822d0e72 0x28cc2c289290a5e)) (q (w 0x144c28a84930556 0x21cc43b8885020e 0x2ce27780b3000e 0x20cc116c2271bc5) (w 0x1a8409485d10fee 0x6b407280ed042a 0x1bdc1d88987061a 0x454411882f1076)))) (q (q (q (w 0xaae2eb852f00ae 0x2045998c3b0fbd 0xeb401b815502fe 0x22e44bf81bf023e) (w 0x1e9c0624037915a 0x3b435085d10856 0x1bdc56683b5130e 0x11c42978057022a)) (q (w 0xdd401b888c86eb 0x2cc27785770556 0xde20485d71252 0x12c437986d10af5) (w 0x4542c487c50eea 0x20ec417852f0926 0x208c27785150a26 0xdd608a88368557))) (q (q (w 0x15a45048ce50fe9 0xc341a186c10366 0x78c11a45d9869e 0x1d7c05f8aeb0432) (w 0x1c044cd40bf8f2e 0x23fc1a78b128e93 0xec44c380e50bb2 0xdd425884251b3a)) (q (w 0x15c24980b3022a 0x102449484ef0a5e 0x225c5ab88a286eb 0x2cc01b82ab06ea) (w 0xde27785150a26 0xaae11381130ff1 0x20bc41d834b0731 0x1fa21bac5d71046))))) (q (q (q (q (w 0x55c0ad81130102 0x7241cc856902ba 0x2ce4155415d86c2 0xc345e486c1068a) (w 0x2d0a155c8ff06c2 0x57448383a10e06 0x1d220aec5d706c2 0xe6644b88a313b6)) (q (w 0xf1c059837502ba 0x47c1cf8b3a82bb 0x57401b437586c2 0x3b40098768806f) (w 0xdc320863f0d42 0x145405981150812 0x24a4277852f00ae 0x10ac2f986a08027))) (q (q (w 0xde2388577159a 0x1e843e4815d8b12 0x103407687950f32 0x15c2498115181e) (w 0x10ae49484ef0a5e 0x162632886270d25 0xb7c3fd84e715e5 0xac01a823b05a2)) (q (w 0x20c4417883b0856 0x176627785130a2a 0x1da61d087051339 0x209441888231076) (w 0x27522ecc82f0bb2 0x22c23d0c11f069e 0xd141d886c11322 0x8441a7830d067e)))) (q (q (q (w 0x1f16277852f111a 0x1d9410c803717a5 0x1e9c3b187590ece 0x1f143cb82d915d6) (w 0xd411d82370562 0x45421580030056 0x13bc29780570926 0x13bc28985151252)) (q (w 0x10ae05980130bb2 0x1a843aa85f702c5 0x103407685770f3e 0x15c2498c0f1456) (w 0xfc458c8ad08bef 0x21561b081c90e16 0x241c1d087031339 0xb441cc885511fa))) (q (q (w 0x17dc1ccc0350476 0x14bc21283c71252 0x17cc56645f789de 0x28ac07685770d42) (w 0x10942fb802b0e72 0x13bc29780570926 0x1d5454245f79252 0x10343ca879f0eae)) (q (w 0x124c1e383990eab 0xe84155439980ae 0xaae1e38bd71a36 0x225c2b4835512a1) (w 0x73c35086d10556 0x1ce420680ed0f2a 0x17dc1cc80650056 0x13bc29780570926)))))) (q (q (q (q (q (w 0x176421581151252 0x13bc28985150166 0x582009c7710026 0x1a0422e41618e3e) (w 0xeb46d589b70d06 0x17e448a41cf9076 0x12c43d58dcf15d6 0x1e5c0e786d10de6)) (q (w 0x20942c28423022a 0x142436288230ade 0x14bc02b80b30a4a 0xaae2d7892909de) (w 0x36721ccc7a11171 0x12a425885bb079a 0x10ae3cb82d3129e 0x17662128213129d))) (q (q (w 0xed423ac4750ecd 0x17646e784b11b3a 0x1e5c5fd842b0472 0x13bc29780570732) (w 0x10aa2fbc5851252 0x342c03a442b85b2 0x2bfc2ec872b1bfe 0x4542e88425122a)) (q (w 0x1ca405f47578b0a 0x68c1da80750e56 0x12a425885bb1b3a 0x1e5c21587571b9e) (w 0x13bc29780570732 0x4542fb85851252 0xec4359834880eb 0x1b0430d8d9d0c1a)))) (q (q (q (w 0x17646e7889b0962 0x124c5fd82390422 0x1e5c29780570846 0x68c5b78802817f) (w 0x373c44d84a90b76 0x10ac05f80650eae 0x45403a888d0f2e 0x15c2118493080a)) (q (w 0x161449484ef0a5e 0x101405982ab0812 0xc09b40758926 0x2fe57f8a2b0e86) (w 0x73c36886f30962 0x108c2498405022a 0x15bc155c58500ae 0x16bc28486c50a4a))) (q (q (w 0x24a4277852f1046 0x124c08a80be8bb3 0x1f1c3cf40bf8b0a 0x9fa2fbc40d0eaa) (w 0x16ec0d185f70056 0x10ac05f89250952 0x14bc249858500ae 0x9fe08a892909de)) (q (w 0x176413f83991119 0x2f2a03ac0b300ea 0x208c41d839f0bae 0x24540f1891c84ff) (w 0x17442fc866913a2 0x1be410983b68733 0x1a8436a839915a6 0x1e4438f85d101da))))) (q (q (q (q (w 0x15c2778aff1b9e 0x66c1ba43998b0a 0x14bc1cc84a90b76 0xdd62eb83c709de) (w 0xf9c3ff829f151d 0x12c444d8d9d0762 0x14bc1cc8355124a 0xe9c0de83c709de)) (q (w 0x9fc1ba80151146 0x102449480b3022a 0x1ffa13fc0750926 0x28ac4928833077e) (w 0xcfa14fc015022a 0xac11b82110776 0x2fdc53681df053e 0x208c418883b0696))) (q (q (w 0xfaa14fc015103e 0x36740cd83b10e06 0x12a42588bd70b76 0x14bc1e38a2b124a) (w 0x6f41f34375822a 0x12c42fc8dce8733 0xb441cc83b10df2 0xac01a823b046e)) (q (w 0xa7c1cf836106ea 0xdd62978057022a 0x2a3c1df865f0ffd 0x28ac49284b11136) (w 0xe6600a88990a5e 0x8ec168870313f9 0xd541cc802b006a 0xa7c1ba88a3074e)))) (q (q (q (w 0x2cc03a827f022a 0x161424984ef1252 0x22743d0891e80eb 0x4c03a827f906a) (w 0x2cc27785130a2a 0x1d600a8b108027 0xd0a14fc2270c19 0xdd635186d11812)) (q (w 0xee41de81d90509 0xe6600a8343068a 0x9c01887c5046d 0x14bc02b811519ba) (w 0x4c412892909de 0xc411d43bd8166 0xd3c41d442b804e 0x2bac38e81368bb3))) (q (q (w 0x337402b80e70856 0x4541de87710f2e 0x14bc02b80130166 0x1a821dec92909de) (w 0x4a2fbc6410c7e 0xc5c1de831708a6 0xb5616a876688a7 0x1cae0f0838b064d)) (q (w 0xc9c11d83c913d5 0x1d560158035064a 0x4543abc1091ba5 0x124c3aa81608f8b) (w 0x11e20b0c5150e56 0x1be437b84b10da6 0x1f1e08a89868eab 0x24a4277852f00ae))))))))) (q (q (q (q (q (q (q (q (w 0x240e69e88ae90ab 0x1be436984b1106d 0x1e7420649158dee 0x264648a8a8b12a3) (w 0x79c0f083871206 0x215418483250646 0x124c3b8852f022a 0x240e27785130a2a)) (q (w 0xc2419281e71321 0x240c456872b02c2 0x24a42978057022a 0x144c28a84930ee2) (w 0xe1c69e490389de 0x58419388ad115e 0x240c00181e50812 0x15c08a85130a2a))) (q (q (w 0x1dc449484ef0a5e 0x14bc02b8dd29207 0x265e084892909de 0x240a4bfc97f02ad) (w 0x15c05983bd0f8a 0x240e49484ef0a5e 0xd5406887fd0855 0x4c44b87051046)) (q (w 0x1ff605984531206 0x21e419382950c9d 0x13e431c499b83ce 0x1b44604863889f3) (w 0x207c38286e50d5e 0x18e605983a7038a 0x5442f835515c9 0x1abc1aa83989367)))) (q (q (q (w 0x26cc32f86e50d46 0x26ce38286e90392 0xd544dbc3bf07d5 0x21541848323070e) (w 0x26ca4fec1c90e0a 0x7942048327070e 0x27f6277851513fa 0x280e00a885f1a85)) (q (w 0x261a4d9c3a71365 0x27f2519c0570212 0x2cc31c8115132e 0x215231cc7fd1206) (w 0x79c20483250612 0x31723fec4ef0a2a 0x20bc1aa885b0362 0x2cc4818639002a))) (q (q (w 0x240e1aa8abc8c73 0x225c1de81c901f6 0x114c05980131046 0x14bc4c888b8877b) (w 0x13bc28985150926 0x7940f381e10ee2 0x58445c4453822a 0x1dc422983250612)) (q (w 0x24a42978057022a 0x56a229c4ef0a26 0x84411c80650ad2 0xefc1f3833f05a2) (w 0xf1c41d894b06aa 0x114c1848323070e 0xac0a083249323 0x506277851503ca))))) (q (q (q (q (w 0x50442a8991120d 0x1d5c48f8453078e 0x13bc2978057022a 0x2cc31c83bd1252) (w 0x114e5d88822877b 0x1dec3ae892517d1 0x161c09b873d0e7e 0xcc018851109e2)) (q (w 0x1dc408a80d1004e 0x39c277852f00ae 0xef405980131252 0x3464928a2a8027) (w 0x18e636a836d0ded 0x161c2c287711b9d 0x12c440b8784924b 0xc8c0688639124a))) (q (q (w 0x7940f088550612 0x24a42978057022a 0x1ff42c385850a2a 0x3463b884ef0a26) (w 0xc240b0814110a9 0x45428980d1064a 0x13bc29780570ee2 0x15c08a87571252)) (q (w 0x4c49484ef0a5e 0x16ea009c3bd0166 0x1d2441840d18952 0x23f441881bf11fa) (w 0x5862378bae8283 0x17ba16ac2db05a9 0x8da16dc6510c4e 0x1d9c16a82b10e46)))) (q (q (q (w 0x293a16ac1150e2a 0xb5411a43bd88d2 0x145216ac1151442 0x20c2237c5130bea) (w 0xcda2fac8af1406 0x25f4583436186c2 0x34f43808723870e 0x1c8c4ce47498ca2)) (q (w 0x15a42e547238ca2 0x164c3e183bc8b97 0x2ffc3278bad0fca 0x144c43c85790e56) (w 0x332a2c9c1e709de 0x12c11b4757809e 0x1d5e3ab853300aa 0x24044858749123d))) (q (q (w 0x14542028493106e 0x42451547498a26 0x6fc38085ca8f0b 0x368c1e280bc8ffb) (w 0xa9c37381690736 0x205e00a81a710b6 0x194431385e70d56 0x343a3fec7fd11fa)) (q (w 0x21564178701035a 0x101424587fd8ffa 0x1a8c16f8bba924b 0x32cc62d83b1102a) (w 0x1c0418e831b0366 0x24042fb890b0dea 0xc6e320863d106a 0x3ec08a89250f09)))))) (q (q (q (q (q (w 0x316c36b8d688f0b 0x32cc2e4881109aa 0x172a492c7010366 0x34f41c383d90336) (w 0x1c0449282df0282 0x506009858d0166 0x17a410483af15b1 0x1aac3fe86270832)) (q (w 0x23f432881a7102e 0x4c2c680b30282 0x20dc2458855062e 0x163418d87850a22) (w 0x16642cd874901f6 0x2cc08a80130b2a 0x15a464c414189de 0x50441d89070366))) (q (q (w 0x4c2ca858d0166 0x11e45ff8aee8283 0x424080871f0637 0x79c2c98b6d0eae) (w 0x13bc2cc859b0282 0x50600980b3022a 0x17d447e81c9115d 0x22b22c9c7231062)) (q (w 0x164c3a4c7010e06 0x13546a981968b27 0x1c2c2e483bf09d6 0x22e441d89071296) (w 0x164e28a84050b26 0x135436b89b31715 0x17d42e48c5b09be 0x19446a345f58366)))) (q (q (q (w 0x20c23c2c8fd115a 0x1e142fa8825015a 0xcfa056c0fb0e92 0xd541df8a5703b2) (w 0x20ec483894b0e16 0x16542c980ad1172 0x2b600a858d09de 0x266c2c9c7150fc1)) (q (w 0xc945ff84090612 0x17d60f385130a2a 0x142cc859b0635 0x79c5b687570bea) (w 0x4542778141015a 0xd02002c0130166 0x14ca056c1db03b2 0x343c4174141826e))) (q (q (w 0x1d7c44f8be88637 0x1cf40a081150f56 0x1de453e81150ef6 0x103400180350056) (w 0x4543d587750f2a 0x144c28a84930af2 0x1d745f4414189de 0x261c39f80350056)) (q (w 0x14cc2fd80ed026e 0x4540a084af0966 0x50627785150d3a 0x1d5c4a8875304c9) (w 0x124c0a080090002 0x2627785130a2a 0x241c4568bf7112d 0x9962ca80128283))))) (q (q (q (q (w 0x1400980b30011 0x14059827e8013 0x1c0444b40098012 0x12ce5458b7884ff) (w 0x17dc05981151081 0x124c00985790012 0x165427785130a2a 0x9fc2e540098026)) (q (w 0x225c41181b30b1a 0x17d635585e68b97 0x1fea2fbc1b31579 0x6dc1c383d905be) (w 0x20c46878d3d0336 0x321403a47798f42 0x23f442d834f18b6 0x1d62c68779105e))) (q (q (w 0x1d438087a1105d 0x276c48140758b96 0x3ec44b8823111a 0xd3c0d9897e8b97) (w 0x172c5d88825115a 0x17da03ac07501f6 0x228c41d89070bb2 0x2cc07d80750b97)) (q (w 0x165400480050026 0x184c2f340098026 0x17de32f820880eb 0xa1203ac5d500e9) (w 0x541dd4285802a 0x1de600a87fe8777 0x28da3c2c01514d1 0x5452a4795802a)))) (q (q (q (w 0xe6e00a839a8fc3 0xe4a1cbc015072d 0x543314393802a 0x1ff600a8a528cc7) (w 0x21923ffc01515c9 0x544e34817802a 0x215600a8b289083 0x9e200cc0150031)) (q (w 0x544dd4279802a 0xbd600a82f490cb 0x8200ec0150039 0x541b94021802a) (w 0x227e00a8bc286e7 0xbda481c0151871 0x5462e42f7802a 0x254600a8a56924b))) (q (q (w 0x219a4bec01517cd 0x546a84867802a 0x264600a899292ff 0x35324c9c0151511) (w 0x545cf4997802a 0xa9e00a82a69367 0x290a4ddc0151729 0x546c949c7802a)) (q (w 0x5600a8d9493b7 0x261a132c22b04c9 0x20ba4fec11501ce 0x205a501c1b10372) (w 0x322411b48178e16 0x290e00c8828946f 0x2fa2004c22b0011 0x9c0188dc10ba2))))))) (q (q (q (q (q (q (w 0x1cd43ad810b0002 0xe8460d82788217 0x293e33882ce8e6b 0x175c4118ab7105d) (w 0x13bc28980fb0b96 0x1c00282650012 0x1e842e54a538456 0x994277851301f6)) (q (w 0x294c1158007000a 0x20a4072810a94ab 0x15a40aa8081011a 0x294c52a88970366) (w 0x101c2cc859b0f5e 0x13bc289851101f6 0x1c08a80050026 0x42e132822b0012))) (q (q (w 0x20ec451811f0b95 0x8ac1328007000a 0x101c5b28ab68b97 0x20bc2eb8115106e) (w 0x994004800709de 0x4c2cd810b0ae6 0x172c3d085cb0456 0x225c13f8b1e8013)) (q (w 0x142e580091046 0x16132822b000e 0x1fd2004c0210fd1 0x42e00c8021003a) (w 0x247c2ca8b571201 0x1c0098005106a 0x2cc41040058456 0x191c23c4007800a)))) (q (q (q (w 0x14445d180ff080e 0x4e27785170a26 0x290a132c1ab1705 0xcca2b9c021003a) (w 0x17ba2e5c1db03ae 0x290e31481fb0caa 0x294e00c80210fa9 0xfc41f583b91321)) (q (w 0x21544c88ac48773 0x1b821cac3b9072a 0x2f7c69743f1893a 0x1c7c027853294ab) (w 0x68407f87c10292 0xd340034a5789de 0x2542304a5b869e 0x185e30b8d1694d3))) (q (q (w 0x2600c801d0011 0x29f61c4838b0ed5 0x225a4afc1bf12bd 0x2372542c82f020e) (w 0x177a46ec569012e 0x41c4184a898ba2 0xe2c4a74a8d9132 0x2aae0d38bcc9543)) (q (w 0x36252bc10514ad 0x19c0a44abd816a 0x44408e87f8958b 0xb9c17982849593) (w 0x28c0b3828495b3 0x2b961cd817f02f2 0xa12577c1ff1b75 0x34ba579c3c50786))))) (q (q (q (q (w 0x7141ca4b118ba2 0x2232594c3531633 0x145259aca5b06a6 0x13bc52b87c110d6) (w 0x16ec032825494af 0x287c45842558296 0x13bc4b286230812 0x2cee31a846092cb)) (q (w 0x131c2028423012e 0x16e40cd8bcc96c3 0x17025b2c93f01f6 0x1e8443945c1834e) (w 0x2e0e0fb8dba96df 0x11840d184e91005 0x2e7e6d986e6972b 0x2e8e29780570f89))) (q (q (w 0xa9a5d7c2a10dd1 0x4a43fb42a782ca 0x139c5344bbb822e 0x2f0e0b2882894d3) (w 0x2f2627286350d21 0x2f325e5c03508dd 0x7b41904bd39592 0x745294be78716)) (q (w 0x924123846294a7 0x295c57f424787ce 0x61a124c1a10b72 0x1acc46a4a57861a) (w 0x303e311818717d3 0x24cc046808118d5 0x1c08f81bd02a6 0x1d040028873000a)))) (q (q (q (w 0x305e002800710ea 0x30e641284531075 0x123c3e084a908f1 0x4f408285bb16d2) (w 0xfa261dc3f70b2a 0x26441dd83e98e06 0xcc419b830f03ee 0x20944bc883b0742)) (q (w 0x3ec61d881f1046 0x16544948c17000a 0x2f5a4bcc4ef1426 0xb842048a1f1762) (w 0xb86277839f19a2 0x30e417089d51171 0x17440ef85e485c3 0x20c45fb8adf13b6))) (q (q (w 0x295c40f883b1066 0x24424edc39f15de 0x16b62778bd70b5a 0x276c2d687031359) (w 0xe7c1868aef06ea 0x118c04187de8b5b 0x22e44b28a45022e 0x101400285ad104a)) (q (w 0x14942d7856f05c2 0x108c1fb85090d8a 0x16544948a1300ae 0x144c2c285150926) (w 0x305c59a84ef12f2 0x6ac1238d6c85c3 0x223445183a7077e 0x15bc60b8b3505c2)))))) (q (q (q (q (q (w 0x142436285250b5e 0x14542028a130846 0xe62123c4ef12f2 0xcdc4c581f7061a) (w 0x2b4410d8c6485c3 0x86c14242e185c2 0x264407989848733 0x1ecc1d081fd0ff2)) (q (w 0x50440483bf061a 0x21c20a0c85b120e 0x50440b81d717ee 0x50612382e10356) (w 0x2c620b6c3ad02d9 0x502170c8a30e0a 0x2ca20a0cc1706be 0xe1414245ad8e0a))) (q (q (w 0xcfc3ef821b01e6 0x7dc5798015135e 0xc344238dbb1672 0x97200ac3ad02da) (w 0x5445c40f395b2 0x5660b8141166a 0x225c4468b3505c1 0x305c12380151086)) (q (w 0x542e08c16802b 0x91e0de888c8283 0x143a088431249 0x228c00a8247111a) (w 0x15a467240158282 0x91e2b48d068283 0x2343ea81b3054d 0x91e2b4824702aa)))) (q (q (q (w 0x1c0028b6f1115 0x170618689b085c3 0x13bc287840906ed 0x41438f4741800a) (w 0x1d043c947b381fe 0x5b60b6883a8e83 0x295c3c9c9d51231 0x3fc27786471013)) (q (w 0x25e64ea8910902f 0x11e439985d11011 0x5b44bc8105102e 0xfdc2cd859909de) (w 0x11e240bcaa914b6 0x145449f84930e82 0x14cc1fb859b0b32 0x205c170474189de))) (q (q (w 0x13bc299816d0e82 0x1dda3a0c2e1002a 0x1bac35083d306de 0x254c2e887590de2) (w 0x4f44bc8793185a 0x296c296800509de 0xfd44cc436f8266 0xdbc49f85150dd7)) (q (w 0x296c5548a5702da 0xb8400a84ef0e82 0xdbe2cd85990b2a 0x24fc2498595106d) (w 0x14541fa859b0b32 0xdbe1b784ef01f6 0xa9a1b1c1a706c5 0xd8c17042a7803e))))) (q (q (q (q (w 0x2bba3a0c36f06c7 0x242448c8817875a 0x36ec0fb8af29213 0x47c3a04985875a) (w 0x271457f436f86de 0x36346ff83d48e83 0x174437c866913a2 0x1bb410b8ad287ab)) (q (w 0x1a841ea898b876a 0x4dc05f80ed0ba2 0xd8a05fc5850926 0x31c2ed4363823e) (w 0x109441385d1006e 0x1e4c39b89790f52 0x5b452b81050f66 0x15c1fb87971552))) (q (q (w 0x39c07d85110a5e 0x31e49484ef0a2a 0x31a0b6c5d10e65 0xdbc1b182e114b6) (w 0x357400940c7802a 0x20244bc84250ba2 0x15c4fe84ef1552 0x262c2be401381f6)) (q (w 0x143c52d801287ab 0x24a4277852f0066 0xb8407380330e6e 0x14bc02b83f70f2e) (w 0x31c00a892909de 0x295c484401386de 0x20ec40b88308afb 0x193414b47338812)))) (q (q (q (w 0x1a841858bd90fba 0xf343698acd0be6 0x245441b83b50796 0x15f421287330296) (w 0xac2048035005e 0x124c1fb879709de 0x1ea43e7815c805f 0xfdc3cb871f0e6e)) (q (w 0x576277852f00ae 0x13bc297802f05c1 0x24fc249815d06c6 0x541b789290026) (w 0x15ea017ca5b018e 0x20ec52d830d06ea 0x24a40178133105e 0x261a017c36f06c6))) (q (q (w 0xa5e277846f100e 0xaac170c1a10295 0xdd2155c02b0812 0x108c18681cf14b6) (w 0x16bc2b784ef0a5e 0x73e28486c50a4a 0x73c09982ab052d 0x24fc01785af0ade)) (q (w 0xd8c06384050026 0xfdc36285250a12 0x24a4277852f00ae 0x343a009c01506de) (w 0x200a017c89704fe 0x6b401740c794d2 0x228c2ca88970b1a 0x289c3a041cf8026)))))))) (q (q (q (q (q (w 0x303c4af889b112e 0x21cc447813b1382 0x14bc02b8423000a 0x24a428a80e701f6) (w 0x4c0e784ef0a22 0x122c49b802e852f 0x30d401b8a1f005f 0x1ea43e781ad077a)) (q (w 0x4143d988970e6e 0x228c14b88231876 0x223c28a851101ce 0x14bc02b87970026) (w 0x540e7892909de 0x257c5b28896806f 0x1443980fb0a1e 0x18d45ca80be852f))) (q (q (w 0x25c09d80570f2e 0x225c57f87430ec2 0x226c212840511ba 0x223c4948423181e) (w 0x14bc4e08297127e 0xdc002887309de 0x2fe00a8013039e 0x22640ce862f018d)) (q (w 0x57401584090296 0x14bc2028423112e 0x143c099887309de 0x68406840c78926) (w 0x346277852f0492 0x1d6461a83d508f1 0x2fa41a4415d8e26 0x226c36082210c46)))) (q (q (q (w 0x1d541d8815d084a 0x57c3d98423080e 0x15c01987150e8e 0x223c06880c70a26) (w 0x1401b88730a5e 0x2fc411813309de 0x73c3cb89290026 0xbc206415d802a)) (q (w 0x1ecc0d6879f02ba 0x225c06385130066 0x228c05f882301a2 0x24a42978057006e) (w 0x223c00a84ef039e 0x2492009c0050026 0xbe48380158362 0x41c54281ad0635))) (q (q (w 0x3ec4c74037862e 0xd6427780970a2a 0x113418980f2817f 0x18d41108c0f030e) (w 0xde3808036818f 0x13bc28a81071076 0x2fc2ca858d0026 0xc5c542851481e7)) (q (w 0x4c27780bf01e6 0x13542e440bf8b2a 0x3ec12340f38e02 0x21fc0d9851502bb) (w 0x13bc05f883f000e 0x2fe2ca858d000a 0x57e5798a5d0509 0x6c638587011171))))) (q (q (q (q (w 0x73e0d9835919c1 0xfd42cd85991331 0x3ec55542478b2a 0x2fc1ac8247127e) (w 0xa5e12380be8493 0xf14579839b173d 0xaae35586b30692 0x24fa166c3c50599)) (q (w 0x322c417883b006e 0x163400984ef052e 0x144a01bc2490b2a 0x21fc0d9824702ba) (w 0x2fc01b883f000e 0x14277858d0b2a 0x76c0c38862806f 0x41c0808a32817f))) (q (q (w 0x74449485150a5e 0x57601b801309de 0x316c31486510be9 0xd41e58326848f) (w 0x4cc39c846f0296 0x143c1fa84ef034a 0x352a0d2c0570926 0xc6c4e585a10b4e)) (q (w 0x313c38081ad070e 0xfd448a81a51076 0x4c02b85af0926 0xdc49484ef0a5e) (w 0x1ed41608da48493 0x2cc45c582978736 0x18d468785a10b4e 0x22e442381b1035a)))) (q (q (q (w 0x6b40d889508617 0xdd465341b190e2 0x6c438285ad03b6 0xdc124830b06a6) (w 0x95a0d8c1cf02ba 0x303a0e7cdaf041e 0x16ec47f420f8502 0x2494607819b0493)) (q (w 0x274437c4281817e 0xe2c627430b9516 0x124c1fa87ab0616 0x69c4d78bd28617) (w 0xd642c289150762 0x15c212830a8637 0xf2c11082488617 0x1a641d88323067e))) (w 0x12a425886f30df2 0x1e5c18d830b1b9e 0x4ec249850f07ea 0x124c05706b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66526292647977),(3,756688308402839637),(4,138553096519884),(5,436900847075991577),(6,14563614787),(7,436899747228819481),(8,71637415128356456358346950),(9,544993834867269684),(10,1139516820946174105),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,391835709247488007),(23,8265010640915904274528),(27,544993835404157013),(30,1044953874766020741),(40,151043193563002863555249766407),(41,454899300049461268),(58,129757876101316),(67,7084310912915574169664),(77,8412530502476195242009),(86,135252682408099),(89,756671263690891289),(94,999912929481842848),(95,101166412488806),(98,1819515279198765102),(99,1040450823283613858),(101,382843355748802585),(102,7382507579),(104,2150175606767665305966606706483223),(117,9150521906049252991096),(120,14430150804),(121,1139534415682724000),(133,1035947774888738918),(135,981902380337037398),(138,548888),(146,14295441541),(151,224307217989731),(160,1013411081966788743),(174,544993834867269700),(175,999894786331918496),(176,191322204667997),(177,88255274414892394825711620),(181,137453853434003),(182,463926292661289037),(193,122608164176012),(195,127005942497449),(210,1182067457146125530470087672892655177857966103),(216,68008312897813640175607893),(230,1071984270167023791),(231,574473093789347045242760929446),(232,5704802357),(233,15369691349),(234,137451705696443),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(260,810742502202318980),(261,8560257638483614703761),(262,1026915284316102788),(263,1040432680335065220),(266,9335079421529151504532),(267,1324083581899038726),(268,1324114368627269638),(270,1108012515215138985),(276,1035923583082487942),(278,127006345150599),(286,9335178530950610288672),(290,3726625141846561857561),(291,1153060608197296297),(292,20462907543872339425842323088960179739920259522583),(294,1153060608130326709),(295,184665178586120209),(297,454892702778163205),(298,534849946030915780637762986004),(305,436884902009765913),(306,10805051408),(308,436896998047211552),(311,140754200477912),(313,3431436709216217350150),(316,5192923325110599020957758645354656),(317,33551491978487742350098473),(319,1157564204535513140),(320,5132004286710421810513652432486480),(321,123709488234656),(322,102266259734690),(331,77380587552796386581258402),(335,9076843046387410583687),(339,999887088475340947),(341,76473634911117946150715540),(356,1040455223679320279),(358,131406539120800),(359,1071953480082833553),(362,17614360175953655691944139750933315588),(365,139103590449316),(368,436884899660726280),(378,869296994543485073),(379,106115355779234),(389,79328026326274705191299928909964780534110691403169815),(415,12752191654),(419,101167217877125),(432,7121289988698641997972),(435,16711491737),(441,9335097442526072946833),(442,138001058775134),(443,8295720954245783424635853655408644),(448,1108009767241474203),(449,12950091770787864870978),(456,131407076270254),(457,106115557081250),(458,77380587377133458709299360),(459,103915996954786),(460,837764100033667234),(461,139100905914530),(462,8264789916147530276873),(465,140754200363189),(476,77378373745326615426252960),(477,106115691282594),(478,191321466445903),(493,262463238002884740209226858500),(497,14094074003),(500,9334921800491338236080),(503,828755250907390085),(504,1153060609606688973),(505,80273342496835),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(517,1459212463857246212),(518,1459221259950268420),(528,1026937276964839556),(532,1468220762757849094),(533,26391030702085),(544,1035945575865442438),(553,9334921779597931872280),(556,130857387729111),(557,14429618323),(565,981901280825409620),(566,184724061036560),(567,247613700556306142509884555268),(570,32040297616812779986280454),(572,15053020595190753755202),(574,923326993851793540),(575,106115020226720),(576,932334193106534532),(577,436884902143926289),(578,986377388634980484),(579,16712007833),(580,119860593524899),(583,53332622811168),(588,3910998008641085620268),(589,9445872495206566863053),(601,14905464665794807291948),(614,1013431976244543633),(632,53332421550148),(636,633901772974109458407254933664),(643,981902380739747986),(645,139102516584617),(646,118210252128422),(651,454914145603756037),(670,122060287959238),(673,15101255887),(678,1139547611433066680),(690,136904768659609),(697,981897982156111924),(700,52232909922324),(701,139104999973045),(703,887310292400414868),(708,1153060608197394608),(713,1643850149081956356),(726,1139534413736255650),(736,828761848581095557),(741,101167217795220),(745,127008022667411),(748,138550881722392),(754,130298906689572),(763,76473302878739515617616004),(770,1121523314164293729),(771,9335097462319832539309),(775,1071984270166909094),(779,1040457421158686884),(796,6308732987),(801,9445872482560639369376),(802,968375086297063572),(803,1012666085185398941849200246788),(804,8275497973018716158378332622676000),(807,200118431744044),(817,77380550686333686760734924),(822,1648378493358686254),(827,131407076245678),(869,1153058410315129016),(871,140754199969945),(885,3911142140323983638597),(903,1751936540138848260),(904,118761685926023),(905,1769950938648330244),(906,1787965337157812228),(907,3726656680787848798228),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,945855437886095507),(913,9445872502352250314772),(915,3252489),(916,3318025),(917,292763115857453076),(918,8275485592107166030057297901273120),(919,3350799),(922,633901773084789919550507647136),(923,19949416080169151068422148),(924,30225949706249592599814150),(925,9445795942810135167150),(930,139102516584612),(932,141304223498304),(933,490945691066671136),(935,3252517),(936,3285285),(939,391858250309730311),(941,3252519),(942,3285287),(944,3350823),(945,1769972931565568044),(946,1787960941393371154),(947,1783483730447679532),(948,1139536614907191477),(949,1819512527466643500),(950,1842030525603495980),(951,4021732513529488326700),(952,876638),(953,17247526976),(954,14352044320389790793794),(955,1769946542883889170),(956,127006345199788),(957,14499618272979467206722),(958,14794766178158820032578),(960,2150168177918171692144604718940204),(961,140752589594784),(962,8523413691030668935335),(964,3350845),(965,16980222145),(968,3350847),(970,1107986675550929044),(971,6308765755),(972,3252549),(973,17181909161),(974,3318085),(976,16980025497),(978,3252551),(979,3318087),(981,14942340130748496445506),(982,9187550532977523703905),(983,14610298737421724516418),(984,56631627014151),(985,15089819494548301324294),(986,9445872504003465158832),(987,32039854998555396720312336),(990,3285329),(991,3318097),(992,15089828501747556081668),(993,3318109),(994,3136185196506557620230),(995,108099036648620036),(998,80273342496875),(1000,113260906021007),(1002,756685010740740136),(1004,1026900988382969956),(1005,954843394345042004),(1007,864771401797632064),(1008,1153027619828400290),(1009,3285357),(1012,138548264091780),(1015,963850593599782998),(1018,1035908187637710950),(1019,684627416702812184),(1020,1008886589873487968),(1022,9445602261634255175840),(1023,9445602263833815302304),(1038,136904701567160),(1044,810728206269186100),(1051,32040076413534073967444034),(1054,138003005079700),(1056,105015844151461),(1058,123709488275604),(1060,139104932896952),(1061,1108007568822436055),(1063,54429382639636),(1064,968375086901174407),(1066,1139516821281816738),(1068,761196308224704647),(1070,1013427025019568262),(1072,972895730301075622),(1074,9445872479810987868322),(1075,9335065917328412917905),(1077,310765968152494085),(1079,292768063391211537),(1084,486444288650321940),(1091,441403896880578610),(1096,454900949786730537),(1103,633901773749048372429183221922),(1107,62871226962398830050476096),(1114,17614238568164834107961725334996574212),(1118,2150098844208105591415719610859524),(1120,68915560935102388437680265),(1122,1117012568181407864),(1124,71335183677961887726321684),(1126,486444289120182308),(1128,67627347927078),(1129,1044962122311188646),(1130,1044962122311188649),(1132,1116972980930379896),(1140,1013431976244936864),(1147,1148621783367739832355367103673960052270612484),(1153,7859141737249454276770),(1158,968375085693083796),(1162,262472306016578131787755569214),(1166,2048766033420227578026672261546020),(1168,1837521430767157324),(1170,1139516820946174112),(1171,135252682408117),(1172,51682885672982),(1173,779213455983067284),(1174,6308913214),(1175,108313439240333),(1176,382838957232504857),(1177,106115020243097),(1178,1071984270166614182),(1179,1013432525396541492),(1180,51682885394454),(1181,17115798337294675199987862034934972420),(1182,138003206545556),(1184,846776246486589580),(1185,130304208306228),(1186,130306355789908),(1187,1157564209166024768),(1188,140754468921580),(1189,138549270413376),(1190,123707407540377),(1191,262470492037476332793191841836),(1192,1153027619828285600),(1193,60480052568134),(1194,977380083239649332),(1195,119305065365528),(1196,119305065463832),(1197,977380085454241844),(1198,1116981226327769152),(1200,119307280056404),(1201,1139515171947372722),(1202,1428429530982257704834760262896356801562201263748841414662),(1203,1139538264443338948),(1204,977386682524008512),(1205,101715093749800),(1206,101709120864280),(1207,9076843046387410722982),(1208,118210252177586),(1209,127008090284242),(1210,1108009217821393049),(1211,7382745171),(1213,118761551708365),(1214,8043748802220791185540),(1215,9445872513896787853474),(1216,123709488275652),(1217,122060287959175),(1218,1139515721233277090),(1220,104463940657294),(1222,810742502202318997),(1225,9445872506202890772642),(1226,118761551667348),(1227,123709689569415),(1228,32040076413534073967386690),(1229,13429684591007916957716),(1230,140754468774076),(1231,68009936495060140531450004),(1232,103366442524819),(1233,959370087072440467),(1234,125908377288852),(1235,968383332164452484),(1236,135252279705663),(1237,7895891064022731325464),(1239,104465954054279),(1240,6789217068525546537093),(1241,1139540459775164578),(1242,1153045214564909263),(1243,1153027620096901280),(1244,109407715909714),(1245,981897982156251301),(1246,972895729361166471),(1247,84122639433780),(1248,101715093651496),(1249,70126110225840184721842312),(1251,1121500772364001442),(1252,101715094102056),(1253,140754468577468),(1254,119307280253014),(1255,1108004270019068039),(1256,33551491928950896100589612),(1257,1071984270166769830),(1258,139100570427540),(1259,104465954103465),(1260,139102516609205),(1262,1108004270018969779),(1263,101166412488840),(1264,140754468438125),(1265,9334921799391558049952),(1266,123709555400902),(1267,6510305342),(1268,626467785988668793330532401328),(1269,6308741171),(1270,46733808001044),(1271,131407076188334),(1272,9445804950007913750725),(1273,8560118007651766665352),(1274,9445872504002324045993),(1275,51682885484566),(1276,118209849475238),(1277,14429913251),(1278,108099036849946628),(1279,454892702778204165),(1280,14497259653),(1281,106113677393944),(1282,136901613223960),(1283,454896551270432809),(1284,972878685320454277),(1285,1008928926440472731),(1286,8265105224756295368846),(1287,1044961022799683748),(1288,9076816018191502762162),(1289,53332153090118),(1290,45633759518740),(1291,274854729019115366590001463342),(1292,2251609940124593083105291987853375),(1293,123709958054101),(1294,436884902143983641),(1295,1182079707477549035912689670677829907248103428),(1296,2150190453584585897409895756611588),(1297,8744801644812892143752),(1298,454892702644117542),(1300,436900846270783557),(1301,262473514794756239832709087236),(1302,101167217803412),(1303,137453853434066),(1304,9335097462319832735940),(1306,463926291520200745),(1307,855785087021907976),(1308,1126026915603955899),(1309,71335183677961888196108370),(1310,614088385079247600375594942600),(1311,139100570427539),(1312,136904768684201),(1313,125907236135081),(1314,139100570427525),(1315,1153058410315186401),(1316,1153058410315186389),(1317,109407917236306),(1318,454892702174330888),(1319,1040428282691240081),(1320,486444289657053225),(1321,981897982156013608),(1322,10847149439983603220503),(1323,127005942522025),(1324,1153058409375654072),(1325,833265444986740821),(1327,184665178586136593),(1328,9076816018191838306482),(1329,36876148667408660526800940),(1330,67077122302031),(1331,103366442524836),(1333,12818792558),(1334,125906430894253),(1335,463893304023654407),(1336,382843355278901268),(1337,936845489248239752),(1338,828761849185280148),(1339,382835108740366361),(1340,8707709976289488437393),(1341,846764700809175173),(1342,14905446628856040955950),(1343,136901815607460),(1344,16711663797),(1345,9335097462319832473764),(1346,8264952076524132671509),(1347,67076719566910),(1348,56631627382820),(1349,1819512527936544812),(1350,8412526029114077519893),(1351,1139540460714180702),(1352,1121513967375269952),(1353,114905475432480),(1354,1026917481862799460),(1355,1121531562716471480),(1356,1139547610291798184),(1357,1116968032187777040),(1358,238708374114467845),(1359,103364831641747),(1360,17614096554156082120668584884350394414),(1361,7674624745369370738828),(1362,125908578640005),(1363,963862685744357416),(1366,1745043),(1367,120409141018772),(1368,104464343261326),(1369,1153058410315186329),(1370,3910998007541573992492),(1371,9335079445719279796372),(1372,136904768684185),(1373,292766963879641105),(1374,6494042131851214160008),(1375,118761550553109),(1376,8560262142083107856517),(1377,216195324518277137),(1378,144128933447737351),(1379,1121523864994226360),(1380,1008890439170834528),(1381,7674633757517434462344),(1382,7382720599),(1383,118761685827731),(1385,60480052568102),(1386,2150175606767775954911349197504528),(1387,1107994922089595015),(1388,102266461036706),(1389,12818563123),(1390,127005942497455),(1391,1139516820744937641),(1392,117112082432069),(1393,1153045214162165920),(1394,9334836216703376064657),(1395,9445746394417134698656),(1396,9445746394417134690464),(1397,14905446628855839596585),(1398,532369834048249402894339637383),(1399,125906699329705),(1400,1062963875027189829),(1401,12819202210),(1402,1126004373065261234),(1403,7859258812692656046116),(1404,1153060609606852796),(1405,9076843046387410083975),(1406,8412562073858579103892),(1407,123314344747336099095494722),(1408,1153060608197435573),(1409,1107986675349397639),(1410,127005942497415),(1411,9445872506202756776100),(1412,999903582626250897),(1413,936845490254913671),(1414,8449437547608159715461),(1415,135252279730351),(1416,10847149441632870662150),(1417,127006345199797),(1418,12349390911),(1419,12348547111),(1421,846767450393575557),(1422,56631627399206),(1423,17181712537),(1424,1071978770998018193),(1425,1040455223477338247),(1426,6494006103054195196039),(1427,127558718603469),(1429,9076870068535266418886),(1430,12953518246),(1431,16711950520),(1433,125355601207437),(1435,118211795779732),(1436,846777897163571333),(1437,936857587298934920),(1438,262473817100029646078455365636),(1439,90716488089668),(1440,382843355748802580),(1441,77380587534761645697310888),(1442,91812442480676),(1443,91820294275113),(1444,67076719501344),(1445,792721505079361671),(1446,7822234720708013883476),(1447,139104060145843),(1448,1130538760897487046),(1449,414377896640176147),(1450,3910984495093021786156),(1451,16980385945),(1452,16980336855),(1453,968373436022988947),(1454,14429888659),(1455,3173137230899041058820),(1456,761192455101538373),(1457,14429986997),(1459,1004420928095387712),(1460,53332421550112),(1461,140754467790909),(1462,7181475876),(1464,1837529677708247086),(1465,7859141737249454194841),(1466,140754468438203),(1467,25389877416323669033009156),(1468,7382483003),(1469,67076719501374),(1470,1026918033095172228),(1471,135252883783861),(1472,32039965719555534293139522),(1473,103366241132713),(1474,932341890627543180),(1475,118761551708341),(1476,1117015317564457080),(1477,981897982156210240),(1478,936845490254913669),(1479,139103590686901),(1480,6494033124651959386247),(1481,25389877416324768745963524),(1483,135254830145749),(1484,118761551708181),(1485,1108013067185963183),(1486,118761685901510),(1488,8187682863),(1489,232759024658543926704322306069),(1490,6308634671),(1491,13503471579949890650158),(1492,16040583290),(1493,9335115467920235790484),(1494,4021795574921199894572),(1495,1153060608666869925),(1496,139101174407316),(1497,81915763957768),(1498,103366241058964),(1499,127008023109777),(1500,16040018014),(1501,815235105438089240),(1502,108312969494662),(1503,32038895664264827462058000),(1504,486444287844851717),(1505,810733154071511092),(1506,127558852591791),(1507,3099395315889445421062),(1508,1153052361591488681),(1509,2028451434957370807081445693210630),(1510,828755250907390100),(1511,1824002384541089808),(1512,1026940575633997924),(1514,454889953395154949),(1516,32038858743756181790359570),(1517,1139542110049312935),(1518,118211795894468),(1519,56631425687559),(1520,56631627227183),(1521,382828510462550021),(1522,59380540940324),(1523,454899300049502253),(1525,463924644199129120),(1526,1040450275608494216),(1527,139104060448961),(1528,1459212464192790532),(1529,15503909077),(1530,59380540940356),(1532,118210453553333),(1533,454899299512557576),(1534,136354073288824),(1535,55531578957860),(1536,17614157431096058850378155918396276740),(1537,77380587624850132395589752),(1538,117112082825397),(1539,1153060608197230779),(1540,12818792542),(1541,53332488609824),(1542,140754468831293),(1543,127006882070697),(1544,14942340134597927993410),(1545,14610298741271156064322),(1546,1108013067185807526),(1548,436899746557460497),(1549,103366442524835),(1550,74357498236003469619675302),(1551,106115221594275),(1552,7674633752568625479820),(1553,8560262142083711697029),(1554,1044953874564259973),(1555,5132058759699407531524040141357188),(1556,1319612968828518444),(1557,1139510223473770644),(1559,140754200363177),(1560,7969952822025031950483),(1561,139105000005820),(1562,30830486412040401280090116),(1563,936844940499099788),(1565,262472607989742586864230129685),(1566,135804183290004),(1567,3800484178484821090336),(1568,1468220762757849127),(1569,8560081976655523119113),(1570,56631426162767),(1571,9445795942808658747537),(1572,292766964148076561),(1573,75318694191124),(1574,959375034069352613),(1575,1886474563802689492889026456379398),(1576,140754200207544),(1577,1153045214162182304),(1578,8191282198221545406598),(1579,9445872504002324045969),(1580,139105000063201),(1581,140754468946149),(1583,756689958543065128),(1584,9445777926760882086064),(1585,1801498680323637266),(1587,104465954103431),(1588,7785255666367503343748),(1590,140754468692149),(1591,91816603738182),(1592,120410819035284),(1593,1044961022799421613),(1594,140754200355000),(1595,756688860038086696),(1596,16980582581),(1597,1062977070912282788),(1598,1153058410315161784),(1599,56631426015279),(1600,1153060606586691772),(1601,815243901531111464),(1602,140754468380845),(1603,140752589668565),(1604,12752191527),(1605,414377900465627161),(1606,269901457557125374614260187202),(1607,9187523510828929777860),(1608,25390246427772384673071110),(1609,1121531562716487864),(1610,136904567349432),(1611,125909182619858),(1614,1031425481885761669),(1615,140752589611168),(1616,423386199231766547),(1617,15101239489),(1618,118761551708293),(1619,140754468946113),(1620,1013428675763445908),(1622,72241878047170970334658756),(1623,140752589668567),(1625,1139534415682338961),(1626,8560118005452407775367),(1627,9076870068535266394319),(1628,6510272579),(1629,1071984270166999255),(1631,135255165436070),(1632,71335183677961894102401192),(1633,972865490711117957),(1634,55529833930793),(1635,1031443076219551892),(1636,70126147096801536703266948),(1638,9445872482560236658841),(1641,959382182707110036),(1642,972878685924491417),(1643,136904097587413),(1645,1153058409375654104),(1649,140754200355032),(1650,972878685320454279),(1651,136904768757975),(1652,1139538264443338916),(1653,140752589668568),(1654,71335183677961894706487477),(1655,1153045214162190431),(1657,81917643235378),(1658,117111143178393),(1659,14430150861),(1660,118761551708313),(1661,14430150809),(1662,1044953874698895496),(1663,77380587521264590978752660),(1664,584377824689863841435209760933),(1665,118761685901447),(1666,139104999669869),(1668,15101255815),(1670,1013431976446238880),(1671,140752589668512),(1672,9445795942808658911401),(1673,7969952822014024818696),(1674,118761551200403),(1676,1013428677374501024),(1678,10773348927599706152964),(1679,8560262142083242205337),(1680,123709958062288),(1682,923334691372802184),(1684,1153051262549876912),(1685,9445795942808591663279),(1686,135251876954175),(1687,10847149439983603220486),(1688,1013411081496985736),(1690,1044953874564677768),(1691,135254628827351),(1692,127008962560169),(1693,1044958823105200264),(1694,139103590686908),(1695,118210252030003),(1698,959367887847833764),(1699,16980476097),(1701,981897982155882520),(1706,828750302635262097),(1707,1468229559052197894),(1708,53332153114646),(1711,1639365796277354564),(1712,959366238378991749),(1713,1639365795270721604),(1714,12349464742),(1715,12349464745),(1716,981897982155816976),(1717,1567303803656110161),(1718,12953395366),(1719,118761685950597),(1721,292766964148019217),(1722,382838957635182617),(1723,124808865546388),(1724,1139547610493419735),(1725,7859069662060277170216),(1726,8560118009301034016903),(1727,141303956013140),(1728,16980582569),(1729,2251602512182125906907287949582373),(1730,1116976830227726456),(1731,262471399174598938578800705602),(1732,262463237744553761983627837444),(1733,17614096561584327188230061121174118446),(1735,8412679160296561352741),(1736,13429693611951067070505),(1739,1071984268623061157),(1740,19948751844240868136501252),(1741,32038674249289998237229062),(1743,16711868585),(1744,436899197473169440),(1745,1008926177124515936),(1746,1153060608801571021),(1747,122060287959187),(1750,454892702778335252),(1752,140754468831411),(1753,130303739035796),(1754,135252078354585),(1755,116011430297753),(1759,1648378493358686257),(1760,454917444138770437),(1761,463926292795170823),(1765,7969952807730373984409),(1767,262474119257666047147430658054),(1768,1112492474403037317),(1770,972878685320454291),(1771,215426957340324857445020123140),(1773,129757741859012),(1774,382835107062530056),(1775,1108007568553951385),(1776,65289336792998573841121414),(1777,127006345150630),(1780,549493036447842323),(1781,828750302635163781),(1783,972883633122779284),(1785,9076770979996205637767),(1788,7342691439533838475398),(1789,1108009218291196114),(1790,1108009218291196083),(1791,55531914371117),(1793,15089914069593136472110),(1795,2150190453584401461496005454520324),(1797,855787843787800717),(1799,891803995416363143),(1800,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2671530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303c45880151231 0x333205fc359017e 0xf0c420431b8e06 0x26bc65a8d7d06c7) (w 0x474088848506df 0x134426d8bcd1716 0x18d42dd84610336 0x108c20288ad16c2)) (q (w 0xf561ac809713be 0x249402181110fd1 0x131c2dd819b179a 0x18d412f8d7d08c2) (w 0x20dc04b835905fa 0x97e1ac809713be 0xf5412f8585005d 0x2fc212809713be))) (q (q (w 0xd6424983f5080a 0x24a429782490846 0x57401b801309de 0x69448a402f8362) (w 0x2fe24983f5105e 0x16ec37c83cb189d 0xc2c6e784a90962 0x2fc2c280d1034b)) (q (w 0x15c24983f50f2e 0x2fe49484ef0a5e 0x275c42a82fd07d1 0x22b4068c353077e) (w 0xa02124c85b120e 0x373c45889190952 0x254402425f8846 0x259412a8a3d033e)))) (q (q (q (w 0x1b142928509104a 0x15c21183f5080a 0x95649484ef0a5e 0x1944008819b1525) (w 0x207c6a38635124a 0x31fc1db40119076 0x29dc34e830713d6 0x1e440088a1f006a)) (q (w 0x303c12f842515fe 0x161412a805707ea 0x13bc29784230492 0x14942b780bf1252) (w 0xbc0d885090d8a 0xdc0ae850f0926 0x9541a980050026 0x15bc249850f000a))) (q (q (w 0x161428486c50a4a 0x4c0ae80bf0492 0x4601b81b1005e 0x124c1fa87970349) (w 0x24a2017c0570b0a 0x144c64580371746 0x46009801109de 0x140038b571115)) (q (w 0x1f1428940bf8022 0xc8c14781f2834b 0x21d44b580148363 0x2cc0ae888b005e) (w 0x24a42978007107e 0x13bc05f887f006e 0x69400280110026 0x14bc02b80b30026))))) (q (q (q (q (w 0xdc008892909de 0x4617b83ec800f 0x85c2fe8a571225 0x18f41368c630eba) (w 0x4e44e88850c7e 0x3943e681290b81 0x242c69c8912802b 0x14cc5b68423084e)) (q (w 0x1d44000813503e2 0x22141338c630026 0x26bc4a68835002a 0x1bd42ca83b11202) (w 0x18f432084ef0de6 0x227452d8005110a 0x17f44894013800e 0x18fc31e82110442))) (q (q (w 0x190458a86f4802b 0x1444280150c7a 0x1f3c0b0402f800e 0x233c0a3802b06ee) (w 0x17ec3608912806f 0xec401b852d0692 0x54182863d0dea 0x20d408385151916)) (q (w 0xbc1a988b31392 0x221431f84ef0d42 0x1c3208013000a 0x18f432086f30b2a) (w 0xb8c1c94005800e 0x1b32003c3b90ffa 0x4e35e86370ace 0xbe0df856b02ad)))) (q (q (q (w 0x14ba01bc9d51245 0x2ce27789291876 0x2e0a01bc005006d 0x2fe1e28af3072e) (w 0x4a446c821f067e 0x144368037022e 0xd140ec80be806f 0xdc35e830d1502)) (q (w 0x2fe383879a806f 0x1af431080c70d99 0x22846c088a282bb 0x2a0a01bc037000a) (w 0xd34450416183f6 0xde002803706b6 0x300a0d2c6710c15 0x23120f8c6d70b4e))) (q (q (w 0x7c468742498b4e 0x248c1d6857b0e02 0x101c41b41f1835a 0x97e2d380f284ab) (w 0x316a03dc07b1721 0x18a42f442678e02 0x197c14242818ca2 0x47c1cb83368617)) (q (w 0x1bd4332860a86ef 0xc3c0fb82848773 0x1ea187c331066e 0x102428a407b85e2) (w 0x36842ca8587143e 0x2232178c1a109de 0x71400343d5874e 0x194c20885ee800f)))))) (q (q (q (q (q (w 0x12c6002892287d3 0x4e258835b0026 0x290c0fd845713e5 0x80420c85ee89ab) (w 0x59446c42018c5e 0x15ee01a8b408ad7 0x17aa2becaf3138d 0xf1c38645c18d4a)) (q (w 0x2b5c1ff45f58026 0xd9e1b385f48c9b 0xbc60a2813505e1 0x16e40d08037020e) (w 0x5742ca89190e67 0x68448888db10e2 0x4c48383671076 0x15f2009c5f506b6))) (q (q (w 0x29041ad887109aa 0x22e42fa80130c5a 0xd22009c4b10e12 0x136c3494367878a) (w 0x1e1a9800689ab 0x4e25880130f35 0x15f60d085950e65 0xfbc088836f11b1)) (q (w 0x18d400281a7179a 0x7ca1b7c0051072 0x17d619183250716 0x95628a82550a25) (w 0x1441c835906dd 0x18b661481f286df 0xdc08384ef04a9 0x14544cc85128e67)))) (q (q (q (w 0xdbc08388d709de 0x142cc859b006e 0x144c20488b48e83 0x1d023a1c4ef0a2a) (w 0x1f0449047418b2a 0x13bc28a85130812 0x24a412a8469020e 0x9562778037020e)) (q (w 0x1c6c0298a8b0ded 0x41c27785150812 0x95436981350266 0x241212ac0371252) (w 0x1d1e00280130e02 0x1be23a8c1070e85 0xe243aac76b0cd6 0x41c02983231516))) (q (q (w 0x13bc28a84090e36 0x5143a881350266 0x1d043a381070342 0xdc00288d706de) (w 0x88456d83488ea3 0xc142be89170d82 0x1d043a388d70ea2 0x22da3a0c00506de)) (q (w 0x21b4009874101a2 0x6840a240d1800a 0x86c1a44741820e 0x2bcc4d986a50d66) (w 0x14542028a430bce 0x21b427786290ca2 0x4d409987388e8f 0x1d1a39cc8d70296))))) (q (q (q (q (w 0xdbc068890f020e 0x3460028013006e 0x33ac62985a11189 0x166c2cc87328e8f) (w 0x1cce002836f11ae 0x18d446282971395 0x21b412f8d0f0b42 0x1ccc12a4297835a)) (q (w 0x956002836f11ae 0xa12399c06d1539 0xd243598313034a 0x264a0d2c6c115e6) (w 0x245c11081a50cb2 0x235c00986350afa 0x1412a80d110da 0x34414b425586de))) (q (q (w 0xa5e00289050026 0x15f65a08bcb064d 0x144c28a85870e71 0x1d040d0810709de) (w 0xdbc0028255052e 0xa3c55a4037806e 0xe5214bc36d04ab 0x22dc43683530356)) (q (w 0x4c00280d1006e 0x34437d801281a3 0x5761ad815c86df 0x227a39cc16502f5) (w 0x34210ec21d0736 0x1e6a3a0c36f0f36 0x75c140436f86de 0x1d465dc87ac8503)))) (q (q (q (w 0x29423aec2d10475 0x2aca3c9c6e90c96 0x1b223cdc6b90c3e 0x1af43d4c3570c62) (w 0x20941ae86ce8f8b 0x297a367c6fb0f8a 0x67c12747c5833e 0x1ea637f87a8900f)) (q (w 0xc9a404c61f148d 0xd5c3654817870e 0x1af43d446cb8dfe 0x129c4e58b8a904f) (w 0x24a445286d70e86 0x205c37281070b2a 0x41c1b7887503ce 0x2a62367c8270d9e))) (q (q (w 0x22bc1b78837862e 0xdbe37d88270d9e 0x1b3e1938b6b10f1 0x22b44a3856704dd) (w 0x291a1b7c82706de 0x31e444648dd8c56 0xdbe35e882706de 0x1af41b787a91165)) (q (w 0x1ea657a828486df 0xe6c413c2250349 0x245604a8aca9213 0x1a42490c56d1041) (w 0x19bc344493f8cde 0x270c21b88d8928f 0x53c08e81510222 0x257e58d85ea929b))))))) (q (q (q (q (q (q (w 0x23644b2c08d1bd5 0xcfc1a18227062a 0x4744af49798d82 0x2040a9495f8832) (w 0x179c2fb85ea930f 0x106410385ea8bef 0x104469489ba9317 0x17a42f386d705ee)) (q (w 0x194457c8c070d56 0x264636c81d4931f 0x266643683dd05ee 0x26da4d6c9e110f1) (w 0x8943d449b78356 0xfb23d4c6c10692 0x26dc0d583bf1332 0x189c4c7499986de))) (q (q (w 0x26de56f83ba931f 0x16224ccc7031331 0xe9c4cc458989ca 0x744184846e9333) (w 0x461dd801088df 0x26624ddc3bf0159 0x86c0e74999800a 0x301c17b41cf86a6)) (q (w 0x27162088a309387 0x1a3249fc4d1127d 0x1445b49c785ce 0xa121b7c36f1332) (w 0x10bc44f499996ea 0x1b9443686d7118a 0xa124e4c6c11396 0x1eb4338866f0912)))) (q (q (q (w 0x196435586d70db2 0x276e37486e50cae 0x227c36b842f1b45 0x10be42d86570dca) (w 0x272c6d184d1128d 0x276c21786e30dae 0x10be4e486b91012 0xa1244fcaf30f51)) (q (w 0x2e6c37489478cb2 0x272637286ab0db2 0xe6a217c61b085d 0x210c48449db844a) (w 0x24261c38245075e 0x274a4efc1e7102d 0xe6c33882251496 0x24244ac881f13e7))) (q (q (w 0x186c277879b19b6 0xe6c1d788268f37 0x1e6c50fc86d1213 0x217c484479b8c36) (w 0x10be30d842f0f36 0x102438d8a8b0ea9 0x4d409987430a2a 0x6840a2838b0712)) (q (w 0x246c2778107048a 0x1ea23a1c59511ae 0x89419c82850db2 0x1bec4368af3034a) (w 0x69c57989788eab 0x1d0c41c875510da 0xdbc4878701120a 0x2ac46247558df6))))) (q (q (q (q (w 0x1e6e0bc817f02d2 0x19bc346829d02fd 0x19640d3879b09a2 0xdbc30d87431072) (w 0x89c65f860c853b 0xa744a68d85086e 0x20e428486c10eaa 0x243c38089050e86)) (q (w 0x228437d836f0c36 0x1bec50f842f0df6 0x32da14ec61b085e 0xaf4345442f8cde) (w 0x7560ea82848e87 0xd2416382bd0d21 0x26b23aac28515e6 0x2f9441947a9820e))) (q (q (w 0x1d523d4c1e70f52 0x217c5e8890989a2 0x1abc36b86d90f52 0x1b9432586590cae) (w 0x1af4364835d0dd2 0x1ea614e86310df6 0x16544218a930ea9 0x1b6437486590342)) (q (w 0x159c44b86e50d5e 0x1af436486c7140a 0x1d5631886fb06de 0x1d524a6c4d10ae5) (w 0x192c37047558f52 0x1d0a3d4c1e717ca 0x1abc36f8349058e 0xe6c1d78af30f52)))) (q (q (q (w 0x1b241ae8833103e 0xe1c12286bd0df6 0x4cc2be46df8c62 0x20c45468d59026a) (w 0x231c31886c906ba 0xe1c37d84ef0dbe 0x41c4ef457d8d7a 0x1b7c2b388fc8dbf)) (q (w 0x1af42be826f12b2 0x15f63aa86fb053a 0x4cc2c38dc111ed 0x5146d085b9026a) (w 0x165405986df8ba2 0x28142b388970342 0xdbc35e86c90d8e 0x18c4447889d0df6))) (q (q (w 0xa742be88991136 0x1d0e18483248afb 0x10241c5838905aa 0xb562e881e70bbe) (w 0x2f923aacbdf13f9 0x23de0f387a993c2 0x41c4accb1f1071 0x1c6c5758a2492f3)) (q (w 0xe2409a81331442 0x68412281450716 0x17440f385df0812 0x27862c28bac935b) (w 0x13bc509805705a9 0x26b40f3832706de 0xb562ca892906de 0x1d5608487551251)))))) (q (q (q (q (q (w 0x24142ca82d5020e 0x174446b891b0e02 0xb5412287549253 0x174446b891b0b2a) (w 0x2bcc6444245870e 0x277c47b42d5846a 0x243c14e89171252 0x24144bc857d1142)) (q (w 0x228449488f7048a 0xa742be8917121e 0x114414c8692848b 0x18942f38cc10bd2) (w 0x114654c8244853b 0xa6666082990bd1 0x15f666086ab18b5 0x23223aac6d70dcd))) (q (q (w 0x189c32886e70d56 0x4ec1b483429193 0x5a45fe48f7878e 0xb1416389890d1a) (w 0x20e41a48929857a 0x1a943598af311ee 0x23241d7839b1982 0x189c436865109de)) (q (w 0x20403148c986de 0x5940cb83fd0676 0x24ac25f84c30982 0x257c3cd857f1b2e) (w 0x21b466085e70bd2 0x1d545fe81a70c4e 0xaf434644c38ca2 0x1e6e33286f88aff)))) (q (q (q (w 0x130c47bc6ab0dcd 0x41c41c80fb0ca2 0xaaa261c8a11192 0x330457986a51252) (w 0x69c26183af0736 0x232407d81071072 0x2284313886d0ca2 0x294a122c24508a2)) (q (w 0x1abc36b86d91212 0x114632b8659107e 0x2c08381a105e1 0x209c441400b86de) (w 0x1144372839b0016 0x21dc41f88850cb2 0x2e6c005888285e3 0x1b8437486ab0736))) (q (q (w 0x1b1c4908aa705e2 0x20fc44285250d7a 0x21cc31886fb10ee 0x1af4363400b9102) (w 0xbc631886fb0ace 0xbc443f8a990015 0xa12005c2451112 0x91635586d91736)) (q (w 0x1e02228caf3032d 0x184c63d44c38b0a 0x134e26980da9193 0x1d4635586d10ea1) (w 0x1732484c3871121 0x1ae44044921835a 0x133c2d385c29013 0x24ae57987789253))))) (q (q (q (q (w 0xdd24afc4c90b75 0x6740a543758d5e 0x29f24d6c07312f3 0x1b6418549df8e36) (w 0x197c57981d48617 0x197437041d58dce 0x237635e88dc940b 0x24da50fc06b0291)) (q (w 0x253a510c5c715c6 0xc2c3744a27860e 0xd9a185c39b0dca 0x2ebc5414367844a) (w 0xa842f64a318cbe 0x137405284a49467 0x29ea51ec65d0822 0x1b041b34a43823a))) (q (q (w 0x3dc2c0850686cf 0x160635783668a0f 0xc4c51c85070709 0x141e2028b40870b) (w 0x3582164c54f0591 0x151c6b74a39861a 0xfa631383e8948f 0x1ed2139c49304e5)) (q (w 0x77414047b58e02 0x162638085888503 0x10ba52bc6c11735 0xa343b7442f8c36) (w 0x296e35f8c1c8edf 0xe5252ec3f71869 0x306c187439586a6 0x172e2e58794861f)))) (q (q (q (w 0x27a21fac3f51455 0x1dc453147958b12 0xaae35282aa93d3 0x314210ec61d0439) (w 0x2c041264a2b8dfa 0x1ee0d4807a849b 0x752153c111054d 0x77415541d58736)) (q (w 0x153635c854c8557 0x2d0a52fc6fd1011 0x31e40054a63875a 0x29ee2d085c294d3) (w 0x1b9437486d9128d 0x1a42541c39b128f 0x1dc2546c4d10ce6 0xa12554c7410b2a))) (q (q (w 0x75435586d902c2 0x2aa448087409557 0x1d0437e8c2e8e83 0x55a3a0ca690c6e) (w 0x2aa60d38ce51592 0x1b2a559ccad0d11 0x1abc1a446cb8d7a 0x16841244ac98d46)) (q (w 0xdbc01b800a8493 0x1d52565c7411236 0x119a568cbfd0d06 0x14542028ad11896) (w 0xd9c30d83ad1506 0x235c27786df122e 0x2b2c186831710da 0x1d041b781a10b2a)))))))) (q (q (q (q (q (q (q (w 0x2b24163857e89df 0x1b643038af3050a 0x1d545fe86e70d56 0x2b2c3a0886d075a) (w 0x13bc48786270ca2 0x149441c856f0e82 0x13be3a089050a12 0x2b2a2bfc62712cd)) (q (w 0xdc44446df8f42 0xdbc48d86df09de 0x7c456540378e82 0x57a01bc741006e) (w 0xc920f8caf31612 0xd54492436f83ca 0x1064315846289df 0xb6431c8b548dbf))) (q (q (w 0x68450e83d305a6 0xdc05988389597 0x2a059c5951236 0x29a448280b30f42) (w 0x134e05b84d28167 0x2ada568c1ad0b91 0x2c059803701f6 0x6b412485c88017)) (q (w 0x2bcc12480bc956f 0x1ba432e88c5035a 0x228413a83ad18da 0xdc41c81070616) (w 0x2c534886d0166 0x29a44ac80b28017 0x2cc380800b0276 0xde27489148017)))) (q (q (q (w 0xc3a059c6fb19c5 0xe6c4e540bd875a 0x246c068800a861f 0x29ec5e8400b8e82) (w 0x1d062678d1881a3 0x30ca005c0050015 0x1b0430383ad048a 0x1acc1a146078baa)) (q (w 0x340446449158d4a 0x10dc1ff49598baa 0xd241d886f894d3 0x274c359866515af) (w 0x1b0450984230c1a 0x2eec4ea4adb8b2a 0x26661d6899895bf 0x7401080190805))) (q (q (w 0x2c0635586e495f3 0x23aa584c59b14b9 0x2a0c37d86791756 0x1b044e44b158736) (w 0x1d5420788c49633 0x10bc3048b150cf2 0x292c37d88eb0736 0x2c52b839b1632)) (q (w 0x196444f4a4b8d82 0x1964495489f8dc6 0x227c37d83690dce 0x2c545e2839a962b) (w 0x1aac3598a130846 0x2922525c3c71496 0x24144708b158df6 0x22246d6890e963f))))) (q (q (q (q (w 0x36b443d4b299142 0x1b1c4aa856111c6 0x27ce4f98b1892ab 0x1aac58cc39b0dcd) (w 0x274c30686710cf2 0x4ac46c8227086e 0x1bec30d86c10232 0x21b458a87da9663)) (q (w 0x186c00f80170036 0x186c36089f3166b 0x255459449f38016 0x186c36089f30d3e) (w 0x205c4e449558016 0x2284444890f03ce 0x2cd44aa8b1f14be 0x2556005861b0d82))) (q (q (w 0x23ac59a8b311495 0x186c3608701163e 0x27ce4aa86fb0016 0x1bec4f9869f1651) (w 0xe243b7495592aa 0x1bcc5a48a1893e7 0x79c3674a19925a 0x292e09981448d9f)) (q (w 0x14c19381ef1179 0x14ba594c3b5163f 0x1e9c3d58d570aea 0x15d409a85309663) (w 0xf4a59ac7ab1662 0x2a2c1eb4b439516 0x23ac52f88e096c3 0x866026821894bf)))) (q (q (q (w 0xa725b2c6d70dc1 0x175405986fb0ca2 0x10544b3429d92aa 0x23ac4b3c5d50c2a) (w 0x10c2914b6b8016 0x1054507855b0bee 0x34f25b7c5d50c2a 0x2dd6309865112b2)) (q (w 0xa764aa829d16d5 0x22a437f835714b1 0x255608c8d148dff 0x296611384371c21) (w 0x187c0058b150dfd 0x28aa37fc29d0d72 0x223444b8a2b86ae 0x19c43484b159126))) (q (q (w 0x2dae1b9830110aa 0x16ec26388071032 0x2e0e2ca886d0c36 0x20641df83010c85) (w 0x20e45c1819b033e 0x10c58d46439112 0x185420a8a0f0bee 0x1c0c3214b838baa)) (q (w 0x190e37f829d116e 0x1c144ae8ae30e8d 0x21923a3c8b7120a 0xe9c174c3ed05d2) (w 0x24142ad874692bb 0x1bfc321800b11d6 0x8c4193429d853a 0x195c244464387b2)))))) (q (q (q (q (q (w 0x1b0430d89c9085e 0x1b9436b86e91602 0x1d1e2ca83748dff 0x52c32183870dca) (w 0x13a462b892a9723 0x186c42188071006 0xaa43704b919722 0x20fc49587470dca)) (q (w 0x1b141e383691722 0x186c5b54b91853a 0x175430a8a3096d7 0xda436788af1256) (w 0x28c6362888d108e 0xc8c34886991771 0x186c37f838707ca 0x1d1c1d286e487cb))) (q (q (w 0x16541df83e50ef2 0x210c5b5880287cb 0x16542dd84c707ca 0xa745c88a31100e) (w 0xe94413885487cb 0x20fc43a861b0dfe 0x35921f2cb9107ca 0x6845184827844a)) (q (w 0xefc4ae880a96d7 0xbac1f64b9190a6 0x378a5cac3a71506 0x1b941128b9b8d5e) (w 0xe9c432c3ed10ca 0xe9c5c1885e973f 0x2e445cf88430d9e 0x66c5b5800b077e)))) (q (q (q (w 0xefc4ae4b6b833e 0x2dac41f88751002 0xf940cf81a10336 0x196437343e5853a) (w 0xd0c1d786af12bb 0x1b141b486c10ef2 0x24ac1cd895c96d7 0x76c0ec83449707)) (q (w 0x2e7e3a38b829723 0x223c446871b1685 0xe1c5a1c323113a 0xc1435786590dce) (w 0x2e8e14386c10686 0xe1c5a18699150d 0xec43a386590dce 0xb449582871746))) (q (q (w 0x2e44099814b00e2 0xa743628369028a 0xb4c5b0402d8d82 0x1cac38d864314fa) (w 0x24ac13a8b9e950f 0xda4016883f1687 0x16ea016c29d0d8a 0x1c0c0164b6184d2)) (q (w 0xda45a1402d87ca 0x2d0e0d086c5108e 0x2d0a5d1c3050691 0xa741f2802d0e06) (w 0xf963818874805b 0xc9c46481e71061 0x196437383870542 0xb4c25687808543))))) (q (q (q (q (w 0xec41eb89e70df2 0x16ec24782a10ef2 0x20d408a85950e8e 0xa8641088250e56) (w 0x5fc0958a590fed 0x1fec05183af155a 0xa840cd81a31256 0x2094005882b103e)) (q (w 0xa86362882306d2 0xc8c1dd82251745 0x1b041c383a510aa 0x197c11282848e8f) (w 0x21e41d888310692 0x1b4436c864b0dee 0x208437286e90d5e 0x1d1c2ca86c1103e))) (q (q (w 0xa844118703103e 0x1e12016c02d053a 0x1ab435783450cb2 0x1b0458086e50dd2) (w 0x28c432183870543 0x190e362814b06d2 0x26a23bcc6590dd1 0xe1c15483d31b62)) (q (w 0x190c43a892b0ef2 0x1b1436083691722 0x24044618a868c87 0x13323bcc7010e92) (w 0x1c43bc44cd835a 0x190c0a581350266 0x1de4380887e8ef3 0x190e14e802d0c86)))) (q (q (q (w 0x200c0db827f1441 0x225c2ad814b00e6 0x2c321889310e6 0xd12321c145005a) (w 0xe1c191830513b6 0xda43608b910542 0x1c0447042a18d8a 0x1aac3428afa8ef3)) (q (w 0xbe43fc80d901be 0x5ec09581891706 0x28c1d7827502fe 0x203c4958b6b155a) (w 0x1b0436283691722 0x1d240cd819d0e02 0x2c01682a10ef2 0x20a2150c29d0c86))) (q (q (w 0x28c0bf812b14b2 0x24ac4018aad075e 0xa84449888d033a 0x1b141b4800b1722) (w 0x1b04321819b053a 0x190e56e839a8543 0xc2449c8b090a65 0x2e4449546858d3e)) (q (w 0x4ac0bf47798d82 0x2dc0cb4785813a 0x2dd4471492b8b4e 0x2ab43c287f893b7) (w 0x175430a8a0e8f0b 0x65c25b80e09443 0x1c0c4324a31816e 0x216c1508747077e))))))) (q (q (q (q (q (q (w 0x52a543c02d112e 0x2a1c0cd81b5073a 0xe7601682a110fe 0x1b9443281d91591) (w 0x2a1e0ec834890cb 0x1c141df83a710c9 0xa86150839d0372 0xa121cecb6f1061)) (q (w 0x21e4418865f15ba 0x1b9432586af0db2 0x219640f88210dd2 0x20ac19381e70739) (w 0x208c016882f0016 0x21921cec2a11042 0xda41ce83870e02 0xb441788230d8a))) (q (q (w 0x172214ec29d0542 0x184425e84b51406 0xa146a582250cea 0x21e4418865f0cba) (w 0x1b9432586d90dae 0x208441186e91602 0x20bc40f87050d82 0xb4150829d074e)) (q (w 0xa763108c2e805b 0x27d2150c2bf0509 0xe7611081a509ca 0x1ab436b897b1189) (w 0x18860958520897b 0xc5446a8ca514d1 0x95a33ac6b30d6a 0xf841dd86e3054a)))) (q (q (q (w 0xd4c0c3833f0d5e 0x2a820c3c3950442 0x24b41918b49076a 0x123c34f869709ea) (w 0xf862ca8adb0f2e 0xf640a582d11885 0x2b6c1fc83e08dc7 0x8840d085950ee2)) (q (w 0x2b245d4860a87c3 0x196437386ab0da2 0x884432c6c1034a 0x293a1f0c3e110b6) (w 0x216c407839b05fe 0x77c37181a1033a 0x8841f08387064e 0x1a5c27a8a1887c3))) (q (q (w 0x6842ca848f15b6 0xf8444e888f112e 0xf8601682210be2 0x1994371c9350691) (w 0x1a5c49686f30762 0x1a5e360859515b6 0xb411083e1115a 0x11ac2d08d0e87c3)) (q (w 0x1aac0ee897e91ab 0xd241b383b10772 0xc1434c82210d82 0x1c0437f83870646) (w 0x1c04421839c8773 0xe761f0802d0772 0x1c044c9865711a9 0x2c7a1dcc1ad10a6))))) (q (q (q (q (w 0xf2c58f43e194fa 0x7b445e4935876a 0x188c1ce497f864e 0x1d1c0c3439d805a) (w 0x1a5c44b41878e06 0x188c2d68221030e 0x1b041ce83531376 0xac2ef4187805a)) (q (w 0x25ec3568c58873b 0x1c043c147478cae 0x264e005882b0336 0x156c33a8d2d07a5) (w 0x1c0430e89c9070e 0x20ac11086c1103e 0xb40c389930016 0x1a5a33ac187104a))) (q (q (w 0xc8a311c2210c46 0x188c4174993860e 0x35b40c3802d0cea 0x2a7a016c02d0442) (w 0x46446c41878232 0xc9c14483d88ceb 0x187c54b49c98716 0x286651088309407)) (q (w 0x295c3588cd31aed 0x1b0430e821d1506 0x30245cd421d90b6 0x6b43c14a218da2) (w 0xb407d821d149f 0x23360f388cc843b 0x122400e802107f9 0x2a0a20dc41f0836)))) (q (q (q (w 0x209c541441f844a 0x8741b48a4f10b6 0x6b412f83b8843b 0x36c432143b98016) (w 0x97c46a86571396 0x214c0d683b906d2 0x876005821d11c2 0xebc3bc43b98c46)) (q (w 0x107a321ca210dca 0x1654321841f83b2 0x87610e83b906d2 0xee61fb83f90a5d) (w 0x187443283af0349 0x1e121fcc85b0442 0x6a43bc8a59075e 0x4d44ef4643901e))) (q (q (w 0xf5c1ec8149076a 0x190c03982df033a 0x24041fc836910fe 0x1d2438088c311c2) (w 0xb407e81030016 0x8945cf43f9843a 0x186c34b81d90c87 0xfe61fc862306d2)) (q (w 0x1bfe1fc83a70dfd 0x36cc49783bb05d1 0x14c2174c3a702fe 0x1c0c37f478589da) (w 0x1ad41b346ff87f2 0x235609a8a1e904f 0x2b2c1d88643067d 0x1654311836910e6)))))) (q (q (q (q (q (w 0x2274446821d04fe 0x20f210ec6ff1086 0x7145f786e505d2 0xba607d83a70e0a) (w 0x190e00588431126 0xe9c372841f1441 0x1c0c32188970b2a 0x87601686ff043a)) (q (w 0x190e36b84fd145d 0x2ce10e85610165 0x227a37fc00b14bd 0x1d4411283390736) (w 0x186437d854d0d2e 0x214c37f8595043a 0x874362800b0166 0xf4c1d98aea8167))) (q (q (w 0x13d4298421d87b2 0x1d022a6c5990673 0x13f4207801d035a 0x156c42e851d0a46) (w 0x20bc40f802d01f6 0x1bfe00580b31056 0x45438787310219 0x1cc61e08b94821b)) (q (w 0x1d460ef81e71431 0x2cc242ec1a915c9 0x8cc2648a7d00d2 0x123c2dd83b507b2) (w 0x68c24182df0b72 0x1c0c412885d0ff6 0x207c08a85f1083e 0x20843a88595106a)))) (q (q (q (w 0x844005882b0c46 0x3ec30d8697044a 0x1bfc0598823005a 0x27f427b8530805b) (w 0x2c406d410d821a 0x1bfe27f852081b7 0xb23a8c00b12c1 0x2824107489f96ae)) (q (w 0x2a0a063c359018e 0xa12107c6e50b02 0x1040538521104e 0x160625085208083) (w 0x1b9c21e86ad1b46 0xaac340867b0c22 0x1043fc822710ca 0x5e40b38169041e))) (q (q (w 0xe1c0908aad02fe 0x2332020c6c110b6 0x316c37088fd0c96 0x224407d8ae0841f) (w 0x1d4401642ab8d9e 0x23f40f385dc887b 0xc9a2eec64b0ca2 0x18460f38891157e)) (q (w 0x2e6233dc87f11fa 0x77c37383270d5a 0x194430988c912b2 0x31c21e80410cf6) (w 0x2dc2020c02d10b6 0x69c020443d8eda 0x6f42774041805a 0x1b6432c801089df))))) (q (q (q (q (w 0x102008c6e50dd2 0x227c44b4041913e 0x5a423540418082 0x1b3c07d817904be) (w 0xe1c4ce89cb11c6 0x1a1233dc7010016 0xc9c019875713fa 0x281c0f388910d3e)) (q (w 0x31c43d867b13b6 0x214c016813b0be2 0x2c020889311c2 0x104470802d037e) (w 0xc245e340418016 0x6ac00840c7864e 0x13b434d8af68023 0x63c5058196837f))) (q (q (w 0x4233dc0b51462 0x1a8c6534011874e 0x1d4634f8a128d0b 0x106a413c6311491) (w 0x91e62d82470dae 0x83e15586ad041d 0x192c290840514a1 0xe1c37286e90d5a)) (q (w 0x1b3c07d820f10cb 0x1a742f28c58841f 0x79c1558a070d5a 0xaae36780fb10ca) (w 0x179629080fb0e45 0x21962f6898d0a41 0x227e5e882ab14a5 0x42466c855128d)))) (q (q (q (w 0x34ac142492f90b6 0x1aac36c816115b2 0x1cc24a3c6290ca2 0x73a4acc8cd0372) (w 0x233413a82fd0c6a 0xd4c34289ba92c3 0xe841af832e8d0b 0x2e2a197c1d703b6)) (q (w 0x156c2728a7b0e8e 0x169c0d680f2931b 0x251e4a3824693b7 0x33b24efc55b1369) (w 0x21244ce8a990d56 0x2126312865118b6 0x744fec4890801 0x255455286ad140a))) (q (q (w 0x2662502c41b0a36 0x2ec2624a0b990a 0x2bac3ab871a9433 0x1a7c18383090066) (w 0x2db45038891064e 0x217c0084a1f83ce 0x2f9c6cd4a21915e 0x29263d8869f1463)) (q (w 0x21ca52fc20f10fd 0x210c0084a69849a 0x2a7e12688969533 0x2262550c2d307ad) (w 0x13fc6344abf849a 0x42565c51d02aa 0x1e4a56dc875107e 0x1e4e005848f178e))))))))) (q (q (q (q (q (q (q (q (w 0x39c3c98bc71211 0x3ec0df85310eae 0x79c005848f0d9e 0x158c0928aca8f27) (w 0x66c39888cc824b 0x207c2b18dee8e63 0x6fc298813d0e62 0x66c0f386cf01f6)) (q (w 0x2092398c5950f26 0x6fc298813d024a 0x66c0f386cf01f6 0x16543c98731108e) (w 0x1cc6126888c837f 0x2b6c0df824d1531 0x288456d81bf0e62 0x6fc52f88fc837f))) (q (q (w 0x4920dfc1bf153e 0xc745f24731834e 0xc761ec8b1f0ede 0xc741c383190f51) (w 0x284c29886a100ae 0x2fac6c384f50da6 0x1dc465c800b0ba2 0x123c2dc85bb0f2e)) (q (w 0x107c34b47a98b2a 0x1ea444149098c36 0x20fc54182af1212 0x288609081248f53) (w 0x1ea40cd81a11042 0xf3c50f47a9907e 0x10ae215810c943f 0x10ac6d6893513d5)))) (q (q (q (w 0x287c512823b009a 0x1ea40f387930342 0x16543b88cb90016 0x1ea60388bfa8f27) (w 0x2fea49acbd90e6e 0x2f6439b81e3073a 0x226c2e886a101da 0xed402b824d1212)) (q (w 0x1b4c4f38a130a62 0x123c1348d8709ea 0x32e400585bb0b72 0x29a42ca87970ee2) (w 0x26fc09249098f26 0x68412688431046 0x2c3c989090336 0x28844184125837e))) (q (q (w 0x1e4e42f819b0342 0x2042484c1a71441 0xe1c54a83d905be 0xdd419f86e5057a) (w 0xec4556890906d2 0x9a46c38a8313ce 0xc5c2dc85bb091e 0x242c1e386c50016)) (q (w 0x1e4c44088c710be 0x6fc0928abf0b2a 0x21fc1078a9e824b 0x24fa092c12511fa) (w 0xed455041bf8c36 0x1ab420a85e4841f 0x189c2be493f98b6 0x267432883a1074a))))) (q (q (q (q (w 0xe841d6888c8743 0xe86092899d127e 0xf6426382d10d1d 0x12dc0cb457d8b76) (w 0xaf41a444bb8976 0x287c543830a943f 0x15f40cd84bb0d1e 0x1bdc37983b10cca)) (q (w 0x36c42f2841b0b2a 0x1b4435686a30ca2 0x26741c38c5b0dae 0x208c4ad8cf88977) (w 0x1bcc332857d0342 0x316c36886ad0ca2 0x12ec2ca899d070e 0x4941d0824d0016))) (q (q (w 0x12ee17682848743 0xe8454f893f0249 0xe8610c8234824b 0x4f401987570f8d) (w 0xc9c34f83091272 0x15f644881e7140e 0x24221eac3ad07a9 0x1943ae45e5908e)) (q (w 0x2a2c1348bce8ebb 0xb7c1e985bb091e 0x1f1e2ca83d905b2 0xf962d783e50249) (w 0x11b249fc83f1211 0x1efc38d87338e66 0x279c1da81a114fa 0x1efe27a85310266)))) (q (q (q (w 0x8345f2802514b9 0x2ed4143828f052a 0x1efc4398b55025a 0x1e5c4428877070e) (w 0xed40d085bb04d2 0x4cc509805713ce 0x208444084f50a62 0x220c6488bf492b7)) (q (w 0xc5c58f80b3027e 0x68444288770016 0xac52e4a1f9042 0x77c2f08be51922) (w 0x21cc1d6812d176a 0x256c1ec876f143e 0x15c4f383b50f2e 0x13d429881331426))) (q (q (w 0x123c2dd82691b0e 0xf9400788850342 0x1494553800b10ee 0x24fe49f88211102) (w 0x16bc09287030bc9 0x224413983268bcb 0x103c252427383ce 0x2f045c5864b12b7)) (q (w 0x60440384c516ee 0x5fc0be818304ca 0x22340968bb51666 0x287e41288af07aa) (w 0xe1c1ba8d0517c9 0x9cc510c3691162 0x287c18b81e707f2 0x199421180570266)))))) (q (q (q (q (q (w 0x13d45668a130a62 0x131c1348b810ae2 0x2c24785b90b76 0x179441285950d8a) (w 0x24fc3b988b3115e 0x9a62d781250e06 0xf54446812d15f9 0x15f40598a2084e7)) (q (w 0x66c139831703ce 0x16542f2882504d2 0x4943628703115e 0x2242059c93f0b5e) (w 0x31e0f38a07018e 0x254a134c0711539 0x1342154273884a 0x79c4cd8a250476))) (q (q (w 0x16dc0d187b687ab 0x2cc0058b810b72 0x10ae09d811507f3 0x1fcc11a87610431) (w 0x27a433681e317f6 0x3b40f487368433 0x17442fc86a1046a 0xf341e5857d0432)) (q (w 0xed4298852f00ae 0xf2413d8b3083d3 0x16e41da87c714fa 0x210c39842198b76) (w 0xf264df87a104f7 0x279c56681e90432 0x14c402b87970da6 0x2c21584f50a5e)))) (q (q (q (w 0x4ec08a893f0166 0x1a542e889e8879b 0x124c2ed842b83c6 0x178224bc49717fe) (w 0x124424685db0856 0x2cc1e684970b6e 0xf221e6c771127e 0x1f0c3f18aeb07aa)) (q (w 0x2c2db858b0f96 0x11a43b8813b127e 0x2cc1e6879708e2 0x12b44bb8a128793) (w 0x16541e683c90952 0x1dc41dc83f88793 0x1bdc3cb81e8879b 0x16ec2db85770de6))) (q (q (w 0x256a1eac4f50772 0x6042628d4b0cae 0x2ccc0bf818302fa 0x208c09683ad176a) (w 0x279c56686650432 0x108c2b887710772 0x13d4297853100ae 0x24fc1e483d5098e)) (q (w 0x2b0a0c0c3cd0166 0x2cd406243f985be 0x86449a86a10ba2 0x1e5c4f38acd041e) (w 0x16e42bb81810266 0x14c402b87710772 0xf341ea84f50a5e 0x2b32062c93f0166))))) (q (q (q (q (w 0x1e5c36989e703d2 0x2cc1e684f5018a 0x2d84062c3b9127e 0x7a609682148303) (w 0xb4419866704e5 0x6040cd81a103d2 0x3161e480b3018a 0x208c248848d14a1)) (q (w 0x68424b81e90b6e 0x314234848f0336 0x16541e4893f0166 0x31442f8908818b) (w 0x8562ca8b608303 0x4d40d087bf0f8d 0x8662ca84f50a62 0x6a40ef83f91021))) (q (q (w 0x4b41d681e9176a 0x16ec5c082191132 0x8542ca800b0b72 0x231c0c088310342) (w 0x31449f80b31216 0x6043c9848e8303 0x2ce06280b30b2a 0x3162d787030249)) (q (w 0x1a3423081df0eb9 0x108c20a862705b6 0x13d4566852f0cca 0x16e42dd84c71b0e) (w 0x1dcc459859516c2 0x49400587030ca2 0x6061f280b30b5e 0x86637982bb0cd9)))) (q (q (q (w 0x10542b181210a45 0x6042ca848e8243 0x9ce18481368303 0x30da1e4c1210165) (w 0x35dc0ea86e702e6 0x189c27485e70d56 0x1054423865103ab 0x314412819f100a)) (q (w 0x6040cd80b30792 0x2c5b08b80818b 0x6063b883b9091e 0xcb40a583271045) (w 0x19437380fb070e 0x11840ef86ab1aee 0x105431382db0bce 0x60427a852f0846))) (q (q (w 0x16ec26385b90ca2 0x6062ca83c90166 0x7521e6c2ed0cf5 0x207c0cd8651082a) (w 0xf240d081a30ff6 0x2ce06281810166 0xc6a062c34f0b95 0x360a0c0c0b306ca)) (q (w 0x14bc4a985df09ea 0x22c421184050ba2 0x18d4311846508ce 0x4544578969012e) (w 0x16ec263848f0276 0xc1c679815883ab 0x25a40ea80970c72 0x11b20eac22b12d6))))))) (q (q (q (q (q (q (w 0x1d8c3de8a7d1892 0xc6e39e873f0e3a 0x272435085f313d1 0xc6c09b80e701da) (w 0x14c429783b500ae 0x13d436989e7159a 0x4540ea87971702 0x16ec5b087710276)) (q (w 0x9ea076c48f0b72 0x3b44e089bf13b2 0x604059822b0016 0xd642b18cd481db) (w 0x3b605980ed0336 0x3b20c0c7031a21 0x12e412340ed8242 0x1c0c17e81810d16))) (q (q (w 0x3b20c0c6510c52 0x3f438f40ed8b2a 0x1c0c00841d58206 0x91e6ff8d728023) (w 0x18d446689f5039d 0x6060c0870305fa 0xc5c0e7c5bb098e 0x2cc4128595103e)) (q (w 0x26bc3fb427b81da 0x114c4db8a390236 0x25b4412881f1046 0xd9607680b30456) (w 0xd9413d819b1249 0x2cc115896d104a 0x118213dc0ed103e 0x1a821b2c62f082a)))) (q (q (q (w 0x17cc02b831b04e6 0x2b34298852f076a 0x361c27a857713ce 0x123c2dc85bb022a) (w 0xb4419879716c2 0x3b441a800b062e 0x142c059427384f6 0x9ce07682731046)) (q (w 0xc6e34d85270bf5 0x432139c59504e5 0xf2c19183210062 0x14d44fb84270063) (w 0x146442e410d9272 0xdc274846108ca 0x207c2118635012a 0x24b45ef80308793))) (q (q (w 0xc6086869f0d36 0x20cc01883c90a5d 0x2cc005802d1046 0x9cc0d187fb0336) (w 0x142c2ca80ed04f6 0x40c6cc40318166 0x14c40a2814909ee 0x43629a84270772)) (q (w 0x51427a81031801 0x123c2dc83b90a62 0x1c4c3de873284e7 0xc1c1db878d0f1e) (w 0x17cc09a81330d42 0x2b34298852f0576 0x361c27a857713ce 0x16ec2dc848f16c2))))) (q (q (q (q (w 0xc400583b90ee2 0x210c0e780b284f7 0x6020e7c27b111a 0x131c05988b110c6) (w 0x73c076802d0b76 0x132402782728303 0x16ec08681490a6a 0x13d45f58d86821b)) (q (w 0x13c6eb41cf8d36 0x5142988535004e 0xe72013c3b90292 0x357a0f7ca9d03de) (w 0x1c7c3cf87e717e2 0x1c6a139c5d103de 0x30c545827b953a 0xb4454a88111ae6))) (q (q (w 0x279c3df8aad07b2 0xaee3b885bb0772 0x94412086a5197d 0x10541b285ef0bce) (w 0x131c31a82bb0ca2 0x361c211813504e6 0x2cc115810d0266 0x16ec24787710772)) (q (w 0x2c21280310b72 0xee400581cf0a5e 0x1dc42dc85bb091e 0x37fc6b9846c821b) (w 0x1a843b28bd90f76 0x250c4e38aaa839f 0x73a120c8431132 0x199412084f50ba2)))) (q (q (q (w 0x15dc4f38acd076a 0x16ec26386351b0e 0x4cc3cb82150b72 0xee4247800b004e) (w 0x6040598771021a 0xed433640278062 0x1fc46c389e7159a 0x9c4898215166a)) (q (w 0xee42dd85b9091e 0xb4018800b0302 0x213c52a402781da 0x52c29687c10052) (w 0x191a076c761028a 0x3b6076810301fa 0x2cc2858595004d 0xd4c1d389e2804f))) (q (q (w 0x66c01b410d8336 0x1ec34189b2806f 0x4643ef8087114e 0xdc5728a830256) (w 0x434423880505fe 0x67c0d0819b0166 0x179a013c031004e 0x105416d40319aee)) (q (w 0x21e00c8400806f 0x1a9448a823f0691 0x3ec40b40b38d66 0x4363558d770dce) (w 0x60645782ab1119 0x1bd20e7c7010499 0x1b4438c83b50cd2 0xe2c6c886e70fba)))))) (q (q (q (q (q (w 0x125406383870712 0x28d46e185dd17ca 0x240400585d103ce 0x77c0864241804e) (w 0x189c16d82738bce 0x90447e8651082a 0x4943a4887f112e 0x29d46264125804e)) (q (w 0xd3c0938b7319ea 0x189c0184127861a 0x3242018c651082a 0x177c0cd8be5092a) (w 0x23f40f481df0ba2 0xeb40968031176a 0x906013882f0016 0x4b40d4803103d1))) (q (q (w 0x21fc1208073101e 0xda018c027105e 0x370c53788fd03be 0x21fc4178031004e) (w 0x23fc0928127004e 0x1c040c04031804e 0x200c1558810806f 0x28cc43241258e02)) (q (w 0x6060dc8874824f 0x1e0c0c081b9006d 0x2aca01bc0310e02 0x60632884150c4e) (w 0x13940c0824d006d 0x149401887010ab6 0x316432b889e806f 0xda41ba892914f6)))) (q (q (q (w 0x156c36288730366 0x321c2c6878309ca 0xd0a0d9c3c70e02 0x33fc35186af029a) (w 0xf5c1c383b10dca 0x71c09282df07b2 0x4920a6c19b0e02 0xe1c1ec82df0386)) (q (w 0x5341b483750dca 0x1e0c0cd86c50366 0xf1c3808c870b1a 0x5362ad8746824b) (w 0x4920d9ca7b1a95 0x13940c08037049a 0x149401887010ab6 0xde01f82088063))) (q (q (w 0x9c4568749125d 0x1d244ed898c807f 0xc5c4b04125804e 0xcbc42141818d0a) (w 0xfc018818112b2 0xfa0c0c0270e92 0x1c4a092c181024a 0x85c35087590612)) (q (w 0x24220c0cc7f0dde 0x90601381c790b6 0x71e01381c7105d 0x156c27289290365) (w 0x71c5ab8701029a 0x13a46b9880e8367 0x1c6c2308a8b14fa 0x14bc3d881330846))))) (q (q (q (q (w 0xed448088c30a62 0x254c2138180838f 0x230c0e386f115a6 0x13b431042ab8ba2) (w 0x9404784170556 0x28c2155c22b0c6a 0x254c37984270d32 0xaee1da83b315a6)) (q (w 0x17e429a8a490a5d 0xe7607e8a4a865f 0x203c0ce81ef0e36 0x2ab43fc821f1c1e) (w 0x10140e343c99186 0x7b4081869f0bbe 0xf2454583e117ce 0x109c21186351186))) (q (q (w 0xed415d832f0bfe 0x174411589010766 0x115c37f87f8838f 0x40c02943c98106) (w 0xc6c21381811b36 0x17443788ad312a6 0x25e20c0c3b50766 0x2541e4880f01f6)) (q (w 0xaac0c081c700ca 0xc6e11589011186 0x1fe44eb811b0179 0x2f61a68a39135e) (w 0x203c27f819d1a25 0x19404180950ff2 0x604155831b038e 0x225c11588c31202)))) (q (q (q (w 0x46e01383b1017a 0x2f9c3d881331b11 0x1e5c4f589f70cd2 0x136c00c41818df2) (w 0x1ec449d41c789a2 0x71c23084230a66 0x942e884ed09fa 0x105c0958521082e)) (q (w 0xaae31a822b011e 0x6064f589ff0301 0x74076848b08f1 0x18c40780bb033a) (w 0x230c21185271c1e 0x134450c40ed9202 0x1dec2458da30862 0x254c69786650eb2))) (q (q (w 0x166c2cc864301da 0x20c10f81810b1a 0xaac55687f90092 0x174448088c30456) (w 0x2f2076c11b004e 0x225a05ec85b130a 0x9c47e80bd01da 0x13dc5f383da817b)) (q (w 0xc72076c5311272 0x4f42ef8be5092a 0x2a2c53e83e103da 0x4cc295871b0d42) (w 0xcbc2ff842701da 0x17443b882bb0dda 0xee2076c3b50766 0x36272800d19de)))))))) (q (q (q (q (q (q (w 0x66c1dc81ef01d9 0x174464387830b1a 0x46e3b8818081db 0xc7c35085290289) (w 0x1b9448e86d10632 0xf4c5f083870712 0x35a209ec5d107ae 0x3cc2e484df0c86)) (q (w 0x4f40cd819d1966 0x46c2c6859b0b32 0x1c0400680ed0e02 0x12244eb8998801b) (w 0x24dc49485a1069a 0x5342728c8713ea 0xec4380855b0c6a 0x19941688bc881db))) (q (q (w 0x16340cd86f907ae 0x340768c870f06 0xc405e87010456 0x342006c1250366) (w 0x156c0a684e51252 0xc405e800d0e02 0x14d2006c1250366 0x328205ec135084e)) (q (w 0x251c13340d189ee 0x17ba076c7010502 0x194431785e70166 0x10543178aab078a) (w 0x34076802710b6 0x1c04527400d8062 0x36006802711fe 0x32018cdff16a9)))) (q (q (q (w 0x203a020c0270082 0x1d140d481df07f2 0x904417802d03d2 0xfc013800d10fe) (w 0x9c2858040804f 0x32013c041039e 0x1f32006c02712ce 0x9e00e80190042)) (q (w 0x1f34053811d02fd 0xb1402f839b02be 0x2aea01fc1a710d2 0x1ad46ef40418346) (w 0x65c0b2803f0a1a 0x16341d881a70326 0x190448f87710dea 0x17f201fc6c30c7a))) (q (q (w 0x239a053c63f0c7a 0x3b607d8107108a 0x23d208dc65117dd 0x19bc59541258a86) (w 0x6062198912827b 0x16741db87910fad 0x11dc136827108e6 0x8943808a0a8367)) (q (w 0x21a437a83b10692 0xc34361863d0c82 0x844535850c839f 0x19040e78913014e) (w 0xd0a0e7c30d0c7a 0xda438086511b62 0x18ec11588791216 0x7a61e3889d0d8a))))) (q (q (q (q (w 0x7be47a86c31bf9 0x22140f780150691 0x1dc41d881b303d2 0x73c44e80ed0dea) (w 0x16bc361863d0c82 0x247c47a803f106a 0x14041f8802681db 0x112429d40278d5a)) (q (w 0x1bf42e186c7004e 0x247c076891b0aa2 0x169447a86c3024a 0x26a437a402791ea) (w 0x3b6361863d0c82 0x84405386071225 0x26c48f86270692 0x1bd41a683b1110a))) (q (q (w 0x18f4320886901da 0x20d418688f50d86 0x29c0c041259202 0xcfc35a82110a8a) (w 0x1bd41d886c301da 0x1dc42c6863d0c82 0x111c04f80e2814f 0x1f3417a8285089a)) (q (w 0xc5418985450a7e 0x27e36188690d6a 0xd24114861506e5 0x2c405a8855013e) (w 0x29c1b481b5032e 0x21e440a890b123e 0x21a431d8885100e 0x190437a83b10d8a)))) (q (q (q (w 0x2e5c47381070c7a 0x22743b8858d0d86 0x13cc5af409f906a 0xc1419286a10052) (w 0x52c02580150a1a 0xd4c45981a1028a 0x1bd41d888cf0c7e 0x239c083863d0c82)) (q (w 0x1dc42c686c3172e 0x49404f8835113a 0x23d401f80271202 0x244c2118602802b) (w 0x1ad410882210a8a 0x27c00a80ed067e 0x1bd41d886c30c7e 0x1dc42c6863d0c82))) (q (q (w 0x9c480803f024a 0x2854289401591ea 0xfe31e8952804f 0x18ac36386fb123d) (w 0x1554361803f1216 0xfe21989130846 0x51204fc58d0a79 0x27c3b840a7820e)) (q (w 0x5448d8555007e 0x19dc6cb401591ea 0xfe13a847b09b6 0x2bd2076c707120d) (w 0x22aa092c6a30d52 0xd220c0c8a9001a 0x2c44a406180c2 0x2c3ed41b39126)))))) (q (q (q (q (q (w 0x6c42b81cf801a 0x329a0f4c01f002e 0x2fba0f7c7050dae 0x23940f38be50c96) (w 0xe541a582788483 0x2c5400688a084e3 0x1c1465342799126 0x21ec12088e28503)) (q (w 0x9c413c802d072a 0x16bc1e387050236 0x156c62984bc8237 0xa0408d800d0d96) (w 0x28ac436411b8e0a 0x46a120c853001a 0x298a08dc241038a 0x906382834b0ed2))) (q (q (w 0x1222138c42d0a75 0xe9c0e28c8118a6 0x215c42985471302 0x2b3c1fe42798e0a) (w 0x291c67b871112fa 0x7bc27d85471302 0x23c417486ce8503 0x1c14140889510fa)) (q (w 0x11ac2d180f28503 0x2fbc0e2817f0946 0x1c1436780fb074e 0x237c43d889311c6) (w 0x46c12082790502 0xe9401b40f383de 0x197425286e9160e 0xde38284d90822)))) (q (q (q (w 0x11ac140c5a31369 0x7bc2a78705006e 0x3cc08d824111be 0x28142d1853e806f) (w 0xaae36184fb0a8e 0x277a15dc19b0295 0x49a174c7050b4e 0x1b8437486ab0d5a)) (q (w 0xba420d810f0cba 0x90407980370556 0xde08d81ef0e0a 0x46c0f782790b59) (w 0x27ec2d64037806e 0x234437a40f386a6 0x3cc42b80068237 0x1e01b800b0e0a))) (q (q (w 0x3ec0838bb11129 0x66c12740f38016 0x1da44338735101a 0x21f442b87050696) (w 0x2c41680f3000e 0x24ac0874127806e 0x2fbc32f865d0776 0x203442b81cb03de)) (q (w 0x20b4079814b00e6 0xdc005800710fa 0x72c36788f08397 0x3cc003887d0e0a) (w 0x2c0938895105a 0xe9c27c41cb806e 0x21e4478865f0776 0x66c44a887d10ae))))) (q (q (q (w 0x49c5f7864b0396 0x1c005882d01e6 0x9c2003c705006e 0x100201bc5a30a9e) (w 0xdc4c18da7007a 0x1b0c2a784cf085a 0x153c57440378b46 0x10042d2853a81e7)) (q (w 0x74010801912fa 0x71457180f30912 0x153c36181ef0e0a 0x1b0c2a04007800e) (w 0x11ac005810f01e7 0xff41ff84010a36 0x314c24480210032 0x1c142b4814115c6))) (w 0x1c1aa81c903de 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,16980385985),(4,138553096519884),(5,16979255381),(6,139102516093015),(7,436899747228819481),(8,16980123810),(9,1135000021944164437),(10,876630),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,414377898989232148),(22,1139537711398584407),(23,1121520014622662804),(24,32040260903476864938836014),(27,1044958823038181538),(30,1044953874766020741),(31,1044961571145883813),(32,436884902009708561),(40,151043193563002863555249766407),(41,454899300049461268),(48,1107994922492248199),(58,129757876101316),(61,95119098388615),(67,65894242622850079749456006),(77,8412530502476195242009),(79,118761685827679),(83,382835107532316694),(86,135252682408099),(89,124807321821349),(94,463922444504342535),(95,16711950505),(98,135252078174356),(99,30528476340580330452099078),(101,382843355748802585),(102,7382507579),(104,51682885181459),(109,7674566190327542120583),(117,9150521906049252991096),(118,141304157642848),(120,14430150804),(121,118761685926086),(133,1035947774888738918),(134,76473265976262312763760676),(135,981902380337037398),(138,548888),(141,60480052248614),(144,15369674905),(146,135802438254779),(151,224307217989731),(158,9076843046387611984070),(166,139103322153165),(174,136904701190306),(175,999894786331918496),(176,9335097462319832473769),(177,88255274414892394825711620),(181,137453853434003),(182,463926292661289037),(192,9335016377178527531072),(193,122608164176012),(195,117110606135443),(210,1044962118687047842),(216,722987208043732520057752944644),(217,1139528367697461300),(223,140752992198832),(227,14631444613),(230,1071984270167023791),(231,9334710100518767632471),(232,5704802357),(233,15369691349),(234,15089733919008555704326),(244,139102583545977),(248,999893686149185681),(249,10773348923201055662084),(250,10773348927599370608644),(256,129757741392005),(260,810742502202318980),(261,8560257638483614703761),(262,1026915284316102788),(263,35737282355232),(266,53332153065504),(267,1324083581899038726),(268,13503566157191332872255),(270,14905446628855973748768),(276,1035923583082487942),(278,127006345150599),(286,9335178530950610288672),(290,76473819464163364680597666),(291,3726683691389959741457),(292,1117016417612955768),(294,140754468642997),(295,184665178586120209),(297,454892702778163205),(298,3910998007541573992485),(303,139103322103968),(305,436884902009765913),(306,10805051408),(307,139105000005857),(308,238713322386694149),(311,140754200477912),(313,626468995062080373847307362357),(317,1002751381052680664796064972806),(319,1157564204535513140),(320,1153045214162247887),(321,123709488234656),(322,102266259734690),(331,3910998008641286946853),(332,71335183677961894102442152),(334,140754200354985),(335,9076843046387410583687),(336,860289795288826018),(339,122056529354899),(349,88512363921416),(356,127008694296791),(358,131406539120800),(359,1071953480082833553),(362,6789176527324686131236),(365,139103590449316),(368,436884899660726280),(376,16980582625),(379,106115355779234),(389,1153060608197116066),(391,1153060606586503330),(412,51683154124822),(415,12752191654),(419,101167217877125),(432,7121289988698641997972),(433,12819243173),(434,8449568166842102784136),(435,15503605935),(439,238718270792957957),(442,16845832286),(443,6789217066326187851929),(448,1108009767241474203),(449,12950091770787864870978),(450,619039843447665090482360778939),(456,131407076270254),(457,106115557081250),(459,103915996954786),(460,837764100033667234),(461,139100905914530),(462,391842306787057683),(464,88859811093664354722414601),(465,140754200363189),(477,106115691282594),(478,191321466445903),(486,67707741960662928678068360),(497,14094074003),(500,15369609380),(503,828755250907390085),(505,80273342496835),(506,32040223973969267557703684),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(517,1459212463857246212),(518,1459221259950268420),(525,1031444175731146949),(527,140754468790439),(528,1026937276964839556),(532,1468220762757849094),(535,135255434215631),(542,33551602663459632861003820),(544,1035945575865442438),(552,999893686149185678),(556,130857387729111),(557,14429618323),(565,981901280825409620),(566,184724061036560),(567,247613700556247612757293187076),(570,32040297616812779986280454),(572,15053020595190753755202),(574,923326993851793540),(575,106115020226720),(576,932334193106534532),(577,436884902143926289),(578,986377388634980484),(579,16712007833),(580,119860593524899),(583,53332622811168),(588,3910998008641085620268),(589,9445872495206566863053),(600,138555108810837),(601,14905464665794807291948),(605,837766849014022289),(609,144295842370703585896545593990077057712172),(614,123709958037649),(617,932333093527847048),(618,1153051262549860528),(631,139101174251673),(632,53332421550148),(643,887255859863134228),(646,118210252128422),(651,454914145603756037),(670,122060287959238),(673,15101255887),(678,6107619350),(690,136904768659609),(693,1116977928732704888),(697,981897982156111924),(700,52232909922324),(701,3136216737647807332357),(703,139103590695108),(704,959382183109361805),(708,139103590686896),(713,1643850149081956356),(736,1112516666678870180),(741,135252279730324),(745,127008022667411),(748,138550881722392),(762,722987208486467894123423760388),(763,626467786025566774630070681732),(770,1121523314164293729),(775,1071984270166909094),(776,7969952762092520382505),(779,1040457421158686884),(784,117112082825349),(790,262473513614020486333089488900),(796,6308732987),(801,139103120875733),(802,968375086297063572),(804,8275497973018716158378332622676000),(806,74356280539201229489848452),(807,200118431744044),(817,77380550686333686760734924),(822,1648378493358686254),(826,9150544409203177455736),(827,131407076245678),(829,554661822141755223577707290760),(843,1044962118283829335),(871,9445872431973909471252),(879,9187509991782569017477),(881,9076870068535266099366),(885,3911142140323983638597),(903,1751936540138848260),(904,118761685926023),(905,1769950938648330244),(906,1787965337157812228),(907,3726656680787848798228),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,945855437886095507),(913,9445872502352250314772),(915,3252489),(916,3318025),(917,292763115857453076),(918,8275485592107166030057297901273120),(919,3350799),(924,103364831633548),(925,9445795942810135167150),(928,123709555335328),(929,29139474219027),(932,141304223498304),(933,490945691066671136),(935,3252517),(936,53332152991795),(938,139104060399804),(939,391858250309730311),(941,3252519),(944,3350823),(945,1769972931565568044),(947,1783483730447679532),(949,1819512527466643500),(950,1842030525603495980),(951,490934144717955118),(952,876638),(954,14352044320389790793794),(955,1769946542883889170),(956,15503655084),(957,14499618272979467206722),(958,14794766178158820032578),(960,2150168177918171692144604718940204),(962,116004785676310),(964,3350845),(965,16980222145),(970,76473118393303624419164336),(971,6308765755),(972,3252549),(973,16039788606),(974,3318085),(976,16980025497),(978,3252551),(979,3318087),(980,3726535061606871801861),(981,14942340130748496445506),(982,9187550532977523703905),(983,14610298737421724516418),(984,56631627014151),(985,15089819494548301324294),(986,1139538264174731440),(987,32039854998555396720312336),(993,3318109),(994,436871705521209361),(998,80273342496875),(1000,113260906021007),(1002,756685010740740136),(1004,1026900988382969956),(1005,954843394345042004),(1007,864771401797632064),(1008,1153027619828400290),(1012,138548264091780),(1015,963850593599782998),(1018,1035908187637710950),(1019,684627416702812184),(1020,1008886589873487968),(1022,9445602261634255175840),(1023,9445602263833815302304),(1027,436871705521192977),(1028,140754200355041),(1038,136904701567160),(1043,140754200477909),(1044,810728206269186100),(1051,1139547610291699765),(1054,138003005079700),(1056,105015844151461),(1060,1153060609539743912),(1061,1108007568822436055),(1064,968375086901174407),(1066,1139516821281816738),(1068,761196308224704647),(1070,1139506374109200529),(1072,972895730301075622),(1077,310765968152494085),(1079,292768063391211537),(1084,486444288650321940),(1091,441403896880578610),(1096,454900949786730537),(1114,17614238568164834107961725334996574212),(1118,2150098844208105591415719610859524),(1120,68915560935102388437680265),(1122,1117012568181407864),(1124,129757876101284),(1128,67627347927078),(1129,1044962122311188646),(1130,391835709717291015),(1132,1116972980930379896),(1134,140754200338657),(1140,1013431976244936864),(1147,139104060465340),(1153,7859141737249454276770),(1156,14295515289),(1158,968375085693083796),(1162,15235268792),(1168,140752589619408),(1171,135252682408117),(1173,1013423728363831441),(1176,382838957232504857),(1177,106115020243097),(1182,138003206545556),(1184,846776246486589580),(1186,130306355789908),(1188,140754468921580),(1189,138549270413376),(1190,981899631423553588),(1191,262470492037476332793191841836),(1192,1153027619828285600),(1193,60480052568134),(1194,14497259667),(1195,119305065365528),(1198,139104999669933),(1199,436900846203306001),(1201,1139515171947372722),(1202,101165808427141),(1207,9076843046387410722982),(1208,118210252177586),(1209,127008090284242),(1210,1108009217821393049),(1213,118761551708365),(1214,8043748802220791185540),(1215,2150185501824502583400235148558340),(1216,123709488275652),(1217,122060287959175),(1219,828750302635262087),(1220,104463940657294),(1221,1044961022799421573),(1223,9445872502352050094242),(1224,139100973138107),(1225,32989308690452),(1226,118761551667348),(1227,123709689569415),(1230,140754468774076),(1231,68009936495060140531450004),(1232,103366442524819),(1233,959370087072440467),(1234,125908377288852),(1235,968383332164452484),(1236,135252279705663),(1237,7895891064022731325464),(1238,292756517445337105),(1239,104465954054279),(1240,6789217068525546537093),(1241,1139540459775164578),(1244,109407715909714),(1245,135252883734691),(1246,972895729361166471),(1249,77380587539267994372153506),(1250,1139538264443338957),(1252,292763115857379348),(1253,140754468577468),(1254,119307280253014),(1255,1108004270019068039),(1256,33551491928950896100589612),(1257,1071984270166769830),(1258,139100570427540),(1261,16980385999),(1262,1108004270018969779),(1264,269900248446815801249853095980),(1266,123709555400902),(1267,6510305342),(1269,6308741171),(1270,46733808001044),(1271,131407076188334),(1272,9445804950007913750725),(1273,32946032782365363303489582),(1276,118209849475238),(1277,14429913251),(1278,65894242622850078675615876),(1280,14497259653),(1281,1121531562649362616),(1283,454896551270432809),(1284,972878685320454277),(1286,8265105224756295368846),(1287,1044961022799683748),(1288,9076816018191502762162),(1289,53332153090118),(1291,274854729019115366590001463342),(1293,123709958054101),(1294,436884902143983641),(1297,8744801644812892143752),(1298,454892702644117542),(1299,2150158270771006118239079124811820),(1300,436900846270783557),(1302,101167217803412),(1303,137453853434066),(1306,463926291520200745),(1307,855785087021907976),(1309,71335183677961888196108370),(1310,139103590523025),(1311,139100570427539),(1312,136904768684201),(1313,846764701144719493),(1314,139100570427525),(1317,391830761445163027),(1318,454892702174330888),(1321,981897982156013608),(1323,127558852821167),(1324,15503335559),(1325,8560329703775375245478),(1328,9076816018191838306482),(1330,67077122302031),(1331,103366442524836),(1334,125906430894253),(1335,463893304023654407),(1336,382843355278901268),(1337,936845489248239752),(1338,828761849185280148),(1339,382835108740366361),(1340,8707709976289488437393),(1342,14905446628856040955950),(1343,136901815607460),(1344,16711663797),(1345,140754468323490),(1346,8264952076524132671509),(1348,56631627382820),(1349,1819512527936544812),(1350,1153049061848645807),(1351,1139540460714180702),(1352,1121513967375269952),(1353,114905475432480),(1354,1026917481862799460),(1355,1121531562716471480),(1357,1116968032187777040),(1361,7674624745369370738828),(1362,125908578640005),(1363,963862685744357416),(1364,1008925076136075360),(1366,1745043),(1367,120409141018772),(1368,104464343261326),(1370,3910998007541573992492),(1371,9445849982155896750200),(1372,136904768684185),(1373,292766963879641105),(1374,6494042131851214160008),(1376,8560262142083107856517),(1378,144128933447737351),(1379,1121523864994226360),(1380,16845881510),(1382,7382720599),(1383,118761685827731),(1384,140752589668560),(1386,2150175606767775954911349197504528),(1387,1107983376008986718),(1388,102266461036706),(1391,9334881263144473247768),(1393,1153045214162165920),(1395,9445746394417134698656),(1397,14905446628855839596585),(1398,532369834048249402894339637383),(1399,125906699329705),(1400,1062963875027189829),(1401,12819202210),(1404,124809201172684),(1407,123314344747336099095494722),(1409,1107986675349397639),(1410,127005942497415),(1413,936845490254913671),(1414,8449437547608159715461),(1415,135252279730351),(1416,10847149441632870662150),(1417,127006345199797),(1419,12348547111),(1420,1139548160517324962),(1421,846767450393575557),(1422,56631627399206),(1424,1071978770998018193),(1425,1040455223477338247),(1426,6494006103054195196039),(1427,127558718603469),(1428,2150185501824687095884667313881094),(1430,12953518246),(1431,16711950520),(1433,125355601207437),(1435,118211795779732),(1436,846777897163571333),(1437,936857587298934920),(1438,262473817100029646078455365636),(1439,90716488089668),(1440,382843355748802580),(1442,91812442480676),(1443,91820294275113),(1445,792721505079361671),(1446,7822234720708013883476),(1447,139104060145843),(1448,1130538760897487046),(1449,414377896640176147),(1450,3910984495093021786156),(1451,16980385945),(1452,16980336855),(1453,968373436022988947),(1454,14429888659),(1455,3173137230899041058820),(1457,14429986997),(1458,140754468831451),(1459,1004420928095387712),(1460,53332421550112),(1468,7382483003),(1469,67076719501374),(1470,1026918033095172228),(1471,135252883783861),(1472,32039965719555534293139522),(1474,932341890627543180),(1475,118761551708341),(1476,1117015317564457080),(1477,981897982156210240),(1478,936845490254913669),(1479,139103590686901),(1480,16510288035),(1481,25389877416324768745963524),(1483,135254830145749),(1486,118761685901510),(1488,8187682863),(1490,6308634671),(1491,13503471579949890650158),(1494,4021795574921199894572),(1497,81915763957768),(1498,103366241058964),(1499,127008023109777),(1501,815235105438089240),(1502,108312969494662),(1503,32038895664264827462058000),(1505,810733154071511092),(1507,3099395315889445421062),(1512,1026940575633997924),(1514,454889953395154949),(1516,32038858743756181790359570),(1517,1139542110049312935),(1518,118211795894468),(1519,56631425687559),(1521,382828510462550021),(1522,59380540940324),(1523,454899300049502253),(1525,463924644199129120),(1526,1040450275608494216),(1529,15503909077),(1530,59380540940356),(1532,118210453553333),(1533,454899299512557576),(1534,136354073288824),(1536,17614157431096058850378155918396276740),(1538,117112082825397),(1541,53332488609824),(1542,140754468831293),(1544,14942340134597927993410),(1545,14610298741271156064322),(1546,1108013067185807526),(1548,436899746557460497),(1551,106115221594275),(1552,7674633752568625479820),(1553,8560262142083711697029),(1554,1044953874564259973),(1555,5132058759699407531524040141357188),(1556,1319612968828518444),(1557,1139510223473770644),(1560,7969952822025031950483),(1563,936844940499099788),(1566,135804183290004),(1567,3800484178484821090336),(1568,1468220762757849127),(1570,56631426162767),(1571,9445795942808658747537),(1577,1153045214162182304),(1578,8191282198221545406598),(1579,9445872504002324045969),(1580,139105000063201),(1581,140754468946149),(1583,756689958543065128),(1584,9445777926760882086064),(1587,104465954103431),(1588,7785255666367503343748),(1590,140754468692149),(1591,91816603738182),(1592,120410819035284),(1593,1044961022799421613),(1594,140754200355000),(1595,756688860038086696),(1598,1153058410315161784),(1599,56631426015279),(1601,815243901531111464),(1606,269901457557125374614260187202),(1607,9187523510828929777860),(1609,1121531562716487864),(1610,136904567349432),(1611,125909182619858),(1614,1031425481885761669),(1615,140752589611168),(1617,15101239489),(1618,118761551708293),(1620,1013428675763445908),(1623,140752589668567),(1628,6510272579),(1629,1071984270166999255),(1633,972865490711117957),(1634,55529833930793),(1635,1031443076219551892),(1636,70126147096801536703266948),(1643,136904097587413),(1649,140754200355032),(1650,972878685320454279),(1651,136904768757975),(1652,1139538264443338916),(1653,140752589668568),(1659,14430150861),(1661,14430150809),(1662,1044953874698895496),(1665,118761685901447),(1668,15101255815),(1670,1013431976446238880),(1674,118761551200403),(1678,10773348927599706152964),(1679,8560262142083242205337),(1680,123709958062288),(1682,923334691372802184),(1686,135251876954175),(1687,10847149439983603220486),(1688,1013411081496985736),(1690,1044953874564677768),(1691,135254628827351),(1693,1044958823105200264),(1695,118210252030003),(1698,959367887847833764),(1701,981897982155882520),(1706,828750302635262097),(1713,1639365795270721604),(1714,12349464742),(1715,12349464745),(1716,981897982155816976),(1717,1567303803656110161),(1721,292766964148019217),(1722,382838957635182617),(1723,124808865546388),(1724,1139547610493419735),(1725,7859069662060277170216),(1727,141303956013140),(1728,16980582569),(1730,1116976830227726456),(1733,17614096561584327188230061121174118446),(1735,8412679160296561352741),(1739,1071984268623061157),(1740,19948751844240868136501252),(1741,32038674249289998237229062),(1743,16711868585),(1745,1008926177124515936),(1746,1153060608801571021),(1747,122060287959187),(1750,454892702778335252),(1754,135252078354585),(1755,116011430297753),(1759,1648378493358686257),(1760,454917444138770437),(1765,7969952807730373984409),(1768,1112492474403037317),(1770,972878685320454291),(1773,129757741859012),(1774,382835107062530056),(1776,65289336792998573841121414),(1780,549493036447842323),(1785,9076770979996205637767),(1788,7342691439533838475398),(1789,1108009218291196114),(1790,1108009218291196083),(1791,55531914371117),(1793,15089914069593136472110),(1795,2150190453584401461496005454520324),(1797,855787843787800717),(1799,891803995416363143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2671530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e087800b08d5 0x17ac2e086b10a75 0x7162cf8cea8283 0x38a0e4c6a316a1) (w 0xd0a0e5c4e905f2 0x1b0c579850d0486 0x52c0258b3c83df 0x200a120c517028a)) (q (w 0xefc4b842438126 0x9e6147823484e3 0x524026804f0bfd 0xb5c3db42ab8f62) (w 0xffc200853a85d3 0xc6600288aa85eb 0x1b144ab86311571 0x67455d431b8276))) (q (q (w 0x2c00688e0863b 0x7640ee860c865f 0x215c35f843306e7 0x225400681b2872b) (w 0x2f941468234874b 0xd745c8428d83c6 0xede40f886d0d7a 0x27ea1dcc6511191)) (q (w 0xd644fd43c9869e 0xe0e1c1859c87ab 0x73c1cac61b0729 0x6c00b801f10e2) (w 0x73c43843db90c6 0xedc00b801f0036 0x7c2168c2687c3 0x210a1f2c01b002e)))) (q (q (q (w 0xf843f7881f0792 0xf2600d801f002e 0x75c208865d0bd9 0x140424443f183ba) (w 0xf961f8842d07ca 0x14f428085ab0911 0xf961f883e50a82 0x27421f8c42d1739)) (q (w 0x1e5c37c89e717ce 0x21342d2885b13d6 0x6c00b801f0fbe 0x31521fcc58d0762) (w 0x1b9c2528171014a 0x136c32b8405034e 0xfe429f86ad146a 0x1f641ea87d50916))) (q (q (w 0xfc41ed887107ca 0x76436183490aae 0x7c00b87ef03b6 0x34dc24443d58036) (w 0x1b0c2ab83f107aa 0x6c00f80170fde 0x75c32885ec87ab 0xf541e443db83ba)) (q (w 0xede40f83b707c2 0x4041e4c4f30a25 0x75c3138a0e8203 0xd5459643d583ba) (w 0xd561db881f03b2 0x35121f0c69514c9 0x23621f2c1d703b6 0x30ac42143f9800a))))) (q (q (q (q (w 0x75c0ed80fb020e 0x17f462085fa884b 0x111e3cf840a8857 0x2b9a224c3510d99) (w 0x1340a341b98372 0x115e273828288a7 0x1c6a234c4af0851 0x34c2238c0ff020a)) (q (w 0x1e43f74473823e 0x22c3f74079810a 0x3f4389407f80fe 0x174463f8c3e810b) (w 0x11de03e80da8117 0x280a24bc5d117d5 0x10e409e44a38d72 0x3740c280e2827b))) (q (q (w 0x12a627f8c3081bb 0x212a153c1a7054d 0x16a420d44b98b3e 0xd7c17e82568837) (w 0x19ec15e8e0e86bf 0x35e225ec0b1141a 0xc9a26fc5550c62 0x135227bc28b0512)) (q (w 0x90c41144d58cb6 0x225227cc1a30342 0x62285c433005a 0x2d6428cc97d085a) (w 0x149e08e8cc28a47 0xd22294c2cb0509 0x17ec108842313ba 0x137c0d9452b8bfa)))) (q (q (q (w 0x15020d9c8a30a12 0x33dc5cb85a90a32 0x1bec413452d89f6 0x224c299c6bd0a63) (w 0x30da0d9c8a30366 0x151e052853589c6 0x15460d486730ae6 0xf4a2b4c5b313d5)) (q (w 0xaa429445778516 0x14a61bc86930d22 0x15f63ff82eb0725 0x270a2ccc4db18c1) (w 0x5d2175c2eb10aa 0x1afc09e417582ce 0x1d63298074827b 0x15122cdc19f0295))) (q (q (w 0x155c29e45ad8d86 0x64a2e0c19f1046 0x260444b45c38356 0x123420385b71126) (w 0x6cc45083a50926 0x28ba2eec4051146 0x263a2efc5bb0b1a 0x1b922f0c70310aa)) (q (w 0x1ab42f2c6e70cf2 0x15ca2f6c6b11976 0x7ba301c5a90b56 0x44441441ef8626) (w 0xc4c1ac88510c8a 0xe94100884315b2 0x80632881b31142 0x120c40182431bc1)))))) (q (q (q (q (q (w 0x17fc108850d0762 0x99c2118435112e 0xe942ab88430a82 0x150643981b31142) (w 0xe92175c70305d5 0x74e0d988a103a6 0x173c2ea85411135 0x1a9435586b30d62)) (q (w 0x189c32882010532 0x80642182eb111a 0x1b9c44b838704c5 0x194414c86ab04ce) (w 0x80441182d10c4e 0x80642182eb111a 0xe9211ec6510479 0xbcc0d988a103de))) (q (q (w 0x7be100884315b2 0x1b6456481610731 0x194442186e70d56 0x17a20b0c3b10c4e) (w 0x8f43558ac9168e 0xe1c1d8816110e6 0x189c32883d907ae 0x82c51e852282c3)) (q (w 0x684401882309d2 0x22841d288430346 0x162444b86270366 0x69c166420183de) (w 0x131c2c6868d13de 0x2b0211ec5bd0b72 0x146441484db0822 0x210c2c68b59054e)))) (q (q (q (w 0xe9421a85570c4e 0x3112133c1b31142 0x16ec5d28d8b07c2 0x8f42c382670f2e) (w 0x227444784331136 0x8040b08b69074a 0x22840f78589112e 0x189c0e988930366)) (q (w 0x1324121423d8ca2 0x2e942638d8b08ca 0x27c3cb848f0b76 0x22744478557047a) (w 0x189c5b48161074a 0x7bc2c488970402 0x6cc45081d31126 0x90e5ac8572847b))) (q (q (w 0x129c2648803147a 0x123c2dd8ba51b16 0xe9444e888f0f2e 0x225c1008b6902c2) (w 0x74c44981ef0b12 0x16b2133c1b31142 0xcc1fa429989da 0xa642888513091a)) (q (w 0x165c2c6889d0b62 0x143c43583f48067 0x210c2a8885c859b 0x6cc45083a516b2) (w 0xb5c259894e85d7 0xbac346439985ba 0x3ec1cc880309d2 0x227444782990a2a))))) (q (q (q (q (w 0xa660d988a1074a 0x199434684db1299 0x30445ac82cd0532 0x223c01985bd0b0e) (w 0x22845b483a5113a 0xce2cb858d0366 0x1a342e786650855 0x2d6428c84db138a)) (q (w 0x223c2c38c130f4a 0xe942928843113a 0xcc285889b0b2e 0x8040b0882304ce) (w 0x22840f78589112e 0x189c0e988930366 0xa6611e85d70ca2 0x17ec34d85cf1475))) (q (q (w 0x16f4263868d0cca 0x108c285889b0532 0x8f441182670066 0x19442eb820102c2) (w 0x7bc2c488970c4e 0x15ca019c1d31126 0x17842cc8a8d16ca 0x7bc019888d0e06)) (q (w 0xce42186510c4e 0x6cc4508b590749 0x74e2a789e482c3 0x12920f7c08d18d1) (w 0xf62054c4130152 0x1e5c3c08d8b1bfe 0x16342dc85bb0b0a 0x2fac2ff82b918aa)))) (q (q (q (w 0xa0c44b81a312a6 0x10b4211889d111e 0x2264219889b0ba2 0x224c24588030066) (w 0x5943c5888d19ee 0x136c32b80a91052 0x10d44218b590a32 0x8060d988a1074a)) (q (w 0x2fd211ec4c30b71 0x304c5d687150812 0x22c123823d16d2 0x225c41182ab17d6) (w 0x8040cd81ad034e 0x2234054882901ca 0x195c67b878b1126 0x2d6428c848b09b6))) (q (q (w 0x10d4421889d111e 0xe94219889b0ba2 0xcc44c81b31142 0x9fc65742019006) (w 0x6cc45083a5112e 0x91e361884a847b 0x1a4432b844b0a32 0x210c38183010d1e)) (q (w 0x254c332820109d2 0x226c21180331132 0x6cc45083a50866 0x195c425851884cf) (w 0x22841d286c31086 0xc4c1a4427f8366 0xbb417c82850786 0x9fa14cc6c31086))))))) (q (q (q (q (q (q (w 0xa6434786910896 0x17fc108820109d2 0x22644a986650ba2 0x10cc44d84230066) (w 0xae60d988a1074a 0x101c0d087b70bbd 0x14dc2b888931046 0x2fd428c85490aae)) (q (w 0x192c32b86dd04fe 0x304421889d111e 0x223415c86670402 0x226411e895304ce) (w 0x10cc44d84230066 0x3060d988a1074a 0x6cc45082470749 0x146405084a4848f))) (q (q (w 0x11146d38829048e 0xa64060868d0896 0x80427484351086 0x19942e885ff0422) (w 0x108c019889912a6 0x22841d284331136 0x2cfc12c40a18366 0x30604a82ff0c6a)) (q (w 0x174406082111639 0x18d404a8467080a 0x226c21180331132 0x14e410084e90866) (w 0x6cc45083a50142 0xbb411482988183 0x22841d28433086a 0x91e06082010366)))) (q (q (q (w 0x2264348866512a5 0x10cc44d84230066 0x13a40d988a1074a 0x2742133c2470402) (w 0x14640f185dd0ae2 0x192c32b8be517ea 0x17ec3cb86650d1a 0x91c1338703111a)) (q (w 0x17442118843111e 0x22841d284331136 0x13a401988990366 0x21cc050858d0402) (w 0x180c05040c18182 0x99e0d988a1074a 0x13a413380a501b9 0x30422780a10402))) (q (q (w 0x169411e40a1848e 0x6cc45083a5112e 0x3764218a828183 0x8065b4849715a9) (w 0x38e0cd84f901c5 0x200c10080a505da 0x3744e583870082 0x122c44c889d111e)) (q (w 0xe9467b889309b6 0x228443980330182 0x155c04f40dd8366 0xb4450e8823013f) (w 0x10ac33286f10d1e 0x37460985970f4a 0x149444e888f0ba2 0x136c24580a11132))))) (q (q (q (q (w 0xcc06083a50cae 0xc3a06ec1b31142 0x186c3498da50582 0x136c42180dd1136) (w 0xc402040dd8cae 0x1a5458c82ed1006 0x1be437983b50da2 0x195c44c8843113a)) (q (w 0x304019879710e6 0x1dfc4f38774847b 0x2d541c783b50cd6 0x82c41142479bfe) (w 0x1041ec88030342 0x3041d284db0142 0x82e0d988a110e6 0x173c2e88cbb1135))) (q (q (w 0x19fc11e820b048e 0x227444782d10d0e 0xcc3cb848b1132 0x6cc45080c1074a) (w 0x29457885da847b 0x10410588030ede 0x1bcc1da86950062 0x227434686650df2)) (q (w 0x195c26d848b1132 0x304019879710e6 0x80405280e28417 0x122c44e888f1006) (w 0x120c1da803081c7 0x226c2e880e30082 0x1e5c11e820b0c36 0x224c26d8899113a)))) (q (q (q (w 0xcc06083a519ee 0x38e0d988a110e6 0xa3c5fd85d10741 0xecc1da8a8b0062) (w 0xc63af82df0906 0x6a423b8bc302f5 0xe1c0188803014a 0xe6c39c4031913a)) (q (w 0x6a423b8c371052 0xc40208803014a 0x136c44c88430152 0x304401980c10cae) (w 0x223c43980dd01c6 0xc6060848b113a 0x11842028d630a29 0x37602480830f66))) (q (q (w 0x20a4071c5030b59 0x11e404f882301ba 0x30442c885970fca 0xe9444e888f0b1a) (w 0xcc06080a11132 0x27e31a81b31142 0xe3c1308ba71bfd 0xf6416b8d8a8403)) (q (w 0x1edc3bf87eb0402 0x16ec3cb87750ef6 0x2540528a728403 0x804264880305fe) (w 0x208c0d08b690b76 0x136c245889d111e 0x8042ab8d1e8403 0xc431a80a9013e)))))) (q (q (q (q (q (w 0x136c32b8cf71126 0xcc44c83a50916 0x30405081b31142 0xc40b085728063) (w 0xc43c5888c8063 0x6cc45083a50486 0x226c2e8842a8063 0x14945908bb70cca)) (q (w 0x2842d6409f894e 0x5860d988a1074a 0x228401885ab0749 0x16ac0b042018366) (w 0xc40d988a1074a 0x82e6468bf482c3 0x20a40478461080a 0x1dd423c87dd01ba))) (q (q (w 0x3762e8889d111e 0x3a43bb87b908d9 0x16dc289819f06e2 0x16444f38b690d42) (w 0x4e2074c6d30b0a 0x1f1440382ab01ce 0x27e04f88030b82 0x37439f87a510e6)) (q (w 0x5b4074877d0f5e 0x149444e888f0402 0x13b426884a70142 0xe9427d88930a06) (w 0x17440d988a10182 0xc4358842f1136 0xcc44c81610d4e 0x180c04f40dd9046)))) (q (q (q (w 0x1df43d7873f0f4a 0x284292889d111e 0x208c2e884a708f6 0x2264276816d10e6) (w 0x13ec44980dd0c6a 0x226c01980c1074a 0x1a9c01886b1085e 0x3a40d988a102c2)) (q (w 0x22642e884ed1046 0xc4358842f1136 0x13ec44980330d4e 0x228406083a502c2) (w 0x13c4105409f8366 0x155c0f7845f080a 0x226c2e8816d013e 0x140c27d842f1126))) (q (q (w 0x58435384ed0d62 0x30401884a709a2 0x223c01988990142 0x6cc45083a51086) (w 0xce309813c8063 0x7c204fc2190ded 0xc541a240a18352 0x10c41b240c18d86)) (q (w 0x37e42c140dd8106 0x28c5c240e78a36 0x4f614583d681d3 0x2120b0c0b101bd) (w 0xa6c15040858206 0x137423b41f186f2 0x108c63783488403 0x82e29f853d0d6a))))) (q (q (q (q (w 0x8663a085a10011 0x8f646d800d1175 0x90e3608437053d 0x31ca123c6550bd1) (w 0x2842133c6150baa 0x295c00482850a0a 0x194c3608871085e 0x90c4c587e9061a)) (q (w 0x2613386150baa 0x8940e682cb0691 0x2c9c01041cd8d82 0x14142ea88d3097e) (w 0xde419d833084cf 0x10bc010427f861a 0xa662f585e9093e 0x1b041c28b130652))) (q (q (w 0x140c27f86ad0baa 0x99c305429b8a0a 0x1b0407a829b04fe 0xcac14c40f58baa) (w 0x1b6c1bf87211626 0x1b0407a86b70702 0xcd207ac30d0baa 0x8142f482a9022e)) (q (w 0xc342ea8225050a 0x91a133c0f5003e 0x7341a282850656 0x99c07a801f061a) (w 0xcd2123c6c10baa 0x99e10285e90552 0x91c13381cd0509 0xc342ea801f01ea)))) (q (q (q (w 0x7362ea824281eb 0x2382123c1d70771 0x91c438427f800a 0x89c4c583fe848f) (w 0x1b04305860903b2 0xff214cc0f50baa 0x99c2f580450486 0x3d418685d5040a)) (q (w 0x19e41d183f8808b 0x1f6c3f783fd0bce 0xa6407a85d5039a 0x73612385d51316) (w 0x10542f386510011 0xa7a004c5d5039a 0x620e6c6c1087e 0x91e1fe841d0cde))) (q (q (w 0x179c10386510fd1 0xa1453082470bd6 0x18241b98225008a 0x3d418686c10c1a) (w 0x10cc2ea8009039a 0xcd2004c6150012 0x20b2022c2050756 0x21f207ac82b0016)) (q (w 0x23e2112c87b0016 0xda2123c8eb0016 0x99e1a4833f061a 0xe43d686b10a3d) (w 0x118c274867d0132 0xe62b0861b08ba 0x17a204cc40f1a69 0x75c14cc6510c4e)))))))) (q (q (q (q (q (q (q (w 0x169450d41dd83ba 0xa7e0dd8a428537 0x115a150c1b71255 0x7c429442a9836e) (w 0xb061df85c28573 0x912166c63d0879 0x3f43a142458d46 0x362c13682e885d7)) (q (w 0xba6361852a84db 0xc3e41d81071145 0x2b4203ac41100e9 0x27c433143298b42) (w 0xffc20080f28677 0x23f451a88fe81e7 0x23c400588e286e3 0x2ac32d84a486e7))) (q (q (w 0x18dc2b08a4086f3 0xc6618c88a886ff 0x10642f54381916e 0x18544b743858c2a) (w 0x8021ccc6bf0baa 0x28c0bd4201814a 0xe861e083bb0726 0x25421d2c62519cd)) (q (w 0x13ac61043b986ae 0x2c00688e48783 0xe0e2bc838287c3 0x314c2e385a10215) (w 0xf8448b86fd0aba 0xfe6479800b11ca 0x126c1fc85bf19d5 0xf8448b855d0dfa)))) (q (q (q (w 0x2484479800b11ca 0xf8448b855d0dfa 0xfe6479800b11ca 0x12d429e441d8b4a) (w 0x6b45ac85c50216 0x167c085443787f2 0x42e1fc84370b46 0x42c20e81ad1a19)) (q (w 0x42c2a783f88217 0x222c006887a8217 0x10763188ce687f3 0x3ec18783510b95) (w 0x1af413744378d7a 0x16bc076856704df 0x10fe039881a887b 0x26c2222c4051469))) (q (q (w 0x325a225c30d069a 0x67c40d444f89fa 0x72e05181ca88af 0x1fa2231c43d0961) (w 0x52a236c1230226 0x241a21fc4e9087e 0xee223cc463042a 0x22e40d5870910e2)) (q (w 0x6a423b43b98962 0x1fa453f881b0546 0x2bcc1cb886f087e 0x10dc09481170762) (w 0x21c42e58a81161e 0xee441d81a11116 0xd4431886cd0ada 0x241c25886bd0366))))) (q (q (q (q (w 0x11e445a41b388c6 0x6840a285b904d2 0x236c48f883b061e 0x6cc18b8463120e) (w 0x18c4243888b0772 0x118c48385950962 0x4e48f80130367 0xa8e28085a90b59)) (q (w 0x69c09d85d91b95 0x155c67243b98ac6 0x10fe18689f8886f 0x23b4009843711f5) (w 0x10de09d85d90772 0x10dc23685d91219 0x23b400988fb0276 0x228a1dcc1a70772))) (q (q (w 0x187c64740318062 0x118e17c84ba886f 0x308a074c2f901d1 0x24c6f0446d811e) (w 0x311a23cc53d086a 0x28c55144878caa 0x11e62ab84788937 0x2802258c54f0a79)) (q (w 0x2541b244b38ab6 0x13a4585436589d2 0x5c461b44bb8602 0x65605a81a9032a) (w 0x12fe006800511c5 0x2bca062c6a70189 0xdec07c44c390be 0x2f4414287d909fa)))) (q (q (q (w 0x63c05b80b50162 0x28c04e817310be 0x3e605281710352 0x5ce2d085a717a1) (w 0xdee2d585a917a1 0x28c42f8af301f1 0x35606a84c481f3 0x10ec16182cb00c6)) (q (w 0x1f640b4801d032e 0x2740d4818702f2 0x2941bd80b501f2 0x17602e80d48877) (w 0x17403184b501c1 0x65c16182cb057e 0x5e43ec8169003a 0x27405281a9030e))) (q (q (w 0x12f202ec0b501f2 0xb3a06ac1a9057e 0x382069c0d300b6 0x10ec05a80d301aa) (w 0x2f4425b84c102e6 0x2940d480f9155e 0x2ab43ec405d80ba 0x63a02ec09d00ba)) (q (w 0x17414281670986 0x2f4405b80a310be 0x2940d480f9155e 0x5bc0d4818e80bb) (w 0x17408c87d90162 0x28c42f8af3013a 0x23c4005891080bb 0x17447180a506f6)))))) (q (q (q (q (q (w 0x1f6436d816a80bb 0x2d40588bd1050a 0x294051885f016e 0x6a40cb805d013a) (w 0x217c0518af300ba 0x24441cd817a80bb 0x59402e81a910be 0xe6c48840d3816a)) (q (w 0x23f4270817281ab 0x36406f806505c2 0x5ec1d081f1115e 0x5dc07d81111062) (w 0x6a442f80d30322 0x352069c16500ba 0x6a442f818f016a 0x5940bd80d302ca))) (q (q (w 0x80202ec05d0352 0x195c25240d38352 0x22417a40d589c6 0x153c567845f1306) (w 0x36635f843309ce 0x10a206fc39f0061 0x4c47640f98f4e 0x2c009416b91f6)) (q (w 0x15f438487fc8027 0x1af44dd41738e12 0x13dc5df417382e6 0x1a4c1658390830f) (w 0x5ca0c8c3dd0d16 0xc7c119417386ae 0x5ce0d581728467 0x117215fc5a1145d)))) (q (q (q (w 0x302c12042cb8862 0xbd62a4852c859f 0x188218fc5ab0b59 0xc246f44357882e) (w 0x74e21981d286f7 0xf630d84330079 0xcfa1c8c00702d5 0x328c1c843a180b6)) (q (w 0x841fe845c8723 0xdc25c8519003a 0x6e21eec6c30a9e 0x139438583910a9e) (w 0xe462ad89948373 0xbde17b812516fd 0xe7c17b81ab08fd 0xc41a58c1f077e))) (q (q (w 0xd2e1dc883a85ef 0x15121cfc9330061 0x123c5c043b98a32 0xf861f088f28877) (w 0xbd223fc32f11dd 0x12fc47842f58d86 0x73c2868856896b 0x76c00b801b03b2)) (q (w 0x73e1df8011003e 0x35d225bc495178d 0x29f410e44b98712 0x15540b5421d841e) (w 0x15942ac816a897b 0xc6c41544bf9572 0x12fe25f883a8637 0x23ba21ec43d120d))))) (q (q (q (q (w 0x2b7c01844c18016 0x26e04d80308987 0x13161838389140d 0x3b2271c4df0879) (w 0x6ca076c8270a62 0x23bc11588e10016 0x3b635c80ed09c6 0x3b443f885b02b9)) (q (w 0x3b4383880881db 0x684083814a81db 0x107c33886e282bb 0x914372839b0572) (w 0x1cc40684e918ae 0x215c46f8a9102ba 0x5ac01680f5044a 0x3b435c88270aaa))) (q (q (w 0xa7430c83a30062 0x6ce63a835d19c6 0x896337843913a5 0x1a5a122c413086d) (w 0x22e214ec619044e 0xae60d987090df6 0x5aa209c1291699 0x128c0d986fb103a)) (q (w 0x13a440d441f86a2 0x574032807317da 0x3b430c84bf1116 0x367c2aa81b30df6) (w 0x57615c841f0062 0x11ac33e82450801 0x1ac42d587ad039a 0x5744b98d370a7a)))) (q (q (q (w 0x15542198395159e 0x186435c816b0a4a 0x5760d986fb01da 0x2fcc0d986fb11f5) (w 0x3b414e824582ba 0x91430c8696853b 0x34541fe424581da 0xa741ad8039082e)) (q (w 0x76435c8a970aca 0x3b412286050366 0x4640ae85610c32 0x181401c841707fa) (w 0x6cc14e824503b2 0x57454b835b0aca 0xe607686b90c32 0x146a076c58f0671))) (q (q (w 0x23820aec4fb0a96 0x13f428e41b38982 0x47e08f8030848b 0xa7626c84cf1715) (w 0x13642678997010d 0xae600c89fc810f 0xce6454800b1155 0xae21cbc3970061)) (q (w 0x155443e441f803a 0x15842aa88de886f 0x128e2b084bc8873 0x21a25ec5a511e1) (w 0x113c64b846709fe 0x39c28e4087882a 0x123c4e840e78dae 0x119e6028030889f))))))) (q (q (q (q (q (q (w 0x2e7225fcb390061 0xfe2260c42d0aae 0x73c44543f9800a 0x21f2267c1731112) (w 0x183a26cc889000a 0x129c21444e38c36 0x4b6096803089f3 0xc2282c01310f9)) (q (w 0x16ac529450b9502 0xc4618880308a1f 0xacc4e48a270645 0x239a288c3d307b2) (w 0xe6a28fc91f001a 0x11ac4e580a5186e 0x13ac380825f0652 0xc20dbc1b710a6))) (q (q (w 0x80c01843a98752 0x7de0fb80308407 0xc2199c3330061 0x249c0184347868e) (w 0xcc6198803088d7 0xc21a8c3510061 0xcdc0184335866a 0x148e4a08030866f)) (q (w 0xc2098c3170261 0x45c01841298252 0x44e0898030822f 0xc2091c1230061) (w 0x7f4018432b8656 0xd361a6803083fb 0xc21a7c34f0061 0x7fc018430d861a)))) (q (q (q (w 0x816102803083ff 0xda2103c2070061 0xc5c1044369862e 0xcb619680308413) (w 0xc21d6c3ad0061 0x275401843ab8756 0x14ae53380308a53 0xc2296ca7f0061)) (q (w 0x291401845378b96 0xe8e1d180308a73 0xc22a0ca750061 0x2c34018454b961e) (w 0x15765b180308aa3 0xc22b9cb870061 0x2304018457996ba 0x160e5fc80308afb))) (q (q (w 0xc22c4cbb50061 0x240c018458f97b6 0x167e64180308b33 0xc22d1ca6d0061) (w 0x2d6c01845b7933e 0x170664e80308b7f 0xc22e1c3171991 0x2e3c01845c5945a)) (q (w 0x172e63680308b8f 0xc2126c24d0061 0x36d401845d99ba2 0x17763d080308bb7) (w 0xc22efc3171509 0x2eec01845e19626 0x18164d080308c07 0xc2303caef0061))))) (q (q (q (q (w 0xc5c2fb437786ee 0x182651f80308bef 0xc2305c98b0061 0xc5c01643e587ca) (w 0xd861b08030805b 0xc2239c4730061 0x12a4018435f86be 0x183e4d180308953)) (q (w 0xc2187c317061d 0x240184045808a 0xc5e21f80308013 0xc221fc44b0061) (w 0xd2c01844498892 0x31606280308697 0x94a018c4130061 0x29da129c40913da))) (q (q (w 0xa4204c5150d3e 0xe4472402b8056 0x2043f7441391d6 0x28240ab815b0222) (w 0x17dc2ea83848897 0xe1630b85d50c2a 0x15ee084857b064d 0x23ca1b7c10306dd)) (q (w 0x19d2209c4130016 0xd3c23545f79402 0xcbc00381808c2f 0xa6c47d432f8a4a) (w 0x60230cc8ed120e 0x60600388a90536 0x216c47782f511c1 0x60630c81810c3f)))) (q (q (q (w 0x22e4310c1b9120d 0x6060c0832f0c47 0x1b0c1a98dfd04e1 0x16946fd42718b4a) (w 0x101406c432f82d6 0x8a4039881b0a2a 0x20ec187805f0472 0x1ad42768db70a1a)) (q (w 0x65c138888b065e 0x252c36185830b4a 0x5ac48388b910e2 0x6040e780d98a12) (w 0x8a4125846c84e3 0x10cc35a850d0686 0x14fc200829d0572 0x150c6d3884b0a7a))) (q (q (w 0x1694361854f1a12 0x9c44238339115a 0xadc0c0850901b2 0xec415783b50566) (w 0x606354833281b3 0x92e20886531bb5 0x9c6040855702a9 0xa7608e811108f9)) (q (w 0x193c1c687890fcd 0xa961528208856f 0xcbe31781ff0bdd 0xd740d389cd0895) (w 0xc34198433391f2 0x171219cc387023e 0x8e2225c1ff023e 0xcfc108847300ca)))))) (q (q (q (q (q (w 0x1041e888ef0762 0x6ec6aa43d185be 0xf44406811f0377 0xce619c844b10fa) (w 0xd8410389870fdd 0x47c1cf80df0622 0x22ac0de83391156 0x33f400e40df8672)) (q (w 0x170c200824b0106 0x2a944aa86b109fa 0x189c20a83d50a36 0x100426880dc837b) (w 0xf5427f841f0b86 0xb2a06ec627082a 0x1202165c01d09a2 0x1ac420f82cb0c16))) (q (q (w 0x4b44ca8cc7048a 0x6f4254862707aa 0x4b463841bd882a 0xc4622b883a8597) (w 0x203219cc4e90242 0x16ec55388070b2a 0x26ac27e89a501f6 0x152426384e90672)) (q (w 0x179a19cc121037a 0x71c57c8a0f054a 0x136c31384150672 0x100423342a589a2) (w 0x136c0e3801d0042 0xf5415282cb09a2 0x2ecc4d241c7882a 0x20343588073033e)))) (q (q (q (w 0x342f3882d10fa 0x48420a81c70ca2 0x13a40de85490c4e 0x20b40cf880c838f) (w 0xcba152c311001a 0x105432882db04e6 0x165447d42738c4e 0x71c26385bb04e6)) (q (w 0x6f42a484e9054a 0x13f420f41c78242 0x11fc483427389fe 0x156c2a481c7054b) (w 0x152415241c7837a 0xd22165c1bd0ab6 0x17ba197c46100b6 0x37219cc655040a))) (q (q (w 0x18419740dd89fa 0x1fdc2cd802280c3 0xd863a88324865f 0x11841b28065065d) (w 0x4841ea811907fe 0x82416580fb038e 0x10c20a85e70caa 0x23ea090c627141e)) (q (w 0x20c230842306c2 0x194432a82090242 0x283c2f381df0086 0xb2c0e38627082a) (w 0x4860de854901f6 0x6f42a4810d11f5 0x4842f1841503be 0x365c0598208865f))))) (q (q (q (q (w 0x1bcc37b86650762 0xc9434c832f0b2a 0x48407d81c70c4e 0x10e165804303be) (w 0x100c030caf300c1 0x4ac35986a50232 0x48402185ef0caa 0x71c313841507aa)) (q (w 0x108c50988fa8087 0x374328803b08c2 0x283c2f3824b09da 0x10540218d77134a) (w 0x71c0de85490c4e 0x18420040438596 0x269430586a709fe 0xce40e383d51aee))) (q (q (w 0x10c18684150c4e 0x1b9a021c043025a 0x1aac35889a5065a 0x248c32882db0bce) (w 0x15840218627082a 0x4342f34061837a 0x189c20a89230ca2 0x1840de85610086)) (q (w 0xf7c0c8406183be 0x10c16d89228167 0x105403081bd0ac2 0x18602088188087) (w 0x3761178e070649 0x2002055c0ab0305 0x1394474410d8142 0x21d2090c1ad0233)))) (q (q (q (w 0x16a42874183899e 0x6444c18d7a8323 0x15244bd80f1194a 0x6f61fc887d09f6) (w 0x6f444485311115 0x6f60de88890d7a 0x366a0e3c6bd0891 0xe244c9405980b2)) (q (w 0xb2e37d8848845f 0xf2c5478b69089d 0x9b2196c3870716 0xcbe43b8885095a) (w 0x1a6419082890c59 0x123c1ec832f0de6 0x1e5c4428b690b76 0x642144c1bd10f6))) (q (q (w 0xebc1cd80a10a8e 0x4c43e888b107e 0x37ca0c8c1bd10f6 0x54642e822902a2) (w 0x2d41118c5f1311 0x1ab41ba8ac902a2 0x20040c886e7053e 0xcb42bd82890346)) (q (w 0xec41da86c30bba 0x69c3cb888b107e 0x21ec2f8801310fa 0x20020a8c877037a) (w 0xe1c1e981a30322 0x54437b86d10dce 0x5464458821034e 0x31644a486ad12e9))))))))) (q (q (q (q (q (q (q (q (w 0x19440a8887f0e02 0x2084009888b10fa 0x5462eb81bd10f6 0x21ea0c8c70711b9) (w 0xa7e0de82898a0a 0x1a32196c5a5195d 0xa1c4d982bd0c4e 0x194441f866513a2)) (q (w 0x131c2478b690f2e 0x21ec13381a10b76 0x1b0c1d88877037a 0x54409d83c7053e) (w 0xeb2197c88b0596 0x2a3c34c83871262 0x15dc50e43398de6 0x123c19c89d1065e))) (q (q (w 0x194443b81a116d2 0x21ec0a8888b0f2e 0x1c041964151837a 0xa7c445815110fe) (w 0x41c28841518306 0x5fa0c1c387075a 0x1722196c09d0252 0xe426c432f8e02)) (q (w 0x294a1b0c1bd10f6 0xe6c01986790eaa 0x1164163883f0616 0x18544e283610732) (w 0x222c0a888830baa 0xa8e21982a282a3 0x17544e2803314a5 0xa8e44582a30c2a)))) (q (q (q (w 0x17a420281df0811 0x432163c1070bce 0xf4a086c28705ba 0x1394690413d827a) (w 0x92c28c85ac8617 0x1b9c35586ad0dae 0x5442c6883f0ca2 0x1e8c21543619116)) (q (w 0x2de437a87630d2a 0x2e8415888d086cb 0xe661c383608563 0x163a1cfc701195d) (w 0x123441082670196 0x1b0c105826d0aae 0xec437883b30d1a 0x16d41ec83d305a2))) (q (q (w 0x21dc44284c70956 0x133c43a86c50b1a 0x82e0de887b0b22 0x68c41084791001) (w 0x432133c83f0342 0xecc3b6410d907e 0xf4c57f810d076a 0x165c13385bd07b2)) (q (w 0x21d41cf887f0416 0x189c267865106c2 0x163443b88850732 0x21ec151888302a2) (w 0x14fa105c88b037a 0x10dc0a8858d0d62 0x82c44486bb0a4a 0x5442c6853e84cf))))) (q (q (q (q (w 0x222435d8525086e 0x16344c142a38416 0x1b7c01d814086c3 0x288a0a0c4190c56) (w 0x5042f585190076 0xd8420084190bce 0x99c15185030a02 0x82c44484370c56)) (q (w 0x14940a8858d107e 0x2ec0314141853e 0x15e413887d48177 0x69c2ab8527023e) (w 0xe1c07d850682a3 0x7bc373815508be 0x273c2ab81c90a06 0x1f52105c557086a))) (q (q (w 0x1b0c1058c7708b6 0x2d6452984db0cae 0x5441f885271116 0x6f443d8557107e) (w 0x9b450e4151834e 0x186c441420b9516 0x52401d84610f62 0x12403387d5177a)) (q (w 0x221460987b70e2a 0x2da40a0888110ee 0x21ec26788750342 0x99e2638597037a) (w 0x19c44187b10291 0x304c13387150866 0x5fc0d488010996 0xeb42bc85891666)))) (q (q (q (w 0x222c07d810701fe 0x145c16785b90b7a 0x5044408877110a 0x208426788750342) (w 0x3fe0de887b02a2 0x98c0a48051071d 0x2bfc13680670f12 0x6a440084c91802)) (q (w 0x4142c48b3302fe 0x50443b888501f6 0x161c41088750342 0x6f443d888b075a) (w 0x99e1b3888280a3 0xa1c1868b1d050a 0xe3c1da82170852 0x28743b087890f46))) (q (q (w 0x30c57f877b04c6 0x6a40b388010992 0x1624599817f02fa 0x220443b883f110a) (w 0x161c0d08b690282 0x21d441085b10f2e 0x6f443d888b075a 0x8b45f288828187)) (q (w 0xec4186828f052a 0x1e241318a1d071e 0x21dc4428aff04da 0x21ec2c381411102) (w 0x195c19c422d837a 0x21ec25384ad14a6 0x30c2cf822d037a 0x1440a2814b0096)))))) (q (q (q (q (q (w 0x1e5c44581a116d2 0x6f443d88210b62 0x1eac105405190ea 0x1dc3948a8a8187) (w 0x30c25684c90df2 0x52c02982530096 0x1e5c0288107014e 0x220443b88850b62)) (q (w 0x21d40d08b690282 0x6f443d85871042 0x30e16b8a1c80a3 0x12c03b8a8b1c06) (w 0x52c02982530a22 0x6845b48107014e 0x85c58e8dbe8417 0xf4c1c7826b019a))) (q (q (w 0x22044428a8b143a 0x1e1c3af81a10282 0xa4c06442178fe2 0x284086880104c6) (w 0x85c1438261015e 0x5140a5804b0852 0x1cbc3d2858d107e 0x2bfc60987270416)) (q (w 0x1442dd85971822 0x684292888b16b2 0x133c43a80ff0b0e 0x50444081511042) (w 0x221443b81bd10f6 0x1ec41868266815f 0x200414280670292 0x5f410181a902ce)))) (q (q (q (w 0x12459987d502fe 0x3ec0828c010b12 0x1c9c1058579015e 0x30446098aff0306) (w 0x2d6402885bb0b2e 0x2da407f85871116 0x220443b883f110a 0x21d40d085250282)) (q (w 0x20840de887b099e 0x6b414140af82a2 0x2bc43f80c989ca 0x3fe0848252815f) (w 0x42638083ad0dd1 0x2be0de80af0511 0x111a086c1b71015 0x27344c141418e3e))) (q (q (w 0x1c6c10e41518a4a 0x12fc46c417d84d2 0x21b46b383970c0a 0x60e1a689af061a) (w 0x149441d800d01e9 0x88c1e2850c81eb 0x6f630380ae836f 0x82e405800b1019)) (q (w 0x237c21c8c3d104d 0xccc41680fb020e 0x2a3408742178d8a 0x1b9454186d705da) (w 0x26b440689cb10ae 0xe1c37d8631042e 0x85e3628333105a 0x363c111ca6f02f9))))) (q (q (q (q (w 0x22fc47a80fd106e 0x23bc0d0803911e6 0xccc115882d05e2 0x85c193422d8d8a) (w 0xb2c6c74217845a 0x1bec1d1822b042e 0x92c08742178c62 0x85c6c080ae821f)) (q (w 0x85c0b988aa842f 0x4e40018076842f 0x1b5c12f810e845b 0x6b43808c5b0d56) (w 0x37e1a780de821f 0x94e24f849d08bd 0x2aa20ffc1ff015d 0x96c05742618ada))) (q (q (w 0x99e1b68b7884b7 0x2ad4192869d1bfd 0x16a46d1426d84aa 0x39c28c42838b56) (w 0x39e21a84fb19ee 0xf641d982d90ed9 0xa261078e0307a6 0x65c0c980b10ad5)) (q (w 0x1a4c17386768327 0x86c1cb42938d12 0xd3418680ad0682 0x2064002880a815b) (w 0x2bcc51b429f901a 0xc342e2854103be 0xf1c09d83b7015e 0xd3c2398065023e)))) (q (q (q (w 0x1442c87da8547 0x66c151807f07de 0x32a42a9855f08e6 0x47c06283e3069e) (w 0xe842a08af280ff 0x60423542a3861a 0x23641a3803b15e6 0x3141f1807f0546)) (q (w 0xedc1a7802f08e6 0xbe08f83c70276 0xec0c085db06ed 0xd3c0cd812302a6) (w 0x1fe1e3813b076e 0x31415183e30ff1 0xedc1a7811f02a6 0x1af429b42cb8276))) (q (q (w 0xf1c0cd82ca85e3 0x3552017c07f005e 0xf8c01142cb869e 0x54c06282cb0546) (w 0x66c01781a3023e 0xf1c09d83b7069e 0x2b42db402f80fe 0xf146338bbc80ff)) (q (w 0x166455685210302 0x1a9c186812d07ca 0x2b4294816a815b 0x143f741818d86) (w 0x3d441642a38062 0x5bc27080da8597 0x16c150818f003a 0x1a9c35182bf067a))))))) (q (q (q (q (q (q (w 0x139c23b43398162 0xce419f8af30146 0xb2c00d819d053e 0x60409481170546) (w 0xbc0cd86c3015a 0x2c0c06d40ad8d8a 0xea405185230fb6 0x11aa0c0c30d068e)) (q (w 0x214c0c0833995e6 0x215c1a383388303 0x16e02d80da8673 0xe5c05186050fde) (w 0x11ac1a2854b15e6 0x60400288570672 0x66c14f84e7061a 0xb2c0ce80ad0d8a))) (q (q (w 0xf1403f4181805e 0x4b41f285990662 0x1fe056830d0302 0x2bcc1a3864d0961) (w 0x16942bc8b9108d6 0x1fe18680ad00fe 0x2b63fd81a1101d 0x6060ce81a3105d)) (q (w 0x1fdc198c2f915d9 0xcc43fc4339861a 0xd1c05183390342 0x15e45c8846b15e6) (w 0x2b40cd830d0d86 0xcc6017807f0302 0xc342a5859904fd 0xaf433d427f90b6)))) (q (q (q (w 0x2bcc1cb857d067e 0x15441a385d9087e 0x19ea15ec30d0252 0xbb41e287f90742) (w 0x144708599155a 0x23bc13f82bd061a 0xcc416581a110b6 0x1fc0178181015a)) (q (w 0x2104592407f8336 0xe5c05187f90a5a 0x2bcc1e18129022e 0x142c17883450a96) (w 0xc3442d89050d7a 0x2c945be852c84ff 0xe5c2d180a300f6 0x152c57981290c06))) (q (q (w 0x1af428582f1068a 0x9fc0d083b71072 0x1fc0cd83c7061a 0x1ee0178181015a) (w 0x1fc0178b2f1071 0x2cbc40c427f80f6 0x1ec03f827f033a 0x8a4599805a84ff)) (q (w 0x13ac38380bf18fa 0xd142a583970a5a 0xc3401c86bd1722 0xaf613f807b0336) (w 0xe8412480a501b5 0x2c424d8af30142 0x231206dc4eb10da 0x8a415f8c37014a))))) (q (q (q (q (w 0xa840c186a30d4e 0x13ac23585e1067e 0x181446c418381b6 0xf145798397068e) (w 0xaf443680db0306 0x66c03f807b04fe 0x57c101833480f7 0xb1430187f7072e)) (q (w 0x15e42d2819700be 0x1fda02fc30d0a1a 0x16ac6a5832d0402 0x1fe5ac83ad0af2) (w 0xcac32c82f90559 0xeb41e383b710ba 0x1fc05080a304ea 0xedc0cd8181015a))) (q (q (w 0x20e41e3834b0596 0x1fe03d8351005e 0x17c57986590211 0x20e4165834b00fe) (w 0xbc0cd83c7076e 0x11da02fc07b06a2 0xae429f407f8146 0x150c2a78d0d1a6e)) (q (w 0x1b0c2bc85a51a12 0xea419640db8336 0x2362084c1930142 0x30dc1cb832d00b6) (w 0xd240848249014a 0x5ea02dc4eb061a 0xe5c051849b0312 0x42627583c515e6)))) (q (q (q (w 0x4940528c370509 0x2c402d82490936 0x13ac19688d90326 0x294124405b8212) (w 0xe5c0ca80b50782 0x45c0bc412589d6 0x49402d815f82ca 0x63a02dc8190212)) (q (w 0x5e409682a30162 0x582058c15f065a 0x42609682a302de 0x1f6a092c2a10039) (w 0xff420080050a42 0x5fc05281250fde 0x5a40b384630212 0x57c19684eb0162))) (q (q (w 0x5fc084817a8163 0x2c457980a305f2 0x2c6275832d02be 0x2bcc05a8e0b0781) (w 0x16c05883a9072e 0x1ec1a8805f033a 0x46202dc0db0336 0x1a9c2c040b18b4e)) (q (w 0x62c6b4834902ee 0x1f4408c85a1031a 0xe5a084c12d061a 0x4960bc818f078a) (w 0x4940b483911ad1 0x17c0ce812d0336 0x16c14f80b10212 0x67403d83510336)))))) (q (q (q (q (q (w 0x122202dc0db00be 0x4b41c888e90b42 0xd44436800510a6 0x2c42d384cc8163) (w 0x8c00284eb10a6 0x5c00d886d10ae 0x66c06d805b003e 0x17c0ce807b06a2)) (q (w 0x1fe42318b4a80b7 0x294373832d0db2 0x2c61d6885b0cae 0xa0c6d180e90141) (w 0x15e442d8b590162 0x66c00288ef120e 0x2414017819d015a 0x68403d835100b6))) (q (q (w 0xbd423f402f80be 0x241401788e1120e 0x16c42d807b06a2 0x272a017c05f0342) (w 0xaec571405b8e02 0x33dc23e87db084a 0x1ac2c9405f8e02 0x17c2798d631b82)) (q (w 0x108428a85d10916 0x21c40ee84250fb2 0x153c20283f3015e 0xd5414d87db0fea) (w 0x1ee1fe8525072a 0x1fa423d87010525 0x108424f84e50c6a 0xff429283950536)))) (q (q (q (w 0x7743f4407b80f6 0x21b203dc3fd00f6 0x21c4380800d04de 0xff403d87ef0ab6) (w 0x140c8886c8163 0x1ec3f780b10fb6 0x35c23240db87fa 0x1a4c22085cd0606)) (q (w 0x11ec24f8173017e 0x108427285670c62 0x21b401c870701b6 0x1fbc05887db000a) (w 0xff413e827700f6 0x2c651a809a80f7 0x68405fcbeb1759 0x17440ec835f108e))) (q (q (w 0x2fa06bc0af0522 0x4c41c3817f0336 0x2bc31a80d70196 0x2a245fa82910162) (w 0x1fd409d85d109e2 0x10141f9839506aa 0x122c3ec83fd177a 0x1ec3fc84210942)) (q (w 0x4c3ed40bf8fb6 0x30341ec40bf817e 0xb4417e88470342 0x35e1fe807b0ff2) (w 0x9f406b86350e75 0xff43fa8bf50c96 0x1c6206bc7d9080a 0x2eb43ee85910f2e))))) (q (q (q (q (w 0x12443a540db8c9e 0x6840458beb01b6 0x1f3406b8703108e 0x2a2414885d107e6) (w 0x21c420287f517ea 0x1ec3fc87d907fa 0x10143fa80b1015e 0xe5403d87f90fb2)) (q (w 0x1ee1fe835507fa 0x2fc03d800d0fd1 0x1af451a844880f7 0xe431885610fea) (w 0xff4202807b10da 0x2ba06bc0bf0fb2 0x2fc06b80db86fe 0x1ee1fe807b10da))) (q (q (w 0xff403d81dd10e1 0x2fe3618d2c80f7 0x26c26f836913f1 0x76c29289810ff2) (w 0x2bc1db813b03b2 0x21b206bc07b07b6 0x35e06b81e90a66 0xedc4d682a90045)) (q (w 0x12544f04023908e 0xb3c24b88791392 0x1fe40d0809b0162 0x1fbc1ca87f50046) (w 0x35c3ed8013084a 0x1f641f987cd015e 0x211c3f4807b07b6 0x2fc50e4023876e)))) (q (q (q (w 0x52c032825905a2 0x2cdc42940b18342 0x122205fc0fb084a 0x1174032842d00be) (w 0x153c2728d3b038a 0x2fc05887f90e02 0x7640eb81db0c6a 0x211c1db87e900f6)) (q (w 0x3604436405f8046 0x1fa4011805f03d2 0x73c0b9886c8047 0x2312011c7e90046) (w 0x1214240800d0a66 0x17e3f4802308fa 0x1ec02f8bdd0fdd 0x3ca02fc0230802))) (q (q (w 0x121402f81270aae 0x1fa4011848108fa 0x131c59d80508163 0x163418485bb1b5a) (w 0x19402583b916be 0x51407f814b059e 0x1f340e787df0342 0x4c20083ff07e6)) (q (w 0x100c03d857f0fb2 0x23643fb87db020e 0x49c05886c309be 0x11f43f4848500be) (w 0x2ba028c0230902 0xf7436780bf8c6a 0x1443fc870109ca 0x100c03d857f0fb2)))))))) (q (q (q (q (q (q (w 0x49c3fb87db020e 0x120405887e900be 0x146011848508fa 0x147a06bc0130479) (w 0x7c01140e98026 0xc609680308047 0xa0a079c3e10825 0x60405640ff8b4a)) (q (w 0x4260da84ba815b 0x1e5202ec05d1529 0x18f450b41258536 0x21e1ea80868263) (w 0xada0afc2b50561 0x4140154161852a 0x4162e882aa8057 0x2ba0b3c633015d))) (q (q (w 0xbcc057416f85de 0x5e60fc80ae82ef 0x2ba0bfc1f7015d 0xbec057418185c6) (w 0x62617e80ae8307 0x2ba0c5c629015d 0xd6c05741918c3a 0x6561a980ae8327)) (q (w 0x2ba0cbc2ff015d 0xb9405741b585ce 0x24604880ae83af 0x2ba04ac095015d) (w 0x20c0574097812e 0x7660fe80ae8107 0x2ba0edc359015d 0x86c05741dd869a)))) (q (q (q (w 0x7de11080ae83d3 0x2ba0fcc1fb015d 0x8fc057408f811e 0x7f612880ae83f7) (w 0x2ba100c21f015d 0x974057420384ae 0x2be12c80ae8437 0x83210fc22b0451)) (q (w 0x8ac104420d8456 0x88611583688413 0x121409383ff0b59 0x100423e805f0902) (w 0xdd2114c7e90046 0x163407f809b03ba 0x1fdc3ed800b0452 0x49c36186b70162))) (q (q (w 0x11f402f8481090a 0x8c2008403061a 0x100c2bf87e900a2 0x86a011c7e900f6) (w 0x7dc30640518312 0x7a41c9405f8d82 0xefc4fd833f07ce 0x1a7c3ab4127832a)) (q (w 0x5f2114c321018e 0xa4192422b91aa 0x2ba11ec103028e 0x8a11fc1f70322) (w 0x7f601d81fd0182 0x11ba028c19500a1 0x124c20642518d3e 0x377212cc51504af))))) (q (q (q (q (w 0x1c6a026c7b1009a 0x14fa12ec4710792 0x1a945c485450886 0x9be2f785e90822) (w 0xc24025802916bd 0x29c19383230296 0x2c1c383ad020e 0x22e426f88aa8017)) (q (w 0x199c4a9402982e6 0x10d4100886084ef 0x25c2ab81591b0a 0x1c442fb415983b6) (w 0x9f627d85490a3a 0x1494016800d01e5 0x26f4088802281e7 0x28240abc15b02ae))) (q (q (w 0x5065ea814082b7 0x13e0278057028d 0x34d201fc03f0411 0xcda02bc4110c4e) (w 0x87a091c12303b2 0xc5406083430586 0x2bcc0c6849a8183 0x7661ae8260831b)) (q (w 0xa1c0f082d905a9 0x764152890484c3 0x9fe29282a483b3 0x2f2141c1ff0b89) (w 0x5e405740bd8b2a 0x5e600388a8815f 0x1c8c1c384050195 0x8a148c107133a)))) (q (q (q (w 0x66010801d0032 0x7632f81f90bd1 0xc5a010c17f0a55 0x82149c1dd0402) (w 0x221a010c1dd0756 0x42c48c42958aea 0xa7e05b80188217 0x174408284291a5d)) (q (w 0xa8e0c585e68543 0x8c071844d1b4d 0x2712152c08900fa 0x17ea154c5d50c2a) (w 0x2c6c19a42ab895e 0x197c53c42ad8252 0x1032158c3ad040a 0xad628a8dad0b0e))) (q (q (w 0x8a215bc40d0a29 0x2a4104422983ce 0x5c00d80228413 0xa7c0704017803e) (w 0x65c00dc1a91a4a 0x38626b8018803f 0xa7e0cb8d250036 0x35d20c1c183024d)) (q (w 0x99c55a42b98c72 0x5c429a801884cf 0x2d4050818f0b56 0x6a41cd83af078a) (w 0x11420b8c01716b2 0x135c05b849b0b56 0x2bfa05bc0170352 0x165c2d982bb8512)))))) (q (q (q (q (q (w 0xc940f0838c857b 0xa5c19242c38646 0x64c64942978646 0x20e2167c6c302ce) (w 0xfd216ac2cf02b2 0x6a414f4035806a 0x2445ac829e85c7 0x20e40cd81a31032)) (q (w 0x14c01a40918342 0x206201acb41064e 0xd214fca9b0036 0x161457f894f1c06) (w 0x235c48d80358b0e 0x39401142e5820e 0x143438e81390402 0x29c5a78a8b0096))) (q (q (w 0x2a400589c90296 0xb9425388c50cae 0xecc1da8b5917fa 0x235c48d85250762) (w 0x137c04882d5020e 0xd611780348017 0xf5c168879b0d19 0x2d645fe88c50cae)) (q (w 0x165c25380bf0122 0x2c46b891b006a 0xd626f82d5020e 0x2ff416882d7053d) (w 0xd416a8b59143a 0x2062005c4df0016 0x7e5fe8a9b003e 0xd632e88f71389)))) (q (q (q (w 0xb3c005827d11d5 0x17c359850c8017 0x2c491409183ee 0xa1418983428017) (w 0x2a072c01715e6 0x16a400c400b859e 0x8261bc8208853f 0xb1a16ac5ab0835)) (q (w 0xb962ea86130ca2 0x2a40bd81650045 0x231432b80a501a6 0x2a62748b590352) (w 0x194403a87550031 0x41c0d0824e80eb 0xe1c05b80a8849f 0x79c12783271032))) (q (q (w 0x8241f440a9820e 0x129c15d42098822 0x243c3288209118a 0x2d645fe81a10152) (w 0x9f4475891b11ae 0x23aa054c00b1246 0x93e054883919f6 0x2fb213ec61b0bd9)) (q (w 0x2d645fe897303de 0x20e449185d30aae 0xaee00b89170152 0x9c4293845b0045) (w 0x3ec4e68271834e 0xb9e05488390a4a 0x174437c83b105d1 0x161402989d085d3))))) (q (q (q (q (w 0x54401142ed8b0e 0xbb4174858d054e 0x195c104890f098a 0x13045fe80190a4e) (w 0xb9c4e68b59034e 0x248c46b800b0a4a 0xaec12780a91072 0x15641ae815a8153)) (q (w 0xe426f891882a3 0x69c0a8415b8152 0x52c06e8a2482a3 0x1dbc43c40dd97c6) (w 0xe2c1c480dd05a6 0x3760f381a1064e 0x137c476844502b9 0x8260ad800b0152))) (q (q (w 0x244466b82d502b9 0x82405484df11da 0x2dc02b80188413 0x201c0a5881b00ca) (w 0xc3c35d84a31a6e 0x137c41d81a11222 0xc3c06e883a849f 0x93c26f88db123e)) (q (w 0x56c10481510b0e 0x23f2005c00b0152 0xe9425e40a985aa 0x23fa054c5250152) (w 0x10140548a35083a 0x2a601c8cd702ba 0x2a406ec41d11c1 0x59c0c98ac68153)))) (q (q (w 0x2a600580a901ba 0x369c18a818d0a19 0x34c61b821f0046 0x6a400c80a5184a) (w 0x34dc00b84e9016e 0x34e31886bb0072 0x20bc2ef89ad101e 0x2c05482cf0aaa)) (w 0x54c41d02a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,16980385985),(4,15504023604),(5,7932640436982947258421),(6,139102516093015),(7,436899747228819481),(8,16980123810),(9,712789),(10,876630),(11,163),(12,14631420108),(13,981899079788404872),(14,9335097462319832473640),(15,1117012562408701968),(16,139099831173160),(17,9798992004),(19,414377898989232148),(20,16710811712),(21,382835107062423557),(22,1139537709519003701),(23,4362502177),(24,81922609545268),(25,127008962699471),(26,1139538264443166908),(27,1044958823038181538),(28,2040039),(30,1040450275608494213),(31,70126183963251040705749033),(32,436884902009708561),(33,1876181),(34,9335083923479846879284),(38,31133566480214698580189191),(39,39034340671495),(40,1044941227563221032),(41,454899300049461268),(43,125908578574472),(44,32039153918680209994088487),(45,139103322087612),(46,125356137914468),(47,1044962122311188520),(48,74958714018885523143622697),(58,1139537714687361212),(60,7895895594564756512854),(61,108311694327940),(63,936843840987472007),(65,9195020328),(66,14499438108649850052614),(67,8560320698225455177864),(69,463926291318824992),(71,9195003944),(72,8560329699925943631912),(74,9731907624),(75,10268778536),(76,1044953875101622408),(77,8412152194057900466201),(79,1648384540672770126),(80,122057334734993),(83,382835107532316694),(84,9187446888604180684853),(85,1004415429463351444),(86,1008889889078911009),(87,70124191570776442023223336),(88,84122438516868),(89,8707908164361249087673),(91,14430101649),(93,932353985658028167),(94,463924093771784199),(95,1908776),(96,74357424376948685458685993),(97,3578961118363446878225),(98,116008745599028),(99,30528476340580330452099078),(100,1843415),(101,382843355748802585),(102,7382507579),(104,51682885181459),(105,1121515068900646953),(106,1139523418821107852),(107,8120885315),(108,66526896447535),(109,16711852072),(111,1031441972680376372),(112,119860794851473),(113,122060220711059),(114,135252279673004),(115,76472749417889753648914594),(116,8121049175),(117,9150521906049252991096),(118,53332421566486),(120,14430150804),(121,9334737114967692730421),(122,83571004596248),(124,1824005133320118278),(127,122609976574048),(128,50583239565331),(130,463926289104052231),(132,12953198727),(133,15436882022),(134,1139534415010627600),(135,1139536614907363414),(137,84122639949876),(138,548888),(139,10000425012),(140,123709958037664),(141,60480052248614),(143,10268876852),(144,15101313237),(145,6936804518167793008680),(146,9335097460120071225520),(147,968380034569207848),(148,10000310324),(150,14295408692),(151,224307217989731),(152,33551455035463848864268334),(158,35738289020960),(160,16783207357379012012678742896518774790),(166,139103322153165),(168,16711868569),(171,7969961814928219381892),(172,1117010915356508200),(175,6912614447),(176,490934145120706618),(177,88255274414892394825711620),(179,16712015912),(181,16913187028),(182,463926292661289037),(183,106114751766568),(184,139102650867857),(185,2040001),(186,846779545021481100),(187,11879686184),(188,1139534415010627648),(190,2150098845719262843409411208265734),(191,95118829191208),(192,106114751782952),(193,968380033495343144),(195,262462633281675482617090310160),(196,12953460776),(197,15638241320),(200,15638257704),(201,16711622696),(202,12953526312),(203,11879456808),(210,1044962118687047842),(216,722987208043732520057752944644),(217,1139533865390080096),(218,11879702568),(219,118209446797447),(220,1843393),(221,101165338624145),(222,125906698272808),(223,140752992198832),(226,1153045214363582679),(227,136904768684084),(228,138003206561990),(229,95118494408840),(230,1044962122311327879),(231,16980123769),(232,5704802357),(233,15503990999),(234,15089733919008555704326),(235,97318524297256),(236,123159664861280),(237,12416393256),(238,12415565864),(244,11745419304),(247,950348592085876873),(248,105016045478050),(249,10773348923201055662084),(250,10773348927599370608644),(251,15503515688),(252,125905692565544),(253,101716034101288),(254,7932847639952155000872),(255,125905154768936),(256,11208286248),(257,8560118009300832780328),(258,125905692565556),(259,125905155432500),(261,1139528367697166352),(262,1026915284114505769),(263,35737282355232),(266,53332153065504),(267,139104932773974),(268,9298172445675816059040),(269,8560118009300832550952),(270,14905446628855503986720),(272,9150449853403419287593),(273,17614360195767043623807583317662048274),(274,1044962121573064870),(276,30528587057082366291255337),(277,2150150839503587060190527094988818),(278,688374454119786135678038908934),(279,35738087759892),(281,18438074320190232779202568),(286,238718269719232517),(287,1040428281952796712),(288,262473817100029646079260827668),(289,127558852821127),(290,120411020501140),(291,1139547059529613432),(292,1117016417612955768),(293,15369781453),(294,140754468642868),(296,30226281675577079130800132),(297,1067471872701546632),(298,3910998007541573992485),(299,1459221261091119108),(300,97926681156481205154250756),(301,8560118003803140194344),(302,122407133819733020384477188),(303,139103322103968),(304,6789131438002434056233),(305,436884902009765913),(306,10805051408),(307,4058761112965068734508),(308,238713322386694149),(310,262473816066903880566762225684),(311,614089594669226572198767263864),(312,118761685459092),(313,117112150016204),(315,56631627472966),(316,274745968568901670),(317,1002751381052680664796064972806),(318,1139537713747878076),(319,123153423269975),(320,1153045214162247887),(321,1031425479670136872),(322,102266259734690),(324,15089914069592599502880),(326,463926289976598566),(328,9445872502344801230873),(329,118206560108584),(330,53882311630898),(331,32038895686785024890617876),(332,139103590695076),(333,15101255893),(334,923326994321678470),(335,122609976590540),(336,6612793470667110846540486774358041),(337,1062975421309026344),(338,122060220276873),(340,139103724937421),(341,495452590437032015),(342,846774597219033140),(344,9335083922380335226932),(346,53835701453303187070887597185087733764),(347,97926681120450758465191940),(348,423385098176864281),(350,2150175607070118121799148515008553),(351,137454054760658),(352,14899749018),(353,95507501194035058425798676),(355,71335183677961887726084121),(356,127008694296791),(357,117657945710616),(358,4095636594410358423596),(359,16711868456),(365,139103590449316),(368,436884899660726280),(369,119856499327016),(370,9335092958710741770265),(373,29139474259987),(378,14430150818),(379,1581108),(389,15101313240),(390,1466420),(391,1134990674685763605),(392,1134990678645547041),(396,963886881375723584),(397,136903425425432),(398,292766963879583761),(399,118211594543302),(404,140752589643984),(405,101715899752500),(406,846764700607750196),(407,1139534415682732192),(409,117658012811350),(410,846774597487591476),(411,846777896022474804),(413,77380550686333686760734917),(415,12752191654),(419,101166680678452),(421,16911859736),(423,12416393268),(424,16711622708),(427,14295908485),(433,12819243173),(434,272378848977420079788173148204),(435,15503605935),(439,238718270792998917),(440,69521647351997886754103337),(441,1139536064413335652),(443,6789185535631103828020),(445,549493036447866899),(448,1117010369560707136),(449,2150173131189781296628164591108116),(450,9335092958718191763509),(456,123709353992340),(457,106115557081250),(459,103915527094324),(461,139100905914530),(462,391842306787057683),(463,139103322226903),(464,104465953792135),(465,140754200363060),(470,16980090932),(477,106115691282594),(478,191321466445903),(486,67707741960662928678068360),(496,1139537163924217958),(497,14094074003),(500,15369609380),(506,32040223973969267557703684),(517,1459212463857246212),(518,1459221259950268420),(532,1468220762757849094),(533,12027772588649064611918),(535,135255434215631),(541,2150175606767886689423385835356192),(542,16913473632),(546,887265758219247657),(553,175654130839355399),(557,14429618323),(561,102266460979345),(564,1468225711097044998),(568,14942245541958624911366),(570,32040297616812779986280454),(575,1139533865389334624),(576,932334193106534532),(577,436884902143926289),(579,9445777926760881823889),(583,53332622811168),(588,3910998008641085620268),(601,15101239429),(602,1139536064412590180),(603,4021768548371941965830),(604,382841706414252057),(606,1026944425064693846),(607,846777896961876020),(608,14430101657),(609,9334881247200346013720),(617,932333093527847048),(618,1153049061714428077),(623,16980582615),(625,130857387614374),(631,139101174251673),(635,29140346839060),(636,1468287283748200454),(645,16711663668),(646,118210252128422),(652,981902929958592674),(659,118757994471557),(661,103366442385460),(664,139104933036245),(665,16980582613),(668,139100570034228),(670,122060287959238),(677,135252279681076),(678,6107619350),(686,14429986868),(690,136904768659609),(692,436900295306797089),(697,118761551708212),(700,14429610036),(701,46733271146501),(716,7859141735599918301236),(721,125906430828596),(726,122060220809414),(735,968358592548855860),(736,1031425481684066356),(739,139103590686772),(741,140754468692020),(745,127008022667411),(749,135251675521076),(750,16979796020),(754,139105000087740),(762,722987208486467894123423760388),(772,139100570148916),(775,959370087072161844),(776,7969952762092520382505),(779,135252682154036),(780,138544908255316),(783,123151745466452),(784,16913014880),(785,16912220224),(801,139103120875733),(804,8275497973018716158378332622676000),(807,200118431744044),(822,1648378493358686254),(843,1044962118283829335),(885,3911142140323983638597),(903,1751936540138848260),(904,118761685926023),(906,1787965337157812228),(907,3726656680787848798228),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(916,3318025),(917,292763115857453076),(918,8275485592107166030057297901273120),(928,123709555335328),(932,141304223498304),(935,3252517),(938,139104060399804),(941,3252519),(944,3350823),(945,1769972931565568044),(947,1783483730447679532),(949,1819512527466643500),(950,1842030525603495980),(952,876638),(956,15503655084),(957,14499618272979467206722),(962,116004785676310),(964,3350845),(965,16980222145),(971,6308765755),(972,3252549),(973,16039788606),(974,3318085),(978,3252551),(979,3318087),(980,3726535061606871801861),(986,1139538264174731440),(993,3318109),(1008,1153027619828400290),(1027,436871705521192977),(1054,138003005079700),(1070,1139506374109200529),(1079,292768063391211537),(1084,486444288650321940),(1096,454900949786730537),(1118,2150098844208105591415719610859524),(1122,1117012568181407864),(1128,67627347927078),(1130,391835709717291015),(1132,1116972980930379896),(1140,1013431976244936864),(1156,14295515289),(1162,15235268792),(1168,140752589619408),(1182,138003206545556),(1186,130306355789908),(1191,262470492037476332793191841836),(1194,14497259667),(1198,139104999669933),(1199,436900846203306001),(1201,1139515171947372722),(1202,101165808427141),(1209,127008090284242),(1215,2150185501824502583400235148558340),(1224,139100973138107),(1226,118761551667348),(1235,968383332164452484),(1236,135252279705663),(1238,292756517445337105),(1241,1139540459775164578),(1244,109407715909714),(1252,292763115857379348),(1253,140754468577468),(1256,33551491928950896100589612),(1257,1071984270166769830),(1261,16980385999),(1267,6510305342),(1269,6308741171),(1270,46733808001044),(1273,32946032782365363303489582),(1280,14497259653),(1284,972878685320454277),(1289,53332153090118),(1294,436884902143983641),(1298,454892702644117542),(1300,436900846270783557),(1306,463926291520200745),(1310,139103590523025),(1317,391830761445163027),(1318,454892702174330888),(1324,15503335559),(1325,8560329703775375245478),(1330,67077122302031),(1335,463893304023654407),(1336,382843355278901268),(1339,382835108740366361),(1342,14905446628856040955950),(1349,1819512527936544812),(1351,1139540460714180702),(1353,114905475432480),(1366,1745043),(1367,120409141018772),(1368,104464343261326),(1370,3910998007541573992492),(1371,9445849982155896750200),(1374,6494042131851214160008),(1378,144128933447737351),(1382,7382720599),(1383,118761685827731),(1387,1107983376008986718),(1397,14905446628855839596585),(1401,12819202210),(1407,123314344747336099095494722),(1410,127005942497415),(1416,10847149441632870662150),(1419,12348547111),(1420,1139548160517324962),(1422,56631627399206),(1425,1040455223477338247),(1428,2150185501824687095884667313881094),(1440,382843355748802580),(1442,91812442480676),(1447,139104060145843),(1449,414377896640176147),(1450,3910984495093021786156),(1451,16980385945),(1452,16980336855),(1455,3173137230899041058820),(1459,1004420928095387712),(1460,53332421550112),(1469,67076719501374),(1478,936845490254913669),(1481,25389877416324768745963524),(1490,6308634671),(1502,108312969494662),(1503,32038895664264827462058000),(1507,3099395315889445421062),(1516,32038858743756181790359570),(1519,56631425687559),(1521,382828510462550021),(1522,59380540940324),(1525,463924644199129120),(1526,1040450275608494216),(1529,15503909077),(1534,136354073288824),(1544,14942340134597927993410),(1545,14610298741271156064322),(1546,1108013067185807526),(1548,436899746557460497),(1556,1319612968828518444),(1592,120410819035284),(1610,136904567349432),(1615,140752589611168),(1618,118761551708293),(1628,6510272579),(1634,55529833930793),(1650,972878685320454279),(1652,1139538264443338916),(1659,14430150861),(1665,118761685901447),(1678,10773348927599706152964),(1680,123709958062288),(1687,10847149439983603220486),(1691,135254628827351),(1695,118210252030003),(1714,12349464742),(1717,1567303803656110161),(1721,292766964148019217),(1727,141303956013140),(1739,1071984268623061157),(1740,19948751844240868136501252),(1746,1153060608801571021),(1750,454892702778335252),(1760,454917444138770437),(1770,972878685320454291),(1791,55531914371117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2671530 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc00e81e901c9 0x1694185401d922a 0x153c054800b120a 0x2e054800b120a) (w 0x42014c5250052 0x75c55e4011802e 0x66c0c183108153 0xa400888b681bb)) (q (w 0x6ac093400b8016 0xa40058922824f 0x5bc0c080e48017 0xa60ca86c3024e) (w 0xbd2057c08f015d 0x2d4c5af4127802e 0x29c0a5806700da 0x2c2928b59003e))) (q (q (w 0x248c08381a111ae 0x20e445b812711d6 0x620adc029120a 0x77c137415d9a6e) (w 0x144c34f84ed14ee 0x189c32881070016 0x248c0838717121e 0x20e409388eb0016)) (q (w 0x5c142400b82b6 0x60e00b83ba82b7 0xe6a0c6c0170fc1 0x5c1cb41d7802e) (w 0x87e00b83928413 0x1662127c0170901 0x5c28c426f802e 0xa9e00b89b2850b)))) (q (q (q (w 0xdda15dc01715e5 0x5c0d242d3802e 0x28600b80a0834b 0x13ba16ac01710b9) (w 0x5c48442e7802e 0xde00b803685d3 0x7c20f7c01703dd 0x5c23141f1802e)) (q (w 0xbbe00b8b1885db 0x269a14ec0170539 0x5c07342f1802e 0x5e00b826081cf) (w 0x7143da82850249 0x2a092c54f0e02 0x26a44f5400b8192 0x23401f4261860a))) (q (q (w 0xfe313805707d2 0x25cc5fe81ef17d9 0x174c35f85571a6e 0x2360c183ea80af) (w 0x23620acc1590015 0x53e040814f08b6 0x444178844508bd 0xfc0a7890f02aa)) (q (w 0x149c5fe88c502ae 0x155c0d384c11a6e 0x245c0ac86c30016 0x75c0ba815a807f) (w 0x15c01f40a98152 0x5bc046400b8016 0x7201fc18d0356 0x57c11c40578576))))) (q (q (q (q (w 0x340c127408d8426 0x34c403881a829f 0xb3c2aa88ed061e 0x137c21e812709be) (w 0x137c41d40d38016 0x2c0a8800b01a6 0x165409089048017 0x87c1f340d38b1a)) (q (w 0x13a407541218356 0x5560cf8ac482a3 0x248a0a8c1511031 0x6920abc8b70022) (w 0x34c123415983ee 0x34e00588f91246 0x5141e981351651 0x10c487891b11ae))) (q (q (w 0x20e40ab81a1048e 0x5be00588f91246 0x55a075c19701d5 0x1c6a0bac83905c2) (w 0x19a437c41ef80da 0x1c5438d87671516 0x13a4075424f80da 0x51409a824f1032)) (q (w 0x34c0d08a4b02ea 0x2ab40b783890716 0x245c12388d71236 0x2c47c8923005a) (w 0x88a075c83902ae 0x235c075816f83ce 0x10c48789171236 0x55c0d08a4b048e)))) (q (q (q (w 0x23e4491802d1072 0x53455b40eb8016 0x3ac48284e50e02 0x3ae0058923048e) (w 0x5362598aad0045 0x2ea0bac7850a41 0x75c55740bb8862 0x110c03181850172)) (q (w 0x2ec4628643048a 0x103c20b807b0402 0x1940ba8063955a 0x68407d80d30292) (w 0x23e4075810711d6 0x1ee41c81570016 0x2e61e98d731515 0xf6405c82d102a1))) (q (q (w 0x235c03d81350e36 0x68407e81031236 0x55c00588f9155a 0x20e4075810711d6) (w 0x7c033824e80f7 0x194031852109fa 0x206200fc91b11ae 0xabc50e82d505ae)) (q (w 0x1c5438d87671516 0xe2400f8149026a 0x246c46b807b0716 0x3f408180fb01a6) (w 0x3ac08388eb0342 0x2c47c802d122e 0x5ba00fc83902ae 0x245c00f81a101fa)))))) (q (q (q (q (q (w 0x243c48d88d7005a 0x3ac08388eb0086 0x55c41c800b11f2 0x18e0fb8696803f) (w 0x23a200fc01f1245 0x13941c881ad0492 0x23ac07d801f120a 0xba441c80eb020e)) (q (w 0x7e0058923048e 0x63401f8181043d 0x19e1e283cc807f 0xcfa03dc0b51561) (w 0xccc41640b58402 0x34e10b88fa8177 0x88a075c43b0b71 0x55e0f3815185d6))) (q (q (w 0x20e04780830045 0x23e00f800b01a5 0x59c35e81930d91 0x36c0b54167803e) (w 0x7c0b386fb0016 0xe4298891881b7 0x22e201cc01f0d7a 0x7c0b986bd0a62)) (q (w 0x5be299801e82cf 0x5bc02181571221 0x59c0d0803901b6 0x23c2ca8cb90ee2) (w 0xe40b7843c8073 0x4c4544039803e 0x7c0b9808f0072 0x22ec473817c82af)))) (q (q (q (w 0xe400988d5073a 0x23c06d81570342 0x1c1c2b3892081b7 0xe400f88e109ca) (w 0xe6047801301b6 0x7c01c85331075 0x23c3188564811f 0xe418d408f803e)) (q (w 0x2ec009808f003e 0x2462005c0390016 0x1c455401f87c2 0xe60e888ba800f) (w 0x17f2047c17911d9 0x23ea02cc5fb00b2 0x89c19f4007800e 0x7343598b048177))) (q (q (w 0x654028820303fa 0x1460fb81910312 0x7a06dc1df047d 0x18e005852500c6) (w 0x27a085c10b11fd 0x22c204fc7ed1826 0xed450e40298052 0x43430c415782be)) (q (w 0x5be006810c82cf 0x52a0b9c4f71569 0x23ba0bac1450096 0x23c4704007800e) (w 0x1194281808282f3 0x153c27285a50a76 0x60621981910d7e 0x5140a581750459))))) (q (q (q (q (w 0x6360fb89d2830b 0x22c20b3c16711c1 0x2c0c9c919039e 0x7f60e788aa839b) (w 0x85e0e6800b17e6 0x4610b80111151 0x85e47d80511171 0x4c2008c1cd0022)) (q (w 0x1b541b6858716f6 0x2d7c55a82670202 0x5d45b4802b117a 0x4c608381450296) (w 0x12641918569004d 0x632111c107156a 0x1b5414b86f50cca 0x41c0988223060e))) (q (q (w 0x11846088a928263 0x161c1c684050f0e 0x3bc08083230a2a 0x1940158b5f0612) (w 0x41c0a2814b02ea 0x88e04a82e2831b 0x7dc4028a5b0b52 0x6440c6819f039e)) (q (w 0x9ac00581fd0866 0x6440fe84330262 0x73400882170016 0x60402888ac8023) (w 0x2c00880070326 0x253c608895e8023 0xed4061405194fa 0x404191858700a2)))) (q (q (q (w 0xb8c5af88130612 0x2da40ba80650056 0x41c25c814b028a 0x24640938b5911ca) (w 0x30e00581a1003e 0x138c35583af0bc9 0x6440fb805f02b2 0x135414f41318866)) (q (w 0x5641128a5b02ee 0x10cc098870d03ee 0x6442d7800b0d8a 0x8c35582428263) (w 0x5dc32c80af05de 0x6940fb819104ea 0x2be0fb8191155a 0x564175817701b5))) (q (q (w 0x5d4032802b16be 0x237c083814b028a 0x64409888fb015e 0x2be1e381a10186) (w 0x1acc332858d15ad 0x7dc02f84e314b6 0x30e21986bf0322 0x16c6d2867103ad)) (q (w 0xca400c40db8e02 0x13943808c1501b6 0x23ec47781f70d82 0x2bc08581910186) (w 0x22ea008c0150022 0x232c45f81d117e6 0x25540a78018815f 0x2d6467b85491402))))))) (q (q (q (q (q (q (w 0x4c60e788a88187 0xb2401b80db0031 0x2bc008403791fa 0x5340418b228023) (w 0x18c13f855b155a 0x149400f819102d6 0x4407980638016 0x3c447240118016)) (q (w 0x42a057c0fb020e 0x13dc014838b04c6 0x6740864029815e 0x53e15d850c81e7) (w 0xa1c0fb805f0d66 0x4401484330322 0x5660fe800a8053 0x8c04e812b0151))) (q (q (w 0xe1204ec1a9155a 0xc9c20288f103be 0x237c0838b4100a6 0x203404a8a59013a) (w 0x5641c582871ae6 0xa400f8011005a 0x18c47d40118016 0xad2008c0290022)) (q (w 0x4e412e830901de 0x239438e879d0096 0x87413481450296 0x73408581a1024e) (w 0x5400888cb015e 0x15411940298a4a 0x27626e80e080c7 0x134a054c1cf0015)))) (q (q (q (w 0x2be00c8b67054a 0x12940f3840514e1 0x2bc1548661115e 0x9943bc809d0146) (w 0x41c403880516b2 0x1b1405482211152 0x74c45640a38016 0x28e5f980a30152)) (q (w 0x123c2dc82b71ad5 0x1a8436986ef0b76 0x36b4118812f143a 0x5f418482eb01de) (w 0x9a40a2814b0096 0x8743e1879d0512 0xcc03a40af8342 0xcc52688e28067))) (q (q (w 0x1ac1d7814900aa 0x41c07e817d0ef2 0x149400a81a1015e 0xe436283c70442) (w 0xa400880a317e6 0x14940b340338016 0x163413e85ac80ab 0x186c01b8dad04c2)) (q (w 0x10cc3bc83af05ca 0x2fcc36189ad00aa 0x524031817c806f 0x1cc0ce82df063a) (w 0xdc08380fd00aa 0x8845f980390066 0x1b1401480a3078e 0x2c29280150022))))) (q (q (q (q (w 0xce0e788ae8053 0x6c067821f02f5 0xc542d4818f06ce 0x296401180e302ca) (w 0x13a45c68433077e 0x201c40d81c10602 0x22e45f988ed020e 0x22e400889190c42)) (q (w 0x296401140378052 0x153c2738acf007a 0x2bc4d689071036 0x2fcc4768107006e) (w 0x236c48f89190866 0x7f2014c0110052 0x2c014801f005a 0x20f41d7895c806f))) (q (q (w 0x2ab401184170ef2 0x3f438d88df0092 0x87413480fb020e 0x23d400f81a1015e) (w 0x203201ec00b117e 0x255401189ad14b2 0x9ca02ac4b30ab6 0x14741c886b1085e)) (q (w 0x1b042ad805501f6 0x36c2d0801880ab 0x70c197861b04be 0x41c4d6880d09ce) (w 0xf4477805511be 0x1b1401b83c70442 0xa400f802d0022 0xacc0c3402d8016)))) (q (q (q (w 0x36b4512830713d6 0x10c34b89110422 0x5ac48f88070c36 0x162a01bc8fb0b2a) (w 0x15342dc848f0f9e 0x1ac09f814303aa 0x244410881e7046e 0xdc30d80430d2e)) (q (w 0x236c00f80110b2a 0xa447d801302d6 0x9fa01bc02d0016 0xa447d80370372) (w 0xde01688b90016 0x16540d080d10455 0x206c1d8886e807b 0x9fc0a68a590176))) (q (q (w 0xdc1e38221007a 0x236c00f80110d8a 0xb447d816b123e 0x2292008c00b0052) (w 0xe1c373401f839e 0xb1c35581070646 0x1b9c1c3857a8053 0x144c249858507ea)) (q (w 0x1a6434f8a650a2a 0x194416386ab0052 0xb6083800b0066 0x1dec3b087a30541) (w 0x2fac120858715fe 0xde2e8801516d2 0x65c02acb590035 0x67c402809509d2)))))) (q (q (q (q (q (w 0x5401b802c80c7 0x2fc0548063020e 0x4406180390262 0x4c2031c1590016) (w 0x2c0318013001a 0x57c1838bbe80c7 0x5046ff88071b5a 0x2f9424a80c7178e)) (q (w 0x28d42e88a6f05d6 0x10c0198cc503ce 0x4403180150a12 0xca03ac00b001a) (w 0xb6005802d0c4e 0xc9c203830702c1 0x79c51a8dad10f2 0x540988107005a))) (q (q (w 0x18c03a800b0a4a 0x3a400a402d8022 0xb40e783188067 0xa82016c00b00ea) (w 0xc242fa85d117d6 0x1d6c0c2813900da 0x1ca438e87a70e9e 0x52c0ba876b0ece)) (q (w 0x68411789c9028a 0x18c07d80f080c7 0xb4019852502ae 0x2e2036c00b0022) (w 0x140c18f407594fa 0x33a400c8285177a 0x2f7c2e782a30496 0x1d438d804902aa)))) (q (q (q (w 0x251405f81570342 0x1d438d810511c6 0x3f45ac82231016 0x55c03181070206) (w 0x1b401c85250342 0x44016800b0066 0x64142831e80db 0x25667483e90d62)) (q (w 0x1c940a4807500ed 0x4140428b5f0e36 0x40c07e804311e2 0x22fc0d0815700c6) (w 0x18a03bc00b001a 0x1d2051c8df020e 0x1194105806504f6 0x284c21180bf0446))) (q (q (w 0x3ac263857109ea 0x2f410a80d10b76 0x55c05180130b2a 0x15bc03b80390342) (w 0xb42d786c500ee 0xcc005806d0022 0x3a447a40658016 0x2044176805c80db)) (q (w 0xd0c48a83130532 0x52c11883d70762 0x79c0ef81a1135a 0x2d6404a405d8d86) (w 0x17408388e30c4e 0x5440ef81e7024e 0x68436283c70442 0x19401680110066))))) (q (q (q (q (w 0x49c01c405d8016 0x41c4f6403980ba 0x194446f84050052 0x12d402182db0c4e) (w 0xf40a881df03ce 0xa600580330342 0xe401480d7117d 0x19401680110016)) (q (w 0x3fc073853c8053 0x29da016ccf70a92 0xe608382510362 0x73c3a48c9f1159) (w 0x974077825880bb 0x1d343a9870f0f3a 0x1be201cc1070072 0x9dc257825501b2))) (q (q (w 0xa5437586d513a2 0x14540b686a103da 0x3bc17581010646 0x174400581070612) (w 0x5d4015803916be 0x19608381450296 0x2c7203bc05d0015 0x136083804f009a)) (q (w 0x1494032819b00ed 0x149400a802d02f2 0x14006808e80cb 0x5e2003c47f000e) (w 0x1c016806503a2 0x73c45640658016 0xae203bc00b0536 0x1f2416183bd0706)))) (q (q (q (w 0x10343cf87990f12 0x3bc08085150926 0x41c128803316be 0x5140ba82690016) (w 0x66c02e408f820e 0x19403b8179011e 0x17600580070a4a 0x23411d830702e5)) (q (w 0x1c40f2836f0af6 0x1e7412b4071820e 0x2ad43b580270196 0x94453b4027820e) (w 0x46a046c10714de 0x23e334821301b2 0x36b4193830704d9 0x41c019805d03ce))) (q (q (w 0x23c003807702f2 0x2c00f800b00ca 0x34bc3338428800f 0x8f434e801f80b2) (w 0x1c7400180010272 0x1d8c3ac876b0f4e 0x17fa000c015045e 0xe0278bdf08a6)) (q (w 0x17d434e83090e36 0x1dac38c874d0002 0x51a000c22f002a 0x7ac0018b5f1b32) (w 0xc8c193869d0612 0x44e4838b033a 0x1dac3d3801e8003 0x2382001c7630eb2)))))))) (q (q (q (q (q (q (q (w 0x7e01480c9005a 0x10ac2ce87a50fa5 0x1a5436985fb095e 0x19a41da86f50df2) (w 0xe0298002805b 0x12e400085d1009a 0xb400f81070003 0xa40038525002a)) (q (w 0x62c043401f8022 0x8bc001404f8ab6 0x13e458840038ba2 0x26543ac87a304e6) (w 0xc07d80850a3a 0x8c024804f11e2 0x156c4aa84b30106 0x2c23f806d11be))) (q (q (w 0x4cc0f74003800e 0x13e0a2814b02ea 0x3f438d81351589 0x3cc03a804f0206) (w 0x1c001800d021a 0xe005847f00da 0xb41eb800d01e5 0x1c001815f076a)) (q (w 0x2001c00b08fe 0x14000c107005a 0x2c00f806d0006 0xe0088029000e) (w 0x52c015804b0071 0x22ea00fc107028a 0x74446188bf0536 0x8a015c00b01ae)))) (q (q (q (w 0x1b0c3888ca50182 0x17c4470854909f6 0x2dc00c402d8192 0xdc420280d48073) (w 0x2d6401c8a3d014a 0xa4425e4039901e 0xe42928701073e 0x1c0168107135a)) (q (w 0xbac38d40398be2 0x79c2e88dc1009a 0x1cac3b580390097 0xac01681070972) (w 0x2c0038033011e 0x11fc0b7810e805b 0x2c5c1eb4039896a 0x1cc0ce82df0472))) (q (q (w 0x2c003802d0072 0x31c4f981408073 0x29bc1758be5092a 0x1c01c81e7146a) (w 0xe6005808f0056 0x12c23f810f0969 0x41c25c872b0ed6 0xcc0168039000a)) (q (w 0x1b140018221011e 0xa40158007078e 0x23b2001c00b0022 0x86a003c003024e) (w 0x2ab4090808303d2 0xc45c8195077e 0x23b445c8189017e 0xcec23040298006))))) (q (q (q (q (w 0x20c21180bf0086 0x2b345568a130cca 0x16ec07584c709ea 0xf1c0d0870d042a) (w 0x247c46d86c50052 0x23ec2ca88ed0b5e 0xa60058003000e 0x4242748b8d0045)) (q (w 0x6ac403881b0602 0x236c48f803d1172 0x28d425b8be48057 0xac021891103ce) (w 0x2f40688029155a 0x23b400388fb0b2a 0x7a003c0110006 0x41c45c80dd006e))) (q (q (w 0x44009850902d6 0x7e00188db000e 0x247c00f815700c5 0x1c00981070006) (w 0x5a400d401f8022 0x5ac2c682a50582 0x6e27483010a12 0x19a410988d10de5)) (q (w 0x2340f080268053 0x134136897e804f 0x6c15c8029004e 0x236c48f88b900e2) (w 0x6e08388071036 0x79c2c380ef056d 0x5d43ce825d0e36 0x29c5f1821d02a2)))) (q (q (q (w 0x41c00f801b0342 0x247c46d8011000e 0x26410c40078006 0x2ab404180bf0232) (w 0x6e483855b035a 0x50200fc1b91171 0x3442458151079e 0x8640f38a350c22)) (q (w 0x10c08c89110b1a 0x188c0a681ad0092 0xa6c2ad88fb0036 0x247c46d801111da) (w 0x6e0018007120e 0x247c46d80010c45 0x169469040018026 0x7c4d6881b09ce))) (q (q (w 0x41c0b5854f0002 0x1c483801b0a12 0x62000c0030022 0x1d0449e8273057e) (w 0xe0d6855b0722 0x75c140805b0031 0x4940da8701038a 0x441d80bf0a9e)) (q (w 0x462198090800f 0x174402c8beb0c91 0x20d43b681151062 0x34fc190401b9066) (w 0x25400e81f303f6 0x1d34008801b0bae 0x1b0c1d883b30e32 0xf6416e82d707a6)))))) (q (q (q (q (q (w 0x88c3fd80ad0af6 0x20d40618b591056 0x1c417883b017e 0x2ca008c001105a) (w 0xfb40df81830cb2 0x2d640d5803f0032 0x2fc416878b074e 0x4441287030312)) (q (w 0x1792008c0011076 0x7dc02f84e30d56 0x253a00dc0bf0866 0x22c5f5876d0e5a) (w 0x20d408a88310ba2 0x7600088331056 0x15c0fd8b4f0a19 0x194404a81f90576))) (q (q (w 0x2fc361801b003a 0x30c4158b6916b2 0xe2c1c480ad0002 0x2d641118011070e) (w 0x20b4003882f1076 0x73c41240078002 0x2c000883b000e 0x4601a8018800f)) (q (w 0x1c005800101e9 0x4064882e800f 0x6e000800b0596 0x36b438b82bd04c1) (w 0x6c0008835022a 0x2ac00c401d800e 0xebc13e831f0a8a 0x2d6436184330ef2)))) (q (q (q (w 0x1e5c0148718803f 0x193c3ee87e51822 0x20cc51a8be5080e 0x5c00e80fb003e) (w 0x1b0c0e788250442 0x79c41a81150d8a 0x6c41d81271056 0x20c4000800b000e)) (q (w 0x4200bc001105a 0x2d643138171016e 0x120c58b82348023 0x77c00887fb05be) (w 0x20941108b59012a 0x5c31386c5039e 0x2c41680070036 0x407a80011076))) (q (q (w 0x2d5c47d40018016 0x13040ae400783b2 0xd8c10d40178aae 0x80405f833f04b6) (w 0x25940a981110162 0x40ed81a7012e 0x765ab88e08037 0x200fc38b00a1)) (q (w 0xbbc476402784e2 0x101426d845e8053 0x13b40db80290a2a 0x1c440e482530d6a) (w 0x47414e82f10102 0x436180170222 0x155c093802701f6 0x1c00040178002))))) (q (q (q (q (w 0x1e40334007802e 0xe1c0eb8041101a 0x69c00b81d90036 0xba400040278002) (w 0xae00b88df0053 0xe2400f85871831 0x68c0208b69041e 0x76400d813b022a)) (q (w 0xa9a00fc0170002 0x5c04980670396 0xb600081a70ca2 0x75c01382bb00f5) (w 0x9e00081a7075e 0x72c0ad82bb1321 0x400b809300ce 0x82c0d380270067))) (q (q (w 0x23d41738319003e 0xac284800b0002 0x1a00fc01711f6 0x4da003c01f0b5e) (w 0x19b421385f306f6 0x2b3407686d31426 0x3ac38e87f309ea 0x83c10a821d0512)) (q (w 0x1654016820b0346 0x45447381d90036 0x23b400b80010276 0x2c00380050052) (w 0x1e742058a34803f 0x123c037806908ea 0x8ec512820f043a 0xcc10582df0346)))) (q (q (q (w 0x16543cb83870716 0xa447381d9034e 0x5c00d81e70002 0x9e0058007000a) (w 0x2244114848d1451 0x7642ca801b004e 0x2c0028001002e 0x23b400f88e3000e)) (q (w 0x2c00380050052 0x16bc00e80008037 0x2c00380050052 0x1c002802911da) (w 0xc6200dc01b0016 0x5c476800105ce 0x2c00280290036 0xeb43734001800e))) (q (q (w 0xcd2003c001000b 0x4b41d685730d6a 0x24f4003400b8002 0x6e000824c802f) (w 0x5e000812d002d 0x7600080df1059 0x80c12d81f10741 0x7e000820103ba)) (q (w 0x194467486ab0009 0x4c06940058002 0x1f40448022804f 0xae00083468053) (w 0xcda016c0010669 0x409640338002 0xde0008112806b 0xc3201cc0010655))))))) (q (q (q (q (q (q (w 0x40fa403d8002 0x1260008204807f 0xeb2025c001040d 0x4295404d8002) (w 0x146000850a809f 0x822029c0010a71 0x41d140578002 0x16e000854a80b3)) (q (w 0x15e202ec0010ab9 0x45ec405f8002 0x1960008b5480c7 0x26a033c0011725) (w 0x413740698002 0x1be00084be80db 0x16fa038c0010b45 0x42e040758002))) (q (q (w 0x1e600085c680ef 0x347203dc0010b95 0x42ed407d8002 0x20e00085dc8103) (w 0xb4a042c00102c5 0x430440878002 0x22e00084c28113 0x112046c0010c1d)) (q (w 0x400440458002 0x23e00081c68013 0xbda048c0010695 0x406240938002) (w 0xc60008030812f 0xd3a04cc001022d 0x41a8409b8002 0x296000811e8147)))) (q (q (q (w 0xcb2053c0010251 0x40ff40a98002 0xbe000802e8157 0x5fa056c00103b9) (w 0x40de40af8002 0x2ce00082828163 0x8205bc0010245 0x414940218002)) (q (w 0x2ee00082b08173 0x185a05ec0010559 0x375401140018002 0x21205fcce51412) (w 0xa3c03240c180d6 0x19410882788187 0x1dc04c8022818b 0x7c05680b3007a))) (q (q (w 0x7e05880ab0316 0x134027804901c9 0x13e361809b0102 0x1de31387550129) (w 0x180453280f915d5 0x1a3433288d1019a 0xb7c40584e90c4e 0x53c108823505a2)) (q (w 0xf40ef804914de 0x239400f8525002a 0x1da04ac0090086 0x13c4158095009a) (w 0x251403c804311c2 0x13e02188ed0bae 0x1fea03bc0a31929 0x7c24180118022))))) (q (q (q (q (w 0x7c16f8010812b 0xf6406182348023 0xecc28682110022 0x20c41780950762) (w 0x83c2928015007a 0x4600f8091005e 0x53c37a821111a1 0x13a434884870cca)) (q (w 0x287424182d11036 0x256313801f007a 0x9744688a6515fd 0x214348806b0cca) (w 0x1d9c40d874f09d2 0xb6416f8aeb0eda 0x5400f85d705a2 0x189c46d804f0a4a))) (q (q (w 0xa3c614803e8133 0x26401fc3d9046a 0xec41d9850d0422 0x5401e85d7012a) (w 0x13c5f1820f0a4a 0x241c386801f005e 0xf8a04ac011078e 0xb140cc802301ee)) (q (w 0x1e5c0ad858d036e 0xaec01e814f06d6 0xaec1a1803900ca 0x4f400280490096) (w 0x54361803d07a6 0x7c017820f0a4a 0x13cc15b40398c4e 0x11c412e871b0b0e)))) (q (q (q (w 0xfec2ff40998f3a 0x1d3c06040ab87ee 0xb6457587670132 0x149400a801f0bae) (w 0x26454540b1809e 0x8e411a806b051e 0x2ac059c0b107b2 0xec41d9850d0422)) (q (w 0x149400a803d0bae 0xbc0278be3041e 0x2540088039003e 0x1be434a82aa8073) (w 0x1a3433286f506ca 0xb4416f880f09d2 0x2ae10783d7027a 0x234430084690de5))) (q (q (w 0x214346806b0cca 0x203c3d3874f09d2 0xb6416f8aeb0ece 0x5400f85d705a2) (w 0x1434108803f0c4e 0x189c05583b10766 0x149400a803d0bae 0xbc0278be3041e)) (q (w 0x25401c8651003e 0x33405840398022 0x53c34682110cca 0xb44409804909d2) (w 0xf450e8483000a 0x7c0278be3041e 0x194400488cb005e 0x84405940058c4e)))))) (q (q (q (q (q (w 0x141d883b30a1a 0x149400a803d0bae 0x7c0278be3041e 0x23fc00488cb005e) (w 0x4401c80091232 0x6dc4b1815a800b 0x4601e805f0046 0x13a402f802900a9)) (q (w 0x1606480048053 0xe602580a70059 0xfe02880710575 0x29ba002c0770009) (w 0x1dac3a7809900fa 0x1a3433280cd0ece 0xb6416f880d09d2 0x2f8c10785d705a2))) (q (q (w 0x23cc45f80150c4e 0x237c00f801d0012 0x26002802f0086 0xf641c386a30dcd) (w 0x12601786510012 0x83c01e80c50691 0xec41ec836d002a 0x43c0d9800907ae)) (q (w 0xbc021816b0ca2 0x6cc0248005003e 0x10c002816b021e 0xfe051803e8013) (w 0x20ac024c08302d5 0x2400980050086 0x8ec039820a8097 0x1a340ef82d105da)))) (q (q (q (w 0x1aac36c86650532 0x7c02186e7151e 0x16ec263804d0c4e 0x13e002802f0b2a) (w 0x2514027807911c1 0x10c00285d702d6 0x24009804b0012 0x2601e8038800b)) (q (w 0x10c29280930701 0x1c40724039800a 0x17441280810136 0x1401c801d0d86) (w 0x13415d8010803b 0x201417c80ba8023 0x4402280fb100e 0x7c01e804d0012))) (q (q (w 0x22ac45c801d000a 0x22ac0648005115a 0xe02004c093000a 0x2429280050086) (w 0x8a002c03f0126 0x8a004c08d00de 0x2bc043401d816e 0x7e36180810136)) (q (w 0x6bc01cc557017d 0xaec00f84831016 0x1b0c04d80010762 0xe1c0188032803f) (w 0x3941d883d3015e 0x2b405c805b0686 0x49c00f882b00d2 0x14361802f007a))))) (q (q (q (q (w 0x8040268008803f 0xf401082bb067e 0x20b403488fb015a 0x1400f88df05d2) (w 0x49c45540098c3e 0x192004c0091152 0x22c048401f8516 0x72018c0b9015a)) (q (w 0x29404b83e300ae 0x2b436180310102 0x2e9400f401d8172 0xec41eb83d30f2e) (w 0xbc361803d0686 0xdf4057815a803f 0x8c01b80750066 0x78c5a24031816e))) (q (q (w 0x1041d880650a1a 0xce01e82df0906 0x4401bc07f0045 0xcc3fd81a90152) (w 0x131c418804d00be 0x1e5c2dd809b1076 0x14017820f003e 0x120c1d980328023)) (q (w 0xda00fc02f041e 0x6a405480a1013a 0x17c5ac801f0ff6 0x244041804d1062) (w 0x74008858d000a 0x8c01582ba8023 0x1b0c01e805f0686 0x1a400ec0b9015a)))) (q (q (q (w 0x1400a8011003f 0x2e402b80308023 0x20bc04080010136 0x2940dd402b8d86) (w 0xf5c16f880f0136 0x20bc00083b10056 0x8a000c02f0d86 0x53a011c08900a6)) (q (w 0xa1c16c81e3168a 0xb44014402b807a 0x19418e83d9101e 0x203a018c02f120e) (w 0xf5c16882df0052 0x83c48380310766 0x23f400a802b005e 0x140088001003a))) (q (q (w 0x20940d380388003 0x22b400f88250136 0x242000c0050002 0x2d2008c82d0106) (w 0x5601080230576 0x44034816b015a 0x24284800111de 0x3592000c093000a)) (q (w 0xf403680ad03d2 0x540b54009815a 0x405685250012 0x2c32c820c8013) (w 0x2e0028a01002e 0x24400688390ac6 0x18a008c0010012 0xa5429785f9051a))))))))) (q (q (q (q (w 0x165427a89e7159a 0x4c07540158ba2 0x1ea438a40178342 0x2b3400a809f059a) (w 0x123c00b80158da6 0x3443cb8215001e 0x247c46d820f11aa 0x140d085951222)) (q (w 0x2ff43cd8d96802f 0x7602686590eaa 0x13b45fe89b908c1 0x11c01d835718e2) (w 0x342ca801d041a 0x194030401d800a 0x83413a828705aa 0xf4026802d1236))) (q (q (w 0x19c0a4401f800a 0x6a440c8073135a 0xecc00f8025017a 0x235c009801d076a) (w 0xb40d088d5001a 0x1a00ec03d009a 0x743408455107a 0x401a801b0016)) (q (w 0x22e2003c001002e 0x4400388b7001a 0x122003c0090002 0x2e00080070a4a) (w 0x854247801501d5 0x2354068800f041e 0x1e5c005882b0342 0xdcc45488e71176)))) (q (q (q (w 0x1494009800702d6 0x1400080090b2a 0x1584318808e800b 0x18c402c4007800a) (w 0x429280271afe 0x160498007000a 0x413f85331209 0x2382003c005120e)) (q (w 0x1400080070026 0xe01a80028003 0x62002c0c90001 0x13403d89cb13b6) (w 0x23ec00080078e02 0xc0004005800a 0xc003816a8007 0x285250002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h75 h78 h79 h91 h100 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2671530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u100 Z176 100),Z4026,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u120 Z2896 120)⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,(R u120 Z1228 120),(R u121 Z2102 121),(R u120 Z3304 120)⟩,⟨(R u79 Z752 79),(R u85 Z1490 85),(R u101 Z2320 101),Z3599⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z971 91),Z1763,Z2682⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z498 78),(R Z4159 u62 62),(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2168 u110 110) u122 122),Z3328⟩,⟨Z796,Z1539,(R u79 Z2412 79),Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z570,(R u91 Z1389 91),(R Z2220 u75 75),Z3428⟩,⟨(R u78 Z817 78),(R u79 Z1587 79),Z2471,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u100 Z1867 100),Z2799⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,(R Z1206 u56 56),Z2052,(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1432,(R u100 Z2263 100),Z3506⟩,⟨Z894,Z1640,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,Z930,Z1732,Z2641⟩,⟨⟨(R u100 Z180 100),Z4031,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2906 120)⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,(R u57 Z1245 57),Z2117,(R u120 Z3308 120)⟩,⟨(R u79 Z764 79),Z1501,(R (R Z2353 u14 14) u62 62),Z3604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R Z1787 u36 36),(R u120 Z2686 120)⟩,⟨⟨(R u78 Z291 78),Z4068,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨(R u78 Z502 78),Z1325,Z2183,Z3357⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1543 78),(R u79 Z2421 79),Z3651⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1023,(R u100 Z1850 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z377 u136 136),Z4088,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1169 85),Z2020,(R Z3100 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 (R Z1393 u75 75) 91),(R u100 Z2251 100),Z3449⟩,⟨Z822,Z1608,(R Z2485 u110 110),Z3745⟩⟩,⟨⟨⟨Z147,Z4007,Z147,Z147⟩,(R u21 Z1049 21),(R u37 Z1873 37),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z414 1),Z4119,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,(R u120 (R u100 Z2056 100) 120),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1446,(R u100 Z2267 100),Z3522⟩,⟨Z899,Z1654,(R Z2589 u122 122),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,(R u100 Z1750 100),Z2646⟩,⟨⟨Z184,Z4037,Z184,Z184⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2910 120)⟩,⟨⟨(R u78 Z486 78),(R Z4146 u62 62),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u79 (R Z772 u75 75) 79),Z1527,(R u63 Z2385 63),Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u100 Z1798 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u79 Z331 79),Z4072,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨Z509,(R Z1337 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u79 Z809 79),Z1553,Z2437,Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1029,(R u100 Z1855 100),(R u120 Z2790 120)⟩,⟨⟨Z385,Z4092,Z385,Z385⟩,Z1182,(R u120 (R u100 Z2043 100) 120),Z3105⟩,⟨Z607,(R u91 Z1424 91),Z2255,Z3493⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨Z155,(R Z4014 u62 62),Z155,Z155⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨⟨(R Z429 u137 137),Z4125,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1220,(R u57 Z2070 57),(R u63 Z3231 63)⟩,⟨(R u78 Z705 78),(R u21 Z1458 21),Z2276,Z3546⟩,⟨Z904,Z1658,Z2594,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z962 u27 27),(R u100 Z1754 100),(R u120 Z2678 120)⟩,⟨⟨Z188,Z4042,Z188,Z188⟩,(R u85 Z1103 85),(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z492 78),(R Z4152 u62 62),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1293,Z2158,Z3323⟩,⟨(R u79 (R Z776 u75 75) 79),Z1533,(R u63 Z2394 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1808,Z2700⟩,⟨⟨(R u79 Z343 79),(R Z4077 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1369 91),Z2201,Z3420⟩,⟨(R u79 Z813 79),(R u91 Z1580 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u100 Z1861 100),(R u120 Z2794 120)⟩,⟨⟨Z400,Z4098,Z400,Z400⟩,Z1193,(R u100 Z2048 100),(R u121 Z3138 121)⟩,⟨(R Z615 u75 75),(R u91 Z1428 91),Z2259,Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z3765⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2887 120)⟩,⟨⟨(R Z455 u75 75),Z4130,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u120 Z1224 120),Z2086,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u78 Z720 78) u110 110),(R u85 Z1475 85),(R u37 Z2287 37),Z3557⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),Z2613,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u101 (R u65 Z1704 65) 101),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u100 Z177 100),Z4027,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u120 Z2899 120)⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,Z1229,(R u121 Z2106 121),(R u120 Z3305 120)⟩,⟨(R u79 Z754 79),(R u85 Z1493 85),(R Z2325 u110 110),Z3601⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z979 91),Z1765,(R u100 Z2683 100)⟩,⟨⟨(R u78 Z287 78),(R Z4048 u62 62),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨Z499,(R Z4165 u62 62),Z499,Z499⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2169 u110 110) u122 122),Z3351⟩,⟨Z797,(R u78 Z1540 78),Z2413,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,(R u100 Z1846 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z372,Z4085,Z372,Z372⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z576,(R u91 (R Z1390 u75 75) 91),(R Z2221 u75 75),Z3430⟩,⟨(R u78 Z818 78),(R u91 (R u79 Z1591 79) 91),(R Z2482 u110 110),Z3697⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4004,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1045 21),(R u100 Z1868 100),Z2804⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1213,(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1434,(R u100 Z2264 100),Z3517⟩,⟨Z896,Z1642,Z2574,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,Z931,(R Z1734 u36 36),Z2642⟩,⟨⟨Z181,(R Z4032 u62 62),Z181,Z181⟩,(R u21 Z1078 21),Z1905,(R u120 Z2907 120)⟩,⟨⟨(R Z480 u14 14),Z4142,(R Z480 u14 14),(R Z480 u14 14)⟩,(R Z1256 u27 27),Z2122,(R u120 Z3310 120)⟩,⟨(R u79 Z765 79),Z1511,(R (R Z2354 u14 14) u62 62),Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R Z1788 u36 36),(R u100 Z2687 100)⟩,⟨⟨(R u78 Z293 78),Z4069,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨(R u78 Z503 78),Z1328,Z2185,Z3359⟩,⟨(R u79 (R u78 Z806 78) 79),Z1544,(R u79 Z2426 79),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1024,(R u100 Z1852 100),Z2753⟩,⟨⟨(R Z378 u136 136),Z4089,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1170 85),Z2026,(R Z3101 u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 Z1421 91),Z2252,Z3475⟩,⟨Z823,Z1609,Z2486,Z3746⟩⟩,⟨⟨⟨Z149,Z4008,Z149,Z149⟩,(R u21 Z1050 21),(R u37 Z1874 37),(R u63 Z2826 63)⟩,⟨⟨(R u1 Z415 1),Z4121,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1217 120),(R u120 Z2057 120),(R u63 Z3225 63)⟩,⟨(R u78 Z651 78),Z1447,Z2268,Z3524⟩,⟨Z900,Z1655,(R Z2591 u122 122),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u100 Z1751 100),(R u120 Z2674 120)⟩,⟨⟨(R u100 Z185 100),Z4039,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1084 21),(R u37 Z1910 37),(R u120 Z2911 120)⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u79 (R Z773 u75 75) 79),(R u78 Z1529 78),Z2387,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1799 100),(R u120 Z2691 120)⟩,⟨⟨Z332,Z4073,Z332,Z332⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨Z516,(R Z1338 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3413⟩,⟨(R u79 Z810 79),(R u63 Z1557 63),Z2439,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1030,(R u100 Z1857 100),(R u120 Z2791 120)⟩,⟨⟨Z391,Z4093,Z391,Z391⟩,Z1187,(R u100 Z2044 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z612 u75 75),(R u91 Z1425 91),Z2256,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2511,Z3753⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1880 37),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z714 78),(R u21 Z1461 21),(R u37 Z2278 37),Z3551⟩,⟨Z906,Z1659,Z2606,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3916 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z967 91),Z1755,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4043,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,Z1294,(R (R Z2164 u110 110) u122 122),Z3325⟩,⟨Z777,(R u78 Z1536 78),(R u63 Z2399 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3938 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z344 79),Z4081,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z3028 121)⟩,⟨Z565,(R u91 Z1372 91),Z2217,Z3422⟩,⟨(R u78 Z814 78),(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R u100 Z1864 100),(R u120 Z2795 120)⟩,⟨⟨Z401,(R Z4099 u62 62),Z401,Z401⟩,Z1194,(R u120 (R u100 Z2049 100) 120),(R u121 Z3150 121)⟩,⟨(R Z616 u75 75),(R u91 Z1429 91),(R u100 Z2260 100),Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),Z1635,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u120 Z2890 120)⟩,⟨⟨Z459,(R Z4131 u62 62),Z459,Z459⟩,Z1225,(R u121 Z2093 121),(R u120 Z3301 120)⟩,⟨(R (R u78 Z721 78) u110 110),(R u85 Z1478 85),(R u37 Z2290 37),Z3559⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3903,(R u1 Z6 1),(R u1 Z6 1)⟩,Z927,Z1712,Z2630⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R u120 Z2902 120)⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,Z1235,(R u121 Z2109 121),Z3306⟩,⟨(R u79 Z759 79),Z1496,Z2330,Z3602⟩⟩,⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u91 Z980 91),Z1782,(R u120 Z2684 120)⟩,⟨⟨(R u78 Z288 78),Z4065,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1109 85),(R Z1957 u110 110),(R u121 Z2936 121)⟩,⟨Z500,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3352⟩,⟨(R (R Z801 u14 14) u15 15),Z1541,(R u79 Z2415 79),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,(R u100 Z1847 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z374 u136 136),Z4086,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1167 85),Z2009,Z3052⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 (R Z1391 u75 75) 91),(R Z2222 u75 75),Z3443⟩,⟨(R u78 Z819 78),(R u91 (R u79 Z1596 79) 91),(R Z2483 u110 110),Z3742⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,(R u21 Z1046 21),(R u100 Z1869 100),Z2806⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1214,(R u120 (R u100 Z2054 100) 120),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1437,Z2265,Z3519⟩,⟨Z897,Z1643,Z2586,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,(R Z1735 u36 36),Z2644⟩,⟨⟨(R u100 Z182 100),Z4035,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2908 120)⟩,⟨⟨(R Z481 u14 14),Z4143,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u121 (R u91 Z1265 91) 121),Z2124,(R Z3313 u127 127)⟩,⟨(R u79 Z770 79),(R (R Z1524 u14 14) u62 62),Z2382,Z3608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3930,(R u1 Z40 1),(R u1 Z40 1)⟩,Z990,(R u100 Z1796 100),Z2688⟩,⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨(R u78 Z504 78),Z1331,Z2188,Z3372⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1545 78),(R Z2429 u127 127),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1026,(R u100 Z1853 100),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R Z379 u136 136),Z4090,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1171 85),(R (R Z2034 u36 36) u56 56),(R Z3102 u122 122)⟩,⟨Z603,(R u91 Z1422 91),Z2253,Z3488⟩,⟨Z830,Z1614,(R Z2487 u110 110),Z3747⟩⟩,⟨⟨⟨Z152,Z4012,Z152,Z152⟩,(R u21 Z1052 21),(R u37 Z1875 37),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z420 1),(R Z4122 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1218 120),Z2064,(R u63 Z3226 63)⟩,⟨(R u79 Z656 79),(R u21 Z1449 21),(R u100 Z2269 100),Z3525⟩,⟨Z901,Z1656,(R Z2592 u122 122),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u100 Z1752 100),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z4040,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u79 Z774 79),Z1530,(R u63 Z2388 63),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1800 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u79 Z334 79),Z4074,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨Z521,(R Z1339 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u79 Z811 79),(R u63 Z1562 63),Z2444,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R u100 Z1858 100),(R u120 Z2792 120)⟩,⟨⟨Z392,Z4094,Z392,Z392⟩,Z1188,(R u120 Z2045 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z613 u75 75),(R u91 Z1426 91),(R u100 Z2257 100),Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1630 u64 64) u160 160),(R u121 Z2516 121),Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4019,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1060 85),(R u37 Z1882 37),Z2851⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R u57 Z2076 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z718 78),(R u21 Z1464 21),(R u37 Z2281 37),Z3553⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),Z2607,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,Z1757,(R u120 Z2680 120)⟩,⟨⟨(R u78 Z284 78),Z4044,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z496 78),Z4157,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1296,(R (R Z2166 u110 110) u122 122),Z3326⟩,⟨Z794,Z1537,(R Z2404 u15 15),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z1810,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z346 79),Z4082,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z566,(R u91 Z1385 91),(R Z2218 u75 75),Z3424⟩,⟨(R u78 Z815 78),(R u91 Z1584 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4001,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1040,(R u100 Z1865 100),Z2796⟩,⟨⟨Z402,(R Z4100 u62 62),Z402,Z402⟩,Z1196,(R u100 Z2050 100),Z3186⟩,⟨Z617,(R u91 Z1430 91),Z2261,Z3503⟩,⟨(R u85 (R u65 Z875 65) 85),Z1637,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4024,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R u120 Z2893 120)⟩,⟨⟨Z462,Z4133,Z462,Z462⟩,(R u120 Z1226 120),(R u121 Z2096 121),Z3302⟩,⟨(R (R u78 Z722 78) u110 110),(R u85 Z1487 85),(R Z2299 u173 173),Z3560⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,Z929,Z1729,Z2636⟩,⟨⟨Z179,Z4029,Z179,Z179⟩,Z1076,(R u101 Z1901 101),(R u120 Z2903 120)⟩,⟨⟨Z475,(R Z4139 u62 62),Z475,Z475⟩,(R u57 Z1242 57),Z2112,(R u120 Z3307 120)⟩,⟨(R u79 Z760 79),Z1500,Z2340,Z3603⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z982 91),Z1785,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u78 Z290 78),Z4066,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1110 85),Z1958,(R u121 Z2937 121)⟩,⟨Z501,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2181,Z3353⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z1542 78),(R u79 Z2417 79),Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u100 Z1849 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z375 u136 136),Z4087,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1168 85),Z2011,(R Z3099 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 (R Z1392 u75 75) 91),Z2250,Z3445⟩,⟨Z821,Z1606,(R Z2484 u110 110),Z3743⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,(R u21 Z1048 21),(R u100 Z1870 100),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1215 120),(R u100 Z2055 100),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1440,(R u100 Z2266 100),Z3521⟩,⟨Z898,Z1653,(R Z2588 u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,Z934,(R u100 Z1749 100),Z2645⟩,⟨⟨(R u100 Z183 100),Z4036,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨⟨(R Z484 u14 14),Z4145,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u121 Z1268 121),Z2135,Z3317⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R Z1525 u14 14) u62 62),Z2383,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,(R u100 Z1797 100),(R u100 Z2689 100)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4071,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1129,(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨Z505,(R Z1336 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3390⟩,⟨(R u79 Z808 79),(R u78 Z1546 78),Z2435,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,(R u100 Z1854 100),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z380,Z4091,Z380,Z380⟩,Z1180,(R u100 Z2042 100),(R Z3104 u122 122)⟩,⟨Z605,(R u91 Z1423 91),(R u100 Z2254 100),Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1620,Z2488,Z3749⟩⟩,⟨⟨⟨Z153,(R Z4013 u62 62),Z153,Z153⟩,(R u21 Z1053 21),(R u37 Z1876 37),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1219,(R u57 Z2067 57),(R u63 Z3227 63)⟩,⟨(R u78 Z702 78),(R u21 Z1452 21),Z2272,Z3545⟩,⟨Z903,Z1657,(R Z2593 u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z957 u27 27),(R u100 Z1753 100),Z2677⟩,⟨⟨(R u100 Z187 100),Z4041,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1102 u150 150),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z491 78),Z4151,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u79 (R Z775 u75 75) 79),(R u78 Z1532 78),(R u63 Z2390 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3935,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1801 100),(R u100 Z2693 100)⟩,⟨⟨(R u79 Z335 79),Z4076,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1340 u122 122),Z2198,Z3417⟩,⟨(R u79 Z812 79),(R (R Z1574 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u100 Z1859 100),(R u120 Z2793 120)⟩,⟨⟨Z396,Z4097,Z396,Z396⟩,Z1190,(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨(R Z614 u75 75),(R u91 Z1427 91),(R u100 Z2258 100),Z3498⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3757⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4020,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1061 85),(R u37 Z1885 37),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1223 120),(R u57 Z2080 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u78 Z719 78) u110 110),(R Z1470 u157 157),(R u37 Z2284 37),Z3555⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),Z2610,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z970 91),Z1758,(R u100 Z2681 100)⟩,⟨⟨Z285,Z4045,Z285,Z285⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z497 78),(R Z4158 u62 62),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1305,(R Z2167 u122 122),Z3327⟩,⟨Z795,(R u78 Z1538 78),Z2409,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4083,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨Z567,(R u91 (R Z1388 u75 75) 91),(R Z2219 u75 75),Z3427⟩,⟨(R u78 Z816 78),(R u91 (R u79 Z1585 79) 91),Z2470,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u100 Z1866 100),Z2797⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1199,(R u120 Z2051 120),Z3193⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1431,Z2262,Z3505⟩,⟨Z883,Z1639,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u120 Z2894 120)⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3303⟩,⟨(R (R u78 Z723 78) u110 110),(R u85 Z1488 85),(R u101 Z2317 101),Z3598⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
