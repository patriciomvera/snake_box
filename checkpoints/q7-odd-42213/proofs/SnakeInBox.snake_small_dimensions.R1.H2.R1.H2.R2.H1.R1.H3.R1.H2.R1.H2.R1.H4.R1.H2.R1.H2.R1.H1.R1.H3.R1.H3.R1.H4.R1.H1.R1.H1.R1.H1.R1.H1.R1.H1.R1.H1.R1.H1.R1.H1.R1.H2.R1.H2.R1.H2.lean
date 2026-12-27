import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2742598 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148162724) (lf 1603340847750594628) (lf 3440993)) (node (lf 115460667555987) (lf 11732412989545260630046) (lf 139104127590605) (lf 125354526933016)) (node (lf 417827) (lf 1679437) (lf 1153060609606910172) (lf 98967321215016)) (node (lf 4094042157) (lf 14899929286) (lf 3227941) (lf 125358687682646))) (node (node (lf 2483134469) (lf 8254873627) (lf 1612345298024710182) (lf 3178861)) (node (lf 3691192327) (lf 141300197728433) (lf 16040911023) (lf 125354795368476)) (node (lf 125905692598437) (lf 14966989007) (lf 17249050817) (lf 13087703092)) (node (lf 4228243495) (lf 15101305051) (lf 3309867) (lf 131956697071716))) (node (node (lf 9597689991) (lf 35738221912093) (lf 136904835915945) (lf 3187075)) (node (lf 1310873) (lf 6778560517) (lf 1007699) (lf 15301640222)) (node (lf 88859811120685952352403462) (lf 6510223377) (lf 3162371) (lf 126456051843126)) (node (lf 62126769446953) (lf 53332689936415) (lf 3277119) (lf 16913465468))) (node (node (lf 84122371432581) (lf 106115557073053) (lf 2056427) (lf 125353990062096)) (node (lf 121508719763613) (lf 127008023044231) (lf 17181909224) (lf 14362001443)) (node (lf 792726454291169416) (lf 1728659) (lf 3277077) (lf 14362001475)) (node (lf 3557187603) (lf 1585320401457348688) (lf 3539273) (lf 3557187603)))) (node (node (node (lf 1335429) (lf 4228309031) (lf 128108474425541) (lf 3539297)) (node (lf 15944596496389) (lf 12953575607) (lf 9298240007368015970476) (lf 131951596797976)) (node (lf 1466531) (lf 7315496973) (lf 1153060608667254972) (lf 13087604776)) (node (lf 7315234853) (lf 104576584825608357357961242) (lf 3309863) (lf 131955757547606))) (node (node (lf 11074084997) (lf 16845873339) (lf 131407277777063) (lf 3244399)) (node (lf 5838725139) (lf 1153027620231053472) (lf 62129722499121) (lf 131951865233436)) (node (lf 125905692565637) (lf 16040845519) (lf 17248952545) (lf 126455917625396)) (node (lf 12819243183) (lf 16980386013) (lf 3424565) (lf 15772467302))) (node (node (lf 891803995215036551) (lf 68723570810925) (lf 1117024664621465828) (lf 3441021)) (node (lf 32437673631771) (lf 15369543813) (lf 679987) (lf 2031646)) (node (lf 127005875364007) (lf 123709085573265) (lf 3252619) (lf 138550679928886)) (node (lf 132504104607919) (lf 15101321435) (lf 3440961) (lf 132504104607919))) (node (node (lf 9887797121270329483268) (lf 139100905971885) (lf 62129722662957) (lf 138548129792016)) (node (lf 88521223381137) (lf 180325276237892) (lf 2072827) (lf 15302156388)) (node (lf 1044931881915941000) (lf 14765670596) (lf 3408153) (lf 15301640259)) (node (lf 12148170899) (lf 1153045214564942032) (lf 3293515) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 12752183474) (lf 1062977070778040516) (lf 3457381)) (node (lf 10182728842672787832836) (lf 864796144299327662) (lf 13503521126143666798638) (lf 10469269532)) (node (lf 29139809902597) (lf 14832738501) (lf 140754267521246) (lf 126455112319016)) (node (lf 15906250925) (lf 68725987057755) (lf 3424553) (lf 126458870415456))) (node (node (lf 13221798021) (lf 35738222026781) (lf 1071984270166999206) (lf 3408241)) (node (lf 5838921759) (lf 680003) (lf 1657386792527724592) (lf 1335326)) (node (lf 1368103) (lf 6510223439) (lf 141304224751841) (lf 16644472884)) (node (lf 1450033) (lf 14832738461) (lf 3359031) (lf 16107044971))) (node (node (lf 2751537159) (lf 106115557187741) (lf 1925227) (lf 83572547584016)) (node (lf 10404369013426501148690) (lf 6912860231) (lf 1859795) (lf 12080021539)) (node (lf 8486322024707295297670) (lf 132506252353681) (lf 3326211) (lf 123158187999296)) (node (lf 132504104607917) (lf 14967070935) (lf 3547567) (lf 132504104607917))) (node (node (lf 25840603766799) (lf 9298023808194401697964) (lf 110016382146554406048989228) (lf 92369177608216)) (node (lf 123708011454621) (lf 180325276221448) (lf 2072701) (lf 1335403)) (node (lf 1532077) (lf 1802436) (lf 3522841) (lf 1925187)) (node (lf 33538661720085) (lf 1153045214564843680) (lf 3490135) (lf 33538661720085)))) (node (node (node (lf 872488965) (lf 1531963) (lf 1892455) (lf 3408231)) (node (lf 5838675987) (lf 175926223028284) (lf 132507192058031) (lf 105563585773596)) (node (lf 55528894275589) (lf 15906480269) (lf 137454927200446) (lf 16644374568)) (node (lf 15906349229) (lf 53332555702301) (lf 3162411) (lf 16644833376))) (node (node (lf 2617319431) (lf 68723570860061) (lf 136904835916005) (lf 3506545)) (node (lf 1677893641) (lf 1728707) (lf 8892402629997261095088) (lf 12885426206)) (node (lf 56628540153895) (lf 7583965261) (lf 141303956250817) (lf 13087719478)) (node (lf 35737416605737) (lf 53332690034775) (lf 3359035) (lf 16912449643))) (node (node (lf 2751602697) (lf 139100906021021) (lf 1007723) (lf 105562780467216)) (node (lf 10478020865789331144716) (lf 56630687948871) (lf 17181909224) (lf 12885426211)) (node (lf 1333088032240467976) (lf 6107619411) (lf 3547567) (lf 15772155968)) (node (lf 8855301943827497320592) (lf 53332690051153) (lf 3408201) (lf 8855301943827497320592))) (node (node (lf 10035389090457605734408) (lf 35738356244511) (lf 132507057823949) (lf 10201096216)) (node (lf 1008911880453062800) (lf 1794253) (lf 1711436586065559612) (lf 2031651)) (node (lf 1925307) (lf 1540282755446358086) (lf 3391773) (lf 2031811)) (node (lf 11363464594523139899412) (lf 15504023779) (lf 3211615) (lf 11363464594523139899412))))) (node (node (node (node (lf 9518817198302440767492) (lf 103366241173668) (lf 1603340847750594596) (lf 3473761)) (node (lf 15944596496403) (lf 106115691405495) (lf 139104127590573) (lf 126454038577176)) (node (lf 811043) (lf 5436448837) (lf 1153060609606910140) (lf 100066832859176)) (node (lf 3288702989) (lf 122060220809414) (lf 3309861) (lf 126458199326806))) (node (node (lf 2483200005) (lf 94905178124558541550665754) (lf 1612349146650951718) (lf 3309933)) (node (lf 5838675975) (lf 141300197728417) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 99517145063557) (lf 16040730831) (lf 17249018097) (lf 117659824472116)) (node (lf 7449468967) (lf 16980353243) (lf 3326251) (lf 16644866148))) (node (node (lf 11208302727) (lf 68723839311917) (lf 136905372803301) (lf 3219847)) (node (lf 1253512) (lf 11953940561512599404548) (lf 1007667) (lf 15435874334)) (node (lf 100617059377319) (lf 7583965201) (lf 3187075) (lf 12214689846)) (node (lf 62125695639569) (lf 12913153249393756454942) (lf 3350935) (lf 62125695639569))) (node (node (lf 92919001325701) (lf 139101174472877) (lf 1941613) (lf 126453501706256)) (node (lf 990879889489084556) (lf 963883583311200390) (lf 2056315) (lf 14362632278)) (node (lf 1044931881915957412) (lf 14698602707) (lf 3293461) (lf 14362894422)) (node (lf 3959873587) (lf 193520556818512) (lf 3162443) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1396149973036711974) (lf 125909316706469) (lf 3375461)) (node (lf 29139004497941) (lf 12953575599) (lf 1957999) (lf 16644243480)) (node (lf 1859747) (lf 14027432133) (lf 17249034431) (lf 117659019165736)) (node (lf 7315365933) (lf 14967087323) (lf 3326247) (lf 16644751446))) (node (node (lf 13221568645) (lf 16845889723) (lf 128108608413863) (lf 3285391)) (node (lf 5838921747) (lf 1153027620096835744) (lf 1657386792662171728) (lf 16644276252)) (node (lf 125906229436549) (lf 14966972559) (lf 17248952513) (lf 12080472116)) (node (lf 16040452263) (lf 15101304989) (lf 3473717) (lf 131956831289446))) (node (node (lf 1122313) (lf 68723570810909) (lf 1080992019110461608) (lf 3506557)) (node (lf 50029859676187) (lf 1026932878448541828) (lf 2056419) (lf 16912449566)) (node (lf 127005875298439) (lf 132506252353741) (lf 3260675) (lf 12885450816)) (node (lf 97318390276241) (lf 123710025162959) (lf 3473729) (lf 97318390276241))) (node (node (lf 95117487743109) (lf 139100905971869) (lf 68727060930637) (lf 85772107743256)) (node (lf 106113677893785) (lf 1477224662940811272) (lf 16980598971) (lf 15435874339)) (node (lf 10994736881380318609442) (lf 1802450) (lf 3424537) (lf 15302418532)) (node (lf 12550856883) (lf 1013431976714698912) (lf 3342667) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 12282380454) (lf 1062977070778040484) (lf 3506533)) (node (lf 10182836931262867980292) (lf 1581121) (lf 13503516619794991923246) (lf 92369446043676)) (node (lf 55528894308389) (lf 15906480325) (lf 140754267521214) (lf 11275165736)) (node (lf 12684992677) (lf 53332555816989) (lf 3457321) (lf 15033262176))) (node (node (lf 882795696314450053) (lf 68723839311931) (lf 1044962122311188646) (lf 3441009)) (node (lf 5838921735) (lf 811075) (lf 141303419363565) (lf 11274616862)) (node (lf 30239724216359) (lf 7583965263) (lf 141304224751809) (lf 138550545711156)) (node (lf 35737416622121) (lf 16980353181) (lf 3473719) (lf 16108052592))) (node (node (lf 22541666164741) (lf 139101174472891) (lf 893035) (lf 9663922192)) (node (lf 119859250954395) (lf 6912925767) (lf 1859763) (lf 12080930868)) (node (lf 1384489) (lf 1080987069898670284) (lf 3350935) (lf 125357211287616)) (node (lf 132504104607913) (lf 14967038159) (lf 3178821) (lf 132504104607913))) (node (node (lf 43432789811215) (lf 9298023808194401632412) (lf 110016824881924623630434348) (lf 98966247473176)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 68726792364093) (lf 1925283)) (node (lf 1925293) (lf 1761367) (lf 3277083) (lf 16107044931)) (node (lf 1387141674136125476) (lf 1153045214430625952) (lf 3539287) (lf 1387141674136125476)))) (node (node (node (lf 1409359877) (lf 4228358203) (lf 61029808136231) (lf 3457383)) (node (lf 2080579591) (lf 1441187619047702576) (lf 16175194319) (lf 10469531676)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 17249050873) (lf 138549740404776)) (node (lf 15906218125) (lf 68725987057693) (lf 3195179) (lf 138553498501216))) (node (node (lf 319495) (lf 35738221977645) (lf 128108608659625) (lf 3539313)) (node (lf 153933305774088) (lf 1859779) (lf 9445818464107209818288) (lf 548894)) (node (lf 56627600613383) (lf 5436448785) (lf 141303956119745) (lf 117659958689846)) (node (lf 62125695672361) (lf 53332690034719) (lf 3391803) (lf 16913358972))) (node (node (lf 2751668233) (lf 106115557138605) (lf 1941739) (lf 13087408144)) (node (lf 10478164998020038606868) (lf 56630687883271) (lf 17181909224) (lf 12886237248)) (node (lf 1333091880732508168) (lf 5839151123) (lf 3326221) (lf 131954281152576)) (node (lf 1466419) (lf 1585320401457348688) (lf 3424585) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 35738356211759) (lf 132507057823917) (lf 13087473688)) (node (lf 1335331) (lf 1794255) (lf 14020088513050138345532) (lf 2031779)) (node (lf 1053944579064430754) (lf 122060220809414) (lf 3490077) (lf 16912449603)) (node (lf 1387141674136010772) (lf 8634112179769926238370) (lf 3318163) (lf 1387141674136010772))))) (node (node (node (node (lf 1106053) (lf 12617949348) (lf 1603336999258325028) (lf 3490145)) (node (lf 29138736029715) (lf 12953575611) (lf 130307497500845) (lf 10201423896)) (node (lf 1351843) (lf 6241787981) (lf 1153060609606779068) (lf 105564391079976)) (node (lf 7315267629) (lf 6376104027) (lf 3211559) (lf 14362173526))) (node (node (lf 4630683653) (lf 12819341499) (lf 128108608643239) (lf 3342701)) (node (lf 5838921753) (lf 1153027620231151792) (lf 1974385) (lf 10469859356)) (node (lf 125906229469349) (lf 14966972615) (lf 17249018081) (lf 123157382692916)) (node (lf 7449600047) (lf 14832853149) (lf 3375413) (lf 138553766936676))) (node (node (lf 13355786375) (lf 68723839311901) (lf 136904835899561) (lf 3391869)) (node (lf 10738671752) (lf 15369609413) (lf 811091) (lf 1925150)) (node (lf 100616656707719) (lf 62128917192721) (lf 3195139) (lf 131953610063926)) (node (lf 62126769446929) (lf 12913148743045081579550) (lf 3375425) (lf 62126769446929))) (node (node (lf 92919001391241) (lf 139101174472861) (lf 68727060930661) (lf 15771762704)) (node (lf 990895282651873420) (lf 1035941177349128326) (lf 8389615707) (lf 15033720928)) (node (lf 1044928033423917192) (lf 14430134419) (lf 3293463) (lf 15033172035)) (node (lf 12282405043) (lf 193520556802128) (lf 3195211) (lf 12282405043)))) (node (node (node (lf 1335431) (lf 105015642841255) (lf 130307766132933) (lf 3391845)) (node (lf 29138736029701) (lf 12819325111) (lf 62129856897103) (lf 138548666662936)) (node (lf 1351717) (lf 14832771277) (lf 17248936159) (lf 123156577386536)) (node (lf 11879686309) (lf 14832853147) (lf 3375401) (lf 138552827412566))) (node (node (lf 11074117765) (lf 1548349) (lf 131407143297191) (lf 3342703)) (node (lf 3691241479) (lf 565315) (lf 1657386792662171696) (lf 138548935098396)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 17248821441) (lf 15772057652)) (node (lf 16040583343) (lf 123709890863261) (lf 3506485) (lf 16644882534))) (node (node (lf 22541666164743) (lf 95507501207548606221221916) (lf 1117020816129425576) (lf 3539325)) (node (lf 10404224882845128286226) (lf 1630279) (lf 2056403) (lf 11274616867)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3293443) (lf 13087801408)) (node (lf 132503030833321) (lf 15101321431) (lf 3506497) (lf 132503030833321))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 68727060930605) (lf 10200793112)) (node (lf 123705863938201) (lf 180324605132808) (lf 2056411) (lf 15436374118)) (node (lf 1433773) (lf 1720516) (lf 3473689) (lf 15435874371)) (node (lf 12282388627) (lf 1153045214564941984) (lf 3359063) (lf 12282388627)))) (node (node (node (lf 873787397950718084) (lf 12752183462) (lf 1044961022799544484) (lf 3539301)) (node (lf 2080579603) (lf 1441187619047702576) (lf 16175194343) (lf 98966515908636)) (node (lf 55528088969221) (lf 13758931085) (lf 140754267390142) (lf 15771959336)) (node (lf 11611185293) (lf 68725718605853) (lf 3506473) (lf 15772418144))) (node (node (lf 1105927) (lf 33539064504349) (lf 1071983720075411622) (lf 3457393)) (node (lf 10256777044239291924486) (lf 1614019) (lf 9445818464107210014928) (lf 12080021534)) (node (lf 56628003282983) (lf 62128917192783) (lf 141304224686305) (lf 105565330604086)) (node (lf 62125695688745) (lf 9298167940976811278492) (lf 3506487) (lf 2031723))) (node (node (lf 1677795333) (lf 103916399665309) (lf 909419) (lf 10939924496)) (node (lf 119859250946194) (lf 5839052807) (lf 1728691) (lf 12214255651)) (node (lf 26940786647049) (lf 1080978823360118928) (lf 3416479) (lf 126456722931776)) (node (lf 132504104607889) (lf 1008928926708973774) (lf 3227973) (lf 132504104607889))) (node (node (lf 113261375774854) (lf 1564735) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 123705863905425) (lf 1695949) (lf 1711436586065690716) (lf 16107044899)) (node (lf 1433763) (lf 6376054867) (lf 3293467) (lf 16107724912)) (node (lf 1387141674136125460) (lf 1859683) (lf 3391835) (lf 1387141674136125460)))) (node (node (node (lf 4630585349) (lf 8254890043) (lf 1612349146651181126) (lf 3506535)) (node (lf 3691241497) (lf 175926223028272) (lf 16175194287) (lf 117658213859356)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 17249050865) (lf 105565196386356)) (node (lf 3288719399) (lf 68725718491165) (lf 3244331) (lf 126459138850916))) (node (node (lf 581639) (lf 35738221977629) (lf 136905372803303) (lf 3252619)) (node (lf 10738671752) (lf 1613893) (lf 9445818464106941382832) (lf 14362001438)) (node (lf 56628540203047) (lf 62128917192781) (lf 141303419248833) (lf 123157516910646)) (node (lf 62126769446957) (lf 53332690001999) (lf 3178813) (lf 16644964464))) (node (node (lf 84122371432583) (lf 106115557138589) (lf 1958123) (lf 117657408552976)) (node (lf 10478164998020038606860) (lf 127008023109831) (lf 2097401) (lf 1335363)) (node (lf 1333091880732491784) (lf 1761491) (lf 3457297) (lf 16644571200)) (node (lf 3691421747) (lf 1585320401457348688) (lf 3457353) (lf 3691421747))) (node (node (lf 172051) (lf 35738356211743) (lf 139104396091597) (lf 117657945423896)) (node (lf 303139) (lf 1925339) (lf 1711436585126035516) (lf 16912449571)) (node (lf 1417261) (lf 14899929298) (lf 3522845) (lf 16913031292)) (node (lf 103366241173668) (lf 1876069) (lf 3375457) (lf 103366241173668))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 1603340847750348836) (lf 3514795)) (node (lf 29139004465171) (lf 106115691372719) (lf 8855504637150434525356) (lf 15771828248)) (node (lf 1368227) (lf 6241755205) (lf 1139548160517701820) (lf 11274838056)) (node (lf 4094009381) (lf 8255135771) (lf 3227943) (lf 15772336214))) (node (node (lf 4630814725) (lf 12685107355) (lf 131407277777095) (lf 3211631)) (node (lf 3691241491) (lf 1153027620231151776) (lf 62129856946257) (lf 15771861020)) (node (lf 125906229502117) (lf 16040714439) (lf 17249018049) (lf 125356405981236)) (node (lf 11879702695) (lf 15101305037) (lf 3391797) (lf 15435915366))) (node (node (lf 13356032135) (lf 33538661785629) (lf 136905372803241) (lf 3416479)) (node (lf 10738671752) (lf 13758931077) (lf 811059) (lf 16107044894)) (node (lf 127005875314855) (lf 132506252353743) (lf 3227907) (lf 16644489270)) (node (lf 106114751783057) (lf 123710025195735) (lf 3408193) (lf 106114751783057))) (node (node (lf 756683911430455428) (lf 103915996946589) (lf 62129722662989) (lf 16644177936)) (node (lf 990895282853224588) (lf 4765294601) (lf 8389615675) (lf 15301640227)) (node (lf 1044931881915957384) (lf 14832787653) (lf 3375385) (lf 15033983072)) (node (lf 12550840499) (lf 141302345474209) (lf 3244363) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 104465887019174) (lf 128108474179749) (lf 3424613)) (node (lf 29139004465157) (lf 12819292335) (lf 62129856897071) (lf 10469228572)) (node (lf 29140078370853) (lf 15906513101) (lf 17248805055) (lf 125355600674856)) (node (lf 12685025453) (lf 1810525) (lf 3408169) (lf 125359358771296))) (node (node (lf 13221601413) (lf 35738222026805) (lf 1071984270166999238) (lf 3375473)) (node (lf 5838725127) (lf 581699) (lf 1657386792661942320) (lf 286750)) (node (lf 8412490009117514285188) (lf 1712209) (lf 141304224751857) (lf 131953475846196)) (node (lf 8781505959783715618958) (lf 16980353229) (lf 3522869) (lf 138553901154406))) (node (node (lf 1677795335) (lf 106115557187765) (lf 1117024664621465768) (lf 3383707)) (node (lf 10404368998033204142098) (lf 5839118407) (lf 2056371) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 3318163) (lf 117660629778496)) (node (lf 106114751766673) (lf 15101321423) (lf 3522881) (lf 106114751766673))) (node (node (lf 17043571204103) (lf 7084401006900703232156) (lf 68726792429645) (lf 10939990040)) (node (lf 106113677893777) (lf 180325276237832) (lf 2056379) (lf 1925155)) (node (lf 1417379) (lf 14765670596) (lf 3490073) (lf 15436636262)) (node (lf 1482805) (lf 9445746397716005126304) (lf 3473751) (lf 1482805)))) (node (node (node (lf 1089541) (lf 104465887019174) (lf 1062975421309026468) (lf 3359079)) (node (lf 3691192339) (lf 1441187619047702576) (lf 132507192058063) (lf 100066027552796)) (node (lf 55528894341157) (lf 15906611405) (lf 140753462083774) (lf 131952670539816)) (node (lf 15906218149) (lf 68725987057741) (lf 3522857) (lf 131956428636256))) (node (node (lf 73735) (lf 68723570860085) (lf 132506789404901) (lf 3482023)) (node (lf 1253401) (lf 1630403) (lf 9445818464107210014896) (lf 12214255646)) (node (lf 30239321546759) (lf 6510223437) (lf 141303956250849) (lf 12214362166)) (node (lf 62126769446959) (lf 1826911) (lf 3522871) (lf 2031851))) (node (node (lf 2751537157) (lf 139100906021045) (lf 876643) (lf 92368640737296)) (node (lf 1286173) (lf 6912794631) (lf 137454121795762) (lf 12215148598)) (node (lf 1333091880732508196) (lf 1728595) (lf 3514795) (lf 12885778496)) (node (lf 8855301943827497320616) (lf 1843297) (lf 3375433) (lf 8855301943827497320616))) (node (node (lf 10035389090457605750792) (lf 35738356244535) (lf 139104396091621) (lf 105563317338136)) (node (lf 123708011454617) (lf 1679555) (lf 1711436586065690684) (lf 16107462768)) (node (lf 1532079) (lf 6376054855) (lf 3326235) (lf 2031683)) (node (lf 1387137825643986964) (lf 6913040483) (lf 3178845) (lf 1387137825643986964)))) (node (node (node (lf 1409392645) (lf 4228341787) (lf 1612349146651181094) (lf 3539303)) (node (lf 5838725145) (lf 175926223011888) (lf 16040911055) (lf 123155772080156)) (node (lf 95119098552453) (lf 7449862223) (lf 17249050849) (lf 12080144436)) (node (lf 4228259887) (lf 12839366271999406604316) (lf 3260715) (lf 15772450916))) (node (node (lf 4765048839) (lf 68723839311925) (lf 132506789404841) (lf 3449251)) (node (lf 10738671752) (lf 6778626117) (lf 1007715) (lf 15033171998)) (node (lf 88858040197222780681601030) (lf 7584096337) (lf 9482761497348356702400) (lf 125356540198966)) (node (lf 35737416572945) (lf 53332690001951) (lf 3211583) (lf 138554572243056))) (node (node (lf 92919001325703) (lf 139101174472885) (lf 1925347) (lf 123154966773776)) (node (lf 10478164998020038557708) (lf 127007486173319) (lf 2040040) (lf 1597603)) (node (lf 128104984289447) (lf 1794259) (lf 3178773) (lf 138551351017536)) (node (lf 3959857203) (lf 193520556818524) (lf 3490121) (lf 3959857203))) (node (node (lf 221203) (lf 35738356146207) (lf 139104396091565) (lf 123155503644696)) (node (lf 319523) (lf 1053962173398220994) (lf 141304224522429) (lf 16912769148)) (node (lf 3288703013) (lf 14430126278) (lf 3178789) (lf 123159664394326)) (node (lf 12617949362) (lf 59930162274341) (lf 3408225) (lf 12617949362))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xde23e1c27d0531 0xef41bc47c585a6 0xecc35547c785b2 0x8b411e85070f93) (w 0x15ac31f86008f97 0x1f3e0f282108f9b 0xa16142828b02f5 0x18c4306c6470c19)) (q (w 0x1b618a806c8fa3 0x17b218ac3d306f5 0x1f562eb87d38c9e 0x19122d8c64f0b61) (w 0x1f662ff87d78c8e 0x14c00147db89ea 0x134c218404d809a 0x1f7e26685108fbb))) (q (q (w 0x3523f0c35f06d5 0x1f8e07180e7044e 0x14043f2c4cd06d5 0x1fa63eb86308fcf) (w 0x1f9a3f5c08b03e9 0x14c43a847ed8a36 0x14ec3af47ef8a66 0x10723f7c7ef0f36)) (q (w 0x191c2bc47f187ee 0x13a429085048af3 0x1fd632385c68fe7 0x1fde293851b0ebd) (w 0x14123fcc6430bc9 0x193c2fe47fb89d2 0x1ffe28d84d88ffb 0x1d722d4c63f0b51)))) (q (q (q (w 0x20063fb87c10a42 0x200e30d86370bdd 0x1012402c4950a25 0x17f41ee4807898a) (w 0x17b63fe85ec87bb 0x181c30247fd86f2 0xf8c404c5cd0c0b 0x169a406c29b1017)) (q (w 0x884068480f8fea 0x13a42814221870e 0x204628f87fa870f 0x141a409c5b10b89) (w 0x18ba40ac38f08c6 0x142240bc6170c9e 0x153c2b2481988ee 0x155e2ab857a8a9f))) (q (q (w 0x17a22b2c5fd07c5 0x5ac17985a10bf6 0x206e0f481fe8af7 0x168e0b585530b45) (w 0x84240ec35d06d5 0x131c202481f83da 0x208e13585049043 0xdaa412c2750539)) (q (w 0x7940ff48278766 0xf8c404829c9053 0x20b60c6817a9057 0x52417c6470b4d) (w 0x5ea3bcc6fb0ef2 0x203c14f428d851a 0x20ce23185089063 0x5aa41ac64f0c2d))))) (q (q (q (q (w 0xe6c06f45a18b42 0x42410986d6906f 0x204c14c4839820e 0x7d42d486489077) (w 0x22c1cd824b09f2 0x20f631f86488b53 0x44c0e0883103f5 0x20fe40781f49063)) (q (w 0xdf2420c6310961 0x171414c484386ba 0x1fd63fa8644908b 0x211e2c8863f0b91) (w 0xefc3364849853e 0x213615e82e89097 0x176a427c38f06d1 0x214630085db8c7e))) (q (q (w 0x1442429c3e305de 0x18f42a3485589d2 0x2166001859d10af 0x104420a81970911) (w 0x2176134817a90b7 0x21722c8c63f0b21 0x215c2f3425784ae 0xf6a42bc2f30006)) (q (w 0x191427c47db8fb6 0x1f6427c485d8aaa 0x216a430c3e510bf 0x18f42f348638592) (w 0x219e25f840290cb 0x82a434c1e50401 0x9b40bd486b83ba 0x44c202425984b2)))) (q (q (q (w 0x15462a9855090db 0x135a2a9c1e90101 0x181c2f8486f83d6 0x21c608981568be3) (w 0xf92439c1eb02f5 0xa0c15348758fb2 0xf7c404829890ef 0x1ff63fe83de90f3)) (q (w 0x7d443dc80f0531 0x21fe19f83e490fb 0x12d2440c85f07bd 0x5ea25ac4bd0322) (w 0x1fd427b488389de 0x177a442c23f053e 0x221e2ca85df8c0e 0xcfc444c15b05de))) (q (q (w 0x15642b8488b8382 0x70423288848ae3 0x15242a38002910b 0x223e02d82ec911b) (w 0x41c0a488730421 0x165e2ac859690e7 0xbba2dbc5590b6d 0x224e02d8891867e)) (q (w 0x5aa2d7c5590b5d 0x21441f2485990b2 0x16762ce816a912b 0xbca44bc4bf0801) (w 0x93c0bd45e78bce 0x99c12a817a9133 0x99e3fa84fc84ab 0x180c31ac6370c69)))))) (q (q (q (q (q (w 0x22761f284b11137 0x227e19f88951121 0x228628d85230f7d 0x228e2d386470ad1) (w 0x21c2452c60d0bb1 0x156431d48a78382 0x7fa2acc5cf0962 0x18dc2ee48a98326)) (q (w 0x224405d856d0bbb 0x151c02648ab80b6 0x120c209404d8a92 0x150c2a080028a8f) (w 0x150e31b85928a83 0x118444145498ada 0x15ae31f856a8b27 0x13a428948838b92))) (q (q (w 0x22be04f86b6915b 0x22c605d88a303ed 0x137a459c38f06d5 0xb2420a48b58856) (w 0x22e604680ba916f 0x21aa45dc11302b1 0xefc35b483b9076 0x22fe26184f8917b)) (q (w 0x169c32288c183ea 0x169e2ff85558aaa 0x1b2a322c23f1075 0xb241b8483b877e) (w 0xd840f684d69187 0x231e1df86b4918b 0x230632585ad1181 0x1632464c80907c9)))) (q (q (q (w 0x9f443548cb8c9e 0x21ee43d81f2919b 0x13da467c46509e9 0xf6a468c46d0492) (w 0x1fe42fc45ed8bda 0x9c21e2c3c505e6 0x71414d4271844e 0x1fe60df829e8537)) (q (w 0x1b1a469c24b0d31 0x96c44c48d5867e 0x235e0c982729133 0x1afa46cc2bd06e1) (w 0x9f435f48db813e 0x237e1ae836c91bb 0x7dc470c4c70805 0x56c2a480ba91c7))) (q (q (w 0x16c0ad48e580b6 0x23a6262841c91cf 0x32606480cb0af5 0x136a065c53b09b9) (w 0x10ca29bc43d0a6e 0x23ae21c853b87f2 0xdea41ec83d0c1d 0xd741bf48ed8796)) (q (w 0x944130817a91df 0x98615e841684a3 0xbb2478c09f0d71 0x65407348f3914a) (w 0x23de262842091eb 0x31247cc3f90861 0xa410048fb8086 0xa1c12848fd818e))))) (q (q (q (q (w 0x21da47fc2a90556 0x7440e4817b04a2 0x12fc20e41c991fe 0x183e31f860e83a3) (w 0x186a31fc4630a05 0x232c30b461b8c6e 0x21de23284f68c2f 0x84a465c2cd0869)) (q (w 0x84a480c37f0856 0x18dc30849038262 0x2416015836c8c23 0x1382483c43909bd) (w 0x89446b4909887a 0x83a46bc20103fe 0xa0c0bd490b8292 0x243e1d48508921b))) (q (q (w 0x140a488c289041d 0xb4c3c4491388ee 0x20b60d4882c922b 0x245e27a87e90961) (w 0x105a2a8c5510005 0x2c436349198322 0xa3248ec7451237 0x5dc139428d851e)) (q (w 0x24860958200923f 0x144c491c1ab041d 0x107a492c4e9051e 0x22a4100492787ee) (w 0x173e2e885ce9153 0x1f3a494c3430961 0xfdc210492b851a 0xa243e7492d85a6)))) (q (q (q (w 0x7944928256925f 0x24ce10388389263 0x24d608281090401 0x5ea49bc3a906d5) (w 0x164a129c26304a6 0x24e628b8515093a 0x219617988650ba9 0x128a036c02f00d9)) (q (w 0xadc17244a388ba 0xfee15d83fa85cb 0xb2a171c2b705c5 0x41c0a642cb856a) (w 0x5460838150829b 0x121a0a7c107029d 0x116c244448788b6 0x4be082812e8913))) (q (q (w 0x20b2096c1050259 0x114c23a482d820a 0x11ce229847288eb 0x4fa238c45308e1) (w 0x3fc0a0413f81fe 0xb0e15682c28283 0x124a248c4550921 0x3f408d449388aa)) (q (w 0x47607e811c8237 0xa2a6c54d0005 0x152c00145458a8a 0x152e2cc816a8007) (w 0x5aa2ccc59b02d5 0x16e4111416b8b3e 0x88e2dd82228b37 0xbca2cfc5e305e5))))))) (q (q (q (q (q (q (w 0x17a417945b98bca 0xbce2f582f28b77 0x166a1c4c5f50711 0x191c111459b8c9e) (w 0xe2632383888447 0x15ba2aec6370ab9 0x17442be456f8c0e 0x152e320854a8afb)) (q (w 0x15122cfc6410b3d 0x190c2cc45458c86 0x16e632185b88b33 0x161a2c0c63d0b01) (w 0x18f42ea45878c7a 0xe31580028ba3 0x158a0b5c62b02d5 0x17ec2ba45638bf6))) (q (q (w 0x15362fd854c8aeb 0x15da2ddc5fb0b75 0x170c2c545778b86 0x156e2e1855a8b17) (w 0x5215cc2b90029 0xadc00a42b5856a 0xaee15d8014856f 0x5217bc2f70029)) (q (w 0x1dac00a45c38e12 0x178e3a680148bab 0x522f2c77d0029 0x1d8c00a45e98eea) (w 0x17d639c80148bd7 0x522fdc76f0029 0x1d9c00a46078cf6 0x18de39080148c57)))) (q (q (q (w 0xbfa00ac65b0029 0x1b7c17f40138026 0x2e00582fe8c7b 0x18f2007c00f05fd) (w 0x42c1fd42ff8de6 0xaee08582ba87f7 0x17522e1c6cf0b85 0x1b6c2f145d58dd2)) (q (w 0x179637f85e48bc7 0x17aa2f4c6f70bd1 0x1b5c2fa45eb8dc6 0x17ee37685fa8beb) (w 0x18aa303c66f0c0d 0x1b4c31b462b8dca 0x5632a80148c6f 0x238a31ec8730429))) (q (q (w 0x2c15c46418226 0x1f7c24d8643801e 0x118c20b464786c2 0xdb41c784d109fa) (w 0x44c203464f86e2 0x44c41081f28cab 0x191c1e786428cb7 0xd841af845b08fa)) (q (w 0x190e1d4836b0fce 0x191e11e823f0d59 0x19ee0f081df10b1 0x1b5e0fd81f50222) (w 0x8044548029025d 0x20bc306865a8dbf 0x3c00987788cb7 0x100a379c7b70016))))) (q (q (q (q (w 0xa7c25f85c70c1a 0x1c260898465110a 0x16bc30788e103e5 0x119427b864d0c92) (w 0x66428247218226 0x13343a6c4870e73 0x1f9c1b583710626 0x7fa3b3c3a90ec7)) (q (w 0x133c27788a904e6 0x1dae146821089df 0x1dbe0e284651251 0xa423bac2d30e51) (w 0x13a442a8515035a 0x8fc12286948efb 0x1d363a685008d2b 0x20861e7834707d1))) (q (q (w 0x12fc2d586110805 0x1194089872103e6 0x221604e86c890e7 0x1f2a145c28b0551) (w 0x73c48648e388c6 0x73e15582a7038e 0xdba153c3b30a09 0x8fc384490d857a)) (q (w 0x130c43947098382 0x8b414f47218e42 0x18d419f84b090e7 0x119414f89298b96) (w 0x12fc27a493b8382 0x24f630687d70806 0xbc249fc33f05e1 0x65c2434895912a)))) (q (q (q (w 0x250e1db83829283 0x251609a813b10b1 0x7fa4a3c4e90a29 0x7fa4a4c505099e) (w 0xcf4179494b83ce 0x133c283494d866a 0x249e09c8926929f 0x20561f288150961)) (q (w 0xa7a4a8c20902b5 0x115425649538382 0x3f40ab495588a6 0x165c4a8495781fe) (w 0x16ec311847492a3 0x25661e886f288eb 0x16440ae810d0405 0x1586001856092b7))) (q (q (w 0x9ec4a8804d0b39 0xa7c120829d04ee 0x25c2cb89570b9e 0x257609c8420809b) (w 0x14124afc05b12a1 0xe8c3794961862e 0x13a41c38505062e 0x1804319881492c7)) (q (w 0x13a402d833f12b6 0x2056442874703ca 0x2c00780130bc5 0x5741ff84b092cb) (w 0x259e02d833f05e2 0x16442ed86350f46 0x1d7414f85c90b96 0x205640a822d04be)))))) (q (q (q (q (q (w 0x12aa4b4c521128d 0x1b9a4b5c45308aa 0x25b607e81030806 0xbc41f282bd109d) (w 0xe0a427c05b067e 0x25be1e98855064e 0x97c1ae880112c6 0x20540e0878b0eba)) (q (w 0x1194200481589e2 0xacc3b4877b12e3 0x13dc3dc4973855a 0x9324bac45308b2) (w 0x93610e854b0b7a 0x139410e85a31299 0x87627e84f507ca 0x9322dec3f70281))) (q (q (w 0x93627e84f508b2 0x87610e845909e9 0x87610e84a907c9 0x8e44bbc4e709f1) (w 0x176c302884e92f3 0x7bc12686490c96 0x6d43d184650df2 0x9361ae81c10376)) (q (w 0x37406d801f00d1 0x25342ad85a30472 0x15f436483bb0192 0xf943268335067a) (w 0x1ed437c821d07be 0x6ec0da81c30eee 0x24bc0508746803f 0x167405d8083111a)))) (q (q (q (w 0x24f44bc8155022a 0x18242ff85710fae 0x1ed437c824d003e 0x1e8c232878b0eee) (w 0x6ec0da88150f82 0x207200fc1c10eba 0x1e2c00f8069871e 0x20e19f889c803f)) (q (w 0x20543e087a308ca 0x7e3c58069003e 0x215a06ec521070d 0x9420341558136) (w 0x8e60c28472843b 0x2ea126c51d10a9 0x115c201433d804a 0x5560aa83c488e7))) (q (q (w 0x25da2adc19f0415 0x225c27a48158466 0x24a427c46f0606 0x16f420245618ac2) (w 0xf421045bd82b2 0xcf6029833c90af 0x12f242bc03b10ad 0x45410e4977892a)) (q (w 0x8e42d18624843b 0x14843ad423988a6 0x14ac3af46258a3a 0xdba312c6250f7e) (w 0x16c177497b86ba 0x11ce229847292fb 0xbba4bfc89709ed 0x1f42b049818662))))) (q (q (q (q (w 0x260e01882b48ac3 0xa624c2c05b0175 0xa624c3c23304f2 0x14fa104c20909e6) (w 0x262628a8519092a 0x262e08a805302b9 0x56c05d803b0ac1 0x15240ae498d92ae)) (q (w 0x4144c145498176 0x263e4c5898c9307 0xa724b2c75912c9 0xc441da499184fe) (w 0x11fc1c3499386da 0x5ea4cbc269132b 0x14743fd49999296 0x16ec31184709337))) (q (q (w 0x6cc0dc85a08c47 0x12640a48430933b 0x267e28e89968933 0x21461f1885105e1) (w 0x17242b58591131d 0x1a43c5498f853e 0xcf403e80929343 0x35c02d88950176)) (q (w 0x158c304857103de 0x17fc3eb8815133a 0x268e37c87b507ca 0x139414083c10af5) (w 0x13f427c829908de 0x17044d186ab048a 0x173c3eb881502d6 0x1be41f286090bfe)))) (q (q (q (w 0x6e40d987770f6a 0x20543fa8986934b 0x1b224d3c57b078a 0xcdc4d3c9a70776) (w 0x1ddc3da86f91353 0x269418e81b90366 0x26324d6c7a31357 0xa7c4c5824500b6)) (q (w 0x173c2b88597135f 0x1ddc0f783e50c12 0x17062e082809363 0x256c2bd85c91321) (w 0x7bc4c782330486 0xeec3bb87b50df2 0xc740f280d70d92 0x17224c8c7471362))) (q (q (w 0x1aac122829f12b6 0x26c402d83371322 0x1d1c0f287a3135a 0x26464d289b092b7) (w 0x262c272807d02a9 0x15ac2c884f90176 0xcdc2e385c90fae 0xc744d5829f00b6)) (q (w 0x1be44ad822d1322 0x5563d187770f6a 0xd3c25c8425042d 0x125428c83d10de6) (w 0xc6c1ae84d707f6 0x9d4231846f0af6 0xa6427e84e309ca 0x7943bb87b71102)))))))) (q (q (q (q (q (q (q (w 0x6c430485cf0e8e 0x20540d981bf0cce 0x1e8c1ef85ff0fae 0xd3e0dc86f90f6a) (w 0x1f405a80010125 0x45419e85bc816b 0x1f405a809b0126 0xd3c122805b0176)) (q (w 0x16642b1854f0b0a 0x7bc0d981b9133a 0x1ef43c587b50df2 0x18242cb8571003e) (w 0x17fc3eb88150c1a 0x26bc3d1815507be 0x18242e785710b2e 0x1ddc0f7815507be))) (q (q (w 0x211c0ad40938f46 0x268404940b5853a 0x8240ac40938eba 0x2ec2b08115043a) (w 0x15c42cb860d0142 0xbc42f085d90b9e 0xf644bd82bd00b6 0x1be40f7838f0736)) (q (w 0x22406d41558eee 0x13942ba854d01a2 0x25c40a84f9133a 0x15f43eb87c30142) (w 0x91430485ff0b9e 0xf944d186ab0113 0x8263bb87b50df2 0x6e4104831d1351)))) (q (q (q (w 0x1ddc3da86f90366 0x1e2c3ae809302aa 0x2741e2421d8f46 0x1f5c42784f909ca) (w 0xc7414f85c70c1a 0x165c026898c869f 0x225430482c10ae2 0x2d2026c05b07ca)) (q (w 0x269c1e2c13304f6 0xc7419b834f0486 0x55410e805b009a 0x1ddc3da86f903de) (w 0x24c3ae87a30f16 0x27404b80ce809b 0x78c14c85c50b36 0x33e11984e704ee))) (q (q (w 0xf144c782430b41 0xbcc2bb80cf133a 0x16c42883310b76 0xe5c1c8897b057a) (w 0x1be40f7838f0736 0xe22067c7770f6a 0x33408a833d100e 0x27404b84e5111a)) (q (w 0x213c2ba83310b76 0x8244ce80890b3a 0x1ed437c81b30372 0x15c4050860d0eee) (w 0x17fc3eb88150c12 0xa72044c0cf07be 0x18242e7808912be 0x1e8c02680cf07be))))) (q (q (q (q (w 0x136049875d0f16 0x1402044c2571331 0x1bcc23e84bb061a 0x144c1e883d30352) (w 0x265c044849d10aa 0x1edc37d84e90a3a 0x220c05d40898f82 0x1ef402680888127)) (q (w 0x1d1a00fc78b003e 0x226497804d910a 0x33629582851271 0x7a067c61702b5) (w 0xebc379401f8112 0x45641e84008113 0x13720aac4970de5 0xc4416542098a46))) (q (q (w 0x1c10ec36b06da 0xcf629184d88467 0x137a1a7c209003d 0xaf41764389887a) (w 0xf6600582ca878b 0xf62212c52f09b9 0x12e61b5836d0622 0xf7a2a7c8470529)) (q (w 0x33c21045639012 0x2142067c3f70272 0x259a2bbc8df057a 0x172c2c885db0c6a) (w 0x254414e45998b92 0xf441e984b88b37 0x210c1a7835d0f66 0x18242e7859a869f)))) (q (q (q (w 0x15da2cdc1c107c6 0x210c1a7833f076e 0xe6c1ef434f80b6 0x16f629c84dc8aef) (w 0xf8a403c52709b9 0x8123e6c0bb0f9a 0x139427a483d84ba 0x11b4133829e89eb)) (q (w 0x6ac0a642678486 0xfea0a6c433085e 0x8b431f43fb88be 0x211e1b282b88c7f) (w 0x213e23e83af0fcd 0x18ec3e789510e75 0x119414e84b104ea 0x1e3419f81c10b32))) (q (q (w 0x16c291851b0f12 0xd3c3c0874f09ba 0x24c4414434f803e 0x95612a81fe8b33) (w 0x16623e7c22d03fd 0x27435e45998a36 0x221629984dc9107 0x137400f8527069d)) (q (w 0x11bc200401f803e 0x4f4105434f857e 0x189c248413d84f6 0xabc15682e888df) (w 0x25461e083e2912b 0x10c24adc3d106f5 0x13da4afc42f116a 0xc9c1724967847e)))))) (q (q (q (q (q (w 0xf8a4c6c4271317 0x4c410a498f8682 0x265e29884dc9323 0x14024ccc52509b9) (w 0x10343a649a18a6a 0x268e1698852881b 0x269610980430185 0x8fc232811509f9)) (q (w 0x269e2878214822b 0x22b24d4c4c11101 0x18406349ab8a42 0x26be3e987c4935b) (w 0xb924d8c3450961 0x26ce1bf837d064a 0x26d624682d10839 0x26de018840f025d))) (q (q (w 0xc406382a30409 0x21d427e49b98056 0x804454812e90eb 0x26f640b84229377) (w 0x104a47bc8f70f89 0xf8a4dfc47b024e 0xfe420949c1877e 0x271622184da9387)) (q (w 0xfe420849c78a46 0x6b449149c98872 0x271629789c49247 0x272e13283b30fe5) (w 0x273621c83f912bd 0x15424e7c43909b5 0x274617980990146 0x25c20c8c1910549)))) (q (q (q (w 0x175c177497187ee 0x27561fb840293a7 0x11ac43f87d909f9 0x40410547d9872e) (w 0x7a44c149d781fe 0x14424ecc20503fe 0xf3c28b49db892a 0x14224efc49b13bb)) (q (w 0x127c21a426584ca 0xacc157895c93c3 0x278e1d9850692bb 0x120c27482630a05) (w 0xdf4192837e93cb 0x279e2c7815c864b 0x27a61b5831106d9 0x1c1a4c9c99306d5))) (q (q (w 0xc524aec76d12ba 0x6fc14e49eb85ba 0x27be2ee82ec93db 0xdea4f8c3a706e1) (w 0x16c42949f386ba 0x70419f884093eb 0x110420087070c1a 0x210623282b3055a)) (q (w 0xabc17488a512e5 0x26643b249f7855a 0x27ee23189e293f3 0x27f60f483650101) (w 0x12ea4ffc36106d5 0x66c24441a98352 0xc8419185169403 0xda426685008647))))) (q (q (q (q (w 0xfc2185c30b061e 0x13743bb430f81ee 0x28164cc87769407 0x281e0e28343095d) (w 0x137a504c36306f9 0xc341854a0b8882 0x28362ed85c88617 0x7ca507c1c1095d)) (q (w 0x1f5444a4a11847e 0x1f56158833f0f8a 0x25cc222843912b9 0x17642eb860d106a) (w 0xefc35d495d912a 0x13c44ae84de9427 0x28143b2833f0e6e 0x1cdc28d877a8e6f))) (q (q (w 0x148c50147379406 0x1ddc39b877312bb 0x280e0a9844c8e6f 0x84a502c3bf07bd) (w 0x284c3b24a1583da 0xeac4084a1381da 0x286626f8776942f 0x26643b283bf0fa9)) (q (w 0xdb41ae87610d76 0x173c14f4a1b8eda 0x1dca50fc1c1143b 0x286422189071436) (w 0x14d440c4a198eee 0x11dc28e85009033 0x146c26e4a1b89d2 0x288e10987369443)))) (q (q (q (w 0xda438f838f0229 0x4c451184d503ca 0x182c3b688350842 0x1dec4b9874b1082) (w 0xab41578a210a4e 0x1cdc26e87690566 0x4563bb8a1909be 0x1dda159c52f09b5)) (q (w 0x45608a877312ba 0x27e2297c2890429 0xea41b44115822a 0xea428f87e68edb) (w 0x45608a87769083 0x1d824aec02b0185 0xe6c421869b1426 0x3041f183e5076e))) (q (q (w 0xcfc44a85dd0c06 0x22563bb89990eca 0xbb44b9c04b0185 0xab4157865b0bb2) (w 0x27e622384de855b 0xab43838a138eee 0x4ba156c8950ee6 0x80445480311426)) (q (w 0x1cdc156871f03ca 0xff444a8773022a 0xab62de8776822b 0x1cdc11f88290e3d) (w 0xab43a54a13845a 0x22543b981151426 0x1da44e38776822b 0x45644a8773022a))))))) (q (q (q (q (q (q (w 0x1dda0c8c191070d 0x45608a877b1442 0x502156c43d0565 0x8fc14c42b38b0e) (w 0xdf417088468ed3 0x1f442c48478702 0x2256105813d04ee 0x64c096c0310259)) (q (w 0x68c09f4a138822 0x181a50cc41d0842 0x1a1c005800f0026 0x288e14688ac8c0f) (w 0x14040cc822502f5 0x19ec0fa42258a0a 0xd8e1b1895a8cf7 0x1532242c485082d))) (q (q (w 0x28424adc5a10166 0x2202508c0fd0202 0x1082512c39b048a 0x289e08180ff05a6) (w 0x1bbc07d88a91255 0x52447c40fb83ca 0x23e623184028ddf 0x802514c1c112ad)) (q (w 0x289c3754a2b89aa 0x12544564a2d887a 0x275c13e86ae945f 0x275e26e86f88d5f) (w 0x1be2518c5b70d5d 0x1b324ebc9d70a36 0x28c430a4a299452 0x111437384650806)))) (q (q (q (w 0x3ec36a810301fa 0x275e26f89d70dfa 0x255c2c685b10d5d 0x1b544eb86cd0382) (w 0x82437a40fb81f6 0x201c36c40fb81f6 0x250a07dc0fb0d5f 0x149c36c46d5859a)) (q (w 0x255e1cd83e49287 0xb8a07dc0fb0df1 0x1be24ebc431064e 0x20bc50886d9100e) (w 0x1bd2518c0fb0da2 0x111c373896d08ca 0x2844368496d888a 0x28d64178a3381f6))) (q (q (w 0x250a19eca2d0679 0x110436686e7114e 0x137c51386eb0872 0x3ec36880ff09ba) (w 0x1be451886190b1e 0x250c19e86f49287 0xcf637c8a310c32 0x20ca30cc49512bd)) (q (w 0x14cc2704833845a 0xcf451086fc9287 0x3ce07982a8867b 0x1be2154c32107e5) (w 0xa244d5433d867a 0x186621e8618944f 0x56420282e70841 0x16ac41a85430c22))))) (q (q (q (q (w 0x40c07e80ff0b4a 0x8f4413869081ff 0x3fc50881f30dfa 0x110c21e86e70dd6) (w 0x3f4080852309b2 0x1b841ae80fb0da2 0x27e436640fb867a 0x16f436c40fb81f6)) (q (w 0x28cc37e40fb81f6 0x25b451440fd9442 0x163c07e85ab0c22 0x1bf407d86f5146a) (w 0x3ee26f86af1442 0x3f607a835107e1 0x145207fc35d126d 0x12c429410189c6))) (q (q (w 0x3ee07d86f88207 0x280208ac1150cf1 0x14844f243198632 0x16f628e8a2e867b) (w 0xc9233cc5291041 0xe8c3f0469186ba 0x13be27484ee8d5f 0x11d2321c5290c85)) (q (w 0x6f4133447588a6 0x8ce1b0823284cf 0x1b361d987e51045 0x86c03e885710b1) (w 0x55c0fb81f3033e 0x16dc2cb85af10d6 0x86e07d813903ba 0x86c0ab818103e5)))) (q (q (q (w 0x4e40ee85970b5e 0x60400d81f68303 0x81c39b81dd0b5e 0x185417384048303) (w 0x56449384550302 0x6061fb81390842 0x11542ce84690921 0x7da10dc0fb0c52)) (q (w 0x103c16542e78232 0x12461b689e90062 0x18a619f846510e9 0xfdc20ec2d30839) (w 0x1b6627484d68da3 0xf0a09fc039027d 0x124a1e1c5b90bf2 0x3dc06345f98346))) (q (q (w 0x1b161df86c48dc3 0x872373c86710ed 0xaa41f646eb89aa 0x1bd628d88548553) (w 0xeb61a583ad07dd 0x1be60ce81a3095d 0xe0237ec60d0c81 0xc141ef47e5808a)) (q (w 0x3ec064430587c6 0x1b5e07d86d68193 0x1502410c0fb1289 0x3ec001454181f6) (w 0x151607d85448007 0x22322a8c0fb0aa1 0x3ec2a6482381f6 0x168607d85a08a9b)))))) (q (q (q (q (q (w 0x16722d1c0fb0b45 0x3ec2a5459d81f6 0x5ae07d816a8a97 0x26722bdc0fb0af5) (w 0x3ec2b0485981f6 0x8e607d82388ac3 0x2252433c0fb13a1 0x3ec33d487781f6)) (q (w 0x3ee07d895a8cf7 0x15ea446c38b07a9 0x111426f48958662 0x1f763ee8212928b) (w 0x256e3c081130e15 0x3924b6c06502c1 0x1e003802d01aa 0x35608d854d0b05))) (q (q (w 0x12ba072c6f50e91 0x3c315499d867e 0x27463ca80130016 0x21624f2c55105e5) (w 0x216614c829f04ee 0x280619882cf05d1 0x19d4508c0b10cd9 0x7da516c2891453)) (q (w 0x6640734a2f8226 0x23cc200419b8336 0x28c626a821091e7 0xe7e2cf85f7073d) (w 0x7cc0fa802301a9 0x5b40bb826e81ab 0xef41dc85e684df 0x239c09888ca8b3f)))) (q (q (q (w 0x17de22f845d12fa 0x21aa465c11302b9 0x4341304a338272 0x28d6236857a84c3) (w 0xba251bc5270a25 0xe3c46c4a3985a6 0x165c2ed85f69477 0x17de258863b0c66)) (q (w 0x4b6209812d0821 0x100a51ec1e51375 0x20820c3c1870316 0x2d20c5c1df03c2) (w 0x4440f941e180b6 0x90e121857a9043 0x1eea47bc2d311ed 0x111428d879f08ca))) (q (q (w 0x290602d815c947f 0x23da521c04706fd 0x18b2522c7d3106a 0x123c2bd4a478b46) (w 0x7c60f8829e9493 0x2864525c54d0b11 0x1f14262841c949b 0x294640b841c949f)) (q (w 0x1f6c2fe84c1135d 0x1b1619f86c507b6 0x229620088a505d1 0xaf4362838f06e1) (w 0xcfc1fb82d3114a 0x15ea362c79f0f66 0x1f6c40a89af89ca 0x123c0de8369071e))))) (q (q (q (q (w 0x12ac25882bd091a 0x1f5c31a834f0802 0xf8c2ff86030c1a 0x11441ae8843076e) (w 0xcfc3d483f70ee2 0x1e543dd86c50f0e 0x1d642928a21147e 0x1e7c22087a9100e)) (q (w 0x137422387b3088a 0x1eca1b4c4df0e2a 0x158c14f44018412 0x9d41db882a88a3) (w 0x158e28d88ad0dea 0xff422584650bed 0x5722fbc4a502a6 0x182420b8597021a))) (q (q (w 0x116c42883e3057a 0x106c4ce445f88be 0x172c2ed863512fa 0x9d40f0829d0b92) (w 0x1ea422f83b70a32 0x1eec2fb879f0872 0x137c22e84610ac6 0x16c200833f0382)) (q (w 0x786403875906d2 0x1a9c1028007025d 0x1cb41168245071e 0x1194384893b113a) (w 0x11740b985630f76 0x7040a982fd02f2 0xcfc403875906d2 0x2032003c3fd0802)))) (q (q (q (w 0xe1c13a83b7045a 0x117428d88ad0dea 0x1d641b481c108b6 0x4be200833f100e) (w 0x199435380e9018d 0xa7c0258059048a 0x1a1c1b481c108be 0x1eec003879f03c2)) (q (w 0xf8c30485cf025e 0x10044038759067e 0xb4c4268370825f 0xf941c780690f0e) (w 0x17242e685db0c0a 0xedc28c8275053a 0x70422e8461025e 0xcfc403875906d2))) (q (q (w 0x1e7c21c87a90802 0x15ea003c4df000e 0x1e52097c46908ce 0xa7a003c0071332) (w 0x44c0f940938126 0x5e60ef81f282e7 0x18820f0c0250ac1 0xc1c1f242fd8a96)) (q (w 0xbc2183c33705e2 0x4dc411436980b6 0xe444a641378b3a 0x1542200c3df07c6) (w 0x26ba22dc0990146 0x8dc27b445d89ce 0x11862bd845f89ce 0x1eda234c2bf1149))))))))) (q (q (q (q (q (q (q (q (w 0x12fc20f4007800e 0x158e05988228ac3 0x2462a0855f0121 0x3022afc33f07b5) (w 0xc7425745f781d6 0x6740a0431d863e 0x13da18fc15902ba 0x12ac3d8462189ce)) (q (w 0x1a1e0e284b08ccb 0x7ea353c2cf05e5 0x24aa362c23b022e 0x1c0f28213020e) (w 0x84238ac1e51152 0x52c219472d8512 0x43c11d81fa8eb3 0x6ec0da859c8ee3))) (q (q (w 0x5e611b81788377 0x1e1e13c827f0b39 0xb4c179858b0281 0xdc0ac4141859e) (w 0xa244b4403b8076 0x424083820e82b3 0x43c12381fa8b17 0x1e7e14485148f2b)) (q (w 0x5ea142c0070509 0x1c431417b800e 0x18f6003863c8f53 0x216a12cc00704b1) (w 0x1c44c47b3800e 0x94600382508f6f 0x20b23ddc00711fd 0x1c1464815800e)))) (q (q (q (w 0x94e0038252851b 0x24c212bc00704ad 0x1c495482b800e 0x1dae003876a905b) (w 0x73a005c0070015 0x1c00741cf800e 0x4e0038012801f 0x33225cc0070971)) (q (w 0x1c1ec40cd800e 0x956003825487b3 0x7222ccc0070b31 0x1c11241c9800e) (w 0x1e0038a22844b 0x12c208ec1890239 0x6262558493036a 0x12c2428c00b0c6d))) (q (q (w 0x9ec2d0485b8382 0x4c007885090c7 0x2c00985c290a3 0x23fe0f3877c9133) (w 0x13f242bc8571431 0x130c0f9492b847e 0x8bc11d85a09263 0x286649884f892d3)) (q (w 0x1012511c49d04ad 0x3a4329440587ee 0x119420346538d1e 0x15fe2bf811a880f) (w 0xf52193c3270a21 0x28fe4a388ad0652 0x7ca529c1930a11 0x21aa52ac23b022e))))) (q (q (q (q (w 0x17e624985f904f6 0x5ea44cc00f1131 0xfba141c2870506 0x14f40e44287868e) (w 0x295e0cb817a8393 0x10ca52cc01d1495 0x296e22089d793ae 0x12ba52ec28f0449)) (q (w 0xefc3644a5f9136 0x6c012893e94c3 0x7fc12b88d6804b 0x1fee28d87fa94c7) (w 0x1bca532c44109b1 0xfca533c349069a 0x120c0bd435186a2 0x225e44b88ce94d3))) (q (q (w 0x1f1c17980b30aa1 0x104c189848894d7 0x173c31d4489882a 0x200e40186d094db) (w 0x229619f84651149 0x28d2535c7d314d5 0x29b414e4a3588d6 0x29c62ee82ee94df)) (q (w 0x1bca539c09f0d8d 0x279253ac3c9079e 0x202414f4a7785aa 0x200c3e24a7987ca) (w 0x5940d381509007 0xbf4238415182d2 0xcfc2f687c485fb 0x17b6411878688e3)))) (q (q (q (w 0xaaa53dc34b07e5 0x2792155c0eb04a2 0xa5a16dc2db05b2 0x13c440049e58ab2) (w 0x26c60e289b094fb 0x18ea431c27710c5 0xedc0ac4a1d943a 0x2a0612c850494ff)) (q (w 0x226e255889b07c5 0x182c2cb88350301 0xfdc08984030c2a 0xcf619e82848303) (w 0xca44a34a838a2a 0x2672194c4e90a26 0x4c447549478c6a 0x161c0dd4a85859a))) (q (q (w 0x1b5a0ddc31f02ba 0x20cc32046d78f2a 0x6ac251479583f6 0x2a1e1c586f29067) (w 0x26aa544c0b10d91 0x27c36449ab8942 0x98c14289aa9517 0x44c3d1425384a6)) (q (w 0x2a3605288ae9357 0x12da451c8a303f5 0x1a547c47f031e 0x9b612c826d093a) (w 0x1452548c61113a9 0x1c146849b150e 0xe1c282847f08fa 0x2a1e28e84e90df6)))))) (q (q (q (q (q (w 0x4b6096818d0825 0x1a4e1c4371385 0x128c4564a938942 0x2a561df86c68947) (w 0x1f32275c4eb14d1 0x77c2bd4a6980b6 0x14142758508952f 0xca4251425984b2)) (q (w 0x13ae19f8a688947 0x24a284c46310b5 0x294c2a3409380b6 0x29443d344838906) (w 0x115e22a845712aa 0x24fa2a3c7d110b5 0x128437747d1910e 0x9fc15987868ddf))) (q (q (w 0x221e2468a488567 0x57411d80390565 0x165c14f829d114e 0xe608981c10b9e) (w 0x7ca159c80b053d 0xddc534480b821e 0x1f7a4aac33f1156 0x7944904a49893e)) (q (w 0x8e60c2823894a3 0x9b2078c0f10391 0x79447f41c98a3a 0x23fe2298a3484db) (w 0xb6a097c453025d 0x115444342db855e 0x28d649a8a62910f 0x50615782d50281)))) (q (q (q (w 0x1c6216aca910b55 0x288c0034985930a 0x267c28e86fb150e 0x25864b08386933f) (w 0x7f41c3894b14ad 0x124a1c3c9251056 0x4440fb482b948e 0xe1e0f28386924b)) (q (w 0x20b23e8c7d102b9 0x252e0f2882d9152 0x127c4af4a238df6 0x168a4afc3f90872) (w 0x140a523c1bd036e 0x1254146847f151e 0x294e274851d0b7a 0x270e1fc8a131385))) (q (q (w 0x41c08584950861 0xc1c11782389427 0x177430481fb0c82 0x15c40d9882f0c1a) (w 0x2ec2a485690ada 0x22c2117c05b0226 0x1e3c392805b0226 0x18343ca46418e1a)) (q (w 0x2a2a3cac113105e 0x1bea458ca53087a 0x1a2a458c8b1055a 0x1d1a458c8b1055a) (w 0x19ea458c8b1055a 0x19ee36281fb0232 0x1e82362c82f0df9 0x16c2a4422f845e))))) (q (q (q (q (w 0x1b0237ec1c10226 0x1bf419f8a69077e 0x298e04f86b294af 0x8b411e8a170d55) (w 0x2a3e29884d8942f 0x8ba548c7bd0f2e 0x8be53184f114ae 0x8bc39789550e01)) (q (w 0x1bf637e8a72845f 0x15bc2e688731021 0x20461d4805b0176 0x29cc0e086fd0f1e) (w 0x14c43b346fd845e 0x8bc37e87190e1a 0x1c940e088108dfb 0x8bc37e872f0e02))) (q (q (w 0xecc3fd422f9162 0x20c4116823d0cd6 0x19cc33886810d12 0x8be458822f0d16) (w 0x24c10c81b30af5 0x1aa4116817b0726 0xe3c12c85050906 0x29a41ef83050662)) (q (w 0x228427486ef152a 0x15c441786090ee2 0x1d1402d80bb0ad2 0x13c43b987b10dee) (w 0x2392049c43907f2 0x8660e088ab150a 0xf12049c2ad0126 0x17744758415059a)))) (q (q (q (w 0x15242b68131021a 0x10e41fc80bb11ca 0xab454881c100b6 0x24e11784390126) (w 0x294a12cc35f10dd 0x5021e2c6fb086e 0xc1c53486f9070a 0x22ac19f88e510fe)) (q (w 0x18241e287bd0382 0x15b42b885dd0c6a 0x1d1c3da805b0176 0x11dc4e18818878b) (w 0x285c14f46fd886e 0x7044c2856f0b9a 0x1e641d486fd0f7a 0x24e1178093078a))) (q (q (w 0xf161d183af1131 0x12040bd82591131 0x146c1e285010906 0x10e427486ef12be) (w 0x24c38c86cf0e06 0x1cba049c22f07f2 0x2a3c15687250432 0x24c39887010872)) (q (w 0x27043364093845e 0x122c25786390c0a 0x1a244e681c1067e 0x10e454782ad0cfe) (w 0x8bc049868b0ce2 0x86652f83e28127 0x8be26c84f10fed 0x1d6c36d8a530e69))))))) (q (q (q (q (q (q (w 0xee40a042599286 0x119c45d889307c6 0x1b142a185dd0c12 0x15a42b68571036a) (w 0xcfc08980bb0a92 0x5063ab875300b6 0x1e54304838f10fd 0x250c0a043c58ae2)) (q (w 0x2641608a4a8907 0x1764051893f063e 0x96237ec05b0b1e 0x250c38e42598906) (w 0x67411c425984b2 0x7dc45d830703be 0x1b142a185dd0c12 0x15a42b68571105e))) (q (q (w 0x44c02d80bb0a92 0x7de27887a1033b 0xf8a11cc2890651 0x2ec2b8860914fe) (w 0x2ea183c05b067e 0x44c02d86fd078a 0x14cc18387370e7e 0x1f320a0c1f70282)) (q (w 0x1cbc02d833f118e 0x106412c843d0282 0x1fbc26c41418126 0x265c3cb41f789e2) (w 0x150c01d81ba84b3 0x190405d81df0ada 0x1e3c3c9811300b6 0x1c9201dc259132e)))) (q (q (q (w 0x7dc21e803b132e 0xee04984190282 0xec21c894311e1 0x37201dc09314c6) (w 0x1b140fd8463045a 0xf8c30485ff0b5e 0xecc13240dd8226 0x7de12987f28283)) (q (w 0x10e43408a7f01b9 0x136c344867f067e 0x19dc29982ad132e 0xec33986710cea) (w 0x13c40ce403b8126 0x1abc162815481bb 0x11dc208812d096e 0x1e8a096c3f9086e))) (q (q (w 0x1cc43de812d01ba 0x18f206ec7190d16 0x13ac38c412d8506 0x29f406e8a610d16) (w 0x7da06ec03b0126 0x1e641d4875d0df6 0xee049803b01ba 0x24e27487390fcd)) (q (w 0x5ea06ec2a70cd5 0xebc30341498292 0x67611c81558746 0x1ad212cc111063d) (w 0x5ac2e04265813e 0x282c545416b836e 0xe8c04442a78076 0xc1e538856c8113))))) (q (q (q (q (w 0xf1611882410b41 0x8d611a82470b41 0xec1538a0b0d15 0x7ec0bf829e8077) (w 0x29401d417f8476 0x91e05886be8477 0x28b40fb832902a9 0x8b411e80dc82ab)) (q (w 0xa9e1d98a8081bb 0xee11d8a110075 0xad211dc1bf02b9 0xb1417f800f0026) (w 0xafc53b44778592 0xde2241c2f105de 0x1d9a157c2af0562 0x57225bc531139e))) (q (q (w 0xab425b41f183e2 0x24c54982a6896f 0x7c2275c4e90766 0xf8a0f8c5cf0b2e) (w 0x1824449853186ee 0xcfc0e081f10bc2 0x1b6c37b85a180b6 0x17064e584eb0d9e)) (q (w 0x13ae34f86e509d5 0x22c2e0809f0d1d 0x10f45098a528b83 0x22c53284eb0b82) (w 0xf52275c51b096e 0x273a1eac2f505f2 0x13ac54645c18a36 0x994275ca8b0076)))) (q (q (q (w 0x24608a80908c0f 0x1a2a31ec0af1045 0x6740fb46418c0e 0x5520cec66f0a42) (w 0xaca0aac66f0a42 0x294a0fbc33f0382 0x3740fb8689087a 0x29940ce86710cee)) (q (w 0x67628d84e90cde 0x5dc3a683d50ef9 0x13a41d982a70b82 0x6f407d41778a36) (w 0xa6414f827704f6 0x21c1f186090b9e 0x3740bb866b011e 0x19bc08a83730526))) (q (q (w 0x67433a84e90d0a 0x1a2419f86731096 0x146c01d84b70cfe 0x19da01dc6070c82) (w 0xab4303803b02aa 0x71432b403b8c82 0xcb402440fb8382 0x1db2024c2df086a)) (q (w 0x4c17f82b9056a 0x1abc1a5800f0016 0x14d41d483f30552 0x5de486865a82ab) (w 0x15320cec8d90cb5 0x8d611a8087011e 0x8b411e87c90a09 0x44c16a8172854f)))))) (q (q (q (q (q (w 0x286c3f387a308c6 0x28fc1d1874c855b 0x13a40ac828907aa 0xb56544874682b3) (w 0x1bec12989630472 0xcb6010811a84a7 0x126c42a83210975 0x89423f818f0112)) (q (w 0x2a1c37d84e9051a 0xf72303c28f096f 0x1d1a1eec341148a 0x132440146418162) (w 0x122c50d82ad0f46 0x12dc51f88ad0746 0x1c6432081c904de 0x1bec0f783d706e6))) (q (q (w 0xefc274875d054e 0x1902137c7ad0d92 0x135a156c6c9133e 0x63c25d44b786be) (w 0x19b2320c32108fe 0xa4232dc0b1014a 0x2ea148c16d02e2 0x16bc0b94307860e)) (q (w 0x60431f81728d5f 0x185c45d463f83ba 0x228c05d4617925a 0x1bf611e808b0d8b) (w 0x186608586190dd9 0x81426789410a05 0x1ce607b81548a07 0xdbc32ac2bd0ca9)))) (q (q (q (w 0x26823a6c4cd08c6 0x5cc26684c711f2 0x44c30683a902ee 0x243c3a6850482ef) (w 0x18341d48177045a 0x1c320885482ef 0xf244ed45058936 0x5de41781768c83)) (q (w 0x190a3a6c1391259 0x240c49646438df6 0x44c37e476d906a 0xbfe17f82b88dfb) (w 0x2162357c6af0c3d 0xe641f243c5878a 0x6cc14e4771866e 0x8ea1e2c3c504f6))) (q (q (w 0x63c0eb423b80b2 0x75e28181fe831f 0xa7c14c81bd10c5 0x1df6054863c8a07) (w 0x116a3cac1df02e5 0xb643f8405380a6 0x25a43ca47c9891a 0x216c45386f9025e)) (q (w 0x15062a085d2825f 0xf8c1ef83931299 0x5660ac87448ba7 0x52012c0250121) (w 0x34082810712da 0x56200ac0110012 0x158a0acc4f10c4a 0x1b443d345638156))))) (q (q (q (q (w 0x1154332462588aa 0x68c237445588a6 0x1894368892d0b72 0xba400e82c28347) (w 0x2142a8446f85de 0xb4c4474625811a 0xea428f87628ccb 0xb4c04c8a4c8da3)) (q (w 0x1e5603e80908ec7 0x1e8c3d681810e61 0x8d20c0c22f0e32 0x21c45178173033e) (w 0x165c2d780511466 0x187c30b86ab0b6e 0x1d3409c81dd0282 0x1c643d687310eba))) (q (q (w 0x2dc08a84e10f46 0x29f40c0845308c6 0x9423f81588283 0x5cc10a82350506) (w 0x4d4264835b145e 0x177c3e281310276 0x184c2d787d3148a 0x275453086150c16)) (q (w 0x1cc43ae87470226 0x1bec3d187190f5a 0x4541b987990f6a 0x222012c463016e) (w 0x1d1c01287e70472 0x29f40a084e10eba 0x16bc274863e804b 0x1eb4398874d0c3e)))) (q (q (q (w 0x1ffc0a0c7a30e32 0x165c45387bc82b3 0x1d3409c861f0a3a 0x1e8c38c87ad0e62) (w 0x940ac81818a36 0x8be1378a8682b3 0xa9c11781f70f79 0x298438c829309d2)) (q (w 0x151c4ea42358e8e 0x164431a812e84df 0x17242e585bb105e 0xa7c1de83b90b8e) (w 0x4be0e0833f03ee 0x9bc23184670f96 0x13a428e87bd067e 0x44c3da80b7022a))) (q (q (w 0x1cc43d187190f5a 0x1ffc3cc8731046a 0x1132012c02502b2 0x1a2a012c0251442) (w 0x23c433b41599516 0x8d60128159110a 0x502141c2650ce5 0x50611a818109ba)) (q (w 0x17f40c0c8350ec5 0x214c1f1804f00aa 0x137438c42a785a6 0x13741178746889b) (w 0x119c097422f8526 0x1a24089833f04de 0x454340868501ba 0x235442940dd89d2)))))))) (q (q (q (q (q (q (q (w 0x4be04f805b05a6 0x2a54137c5a11155 0xb4c22680dd025e 0x1a0c2d08a5681bb) (w 0x8bc06e87ab0e22 0x3760a08025046a 0x374097c4dd0f31 0x50628d868a81bb)) (q (w 0x146c38c826f0f79 0x8d416981410a3a 0x1eb20a0c0dd004a 0x50606e81410a36) (w 0x3740a0851b0f31 0x1c62012c0250506 0x265c3ae40dd932e 0x6fc02c89e68283))) (q (q (w 0x1e8c333811302ee 0x3740a089970a6a 0x37639c815501ea 0x1b4406e89970d15) (w 0x265c54540dd804a 0x1cc206ec0dd004a 0x9601280dd132e 0x8443b682751089)) (q (w 0x506156802481bb 0xebc4a441779442 0x15320ebc25f03ae 0x1442e783c50156) (w 0x1d34067861f00ae 0x1d740e083870e8e 0x1ed43bb82d303ae 0x1ef438c87a30df6)))) (q (q (q (w 0x5dc26e86cd0d56 0x8b406e40cf804a 0x3760f287a303fe 0x216a0bbc51d019d) (w 0x18bc0ab82e907fe 0x187441a85970bbe 0xb4c09c874d0c3e 0xcfc06e87470382)) (q (w 0x1e643d187190f7a 0x5dc0678a7d004a 0x1eb2012c0cf0a36 0x112c26d40cf884a) (w 0x146c01287ad019e 0x1d9a012c0250f5a 0x944cb80250282 0xb52012c0250a3e))) (q (q (w 0x33e01285bd0c0e 0x122c2e788250a25 0xefc4e082190c12 0xcfc0e084e90d92) (w 0x94c3ae40dd8f7a 0x1e6401280cf01ba 0xc6c24940cf8e32 0x168c283862d0112)) (q (w 0x9041188463034a 0xa7c42d8a0f045a 0x180c2e78635053a 0x13a40e087b50c12) (w 0x5064e086c881bb 0x37619f841901ba 0x216c31c86050281 0xcfc13589e308c6))))) (q (q (q (q (w 0x1aaa0a0c4e90f32 0x13c4400814101ba 0x3763de87190f32 0x1b244e080390c11) (w 0x1cc440082d5040e 0x13c43de833f01ba 0x1ed43cc80250832 0x147406787190f46)) (q (w 0xffc0ae4025819e 0xcfc0e0893f10b6 0xe631a85dd0a86 0x8f414f880f02e5) (w 0x146c26e8024819f 0x194c0634025804a 0x920a0c04b01bb 0x1d9c0124177932e))) (q (q (w 0x940bb864283af 0x96012851f03ae 0x75e3d8833f08a9 0x18e4302806910fd) (w 0x148c3d8833f12d6 0x26643c9878509ba 0x259c3ab42198f6a 0x4cc09b422f8e56)) (q (w 0x179c1ca8090826f 0x33a118c1151046 0x1f5c27e40cf8382 0x9061cd8628846b) (w 0x135a129c35f126d 0x85a135c1090216 0xf243cf4047808e 0x10d408381488507)))) (q (q (q (w 0x119406a414987f2 0x13a428340d588da 0xba6124880a855b 0xdea1c3c4d513d1) (w 0xe3c495439589aa 0x171c19787d707d2 0xdea1e2c29713ca 0x145c26684d9131a)) (q (w 0x14941e282750a2a 0x144a1bdc465079a 0x836267820d0852 0xf161df839b10f1) (w 0x6fc02c854f02b9 0x109627288fe8793 0x11361cd897909f2 0x2672212c4e70849))) (q (q (w 0x29142fe4455937a 0x12aa23fc9c1077e 0x7c3854493910e 0xf4c1e8885089c3) (w 0x14d611f887a8a0f 0x249a2a1c1dd0226 0x7622a3c5d50d5e 0x5bc0b1815100ca)) (q (w 0x5d40838105001a 0x71450e8a0682a3 0x28742564163847e 0x11940b180150362) (w 0x25143744163847e 0x6c43b416382c6 0xb5c0ad82e903ea 0x11542db85970b5e)))))) (q (q (q (q (q (w 0x17ec4ce81390c76 0x1ba44cc89070dca 0x58c2e187090382 0x17d40ee86f10dba) (w 0x4400680091266 0x58e51086ff047e 0x271c30c85470b85 0x7740b185e913f2)) (q (w 0x3400489330bea 0x288437f823f0022 0x25cc424815a82c7 0x1ba448385fb0272) (w 0x2400887090382 0x1ac20ecc23f001a 0xcfc4f282d784fa 0x8fc006837b0dca))) (q (q (w 0x71400a437b88ca 0x111437440158362 0x5420c837b02a2 0x82437b81d90d9e) (w 0x18dc49985f50dfe 0x442f18a21126a 0x10c21bdc00d0012 0x1b3c1bd86ed0882)) (q (w 0x122c10486f703b2 0x17d437f863702c6 0x41c4998a21126a 0x3400485e30216) (w 0x10e424441638022 0x5bc27887090dd2 0x5be37b810b020a 0x766274835d04d5)))) (q (q (q (w 0xa5a1bdc2090df5 0xedc47b4297847e 0xa5c37f86f508ab 0x171416984230916) (w 0x16d42d8861b0be2 0x58c3718a330b66 0x4e437d89350c6e 0x2400885e30382)) (q (w 0x12261bd86f7001a 0x1672251c51b0945 0x55c17481110ac6 0x1bc436e858d0b4a) (w 0x9dc13d813903ba 0x122c22a8516895b 0xb4c3e988350846 0x29ac1cb891688ab))) (q (q (w 0x222c1dc805711fe 0x1314372833f0f8a 0x1084292848d097e 0x20d422a80ab0846) (w 0x1bfc16984ad0fa6 0x9d413d82770946 0x5d409c81c10912 0xdec37b86f10dba)) (q (w 0x18dc0b186e30832 0x178c33786fb126a 0x5d600680090022 0x295427b8621135d) (w 0x1f5c19c8333027a 0x171c4f285b1105e 0x8fc14b84650b8a 0x4f60ee86f10dba))))) (q (q (q (q (w 0xb5c09e8a210dfd 0x540a884450baa 0x178c10381750d9e 0xdec37b89350c6e) (w 0x34008866f0832 0x170a00ac6fb0012 0x24cc2fa413d8382 0x44004800d002a)) (q (w 0x41c0068a5a802b 0x17040bb41518216 0x5442e1816f0dfe 0x18dc1bd80150dda) (w 0x1bec0b186e3126a 0x2400885e30cde 0xb5c2fa4015801a 0x41c00689d682a3))) (q (q (w 0x12a423741638216 0xe3c27e416f88ca 0x414209417586e2 0xffc0ba41778216) (w 0x14744894175857a 0x24d436942d789d2 0xffe537899c86f7 0x7044498a0d0539)) (q (w 0x7660ec85ea88ab 0x1ac209ec13d07fd 0x2400881d9077e 0x11542e14489801a) (w 0x10c421a8441059a 0x41c00680090022 0x42e14980150216 0x2400884410279)))) (q (q (q (w 0x42c24587ff001a 0xd5c3e281d88217 0x42c2fd84e904d6 0x12241f185fd0fa6) (w 0xcfc00680090022 0x804369410b8df6 0x42430485cf0ed2 0x41608586ff020a)) (q (w 0xa4c00a80a51071 0x42440e85ea8213 0x24082887f071e 0x542082c00d0022) (w 0x3400880090b16 0x1b6a082c10504ea 0x443bc8105100e 0x13d2082c00d0012))) (q (q (w 0x238417341098722 0x42e08c882f0c1a 0x1b9208cc1c10a91 0xdc2082c1051332) (w 0x4143bc413d8756 0x41600680110012 0x41415c82b506d9 0x1e7c267821082a3)) (q (w 0x45c49841d98512 0x23d2135c8d10492 0x11060cd84170326 0xa9a0c6c18d1231) (w 0xdd62628375014a 0x12da0f0c1e10175 0x18c2f5445589da 0x1fd44a9448980be))))))) (q (q (q (q (q (q (w 0x12a612284a389fa 0x5ca256c4910409 0x12de41787d7117e 0x13d641787d71431) (w 0x1334189840d09b1 0xc4e1b583710fce 0x602206c46708d1 0xf920c0c055009e)) (q (w 0xcde19b8467872e 0x7fc26f84d50959 0xc6018837088d3 0x104227bc4f50bfd) (w 0x71c128447988f2 0x151e24884de838f 0xffa2a4c1c102ad 0x23243fc454f8382))) (q (q (w 0x70414b458b8682 0xec41d2800a8b1b 0x169616e88ec8b43 0x39a2d9c3a714f5) (w 0xb0a071c0e304e2 0xf1c50440e78606 0xb0e1d2836a84e3 0xc0e51089990f35)) (q (w 0xc0a2dac0ed0181 0x14a44bb45c187ae 0x128e34a84a28bab 0x178e17a82fb0769) (w 0x27b22f5c2c513e1 0x29222fac76f14da 0x3d41a845fb8a4a 0x181e510873286a3)))) (q (q (q (w 0xfc2305c85f07b5 0xa2c15543238646 0x201c398428b81d6 0xfc629c89088557) (w 0x71e3dd81c7039d 0x13e02a804f1045 0x1c920e7c7df0629 0x7841b443159332)) (q (w 0x15ea0f0c05b0146 0x119442d43698f8e 0x184e2e8846e8a73 0x1cc230bc9c10d69) (w 0xcf419446198c0e 0x187e2908a82867b 0x93219ec5210679 0x213a126c49b07a6))) (q (q (w 0xb841bf46218a3a 0xb341db88528c5f 0x233a31bc37f06fa 0xdc40c3838f08ba) (w 0xaf43eb860d02ea 0x117629e85b2830f 0xa7414f827f0485 0x6b442a4243930e)) (q (w 0x6b62748515044a 0x6b2112c33112a1 0x213446f453d8a3a 0x21fc19f86010bb6) (w 0x1c9426e85230e5e 0x1cc44f982cd1332 0x1f5c4bf42cd80d2 0x22c34e463f8c1a))))) (q (q (q (q (w 0x194e39186438cfa 0x215a0d1c4190345 0x20d43e98379098a 0x25404d8822898b) (w 0x135c11488288137 0x19be0f283f906c2 0x49c20981990405 0x664377817a8333)) (q (w 0x7941fc80110cde 0x11dc23c800e8cdf 0x85c11584d706be 0x5ec0f2842d05c6) (w 0x58c1fc8499137e 0x4ac3bc42e3892e 0x22dc15a442d8296 0x136c2164415882a))) (q (q (w 0x10cc0a584150966 0x58c1fc866f05c6 0x52c20a89830822 0x19bc1fc82e30866) (w 0x4ac20a42e382c6 0x10c4217814b056e 0x10b60b1866f07f2 0x4ac0a8c1510bd1)) (q (w 0x6641464433882a 0xfe4219814b042e 0x6660b1866f03ca 0x11e625984db0ef1) (w 0x66621682e30331 0xadc2088479085d 0x1054219812b1306 0x1bea095c3f90cde)))) (q (q (q (w 0x5dc21884b309b6 0x4ac08381050dee 0xb843ac410787f2 0x41e1fc8199020e) (w 0x84a082c1050ded 0x4ae083842b03ca 0x66609382690405 0x8a40bd89230291)) (q (w 0x79440d88a90293 0x4ac0838437020a 0x7fa114c3f9118a 0xfe426b88a90292) (w 0x41c21b810503ca 0x49c24241498256 0x52c1468216824f 0x41c21b810503ca))) (q (q (w 0x49e1fc82c5024e 0x5240938a510571 0x8a40838437020a 0x127c22a800e824f) (w 0x52c21a812703ca 0x542093c12b07f2 0x41c21b812714a2 0x1ec07c41078452)) (q (w 0x52c16f89e0824f 0x5260f588148257 0xf7c1f183911129 0xb941bf4229860a) (w 0xe841d386f284d3 0x8e6290823885bf 0xa0a170c51d1329 0x149c0ec428389da)))))) (q (q (q (q (q (w 0xb8e1e785fa83b3 0x73a182c51d0a09 0xabc3be41cf87a6 0xf1612283c4855f) (w 0xdd20c0c05b0301 0x66c07142b18562 0x1b4071419b8632 0x8be229822e80db)) (q (w 0xc6629484ed0c81 0x10c21bac28d1271 0x69e2658593034e 0x247a208c00b02a1) (w 0xe1427c416d82da 0x156c0ab438589ca 0x105612587ea82af 0x108a215c04f0b39))) (q (q (w 0xbb20d0c1a1034a 0x9ca073c2ef01ce 0x80e10181a58522 0x1b2a073c54101cd) (w 0x4442a84273813e 0x20d43e381a28523 0x5b40bd41a38fa6 0x154c40d88a9044e)) (q (w 0x11a20f4c36103d2 0x1f0426e80c10546 0x10b640084dc844f 0x186030805d0bc9) (w 0x241c10e84d51375 0x1e6c2e087c0885f 0x206c07081e88867 0x38425641e993fe)))) (q (q (q (w 0x1e3440e84df06ba 0x7a403080f90162 0xf5c37f82930f82 0x30c36580c10866) (w 0x1d22030c2270ebe 0x18637f80611296 0x7a648280291455 0x2ea0c8c2630321)) (q (w 0x2534233405380a6 0x10041de83b905e6 0x18e43028616844f 0x1864232833f0962) (w 0xc5403487230382 0x266439842638e62 0xc540418724862b 0x70430c846504c6))) (q (q (w 0x20c155871c8107 0x98e15e84068107 0xaae2478135083d 0xdc218ac2cf1301) (w 0xb941b14401858e 0x872172c2fb0712 0xd744f442fb86ba 0xb36166850706c7)) (q (w 0x99616682650e45 0x19ca120c2450481 0x99602582650186 0xe6c1f28a1f0c11) (w 0xe6c53c4433848a 0x1be40c34435848a 0x18e4201892d0f92 0x177c15f860d106a))))) (q (q (q (q (w 0xbbc47985d90bae 0x282c394877507ee 0x20c19f84650e02 0x1cac26e85230e5e) (w 0xb3439182650e3e 0x1c9c30389990e4a 0x177430186168107 0x1c94132833f05de)) (q (w 0x20c48387751332 0x1cba0c3c2cd0e46 0x20e0418187138e 0x61e2ff84c110b9) (w 0x9961df8a050ffa 0xb361dc83590ff9 0xa0a0c0c1810bf9 0x13a429f42838a5a))) (q (q (w 0x115619883e28807 0x1cc2233c27b0a95 0x165c0ab40838106 0xa1a099c1330b6e) (w 0x1edc0414157879e 0x97e12f8082850f 0x8c05380ad0121 0x9f40ee853510fa)) (q (w 0x15ec0db862288d3 0x12161e9895888f3 0x20a24bc3a70801 0x32c3cb449989de) (w 0x141e40387bc8a0b 0xe3c279865506e1 0x15061e88a0889e7 0x27fa2a5c9d911bd)))) (q (q (q (w 0x10c10a45538756 0x156e030868c8087 0x1ea416483171391 0xc5e21c83f91186) (w 0x5421efc4f707bd 0x8fc31444f7903e 0x42c2ec893e8b27 0x42e02a82c1011a)) (q (w 0x16de04588270d2d 0x7822f2c0a30cf5 0x216c2b686330bb6 0x7c19f82410072) (w 0x7860f7805b08ca 0x44c30684f31279 0x6ec01f889289e7 0x16c2c785d91176))) (q (q (w 0x73a01fc4f30226 0x16820ddc49f05ba 0x1cd20e7c35d13d6 0x288440387490a72) (w 0xf84301863505bb 0x241c39f836b071e 0x1cf419f8a0b0e06 0x237a1f0c35d0e8a)) (q (w 0x14e648382fb12ba 0x18c423282450469 0xb7407286970e6a 0xe3c21381cf100e) (w 0xbec1db836b13e6 0x241c39f835d07c2 0x1cf419f8a0b0e06 0x872072c4df0e8a)))))))))) (q (q (q (q (q (w 0xc20e7c36d12ba 0x8040ff88fd01c2 0x9040418697085e 0x135440387350e12) (w 0x1cec0128749039e 0x1c0c483873f01ca 0x3963a2873d1416 0x1cd438481e10105)) (q (w 0x201c381873f0e6e 0x8d60128749039f 0x1cf407281cf0ce9 0x73e4838a0b0e8a) (w 0x20c2b685b70175 0x14cc39a801f0072 0x1cec1ae81cf0e92 0x241c39f84dd046a))) (q (q (w 0x282c381805b0e8a 0x266439e80e50cea 0x6de0db85e481cb 0x73e0ce838f096d) (w 0x8d60f281051059 0x8a216ec28f1215 0x261c14f81b90366 0x73c2e385ff0453)) (q (w 0x1d6c11f86c7077e 0x1dcc3cb87a1100e 0x8d404187170f62 0x943df80e51332) (w 0x8a20e7c9071416 0xaf446f4229877e 0x13e425f886d07c3 0x184411f81cf0f12)))) (q (q (q (w 0x20c2d7864d0b56 0x282c38b80e5046a 0xdac1c789070f42 0x8fc0ed84d502e6) (w 0x1c5c07282350106 0x5ce48387a11416 0x5cc26f835d1201 0x3943df81cf0f12)) (q (w 0x209c35441738eb6 0x14e4344805b0dfa 0x1e843ad817306ba 0x39411a80830e2e) (w 0x73c3c489071416 0x18142984173900e 0x1e042e6833f04de 0x73e384823f12a6))) (q (q (w 0xe41bb860307c5 0x1e3419f805b04de 0x27ea0e7c1cf0f4a 0xdbc258822d099a) (w 0xaf431d83b312a6 0x1f440f886530b96 0xcfc02d81190072 0x73c01d895b0f02)) (q (w 0x120a01dc0830382 0x9ac0b54119862a 0xa7c3b4809f02f2 0x17642e785af0fae) (w 0xcfc04c81190bc2 0xe44232810b047e 0x117c0b541cf8b26 0x1f5c14f8769013e))))) (q (q (w 0x8fc2f085d90b9e 0x26408c416b88ca 0xcfc0e7811702d6 0x164c1c884650216) (w 0x16bc0db829e822f 0x116c11386090b9e 0x5ae232810b047e 0x192c0dbc60510fd)) (w 0x119440e838f1256 0x39f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,9445872507299181199522),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,12886237208),(15,8412530502476195242009),(18,139103523110999),(24,14765301893),(28,128452537753131901211975688),(29,314458794373708374718628846364768887709721),(31,11419241680770992878519223654280091305927707533337),(33,104465886683271),(35,896320791733747847),(36,8523413689380193239175),(38,16644489241),(39,1787965337627672585),(41,123622995624126564679229460),(48,138550613057660),(52,1761373),(54,5111711973284187490642955926216848),(65,1474612),(68,139104865722574),(72,1033125766064871882756),(73,140754468700333),(77,1787965338030383108),(90,2398355979150169522184),(100,2150128559605231334346751075393563),(101,16711950529),(102,1085489568940392610),(103,34155880939179279707873309),(106,419248647526212502388084480795719975976966),(110,689125511791869968),(113,623988277804270929959900651660),(114,1121528264114225206),(115,812118891499541243854078394372),(120,8892344059559316570269),(121,9445602264932789985425),(125,756683909819277361),(126,9445818456959444263057),(127,16980386007),(128,140752388079739),(129,617046481572593734),(130,1966243),(131,127008962437301),(132,1711436585126076507),(133,34156139355750087683940357),(138,548888),(139,1393950400152331918238236165254716885240586248),(140,446468079719978971739744572108268592234500),(141,10773348923201055662084),(142,10773389486384832880644),(147,4543774792309250213739999916032136),(149,1040455772629557383),(150,1040437629076996258),(151,17181704288),(153,15975128093302922223652),(155,2150098843603716459575852614696964),(158,15101100189),(159,10846928735012546469897),(160,689067237541281801),(164,860288146155643045),(166,70126220951332925597876358),(167,1035923583082487942),(168,131951194325124),(170,139104395993248),(171,9445818456959310487712),(172,16644243543),(177,127558852722851),(181,170159960956095204863065938141444864942100),(182,1135012671898640540),(183,812186593374793230410742022193),(185,1121528264113651766),(186,14020088501502648746021),(187,129757943210147),(188,1387177408666705956),(189,102266259734690),(191,11807303351597028188180),(192,874016801191287238682191536137),(195,1589839394113216572),(196,911234489795985226393818087465),(197,2150190453584401461496005454520324),(198,1031448572636569773),(199,8855301950424768430248),(200,1153060605781328045),(204,1139536611954278573),(205,623994324093756124721187127453),(206,15385575404921151725609),(208,1612345296145604655),(209,68623667167318067974553849695373459522),(210,76169411045737387634639004),(211,75868876875959185482023074),(212,77380144857966262831538351),(214,1153060607727730850),(219,235852828254300),(221,140752992264399),(227,77378373722796522057474193),(228,9335137972723360481437),(231,64984374999267035268522037),(232,1612356293946564678),(235,202326246514785),(236,136904097407159),(240,37886669305527529032533606010869587993),(244,12147826821),(248,130868618288730361684992008),(251,4169401061503622676521),(257,5111642646828377428008881563664540),(260,2040049),(262,9445782431458343149735),(268,876630),(269,119687751809980541771923502),(270,15302541444),(272,1270082716897075218),(273,126035017979635242799349786),(274,193520556695583),(275,1010265462141191375150966825026),(276,479170744280076426255796059554922390429727),(279,14020390286112150470763),(280,20771337599837721755763337266649415684),(281,1867923),(284,139102114029751),(285,1333101226581327889),(288,4612194980717128065053),(289,53171655395067583412431608611286155295),(291,123151745474615),(294,139104395911375),(296,869298643609600157),(297,16980386011),(298,815249400767201437),(299,1139514621721690274),(300,6004321182253595136336352428212229),(303,139101174472756),(304,1062975421307985957),(305,13134969058334853603364),(306,37782510945686460534587423),(307,563012082002829357),(308,1035946125889749126),(310,9445872498503692230835),(311,279803768539670353421751623705),(312,15101288663),(313,138546787311641),(321,123709756547255),(322,106115691282594),(323,869298643609600052),(325,9445602257235269099673),(326,105015642783906),(328,123615100264526885496700934),(331,11806479192865823432752),(333,11806425149670295044113),(339,17115798362060730315556572930930704409),(340,1153045214430617760),(341,13208377720165357707305),(342,139104060407996),(343,14648255077280829923332),(344,31133418915285803584520217),(345,3579091732649453518896),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(353,14698561693),(357,125358017388676),(358,436899747497435206),(362,16644489303),(363,139104396026044),(365,262474421489161483201370275844),(366,127005875388591),(367,136354543149262),(368,139104395690157),(369,1121523315909484751),(370,1121528813065003142),(371,11363649242107861958661),(372,11363757328498919055401),(377,15053020595190753755202),(379,923326993851793540),(381,15302582404),(382,277331515939669825596911108140),(383,65894242622850078675615876),(385,16711123040),(386,9335137982619367956642),(387,360326454774497288),(389,140754468610253),(391,9445746397715199697049),(393,1153060609539834076),(395,9298280541413728624773),(396,132506655138011),(398,1657386791655301168),(399,732949363068065805943653335046),(401,9445746397715132563616),(402,14430126287),(403,1153058958460182727),(404,140754468593854),(406,10773348923201055662093),(411,193522435891277),(414,1139536613699231906),(423,1603350193599430733),(424,9445818456959310045329),(433,1761485),(436,3813571725788089097428966604677465285943738412),(442,9445818455307559731362),(445,1335348),(450,1711436584253612092),(451,1679539),(452,16712081639),(458,122060220711091),(463,262472305979671133941301526556),(470,77380144799411770892746909),(481,262472306053458110236139733022),(482,37782510923156367232720925),(484,2398355985747239272465),(490,123160269340877),(492,1026940575633998021),(494,31133418946815949248184337),(495,37782510954696407897251876),(496,1761349),(504,136905372786881),(509,15436906723),(511,4169459609948045951024),(512,14765629573),(513,9482756993748729331904),(514,1603338098971279396),(515,13134644792563807584292),(518,4169419078102162186310),(520,8855419053362740609158),(522,11363757328498918924313),(526,1612349146651181143),(530,37783470270965980770877486),(533,262463237744553761984097697801),(534,16711123008),(535,1121523312956342404),(537,37783101264010968750694429),(538,4612122911576070422557),(544,69219342092158518741434525),(550,63140865380791356107833936900438474781),(552,3579091739246523285552),(554,193520556818511),(555,1035890043883544624),(557,1842020080779730948),(558,1085491219013312672),(560,517249969098023311461261407400700556984364),(563,117571946960034927953240108),(564,309504657079770822412660342808),(567,12102523333613684621382),(568,34155954870293305429254226),(569,195720251220004),(570,307042076661112988414421516332),(571,125908712800453),(572,148380726276937133354443399985792811409452),(575,3800466176182147399711),(578,136354408882380),(579,1080994217999302828),(580,7895967656007152246870),(584,15638085797),(585,61146779985817524438604509915531132972),(587,15101173893),(588,138001595465780),(593,445705566861896854066581479465),(596,37783101313557161721536541),(598,128107199037621),(602,9445818464106941382829),(604,125358957019342),(610,1022627332297918447693611843624),(624,68916667739741308687400985),(629,76473081297118850762317849),(631,138001595670684),(633,126035128867287808038314025),(634,15385147558008749203492),(635,1080968376455577732),(641,122113314206249757130063927),(642,1121528261563514976),(643,16107708528),(644,13577871053489693007913),(663,12953510054),(666,4611978786491584626724),(667,136905372786913),(669,1044962122512515238),(670,1139543211775852706),(672,1794263),(673,37782658398028115369959465),(674,1769950938648330244),(675,16711827621),(676,10920981434130827100196),(677,118210117935238),(678,1823994134176776196),(679,4169459609948045951017),(680,1842008532686258180),(681,15100780691),(682,15385147558008749203476),(683,3514653),(684,1445717610041311280),(685,138550612819992),(686,3481873),(687,1585329197751713884),(688,1612356293946564646),(689,1787976885251530756),(690,226505905651792),(693,3449113),(695,3514649),(696,3547417),(698,3318043),(699,1585335794821480477),(700,3416349),(701,262470492037476332793191841836),(702,3547421),(703,14315123785353289572356),(704,3252517),(707,3252519),(709,3579082717203525869585),(710,96718677764131257546350633),(712,3449129),(715,3547433),(716,1139547607204798626),(717,279803768797969806450093269000),(718,1783483730447679532),(719,119687567288493311217205314),(720,121509860581509),(721,1842030525603495980),(722,1040455223410835663),(723,13023964316573926596628),(724,37783433305389451108917273),(727,3547445),(728,3383607),(729,1153054010859167904),(730,15100780697),(732,14499618272979467206722),(733,14942340130748496445506),(734,139104396042430),(736,16711950460),(737,756685010740740136),(743,3547457),(744,3252549),(745,1010265461698437987236542169117),(746,8892375605650248040624),(749,3449161),(750,3481929),(751,3514697),(753,1135030266232430748),(755,14610298737421724516418),(757,15369773261),(758,2150098845719631791801134055735300),(760,3514711),(762,37783101282017120721641489),(763,12953297049),(764,906265804603555089398026919989),(770,3514721),(773,37783433305411993916276796),(774,3416421),(775,3449189),(776,3481957),(777,14648192030184112226374),(781,3481959),(783,9335178527112856871074),(784,16980517069),(786,15089733919008555704326),(788,4612194980717128286268),(789,1008886589873487968),(791,127008023134343),(794,3481969),(795,968389375115788296),(798,14647106643978929455108),(799,15385147566807593812028),(801,7895909108658213396501),(802,4611978786491718869030),(803,1134992872366907445),(807,14020556928097073471548),(813,10201260087),(818,12101528030948404568089),(828,132506252443855),(835,13577312604387119996945),(840,1761487),(851,123314344715807602564980802),(866,2213847999418284015624),(874,118211593625671),(875,51177427936563469212387985891740778502),(876,139103389237426),(879,1026920232789541001),(880,123708011389064),(883,940942028867029695485570416676),(885,15302287492),(889,136354073264332),(892,1657386790648406055),(900,4612194980714980483113),(906,1499317),(912,4612194980714644938793),(918,12953510066),(923,1491011),(948,1441220604597878837),(949,100617260728482),(951,13577366650332836798481),(952,193520556679197),(956,136349240836228),(963,14610298723676822274079),(970,126113985115242500),(975,1153058958460068023),(985,76171182117838041390874820),(993,1441187618913443871),(994,1540287703718486098),(995,12618036870511105556559),(996,13208377720165559361615),(999,12148162621),(1001,3383639),(1002,4169428084752600719427),(1003,3416445),(1004,563012082338471996),(1005,37783433354953239219109968),(1006,1071984270166646950),(1008,1802459),(1009,8117549265122436989068),(1010,122060220211335),(1011,140754468831452),(1012,3121521),(1014,139104932954332),(1020,1441187618913329169),(1022,3579091739247999860806),(1023,16980582632),(1024,17247993920),(1026,1153058959735447742),(1027,2040001),(1028,2892097),(1030,29319919473864323361112112),(1033,2629943),(1035,3023207),(1038,1802455),(1040,11363464594523139940357),(1041,1787965337157812228),(1045,33551602663459632861003820),(1047,3416373),(1049,1080995317645164711),(1050,3383655),(1051,85838345315539249942134796),(1053,1134975282328625239),(1054,106115020128413),(1055,1445688469291941908),(1056,16980476129),(1057,1818839),(1059,1040453574143000708),(1061,684600476050317336),(1065,436900846270726152),(1069,13577312604387119996969),(1072,4612235510914415722556),(1074,11990861078954968186946),(1075,262470492369526738817313349636),(1076,12282405028),(1077,1396149973036736550),(1079,1126024165750956215),(1082,4612172460519632535612),(1084,3579091739246523301948),(1086,2398355985748044693524),(1087,193521630584924),(1088,4612235510914550038588),(1089,117653515984921),(1091,279808000370424893023302664236),(1092,2951794330158475034632),(1093,34155733387751284634075144),(1094,1008928926910300366),(1096,1477242806694625288),(1097,12101573072442370629657),(1099,940942028867029695485570678852),(1100,981897982156013608),(1101,4169459615997507649616),(1102,4169450602750603296816),(1103,508960090381402120),(1104,141303955292272),(1106,37783101282035265012547652),(1108,12148162733),(1109,4169401048307872243732),(1110,140754468847806),(1111,100061397041177),(1113,1720413),(1114,136904701436071),(1116,1261037034399662085),(1118,819708464871432246),(1120,15790975927630359339028),(1121,15369732229),(1122,137454121574547),(1125,10920927384338698674184),(1126,11437274089915827929119),(1128,14020088513050473570349),(1129,7084252354570109820981),(1131,9298023809293577765020),(1132,1802309),(1133,123151745474585),(1134,1008859097451716663),(1135,1761476),(1137,76473782579614785410146357),(1138,216195324652494868),(1139,1333091880732508185),(1140,1612349146651058246),(1143,1761478),(1149,91819959591047),(1150,815249399827603589),(1151,309519165997544756919495245870),(1154,14093983877),(1155,16711999717),(1156,140754200436967),(1160,106115154460838),(1162,1080981565830127687),(1165,131948912238647),(1166,131953610063959),(1168,125906229543045),(1169,131403921899695),(1170,11363433067675876753413),(1172,1445717610041450544),(1173,14020088505352482988085),(1175,12953510069),(1181,37783101282034713109168169),(1186,16711983273),(1187,1914091971422199856),(1191,1139540462862303411),(1193,1441214007528095785),(1195,1585335794821365789),(1198,13221699717),(1199,136904701681871),(1200,1153060609606656188),(1201,1153060609472446652),(1202,981897982156210240),(1203,14020088513050138124341),(1207,1153060607257886927),(1208,13134644792563942072388),(1210,208924121587772),(1213,14765711556),(1214,1477224662940590105),(1215,114861087508179586625601596),(1220,623997346814183088106639982782),(1221,131407076188294),(1223,193520556818449),(1224,12752183335),(1225,1135030266031128732),(1227,16980582625),(1228,2040033),(1229,139104395952316),(1230,1657386792662081584),(1233,3800466180030908203016),(1234,100617260572807),(1235,141302210945190),(1236,4612122919274464043068),(1237,1117018055470555173),(1238,87971199066245),(1240,13577312604388260847633),(1241,126458267320454),(1242,1612350795918622799),(1243,1049447026616762533),(1244,9482513769128321556613),(1245,1026920232789540996),(1248,1585320400987488287),(1250,139104932995301),(1251,16712081637),(1254,136905171460325),(1255,140754200355045),(1256,1008926177124515936),(1257,226504764604424),(1259,8560329705974331129990),(1260,108314513285254),(1261,1153058959735447774),(1262,1153052361591742654),(1263,1153054010859184318),(1268,1720525),(1269,127008023134415),(1271,233650919079944),(1273,14899929286),(1274,3579091732649788907545),(1275,1135032458006888515),(1278,118209647952019),(1279,1802387),(1280,1477234009930588228),(1281,1117020816129425449),(1282,1585320401323089951),(1283,1657386792661819409),(1285,16711999657),(1286,2695489),(1287,13577312605486631624745),(1288,83568722632728),(1290,12282282131),(1293,139104396026076),(1294,202864257892400),(1295,1950120765420961833),(1296,2072825),(1297,16644497589),(1298,4612235510914549817373),(1299,139104194404535),(1300,100065759387672),(1301,14161453220),(1304,14161526967),(1305,11437445230550093045801),(1306,7084410011351044702364),(1307,1126036812013772990),(1308,1477237308465479748),(1309,761925),(1310,1026921332502495364),(1312,1333091880732491801),(1313,118211594215559),(1314,1860043277261791270),(1315,15089945617330784911409),(1319,13209409048328652177495),(1320,125906363785349),(1324,10883889788148015767558),(1326,77380587633858430155284642),(1328,136345952182359),(1331,1117016417277452433),(1337,131948912238617),(1338,136354543165644),(1341,9445818456959310471328),(1348,16643711031),(1349,16643711001),(1354,1080925489730412631),(1355,2150158270771006118239079124811820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742598,get4 s2742598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc0edc05b0c6d 0xdfc45a89a6846b 0x3941ae84dd1086 0x646144819084d7) (w 0x1a3218ac8070ced 0x83426c43779442 0x149c1448211042a 0x1e0404f86c0841b)) (q (w 0x4621bfc90704d6 0x1f5c2ef84730212 0xc7c2c785950c1a 0x264051854d0b12) (w 0x86401f411980b6 0x13c44fb84190232 0x1194085833f120e 0x5cc39082370226))) (q (q (w 0x7bc2758272807f 0x8343a7410b816e 0xdfc01f80e50216 0x7bc13580b70076) (w 0xee4838a0b02e6 0xfe3a787090f19 0x16406380e90cd1 0x2704365410b8096)) (q (w 0xcfc08580390c06 0x42e41d81f68073 0x1c2434680390c8e 0xdc430682628073) (w 0x18a41f1838f0bfe 0x46619f86b9077e 0x1964106c0e90181 0x13cc31884b10386)))) (q (q (q (w 0x119408c824b0d32 0xfc01c86770ebe 0x9ac19f81131442 0x270201cc03b02e6) (w 0xbc42ee86c10c06 0x162c1c78371057a 0x1a84106866100b2 0x943d2823f086a)) (q (w 0x1a043a987810382 0x9ac01d833f0072 0x201c0b989071416 0xee012870a8073) (w 0x195c07d8a1d0edd 0x90411f8693041a 0x5aa07dc8070e0a 0x1c1205cc1170172))) (q (q (w 0x3ec33880b9100e 0x1c6c38587070e26 0x1c3c0b9826b0076 0xe650589070072) (w 0xee0e0833f0869 0x178c44684290a31 0x28d42778031041e 0x9544348a3d09be)) (q (w 0x166440381e505ba 0x9ac01c8083020a 0x26640728a0b120e 0x18343eb86e68073) (w 0x149c3a840b988ca 0x1c3426e83030e12 0x5cc3c787150106 0x26644838a0b01ca))))) (q (q (q (q (w 0x201c3a840398072 0xe61c4803881cb 0x15ea07dc5a106d5 0x17415c4105843e) (w 0xdaa05fc0bf135a 0x18b40c441179456 0x18c40998a010b46 0x92411b86150bb2)) (q (w 0x1194390840709e6 0x4660ee833f0226 0x119430687d7112d 0x5ae4dc80828267) (w 0x8720b9c83d0105 0x1684200418981f6 0x71415942198016 0xe44272860a838b))) (q (q (w 0x9ae11f846884c7 0x1a7a159c8d108c1 0x1c34390824b0bee 0x10bc0f480c28573) (w 0x19fc3c782b90106 0x10f421c85050196 0xae61818a0b09be 0xe440e8a110cf9)) (q (w 0xeac254866a85bb 0x282c33882dd071e 0x14dc344868108ca 0x19dc4cb868d120e) (w 0x277216ec2b90cfe 0x23743a842f1893e 0xc7e15c80391332 0x17d432f89ad085d)))) (q (q (q (w 0x241c3c787090106 0x1c341c487970606 0x18fc0ba80b886ff 0x3a434f82450173) (w 0x17d42e3865f0fae 0xc0c232837f053a 0x1e5c0e089070f1e 0xb743a8870d0712)) (q (w 0x5d650582b9063e 0x139c435807d026d 0x5d209bc2070e6e 0x152c04141759332) (w 0xff44ae82ca848b 0xae448387528573 0x46421780828573 0xae416282c70ea6))) (q (q (w 0x282c38280390832 0x5d43ad842d0eae 0x259208cc2bd0e9e 0xd7c1d8882b0636) (w 0x12ac1b68371036a 0x13cc34c86310962 0x1c84124824b046e 0x119438287570832)) (q (w 0x135436f80c2836b 0x1d4c0da808306da 0x282c19f8119120e 0x4660ba875b085a) (w 0x27ac25c41b591be 0x20741ae8699074a 0x1d4c38287210496 0xd4c09380c68573)))))) (q (q (q (q (q (w 0x63c002802f00ea 0x27ac0c4890502da 0xd74256842f0622 0x5d41eb8a0b103a) (w 0x20c017c4df120e 0x13c450589070572 0x6d408c875b085a 0x143418b884680eb)) (q (w 0x201c1c480748233 0x1a433e4075862a 0x49e1af82c280d3 0x2e63eb84650171) (w 0x1b020b6c1ff0105 0x63e01c89070162 0x63e0c789070f01 0x70423289290539))) (q (q (w 0x9f4505870b031e 0x6d60ba80750072 0x1af40da83890f11 0x7fe26a88b2836b) (w 0x246c38480b10d65 0xe405881b48573 0x1f3c0ff889c8587 0x1acc0e0893b067e)) (q (w 0x6d415c80830586 0xe4505817500ea 0x63e252818f08ca 0x63c01c891b0369) (w 0xaf4099418f8712 0x1a41ae836d0c62 0x122c4ce406990b6 0x1b042e589cd0c6a)))) (q (q (q (w 0x5d411f870912a6 0x1d450586b30382 0xbe01788de836b 0xa4c36381b50106) (w 0x6d60c784f100ea 0xcfc1b9846500d1 0x6d60da866c80d3 0x24ac27c813701a9)) (q (w 0x8c103873704ce 0x16c40ee887d0a6a 0x1f5c4ba882f0b8a 0x13c411f82990b8e) (w 0x3541cd809081ab 0x14d4011807d015a 0x77411f827d10fa 0x1d40da80390106))) (q (q (w 0xbc0c7407d82ea 0xbe27880750526 0x1a433840ad80fa 0x1f40ba8075005e) (w 0x153a034ca0b031e 0x19c434089cd0916 0x9f45058069015a 0x5d403a81b50072)) (q (w 0x273408c89ce80d3 0x1d42788293002a 0xbc041407d831e 0x1c5c03e87a10a86) (w 0x6d413e80690d12 0xe2403a80391416 0xbc51087a4805f 0x273c3ff811880d3))))) (q (q (q (q (w 0xe240348439139a 0x5603a8293002a 0x241c3d280250f01 0x560178a0b002a) (w 0xbc3c680b10d95 0x27ac0c440258072 0x33c35683fd06ba 0x20c0ee83890f7e)) (q (w 0xbc00a871b00c2 0x9401c8a0b00ea 0x9628d81ac802b 0xbc1bb8a210029) (w 0xbe0528882802b 0x12a2034c00b05fd 0x17fc502407588ca 0x20043ad86b90266))) (q (q (w 0x5dc00f407d8ea6 0x58c21883730966 0xadc45a843d1212 0x18ac2e182bb02a2) (w 0x28aa056ca0b002a 0x2b4018c36b0062 0x10f40a640ad93fe 0x2b401882bb02a2)) (q (w 0x27fc5058039040e 0x1a4c120871a815b 0x356382870f0e2e 0x13540028a0b1375) (w 0x26641b580ad120e 0x133c10140ad8106 0xbc428884910456 0x136401c820705c6)))) (q (q (q (w 0xea41d583cf093e 0x3c20841198a4a 0x273c11981190267 0xe9c1d085370a4a) (w 0x13843bf41198196 0x1d4403a8302826f 0x7a03ac78f0d3e 0x5403a801f814a)) (q (w 0x1e5a03ac9070072 0x5401c8075003e 0x2b44038119071e 0x20c26f843d120e) (w 0x7c06a870c803f 0x201c08c8a0b1442 0x137c21e8907015a 0x257c23b401f8106))) (q (q (w 0x1d61fc84390f66 0x1acc36381e10d81 0x1f405886cb01ab 0x4dc46d82070e6e) (w 0xe415e836713d6 0xe3c1198133002a 0xe244038a0b00ea 0x4641d983a50762)) (q (w 0x1b2c06a86b880fb 0x237c09b88db013e 0x282c00a873700fa 0xe2403a8039040e) (w 0x201c1d983a50762 0x29409b407d8232 0x8cc099807d0376 0xe941d8838900ea))))))) (q (q (q (q (q (q (w 0xe450581190766 0x20c056801f002a 0x1d60098132803f 0xee41c884e50fb5) (w 0x1a6007806880fb 0x2b61d183af00e9 0xc2b982210b51 0x27404b80a10032)) (q (w 0x155c05d883701b6 0x92c1cd85ad0ade 0x7741038737082a 0x5400f808b0072) (w 0xe9c23b83d88007 0x169440e836d0742 0xe3c4bd401986ba 0x119427e897f057a))) (q (q (w 0x19342d586110496 0x77418184150b5e 0x25e00a8039003e 0x149c35f87c30ea1) (w 0x1e5c04b878f139e 0x20bc2e3824b0712 0x7c0ee8303082a 0x26643bf80150072)) (q (w 0x2884001878c812f 0x143442140a1812e 0x1c6a06ac9cd139e 0x5419f8a0b03b6) (w 0x466510800306ba 0xc08c83890f7d 0xe51080970142 0x25e1ae832501f5)))) (q (q (q (w 0x35606a80a185f6 0x1a6207dca210d5a 0xe2436340d581aa 0x1b040e7801e8233) (w 0x3ec01c827d0232 0x119417286a88233 0x25c27e86a11326 0x207410e838f000a)) (q (w 0x4643b485c70fae 0x35411f890706ba 0xc07d83d71442 0xfc4283401f803e) (w 0xbec29389ce81ab 0x25c11a869281f7 0xd7450580d501f6 0x7e001801f002a))) (q (q (w 0x241c00c80a10d3d 0xe2001c003003e 0x2940018015005e 0x1b1a001c039002a) (w 0x4e42a44015813a 0xe613b8466803f 0x11ba04bc25d0105 0x25ea050c46508d6)) (q (w 0x3ee05680d588ee 0x46626684ed1325 0x1c62099c2d30989 0xc9444c41379332) (w 0x1c2c1ae89e90a82 0x6a4289414d8162 0x5343594163893a 0xec446b82110e06))))) (q (q (q (q (w 0x22a426f89b706e2 0x20c40383870402 0x15b401389ee829b 0x13c04688b90d8a) (w 0x1c1c17985e708b6 0x5d611f83010e26 0x5d43e383310561 0x26416988070e0a)) (q (w 0xb320bbc0030e22 0x13c45c41898722 0x6a61de8454831f 0x1c44169818902ed) (w 0x2640ba41778006 0x5dc3e985fd0352 0xc38882d30312 0xda20bac8070e0a))) (q (q (w 0xa7c26481df033e 0x7d40bf83910ed2 0x20bc2aa87d30b9a 0x8fc2b485670ade) (w 0xef40c1810482ef 0x20dc06d819f0772 0x155c14c829f0aee 0x155446085c70bfe)) (q (w 0x1c5a082c23f0736 0x1c3c1fb88a50412 0xdc415e82c505a6 0x1c1c08286930762) (w 0xc38883010e26 0x1e52082c8070e0a 0x35c10c85c3006a 0x27a41b082f905ea)))) (q (q (q (w 0x167c16987fc806b 0xe6c04380371046 0x27a41ab80350d26 0x1c4c38381050036) (w 0x5d400187110602 0x8fc13286b28037 0x289201ac8070e0a 0xd416d84e50772)) (q (w 0x1c4c1cd8087011e 0x201c38280030e22 0xbb40d185d6806b 0x1c3c0c483f7114a) (w 0xdc415e82c505a6 0xd5c01a86930762 0x1c44180870713d2 0x1c2c082801b0006))) (q (q (w 0x6e1b1871b029a 0x6c2a086911131 0xd625684de8037 0xd2082c9a90ff9) (w 0x1ff41ab8105045a 0x20c001871105a6 0x137c20789ba806b 0xc41b5837109aa)) (q (w 0x2ea018c083022e 0x2a5c0fa411782ee 0xa6414f819f02fe 0x13941c88880829b) (w 0xc41c7803482eb 0xb4c1324031877e 0xc411f80030e22 0xd640387050d66)))))) (q (q (q (q (q (w 0x170c29188c30895 0x1c0c4d284dd09be 0xdac23484d506c2 0x19c401a838f0736) (w 0x1acc018823f013e 0x1c2c00188070e0a 0x5fa00dc71b0036 0x7f404140318116)) (q (w 0x5de1008082806b 0x20a0bfc24f0105 0x814041418384b6 0x48e09180828347) (w 0x20a0d6c1e50105 0x49404141b583ce 0x6ee4348082824b 0x20a0e7c92f0105))) (q (q (w 0x23f404141db84ae 0x796490808283c3 0x20a0f3c2550105 0x27f404141fd93b2) (w 0x806528808283ff 0x20a101c26d0105 0x166404142059446 0x38e0f780e28423)) (q (w 0x20a10cc1ef0945 0x7bc1174107820e 0x8ae38a80828443 0x20a036c1ef00d9) (w 0x7bc0cd41998332 0x18603080828337 0x20a0f7ca2b0105 0x156c04141e983d2)))) (q (q (q (w 0x23604689248107 0xf3c144852d0645 0x14642018516845f 0x254c2aa85c68467) (w 0x9561c680d2849f 0x95e1c5830d0de5 0x144212dc4c11449 0x64212ec4ed07a2)) (q (w 0x201c3c541918a42 0x9b6086864e84cb 0x872158c9990f15 0x30c031848906c2) (w 0xae63c584df088a 0x1e3201cc0390afd 0x78c10d42bb9442 0x82c00f885b023a))) (q (q (w 0x164431a85831466 0x172c411854d0b62 0x123c24685c50b92 0xa7402b8051014e) (w 0x4e413e80b507fe 0x1e2a053c33f0382 0x269403340b58576 0xdac46180c309aa)) (q (w 0x1a7427c80e9071e 0x123c246844d084a 0x29c4ce885b0e76 0x172c3eb8635067e) (w 0x8fc4a987810b8e 0xac43bf8761007e 0x1d3c0e080030f06 0x1c2c05a84f104ca))))) (q (q (q (q (w 0x1cea01fc78b0572 0x1e0c3b080a70456 0xac43bf878b0006 0xfc3a782b90e16) (w 0x8243c4403f84ca 0x30435e878b007e 0x1a5c1258748807f 0x92c1cd855480cf)) (q (w 0x2d6017873a814f 0x1a61b0835f00d1 0x74208ec23f049d 0x74627e84f9094e) (w 0x89c02980a30c49 0x20d4474837880a7 0xef424682d90fa6 0x36401081fa83c7))) (q (q (w 0x2972010c579105e 0x277a06cc4e90a1e 0x25bc07d420b8a52 0x1c34510801a81f7) (w 0x12aa00dc719026e 0x1be42b041378666 0x89e24080748437 0x2ec20d89470ad9)) (q (w 0x70402d88ab11ca 0x9961a18686849f 0x24140b586e1025d 0xfc46f835d043a) (w 0x5fc12a81fe825f 0xdec0fe82b5012e 0x23ba0b5c8df103a 0x4ba0fec0c3008a)))) (q (q (q (w 0x237c0fe816b0592 0x5a400d412f807e 0x496092801a82d3 0x91214ec1e902d5) (w 0x7f40b5424583fa 0xe544c5851882d7 0x79600281e5099e 0x192430783e112e1)) (q (w 0x7943d1846509fa 0xa1412f8061045a 0x1bec06687bd0f5a 0x312066c8070306) (w 0xadc28a87e50546 0xdf41c084cd06ca 0x1bec0c18285019a 0x201c04b86ab0736))) (q (q (w 0x6ba066c25f00c2 0x143406288fb0082 0x9a2020c2a10546 0x14061802903de) (w 0xa606683d302d6 0x31c15181190a25 0x25c0c1828507ae 0xa1c01484a104be)) (q (w 0x1414e88070df6 0x1042668512800b 0x7fc00282f70c5e 0x25c1e8848501a6) (w 0x12840c1828502fe 0x201c37d82870052 0x133c15181e0800b 0x1442385190a2e)))))))) (q (q (q (q (q (q (q (w 0xa1414380290942 0x4bc40386fb0306 0x1601f8245007e 0xb52014c9450035) (w 0xb52020c00509ba 0x73c02080050a4e 0x10602f801a800b 0x1cf202fc1391111)) (q (w 0xc36140978196 0x29e05385fe818b 0x6a065c47b0975 0xe6c43040cd82ca) (w 0x4661fa826081a7 0x5d2097c4e912c1 0xc8412b4165870a 0x5fe22c822082d7))) (q (q (w 0x71a0abc52902ad 0x13a430f40ef81de 0x6be22982fc8307 0x820e3c0031311) (w 0x3a405f4021811e 0x7161a281c4817f 0x11e20b7c46b02dd 0x111c00d4185830a)) (q (w 0x72e0e5801a83c3 0x6a0e6c1cd0035 0x74c00d411f823e 0x796222801a83a7) (w 0x6a0f7c43b0035 0x57c00d41fd887e 0x196032801a82bf 0x6a031c0630035)))) (q (q (q (w 0x50c00d41238246 0x51e0a3801a8287 0x6a090c1210035 0x58400d4145828a) (w 0x6e0b3801a82c3 0x113a0a7c153029d 0x54c225416782a6 0x1de4104815082a7)) (q (w 0x7860f084de83ff 0x88600188070ea9 0x1ef4156833f0a11 0x20fc28142578f32) (w 0x3c00581fe84bf 0x9c073400b8026 0x264473815d0276 0x199402d82d30b22))) (q (q (w 0x123409b400f8bb6 0x31c02181fe8027 0x402b8258804f 0x46a000c587055e) (w 0x290c4d940e78046 0x30a08dc2151462 0x204c2c6413780c6 0x274212cc27d119a)) (q (w 0xd742a0869113d2 0x8fc2e3895284c3 0x9b2134c8070ea2 0x1644175823b057a) (w 0x1fe2136c0590bb6 0x197c1a1826d0b92 0x201c3a8823f041a 0x1afa134c2690fae))))) (q (q (q (q (w 0xb4c134425984b2 0x9a63cc80030f22 0xdac0cd84d10825 0xa16043823084db) (w 0x74409d81f5011e 0x108c26383390666 0x171441a841d095e 0x18d42e387d7105e)) (q (w 0x8c209dc2d30b96 0x7d427c8087073a 0x131c25f805100ae 0x12344c8842102b6) (w 0x70411e82d30276 0x1f5c41785c5106a 0x254c2e485910b8e 0x2dc3c9811b0efe))) (q (q (w 0x1e5c11e80030f22 0x1cf418184dd0a46 0x193a028c8070ea2 0x7fa02bc2c90252) (w 0x46e26a8361134a 0x231407c805d03fd 0xdb420480c10186 0x171c3eb80570236)) (q (w 0x9d4285828d052e 0x704384878f00a2 0x137418185230f2e 0x1a7c11e86e50e7a) (w 0x1463cc88070ea2 0x1d4422182590f2d 0x1e440288139100e 0x3ea028c7990006)))) (q (q (q (w 0x19407c405786ba 0x68a02ec0c30182 0x46c24840f98246 0x3ee10084df0376) (w 0x874020836103fd 0x4a601481370186 0x85410981490035 0x8540a1817a826f)) (q (w 0x4ee3b5828d03d6 0x52626f820902a5 0x68e094800307fa 0x137c181826900a1) (w 0x1e3c4e387970252 0x91c39e80fb0346 0x6ea028c1a30f1e 0x1443cc40fb824a))) (q (q (w 0x51c0fe801a80a3 0x4960f6872c8037 0x11ac0bc829105e5 0x4dc06641a391fe) (w 0x76c1868162819b 0x13a423e812f0a02 0xf4411387e6825f 0x2b619e8183015a)) (q (w 0x12542ea84b5034d 0x9c24b8074826f 0xa2407b8125045e 0x32c50140278506) (w 0x1d61a3849b097a 0x26004800d03fd 0xfb41a383a10015 0x3607b830f0b66)))))) (q (q (q (q (q (w 0x13241ac808d10cd 0x18c0ff408d8f8a 0x1443bf40418082 0x18e52382f280a3) (w 0x19fa011c0230071 0x51c3ee403980a2 0x2a028c49503fa 0x93428e812f04ba)) (q (w 0x4be0a382148197 0x11406641638512 0xfe40f7853b13ae 0x2bc2f64045828e) (w 0x289c419852e819b 0x85c0d5814e8307 0x3ca023c0470a32 0x1433a40f38512))) (q (q (w 0x12740ed414f8e6a 0x912065c2d70196 0x2a0d3c81d09fe 0x4400441ab8746) (w 0x4611f88d28013 0x26a0ddca150081 0x8942f38095031e 0x17242e6856b0c0a)) (q (w 0x17440b740958ed2 0x18c3c382d10026 0x176c31a829f037a 0x182430086030b9e) (w 0x8fc04a83e304f2 0x1564121409b867e 0x9fc13c806311fe 0xcfc04d80950782)))) (q (q (q (w 0x2560f284da80c7 0xf437c80850345 0x239c05d84b1063a 0x16442b586351122) (w 0x17242e5882f0bb6 0xcfc4a981f70b8e 0xf602d823f0382 0x8b4301863504ad)) (q (w 0xcfc1eb81f707c6 0xd3400540858f7a 0xf2c06a409b8692 0x2407840d5878e) (w 0x426084849281e3 0x67c10f807f0855 0xc406d829f0176 0xc611e808b0532))) (q (q (w 0x94203fc00902f5 0x2414640bb8012 0x5be00481e681b7 0x722003c009000d) (w 0x24182417b8012 0x4b6004812c831f 0xa2a0cfc0090421 0x2407741a38012)) (q (w 0x726004853c81df 0x2fa0edc00906e9 0x2406c40bf8012 0x96004802481b3) (w 0x4da056c0090159 0x2409d41378012 0x2600480ca8277 0x1912065c52b0345))))) (q (q (q (q (w 0xc20d1c13904fa 0x34a018c5af0afa 0x149c04a40d38496 0x18d41a7810883cf) (w 0x8dc124860d0fae 0x21fc31485ff0c06 0x42623283f7067e 0xd740f5c3250971)) (q (w 0x13d4011829883df 0x18242ff85cf0aaa 0x8e11f826707ca 0x15e2a0851b00ad) (w 0x11da0fac8070eb5 0xd742a0836d0d22 0x7f42a081ea83fb 0xe9c00541eb86ba))) (q (q (w 0x30a06ac3cb01aa 0x68c36342018082 0x7be2a081ee8347 0x105c220802d01c5) (w 0xb60a8819b0592 0x704507800f0c65 0x7ac545878a81c7 0x4cc2fe419b8d16)) (q (w 0x15342cf85d30b12 0xc1c02a804f08b6 0x22c1cc80a30132 0x156169826f067e) (w 0xbcc0278625022d 0xb4c0c483bd0b3e 0x78c19a8564809f 0xb409586f2822f)))) (q (q (q (w 0xb61d583f90bd6 0x266a095c559053d 0x9541b5417b82f6 0x1234432417182e2) (w 0x28625884af0142 0x3ca065c1d30195 0x29144e941d583aa 0x64409d41e385a6)) (q (w 0x1f0436480b10e8e 0x85e544878a8423 0x8443ae421f83d6 0x2f2108c1eb0f16) (w 0x61c23842258082 0x8920c3c33f07b6 0xe6c355812501d6 0x7ac3c5819b030e))) (q (q (w 0x8940b187ac844b 0xe6c1ee41638f7a 0x3cc35581310cce 0x1eb429580cb0a5e) (w 0x2c43a383bf0336 0x32e0e981eb0f16 0x32c00d81470375 0x2c43a3816303a6)) (q (w 0x1e2c10886c9077e 0x6e0cd875d03d6 0x11ac2a886a706f1 0x4b40c140cb8982) (w 0x87c3a381910472 0x13da079c75d0f82 0x2f41b780430056 0xe3c1cd86ab01d6))))))) (q (q (q (q (q (q (w 0xae39684d50512 0x13e427e80170195 0x52c3eb87d302a2 0x157c3d685ff0bfa) (w 0x2a40578263030e 0xcfc3da8777077e 0x14bc01586c90f7a 0x3cc10f8747024a)) (q (w 0x1d740cd81eb0f16 0x1641a081e2802f 0x201433383b70f5a 0x75426781310a2a) (w 0x14ac396852f0512 0x1e2c00b821f0e8e 0x6c3ae819b03d6 0x6e10b8746802f))) (q (q (w 0x8b440089630472 0x1d743e081eb002e 0x6e0f5801a8057 0xac12585f70d55) (w 0x5e0cd875d002e 0xae02c83411345 0x10e4c788090ff1 0x8a065c5630b3d)) (q (w 0x8e1cd833f0482 0xcb4068839301bd 0xb9c010858103f6 0x6f42a6859d011e) (w 0x2cc2ba827b04ee 0x140c14c829f0156 0x17fc2e785af0afa 0x8f419f83e30c12)))) (q (q (q (w 0x7c2fc402183ba 0x16e423a8627021e 0x18d4302899d0ee2 0x10d409585b10b22) (w 0x17142e485cb0b9a 0xcfc4a980cf0382 0x8ca00fc1dd047a 0x281c14d848b04ea)) (q (w 0x4bc3d640ab8526 0x14642458a4f0167 0x40451240cf89d2 0xa4c06787c10a7e) (w 0x17f441a87d3077e 0x1d1c3de833f1382 0x7ac3c586c90162 0x1122067c3d7002e))) (q (q (w 0x5a401981470592 0x19408f806b02c2 0x2bc52c40338396 0x28e4099885306b6) (w 0xefc3bb82d30f8a 0x1ae3e9833f0f16 0x1de40248089129d 0x134c0f681970326)) (q (w 0x72c019821302c2 0x199c03280cf01b6 0x18242e7823d0156 0x1f040a386030c6a) (w 0x1eb402287a30482 0x17f430085db00d6 0x2c43a3833f1382 0x1e2c00b819b0d92))))) (q (q (q (q (w 0xce3de83d703d6 0x18042ed806b0165 0x1ef419f89c10bfa 0x1e2c36480b10e8e) (w 0x6540b0404983d6 0x199c195806500f6 0xa6c044816b0362 0x9d406d80d9101a)) (q (w 0x9043e080330092 0x1eb40a380450f46 0x18042e785db00d6 0xcfc4e086090bfa) (w 0x1d1c1df823d0f7a 0x1e2c00b86c90162 0x1ff2019c19b03d6 0x222024c39b04b6))) (q (q (w 0x13a40e485110936 0x24c09d407b8a3a 0xb8400340b38a3a 0x2cc044818f0936) (w 0xb4c02487c10a3a 0xefc01980510f5a 0x5c36480b10e8e 0x332003c1eb0f16)) (q (w 0xf7c05481b90222 0x8f41cd83c508a2 0x21bc03f4033877e 0x127450d809307f6) (w 0xca4456808900d2 0x188428e84e90b7a 0x3641c7887880ff 0x1f0403f807b04ea)))) (q (q (q (w 0x1c0fb87bd0066 0x1b241df80b10e8e 0x5c3da8777047a 0x26c2003c1eb0f16) (w 0x5c1eb80ab11c6 0x2f2019c4e90f7a 0x852032c0e900ca 0x194333803301b2)) (q (w 0x18d403587ad028e 0x180430185cf0bb6 0x1b244e086090bfa 0x1c355878b0766) (w 0x66c10387bd067e 0x199a019c1eb0036 0x1e8c3b7806580ca 0x18d403587ad008a))) (q (q (w 0x17f430086030bb6 0xcc3e086c91382 0x5c0cd801b040e 0x1c35581eb0f16) (w 0x212019c7bd067e 0x7ac3c583b314c2 0x5c01980070d56 0x8fc53081f6808b)) (q (w 0x1ef401980450f82 0xce0f5878b002e 0x11fa022c3b302f5 0x1012035c1610262) (w 0x7e43d180910582 0x66c05b810d0242 0x1ec081806a80f7 0x4ec1bc81cd0992)))))) (q (q (q (q (q (w 0x2bc2d7860d0fa6 0x18242ff85fd0152 0x1f0411f8341131e 0x1eb41698017008a) (w 0x1b241df803300a2 0x1e2c00d80070d56 0x1c355806503d6 0x44415740518336)) (q (w 0xa640f982e90f0e 0x17f42e785af0fa6 0xaba032c23f0c12 0x179c3e9882f1042) (w 0xcdc0d485c50b8e 0xefc0ba80650452 0x1f140004065847e 0x17242f387d30b22))) (q (q (w 0x5d411481a90b8a 0x15ea000c23f077e 0xde40d981b9059e 0x17f42e787d3053e) (w 0x22041cb80010c12 0x19426184c903be 0x14436483bf02ea 0x1ddc02287c1047e)) (q (w 0x7ac3c580170f6a 0x81c01980070d56 0x23c12f40018036 0x8f40ee80cb0b76) (w 0xd52003c3bd0772 0xfcc154830b14ce 0x30c0cd40178752 0x2040b8813a8067)))) (q (q (q (w 0xcc020836103da 0x1e642da819b0036 0x17a019c19b0002 0x29d4006404585a6) (w 0x3629480f708ba 0x109436b828509f1 0x118c18488410f82 0x1bc03880730222)) (q (w 0x1dc11d826500f2 0x1ed43bb80590686 0x20bc0e0819b016e 0x17242c885c70fae) (w 0x254c2e586350aba 0x8f401980010f32 0x147c129801680a3 0x17e3f0809a802f))) (q (q (w 0xfac032c5eb14e9 0x1f0438487a300be 0x14433380f5002e 0x1d743de86ab0d92) (w 0x43cc819b004e 0x179a02fc0330036 0x23c23584e50c7a 0x86427c831b010e)) (q (w 0x17c1c782df023a 0x199c07a80170f82 0x254c2e387d700a2 0x1ddc355823d0d92) (w 0x1ef4019878b0f6a 0x1e640cd80270eba 0x1460f5801b0002 0x1b43f1819504d9))))) (q (q (q (q (w 0x49c01680bf02ce 0x1c243d1855306d6 0xeac09e80170f82 0x9c3ae805101da) (w 0xcc00087990336 0x66a00bc7bd0036 0x43cc8017001a 0x232c0ce858e801b)) (q (w 0xd2c034836a804f 0x9c3d1806507d2 0x164355823d0a52 0x343ae8033037e) (w 0x5c00087990cf2 0x6bc0648222804f 0x56c19d81350316 0x176c2c884fb05d6))) (q (q (w 0x44c08882bd0fae 0x280c0c685c70b92 0xa541e484cb09c6 0x144425a817d00ea) (w 0x82c24d81db04ea 0x1b2418d83cf068e 0x12943da877705be 0x8f400d80170a52)) (q (w 0x6fc02c878b05a6 0x1aac006875d0066 0x9c1d487c1071e 0x7ac00087990f5a) (w 0x16cc53a80fc805b 0x14633380f50a52 0x43cc819b005a 0x26ac1e4402d802e)))) (q (q (q (w 0x276c13a8137086e 0xcc1e783470416 0x5c016823d0a52 0x343ae80010f32) (w 0xb7c013400d8d56 0x1440008799001a 0x5c00087990336 0xbbc5068294801b)) (q (w 0x1eb428a82d304ea 0xcbc379831909da 0x55c29483ef075a 0x9c53d8a74804f) (w 0xcc3c58059037e 0x7ac0aa87c1047e 0x6c29480f10eba 0x1e6400680ed002e))) (q (q (w 0x199a00dc19b0002 0x14a40cd801b06a2 0xeac0008799002e 0x60008799001a) (w 0x18242e785710061 0x602006c05510fe 0x200bc89f097e 0x2c4347401b9442)) (q (w 0xcfc0538956804f 0xfc321878d005b 0x8a018c1eb0f12 0x1e9c3d782210866) (w 0xaaa019c33f0006 0x17f447f8029106a 0x12fc2738753077a 0x624314818707ca))))))))) (q (q (q (q (q (q (q (w 0x92c1cd80d310ea 0xb4c19f88070ebe 0x1c1fb840c80a3 0xb4c19f87b90f4a) (w 0x34c22c8022800f 0xa40034023867e 0x2c401187b90042 0x1e000803300a2)) (q (w 0x115c1dc83bd003d 0x8f400381c103ee 0x4001803300a2 0x246c00d80310e6e) (w 0x34a003c01b0062 0xb4c19f8957002e 0x221c25740178736 0x11b423581850c6a))) (q (q (w 0x34c43a860309ce 0x201c39a824107ca 0xe6c0c383b9077a 0x1d043a48067067e) (w 0xc400387430e8a 0x6c00080030e6e 0x23fc443821a800f 0x11b441a8635136a)) (q (w 0x180c25f84e509ce 0x34c43a87d90bfa 0xcfc125839b07ca 0x1e243b087830f1a) (w 0x7e000800303d6 0x1a0c3d7808b0059 0x20ec15340218006 0x81c3bd87a507ee)))) (q (q (q (w 0x27dc00b402383ce 0xcfc10381e70046 0x8c02d83068047 0x8e19f82d30116) (w 0x5e3af874b002d 0x363bd87b90019 0x341cd85a712ad 0x22c0118017047a)) (q (w 0x107a006c33f040e 0x221c41a86350df2 0x17f430183bd11fe 0x12fc273846d08d6) (w 0x62443a83e5030e 0x1a34125839b01a6 0x84169800d022a 0x29cc344400d867e))) (q (q (w 0x7c0038001001a 0x287c0f240078036 0xf943ce860909be 0x884125839b0482) (w 0x3619f80030f5e 0x42c000880700b9 0x4540068051047a 0x1c00d801f016e)) (q (w 0x18d405040178002 0x180c23581850bb6 0x116427383bd0c02 0x62402483e510ea) (w 0x5c1cd862901a6 0x2dc08a8051047a 0x1c00682d3067e 0x1e000801b003e))))) (q (q (q (q (w 0x24543ad8a950091 0x201c00387ab0f7e 0x400181eb003e 0xefc34740078036) (w 0x161c0e0813e801b 0x18d42f380a10df2 0x18043018a450bb6 0x45c42983e30bfa)) (q (w 0xe5c169833f0312 0x44013800d030e 0x1a6c35288070d32 0x1a7435486a30d5a) (w 0x400181eb000e 0x236c3bf40078036 0x1c0f58039001b 0x464038752800f))) (q (q (w 0x200bc42d0001 0x1e003801f9332 0x19f2010c5c10001 0x27c3614023807e) (w 0xc51087ae804f 0x2541ea8486805b 0x146c01287ed0126 0x400381eb0766)) (q (w 0xc613982ba804b 0x96012800103d6 0x28e41ad801d0a89 0x4cc2ed87c50b0a) (w 0xdc2fe86010fa6 0xcfc169885307c6 0x1b2c1df80b1003b 0x9408a80390036)))) (q (q (q (w 0x7ac00082bb005a 0xecc28d83128037 0xb6169826e804b 0x960008025000d) (w 0xaec001802d0f5d 0x6c012800103d6 0xc0c0004017802e 0x20ec0154017802e)) (q (w 0xc3d7820d0cd2 0x5c01c80250d1a 0x415d80070036 0x2284189401783d6) (w 0x400387bf0766 0x230c0a94017802e 0x6e00184df0236 0xba00bc021002d))) (q (q (w 0x57c152402183d6 0x133c49189110176 0x96144879f0a2e 0x1f5c51b84e30565) (w 0x17fc245848d091e 0x941db898f1136 0x119408483970722 0x3bc26d87810cba)) (q (w 0x1cec29381e70512 0x1d84003833f0042 0x5c00187830f0a 0x1dfc00081eb0e9e) (w 0xc013402183d6 0xbe0528020805b 0x1adc293802509b5 0xefc1db8001000e)))))) (q (q (q (q (q (w 0xefc35c802f0042 0x29400e40258042 0xb4012802f8faa 0x8446d80010042) (w 0x960f586bc8043 0x1d8401283bb00c5 0x400187830f0a 0x5c11f81eb0fb2)) (q (w 0x18c35e40258042 0x1e0c3ec802502ea 0x400187610f0a 0x7ac0108017047e) (w 0xefc0628000804b 0x28c0274033804a 0x1fa40eb40378132 0x1aec01b404982fe))) (q (q (w 0x8fc14987d90092 0x9401983bf002e 0xb400040218042 0x840178025005b) (w 0x7ac0064021804a 0x205c009400d8042 0x29cc3c440138f92 0x36006802183d6)) (q (w 0x592012c8070001 0x93c01e81f10c9a 0x943a7823f0382 0x1e143b0801700b6) (w 0x7ac00080030f06 0x75c35d8052804b 0x17742b886390c06 0x27c44985e10bbe)))) (q (q (q (w 0x9400b802d05a6 0x76439e4025801a 0x216a016c3b7014a 0xc741e1833908d6) (w 0x3c3248633070a 0x8fc0e08709013e 0x1e4c3b2802d0ea2 0x239a016c0030f22)) (q (w 0x25f42f085971322 0x3bc32f83430386 0x1cf416985270512 0xbe0018791014a) (w 0x11ac2d787d30119 0x216c2f085d7091a 0x18cc169897d01c6 0xce38481c1001e))) (q (q (w 0x57433281190839 0x17bc2cb85dd0c36 0x1f1423184a70be6 0x16c272835912ce) (w 0x17c43e240378382 0x13e40e884c10c3a 0xccc19c8037073e 0x3c3c786490066)) (q (w 0x1d4411f81c10e12 0x35c169802d005e 0xc3c887930eca 0x1c0f580250efe) (w 0x840068001002e 0x3e40386b8801b 0x39c0bc40218002 0x5340d08281037a))))) (q (q (q (q (w 0x20d414c829f0a06 0x17842eb85cf0b5e 0x16ec11f82d308de 0x16042e885b90b7e) (w 0xef41dc87d90b3e 0x45419f823f077e 0x229451d8628804b 0x9411f83f705a6)) (q (w 0xa4c00080c50092 0x8c01c83bf0042 0x8600b800d03d6 0x9608a826b0039) (w 0xdb41c7835708e1 0xfdc45282bd06e2 0x88416980290022 0xa405c879c8023))) (q (q (w 0xc06289c10bfe 0xa4340402d847e 0xbc02080dc805f 0xbe4ff80d7038a) (w 0xbc1fb88d91149 0x940c382d3071e 0x8fc06b833f005a 0x8c00380010022)) (q (w 0x7ac0068039002e 0xac32840118042 0x1a0c058867501de 0x212c33686770006) (w 0x184a010c6770a4e 0x1f642e4859f0bb6 0x8fc169833f12a6 0x8400340258e12)))) (q (q (q (w 0x7ac00680390046 0x1962010c0010022 0x3c1df820d0056 0x1c1108021100e) (w 0x7ac00680390046 0x1b0a010c0010022 0x198a015c003077e 0x1a0c0158043041a)) (q (w 0x7da015c23f0006 0xac11f8115004a 0x5c01182930092 0xe400880210002) (w 0x1e003800d03d6 0x461c7801b06d5 0x4141c789ff0401 0x7d411f86c7077e))) (q (q (w 0x1eac48a8689002e 0x8c00380010006 0x6e0f5800d0072 0x1b1c1df80110209) (w 0x245400d81a30e8a 0x8fc01180030f56 0x7ac01c801703ea 0x3400080070d12)) (q (w 0x8240004007803e 0x50c1074001800e 0xc941d781aa800f 0x4030835d103a) (w 0xfc10282d4801b 0x1840068a210002 0x407d400d8002 0x271c11a87be8023))))))) (q (q (q (q (q (q (w 0xc0c006868d06ba 0x1a2a00bc7c10052 0x13200dc00d0052 0x4600d80110052) (w 0x15a00dc0ff0f31 0x34345801f938a 0x2400b4021802e 0x1b5444540258002)) (q (w 0xcfc02d81390b36 0x16541c781b68057 0x4342058a4106de 0x11c1c1402d8382) (w 0xd411681f7076e 0x1b640cc80db005a 0x1eb40158747035a 0xb600084e906ba))) (q (q (w 0x1ef401681070099 0x443ae8017004a 0x5c00d80010042 0x22008c017003e) (w 0x200405640098002 0x4414980170012 0x1e2c00681588013 0x2401840118012)) (q (w 0x5e008800d0d1a 0xaec006819f1451 0x400b80110012 0x6e0f287fe801b) (w 0x1d1419f88bd13e9 0x2714052801b033e 0xaec00b800d05a6 0x6e00080110012)))) (q (q (q (w 0x6c0cf80a50e79 0xaec00b800d132e 0x9c00080110012 0x4400182bb001a) (w 0x6fc02240098012 0x352006c34100b2 0x1d1a008c84304e2 0x5e000821f040a)) (q (w 0x5a00dc1fd0045 0xac00a401f938e 0x1e4200ac26106ba 0x1d12010c7ab046a) (w 0x8400a873d046a 0x7c008800306ba 0x5a00ac0170052 0x5405a40218052))) (q (q (w 0x151c0b940158036 0x274000835d0d72 0x210c1c58992804b 0x13c41eb881d004a) (w 0x394004801706ba 0x5c00a801b0022 0x1cd411a80968023 0x5c1ae80110e8a)) (q (w 0x54010801f0036 0x1d3c40380168023 0x222a008c0150022 0x4e448e80b10282) (w 0x35c32d800d05a6 0x360088021003e 0x30c48e804b1115 0x19aa00ac2d30272))))) (q (q (q (q (w 0x3400a86890076 0x7c01080110012 0xe44cc80168013 0x2600883730012) (w 0xc00480b10d85 0x440528011002e 0x12c45e89a28013 0xc3a0833f0186)) (q (w 0x7c3a280170cea 0xe2006c0090022 0x441b9800d1332 0x22bc008400d802e) (w 0x260068009002b 0x5c00880b1001d 0x540a7400d8012 0x260008009001a))) (q (q (w 0x2600480010455 0x5b2006c00102ed 0x40d6400f8002 0x5600081b48023) (w 0x126200dc001039d 0x40b7401f8002 0x9600082028043 0x20a013c00103d1)) (q (w 0x400240298002 0xae0008122800b 0x69a016c00101f1 0x27435f40018002) (w 0xb407080c6805f 0x20741ae821d004e 0xac00640278012 0x1d74002868a801b)))) (q (q (q (w 0x135c0008024800b 0xd741b184e9090a 0xfec14980230d16 0x1d1c54480090832) (w 0xb437540018052 0x2007c009001e 0x15041da4001809a 0xf5c1b18027103a)) (q (w 0x1e2c345800109e2 0x2c1f383268003 0xd8c40e89f3003e 0x16d40608541079a) (w 0x1a2c3c580010f32 0x616a804d0526 0x2e0ff801f1189 0x1e008828f000d))) (q (q (w 0x8400581450425 0x1e0038011001a 0xa4c20c83fb0002 0x540d240018012) (w 0x7c0068089038e 0x3c10e89eb090a 0x9c1ae8363103a 0xf5c004868b0f16)) (q (w 0x2e00087ad0526 0x1eb400580190f31 0xb54026878b0002 0x360a382128017) (w 0x400580110f5a 0x8a005c1290003 0x19d4508800903de 0x7ac441800b8016)))))) (q (q (q (w 0x3c052800a801f 0x1cec45e801c801f 0x3c3a0874503d6 0x40f087370006) (w 0x1cf44cc802e801f 0x4005800f1332 0xfec14980068017 0x2400580010006)) (q (w 0x402680048003 0x2e008800c800b 0x2c1fd801b000d 0x10b4002c009000a) (w 0x158c2f3400b8002 0x1f445282bf0582 0x7ac3a782d30026 0x1d541fb87570e96))) (q (q (w 0x1d4c232833f0006 0x1d6c3a887350016 0x24000800503c2 0x1400183fb000e) (w 0x600289990012 0x600088070009 0x2400b80030291 0x2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h16 h28 h36 h44 h52 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h127 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742598 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1579 u63 63),Z2796,Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R Z3205 u122 122),Z4017⟩,⟨(R u21 Z1078 21),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3491,Z4125⟩⟩,⟨⟨(R u1 Z41 1),(R u21 Z1467 21),(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R u11 Z520 11),Z1647,(R u127 Z2850 127),Z3953⟩,⟨Z922,(R u101 Z1986 101),(R u127 Z3294 127),Z4037⟩,⟨(R u21 Z1140 21),(R u106 Z2356 106),Z3524,Z4144⟩⟩,⟨⟨(R u65 Z115 65),Z1514,Z2682,Z3866⟩,⟨(R (R (R (R Z614 u74 74) u75 75) u92 92) u108 108),(R u36 Z1728 36),(R u57 Z2924 57),(R Z3973 u79 79)⟩,⟨Z962,(R u36 Z2029 36),Z3317,Z4058⟩,⟨Z1200,Z2391,Z3610,(R Z4165 u60 60)⟩⟩,⟨⟨Z178,Z1540,(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨Z713,Z1811,(R (R (R Z3104 u92 92) u108 108) u122 122),Z3997⟩,⟨(R Z1036 u92 92),(R u121 (R u106 Z2100 106) 121),Z3417,Z4083⟩,⟨(R u57 Z1245 57),(R (R Z2459 u16 16) u64 64),Z3660,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u11 Z1358 11),Z2570,Z3764⟩,⟨Z470,(R u127 Z1586 127),Z2803,Z3936⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1915 37),(R Z3210 u122 122),Z4021⟩,⟨(R u21 Z1083 21),Z2299,Z3505,Z4129⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1482 85),Z2627,Z3821⟩,⟨(R u11 Z525 11),(R Z1657 u92 92),Z2875,Z3957⟩,⟨Z928,(R u101 Z1998 101),(R u127 Z3298 127),Z4043⟩,⟨(R u85 Z1157 85),(R u106 Z2367 106),Z3566,Z4149⟩⟩,⟨⟨(R Z139 u75 75),Z1518,(R Z2694 u100 100),Z3876⟩,⟨Z621,(R u106 Z1758 106),(R u57 Z2928 57),(R (R Z3978 u60 60) u79 79)⟩,⟨Z980,Z2046,Z3322,Z4063⟩,⟨Z1217,(R u127 Z2411 127),Z3616,Z1217⟩⟩,⟨⟨(R Z270 u5 5),Z1544,Z2766,Z3916⟩,⟨Z814,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u127 (R u121 Z3132 121) 127),Z4002⟩,⟨(R Z1041 u92 92),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3433,Z4087⟩,⟨(R u121 Z1271 121),(R Z2482 u108 108),Z3668,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1390 u75 75) u92 92) u123 123),(R Z2588 u122 122),Z3780⟩,⟨(R Z481 u42 42),(R Z1600 u79 79),(R Z2830 u63 63),Z3941⟩,⟨Z897,(R u101 Z1936 101),(R u127 (R Z3258 u123 123) 127),Z4027⟩,⟨(R u85 Z1106 85),Z2332,Z3510,Z4134⟩⟩,⟨⟨(R u65 Z71 65),Z1503,(R Z2642 u123 123),Z3827⟩,⟨(R u11 Z531 11),(R u37 (R u1 Z1677 1) 37),(R (R Z2885 u52 52) u64 64),(R Z3962 u79 79)⟩,⟨Z936,(R u36 Z2016 36),Z3302,(R Z4047 u60 60)⟩,⟨Z1182,(R u106 Z2373 106),Z3572,Z4154⟩⟩,⟨⟨(R u36 Z151 36),Z1529,Z2700,Z3895⟩,⟨(R Z644 u5 5),(R u36 Z1771 36),(R u121 Z2942 121),Z3983⟩,⟨Z988,Z2057,Z3327,Z4070⟩,⟨Z1223,(R u127 Z2420 127),Z3620,Z1223⟩⟩,⟨⟨Z308,Z1548,Z2776,Z3922⟩,⟨Z819,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3158,Z4007⟩,⟨(R u85 Z1062 85),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3439,Z4092⟩,⟨Z1305,(R Z2486 u108 108),Z3722,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1447,Z2594,Z3786⟩,⟨(R u11 Z516 11),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2839,Z3946⟩,⟨Z903,(R u101 Z1941 101),(R u127 (R Z3263 u123 123) 127),(R Z4031 u60 60)⟩,⟨(R u85 Z1111 85),Z2344,Z3517,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),Z1510,Z2675,Z3831⟩,⟨(R u11 Z567 11),(R u101 (R u65 Z1703 65) 101),Z2908,(R Z3966 u79 79)⟩,⟨Z945,(R u36 Z2023 36),Z3308,Z4052⟩,⟨Z1193,Z2383,Z3589,Z4158⟩⟩,⟨⟨(R u36 Z160 36),Z1536,(R u37 (R u21 Z2720 21) 37),Z3903⟩,⟨(R Z692 u16 16),Z1782,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3987⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2076 57),Z3339,Z4074⟩,⟨Z1232,Z2437,Z3653,Z1232⟩⟩,⟨⟨(R Z379 u16 16),Z1556,Z2791,Z3926⟩,⟨(R Z827 u79 79),(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),(R Z4011 u60 60)⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),Z3452,(R Z4098 u60 60)⟩,⟨(R Z1313 u58 58),(R u121 Z2516 121),Z3752,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1339 u74 74) u122 122),(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨Z460,Z1580,Z2797,Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R Z3206 u122 122),Z4018⟩,⟨(R u21 Z1079 21),(R (R Z2222 u75 75) u123 123),Z3495,Z4126⟩⟩,⟨⟨(R u1 Z43 1),Z1470,(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨(R u11 Z521 11),Z1648,Z2855,Z3954⟩,⟨Z923,(R u101 Z1987 101),(R u127 Z3295 127),Z4040⟩,⟨(R u21 Z1142 21),(R u106 Z2361 106),Z3525,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1515,Z2684,Z3868⟩,⟨(R (R (R (R Z615 u74 74) u75 75) u92 92) u108 108),(R Z1737 u42 42),(R u57 Z2925 57),(R Z3974 u79 79)⟩,⟨Z967,(R u36 Z2030 36),Z3318,Z4059⟩,⟨Z1201,(R Z2406 u63 63),Z3613,Z1201⟩⟩,⟨⟨Z181,Z1541,Z2753,Z3911⟩,⟨(R Z719 u74 74),(R Z1813 u100 100),Z3105,Z3998⟩,⟨(R Z1037 u92 92),(R u121 Z2102 121),Z3418,Z4084⟩,⟨(R u57 Z1248 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1363 u28 28) u59 59),Z2577,Z3775⟩,⟨Z471,(R u127 Z1588 127),Z2806,(R Z3937 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u127 Z3241 127),Z4024⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),Z3506,(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1488 85),Z2630,Z3823⟩,⟨(R u11 Z528 11),(R Z1658 u92 92),(R (R Z2880 u52 52) u64 64),(R Z3958 u60 60)⟩,⟨Z929,(R u101 Z1999 101),(R u127 Z3299 127),Z4044⟩,⟨(R u85 Z1168 85),(R u106 Z2368 106),Z3568,Z4150⟩⟩,⟨⟨Z141,Z1519,(R Z2696 u100 100),Z3878⟩,⟨Z622,(R Z1761 u100 100),(R u121 Z2939 121),(R Z3979 u79 79)⟩,⟨Z982,Z2051,Z3323,Z4065⟩,⟨Z1220,Z2413,Z3617,Z1220⟩⟩,⟨⟨Z285,Z1545,Z2767,Z3918⟩,⟨Z815,(R (R u36 Z1841 36) u52 52),(R u121 Z3138 121),Z4003⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3434,Z4088⟩,⟨(R u121 Z1274 121),(R Z2483 u108 108),Z3670,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1391 u75 75) u92 92) u123 123),(R Z2589 u122 122),Z3782⟩,⟨(R Z484 u42 42),Z1606,(R Z2832 u63 63),Z3943⟩,⟨Z898,(R u101 Z1937 101),(R u127 (R Z3259 u123 123) 127),Z4028⟩,⟨(R u85 Z1107 85),Z2333,Z3512,Z4135⟩⟩,⟨⟨(R Z87 u74 74),Z1504,(R Z2644 u123 123),Z3828⟩,⟨(R u11 Z532 11),(R u37 (R u1 Z1678 1) 37),Z2887,(R Z3963 u79 79)⟩,⟨Z941,(R u36 Z2017 36),Z3303,Z4048⟩,⟨Z1187,(R u106 Z2374 106),Z3577,Z4155⟩⟩,⟨⟨Z155,Z1530,(R u37 (R u21 Z2710 21) 37),(R Z3897 u79 79)⟩,⟨(R (R Z668 u69 69) u79 79),(R u36 Z1773 36),(R u121 Z2943 121),Z3984⟩,⟨Z989,(R Z2058 u100 100),Z3328,Z4071⟩,⟨Z1226,(R u127 Z2425 127),Z3632,Z1226⟩⟩,⟨⟨Z309,Z1550,Z2777,Z3923⟩,⟨Z820,(R u37 (R Z1888 u5 5) 37),Z3178,Z4008⟩,⟨(R u85 Z1064 85),Z2170,Z3446,Z4095⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2487 u108 108),Z3724,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1449 21),Z2613,Z3789⟩,⟨(R u11 Z517 11),(R (R Z1630 u16 16) u64 64),(R u127 Z2840 127),Z3947⟩,⟨Z906,Z1958,(R u127 Z3291 127),Z4032⟩,⟨(R u85 Z1112 85),Z2345,Z3519,Z4139⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1511,Z2677,Z3832⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2909,(R Z3967 u79 79)⟩,⟨Z946,(R u36 Z2024 36),Z3309,Z4055⟩,⟨Z1195,Z2386,Z3591,Z4159⟩⟩,⟨⟨(R u36 Z161 36),Z1537,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R Z694 u16 16),Z1785,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3988⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2080 57),Z3380,Z4075⟩,⟨Z1235,(R (R Z2456 u44 44) u64 64),Z3654,Z1235⟩⟩,⟨⟨Z402,Z1558,Z2792,Z3927⟩,⟨Z830,(R u101 Z1895 101),(R Z3183 u58 58),(R Z4012 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2217 u108 108) u123 123),Z3456,Z4099⟩,⟨(R (R Z1314 u28 28) u58 58),Z2537,Z3756,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z462,(R u127 Z1583 127),Z2798,Z3934⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R Z3207 u122 122),Z4019⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3500,Z4127⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1475 85),Z2624,Z3817⟩,⟨(R u11 Z522 11),(R Z1654 u92 92),Z2859,Z3955⟩,⟨Z924,(R u101 Z1995 101),(R u127 Z3296 127),Z4041⟩,⟨(R u21 Z1144 21),(R u106 Z2362 106),Z3563,Z4146⟩⟩,⟨⟨(R u65 Z118 65),Z1516,Z2688,Z3874⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u106 Z1755 106),(R u57 Z2926 57),(R Z3976 u79 79)⟩,⟨Z970,Z2031,Z3319,Z4061⟩,⟨Z1202,(R Z2408 u63 63),Z3614,Z1202⟩⟩,⟨⟨Z184,Z1542,Z2764,Z3913⟩,⟨(R Z722 u74 74),(R Z1814 u100 100),(R u57 Z3111 57),Z4000⟩,⟨(R Z1039 u92 92),(R u121 Z2106 121),Z3428,Z4085⟩,⟨(R u121 Z1265 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3663,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1378,Z2579,Z3776⟩,⟨Z473,(R u127 Z1592 127),Z2812,Z3938⟩,⟨Z883,(R u101 Z1933 101),(R u127 Z3245 127),Z4025⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),Z3508,Z4131⟩⟩,⟨⟨(R u65 Z67 65),Z1500,Z2639,Z3825⟩,⟨(R u11 Z529 11),(R u37 (R u1 Z1666 1) 37),(R (R Z2881 u52 52) u64 64),Z3959⟩,⟨Z930,(R u101 Z2000 101),(R u127 Z3300 127),Z4045⟩,⟨(R u85 Z1170 85),Z2370,Z3569,(R Z4151 u60 60)⟩⟩,⟨⟨Z149,Z1521,(R Z2697 u100 100),Z3879⟩,⟨(R Z639 u5 5),Z1765,(R u121 Z2940 121),Z3981⟩,⟨Z983,Z2052,Z3325,Z4066⟩,⟨Z1221,(R u127 Z2414 127),Z3618,Z1221⟩⟩,⟨⟨(R Z296 u69 69),Z1546,Z2768,(R Z3919 u79 79)⟩,⟨Z816,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u127 (R u121 Z3143 121) 127),Z4004⟩,⟨(R u85 Z1060 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3436,Z4089⟩,⟨(R u121 Z1277 121),(R Z2484 u108 108),Z3716,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1392 u75 75) u92 92) u123 123),(R Z2591 u122 122),Z3783⟩,⟨(R u11 Z513 11),(R (R Z1627 u16 16) u28 28),(R u127 Z2837 127),Z3944⟩,⟨Z899,(R u101 Z1938 101),(R u127 (R Z3260 u123 123) 127),Z4029⟩,⟨(R u85 Z1108 85),Z2339,Z3514,Z4136⟩⟩,⟨⟨Z88,Z1506,(R Z2646 u123 123),Z3829⟩,⟨(R u11 Z538 11),(R u101 (R u65 Z1692 65) 101),Z2906,(R Z3964 u79 79)⟩,⟨Z943,Z2019,Z3304,Z4050⟩,⟨Z1189,Z2379,Z3578,(R Z4156 u60 60)⟩⟩,⟨⟨(R u36 Z156 36),Z1532,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1774 36),(R u121 Z2944 121),Z3985⟩,⟨Z1001,(R Z2060 u100 100),Z3331,Z4072⟩,⟨Z1228,(R Z2430 u79 79),Z3635,Z1228⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1553,Z2778,Z3924⟩,⟨Z821,(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),Z4009⟩,⟨(R u85 Z1065 85),(R u11 Z2183 11),Z3447,Z4096⟩,⟨(R (R Z1311 u28 28) u58 58),Z2488,Z3735,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1456 21),(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨(R u11 Z518 11),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u127 Z2841 127),Z3951⟩,⟨Z908,(R u37 Z1960 37),(R u127 Z3292 127),Z4035⟩,⟨(R u21 Z1130 21),Z2349,Z3521,Z4141⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1512,Z2678,Z3854⟩,⟨(R (R (R Z612 u74 74) u75 75) u92 92),Z1712,Z2910,(R Z3971 u79 79)⟩,⟨Z954,Z2025,Z3310,Z4056⟩,⟨Z1197,Z2387,Z3598,(R Z4162 u60 60)⟩⟩,⟨⟨Z172,Z1538,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R Z695 u16 16),Z1808,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3991⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 (R u106 Z2093 106) 121),Z3395,(R Z4076 u60 60)⟩,⟨(R u57 Z1239 57),(R (R Z2457 u16 16) u44 44),Z3656,(R u57 Z1239 57)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z1559,Z2793,Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4013⟩,⟨Z1076,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3458,Z4100⟩,⟨(R (R Z1336 u92 92) u122 122),Z2541,Z3758,(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨Z465,Z1584,Z2802,Z3935⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R Z3209 u122 122),Z4020⟩,⟨(R u21 Z1081 21),(R u37 Z2296 37),Z3501,Z4128⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),Z2626,Z3820⟩,⟨(R u11 Z524 11),(R Z1655 u92 92),Z2862,Z3956⟩,⟨Z927,(R u101 Z1996 101),(R u127 Z3297 127),Z4042⟩,⟨(R u85 Z1156 85),(R u106 Z2366 106),Z3564,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1517,Z2691,Z3875⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R u106 Z1756 106),(R u57 Z2927 57),(R Z3977 u79 79)⟩,⟨Z971,Z2045,Z3321,(R Z4062 u60 60)⟩,⟨Z1216,Z2409,Z3615,Z1216⟩⟩,⟨⟨(R Z190 u100 100),Z1543,Z2765,(R Z3915 u60 60)⟩,⟨(R Z723 u74 74),(R u36 Z1822 36),(R u57 Z3112 57),Z4001⟩,⟨(R Z1040 u92 92),(R u106 Z2148 106),Z3432,Z4086⟩,⟨(R u121 Z1268 121),Z2477,Z3665,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1389 u92 92) u123 123),Z2583,Z3778⟩,⟨Z476,(R u127 Z1597 127),Z2813,(R Z3940 u79 79)⟩,⟨Z894,(R u101 Z1934 101),(R u127 Z3247 127),Z4026⟩,⟨(R u85 Z1104 85),Z2329,Z3509,Z4133⟩⟩,⟨⟨(R u65 Z68 65),Z1501,(R Z2641 u123 123),Z3826⟩,⟨(R u11 Z530 11),(R u37 (R u1 Z1672 1) 37),(R (R Z2884 u52 52) u64 64),(R Z3961 u79 79)⟩,⟨Z932,Z2011,Z3301,Z4046⟩,⟨Z1180,(R u106 Z2372 106),Z3570,Z4152⟩⟩,⟨⟨(R u36 Z150 36),Z1527,(R Z2698 u100 100),Z3881⟩,⟨(R Z640 u5 5),(R u36 Z1770 36),(R u121 Z2941 121),Z3982⟩,⟨Z985,Z2053,Z3326,Z4069⟩,⟨Z1222,(R u127 Z2416 127),Z3619,Z1222⟩⟩,⟨⟨Z305,Z1547,Z2770,Z3921⟩,⟨Z817,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u127 (R u121 Z3144 121) 127),Z4006⟩,⟨(R u85 Z1061 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3437,Z4090⟩,⟨Z1288,Z2485,Z3721,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1393 u75 75) u123 123),(R Z2592 u122 122),Z3784⟩,⟨(R u11 Z515 11),(R (R Z1628 u28 28) u64 64),Z2838,Z3945⟩,⟨Z901,(R u101 Z1939 101),(R u127 (R Z3262 u123 123) 127),Z4030⟩,⟨(R u85 Z1109 85),Z2343,Z3515,Z4137⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1507,Z2674,Z3830⟩,⟨Z565,(R u101 (R u65 Z1698 65) 101),Z2907,(R Z3965 u79 79)⟩,⟨Z944,(R u36 Z2022 36),Z3307,Z4051⟩,⟨Z1191,Z2382,Z3579,(R Z4157 u60 60)⟩⟩,⟨⟨(R u36 Z157 36),Z1533,(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z671,(R u36 Z1775 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3986⟩,⟨(R (R Z1011 u28 28) u52 52),Z2064,Z3337,Z4073⟩,⟨Z1230,Z2435,Z3652,Z1230⟩⟩,⟨⟨(R Z378 u16 16),Z1554,Z2790,Z3925⟩,⟨Z822,(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4010⟩,⟨(R u85 Z1066 85),(R u11 Z2188 11),Z3449,(R Z4097 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3742,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1461 21),(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R u11 Z519 11),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u127 Z2849 127),Z3952⟩,⟨Z921,(R u37 Z1972 37),(R u127 Z3293 127),Z4036⟩,⟨(R u21 Z1131 21),(R Z2351 u42 42),Z3522,Z4143⟩⟩,⟨⟨(R u1 Z104 1),Z1513,Z2680,Z3861⟩,⟨(R (R (R Z613 u74 74) u75 75) u108 108),(R u36 Z1724 36),(R u57 Z2923 57),(R Z3972 u79 79)⟩,⟨Z957,(R u36 Z2028 36),Z3316,Z4057⟩,⟨Z1199,Z2389,Z3608,Z4163⟩⟩,⟨⟨Z175,Z1539,(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨(R Z697 u16 16),Z1810,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3992⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z3412,Z4077⟩,⟨(R u57 Z1242 57),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3658,(R u57 Z1242 57)⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z1561,Z2794,Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z3200,Z4014⟩,⟨(R u21 Z1077 21),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3488,Z4124⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z2560,Z3759,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
