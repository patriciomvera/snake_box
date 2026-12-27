import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2678112 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125357748158536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 7315496973) (lf 141304224751857)) (node (lf 92919001391241) (lf 132504104607889) (lf 188022327492678) (lf 3326251)) (node (lf 84023517546408279781031942) (lf 68723570810925) (lf 1876069) (lf 3211631)) (node (lf 123708011454621) (lf 1728707) (lf 1648378493627121710) (lf 1884195))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 14027448519) (lf 3227907)) (node (lf 25840603766799) (lf 1387141674136125460) (lf 14967070931) (lf 3277117)) (node (lf 153933305790484) (lf 103915996946589) (lf 1071984270166999206) (lf 3539325)) (node (lf 29140078370853) (lf 47834058006599) (lf 9445818464106941382832) (lf 11275165736))) (node (node (node (lf 10134560903) (lf 2031851) (lf 10134560903) (lf 10134560903)) (lf 7449468943) (lf 12396576851988690042896) (lf 3277077)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 15101305037) (lf 3162443)) (node (lf 10404369013426501148690) (lf 4228309039) (lf 132506789388457) (lf 109961363914776)) (node (lf 8412490009117514285188) (lf 1646665) (lf 17181909224) (lf 123157516910646))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 8855446076609906966672) (lf 3178789)) (node (lf 1237015) (lf 16845873339) (lf 23623114844) (lf 3490139)) (node (lf 846764701413228684) (lf 106115691421857) (lf 1941613) (lf 16644276252)) (node (lf 6715398561535624495238) (lf 1044949476249731208) (lf 1711436586065690716) (lf 16107700288)))) (node (node (node (node (lf 1597573) (lf 16644636744) (lf 1597573) (lf 1597573)) (lf 483375) (lf 15906513101) (lf 141304224686273)) (node (lf 7379454313395251101828) (lf 3959857203) (lf 122060220809414) (lf 3375413)) (node (lf 118207768879239) (lf 106115557187765) (lf 1603336999258325028) (lf 3342703)) (node (lf 123708011454609) (lf 55530236715013) (lf 131407143362735) (lf 1966243))) (node (node (node (lf 13221601413) (lf 15436906596) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 14966972615) (lf 3326211)) (node (lf 113809185431687) (lf 103915996995749) (lf 1810525) (lf 3408193)) (node (lf 88520954929289) (lf 7084401006900703232156) (lf 132506789404901) (lf 3441023)) (node (lf 55528088969221) (lf 127007486189767) (lf 1007667) (lf 105565196386356))) (node (node (node (lf 11208351879) (lf 16913465468) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 123709085573265) (lf 3408153)) (node (lf 12013723795) (lf 104465887019158) (lf 16980353229) (lf 3293515)) (node (lf 119857237680274) (lf 106115691405495) (lf 136905372803241) (lf 16644243480)) (node (lf 30239724216359) (lf 1477224663142154248) (lf 17181909224) (lf 16107618358))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 1761491) (lf 3326247)) (node (lf 17044108140551) (lf 1548349) (lf 123710025212113) (lf 3375457)) (node (lf 990895282853224588) (lf 141300197728417) (lf 13429788191944845393964) (lf 15033171998)) (node (lf 26940786663461) (lf 1695949) (lf 141304224653533) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 15436791894) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 15906611405) (lf 141303956119745)) (node (lf 86321394720901) (lf 12282405043) (lf 999917328870719638) (lf 3506485)) (node (lf 819738705199775878) (lf 139100906021045) (lf 130307497435301) (lf 3449251)) (node (lf 1008911880453062800) (lf 15369576645) (lf 141303419347177) (lf 98967321215016))) (node (node (node (lf 4764803079) (lf 1884267) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 14966972559) (lf 3514795)) (node (lf 113261375774854) (lf 103366241173668) (lf 68725987057741) (lf 3547567)) (node (lf 10268885128) (lf 35738356244511) (lf 136905372803303) (lf 109960827043856)) (node (lf 99517413531813) (lf 127007083520135) (lf 1666398938913718322) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 16040583343) (lf 132506252353741) (lf 3522841)) (node (lf 29138736029715) (lf 4228358203) (lf 9298167940976811278492) (lf 3293521)) (node (lf 33537051025429) (lf 1581121) (lf 9150634525732254580904) (lf 92369446043676)) (node (lf 100617059377319) (lf 110514274869385) (lf 1007707) (lf 13087801408))) (node (node (lf 110511187370119) (lf 106114751766697) (lf 14430134419) (lf 3457321)) (node (lf 47830433718279) (lf 68723570860085) (lf 1153045214564942032) (lf 3514795)) (node (lf 1288063580369010702) (lf 9445602264933595480224) (lf 139104396091597) (lf 16912449566)) (node (lf 1333088032240467976) (lf 1794255) (lf 1153060609606910140) (lf 1884355)))) (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 1053944579064430754) (lf 7449747535) (lf 1157561459784024256)) (node (lf 95118293049477) (lf 12282388627) (lf 14967087323) (lf 3424567)) (node (lf 1253401) (lf 139101174472885) (lf 1062977070777794724) (lf 3391869)) (node (lf 1368227) (lf 13758931077) (lf 9445818464107210014928) (lf 117659019165736))) (node (node (node (lf 2617434119) (lf 16913318012) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 53331750412305) (lf 3211535)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 12839492372788972978204) (lf 3424585)) (node (lf 17044376608787) (lf 4362592311) (lf 136904835915945) (lf 138548129792016)) (node (lf 125905424130181) (lf 127008023044231) (lf 1859795) (lf 16644472884))) (node (node (lf 40134925950983) (lf 35737416622121) (lf 123709085524113) (lf 3522845)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 122610177982670) (lf 3490135)) (node (lf 51131384569877) (lf 175926223028284) (lf 1941739) (lf 13087506460)) (node (lf 127005875314855) (lf 936859236700815496) (lf 16846119099) (lf 125357211287616))) (node (node (lf 110510650499205) (lf 132503030833297) (lf 1720516) (lf 3195179)) (node (lf 47830836371463) (lf 35738221912093) (lf 1153045214430625952) (lf 3457381)) (node (lf 106113677893785) (lf 581699) (lf 8855504637150434525356) (lf 1597603)) (node (lf 97318121808009) (lf 5436448837) (lf 25636585582) (lf 2031811))))) (node (node (node (node (node (lf 1106053) (lf 15436677192) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 100344827939109294114897932) (lf 141304224751841)) (node (lf 110511187435657) (lf 8855301943827497320616) (lf 188022327492630) (lf 3178801)) (node (lf 100615582834835) (lf 68723570810909) (lf 55531981545509) (lf 3244399)) (node (lf 106113677861009) (lf 1859779) (lf 132507192058063) (lf 1884323))) (node (node (node (lf 11074084997) (lf 16107962464) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 14966989007) (lf 3252619)) (node (lf 43432789811215) (lf 1387137825643986964) (lf 16846151899) (lf 3211583)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 1044962122311188646) (lf 3359103)) (node (lf 55528357437477) (lf 47833655336967) (lf 9445818463007429755056) (lf 16107503656))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 123709085573321) (lf 3211543)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 16980386013) (lf 3195211)) (node (lf 102814874558611) (lf 4228309023) (lf 136904835899593) (lf 123155503644696)) (node (lf 8412526037914533249156) (lf 44535120453701) (lf 17181909224) (lf 125356540198966))) (node (node (lf 40133852274697) (lf 11215841098488869093392) (lf 1728595) (lf 3211559)) (node (lf 17044108140563) (lf 16845889723) (lf 193520556802128) (lf 3178845)) (node (lf 990879889489084556) (lf 106115691323553) (lf 68726792429645) (lf 138548935098396)) (node (lf 8486322024707362447522) (lf 745549) (lf 1711436586065690684) (lf 16644571200)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 14832738501) (lf 141304224555201)) (node (lf 1155085) (lf 3557187603) (lf 122060220809366) (lf 3391797)) (node (lf 118209782161559) (lf 106115557187741) (lf 13134568224772871192612) (lf 3482023)) (node (lf 864779649611399312) (lf 11953832472922519257092) (lf 1080995317913600174) (lf 2031651))) (node (node (node (lf 13221798021) (lf 16107995236) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 16040714439) (lf 3350935)) (node (lf 113811198713999) (lf 103366241173668) (lf 68725987057755) (lf 3440961)) (node (lf 87971199107208) (lf 9298023808194401632412) (lf 136904835916005) (lf 3506559)) (node (lf 55528894341157) (lf 113812943986823) (lf 811091) (lf 12080144436))) (node (node (lf 11208417415) (lf 11745419407) (lf 132505178595473) (lf 3424537)) (node (lf 14161207443) (lf 100617260679318) (lf 14832738461) (lf 3342667)) (node (lf 119859250954395) (lf 106115691372719) (lf 132506789159081) (lf 138548666662936)) (node (lf 30239321546759) (lf 1477224663142137864) (lf 2056315) (lf 16644489270))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 1794259) (lf 3375401)) (node (lf 30238650343447) (lf 35738222026805) (lf 141302345490593) (lf 3408225)) (node (lf 34636696870935) (lf 869299194305052832) (lf 139104396091621) (lf 1884190)) (node (lf 26940786663433) (lf 1679555) (lf 141304224522429) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 15906480269) (lf 141303419248833)) (node (lf 95117487743109) (lf 12550840499) (lf 1794139) (lf 3522869)) (node (lf 963853893275631750) (lf 139100906021021) (lf 1062977070778040516) (lf 3187075)) (node (lf 303139) (lf 13490495621) (lf 141303419347153) (lf 100066832859176))) (node (node (node (lf 1543626759) (lf 1925350) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 16040714383) (lf 3547567)) (node (lf 44533509398537) (lf 12617949348) (lf 53332555702301) (lf 3342661)) (node (lf 87971199107208) (lf 4362592315) (lf 132506789404873) (lf 15436218384)) (node (lf 95119098552453) (lf 127008023109831) (lf 2056419) (lf 15436513332))) (node (node (lf 1122313) (lf 16040452239) (lf 123709085556881) (lf 3244315)) (node (lf 29139004465171) (lf 4094124059) (lf 123710025195735) (lf 3359063)) (node (lf 51129237069845) (lf 35738356260913) (lf 893035) (lf 98966515908636)) (node (lf 96218610196615) (lf 114912455614601) (lf 1007675) (lf 109964048269376))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 14698569875) (lf 3506473)) (node (lf 47832447000599) (lf 35738221977645) (lf 1013431976714698912) (lf 3539297)) (node (lf 1288063580368977934) (lf 1153027620231053472) (lf 139104396091565) (lf 12080930868)) (node (lf 1333091880732508168) (lf 1794243) (lf 1153060609606779068) (lf 1966147)))) (node (node (node (node (lf 1409392645) (lf 125359358771296) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 5436465167) (lf 3162371)) (node (lf 918820095555379332) (lf 1482805) (lf 14832853203) (lf 3506487)) (node (lf 13745439023113) (lf 106115557073053) (lf 128108608413863) (lf 3416479)) (node (lf 1466531) (lf 15369543813) (lf 9445818464107210014896) (lf 123156577386536))) (node (node (node (lf 4764917767) (lf 1966187) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 53331750395977) (lf 3293455)) (node (lf 7674566190327676371080) (lf 1396149973036711974) (lf 15101305051) (lf 3457353)) (node (lf 32437673631771) (lf 4362592303) (lf 128108608430249) (lf 10200793112)) (node (lf 125906229502117) (lf 7896134315035445444742) (lf 1859763) (lf 138550545711156))) (node (node (lf 22541666164741) (lf 35737416622097) (lf 132505178546321) (lf 3359007)) (node (lf 29139004465157) (lf 12819341499) (lf 1843297) (lf 3539287)) (node (lf 10478164998020038606868) (lf 1441187619047702576) (lf 1958123) (lf 109961632350236)) (node (lf 100617059360903) (lf 8560226109437932765320) (lf 1135045110511911098) (lf 15436611648))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 14765670596) (lf 3244331)) (node (lf 47832447049751) (lf 68723839311917) (lf 1859683) (lf 3539301)) (node (lf 123705863938201) (lf 680003) (lf 9298240007368015970476) (lf 13423108168)) (node (lf 128104447385737) (lf 6241787981) (lf 25636585534) (lf 16912449603))))) (node (node (node (node (node (lf 1204357) (lf 13422649416) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 14027432133) (lf 141304224751809)) (node (lf 110512261177481) (lf 1466419) (lf 1540278906820018198) (lf 3211569)) (node (lf 118207768879251) (lf 68723570745373) (lf 1603340847750594628) (lf 3285391)) (node (lf 123705863905425) (lf 1613893) (lf 132507192058031) (lf 1925283))) (node (node (node (lf 13221568645) (lf 16644833376) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 16040730831) (lf 3260675)) (node (lf 9961593105863934074886) (lf 11363464594523139899412) (lf 14967070875) (lf 3350935)) (node (lf 153933305790472) (lf 139100905971869) (lf 1071984270166769830) (lf 3383707)) (node (lf 29139809902597) (lf 12027628456416746422278) (lf 1007715) (lf 16644374568))) (node (node (node (lf 13355786375) (lf 2031856) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 132505178595529) (lf 3277079)) (node (lf 1543675923) (lf 105015642742935) (lf 15101304989) (lf 3244363)) (node (lf 120407060603027) (lf 4228243487) (lf 128108474212521) (lf 15436283928)) (node (lf 8412526040113556504708) (lf 44535120453641) (lf 2097401) (lf 15436529718))) (node (node (lf 40134926016521) (lf 11215908654132681342992) (lf 6107619411) (lf 3227943)) (node (lf 30238247673875) (lf 16845856923) (lf 23623114832) (lf 3277149)) (node (lf 990895282853224602) (lf 106115557105825) (lf 68726792429613) (lf 12885426206)) (node (lf 8486285992611741450374) (lf 745551) (lf 1711436586065559612) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 15906480325) (lf 141303956250849)) (node (lf 42333143965709) (lf 3959873587) (lf 118211594469526) (lf 3424565)) (node (lf 118209782145171) (lf 139101174472891) (lf 1603340847750348836) (lf 3391859)) (node (lf 1008894837687255184) (lf 13758963909) (lf 1076488969238724782) (lf 2031779))) (node (node (node (lf 1543577607) (lf 16644866148) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 13893165199) (lf 3416479)) (node (lf 113259362508934) (lf 12617949362) (lf 53332555816989) (lf 3506497)) (node (lf 87971199107208) (lf 1564735) (lf 128108608659657) (lf 3539327)) (node (lf 55528894275589) (lf 127008023060679) (lf 811059) (lf 109963242962996))) (node (node (lf 13355901063) (lf 16040452263) (lf 123709085556937) (lf 3473689)) (node (lf 945853788618670227) (lf 104465886920854) (lf 16980353181) (lf 3391821)) (node (lf 119859250946194) (lf 105565935583406) (lf 136904835670185) (lf 10469228572)) (node (lf 10846892702916925472774) (lf 114912455614661) (lf 1024123) (lf 138550679928886))) (node (node (lf 110510650499207) (lf 132504104607919) (lf 1728659) (lf 3408169)) (node (lf 47830836387863) (lf 35738222026781) (lf 141302345474257) (lf 3440993)) (node (lf 34636696838159) (lf 1153027620231151792) (lf 132507057823949) (lf 1966110)) (node (lf 1333091880732508196) (lf 1794253) (lf 139104127525053) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 16107880534) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 1695823) (lf 1157563659344150720)) (node (lf 95118293082253) (lf 12148170899) (lf 8255135771) (lf 3359031)) (node (lf 963870386017198226) (lf 106115557138605) (lf 1062977070778040484) (lf 3219847)) (node (lf 319523) (lf 125907571875973) (lf 141303419347121) (lf 11274838056))) (node (node (node (lf 2617368583) (lf 1966310) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 1712209) (lf 3383707)) (node (lf 10035389073414974177288) (lf 1499191) (lf 68725987057693) (lf 3227975)) (node (lf 10738671752) (lf 35738356211759) (lf 132506789404841) (lf 16107307024)) (node (lf 99517145063557) (lf 118211393151111) (lf 2056403) (lf 12080472116))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 132505178579089) (lf 3277083)) (node (lf 15944596496389) (lf 4228341787) (lf 123710025162959) (lf 3408215)) (node (lf 51131384569883) (lf 1441187619047702576) (lf 909419) (lf 100066027552796)) (node (lf 127005338443943) (lf 128106595131529) (lf 16980599003) (lf 117660629778496))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 14765670596) (lf 3522857)) (node (lf 47830836371475) (lf 35738221977629) (lf 1153045214564941984) (lf 3375461)) (node (lf 10551816850382935736334) (lf 1153027620096835744) (lf 139104127590605) (lf 12215148598)) (node (lf 1333091880732491784) (lf 1925339) (lf 1139548160517701820) (lf 1966275)))) (node (node (node (node (lf 2483200005) (lf 15436873824) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 7449731143) (lf 3187075)) (node (lf 918828892453707908) (lf 33538661720085) (lf 16846135515) (lf 3522871)) (node (lf 1261021641035644936) (lf 139101174472877) (lf 131407143297191) (lf 3441021)) (node (lf 1859747) (lf 8412634141899923931268) (lf 8892402629997261095088) (lf 125355600674856))) (node (node (node (lf 4765048839) (lf 1966315) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 44535388905489) (lf 3522833)) (node (lf 7674638247921714299016) (lf 1396149973036711958) (lf 16980353243) (lf 3490121)) (node (lf 50029859676187) (lf 4362592287) (lf 136905372803301) (lf 100065759117336)) (node (lf 125906229436549) (lf 8486430125394151096454) (lf 1728691) (lf 109963377180726))) (node (node (lf 40133852209157) (lf 35737416605737) (lf 132506252353681) (lf 3490079)) (node (lf 10182728842672787832836) (lf 12685107379) (lf 193520556802128) (lf 3359067)) (node (lf 10478164998020038557708) (lf 175926223028272) (lf 1925347) (lf 15436316700)) (node (lf 127005875364007) (lf 1044945627757707400) (lf 2072701) (lf 12885778496))) (node (node (lf 110511187370117) (lf 132504104607913) (lf 1802436) (lf 3260715)) (node (lf 47832446984199) (lf 68723839311901) (lf 15504023779) (lf 3178861)) (node (lf 106113677893777) (lf 1614019) (lf 9298226494919463764140) (lf 14362001443)) (node (lf 792726454291169416) (lf 7315529805) (lf 25636487230) (lf 16913031292))))) (node (node (node (node (node (lf 1335429) (lf 16107765832) (lf 1335429) (lf 1335429)) (lf 1044931881915941000) (lf 14832771277) (lf 141304224686305)) (node (lf 110512261243017) (lf 3691421747) (lf 188022327394326) (lf 3326257)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 1603340847750594596) (lf 3309935)) (node (lf 123708011454617) (lf 55530505183301) (lf 132507191861423) (lf 1966115))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 14027448463) (lf 3293443)) (node (lf 96216999387271) (lf 1387141674136010772) (lf 16846119067) (lf 3375425)) (node (lf 153933305774088) (lf 139100905906333) (lf 1071983720075411622) (lf 3408255)) (node (lf 55528894308389) (lf 118211393167559) (lf 1007699) (lf 138549740404776))) (node (node (node (lf 10134610055) (lf 16913399932) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 132506252353743) (lf 3375385)) (node (lf 10403111059) (lf 104465887019174) (lf 139103322218653) (lf 3260747)) (node (lf 120409073885339) (lf 96111964126363120197550110) (lf 136905372803273) (lf 16107372568)) (node (lf 1368103) (lf 1477220814650114056) (lf 2040040) (lf 12214689846))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 5839151123) (lf 3309863)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 193520556802128) (lf 3318163)) (node (lf 990895282651873420) (lf 141300197728433) (lf 13429720636300764741676) (lf 14362001438)) (node (lf 1384489) (lf 12175328519692063703106) (lf 1711436585126035516) (lf 13422362691)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 13758931085) (lf 141303956250817)) (node (lf 9887797121271134789636) (lf 3691405331) (lf 122060220711062) (lf 3473717)) (node (lf 118209782145159) (lf 103916399665309) (lf 128108474179749) (lf 3252619)) (node (lf 1008911880453062808) (lf 125907840344261) (lf 141303419363565) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 16040845519) (lf 3449251)) (node (lf 927837190414786694) (lf 12148162724) (lf 68725718605853) (lf 3522881)) (node (lf 10738671766) (lf 35738356244535) (lf 128108608659625) (lf 98965710602256)) (node (lf 88255274378863047984037892) (lf 118210990497927) (lf 679987) (lf 123157382692916))) (node (node (lf 13356032135) (lf 12819226767) (lf 132505178579145) (lf 3490073)) (node (lf 15944596496403) (lf 855784546461073558) (lf 139103053652125) (lf 3178833)) (node (lf 1286173) (lf 105015844192430) (lf 8855486620552901755048) (lf 10940022812)) (node (lf 10846928735012479320070) (lf 128106595147973) (lf 8389615707) (lf 12885450816))) (node (node (lf 92919001325703) (lf 132503030849681) (lf 14698602707) (lf 3424553)) (node (lf 30238247673863) (lf 68723839311931) (lf 141302345474209) (lf 3490145)) (node (lf 1288063580369010710) (lf 1153027620231151776) (lf 132507057823917) (lf 2031646)) (node (lf 10920688686960707141640) (lf 1695939) (lf 1153060609606910172) (lf 1884227)))) (node (node (node (node (lf 1089541) (lf 16644751446) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 5436465223) (lf 1157563658807279808)) (node (lf 112710479126669) (lf 12550856883) (lf 12765696388745191374874) (lf 3408183)) (node (lf 963870385950048390) (lf 106115557138589) (lf 1044961022799544484) (lf 3375485)) (node (lf 1351843) (lf 15369609413) (lf 141303419314385) (lf 109962437656616))) (node (node (node (lf 4764852231) (lf 2031846) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488437388) (lf 53331750412361) (lf 3244301)) (node (lf 114909770817673) (lf 30239992635415) (lf 68725718491165) (lf 3342663)) (node (lf 1269787) (lf 35738356211743) (lf 136904835915977) (lf 16644177936)) (node (lf 125906229469349) (lf 127007486173319) (lf 2056371) (lf 16107601972))) (node (node (lf 40133852209159) (lf 1450033) (lf 132506252353737) (lf 3490077)) (node (lf 29139004497941) (lf 8254873627) (lf 123160269373646) (lf 3424599)) (node (lf 33537050976269) (lf 1441187619047702576) (lf 1007723) (lf 105563585773596)) (node (lf 100616656707719) (lf 1044949476249747652) (lf 16980598971) (lf 123158187999296))) (node (node (lf 92918464454789) (lf 132504104607917) (lf 1802450) (lf 3162411)) (node (lf 47832446984211) (lf 68723839311925) (lf 1153045214564843680) (lf 3391845)) (node (lf 88521223381137) (lf 565315) (lf 139104127590573) (lf 12886237248)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 1153060608667254972) (lf 2031683)))) (node (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 5302181903) (lf 3195139)) (node (lf 17043571204103) (lf 1387141674136125476) (lf 14832853147) (lf 3391803)) (node (lf 1261021641035644936) (lf 139101174472861) (lf 1071984270166999238) (lf 3506557)) (node (lf 1351717) (lf 1630279) (lf 9445818464107209818288) (lf 15436415016))) (node (node (node (lf 9597689991) (lf 2031723) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 53331750363153) (lf 3178773)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 14832853149) (lf 3539273)) (node (lf 10404369013426366930962) (lf 4228341815) (lf 132506789388489) (lf 105563317338136)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 137454121795762) (lf 117659958689846))) (node (node (lf 40134925950981) (lf 35737416605713) (lf 8855446076609906966728) (lf 3522847)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 193520556802128) (lf 3391835)) (node (lf 121508719763613) (lf 175926223011888) (lf 2056427) (lf 16107405340)) (node (lf 127005875298439) (lf 1044949476249747592) (lf 68726792364093) (lf 15772155968))) (node (node (lf 110512261111941) (lf 132503030800529) (lf 1761367) (lf 3309867)) (node (lf 84022336846697872777953286) (lf 33538661785629) (lf 8634112179769926238370) (lf 3342701)) (node (lf 123705863938193) (lf 1630403) (lf 1957999) (lf 15033720928)) (node (lf 1044931881915957412) (lf 6241755205) (lf 210014909087806) (lf 117661166649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d82425c33706b1 0xbd42fa884d899a 0x1c44376484f85d2 0x1384429c64b10a3) (w 0x215e14882c890ab 0xd0c42cc5cd0bf5 0x21762d385fa90b7 0x121a37bc71b0ded)) (q (w 0x49432386350da6 0x218639286d290bf 0x191c431c7250d29 0x219e38d871890cb) (w 0x21ae2f088698dd6 0x158c258886d89c2 0xd040e482ba90df 0x198433d81af0416))) (q (q (w 0x186c310861d0c46 0x16ec29041af8002 0x27405480bc8cc3 0x11ac23b40a987ee) (w 0x5a416f814c90e3 0x2184323416382c6 0x16a415e48738906 0x1ca434d88758bf6)) (q (w 0x1b5c36c862f0c62 0x21de2d784828c5f 0x17bc43cc5b508ed 0x3ec14382bc90f7) (w 0x21fe392872290fb 0x17342f285fb0e2e 0x220e1c984789103 0xbd4442c0d70541)))) (q (q (q (w 0x180c3eb48878b5e 0x18443f248898c0a 0x1aa2444c889104e 0x1c54361488b8e36) (w 0x223639286e88d87 0x2246272888f8e46 0x1f8c449c5370b8d 0x1a3244ac7db0fa6)) (q (w 0xebc028468d8e22 0x22664318688912f 0x1bba446c88d0da5 0x226e35686ef8de2) (w 0x227e1ad889d89ca 0x138a450c88b0d15 0x502451c72b0dde 0x12320a0c49505ae))) (q (q (w 0x169c2fc42d7875a 0x22961c68474892b 0x1a9a453c3390bf5 0x190c07f48a98e4a) (w 0x190e43186a681ff 0x862455c5470b91 0x115c27c48ad84e2 0x22c62a685c6915f)) (q (w 0x195a459c56b0bed 0x1b9c36446318c62 0x195e10583e70cfe 0x17ca45ac2950559) (w 0xba42f948b78632 0x82c31586809173 0x22ee23484768d03 0x17ca45ec5ad0a11))))) (q (q (q (q (w 0x175c10c48bf864a 0x230e26684769183 0xf7a462c2910559 0x862463c3dd080a) (w 0x1c6c34548c9844a 0x1e343fc80149197 0x133c2b885f68ff3 0xe34265847c919b)) (q (w 0x234619282ac919f 0x1c8a469c1d10599 0x23561ae88a99152 0x235e0cb81990405) (w 0x17ea46cc5610bed 0x19fc10548db8ba2 0x9c40d882068cff 0x237e42e848291bb))) (q (q (w 0x1b4e31a86d30e46 0x86402582670409 0x235c0648293022e 0x12d40ae48dd91ba) (w 0x66c165877482bb 0x9f410248e18332 0x1a3438e48e38a96 0xc0c2f282a10d1b)) (q (w 0x179238ec0d7096a 0x239e15388e58d1a 0x4ca474c4b50bc9 0x11a424548eb8106) (w 0x84c25185da91db 0xce415d4215842a 0x23c6353835891df 0xd64445c88b0e31)))) (q (q (q (w 0x19bc38886aa91e7 0x23de1c8851691eb 0xc0c25a88e5053d 0x11a424e847691cb) (w 0xf9c361870091f3 0x23ee19d86c38b02 0x1ca436bc7110dad 0x23fe19e835c91fb)) (q (w 0x1bb435cc7110d71 0x1394481c3c91203 0x1ca43888698920b 0x241e2fd82bb0d33) (w 0x433d870f0c41 0x145c117857a9213 0xc8c10c490b8a26 0x243e388866e921b))) (q (q (w 0xab4486c3111219 0x21ae43584dc9223 0x139c434c8690bc9 0x242e1cd890a9227) (w 0xaba48ac5a50a0d 0x15d428949178522 0xaee14382ba9233 0x246e18983270431)) (q (w 0x17ea48ec1a70a11 0xcf4272891f911e 0x18a631586289243 0x216a315c2950199) (w 0x1bc436c48a39146 0x7b2491c69b0db3 0xa5c10c41ed834e 0x249e2e685e4924b)))))) (q (q (q (q (q (w 0x24a62e68343120d 0x1792495c34906dd 0x22841ac48f391e6 0x1382497c2a1125b) (w 0x8a42cc486990d2 0x248c24349318b42 0x1664498857c9247 0xd7c44585e29263)) (q (w 0x3b442f493385ee 0x1af637886bc926b 0x492328c6330ca1 0x1884000493781c2) (w 0x90c1b646218c46 0x215409346238492 0x1684204857c90ab 0x18409249398b36))) (q (q (w 0x24f603383c69277 0x48249fc6810e11 0x10d42ce494181c2 0x77449282c89287) (w 0xa4415549258332 0x19be428866e928b 0x1a7233ac6330ce9 0x75410c469d8c66)) (q (w 0x18ce319869290a3 0x139a349c9090415 0x19ec10549099202 0x1b1636283e68cf7) (w 0x8624a3c3090431 0x1e8a187c321061e 0x1c6c324432180ce 0x8ac15649498d16)))) (q (q (q (w 0x1aee38586ba9297 0x23bc4a6c5a9114d 0x1ba431a86950e46 0x2440b4463589ca) (w 0x23be355835c8e47 0xb024a7c5770a29 0x16a42fd495181d6 0x2556432812492a7)) (q (w 0x186e30e861b0001 0xd7a30ec34312a1 0x1c2c33849518d52 0x121a4abc64d0ce3) (w 0x3bc092495981c2 0x192e388864a92b7 0x24fa388c29705cd 0x17ec11f85810666))) (q (q (w 0x2524151493f8bf2 0x174093495d824e 0x5660ac84e092bf 0x171a4b0c4a908ed) (w 0xa4448849638a36 0x145a488c19903c2 0xd0c44049658736 0x25a6033812492cf)) (q (w 0x25ae2e6833911e5 0x7c24b6c0d9024d 0x16a42f2496f834e 0x1a2c38c82a112e3) (w 0x2234272462d8c5a 0xe6c23e468b890e 0x25ce03387508e33 0xa7a4bac46d1185))))) (q (q (q (q (w 0xc0c434492d925a 0x25e621d84dc92ef 0x4d2057c24b015d 0xc544a3424b810e) (w 0x25ee115832a928f 0x11f24bec8990541 0x11a423c497f870a 0x260e17e835e9303)) (q (w 0x1a5634a87250de9 0x141a37ac33d0bf5 0x261e15189858b5a 0x2626008800d0225) (w 0xdcc1b7826b128d 0x4ec09e86569317 0x184630885c4931b 0x263e298860d0b85))) (q (q (w 0x2646106820f0699 0x264e00280030225 0xab414a82910229 0x26240e181c10456) (w 0xb6c19541159326 0x265626a84889313 0x265e23784d30911 0x266608684710919)) (q (w 0x1fe24cdc4690919 0xc6c10c499d821a 0x150c2e3430b8616 0x13402782ca933f) (w 0x2686215858a809f 0x7924d1c4fd0a41 0xb2c164804f0492 0xaba4d2c10b091a)))) (q (q (q (w 0xc2a4d3c1350046 0x26a61b983750696 0x9b410c830b1255 0x2382495c9a904ee) (w 0x13da470c9a50216 0x4d24d2c44709aa 0x2844c649a980fa 0x27c0508692931b)) (q (w 0x5bc0b9813b0272 0x1a4e1cf8526813f 0x146e246851b0595 0x1c2c37c49ab8216) (w 0x1c2e01284788df3 0x9423e49ad826a 0x26c629585c6935f 0x25ea4d9c5310b91))) (q (q (w 0x25ee15782ad05b6 0x8624dac5b70559 0xdd41a4834b04ee 0x77416349b786de) (w 0x26ee1a482189373 0x17c24dec4c30bed 0x91446449bf8ad6 0x270602285229193)) (q (w 0xab415982931191 0x104c04e49c386ea 0x18a63148000938b 0x251a4e3c0650795) (w 0x77c16549c984da 0xdcc1a589469397 0xb6c1a649cd86ea 0x274619e8880939f))))))) (q (q (q (q (q (q (w 0xaba4e9c2130655 0x93416349d5837a 0x215c12482ca93af 0x22a42fe42498522) (w 0x215c12489ce93b3 0x252e4a582ae939f 0x276e0028003022d 0x4d24eec2610e69)) (q (w 0x1ac435749df89de 0xd6e396835b0d5f 0x173437a88fd0905 0xa444e782ac93c3) (w 0x11e41c881c0939f 0x14cc1ef49e3855e 0x12c16349e588ae 0x65c0cd82ae93cf))) (q (q (w 0x27ae261847693d3 0x27b618e830d0431 0x1bd24f7c4fd0a3d 0xd6e19e85cd06b6) (w 0x279232fc6b10cbd 0x173437a49e58762 0x20e417e875c93e3 0x27c419e88d493e7)) (q (w 0x27344e489b691ab 0x16dc2ac85f09393 0xc641b782ad1386 0xa4414a81169387) (w 0x9c11681c0939b 0x12602480ae804f 0x78a013c197004d 0x157c2ed40af8332)))) (q (q (q (w 0x16362ad858c83c7 0xef21dfc37f077d 0xe0c27f43bd86fe 0xeee1bf83ba89ff) (w 0x7821cec37d0739 0x6640f241e18332 0x162e2ad858a83cb 0x15ea2bcc5590af1)) (q (w 0x15642be457b8ab2 0x7060cb81c08ab3 0x70a0dfc197037d 0x65c0e241c3832e) (w 0x15f60cb88c8838b 0x22aa2edc55b1341 0x154c2b448c98c1a 0x159e2a985668ad3))) (q (q (w 0x7320e7c195039d 0xde41d241cd832a 0xe2e1bb838a874b 0x25da2c0c5550b01) (w 0xad44704977896a 0x2a600780a891c3 0x20c9c193035d 0x187c00041af8c4e)) (q (w 0x631280008c3f 0x82a312c6770415 0x19f410546278cf2 0xb6634f82d88417) (w 0xf9a33bc6c107cd 0x1b241f346798d8e 0xf9e36583e68cfb 0x125a201c6cd0805))))) (q (q (q (q (w 0x1b7c24b469f8dba 0x125e37084968d83 0x196a2d8c70d0b61 0x1c9434f465b8e4a) (w 0xb6638d82d88d3f 0x1b02201c71b0805 0x1c6c2d846c18e36 0x193e378864e8b63)) (q (w 0x125a32ec6f10cb9 0x1ac432c44978de2 0x18f6358863c8cb3 0x19da312c7130c49) (w 0x1c5430f46778e26 0x189e38a86268c3f 0x1ad2332c70f0cc9 0x1c1400046b18e1e))) (q (q (w 0x82e382820a8003 0x18ea33cc7050cf1 0x1b9c368463b8dce 0x6be37381ae8d6b) (w 0x19a233ec6e70cf9 0x1a9434346698d4a 0xfbe1f780148d0f 0x521c0c3810029)) (q (w 0xdfc00a437d86fa 0xe0e1c1801486ff 0x521f5c3eb0029 0x1fa400a43f387e6) (w 0x1b1e3e880148d4b 0x52364c7fd0029 0x1fc400a46cb8fea 0x1b463f680148d9b)))) (q (q (q (w 0xfda00ac7590029 0x1de41fb40138026 0x2600483f68dbb 0x1b72007c00f07ed) (w 0x67427f43f78f0a 0xe0e0ce838289ff 0x1b1a352c77b0d49 0x1e3c36446c78eee)) (q (w 0x1b2e3c486ca8d93 0x1b42366c7830d99 0x1d3c00a46d18efe 0x1b7649282cc802b) (w 0x2372054c0030151 0x69c4c346df8522 0x21f432183548dc3 0x69c2864643866e))) (q (q (w 0x69c45e829e8dcf 0x1c1603889e48de3 0x11f423683930701 0x1d8a386c4c308ee) (w 0xf82387c2f505ee 0x1c4e22b853f0722 0xabc4a580230381 0x232c37b86f08e2b)) (q (w 0x3c00987f88de3 0xdf238dc8410012 0x1fe2392c1070206 0xa7a3acc1070206) (w 0x3ec15e4777930a 0x7642914779866e 0x1cb434e82bc8f0b 0xa1c1a1885b0fa3)))))) (q (q (q (q (q (w 0x8cc2f947e981f6 0x10342da87ed8af2 0x130c43d847708fa 0x6dc14a82ae8fe3) (w 0x119c1d186208feb 0x100a3fec483090e 0x12dc1c3808d087a 0x6d4157408d8ac6)) (q (w 0x17ba21ec2910807 0x11b41be47ed8fda 0x249623e847711bb 0x28c0b7898d02e5) (w 0xbd4321498582e6 0xa1c4be887c8c87 0x261e075876e92fb 0x9d44dd498d857a))) (q (q (w 0x26861ba836f04d6 0x11ea4ddc34b06e5 0xa1415e49e5870a 0x27de070848c93eb) (w 0x5a24fcc2e906bd 0xf2a4fdc2b3004e 0x8bc2bc49099212 0x17cc11488c093fb)) (q (w 0x26d42f942298bee 0x27fe14982ac9183 0x280613a826b0431 0x17e2501c0e50c41) (w 0x3540934a058ba2 0x49415c81f2940f 0x1912504c6750ca2 0x18a2080c1010002)))) (q (q (q (w 0x1382322c05b00aa 0x39415e4a0b911e 0x7243408629051a 0x7cc0d481a30396) (w 0xa3c15e4a0d83ea 0x1914506428f81ca 0x140c2d84645851e 0x4940fa81f3056e)) (q (w 0x140e0cf82b0856f 0x1a822d8c5d70be5 0x7d2105c3070416 0x1902183c90f0a06) (w 0x37c07786418002 0x4940fa828f003a 0x194434e8a09024e 0x12b4270401d8cea))) (q (q (w 0xce41a187648d43 0x2836015839c9413 0xf9a507c3430bf9 0x38443a46458c8a) (w 0xd0c3b74a11891a 0x2856205871a9427 0x492452c4c91149 0x1dba4c3c651130e)) (q (w 0x28661ae8a17867a 0x1b1a50dc0cf035d 0x1b1e004800f0026 0x287604880790185) (w 0x287e02a80e90249 0xaf2501c0ef1405 0xc644624a2181d6 0x17ec43f86469447))))) (q (q (q (q (w 0x1cb432f816e944b 0x1a7443f8874944f 0xe7243ac6f30dd2 0x5a423d840f0052) (w 0x28a62ab85e0881f 0x2672515c4a91175 0xe40f8499d821e 0x19d43288055024a)) (q (w 0x19dc37e8568945b 0x28be2a9822107fa 0x99613286250d05 0x1a0e22086770d9d) (w 0x1aca2b4c2210ad1 0xddc00f838b0c52 0x1a1e34383e686ef 0x28a2518c1a903e1))) (q (q (w 0x190406f4a298aa6 0x19060cf82b281bf 0x1acc09380670715 0x142206fc62901be) (w 0xff42b4401f803e 0x1ace21b86c48717 0xf8e1f283e30881 0x188437280cf0971)) (q (w 0x1bfa1f2c6c50cf2 0x15a62a985690d02 0x28ce2ab85550bf1 0x28d619985d30bf5) (w 0xe1451bc46908f5 0xd6416981709473 0x287c310867b0662 0x15842f74a1f8202)))) (q (q (q (w 0x139420c85f89477 0x159410f85e2947b 0x29061998358947f 0x49a521c02b06f9) (w 0xcc41ac4a4580ce 0x245451f433185de 0x15cc0e049158aca 0x140e2818a2c947f)) (q (w 0x7d24adc05512b5 0x7d2516c1a900b6 0x7d2523c12712ae 0xcb42fd46418c82) (w 0x290e0cb8a429493 0x1b1a320c6750c81 0x1c0c2c046c78fbe 0x11e420584d08fbf))) (q (q (w 0x2936009837e9497 0x492384c7090b01 0x29462708a4f90a6 0x19fa520c2ef1481) (w 0x1482529c25904ba 0xdb252ac58503ba 0x24041e54a578696 0x1abc520490189ca)) (q (w 0x1a9c43f85fa94b3 0x2976515881694b7 0x7ca52fc067126d 0x216247ac35d11ea) (w 0x1abc43f8a1906a6 0x138443486f30dd2 0x1f8c52e8a198b9a 0x19ec518862094bb)))))))) (q (q (q (q (q (q (q (w 0x290452942b98572 0x10dc357801d0cfa 0x7645389010e5a 0x122a518ca0b114d) (w 0x252c4f14a41933a 0x12324f1c883052a 0x2852530c3af021e 0x11dc23c84a5074e)) (q (w 0x1fe408680cd1332 0x220c1488a4114c2 0x1abc1ac4a1588d2 0x1abc4fc864094c7) (w 0x240e48184e68c83 0xccc19d82f90cfd 0xd624fcc35d06be 0x299e1768a6594b6))) (q (q (w 0x1b8c19985d30972 0x7c2534c6770cae 0x19d41678a6b838e 0xf1c0e086bf1322) (w 0xac41c2819f0056 0x12b43b08325146e 0x24141fd843714d2 0x1e2c0f38491073e)) (q (w 0xa4442487f7107e 0x1f8c12e82590952 0xb4c10546bf88d2 0x1aac0b7835902aa) (w 0x191c325833d0cb6 0x1e2c07081250ede 0x28e44804155907e 0xac41f48a0c85a7)))) (q (q (q (w 0x1d841928a3709ae 0x10dc5348493095a 0x136c35f82d307f6 0x21243fb883f0f16) (w 0x9740aa84a90522 0x1f8c404806704b2 0xe41f241558536 0x4940938a2d03e6)) (q (w 0x27e4355864b121e 0x19dc33e86e30972 0xcf447743e580ce 0x1d84192876f060e) (w 0x20fc3c583e5095a 0x19c41688490fee 0x1bcc27283fb086e 0x202403381550c82))) (q (q (w 0x2920aac7e30522 0x187c50f8639083e 0x242448183890076 0x49c062865f0d5e) (w 0x13843798651024a 0x28d432b430780ce 0x59c09b869e87cb 0xac419e802710ba)) (q (w 0x21fc19284cd0ede 0x77441b46398ba2 0xb3c0808503121a 0x1e2c3c6832d067a) (w 0x1f2c14887f71082 0x49409380c501c2 0x1a7a080c0670ca2 0x40442e835902a2))))) (q (q (q (q (w 0x49c43f86af01aa 0x4062e880670ca2 0xf9408086390ec1 0x97418384370876) (w 0x190443f826104b2 0x55427086f30dd2 0x1e2c0f387cb0522 0x1f8c40b87f7107e)) (q (w 0x19c4168a5d1092 0x96453441019012 0xa144c6415584ba 0x1d8439688d10d3a) (w 0x1e2c0aa84ad11b6 0xce442487f7107e 0x218c487864482ab 0x1cb435386ab11b6))) (q (q (w 0x10dc0aa864106ba 0x1e2c25482d307f6 0x19c41687f7107e 0x6ba0aac7e30672) (w 0x174c1058a5301aa 0x49c12c825d114e 0x21fc1ac828f12b6 0x1abc34e86510c82)) (q (w 0x55427086f30dd2 0x202403381010672 0x1fdc41f878b0536 0x40652e87e3102e) (w 0xd720aac87f0bf9 0x28543e5420b93b2 0x140e0808817060f 0x1ba434e887f1421)))) (q (q (q (w 0xebc51584e10de6 0x11a44f188830ff2 0x140c19c878d03ce 0x4063f188170202) (w 0x218c43f894d0579 0x18e629388368a07 0x1d84320c3171189 0x67c5354645896a)) (q (w 0x49407082b30596 0x1bcc17486510cea 0xa4432284e110d2 0x10fc0be87368c8b) (w 0x11a41698317081e 0x202425484b50ec2 0x8fc19f82b885a7 0x17e442c80e50aca))) (q (q (w 0x21fc4ad81250bc2 0x1ba4328867510ce 0xb4c27086f30dd6 0x1e2c2e686450f96) (w 0x40440b87f7107e 0xae64048067105a 0x492169c4c90e35 0x1dbc1a180eb144a)) (q (w 0x19c25485f30b96 0x261c37946458c12 0x160234fc06709be 0x2942ff863b0e0e) (w 0xaf401a81c90b52 0x218c43f81730c3a 0x3ac09286470cb6 0x10fc21b876f0686)))))) (q (q (q (q (q (w 0x288c3e586450d3e 0x19c15c88490632 0xd608088451012 0x1dba052c9550581) (w 0x17e2080c87f10b6 0x219430e42b98afe 0x160c38d463b824a 0x18ee075863a8c8b)) (q (w 0x20dc29983ad07bd 0x14c22d88170d3f 0xd442280610e6e 0x16a42bf85fe8d7f) (w 0x21fc0e382bd0a4a 0x191c1a1863b10c6 0x123407081250ede 0x1c6a31dc3ad08d2))) (q (q (w 0x18ea468c445089e 0xc1c35f88370a66 0xd640b8845006a 0x1874183c69910b5) (w 0x1a6629885c68c77 0x78c35fc2e11189 0x11a430085bf11f2 0x13fc477c2910b8a)) (q (w 0xb844ff48f98d32 0x13fc2df84a303c6 0x11a42e386010a62 0x102c1ce42e18b8a) (w 0x14481c47708f2 0x25362eb85f09213 0x122402689090221 0x18724aac4690916)))) (q (q (q (w 0x1abc34e835d03d6 0x1876505885883d7 0x2552432c865051d 0xd34163495b8232) (w 0x8460cc8211042e 0xd3647c855d11dd 0x86448685730be1 0xd41a6895a91df)) (q (w 0x23e62e68868869b 0xb842af855d0b7d 0x290a170c29108d2 0x241ce495b801e) (w 0xc088848c930f 0x102c26b839d0852 0x136c23c84770932 0x17124c6c4691212))) (q (q (w 0x4644c649d98c02 0x11e42058986931b 0xb844c649f988ee 0x23ca170c035069a) (w 0xada1a6c4b505fa 0xa34328867514a6 0x241c39687270b5e 0x10dc36285d111b6)) (q (w 0xe1c50181af0c6a 0x29407780e50712 0x219409240a58672 0x37a15bca030c42) (w 0xd64147812702b2 0x1abc34e86510dde 0x241206fc72d0e56 0x17f4362841d086e))))) (q (q (q (q (w 0xe1c15b80df11b6 0x1ba206fc3390712 0xe7c4fb415582aa 0x13820acc93d024a) (w 0x255c092428f9136 0x192c49b82ca856f 0xd7447a86ab038e 0x219625484e08c6b)) (q (w 0x86222fc42108bd 0xaaa44dc27704da 0x1712479c19b032e 0x214c27248f58c1e) (w 0x1ae40ac4853824e 0x138437986ed0ca2 0x19c4c083851456 0x5661708469100e))) (q (q (w 0x2932170c5cd1461 0x1222483c3a7075e 0x1ad433f493789ae 0x158c2b2841b0882) (w 0x28a42f084e3051a 0x219c37782bd02e6 0x1c9c395869d0cbe 0x216c0ca81c90e5a)) (q (w 0xd0c07585cd0c76 0x4c00786ca832b 0x230c3af41c9907a 0x136c2348617051b) (w 0x1a9c43182bc8837 0x65625a81948883 0x7ac0b781510239 0x7ae1a180eb0cbe)))) (q (q (q (w 0x16941f283f90a09 0x1cb450788a70832 0xf8c1c581eb0df6 0x294c34086b50dfe) (w 0x97412c819505da 0x212c1ae896109c6 0x140c35386470dd2 0x20ac3f9883b0f0e)) (q (w 0x220a0cac33701d6 0x222c1af41eb88d2 0xfe61d6848e8717 0x782281c3390a05) (w 0x786291851f049a 0x11861ef88c708c1 0xf5a27fc55d09fd 0xd72282c3df004a))) (q (q (w 0x158e19c85030d4e 0x24da31dc2610fc1 0x278c1f9837f07de 0x11a41488a610422) (w 0xcf4105421183d6 0x136c10887c48417 0xd42e3853703ce 0x6543b6421182b2)) (q (w 0x11e20cac469112a 0x65420d43cf879e 0x6562e385470782 0x123407085631129) (w 0x8440ca863b079e 0x171c2a383c108d2 0xf3a0cac159006a 0x11a4244821188d2))))))) (q (q (q (q (q (q (w 0xd40ca85c4879f 0x106e24e81e2832b 0x135c0f1821707dd 0x8444cc84890946) (w 0x11a41488a610b7e 0x13fc26d87c503d6 0xebc087848e8423 0x1ad623883808c77)) (q (w 0x1bee270888f0bf1 0x128c4a389ff03c5 0x8420f1c55f042a 0x171c29b85c50c0a) (w 0x8460ac8035032a 0x1cb42df869d13e9 0x3ac42d834303c6 0x13fc3b588390f06))) (q (q (w 0x8562e685f883c7 0x181423481e3079d 0x8442e385370b8a 0x56601a8159032a) (w 0x245a0cac09702d1 0xab208ac9cf022a 0x46408a41e3861e 0x7208ac15903ce)) (q (w 0x173419c834d00ce 0x7617084ab0962 0x7405281cb01bd 0x1df414d81150f7e) (w 0x1ffc03388130fd6 0x760ac87d5101e 0x2064052c6010b85 0x760ac8035003a)))) (q (q (q (w 0x7406fc5311021 0x56440a8159006a 0x45630b85c4803b 0xd400e85371021) (w 0x7601a85c702b2 0x84601385bd0561 0x1872170c5c30069 0x37c170430f865a)) (q (w 0xd40ac801d0c1e 0x171200ec159102a 0x10942c540358c0a 0x566206839c81bf) (w 0xb8628f89630a41 0x17221e7c3910381 0x1392251c5470c1e 0x144423d44ff887e))) (q (q (w 0x304010809c8a23 0x180c2e24021817e 0x1bfe277847c8abf 0x11f23bec6070bdd) (w 0x15ac2f747bf8986 0x27b444d89ba8fab 0x22023ffc9b7061a 0x16f423c480f8952)) (q (w 0x212e4d380251027 0x2702445c10b025d 0x10c09848958086 0x169c24140438596) (w 0x13844468482918f 0x24f62e68976926f 0x220625a83031101 0x4d23ffc6090ffd))))) (q (q (q (q (w 0x1c41c0495780ea 0x258e21483bc92c3 0x24da4c6c48d0916 0x269e23189998952) (w 0x2706015850f0381 0x27d609780410269 0xac09a83690565 0x169c49b49f7804a)) (q (w 0xe4c1e74a0390d2 0xabc4a581c0879f 0x15bc0dd85149417 0x285627e85149423) (w 0x170a50fc8610905 0x1d40954a258a7a 0x14ac27e85129453 0x275e12889d6945b))) (q (q (w 0x215a1e7c3cf08f9 0x28924f3c29113ce 0x169c50f4a258c02 0x287e27289210dd2) (w 0x792518c4350b3d 0x247c2704a358096 0x17c425485cb123f 0x14ac27e82e09473)) (q (w 0x297629585c2949b 0x1ff407380f10c51 0x11d2534c6c507ce 0x43c4cd4a6b8722) (w 0x29be232893694db 0x13f42df4a718956 0xab414a8a4294e7 0x35c0904a758566)))) (q (q (q (w 0x29e619c862e94ef 0x1fbe3f985310fdd 0x11f253dc45709e1 0xea428f4a7d8726) (w 0x5260bc814894ff 0x4c2540c22f037d 0xc7c2f94a83810e 0x2a1e0db82b2950b)) (q (w 0x17d2544c39108f1 0xc742f84a8b899a 0x2a3e22484f6951b 0x2a4624584290919) (w 0xcdc075887509c1 0x2a5626488ba9527 0x22ea510c2871441 0x14dc2e04a97899a))) (q (q (w 0x2a6e33681f49533 0x2a7623b840b08f1 0x4d2525ca4b08ed 0x11041ac4a9f804a) (w 0x2a86130835c8883 0x2882551c5cd114d 0x130423e4aa58686 0x2aa62348488954f)) (q (w 0x2aae244804d0915 0x2aaa1dac3b5091d 0x197434d4aab88d2 0x2abe0318124955b) (w 0xf82558c06f0409 0x16d42f94ab3888a 0x5bc55682bc956b 0x2ade17e8358955b)))))) (q (q (q (q (q (w 0x11f255cc4c508ed 0x11c40664abb8722 0x11da55ec105052a 0x15ac4a64abf88da) (w 0xed608483b4929b 0x4b2560c46d1511 0x16d42f74ac380a6 0x2b16202840908ea)) (q (w 0xaf227bc18709ed 0x3cc563c2870672 0x2b2e29c85c69593 0xb5a562c4071589) (w 0x22442fe4acd88e2 0x2b3e07082bc9123 0x22aa568c0870e29 0x1fbc2e348ab8c02))) (q (q (w 0x2b4e04b80c28fdf 0x2b562d184250b35 0x1fda56bc2871109 0x79c2a847ef8fde) (w 0x2b6e1d483de95b3 0x12641dec3bd0911 0x2b7654e84d107e2 0x144a476c10b11d9)) (q (w 0x2a042894adf8b72 0x4ca540c5b90a2e 0x41c0214ae180e2 0x2b8e30388b28087) (w 0xb2a572c4c308e9 0x940984ae783b2 0x2bae1f684d695d3 0x2bb61bd83790901)))) (q (q (q (w 0x29229ec53d0b8d 0x9841aa4aef8a62 0x2b46568813086ab 0x332578c665039d) (w 0xd620a2c473028a 0x1e41ec447385ee 0x2bce43b82be80f3 0x123c24583b90d69)) (q (w 0x22b613388ac8d6b 0x246c2c282690b35 0x9a41024af58bee 0x1141df4af783aa) (w 0x2be61eb83e10856 0x8ac57dc02b037d 0x13f43c24afd8a26 0xc7c30485f695ff))) (q (q (w 0x3cc43b82bc9603 0x722581c86110c6 0x2b20e4c83d0012 0x12602482cd008e) (w 0x2b626584bf0391 0x23a62e6830311d1 0x23a57fc52f15fd 0xbf4434408f8802)) (q (w 0x14c43c04401896a 0x26ac47047818f0e 0x238643f885c8f0f 0x141a4d1c1dd1345) (w 0x125424145078ac2 0x26ae0308126892b 0xaba582c4c31175 0x11a45444b078b7a))))) (q (q (q (q (w 0x1e2c3c085c69613 0x1e2e0c3824a8f03 0xeea4f1c46d13c5 0x1e14585c5210856) (w 0x2c3e2318476961b 0x2362588c633053d 0x8d42bc48d985d2 0x18142e44b138826)) (q (w 0x130c55a89ea962b 0x2c6621184f8962f 0x12e258dc33d06b1 0x169c2404b1d87f6) (w 0x2b3258fca3d082e 0x10942c64acd820a 0x2332212c59b0b46 0x15fc4a1458d863e))) (q (q (w 0x1636304858c919b 0x21c24a1c53515ed 0x444f14af7897a 0x245610e891493c7) (w 0x242257ac53515e9 0x1cc3fc490988da 0x35450d4b218f4a 0x4c4ad40d58f02)) (q (w 0x133443c88be92b7 0x17dc5898168917f 0x2c4e0d682a29437 0x2c8e2b982790b45) (w 0x17da592c5490149 0x21845794b27881a 0x143c1ce4af390c6 0x2ca623c8a9d0056)))) (q (q (q (w 0x8c38a806f0701 0x48a595c1970b7a 0xc8c2fb4b2d81e6 0x3141bb4b2f8ae6) (w 0xdde3c08127024a 0x13e2598c0e70905 0x184c22b84c50302 0x2cd6082812e9667)) (q (w 0x2b7259bc1870269 0x276c0fe894703aa 0x4c4525836507ea 0xc003813508ee) (w 0xc5c18c829100f6 0x16f444181b50566 0x134423d44038806 0xfce1f583f306fa))) (q (q (w 0x121a56ec1971656 0x74c0fe488d911a 0x2ce63fa89089657 0x2cee4fa824b0da2) (w 0x209c08189670f81 0x12a4174831915a2 0x1fd449282ad1212 0x1da43bf800b052a)) (q (w 0xda42e2477f8806 0x1b7c4588b288feb 0x1fd415682b30b7a 0x1bc0988109104a) (w 0x208459d877f0da2 0x238c42246df8806 0x21c45881310096 0x2a7423c839d06fa))))))))) (q (q (q (q (q (q (q (q (w 0xab447985bd052a 0x14ec41b477f950e 0x202421f88a29043 0x21243b084b51042) (w 0x1d6439b876f0f96 0x4d409881830fea 0x1dfc18b831903f6 0x2b7236fc4030dbe)) (q (w 0xc6420182051562 0x4d23fac1b7062e 0x2422410c36503f2 0x6dc10287f5010e) (w 0xefc23047f59042 0x754525893907e2 0x11b44848105049a 0x172442087f90432))) (q (q (w 0x4c40c183690096 0x20843fa81f7026a 0xc540cb81b70dbe 0x1dfc18b83090632) (w 0x2cac10c41b78806 0xfcc1fa806f115a 0x66c2de82951496 0xc2418b81b7055e)) (q (w 0x100c3bf83150632 0x7de58c84f4836f 0x265a126c6f70dc1 0xe4c03c43f3875a) (w 0xfd6076849480f3 0xe92201c0ed0905 0x16e423d44618d6e 0x1ade07681248b93)))) (q (q (q (w 0xfee27283fb09c1 0x27a36fc781127d 0x1e0430d409f8f02 0x63c080008c37) (w 0x18a230fc7810c3d 0x1e0431046298f02 0x6be3c081ae8c43 0x261233fc7810cfd)) (q (w 0x1e04340477f8f02 0x19ee3c0867a8d03 0x189a312c7810c49 0x1e043fe46278f02) (w 0xf963c083e48feb 0x294a32bc7810cad 0x1e0413247fd8f02 0x15a63c0856884cb))) (q (q (w 0x195a3c0c78114d1 0x254c4974821886e 0x199c0e648b1867a 0x19e437241cd835e) (w 0x18a233ccb1d0ccf 0x34c0b781710066 0x1b8c58e80db02a6 0xfec20c83e70cee)) (q (w 0x196c2aa84e109ca 0xce35686ef0d4e 0x1c0a069c49909ad 0x10741d185810c42) (w 0x28ac3f541538902 0x21843778aed09c2 0xd6435386ad0066 0x17f442c88db1162))))) (q (q (q (q (w 0x14bc2904033867a 0x1cb232dc4fd03b2 0xce19e803314c6 0x167233bc14d02cd) (w 0xf9a372c22f044a 0xcbc3fe47eb8c52 0x2c9a197c35906be 0x69c15148b18816)) (q (w 0x81401181fe9273 0x8d41198168927f 0x21460cc885092cf 0x24c05c49858a4a) (w 0x3fa4cbc0751402 0x84c19440ff8c3e 0x8f42c04329841a 0xa1c07982bc94a7))) (q (q (w 0x29a602283ba94c7 0x204a543c1a703e9 0x204e4fa82ad14ea 0xe9636286b10749) (w 0xef2358c10b0595 0xb221decaab08d2 0x6da51ac2c7146a 0x62427c478b8f16)) (q (w 0x2ac607984869557 0x2562230c62908c1 0x149c568c2cf073e 0x145457d851295bb) (w 0x2c6607b848295f7 0x282a2b1c0f30ac5 0x25041674b278522 0x2cae11f86569283)))) (q (q (q (w 0x20ca450c8a106ad 0x156e2ae855b05c2 0x29e443b87d10bf9 0x11da2aec0f30672) (w 0x2cf61568b3b8b7a 0x20ca59fc39d08e9 0x156e2ad883d0a62 0x1f42147c28f06bd)) (q (w 0x20ce31787d190ee 0x20f619c80f31546 0xa7a5a0c1a7053d 0x189437e4b438512) (w 0x68c12e81f48c4b 0xf2c1ff84e68dfb 0x187c34243ff8876 0x1a16131805d00ae))) (q (q (w 0x18a25a2c8770545 0xeea5a3c0e701e2 0xa2416c4b49809a 0x2d2e313866285b3) (w 0x2d3619d83330cfd 0x26022adc55b1081 0x71c160484193ee 0x2d4622e859e969f)) (q (w 0x1de607d88770ef1 0x37207ec0fd0c41 0xa7a06ec61b0c7e 0x18cc1ab82bb03d2) (w 0x4ba0f4c6af0d3a 0x3c409142bb82f2 0x15942f1463f80aa 0x7d411d81ce8acb)))))) (q (q (q (q (q (w 0xf40f845e383e2 0xc6430588c096a7 0xbcc0d582a69183 0x159617d856496ab) (w 0x1b225abc53307ad 0xc5c4fd4b5980e2 0x2bc6578867a93f7 0x148a4fdc17913f5)) (q (w 0x29241644b5b83be 0x66410c4b5d8b96 0xb2416583490696 0xbcc1534b5f8ab6) (w 0x6840c94b618342 0x22ba0c9c1a7050e 0x14fc28c4b6382f6 0xbc45a145198ad6))) (q (q (w 0xf9c33481ce9687 0x131c5b146698742 0x2d4e0188b5296c7 0x121401c802d03e1) (w 0xbfc153402d96a6 0x1641e340398342 0x41c36442ff8746 0x13f42948512878f)) (q (w 0x8662ad821896a7 0x242a054c55b0151 0x156c36e490b8ab6 0x246e2ad891a8dbb) (w 0xc2a4a3c55b128d 0x156c498430b8ab6 0x24462ad89109263 0x15f24e4c55b1391)))) (q (q (q (w 0x156c4db457d8ab6 0x27b62ad89ec936f 0x262a486c55b1219 0x156c004498b8ab6) (w 0x26862ad89a08013 0x2802114c55b0451 0x156c0074a018ab6 0x4e2ad8012801f)) (q (w 0x27e2477c55b11dd 0x156c4c349f98ab6 0x78e2ad81e2930f 0x1ffa44dc55b1135) (w 0x156c49547ff8ab6 0x241e2ad89069257 0x2bd2456c55b1159 0x156c4ad4af58ab6))) (q (q (w 0x26162ad898492b7 0x21424cbc55b132d 0x31407f455b8ab6 0x184c4e440c58fde) (w 0x104c4b3857881ff 0x4c36445798bea 0x15e62bc816890a3 0x24009800f0d99)) (q (w 0x2d96070812e92cf 0xdd41b783491159 0x27b445689ba96cf 0x179a4ddcb67061a) (w 0xc424245e785ee 0x2400788508063 0xbac179867e890b 0x9a4139821890a3))))) (q (q (q (q (w 0x2da60768a7696cf 0x1b025b5c22b0bed 0x152c2d046c18b9e 0xf1c3e64b6d88ae) (w 0xbcc0d5829e878f 0x2dc614c8ae696df 0x1e125b9c3490431 0x2db25bacae70b76)) (q (w 0x2be613e854b15f2 0x26d618c89b5116d 0x196a5b6c34b16e5 0x24aa5b9caff0bb6) (w 0x14d45ba4b778c26 0x24fc0e281fe96eb 0x2c2e585852296f3 0xa444a58b5f139d))) (q (q (w 0x278607689e096f7 0x1702534ca690409 0x16142904b7d8a72 0x1124229871a96ff) (w 0x2e06079812088a7 0x167a5c1c45d09f1 0x181c3ea4b858b0e 0x2e262bb8218970f)) (q (w 0xdaa5c5c3ed09b1 0x1bc3644b8d82fa 0x10342bd4b8f80f6 0x1364278457b8a2a) (w 0x17bc1f483ed0812 0x3b43b643ed8fda 0x10ac5b38a688fdb 0x2b9c5ba82970cc2)))) (q (q (q (w 0x10841df4a6983b2 0x1492573c3dd07c2 0xe8c3f54b758afe 0x2e464a481208fd7) (w 0x1fe2027c04f06fd 0x18942b34b938532 0x189612783728acf 0x7fa5cac45109f1)) (q (w 0x2dd25cbc1970332 0xc40914b75873e 0xc607886490daa 0x9f42b98b6d06d9) (w 0x4fe09f81749733 0x4820bac6470241 0x6940c94b9b81da 0x19be33781f48327))) (q (q (w 0xa9a4e3c43f138d 0x23643704b9d85d2 0x160c29248d9854e 0x64e0c982a2973f) (w 0x1dba5d0c5830b41 0x1c43fc4ba381f6 0xe540de8516974b 0x12e0258522872b)) (q (w 0xe3c4ad84450b45 0x145428985d51136 0x21c0948a6892b7 0x2e5e5cb81d9040a) (w 0x22b646b88ad0409 0x26fc4a685b312b5 0x40c36e48d78ad6 0x3b43b7494d96da))))))) (q (q (q (q (q (q (w 0x235e29f88d692b7 0x4c004800f0d49 0x2de60e88b788d4b 0x2e7a5d3c949054d) (w 0xb6c1634b9f8752 0x246216ecb6705ba 0x11145d04919871e 0x2e862b9821896cf)) (q (w 0x16cc2eb8a550bee 0x14cc4044ba98be6 0x1f45d24bab8a62 0x29fe2c18a7e974b) (w 0x16625d6c9530545 0x22a44a94baf8b0e 0x14525d9c3591763 0x2dd257dcafb044a))) (q (q (w 0x14a450a4bb5838e 0x2e262eb8b88942b 0x133e2ba84cf0bdd 0x4922bac67d1699) (w 0x19c4294bb780aa 0x17cc5c485f690a7 0x172c45c4b899236 0x15dc5b5894e9173)) (q (w 0x227644e88fe8aef 0xa7a263c4c71711 0x2ec4497494f8342 0x275614889d496d7) (w 0x2d8a5c4c533173d 0x14cc53f4b638c0e 0x886110856894ff 0x1182201c4650805)))) (q (q (q (w 0x6045bb446186f2 0x2536008894c8ad3 0xe92003c007132d 0x18245cc43a586f2) (w 0x2d762db8b5c932f 0x19a2534c53514d1 0x28cc36f46698746 0xc942668b3c8dbf)) (q (w 0x1e0c18006967b 0x2a621bcc3790cd1 0x19c59646698c06 0x17dc2eb8ba0965b) (w 0x2e6648d8b778be6 0x1ecc5cfcaef0f6d 0x29a42158b489743 0xf7a534c65b15fe))) (q (q (w 0x29143d24b4980e2 0x11342218008948b 0x11360e584608887 0xa8a5d6c8cb1759) (w 0x21fc5d64bb1834a 0xd625d6c6a70d52 0x1bc43364b6b96d6 0x2eee18889fe9773)) (q (w 0x28525dec5bb0591 0xe9257ec4fd15fa 0xcb42fe43a5882e 0x14942dd857f059e) (w 0x120c1cf80e10a46 0x2efe430887f0902 0x16c648685b10431 0x3c00980090705))))) (q (q (q (q (w 0x2f0e2d985f29783 0x13925e2c0a51049 0x28f44d583fb0d06 0x1a4443f864f0dde) (w 0x69c341c2a30d12 0x20fc3dc87a5105a 0x14cc052878c9357 0x2960528748978f)) (q (w 0x2f265cd80ed10e5 0x2945e485c10edd 0x17044d54bcb8a66 0x16bc2d3837b08ca) (w 0x14cc1e080a51796 0x2f3650b8b6a9797 0x1ee42618ba905d2 0x2f1c5e58bc50cd2))) (q (q (w 0x2f243b746698a66 0x14cc33480a50c02 0x169c23289aa978f 0x1fdc5e28bc70b5e) (w 0x29433486010c0e 0x882052c3c10a66 0xa9c37083ff05d6 0x232c37b86bb0de6)) (q (w 0x1924326865104b2 0x19c0d38127148e 0xa9c5df86888cd3 0x2ea45cc82e903ba) (w 0x1a841d246e1899a 0xc424083fb09ca 0x1a4446588610dde 0x1d6c17a82a70d12)))) (q (q (q (w 0x1a0a018c8050dc2 0xc42d785a708ca 0x1e5c4008805034e 0x2502018c7ad0fce) (w 0x16ec5df832d0c8e 0xba452a81dd16d6 0xe962668ba91732 0xb3c1cf886112b1)) (q (w 0x16ec292832d0d12 0x16140ee8b6b0542 0x2ea45cc82e914aa 0x221c4b94683899a) (w 0x1b863288633024e 0x21742fc8a3d11f5 0x1bcc39683fb1466 0x2efc32381268f5b))) (q (q (w 0x2e643c881dd00ce 0x13921d2c4cd074a 0x21843778481078a 0x2d345aa86890d22) (w 0x1d440d782f516d6 0x1743ca87a10f3a 0x49c07380f100ce 0x87436f47958242)) (q (w 0xa84153835f0b52 0xe842548ba905d2 0x1ab4379848109c2 0x1944465886110fe) (w 0x1e5432486470c9e 0x1a8412c83e4843b 0x1bcc0e386fd03e6 0x194443f8bbf0ce2)))))) (q (q (q (q (q (w 0x10dc21d86470c9a 0x1d4c0338853024e 0x1e443da87b10f56 0x1cba0f9c3a5043a) (w 0x10d421f85a104de 0x2e643c8858510a6 0x1eb210ec4cd0d06 0x1e421bdc37b0b4e)) (q (w 0x1944370812700ce 0x16bc232821d06f6 0x1b7a018c03103e6 0x232c43f82a30b52) (w 0x291c324864704ba 0x214c0d38127086e 0x1e94416880900ce 0xc601886010f72))) (q (q (w 0x2bc20f9c5c11011 0xa8c4b7802d0512 0x97446588610ce2 0x1924323864d04b2) (w 0x19c0d38127148e 0xb63cd881b103e 0x2ea40d388cb1739 0x130c3d2882d0c92)) (q (w 0xb410ec5c1148a 0xb42e087b8805b 0x19c0d3895c805b 0xe963cd881b0f5e) (w 0xe942e0821d0f71 0xb60f9802d0b5e 0x18040f9c6071049 0x2362016c031005a)))) (q (q (q (w 0xc60d388cb0dee 0x192410ecb9b0edd 0x209430384c30062 0x1ee43d2882d0cd2) (w 0x177401685311756 0x2bbc3c6402d814a 0x2bbc3a4402d805a 0x2bbc3e5402d805a)) (q (w 0x21cc090402d805a 0xe965d6835c814b 0xa2c0738b910545 0x16a451e86de8517) (w 0x21fc3798b610546 0x192432386511196 0x2d341d24669834e 0x69c17582f30ffa))) (q (q (w 0x232c3fe8950874b 0xe945b582a70666 0x49c31f805b035e 0xa2c3f9883b0cd2) (w 0x39c052428b834e 0xa2c41540a588ce 0x232c126428b8f46 0xa2e14587b6849b)) (q (w 0x17021d2cb4d06b1 0x2114411863f8c06 0x19245cd876c8cd3 0x208c30184c30062) (w 0x1a0e14588451056 0x1e943cd86030fe1 0xb43db828b0d06 0xbe01781ce8517))))) (q (q (q (q (w 0xb6016828b0e8d 0x144c11785e9079d 0x13f41c888f70b82 0x10dc2ba41cf8a56) (w 0x281442985fd07f6 0x1944379864710fe 0x2d84145c067024e 0x19c09386491196)) (q (w 0x15fc40387f31076 0x73e0e78aef149a 0x14ac0e78aef0cd1 0x15ac42241cf805a) (w 0x13f429683910a26 0xa2c4668852879f 0x13f4294856b15f6 0x2d8442287f7107e))) (q (q (w 0x19c09386491196 0x1efa145c3cf1012 0x2bf457143cf8722 0x21142bac5290ad6) (w 0x73c14588250986 0x2bbc3d1402d805a 0xb601687a5039f 0xb60168b9f0f71)) (q (w 0x1d24145caef0e8d 0x18043f0402d805a 0xb429b85c10c0a 0xc437988648bd3) (w 0x180409386490ca2 0x1f4c3f087d900ce 0x2c543d44669962a 0x8ec11046698cd2)))) (q (q (q (w 0xa8c4b783ff0512 0x93433886bb0de6 0x192432686511196 0x69c0338127148e) (w 0x1774403882b0443 0x17a433485310f6e 0x22242e0424d805a 0x157c41142a38bba)) (q (w 0x93415185310b83 0x2c543f0424d805a 0x73c126852b15de 0x16820e7c28b005a) (w 0x12a45d4424d8b0a 0x1bcc15384e105d2 0x87432486511196 0x8840d3878d1756))) (q (q (w 0x191210ec8450bba 0x2bec2cd8af7072e 0x13f4294856b0a26 0x88410e882c8443) (w 0x1e943a487b9108a 0x232c4308b44843b 0x1b72151c6490c8e 0x182442245e996da)) (q (w 0x1f8c3e5821d0c8b 0x93210ec1cf005a 0x14cc5d489ed06ca 0x182c2618457115e) (w 0xc43248a44849b 0x15d4416824d1012 0x130c3d287b90f1a 0x9ac11440318c16)))))))) (q (q (q (q (q (q (q (w 0xc4422426b86e2 0x1f2c10e87e3104a 0xb601681cf0e92 0xc60cd81990595) (w 0x11820cdcb1f09c9 0x107459541cf883a 0x13f429688f6843b 0x15d646386f486e3)) (q (w 0x7fc49f822f0389 0x120c232837a8c9b 0x2184338c7e30cd3 0x256c09086470ca2) (w 0xb4a341c02d1596 0x2b2c41242d3897a 0x1252341c02d0d06 0x1494430887f0afe))) (q (q (w 0x1a2c272839f0dd2 0x1b763018b7c8d77 0x16d42ea88a50e35 0x1cbe0ec8b0c8dc3) (w 0x2ea43a9c2e91635 0x172c37a47918f1a 0x1ab43a984c30be6 0x1d4e323864f10fe)) (q (w 0x2e6c5e488e10c8d 0x1b743f1876f067a 0x2df2341c02d0d06 0x265c2d146dd8c0a) (w 0x10d4422879584fa 0x1b743c681d90d76 0x1ac27e872e8d77 0x6344568b79010a)))) (q (q (q (w 0xc7418689ed06ca 0x7644dd86bb063e 0x11fc36e88250f1a 0x2112042c6dd0c8a) (w 0x3b404286bb8a6a 0x27b2042c6dd0ede 0x9f4534831d16f2 0x182c261824d1752)) (q (w 0x1e144eb85da849b 0x17cc5e185b70a42 0x1045c9479b83b2 0x22b446982c7127e) (w 0xc344f6836106ca 0x130c0ec824d0f36 0x1b743c6860b1376 0x11fc36e80850d76))) (q (q (w 0x21436e87ca810b 0x2592042c02d0d06 0x2b420dcc4fd0372 0xcb42bf85250cc2) (w 0x2efc2d3885d0bf2 0x1e12126c87f10c2 0x19fa1c1c38306fe 0x22f233fc2ed05f2)) (q (w 0x6b60d68b130712 0x1df2341c4050739 0x1aee2b888a50b6a 0x6e4535846d0705) (w 0x6e657f83b10a76 0xcb429385bb058d 0x125442e839f0afe 0x218443f8483090e))))) (q (q (q (q (w 0x15fc34984808f0b 0x1d222fec5fd10ba 0xb601680851596 0x1252042c4670399) (w 0x7365588af3176a 0x2bcc24183410109 0x3cc3f788611606 0x2ac45ba8494810b)) (q (w 0x2b1c0e387e30a72 0x218c430887f057e 0xa1c0798b810c8e 0x2e040164693805a) (w 0x191c4318ac88f37 0x7323cdc02d0f36 0x736079886110fe 0x2c4c042417582ea))) (q (q (w 0x2ac4297803d105a 0x232c43081cd15e6 0x3cc5c086490c8e 0x1a4c36e828703ce) (w 0x14e40ba4693805a 0xb407986930f72 0x191c4318ac682eb 0x14e607987e30242)) (q (w 0x14e4577879b0fc1 0x119c0c94539805a 0x72c3f7833f0906 0x298c0c9c287057e) (w 0x191c465886310c2 0x48441f80f30c92 0xb40ba80f30f4a 0x1e740d680848397)))) (q (q (q (w 0x2bcc558852b007a 0x232c37b8861039a 0x3cc5c086490c8e 0x298c5198192807b) (w 0x232c431886110fe 0x2cb4042c6490c8e 0xb40ba80f3007a 0x2a643cb403d8396)) (q (w 0x3cc0428b808327 0xb40ba803d0326 0xb629c81cb0c0a 0xb60168ba10f71) (w 0xb6016828b0e92 0x7640ea8b990ea9 0x3c1dd403d8332 0x1d541948b72810b))) (q (q (w 0x1484215808482eb 0x11ec2ad83970a46 0x13f42da85d70baa 0xae456e40858a5e) (w 0x29242d985b70b96 0x6b62e5886110fe 0x1fc20e5c3e91715 0x2142f941cd8a02)) (q (w 0x1d543a781750372 0x14bc26184fd0aee 0x16d4535808482eb 0x11ac28840858986) (w 0x91c44a800f0402 0x196c5b9872f0856 0x1f2c29784fd15fe 0x133c189855b1576)))))) (q (q (q (q (q (w 0x5d404285f30bde 0x20b427e852f0aee 0xb406b847f039a 0x16d44f540858986) (w 0x230c23584d882eb 0x6e62618a7b1712 0x121c2bf839f1309 0x3b4430887f07ea)) (q (w 0x1a9c58d87e2839b 0xc9c189876f039a 0x130c0ba85f305d2 0x35c04287610a6a) (w 0x1d82042c825005a 0x69c3bb41cd81ae 0x3c009837c8403 0x91e1cd839707ee))) (q (q (w 0x3b435b87850c8d 0x19c0ee82b98ede 0x1e3440487a5098e 0x7343f883cf0f96) (w 0xafe0ee8b98839b 0x6e440480670571 0x1e343d28b9903ba 0x1d84261847f0f96)) (q (w 0x209401680d7039a 0x7641264085810a 0x15ac134864c8373 0x133457a8b99007a) (w 0xf629a87750eaa 0x1f8c26687910edd 0xf40dc86a70ec2 0xb406b88450a6a)))) (q (q (q (w 0x6e60cc82be807b 0x2eaa0e6c95b0f09 0x91435b85a100ce 0x10d459d82c70ede) (w 0x73432386e909ca 0x13340dc8b990b0a 0x1f2c3c687610f4a 0xb406b803d108a)) (q (w 0xe1c3f5403d810a 0x1f7a042c3cb0792 0x121c24a87f5083a 0x15c1d1885e839b) (w 0x218443f857480af 0xf40f98844848b 0x246c2c785f483e7 0x16d42dc8b7f0a42))) (q (q (w 0x1e343b084cd1186 0x35c3e5853503b2 0x54a15cc4db0c32 0x119450288db0676) (w 0x1ada0a9c4370f02 0x118c3b780ed10e6 0x1334404847700ce 0x49402a8460857f)) (q (w 0x121c24a8651083a 0xc4e430887f0ce2 0x1b3c37183e31639 0x138427280550c36) (w 0x191c37481251276 0x256c3fb85dd0626 0x1d843d282bf0782 0xae406880d901ae))))) (q (q (q (q (w 0xf6016803d03e6 0x13342f985b51185 0x1d8415cc31f03e7 0xafe01e802d01ae) (w 0xafa189c4631185 0x73a01ec03d0c8a 0x121c24a806700aa 0x3c45db4055824a)) (q (w 0x15e0788056839f 0x1254241823f10b9 0xf43dc42bf839a 0x1a7439688de807b) (w 0x3cc531862f064f 0xf63dc803d1426 0x29743f843299596 0xe7e01e88230c06))) (q (q (w 0xdea1e7c03d15de 0x34406c80550ca2 0x2184241846510fe 0x118c46187570ea2) (w 0x15643080d70906 0x1bbc1ff815309c9 0xe920a9ca330d7a 0x19cc2f1829d0342)) (q (w 0x6bc51981530d5a 0x364068861f0cc6 0x21fc43087f3100e 0x1e8c3f0811b01e2) (w 0xdfa02ac89300aa 0xe34236846b07ee 0x11dc1d483b10726 0x3c629b83df07c2)))) (q (q (q (w 0xc842548435100e 0x49427084e500a6 0x15602a86e90c8e 0x148c44a81990701) (w 0x941e885b908da 0x14dc078847708fa 0xb43f6805481e3 0x2bbc1e78329007a)) (q (w 0x7741144055807a 0xc7c266878506da 0x2a643de877b0eb6 0x120c42e832d0c0a) (w 0x8fc0e6887f10c2 0x21fc241849510ba 0x3643f6886115da 0x5f44d0411b81ae))) (q (q (w 0x1e243af8735063e 0x1ba430284ff0f92 0x35c2e0811b100e 0x15457786051532) (w 0x19a202ac02d007a 0x1f845638a790d3a 0x37a08dc6dd01e6 0xe3428f86c70b12)) (q (w 0x11f41e685b908d6 0x1f4c26680f11186 0x29e419340df8eae 0xafa078c339158e) (w 0x4920d0c86110fe 0x1e8c03381a10c8e 0x46c3f780f301b2 0x37c29b87d2839b))))))) (q (q (q (q (q (q (w 0x2bcc2268ab081bf 0x293214ec0f310c2 0x9ac50d834f04a2 0x191c49d873102fa) (w 0x22c43528415053a 0x16d42eb85d508f6 0x1d6c266831f0be6 0x181454c81930ef6)) (q (w 0x3c408d81cd01be 0x36406b803d073e 0x3cc15a802d01a2 0xb601e8aef00aa) (w 0xd7c1ac83330ff9 0xb45cf803c80ab 0xa401280ba805b 0x1194241403d873a))) (q (q (w 0x3763f780dc8177 0x37e31080f90fe9 0x1aca08dc4671631 0x64e1fd84e50d42) (w 0x120a0e6c02d0e91 0x9ae06e80c508ce 0x734577802d0e8d 0x58e0148162839b)) (q (w 0x2dc214ec9dd0f45 0x10cc02842bf8206 0xe0a028c3b70a4e 0x11441fb800f0012) (w 0x130c27c81f715ee 0xafe15f85350c0e 0xafc5d482dd172d 0x181c261853503b2)))) (q (q (q (w 0xe041be8ae4857f 0x3c004801307ee 0x13e40fb8af708a2 0x20b216ec6070986) (w 0xafc5c387a51682 0x1bd44a987cb0b96 0x218c43f88cb10fa 0xbd41ac86a70d52)) (q (w 0x1f8c3b78761067a 0x61c261847f0f1a 0x73442282dd02f6 0xc9e4f286f0857f) (w 0x1c22194c97f0de1 0x9f45cb43838d02 0xafc412439f8a6a 0x2bbc2e042bf8f72))) (q (q (w 0x22845a042bf857e 0xede1438b40874b 0x1a5c0a888cb1271 0x27b42f943cd955a) (w 0x2d9c4a182d30dc2 0x1d243d2827d010e 0x17ca1e7c7e30f1a 0xf4617482f5109a)) (q (w 0x23bc441820d0381 0xab45dd85b70b7a 0x6dc18c88d70566 0x14fc56f8a8887c7) (w 0x1d821fac56b0722 0x1b645b484830626 0xc4e581869b0c8e 0x12a42f68a3109bd))))) (q (q (q (q (w 0x3ec1898a6287ff 0x1b6458784828627 0x113607d887d0d36 0xdb2228c08711c5) (w 0x21dc150446184fa 0x192432388cb10c2 0x3b406b8a77098f 0x21e42f944cf8e92)) (q (w 0x131e26381208a23 0x113434d86ef07fd 0x149a1ffc34310fa 0x60c2dd8049085a) (w 0x7743ff82c704aa 0x133c1ff87cb16da 0x1d8418e82e90ede 0x1614186889b063e))) (q (q (w 0xc4a024c78d13da 0x2dc10242558686 0x7644dd8795031a 0x136c3a482550f96) (w 0x14d413e876f0f1a 0xb0c0e3864c816f 0x1bcc2cd869d0ad6 0x12a416984df0b06)) (q (w 0x3ec21f85110a6a 0x60c3e58737050e 0xcb41ba8809073e 0x2dc08c8461079e) (w 0xa6c0f3827d0a6a 0x12423f81f306a2 0x69c15140b78ede 0x3b406b882d16d2)))) (q (q (q (w 0x1e9414d87490442 0x189c06d80388443 0x9042c087010c3e 0x107c01b85a70bfe) (w 0x1cb40b984870906 0x4ec465865d0db2 0x1a5c34d869d0272 0xd0c07d887d155a)) (q (w 0x3d430f4037850e 0xe241d18701013e 0x17fc4e383c914a6 0x197c43f86b903de) (w 0x1bb40e381a70cea 0x149c41686f30dd2 0x1084294806509be 0x167c2cd8809086a))) (q (q (w 0x172c20a858314fe 0x17c425482d30b66 0x2db410d85730bee 0x1f2c3c6836d065a) (w 0x4e63fb883f006e 0xa5c25e814905cd 0xd8c4a682290bae 0x4e413b826d1136)) (q (w 0x1f2c3ff81830e6e 0x2dc3d28221006e 0x1fdc3b781f30ec2 0xde024878d107e) (w 0x21f2024c5bd058d 0x2de1a180fb1246 0x4e643188610ef1 0x4ee39b80631011)))))) (q (q (q (q (q (w 0x5bc08d813d0109 0x5c32f88610d72 0x70437986e90dda 0x194416857309be) (w 0x26fc2f88415087e 0x20241a180fb0e6e 0x60c2db84a905a6 0x26d41f182b30f96)) (q (w 0x136c51189c3055a 0x1d843c6883f0fee 0x2163d28319117e 0x2c8c16985850b61) (w 0x2eac22d8b670b42 0x1cdc03382811012 0x2c0c323893b024a 0x526076878d0686))) (q (q (w 0x20dc0a48a230f95 0x1dbc3d280850e92 0x834107834e810b 0x5be00281588293) (w 0x35c53b89491271 0x7be11d826482e7 0xbd406b8ba7024d 0x8862668a8483e7)) (q (w 0x1b9a114c18705b9 0x16d42b0847b070a 0x16b4283877c84ab 0x130c1938b410b6a) (w 0x17ca132c1a70dee 0x99417489bd04aa 0x24e212ac6f70986 0x10bc2cf415182a2)))) (q (q (q (w 0x27b444d8b8484cb 0x232c12a42a3861a 0x1cdc19e835484ab 0xb9e16e81850ede) (w 0xc3640480670d6d 0xc4e593802b055d 0x3ec16081c70c71 0xb0418987ca8583)) (q (w 0x161c43184f10852 0xb9c38d86a7088e 0x11ac1748571067a 0x1efc3b785bd0b72) (w 0x1e9423b8b1710f6 0x130c597878d0b62 0x1b405380bc8583 0xe24284406d84de))) (q (q (w 0x27b45bb40a78352 0xc4e0c381f685cf 0x13e456288710e35 0xc4e26181870626) (w 0xd5658186470d6d 0x190a0f9c1a703e5 0xfdc1c0438984c2 0xf2659785b0873f)) (q (w 0x1ffa1e7c26d13d9 0x8e433f43e38306 0x19f459785b1065e 0xfec21b84a9095a) (w 0xcba1fbc4e509c2 0x12cc273432f8cfe 0x9641ae43ff8876 0xcbe1978335083f))))) (q (q (q (q (w 0x14341e58a2f03e9 0xbfc0d781a900be 0x237a17fc67d070e 0xd0c07d862f0fa2) (w 0xf2e2998b66866b 0x8220fc33b083d 0x862216c0bf0462 0x23cc3b9444d84de)) (q (w 0x8042da8a3a88c3 0x37a100c6f7064e 0x5a206fc7f501ea 0x12e2108c40f0422) (w 0x13342bc43278cce 0x12e602d8b46881f 0x25b2267c05b140d 0x21840cd44df80b6))) (q (q (w 0x9741af419b90fe 0x5dc20744e785f2 0x17e411f8580881f 0x16b400f80c489e3) (w 0xec5b78b550356 0x174424184810dbe 0x1c94098401f88ca 0x3dc07e403b88fa)) (q (w 0x364068862881fb 0x15141c883da8357 0x1024202851287b7 0x102626186ba880b) (w 0x141e1f0804507ad 0x1426222844f0011 0x1c42233c4671661 0x27f415843498692)))) (q (q (q (w 0x257c0d7450d8bea 0x18243f1451181aa 0xbd449645278c02 0x14de019876e8a5f) (w 0x171c41b453985ea 0x15444ec854e8a8b 0x19454d45458a8a 0x1cdc0d3825504c2)) (q (w 0xfb212ac607105a 0xf920bac4c302ea 0x24d43b743ed886e 0x19433784e48aa3) (w 0xde01b87b88ab7 0x8022bac3350edd 0x1bcc37582018c66 0xf0c5dc85e28aef))) (q (q (w 0x1b521d1c1a70746 0xdea100c6db0402 0xe8a2bcc5af1622 0x8042bc8481078a) (w 0x1a8427281930cca 0x80617a81a70aee 0x21fc1c3801f07c9 0x18cc37b86f110c2)) (q (w 0x97437986eb0dd2 0xa3c270841504b2 0xcc10084a905a6 0x7e41f87f705ea) (w 0x1ba42bb81ad07a1 0x16d401e847a835b 0xcc38d83d10156 0x5dc2cf876f0ae2)))))))))) (q (q (q (q (w 0x19e439b849304de 0x138421a8437087e 0x16140d684e507f6 0x1d8426681b91732) (w 0x20fc3fb85dd003e 0x15d43e581190f1a 0x202441681cd0f72 0x1e942a280370fc6)) (q (w 0xd6445c88a6803f 0x1bcc37486af10fe 0xf1437e40378672 0x21fc487848107ca) (w 0x1abc1bd843710c2 0x13941fd86a70d56 0x8e401b83f70d42 0x236c17f40378792))) (q (q (w 0x21fc35c80f7065e 0x21d435786750dee 0x1bcc37586e90dda 0x12a416984e1082a) (w 0x1fdc2ee8339006e 0x22fc3b0878d107e 0xcf40d088f0806f 0x2dec3b782e901c2)) (q (w 0x1fdc5938017055a 0x2184334403d8522 0x3de09286470ca2 0x1f8c01b803d0f95) (w 0x7c3d2882d010a 0x7e41288451012 0x37201bc5750f95 0x18cc37b8939014e)))) (q (q (q (w 0x3e407a85a90b4a 0x287c49086f30dd6 0x1a4028408589ca 0x11ac1c0871b03be) (w 0xe7423d85c908da 0x1c8c0b48759012e 0x21421f873702ee 0x20243c6803305d2)) (q (w 0x25e0a78119105a 0x376130843f0ab5 0xccc01782f31695 0xd740fa81ed06be) (w 0x1abc20f8675034e 0x254c1358938805f 0x18cc17a8353010a 0x1ba443f88610de6))) (w 0x42c05900be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,58337533764408135539343493),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,8412530502476195242009),(15,633901773822817330477355302999),(16,515044718053547161499015979150),(19,125355601207437),(22,9335092931777203462169),(23,1072088114281894172291250913321),(24,12282257558),(25,436884902009806879),(26,16980582593),(27,16644489303),(28,11363433064927097757716),(29,8117391640234722132100),(30,614087175009590225087989620801),(33,100617260572807),(36,116011228913830),(37,8560329705973257265287),(39,7342628397935618048132),(40,69823804943402543954854023),(42,14906410421716555104297),(43,47833654960135),(54,72845455382635813050351751),(60,936859236700397701),(66,264155186735428294835316786336952759278583256155619337),(70,126035128835749417312296977),(71,9887945740058838016004),(75,185596734874202128202506079341457152329005083981586463),(79,47522050948155554692703369871835144196),(82,47830433693715),(83,13134536697924534214661),(84,4422080338314117699579800034803847),(86,131956228079773),(87,1035927981531660455),(91,391851654179627039),(93,188022595969046),(98,16321605477540953281576964),(105,123160269398222),(106,14942159953224739758086),(110,3578997148809330720785),(111,119998505561551667107979268),(120,391848905400557590),(123,3579060199203040051208),(126,14647106643980540108804),(127,72846082535909922618753184),(128,227065795158071),(138,1135044011402985664),(141,188022327271443),(156,1860034479222349855),(157,1117002668414541833),(159,47525620711666919788905071297331085326),(160,1270082716897075218),(162,986386185466331283),(164,12819284141),(168,762601591827481013987880181787),(169,4784029853367938286791923551679204260648648708),(170,23690330174),(172,1067478469435760772),(174,85838345315539249942134796),(177,66498963746517840032841861),(183,1067478469435760787),(185,30527332525343723177058326),(186,9445872508401713160406),(201,119696643127111071534956573),(202,8117490733720645378193),(205,1860180166660776015),(208,15237402458188274647044),(213,15089733919008555704326),(215,1823994134176776196),(219,1008912431551160473),(223,810742502202318980),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(228,131956026753228),(229,14967029965),(230,1139537711398584407),(231,1261055727171215367),(240,70126220951332925597876358),(241,815249400767201437),(242,1035923583082487942),(244,1072075721353374567144484126761),(245,14430052485),(247,32038895664264827327799312),(249,30527775260712291088408584),(251,1153045214430617760),(261,60477501997087),(264,564567156213756615689453699229),(266,25636610158),(268,102266259734690),(270,2251609936497299083896645445173292),(272,1153060609606557853),(276,1139543211976958105),(290,1860034479222153238),(291,125908712800453),(292,100617462079638),(293,110512261300377),(294,15238055567003514880087),(298,42041866001035686103802755216197460009),(306,77380144848951916751347888),(325,1139547610425786392),(326,139104328761372),(327,436899745752383536),(334,1080956279209861169),(337,5192923329041194462796328870584482),(347,163279154626568),(348,140754468479133),(349,106113409425558),(351,1139537711398125655),(352,348491185593042022272599567450765766877249),(361,139104865722574),(363,1040449725517078678),(364,126035017979635242799374362),(366,139104395993248),(368,1121527164670107874),(371,77380587593326033643094178),(387,170982447177759),(389,869298643609600157),(390,84633957858852359148658713),(391,105011749855324),(393,9445872512799558082713),(400,1080956274444804105),(403,307041169708493860410606764060),(404,15385575404921151725609),(408,1441220604597854239),(410,5838921759),(420,9224241334949502181530),(422,4612235510912603635741),(426,3210012722241009295368),(429,562985691576139807),(440,127008962584740),(443,84627611602420354080899078),(444,2150158273491089243907087965470759),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,4095654608808867905580),(452,215421213909605466986906886161),(453,209461327659056),(458,8560320698774204096645),(462,1026932878649892996),(463,65894242622850078675615876),(466,250083535267882063511752671273),(474,999917328669024391),(475,11363649245956488470569),(477,963883583378350214),(478,1035949974515990728),(479,1035945575865442438),(483,76167972019532010070442038),(484,77380587593326032837787810),(485,9445818460256972906672),(486,423328047210754673847215404663010769477654),(487,9335137974922786513058),(493,8449545644995675234440),(497,76473450290564167573381265),(498,7748142939086975578280643652861996),(499,15053020595190753755202),(501,923326993851793540),(502,519969070893754707552187856266161442635820),(503,932334193106534532),(505,1040455223679312073),(506,139104396026057),(508,1040453574143320214),(509,23623114829),(511,1585320400316342301),(512,563017030140698653),(513,1540281106178498585),(514,1044961022799651021),(516,1139543211977056457),(519,626473226597592412882631598225),(525,138555311235258),(527,175926222905385),(530,77380144848956866029813934),(534,515044718533180521813973803150),(542,100617462030469),(544,2398355985748178911254),(545,1013429776953188485),(550,8892168410377017901201),(552,8892235973167320187033),(553,1117016417277452433),(559,8855446076609772716231),(560,12617801780),(563,188022327025683),(569,1441220604597878837),(578,1135026966690889852),(586,1720563081526566934),(587,15827855904980976943130),(593,136905372541121),(604,123615875086324775648419849),(611,3210003713941840248852),(615,1261030437598470149),(623,1261037035473543173),(627,1441187617906696221),(632,1720576276471332927),(635,9445746397715199697049),(639,193520556646417),(641,227053513662486),(642,1044949476249747589),(643,1044949476249731207),(644,1085487370991116421),(646,5132068672287477190475547000873138),(648,1002816059322052934992117514246),(652,9335137994714801275044),(653,70428452356703584127434902),(659,141304224686144),(663,2398355981899552555037),(667,1116946038264397877),(668,1116946038264340509),(670,16712081637),(674,1139537164864389288),(680,1116940541041516552),(684,1135037413527748780),(686,495443792129089561),(687,16980582625),(689,391848905400516633),(690,14020088513049668362285),(691,32947139744644019507281964),(692,8892344059559316570269),(698,16643711031),(700,29319771913422532432535588),(701,623994323909329235073576566948),(702,105015844151461),(704,201218077605934),(709,131957436039342),(710,1139543210634780829),(740,15235514564),(749,131957435981998),(755,14020088505352482988085),(756,8523265057398753345686),(766,115465034386599273395052606),(776,16711950529),(782,68725987049534),(784,1787965337157812228),(785,1153027620096827559),(786,9445602257236141539471),(787,1769972931565568044),(789,945855437886111891),(790,15385147558008749203476),(791,188570405363734),(792,3514653),(793,3547445),(794,453139853975778010761523306504),(797,999917328266616967),(798,3547409),(799,139104932921569),(800,106115154485405),(805,3449113),(807,3514649),(808,3547417),(811,262470492037476332793191841836),(812,3547421),(814,3514655),(815,3547423),(816,1071984270166614182),(826,3547433),(827,66498963705999737037668492),(829,1783483730447679532),(830,14942340130748496445506),(831,14905446628856040898589),(832,1842030525603495980),(833,1026935627428962436),(834,12130544221903226470881691335905116169),(835,11252991316006586122306),(837,436896997980028950),(838,3121461),(842,2924855),(844,16712081639),(846,3547447),(847,9150670546281594167432),(848,193520556793885),(855,3547457),(856,968374537145335961),(858,8523395679379461947524),(863,138001260142773),(864,15385147558010829815834),(865,33551602609416438540681262),(866,14610298737421724516418),(868,1134987379439861884),(869,131951194325124),(870,126453636186244),(872,1008886589873487968),(873,227054990114838),(875,3449175),(876,3514711),(879,1720442133099847724),(880,1139548711078707401),(882,8892402627796626940069),(887,3514721),(888,15385039458423552778281),(890,210014908719135),(891,3416421),(892,3481957),(893,67077592064092),(894,10920927390935567114248),(895,141302345269409),(898,8892371098750474723463),(901,14093983877),(902,1139534414273069190),(903,1134992872366907445),(905,1085493419378811016),(906,1026920232789541001),(908,15369732229),(909,136354073264332),(910,37783433305389451108917273),(913,8117414157133615865989),(914,7268841412844082880644),(937,10368223230032695795743),(940,1116993323170717828),(959,47522050972915565068371924547673440273),(960,56826646978078644729682147108987281412),(962,15238051037014466945046),(963,70427862038360383542329497),(965,905329640121639065),(991,16980385988),(1002,9445872513900143747292),(1012,562997785868541983),(1014,131947234009111),(1015,67),(1018,119998505561551667107905540),(1020,136349240836228),(1022,14905446628855839596585),(1023,9335137974922383736992),(1031,121504423985212),(1033,103366241026201),(1040,17614238560735380151456110419145769004),(1049,1724926490199908374),(1054,562997786539647001),(1056,9482594833921614225541),(1061,815239503753060485),(1063,76473782579684604398510133),(1064,14905446628856040955950),(1066,436899743067701256),(1067,104465887043734),(1068,25636610110),(1069,210015109963807),(1071,391851652166107144),(1072,3383639),(1073,3383607),(1075,3416445),(1076,563017030140919868),(1077,4612235516962065317968),(1078,563017030879158364),(1079,563017030409396301),(1082,194067963502614),(1083,188022327238678),(1084,2056412),(1085,140754468831452),(1086,11437373172956055117855),(1087,3383679),(1088,563003283896442909),(1089,14094508165),(1090,11363464594523139842073),(1093,118209782218905),(1094,194069641347094),(1095,3137889),(1096,60479649742910),(1097,16711999689),(1099,64987179143083960426365063),(1100,2548021),(1101,1085473625552068770),(1102,436893148682518559),(1103,3579028674008131797040),(1105,4612122918174146879519),(1108,3137857),(1109,139104932995273),(1113,9445872508951536042172),(1114,12617949331),(1115,9445872513898734166197),(1117,1802455),(1119,140754468380829),(1120,1139534415548391605),(1121,16980263069),(1122,12617965749),(1124,136905372737737),(1125,3416373),(1127,13758963869),(1128,1117025213370474697),(1130,68723839205407),(1131,633901773564567404400195633314),(1133,25636331582),(1134,950367834143244420),(1138,37783433305389451108974621),(1139,37783433282875301464145940),(1140,1711436584387518493),(1141,905311496300576913),(1142,122060220588185),(1146,16712081601),(1147,1044961022799585444),(1148,68725987049532),(1150,3137879),(1151,175926222913567),(1152,436893149219553288),(1153,125358420066436),(1154,436893149219569672),(1155,65894390187793823386845316),(1156,15302459539),(1157,76171182117838041390874757),(1158,1139514621721690274),(1159,3449129),(1160,9334867748498374451334),(1161,4612235510914415722556),(1162,14021128846212858257453),(1163,12282405028),(1164,9335097462319832735945),(1166,13134536697924198768681),(1167,67076719607870),(1170,120957151789188),(1171,208915598639164),(1172,562980193346830367),(1173,77380144655275139454468253),(1174,2398355985748044693540),(1175,2398355985748044693524),(1176,633901471333153050184327495884),(1177,4612235516959917514800),(1179,436899747228958742),(1180,11363649242107862130708),(1181,1261030437330010129),(1182,68725986730013),(1186,103366375415972),(1187,869298644079460514),(1189,12148162733),(1191,11363464594523139973161),(1193,25636094003),(1194,8412715214939755036824),(1195,87971199066245),(1200,63778253305456582278062212),(1201,1035950523265114246),(1202,1044961022799282309),(1203,126458468614348),(1204,1261048030589820950),(1205,563000535318757431),(1207,10920927384338228887560),(1208,1711436584052031539),(1210,16979828883),(1211,563017030140600349),(1212,1585320401323008073),(1213,9298023809293577765020),(1214,26296424243129542303277076),(1215,1802309),(1216,1761476),(1217,1441220604597764125),(1219,8412697195593711812805),(1220,9298023809294114586780),(1221,77378373754332164943773841),(1222,8486470663288422318214),(1223,136905372786913),(1224,12886466733),(1225,117657945956485),(1226,1013428127752904902),(1228,995348849801969686),(1229,14430027926),(1230,1117010917370028164),(1231,16711983305),(1232,77378373745326065200660625),(1233,8781695141208258961583),(1234,9445818456958974943392),(1235,995411522635882518),(1236,110511657263237),(1238,115459459588229),(1239,14765072517),(1240,16711999717),(1241,140754200436967),(1242,1153060607593291957),(1243,77380144655277889642840224),(1244,1040435979809603759),(1247,9445872513900143747260),(1248,1049447026616762533),(1250,1067447680156934276),(1252,77380144655275140729553056),(1253,1040432131183132807),(1254,963869838073323654),(1255,105565398671510),(1256,563000535318757407),(1257,9298023808193663434908),(1258,125906363785349),(1259,131403921899695),(1260,16980582641),(1261,117659959222405),(1263,1157548814124654728),(1264,4612077876679308206105),(1265,110513066672275),(1267,104465887043719),(1268,1482915),(1269,16980386002),(1270,1139516821281816738),(1271,1071984270167023814),(1272,210015110045727),(1273,1135033560404074557),(1274,10738671751),(1275,9482513769128321556613),(1276,1026940575902449864),(1277,68916889154720540321357977),(1279,12617998517),(1280,869296994543485073),(1281,4612122918174616682518),(1284,12885418039),(1285,1026920232789540996),(1286,1026932878649893029),(1287,210014103330847),(1288,8892375604550803300525),(1289,16643514423),(1290,1085497268072390820),(1291,16643530815),(1292,1116961433574932545),(1294,62871559003799854209179781),(1296,11437260579116945760281),(1297,139101174423733),(1298,139104932995301),(1299,1724912744223948822),(1300,720660063086321797),(1301,1761373),(1302,1121526065091354820),(1306,8486358058452854882472),(1307,14765711556),(1308,77380587570808584925880382),(1311,76473450488747290592059524),(1312,9150584977888808198276),(1313,108312969494662),(1317,1135030266031128732),(1318,136905171460325),(1319,194065480204296),(1320,436899743067717640),(1322,8892375605650314944687),(1323,9445602263833748308143),(1324,238052656554043),(1325,21542944830),(1326,140754200355045),(1327,1261090913690918937),(1328,968389382095954055),(1330,67074571878460),(1331,549474892828336157),(1334,118210789040263),(1335,436899747497435158),(1336,563003285842878486),(1337,1126026915805282482),(1338,108314513285254),(1340,188570606690326),(1341,9445818456959444811977),(1342,14765596805),(1343,1085494518957596873),(1344,70126147096801536703266948),(1345,110512261243030),(1347,10920927384338698674184),(1348,15369650377),(1349,1139548160517439645),(1350,9445872513899807908013),(1351,9445746397715132317841),(1352,118211594543254),(1353,3579082717203190243353),(1354,16980304077),(1355,16980304029),(1358,1720525),(1359,108312634007685),(1360,1441187619047546897),(1361,210015110045751),(1362,1396146124611641369),(1363,15101173956),(1364,14899929286),(1365,9445746396615688069265),(1366,2287643990609361059862),(1367,1261048029516054545),(1369,8892375592454497796232),(1370,1153060607593439420),(1371,1441220604597878813),(1372,15101214877),(1373,15369732297),(1374,968373436022988947),(1375,1802387),(1376,15369576595),(1377,87971199107081),(1379,1396151622304178198),(1381,16711999657),(1382,1040449724912705683),(1383,1396198901773951026),(1385,62871706577752443885592712),(1386,9445818463007429746864),(1387,11363464595622852796441),(1388,9150634525732254580777),(1389,8560329696078257004680),(1392,905311496300576903),(1395,70126184003803232857030790),(1396,108312164221061),(1397,123160269275341),(1398,22951944259),(1399,139104932995303),(1403,2072795),(1404,42540184495352216030265569345459986601),(1408,9335137998564367016093),(1409,1860034479021023257),(1410,16980386007),(1411,14161453220),(1412,15369691337),(1413,70126220951341722898841734),(1421,175926223011871),(1424,9150490364358582894632),(1426,139104932995241),(1428,128107199135909),(1431,9445872508950931742893),(1433,1085491218744877213),(1434,118208238657683),(1435,123708011389064),(1436,109963310866579),(1438,16980025501),(1439,8412706204991989809284),(1440,11363649245956354228265),(1441,1387177408666705956),(1444,8560226109437932413063),(1446,1819512527936544812),(1447,1396207697866973206),(1448,77380144857966263972266129),(1449,1085497268072390852),(1451,8892371089404626256068),(1452,76169742915970285777748092),(1453,8560329705973257527431),(1454,210023566729366),(1455,869295345343234198),(1457,9335137992515777699993),(1458,10738671639),(1462,869299743725289634),(1469,12282405014),(1470,140754200354985),(1473,9445818456959310102673),(1476,1085494517682479270),(1478,7121298999746992775313),(1479,9297920205609078169724),(1480,169876224393236),(1482,9445818456959310471328),(1484,77380587593326032367927453),(1488,139104932495412),(1489,136345280765975),(1490,1117003218775326857),(1493,132506789404744),(1495,77380144848956864553672879),(1496,11363433067675876753413),(1497,35738289143859),(1502,124807321936022),(1504,124809201172684),(1510,1116928445742751764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678112,get4 s2678112 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678112 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21401980c5054d 0x69c02f80590342 0x21637986330dd2 0xe841bc85d10dbd) (w 0x2404482896f070e 0x107c017825d010a 0x21fc37986750d5e 0xf92042c4e50dd2)) (q (w 0x974062c6df0ba2 0x1abc017887f083e 0x1dba07ac6f30dd2 0x3d427084a9012e) (w 0x46404284370876 0x20b43fb883f056a 0x25e14d81cd1012 0x1ff45a682891259))) (q (q (w 0xf0c24040f984ba 0xbc35486db0de2 0x15e433e80f906be 0x25c3b082f50d42) (w 0x21421b843b01ea 0x46441f87f7056a 0x20b40d3829b039a 0x1e942a280371012)) (q (w 0x19c07680f6805f 0x2160bb87490ede 0x10fc032897f1201 0xc9410880850e6e) (w 0x21640487a5099a 0x1abc43f841f0189 0x1ba41c383a1012f 0x139448089050de6)))) (q (q (q (w 0x1bcc04b86e8818b 0x3d633f8358812f 0x37c3b740f9883e 0x2d3407c86a710c2) (w 0x25c0c986a10cfa 0x68c06284370876 0x20fc41687a50352 0x9641f641a38fee)) (q (w 0x1bf41ff84e50d42 0x21fc48786ef03ea 0x6b635386ab0d5a 0x1a8433e8b4d01f1) (w 0x31421b843b012e 0x6b4062c4e7012f 0x20b441f87f70346 0x3f453c41a38f4a))) (q (q (w 0x6bc176867b0236 0x107c27380f906b2 0x1bbc07e819281f3 0x3e435386ad0342) (w 0x16450b803d0f96 0x20fc3fb81a300be 0x6a40a9403d8f4a 0x1ab40d6886110fe)) (q (w 0x31402cc0670d4e 0x21401e876080bf 0x149c01787b91012 0x7e412801f108a) (w 0x1f0c3e3805f0ea9 0x1fbc03380e701e6 0x18044d98544805f 0xbc07b403d803e))))) (q (q (q (q (w 0xbe3a3880700ce 0x283202fc5c5003d 0xab42de8479153a 0x270415740858566) (w 0x17ac23b847d0b7a 0xafc042c0850646 0x7c02f85450b8e 0x3e609c86a6818b)) (q (w 0x279c16381dd1221 0x1e4a07ec1cd0522 0x1034286411b8672 0x11f42da85bd1516) (w 0x54e26683251186 0xcb407e802f0235 0x3cc07b40fd8a8a 0x1d1c190802f0f26))) (q (q (w 0x46c01787968237 0x1d7c02c8096805f 0x39c3f9883b1056 0x19c31a80f704ba) (w 0xa4440387a30e8e 0x7340a980fd005e 0xcc3b6402f8a8a 0x1cd420782e900b3)) (q (w 0x20ac3db81a701ba 0x25e46185b502a6 0x162042c0850b8d 0x25c3db875f05ea) (w 0x31401780850f46 0x201c00f805f007a 0x18143f0402f807a 0x7c2e2802f003e)))) (q (q (q (w 0x7e2a2801f15de 0x11fc0ba402f8abe 0x9543dc403d803e 0xb743f181850582) (w 0xc3202cc7a50452 0x1e943f1876f0ea6 0xbc40480590e92 0x734460803d003e)) (q (w 0x130c2a2803d00b2 0xf60178809003e 0xbc01e86071089 0xcfc2fd401f803e) (w 0x42c16b402f8ba6 0x16603e8130807b 0x27ba02fc9d70b3d 0x28ac43640858b06))) (q (q (w 0x20ea04bc5570aa6 0x25c421883115de 0x18344234097907e 0xc2444d40c5904e) (w 0x15cc18e85f681bb 0x182c189874881cf 0x157c0e6883681ef 0x205a07ec4c31182)) (q (w 0x3f607e855f160a 0x3da08dc42b0b3d 0x3de07e855f0232 0x293a07ec4d5151d) (w 0x128426b415380ce 0x2b5a0bac48f091a 0x62406041938606 0x11e424d84d08347)))))) (q (q (q (q (q (w 0xc044a741a988fa 0x6e625583e6835b 0x11c414c810d0199 0x8062de848883db) (w 0x145a108c2f50065 0xbdc01942298a56 0x9ae00e879884ab 0x9be3c185310f11)) (q (w 0x171a160c9e90ee5 0x2852137c78d04de 0x3458542ed8ad6 0x1452006c19d0332) (w 0x123217fc19d032e 0x11a408588ed12c6 0x65c29f88f68627 0x1a344744321833a))) (q (q (w 0x1dcc18c8460865f 0xd4e1968472867f 0x2aa21bdc4c508f9 0x12ec27a438789aa) (w 0x131445d43a389a6 0xa444a382ac8787 0xdbc2be8374878b 0xdf41c0847887a3)) (q (w 0x184c22e8aaa87db 0xffe59482b287ef 0x232c43389711681 0x103e15b81f4881b) (w 0x1092230c3b30109 0x8961068225045e 0x2a02117c02b08f9 0x109c05c44258722)))) (q (q (q (w 0x144a05cc17d0186 0x109454444738ada 0x8c4ef822e884b 0x126e21b868a8927) (w 0x1286234802b08f1 0x134e5af82970431 0x123424c8429048d 0x122226bc4690d6a)) (q (w 0x123a286c51f085e 0x782247c42b085e 0xadc4b7404b8096 0x2e400441e180ce) (w 0x2205cc4cb097e 0x265215bc4cb097e 0x13045ca45458766 0x35c18182a68aaf))) (q (q (w 0x53624f814c854f 0x8a22adc46d08f1 0x12fc23b422989fa 0xa1c06b892e8ae3) (w 0x1a9c43f8aa28aef 0x15e617e833906b2 0x162641c898f108d 0x13bc54f45ad8abe)) (q (w 0x17122d7c47708f2 0x224c41c40c5818a 0x17064d888388b63 0x23722e5cacb1071) (w 0x27d409a8477004a 0x17460bd84c506f6 0xf540648b29055d 0x4bc4fa813506fa))))) (q (q (q (q (w 0x13be23b847909de 0xabc4fa89c10dfd 0x16f423683811296 0x2c1c2d744ef89de) (w 0x171c249c4ef0926 0x12ec23b44ef8b8a 0x178e082848c8b5f 0x17be1f483f109a1)) (q (w 0x180e48383a70011 0x2c21cbc397154d 0x6144ab425384a6 0xb6e16d834e8c0b) (w 0x2352305c2fd13a1 0x6145c1461b84c2 0x18a65d087ba8c3f 0x260231ac60f1365))) (q (q (w 0x23d43db4639870a 0x20cc42c46438f72 0x135c06485be8c8b 0x11a423b8479093a) (w 0x15b45a940c989fa 0x14064449d848e 0x94e21982528193 0x2baa219c07d12c1)) (q (w 0x14a423044d787d2 0x13c627885fa88c3 0x1232326c43709b9 0x434165465b8772) (w 0x182417346638532 0x1cc1d583da85cf 0xa043098b5087b7 0x60c14080c28ccb)))) (q (q (q (w 0x19a630985568ccf 0x2a820bfc17f09e5 0x3a431044f38672 0xec45ad466f81c6) (w 0x268c12882ce8763 0x1afc2df425183ba 0x19c614884fd08da 0x6ec28a82330561)) (q (w 0x13f40ee82190377 0x19ce33880110522 0x4e48c85d50025 0x16fc009841b08ed) (w 0x94408680cb0776 0x148421581bb0432 0x4433886730a46 0x2e14884fd0016))) (q (q (w 0x363c483210019 0x11ac1238473001d 0x13416782e30b7e 0x864148851d0776) (w 0x3427e8a551422 0x6f43fc40138b06 0x25941be41bb83be 0x170c0dd42cf8a2e)) (q (w 0x148c0ef82cf0b1e 0x3427e800b0026 0x77c1678a430a26 0x2c27e80130a46) (w 0x6f41674013801a 0x148428f81df06fe 0x6ee006800b09fa 0xb8e16781bd0d95))))))) (q (q (q (q (q (q (w 0x148c02682510bb5 0xa4427e82e303be 0x360dd800d0016 0x1362c785c30ff1) (w 0xec41ca83910a26 0x13f40dd800d0026 0x13428f400d8016 0x6f4521837f0a26)) (q (w 0x13f400582cf05c6 0x163c2e1878c8017 0x6643c482ff0a42 0x2d6a005c4fd0016) (w 0x13f4006800b0772 0x14ac29488448017 0x41c4e5400b8016 0x4e1238512801b))) (q (q (w 0x15f2026c46b08f1 0x9844c14199852e 0xe3422783e08377 0x3f60c480fc84a3) (w 0xb3e26781cf0c41 0x65c2b5853f0a29 0x20820cec789033a 0xfec27084e50956)) (q (w 0x216411f821485c7 0x12ec260871a85ff 0xc861908788871b 0x1c8a003c20f000d) (w 0x14a404243b182ee 0xee623885e2810b 0x143220dc60911ad 0x15541c144718766)))) (q (q (q (w 0xa8e30482a28707 0x1fd2239c3a10935 0x2bb406f449b95da 0xc2c0a3834881bf) (w 0xa640a241478bb2 0xd2610689d2828b 0x14364f888a91635 0x221228acb6d058d)) (q (w 0x42436845178606 0x296c58d451d820a 0x84c141451f867a 0x2c41c4213841e) (w 0x148659c8b8e8507 0x191c32886f30335 0x15f603e8b588a47 0x10f41e3c103078d))) (q (q (w 0x172c424443d8f9a 0xb7c1a482188b1f 0xa5431588b51296 0xcd43b845bf88da) (w 0x11e41ea8b288b87 0xab415985bd0b8e 0x1714097813106d2 0x16c459443d59092)) (q (w 0xab415985bd0b8e 0x16c642485c506d2 0x1b221e3c3c70f99 0x172e4f189a913ea) (w 0x24242de870b0d91 0x27d441c89b10e2a 0x172e2e58849026a 0x1b222d8c58f0b62))))) (q (q (q (q (w 0x1b222ecc07500d2 0x282a2edc109020a 0x26c42f1c9030b7a 0x11ac2d7462b9126) (w 0x209c2c488488b5f 0x92c29081348ce3 0x278c2be45218b96 0x17622bec1311506)) (q (w 0xd6439c82e9116a 0x57c2df45cb9542 0xffa2dfcabf116a 0x22ec2e3846902be) (w 0x17640c881391032 0x21242e586a70b7e 0x136c3c78351066e 0x1dc42be85210ce2))) (q (q (w 0xf543f281310f4e 0x2ce45c781308273 0x4c41418714866f 0xcdc09c87cd0522) (w 0x1a6442441398afa 0x2c420380bd0426 0xd2419581a9146a 0x17bc2d8819112f6)) (q (w 0x290c013822f02be 0x275415682af1296 0xf1c1488103020e 0x19c426d87cd087a) (w 0x6a629081390252 0x80405e869908bd 0x2c424c8227077a 0xd242f78a4b0656)))) (q (q (q (w 0xabc0af82930322 0x102c015802914ea 0x11a408485db0726 0x19c426d88bb1302) (w 0x80629081390252 0x8044ed862b1071 0x6a415a81391092 0x2c1a09cc58f0b62)) (q (w 0x2b820d4c70b0046 0xa4416542018212 0x89e03388548427 0xa0e09084b9024d) (w 0xcae11a84130ab1 0x11f219bc18311d5 0x9e422643498732 0x1ecc4c787b684f3))) (q (q (w 0xf1e21589308733 0x240a1eac60d0b89 0x1abc279440b88d2 0x8c47b44138e5a) (w 0x1cb221ec5b91502 0x11361f2865714b2 0xbec12e838b0ac9 0x107c45482fe8717)) (q (w 0x1ab4377819a88bf 0x104c551419b8d4e 0x12e634c81148827 0x190c31485dd0f66) (w 0x223427043998732 0x148619c835889e7 0x10de21b83a11209 0xff42f0444d889a)))))) (q (q (q (q (q (w 0x27121fec4b109ba 0x13140bf4235846a 0xe661cc87b882ff 0x183c1b780dd06e5) (w 0xc644ff889a81bb 0x15f62e688e48acb 0x2be22c7c9470731 0xc641cc45b188ae)) (q (w 0xd2c4dc88388b7f 0x1f343c783c50522 0x17662e188188b97 0x722e1c5c30b95) (w 0x16b441385c30b82 0x4e43d3874b1092 0x29e443b84408b5b 0x55c00d808e8883))) (q (q (w 0x13041a4401b8446 0x55e084865a811f 0x200a111c1291095 0x20d21a4c8070c6a) (w 0xd261a484a31126 0x171414883690559 0xc642b283748b83 0x205419a876c8633)) (q (w 0x172e49e875e8b87 0x145a183c3071549 0x176e14380d71722 0x169e49b85a7123d) (w 0xa9a2f0c6111045 0xd24422432f865e 0x2cd410086ca8c1b 0xeac1eb46299352)))) (q (q (q (w 0x196e53a89808c87 0x1562339c4c5157d 0xe9c1c346798822 0x19fe4e48398870f) (w 0xe620d1c2810345 0x18244da46418c82 0x11ec0b786768d17 0x59c2da84a705ca)) (q (w 0xb961a2865682df 0x11dc55f822f0701 0x19de09c874a894f 0xd1a193c3fb064d) (w 0x162a1a3c6270d46 0x15ec114468d8c1e 0x8a60df852b09fa 0x15620f885100a9))) (q (q (w 0x28b22bdc2550e75 0x1c64485839b0822 0xb3a208c52b09fa 0x2ba44c0469388ce) (w 0x1a8e44989b10816 0x282a17dc2fb0d01 0xa4448b84c5045e 0x1a9625081128d03)) (q (w 0x279c4c889891189 0x1f844f8876c8d67 0xca435ac7270c22 0x1ade30887e105ee) (w 0x1adc254840d0d69 0xca4254840c8d6b 0xbdc35a87a28653 0x157c2c486110fc2))))) (q (q (q (q (w 0x2dea206c82b0732 0x124c36589170d4a 0x24242e285c70d66 0x1e242af86110d02) (w 0x2b2c4d8840d1126 0x170409a440d8f92 0x1c54449801f0972 0xa445bd810b102a)) (q (w 0xd2c4dc44938e8e 0x1e8c00e88228697 0xd2c1e244938926 0x7a1e2c2910f12) (w 0xba428644b99126 0x12e442388c50eda 0xf1624983c50fc2 0x117c43784ab0899))) (q (q (w 0xb1a226c5cd11f2 0x193c0e386ad06a6 0x201c3f6896903c2 0xd4e423882b1126) (w 0x29c4437823b06f1 0x17340f0840f10be 0x1f8430687ed00ce 0x69c41d882306a6)) (q (w 0x1f2420683c50732 0x12e442387a31056 0x26ba1a9c9b11596 0x4d4365870b134e) (w 0xaec0bc80e10206 0xe64411893d0ebe 0x3425c8847078a 0x964171400d8e8e)))) (q (q (q (w 0x966198835f04ba 0x201c19486a90dd6 0x1f8417b876d1126 0x208c4158353001a) (w 0xe643d1883b0fe6 0x211c3e4840d078a 0x364d88acb0972 0x1bbc35482590ed9)) (q (w 0xbdc14f86911196 0x1e8c41d87f30fc2 0x6b41714259908e 0x8ec46586f31686) (w 0x78420786490ca2 0x1fcc3b680ed12d2 0x1e8c03381a71076 0x5e44d6890283c3))) (q (q (w 0x7843a385cb0b7a 0x69c449880704b2 0x12e442387a31056 0xe64411800d050a) (w 0x2b2c3e4840d078a 0x18e448e400d9362 0x3440a85e50b4a 0x1c8434786f905ee)) (q (w 0x1f241e283990c66 0x20ac2068acb0f46 0x42c35141e19362 0x11dc25481e08477) (w 0xbdc14285bd1682 0x1f2420683c50732 0x26c44158acb0f46 0x192452f874683c3)))))))) (q (q (q (q (q (q (q (w 0x11a419487870a36 0x1f8442382f70b8e 0x205441581e10f46 0xf141cc8847001a) (w 0x26c456587c9081a 0x224c40341e18fc2 0x8ec3e441e183c2 0x19c0f9828c8477)) (q (w 0x201c234823b0e8e 0x20ac3f081e11126 0x10341e283990f46 0x20544d88acb0f92) (w 0x25dc3af41e1801a 0x2b62348a91015a 0x2b4070815309c1 0x1d1c2e684770952))) (q (q (w 0x11a401a823b108e 0xf141cc87a31046 0x26c456587c9081a 0x784306800d102a) (w 0x2b600e8398801b 0x320a9c9691015 0xadc23b400d8d32 0x7ce11f838283c3)) (q (w 0x156211dc57b0e95 0xa5415842598466 0x28a40348380850b 0x27dc1cc412d825a) (w 0xa7e0f08902851b 0xac625585cf1225 0xb8e2e385310bc1 0xcc63a1898f0e8d)))) (q (q (q (w 0xd4e1718a090019 0x208a0f4c28703d1 0x17ac1ff435f8d32 0x7a43968aa286f3) (w 0x31400681e985ee 0xd4e1a9835f0abe 0xd7c1a9898f0f45 0x13bc1cc43539596)) (q (w 0x9bc198835f06a6 0x263c3f043319596 0xb8e171835f0662 0x1f82198c65b0731) (w 0x18d43b643538d32 0x1714420862a86bf 0x1d7c07082ba878b 0xe641438881057a))) (q (q (w 0xd0c31a8acb078a 0xb8c42d872d0d3a 0x247a1afc35f001a 0xd7c42343c58686) (w 0x170a1afc0350c6a 0x341a9835f0c6a 0xab42de83fe86a7 0x18d43a3435f862e)) (q (w 0x8a21a9c3530e7e 0x11ac2b84229841a 0x7a619c81e8881b 0x32156c2ad0731) (w 0x452207c3530672 0xd4c1a882e309b6 0x3845a742e38bba 0xb8a249c48d0a4a))))) (q (q (q (q (w 0xaa42fa42e38d32 0x175425e846b14e6 0x12e6577882a8553 0x13be4d882e3105e) (w 0x2b1c0708a291205 0x1cb439c869d02ee 0x1dc41058a0f04c2 0x15fc2c1848508de)) (q (w 0xd4c29787630a02 0x69c0068287081e 0x1e9c27781390732 0x124a105c2e31596) (w 0xe141d9891d0d2a 0x16e427d8981053e 0x14c4280820b05c2 0x103c1a9852f0ec6))) (q (q (w 0xe640d3800d050e 0x2b2c3d384ef0272 0x11a414f420b85c6 0xd4c29787630a02) (w 0x69c0068287081e 0xb8c56587a709de 0x4e41cc820b07d2 0xb8c00685d905c6)) (q (w 0xa72105c2e3108e 0x1a9c1ae8257017a 0x108c21883390a06 0xecc5488aa901c2) (w 0xa425e8987004a 0x260445d8a951206 0x34565835308d2 0x82c57784ef0a02)))) (q (q (q (w 0xa7400f8814853b 0x1404565820b15de 0x444548420b89de 0xb8c145874a8223) (w 0x1412105c8930416 0x241cf428b8886 0x11dc1178b068013 0x11cc36186fa853b)) (q (w 0x1d7c25a8a7110de 0xd042e6883b1056 0x1d7a14fc8070c8a 0xce439686af156e) (w 0x26c414e85e285c3 0xb8e44983991596 0x25ac17e885b0e99 0x263c00687e105c2))) (q (q (w 0x131425484db018a 0x2032170c6110986 0x1fbc14f426b84d6 0x208c006820b01e6) (w 0x26c401a8acb0b5a 0xa7e2e3835f0c6a 0xd0617086351045 0xa7c1a0801d0f45)) (q (w 0x2b2c10586351362 0xde430b401d85c2 0x14c42e2801d05c2 0x11a4135429f8b8e) (w 0x82c30b829f003e 0xb8c00e82e11596 0x14c42e289b11126 0x123a00ec3990b8e)))))) (q (q (q (q (q (w 0x22025c3b30096 0x12b45374009801e 0x173419c834c84d7 0x5560aa84e0853f) (w 0x2052170c2f50aed 0x7414d802d1176 0x1334577820b0232 0x1e8c0758172805b)) (q (w 0xa1c105875f0eda 0x2b2c577800d003a 0xce4170402d805a 0xb86552876882e7) (w 0xb601689b10971 0x432a81410e39 0x3ac07280ef0032 0x49c090815d02b6))) (q (q (w 0x12d4348864f0c62 0xa1c3f785170606 0x82c00e80d7001a 0x130412389868003) (w 0x224c45d84790976 0x263c40a84690a8a 0x1a2443182e08033 0xa1c01680c50a2e)) (q (w 0x64105801d001a 0x18d40b987e48033 0x7400c8001108e 0x6016820b001a) (w 0x14001811103c1 0x82c08c800d056a 0x218c552401988d2 0x3be09080e58c8e)))) (q (q (q (w 0x6423488931205 0x162c56582288223 0x14ac526869908e2 0x11a400c811109fa) (w 0x1d8c016801d0536 0xc1c3b24111805a 0x444105800d003a 0x22ec254896a8283)) (q (w 0x340a082f702bb 0x44600e80010222 0x224c3af80191205 0x1a3200cc63508d2) (w 0x2974208804b0452 0xad427e852b149a 0xb400e829b001a 0x44400c8acb0c6a))) (q (q (w 0xc1c3b340018002 0xb440c800d003a 0x54a000c0010416 0x2df43d3877101ca) (w 0x211c07887e50c1e 0x3cc449802d003a 0x6006820b0002 0x171c29883070ed9)) (q (w 0x4006820b003a 0x362e689328003 0x29f200cc39315cd 0xc5c1cc401d899a) (w 0x12e22582a2805b 0xe62072c68308e9 0x43cf40f19026 0xa0456941118f4a))))) (q (q (q (q (w 0x364091414182fa 0xf3c1b7405d80ba 0x22640c9412386e6 0x151c30b41539442) (w 0x64e42b839882e7 0x282a0f0c2950731 0xa7458385c70a1e 0xe6423b85bd08fa)) (q (w 0x39e30480e68417 0xe620d8c1b10731 0xabc1cc42298556 0xa8e1848398852b) (w 0xe62155c3150731 0x6d41cc42af8566 0xa461488398836b 0xe62149c2930731))) (q (q (w 0x6f41cc42b38622 0x6fe14d81be837b 0x7120e1c29b0385 0xc941cc41c58536) (w 0xb8e191839885c3 0xe62184c9450731 0x252c1cc4311922e 0xc5e4868398862b)) (q (w 0xe62124c2490731 0x27341cc43239316 0xd065118398864b 0xe621a6c9e30731) (w 0x29d41cc41e383c6 0xd7e45b839886a7 0x2a021b7cabd0731 0x2cbc1cc43798536)))) (q (q (q (w 0x6de0db8398873f 0xe621e7c8bf0731 0x1e2c1cc440f9672 0x110e4fd83988823) (w 0xe62237cb7b0731 0x22d41cc40ff81fe 0x121659e839888e3 0xafa1cac3950731)) (q (w 0xf241cc42bf8536 0x73614d81cc8793 0xe621ffc3ff0731 0x273c1cc400b8016) (w 0x84e1098398891f 0x10f209cc1390731 0x6a41cc443d8536 0x124e2e083988353))) (q (q (w 0xe6225cc6770731 0x3741cc43198632 0xa16142839881bb 0xe62111c2230731) (w 0x1a2c1cc44c58aca 0xa6e14d842489df 0xe62154c2a90731 0xa741cc44258bc6)) (q (w 0xe6606c8bb0853b 0x52a27dc0011021 0xbbc17d414b893e 0x127e26a838c85f7) (w 0x126624c84070e35 0x1aac430864b0d25 0x139c5a645018d4e 0x19f4362850106b2))))))) (q (q (q (q (q (q (w 0x292256c4b3095a 0x19ec0e7862101aa 0x107c2678333169a 0x66c291835909ce) (w 0xfec1f240d5895a 0x148c43f86f30d42 0x107c27386470ca2 0x29606780a486b3)) (q (w 0x20fc2808359059d 0x54a067c0a50fee 0x54e3b788490686 0x130425d83870391) (w 0xe1c1c643599176 0xd6645d83591192 0xe3c2b6853f0a25 0x48e3048122870f))) (q (q (w 0x205a1c7c3ff0b8d 0x14241f043e589f6 0x27443b744ad8a7e 0x130629c87608967) (w 0xf842968543106d 0xe4456083210866 0xf74296883687c3 0x101c4cf80090842)) (q (w 0x11ac21983e11576 0x2a2456083910642 0x2f042b5801287bb 0x11ac54443e189a2) (w 0x115c22283e10867 0x14fc1c883d7080e 0x133e30985b0880f 0x133c21ec43d1511)))) (q (q (q (w 0x133e389853f0722 0x10f61c8807f0879 0x167439085610bcd 0x6fc15381f90c66) (w 0x10ac26786e50fc6 0xefc1e9843d0bde 0x12a429f839115ce 0xf743a48b09080e)) (q (w 0x7e6424819f0ec2 0xea41c688f91049 0x12a4424830303f2 0x7e61fa8761080e) (w 0x173439386f50edd 0xc0c06b84a90c5a 0x21242f784cf0fc6 0x7e41b88519077e))) (q (q (w 0xf741c887490ec2 0x16620fccb09080e 0x23242f7856b0c02 0x2b9c1df83d30856) (w 0x101c58481f90002 0x13420fcc53f0722 0x16e403983870e26 0x13454483f50536)) (q (w 0x14fc1c881f90006 0x3a026c39108fa 0xe041c380731566 0x2afc2dc846b06f2) (w 0xe4419084750e32 0x11141ed41f98a7e 0x11b400483790702 0xa6e29f83910642))))) (q (q (q (q (w 0x3e00784450c85 0x132c25f829b1511 0x12b214dc04d03f2 0x7e425f829b087a) (w 0x13629f8391009a 0x24007839507dd 0x233c544840d0b72 0x1342ad853f0642)) (q (w 0x115c1f041f98722 0xfbc1c083d708ea 0x14fc190837f07d6 0x7e60fc83910ab6) (w 0x3e007844f0a0d 0xa6e1ca85b91105 0xa6c1c8800f03f1 0x3e219853f009a))) (q (q (w 0x26236846b0011 0x1362f58baf062d 0x7e6430887f0929 0x20da14dc00f1089) (w 0x20da153c7cb0016 0x73c0d542d785ae 0x132c0ca41ab8506 0x1d240008744832b)) (q (w 0xc860a4836c8507 0x259a1b8c575102d 0x20da1bcc71b0002 0x28fc2f8437f839a) (w 0x6d41574387937e 0x8405582188723 0x1c9424740ab87d2 0x8be188822f08fa)))) (q (q (q (w 0x7e0408083003d 0x152075c0eb01dd 0x44202ac4df035e 0x28c0b840ef964a) (w 0x5c651385fa8147 0xdf428e83af1335 0x10441a6888306b2 0x6be23489810582)) (q (w 0xa3459b85c51049 0x260423489030e16 0xdba0d7c3e5035e 0xdf401682a30296) (w 0x260445d82c106a6 0x4c4022899a86a7 0xe6c0d740458212 0xf944c0804506a6))) (q (q (w 0xdf628483d8835f 0xab2103c2070221 0x78414a43958b7e 0xc66304831883c3) (w 0xea63e483c50ed9 0xcc20dec1bd055d 0x4e42df83af808a 0x1160228352877f)) (q (w 0x1f2c124c10b0491 0x1c5c43f876f10b6 0x163c3b084b50bca 0x17343c682e9005a) (w 0xefc0d783e5075e 0x4243fc41af87ca 0xa344c04353820a 0xf940d780450b8a)))))) (q (q (q (q (q (w 0x6be2db82ac808b 0x5360b0814d0885 0x58609c80351089 0x1d7c2e684b50751) (w 0x16f41c7428d9046 0x440e438f855a 0xa340b043a9904a 0xefe14882ac82c3)) (q (w 0x27d4365416182c2 0x11c40bc839107a7 0xabc013814c8723 0x6f41e9402782f2) (w 0x11c41498391004e 0x5360b08179055a 0x27d409783250559 0x5340c3804508fe))) (q (q (w 0x4d401186ca829b 0xcd43e0416193ea 0x12d41e241bd8ed2 0x17343e5876f0ec2) (w 0x3c40bc81bd0723 0x169a078c291008a 0x1f2c412876f01f6 0x17cc1b684a9065a)) (q (w 0x226c07881390c12 0x65c0d782930522 0xab4022814d055e 0x6f402240f1871e) (w 0xa4c0138390837b 0x6dc23882ad07ba 0x53407884a3037a 0x220c1c34027877e)))) (q (q (q (w 0xa4c1a7862308a2 0xd041ca836d0b7a 0x9c09c8609098a 0xabc0cb81af01e2) (w 0xa4c1564027829a 0x9c0c3861307a2 0x45a013c2af029a 0x4bc022847f069a)) (q (w 0x3c60c3824b13ea 0x2a7412384490859 0x16bc14a81c108f2 0x2804191824f0c0a) (w 0xc9400880cb0b1e 0xb4022847f022e 0x27d401382a30556 0x222008c187025e))) (q (q (w 0x61c59b81a913ea 0x4607880110197 0x722065c0f10195 0x24941cb84ed0156) (w 0x16bc03a8069084a 0x184c3c480cb166e 0xaac016801106ce 0x3c40c380270546)) (q (w 0x11fc20781168023 0x61c4fa812f008a 0x2092008c0f10022 0x16fc09c802d0722) (w 0x1162e28011004e 0xe42055c0110379 0x4e4016828d0c1e 0x11400880270b7e))))) (q (q (q (q (w 0x12a410540118156 0x2ae24980dc808b 0x11625a80450ec1 0x9c2df85cd0271) (w 0x6dc02282e910d2 0x9c01685bf0272 0xda40818160808b 0xc442e281930156)) (q (w 0x9c15582c116da 0x11441240278022 0x88c59b4027804e 0x3fc08181070d96) (w 0x9c00881870582 0x460138187025e 0x2c2013c06f0221 0x9d400380c3084e))) (q (q (w 0x1e03a8183041a 0x2602022c0011071 0x23d441a406f8736 0x15bc2cf40ab8002) (w 0x32e10181108163 0x3760ab80ab106d 0x17ca078c277046d 0x2a3208bc2d30dc2)) (q (w 0x1c941bd414d8ae6 0x560818107002a 0xfb43c680010d99 0x64e2a5811082c3) (w 0xef20d7c4230931 0x67420d41b78002 0x51e10b8146833b 0x68a0dec011091d)))) (q (q (q (w 0xcfc26241a388ba 0x80e1f4849c8393 0x14520a0c4550281 0x65c253420b8522) (w 0xc601884d2832f 0x1a10bc5530acd 0x155436140078006 0x91e19c84408447)) (q (w 0x8ba05cc0910171 0x140b1422f8022 0x4b60bb812c800b 0x442026c5ed0099) (w 0x9c408841638a92 0x9c613981108497 0x4420d9c1b30221 0x99c08841b18362))) (q (q (w 0x9ce13d811084cf 0x44213ac27d0221 0x150408842778a9a 0x9f629a811084f7) (w 0x442146c53b0221 0x9a4088427f84fe 0x206040811084d3 0x442043c0870221)) (q (w 0x1dc088407b80f6 0x1ae035811080ef 0x442039c0730221 0x74408841b5836a) (w 0x74e0e9811083a3 0x4420eac1d50221 0x1fc08841d983b2 0x7ee0fd811080ff))))))))) (q (q (q (q (q (q (q (q (w 0x4420ebc1d70221 0x7f408841ff83fe 0x446102811083fb 0x792057c1e7015d) (w 0x79c0e041e583ce 0x6fe0f381be8383 0x153a0e1c1e70385 0x79c044420583ce)) (q (w 0x58e0b185c68113 0x7d40f8891503dd 0x95c543827483cf 0xb1c0d98b6c83df) (w 0x2ac3ed41f18196 0x9a410c41f58002 0x149c45942a384e2 0x6600180188583))) (q (q (w 0xc8e043819307bd 0x954192ca971091 0x30c01f80be867f 0xd0601b8816807f) (w 0x4ba1a6c07b166d 0x50c0b0434f8206 0x50e0ee81df0432 0xb2c19685bb0bf9)) (q (w 0x7643c280e1059a 0x5820efc87f10c2 0x222a1b3c135004e 0x6cc0fe436982f2) (w 0xe3e03d8130870f 0xe560eb810f0599 0x17ea099c0810265 0xa840ad85a902d6)))) (q (q (q (w 0x5ae15b8a7c82b7 0x41e083810302c1 0x5820f2c63b03c9 0x171a150c07f00e6) (w 0x10c0b0427784ee 0xc4215bc5bd08da 0x11a406e4397836a 0x86414b81f081bb)) (q (w 0x32c1258267038a 0x7c614681d90222 0x1ac408882970545 0xa360da82ae8497) (w 0x171c18882b71651 0x13c5368160852f 0xabe2508310809f 0x260215bc4691319))) (q (q (w 0x6640884025804a 0x81a0ccc2cd0596 0x224098427184e2 0x5841a781030306) (w 0xe6e13e81108113 0x24c00343bd83b2 0x24e59481fc800f 0x1ec0fd81e102c1)) (q (w 0x66406541e1804e 0x118415480128197 0x15ac17684fd0a52 0x46e210811a8027) (w 0x46c22582650921 0x163c0e8820a8333 0xc7419041fb8556 0xa6014816e8417))))) (q (q (q (q (w 0x16642cf8ad90545 0x46e08d848882df 0xde2053c0a70f01 0x12ec1bc42658aae) (w 0x13dc2ab84f5088e 0xd341b342a3830e 0x992154c187069e 0x2db2132c9a50746)) (q (w 0x7ec1b683090362 0x1ec0b0431d84ea 0xd9e14c834d804e 0x84a184c1b10611) (w 0xc22087c1d7021e 0x6c413842e385c6 0x9c60bd81348363 0x442139c2731719))) (q (q (w 0xc2613e826903aa 0xeba0d6c2870359 0x1a121d7c8bb0bd6 0x12f41bc406380c6) (w 0xf162348a9c877f 0x9460c9808704a1 0xd321e8c3ad16ad 0x9f40ec824b0cc6)) (q (w 0xf4e0e889ec8497 0xdaa1ebc27f0779 0x8fc1a343db82f2 0x92e137824a847f) (w 0x16cc2c3840506f1 0x13021a3c5a30b36 0x9543b743dd952e 0x1c6a1f5c84907c3)))) (q (q (q (w 0x1daa101c4610406 0xf861f0800104aa 0x156357865100a9 0xf761f083dd1091) (w 0x2ba1f0c2110ed5 0x147c3b742438486 0x2f321f6c5cd05ee 0x1d843a480d705ea)) (q (w 0x1f542b5834687df 0x35c075876e868f 0x99c52b40eb8ec2 0x9ec2ea834684cf) (w 0x149c17382750faa 0x1fc590434784de 0x9bc0ec81f10cc6 0x1d24183876e87eb))) (q (q (w 0x5160a28602880b 0x15a2203c3070f95 0x604132440f84de 0x104603d83528303) (w 0x2a4424584a50e35 0x416082834c8837 0xb4a132c61304c9 0xd1c13d856b15aa)) (q (w 0x9ee1a8852704ea 0x9bc16683d306d9 0x15cc0cc82d2868f 0x9d41a38b6d01ce) (w 0x9bc23483510a4e 0xb4c2f6804a8333 0x7440fe802b146e 0x267403b827513da)))))) (q (q (q (q (q (w 0xe1a025c26f0332 0x12c1b68b6d058a 0x9d40cc899d00ee 0x63413783510a4e) (w 0x2122025c26f0ffe 0x3ac3e5804b127a 0x21143a48761104a 0xde203bca970097)) (q (w 0x19ea075c4cb097e 0x21220ccc2f10602 0x8da0fec077080a 0xc40b080990366) (w 0xb3416481d10532 0x47c070830f072a 0xba42b086f30ca2 0x173447c886b09ca))) (q (q (w 0x1cdc09d843f04ea 0xc3c13940319012 0x3c1fa88368133 0xba404c80310367) (w 0x2d2018ca2b11f2 0x18dc0cc801b0142 0x4ec21f8aaf0cde 0x1cdc3fb883f1012)) (q (w 0x26401881b301b2 0xba437986510c7a 0x28ac47c84e110da 0x290200dc5cd0ede) (w 0x11a41f484d702d6 0xfc41d3837c8063 0x2660b5807f0726 0x21240fe801b0f95)))) (q (q (q (w 0x1d24422804b00ee 0x2a4c3b7401b904a 0x1de3f1804b9456 0x49c11e80e300c5) (w 0x1abc328835d0242 0x138417981550de6 0x28ac3b78033067a 0x492050c8090fee)) (q (w 0x8f4031867b0cde 0x1bcc357865111fe 0x138417982eb02aa 0x3443b78033067a) (w 0x20fc51580a101b2 0x202441287e30fee 0x1f8a031c7490036 0x233c0a240a18a72))) (q (q (w 0x29844ce8161091a 0x11a404c80770f96 0x18c13780a10ec2 0x6c4128749108a) (w 0x28ac11388088037 0x35c412801b00c7 0x2a4416940778e92 0x26623480e11176)) (q (w 0x17e41a284190705 0x138c2d4828912a6 0x21fc37980391272 0x192432386511196) (w 0xe614d882d1456 0x18439b845b0d3d 0x26401c811d00a6 0x35c412801b0ede))))) (q (q (q (q (w 0x21143b080770e92 0xe419788488073 0x1dc14d882d034e 0x6c41287490ec2) (w 0x209403187488073 0xf2c41b40638036 0xc7c5cc811704da 0x9bc3f184cd0a4e)) (q (w 0x10e41c1821480ef 0x24e44a984e3068a 0x1944465887f0de6 0xc0417886490c8e) (w 0x28ac0d385cd11ce 0x5ac0f681608133 0x29840188a910836 0x26408e403188d2))) (q (q (w 0xf6403c80530e6e 0x5ac1c983a7088a 0x1f2c01880e1133a 0x1dbc03b8849060e) (w 0x1d24031829b105a 0xe4422801b104a 0x18c19f876e80c7 0xe72031c039104a)) (q (w 0x2c0451b82210052 0x1334293831f0582 0xd1442c40298b1a 0x21fc4b4866f0332) (w 0x23e437986e90ca2 0x212403cc0d909c2 0x28ac404876f0052 0xa63f187f7107e)))) (q (q (q (w 0xe4c22283d1106d 0x1f2c018899d02d6 0x1dc424876f060e 0x23e2014c8250052) (w 0x3a402a403185ee 0x1562708a510de6 0x18c01488c307d5 0x20943a484690072)) (q (w 0x13e200dc8450036 0x3f41d1838d08a6 0xf0c00d40298312 0x18e13782188073) (w 0x19fa03bc26f0615 0x9bc4db409984de 0x38e13789ec8143 0x2682074c26f062d))) (q (q (w 0x9bc38640fd84de 0x49e13783808243 0x1ffa0a2c26f03c5 0x9bc495415584de) (w 0x6661378b6c82d7 0xb9a07fc26f01fd 0x9bc1f141b384de 0x7b613785e883c7)) (q (w 0xf2201dc26f0075 0x9bc06441fd84de 0x86613782788193 0x4b2110c26f0631) (w 0x9bc091412d84de 0x8de13785d08247 0x52026c26f0099 0x9bc117401584de))))))) (q (q (q (q (q (q (w 0x13e137804e845f 0x50a0f8c26f03e1 0x9bc0b7414384de 0x9b6137831c82df) (w 0x54a0fdc26f03f5 0x1d2400d87e301ee 0x54c0c0876082a7 0x6c3f188450c26)) (q (w 0x474014813a82a7 0x2114309876f02b6 0x18cc328874901ae 0x1c5c43f87210cb2) (w 0xc0c51585cd0bca 0x6c3f180f71092 0x54c3e5840f0ec2 0xa600d87e3108a))) (q (q (w 0xfc05f82530cc9 0xdcc0cc82310466 0x184c22e818901fa 0x6c1ac8028807f) (w 0x12ca00dc03907de 0x3240b040299456 0x220c1a982d68073 0x40438b40bf88d2)) (q (w 0x4ca064c84911d2 0x6bc55440fd8306 0xb4c2c183b30b42 0x149c13e82751176) (w 0x1d8406487e3108a 0x11a44fc40c9904a 0x232c0a886f08203 0xd0c55682bd0d2e)))) (q (q (q (w 0x3844c0876f070a 0x80c41681011522 0x21143b0846915ee 0x1bc01c4101850e) (w 0xe623481570406 0xe441681a70af9 0x209442287610036 0x3240808849050e)) (q (w 0xc4a037c7cb106e 0x26ba064c01b01ba 0x374044813101a6 0x23b408584691522) (w 0x324422824b0036 0x1be3f1806f0036 0x1f8c037818704c9 0x2122037c8450036))) (q (q (w 0x14e403740898af2 0x32658288250ec2 0xbd406480291091 0x6c05f876100de) (w 0x5d42dc8a7e8053 0xf61d6810b007a 0x5e409781050269 0x1be3f1801b0052)) (q (w 0xc8a05fca970051 0x2092064c445074e 0xf7403740dd87ba 0x2b0c0f3406f904a) (w 0x219c15e8b4301c2 0x1a7433a86330dee 0xd0c21f872d0e4e 0xa1c0d388a310b6))))) (q (q (q (q (w 0xe41b4882d0f96 0x5e441b883f1456 0x2fc424801b0052 0x1bc422876f0fc6) (w 0xe606e8809104a 0xe601c83c30051 0x2e2434e8acf02e9 0x24a442d81c70e5a)) (q (w 0xa1c1928343075a 0x1dbc014803d0f96 0x6c01c8837108a 0x1c1414587f88053) (w 0x2114299802907e6 0x20dc01c8acd075a 0xf843ae401b8036 0xe600088348053))) (q (q (w 0x6c0b1803d8036 0x4077883880df 0xf447a801a817f 0x89c03c876481bb) (w 0xf451589d90fca 0x1cfc03787dd0f9e 0x1be00d80dd0fa6 0x37403783d50fad)) (q (w 0x1dc2037c03d0036 0x15611380d100aa 0x1e600d89d90079 0x25c01887fb00a9) (w 0x1e44018a2b00ce 0x6c01e81630002 0x2c6c3b5403180de 0xbdc49387210d5e)))) (q (q (q (w 0x45158079018a 0xc6018806f0036 0x1bc01880790475 0x1c3c4e8873a80ab) (w 0x1d0c58283c30e96 0x28ac037803100aa 0x1562a385c68063 0xc6018801b007a)) (q (w 0xc26b80d3167d 0x11a418988ed1522 0x1be29e810b0002 0xa203cc1e91071) (w 0x25e23480011186 0x25c03780790f89 0x58c0fa84db0002 0x41ea881c80df))) (q (q (w 0xf4018805500de 0xc61b8801b8036 0x6c40b837f1091 0x156286876e807b) (w 0xfa01ec3ed0079 0x149c1a3403f8502 0x51c031406f84ea 0x774330834a80f3)) (q (w 0x1d2204bc0770b0a 0x734424876f080e 0x31641b801b102e 0x1c1c24d88fd09e1) (w 0x47c33e86c501b2 0x1c5c32386e907fa 0x1734126847314e2 0x3140ec83bd00a6)))))) (q (q (q (q (q (w 0x20fc3fb827504fa 0x1d2407687e3108a 0x73442488090ede 0x34600d8817106e) (w 0x218443b83990341 0x25a432486471196 0x3b43fb880901a2 0x6c40b876f0e92)) (q (w 0x31c116816681a3 0xb2c07580770332 0xa643b0834b058e 0x7fc03f8b21127a) (w 0x3140ec83bd1712 0x9d441b81cd1092 0x205c3f188450326 0x88a03bc0d10036))) (q (q (w 0x1fe43f81f905fe 0x1e2063c6470a46 0x254195859d0b0a 0x50420a80c30e36) (w 0xf9c22d828102fa 0x24ec0d580530e6e 0x20b443780c7024a 0x24f45388761001e)) (q (w 0x2eac42480c50b9a 0xf0403b8837039a 0x211441f87f701a2 0x205c3b780ed0fc6) (w 0x4fa03bc7490036 0x1c0c2c082090482 0x119c2ff80df0ca6 0x1b64396805d0806)))) (q (q (q (w 0x1a6c34e86470cba 0xd0c55283a11606 0x173407680b70bb6 0x6c40b876f0f96) (w 0x209407b88490e92 0x17640487e300ee 0x3b406b8303098d 0x212400d88170ede)) (q (w 0x1f8c03b882501ee 0x103c42240798e92 0x1743f18077104a 0x1d8202ec0790ec2) (w 0x21143f180791666 0x17602e8077104a 0x17203bc4310719 0x21dc5a0403d807a))) (q (q (w 0x4aa02ec8cb10c2 0x7c441b40798eb2 0x284c15e40b78f96 0xa1c1db868910c6) (w 0x29f401d40c3905a 0x60c31280c08077 0x6cc39b84350102 0x1ba425484ff09ca)) (q (w 0x202413a86d30b4e 0x1240498110818b 0x38c03781d10252 0xd0c091836d0f96) (w 0x9d429380c5065a 0xe3a024c7e30ede 0x1be10581c513b6 0xef400c82250389))))) (q (q (q (q (w 0x21c0c9820700de 0x9d429388170092 0x6c3f1827b007a 0x69406d82a48033) (w 0x18cc43081a110ee 0x1d8427f86f30dd2 0x5540f181790e6e 0x1fdc40480310f96)) (q (w 0x12600d8817007a 0x2b6a037c00f0185 0x2eac01d82d3088a 0x52c073403b8782) (w 0xa6423680cd041e 0x1c409487f903da 0x5e441b803b00fa 0x12403787cb02aa))) (q (q (w 0x21244228019007a 0x5e41c840498fc6 0x10744bc822280df 0x1bbc24380bb05fe) (w 0x1c7c430887f03f2 0x1fdc25a88e90e2e 0x1f600d88171012 0x11cc37484b100fd)) (q (w 0x10fc27f82b11226 0xaec3b0407f8b9a 0x165c04b88368127 0x24405c866702d2) (w 0x5ac140812b0eb2 0x1d843e5873702f2 0x1fdc03e833500fe 0x205c3b78809007a)))) (q (q (q (w 0x203c0b440918036 0xb2418d8095065a 0x1fe414c883703da 0x5e403480750eb2) (w 0x1fc3b087cb0e6e 0xf43fb807d066a 0x1dbc00d88171012 0x1d6415d40698122)) (q (w 0x1f2c3b081791352 0x6c40b8335127a 0x2114034876f007a 0x205a024c7e30092) (w 0x20da034c01b1746 0x1f2c27f86e903be 0x1dbc07e80fb0e6e 0xf402480e10fc6))) (q (q (w 0x1d600d88171012 0xa6c3b780fb016d 0xf4043801b102e 0x1243f1807500fb) (w 0x20dc0a681ec80eb 0x13fc374887f16ba 0x212429381e30e6e 0x12d4049407f8fc6)) (q (w 0x1a43e5807f0123 0x38440488450fc6 0x189a049c03d0092 0x125c380821b05aa) (w 0x88c2c081ed08ca 0x1374326843b106e 0x1bbc42c821505fe 0x179438b871f10fe)))))))) (q (q (q (q (q (q (q (w 0x1fdc03f85cd0126 0x2024070803d107e 0x1a43e5801b102e 0x1a63f18049108a) (w 0xb340ed8abf0ff1 0x24e07381b30332 0x6641b0857301e1 0x2ef453f8836812f)) (q (w 0xb4c264809b012e 0x3ec3e581550126 0xcdc15d81c30ede 0xf4424829b00b2) (w 0x16600d881701c2 0xf4070809111f1 0x1243f1884500b2 0x1bea024c06900ea))) (q (q (w 0x2e8c00c40598706 0xe6a034c01b102e 0x1cdc0e388370102 0x1dbc07d84ff0586) (w 0x1cb4395869d0dde 0x1bc1b5832d10b2 0x211413a80691092 0x1f8c01e82b5050e)) (q (w 0x205c404804905d2 0x15cc51c40698036 0x99c19681990366 0x9d4424852706da) (w 0x1c03c406f8fc6 0x1bbc27f87370102 0xcb40cc88590e56 0xc0c3b0817907b6)))) (q (q (q (w 0x1f2c422827500de 0xba43f1803d00d2 0x1ba2003c8090092 0x1cdc00b84ff0342) (w 0x1fc0f180e10eb2 0x20243f187f71092 0x2540cc836a802f 0xb940b840698502)) (q (w 0x5b442c406f88e6 0x1bc31e887f016a 0x10fc27f86f30dd2 0x1dbc034873700ca) (w 0x5940b481370116 0x1fdc25484ab0962 0x5e42e68809107e 0x11cc0f9817080df))) (q (q (w 0x18f40b680b480eb 0x1bec37980750c3a 0x1cdc032843f09fe 0x5a409b808b00d2) (w 0x1734404876f02ca 0xc0c3b0806f02f2 0x211400b82f10602 0xba400380310f96)) (q (w 0x205c01e87e30092 0x7cc30e40698036 0x3ac20a85cd0df6 0xc043b0806f00d2) (w 0x211400b830305e2 0xf400380310f96 0x205c02482e90fc6 0x1f400c40078036))))) (q (q (q (q (w 0x212442280070fc6 0xd0c1e682bc802f 0x674416876f01f6 0x12417480071092) (w 0x6c40b88450fc6 0x2ef200bc017050e 0xec53f83630252 0x1f2c0aa88370796)) (q (w 0x1241748117002e 0x149c00382b90ec2 0xf43f18849108a 0x205c3f4876e802f) (w 0x4d200cc0170036 0x1f2c01dc34f174a 0x1d840bc80070032 0x1f8c02480170606))) (q (q (w 0xd9c0654007807a 0x5e13e81d90596 0x1cda00cc539000d 0x1d6427f807b07ae) (w 0x20dc0ef80170dd2 0x202401887cb007a 0x5e422801b102e 0x2272024c537000d)) (q (w 0x49a034c43f04c2 0x1724236800900a2 0xbb400f839d08f6 0x1d6404a81bf0286) (w 0x6541d8816502d2 0x1dbc034873702ee 0x211440480310f96 0x133440b82e9002e)))) (q (q (q (w 0x1c02482f71092 0xf400c87610036 0x16445a44017906e 0x213c1d586190b26) (w 0x16d40048127156a 0x230c4ba801d119e 0x21243b082e9099a 0x1dbc12a82110066)) (q (w 0x1c1a884db007a 0x4f43604007802e 0x6600d8340802f 0x205c00382bf106d) (w 0xaa401e40498036 0x14600c8007104a 0x1dfa034c1310079 0x1cb425b825f0cbe))) (q (q (w 0xcf44f889d106b6 0x124424806901c2 0x5ec39b876105ea 0x20fc3fb8135030a) (w 0x20943b780510fc6 0x195a024c03d000e 0x97c32f80a305b2 0x1c9c25784b704b6)) (q (w 0x27442e6835b0e5a 0x1d8417b833d13e2 0x4bc424813702f6 0xa6439b89eb019a) (w 0xd34040846d0206 0x20fc3fb876f0092 0xf400c8007104a 0x82024c0510fc6)))))) (q (q (q (q (q (w 0x11741fb80b100ee 0x20b439b857f0502 0xedc0d6809f0bfe 0x36c465865d0e5a) (w 0x25f434b869b0d3a 0x1dbc07d834310fa 0x212415185cd0606 0x61c07b86130cd2)) (q (w 0x6c40b883f0fee 0xf400388250092 0xe2439b40218ec2 0x6c40b81850ede) (w 0x1240038825007a 0x14416e808880a3 0x20943b080210fc6 0x28540724051800e))) (q (q (w 0x1d640f6822b0466 0x7dc27c89af0012 0x184c05081350cd2 0x211401e8019030e) (w 0x172034c007104a 0x4bc336866b01c2 0x20b412c859f03de 0x13a42178429010a)) (q (w 0x205c1518669071a 0x184c05080490036 0xf40c38019108a 0xc0c0348007104a) (w 0x205c00382bf1092 0x12439b80650036 0xcec42c405d9012 0x6fc5a1821b042e)))) (q (q (q (w 0x12dc38c8a15033e 0xca4493882d0952 0x158443f88cb10ce 0x6ec00686a70d52) (w 0x1cdc02e87e304c2 0x212418188450092 0x6c40b8007057e 0xfc02a87e2801b)) (q (w 0x2124181800d007f 0x6c40b8837057e 0x211400c8007104a 0x186c3b7400d8ec2) (w 0x1240bd82dd1092 0x2114006840f0fc6 0xf400c8007104a 0x19cc096847680bb))) (q (q (w 0x53c1f88005002a 0x1362002c37b02f6 0x640bf8005081a 0x117400d803d001a) (w 0x1cdc4228007104a 0x12a4259400580ba 0xb7442482f7000a 0x3420787e302f6)) (q (w 0x640038825108a 0x2ecc1d24005807a 0x20b417a8261067a 0x12407b800f0fc6) (w 0x21140028007104a 0x3639b87610ede 0x61c01d80210f95 0x34424861b0fc6))))) (q (q (q (q (w 0xf400280490ede 0x211439b8007104a 0x186c59987e2801b 0x345b188490ede) (w 0x12401e8737108a 0x360028007104a 0xfc42280510f95 0xb7442487610606)) (q (w 0x20940068185108a 0x1e2007c03d000e 0x1abc1ab8257143a 0xbdc4f8833d0e5a) (w 0xc43e5840f0fc6 0xb74424800f0ede 0x11640418185108a 0x209401e8005001a))) (q (q (w 0xc9c2704005800e 0x3601c8004800f 0xde2007c1f50009 0x133455a401588aa) (w 0x20e417488c30c02 0x1dac01482550066 0x3c00680050002 0x141ea800c801f)) (q (w 0x46a002c00f0752 0x361bc825909aa 0x201a007c4c9077d 0x12c40dc401986b2) (w 0xecc1dc81608037 0x42c237402182ae 0x141d785c48053 0x141708a8a8063)))) (q (q (q (w 0x230c2de82288067 0x4a01dc00505c2 0x21e40194013800a 0x1144244033899a) (w 0xf40098836807b 0xfe00284848027 0x20d2009c0131089 0x4c024c001144a)) (q (w 0x2c01b4013807a 0x140098817106e 0x2a009c0450017 0x5a005c0130092) (w 0x2052009c465095e 0xe3423b40178032 0x80a00cc8370a8a 0x21143b08837081a))) (q (q (w 0x53c15a8390806f 0x2e40b80370016 0x11a400580191049 0xd52005c575102e) (w 0x1401440198686 0x1400582a68053 0x5dc5b286448017 0xce400087450e66)) (q (w 0x27cc29040378826 0x2a8c39686af006e 0x2a01bc0010bba 0x2e00580390a7a) (w 0x5dc4fa895702c1 0x1260028294807b 0xaaa028c0050559 0x14114405d800a))))))) (q (q (q (q (q (w 0x1a6002829080cb 0xaca037c0050525 0x142df4075800a 0x1e6002831080ef) (w 0xc5203dc0050131 0x14074407d800a 0x20600280ac80ff 0xd7a041c0050289)) (q (w 0x141b74085800a 0x22e002839e8113 0x11ba048c005079d 0x1407f4093800a) (w 0x25e0028470812b 0xffa04cc00503f9 0x14247409b800a 0x2860028212813f))) (q (q (w 0x6a2051c0050271 0x1419840ad800a 0x2d600284b88163 0x6f205bc0050441) (w 0x1414240b9800a 0x31600281c88187 0x1902063c00509dd 0x1414e40cb800a)) (q (w 0xb6002802c819b 0x42026c0050099 0x140da4011800a 0x35e002822e81a3) (w 0x92206cc005052d 0x140f040db800a 0x37e002828c81bb 0x6c2071c00505c5)))) (q (q (q (w 0x1413640e5800a 0x3a6002810e81cf 0xaba075c00503f5 0x141cb40ef800a) (w 0x1600283ae81e3 0x1cfa01ec03d0e6d 0x4ba07dc7490c22 0x3f60bd82710822)) (q (w 0x5605e844b0029 0x2bc121820d0151 0x80403888970322 0xb7c0e080c280e3) (w 0x22ec044814b041e 0x10c403840898016 0x2240b08109076a 0x1c61e281eb088a))) (q (q (w 0x1c44818003056d 0x11a445d84bd001e 0x112c0b740898016 0x17ac2f681910b0e) (w 0x37c09a807f00ea 0x11a40648903015a 0x2be00588bb001e 0x13409a844b0321)) (q (w 0x240c56c80b1015a 0x2bc04480710212 0x11a445d84bd001e 0x28643f1404d8016) (w 0x1c605a88bb0952 0x108c2cf82190321 0x2aa403a85ed026a 0xecc00280b1015a))))) (w 0x1340ab80210b06 0x22ec03888c3001e 0xf94422874908d2 0x5904a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,9150593972441799376920),(3,871547268268462409306937507868),(4,14161658060),(5,229),(6,348491019297533494584579875637581779017904),(7,16980353230),(8,1581209),(9,15385147557460805148701),(10,72845824204910803681378440),(11,131956495532104),(12,391843406231576584),(13,123315045764145496264917058),(14,139101711081605),(15,9335079406134445023319),(18,14429528197),(19,84121834545192),(20,14429905049),(22,12953559197),(23,25636069431),(24,139104932782233),(25,16980476061),(26,16980582593),(27,75260244348877998913822744),(28,2040048),(29,16979886237),(30,1116979029519515664),(31,2072733),(33,100617260572807),(34,16913473660),(36,1458340),(37,9150553387810498732057),(39,968374537145172100),(40,1540274),(42,136347830984764),(43,47833654960135),(44,36875816580970540045811756),(46,12953559213),(47,633898146602546534286789836975),(49,12483674284),(50,12617924772),(52,1499315),(53,79723788034088),(54,72845455382635813050351751),(55,1532083),(57,110510113611816),(59,16980123837),(60,1499300),(61,1153054008711504032),(62,1458349),(63,16980091054),(64,1026874047126118425),(65,11946803357),(66,1153060609606779073),(67,110511187370024),(69,1153060609002799277),(70,126035128835749417312296977),(71,15101173893),(72,17181941917),(73,1499286),(74,1085491218207924384),(75,1540243),(76,1153060609002799278),(77,128107199135932),(79,12886401174),(80,12282282134),(81,16912687228),(82,47830702170131),(83,32522225002338045732412879869077845176071775133721),(84,4422080338314117699579800034803847),(85,2040001),(86,1122437),(90,16912449560),(91,139104395731104),(92,12282175638),(93,188022595969046),(95,136905371910184),(98,139104395731121),(99,139104395952321),(101,12953510045),(102,1802373),(103,982999348172468244482850267161),(104,11074052136),(105,123160269398222),(106,17614238568164833406926900441416704025),(107,14765449369),(108,1121506270660206724),(109,118209782341785),(110,128103373414440),(111,12617556008),(113,139100503253032),(114,1085495065156059176),(115,1153054008711503912),(116,118209782013992),(117,106115557154856),(119,14429905029),(120,12282011688),(122,122113314174702019548659741),(123,16980385985),(124,1445703313504264223),(125,123705259196440),(126,9150598488684133294120),(131,100615582834820),(136,1044931881714384936),(138,1135044011402985664),(144,139103322054790),(157,1117002668414541833),(164,12819284141),(172,1067478469435760772),(174,968342643723960375),(176,9798992004),(177,16712081448),(185,77682782190777489442808000),(201,132506789158952),(203,14765301894),(205,176478126530639),(209,8892344059556766269576),(217,1139543211641413806),(219,1121518367436030152),(224,1026915284114505769),(229,14967029965),(231,1261055727171215367),(232,100617059360808),(233,96218475716648),(234,127005338427432),(235,100616522227752),(239,1860113651978657832),(242,569519521387268814209994252329),(258,8855486620552901754921),(270,2251609936497299083896645445173292),(282,130302598029444),(283,15100780697),(287,274854727617041208801543684126),(290,1860034479222153238),(291,391848905736118294),(296,1085480223628271656),(308,132503030849576),(309,436899197472710678),(312,123705595469960),(314,132504104607784),(315,16711753768),(318,132506789404712),(319,132503030603816),(321,1245208),(327,436899745752383536),(335,563003284097785885),(336,110510717607976),(359,983009019209995691254937231378),(365,105016045519022),(381,15089999660526313381934),(388,1085494515534463016),(390,84633957858852359148658713),(400,9445602263833681199277),(401,8892267502764704342056),(420,16711688264),(428,15101255881),(443,84627611602420354080899078),(444,14631420108),(449,499942443484299308),(453,4612235513111626752041),(468,1835104),(477,963883583378350214),(481,15101255837),(483,5192920853160968408155732638793927),(490,16712081633),(498,1753174),(508,1040453574143320214),(509,23623114829),(512,563017030140698653),(516,1139543211977056457),(517,125358755610756),(518,1794205),(519,1085491218207924381),(527,175926222905385),(539,436896997912944648),(550,1393940871415209480194240137442880191887384584),(559,68723839197225),(563,188022327025683),(591,1117016417613095127),(633,436899747228860438),(637,16711860310),(639,193520556646417),(641,227053513662486),(646,68723839303711),(648,1002816059322052934992117514246),(680,1116940541041516552),(684,1135037413527748780),(686,495443792129089561),(687,16980582625),(689,391848905400516633),(698,16643711031),(708,138555177050236),(723,436899747228794902),(759,1135030266232430748),(773,563000535318519837),(776,16711950529),(782,68725987049534),(783,9445818456959310045329),(784,1787965337157812228),(788,1080982121559097497),(791,188570405363734),(799,139104932921569),(805,3449113),(808,3547417),(811,262470492037476332793191841836),(824,16912449632),(828,1135037413527888044),(829,1783483730447679532),(833,1026935627428962436),(835,11252991316006586122306),(866,14610298737421724516418),(873,227054990114838),(875,3449175),(887,3514721),(891,3416421),(893,67077592064092),(991,16980385988),(1015,67),(1054,562997786539647001),(1068,25636610110),(1072,3383639),(1076,563017030140919868),(1079,563017030409396301),(1082,194067963502614),(1085,140754468831452),(1087,3383679),(1089,14094508165),(1095,3137889),(1096,60479649742910),(1103,3579028674008131797040),(1109,139104932995273),(1117,1802455),(1121,16980263069),(1128,1117025213370474697),(1133,25636331582),(1148,68725987049532),(1156,15302459539),(1181,1261030437330010129),(1194,8412715214939755036824),(1205,563000535318757431),(1225,117657945956485),(1228,995348849801969686),(1230,1117010917370028164),(1260,16980582641),(1264,4612077876679308206105),(1281,4612122918174616682518),(1291,16643530815),(1301,1761373),(1313,108312969494662),(1330,67074571878460),(1331,549474892828336157),(1341,9445818456959444811977),(1342,14765596805),(1355,16980304029),(1360,1441187619047546897),(1361,210015110045751),(1372,15101214877),(1375,1802387),(1410,16980386007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678112 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1f8c40b804b0f95 0x122002c825000a 0x267404f402181a2 0xa43a480810042) (w 0x205c005800500d2 0x584086809e800b 0x12e03480e90042 0x492002c0051049)) (q (w 0x191c272835d0166 0xce428188750d4e 0x1394447802e809b 0xfe40f280a0805f) (w 0x18241b6407181b6 0x58203ac07704ea 0x27e04b808981be 0x28603480eb00a1))) (q (q (w 0x1872057c02b0381 0x20943b783431456 0x2843e540b19092 0x205c41280810162) (w 0x2c00280110e92 0x2c454b88168163 0x12f422580a88167 0x52007c00f0992)) (q (w 0x17dc12785d5046a 0x1ac00781b3010a 0x28404f81490006 0x1d4304827500ee) (w 0x211400880b7031a 0x20405980050162 0x1400888250e92 0x3e0b180058016)))) (q (q (q (w 0x21a400ac2e900a1 0x452035c0690b9a 0x26a007c005001e 0x171c2e284690bd6) (w 0x1427d88bb04ee 0x17bc0db400f801e 0x2c20540759176 0x25c0448003010b)) (q (w 0x140078277005a 0x22ec2f780d28007 0x1413b802d80ea 0x3c00280350006) (w 0x171a001c00509f6 0x230c007c5c502e6 0x26a01ac00508d2 0x1d042e3813502be))) (q (q (w 0xd40428081004a 0x14234800308ee 0x3c00240358016 0x22ac040874680eb) (w 0xd2400180750062 0x1ef203ac00b000a 0xc401480a3053e 0x1f4c3ad80810e82)) (q (w 0x141a4803500ea 0x2d2018c00b0006 0x20439f873d12d6 0x26c174815f026a) (w 0x12a407780250b8e 0xc4618477010a 0xc41e0800508d2 0xb400240258016))))) (q (q (q (q (w 0x171c4ec8204805b 0xc0008025005a 0x2c01883c1000a 0x171c3078204804b) (w 0xc41e080250b8a 0x2c00180050002 0xf940028001103a 0x241d581608007)) (q (w 0x29f41918477157e 0xf1c1bc400584a2 0x21c12888d107be 0xf2004c00b0326) (w 0x24404890909fe 0x1d82004c00b081a 0x1cac3778009053e 0x1bc02840099546))) (q (q (w 0xc24072807f00c6 0x10541dd402584fa 0x161412f85250706 0x224444f823903aa) (w 0x10fc174807f005e 0x21c39b809f1012 0x9f4012801f004e 0x11fc3f188370672)) (q (w 0x2d43a4800b0006 0x243f1401f908a 0x1d2442285dd0c2a 0x10643434009803e) (w 0x139413183fb0176 0x87c11e88750c5e 0x157419c8247009a 0x1fbc41f87e30ac6)))) (q (q (q (w 0x26001800901e6 0x1d2407881070171 0x44200fc0090f96 0x27c2fa80730b2a) (w 0x960c9807f0132 0x7440eb807f013d 0x18c2eb8024804f 0x44455f82a0804b)) (q (w 0x960c9802504d2 0x11c020827f0181 0x242427f81130e6e 0x12a421a80251012) (w 0x3842d3818f09ca 0x77c165832d0dd2 0xfc0138837058e 0x21243e580e300d2))) (q (q (w 0x464004847f108a 0x7e0058003003e 0x64c0888073032d 0x9a40e880690092) (w 0x1a0c02f40278952 0x12a4013847d02b2 0x14413482e911f2 0x2c03480210106)) (q (w 0x1f8c3e584010ec2 0x17742e68615108a 0x20d2004c009003e 0x7e0048001017e) (w 0x177400481630229 0x15cc0e04009803e 0x2c00e80330076 0x11f42b980ae803b)))))) (q (q (q (q (q (w 0x2c26680330076 0x862ba8002803f 0x4c423180e11331 0x8c013c47d08f2) (w 0x1e403e81c10056 0x1d2401087cb00d2 0x8e00580030012 0xfec00382cf0d89)) (q (w 0xbe406a828e800f 0xccc33d402b84ba 0x174c533402d8676 0x1bbc46d8006805f) (w 0x1ab40cd887f0c96 0x19ec20f86a70d56 0xb401580a5005e 0x20fc3fb80cf0056))) (q (q (w 0x1c00f8760800f 0x1f8c42280031092 0x142a003c0090046 0x120402d85ab06ee) (w 0x139420b819f0c42 0x19433d81cf08ce 0x1bdc36b86ef0cae 0xba417785df0ca2)) (q (w 0x1c9c394872b0956 0x216430e8a650e5a 0x285c2e6838b10de 0x1f2c034883f0fee) (w 0x2c1e0882d107a 0xbec00d8058803f 0x19c226843705de 0xe2c22f801f1012)))) (q (q (q (w 0x17343fb883f105a 0x8c3f1800b0006 0x702003c0070012 0x264c0e0401b80fa) (w 0xe200fc09300fa 0x8e003804513b2 0x8c2ee800f000d 0xae01b8002801f)) (q (w 0x36452180ad004d 0x1f1403480790086 0x9e00580011212 0x1f425480cd0381) (w 0x1cf4034807900d6 0xc007802b004e 0x2c01180070012 0x9e41e87c4801f))) (q (q (w 0x9c034801f00f1 0xc23f800f0232 0x8c00380010012 0x1c00087db0016) (w 0xcb407685a6800f 0x314254836d0ede 0x212403b8609018e 0x1c0088749108a)) (q (w 0xc1410e40098006 0x187437d84f305a2 0x12d41358a0310de 0x443a4400f8b9a) (w 0xb44182823e803f 0x23e437d861d01da 0x32c3b084b5001e 0x1fdc41f882d0f96))))) (q (q (q (q (w 0x242e68021003e 0x2c001800706a2 0x20a2001c0070156 0xea2003c00b0002) (w 0x2658280038006 0x20b2007c3590005 0x2d2003c00b000e 0xbf40ae40098012)) (q (w 0x3f4010c761003f 0x7c3af40238006 0xf542e380dd04e2 0x1f2a00fc0030046) (w 0x1f22011c3510096 0x7c01183d50052 0x8200fc0090006 0xc1ea80030786))) (q (q (w 0xd6410240098012 0x2442280010b8e 0x26005801f0006 0x1c2010c0290f95) (w 0x814085862909d6 0xf542e285c70f92 0x7c00480210002 0xa004c00b0006)) (q (w 0x24141401f87aa 0x174190400987ca 0x8e00589548043 0x443f083d50fc5) (w 0x26001800901f6 0x19c200bc3c1002d 0xf9400184db160a 0xa61e18002804f)))) (q (q (q (w 0x8a015c2fd14c9 0xad408c88bb093e 0x7c004800f0006 0x7e515860a8013) (w 0x23c1b284bb0019 0x24240278051019a 0x1f8c309809508d2 0xa43b0800f003e)) (q (w 0xc3e5876f00d2 0x2c00480270bba 0xaa004c00307aa 0x3e1a1800d8b9a) (w 0x2052004c00907c9 0x1f2200fc0090052 0x7c3af800f0096 0x18443f0855f0b12))) (q (q (w 0x2440a8003108a 0x18fc00b8204801f 0x1622000c00b0002 0x7c3af8001001a) (w 0x1f843b6833d001e 0x2442280030c22 0x2617e850c8003 0x3340ac84570009)) (q (w 0x181c26187bf10f6 0x2405a40058016 0x8dc3b0876f000a 0x1d2400887e30006) (w 0x362ba8000800b 0x74c012400f8f96 0x181c04580990242 0x191c28880f4802f))))))) (q (q (q (q (w 0x1b4c05280570d4e 0x20243b780ed067a 0x24411c8761002e 0x3dc26187e30132) (w 0xc26d86710c0e 0x15200bc7f7107e 0x1f2c0348015802a 0x40028017001a)) (q (w 0x15640e58a7a801b 0x115c0c985a30cf2 0xb6a00fc00b0006 0x68c1b98375049e) (w 0x64029813b0312 0x11fc15a8021003e 0x9d430980170bba 0x1f2a00bc0030ede))) (q (q (w 0x1f8c309801701ce 0x40018005001a 0x2a8407c87ca800b 0x1dbc39b80d7067a) (w 0xc30384c30c3e 0x1f8a006c0110fc6 0x3c0348011002a 0x43a4800d016a)) (q (w 0x274036400d800a 0x26404580cd0316 0x130c204812109f2 0x2122008c4570c0e) (w 0x263b080110012 0x2ae4424846313c1 0xc340048003003a 0x46400182450c8e)))) (q (q (q (w 0x263f1876f01da 0x220c005801b0091 0x191c430848308c6 0x1ec0c487371276) (w 0x1a400480030c26 0x1dbc0768005001e 0x29a005c001001a 0x2c40483a1011a)) (q (w 0x4c43084830b56 0x154432486470dee 0x62439b80611276 0x103c03d88490ec2) (w 0x3b400480f70c26 0x400380030ede 0x343fb883f000a 0x600183d5001e))) (w 0x401c4003908a 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h47 h51 h52 h56 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2678112 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4106,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u37 Z1915 37),Z3301⟩,⟨Z184,Z1228,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3525⟩,⟨Z538,Z1518,Z2541,Z3820⟩,⟨Z819,(R u101 (R u65 Z1703 65) 101),(R (R Z2829 u51 51) u56 56),(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),Z3321⟩,⟨Z308,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3602⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1543,(R Z2642 u123 123),Z3879⟩,⟨Z894,Z1770,Z2910,Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4157 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1145 21),(R Z2034 u56 56),Z3417⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),(R u106 Z2366 106),Z3661⟩,⟨(R Z644 u5 5),(R u63 Z1571 63),Z2686,Z3928⟩,⟨Z932,Z1818,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4056⟩⟩,⟨⟨Z158,Z1199,Z2061,Z3488⟩,⟨Z512,(R u85 Z1482 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3739⟩,⟨(R Z718 u74 74),Z1635,Z2753,(R Z3958 u60 60)⟩,⟨Z983,(R Z1870 u108 108),(R (R Z3179 u58 58) u64 64),(R Z4075 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4111 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u101 Z1934 101),Z3305⟩,⟨Z190,(R u57 Z1242 57),(R (R Z2217 u108 108) u123 123),Z3563⟩,⟨Z547,Z1527,(R (R Z2565 u52 52) u58 58),Z3825⟩,⟨Z823,Z1728,Z2851,(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4141 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z3327⟩,⟨Z333,Z1319,Z2329,Z3615⟩,⟨Z596,Z1547,Z2674,Z3883⟩,⟨Z899,Z1797,(R u57 Z2925 57),Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4165 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2046,Z3433⟩,⟨(R u65 Z446 65),(R (R Z1390 u92 92) u123 123),(R u106 Z2372 106),Z3668⟩,⟨(R (R Z666 u69 69) u79 79),Z1580,Z2691,(R Z3937 u60 60)⟩,⟨Z941,(R (R Z1843 u44 44) u52 52),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4061 u56 56)⟩⟩,⟨⟨Z172,Z1215,(R u121 (R u106 Z2093 106) 121),Z3506⟩,⟨Z517,Z1500,Z2463,Z3758⟩,⟨(R Z723 u74 74),Z1648,(R Z2777 u56 56),(R Z3972 u79 79)⟩,⟨Z990,(R u101 Z1889 101),Z3198,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4126 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z3309⟩,⟨Z284,(R u121 Z1265 121),(R Z2222 u123 123),Z3569⟩,⟨(R Z559 u79 79),Z1533,Z2586,Z3861⟩,⟨(R Z827 u79 79),(R u106 Z1752 106),Z2896,Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u51 51),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u101 Z1999 101),Z3337⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1339 u74 74) u122 122),Z2343,Z3620⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1556,Z2678,Z3906⟩,⟨Z920,Z1801,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4042⟩⟩,⟨⟨Z139,(R u85 Z1170 85),Z2051,Z3439⟩,⟨Z462,(R u21 Z1449 21),Z2379,Z3694⟩,⟨Z677,Z1606,Z2697,Z3943⟩,⟨Z967,Z1848,(R u63 (R u57 Z3117 57) 63),Z4066⟩⟩,⟨⟨Z176,Z1219,(R u121 Z2106 121),Z3512⟩,⟨Z521,Z1507,(R Z2482 u108 108),Z3763⟩,⟨(R (R Z748 u16 16) u47 47),Z1656,Z2793,(R Z3979 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1895 101),(R Z3206 u122 122),(R Z4090 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R Z3315 u127 127)⟩,⟨Z290,(R u121 Z1277 121),(R u101 Z2304 101),Z3575⟩,⟨Z565,Z1539,(R Z2593 u122 122),Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1756 106),Z2906,Z4024⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4152 u51 51),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2020,Z3384⟩,⟨Z400,Z1358,(R Z2354 u42 42),Z3654⟩,⟨Z619,(R u63 Z1560 63),Z2682,Z3916⟩,⟨Z925,Z1811,(R u121 Z2942 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z151,Z1187,Z2055,Z3458⟩,⟨Z473,Z1470,(R (R Z2434 u79 79) u127 127),Z3722⟩,⟨Z690,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z971,(R Z1866 u108 108),(R u121 Z3150 121),Z4071⟩⟩,⟨⟨Z180,Z1224,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3519⟩,⟨Z530,Z1514,(R Z2487 u108 108),Z3780⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),Z2802,Z3992⟩,⟨Z1027,(R u37 Z1906 37),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4107 u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),Z1931,Z3302⟩,⟨Z185,Z1230,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3545⟩,⟨Z541,Z1519,Z2551,Z3821⟩,⟨Z820,(R u101 (R u65 Z1704 65) 101),Z2838,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4137 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z3322⟩,⟨Z309,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),Z3608⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,(R Z2644 u123 123),Z3880⟩,⟨Z896,Z1774,Z2911,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),Z2042,Z3424⟩,⟨Z405,(R Z1367 u59 59),(R u106 Z2367 106),Z3663⟩,⟨Z650,(R u63 Z1572 63),Z2687,Z3931⟩,⟨Z933,Z1819,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4057⟩⟩,⟨⟨Z159,(R Z1205 u56 56),Z2064,Z3500⟩,⟨Z513,(R u85 Z1488 85),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3742⟩,⟨(R Z719 u74 74),Z1640,Z2770,Z3959⟩,⟨Z984,(R u37 Z1875 37),(R (R Z3180 u58 58) u64 64),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z3306⟩,⟨Z247,(R u57 Z1245 57),(R (R Z2219 u108 108) u123 123),Z3564⟩,⟨Z548,Z1529,(R Z2566 u58 58),Z3830⟩,⟨(R Z824 u79 79),(R Z1734 u42 42),(R Z2856 u127 127),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u101 Z1996 101),Z3328⟩,⟨Z336,(R (R Z1336 u92 92) u122 122),Z2332,Z3616⟩,⟨(R (R Z612 u74 74) u92 92),Z1550,Z2675,Z3885⟩,⟨Z901,Z1798,(R u57 Z2926 57),Z4036⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),Z2047,Z3434⟩,⟨(R u65 Z447 65),(R (R Z1391 u92 92) u123 123),(R u106 Z2373 106),Z3670⟩,⟨(R (R Z668 u69 69) u79 79),Z1584,Z2692,Z3938⟩,⟨Z944,(R (R Z1844 u44 44) u52 52),Z3105,(R Z4062 u60 60)⟩⟩,⟨⟨Z173,Z1216,(R u121 (R u106 Z2096 106) 121),Z3508⟩,⟨Z518,Z1501,Z2471,Z3759⟩,⟨Z736,(R Z1653 u92 92),Z2790,(R (R Z3974 u51 51) u79 79)⟩,⟨Z995,(R u101 Z1890 101),Z3200,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z3310⟩,⟨Z285,(R u121 Z1268 121),Z2276,Z3570⟩,⟨(R Z560 u79 79),Z1536,(R Z2588 u122 122),Z3866⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1753 106),Z2899,Z4018⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4149 u51 51),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3339⟩,⟨Z372,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2344,Z3641⟩,⟨(R (R Z616 u92 92) u108 108),(R u63 Z1557 63),Z2679,(R Z3911 u51 51)⟩,⟨Z921,Z1808,(R u121 Z2939 121),(R Z4043 u51 51)⟩⟩,⟨⟨Z141,(R u85 Z1171 85),Z2052,Z3445⟩,⟨Z465,(R u21 Z1455 21),Z2409,Z3716⟩,⟨Z678,Z1608,(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z968,Z1851,(R u63 (R u57 Z3118 57) 63),Z4067⟩⟩,⟨⟨Z177,Z1221,(R u121 Z2109 121),Z3514⟩,⟨Z522,Z1511,(R Z2483 u108 108),Z3764⟩,⟨(R (R Z749 u16 16) u47 47),(R Z1657 u92 92),Z2794,Z3984⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),(R Z3207 u122 122),(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4133,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R u37 Z1962 37),Z3317⟩,⟨(R Z295 u69 69),Z1288,(R u101 Z2307 101),Z3578⟩,⟨Z567,Z1540,Z2630,Z3875⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),Z2907,Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4154 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2022,Z3388⟩,⟨Z401,(R (R Z1363 u28 28) u59 59),(R u106 Z2356 106),Z3656⟩,⟨Z621,(R u63 Z1562 63),Z2683,(R Z3919 u79 79)⟩,⟨Z927,Z1813,(R u121 Z2943 121),Z4048⟩⟩,⟨⟨Z155,Z1190,Z2056,Z3460⟩,⟨Z476,(R u85 Z1475 85),Z2435,Z3724⟩,⟨(R Z694 u16 16),(R (R Z1630 u16 16) u64 64),(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨Z979,Z1867,(R Z3155 u127 127),(R Z4072 u51 51)⟩⟩,⟨⟨Z181,Z1225,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3521⟩,⟨Z531,Z1515,Z2488,Z3783⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),Z2803,Z3994⟩,⟨Z1031,(R u37 Z1907 37),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),(R u101 Z1932 101),Z3303⟩,⟨Z186,Z1235,(R (R Z2194 u44 44) u59 59),Z3546⟩,⟨Z542,Z1520,(R (R Z2562 u52 52) u58 58),Z3823⟩,⟨Z821,Z1712,Z2839,Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4138 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),Z3323⟩,⟨(R Z323 u5 5),(R Z1313 u58 58),(R u101 Z2317 101),Z3613⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1545,(R Z2645 u123 123),Z3881⟩,⟨Z897,(R Z1788 u51 51),(R u57 Z2923 57),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4162 u56 56) u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2043,Z3427⟩,⟨(R u1 Z408 1),Z1384,(R u106 Z2368 106),Z3665⟩,⟨Z651,(R u63 Z1573 63),Z2689,(R Z3933 u51 51)⟩,⟨Z934,Z1825,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4058 u51 51)⟩⟩,⟨⟨Z160,(R Z1206 u56 56),(R u57 Z2076 57),Z3501⟩,⟨Z515,(R u85 Z1493 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3746⟩,⟨(R Z720 u74 74),Z1646,Z2771,(R Z3966 u79 79)⟩,⟨Z985,(R u37 Z1879 37),(R (R Z3181 u58 58) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z3307⟩,⟨Z262,(R u57 Z1248 57),(R (R Z2220 u108 108) u123 123),Z3566⟩,⟨Z554,Z1530,(R (R Z2567 u52 52) u58 58),Z3835⟩,⟨(R Z825 u79 79),(R u106 Z1749 106),(R Z2858 u127 127),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4145 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3331⟩,⟨(R (R Z348 u69 69) u79 79),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2333,Z3618⟩,⟨(R (R Z613 u74 74) u108 108),Z1553,Z2676,Z3886⟩,⟨Z903,Z1799,(R u57 Z2927 57),Z4038⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),Z2048,Z3436⟩,⟨(R Z455 u74 74),(R (R Z1392 u92 92) u123 123),(R u106 Z2374 106),Z3672⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1603 u79 79) u127 127),Z2693,(R Z3940 u79 79)⟩,⟨(R Z959 u51 51),Z1845,(R u63 (R u57 Z3106 57) 63),Z4063⟩⟩,⟨⟨Z174,Z1217,(R u121 (R u106 Z2100 106) 121),Z3509⟩,⟨Z519,Z1503,Z2475,Z3760⟩,⟨Z741,(R Z1654 u92 92),Z2791,(R (R Z3977 u56 56) u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1891 101),Z3204,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4129 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z1958,(R Z3313 u127 127)⟩,⟨Z287,(R u121 Z1271 121),(R u37 Z2296 37),Z3572⟩,⟨(R Z561 u79 79),Z1537,(R Z2589 u122 122),Z3868⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,Z2900,Z4020⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4150 u51 51) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1112 85),Z2011,Z3341⟩,⟨(R Z375 u16 16),Z1341,Z2345,Z3645⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1558,Z2680,(R Z3914 u56 56)⟩,⟨Z923,Z1809,(R u121 Z2940 121),Z4044⟩⟩,⟨⟨Z149,Z1180,Z2053,Z3446⟩,⟨Z470,(R u21 Z1461 21),Z2413,Z3718⟩,⟨Z681,(R (R Z1627 u16 16) u28 28),(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z969,Z1860,(R u121 Z3137 121),Z4069⟩⟩,⟨⟨Z178,Z1222,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3515⟩,⟨Z525,Z1512,(R Z2484 u108 108),Z3775⟩,⟨(R Z750 u47 47),(R Z1658 u92 92),Z2796,Z3986⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1901 101),(R Z3209 u122 122),(R Z4096 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4134 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u37 Z1970 37),Z3318⟩,⟨(R Z298 u69 69),Z1305,(R u101 Z2310 101),Z3579⟩,⟨(R (R Z586 u16 16) u28 28),Z1541,Z2639,Z3876⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,Z2908,Z4026⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4155 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2024,Z3399⟩,⟨Z402,(R (R Z1364 u28 28) u59 59),(R u106 Z2361 106),Z3658⟩,⟨Z622,(R u63 Z1563 63),Z2684,Z3924⟩,⟨Z929,Z1814,(R u121 Z2944 121),Z4053⟩⟩,⟨⟨Z156,Z1193,Z2057,Z3465⟩,⟨(R Z481 u42 42),(R u85 Z1478 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3733⟩,⟨(R Z697 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),(R Z3954 u51 51)⟩,⟨Z980,(R Z1868 u108 108),Z3158,Z4073⟩⟩,⟨⟨Z182,Z1226,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3522⟩,⟨Z532,Z1516,(R u121 Z2516 121),Z3810⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),Z2804,Z3997⟩,⟨(R Z1036 u92 92),(R u37 Z1908 37),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4110 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1041 u92 92),(R u101 Z1933 101),Z3304⟩,⟨Z187,(R u57 Z1239 57),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3551⟩,⟨Z546,Z1525,(R (R Z2563 u52 52) u58 58),Z3824⟩,⟨Z822,Z1724,Z2842,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z1988 101),Z3325⟩,⟨Z332,(R (R Z1314 u28 28) u58 58),(R u101 Z2322 101),Z3614⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1546,(R Z2646 u123 123),Z3882⟩,⟨Z898,Z1796,(R u57 Z2924 57),Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4163 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),Z2045,Z3432⟩,⟨(R u65 Z443 65),(R (R Z1389 u92 92) u123 123),Z2371,Z3666⟩,⟨Z654,Z1574,Z2690,(R Z3936 u56 56)⟩,⟨Z936,(R (R Z1842 u44 44) u52 52),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4059⟩⟩,⟨⟨Z161,Z1213,(R u57 Z2080 57),Z3505⟩,⟨Z516,Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3756⟩,⟨(R Z722 u74 74),Z1647,(R Z2776 u56 56),(R Z3971 u79 79)⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z3308⟩,⟨(R Z272 u5 5),(R u57 Z1251 57),(R (R Z2221 u108 108) u123 123),Z3568⟩,⟨Z558,Z1532,Z2583,Z3854⟩,⟨(R Z826 u79 79),Z1750,Z2887,Z4014⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3333⟩,⟨(R Z349 u69 69),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2339,Z3619⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1554,Z2677,Z3901⟩,⟨Z906,Z1800,(R u57 Z2928 57),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1169 85),Z2049,Z3437⟩,⟨Z460,(R Z1393 u123 123),Z2375,Z3689⟩,⟨Z671,(R (R Z1605 u79 79) u127 127),Z2696,Z3942⟩,⟨(R Z962 u51 51),Z1847,(R u57 Z3111 57),Z4065⟩⟩,⟨⟨Z175,Z1218,(R u121 Z2102 121),Z3510⟩,⟨Z520,Z1504,Z2477,Z3762⟩,⟨(R (R Z747 u16 16) u47 47),(R Z1655 u92 92),Z2792,(R (R Z3978 u60 60) u79 79)⟩,⟨(R Z1012 u52 52),(R u101 Z1894 101),(R Z3205 u122 122),(R Z4089 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4130 u60 60),Z35,Z35⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R Z3314 u127 127)⟩,⟨Z288,(R u121 Z1274 121),(R Z2299 u47 47),Z3574⟩,⟨(R Z564 u79 79),Z1538,(R Z2591 u122 122),Z3873⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1755 106),Z2902,Z4022⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4151 u51 51) u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1128,Z2016,Z3375⟩,⟨Z397,Z1355,Z2349,Z3651⟩,⟨Z618,Z1559,Z2681,(R Z3915 u60 60)⟩,⟨Z924,Z1810,(R u121 Z2941 121),(R Z4046 u56 56)⟩⟩,⟨⟨Z150,Z1182,Z2054,Z3456⟩,⟨Z471,(R u21 Z1467 21),(R (R Z2432 u79 79) u127 127),Z3719⟩,⟨Z688,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z970,(R Z1865 u108 108),(R u121 Z3138 121),Z4070⟩⟩,⟨⟨Z179,Z1223,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3517⟩,⟨Z528,Z1513,(R Z2486 u108 108),Z3776⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),Z2797,Z3988⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),(R Z3210 u122 122),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u37 Z1971 37),Z3319⟩,⟨Z305,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3591⟩,⟨(R (R Z587 u16 16) u44 44),Z1542,(R Z2641 u123 123),Z3878⟩,⟨Z883,Z1765,Z2909,(R Z4027 u51 51)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4156 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),Z2029,Z3412⟩,⟨Z403,(R (R Z1365 u28 28) u59 59),(R u106 Z2362 106),Z3660⟩,⟨(R Z643 u5 5),(R u63 Z1566 63),Z2685,Z3925⟩,⟨Z930,Z1817,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4055⟩⟩,⟨⟨Z157,Z1196,Z2058,Z3467⟩,⟨(R Z484 u42 42),(R u85 Z1481 85),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3735⟩,⟨Z713,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),(R Z3957 u56 56)⟩,⟨Z982,(R Z1869 u108 108),Z3178,Z4074⟩⟩,⟨⟨Z183,Z1227,Z2170,Z3524⟩,⟨Z533,Z1517,Z2537,Z3817⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2806,Z4000⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
