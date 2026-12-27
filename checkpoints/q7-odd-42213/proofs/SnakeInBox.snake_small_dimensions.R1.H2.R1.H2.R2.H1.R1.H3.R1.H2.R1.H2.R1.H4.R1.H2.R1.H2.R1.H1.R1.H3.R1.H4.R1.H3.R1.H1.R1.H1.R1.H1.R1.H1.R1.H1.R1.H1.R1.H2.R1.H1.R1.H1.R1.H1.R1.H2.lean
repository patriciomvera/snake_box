import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 11215841098488869093392) (lf 14295834777) (lf 3440961)) (node (lf 12013707411) (lf 4094124061) (lf 125909316706469) (lf 3244397)) (node (lf 10478020865789331144716) (lf 7822338331541218279556) (lf 15973613744) (lf 109961632350236)) (node (lf 26940786647049) (lf 7449731143) (lf 3293455) (lf 16912810024))) (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 12550856883) (lf 53332555767885) (lf 3424585)) (node (lf 46732801155093) (lf 4228341791) (lf 131407143297191) (lf 3416479)) (node (lf 1351843) (lf 127007083520135) (lf 8523833435) (lf 13422362654)) (node (lf 1532077) (lf 12396644407632502292496) (lf 3244315) (lf 13087719478))) (node (node (lf 4765048839) (lf 1499191) (lf 69825364451415) (lf 3490133)) (node (lf 47830836387863) (lf 139650796011694) (lf 1639370194860736556) (lf 116557896908816)) (node (lf 99517413531813) (lf 936859236700815496) (lf 69826438225983) (lf 1335363)) (node (lf 11879686309) (lf 6107586579) (lf 3424553) (lf 14362894422))) (node (node (lf 79791760605864921497911300) (lf 1384601) (lf 193520556818512) (lf 3473761)) (node (lf 153933305790484) (lf 46734412161093) (lf 13503516619794991923246) (lf 117657945423896)) (node (lf 56628540203047) (lf 6241787981) (lf 3260675) (lf 2064419)) (node (lf 4228243471) (lf 52232641372183) (lf 3391797) (lf 123158724870216)))) (node (node (node (node (lf 1106053) (lf 16913186902) (lf 1106053) (lf 1106053)) (lf 11879686289) (lf 1646745) (lf 3178821)) (node (lf 1220629) (lf 33538661785629) (lf 125909249589412) (lf 3244399)) (node (lf 103914386137229) (lf 1630279) (lf 1007667) (lf 125354795368476)) (node (lf 1333091880732491784) (lf 16040730831) (lf 3178773) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 29140480991253) (lf 12839366271999406604316) (lf 3162443)) (node (lf 46732801122309) (lf 8523341879) (lf 130857387475110) (lf 3441023)) (node (lf 1351717) (lf 1646665) (lf 16980599003) (lf 15301640222)) (node (lf 1925295) (lf 15101206733) (lf 3359007) (lf 123157516910646))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 140202833862875) (lf 3424599)) (node (lf 47830836371475) (lf 21475344432) (lf 16980484301) (lf 139647641436176)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 14227767331)) (node (lf 11611185293) (lf 14698602707) (lf 3162411) (lf 15302418532))) (node (node (lf 1171471) (lf 4094124059) (lf 123709957996704) (lf 3375461)) (node (lf 32437673631771) (lf 55530236715013) (lf 16040911023) (lf 10201423896)) (node (lf 88859811120685952352403462) (lf 5167947789) (lf 3416479) (lf 98967321215016)) (node (lf 12819243183) (lf 1540282755446259734) (lf 3522869) (lf 15772221512)))) (node (node (node (node (lf 1335431) (lf 15033262176) (lf 1335431) (lf 1335431)) (lf 3691421747) (lf 6241869851) (lf 3342661)) (node (lf 29139004465171) (lf 139100906021021) (lf 61029808136231) (lf 3482023)) (node (lf 10551960982613777399830) (lf 47833655336967) (lf 1666398938913718322) (lf 139648446742556)) (node (lf 11879653541) (lf 16040845519) (lf 3277079) (lf 123157382692916))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 1387137825643986964) (lf 69825498701915) (lf 3293515)) (node (lf 99516339626117) (lf 69823216705591) (lf 909419) (lf 85771570872336)) (node (lf 55528894308389) (lf 1477224663142154308) (lf 16846119099) (lf 17046683678)) (node (lf 1417261) (lf 15101206673) (lf 3178789) (lf 15772074038))) (node (node (lf 22541666164741) (lf 12282388647) (lf 140202699579599) (lf 3178845)) (node (lf 47832446984199) (lf 581699) (lf 139104127590573) (lf 10939990040)) (node (lf 8412526037914533249156) (lf 1925325) (lf 140204511707326) (lf 15033172003)) (node (lf 1433647) (lf 1531274456545771588) (lf 3309867) (lf 1925187))) (node (node (lf 10035389090457605750792) (lf 12685107379) (lf 8634112179769926238370) (lf 3539301)) (node (lf 10404369013426501148690) (lf 97926681079912863791333380) (lf 140203773452495) (lf 10469228572)) (node (lf 127005875364007) (lf 15906480325) (lf 3514795) (lf 109962437656616)) (node (lf 12819226767) (lf 999917328870719638) (lf 3473719) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405331) (lf 1126021967331868826) (lf 3293511)) (node (lf 29139004497941) (lf 139100905906333) (lf 1612345298024710182) (lf 3252619)) (node (lf 303139) (lf 98531217785703672605851654) (lf 1859795) (lf 12080021534)) (node (lf 483375) (lf 44535388905489) (lf 3473689) (lf 15772057652))) (node (node (lf 2617368583) (lf 12148170901) (lf 53332690001951) (lf 3277139)) (node (lf 30238247673875) (lf 140200551866551) (lf 1958123) (lf 100065222246416)) (node (lf 55528894275589) (lf 1477224663142137864) (lf 16980590780) (lf 12080930868)) (node (lf 7315267629) (lf 6107603027) (lf 3309863) (lf 13423370312))) (node (node (lf 40133852274697) (lf 1499305) (lf 1585320401457348688) (lf 3318163)) (node (lf 1253401) (lf 1630403) (lf 1957999) (lf 10201096216)) (node (lf 56628003282983) (lf 1794243) (lf 3187075) (lf 15435874339)) (node (lf 7449485359) (lf 14295916741) (lf 3211569) (lf 17046683715))) (node (node (lf 1543675923) (lf 16845856923) (lf 1603340847750594596) (lf 3457383)) (node (lf 1286173) (lf 125907571875973) (lf 15973843152) (lf 98966515908636)) (node (lf 1384489) (lf 6376005711) (lf 3211529) (lf 125355600674856)) (node (lf 3288719401) (lf 1761433) (lf 3277117) (lf 15772319828))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 11879702697) (lf 1745049) (lf 3506497)) (node (lf 12013756563) (lf 4094074925) (lf 130307497435301) (lf 3309933)) (node (lf 10478164998020038606868) (lf 8412634141899923931268) (lf 15839396016) (lf 116558702215196)) (node (lf 1333091880732508196) (lf 7449862223) (lf 3457297) (lf 139649252048936))) (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 6863008549520194945170) (lf 53332555767837) (lf 3457353)) (node (lf 29139004465157) (lf 8523341883) (lf 130857387704518) (lf 3359103)) (node (lf 1368227) (lf 127008023109831) (lf 8523833403) (lf 14227767326)) (node (lf 1925293) (lf 14027448521) (lf 3326235) (lf 109963377180726))) (node (node (lf 11208302727) (lf 30239992635415) (lf 52232909938719) (lf 3539285)) (node (lf 30238247673863) (lf 4228358193) (lf 16980484325) (lf 117657408552976)) (node (lf 125905692598437) (lf 647245) (lf 1720444884832075870) (lf 1597603)) (node (lf 12685025453) (lf 102157552558725185994768402) (lf 3457321) (lf 15033172035))) (node (node (lf 9887797121270329483268) (lf 100067639099544) (lf 193520556802128) (lf 3490145)) (node (lf 1261021641035644936) (lf 55530505183301) (lf 13503584176538449985582) (lf 123155503644696)) (node (lf 56628540137479) (lf 7315529805) (lf 3293443) (lf 2064547)) (node (lf 7449600047) (lf 1540282755446358086) (lf 3424565) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 11879653521) (lf 1008923978503880856) (lf 3227973)) (node (lf 15944596496403) (lf 11658617006051033448476) (lf 1062975421309026468) (lf 3285391)) (node (lf 846764701413228684) (lf 47834058006599) (lf 811091) (lf 126454307012636)) (node (lf 11342766245) (lf 14966972615) (lf 3277077) (lf 109963242962996))) (node (node (node (lf 11074183301) (lf 2064491) (lf 11074183301) (lf 11074183301)) (lf 33538661720085) (lf 12839352759550854397980) (lf 3195211)) (node (lf 83417800140907063963435012) (lf 4228243487) (lf 1071983720075411622) (lf 3506559)) (node (lf 29140078370853) (lf 40136939708425) (lf 16980598971) (lf 15435874334)) (node (lf 1532067) (lf 14027432081) (lf 3440927) (lf 125356540198966))) (node (node (lf 22541666164743) (lf 1396146124410372118) (lf 140202833862871) (lf 3473751)) (node (lf 47832446984211) (lf 21475328048) (lf 16980484269) (lf 85772107743256)) (node (lf 6641602578041397330052) (lf 1695949) (lf 14093884496544365527102) (lf 14228414548)) (node (lf 15906218149) (lf 8043744303020015894674) (lf 3195179) (lf 15435874371))) (node (node (lf 9961593105863934074886) (lf 8254890043) (lf 1859683) (lf 3391845)) (node (lf 50029859676187) (lf 55531042086981) (lf 17114718415) (lf 15771828248)) (node (lf 96218610196615) (lf 7315628109) (lf 3449251) (lf 100066832859176)) (node (lf 16040468655) (lf 14430134471) (lf 3359031) (lf 16913072200)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 3959857203) (lf 6376087635) (lf 3211591)) (node (lf 46731190509587) (lf 103915996946589) (lf 1612349146651181126) (lf 3359091)) (node (lf 10551960982613777399822) (lf 56629748359175) (lf 2056419) (lf 286750)) (node (lf 792726454291169416) (lf 1712209) (lf 3375385) (lf 125356405981236))) (node (node (node (lf 2617319431) (lf 17047715966) (lf 2617319431) (lf 2617319431)) (lf 1387141674136010772) (lf 53332690034719) (lf 3342667)) (node (lf 117110136348821) (lf 34638307647519) (lf 876643) (lf 10939924496)) (node (lf 55528088969221) (lf 12101424440460528091144) (lf 139105067180221) (lf 11274616867)) (node (lf 3288703013) (lf 8265082710607389065360) (lf 3309861) (lf 16912924726))) (node (node (lf 40133852209157) (lf 12819292327) (lf 1008928926708973774) (lf 3277149)) (node (lf 84022336846697872777953286) (lf 680003) (lf 130307497500845) (lf 92369177608216)) (node (lf 8412526040113556504708) (lf 1695939) (lf 140204511576254) (lf 15033720928)) (node (lf 3288719399) (lf 1531274456545771540) (lf 3326251) (lf 1597547))) (node (node (lf 6493974569610265067656) (lf 16845873339) (lf 1876069) (lf 3359079)) (node (lf 120407060603027) (lf 97926681115943859833552900) (lf 140203773452463) (lf 10469269532)) (node (lf 127005875298439) (lf 15906480269) (lf 3547567) (lf 116559507521576)) (node (lf 16040583343) (lf 1761493) (lf 3506487) (lf 125358553464916)))) (node (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3342663)) (node (lf 46731190542357) (lf 851282596235411612) (lf 1612349146650951718) (lf 3449251)) (node (lf 319523) (lf 98531217821735768159698950) (lf 1859763) (lf 12214255646)) (node (lf 876603) (lf 53331750395921) (lf 3490073) (lf 16912908340))) (node (node (lf 4764852231) (lf 12685058213) (lf 69825498701903) (lf 3375445)) (node (lf 47830433718291) (lf 140200551833775) (lf 1925347) (lf 9664225296)) (node (lf 88253503491431971867082756) (lf 13490512069) (lf 139105000063164) (lf 12214255651)) (node (lf 4094009381) (lf 5704933395) (lf 3326247) (lf 14227767363))) (node (node (lf 40134926016521) (lf 1499289) (lf 1585320401457348688) (lf 3375457)) (node (lf 13745439023113) (lf 1728707) (lf 69826438291535) (lf 13087473688)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 3195139) (lf 15436374118)) (node (lf 4228243495) (lf 14295802005) (lf 3244337) (lf 17047249022))) (node (node (lf 1812111379) (lf 9224227824150620029082) (lf 1603336999258325028) (lf 3506535)) (node (lf 33537051025429) (lf 125908377247941) (lf 15973843120) (lf 100066027552796)) (node (lf 26940786663461) (lf 7449747535) (lf 3178765) (lf 126455112319016)) (node (lf 3288719377) (lf 1843413) (lf 3350935) (lf 16913170516))))) (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 11879702673) (lf 1843401) (lf 3522881)) (node (lf 14161240211) (lf 4094074909) (lf 129757741859012) (lf 3342701)) (node (lf 10478164998020038557708) (lf 8412670170696942895236) (lf 1007715) (lf 117658213859356)) (node (lf 1333088032240467976) (lf 14027448519) (lf 3391763) (lf 100067638165556))) (node (node (node (lf 4630814725) (lf 15772467302) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 53332555702301) (lf 3490121)) (node (lf 46731190509573) (lf 4228309039) (lf 130857387704486) (lf 3383707)) (node (lf 1466531) (lf 127007486173319) (lf 8255135803) (lf 14362001438)) (node (lf 1433763) (lf 15101206735) (lf 3391773) (lf 116560447045686))) (node (node (lf 13355786375) (lf 34638307581975) (lf 69825364418639) (lf 3359063)) (node (lf 47830433718279) (lf 175926021685296) (lf 15906676941) (lf 15771762704)) (node (lf 125906229469349) (lf 745551) (lf 1720444884832075838) (lf 13422362659)) (node (lf 15906250925) (lf 14698586323) (lf 3506473) (lf 15033983072))) (node (node (lf 9887797121271134814221) (lf 1531963) (lf 15101321425) (lf 3514795)) (node (lf 153933305790472) (lf 55531042054213) (lf 17114718439) (lf 125354526933016)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 3326211) (lf 17046683683)) (node (lf 91277957943850287122137102) (lf 1540282755446358038) (lf 3473717) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 797232803100295312) (lf 1794139) (lf 3260741)) (node (lf 29138736029715) (lf 103916399665309) (lf 129757741613220) (lf 3309935)) (node (lf 846763051944411276) (lf 56630151028807) (lf 811059) (lf 10469859356)) (node (lf 11879653543) (lf 16040714439) (lf 3211543) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 2064619) (lf 13221798021) (lf 13221798021)) (lf 1387141674136125476) (lf 1826911) (lf 3244363)) (node (lf 83418980840616371454885892) (lf 8523341871) (lf 1925227) (lf 3539327)) (node (lf 55528357437477) (lf 44535120453641) (lf 17114816731) (lf 876574)) (node (lf 1925307) (lf 15101206729) (lf 3490079) (lf 126456051843126))) (node (node (lf 40133852209159) (lf 1396149973036613654) (lf 140202833862863) (lf 3490135)) (node (lf 30238650327047) (lf 1597507) (lf 15906480301) (lf 10200793112)) (node (lf 8412526040113757855906) (lf 1679555) (lf 140203773386943) (lf 14362001443)) (node (lf 15906349229) (lf 1744981) (lf 3244331) (lf 15436636262))) (node (node (lf 113811198697607) (lf 4228341811) (lf 6913040483) (lf 3457381)) (node (lf 10404369013426501156891) (lf 55531042021381) (lf 17114718383) (lf 16912678936)) (node (lf 127005338443943) (lf 14027432133) (lf 3457285) (lf 11274838056)) (node (lf 12819226791) (lf 14967038151) (lf 3408183) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 16913268832) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 14698569883) (lf 3227975)) (node (lf 46732801122323) (lf 139100905971885) (lf 1612349146651181094) (lf 3391859)) (node (lf 10551960982613777367054) (lf 56630687948871) (lf 2056403) (lf 1335326)) (node (lf 385069) (lf 53331750412361) (lf 3408153) (lf 126455917625396))) (node (node (lf 4764803079) (lf 12685058227) (lf 53332690001999) (lf 3178833)) (node (lf 1237015) (lf 69823216672815) (lf 1007723) (lf 92368640737296)) (node (lf 55528894341157) (lf 1477220814650114056) (lf 16980590828) (lf 11275624488)) (node (lf 4094042157) (lf 1728595) (lf 3211559) (lf 139650191573046))) (node (node (lf 40134925950981) (lf 855784546461073558) (lf 1843297) (lf 3293533)) (node (lf 84023517438318590189256710) (lf 811075) (lf 139104127393965) (lf 98966247473176)) (node (lf 1368103) (lf 1794255) (lf 140203706269886) (lf 15301640227)) (node (lf 4228259887) (lf 1531270608053633044) (lf 3457327) (lf 2064451))) (node (node (lf 7674638247921714299016) (lf 12819325083) (lf 55531981545509) (lf 3408231)) (node (lf 120409073885339) (lf 125907840344261) (lf 131407143362735) (lf 10940022812)) (node (lf 6715398561535624495238) (lf 1695823) (lf 3383707) (lf 117659019165736)) (node (lf 8781505959783715618958) (lf 1843415) (lf 3522871) (lf 126458065109076)))) (node (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 12282405043) (lf 53332555816989) (lf 3375433)) (node (lf 29138736029701) (lf 1564735) (lf 13208364209366475784230) (lf 3187075)) (node (lf 417827) (lf 127007486189767) (lf 137454121795762) (lf 548894)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 3522841) (lf 139650057355316))) (node (node (lf 2617434119) (lf 12685058197) (lf 53332689936415) (lf 3391829)) (node (lf 17044108140551) (lf 105015844192430) (lf 2056427) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 14027399367) (lf 16980476092) (lf 12215148598)) (node (lf 7315234853) (lf 6107619411) (lf 3375401) (lf 14228676692))) (node (node (lf 40134926082057) (lf 1482921) (lf 193520556818524) (lf 3408225)) (node (lf 1261021641035644936) (lf 1859779) (lf 69826438291503) (lf 109961363914776)) (node (lf 56628540153895) (lf 1679437) (lf 3227907) (lf 1335403)) (node (lf 3154436111) (lf 117112082825364) (lf 3277107) (lf 116561655005256))) (node (node (lf 5570224147) (lf 1548349) (lf 13134568224772871192612) (lf 3539303)) (node (lf 51129237069845) (lf 125907840311429) (lf 130857723101360) (lf 10469531676)) (node (lf 22542605918217) (lf 5436465167) (lf 3326221) (lf 11275165736)) (node (lf 3288703017) (lf 15101239449) (lf 3375425) (lf 139652204838996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 1843353) (lf 3547567)) (node (lf 7748434236364146507923) (lf 4094009373) (lf 129757741858980) (lf 3211631)) (node (lf 103914654638229) (lf 8412670172895966150788) (lf 1007699) (lf 123155772080156)) (node (lf 1333091880732508168) (lf 14966989007) (lf 3522835) (lf 12080144436))) (node (node (node (lf 78582687194285503361908741) (lf 16913317990) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 33538661834773) (lf 51132995575837) (lf 3539273)) (node (lf 46732801187861) (lf 4228309023) (lf 127008761233574) (lf 3408255)) (node (lf 1859747) (lf 7896134315035445444742) (lf 17114833147) (lf 15033171998)) (node (lf 1532079) (lf 14027432137) (lf 3490077) (lf 117659958689846))) (node (node (lf 13356032135) (lf 1396149973036711974) (lf 69825364418591) (lf 3408215)) (node (lf 47832447000599) (lf 21475344444) (lf 15906676909) (lf 16912613392)) (node (lf 125906229502117) (lf 876623) (lf 1720444884831944766) (lf 13423108168)) (node (lf 12684992677) (lf 14295916691) (lf 3522857) (lf 15301640259))) (node (node (lf 95118293082253) (lf 4228358203) (lf 15101321377) (lf 3539297)) (node (lf 153933305774088) (lf 46734143692805) (lf 16040911055) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 3350935) (lf 17046986878)) (node (lf 11879702695) (lf 1540278906820018198) (lf 3506485) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 1466419) (lf 6376104027) (lf 3293509)) (node (lf 46730922074131) (lf 139100906021045) (lf 1892455) (lf 3342703)) (node (lf 52231030431759) (lf 56630687899719) (lf 679987) (lf 16912711708)) (node (lf 11342766217) (lf 13893165199) (lf 3227927) (lf 117659824472116))) (node (node (node (lf 1006706695) (lf 17046683755) (lf 1006706695) (lf 1006706695)) (lf 1387141674136125460) (lf 53332690034775) (lf 3260747)) (node (lf 99516339626131) (lf 8523341855) (lf 893035) (lf 83572547584016)) (node (lf 29139809902597) (lf 44535120437257) (lf 17114816699) (lf 2064414)) (node (lf 1053944579064430754) (lf 14027399313) (lf 3522847) (lf 12214689846))) (node (node (lf 40134925950983) (lf 11437260579116744491030) (lf 140202699612375) (lf 3539287)) (node (lf 47832447049751) (lf 565315) (lf 139104127590605) (lf 10200834072)) (node (lf 8412490009117514285188) (lf 1794253) (lf 140204511707358) (lf 14362632278)) (node (lf 15906218125) (lf 51132995510293) (lf 3260715) (lf 876611))) (node (node (lf 26939175854089) (lf 12819341499) (lf 15504023779) (lf 3506533)) (node (lf 10404369013426366930962) (lf 97926090784102505085681668) (lf 16040714415) (lf 139648178307096)) (node (lf 127005875314855) (lf 15906513101) (lf 3482023) (lf 13087604776)) (node (lf 16040452263) (lf 14430036119) (lf 3424567) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 16846119067) (lf 3260743)) (node (lf 15944596496389) (lf 139100905971869) (lf 13208364209366475784230) (lf 3539315)) (node (lf 123705863938193) (lf 56630687883271) (lf 2056371) (lf 11274616862)) (node (lf 483373) (lf 53331750395977) (lf 3424537) (lf 12080472116))) (node (node (lf 1543626759) (lf 12148170917) (lf 69825498701911) (lf 3342673)) (node (lf 17044108140563) (lf 69823216672799) (lf 1941739) (lf 98965710602256)) (node (lf 55528357404677) (lf 1477224663142154248) (lf 139105000063164) (lf 12080021539)) (node (lf 3288702989) (lf 5839167571) (lf 3227943) (lf 13422362691))) (node (node (lf 22541666230281) (lf 1499317) (lf 53332690051153) (lf 3342685)) (node (lf 84023517546408279781031942) (lf 1614019) (lf 9298226494919463764140) (lf 100065759117336)) (node (lf 30239724216359) (lf 1925327) (lf 3162371) (lf 15302156388)) (node (lf 3288719375) (lf 1531274456545656852) (lf 3178801) (lf 2064579))) (node (node (lf 7674638256168252850312) (lf 12550824091) (lf 1603340847750594628) (lf 3424615)) (node (lf 119859250946194) (lf 125908377215173) (lf 9372022478413690945710) (lf 92369446043676)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 3178761) (lf 123156577386536)) (node (lf 1450033) (lf 1761481) (lf 3244349) (lf 14227955796)))) (node (node (node (node (lf 4630585349) (lf 16913301604) (lf 4630585349) (lf 4630585349)) (lf 12550840499) (lf 51133398294557) (lf 3408201)) (node (lf 46730922074117) (lf 4228341815) (lf 127008828350631) (lf 3219847)) (node (lf 811043) (lf 127008023060679) (lf 2056315) (lf 1597470)) (node (lf 1433773) (lf 12396576851988690042896) (lf 3162395) (lf 12214362166))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 69825498701855) (lf 3473749)) (node (lf 30238650343447) (lf 139650796044470) (lf 1941613) (lf 109960827043856)) (node (lf 88255274414894044026257412) (lf 14027399365) (lf 2089087) (lf 548899)) (node (lf 7315365933) (lf 5839151123) (lf 3408169) (lf 14362001475))) (node (node (lf 79790579942186610048679940) (lf 1482905) (lf 1585320401457348688) (lf 3440993)) (node (lf 1261021641035644936) (lf 1613893) (lf 69826438094895) (lf 116558433779736)) (node (lf 56627600613383) (lf 5436448837) (lf 3252619) (lf 1925283)) (node (lf 7449468967) (lf 1761367) (lf 3375413) (lf 117661166649416))) (node (node (lf 82814444134824463330082835) (lf 4094124085) (lf 1603340847750348836) (lf 3178861)) (node (lf 51131384569877) (lf 125908377182341) (lf 130857723101360) (lf 13087506460)) (node (lf 26940786663433) (lf 6375989319) (lf 3211535) (lf 15771959336)) (node (lf 3288670225) (lf 1745097) (lf 3408193) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a41ac2a7058d 0x10d41f14837861e 0x1a6c32f4839862a 0x20f622e883b8b2e) (w 0x151a41fc3b707c9 0x1a8433548418a0e 0x15d432283e89087 0x211e07288458b26)) (q (w 0x10e41f448498872 0x2136050822e9097 0x1a94322484f8422 0x92a429c61d10a3) (w 0x19e42f984990a1a 0x192c326856f0ae2 0x2156187815d07d2 0x164c42bc6a50bd5))) (q (q (w 0x844070824910b3 0x1a42ec0a110b7 0x91a42fc04b00a2 0x4f40ce82b502ae) (w 0x15642af85b10b9a 0x218600385570aba 0x382431c51b0949 0x21442c94865818e)) (q (w 0x394434c3e510cf 0x1424124486b80b2 0x1aa42f9886d8a8e 0x1924326856b0ae2) (w 0x21c628783e490df 0x21ce06782110491 0x1a8a43ac5270a69 0x33c1f348778d4a)))) (q (q (q (w 0x21bc1f24879876e 0x21ee1db80cf088e 0x143c1428099045d 0x212e060884a90fb) (w 0x21fe3cd88750f39 0x22063cd84c30f25 0x220e3fd84c30fe5 0x1e32442c46d0925)) (q (w 0x1f72443c78b07fe 0x1b7a444c4030812 0x222644486dd07fe 0x222e20484070fc1) (w 0x222c36e84050dc5 0x169635085a4911b 0x223e32286a50c75 0x21d2448c6a10bfd))) (q (q (w 0x1a7c31548938986 0x15fe1a4857f112b 0x196a44bc5270a71 0x226e35188998d4a) (w 0x1a4c288489d88c2 0x1a6c2f146938aea 0x19e4348864a8bc7 0x228642b85de913f)) (q (w 0x18f2451c50b08f5 0x229e32e88a58d42 0x1912454c4c30909 0x199433148999132) (w 0x1782456c6031157 0x22be16288919122 0x150a22fc65d08bd 0x229c22d48b18a0e))))) (q (q (q (q (w 0x9843b448b387ae 0x149c29b48b584be 0x51440e81ae916f 0x151a0a0c1210282) (w 0x1a942fe48b98552 0x34e2c680d29177 0x91c2c6c8570bf9 0x178c11948bd8592)) (q (w 0x1e2a2f1c2c50c02 0x77412348bf8812 0x17ac12341dd83c2 0x2306108823083c3) (w 0x14da461c4c30a79 0x163416448c58a2e 0x169e2b885a6918f 0xd242e886590c61))) (q (q (w 0x9f429c48c9833a 0x6742b385d29197 0x233642083e28ba7 0x14e2467c50d08f5) (w 0x1a642c748d1852e 0x234e45682c88b1f 0x1a842f048d588c2 0x2366264853c91af)) (q (w 0x190446dc6650bcd 0xf5446fc23111bb 0x1f7a471c21111c3 0x18fa472c40907f2) (w 0xf54473c66d0d22 0x229c23148e988f6 0xae615c81ae91d7 0xb2a476c8bb0d45)))) (q (q (q (w 0x23ac1eb48ef9122 0x1906332864091d7 0x19ca478c4bf0a79 0x23d633488f38d4a) (w 0x106247bc5210a8d 0x143c1ea44198a52 0x17462e8819c91f3 0x6247dc84107c9)) (q (w 0x93238fc7150e3e 0x163416348fd8552 0x15d42f5824a91ff 0x240e0fb82ca9203) (w 0x241636f825f0f19 0x1b54483c2570dad 0x96c12f87849213 0x96c3d249099212))) (q (q (w 0xaa4123490b8dbe 0x243e2fe82c6921b 0x244615488ff048d 0x244e2e0869b0c01) (w 0x8ba48ac5310a39 0x14a437649178a1e 0xd2444a86869233 0x233244ac2ad09c2)) (q (w 0x15ac2b886a90c9a 0x10dc12385ef0be6 0x1a6c32448cd8552 0x22e41f186a91237) (w 0x10dc46685090a1e 0x247615782c8919b 0xabc366491f8d9a 0x191435183e31082)))))) (q (q (q (q (q (w 0x7dc48f85fd0aea 0x188248fc4370a02 0x248632f86218d36 0x24962308923866e) (w 0x7b40ba818d0a01 0x247c377855504a6 0x149c2a7491f8246 0x1aa434d85ee924f)) (q (w 0x24a62a382470bdf 0x1aba495c0cf0d99 0x1a642ae492d80b6 0x24c600385cd125f) (w 0x8c2499c295035d 0x19142f083e30a1e 0x16f42df85750ad2 0x170249ac1310306))) (q (q (w 0xa3c49945c18d36 0x1c497862c9267 0xe2c48f492f8692 0x1b8416c8327070a) (w 0x11c25083ff07e6 0x844116491f8612 0x24e634c862c926f 0x187a49dc43707c5)) (q (w 0x22f249ec63d0d42 0x15d40f048bd8552 0x24fe21f86cc83c3 0xb9437284cf0909) (w 0xaa4164494185be 0x251626784869287 0x91a4a3c50d048d 0xa640d749498422)))) (q (q (q (w 0x4c423d494b8522 0x253e44d8546929b 0x18a22b2c5670ac9 0x159e1a4857b0d3a) (w 0x19ac1e8850b08ed 0x187c2bdc5690c7a 0x2546110851c8cd7 0x17cc4a9c6650c99)) (q (w 0x255e32d845c92ab 0x255a4acc1310305 0xf8c4abc6450aea 0x2576154894892b7) (w 0x14724afc4890dc9 0x29c1e949618a52 0x13540d749638846 0x14e4294852b06b6))) (q (q (w 0x98a26ac94b0a7a 0x48c26a816d02e2 0x259637682250dd6 0x115416c840b063a) (w 0x18ec4b186cb07be 0x10dc1f186450aea 0x247c36f83b70612 0x259c466890892cf)) (q (w 0x24a24b3c1550612 0x14741078969927e 0xaa44b4496b8a52 0x1a8c49f854692d3) (w 0x143c1e8863b0aea 0x25ac1ad894112d2 0x257a49fc2a90dd6 0x18ec1e882df05ca))))) (q (q (q (q (w 0x14742f582370aea 0x141c284851f048e 0xd6a49fc2a9127e 0x234429e85290992) (w 0x24fc21186cb052e 0x242437686eb05b2 0x1b7c24f81550daa 0xc7c36e8323123e)) (q (w 0x24fe4b386e107d6 0xa1437684d50d95 0x5b448889418dd6 0x8940aa812304c6) (w 0xc8c16c82110482 0x1bbc49f89670dc2 0xdbc48c835a92bf 0x2466375850109f6))) (q (q (w 0x118c21189650d95 0x14ac376496585b2 0xe4c27c81c5035e 0x180c2b8866312ca) (w 0x128448c81f70596 0x250448f86df0dd6 0x48c191893f02e2 0xfac128851d05b2)) (q (w 0x1b5c24f89670dc2 0x1402331c6ef12be 0x24fe1938919867a 0x19342b885f31291) (w 0xb1a4a0c29d07c6 0x259622e895f915a 0xedc4a0825d0da9 0x7b437086d702ea)))) (q (q (q (w 0x15441f68253085a 0x48c18485270a9e 0x198c376804702aa 0x198e250891f0dbe) (w 0x117248fc50f07a1 0xedc1f14941914e 0x224644882c692cf 0x13341ad4969845e)) (q (w 0xb6428084fb070a 0x14040e284f8899b 0x25ae1f68554838b 0x1d24b6c3ed0a9d) (w 0x25541f4406780ce 0x13e40e284d680eb 0x79c0c6817492df 0x25ce29781ae92e3))) (q (q (w 0xfa44bac9550495 0x10dc4bbc0c70422 0x25ee1c2850092f3 0xb6448c897d864e) (w 0x48c0ba81e712ff 0x3044244981808e 0x240e48185009093 0x1da438c805d1091)) (q (w 0x261633286249307 0x15cc2ce49878b8a 0x262617283d08b3b 0x1a4c5c09b0df1) (w 0x39a4c6c55f0aba 0x26462b4898f8b2a 0xf4a4c9c3b309f1 0x18f411889958a1e))))))) (q (q (q (q (q (q (w 0x20f407349978bc2 0x26661c984f8907b 0x13ec280836f09ad 0x267602e80e69337) (w 0x24ea4cfc3930a01 0x3924d0c43712ae 0xdb418049a380ae 0xf2448a49a5805a)) (q (w 0x13140d7835b122b 0xcd24d3c4b7098e 0xb943c949a980ba 0x174c34749ab8f16) (w 0x26be05a80e0935b 0x26c63d582e50f45 0x26ce37b805d0e01 0x5bc3b882e50ef1))) (q (q (w 0x15cc2e349b59362 0x17d62b985f48b8f 0x23024dbc16d035d 0x15cc2f448c18142) (w 0xbb417387e28ae7 0x24c6498819c8bd3 0x118a4dcc09b01cd 0x2844cb49bb9242)) (q (w 0x4a416f8488937b 0x28431e89bd07ae 0x17362e6819c937f 0x6ba4e0c62d0691) (w 0xcc2146c293051a 0xb94149c4631242 0xb9405088ea9387 0x25b24e2c81f0f36)))) (q (q (q (w 0x1fb43f5896d8a4e 0x25b44cf89c4938f 0x7b40ba825d031a 0x11c091896b04a6) (w 0x5d42958950933f 0x7140f3818d035e 0xe4c4a8c1230a02 0x20c441083eb1386)) (q (w 0xc244e3899f1066 0x145c11f499f808e 0x1e744e1c29711a2 0x61404480a10252) (w 0x15c42cc85c501ce 0xcd431186250ade 0x13540b6878300ba 0x20c4410871105ca))) (q (q (w 0x48c18482d91066 0xaf2312c42302aa 0x5d40c6899b0342 0x25b40f68253105a) (w 0x48c4e3862512d6 0xc8c18f84a1008e 0xc7c24f84a1133e 0x6bc26984868c4b)) (q (w 0x14b4297818b06b6 0x7b4129854f02ea 0x48c16c896b07da 0x12844168833008e) (w 0x121a269c323093e 0x1a842ca499b8986 0x269424245e18bc2 0x20c44cd89510986))))) (q (q (q (q (w 0x1894269896d07d6 0x127c250804705b2 0x187a269c31f079a 0x26c38046259086) (w 0x269642185be933f 0x8c24e2c43f0e2d 0x145c29c49c78142 0x14ac26681ae9393)) (q (w 0xfac28e84bd0a52 0x17f416481f71392 0x243413e85eb0aea 0x272e15482111222) (w 0xe4c47584c31369 0x6344a8842309f6 0x1ec426a86fb07d6 0x48c16c80a11396))) (q (q (w 0x5b40bc804702aa 0xc7c19184d302de 0x26d6250849f0cc6 0x26c26189ab11d5) (w 0x1be427d83930846 0x13541f5818d12a2 0x48c16c89b50f32 0xc7c24f84a1008e)) (q (w 0x9740b686630646 0x272e3488622936b 0x2844c549cd8b32 0x20e04182229317) (w 0x22e249ec93d07a9 0x17ac351890d0a12 0x273e230865b0aea 0xb224e8c20f047d)))) (q (q (q (w 0x20ec23149d38c02 0x134424349d581ce 0x276605f824c93af 0x83c488827d1391) (w 0x13241ad85290a3a 0x70c29e49db89f6 0xd6c0d784c9099a 0x14744eec5290a56)) (q (w 0x147425e89dc93bf 0x128409182d904a2 0xfac0b88323093e 0x98c11a853893bb) (w 0x13241ad85290a3a 0xc8c25082d909f6 0x48c0ba81e70352 0x127c4da89dd008e))) (q (q (w 0x26d62848546846b 0x9344eec85901c9 0x8d61f5823493c3 0xf424f1c8a50b29) (w 0x276439749e58842 0x155c00349e78bd6 0x1740c249e98ab2 0x273c21f872e93d7)) (q (w 0xb240fb85010726 0x279a4f6c2a90bfa 0x1ecc15489ed0aea 0x134e26984a102aa) (w 0x12124f3c3091351 0xb7c172881f134e 0x16642b7862313ce 0x9443cd80a101ce)))))) (q (q (q (q (q (w 0x17409182d904ae 0x134c0b781710f02 0xc7c3f58323093e 0x15be15b89d889a7) (w 0x8d6331823509a5 0x1cba269c59301c9 0x15c42f9824d054e 0x1ecc06383e70c9a)) (q (w 0x95c1db81550612 0x15c611a88090cc6 0xf9c311c8510bbd 0x269e1db80c71182) (w 0x16642e1c6910b85 0x10b42aa883293cf 0x128418483e31276 0x27be060872e93db))) (q (q (w 0x19142ba859301c2 0x269c3d9825313da 0x269e05083b70612 0x31c432886707cd) (w 0x212c39749ed876e 0xf5431d85750c8a 0x4c440f848905be 0x27b43d9816f0f02)) (q (w 0x2841db849f0612 0x15c43cd89a70252 0x15c633182351012 0xf9a4d3c42308b9) (w 0x31c10889f192ea 0x27d605a83e893e7 0x25ca4fbc573138d 0x278c0704973897a)))) (q (q (q (w 0x4744e349f987a6 0x30c07249fb8232 0x157442f800713fb 0x4c440049ff8abe) (w 0x265e05089bf132e 0x165a4dfc84b0e61 0x280630085978d36 0x932501c2af0e31)) (q (w 0x149c2a84a05854e 0x31c05f8724940f 0x282e33182351413 0x1e14211894112c5) (w 0x5d426a825d0df6 0x15442a781ed085a 0xedc49d87b50a4e 0xb6450587a70f62))) (q (q (w 0x128402381230612 0x8d42b8840b063a 0x25063228455079a 0x24ea4b8c12312e1) (w 0x26fc4054a0b876e 0x108c2b489bc937f 0x200438285ff0262 0x282c16587750f1e)) (q (w 0x145429c827d137e 0x12dc26184d512a2 0x281c28084f903ee 0x5bc0b8825704a6) (w 0x48c18482d91282 0xcf424f84a1008e 0x8d42b8840b063a 0x19143318455079a))))) (q (q (q (q (w 0x165435089968ad3 0x262c38280e10846 0x95c3ba84d50f1e 0x201c091816f02e2) (w 0x250447e87a69283 0x55418482d91416 0xa7412648fd893e 0x250450387a7132f)) (q (w 0xf9a4a0c1551016 0x15a447e8941076e 0xc2416c85eb0c8a 0x102c18e849f0942) (w 0x11541e682350ae2 0x258c38845698cc6 0x20c43ce83b709aa 0x95c1298a071016))) (q (q (w 0x1bea47ec12302e2 0x135422e89418846 0x281c49381ed085a 0x48c47e87b50f62) (w 0x26f64b8850091fb 0x14d24dfc4a1008e 0x150a506c4b7097a 0x4c41bd89c70a12)) (q (w 0x182431682f10692 0x15ac2ac855f0d52 0x108420d85570aba 0x217c1ea864908c2) (w 0x10dc4d080bb00a2 0x1c3437b83b71416 0x1c1437c86f30dfa 0x21f44b145579316)))) (q (q (q (w 0x108c22e84370f1e 0x262c07080e70aae 0x5c412b8a0d09aa 0xb6447e89bf02de) (w 0xcf425081230612 0x15c4205831d0652 0x198c22a83cd046a 0x196c31d85df0b26)) (q (w 0x26f22abc5690aea 0x102c19e80470482 0x155c2508455079a 0x30438d4235846a) (w 0x15661ff83268aaf 0x1e922aec2d90fde 0xfcc1f587fd13b6 0x55416c897b0aba))) (q (q (w 0x8d424f84a1008e 0x157c1ef89808abf 0x79c0b68171140e 0x157e25081a903da) (w 0x78c27082a31359 0x25fa2b4c5430a8e 0x1284023856b87be 0x39c2f082308ae3)) (q (w 0x217e02980e68c5b 0x1bc421b80991269 0x17442487310e52 0x2642f148fd9306) (w 0x1c041578131126b 0x221c3f687210fc6 0x14e413e894b11fa 0x13e44a884c30a2a)))))))) (q (q (q (q (q (q (q (w 0x5d41298a0702aa 0xb2a47ec1f70246 0x191413e85750bfa 0xed428a893b0a72) (w 0xe1447e878312a2 0xc2416c832706ae 0x5d41298a0707be 0x15d60fb80470246)) (q (w 0x24ec16588bb0c89 0x254438183b5050a 0x221c3fc87fd09aa 0xca418e83ff067a) (w 0x127c18482d90aea 0x281c12b82350cc6 0x48c2af817504a6 0x15c40fb84a1008e))) (q (q (w 0x15d6425871a8ae3 0x11c2b8818d0ad5 0xffc3f7456b8942 0x1c0a18fc31f0ae3) (w 0x13543fe8911050a 0x1fe43d2878d0422 0x25fc19183f312da 0xb640b7825d031a)) (q (w 0x128402381550246 0x277a26ac55f046a 0x1fe4205832307d6 0x127c250845505b2) (w 0x11c091817504a2 0x1c14157893484a3 0x9f44a581310e4a 0x145426185391002)))) (q (q (q (w 0x25ec0fb895109f2 0x201c3c7880b070a 0x9441f987750aba 0x5d412b8253140e) (w 0x157c2b5831f09aa 0x127c25080470246 0x1172128c2350cc6 0xabc38d431f81fe)) (q (w 0xf9c287824a893f 0x157628783e689ab 0x13562f5864509a9 0x79c02384a112fd) (w 0x95c0ba455f87e6 0x11c091825d0abe 0x157e12882350ff6 0x8d611a82510ff5))) (q (q (w 0x6122b5c09d01cd 0x25e43d948bb8262 0xc242ba48fd9012 0x167e34e859e8aeb) (w 0x3842cd88db045d 0x24d621c872e91b7 0x25461f4889908c1 0x1c824b6c9cd01c9)) (q (w 0x212439749798182 0x1bda4bfc05d12f7 0x17438b498180ba 0x17445d49838e42) (w 0x1dd421b8782935b 0x26a44c388ba937b 0x19c36349bf80ba 0x21f4072870f00b2))))) (q (q (q (q (w 0x5d42c985df031e 0x14bc0f686a5035e 0x27cc2a7855509aa 0x1ecc4b88833018e) (w 0x2024091815511fa 0x9644bf878080cf 0x1e6c40487eb00ce 0xe141c78323063a)) (q (w 0x11c18483570716 0x157c12886630942 0xb641f9855880cf 0x94641a8718831f) (w 0x63a1c7c509045d 0x19e023823500ce 0x1a942de423584b6 0x19a297c5eb09ab))) (q (q (w 0x984033455987f2 0x5d40f385008abf 0x8d425081230abe 0xb642ac8327070a) (w 0xadc43d4235808e 0x19c20482348ab3 0x8d6448822c80cf 0x157e21c895707d1)) (q (w 0xc9a2f5c2af0a8d 0x9dc28e46638812 0x25541f3427984f2 0xe2c331424f849e) (w 0x198e16c896b0aaa 0x5d2448c407102d 0x198c0f6825b04c2 0x198e02381231122)))) (q (q (q (w 0x25ac2aa838b127d 0xb64091817503da 0x27ca47ec04712e2 0x13344b9493f876e) (w 0x48c266c4bd0a5a 0x25fe450822e92af 0x2736164858d0499 0x153c1c58405064d)) (q (w 0x25c447e816d12ae 0x276e02382d90942 0x1ea43ff89770f21 0x153c21689db0dc6) (w 0x25c4184815512ae 0x23f40b6825d008e 0x3824abc4a100ce 0x2fc050824d10b2))) (q (q (w 0x1c9c3d487910fe2 0x13342a749db8896 0xfcc091815513b6 0x1b8a266c96b053a) (w 0x255c26689db87ea 0x25c447e825d02da 0x133603384a1008e 0xe2c193833d0389)) (q (w 0x25ac2a8855512e6 0x48c266817104a6 0x1336250804705b2 0xfec405893f0ff9) (w 0x25f247ec30907ea 0x9740ba81e707ea 0xb6409188fd0f3a 0x1bbc40b87b5080a)))))) (q (q (q (q (q (w 0x198c2668155008e 0x26fa47ec4a100ce 0x264431e493f85ca 0x13e4261883292af) (w 0x1fb41c2893f1042 0xfec20283270ffa 0x1e0c12b879d07ea 0x1bbc40b88fd02de)) (q (w 0xc240aa8663099a 0x19c250804705b2 0x198e1b88486899b 0x261c19a48fd8912) (w 0x24fe02e82e5030e 0x60a4b5c09b13d9 0x1a94334497d8b8e 0x17ae22385ea930f))) (q (q (w 0x2646118850d08f1 0x26fe280836f09f5 0x277605f89dd13b1 0xc7420549df8552) (w 0x1740c349f38646 0x124c282854a941b 0xc3c22383e8941f 0xf9c28584929423)) (q (w 0x285604d86fa9427 0x37a351c9870d45 0x1a6c3544a1793c6 0x286e23784a69433) (w 0x287641f888f07a5 0x1afe02e80570d7d 0x19d206fc59d01bd 0x189419a4a1f8d42)))) (q (q (q (w 0x136c26e88c89443 0x289628584989447 0x1262513c8530669 0x193428686650cf6) (w 0x19ba326c3e7049e 0x239c23b4a298cca 0x28b625f85369457 0x19e250cca190ced)) (q (w 0x287c31e46798d22 0xedc4d583d48c7b 0x13543394a1f8652 0x19b6348866c89ab) (w 0x19ce0aa8309094d 0x11ea517ca2507cd 0x130c29b4a3185be 0x261e4c386449467))) (q (q (w 0xc3c17283e708f6 0x144c2a84a3588da 0x15962b28006946f 0xedc51cc30f0c99) (w 0x1ed43fe880b0fda 0xae615d82b89477 0xf541e880fd0221 0x1a9434d863b0b56)) (q (w 0xb941f286450c92 0x23b42a445ab876e 0x192623684948c8b 0x181249ec93d0669) (w 0x11b424c46058c0e 0x28a42cd4a3d861e 0x1b2c2d586e49453 0x19de34d8676947f))))) (q (q (q (q (w 0x287234dc46f0945 0x181c2d74a1d876e 0x154c27689728b5f 0x24e43054a418aaa) (w 0x207a305c2f10692 0x53a49cc7eb05ca 0x290e09080290392 0x13da111c1250445)) (q (w 0xb7423844f78972 0xc9e16c832688e3 0xc1a1e5c2db0795 0xb5c180430785ae) (w 0xc0e16b83028603 0x5d2182c2d70609 0x48c0bb41758246 0x135e25b84d682ef))) (q (q (w 0x52a0a7c121029d 0x4840a8414b8242 0x54e090815282a3 0x20a0a6c1210299) (w 0x12bc260408384ee 0x59608d816484ef 0x59a0b4c11b02d1 0x47410d41678236)) (q (w 0xf0e16983c28437 0xbc2179c2cf05e5 0xb4418d42f1859e 0xc6616883188637) (w 0x138a09dc1190275 0xb3c17744c18962 0x138625884e085df 0x4fa09ec1190279)))) (q (q (q (w 0x304508413f8232 0x28460678a0489c7 0x2182511c4b11445 0x158c00348618232) (w 0x156e2ad80068ac7 0x9a003c561000d 0x161403f40278ada 0x1fe2c3807e8ac3)) (q (w 0x6722b6c5c90339 0x173c0ce45858b96 0x7962ea81e4833b 0xd2210dc5dd0435) (w 0x18ac1a445878c52 0x172e31783488b93 0xd222e7c6310691 0x18e41e143498c66))) (q (q (w 0x175634a85108787 0x16a2288c6970a21 0x1a842b045a98d4a 0x175635085d48ac3) (w 0x9a2c1c6910b05 0x1a440f240278d22 0x166e332859a83cb 0x1fa2d6c6650b59)) (q (w 0x1a742b6407f8c0e 0x161e34e85868adb 0x16122adc69f0ab5 0x1a7c2e445858d3e) (w 0x16de34c85b68b93 0x18322eec6990c29 0x1a2c30b46078d16 0x1e34580068c1b))))))) (q (q (q (q (q (q (w 0x172a0cec68b0339 0x19642c045cb8d16 0x183e32c860e8b03 0x195230ac6590c31) (w 0x19642b146178cb2 0x173e32c85ce8ac7 0x16ea2d1c5fb0b45 0x17ec2be45bb8bf6)) (q (w 0xd4e1a980188afb 0x6216dc2db0031 0x1f4c00c42d785ae 0xb3616680188bf7) (w 0x6216cc2d90031 0xd3400c42dd85ba 0xd661ac8018869b 0x6230cc76f0031))) (q (q (w 0x1ee400c46298f92 0x18be3de80188c57 0x62318c7d70031 0x1f0400c46338fb6) (w 0x19563d080188c73 0x6232cc7cd0031 0x1f1400c46658db6 0x1a463c480188d17)) (q (w 0x6234ac6bd0031 0x5c1ad40198dfe 0x1a5e3a1835a802f 0xd6a007c00f06b5) (w 0x1d7c34b40138026 0x11c6093847086b7 0x17ea041c1250105 0x1d0416645fb8eba)))) (q (q (q (w 0xb7609382dc859b 0x18a230cc7350c31 0x1d1c31546298eae 0x18be3a5862e8c57) (w 0x18ca318c7630c61 0x1d3c31c46338ece 0x195639e86548c73 0x199232cc75b0cb1)) (q (w 0x1d4c34546658da2 0x1a4639c86908d17 0x6234ac6b30d29 0x4c44c840198dea) (w 0x1a66098847e8d2f 0x210c09888cf0459 0x33c124469d91ae 0x17d4124469f854e))) (q (q (w 0x1e52352c6ad0d43 0xaf2359c78b061e 0x149c493855303e6 0xefc188898c8d7b) (w 0x1fb236dc3e507d2 0x1ed237fc82105ca 0x1a7a3a1c2af054e 0xa9c3d1475f8422)) (q (w 0x25fc439476f8e42 0x20fa3c4c2a70422 0x19b423c47a190de 0x23bc11647b98bca) (w 0x1f0616f83dc8f7b 0xbba3e2c5231171 0xee449747c98c12 0x26c1eb47cd8776))))) (q (q (q (q (w 0x108c04d88ea8fa7 0x1f6e4f183d68faf 0x108c04d88cf81ce 0x26464dd833892ff) (w 0x235c45288f9045d 0x5640af893091f3 0x291629385529377 0x23da523c0b91319)) (q (w 0x25c07348f78862 0x292e0ae86489493 0x61a219c43308b9 0x24ba526c0e5048a) (w 0x85c4984a4f8172 0x29460c282470266 0x294e08d81190305 0x293252ac41b0691))) (q (q (w 0x1642526c5c70b3a 0x159252bc0d7000e 0x39404f808f0186 0x23c0704a5981ce) (w 0x12c2b24a5b8172 0x296c52c8a5d80a2 0x23dc44d845c94bf 0x92244dc41b0862)) (q (w 0x174c2b282170172 0x4cc096815b02ae 0x922530c189030e 0x299605c8a638432) (w 0x29765328a5d14c1 0x1172530c41b07a1 0x29a620d8a678862 0x61c12184750ba9)))) (q (q (q (w 0x10ca121c0e50312 0x2dc07044338836 0x21041e94475811e 0x197432d88a510ee) (w 0x143c1244a6b88ba 0x229442b83d314db 0x2fc07085950b26 0x29c6295853894df)) (q (w 0x676145819d0bf1 0x30c2c5c0070b15 0x6245328021015a 0x17d452680e701ca) (w 0x299a2fcc5c70b3a 0x57424c4a4d883a 0xadc21f854894cf 0x29d652e834894e7))) (q (q (w 0x29762fa85c714b9 0x118433386051239 0x22c2b1491d887e 0x29e630282ca94ef) (w 0x232253dc509048d 0xb9419c4a7d8842 0x4c3194a7f80ba 0x9a540c831001e)) (q (w 0x4cc028809f05da 0x12c05e80e4804f 0x47c23c87549507 0x30c5234a858232) (w 0x2a1e02e80e4948f 0x442544c0bf0491 0x21b2545c6ad0b5e 0x196c2fa8a8d90ee)))))) (q (q (q (q (q (w 0x7642a24a8f8cce 0xb3c1e84a9183aa 0xf40c24a9385a6 0x171c2ce804b01ca) (w 0x161c33f8276952b 0x2a660dc8a97895e 0x7540e98a7b1521 0x2a7627085429537)) (q (w 0x18d254fc56d0bad 0x9da31ac39f0b0e 0x15943084aa18372 0x2a8e167802305de) (w 0x2a963da84e5124d 0x17d4072817f0495 0x8c0734aa78b3a 0xb4416789a89553))) (q (q (w 0x2ab625984789557 0x48c25c81ef1265 0x7540e9824c955f 0x46c08c81849563) (w 0x2b62c580ac9567 0x19222c5c03f0931 0x39a55ac1d903a6 0x1f3255bc051013e)) (q (w 0x2a4c1e983d705d6 0xe0e1c184929527 0x1741774ab986fe 0x1594056861101ce) (w 0x2aa60288aa885df 0x39c07280790ac9 0x162a0c0c1810266 0x26342ed458b807a)))) (q (q (q (w 0x2aee1b18aa08bb7 0x270255ec46d08ed 0x2dc2ad4abf872a 0x11fa560ca8301ca) (w 0x10aa561c36506d6 0x2634329808f0116 0x2a9a562c9c10b96 0x14342598aa9149e)) (q (w 0x2a64542847908fe 0x293e2ce8a951586 0x2a624e4c9c9047d 0x174c3424a8586d6) (w 0x150a54ac4af1542 0x151a54cc4b50962 0x11da553c2a30a46 0x75c08a4aa98a1a))) (q (q (w 0xdac23b4ac783aa 0x2b2e236858a9593 0x14d2566c27d058d 0xdec2a14acf897e) (w 0x2ab2568c43b08c2 0xe5419b4aad895e 0xdf61be846095a7 0xce256ac02d05ad)) (q (w 0x2fc3944ad7873a 0x27f602589fc95b3 0xf4a56dc0210309 0x18a203ec08f00fa) (w 0x2b7600780170026 0x2b7e09980510311 0x61a570c59b01c1 0x279c0c44ae38b86))))) (q (q (q (q (w 0x139425449e781ce 0x2b9e2828ad095cb 0x11fa56ac12115a9 0xd8c2bd4ae98252) (w 0x1a24270457b86be 0x2bb621d854695d7 0x2bbe25784b308ed 0x92a578c5230a89)) (q (w 0x13ac4934af3817e 0xa5426588b695eb 0x2a0c23a892e95ef 0x140a57ccab70866) (w 0x20ec0724afb897e 0x2bfe276893295fb 0x1742580c897124e 0x1292581c1f903fa))) (q (q (w 0x225a582c4e902e2 0x20243828b07852e 0x4c31c4b098846 0x2c2e4038017001e) (w 0x248623089210671 0x2c362fe88770a8d 0x2c3e1648913030d 0xb1a588c157054a)) (q (w 0x248c2314b138c0a 0xab414385d09247 0x2c5616482cb0546 0xb1a57fcaff112d) (w 0x10ac1408b0d961a 0x232432882a30a46 0xf45624b178b0e 0x3940738adf030e)))) (q (q (q (w 0x2c5430085970b82 0x161c2e786510856 0x2a9c4644adf80ba 0x2c562648534954f) (w 0x2c662cb8601058d 0x16744e08a6513fd 0x199c17482e30bea 0x27fe02e84631322)) (q (w 0x2c5c356859d14bd 0x7f40fc8aa70692 0x215c2e08a74962f 0x2c6e50080e694eb) (w 0xb2258ec8770a91 0x14ac29d46458c8a 0x2c862d68114963f 0x17f4546c8571519))) (q (q (w 0x272c19c4b238592 0x26940c24b258b32 0x11b40ae847b164f 0x17744fe831a9653) (w 0x27042ce88f31496 0xb8c333865b0a82 0x248c4c8846313fe 0x1506218843b00ba)) (q (w 0x152c2c0868d09c1 0x5740ab850900d6 0x4542b782490072 0x164c2d4885710ee) (w 0xe615b80bf01ca 0x11b452583810931 0xacc498458182ba 0x2bcc12682170432))))))))) (q (q (q (q (q (q (q (q (w 0x6e423c42b3817e 0x210c159812d0306 0x19f433a85f50b8e 0x248e26c85428567) (w 0x129c25181ef035d 0x14e426585130a56 0xacc52549ff8a7a 0x13943f2846d02ba)) (q (w 0x1f9c3a2892709b2 0x5fc2b742b38f6e 0x15be30285f50592 0x29cc210837b0c69) (w 0x199c356845d08c2 0x1fb421f889b0ade 0x260c3b787eb0566 0x15c025805102f2))) (q (q (w 0x1743d187b70fce 0x29ce1bc845c8567 0x297c579c85914c9 0x2cae4e08349131a) (w 0x1f8c1f982b30fb9 0x23444d942b380ba 0x26ca596c4231367 0x149c5968a6f0136)) (q (w 0x22e428f8b2c9367 0x15bc33386ad08ba 0x1f743f589b30fda 0x5e44c1876f07e6) (w 0xacc216805d0f46 0x95c3d142b384ae 0x26ce51480e69307 0x14da514c4e90951)))) (q (q (q (w 0x29be0d789330996 0xa743a18a450f65 0x1ec458087b2965b 0xcd2597c2570e7a) (w 0x184c32f831b0c42 0x2a0c55b8ac115f2 0x13640fb85009583 0x18042a482c915f3)) (q (w 0x2b042c9859710ee 0xe5c1ca8393091e 0x2632560c43f1242 0x2a0e5418475156e) (w 0x11dc1648a8508b9 0x165c42186010cbe 0x226c4e08a830b2a 0xe5c56087ad08da))) (q (q (w 0x10fc541c921072a 0x26c45968b2f0f6a 0x1cec38d83f30f4a 0x95c3d587af0f3e) (w 0x2b52596c2b31306 0x1d0c5414b2f8026 0x10b43d98b070f6a 0x1bec3d7879f0e76)) (q (w 0x1e944d8871b12fe 0x2cb412b87ab07e6 0x1292541c2b31306 0x2cb6272854f0a26) (w 0x2cb43fe843f10d9 0x9340aa815d0fea 0x3942c9885710ee 0x128a436c2a7017e))))) (q (q (q (q (w 0x19c2a78b318a26 0x19f2599cb2d09ca 0x21b43914b358bea 0x10ec21885ce90db) (w 0x27f40c08184966f 0x6062ce85c714ba 0x2702588c1f91621 0x90a59cc43b0862)) (q (w 0x85c2ce85c71606 0x24a435686a70a1e 0xe544e0852111ee 0x291c2b18b39139e) (w 0x30c05c82e905c6 0x1512121c2a913c2 0x1a340c084e10d5a 0x10c421d8b370692))) (q (q (w 0x171c0fe8a509677 0x109431385f90bea 0x2c441cb85410672 0xaa44f080c30172) (w 0x2ca418d4b3d8486 0x6040998627066a 0x2ce41a485dd148e 0x30c21d8431167a)) (q (w 0x60612182a913c2 0x210c23d812d14a1 0x1a9c28685f50b8e 0x29462a389290d5a) (w 0x244445e81b51191 0x294428485230a42 0x6044e78395072e 0x278405c80c30486)))) (q (q (q (w 0x3920c0cb110552 0x90e523898d15e6 0x2994073831f05dd 0x17d42ce88ab058e) (w 0xbbe35686ab0c0a 0x27041c083951249 0x2ce417788f70a92 0xaa417482e30486)) (q (w 0x21dc5788b0285df 0x26a4313861d14ba 0x1a342ee84e10636 0xaa459b8b390692) (w 0x293a18fc4310876 0x187c2fc884302f6 0x150419c84250c4e 0x10ec218831f072e))) (q (q (w 0x56c177815d1622 0x29340ce45f98302 0x1aac13288ab1192 0x13642748549035e) (w 0x7dc28185010996 0x99616382c9036a 0x2a0c15983f310d9 0xa7452287ea90db)) (q (w 0x278405f8720917b 0x2ccc3f2815d117a 0x148c10b8928917b 0x148c0ce8910939f) (w 0x297621f8720949f 0x16a432f837d0229 0x2fc07285930b2e 0x165c0ff89d286fb)))))) (q (q (q (q (q (w 0x2fc1be80e50072 0xaa452e87210073 0x39245ec8bd0fda 0x17342ce8a5d948e) (w 0x1924099812d0cfa 0x155441384d91652 0xb943988b33148a 0xa9c14f82a9053a)) (q (w 0xee45304af3854a 0xe541cb85cf14c3 0x272c0c38a7f1606 0x16542cc88a50b86) (w 0x29144154b3d85ca 0x2cfe154829d105e 0x1d945948b330eb1 0x136424b4b418232))) (q (q (w 0x2ccc2aa88f30f96 0xb5455587d90c3a 0x2cfc5a08af305a2 0x125e172829d0552) (w 0x272c23b8abb14fd 0x91c2f685f11086 0x90c34085cd042e 0xb942368b290266)) (q (w 0x1caa55dc9e10186 0x7f455d87311666 0x278405f8b11161e 0x7860f085bc95e7) (w 0x2aec2e68187042e 0x2ca40998243025a 0x2aee4f080c305ca 0xa2c0c389130589)))) (q (q (q (w 0x17dc55d819903f2 0x2ca4099812d0486 0x6664f080c305ca 0x2cec21083970a81) (w 0x30c05c82e514a2 0x1424527428b93c2 0x2c3c0cc81fd0516 0x25fc1128af31622)) (q (w 0x1f52145c49705ca 0x61404481291386 0x189c2ce85c701ce 0xb944bf8aab0dfa) (w 0x186c324831a8a83 0x23cc4c28a59066a 0x19c4334866f0b3a 0xa2c1a384b115de))) (q (q (w 0x125c4f080c305ca 0x269423d428b8a82 0xd1e08c811f1566 0x1614581812d0311) (w 0xe5418d86130c2a 0x170c4e58a7f066a 0xa7c12280e50b32 0x55c0ae82e5068e)) (q (w 0x1d6c580449782b6 0x17de5998827104a 0xc7c4908395162d 0x185617283470842) (w 0xe541cb809f1655 0x244e44d8991119e 0x17f4300839514e9 0x185418f82c91242))))) (q (q (q (q (w 0xd1c44d89130842 0x5c540431f85ca 0x234419185290c2b 0x2364418876713fe) (w 0x20c430a4913852e 0x1c4448988288c2b 0x25fc2fb831f1066 0x125c0ad815702ba)) (q (w 0x17de17283470516 0x210c164817b08f5 0x2aac313861f0c0a 0xa2c24b85f705aa) (w 0x20ba2fbc2e5068e 0x19a459688770a8a 0x12c45778b3f1046 0x5540ae85f7096a))) (q (q (w 0x22f417283470516 0x2084522881e8517 0x27822fbc29d0552 0x196a2fbc5f715b2) (w 0x11841c088bd963a 0x2cac59c8395124a 0x226c2f482e10486 0x90c56087288487)) (q (w 0x1f8c3e387551036 0x206459988210552 0xa2c2fb815d02b6 0x90e54182b310da) (w 0xa9c145c3f30e45 0x278405f828a8bd3 0xa9c394428b8bd2 0x1fd41f68ae48bef)))) (q (q (q (w 0x1522436c3f30ffa 0x13642a449138d5a 0x17f425488771323 0xe541cb826507da) (w 0xbbc3fd89210726 0x1fe43fb87bb0fea 0x8941f987dd0e96 0x5540ab815b10da)) (q (w 0xa2c0ae85e90236 0x21b401c8729085a 0x5742f48155085a 0x90c54182b30516) (w 0x17a64218aee8517 0x24fc4d48b030c3e 0x29642b1861b0636 0xd1c4fe8a5b156e))) (q (q (w 0x17a459e486d85ca 0xb941a3886d0b2a 0x106c33589a88bd3 0x1a141a4831b1542) (w 0x166218dc2e50c36 0x29642b28065004e 0x2e4061831b0afa 0x66c14f89e1161e)) (q (w 0xd1c4bf85e9032e 0x29742e6402785ca 0x1961728347167a 0x1cb4032829f0331) (w 0x9c5948133025a 0xd1c1ce8395072e 0x15044bf89211622 0x10b4112872105ca))))))) (q (q (q (q (q (q (w 0x19615389dc804f 0x22b422e4027804e 0x106c2a0c2c9068f 0xe5452c8b2b0636) (w 0x2adc1728921072e 0x125c0ad815d0236 0x106c542847e8637 0x197c164845d02f6)) (q (w 0x16542cb88430c02 0x24841ca871d0636 0x1c8439682e5092e 0x2ab40ce431b885a) (w 0x7f40bd82690846 0x44416482c708ba 0x210c2d486010cbe 0x3942ca85930b2e))) (q (q (w 0x55c18d82a7017e 0x10b411280270236 0x7f41348a7c804f 0xb24163845d0866) (w 0x16a4300865f0222 0x27842c9859702ae 0x1ca405f837d01ca 0x206c3aa87c70bee)) (q (w 0x2362013c42d004e 0x9c145417b852e 0x9e1598a830486 0x3762f9859b01b9) (w 0x25fc18f815d0331 0x27820ccc2a905ca 0x6660cc80c302b6 0x90e073883b08c1)))) (q (q (q (w 0xa2e2fe88570491 0xe422e856f0ccd 0x2a3201cc2b7087e 0xc6e2c982b38552) (w 0x129c25181ef02e9 0xdf62cb89d2863f 0x2c8a238c4bb08e1 0x229c1e944978552)) (q (w 0x1bea2bec45d0adf 0x28b22f4c42311a2 0xfdc01345f784fa 0x10342bf806a804f) (w 0x114c1ce8395072e 0x454184838b066e 0x2ccc272842d0952 0x56c2d489cb1006))) (q (q (w 0x16640aa815d02ae 0xa9c07289e10b26 0x1efc22a8725017e 0x25ba035c05d100a) (w 0x132443a440d89d6 0x95c03587a68aff 0x2b7a035c0270fbe 0x23dc553845d03fa)) (q (w 0x17f430188771156 0xe4c1ca839704ca 0x56c40182ef1242 0x201c2fc818102ba) (w 0x20143df874d0e9e 0x200402e8b111012 0x2c4415481990552 0x1d3411282570f4e))))) (q (q (q (q (w 0x1f7c02e88050f7e 0x9c035880b1002 0x606013880880d7 0x66601382570f4d) (w 0x99621f82af0c89 0x140452f81f706f9 0xdd41d184ef0692 0x14a42658b0b035e)) (q (w 0xa5c468853d0a56 0x202c38282a902f6 0x2c2421184210836 0x1d3c40383ff0fde) (w 0xbbe40287bf0e9a 0x1b0c1d78aff0a01 0x1d3c40381f703fe 0xa7421685408bf3))) (q (q (w 0x17e457f8a07124e 0x1c922a0c74f100e 0xbbc2a0880b0072 0x9c0cc806b0302) (w 0xe602c8ad6804f 0x1ae05f82a70491 0x11820c0c3710605 0x130424941999572)) (q (w 0x19bc32083d085df 0x17e653984628a83 0x45605f82a70229 0x91a32fca9f0401) (w 0x92a335c2a502c2 0x158c523875582c6 0x124a436c5d10b9a 0x664456c37b06ee)))) (q (q (q (w 0x24fe34384c08333 0x281221ec43d08c1 0x27c1eb49a5817e 0x133425249c385da) (w 0x274e29f84a3099b 0xb1a4eec39d08c1 0x1a403b4a058552 0xafc0d382c080d3)) (q (w 0xafe261853480ef 0xf92160c30f1249 0x22641f24a2d8a0e 0x12840bb489988ba) (w 0x18a0f7c04703de 0x10e444c40638ace 0x27a430482f08943 0x289651288368acf))) (q (q (w 0x293e2638147090d 0x294625180670949 0x121252cc46f090d 0xfdc3b84a5b88de) (w 0x5ce0b98a1a94bb 0x11723e9c2e50fa5 0x11bc528494f929e 0x2ec062856494bf)) (q (w 0x29ce4e083490db6 0x29d61f4889f0925 0x23a253ec89f0931 0x284a540c46d05ca) (w 0x1512509c85111e6 0x28ac1ea4a199432 0x2a1617283d69507 0x2262546c46d08f1)))))) (q (q (q (q (q (w 0x104c1e94a9f877a 0x4741234413881e 0x31c1f34ab38236 0x2aee237851c9573) (w 0x382560cae10bcd 0x26c21187db8fb6 0x2b6604c80e095af 0x2b7e072805d0ed9)) (q (w 0x108c1eb4ae184ba 0xaa44374af38136 0xb4455c4aff886e 0x10dc4d34b0185a6) (w 0x2c2646e822e934f 0x11a2588c0bf0e39 0xc742514b178762 0x2c8e272854e963b))) (q (q (w 0x52a595c0a7045d 0xb445334b2d8396 0x120c1ee4b3b85aa 0x2cf6035871c8907) (w 0x21ba59fc6a10c9d 0xb44063893b086e 0x5240134b4185a6 0x1b6411f876d1682)) (q (w 0xa5c12f80b104ba 0x25f433840b18552 0xb4c28f869292fb 0x2844f64b4185aa) (w 0x2fc547845c9687 0x177c1174b45854e 0x8445444b478d26 0x17fc4528af29693)))) (q (q (q (w 0xa5c4b586fc9697 0x193c2b9884f0f0e 0x2d3613e82d11602 0x2d3e2f2866d08f5) (w 0x20d2145c28b058d 0xaa42a248358bfa 0x2d2615b8b4896a3 0x1efc3db80c715c1)) (q (w 0x1c72570c3f5080a 0xa9c47f4b53934a 0x2d5e2d685f296ab 0x2fc03582a70222) (w 0x2d6e12e878696b3 0x2ae25aec4d90951 0x2d8619a8b5f90a6 0x16742038ae10db1))) (q (q (w 0x922570cb010c9e 0xf525b1c2110552 0x2d9616782d30142 0x259c198845707a1) (w 0x19bc42889850c82 0xb4c168894d0cd2 0x121a22bc2d5059e 0x2da629b8b678476)) (q (w 0x24325b5c05901c9 0x23325b6c67d0bea 0x177c1164b6f82ba 0x121c29a81291682) (w 0x84446184c304fa 0x2c7e2618b1e9683 0xf525b8c46f0911 0x145429a4b099612))))) (q (q (q (q (w 0x2dd6142896896e7 0x1e1a5bbc0c716c5 0x191c4528b6515c2 0x1efc16882d31572) (w 0x101c36c879f07ea 0x1eea570c3fb0f76 0x1e1c1ff86d91686 0x1e7c168825d04c2)) (q (w 0x244e2fa89129687 0x1e7a44ec89d0a91 0x11f43e34b3b9676 0x149c45b8a33097e) (w 0x8fa16ac2d5059e 0xb544e981290a36 0x1f2c57f87d909ca 0x1e1c5a1876d1676))) (q (q (w 0x22405088430cf2 0x27b45a686470c96 0x1b643dd80c71602 0xb443ea840907fe) (w 0x1efc57087c30f3e 0x144c5a042d587ee 0x1f1c3ea84c30a6a 0x1edc12f878708ae)) (q (w 0x1efc20187bb05aa 0x1e7c57087c307f2 0x115c130876c88af 0x1e1c1088b3c88af) (w 0x2c0432785f504ba 0x2b7c3cf84570db2 0x2c04063864f0b3a 0x1edc22b86d90f3e)))) (q (q (q (w 0x285c5b2447d85aa 0x272c5554a178142 0x230a56fcb650c7e 0xa5c3ea4b01852e) (w 0x121405883009677 0x5ec51985130a2e 0x9c59d87d50986 0x25fc37e8adf0f0e)) (q (w 0x11f43df83f30f76 0x2b843e1879f059e 0x1edc22b86d900ba 0xa5c51940b185aa) (w 0x9c3ea8adf8a4e 0xb3c4bf86fd08fa 0x1b6402e8ae10f86 0x2b8616a87b708ae))) (q (q (w 0x2b843c38b11142d 0xfcc3dd80b10fb2 0x1edc02e847d0f7e 0x1e7c22b86d905aa) (w 0x285e5b28b5a8163 0x11f623e83f30f7d 0x190c2ce80a101cd 0x1b6423e87bb142e)) (q (w 0x2d6c058876d08ae 0x2d4a570c0b10eda 0x2304094819302aa 0x1aec105825d0f0e) (w 0x15cc570804900b2 0x1eec50b86430bea 0x1b64058876d08fa 0x1e7c16a87b708ae)))))))) (q (q (q (q (q (q (q (w 0x140c1c484fa8163 0x1f3c39f865e85ab 0x11f627784fa88af 0x243a32fc43908b9) (w 0x2cb424246bb850a 0x96c058473f8912 0x1f3e56784768f3f 0xf8a50bc2290ba9)) (q (w 0x2b3e16982d10872 0xb1a570c44707c5 0x113457a4b1181fe 0x2cb62db816895eb) (w 0x8fa59dc1c90295 0x2844324b3d852e 0xd2c1d2840c9683 0x2d0e438824a881b))) (q (q (w 0x4c00780170c5d 0xc545054b4d8ff2 0x13a410184fa96a7 0xcd25adc53d1296) (w 0x2de651e830f02fa 0x2dee1b5840f0691 0x71c5bec02d0295 0x14d42898487090a)) (q (w 0x5925bfc4c31186 0x2e06249849903be 0x2e0e04a80a90ac9 0x3c00980170cc9) (w 0xae45034b858dd6 0x31c4388248970f 0x6ba5c4c85110ae 0x14e429a81cd04de)))) (q (q (q (w 0x20411c82229717 0x2e361bb83188473 0x2e3e154843711f5 0x2e4642b89a50e25) (w 0x2e4e41f84390e25 0x20fa466c30f1199 0x33c5cac5f312a6 0xedc51a4b9790e6)) (q (w 0x28f444f83e8946b 0x3043894b99861e 0x2c6658c80e09737 0x2e7602e830f1091) (w 0x12625cfc43f08b9 0x2e8608f811b061e 0x27ae08c811b13d5 0x11e25d1c2e508f5))) (q (q (w 0x22c41f24ba5897e 0x2e9e02b80e69163 0x22da297c52f1219 0x26e43a44ba98992) (w 0x149c46883fb0de6 0x215c2cd890d0eca 0x46c0c285bd0b8a 0x9743998119023a)) (q (w 0x95c39d84070d9e 0x17420287448de7 0x1b3c12e87330de6 0x31c12546f3880e) (w 0x51e0a389d69373 0x1d1402e80650e25 0x1b3c08d874d07ee 0x1cec12e873304be))))) (q (q (q (q (w 0x2e4c3a4471384ae 0x39402e874507fe 0x92c2f9859b12a6 0x97c3678713018e) (w 0x95c39d811d0236 0x97439986f30ea2 0x1c4e2728a068de7 0x1d825c9c39308c1)) (q (w 0x46c4dc46f38de6 0x5b451449b9823a 0xe361c683269453 0x13944e94bab894a) (w 0x230445089b8975b 0x2ebe37987370232 0x8b25d8c27d11e1 0xb0c1164bb39196))) (q (q (w 0x171c2b98ab314a6 0x4745d0867d0bea 0x294e37987370232 0x257414e87130ec9) (w 0x1bcc39b811b1566 0x17b446b8bb29567 0x1cdc08c811d1566 0x17b44ae4ab38de6)) (q (w 0x147c29385d50eca 0x1cdc08f811d0236 0x2acc3ac411f8de6 0x1d841db811f14a6) (w 0x47c2048744823f 0x9843998baf0d9e 0x38208fcbaf0d9e 0x179c2cd80a11736)))) (q (q (q (w 0x1b3c379873713f6 0x47e08f873b04b6 0x1d6608f83fb0e91 0x25de21b830f12ed) (w 0x2e3c3b285271765 0x17d446b89530d5a 0x26e406385ed0be6 0x1bcc39b8119023a)) (q (w 0x2e6c07241198ec2 0x27aa08ec05d0b36 0x964399811d0b8a 0xffc3a281190e76) (w 0x47c3a484030d9e 0xf7208cc7590ea2 0xd84215411d8a2a 0xddc283893a823f))) (q (q (w 0x23741e9475195a2 0x1cec5c885de8eb3 0x984367825913f6 0x46e37987370236) (w 0x1b3c3a280a11339 0x4643a683f907ee 0x179c2cd86f30e6e 0x1b3a08dc11b0e66)) (q (w 0x1d3408d89fb07f2 0x46e37987370232 0x1d3408d83f30e91 0xe2427b41198232) (w 0xc0208dc4fb0a06 0xea428146cf805a 0x1e7c36c46f38992 0x1b62399cb650db3)))))) (q (q (q (q (q (w 0x12bc5bd47379556 0x10361ab840c8e77 0xf422bdc3610af5 0x13c3e68b8314aa) (w 0xcc419a8397072a 0xd223a2c1190152 0x25323a4c41b0842 0x25c53b474d88da)) (q (w 0x145424147618232 0xa5c29c853d1392 0x5c59744838166 0xcfc28084ef0ecb) (w 0xdc40a783030322 0x72c1ee81af005a 0x145429585290242 0x23444e4853d097a))) (q (q (w 0x1b72059c0b3052e 0xf520c8c6bf125a 0x162c498479f942e 0x8b40ea826700f2) (w 0x252412581830462 0x8442fa85c70ae6 0x8b2496c11902ba 0x15cc4968183036a)) (q (w 0x24b60ae82110b8e 0x2ad40f181e10305 0x158a0f0ca4b02ba 0x92c011858b00f2) (w 0x210c42b823108f6 0x8442df85bd11ae 0x4c423682410162 0x8c2498c11902ba)))) (q (q (q (w 0x8442b9892d0036 0x2a82496c2410162 0x19c423d847906ce 0x24c40c28183125a) (w 0x5742e8856d0cfe 0x4c410881e108da 0x78608c8a4b0962 0xf0629283c10a21)) (q (w 0x1f22498c367152d 0xf0428889e90772 0x6e40f089310a4a 0x11ec23c832b06ce) (w 0x904058892d0ce2 0x60c52584b10b02 0x57424c8185006a 0x8c21e0c11908da))) (q (q (w 0x12c0c245118272 0x4642b347c982be 0x132c10485028acf 0x43400580f6925b) (w 0x2942498ca43029e 0x14a4468499d89ce 0x27ae19f84f89373 0x28f24fdc4710a39)) (q (w 0x2de423d463d8c7a 0x23cc4e5866d142f 0xedc4c4863b0c7e 0xdc429e4a5388da) (w 0x215c4288b4294ab 0x38c4338ab894ef 0x2a86063805d061e 0x26241ea8b830e91))))) (q (q (q (q (w 0x2ec1f34aab8232 0x8c2559c30f077e 0x219c41f4ab5969e 0x115c2ed4b2f81c2) (w 0x125222bc1190402 0x7640ea85db928e 0x124e187849283ab 0x31c071494788da)) (q (w 0x2b7640e8adc9687 0x14f25a7c5270a39 0x290214ac4cb052a 0x249c27681cd1716) (w 0x14d42648add0892 0x1d5c40e8af5112e 0x2ec1f24b658a4e 0x2ec18a892e96f3))) (q (q (w 0x24be08c883f07c6 0x92a5bdc30f07cd 0x92a5c8ca3d166a 0x2aa5cdc0cb0432) (w 0x2ae08c89e90b12 0xf7209fc1b3027d 0x10e440545898606 0x10dc3984ba1887e)) (q (w 0x12a25d0cba10e4a 0xadc47d4baf89e6 0x9da5d9c0cf088e 0x142c23d8477037a) (w 0x32c06880aa976b 0x210c34b4bb7818e 0x91c01e80d49773 0x33c12640d58492)))) (q (q (q (w 0x11042a14bbb856e 0x110c1f24bbd8a42 0x186c18c44438182 0x2136109884c8c37) (w 0x3925dfc51907b9 0xd8422e4bc18182 0x4642b44bc388c2 0x288e08c8a228ad3)) (q (w 0x27a24ddc1191375 0x46400349e98232 0x156e08c855a800f 0x15923e6c1190f99) (w 0x4644c645658232 0x158e08c8562931b 0x174a2e8c1190ba1 0x4642e645d38232))) (q (q (w 0x15b608c856c8b9b 0x1b6a2c2c1190b09 0x46454946db8232 0x295e08c8a569527) (w 0x2322553c119154d 0x46458148c98232 0x67608c819c9607 0x2b2562c1191589)) (q (w 0x46455140ad8232 0x2a5608c8a949547 0x21b2523c119148d 0x464539486d8232) (w 0x46608c8b8294e7 0x1b825c1c3951191 0x1b7a5e2c3f30806 0x25a25e3c7ef07f2))))))) (q (q (q (q (q (q (w 0x2f26157843f136a 0x2f2e2b185b902cd 0x47c5e6c5cb0ca5 0x44c01b8564979f) (w 0x28c07e80910222 0x44401b811281fb 0x47c04a811901de 0x161c2d1865101fa)) (q (w 0x11845e1837b0692 0x17f42d484b108ba 0x174201bc6031156 0x263434440ef8ac6) (w 0x24ec1c0831109c2 0x2f145e340fd906e 0x1efc1f987ba8227 0x21444528acf0e66))) (q (q (w 0xb1c2fe85ff006e 0x23dc2a385231792 0xde21f82af0a92 0x1dd208fc0a112d1) (w 0x13f21bdc8010262 0x2c4c35644fd89ee 0xde15780370b47 0x1d3423c836704ed)) (q (w 0x4322d4c13108da 0x2c015802901ee 0x1844f485768d13 0x10bc20d857c959f) (w 0x2f1e21b85489627 0x26c5e4c0c7165d 0x3c009868a97a3 0x13e25e9c813002e)))) (q (q (q (w 0xd225eac4c9074e 0xfc1bb8bd78aca 0x116401182eb00f2 0xf4c1e883e3107e) (w 0x1aac452891b1156 0x10dc1db86a70d52 0x2f6614f8b029237 0xcc25edc2c70596)) (q (w 0x12525eec3950616 0x4c41184bdf8a1a 0x2f8e28b853497c3 0x2845f2c0990e05) (w 0x26de09189b697cf 0x288423b4be98952 0x34e2ad80d29443 0xa6a5f5c0c1165d))) (q (q (w 0x27025f6c19f034e 0x13825f7c435085e 0x2d541244bf183b2 0xa145954b55854e) (w 0x2fce1708bd69657 0x2fd610880c70491 0xd4424286cf090d 0xc9a5fbc4bb096e)) (q (w 0x177418c4045808a 0x33c32643199382 0x2fe60ae89488bbb 0x38a4ecc15d13b1) (w 0x14342494bfb8142 0xac40df81e097fb 0x235c1088bf9045a 0x11e42de88f310ae))))) (q (q (q (q (w 0x11b409885bf1086 0x25f64be847883c3 0x60a5ffc89f106d 0xc2425441e183c2) (w 0x300e0638a769803 0x186a602c0c707d1 0xc244fa461b8aca 0x143c55c4c0784aa)) (q (w 0x2df42424c098496 0x12dc0d18c0b890e 0x32c1f24c0d8976 0x30461d884f8981f) (w 0x12dc25c8a511026 0x31c24b4c138976 0x2bfc1f44497886e 0x304c1064c15886e))) (q (q (w 0x2702609c1a90346 0x2634055841f084e 0x20740a08486982f 0x12ec25b81ad0352) (w 0x29b65368ab88283 0x12ec25c818d0949 0x82c36244bb9826 0x26be4d782548d8b)) (q (w 0x12e450382590579 0x6b641681ad0352 0xcc2416c0a117d5 0x1e640a082e51332) (w 0x192c2fa89cb17ea 0x1ec41548ab90c9e 0x1fa41db830f04b2 0x10143fc86eb100e)))) (q (q (q (w 0x12e41fd840707ea 0x20940d68831096e 0xe436241418976 0xfdc31087e905ca) (w 0x125c16488070c02 0x264a01cc2a903ee 0xd4425c84090416 0x2fda1a8c4b706ae)) (q (w 0xe4403881d07ee 0x7dc1a886eb092e 0x174a01cc7f91026 0x1ec21a8c27f0506) (w 0x50401c835784b2 0x20da01cc1ad1062 0x188642888771082 0x201c375849706ad))) (q (q (w 0x204c01c83f30806 0x6b441881f70282 0x506288886c8073 0x6b60ae813103c1) (w 0x78610982151375 0x162c046898d1671 0x39c2b5846105c6 0x166c455847b01ca)) (q (w 0x16f42e2884311e6 0x11b409881890b7e 0x1e64606805d103a 0x12b412d82570dd6) (w 0x12ec41281f70fa2 0x17458743578efe 0xfe44668806892f 0x57415484970dd6)))))) (q (q (q (q (q (w 0x204c3f483570f62 0x13e41c983b1075e 0x20940fb84b70972 0x68c106877f0976) (w 0x17321abc0390352 0xb943a644ad89ba 0xa7405a82548977 0x12dc25c8c108d8b)) (q (w 0x1dfe1878a248dd7 0x1e6618b80d1145d 0xa74216839311a9 0x204c2a8854f09f2) (w 0x8341ab88310dd6 0x12e425e81a30072 0xe60fb84b70352 0x6220d1c0c1108d))) (q (q (w 0x23cc3bf41a980ba 0x1354324420d90a2 0x23fc5fa435792b2 0x12e401c84fa897b) (w 0x1a942a44039896e 0x31c1548aff10e2 0xbb449744b7886e 0x158c2dc44b987aa)) (q (w 0x24a23bfcb810dd7 0x2bfc60a88710922 0x31c15484b7086e 0x20dc28584928f63) (w 0x11dc31283308fa3 0xd1e1a382ca8c4b 0x1a923f4cb1b0595 0x19dc24946a590e2)))) (q (q (q (w 0x2fe4450822c8927 0x4c411647f98422 0x204e17283d4900f 0x301240ec08d10d9) (w 0x2e40704825886e 0x233610b82469063 0x235621d84db0a85 0x23fe05082e511f1)) (q (w 0xc3c1de844107c5 0x264e2b18b029253 0x289609681fd0311 0x28be09982ed08f5) (w 0xe5c19c836508c5 0xb8c5648462961f 0x156c2ec4bf7872e 0x17661008053009a))) (q (q (w 0x295a602c2a315e1 0x17419c4c0d80fa 0x17340ad898c9827 0x2ec06285649833) (w 0x307614e85549837 0x118a60fc2e30661 0xcc6044c218842 0x16d2604c0c7006a)) (q (w 0x17422c2c1670b0a 0x2a5a611c2ad0546 0x141424a4c2594d2 0x33c438869e892b) (w 0x3444c64c278872 0x1e660b187989853 0x35606a80070b21 0x64a2c8c2e51145))))) (q (q (q (w 0x4b42e8415382a6 0x159418b83e69147 0x2c1c4144c2b9836 0xf42616c70b104e) (w 0x1a4a564c2eb1592 0x66e25a819b0436 0x270449783150705 0xedc003898d0336)) (q (w 0x10a20cdc8f310a2 0x21a1c1c5cb0ca6 0xd142144087815e 0x172e5c683e2815f) (w 0x30be062804b01c9 0x292c5cd84b117ad 0x74c0b44c3182ba 0x1d220b4c1850312))) (q (w 0x1040c24c339836 0xa5c2938710986b 0x61a61bc8c3057e 0x182a09fc185027e) (w 0x38c1bf801f0656 0xd9441f841307ce 0xcae1db83d307aa 0x182e09882850465))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,8412530502476195242009),(27,572010483016966175),(28,235),(34,963883583378350217),(49,2150158270771006118234128973406212),(50,247718872306884616),(51,127006949040225),(52,7674638256168252801039),(53,1396146124410314777),(58,1400671166997774358),(59,17047216310),(62,12544200348019135275027),(63,130869245464505973024653331),(65,100067639189659),(67,63475284052849770200481939),(85,163423802254450952530827460612),(86,207993875794555023565875363844),(87,12839366271998668406812),(88,1491011),(89,1139536064345972893),(105,163424406791147737239764647940),(106,421964425521710937570674693505602948218884),(110,1400633229484130312),(111,1950072384023330824),(119,262463237744553761983627837444),(126,3813600310836138461948333715317828014259191812),(137,5772050456),(138,10551960978765486694414),(140,15089819494550180372486),(141,1144044063160664238),(142,138003005079700),(143,3136225748696426758169),(157,10773132750418941878276),(158,10773348923201055662084),(159,732948758531360015135107252228),(160,1900524953319499691610939065681275752275786290126536212498),(163,1139536614974202029),(165,810742502202318980),(166,1026919682631073957),(167,1026915284316102788),(168,1026919682362613892),(169,564555066070044689668406050948),(178,10846928735012546469894),(179,10847144907794660253702),(180,732949363068065805943653335046),(185,1040457421293019271),(186,819750800968704134),(187,1035923583082487942),(189,139101979713693),(192,1067478469435760772),(199,117111814414470),(200,900803498021822473),(204,13209454080476299665487),(205,309052699733092755996385035154167713193690406538231812),(206,32038784983802034472189980),(209,3468379737509964488712),(212,10920801280799883427865),(214,38387195256937462955900969),(226,15973613741),(234,108210298300736012535848998),(238,1396146124410445839),(240,2150190453584401461496005454520324),(242,128452426897000134244352014),(247,131404995559591),(262,15237474527328594370598),(269,14757656497436332810258),(273,837769598330101906),(282,279256165802983460),(284,102266796662933),(289,3579091732646768836616),(295,215426352397781691466688806934),(296,1441250840832041012),(306,572017632325533727),(315,200118431744044),(316,124258908332187),(325,279256165937201174),(326,8633927506343123763357),(329,3579082725450735730756),(330,16980025517),(345,1860056471401062422),(348,9408893424920318804130),(351,16980590821),(352,31133418946813199999639560),(358,80273342496835),(362,15839387824),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(375,906280312266797301755026128942),(376,11953940561512800755716),(377,11953940565911115702276),(384,954875284611965060),(385,1026932878649892996),(386,1026937276696404100),(387,1026937276964839556),(396,2150187984958800258232302042628102),(397,1265581320588156950),(399,8523413684433464918150),(403,963883583378350214),(405,465562775817001839479646700767038520082452),(419,436900847075950640),(420,15053020595190753755202),(422,923326993851793540),(424,1842030525804879918),(425,932334193106534532),(427,33249260523574189116170278),(428,986377388634980484),(429,119860593524899),(445,8412679160296561352741),(446,18858098736),(449,262472305979671133941301526556),(454,1076477972109123718),(455,1387176309222187028),(480,59488956659663841706005026728650768388),(481,14757800630218742456338),(485,981902380739747986),(518,1148556458747240655),(521,1531276106215890964),(524,1139532766213980314),(537,1585320401255964703),(542,1585320400517718047),(545,12617982821817683009561),(555,1176501089039917271056484411686916),(559,1873550777609060432),(568,15436906723),(570,1261054626988498963),(574,129756265054383),(577,1139536614101786781),(585,15532653962653879427145),(586,1612356293946564646),(587,2693503884329522348057),(591,100064081469494),(592,3579082729299630088214),(598,119688342114800850189107244),(603,4685968444013389733913),(604,2096708327793159494998872281430406908870143827015645691910),(605,107598198429891477224464425),(606,3210012724991399206937),(608,1648386740299874350),(614,1071983720075419774),(617,226501073223688),(618,2941225),(619,1135037413527748780),(624,1648378493358686254),(625,103367843513964111937658905),(635,1144045712428351662),(638,76775497444674020832575662),(648,11363649242107861958661),(663,1337638912008798246),(672,1607835650211070020),(683,819702964561322007),(684,572004987136565279),(685,1769950938648330244),(686,1540278906014556182),(687,3579082729298824781846),(688,126033542186047456325828627),(689,1823994134176776196),(690,1842008532686258180),(691,247610980104290664207699984388),(692,945824577910286286126261583916),(693,1261037034399662085),(694,1751958533056086060),(695,1589821251701587988),(696,117661233758292),(697,3547445),(698,103370500200900595173212185),(701,1878056575655616589),(702,3579091739247865643028),(703,17114833101),(704,13208332683068297371689),(705,3481873),(706,262474118076930293647676858374),(707,14352044320389790793794),(708,68916630976877348584063108),(709,1612345298024325127),(710,2629943),(711,3252503),(712,13134536690778379984932),(715,3449113),(717,3514649),(718,3547417),(719,3186971),(721,25703202876),(722,3416349),(723,3514653),(724,110025384130638026612506665),(725,2048756128993477216217928327995414),(726,3514655),(727,3547423),(731,3252519),(733,3350823),(736,3449129),(737,3481897),(739,3547433),(740,14499618272979467206722),(741,6937391252185562132846348513902598),(742,1783483730447679532),(743,14942340130748496445506),(744,1819512527466643500),(745,1842030525603495980),(746,1878068121400131634),(748,12130544221903226470881691335905116169),(749,108210298332287599078989862),(750,255041945254946268964603609119),(752,2531609),(753,2287666510257906286612),(756,626473224457558381117762609206),(757,1720444884831887391),(759,3137847),(762,3547447),(763,139104999022653),(764,193520556802127),(765,80273342496875),(770,3547457),(771,3285317),(773,11363649242107258052628),(774,3285319),(775,3318085),(778,1144034165945630846),(779,3318109),(780,756685010740740136),(781,252563344724350999821138575364),(784,124826276812127629019258942),(785,2810165),(786,32644723813294625893433412),(788,1026900988382969956),(789,900800198816596040),(790,1955580071587468181512),(791,954843394345042004),(792,138548264091780),(793,1143994578694602878),(794,262470492148165809933201719312),(796,963850593599782998),(798,12581143384562709635110),(800,3514709),(802,572017632124321840),(804,1612349146651205670),(806,255041945254946268964603609110),(810,819735405523927094),(812,1035908187637710950),(815,1585320401323089951),(817,1031448573240713380),(818,684627416702812184),(821,1396172513025081391),(822,3481957),(825,127008760193063),(827,3449191),(828,3481959),(836,8043627195132965789829),(837,1008886589873487968),(840,810728206269186100),(841,1860053722890649650),(842,657604719426961424),(843,107605761626495690282967060),(844,13134568224770857803817),(845,130857387729094),(846,15385039458423552778281),(847,1396163716932059167),(848,1950092727203282966),(849,3137893),(850,115767265224433358701256726),(857,8486403092793753395252),(861,226503556505629),(862,1148557008100081846),(863,900799093062967305),(866,824256599484260375),(871,954875284611965093),(876,548888),(877,983027757818548728225922727940),(885,1328598175166021636),(889,139103322087600),(895,9371972920119111884869),(905,140204712976574),(911,80273342496798),(921,186922681524277),(923,180324806451241),(925,15053034108739421585474),(927,8449626707038980866180),(929,139650191056927),(930,3791573151829844753678697739414803464728158229),(932,123314344747336099095494722),(934,13134545706772720951337),(936,945892588104301574292467490895),(938,11437445226701466550279),(940,1391662868097286164),(943,1396163716932083743),(944,14942159953224739758086),(946,8634058124478226407589),(951,109963377180735),(959,59485042142221567771490256506192969732),(964,3210003715043230998548),(972,13209409044479287418887),(975,8458606640825314068308624958464037),(976,38386863152510234679238678),(984,38387896242242555199545369),(988,1391671665264181284),(990,270245118056202276),(992,117112082432069),(994,1720444882952609847),(996,10920936384940078211079),(998,262468981064678267941168398340),(999,13135221328632657756228),(1000,108211478923908318638039113),(1001,102762421323924269040902169),(1003,3579051200253008257049),(1005,3394583752915957235732),(1012,270242367599181832),(1020,31132127521588059002183716),(1027,11363649245956354228265),(1033,12544240880419607224340),(1038,28317776302989068642130713966038496449290116964356),(1042,103367843486942513972305945),(1046,3468379745757778141209),(1048,1261038133911388179),(1050,226503422304287),(1051,12618036868861838114889),(1052,12618036870511105556559),(1053,2892057),(1054,3579091739243838603272),(1055,1540282755446382614),(1056,1720444882952806462),(1057,3416421),(1058,1265563178176659478),(1059,3468379737509561810952),(1060,3579060201952221798408),(1061,12618009843414641926169),(1062,11363577188362718978073),(1063,11363577188362450542617),(1064,3383639),(1065,2810185),(1066,31133308234815862091358230),(1067,3383607),(1068,2547993),(1069,2287643992258225815572),(1070,3136225745947647483926),(1071,1261048029516038149),(1072,28318010464902690997973752619012672195767316824068),(1073,130857387319462),(1074,1261055728110739476),(1075,2810137),(1076,1265563178176757782),(1077,28412966863747914364272657),(1078,3456759802610970293228846808983953707041439748),(1079,12655038443398636167190),(1080,1540282755446104086),(1081,11437373172956055117855),(1082,17114833132),(1083,3383679),(1084,12617964806318856790047),(1085,4685864854623212724255),(1086,1387154318519672857),(1087,129754452705332),(1088,130304208306228),(1089,130306355789908),(1090,1612349146651205702),(1091,98961684234292),(1092,5637734424),(1093,10268442696),(1094,6443040792),(1095,2810197),(1096,139648245416032),(1097,17114833125),(1098,2576140874392781259207890914787391),(1099,17114833084),(1100,3579091739247999860758),(1101,572010485097603134),(1102,4685968444013859700798),(1103,2941271),(1104,2548021),(1105,122105418945716624359235621),(1106,3416405),(1107,2892117),(1108,139103590695108),(1109,3514721),(1110,1612345298024800335),(1111,169878707732528),(1112,115465033918161135642271766),(1113,29319919527918515213860884),(1114,10268082216),(1115,140204713017532),(1116,1720444884831944759),(1117,10920927384338228887560),(1118,1589840494832894014),(1119,98966314745908),(1120,11363577185613537116185),(1121,16980418748),(1122,139104060145843),(1123,20871364656),(1124,262470492037476332793191841836),(1125,16980590653),(1126,1396149973305188390),(1127,3394583752915957219336),(1128,139104999612573),(1129,23689936944),(1130,14093884496543895789647),(1131,3416373),(1132,16980222140),(1133,2213848007114865426452),(1134,2793781),(1135,1535756613347213332),(1136,25692699239112873404039188),(1137,25692699239113973116993556),(1138,10268360776),(1139,2924885),(1140,30528992889958886600376340),(1141,3579082728199984545812),(1142,3137857),(1143,20737130544),(1144,16980082797),(1145,3383655),(1146,2941285),(1147,1720444883154198590),(1148,15384967400829514850324),(1149,115465033918152339079282710),(1150,125909249663140),(1151,126034243319974085320417305),(1152,1860016886029533206),(1153,175937834057788),(1154,116553870114840),(1155,99516003303448),(1156,3624304664),(1157,116553870131224),(1158,1396185707164614694),(1159,27649359932),(1160,571990141716283430),(1161,1400689310483333182),(1162,1017933926738911410),(1163,1387154318989631508),(1164,130855374217392),(1165,63639366426696328461942222926344003650),(1166,572010484359102495),(1167,1531274456545656883),(1168,3579091732649990455304),(1169,1720506457818873950),(1170,3579091732649990471688),(1171,140204713033950),(1172,12618144960200965808201),(1173,684594975807307799),(1174,139102180974737),(1175,31240779577655527425639675988981227375052806209540),(1176,4624929188316085767854326434472084),(1177,9335106447525834768546),(1178,138544975437911),(1179,1387141674270367780),(1180,1135032463845400645),(1181,12618144956902162448454),(1182,25692699261640218597556232),(1183,1765480330611507246),(1184,6715317457704702353462),(1185,175930383720496),(1186,1139536614974398628),(1187,13208364209366677250121),(1188,1396149973036736550),(1189,9335106447525364908189),(1190,13134536697924198768681),(1191,4686022487209388245054),(1192,3579091736498750930966),(1193,3514711),(1194,2810167),(1195,187468410421256),(1196,10920927384338698674214),(1197,3579091739247999860806),(1198,1396185707164639270),(1199,23689936956),(1200,1139534965237235890),(1201,12544222866021097578525),(1202,436900847075967036),(1203,1540282755446382662),(1204,279256165802983444),(1205,3210116313280386670617),(1206,180871340670984),(1207,9298230998519091167436),(1208,100067437764742),(1209,1148555905367113890),(1210,1544764912113598486),(1211,2576121064631516120094526006411289),(1212,900767759061950487),(1213,9297595910146922586120),(1214,32644723813277031559643172),(1215,3579051193653321211912),(1216,6198808610442332807177),(1217,109963310071862),(1218,3514697),(1219,2924887),(1220,12544240884268099321929),(1221,810733700538114069),(1222,1787965337157812228),(1223,228700096462856),(1224,1720506457818644542),(1225,262463237744567271133242507268),(1226,1531274456545517588),(1227,1396220891536605206),(1228,15973843025),(1229,139103590695076),(1230,127008761307233),(1231,7379400237759766667285),(1232,4685909894469455069254),(1233,1261030437330010129),(1234,1396146123605008409),(1235,12987079838376353505309),(1236,12101392913613734617113),(1237,8412616116498780954676),(1238,89464237222577360865640473),(1239,84631817960028651342995476),(1240,8412616117598292582454),(1241,196264503443464),(1242,1720444882952634419),(1243,8634116660276118233255),(1244,139102919237789),(1245,2150190453584585897409895756611588),(1246,9371909852130196578344),(1247,15973589168),(1248,14610298737421724516418),(1249,12544240884268098854917),(1250,756674562896945192),(1251,11363577184513824161817),(1252,1139514071965794452),(1253,3481929),(1254,279253416688271382),(1255,4685896367176019271718),(1256,846776246755033139),(1257,140203706343650),(1258,3579082725447514095624),(1259,1139536614974136484),(1260,93695551328666361425813529),(1261,118207701319704),(1262,1585320401457192977),(1263,4685720713594532995080),(1264,2287643984011888607240),(1265,2793753),(1266,12544222866021097775172),(1267,1771072098453726330888),(1268,1751936540138848260),(1269,130857723044037),(1270,3210116313280386637844),(1271,138544303775767),(1272,26297162157928486757777430),(1273,8523404684932469547160),(1274,1540314091997552710),(1275,15975263202941212065817),(1276,3394583760612538630164),(1277,1126026365982359730),(1278,1261038134985170951),(1279,9335106470616719917218),(1280,2629913),(1281,98964569841716),(1282,175930383761463),(1283,140204713033918),(1284,117651435364375),(1285,12618144956902162473030),(1286,10920801280799883444249),(1287,945894393560854486646461612094),(1288,1396163716931960863),(1289,15237506057473788264470),(1290,6715317451105014849557),(1291,59490174161313684644864531690544463913),(1292,1616862093402554430),(1293,127008962560166),(1294,3468402264857574031380),(1295,841868142126996347231526092820),(1296,32644723813290777401393160),(1297,314470321470415540720478142508),(1298,1333121018059104264),(1299,1544774809060671496),(1300,127006881996969),(1301,1535786853340037188),(1302,1540298698834763798),(1303,13134536697925339521029),(1304,1603389776018030628),(1305,139105000005820),(1306,31133566489239492302766102),(1307,140203706310846),(1308,255041945254959779763485720598),(1309,42207329826773290085330919903975489558),(1310,13208332683068834390054),(1311,310363441660972703317831674054686219108374),(1312,1148539963522252962),(1313,125355601207437),(1314,140204712902846),(1315,14647012062339038109700),(1316,1261023840260128773),(1317,13208364209366676987945),(1318,1585336894333083677),(1319,125909249466541),(1320,130857387704417),(1321,255046176864326375480163336233),(1322,139101979844796),(1323,212945636025492529259076435972),(1324,129757876101284),(1325,129757876101316),(1326,118208774864936),(1327,130857387728993),(1328,1531277205727518788),(1329,1396149973036482579),(1330,1396149973036507155),(1331,13208332681418425950249),(1332,1585336894333083733),(1333,38386973864503724162400276),(1334,846844681832268996679970267158),(1335,76473782516606729610182818),(1336,16980082875),(1337,465523892125557326400555437718122614956036),(1338,33249260510085932839911446),(1339,15237433991081509568534),(1340,29058629680),(1341,1396183508611162150),(1342,1544791303614152742),(1343,99135643833552435346219033),(1344,31133566480230643780583444),(1345,32644723813297375276466196),(1346,12544240884268099248148),(1347,1261048030589820950),(1348,11437260579116744433689),(1349,14130629332913430413334),(1350,1603340847884836900),(1351,13023973324872827199510),(1352,1720444884831576111),(1353,6896281739058667973788143892611076),(1354,4021732513529488326700),(1355,4021795574921199894572),(1356,210015244607582),(1357,14094708658021262041135),(1358,945896811412547758550583722030),(1359,3579091739248268337174),(1360,255041945254959775914255392788),(1361,25390246441303524251942918),(1362,9335092954868961230902),(1363,63473212927221098099327446318045315116),(1364,1603340847750348851),(1365,3791270980257251462960290220463081835398078470),(1366,195720251220004),(1367,1139542110049312935),(1368,1396146124343336982),(1369,12618036865012607426579),(1370,30528992813381748808515604),(1371,1261054627659587589),(1372,12617964804669589348377),(1373,1126026915805282482),(1374,1603340847884836932),(1375,980480551227314684194674253890),(1376,169876224393236),(1377,1603336998922854436),(1378,17614157431096058850378155918396276740),(1379,10551960975468025602070),(1380,107606942186589563183054925),(1381,1612345298225651719),(1382,21476384830),(1383,178283314408939000453610389508),(1384,14094897809210108289103),(1385,12101501004952929615880),(1386,108312969494662),(1387,3579051193653321211926),(1388,1261037034668236822),(1389,10920657160112907026437),(1390,1026940575633997924),(1391,1148557008569802909),(1392,12618144951404268666911),(1393,1914056232663302152),(1394,140203236311206),(1395,14094897809208564785231),(1396,1603372184301772868),(1397,1783486482179801134),(1398,14093884496543492988990),(1399,195720251220036),(1400,1720444884026376251),(1401,12544222866020157857817),(1402,140204712927439),(1403,140204712566957),(1404,13959553073),(1405,13960085613),(1406,194065480204296),(1407,12655038445049581330454),(1408,139103590326429),(1409,1819512527466668073),(1410,127008761110703),(1411,140204712566941),(1412,25692699239116721896177684),(1413,981902380337037398),(1414,572024229194088508),(1415,12987985061900783788040),(1416,1441203012210237461),(1417,3579078225700204462100),(1418,16980590797),(1419,123709957603473),(1420,279256163923705876),(1421,176473294143496),(1422,1071983720075485385),(1423,139103590383803),(1424,15827729787694709129230),(1425,140204511650014),(1426,1265555480655724552),(1427,1607807609510068232),(1428,31133566403654604560826376),(1429,1387155418031472669),(1430,14647174191377277050886),(1431,3468379745755899019284),(1432,138004683088070),(1433,140203236507745),(1434,2941239),(1435,122408425186410819356295234),(1436,119688342092277903713206338),(1437,810740302977540228),(1438,9334867750697129189524),(1439,1544768760739938326),(1440,10330568541177865740313),(1441,10330568524683177787400),(1442,38386973864503722148880409),(1443,36875853429412795251048468),(1444,11437553313092724842521),(1445,11843246591219194896409),(1446,981901280825409620),(1447,1148557008368713906),(1448,1720444884832075831),(1449,103367843513969610435764303),(1450,270246217567690774),(1451,2547999),(1452,3468235611326772363289),(1453,76473266007797403948957853),(1454,127006881923183),(1455,12138349458753141006361),(1456,215426352508498191853126098952),(1457,1396185707164639254),(1458,1148557008503054436),(1459,1062975421308969141),(1460,9335178530961617600693),(1461,1261048029516054545),(1462,1616862088905768998),(1463,38387195238940657773371433),(1464,127008962543780),(1465,16980476115),(1466,279252317310787604),(1467,11437553330685045284889),(1468,12617996332616565071891),(1469,12618036865013211799574),(1470,887308094182588581),(1471,139103590318248),(1472,886453927976544622506294968326),(1473,17614238560735380151456110419145769004),(1474,981897982155882520),(1475,77078356124919273377595554),(1476,15237433991081979469849),(1477,9335178529859555410082),(1478,12027736547755672788998),(1479,115465033918153988346667030),(1480,255046176679795867854066466838),(1481,193528073035870),(1482,1400671166997897238),(1483,28412966877252667945951263),(1484,31133566520765789206003734),(1485,1396163716931960851),(1486,31133418915280303409061913),(1487,1585336894333091871),(1488,139652338819167),(1489,13134536697925339783204),(1490,1603411766250586148),(1491,1261030437329993745),(1492,140204712763580),(1493,69823804974946436332699782),(1494,17114652898),(1495,1148544911861473446),(1496,16979435581),(1497,14094852773211485429791),(1498,13430833022658805334084),(1499,215421516141055859897210675204),(1500,126041880375618785197236244),(1501,11437553330685045162015),(1502,1720444884026613847),(1503,124808865546388),(1504,1261055726500126728),(1505,193520556818509),(1506,14294892568),(1507,14093884489946423287870),(1508,3468379745757912309780),(1509,252559716987521837668862312452),(1510,12876304794493026664514),(1511,2150165702038314504837535380291612),(1512,3468379745757912342553),(1513,1008926177124515936),(1514,139104194502857),(1515,262470492037476332790507159556),(1516,14905446627756126642217),(1517,14906410421716219519017),(1518,12101501009351378804804),(1519,1612349146650796070),(1520,11363649242107862130708),(1521,16980476083),(1522,7822122094977765023765),(1523,954848886466486293),(1524,71939720383737310022566057),(1525,3468379745756301697044),(1526,103915929854108),(1527,119687567288493311217205314),(1528,1648378493358686257),(1529,17614096571487847391846150224063021060),(1530,11437373172956055117849),(1531,107607384908447333017559113),(1532,11437445230550093045801),(1533,10330559516384411435016),(1534,13208364209365737611315),(1535,13245226167367962869833),(1536,130857387212871),(1537,15237433991081509568537),(1538,210015244632123),(1539,846811137941312940441556729943),(1540,103374594950219900188172295),(1541,8707894651362471149736),(1542,462799306878925532512718438117670727499780),(1543,12617996332616565317651),(1544,130857723240593),(1545,12101424440460393652249),(1546,4685909891719534927894),(1547,144295177574126863061208438789530416365572),(1548,17613609726801645310645872814238875652),(1549,15089828501747556081668),(1550,140203706269759),(1551,12101519019901463371846),(1552,1585320400853270605),(1553,1819524075560099884),(1554,7139722650202174111517055874777132),(1555,12618969115633971027999),(1556,119989097627488584571437060),(1557,8296352310013454361379438493581316),(1558,1035927428554080284),(1559,1261055727171215367),(1560,32704555890997843541900107150508521062232009785348),(1561,17614238568164834107961725334996574212),(1562,10920792269752002215943),(1563,1139536611953852444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6261cc4910a91 0x30438c4c3b8142 0x94613e8250987b 0x8ca61fc37708c1) (w 0x2f5a620c283026a 0x1732621c2e70616 0xe0418c4b2d965a 0x272425f8ae8988b)) (q (w 0x6c56d4ae98a7a 0x12d4259869295b7 0x4ac1418232988f 0x312e29083489893) (w 0x31362a485470702 0x1a5c11981bf04ed 0x18d42304c4f8262 0x148c133854698a3))) (q (q (w 0x314e272869a84cf 0xbc2245c4c30915 0x194c2c386070616 0x181e1b284290ca2) (w 0x1a4a057c343015d 0x159a292c5cd0a4a 0x19461e983d506ca 0x1e6a07dc0fb0589)) (q (w 0x1a146274c559126 0xb841888c42989f 0x30d601a8c349887 0xf9c01e80310309) (w 0x308c1634c35986a 0x2cea62bc12b0456 0xa2411940298052 0x13942a842898256)))) (q (q (q (w 0x2b0c20784289677 0x2b0e27284a48853 0x13c19a4c5988de 0x57424d4c5b8622) (w 0x317e289848498bb 0x298a630c4f3124d 0x31643ca4a638196 0x209a631c7930f3a)) (q (w 0x31960aa815d18b2 0x1e4c3ca888114b5 0x6be01c81ae98cf 0xa324a5c0391295) (w 0xe44b7428d8072 0xae601c82b892df 0x3a499c0391265 0xe4009400f8072))) (q (q (w 0x5e01c80168027 0x29ba4ffc03913fd 0xe45c54a6f8072 0x2e1e01c8b869717) (w 0x1d925adc03916b5 0xe45f447658072 0xe601c89b697d3 0x26de36c807901a5)) (q (w 0x1742348c00f0d21 0x5c32a4c69854a 0x5c3184c6b801e 0x228e2b188a298db) (w 0x3c00b80130cb1 0x31c6289854e98df 0xde61bf83790661 0x1a42639c88f16f5))))) (q (q (q (q (w 0x1862348c0170026 0x1af230cc00f002e 0x28436b4c75843e 0x1b3263cc78518ef) (w 0x162c5c04c3b9876 0x31f601a83e698f7 0x31b6007801318d9 0x31fe13f82830ba1)) (q (w 0x320637180a10f21 0x1c7a641c31107cd 0x3216009800f002e 0x1b52643c46d08f5) (w 0x32264c586cb014e 0x1e4c645c0a10dc9 0x320e0688c82991b 0x382647c94b112d))) (q (q (w 0x81c0d74c918182 0x89461d4c938406 0x2b660608ad89877 0x2914503839108a5) (w 0x325e2658874992b 0x14dc28181eb1265 0x2f5626483a717aa 0x14e250aca150dad)) (q (w 0x943284c999266 0xa0c09a822c9937 0x327e0d982ca993b 0x18621d0c3610741) (w 0x4c63546198026 0x328e21187109943 0x298c0edc1db02cd 0xddc1a44ca59736)))) (q (q (q (w 0x11845348bc31836 0x329e1688437013e 0x2882654c52b035d 0x77c0b34cab897e) (w 0x2fce1738bf2995b 0x32be047809f0ac9 0x2b22270c1e309c1 0x32c642188a508da)) (q (w 0x32ce1878a2707c5 0xafc65ac4c318bd 0x25246568548996f 0x2dec44f8a3c9293) (w 0x2eae5d584a6995b 0x1bba44fc89f16f5 0x1bc265cc7110136 0x1b8a65dc6cd0136))) (q (q (w 0xf8a65ec7070136 0x254c455883f194e 0xd941c14ca7876e 0x269c211856e997f) (w 0x18f450f456f876e 0x50c4eb4cc18f26 0x275e27484a48287 0xedc1ea89e310c9)) (q (w 0x331653e8ab89987 0x3132663c2eb0705 0x159445288431592 0x151c052865d0a0a) (w 0x226c21b891b1342 0xedc154856f134e 0x2bfc41f40a58846 0x31cc4c449a7886e)))))) (q (q (q (q (q (w 0x254c1954c73876e 0x17b42f988a50b36 0x332e26881ae9993 0x292666c4e914a1) (w 0x1e642b24ccf81a2 0x2eda3ccc8390692 0x26345f740218042 0xde400d8c1699a3)) (q (w 0x19044b383351312 0x19a43378851130a 0x28d423d80cb01a2 0xedc236830f1502) (w 0x150423d4c1785ca 0x151426c84a48a83 0x22640498cce99a7 0x2aa655482488127))) (q (q (w 0x251c19884d91331 0x14343504999861e 0x17b412446a18c86 0x37e06f864e999f) (w 0x24a66ac09b1985 0x24e21b83b70846 0x30ac18b816314f9 0x23c1db8749158a)) (q (w 0x29f620d8421013e 0x29e632781f714f1 0x2a0a66bc0c7134d 0x2e0266cc2eb06d6) (w 0x1d241a085bb0612 0x11840cc82df0726 0x229433c865b07aa 0x16ee323864b10a2)))) (q (q (q (w 0x23a45418137152d 0x16ec5a9892f05da 0xedc58984370842 0x289c5bd413788da) (w 0x16ee3c587950d66 0x1e12515ca2b07a1 0x223c6414b5399ae 0x11ea5c0c3b71312)) (q (w 0xde2350c3d10d42 0x3921bcc30b16be 0xc44513437d86fa 0x65409d4a279906) (w 0x16e412686a102ce 0x158c2fa866d0b66 0x26245c086430c7e 0x4ee1db82e518e6))) (q (q (w 0x2c5a0cacb2501c9 0x65402c86b7022e 0x103c1bc838306c2 0x31c05883b7085a) (w 0x32243c882590f0a 0x22d412e86d50136 0x2aa22d9c3cf02f2 0x21fc33485f5097e)) (q (w 0x20fc3d08b890c9e 0x10143c546a1818e 0xf3c35085b31553 0x22d436a82590f0a) (w 0x9743c8879302f2 0x9242868cd88b67 0x103c1bc85f50706 0x287c66a86a10c86))))) (q (q (q (q (w 0x1e4c06383b705ca 0x1b5405885b31552 0x9643c28179116a 0x1c621bcc25d0f22) (w 0x4ec55445b390f6 0x31c0bc808f013e 0xedc1bc89f90daa 0x22d436a80c70162)) (q (w 0x1e4412c878502f2 0x1c6209dc25d0f26 0x1e1409d8379854e 0x1c6209dc25d04b2) (w 0x7cc4a546a197d6 0x1e7444b8a45124e 0x1e6c39c842d0b66 0x97464482590f0a))) (q (q (w 0x225a43dc179116a 0x2e243ce85fd04a2 0x1e6c063887b0f42 0x9643c288b50daa) (w 0x1b52128c25d02f2 0x310a3d0c8b51986 0xe0c664896b14ca 0x31c22287a105c2)) (q (w 0x103c45a86d508e6 0x249c0f98b8a8f43 0x25ae293887b948a 0x1ce421687a10f3a) (w 0x4ec12886a10f36 0x2c43c288b50daa 0x2aa412e817904b2 0x1e141bc825d0f22)))) (q (q (q (w 0xcda128c25d04b2 0x16cc3c246a19396 0x1aca2d9c25d04b2 0x2ae40aa83091436) (w 0x18ec2fa8851049a 0x318a3d0c0c70c86 0x164c0aa885116f6 0x1adc02c80e513c2)) (q (w 0x11cc06383b1162f 0x31c08b8b16964b 0x11a65928468822f 0x7dc02480690d6d) (w 0xb245e0886b022a 0x193c2fe85930b5e 0x119441f8b890e32 0x11a406383b7085a))) (q (q (w 0x32241db8473022e 0xf4c0bc88b50daa 0xedc19485b30f42 0x1e140bc88b50daa) (w 0x4ec12e879104b2 0x9743c88aa904a2 0x97412c878506f2 0x1e640208bca80d3)) (q (w 0x2144479824d1572 0x23c04f85fd10ae 0x252c58c82c703a2 0x1be4293853904fa) (w 0x108c210841b0f36 0x1e7439c80b1076e 0x1b540638069134e 0x9643c28179116a))))))) (q (q (q (q (q (q (w 0x128438c411784ba 0x31c03483b7022e 0x1e140bc88b50daa 0x1e141bc825d04b2) (w 0x283a034c25904ba 0x192c4a986790d56 0xc5422284db07c6 0x266425f8a2a822f)) (q (w 0x18ec47982e508da 0xedc4c4863f1396 0x9462168b228277 0x14ac0d7803913ad) (w 0x2ff412440398a26 0x193c32585f50cf2 0x108c4fc437996f6 0x128637c898b08d3))) (q (q (w 0x249c14e84d906f1 0x22943cf4379948a 0xedc5bd8a350c8e 0x11ea2d7c46d05ca) (w 0x210c2ea83d50452 0x4e44714229914a 0x1e6602680e28b67 0xcaa3cfc871045d)) (q (w 0x179c428859b0c82 0x124c354432b8bbe 0x1e8656082328927 0x2caa2b7c0a70add) (w 0x21ae108896311ba 0x164c45288510971 0x4dc02480e70b2a 0xedc58981790842)))) (q (q (q (w 0x28421b8b2f018a 0x1cba09bc57d00d2 0x55412544b997d6 0x266621c8bea91bb) (w 0x10e4507c2a7172d 0x2aa62fa866a946b 0xb1a2e5c5cb08b1 0x1d7c3d94b179636)) (q (w 0x3842c9885704b2 0x1bb4050872f0182 0x1a7a3afc06904c2 0x155a43cc87912aa) (w 0xa9c42e4b1b818e 0x2d7e13086d6964b 0x2841db8437026d 0x10243f1413780d2))) (q (q (w 0xc5c18a8bd69703 0x2d761848b5c97af 0x272c430801d0669 0x18fc141827f0bea) (w 0x238c1ea8b090c86 0x941ea401d8422 0x235c45282310ca2 0x10e45ca869e90c3)) (q (w 0x231e46382489613 0x16c2584c0cf1611 0x4f420d80ed0b3e 0x32c2b0828304fe) (w 0x8bc11883d30006 0x84446b88a510c2 0xf4a001c3b710d6 0x229459583d5198e))))) (q (q (q (q (w 0x94303413d91ae 0x8c41ea83d307ce 0x235c45289531656 0xedc12485ed0be6) (w 0xbb42d945618422 0x181e59f883e8b67 0x172c23681610a49 0x214432e8247193a)) (q (w 0x18ec45285f50ae6 0x2522292c2110c86 0x21dc50585490922 0x156c4ae85b510a2) (w 0x190c31d81390bea 0xaa41db83d511c6 0x172e4d380cb01a2 0x38a292c52507a5))) (q (q (w 0x3142ca864718fa 0xf4c1768c3290d7 0x333a471c3b707aa 0x111422082a9027a) (w 0x27c2505c211076e 0x1d2259fc163062e 0xa7c6344bfd8232 0x110415485609867)) (q (w 0xafc289899a8ac3 0x252c649847c98c7 0x324c16a4c698522 0xb562618c69163e) (w 0x8ca5f5c44717d5 0x235c45288f91936 0xbd462f853498d3 0xdfc65f4c5f899e)))) (q (q (q (w 0x31ce0508bc886ff 0x84459585e11681 0x174c141884e9683 0x1d2414f82a511ae) (w 0x10d442e89f90b2a 0x282c2b049f981c2 0x1c9a505c0c70ac3 0x1a9c4c84c7d97d6)) (q (w 0x1b64372886114be 0x28a44a589fe9323 0x32fe13086cc9937 0x331e03480a1088e) (w 0x32fa667c25b0f59 0x8441548607019e 0x1a4050825916be 0x9643d64cc7998e))) (q (q (w 0x336e130840a99b3 0x2c243904cdd8652 0x33863d1821119bf 0xcd4198839900bd) (w 0x159430f85770692 0x742d9813d13d2 0xf8410886d917e6 0x11042b080d10196)) (q (w 0x1a40bc83b7088a 0x9645af86d9198e 0x17e12c871a803b 0x964058413d888e) (w 0x74505813c8ac3 0x762b08cc700d2 0x1a41548b970d99 0x74130825916be)))))) (q (q (q (q (q (w 0x2fac639805e827b 0x331c034801d027a 0x2fac38d401d911a 0x282c639413d84b2) (w 0x331c034801d027a 0xf3466d401d8ac2 0xca400e845507be 0x1e8c20486d6827b)) (q (w 0x9f41c7457784b2 0x1aac29c88e315a2 0x14a42b988a50cb6 0x193c323885112a6) (w 0xc8418e893b18d6 0x13243d58c9b0612 0x10dc5978b5b0986 0xc8612c873d076e))) (q (q (w 0x144c29487651335 0xb5462f82bf196e 0xc8466c81370f56 0x96439e87a30df6) (w 0x4f42bb856f0ac2 0x1a4663801d0ebe 0x1b9c20487e4826f 0xc861848c9a85ab)) (q (w 0x254c2fa86ab1291 0x16e4190893b0c9e 0x1b2c4c885b30ac6 0xedc16a82610da2) (w 0x31cc108856f02f2 0x32c06882a9086e 0x14941a442d5934e 0x263417586130e92)))) (q (q (q (w 0x16cc2e5855b0aca 0x3441548437076e 0x259a190c9a70196 0x191c353895d1872) (w 0x45c19080030bda 0x15846638179076e 0x2c24154813d086e 0x744d380d10422)) (q (w 0x4dc16a813700d2 0x1a42b0801d027a 0x3132001ccc70ebe 0x9645af401d9236) (w 0x4de42187ce822f 0x2dec2d786470a3e 0x4f623682e5076e 0x210c114851f0f9d))) (q (q (w 0x336412c8aa48453 0x16e463d42d5885a 0x2ec06285630cea 0x11b409e81390452) (w 0x2841db8a8105ca 0x224c3da413d861e 0x158409e82590f56 0xc16a811702f2)) (q (w 0x17a09ec0690ebe 0x1a408b813d105a 0x1e8a09ec577022f 0x96416ac7a9080a) (w 0xe3e4a585388643 0x17a292c6751109 0x4f405083211332 0x1bba02fc069022e))))) (q (q (q (q (w 0x1b44647411784c2 0x10b4507413d9912 0x89409e8c610d9a 0x1b3413e8788827b) (w 0x1b9c09e83218a72 0x45e08b852704c2 0x4f621684d9124d 0x191c33a8967128e)) (q (w 0xedc23682e50452 0x21e465f4561861e 0x84408b888d061e 0x45c22a8cdc822f) (w 0x1a43af800300be 0x1c822bbc3cd07be 0x2c242bb86cd0812 0x844001875f022e))) (q (q (w 0x1cc208bc06900be 0x27e22bbc0c7164a 0x28412080b1076e 0x2ae22d7c0c718e6) (w 0xf541e9841306fe 0x17b42f988a512a6 0x15dc522829d17ea 0x31cc5a0842d0b5e)) (q (w 0x90405881170142 0x1a41db800300be 0xb9411440038ebe 0x4844cd405f88da) (w 0x8a64918a50822f 0xf921bfc8f30781 0x34459f441392ea 0x4c417288e08aef)))) (q (q (q (w 0x16ce46f83d28b5f 0x172e0d784f51709 0x19c433485c706fd 0x844236813108f2) (w 0x15441c88a4486ff 0x19e450b43918a4e 0x191c32588431396 0x1e4c4d5893b08da)) (q (w 0xca41db87690f22 0x26ac5294613861e 0x28ea3afc3290f26 0x2ffc62e4789819e) (w 0x154452284d9085a 0xc7a416c30f0a4e 0x223c497438d871a 0x15f455b84210ca2))) (q (q (w 0x21e605083b71626 0x16bc447c50d11d1 0x237e06f883e8b5f 0x246e09882e50b5d) (w 0x237a06fc0df16f5 0x2fca491c0c1088e 0x31c6564949859e 0x1e543c2878b02ba)) (q (w 0x111c15b860692eb 0x15cc33686969323 0x1a5a4fcc6430c7e 0x14f42b98843097e) (w 0xedc1f2864f0c8e 0x9a42cf80ec9417 0x85403f8609045e 0x22941ea865105e2)))))))) (q (q (q (q (q (q (q (w 0x191c02e80510096 0xcac210841b0c9e 0xedc50e83e511be 0x1fe0508999086e) (w 0x9f432785730465 0x3b60988a0b107e 0x9a61198bb10d2d 0x12a2195c2e51505)) (q (w 0xc1c1a0459f89ce 0x14e2328c0090086 0x132c15c4a0b8a52 0x1b4c2048770941f) (w 0x28762738500942f 0x28ee19a885312cd 0x1d6605487590a21 0x104a4c8c0cf1321))) (q (q (w 0x2642529c0d102b6 0xd1400e49918422 0x2a408c861b0686 0x19e451783c0803b) (w 0x17b42f888430b86 0xd0e108813108da 0x235c42188f10d2d 0x1862292c525068b)) (q (w 0x4c315461b8992 0x8ca540c017001e 0x210c5744a838bc2 0xc742cf4aa585ca) (w 0x28761d18a1c8b3f 0x98a55bc4c90a05 0x29c40d74b3f8812 0x2d0636884e914e3)))) (q (q (q (w 0x29445afc5130a71 0x14f420484cb1682 0x2e5e18e89fe9683 0x2e1a5a0cb411119) (w 0x2ec645b84e50996 0x13a4273835b035d 0x144c294852b14a2 0x2fce29c84c90996)) (q (w 0x320463e4bff8a7a 0x3642028bff1873 0x1394273861498bb 0x31862728b8698bf) (w 0x2ec2635c7390f3a 0x2cfc5ff88170ea6 0x2d065a08c5d080a 0x14f45d8c4cb035d))) (q (q (w 0x14e4289852b160a 0x1d1c06c826318bb 0x55c13385d098e7 0x1aac4ae822d193a) (w 0x193c4a985f50ae6 0x158c2d9801d1276 0x294c15481310eb2 0x32c1db8211086e)) (q (w 0x96c670401d934e 0x1e2c63986dd111a 0x318439842679682 0x179c2cd8c910e2a) (w 0x31ac09880a10466 0x317c29485348eb3 0x70c28184fb074e 0x1d6613e87590996))))) (q (q (q (q (w 0x2a643998c3f11c5 0x21dc32088ab1276 0x2cbc2ef85e710a2 0xedc09880a10466) (w 0x2fac38c4b41886e 0x12a40fb8918987f 0x180c27481710596 0x9f44c58ca71296)) (q (w 0x1ce43cb8c3f086e 0x1402630c27d1682 0x318461c4c6b840a 0x1d6620284090eb2) (w 0x714129833d15c9 0x30e62728713170e 0xcf449d8a790a01 0x13a40b884a90612))) (q (q (w 0x1bbc2b786cb1296 0x223436886d51872 0xedc2048b3f0eb2 0x70c27d475984fa) (w 0x2fac3944a798996 0x1b9461c882118c3 0x1d5c2048b3f191a 0x222a3acc2670eb2)) (q (w 0x1e8c131821119be 0x1d1c2728a79170e 0x2fac3904c398f16 0x96c36e80a118e7) (w 0x31142a44c7d8f16 0x106c42888771276 0x742ef8a530842 0xaa4445822d086e)))) (q (q (q (w 0x31f43d182630422 0x99c13e8c390fda 0x1edc3c587e30262 0x123c1db87590fce) (w 0x99e2738b1c803b 0x13a44eb81e709f5 0x2c764da82308eb3 0xd241cf842f08b5)) (q (w 0x20e460d86370e92 0xbb41758ba701c2 0x23a42ca86470cba 0x284098846d068a) (w 0x1f6437788211052 0x1fb420483b7105e 0x101440b4c39912e 0x203a63ec7ed188b))) (q (q (w 0x225c63e4c8f880a 0x222e4458262997f 0x30e600e8c39197d 0x30e661c88970f39) (w 0x238a65fc0a10af9 0x1d741ad837513f2 0x14923a0c0a10e82 0x1cb44648a23062a)) (q (w 0x6bc0e8872b0e3a 0x2cbc58984210e82 0x2fac65f828304fe 0x10dc1db80a11682) (w 0x24ec24885428a4b 0x7dc428887712fa 0x13bc23c85010cd2 0x2e1423681af0746)))))) (q (q (q (q (q (w 0x4c429286e70da2 0x1b92248c437076e 0x1244292cc8d18c2 0x132428f85290a56) (w 0x14f429c84bf0996 0xf7c1e684550816 0x30ac627449184b6 0x18fc10a85730cda)) (q (w 0xbb41e985b30c86 0x4c423688e905d6 0x3ba175c0a1076e 0x1a4c62482150426) (w 0x19c433481d10ae6 0x147c2958479035e 0x14f429c84bf0996 0xd14474886b05da))) (q (q (w 0x2044077c13108da 0x203440787c30ea6 0x1f921a2c0a1076e 0x1d1c3db87e301de) (w 0x2841a284050fce 0x741db8491111a 0xd0c5fc40ef9872 0x1f943d183458552)) (q (w 0x22845fc44918fc6 0x3bc59f84908b67 0x86a077cc39003a 0x21dc0038c4d04da) (w 0x31460d8cb10baa 0x197432d808f013e 0x11742be88991342 0x86e21b846d076e)))) (q (q (q (w 0x329c1e7866f08ed 0x86c29e84bf187e 0x1e4421b85390a3e 0x1e5c1208909080a) (w 0x1b52136c46d0f0e 0x1e4c1368b53117e 0x1e54136888b0f16 0x30e4077878b0f26)) (q (w 0x258c38540ef803a 0x13b42f3894b0c82 0x1d6c0508b870466 0x9b613e86e71052) (w 0x252c248c4ed170d 0x28464486ef0da2 0x11e433885730466 0x12fc265826d08da))) (q (q (w 0x382136c13104fa 0x166c320883911c6 0x8cc2ef85e710a2 0x1f6441486ef0142) (w 0x9b429a8527105e 0x9b613e83b70262 0x1ca21cfc39f08b5 0x9b43728c8d1332)) (q (w 0xa64248426d84b6 0x323c3f244919296 0x12fc3368a8c8bab 0x4c411985350bca) (w 0x1d045b2880c8e83 0x223429380a10baa 0x9f400e826d18fa 0x96c366426d81de))))) (q (q (q (q (w 0x1d7613e8b41006e 0x2ec634859510f1 0x1b94646807f018a 0x206440d87c704b6) (w 0xedc21b856f0eba 0xa742f1407f84fa 0x10a407680b504aa 0x6c40aa829b01f2)) (q (w 0x1a1458185a90306 0x30ac55685630cae 0x21ac10a821305d6 0x2d1c42885c30cda) (w 0x179446b82cf05da 0x145c28f852b0bbe 0x11b43a0823311d2 0x28413e83b70262))) (q (q (w 0x1f8c202880c81db 0x1fc44685d501da 0x1fe077801d04da 0x1c82076cb3f0fc9) (w 0x1e8c10883430d3e 0x3b41318b810812 0x9b601b872a81db 0x1fe00e807f01d9)) (q (w 0xedc2488c3d0941 0x19e40cc40ed8e72 0x24bc4e0865b0c96 0x66e1db898d0336) (w 0x66c09982ed11d1 0x15f406280bb0842 0x11b41db8b2f1626 0x158c18b84988337)))) (q (q (q (w 0xa8c0fe8b031376 0x180c33d82c70596 0x66c047809f194e 0x1e44076879d086e) (w 0x9f41208909080a 0x11b43c587870f2e 0x66e45f826281db 0xb1c175c8ed1369)) (q (w 0x66a214c2a91222 0x1fc3c9879501da 0x140a00ec01d01de 0x302c243833f0382) (w 0x2dfc00e407f890a 0x3b6294853a803b 0x1c5a077c15516b9 0x285c050819b9332))) (q (q (w 0x8445848716867f 0xcfc3b444a18ed6 0x743b884050eee 0xcfe12d840a803b) (w 0x19bc30f86410e89 0x1bfc25d805f061e 0xedc4108829105e 0x17e05086d90652)) (q (w 0xca41ef83cd067d 0x1ca225dc455003a 0x246c29dc7ab146a 0x317c528456f876e) (w 0x144c29488d90afb 0x17a2eacbf30a6e 0x17e2ea856f112e 0x8b455582110f5d))))))) (q (q (q (q (q (q (w 0x15cc3208bdd18b6 0x1a74338866f0c3e 0xedc09882e508fe 0x143411645d58162) (w 0x190c3a485730a82 0x2f7462d8aab0aca 0x175434e84af0c3e 0x2c41db813105ca)) (q (w 0x14ec257c0950152 0x17e02f856f04fa 0x147c41b8bdd0ad1 0x214443b8c47130a) (w 0x11fc334866f0a72 0xb940988437076e 0x12bc113828311e2 0x2dba113c3b71236))) (q (q (w 0x267456e453b861e 0x2fcc29b80ed0a26 0x1eac46c853b1032 0x246a076c05f044e) (w 0xdc39483b7095e 0x17e02f80ed04fa 0x243426c81550951 0x24ec4da85490612)) (q (w 0x18ec2fa885110ee 0x3b615484370c86 0x1e743098bff0f29 0x1892113c455112e) (w 0x2b941c984bf0612 0x7a40f6850109f6 0x11ac53c826f035e 0x12be5d684e50e26)))) (q (q (q (w 0x108c66080211959 0x25d43af815d182e 0x2c419483b70f2a 0x863c987850f2e) (w 0x11ac0aa8b270f9d 0xc2452884a90a26 0x4cc4a58a3b09d2 0x2945db86f90036)) (q (w 0x3b406880cb143e 0x12bc3ce8437134e 0x26ac3c282270042 0x17c39c87970f26) (w 0xca41db84bb0162 0x225c3774021803a 0x208202fc0a104b6 0xcfc02f891b16ca))) (q (q (w 0xca41db83df079a 0xc3c0c8833480bf 0x14043738985040a 0xe9458284ef0cde) (w 0x132c5c281af08fe 0x144c294852b097e 0x1b4429c88d90a7a 0xf7c1e6833f04b6)) (q (w 0x1b9a052c2e50652 0x28405240ed999e 0x2961db891b0262 0x144c2958b05035d) (w 0x29412d8524844f 0x1244644405f80be 0x29612d86ef0da2 0x12a41848ae10d99))))) (q (q (q (q (w 0x1b444a5817109d2 0x2bc02d83a0874b 0xc3c09d83350662 0x96c64483a501da) (w 0x2941728241076e 0x316c08c86370cae 0x29c30f86470db2 0x246c172869d0142)) (q (w 0x2082052c27d076e 0x20345b2825b0a4a 0x1bba02fc05f014a 0x264439340a59122) (w 0x28444b80a50f52 0x98a052c3b71236 0x17c05280af880e 0x1584257880e814b))) (q (q (w 0x2bc1728753102e 0x74010805f014a 0x253423589d681db 0x5542f2880f0cda) (w 0x25744a5822d0782 0x1d4c3d487070422 0x19d42df85ed0262 0x3b4057827d0d3a)) (q (w 0xb9405380a9014a 0x8402f83b71236 0x264439440a5803a 0x1eac4068b651042) (w 0x8400e805f014a 0x296257889680bf 0x1e7438c80c10b76 0x3172076c7390652)))) (q (q (q (w 0x23c4510413b8e72 0x4ec3ca86b308da 0x1743c983291356 0x1c6209dc25b0daa) (w 0xc2442343a19246 0x1c6425484470182 0x262c4a5817109d2 0x96c36a87390742)) (q (w 0x1114657873a8743 0x32cc49e8a21018a 0x1acc2dd875f08da 0x3b409d83a10f2a) (w 0xedc12d86d500ba 0x1e4c19489ab0f0e 0x8402f8791015e 0x29543674021803a))) (q (q (w 0x28cc2898485090e 0x2dfc010405f8986 0x167464887168043 0xb9405083d50c86) (w 0x3b612d86d3076e 0x2bc3bb413b8942 0x2be3b480ed0276 0x840578b7f0ef1)) (q (w 0x71c461401d803a 0x147c1144021890e 0x94c25440af8a26 0x4ee2798b8681db) (w 0x9f425f87b90459 0x94e21c87168453 0x31fa1d0c05713cd 0x14ac66543a58ac6)))))) (q (q (q (q (q (w 0x12be01b86cc8943 0x26da25dc0370e41 0x232c165403f807e 0x25541f245258a4e) (w 0x158602e82428a83 0x252c29c84a10a79 0x15be28f88ca8943 0x822ddc05d0fd1)) (q (w 0x2e242c9402189a2 0x191c286813689a3 0x4de172883f0c0e 0xf2a175c2eb12d1) (w 0x8ba042c085082a 0x49c08b4415915e 0x175616987cc822f 0x110a2f1c1b91529))) (q (q (w 0x1b640554443877a 0x159e16785668157 0xc62069c6d901a5 0xb44621431985a2) (w 0x87610e8c748c27 0x2c92312c2d117ad 0x5840ea4657817e 0x160028ca483ab)) (q (w 0x15a21e0c1310781 0x160461845699532 0x2ce24180b28e77 0x1852241c2570039) (w 0x1d9c0bd89b9172e 0x11a438882970fda 0x205c12f86ef018e 0xedc3da87ed080a)))) (q (q (q (w 0x194632889708e83 0x7b40f4891915c9 0x102c09388971266 0x97c2728bad0e26) (w 0x1d761ef83cd0e8b 0x1b74591842d17a1 0x1d7420287010f46 0x1d04293825f160e)) (q (w 0x1d7602e8b428e83 0x1d743afc25f0ddd 0x1bfc1ea86430b3a 0x1ed43a08329076e) (w 0x128c557805e8f9b 0x214455c83091436 0x11bc194875d0b26 0xf343da87cd0ebe))) (q (q (w 0x102a3e6c741076e 0x2923e7c3df079a 0xca439e87ab1362 0x31c12888de8fd3) (w 0x292128c52700ba 0x94436886e505ca 0x2eb2052c25f0fd2 0x1f34052825188de)) (q (w 0x2e2436940a58e82 0x2c8c12f829d085a 0x18ec3e6c5270e26 0x225a3f4c3b71026) (w 0x11bc4e984f31266 0x1cd43f4877910f3 0x1d04052876b0f06 0x1cea052c01d0906))))) (q (q (q (q (w 0x215c479831705da 0x164c4f68cc31962 0x2f24070842f0b2a 0x1d7c63e80c7076e) (w 0x11a461b473b9042 0x1fb41db80c7188a 0x1e22234c75f0e76 0x1cc43da83df0e86)) (q (w 0x1ed40ae84690652 0x2c41e688290f06 0xb544cc871a88d3 0x21ea39dc2251212) (w 0x149c3ad8bc9085a 0x291442b89968e83 0x2f24070842d0b26 0x1d063a0815d018e))) (q (q (w 0x309c366475f8e76 0x190c31d85f510a2 0x108c46886ca8f13 0xedc3c483d28fd3) (w 0x1d7c44685270fd2 0x10143bb475f8e76 0x1d7c3b886d30336 0x74052848308d2)) (q (w 0x37a0cdc01d04be 0x24241db805d0aae 0x1d0406fc2250f5a 0x1d7e12f86e68e83) (w 0x18f61db863d1025 0x1934067825f0d99 0xc3c1db882d053a 0x17723afc75f02ba)))) (q (q (q (w 0x1d043af45dd854e 0x1b4a06fc46901be 0xc3c4f6846984be 0x66c06f877b0ed6) (w 0x29600e80a50906 0x287206fc4c316d1 0xe8c18e859f0ca2 0x10144dc817b17a6)) (q (w 0x14a417a87648337 0x37c1338a5b14b2 0x1c9a18ec46f0986 0x31c4d38beb080a) (w 0x103c1c146518e76 0x13e40f581ae881f 0x194463941eb8a06 0x1b8c49589a68ca3))) (q (q (w 0x1cec328840504be 0x194600e80a50906 0x144c1d1814703d5 0x1cec2ac872083d7) (w 0x194400e80a50906 0x1cee2ac87168ca3 0x1743d589571025 0x17c11d8a588e83)) (q (w 0xf343a0875f8986 0x26c449e47418652 0x144c29a47658652 0x17c11d84870f13) (w 0xc3c3b287e98986 0xf3412b87410f5a 0x1d0602e8329076e 0x208a3b2c8a51025))))))))) (q (q (q (q (q (q (q (q (w 0xc24309881b1436 0x298c55c815507aa 0x215c4288813049a 0x16542c98441114a) (w 0x31c3ae8aa111be 0xedc02e87410552 0x1d0411289088e83 0xca41ef840a905b)) (q (w 0x228a445c3cd04be 0x243451788e902ae 0x224628485050a46 0x61c25f8c110321) (w 0x12a423581550656 0x152c18484d90946 0x190c2e3832912ce 0x204c31d887710a2))) (q (q (w 0x5f44864191876e 0xd8c195847f0a1a 0xcc402a85650692 0x190c2fa82e5127a) (w 0x204c31f866d1396 0x12fc499853686c7 0x129c19584e90a26 0x9240aa850d0952)) (q (w 0xd8c18483e1049a 0x17d45318441088a 0x214464182a90c86 0xcae1db88130c76) (w 0x7fc28083b10d5d 0x152c0c884d903ee 0x298c64188910656 0x17d442888770cda)))) (q (q (q (w 0x204c321863b0c7e 0xaa436c83b705ca 0x64620386e90da2 0x101c0c8875f0dc9) (w 0x18f20c8c329079a 0x101c37386e502ba 0x1d04416888b0322 0x64619483cd0fd2)) (q (w 0x1daa195c5590d99 0x1cec0c8836384ae 0x7405286510322 0x6463d78002814b) (w 0x1a223fc6570e4d 0x195c39040698f2e 0x14f42958bb08947 0x14022a5c94b0a72))) (q (q (w 0x64231ec3a309de 0x1ba4001419184b2 0x1e5c32b872c8ca3 0x2920c8c1910006) (w 0x984374473b8006 0x97405281910e76 0x170c1e040a5814a 0x145c12a419191e6)) (q (w 0x1cee59a84988a2f 0x2c723a0c9010b25 0x79c0ba475f91ae 0x1d7a0bac59f143a) (w 0x79e2fe85ff10ee 0x3a175c2eb058d 0x269a3afc00902ea 0x185465087e9976e))))) (q (q (q (q (w 0x185604d809f0162 0x5d4021c0430681 0x1d7c18389f30b3e 0x147c29c41758746) (w 0x1eac3d687490436 0x2edc60d87b50f5e 0x86e04d809f0162 0x226433783cf15d1)) (q (w 0x1ebc3d58437194e 0x1d7e04483b70f6a 0x28ac11f84bf1189 0xf3416f8307005a) (w 0x16645818ae2905b 0x1244f080e5053e 0xc5c2b1882d0682 0x11b453e8cc50612))) (q (q (w 0x20bc414882102ba 0x86c3af89a70f06 0x18541ba83a302ea 0xf3414b817b1372) (w 0x2c41128089076e 0x1c4210dc08f013e 0x27c05886fb0fd2 0x13bc0d7475f8136)) (q (w 0x1fa628984f9028e 0x28cc2618b1f03d5 0x5ec4dc821b0c2a 0x7ae112875f052e) (w 0x6c0ba8b290dcd 0x2ac5c282ed0266 0xf3407c817b1372 0x2ae37286d3044a)))) (q (q (q (w 0x1b9405580930d95 0x34403c86e90162 0x9f429e4079934e 0x130c373815d0852) (w 0x1bbc21b8079063a 0x8940f589090da6 0x189422083e480f3 0x17b42f98cb112a6)) (q (w 0x24e0ae864d049a 0xf34406819b101e 0x2ae1548811076e 0x130c5198b1f0fd1) (w 0x26e45e983a30156 0x23c063829702f6 0x32f43bb8817013e 0xca403c86e305aa))) (q (q (w 0x1b4466b873c80f3 0x1e603c87530ece 0x31c662850d13e1 0x7424180788157) (w 0x15c1be4079814a 0x1e603c87ce82eb 0x1e603c825f0039 0xe2c07280490681)) (q (w 0xe8c32789270b3a 0x32841f2882d09d6 0x26e4060843908da 0x1c6c3d68bd5052e) (w 0x1d1439e8a150f56 0x1f3c12b89090bd2 0x2241db83cd07be 0x32120cdc2250a4e)))))) (q (q (q (q (q (w 0x24aa0f5c92709d6 0x10e40f5421b818e 0x2c1e541eb885a 0x83c11f851d029e) (w 0x325414e81eb0c0e 0xf7c14b89b902f6 0x53e57b8527079a 0x18dc3a48ac9073d)) (q (w 0x1c2c657846d0b02 0x27f44d1870d0e12 0xb5612080b10136 0xc76368809b0de9) (w 0x284416a815d0dcd 0x229442186790cb6 0x192c42885f50b3a 0x10e4438864f0c8e))) (q (q (w 0x86c0a78cbb1612 0xf7c194874508e2 0x66c04483b7079a 0xaf41c8414f8f9e) (w 0x102c27689ea8337 0x8ec18e8a6f091a 0x130c5198adf051e 0xf7c0a78527079a)) (q (w 0x97c03c801d014a 0x234437b414f803a 0x149c05286d30136 0x97c0a78079003a) (w 0x1d14407414f803a 0x20fc32785f513b2 0x13ac14e8927085a 0x5ec5e98c950e4e)))) (q (q (q (w 0x1b8c65e80c71372 0x97c3d483cd07be 0x16aa16ac2570eee 0xb540524341819e) (w 0x1e603c801d029e 0x53e23784f113a5 0x272429581cb1261 0x234414b89b90a7a)) (q (w 0xb542418a1485ab 0xdf60528089003a 0x1ac21cfc99f0db9 0xe4c1cc8501040a) (w 0x14e449984e9032a 0x4dc22284411382 0x31c15482410162 0x173209bc2e50e1a))) (q (q (w 0x9245128157042e 0x6562f685bf049a 0x2a9449985330eb1 0x263409b8513032a) (w 0x1c3438482e5144e 0x26c04780c700ba 0x2c404483b7013e 0x1bda09bc2a90482)) (q (w 0x28fa0cac6d30136 0x32ec22380cf026e 0xaa418e8405073e 0x22416a8407032a) (w 0x1c24049870a826f 0x26c04780c70e1a 0x2eea049c3b7013e 0x32ec22380cf0a82))))) (q (q (q (q (w 0x4dc04986e702ba 0xdf465c82a9032a 0x2241db82d5080e 0x24e00e8079014a) (w 0x4de58082571429 0x32ea1bec15d1471 0x4dc5808cb90ab2 0x97c049801d014a)) (q (w 0x4f41f24093803a 0x17cc33c89531496 0x284465d41378be2 0x1c24385815d026e) (w 0x4de1db809b018e 0x2e2c09ec1e90a01 0x2c8c38984e508ca 0x149c468831d0a4e))) (q (q (w 0xc3c2ee8cba8733 0xe6409b86e702ba 0x95c50a8405073e 0x23441db8407032a) (w 0x26c37341378a4e 0x33c1be8879185a 0x28541cf8cbb054e 0x14fc1db831d032a)) (q (w 0x4dc202852711a2 0x740498257080e 0xaf200ec079014a 0x3ec088407984de) (w 0x17cc42b85ad0bfa 0xb245c485fc8127 0x1374489866a81f7 0x194400e41378552)))) (q (q (q (w 0xdf4050806886fb 0x74130801d014a 0x14da00ec01d04ba 0x139415c84cb14f2) (w 0x382034c5270e26 0xddc18c40a58142 0x95414e854886fb 0x129c254851b09b2)) (q (w 0x24ec1f28309016a 0xe6621b885110ee 0x29c21cfc0a90749 0x2b0c3b343a39266) (w 0x1c9a1e5c123024e 0xffc3fe44658d3e 0x14ce1ff87028907 0x31422a0c3ff0fe1))) (q (q (w 0x22ac5688ba71786 0x177c2f388770b36 0x1dcc09885598462 0x221c1ff87f30fee) (w 0xb1c36280e08b03 0x146c1cc85fd0b26 0x9f44a58b0502e2 0x74034848318ba)) (q (w 0x167c0c784a68b57 0x4409181270c5e 0x21a22cfc015001a 0x18d22eecc910182) (w 0x2f0c2308a4d06ee 0x166c455893b174e 0x8cc2ef85e710a2 0x1eec3fb87730262))))))) (q (q (q (q (q (q (w 0x221c1ff82850fe6 0x16ac29984370652 0x1a424183291112 0x1602299c01d0b3e) (w 0x143c28382d3077a 0xca444484370a66 0x742cf80690906 0x150620285408a67)) (q (w 0x178a299c01d0a66 0x1a5c587858184fe 0x210c4e586670466 0x16642ce81f911ae) (w 0x4c407389e70b2a 0x20843ce859f80ba 0x177a2d5c7ed0f06 0x9f40b882330732))) (q (q (w 0xdf22f4cc5d0a96 0x24ec5e18461149a 0x235c42888ab10d6 0xa1411985df0bce) (w 0x10dc24785e90e02 0xef42ac437d8fce 0x4c41be850f0a0e 0x1edc3b887e30fce)) (q (w 0x26ba1bec4370f16 0x146c1cc829d0b26 0x9f4582817105d6 0x156621b8c5d0a96) (w 0x954184885113e9 0x146c254829d0bbe 0x13a40b882eb045e 0x31742a5827d160a)))) (q (q (q (w 0x39c43e89808c0f 0x225230ac59d0ae6 0x2a64420854315a2 0x189633386ad1786) (w 0x1741cc859301cd 0x15642a5876902e2 0x24ec19684608ab3 0x177c2f388511156)) (q (w 0xa141758c231882 0x1df43bc86f70ac6 0x31402e80530eda 0x10dc07080e70176) (w 0x14240d985688c6b 0x9f411782330596 0x180c49d830b18ba 0x166c46b885110ee))) (q (q (w 0x123c31a85950b26 0x7e45534635886e 0x5545128187149a 0x21dc1cc85c30cce) (w 0xe5c2c985990b3a 0x1742b080e7072a 0x1e5c3c987870df2 0x10dc2ac86350ed2)) (q (w 0x140410286b68ab3 0x13a42b08393073a 0x10dc303854b0ed2 0xb4c28386248c0f) (w 0x39c02e87688c4b 0x181c312859d0c2a 0xdf42ac850f077a 0x1a42d58437091e))))) (q (q (q (q (w 0x205c1fd87fc86fb 0x1f741fd87e08ab3 0xec457d86968b57 0x165436088d71086) (w 0x279c07381f703fe 0x1dcc3f8813100ba 0x2cb21d8c7f30f1a 0x8c445d8c350426)) (q (w 0x7f446b88510b86 0x16542c9859903f2 0x17409880e713ce 0xfec3bb880d1022) (w 0xfec3c84607891e 0x181e00e83b10c0e 0x17430ac1310c59 0x1ddc40687910c5b))) (q (q (w 0xec4303850f07f6 0xdf61be801d0b56 0x4c446b884304d1 0xdf6299837c84d3) (w 0x18bc1fd859f0ea5 0x1cd43ab87390e8e 0xdf400a800d0022 0x22ea1bec533003a)) (q (w 0x24ec0aa8461065a 0x21441cc85c31156 0x8cc2ef85e50bce 0x1b442f486cb050a) (w 0x18921d8c4370262 0x143c1de82310ae6 0x10dc098848f0762 0xfec03486e30dde)))) (q (q (q (w 0x1b9436e86d10dbe 0x14cc1be86d50da6 0x3821bec263003a 0x79c16443b190d2) (w 0x14ce560823083cf 0x31222f4c2150176 0xab46118c7f11de 0x10dc2f481e70ac6)) (q (w 0xec20f3c0510096 0x3821d8c3bf0176 0x308c1754607908a 0x18de46b8bb88c6b) (w 0x2032326c4050fe1 0x1dda328c7f307f6 0x1fa34bc77307f6 0xdf203fc46f0986))) (q (q (w 0x9a44c7437d96fe 0x1ade41d80e08d63 0x158c362c27f1605 0x1d1658182c88deb) (w 0x10dc1f283bd0c49 0x1d7e12c837c8eb3 0x1c4a3e7c1e9035d 0x1cf43da85271716)) (q (w 0x5b42ba8bae8fd3 0x21443ac87b50fd2 0x155c07085930b3a 0xdf43af87a9091e) (w 0x15d635085988aaf 0x964350c3fb0f49 0x155e1be801d0aae 0x13642548863180d)))))) (q (q (q (q (q (w 0x141c4208543053a 0x21dc42884370732 0xa0414385d08733 0x155c12c86d68ebf) (w 0x3bc458437d86fa 0xdf2077c82514ee 0x215c5b1455790ca 0xdf406385570b26)) (q (w 0x20961fd87228fd3 0x2092416c01d1922 0x20b42c988570d3e 0xcca412c211003a) (w 0x59c231831106ca 0x173446485b7072e 0x8ca199c42f086a 0x1b6a416c283193e))) (q (q (w 0x59c0008c090666 0x90405885cd0b6e 0x1c4c4174001818e 0x92c247882d0002) (w 0xa7c14e8211018e 0x1a7c3938bf5054a 0x272c30186670422 0x167446b885710a2)) (q (w 0x16542c985990b36 0x1fa4412817910ca 0x120c3f6416786fa 0x31c5b1801d0667) (w 0x2e3430686528fd3 0xef443e80410856 0xfa422e8bc308c2 0x1fa4522842d07ca)))) (q (q (q (w 0x1a7c14e88250e4e 0x21443338bf50496 0x164c2ce88d710ae 0x123c00e85570b2a) (w 0x59c1be8211018e 0x214443b80ee82cf 0x12f2077c437018e 0x6d40004557854e)) (q (w 0x9241268b19042e 0x199c2cc89cb10a2 0x164c42b8ab10b3a 0x1c4a000c0c701c2) (w 0x14944438001053a 0x166c07786030f3a 0xfec3c880e10b26 0x5e40b3878d0f2e))) (q (q (w 0x741be80c7091e 0x59e42b84648003 0x41be824104c5 0x11962a087e08003) (w 0x1b32292c35d1191 0x22e22a0c2110d3e 0x147c29386ef086e 0x741fd86de8c1b)) (q (w 0x1444311893a8ca7 0x77c2548bcb0612 0x257453180d102aa 0x904058848f16c6) (w 0x188e26c82a90422 0x17b446b88cb045d 0x136452f86e50c46 0x84430688410a92))))) (q (q (q (q (w 0x18360bc82a9086e 0x183435685f50a81 0x194c371824104c6 0x15061be80010daa) (w 0x1bbc29383210da9 0x6000837d0a82 0x5b4190c54b0df5 0x334a0b7c12302de)) (q (w 0xb5a1bec5130a3e 0xbec1ad8013002e 0x5c42a5454185fe 0xf8a311c1230c1b) (w 0x2baa329c2d105a6 0xfa445886db0702 0x13418888468703 0x23dc15680fc8db7))) (q (q (w 0xe5453983bd177a 0x31436d40fd886e 0xf940f188408fd3 0x2e3a0f1c3811162) (w 0x240c74381818e 0x14045df83850606 0x80c4eb84c90986 0x2d6c64d84e9031f)) (q (w 0x5bc39e86fb0a96 0x264044825907fe 0x9643d2416f8002 0x32aa0b7c01d02de) (w 0x2efc29a830905be 0x2c1411384a908d6 0x1944311819f09d2 0x1d4c5bf805d0a96)))) (q (q (q (w 0x98c23286970e0e 0x264044801d07f6 0x11821c2c16f0002 0x26144558b0f01fa) (w 0x5a207ec4371532 0x3f430185c518ae 0x16d42b184371532 0x194604e808d0ab6)) (q (w 0xb4616882d31275 0x1740f180c50ca1 0x5c41c786f70e02 0xe6416880af0246) (w 0x264247885110ee 0x2a72057c437013a 0x1a1c29081d10d56 0x156c562854b12a6))) (q (q (w 0x1df439a86f707d2 0xcb436d83950eda 0x23404e809900ba 0x13a463542d3886e) (w 0x1c0435f86518a96 0xe4c16987710e8e 0x11742308bc301ca 0xb4e21b8099091e)) (q (w 0x1bac0b4c13102d1 0x123c38b87290e6e 0x30406280db0e42 0x16f430e865b05a6) (w 0x98c5bf80af0b26 0x23404e838507fe 0x3002057c16f0002 0x304223884709d2)))))))) (q (q (q (q (q (q (w 0x1c8c02e854b0c46 0x1c0c3a5864d0b56 0x18341cc42d3803a 0x13a413e8902870b) (w 0x11841c9854b18ba 0x10dc1c285fd0cb6 0x1d2c381877305a6 0x26400e80af0f4a)) (q (w 0x23ea057c16f0002 0xaa45b18aff0bde 0x21dc0f1416f886e 0x5b40c741e390a2) (w 0x13a41ff8b5b1936 0xb4e131818f8a96 0x5bc1fd87070ea6 0x90400080990112))) (q (q (w 0x1c8a2f7c0af018e 0x17d44a986ad1766 0x740638b630be6 0x26a2057c5ef015e) (w 0x12a45df830905be 0x5c42748b050c3a 0x152c3b48263070a 0xfec3c88739031e)) (q (w 0x1e3400088870112 0x134a0b8c01d015e 0xa8c581418f83c6 0x17145068385858e) (w 0xe6407e81550c06 0x134e02e885110ee 0x17f41c2c3850595 0x2c0c46944d389a6)))) (q (q (q (w 0xa1c140845d1846 0x3143b084d301fe 0x9643b4805d031e 0x10dc3c387970f0a) (w 0x25c0458887091e 0xfec3c881710df2 0x2bc000801d0f1a 0x29341ca8ac481ff)) (q (w 0x196c230845d1786 0x3fc06380ef0db6 0x221c0b886f9012e 0x1e4421b87870f2e) (w 0x400e878d07f6 0x4ec1c740af815e 0x124446c40ff992e 0xd41bb8ac48277))) (q (q (w 0x197c07284611786 0x1cc4060884b0886 0xf7c41787d91742 0x17412c878282e3) (w 0x1184333859d01ca 0x1cc406083df1742 0xe7432886c88887 0xffc3f684430726)) (q (w 0x1c443b383fb102e 0x110e0008099015e 0x166c4a988ab02e1 0x5c42f9869e82e3) (w 0x110c3da82110e62 0xfec04e80af102e 0xf2c03441718002 0x31fc2d68ac68887))))) (q (q (q (q (w 0x21cc07d84bd0be6 0x1b6c2b18713053a 0x1bc437d87010872 0x2c6c058870d0e0e) (w 0xd2c1a7845289a7 0x134c1e582d28bdf 0xfec0b883ff0886 0x27404c80af0112)) (q (w 0x3fa0b8c001011a 0x26438185270e96 0x7405787fd0002 0x9f42ab40ff82e2) (w 0x1c8c07f87a5112e 0x2bc00e81710ffa 0x196c588865e81ff 0xb4c5c486f90bfa))) (q (q (w 0x1c4c034829d0f0a 0xfec3c887190872 0x3fc3c687390f3a 0x4044801d015e) (w 0x5c65b983dc815f 0xf8a221c3bd07c9 0x11041de81e3007e 0x303a01fc8510db2)) (q (w 0x293455f43e3877e 0x158a269cbc308c2 0x2d7449d460d842a 0x2434420854902aa) (w 0x10dc42b885110ee 0x19a451846518552 0x2c141cc846b177e 0x189234bc54b0c46)))) (q (q (q (w 0x13c49d81850b8e 0xfc0aa80d30622 0x123c428839903c6 0xfe12084370db2) (w 0xab415181fd1705 0xb2c52684611786 0xfc2fe865b058e 0x28c0488285006e)) (q (w 0x1b9409886970d96 0x1b6412c86d316fe 0x10dc37486d10daa 0x404483fb0dc6) (w 0x2bc36f88890dde 0x194435d403f803a 0xb4c36582110552 0x1b4436a803f0dae))) (q (q (w 0x7436f83fb0dc6 0x2bc37780010112 0x2463688068807f 0xb4c29c8bed1715) (w 0x24429386d10e26 0x1b7c01f80010112 0x1f02000c0af003a 0xfe134869d0112)) (q (w 0x201a048c8af100d 0x235c43e40a38422 0x26456c85dd0b2a 0x78e04c88da815f) (w 0x164c46b88510f3d 0x21ca1ccc0e10b2a 0x177615b80cf00ea 0x2d3a328c397183d)))))) (q (q (q (q (q (w 0x325c238829b04e2 0x1a7a138c3c51126 0x1d610880cf00ea 0x309a34bc0c71345) (w 0x147234ec85710a2 0x49c1ad869f878a 0x9c464a46bb824a 0x2fb45c582718e26)) (q (w 0x11541ef82630922 0x149c2bf86bb0806 0x2fb403c82708d7f 0xf74005818080f3) (w 0x1ca11cc2390446 0xb4c0228109020e 0x8e428e847117d2 0x114c0f883b3078a))) (q (q (w 0x80c35e8a070a02 0xa44449887509da 0xffc03c854b0532 0x11541ef86bf04b2) (w 0x149c2bf86bb0806 0x13fa039c5270a72 0xaf203cc4cb0386 0x261c1f24107827a)) (q (w 0x30409883b5151a 0xf2c3ab851d0cb2 0x49c38a86d10e6a 0x54092800d0022) (w 0x12fc08382590922 0x1e414d889310ea 0x100c293853f04de 0x249c1c3842d0722)))) (q (q (q (w 0x9c2039c07309d6 0x281c2768539071e 0xe1c03c41078a4e 0x86403d8b5880f3) (w 0xf74040822280f7 0x2b6c5f040818a3a 0x2a3433885c70ae6 0x574108813106fe)) (q (w 0x4f604c83988213 0x2144403850f1275 0x7c633886690ae6 0x86638d8b9d0f45) (w 0x201a11cc57501cd 0x9c610881090bee 0x1cc43778b9d0fd9 0x2f8c11485388537))) (q (q (w 0x8a612a8517041e 0xaf651e84d51175 0x264169ca8301cd 0x31c5c8437f850a) (w 0x1ed437787ed0422 0x20844bb86e48723 0x20721ccc7ab0fc6 0x2fd40708c9d053e)) (q (w 0x14c2fa859d0ae6 0x8441f488470c9e 0xcda1d9c30f018e 0xa140f143cb92da) (w 0x14a42a041e38422 0xafa229c2bf196e 0x296c27385410a52 0x1cea26ac4c314be))))) (w 0x13fe4f8824b0a16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537711398584407),(1,92915846799445),(2,93702598165064096694992915),(3,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,16979255381),(16,139103590695085),(19,8412530502476195242009),(20,98967322140813),(27,572010483016966175),(28,9335183031808640229538),(31,1032518465181356561412550729769),(33,7674750867053080797319),(34,963883583378350217),(47,1139536614034833596),(49,2150158270771006118234128973406212),(50,247718872306884616),(51,127006949040225),(52,1148557008704037026),(53,1396146124410314777),(57,631425892452798820186252304437),(58,3468379737511575330847),(59,17047216310),(60,9335124480617786876077),(61,3468235600881009205267),(62,12544200348019135275027),(63,9335092958718527439016),(64,619038331810757203084573065396),(65,100067639189659),(66,117661972979867),(67,63475284052849770200481939),(72,30527664611779644701933609),(73,770027116479879929739335614485),(81,11363649245956488470569),(82,1261054628464893974),(85,31133049957879182753316889),(86,207993875794555023565875363844),(87,3468379728164115685401),(88,1491011),(89,139102516584605),(105,16321605477540953080250372),(106,421964425521710937570674693505602948218884),(110,1400633229484130312),(111,1139548160047988917),(118,1071983718196306103),(119,124830113842983000930181145),(125,3468379733113528778777),(126,4784029853368546783843065386127100009842278404),(127,76473081297118850762317849),(131,631425892858739797946730447010),(132,3984960646211910934569),(137,5772050456),(138,10551960978765486694414),(139,16980418723),(140,15089819494550180372486),(141,1144044063160664238),(142,138003005079700),(143,3136225748696426758169),(155,4685936917164583174191),(157,9408979001009820156061),(158,28412966764657727714304022),(159,732948758531360015135107252228),(160,1900524953319499691610939065681275752275786290126536212498),(161,1139536614974136489),(163,1139536614974202029),(165,810742502202318980),(166,1026919682631073957),(167,140203236565199),(168,1026919682362613892),(169,564555066070044689668406050948),(178,10846928735012546469894),(179,15238019463983017680946),(180,6004321182255329134789480037810182),(183,4685909891718528278550),(184,1139540462392606868),(185,1040457421293019271),(186,2287612460463764455441),(187,1035923583082487942),(189,139101979713693),(192,1067478469435760772),(199,21103563471624136168481175649539653636),(200,8621046651157975999391358970568708),(202,6198808653876867432469),(204,13209454080476299665487),(205,9408979002109533274286),(206,32038784983802034472189980),(209,3468379737509964488712),(212,10920801280799883427865),(214,38387195256937462955900969),(215,102266259734690),(226,15973613741),(234,13209264929289064030255),(237,10847144917140509089798),(238,1396146124410445839),(240,2150190453584401461496005454520324),(241,247727118509875222),(242,128452426897000134244352014),(243,1416241615948923229347754459284454619088060425),(245,77078356034830782383775831),(247,131404995559591),(248,7241134695802580833410333916176425),(262,15237474527328594370598),(268,495231025639410751767501414425),(269,83568722632727),(270,1148557008100040883),(273,837769598330101906),(275,9335183031809378451618),(276,5131920102253282303760348576391204),(282,279256165802983460),(284,2951807853050911162376),(289,3579091732646768836616),(295,215426352397781691466688806934),(296,17114652901),(297,756658070088245288),(306,572017632325533727),(307,127008761307337),(308,15385724023708385091604),(310,8486074287140672864309),(312,762647537981720837778584281129),(315,200118431744044),(316,124258908332187),(324,11363433064927097757716),(325,279256165937201174),(326,851279847053607069),(329,3579082725450735730756),(330,16980025517),(333,628933991856331619699601891369),(345,1860056471401062422),(348,1148522920622260386),(350,255046176679795866753950859272),(351,16980590821),(352,31133418946813199999639560),(358,80273342496835),(360,1540300898059345987),(361,2213847999418284015624),(362,9335079421529151479956),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(373,4685896367176086364180),(375,906280312266797301755026128942),(376,11953940561512800755716),(377,11953940565911115702276),(384,954875284611965060),(385,1026932878649892996),(386,1026937276696404100),(387,1026937276964839556),(396,262474119257666047147497807878),(397,1265581320588156950),(398,734172511369601045),(399,8523413684433464918150),(400,9334872252097598242844),(403,963883583378350214),(405,5608382203394840256536),(409,139646433132616),(415,1008923978503880887),(416,2048756128993477216217929938624541),(417,93997782959226897801060393),(418,38387195256953955764576297),(419,436900847075950640),(420,15053020595190753755202),(422,923326993851793540),(424,1842030525804879918),(425,932334193106534532),(427,33249260523574189116170278),(428,986377388634980484),(429,119860593524899),(433,99517077045288),(444,5172640913690237770275003855986710),(445,8412679160296561352741),(446,14094443002825301549118),(447,238710573406298120),(448,115465033918153988346667033),(449,262472305979671133941301526556),(450,14906410433264178659369),(454,591805162583386717836973244550),(455,1139548156356477085),(456,42207045798747927428847872453680472102),(460,345764771846485925828781947909795727450150),(463,2150145887743282344719585862893574),(464,1771072098453726330897),(465,1139510223205400738),(466,262463237855265752722788368388),(472,423386195406520339),(473,144296839433679768293368932898085924093977),(480,7261835529744121302002566739337220),(481,14757800630218742456338),(485,2951807853050911178760),(497,1540282755446136851),(518,1148556458747240655),(519,262472306053471621035021844508),(521,28412966863738020437475350),(522,2287666510258040602644),(524,1139532766213980314),(532,572008833749540902),(537,1585320401255964703),(542,1585320400517718047),(545,1540282755714834454),(553,139103590588622),(555,1176501089039917271056484411686916),(559,1873550777609060432),(562,123151745450056),(564,99517076930584),(568,15436906723),(570,1261054626988498963),(574,129756265054383),(575,8264573737319042293785),(577,139651466641492),(581,1139536614974324900),(584,9408978992213727133853),(585,14130701413051953504329),(586,1612356293946564646),(587,2693503884329522348057),(591,100064081469494),(592,1139536611484385437),(593,7379080475038257160217),(598,119688342114800850189107244),(599,5608382208890720657432),(603,4685968444013389733913),(604,9297582399349047107604),(605,7379269639967642976309),(606,3210012724991399206937),(608,1648386740299874350),(614,1071983720075419774),(616,10367493555622657843225),(617,8032705751221024315005589015511069),(618,1139537714687418465),(619,1135037413527748780),(624,1648378493358686271),(625,103367843513964111937658905),(635,1144045712428351662),(638,76775497444674020832575662),(639,31133049903827740552118294),(648,11363649242107861958661),(658,507587455961990950708201242668),(663,1337638912008798246),(665,1955580071587468197908),(669,38387195238940657974698025),(672,1031444175731146949),(677,139099899183261),(683,3210003715043230998553),(684,139646433230932),(685,1769950938648330244),(686,1540278906014556182),(687,3579082729298824781846),(688,29319919473868719998050324),(689,1823994134176776196),(690,1842008532686258180),(691,30225949719762040749342724),(692,115457101795687044351639596),(693,1261037034399662085),(694,1751958533056086060),(695,16979550269),(696,117661233758292),(697,3547445),(699,3800421137435417001991),(701,1878056575655616589),(702,8523413695430057246817),(703,17114833101),(704,4021732515179024228398),(705,3481873),(706,262474118076930293647676858374),(707,14352044320389790793794),(708,68916630976877348584063108),(709,1612345298024325127),(710,2629943),(711,3252503),(712,13134536690778379984932),(715,3449113),(717,3514649),(718,3547417),(719,30528955942411598922194964),(721,25703202876),(722,3416349),(723,3514653),(724,110025384130638026612506665),(725,109957605916744),(726,3514655),(727,2048733844561170060473979378106388),(729,11400551742402673942569),(731,3252519),(733,2693494877130267500564),(736,3449129),(737,3481897),(739,3547433),(740,14499618272979467206722),(741,4848067889464883355353859535077400),(742,1783483730447679532),(743,14942340130748496445506),(744,1819512527466643500),(745,1842030525603495980),(746,32039670540121858879045636),(748,12130544221903226470881691335905116169),(749,108210298332287599078989862),(750,38386863152501987872251935),(752,2531609),(753,490934144717955118),(756,3209972179398599802899),(757,1720444884831887391),(759,123160269340877),(762,3547447),(764,193520556802127),(765,80273342496875),(770,3547457),(771,3468379737509561810964),(773,11363649242107258052628),(774,14942159966420623998980),(775,3318085),(777,262470492369558262365773406226),(778,30527332525343722908581896),(779,3318109),(780,981897982156013608),(781,9335119974269313155112),(784,124826276812127629019258942),(785,1139537711600033949),(786,130568674450795167709085779),(788,1026900988382969956),(789,900800198816596040),(790,30528070408622419048865812),(791,954843394345042004),(792,138548264091780),(793,1143994578694602878),(794,1000293939048493141575093026836),(795,15385071001762416369684),(796,963850593599782998),(798,113812943798447),(800,3514709),(802,572017632124321840),(804,1612349146651205670),(806,116561722212436),(808,12101519029247312207942),(809,188022797295683),(810,819735405523927094),(811,382836208453279769),(812,1035908187637710950),(815,1585320401323089951),(817,1031448573240713380),(818,684627416702812184),(821,1396172513025081391),(822,3481957),(825,127008760193063),(827,3449191),(828,3481959),(836,8043627195132965789829),(837,1008886589873487968),(840,981897982156111924),(841,1860053722890649650),(842,657604719426961424),(843,10330568524684251570193),(844,13134568224770857803817),(845,130857387729094),(846,1860039978256883743),(847,1126024166355148978),(848,123707272626230),(849,3137893),(850,115767265224433358701256726),(856,76468284571641506546483208),(857,8486403092793753395252),(859,194065480204308),(861,1126017018657079459),(862,1148557008100081846),(866,14905446626656480796713),(871,954875284611965093),(876,548888),(877,3468379739158829252615),(889,139103322087600),(890,2150098844510337059828526384988164),(895,9371972920119111884869),(905,140204712976574),(911,80273342496798),(921,186922681524277),(927,8449626707038980866180),(928,1265541735216627734),(929,139650191056927),(930,14906410421716353761321),(932,123314344747336099095494722),(934,13134545706772720951337),(936,945892588104301574292467490895),(938,11437445226701466550279),(940,130576606663339602480914454),(942,84628017435285879810891796),(943,1819512527667970077),(944,14942159953224739758086),(946,15385039467770878173204),(951,109963377180735),(959,59485042142221567771490256506192969732),(964,16980476131),(972,10330505457795518857223),(976,2213847999418284032020),(984,38387896242242555199545369),(988,1391671665264181284),(990,270245118056202276),(994,1720444882952609847),(996,10920936384940078211079),(998,8377266592201256730661659817205800),(999,860289795288826018),(1000,108211478923908318638039113),(1001,102762421323924269040902169),(1003,3579051200253008257049),(1005,3394583752915957235732),(1012,423386198627786759),(1020,31132127521588059002183716),(1027,11363649245956354228265),(1033,12544240880419607224340),(1046,1441321209106374676),(1048,1261038133911388179),(1050,226503422304287),(1051,12618036868861838114889),(1052,12618036870511105556559),(1053,2892057),(1054,3579091739243838603272),(1055,1540282755446382614),(1057,3416421),(1059,3468379737509561810952),(1060,3579060201952221798408),(1061,12618009843414641926169),(1062,11363577188362718978073),(1063,11363577188362450542617),(1064,3383639),(1065,2810185),(1066,31133308234815862091358230),(1067,3383607),(1068,2547993),(1069,2287643992258225815572),(1070,3136225745947647483926),(1071,1261048029516038149),(1072,567607605098280528745254893184366885879814),(1073,130857387319462),(1074,1261055728110739476),(1075,2810137),(1078,3456759802610970293228846808983953707041439748),(1079,12655038443398636167190),(1080,1540282755446104086),(1081,11437373172956055117855),(1082,17114833132),(1083,3383679),(1085,1148557009979424930),(1086,1387154318519672857),(1087,129754452705332),(1088,130304208306228),(1089,130306355789908),(1090,1612349146651205702),(1091,98961684234292),(1092,5637734424),(1094,6443040792),(1095,30528513261094473547677716),(1097,17114833125),(1099,17114833084),(1100,3579091739247999860758),(1101,572010485097603134),(1102,4685968444013859700798),(1103,13245226163519336554518),(1106,3416405),(1107,2892117),(1108,139103590695108),(1109,3514721),(1110,1612345298024800335),(1113,29319919527918515213860884),(1114,10268082216),(1115,140204713017532),(1116,1720444884831944759),(1117,10920927384338228887560),(1118,1589840494832894014),(1120,11363577185613537116185),(1121,16980418748),(1123,279253416822571030),(1124,262470492037476332793191841836),(1125,16980590653),(1126,1396149973305188390),(1127,3394583752915957219336),(1130,14093884496543895789647),(1131,3416373),(1132,16980222140),(1133,2213848007114865426452),(1134,1396207697397170198),(1136,25692699239112873404039188),(1138,10268360776),(1139,2924885),(1140,30528992889958886600376340),(1141,3579082728199984545812),(1144,16980082797),(1145,3383655),(1146,2941285),(1147,1720444883154198590),(1148,15384967400829514850324),(1149,115465033918152339079282710),(1150,125909249663140),(1151,126034243319974085320417305),(1154,116553870114840),(1155,99516003303448),(1156,3624304664),(1157,116553870131224),(1158,1396185707164614694),(1159,27649359932),(1160,571990141716283430),(1162,1017933926738911410),(1163,1387154318989631508),(1166,572010484359102495),(1167,1531274456545656883),(1168,3579091732649990455304),(1170,3579091732649990471688),(1171,140204713033950),(1172,12618144960200965808201),(1174,139102180974737),(1177,1139514621721690274),(1178,138544975437911),(1179,1387141674270367780),(1180,1135032463845400645),(1181,12618144956902162448454),(1183,1765480330611507246),(1184,6715317457704702353462),(1185,175930383720496),(1186,1139536614974398628),(1187,13208364209366677250121),(1188,262470492295739760873408970758),(1189,1139514621251829917),(1191,4686022487209388245054),(1192,3579091736498750930966),(1193,3514711),(1195,187468410421256),(1196,10920927384338698674214),(1197,3579091739247999860806),(1198,1396185707164639270),(1199,23689936956),(1200,1139534965237235890),(1202,436900847075967036),(1203,1540282755446382662),(1204,279256165802983444),(1205,140204712902818),(1207,1135037963283595468),(1209,1148555905367113890),(1212,900767759061950487),(1213,9297595910146922586120),(1214,32644723813277031559643172),(1215,3579051193653321211912),(1217,109963310071862),(1218,3514697),(1220,12544240884268099321929),(1221,810733700538114069),(1222,1787965337157812228),(1223,228700096462856),(1225,262463237744567271133242507268),(1226,1531274456545517588),(1229,139103590695076),(1234,1396146123605008409),(1236,12101392913613734617113),(1237,8412616116498780954676),(1238,89464237222577360865640473),(1241,196264503443464),(1244,139102919237789),(1245,2150190453584585897409895756611588),(1246,9371909852130196578344),(1247,15973589168),(1248,14610298737421724516418),(1249,12544240884268098854917),(1250,756674562896945192),(1251,11363577184513824161817),(1253,3481929),(1254,279253416688271382),(1255,4685896367176019271718),(1256,846776246755033139),(1258,3579082725447514095624),(1259,127008761045158),(1261,118207701319704),(1262,1585320401457192977),(1263,4685720713594532995080),(1264,2287643984011888607240),(1265,2793753),(1266,12544222866021097775172),(1267,1771072098453726330888),(1268,1751936540138848260),(1271,138544303775767),(1273,8523404684932469547160),(1275,15975263202941212065817),(1276,12581165902558564524052),(1277,1126026365982359730),(1278,1261038134985170951),(1279,1139537712606838946),(1280,2629913),(1281,98964569841716),(1282,175930383761463),(1283,140204713033918),(1284,117651435364375),(1285,16980336828),(1287,9408979018602543243426),(1288,1396163716931960863),(1289,15237506057473788264470),(1292,1616862093402554430),(1293,127008962560166),(1296,32644723813290777401393160),(1297,314470321470415540720478142508),(1298,1333121018059104264),(1300,127006881996969),(1302,1540298698834763798),(1303,13134536697925339521029),(1305,139105000005820),(1307,140203706310846),(1310,13208332683068834390054),(1312,1148539963522252962),(1313,125355601207437),(1314,140204712902846),(1315,14647012062339038109700),(1316,1261023840260128773),(1317,13208364209366676987945),(1318,1585336894333083677),(1319,125909249466541),(1320,130857387704417),(1321,28412966863738020437499911),(1322,139101979844796),(1323,212945636025492529259076435972),(1324,129757876101284),(1325,129757876101316),(1326,118208774864936),(1327,130857387728993),(1328,1531277205727518788),(1329,1396163717401862163),(1330,1396149973036507155),(1331,13208332681418425950249),(1332,1585336894333083733),(1333,38386973864503724162400276),(1334,846844681832268996679970267158),(1338,33249260510085932839911446),(1341,1396183508611162150),(1343,99135643833552435346219033),(1344,981897982156275784),(1346,12544240884268099248148),(1347,1261048030589820950),(1348,11437260579116744433689),(1349,14130629332913430413334),(1350,1603340847884836900),(1351,13023973324872827199510),(1352,1720444884831576111),(1353,6896281739058667973788143892611076),(1355,4021795574921199894572),(1356,210015244607582),(1357,14094708658021262041135),(1359,3579091739248268337174),(1361,25390246441303524251942918),(1363,63473212927221098099327446318045315116),(1364,1950115267191652399),(1366,195720251220004),(1369,12618036865012607426579),(1370,30528992813381748808515604),(1371,139102181236912),(1372,12617964804669589348377),(1373,1126026915805282482),(1374,1603340847884836932),(1376,169876224393236),(1378,17614157431096058850378155918396276740),(1381,1612345298225651719),(1382,21476384830),(1383,178283314408939000453610389508),(1384,14094897809210108289103),(1385,12101501004952929615880),(1386,108312969494662),(1387,3579051193653321211926),(1389,1333088032240345093),(1394,140203236311206),(1395,14094897809208564785231),(1398,14093884496543492988990),(1399,195720251220036),(1400,1720444884026376251),(1401,12544222866020157857817),(1402,140204712927439),(1403,140204712566957),(1404,13959553073),(1406,194065480204296),(1407,12655038445049581330454),(1409,1819512527466668073),(1410,127008761110703),(1413,981902380337037398),(1414,572024229194088508),(1415,12987985061900783788040),(1416,1441203012210237461),(1418,16980590797),(1419,279256163923689480),(1420,279256163923705876),(1421,100061396803607),(1423,139103590383803),(1424,15827729787694709129230),(1425,140204511650014),(1429,1387155418031472669),(1432,138004683088070),(1433,140203236507745),(1435,122408425186410819356295234),(1436,119688342092277903713206338),(1437,140204511649982),(1438,9334867750697129189524),(1442,38386973864503722148880409),(1444,11437553313092724842521),(1445,11843246591219194896409),(1446,981901280825409620),(1447,1148557008368713906),(1448,1720444884832075831),(1450,270246217567690774),(1451,2547999),(1455,16980402364),(1456,215426352508498191853126098952),(1457,1396185707164639254),(1459,1062975421308969141),(1461,1261048029516054545),(1462,1616862088905768998),(1463,38387195238940657773371433),(1464,127008962543780),(1466,279252317310787604),(1467,11437553330685045284889),(1468,12617996332616565071891),(1469,12618036865013211799574),(1470,887308094182588581),(1471,139103590318248),(1474,981897982155882520),(1475,9408979019151762096290),(1476,15237433991081979469849),(1477,1139548157497426082),(1479,115465033918153988346667030),(1481,193528073035870),(1482,1400671166997897238),(1484,31133566520765789206003734),(1485,1396163716931960851),(1486,31133418915280303409061913),(1487,1585336894333091871),(1488,139652338819167),(1489,13134536697925339783204),(1490,1603411766250586148),(1491,1261030437329993745),(1492,140204712763580),(1493,8523413693230765883526),(1494,17114652898),(1495,1148544911861473446),(1498,13430833022658805334084),(1503,124808865546388),(1504,1261055726500126728),(1505,193520556818509),(1506,14294892568),(1507,14093884489946423287870),(1509,252559716987521837668862312452),(1510,12876304794493026664514),(1511,2150165702038314504837535380291612),(1513,1008926177124515936),(1516,14905446627756126642217),(1517,14906410421716219519017),(1519,1612349146650796070),(1520,11363649242107862130708),(1522,7822122094977765023765),(1523,954848886466486293),(1526,103915929854108),(1527,119687567288493311217205314),(1528,1648378493358686257),(1530,11437373172956055117849),(1531,107607384908447333017559113),(1532,11437445230550093045801),(1533,10330559516384411435016),(1534,2150175606465360032561456377667590),(1537,15237433991081509568537),(1538,210015244632123),(1541,8707894651362471149736),(1542,462799306878925532512718438117670727499780),(1545,12101424440460393652249),(1546,4685909891719534927894),(1548,17613609726801645310645872814238875652),(1549,15089828501747556081668),(1550,140203706269759),(1552,1585320400853270605),(1553,1819524075560099884),(1554,7139722650202174111517055874777132),(1556,119989097627488584571437060),(1557,8296352310013454361379438493581316),(1559,1261055727171215367),(1561,1819512527802261548),(1565,684593876161511445),(1572,1387137825308483604),(1573,123315119627687931564097602),(1577,140203236565190),(1578,140203101945908),(1580,140203236565158),(1583,1076487319165960318),(1585,16980418724),(1586,9408974510595741392935),(1587,882804489857040436),(1589,130855843782801),(1590,138553096519884),(1591,1035947774888738918),(1592,140203706310878),(1595,6715299436706505596949),(1596,6715425574331791884309),(1597,886453927976544622506294968343),(1599,1819512527668027438),(1600,8264952076524132671509),(1603,1603338098971279396),(1604,810733705034899477),(1605,8412399899736201928725),(1608,1261055726500126740),(1609,102266461036706),(1611,17114833069),(1612,1139548156826337442),(1614,1387164214124494893),(1616,981897982156128310),(1617,9371648620262064889941),(1620,1139548706112372898),(1623,15089819494548301324294),(1624,15385048483766427336781),(1626,139105067114692),(1636,6308091860250353609142682482032660),(1638,127008761045089),(1640,2150175607069896720337864199553028),(1642,3210116312180875042841),(1643,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde228bc8dd094d 0x215427f842d0a1e 0x1b4a1bcc30f02ba 0x7b41d14575916a) (w 0x60411e8bbe8bef 0xc9c0048875112e 0x13542fb8ae50716 0x1b9c5998bad0e26)) (q (w 0x2bdc1ef80cf10aa 0x1b7436882250aea 0x97c366843907fe 0x97c377825f120e) (w 0x83c34f8618847b 0xa74260824906ea 0x1d842fa8a070d1a 0x2e6432784d903be))) (q (q (w 0x1b6c1f48a750c0e 0x90405880c70a4e 0x11b42478471061e 0x1bdc12988930ef2) (w 0x31c059857f06f2 0x3a45814253847a 0x16b43b080930222 0x164c2f9804b01c2)) (q (w 0xa9c34e89a513c2 0x1c040ae87210872 0xffc12987710fce 0x8f405880c70166) (w 0x240c040938482 0xe2c193887507ba 0x17dc0708ae50112 0x1c4c3e685190b26)))) (q (q (q (w 0xf7c3bd8b33175a 0x3a606383ff15ee 0x27ea088c7130e55 0x7ac1078b33078a) (w 0xa745c48249085a 0x164c42b869d0222 0x149c074805d01ca 0x1d6a074c0c70afe)) (q (w 0x1622088c127175a 0x2241c583270012 0x164c2fb80e10952 0x1c4c272869d0a32) (w 0x1f943908b33175a 0x2bdc2bf83df01d2 0x3a608880c707fe 0x24e449823d0126))) (q (q (w 0x7ae12b82190ed5 0x212418485f715c9 0x1e8c02e87130e36 0x44412b876b0f5a) (w 0x2bdc1ff809303d6 0x143c27f4093847a 0x2e9429a40ab8156 0xfc40385150a1a)) (q (w 0x41a01fc1311086 0x177a0f5c7530572 0x1ea4108822d02ce 0x4c41ef8c9703d6) (w 0x1e449341678f22 0x2c8a03cc4eb170e 0x1745e041eb8892 0x94e0ae8a3c8433))))) (q (q (q (q (w 0xde609982e908f5 0x50c649847d035d 0x11f626185130a56 0x54a28ac4470bb9) (w 0x11619380450012 0x2aa0a9c47d08a5 0x114e0ae80ab818e 0x2ae0ae830f0155)) (q (w 0x149c29c827d02cd 0x2e242c98bc082cf 0x15d60ae880e88fb 0x9643bb825702cd) (w 0x1626098837e82cf 0x230c5bf851316cd 0xb6a2d6c4c3057e 0x134464845dd86b6))) (q (q (w 0x111c23e44d1854e 0xc2453645f78552 0x164c254885710a2 0x31c4f080e502aa) (w 0x1afe14a83a28d3f 0x21ea0d1c4470345 0x14d42648b4d0892 0x1b263a5852715ea)) (q (w 0x2d3236dc4ed18d5 0x16cc13846eb8992 0x1cde13e88968b67 0x1d7a39dcc7f0459) (w 0xa541d18bdb03a2 0x2f0c1ca841d0b9e 0x2f6a14ac46108ba 0x109423143a38ebe)))) (q (q (q (w 0xb223e0c3970f3f 0xe8c15287cd83f2 0x10bc3e085cf0747 0x1d9c3888295086a) (w 0x12fc546481d905e 0x14d4044811c904b 0x1a9447d411d84d2 0xade15b80cf10de)) (q (w 0x197a352c46d0331 0xab43e6465f8cb6 0x210610281ae8f9b 0x2922422cbcd0855) (w 0x1442b5485580a2 0x21443a8846090d3 0x7f4165475190ee 0x13842a1486b850e))) (q (q (w 0x142c63d83e889c3 0xd222a1c837061e 0x23544e04879872e 0x150c28383bd0b6e) (w 0x2a644798851106e 0x32c614454390ee 0x12c44a3882290f7 0x17240ef893e9117)) (q (w 0x17264458947147a 0x145e18483e10a2d 0x222e04e808d0ac9 0x2fbc230832d07d1) (w 0x107456248918f82 0x11745e183e906ee 0xe6c3cf489588c2 0x2244030889517de)))))) (q (q (q (q (q (w 0x22c4c6855b0af2 0xefc05640618036 0xfa400d803500c2 0x194c07280e107ca) (w 0xe6e5c9850080c3 0xdbe1b7836d0909 0x21bc2c984b100c1 0xaa407784b7151e)) (q (w 0x26a2030c0c7086e 0x141c41b43e5861e 0x21dc42885eb088e 0x34e1df80d2896f) (w 0x17342b1887b0ea9 0xec22bcc29f1866 0xc5c1f44653811a 0xefc5bc4755818a))) (q (q (w 0xc3c559877e877f 0x45c0a982be8eff 0x284c122849a822f 0x1d8442f415391e6) (w 0x1e7e2da85b90ab6 0x217e3b0885f0ac5 0x1e2c3f682a90b65 0x16ce3f287e30ee2)) (q (w 0x20dc1f48acb01a5 0x191c33a86a70bd6 0xc3c29a811d0a3e 0xde454682df097e) (w 0x154069411d88f6 0x62441b83e91596 0x23cc25b86210586 0x19a40f885c710a2)))) (q (q (q (w 0x10dc18781310ce2 0x17ae2b183a281a7 0x1b543c580ab0ed1 0x1cc44b46478f2a) (w 0x1b8c05587e090df 0x100c437880f0eee 0x1e0c09b83b29123 0x1df43bc86d3137a)) (q (w 0x90405883df0ef6 0xe441cc43b38422 0xe46120815d0a76 0x20a437380c702dd) (w 0x1b8a1c8c3b30722 0xe4440787770156 0x16cc28f87b08723 0x1f943f086dd0fda))) (q (q (w 0x191c20188910722 0x283c45b43918806 0x1ce1ef8073020e 0x196c42888f30efd) (w 0x2494230804d00a6 0x59c3d44107861e 0x59e1c8886f101a 0x806100856d0bad)) (q (w 0xb2c09a82a3055a 0x12fc13e8479058e 0x186a156c5350a72 0x814280850309de) (w 0x14a439a892d035e 0x17f433482ad0a56 0xe5c1ce85430d6a 0x1e0c23681070726))))) (q (q (q (q (w 0x1de43b686d3137a 0x41e1ef877b0efa 0x4c421b80d30239 0x34e37286ef08da) (w 0x16a432785c71449 0x31fc1de81f11276 0xe541cb86811382 0x564492898d0ac6)) (q (w 0x10dc046809d02be 0x1ebc3da859f057a 0x17418780b10f56 0xb242c08a8c823b) (w 0x18842fe8669058e 0xe5c15e81590262 0x7c602e830f124a 0xa6c0f8829d0451))) (q (q (w 0x11b41878847016a 0x17415e81550262 0x47439483df1742 0xfa069c0d3173a) (w 0x31fc0b485bf11ae 0x3140e885630b72 0x274385818f0a96 0x10dc02e837f011a)) (q (w 0x20a437381310b3e 0x1f2c411875b1032 0x1c9a01fc10701a6 0x1b8c187805d0346) (w 0xfc4078777102e 0xfe1c8840302ce 0x158c069cc7f0975 0x1edc3f3808d013a)))) (q (q (q (w 0x1c042a586b103a2 0x34a083c7470b12 0x1c042b1854b03a2 0x1f9c3f08099011a) (w 0x34e3f687b70e8e 0x7f42b18c7f0c69 0x34c0f385e903f2 0x1edc3f3810700a2)) (q (w 0x1fb421b86dd0262 0xc5c42340d38fc2 0x34c083c0c50096 0x1d1c03987ed086e) (w 0xe443d187e10dba 0x100c3f187710fca 0x10744ad403f807e 0x25c60d8349077a))) (q (q (w 0x28945268a2280e7 0x170c33389470546 0x16642ce88f30c42 0x1ce03980e70b26) (w 0x1e2c3b48b9d0e31 0xfc3ca86d50f22 0x242201fc3fb0806 0x97c371823d16de)) (q (w 0xfc187822508d2 0x34e0498782812f 0xd8c08ec0c71829 0x59e187877701a6) (w 0x5a606c80930535 0x2c43d780730df5 0xe5c1ca884708a6 0x1741878437124a))))))) (q (q (q (q (q (q (w 0xfc059816904ae 0x1cc12b87a880e7 0x25c0b3830f08a6 0x95c3d54073807e) (w 0x25c0b3845300e6 0x2e3a039c30f007e 0x20a42c98aff10ee 0x1b9c06380e901ca)) (q (w 0xe54553409784be 0x25c12b87ac81d3 0x97c373805d101e 0x1ce039803f0ef6) (w 0x28b2049c53f0125 0x10dc06387b115fe 0x59e15188c8812f 0x24c3f680971305))) (q (q (w 0xfc3f0825f0dba 0xfe1fd80730fca 0x21dc163856f1171 0xaa4333865b0c0a) (w 0x2a9c1968a2480e7 0x214443b85c11276 0x18043028625072a 0x29342308bc30bfa)) (q (w 0x1afc0e88073052a 0x21443ac4073886e 0x5a607285930b3a 0x1f342b48521154d) (w 0xc2c0c7c60510ee 0x2494333865b05c6 0x79e21b84611242 0x63e333818f0cb5)))) (q (q (q (w 0x7c63e6875f058d 0x118452681f901d1 0x22ac0c48a250f82 0x180430188770b82) (w 0x308c0f840e98bfa 0xe5c0c78a4d0b9e 0x21ac21b81e7072a 0xf8c43d8afe8313)) (q (w 0xb1c2b182810b9a 0x10dc3e6886b03e2 0x21dc09980fc831f 0x17f430180e910a2) (w 0x3a60c4805d086e 0x1ba436580731211 0x894039c6e50da2 0x3f402e816881fb))) (q (q (w 0x1ebc07486fa81fb 0x17405d80c70f56 0x123c07e80730162 0x412b80b1044a) (w 0x11a4030876a80e7 0x21540c74061844a 0x17f42c980e5006a 0xaa407780c7023a)) (q (w 0x1f9c38086dd0f46 0x2cc00e806100e6 0x100c00082570162 0x13a435f4035807e) (w 0x17415480618d3e 0x1d4c3bb86e30f52 0x95c00e803508ca 0xd601f84030002))))) (q (q (q (q (w 0x1c4c02e829d0d3d 0x156437187a909ca 0x95c00e84650eee 0x199c40e40738002) (w 0x3942cd859d0c06 0x1fb43da805d018e 0x1cc049823d01a6 0x2cc12b80b1006a)) (q (w 0xd601f84030002 0xfe3c182a90ed5 0xada01ac3fb0069 0x143c4744073888e) (w 0x24e09882e5156a 0x1eba069c8e71579 0xb9457740e984b6 0x3f6273869a81df))) (q (q (w 0x206a08ec91707a5 0x9643be809316fe 0x1fdc05087e70966 0x5a641583f30f2e) (w 0x4c444288f51559 0xfdc0b441898962 0x201407486e904ae 0xdc38d40e98f5e)) (q (w 0x79e0ab8c18831f 0x10e439141f1848e 0x1e3400e878e8453 0xa561728abc847b) (w 0x1652156c7b917c1 0x745a642b784d2 0x17457e43179616 0x39c00f83d686c7)))) (q (q (q (w 0x2294333859d013e 0x6c07043918cba 0x2d5c508401b81ca 0xbe0178033022a) (w 0x2a4a019c44b1489 0x270c07080e70062 0x314c0238c58822b 0x1e9c00e87a4808f)) (q (w 0xece14280368733 0x1fea223c0370e45 0x144c5d6444b8d92 0x43fd44539676) (w 0xf7c194833e88cb 0x68c391433f8896 0x96c12b84648897 0x1fd4187844a88cb))) (q (q (w 0x96c36f805d08ca 0x1dca19fc33f0ffa 0x13f219fc33f04b2 0x2dea225c34b06da) (w 0x164c46b885110fa 0x119604c80e10b2a 0x20ca234c0270ee9 0x304c3b444fd9666)) (q (w 0x150e3c689ab0f16 0x15a6049850b1025 0x129e0918127094d 0x15be228844f0d21) (w 0x167e09882a90ff1 0x1d8a2d4c01d0ec5 0x16a431783ff006a 0x11cc1fc874f04c2)))))) (q (q (q (q (q (w 0x16a600a800d0022 0x48424384c30ec5 0x1b442d48757024e 0x16ce2618a588b53) (w 0x49c09180111755 0x170629686ba8b73 0xcc22ebc2af0e29 0x186e4568331861a)) (q (w 0x122a312c5271465 0x352245c1270242 0x35610880950152 0x49e093812111f9) (w 0xd561aa834f0b81 0x15a2158c2b115e1 0x2cf439c45c18142 0x49404480a1063a))) (q (q (w 0x179218ec0d90242 0x64610885df0322 0x204a31ac05d17f5 0x191e1db875d13c6) (w 0x2a22340c2610001 0xfa4287842d183a 0x30442b88511572 0x156e046855a8d23)) (q (w 0x2c45318bf50159 0x2ac3da46b18482 0x1aee00e88328d6b 0x2294421859107a1) (w 0x1b2612f879c8b23 0x211a368c25d0f39 0x2b238ac4350616 0x1ec4fe801b0bd6)))) (q (q (q (w 0x2e2426885fd0b26 0x2fc3ec882f0872 0x1d4e19180fc8bd7 0x1d0c2f583f31015) (w 0x1e0c36486ef0ffa 0x17ae3ce82570f6a 0x1b2641480ab0fd9 0x67c0e081cb0235)) (q (w 0x1b442f587308237 0x574236897c8383 0x7041fd88168bd7 0xffc3f641c18ffa) (w 0x1c4425088328da3 0x5440a5819f06fe 0x89409487670056 0x1bbc1ff87ed00ba))) (q (q (w 0xa6c41444a18f06 0xfcc4058a5b0eb3 0x5ca3adc1cb07fe 0x1cc404188490612) (w 0x3cc20b86331576 0xa6c4148a5118be 0x1fb402e8817044a 0x1741bf87110dde)) (q (w 0xbec08686ef0fda 0x7243ad83d90902 0x205c112814b038e 0x12841f9880b07f6) (w 0x174094837f0e22 0x1e0c37783ff0fda 0x13142be87588107 0xf745df83c5090a))))) (q (q (q (q (w 0xfec041881705fe 0xffc25083f31016 0xf1407b40838f06 0x2c01683dd021a) (w 0x5340a881a1038e 0xdfc38880831486 0x1fb402e82250252 0x12843c186ef07fe)) (q (w 0x3ce26284848107 0x3de0ae830f09fd 0x984041c4030105 0x10d41ca8950829b) (w 0x58c3a080e482a3 0x76424e4173809a 0x17c4463850b0cf2 0x58433582a5049e))) (q (q (w 0x2741d241a1818e 0x5cc29981a1011a 0x71e0638211061e 0x1fb20e4c46d1569) (w 0x1d0c25e83ff038e 0x441482590f6a 0x1f6441783f31016 0x20c37782250252)) (q (w 0x7044198731029a 0xd7c17940838ffa 0x70609881c8829b 0x159a0e3c08d0ac5) (w 0x1f4025805d06d2 0x2154073810507ae 0x166c2d3864101c2 0x133434d41c98136)))) (q (q (q (w 0x2644b4424f88de 0x8444b4429b8422 0x2cdc2e842f38552 0xd8c23042fb8f9a) (w 0x300c33983e885ff 0x292a1b1c0c710a2 0x31c425543699432 0x12062fa8a10874b)) (q (w 0x31c24ec2590f09 0x1e54359846d14ea 0x100c01a86d50002 0x281c21684d907fe) (w 0xfcc3c7879b148a 0x1a4441a44a18f26 0x9f40f987190f0a 0x325c29c8b8b0572))) (q (q (w 0x435985270e72 0x1e3c1ff84030daa 0x1286250879b07e6 0x1282255cb890cbd) (w 0xfe413144a198aa 0x7ce0f981ae899b 0x262227fc3f50f21 0x17d445282470a1e)) (q (w 0x14ce525867d0cea 0x1e6c29387391715 0x15bc264887e8afb 0x15f40d382bb0d7a) (w 0x1e6c250823d0a7e 0x2fc24e87688577 0xb944678ad700ba 0x108c38c8c550f26)))))))) (q (q (q (q (q (q (q (w 0x8f415d80330f22 0x3224250878d0f36 0x252c37c878d0daa 0x1ce4522856f1752) (w 0x8f415d83f70f16 0x14ca24ec79b0942 0x22d4484815d054e 0x1c4c3ca849d01b2)) (q (w 0x1be421183f70f16 0x31543c987391296 0x2ea450384d90f1a 0x1e4438c8a450ade) (w 0x128411e82bb0066 0xaec50384ed0f36 0x29ec1b440338f36 0x292c33e85f502ba))) (q (q (w 0xf341fb823c8577 0xda6443878b0f36 0x5e445a80970da9 0x12862d68034893b) (w 0xca43cd83df047a 0x12743ca453386d2 0x14cc12c86810f0a 0x1276019879d0f36)) (q (w 0x14ce24e83f30f1d 0x15be0198a030f39 0x394070804d1589 0x2f0c2c983950036) (w 0x2a3c159846108ba 0x1b5438c843f017e 0x226c12c878504c2 0xda4299856f0f1a)))) (q (q (q (w 0x1e1c3cb80330f3a 0xeae1d58ab68567 0x22044d580d30fa5 0xca43cd84bf0986) (w 0x14ce5f684f681a7 0x2bcc3e982df18cd 0xda402e89570846 0x255a2b7c2b30ed2)) (q (w 0xda4159876900ba 0x140c1c485328afb 0x4a44f381f709f6 0xb7c4d5805f091a) (w 0x123c069857d15e6 0xca4019879b0ade 0xacc3b4836900ba 0x108c06c8c89079a))) (q (q (w 0xfcc3c640d38df2 0x34e24e878f01a6 0x1b5424e83f90f1d 0x13a42a540d381a6) (w 0x188c25443898e72 0x181456685368a67 0x95431384bf053a 0xfbc03389a91442)) (q (w 0x1e4c4d585330612 0xfcc3c684cd0652 0x1b54159876900ba 0x11ac28d851307f2) (w 0x1e3c069838914a2 0x297c3cd8369093a 0x34e3cd80d30712 0xe262fa86770bb5))))) (q (q (q (q (w 0x14ce3cd82b316fd 0xa543528bf7152d 0x23cc3308a2514c2 0x272c2e388a51086) (w 0x11b4313861f0c3a 0x210c5da88128adf 0x32bc0738595114a 0x15f62e783490d06)) (q (w 0x15f453488a714c1 0x26a41ca83970626 0x26ac02e856f0a86 0xfcc1fc878d0daa) (w 0x1e3c19487970f0e 0x1e54019879d093a 0xda4159876901a6 0x13fc019c5330f26))) (q (q (w 0x34c1fd823c81a7 0xce01987910f36 0x34e099809f13cd 0x140c28081cd03e5) (w 0xc4c19a413384de 0x7ce51b8a50839b 0x27f4061815b0e81 0xe24354423d8a1e)) (q (w 0x296a159c5450d5a 0x1adc2314313898a 0x14c026898c86d3 0x314c02383268713) (w 0x12762638a5a808f 0x249a262c43f08c1 0x13fe27584c788a2 0x151a299c2e113c9)))) (q (q (q (w 0xe5422c44e189c2 0x2ce426945438876 0x10f61ca843c8a8b 0x50a13ac2750f9d) (w 0x984376414388de 0x2742ad456f8f02 0x15f621b87508ab7 0x70e13781c30f9d)) (q (w 0x9be37080990e09 0x159a2e4c48f0b91 0x159e1ea83d306ca 0x143c2edc50b1569) (w 0x4842d9465f87aa 0x2582340c7630ce7 0x7437046918792 0x743ba469b8dbe))) (q (q (w 0xbdc24e46a58ee6 0x2154617898c85ef 0x9240ed824a893b 0x4ce0e1813283b7) (w 0x112a1e0c2110781 0xc2c0a8444b86e2 0x1646172859082a3 0x5d21d0c1ff0741)) (q (w 0x2342f4417583fe 0x1ace1b08bce8bd3 0x27fa255c4390955 0x30c0b944a7894e) (w 0x34e02880d282e7 0x1e6a06ac6d901a9 0x92a35bc6ed0142 0xc4a125c2111992)))))) (q (q (q (q (q (w 0x120432742f585ea 0x7ae29681ea8903 0x138215cc2b91481 0x312c34783490882) (w 0x200400e87f289c3 0x3940618cae8dab 0xd241c486f981ce 0x3082389c43b1672)) (q (w 0x32bc4184719872e 0x1be4029804d0aca 0x6ce0d984788df3 0x3cc009832501f9) (w 0x53419a40f388de 0xe240e640fd866e 0xeec30d89c10baa 0x20ac001414d8772))) (q (q (w 0xc9632b872e839b 0x1ecc19283fb0ff5 0x15bc12e82590f36 0x17423e43378f02) (w 0x101c376872f054e 0x1cba23ec337085a 0x103a2fbc05d0bee 0x207c49c898919aa)) (q (w 0xedc19487d51056 0x16fc4218ba2881f 0x85c0f38a25025a 0x85e124824d0a1a) (w 0xcdc20385f70dd9 0xc2c2bd840e849b 0x1745b08a7f107e 0xb9423983b7018e)))) (q (q (q (w 0x17c44e585ed114a 0x1bb2207c5f312a6 0x1154207857b880e 0x13cc4b9440f866e) (w 0x30cc2a985550362 0x85c1888563053a 0x2d8404f808f104e 0x31c055805d0c8e)) (q (w 0xb9420784070dda 0xcdc3b187d51056 0xedc126883308fa 0x209c0a78046811f) (w 0xca41ef83370156 0x23c40f824d1066 0xfd440440478af6 0x1fec20287eb008e))) (q (q (w 0x2741e0404787f6 0x170c2f688d717c2 0xca047c5f10cf2 0x53e3d9809f84ae) (w 0x219c31a4047808e 0x209c4f783b716f6 0x1bb41fa8809066e 0x85e1fd87fb080e)) (q (w 0x9e455d84170d11 0x9f4015810d010a 0x8cc0a5820f0e1e 0xa40e5823106fe) (w 0xb7c5b88a5b0252 0x165446b88a507aa 0x5e410b846f01ce 0xedc19b87eb00ba))))) (q (q (q (q (w 0x28411283f51012 0x1fec02384070dda 0x4c42d7402987f6 0x284014881f1272) (w 0x20243fd83b7008e 0x1bb419b83f507f6 0x27da014c7eb080e 0x170404986430a1a)) (q (w 0xa2015c0a10262 0x223c4704029880a 0x1674333857c808f 0x2e544d240858b26) (w 0x43639780c70872 0x85e063815d0495 0x15cc071817d1181 0x20fc209864f0b3a))) (q (q (w 0x8441db80c70142 0x24193831e81c7 0x2ff42b4424b8602 0x7c2b3424d9312) (w 0x170c3208b9b030a 0x177c2f285e710ae 0x15dc0ae88e10462 0x1faa188c3b70422)) (q (w 0xcde07b83278812 0x2fe4207c66b0af1 0xedc2bb88610bda 0xcdc065812b025e) (w 0x20ac3ea82170dda 0x2fe2209c2110262 0x158c095882b1866 0x20da095c7d5025e)))) (q (q (q (w 0x22944a9853317de 0x104c09585ed0be6 0x1bb419b80cb10f6 0x15dc3ea882b042e) (w 0xedc01488150422 0xc9a10bc131025e 0x12242358499061e 0x20e43a483d105be)) (q (w 0x17cc452867912a6 0x46409585ed0be2 0x207c10b86b7012a 0x1f5441581290262) (w 0x8442bb878102ba 0xedc01488150f36 0x60c05486f48233 0x235c2e1822d0462))) (q (q (w 0x1f5441585ed0be2 0x8442bb878102ba 0x4ae08c83b70f36 0x85e41582831865) (w 0x17942e18bd90305 0x2a42b18217126e 0x83210bc7d51056 0xb9e17382e119a2)) (q (w 0x614188801f0781 0x179447985c305ce 0x85c47082310bbe 0x1f54415812b17f2) (w 0x8442bb878102ba 0xedc01488150f36 0xd0c188401f8232 0x32c5cd809501ee))))))) (q (q (q (q (q (q (w 0x1e040ae8119003e 0x20ca00fc79b0422 0x55421b830915ca 0x21445cd83e307ce) (w 0x25411885df10ae 0xa440a83b70196 0x10d418c41198422 0xedc1f3883f0c26)) (q (w 0x10b421b84fc8257 0xc9a173c029102a 0x31c37689670c26 0xf4c20d84210256) (w 0x177c2f388510c82 0xedc41588e10462 0xb9c1088029102a 0x2f1a095c8270232))) (q (q (w 0x2b94254883309b2 0x214443b89670612 0xc461738029102a 0x91418885df0e75) (w 0x9160aa82111056 0x20fc32785730e75 0x4ac0548563048a 0x1f54415815b02ae)) (q (w 0x209c08c82e70422 0x1b140c141578f36 0x17c446b85c3045a 0x85c2b182470bda) (w 0x8443ea882b0152 0x294c08c81570256 0x209c1738211076e 0x4663c0879b003e)))) (q (q (q (w 0x139c1b884090495 0x297c2378a5916e2 0x4640948131103e 0x209c17380e30dda) (w 0xf341ef879b003e 0x9043c08029102a 0x25ba071c25f003f 0x2ccc272846f0bde)) (q (w 0x335c1d78833175a 0x167434b86c70816 0x1bb4063883f0c9e 0xf341ef82e701c6) (w 0x209c3c08029102a 0xa4086881481c7 0x38e071878102ba 0x1bb2086c12d0bd5))) (q (q (w 0x7c071811984be 0x7ca071c14f003f 0x10c0bb412b89ca 0x1adc25c404383de) (w 0x96c07182250dda 0x205449a801f0f66 0x38e0e6801f8052 0x2aea0a7c30912f5)) (q (w 0x31b41108531078a 0x1d8c5828267035e 0x55e17a82f708de 0x25220adc0291029) (w 0xf5c1e983b90776 0xddc51785d482ef 0x29fc4d4850b047a 0x229442189cb1026))))) (q (q (q (q (w 0x233c2ca8599084e 0x73602e82e501ce 0x17d4035c06b0e49 0x143428588130c86) (w 0x14f425f82e508ee 0x20140e68705052e 0xe0a0f7c02b0f1e 0x204c1bb83610772)) (q (w 0x190453f89a907ae 0x7340f7866f130a 0x1efc40482570f4e 0x1e3c22a82e5100a) (w 0xf3406c840b0056 0xb5438241ef8652 0x224050809b0f1e 0x20240f7847302f2))) (q (q (w 0x85e02e883c83df 0x73e0e7837309ad 0x42a11ec30b15a5 0x1574124410b84ea) (w 0x2102122c85710a2 0x10fc4a742098412 0x22ac2be424b855e 0x299a133c5fd0c06)) (q (w 0x3dc286850f113e 0xb5637c834884eb 0xb9e1ca830b1249 0x2e240fb865b0735) (w 0x4ac216829d01f6 0xa4a17acb3309ca 0x1722149c395061a 0x10b459942f78cf2)))) (q (q (q (w 0xc3643182548617 0x39c07280bd195d 0x11d41a489c10712 0xc661ca84608623) (w 0x10cc38c843d0621 0x74c0ec849a8623 0xcde0618798864f 0x105213dc53104f5)) (q (w 0xd0e0538211050a 0xd86224844d1615 0x21b21b9c1ef0fdd 0x11bc52743778172) (w 0xe6e21187fa8707 0xc0a1dbc4d90389 0xa2a1dcc3dd07fe 0xf4657f843710e2))) (q (q (w 0xf7640480e30ff5 0x2fe21f3c08d1375 0x93a047c211011e 0x141c4a7441389ca) (w 0x79220ac4371132 0x77426e816103aa 0x2a6c0f241d5856a 0xad40ee84dd02c2)) (q (w 0x7762fc811482c3 0x1e84019898b17c9 0xe415f41e5844a 0x1cf426681438286) (w 0x16b215ac4d50732 0xe6215ac2b504ba 0x109e1ff841787ee 0x1ea41fd83f50731)))))) (q (q (q (q (q (w 0x158215ac7b3056a 0x1f3417d88c9072a 0x113613f884c8893 0x312438c8a690892) (w 0x167446b86030cce 0x28407385950b36 0x1f342e9444980ba 0x180c2708c49180a)) (q (w 0x2141cb88d710ee 0x15842ca85930b36 0x118621b805d01ce 0xe163e68c7f0709) (w 0x21dc4558bc309c1 0xe142fe860304ce 0x27404685630aca 0x202421b87e908c2))) (q (q (w 0x1f5422487fb07e6 0xfdc1ee44619056 0x11843f5815708eb 0x9643c0825b0dda) (w 0x136412b8033091e 0x11bc5d6883314a2 0x11f612d86de82af 0x16b2244c25b0dd9)) (q (w 0x55e15a815704b2 0x1ffa17ec2fd001d 0x1741bf4499803a 0x126e2d6815a86ff) (w 0x55e15a825902ae 0x2eba15ac33f0fb9 0xefc24e433f82da 0x12e61128262877f)))) (q (q (q (w 0x1336381801d0e09 0x1a6c3f7802b0fbd 0x7ca26bc6a51002 0xac40f40ed81da) (w 0x13f6013803283e7 0x2a1c3f5455d8056 0x9fc15180908acf 0xdc39245698426)) (q (w 0x24c28580468aef 0x117e2c8845e8127 0xac2bcc3f70fc1 0x15ec12d86e28af7) (w 0x15ec1f987f08af7 0x15ee3d48157101a 0x1fc400fc01d003d 0xffc2bd87ff02f2))) (q (q (w 0x5e400f457d8fc2 0x1fc401a815a803f 0x55c2bd87ff003e 0x7e0bc857d0652) (w 0x1ea400f82590eed 0x1fba00fc7a9013e 0xac37742b5856a 0x1e0c410857b8fda)) (q (w 0xcc00084d68afb 0xac39045918052 0x96c0ab85908b5f 0x96400f825707f6) (w 0x1c5a2c8c01f080a 0xfd42c845af8b5e 0xfd434d4591803e 0xfd41cc80288b83))))) (q (q (q (q (w 0x7e00f83fb0b22 0x1e9c1fc855d0dad 0x974000455d8f56 0xf7c1cc80350806) (w 0x16463d9842702ae 0x172638d88cb006d 0x2cca2f5c5290f6a 0x97401985eb089e)) (q (w 0x109c3d1855d0ed6 0xfcc3d28157003e 0x17ae3d985910f4e 0x32840c6c18d137d) (w 0x139422883ed0952 0x1e942ae876b1666 0x1e8c2c887a707e6 0x55c00f87b3084e))) (q (q (w 0x63425445ef8bd6 0x81c01c8534831b 0x16412145f78e7a 0xeac28186b90726) (w 0x1722121c4c90bee 0x90c65084e71662 0x90e3da842d07da 0xfc405a8ad70641)) (q (w 0xc8c5288a290a32 0x90c172873d09ce 0xcc63c85eb0bde 0x1eac2ae876b04ba) (w 0x1e941fc86d702ae 0x1e8c2c887a707e6 0x90e00f87b3084e 0xe4c27487d70641)))) (q (q (q (w 0x13242fb8503137e 0x1dac2f582431942 0x1e9436b82e50aba 0x16443d383f307f2) (w 0x1eac3d984270f46 0x90e00f81570e7a 0xac3fd432184b2 0xeae40f87810912)) (q (w 0x1cd41d9854b0ded 0x2d7a1f8c02b0b5e 0x2c142d7803704fa 0x1cd4034857d07e2) (w 0x11242be43f18056 0x1f1c3ab877900d2 0xfc61ef80e907e2 0x144c29c827d095d))) (q (q (w 0x24a224c033084f 0x3222049c2e50262 0x112458280930a96 0x1b4c37280690afa) (w 0xc8400f83f10b52 0x90c12b803304b6 0x9f422343f182ae 0x152c5828b5f088f)) (q (w 0x1ff42c487030e96 0x1fcc3b9806900ba 0xeac1f8874b08fa 0xcc19083f3003e) (w 0xeae0ab824304ae 0x179c52b864100f9 0x182c0f2803100a2 0xa142c484230766))))))))) (q (q (q (q (q (q (q (q (w 0x1f7405087b70e02 0x9f425d40318262 0x152c5828b5f03cb 0x1f8c034857d0062) (w 0x1f743f586dd0ee2 0xf7c1f983ab0e8e 0x95c019801f02ae 0xc6121825b0642)) (q (w 0xeae3f580010fbd 0x2d7c1d9c27d0aed 0x1624382854b160a 0x200440586e100ba) (w 0x55c00080690eea 0xc8412b8033003e 0x13821f8c24304b6 0x21dc455856517ee))) (q (q (w 0x16f42e2809d1086 0x17a40d489e70b7e 0x10dc17387e90262 0x156c2b041a980ba) (w 0x2fc428086870726 0x294423581a903ee 0x11843f482e709b2 0x1f54019848f086e)) (q (w 0x55c40f88091056 0x1224190878100ba 0x16e412b83ab07e2 0x7c121803104b6) (w 0x13940a780ec8353 0x202402e81a91066 0xeac1f887810912 0x95c00f80310b72)))) (q (q (q (w 0xc6121825b0642 0x1f3456885d30e91 0x180c3338c4907a6 0x167446b88a510ee) (w 0x84c2ca85930b36 0x185407385090a1e 0x18345f040ed8142 0x53e30185e7070a)) (q (w 0x4cc31184e90619 0x108c29c84cd1296 0x22ac05280b503ba 0x89c0a7859b0c82) (w 0x15c36183af125a 0x202c07680510096 0x1efc3f780a100d2 0x1a943a780e91002))) (q (q (w 0xfdc1ee80010d36 0x7c0ab803107fe 0x96c19082570066 0xe4c4a8401f8486) (w 0x139c19184a88063 0x29600e80e280d3 0x93a076c6bb1015 0xb7c37f831318be)) (q (w 0x16b41fc857c829f 0x55e07681791066 0x7c0d4c6570e61 0x55c3c182610dde) (w 0xb7c52d86fe82af 0x90e0b689d6844f 0xfd4076425796be 0xc4e12f8032861b))))) (q (q (q (q (w 0x17c419432182ae 0xf343b384e9051a 0xc843778027049e 0x55c01980ed07be) (w 0xca1f8c30d102e 0x1e0c0ab844984ba 0x24540d743f187e2 0x72c11b84e9029e)) (q (w 0x25fc16f822716e2 0x93c12e878300ba 0xcc076876708de 0xfc438887ed02ae) (w 0xc84377830d102e 0x9c12e8782829f 0x205c19086ef029e 0xf7c0ab8033061a))) (q (q (w 0x3b607683f701da 0x120a0a7c0011065 0xf6c3fe415781da 0x9740a741cb81da) (w 0xfcc405878304c2 0x53a113c0ed0ffa 0x1ff41f9880b0806 0x9f44e8414f81da)) (q (w 0x173c4d48bdb0a2e 0x9040588c5f06ba 0x272c42b82df105e 0xd8c2cd86030b32) (w 0x31c02e80e50b26 0x87c2988aba846f 0xd3c1dc8383035e 0xe342748009046e)))) (q (q (q (w 0x5e43b3824114a2 0x55c3f6805d0e2a 0x20c20186ef018e 0xf641f9880b003e) (w 0x173a004c0ed0ffa 0x8fc13e8bdb161e 0x90405880090a36 0x16644e58715105e)) (q (w 0x1674333859b0c06 0x55c3f6805d01ca 0x20c20186ef018e 0x3b43fe83f31016) (w 0x10bc2214009803e 0x164c4288009046f 0x1bbc02e80c701ca 0x202c113814f0806))) (q (q (w 0x7c40b81cb07e6 0x55c3f680ed0ffa 0x2607687fd07f6 0x89c0bc80351065) (w 0x55c3fe83f31016 0x3b4041800916e2 0x15bc0008bc48013 0x98412e86df02f2)) (q (w 0xf601e80d48003 0x15cc5b1895d0462 0x35610882a90bea 0x41e6869b0dd9) (w 0xcfc4a540ed84c2 0x149c4b5853907da 0x152c2138242829f 0x3b42d4814f0012)))))) (q (q (q (q (q (w 0x92401e824682af 0x3341cf403d8422 0x3545b1822d0462 0x90405885f50ae6) (w 0x8ac4af40cd8422 0xb9422f84591166 0xfd40ab86e281ab 0x32245ba415781da)) (q (w 0x84415481570d96 0x7c12e80330002 0x6345c240018dda 0x2ccc27f83ed089e) (w 0x1b8c000800909ca 0x98407686ed07ea 0x3b624c87f08003 0x2eb4370832b0011))) (q (q (w 0x1b7c00f846f07ea 0x42a0abc6e307f6 0x119c27c81c5039e 0x15442a783a9137e) (w 0x10340f58513170a 0x1b82085cbad09ca 0x71637183f50656 0x42c36683410d95)) (q (w 0xea414e8133085a 0x144c5c285510a9e 0x2eb4272840d03d6 0x22340e286e10012) (w 0x1b7c2d4801f07ea 0x55c37286e307f6 0x42c1fd85c08217 0xd4391410b8dc6)))) (q (q (q (w 0x740ad4157803a 0x71620187ff0fe2 0x42c203810b07f2 0x72e18580088217) (w 0x220e7c66316e1 0xa7415481eb8256 0x8ae085801f044f 0x7420480350fe5)) (q (w 0xfe4128881f1002 0x3264131422d8002 0x1bb452f852709e6 0x7c120822d0dca) (w 0x8b62d4810b0002 0x904131846f01bd 0x8fe00f80010dda 0x8fc294852b0b95))) (q (q (w 0x51c0858a5f0b52 0x400f824104c6 0x29520a3c46f0dda 0x133c4a28a5b0476) (w 0x7c1208263028e 0x1b9423786ed0002 0xfe420186d4828f 0x51a11fc81f028e)) (q (w 0x1cc391424387f2 0x7c11680090fde 0x8b60a382430806 0x41ee825f16fd) (w 0x8b41e6823f028e 0xb943b941478486 0x24c3f7422d8ee2 0x170c4ac423f8fbe))))) (q (q (q (q (w 0xa0c01e81e70be2 0x2c42b48091123a 0x25410882a90482 0x2bb412642438152) (w 0x2e8c02785050a16 0x190c33886ad0672 0x90c0fc80cd0c4e 0xb9415482410162)) (q (w 0x1a62121c0950262 0x140c06684bf0ce2 0x92609881f703f2 0xa0c0f3852f12b1) (w 0xe4c12485690122 0x8fc04a80a90486 0xb9412f80330422 0x2c43ef8113100a))) (q (q (w 0xf7435281470482 0xaa400083f90806 0x55a048c10b003e 0x11cc00f809100e6) (w 0xfe420183dd028e 0x7448240918002 0x55e1fc840307ba 0x4c411587370469)) (q (w 0x51c00f81570422 0x100c1ee80010d4a 0x55e048800907f2 0x28c64e827f03e1) (w 0x2e8c33885f50ae6 0x2c41158bad08d6 0x4c400f82110482 0x8fc04a80a9028e)))) (q (q (q (w 0x1a9440280910012 0x44c000840307ba 0xfe40ab87df028e 0xc8c25340918626) (w 0x28e04886ed0d36 0x129c29c806706f9 0x244376822b0d4e 0x333435f40678216)) (q (w 0x16a4421847708d6 0x51c36f82e50216 0x24437680330dba 0x2ccc2278b848153) (w 0x28c03380091752 0x244376869b0216 0x8ac05485ff159a 0x13a43c48a5080cf))) (q (q (w 0xcc03384bf0d7e 0x244376810b0b52 0x24400f82410972 0xd45e240678002) (w 0x40a3847300ce 0xffc000c0910dda 0x19c23a800080cf 0x10241fb869a8123)) (q (w 0x403380910147 0x19e01387808003 0x1052048c00f0bb9 0x1cc39340a98552) (w 0x139c2a080f28217 0x55e23487fe828f 0x732054c0c70151 0x9c3bc409b8136))))))) (q (q (q (q (q (q (w 0xdcc40041cd901a 0x52417e8b7083cf 0xd241ca889c8293 0x90405886f90e26) (w 0x7f417d41f19136 0x180c15885490592 0x2c42c9859b10ee 0x7c2115c2a90482)) (q (w 0xaa41158a870172 0x1c5c391872d03e3 0x8fe05f80e48457 0x90e019825d0935) (w 0x38a0e7c46f039d 0x1c9a071c7ff01da 0x13fc0aa800913be 0x5ec4dc8bd300d2))) (q (q (w 0x1ddc02e809b0e0e 0x1fc4408803304ba 0x90c40683f70fc2 0x56c000801f07ea) (w 0x1dd204dc0e300d3 0x743ef81ef04ba 0x1014019800102b6 0x38c052880081c7)) (q (w 0x26e03482430136 0xa7415484530011 0x1840ad40e3803e 0x1fbc3a5803301c6) (w 0x10143ee805d003e 0x1dca030c0010fe2 0x1a404d806104ba 0x13c426340618066)))) (q (q (q (w 0x56c12e84a080d3 0xfcc3ff83ff0066 0x1e02030c06107f6 0x40638593150e) (w 0xe04004409b803e 0x26c42888770256 0xf7c205801f0166 0x18422a800101b2)) (q (w 0x26e22480330652 0xf1410f827904f5 0x13a40a3828d035e 0x11bc1c18a5f071a) (w 0x9041f9874f08d2 0x1840198001003e 0x7dc132822a81db 0xdc41b6835d0a06))) (q (q (w 0x1d4c00f80f30026 0x102c10f891509b2 0x406c809b01da 0xe0c0d7832908aa) (w 0x18452f84e90066 0x9e404340f388de 0xc7c1f583ef05b2 0x87c48a814901e6)) (q (w 0x11bc00f8241035e 0x102c3a980330706 0x406c809b01da 0x297c274832908aa) (w 0xc045b8408780c2 0x21c0068121024e 0x19c194809b01da 0x26c00080610066))))) (q (q (q (q (w 0x21e287890c80cf 0x9c30c89f3094d 0x16b414b817b1372 0xcc06c80ed00ce) (w 0x26c194806108aa 0x112403081eb0002 0xc2421683a480cf 0x164c0aa82451712)) (q (w 0x1740638a8713c2 0x17cc4a983e28137 0xf3407086b1015a 0x1fa4205859300a6) (w 0xf7c0638b890d3e 0xca406c82410162 0x2fc0fb89cc81db 0x186438b8155137e))) (q (q (w 0xfb4227845115ca 0x115401980ed02ae 0x1124033829d01f2 0x14fc209801f0002) (w 0x184599842d09ca 0x3b404d802681db 0xcc29f841309ca 0x4033829d00c2)) (q (w 0x4c048409b803e 0x7c12080768123 0x22033c0670136 0x1a7c5c484e5086e) (w 0x1de0308001003e 0x2a1c2c9805d044e 0x7c00080c700c2 0xe2407180768137)))) (q (q (q (w 0x2c42478857000a 0x16dc00f80010482 0x3940458388800b 0x2704002859310ca) (w 0x406382410162 0x19c37b877d003e 0x10bc20e8a9e800b 0x76c185887080ef)) (q (w 0x394045804d0f3e 0x17d42ce885110ca 0x2a4333865b0012 0x1dc00284250f82) (w 0x31c04d86f702a2 0x7c12080b1091e 0x16030800100ce 0x1423484d51011))) (q (q (w 0xcc00080d90816 0x16194806108aa 0x1fec4bf82e103e1 0x26e02e870f1056) (w 0x7c04d84130011 0x297c26c800100ce 0x9c1f985ad00c2 0xcc000800507be)) (q (w 0x16b43c0409b80c2 0x117453481ca8153 0x14c523865d1382 0x2b5c4528397072a) (w 0x8b43e987d712fe 0x90405880a9039a 0xca422a8033003e 0x108c3be83df0002)))))) (q (q (q (q (q (w 0x1dcc03080670dee 0x112400283f30136 0x19e1ff87ea800b 0x140421681f701f5) (w 0x400f84e51666 0x9f4253409b80c2 0x2460a83d10612 0x5d436083af0136)) (q (w 0x1fbc06387fb01c6 0x7c3b987dd07ee 0x14224800100c2 0x1fac26a80348137) (w 0x26c1ff83f30fbe 0x26e002844900c2 0x4234802714b9 0x9e00280610066))) (q (q (w 0xe0c06f84e91951 0x9c2378a5f0d02 0x184019801d04ba 0xfdc3f540278136) (w 0x9c06fc3dd00c3 0x1604d8005079a 0x9e1ff83f30fbd 0x26e40283f70fcd)) (q (w 0x9c3ee83f70fdd 0x38e45e845c804f 0x2a02033c06701bd 0x13fc1f6844f031a) (w 0x28a206fc4e507ee 0x225c5c58133067a 0x98c06f83ab0a4e 0x7c120812b1666)))) (q (q (q (w 0x1400080d9044a 0x37e004848f0222 0x3fc1d584050ffd 0x406c8005044a) (w 0x3b41fa857881db 0x128c01340df81be 0x406c822501fe 0x3ce1fb801f000a)) (q (w 0x296c0c5833b1435 0x89403f84c30b66 0x2d24392407f800a 0x4ae2ef88570243) (w 0x364079807f0755 0x1fe00282250002 0x291c56781fb0b99 0x9fc07380b90186))) (q (q (w 0x14440dd80e11286 0x17f442789c717c2 0x17cc42b88d70b36 0x84412080b10bda) (w 0x3fc40080a1003e 0x406c8005044a 0x22ac3a481dc828f 0x180c21d88a50b2e)) (q (w 0x250c32285ff0c02 0x2f2c2b281d303be 0x2d8c4868a650186 0x123c5f085110552) (w 0x28410882410162 0x89407f8801003e 0x52600080d9000a 0xa0c54d817f0b09))))) (q (q (q (q (w 0xb1c13f894301ce 0x30c10882a9121a 0x21dc00f80a1091e 0x17fc2f3859b0bbe) (w 0x1fc0a3814911ae 0x9c06f80f301da 0x1411280ff0136 0x51c5b1800101b2)) (q (w 0x9c06f80f300fe 0x89407f801f0136 0x1fe00080d9000a 0x48204dc2850535) (w 0x406c822501fe 0x98a06fc01f000a 0x7c120854b04ae 0x14112800101b2))) (q (q (w 0xb1c382827d01db 0x3fc3a782a90136 0x36400f8005044a 0x37c42b85fd0002) (w 0x1c1450481e281bf 0x1411280ff003e 0x112079c00101b2 0x7b457282630716)) (q (w 0x325c2798a0703d2 0x904079838f12d6 0x1d3c03f8329003e 0x364002822501fe) (w 0x37c00485270002 0x25ac2678360808b 0x213a06fc74f10ea 0x3ce29c827d0256)))) (q (q (q (w 0x1fbc00f83170a52 0xca420580df0012 0x89407f804500fe 0x48600080d9000a) (w 0x3fc3f780f3003d 0x406c8005044a 0x12940b6826281e7 0x3cc29581af09ea)) (q (w 0x1d3c00f82410242 0x37c004846f0042 0x11403f83290816 0x364002822501fe) (w 0x1a9c1be40f38002 0xb7c13e88f90552 0x296c29e85350316 0x3cc26781cf1816))) (q (q (w 0x7c01080df0012 0x3fc3f780a108de 0x3642058005044a 0x11403f83290002) (w 0xfec26a87fe81bf 0x89407f804501be 0x11600080d9000a 0x37e33981430b59)) (q (w 0x3b2079c47f003d 0xaa404d8703088e 0xfd43f88001003e 0x11400283f30e96) (w 0x27cc1ad80388137 0x129c29484cb0992 0x25a413e85390a7a 0x28410880d90552)))))))) (q (q (q (q (q (q (w 0x26c02283f307ea 0x89400f824104c6 0xe600080d9000a 0x14c2b585e10a21) (w 0xeec3b285ec8137 0x16dc523898d03b6 0x2382076c2410162 0x137c44e40ff8bb6)) (q (w 0x2ce44e085cd072a 0x4ae09c80fe8243 0x3b45b1804d01b9 0x84412080b1148e) (w 0x3ca06ec02b0142 0x14000804507ea 0x1c5c0a786f081db 0x38432080bf15e6))) (q (q (w 0x23fc42785950bce 0x242478111008a 0xac07680a10072 0xb94000801f000a) (w 0x2429388cb00fe 0x2fc560407f8072 0x14e413e8729109e 0x1403f80a10a4e)) (q (w 0x2406f8001003e 0x113c375407f8072 0x1a403f887512d6 0xfcc01c80090222) (w 0x26a01cc48f008a 0xb8c4e04045813a 0x1fe13f896880d3 0x118a06fca8f0989)))) (q (q (q (w 0x3b607383d7065e 0x1fec0008325003d 0x3ce1f980050072 0x3ce07980391011) (w 0x7a088c5570e4d 0x40ad80f305ea 0x5bc00441438072 0xe4002815b0286)) (q (w 0x7c00080f3018e 0x1605287dc8003 0x1f9c3ee80030fbd 0xe20283f507f6) (w 0x1e02004c5230b99 0xa5413e84bf0a7a 0xc6200fc84311fe 0x18844874039886a))) (q (q (w 0x50e452853281e7 0x88a07bc0cf01ed 0xa3c0194147844a 0x5160a280328293) (w 0xca0a5c2250295 0xa5c019414f8476 0x5b6499803282af 0x2dfa0bac17b0065)) (q (w 0x26e4019417b844a 0x2ce05980328317 0x2fb20c6c22516f9 0x89464041bb844a) (w 0x73610e80328397 0x2020e7c2251911 0x89439f4081844a 0x5a6112816883b7))))) (q (q (q (q (w 0xca0eec2250d6d 0x43fa40338232 0x77e65a8a328233 0x7a608c801d1005) (w 0x18044288597077d 0x21ac61141eb8bfa 0x173c4e081eb058e 0x7ae212841d086e)) (q (w 0x30bc4c687610761 0x21541518c230b9a 0x214163886b0f9a 0x21621b81eb04ce) (w 0x6ca045c08b0761 0x113c2a741b38372 0x10e45cc41b98a5a 0x19b41bc41eb819e))) (q (q (w 0x27020f6c5e50322 0x7be04e898d1786 0x47646b88a50239 0xacc2848b6d0929) (w 0x19b464341f18552 0x281c0e184fa83ef 0x11b40f682708387 0x149c47285ad1002)) (q (w 0x1dd400088031016 0x7b612d87a704c2 0x2f843a680230781 0xecc02f40238422) (w 0x8c40084030812 0x235c42185c30cf2 0x7b44ae85ed0be2 0x200c12d87a702ba)))) (q (q (q (w 0x1dd420387ff0002 0x59a011c80904c2 0x59e16387cd10d6 0x1e9a011c0230625) (w 0x2420f6cb1b1412 0x8c2048c3c7078a 0x8ba0bec17d03c2 0xffc01a41ef83de)) (q (w 0x1dd43c085ad006b 0x28401e41fb87e6 0x2a440e98494807b 0x87e5a58a04843b) (w 0x3d42768c97035d 0xf2422781b90832 0x113c2bf861881eb 0x225c14884910d7a))) (q (q (w 0x88e39a878109fe 0x3320a6c7190299 0x96c3b582110cd6 0x197c05080950da6) (w 0x19c42fa83df0efa 0x11b423d866f0c82 0x2a43bc80010ef6 0x1daa04ac1fb0ee6)) (q (w 0x1b4c04f871905aa 0x186c53080950626 0x167447986411156 0x11ec33886690cde) (w 0x1dcc116876d0efa 0x2a43bc846d03f6 0x43bd83f70ee2 0xd2204ac2230f06)))))) (q (q (q (w 0x167445586f90e32 0xa52066c6710cde 0xfc44d80cd11e2 0x27c36983750ed6) (w 0x55c189818b0c32 0x1dcc3b6877d02ea 0x2a43bc878103f6 0x43bd83f70ee2)) (q (w 0x2a5a066c2230f06 0x19d40cc8a690e32 0x1dcc3b6801f0cba 0x2a43bc846d03f6) (w 0x15b42d187c482eb 0x1a0c59b813706a2 0x84413b867f0d0a 0xe5c4e280d4826f))) (q (q (w 0x1dac01f81370842 0x1df40ba86d304b6 0x1de40fd87730eda 0x1e0c000877b0152) (w 0x2840a683d481ab 0x190445583f90da6 0xa54334866f11e6 0x33409c813501aa)) (w 0x8b43b6877d012a 0x1de423681fb0ee6 0x1dec1fb87710152 0x4ac2230002))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,15100878920),(2,116561655029832),(3,1805979735667294212),(4,14610393331157719957548),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,153933305790469),(14,16979255381),(15,8458180783709512934784064528121881),(16,139103590695085),(17,14362550358),(19,5772050504),(20,2064609),(21,3726625148993387438105),(23,28412966742127634680979463),(24,7711175923657333063702),(25,16911859736),(26,1139536064345866327),(27,572010483016966175),(28,1585320400987480137),(30,767548819398283230912360726549),(31,1144014372185038888),(33,591804859687790478531419766951),(34,3726571094802541256709),(35,30528513261094473681895444),(47,1139536614034833596),(48,16913195080),(49,2150158270771006118234128973406212),(50,247718872306884616),(51,2064456),(52,980480551374888635134881865794),(53,11437945143302870679577),(57,69824827285535),(58,3468379737511575330847),(59,436899197472710678),(60,9408979002109734609058),(61,3468235600881009205267),(62,12544200348019135275027),(63,279255616047169556),(64,619038331810757203084573065269),(65,139649050722388),(66,21103644608692004916113428338297774105),(67,1396185709043703846),(69,423386195674996755),(71,31133566376633007601950745),(72,117112150016204),(73,3726625148993387438100),(74,12102032478642864136232),(75,4685936918815998140441),(77,30528070408622417975083013),(79,1499188),(81,139102449639448),(82,712789),(84,15369306152),(85,3800421132487614603289),(86,207993875794555023565875363844),(87,3468379728164115685401),(88,1491011),(89,139102516387892),(102,7932856642750678204456),(105,3726625135248686653445),(110,65965515409416410482433397676956655620),(111,314466089897960452498001223702),(113,4685968444013859799102),(116,7181353014),(118,7140250064340488503568605601013780),(119,1603340297994674249),(121,38387195225429859092643900),(122,9408979008708549034141),(123,31133049917338539434254367),(125,3468379733113528778777),(126,812186592452325402544458235908),(127,30528513198035832360173588),(131,3800452665380647936007),(132,3984960646211910934569),(133,1008876141962518583),(134,32644797613767974040477737),(136,67703388065127542638944281),(137,5772050456),(138,6896712543703828633564471602913300),(139,139103590588585),(140,14227914836),(141,139653413183653),(142,15384998935372755279892),(143,3136225748696426758169),(144,539028372847375217223801330048162989555756),(147,15369609379),(149,30528513198035832360042501),(153,114362028630178),(155,172881555277469771872587796247197723828268),(157,9408979001009820156061),(158,28412966764657727714304022),(159,732948758531360015135107252228),(160,1900524953319499691610939065681275752275786290126536212498),(161,15385021453372368724041),(162,125905424130100),(163,837769598262722613),(164,139100906020916),(165,774711505958502453),(167,12684927028),(168,436896997912944662),(169,124825649622825273462874167),(171,139100905775156),(173,2064480),(176,1052364497245899770231578312751),(178,10846928735012546469894),(179,53171695959886790715772456505453125661),(180,7933000772233076318233),(182,1139514621251829812),(183,4685909891718528278550),(184,1139540462392606868),(185,3800358072196891090951),(187,841831266642862133021270769670),(189,139103590219829),(190,419245490406791950403391823703690264518660),(192,1067478469435760772),(196,3948067158065498464297),(198,887303695867617333),(199,6715186853313293762613),(200,93393320049403090404974596),(202,6198808653876867432469),(204,13209454080476299665487),(205,9408979002109533274286),(206,32038784983802034472189980),(208,31133049903827740552192025),(209,4685864846374794895368),(212,9371513489730436505625),(214,38387195256937462955900969),(215,102266259734690),(217,1603336999258169389),(220,140203706245335),(221,103915594154037),(224,31133566403653505653219348),(225,9408979019155319005346),(226,123159664861280),(227,122406174444903459155132420),(228,1062182780246930390111800762393),(229,8264825944947502260245),(230,1148557008100024372),(231,702645110458195989),(234,1052357243690982082456530075695),(237,8449626707038175264821),(238,1134990674685763605),(239,139103590449340),(240,2150190453584401461496005454520324),(241,247727118509875222),(242,7379548879638892183605),(243,68916667879307815548166169),(244,1139537163924963430),(245,255046177048793809618980880415),(246,117659958190103),(247,263425806174914808112259227325391812529505440630980614),(248,572017632728244262),(249,76170738733865353620037657),(251,1914086473259843620),(253,14295564328),(256,32038674262801896899411984),(260,102266460979345),(262,15237474527328594370598),(267,29319919527911915526496276),(268,10330568534579856269337),(269,83568722632727),(270,115465624213971494951591983),(271,314466089565865014876189204505),(273,1148536113755037736),(276,954816453692547156),(278,7822320299544079278120),(282,279256165802983460),(283,1540284404982276118),(284,2951807853050911162376),(286,12101501009351378804744),(287,1261038134314082312),(293,572024229395660831),(297,108202661339699891323461673),(307,1445725305884565583),(308,15385724023708385091604),(310,8486074287140672864309),(311,7895909108658213396501),(314,31133049917346786107006998),(324,11363433064927097757716),(325,279256165937201174),(329,3800466178930859647044),(330,13134568225872584286281),(342,267425577478387965482737369108),(344,1720444884026351671),(346,963886881913102420),(347,10368209635659387052052),(348,1148539963052490914),(349,38387453520386983515840553),(350,255046176679795866753950859272),(351,16980590821),(352,31133418946813199999639560),(358,80273342496835),(360,1540300898059345987),(361,2213847999418284015624),(362,46525130010744942251767835077227503641),(363,887298196832829572),(365,950348591616016516),(366,124804368744580),(371,3579091736498683846664),(373,4685896367176086364180),(375,906280312266797301755026128942),(376,11953940561512800755716),(377,571990141716307988),(379,70617793114729892649027562768291143746),(383,29319919473868719998050326),(384,954875284611965060),(385,1026932878649892996),(386,1026937276696404100),(387,1026937276964839556),(392,7140101458947501073167453675315225),(393,1253428),(395,9335034403677772824780),(396,1585320401457242185),(397,1265581320588156950),(398,1139500321626857493),(402,1134953839032967193),(403,1612345296145489967),(408,12101528027100852330564),(409,139646433132616),(411,10330505474288394600455),(417,3136225745947647672349),(418,38387195256953955764576297),(419,436900847075950640),(420,15053020595190753755202),(422,923326993851793540),(424,1842030525804879918),(425,932334193106534532),(426,140202431127715),(427,33249260523574189116170278),(428,986377388634980484),(429,119860593524899),(436,3579082725447514112020),(439,125909249695949),(443,3456759802610970293228846808983953707041480708),(444,13134536697924534214661),(445,8412679160296561352741),(447,2693463348084249698329),(448,115465033918153988346667033),(450,14906410433264178602025),(452,14647043593583743614985),(455,1139548156356477085),(456,1589821251701121029),(460,1139528367697477686),(461,1135023660840230941),(464,184667377609375761),(465,14906410421715883859997),(475,13960061039),(481,14757800630218742456338),(485,2951807853050911178760),(494,16913187028),(498,99135717629532080812924953),(499,144296838723706290205792430200727596605444),(519,421967749342211455522458759613479662010372),(523,1139527267447652406),(532,572008833749540902),(537,1585320401255964703),(542,1585320400450560031),(548,1384500),(549,9371981930071911170222),(550,1387155418434150425),(555,1176501089039917271056484411686916),(562,31133049917337438513209366),(568,15436906723),(575,8264573737319042293785),(576,1544782504635187231),(581,139103590449315),(584,9408978992213727133853),(585,14130701413051953504329),(587,2693503884329522348057),(590,983009019209995691254937231378),(591,100064081469494),(592,1139527817136242775),(597,29319845718411576177057817),(598,119688342114800850189107244),(599,5608382208890720657432),(603,15237582618667453587487),(604,100066833662005),(606,3210012724991399206937),(608,1648386740299874350),(616,3468379729263627280404),(617,8032705751221024315005589015511069),(619,5132014195067140420346216924758069),(625,103367843513964111937658905),(635,1144045712428351662),(638,8412152194057900466201),(639,140204712845519),(648,11363649242107861958661),(650,4685864846376405737503),(658,507587455961990950708201242668),(669,38387195238940657974698025),(673,12987079838376689000521),(674,8032705751221024314995693410861085),(677,139099899183261),(683,3210003715043230998553),(684,139646433230932),(685,14499438108649850052614),(687,3579082729298824781846),(689,1823994134176776196),(690,1842008532686258180),(691,10331311698337360715798),(695,16911761432),(696,117661233758292),(697,3547445),(698,8486511133003174191143),(701,628933991856331618599284678697),(703,17114833101),(704,4021732515179024228398),(705,3481873),(707,14352044320389790793794),(708,3726481016211514793992),(709,1612345298024325127),(710,2629943),(711,3252503),(715,3449113),(717,3514649),(718,3547417),(719,38387195256940211869229097),(722,3416349),(723,3514653),(724,1335320),(725,109957605916744),(726,16980418728),(733,2693494877130267500564),(736,1139534415011184664),(737,3481897),(739,3547433),(742,1783483730447679532),(743,14942340130748496445506),(744,1819512527466643500),(745,1842030525603495980),(746,32039670540121858879045636),(747,10939785279),(748,12130544221903226470881691335905116169),(753,490934144717955118),(756,391842307055493139),(762,3547447),(765,80273342496875),(770,3547457),(771,3468379737509561810964),(775,3318085),(779,3318109),(781,108210962383546307593183300),(784,124826276812127629019258942),(786,140204712960188),(788,1026900988382969956),(789,900800198816596040),(790,30528070408622419048865812),(791,954843394345042004),(792,138548264091780),(793,1143994578694602878),(795,15385071001762416369684),(796,963850593599782998),(798,113812943798447),(800,3514709),(802,572017632124321840),(804,1612349146651205670),(806,116561722212436),(808,12101519029247312207942),(809,423386197285609491),(810,819735405523927094),(811,382836208453279769),(812,1035908187637710950),(818,684627416702812184),(821,1396172513025081391),(822,3481957),(827,3449191),(837,1008886589873487968),(840,1139534965237276850),(841,1860053722890649650),(842,657604719426961424),(845,1139528367697231896),(846,1860039978256883743),(848,123707272626230),(849,3137893),(857,262471399174598938578800623644),(858,628928550730809070446285496345),(868,628943060570866151695617171481),(871,954875284611965093),(872,139652271947848),(874,1139536064413335652),(876,548888),(877,140201692618897),(889,139103322087600),(892,123622995615123215393153049),(895,9371972920119111884869),(908,1585320400853246025),(911,80273342496798),(921,186922681524277),(923,17114832957),(930,14906410421716353761321),(932,123314344747336099095494722),(934,13134545706772720951337),(938,12618036868861837647879),(943,1819512527667970077),(951,109963377180735),(990,270245118056202276),(992,1585320400316342301),(996,10920936384940078211079),(998,175930383654953),(1000,108211478923908318638039113),(1005,3394583752915957235732),(1012,423386198627786759),(1027,11363649245956354228265),(1042,1603411766384828452),(1046,1441321209106374676),(1051,12618036868861838114889),(1053,2892057),(1057,3416421),(1058,262471399174598936929398964252),(1059,3468379737509561810952),(1061,12618009843414641926169),(1063,11363577188362450542617),(1064,3383639),(1065,2810185),(1067,3383607),(1068,2547993),(1069,2287643992258225815572),(1070,3136225745947647483926),(1071,1002816059322052934992117514246),(1076,1261037035473543173),(1078,3456759802610970293228846808983953707041439748),(1081,11437373172956055117855),(1082,17114833132),(1083,3383679),(1084,1010191112170163810792387452994),(1085,14647106643980540108804),(1086,1387154318519672857),(1089,130306355789908),(1090,1612349146651205702),(1092,5637734424),(1093,15089733919008555704326),(1097,17114833125),(1099,17114833084),(1101,572010485097603134),(1102,4685968444013859700798),(1106,3416405),(1108,139103590695108),(1109,3514721),(1117,10920927384338228887560),(1120,11363577185613537116185),(1121,16980418748),(1124,262470492037476332793191841836),(1125,16980590653),(1126,1396149973305188390),(1127,3394583752915957219336),(1131,3416373),(1132,16980222140),(1133,2213848007114865426452),(1136,25692699239112873404039188),(1141,3579082728199984545812),(1145,3383655),(1147,1720444883154198590),(1154,116553870114840),(1156,3624304664),(1157,116553870131224),(1160,571990141716283430),(1166,572010484359102495),(1167,1531274456545656883),(1168,3579091732649990455304),(1170,3579091732649990471688),(1172,12618144960200965808201),(1174,139102180974737),(1179,1387141674270367780),(1184,6715317457704702353462),(1185,175930383720496),(1188,262470492295739760873408970758),(1189,1139514621251829917),(1191,4686022487209388245054),(1192,3579091736498750930966),(1193,3514711),(1198,1396185707164639270),(1202,436900847075967036),(1204,279256165802983444),(1205,140204712902818),(1212,900767759061950487),(1218,3514697),(1222,1787965337157812228),(1223,228700096462856),(1225,262463237744567271133242507268),(1226,1531274456545517588),(1229,139103590695076),(1238,89464237222577360865640473),(1241,196264503443464),(1245,2150190453584585897409895756611588),(1253,3481929),(1254,279253416688271382),(1255,4685896367176019271718),(1258,3579082725447514095624),(1261,118207701319704),(1262,1585320401457192977),(1264,2287643984011888607240),(1267,1771072098453726330888),(1268,1751936540138848260),(1276,12581165902558564524052),(1280,2629913),(1282,175930383761463),(1283,140204713033918),(1285,16980336828),(1288,1396163716931960863),(1289,15237506057473788264470),(1297,314470321470415540720478142508),(1298,1333121018059104264),(1312,1148539963522252962),(1314,140204712902846),(1315,14647012062339038109700),(1318,1585336894333083677),(1330,1396149973036507155),(1332,1585336894333083733),(1333,38386973864503724162400276),(1344,981897982156275784),(1346,12544240884268099248148),(1347,1261048030589820950),(1349,14130629332913430413334),(1350,1603340847884836900),(1355,4021795574921199894572),(1356,210015244607582),(1361,25390246441303524251942918),(1364,1950115267191652399),(1369,12618036865012607426579),(1370,30528992813381748808515604),(1374,1603340847884836932),(1384,14094897809210108289103),(1386,108312969494662),(1389,1333088032240345093),(1395,14094897809208564785231),(1401,12544222866020157857817),(1404,13959553073),(1406,194065480204296),(1409,1819512527466668073),(1413,981902380337037398),(1414,572024229194088508),(1416,1441203012210237461),(1418,16980590797),(1419,279256163923689480),(1420,279256163923705876),(1421,100061396803607),(1423,139103590383803),(1424,15827729787694709129230),(1429,1387155418031472669),(1435,122408425186410819356295234),(1436,119688342092277903713206338),(1442,38386973864503722148880409),(1447,1148557008368713906),(1448,1720444884832075831),(1450,270246217567690774),(1461,1261048029516054545),(1467,11437553330685045284889),(1486,31133418915280303409061913),(1487,1585336894333091871),(1488,139652338819167),(1489,13134536697925339783204),(1491,1261030437329993745),(1505,193520556818509),(1506,14294892568),(1519,1612349146650796070),(1520,11363649242107862130708),(1523,954848886466486293),(1527,119687567288493311217205314),(1528,1648378493358686257),(1534,2150175606465360032561456377667590),(1542,462799306878925532512718438117670727499780),(1545,12101424440460393652249),(1553,1819524075560099884),(1554,7139722650202174111517055874777132),(1557,8296352310013454361379438493581316),(1559,1261055727171215367),(1561,1819512527802261548),(1565,684593876161511445),(1572,1387137825308483604),(1585,16980418724),(1586,9408974510595741392935),(1591,1035947774888738918),(1595,6715299436706505596949),(1599,1819512527668027438),(1603,1603338098971279396),(1605,8412399899736201928725),(1614,1387164214124494893),(1617,9371648620262064889941),(1624,15385048483766427336781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac01f8719026d 0x33400f86d304b6 0x198414a8c87037a 0x25430f89cb1086) (w 0x88c3c180010ef6 0x1dc43b9876d0efa 0x1de40fd83f7045a 0xfd43bb401f8152)) (q (w 0x2943b9401f803e 0x7c3ba803f83f6 0xfc1fa8774803f 0x6540538312812b) (w 0x7c37b81fb0ee6 0x2a5c2198716814f 0x197414a8ba3037a 0x18fc45283970cda))) (q (q (w 0xa4c0538a8511d6 0x8b404a87770846 0x7ec3b9876d0ee2 0x1dec236801f0dee) (w 0xfdc05487790002 0x1f7200fc03f0eea 0x4637403f8156 0x2f9c0e786de812b)) (q (w 0x1f9c077881a814f 0x33632b87248153 0x14542ab87370ff9 0x35600e830f0e46) (w 0x1a6c06a80cd0fdd 0xfec00081e904c2 0x2ac0f440d58892 0xfec34d81e70002)))) (q (q (q (w 0x3be20380d5003e 0x2a1417281f70c7d 0x21a42b18384826f 0x2e406189e88273) (w 0x5d61cd870e829b 0x202a0c5c9410f49 0x14da0cac7fd003a 0x6f626184870a26)) (q (w 0x79e0bc82410971 0x16b407784050fbd 0x35400141f782f2 0x263a06ac1f7003e) (w 0x16b426b41f7823a 0x8c04f83fb080a 0x35606a87a704b2 0x22ea0c8c191126d))) (q (q (w 0x16742e380e707ce 0x14f425f84790ce2 0x1b843df880500ba 0x4401846d0046) (w 0x2842b841fb8262 0x88e3ef80230dc2 0x14a4102863d1615 0x23643a785390a96)) (q (w 0x88c3ef8ba70d86 0xa0c142870503f6 0x8c370827d04fe 0x9f40fd8223056e) (w 0x6320fdc28304fe 0x18940de81df0236 0xadc434418d8002 0x63440081fb013a))))) (q (q (q (q (w 0x8c0bc86e104fa 0x27402882d283f7 0x1f240e3823280a3 0x18142e38573070a) (w 0x202c25f84790ce2 0x11b402888970a7a 0x20140c6880106f6 0x1b8400088030f7e)) (q (w 0x6360fd802302f2 0x16742e387c90271 0x12fc0b841c78c0a 0x19c43a68a8d05be) (w 0x1e9c248880b038e 0x5ec400837b0322 0x284046826f0fde 0x1efc4028089013a))) (q (q (w 0x1b8400088030e9e 0x6340fd802302f2 0x288c32482f08113 0x5fc307842111c2) (w 0x1f41dd82a303fa 0xb2c1c28a69042a 0x12c0288139058e 0x177c47982d300ba)) (q (w 0x235c2ff88ab0c82 0x8cc2f3859b01c2 0x95416f80428097 0x6bc382822115e6) (w 0x1b6c50384b91296 0x4cc496804b1016 0x9c07083af016a 0x166c32086c30fbe)))) (q (q (q (w 0xb4c2f3805700ba 0x1d3c3df88050466 0x3543ff80011006 0x7ec01181790dc2) (w 0xdea021c089031a 0x10e0bc80430b5a 0x13f202bc14f00bd 0x1b840bc80430b5a)) (q (w 0x10e06a87ff0046 0x1f040298a470a89 0x166c45580e701c2 0x226224801e80fb) (w 0x1e9c2ef885700d5 0x1b84021801f04b2 0x1ae137822f0046 0x17f409a80090d25))) (q (q (w 0xa2c1638235148e 0xe1c4b5880b0013 0x13bc0fa8501053a 0xb6c048816b00da) (w 0x80c04083b5078e 0x1efc40281a703a2 0x200c23684710e9e 0x1f7c40080450002)) (q (w 0x112412c87a70422 0x60426480230dc2 0x14d4021801f07fe 0x1d3c4a5806a80db) (w 0x9643d382110046 0x14e4021801f0892 0x202c154800880d7 0x13bc280838712d6)))))) (q (q (q (q (q (w 0x51c28e83b50122 0x744101806d0016 0x14d4264806b034e 0x11c43a787bf100a) (w 0x114000880308da 0x8441ff87df1002 0x7c22482590f4e 0x2601186e10086)) (q (w 0x21dc34988f70785 0xb1c05c85fd000e 0x149c40582a90516 0x11b402280090a3e) (w 0x5cc1e687bf1002 0x440183ff0fbe 0x3543ff80230dc2 0x9643d384490422))) (q (q (w 0x216a003c043003e 0x17342b18a47011a 0x152c15481d118fe 0xa0c44b87051016) (w 0x11413e828504fe 0x5cc08b8801000e 0x112410883ff0fbe 0x200c3a787bf100a)) (q (w 0x7c12c87a70002 0x1e01186e10086 0x15cc43b81610281 0x190c31d863f0bea) (w 0x3343d340098422 0x1fbc021801f04b2 0x112401186e1000e 0x87a003c043003e)))) (q (q (q (w 0x10419a400b85be 0x10e54585468083 0x1c02035c145003d 0x1fc2036c7dd0846) (w 0x7f42e940cd8452 0xd4416382cb0546 0x2c842f940d58f9a 0x33e21c8873019e)) (q (w 0xfec09384050601 0x1014182411785ae 0x18c208bc3fb022e 0x13e427b812790ea) (w 0xe9c16b8001034a 0xc1c1b8834b060a 0x50631c83f30267 0x4ca0a2c5a905ad))) (q (q (w 0x1d3404f414787fe 0x2ac30f873d1086 0xb7c000865907ca 0x5140a0862905ae) (w 0x1d1a0a3c1470c56 0x82c34a805907fe 0x48c56a80490326 0x51c00f8133028a)) (q (w 0x604093404985ae 0xb5c099876707fe 0x1a5433089dc8247 0x112c19a820b1396) (w 0xb7c3158303061e 0x19640a3801f034a 0x14fc02482d70002 0x50408b868b086e))))) (q (q (q (q (w 0x126091813307fe 0x2b5416e899b0c61 0xd431c40498092 0x45e1f980490916) (w 0x48e27e83f50d15 0x122c314862b0056 0xfdc31c85a90092 0x45c31780a50c72)) (q (w 0x2a1208bc631003e 0x291c00481210842 0x226c42e827f0172 0x16a404d85d705e6) (w 0xb9410880ff026a 0x13fc58a835a8013 0xc7400487670a4e 0x112432a868b0c5e))) (q (q (w 0xfd432c83f30d22 0xfdc315800104b2 0x49416682dd0bf6 0x18c4024848b0c52) (w 0xd6a004c1170b52 0x6942bf83550336 0x3bc001409b8356 0x26c31980970d16)) (q (w 0x412c86590caa 0x2431c801d0e96 0x12424585a9022e 0x112425040038c62) (w 0xd2004c63107fe 0xa44040403583b6 0x18cc00c8527112e 0xfec345809703c6)))) (q (q (q (w 0xd412c8655018e 0x12416e80950012 0xd341ac835305b6 0x100c33286310006) (w 0x241f986388013 0xc5c1fb8a808013 0xd4c1a683590012 0xc5a00cc6310006)) (q (w 0x18c41ac800907f2 0xd60018353069a 0x96432a86570e3d 0x18bc00c802b003e) (w 0x18a401a86650012 0x18c402482dd1152 0x1124091801e8033 0xd6418b83130cca))) (q (q (w 0xc1a9834d0c62 0x64004862f014a 0xe00a80028013 0xb9a00ac3ff0145) (w 0x76410e4019886a 0x206130801e806b 0x7a04ac207003d 0x80c00f409b84b2)) (q (w 0x28e0bc814a803f 0x2207fc1790971 0x18c402482dd1152 0x126098837e8013) (w 0x17fc2ca8c2f0271 0xf7c1ff83dc822f 0x26c03a87b28243 0x193c2ce85670112))))))) (q (q (q (q (q (q (w 0x4843f5830f1096 0x209c0ad84390182 0x10fc5a241218002 0x143c28582ac8247) (w 0x49609889f907a6 0x6ba093c4db1109 0x61204ac095003e 0x187c2df804f0082)) (q (w 0x4c00780088083 0x25e436e4009802e 0x9f409481bc801f 0x8441178231102a) (w 0x2c0c61988cc8027 0x10dc3aa401783fa 0x340088002809f 0x266c37986ce8007))) (q (q (w 0x9cc2898095090a 0x130c00188c3057e 0x460b18176801b 0x1bb2016c02d0145) (w 0x1eca04ac7fb03e6 0xd22099c8270156 0x20b41bb414186a2 0x51e2648008828b)) (q (w 0x132c15c40f581ea 0x13fc004853d089e 0x2209dc13b0922 0x714371414b889e) (w 0x15fc0dc8008829f 0xa9c395416189fe 0x36c2d8813e82d7 0x173a06dcadb029a)))) (q (q (q (w 0x4fe2198719087a 0x52a0a6c8a50e65 0x52e52284ff0afe 0x5c6150813f0ba1) (w 0x18940b084ed02d9 0x19ac0a280e082db 0x1642ec41458422 0x5e61ba800880b3)) (q (w 0x3a20bdcca30ff9 0x5fe25a84b116a2 0xd220c0c0d50e91 0x636218839701aa) (w 0xc4203fc21300fd 0x180430185971156 0x64441681708323 0x165446b82ab0142))) (q (q (w 0xc9a0b8c59d0cce 0x167433b80e7065a 0xe5435686a91192 0x288c44e86450a92) (w 0x64603f82eb0506 0xc27f80f510e9 0x23cc2c580d681eb 0x2c642fe850d042a)) (q (w 0x31fc2c782c712d2 0x64421f8b371672 0x5e446440d781d2 0x5e613e828311b2) (w 0x64630285731059 0x31dc3da849f01ad 0xf7c3d687a30dae 0x1a8c05440d78162))))) (q (q (q (q (w 0x14e4294817902fe 0x47c03f827d00be 0x152c0e883cd0142 0x282c0bc40a98006) (w 0xb1c2c6803c823f 0x47a0bcc2a9006e 0x152c0e8827d04fe 0x1ba4257811f8006)) (q (w 0xfdc1ef82a90152 0x1bba054c21107f2 0x3d406b80a90352 0x152c04d81d10162) (w 0xc00083f707f2 0x35e176812a8153 0x10ec1ca84db1139 0x1ab457381988257))) (q (q (w 0x2a20c9c6670cfa 0xbca054c4210836 0xdbc004417982f2 0x140c27d851309de) (w 0xa0c13f82008333 0x22ac16382c913ba 0x23dc35686ab0c0a 0x2fc06f419b8862)) (q (w 0x66c3598723087e 0x1ff43fb82a90256 0x2c43d280f50232 0xfcc013811303a2) (w 0x3e41ef854b0136 0x180a054c0030152 0x1bc203eca0500fa 0x37e21186cb0cae)))) (q (q (q (w 0x21d44b5844f028d 0x1ff207ac00309fe 0xa145f380f500fa 0x37c38187f70dbe) (w 0x26c04080b10316 0xfcc05483f700da 0x20605f8b5480fb 0x1fec04d83250f65)) (q (w 0x1f603e856f07e6 0xe5430b8b031239 0x2482054c8450856 0x2a605486b306ca) (w 0x2fe302859d0271 0x10c35680bd016e 0x2a4290841111ee 0xdc157827f0256))) (q (q (w 0x9b2021c43f00ba 0x106c211870b023e 0x20a441184210f96 0xfcc08c800101ea) (w 0x2322054c001104e 0x5f40ac85730326 0x4c406989e706ae 0x1a9c2a440b79446)) (q (w 0x178c1618b370c6e 0x288c05b81f91606 0x4c4025828304fe 0x180c0c981808097) (w 0x1ff205bc59b0b3a 0x34e1f987fb01ea 0x3e436f80430e45 0x10e3ee87bb0fee)))))) (q (q (q (q (q (w 0x6b42cf836b0b01 0x10c06c890b0212 0x152c0e883f701a6 0x10e00183f30ff6) (w 0x144c4cd802d0909 0x1fcc441802d857e 0x1fec2a5819f0086 0x1fea021c00307e6)) (q (w 0x10c05440d387e6 0x840d7404380fa 0xafc0dd85130a56 0xfdc1f987f300be) (w 0x1b2069c0d30006 0xfcc36f87030092 0x10c1fc80d307ee 0x130c016404380fa))) (q (q (w 0x39c05b8820805b 0x1f1c3f186e500ba 0x67c0168c8b1036 0xc1fb80f50a96) (w 0x17405b80e68093 0x4fc0b88744816f 0x1674333859b0c06 0x1cbc2ca88d7089a)) (q (w 0x19c02e80e701a7 0x1f5441581dd0dda 0x1edc02540498092 0x2ff2049c0930dba) (w 0x23cc4c280410c36 0x1d34334866f1086 0x2841e786d90dba 0x106c1a280e90126)))) (q (q (q (w 0x15ec23681310842 0x1061ef83f701ea 0x4c40e0850f008d 0x10404a8060808f) (w 0xfe41e6804908e6 0x73c05b86ca8083 0xfe4211870d0dfa 0x3d41fb817b00da)) (q (w 0x10c1e6804102ea 0x1fc2020c07d0152 0x104021c3f307ea 0xb4015880c8093) (w 0x26c23f87a880c3 0x152c0cf806100db 0x1f600183f70fc2 0xfd403e83f90dc5))) (q (q (w 0x1ea2024c0490082 0x1240ad407d8136 0x144c01040498082 0xac265880d0a6a) (w 0x861fb87e100c2 0x6dc2d080f10201 0x39c02c8389032e 0x215c2cd85a70cd6)) (q (w 0x177c2f383430172 0x195c42782a911b6 0x1f8404d87a90422 0x440787c307ee) (w 0x3d440b8021050a 0x1c1c371841f02b6 0x10402183f5039e 0x1e92020c3f90092))))) (q (q (q (q (w 0x44c08c87f3011e 0xafc26181988087 0x1d3402e89b28093 0x126294804880b3) (w 0x116a030c3971671 0x3032038c071021e 0x23e32e8391114a 0x150c0e983970281)) (q (w 0x23dc163894308c6 0x21dc301866712ba 0x164c2cd859d10ae 0xe5c23140938552) (w 0x291c3018b391156 0xaa414582c712ca 0x941af85d48153 0x23041e983d708c6))) (q (q (w 0x167446b88a50cce 0x2f8205bc0a10b2a 0x37e46b88a5132a 0x2fa078cafd173d) (w 0x2e7c0788667017a 0x4bc0758062817b 0x16941698103020a 0x39c2ca88d70512)) (q (w 0xc52040638132 0x3c6001854a81d7 0xe3a080c0030921 0xc03c41038006) (w 0x416001896a80f3 0x822084c0030571 0xc0e1410f8006 0x4e6001813a823f)))) (q (q (q (w 0x2af2001c00302d9 0x19b432e8397184a 0x18fc45288eb0526 0x4dc54282e5026a) (w 0x4fe1ca83308277 0xe7402d80710589 0xf4008407183fe 0x46154895d0256)) (q (w 0x197426e81431191 0xa0c13f812b0a0e 0x92c44d845d01c6 0xf621f8037055e) (w 0x13404741418d9a 0x1674452801101ce 0x118c333865d0bea 0xd22008c03d06d2))) (q (q (w 0xaa404986f91136 0x2994226886c809b 0x23e10885f50ae6 0xd60ac8035030d) (w 0x2a120a1ca010319 0x12a0a3c7f10396 0x37c1b3865d14d2 0x26b2023c125008e)) (q (w 0x6d42cc81e10b86 0x279c073862d05d2 0x174098805905a6 0x203401587f08097) (w 0x1e9401587aa80b3 0x209c13e805e81bf 0x441487f502f2 0x2a40298b16824b)))))))) (q (q (q (q (q (q (q (w 0x2c43fb87fd0552 0x190407640538482 0x4742f385950cba 0x14e1088053109e) (w 0x2743fb80a90ff9 0x2c410880530142 0x1be443c40538482 0x24c008889b0256)) (q (w 0x20cc41580a10552 0x17c12080b10ff6 0x24e092805304fa 0x2a6000809b0f59) (w 0x26c13e818f0f69 0xf7c1f9809300be 0x20cc01e872e81db 0xf7c07487d50ff6))) (q (q (w 0xf7c04980a901da 0x5e43d140ed87e6 0x1fac02f809b04fa 0xf7c07687ed0fba) (w 0x136c5a840ed87e6 0xcdc1e981770a0e 0x179c43b859b0c82 0x203c40880130bbe)) (q (w 0x72c03e800107ea 0x3b440b87e10fe2 0x1b7a009c3f507e6 0x1b8c03ec3f30282) (w 0x1ba437386dd0dde 0x400980ed8db2 0x50c073401387ea 0x27541ca805d042e)))) (q (q (q (w 0x284391412580ba 0x16540a687ba8283 0xdc0a080e7024a 0x50602f827d00ba) (w 0x5043fe80a103ed 0x4c02e805f04fa 0xf7c1f9809301d2 0x1fec05081248283)) (q (w 0x3a40a088330faa 0xfcc00983df0126 0x1fac0f2805e8127 0x24e1f980930fda) (w 0x56c1fa80210fe1 0x4c1f980930043 0x4e00083f501da 0x23ac06e806114d5))) (q (q (w 0x1fd417280450142 0x18615482111032 0x132049c1230e45 0x24c0508011072e) (w 0xaa41ef80610256 0x206c050813a8023 0x4ea026c8230fee 0x1eac3d280a918ee)) (q (w 0x2c4000804d0022 0x14440a240118136 0x190c30285f50ae6 0x30c21d80b7022a) (w 0xaa442d807f14d6 0x1f743d180a10422 0x443f387e50fc6 0x2c400983f30002))))) (q (q (q (q (w 0x2aa42e640118136 0x2a143ed8a470c86 0x1bfc141827f008a 0x208402982110142) (w 0x20bc3f687b50ffa 0x26c05880111052 0x4600983f30002 0x23cc0ea8135011d)) (q (w 0x18fc06b8ab50bea 0x84415486430c76 0x51c23682e50396 0x1f0c40887f10f52) (w 0x203440b87e1101e 0x4c00083f50136 0x1f2008c01107e6 0x437386e90db2))) (q (q (w 0x4437789db0dba 0x49405080428023 0x2c406f804d0552 0x10e000804107be) (w 0x28404680bd0e45 0x1f1a022c05d024a 0x5a402287bb0056 0x10400880130086)) (q (w 0x284023404387e6 0x1f9c3f287e30fba 0x4c00080430f6e 0x10e1f980410022) (w 0x1fb43fe802b1041 0x4400983f30086 0xfd402c402b8082 0x1f82021c0110026)))) (q (q (q (w 0xac1f9804307ea 0xf461d402b8082 0x1b9c37486d9026e 0xfcc4ed86dd0dbe) (w 0xac37786e50262 0x402080130022 0x1ecc19287fa8023 0x4e1f9809b01ea)) (q (w 0x304c09f839700c5 0x199c246807105be 0x4a42c189cb0c06 0xb4c2cc859b0b3a) (w 0x1c8c381805d01ce 0xae3ee87f50f76 0x3124595817d17bd 0x1f9438081c90bce))) (q (q (w 0x21a4073805d0f6e 0xac08e85950cea 0x9f408f80a709b2 0x402f84c30272) (w 0x904074847307e6 0xae1ef801301fe 0x28407387d501a5 0xac3f5805d0ff6)) (q (w 0xf7c07f824101d2 0x42015c01307e6 0x2543f5403d81ea 0xfcc009802b007a) (w 0x1fc2009c0410022 0xfcc01083f500da 0x3d437640138026 0x461fb80110026)))))) (q (q (q (q (q (w 0x42009c3f5102d 0xa1409e401187f2 0x2dac41d89dc8043 0x214443e88368057) (w 0xf62ca859311ae 0x196c0c88c230c41 0x217c1c484d30cce 0x26421b803d01ce)) (q (w 0xf623280bb018a 0x1acc1a4888b042d 0x2fc3274041872e 0x249405d80411252) (w 0x29421b87e9108e 0x6602e8019061e 0x264a021c101112d 0x2a8c3a640458546))) (q (q (w 0x199c338804f1786 0x28409881c70c9e 0x10dc0794047811a 0x16c1ce82c0809b) (w 0x293401c8348809f 0x17f432d80d50f82 0x14609780508073 0x112029c3ff0f49)) (q (w 0x1664b28347018a 0x1bc202dc0230dc1 0x1c40440618aae 0x1b613e811080c7) (w 0x1caa038c851046d 0x84407b407d8182 0x23e008806280ff 0x1c9a049c0c710b5)))) (q (q (q (w 0xe04000880f09c6 0x17cc4a985f50d5a 0x1f8204ac08f16ee 0xe043f8809507fe) (w 0x17cc2fa89530d5a 0x12f204ac08f16ee 0x20a40b580a18e6e 0x29e0478001104e)) (q (w 0x4440b8ba10c0d 0x23c06380a7061e 0x14b429280088153 0x154c27581b11056) (w 0x10d42aa80eb148a 0xa7c152842d085e 0x2c40498607053a 0x14e205bc08f018e))) (q (q (w 0x2dc0ad852700da 0x23c053830f0152 0x32740a985de80db 0x12f46198c631042) (w 0x158c3478c7f0982 0x6840b981511116 0x20cc4178083102e 0x23c063830f0422)) (q (w 0x182041c08d013a 0x186047870d18fe 0x7c21680310a01 0x184081810509da) (w 0x8440d081730ac6 0x23c0638465061e 0x1d439340318a4e 0xc3c0188105085a))))) (q (q (q (q (w 0x10e403a4031811e 0x20c018815b0e5e 0x2c4036809d011a 0x23c04a80a7061e) (w 0x19c3b780a08063 0x18604786d107fe 0x20b42168bc31191 0x180c3338a45046e)) (q (w 0xa7c15288d710a2 0x166c2ce8315053a 0x2dc04985950b26 0x23c06380b101c2) (w 0x115c03780e480cf 0x9fc03a803b03ae 0x33c07d85930506 0x334153869d0102))) (q (q (w 0x19c04e808d0e46 0x1fec3fb87f10ffa 0x844053803100c2 0xc60478095018e) (w 0x10dc00881ed0c0d 0x1ea400087ad061e 0x6cc165403b811e 0x11b410685fd0cd2)) (q (w 0x1eac02482be80c3 0x5940798c2300c2 0x156c2b185b518fe 0x7c01d809d011a) (w 0xf437d80f103a2 0x43d680b10fd2 0x23c3d484370f5e 0x7c1ff87a2803f)))) (q (q (q (w 0xe4c36d8102803f 0xac4a886fb0d72 0x4142168b1b0042 0x14c29387a3061e) (w 0x1e943d9801f0f6a 0xc43d480010f5a 0xfec006401f811e 0x56c194801101de)) (q (w 0x1f72006c01f08aa 0x7c1fd802b880a 0x26c00f86a1001a 0x7e052808e801b) (w 0x36407f400d801a 0x1c40204031801a 0x54454382ff0b26 0x49201dc7e90042))) (q (q (w 0xf604c8285010a 0x10dc1e6807d0075 0x23c00687cb1046 0xfec407403b8002) (w 0xee000803b0083 0xec024c3ff0fc9 0xa64016403b8002 0x62029c4c30a7a)) (q (w 0x214c1f24019807a 0x2a6201ec2cf05a2 0x6425884b30926 0x173a00cc437007a) (w 0x180c1f2838506be 0x3942cc859b1396 0x1104187805d0796 0x11458b403d888a))))))) (q (q (q (q (q (q (w 0x26414285bb00a2 0xfec383404580ba 0x114394800d00a6 0xf405d80c5008b) (w 0x6402e830f0346 0xf6047800d0076 0x1fa442380bb0089 0x17418781a3007a)) (q (w 0x23c006803b0032 0x24a40938068807b 0x193c33e898d07ca 0x71c0af809d0c4e) (w 0x4c415e804b0bd2 0xc3c006805d007a 0x640ad803b011e 0xf6047800d0076))) (q (q (w 0x2042022c3fb0f85 0x64022803d07f6 0xf601d808f001a 0x22c042805100b1) (w 0x11621b82850042 0xffc3f180530e01 0x9a408b4059801a 0x16409880470bd2)) (q (w 0x11421b803d0076 0x1cba01dc08f001a 0xee047803b0242 0x1f9a02cc3ff0f6d) (w 0xf402c803b07fe 0xf341ff85aa8077 0xee01d803d00b3 0x4400c81e9104d)))) (q (q (q (w 0xec006808f0002 0x308c0d8802c8033 0x29401d87f70ff6 0x7ba016c08f001a) (w 0x235c45585090a42 0x17fc3018267161a 0x1442b18385005a 0x41c32987bb0fee)) (q (w 0xec00080a50fea 0xb6047800d086e 0x6f417c811b0145 0x14fc016827d03be) (w 0x400c87fb0fba 0x23c00680a50076 0x140c10280f0805b 0x1b0454683af097e))) (q (q (w 0x11c0e383a10ce2 0x194c01686d50262 0x1eec02287030ff6 0x2943fa87f70fba) (w 0x400884370032 0x6601d808f001a 0xca401880110569 0xb604780a50076)) (q (w 0xec01ec64d0fb9 0x23c052802d0032 0x161c1de8c2a8033 0x2acc07e86090c22) (w 0xe5c1ca88511396 0x39c11c85930b32 0x17404c804b00a2 0x14c413402d861e))))) (q (q (q (q (w 0x30421c80210e16 0x3404788190e56 0x10c413403b8002 0x20a401d85890e16) (w 0x17400c80310002 0xa14016403b801a 0x1c440298832805b 0x644178821005a)) (q (w 0x116047803b001a 0xec5ce872d0059 0x1cba016c08f001a 0x11e00686f100a6) (w 0x11c40f80430e11 0xec5ce802d0062 0xb6022808f001a 0x15cc51281e1100d))) (q (q (w 0x8f417740458b8e 0x31fc02286270cfa 0x2742b285630d1e 0x12c2f4815902be) (w 0x4c423682bd0312 0x3402e8019005a 0x1c74047803b061e 0x34047803b173a)) (q (w 0x402087f4805b 0xfec393403b805a 0x41421688470182 0xc3c006805d02b6) (w 0xb42ac808f0076 0xedc08440418032 0x164c21683931426 0x30410c88470796)))) (q (q (q (w 0xc42ac80410e46 0x34016805d0032 0x294047803b061e 0x1243fa400d811e) (w 0x34199402d8002 0x10c3f540198032 0x3c21c80210e02 0x3406c83ff0e42)) (q (w 0x3e00c808f0062 0x33405780430e05 0x115404780310e46 0x3c1ee800f0032) (w 0x3402c400f8022 0x34007803d001e 0x1b5a006c08f014a 0x1eb2007c4030136))) (q (q (w 0x20a4395825b00e6 0x5ba00cc0010dce 0x16c201800f0436 0x1ed2010c011001a) (w 0x1bbc398825b00ea 0x2e8400c830f0042 0x66008800d00b6 0x1ff439180731215)) (q (w 0x44006805b0032 0x861bc89ba8033 0x95427d8221021d 0x1f440aa80b509b2) (w 0x2144479820d07d2 0xa140268039053a 0x1b6402984c30d96 0x13c357830f0dd2)))))) (q (q (q (q (q (w 0x1b9c29d86d7086e 0x34008805b0002 0x1fd429d890a8063 0x100c37340398002) (w 0xf600680010077 0x1b9429e81311049 0x12dc018827d0cd2 0x16c36686ed006e)) (q (w 0x100c01e8011001a 0x3402d80190072 0x100c37740198022 0x643fe800d0063) (w 0x1b9c20187f48033 0x1d436640378002 0x3402d8105085a 0xc3c00786ed0022))) (q (q (w 0x34008805b006e 0x1c8a007c0190806 0x3c48580cd00ea 0x3402d8037061e) (w 0xea007c4550022 0xde00087f5001a 0xe600688930dd9 0x544325842505ed)) (q (w 0xc3c1f4855f00ee 0x83433680208077 0x177c2f282a103fa 0x1b6440382350f7a) (w 0x4c4008800d00b6 0x1e444b402188da 0x841078b4f0122 0x10b4366803b0192)))) (q (q (q (w 0x15fc08286cb1196 0x14fc36c80430a4e 0x1b5c374801100b6 0x1b94000847103ce) (w 0x34376800d0072 0x6400780370806 0x242c03f87228033 0x16c00780370032)) (q (w 0x1b72007c011001a 0x3c444401987fe 0xfec0a7400f801a 0x860078011001a) (w 0x8401bc4070dbd 0x44006800f029e 0xc642e7400d803e 0x3e3e08a4d166e))) (q (q (w 0x1942002c0050fbd 0x59a008cbef07c2 0xc4a00fc00f0ebe 0x1f0400f4021801a) (w 0x199c0c98035149a 0x23cc43b85c30c06 0x164c2cc859b0b3a 0x340358c62803f)) (q (w 0xe60068088806b 0xffc3f58b9d0e5d 0x209c1f980630072 0x84376815b0002) (w 0x53c29d8908807b 0x4373801907f6 0x84031800d0072 0x224c377404187e6))))) (q (q (q (q (w 0x10601e80210082 0x1f943f080970f45 0x340a48b1e8087 0xe4c0878502808b) (w 0x2ac02782c10d72 0xc6c543404780ba 0x11c3d680c70093 0x2ac3d44047886e)) (q (w 0x10c0228047101e 0x426183ff013e 0x10401c800d07f6 0x11601e83f300c6) (w 0x1fb404f86b51051 0x41ff80391126 0xf40208045001a 0x9d201ec3f300c6))) (q (q (w 0x9419a4041861e 0x18742de8055030a 0x1160068032804b 0xac40ae8ad117e1) (w 0xb1c581801704d6 0x1a34154817f1286 0x12e53482d4808f 0x215c43b8603008d)) (q (w 0x12c59b85930b36 0x11e22e85430e32 0xca025c00d1209 0x241200ac00d002a) (w 0x247a026c00d007a 0x13e2ff8911114a 0x281416f815d0846 0x123437386ef0d96)))) (q (q (q (w 0xfe402b827d02ae 0xf402f80030986 0xe4019800d0002 0x134052805b002a) (w 0x560068909001a 0x224c03180970329 0xf408c87fb07ee 0x2941fb80628067)) (q (w 0x105c3d940338066 0xce00a803d0066 0x1fec028c05718c5 0x1c02029c00d007a) (w 0x55c24687ed0016 0x130c02b800304fa 0x18c01e87eb00be 0x5a005c00d014a))) (q (q (w 0x1d242e786f910b2 0x171c06d40558842 0x15402388cf0cce 0x125c05c80c31292) (w 0x20ac0ae812b13c2 0x226c02e80a5104e 0x11cc028800d0552 0x34005803d0002)) (q (w 0xf40288832808f 0x1943974055801a 0x11c02a800318ca 0x294031800b00ba) (w 0xe006803900a6 0xcc00180510f65 0x3400a80b1007a 0x2e05280628007))))))))) (q (q (q (q (q (q (w 0x242200ac00d013d 0x340ce4033801a 0x14600680ac808f 0x2ca029c00d09f9) (w 0x340e64055801a 0x36006805680b3 0x13405283f90045 0x1342e086e2809b)) (q (w 0x1360228003007a 0xf41fb800d18c5 0x1c9a006c003102a 0x1f8402e805780ca) (w 0x1fc4006800a80bf 0x1fea001c003007a 0xa006c03d006a 0x2ac015403587ea))) (q (q (w 0x1c00e800d0232 0x1fba006c03d07ba 0xd4006401d807e 0x1eca001c003009a) (w 0xc01e80350732 0x6fc0864003802a 0x10a44e7804703fa 0xaa415d815d09ba)) (q (w 0x32c42e7400d887e 0x11743af85070cba 0xaa444d8429129e 0x17d4043402b8846) (w 0x2cdc333865d1962 0x1d7c027400f801e 0x1374015800f0746 0xaa415d815d0256)))) (q (q (q (w 0x1b72007c42305ca 0xe41fb805307f2 0x34366402b8006 0x3e400186e90dca) (w 0xe402980010dce 0x3c365400d8006 0x1b9437486e7001a 0x14c05886d70096)) (q (w 0xe400080150042 0x36001802b07e6 0x1ea40ae83f700bd 0x1b8c000880f002a) (w 0x3601c800d07f2 0x1b82007c0150f51 0x3401187ff00a6 0xd1a006c0030072))) (q (q (w 0x10dc0fe8287010a 0x38c14084ac8043 0x7e4322402392ca 0x10741408a230b9a) (w 0x8c21b8425010a 0x1b72011c021086e 0x100400c402b8806 0x14ec01940198652)) (q (w 0x6401584030dce 0x660008039001a 0x90406380490085 0x1eca015c00d086e) (w 0x308c0114033802a 0x8400f885f093a 0x1bec02e87e90116 0x2c43d187af0f5a))))) (q (q (q (q (w 0x402a8015086e 0x641ff802b0066 0x660008039001a 0x12c00a80970f49) (w 0x341ef800b0232 0x42c00640198032 0x3600c800f0032 0x11540ad800707ea)) (q (w 0xfec0064007801a 0x1c052804a801f 0xc07783988033 0x660078018803f) (w 0x31c1548af91399 0x7a41cc815d03e2 0x400383df0052 0xeb400780190072))) (q (q (w 0x7c0024019801a 0x3400780190052 0x1600a800707be 0x153400480590d21) (w 0x5840a584ff0afe 0x13442fe8b10800f 0xa9c21c84ab0d3a 0x1ec00d80508013)) (q (w 0x2434e84d10b26 0x1d52004c0c70872 0x2421c81630902 0x164c017823e801b) (w 0x2621c80090d3a 0x1c82007c0050061 0xe402987b7001a 0x1f8444487a30006)))) (q (q (q (w 0xfec00a83ff005a 0x1fc400687228033 0x5420280270f4a 0x6408c87bb0fba) (w 0x4364400d9112 0x205c194800f00a6 0xc01c80050f6a 0x112007c00d002a)) (q (w 0x5740f5805b000e 0x1b3400084710dce 0x100c37286e30dae 0x3c00680030072) (w 0x2ac3954019802a 0xc01c80530012 0x14c00081328013 0x6e01c8003001a))) (q (q (w 0x1ea402b80010ae9 0x3402e801b003f 0x6402a801b8072 0x1bec01d87ac8043) (w 0x2421687ab0e36 0x14c58d8001020a 0xc00280b1001a 0x17400d801f0072)) (q (w 0x64010800d001e 0x91a004c0150072 0x60c287812d081e 0x158c0088017106e) (w 0x26144a9802510f6 0x19ec47985f50b8e 0xc3c06580d10cfa 0x1fdc089804104a6)))))) (q (q (q (w 0x4640ae87f30f76 0x14a007c0030072 0x3c00180390156 0xf7c029400f8232) (w 0x3c3d2890b056a 0x3419480090fe2 0x1b32004c0390006 0x94c33e85f51422)) (q (w 0x1b5c00086e702ba 0xdc5e283fd0dca 0xc01c8009001a 0xfd400e400f802a) (w 0xca41fd81190f4a 0xe4004800f001a 0xfe43774009802a 0xe400283df00a6))) (q (q (w 0x1600280130006 0xe43f080530db9 0x57402b400d8006 0x14c02e880f0f52) (w 0xfe40068001008a 0xc01c83df07ee 0x42388007002a 0x2c1fa8003000a)) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h110 h116 h120 h122 h123 h124 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1205 u56 56),(R u108 Z2264 108),Z3616⟩,⟨(R u65 Z440 65),(R u32 Z1503 32),Z2577,Z3813⟩,⟨(R Z692 u16 16),Z1760,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3949⟩,⟨Z1001,(R u37 Z1970 37),Z3388,(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1274 121),Z2340,Z3654⟩,⟨Z475,(R u32 Z1556 32),Z2639,Z3875⟩,⟨(R u85 (R u65 Z862 65) 85),Z1801,(R u57 Z3117 57),(R Z3969 u79 79)⟩,⟨(R u85 Z1062 85),(R Z2035 u56 56),Z3445,Z4052⟩⟩,⟨⟨(R u1 Z104 1),Z1341,Z2394,Z3713⟩,⟨Z519,(R (R Z1604 u79 79) u96 96),(R (R Z2777 u56 56) u62 62),Z3907⟩,⟨Z920,(R Z1867 u116 116),Z3231,Z3991⟩,⟨(R u85 Z1103 85),(R u57 Z2083 57),Z3510,Z4084⟩⟩,⟨⟨Z164,(R u124 (R u92 Z1440 92) 124),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1723,(R Z2829 u56 56),Z3930⟩,⟨Z954,(R u37 Z1907 37),Z3323,(R Z4013 u62 62)⟩,⟨(R u21 Z1143 21),Z2188,Z3564,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4131 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1224 120),(R u124 (R u108 Z2269 108) 124),Z3632⟩,⟨Z459,Z1517,(R (R Z2591 u116 116) u122 122),Z3821⟩,⟨Z714,Z1765,(R u57 Z2925 57),Z3953⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1987 101),Z3412,Z4037⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1296,(R Z2353 u62 62),Z3661⟩,⟨Z479,(R u32 Z1560 32),(R (R Z2645 u116 116) u123 123),Z3883⟩,⟨Z883,Z1818,(R u121 Z3137 121),(R Z3973 u79 79)⟩,⟨(R u85 Z1068 85),(R u120 Z2051 120),Z3460,Z4056⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),Z2411,Z3719⟩,⟨Z525,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u120 Z2793 120),Z3917⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),Z3995⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),Z3517,Z4088⟩⟩,⟨⟨Z300,(R u21 Z1455 21),(R (R Z2485 u110 110) u128 128),Z3775⟩,⟨Z621,Z1728,(R u120 Z2839 120),Z3934⟩,⟨Z962,(R u37 Z1912 37),Z3331,Z4017⟩,⟨(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3570,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1239 57),(R u37 Z2285 37),Z3641⟩,⟨Z465,Z1536,Z2613,Z3830⟩,⟨(R Z747 u16 16),Z1774,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3960⟩,⟨(R u92 Z1026 92),(R u101 Z1998 101),Z3427,Z4041⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1312 u28 28) u58 58),Z2385,Z3668⟩,⟨Z502,Z1566,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨Z898,(R (R Z1839 u44 44) u52 52),(R u121 Z3150 121),(R Z3980 u79 79)⟩,⟨Z1076,(R u120 Z2057 120),Z3488,Z4060⟩⟩,⟨⟨Z155,(R u92 Z1369 92),Z2425,Z3742⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2797,Z3921⟩,⟨Z933,(R u101 Z1892 101),(R (R Z3259 u123 123) u128 128),Z3999⟩,⟨Z1129,(R (R Z2138 u44 44) u58 58),Z3524,Z4092⟩⟩,⟨⟨(R Z378 u16 16),(R u85 Z1478 85),Z2537,Z3783⟩,⟨(R Z644 u5 5),Z1735,Z2849,(R Z3940 u79 79)⟩,⟨Z980,(R u101 Z1937 101),Z3337,Z4022⟩,⟨(R u85 Z1169 85),(R Z2222 u123 123),Z3577,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1251 57),(R Z2325 u110 110),Z3649⟩,⟨Z471,Z1546,(R (R Z2618 u52 52) u59 59),Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,(R u121 Z2942 121),(R Z3964 u79 79)⟩,⟨(R u21 Z1050 21),Z2024,Z3436,Z4045⟩⟩,⟨⟨(R u1 Z100 1),(R u92 Z1317 92),Z2389,Z3703⟩,⟨Z515,Z1592,(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨Z903,(R (R Z1844 u44 44) u52 52),(R (R (R Z3207 u110 110) u122 122) u128 128),Z3984⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3505,Z4080⟩⟩,⟨⟨Z159,(R u124 (R u92 Z1429 92) 124),(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨Z565,(R u101 (R u65 Z1698 65) 101),Z2806,Z3926⟩,⟨Z943,(R u101 Z1898 101),Z3318,Z4003⟩,⟨(R u21 Z1133 21),(R u108 Z2145 108),Z3546,Z4101⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1493 85),(R (R Z2563 u52 52) u58 58),Z3789⟩,⟨Z671,Z1754,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3944⟩,⟨Z989,(R u37 Z1960 37),Z3352,Z4026⟩,⟨(R u32 Z1187 32),(R u124 (R u108 Z2259 108) 124),Z3602,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1215 120),(R u124 (R u108 Z2265 108) 124),Z3618⟩,⟨(R u65 Z449 65),(R u32 Z1511 32),Z2586,Z3816⟩,⟨(R Z694 u16 16),Z1761,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3950⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),Z3395,Z4033⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1282,Z2342,Z3656⟩,⟨Z476,(R u32 Z1557 32),(R (R Z2641 u116 116) u123 123),Z3880⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u57 Z3118 57),(R Z3970 u79 79)⟩,⟨(R u85 Z1064 85),(R u120 Z2043 120),Z3449,Z4053⟩⟩,⟨⟨(R u65 Z117 65),Z1355,Z2395,Z3715⟩,⟨Z520,(R u32 Z1608 32),(R u120 Z2790 120),Z3908⟩,⟨Z922,(R u37 Z1873 37),(R (R Z3232 u59 59) u64 64),Z3992⟩,⟨(R u85 Z1104 85),Z2086,Z3512,Z4085⟩⟩,⟨⟨(R Z270 u5 5),(R (R u92 Z1441 92) u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨(R (R Z589 u28 28) u44 44),Z1724,(R Z2830 u56 56),Z3931⟩,⟨Z956,(R u37 Z1908 37),Z3325,(R Z4014 u62 62)⟩,⟨(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3566,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1227 120),(R u108 Z2271 108),Z3635⟩,⟨Z460,(R Z1525 u62 62),(R Z2592 u122 122),Z3823⟩,⟨(R Z721 u110 110),Z1770,(R u57 Z2926 57),Z3954⟩,⟨(R u92 Z1017 92),(R u101 Z1995 101),Z3417,Z4038⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4158 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1305,(R Z2354 u62 62),Z3663⟩,⟨Z480,(R u32 Z1561 32),(R Z2646 u123 123),Z3885⟩,⟨Z894,Z1822,(R u121 Z3138 121),(R Z3974 u79 79)⟩,⟨(R u85 Z1069 85),(R u120 Z2053 120),Z3463,Z4057⟩⟩,⟨⟨Z149,(R (R Z1365 u28 28) u59 59),Z2414,Z3721⟩,⟨Z528,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2794 120),Z3918⟩,⟨Z930,(R u101 Z1889 101),(R Z3237 u59 59),Z3996⟩,⟨(R u85 Z1109 85),Z2112,Z3519,Z4089⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1456 21),Z2488,Z3776⟩,⟨Z622,Z1729,(R u120 Z2840 120),Z3935⟩,⟨Z968,(R u37 Z1913 37),Z3333,Z4018⟩,⟨(R u85 Z1159 85),(R u108 Z2198 108),Z3572,(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3644⟩,⟨Z466,Z1543,(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R Z748 u16 16),Z1775,(R u121 Z2939 121),(R Z3961 u79 79)⟩,⟨(R Z1038 u116 116),Z2011,Z3432,Z4042⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4167 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1314 u28 28) u58 58),Z2386,Z3670⟩,⟨Z504,Z1570,(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨Z899,(R Z1840 u44 44),Z3193,Z3981⟩,⟨(R u21 Z1077 21),Z2059,Z3495,(R Z4063 u62 62)⟩⟩,⟨⟨Z156,(R u92 Z1372 92),(R Z2430 u79 79),Z3746⟩,⟨Z533,(R u37 (R u1 Z1677 1) 37),Z2798,Z3922⟩,⟨Z934,(R u101 Z1894 101),(R (R Z3260 u123 123) u128 128),Z4000⟩,⟨(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),Z3525,Z4093⟩⟩,⟨⟨Z400,(R u85 Z1482 85),Z2541,Z3784⟩,⟨Z651,Z1737,Z2850,Z3941⟩,⟨Z982,(R u101 Z1941 101),Z3339,Z4023⟩,⟨(R u85 Z1170 85),(R u124 (R u108 Z2252 108) 124),Z3578,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1256,Z2330,Z3651⟩,⟨Z472,(R Z1547 u96 96),(R (R Z2619 u52 52) u59 59),Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R u121 Z2943 121),(R Z3965 u79 79)⟩,⟨(R u21 Z1057 21),Z2026,Z3437,(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1325 92),Z2390,Z3707⟩,⟨Z516,Z1597,(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨Z904,(R u108 Z1846 108),(R (R Z3209 u110 110) u122 122),Z3985⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),Z3506,Z4081⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1430 92) 124),(R (R Z2457 u16 16) u44 44),Z3758⟩,⟨Z567,(R u101 (R u65 Z1703 65) 101),Z2823,Z3927⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3319,Z4004⟩,⟨(R u21 Z1140 21),(R u108 Z2158 108),Z3547,Z4102⟩⟩,⟨⟨(R u1 Z411 1),Z1496,(R (R Z2565 u52 52) u58 58),Z3791⟩,⟨Z677,Z1755,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3945⟩,⟨Z990,(R u37 Z1961 37),Z3372,Z4027⟩,⟨(R u32 Z1190 32),(R u124 (R u108 Z2261 108) 124),Z3613,(R Z4122 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1218 120),(R u124 (R u108 Z2266 108) 124),Z3619⟩,⟨(R u65 Z450 65),(R u32 Z1512 32),(R (R Z2588 u116 116) u122 122),Z3817⟩,⟨(R Z697 u16 16),Z1762,(R u57 Z2923 57),Z3951⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1985 101),Z3403,Z4034⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2344,Z3658⟩,⟨Z477,(R u32 Z1558 32),(R (R Z2642 u116 116) u123 123),Z3881⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,(R u57 Z3124 57),(R Z3971 u79 79)⟩,⟨(R u85 Z1065 85),(R u120 Z2045 120),Z3452,Z4054⟩⟩,⟨⟨(R u65 Z118 65),Z1358,Z2399,Z3716⟩,⟨Z521,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u120 Z2791 120),Z3913⟩,⟨Z924,(R u37 Z1879 37),(R (R Z3233 u59 59) u64 64),Z3993⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),Z3514,Z4086⟩⟩,⟨⟨(R Z271 u5 5),Z1447,(R u108 Z2466 108),Z3763⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1726,(R u120 Z2837 120),Z3932⟩,⟨Z957,(R u37 Z1910 37),Z3327,Z4015⟩,⟨Z1154,(R (R Z2193 u44 44) u59 59),Z3568,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1229 u96 96),Z2276,Z3637⟩,⟨Z462,Z1532,(R (R Z2593 u116 116) u122 122),Z3824⟩,⟨(R Z722 u110 110),Z1771,(R u57 Z2927 57),Z3955⟩,⟨(R u92 Z1020 92),(R u101 Z1996 101),Z3424,Z4039⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4159 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1310 u28 28) u58 58),Z2382,Z3665⟩,⟨Z484,(R u32 Z1562 32),Z2700,Z3886⟩,⟨Z896,Z1825,(R u121 Z3143 121),(R Z3975 u79 79)⟩,⟨(R u85 Z1073 85),(R u120 Z2054 120),Z3465,Z4058⟩⟩,⟨⟨Z150,(R (R Z1366 u28 28) u59 59),Z2416,Z3722⟩,⟨Z529,Z1659,(R u120 Z2795 120),(R Z3919 u79 79)⟩,⟨Z931,(R u101 Z1890 101),Z3257,Z3997⟩,⟨(R u85 Z1111 85),Z2117,Z3521,Z4090⟩⟩,⟨⟨Z345,(R u21 Z1458 21),(R u57 Z2490 57),Z3780⟩,⟨(R Z642 u5 5),Z1732,(R u120 Z2841 120),(R Z3938 u62 62)⟩,⟨Z969,(R u101 Z1932 101),Z3334,Z4020⟩,⟨(R u85 Z1166 85),(R u108 Z2201 108),Z3574,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4139 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3645⟩,⟨Z469,Z1544,(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R Z749 u16 16),Z1782,(R u121 Z2940 121),(R Z3962 u79 79)⟩,⟨(R u21 Z1044 21),Z2016,Z3433,Z4043⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1315 92),Z2387,Z3689⟩,⟨Z512,Z1571,(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨Z901,(R (R Z1842 u44 44) u52 52),(R (R (R Z3205 u110 110) u122 122) u128 128),Z3982⟩,⟨(R u21 Z1078 21),Z2064,Z3500,Z4064⟩⟩,⟨⟨Z157,(R Z1393 u123 123),Z2435,Z3747⟩,⟨Z534,(R u37 (R u1 Z1678 1) 37),Z2799,Z3923⟩,⟨Z936,(R u101 Z1895 101),(R (R Z3262 u123 123) u128 128),Z4001⟩,⟨(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),Z3540,(R Z4099 u62 62)⟩⟩,⟨⟨Z402,(R u85 Z1487 85),Z2551,Z3786⟩,⟨Z654,Z1750,Z2851,Z3942⟩,⟨Z983,Z1958,Z3341,Z4024⟩,⟨Z1180,(R u124 (R u108 Z2255 108) 124),Z3579,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1265 121),Z2333,Z3652⟩,⟨Z473,Z1553,(R Z2620 u59 59),Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3967 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z3439,Z4049⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1326 92),Z2391,Z3708⟩,⟨Z517,(R (R Z1600 u79 79) u96 96),(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨Z906,(R u108 Z1849 108),(R (R (R Z3210 u110 110) u122 122) u128 128),Z3986⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3508,Z4082⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1435 92) 124),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 (R u65 Z1704 65) 101),Z2824,Z3928⟩,⟨Z945,Z1905,Z3321,Z4007⟩,⟨(R u21 Z1141 21),(R (R Z2168 u110 110) u122 122),Z3559,Z4103⟩⟩,⟨⟨(R u1 Z421 1),Z1500,(R Z2566 u58 58),Z3792⟩,⟨Z678,Z1757,(R u120 (R Z2908 u116 116) 120),Z3947⟩,⟨Z992,(R u37 Z1962 37),Z3380,Z4028⟩,⟨(R u32 Z1193 32),(R u108 Z2262 108),Z3614,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1221 120),(R u124 (R u108 Z2268 108) 124),Z3620⟩,⟨Z455,(R u32 Z1514 32),(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨Z709,Z1763,(R u57 Z2924 57),Z3952⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1986 101),Z3410,Z4036⟩⟩,⟨⟨⟨Z61,(R Z4152 u62 62),Z61,Z61⟩,Z1294,Z2347,Z3660⟩,⟨Z478,(R u32 Z1559 32),(R (R Z2644 u116 116) u123 123),Z3882⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u121 Z3132 121),(R Z3972 u79 79)⟩,⟨(R u85 Z1066 85),(R u120 Z2049 120),Z3456,Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u59 59),Z2401,Z3718⟩,⟨Z522,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u120 Z2792 120),(R Z3916 u62 62)⟩,⟨Z927,(R u37 Z1880 37),(R (R Z3234 u59 59) u64 64),Z3994⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),Z3515,Z4087⟩⟩,⟨⟨Z287,(R u21 Z1449 21),(R u108 Z2468 108),Z3764⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1727,(R u120 Z2838 120),Z3933⟩,⟨Z959,(R u37 Z1911 37),Z3328,Z4016⟩,⟨(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3569,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1235,(R u37 Z2278 37),Z3639⟩,⟨Z463,Z1533,Z2594,Z3825⟩,⟨Z744,Z1773,(R u57 Z2928 57),(R Z3959 u62 62)⟩,⟨(R u92 Z1023 92),(R u101 Z1997 101),Z3425,Z4040⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1311 u28 28) u58 58),Z2383,Z3666⟩,⟨Z491,(R u32 Z1563 32),(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨Z897,Z1831,(R u121 Z3144 121),(R (R Z3979 u62 62) u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2056 120),Z3467,Z4059⟩⟩,⟨⟨Z151,(R Z1367 u59 59),Z2420,Z3724⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2796,Z3920⟩,⟨Z932,(R u101 Z1891 101),(R (R Z3258 u123 123) u128 128),Z3998⟩,⟨(R u85 Z1112 85),Z2135,Z3522,Z4091⟩⟩,⟨⟨Z359,(R u85 Z1475 85),(R u121 Z2516 121),Z3782⟩,⟨(R Z643 u5 5),Z1734,(R u120 Z2842 120),Z3939⟩,⟨Z971,(R u101 Z1934 101),Z3335,Z4021⟩,⟨(R u85 Z1168 85),(R u108 Z2205 108),Z3575,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),(R u101 Z2322 101),Z3647⟩,⟨Z470,Z1545,(R Z2617 u52 52),Z3841⟩,⟨Z818,Z1785,(R u121 Z2941 121),(R Z3963 u79 79)⟩,⟨(R u21 Z1046 21),Z2022,Z3434,Z4044⟩⟩,⟨⟨(R u1 Z99 1),(R u92 Z1316 92),Z2388,Z3696⟩,⟨Z513,Z1572,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z902,(R (R Z1843 u44 44) u52 52),(R (R Z3206 u122 122) u128 128),Z3983⟩,⟨(R u21 Z1079 21),(R u57 Z2067 57),Z3501,Z4079⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1424 92) 124),Z2437,Z3749⟩,⟨Z538,(R u101 (R u65 Z1692 65) 101),Z2804,Z3924⟩,⟨Z941,(R u101 Z1896 101),Z3317,Z4002⟩,⟨(R u21 Z1132 21),(R (R Z2143 u44 44) u58 58),Z3545,(R Z4100 u62 62)⟩⟩,⟨⟨Z404,(R u85 Z1490 85),(R (R Z2562 u52 52) u58 58),Z3787⟩,⟨(R (R Z670 u69 69) u79 79),Z1752,Z2858,Z3943⟩,⟨Z985,(R u37 Z1959 37),Z3351,Z4025⟩,⟨Z1182,(R u124 (R u108 Z2257 108) 124),Z3601,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4146 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1268 121),Z2336,Z3653⟩,⟨Z474,(R u32 Z1554 32),Z2636,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,Z3105,(R Z3968 u79 79)⟩,⟨(R u85 Z1060 85),(R Z2034 u56 56),Z3441,Z4051⟩⟩,⟨⟨(R u1 Z103 1),(R Z1339 u122 122),Z2392,Z3712⟩,⟨Z518,(R (R Z1602 u79 79) u96 96),Z2753,Z3906⟩,⟨Z908,(R u108 Z1855 108),Z3211,Z3989⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3509,Z4083⟩⟩,⟨⟨Z162,(R u124 (R u92 Z1436 92) 124),(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R (R Z587 u16 16) u44 44),Z1712,Z2826,Z3929⟩,⟨Z946,(R u37 Z1906 37),Z3322,Z4008⟩,⟨(R u21 Z1142 21),Z2170,Z3563,Z4104⟩⟩,⟨⟨Z429,(R u32 Z1501 32),(R (R Z2567 u52 52) u58 58),Z3810⟩,⟨Z690,Z1758,(R (R u120 Z2909 120) u128 128),Z3948⟩,⟨Z995,(R u37 Z1969 37),Z3384,Z4029⟩,⟨(R u32 Z1199 32),(R u124 (R u108 Z2263 108) 124),Z3615,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
