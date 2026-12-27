import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2752604 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136354475212896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 7449862223) (lf 2056439)) (node (lf 9731956871) (lf 837768498751226002) (lf 16644776150) (lf 69827176546366)) (node (lf 155037179789339) (lf 12953559221) (lf 53332689952801) (lf 3277149)) (node (lf 125906229436549) (lf 1630279) (lf 1117020816129425576) (lf 105564391079976))) (node (node (node (lf 4630683653) (lf 16912449643) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 53331750395921) (lf 16443547829)) (node (lf 6493974569610265067656) (lf 9002857885867424645268) (lf 1810525) (lf 3350935)) (node (lf 12819112087) (lf 8523341883) (lf 1013430876934635680) (lf 3285391)) (node (lf 127005338427527) (lf 7047012421) (lf 16980484269) (lf 123157382692916))) (node (node (lf 4764917767) (lf 26941189333009) (lf 5839151123) (lf 8523849851)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1135030266232520908) (lf 3309863)) (node (lf 1297089473536073744) (lf 35738289143856) (lf 61029808365607) (lf 9664552976)) (node (lf 128104984289447) (lf 12175328519692063703106) (lf 17114718415) (lf 136352327729216))) (node (node (lf 73733) (lf 12953460909) (lf 47834259308566) (lf 68727664902204)) (node (lf 5838659591) (lf 68723839311931) (lf 140202833862871) (lf 3211583)) (node (lf 1351843) (lf 1597507) (lf 9076870067985174806694) (lf 14362632278)) (node (lf 1433773) (lf 7315628109) (lf 1071986469257216176) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 1867883) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14027448463) (lf 2056419)) (node (lf 13892706439) (lf 32988906012692) (lf 6241869907) (lf 1148555360443678910)) (node (lf 14698111123) (lf 16980123837) (lf 53332622835744) (lf 3277151)) (node (lf 1368103) (lf 5839052807) (lf 876643) (lf 123156577386536))) (node (node (node (lf 13221568645) (lf 138555109113976) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 123709085573265) (lf 17114783975)) (node (lf 7674638256168252833928) (lf 4161159206) (lf 6510321741) (lf 3244315)) (node (lf 12819030159) (lf 140200686117051) (lf 130307766132901) (lf 3187075)) (node (lf 26940786663461) (lf 7047094341) (lf 130307497500845) (lf 15772057652))) (node (node (lf 13355786375) (lf 35737416572945) (lf 981902380672499858) (lf 8523833403)) (node (lf 3556941843) (lf 4228341787) (lf 53332690001999) (lf 3244331)) (node (lf 12953329809) (lf 35738154827808) (lf 495453140528414758) (lf 139647641436176)) (node (lf 128105521160329) (lf 1695939) (lf 140203773452463) (lf 14362894422))) (node (node (lf 335881) (lf 11879653521) (lf 122610110881991) (lf 139104127525053)) (node (lf 14429642899) (lf 68723839311917) (lf 17114603743) (lf 3350935)) (node (lf 1351717) (lf 811075) (lf 7047274537) (lf 1867939)) (node (lf 1925295) (lf 14832738501) (lf 1007715) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 17047519358) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 16040845519) (lf 1859763)) (node (lf 44533509398537) (lf 101716973740197) (lf 6376087579) (lf 9408965512754617893054)) (node (lf 14832279693) (lf 16980091053) (lf 123709890961569) (lf 3309923)) (node (lf 6912548903) (lf 98531217821735768159698950) (lf 1925347) (lf 15771959336))) (node (node (lf 11074183301) (lf 11745419407) (lf 14027432081) (lf 136904835801273)) (node (lf 3422740499) (lf 106115288703145) (lf 12839492374438441861196) (lf 3195173)) (node (lf 999903581619568782) (lf 17114325179) (lf 9003056068993060733092) (lf 98965710602256)) (node (lf 57727649128485) (lf 43985163288584) (lf 69826438291535) (lf 12885450816))) (node (node (lf 13355901063) (lf 11879702697) (lf 6174687300) (lf 17114816731)) (node (lf 3556941829) (lf 12819325107) (lf 69825364418639) (lf 3178801)) (node (lf 15100813457) (lf 106115557171377) (lf 128108608413863) (lf 12080930868)) (node (lf 8560118009301034107016) (lf 1925339) (lf 16040960209) (lf 1867971))) (node (node (lf 92368171745412) (lf 434227) (lf 9076798002144061571270) (lf 1139548160517701820)) (node (lf 1543675913) (lf 11658900734477227950124) (lf 140202699579599) (lf 3195211)) (node (lf 10773132750418740527108) (lf 1859779) (lf 128108608659625) (lf 1335403)) (node (lf 1417261) (lf 14832738445) (lf 811059) (lf 15772336214)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 6510223439) (lf 16712114405)) (node (lf 114908697059465) (lf 9002857885867424759972) (lf 14832853147) (lf 3227907)) (node (lf 990895282853200012) (lf 69823350956091) (lf 8302034753247350751392) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 16980484325) (lf 105565196386356))) (node (node (lf 1543577607) (lf 16040452239) (lf 712787) (lf 9187586568371679461560)) (node (lf 10403111059) (lf 105565532881064) (lf 139103322218701) (lf 3162407)) (node (lf 4362346513) (lf 35738356260913) (lf 57731273482279) (lf 117657408552976)) (node (lf 468400752277356552) (lf 647245) (lf 13503584176538449985582) (lf 15302393920))) (node (node (lf 2751537159) (lf 106114751766697) (lf 1761367) (lf 2072701)) (node (lf 1237015) (lf 16845856923) (lf 123710025195735) (lf 3178813)) (node (lf 303139) (lf 869299194305118368) (lf 9076870068535266394278) (lf 1597475)) (node (lf 483375) (lf 6241787981) (lf 15906709713) (lf 1597547))) (node (node (lf 11610988677) (lf 417811) (lf 9076798002144061472918) (lf 69827243663423)) (node (lf 1476558856) (lf 12685107381) (lf 9371954918371161194702) (lf 3342667)) (node (lf 125906229469349) (lf 565253) (lf 16712016101) (lf 16912769148)) (node (lf 4094009381) (lf 6376005711) (lf 2056437) (lf 15302656096))))) (node (node (node (node (node (lf 1106053) (lf 138553498501216) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 14027448519) (lf 2023651)) (node (lf 11745239183) (lf 1482805) (lf 16644833497) (lf 69827176415294)) (node (lf 1269907) (lf 139101174472885) (lf 53332555735073) (lf 3342685)) (node (lf 6641602578041397330052) (lf 5839118407) (lf 1925227) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 16913358972) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 6510223377) (lf 17114800375)) (node (lf 7674566190327676371080) (lf 4228276247) (lf 6510321755) (lf 3211535)) (node (lf 12819062935) (lf 8523341871) (lf 1859683) (lf 3309935)) (node (lf 783718705347707014) (lf 4765294601) (lf 15906480301) (lf 15302295604))) (node (node (lf 4765048839) (lf 35737416605737) (lf 14698602707) (lf 8389615707)) (node (lf 1220629) (lf 4228358203) (lf 1826911) (lf 3326247)) (node (lf 1319057) (lf 35738289143840) (lf 56631493189671) (lf 15771762704)) (node (lf 101716168335497) (lf 1695949) (lf 17114718383) (lf 138551351017536))) (node (node (lf 2751602697) (lf 11879686289) (lf 51682885550102) (lf 68727664771132)) (node (lf 712727) (lf 68723570860085) (lf 15101321431) (lf 3244351)) (node (lf 1368227) (lf 565315) (lf 1908841) (lf 15033172003)) (node (lf 1532077) (lf 14027432133) (lf 130857723101360) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 1925348) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 14966972615) (lf 2056403)) (node (lf 13892968591) (lf 29140413874196) (lf 8255152219) (lf 1148555360443547838)) (node (lf 14698373275) (lf 12685058221) (lf 53332488618016) (lf 3293535)) (node (lf 3154452519) (lf 6912794631) (lf 1007723) (lf 15302197288))) (node (node (node (lf 10000375941) (lf 139654620758136) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 14027448465) (lf 17114783959)) (node (lf 1543675923) (lf 4161159190) (lf 8389402717) (lf 3211553)) (node (lf 855771900466610318) (lf 12953575599) (lf 9003074085041039229124) (lf 3219847)) (node (lf 57727112241189) (lf 5436383241) (lf 139104127393965) (lf 136351522422836))) (node (node (lf 11208351879) (lf 11215841098488869093392) (lf 6241804309) (lf 17114833147)) (node (lf 3556941829) (lf 4501284810151336230938) (lf 69825498701911) (lf 3260715)) (node (lf 15100813457) (lf 106115691421881) (lf 468430992672604198) (lf 11274616867)) (node (lf 8560118009301034123428) (lf 1794255) (lf 131407143362735) (lf 15033172035))) (node (node (lf 92918464454791) (lf 12953460881) (lf 135804250415303) (lf 1139548161054703836)) (node (lf 14429642887) (lf 68723570810925) (lf 140202699612375) (lf 3227975)) (node (lf 29140078370853) (lf 1614019) (lf 8121032745) (lf 15435874339)) (node (lf 1532067) (lf 15906480325) (lf 1007699) (lf 15302574166)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 16040714383) (lf 1728691)) (node (lf 44533509529617) (lf 103916265447589) (lf 14967087323) (lf 3162371)) (node (lf 14832607373) (lf 9298023808194401697964) (lf 123709890896033) (lf 3342691)) (node (lf 3154436103) (lf 127008023109831) (lf 2056427) (lf 136350717116456))) (node (node (lf 13221666949) (lf 16040452263) (lf 15101206673) (lf 1121531563521933528)) (node (lf 3025491222364862709779) (lf 136902151184565) (lf 139103322218715) (lf 3227941)) (node (lf 999903581619536014) (lf 17114325167) (lf 9003074083391570215076) (lf 105562780467216)) (node (lf 468400752277372964) (lf 57179302821896) (lf 69826438291503) (lf 13087801408))) (node (node (lf 13356032135) (lf 106114751783057) (lf 6174687252) (lf 17114816699)) (node (lf 12147925139) (lf 12819325083) (lf 12913153249393756520526) (lf 3211569)) (node (lf 15101075617) (lf 106115557171361) (lf 127008828350631) (lf 12885426211)) (node (lf 385069) (lf 1053962173398220994) (lf 16040960177) (lf 15436636262))) (node (node (lf 9731940485) (lf 3959857203) (lf 8191327264458147414166) (lf 9335178535360133824700)) (node (lf 2214780937) (lf 106115557187765) (lf 14967038159) (lf 3244363)) (node (lf 99517413531813) (lf 1613893) (lf 16712016103) (lf 1925283)) (node (lf 3288703013) (lf 15906480269) (lf 679987) (lf 136353804124246)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 53331750412305) (lf 16712114357)) (node (lf 114908697043081) (lf 9002857885867424759956) (lf 14698569883) (lf 3252619)) (node (lf 990895282450497676) (lf 4362592303) (lf 1013431976714764448) (lf 3342701)) (node (lf 96218610196615) (lf 963883583311200390) (lf 15906676941) (lf 12080144436))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 745555) (lf 1121531562716496056)) (node (lf 12013723795) (lf 136352328261812) (lf 15101305037) (lf 3211559)) (node (lf 6509830161) (lf 35738356260897) (lf 61029942616135) (lf 123154966773776)) (node (lf 97318121824421) (lf 745549) (lf 17114718439) (lf 126456722931776))) (node (node (lf 73735) (lf 97318390276241) (lf 52232641372183) (lf 68727731888189)) (node (lf 188435) (lf 9224227824150620029082) (lf 140202833862875) (lf 3244349)) (node (lf 319523) (lf 869299194305052832) (lf 8781695141208057757862) (lf 1335363)) (node (lf 876591) (lf 7315529805) (lf 15906513073) (lf 1925315))) (node (node (lf 13758472325) (lf 12550840499) (lf 9076798001593970114710) (lf 69827243532351)) (node (lf 2147663880) (lf 139100906021045) (lf 1843297) (lf 3178833)) (node (lf 125905424130181) (lf 125907840311429) (lf 15638241449) (lf 17046683683)) (node (lf 3020201997) (lf 7449747535) (lf 2007267) (lf 126458870415456))))) (node (node (node (node (node (lf 1204357) (lf 139653010145376) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 14966989007) (lf 2023635)) (node (lf 13892722831) (lf 33538661720085) (lf 1794139) (lf 69826371108926)) (node (lf 1532059) (lf 12953559213) (lf 53332622934096) (lf 3211615)) (node (lf 8412490009117514285188) (lf 6912860231) (lf 893035) (lf 13087604776))) (node (node (node (lf 10000343173) (lf 17046683755) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 16712130791)) (node (lf 7674638256168252850316) (lf 3422871575) (lf 68725987057755) (lf 3162395)) (node (lf 12819062927) (lf 11732696719620923932718) (lf 13060772241828601151522) (lf 3342703)) (node (lf 1035923583015338118) (lf 5436399625) (lf 139104127590605) (lf 126455917625396))) (node (node (lf 10134560903) (lf 26941055115281) (lf 14430134419) (lf 8389615675)) (node (lf 3556941843) (lf 4094124083) (lf 53332690034775) (lf 3162411)) (node (lf 1581217) (lf 292768064666468384) (lf 61029808136231) (lf 136349106503696)) (node (lf 101716705222821) (lf 1679555) (lf 16040714415) (lf 139650862661696))) (node (node (lf 139273) (lf 106114751733905) (lf 122610110882003) (lf 563017030879117372)) (node (lf 5838659603) (lf 35738221977645) (lf 140202833862863) (lf 3277119)) (node (lf 1466531) (lf 581699) (lf 8121032807) (lf 15033720928)) (node (lf 1925293) (lf 14832771277) (lf 130857454665904) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 16644866168) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 16040714439) (lf 2056371)) (node (lf 927837190414786694) (lf 32988905898004) (lf 6376087635) (lf 1148555359906676926)) (node (lf 12684894363) (lf 139100905971885) (lf 123710025179345) (lf 3318163)) (node (lf 56628003282983) (lf 56630687948871) (lf 1941739) (lf 126455112319016))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 15101206733) (lf 16577781975)) (node (lf 3422724115) (lf 3355754518) (lf 68725987057741) (lf 3293473)) (node (lf 999887088542466190) (lf 140200686117039) (lf 9003074085041039229092) (lf 10939924496)) (node (lf 26940786663433) (lf 7046995977) (lf 9298226494919463764140) (lf 138550545711156))) (node (node (lf 13355835527) (lf 11215908654132681342992) (lf 5570600981) (lf 16980599003)) (node (lf 172037) (lf 12819341499) (lf 69825498701903) (lf 3309867)) (node (lf 15101075617) (lf 106115691389105) (lf 495453140528185382) (lf 11275624488)) (node (lf 8560081976655523119240) (lf 1925327) (lf 140203773255855) (lf 15033983072))) (node (node (lf 92918464454789) (lf 7084346957107568115856) (lf 119311441649815) (lf 1139548161054703804)) (node (lf 117657878806662) (lf 11658630518499585720364) (lf 14967070935) (lf 3342663)) (node (lf 29139809902597) (lf 1630403) (lf 15638257893) (lf 15436374118)) (node (lf 1925307) (lf 13758931085) (lf 1007667) (lf 126458199326806)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 8781650092566125265038) (lf 9224480056518695862450)) (node (lf 2951695233922430500872) (lf 101716973625493) (lf 14832853203) (lf 3187075)) (node (lf 846764701211852940) (lf 1564735) (lf 123709622460577) (lf 3178861)) (node (lf 6912598055) (lf 118211393151111) (lf 1941613) (lf 138549740404776))) (node (node (lf 13221798021) (lf 12819226767) (lf 1008921229322190992) (lf 1121531563521933496)) (node (lf 10134659219) (lf 136901614280873) (lf 15101305051) (lf 3309861)) (node (lf 999903581216882830) (lf 1144019871287689390) (lf 9003074085041038983332) (lf 9664225296)) (node (lf 468396903785332744) (lf 57179973926920) (lf 61029808201775) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 12953460911) (lf 5503483924) (lf 16846119099)) (node (lf 12147925125) (lf 16845889723) (lf 12913288357932669026382) (lf 3309873)) (node (lf 123708011454609) (lf 7121298999747529801888) (lf 131407143297191) (lf 12886237248)) (node (lf 483373) (lf 1679437) (lf 16040927409) (lf 876611))) (node (node (lf 11611021453) (lf 3557187603) (lf 9076798002144061571222) (lf 1139544861982818492)) (node (lf 2214764553) (lf 12953559227) (lf 17114587351) (lf 3260747)) (node (lf 125905692598437) (lf 630853) (lf 15638257833) (lf 16643981347)) (node (lf 4094042157) (lf 1695823) (lf 67076786634802) (lf 138552827412566)))) (node (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 6510223437) (lf 16980549861)) (node (lf 114910844559501) (lf 9002839869819446395028) (lf 16846119067) (lf 3293443)) (node (lf 990895282853150860) (lf 8523358271) (lf 1013431976714698912) (lf 3211631)) (node (lf 127005338443943) (lf 1035941177349128326) (lf 15906676909) (lf 13087703092))) (node (node (lf 4764803079) (lf 1450033) (lf 679955) (lf 1121530463204868280)) (node (lf 12013756563) (lf 136351858458792) (lf 16980386013) (lf 3227943)) (node (lf 6510092321) (lf 35738356162593) (lf 57731273252903) (lf 15302000656)) (node (lf 101716168335525) (lf 876623) (lf 16040911055) (lf 12885778496))) (node (node (lf 1140924421) (lf 11879686313) (lf 51682885648454) (lf 68726792364093)) (node (lf 5838659603) (lf 1548349) (lf 15101321435) (lf 3277117)) (node (lf 417827) (lf 869299194036617376) (lf 9076843046387410583718) (lf 1597603)) (node (lf 876603) (lf 6241755205) (lf 130857723298000) (lf 16643981379))) (node (node (lf 918828891648401540) (lf 12148170899) (lf 136904298930391) (lf 69826438225983)) (node (lf 2147647496) (lf 16980091067) (lf 53332690051153) (lf 3293521)) (node (lf 99517413499013) (lf 112163408068740) (lf 136904835899561) (lf 17046986878)) (node (lf 7315234853) (lf 6375989319) (lf 2007251) (lf 15033262176))))) (node (node (node (node (node (lf 1335429) (lf 15436906598) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 16040730831) (lf 2023603)) (node (lf 11745222791) (lf 32988906012708) (lf 6376104027) (lf 1148555360443678942)) (node (lf 1794203) (lf 139101174472877) (lf 53332622934048) (lf 3244383)) (node (lf 8412526040113556504708) (lf 6912925767) (lf 909419) (lf 117659019165736))) (node (node (node (lf 11074084997) (lf 17047576702) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 15101206735) (lf 16712130775)) (node (lf 7674638256168252850312) (lf 4228177943) (lf 8389369947) (lf 3195163)) (node (lf 14966546575) (lf 12953575611) (lf 15504023779) (lf 3252619)) (node (lf 1384489) (lf 7047012361) (lf 139104127590573) (lf 12080472116))) (node (node (lf 11208302727) (lf 35737416605713) (lf 14698569875) (lf 8523833435)) (node (lf 172051) (lf 8254890043) (lf 69825498701915) (lf 3195179)) (node (lf 1843361) (lf 35738289045536) (lf 495453140528414790) (lf 138548129792016)) (node (lf 101716168319113) (lf 1925325) (lf 140203773452495) (lf 14362001475))) (node (node (lf 2751602697) (lf 12953460905) (lf 119311441748167) (lf 68726725247036)) (node (lf 5838659591) (lf 68723839311925) (lf 15101321423) (lf 3309887)) (node (lf 1859747) (lf 680003) (lf 66527500754985) (lf 1867811)) (node (lf 1532079) (lf 15906513101) (lf 129757943038128) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 16913301628) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 13893165199) (lf 1859795)) (node (lf 1187857) (lf 103916265447603) (lf 8255168603) (lf 1148553160883421374)) (node (lf 14832607387) (lf 16980091061) (lf 123709890961617) (lf 3342687)) (node (lf 2751782919) (lf 56630687883271) (lf 1958123) (lf 11275165736))) (node (node (lf 13221601413) (lf 12819226791) (lf 123709085556881) (lf 2039929)) (node (lf 1812127763) (lf 4161060886) (lf 8389369933) (lf 3178789)) (node (lf 999903581619568790) (lf 17114341567) (lf 8707908163813707907236) (lf 92368640737296)) (node (lf 57727649128487) (lf 57179973926980) (lf 1957999) (lf 139650057355316))) (node (node (lf 11208417415) (lf 106114751783081) (lf 6241689621) (lf 16980598971)) (node (lf 434197) (lf 16845873339) (lf 69825364451415) (lf 3326251)) (node (lf 12953329809) (lf 106115691389089) (lf 495452590436827174) (lf 12080021539)) (node (lf 8560118009301034123400) (lf 1794243) (lf 9372022478413690945710) (lf 1867843))) (node (node (lf 79174032212100) (lf 1466419) (lf 118211661586583) (lf 1139548161054572732)) (node (lf 2214780949) (lf 11658900736126696767532) (lf 17114587355) (lf 3162443)) (node (lf 10773096719422698307588) (lf 1728707) (lf 136904835916005) (lf 1925155)) (node (lf 1053944579064430754) (lf 15906611405) (lf 811091) (lf 14362173526)))) (node (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1712209) (lf 16980582645)) (node (lf 114908697059469) (lf 6936804533563976614036) (lf 16846135515) (lf 3195139)) (node (lf 990895282853200020) (lf 4362592315) (lf 1013431976714764496) (lf 3244397)) (node (lf 6912532487) (lf 127007486173319) (lf 1639370194860736556) (lf 139649252048936))) (node (node (lf 1105927) (lf 16040583343) (lf 1728595) (lf 1121531563521802424)) (node (lf 10403094675) (lf 136902151184553) (lf 16980353243) (lf 3326245)) (node (lf 1318945) (lf 1581121) (lf 1892455) (lf 13087408144)) (node (lf 468400752277372936) (lf 57179973910536) (lf 13503516619794991923246) (lf 123158187999296))) (node (node (lf 1122313) (lf 11879702673) (lf 6174572564) (lf 9372081034554964132026)) (node (lf 98966046916740) (lf 12550824091) (lf 12913288357382577635406) (lf 3326257)) (node (lf 1335331) (lf 869299194305118384) (lf 9076870068535266394310) (lf 548899)) (node (lf 876589) (lf 5436448837) (lf 16040730801) (lf 1925187))) (node (node (lf 13758505101) (lf 483379) (lf 9076770979996205891734) (lf 2089087)) (node (lf 2147663892) (lf 139101174472891) (lf 17114587343) (lf 3293515)) (node (lf 99517145063557) (lf 5167947781) (lf 136904835915945) (lf 16644333688)) (node (lf 7315267629) (lf 5436465223) (lf 2023669) (lf 139652339056726)))) (node (node (node (node (lf 2483200005) (lf 16644923512) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 5436448785) (lf 16980549813)) (node (lf 114909770817673) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3326211)) (node (lf 10805797015) (lf 69823350956079) (lf 1013431976446263456) (lf 3244399)) (node (lf 127004935774343) (lf 5436399685) (lf 16980484301) (lf 117659824472116))) (node (node (lf 2617434119) (lf 35737416622121) (lf 6107619411) (lf 2056315)) (node (lf 14161240211) (lf 136352328261800) (lf 16980353229) (lf 3260711)) (node (lf 53330676293649) (lf 35738221944865) (lf 61029808365639) (lf 126453501706256)) (node (lf 101716705222823) (lf 876635) (lf 16040911023) (lf 15772155968))) (node (node (lf 2751537157) (lf 106114751766673) (lf 51682885648406) (lf 68727664902236)) (node (lf 188423) (lf 35738222026805) (lf 123710025162959) (lf 3309885)) (node (lf 811043) (lf 869298094524989600) (lf 9076870068535266164902) (lf 14362001443)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 130857723297968) (lf 16644595832))) (node (node (lf 1216014783430647814) (lf 12550824083) (lf 15034163414) (lf 69827176546398)) (node (lf 155037179535378) (lf 106115557138605) (lf 53332690051105) (lf 3342673)) (node (lf 125906229502117) (lf 125357547602052) (lf 16712016041) (lf 98967321215016)) (node (lf 7315365933) (lf 7449731143) (lf 2007219) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3da417c38708b9 0x17fc1504831819e 0x5f41858297852e 0x5dc14b483381aa) (w 0x1904341483581aa 0x20e621c845e906f 0x20ee10382090229 0x20f632f85eb08a1)) (q (w 0xca6194832d03dd 0x105241fc5eb0d05 0x8b4273813300a2 0xfb403e48418452) (w 0x19d42fc86709087 0x19d606782888ce3 0x13c4238484584e2 0x17c415648478c56))) (q (q (w 0xe1c23148498a96 0xfb41f4811a9097 0x14bc2fd8534909b 0xc8c0c582a88a5f) (w 0x1abc364816f03be 0x1a4c34c86950d36 0x38c07b45358002 0x18143058686909f)) (q (w 0x214e03280fa90a3 0xf4a42ac5ed0555 0x117a42bc4e709ba 0x9c415548598be6) (w 0x2176325866a90b7 0xa6a42fc43908a5 0x11e2430c29f038e 0x1afa239c4730c0a)))) (q (q (q (w 0x185c42e44798e42 0x1eb42cc87a28d7f 0x186c30f882890bb 0x2196300866a90c7) (w 0x219e401814d0f85 0xc9e193832b03dd 0x1f02434c64b0cdd 0x1172435c801029a)) (q (w 0x17dc31d486d8872 0x1cac378463b8c7a 0x21be30f88688c7b 0x13a428d48718606) (w 0xccc0f74873829a 0x21de2cc852a90eb 0x19fa43cc6170c6d 0x192c336487b8bd6))) (q (q (w 0x5e440581ee90fb 0x1a0a43fc16102e6 0x1cac3534881863a 0x220e303829a8d4f) (w 0xaa2442c25903dd 0xd7a10ec221043a 0x9c4145422184ce 0x188c31387f6910f)) (q (w 0x186c30b87ac9113 0x22362cc86709117 0x1bda447c2670bbd 0x77c1e086cd0e1a) (w 0x163c2e181ee9123 0x225631386369127 0xd5a44bc27d0535 0xc0c337489984ce))))) (q (q (q (q (w 0xb74337489b8c3e 0x1a84367489d8942 0x20fc22e46cf83be 0xc3c30f866e913f) (w 0x228e18a83469143 0x52452c20103dd 0x19c23efc7770fbe 0x22a625f88a78b3e)) (q (w 0x18d2455c6230c69 0x10e422a48ad856a 0x22c63238682915f 0x127a459c5990bb9) (w 0x2dc09548b58c9a 0x22e625b83d2916f 0x77a45dc5f308a9 0x12f445046cd8d9a))) (q (q (w 0x111c084849e917b 0x22fe300866e8213 0xacc0d181e70501 0xaba460c163056e) (w 0x9c414448c3863a 0x231e2ca85e0918b 0xd1a464c6410cc5 0xc7415448cb863a)) (q (w 0x233e17388c8919b 0x198a468c6550c29 0x17cc14448d38bda 0x235e18a82a891ab) (w 0x1c7246cc4cb08b9 0x16dc46dc3c10c7a 0x237e2f6888091bb 0x4fc28448e1919a)))) (q (q (q (w 0x23960df85e491c7 0x1792473c64b0d0d 0x1c9c34c48e9844e 0x23b600086c911d7) (w 0x23be17d830d03dd 0x1bca478c381075d 0x23ae1e0800111d6 0x1982479c1430265)) (q (w 0x9c414348f58b2a 0x23e621c88d891ef 0x23ee08384b7093d 0x14b21a2c2dd0689) (w 0x9c415448fd8b4a 0xbf418881ee91ff 0x22e625f88b89203 0x4cc09682d30669))) (q (q (w 0x1a7e350869e9207 0x197a350c0c308ad 0x241e32089058b2a 0x230430a849d0cad) (w 0x2e4236846f0c72 0x11be02981310266 0x242622883730a55 0x225a485c0b901d9)) (q (w 0xc7447f489781a6 0x243e3268614921b 0x193c1e985ab03dd 0x2404338866f0c9a) (w 0x5141ad45ab9172 0x244e2ca85de9223 0x245e32089158cbe 0xa2a48cc5ed0551)))))) (q (q (q (q (q (w 0xb9c331491b82d2 0x223e2ca888e923b 0x141a48fc4f50d0d 0x248e3cc8921827a) (w 0x12ac31a82b5056e 0x21b43cf49258986 0x186c27a84c30702 0x68c2a88625124a)) (q (w 0x24960298163045e 0xaa2493c31511fd 0xc5425584530be6 0x24960c48925019e) (w 0x114a494c59b0a55 0x12ac490492b819e 0x24b616e835a9243 0x17e4319846908fd))) (q (q (w 0x13ec31289250d12 0xf4a492c5550aa2 0x17942ef84030b46 0x7bc0df892f86da) (w 0x194c11786350346 0x1a3c2c985f90ca2 0x58c31289250d0e 0x24962aa855100a6)) (q (w 0x24c62f282050bb9 0x17e4499c4690d0d 0x18ca49ac6350c76 0x1a3c34484690bf2) (w 0x177449885ac926f 0x24ee205839a9273 0x6fc0d1493d8d0e 0x1a3a4a0c227127f)))) (q (q (q (w 0x11fc31d493b9276 0x251632981ee9287 0x23a40b1893f0bc9 0x24fe20185e491d3) (w 0xc9a4a3c4ed08e9 0x5141af835d060a 0xc9c17a83589293 0x5144a4825903de)) (q (w 0x253609e88ca9297 0x223c4898799047a 0x186c3d786410cbe 0x223e25585550aa2) (w 0x197a489c4170a15 0x245c3d7494f8c82 0x223c31a82b5037e 0x12ac2aa85510c4a))) (q (q (w 0x2546482852c911f 0x245a456c61b1159 0x245e2a884ab0aaa 0x21124a9c5eb08a5) (w 0x255e3e2895585ce 0x6fc15b888f122e 0x245e2a886250c6a 0x256632084ab1239)) (q (w 0x252a4adc14506b1 0x252e3dc880b056e 0x1a6634d86990001 0x25640ce81631295) (w 0xd7c04f81d08d37 0x16b421a820d0416 0x17942ef840307ce 0x99c413865909f6))))) (q (q (q (q (w 0x223c34d8555056e 0x255c48b86190aa2 0x223c48b86190d36 0x204430c8950813f) (w 0x17cc229469b82d2 0x14aa48bc0cf111f 0x1a6c145494b8c32 0x15444a980cf122e)) (q (w 0x33c49284ab0aa6 0x245611389148d37 0x245448bc1630345 0x24562aa855100a6) (w 0x17724a9c14f0869 0x190448a4959886a 0x249404f869b0956 0x223e447828a8d37))) (q (q (w 0x2456117822706b5 0x3024aec4170bb9 0x185400a8657093a 0x79c14882950302) (w 0x127409a429183d2 0x1446086150cae 0x8bc14882b90306 0x7840f381e90462)) (q (w 0x18d432c81630346 0xf9c2d648c18c32 0x89c4afc5df0bca 0x58c40581a303c2) (w 0x230429649618cb2 0x2306320865f0b2a 0x16544b1c3731079 0xa444b2c52d0a62)))) (q (q (q (w 0x58c46087af0346 0x4ba148c4ab0cb2 0x11b414848c1820a 0x18cc23f846708d2) (w 0x154c27d862506da 0x249404f869b12c2 0x186402985510aaa 0x15542a8805312c2)) (q (w 0x1e8a04fc925013e 0x249630d82918c32 0x1544312809f0c6a 0xb74331409f8d36) (w 0x258603180fa8d37 0xaba4b3c3e306f9 0xd44b3496981b2 0x25ae22188d092cf))) (q (q (w 0x1a5a4b6c6cf0e49 0x16dc000871d0e56 0x57406f84cd0b0e 0xaa415788810d02) (w 0x25be1ef865e9103 0x6da4b8c219068d 0x6740f7497380d2 0x25de067845692eb)) (q (w 0x77a4bcc0cf110d 0x18fc32f48ed91da 0x25f6211850a92f7 0x33c4bfc5ed0511) (w 0x1dfc48ec91d05ce 0x1b240ef49818f02 0x260e2f882a88d93 0x261622985eb0cbd))))))) (q (q (q (q (q (q (w 0xf024c3c5ed0cbd 0xbcc0f746f38de6 0xc2c17c81ee9313 0x26362f586629317) (w 0x24cc319498f88a2 0x203c499c6170c96 0x16ac18489149323 0x58c09b813d0f8a)) (q (w 0x105c4744993904e 0x185c31a89930a16 0x14c1b68991105a 0x13bc083849e9323) (w 0x257c49784430ca2 0x8bc41181a3037e 0x204449a89371266 0x154402981630c4a))) (q (q (w 0x18944c884a10aaa 0x24ce1c985550aa2 0xf4c0f785a90a59 0x68c3288653037a) (w 0x24dc234822f0d0e 0x58c1b686330c6a 0x208c416861900a6 0x154c2aa85510c4a)) (q (w 0x166429641bd8726 0x252a4c9c6191323 0x264c474859912ce 0x24cc30c81bd0c6a) (w 0x1544029862506da 0xa2a0dec5530aaa 0x1efc2d548e9819e 0x243430b816306da)))) (q (q (q (w 0x27c0de819d0312 0x1ea42d549338726 0xe4c0b1836d1266 0x18d22d5c19d0c2e) (w 0x16aa499c617056e 0x18942a88933115a 0x2f605e82808b57 0x1422140c0750421)) (q (w 0x1943974933827a 0x169c296496780d2 0x26561b984549327 0x265e15980bd0269) (w 0x18d24ccc4670c65 0x267630b899b8c4a 0x8bc11881e7132d 0x265e02981630346))) (q (q (w 0xae414788b90cdd 0xf4c3268615132e 0x11a423685df0b3e 0xe4c2aa862506da) (w 0x68c11381e90c2e 0x16ac4ce805302c6 0x1a0a147c5510aa6 0xa3c31945ab8bda)) (q (w 0x266430b85510c4a 0xa3e2a886250c2e 0x22e6066806101f9 0x22024cbc4a908a1) (w 0x9e434088b912e2 0x62429b88cd0bda 0x220618e813d0fc2 0x1a4e34a86930001))))) (q (q (q (q (w 0x3f234ac8810379 0x2206034888b019e 0x25240f082b70345 0x4ec3a3826b12be) (w 0xd7a45cc82302c6 0x257c10685a312a6 0xadc13385df0bca 0x186445c88810f2a)) (q (w 0x11ba440c82309f6 0x257c2cd84350292 0x8bc11385df0bca 0x68c0f081e70462) (w 0x18cc31a8469056e 0x58c27d86251102 0x154c2aa855100a6 0x208c0de86770726))) (q (q (w 0x4ba0dec6950f86 0xa3c0de446f8206 0x38c23041bd813e 0x10e42a9c381051f) (w 0x22060de87f50d2b 0x33c45cc13d109d 0x12ac067885e92a7 0x266621c828e92e3)) (q (w 0x23a24a2c5931289 0x1a424cec15902ba 0x141a4cfc65109de 0x18c39c49a18986) (w 0x269606f80fa9347 0xf4a04fc09f1101 0x192c3444881820e 0x25060b18940934f)))) (q (q (q (w 0x185c4d4c47f0c65 0x6f42a88625013e 0x10e4230409f89f6 0xc240a28914837b) (w 0xe6e1b6839a9357 0xab24d6c053122d 0x17cc15649af84e2 0x1a407d49b188c2)) (q (w 0x26d606580fc9367 0x11d24dbc2e711e9 0x1d405249b98986 0x234e46982889377) (w 0x26c2352c7290d49 0x108c28449bd81c6 0x238e21188e2937f 0x1e5a4e0c06901f9))) (q (q (w 0x4ca4e1c7870996 0x1a42485c1311216 0x41c08b49c58662 0x272606c82ac938f) (w 0x114a4e5c0b70259 0x12ac33149cd8186 0xb6416b8614939f 0x2746124834885b3)) (q (w 0x18f61e0863d0e09 0x194c4e249d389ae 0x2756118808c938b 0x199a4c4c2ff1311) (w 0x24dc49d49d78b2a 0xdb40b181a3045e 0x24bc4a2493780a6 0x58c49dc5930ca2)))))) (q (q (q (q (q (w 0x276e274868693b3 0x250449b819d13b2 0x14c2aa86250aa2 0x277443687e893bb) (w 0xe044ec86870986 0x24dc0ce80531282 0x18942a88555013e 0x13d449d868690db)) (q (w 0x24dc0ce886d02c6 0x154402986251282 0x17e449e486d8aaa 0x18944368635126a) (w 0x15542a8805306da 0x18cc30c881090db 0x26643fb49358c4a 0xe0449a847d126f))) (q (q (w 0x154404f886d100a 0x21b60b4828c8aa3 0x4cc097840f1101 0x1152440c36d10ae) (w 0xfac29649358bd6 0x177a49ec5311277 0x11fa4ecc5e507ce 0x17bc2a349dd8726)) (q (w 0x14a414c49df88c2 0x18dc30086070cda 0x18d2294c61b0c76 0x169c19449e18af2) (w 0x192c181866d06b2 0x225623e889493c7 0x19b430682010531 0x9541ae49e5840a)))) (q (q (q (w 0x27a604180a693cf 0x27ae31285730c69 0x18942b785270ab9 0x27be03a811c93db) (w 0x11c24f8c61b1129 0x136423849f389be 0x54c08e49f58886 0xbd418281ee93ef)) (q (w 0x27ee274868a93f3 0xd7a4fec3730a65 0x61414c49ff84c2 0x2242500c1e304f6) (w 0x152a501c5b10b66 0x15cc31d4a058bde 0x27fe17f89fe940f 0x215a504c39f08a1))) (q (q (w 0xc9a42bc79d0f52 0x282e1ac835f04c2 0x147a506c4e30a3d 0x1482507c42709be) (w 0x12d428d4a118976 0x186431c4a1389b2 0x285e113835c942b 0xd641af825f064d)) (q (w 0x286e306829a9433 0xb6a50eca0508c1 0x9c14b42db820a 0x13c0d14a1f804a) (w 0x166433641a3845e 0x288e1c384609443 0x9ec452c2291149 0xa861af829b0542))))) (q (q (q (q (w 0x1a22512c0290a61 0xca44f34a278c12 0x17ec308829893cf 0x28ae2dd86869453) (w 0x28b62fd86110539 0x156234fc69f0001 0x13842394a2f8c52 0x15b4316855c9463)) (q (w 0x8142994a338a4e 0x18840c0829c840b 0x28de2cc8532946b 0x47251cc4330151) (w 0x18fc3394a3b805a 0x28fe0428414947b 0xd72520c9450d11 0x6f2521c14d064e))) (q (q (w 0xbdc0f74a45870e 0x149c2ab4a47860e 0x292e32086809493 0x1a3c34585c31289) (w 0x15843e983d2949b 0x1a1c2c986090ca2 0xaac18a868a949f 0x2932528c5ed0c7e)) (q (w 0x18a42dd89c510ea 0x294e304853290eb 0xcc43454a558cd6 0x19b252bc94503de) (w 0xa6c150860d0b1a 0x1a3a150c30306b2 0x612346c68d0c02 0x210a016c02d0412)))) (q (q (q (w 0x12c4ea468f805e 0x68e0b181a29087 0x195a016c1610059 0x163c2e746578b26) (w 0xe761b6839c8b9f 0xdf2224c36f0891 0xdac1bf437d86d6 0x6960b181a486ff)) (q (w 0x6122d6c58d0b59 0x5840c1418582c2 0x61e0b081868307 0x229205ec2d70179) (w 0x16142cb42d782c2 0x6660ad81988b2f 0x16e21c8c3650721 0x161c2db45b98b0e))) (q (q (w 0x14962c485248b6f 0x5c20b7c15902dd 0x187447e417182b2 0x23f630e8992914b) (w 0x27924c9c61d14a9 0x79449749d5861a 0x22060a38880925f 0x28620f5c1eb1401)) (q (w 0x161c50149e58292 0x8ae11588409403 0x14d2420c61d13c5 0x1a74000453582b2) (w 0x634b80008d3b 0x77a34bc6c503bd 0x1b2c0ef46c58d8e 0x1b1e37783c083bf)))))))) (q (q (q (q (q (q (q (w 0xf02365c6f10781 0x1bdc1e046ef8dea 0xf0637c83c08de3 0x149237ac7130a49) (w 0x1ca435c45258e22 0x1a5e39486968d73 0x1ac2363c7290d8d 0x1cac00046b18e56)) (q (w 0x1b1639586c48003 0x1aca365c72b0d95 0x1c9c35e46b38e4e 0x1bae39386ea8d7b) (w 0x1bba0efc72103bd 0x1c3435646ef8e42 0x1bde38686fc8d5b 0x1a7237cc70d0e15))) (q (q (w 0x1c34378469d8e1a 0x1ade37486b68de3 0x1b5a361c6e90d85 0x1f6c00a46d78dd2) (w 0xf261e480148dd3 0x521b7c36f0029 0x1d6400a436b86d6 0x1c2e3ec80148dfb)) (q (w 0x521b0c3610029 0xdc400a436d86da 0xf161e2801486e3 0x521e7c3cf0029) (w 0x1f4400a470d8f0a 0x1c4e3d980148e23 0x52390c7e30029 0x1f2400a47278fce)))) (q (q (q (w 0x1cae3e980148e53 0x523acc7cd0029 0x1cdc00a47858f3a 0x4e00983d2802b) (w 0xf4a39bc75d07a5 0x3c1e940098012 0xf4e3b98736801f 0x2f2374c7730dd1)) (q (w 0x55c37e40bd82ca 0x1c2e3b8870a8dfb 0xdc21b0c75b06c1 0x57c37a437182ce) (w 0x14960af85248deb 0x1c42386c74d0e19 0x1d5438947118ed2 0x1c863bc87208e27))) (q (q (w 0x1ca2393c77d0e4d 0x1db439547298ec2 0x1cde3b287588e57 0x523acc7510f09) (w 0x187c4ea40158e5a 0x199c2ca85328e5b 0x3c00987de8eb7 0x17723aec81f0012)) (q (w 0xa723c2c59b085a 0x1e923cec17904fa 0x16ec2ef47b3870e 0xe2434c47c98aea) (w 0x1f3622f84630882 0x1a0228bc4270a2d 0xc414c47d18b5e 0x7ae0f5827b0fa7))))) (q (q (q (q (w 0xd64396822903de 0x23aa3ecc2a106be 0xa223edc43d0876 0x192c34547e39176) (w 0xc0c30f87d88fcf 0xc410581848fb3 0x19bc30682990536 0x7ac14d48bb8ce2)) (q (w 0x94c0f741eb84f6 0x15c054425384be 0x69c0b4802d0372 0x23ae06d869884bf) (w 0x22c24eac1910a91 0x2bc07f48b1898e 0x278e13d82da815f 0x280e1ad82530c9e))) (q (q (w 0x1934276844311f5 0x111407480c091f7 0x9f6069810304fa 0x1ddc40f82530e89) (w 0x29560a4873c9433 0x114c52cc0ef0555 0x1a0c41f85ed14b7 0x1a7a52ec5030a02)) (q (w 0x3ec06680c701be 0x31c07b4a5f81fa 0x16434f4a6181b6 0x297e5308a5f00be) (w 0x36c531c2790555 0x299e251845094cb 0x29a625184c70a0d 0x29ae31584f50fcd)))) (q (q (q (w 0xaaa536c62b0fcd 0x29c62298a6f8be6 0x1b72539c64f0cdd 0x4ca178c2f103be) (w 0xcbc5364a758102 0x1cca53cc4f514ef 0x6442a54a7b8286 0x13cc276875c94fb)) (q (w 0x3c009871294ff 0x1cc0544a818012 0x2a160c782ac9507 0x209c004800f0e4d) (w 0x2a262508452950f 0x282545c32f06b5 0x37c4754a8d80ea 0x2a3e255850a91d7))) (q (q (w 0x16142c586611041 0x1b6636c82ec9523 0x1b92549c0c70d31 0x2a56161832503be) (w 0x17d254bc58b0cbd 0x19143314a9984ee 0x5c434e86b49537 0x2a7e0c581b6953b)) (q (w 0x2a8607480eb0fbd 0x2a8e10b82190d01 0x2a961b3836308a1 0x296e2f685eb14b5) (w 0x29b2553ca5f0781 0x2aa643e85a10652 0x6d2555c2bf052d 0x2ab602c80fb007e)))))) (q (q (q (q (q (w 0x2972557c1451515 0xd6a558ca03062a 0x24645514ab3864e 0x1b4248cc217042a) (w 0x1bea55ac24d0d2e 0xc8415446c78d8e 0x6b415646fb84ee 0x17c42a541ad81f6)) (q (w 0x1b5e36b83c0956f 0x2ae610b8215055d 0x2a5a55dc2170551 0x5640da4a978b0a) (w 0x7d4333415982b6 0x5660348158957b 0x2a2a55fc2e11535 0x13d43e24ac18292))) (q (q (w 0x2b160b48aaa9587 0x6b2563c0410a95 0x1b4c13b800101be 0x20620d6c24d156a) (w 0x3f2564c68d0b76 0x2b3602f8acb819a 0x2aa630f83031551 0x2b3e1fe84010a8d)) (q (w 0x20b2563c03f158d 0x5245594ad189ea 0x2b4e3be88270e92 0x1bca56ac5bb0bc9) (w 0x16841934a939526 0xa7c306866e95af 0x162c2c3867e95b3 0x56c0ae88cc95b7)))) (q (q (q (w 0x1ef4438882495bb 0x12a41e04adf9042 0x187c56c4ae18946 0x2b8e2dd868c95b3) (w 0x2b62572c30f053d 0xb741a14ae7861e 0x2bae22780fc95d3 0x19fa576c0690769)) (q (w 0x2bbe266850907f6 0xdaa578c3190685 0x6440da4af3806a 0x2bde2d0818495eb) (w 0x2bba57cc0591349 0x21a445088110c7e 0x128c1878a5f0782 0x1f3c3b388090952))) (q (q (w 0x2bee407861f0942 0x280e3388ad71405 0x4ec3dc873d061e 0x203c57d8137027a) (w 0x202c3b484a10956 0x2bee00f81b495af 0x1a7435981711559 0x135a556c6cd0d92)) (q (w 0x16dc2fa86810876 0xaa416381910dea 0x1c9418b82770686 0x298452f8aad0e1e) (w 0x141c28583f9159a 0xa0c09e823f0486 0x135e3e787671012 0x1c4257ec41d0781))))) (q (q (q (q (w 0x2bfe0048013001e 0x108432285970cbd 0x2af2556c24d155a 0x2a2c4084abd83ee) (w 0x90448c898914aa 0x202c3b4823d0426 0x2ab655e8aac8483 0x6b41ad81f1064d)) (q (w 0x29a41e0842114aa 0x203c1818a771022 0x1da41418241155a 0x130c3dc88091016) (w 0x297c38d850b07f2 0x1f3c53080010da6 0x8f42838af90ece 0xdd436b41ad959a))) (q (q (w 0x7c41db8401049a 0x296c34088b10d06 0x1a418a832714ba 0x2a2c408824106b6) (w 0x6b409b813b0602 0x1f3c56b84d70f72 0x8f43b4880b1012 0x9062dd8690835b)) (q (w 0x2b1226bc189036d 0x1b5e07e81b90186 0x47252dc4190a11 0x5845794a5d828a) (w 0x1b5e0d386d694c3 0x1a4253bc7bf1501 0xb0c4b64a818c7e 0x1c7c2db496d8b6e)))) (q (q (q (w 0x2b162668682955b 0x1d2256bc2c30555 0x19243404af384d6 0x2c0e2e088e69603) (w 0xc34582c5a110f9 0x10ac0524b078c3e 0xe4c20a4b09810a 0x13cc042842b0b7a)) (q (w 0xb7403486d69617 0x1ee40d6813d0692 0xf5c1ed883c8daf 0x2934130835a907b) (w 0xc04586c32f028a 0x1da425585070986 0x18ac438880f161f 0x2c3e3158b0e9623))) (q (q (w 0x130c5878aa9101d 0x1da458884a10a0e 0x1c642cb4aa99016 0x2c460ff8b0f8de2) (w 0x142c464865f107a 0x20f63208a690956 0x1f3c404864115de 0x16da589caa91022)) (q (w 0x29545594b158e4a 0xf04254850b0842 0x7bc12a8a6914be 0x168431f864f15de) (w 0x202c3b486710cde 0xc0c3e787671012 0x16841084ab38c3e 0x97c1938b1780ea))))))) (q (q (q (q (q (q (w 0x1cf452a826b06b6 0x131c52f83c10842 0x142c283841707f2 0x203c1818ab30942) (w 0x1da455488111626 0x1f3c3b388091016 0xe4437586f284bf 0x131c1db83b506ea)) (q (w 0x25b2375c501099a 0x19fc341850507f6 0x6440c5818f0dd6 0x23240fc8069036e) (w 0x1a40dc86410956 0x25b4501880e92db 0x1d9c404880b0ed2 0xc0454588110f9e))) (q (q (w 0x4dc09d873d04d6 0x243884a0384be 0x203c558850494ab 0x280c250896d0dd6) (w 0x1a40db8191031e 0xc041358a8b1022 0x97c09b813b0e7a 0x20243b387cf0dae)) (q (w 0x6b60d687691016 0x6b212fc2e911d9 0x190c33141ad8ad6 0x6b60d687ea8daf) (w 0x1b32375c2e115e1 0xd1a4b6c23f0486 0x3c3944a03863e 0x297e3f880130012)))) (q (q (q (w 0x155a554c4fd076d 0x142a558c47b0c1e 0x120c23a4ab3883a 0x2c4e03483b695e3) (w 0x2aa258cc31b068d 0x18243484aa980d2 0x6b60d6880c9637 0x114258ec43708a1)) (q (w 0x12dc3ae4b1f8876 0x193c3394b21897e 0x2a8453f84729647 0x237e46f82aa964b) (w 0x2902593c3291499 0x290613082550652 0x141a594c41d154d 0xf6c32f4b2b8956))) (q (q (w 0x9ac0a4835a965b 0x2cc62d7867e965f 0x292599c38108e5 0x22a43ae4b3580e6) (w 0x2ce6327866c966f 0x29b4473823714ad 0xc7441b4b3b960e 0x23bc2d0866c967b)) (q (w 0x18242ac4b3f83de 0x2d062b985bb0d0e 0x27c34386090aad 0x2d062b98b410b76) (w 0x262c5a1c3331499 0x131c3784b458616 0x8fc58c4b47899a 0x133426386f29633))))) (q (q (q (q (w 0x2d2e2f688cc9693 0xd1a5a6c8eb01f5 0x10ec53341af835e 0x2d3e13b82a894cf) (w 0x2ca2559c4a91565 0x2ca645883b70832 0x2a1e4138013150d 0x7c43648acb1699)) (q (w 0xc7418b8811149a 0x20243b48627062a 0x6d2565c7cf0ece 0x1d9c34986af02e2) (w 0x2b3406f80db0f9e 0x2b2c15783470486 0xd1a565c2831632 0x3f4066869d12da))) (q (q (w 0x37c06d84ab157e 0x295258cc31d055e 0x2ac252ac80b001e 0x22a452a85bd0726) (w 0x2c6440788fb061e 0xc7415780d904fa 0x15a44038b411022 0x20243138acb0ac6)) (q (w 0x296a52ac7cf0ece 0xdd45a68aa71692 0x202459488b106f2 0x6bc18e87cf0ece) (w 0x2d04408831d035f 0x189c52a8191100e 0x295603487b9035a 0x238252dc4f51021)))) (q (q (q (w 0x296c18e81af0986 0x296e18788a8835f 0x29dc52d8b2b0f85 0x6bc26184ed09e6) (w 0x142a0d7c06914aa 0x9540f74a558842 0x58414c4aa784c2 0x5141af4ab182ca)) (q (w 0x7ac558880b154e 0x6bc1598301034e 0xca20d7c1ad0c36 0xe0423d4acb960e) (w 0x1ee2594c0d91633 0x9ac3a14b4d827a 0x2ac41af8a0b16a3 0x2d4e09d81370602))) (q (q (w 0x2d4a5aac3011561 0x186c0d78b4d0566 0xb408a41ad835a 0x41c08a41af853e) (w 0x237e18e88de969b 0x15742ab8233122d 0x1f4e3e9829a96a7 0x22824b4c96908e5)) (q (w 0x11141b74b578942 0x2d6e320867e96b3 0x25140f783310d11 0x24e25aec26304ae) (w 0x170c3444b5f8b82 0x95c04180a496c3 0x170c199868896c7 0x6b60d687ea96cb)))))) (q (q (q (q (q (w 0x18ca5aecb5d0bc9 0x2bdc14c4b678c46 0x1804303866d0fa6 0xebc1fe850895ef) (w 0xba41a44b698832 0x2db61d280fa96d7 0x271412e825103dd 0xe141d749c58bc2)) (q (w 0x2dc6567850896df 0xaa24e2c5bb1389 0xab25b9c31b032a 0x1b2434e88eb032e) (w 0xfdc2a34b758d9a 0x2dc65b88b7787f6 0x17d24e2c5751389 0x91c1a44b7984de))) (q (q (w 0x2dee2758470848f 0x15625bec5af0a91 0x19dc2ab85518aa2 0xb9c3304b7f8c46) (w 0x2e0e206839c9703 0x26fa5c2c5790f15 0x8d404649bf8276 0xa8211ac12f025a)) (q (w 0x166433542a18c3e 0x19345c4c61d170f 0x18a42dd8a409717 0x2e3e2cd852e971b) (w 0x21f25c8c0090e19 0x170c52383570ba6 0x16843384b93934e 0x2e5e2558794972b)))) (q (q (q (w 0x11dc23a840b0739 0x2e42222c627088a 0xd625c8c013001e 0x1e325ccc9ff0652) (w 0x28b42984b9b8aca 0x2e7e03a80a8973b 0x14b2502ca05105d 0x15625d0c59d02fe)) (q (w 0x14b204fc557013e 0x10e44174ba38a4e 0x15bc293894a905f 0x2e9e069870c974b) (w 0x27825c9cacb1725 0x2eae3118ba98c32 0x18942b78527013d 0x18942b78634975b))) (q (q (w 0x166443289e0975f 0x1acc37948658c32 0x1a3411689f893c3 0x25240a2832f06b2) (w 0x2ece31187e69763 0x2e9a5dac0d51469 0x13142834ba781aa 0x2af41a44bb7894a)) (q (w 0x12342294bb985d2 0x574154448d890e 0x19439a4bbb82b6 0xd9420b84330762) (w 0xd94147473586c6 0x33c22a4bbd86ce 0x2f061b18367177f 0x2f0e33885990f9d))))) (q (q (q (q (w 0x1472110c2b10441 0x1f2c0a984e30e6a 0xc045e187e10956 0x2ef43e38aa50942) (w 0x18525e1cbc10f36 0xab25e2c6190a4e 0x12ac5524bc78322 0x2f2e09e80f69793)) (q (w 0xa7a5e6c5c30d19 0x10cc28e4bcf82f2 0x906314824097a3 0x28aa5e9c08b0265) (w 0xb1c54c4a2b8c52 0x17d25eac36906ce 0xda41b38bd784e2 0xd9c1b2846097b3))) (q (q (w 0x271631489c497b7 0x17045eec4e50d19 0x288630e8a2097bf 0xd945f0c56b0765) (w 0x82c0c14be386c6 0x2f9e184867097cb 0x2fa60bc82b1052d 0x2f4a5f1c06917c5)) (q (w 0x13a43464bd389ce 0x170427b868c97d7 0x192c183866c97db 0x14725f7c5a70c3a) (w 0x51c39a8aa50942 0x1cd65de87c709c6 0x24645ea81f505e1 0x2d925eac3470686)))) (q (q (q (w 0xc741a04bf18c96 0x2fd603280fc97e7 0x11da5fbc4290a3d 0x213a5fcc4750816) (w 0xacc14d4bfb819e 0x2ffe312863297fb 0x18ca600c31d0685 0x30163128c038ae6)) (q (w 0x1472603c56f17fd 0x15e43194c0982a6 0x11c402884749817 0x3ac1ca8472981b) (w 0x3046454837c981f 0x304e32087d11759 0x18ca60ac0eb08f5 0x148260bc62708fa))) (q (q (w 0x18945a04c19885a 0x306e0a3851a9683 0x17ec60ec5bb16fd 0x3086149852c983f) (w 0x2ff2611c6011179 0x38c1554bfd8c36 0x309e07180fa984b 0x11ea614c4cb1679)) (q (w 0xb744544c2b872a 0x1f543ab8bd4985b 0x182c6064757863a 0x67c51947d58c02) (w 0x175c1ad4bd58732 0x30c61808be8985f 0x30ce0a98301022d 0x3f261ac2670bcd))))))))) (q (q (q (q (q (q (q (q (w 0x166459c4c3780c6 0x30e611485e29673 0x22d261dc5270a61 0x101c34648b589b2) (w 0x15fc31d4c3d880a 0x310618e82aa987f 0x3032621c14d0571 0x12d424f4c458886)) (q (w 0x3126255891c988f 0x10c4625c0770151 0x186c1598634989b 0x3146187888c989f) (w 0x314e325830f1441 0x1284187886f0fc9 0x1f8409e8aa50eae 0x1e6c39a87cb1792))) (q (q (w 0x2f0c3d847359782 0x101c2ef47358e6a 0x18ac5f847578bce 0x31560b4852e9787) (w 0x160262bc5c50bbd 0x17042f24c59834e 0x317648b855898b7 0x251a62fc4ab08a1)) (q (w 0x110c23a49478886 0x318e2ce852e98c3 0x2e1a43bc61d10ed 0x18d25c3c61d0c96) (w 0x307c31a4c658c2e 0x319e2b98c64983f 0x2c0a634c4a10ce5 0x15942a34b0389ca)))) (q (q (q (w 0x31b62ce852c98d7 0x2d7a637c2e70685 0xab25afc3c3084e 0xcc44f14c7190b2) (w 0x7bc4a2898b13c7 0x2d62639c26304ae 0x18b423984750732 0xc5c05588ec96b3)) (q (w 0x23b61548b73055a 0x31d60bc827b0531 0x177a442c24f1109 0x19c448085bf04a2) (w 0x31e6314855698ef 0x15642ad862d0735 0xf8424383c098f7 0x16ec314855e98fb))) (q (q (w 0xc84191889098ff 0x320e01a81829903 0x1824296894b040e 0x32162cc888d0cd6) (w 0x2c8a545c14d1515 0x1a7a591c1ef1202 0x263a643c0c901a2 0x2d44e54c898956)) (q (w 0x12cc22188b49397 0x38c42c82aa916b 0x83416681ee9917 0x2dea646c66f0cd6) (w 0x14ca5bdc62b0886 0x10c23045a98b52 0xab2647c0e7055a 0x132c41c4c9181c6))))) (q (q (q (q (w 0x32562b98c4e9927 0x114264bc1590e95 0x21ec22f4c9998d2 0x326e2cf887c90f7) (w 0x327631584e10fcd 0x18d264fc14d0441 0x38c41c4ca18afe 0x5740ad8c909947)) (q (w 0x32960bf88fc9923 0x269a653c5790359 0x32ae2dd8ca98c52 0x305a656c3df075d) (w 0x32c630d8caf8ae6 0x3643bd83811461 0x56c15688cd0a96 0x18cc2b1815f02ba))) (q (q (w 0x186c23e8cb10ed6 0x28c615987530c4e 0x1d2c2b482b5192d 0x16ec3bd4c97856a) (w 0x325c3b58bad15ba 0x1d4c5188763035a 0x116415a82b30e96 0x325e1f5837c9463)) (q (w 0x1a44658c60b08f5 0x15fc653874a9967 0x189c22c861b0c6a 0x22543b14ca79462) (w 0x1d8e30d8a31194e 0x1d7a518c0e31925 0x217a3b1c7631922 0x2c642a74ca78956)))) (q (q (q (w 0x2b8a2a7c5af0c16 0xc54648875f09ea 0x2c6656e877b1776 0x56c346854f0d15) (w 0x1d7c27a862b02be 0x3645dd83151922 0x1dec0ae815b055a 0x2c643b5415b95ba)) (q (w 0x166c1be415b82b6 0x262463a81ee82bb 0x14b40ce859d02bf 0x149c15881790396) (w 0x1d9c3a582670c42 0x1dbc0ab85630ad6 0x56c3a987630eea 0x72c0ce815e8a9f))) (q (q (w 0x1dbc0ab82670b3a 0x14b40ad87530562 0x15c4293862102f2 0x1d9c2a781590e96) (w 0x153e06c847a82bf 0x1d7e2ad840318f5 0xac431082f318e9 0x1bf409b88b685e7)) (q (w 0x15c061802501fa 0x28b451286fc8ef7 0x74402386210f3a 0xbcc442857b0396) (w 0x1d4c158876f02ae 0x1dea3cec17902b6 0x1e7401286fd016a 0x11c0d2822f0462)))))) (q (q (q (q (q (w 0x22142bd81d10396 0x55c158817905e6 0x57c0ad87530ede 0x1d2c2b3815882af) (w 0x1dac3b1877502ae 0x26220abc76702be 0x5665cc89ff13ce 0xe6a0adc8db0b71)) (q (w 0xbce2ac815f881a 0x1d3a37ec17b0a5d 0x114a0abc157133a 0x12f4337474b8956) (w 0x1d4e2e18a468e9f 0x14223b1c4050a41 0x15cc60f4767882e 0x1dbe09e83488ed7))) (q (q (w 0x234a3bac5731839 0x101c2e7477b8956 0xdf23cec5df0bce 0x14ac25f88b7806a) (w 0x267630e86710a5a 0x279e2cf842d0bcd 0x22a256ec3091441 0x18fc3454b198612)) (q (w 0x41c32b86149733 0x2f616c80bd0caf 0x1bd2292c3690a49 0x185c43e436986d2) (w 0x1dae314876a8deb 0x27a560c26b1581 0x188c345409f8c4a 0x2ce630e8b389777)))) (q (q (q (w 0x31f25e2c6251789 0x188463a4c1d8b0a 0x2e0058444983f 0x2bda222c3cd16bd) (w 0x187c45d4af78bee 0x2d7e30c8c849177 0x31da59fc61f167d 0x180c2af4c758aea)) (q (w 0x15e45af455b8ab6 0x2cee3158b3a8abf 0x4625afc61f1725 0x31425c9c3e907da) (w 0x15ac5cd4c51897a 0x31de1b485f49737 0xe1c07282a30d3e 0x117422f88370712))) (q (q (w 0x10e41bc81570e6a 0x179a63ec43908a2 0x2a243354c8584c6 0x2c1c5f88a569923) (w 0x130c26587c50c46 0x47265ac7bf0eaa 0x2282016c02d028e 0x328a450c64d096e)) (q (w 0x22343dc4cb7996a 0x31962bf8c649973 0x1ee265cc30f1971 0x32dc3da4cbb8af2) (w 0x185c65d86350c4e 0x2884304852c9977 0x2884304899c997b 0x1e0418781ad0b32))))) (q (q (q (q (w 0x12f43db8cbb056a 0x12f43db8cb71972 0x32d4417499d9972 0x15cc2bc87bb035a) (w 0x32ec15a8781133a 0x267665c84bd0f6e 0x266265ac3eb0ce1 0x1a407c4cb7870e)) (q (w 0xfa445b4cb981c6 0x2194295852d1977 0x3742304cbf8b32 0x330e1c38cc18882) (w 0xaa2662c4810a35 0x1522663c2c3058a 0x86410b89839306 0x332e1c385469993))) (q (q (w 0x902666c0e301f1 0x202c57f4ccf8c96 0x1684186867095ff 0x334606e845e861b) (w 0x334e365870509a9 0xab266ac7e5104a 0x114266bc0e504f2 0x97a66cc4af12de)) (q (w 0x114c22886630042 0x7cc0b8425f82ae 0x3376357817099b7 0x33406780c71539) (w 0x6dc0da80f903e6 0x31c254ec15700d2 0x17243484cdf81c6 0x24009801499c3)))) (q (q (q (w 0x146a671c743001e 0x12ac28247638ec6 0x339e25e867299cb 0x33a631584e108f5) (w 0x33ae21684bb0a39 0x198a676c32f13f5 0x4e41234cef85d2 0x1140248472848f)) (q (w 0x33ce42a868099e3 0x55c26784d11121 0x33de139867499eb 0x33e628483d90a0d) (w 0x1a4a500c1571401 0x55c000469382ae 0x1f6e0ab87da8003 0x1a6234fc1570d3d))) (q (q (w 0x55c34e469982ae 0x1b360ab86cc8d3b 0x1b22367c1570d9d 0x55c34b46c982ae) (w 0x1b160ab86c48d2f 0x1f320efc15703bd 0x55c44847cd82ae 0x25b60ab896c9123)) (q (w 0xbc255ac1571569 0x55c54942f182ae 0x2a560ab8a949527 0x2dd2475c15711d5) (w 0x55c4764b7582ae 0x32060ab8c8091db 0x6620abc157190d 0x1b32643c69d0d82))))))) (q (q (q (q (q (q (w 0x108c3a34cfb8d3a 0x5bc34e86b499fb 0x340623e887899ff 0x340e31186251035) (w 0x4c004800f0e6d 0x1a7c1e04d058ffe 0xd2418b896c9a0f 0x17c42a44d098686)) (q (w 0xc8c47f4d0b855a 0xfa465a4d0d832a 0x1d4e3a989a6996b 0x343e0e780270395) (w 0x3446107820d0239 0x156c4bac16312e9 0xa2400f8cfe9a27 0x87c47f4d15850e))) (q (q (w 0x129c64088911496 0x345e17582e3095e 0x346626484c50de5 0x341a68dc2190b6d) (w 0x189464a4d1d86ea 0x30961388c24992b 0x11541b98ba51015 0x347e21c858d019e)) (q (w 0x16442c78573013d 0x11f468f87f09a43 0x32543d48d210ffe 0x2d42503c34d140e) (w 0x99c3c84b5180ce 0x164c30e866c9a3f 0x135c2ac4d218b1a 0x14b226bc5910b1e)))) (q (q (q (w 0x17dc691c52b116e 0x1e442b5806709ae 0x8f4671856d04ce 0x16341e883cd078e) (w 0x202c503881f0b22 0x16341e38d2289af 0x9ac26b4a078b22 0x348e2b58d1e89af)) (q (w 0x1562692c3151849 0x14c2ab4d278ada 0x16442c78d298ab2 0x30561cc8c149a57) (w 0x34b62fb86070fa5 0x31f2697c1910551 0x6da63ec6410996 0x9c46974d318322))) (q (q (w 0x34ce50086809a5f 0xf1c2c7826b12b1 0x347a4acc58d079a 0x348457f4d1f8ace) (w 0x34861e883cd078e 0x8f40c88b51036d 0x99c3c884d7102a 0x135e26b88151a3e)) (q (w 0x281e30c8579140d 0x135c40f8b519016 0x8f40338d3089af 0xf341358ce30f22) (w 0x207c68f83c707a2 0x33c07c4067940e 0x19e033880a940f 0x2312671c67d055d))))) (q (q (q (q (w 0x99c0334d1f85c6 0x34d64a0863a80cf 0x34de03385731029 0xe6c3ff847d1a69) (w 0x15642ab8d2b013e 0x16441e6858f1a6e 0x34ae03388150c4a 0x242a69ac6290d11)) (q (w 0x7a448b8265011a 0x4ca046c4d7079a 0x534046804b009e 0xe042ad408d8986) (w 0x19413287429217 0x348c57683b50f22 0x31c2691cd2b103e 0x18b43f880e3011a))) (q (q (w 0x16442ad85570312 0x163c26b8067102a 0x2574691408d92b2 0x2341c0858f0b1a) (w 0x135e0a68132811b 0xf341e3856d15fd 0x19c40a895987a2 0x1b3c58a4067811a)) (q (w 0x2576019837c811b 0x14aa691c1690a59 0x245a695c52d1906 0x10cc2ee4d37809e) (w 0x163c04f87ff1a73 0x240a69dc5910b1a 0x34e269ec051009a 0x9b469cc58d0b1e)))) (q (q (q (w 0x34fe03381e903ca 0x23ca6a0c56b12e5 0x245c27c804f0096 0x156c63c862d066a) (w 0xf340f6858f0aae 0x9b469f859107a2 0x12e03381e903ca 0x132c1e8c0e311bd)) (q (w 0x209c3df8d3f0ffe 0xe6462e44f980ce 0x163c27c87f10c5a 0x12e025859103d2) (w 0x18a42ac81891a81 0x163c69d881f0096 0x9b43c8823d0b22 0x25640f4806703ca))) (q (q (w 0x14b227cc5750097 0x7b40f4880b10fe 0xd1a43fc5910b1a 0x253441348df827a) (w 0x19c3df87ff047a 0x31762d582a891e7 0x18a4348831511bd 0x163c2c987ff11e6)) (q (w 0x23ce03387bf047a 0xa5c06a80d30dd1 0x1a4418a834105ba 0x8f42c785930c52) (w 0x6fc0cf80670f7e 0xdb2374c04b0376 0x4bc2ab80b701aa 0x36414b82990bee)))))) (q (q (q (q (q (w 0xabc16e826f026e 0xc745f988cd068e 0x6ec3748827066a 0x163c0c4819f037e) (w 0x16440f681e90ee6 0x19c3df804b047a 0x38c537828e816f 0x209c3f8831d0377)) (q (w 0x156c314862d0702 0x16442c780b70ab2 0x339a05bc0670f7e 0x62441185590bee) (w 0xd0447f82dd05ce 0x16442c6858f0b26 0x1ba603387bf047a 0xc7441386290d21))) (q (q (w 0x1dce2c78593062a 0x23cc05b86e90f51 0x15d403387bf0ee6 0xc7444f40b78096) (w 0x13e42ac8629104e 0x163c02983990fe2 0x130c03387bf0b22 0x2da374c381016e)) (q (w 0x2384413477389ea 0x19c3df8773113f 0x15640c480b70986 0x13e4316858f0b22) (w 0x1ba61e686e90736 0x13e62c784f90ab5 0x6240e08c79113d 0x1efc2c8858f09f2)))) (q (q (q (w 0x2dc261804b00ce 0x5a447b404b8dd2 0x474134868e816f 0x263c3f184a10186) (w 0x18741b988230626 0x4dc05b852d0a5e 0x16340f681e50692 0x19c3df823d0b22)) (q (w 0x12844bb40b78506 0x1874295867306e6 0x2dc16e82e71046 0x1efc2c8858d0b26) (w 0x12f433840b780ce 0x2de05b880a8383 0x1ea4405862110fd 0x4f441840b7816e))) (q (q (w 0xc4e173834083db 0x1774219894d0ffd 0x1efc11e858d0b1e 0x7a403381e504da) (w 0x1a469844f9816e 0x159c374c23d0d1f 0x64455b88cc8ee7 0x1a3e2b3868e90ff)) (q (w 0x1e4244fc3871409 0x2dc02588150ee6 0xe3c0738a1c8ee7 0x130c20b893291e7) (w 0x207c31186870bba 0x209c69c87ff0ee6 0x79405b826d09f2 0x16340f4858f0b26))))) (q (q (q (q (w 0x1fc2033c0670f7e 0x1a3431584c3105e 0x1acc36440b78d12 0x190c253865e83cb) (w 0x9b62bd806683d3 0x12e02586e91029 0x163c27cc31517d5 0x64455b82a88dd3)) (q (w 0x9b402587908ee7 0x12e40580670ac6 0x19e2fb86070531 0x1c92136c0690371) (w 0x5a414347f18d9e 0x253614283489267 0x2dd2502c6410cc1 0xb9c47b4a1d96e6))) (q (q (w 0x2ade21c845094df 0xd025f9c0cf0fc5 0x10dc2294ce785ba 0x34ee026839c9a73) (w 0x163c2c9832f1a69 0x164c19780b69a7f 0x2de69f88150b1e 0x163c02589590bbd)) (q (w 0x18447549598b1a 0x32c0628b749a7f 0x35162bd880a9a87 0x16342c78d478bbe) (w 0x29940004d498096 0x8c55a86d30642 0xe2c0f98cc9049a 0x2bb40db81b5076e)))) (q (q (q (w 0x35243c8819100d2 0xf341e38435011e 0x178c20b87d70b06 0x12c2ef8563102a) (w 0x2dc413858d0b1e 0x5a4299424d8f7e 0x16040c88621036a 0x20542c88d490f22)) (q (w 0x105c5a883b706e6 0x158c219874300ca 0x16342c785e30bbe 0x23ac36443c78096) (w 0x914190816d079b 0x34bc0da82ad1992 0x15ec3c881911a62 0xf1c3d482711016))) (q (q (w 0x2dc41387d70b06 0x19440a85df0ac6 0x163c2f184330e86 0x2564126804b0b1a) (w 0x36c07b40b78f7e 0xf1e1398286849b 0x19fa21ac6fb1569 0x2c7a2c0c4cd0b62)) (q (w 0x2ac67d4591894e 0xba4021831f003e 0x6e437580fb01fa 0x4e41a48973068e) (w 0x10cc57687430492 0x15ac3eb8583082e 0x1b4e0348b51103e 0x109237dc6970e29)))))))) (q (q (q (q (q (q (q (w 0x10cc3a146c78d8e 0x1ea609e81390ffe 0x209c12486e9068d 0x1ea421986d30e86) (w 0x12c2c6858f0bc6 0x12b41fe86f28da7 0x1ffc2858509094a 0x2ac01086990da6)) (q (w 0xedc07d80fd0082 0x1f5c2c18aed00d2 0x1ea420b85df0ac6 0x12c2c6858f0bc6) (w 0x1b4c6a287908da7 0x16342c7804b0bbe 0xf7428546d3816e 0xbc23dfc41d076e))) (q (q (w 0xb0c0fc831f050a 0xd241a380fd0372 0x3482142c2490b06 0xa1441386e9068a) (w 0x10cc3a180690492 0x158c3c886d31046 0x178c05b87a90bbe 0xa16025858d0b1e)) (q (w 0x142c2508b891015 0x105c3d482850ffe 0x16342c785930bc6 0x1b4c41180b70096) (w 0xa1647580f6816f 0x16342c78d47016d 0xc64580404b8096 0x1b240c78698816f)))) (q (q (q (w 0x190c243865e868b 0x374070869e8b07 0x1914171866081bb 0x163e31085328b1b) (w 0x31ba2c9c373115d 0x23ac15546d3827a 0xf401d89b08dd3 0x1b1435d474381c6)) (q (w 0xc6436647918332 0x210c0994319863e 0x1f5e21c8cd88f53 0xaba3ffc4bd17cd) (w 0x17a42a4480b8312 0x207e2568a54902b 0x208e1a081a911fd 0xa1a413c19711e5))) (q (q (w 0x9c41a088ff0352 0x23ce1bc84568353 0x221a4acc0d10d31 0x10c0db4a5582d2) (w 0x121c58f4ab5807a 0x2d46187874e963f 0x17d2573c4bd15cd 0xffc5ad448b8916)) (q (w 0x22a42738b909a43 0x51c18788a1198a 0x1c042584b918096 0x34c06047018dde) (w 0x351e2748bd09a8b 0x37434f8ab508c1 0x1b5e25386d6956b 0x352625a84bb14ed))))) (q (q (q (q (w 0x132407b80dd15c1 0x352e21c845309fe 0x6d26a6c3151495 0x38402c84610086) (w 0x354637083249a9f 0x354e0a984bd1989 0x2c32667c32f199d 0x20126aac7970c52)) (q (w 0x19826abc81118a2 0xf5c2854d598c8a 0x353a6adcae108a2 0x1adc55a869f19b6) (w 0x353e1ec8b12956b 0x1a026aeccb9089e 0x161c3de8d5f863a 0x13546ae83c10b16))) (q (q (w 0x2ad4387846107fa 0x33406380e317b6 0x121c21c82831972 0x32e42278aa91946) (w 0xdd41e04aa99946 0x35863de84cf1abb 0x158414d85c91315 0x18a42fa818904de)) (q (w 0x1eec1b48a9d0a4e 0x1f1424783870712 0x188415f8d6109aa 0x30c31787b90eaa) (w 0x328c23083fd0702 0x38c5ed8ab50e1e 0xa0c65c80cd018e 0x12c21c8aa908a2)))) (q (q (q (w 0x33cc2c38d5c9ac3 0xff45ed84cf063a 0x203a6b1c43908c2 0xa74332861f0c42) (w 0x6e40b481fd03f2 0x9bc13b86cd12da 0x1a7454e85f50316 0x1a41c3838906d2)) (q (w 0x358c26a83bf091e 0x30c3178d61057e 0x1c3c651846107fa 0x31c0718bdb156a) (w 0x11441418cb9019a 0x35726b0c4391552 0x2ad423083fd0f7a 0x33406380e317b6))) (q (q (w 0x2aa422882831972 0x358465184c50872 0x2aa409e89b29553 0x1982554c0e31ac2) (w 0x162c0ee81d705da 0x1b7c38183c10962 0xe24589869d07b2 0xff42278487183a)) (q (w 0x31c5ed8ab508c2 0xcdc21c8283019a 0x253c62888208963 0xf042c288090ffa) (w 0x7ec04a4703899e 0x9dc36682450372 0x13541df848f0bea 0x5040c5807f0e06)))))) (q (q (q (q (q (w 0x1a7454e86a30d56 0xe2407d83690002 0x1a41c38375073e 0x11841fe84b108a2) (w 0x31c5ed8ab50e1e 0xcdc21c8283019a 0x6d466d81b680ff 0x2b842558ade812b)) (q (w 0xc0456041fb8942 0xf0409d88250e82 0x1144034837501f6 0x1fc26584c503f6) (w 0xff455a8aa9066e 0x31c0718bdb08c2 0x10e46518cb9019a 0xe8c07c407f8506))) (q (q (w 0x7407e41fb88c2 0x11542298d4b09fe 0x38c0fd43bf8872 0x1152258c43908aa) (w 0x1e520fdc43903f6 0x160a351c4af1722 0x97a3a0ccef0b2e 0xc3c4c587950426)) (q (w 0x17d413782770536 0x1a7c29283c1091e 0xafc1c383890d3a 0x1e3c3c184390c5e) (w 0xff43c586210e9a 0x20e41ba804b0f02 0x30c227843908c2 0x38c25880c7019a)))) (q (q (q (w 0x230c26a425f80fe 0xf04384869f0086 0xff43c787830dde 0x1a8c243878108c2) (w 0x1e2412f84510942 0x31c06684590c5e 0x10e407188390962 0x356c1e0425f80fe)) (q (w 0x3ec01e869f0d47 0x1e0412f813d098a 0x31c066878f0f06 0x10e423083fd0962) (w 0x97e03f80e31072 0x1e3434f87031aa9 0x1e0c22783870712 0x130c06380cd0e9a))) (q (q (w 0x20e421c846107fa 0x12c412f830101c6 0x60438646ef80fe 0x323c137829f0206) (w 0x30cc1e0869f006e 0x1bbc22884a1090e 0x31c066878f0f06 0x20e421c846107fa)) (q (w 0x12c4061830101c6 0x1e2412f878b0c42 0x3312377c37500fe 0x54c37784510942) (w 0x10e422c862f0f12 0x97c07188390986 0xe2434c46ef80fe 0x74c19247039a32))))) (q (q (q (q (w 0x1a7437086df05da 0x215464787098002 0x1f5c33385ed0c8a 0x11441ef8c530f2a) (w 0x270c26587030952 0x118412f83370dde 0x33406380e31072 0x1e0c3c7878b0962)) (q (w 0x10e422c828300fe 0x162c5c087bc80ff 0x77c36e425f8b0a 0x4c3ac41df85de) (w 0x1b76184835a85df 0x1bbe58683051499 0x19aa381cbd10e61 0x230e3d7864b10ba))) (q (q (w 0x358c1e08d4f08a1 0xa3c1fe80e3099e 0x51c6624a9d8872 0x2b7e3d084c31553) (w 0x12f430e8a9d1185 0x1e8c3d087a70f5a 0x31c067879b156a 0x1f5c1e048c38872)) (q (w 0x2a7626784d10c82 0xeec243848f0e81 0x31c0678ab50e36 0xfe457647418872) (w 0x1d0426a8b0d87fa 0x1e644618a9d0e1e 0x1e9c21c80c7156a 0x33c03f8ca30f36)))) (q (q (q (w 0x3c17747418962 0xf9461e82ef8012 0x1ebc240851f15be 0x130c22c8485099e) (w 0x230e02587a102a6 0x1e9c3cd8b0d0781 0x2b7c1dc84d495bf 0x1ebc197870f1186)) (q (w 0x1d046a987ad153a 0x1e6c3d387a1156a 0x116425880cf018e 0x130c317807f0872) (w 0x17c66647419946 0x142a3a0c741019a 0xaf41ac48c3827a 0x2b7e19781450612))) (q (q (w 0xb7409d8ac10e61 0x2b7c3d686670a16 0xf5c1ef88c30f32 0x2ad41e08ae108a2) (w 0x1ebc1df80cd018e 0x132421c879b0f4e 0x18bc65184c50996 0x2fea55ac74100fe)) (q (w 0x2ad4067845309fe 0x1d0621c87411946 0x1dfc55ac0cf0961 0x269a03fc07f0e82) (w 0x2b7e31485c90666 0x18a42dd84e911cd 0x1ebc5c387a2961b 0xb846ac4b918f5a))))))) (q (q (q (q (q (q (w 0xde41c18d0697b7 0x3076181835e97f7 0x6e257dc01915f5 0x17d2619c019003e) (w 0xa326a5c58b0b12 0x6e26a7c16b05ca 0x5ac29a4d5583ee 0xb0c341453584e2)) (q (w 0x149c63c4d598c92 0x28da6adc56d0b76 0x1bc42924a378c3a 0x12bc25386f29abb) (w 0x358e25e87f89ac3 0xf1a6b2c4bd0f6d 0x5b444343c785c6 0x18a46764d6781a2))) (q (q (w 0x2b7656e87a29ad3 0x264a6b5c3031441 0x223416e886d90da 0xe245fd49938b32) (w 0x16645f34bfb86ea 0x2ce07280b29adb 0x165a6b7c5bb1a69 0x35ce3338d7187be)) (q (w 0x18a429385bb1a4d 0x35d60c8854c9a4f 0x12cc25c8b0305dd 0x12c3d087af1722) (w 0x2e46304852a85df 0x298a6bbc56d0a55 0x349c3d24a6381ca 0x20626bcc7a30f5e)))) (q (q (q (w 0x35ee0c481911a4e 0x16bc2f888d70d19 0x235e0c88d750a96 0x18746bac5271aed) (w 0x35de3d187a510ba 0x7ba194c04b0651 0x12c19341ef8096 0x25260258948864f)) (q (w 0x24024afc04b12bd 0x12c4c549018096 0x262602589889317 0x21024fcc04b13f1) (w 0x12c44048418096 0x24e602589389103 0x21d2505c04b1415 0x12c16b48758096))) (q (q (w 0x279602589e485af 0x291a521c04b1485 0x12c4774a478096 0x295e0258a5691df) (w 0x1f62004c04b0011 0x12c12947d98096 0x3e025800e84a7 0x2cea009c04b0025)) (q (w 0x12c5204b3b8096 0x2cfe0258b3e9483 0x2d12593c04b164d 0x12c5af4b458096) (w 0x271602589c496bf 0x2d72553c04b154d 0x12c0ac4b5d8096 0x2b2e0258aca82b3))))) (q (q (q (q (w 0x2ec25c6c04b1719 0x12c6464bb18096 0x22160258884991b 0x31ca63ac04b18e9) (w 0x12c5914c738096 0x344e0258d129647 0x1d4a4bac04b12e9 0x333c3d2404b8096)) (q (w 0x20823a9c7990f5e 0x349c3b64ccf952e 0x1db60b187690efa 0x1fea6bec1ff0b2d) (w 0x191454c4d7f9a4e 0x36061808a0a9533 0x1b326c1c0090eb1 0x86c5254d858636))) (q (q (w 0x1a5c36c4d87843e 0x362618083588db3 0x1eb26c5cc8119a5 0x52c5e847538ea6) (w 0x363e00987209b1b 0x24009800f0e55 0x1d060d387409b23 0x29ea6c9c6090d0d)) (q (w 0x170c4c44a7b828a 0xac41978d889b2b 0xac46c04d97828e 0x65c2a64d81829a) (w 0xc0464f4d99871e 0x366e2ba8c7e993f 0x367665387e1077d 0x1eba6cfc92b0f31)))) (q (q (q (w 0x9c46474da19256 0xff41fc83ae9b47 0x36566ca83569b4b 0xd741af82ff0651) (w 0x262419483589b4f 0x369e6d3824f04b2 0x5e42bd86211739 0x1da40a28da6973b)) (q (w 0x10e462f8373173a 0x369e061807f0562 0x30c6d38c31101d 0x2e726cecd9d00fe) (w 0x317c65383730186 0x10e46ce882d1022 0x1fe25cec07f0562 0x1fc6cb80c31862))) (q (q (w 0x30c618881098bf 0x114c5ce807f18be 0x170c4fc4b9d8872 0xcbc133868d155e) (w 0x130c06787511863 0x2e7421c8da100fe 0x317e0078d82973b 0x5d46364ca78026)) (q (w 0x2e742294c6d8af6 0x5d46314b9d8872 0xb743ad4c638af6 0xa7c16e86648eb7) (w 0x180c308859514a2 0x5e42bd85310a5e 0x38c22883730c42 0x1f143e184c30186)))))) (q (q (q (q (q (w 0x10e46cf87410f02 0x10e42298b9d0f72 0x11445fd84608ccb 0x1cd421c8a5181c6) (w 0x10e42628453018e 0x187c5aa82a0973b 0xa843a88bb08543 0x1e82150c0c3028a)) (q (w 0xac41504bb19aa6 0x130c31784591762 0x2e7442f80cf00fe 0x22141aa42a18cca) (w 0x9ec0a28b9d864e 0x30c14b829b02e6 0x1f941df82b10efa 0x360c6a988049b07))) (q (q (w 0xa846d0861f0606 0x130c317843908b2 0x2262150c07f0cca 0x187c1818ab11596) (w 0x24009870c9133 0x360e3d883be9597 0x13146c180c714a1 0x1eda528c4390f62)) (q (w 0x10e46cf8a51117a 0x199415087c50c96 0x19965b28a568543 0x23bc528c3331799) (w 0x360e19981ee979b 0x1a42441c5f71105 0x224e306827b1126 0xd1c34c80e71571)))) (q (q (q (w 0x1b326cbc31b14c6 0x14ba6cecabf1772 0x198c2ca85ed1266 0x365e6cb8d9c9267) (w 0x21526cec2e70ccd 0x367e3eb86670676 0x3ec34f803d08c1 0x10e409e80c701ba)) (q (w 0x2a9426284c90782 0x2a9621c84510042 0x10e422883df1b3d 0x36862f682869b3f) (w 0x114455283d71185 0xa84552c85f0872 0x11841d184509b4f 0x1b3c1b443a38872))) (q (q (w 0x335c2fa831b0a86 0x365a056c0ad14c6 0x13546cf87070df2 0xeec1dc802101c6) (w 0xa3a1dcc43908a2 0x367e21c8d9787fa 0x10c34c87170b2d 0xe8c07d833b055e)) (q (w 0x33bc0718461015a 0x334c24785830dae 0x8439a8da71b3e 0x2afc42f843908a2) (w 0x369c15083b90542 0x30ea056c85f0e6a 0xe1c40c83a38ae2 0xdcc40781790c42))))) (q (q (q (q (w 0x1d043ca828f08a2 0x363a1dcc439015a 0x66261dc009001e 0xb943664d8f8a86) (w 0x33c3d64d9f85be 0xee422980ad1b4f 0x33c3d040ad8872 0x36866d086628773)) (q (w 0x36a62bd85990a5d 0xa7c34e852516f1 0x5e41878389070e 0x123c45e861f0ff2) (w 0x2fec21c828f0c96 0x2a9439a80ad051e 0x114c06380210186 0x149621c82a108a2))) (q (q (w 0xc6c3608a230331 0x323c15582ad0d3a 0x5e4187829f04de 0x1cd430f881101c6) (w 0x30c01080c70a4a 0x1d0421c845308a2 0x149603f80ad0542 0xa72360c38908c1)) (q (w 0x1a3245ec16502c2 0x11645544b798666 0x12f4554c4c30c5e 0x33c3d14bfb8772) (w 0x114c5528bfa991f 0x2b421c82a10a4a 0x18a41998ce0815b 0x14962d7868c8543)))) (q (q (q (w 0x2a4a360c0e70d81 0x2a9606680fb0e86 0x13fc243873501c6 0x2fee05684c90952) (w 0x21ba670c735077d 0x2fec6704bcd979a 0x10e46cb8cd297f7 0x2b42578735090e)) (q (w 0x2aa62508aa899c3 0x33860568ce11006 0x33843258b570159 0x5e41d14bfb97f6) (w 0x12bc6694ce18c42 0xff405684870956 0x2a941df4d979332 0x38c24384ff0952))) (q (q (w 0x1e82552c99907fa 0x2b43cd8aa5028e 0x116455287a1198a 0x2b425084c30c5e) (w 0x7ba5fdcbfb0f36 0xefa6d5c25104ba 0xefe5fd8bc1019e 0xa0c1df83b90961)) (q (w 0x4140f743bf97f6 0x2b455483be97f7 0x2aa66c785f4877f 0x363e1df87e51b2d) (w 0x1eba6cbc3dd08a9 0x2a9425880cf1aae 0x363c41687e5015a 0x18345a840ad877e)))))))))) (q (q (q (q (q (w 0x2a962ff82da877f 0x1a1a056c0ad1945 0x12dc53b4d57881a 0x36ac2e185e29b1f) (w 0x19b41f282fb11de 0x187c325859f0cd6 0x36be00787589b5b 0x228a6d8c2070ce1)) (q (w 0x3c56548a3847a 0x36ce10d81989597 0xf026dac3790765 0x29a467c80dd07ee) (w 0x132c07780cd0a12 0x28c40564db786ca 0x2e760828b9c9b73 0xb7447a4dbb822e))) (q (q (w 0x3341c4869e91eb 0x10e4258828f018e 0x2a760568bbd153a 0xd541f8826500f9) (w 0x2e741938dbb022a 0xa5c0b0817302ee 0xfc60618301028a 0xefe18783bf0535)) (q (w 0xfc43db87c30c3e 0x36e454e84b10186 0x2ec43d643f180fe 0x11641f88b9d8f32) (w 0x2a742618db90c5e 0x1f421480a687e3 0x2aa25d8c173038a 0xaac156867b0646)))) (q (q (q (w 0xa7c4308bb09553 0x3c0448aa904de 0x41e086bb07aa 0x1cd438980370d3e) (w 0xc5409948618562 0x7bc137808b0556 0x1e4076829f0012 0x2184001817700f6)) (q (w 0x45c08281070206 0xc3c6b28147023a 0x30c06380cd0c3e 0x12c43db87550f86) (w 0x116415880e31332 0x133c26187410872 0xfc45ce80ad09a2 0x18bc22c84c3153a))) (q (q (w 0x226a03dcdb900fe 0x1fe30f83031436 0xc9a03dc07b1945 0x2214521417784b2) (w 0x23721f8c30705ee 0x15ec2ef4861894e 0x2c52442c7a310ba 0x10c50dc1990d86)) (q (w 0x33cc1578545043e 0xc74268843908c2 0xeca54ec741015a 0x2c561bc84550032) (w 0x1c025cec3791a39 0x87c50d4bb187b2 0x1a1462e83ff0a8a 0x11740208741063a))))) (q (q (w 0x286e05688390872 0x347606380cd0d3d 0x1c026dcc1f30691 0x38c54e4dbb87ba) (w 0x36f611185b6953b 0x1ee03d8a9d1435 0xa1a50dc439177d 0x346c1a04a9d83fa)) (q (w 0x109c28e4bbf8d02 0x5846d487789b7f 0x370e13389489b83 0x15ec2cc861d1721) (w 0xb919712 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,9187514495383337353363),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(22,68917073743762315646640276),(37,77078356160925530878091426),(51,1112492474403037348),(61,544993836008136756),(63,9335043399330276221076),(70,33551602663459632861003820),(74,88255421988844984502124548),(79,9187550532977523703905),(86,567520080616554583),(87,155037179535383),(89,3210102791484442050579),(91,69826370871355),(94,628949711360505988119847665819),(110,1842020080779714564),(132,1126021967399051411),(171,1842008535035191302),(172,9408708773487171616928),(173,311994441502525245713119985710),(174,130307497435268),(175,131406002446470),(183,1315075283132653572),(184,1315079681447600132),(187,869299743322611874),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(204,10847144907794660253702),(209,105014636109975),(210,126455515504774),(212,292768064666509353),(214,1026920227353051177),(215,4949472500775113761823840770670740),(221,5839044670),(222,5839044630),(224,139104060448956),(239,37480611406061045989883948),(242,1319612968828518444),(244,8389492827),(245,73752887558569537844977832),(246,53330676457494),(247,102266259734690),(253,5838651412),(258,73752924623199418436657316),(270,3355828239),(272,869298094323605664),(277,68009752131199995640807559),(282,67102983767830900373586054),(288,1148555359436914878),(291,35738154803217),(294,2147647507),(297,869296994543485073),(303,105561505751093),(310,57177826205732),(318,14429888659),(320,8707709976289488437393),(322,1787965338097451012),(327,5839142982),(328,136905640804404),(331,846777897163456660),(336,1148555359436914863),(363,105015844151461),(364,9076897086833086128283),(365,1126004373065261234),(375,76473634699426770881085492),(376,37480611392548597437677612),(377,609136625549358436973200851078),(390,139102986346669),(393,562985691710398512),(396,14905541226988472623148),(403,106115691282594),(404,1148524020670759074),(418,2150098843603384418182525842767876),(432,80273342496835),(436,27381252195),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(446,13691822212),(447,15302434948),(456,12027736550504854511622),(461,117661570228358),(462,126457663250566),(465,9003051565391419875492),(476,123157382692885),(479,9335151503313519157396),(480,15053020595190753755202),(482,923326993851793540),(483,68723436593188),(484,932334193106534532),(486,32038969451239472898433028),(487,986377388634980484),(488,69825297309761),(489,119860593524899),(504,76472859994757108879138978),(538,314468808874110320605791567888),(546,9408974512256620175567),(548,119861130453138),(567,999903581619536019),(569,999917878962077846),(572,3285287),(581,441403896880578610),(582,6376087572),(600,712724),(619,8302034738402198470798),(636,140203706294335),(651,1013431976714764495),(658,140202632265839),(660,76473745600617077198487733),(663,1062977070777794724),(666,21103644531929143125007023640412209156),(679,9076798001593970114583),(680,616568497283720817802066059390),(681,13355376722),(685,1071984270166769830),(687,9335174023513095176360),(704,572024229798355023),(705,68726725271643),(710,68726724976693),(711,8707894651363544965284),(712,8389353540),(713,13221158932),(715,200118431744044),(724,73752924623204367514050724),(725,69825297104947),(726,1135037413527748780),(731,1648378493358686254),(732,1648386740299874350),(743,1144045712428351662),(797,136904768684216),(798,12950091770787864870978),(811,5152356035465265054677792481231003),(818,9408965512753543741602),(824,139104060407996),(826,4026966066),(838,140203706269886),(839,66527366086697),(841,1751936540138848260),(842,1630295),(843,1751958533056086060),(844,1787965337157812228),(845,103912238432348),(846,1823994134176776196),(847,1842008532686258180),(848,9999974468),(849,1010191112170163811342143209504),(850,3186971),(851,3219739),(854,3318049),(856,3219749),(857,3252517),(859,3350821),(860,3186983),(862,3252519),(863,1148557009912430812),(864,5839142919),(865,3350823),(866,1769972931565568044),(867,262472305868950137102397882384),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(871,1842030525603495980),(873,563003284097843253),(875,8389353532),(876,32038895677780574549164076),(878,1139516821348941984),(884,1787965340110962692),(885,572025876515348512),(887,9408947485158948716706),(888,14942340130748496445506),(889,14610298737421724516418),(890,1148557009912430780),(891,3318097),(892,3318111),(893,1643872141999194156),(894,8707908163811694420101),(896,307041169819187842248950251586),(897,68010268698582502923993104),(900,20936679731121633869434561674052943876),(901,80273342496875),(902,756685010740740136),(904,125354124558468),(905,864771401797632064),(912,1134987379439861884),(915,1143994578694602878),(916,963850593599782998),(917,1035908187637710950),(918,1139511872942645421),(922,67),(923,1008886589873487968),(928,66527433515049),(929,5838544903),(933,68725986967572),(935,1139548161054613692),(937,67102024384000184250007604),(939,129757943029936),(940,810728206269186100),(941,604183958513249642429562200156),(942,1117012568181407864),(943,71939646596776409890603142),(945,1013430876934627488),(947,114905475432480),(949,140204444541112),(950,10939777126),(951,53330676514864),(953,468430990793490473),(954,140204444541154),(957,563003283762225172),(962,1071984270032773325),(968,262474118076930293647676858374),(974,9372008966515296960686),(980,67102983902946036691419280),(985,1035926876180766772),(991,468427692728123400),(996,1148547662855143593),(998,14647138180723541983236),(1000,131400163344446),(1001,9002857885867424759941),(1002,1130525566757953671),(1003,68727664730189),(1004,626466575771392427262316134560),(1005,32039596730626465721270276),(1007,1116972980930379896),(1009,37387422310420),(1011,1148557009710989502),(1016,1652879341253935148),(1023,139104060448961),(1029,11207688214),(1034,554003234286264358),(1039,563003284902903825),(1041,2398355985748044619813),(1043,57181517570055),(1047,6912983127),(1048,3557031958),(1049,101167217877125),(1050,846777897163497605),(1051,69827377741886),(1052,6308945942),(1053,779213455983067284),(1054,38388006936217795735076896),(1055,69825297276990),(1056,631425893043112647148128452768),(1057,113260906021007),(1058,491573),(1059,9408812373322977894598),(1060,468430990793293846),(1061,56631157776406),(1062,923346238124015764),(1063,5838733332),(1064,140203706269907),(1065,2147663889),(1066,8254898198),(1067,1013432525396541492),(1068,51682885394454),(1069,4161183766),(1070,130304208502836),(1071,6174728212),(1072,2535576055185477931870795294326830),(1073,134702322122872),(1074,1139547610292125880),(1075,1134995625105686592),(1076,1148557009576755388),(1077,1116981226327769152),(1078,626468994951359367653427159060),(1079,1148557007965880501),(1080,1148557007965921461),(1081,1148541614803321025),(1082,1148544913472061602),(1083,1139538264443338948),(1084,1139547611432943800),(1085,572017632124526614),(1086,1148557009576886460),(1087,4685941425713019625513),(1088,1013422079700615318),(1089,1112492474403037332),(1090,8781460923787038916660),(1091,3557064724),(1092,136905774579798),(1093,136905640345652),(1094,139103590645948),(1095,50581091942420),(1096,262470492037476332793191841836),(1097,631423777164660392066855305378),(1098,1121530462735098040),(1099,1098981675520925843),(1100,9408978994412817653929),(1101,1139548159443738805),(1102,1139548161053532221),(1103,468430992404308006),(1104,16980336821),(1105,105015239254048),(1106,9335097462319832735908),(1107,139102986543292),(1108,16980222140),(1109,1148554810553598136),(1110,1121531562716209321),(1111,5839028244),(1112,69825498669118),(1113,1139541563179573456),(1114,1139534415481462938),(1115,13691822245),(1116,53332152950804),(1117,76472970796818191319736488),(1118,1098979476296196244),(1119,1139546511787131068),(1120,999903583431557270),(1121,53332488618049),(1122,4026966036),(1123,1071984268623085677),(1124,69827377725500),(1125,69823350833184),(1126,69823350849574),(1127,572025878327337013),(1128,74357940935341590908985522),(1129,563000534983155732),(1130,45633759518740),(1131,9408839333890665005097),(1132,572010484829143110),(1133,13540387581146570522690),(1134,274854729019115366590001463342),(1135,53330676531248),(1136,69825297129510),(1137,53332622712849),(1138,8781695128560922337447),(1139,1148557009711120606),(1140,3557179428),(1141,218257487486980),(1142,17614360195767043513140630773060124676),(1143,1139514621721690274),(1144,109408386940996),(1145,6174179333),(1146,130304812490874),(1147,4026966052),(1148,69825498636358),(1149,16980336855),(1150,9335097462319832473764),(1151,4161183782),(1152,139100905914530),(1153,76774980764684476340158606),(1154,130300517498972),(1155,130300651741276),(1156,73753182904656193364131922),(1157,1071984270166507591),(1158,69823350874150),(1159,76473634987712128990462130),(1160,106115624304816),(1161,114905475416096),(1162,869298093920936096),(1163,95668787273862),(1164,8523227183),(1165,90713266470932),(1166,68725651284021),(1167,1148555360443678935),(1168,68725987065921),(1169,7084360425570017443892),(1170,16712114228),(1171,12818227238),(1172,9003056068993060806852),(1173,6174687285),(1174,869299193499615293),(1175,8781695134059420057773),(1176,130857454665901),(1177,574473396463276071850569334837),(1178,8254947348),(1179,139652339056710),(1180,9298230997419579539660),(1181,73753035317191154129739940),(1182,9003056068993060806820),(1183,1071984268556165296),(1184,101716705206406),(1185,1121523865598214328),(1186,1148555905367113890),(1187,1108005919353659542),(1188,106115221553314),(1189,9187541525778134745284),(1190,2398315446753254703125),(1191,69827377856604),(1192,604184865318429912086009036892),(1193,53332152950837),(1194,8389140533),(1195,1144019866925113397),(1196,14647012061239258005510),(1197,106115624304824),(1198,13691822229),(1199,9298230997419579277484),(1200,22542136033297),(1201,108310284828764),(1202,73753035317191151377686620),(1203,11275468809),(1204,8191327264457340993574),(1205,74357940935341591244529842),(1206,14905446628855839596585),(1207,563017029805252677),(1208,68725987008565),(1209,57177826205734),(1210,1040433780048076967),(1211,6174572597),(1212,434212),(1213,137997098778716),(1214,53332488224785),(1215,67623992074260),(1216,7084360464604760604712),(1217,495453140528119846),(1218,68726725246996),(1219,68726725247027),(1220,869298644079460514),(1221,103915996954786),(1222,68725651431484),(1223,68725651308604),(1224,9335151507164830122148),(1225,9335083946571133788180),(1226,13221117972),(1227,53331817504836),(1228,712774),(1229,1121530463204991160),(1230,1139547607808778304),(1231,1148553160883396798),(1232,122602056810528),(1233,963849490866184201),(1234,2147549191),(1235,1148557009711120574),(1236,9187586568371679527126),(1237,139101174358183),(1238,109413085282471),(1239,3557081110),(1240,47833453740054),(1241,2751725590),(1242,29139205685253),(1243,1067421839351357493),(1244,9076770979996205498463),(1245,7674638263316085088398),(1246,5839044646),(1247,6510329873),(1248,2751725588),(1249,9371909852130196578344),(1250,77077728904088974469177506),(1251,990912327162527892),(1252,10133848102),(1253,999887088206897294),(1254,9999974482),(1255,68727664812092),(1256,292766963879641105),(1257,311992929939422362203222278210),(1258,495453140528414761),(1259,130300517253180),(1260,130857454641328),(1261,1148555360443678945),(1262,1040454673789214919),(1263,4058752127208035762198),(1264,10810269458237556883522),(1265,1148555356550946997),(1266,869298094524874897),(1267,1139538264174731440),(1268,7674638264415596716168),(1269,136905574113464),(1270,1121523316177813670),(1271,8117414164280642797713),(1272,1121520016703291573),(1273,74357239914028594649227462),(1274,9076811514592278274246),(1275,8302025731202809495692),(1276,106115557081250),(1277,1148555360443572414),(1278,9003074083391569952837),(1279,869295895300382880),(1280,314470321470415540720478142508),(1281,571992890025566240),(1282,69827377856572),(1283,3556950024),(1284,50583038468167),(1285,869298094524874912),(1286,1013428677844271264),(1287,1013428677844263072),(1288,1013428677374484640),(1289,1013430327178879136),(1290,9187586561774408368312),(1291,7121298997547902492832),(1292,9150454357554480742416),(1293,5839028277),(1294,2150190453584844214882270611390468),(1295,846777897163235461),(1296,139105000005820),(1297,56630687973398),(1298,73753035317191151377784965),(1299,1148553160883462334),(1300,1022420481855627428),(1301,140204511650014),(1302,1022418282630906004),(1303,9408911461862038323366),(1304,8523620439),(1305,1040457422433992870),(1306,8449437547608159715461),(1307,1139536614974324900),(1308,8301827554674377588872),(1309,8117414159882596286597),(1310,9335151509363249086587),(1311,8781650092566125265041),(1312,9408947493955041632418),(1313,8301904129064263057570),(1314,6912925718),(1315,1139516821281816738),(1316,9076870068535266418886),(1317,69827377872958),(1318,9408947485158747242658),(1319,5172623587369781914494649096257638),(1320,17114579119),(1321,9261364533069014925476),(1322,11073396756),(1323,9408947485157673500834),(1324,34088216174613),(1325,16980222133),(1326,990898033511268492),(1327,981902380337037398),(1328,108312969494662),(1329,5838979091),(1330,507923),(1331,6510305348),(1332,69825498669088),(1333,140204712845502),(1334,1148557008100319422),(1335,68723839246372),(1336,50581695807508),(1337,1139544860908814523),(1338,8191210140627239051399),(1339,981897982156210240),(1340,140204712845505),(1341,10805051408),(1342,468430992672604201),(1343,1117015317564457080),(1344,9408947493956987895931),(1345,7674638256168252801157),(1346,27490542338055),(1347,1144034165945630846),(1348,14831730708),(1349,1148541612991152304),(1350,6494033124651959435400),(1351,68725986951200),(1352,16912310332),(1353,262470492037476332790708486148),(1354,38085074315869460290191404),(1355,8389484636),(1356,68726054076475),(1357,68725651243067),(1358,490925348289396781),(1359,468400752680050696),(1360,1117010915222388856),(1361,69827176046639),(1362,1126034609769251003),(1363,106115355779234),(1364,5963342888958583392888911539912710),(1365,74960485212607560323203220),(1366,1783486482179801134),(1367,140200686092464),(1368,1098981675520925859),(1369,6510190624),(1370,712757),(1371,6174728260),(1372,3288719382),(1373,27491079413798),(1374,68725651152941),(1375,68725651284027),(1376,140200686092433),(1377,1004420927289540672),(1378,572024229395554366),(1379,468430992672219143),(1380,9408974506756511072358),(1381,981897982156013608),(1382,2751725573),(1383,468430992672809039),(1384,1135029716073300092),(1385,76773910835514902993420304),(1386,1148545463832150192),(1387,33539064479766),(1388,9335043396581295685780),(1389,8523702366),(1390,1139548157631692852),(1391,140204712976559),(1392,15053020599040051101762),(1393,140203236507838),(1394,9335151479123860553876),(1395,1139534412930908308),(1396,103908211408928),(1397,51131921465352),(1398,57179973926953),(1399,572024229395554336),(1400,74962477623119650682978454),(1401,1144020420103487504),(1402,468430988847120392),(1403,76473671809121789301661864),(1404,2751725575),(1405,468396903785209861),(1406,123314344747334449559617602),(1407,125358956986572),(1408,69826370846779),(1409,1148557009711014095),(1410,1148557009576493229),(1411,140204712566957),(1412,932341890627543180),(1413,127008023109777),(1414,140204712976609),(1415,32947139699609123953328172),(1416,32947139699609123953328189),(1417,57179973910569),(1418,57180108144645),(1419,9334899274795613192337),(1420,16980222145),(1421,9408947493957323702462),(1422,14160724036),(1423,6376087620),(1424,1139547059999326328),(1425,76473561164703735578198178),(1426,74961370777932934717407352),(1427,9408947485158948569250),(1428,9076798001593969074199),(1429,68725987065888),(1430,563017029805285453),(1431,106115624304785),(1432,131400163344478),(1433,999917878961684551),(1434,7674638256168252850309),(1435,9335169513865214394488),(1436,139103590383803),(1437,9408979010357816631458),(1438,69827377741889),(1439,9335178503470605254818),(1440,1148554809681100897),(1441,9408947485157740609698),(1442,9408947485158680207522),(1443,122408425186410819356295234),(1444,119688342092277903713206338),(1445,69827243286566),(1446,986391683225780364),(1447,4161232934),(1448,1139548161054613685),(1449,74357498236005667501834374),(1450,1098984424299995299),(1451,139104999612509),(1452,69823657410009289765077124),(1453,69827377872990),(1454,77078097870501143609884817),(1455,77078356160925530475372706),(1456,1148555360443285679),(1457,936844940499099788),(1458,140204511772847),(1459,1148554810553598168),(1460,468427692862636064),(1461,562985690770808864),(1462,44534985916438),(1463,468430991464718404),(1464,3837386691975785865248),(1465,56629211316271),(1466,2150190453584585924434242635448324),(1467,468430992672694351),(1468,140203706269871),(1469,1148538315999994054),(1470,1076417492459208742),(1471,9408961004756541432034),(1472,563017030878896181),(1473,131407076188294),(1474,136904835399720),(1475,140204712960220),(1476,139105000005852),(1477,139103590645979),(1478,1148544911525945506),(1479,1044961021390258340),(1480,1139536614571671721),(1481,923346238124064922),(1482,139102986404013),(1483,1134999471584419880),(1484,1148553159809417339),(1485,126455112474729),(1486,32039854985039649364393990),(1487,7674638263316085088392),(1488,9003056068993060610221),(1489,9003074085041173471396),(1490,1121526065091354820),(1491,815243901531111464),(1492,136905708314808),(1493,140204444524728),(1494,1121527164602982497),(1495,1121530463137865912),(1496,307041169819187842249151594562),(1497,1148557009912316094),(1498,1031425481885761669),(1499,563003285842878496),(1500,563000535318634528),(1501,1148555360644874430),(1502,712771),(1503,906210496653136089734894305340),(1504,548917),(1505,140204712845487),(1506,9224493560170953719986),(1507,56628204609558),(1508,8389402691),(1509,53330676203540),(1510,9408979010358152175778),(1511,73752924452054386326446228),(1512,1013431976714305681),(1513,8301967182757513920662),(1514,1040457422433755271),(1515,67076786634805),(1516,8187830325),(1517,68726725025851),(1518,1148548761964372158),(1519,140202833731774),(1520,544974042382540808),(1521,8120721449),(1522,1067452079008948356),(1523,139104060408001),(1524,8449478083853298245780),(1525,140203706294462),(1526,17114456254),(1527,1148557008569901229),(1528,140204713099439),(1529,4563894325),(1530,2147647505),(1531,8302034751047723122833),(1532,9076770979996205965462),(1533,95669055668379),(1534,9187347846801680384148),(1535,1121530463204991192),(1536,69823350931488),(1537,1121531563521925336),(1538,136905574113496),(1539,1121530463137865944),(1540,1013431976714698945),(1541,1121531563521908952),(1542,9076798002144061571207),(1543,999917878962151559),(1544,139101442900100),(1545,75264155698166861983916094),(1546,9076838537839242788999),(1547,1121530463204942039),(1548,1013430876934611104),(1549,123709958095064),(1550,9334921797192333525152),(1551,8449455565305607004329),(1552,604186074354943536045479108789),(1553,139104798646453),(1554,5838979125),(1555,5838733320),(1556,572025878663061569),(1557,74357129229057803783684231),(1558,16980222013),(1559,8818485025670910410912),(1560,1148539963723554978),(1561,468400752277233669),(1562,1062977069368484009),(1563,22542136016913),(1564,1071986467646464175),(1565,1135026966690889852),(1566,140201759989950),(1567,136903694680233),(1568,69823350849558),(1569,1013411633064902817),(1570,9076798003793396162695),(1571,9224385468831423414426),(1572,68725986828341),(1573,7674768869354546274440),(1574,923334691372802184),(1575,1121531562716307637),(1576,139103590686901),(1577,140204712960181),(1578,1062977070777794597),(1579,1062977069301235887),(1580,1117020816129425449),(1581,1148545462288638128),(1582,69825297104934),(1583,8043708269822869651508),(1584,9076798003793396162710),(1585,125907236135081),(1586,1139547611432681641),(1587,1139547611433066680),(1588,9335178535360133562461),(1589,544996034964373574),(1590,1099004218327802025),(1591,562985691710398496),(1592,51682885287958),(1593,1148517422661386385),(1594,9335115477817450897570),(1595,1837535725022232626),(1596,9408911461862038323398),(1597,71939646596776409689276550),(1598,572025878663102551),(1599,1148545463832068262),(1600,314468809833471633322033012780),(1601,887308094182588581),(1602,1062977069368320145),(1603,252559716987521837668862312452),(1604,68725986852924),(1605,6308945982),(1606,76473782561661418252648610),(1607,15302295573),(1608,9335178535360132694036),(1609,69825498636310),(1610,136904701386933),(1611,15906414724),(1612,76473782561670214143590468),(1613,1148557009576632508),(1614,1148557008301646014),(1615,123708011618473),(1616,1121531563521540265),(1617,770135),(1618,9335097462319832539309),(1619,981897982156111924),(1620,1148557009174192318),(1621,140204712976574),(1622,490949539357368390),(1623,1121530463137833175),(1624,9261373532570748764310),(1625,631423777755100336306609701014),(1626,139101979844796),(1627,843863),(1628,5838807060),(1629,14832672933),(1630,76473561164710336339083428),(1631,76473745668179870453874872),(1632,5839044627),(1633,6912925715),(1634,9150598492536652349600),(1635,4094124070),(1636,468430989384081446),(1637,495453140528414807),(1638,5838635016),(1639,16912310364),(1640,51682885648403),(1641,311992929976338370547801489474),(1642,76771438557433324471173196),(1643,5838782483),(1644,68727664689229),(1645,1315079681783144452),(1646,1747425245675167748),(1647,6308945958),(1648,1040457421158785193),(1649,572018181947047958),(1650,68725987065936),(1651,103908211408944),(1652,9408852905719624155286),(1653,123709957972128),(1654,1148555360443572417),(1655,563017029805154349),(1656,999917878961578119),(1657,69826370846742),(1658,2576128491667288936085707345477676),(1659,4027015221),(1660,53332622811168),(1661,262463237744553761983627837444),(1662,1134986279256858705),(1663,19948899517284195091136516),(1664,9335174032859279843512),(1665,136905774579814),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,14905446628855973748768),(1669,495453140527923222),(1670,69825901010991),(1671,8560118009301034123397),(1672,1067474069577007252),(1673,71939646596761015184359593),(1674,163426221028544491710826299398),(1675,314474552821478168263240687669),(1676,119687567288493311217205314),(1677,1648378493358686257),(1678,224854557237254),(1679,68723436593172),(1680,572025878461669447),(1681,9003074085041039228965),(1682,12818505781),(1683,140203236565158),(1684,9076870068535266394247),(1685,604186074354943536044875022504),(1686,1112492474403037317),(1687,56629010014249),(1688,468430989316923400),(1689,2576168108166508387948204992708652),(1690,1148555359906750654),(1691,95668787273879),(1692,14160723988),(1693,126457663250575),(1694,76774980796219570276008071),(1695,218257487486985),(1696,66523675041830),(1697,2150190453584585937947240675246101),(1698,7748447760357436604563),(1699,1148541614802862225),(1700,1013431426019229760),(1701,7181320242),(1702,105011884302446),(1703,292763115857453076),(1704,14462814842529937571886),(1705,9335169517714579046593),(1706,4021858607171692167176),(1707,9408965512753544028359),(1708,69825297096763),(1709,140203236565190),(1710,32040297801484556246286402),(1711,69827176546369),(1712,14610384314611744227394),(1713,139103523545184),(1714,1139532214645293120),(1715,3557105669),(1716,1148555359436939457),(1717,1139548160047718581),(1718,139103590645953),(1719,140204511649982),(1720,200118431686700),(1721,13429792686196140769324),(1722,1099008066954502340),(1723,9334935305788366569524),(1724,810739200848347188),(1725,9408974510600371904551),(1726,200118431744061),(1727,9408870925062982385760),(1728,1013416031178530978),(1729,1148522920823586978),(1730,14905446628856175214636),(1731,69827377356839),(1732,869299194036658336),(1733,2150173131189928839054456693186604),(1734,123709958094993),(1735,9335047910078071439424),(1736,1035947774888738918),(1737,1148553160883462366),(1738,631421660474564911840047268002),(1739,51132794249236),(1740,495453140528324615),(1741,1148544911861424294),(1742,563009333223759925),(1743,14905446628856040955950),(1744,563000534983155748),(1745,47834259169287),(1746,57180980633668),(1747,138550545711125),(1748,1139536612960837796),(1749,102266461036706),(1750,9408979001009685995682),(1751,65894058146388948185808948),(1752,1139540462862180517),(1753,10847144917140509089798),(1754,57179302330373),(1755,38387305919405100097527829),(1756,292766964148117536),(1757,307041169819187842248950194242),(1758,1648378493358686271),(1759,1013431976714690720),(1760,1031432078150099068),(1761,106115221495970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752604,get4 s2752604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31da6e2c1f902dd 0x2aa415586c30cf6 0x9c421c845b070e 0xf661ec83ae8d87) (w 0x39434f8b9d0782 0x1d043618461162a 0x1ec39a84391b46 0x328c05684d1099e)) (q (w 0x1ee03d84391256 0xc743fe8d810f79 0x1dc433f86810996 0x1ec3c785870b16) (w 0x2b603d87a70e82 0x332c4098ce11011 0x1ec3c785890b0e 0x2f32072c3730e82))) (q (q (w 0x128426188250ee2 0x18845e746c390be 0x1152554c0c31012 0x198416e8aa901ca) (w 0x1d043c787a70b0a 0x10e42c585f504de 0x2022072c07b0b12 0x30c5724aa982f2)) (q (w 0x39441086c30c3e 0x162c2fa826f015a 0x1e9c55485890872 0x328c03d87410f1e) (w 0x162c21c8bd6815b 0x2b403d80e58b12 0x2b651187a480f7 0x15dc179c2f30ab9)))) (q (q (q (w 0x20e46db845c8d87 0x7fc36c47418872 0x2df258ac2231553 0x2d543aa4b7d8a46) (w 0x2f3e52287a496ab 0x217a63bc0790229 0x15dc4cd4ccb8942 0x33860ba88fc9337)) (q (w 0x3ea6d1ca23102d 0x16fc2ac4db78272 0x372625a875c9b8f 0x147c28d8ceb084e) (w 0x7bc4a289e29b97 0x136c25d875c93c7 0x10cc6e5852109ca 0x2db42854dcd82a2))) (q (q (w 0x2db6071813d051e 0x1a326e7c13f12f9 0x14826cac2671b2a 0x139c59b4dd18866) (w 0x139c3ae4b378c9a 0x2d4459b8cc49ba7 0x51c414830f10c6 0x2cde2738dbe90c7)) (q (w 0x9445a8c5c50bc5 0x218a6eac8ef0cd2 0x13bc3ae4863897a 0xc745f5882a9baf) (w 0x624119822f055e 0x1ddc4c582510396 0x72c02387de9bb3 0x20d46d580d303a2))))) (q (q (q (q (w 0x15ec6ec8c1f052e 0x200440681790eee 0x224a41ac0e300f6 0x262c18586070666) (w 0x30c2618297053a 0x20ac09e84530a0e 0x18843bb84391926 0x20d407184ab02f2)) (q (w 0x365241ac07b101a 0x20e441584c3065e 0x1ddc64f88011926 0x38c03d88350f82) (w 0x226c62087c0906b 0x21a4137860d1056 0x188425e830f0532 0x15ec2964c1f901a))) (q (q (w 0x5e460f4c9f8b32 0x307e03d8829101a 0x20aa6cac5a703dd 0x20346eccc9318a6) (w 0x307c400807b1052 0x20d641a80e300f6 0x328260fc4ab18f9 0x23643fc4c7d8c46)) (q (w 0x3776452837c9bb7 0x377e41a857f1159 0x201c6f0c0e31445 0x379668e83c09bc7) (w 0x378a6f3c31d0fa1 0x20d421c8ddf0c4a 0x378e23f8c3e9bbf 0xefe30d80c3077d)))) (q (q (q (w 0x186c14e86071941 0xcc64b4de982f2 0x3282019c5310a5a 0x325e6f480330c06) (w 0x37a60bc857d0c36 0x180c30380330539 0x20d46f48dde9bd7 0x377e3128c64906b)) (q (w 0xd7a6f4c6231159 0x37b60a68a43040e 0x37be25a84bb0025 0x38c52289eb0f49) (w 0x37c641a87a2948b 0x29125e7c0e3179d 0x20d403d87ab0c32 0xcbc5dd48359be2))) (q (q (w 0x1e625ddc4c3148b 0x51c6e54df18612 0x37ce26184590902 0x20d415a807b1019) (w 0x37de09b884e9beb 0x1d146fcc13910a5 0x373622c84811b9a 0xad403d8df31001)) (q (w 0x2cf46e6882a9be7 0xac43e080e31be6 0x373603d82b51002 0x132422886c11739) (w 0x31c21c813d0a0e 0x4f42558bb70e96 0x1f0439a84391b9a 0x373603d82b50562)))))) (q (q (q (q (q (w 0x1ec4008c511051 0x37cc0718dd89be7 0x1a426ecc07b1052 0x37346ec4df38b9a) (w 0x373641a82b51bea 0x1c0a6ecc4330e61 0x1cc2381c1370272 0x1c0c07d80651b1a)) (q (w 0x1e6407184c30e07 0x12843d587a1056e 0x328c03d88351b9a 0x37ee6e687a29beb) (w 0x1c0a6fecdf90e61 0x1eac15b879901c6 0x24145d2470380f6 0x2adc1b98cb70f4a))) (q (q (w 0x37d43d58dfb0c82 0xdf26ffc07b1b9a 0x14b41f18e0182f6 0x15f433586091296) (w 0x12f43814e038c32 0x20d407188390986 0x37343d08dff0f5a 0x38c2198dfc8e07)) (q (w 0x2b26ffc51d1bfb 0x37bc6d740ad8a4e 0x7140bd85e50b82 0x37fc25a84bb0a62) (w 0x13a422883731bfa 0x15f430c8439028e 0x2b415b87990f5e 0x1ec3d580e30872)))) (q (q (q (w 0x37343d088350e06 0x306a056cdf51bf6 0x2ba433741c5897a 0x12ac44587ad0c96) (w 0x324c3d7813d0942 0x1eac15b8799015a 0x373403d883501c6 0x2d0e5a18a568e07)) (q (w 0x1e8c228837318c6 0x324c3d786230ea2 0x10e438185070986 0xadc3cc813d01c6) (w 0x373403d88350f56 0x2fc44804703815a 0x1eb4325866f1b5f 0x1d4425084ab1116))) (q (q (w 0x366434e4df58c46 0x1e940f885af0d9a 0x3345a08a4d0d1a 0x2ecc3d6874b018e) (w 0xc6c6fa85070986 0x188c3818315062e 0x2b4649813d0f5e 0x1d4415b80e30f32)) (q (w 0x1cd441a8dcd0f56 0x3752056c07b0872 0x5e464b4703884e 0x105c47848358afa) (w 0x2ece25d8dc891e3 0xca64bc4f71bad 0x20d26cccbe91452 0xc9a41ac61b056a))))) (q (q (q (q (w 0x19b45588dc98b42 0x99c300830306ae 0xad430d8c65133a 0xc142e1895e9b9b) (w 0x37bc62f4dd593f2 0x1941da4c5f896a 0x7bc4ba8dc69baf 0x37ee304864f1beb)) (q (w 0x329a6d7c6231b5d 0xc9a6fec4b30972 0x37fe33683590b4e 0x2cf2702c2711881) (w 0x16c07c4e0789a2 0x382e2d7855a9c13 0x38362fb86030a61 0x2242707c1890559))) (q (q (w 0x2852708c4af094e 0x86c54a4a158afa 0x385661282ad1c27 0x230237dc6fb0b2d) (w 0x10b43ae48c18662 0x148428d876309ba 0x247425081470902 0x200403d8459015a)) (q (w 0x1ec3e0882900f6 0x20a405687c11892 0x2ecc60c476380f6 0x372c26e84e70eba) (w 0x120403d8dcb829a 0xb744224e1788b2 0x385c4b888009c33 0x1ec414807b015a)))) (q (q (q (w 0x33d441c47638ec6 0x309417182eb0646 0x38c22984af108a 0x2b406787350872) (w 0x33d60718e0492e3 0x25c6056897112ad 0x385270bc9550159 0x9c4071884505d6)) (q (w 0x25c433b80ad1c2e 0x20c419d8c2492e3 0x1f0c70ac0e3108a 0x18ea4b8c0ad12e2) (w 0x13a460d4e178aee 0x15f430c86349c37 0x387e2ce85e69c3b 0x38860b081630395))) (q (q (w 0x1b0a0c3cd0f030d 0x38844a446c38c4a 0xadc2bf8d0f84ce 0x389609b835e9c47) (w 0x1d8e3b18e2312e1 0xb744b8c31512b5 0x9c407188450556 0x86c0fc8a949c47)) (q (w 0xe346834e27855a 0x17ec3ba438f871e 0x382e1c08e0a9a0f 0x5ba714c60919c1) (w 0x36ec2294e2b83ca 0x12e43ae4dbb88aa 0x16840f74e2d8966 0x361618b8d849c5f))))))) (q (q (q (q (q (q (w 0x18745c48609193d 0x24046d58c569c63 0x36ac3ab42fd85fa 0x15ec2cc82fd1672) (w 0x12fc25b875d05fb 0x10e44ca8b908eaf 0x1ddc3ab880d019e 0x1d8c03d8757901a)) (q (w 0x130c6624995815a 0x2a24400814d08b2 0x77a719c0cf0872 0x108c1da4e3583f2) (w 0x38e667a80ac9c6f 0x14c244ec89d0511 0x19bc0b486090b26 0x204416e857d12f2))) (q (q (w 0x33c30b84bd108a 0x1f9a2c9c953100a 0x130c2c986231a4a 0x1d8c0568e391946) (w 0x12fc6c74763932a 0x363e0b08c9e932b 0xd6271cc32706b1 0x5140bbc94902ee)) (q (w 0x217c27f884e9c77 0x38fe0678e3d9946 0x20e42618d250d15 0x19ba692c64b0c46) (w 0x24ac2508e419c32 0xfc40bb492b8872 0x388c0564177829a 0xb7445f8e1c87e3)))) (q (q (q (w 0x217c42287b90942 0x2b4067861707e2 0x22fe001837c87e3 0x6241d188a50d86) (w 0xe8e4bc82ad02d2 0x1eec2bb87b90a4e 0x38c30b8459196e 0x2b41f882b704e2)) (q (w 0x14d60b6853487e3 0x1472361c89d10bd 0x223244ec40b0806 0x217e42f82dd0942) (w 0x2902452cbef0651 0x10443f345d58baa 0x2bda520c64b0d12 0x144445d4e439442))) (q (q (w 0xc9a45dc3030fb2 0x1cb660e83590e5a 0x1e6260ecba91175 0x57c5a94e45933a) (w 0x30de09d8c3682bf 0x26a24b0c13b12c1 0x12e445b49a988b2 0x16642af8ba50a5a)) (q (w 0x391e0678cb8974b 0x1664691cd2312f1 0x392e3c585271c93 0x393630b85731c8e) (w 0x10e47238de10f19 0xd8c5ce4e4d9c9a 0x11fc159887886c7 0x24546e348798f42))))) (q (q (q (q (w 0x18243278d1103de 0x1d3c25e81530ffe 0xacc31887510612 0x185c4f580c30c2e) (w 0x18da3a7c6171806 0x1d3c65c48bb9176 0x2e766f087a48e9f 0x10e45ce82b3077d)) (q (w 0x196442e87fe9807 0x307660e86368fff 0x21e43a78c031971 0x307243cce4d08b2) (w 0x1dfc3a687890566 0x28c4726861710f2 0xc1c641487987e2 0x300e510894b0a5a))) (q (q (w 0x307615983031c85 0x24aa361c2710d85 0x344643c86010c2e 0x2e74159830315ed) (w 0x37fa57bc6250872 0xc0c5fe80c31bee 0x185c3b287a10566 0x2e746b587fe973b)) (q (w 0xfc4303860115ee 0x1ffe6888a3110f2 0x25e40c5816b1529 0x9c415682ab108a) (w 0x2bde3ff887981c6 0x2bdc3cb80e31a49 0x1f625cec7ff07e2 0x1ebc3be82b3028a)))) (q (q (q (w 0x192c5dd88388fb3 0x2e743ff83f10fb2 0x290465347d981c6 0x14a25fec329096e) (w 0x2ff2688c2b308fe 0x1d4464d886917de 0xc2430b8d110f5e 0x13ec3ff84590fb2)) (q (w 0x30743d747d9973a 0x1804311879710f2 0x1f663ff83f10fb2 0x20143d782b31175) (w 0x1e8243cc6170efa 0x2d7a45dc64b19da 0x22ec15983031562 0x2ea243cc61710f2))) (q (q (w 0x21025cec7af0566 0x21c42948d110a22 0x22ec15983031562 0x185c22c8879173a) (w 0x2bdc3ec87ff07e2 0x210607189ae8a53 0x10e42948de11a05 0x188c67645298ffe)) (q (w 0x14a43cb87890c96 0x14a61f887ff0fb2 0x157a3ecc069140d 0xfc43dc82831996) (w 0x14a47228529019e 0x15bc511881287e3 0x38c21c8c4f1012 0x14a407287a68a53)))))) (q (q (q (q (q (w 0x38e2072c3f10f7a 0x82c3b8884f026e 0xacc44180670186 0x2f5c3d383030cda) (w 0x16242c586170872 0xfc43de80e50c02 0xfc627d89a881cb 0x19ba294c5a10651)) (q (w 0x185c1f847718c9a 0x1e921f8c0e50ac6 0x1d3e3d0877f0e9e 0x1d3c7238e4b0f19) (w 0xfc431a82b7189e 0x378407285630c2e 0x6ac4bc474f8872 0x26745d241ab9082))) (q (q (w 0x149c2b18617034e 0x185c22c83a28fff 0x1e6407182710a4e 0x1ee43ff8781115a) (w 0x3941f885630f6e 0x217c42243a38e9e 0x22b43cc83f1819e 0xe8c3dd85690f02)) (q (w 0x3942b1874f0f72 0x1d3e30b8cbe8747 0x1e323ffc7511291 0xacc15b87a51c8e) (w 0x180c2b188070e9e 0x2174601485f8c4a 0x185c32c81ab0f46 0xacc30186010ac6)))) (q (q (q (w 0x14e45eb4879856e 0x20e461282ad0cf6 0x1e5c3bf80e304e2 0x10e415982b710f2) (w 0x2b7229cc85f0c46 0x69c3008c1d0c02 0x14e471141ab8356 0x1dfa33dc0e50746)) (q (w 0x217e300878b1ad6 0x217c3a78dcd0f45 0x19ec30180e50ac6 0xe8c07285390356) (w 0x14e62b1874e8357 0x19ee0d3899d0571 0x1e0415a892b0f31 0x6ac30086170cf6))) (q (q (w 0x14e43dc467b8746 0xe8c30181ab0cf6 0x16f42ee40e581ca 0xd6c16d8aa68357) (w 0x21e04381ee8747 0x21a41f784930eb9 0x29042e48a4710fa 0x2fbc19487e71952)) (q (w 0x32d229cc61d0eee 0xd4641837d060e 0x16642b6852b0a5a 0x14e233dc5270c3a) (w 0x14a42ef45398c52 0x14a65c685bb1956 0x304242fc04f0ab9 0x16bc2ef48698302))))) (q (q (q (q (w 0x22ee523835a90f3 0x1da4495c61d1321 0x26462b1816102ce 0x21a22e4c5c90ab1) (w 0x19ec296852b0606 0x19ee30e85270b32 0x21a62b18b9b0f16 0x16640bd8c110a55)) (q (w 0x26a630e8527193e 0x288425086091211 0x242630e8599111a 0x38ca56ec777064d) (w 0x2bde07188390996 0x1d125cec61d1019 0x6444204ac19582 0x132c6a988009083))) (q (q (w 0x39422c8ca30986 0x18a445287e6974b 0x128418683268fcf 0xd5c11081370a0e) (w 0x2112452c2670562 0x1fa5ebc9791b8a 0xac40618be91ac6 0x25e47138c2480ff)) (q (w 0x2fa613880e3108a 0x204c40487e71049 0x1d4e5f487528fcf 0x2bde0728af70f55) (w 0x2fa62ef85bf148d 0x1e9442e82671352 0x158c32c87510f46 0x1da46ee8dc09353)))) (q (q (q (w 0x1964003816102ce 0x21a455a89a897df 0x2bdc03d856b0aca 0x2bde59c8aa69353) (w 0x2ff615881791b31 0x229618184cb1149 0x4dc452807f109d 0xc0c4348bef0442)) (q (w 0x2e9403d85630ad6 0x14e46d1407f9352 0x20ac21c80e3101a 0x1d4a110c07f01ca) (w 0x1db465184c30fce 0x1fc110807b0aca 0x226440845398cb2 0x187c18182b117fa))) (q (q (w 0x15ac2b188690a72 0x1fe03f822100f6 0x177c32685bd14ed 0x81c1008cb51442) (w 0x149c2968d2b0a56 0x1ee43dd861d0b32 0x8862b181a70ace 0x5ec1be83e918e9)) (q (w 0x18742938c9f0a56 0x15943dc87bb0b32 0x8843c085630eaa 0x1fc07287c100f6) (w 0x7bc4ba85c88443 0x15943dd45398c52 0x5e429685270b93 0x1ee42cc856b0f02)))))))) (q (q (q (q (q (q (q (w 0x1fc3e0807b0ac6 0x1fe110861f01ca 0x3962dd85bd150d 0x88603f83370571) (w 0x127a3a9c25713d1 0x17f42fc810b8216 0x21a611385de8fcf 0x177244cc2b90c69)) (q (w 0x8cc43448a58b8a 0x9d613a828a90d3 0x288469582070a59 0x166430e86010c06) (w 0x80429649758af2 0x62470549a99a56 0x2e962cf8c9093d3 0x37f25f7c3311b05))) (q (q (w 0x6ae334850f0356 0x22da334ce470f45 0x252c2968bfd996a 0x166430b8a210c12) (w 0x88431a4c038af2 0x19a44ba86170af2 0x19a63268aca8443 0x1e2c4ba82b91751)) (q (w 0x88603f83370442 0x14ac296820717f9 0x18742b685271a56 0x236441549758b32) (w 0x166430e843910fa 0x205c1c38801101a 0x1eac40689751c32 0xdcc4c949758442)))) (q (q (q (w 0x12f4067843908aa 0x8843d58975101a 0x25d62b68ba28443 0x36525d1c69d1b3d) (w 0x12fc3354bfd8c9e 0xc544fd4c118b4a 0x16602c80fa93f7 0x19c260ec13d1381)) (q (w 0x2ff6480866f17fa 0x169e2d38db111f9 0xa1a47ec4bd17f9 0x126c2244bfd82d6) (w 0x185c64d4449817e 0x32463138d008937 0x351a603c619180d 0x187464f4ca98296))) (q (q (w 0x32d60b38d8e993f 0x1f6a608c61d1821 0x13d459d436786ce 0x2cee2b38d308fb7) (w 0x2ca65fc6591aed 0x262c4f140b384f2 0x332e0b08dec93c7 0x1eb247ec61d11f9)) (q (w 0x181c44942ef85de 0x34062fb8dea9127 0x1d3a1b2c365071d 0x654664438f8af2) (w 0x1bbe19786ee8e9f 0x37fa580c3211601 0xb0c3844cc98c3a 0x32d630e8cb48e13))))) (q (q (q (q (w 0x224a059c4410165 0xc246ea489382ca 0x319e3128c669a23 0x349618a84c31915) (w 0xe3e5d48603071d 0x2cfa45cc8b900fd 0xa4c4ba4b3f8662 0x376a698c5991806)) (q (w 0x34c43c54d478872 0x34c665c861718ce 0x34c46a9ccb70f19 0x1eba698c2211972) (w 0x254c40245938b26 0x164c03f49538f5e 0x19c43278e2e8b27 0x35de4808d6b8cde))) (q (q (w 0x22b26c1c37d0a5d 0x20243b14c239846 0xbbc30b86c28ec7 0x164c32586230cb2) (w 0x2fd2177cd311172 0x9442f346c38272 0x15f43b148b99c06 0x6ac63a47638ac6)) (q (w 0x300c3a8861717fe 0x1e943d1865910ba 0x33d451887a1196e 0x34c4177807f0ec6) (w 0xad46ef88068357 0xbbc1c38d4685df 0x1d8c6f488351022 0x1d8c0d58c2300fe)))) (q (q (q (w 0x374a0d5c07f1a62 0x1d5c3d542ef89ba 0x1d8e0d587578442 0x218a5fac6090ce5) (w 0x1d8c431c4590cb2 0x20ac0718c931002 0x2a245e64bff8356 0x10e465184c30eee)) (q (w 0x6ae0d5876317fe 0x192c56f8b3f1955 0x2a261b184548ec7 0x7ba56fc16d0515) (w 0x18c6db4b3f8b8a 0x324c511881a80c7 0x185c21c8c0501c6 0x1fea5e6c45908fe))) (q (q (w 0x185c21c8c051446 0x116423f8bcd01c6 0x90c6ac82f0979b 0x4f446f8343047e) (w 0x20743a081aa97ff 0x2f34400882b0996 0x170c1e98a56979b 0x308e31188e70b82)) (q (w 0x308c4f184f707a5 0x2284583862317e2 0x308e5e6822114b6 0x34c630f82fb03d5) (w 0x7bc43e820b052d 0xccc30f88bd11de 0x1d746968d311482 0x22a44508185057e)))))) (q (q (q (q (q (w 0xcdc1878aab160e 0x6ac061822100fe 0x8846298c23179a 0x325c5bc487d979a) (w 0x2c842e0877713c6 0x2de61998df2917b 0x171c5bf4bcd89ee 0x2b625bfc5270ade)) (q (w 0xb625e830f005a 0x147256cc1470a39 0x314443e4c238852 0x30c0164c978442) (w 0x325c110887d0356 0x199427b8ca6805b 0x1bd424d84b70b42 0x33c3a88daf1aee))) (q (q (w 0x192c0d5861716ca 0x28c401685930c46 0x6aa110c1ab0772 0x217445c449b991e) (w 0x1d4447e84bd0cb2 0x1e9c05685630936 0x6ac110802d019e 0xad422c8de28443)) (q (w 0x6aa24dc02d0442 0x126c11082b5077e 0x8863ab81ab805a 0x21bc5838dad1179) (w 0x1ddc518830f1056 0x8840d58801005a 0xefe2cf8c74805b 0x88401681ab10c5)))) (q (q (q (w 0x132c56d8740805b 0x8862b5878a8357 0x25fa24dc02d00f6 0x27a434245938676) (w 0x199626588d918ba 0x1bd62cc861d1931 0x19923abc3e306f9 0x18046e34665863a)) (q (w 0x23bc25088691712 0x14ac1b9890908a2 0x218e2cc861d0a4e 0x1bd61b9830f0de9) (w 0x149c4ba82071a55 0x18742b18b9b040f 0x218c5cd48698b32 0x10e424d890910d2))) (q (q (w 0xb403d89910ac6 0x36ac49785388937 0xcc463c84ef0a73 0x192c65585bb1456) (w 0x218c0b1855890c7 0x1fc4a985bb0c52 0x126c016807b0ac6 0x7bc2d087c890d3)) (q (w 0x32ac5f883311b56 0x180c24d807f12a6 0x2042198c86902ce 0x201a198c331161a) (w 0x1ec19887c98aca 0x19943d04331805a 0x10e433287f890d3 0x1fc198807b0ac6))))) (q (q (q (q (w 0x52c6e84331805a 0x1b0c229873d0942 0x10e422c80cf0902 0x1fc3d183310c5e) (w 0x1f2403d4331805a 0x286a198c02d0662 0x18742cc852b06e6 0xb403d85630a4e)) (q (w 0x199443487ae8ccb 0x32d403f843910c6 0x158c198849b0a4e 0x31d2332c02d00f6) (w 0x199465a8599097a 0x179a332c3310936 0x218e1a4823d1226 0x1e92198c3f10661))) (q (q (w 0x199419883f18aca 0x2d5a198c02d00f6 0x10e45b646658c96 0x20443fc866510d3) (w 0x1fe203fc33100fe 0x1fe03f84b10356 0x327c6d486090de9 0x126c21c807f02f2)) (q (w 0x29cc0f7407f8662 0x28ba0d5c61f11de 0x58c0b3877d0b76 0x16fc2a98d128ccb) (w 0x2b9a2a9c56303ce 0x6aa37ac0c302c2 0x10e425e830d0aa6 0x1bd4016807b0936)))) (q (q (q (w 0x1f24198807f0962 0xdc2016c02d00f6 0x1c0c00780130012 0x12cc25c86091442) (w 0x5e465a8e31193e 0x126c198807f005a 0x35dc12a835a805b 0xb7c4b6407f8612)) (q (w 0x126e11f8a028663 0x7ba2a9c0850265 0xadc4cd46f58452 0x124435381008e07) (w 0x124613982888203 0x33cc2d7890b0375 0x1a9e071880b01c6 0x2cc35d810108bd))) (q (q (w 0xb0c64381990882 0x231410d805b00c2 0x9c461282ad199a 0x321a080c0e30e6a) (w 0x27a443d41998882 0x66235dc8f918e2 0x322c638845f0646 0xa320ccc0e30e6a)) (q (w 0x1aea437c2e51b72 0x4c235dc4cb01c6 0x101c202823b17f6 0x22e6021846290fb) (w 0x2ab245ec26b0bc9 0x118c43d87cd07fe 0x236607a83b68f9b 0x16247ec3d70765))))))) (q (q (q (q (q (q (w 0x88c41f405981c2 0x3863e6887b08be 0x38c63888b90331 0x6e64a681b88333) (w 0x53c1a689bb064d 0x22e608480128f9b 0x133c484c43f08bd 0x11062208cd09217)) (q (w 0x24be191818b11fd 0x27f24a6c0e71509 0x18744ba49538b2a 0x26461388bc692ff) (w 0x81e2cc856d040d 0x12a4cdc0650e89 0x3872025c3070652 0x383c2ae49e9856e))) (q (q (w 0x104620885e293fb 0xbdc5238aa716a1 0x286e26d8a2a85ef 0x22e1c0808b0829) (w 0x2fb2517ca471ad5 0x315c0f74a73865e 0x18243278ce11b56 0x26f2542c57b0b32)) (q (w 0x14924dec191070e 0x38c0dd89df062a 0x157c3048c208a4b 0x16645c48865111a) (w 0xf4c1b748658af2 0x2b9e2618462955b 0x1492186c30d0355 0x1b32292c0e315ce)))) (q (q (q (w 0xc0c6954ae78642 0x2e244468609060e 0x1d9c2f14b078b32 0x2c3612b81ee8ecf) (w 0x1d425a8c30f1be1 0x2b6c4124ab19562 0x2d966de867e96af 0x288425082dd10c5)) (q (w 0x218e2cc864b170e 0x116c4fe4b6d8af6 0x18242b0445b8702 0xf9c1f1852a93fb) (w 0x2f1e2b2881a87cf 0x118a5f8c14d0f01 0x38c0dd89df0cfa 0xddc03083b29843))) (q (q (w 0x135466987050002 0x118c21f85870802 0x209c147873513be 0xdde661838701c6) (w 0x19ca353c31d0d4d 0x1a5c368482787d6 0xc743cb46d18496 0x1924190868298eb)) (q (w 0x326624c84c0992f 0x3346683857316cd 0x3072669c47d16cd 0x4fc4e84c1d819e) (w 0x161c2b3854893a3 0x16f45244d078b12 0x344e2fe84709493 0x31aa696c39d08f5))))) (q (q (q (q (w 0x114a635c5890b0e 0x34c616e88d591aa 0xab21a2c18b0689 0x32c6a3c34511d6) (w 0x2a926acc271018a 0x26b42ab4aa58bf2 0x181c16d49ad8ab2 0x8bc50b4d6b8c02)) (q (w 0x363e2598c1a942f 0xed26cacc0d0739 0x33126ccc0fb1652 0x12cc317814711f6) (w 0x33b63158cec9b53 0x185219ac2370669 0x2e526d6c16502ce 0xb43cf4b95860e))) (q (q (w 0x36c601687609b5f 0x178a6dbc3530ce1 0x824695440d881a 0xac03e42098a5a) (w 0x21b2015c119022e 0x19c416e8bf306e6 0xb452f486d8b32 0x36f631588e69b73)) (q (w 0x3706201800f0739 0x2fda6e6c42d194d 0x13646c74bf789be 0x344e2fb8d129b1f) (w 0x37462e3839318f1 0x374e07d801901ed 0x4f45b5c24316d5 0x14c401481cc9bab)))) (q (q (q (w 0x15bc2ab4ddb82f6 0x349a6eec6250a4e 0x2ff26efcd5b00a6 0x15d46fd4bfd85d6) (w 0x378e0fc81b29bc3 0x114c01c801d06cd 0x7607b80fd08ae 0x33ea01ccab9068d)) (q (w 0x374c07d82770076 0x299401c82ab055e 0x181c30984709573 0xdb41b784709bd3) (w 0x37b603d87b49bd7 0x30fa6f8c56f0a61 0x26dc2974c3f88fa 0xa3414481690bda))) (q (q (w 0x6b43c349b785ce 0x20b26fbc79f1be7 0x59c2ae4dfb9682 0x2f944a54dff82c6) (w 0x2f962bc86190a62 0x36c2701c4b507a5 0x99c7104db19922 0x38762fe8b669c17)) (q (w 0x380a4bfc59912fd 0x341794e038976 0xf62179c16702c6 0x18f426943d987ba) (w 0x38862708dbc8c7b 0x212a711c31d19e5 0x2ddc5b74e27854e 0x2dde2d2853296df)))))) (q (q (q (q (q (w 0x28da718c64b1441 0x32ca51bc16702c2 0x4cc315840f0826 0x256606489588827) (w 0x324719c43d08a5 0x182c2e08d2c9c73 0x34b6315868b0d1a 0x2ac2721c4030739)) (q (w 0x392e3a883030c3e 0x39360b381611279 0x1d42727c38308c5 0x59406180cf15ca) (w 0x187c3a84ae582c2 0x2832572c0cf15ca 0xf9428d4e51829a 0x227644e839a9ca7))) (q (q (w 0x3956313847d08e1 0x395e06380cd0d39 0x81272cc0750229 0x136460642058402) (w 0x194c29c8c78981b 0x16ec2ba86090ca2 0x17ac23045399456 0x396e307809e98f3)) (q (w 0x17ec30483e9104d 0x606280008bf7 0x209e44489bd1a05 0x141a72ec4ab1059) (w 0x26f440d4d199a32 0x1074256850a9cbf 0x398e1c98a489cc3 0x784100820b0f39)))) (q (q (q (w 0x24a62bc89288403 0x1c9a6e1c2b71b85 0x2bd2732c0e901d6 0xfc07d4af580d2) (w 0x1a46cc4e6780b6 0x217e42f8b529cd3 0x27ce316839313e5 0xd22735c13b12f9)) (q (w 0x2692736c1ff03ee 0x2e408a49a580b6 0x1d7c2f240b5816a 0x39be17183448173) (w 0x18744bf8e011ae9 0x39c626c8c609c03 0x37c630c85271be1 0xa360fa81f30519))) (q (q (w 0x37725cec6171739 0x15462938d030aa2 0x340e2cd857b0bcd 0x124c20283e5194d) (w 0x39d611b81ee9ce7 0x1eb273bc4b7194d 0x10ac6534e79805a 0x2d8a73dc5e513b2)) (q (w 0x171465380770862 0x300c3d14e7d8286 0x39fe3d687511202 0x12fc65382fd0f45) (w 0x34743614e818ea2 0xdcc5c887a29d07 0x179c1f18ca69d0b 0x1e8c42e82fd1722))))) (q (q (q (q (w 0x23ec73f82511d02 0x1e7c3d6857f0ea2 0x39f473d42fd9cf2 0x319615b8c649723) (w 0x2d6407580e91bd5 0x39ee1848c029cf3 0x315c6534e7d8f5a 0x12fc39884b704ae)) (q (w 0x15e416e890113a2 0x1dfc3a88c030abe 0x39f43cc87ad05fa 0x22f4398425790ba) (w 0x95e12b87a285fb 0x283c6fe8c19194d 0x109c6e648bd9b1e 0x11f40a388bc93a3))) (q (q (w 0x95c3d087ad1b5e 0x33ac62f851a84af 0x138c0a38c19941e 0x317e15b8e1698af) (w 0x1e7a62bc47d18ad 0x39d25e7cc57179e 0xb342f385e5041a 0x37360a4835c841b)) (q (w 0x2d824adc32f12b5 0xcb62fc8623065a 0x1d4419689f912b5 0x17544a4432d8f56) (w 0x18d43d586230ea2 0xcb619687ab0c46 0x27e3118a27013d 0xb622eac9f906b5)))) (q (q (q (w 0x9dc1a2495b8892 0x149c6888aae944f 0x1d443ba8b8d0ae6 0x2d844de87a496c3) (w 0x1e7c19682b70efe 0x13d4377432d8f56 0xcb43a8862316c3 0x28c43d7432d8f56)) (q (w 0xc8c36c4d11865a 0xa443d54dfd8642 0x189c60587a29c2f 0x385c3d58d110f3e) (w 0x302e30c8c0a9a23 0x25a270bc4ab04ad 0x15e43d149698702 0x99c15b87fe9ceb))) (q (q (w 0x16fc4af47ff8f56 0xbf2182c9f9060a 0x16bc67284170846 0x3444318825716b6) (w 0xbf619687af0f56 0x2e4404181070261 0x9ac0a48b2f13f2 0x4ec39841498ea2)) (q (w 0x1a6c59741498292 0x130c0a4897d0e62 0x18c4255864105fa 0x95c19687af1a22) (w 0x165443c42fd8f56 0x21e62188ca68d37 0x2c2409281070f9a 0xd343a8832700ea))))))))) (q (q (q (q (q (q (q (q (w 0xd8c22b47cd869e 0x30c07c80db01be 0x1a403a87cd022a 0x1334263834f0696) (w 0x12ac17e8751064e 0x1ffc3bf87ab04ae 0xd2e3d3832d0f5e 0x12ac1a58e6b0e61)) (q (w 0xc5441b87ab04ae 0x95c19687af05fa 0x9544fc42fd8f56 0x25240a2834b9416) (w 0xbf617e8751069f 0x22723e6c619175d 0x149c6ee855900a6 0x25023ffc6250ade))) (q (q (w 0x14e2ab855900a6 0x1eac17e8c570f41 0x2f622480bc913b 0x2202224c2d90cad) (w 0x145a9832701da 0x37c45f280371076 0x31c228837306c6 0x10e42b98cb90186)) (q (w 0x33ac31289e90a4e 0x82408c4005829a 0x14742df85d113f2 0x2f400284a10ffe) (w 0x186429389e90efe 0x13440a685730f46 0x1e7c65184c3099e 0x1e845e78625113a)))) (q (q (q (w 0x196419687af05fa 0x1d443d387ab04ae 0x2f62b5807a800b 0x153c15740ed800a) (w 0x18ac3a88b608413 0x3b6076879f0f5e 0x95612a8a4715ed 0x35d217ec62d1cc5)) (q (w 0x4ec07e432d8b36 0x2dec622839c8a9f 0x195e07487588ba3 0x1a6241dcdc108e5) (w 0x282440c06100b6 0xaf4039806d04ca 0x11cc07480eb0792 0x1cc45a889e50906))) (q (q (w 0x1d4409e813b0f32 0x100c09b87a11ce6 0x22f244ec62f0812 0x142a45ec50f0a26) (w 0x13ec2508417113a 0x22f43d0489d9b5e 0x1dfa44ecdaf113a 0x1e8c2b585991c02)) (q (w 0x227473b48bd87e2 0x1284489489d87ca 0x292a57bc7a112fb 0xcbc3d7894f0d36) (w 0x383a34dc563062a 0xc422981cd0be6 0x2d408a80d70186 0x26404180d913f2))))) (q (q (q (q (w 0x1a6c098812f012e 0x1e642b1875104ca 0x4dc09d8731027a 0xf94260849915ee) (w 0x22743d684a11ce6 0x15ac3bf40978f42 0x377c1cd4097812e 0x12d44e840999ab6)) (q (w 0xe046eb4097812e 0x1ec3cf862d08e2 0x10cc4e88731092a 0x25c73984170a1e) (w 0x1dfc2b686fc816b 0x39e42ca83730f46 0x1ebc4a783af15da 0x1d4423883811456))) (q (q (w 0x125c24a84830c5a 0x128473987ad012e 0xf94260862f082e 0x1e7a05ac0b5113a) (w 0x25c05a849580f6 0x144040812c816b 0x30c53844979c86 0xb740ff81151bfa)) (q (w 0xf3c464894f00e6 0x36407480eb0f5e 0x120c24b847316f6 0x1cc42158ca70932) (w 0x1d443d3813b027a 0x13ec31783e51ce6 0x1eb405a850b026e 0x2d62508417113a)))) (q (q (q (w 0x1e8428785131831 0x211a05ace73016a 0xc746fe449790a2 0x25c05a84948a27) (w 0x274425a87a0812f 0x100c24b40b58f42 0x4f45474497880e 0x4f44be80b48d37)) (q (w 0x25c05a80050f32 0x2d60a18130812f 0x38ba37ec4a11341 0x12dc6bb86710fce) (w 0x1d4448088a9194e 0x17042788dbc8fcf 0xde400f8454908f 0xdd44cb489d82e2))) (q (q (w 0xbf62b682fc92fb 0x14124cbcb650d05 0x2d6a538c4cd0832 0x2324161865f162a) (w 0x2a0a57bc641106e 0xd9c2284a8380da 0x18ac5934b15819a 0x3ac1978a7496cb)) (q (w 0x4dc09d873109ea 0x2dee09e8af694eb 0x248e31780051245 0x146232bc0eb0cad) (w 0x2dec28345198296 0xedc0328dd896f7 0x4ec4294b91882e 0x2ebe04080a490a7)))))) (q (q (q (q (q (w 0x2ae25e7c62b16c1 0x8dc4734ab983ea 0x3066325868b191a 0x311613481431505) (w 0x3236293857119c1 0xbe01783ed06f9 0x1bd2000c0cb0001 0x221a101c2cd0406)) (q (w 0x26d41f6c0cb0036 0x26d64b380f88deb 0xca468c44711a1 0x5844bf4295852a) (w 0x2e863108ba099c3 0x243a5f0c06917c1 0xdec5bb490f8886 0x2dde31081810012))) (q (q (w 0x16a6310817f0b51 0x35c2672c02d0f0d 0x12543d54d118e36 0x375e01687f2892b) (w 0x864200848711b9 0x2a441a086830d02 0x19045c083e10cb2 0x1e5a6ecc2e71192)) (q (w 0xf6c4484dfd9192 0xd241a18667042e 0x2aa2700cbb9157e 0x197c3318aa98586) (w 0x337c22f821b0bd6 0x2ca717c0e31916 0x3d437183250592 0x36cc28586bd027a)))) (q (q (q (w 0x298c10d8cc3074a 0x2ce22084cb19ae 0x1cb207ac15517ed 0x25fa0aac14d0606) (w 0xb262cc8d751976 0x19845df83e111b5 0x198c24386411192 0x292c41b84010c82)) (q (w 0x11062b78550874b 0xf4a2a8c5f30d81 0x36b44878437174a 0xb4394816702ca) (w 0x1af60088007001a 0x2b9435e861d0ed1 0xb4394862b108e 0x3400380110c96))) (q (q (w 0x1b062b2876c8d7b 0x115c00a84a11b19 0x12ac3b284e10d86 0x34003801108ae) (w 0x13845e880148dc7 0x1d9409b81390942 0xb746448343131e 0x33c3a88621053e)) (q (w 0x59400886e30186 0x1da40b0800d000e 0x18843ad829e8dc7 0x30c067844f0ea2) (w 0xdcc0b3816102ca 0x1d442ca858e8e5b 0x59c0b0891d130a 0x1d942708d8c82cf))))) (q (q (q (q (w 0x540b384a10956 0x441b9872d0d86 0x1b8c3b4800d000e 0x59e35e8779062a) (w 0x1b040b3807b0ec1 0x25120b3c6770eaa 0x163e56a8a2b0452 0x1af61558db30559)) (q (w 0x1fc2371cb1508ad 0xaba396cd1b1232 0x7dc330475b81c6 0x32b20fbc2e90682) (w 0x1fc61ec894f07b6 0x20dc46dc22316b5 0x298e0828130921f 0x301258ac6170e05))) (q (q (w 0x14dc2204ba58c2e 0x27c615989f08883 0x29225dfc4bd1b19 0x110c6064a498ada) (w 0x24a630c892897ef 0x2a1224bc4f1092d 0x18741034a85996a 0x219630c8864840f)) (q (w 0x3782209c4f70825 0x18b473c44f78c02 0x836101820c981b 0x232554c5851551) (w 0x15a457a408d8b0e 0x9d6062827495eb 0x21f201cc31b0071 0x2a5c70044098812)))) (q (q (q (w 0x32b62b2881890fb 0xdcc22789331b39 0x137456c493385ce 0xdb46ad4cb5896a) (w 0x2a1c009800f0012 0x156411389ac9977 0x194450d4cd78bc2 0x36b625a8c089437)) (q (w 0xb746d9c5951409 0x91e17482469bc3 0x1562700c4e90a71 0x18a43048945044e) (w 0x352c6ae85f4844f 0x4dc250851a9abb 0x130c07d84511cc7 0x38c65183a70742))) (q (q (w 0x120403d8439051e 0x23da735c62f08b2 0x39ce1758a0503fa 0x190e32184870cc5) (w 0x39de216842715fd 0x347273cc02d0fd5 0x39f607e80fb01be 0x13345a483c11102)) (q (w 0x23ac5498bca9cff 0xf0473e806100b6 0x12a4251813d0de6 0x1a7c68e824c9d03) (w 0x93673e806100b6 0x3a1e3e08e6b0f69 0x2b5a55dcabb0365 0x294c51042c5858a))))))) (q (q (q (q (q (q (w 0x292256bc61d0b32 0x149c494800f072e 0x1d5c66b43978c4a 0x18b40c081790eaf) (w 0x15b46ba89750a4e 0x15e460b49298c42 0x36261598d889493 0x3e229ec53d051d)) (q (w 0x283202fc05f019a 0x2efa729c4e31ca6 0xb43f64e8989c6 0x145e26f85169d17) (w 0x12f42168dbf1b21 0x12f428e8e8b11f6 0x3a36745814709c6 0x2d6a690c3fd1a41))) (q (q (w 0x4c21fdc3fb07f2 0x272c08181150406 0x86c111854c9d1f 0x3a4e25d8c3a9d23) (w 0x3a5628d83e50a3d 0x203a6cacd951a25 0x369c0fd4e978c32 0x3a6607187f49b4f)) (q (w 0x10e44f58a231031 0x30fc74c87f51d2e 0x15fc60b4a238f2a 0x30fe3ca8e97182f) (w 0x30fc3fa80e31b4d 0x288e3ca8a23056a 0x130c27483d11059 0x2040d0890287a3)))) (q (q (q (w 0x1d1c5a9885f13da 0xa3c09b81390702 0x1894071833701f6 0x203c33b856f0a4e) (w 0x26f403484391032 0xf461e88a23034e 0x26f440c8b7f0131 0xf4441684591446)) (q (w 0x6443ad43d1901e 0x1fd4524880e8eb7 0x20ea1e8ce9707a2 0x219c2718e511ca6) (w 0x1f0c27d80d91ce2 0x27c43d68271055a 0x26f43fa862708fa 0x64429b83d10f86))) (q (q (w 0x301c407483b9446 0xa5a42fc83b1032 0x36241af81eb05ae 0x32e4061830102a6) (w 0x391c12b82b30f9a 0x217c23e87f51d2e 0xf443e1883b1032 0x311a0f5ca23034e)) (q (w 0x4ec3a343d1820e 0x217e2a2887a9077 0x21ee0f58e6b1051 0x200c26588210e81) (w 0xeb407e474190f6 0xeb6414807b115e 0x1041fb84a31525 0x33e428488390a0e))))) (q (q (q (q (w 0x10e43f0882108ba 0x1176066887b1006 0x37407d83a70379 0x132426286a300f6) (w 0x20841d680cd08ba 0x21ec40184390fc2 0x13bc61d40dd9052 0x27e42e18a5113b2)) (q (w 0x1de4597826b14e6 0x4ec3a38563065e 0x200c06e813d0f86 0x376414807b10f6) (w 0x1ec45783a111f1 0x1d0443d88031052 0x1e5206ec0dd105a 0x37ea1d3c7ad1082))) (q (q (w 0x21ec40184c30996 0xeb640c8ca301ba 0x26f43ca43a7874e 0x16ec04f43ad875a) (w 0x1944277868a813f 0x17e45dd80dc88bb 0x200c265882d18fa 0x38543e182b710f6)) (q (w 0x38c22f80dd075a 0x28c441646a38872 0x95c44582b518fa 0x200c06e83ad0d46) (w 0x13411d40dd90f6 0x1362b681a10ab6 0x114c21d843d06c5 0x17412541a188ae)))) (q (q (q (w 0x129c25786c680bb 0x11441eb8a8e875b 0x36bc06e8439027a 0x1a6468c46a38f3e) (w 0x4f43cd87a700b2 0x114c06680c70d46 0x16b202cc79f0872 0x2b8a107c20f07e6)) (q (w 0x1d4437743f3865e 0x23f41da46a38c56 0x1c7438f86cb1102 0x24c42c745b98b72) (w 0x16ec50d868d13a2 0x12ac02c458f8ea2 0x1d0662b879e80b3 0x16bc420c6411abd))) (q (q (w 0xe046cd855b0f5e 0x143cc825708c2 0x21ee07181890c5e 0x26f43d287cd0f45) (w 0x18bc00281a70572 0x10e429e82ae9117 0xaba29ec31d01c6 0x38c21c857f10f6)) (q (w 0x2b429e87a5063a 0x18bc00287990f4e 0x1ece29b87b290f7 0x16ec6cd850d11c9) (w 0x1e9429c876b19a2 0x15fc3a883810f66 0x143643d87af1332 0x1dfa131c2631619)))))) (q (q (q (q (q (w 0x3a286c50d1116 0x51c5084539896a 0x1ece2fc86868ed7 0x2922286c50d0e81) (w 0x17f46ca47418c32 0x222e72b86cc90f7 0x2682457c65708e9 0x311439848e58956)) (q (w 0x12ac28584170846 0x143cc813d04ae 0x23f628687a10c5e 0x95c32b88e518c1) (w 0x143cc813d0c4e 0x23f428687a10c5e 0x46c08f8bf891cb 0xbc4ae860f023a))) (q (q (w 0x1304482852f0a5a 0x5ec4728659194e 0x186432088c905ba 0x95c25586270afe) (w 0x14ba08dc50d0f42 0x5ec08d859b06f6 0xf0208dc7a30afe 0x170449c411f849a)) (q (w 0xe7472186190786 0x196470e847116ce 0x3344001862704ae 0x46c3d784f50afe) (w 0x143470b87a08237 0x24e62bf8b6691fb 0x3c1ea8b0f0cbd 0xba4266836f072a)))) (q (q (q (w 0x2d6423a800b08e6 0x195c46485071162 0x24e43d78641063a 0x95c3cd87a70ea2) (w 0x239408d88fd0c4e 0x1e6428687a1027a 0x1eba005c62f000a 0x268400548e59272)) (q (w 0x18bc0028799027a 0x2e28687a111fa 0x17f408d8627115d 0x23f4491400b8016) (w 0x130c08dc50d0f42 0xae431c400b8016 0x2c73a87a30c32 0x2e31780050c4e))) (q (q (w 0x18bc00280590f31 0x14343d082570016 0x95c61488e480b3 0x1e8431780050f32) (w 0x1dfc005879f0a1a 0x2ada005c29100b2 0x15e45b340598956 0x1b3c68842918c32)) (q (w 0x146af87988c73 0x22be12b86410c5e 0x1ebc5a08d25013d 0x1e8412b879f1852) (w 0x18bc00287990a1a 0x13d45a048e58ae6 0x932491c50d0f42 0x14343d0813d0f36))))) (q (q (q (q (w 0xf0431780050f32 0x46c26684c71566 0x1e8409e879b0f4e 0x18bc00287990a1a) (w 0x46e47289230f5e 0x1434005845908fd 0x295c2ce8c848017 0x15e43a884f514a2)) (q (w 0xb841748a0091cb 0x141c26388af1192 0x108c39888e50f5e 0x1e6c2858417083a) (w 0x1e6428687a1027a 0x46c3d2862f000a 0x2c3cf88fd0f46 0x165c0f4400b84ae))) (q (q (w 0x1e7a08dc71b0782 0x188c31387af1852 0x143cc82570016 0x1628687a10c5e) (w 0x265a005ce6d1409 0x198a12bc6f10e46 0x1436320894f1552 0x2bda457c56b15d9)) (q (w 0xfdc1c848e5889e 0x34741d983b70dda 0x19dc076439181e2 0x23f601782108ddb) (w 0x248e2ce8c6302ea 0x24e625e888d0f45 0x142a4d0c5ff0ce5 0x8642a6487d90fa)))) (q (q (q (w 0x27b67488347042a 0x12b62568b2d0a09 0x46a508c48308e5 0xdd45894a238d9e) (w 0x29ce1848a0a9493 0x5140028751057a 0x292620e8a489527 0x1334263879b161d)) (q (w 0x2aa625587a716f6 0x17cc22b851314b1 0x1e9c7308cd907be 0x2aa40ff86410956) (w 0x1904331865f03fe 0x1eb455bc4ab1553 0x1dfc37687af1526 0x1a546ad46ed8f42))) (q (q (w 0x1e8c61487a50f5e 0x36bc24a83a70ace 0x143bf87ab0f3e 0x142b587aa874f) (w 0x2ca42a544958efe 0x17cc21b85ef055a 0xe7e1cf869a8d2b 0x2dcc32f8cef0c71)) (q (w 0xe7c2a585f10bd2 0x1e9c0c8869508a2 0x35d21cfc4ab157e 0x1a442fc863f120a) (w 0x15b429389ad045e 0x11443d18d7906e6 0x18e63d787a50b76 0xaa4549c31b0d2d)))))))) (q (q (q (q (q (q (q (w 0xde46b883450e2a 0x356c4788cd695db 0x1e8c2dd856d0a4e 0x197c677859515da) (w 0x18e42f985eb087a 0x13d424a839f0f4a 0x1e6c3d387af0c56 0x1dfc2558abf074e)) (q (w 0x39fa1cfcab70f32 0x4f45ff8a4914ca 0x22c42b5879b0f4e 0x1dfc00287ab063a) (w 0x2f0c27a87e6892b 0x1eb424a87af108e 0x1bb43cc83a7073e 0x348446e439f8f42))) (q (q (w 0xc74191850c874f 0x2aa43d044958956 0x2ac56383628c73 0x65c13c83628157) (w 0x148c05582af0556 0x187465f852b0aca 0x1e8c42e83730af6 0xe7c3d3845308a2)) (q (w 0x2ae3d680050f56 0xecc20e801906cd 0x28cc3d24019875e 0x1bb60c483810a8a) (w 0x22f42b283d511b9 0x143d5879b0f4e 0x6437687a28fcf 0xfc1b181a10fce)))) (q (q (q (w 0xaa41558681043e 0x2ac2f985eb087a 0x1e844588a710f4e 0x52200cc6390f5a) (w 0x105c28585050986 0x1e8c42e857b186a 0x1e6418a839f0f42 0x643d08495063a)) (q (w 0x2ae2cd85e08033 0x4d4339810d0265 0x33cc261863f01b2 0xcd411c86850d02) (w 0x1e6418e86770b5e 0x10ac43c410d83ce 0x238c2668e808293 0x178447d81490e62))) (q (q (w 0x1e6c3d38251021a 0x1eb430e8be70f32 0x6425087a10956 0x38a4339410d873e) (w 0x187408689011646 0x1eb4250839f0ea2 0x1e8c3d080190956 0x526255885c821b)) (q (w 0x43421ec57b0f45 0x1e841cf80190292 0x436713889e8033 0xe7c3d285750d75) (w 0x36bc3d68837021a 0x1e8400c879f0996 0x158c35d83f0821b 0x1e8400c879f021a))))) (q (q (q (q (w 0x393a00cc0050f56 0x4363d084c901c6 0x374c34f80b31981 0x2ce07180fb0e86) (w 0x2bf20a4cc310f31 0x69c3cd87a70166 0x1e845db810d073e 0x2ce22c8daf0f5a)) (q (w 0x2cc280813d1c5d 0x36bc3d687a10f4e 0x4f40a440b388b2 0x2cc282850b0986) (w 0x643d7839f0ea2 0x36bc3d684ab0f42 0x1d62059c7a108b2 0x29e43d7410d88de))) (q (q (w 0x526059879f0032 0x99454186570219 0x29d420b8731065e 0x13d428281370276) (w 0x5243d684ab1656 0x643d7839f0f42 0x3a02086c0b30f3e 0x1e9c28385090832)) (q (w 0x4343cc813d0f36 0x2afc511410d8f42 0x15943a741499772 0x1e940a4831b068e) (w 0x274c0f48595138a 0x398434d841707f2 0x1e6c3d387510956 0x2cc00c87af073e)))) (q (q (q (w 0x1e6409e810d0986 0x52600287ab0f42 0x1ebc1cf8b6d0f45 0x5243d687a10032) (w 0x5263d08799027a 0x1ebc05986a30f3d 0x52408684c30032 0x23410989ac8033)) (q (w 0x1004170856d0a4e 0x20dc1d287a30b5e 0x1e9c3208a4b03ee 0x18b43cc831d0f36) (w 0x1eac735879f0f4a 0x2232059c019000a 0x12f43d1810d840e 0x643d280b30f5a))) (q (q (w 0x1a5c357889c8167 0x7cc11f85f304ee 0x64457a8b3b119a 0x1dfc3d380690166) (w 0x2ce00287ab0f32 0x6442b3896910fd 0x322c3cf4149863a 0x81e00c84c309c2)) (q (w 0x81c2c7856d0f45 0x81e05987af0032 0x81c1cfc4f90031 0x81e05987af0b76) (w 0x29f43cf838119d1 0xabc2f880d901c6 0x159c1cf88510552 0x64427480050f56)))))) (q (q (q (q (q (w 0x182c4fd439f8032 0x1e7c154862b19d2 0x36407183810be2 0x16bc685854d0a92) (w 0x159c0c88019073e 0x81c3d280050f56 0x2ce3bf80b30f5e 0x64270875114ad)) (q (w 0x11c0d242078c56 0x5d40e581d1073f 0x81c3d1825d0af6 0x170c05980050576) (w 0x13ec1f88376840f 0x1eac3cf87a50032 0x19dc1038377800a 0xdde33b8376840f))) (q (q (w 0x36ac4e8843d0bc9 0x18ac34386530ca2 0x1d44103837709c2 0x3842103c0b30032) (w 0x16cc2d8894f17b6 0x1904525859503ee 0x1e8c2bd88850bbe 0x1e94059879b0f4e)) (q (w 0x1e6410387af063a 0x232c09c873086ef 0x1e64059823d04d2 0x81c3d7837708df) (w 0x1256077845486ef 0x1a0416e85eb0686 0x12f474289391c46 0xddc2d78a4b0f5a)))) (q (q (q (w 0x6410387af063a 0x24d2103c0b30f32 0x388c34080df0722 0x2e442f24377863a) (w 0x279c45e83770b5e 0xb425e8e8508de 0x15d429b80190f36 0x1eac3cc80b3040e)) (q (w 0x12345444377800a 0xabc07785f301be 0x1cb410f88cb119a 0x100418e8a65011a) (w 0x2afc25788608723 0x20dc200839103b2 0x1eb43208a4b03ee 0x1e6c3d3831d06ee))) (q (q (w 0x76610385370f32 0x81c0ec8e010f5d 0x2ce00c87510166 0x2cc4e8865119d9) (w 0x387c3d141d98032 0x13843a88b6504c2 0x10f405980190f5e 0x1eac735879f012e)) (q (w 0x2cc076877f000a 0x76460440ed8032 0x39ac3cf84e101da 0x1eac00c80b30f5e) (w 0x302405940ed800a 0x76600c84e30032 0x243c1ea843f074d 0x117c2318b5b1096))))) (q (q (q (q (w 0x53428e84c310ae 0x1e7c6d780e30f5a 0x2cc3cd87a703b2 0x620ecc0ed0032) (w 0x36a43d5420790ae 0x23921bbc019000a 0x23ac38280f909a6 0xdd41bc86f30d96)) (q (w 0x13ec3cd87a71cd6 0x143d580650032 0xed41bb87ad1a42 0x12140328207076e) (w 0x10cc21689d10e62 0x2cc19b81d9082e 0x340a0ecc0ed0032 0x99c42b8207885a))) (q (q (w 0x2cc3d1856b0efe 0x76400287ab0032 0x1eac735879e86ef 0x37d21c8c019000a) (w 0x149c2fc865518da 0x110c1bb83d0874f 0x81c17e8ca7074e 0x18b400c80b304ce)) (q (w 0x1e8c2b5877f0722 0x158c00287ab07e2 0x38220ecc75103b2 0xdde0d0820781be) (w 0xe460ec84bd0031 0x178c1ad85af1a99 0x253c15e859504ce 0x190433182dd1416)))) (q (q (q (w 0x1d440a683910f5a 0x128407680190166 0x1600281d9012e 0x134c6dd8d1d0e1d) (w 0x338c66f4019959e 0xd9c22a409781c6 0x3b62078d3a8167 0x19b20ecc18b1575)) (q (w 0x13946df439185ee 0x9ac4d18b3a874f 0x262400243f1847a 0xc5469787ec881f) (w 0x954446835b0592 0x1fac18487610c3a 0x3724338443d8f0e 0xc24133835b0ec2))) (q (q (w 0x2a14510446f887a 0x12cc25c8db90fd6 0x10f621e830908de 0x297a237ccab0fd9) (w 0x12264c4b30972 0xf744b743038606 0x13e63b089f887bb 0x136e26d84e514bd)) (q (w 0xc740c88b4b0d01 0x163e06d8b7489cb 0x18e6293856d1741 0x2bfa2a8c5511299) (w 0x2bfa32bc4dd09ce 0x1052351c4f309da 0x8ac053409b8136 0x27420a422b8852))))))) (q (q (q (q (q (w 0x27640885cd0476 0x29a04dc0490135 0x1c44022804f0812 0x1a8c65187ea8813) (w 0x2bfa2e6c4c300ee 0x41c08182530812 0x50c0988a630266 0xc9c2e6807300ee)) (q (w 0xb6a129c76900ea 0x27e4388865504fe 0x20c0408aff03de 0x1da41938253010a) (w 0x94e039807700ea 0x42413f811305b5 0x2bfc0f787110caa 0x1da404280830102))) (q (q (w 0x1734039807700ea 0x1fe4649809c8213 0x14402787eb0456 0x2bfc38880eb008a) (w 0x41c08181ef01b2 0x4240988a630266 0x1dc03a81430ed2 0x1faa04ec5cd00e6)) (q (w 0x1543fc80eb1462 0x26c05384030852 0x7bc19a822f0452 0x1563b48bef1022) (w 0x190421487d10829 0xb4518880f0ff2 0x34f448180eb0fd6 0x204418a805503ce)))) (q (q (q (w 0x1fe202ac76917de 0x10cc4088a31196a 0x2fbc4088a310ff2 0x2bfc3b48075013a) (w 0x4b407587eb00ee 0x50c02a8aff020e 0x27412985cd00ee 0x2b43c5405580ea)) (q (w 0x26e404853d137a 0x10a41cd89fd1171 0xbe41018335014e 0x68c03881af0226) (w 0x2b605d807300ee 0x189405682b51941 0x1c443b4809b100e 0x323c30d80cf00e6))) (q (q (w 0x28c43fc8e6b101a 0x7ec3f588110f72 0x4b406c80e90fd6 0x15438889cb0206) (w 0x94c2e680730286 0x1da403a809d17de 0x304088849e80ab 0x1c4422382d505a2)) (q (w 0x2040928aff03de 0x15409480850106 0x1dc03985cd013a 0x27e202ac76900ea) (w 0x4f4574409b8656 0x2b60828262813b 0x195c3b48045025a 0x21421480a50146))))) (q (q (q (w 0x51c25a84bb15fe 0x29453182628177 0x51c21487690cae 0x12d425d8aff010a) (w 0x2b408a40c180aa 0x1c4401280c10406 0x10a40528e8f0146 0x12d457f808500aa)) (q (w 0x1da40a384bb0cae 0x289a02ac0550176 0xd2c4a440ad84f2 0x30606e87f48177) (w 0xe8a084c0cf0ef5 0x2912088c5ff0bf2 0x16743ce411389ea 0x68e1a683270656))) (w 0x26a20d7c3510609 0x16ec22041e78ba6 0x453 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950940997263366),(2,1474612),(4,119860593524869),(5,4686035980413802225696),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,1382790499314526388742070898432938069822291974),(14,3911124117678197047316),(21,66498447197157976790220944),(22,2072663),(23,1613965),(25,9003056068993060470933),(28,35737282281494),(37,9408979023550479835298),(38,71939609694261269792940167),(41,74357719601440902302081201),(42,125359426871441),(44,68725987008580),(46,91880170278820815613009925),(47,2751643653),(49,35736879546385),(51,1112492474403037348),(61,8121024599),(63,76473561092631299206955168),(67,837764099563708551),(69,8781650092566125076551),(70,4095636594410358423596),(74,88255421988844984502124548),(75,69826438160422),(76,1148544913942167758),(77,106115691421858),(78,103910358917182),(79,9408961001457939103841),(85,8781695140107338227888),(86,32038969419713175794016260),(87,155037179535383),(89,32039412254174128237494276),(90,999903581216841870),(91,69826370871355),(92,71939646596776407676010630),(93,106115221438624),(94,8120885289),(96,16913186940),(110,16912449623),(112,38387158331941711203450884),(114,1076487319165960318),(118,15436669071),(122,8302007728900203356305),(128,459414994304696340),(132,68725986787381),(133,9224371956933029675195),(134,9335092958719802507432),(136,9039773895311985229984),(137,1148555360644817089),(141,123315045764135049763504172),(143,3911115110478942584864),(164,549710667369640007405794762793),(170,9335065917328413073570),(171,1842008535035191302),(172,9408708773487171616928),(173,311994441502525245713119985710),(174,130307497435268),(175,609138741206458775317888958598),(179,1148523470914871417),(183,1315075283132653572),(184,1315079681447600132),(187,9335065917328412975266),(193,810742502202318980),(194,1026915284316102788),(195,4706083584322330994628697534021797),(204,4685932413567103205380),(208,477432143270805510),(209,628943666141044532477641040034),(210,126455515504774),(212,292768064666509353),(213,9335043392732535292066),(214,1026920227353051177),(215,623991906020791995925702058146),(220,257511175171498902040569094152),(221,5839044670),(222,5839044630),(224,139104060448956),(226,139103322226904),(236,468401852191678500),(239,37480611406061045989883948),(242,1319612968828518444),(243,604186981049308247016756093096),(244,8389492827),(245,138555177050236),(246,53330676457494),(247,102266259734690),(251,563017027993190445),(253,5838651412),(256,1144041864137384101),(257,105016045478050),(258,9003042556542897758381),(259,163847),(260,74357129229057803178983462),(262,1044949475578585250),(263,138554371768461),(270,3355828239),(272,125355600846953),(275,631425288912419899384035377314),(276,1148554809681158270),(282,67102983767830900373586054),(288,1148555359436914878),(291,68723839180817),(294,27448066080),(298,1139536612759576738),(299,2576168109073645555594934409068610),(303,105561505751093),(305,102266460979345),(310,57177826205732),(314,3557064723),(318,14429888659),(320,8707709976289488437393),(322,1787965338097451012),(326,29140346839060),(327,5839142982),(328,140204444524760),(330,73753035317191152787431573),(331,846777897163456660),(336,1148555359436914863),(354,4094124054),(356,1139544861647347933),(363,105015844151461),(364,9076897086833086128283),(365,1126004373065261234),(375,1117016417612955768),(376,37480611392548597437677612),(377,1108013067185864867),(379,76473265890690621108625570),(382,127008962699471),(385,139101174472756),(390,1139531664151920802),(393,562985691710398512),(396,14905541226988472623148),(403,106115691282594),(404,1148524020670759074),(406,1099005318041018564),(408,122105418783588687511167017),(410,1144045709878091962),(418,262463237744544753136515039236),(423,12953518242),(432,80273342496835),(433,3911115110478472429574),(434,262474421489161483201370275844),(435,3911083585281550499844),(436,27381252195),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(443,58280290926612),(446,13691822212),(447,15302434948),(455,139104932896952),(456,626473226745202405267799023778),(459,9187519006129992007815),(462,126457663250566),(463,126455515504777),(466,314474552821518694062750154812),(467,1148541614803247264),(470,309517049897758597850946093072),(476,123157382692885),(479,9335092953770993459362),(480,15053020595190753755202),(482,923326993851793540),(483,68723436593188),(484,932334193106534532),(486,32038969451239472898433028),(487,986377388634980484),(488,1126023616800710866),(489,119860593524899),(492,57180846399558),(494,68727664648261),(499,9003056068993060839629),(502,3556843525),(504,64684652589798774144679977),(505,140203236507841),(509,69827377635407),(518,1062963875161890992),(519,869298643609600052),(520,1062972121566273712),(521,9408807865323961450646),(538,314468808874110320605791567888),(542,76472860089334898465882165),(544,1121527164602982526),(546,9408974512256620175567),(548,628949711360505988119847649435),(557,609136625549358371544742027314),(558,140204243116222),(567,9408979005958091751510),(569,999917878962077846),(572,3285287),(581,441403896880578610),(582,6376087572),(584,32989308690452),(586,45084540411927),(587,1148536666665394383),(589,571992889958408224),(598,563017030140936269),(600,712724),(612,9335065932723589333078),(619,8302034738402198470798),(621,9408852910117939150934),(626,572017632728326185),(635,9335183031808640229538),(636,963876435814367318),(646,38388006873149258003284014),(649,4685950410921437724716),(651,1013430876934693071),(652,8302034753247350751377),(658,1148475086497046598),(660,9408979015856448610466),(663,1062977070777794724),(666,2576128482901506729126833940480006),(668,1013431426019328135),(679,53327656263688),(680,5838807047),(681,8191286718314249896081),(685,1071984270166769830),(687,9335174023513095176360),(704,572024229798355023),(705,68726725271643),(710,68726724976693),(711,2150190453584585924434242635489284),(712,8389353540),(713,4538191810746502094868),(715,200118431744044),(723,9335097462319832858797),(724,8449626711987857039533),(725,69825297104947),(726,1135037413527748780),(731,1648378493358686254),(732,20937592543553154054227870507455594514),(740,1035933475532513344),(743,1144045712428351662),(744,631423777459952433327488295118),(746,7121298993149788831904),(765,1139535514053419196),(796,127008962420909),(797,136904768684216),(798,262472306053458114634320543810),(801,68725852823612),(818,127558852305022),(820,9335183018066892357672),(824,139104060407996),(826,4026966066),(829,9335097463419545591976),(838,140203706269886),(839,66527366086697),(841,1751936540138848260),(842,74357129228999522687541286),(843,1751958533056086060),(844,1787965337157812228),(845,68725986951233),(846,1823994134176776196),(847,1842008532686258180),(848,9999974468),(849,125359292604620),(850,3186971),(851,1044962115666501697),(854,3318049),(856,3219749),(857,3252517),(859,3350821),(860,3186983),(861,1044962115666583639),(862,10847144909993683369990),(863,1148557009912430812),(864,89618654371945),(865,4362240017),(866,1769972931565568044),(867,262472305868950137102397882384),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(871,1842030525603495980),(872,32038674262801896899411984),(873,563003284097843253),(875,8389353532),(876,32038895677780574549164076),(878,1139516821348941984),(881,3911124117678197342214),(884,1787965340110962692),(885,572025876515348512),(887,1148553159809441954),(888,14942340130748496445506),(889,14610298737421724516418),(890,3557031941),(891,3318097),(892,3318111),(893,4021867631414518071340),(894,122610378350624),(896,307041169819187842248950251586),(897,1121530463137570985),(900,2555747037490433821949160325169156),(901,80273342496875),(902,756685010740740136),(904,125354124558468),(905,864771401797632064),(912,1134987379439861884),(915,1143994578694602878),(916,963850593599782998),(917,1035908187637710950),(922,67),(923,1008886589873487968),(928,136904567431383),(933,68725986967572),(935,57181517258799),(937,936844940499099784),(939,4990062093292194452270970297450628),(941,56630687809577),(942,1117012568181407864),(943,71939646596776409890603142),(945,1148557008704020642),(947,8781713125361339580448),(949,123709555343565),(950,10939777126),(951,53330676514864),(952,1139544860909068476),(953,468430990793490473),(954,140204444541154),(962,1071984270032773325),(968,262474118076930293647676858374),(980,67102983902946036691419280),(985,1148553161353314526),(991,468427692728123400),(996,126459139006569),(998,136904701681848),(1001,9002857885867424759941),(1002,1130525566757953671),(1003,68727664730189),(1004,3557105686),(1005,1148557007630278818),(1007,1116972980930379896),(1009,37387422310420),(1016,572025879132741702),(1023,616566079173813657413963399328),(1029,11207688214),(1034,554003234286264358),(1039,563003284902903825),(1041,2398355985748044619813),(1043,136905774579753),(1047,6912983127),(1048,3557031958),(1049,101167217877125),(1050,136904567070889),(1051,69827377741886),(1052,6308945942),(1053,1134986279256858657),(1054,38388006936217795735076896),(1055,69825297276990),(1056,69827377872961),(1057,113260906021007),(1058,491573),(1059,140204712845519),(1060,468430990793293846),(1061,56631157776406),(1062,923346238124015764),(1063,5838733332),(1064,140203706269907),(1065,6509740049),(1066,8254898198),(1068,51682885394454),(1069,4161183766),(1071,38387195225429858958237718),(1073,77078356097894921062064160),(1074,1139547610292125864),(1075,1134995625105686592),(1076,53332488675393),(1077,1116981226327769152),(1078,1139536614570500116),(1079,292763115857379348),(1080,1148557007965921461),(1081,1148541614803321025),(1082,1148544913472061602),(1083,1139538264443338948),(1085,74357977846845786507894990),(1086,2535541388632694783153534759567392),(1087,4685941425713019625513),(1088,218257487446025),(1089,1112492474403037332),(1091,3557064724),(1092,136905774579798),(1093,32038969451239472898416646),(1094,139103590645948),(1095,50581091942420),(1096,262470492037476332793191841836),(1097,9408839381174900383916),(1098,1121530462735098040),(1099,1098981675520925843),(1100,75264709168100796538454184),(1101,1139548159443738805),(1102,1315096174658945061),(1104,16980336821),(1105,105015239254048),(1106,1062977069368598703),(1107,139102986543292),(1108,16980222140),(1109,1148554810553598136),(1110,1121531562716209321),(1111,66525822763049),(1112,69825498669118),(1113,1139541563179573456),(1114,1139534415481462938),(1115,13691822245),(1117,76471679389618445088997536),(1119,13691822215),(1120,1148539963320828054),(1121,53332488618049),(1122,4026966036),(1123,1071984268623085677),(1124,69827377725500),(1125,69823350833184),(1126,69823350849574),(1127,572025878327337013),(1128,74357940935341589365407891),(1129,563000534983155732),(1130,50581561843732),(1131,9408839333890665005097),(1132,468418346275315733),(1133,572025878461538351),(1134,274854729019115366590001463342),(1135,53330676531248),(1136,69825297129510),(1139,1148557009711120606),(1140,3557179428),(1141,218257487486980),(1142,17614360195767043513140630773060124676),(1143,1139514621721690274),(1145,6174179333),(1146,130304812490874),(1147,4026966052),(1148,69825498636358),(1149,16980336855),(1150,8707750515283405938852),(1151,4161183782),(1152,139100905914530),(1154,130300517498972),(1155,130300651741276),(1156,51683154124822),(1157,69825095983126),(1158,69823350874150),(1160,106115624304816),(1161,114905475416096),(1162,869298093920936096),(1163,95668787273862),(1164,8523227183),(1165,90713266470932),(1166,68725651284021),(1167,1148555360443678935),(1168,68725987065921),(1169,1031427680573431977),(1170,16712114228),(1171,12818227238),(1172,8781713155606768705717),(1173,1139538264443338916),(1174,869299193499615293),(1175,69822545518633),(1176,130857454665901),(1177,70126146709422142042578965),(1179,139652339056710),(1181,73753035317191154129739940),(1182,9003056068993060806820),(1183,1071984268556165296),(1184,101716705206406),(1185,1121523865598214328),(1186,1148555905367113890),(1187,1108005919353659542),(1188,106115221553314),(1189,9187541525778134745284),(1191,69827377856604),(1192,604184865318429912086009036892),(1193,9003042556540749717573),(1194,8389140533),(1195,1144019866925113397),(1196,1787965339506745350),(1197,9076897086833354563739),(1198,13691822229),(1199,9298230997419579277484),(1200,53329065590801),(1201,108310284828764),(1202,73753035317191151377686620),(1203,11275468809),(1205,74357940935341591244529842),(1206,14905446628855839596585),(1208,106115490054207),(1209,57177826205734),(1210,1099008066954502308),(1211,6174572597),(1212,434212),(1213,137997098778716),(1214,6510231629),(1215,139103724937380),(1216,7084360464604760604712),(1217,495453140528119846),(1218,68726725246996),(1219,68726725247027),(1221,103915996954786),(1222,68725651431484),(1223,68725651308604),(1224,56628405936150),(1225,9335083946571133788180),(1226,1139532215585603648),(1227,13503588686185123004494),(1228,712774),(1229,136349106503689),(1230,1139547607808778304),(1231,1148553160883396798),(1232,9335178530961013309619),(1234,262151),(1235,1148557009711120574),(1236,604186074354943536044875063464),(1237,139101174358183),(1238,74357719601440902301991080),(1239,3557081110),(1240,47833453740054),(1241,2751725590),(1242,92368640589844),(1243,70126147029208501911461908),(1244,9076770979996205498463),(1245,7674638263316085088398),(1246,6912925737),(1247,6510329873),(1248,2751725588),(1249,9371909852130196578344),(1251,990912327162527892),(1252,10133848102),(1254,9999974482),(1255,68727664812092),(1257,311992929939422362203222278210),(1258,495453140528414761),(1259,130300517253180),(1260,130857454641328),(1261,1148555360443678945),(1262,1040454673789214919),(1263,4058752127208035762198),(1264,10810269458237556883522),(1265,1148517422460141730),(1266,869298094524874897),(1267,1139538264174731440),(1268,1121531562514981033),(1269,136905574113464),(1270,3837386676580475330592),(1271,8117414164280642797713),(1272,1121520016703365301),(1273,8523409190731657134287),(1274,9076811514592278274246),(1275,8302025731202809495692),(1276,106115557081250),(1279,869295895300382880),(1280,314470321470415540720478142508),(1281,571992890025566240),(1282,69827377856572),(1283,3556950024),(1284,50583038468167),(1285,869298094524874912),(1286,1013428677844271264),(1287,1013428677844263072),(1288,9150593988936689303702),(1289,1013430327178879136),(1290,9187586560124268249257),(1291,869295894897680544),(1292,9150454357554480742416),(1293,140203236532443),(1294,2150190453584844214882270611390468),(1295,846777897163235461),(1296,139105000005820),(1297,309517049233599241756057387052),(1298,73753035317191151377784965),(1300,1022420481855627428),(1301,140204511650014),(1302,1022418282630906004),(1303,9335151500565344010402),(1304,8523620439),(1305,1040457422433992870),(1306,8449437547608159715461),(1307,139103590449315),(1308,8301827554674377588872),(1309,8117414159882596286597),(1310,9335151509363249086587),(1311,8781650092566125265041),(1312,1148557009710866622),(1313,8301904129064263057570),(1315,1139516821281816738),(1316,57181114834985),(1317,69827377872958),(1318,9408947485158747242658),(1319,5172623587369781914494649096257638),(1320,17114579119),(1321,9261364533069014925476),(1322,11073396756),(1324,34088216174613),(1325,16980222133),(1326,990898033511268492),(1327,981902380337037398),(1328,108312969494662),(1329,999903583431557262),(1330,507923),(1331,6510305348),(1332,69825498669088),(1333,140204712845502),(1334,1148557008100319422),(1335,68723839246372),(1336,69825498677327),(1337,1139516820946174112),(1339,981897982156210240),(1340,140204712845505),(1341,10805051408),(1342,468430992672604201),(1343,1117015317564457080),(1344,9408947493956987895931),(1346,1139548709803647145),(1347,1144034165945630846),(1349,1148541612991152304),(1350,6494033124651959435400),(1351,68725986951200),(1352,16912310332),(1353,14352044306644888666156),(1354,38085074315869460290191404),(1355,8389484636),(1356,68726054076475),(1357,68725651243067),(1358,490925348289396781),(1359,468400752680050696),(1360,1117010915222388856),(1361,69827176046639),(1362,134702926627003),(1363,106115355779234),(1365,74960485212607560323203220),(1366,65894242622850078675615876),(1367,140200686092464),(1368,1098981675520778292),(1369,6510190624),(1370,712757),(1372,262463238002880245957528911894),(1374,68725651152941),(1375,68725651284027),(1376,9408956476414948737040),(1377,1004420927289540672),(1378,572024229395554366),(1379,468430992672219143),(1380,9408974506756511072358),(1381,981897982156013608),(1382,2751725573),(1383,468430992672809039),(1384,1135029716073300092),(1385,76773910835514902993420304),(1386,1148545463832150192),(1387,1139536612960993444),(1388,123709958095056),(1389,8523702366),(1390,1116998823279165560),(1391,238718270792957957),(1392,15053020599040051101762),(1393,140203236507838),(1394,16979877909),(1395,14905541226988338266156),(1396,103908211408928),(1397,51131921465352),(1399,572024229395554336),(1400,74962477623119650682978454),(1401,1144020420103487504),(1402,6912548900),(1404,2751725575),(1405,468396903785209861),(1406,123314344747334449559617602),(1407,125358956986572),(1408,8523726907),(1409,1148557009711014095),(1410,1148557009576493229),(1411,76473561146694287958220968),(1412,932341890627543180),(1413,127008023109777),(1415,32947139699609123953328172),(1416,32947139699609123953328189),(1417,57179973910569),(1418,1139547610426122409),(1419,9334899274795613192337),(1420,16980222145),(1421,9408947493957323702462),(1422,14160724036),(1423,6376087620),(1424,1139547059999326328),(1426,74961370777932934717407352),(1427,9408947485158948569250),(1429,68725987065888),(1431,106115624304785),(1432,131400163344478),(1433,999917878961684551),(1434,7674638256168252850309),(1435,123709823770784),(1436,139103590383803),(1437,544992182982221832),(1438,69827377741889),(1439,1076474122878681250),(1440,1148554809681100897),(1441,1148553159809269922),(1442,9408947485158680207522),(1443,122408425186410819356295234),(1444,119688342092277903713206338),(1446,986391683225780364),(1447,4161232934),(1448,139100905013300),(1449,74357498236005667501834374),(1450,1098979476296196160),(1451,17046528094),(1453,69827377872990),(1454,77078097870501143609884817),(1455,77078356160925530475372706),(1456,1148553159339679906),(1457,936844940499099788),(1458,9408839394919600980130),(1460,468427692862636064),(1461,562985690569449504),(1463,468430992672677956),(1464,3837386691975785865248),(1465,56629211316271),(1466,2150190453584585924434242635448324),(1467,76473007717344430653874309),(1468,9408965512753544028335),(1469,38388006936217796809031732),(1470,1076485112491466790),(1472,563017030878896181),(1473,131407076188294),(1474,136904835399720),(1475,140204712960220),(1476,139105000005852),(1477,139103590645979),(1478,1148544911525945506),(1479,1044961021390258340),(1481,923346238124064922),(1482,139102986444973),(1483,1134999471584419880),(1484,1148553159809417339),(1485,126455112474729),(1486,16980549752),(1487,7674638263316085088392),(1488,1044961022799421613),(1489,2150098845719558045365482201071620),(1490,139104932913368),(1491,815243901531111464),(1492,136905708314808),(1493,140204444524728),(1494,1121527164602982497),(1495,7674638256168252833927),(1496,307041169819187842249151594562),(1497,1117016417478754424),(1498,1031425481885761669),(1499,563003285842878496),(1500,563000535318634528),(1502,712771),(1503,139103322226833),(1504,548917),(1505,140204712845487),(1506,9224493560170953719986),(1507,1144040757646008425),(1508,8389402691),(1509,53330676203540),(1510,1148555360443424943),(1511,140202162528418),(1512,1013431976714305681),(1513,8301967182757513920662),(1514,1040457422433755271),(1515,160532254752772),(1516,8187830325),(1517,68726725025851),(1518,1148548761964372158),(1519,140202833731774),(1520,66525151658025),(1521,8120721449),(1522,75264081897717705106325636),(1523,139104060408001),(1524,626468995062089370050976153762),(1525,140203706294462),(1526,17114456254),(1527,140200551743650),(1528,1013402285940146216),(1529,4563894325),(1530,9335151509363719110844),(1531,9076811514592278274183),(1533,95669055668379),(1534,562979093835259945),(1536,69823350931488),(1537,139104932896956),(1538,136905574113496),(1539,136904701681880),(1540,1013431976714698945),(1541,136905708314840),(1542,8523395679932774629508),(1543,999917878962151559),(1544,139105000005837),(1545,75264155698166861983916094),(1546,9076838537839242788999),(1547,1121530462735098025),(1548,77078356160953570572337314),(1549,123709958095064),(1550,53330676457513),(1551,69827377766487),(1552,572014334193623110),(1553,8302034753246746378385),(1554,5838979125),(1555,5838733320),(1557,74357129229057803783684231),(1558,16980222013),(1559,8818485025670910410912),(1561,468400752277233669),(1563,53329065574417),(1564,1071986467646464175),(1565,1135026966690889852),(1566,140201759989950),(1568,69823350849558),(1569,1013411633064902817),(1572,68725986828341),(1573,7674768869354546274440),(1574,923334691372802184),(1575,1121531562716307637),(1576,139103590686901),(1577,140204712960181),(1578,1062977070777794597),(1580,1117020816129425449),(1581,1148545462288638128),(1582,69825297104934),(1583,1121523315305357481),(1584,9076798003793396162710),(1586,1139547611432755369),(1587,139104932913336),(1588,9335178535360133562461),(1589,66527634972742),(1591,562985691710398496),(1592,51682885287958),(1593,1148517422661386385),(1594,1144006668691431464),(1595,6936754982421592703109),(1596,67625804152854),(1597,71939646596776409689276550),(1599,1148545463832068262),(1600,314468809833471633322033012780),(1601,887308094182588581),(1603,252559716987521837668862312452),(1604,68725986852924),(1605,6308945982),(1606,1139537714687090857),(1608,1139547610023649464),(1610,136904701386933),(1611,8523595835),(1612,1135030266232406171),(1613,1148557009576632508),(1614,1148557008301646014),(1615,1139536614974103716),(1617,770135),(1618,9335097462319832539309),(1620,140202833838225),(1621,140204712976574),(1622,1135033558257049705),(1623,1121530463137833175),(1624,9261373532570748764310),(1625,631423777755100336306609701014),(1627,843863),(1628,5838807060),(1629,69823915673428575969886334),(1630,76473561164710336339083428),(1633,6912925715),(1634,9150598492536652349600),(1635,4094124070),(1636,626473226191606417275875508384),(1637,1013416031379914917),(1638,5838635016),(1639,16912310364),(1640,140204444541144),(1641,9408961008055076266199),(1642,76771438557433324471173196),(1644,68727664689229),(1645,1315079681783144452),(1646,1747425245675167748),(1647,6308945958),(1648,139103724937379),(1650,139102583586856),(1651,103908211408944),(1652,9408852905719624155286),(1653,123709957972128),(1655,563017029805154349),(1656,999917878961578119),(1658,69824827367477),(1659,4027015221),(1660,53332622811168),(1661,262463237744553761983627837444),(1662,1134986279256858705),(1663,19948899517284195091136516),(1664,9113736533432499347620),(1666,1008926177124515936),(1667,544994385696464934),(1668,14905446628855973748768),(1669,495453140527923222),(1670,69825901010991),(1671,127556302340265),(1672,224307687497772),(1673,1103503968993730758),(1674,163426221028544491710826299398),(1675,314474552821478168263240687669),(1677,1648378493358686257),(1678,224854557237254),(1679,68723436593172),(1680,69827377619015),(1681,9003074085041039228981),(1683,140203236565158),(1684,9076870068535266394247),(1685,604186074354943536044875022504),(1686,77077507502623843809411206),(1687,56629010014249),(1688,103910023274516),(1689,2576168108166508387948204992708652),(1690,1148555359906750654),(1691,95668787273879),(1692,14160723988),(1695,218257487486985),(1696,66523675041830),(1697,2150190453584585937947240675246101),(1698,7748447760357436604563),(1699,8052379075887457730083442441469956),(1700,1013431426019229760),(1701,7181320242),(1702,105011884302446),(1703,292763115857453076),(1704,14462814842529937571886),(1705,126455112196136),(1706,4021858607171692167176),(1707,9408965512753544028359),(1708,982956430162043181591093911573),(1709,140203236565190),(1710,302088200514816231442559287346),(1711,69827176546369),(1712,14610384314611744227394),(1713,139103523545184),(1714,1139532214645293120),(1715,3557105669),(1716,1148555359436939457),(1717,135802438254779),(1718,139103590645953),(1719,140204511649982),(1721,13429792686196140769324),(1722,1099008066954502340),(1723,1139544860908699810),(1725,9408974510600371904551),(1726,200118431744061),(1727,9408870925062982385760),(1728,1013416031178530978),(1729,8707908163812231250052),(1730,1819512527936544812),(1731,69827377356839),(1733,2150173131189928839054456693186604),(1734,123709958094993),(1735,1139534415481471191),(1736,1035947774888738918),(1737,1148553160883462366),(1739,51132794249236),(1740,609133602644441471966393925640),(1742,563009333223759925),(1743,14905446628856040955950),(1744,563000534983155748),(1745,9150620954450769625110),(1746,57180980633668),(1750,1013431976647590081),(1752,1139547610023395491),(1753,130300651741244),(1754,57179302330373),(1755,9335115471768325136545),(1756,1139530566855147724),(1757,307041169819174327052021547028),(1758,1148557009174118615),(1759,1013431976714690720),(1760,1035947775090065607),(1761,136902151053474),(1762,1315084628981489668),(1763,9076843046387410395302),(1765,1117016417143103608),(1766,869299194036617361),(1767,53332488495121),(1768,9408884439714182652111),(1770,563003284097703977),(1771,139104865665144),(1772,38388006918186353922916405),(1773,604184865318429918686031954053),(1774,1121527164602982598),(1775,140203236565127),(1776,130304812507261),(1777,3837197513300155637798),(1778,32039854985043497655115782),(1779,131400163344449),(1780,999917878962077875),(1781,609133602681357510002217107588),(1782,963875881494577216),(1783,123709890871443),(1784,1121523316177797284),(1785,8412679167448890220630),(1787,8412679160297299820596),(1788,4362256401),(1790,9371702662907501707304),(1791,1108013067185733795),(1793,123709890871459),(1794,69823350874134),(1795,572025877991907393),(1797,1044941228771451043),(1798,1112516666678870180),(1799,11207589910),(1800,309517049787010571166598676524),(1801,38085074315869460290175015),(1802,5839003701),(1804,1548341),(1805,140202833838296),(1808,1148557009174143191),(1809,69826370871318),(1810,869298094524989473),(1813,32038674249289998237212676),(1814,9335169517714511872120),(1816,140204712960188),(1817,6174179347),(1818,37480611406061045989883941),(1819,468427692258238472),(1820,6174449683),(1821,869298094524932258),(1822,6510272532),(1823,6510272565),(1824,1139548161054572597),(1825,126457864577158),(1826,1139547607807819828),(1827,5838905385),(1828,9335151507164830122037),(1829,1139516820946182196),(1830,1099005867796832419),(1832,1013428677844271297),(1833,1013428677844246688),(1834,9187491980683735875782),(1835,222655533981702),(1836,6936754982421592703121),(1837,9187550532977523581025),(1838,1144052852273717341),(1839,1144040757645729833),(1840,68725986926624),(1841,1013431976445321249),(1842,1144032512986611838),(1843,2617507847),(1844,609133602644441471966393999392),(1845,15100485719),(1847,20771337532983820851159295846537904132),(1849,69827377405997),(1851,125359426846929),(1852,16980410582),(1853,139104932896961),(1854,224854557327368),(1855,2576128492272047056854094163738642),(1856,3911146643922805604417),(1857,1842008535840464902),(1859,1117016417008877632),(1860,139103322169489),(1861,139103657705574),(1862,139103657795686),(1864,468430990793498671),(1865,9298172444576438665340),(1866,1013431976446238880),(1867,138555177214076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d2115c4c30ddd 0x37c29a888701e2 0x23fc4c8832101b6 0x13741e842538322) (w 0x6543a7822484ff 0x876191821d0b66 0x2a6a112c6f511d5 0x86c71a42d185c6)) (q (w 0xc1615682ab058a 0x114a1a5c4ed0265 0xfbc2d6434d9c22 0xe6e067888e86a3) (w 0x31521d1ce6b0fed 0x297a1e8c59506e6 0x39ac3f644099cd6 0x111e1848b2e8853))) (q (q (w 0x15b42cc82550bcd 0x14f601687e8893f 0x323427b82c91711 0x16b6164886489ef) (w 0x1454029c0530bc9 0x17fe02881328b9b 0x179a32bc62513d1 0x26a401a837d07c6)) (q (w 0x2132376c6191296 0x18642d64705820a 0x1cb616f8cf68b5b 0x3452398c8d10025) (w 0x363a3a1c289018a 0xdec004475188fa 0x7ae0f5880286f7 0x7123acc2e90d9d)))) (q (q (q (w 0x6b400241c589c6 0x12ec25a80088ef7 0x16ec3048d348eff 0x276a3cdc7750f33) (w 0x1e763ba85bb0c12 0x1e7e2de83930ab5 0x15dc3d0c6251159 0x7ee06781fa8f47)) (q (w 0x1fdc3d18ab50009 0x1e9e0a381308f4b 0x11023d5c61b1809 0xdcc408832d01ca) (w 0x12bc2538cd48f5b 0x10e43d684508f5f 0x1354242861b0fee 0x32e468e87af0e1e))) (q (q (w 0x1e5c01680dd0e6a 0x1fdc1c483830f4a 0x1eac49b847f09f6 0xe0e3fb80e31072) (w 0x1fda26acc950f89 0x1e5c1c180051c8e 0x326408a43838f4a 0x1e961be8be48e1f)) (q (w 0x4dc08a47ad8006 0x110c0f782d901fa 0xfac2df80e50b3a 0x37c42968033005e) (w 0x21144bc82dd02d2 0x1df431280cf00d2 0x15bc29386190706 0x317a072c8110882))))) (q (q (q (q (w 0x2ea440843eb88fa 0x2a1a3d7c625056e 0x1943a488fb1616 0x33c16e88a901fa) (w 0x312409e882d108a 0x1e5c3d787c50706 0x255c74b47af81ca 0x11f460b83eb174a)) (q (w 0x3943cb87af100a 0x32bc1c140e58706 0xfae07280050c36 0xcb407e80c30e09) (w 0x7bc13d896b1976 0x2e8417e85bf1316 0x186c3be8625027a 0x11042b7852700d2))) (q (q (w 0x141c18459035a 0x13541f5880501ca 0x121c1c0e5000a 0x15dc31280e5115a) (w 0x1e82072c3830f2e 0xb9c46243838ade 0x1106262890887d7 0x13160ce824f0395)) (q (w 0x39e073838908c5 0x39226ac4f51819 0x143c3ff470599a2 0x15bc293862500a6) (w 0xaba029cc070f9a 0x2b639a82ab015a 0x39ba2e3c5c717b9 0xa1c3bec73505d6)))) (q (q (q (w 0x324068877c8f43 0x1f4649d8df08f5f 0xcce04183330261 0xccc4f1898b1cb1) (w 0x278a069c0d30206 0x1f9e199811500ea 0x1dfe3bf8def06d9 0x18a41cc0091559)) (q (w 0x1eac002485781c6 0x1fac42b873c8f57 0x21766f987e890af 0x1fe4430c1ad0f15) (w 0x10be217851890f3 0x22160c0837b1be1 0x22c439a8e7f0d09 0x4f418e89b301b6))) (q (q (w 0x227e200863c911f 0x14e2456c4cd023d 0x256c0a381170976 0x16f42df815f03de) (w 0xad431c862505e6 0x1eac23f89eb052a 0x1430d85270ade 0x18942e68052852b)) (q (w 0x37c2179c56f0a4e 0xc149852d02ba 0xad4179815f052a 0x1430d862513d6) (w 0x1eac23f856f0a4e 0x15bc29387d082bb 0x166c0838d048527 0x8bc11881351252)))))) (q (q (q (q (q (w 0x26b44ee846d08d2 0x149c3128ddd0ab2 0x11f400283830ade 0x210407241358f56) (w 0x7ac09a85af0eea 0xe0c3db85ad0a4e 0x1eac002815d08fa 0x11f40aec7f9026b)) (q (w 0x183c10442958f56 0x8262ad85570312 0x299457c8acd19f5 0xc7439a86eb0936) (w 0xe0e0c48c7e85e7 0x1e72234c7a30009 0x1545e8449b8c4a 0x2cf40a388570986))) (q (q (w 0xb406e849b01ca 0x1ee43f584690f16 0x15614a813502ba 0x15209ac98b0009) (w 0x1202ac005192a 0x186c4f5415d992a 0x1aec0724295800a 0x1eac14a8631013e)) (q (w 0x259c07e409f80aa 0x213409b80c30286 0xe5c4c582d91726 0x9ec4b582fd001e) (w 0x1431c81ef0c36 0x1eac23f8bad0b7e 0x149c312805509f6 0xa5430582da852b)))) (q (q (q (w 0x18e40f7827b1316 0x1545d685bf000a 0xdb416c8d44852b 0xa545a9846708da) (w 0x7bc13d896b110a 0x149c2b9861b0c4a 0x11fc17e80050c72 0x2eb42df84fb0f56)) (q (w 0xdf46f8429580aa 0xa5400381611c9a 0x21842b980050c36 0x11a404f8055000a) (w 0x322c27a885c813f 0x27c18a84fb000a 0x130c33b822908d2 0x1f0a114c0551682))) (q (q (w 0x1e044ce81ad1826 0x39418a8055000a 0x57404f84690452 0xb6e221847e852b) (w 0xe5e398800f1071 0x3943208de70529 0x2eb443c44678452 0x11a427d800508ce)) (q (w 0xe5c5e2446780aa 0x9ec16a896b07aa 0x2eb42d78335111e 0x1fd40d682fd0a4e) (w 0x186c31287951042 0x574234809f000a 0x15411480e5052a 0x13cc104415d88ce))))) (q (q (q (q (w 0x6b456589dd0b7a 0x296c2d688a108fe 0x1eac002862502ba 0x15cc18a805509f6) (w 0x322a0aec09f08d2 0x8a4072815d0996 0x15602a809f062a 0x2be45668d1d0509)) (q (w 0x2e2c6dc409f8e6a 0x185c720415d9cf2 0x67462141ad80aa 0x7bc2e585590ffe) (w 0x1d840ae81ad0c9e 0x15bc29385a70f9a 0xa0c0168e7908fe 0x34aa0aec62500aa))) (q (q (w 0x169c0ae85a509ee 0x15bc29387610c2e 0x39e402a8283005a 0x57673c86170592) (w 0x338430b84f70b59 0x26ac69b847a835b 0x1e7c2de8e5b0d46 0x2c6447d8aff13ba)) (q (w 0x6b40ae847d0c4a 0x1cba104cb150ae6 0x1fe2114c9670a9e 0x6b40ae847d0412) (w 0xa1625f83be8413 0x2bfc58586c30e79 0x1da43dc88fb050a 0xa0c63382090572)))) (q (q (q (w 0x15406781ad02ba 0x1cd46a386c882bb 0x5745d241ad84e2 0x8262768d0482bb) (w 0xa1613887a10559 0x301c14ac15d101d 0x1674376897485ab 0x79c0a2835b064e)) (q (w 0xa0c2df870313f2 0x18640ae877900aa 0xa545d6856f0a4e 0x376c2aa847a872f) (w 0x30ec2e982db09da 0x37c4149852d06fa 0x3643ca897902d2 0x18942de8831183a))) (q (q (w 0xb5402a815d09f6 0x2eb42b785270c32 0xa541cb87c3027a 0x246c4a8429582ba) (w 0x15bc3ba80e50c82 0x33c13886190a4e 0x31243dc80550956 0x131216ac29500aa)) (q (w 0x7840ce824f030e 0x93e16e8e24830f 0xb6e2bb82b71a1d 0x6b21cbc0cf11e5) (w 0xe5c3ec80db125e 0xbac17188090f16 0x39416d84ab0212 0x29ea0d6c055052a))))))) (q (q (q (q (q (q (w 0xcdc09b80fd00ca 0x6b4197879a85b7 0xa0c376852c835b 0x15bc293861900aa) (w 0x12ac0728907072f 0xa54312877513d2 0x39616a81ad0a4e 0x2834239840315fd)) (q (w 0x6b606c84e31ca6 0x2bfa07ac0f51369 0x33c0d680f51ca6 0x54c23e8a1300aa) (w 0x27e471d40f58ff2 0x15dc15b8e0b030e 0x3d602a828301ea 0x5145a641878cae))) (q (q (w 0xc5a983931a0a 0x37c4149802f0f4a 0x21140b482dd0066 0x154141862512f2) (w 0x3d42b785270c32 0x11f46034003830e 0x31ba001c0f50006 0xb9c18e88c91cc6)) (q (w 0x3d46a48c1a81eb 0x30142fe84e313e6 0x5740f5847d00aa 0x3d623e87050006) (w 0x7ac02a89550f6d 0x39400180f502ba 0x1eb2072c7eb0007 0x14c1cb815f0b36)))) (q (q (q (w 0x394293856f13d2 0x154141862502a6 0x25543da40538006 0xc3fa805500a6) (w 0x11fc605405382ba 0x1fac00180530c4a 0x356465c40038006 0xab40c587350d92)) (q (w 0x1982029c27101c6 0xa072c2eb153a 0xe02a80cf0962 0x14e1388bfd00a5) (w 0x17e46898d5710f5 0xad4002405589c2 0x5761b989b681eb 0x1c4a0afc16912a1))) (q (q (w 0x2a4a074c0e901d6 0x189c4fa4187862e 0xa4e2138aca835b 0xa5639789671c6d) (w 0x42e22184ed0215 0x2d8215ac7db0009 0x1216ac6270e9a 0x17e408943978602)) (q (w 0x11f402a8cd2877f 0x2b2a233c6230006 0x32dc3c3446989d6 0x1d3411584628937) (w 0xc3c683870c46 0x8ae16a878701c6 0x1e1a16ac2b30009 0x1e5c5d48627183e))))) (q (q (q (q (w 0xd4c09844b18456 0x300c1c782370472 0x2b2c2e784930932 0x179c2ef83e5080e) (w 0x15e4432859904aa 0xc3a687950f16 0x2cbc11442378456 0x33c46982dd0346)) (q (w 0x12ac25882b3000a 0x1e2411580030e9a 0x8a63c58579046e 0x1e3424d87410f15) (w 0x2f9a114c2290006 0x211c565422b8942 0x339411bc4bf096e 0x167c2348b268473))) (q (q (w 0x8e433888470b42 0x339431583090e9a 0x178c31f89048473 0x1d3437742b38d0e) (w 0x9ac62543538c56 0x13d41a9438f829e 0xc044228004880f 0x101c3cb446985ba)) (q (w 0xc0618082bc880f 0x1d3405d8aa7155e 0xb0405dc1450452 0x11e41c686bc8933) (w 0xc9437086e50d96 0x86c2f584ad0932 0x31c442c845f0086 0x1e3c3c1844108c6)))) (q (q (q (w 0x1e542038787066e 0x216415587970472 0x8e6203878701c6 0x2ec37782f51ad5) (w 0x1e5c261832f0e9a 0x1f4c00240bb8472 0xbd65538aae8473 0xe3603080cb01f1)) (q (w 0xc061ad830106b9 0x101e0ca81971115 0x39ac3c384e106a5 0x2ec3c482290f26) (w 0x23ec56540bb8f2e 0x3da115c22b0b3e 0x1e0c5a480fd1a7e 0xbf411043538f1e))) (q (q (w 0x2cd403842219736 0x1247214441814e 0x3b403a89bb0142 0x3b472184408143) (w 0xc9c083812a8883 0x14405384311b82 0x53c05084410092 0x1d34076829504d6)) (q (w 0x1ec3c340518702 0x273c588894e8257 0x131c32084ab0fe2 0x19ec3ca414f899a) (w 0x1e0c3c5856d029e 0x2e5a220c0bb0f1e 0x16bc463422b8456 0x127c3ca8b5b129e)))))) (q (q (q (q (q (w 0x15b41158505082e 0xe4c13584410f16 0xa543a6807b0f0e 0x1e4c1c080bb00a2) (w 0x13f412b40518452 0x2c18c422b8832 0x9f45bb870c8017 0x1874196425791f6)) (q (w 0xdcc5b480b28633 0x3f4030805b0632 0x2b2c12b8005019e 0x1e2c3ca88fb0a4e) (w 0x1e3c1c983990956 0x1e041c083d9027a 0xc3c9812b00a2 0x2d8c4c58aaa84af))) (q (q (w 0x3034039818101aa 0x1ec24187870f16 0x105c27d874d000a 0x95c28384c30a16) (w 0x1e0414a8143027a 0xe04001879300a2 0x1106067801c8633 0x107420c878f0632)) (q (w 0x1e0409e82570a16 0x34741a9425780a2 0x1e0c55983c113a6 0x1443c0813d0f1e) (w 0xdcc10280a08633 0x2b3c6d28bef0a46 0x36418c87970266 0x1d3407b848d06a6)))) (q (q (q (w 0xa540a1807b01da 0x95c3c6813d1566 0x1e04261878b0c3a 0x8163ca838100a2) (w 0x326c38683951595 0x2d2455587970302 0x1434c827d061e 0x30c06680cf018e)) (q (w 0x1e1c47d862f040a 0x187409e8ab300f6 0x1e3c02887810f16 0x4f44d287950f06) (w 0x298a102c0510f02 0x237c56583150816 0x28c11e826300ee 0x15c0a188fb014e))) (q (q (w 0xa5412b80ed0e9a 0x1ec3c387950702 0x4f41028509082e 0xeca051c0510f02) (w 0x81428380a315d6 0x1443c0813d0702 0x1b3c68885828147 0x13f455f8bb91122)) (q (w 0xed43df84191656 0x81609e89ed0766 0x1b3c2c1871b0b2d 0x106420e88910633) (w 0x4f42858abf1772 0x28c09e89ed0956 0x1443c082570f1a 0xd4e3c1878f0702))))) (q (q (q (q (w 0xd2446f82e91b09 0x1bc40a180a7047a 0x33e425284170832 0x15c1a985070a12) (w 0x1e0c14a80a3040a 0x1e0409e83810f1e 0x95c076878d00a2 0x28e09e878080a3)) (q (w 0x137c21384bd1811 0x170c61c8688840b 0x8a430d898084af 0x31243c042958956) (w 0x2e1431943498452 0x14ba14ac2950c4e 0x7c40bf859712c6 0x102e27a8b4286a7))) (q (q (w 0x1e0c126871b06a6 0x1e2c09e84ab0e9a 0x143c585790b36 0xf5411487810692) (w 0x131c45643498c4e 0x1e3c3c184ab0a0e 0xf541148781027a 0x34ca1a4c3490f2e)) (q (w 0x190446482e905c2 0xd243ca43538956 0x31c1b284608693 0x38c2298bb7019a) (w 0x8a43c0878f027a 0x10e4001878d07aa 0xd243c387950956 0xd9617388d28693)))) (q (q (q (w 0x2b2a051c2290145 0x1cbc5ae84850b82 0x373c20b841913a6 0xa54318869b1656) (w 0x11643a687830cee 0x1e043c784ab0c4e 0x22c41a942958452 0x1e343c1879718ea)) (q (w 0xd4e11487810006 0xd4c14a8bab0f15 0xd240518ab30f2a 0xf2c27585d08147) (w 0x124c2798aca852b 0xd4e25285068693 0xa4a22fc5f914a5 0xa4e0a98c0919d6))) (q (q (w 0x3082230c3270db9 0x12231c3870aca 0x5f4002430b8616 0x5ce0b9800482fb) (w 0x1214cc2990009 0x20cc002429d853a 0xa6e14d800488f3 0x1217fc2ff0009)) (q (w 0xa5c002429f853e 0x35e14180d6852f 0x1206ac0d50009 0x188400244938c3e) (w 0xac615880048933 0x1213dc27b0009 0xbec00242f985f2 0x5e60bc800485f7)))))))) (q (q (q (q (q (q (q (w 0x120bfc17f0009 0xa0c15e41818302 0xae614182b8857b 0x60a15dc2830575) (w 0xc3c00241838506 0x127e1418980861f 0x12258c9ff0009 0x23bc00244c5943e)) (q (w 0x14e651a800489ef 0x122a7ca290009 0x9f40024555945a 0x15be555800484fb) (w 0x122b9c8710009 0x2d7c0024577968a 0x5660ac80048b4f 0x122d6cba70009))) (q (q (w 0x2ed400245cd9136 0x186e62980048ba3 0x122afc2830abd 0x3144002461f98e6) (w 0x188e1418c828c43 0xee2033c0670009 0x224c00243b98506 0x18c64f180048c4b)) (q (w 0x12319cd810009 0x220c002465796aa 0x1a8e68080048cf7 0x1235dc8970009) (w 0x329400246cb906a 0x1b863b180048dbb 0x120d5c1ab0009 0xa0c5f2430d861a)))) (q (q (q (w 0x1bb614188988dcb 0x12381c9f10009 0x16a4002415582aa 0x1c165d080048b53) (w 0x12086c2830219 0x313c00247319252 0x79e14181e68e7b 0x12141c6390009)) (q (w 0x1f9c00240d381a6 0x1642e80048c73 0x1faa3b1c1a70579 0x12f421e8303111a) (w 0x248c3f5443d829a 0x1d84133835b064e 0x18cc42282dd029a 0x227c41b46338ec2))) (q (q (w 0x1daa3b4c6410d02 0x137452f842d0902 0x5343178cc509ce 0x33437447758942) (w 0x134c22b85f30e0e 0x1ba61dd83dd19b2 0x2b406f8d1d0235 0x1ba43b4848d019a)) (q (w 0x1e1c3e387ef09f6 0x198c4a781ff0c66 0x1a0441b84010eea 0x1c1e21e80c10c82) (w 0x144c3cdc2bd06b1 0x1fbc3178707062a 0x7fc16e8633029a 0x19043ba8663129e))))) (q (q (q (q (w 0xed2383c43d0182 0x3e21fdc3fb1a42 0xb0417a477591d6 0xb7438383a30ec2) (w 0x1fbc19b86d88583 0x1e1c0c581ff0582 0x5b4475479d8c66 0x1f1c3ce87af110e)) (q (w 0x62c364843d0182 0x7fc3f786330f0e 0x216c36c479d8582 0x1fbc19b818b0f3a) (w 0x7fc16086330f0e 0x395c36f82ec8f3b 0xabc2f9845301be 0x7fc3ce88ff0552))) (q (q (w 0xb0616087c7066e 0xaa40c88d690fd9 0xb0432f89870c7e 0x18cc3c3843d0182) (w 0x21ca160c7070746 0x18bc16084a10902 0xbd2160c7070746 0x5343b084e91182)) (q (w 0xe5c06c87070746 0x2a6422586628dbf 0x1a7c1a283690c8a 0x3440648bfd031e) (w 0x9c447f8d2f118a 0x1fac1fa80988193 0x1fb402f869f0782 0x63c0c884a7095e)))) (q (q (q (w 0xaac157866304f2 0xb0406486df10aa 0x10f406087c70fde 0x1c1c1d186330f0e) (w 0x2e341f887ec80bf 0x5343b0835b0193 0x1c1c1d186330f0e 0x3461cb805f062a)) (q (w 0x34431784690f35 0x534319805f062a 0x346246863c80bf 0x9c4156892f0799) (w 0x1664304894a8583 0x1faa1b4c5791442 0xb544bc816915ae 0x157c3f543cd8612))) (q (q (w 0xb521f8c2b705aa 0xc8429a443d92f2 0x11745208a5e8897 0x10f422587f71112) (w 0x36c06f83f107d2 0x1fbc47f82ad062a 0x64416a82710f8e 0xc3f682b70f0e)) (q (w 0xf8c29743cd879a 0x276452f43e38bce 0x1fdc22e8bed0b86 0xd6c36484f90642) (w 0x2ff43f78315042e 0x1fd40a282b70f0e 0x8f416a8271079a 0xf8e2cd83e287e3)))))) (q (q (q (q (q (w 0x5b447583f11a5d 0x1e1c00187ed0f8e 0x2bd42bc82d5056e 0xc3f682b70f0e) (w 0x1fb42b48191036e 0xadc3c380690006 0xa2c0658b7487e3 0x23fc497844b0642)) (q (w 0x37c06d819104e2 0x1f1c3f783f11112 0x1e1c00187ed17fa 0x9c41e687f5056e) (w 0x6443f582ad05aa 0x1e1c13880030fda 0x2b7a1e6c2d5056e 0xc8416043f18196))) (q (q (w 0x5b60b6816b11fe 0xb061e68761069d 0x10f609a89ef0c61 0x117613d82f9053d) (w 0x1d6229ac5550a61 0xccc09a455585c2 0xc6450043338c72 0xaac2a282770fe2)) (q (w 0x20dc52585b3055e 0x51c67543198aca 0x64404b8d0a8abf 0x18ce6408a4a812f) (w 0x18ac32884eb0d0d 0x18344ae829e8c73 0x22345108ad707d2 0x2a7a343c4990606)))) (q (q (q (w 0xb8404680691232 0x292c1d2840105d2 0x33e4379469f906e 0x1b7e06580ef0d32) (w 0x2a3206ec02d01b9 0x78e0f187451432 0x165a383c16b1aa9 0x198c5c0875987c2)) (q (w 0x9bc14e479b85ce 0xb9c0e087f48f3b 0x80c2ef41c185ba 0x24cc6444203934e) (w 0xd96255836505ce 0x88e10f822311fd 0x19044a78b110cc5 0x7543ac858c8f43))) (q (q (w 0x51427c835a8b1b 0x1ed413384f9865e 0x170c27c47598b86 0x30f42778a5e89f3) (w 0x1a342f289d909df 0x13be21884ee8f47 0xcbc3d1857b0fd5 0x1d663da82670eb2)) (q (w 0x1e8e31782bd1b99 0x1064379801f11d5 0x129457a89b31382 0x15cc2b687f50fda) (w 0x1e1c3e387ef000a 0x1b7a002c4a109f6 0x106c3fa80c5094a 0x1ce41848c3712c2))))) (q (q (q (q (w 0x1e1c3e387ef0f46 0x1431782bd06ae 0x130c2848cf90a0e 0x163c38af90d1a) (w 0xcbc00281370601 0x1fa2002c5e50c5e 0x16197800517d6 0x130c27789bf0e71)) (q (w 0x1fa421684da8603 0xc06197868d0602 0x3263c387610191 0x13e406483010009) (w 0x163da87590192 0x14064c2c10fe5 0x5fc29740058f6a 0x217c0cc43018b3a))) (q (q (w 0x132c0718cdf11f2 0x159c04b41998196 0x180c58d409781c6 0x136e4eb852e894b) (w 0xd0a277c8a509ed 0x17dc43d400b8016 0xc2c0be829e89f3 0x15ce0bf829e82fb)) (q (w 0x22c21a9c4c706a5 0x2c3c34b8b4711b6 0x165c53887150e32 0x88c340465d8cba) (w 0x1bce72085cc8dbf 0x1e22248c2df0921 0x1e52051c7410146 0x31d43414759967a)))) (q (q (q (w 0x18742cc866b0c7e 0x19a23acc6770eb2 0x19a65c48b19040a 0x4ac26f84271811) (w 0x26d23d1c2290f26 0xd8c2fa8d1d0162 0xe2c29f83670782 0xedc1da837906ea)) (q (w 0x10cc5658967090a 0x1e0c3c78417085a 0x2c42718c088163 0x19045ad85b10f46) (w 0x2e6c09586690f2a 0x1e0411487930a6e 0x7fc32e40b18eb2 0x12ac4a784ad0586))) (q (q (w 0x12b63208837139e 0x1e242568d6d0f29 0x1e3c3ac87810162 0x24843ca40b18f06) (w 0x2ec3c08797170e 0x169456547598162 0x18ac2708c188b4b 0x1e963a68ce50c3a)) (q (w 0x1eae270842d15b1 0x105c56584431b31 0x259c28e83a70272 0x2e6c6c681470e5e) (w 0x138431587810a6e 0x2ec3a087930f56 0x1e2405887970f57 0x33c36140b18eb2))))))) (q (q (q (q (q (q (w 0x33c0ae8bf28eb3 0x20bc3c3415d85ce 0x35408e40b18162 0x240451e47ad80e6) (w 0x141c2848b630456 0x26fc09e8a670e5e 0x1e0c3a6878f0f12 0x8b4186422b8f2e)) (q (w 0xf9c4f388b3021a 0x8b630e85270ada 0x26fc39781430455 0xf541f3822d0f12) (w 0xdcc017803506fa 0x25fc5838d750f02 0x1d3430e8b870b32 0x2c43c6856d0a4e))) (q (q (w 0x1e0425680ba8457 0x8b63c1878f1242 0xc3673584e30f0d 0x155c2ac846d0f51) (w 0x20dc5ad83150b5e 0x2ec28d851d0866 0xbf4186862d0a4e 0x8b43c48e6b0f0e)) (q (w 0x1e4c2b6822b0f2a 0xc36058878d0006 0x16ec50d87851595 0x39ac3c382fd0ada) (w 0xc32236c0030f26 0x1e5c59e878102a6 0x1e54116878908da 0x2c6058878d0456)))) (q (q (q (w 0x934115c3f90235 0x1a6c116cab31772 0x292a186c4ab027a 0x16ec236c79718ea) (w 0x1e5a3d4c5af0f2a 0x2a043cb47af8b76 0x1cc23dfc94f0cbe 0x8bc1b287bf0b2a)) (q (w 0x1e043d48559135a 0x18b429380b10986 0x4ca3d4c7950956 0x25f409b85f31392) (w 0x8c466388911cc2 0x1e0c3c782130656 0x253c32089cf03fe 0x26b40c480bb0956))) (q (q (w 0x2b2a3dfc5270ab2 0x115c17e80c3138e 0xf547308375026e 0x1efc2d78a4b1902) (w 0x253c4e782dd03fe 0x2ec32084c7099a 0x1e3c3ca84ab0f52 0x18b405884c30f06)) (q (w 0x13ec2418c0c8f53 0x1664295897f006a 0x1ea430e85270006 0x1ea63a680b10986) (w 0x9fa3dfcb870f2d 0x12743d347c78c1a 0x8bc11887c70c2a 0x166c5658443122e))))) (q (q (q (q (w 0x1ea43c480b10986 0x15642ab83931a52 0x1d5a24ec62d0a4e 0x1274295852d006a) (w 0x135a24ec62d0a4e 0x24344d7878101b2 0x8bc11886910f2e 0x12742fc8499122e)) (q (w 0x130c69485590312 0x1e2431685270162 0x9fc14942318f52 0x2c4261846d0f02) (w 0x17f42fc87a90f12 0x1e5411885af0cee 0xa4e11887af0c3a 0x175224ec7af0461))) (q (q (w 0x1e045f885bf03ce 0x1274525831502ba 0x1ea43c485270e9a 0x79e14982310b5e) (w 0x4360f3810d0f29 0x1e5c6af863f1711 0x172c2d241e78f4a 0x1bcc0d586710c9a)) (q (w 0x1b740f387810606 0x1ea43c485270e9a 0x43414982310b5e 0x103c617851c8357) (w 0xc543c08bf10b7e 0x1d3433b8a4b08da 0x1ea43c480b10986 0x1e5408682310b5e)))) (q (q (q (w 0x43611887af0356 0x4320d5c95308ad 0x2fdc1ce410d8ada 0x6b6313847d035a) (w 0x292c3ca861d145d 0x16cc109874d0646 0x339a0f3c10d0f1a 0x18742cc8673042a)) (q (w 0x1a043ca863f102a 0x79c3c0831f1496 0x79e086878d0b66 0xc3a051c8650145) (w 0x22441a081f3050e 0x17ac339897d05ba 0x1e3c34085ed0c7e 0x19dc5808c750f06))) (q (q (w 0xdd420e83ae8463 0x120c0288470850f 0x182c30084fb0f26 0x1e343c985650986) (w 0xa4c04e86728527 0x133426382310cfa 0x8c45f387808463 0x1e4c2b281e70162)) (q (w 0x1874086878d0146 0x1d6439742318b32 0x19a43c0830f177e 0x130c1188789111a) (w 0x1fc411542318162 0x1b3c34c838b076a 0x31c06686eb0d92 0x259c3618139048e)))))) (q (q (q (q (q (w 0x1e3c3c08d8d0e5e 0x1e542b284c30f06 0xff41ba863c8527 0x259c24283b5076e) (w 0x105c21684331596 0x1e3c14987a31812 0x116405884c30f06 0x28c3c9856503ce)) (q (w 0x13ec118810d0f1a 0x107446c8ab283cf 0x7fc0d08b0f06ea 0x273c0a7894f0716) (w 0x159426384cd0956 0x100405b42938c82 0x1e2205bcb0f0df6 0x8c43ca829303ce))) (q (q (w 0x1e0c3c780a30f26 0x28e086878d0162 0x79e55182151029 0x190c0fe897d161d) (w 0xb9c6ce898d1b42 0x1e5425587830f1e 0x1bec109843c8463 0x7a467780c30286)) (q (w 0x1e3c4e9848f091a 0x2afc3cb87830e9a 0x1e5405d87810956 0xa4c20e869a8527) (w 0x12ac6e7872f0462 0x1e0422c80b10f2a 0x1e5c5c380a30176 0x28c3df42318146)))) (q (q (q (w 0xa4c34d87948527 0x2ec3c082310832 0x1eac3c442318146 0x1e3405187970462) (w 0x159409540a3821a 0x261c22d81bc821b 0x18a4295859501c6 0x1264086878d0a4e)) (q (w 0x1e0402c836506e6 0x132c4e184ab0176 0x4ac73585630f12 0x28c3c380dd0162) (w 0x1e4c0018d528163 0x28e05187870162 0x2c600183cb0359 0xcd414d861319d1))) (q (q (w 0x1054061810f020a 0x2240d0812d0266 0xfd4250803701d6 0x226287851109be) (w 0x7bc16e8bcd1bf9 0x181c306827b0ade 0x1c3429c818108f2 0x9f404485ad021b)) (q (w 0x2b2c3a6878f057e 0x127c24c84bb096a 0x28c25084bd0f2a 0x1e4c7358787066e) (w 0x1e5c31f8b788113 0xb7409a88c90cc6 0xdc0d0410f8e9a 0xde3c780c30b5a))))) (q (q (q (q (w 0x1c32095c5b31495 0x43c2b7818104fa 0x137c044846b072a 0x1e4c01b8e6b0f0e) (w 0x2b2c1fa8337093e 0x12f43ca84bb096a 0x432044c0a30942 0x127c3a682bf04fa)) (q (w 0x303c19b80a30942 0x1e1c26f80370112 0x2b2c1fa87931cd6 0x1e5424f84bb096a) (w 0xcdc05184a1097a 0xc24d878c8113 0x22604487410112 0x5bc21d837513c1))) (q (q (w 0xe6c22984570046 0x64c36c410d819e 0x43e06f82c5055e 0x43c68e86e90235) (w 0x434289868306ee 0x198c0ff87830f1e 0x28c250894f0c82 0x216a0c9c7810176)) (q (w 0x64a01fc8ff007e 0x1e0411487931cd6 0x1e5456583f50112 0x13ec25e84bb096a) (w 0xfa438740898146 0x29647304193805e 0xd8c22886e30be6 0x144c063810f1162)))) (q (q (q (w 0x23240ff878f06ee 0x1972087ca71129e 0x43c09e82e11cc2 0x253c0ff8a71021a) (w 0x12843c1878f1192 0x43e04487890146 0x1e0409e830d1655 0x1e0c3c7810f0176)) (q (w 0x28a05dc0890f12 0x3743c38795046e 0x25640d0410f8176 0x1e3c5a4803f035b) (w 0x12fc56583f50f06 0x141405d8795096e 0x2243c480a30942 0x23fa0dec10f0f2e))) (q (q (w 0x19f40de82870a8a 0x1e4c11084a10a0a 0x43c3cb80890f12 0x12fc56582fd0f1a) (w 0x1e1c3ca80a3096e 0x11020dec0bb01ba 0x10741fa878f0a02 0x21402884148463)) (q (w 0x105c211872f09e6 0x1e1c11085af037a 0x12dc25f8acb01ba 0x1e4c05d87950146) (w 0x151a0dec0890f12 0x19fc2f485eb1412 0x33c0d042318462 0xfd43c7838b046f))))))))) (q (q (q (q (q (q (q (q (w 0x128425b84bf1596 0x2d2401d81ac8527 0xa4c14383b50a9a 0x8840de82310a0a) (w 0x12843c1878f0f26 0x1e341fa80890f12 0x12dc25f8acb05fa 0x3743c387950146)) (q (w 0x6f608787970176 0x8a431385790dd9 0x187406e8787037a 0x2e6a0dec0bb0f2a) (w 0xa7c6f480510726 0xd24607870d0302 0x3743c3848304fa 0x6f401b830f0c3a))) (q (q (w 0x2243c4879314e2 0x2b2c250810f0f2e 0x1e5405184b7097e 0xc3c60140378176) (w 0x1e540de803700a3 0xf5c00e40378176 0x1a8414f408988ae 0x2ee061829e8147)) (q (w 0x2f0c20589011609 0xdc3c5410f8c56 0x6f61878670806f 0x17a110c4b9114d) (w 0x139c6114229805a 0x26f40bb80368463 0xda143cdb10582 0xa1c1e682b7137a)))) (q (q (q (w 0x34e472a42879bae 0x394428d84030942 0x33c23e84df029a 0x166454283908527) (w 0x1d043bb82bd084e 0x1ddc4358a72858b 0x13ec14382c51922 0x2032143cb9d066e)) (q (w 0xa1e1438e790526 0xb400182930fd9 0x291c1938bd28527 0x11ec3058cc9060e) (w 0x3643ec42c589be 0xb1601b82bd058a 0xc9c2e589411175 0x15c464685570aba))) (q (q (w 0x21ac162817717aa 0x205c293862d0726 0xa4c6eb8777101a 0x5de19b84fb050e) (w 0xaf2143c4a11b7d 0xdf451b42938af6 0xa4c1af42c5800e 0x166412a85e705ee)) (q (w 0xf0c162862f084e 0xdda149c14d02ee 0x137c0678809050e 0x8a41fa8293029a) (w 0xc6c8417782ee 0xb406442878eba 0xa4e26c875c8193 0x38b45ca877708c1))))) (q (q (q (q (w 0x99c15e42f782ee 0x13ec43582f714e6 0x2bfa17bc777066e 0x36dc290430782ee) (w 0x39dc18384b90b3e 0x11f464887510e82 0x1c42064c0c905ee 0x4c007837315ae)) (q (w 0x128425984570012 0x58c03781cc85ef 0xaf41938007001a 0x17642ed835f06b6) (w 0x2e54338851d17a2 0x5a40a684e305ee 0x2114067897905ba 0x8a4064862f02ee))) (q (q (w 0xa7a064c0c91632 0x2bfa0bbc16502c2 0x1734326888d0b3e 0x32425e83030ce2) (w 0xb540aa4205840a 0x81411487611bae 0x30620aac0c9005a 0x222458184e90992)) (q (w 0x102a102c7610fee 0xc8c36f42298c56 0x1b403587de857b 0x101420842f7806e) (w 0xace25082b2860f 0x3762186c4ab1309 0x37c3494335863a 0xec35e434981b6)))) (q (q (q (w 0x1ae41a489af140e 0x2b9a01dcbd70d5e 0x1fda1bbc3231ce6 0x64c08e4391805a) (w 0x241bd8b8e823b 0xdee221827e8327 0x27201dc2710075 0x15e465e409d863a)) (q (w 0x37dc04e83958b32 0x109c277409d8926 0xe542bc88650992 0x39e430b87610b32) (w 0x69c00187ed1a5e 0xf0e2bc8e78875f 0x8044598b39167d 0x34bc1d7842709de))) (q (q (w 0x39e42cc88650992 0xf0c3b08677063a 0x1fb40d381550f6a 0x81630b82050006) (w 0x166436581c11089 0x1ed410280371cf2 0x15e43f541c182aa 0xda41008622840b)) (q (w 0x185c0018e31072a 0x69c10282dd0fd6 0x219425088d48403 0x69c10080cf0fd6) (w 0x27430d87f68403 0x69c0e087e90ef6 0x5a457a409d8402 0xc3f6809d0403)))))) (q (q (q (q (q (w 0xb7460187ea813b 0x211407a8942840b 0x70404e80370afe 0xb043da409d840a) (w 0x148204ec09d0383 0x2cdc52f842d0902 0x12f404e8b890c9a 0x2a8c5014205828e)) (q (w 0x1bc41e0800b0aaa 0x190409f881f06a6 0x4fe00287f68017 0x288a0e8c1d1006d) (w 0x15943b942c199b2 0x99e133803686a7 0x3720bcc179006d 0x2e7c318405980b2))) (q (q (w 0xda1b4c7530c3e 0x15fc01b43af942a 0x2645c6893e8787 0xf2e2b68d5b0b76) (w 0x13c46e886091455 0x101627a83f287af 0x1fe420287650795 0xe040c489b08797)) (q (w 0x102e07185570ab2 0x6ec15783810705 0x38c20584a5062a 0x27621c1c6290b76) (w 0x822208c6891146 0x18ac48f420989e6 0x98410844158c96 0xca6194835a887b)))) (q (q (q (w 0x357c220c4010119 0x1da222dc5ed0b56 0x1d12230c4a7095e 0x1cea235c7391cd6) (w 0xeec269446d827a 0x12761b985908937 0x21da24fcdc3006d 0x137c1e944a58af6)) (q (w 0x1d041bf43d389b2 0x1b1c049824c896f 0xdf42c883d50782 0xdfc519872b1676) (w 0x2c4c1d983f70702 0x1a425b87df0ad6 0xdcc01b83610e16 0x24e27d836b02c6))) (q (q (w 0xdf225bc5cf0bb9 0x13261b584bf9c9a 0xfa416e89f70e25 0x33c06b87e302ba) (w 0x132424c802f06fa 0x2984495872106e6 0x3a0c1e040d786e2 0xeb63718591075a)) (q (w 0x1b0c22a843b0d8d 0xeb61d6877915ca 0x1c4c0aa80930e41 0xecc1fb838b075a) (w 0x1a41be83d51626 0x15ec2b680370e56 0xd8438580d70ac6 0xdfc27d836b06e6))))) (q (q (q (q (w 0x15e430c84be8127 0x24c3948e6b0eee 0x1262049c37f06d6 0x28a06bc457019e) (w 0xfde4c783ad85ba 0xeb625583ad1911 0x12fe0b284ab12ee 0x270409e8be70e25)) (q (w 0xb1401b83e915ca 0xdc43bc8c9f0b32 0xdfc049873714c2 0x35c25f42c586d6) (w 0x29841b982c50956 0xdac1bf80930e6e 0x24c51b87108127 0x295429940d78e42))) (q (q (w 0xb1604983710b32 0x37aa1b5c3ab0a11 0x21121bfc62b09ea 0x4f41388887060a) (w 0x1c2c06780d91062 0x17dc1628710897f 0xdbc1b684bf08ee 0xf1439083cf1b72)) (q (w 0x120c06780d70792 0x1c42162c62f09f6 0x24c06784bd1326 0xb1639082c50e6e) (w 0x1a744628b731b3d 0x1bd44d281ed01b6 0x1b920f6c271027a 0x319401b4477894a)))) (q (q (q (w 0x1d7423b8710894b 0xf3c0498371058a 0x35c1e483c50e42 0x35e00880d6858b) (w 0x303a085c6550215 0x138c104447789e6 0x11b609c846c8413 0x1dfa14ac62b0529)) (q (w 0x12ec21744bf9c06 0xe3e218838e885f 0x169a118c14b0461 0x1f5c06e44bb9c96) (w 0xb2630e82c88993 0x132188c311162d 0x161437d404d8b7e 0x134e24c85348997))) (q (q (w 0x2c3a26bc58711b9 0x381c06e44d98b0a 0x34e00880d289cf 0x79a02ac62b00a9) (w 0x51408841e78432 0xcce0a183328223 0xda12cc259006d 0x97401b425b84b6)) (q (w 0x5ce0b9803684bb 0xda132c265006d 0x15ec01b44ef8afa 0x14062b8803689e3) (w 0xda287c575006d 0xac401b42b7856e 0x9a613480368563 0xda128c251006d))))))) (q (q (q (q (q (q (w 0x1b401b41bf837e 0x1ae035803680db 0xda0e4c1c9006d 0x67401b419b8336) (w 0x67e0cf8036833b 0xda0bac175006d 0x70c01b417b82f6 0x71e0e380368387)) (q (w 0xda07ac0f5006d 0x73c01b41cb8396 0xde0e68036839f 0x6120e6c1a7122d) (w 0x69c0c14185834e 0xafe0d382be8307 0xae2038c1a700e1 0x161c2dc41a7834e))) (q (q (w 0xd1c55c83428573 0x13c410085328a23 0x16642958d750e56 0x1c8424983710126) (w 0x822162c711058a 0x2ea28dc4c3095a 0x2bd41cb80f902d2 0x364389825300d2)) (q (w 0x13e423981491bd2 0x1c2c1bf87270a36 0xf241e2836d06c2 0x1c9a05dc72b058a) (w 0x8a42508149929e 0x16541bfc59d0a3a 0x5429984330296 0x2bd4271824902d2)))) (q (q (q (w 0xdc424c848312e6 0x158c16280bb0126 0x1cac0c885790fbe 0xb144aa84f10ada) (w 0x13e63b1834e8297 0x14cc2ca85d906fd 0x2bd4271814d02d2 0x1c4c27c84990906)) (q (w 0x2ec04983710296 0xb142b6872b09e2 0x2ee2bc87df0ac6 0x52e17587071409) (w 0x21141298a9511fd 0x1d3c298849912aa 0x2bd459d816903e6 0xdc41b0870b0322))) (q (q (w 0x2ec16280690126 0x155c11981cc86ff 0xdb41b8862d0aba 0xdfc395451b8176) (w 0x5e4298437f8a36 0xca4393451b8932 0xe6a194c94f05ba 0xca4333453582d2)) (q (w 0x14d429785950b3a 0xd943898267028a 0xdc4049851b0956 0x442194c0bb058a) (w 0x14bc2ce8111864e 0xb9c0b487130a62 0x33c144888705ba 0xdc41bf851b04e2))))) (q (q (q (q (w 0xdfe05d82c50126 0x11ec06c838d0075 0x15ac395851b0c5a 0xdc41b082090aca) (w 0xf141b7836d0126 0x3124389436f8176 0x15ac194836e8a6b 0xadc29a432986fe)) (q (w 0x189c162851b0c6a 0xf241e787411a0a 0xca43ef8619078a 0xdbe05d809306e2) (w 0x1c2c11482f30e4d 0x189c39e8713058a 0x1cf4389813d1baa 0x3414105836f0306))) (q (q (w 0x189c3a0894b0a62 0xdc419487df0c32 0xf3c1e282c50126 0x60a05dc0bb0792) (w 0x18644a585310416 0xdbe16e88f68653 0x146a117c22f0399 0x356c0a4437f89e2)) (q (w 0x34bc3b189708293 0xb14173871305ba 0xca62bc8328878b 0x1c4419483c51189) (w 0xf1606783710126 0x5843b68db30a5d 0x24c16280bb0ada 0xfe445743c98e56)))) (q (q (q (w 0x16bc4a78b5b1a2e 0x14bc63d83810b2a 0x5840b1876d1bfe 0x2ec2b682fd0792) (w 0xc31687df0e22 0x1c2c1b083c50e56 0xf1616283710126 0xdc1e98d8d00dd)) (q (w 0x128425582670e6e 0x33c4db89850e26 0x14bc2ca859b02c6 0x13c404980bb02c2) (w 0x155a0b1c2c5078a 0xdc42dd866506da 0x58c38843c58e4e 0xf1628783c482c7))) (q (q (w 0xadc427824f1089 0x33c0b1872904ce 0x1c4c4aa82c4849f 0x38fc39b424f849e) (w 0x58e0b187291cd6 0x1f7c12783290e21 0x58e1b8809302c6 0x1f7c0018cb70e55)) (q (w 0xca61bf8710849f 0x2ec2bc81610a61 0x1f7c49283710126 0x1c44127872902c6) (w 0x128403e8a5c849f 0x1f659781f10abe 0x3341cb8b750a1a 0x34b439383230642)))))) (q (q (q (q (q (w 0xb1438583610a6e 0xc54271871302c6 0x1f436640cd8186 0xc8472b83970a1a) (w 0x1cac57187270646 0x1c4c07e80c3019a 0xb140b1870b06c2 0xa8c06d80df01b2)) (q (w 0x1f618a80fb09c6 0x33634685bb1a59 0x138c03e831d0e4e 0x1f618a80fb01b2) (w 0xb8472b896d0651 0xd841a3834301fa 0x58c1b880930e16 0x1f415780df058a))) (q (q (w 0x33619780cc8793 0x1da40f481ff0dad 0x16cc72b8cd90d9a 0x13ec22c870b06c2) (w 0x17b434082770be6 0x46a1e7c2c50552 0x336439285b703a6 0x317420083cf1a3a)) (q (w 0x17cc06687270d02 0x1c4c07e82a90bda 0x36406f84e30792 0xb143858361055e) (w 0x15b438840cd80fa 0xf261b8862d0ab2 0x1cac1e7c1910651 0x24c52585af0792)))) (q (q (q (w 0x1f4162816306e2 0xf3a03ec0cd0312 0x3340b183710126 0xdb419781668793) (w 0x1cac2dd85610d1a 0x1c9c31584e10792 0x624127837100fa 0x2a8c368407d819a)) (q (w 0x1f40348328819b 0x1f6049837102c6 0x6820b3c163072d 0x81c2508e0307ea) (w 0xa7c2ec80c31812 0x59424c85310a66 0x1c2c38880bb02c2 0x59c0b183710126))) (q (q (w 0x12bc0d0416589c6 0x59e06f80ef01a2 0xabc13b821f08b5 0x10040b383190556) (w 0xc7459e8a4b03ee 0x12fc52741678c82 0x16ec1e28b0b039a 0x54654862b0e56)) (q (w 0x1c9c2af8a510272 0x93c22c84fb02ce 0x138c1b0870b058a 0xc6603e81650e26) (w 0x7cc44e874f03c9 0x64457a8b3b0d2a 0xc64194856500d2 0x18ac65484a1157e))))) (q (q (q (q (w 0x5427181670e4e 0xd840b287130272 0x58c1b880930e16 0x13ec22c82c5049e) (w 0x190c43e401580fa 0xc3203ec50b07f2 0x5dc29980c30b2a 0x126405d839702c2)) (q (w 0xdc4049877b057e 0x1cdc22c862f02c6 0xca412782c5002a 0x5960b183710126) (w 0x4f40b3c07d0a0d 0x2ec558865705ba 0x12ac0b287110932 0x58c1b080150e6e))) (q (q (w 0xdb40a440bb858a 0x159c0b085950e56 0x12641bf85310a56 0x158c0b183710126) (w 0x39ac39b84ab00f6 0xb1405d8729049e 0x54451c40938e22 0xe1c1c68c868177)) (q (w 0x5d401b40438086 0xd24182414984ba 0x15840e6850e82a3 0x28ac2dd86090aae) (w 0x17e406a817c82c3 0xc2c63b41658c1a 0x3540908bef0246 0x395c719869c8243)))) (q (q (q (w 0x5de27885e08247 0x5f640e80031025 0x2d20f2c2b106ad 0x9440f740b58106) (w 0x12ac6ce42c584ba 0xa4e26f82928633 0x4c0078009049d 0x18bc74a8a0f0162)) (q (w 0x11f428b432988fa 0x99c27885e686c3 0x26ba1b6c42d0b36 0x17bc071828f0a86) (w 0xf16012807086e3 0xf1c144801f02dd 0x1ac436282e304e6 0x9ce18a824082df))) (q (q (w 0x40c0828087049d 0xe52043c12f0266 0xa2c40182dd02d2 0x186413883eb0512) (w 0x4ce2b581b68207 0x860118021110d 0x2d3a127c6c51aa1 0xa2e121896d1b0a)) (q (w 0xe5617082e90689 0xf1e0c481911afd 0x22aa1e4c3e10995 0xc7c09543cf8786) (w 0x1edc20287fa8257 0x15943fd431f900a 0xf86201840c87a7 0x2d82025c62b0095)))))))) (q (q (q (q (q (q (w 0x792201c62b0eca 0x1d9415a41e5865e 0x95a202c8030a7a 0x326c33584f707ca) (w 0x95e249864b0b3e 0x28ac18a8d2f0ff5 0x192c29e84eb14da 0x341460887f887cb)) (q (w 0x211c325840507ca 0x24021f2c8030a7a 0x38c427882030b86 0x18ac3b287f90b32) (w 0x80e401853d07ca 0x12c4238995170d 0x3406b44059c62 0x16ec20a40d7800e))) (q (q (w 0x10561bc8cfe881b 0x11c0f7817303a1 0x2b441f9419b8336 0x30ec241849687e7) (w 0x143c56a863913b2 0x116e06082670b76 0x16645f482c91119 0x371a24bc2550ada)) (q (w 0x19b226fc50f033a 0x260a28bc4930606 0x4c00a45358322 0x12e42598009001e) (w 0x24ac4f388b68967 0xb3c30482c50a56 0x196406b888d1712 0xb3e278861d0b32)))) (q (q (q (w 0x21b225cc5ef158d 0x6822a1c7b9019e 0x1a407c84530972 0xd40c144b98aca) (w 0x15362cc87308307 0x13c42ce825d0bcd 0x19409c8d988aaf 0x10cc61d87470886)) (q (w 0x15762138417085a 0x15be27881790a5d 0x1eca2b8c0d70451 0x1e1461d45758bee) (w 0x89a2bdc56d05fa 0x89e2dd8ad51262 0x33aa2bec3e90a39 0x2144674457f82a6))) (q (q (w 0xabc1c085af01b2 0x13840c888d70a6a 0x169e0a985d48b4b 0x24a0cdc19b0395) (w 0x26009800f0012 0x99c56a89d9084e 0x3e2dd8a1b0a1e 0x5842b0804f19d1)) (q (w 0x18242dd88510c52 0x178a009c4e11456 0x24027c42d0b46 0x58a0b0c0130726) (w 0x58e0088007001a 0x16fc0ce804d0171 0x99c2d385270a1e 0x137c293895e809b))))) (q (q (q (q (w 0x12c41af840f0b7e 0x2e615882670a1e 0x1d7c2ad8049039d 0x83430185bf033a) (w 0xd741af80b9081e 0x12615882670a1e 0x2e603a825b0421 0x5465eb81510d5d)) (q (w 0x182c3ea8b8308e1 0x73e315868b0d1a 0x59e17384ab02cd 0x2082106c4f110c5) (w 0x30b4422425b84be 0x211c14a8009081f 0x4f410687ea8963 0x1ec31784830962))) (q (q (w 0x156e12b80088963 0x35c3158847052a 0x83473c45618cb2 0x120c2588561027a) (w 0x21bc2c7420d8c5e 0x1cb441886f516e6 0x2f040b38819019e 0x96c09e816784e2)) (q (w 0x148c28d425b841a 0x12c65b48b7106e6 0x170c04181c30475 0xc040f7836917de) (w 0x134c22e82690286 0x30c20b8cfd06e6 0x2b8400e850b0dc6 0x13c40bc84990962)))) (q (q (q (w 0x2acc4d2824d01ae 0x4f440787351042 0x93408d423b9032 0x2ee47308a970e6a) (w 0x12ac285850707f2 0x13c418082288963 0xb74061811c8a37 0xdcc0178c8908ae)) (q (w 0x4f4258411d8956 0x836106825b0476 0x192c4238c110011 0x1fb211dc2950f92) (w 0x32b406e823b0aca 0x8ee3e4856306ca 0x184c3078033053d 0x1b3c01c80d908ea))) (q (q (w 0xfe403e811b05ba 0x39845dc850b0986 0x2a5c55f84990a0e 0x47428d40398956) (w 0x32b439a8039026e 0x1b042b1862b0ac2 0x120c11d81790cee 0x3a2a01cc7c90c5e)) (q (w 0xea41d6407d8aca 0xd1c10a82a904de 0xfe408d86cf0636 0x141c7308bb90a16) (w 0x12ac54b8abf1792 0xe403e8cad027a 0x1f2411d81790932 0xe63178483041a)))))) (q (q (q (q (q (w 0x38da03ec4890915 0x19426180d91666 0x24a106c9bf10a6 0x240c98431175e) (w 0x5e428d802f1612 0x1ee20c9c26909e2 0x15946f68755080a 0x115a10ac0390f76)) (q (w 0x33c1cd830d07a2 0x29ec0c9423b8956 0x8ec106873304fa 0x120c14a87b909e2) (w 0x15946f682150f86 0x18bc01c87550f76 0x1fe4278815c8073 0x24f20aec7b70406))) (q (q (w 0xfd45b78d050a46 0x101c13788ec841b 0x2ee41fb8457002e 0xf54257837d157e) (w 0x16444d2824d0782 0x34c0c9421586e6 0x83410a813708da 0x5e424c851b06e6)) (q (w 0x1ff427a876509e2 0x159403d87e90f96 0x5742b088030ff2 0x1ec3f48483052a) (w 0xe43fd87b70aca 0x3a3440c40398c5e 0x64e58184b282bb 0x167c004420d9832)))) (q (q (q (w 0x64c167421591f6 0x18ac01c87c9195a 0x168425986708327 0xb4c45a423b908e) (w 0x8ec2e1800903de 0x327471088470442 0x5d405c87468477 0x203c36185710b3a)) (q (w 0x211416e823b019e 0x39e205cc03902c6 0x96e0608163840a 0x255401c8e6b0172) (w 0x15742ab880e8173 0x35c114862b09c2 0xe406b8193056a 0x21400440b98172))) (q (q (w 0x242138c5a810b 0x35e278817907c6 0xe9a0c9c65106f5 0x2421385c10566) (w 0x13840a3855f0326 0x8a412e82958c56 0x2e605c80390567 0x44003800d0029)) (q (w 0x2e601c80b9002b 0x147c25a84270811 0x13a40a3855f1c36 0xe431780b90902) (w 0x18ac270820c8173 0xad42598542841b 0x3a1c15ac755108e 0xacc3e143658c5e))))) (q (q (q (w 0x2e43aa8e8706ca 0x73a01cc62f0072 0x18bc241832f09ea 0x1cd40a840b98072) (w 0x5464bc884504e2 0xb74331832f1731 0x54025823a839f 0xace2ce8d828097)) (q (w 0xd9642282dd1515 0xe413382ff03c9 0x541338b6506ca 0x5601c80b909c2) (w 0x1ec0678e3d07a5 0x5401c8337000a 0xe1c2b285248173 0xe405c805f0852))) (w 0xb9802a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950940997263366),(1,2040039),(2,140202094542912),(4,14631420108),(5,314474552821496182661750202385),(7,1148544913673560104),(9,9408879932815282061486),(10,1148544363246067752),(12,1382790499314526388742070898432938069822291974),(14,3911124117678197047316),(16,4630945797),(21,66498447197157976790220944),(22,2072663),(23,1613965),(25,9003056068993060470933),(27,8560081975006121230376),(28,1148544361702563880),(29,459403449432604676),(31,4161183751),(33,1764745442952505436583216841670674),(36,76170849900767491081535528),(37,1148557008301646017),(38,69823915704946625596375080),(39,1071980420131061933),(40,139104932896820),(41,4612163447820537733161),(42,9408942985959515554007),(44,6510272580),(46,91880170278820815613009925),(47,1013427576855535702),(49,35736879546385),(51,1112492474402897972),(53,79723788034088),(54,79723788017704),(56,75325540171817),(61,8121024599),(62,53882311630898),(63,76473561092631299206955168),(66,119860458823823),(67,549702807765550169407727108216),(68,3911124119327598706708),(69,8781650092566125076551),(70,4095636594410358423596),(73,9798992004),(74,88255421988844984502124548),(75,572023680042459177),(76,1148544913942167758),(77,106115691421858),(78,139104932773974),(79,224876770435104),(80,8486398587000874860689),(81,73751411773994994248482868),(85,8781695140107338227888),(86,3910988990995329368068),(87,155037179535383),(88,136904298946775),(89,32039412254174128237494276),(90,999903582626201745),(91,21103705478204341151896856181499871276),(92,1148544356937277480),(93,1013406682913538184),(94,8120885289),(96,16913186940),(100,139103321989173),(102,314473646126955815360006520848),(104,262472306053440095837630251028),(105,9408839364679943987252),(106,10000310324),(107,77077470622648143599534120),(110,1015895),(112,38387158331941711203450884),(114,563017027187785773),(115,6308945927),(116,968379483135443008),(118,15436669071),(122,136901613223976),(128,459414994304696340),(129,75264081888655522551734292),(132,68725986787381),(133,120960977658043),(134,32039928772014294062956584),(135,1148557009576714402),(136,1103488024195727522),(137,1148555360644817089),(141,123315045764135049763504172),(142,9298167927778778783841),(143,3911115110478942584864),(144,9408699754191275466804),(145,1824008431049162756),(149,572025879065534511),(153,544961945942671368),(154,103915527094324),(159,117656200593472),(164,8560320669634796781608),(165,38388006927186405009727496),(167,314474552821527718306448457794),(168,4575269947028399259652),(170,16980385985),(171,1842008535035191302),(172,9408708773485896532020),(173,311994441502525245713119985710),(174,126458937704550),(175,604184865318429890645330722853),(176,5172603778213643898598333277913261),(177,139103322161238),(178,138000320208948),(179,76170812615430435577962528),(182,38387305779774817938227237),(183,118781573940566444449562664),(184,1315079681447600132),(185,95118829191208),(186,125905692565544),(187,8781713154505847472168),(188,125905154768936),(189,125905155432488),(190,8053940326),(191,125905692565556),(192,125905155432500),(193,887303695665373225),(194,1026915284114505769),(195,1751958533525987372),(201,140202833830103),(204,4685909891718393954325),(205,4705979597358883394684320961953832),(206,127005338427432),(207,127004801294376),(208,477432143270805510),(209,628943666141044532477641040034),(210,126455515504774),(211,105565531840553),(212,292768064666509353),(213,73752924623181821686546452),(214,119989798720869623115718662),(215,623991906020791995925702058146),(220,257511175171498902040569094152),(221,5839044670),(222,139104060407860),(223,101716705206312),(224,136903559659584),(225,101716033871912),(226,139103322177751),(227,101715899654184),(228,128105520898088),(229,8560118009300832780328),(230,95668719894569),(231,77078097798422107819843676),(232,8560118009300698333224),(236,468401852191678500),(239,37480611406061045989883948),(241,614076596539639125725982687248),(242,9408708775685858426920),(243,572014334193311791),(244,8389492827),(245,138555176222816),(246,32040334685952309398511636),(247,102266259734690),(251,563017027993190445),(253,5838905366),(256,11073806377),(257,140202765942880),(258,1139536614907363414),(259,163847),(260,122609976574048),(262,9408979022453115904162),(263,138554371768461),(266,139104127475918),(270,572014334193319983),(272,139103322087612),(273,7449518127),(274,1787965339506835479),(275,9408970008657193992354),(276,140202162356386),(277,1010196854899870891605741813804),(278,2535563673064743725016147695247392),(279,105014568730665),(280,123709823770769),(282,67102983767830900373586054),(283,477432143271075846),(284,9002857885867223064628),(285,9408979012007084130466),(288,1148555359436914878),(291,68723839180817),(294,27448066080),(295,38085074315869460088864812),(296,11879702568),(297,38387305950939093246844969),(298,1139536612759576738),(299,9408979023551284920372),(300,106114751766568),(301,123709420437590),(302,11879686184),(303,105561505751093),(305,102266460979345),(306,106114751537192),(307,12953460776),(308,11879456808),(310,57177826205732),(313,1148555359436914751),(314,3557064723),(317,12550823988),(318,14429610036),(319,137454054760658),(320,8707709976289488437393),(321,127008962355252),(322,309517048311104395588531273732),(323,981897982155620454),(325,14905446628855235551270),(326,29140346839060),(327,5839142982),(328,140204444524760),(329,9150598493086072537208),(330,1148541614467448957),(331,846777896022474804),(332,9002857885867223318580),(333,9002857885867223187508),(334,9002839868169239298100),(335,9002857882567748780084),(336,1148555359436914863),(344,106115287646248),(345,8560320686677697003652),(346,9408979012007084163136),(347,136902151184424),(348,2555858464184223903071265800699922),(349,136352328261685),(350,69827176079407),(351,136352328261673),(352,2535603289865604272913302004547628),(354,102266460979240),(356,139103724937437),(359,1139536614907412520),(360,68725651234869),(362,136902151184436),(363,105015844151461),(364,9076897086833086128283),(365,12953329684),(375,1117016417612955768),(376,37480611392548597437677612),(377,38388006936200201267126304),(378,1148524020469547170),(379,9150242665829321605160),(380,12685107252),(381,139100906020916),(382,127008962699471),(383,106115557072948),(384,1044961020786090036),(385,139101174472756),(386,37480611406061045452939286),(387,129757339050160),(389,12684992564),(390,68726725287956),(391,16980090932),(392,1139507474359156881),(393,562985691710398512),(396,563009333559304245),(399,8265109688217842221120),(403,106115691282594),(404,1121520017173307552),(406,1099005318041018564),(408,122105418783588687511167017),(409,77077212084469148891095092),(410,4686036000755170156597),(418,262463237744544753136515039236),(420,213859440975876),(421,8080642282669011550350),(422,2535563668530644595056546127642644),(423,12953518242),(424,1135037413527888044),(425,544992184458788905),(432,1121520017039089871),(433,3911115110478472429574),(435,3911083585281550499844),(436,77076695575638383357132852),(437,436900845532217353),(438,1031448023484866600),(439,12684009508),(440,56631493320757),(443,14905541237436584550453),(446,13691822212),(447,1031448572635545640),(449,1148545463832264791),(454,3556950021),(455,112712895045768),(456,139654957023358),(458,2535563663694461678724768524812292),(459,12953559092),(462,126457663250566),(463,126455515504777),(465,1144038014772559993),(466,314474552821518694062750154812),(467,1148541614803247264),(470,73751042776041685133066292),(471,9187586560124268249128),(476,123151745196053),(479,1148554810620567745),(480,15053020595190753755202),(481,16712015912),(482,81922811281449),(483,9408870925058284265511),(484,490943490566766636),(485,1148544913606451296),(486,1121513967912951894),(487,1148554810553204776),(491,1148545463832207567),(492,57180846399558),(494,68727664648261),(496,129756265242800),(497,1044961021390094500),(498,1148541058604073001),(499,9003056068993060839629),(501,68723839246356),(502,3556843525),(504,29140413915141),(505,77078319199895483877146748),(507,73751042776041684797521972),(509,572025879132758024),(513,1148541064711774304),(514,9408979014206107172928),(517,9076870068535266394199),(518,140204712976599),(519,16980222005),(520,631424986976139923055492735008),(521,9408807865323961450646),(522,20856405556750459244527622),(532,1035951623715627110),(535,1013431976446238865),(538,314468808874110320605791567888),(542,8707732500884695056524),(544,4095636603756207259692),(546,9408974512256620175567),(547,139101174481041),(548,628949711360505988119847649435),(549,2576128482901691196567571035996166),(557,631425591512805177068675366952),(558,1098981124422664244),(559,1130533264211607716),(560,314474552821491687309802225726),(561,69827109380183),(563,1148554809748234455),(564,1581245),(565,1117016417008484368),(567,9408979005958091751510),(569,999917878962077846),(571,118761685901447),(572,101166680678452),(582,6376087572),(584,35738087759892),(585,16980549684),(586,45084540411927),(587,1139537714687254690),(588,16443547700),(589,12913153249393488019533),(590,13221470299),(591,136902150996008),(594,1139547611432755240),(598,4686036002956274024514),(601,1139534415615680718),(603,76775497453693314849685678),(604,36573917217007503348670484),(605,9408979023550479794228),(607,1013431426019287174),(610,846777894210412596),(612,8187994189),(613,490934144717930540),(617,70126147029240944149037108),(618,9408879927867479441540),(619,33551455035463848864268334),(620,4021795574921199894572),(621,70126147029229946415054908),(623,1108012517094187048),(626,572017632728326185),(627,69824827482177),(631,136904835899432),(632,15638241320),(635,1139514621251829812),(636,1116998821332033577),(640,128108608659496),(646,38388006873149258003284014),(647,15638257704),(648,3911007016940120309782),(649,4685950410921437724716),(651,1139548160517480500),(652,8302034753247350751377),(653,77077470577600051758399528),(660,9408979015856448610466),(663,1062977070777794724),(666,495453140528119849),(668,8449437545956878884916),(670,139103255052384),(673,1139531664889217077),(678,9335124485017309995060),(679,1022420481855488052),(680,5838807047),(681,8191286718314249896081),(682,15089999660526313381934),(685,77078356160939275846959156),(687,15101313229),(695,1062975419294580776),(697,73752924452052736723288116),(698,140204176163038),(699,9408947485158680051764),(701,623993719409525939063223935100),(702,8302034746649542697120),(703,123709957972161),(704,572024229798355023),(705,68726725271643),(710,1639378990081204277),(711,2150190453584585924434242635489284),(713,4538191810746502094868),(715,200118431744044),(722,77077323003596880587767849),(724,8449626711987856973876),(731,1648378493358686254),(739,1148544913673674942),(740,1035933475532513344),(743,1144045712428351662),(744,1031425481684066356),(765,1139535514053419196),(767,8191250689517230866567),(781,140204712960052),(783,1148515222631358516),(784,139103590686772),(786,9408839381174766108724),(792,1148513574035144756),(793,2576175537922954643422806941384748),(796,140203706245335),(797,136904768684216),(798,262472306053458114634320543810),(826,4026966066),(829,1112492474402766900),(835,1139536612759470132),(838,140203706269886),(839,66527366086697),(842,74357129228999522687541286),(843,1751958533056086060),(844,1787965337157812228),(845,68725986951233),(846,1823994134176776196),(847,2576175536713955090868480648921129),(849,9113736533432499208244),(850,3186971),(851,1044962115666501697),(854,3318049),(857,3252517),(859,3350821),(861,1098981675520647220),(863,1148557009912430812),(864,89618654371945),(865,4362240017),(868,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(873,563003284097843253),(875,8389353532),(876,32038895677780574549164076),(880,1148557008703864884),(885,572025876515348512),(887,1148553159809441954),(888,14942340130748496445506),(890,3557031941),(891,3318097),(892,3318111),(894,122610378350624),(896,307041169819187842248950251586),(897,1121520016703365172),(898,1044961022799355956),(900,2555747037490433821949160325169156),(920,8781713155606768705588),(922,67),(926,1121531562716307508),(928,136904567431383),(929,19949489871648497523294214),(933,68725986967572),(935,57181517258799),(936,1139547610023682263),(937,936844940499099784),(940,4362510353),(941,56630687809577),(942,1117012568181407864),(945,136351857418281),(947,8781713125361339580448),(948,2576175536713659888931101622157374),(949,123709555343565),(951,53330676514864),(952,1139544860909068476),(953,468430990793490473),(954,1787965337292046340),(957,1026874047126208553),(958,309517048606306346713332465668),(968,262474118076930293647676858374),(972,140203236548798),(973,13429792702688546693164),(974,9002839860471583375411),(975,1044962121573064870),(976,314474552821473671261488513090),(982,8117414157132810461236),(996,126459139006569),(1004,3557105686),(1029,11207688214),(1034,554003234286264358),(1041,2398355985748044619813),(1043,136905774579753),(1048,3557031958),(1051,69827377741886),(1053,1134986279256858657),(1054,38388006936217795735076896),(1055,69825297276990),(1057,113260906021007),(1058,491573),(1059,140204712845519),(1060,468430990793293846),(1061,56631157776406),(1069,4161183766),(1075,1134995625105686592),(1076,53332488675393),(1077,1116981226327769152),(1082,1148544913472061602),(1087,4685941425713019625513),(1088,218257487446025),(1091,3557064724),(1094,139103590645948),(1096,262470492037476332793191841836),(1098,1121530462735098040),(1102,1315096174658945061),(1108,16980222140),(1109,1148554810553598136),(1112,69825498669118),(1119,13691822215),(1121,53332488618049),(1122,4026966036),(1124,69827377725500),(1125,69823350833184),(1126,69823350849574),(1127,572025878327337013),(1129,563000534983155732),(1130,50581561843732),(1131,9408839333890665005097),(1135,53330676531248),(1136,69825297129510),(1139,1148557009711120606),(1140,3557179428),(1141,218257487486980),(1142,17614360195767043513140630773060124676),(1145,6174179333),(1146,130304812490874),(1147,4026966052),(1149,16980336855),(1150,8707750515283405938852),(1151,4161183782),(1152,139100905914530),(1154,130300517498972),(1157,69825095983126),(1158,69823350874150),(1160,106115624304816),(1161,114905475416096),(1162,869298093920936096),(1164,8523227183),(1166,68725651284021),(1170,16712114228),(1171,12818227238),(1173,1139538264443338916),(1174,869299193499615293),(1175,69822545518633),(1176,130857454665901),(1184,101716705206406),(1185,1121523865598214328),(1186,1148555905367113890),(1187,1108005919353659542),(1188,106115221553314),(1191,69827377856604),(1194,8389140533),(1198,13691822229),(1202,73753035317191151377686620),(1205,74357940935341591244529842),(1206,14905446628855839596585),(1209,57177826205734),(1210,1099008066954502308),(1212,434212),(1213,137997098778716),(1215,139103724937380),(1219,68726725247027),(1222,68725651431484),(1223,68725651308604),(1224,56628405936150),(1226,1139532215585603648),(1227,13503588686185123004494),(1228,712774),(1229,136349106503689),(1231,1148553160883396798),(1232,9335178530961013309619),(1234,262151),(1239,3557081110),(1241,2751725590),(1244,9076770979996205498463),(1246,6912925737),(1247,6510329873),(1248,2751725588),(1254,9999974482),(1255,68727664812092),(1257,311992929939422362203222278210),(1258,495453140528414761),(1260,130857454641328),(1263,4058752127208035762198),(1266,869298094524874897),(1276,106115557081250),(1282,69827377856572),(1285,869298094524874912),(1286,1013428677844271264),(1288,9150593988936689303702),(1291,869295894897680544),(1293,140203236532443),(1294,2150190453584844214882270611390468),(1296,139105000005820),(1298,73753035317191151377784965),(1301,140204511650014),(1304,8523620439),(1305,1040457422433992870),(1309,8117414159882596286597),(1310,9335151509363249086587),(1311,8781650092566125265041),(1313,8301904129064263057570),(1316,57181114834985),(1317,69827377872958),(1318,9408947485158747242658),(1320,17114579119),(1324,34088216174613),(1330,507923),(1332,69825498669088),(1333,140204712845502),(1334,1148557008100319422),(1335,68723839246372),(1336,69825498677327),(1337,1139516820946174112),(1339,981897982156210240),(1340,140204712845505),(1342,468430992672604201),(1343,1117015317564457080),(1351,68725986951200),(1352,16912310332),(1354,38085074315869460290191404),(1355,8389484636),(1360,1117010915222388856),(1361,69827176046639),(1362,134702926627003),(1369,6510190624),(1374,68725651152941),(1375,68725651284027),(1376,9408956476414948737040),(1377,1004420927289540672),(1378,572024229395554366),(1380,9408974506756511072358),(1382,2751725573),(1383,468430992672809039),(1384,1135029716073300092),(1385,76773910835514902993420304),(1386,1148545463832150192),(1389,8523702366),(1390,1116998823279165560),(1392,15053020599040051101762),(1393,140203236507838),(1396,103908211408928),(1399,572024229395554336),(1400,74962477623119650682978454),(1401,1144020420103487504),(1402,6912548900),(1404,2751725575),(1405,468396903785209861),(1406,123314344747334449559617602),(1408,8523726907),(1409,1148557009711014095),(1412,932341890627543180),(1413,127008023109777),(1417,57179973910569),(1420,16980222145),(1422,14160724036),(1423,6376087620),(1424,1139547059999326328),(1426,74961370777932934717407352),(1429,68725987065888),(1431,106115624304785),(1432,131400163344478),(1434,7674638256168252850309),(1436,139103590383803),(1437,544992182982221832),(1438,69827377741889),(1443,122408425186410819356295234),(1444,119688342092277903713206338),(1448,139100905013300),(1451,17046528094),(1453,69827377872990),(1457,936844940499099788),(1458,9408839394919600980130),(1460,468427692862636064),(1461,562985690569449504),(1465,56629211316271),(1466,2150190453584585924434242635448324),(1469,38388006936217796809031732),(1470,1076485112491466790),(1475,140204712960220),(1476,139105000005852),(1481,923346238124064922),(1482,139102986444973),(1489,2150098845719558045365482201071620),(1492,136905708314808),(1493,140204444524728),(1495,7674638256168252833927),(1496,307041169819187842249151594562),(1497,1117016417478754424),(1502,712771),(1504,548917),(1507,1144040757646008425),(1508,8389402691),(1509,53330676203540),(1511,140202162528418),(1513,8301967182757513920662),(1515,160532254752772),(1516,8187830325),(1517,68726725025851),(1519,140202833731774),(1520,66525151658025),(1521,8120721449),(1525,140203706294462),(1527,140200551743650),(1530,9335151509363719110844),(1533,95669055668379),(1534,562979093835259945),(1536,69823350931488),(1537,139104932896956),(1540,1013431976714698945),(1542,8523395679932774629508),(1546,9076838537839242788999),(1550,53330676457513),(1554,5838979125),(1555,5838733320),(1557,74357129229057803783684231),(1561,468400752277233669),(1563,53329065574417),(1565,1135026966690889852),(1568,69823350849558),(1572,68725986828341),(1574,923334691372802184),(1580,1117020816129425449),(1582,69825297104934),(1584,9076798003793396162710),(1588,9335178535360133562461),(1589,66527634972742),(1596,67625804152854),(1603,252559716987521837668862312452),(1604,68725986852924),(1611,8523595835),(1614,1148557008301646014),(1617,770135),(1621,140204712976574),(1622,1135033558257049705),(1624,9261373532570748764310),(1625,631423777755100336306609701014),(1627,843863),(1628,5838807060),(1633,6912925715),(1635,4094124070),(1637,1013416031379914917),(1638,5838635016),(1639,16912310364),(1644,68727664689229),(1645,1315079681783144452),(1646,1747425245675167748),(1653,123709957972128),(1656,999917878961578119),(1658,69824827367477),(1667,544994385696464934),(1668,14905446628855973748768),(1669,495453140527923222),(1670,69825901010991),(1677,1648378493358686257),(1678,224854557237254),(1679,68723436593172),(1680,69827377619015),(1681,9003074085041039228981),(1683,140203236565158),(1684,9076870068535266394247),(1687,56629010014249),(1688,103910023274516),(1696,66523675041830),(1697,2150190453584585937947240675246101),(1701,7181320242),(1702,105011884302446),(1703,292763115857453076),(1704,14462814842529937571886),(1710,302088200514816231442559287346),(1711,69827176546369),(1712,14610384314611744227394),(1713,139103523545184),(1714,1139532214645293120),(1715,3557105669),(1717,135802438254779),(1718,139103590645953),(1719,140204511649982),(1721,13429792686196140769324),(1722,1099008066954502340),(1723,1139544860908699810),(1725,9408974510600371904551),(1726,200118431744061),(1730,1819512527936544812),(1731,69827377356839),(1733,2150173131189928839054456693186604),(1734,123709958094993),(1737,1148553160883462366),(1739,51132794249236),(1740,609133602644441471966393925640),(1743,14905446628856040955950),(1745,9150620954450769625110),(1750,1013431976647590081),(1754,57179302330373),(1757,307041169819174327052021547028),(1758,1148557009174118615),(1759,1013431976714690720),(1762,1315084628981489668),(1763,9076843046387410395302),(1765,1117016417143103608),(1767,53332488495121),(1768,9408884439714182652111),(1771,139104865665144),(1775,140203236565127),(1776,130304812507261),(1777,3837197513300155637798),(1778,32039854985043497655115782),(1780,999917878962077875),(1788,4362256401),(1794,69823350874134),(1798,1112516666678870180),(1799,11207589910),(1800,309517049787010571166598676524),(1801,38085074315869460290175015),(1802,5839003701),(1804,1548341),(1808,1148557009174143191),(1809,69826370871318),(1813,32038674249289998237212676),(1816,140204712960188),(1818,37480611406061045989883941),(1820,6174449683),(1823,6510272565),(1825,126457864577158),(1826,1139547607807819828),(1827,5838905385),(1828,9335151507164830122037),(1835,222655533981702),(1838,1144052852273717341),(1839,1144040757645729833),(1840,68725986926624),(1842,1144032512986611838),(1843,2617507847),(1844,609133602644441471966393999392),(1845,15100485719),(1849,69827377405997),(1851,125359426846929),(1852,16980410582),(1853,139104932896961),(1854,224854557327368),(1856,3911146643922805604417),(1859,1117016417008877632),(1860,139103322169489),(1861,139103657705574),(1864,468430990793498671),(1865,9298172444576438665340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74409b8057184d 0x1f24360817902b2 0x99c002807b0ac6 0xac400a83370cee) (w 0x3da00ac0390172 0x12ca01cc735044a 0x184405140b9908e 0x1264297852d06e6)) (q (w 0x24a0acc5950147 0x1e0088007001a 0x364c7837309b5 0x562008c4eb0011) (w 0xbac715415985ba 0x89646288871a3e 0x3f21b2c01709a9 0x221c01d813d0036))) (q (q (w 0xdee06787351006 0x2e1a1cdc0390d91 0x25541bd43a98592 0xdee00a85370752) (w 0x14dc1b287350075 0x54003862f0906 0xf4620687c286cb 0x37406083a90fd5)) (q (w 0x1fe21d4cc49002a 0xdee1b283a906f6 0xdec3db8e3f0f69 0x10b4004436586ca) (w 0x28ac30482271ba2 0x3021bdca1b09c2 0xdec735816312aa 0x542878365000e)))) (q (q (q (w 0x143c1b2837b1d0e 0x58e00a80070c5e 0x16ec31c83d70011 0xea6067830c86cb) (w 0x141431f84c31455 0xd9406084ab0cbe 0x276429484170b2a 0x143c1e58ad50bbe)) (q (w 0x5400382670b76 0x540b1800f02c6 0xd9624c896482c7 0x221e9c52702f2) (w 0xf5e42382570c72 0xcc0f7827b0539 0xa0c0bc849909be 0x101e28780070a4e))) (q (q (w 0xd1a204c27b0531 0x1bc473e8d850122 0x4f439a841b0782 0x14041e940918842) (w 0x137c30482a087a7 0x251413942a18c52 0x8f412e825111be 0x274c0f485950bc2)) (q (w 0x398420b84c307f2 0x19dc09e869b0a0e 0x333c28785bb0e6a 0xe4c00442738956) (w 0x168c090847318c2 0x1e40b282110482 0x135409a817304ba 0x120c27a82a10c62))))) (q (q (q (q (w 0x5431481630c5e 0x1b840604121800e 0x540908163000e 0x1ec1d0899882cb) (w 0x1c32c827300b2 0x1ee202cc165002a 0x594255805907a6 0xe0a02cc163002a)) (q (w 0x1643f48ca30986 0x16600a81210a1e 0x12ac33382dd03c9 0x12ec2ef845b0b2a) (w 0x99c2dd850f0796 0x18a431780590562 0x156a02cc163002a 0x6fc20341219606))) (q (q (w 0x286c3148d2701ae 0x104409b811881af 0xb4c166862f1d0e 0xb141a88d6f041e) (w 0x276449882270bba 0x35c2228009085a 0x143c50d837b0242 0x5431480070b76)) (q (w 0x164007805902c6 0xcc41a1400f802a 0x32c43454015868e 0x235c18a80d90702) (w 0x1663158d2f1322 0x273a090c95502b9 0x59617181638c8a 0x38e434c82d10d91)))) (q (q (q (w 0x6ac18641bf9782 0x28ec14f41ab8956 0xc2c2b941e581aa 0x1a3c40c420f8932) (w 0x9ce13d896a844f 0xa8657c8e571381 0x9dc0778e110971 0x1dcc15482af07fe)) (q (w 0xa2c150833d0a6a 0x6444b9823f0486 0x30cc47942cd8ace 0xc2e4b9839505a7) (w 0xd2407886af0129 0x11bc060409595f6 0xd262b5800e8663 0x1eea1a8c3e70155))) (q (q (w 0x29ac4104383979e 0x4f46a7839a8727 0xc6c18b800f019e 0x421cac3150726) (w 0x18ac536884704ae 0x35ec6f182f08023 0xe54008877b0ede 0xc5400383930692)) (q (w 0x116418d8317001e 0x2ff41ef84ca8023 0xb9c13883191912 0xc660c38cdc84af) (w 0xe4e2558d731911 0x3984283822b0a15 0x1c541c9833b0457 0xc5c39a81870d9e)))))) (q (q (q (q (q (w 0x19642558ccf0636 0x441cac76f05d2 0x26440b5858e8023 0xc6c18b873504e2) (w 0x159c0c881b30036 0x186c3f5439b9676 0xcc406087ef0736 0x44007831501ba)) (q (w 0x29ac3e14011872a 0x3740028007179e 0xe6e0088395862a 0x38e45fe83451a81) (w 0x1cd46b3827102ca 0xe8632c84ab199e 0x1a5c35b889d03b1 0x17b432287150e36))) (q (q (w 0x333c3318393131a 0xbb20ecc6590956 0x6cc0b886b30db6 0x19642558ccf1c26) (w 0xb4c1d081d90586 0x48c37341718956 0x7f40d9818f064a 0x12ac16987350cce)) (q (w 0x1c22091c1d303aa 0x6cc186818f018e 0x1cd409181f903fe 0xe840b884ab05a6) (w 0x3c33b81238ad6 0x1fea008c39b0022 0x1a4412085af13aa 0x132a0b8c63f0bd2)))) (q (q (q (w 0x74e3318661095e 0x4cc0d9801b0631 0x3c3fc879b078e 0x5c43fe81870e2a) (w 0x18ac18a8203001e 0x15ac00887e909ea 0x4ce00780bd001e 0x1fe40fe83c70365)) (q (w 0x18ac27a81710cc2 0xba4007807b0fd2 0x100c3db81330406 0x441a4807b0fd2) (w 0x157c0044011862a 0x18ac270868b0ca2 0xbc21e413397be 0xc641f580c0830f))) (q (q (w 0x1fac00d88ed040a 0x15240d9803d0be2 0x10a459d819111ae 0x13a45f585af0b76) (w 0x1cd418a81330fde 0x89c007401b801e 0x1c5c09b809e807b 0x12842cb851d0e36)) (q (w 0x10b41ea86630cc2 0x1640bf8298813f 0x4ce3dd87b9057e 0x31642d4817f030d) (w 0xd5c3b181878b46 0xb7409982610bce 0x17e4007862f013e 0x16ec31f860d0c12))))) (q (q (q (q (w 0x242d1842d0d1a 0x29345ef868b0ca2 0x1427080070c56 0x16ec01e809f9cd6) (w 0x1464e84e10d1a 0xc540088e6b0036 0x18ac2708a4c8037 0x6cc0b58630807b)) (q (w 0x294443a84290322 0x6c0f8803d09d2 0x1c18a80110692 0x237c1014011801e) (w 0x4446f401b8022 0xe0406c8cb28267 0x14d43b982af0b5e 0x1fe20eac62b0322))) (q (q (w 0xa620d9c1b3078e 0x18340d98169057e 0x7543fd82410bf2 0xb7419b862f0266) (w 0x3c1a0801b05ce 0x2b2200dc4f50022 0x13d40d9ca6d03aa 0x38e41a241d9801e)) (q (w 0x333c39a88ff02ca 0x1c120fec6590956 0x19443bd8009030e 0x1a3434585c10c12) (w 0x18bc3dd8b65039e 0x61e315800f000e 0x12ac16981fd15c6 0x1ec33b81d5063e)))) (q (q (q (w 0x4400d81d9001e 0x34bc0fe831e8037 0x100c3db41cf9ace 0x6e27a801a83ab) (w 0x8be6938ddf045d 0x2cec0c880f3055d 0x1fec11787f884c3 0x3c1a3801b04c2)) (q (w 0x1eea099c1330022 0x3c697881914f2 0x239c1f983d08587 0x19dc31582c30b76) (w 0x101419787c28587 0xbb600780070ef6 0xbb2186c22f0ef5 0xb0e27a807b0586))) (q (q (w 0x1d2a176c32f0f75 0x2cec0c880f10d2a 0x3c418682ec81e3 0x44161862b00f6) (w 0xcbc56140f1801e 0x333c16980ad01e2 0xb0c32c84ab039e 0x3c00d80110cee)) (q (w 0x6e09981d50266 0x6c00288df0fd1 0xf9200dc07b0022 0x3c1a082e911be) (w 0x762056c01b0022 0x3c603d80050586 0x197a099c27117f9 0x61a0e7c66303fe))))))) (q (q (q (q (q (q (w 0x13d40c3c0050482 0x6445f784ab000a 0x73c2f6863f0552 0x1c07884ab0266) (w 0x2b400d81f10022 0x140ea800f00f6 0x2200dc07b015a 0x18ac5ef868b0ca2)) (q (w 0x15ec40740ad89c2 0x169440c85bb1436 0x3c1a082dd0476 0x75600d80070022) (w 0x2b62708ceb0159 0x29941d384a10615 0x204c67581930012 0x220c9c4e10e6a))) (q (q (w 0x13c105801307c2 0xa6416b818503c2 0x183432982bf0472 0x286c1178a2b0aea) (w 0x2b40c984e10b76 0x18bc2d281d50626 0xb741a38137066e 0x44007801b0682)) (q (w 0x16ec29a84288027 0x1faa027c00f0b5e 0x1a341308429045e 0x4c027807b068e) (w 0x13a4008801b001e 0x12c15a40138036 0x6cc0f8809e8097 0x142708007007a)))) (q (q (q (w 0x1ee201ec00f00f6 0x169401e82ed045e 0x4c0028011001e 0xf4197801b00f6) (w 0x46008801b0026 0x4e4c38cd90995 0x2e1a008c3490021 0x8aa00dca6d0dfa)) (q (w 0x1b3c38a8393067e 0x2f242558abf0d2e 0x341c00d8166807b 0x34bc0c88315067a) (w 0x43a00dc00f0022 0x1c00d88190c3a 0xf5c2e184f68037 0x2f2a027c62b1c62))) (q (q (w 0x1cd434e8e5701b6 0x35ec410828a813f 0x4f457c8acd013e 0x44003801b009e) (w 0x13d402c401b801e 0x1dec056c00f100e 0x6e03d800f0036 0x1fac7188e190c35)) (q (w 0x3c1f2801b0182 0xe54078401b80f6 0x6e00783e50036 0x7f410b8257049d) (w 0x19646678d6702ca 0xf20b2c4ab157a 0x2af432c8ccf047e 0x3c008803d8956))))) (q (q (q (q (w 0x17cc13b801282cf 0x2a540b140138bda 0x1d3c00982a9049e 0x2af432c8ccf0322) (w 0x1c1c141638956 0x19dc0b3800502c6 0x58e03d800f0022 0xce40e984f502e1)) (q (w 0x90c3158315062e 0x384400941678f6e 0x1dcc15483ff04ee 0x1ff439a81670a6a) (w 0x1edc121874f0322 0x58c3fd87e90806 0x3c008807b0036 0x38c41b7804e8027))) (q (q (w 0x6e06e88190fda 0x4e007856b0025 0x90400485f906a1 0xbf46558ad1133e) (w 0x19dc2b68527045e 0x18a4008823d001e 0x1d9a0b1c0130b76 0x240d4859f067e)) (q (w 0x36f431c83150986 0x8f44238cab07ae 0x58c40785bb0c52 0x3c0098011000e) (w 0x3041178e7882c7 0x4c29b81630662 0x1a320b1c00f00f6 0x1418a8cab15a2)))) (q (q (q (w 0x16ec33b816301e2 0x3c1f2807b0026 0x2420b80aa81e3 0x2ae26184eb0a0a) (w 0x2ac2ca897b030d 0x15b417e822f0e62 0x4c2dd8537047a 0x59401e80050956)) (q (w 0x3c00880f10cee 0x19dc0b2877b00f6 0x3c403d8011001e 0xb9c0b38822807b) (w 0x8fc078840314de 0x14dc33b831f0022 0x3c03d87e90026 0x13ac12040ab807a))) (q (q (w 0x1cc42cd80090ca2 0x3c62dd82fd045e 0x1fe20b1c7750d91 0xf43f480ab01e2) (w 0x15ac009800f00f6 0x2b42494013801e 0x1c05c820d170e 0xcf4150403d8026)) (q (w 0x20840c885a50516 0x4439a803d1032 0x203a01ec00f0026 0x16ec1bd8e210ada) (w 0xf60098007007a 0x6c41bd801b100d 0x1c01e85630ace 0x96c008800f0026)))))) (q (q (q (q (q (w 0xd6a00dc0131cd6 0x16418a82ff10ce 0x13ec008823d0b4a 0x138402587c316ca) (w 0x1c735801b000a 0x58201ec00f0026 0x1660f085bb1436 0x16440c85670079)) (q (w 0x138402587c316ca 0x3c003801b000a 0x4c7358011047a 0x4411e82948037) (w 0x12e009803d8036 0x1660c88d070599 0x12c00d84290e6a 0x1faa00dc00f0026))) (q (q (w 0x8f400d8ad50ada 0x12c23584331cd6 0x4400782490c5e 0xf4002400f8026) (w 0x16009800f1cd6 0xda007c0eb1855 0xe72008c17909e2 0x22009c0ed0bfe)) (q (w 0x1c5e7401b87ea 0x12e47589ae807b 0x2ae03481b91381 0x36c34e8d850029) (w 0x2ac4d98af90486 0x9c41f8856b027a 0x2ae09e8ac2802b 0x1acc4408dc504e9)))) (q (q (q (w 0x2ca056c3ed1692 0x2ce28484190756 0x2e64438e351189 0x2e375800b0199) (w 0x20b2042c085014d 0x10640048a8f11f6 0x274c1b540a787ea 0x741b384a308aa)) (q (w 0x9a40a18c4d014e 0x1422c88250e92 0x15c55980cf1782 0x7602d806500c2) (w 0xe040568c6b0075 0x2f042618473118a 0x18441880d91566 0x2ca053c0cf01fa))) (q (q (w 0x16c00e80a716ae 0x33c55980fd00c2 0x3134042401d800a 0x120c00e40618286) (w 0x2200ec4fb0c5e 0x9a462680610856 0x162c2c38d5e810b 0xc8c1118684814f)) (q (w 0xedc1bc8150815b 0x140c255830501e6 0x25e44228271027a 0x38e420a84568167) (w 0x2d5c05940cd9782 0x81c0fc80cd09fe 0x74002884512f2 0x2b405c401d819e))))) (q (q (q (q (w 0x2b627f84ab192e 0x2140e38311064d 0x99447d8a73088e 0x164c34240b3800e) (w 0xbc29740f18cfe 0x5462ce8175087a 0x2f5a0b0cbf51255 0x1bd406f809f0d6a)) (q (w 0x59e067813d1796 0x81c4bf8e5d0199 0x5a40678bc71022 0x211413888e903f2) (w 0x325c15e81de82e3 0x13fc25585eb16ae 0x8437a845708aa 0x9c447481f9019e))) (q (q (w 0x159401d4185908a 0x59c0b881850e6a 0x2c7200ec01d000a 0xe041c5847b06c6) (w 0x5c660e801c82cf 0x34bc01f83671ab9 0x2b4324832115de 0x12ac6b382710172)) (q (w 0x2b649784a90946 0x1f14184888d1021 0x33c0564185905a 0x1ef46b68820815b) (w 0x5c40c280ad1012 0x2f8c00284a10956 0x1d8c53940ad803a 0x1c3e2862f105a)))) (q (q (q (w 0x59409181fc82e3 0x1f140a281710266 0x331a091cd67000a 0x231405c81a1031e) (w 0x1df402089ae8173 0x39cc256814f037e 0x33c05c40419192 0x104091892f14e2)) (q (w 0x48c4978e391ace 0x2e618a89108083 0x1ef434082550612 0x162c2c38809199e) (w 0x2b460e81230082 0x106003801d17c6 0xc740d4803f1745 0xfc11b40ad925e))) (q (q (w 0x1d45f78086807f 0x2b82043c00700e6 0x85435f4123849a 0x6c4484133908e) (w 0x6e16e82e51152 0x15c042c1430109 0x1934053801a829f 0x19d424882dd0cde)) (q (w 0x185c6bb8213019e 0x1dc400d4165800e 0x35dc10982dd05be 0x9c40b2401b800e) (w 0x33c00d828882cb 0x4cc1388165104a 0x1d1200dc6170e6a 0x23ec36180fd029e)))))))) (q (q (q (q (q (q (q (w 0x12a400d80cf029f 0x1a1200dc4a10946 0x26820b2c4cd0b62 0x4f400d41718c1a) (w 0x17141f380088037 0x6162f385df0c12 0x6c0c3c4ab1051 0x186427786348327)) (q (w 0x5d447e852e8353 0x203c0d8c25d0b3a 0x8a442283c305ba 0x220d9c007105a) (w 0x59409141b987aa 0x20843f0813d063a 0x12ac0d980031032 0x392200dc01b0326))) (q (q (w 0x14aa091c5270ada 0x2e24304892b0306 0x60e30b85790b32 0x1daa00dcc1d0035) (w 0x2c40c9c009085a 0x1fe20d9c47d06c2 0x1d6439d41bf8306 0x242e285e50856)) (q (w 0xf0c12888fb081e 0x185c6bb81e1037e 0x1d440c941bf800e 0x64e0df847d06c2) (w 0x64a0dfc17b006d 0x7aa0c9c01b0942 0x2d8c25b41c792aa 0x50c21880770b36)))) (q (q (q (w 0x7660d38baa83ab 0x64e00d8193038d 0x51c2af8dbf0011 0x3a243a241c789c6) (w 0x289401b41df8eb2 0x77c400417b82f6 0x24a00dc1930036 0xc743b4406b80d6)) (q (w 0x6c4aa882883fb 0x12ac3e1401b8326 0xadc31d41938f6e 0x60c3dc41ff8786) (w 0x836003849e8417 0x1ee45c485990309 0x82c1e1825111f6 0x185c2508d7703c2))) (q (q (w 0xc9c03f4185800e 0x1fe0038b95028a 0x128400d81850c2e 0x6440b688e8830b) (w 0x208440c816d84e2 0x1fea105c7350956 0x1cd410587fd02da 0xd3c0c9420b8006)) (q (w 0xd3a10ac0070036 0xadc10a4217800e 0x6c0c281930416 0x82e2558818830b) (w 0x1f145ca81831021 0x60e00d84a10266 0x189c09984a50f89 0x4ce00d84a10306))))) (q (q (q (q (w 0x64c0038bcf1cb9 0x4ce0c2801b0266 0x104c305801308f5 0x51408984f5065e) (w 0x9c40c882ad01b2 0x4e00187fb0c4e 0x4c15b81a90ff1 0x61409987b7100a)) (q (w 0xd6a009c01b0c4e 0x4ce0a281138656 0x2e54184811100fd 0x1f04250807f800e) (w 0x3052088c01b0026 0x4440c341838c5a 0x266a009c0131002 0x11ea088c057071e))) (q (q (w 0x41c300812d01da 0x5ea076c44304fe 0x17e43048aa11086 0x9fc07681a30262) (w 0x54c1338949020e 0x13c42bf875d0886 0x544193412d800e 0x13c4096804d0136)) (q (w 0x3634213880d000e 0x1f0400984a11812 0x2f3c00984e30036 0x26e003801b0f82) (w 0x26c096c00709f1 0x4c0d9801b0f82 0xf8450840138942 0x4ec07b85a101b2)))) (q (q (q (w 0x1d740678745064e 0x23ec53f80b306b6 0xc241338801028a 0x2d1a00dc0071632) (w 0xbac36685071cc2 0x78a04dc8c505c6 0x2c94239806d0252 0x1d14193814514fe)) (q (w 0x7244ec40b3800e 0x2c242e780b3071e 0x4ec3a280a100ea 0x4cc19384830136) (w 0x99c3ee834f06b6 0x205c68682dd028a 0x20045e7882b118a 0x207400d88290026))) (q (q (w 0x266c07e409b800e 0x3de08880fc8167 0xae0038bfb0055 0x1cc03689130151) (w 0x3dc0038a7f181a 0x2cc0a282670906 0x2a604d80131002 0x3640188e0f006d)) (q (w 0x3184039806d022a 0x29fc0048c0d020e 0x143c316814504ce 0x1782018c0071616) (w 0x49c08c83ef1662 0x2940368c0d0986 0xc4218838f00ee 0x2a409d87450906)))))) (q (q (q (q (q (w 0xb740a2827104ce 0x2f3c4158641118a 0x143c00d88291002 0x1b2200dc0070136) (w 0x6a018c2e305d6 0x4f40a7401b819e 0x1f046248829019e 0x279200dc01b1002)) (q (w 0x270201bc0070ec6 0xc2401b4073819e 0xdd426c40378f82 0x114c22b865f0876) (w 0x41421e81ee8137 0xf140388115004e 0x1dc2cd8baf16c6 0x1c135838f0862))) (q (q (w 0x18b44a38008804f 0xc9c03a80a11612 0x29fc239876306aa 0xb743ec80d9004e) (w 0x9ac01b88290212 0x1cc09b813b0e8a 0x200400d8483101a 0x200460e80070f82)) (q (w 0xc1c238401b8036 0x2c84300860b07c2 0x166412a888d1442 0x7ba01bc0070612) (w 0x1c1934075800e 0x29600389488143 0x4d2054c0071201 0x1c4fc40b3800e)))) (q (q (q (w 0x4460038a0a81ef 0x15da08ac0071485 0x1c30f4119800e 0x4a600386ee824f) (w 0x3032098c0070c61 0x1c12a4133800e 0x53e0038262826b 0x6ba0bdc0070345)) (q (w 0x1c1144185800e 0x68e0038332830f 0x29ca0d7c00705e9 0x1c08741b3800e) (w 0x7260038368821f 0x122026c0070099 0x1c1624049800e 0x66e003819a83c7))) (q (q (w 0x125a0f7c0070a35 0x1c0274215800e 0x13c40a88adc800f 0x33c46982dd101a) (w 0x33c46982dd06b6 0x554414801302a6 0x13e3e082670036 0x13e027812d0f81)) (q (w 0x20a2111c4bd059d 0x77c00d4229923a 0x13c0098229009e 0x13e05083588037) (w 0x93a0efc60f001d 0x964027422985a2 0xf02027c0a5028a 0x4f418e824d1162))))) (q (q (q (q (w 0x6340f381b68457 0x79e15b8ba8831b 0x8de60180cf1a61 0x42401882070359) (w 0x34343de87b1019e 0x8dc3e186410b02 0xc31381e70f76 0x1edc31381e70f8a)) (q (w 0xc6313874103ce 0x292084c20d0f71 0xc408440a584ce 0x742018c01b0026) (w 0x22aa084c1cb073e 0x6b61e182b7077e 0x1ee40f3ce190361 0xc41e181ad030e))) (q (q (w 0xc40340318036 0x20240b68810835b 0xc40d6c1ad0e6a 0x1cfa11cc01b0af2) (w 0x234c09d82dd165e 0x5ec11b88191382 0x5b211bc003019e 0x16242a4416d8e6a)) (q (w 0x39ec416423b8b0e 0x6442b4823b02da 0x8ee3138ba9046e 0x19041de81d70135) (w 0x1d2204dc73502da 0x235416e8b2f186e 0xc11d809b02f6 0x33c3138ba9046e)))) (q (q (q (w 0xc40098239035a 0x1ff40b6409b8036 0xc3a087fb100a 0xc400d809b035a) (w 0xc43de816c8137 0xc04d87bb0f8a 0xf601e809b8036 0x26c01e81d90f71)) (q (w 0x7aa018c01b0062 0xb74601403d919e 0x206c4678c011032 0x93457e409b8006) (w 0xc7446188b102ca 0x1cd409e882d1042 0x211416e8c0305ce 0x40a04dc13d0136))) (q (q (w 0x1d0404d83b90e82 0x230c20e822a8137 0x202418e880702ca 0x204404d87350006) (w 0x312440741038136 0xc4009810282db 0x11f40e241038036 0x204401e809b0ff2)) (q (w 0x4c00d809b0206 0xb743a140138062 0x61c13881f10362 0xf0c09e8735134a) (w 0x5b430b810e807b 0xcdc0ec403d807a 0x43c009403d807a 0xf40b6801b0c2e))))))) (q (q (q (q (q (q (w 0xf600d80310026 0x69c2bc81e7030d 0x1fe204dc3371756 0x40e04d83c308ce) (w 0x11f402a81a70c6d 0xf404d81030ff2 0xc419b86270006 0x1d2009c01b0026)) (q (w 0xbbc28c401b816a 0x4c0fd87f28063 0xf600987f301c6 0x4a202ac4d716b5) (w 0x130c19781af1ad6 0x2d627881be8137 0x16740d288bf0a5d 0x40e278814902ea))) (q (q (w 0x1fd2087c3e30565 0x4c0e0409d813a 0x31243f44129807a 0x4540f081088293) (w 0xf341e180031996 0x1ed40ff847f04ce 0x2744aa8013007a 0x2208ac03d0026)) (q (w 0x363411884dd03aa 0x24743ac84a10e72 0x4a40a480030cee 0x4c3f58579013a) (w 0x7643fb4149807a 0xcdc08a87eb0292 0x4e009803d0252 0x1aa08ac20d0079)))) (q (q (q (w 0x32dc3dd406b80da 0x454009803d0006 0x1b67458818807b 0x15c03280850e8d) (w 0x4c70a803c810b 0xf47238012807b 0xf60cc81008027 0x1cd436487910095)) (q (w 0x1aa208ac9a50097 0x131c42d80ff11d6 0x192464b83210596 0x31447b801f0e6a) (w 0x366200fc2710512 0x8a207fc9bf0986 0x31e427f813d01ca 0x321c02180e71cce))) (q (q (w 0xab406580c50436 0x9c408080e3184a 0x357c0aa87bc81cb 0x162c2c388251042) (w 0x381406d80ac81cf 0x81c175804a815b 0x347c0b1404b918a 0xa140c7844a8253)) (q (w 0x31407789af0556 0x24bc13883f10252 0x50420f83b08293 0x5b6356816387ba) (w 0x55c168871b0b19 0x14e65c855100a6 0x55e401897f0ff1 0x3fe09d842301fd))))) (q (q (q (q (w 0x4c3fd801d0fd9 0x1fd44bf87ea82eb 0x5d40ab8013003a 0x1eea0abc97902d2) (w 0x48640c80c90242 0xd6c0508151101d 0x324433884505ba 0x143c27d833704ce)) (q (w 0x2408581e282a3 0x6243cf81cb0966 0x8844bf87b9119a 0xb740a8850f04e2) (w 0x42e4438169118a 0x1d1c0c482690395 0x42c3e18759119a 0x143c138888702d2))) (q (q (w 0x23ec0e3410b82a2 0xaec067810a8333 0x18bc12d812102a2 0x206a085c1570026) (w 0x1043fb4121800a 0x5460098005100a 0x1f143618e890e91 0x1441680c9019e)) (q (w 0x1ff20abc01304b6 0x187409141a5803a 0xb2416741238fd6 0x6b6002882c834f) (w 0x141c8801d1009 0x20420d7c013035a 0x6bc0d68005034e 0x42e08580130242)))) (q (q (q (w 0x30943e183150099 0x200c22c806d19ea 0x6141ad41a7807a 0xc5413380a5030b) (w 0x33d461287c310ce 0x1164036850f007a 0x296085802d034e 0x309420583150f31)) (q (w 0x1b42dd86290a1e 0xb4052882d08b2 0x6cc3dd406d8216 0x1d8c0398015026e) (w 0x4c0368be30c5e 0x5743fd40a59026 0x28ca052c0a50217 0x6d45f081890702))) (q (q (w 0x25fc6ba816906e6 0x1a42b5861d0b32 0x4dc0d987b882bb 0x4c5f18073002a) (w 0x18bc3b187f91012 0x1b40ae806d0026 0x29409180a50026 0xfc405687b8802b)) (q (w 0x4c5f182710192 0x4c33b80e702ba 0x1b4052801504b6 0x200c0208012802b) (w 0x1b42b580150fea 0x386408840418026 0xfc405687c310ce 0x4c317876304e2)))))) (q (q (q (q (q (w 0x5402084fb1042 0x56009806d17c6 0x4c036856b02a2 0x140ae88108083) (w 0x6b4020825b0026 0x1b400980150242 0x1061c680e0802b 0x18ca00ac0dd0029)) (q (w 0x2bbc4cb85b7098e 0xe2036c6411cc2 0x269438e871f0002 0x190415e8e7300da) (w 0x12ac10380cc80db 0x29673980cf12f2 0x348a056c6f50229 0x137c03a859b154a))) (q (q (w 0x149c0d883150412 0x5c3fc88ff0266 0x347c103804b0f22 0x18b424180cf08d2) (w 0x2943fe87e90f6e 0x18bc7398335057a 0x143c39a80130c82 0x1b2025c01502ea)) (q (w 0x2f8c409806d8292 0x4c2b580690296 0x52c5f1806c814b 0x1b6009856b00d2) (w 0x13fc27e84371cd1 0x2b6c6a5862d0986 0x9c403687ef152e 0x5405280130ad6)))) (q (q (q (w 0x524039406d8096 0x52c5f1806d0ffa 0x12c2b5801500d2 0x361c0db404b8026) (w 0x249a036c6411546 0x347c103835b0f22 0x1ce13380cf08d2 0xaf473987bb028e)) (q (w 0x39cc03940a58c82 0x8d2039c641057a 0x23c21b81050306 0x3a40a0845500ea) (w 0x1bd401084df0362 0xbf429382dd002e 0x1ee406788450076 0x1aac0a3807309c6))) (q (q (w 0x39cc27d862d02de 0x2942878641057a 0x5e00a804b066a 0x4c01dc05f0f69) (w 0x292c13380b880bf 0x5c2c3825f08d2 0x12c00a833500be 0x33c09440178e6a)) (q (w 0x9c41f8821704be 0x18bc3b1806d0296 0x2f8c2b580150026 0x5e00b80690026) (w 0x362c356805b02c5 0x1a74733804309a2 0x242c4d7804106ee 0xaf43fe80cb018a))))) (q (q (q (q (w 0x40473980e3184a 0x5c00a8641007a 0x5b46c5403d8e6a 0x12e739864106ee) (w 0x97c54882671259 0x16c73381370096 0xc54643804309a2 0x31448589af0082)) (q (w 0x38c61282bd0196 0x13ec32086590202 0x5c00a8735007a 0x5c67a80171c8e) (w 0xf600287c4802f 0x4fa020c06501fd 0x2042021c013003a 0x11a41ad80a10362))) (q (q (w 0x99c021880502a6 0x4c002803d0a1e 0x4c317812c8087 0x5c090803d0086) (w 0xc6c05640438026 0x7cc369825f062e 0xb9c19b8a6f0ede 0x14402404b827a)) (q (w 0x10a025c0130096 0x392021c01512aa 0xd7202dc8250fca 0x309418a804d030a) (w 0x99c02d8805029a 0x196440d87c50a1e 0x1340028012809b 0x1360218017002a)))) (q (q (q (w 0x13400b804b0029 0x12e00980431cd6 0x40ee81db1aa1 0x15440298cb9184a) (w 0x5c021801317c6 0x14a000c0150096 0x2f8c000833704be 0x4c00a80430096)) (q (w 0x5600e80128003 0x28453881f10219 0x51403f835b0942 0x1fd43da830904ce) (w 0x5ea00ac735002a 0xc5401f401789e2 0x241ad84a107ea 0x23ec58c830900fe))) (q (q (w 0x1fa43db8267028a 0x1fba00ac0151006 0x560098015034a 0x13c41ad817b06bd) (w 0x219c422880f05ba 0x13ec33b85370192 0x7600a800104ce 0x1f0c27d8d650a85)) (q (w 0x54200ac015003a 0x6b400ec03d02aa 0x4c0008565002a 0x7e171801e802b) (w 0x89201fc2711a85 0x19045ec803f071a 0x9c42b2821d1ce6 0x132c4a740438026))))))))) (q (q (q (q (q (q (q (q (w 0x841db841d0a06 0xe402188eb01e6 0x159410e86c9007e 0x19045ec8e7304e2) (w 0xea200fc013003e 0x1f200fc01f0b0a 0x160c4a78b5b0a7e 0xe1420f86f10996)) (q (w 0x50401083b3076e 0x1ab401c88eb01e6 0x347c36686c90086 0x39cc1388565043a) (w 0xfe009864117b2 0x7c3fe8043819e 0xd6a025c0150002 0xfc16e85871a9a))) (q (q (w 0x99c0678145118a 0x54000804b09f6 0x1ef400f8042807f 0x5600a8001007e) (w 0xd6c1af80171021 0x14dc46282db05ba 0x4c002803d04ce 0x560008015019e)) (q (w 0x1514212849b01e1 0x841db83b3070a 0x1bdc37c80391102 0x367c0f686c916ea) (w 0x1cd453281f905be 0xc7444388c5121a 0x29c2b28271043a 0x400a80130d86)))) (q (q (q (w 0x2dcc2c74017819e 0x80c402401f84e2 0x5400081ed02ae 0x144124021802e) (w 0xe41f580208073 0x560098015002e 0x52010c0050fc9 0x4c00b8021019e)) (q (w 0x5e2318012802b 0x3a4421f8acf0571 0xdc4147884b13be 0xe1c2b280e3184a) (w 0x2ef400b80131986 0x94a00ac001002a 0x5e00981911a0e 0x860b5828d04d9))) (q (q (w 0x4c2b28be3002d 0x7600e8012802f 0x34bc59d874f049d 0xe401080690026) (w 0x159400e81ad1a3e 0x7a00ec013002e 0x74248827107e2 0x3e401080170072)) (q (w 0x4c5f180010aca 0x26f4067801500d2 0x171a000c001002a 0x2012009c099045e) (w 0x560d6800502aa 0x154a00bc0051021 0x39c3fe401d89e6 0x5600a803c803f))))) (q (q (q (q (w 0x9ca010c2670bc9 0x3d41d7403f8002 0xbec59c40438002 0x3d40d4404b8002) (w 0x4c40b404d8002 0x2b1400588de8027 0x1cd418e813d03ee 0x30c3ce400b8c82)) (q (w 0x15c0c48ccd055a 0x13c413381d10396 0xac407181790932 0xf6c26c40538002) (w 0x341c0f9843480b7 0x64457a8b3b031a 0x2c4a02fc0690ad6 0x73c26c83db07ba))) (q (q (w 0x1b62b58641129e 0x1a41fd8b7b098e 0x2812039c0010ad6 0x28a03ec8c90792) (w 0x1fe000849918d2 0x34047c159129d 0x23c4e740998002 0x205433c82a8811f)) (q (w 0x184410740a58bda 0x2572056c0010e0a 0x2b8205cc29f0bf6 0x105c02b850b1cfa) (w 0x16bc0c485e50022 0xb1c5808cc715de 0x24640fa800b05e2 0x232c0538343047a)))) (q (q (q (w 0x4278813d063a 0xc3c304807e8017 0x13c40bc85991256 0x8b4595407f8002) (w 0x1fc4168e5d0d36 0x4f4002800b104a 0x28c472e400b8e6a 0x316002802d10d2)) (q (w 0x2c040c88aef1a35 0xd0c4b6828b058e 0x4f418e80a71196 0x223472e40c98e46) (w 0x2bc2065c0050942 0xa6c0c086131cca 0x22406182970cf6 0x141c28584c307f2))) (q (q (w 0x209468482dd0196 0x2b3404f80c90fee 0x1427d849915f2 0x31400582bf027a) (w 0x39f2005c001066e 0x2b8434c86d500ba 0x325c5778b49168e 0x12ac25482f1058e)) (q (w 0x92a02ec00103ea 0x2240488e570daa 0x174283850b099a 0x299448c81f501be) (w 0x232c53485110686 0x17609e831d014e 0x141c28584c700b5 0x1c14050405b95de)))))) (q (q (q (q (q (w 0xe5c0a283550a9e 0x5e43e182b104ce 0x24603f800109e2 0x23a04fc00b0956) (w 0x27c04880010c82 0x4005817909e2 0x2b842278b68811f 0x20842b5824d1382)) (q (w 0x18b44a340918956 0x11dc02f80090416 0x24c241802701d6 0x24409d883b0f5a) (w 0x3041cb814504fa 0x12ac25084fb0326 0x2d4444640918002 0x1cd400584a10122))) (q (q (w 0x1f0a048c001011e 0x2bf2039cccf00e6 0x2be426680891a3a 0x27e53485070a16) (w 0x13b4083803f0035 0xbf414180090142 0x17c40c85270c5a 0x27c09d883b004e)) (q (w 0x12640608397028a 0x23c0488073199e 0x6e00087350016 0x336422b85f314b1) (w 0x22c456284d907be 0x73c4a7851300b6 0x333c00d8641139e 0x6e00080910e6a)))) (q (q (q (w 0x5c4049800f1329 0xa6c33d81810c26 0x133404480c3052e 0x1264283850b0986) (w 0x16e000827d0f7a 0x4ec0ae805f0f75 0x1ed415f8b5100b6 0x244047800b1462)) (q (w 0x16e000801b0b32 0x34742e281b90781 0x2bbc20b80890bc6 0x1ce534850b15f2) (w 0x418181370225 0x204c020805e813f 0x193404f80730fde 0x1d4300860b0c7e))) (q (q (w 0x85402585170ad6 0x16c343813502fe 0x23c048801b0b32 0x439a800b1462) (w 0x12846b68e5c8037 0x153c06181aa8083 0x12640bc82b1052e 0x123c0e7405b8002)) (q (w 0x22468e83c10236 0x142c57c8e6107f2 0x167456940739656 0x46a044c00515e6) (w 0x336c1c283750d6e 0x29f41fb802303e6 0x18442918af51676 0x2246ba85330242))))) (q (q (q (q (w 0x126408e80690ad6 0x16c0a2804109f6 0x144128397105a 0xd2c00440238002) (w 0x24c00e80270102 0x5141cb827d1cca 0x2f43fb401d8002 0x5fc0c080a1003a)) (q (w 0x1cc09d87490046 0x1041cb882d00b6 0x760008005104a 0x5a410a8af50241) (w 0x1f1400e807f0d0e 0x2c00287350036 0x1314049400b8002 0x11c00083970d76))) (q (q (w 0xac413381cb03a2 0x424c817909e2 0x76534811e8037 0x20a42cc830f02c1) (w 0x5e424c84a10956 0x28a011c00109e2 0xb74020c001120a 0x19040bc88c900b7)) (q (w 0x1ce01184f10002 0x20600081430391 0x2040a180d305ed 0x105c2618dcf0e8a) (w 0x20ac011869b0a0e 0x8e000813d00e6 0x24ac2b786110171 0x8c4148599061e)))) (q (q (q (w 0x5e4278801b0f82 0x6f2011c0010932 0x128425588290b32 0xba417940738002) (w 0x23e09e80899192 0x50c0228087175d 0x11e40928624808b 0x24c0d18b350ba2)) (q (w 0x50c0698045078a 0x373c3a281270102 0x1a6c28384170986 0x4f440e808f1056) (w 0x8c19b82bf00e6 0x72022c0010016 0x7609e8a711566 0x20a43f980071056))) (q (q (w 0x2074039804501ba 0x116000800b0e6a 0x1284255888d1051 0x197c6be866280e7) (w 0x21e538883c8103 0x1c2048c7190101 0x1842608cf10f5a 0x105c20e87a1090a)) (q (w 0x453884fb0a0a 0x25d401a813280c3 0xd600084991aea 0xd440b85691491) (w 0xd6320865f0b2a 0x24204fcd1d0341 0x29fc0308035168e 0x4ec3a2826b004e))))))) (q (q (q (q (q (q (w 0x28c43f98483010e 0x207427d8641028a 0x1f041cb80730046 0x141a011c0011052) (w 0x4ec56040278136 0x1cc011882b004e 0x11400087c1072e 0xda011c7350016)) (q (w 0x1f040118dd70906 0x2e00584fb008a 0x37441480070fe5 0x41b240238002) (w 0x5fc2ce8280804f 0xd60c381270232 0xde00082f90811 0x24c06a802909a5))) (q (q (w 0xdc0f1819b03a2 0x40bc849904fa 0x594740801c808b 0x7618e88191042) (w 0xc7400e8ae91805 0x20b200ec13d0006 0x842028c00100a2 0xc5408c88df047a)) (q (w 0x1c1401786090d16 0x61c0bf859d0602 0x74028800715a2 0x37404e86270af2) (w 0x39143e140078002 0x274313873d000e 0x1cd4000857901ba 0x2a5c04740078016)))) (q (q (q (w 0x11423f401d8956 0x5e407a86a30086 0x42bc84fb0087 0x14c40ef800880a3) (w 0x2cd4017807700e2 0x53c0418b630ea6 0x50c24c845d00ea 0x105c1008001015a)) (q (w 0x4f459584c30d36 0x274c24280fd0186 0x373c55984190e92 0x206c3fb869b1656) (w 0x12ac09e8e5f104a 0xeb2030c069003a 0xc0438283730c22 0xa4423f818702fe))) (q (q (w 0x14400e882700c2 0x15e400184fb0932 0x189c4a1401d8002 0x14600082d50e7a) (w 0x10a030c2690e65 0x427d800b0af2 0x804320805a8087 0x13ec0c986410cc6)) (q (w 0xd439940718cb2 0x43e2813b0156 0x3f406180ac806b 0x1c43e28035030e) (w 0x1a44de87b50c4e 0x1cd400e87bb0086 0x15e402880070006 0xa72003c4fb0016))))) (q (q (q (q (w 0x423c400b8002 0xd600082d4803b 0xa5a021c001053d 0x449240718002) (w 0x1de000849880e7 0xbea041c00104f5 0x40bf40878002 0x2460008302811f)) (q (w 0x2ca04dc001061d 0x429c409d8002 0x2ae000854e8147 0x462059c00104f9) (w 0x43bd40b98002 0x3160008620817b 0x4c2033c00100cd 0x436c40c98002))) (q (q (w 0x33600086a28197 0x1c0a067c0010a25 0x438240d38002 0x396000873081c3) (w 0x1cf2073c0010a19 0x414140e98002 0x35600080d481e3 0x1172079c0010d0d)) (q (w 0x418040ff8002 0x3d600080f48203 0xac2083c00102f1 0x41fb410d8002) (w 0x44e00081728223 0x12208ac0010a99 0x40f740498002 0x476000837e8233)))) (q (q (q (w 0x25208fc00103c9 0x400840958002 0x600080d68023 0x7dc2f982770581) (w 0xc74466812b1a42 0x159c320819110fe 0x1a411e81b681af 0x48e0a9846906b6)) (q (w 0x2da01ac035042d 0x46c2aa8a050dae 0x1a040548a3c816f 0x45416485af0b7e) (w 0x1d2054c0770b32 0x1d208ac03f0426 0x46e07880e50b7e 0x292c17082e90881))) (q (q (w 0x1122092c3a5106e 0x47c08b8093017e 0xe6403a809d0106 0x149c03b8a331b8e) (w 0x2fe316856d01e2 0x224208bc8f50085 0x2f6c00484af022a 0x166c200894f03d2)) (q (w 0x3940fb8b3d0b2a 0x1dc18e8a4b0b5e 0x190407885270e6a 0x73208ac62d05fa) (w 0x49e2ac8d29122a 0x2540688d9708a5 0xabc1fe81298be6 0x159c43f88cd18ba)))))) (q (q (q (q (q (w 0x1cd418e807f0322 0x1c00288050ffa 0x5a457a810680ff 0x1c03f87b701e6) (w 0x12bc253863c80ff 0x41c27884010132 0x1cd406b8b3d1abe 0x1fc40186410ffa)) (q (w 0x1c002880508b2 0xc84067807c81e7 0x9dc04a834c80fb 0x33e15482af0be6) (w 0x33c1908e1101cd 0x17c59d818d048a 0x6442b3806907f6 0x200c07987b70036))) (q (q (w 0x1ff439a845900fe 0x17e0038005100a 0x190429d8d5f0f6d 0x25c03d899900a6) (w 0x17c29e87e90182 0x17e0038005100a 0xfc33983e90011 0x35d408d80870c9e)) (q (w 0x1fa42cc82fd0c5a 0x1c03b80dd1006 0x7e4065407f8a4e 0x28140da8213198e) (w 0x15642ca8189039a 0x15b429380e51a52 0x47c09940878c5a 0x130c0a280830942)))) (q (q (q (w 0x2d6c03a832301ce 0x21c2d785bf1496 0x120c078807708d2 0x6c2b580690c5e) (w 0x1fc3fe81150f6e 0x1fec0038005100a 0x14a03fc00700be 0x1ec35387b70ad6)) (q (w 0x1fec2b6807f0fd2 0x1c002880500be 0x17e04d8c0280a7 0x1ee2bc80f50089) (w 0x1fe25784a703f9 0x11ec307815f15e9 0x23843b984c30702 0x15a403f82af01b2))) (q (q (w 0x11643fe873500ee 0xc3fd807b0322 0x17c4018641063a 0x15e431380e90f6e) (w 0x17e00380531002 0x61c27a8d9301c1 0x20c5be80e08107 0x17c4028569030e)) (q (w 0x15e4313807b0322 0x14c40080030ff6 0x202c0e5405f800e 0xdc40281e3063a) (w 0x1dc08380f5079e 0x1fec4de80e30af2 0x1eda01bc0070006 0x17c3f4803700a2))))) (q (q (q (q (w 0x1c02988010af2 0x109c2e2808a806f 0x21400483b300ea 0x9fc1b9859b01fe) (w 0x3834070852d0066 0x1dc30086030c0a 0x14606284f1020e 0x14e32384870d05)) (q (w 0x16c42a283d90e01 0x17a42f5801880bf 0x14c02f86810d0a 0xa946fc4019814e) (w 0x113421286470bea 0xecc1da837506c6 0x3fc0f1801100ae 0x68404f80c30dfe))) (q (q (w 0x1dc2d885450a82 0x62408380070e6a 0x59c2a34053832e 0x3642f48647159e) (w 0x14c71186810d0a 0x299400381970032 0x138c0288735063a 0x3146568459014e)) (q (w 0x2ec200cc0370a6e 0xdcc1db8451163e 0xe0423d860f023a 0x3b42a58acf010a) (w 0x233434a80d90be2 0x14400c82af18ba 0x31465684e3028e 0xc7429b80070e6a)))) (q (q (q (w 0x20a40d68037014e 0x6601b87410446 0x1d42cd803f1875 0xbf431684df12ea) (w 0x6440c852701e2 0xdc111810700ee 0x161c23080988033 0xc7400387351496)) (q (w 0x14b4019811680a3 0x14e03b86030c0e 0x165c05786a50e29 0x1c39a807e80bf) (w 0x13c4028801880f7 0x126a041c459020e 0x197c36684cb0df2 0x1ac008408583ee))) (q (q (w 0x4e411e874900d7 0xaa41a183410312 0x22e00285ed0cb6 0xe1434e88811b69) (w 0x25e70886cd0d92 0x2f6c155805f0595 0x25a02fc27705c2 0x125204dc195032e)) (q (w 0x8642da834706c6 0x37c2f880970a92 0x26c15782a90d2a 0x22c0fb805300be) (w 0x13c408384af094e 0x299429b8bc70072 0xde450e405f800a 0x184402081110bda)))))))) (q (q (q (q (q (w 0x9c55f82dd05d2 0x1dc532805f001a 0x10601c84f1020e 0x37e43a4826900d5) (w 0x56a02fc189054e 0x17a440a854b07fe 0x269406d809680d7 0x74c1c2833b1092)) (q (w 0x22e18b831b1c22 0x9a42968b7d02ed 0x19843a485950866 0x1ac04582e9048e) (w 0x41c03b84af094e 0x1ae18d800509e2 0x184402186951399 0x3401382dd0c06))) (q (q (w 0x2f1c020805f00d6 0x13c408380770166 0x1401c84e30a6e 0xf8c0148102801b) (w 0x464528825d021e 0x13842788107030e 0x14dc041800d1056 0x6401b87410e6a)) (q (w 0x166c01f8286801b 0x18b426f897500ea 0x205c29380f105fa 0x1d2013c10700ee) (w 0x18b426f803301fe 0x144090852701e2 0x13c400c800d004e 0x1d0422c8077020e)))) (q (q (q (w 0x4a4466400d806e 0x161c2d88c5d055e 0x1c39a84e50ace 0x660c8831d08b2) (w 0x1d0400c80c51051 0xe6406a80928033 0x2a020ca33017e 0x6d413781690066)) (q (w 0x51c0208189119a 0x15b4034856b0166 0x1dc062810b0a4e 0x12d474940438cee) (w 0x42c17e80a90086 0xafc00c831d000e 0x46a021c3370e82 0x205c41485990096))) (q (q (w 0x663a080190086 0x20aa021c0c50359 0x1d0400c80430046 0x35c2b5869e8033) (w 0xc7439a8a4b0b0e 0x8e01b800d0032 0xc741a3824305e5 0x198c19f89728087)) (q (w 0x15a403f80430c82 0x1c39a81910097 0x64011881d08b2 0x17e01b8741001a) (w 0x6440e845900f5 0x36343a2406b8e82 0x1ac044813909c6 0x17c40b82fd1766))))) (q (q (q (q (w 0x643a08023103a 0x3422011c037001a 0x395c04a834505c2 0x3ec4d28acd018e) (w 0x15ac0348b6b01fa 0xcc137800a80bf 0x6d419e81690552 0x2e034807712e6)) (q (w 0x28cc0208399097d 0x51c02f800b0312 0x15b417e856b0166 0xe402c881b0a4e) (w 0x1d0415f8735000a 0x3400c8659066e 0x14ca00cc023006e 0x167400e837d0156))) (q (q (w 0x61c05c855f011e 0x20ac270862b00ee 0x3415f80230032 0x3619b80370e82) (w 0x33a00cc02d0409 0x161c0c885670256 0x2cf4200864103ee 0x342011c31d1496)) (q (w 0xabc2f980ef19b2 0x13c4028402d919a 0x62c0054051820e 0x10a409285270ada) (w 0xafc02f80230ad6 0x292c735858700a2 0xe8c18e80190182 0xdc39a862f000a)))) (q (q (q (w 0x302005c00d066e 0x3340264019818a 0x8e278810701ea 0x1d4014819d0169) (w 0x166c07f837d03c6 0x3c44ba811d0066 0x1fcc65b88170a4e 0x1dc08384f10046)) (q (w 0x28fa014c00d0016 0x10bc0188bb30b7a 0x205c3a284c30866 0x26f40318b3d0702) (w 0x1fcc240899901c6 0x1cd43f7804a8063 0xc743ad8191000e 0x347426483c08067))) (q (q (w 0xe2459e84cf1972 0x5f43f6899909ce 0xa401880030066 0x2c00c87350c82) (w 0x32200cc037001a 0x46d1402994a2 0x1fcc41580e30872 0x26f400940018046)) (q (w 0x2b2009c7f31056 0x157c014810112ba 0x15e43fb802989d2 0xc40148e5e8063) (w 0x400980030af2 0xdc006800b0032 0x42411981ca8003 0x2e08682670042))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1876033),(1,2040039),(2,2089081),(3,1876065),(4,14631420108),(5,8560325192477689806888),(7,9076798001593970188423),(8,1031421082832273448),(10,567521730890563648),(11,15301853305),(13,15369510952),(14,12349448325),(15,139646299103328),(17,16711983144),(19,9150616503080159330344),(21,66498447197159077107204240),(22,11602063208964359352896771200328014875871288803361),(23,1613965),(26,2040001),(27,1876192),(28,8456708203),(29,1013427572023410752),(30,105561572974656),(31,9076897086833690337467),(32,5152356030931239801781871462056082),(33,4686036002954126106656),(34,1044961022061248552),(36,1135034112643694632),(39,106115490054184),(41,9113736533431156711546),(42,2576175535504660282335779562733614),(45,70126146885093317661130813),(46,572010483419717672),(48,864788439529488400),(51,135802304004260),(54,314474553374875993472774979625),(56,103366442385556),(57,2040053),(58,12483674284),(59,2007269),(62,4686036002953991929900),(64,1639378992027631692),(66,1393962650317439655024654326449777670967738414),(67,323987199412315858504094900527679186214920),(70,4095636594410358423596),(72,16980123837),(73,9798992004),(74,3837220027449531883541),(75,170158797841039024404830329078504254226438),(76,8560320664684377120860),(78,1548462),(79,15089914084437684404230),(80,12953575596),(81,1031425481684189317),(82,572024779621326886),(88,136904298946775),(89,1761427),(91,21104029996757999135901781568491208748),(93,1013406682913538184),(94,125350835830825),(98,16980418785),(103,20771337627072402251277972371719659558),(104,262472306053440095837630251028),(105,136904298913985),(110,1015895),(114,1071986469190279383),(115,4686035995257477783598),(118,69521536662593875073040534),(120,15504023725),(122,16711622696),(123,12953559214),(131,15369281576),(132,70126183868681498664402984),(134,12953526312),(137,11611185192),(142,125909249589288),(145,8301904132357965029414),(147,4990062092083231716632053020885033),(149,572025879065534511),(170,16980385985),(174,9335092958719466479657),(198,4685941425711475925000),(204,139103322210519),(207,127004801294376),(221,5839044670),(225,101716033871912),(229,8560118009300832780328),(231,68727664771117),(232,8560118009300698333224),(251,563017027993190445),(267,1581240),(273,139103590686760),(275,9298194909241750716457),(307,12953460776),(319,137454054760658),(323,981897982155620454),(329,9150598493086072537208),(364,9076897086833086128283),(382,127008962699471),(404,1121520017173307552),(406,1099005318041018564),(425,544992184458788905),(438,1031448023484866600),(480,15053020595190753755202),(481,16712015912),(487,1148554810553204776),(509,572025879132758024),(542,8707732500884695056524),(559,1130533264211607716),(564,1581245),(582,6376087572),(590,13221470299),(623,1108012517094187048),(632,15638241320),(687,15101313229),(702,8302034746649542697120),(703,123709957972161),(731,1648378493358686254),(740,1035933475532513344),(798,262472306053458114634320543810),(842,74357129228999522687541286),(871,1842030525603495980),(875,8389353532),(922,67),(928,136904567431383),(933,68725986967572),(935,57181517258799),(942,1117012568181407864),(948,2576175536713659888931101622157374),(1051,69827377741886),(1055,69825297276990),(1060,468430990793293846),(1077,1116981226327769152),(1088,218257487446025),(1098,1121530462735098040),(1164,8523227183),(1184,101716705206406),(1210,1099008066954502308),(1244,9076770979996205498463),(1246,6912925737),(1286,1013428677844271264),(1291,869295894897680544),(1304,8523620439),(1317,69827377872958),(1339,981897982156210240),(1375,68725651284027),(1402,6912548900),(1437,544992182982221832),(1438,69827377741889),(1453,69827377872990),(1481,923346238124064922),(1497,1117016417478754424),(1513,8301967182757513920662),(1565,1135026966690889852),(1568,69823350849558),(1582,69825297104934),(1667,544994385696464934),(1669,495453140527923222),(1678,224854557237254),(1711,69827176546369),(1712,14610384314611744227394),(1713,139103523545184),(1722,1099008066954502340),(1750,1013431976647590081),(1757,307041169819174327052021547028),(1765,1117016417143103608),(1776,130304812507261),(1778,32039854985043497655115782),(1780,999917878962077875),(1825,126457864577158),(1845,15100485719),(1851,125359426846929),(1859,1117016417008877632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752604 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1f0c006c10d042d 0x129c02d86d68027 0x292c2c387688033 0xfec6f280f88043) (w 0x19403080108053 0x65c153802900ae 0x12bc32080190312 0x1ef408384f10132)) (q (w 0x2f4c2cd8a768023 0x7c429180750a5a 0x3b404b85f5020a 0x36c06f82a3025e) (w 0x13c4083807701b2 0x51c18a84e30a6e 0xa2018c01b0f7a 0xe2c13c8d611102))) (q (q (w 0x342c42482ad0b62 0x172400886950062 0x64029801b0f7a 0x13c404c84af0c82) (w 0x14dc1118013020e 0x84191832109c6 0x6422c80070e6a 0x13c404c84af0c82)) (q (w 0x41118013020e 0xbc05d4011806e 0x4742cd809d0056 0x137c0cf81c31282) (w 0x10429380f112ea 0x11405981470f76 0x13c408380770036 0x26425080110446)))) (q (q (q (w 0x13c4083864100a6 0x411180050026 0x6c01e4011806e 0x28a008c0010022) (w 0x1bc28a8de9004a 0x11c50b84331c86 0x74408482930016 0x99c1b685370396)) (q (w 0x443e08027021a 0x1d04000810709e2 0x3143e1400b806e 0x17cc2468dba8023) (w 0x317415485b1012a 0xd6c18a8681055e 0x534113823d08d2 0x159c052801102aa))) (q (q (w 0xdc39a85370322 0x1f0a008c0070002 0x36b2009c7bb02ba 0x49c61d80198bae) (w 0x534234855f06b6 0x15b417e862d0142 0x55440c852701e2 0x7c00884e30026)) (q (w 0x401b8007002a 0x33a008c0050016 0x2cec0c681f300fa 0x159c0348af507f6) (w 0x48a009c1911a0e 0x1cd40094015862a 0x18f200dc0110016 0x29dc1ea832d093a))))) (q (q (q (q (w 0x16fc5ad8075007e 0x15ac1fd80870b5e 0x3c417e862d00d2 0x1dc3dd87bd0a4e) (w 0x7e22c80070e6a 0x27c68e84af01a1 0x63c0c585b70e4a 0x24640f980ce8043)) (q (w 0x20dc01081b7036a 0x8603483fb1496 0x129c0c782a70051 0x15ac0738123095e) (w 0xc8c18a80691026 0x962b588130042 0x8652585870041 0x149c0728de1024d))) (q (q (w 0x35d2013c62d0ada 0x174c2eb80090afa 0x3dc03a835b007e 0x53405080270b7e) (w 0x3c417e862d09c6 0x6c00f80250a4e 0xdc003873500ee 0x2c00884590002)) (q (w 0xd4c1c280ce8037 0x7cc2b5874f0322 0x5457a80691676 0x15ac01c803d0322) (w 0xd6c00c8008802b 0x284234857f024e 0xbf431684e3029a 0x206c29380f10ada)))) (q (q (q (w 0x4400d803d002a 0x401b8735000a 0x3c3ae40058016 0x24c301860f04fe) (w 0xbc03c853308be 0xd6c050859d087a 0x2bd40db8169047a 0x15a40c8806900ee)) (q (w 0x157c05984690e82 0x1f04003886b09c6 0x1d04002800b0002 0x119416c4007806e) (w 0xcb42bf85211726 0x1d401f8287085a 0x54c5d981270b7e 0x3c4293807708d2))) (q (q (w 0x205c31682fd0ada 0x1f0400580070e82 0xdc3a080050002 0x1e735803a800b) (w 0x3a1c3da89bd0045 0xd44de87f28013 0x140038009001a 0x3a1a004c0370002)) (q (w 0x372a005c7bb0006 0x2400580350902 0xdc0008005000e 0x12bc55f80848003) (w 0x129c31e8054800b 0x12bc0364007895e 0x2dc41b40098776 0x202005c64103ee)))))) (q (q (q (q (q (w 0x3e38d83c1094e 0x4621b89b9107d 0x439a80bd00b9 0x43dc80010ff2) (w 0x5140508354802b 0x434027401988d2 0x1d2c407401b8122 0x24c06180eb0022)) (q (w 0x7418a807100ce 0x99c00c83550226 0x43423481450166 0x5400d80010906) (w 0x2f2008c0010ff2 0x400cc7f90002 0x2f400640118022 0x400a80110fd2))) (q (q (w 0x1cc31386348023 0x4600880f50786 0x2f400880010fd5 0x28c400087f90002) (w 0x662008c0010ff2 0x4400084fb1ac6 0x440780010fd6 0x14005401581ba)) (q (w 0x2cf46af812b0802 0x20243e784fb063a 0x400a80110c82 0x1ee4009800c800b) (w 0x400a87cf000a 0x87c0168346800b 0xc7400884fb1232 0x19046af8b3d0802)))) (q (q (q (w 0x1c55f808c8017 0x1f3c00284fb0016 0x100418e81f71012 0x19040088d5f167a) (w 0x1b3a005c001002a 0xc840078007039e 0xfec01080090646 0x53402480690ad6)) (q (w 0x14403800b0f72 0x20243e7801109f6 0x400a86410cb2 0x10c09b8a0c800b) (w 0x2c407a87b91cee 0x1cc44a80d308fa 0x20240088005101a 0x1600087eb002a))) (q (q (w 0x87c2a282770119 0x7dc1578c4109a2 0x38c59e81bb1abe 0x540028641063a) (w 0x447358004800f 0x1c01a87b8800b 0x160008005101a 0x5a003c1470651)) (q (w 0x440680050002 0x400288108013 0x3d403983cf000b 0x116400c400b8012) (w 0x1a006c0010016 0x24002800d09c2 0x201a002c0010fd6 0x140048003137a))))) (w 0xb0002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h42 h44 h50 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752604 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨(R u79 Z331 79),(R Z1282 u91 91),(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1538 78),Z2444,Z3746⟩,⟨Z929,Z1765,(R Z2697 u100 100),Z4019⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),Z2026,(R u121 Z2981 121)⟩,⟨Z400,Z1340,Z2329,Z3328⟩,⟨(R u79 Z756 79),(R u27 Z1566 27),(R Z2487 u128 128),Z3823⟩,⟨Z981,(R u36 Z1821 36),(R u120 Z2794 120),Z4041⟩⟩,⟨⟨(R u1 Z103 1),Z1188,(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨Z455,Z1447,(R Z2376 u106 106),Z3505⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2607,Z3912⟩,⟨Z1022,(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120),Z4076⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),Z1504,Z2414,Z3608⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,Z2646,Z3998⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u120 Z2908 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4142 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R u79 Z344 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R Z3259 u128 128)⟩,⟨(R u78 Z651 78),(R u78 Z1542 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨Z936,(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z4025⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4165,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2046,(R u121 Z3036 121)⟩,⟨Z405,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u42 Z2340 42),Z3445⟩,⟨(R u79 Z767 79),Z1583,Z2580,Z3866⟩,⟨Z990,(R u36 Z1830 36),Z2798,Z4045⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R Z2112 u106 106),(R u57 Z3118 57)⟩,⟨(R u42 Z469 42),(R u21 Z1461 21),Z2387,Z3521⟩,⟨(R u79 Z811 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3917⟩,⟨Z1035,(R u101 Z1894 101),Z2850,Z4084⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u120 Z1227 120),Z2201,Z3204⟩,⟨(R u79 Z551 79),Z1515,(R u79 Z2418 79),Z3613⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R u36 Z2657 36),(R Z4002 u50 50)⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u57 Z2923 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4147 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨Z372,Z1316,(R u37 Z2291 37),Z3263⟩,⟨(R u78 Z715 78),(R u78 Z1546 78),Z2474,Z3773⟩,⟨(R u27 Z945 27),Z1791,(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u120 Z2053 120),Z3098⟩,⟨(R u1 Z420 1),Z1431,(R Z2353 u14 14),Z3489⟩,⟨(R u79 Z774 79),(R u79 Z1595 79),Z2591,Z3901⟩,⟨Z1002,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2823,Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1215 120),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u42 Z479 42),(R u85 Z1484 85),Z2399,Z3545⟩,⟨(R u78 Z818 78),Z1643,Z2630,Z3984⟩,⟨Z1041,(R u101 Z1901 101),(R u120 Z2888 120),(R Z4088 u50 50)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u57 (R u27 Z1239 27) 57),Z2217,(R Z3208 u128 128)⟩,⟨(R u12 Z567 12),(R Z1525 u14 14),Z2425,Z3663⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1704 65) 101),Z2677,Z4007⟩,⟨Z1076,(R u101 Z1940 101),(R u57 Z2927 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u36 Z2016 36),(R u121 Z2974 121)⟩,⟨Z386,Z1336,(R u101 Z2311 101),Z3321⟩,⟨(R u78 Z721 78),Z1557,Z2483,Z3816⟩,⟨Z959,Z1811,(R u120 Z2790 120),Z4035⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),(R u57 (R u42 Z2067 42) 57),Z3102⟩,⟨(R u65 Z443 65),(R (R Z1441 u76 76) u91 91),Z2369,Z3498⟩,⟨(R u12 Z794 12),Z1608,Z2598,Z3908⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1873 37),(R Z2830 u56 56),(R Z4071 u50 50)⟩⟩,⟨⟨(R u12 Z149 12),Z1219,Z2170,Z3158⟩,⟨Z512,(R u85 Z1493 85),Z2409,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u128 128),Z2642,Z3990⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),(R u120 Z2897 120),Z4093⟩⟩,⟨⟨(R u78 Z290 78),(R u57 (R u27 Z1251 27) 57),Z2221,Z3226⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1532 78),Z2429,Z3670⟩,⟨Z924,(R u42 (R u36 Z1727 36) 42),(R u120 Z2684 120),Z4014⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z2931 121),(R Z4133 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨(R u79 Z334 79),Z1288,(R (R (R Z2275 u76 76) u100 100) u106 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1539,Z2450,Z3749⟩,⟨Z930,(R u36 Z1770 36),Z2700,Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4159,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u36 Z2029 36),(R u121 Z3026 121)⟩,⟨Z401,(R u27 Z1353 27),(R u42 Z2330 42),Z3384⟩,⟨(R u79 Z762 79),(R u27 Z1571 27),Z2488,Z3824⟩,⟨(R Z983 u91 91),(R u36 Z1822 36),(R u120 Z2795 120),(R Z4042 u50 50)⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨Z459,(R u21 Z1449 21),Z2382,Z3506⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z3913⟩,⟨Z1023,(R u101 Z1889 101),(R u120 Z2841 120),Z4077⟩⟩,⟨⟨(R u12 Z158 12),(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1507,(R u79 Z2415 79),Z3609⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),Z2647,Z3999⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4143 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R Z3260 u128 128)⟩,⟨(R u78 Z654 78),(R u78 Z1543 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u27 Z941 27),(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),(R Z4026 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4166,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u42 Z2341 42),Z3470⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),Z2588,Z3868⟩,⟨Z993,(R u36 Z1831 36),Z2799,Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u56 56),(R u42 Z2124 42),(R u121 Z3132 121)⟩,⟨(R u12 Z473 12),(R Z1470 u157 157),Z2388,Z3522⟩,⟨(R u79 Z812 79),Z1633,(R (R Z2618 u59 59) u179 179),Z3981⟩,⟨Z1037,(R u101 Z1895 101),Z2851,Z4085⟩⟩,⟨⟨Z173,(R u120 Z1228 120),Z2204,(R Z3205 u128 128)⟩,⟨(R u79 Z556 79),Z1518,Z2420,Z3645⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R u36 Z2667 36),Z4003⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u57 Z2924 57),(R Z4125 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨Z373,Z1325,(R u101 Z2304 101),Z3317⟩,⟨(R u78 Z717 78),Z1548,Z2476,Z3774⟩,⟨(R u27 Z953 27),Z1808,(R u101 (R u85 Z2746 85) 101),Z4031⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u120 Z2057 120),(R Z3099 u128 128)⟩,⟨(R Z429 u137 137),Z1433,Z2358,Z3491⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),Z2592,Z3903⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2824,Z4066⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),(R Z2404 u15 15),Z3546⟩,⟨(R u78 Z819 78),Z1644,Z2636,Z3987⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z4090⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1242 57),Z2218,Z3209⟩,⟨(R u12 Z570 12),Z1527,(R u79 Z2426 79),Z3665⟩,⟨Z920,Z1712,(R u120 Z2678 120),Z4008⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2928 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z2020,(R u121 Z2976 121)⟩,⟨Z392,Z1337,(R u101 Z2320 101),Z3322⟩,⟨(R u78 Z722 78),(R u27 Z1558 27),(R Z2484 u128 128),Z3817⟩,⟨Z968,(R Z1813 u100 100),(R u120 Z2791 120),Z4036⟩⟩,⟨⟨(R u1 Z91 1),Z1180,(R u57 (R u42 Z2070 42) 57),(R Z3103 u128 128)⟩,⟨(R u65 Z446 65),(R (R Z1443 u76 76) u91 91),(R u78 Z2370 78),Z3500⟩,⟨(R u12 Z795 12),Z1609,Z2600,Z3909⟩,⟨Z1016,(R u37 Z1875 37),(R u120 Z2837 120),Z4072⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1220,Z2188,Z3168⟩,⟨(R u27 (R u12 Z515 12) 27),Z1496,Z2411,Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u128 128),Z2643,Z3991⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),(R u120 Z2901 120),Z4094⟩⟩,⟨⟨(R u78 Z291 78),(R u121 Z1268 121),Z2222,Z3227⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1533,Z2435,Z3689⟩,⟨Z925,Z1757,(R u120 Z2686 120),Z4015⟩,⟨(R u21 Z1082 21),(R u37 Z1961 37),(R u121 Z2932 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨(R u79 Z335 79),Z1305,Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1540 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨Z932,(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R Z2035 u56 56),(R u121 Z3027 121)⟩,⟨Z403,(R u27 Z1355 27),Z2332,Z3441⟩,⟨(R u79 Z764 79),(R Z1577 u15 15),(R Z2511 u50 50),Z3825⟩,⟨(R Z988 u91 91),(R u36 Z1825 36),Z2796,Z4043⟩⟩,⟨⟨(R u65 Z116 65),Z1194,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R u12 Z462 12),(R u21 Z1452 21),Z2383,Z3517⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1630 u64 64) u160 160),Z2613,Z3915⟩,⟨Z1026,(R u101 Z1890 101),(R u120 Z2842 120),Z4078⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1225,Z2197,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u27 Z528 27),Z1511,Z2416,Z3610⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u36 Z2655 36),Z4000⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4145 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R Z3261 u128 128)⟩,⟨(R u78 Z700 78),Z1544,Z2466,Z3756⟩,⟨Z943,Z1782,(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨(R u1 Z414 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3473⟩,⟨(R u79 Z772 79),Z1588,Z2589,Z3899⟩,⟨Z995,(R u36 Z1834 36),Z2804,Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R Z1206 u56 56),(R u42 Z2126 42),(R u121 Z3137 121)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u85 Z1475 85),Z2390,Z3524⟩,⟨(R u79 Z813 79),Z1637,(R (R Z2619 u59 59) u179 179),Z3982⟩,⟨Z1038,(R u101 Z1896 101),Z2852,Z4086⟩⟩,⟨⟨Z179,Z1229,Z2205,(R Z3206 u128 128)⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1521 u14 14),(R u79 Z2421 79),Z3651⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120),Z4004⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R u57 Z2925 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2009,(R u121 Z2945 121)⟩,⟨(R Z376 u136 136),Z1328,(R u101 Z2307 101),Z3318⟩,⟨(R u78 Z718 78),Z1553,Z2479,Z3810⟩,⟨(R u27 Z954 27),Z1809,Z2753,Z4032⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),(R Z2059 u100 100),(R Z3100 u128 128)⟩,⟨(R u65 Z434 65),Z1435,(R u78 Z2359 78),Z3495⟩,⟨(R u79 Z776 79),(R Z1601 u91 91),Z2593,Z3904⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2825,Z4069⟩⟩,⟨⟨Z139,(R u120 Z1217 120),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u78 Z502 78),(R u85 Z1488 85),(R Z2406 u15 15),Z3550⟩,⟨Z823,Z1653,Z2639,Z3988⟩,⟨(R u21 Z1046 21),Z1905,(R u120 Z2892 120),Z4091⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1245 57),Z2219,(R Z3210 u128 128)⟩,⟨(R u12 Z576 12),(R u78 Z1529 78),(R u79 Z2427 79),Z3666⟩,⟨Z922,(R u42 (R u36 Z1723 36) 42),(R u120 Z2680 120),Z4011⟩,⟨(R u21 Z1078 21),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),(R u36 Z2022 36),(R u121 Z2977 121)⟩,⟨Z395,Z1338,(R u101 Z2322 101),Z3325⟩,⟨(R u78 Z723 78),(R u27 Z1560 27),(R Z2485 u128 128),Z3820⟩,⟨Z969,(R Z1814 u100 100),(R u120 Z2792 120),Z4037⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R u57 (R u42 Z2074 42) 57),(R Z3104 u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1444 u76 76) u91 91),(R u78 Z2371 78),Z3501⟩,⟨(R u12 Z796 12),Z1614,Z2604,(R Z3910 u50 50)⟩,⟨Z1017,(R u37 Z1880 37),(R u120 Z2838 120),Z4073⟩⟩,⟨⟨(R u12 Z152 12),(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u12 Z516 12),Z1500,(R u79 Z2412 79),Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u128 128),Z2644,Z3992⟩,⟨(R u21 Z1057 21),(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128),Z4097⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1271 121),Z2255,Z3231⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1536 78),Z2437,Z3694⟩,⟨Z926,(R (R Z1760 u100 100) u106 106),Z2688,Z4016⟩,⟨(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2933 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4141 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R Z3258 u128 128)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1541,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨Z934,(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z4024⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨Z404,(R u27 Z1358 27),(R u42 Z2335 42),Z3443⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),(R u121 Z2516 121),Z3854⟩,⟨Z989,(R u36 Z1828 36),Z2797,Z4044⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u21 Z1456 21),Z2385,Z3519⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3916⟩,⟨Z1029,(R u101 Z1892 101),Z2849,Z4083⟩⟩,⟨⟨(R u36 Z160 36),(R u120 Z1226 120),Z2198,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),Z1513,(R u79 Z2417 79),Z3611⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),Z2656,(R Z4001 u50 50)⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4146 u50 50),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨Z353,Z1315,(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨(R u78 Z707 78),(R u78 Z1545 78),Z2472,Z3757⟩,⟨(R u27 Z944 27),Z1785,(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2052,Z3052⟩,⟨(R u1 Z417 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u42 Z2346 42),Z3488⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),Z2590,Z3900⟩,⟨Z996,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2806,Z4049⟩⟩,⟨⟨(R u65 Z128 65),Z1213,(R u42 Z2135 42),(R u121 Z3138 121)⟩,⟨(R u42 (R u12 Z475 12) 42),(R u85 Z1482 85),Z2394,Z3525⟩,⟨(R u78 Z817 78),Z1638,(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨Z1040,(R u101 Z1898 101),Z2858,(R Z4087 u50 50)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1235,Z2211,(R Z3207 u128 128)⟩,⟨(R u12 Z566 12),(R Z1524 u14 14),(R u79 Z2424 79),Z3661⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1703 65) 101),Z2675,Z4006⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u57 Z2926 57),Z4127⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R u21 Z1131 21),Z2011,(R u121 Z2973 121)⟩,⟨Z383,Z1335,(R u101 Z2310 101),Z3319⟩,⟨(R u78 Z720 78),(R u27 Z1554 27),(R Z2482 u128 128),Z3813⟩,⟨(R u27 Z956 27),Z1810,(R (R Z2776 u50 50) u56 56),Z4033⟩⟩,⟨⟨Z88,(R u85 Z1170 85),Z2064,(R Z3101 u128 128)⟩,⟨(R u65 Z437 65),Z1438,(R u78 Z2365 78),Z3496⟩,⟨Z777,Z1606,Z2594,Z3905⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2829 u56 56),Z4070⟩⟩,⟨⟨Z141,(R u120 Z1218 120),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3155⟩,⟨(R (R Z509 u76 76) u106 106),(R u85 Z1490 85),(R Z2408 u15 15),Z3551⟩,⟨Z830,(R Z1654 u128 128),Z2641,Z3989⟩,⟨(R u21 Z1048 21),(R u37 Z1906 37),(R u120 Z2895 120),Z4092⟩⟩,⟨⟨(R u78 Z288 78),(R u57 (R u27 Z1248 27) 57),Z2220,Z3211⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1530,(R u79 Z2428 79),Z3668⟩,⟨Z923,(R u36 Z1725 36),Z2682,Z4012⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2930 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4157,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u36 Z2024 36),(R u121 Z2979 121)⟩,⟨Z397,Z1339,Z2325,Z3327⟩,⟨(R u79 Z751 79),Z1562,(R Z2486 u128 128),Z3821⟩,⟨Z972,(R u36 Z1819 36),(R u120 Z2793 120),Z4040⟩⟩,⟨⟨(R u1 Z102 1),Z1187,(R u57 Z2076 57),Z3105⟩,⟨(R u65 Z450 65),(R (R Z1445 u76 76) u91 91),(R u78 Z2375 78),Z3503⟩,⟨Z797,Z1620,Z2606,Z3911⟩,⟨Z1020,(R u37 Z1885 37),(R u120 Z2839 120),Z4074⟩⟩,⟨⟨(R u12 Z155 12),Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1501,Z2413,Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u128 128),Z2645,Z3997⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128),Z4098⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 Z1280 121),(R (R (R Z2271 u76 76) u100 100) u106 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1537,Z2439,Z3696⟩,⟨Z927,(R (R Z1762 u100 100) u106 106),(R u120 Z2691 120),Z4017⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2934 121),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
