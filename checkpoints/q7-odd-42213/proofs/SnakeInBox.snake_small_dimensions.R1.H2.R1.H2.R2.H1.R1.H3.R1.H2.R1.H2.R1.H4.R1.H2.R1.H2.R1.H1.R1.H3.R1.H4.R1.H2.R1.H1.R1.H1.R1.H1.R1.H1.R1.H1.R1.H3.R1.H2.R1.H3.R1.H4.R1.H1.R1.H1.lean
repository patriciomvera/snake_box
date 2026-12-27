import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2687506 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550856883) (lf 59930162520101) (lf 3342701)) (node (lf 936845489248256136) (lf 1432179320012849198) (lf 62129856897103) (lf 936845489248256136)) (node (lf 10403111055) (lf 6375989319) (lf 16712016089) (lf 10403111055)) (node (lf 3288703013) (lf 123159866687640) (lf 3277083) (lf 3288703013))) (node (node (lf 11074117765) (lf 30239992635415) (lf 56631493189671) (lf 1245208)) (node (lf 10268876947) (lf 6778560517) (lf 62129856716849) (lf 10268876947)) (node (lf 29139809902597) (lf 6510223439) (lf 68726725247036) (lf 29139809902597)) (node (lf 1433647) (lf 68725987057755) (lf 3244331) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 2039961) (lf 136904835916005) (lf 1753174)) (node (lf 10268893331) (lf 117661570228358) (lf 811091) (lf 10268893331)) (node (lf 25841275035655) (lf 132505178579089) (lf 141304224751841) (lf 25841275035655)) (node (lf 16040452263) (lf 6376087639) (lf 3350935) (lf 16040452263))) (node (node (lf 92918464454789) (lf 1423205656064114732) (lf 68726792429645) (lf 92918464454789)) (node (lf 17593863946248) (lf 7315529805) (lf 1859795) (lf 17593863946248)) (node (lf 26940786663433) (lf 51682885648454) (lf 3293443) (lf 26940786663433)) (node (lf 132503030849681) (lf 53332622934048) (lf 3227987) (lf 132503030849681)))) (node (node (node (lf 1204357) (lf 1482805) (lf 59380406698020) (lf 3260783)) (node (lf 1812111379) (lf 12819325111) (lf 7449927759) (lf 1812111379)) (node (lf 104463940632718) (lf 7449731087) (lf 8389615707) (lf 104463940632718)) (node (lf 7315234853) (lf 6376104027) (lf 3293473) (lf 7315234853))) (node (node (lf 1105927) (lf 30239925518358) (lf 56631426072614) (lf 131951596797976)) (node (lf 12147925125) (lf 5839118407) (lf 62129789599792) (lf 12147925125)) (node (lf 55528894275589) (lf 6510223437) (lf 9445872513899808129212) (lf 55528894275589)) (node (lf 4228243495) (lf 139103322218715) (lf 3178801) (lf 4228243495))) (node (node (lf 1677795335) (lf 4094124083) (lf 136904835915945) (lf 1966192)) (node (lf 118207768879239) (lf 43985163288584) (lf 2023669) (lf 118207768879239)) (node (lf 56627600613383) (lf 1728595) (lf 17249050849) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 15101321435) (lf 3342661) (lf 8781505959783715618958))) (node (node (lf 13758505101) (lf 16980091067) (lf 13429788191944442740780) (lf 13758505101)) (node (lf 972861642219094152) (lf 6241755149) (lf 16980582645) (lf 972861642219094152)) (node (lf 26391030841352) (lf 122610110881991) (lf 3178765) (lf 26391030841352)) (node (lf 11879653521) (lf 141302345490649) (lf 3211615) (lf 11879653521)))) (node (node (node (lf 2483101701) (lf 32988906012692) (lf 9003074085041039229092) (lf 3252619)) (node (lf 3025491222364862709779) (lf 2105535) (lf 132507192058063) (lf 3025491222364862709779)) (node (lf 122058542596238) (lf 16040730831) (lf 16980599003) (lf 122058542596238)) (node (lf 15906250925) (lf 6376087635) (lf 3227941) (lf 15906250925))) (node (node (lf 2617434119) (lf 1499305) (lf 131407143297191) (lf 117659019165736)) (node (lf 30238247673863) (lf 6912794631) (lf 9445818464107210014896) (lf 30238247673863)) (node (lf 125905424130181) (lf 7584096337) (lf 8255299647) (lf 125905424130181)) (node (lf 7449600047) (lf 15101305037) (lf 3309873) (lf 7449600047))) (node (node (lf 1677795333) (lf 12819341499) (lf 1117024664621449384) (lf 125359358771296)) (node (lf 14429905047) (lf 745549) (lf 2007219) (lf 14429905047)) (node (lf 10847144912193109417990) (lf 1522266157846519826) (lf 17248952545) (lf 10847144912193109417990)) (node (lf 26941055115281) (lf 14967070935) (lf 3293511) (lf 26941055115281))) (node (node (lf 13892722831) (lf 16980091053) (lf 139104396091565) (lf 13892722831)) (node (lf 1532059) (lf 14832738501) (lf 16980549813) (lf 1532059)) (node (lf 15637815465) (lf 8191327264458147414166) (lf 3227925) (lf 15637815465)) (node (lf 1466419) (lf 1153045214564942032) (lf 3162467) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 9002857884217955877012) (lf 9003074085041038983332) (lf 1179664)) (node (lf 29138736029715) (lf 140750240579760) (lf 131407076245678) (lf 29138736029715)) (node (lf 158336117121040) (lf 14966972559) (lf 68727732019293) (lf 158336117121040)) (node (lf 12684992653) (lf 14967070875) (lf 3227943) (lf 12684992653))) (node (node (lf 13355835527) (lf 1482905) (lf 9076843046387410583718) (lf 123157516910646)) (node (lf 47832446984199) (lf 127008023109831) (lf 9445818463007429755056) (lf 47832446984199)) (node (lf 810742502202318980) (lf 123709085573265) (lf 8188182590) (lf 810742502202318980)) (node (lf 11879702671) (lf 53332690034775) (lf 3211583) (lf 11879702671))) (node (node (lf 2751602697) (lf 1548349) (lf 62129722662957) (lf 2751602697)) (node (lf 18143619768329) (lf 14631420108) (lf 2023603) (lf 18143619768329)) (node (lf 819750800968704134) (lf 1761367) (lf 3195139) (lf 819750800968704134)) (node (lf 11216124826914795126800) (lf 53332690051105) (lf 3260747) (lf 11216124826914795126800))) (node (node (lf 2951623176328392572936) (lf 16980091053) (lf 1135039063399170220) (lf 2951623176328392572936)) (node (lf 120956615032972) (lf 1695823) (lf 16577781975) (lf 120956615032972)) (node (lf 163831125229612) (lf 9076798001593970114710) (lf 3227927) (lf 163831125229612)) (node (lf 3959873587) (lf 6913040483) (lf 3342691) (lf 3959873587))))) (node (node (node (node (lf 155653) (lf 12282388627) (lf 55531981545509) (lf 3162479)) (node (lf 936845489248239752) (lf 1564859) (lf 62129856897071) (lf 936845489248239752)) (node (lf 12819062927) (lf 7449731143) (lf 9445854497302812360920) (lf 12819062927)) (node (lf 4094042157) (lf 136354006220952) (lf 3178785) (lf 4094042157))) (node (node (lf 13221601413) (lf 34638307581975) (lf 61029808136231) (lf 117657945423896)) (node (lf 12147925139) (lf 1459221259950268420) (lf 62129722499121) (lf 12147925139)) (node (lf 55528894308389) (lf 7583965263) (lf 9445872513900345131228) (lf 55528894308389)) (node (lf 3288719399) (lf 68725987057741) (lf 3260715) (lf 3288719399))) (node (node (lf 1122313) (lf 1116992775226982552) (lf 128108608659625) (lf 1835104)) (node (lf 118207768879251) (lf 126457663250566) (lf 811059) (lf 118207768879251)) (node (lf 56628003282983) (lf 132506252353681) (lf 17249050873) (lf 56628003282983)) (node (lf 12819226767) (lf 6376054863) (lf 3178821) (lf 12819226767))) (node (node (lf 1207006484530044932) (lf 1423205656064065580) (lf 68726792429613) (lf 1207006484530044932)) (node (lf 17593863929864) (lf 6241755205) (lf 1859763) (lf 17593863929864)) (node (lf 26940786647049) (lf 51682885648406) (lf 3318163) (lf 26940786647049)) (node (lf 11879686313) (lf 53332622835744) (lf 3277139) (lf 11879686313)))) (node (node (node (lf 9798992004) (lf 29140480991253) (lf 55531914428452) (lf 3285391)) (node (lf 5570207763) (lf 12819292335) (lf 7449927727) (lf 5570207763)) (node (lf 122056126677134) (lf 4058707078566841466894) (lf 8389615675) (lf 122056126677134)) (node (lf 7315365933) (lf 6241869907) (lf 3326241) (lf 7315365933))) (node (node (lf 2617319431) (lf 34088551759894) (lf 60480052314150) (lf 98967321215016)) (node (lf 1237015) (lf 6912860231) (lf 62129655382064) (lf 1237015)) (node (lf 10773348923201055662084) (lf 7583965261) (lf 9335178535360133824700) (lf 10773348923201055662084)) (node (lf 3154436111) (lf 15101305051) (lf 3211569) (lf 3154436111))) (node (node (lf 2751537159) (lf 8254890043) (lf 136905372803301) (lf 2031736)) (node (lf 12282159251) (lf 4698177544) (lf 2056437) (lf 12282159251)) (node (lf 56628540203047) (lf 6107619411) (lf 141303956250849) (lf 56628540203047)) (node (lf 1450033) (lf 123710025162959) (lf 3162439) (lf 1450033))) (node (node (lf 1216014783430647814) (lf 1548469) (lf 139104396091621) (lf 1216014783430647814)) (node (lf 155037179535378) (lf 14027432133) (lf 16712114405) (lf 155037179535378)) (node (lf 26391030824968) (lf 119311441649815) (lf 3260685) (lf 26391030824968)) (node (lf 16174686377) (lf 141302345441489) (lf 3244383) (lf 16174686377)))) (node (node (node (lf 4630585349) (lf 29140413874196) (lf 8707908163813707907236) (lf 3187075)) (node (lf 10403111059) (lf 1548465) (lf 132507192058031) (lf 10403111059)) (node (lf 999903581216882830) (lf 14027448463) (lf 16980598971) (lf 999903581216882830)) (node (lf 12684992677) (lf 8255168603) (lf 3309861) (lf 12684992677))) (node (node (lf 4764917767) (lf 1499289) (lf 9076870068535266394310) (lf 1474612)) (node (lf 47830433718279) (lf 56630687948871) (lf 8892402629997261095088) (lf 47830433718279)) (node (lf 99517413499013) (lf 6510223377) (lf 8255168575) (lf 99517413499013)) (node (lf 4058562945784431820814) (lf 16980386013) (lf 3326257) (lf 4058562945784431820814))) (node (node (lf 2751537157) (lf 12550824091) (lf 1941613) (lf 126458870415456)) (node (lf 1253401) (lf 745551) (lf 2056439) (lf 1253401)) (node (lf 127005338443943) (lf 14698602707) (lf 1157563659344281824) (lf 127005338443943)) (node (lf 62125695672361) (lf 14967038159) (lf 3162443) (lf 62125695672361))) (node (node (lf 13892706439) (lf 2072765) (lf 139104127590605) (lf 13892706439)) (node (lf 1794203) (lf 15906480325) (lf 16443547829) (lf 1794203)) (node (lf 15637749897) (lf 9076798002144061571222) (lf 3277077) (lf 15637749897)) (node (lf 3691421747) (lf 1153045214564909264) (lf 3195235) (lf 3691421747)))) (node (node (node (lf 9463472261) (lf 1499191) (lf 1892455) (lf 123154966773776)) (node (lf 29138736029701) (lf 1613893) (lf 1974385) (lf 29138736029701)) (node (lf 1351717) (lf 16040714383) (lf 68727664902236) (lf 1351717)) (node (lf 15906349229) (lf 16846119067) (lf 3309863) (lf 15906349229))) (node (node (lf 11208417415) (lf 2039989) (lf 9076870068535266164902) (lf 126456051843126)) (node (lf 10256632912558071889926) (lf 118211393151111) (lf 1007715) (lf 10256632912558071889926)) (node (lf 1026915284316102788) (lf 132505178595473) (lf 8188051518) (lf 1026915284316102788)) (node (lf 16040468655) (lf 6510338139) (lf 3277119) (lf 16040468655))) (node (node (lf 2751668233) (lf 68723570860085) (lf 68727060930637) (lf 2751668233)) (node (lf 18143619751945) (lf 1679437) (lf 2056419) (lf 18143619751945)) (node (lf 1384489) (lf 52232641470535) (lf 3227907) (lf 1384489)) (node (lf 11879702697) (lf 53332689952801) (lf 3293515) (lf 11879702697))) (node (node (lf 792713258540826760) (lf 1564735) (lf 1135037413527748780) (lf 792713258540826760)) (node (lf 120958896783508) (lf 5436465223) (lf 16577781943) (lf 120958896783508)) (node (lf 1433773) (lf 136904298930391) (lf 3277079) (lf 1433773)) (node (lf 3691405331) (lf 194620404039779) (lf 3178861) (lf 3691405331))))) (node (node (node (node (lf 141838207991812) (lf 12550824083) (lf 59930162274341) (lf 3211631)) (node (lf 1204243) (lf 1564855) (lf 7584211023) (lf 1204243)) (node (lf 14966841499) (lf 5302181903) (lf 2056315) (lf 14966841499)) (node (lf 7315267629) (lf 136354476007576) (lf 3211553) (lf 7315267629))) (node (node (lf 13221666949) (lf 34088551858214) (lf 60480052543558) (lf 123155503644696)) (node (lf 10268876933) (lf 13691822212) (lf 62129789829200) (lf 10268876933)) (node (lf 55528088969221) (lf 62128917192783) (lf 9445872513900345131196) (lf 55528088969221)) (node (lf 4228259887) (lf 1567305453124927564) (lf 3309867) (lf 4228259887))) (node (node (lf 1140924423) (lf 1531963) (lf 136905372803303) (lf 1867876)) (node (lf 10268893319) (lf 5436399625) (lf 679987) (lf 10268893319)) (node (lf 30239321546759) (lf 1080987069898670284) (lf 141304224686305) (lf 30239321546759)) (node (lf 16040583343) (lf 12913153249393756520526) (lf 3227973) (lf 16040583343))) (node (node (lf 9731940485) (lf 1548475) (lf 13429734148748914294828) (lf 9731940485)) (node (lf 14563877015) (lf 7315497029) (lf 1728691) (lf 14563877015)) (node (lf 26391030841380) (lf 47834259308566) (lf 3326211) (lf 26391030841380)) (node (lf 11879686289) (lf 53332488618016) (lf 3178845) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 33538661720085) (lf 59380406452260) (lf 3309935)) (node (lf 1812127763) (lf 1564861) (lf 7449731119) (lf 1812127763)) (node (lf 122058542629014) (lf 14027448519) (lf 1007707) (lf 122058542629014)) (node (lf 11879686309) (lf 8255152219) (lf 3178789) (lf 11879686309))) (node (node (lf 4764803079) (lf 9076653868811560468630) (lf 128108608413863) (lf 100066832859176)) (node (lf 30238247673875) (lf 6912925767) (lf 132507192107185) (lf 30238247673875)) (node (lf 10773348927599370608644) (lf 5436448785) (lf 9445872510601273245884) (lf 10773348927599370608644)) (node (lf 7449468967) (lf 16980353243) (lf 3244337) (lf 7449468967))) (node (node (lf 1140924421) (lf 4228341811) (lf 1117020816129425576) (lf 2064508)) (node (lf 14429642899) (lf 5369282568) (lf 2007267) (lf 14429642899)) (node (lf 56628540137479) (lf 5839151123) (lf 17249018097) (lf 56628540137479)) (node (lf 26941189333009) (lf 15101321431) (lf 3211591) (lf 26941189333009))) (node (node (lf 9731956871) (lf 16980091061) (lf 132507057823917) (lf 9731956871)) (node (lf 155037179789339) (lf 14832771277) (lf 16712114357) (lf 155037179789339)) (node (lf 11879653543) (lf 118211661586583) (lf 3211535) (lf 11879653543)) (node (lf 132503030800529) (lf 1013431976714764496) (lf 3293535) (lf 132503030800529)))) (node (node (node (lf 2483200005) (lf 32988905898004) (lf 9003056068993060733092) (lf 3219847)) (node (lf 7748434236364146507923) (lf 2105533) (lf 131407143362735) (lf 7748434236364146507923)) (node (lf 53328528744465) (lf 16040714439) (lf 138555311210682) (lf 53328528744465)) (node (lf 11611185293) (lf 6376087579) (lf 3162407) (lf 11611185293))) (node (node (lf 4765048839) (lf 2039991) (lf 9076870068535266394278) (lf 1490998)) (node (lf 47832447000599) (lf 56630687883271) (lf 9445818464107209818288) (lf 47832447000599)) (node (lf 125906229502117) (lf 7583965201) (lf 7449862207) (lf 125906229502117)) (node (lf 11879702695) (lf 16980353229) (lf 3178813) (lf 11879702695))) (node (node (lf 22541666230281) (lf 16845856923) (lf 68727060930661) (lf 131956428636256)) (node (lf 18143619768341) (lf 181425459019852) (lf 2023651) (lf 18143619768341)) (node (lf 127004935774343) (lf 14430134419) (lf 3162371) (lf 127004935774343)) (node (lf 62125695639569) (lf 1843297) (lf 3195211) (lf 62125695639569))) (node (node (lf 13892968591) (lf 139100905971885) (lf 139104127590573) (lf 13892968591)) (node (lf 14698111123) (lf 13758931085) (lf 16712130791) (lf 14698111123)) (node (lf 8560081976655523119240) (lf 9076770979996205891734) (lf 3162391) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 1153045214430691536) (lf 3228003) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 34638307680295) (lf 61029808365639) (lf 92369177608216)) (node (lf 1243006692703223812) (lf 6778626117) (lf 62129856946257) (lf 1243006692703223812)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 68727664902204) (lf 29140078370853)) (node (lf 15906218125) (lf 9224371956933029675162) (lf 3162411) (lf 15906218125))) (node (node (lf 13355901063) (lf 1384601) (lf 9076870067985174806694) (lf 131953610063926)) (node (lf 10256777027746147745798) (lf 127007486173319) (lf 1007699) (lf 10256777027746147745798)) (node (lf 1368103) (lf 132506252353741) (lf 7382745150) (lf 1368103)) (node (lf 12819226791) (lf 6510338135) (lf 3309887) (lf 12819226791))) (node (node (lf 84122371432583) (lf 68723570810925) (lf 68727060930605) (lf 84122371432583)) (node (lf 17593863946260) (lf 5436448837) (lf 2056403) (lf 17593863946260)) (node (lf 26940786663461) (lf 52232641470487) (lf 3252619) (lf 26940786663461)) (node (lf 11879702673) (lf 53332555735073) (lf 3342667) (lf 11879702673))) (node (node (lf 936828446616682632) (lf 4228341815) (lf 1957999) (lf 936828446616682632)) (node (lf 120958896783500) (lf 6376005711) (lf 16577650871) (lf 120958896783500)) (node (lf 1532079) (lf 123709622509721) (lf 3293463) (lf 1532079)) (node (lf 12550840499) (lf 15504023779) (lf 3195245) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 837769598330101906) (lf 59380406698052) (lf 3244399)) (node (lf 1543675923) (lf 1564847) (lf 7584210991) (lf 1543675923)) (node (lf 14966841487) (lf 7449862223) (lf 1024123) (lf 14966841487)) (node (lf 4094009381) (lf 1794139) (lf 3244321) (lf 4094009381))) (node (node (lf 13221798021) (lf 34088551858198) (lf 60480052543526) (lf 126454038577176)) (node (lf 12147957909) (lf 1630279) (lf 62129789829168) (lf 12147957909)) (node (lf 55528894341157) (lf 53331750412305) (lf 9445872513900345000124) (lf 55528894341157)) (node (lf 7449485359) (lf 1567320846287716428) (lf 3326251) (lf 7449485359))) (node (node (lf 22541666164743) (lf 4228358203) (lf 132506789404841) (lf 1884262)) (node (lf 14429659287) (lf 5369282628) (lf 67076786634802) (lf 14429659287)) (node (lf 56628540153895) (lf 1080978823360118928) (lf 17249050865) (lf 56628540153895)) (node (lf 16040452239) (lf 123710025195735) (lf 3293509) (lf 16040452239))) (node (node (lf 11611021453) (lf 139100906021045) (lf 13429788193594314162220) (lf 11611021453)) (node (lf 119307280490633) (lf 7315628109) (lf 9224480056518695862450) (lf 119307280490633)) (node (lf 22542538801160) (lf 51682885550102) (lf 3350935) (lf 22542538801160)) (node (lf 16174686381) (lf 123710025179345) (lf 3293533) (lf 16174686381)))) (node (node (node (lf 1409359877) (lf 32988906012708) (lf 9003074085041039229124) (lf 3342703)) (node (lf 5570224147) (lf 1564849) (lf 13503521126143398363182) (lf 5570224147)) (node (lf 122058542629006) (lf 14966989007) (lf 1007675) (lf 122058542629006)) (node (lf 12685025453) (lf 6241869851) (lf 3195173) (lf 12685025453))) (node (node (lf 1543626759) (lf 1499317) (lf 127008828350631) (lf 1376296)) (node (lf 47830433718291) (lf 5839052807) (lf 9445818464107210014928) (lf 47830433718291)) (node (lf 125905692598437) (lf 62128917192781) (lf 8255299679) (lf 125905692598437)) (node (lf 4228243471) (lf 139103322218701) (lf 3260721) (lf 4228243471))) (node (node (lf 22541666164741) (lf 4501284810151336230938) (lf 1117024664621465768) (lf 131955757547606)) (node (lf 14429642887) (lf 5369266184) (lf 2007251) (lf 14429642887)) (node (lf 10847144907794660253702) (lf 6107586579) (lf 17249018081) (lf 10847144907794660253702)) (node (lf 62125695688745) (lf 15101321423) (lf 3227975) (lf 62125695688745))) (node (node (lf 11745239183) (lf 1548461) (lf 139104396091597) (lf 11745239183)) (node (lf 1269907) (lf 15906513101) (lf 16980549861) (lf 1269907)) (node (lf 11342749833) (lf 9076798002144061571270) (lf 3178773) (lf 11342749833)) (node (lf 16174686353) (lf 1153045214564942040) (lf 3318163) (lf 16174686353)))) (node (node (node (lf 4630683653) (lf 12685058213) (lf 9003074083391570215076) (lf 100065222246416)) (node (lf 1220629) (lf 2105521) (lf 131957436039342) (lf 1220629)) (node (lf 158331889188880) (lf 13893165199) (lf 2072701) (lf 158331889188880)) (node (lf 15906218149) (lf 4501428942933745877018) (lf 3211559) (lf 15906218149))) (node (node (lf 13355786375) (lf 1482921) (lf 8781695141208057757862) (lf 117659958689846)) (node (lf 47832446984211) (lf 12027736550504854511622) (lf 9445818464106941382832) (lf 47832446984211)) (node (lf 125906229436549) (lf 132506252353743) (lf 8188182622) (lf 125906229436549)) (node (lf 12819243183) (lf 1826911) (lf 3309885) (lf 12819243183))) (node (node (lf 1677860873) (lf 9224227824150620029082) (lf 62129722662989) (lf 1677860873)) (node (lf 13745439023113) (lf 1695949) (lf 2023635) (lf 13745439023113)) (node (lf 127005338427527) (lf 14698569875) (lf 3187075) (lf 127005338427527)) (node (lf 11215841098488869093392) (lf 53332690051153) (lf 3244363) (lf 11215841098488869093392))) (node (node (lf 44533509529617) (lf 16980091061) (lf 1080994217999302828) (lf 44533509529617)) (node (lf 10403094669) (lf 15906480269) (lf 16712130775) (lf 10403094669)) (node (lf 483373) (lf 9076798002144061472918) (lf 3211543) (lf 483373)) (node (lf 3557187603) (lf 1859683) (lf 3309923) (lf 3557187603)))) (node (node (node (lf 13221568645) (lf 34638307680279) (lf 61029808365607) (lf 100065759117336)) (node (lf 1243022085866012676) (lf 5167947781) (lf 62129856946225) (lf 1243022085866012676)) (node (lf 55528357437477) (lf 1712209) (lf 68727664771132) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3195179) (lf 8707709976289488437388))) (node (node (lf 13356032135) (lf 2039977) (lf 132506789404901) (lf 138550679928886)) (node (lf 10256777044238822162438) (lf 127008023044231) (lf 1007667) (lf 10256777044238822162438)) (node (lf 30239724216359) (lf 123709085556881) (lf 141304224751857) (lf 30239724216359)) (node (lf 11745419407) (lf 6510338127) (lf 3326271) (lf 11745419407))) (node (node (lf 92918464454791) (lf 1423171021246464044) (lf 62129722466349) (lf 92918464454791)) (node (lf 13745371906056) (lf 6241787981) (lf 2056371) (lf 13745371906056)) (node (lf 22542605918217) (lf 47834326425623) (lf 3260675) (lf 22542605918217)) (node (lf 16174686383) (lf 53332622934096) (lf 3162451) (lf 16174686383))) (node (node (lf 936845489248256140) (lf 4228309039) (lf 7584211047) (lf 936845489248256140)) (node (lf 120958896734348) (lf 7449747535) (lf 2039929) (lf 120958896734348)) (node (lf 12483674284) (lf 136903762043033) (lf 3195163) (lf 12483674284)) (node (lf 12148170899) (lf 1876069) (lf 3309933) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ea32bc2ad06c1 0x12f429d46598a0e 0x14b426585288cb7 0x14b615683668a53) (w 0x104e20984cd0831 0x5e413f813f0449 0x15742c685a10256 0x142aa855b0aae)) (q (w 0x136427184348833 0x197e23f85388cbb 0x14ec330c4bf044d 0x199626283628cc7) (w 0x2a333c1f3044d 0xdda334c0c1018a 0x19121b8c37109ae 0xdde324864d08d6))) (q (q (w 0x19ae141828702fd 0x1752336c3f90849 0x8f4316466f8c2a 0x8c430e46718466) (w 0x14da30ec6710c3e 0x3c10946718a0e 0x19d625e85368ce7 0x141c29c467786c2)) (q (w 0x15fe30a857e8cf3 0x2f205dc5770175 0x78c0bf40bd8aee 0x15de0f9821283c7) (w 0x89233dc011001e 0x14a20d5c1af0356 0x158c2be41af88d6 0x15f6274864a8ac7)))) (q (q (q (w 0x176a33ec47f0951 0x5e416a85a50bde 0xc1418486768cff 0x13c41368526860b) (w 0x5e42b385a68613 0x19de261840a8b4f 0x15e2340c51302fd 0x29c31945798c22)) (q (w 0xed42378528814f 0x1a0e229852888df 0x14ea342c3cd06e1 0x12fc29d46878a1a) (w 0x1a2e288839c8d13 0xe722d2c5a502f1 0x81a07ac35701ea 0x8fc11d815902fa))) (q (q (w 0x1a36283851c86af 0x1812347c3bd06c1 0x1a4624782d50cde 0x1684349c6110ab5) (w 0x65c23c4695800a 0x5fa0cbc40f082a 0x175a34bc26704ea 0x1a4e16a80050d26)) (q (w 0x102234cc1f3041d 0xeb41ce469b8976 0x130c112469d81e6 0x1a860f982248d3f) (w 0x9a6134827902fd 0x14522b2c5670ac9 0xdb41ab84e70736 0xfc08781110126))))) (q (q (q (q (w 0xd5e09181648127 0xf7a1b6c5070a35 0x1444273439b8662 0x159e091840c8a2b) (w 0x12ba351c33107c9 0x12bc23d84b70322 0x6d40b68158895f 0x8d411f81588d4b)) (q (w 0x1aa619882cc8d4f 0x18c432786ab80b6 0x1a9c0da8153096e 0xfc15382c1061a) (w 0xb32327c42d0862 0xa9c35546a780b6 0x1abe05a83668d5b 0xef435786ad0c59))) (q (q (w 0xef4357462d854e 0xc3425b863d0d5f 0x5640da862d0582 0x193c01f82a7046a) (w 0x18b611f842d0862 0x5f40df81bd0125 0xda411f823502b2 0xfc27a85030c5a)) (q (w 0x24e28b842f085a 0x7cc14c8259041d 0x56431a81bd036a 0x8fc3178123046a) (w 0x13b427586330c8a 0x24e310803f0126 0x6fe2ae855b0009 0xa62217c4eb081d)))) (q (q (q (w 0x11ea0dac1bd036a 0x6f625884b705de 0x43223dc05b0595 0xf541c044ed81e2) (w 0x157602a80e08ab7 0x146a316c5a70c1d 0x54c0bf464f85ca 0x1ace07880fc8d63)) (q (w 0x5e234ac69502f1 0x175c16a45a18b42 0xc2426f82188baf 0x1ade033819e8d6b) (w 0x6d235cc06501fd 0x11d420846bb84e6 0x155c2aa80048d7b 0x155e02d81668aab))) (q (q (w 0xd9235fc05b01c5 0x2c407046c1816a 0x1b162dc82808d87 0x8a2100c20104ad) (w 0x48c0b346c783e6 0x192425883770d93 0x18bc319805b0d56 0x8fc11d82350d4a)) (q (w 0x10b401f813d054e 0x150c28b86210862 0x10c602d80e0885b 0x18d2365c4550a35) (w 0x26c07146cd846a 0x1ab42a686488d9f 0x10b432680930c42 0x10b611f862e8127)))))) (q (q (q (q (q (w 0x19c03f40938126 0x1b4602d86c88d5b 0x252318c3bd0c61 0x90404946d381de) (w 0x95412984e68127 0x117412e851c84a7 0xb5433785e884ab 0x994137817e8bd3)) (q (w 0xbce179841084cb 0x1022337c4530821 0x5a236ac2130986 0xae41c046d780b6) (w 0xd9426084248db3 0x1b7619a82cc8db7 0x3fa36fc47f0a6d 0xf2c1b746e180ce))) (q (q (w 0x101c25d851a8dc7 0xc5618a84968dcb 0x19fa373c19501fd 0x10a2374c4890916) (w 0x11fc21246eb8982 0x1bbe23f84a68ddb 0xfca378c4bb0849 0xf2c1f946f3879a)) (q (w 0xeac1f746f5866e 0x115428e46f7878e 0x1bee153843c8df3 0xb3a37ec4550819) (w 0x1c0602c86ff866a 0xd92381c5070a3d 0xecc29347058dd6 0x1c2607882568e0f)))) (q (q (q (w 0x1492385c0f101f5 0x11fc323470d88d6 0xedc088470f8c92 0x1c4e23f86708e23) (w 0xfd238ac43d089d 0x1594002471785de 0x1c6602c82ce8acb 0x19f238dc06f0221)) (q (w 0xfe4213467d866a 0x114c28285248e3b 0x18640ea86488e3f 0x1c8e1fe84328e43) (w 0x105a392c47d0879 0x65409d472789b6 0x13bc35e413b8042 0xc161e18304832b))) (q (q (w 0x122b0c5610009 0x157c00245598ab2 0x157e2ce8178800b 0x5e22cec59f02f1) (w 0x174c16a41798b46 0x168e2ea82d48b3f 0xb522e9c5d905a9 0x177416a45d58bb6)) (q (w 0x17662f0835085ab 0xd422edc5e306a1 0x17d41fd43518bbe 0x177e2fc83fa8bbb) (w 0xfea2f0c5f307f5 0x17c41fd45e38bee 0x15d6309857487f7 0x172a2cac6130b29))))) (q (q (q (q (w 0x184c30145cb8c26 0x157e309855e8be3 0xd422cfc6130b3d 0x184c1fd43518c26) (w 0x163e30a858e87f7 0x15622f9c6150bf9 0x18542ce45598c2a 0x168e30a85a28b3b)) (q (w 0x15c22f0c6150bc1 0x18442c845718c22 0x166630885988b23 0x173a2e2c6110b89) (w 0x18442ec45cf8c22 0x177630885dc8bb3 0x15aa2fac60b0c11 0x182c2d7456b8c16))) (q (q (w 0x1630580048b5f 0x174a0bcc60b02f1 0x17bc2c445d38c16 0x171e2f785c68b13) (w 0x179a2e8c5ef0ba1 0x17bc2f645e78bde 0x15862f785608bdb 0x16fa2eac5ef0ba9)) (q (w 0x17042c545bf8b82 0x16ce2e085b28b17 0x1a522e0c1230da9 0x4842f7c1f703ea) (w 0x8422fbc2150422 0xb9433f45f983e6 0x17f6204840b030a 0xd34301c2af037d)))) (q (q (q (w 0x12aa304c36306ce 0x1540b5460b866a 0x48c107461183aa 0x185637c84bf0c27) (w 0xb3a35ec47d0a71 0x64434046d58662 0x1a52340c5290a4e 0x5fa394c1430292)) (q (w 0x6fa395c1e503ba 0x51c213472d815a 0x1cbe32383f908fe 0x14e423e84510cb9) (w 0x86432385a10a1e 0x51c111813f037e 0x46c08f8125027a 0x5ac0b480b1010e))) (q (q (w 0x56c04b805b01c2 0x169232ec49b0c8a 0x88c13e8165023e 0xeec343473184fe) (w 0xc9419782d48d0f 0xefc22b82d4864b 0x1a1c19283e30956 0x2b42b285610e62)) (q (w 0x38c06e804f008e 0xe5a32ec6450cba 0xf741ed83250a1a 0x100429884c68e63) (w 0x22c39884ab0952 0x169c2d285610112 0x8640f8822704fa 0x47c0928145027e))))))) (q (q (q (q (q (q (w 0x3540b581690236 0x37a298c09701b6 0x242398c1690446 0x15841c5838f03f6) (w 0x11c06c83df05aa 0x14d42d385a5009e 0x3aa1c7c27d0e62 0x7e41278227011a)) (q (w 0x16942c082630a1e 0x167c2ea85d30b6a 0x1214243838f0d0e 0x12ac254845908ae) (w 0x82432e85310662 0x18d432284f10a2e 0x143429b408d845e 0xf6c250832501d7))) (q (q (w 0x11dc26f852a84c7 0x4ec03380690432 0x129209dc4f101fe 0x14d42ea838f88ae) (w 0x98c1ef83bf0776 0x98e13e85a70b4a 0x57429d83bf0bf9 0x8ac25f84c303f2)) (q (w 0xe7c1318687044e 0x56c04b80d50276 0x11660e981cf0936 0x14ac298c4dd06e9) (w 0xb6401b82ef070a 0x3dc1e9807f00f6 0x33c08481110732 0x2a4051800b00da)))) (q (q (q (w 0x14f201bc4f10276 0x8aa07bc3db0942 0xb6209dc0df02c2 0x2ac088858180e2) (w 0x3dc1ef83b70276 0xe7c1d683b504c6 0xf540698459006e 0x74c0e7864502b6)) (q (w 0x3aa07bc49b0e42 0x3ae25083250776 0xeec29a838f05a9 0x169c07583e3077e) (w 0x143c2d340eb84fa 0x1a1c25083250a72 0xf941cf80368277 0x1c8407b80eb0276))) (q (q (w 0x34c04681cf03a6 0x126c322815b07aa 0x1c7201bc22f0c6a 0x13e439740eb828e) (w 0xa4414b8635006e 0xde3208645045e 0x3de28981fd0e11 0x149a0fec0ad0d25)) (q (w 0xf7c29d839f0a0a 0xfdc228843484c7 0x56c09e815d0812 0x4940fc86948523) (w 0xa4222cc167044a 0xa4624d847d093e 0x1286252871f0a71 0x51c32384f90521))))) (q (q (q (q (w 0x58c20442918c8a 0x2c405684c308b2 0x127c148822b044a 0xa460e981cf0c8a) (w 0x9ec148813b0941 0x74c0e781cb0532 0x13c41178635011a 0xde13b8641006e)) (q (w 0x1a72046c5e3098d 0x4ee28883d106a6 0x7fc1aa80cd0129 0x185a04ac0a301de) (w 0x142bd41ff8e56 0x17fc2344459817e 0x7ec11344698baa 0x7fa2bdc0ad0943))) (q (q (w 0x45414c822f01ee 0x7fe262822681ef 0x44230bc5130a4d 0x142b9465d80da) (w 0x167c2f283a68d3b 0x10a238ec389074f 0x16c0b5471f828e 0xedc05586628e5f)) (q (w 0x1bb21bac36f06ea 0x1014255466387f2 0xcc4167816b0ddb 0x12fc112473180b6) (w 0x1cd60a282288e67 0x8a4396c0b10e59 0x7ec04f80de8e6f 0x59c0928737043e)))) (q (q (q (w 0x11fc252421f8ae2 0x193414886788ae3 0xa64117827b0c6a 0xf5424d85530396) (w 0x1be628386f88523 0xa4239cc64d0c8a 0x16d412f429184d6 0xdc148425f8abe)) (q (w 0xdc3988644806f 0xa4613d8298806f 0xdc2398c1f9098d 0x142c28f473b87a6) (w 0xde01b86408e7b 0x14e239fc45506d9 0x14f23a0c1a5034e 0x1af23a1c1a5034e))) (q (q (w 0xc40b347458a0a 0x16aa3a3c04701c2 0x17ce0ec84670be6 0x119a3a4c18505c2) (w 0xa62233c59f0bf6 0x1d36238874b8cd6 0xdd400582bb05b1 0x134c26e83b50266)) (q (w 0x19c2928529033e 0xe1413d866b08e2 0x151c14c86190c6a 0x192404a822f0276) (w 0x34c099c26d09e2 0xaee08a81cb07aa 0x1d021bac18508cd 0x119e0d281a30e66)))))) (q (q (q (q (q (w 0x59c1fc8035056d 0x7640bb81810bfa 0x168c2d585cd08ce 0xa7426ec3010776) (w 0x1cce1ed82cf059a 0xfe43a7c48f0a6d 0x5dc0c085fd0976 0x168c2d5860503b2)) (q (w 0x1d462af85a88bfb 0x5c206475383b2 0xe5c30280890ab2 0x88c260848f01be) (w 0x59c2048147028a 0x14dc13e87530302 0x1d242fe850d0d0e 0x1ccc1ef83290642))) (q (q (w 0x16c117863f08ce 0x22601b81150576 0x11c429287450969 0x151c14c827b0cd6) (w 0x9f411242bb8c7a 0x584114439783f2 0x5c071473381c2 0x9b427882ba8e8b)) (q (w 0x1594150847a8577 0x21c05882d509ba 0xbf402d80e301c2 0xaec26ec3290776) (w 0xccc117831f0396 0x22401b83e107ca 0x18fc19984dc8577 0x123c29c44dd845e)))) (q (q (q (w 0xf8415d84dc8eab 0x22601b808907ca 0x76415dc5b305a9 0x146c3a0818308c2) (w 0x141c38183bb077e 0x6940d1822a89bb 0x1d660d282248eaf 0x13723adc11509b9)) (q (w 0x13761f280370666 0x1d7623181830a41 0x1b9623082dd0dc9 0x27a3afc5c70b61) (w 0x1d6c26e469d8d3a 0x1d4a26ec089006e 0x1c0c32c8743048e 0x1d7426e83e1022a))) (q (q (w 0x10a2044c0370112 0xfe420444dd8066 0x1d1602787448eb7 0x89a26ec03109b9) (w 0x1d24204475d8986 0x1ccc3ab81630986 0xfe4203475781c2 0x18fc2a3863c8ec3)) (q (w 0xb8c173840c8ec7 0x1d9e14085388ecb 0x22e1c5808b06a1 0x1d8a2f9c1850be5) (w 0x15623b1c037045e 0x16ac3b4c0b1015a 0x58c09281d901c2 0x7f4399476b8302))))) (q (q (q (q (w 0x102420684c30e8a 0x7f63a3876506ea 0x1ac03c82e900c5 0x15642aa856d0ad2) (w 0x1dac07080b1015a 0x7f40c08163024a 0xf641eb8389077e 0x58c10f822a80d7)) (q (w 0x6040ec85ad02ba 0x4940ec85ab0ed2 0xadc166415d8302 0x7f6247860d0ba2) (w 0x5140fe83030599 0x59a0b0c22902c2 0x14dc0b080d90446 0x102426184bb0a76))) (q (q (w 0x5743b285f30eb6 0x576233811507ba 0x14dc30382ff091d 0x2b425d8745037e) (w 0x1d6c204840d0e8e 0x119c3a4876b0eae 0x5741f1833302c3 0x8243b1846700d6)) (q (w 0x3da10fc089006e 0x13c4136826304f6 0x8240ae822f0c7e 0xf641ee821f006e) (w 0x1d3429440f78112 0x8bc31f863d04da 0x1aa0aec39f0396 0x14ea035c15d08ce)))) (q (q (q (w 0x9b429385050522 0x584117863f09e2 0x5761f1839f0396 0x1ad20b0c4df0a4d) (w 0x572131c4f104da 0xdc03583e30666 0x1ae07b821f0112 0x137207bc50f0a75)) (q (w 0x23c06f415d87f2 0x100426383510116 0x1d4c12682470a3a 0xf640ec86590b52) (w 0x141c3a083a1022a 0xc9c3a7421f8302 0x18c0ec807907ae 0x15cc2f8856b0b5e))) (q (q (w 0x27c017815d0ade 0x38407180870d3a 0x6040b18125043e 0xbe28387410746) (w 0x14dc2fe83030d4d 0xe8c08a83dd07b2 0x18e28387410742 0x5442cd8563017d)) (q (w 0x1a743a2840b07f2 0x59c07080e3010e 0x1e63a385070e82 0xefc1f182ff0a6d) (w 0x118c0c1851c813f 0x51c1118754843f 0x1540b380e100f2 0x168c2d4860503b2)))))))) (q (q (q (q (q (q (q (w 0xbc031809f0b3e 0x1d041d083a30412 0x131a017c507043e 0x1a72031c5190802) (w 0x9c0054079810e 0x118c34d821e849b 0x224017806a843f 0x1b0a017c645006e)) (q (w 0x540b3406b808e 0x494027816a8113 0x57e0af822885d3 0x384071803100f1) (w 0x824174805b02d2 0xc0c0fe42e9805e 0x4cc32685070a6e 0x18d40f7813f028e))) (q (q (w 0xd411786490c32 0xf641ea80d3059a 0x4541ee805b02d2 0x7f6174802f006e) (w 0x2ac15383b706e1 0x123c123862c864f 0x14dc29d81b10846 0xb2c16783db0642)) (q (w 0x1c0c283851b080a 0x16c0b5811f02d2 0x1006303848e86eb 0x14e2206c3bf0a75) (w 0x7bc09945198a1e 0xdd432486190c9a 0x34c0fe82e9022a 0xbe017803707aa)))) (q (q (q (w 0xde2ea85ff08c9 0x67a099c60f091d 0x19120fec06708e2 0x97a017c641005e) (w 0xb62174c27d04fe 0xb2a1bac3b5075a 0x7bc14c45638542 0x15ae15383708ad3)) (q (w 0x10e421981c102fd 0x149c23884db0a26 0x19403f456d8a52 0x168e28985248ae7) (w 0x16b61df83bb0ba9 0x16be1df83bb0bad 0x5fa2e8c4550955 0xf8a2f8c1e703be))) (q (q (w 0xa9c1bc45f38666 0x8ec01743798156 0x17f6284851a805f 0x10e421981c102b1) (w 0x1a6e1aa800a8c5b 0x7860f0806f00fd 0x101a35ac311092d 0x8a2399c29d08c2)) (q (w 0x16842b0872d029a 0xbec21247458b4a 0x4542f9474785fe 0x1d2623585228be7) (w 0x10923a6c33107c5 0x14aa240c4810556 0x1bac32b474f88ea 0x10cc04984348eab))))) (q (q (q (q (w 0x1d8e1fe84108eaf 0x13d422083fd0ead 0x1da624285368eaf 0x1dae05780b30ac9) (w 0x1db62eb82d50c12 0xaa4182c3050615 0x15c37f430b890a 0x13ac1fe84e68edf)) (q (w 0x1dc628384c689cf 0xb223b9c54f07dd 0xc4c0884775863e 0x9cc294477787e6) (w 0x1dee239852a8ef3 0x29407f801b01d1 0x3a619c83f28037 0x140a3bec4f50a05))) (q (q (w 0x1df23bfc4f5088a 0x152c28147818882 0x10423c1c4f706f6 0x3140884217842e) (w 0x1e1602b80e0818b 0x14a23a4c4ef0e91 0x11fc33c47178e2e 0x168e23585a28f0f)) (q (w 0x1c3223cc19d08f1 0xec41f6470d89de 0x1e2e19a84a88f13 0xd061a080690105) (w 0xdca3c6c15b0899 0x1994114478f86a6 0xdcc15f869a8f23 0x125a1b9c4f906e2)))) (q (q (q (w 0x76c0f141bb8376 0x10dc27c82c083b7 0xe2416a41e3886a 0x9fc33f42c185ce) (w 0x9c09c469b84fa 0x104421781930f27 0x11ac0d7852309b6 0xb8c16345238a7e)) (q (w 0x1e5622d832b0a36 0x1e5e13985470a51 0xa2434b874f02fd 0x199411346978516) (w 0x9440bf4665816a 0x542b282c08e9f 0x83c28f82110a3a 0x17be2f782108f33))) (q (q (w 0x14923cdc25d0a3d 0x1e7626684db04e6 0x164405c87350255 0x1e7e2d285a10ac2) (w 0x97410781890a41 0x19d633a83628a43 0xb1a3d0c05501c5 0x174c2ed47a385ca)) (q (w 0x141c1de85368f4b 0x10dc18681e28f4f 0x1a0e12c86828f53 0x1eae17b819d08ed) (w 0x1a3a3d6c30f07e9 0x1ebe04f82fb097a 0x12c425c83110931 0x12c601382a48933)))))) (q (q (q (q (q (w 0x11ba38bc3af0e2d 0xbdc23c47b184e6 0x1ec62a387b088f3 0x139a2d1c4ef0b45) (w 0x13ac29144e789ea 0x87e0c0821e8a47 0x10ea185c3c30615 0x148a21bc43709aa)) (q (w 0xb7c372443b8896 0xc2e191830a89ab 0x3fa291c1230aed 0x1ece29486e58f56) (w 0x91c04384dd0d29 0x594109820f034a 0x51c0f986a10452 0x5940c1820e8f6b))) (q (q (w 0x19cc0a381f30f6a 0xfe40a3816703e6 0x1ed62ef84c68ce7 0x59a3dbc1290425) (w 0x8a23dcc149008e 0xeb418447bb828e 0xbc425847bd8a22 0xd3405783648963)) (q (w 0xe0c1f747bf855a 0x91c12482248f83 0x69434f84268f87 0xab421241a5834e) (w 0x1a7e05a80de884b 0x9d623882750a51 0x101a3e2c2ad06c9 0x115e260829d08ae)))) (q (q (q (w 0x1f1e05b81fb0451 0xfba096c1810259 0xec41f847ad8f5a 0xe441ef47c9867a) (w 0x6b425447cb8716 0x12f43b447cd8346 0x1f3e1c885da8ed3 0x3ec0e181990e9d)) (q (w 0x666086810b01f2 0x70e28683c10a6d 0x19fa330c6610a71 0xf823a7c3c10786) (w 0x101a3e8c3e305be 0x1882203c67f053a 0x2a1bfc64106fe 0x53a3e9c0a1014a))) (q (q (w 0x164a2cdc5610b36 0x12a23eac12b0ac2 0x130c21347d78662 0x9fc35047d98452) (w 0x48c10947db8296 0x1f7e1be83f48fbb 0x6760ce819b01fd 0x1f862cf85e50749)) (q (w 0x83c10880150fa9 0x66c0c882988fab 0x14dc17e84a48323 0x156405d419b890a) (w 0x55415f84388177 0x69c24747e389f2 0x136c27182568fcb 0x138e09e86fa84af))))) (q (q (q (q (w 0x1bee0f980b5044d 0x5aa3f3c3bd0cb1 0x107c11247e98246 0x7cc0a382248fd7) (w 0x1fbe23f87d68fdb 0x1b1a3f8c45d0cfd 0x51c0b447f3828e 0x1fde0a383568feb)) (q (w 0x1e423fcc2a7086d 0x9415247fb816a 0x1ff622a84a6804b 0x1ffe11484c50d81) (w 0x1e4e2088793081d 0xd8a400c34d098d 0x7fc3604803816e 0x12ec2124805816a))) (q (q (w 0x61c0c58408900f 0x202e32d86569013 0x20360fa81f70e51 0x1d5205ec5590179) (w 0x2e43824755855a 0x16442d04705856a 0x203e1ad84c68b23 0x1154408c1230eb5)) (q (w 0x20561d086e89027 0x198a40bc3bd0735 0x13042124663855a 0xe416148198cae) (w 0x26c04c87448587 0x20761d083de9037 0x1a4a40fc29501fd 0x7d410748218132)))) (q (q (q (w 0xe5e1cb87529047 0x20961df84890a6d 0xd8210fc21f0d29 0x209e156834b0782) (w 0xf92414c55f0bf5 0x20ae19482cf05c6 0x155a416c5890231 0x16c1674557828e)) (q (w 0x20c60d48168905f 0x20ce2d08145037d 0x20d628483890a35 0x20de285825b0a39) (w 0x121c2d048398cfe 0x20f60c1867e9077 0x20fe25481850949 0x1292420c59d0b2d))) (q (q (w 0x210e22d851b05be 0x1f32420c841029d 0xecc3bc4845866a 0x4f411547798a92) (w 0x211e1cf88168457 0x1b7c424c4bb084d 0x16d4130484b88fe 0x2e40df484d8abe)) (q (w 0x1c160a68704909f 0x21460d481b1084d 0x1b4a429c18b0955 0x2cc06f42038406) (w 0xad41b24047808e 0x131a369c76b0aca 0xc0c338438d871a 0x68c0a8476b8602))))))) (q (q (q (q (q (q (w 0x1f020a8c16702d6 0x37a42ac5490766 0x60c255485780b6 0x59c096816890b3) (w 0x216e0788108825b 0xa0242ec1831099 0x19c432c82470362 0x2186139829890bf)) (q (w 0x6d411648638a92 0x149c14c84d30d02 0x131a432c4ef0a92 0x3c04448678496) (w 0x3c00a816a8113 0x21a62cb8150801f 0x21ae17d83030949 0x5aa436c50d05a9))) (q (q (w 0x13bc0b0486f830a 0x9f407b416190ca 0x7cc08e841890cb 0x1b402044198246) (w 0x143c123853a8083 0x21ce2ea85e290e3 0x21d60e981cf0b41 0x1e5a411c25b1045)) (q (w 0xb94255487788d6 0x11a243cc32505aa 0x2dc048487b85ca 0x1fb429a842a8123) (w 0x14cc3da487d828e 0x1ed61148227028e 0x23243fc1470855 0x164a046c52f08fe)))) (q (q (q (w 0x10fc207452f8b8e 0x128605b84a08b27 0x164a440c4750271 0xb7c163459387fa) (w 0x221610e84c69107 0xd9205dc0870175 0x1cc2443c0b9055e 0x6a433c450b8a16)) (q (w 0x9cc3d94731835a 0x11602282cc9113 0x5fa445c4bf041d 0x3ec033888d81e2) (w 0x5fa447c26901fe 0x662144c28b0512 0x120c254419981de 0x120e0d4814e8517))) (q (q (w 0x662448c0f103b5 0x121c29c40c18182 0xb7e16f82ce8333 0x224e2a2833707e1) (w 0x225614484ed02fd 0xa6244bc487094d 0xc5421a48998be2 0x97e0c5825e9137)) (q (w 0x1504383489d8362 0x6560978194913f 0xb62450c4930869 0xfbc3e483370756) (w 0xcfc16c48a387e6 0xf3c44948a58672 0x22a617783f0914f 0x5fa455c2e1058d))))) (q (q (q (q (w 0x1d0444b48ad88ea 0x1fc622d87f0912f 0x22be1d583b105b1 0xb62458c7cd0b35) (w 0xa940cb48b381e6 0x22d61d983ee832f 0x144c0bf86b11141 0xebc16c48b789b6)) (q (w 0x12406f48b98752 0x22f623e84369177 0xfd2414c82908c9 0xf3c16c88af067a) (w 0x1a5245fc8a30792 0xa9c45e48c1829a 0x16462c8812a917b 0x91c461c1871099))) (q (q (w 0x231e19982cc918b 0xd8220cc1210831 0x6d421a487d90fa 0xccc38c48c9892a) (w 0x157608a855c9197 0x1ed23d0c1150f41 0x2d442b48cd8b4e 0x5ac2cc8874919f)) (q (w 0x6d445048d182a2 0x227e274889e836b 0x1a0c2e048d384e6 0x1c240bf48d5842a) (w 0x39607281108e13 0x1052383c2730e0d 0x2206277840f1102 0x80607885130401)))) (q (q (q (w 0x1dda44dc89b0871 0x168c2f84777879e 0x2366238817e91af 0x6363c9818d0821) (w 0xeb628883ad0a55 0x1d8a45ec13d1179 0x144c4564763887e 0x236e20c820e915b)) (q (w 0x14a246ec2590f65 0x22b61348527115a 0x1c440c2a51101 0x238602586a891bf) (w 0x83a471c3b31159 0x29435c48e5823a 0x1ae60258168814b 0x2423c0c4eb0f01))) (q (q (w 0x13bc456409183f6 0x22b627788e283f7 0x69234bc4ef0d2d 0x48c33941a58296) (w 0x2461a680908ce7 0x1a4a050c0a10181 0x2362060c32b00a6 0x9a429385290a26)) (q (w 0x23660c584a68d27 0x1c6e144871b1129 0x30616380c10595 0x1dfa44ac1210425) (w 0x133429248e38a7e 0x9dc30b817e91cf 0x1334293461789e2 0x48c46a48e989b6)))))) (q (q (q (q (q (w 0x23ae0fb821291ab 0xfb2476c0b306c5 0x23a40da48ef8672 0x7be0f78860836b) (w 0x1a02430c6cd0c95 0x1a3a340c29903ba 0xc84162876d0696 0x38c3e883e300a2)) (q (w 0x18c61ac86bf0c62 0x9cc14c82010e55 0x454100c2850c32 0x218427f86310486) (w 0x1ebe3d783e291e3 0x234610a887111a1 0x205c36a82e30545 0x48409185550b86))) (q (q (w 0x18cc32483bd11a2 0x36405780470a8e 0x18c631888f10836 0x215a468c1f50425) (w 0x18c6310862f0c62 0x16540a8c12102a1 0x16562c285830ab2 0xf3c478c0710221)) (q (w 0x17040b0864491e7 0xecc139877908a6 0x18bc31980ab050a 0x18bc32188570a92) (w 0x16562ca811882c3 0x215e0c481810955 0x13fc121863102c1 0x5fa0b0c62110c2)))) (q (q (q (w 0xc3421e41b7836e 0xa8433b430d8d6a 0x175a094c1290f6e 0xd8c304834b08ae) (w 0x18c61de84578616 0x58631a823102c1 0xd8c1ca857f01d9 0x15fe0fa821081db)) (q (w 0x198423e87f91009 0x8ae05a822b016a 0xd3404880ed0b2d 0x144123859b029e) (w 0x1a7c2fc81a90092 0x2d40f986fb0452 0x3b61a6859a8123 0x5840ad80910c65))) (q (q (w 0x22f433a414f8836 0x1fe635787910cef 0x7cc2bb815f0121 0x233c315415f816a) (w 0x106c0a7869f02be 0x9fc076414f82c2 0x2d4332879106c6 0xef405a87f881db)) (q (w 0x724446810e82bf 0xd9a0b0c311061e 0x53c310430f806a 0x18241818400829f) (w 0x21a2200c3670cea 0xe0c3d646098ab2 0x3fc1cc82f705b2 0xecc3bc885501f6))))) (q (q (q (q (w 0x17cc100462b84e6 0x18d43158643077a 0x8060a7809706b2 0x18ae10085490c85) (w 0xa8a3fcc0db059d 0x18c417188618b86 0xabc06a882f0aaa 0x1aac3a68331102e)) (q (w 0x18c61de80990136 0x3fc03280ef0015 0x18c4317486981f6 0x18ac31a86490462) (w 0x8061008547029e 0x19d41b181b10cb5 0x80431944018802 0x18ae0a2869c8403))) (q (q (w 0xd9c1db88550c85 0x56c2cd80350d5e 0x7cc05a822906b2 0x1e7a318c6fb04fe) (w 0x90a34ec123023a 0x26404d821b0c62 0x8060a782010836 0x2d43c8830f01d9)) (q (w 0x806100863281db 0x22b423988c905b1 0x1ecc47485110882 0xecc13988d30ef2) (w 0x13d404b86430a82 0x2222187c14f0402 0xd641c08781108e 0xc3c2a183d50c92)))) (q (q (q (w 0x53e0a78201012e 0xecc34982730369 0x14fc222855b0c86 0x13a41ac814f11c6) (w 0x1a720a7c20109ea 0x3d416c41b583e6 0x11619a804481eb 0xf04100c34b06c5)) (q (w 0x15542b7809c861f 0x12a422f883a813b 0x175c43a832b0956 0x117e08e81648703) (w 0x156e04e8015041d 0xd8a2b7c34d1005 0x2ee04e80bb069a 0x1a82318c0870139))) (q (q (w 0x188234ec27f027e 0x1b403e479f829e 0x1ed40d485a680fb 0x2dc3e384a10ade) (w 0x7cc2918419069a 0x61e2bb85f9030e 0x61c39ac0b90e69 0x1584046418783e6)) (q (w 0x89c250814506ba 0x9f43e1851910e2 0x15dc2918121030e 0xd7404647b583e6) (w 0x143c28c82270a76 0x1cd420c856104fa 0x169c09947c783e6 0x156e2ad85f88267))))))))) (q (q (q (q (q (q (q (q (w 0x392401c09711b9 0xb643d683cf00ea 0x11cc0fd80f30cd6 0x14a440180fb033a) (w 0x18bc3da80970766 0x9641198635047a 0x1d632485490c66 0x12842b7827d1199)) (q (w 0x4743e3834d016e 0x17e4309820f002a 0x8cc31a81f30d3a 0x8f4317864900ea) (w 0x1d6319879f0c86 0x229c3d888b301f5 0x39612c80970766 0x19143b1c4ef0ec5))) (q (q (w 0x148c3dac11b06ee 0x200e24d85170aee 0x39430987b5041d 0x8cc31a81f31006) (w 0x8f431780750936 0x18cc321879f0a2e 0x3960f9861280eb 0x102a1b0c4c106c1)) (q (w 0x1ffa150c1250542 0x102e0a382ad016a 0x6bc21d84db042d 0x85e225846b0e92) (w 0x12d221dc09701bd 0x9d430b47b588e2 0xab4375887c84eb 0x9f42d24617828e)))) (q (q (q (w 0x27442e800e8dd7 0x15bc13e88da8fff 0x1062401c1f30e6a 0x200c107873501ee) (w 0x11da07bc1f30ade 0x15bc04e41918322 0x1b7c25e86569007 0xa460e582909077)) (q (w 0x1b3a423c1471095 0x6c42474855809e 0x12f432d885d8a6e 0x104c1fe844e90fb) (w 0xa6c229811b082e 0x16438c84ab02d6 0x6fc2c3471983aa 0x213e05b884e9113))) (q (q (w 0xb3416380130545 0x26c04c8564911b 0x156e0f9855a9193 0xd1417782eb081d) (w 0x2336156847a85df 0x14ce33085331109 0x1bba0ffc1ff0f89 0x1442b146618302)) (q (w 0x2cc15a83668ac7 0x2cc15a86da910b 0x11fc4038538856b 0x14b429a86da900f) (w 0x1292402c0b5100a 0xef441d48d3863e 0x2376235877891b7 0xfc2391c4910e45))))) (q (q (q (q (w 0x26c0df48f58aa2 0x20ce09f883291ef 0x1192477c3cf11dd 0xbf41b048f985ca) (w 0x20cc39b43618e8e 0x7cc04c809b0e6f 0x10cc01f81588e8f 0xea41f74159886a)) (q (w 0x3841bc82cc91f7 0x13fc09d87c086f3 0x8cc31a47c18752 0x18bc03a86470c2e) (w 0xdf432083d5047a 0x14441d483090c66 0x14a230bc8fb0f82 0x1862138c47104e2))) (q (q (w 0x25c2e048fd80ae 0xe6411880fb0c5e 0x15f411987c10c8a 0x149c229863309de) (w 0xea418482730ef2 0x1de21ccc5490a22 0x191c091875b08a6 0xc243cf86330753)) (q (w 0x8d432543098a92 0x19141d983088afb 0x1c1a184c2310c5e 0xc262a4830909de) (w 0x1cac324867d0c31 0x9cc14c81cb11ae 0x191c387853904f6 0x1524117879f11ba)))) (q (q (q (w 0xc2618485130a0a 0x8c431783a90c89 0xc2411786330f3e 0xb641e588928613) (w 0x1de407f86e505ee 0x152446a809704e6 0x68c0b542f78c8a 0xea6091805b0d92)) (q (w 0x18bc31983b305ed 0xe64184822f0c82 0xce438c861885ef 0x224c1f88649063e) (w 0xf2c31784ff09de 0xb6423987788b83 0xe642a483b30b82 0xbdc18486410afa))) (q (q (w 0x11f438a42f78462 0x8cc17b4309854e 0xdbc270843c85ef 0xf341f7439989f2) (w 0x15f61d9854906fa 0x23ea074c3cb01d1 0xf3445a43c7878e 0x14c626985308797)) (q (w 0x17061df84850a79 0x4c420a801f02e9 0x5d612e88e4803f 0x2ea33ec447116d) (w 0xe8416a40bb9006 0xac01684288dcb 0xdba015c15d01c2 0x1c620aec4d909ca)))))) (q (q (q (q (q (w 0xf2430b436f866a 0xcbe197838e8853 0x1dfa1c7c4410829 0x11ac3b144158a96) (w 0x139619f878889b3 0xf122a5c2e31105 0xc0433f45e98bd2 0x534158842a8c2f)) (q (w 0x1c1e3a881d6829b 0x129238ac27d0a31 0xe842fe47518662 0x26c04c86948bfb) (w 0x1f740ba814504b6 0x48c1d486c90d32 0xfba34ac1f300b6 0xf0447642ed85da))) (q (q (w 0x2641d285610696 0x8b23b1c5e70136 0x8b627e80d1050a 0x1a123bfc0d10e35) (w 0x1d32342c37d018e 0x70424b4789876e 0x222a0e0c4390866 0x49e12a825d024e)) (q (w 0x67420b81930dcd 0x67623f84248327 0x19c220bc4bd06c9 0x2642ac4425890a) (w 0x1f0615485d48dcf 0x200e19483a307c9 0x1e3a391c2b90e45 0xc4070478f87a2)))) (q (q (q (w 0x26447b48838092 0x13e415c86e29117 0x1b0e02486c28dc7 0x20ca25bc7a9096d) (w 0xb7415147a984b6 0x13ac1fe838e9127 0x60c0c08214871f 0x33c066800a916f)) (q (w 0xcf416c40cd86e6 0x15041e548d5866e 0xf343b943cb86f6 0xd6c21085328ee7) (w 0xe9428d435b8fb2 0xc5c16145338fe2 0xc5e13282988587 0x140e2a6844b0a05))) (q (q (w 0x99413784930379 0x1f660e984aa837b 0x10cc21a803f0d49 0x10d630182ca807f) (w 0x180e0ef826911ad 0x6fa391c4f90e45 0x43246bc0510092 0x165c24148dd81a2)) (q (w 0x180a472c229044e 0x19ac38446038a8e 0x1a4c23884cb09a2 0x134613485470f2e) (w 0x14ea384c43f0e45 0xc0c163472390ba 0x21761df83210a6e 0xada02ec05d00f9))))) (q (q (q (q (w 0xb1e16382cf005a 0x23b61df832107bd 0x91c28d889d0ce1 0x1c0e28386590e06) (w 0x1f8e1fe84430fc5 0x217a44ec0cf0221 0x1e122dec5d50b7a 0x9943594785822a)) (q (w 0x125a0eec1dd0e56 0x110c0ca41c5838a 0xbd4152419587fa 0x26c37340238046) (w 0xbee17d836085eb 0x6da1b0c3bd0f5d 0x15da0c7c251031e 0x46367809b0022))) (q (q (w 0x6de395828310b5 0x42a128c3530a29 0x2a085c0f30792 0x97a141c0a30152) (w 0x12c426c425f848e 0x221a258c46b0b26 0x120c11444d9898a 0xa7c4554483844e)) (q (w 0x16942a5856106da 0x142a28ac48b0dd2 0x14541ae81f90fd6 0x196425081ff0782) (w 0x14520ffc705055a 0x14d42b786570696 0xab438281ff04fa 0xdb417087a283ff)))) (q (q (q (w 0x6c4338435d8a96 0x3c408744a18cb2 0x145627488e28a17 0x85a281c4eb0a05) (w 0x134c33e421789d6 0x164e14288dc8a97 0xdba0b0c31302c1 0xf241f8431382b6)) (q (w 0xcdc18e436f8756 0xeae43984c6863b 0x183c16a83c10e45 0x62434c460f90da) (w 0x14ca33ec25d0d1a 0x14ce2cf85e50a0e 0x1ace28483890a3d 0x3fa373c33705b1))) (q (q (w 0x592382c3b304ee 0x91c11347598eb2 0x1c9c38647a38492 0x11ae277854708d6) (w 0x19ac132806701f9 0x112c3c14067850e 0xf3417686f28f07 0x18ee27e863a85db)) (q (w 0xbf617f82fd0ce1 0xbfe0d481b10855 0x10ae16688930595 0x19d211dc23b0c65) (w 0x1c0cb46f38846 0xff40e0862d05ae 0x10dc01c81c8800f 0x1a3201cc43f02ae))))))) (q (q (q (q (q (q (w 0x12820abc4631012 0xe7c1b64197877a 0xa7426a82ce8393 0x1e0e275878289ab) (w 0x141c1b6825f0a3d 0xf7c170851a84bf 0x151c44c47af8746 0x4c00c816a8fd7)) (q (w 0x117622e87d88027 0x216e19884850d36 0x1fc434d88590d19 0x217e05888ba90b3) (w 0x129425481850e0d 0x1d6609f87588e0f 0x2012327c2e30c9d 0x9f4127486d855a))) (q (q (w 0x1cd2127c50f03f2 0x193c33f44d989b2 0x221e143826490e7 0x196e32d87690d35) (w 0x1cac0f2866b0a15 0x9ae13586328a17 0x1d4a395c4230d5d 0x61434e87c300aa)) (q (w 0x20443fb80e502ce 0x126202ac1470246 0xa3c335828708da 0x6f614981bc8933) (w 0x191a256c4ad0319 0x7cc0a780b50f76 0x82431a862f0c82 0x15dc06b81668ed3)))) (q (q (q (w 0x9f405680b10832 0x1eee0a386a10fe6 0x19f432c87af0d35 0x6940d947c38a0e) (w 0x9fc0d5848b0296 0x696008872c8297 0x23020d5c25b0e79 0x7cc33382290352)) (q (w 0x43418c81088367 0xc6611786328213 0x19c239ec1f71001 0x852246c3bf091a) (w 0x1fde12e868d0312 0x77c2f882650e15 0x1af635e84b483bf 0x2052385c7d1074d))) (q (q (w 0x167436248018746 0x125a40ac6590d8b 0xc6c35648998a9a 0xc6e0bd86b5092e) (w 0x5ec0acc49702b1 0x81e10382508d6b 0x6542a584b10e91 0x85e258821684a3)) (q (w 0x125a258c09b1041 0xb5c17588990972 0x1e4c013817b054a 0x9e275842f031a) (w 0x1f520bdc4eb042d 0xd120c6c2110132 0xdec1e342178622 0xcfc1fa42eb8a82))))) (q (q (q (q (w 0xd163b287e08623 0x10da017c02f0c65 0x81a1e3c4910572 0xb5c46f40098012) (w 0xff418a84970c5a 0x13a42a0877c840f 0x8061dc8200862b 0x2e605c82af06cd)) (q (w 0x139a1dcc2551071 0x2a102c513040a 0x12b401f40c98192 0x904310403f87fa) (w 0x101e4048406885f 0x1ea2064c0c906e5 0x139e10784ad84ba 0x30e06480c306e5))) (q (q (w 0x81a064c0c70e75 0x1b3410d84f5092a 0x24c45042078882 0x9cc2b6869311d2) (w 0x153422284f509d2 0xbce179838e8127 0x44a1b9c71d07c5 0x71c03f411381de)) (q (w 0xd1a1c7c1bb092e 0x3e645980f900ca 0xbca1a3c3070bd1 0x9d2179c44107fa) (w 0x9d624884931172 0x1fc224ac32d05a9 0x244404497890a 0x8240a786408013)))) (q (q (q (w 0x152e11d842f01a6 0x13a429f825102f5 0xda4089800a82f7 0x7040e3801f06d6) (w 0x5fc0f181bb038a 0x13d40ca87e30d62 0x5ec22083fd09d2 0x2416c401f8a96)) (q (w 0x11cc35a87928013 0x86c27a801f0012 0x13a411d82090d9a 0x5ec22083fd0a96) (w 0x86c27a81588013 0x5f422083fd0d9a 0xda41ba839c803f 0x13d41a982530382))) (q (q (w 0x144c22083fd09d2 0x44e2a5817b0012 0x4c400583550409 0x1f8c08982d905e6) (w 0x152c2748009003e 0x8fc103400982f6 0x34c1bd86d90866 0x11041fe84f5085e)) (q (w 0x2411d820902f6 0xe7c35140098a96 0x38c04b82730f66 0x1e7200fc05b0c92) (w 0x10e4285831b08ee 0x1b641e98071086e 0x226a089c375076a 0x44c4748681050e)))))) (q (q (q (q (q (w 0x45430c82730a02 0x13a427a813d003e 0x190c004842f01a6 0x1b242a1854b06f6) (w 0x8ec11f862f00b6 0x44e0048645085e 0x2432286d10859 0x24a004c23b085e)) (q (w 0x2409e83c706ea 0xdec3218113088a 0x45407140098a96 0x10bc2a1801e8127) (w 0x10b41ff80090a2a 0x142c10b8572803f 0xf4c03880cd0732 0x44e1ba83b50572))) (q (q (w 0x44c3d980970fb9 0x9cc31786d1027a 0x45430c823f0a86 0xffc36681f3003e) (w 0x8240a7864107aa 0x145421780d30476 0x22e41fa401f8012 0x1862074c0e9114a)) (q (w 0x48c07481138c22 0xc542a084490c5e 0x1904324864305d6 0x34c11d8209029e) (w 0x7c0048515085e 0x19142a18780803f 0x1682004c009003e 0x8a200fc1f30e6e)))) (q (q (q (w 0x1932074c1f309ce 0xbbc1c741318012 0x56604b8868829f 0x5ee32286950c5d) (w 0x7e056869d003d 0x4c4366823f02f5 0x1042098c42f0476 0x13ac11d8209004e)) (q (w 0x15a2013c44107fa 0x124c23682650cd6 0xae40a7417b8a9a 0x13d40bd800708f2) (w 0x13ac00486cd0436 0x1e013844107fa 0x1d2a0a7c4a50c91 0xfc249846d04ca))) (q (q (w 0x1864199814f0a9a 0x13d40138453000e 0x8ec10486cd0436 0x11f422084eb07aa) (w 0x10b4098815b0eae 0xdec2a78780800f 0xc4408940278c86 0x1bdc21782d9115e)) (q (w 0xdec11f862f0a9e 0x7243d6403f8c92 0x10543248455007e 0x8fc31781230a9e) (w 0xb6201fc23b06f6 0x133c371813185da 0xdec37b8645007e 0x193401386430a9e))))) (q (q (q (q (w 0x1e32080070012 0x233a013c2f511c9 0x8a409f85a10e8e 0x1bea01fc1f3016a) (w 0x167c430414f84fa 0x5d40a7803e82f7 0x1c21786cd03e6 0x24326842d0476)) (q (w 0x7cc0ba803e800f 0xfe1c283708013 0x53e028809b01bd 0x20120cac7e10e7d) (w 0x2d423f86df06b6 0xf0c13f85328377 0x19c433c87151086 0x12a20e0c5070386))) (q (q (w 0x1ea0e1c4870e86 0x22ca0e3c10f031e 0x726479810d09ca 0x12a20f1c4cb0e4d) (w 0x632102c4870e82 0x95412d81f50df2 0x8e403a42078a0e 0xb641e788b4842f)) (q (w 0x10a413683830e2e 0x190c03a82170a92 0x191210bc35909fe 0x126c21f84010542) (w 0x74c32d42518836 0x14c36a829f0026 0x9443248381037e 0xc0c23e813d086e)))) (q (q (q (w 0x19d43c884c1054e 0x2e41b183670402 0x4e1de88650ade 0x213405d8183001d) (w 0x18cc0c380f70d3a 0x219405a86210472 0x85c1de80130172 0x8f43cf40138a2e)) (q (w 0x18bc11b80130c5e 0x151c13840138026 0x3de33588628173 0x1bba0c3c2390c65) (w 0x78413442178312 0xdbc16c846f00d2 0xecc1a18545114e 0x1ab4081806683c3))) (q (q (w 0x1fa033c66b03ca 0xb6403480fd031e 0xfb41e48107020a 0x201c323407f91de) (w 0x4ec320810380ea 0x23bc03f833f05b2 0xecc324827b07aa 0xf54104810280ff)) (q (w 0xe0a081c6410c92 0x18cc13b80fb014e 0x4ec1b785410206 0x40e1d9827b01e6) (w 0x2294082c54907e1 0x41e1d983cd0276 0x15041f480c50705 0x1c02e8382818b)))))))) (q (q (q (q (q (q (q (w 0x20ec16c864700d2 0x190432483b7079e 0x2294082805d914a 0x41e08381e10766) (w 0x1ef408783eb0205 0x1b408383c901e6 0x21a2083c63303c2 0x9dc083818f8506)) (q (w 0xfc2083c3b30c66 0xecc062836f00ba 0x2272062c06d03c2 0x31603680c5079a) (w 0x15241f883cd00b9 0x7841d980c50206 0x1d43e2864680bb 0x1a2c32080ab0692))) (q (q (w 0x2294079813b0216 0xf54036805d07ce 0x17608382090766 0x9a400e806f038d) (w 0x2c44f806501f2 0x144421480f50c96 0xce41f388a51166 0x7841d9833f07d6)) (q (w 0xecc082405d80ba 0x20ec323405d80ba 0xedc1e6864100ea 0xf54083820900ba) (w 0x18d202ec1e10c92 0x1884021822f0d3e 0x63c04b80a700fa 0x1d410482770e0a)))) (q (q (q (w 0x1904034883b0c8e 0xf241e688a505b2 0x78432483d5076e 0x1f61d9805d11de) (w 0x18d421e886d0c8d 0x1a5c01e803b038a 0x1eac085810f0c42 0x3f41d6806d014e)) (q (w 0x18cc13b818f01f6 0x190428888ef03c2 0x138426784d70276 0xfb445280f30d16) (w 0xee03e83b300ba 0x191c0e480ab0f89 0xec104807500fe 0x4ec34586410692))) (q (q (w 0x1f41f688a501e6 0xf541d981e100ba 0x1274407888c8077 0x147c28d85c50492) (w 0x17543f085d70bc6 0xc2c1e0874f032a 0xf6283848708fe 0x14c02ec23d0c5d)) (q (w 0xabc46b85610c42 0x193c195835d059e 0x9541dc85a50b42 0xd2c3f8834d0a0e) (w 0x14ca03ac30b10e2 0xba203ec48710b6 0x18bc03e832b0fb2 0x18cc1178635046e))))) (q (q (q (q (w 0xc2c1a587f100ea 0x1d64388659090e 0x19fc299833108b9 0x193c19582ce80ff) (w 0x1fc0bb803c814f 0xf041de830b090e 0x1fe10c8632807b 0x18ca054c0a90c65)) (q (w 0x13c431940a38146 0x3d62798632818b 0x18ca07cc2370c65 0x4d431940fd84ce) (w 0x41609b86328207 0x4e2083c2090485 0x9dc319410b8412 0x25604a8632821f))) (q (q (w 0x1e7a09ac2630c65 0x9d431941378412 0x63e00386468273 0x7540b541c58c96) (w 0x14e41a38658838f 0x1dac16641c98a0e 0x1cb406f41e185fa 0x4f4184841283cb)) (q (w 0x114c25482cd099a 0xc4c0b4829b0236 0x1bfc0e3860b066a 0x126c27f81d500b2) (w 0x138c16641c782b6 0x47410a420982d2 0x7cc00f82288433 0x8be13e8418803f)))) (q (q (q (w 0x7a11bc09b1129 0x48408e86a104fa 0x91c3a0883c803f 0x1a340cd84a7106a) (w 0x141c42186710cf2 0x191c223815e8473 0x90e317864110da 0x1304323825102bd)) (q (w 0x2d43c88363028e 0x57e1218641077a 0x90e3c8867706cd 0xd8c12184c104a1) (w 0xedc2a888a28493 0x102c1c186470492 0x13fc32080b501a6 0x90a124c15f0c86))) (q (q (w 0x94605a822b0a6a 0xf0429a875d080d 0x1d41b142538f46 0x191439c845504a6) (w 0x121c24282510886 0x70203ac0b50a2e 0xd2c03e41c18f4e 0xf4332836310ca)) (q (w 0x2d4283805b014e 0x1d431781c1090a 0x141c0dd86470382 0xabc3ba403d8c82) (w 0x21041f988d70c9e 0x154411485a10d36 0x7cc048867d0132 0x9f41db83c30782)))))) (q (q (q (q (q (w 0x8ac12180f904fe 0xe0c4368647088e 0x57c12486430c5e 0x34c05a803d0c92) (w 0xf628384ff0c82 0x1c7a03ac2410c95 0x51c15682250986 0x57e009864680fb)) (q (w 0x4c32041bb838a 0x8ae0e282258c8e 0x1a32121c69b0cf1 0x47412e8165030a) (w 0x137c012807e830b 0x6bc386846b05e2 0x9607a82730a8e 0x3540df87d10bad))) (q (q (w 0xbdc31a41af8136 0x9fc32686430493 0x94e08e886e84a3 0x1c42131c2e708c9) (w 0x6c435042678156 0x73c2548269835a 0x20dc091826284db 0xa2a131c1771046)) (q (w 0x1bcc0764271839e 0xef405a87fb0d5e 0x1ebc2de40ed8136 0x9de438884c84eb) (w 0x6fa141c3bd0ce9 0x2d4140428b8132 0x183c1a585bf06c6 0x9a429c429b8d22)))) (q (q (q (w 0x19405480fe853f 0xfbc14a801a8153 0x30e1e680c70186 0x11fc10287cd1091) (w 0x1d040d188488543 0xabe123884c8347 0x936207824d0821 0x199a03fc10500fd)) (q (w 0x1492176c6a10062 0x31423a810303c6 0x180c14c82730cd6 0x14d432b42ef84e6) (w 0x1f443f871f0982 0x8ac156823d0c5e 0x188403ec57d0c82 0x9ec055877685e3))) (q (q (w 0x1da43f987ed06f6 0x8fc069821b0c5e 0xbc42a4864b038a 0x218c448810c85e7) (w 0x1c3c469410d879e 0x13441f884530c92 0x43414383b30ef2 0x106c1e785490156)) (q (w 0x1c3c3c58618821b 0x72c0f581e90c92 0x434333827b10c6 0x1b7430c410d8836) (w 0x7ac0f4864911fa 0x14f41c983c485ef 0x166c2f582690a72 0x199c2bd82ed0e5a))))) (q (q (q (q (w 0xbdc431827b0d42 0x56c17c83d50ac6 0xbde08682f10376 0x173417a87b70ab1) (w 0x7cc2bd82ed056e 0x10e428988e6856f 0x5b40ed82930322 0x152443181eb02e2)) (q (w 0x5b615c84f905ae 0x5b413d82b705ed 0x434323822b0376 0x41c17883ff05f2) (w 0xbcc27f80d30436 0x76c0b0410d85e2 0x5f414386bb020e 0x1de445683f108ea))) (q (q (w 0x43432283cf0766 0x13fc06985490436 0x1882086c2f305e2 0x18bc0e280750816) (w 0x8fc32541618c82 0x2e407b416182c2 0x41a07bc10d1172 0x15f410d80f703d6)) (q (w 0x43416c40f782c2 0x5b41d783f482db 0x3dc1bd82eb11aa 0xb6207bc54902c2) (w 0x15243d881618852 0x4c207bc0f7021a 0x192c2a4837b05d6 0x22a42944131821a)))) (q (q (q (w 0xf34139816d875e 0x4342a4813102c2 0x1904436822a821b 0x21fa086c10d0c42) (w 0xab411e862f0e1e 0x1d4320822b0026 0x4e086857d01ee 0x102c07bc0f90c5d)) (q (w 0x188400986410456 0x44c324410d80fa 0xfc4453811b0672 0x9cc0b682d9026a) (w 0xf341d985490852 0x18bc02d80df012e 0x3e411d864b0c42 0x44e009810d00fa))) (q (q (w 0x9417781050549 0x4e43da866a820b 0x155c0e586470532 0xcdc07c862f0e5e) (w 0x9cc1e6816d05b2 0x152403e86210852 0x4c086823b0c96 0x12d409c844c8263)) (q (w 0x19ac14784710972 0x5a209ac0f90a92 0x1fac0e582451066 0x49408f81350532) (w 0xcdc08286450262 0x16c21482d9015a 0xf340b680f90c5e 0x1f4310811304e6))))))) (q (q (q (q (q (q (w 0x4c086823b0c96 0x1bb432241058a92 0xc4c38083350c22 0xec32486190e42) (w 0x8ec07c862f020a 0x1f400980c50c42 0xee13f829e8027 0x71a03dc06d00f5)) (q (w 0x56c27f87190992 0x12241e1830480fb 0xd742d640c585fa 0x2b4058855481f3) (w 0x9fc33e86ea815b 0x41601984588163 0x436324870f0fad 0x1f7a089c8db0389))) (q (q (w 0x302092c3b1067a 0x1b1c191889306be 0x1554256826d0b86 0x1cd40908123036a) (w 0x96c1a5834d03e6 0x29c3e082ca8183 0x2742d28053002e 0x96c06085770eb2)) (q (w 0x12f41a6834b0ab6 0x3060f981750e6a 0xcac26385090ba9 0xb3c37e85df0552) (w 0x22400b81470596 0x20d41a2413180a6 0x131c2ef84550d96 0xd943e283010a0e)))) (q (q (q (w 0x4c40df884f0ade 0x208c2d085a50b4e 0x5d439a85770eb2 0x17743b8413183e6) (w 0x4d609181f30b42 0x146209cc4610acd 0x79c0cf4161848e 0x4ce183813282db)) (q (w 0x15c20b8c2510331 0x54318417d88b6 0x193c3b0419185da 0x28c07d419f88c2) (w 0x78c29540a381de 0x32e065820281f7 0xe20ddc27903f9 0x69c0d140398926))) (q (q (w 0x72e24384968347 0x6d2062c2b30189 0xa540de41b58242 0xae1fc802a837b) (w 0x18ba0edc1e90c5d 0x111c31741e383d6 0x7a6118862e83cf 0x18ba0f5c1ed0c5d)) (q (w 0x17c317406180c2 0x5ce0b9862e80bf 0x18ba0a9c1530c5d 0x4bc317415582aa) (w 0x5be0b7862e825f 0x1142085c15b0215 0x56c22741ed82b6 0x41e0ad810683fb))))) (q (q (q (q (w 0x1f20adc49b0625 0x94c346407d8936 0x16b4391420384ba 0x208c018821e8457) (w 0x48c36883a90fd2 0x1fdc362421f80b6 0x2194181829a8463 0x65c3d386af0f5e)) (q (w 0x65e28383bd0fce 0x8f6007862b02d1 0x190a01ec03d0c99 0x53c2cd423f8026) (w 0x19fa122c035055a 0xe8c1df83d7040a 0xf3432042518a0e 0x9e62e4842a84db))) (q (q (w 0x175c2e483231119 0x14402488d70aca 0x86010810a8527 0x2d436084210d8d) (w 0x7e4046410b8982 0x26c2fb8206811b 0x191a000c25b0002 0xe843e14137826e)) (q (w 0x2034018860883f3 0x1f7409480df03ee 0xc6368805b0246 0x182425180350d4d) (w 0x16c261880d0812 0xc404d80990da2 0xa56091872f03a6 0x37a14dc09911d5)))) (q (q (q (w 0x23c2016c02d0066 0xb0c088429f87a6 0x6b41ab42a586e2 0x15da154c1cf0ffa) (w 0x4c2159c019002e 0x96c0da41318182 0x15fa15bc5770bf2 0x1efc46b42c384b6)) (q (w 0x19c4428861685af 0xfe437485390cda 0xef444242eb8a0e 0x926009824885df) (w 0x13141a582370ed9 0x49416c42f18cae 0x12da092c6f50dee 0x79c24981530072))) (q (q (w 0xe60f1831707fa 0xe320a9c18310a5 0x15ac46342f38716 0x1e1402b83b70156) (w 0x13437f42f78be6 0xacc33d86d4809b 0x6960d280dc85f3 0x1642180c3f70cdd)) (q (w 0x17e42bb82c304ba 0xbe419888b0860b 0x17c0678040860f 0x75a020c2bf02aa) (w 0x174409384a5034e 0x16c416382a308aa 0x175c2ea85c50b9e 0x52435c41278662)))))) (q (q (q (q (q (w 0x55615888e08293 0x69e1ba87d3111d 0x1a9c25481ed1179 0x75419a81c70dae) (w 0x11d435b41ed89fe 0x1aaa087c10f0206 0x188432183850ad6 0x35c2c6812c8613)) (q (w 0xee2188c089015a 0xc4e154845510d6 0x7cc39a809d056d 0x19a432e800a813b) (w 0xc5e0f98174862b 0x62e28f818b0a35 0xc1a0f2c1e50b41 0xc6e2bd86a105da))) (q (q (w 0xf92191c8d70595 0x1cb4363432b86e6 0x5dc01b88368673 0xcfe02e8620867b) (w 0x9441bc8049040d 0xe74283825509a6 0xd4c09d80f30c9a 0xe241db839f0662)) (q (w 0x75a1a1c6a30e9a 0x20fc16085b305ee 0x191c38781a30ea2 0xefc3518331021a) (w 0xc1c363410d8e9a 0x38431a80990092 0xdc405580d101ba 0xb64086841b0572)))) (q (q (q (w 0xe143a683b70686 0xcfc1ea84ff01a6 0x3409340dd8c92 0x106c19580cd05ee) (w 0xedc1c4810d077e 0xd64198874d0d46 0x34c1c280dd05b6 0x192419f83d509fe)) (q (w 0x3761c382d8801b 0x17e2086c1e90c7d 0x202093c5771186 0x7ac04042c18b02) (w 0x10c47e80710676 0x4ec16d882b05b2 0x692040c64d074e 0x18d436180110516))) (q (q (w 0xa2e40185af03d2 0x18d2160c3410581 0x25c39683550196 0x38c07086cf0016) (w 0xb04021805f00c2 0xca430c85af03d6 0x4ec1f2831f0666 0xeec145864d0102)) (q (w 0x10e006833f077e 0x1932030c54703dd 0x19c31a806103f2 0xc8430c839f03d2) (w 0xf8c2f983e1063e 0x36006833f0086 0xd04160833b05b1 0x9a429e404383d6))))) (q (q (q (q (w 0x9cc0ac406784fe 0x7e4040c64d024e 0x1c1c38784850082 0x21941cf86190c92) (w 0x17c021404180ce 0x18d432680810276 0x124241405f83d2 0x165c15982cd0e5a)) (q (w 0x16742d0885d0606 0x19f433888010f86 0x10402f85070742 0xf741ec886500ce) (w 0x7a431a81f3073e 0xc6a020c1150c32 0x1c5413e805f88fe 0x17e29a805e80cf))) (q (q (w 0x17c25484670e0d 0x6ec335405f80ce 0x4ec030804302de 0x36c182406783b6) (w 0x193c23082cf00a2 0x6ac33e803b0cfe 0x19c326850706da 0xf6c1dd805f0c92)) (q (w 0x45430c81e90c6a 0x10a028c04111da 0x11f41c384b302e6 0xdb433887c308a6) (w 0xcc432480670c9a 0x23b402883df063e 0x76c0f486350082 0x3419f81150c32)))) (q (q (q (w 0x5b40118412801b 0x1dfa020c46d025e 0x11d409d82d907a6 0x584426404388e6) (w 0x64c01080fa80a3 0x14ac07f84db0046 0xaac378402189de 0x422011c8250912)) (q (w 0x1ec43f582d901e2 0x1f5a02fc2730276 0x84a033c487039e 0x117a040c211118a) (w 0x8b4362813d03a6 0x18d404081f103ea 0x2132065c00d00ce 0x14c2f7816311a2))) (q (q (w 0x1b543ec84ab0096 0x17041d382e305ce 0xcc428b80cb0d0e 0x19fa025c00d00ce) (w 0xe841618251084a 0x12c32687f70746 0x1862025c00d00ce 0x13f40e380210086)) (q (w 0x8cc31040438c92 0x36e31a82950197 0x36c3098153055d 0xcc431a80430c8a) (w 0x145c006864900ce 0x20bc065404384e6 0x17041d340db8662 0xe7c28b80430d0e)))))))))) (q (q (w 0x12c04b80db05c6 0x10e00686350c92 0x170c355876b0b3d 0x115411982a30c42) (w 0x3c631a86c5106e 0x196411983b70611 0xe8422e80d101e2 0xb8c00b80430c9a)) (w 0xcc4033804b01b6 0x341ea84ff0c92 0x178c6a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,309519164152703698768664666117),(2,220453289377796),(3,2040039),(4,37782141857665005685907481),(6,968340446848131112),(7,26391030702085),(8,247727118711201797),(9,16980385847),(11,72543481821818333056909365),(13,8117540273316076634245),(15,2029380561430840123417),(16,626468994951359363261286228009),(17,6913007695),(18,1139543212245155892),(19,2068941968996903739531796521590790),(21,463926289104052231),(22,39034340671495),(23,8412152194057900466201),(24,30527369432344319551021076),(27,33853944789827131569438764),(28,9445818460258449211432),(29,67073900716079),(30,1135024761962160153),(31,74961665957369358775943318),(32,8892375604548253098024),(34,62127104729095),(35,391835709247488007),(38,62126970511365),(40,558506831027486764),(42,33853723433382603550695449),(46,1253416),(47,1139543211305844886),(48,139104395706513),(49,37782953708079925550268453),(51,62128916914217),(53,247720521641435143),(58,1253496),(60,234199826416320516),(61,792713258406576263),(62,8449153783441662484497),(63,73752924452052735045443636),(64,4575076286196907098132),(68,22542538678277),(69,1751951388109856789),(70,1000289707992618971951241060407),(72,30830818381368988665061396),(73,436862909092601864),(74,14429610036),(78,2535516618647980040922327681220612),(79,67076719501344),(80,122060555886739),(81,120958896726068),(82,990895282383364229),(83,563017031214538760),(84,990895281846394932),(86,1751930493294796804),(88,1819522973162725429),(92,139104395952301),(93,3468379712220525805572),(94,3172948079714691497988),(96,309519165185856479833627107352),(97,8523409192930747539609),(98,68726389661775),(100,972895730905170073),(101,1499160),(102,1040453574210543748),(110,13826097243),(114,454896551404675113),(116,309501634506904309066553769988),(117,495452590638030889),(118,29319661106850702196678677),(122,16443547700),(123,426024),(124,1824026575072124998),(126,139100906020916),(129,125905692565556),(130,3173159765939943784452),(131,1116992773346992169),(133,3800475183379724541977),(134,138546787041320),(135,9335083922380335226932),(137,65978281762903),(146,9445818456959042117785),(147,4575053769298483200020),(148,55528894136325),(150,88255274414892394825711620),(152,2535581003922766950882578583027736),(153,33854018585813373099032620),(154,20771256442958580881072569323023048741),(155,1139494275454263349),(156,4612140924325513830441),(157,16980336855),(164,56628070391815),(165,56628540227631),(166,60480052191239),(167,29138736037893),(168,727939572700690847966047551493),(169,62127776178221),(170,508963389251592199),(171,68726255534125),(173,9150684064770681020433),(174,999917878962077875),(175,1139477233024032823),(176,7382474811),(184,558513431587323951),(186,562979093835259945),(188,220455974060076),(189,3689754181594427990020),(190,563012082741149773),(194,562979093499682854),(195,1253428),(197,68727664771117),(198,247606143699950350403966803974),(199,2039910),(200,18740379584585983085174805),(202,37783101282034165031223372),(203,37783064393050166793789465),(204,67077793103919),(205,67077793480783),(206,62129319985239),(207,563017030543646797),(209,6912614447),(210,14646962521644095184916),(211,9334980338488051900550),(213,68725651234869),(215,16118796218247631296296920847959080966),(217,255033179546553311831286497284),(218,215419098289421144135301373970),(219,97316846575758),(222,9298244508218663141565),(223,218254266122244),(224,563012083210969143),(225,62128715857967),(226,983142),(227,9076829475107804356625),(228,4612118413475410706494),(229,4612194986215491715130),(238,120958158512268),(239,132505916547220),(240,8389255176),(241,16174686248),(242,143617668984422439949571260420),(243,132506789404712),(244,1499176),(246,609139043400524732734734802961),(253,1153060608197492910),(254,1117024664621465641),(255,4612185974616713781292),(256,53332421566486),(257,562979093499682824),(258,67077793251375),(259,37783101092859337825787910),(260,609138438938087785239549386760),(267,508963385963290661),(268,270245117720600596),(271,309515537153829871254816047108),(274,1139528361589915703),(277,1002842053035162774462775541836),(278,118209782366374),(279,19042611039491840274481158),(280,37781256413948917871656980),(283,238718270792998917),(284,68727060938860),(285,2039860),(286,16624648697280140457164808),(287,16979329079),(289,37782990552020230328475692),(290,1764745439023238241396491630592018),(292,2072801),(294,73753182904656193364574342),(295,32989308706842),(296,309519165554845425396550680620),(297,490921499461754888),(298,563017031214342189),(299,1022421581635739802),(303,563000535184474158),(305,110016861775403971802210345),(306,1548462),(307,104463134875671),(309,1548340),(310,15101321302),(312,508963388110790697),(314,309521885637935053062493675574),(315,558498034934464556),(316,1837523628246237188),(321,60479649800214),(324,12819292332),(328,140750105337905),(329,279804675344742553180554018825),(333,29139474259987),(335,968387732090044561),(336,62129319837743),(338,8486502191785355755670),(340,4612194980714175127593),(345,37936842579973),(346,495452589698260999),(347,309511305987302251089151295506),(349,167681563672652),(353,68723436593172),(355,12027736550504988786756),(362,224306412503116),(363,1787985682753593353),(367,51132458631176),(372,283760315320401964),(373,37782732347149391365619756),(374,34088551882759),(375,463924093771784199),(376,255044061059634071796221026329),(377,53882311630898),(378,1769943792292634630),(380,508960087898234885),(381,56630687965263),(382,8389271631),(383,56629546967087),(384,9003056068988899270755),(386,309515234996215998633901981700),(388,614085967522769761803625701417),(389,7584014415),(390,609139043400997663483308130470),(391,6107619350),(392,247604632505741808273891450901),(393,2535603291981925487562397982302249),(394,8191210136778679918724),(395,562980193548214313),(396,1499188),(398,72846562295392469364818062),(401,1787967539536666642),(402,1837530776884428881),(403,972895723387936791),(405,4575229423429523963936),(407,508967237811183693),(412,14646962521644497838084),(414,309518863434048459936100737077),(424,1751949738842415122),(427,454892702644117542),(430,8389238854),(432,53332153065504),(438,8389492828),(442,16980353230),(443,130300450308196),(447,136903760986136),(459,33851952311759398404145168),(461,62128917299292),(467,558497487125069900),(468,454892702577008665),(469,302088200883787143912926838834),(476,2535603291982183741980529763196974),(485,139104932864215),(509,213861857525859),(512,4132530091355816509444),(517,463918594066292761),(518,67076719501374),(523,67625804152854),(533,1459221259547115524),(534,2039848),(535,2039832),(536,22542136057878),(538,14647106645077568585732),(541,81915294171144),(555,4169419075903608242180),(556,3173083187703512612868),(558,563012081197359145),(564,37480722248671019093557292),(573,38487470710809),(576,62129319985231),(582,68725986943023),(586,1837518131426869265),(588,9445818460808272453823),(592,8389378095),(599,633901471333153050184327495884),(600,27203708975707365537128454),(618,68726255362056),(620,47832447131655),(622,56631425687559),(630,122058542899350),(641,1121531563320582360),(645,122057670140046),(656,563000534513369133),(657,454893802491289620),(662,56631157776406),(663,2662693),(664,1130522268155822230),(665,309519165517929411003717992494),(682,213856219611140),(683,463901000940683289),(684,216055242866692),(686,436871705521209361),(687,213858904293420),(688,222652312633348),(690,224851335888900),(695,51682885427219),(696,62129655570512),(698,3186967),(699,30240126828564),(700,3252503),(701,34088551653395),(708,3318049),(709,3350817),(711,3219749),(713,122060220588186),(714,16949604191293171962596845208933040134),(716,3252519),(717,30829305680793252013326340),(718,216057927548972),(720,217707194990636),(721,9445872508951535780027),(722,222105241501740),(723,224854020571180),(726,222657614962764),(727,217709812637772),(729,3350833),(736,62128917176382),(738,3252549),(739,3318085),(741,3187015),(743,3252551),(745,220458121805900),(746,222657145061452),(747,217709342736460),(748,1787978535861379090),(749,1801489334743490578),(750,218259904036963),(751,224307217989731),(752,216060880781411),(753,222108194734179),(755,3318109),(756,3542202753600629358668),(758,3318111),(760,16174760113),(762,3285359),(763,18135842856281025699545094),(764,32989040254996),(766,68726725288027),(769,139104396026033),(777,454896551270432809),(778,4612194980714644938793),(782,3624206360),(792,108099036849946628),(797,1112515566226948150),(807,68727664648261),(812,8389378110),(815,67077793439806),(816,508966138433347621),(817,62129320009815),(819,34088551882774),(821,1564844),(824,8389509214),(825,463926290647785513),(828,8389509182),(830,68723168157741),(831,3320765255823988736044),(832,77380587606836832323993745),(833,1153060607592603709),(834,123709488152729),(835,6510305342),(836,6308741171),(838,8389492796),(839,53332153090118),(840,33854018585810625662386222),(844,32989040255012),(845,3320765255824324354092),(846,30240126918697),(848,34088551882790),(850,100067437764742),(851,43985163067417),(852,62128917102600),(853,508960088904769561),(854,936845491127328910),(857,68725852823612),(862,77380144848943668265959486),(863,22542136057876),(864,391858252256043033),(865,30238717452295),(866,283758665985802284),(867,30240126844950),(870,2039862),(872,454892702174330905),(873,123616465476733266517180420),(874,62128917086216),(875,26391030841369),(877,495452589698629654),(879,67077793439838),(880,990895283725566097),(882,15053106167432971141196),(883,1085491219885859020),(884,4095641104608263618604),(887,62129655570480),(892,68727060865084),(893,391847256133115929),(897,68725785722932),(900,1085494519158989007),(901,37480279499793302372859936),(905,68727060881502),(906,7382458423),(909,999899734134145169),(913,13503566162689428013134),(914,9076838540037124833391),(916,31131979875570177766735876),(917,33551491960482140067782681),(918,1787959290313760772),(919,26391030824985),(920,8388993063),(921,68726255534157),(922,391843407506776071),(926,549493036447866899),(927,68727060865116),(928,8187682863),(930,2089231806845254059076751080964100),(934,62128917299232),(935,3505273228957730586668),(936,62129789829217),(937,4132331908230449299472),(938,56631157776422),(941,59380540940324),(943,2662705),(945,1002760449472315026431040233493),(947,11732678730510846312494),(949,8389255239),(950,28413077566733106960080900),(951,62126970576913),(953,1121520017039098071),(957,76473782561666368001384636),(961,1121528813736173783),(962,53327991848977),(963,68727060881470),(964,122603130593312),(966,1117020816129425449),(967,1108005919353659542),(968,423386197419933718),(970,563017031214538822),(971,139104396083420),(972,2535603286540910613948541442342918),(973,563017029805056045),(974,140754468831459),(976,436871705521192977),(977,33539064520726),(978,3320801288470640820242),(984,16980517069),(987,454892702778163205),(988,463893304023654407),(989,463901001746030617),(991,56630687506451),(993,37782510954695309593600053),(995,2292159899516661791140634542882820),(996,1153054010859307213),(997,53332421533776),(999,1801492083522560018),(1001,10268876934),(1005,56628540252207),(1008,432396697558696012),(1010,13503521126143398363185),(1011,68725987008574),(1014,463904850171043881),(1015,62129319977008),(1016,37783101318059662709833774),(1017,463901001746030614),(1018,463901001410486280),(1019,68723033874452),(1020,360325355799781397),(1023,2515169837068721618490681435766790),(1025,68725986926624),(1029,56631157776446),(1032,486445391383273513),(1033,4612194981816908029993),(1034,4612109388681822191660),(1035,62128917282903),(1036,60480052510807),(1037,2089231806845364757556692634509333),(1038,563003286044237904),(1039,141302009331852),(1041,68723436593188),(1042,67077122302031),(1043,6912958551),(1044,33853944789819433645621292),(1045,53331481591816),(1046,222657547345936),(1047,43985028849689),(1048,283753167957860360),(1050,68726725271643),(1051,68726724976693),(1055,62129789599789),(1056,30829748429675369062522886),(1057,563017031214809165),(1058,62125561405457),(1059,508963389050380329),(1061,62129319952422),(1062,558479892791279660),(1064,56631426015279),(1066,238713322386694149),(1067,62127776047141),(1068,20771479569277911618675017130491437102),(1070,67076719501380),(1071,30238247649287),(1074,6308716599),(1075,441397847553171506),(1076,990895282047819910),(1078,56630687752217),(1080,6308732987),(1081,309521885379608566890307633196),(1082,1783487578738401321),(1083,139104396026076),(1084,123314603001751481291939888),(1085,37480722248671019093499948),(1086,13503521121195059208270),(1087,495452588557656105),(1089,21442624430087),(1091,1564861),(1092,158880638222340),(1093,1787958190802116614),(1097,1459221260285812740),(1099,67077793480751),(1106,123709689569425),(1111,15101305038),(1115,29140346839060),(1119,140753663434968),(1123,53331011706888),(1124,1842001386330562566),(1125,53330877685777),(1126,463918594938707993),(1127,391843406902665236),(1131,218254735982601),(1132,508967235126427693),(1133,62129319977047),(1140,1153060608063275196),(1144,999912929481638033),(1145,1013423728363749521),(1146,1085491220154384592),(1148,13429734148748914237484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687506,get4 s2687506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa9c426872502c1 0x83c09e81cd03a2 0x130c0b3816b059a 0x102402c83330c8e) (w 0x18409186190eb6 0xa24229837711d2 0x2e43cb854704e6 0x8c2021c49b0a2e)) (q (w 0x29418a404b8586 0xedc30c86210142 0x5a429b805900b6 0x6a43a081b104ca) (w 0x141c13d804b0342 0xf6435f80ca8097 0xe7c31a804b0cb2 0x171c151885c8097))) (q (q (w 0x184c2ff8121006e 0x20dc12d82631046 0xe8c283817703ea 0x4f411640618742) (w 0x2860ba818503e2 0x59401b820d0a39 0x12340d4874106ae 0x18d400680a10d8a)) (q (w 0x3c15140a58a0e 0x1f940d682c706ae 0x16942e285cf0dd2 0x16b42d780a10c1a) (w 0x196433c840d07ae 0xe840258061014a 0x10c32685070746 0x341ac80170936)))) (q (q (q (w 0x5e1cf863509fa 0x8d431a80550859 0x71431085030c8a 0x1b32021c49b09ee) (w 0x84a025c64500aa 0x2860a381f3003e 0xa6412c801f0d31 0x1264050809703be)) (q (w 0x112c11a8635028e 0x714025854d000e 0x10b424d839f06fe 0x99a00fc3590086) (w 0x18642ae86df0372 0xa1c34085050532 0x192413981fb0a4e 0x150c274839f038a))) (q (q (w 0x392021c42d003e 0x191431a88110d06 0x150c1cf8235038a 0x1bba021c043085a) (w 0x12e3f6869b03a6 0x10e32180430c41 0x9f41d187f10095 0xefc32687ed04fe)) (q (w 0x8d431a88470776 0x192421680070c8e 0x28612e82188097 0x7c021804b0c85) (w 0xaac15884b0803f 0x12e14382988087 0x192a052c0190545 0x26c109401f803e))))) (q (q (q (q (w 0x1fca05cc2a3014a 0x8dc13e85a10e5a 0x7cc3ed87ed062e 0x7600e881e8197) (w 0xfc400e82970105 0xdec3b9401d80ca 0x7e00f839f0c96 0x1961be85510249)) (q (w 0x7a041c37d0185 0x9742d0401f80ea 0xca42d7407584b6 0x1b0c0df83e107ca) (w 0x36e39680748187 0x17a078c75302d1 0x1fba07dc28501a2 0xae445740ff83aa))) (q (q (w 0x192a041c6850106 0x7a431e4109885a 0x4be0f48638824b 0x18d43f782910fd9) (w 0x191c2a18273046a 0x1fc20acc649000e 0x20941dd82710356 0x193428387130ae2)) (q (w 0x191c324833102b2 0x68c0b44159800e 0x56432141438286 0x192c00f810906f6) (w 0x1fcc11b80da82c7 0x36e0f985f90fb6 0x4220b2c0ab0fe5 0x566325801f02b2)))) (q (q (q (w 0x56432183cb0c95 0x191c065863482db 0x5b43268007046a 0xa92065c64b0212) (w 0x1fb413d83cd02ca 0x189c31282350c3e 0x5640b180cb000e 0x192c120864b0212)) (q (w 0x16b4192817c8197 0x15431041598776 0x4240b1c18f0c8a 0x32c325844b0936) (w 0x17a0b2c64b0d9a 0x1534003864d0932 0x51c0f982290156 0x36e0c780db031e))) (q (q (w 0x26406180d50fe5 0x18840c780db0136 0x594366849b02c6 0x192c0658109003e) (w 0x63c02a8644803f 0x190a02ac6cd0936 0x7c31080550f06 0x90408480cb0c96)) (q (w 0xb0c140401f8c96 0x19643b6809b0bf2 0x1562e985bb0942 0xf0432c84a10d89) (w 0x141c362865e8187 0x19ac14686e08197 0x58e0a9884c81b7 0x5962f8828f09d9)))))) (q (q (q (q (q (w 0x17da0b6c70b07c1 0x141c1dd82550086 0x5be158833104e2 0x1c323840b0d99) (w 0x7c320842f0212 0x1cac3c8401f8c96 0x242084c3bd0506 0xd421540ed81da)) (q (w 0x1684420833882e7 0xe840cd85d482eb 0x1cfc22a85a50746 0x19020c2c50704b6) (w 0x190c00f800d01da 0x15c049418f8c42 0x24e006864080af 0x19820c9c01f10da))) (q (q (w 0x5404c87450312 0x6260f986990422 0x1c540f9814b024d 0x2e43b741a188fe) (w 0x8e408c884308aa 0x17140d281a10a0e 0x1c542d285890b42 0x222c0f9814b08fe)) (q (w 0x5340f9814b0b42 0x23620a6c47f0e2a 0x6240a681a18306 0x195423f814b0e2a) (w 0x6260c781f30326 0x189446d800d0c45 0x7c0c781890c52 0xb3401680be8313)))) (q (q (q (w 0x1a2446b83bd01be 0x15e4198821103ee 0x4540eb8878805b 0x26446b882b0daa) (w 0x1a1c2e085d5005a 0x169c2af86c50b52 0x12aa016c5a10b4a 0x1164202878503ae)) (q (w 0x17342d58331058e 0x4dc086418f8ab2 0x540c7818c8327 0x63e1088099041e) (w 0xfec26387cb06a1 0xaea0d6c12b0b1a 0x12ac26381d70f96 0x1e1414e84050806))) (q (q (w 0x12436a82cd0066 0x5404c81ad031e 0x143c0fa820f0422 0x14da019c331005a) (w 0x1520c7c485077e 0x205c0c9881d0746 0x143c0c78033077a 0xb52019c331005a)) (q (w 0x542b2818d065e 0x561088099041e 0x12436a840510f5 0x12fc283820f002a) (w 0x8143a883bb077e 0xcc401984870386 0x340f486368067 0x954006c193003e))))) (q (q (q (q (w 0xcc42b820f097e 0x21cc16340338662 0x1b142e786870fce 0x34283825b00ea) (w 0xcc0a98487090a 0x814362400d8662 0xb1a02ac5070cf2 0xefc2d685cb05ca)) (q (w 0x9840e185b50b6e 0xcc40a98193109a 0x343a8816100aa 0x494198803302a6) (w 0x124166400d8312 0xeec00a40338562 0x143c0fa86df104a 0x11fc41f82a1005a))) (q (q (w 0x213200ac3310066 0x20fc00a81610196 0x494198847f0542 0x4ba006c189001a) (w 0x62430e800d0312 0x5627f8106801b 0xfa016c01f001a 0x5c1cd403381a2)) (q (w 0xa9c27f8033076e 0x190400f821b0d56 0xb4006864d026e 0x6000817a802f) (w 0x19641d086c50626 0x117403386d50736 0x141c02d80a70662 0x19fa019c6ab0ed6)))) (q (q (q (w 0xcc1dd83130002 0x141c22e80a70ed6 0x1aac016821b002e 0x19c02d86d50662) (w 0x5400f4001801a 0x60008648802b 0x1b7c1cd850d074d 0x1d4417286ab0556)) (q (w 0x5e02d86d508fe 0x11a40fa81610c25 0xb9400b83bb0cfe 0x1b5423f8751107e) (w 0xaac02d833104e2 0x91c0b740178d56 0x1e1c389817d0d8a 0x117413886ab0f76))) (q (q (w 0x3400080170662 0x59a000c6430c92 0x8342e3856102e6 0x360d5851f0b4a) (w 0x5e0e788310331 0x292000c0010c41 0xee4163882308aa 0xef42e285cf0b4a)) (q (w 0x1d342d785ad0776 0xb628383311006 0xce00180bf029d 0x24405a86c3004d) (w 0x222408c402783e6 0x9543ca869a807f 0x1b0420b84810696 0xab405a86fb0216))))))) (q (q (q (q (q (q (w 0x19e27c863a80ab 0x403ac2490c99 0xec1038174814b 0x141c12a86c30022) (w 0xacc02681188023 0x217c2d281750b12 0x141c01d867d0586 0xd4022882c809b)) (q (w 0x1b1c113859b0162 0x13404d809901aa 0x1160f985070076 0x17e442f825d02e9) (w 0x2fe0f48634809b 0x2fa008c0a50022 0x41ea8011008a 0xbcc1d24011814a))) (q (q (w 0x2b446485e50bbe 0x21a2056c1f30d86 0x9b4014871b04de 0x2b431a80ab08b2) (w 0x29c30c800d073e 0x13e40e3801704aa 0x87c32386450a0e 0x1afc07080970132)) (q (w 0x16c00f83d510aa 0x2b616181e48053 0x89c0748145045d 0x2b404c80d50d8e) (w 0x72056c1f3046e 0x22bc036800b114a 0x23cc08880ef01e6 0x34414285930c32)))) (q (q (q (w 0x191c31a826d03da 0x2b40008067003e 0x16c283801704aa 0x59c10582f2803b) (w 0x179c2158035074a 0x16942e285dd037e 0x3404c805b0b42 0x26402d80a704aa)) (q (w 0x400e8028806b 0x463208011014a 0x68445b82170429 0xa8416282fe803b) (w 0xb0c071814d0d8a 0xa628382550f0e 0x10c17e82930599 0x141c42187130bd2))) (q (q (w 0x26423f823908aa 0xb1422c80e080cf 0x1b1415082ff0562 0x53403386b304b6) (w 0x1e1c014809b0132 0xa628382550e26 0x163c2ba80330255 0x46410985850b06)) (q (w 0xbfc19a84c30562 0x53436282a110a2 0x115428382550f0e 0xb0c014847f0472) (w 0xcd4158803e8067 0x96c36282a105fe 0x26c04c80670d66 0x954014814d0066))))) (q (q (q (q (w 0x2943c387130a0e 0xa6008800107aa 0x1b1200ec47f0039 0xe2400640338586) (w 0xcc04d809900ce 0x1eec2838255002e 0x204c02d87870e26 0x41ea8029014a)) (q (w 0x24408640118022 0x6fa014c011026e 0x1652019c59902a2 0x18fc05784fb03da) (w 0x1afc467804701be 0x4dc323802900b6 0x7c008800107aa 0x14e40b086c48053))) (q (q (w 0x130c25d821102e2 0x21b423f819d003a 0x4400083d50052 0xa604880be803b) (w 0x21d408c88450dad 0x2bc01985870b42 0x284467804701be 0xf54014805b0d7e)) (q (w 0xbfc36240298586 0xab416187870fee 0x400e802900aa 0x4dc326401d8022) (w 0x9e2019c0110053 0xad436d88c901ae 0xcc156847f0cc6 0xce00e809b0022)))) (q (q (q (w 0x175a013c045004d 0x81a01fc17b086a 0x95418780c30166 0x29c01f40458a0e) (w 0x168422d8896808f 0x12446b82070bae 0x11a02ac50704aa 0x11402a80a7032a)) (q (w 0x9e1858507004e 0x1d8c0fa85e305e5 0x26c0068047006a 0x5c12a830b0132) (w 0xd6283805b014e 0x87c22b88350771 0x5c053803508aa 0x26404d802700b6))) (q (q (w 0x41ea830b0a0e 0x6008801d0066 0x209c1ae8293008d 0xab4283830b0cc6) (w 0x26c04c80330002 0x63248011003a 0x19e2008c69d0159 0x7636286590266)) (q (w 0x193c08c832d0591 0x6ac3008262804f 0x233c26c80091192 0x82c0a087988013) (w 0xf0c3978169041a 0x26402d84a10e82 0x1d8c2ff40338a0e 0x7441b826305ce)))))) (q (q (q (q (q (w 0x26c004805b001a 0x3601985070132 0x1354411874f0801 0x80c0068123043e) (w 0x26404d805b0066 0x19fc17f8678801b 0x209c1ae87f70dd2 0xce16182ad018a)) (q (w 0x13140d5852105d5 0xb5c36987e1007e 0xcc2eb82d50136 0xab4062882706ba) (w 0x431040358f7e 0xb0c06081348003 0xfe34e83170aee 0xd3405b830f0755))) (q (q (w 0x1a6422d81210f8e 0x11628381f30d1a 0x112023c20d0261 0xc2c01f80470c2a) (w 0x7c0498642807f 0xb2a023c075008b 0xa6202ac0e1020a 0x154413d81e3037a)) (q (w 0x54014804680cf 0x24c07d80008127 0x1002049c64d0c82 0xa404940a5829e) (w 0x123c1dd82428053 0x141c401809f0e46 0x1f3c169887c8127 0xbd40d2409f8bb2)))) (q (q (q (w 0x24c36186050c0e 0x2b6283803b0cfa 0x219423083890391 0x2be41b81ab04fa) (w 0x18a026c1290099 0x118c34640638f4a 0x4405640b384ba 0x72008c05b0406)) (q (w 0x80c09183a91046 0x4431a40ad80b6 0x11401480010936 0x1cc40b440118c86) (w 0x6aa05bc5070e82 0x80c00e806180c2 0x126c321805b016e 0x4014821b0183))) (q (q (w 0x19aa008c0450022 0x191401c88870082 0x44323855103ce 0x19c33340398002) (w 0x1342d0809b0e5a 0x145c01c83ff015e 0x141c01d867d07aa 0xa4008864703ce)) (q (w 0x460f486350002 0x22c2634015802a 0x6ac13185fb07f6 0x2b400e81f50586) (w 0x16c05b82030a0e 0x4401480010936 0x9a008c0150436 0xf0c34d85890092))))) (q (q (q (q (w 0x2c42b08883048a 0x26418786c7014a 0x2d437d803b0136 0x141c07680910cfa) (w 0xa4000849b0c6a 0xb0c00e40158022 0x7a400a401d8fee 0x126c00480c0802b)) (q (w 0x2dc006801c804f 0x9c1ea800900b6 0x126c0088029002a 0x7cc40d40098002) (w 0x131c1a782ea801b 0x6cc18283f90e66 0x19f4283800d029e 0xbca006c1f30296))) (q (q (w 0x20d41b68671083a 0xaac19685d51052 0xacc3db82cb059e 0x69439680d90232) (w 0x16942d0800d0b12 0x19f40f9814b0586 0x196415880f8801b 0x462d286c50ac2)) (q (w 0xca4401864f0ff1 0xbfc1dd8042802b 0x5424586790ce2 0x18c19e401d8a0e) (w 0x208c41b81ab0742 0x5ec191402783ea 0x1e6c1d080430bae 0x26404d88250166)))) (q (q (q (w 0x9c0088507002a 0x26404d8825003a 0x722008c507002a 0x93c43282e7072a) (w 0x96c41b81ab04fa 0x3404d80990e8a 0x126c0f9814b0cfa 0x402280bf07aa)) (q (w 0x10aa006c0470012 0x158446b82b10056 0x10aa00ac5a10b8e 0x171c2b0801d8562) (w 0x5600a85a4804f 0x202c26281a90101 0xcc1de868f0eaa 0x1d43214029855a))) (q (q (w 0xa601980290073 0x20642968489035d 0x209c3df83bd05de 0xd601a80388067) (w 0x2400680290066 0x68c45b884c801b 0x8dc397821503ea 0x107443340298242)) (q (w 0x84408e8051109a 0x11640fb829b011e 0x50c3dd80df0052 0x19e2014c2b100b6) (w 0x1d4c36281690846 0x1eec01482c30142 0xce02b805b0286 0x1d4c26188710421)))))))) (q (q (q (q (q (q (q (w 0x17da01dc14909ba 0x1cba01dc03b04ee 0x2052020c11d116e 0x1a9c1ed803b0586) (w 0x37c35f80570066 0x16c0a187bb0082 0x84426184dc8067 0x1dc0b4403b8bee)) (q (w 0x131c2c5841f0232 0x17a444983910b92 0x7d41258871046e 0x1afc028884d0912) (w 0x50c01d80330062 0x16c06f80410f76 0xa423d86a705ba 0xb4441488348053))) (q (q (w 0x14e42f68489078a 0x141c2d286c50a76 0xcc01d802904b6 0x37c3dd81430062) (w 0x424d804100b6 0x762014c00d0012 0x52401580b90ebe 0xcac22c80550666)) (q (w 0x10c400a882b03ea 0x8c3dd805b0286 0xae39480f0802b 0x14dc018c7cf098d) (w 0x7640b484230842 0xac417a80050b56 0x50c015850f03ea 0x1602d809b0132)))) (q (q (q (w 0x15542d981d90291 0x184c21585c30b92 0x1435383db10e2 0x5408a802b03ea) (w 0x50c04c809b0022 0x9a002c7bb00b6 0x16c39485a50da2 0xe2008c0990136)) (q (w 0x72002c49b000a 0x17ec2ff85550b8e 0x96c0d5861304c6 0x126c00881f5000a) (w 0x16c0a180990136 0x10ac2118766800b 0x83c2e485b9097e 0x1d6c0c188c905ea))) (q (q (w 0x94c39787b902ce 0x26c0028177023a 0xa402d81430f76 0x600680090002) (w 0xb7417883bd0069 0xab435382fb119a 0x6004800d0002 0xb3c3b5829d0455)) (q (w 0x161998507118e 0x89a000c0010c41 0x7cc13e88230322 0x3140ff82428013) (w 0x3641382ad06ba 0x24c08b80590009 0x16742d285850c0a 0x1609188230d3a))))) (q (q (q (q (w 0x1a1c0e5825106d9 0x1b92008c6790cb2 0xaa40c240158746 0x7628382550c2a) (w 0x211c3f9832710fd 0xa602e8000804f 0x17a013c47f004e 0x406387ed04f6)) (q (w 0xae32380290c9a 0xb641b682db1051 0x169c1e983d1002a 0x209413d827d054a) (w 0x1a7418b87ed0ce6 0x406385070052 0xd646581168067 0x190a019c0330c8d))) (q (q (w 0x1fb413d82a5079a 0xee00080c70052 0xcc01d80650ca5 0x200a019c49b0002) (w 0xdb441488f9006a 0x169c2c485fb002a 0x18433985a50abe 0x406986470046)) (q (w 0x8e014869d062e 0x4019837d0c86 0x1922015c02b0936 0x9e0158647004e) (w 0xfdc03680850499 0x2f4277811108a6 0xedc3a884270c32 0x3fc0aa82f90c8a)))) (q (q (q (w 0x34c324884b08fe 0x1fcc00080c706b2 0x1fb413d81470ce6 0x1b40d340338052) (w 0x44430d88f100de 0x212c27783b702b6 0x9ec01986550ca2 0x13fc0a387ed0ce6)) (q (w 0x31c1be801f0052 0x1b7a019c64d0002 0x141c058802302b2 0x1fb413e83170b4e) (w 0xcc32180290d3a 0x4013837d0c8e 0x13fc014802b03fa 0x322011c635003e))) (q (q (w 0x11cc01040278572 0x49c07280970c8a 0x3341db886502c6 0x1a7413983750036) (w 0x1ec432483310052 0x31c3c7802705b2 0x193401184f90002 0x4f43ce843c8037)) (q (w 0xae424886a108e2 0x17c16c827b0cd6 0x19242a387b10276 0x4063802309f2) (w 0x1f4c0ee807a804f 0x1864010806901ce 0x7c01481c708e6 0x4ec16c82730002)))))) (q (q (q (q (q (w 0xbb4318402186ea 0x148c0b1827d0f46 0x1a7400080d301ca 0x4f4186402b8052) (w 0x19ac28586a10d5a 0xa7c038827b050e 0x71c010861907a6 0x13e4015864507fa)) (q (w 0x6c00080c70046 0x9c17c83310936 0x6e00f80290c9a 0xc465864f0545) (w 0x131c049809f022e 0x17142ee85890c0a 0x16842d2859d02f2 0x40698061000a))) (q (q (w 0x7cc011841b06b2 0x6c28383170d3a 0x540d540038052 0x45c2c2858b0b3a) (w 0x63c322807d005a 0x141c001801d0662 0x34c34e801b062e 0x106c00f80290002)) (q (w 0x20c32140038046 0x18d401180030002 0x15da001c0010466 0x15bc0da86990ffe) (w 0x34c39a83bd10ca 0xa434e81f30002 0x34c00482c2800b 0x1dac3e140098002)))) (q (q (q (w 0x224111820106ce 0x15bc2d082b7037e 0x1a743f383bd0012 0xa40f98735062e) (w 0xb3c24a87528037 0xacc029800f03c2 0x131c15b809d0696 0x16842d385dd0e7a)) (q (w 0x141c34e81f30012 0x34c0148317001a 0xc32040098002 0x190c31a80050007) (w 0x1400d8002800b 0x1d4002c6350c86 0x18d40048002801b 0x14c0f04009801a))) (q (q (w 0x406980bb0e46 0x4e200dc5070052 0x181400d874f053a 0x19cc29188230b3a) (w 0xc39a80090246 0xa434e800d062e 0x1932004c63503e6 0xfa006c3d5047e)) (q (w 0xc00681c108fe 0x18d4004800507aa 0xe014800101a6 0x600182330001) (w 0x407b4003830e 0x260008318800b 0x168a00dc0010475 0x65a00ec00101fa))))) (q (q (q (q (w 0xc200fc0b50212 0x123c30285f50bc2 0x141c0f086790cb2 0x88c1108147027e) (w 0x1afc07080870622 0xe5a010c00100b6 0x155c3fa81430302 0xa8a011c05b028e)) (q (w 0x64327812d0a5e 0x1fd40118077105e 0x141c02d81470aae 0x8e01080198002) (w 0x46c11c8301084d 0x3d40a3855708fe 0x127c11e40278002 0x19e432c81c9106a))) (q (q (w 0x38404383110446 0x16c28380a70d7e 0x193c16f40298002 0x193c417402b8fc2) (w 0xdb40c5803705c2 0xc6015802d8a0e 0x78438183bb0059 0xc2016c00100b6)) (q (w 0x1882018c50700b6 0x82019c001030e 0x86002849b07fe 0x16c00c81e10d21) (w 0xf6432c867104fe 0x19341d183a10042 0x21dc002849b07fe 0xffc0164019873e)))) (q (q (q (w 0x5fa010c0050936 0x151c00e81030096 0x413980250c06 0x7c00c8020803b) (w 0xcc24d801d0c9a 0x3c03c40198c6a 0x40ea87a10aba 0x159402780e2801f)) (q (w 0x9ec06d857b012e 0x33c03681b70532 0x3c30c80a90016 0x404a826b00d6) (w 0x21940e18858803b 0x741ec83dd0cb2 0xe7c1d183a1002a 0x23200ac507031e))) (q (q (w 0x15ec33c80110bb6 0xeec2d685d30d36 0xdb40c5870308b6 0x141c1ac818f002a) (w 0xffc326803d0aa6 0x4324800507aa 0x33c3c483088023 0x5b200ac64907aa)) (q (w 0x2d41de8361061e 0x2a400580150c82 0x34c035800f0c32 0x9cc05185170c92) (w 0x1dec16c400f8002 0x19ac1c2829f0a62 0x33c15f81b7021e 0x2c03680f50276))))))) (q (q (q (q (q (w 0x413980a30152 0x18644238647044a 0xf54007811507b2 0x44324800501a6) (w 0x3e0198019073e 0x33c21d807f0015 0xa9c184815d0156 0x16c1cd86a9076e)) (q (w 0xf5407a8095070a 0x9cc000864901a6 0x4400788170c82 0xcc00c8649000a) (w 0x411d864b0c6a 0x3e000826a8017 0xba008c00101e9 0x417440158002))) (q (q (w 0x6000825e8033 0x124403982bd0639 0x2c321401d879e 0x9600580388043) (w 0x141ac83ff0045 0x372011c0250066 0x2c1ff80310f92 0x16c0f080210aa2)) (q (w 0x191c384826d0066 0x9400283590042 0xe0c45f40238046 0x8c00d855101a6) (w 0x18d432480330042 0x74c0e785a48047 0x360068020804b 0x7f431080270c8d)))) (q (q (q (w 0x8c001849b09fe 0x822013c005001a 0x11f441a849d093e 0x29c33c86590392) (w 0x8740b4402d8a0e 0x16242f08025098e 0x408c838b0b0a 0x14cc13e8507002e)) (q (w 0x29c0f0802d04fa 0x56c02d8029002e 0x441ff80030c42 0x13fc28383590016) (w 0xff420d8005001a 0x6011802709f2 0x6000801b0c95 0x4c005c03d0c95))) (q (q (w 0x6c00080210066 0x1882000c0090c6a 0x40028003002a 0x14b40af400d8c86) (w 0x18d2008c64d016a 0x4600880138012 0xc1de86210c96 0x7c0094015801a)) (q (w 0x6c00680150066 0x5e0008644802b 0x66c37c85fd04e9 0x7e22a8507077a) (w 0xc31083bd0021 0xe00a800d0226 0x5a005c3590015 0xcc28b800b003e))))) (q (q (q (q (w 0x2e00680150006 0x1c1de87130c8d 0x3400a80030016 0x1e03a80038c86) (w 0xf540e4827d05d5 0x55c283819f0006 0x1b9c257400b87f2 0x2c3c6847d070e)) (q (w 0x13fc001841b01d6 0x1b9a000c0010a2e 0xe7c01588f5070e 0x95c21e400b87aa) (w 0x594352828f0202 0xae435e831d0be2 0x11f416c8337003a 0xf540e48679070e))) (q (q (w 0x3c00385070436 0xc2a883cd0f92 0x62c00c400d89f2 0x147c2298461001a) (w 0x4323800b06da 0x78428385510f92 0x1c00283cd00b6 0x4c00180170066)) (q (w 0x6c32586490c82 0xcc01e80128003 0x41ac80070a2e 0x5aa000c01b0c96) (w 0x196400c811f03a6 0xf5402d802b106a 0x11540cd86f90006 0x5c019873f0a0e)))) (w 0x18d40008007000a 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  intro h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3970 u15 15) u42 42) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2687506 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1274 121),Z2548,Z3817⟩,⟨(R Z404 u80 80),(R (R Z1574 u15 15) u32 32),Z2812,(R Z404 u80 80)⟩,⟨(R u79 Z761 79),(R u37 Z1969 37),(R u92 Z3098 92),(R u79 Z761 79)⟩,⟨(R u21 Z1077 21),(R (R Z2271 u100 100) u106 106),Z3446,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1355,Z2610,(R (R Z3929 u42 42) u106 106)⟩,⟨(R u78 Z486 78),(R u36 Z1728 36),Z2869,(R u78 Z486 78)⟩,⟨Z897,(R u36 Z2016 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z897⟩,⟨Z1129,Z2332,Z3521,Z1129⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1439 92) 96),Z2675,(R (R Z4114 u42 42) u106 106)⟩,⟨(R u79 Z539 79),(R (R Z1813 u97 97) u100 100),(R u57 Z2926 57),(R u79 Z539 79)⟩,⟨Z942,Z2053,Z3302,Z942⟩,⟨(R u85 Z1168 85),(R u63 Z2394 63),Z3613,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,(R (R Z1524 u14 14) u32 32),Z2770,Z179⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1908 37),(R u121 Z2942 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z995,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325,Z995⟩,⟨Z1218,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3822⟩,⟨(R u1 Z411 1),(R u79 Z1591 79),(R u63 Z2823 63),(R u1 Z411 1)⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1974 37),(R u57 Z3111 57),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3473,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u78 Z502 78),(R u36 Z1770 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u78 Z502 78)⟩,⟨Z903,(R u36 Z2022 36),Z3208,Z903⟩,⟨(R u21 Z1140 21),Z2358,Z3545,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1452 21),Z2682,(R (R Z4120 u42 42) u106 106)⟩,⟨Z547,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2930 121),Z547⟩,⟨Z946,Z2064,(R u96 Z3306 96),Z946⟩,⟨Z1180,(R u79 Z2412 79),Z3641,Z1180⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1536 78),(R Z2778 u53 53),(R u78 Z288 78)⟩,⟨(R Z613 u80 80),(R u37 Z1914 37),(R u121 Z2973 121),(R Z613 u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2201,Z3372,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),Z2467,Z3752,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2589,Z3854⟩,⟨(R Z429 u137 137),(R u96 (R u92 Z1639 92) 96),Z2838,(R Z429 u137 137)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1987 101),(R u121 Z3137 121),(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3491,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1425 92) 96),Z2639,Z4024⟩,⟨Z520,(R u36 Z1775 36),Z2907,Z520⟩,⟨Z925,(R u36 Z2028 36),(R u63 Z3226 63),Z925⟩,⟨(R u21 Z1144 21),(R u78 Z2370 78),Z3550,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1475 85),(R Z2699 u100 100),Z4133⟩,⟨(R u79 Z557 79),(R u37 Z1875 37),(R u121 Z2934 121),(R u79 Z557 79)⟩,⟨(R Z962 u17 17),(R (R Z2086 u33 33) u42 42),(R u96 Z3310 96),(R Z962 u17 17)⟩,⟨Z1194,(R u79 Z2421 79),Z3649,Z1194⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1541 96),Z2794,(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1936 101),(R u121 Z2979 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u92 Z1033 92),Z2218,Z3415,(R u92 Z1033 92)⟩,⟨Z1235,(R Z2485 u80 80),Z3765,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1339,Z2593,(R (R Z3907 u42 42) u106 106)⟩,⟨Z462,(R u96 (R Z1656 u80 80) 96),(R (R Z2858 u117 117) u127 127),Z462⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1999 101),Z3166,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3501,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1432 92) 96),Z2644,Z4056⟩,⟨Z532,Z1808,Z2911,Z532⟩,⟨(R Z930 u81 81),Z2046,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1158 85),Z2383,Z3608,(R u85 Z1158 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1500,Z2766,(R u36 Z160 36)⟩,⟨Z570,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2938 121),Z570⟩,⟨(R Z983 u81 81),Z2170,Z3319,(R Z983 u81 81)⟩,⟨(R Z1206 u32 32),Z2439,Z3666,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z375 u136 136),(R u78 Z1546 78),(R Z2803 u117 117),(R Z375 u136 136)⟩,⟨(R (R u78 Z719 78) u80 80),Z1958,(R u121 Z3039 121),(R (R u78 Z719 78) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2222,Z3425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1248 57),(R u57 Z2490 57),Z3774,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1277 121),Z2551,Z3818⟩,⟨(R Z405 u80 80),(R u96 (R u79 Z1582 79) 96),Z2813,(R Z405 u80 80)⟩,⟨(R u79 Z764 79),(R u37 Z1970 37),Z3099,(R u79 Z764 79)⟩,⟨(R u21 Z1078 21),(R (R Z2273 u100 100) u106 106),Z3469,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1358,Z2613,Z3930⟩,⟨(R u78 Z491 78),(R (R Z1737 u33 33) u42 42),Z2875,(R u78 Z491 78)⟩,⟨Z898,(R u36 Z2017 36),Z3205,Z898⟩,⟨(R u21 Z1130 21),Z2343,Z3522,(R u21 Z1130 21)⟩⟩,⟨⟨Z141,(R u92 Z1444 92),Z2677,(R (R Z4115 u42 42) u106 106)⟩,⟨Z542,(R (R Z1814 u97 97) u100 100),(R u57 Z2927 57),Z542⟩,⟨Z943,Z2057,(R u96 Z3303 96),Z943⟩,⟨(R u85 Z1169 85),(R u63 Z2399 63),Z3632,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z1526 u14 14) u32 32),Z2771,(R (R Z272 u5 5) u14 14)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1910 37),(R u121 Z2943 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1001,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326,Z1001⟩,⟨(R u96 Z1219 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1296,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u1 Z415 1),(R u79 Z1596 79),(R u63 Z2824 63),(R u1 Z415 1)⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1983 u167 167),(R u57 Z3112 57),(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3475,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4017⟩,⟨Z512,(R u36 Z1771 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z512⟩,⟨(R Z906 u17 17),(R u36 Z2023 36),Z3209,(R Z906 u17 17)⟩,⟨(R u21 Z1141 21),(R u78 Z2359 78),Z3546,(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1456 21),Z2684,(R (R Z4121 u42 42) u106 106)⟩,⟨(R u79 Z550 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2931 121),(R u79 Z550 79)⟩,⟨Z954,(R u57 Z2076 57),Z3307,Z954⟩,⟨Z1182,Z2413,Z3642,Z1182⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u96 (R u78 Z1538 78) 96),Z2790,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1932 101),(R u121 Z2974 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2205,Z3376,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1226 96),Z2478,Z3753,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2590,Z3866⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1643 92) 96),Z2839,(R u65 Z443 65)⟩,⟨(R u79 Z776 79),(R u101 Z1988 101),(R u121 Z3138 121),(R u79 Z776 79)⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3495,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1426 92) 96),Z2641,(R (R Z4039 u42 42) u106 106)⟩,⟨Z521,Z1782,Z2908,Z521⟩,⟨Z926,(R u36 Z2029 36),(R u63 Z3227 63),Z926⟩,⟨(R Z1154 u151 151),(R u78 Z2371 78),Z3551,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1490 85),Z2753,Z4134⟩,⟨Z565,(R u37 Z1879 37),(R u121 Z2935 121),Z565⟩,⟨Z969,(R u121 Z2102 121),(R Z3311 u127 127),Z969⟩,⟨Z1195,(R u79 Z2426 79),Z3661,Z1195⟩⟩,⟨⟨(R u79 Z344 79),(R u96 (R u78 Z1542 78) 96),Z2796,(R u79 Z344 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1937 101),(R u121 Z2981 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u92 Z1035 92),Z2219,Z3417,(R u92 Z1035 92)⟩,⟨(R u57 Z1239 57),(R Z2486 u80 80),Z3767,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1341,Z2594,Z3909⟩,⟨Z473,Z1712,Z2859,Z473⟩,⟨Z883,(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z883⟩,⟨(R u85 Z1111 85),(R u101 Z2322 101),Z3505,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u92 Z1433 92) 96),Z2645,Z4058⟩,⟨(R Z533 u15 15),Z1809,(R u57 Z2923 57),(R Z533 u15 15)⟩,⟨(R Z932 u81 81),Z2047,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1159 85),(R u63 Z2385 63),Z3610,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1507,Z2767,(R u36 Z161 36)⟩,⟨Z576,Z1905,(R u121 Z2939 121),Z576⟩,⟨Z989,Z2181,Z3321,Z989⟩,⟨(R u96 Z1213 96),Z2444,Z3668,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z400 u80 80),Z1553,(R Z2804 u117 117),(R Z400 u80 80)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1959 37),(R u121 Z3040 121),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1060 85),Z2255,Z3427,(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3810,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1280 121),Z2560,Z3820⟩,⟨Z406,(R u96 (R u79 Z1585 79) 96),(R u63 Z2814 63),Z406⟩,⟨(R u79 Z766 79),(R u37 Z1971 37),Z3105,(R u79 Z766 79)⟩,⟨(R u21 Z1080 21),(R (R Z2275 u100 100) u106 106),Z3470,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩,⟨(R u78 Z496 78),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u78 Z496 78)⟩,⟨Z899,Z2019,Z3206,Z899⟩,⟨(R u21 Z1131 21),(R (R Z2351 u14 14) u42 42),Z3524,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1447,Z2678,(R (R Z4116 u42 42) u106 106)⟩,⟨(R u79 Z543 79),(R u36 Z1825 36),(R u57 Z2928 57),(R u79 Z543 79)⟩,⟨Z944,(R Z2058 u100 100),Z3304,Z944⟩,⟨(R u85 Z1170 85),(R Z2404 u15 15),Z3635,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u78 Z1529 78) 96),(R Z2776 u53 53),(R u78 Z284 78)⟩,⟨(R u92 Z601 92),(R u37 Z1911 37),(R u121 Z2944 121),(R u92 Z601 92)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1222 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z35,Z1305,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3824⟩,⟨(R u1 Z417 1),(R u96 (R u92 Z1633 92) 96),(R u63 Z2826 63),(R u1 Z417 1)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3488,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1393,Z2630,Z4018⟩,⟨Z515,(R u36 Z1773 36),Z2889,Z515⟩,⟨(R Z908 u17 17),(R u36 Z2024 36),Z3210,(R Z908 u17 17)⟩,⟨(R u21 Z1142 21),(R u78 Z2365 78),Z3547,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1458 21),(R Z2697 u100 100),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u79 Z551 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2932 121),(R u79 Z551 79)⟩,⟨Z956,(R u57 Z2080 57),(R u96 Z3308 96),Z956⟩,⟨Z1188,(R u79 Z2415 79),Z3644,Z1188⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1539 96),Z2792,(R u79 Z331 79)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1933 101),(R u121 Z2976 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u92 Z1020 92),Z2211,Z3384,(R u92 Z1020 92)⟩,⟨Z1227,(R Z2483 u80 80),Z3755,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2591,Z3868⟩,⟨Z455,(R u96 (R u92 Z1645 92) 96),Z2851,Z455⟩,⟨Z795,(R u101 Z1996 101),(R (R Z3155 u117 117) u127 127),Z795⟩,⟨(R u85 Z1108 85),(R u37 Z2291 37),Z3498,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1427 92) 96),Z2642,(R (R Z4054 u42 42) u106 106)⟩,⟨Z522,Z1785,Z2909,Z522⟩,⟨Z927,(R u36 Z2030 36),(R u63 Z3231 63),Z927⟩,⟨(R u85 Z1156 85),(R u78 Z2375 78),Z3598,(R u85 Z1156 85)⟩⟩,⟨⟨Z158,(R u85 Z1493 85),Z2764,Z4137⟩,⟨Z566,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2936 121),Z566⟩,⟨Z972,(R u121 Z2106 121),Z3317,Z972⟩,⟨Z1201,Z2435,Z3663,Z1201⟩⟩,⟨⟨(R u79 Z346 79),Z1544,Z2797,(R u79 Z346 79)⟩,⟨(R u78 Z651 78),(R u101 Z1938 101),(R u121 Z3027 121),(R u78 Z651 78)⟩,⟨Z1038,Z2220,Z3422,Z1038⟩,⟨(R u57 Z1242 57),(R Z2487 u80 80),Z3769,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1352,Z2606,Z3922⟩,⟨(R (R Z481 u14 14) u42 42),(R u36 Z1724 36),Z2862,(R (R Z481 u14 14) u42 42)⟩,⟨Z894,Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190),Z894⟩,⟨(R u85 Z1112 85),Z2325,Z3517,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1437 92) 96),Z2646,Z4061⟩,⟨(R Z534 u15 15),Z1810,(R u57 Z2924 57),(R Z534 u15 15)⟩,⟨Z936,Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z936⟩,⟨(R u85 Z1166 85),(R u63 Z2388 63),Z3611,(R u85 Z1166 85)⟩⟩,⟨⟨Z172,Z1518,Z2768,Z172⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u121 Z2940 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z990,Z2183,Z3322,Z990⟩,⟨(R u96 Z1216 96),Z2450,Z3670,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u63 Z1566 63),Z2806,(R Z401 u80 80)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1960 37),(R u121 Z3041 121),(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1066 85),Z2256,Z3428,(R u85 Z1066 85)⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3811,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1282 u81 81),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨(R u1 Z408 1),(R u96 (R u79 Z1587 79) 96),(R u63 Z2815 63),(R u1 Z408 1)⟩,⟨(R u79 Z770 79),(R u37 Z1972 37),(R u63 (R u57 Z3106 57) 63),(R u79 Z770 79)⟩,⟨(R u21 Z1081 21),Z2276,Z3471,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3933⟩,⟨(R u78 Z497 78),Z1765,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u78 Z497 78)⟩,⟨Z901,Z2020,Z3207,Z901⟩,⟨(R u21 Z1133 21),(R (R Z2354 u14 14) u42 42),Z3525,(R u21 Z1133 21)⟩⟩,⟨⟨Z149,(R u21 Z1449 21),Z2680,(R (R Z4117 u42 42) u106 106)⟩,⟨(R u79 Z545 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z545 79)⟩,⟨Z945,(R Z2060 u100 100),(R u96 Z3305 96),Z945⟩,⟨(R u85 Z1171 85),Z2409,Z3639,(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1533,(R Z2777 u53 53),(R u78 Z287 78)⟩,⟨Z606,(R u37 Z1913 37),(R u121 Z2945 121),Z606⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),Z2466,Z3747,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2588,Z3825⟩,⟨(R u1 Z421 1),(R u96 (R u92 Z1637 92) 96),(R Z2829 u53 53),(R u1 Z421 1)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1104 85),(R u37 Z2285 37),Z3489,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 (R u92 Z1421 92) 96),Z2636,(R (R Z4023 u42 42) u106 106)⟩,⟨Z516,(R u36 Z1774 36),Z2906,Z516⟩,⟨Z922,Z2025,(R u63 Z3225 63),Z922⟩,⟨(R u21 Z1143 21),Z2369,Z3548,(R u21 Z1143 21)⟩⟩,⟨⟨Z155,(R Z1470 u157 157),(R Z2698 u100 100),Z4129⟩,⟨(R u79 Z556 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2933 121),(R u79 Z556 79)⟩,⟨(R Z959 u17 17),(R u57 Z2083 57),(R u96 Z3309 96),(R Z959 u17 17)⟩,⟨Z1189,(R u79 Z2417 79),Z3645,Z1189⟩⟩,⟨⟨(R u79 Z334 79),(R u96 (R u78 Z1540 78) 96),Z2793,(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1934 101),(R u121 Z2977 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u92 Z1029 92),Z2217,Z3412,(R u92 Z1029 92)⟩,⟨(R u96 Z1228 96),(R Z2484 u80 80),Z3756,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1325 92),Z2592,Z3902⟩,⟨Z459,(R u96 (R u92 Z1650 92) 96),(R (R Z2856 u117 117) u127 127),Z459⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1997 101),Z3158,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1109 85),(R Z2299 u173 173),Z3500,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1431 92) 96),Z2643,Z4055⟩,⟨Z528,(R Z1791 u33 33),Z2910,Z528⟩,⟨Z929,Z2045,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z929⟩,⟨(R u85 Z1157 85),Z2382,Z3603,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1496,Z2765,(R u36 Z159 36)⟩,⟨Z567,(R u101 Z1889 101),(R u121 Z2937 121),Z567⟩,⟨Z981,(R u121 Z2109 121),Z3318,Z981⟩,⟨(R Z1203 u32 32),Z2437,Z3665,(R Z1203 u32 32)⟩⟩,⟨⟨Z373,(R u78 Z1545 78),(R Z2802 u117 117),Z373⟩,⟨(R u78 Z702 78),(R u101 Z1941 101),(R u121 Z3028 121),(R u78 Z702 78)⟩,⟨(R u21 Z1046 21),Z2221,Z3424,(R u21 Z1046 21)⟩,⟨(R u57 Z1245 57),Z2488,Z3773,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1353,Z2607,Z3924⟩,⟨(R (R Z484 u14 14) u42 42),(R u36 Z1725 36),Z2863,(R (R Z484 u14 14) u42 42)⟩,⟨Z896,Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),Z896⟩,⟨Z1128,Z2329,Z3519,Z1128⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1438 92) 96),Z2674,Z4063⟩,⟨(R Z538 u15 15),Z1811,(R u57 Z2925 57),(R Z538 u15 15)⟩,⟨Z941,Z2052,Z3301,Z941⟩,⟨(R u85 Z1167 85),(R u63 Z2390 63),Z3612,(R u85 Z1167 85)⟩⟩,⟨⟨Z173,(R (R Z1521 u14 14) u32 32),Z2769,Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u121 Z2941 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z992,Z2185,Z3323,Z992⟩,⟨(R u96 Z1217 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3697,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u63 Z1571 63),(R u63 Z2811 63),(R Z403 u80 80)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1961 37),Z3052,(R (R u78 Z723 78) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2259,Z3443,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1271 121),Z2541,Z3816,(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
