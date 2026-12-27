import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136010772) (lf 1892455) (lf 3408225)) (node (lf 7674638256168252833928) (lf 2621488) (lf 7449976913) (lf 98965710602256)) (node (lf 417827) (lf 5436465223) (lf 139105067180253) (lf 14362632278)) (node (lf 1532077) (lf 14967087323) (lf 3211559) (lf 126458870415456))) (node (node (lf 4630683653) (lf 20804157478) (lf 9076870067985174806694) (lf 3359079)) (node (lf 83418980840616371454885892) (lf 125907840311429) (lf 2056439) (lf 10201235480)) (node (lf 99517413531813) (lf 1712209) (lf 141304358887615) (lf 11274977320)) (node (lf 15906250925) (lf 53332690001951) (lf 3391797) (lf 139653412798566))) (node (node (lf 13355786375) (lf 4094124085) (lf 1925347) (lf 3506545)) (node (lf 18790686740) (lf 5436399625) (lf 2039929) (lf 117658213859356)) (node (lf 88859811084653856798556166) (lf 5704933395) (lf 3227907) (lf 12080472116)) (node (lf 11745419407) (lf 1843297) (lf 3473729) (lf 11745419407))) (node (node (lf 92919001325703) (lf 139100906021045) (lf 1957999) (lf 3391869)) (node (lf 33537051025429) (lf 1925339) (lf 8523833403) (lf 15033171998)) (node (lf 92919941079177) (lf 188022327492678) (lf 3178773) (lf 15301640276)) (node (lf 97318457409704) (lf 15504023779) (lf 3342667) (lf 97318457409704)))) (node (node (node (lf 1204357) (lf 103916265447589) (lf 1612345298024710182) (lf 3514795)) (node (lf 46730922074131) (lf 1728707) (lf 202317522370608) (lf 123154966773776)) (node (lf 1466531) (lf 7449731143) (lf 1153060609606910140) (lf 15302156388)) (node (lf 1925295) (lf 139103053766813) (lf 3408169) (lf 138553498501216))) (node (node (lf 13221568645) (lf 136901614182553) (lf 136904835899561) (lf 3506535)) (node (lf 99516071190661) (lf 6912860231) (lf 2056403) (lf 126454038577176)) (node (lf 125905424130181) (lf 663629) (lf 9445881518900173848766) (lf 126455112319016)) (node (lf 15906349229) (lf 69825364451415) (lf 3522869) (lf 16913358972))) (node (node (lf 1140924423) (lf 68723570860061) (lf 7315693645) (lf 3539315)) (node (lf 10805780629) (lf 180325276237832) (lf 3080313) (lf 10469859356)) (node (lf 127005338427527) (lf 14430134419) (lf 3326211) (lf 139650057355316)) (node (lf 1450033) (lf 193520556818512) (lf 3211591) (lf 1450033))) (node (node (lf 756688309476966532) (lf 139100905971869) (lf 8523735119) (lf 3506557)) (node (lf 8117288054694580748428) (lf 7315497029) (lf 17114816731) (lf 1925150)) (node (lf 128104447385737) (lf 14967038151) (lf 3408153) (lf 16643981396)) (node (lf 434227) (lf 55531981545509) (lf 3424597) (lf 434227)))) (node (node (node (lf 1335431) (lf 846777897163571348) (lf 131407143526567) (lf 3309923)) (node (lf 29139004497941) (lf 6778626117) (lf 202317387923504) (lf 139647641436176)) (node (lf 55528357437477) (lf 100949364644900102929432590) (lf 2089087) (lf 1925283)) (node (lf 3288703013) (lf 139103053652125) (lf 3522857) (lf 15772450916))) (node (node (lf 13221666949) (lf 4094124059) (lf 136355080077480) (lf 3342701)) (node (lf 118207768879239) (lf 6912794631) (lf 1728691) (lf 138548666662936)) (node (lf 8412490009117514285188) (lf 663569) (lf 141304358969569) (lf 138549740404776)) (node (lf 3288719399) (lf 52232641437727) (lf 3473719) (lf 139654620758136))) (node (node (lf 22541666164741) (lf 4094009373) (lf 68726792429645) (lf 3424633)) (node (lf 12416393353) (lf 1695949) (lf 17249018041) (lf 139648446742556)) (node (lf 26940786663461) (lf 186922681647172) (lf 3482023) (lf 15302418532)) (node (lf 3288703017) (lf 15101321425) (lf 3424585) (lf 3288703017))) (node (node (lf 918828891648401540) (lf 1135011022429847708) (lf 110621361574202983892762670) (lf 3408255)) (node (lf 157236471259150) (lf 15906513101) (lf 2072701) (lf 11274616867)) (node (lf 8560081976655523119240) (lf 15101255833) (lf 3522841) (lf 125358687682646)) (node (lf 12148170899) (lf 1603336999258325028) (lf 3359063) (lf 12148170899)))) (node (node (node (lf 873787397950718084) (lf 20804157478) (lf 9076870068535266394278) (lf 3424613)) (node (lf 46731190509573) (lf 6778560517) (lf 811091) (lf 10939990040)) (node (lf 55528894275589) (lf 16040714439) (lf 210015244632158) (lf 16912769148)) (node (lf 7315234853) (lf 69825498701915) (lf 3260715) (lf 15435915366))) (node (node (lf 4764803079) (lf 12819325107) (lf 876643) (lf 3408241)) (node (lf 117657878806662) (lf 127008023044231) (lf 16712130775) (lf 92369446043676)) (node (lf 6912548903) (lf 123159329751244) (lf 141304157634784) (lf 117659824472116)) (node (lf 12819243183) (lf 140202833862871) (lf 3350935) (lf 12819243183))) (node (node (lf 2751602697) (lf 68723570810909) (lf 130307497500845) (lf 3539321)) (node (lf 102814874558611) (lf 1695939) (lf 8523849851) (lf 12080021534)) (node (lf 1333091880732508168) (lf 1761367) (lf 3178761) (lf 16913031292)) (node (lf 401449) (lf 9445746397716005126304) (lf 3162443) (lf 401449))) (node (node (lf 10035389090457605734408) (lf 21475328048) (lf 140203773255855) (lf 3539327)) (node (lf 123156108116120) (lf 15906611405) (lf 208915598884924) (lf 1597603)) (node (lf 385069) (lf 16644751512) (lf 3195173) (lf 136353804124246)) (node (lf 33538661720085) (lf 1062977070778040484) (lf 3490135) (lf 33538661720085))))) (node (node (node (node (lf 155655) (lf 101716973740197) (lf 61029808136231) (lf 3440993)) (node (lf 12013756563) (lf 21475328048) (lf 7449976881) (lf 13087408144)) (node (lf 811043) (lf 6376005711) (lf 141304224653533) (lf 15033172003)) (node (lf 1925293) (lf 14832853203) (lf 3227943) (lf 15033262176))) (node (node (lf 4630814725) (lf 101716973658265) (lf 136904835916005) (lf 3408231)) (node (lf 99516071190675) (lf 112163408068740) (lf 2023651) (lf 117657945423896)) (node (lf 125905692598437) (lf 6510223439) (lf 9445881521099734106334) (lf 117659019165736)) (node (lf 12684992677) (lf 69825498701903) (lf 3424565) (lf 16643981419))) (node (node (lf 11208351879) (lf 4094124061) (lf 2056427) (lf 3539313)) (node (lf 153933305774088) (lf 180325276237892) (lf 3080313) (lf 123155772080156)) (node (lf 96218610196615) (lf 6107619411) (lf 3252619) (lf 15772057652)) (node (lf 16040452263) (lf 193520556818512) (lf 3506497) (lf 16040452263))) (node (node (lf 92918464454789) (lf 139100906021021) (lf 8523735143) (lf 3416479)) (node (lf 1279055281468424212) (lf 1053962173398220994) (lf 17114833147) (lf 15301640222)) (node (lf 101716705222823) (lf 188022797295686) (lf 3277077) (lf 15435874388)) (node (lf 97318457409680) (lf 8634112179769926238370) (lf 3359055) (lf 97318457409680)))) (node (node (node (lf 1335429) (lf 101716973625493) (lf 1612349146650951718) (lf 3539297)) (node (lf 46731190509587) (lf 1859779) (lf 1657385143260282928) (lf 125353990062096)) (node (lf 1859747) (lf 5302181903) (lf 1153060609606779068) (lf 15435874339)) (node (lf 1532067) (lf 139103322218701) (lf 3424553) (lf 139653010145376))) (node (node (lf 11074117765) (lf 101716906541208) (lf 136355080093924) (lf 3539303)) (node (lf 99516339626117) (lf 5302181895) (lf 2056371) (lf 10201423896)) (node (lf 125906229502117) (lf 6510223437) (lf 9408965512754617893054) (lf 11275165736)) (node (lf 15906218125) (lf 52232909938719) (lf 3359031) (lf 17046683755))) (node (node (lf 1677795335) (lf 4094074925) (lf 7315693613) (lf 3252619)) (node (lf 10268876937) (lf 180325276221448) (lf 3080313) (lf 15771861020)) (node (lf 783718705347707014) (lf 14698569875) (lf 3350935) (lf 1597524)) (node (lf 3288719401) (lf 193520556818512) (lf 3342663) (lf 3288719401))) (node (node (lf 1155085) (lf 139100905906333) (lf 8523735087) (lf 3539325)) (node (lf 8117414155484147122316) (lf 7315496973) (lf 17114816699) (lf 16643981342)) (node (lf 128105521225897) (lf 16577650887) (lf 3424537) (lf 16912449620)) (node (lf 483379) (lf 59930162274341) (lf 3473749) (lf 483379)))) (node (node (node (lf 1597575) (lf 828761849185206420) (lf 127008828350631) (lf 3342691)) (node (lf 46731190542357) (lf 5167947781) (lf 1007715) (lf 85772107743256)) (node (lf 55528894308389) (lf 14027448519) (lf 1720444884832075870) (lf 16643981347)) (node (lf 4094042157) (lf 1008927827197264028) (lf 3162411) (lf 136354743648356))) (node (node (lf 13221798021) (lf 12819341499) (lf 1925227) (lf 3285391)) (node (lf 83573018345606) (lf 56630687883271) (lf 1126035161941164210) (lf 139648178307096)) (node (lf 1368103) (lf 6510223377) (lf 141304224751841) (lf 139649252048936)) (node (lf 7449485359) (lf 69825364418591) (lf 3506487) (lf 139654889193596))) (node (node (lf 1677795333) (lf 8389107757) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 6789122479188201341064) (lf 1679555) (lf 16712016057) (lf 286750)) (node (lf 22542605918217) (lf 186922681647124) (lf 3514795) (lf 15436636262)) (node (lf 3288703017) (lf 17248821469) (lf 3457353) (lf 3288703017))) (node (node (lf 918828892453707908) (lf 12819316910) (lf 140203773452495) (lf 3441023)) (node (lf 88521223381137) (lf 14832738501) (lf 68727732019261) (lf 11275624488)) (node (lf 8560118005452542083208) (lf 16711868569) (lf 3522845) (lf 126458199326806)) (node (lf 12550824083) (lf 1603340847750348836) (lf 3408215) (lf 12550824083)))) (node (node (node (lf 1409359877) (lf 2539570) (lf 8781695141208057757862) (lf 3457381)) (node (lf 46732801187861) (lf 55531042086981) (lf 811059) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 13893165199) (lf 141304358985967) (lf 17046986878)) (node (lf 7315365933) (lf 53332690034719) (lf 3309867) (lf 15772467302))) (node (node (lf 4765048839) (lf 12550824091) (lf 1007723) (lf 3441009)) (node (lf 1253401) (lf 963883583311200390) (lf 17114783975) (lf 98966515908636)) (node (lf 3154436103) (lf 1728595) (lf 3162371) (lf 123157382692916)) (node (lf 11879702671) (lf 140202833862863) (lf 3375425) (lf 11879702671))) (node (node (lf 2751668233) (lf 68723570745373) (lf 139104127393965) (lf 3187075)) (node (lf 120407060603027) (lf 1794255) (lf 8389615707) (lf 1597470)) (node (lf 1333091880732491784) (lf 52232641470535) (lf 3211529) (lf 17047249022)) (node (lf 401425) (lf 1859683) (lf 3195211) (lf 401425))) (node (node (lf 7674566190327676371080) (lf 21475328048) (lf 1144045712696983726) (lf 83572547584016)) (node (lf 123156108116112) (lf 14832738445) (lf 208915598770236) (lf 688163)) (node (lf 10994736881380318609442) (lf 16644833432) (lf 3227941) (lf 138552827412566)) (node (lf 1387141674136125476) (lf 1044961022799544484) (lf 3539287) (lf 1387141674136125476))))) (node (node (node (node (lf 1161947396767268868) (lf 103915996995733) (lf 1612349146651181126) (lf 3473761)) (node (lf 1220629) (lf 1614019) (lf 7449747505) (lf 9664364560)) (node (lf 1351843) (lf 7449747535) (lf 141304224653501) (lf 15033720928)) (node (lf 1433763) (lf 9224371956933029675162) (lf 3309863) (lf 15772418144))) (node (node (lf 10000343173) (lf 136901614280873) (lf 128108608659625) (lf 3424615)) (node (lf 99516339626131) (lf 1630279) (lf 2023603) (lf 123155503644696)) (node (lf 99517145063557) (lf 663631) (lf 9445881521099734106302) (lf 123156577386536)) (node (lf 11611185293) (lf 53332689936415) (lf 3473717) (lf 16644923512))) (node (node (lf 13356032135) (lf 8389107771) (lf 1941613) (lf 3359091)) (node (lf 18790686728) (lf 1477224662940811272) (lf 3080313) (lf 125354795368476)) (node (lf 127005338443943) (lf 5839151123) (lf 3260675) (lf 136351522422836)) (node (lf 12819226767) (lf 193520556818512) (lf 3522881) (lf 12819226767))) (node (node (lf 92919001325701) (lf 103915996946589) (lf 7449927759) (lf 3441021)) (node (lf 1279055281468375052) (lf 5436448837) (lf 16980599003) (lf 15435874334)) (node (lf 101716168335497) (lf 14967038163) (lf 3326229) (lf 876628)) (node (lf 97318457376912) (lf 1876069) (lf 3375445) (lf 97318457376912)))) (node (node (node (lf 1597573) (lf 103915996881045) (lf 128108608413863) (lf 3195235)) (node (lf 46732801122323) (lf 1613893) (lf 1657385143260282928) (lf 136349106503696)) (node (lf 1351717) (lf 7449862223) (lf 1139548160517701820) (lf 15436374118)) (node (lf 1925307) (lf 123709890863261) (lf 3457321) (lf 126459138850916))) (node (node (lf 13221601413) (lf 136351858458776) (lf 128108541542568) (lf 3244397)) (node (lf 702645114753925252) (lf 6912925767) (lf 1859795) (lf 15771828248)) (node (lf 125906229436549) (lf 794705) (lf 141304359002361) (lf 15771959336)) (node (lf 8707709976289488437388) (lf 69825364451359) (lf 3408183) (lf 17047576702))) (node (node (lf 2751537159) (lf 4094074909) (lf 8389501005) (lf 3375481)) (node (lf 12416393365) (lf 647245) (lf 141303956299961) (lf 136349911810076)) (node (lf 1035923583015338118) (lf 981902380672499858) (lf 3416479) (lf 14362894422)) (node (lf 3288719401) (lf 23623114832) (lf 3375433) (lf 3288719401))) (node (node (lf 95118293082253) (lf 851282596235411612) (lf 69826438291535) (lf 3359103)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 16846119099) (lf 16912449566)) (node (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3473689) (lf 17046683732)) (node (lf 417811) (lf 1603340847750594628) (lf 3490133) (lf 417811)))) (node (node (node (lf 1335443) (lf 846776247694688404) (lf 131407143297191) (lf 3375461)) (node (lf 46730922074117) (lf 6778691653) (lf 1007699) (lf 10200793112)) (node (lf 55528088969221) (lf 16040730831) (lf 210015244730478) (lf 16644333688)) (node (lf 7315267629) (lf 1826911) (lf 3195179) (lf 138553766936676))) (node (node (lf 1105927) (lf 12685107355) (lf 893035) (lf 3342703)) (node (lf 117657945956498) (lf 12027736550504854511622) (lf 17114800375) (lf 10469228572)) (node (lf 3154452519) (lf 123709085573265) (lf 141304291885280) (lf 13087703092)) (node (lf 7449468967) (lf 69825364353055) (lf 3522871) (lf 7449468967))) (node (node (lf 2751537157) (lf 8389107741) (lf 139104127590605) (lf 3473785)) (node (lf 32437673631771) (lf 1794253) (lf 1153058410315186360) (lf 1335326)) (node (lf 1333091880732508196) (lf 1531270608053633044) (lf 3547567) (lf 1597547)) (node (lf 401453) (lf 15101206689) (lf 3490121) (lf 401453))) (node (node (lf 1171471) (lf 17047216314) (lf 140203773452463) (lf 3473791)) (node (lf 123705863938201) (lf 15906480325) (lf 208915598884972) (lf 12080021539)) (node (lf 8560118009301034123400) (lf 16711950489) (lf 3522847) (lf 14362173526)) (node (lf 837768498751226002) (lf 130307766132901) (lf 3424599) (lf 837768498751226002)))) (node (node (node (lf 2483101701) (lf 20804157478) (lf 9076843046387410583718) (lf 3506533)) (node (lf 46732801122309) (lf 46734412128261) (lf 679987) (lf 98966247473176)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 141304358953199) (lf 98967321215016)) (node (lf 11879686309) (lf 53332690001999) (lf 3326251) (lf 136354877866086))) (node (node (lf 10134560903) (lf 16845856923) (lf 1941739) (lf 3457393)) (node (lf 153933305774088) (lf 5436399685) (lf 17114783959) (lf 13087506460)) (node (lf 6912598055) (lf 5839167571) (lf 3187075) (lf 125356405981236)) (node (lf 16040468655) (lf 140202699612375) (lf 3408193) (lf 16040468655))) (node (node (lf 79790579942186610048679940) (lf 95509714816837451367415836) (lf 1067481769849749676) (lf 3219847)) (node (lf 119859250946194) (lf 1925327) (lf 8389615675) (lf 688158)) (node (lf 97318121824421) (lf 1540282755446358086) (lf 3326217) (lf 14362001492)) (node (lf 97318524493969) (lf 6913040483) (lf 3244363) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 2621500) (lf 1076488969238724782) (lf 10939924496)) (node (lf 303139) (lf 15906480269) (lf 141304224768237) (lf 1335380)) (node (lf 1433773) (lf 1794139) (lf 3309861) (lf 139652339056726)) (node (lf 1387141674136125460) (lf 1062975421309026468) (lf 3318163) (lf 1387141674136125460))))) (node (node (node (node (lf 1106053) (lf 99517816152213) (lf 1612349146651181094) (lf 3490145)) (node (lf 15944596496403) (lf 1630403) (lf 202317522370640) (lf 117657408552976)) (node (lf 1368227) (lf 6375989319) (lf 1153060609606910172) (lf 15301640227)) (node (lf 1532079) (lf 139103322218715) (lf 3375401) (lf 136354475212896))) (node (node (lf 11074084997) (lf 136901614280857) (lf 136904835915945) (lf 3457383)) (node (lf 99516339658901) (lf 5839118407) (lf 2056419) (lf 125354526933016)) (node (lf 125906229469349) (lf 6510223439) (lf 9445881521099733975230) (lf 125355600674856)) (node (lf 15906218149) (lf 69825498701855) (lf 3506485) (lf 16912449643))) (node (node (lf 1122313) (lf 68723570860085) (lf 8389501029) (lf 3391859)) (node (lf 153933305774088) (lf 180324605132808) (lf 3080313) (lf 126454307012636)) (node (lf 127004935774343) (lf 14698602707) (lf 3293443) (lf 138550545711156)) (node (lf 16040583343) (lf 23623114846) (lf 3547567) (lf 16040583343))) (node (node (lf 92919001391241) (lf 139100905971885) (lf 7449927727) (lf 3473789)) (node (lf 88521223348365) (lf 7315529805) (lf 16980598971) (lf 876574)) (node (lf 128104984289445) (lf 14430134471) (lf 3375385) (lf 1925204)) (node (lf 1466419) (lf 59930162520101) (lf 3391829) (lf 1466419)))) (node (node (node (lf 1204359) (lf 846777897163571364) (lf 131407143526599) (lf 3228003)) (node (lf 15944596496389) (lf 5704884293) (lf 202317522141232) (lf 138548129792016)) (node (lf 29140078370853) (lf 7449731087) (lf 1153060608667254972) (lf 1335403)) (node (lf 1053944579064430754) (lf 139103322218653) (lf 3506473) (lf 15301697636))) (node (node (lf 11074183301) (lf 4094124083) (lf 136355080093864) (lf 3309933)) (node (lf 118207768879251) (lf 5839052807) (lf 1859763) (lf 136349643374616)) (node (lf 6641602578041397330052) (lf 6510223377) (lf 141304359002337) (lf 136350717116456)) (node (lf 1433647) (lf 69825364418639) (lf 3424567) (lf 138555109113976))) (node (node (lf 1140924421) (lf 8389107765) (lf 8389500973) (lf 3408249)) (node (lf 12416458905) (lf 1486246157188972620) (lf 17249018089) (lf 138548935098396)) (node (lf 1384489) (lf 46734814781461) (lf 3449251) (lf 15033983072)) (node (lf 401455) (lf 15101321437) (lf 3408201) (lf 401455))) (node (node (lf 112710479126669) (lf 1135011022429913260) (lf 69826438291503) (lf 3383707)) (node (lf 157236471259162) (lf 14832771277) (lf 9372081034554964132026) (lf 17046683678)) (node (lf 8560118009301034123428) (lf 16711950551) (lf 3490073) (lf 123159664394326)) (node (lf 12550840499) (lf 1603340847750594596) (lf 3539285) (lf 12550840499)))) (node (node (node (lf 1597587) (lf 846777897163456660) (lf 9076870068535266394310) (lf 3391845)) (node (lf 46732801155093) (lf 5704818693) (lf 1007667) (lf 10200834072)) (node (lf 55528894341157) (lf 14966972615) (lf 210015244730462) (lf 16912449571)) (node (lf 4094009381) (lf 53332690034775) (lf 3244331) (lf 139653278580836))) (node (node (lf 2617319431) (lf 16845873339) (lf 909419) (lf 3375473)) (node (lf 117657945956486) (lf 127008023109831) (lf 16712130791) (lf 10940022812)) (node (lf 2751782919) (lf 123709085556881) (lf 141304291852512) (lf 12080283700)) (node (lf 11879702695) (lf 140202833862875) (lf 3277117) (lf 11879702695))) (node (node (lf 1677860873) (lf 68723570810925) (lf 139104127590573) (lf 3506553)) (node (lf 50029859676187) (lf 1925325) (lf 2056315) (lf 11274616862)) (node (lf 1333088032240467976) (lf 186922681532436) (lf 3383707) (lf 16644595832)) (node (lf 3288670225) (lf 17248821409) (lf 3539273) (lf 3288670225))) (node (node (lf 113261375774854) (lf 17047216302) (lf 131407143362735) (lf 3506559)) (node (lf 123705863938193) (lf 13758931085) (lf 1711436586065690684) (lf 12080930868)) (node (lf 8560118009301034107016) (lf 15034138776) (lf 3178789) (lf 15772336214)) (node (lf 1482805) (lf 1062977070778040516) (lf 3473751) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 2539558) (lf 9076870068535266164902) (lf 3539301)) (node (lf 83417800140907063963435012) (lf 55531042021381) (lf 1666398938913718322) (lf 13087473688)) (node (lf 88255274414894044026257412) (lf 16040714383) (lf 141304358887647) (lf 13087604776)) (node (lf 12685025453) (lf 69825498701911) (lf 3375413) (lf 138553901154406))) (node (node (lf 11208302727) (lf 1548349) (lf 1958123) (lf 3482023)) (node (lf 153933305774088) (lf 4765294601) (lf 16577781975) (lf 10469670940)) (node (lf 6912532487) (lf 6107603027) (lf 3195139) (lf 126455917625396)) (node (lf 12819226791) (lf 140202699579599) (lf 3440961) (lf 12819226791))) (node (node (lf 92918464454791) (lf 103916399665309) (lf 1135037413930401964) (lf 3375485)) (node (lf 1286173) (lf 1794243) (lf 8523833435) (lf 14362001438)) (node (lf 101716168335525) (lf 188022797295698) (lf 3522833) (lf 15033172052)) (node (lf 97318390276241) (lf 13060772241828668530722) (lf 3293515) (lf 97318390276241))) (node (node (lf 7674638256168252850312) (lf 21475328048) (lf 1144045712696787118) (lf 92368640737296)) (node (lf 319523) (lf 1695823) (lf 141304224768189) (lf 14362001443)) (node (lf 1417379) (lf 8255168603) (lf 3326245) (lf 125359358771296)) (node (lf 1387137825643986964) (lf 1062977070777794724) (lf 3375457) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x180a3dac2ad06b9 0x85a3dbc56b0ca6 0x145a3dcc0ab024a 0xcf41af47bb89b2) (w 0x13d424a83508f7b 0x154433285eb0f7f 0xfcc30c861b0a9e 0x145a3e0c447052a)) (q (w 0x198c30b47c3892a 0xd8a3e3c6390f8b 0x25c0fe47c98742 0x19bc2f847cb83d2) (w 0x8723e7c5cd0f9b 0x19bc2d547d18936 0x86c3eac5670fa7 0x25c3ebc1e90182))) (q (q (w 0x1f6e33186608fb3 0x12bc20c47dd8c02 0x118c28a47df894a 0x3b411a80dc8fc3) (w 0x1f342b347e381d2 0x15c062835f0fcb 0x1fa624b821a8fcf 0x19cc2d987eb8a2e)) (q (w 0x17d42fc854f0aa6 0x1fbe24e835e8fdb 0x141a3f8c1e90435 0xcf41a947f389c6) (w 0x28c05480188feb 0x1fe6337866c8fef 0xd7a3fdc33d06c1 0x1ff619e83b30fda)))) (q (q (q (w 0x121c27a87db0c71 0x93404881fc8fff 0x6fc0a64801893a 0x201629687f29007) (w 0x201e3a287470e92 0x1932404c3dd0809 0x202e263866d0cde 0x20362f8866f0bc9)) (q (w 0x142a407c6630b79 0x19bc2ff481189c6 0xf2c40ac66d1027 0x155c322849e902f) (w 0x88c113872e8c8b 0x206e32985a29033 0x2076313863f0bed 0xfc240fc7d30b3d))) (q (q (w 0x198c2f348218932 0x17c2412c6011047 0x20a61e288279026 0x170c415c6090c0d) (w 0x20be13f83cb105b 0x9e4418c80f0b41 0xf2630083c89067 0x144a41ac6530bd1)) (q (w 0xf1241bc35d092a 0x1d1241cc357104a 0x206640c871d0452 0x63a41dc4e30a11) (w 0x41409081270f22 0x20fe33785ba907b 0x16ea420c52f1021 0xa0410c88438fa6))))) (q (q (q (q (w 0x211e090818e908b 0x7fa424c5ab0431 0x19bc31b484b83d2 0x1422427c621109b) (w 0x210c14048518956 0x131c2a9865690a7 0x17f42ef48558c0e 0x215e0bd82cf0b36)) (q (w 0x20da42cc1f10421 0x1672185c30b061e 0xd722cec17b0a96 0x18041e648378f86) (w 0x217624d83f090b7 0xa0242fc2690a15 0x1682430c3cb105a 0x1d5c00c48638cc6))) (q (q (w 0x18242d347578e2a 0x7fc433c5ed10cb 0x18fc2f5486986aa 0xfc41aa886b8c36) (w 0x21be41283cc90db 0x1a9a438c2690421 0x20fc3364873888e 0xd5a43ac281107f)) (q (w 0x18242f6487790de 0x12d429684d490f3 0x21f611284d490f7 0x21fe082810702e5) (w 0x16fc440c6530ca1 0xa04442c4c51107 0x2226411864e910f 0x1854445c66f0c41)))) (q (q (q (w 0x223e26f8516911b 0xb8a448c4e50709 0x12741aa48938712 0x166e2cd817a912b) (w 0x1454426c84d0cd9 0x22660a38174912f 0xe1244dc38f10bd 0x1f8206dc34b01b6)) (q (w 0x1f0c1af434b907e 0x227e2a685ac913b 0x2bc36a86db0031 0x9f2057c6df0162) (w 0x155c42446db9086 0x7f440d86649087 0x228632986649037 0x14d2451c44709f5))) (q (q (w 0x76414148a58a56 0x22a60ec8844914f 0x1a9a455c6db0431 0x22b6222844707f2) (w 0x1982457c5bd04f9 0x22ce13e88b1901e 0x76c14148b589f6 0x162c32985be916f)) (q (w 0x22ee17a845e9173 0x19aa45ec4ed0965 0x93445548bf8aaa 0x124408688ac9183) (w 0x230e19681d902aa 0x20da462c10d02a9 0x153c2a986730bf2 0xe7c10c85af0b66)))))) (q (q (q (q (q (w 0x162c31e88c2906f 0x17042a8c54f0aa2 0x194c2fa48c38b7e 0xd74463c6730beb) (w 0x125c24e85171193 0x174241bc39f106e 0x233630188cb8ca6 0x22fe2da88bf09ed)) (q (w 0x16ba467c4e30a45 0x234633985af8ca6 0x1502469c5170432 0x142cb88d58c96) (w 0xfec0d3845e91af 0x69c0bb48d987ee 0x3aa46dc45f0342 0x99c0c740d981b2))) (q (q (w 0x4cc152883691bb 0x162e329858a91bf 0x43424881550c76 0x23861fb83fb088a) (w 0x177246ec26111b9 0x2356167800511aa 0x238e2a6866109f1 0xf34472c7dd09f1)) (q (w 0xf2c40985aa91cf 0x84a409c3a10442 0x7a40fd4847908e 0x21260f4884891d3) (w 0x17e42a985b3043d 0x124c1f748eb86c2 0x23be1cf835c91db 0xa34478c86f06a1)))) (q (q (q (w 0x23ce35086ad11b2 0x23d62f386630b9d 0xa5447bc3510586 0xcf419688f30d4e) (w 0x1aca479c2a50d42 0xb44479852d106e 0xa9414383590576 0x104c20680450266)) (q (w 0x1a9c14a88f091e7 0x78c0ae81a107f2 0x7960db832d03ca 0x1a741c488c10d25) (w 0x63c11d81ef070a 0x1ab4099810703be 0x12dc27284b303ce 0x52c0db8413068e))) (q (q (w 0x11408381b703ca 0x23cc35186a1081a 0x16ec14041e58826 0x79c09988a89183) (w 0x6406d807291e3 0xfdc09481230a06 0x11c353807d07f6 0xb0c164828d052a)) (q (w 0x36e27282a5050e 0x36c47cc8430b99 0x4cc08388f10d36 0xcb4209840d008a) (w 0x4cc42240db83ce 0x1a5247dc1e711e3 0x76c47d48fd874e 0x1a840f280db0cf6))))) (q (q (q (q (w 0xd1c25b84e50966 0xa1c35682b705c6 0x36e20988f30d46 0xfda0f2c8fd0795) (w 0xa3414a86a708aa 0x23fe22a83f891f7 0x7cc480c4e70965 0x48c00c818f1207)) (q (w 0x11541fb83f90542 0x241e3e883f0920b 0xd42484c1e90431 0x23da485c54d0bce) (w 0x1a8447d832d054a 0xa0247bc40d0826 0x24362e8854f0b7e 0x79206dc8f701b5))) (q (q (w 0xb0c2e8854f0c06 0xa9406d833911f6 0x1a84209840d0782 0x1acc47986a3056e) (w 0x63a06dc32d0a5a 0x224a0f2c26304d6 0x70403b42638722 0x1a8c15b804501b6)) (q (w 0x205428b40db91e6 0x224e1d383cb04d7 0x125419686b30d2a 0x15262a5854891ef) (w 0x36e06d852d11ed 0x5dc1fd81a11175 0x152e112812707f2 0x14d40fa84e90965)))) (q (q (q (w 0xa8c004845f0302 0x152c17188d9068e 0x12cc27585349177 0x23de00c836703e6) (w 0xbd40c783fb0252 0xf0414388bb08b2 0x63a487c045020e 0x23de091812911ee)) (q (w 0xf04143890f07f2 0x243e3568045020e 0xfea488c08510ed 0xa3414a86a711ee) (w 0x11408383c1050e 0x243c35348f78d5a 0x13d4456844702c2 0x179c3308351092a))) (q (q (w 0x23dc16185cf0a9a 0x58635086b1054a 0xd44456c49d0431 0x243e24c83ec91ef) (w 0x15342f3861706a2 0x51419681609227 0xadc209840d096e 0x154430241618d46)) (q (w 0xcb435883cd0c06 0x1a6c209840d0266 0x36e47980db02c2 0x16cc0b0c6090bf1) (w 0x23ce2ff83c68aa3 0x23cc2ab85f106b9 0x216248bc33d122b 0x1ee400c8859814a))))))) (q (q (q (q (q (q (w 0x246e08981549233 0x23ce2f8855711e5 0xaea48ec4d909e9 0x114143891f86d2) (w 0x245206dc0db062e 0xfec3534921872a 0x249627284b29247 0x63a493c09b06a5)) (q (w 0x139427382e308b6 0x98c0f2850f0a16 0x764461828084c7 0x234e47e88d29187) (w 0x24a627284b303ce 0x155c33688fd0a2d 0x234c24e83510bca 0x1ab449482e311f6))) (q (q (w 0xa3414a892291a7 0x155c2f288fb86a2 0x86425985ab0406 0x234c24a849709ae) (w 0x1a6c46186b1050e 0x104c099869d044a 0x1a8c1b382b70d42 0x103425b84d511be)) (q (w 0x98c34948c381b6 0x1ab4127824d0d62 0x41c11581451156 0x234e0f481f70266) (w 0x234a491c32d0795 0x237c35182b7050e 0x36c20684b709aa 0xf32461c6b31186)))) (q (q (q (w 0x197c27c47dd8fba 0x16ac34e8557049e 0x6fc0a58219044a 0x1a8c26a83690a52) (w 0x41c24a849d067a 0x23ea469c0450266 0x13e4332854f0bd2 0xddc1b4852309ae)) (q (w 0x8940af869d049e 0x230c46984130782 0x12dc26a84150d42 0x247a469c0db081a) (w 0x6fc47dc529062e 0x11408382870296 0x105446188d3123f 0x2422469c0db096e))) (q (q (w 0xd742fc85530b66 0x24ae416827c9253 0x89434e492d878e 0x1a8c0a5833d1252) (w 0x14941b48395037e 0xa9427184d50a46 0x24a60228133020e 0x230c49488d30d61)) (q (w 0x103425b86a101b6 0xcf41ae40db882a 0x7f4418827c9187 0x25c0f4824f1063) (w 0x21262ab884891a7 0x1804494c32d0799 0x24c6330854d125f 0x24ce2ab85ab043d))))) (q (q (q (q (w 0x1cf249ac35906ed 0x111422383f7049e 0xf1a49bc4f509f2 0xda429448e591ca) (w 0x24e61b485228a53 0x9f449dc8490b75 0x1b403e493d849e 0x15c12a86810d76)) (q (w 0x159c2dd80c504fa 0x24f410f85ab0aae 0x25062a88362927f 0x52a4a1c1d90501) (w 0x63a4a2c1b702c6 0x22c427b494789d6 0x5624a4c24f0506 0x154c2c7894b83b2))) (q (q (w 0x253619682c90baa 0x154410e494f80b6 0x254e2aa85d692a3 0x17524aac44f09ed) (w 0x163e2c789578c12 0x1cda4acc48309ed 0x15542b8495b927a 0x25324aec0c70ae3)) (q (w 0x257e02d8133054a 0x111c4a449618e42 0xccc1e5494983b2 0x259614a82c492c7) (w 0x1aea4b3c29506a1 0x20d433249698126 0x13e424a8352906b 0x154c33285ed12d7)))) (q (q (q (w 0x168e2d185a70a9e 0x15062a185410009 0x12742a785e906a5 0x168c27c81fd0cca) (w 0x25b622384f48a87 0x25be2f4854f0cca 0xfb24b8c05b018d 0xd4424c8973888e)) (q (w 0x25d62a685e70c2e 0x23ba4bbc3a70db1 0x245a479c39f11e6 0x17a447b4979873e) (w 0x19942ab854f0b56 0xd1c45e497b8cbe 0x25f602d82c6917b 0xfec4bfc2950e79))) (q (q (w 0xba427a4981851a 0x26160e482809307 0x1a024c3c08506ad 0x15542c84989865e) (w 0x16d62aa85b49317 0xb161e688cd0589 0x63a4c6c1f10031 0xcb4164498f828a)) (q (w 0x212e04b884a9323 0x5ea2d4c5550b51 0xbd415148d791ae 0x152c1fc83fb0052) (w 0x61c0a54993824e 0x7c416a84b309de 0xcc00c82a30692 0x41c14383f707f2)))))) (q (q (q (q (q (w 0x23341e64995808a 0xcb402b82c4932f 0x6dc03e894f0cfe 0x2654275818f0382) (w 0xb5c17682f70966 0xa8c034834903e2 0xcc093812b0032 0xa1c1fb83f9051a)) (q (w 0x1140998107054a 0x135c49884f4858b 0x641a481f10966 0x1140838287025a) (w 0x5f422f4995888a 0x26541fd82f50296 0xa1c162843d1326 0xb162788045020e))) (q (q (w 0x4344cac28d07f5 0x168e2d181fc9333 0x234c38e499b892e 0x7cc259499d929e) (w 0x125449b499f89d6 0x179c43b8353051a 0xf34300854d0cc2 0x6411f80d8926f)) (q (w 0xbe417e84fb031e 0x236422281a70252 0x36627883f707f6 0x1aec06c828d11ed) (w 0x198449b80850126 0x155c2a685ab0bce 0xcb41e685ff0c02 0x41c14388d30e86)))) (q (q (q (w 0xa94099899d008a 0xa94162899d028a 0x104c2068133096e 0x234c06d40d981b6) (w 0x23de1968876858b 0x8622cbc59702f5 0x179c1a9849d0266 0x18042ab854d0b56)) (q (w 0x24de19683cd0bfe 0x13d44cec4970431 0x155c2a785ab0cca 0xd4a2f4c5e50bd2) (w 0x268e27a89a1906a 0x15344d2c5690181 0x124c1f649a78cc2 0x17762ee82ce9353))) (q (q (w 0x26ae132825f031d 0x85c10881251319 0x22c645884fa931b 0x26b63c884471169) (w 0xa54223897b09f5 0x8fc4d689ab0d8a 0x12ac11b884692f7 0x25ec4c642378886)) (q (w 0x41c1438145044a 0x13e2423c0450266 0x179c3308351092a 0x18fc31e46618a9a) (w 0x12444bdc6050c7b 0x265c4c849ad879a 0x26be02d832d1323 0x23361e688cd0585))))) (q (q (q (q (w 0x1c9c4d8c32d052a 0x2141528847135e 0xcb446648478126 0xb1449b884712fe) (w 0x36606d82a501b2 0x1e5a162c2950585 0x211e4d887950a5a 0x1e5249bc4e31271)) (q (w 0xa9449b89399362 0x26cc4d887969367 0x852423c2a5108e 0x60413949b38956) (w 0x23e419682c4936b 0x8944c648f983d2 0x26de04280970e92 0x211e20a84b7108d))) (q (q (w 0x63c4dcc45907f1 0x13a4275815f05c6 0xda40df85230296 0x41c14384d50a52) (w 0xa445d44eb808a 0xfe41fd82f50546 0x644cf818e8a53 0xd9c29481290246)) (q (w 0x13ac4a78731028a 0xa9414387a90f66 0x4cc08383c1096e 0x104c20a840d008a) (w 0xd244814529856e 0x4a40918019031e 0xa344db88769177 0x22ec1fc83fb0a0a)))) (q (q (q (w 0xcb44a78733028a 0xa94143852d0f5a 0x1140998107096e 0x211c2948413081a) (w 0x25c14688f69207 0x21f40af874907f6 0x15a24cfc4b709aa 0xa8a4dbc5a10cc6)) (q (w 0x257c39949bb8066 0x14a44818937133e 0x105420684b7108e 0x1f142e745298826) (w 0x240e0ec891a908f 0x16842f3889503fd 0x246e44986d68b43 0x171424885550c85))) (q (q (w 0x12cc26b891a8aab 0x257e1d386d69237 0x155c2ff899f8796 0x246c0f382190b56) (w 0x4cc152894f0266 0x14a425b8367065a 0x246e20980db01b2 0x63a4dec1a30421)) (q (w 0x240609081f11202 0x25c484889f0b41 0x16ac30b89068b43 0x17342e785570a9a) (w 0x168439e4617858a 0x207c10c45a18c2e 0x16844bf81e91096 0xfda2d0c32d0266)))))))) (q (q (q (q (q (q (q (w 0x22ec16b843d0546 0x240422184b28c2f 0x6430b85a103e2 0x41c25b82a5050e) (w 0x434209840d008a 0x4a42d04617828a 0xd9c48d8617024a 0x168606d82a5021a)) (q (w 0x12ca30bc09703fd 0x22aa27fc20f09fe 0x227e099881f847e 0x26340e4802502ed) (w 0x41c143889f11e2 0x79c0f88019008a 0x114083828709fe 0x13fe31f85d2804b))) (q (q (w 0x15ac2a786031251 0x227e04b89688ba7 0x174e44f85d3018d 0x1a02041c08303e9) (w 0x6b245dc68b11f2 0x11c2e981e500da 0x21120d6c1df02ee 0x18c0bb81df8392)) (q (w 0x12cc0f381f30032 0xa1c0d6818f09ce 0x18c0ef807c835b 0x117400c82fd05e2) (w 0x4cc083818103e6 0xe14171406383ce 0x18c0c7808308b6 0x6b428184fd0966)))) (q (q (q (w 0x10340998107050e 0x1140a280770826 0x12cc11d818e80c7 0x140c27e8457070a) (w 0x1de48283f905c6 0x4cc03b80631175 0x5140128287008a 0xa94083840d0826)) (q (w 0x18c3ec874280c7 0x18e2068413004a 0x6b63a181e91089 0x1cf42a785d10589) (w 0x211414081e90b7e 0x76c19981ad00ee 0xda41b3802500c6 0x4cc08382a5050e))) (q (q (w 0x51415b8413008a 0x145a012c4b7081a 0x16ac3368219092e 0x18e1e585ff0aae) (w 0x36c2d084d10049 0x1f644c08876804b 0x207a03bc32d113e 0x110c3a1850903d2)) (q (w 0x21f403b8263087a 0x12dc1438145004a 0x104c2068133020e 0x246c2d080db056e) (w 0x16c02b867e804b 0x6b63db83cc80ef 0x16ea22dc45707f1 0x31227ec2811266))))) (q (q (q (q (w 0x15a22a7c21f0faa 0x14ec00245579046 0x89448c453b8a7a 0x8943ec87468a7b) (w 0x14d44a784d50e62 0x4cc1e084b7054a 0x942948511081a 0xd4a012c0db01b2)) (q (w 0xa0a06cc54d0bce 0x18fc2c645298b7a 0xd822d0c56d0a9b 0xcf406085d38fca) (w 0x22ee4a88360903f 0xe8436c48f183d2 0x2406490852a91f3 0x302482c443128d))) (q (q (w 0x24661a989078aae 0x246e07e81010c2d 0x9601283c106ed 0x16fc2b5c6530ad5) (w 0xa044a3c0c11243 0x260641b874892d3 0x16f24dfc33d1231 0x14924e0c28101b2)) (q (w 0x41c4a249c389c6 0x203e40785e6928b 0x1c824e2c2870575 0x944b0494f929e) (w 0x31a4e3c14501b6 0x204c37749c980a6 0x1afa4e5c1e9065a 0x7a413188ab049a)))) (q (q (q (w 0x1d9c1bb8737056e 0x4cc08383c1050e 0x13541128025138e 0x36c4b0840d096e) (w 0xe9c36e4263804a 0x4cc3b6832d00c6 0x18e131852d004a 0x51411288dd1319)) (q (w 0x41c0a54263820e 0xd824e3c04512c3 0x12ac45248ad915a 0x273624e8360914b) (w 0x273e2d585f11159 0x274626a88a50421 0x24a24e9c9210189 0x170c2a9c5530c0e))) (q (q (w 0xcb426b88e693ab 0x27664ea827c93af 0x18c012876b04aa 0x5144d5853c93b7) (w 0x1afc4a7853d820e 0x4cc152828713b6 0x943b380db008a 0x253e12784f681b7)) (q (w 0x1daa4edc8b309ed 0x18c012813312b6 0x125c27c402581b6 0x4cc49e406383fa) (w 0x15bc43281fc81b7 0x20a41b148658182 0x19a42d38062927b 0x256e41683cc80c7)))))) (q (q (q (q (q (w 0x76419689dd8502 0x94260881913bf 0x1ce4296898093c3 0xdcc15281330e8e) (w 0x79c40949e3804a 0x1cc01586ef0426 0x1a4403f807d01e6 0xcb44a6804700b2)) (q (w 0x84a409c8370e66 0x1cc01588a903ce 0x1a1c03f807d01e6 0x1c8c4a6804700b2) (w 0x6dc29683731026 0x4cc131896102fa 0xc4c16882dd054a 0x1fdc1b982bb0636))) (q (q (w 0xa1c0128045020e 0x1a3c079807e84c7 0x2744023805904e2 0x61c0db81bf129a) (w 0x4cc0a5873102fa 0x1a3e08387f70782 0x12dc34789931271 0x10340228287054a)) (q (w 0x1dac01284150826 0xc4c18d89e304c6 0xdcc15d82dd062e 0x94022828713c2) (w 0xc5c467898084c7 0x89c15d87470e72 0x4cc13184d506e6 0x11414382a5096e)))) (q (q (q (w 0x98e0128415081a 0xfca347c32d1279 0x2532409c6090c3a 0x1c8c34388a980b2) (w 0x18fc2d889089273 0x161a49ec9030b1a 0x27862d589818cde 0x1c8a4f1c3730049)) (q (w 0x19c03f49e5906e 0xa040e481db0d0e 0x1b04079868693cf 0x22ac140824d03b6) (w 0x16ac33785bb13ce 0xc4c46f81e91212 0x11414382bb0636 0x278c13180250266))) (q (q (w 0x238401682a28b57 0x24f4343877100fa 0xcb44a6804700b2 0xa1c15281d9106e) (w 0x6dc18d831305a2 0x4cc2d5814b13ca 0x104c20682a5020e 0xa1c4f182bb04c6)) (q (w 0x272c3be4059808a 0x16ae13181330a5a 0x1ccc03f88a90d21 0x8a44a280cf01a2) (w 0x1642d584d5119e 0xaec18b83130636 0xa9425b813313c6 0x10542068045050e))))) (q (q (q (q (w 0xcf445d4059804a 0x7a415281330ed6 0x1644f1877b04c6 0xcf4437892680b3) (w 0x96404d85a284c7 0x16ae12c88e48b47 0x8f611e823b0965 0x21be15281331175)) (q (w 0x7a43b6877d067a 0x17b430480629153 0x8d611a826e80c7 0xa0a137c0650031) (w 0x181c30488e18b86 0x75c1414607879a 0x36e06d805883af 0x245a4a6c92b0795))) (q (q (w 0x1ce439b82a511f2 0x9ba06dc0db13c6 0x9be109817703e2 0x26340a581bf13a1) (w 0x13c44524917820e 0xd344eb84b2914b 0xa8c46c8130931b 0x2294109898d0012)) (q (w 0x104c0be81bf028a 0xc5c48b823f05b6 0x278c15d82dd05a2 0x36c01281070fee) (w 0x10541e084f109a2 0x12dc1438045081a 0x67c13748a580b2 0x14ac119818f0346)))) (q (q (q (w 0x22940a582370a6a 0xaec16e8317122e 0x278c26880db0fee 0x11414384b7020e) (w 0x941e08415081a 0x135202cc05909e2 0x41c06dc14b0452 0x942068045096e)) (q (w 0x26ec1fc423780b2 0x237c1b9875c84df 0x237e18b82ba914b 0x1db247dc28711f5) (w 0x25e449c48a5914a 0xdcc06780d100fe 0xdcc15d831309aa 0x4cc14382a5096e))) (q (q (w 0x6fc47d88a50382 0x8dc0db8145008a 0x103420a802500b2 0x22a43a440cf896e) (w 0x33c1b984d5044e 0x16411b81bf11f6 0x103402284b7004a 0xdd43c54025882a)) (q (w 0x23ec0df80da80b3 0x166022810700b2 0x1cf4067c33d11e1 0x2422068c7710ec2) (w 0x24fc34e824f117e 0x36a0e0c44701b7 0x70406883f9088a 0xa9415d83130636))))))) (q (q (q (q (q (q (w 0xcf43b540d1850e 0x3443a3877b11e2 0x4cc26b84e3120a 0x34602282a5020e) (w 0x148a06dc80f0501 0x5940af80d111be 0x251448f887d028a 0x105425b840d0826)) (q (w 0x302068c045050e 0x1d7c04b821f0faa 0x13da0b2c3b90e76 0x7a404b824f1036) (w 0x1d7c3c4877f088e 0x135c275836f0e76 0x4cc0b285230886 0xdbc3524165926e))) (q (q (w 0x21f406882b702ca 0x104c20684b7123e 0x12dc26a8025082a 0x33c3b640d1881a) (w 0xa94067c36f0efa 0x19bc2c3894a82cb 0x16c1b7877d139e 0x5943a4887d0e66)) (q (w 0x4cc359878b054a 0x1054012805901a2 0x31a02cc4b7081a 0x5642c6863f0ada) (w 0xa3416888d881a3 0xa941b782c70576 0x4cc0674165850e 0x33e012878b054a)))) (q (q (q (w 0xfec0e0c2f507f1 0x13ae1ba86b2846f 0x1f560ac858f058d 0x592407c05b052a) (w 0x5643cb859112a6 0xa940ec805b101e 0x207a0b2c76d0f5a 0x14f436885918126)) (q (w 0x1df43b681650e66 0x1d241ba86b306de 0xa1c1528133019e 0x1eb4209840d008a) (w 0x164012878b0a66 0x59641a8350819f 0x9ba407c29509f6 0xaec16888d908be))) (q (q (w 0x9ea137c28706e6 0x4cc39d824f1276 0x55240dc1d90f12 0x13dc086866b1316) (w 0x8fc25584d70426 0xc5c22389d10a56 0xdcc13782bb0efe 0x6fc40d87f7044e)) (q (w 0x41c099814b02fa 0x10340228287096e 0x1e243c284150826 0x940ec814f0a5a) (w 0x52e02c80cf0a62 0x163431f856d0189 0xaee02d815904df 0x52c352831783b2))))) (q (q (q (q (w 0x33c29880250266 0x25c3af414b80b2 0x251c141458d804a 0xcf409988f08fef) (w 0xa542f483509037 0x1cec4c9877f088e 0x4cc3af833d1036 0x1e14209840d054a)) (q (w 0x52c392852d0f12 0x16406785310ede 0xd5a40dc287004a 0x24c22382950bd2) (w 0x264c3af86c30efe 0x11414381330a7a 0x1e243c28413081a 0x14c40a587250a5a))) (q (q (w 0x52e0128059019e 0x93c0f4858d1061 0x14b43c4814b0e76 0x9402c80cf0a62) (w 0x10361b986a48297 0x14c4012881b0296 0x185202cc059019e 0xecc28b40cf8cde)) (q (w 0x34602d80d08297 0x562209c2b706ed 0x225c244453d80b6 0xd8424c84048b1b) (w 0x12ac0ce820e8bd3 0x144a40dc1a10a12 0x35c42b489788c6 0x33c33640d581aa)))) (q (q (q (w 0x19b6426848e81af 0x19ca05fc557017d 0xf8420e48a58ca6 0x63a454c4b70846) (w 0x23d416548bf88ea 0x23c605f835491bf 0x23ee14a882106a9 0x245e3de880d06a5)) (q (w 0xff248fc6090c51 0x268427c4937851a 0xd8249fc4d91273 0x254e2058947903a) (w 0x24fa2eac91f0ba9 0x4c4107491f8126 0x188a4bcc18103de 0xc6423f498d8cc6))) (q (q (w 0x268642382c69327 0x18ea4ddc7cf058d 0x20341b049cb8ca6 0x273e19e82ad0fea) (w 0xfba4e8c3b30f75 0x18a420449d7911a 0x17e62fc849b0c12 0x22ea4f1c4930809)) (q (w 0x18622fcc3610bf2 0x21ac1f646198ca6 0x279e222850893cb 0x189a452c8a50c49) (w 0x26342f346278c7e 0xcf44bf83548bcf 0x18864c08620931b 0x17b24c0c44709ed)))))) (q (q (q (q (q (w 0x18fc30d45ed9026 0x18fe05382168c37 0x8422e8c9cb0ba1 0x279c1f948138956) (w 0x85c108810d0956 0x194645086509397 0x1364450c4c309f2 0x27a63e6864c93cf)) (q (w 0x27ae19e84c306be 0x1eea4f6c8c70f79 0x118420b49ef9016 0x130c444835293e3) (w 0x27ce23187629113 0x27d63b1833d0ee5 0xd841f880cf0be1 0x33e1ee82ad052a))) (q (q (w 0x27de1d989ed13a1 0x10724fcc08506a5 0x12bc10749fb8082 0x27fe19882ca93fb) (w 0x12500c4af0425 0xab42fc45498a92 0x1db43be8a03867a 0x281e0c38270940b)) (q (w 0x17c433785e506a1 0xcf414a835f0be3 0x282e41f85189413 0x84a506c3dd080d) (w 0x1c05c49bd937a 0x118c24440b98012 0x17162e385c4941f 0x284e33c8a1184fe)))) (q (q (q (w 0x102250ac3310921 0x13e250bc2ad07ba 0xab44a94a1989b2 0xcf448f495388c6) (w 0x2dc00780b4923f 0x2de50486a6816b 0x245a312c6530c49 0x22c413f4653867a)) (q (w 0x15d62e385749163 0x14522f6c5ed06a1 0x954363491789b2 0x17141404a1b8f3e) (w 0x287e14a8794943b 0x41401581a50261 0x69608481f48057 0x11f20fac44309dd))) (q (q (w 0x10fc23d447d887e 0xf8e14583e288f7 0xa8a1a6c2890699 0x41c0a642a3850a) (w 0x11fe21f847e829b 0x117a22ec43d08b9 0x414098445f887a 0x4be082812e8263)) (q (w 0x20a277c1071005 0x10fc4c940838476 0x114e21a84528477 0x46a0a0c0ff0281) (w 0x10dc238411b81fa 0xf7e21c83de88e3 0x47a08ec0fd0239 0x99c40d411f81fa))))) (q (q (q (q (w 0x206e21e88da9007 0xc2a46dc18b12f1 0x151c002430b875e 0x14fe29f80048a8f) (w 0x5ea002c5450009 0x16540bd45458b26 0x5ee2cc817a8b27 0xb3a2cac5d9059d)) (q (w 0x177c16745998bb6 0xb3e2f082ce8bb3 0xf7a188c5e30621 0x184c1ef45db8c1e) (w 0x178630683de8bbf 0x127a1efc61107bd 0x192424f45e38c8e 0xc463378310893f))) (q (q (w 0x15ba2f1c6630bc5 0x171c2b9456f8c12 0x157e2e3855e8ae7 0x16522a2c65b0a89) (w 0x19742bc45958cb6 0x14fe32e853e8af3 0x16622c9c65d0b25 0x19742f045998cba)) (q (w 0x15ee325857a8b8f 0x176a2c1c64b0b05 0x18cc00245db8c96 0x5ee319817a800b) (w 0x17622a3c5fd0a8d 0x16e42bf45d98bfa 0x15762dc855c8aff 0x622b2c5b90ac9)))) (q (q (q (w 0xa2400c42d985b2 0xa1614280188513 0x622dcc7550031 0xa2c00c4287850e) (w 0xb4e16980188517 0x6216fc2df0031 0x1d4400c45e18e3e 0x18263a580188bfb)) (q (w 0x62306c7590031 0x1d3400c460f8eb6 0x184e3a980188c23 0x62319c69f0031) (w 0x1cd400c46478e9e 0x192e34180188c93 0xb8a00cc6bd0031 0x1be41714017802e))) (q (q (w 0x3600682e28cb7 0x196a009c01305c5 0x42c1f142e38e22 0x20e084808287c7) (w 0xa2a2dcc70f0b71 0x40c2ef428b8216 0xf7e08183de8bbf 0x176a2e3c1030b8d)) (q (w 0x1bcc2f045db8206 0x17f638485fc8bc3 0x1832304c6fd0c11 0x1c6c307460d8e32) (w 0x184638086108c1f 0x18ca309c70d0c25 0x1c1432346338d32 0x192637b86488c8f))))))))) (q (q (q (q (q (q (q (q (w 0x62325c67d0c95 0x10a42a540198d6e 0x13ec22283fc8a97 0x197644282828cb7) (w 0x198e089885d03f5 0x18e04d8063124d 0x84c4de80270261 0x218c3e286628cdf)) (q (w 0x4c00b87568cc7 0xfba33ec7a5001a 0xa0c24985bd0f8a 0x1a0e08984471292) (w 0x19e434fc5b50435 0xedc1dd80128d7b 0x11740d4850a8df3 0x1cd6441827c8e3f))) (q (q (w 0x111c50a474b898e 0xab439f474d83b6 0x149c0e382728e9f 0x1cfa3a8c4e3119e) (w 0xa543cb475388c6 0x1d660ed88868eab 0x20c238fc71f0a0d 0x1fb43de475b83d2)) (q (w 0x217612a874a9063 0x1a0e0ec824f0d05 0xa0a441c4e10a2d 0xbc1074885847e) (w 0x13d2017c8db03de 0x1f143ed83ef0926 0xd0419f88d491b7 0x2526049835691ab)))) (q (q (q (w 0x21da4bcc32d0595 0x24c427d49938126 0x28562ab83569263 0x288e0498a21818e) (w 0x3024cbc9970595 0x4341f84a258ae2 0x21424c8217144f 0x1172514c35706a2)) (q (w 0x1f145144a2b834e 0xbe45154a299046 0x1294284850b041e 0x22540fe4a2b8942) (w 0x150a516c8631046 0x138c29345439336 0x7bc01782109337 0x19642e28942805f))) (q (q (w 0xe644474a2f8996 0x28ce255850c9463 0x283251ac449090d 0xe6c1e34a378272) (w 0x235e0f588d68737 0x28e621a84370911 0x28ee07f80fd02a9 0x114a51ec5710189)) (q (w 0x302317c5d90c5e 0x20541e34a3f8112 0x86a520c3991462 0x7b410d4a4383d6) (w 0x208c0428354948b 0x29261cc83c6948f 0x1172525c4bd1335 0x1f0c1a94a4d85f2))))) (q (q (q (q (w 0x18042ff88230ff2 0x127410d4a4f878e 0x208c3e9835314a3 0x294e06085690ace) (w 0x142a52ac10d0429 0x5ec2db4a5789ce 0x142b1425d84ba 0x1ce17b8072800b)) (q (w 0x28f22dbc1390811 0xbe42854a5980b6 0x29762e882ca94b7 0x151a52fc3a710c1) (w 0x118c2024087810e 0xfac2484a6187ba 0x16c19682cb02b6 0x16c14a82ca94c7))) (q (q (w 0x299e222848694cb 0xcac1e64a699076 0x10d421b848694d7 0x29be3fc856694db) (w 0x1faa538c57501dd 0x17fc2da87eb8ff2 0x13644c04a738c16 0x236a53ac76b0ec2)) (q (w 0x10ec27a48db888e 0x29e626e84f894ef 0x11c05e42498492 0x111c19689ac817b) (w 0x29f60d9851494f7 0x29fe21d84370a29 0x2a060d8899d14f9 0x2372541c43907dd)))) (q (q (q (w 0x2a16083843f0386 0x29da543c1b1043d 0x64c27d4a77886a 0x114414d89129513) (w 0x2a361228a789517 0x114417289a909e9 0x1600280a0951f 0x6ce0d981b11419)) (q (w 0x1012548c61b0ca9 0x1962549c307061a 0x2a5e0628a958ae2 0x126c10d4a998992) (w 0x2a761ee83ec9537 0x2a7e10a84ab0a15 0x2a8621d84370a25 0x132a551c49b07d9))) (q (q (w 0x8fc13e4aa5952a 0x2a0e21a8a82954f 0xa124d4c9a909ed 0x91413e4aa98066) (w 0x2ab604282149557 0x3400b80130bf9 0x2a260ca8a88955f 0x14608a805102b5)) (q (w 0x56a558c56f0181 0x2aa22d0c0c70b42 0x10e41f64aa9820a 0x138428a4ab3886a) (w 0xb9417387be956b 0x72c0e8859a956f 0x3400986109573 0x56255dc777002e)))))) (q (q (q (q (q (w 0x9f245cc2811172 0xcfc1a84abd8b8a 0x15ac2df827c957f 0x248649080c69583) (w 0xa02561c7f90a31 0x1f4c3f54a0b9416 0x15b427f82ca8fd7 0x2b1e14c82c6958b)) (q (w 0xb1a564ca290c01 0x16d43154acb851a 0xe8c1cc85d8959b 0x2b464118354959f) (w 0x2aca569cac30bfd 0x14b441d4ad58f8a 0x764196886095af 0x2b6e4e9828095b3))) (q (q (w 0x2b7656b84451225 0x298a56fc4470921 0x17042c588cb0c7a 0x294a531c2810b7e) (w 0x148c3d64ae18126 0x4141074ae38886 0x10fc5714ae58212 0x2b9e2e482b495c7)) (q (w 0x2ba61b684ad0839 0x2bae514823f0cc1 0x86a576c7c507d9 0x2bc62dd8aef8fa6) (w 0x22c6129844f1161 0xa1c084892505c5 0x70c4b04af38516 0xf8a57ac41d082e)))) (q (q (q (w 0x4e427e43e38882 0x2be6412835295ef 0x71c23e4afb878e 0x292e52588cf15fb) (w 0x2b5a52dca5b15ad 0xd2c1404aff88ba 0x2054289434b89b2 0x28f43214b01878e)) (q (w 0x298e0ec8a62947b 0x1eea581c3a71415 0x27840ab4b05902a 0x2c1e2e582b493c3) (w 0xf32584c04b0189 0xb04062485590aa 0x6ce0d982809617 0x1146148845107d9))) (q (q (w 0xb2c161804b0569 0x187443c8350961b 0x2c3e27781708c3b 0x872588c13d0431) (w 0x166c2a38b13827e 0x4cc0e48174962b 0x2c660868212962f 0x46a58dc3a50795)) (q (w 0x193c2634b1d8332 0x2c8624a88a0963f 0x105c02cc0590831 0x195a591c4b50a22) (w 0x29c1084b259056 0x118c26c87fe964f 0x1d603a807e9653 0x9d613a818704ed))))) (q (q (q (q (w 0x9de22384d90b19 0x12ca2c6c33d1111 0x19dc28c4b2b869a 0xa545758b1e965b) (w 0xcc452e874c963f 0x297614a82c68e9b 0xd7a4fdc03f13f5 0xfb2413c3c7104e)) (q (w 0x2c941e54b2f888a 0x13642d54b258986 0x2c961968b249663 0x26b2599c3a1104d) (w 0x101259ac1db0666 0x146259bc4650552 0x2cee1d38b3988c6 0x123c4bdc97b0799))) (q (q (w 0x2cfe14a8876967b 0x13ea5a0ca0107f5 0x12dc26a47dd8fba 0x17b614a85ec9687) (w 0x9620b80250831 0x1ed423181611659 0x2d161d083ca965b 0xd7a5a3c64d0985)) (q (w 0xf841fb4b498f9a 0x2d362228b4b8846 0x224c2ff84951691 0xa544a448938796) (w 0x9ae13583c69693 0x12dc21183e10049 0x12dc21184d4969f 0xa9c185831096a3)))) (q (q (q (w 0xc2e3fc87cd08d2 0x25ca188c81d0809 0xb441c94b5387ba 0x2136426848696ab) (w 0x21b25abc4b51335 0x27fa5acc3dd052a 0x222c2f44b5b80ae 0x173416445e98f9a)) (q (w 0x2296452851496bb 0xd5a5afc9e506a9 0xf741f74b61852a 0x24c6226893096c7) (w 0x2a261298a890505 0x2d9626c880b0a29 0x86c522813d11ad 0x40410c48d7843e))) (q (q (w 0x27a42634b6781fe 0x19325b4c36113d3 0x86c5b5c4c70fa6 0x12ca5b7c1e916db) (w 0x2ac42d34b7187c2 0x2dce0d482709563 0x216a50aca150181 0x2440604b758cc2)) (q (w 0x2de6042881e96ef 0x14525bdc39f0fd9 0x2d3a4acc27b12b2 0xe7c1e34b7d88c2) (w 0x2e0643381fc96ff 0xfb25a3c645168d 0x85a548c4c51522 0x9f25c1c223024e))))))) (q (q (q (q (q (q (w 0x242c3274b85849e 0x26c0fe4b87898e 0x2e2e0d3812e9713 0x17ea5c6c4e31135) (w 0x14cc44d4b8f8d3e 0x2e4e3f280c09723 0x8425cacaed0be5 0x35c1f64b97844e)) (q (w 0x2d5e2968b569733 0x2e6e2d2861b07e1 0x24a430087db1145 0x2e76411892e9147) (w 0x93c578caf104f9 0x19dc3dd4b9f83d2 0xa8c1fd4ba182c2 0x1f1c2434ba391fe))) (q (q (w 0x1f3c1b047c787da 0x15c06247cf858e 0x148c57e8526974b 0x8625d3c4b515fb) (w 0x2eae3158ba98b6a 0x2db241bc139106d 0x7a45a34b6d892e 0x2eb60f384b2968f)) (q (w 0x84a5d7c1e90bc5 0x6ac22f4bb1824e 0x2ed61f083fa9767 0x25525c0cb8106a9) (w 0xcc4247495584a6 0x6a422f433183b6 0x2ee60ec848e976f 0xf2a5ddc24f09f5)))) (q (q (q (w 0xc410b4bbd872a 0xfe447f82a30a0a 0x2efe112812707f6 0x1cd25e0c8170a31) (w 0xffa39ac4c7047e 0xe841e34bc3821a 0x2f1e0a38172978b 0x12b41fd8b8b07ed)) (q (w 0x7642318a0a9717 0x2f2e127865c9793 0x84a3f9c52f0fe5 0x221a5e6c1270146) (w 0xee42914bcf8392 0x2f4e04b80c097a3 0x18225eac7ef0439 0x1d9c009800d002e))) (q (q (w 0x28c054860897af 0x2f6e0de847e97b3 0x2f7609381ef041d 0x105a5b4c33d16d1) (w 0xcc0974bdf8976 0x2a462238a9097c3 0x2f8e046809d0a91 0x3400980170c65)) (q (w 0x1fbc10d4be58d5a 0x2fa63e687d317cf 0x141c0d48233031d 0x16d42f74beb8a16) (w 0x7ec0cc84fa97db 0x6663ed886304ae 0x1f3410e803b06c1 0x95e32c864d0b6a))))) (q (q (q (q (w 0x161a5f7c39f1139 0x3fc0ec8a3b1266 0x10243108a3a9267 0x108c38582ad03b2) (w 0x1fea310c10301fe 0x16cc5f8c6fb02c2 0x12dc3858219055a 0x1ef25f9c10101fe)) (q (w 0x1fc45fac5b302c2 0xe8419e882697ef 0x1bfc38186fb17f3 0x1b4e369837306ea) (w 0x27a41af880b0f85 0x2a9406049e98766 0x33e19e80ce954b 0x28ee4c581d91475))) (q (q (w 0x23925fdc53509a9 0xc8403e48e584aa 0x2b0656080c097fb 0x1f25ffc9470811) (w 0x102203fc07f01ce 0x39e08180ff055a 0x31a600c29507e1 0x293a54ac4c7152a)) (q (w 0x2dac10c4a4f874e 0x300e08080ff16d7 0x301e1ba8c058e26 0x3fc2998b6b0e25) (w 0x2fcc37f4c098202 0x161a5f9c36f09aa 0x40407f81571086 0x2fcc11286f101fa)))) (q (q (q (w 0x16c60187131812 0x1a5c5f982250de2 0x300c3898c09180e 0xab45f8862882af) (w 0x1c1c38586ff142e 0x1bc4214842706de 0x300c38981571266 0x2ec49a415781fe)) (q (w 0x1c4e095845a8c53 0xdb2499c9330de1 0x16ca207c4b3081e 0x3fc10c8bf18aa6) (w 0x55c080c7030202 0x1c0e2da8b6682af 0x234428a4b678c3e 0x2fce17a82a291a3))) (q (q (w 0xdbc0804c038052 0x12d429884d48203 0xfbc51d861e980f 0x1c5c08180fd088e) (w 0x1bfc310870702ae 0x275c07346218202 0x109c383870b088e 0x3f431086f10852)) (q (w 0x1bfc0ab87170206 0x2d9c1f740e78202 0x1c5c07e8103088e 0xa345a040fd82ae) (w 0x40e1a98351010a 0xcf408187030bdd 0x89407381010dfe 0x1bec07e8707024e)))))) (q (q (q (q (q (w 0x13641cf851281cf 0x3014073893281fb 0x40619783cc81cf 0x1064081c3191389) (w 0xbf40d5845c82af 0x246c36986968c43 0x167a34bc0e70dea 0x1bd407f86971092)) (q (w 0x142a073cc0501ce 0x39c37d40ff871e 0xce01982a281cf 0x9234bc2fd1765) (w 0x12dc5b84025896e 0x1bc61118bcc8da7 0x18ba37ac4e314b5 0x12f4525462f886a))) (q (q (w 0x18e12c80628df7 0xc2a37fc1d51161 0x12fc207430b875e 0x1c0e2148bbe881f) (w 0x107a383c39f1125 0x1bc220dc41b0946 0x14b437a441f83e2 0x1bd61cf8b2c8de3)) (q (w 0x21a185c3250615 0x3b2043c0e7011e 0x7a45d4408f8c42 0x2e843de46218272) (w 0x1c5e08c81fe8e17 0xa54424c8df06a1 0x14bc4674893867a 0x3ac00480dc9163)))) (q (q (q (w 0x217a06ec02b0262 0x2f52075c4e50712 0x30a42fc7d30f9a 0x237e02d82ad0ba6) (w 0x246e156834506c1 0x1ef20ffcb9b03fd 0x101a3f2c0c10fca 0xab420247d18fa2)) (q (w 0x2aba4ebc3dd1267 0xe1c1c58a3b8f22 0x296e24c88889497 0xd82557c223164d) (w 0x11241f64b27855a 0xd425a0c4990522 0x260e3ed88231306 0x39c29d8561013d))) (q (q (w 0xe9c1d0877c8ac3 0x1b7c1cf86ee96cf 0x11d420d4b6796ce 0x147428d84b296e3) (w 0x14761d9889c8a37 0x22fa476c8ed1301 0x22fe25d8421087e 0x23525cdc52d119d)) (q (w 0x11341a98357052e 0xe3c2864ba181ce 0x6c40da848e9753 0x123c0ca862e9767) (w 0x205c44b4bbf890e 0x19b63368518902f 0xfbc174844b10ad 0x1452174c0e707e2))))) (q (q (q (q (w 0xebc42b4bcd96da 0x19aa5eac0e70752 0x244c3274c059422 0x35607380d49813) (w 0x14fa29dc0e70a75 0x39c46a453f81ce 0x1526073854891ab 0x151a2a0c0e70a81)) (q (w 0x39c2cd454781ce 0x1676073859c8b37 0x15122cbc0e70b2d 0x39c2c9454581ce) (w 0x5ee073817a8b27 0x2ae242bc0e710ad 0x39c12e4ab981ce 0x16073800484bb))) (q (q (w 0x235a58ac0e71629 0x39c5f148d781ce 0x109c214878c81cf 0x215c14883ec97c7) (w 0x1d741b986a09817 0x303e196882e981b 0x30462a385850281 0x166a609c82b078d)) (q (w 0xe9c4964c158a8e 0x3066033816c982f 0x19e260dc13302d9 0x14ec2ac4c1d957a) (w 0x307e2a3857c8ab3 0x12d45cd411d823a 0x308e196866c9843 0x1e82612c32d091d)))) (q (q (q (w 0x191a613c4b5096e 0x1e1400b800d0026 0x30ae2a482ce9853 0x30b61c8838917c9) (w 0x30be19182a70585 0x111422383fd0d4d 0x9c0b74c31895e 0x12ac283402782ea)) (q (w 0x25c04886be9867 0x6ac0d480ec986b 0x263e083898e8357 0x26841f64c378836) (w 0x7f400f811c9343 0xc0c243411d83f6 0x19343fc84690a26 0x177a0fec6550c7a))) (q (q (w 0x39e15682af01ce 0x30e60be818704d9 0x12fc0a382b90839 0x2e261268b889877) (w 0x19ca61ec28f1855 0x14540aa8c3f8b16 0x310626c84630272 0x1422621c3b306bd)) (q (w 0xfe2622c43d0886 0xb5c1fb80338066 0x2712623c441087a 0x11420b4c498082) (w 0x116220843f0832 0x2422625c39f0e15 0x13643f04c4d8272 0x31462318276989f)))))))) (q (q (q (q (q (q (q (w 0x24ca629c44f10ad 0xa9420d4c558936 0xff401882a298af 0x110421e82d7042e) (w 0xfe45f083f698b3 0x110421e818317c3 0x2da65b4876698b7 0x25f262ec3a10dd1)) (q (w 0x60c0f04c5f852a 0x1e92631c18918c3 0x319e2138c658996 0x2204633802518c9) (w 0x110421f82810b7e 0x1e92632cc630392 0x31943c24c67910e 0x1e4441e83f898cb))) (q (q (w 0x110421e818d0312 0x31ae528836098d3 0x19343e686590b6a 0x31be1b789c498db) (w 0x109c638c045082e 0x10fc5e787a5096e 0x3194631844105ba 0x110c1dc852a98cb)) (q (w 0x7c08d4c73887e 0x65c0cd83ee98eb 0x110c25e8bd098ef 0x9cc4e14bd1887e) (w 0x6340c4843f0a5a 0x29ec6344c79896a 0x1d9c0e488d30e86 0x2f3c3d28c790f52)))) (q (q (q (w 0x1d0c46d8c6898f7 0x18042e28283049e 0xcb40e483cd0c16 0x8a40338173021a) (w 0x60c0f18c7b0d5a 0x1e9463c87a90312 0x9cc29248db979e 0x110c46d87850a62)) (q (w 0x12d40c68189087e 0x1f8246dcbcf0f4a 0x16d433b821b092e 0xab41b085fb02c2) (w 0xdbc3b38777067a 0x236c3d68bcf0f4a 0x3092634cc650f36 0xa042e0863d08c6))) (q (q (w 0x1e14632879b0392 0x236e46d87ad18d2 0x9c2581cb030dd1 0x31a61078213014e) (w 0x78263dc18d0306 0x236e0c4818311b6 0x6240c1814f03c1 0x124422387a898fb)) (q (w 0x181411f863d15ae 0xe5419683cb105e 0x10a425a87910a46 0x31f43968bcf0f4a) (w 0x72421e843f0886 0x724633482f91b6 0x236c41784cf18fb 0x15ee2bd8596905f))))) (q (q (q (q (w 0x316263fc4db09e9 0x79c10d4c59954e 0x3162641c2131903 0x1e9426286590b8a) (w 0x2f2c3a14c598a62 0x59c0b5842b18b2 0x14bc3d281e10f52 0x7240c481830a62)) (q (w 0x20bc3c288db18ca 0xb1424089d682cf 0x1f1427f862707da 0xcf41ae85f30bee) (w 0x1d9c1ee82ad052a 0x31943cd84290f22 0x12d4291839503c2 0x2f443bb8bcf0f4a))) (q (q (w 0x60c417878502ce 0x236c0c4843f0886 0xdbc581878482cf 0x59c3d684630392) (w 0x259a0b5cc650f36 0x208c3b3882f867a 0x2c0e1ee89330c46 0x318c23184290f22)) (q (w 0x1e6c0b387ad11b6 0x5ac3bb416798ca 0x1294107416782ce 0x236e02d815a82d7) (w 0x31ca0b3c16718f9 0x12f40c6818904e6 0x18d62ce86349797 0x31661b882ad0eed)))) (q (q (q (w 0x215a631c10d03f5 0x293c3744c7d88ce 0x2f3c3d28c790f5a 0x1fdc3564a4f810a) (w 0x58c0e48a4f18f6 0x8fc042816702ba 0x1d9a102c767040a 0x1e6c1b787771406)) (q (w 0x2f3c3d2813318ca 0x4cc0ef47f782ce 0x81410781df83ce 0x58c0ae87f70f0a) (w 0x77c109420582ce 0x59c0ae8163040a 0x59c099893a82bb 0x5764c2815d0e86))) (q (q (w 0x58e3a1809711ed 0x5760c4815d18c1 0x59e220843d07f1 0x12dc20c804512c1) (w 0x1e6c0128784808b 0x1d0c1368c4d071e 0x60c11482270e5a 0x77e220818d087e)) (q (w 0x1b2c102c0930181 0x24a43c2838f0ece 0x15ac41581df0d5a 0x16ec2df85c30fa6) (w 0x141c622823f04fa 0x77e3d48443087a 0x11040c4843f0089 0x1b6e36d87f0808b)))))) (q (q (q (q (q (w 0x77c1128b9f0e85 0x4e40ec84fc83bf 0x1cb4022879b0fef 0xab41b141df83be) (w 0xe7c07e86730bea 0x12e43d6877708c6 0x18541f640fd896a 0x111c1ee82950bd2)) (q (w 0x1eb43c882ad08c6 0x2d0c6038c470f36 0x77c3b3836f0eee 0xe5441488c29277) (w 0x1bd43d684b50a46 0xcf4196879b055a 0x1e143b38777004a 0x1104221837506e6))) (q (q (w 0xe7c3bb46f5887e 0x12d425c892d0f5a 0x77c62284d5047e 0x1ea407e84d492c3) (w 0x1104012879b12c2 0x164207ec1df087e 0xe3c3cd86cb055a 0x10f422185071686)) (q (w 0x1ddc3b386f50d5a 0x77c07e878506de 0x77c49d87a883bf 0x146207ec0fd0f0a) (w 0x1e6c231876713da 0xe7c220843f004a 0x14b43d683730eee 0x77e07e85330f0a)))) (q (q (q (w 0x17fc249888b1265 0x118c19683cb102e 0x2b244944591873e 0x21da37ac29504d2) (w 0x1b2c37a8743012e 0xcb43c882951326 0x77c3568767188e 0x134407e85330f0a)) (q (w 0x111c40741df81fa 0xf040ef85348deb 0x4340b7481781fa 0x25862da87f09277) (w 0x24224f6cc4f0cf2 0x110421f84190266 0x2b263e68b26949f 0xa5449489750c01))) (q (q (w 0x1ea42988785179f 0x31863b380fd03be 0x3184623cc470f21 0x31c240bc81718c3) (w 0x319622082dd087e 0xf744eb888d07d9 0xa54632879b08c6 0x1e141b78777088e)) (q (w 0x77c3d48767102e 0x205e6238c610f5a 0x764396893b07dd 0x5741ee844718a2) (w 0x13643f086710f8a 0x1cb40938166911b 0x27b409c87910e86 0x16d410f8133111a))))) (q (q (q (q (w 0x12dc3cd87e10cf2 0x31843d684d9102e 0x314240bc1df0f52 0x114396879b03b2) (w 0x205c0ef87a9044a 0x1e6a446cc610f5a 0x16d4527893b93da 0x1d0c12789810cd6)) (q (w 0x136440b84cd111a 0x77c3d48c610f5a 0x764620488d81fa 0x894022872d0f36) (w 0x1eb440b81df0f52 0x1e440b3810d18c2 0x106449d4045911a 0x1143a18c5b02be))) (q (q (w 0x1eb4446879102ce 0x1ea440b84cd18c2 0x110421f80fd03be 0x3f630d83ec808b) (w 0xe541e7892d0f09 0x11421382dd174e 0x10f42838c45047e 0x118c581415f8886)) (q (w 0xa54134816282cf 0x1d9c1c987850d5a 0x59c3bb836f06e6 0x3114283815f0f5a) (w 0x10f417082d70886 0x10a43c884270f36 0xa543b3415f808a 0xf2c30087c507da)))) (q (q (q (w 0x111c3cd83dd065a 0x10a43c8815f0f52 0x109c2218ba7072a 0x1ef20b1c2dd008a) (w 0x1ddc3b38295172a 0xf740b1878517a2 0x57c3d484470f36 0x2e9c1ca84290f22)) (q (w 0xb7402284270886 0x189c33a87e082c7 0x25c516416789b2 0x313c14a8b9883bf) (w 0x111c0b187ad0ece 0x1e441ee815f0f52 0x114213879b0852 0x58e427893282bf))) (q (q (w 0xb5e1f688470585 0x57a16ec4db10ad 0x57e022872d099e 0x862170c3a70dd1) (w 0x76443044cd83ce 0x2b8a40bc32d02be 0x144440b8395099e 0x2182022c045096a)) (q (w 0xcb402287ad05c2 0x215a022c15f03b2 0x2b6a170c44b0892 0x16c0af881783b2) (w 0x17a42b3415f82be 0x211e49082828bd3 0x1fb4427c7ef0d79 0x20d44b348618f76))))))) (q (q (q (q (q (q (w 0x232444b488d89ea 0x24860b38a609193 0x1e140af83750d59 0x18944994045808a) (w 0x225c46486730932 0x7ea0afc2ad08c6 0x30144c048c98226 0x313c61f853c9277)) (q (w 0x313a516c1d90272 0xa541aa4a139426 0xfc458e83ec949f 0xe8c236851295c7) (w 0x2c0e14a8abe8a27 0x74608881d102b5 0x2c7608a829f07e1 0x10f422182691751))) (q (q (w 0x3016234848e9733 0x1b2e3658b990e85 0x2e662cb81370a81 0x31ca61fc1d90921) (w 0x1146334c41897a 0x1932396c72d03b2 0x1143d284c717d2 0x2f462978bd0988b)) (q (w 0x19343fc8b6d0a2d 0x1143d28c47898e 0x31143bb8bd10f5a 0x125e8c7a90f0a) (w 0x95401c83450036 0xd8c1af8aa5049e 0x15c42e280c50506 0x19343e687bd0cb2)))) (q (q (q (w 0x1143d28bd1098e 0x6c2a04c458d5a 0xd7c5528039068a 0x314555859706c6) (w 0x19642b885c50866 0x1ab4263864d0f9a 0x7545e880450f4a 0x225a1b1cc45039e)) (q (w 0xa54548489789b2 0x20f41fe4c4587ba 0x75413d47918f22 0x9cc620483d84a6) (w 0x1fe43dd8c418f5a 0x6340c484c70c9a 0xd8c3bb8bd10f0a 0x1e9459280450f4a))) (q (q (w 0x24c3654363808a 0x1e143d480c1012e 0x1e9426586590ae2 0x1b2e3b386ad008a) (w 0x22b23b3c1cf10ad 0xd8a3d4c039006e 0x154c32b48ad98ba 0x1143d28bd18996)) (q (w 0x1522365c6cb18a3 0xa343c84c5b8076 0x62463f8abf088e 0x1cb4220843d031a) (w 0x2db44c1443d8d96 0xc1c3d485410bba 0x22404a8361018a 0x15c42da83630866))))) (q (q (q (q (w 0xcf432687cd0cb2 0x208c3ed8743087a 0x1ab436584cb0c9e 0x15c406080450f4a) (w 0x1ab43bb84cb0cb2 0x1602219c0450f4a 0x5040f5843d8b26 0x291412a80048b27)) (q (w 0x31400d87a904fa 0x15c42da85c50182 0x132c32687cd0cb2 0x1143d286cb0d5a) (w 0x5b2219c7770866 0x11c116824f18c6 0x7a410e80c50266 0x15c42d4843303ee))) (q (q (w 0x57426586590b6a 0x1e94365872d0d5a 0x118c5b2415d808a 0x221c24184f4845b) (w 0x145436580450f4a 0x1f6c3fc86cb09b2 0x1e94262864f0c9a 0x6246208433808a)) (q (w 0x5760ae8785031a 0x5720c4c43d0281 0x14e4291443d915a 0x1eb421e8777097a) (w 0xe5421f84430866 0x5741e084f106c6 0x1f820aec0450d96 0x10ce231836393c6)))) (q (q (q (w 0x1143d289e90dd1 0x1ddc1b8815c887b 0xcf44c1443d887a 0x10f621e8784887f) (w 0x87a221c5810281 0x1e6c45f86ad8266 0x16d45b482a518b2 0x1c440c184c90cb2)) (q (w 0x1eb40ae8441031a 0x10f43c280450f4a 0x171412788a6808b 0x1145e5877682bb) (w 0x1163c2843d0f5a 0x2f9a0c1c493080d 0x304c32b418d8742 0x110614a8a28887b))) (q (q (w 0x249a365c2951041 0x112374cb89093a 0x76c140404598a2 0x16a441186e88e23) (w 0x1cb604e85408dd3 0x4462ec81110b35 0x1d0e1868303091d 0x1dde05580a50bf9)) (q (w 0x266a3c2c25509f1 0x2e343d047918a5e 0x1e6e3c086c70f3e 0x3b23d2c4db1141) (w 0x137427b47ad871a 0x228614782ce9043 0xd541b082bf0185 0xafc06248ad867a)))))) (q (q (q (q (q (w 0x1f341b086590ae2 0xd4419e84c90c9a 0xcf4264864f1046 0x278e04b86d8924f) (w 0xebc26c843f059d 0xa9c1674b698752 0x1ac42978b8c96db 0x1a7435286b30d26)) (q (w 0x5460a88a0c971b 0x2082506c1eb0b35 0xa9c6154bcb848a 0x10e43224be7852e) (w 0xc242434c138876 0x92c1004c418602 0x1f343de410f821e 0x39c26f864498a3))) (q (q (w 0xcf414a828f17ce 0x11ac28c40e7811a 0x317622b83fc98b3 0x9e2450c8a106a1) (w 0xabc5f340e181c2 0xcf41b08be7851e 0xc1c1b04c61811a 0x3196157836098c7)) (q (w 0x319e25d84751161 0x63a097c457025d 0x1142a5418f808a 0x79602281e48a97) (w 0x23624d5c0451355 0x11446e48d9808a 0x36022800c91bb 0x5a009c0450025)))) (q (q (q (w 0x11437c4017808a 0x2fae0228bea8df3 0x263a61bc045186d 0x343244045808a) (w 0x31c622383f2931f 0x193c639c823105d 0xeac3764c79898a 0x32161d886ec98f7)) (q (w 0x184a643c89b0d69 0x322600680170026 0x249e51789270d35 0xb0a12bc1e904ad) (w 0x2c9a181c3070606 0x4c4c74c8b901a 0x414109498f802e 0x8fc32d4c8d8212))) (q (q (w 0x122232dc2171402 0x5c2f04c8f8c7a 0x7bc3a84c91801a 0x32561088c93894a) (w 0xd824f1c9e30d29 0x22406285490072 0x125c0fd4c97867a 0x325c17282ce9933)) (q (w 0x1f3432c857110aa 0x208c1a880210c9a 0x163419e84c30c9e 0x27c42e86b085cb) (w 0xb3c2b28c97148a 0x208c1a8802118c6 0x19642da85710c9e 0x130c32687cd03ee))))) (q (q (q (q (w 0xd4242ac58d067a 0xcf41b08823057e 0x15c434a8c97818a 0x193c32687cd0cb2) (w 0x215642a83ab0986 0x21742b28a45013d 0x1f34631409f859e 0x159619e84c30c9a)) (q (w 0x29142b0803b043d 0x27c3d2825506c2 0x16d40fb8565013f 0x8432687cd0cb2) (w 0x130c327882306a2 0x158605d858d067a 0x87c5228c5b06c1 0x321463d8565859e))) (q (q (w 0x19642da88550ac2 0xd44010864d0f9a 0xcf4261864f1046 0x1fa421f45618b1a) (w 0x16361478350887f 0x158419e87a59046 0x2ed22b0c4c30c9e 0xfac08e47e9884a)) (q (w 0x2eec127819903f6 0x16a4046825703d2 0xd441a987db0cb2 0x66619e864f1046) (w 0x1b6212bcc970d39 0x95c05d809f0762 0x15c42da8a2f0332 0x8432687cd0cb2)))) (q (q (q (w 0xcf4411835306a2 0x10fc2b084c30c9e 0x130c32786590b6a 0x4740c8827a813f) (w 0x92c2cd411d83f6 0x1fc43a341998482 0x130c32c85b5013e 0x95435c409f8ac2)) (q (w 0x1a9404b873a84af 0x10fe64c84f887d7 0x11cc5f5838b17c9 0x12ec458899b08ea) (w 0x158629784e30d32 0xb961ce839705c9 0xd4242ac52f190d 0x193c4118c5b97ce))) (q (q (w 0x1aa2631c33d0992 0x318c1be8561164e 0x1f34359809f072a 0x1a9419e84c90c9a) (w 0x22c32687cd06c2 0x27c2788bd1171a 0x193c411835303ee 0x178a1bec33d0992)) (q (w 0x8542a383df03ce 0x49c13482af055a 0xdfc42a877f0d86 0xcf41b084e30756) (w 0xb9404f836118c6 0x84042864d0f9a 0xd441a980890126 0xcf4264864f1046)))))))))) (q (q (q (q (w 0x9a4640821485cb 0x16d43cb86d1024e 0x21404982e50cb2 0x1324327882306a6) (w 0x27c19e8c7906fa 0xeac2b242e5924e 0xf741f8437d8762 0x215664982128acb)) (q (w 0x7542294927824e 0x22c42308487091e 0x1504394862d0976 0x13c415e82af055a) (w 0x18f432687cd0ff6 0xa3c51784c90caa 0x14bc44d86b90116 0x28bc399872509c6))) (q (q (w 0xff2316c021072a 0x2e0c4938a010a0a 0x3252631c223024e 0x318c3bf852f0e6a) (w 0x49c6414c638446 0x18b41118c630f2e 0x132432c85b5072a 0xd4c1a8828d010a)) (q (w 0x31e4264864f1046 0xb9404f833d17a2 0x1a4c04d869c813f 0x25c35342e5913e) (w 0x1bc22e462d8e7a 0x1b6076850d00da 0x16d4147837d0db1 0x8432687cd0cb2)))) (w 0x193c411835306a2 0x2dbc19e809f0992 0x43 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,4649124500410211164245),(18,9187550532977523703905),(19,8560118009301034123397),(21,125355601207437),(23,8412562077158187901096),(25,8707908163813707972805),(34,1040433780048076967),(40,10920927381589449711621),(44,616568497283720817802066059390),(49,562996688168853533),(54,5132068668660404439587100711616657),(57,887303695062114436),(58,7674638256168252801039),(59,92368640614409),(63,62870636581021727692275848),(65,12081062043),(67,1823973793681547270),(71,71637267518359673010102420),(87,689133764974657566),(90,14362542231),(91,8412399896437801525272),(92,14362534021),(94,153940822007828),(95,187468410421256),(103,463926292795531300),(104,216195324652494868),(106,262466865186095392525568417819),(107,3137893),(108,229253879316500),(109,2793520),(110,37887460549781589250162963966414004372),(112,1441178270984003605),(115,562167573797974272427183335767455540879366),(117,1153060607526084765),(126,1914089222039158852),(127,9445872513899069669533),(128,23623114769),(129,131406002446470),(135,1387137825308483604),(136,2150185509078721687464053985058853),(141,10773132750418941878276),(142,6491133674458093668285303511728134),(143,10773348927599370608644),(151,76473302878739515617616004),(152,1026915284316102788),(160,10847144907794660253702),(165,1720444884831887391),(166,126455515504774),(168,108202919603131817482592293),(171,609136625549358436973200851078),(174,238052656455721),(175,572024229798330455),(176,3514711),(177,1661888742552256599),(178,209462670016580),(179,197370861035623),(181,1112492474403037348),(189,1806001728584532012),(193,1612356293946564646),(196,262474118076930293647676858374),(198,1540401503373287455),(199,102266259734690),(204,1819512527668027438),(210,102266662445202),(213,8744747577974843482260),(214,18858385488),(217,1612464595372122159),(224,8560320698774472663204),(232,1333121018059104264),(235,175925887311889),(239,15384967400829514850329),(242,1139514621251829917),(250,1144052860663316666),(254,1697926886695206991),(255,30528992813381748808515604),(258,153937332379673),(278,69827377963111),(282,1135011022027194523),(283,1044961022799618212),(285,139654017376430),(286,1108009767241474203),(292,208915598368797),(299,756690507694317608),(302,307041168527758110209454997532),(305,3579060210201847570461),(309,69827176439902),(311,19931537416),(314,2080959),(315,572025879535591472),(322,887298196832829572),(323,896305396087570564),(324,950348591616016516),(325,124804368744580),(337,13691822212),(349,26391030841369),(354,1477236208819634246),(359,1837526928123871308),(361,923326993851793540),(363,3984951637365066612804),(364,932334193106534532),(366,309522188201359284754597658668),(367,986377388634980484),(368,32947139749155317058322478),(369,119860593524899),(370,810733705034899477),(372,7220800292717316084018185115123748),(385,180326282944580),(389,227057674674255),(392,1544795152240623686),(395,2751774745),(408,24696963089),(421,69827377815600),(422,119861130453138),(433,14094924830807067254854),(446,6937351639313267713780327999856644),(461,193520556793887),(484,228704928907344),(495,222108194734179),(497,15436906723),(501,8264952076524132671509),(518,1121519466946756632),(519,619042261483807790925434208406),(521,1040454673118060696),(525,1071984270166769830),(527,1031423831812808851),(537,1720571878760570950),(542,25300836446),(543,14020912673427993042980),(544,15385431335370928988245),(545,14462706746241732370438),(552,1603350193599430733),(553,13429788191944442740780),(557,9335097462319832473764),(558,130307430383788),(559,138554371571884),(568,13503584176538181550126),(573,139654017630382),(574,131407076245678),(575,139654017433774),(591,1945622115810689074),(614,20805214246),(629,1144051209650290712),(631,126456656355462),(638,393254),(639,3481929),(649,14093884496543895789647),(653,9482775003198496850098),(654,1720563082667417631),(660,27917778992),(669,213856219611140),(670,1333091880732508185),(671,216055242866692),(672,218254266122244),(673,562996686692458516),(674,1751958533056086060),(675,222652312633348),(676,224851335888900),(677,76171514145718916993065096),(678,3481897),(679,2550341640),(680,2810167),(681,3514465),(682,176478864670768),(683,2793753),(684,145686498689028),(686,3350793),(687,3547409),(688,631425893117043759524246388760),(690,1603338098971279396),(693,3449113),(695,3514649),(696,3547417),(697,3547421),(698,3547423),(700,3219749),(701,1319612968828518444),(703,3350821),(705,3252519),(709,3449129),(710,186922681647181),(711,2695465),(712,69825901371479),(713,262474117818675876615743135750),(714,1751958535203831884),(715,1783483730447679532),(716,1769972933713313868),(717,1819512527466643500),(718,1842030525603495980),(720,1771072098453726330888),(721,562996686222671901),(724,3547445),(725,4612235510914549719069),(727,3449143),(730,3547447),(731,1612345298024710185),(732,80273342496875),(738,3547457),(739,216060880781411),(744,3023177),(745,154487222845510),(746,2941257),(748,1824016129241759820),(749,218259904036963),(750,1783483732595425356),(751,224307217989731),(752,756685010740740136),(753,1878068121400131634),(755,2941269),(756,1265571975343562822),(758,486444290798141476),(760,188571949088836),(762,3449175),(764,463918595878469670),(766,1026900988382969956),(771,53331683147824),(772,80273342496852),(774,1134987379439861884),(775,1143994578694602878),(776,963850593599782998),(777,1035908187637710950),(779,11363577184513824161817),(780,3449189),(781,3481957),(782,196268530483268),(784,238051180060713),(786,3449191),(787,3481959),(788,15033098265),(790,8412526029114077519893),(791,37480722248671019093557292),(793,684627416702812184),(794,1652879341253935148),(798,3481969),(799,6936804533563037032601),(802,1860053722890649650),(803,1008886589873487968),(804,810728206269186100),(805,657604719426961424),(808,3121529),(809,51682885672980),(813,940903648092014385185976123517),(814,8120664112),(816,1878069769795043388),(817,15385039458423552778281),(822,572017632124469296),(823,68915560935102388437680265),(830,1117012568181407864),(833,68726255165481),(839,53332622893126),(843,16913375373),(847,3547186),(854,2539687),(862,3137586),(869,1603336998386032676),(873,9224493560170953719986),(877,491573),(884,1950287892530503709),(888,1148557009912176828),(890,563005484463439932),(892,1148541615004549255),(893,77380661434351023514378446),(895,1024045),(897,77682819084263437972709545),(899,572010484829126687),(901,572025878461734997),(904,2621457),(905,9335097462319832539309),(907,11363649242107861958661),(911,9445872513899271258316),(918,14647097629632178044934),(922,1548409),(929,202316515500080),(933,991292),(934,563005483322056712),(935,1035926876180766772),(936,9445881522749001416890),(937,1035926878865449012),(938,1144039658134085701),(939,1116972980930379896),(940,991249),(941,4026966036),(947,32039854985043497118474284),(955,8412530535465772695652),(962,208915598884893),(968,9408979023552627589310),(973,633894820027031418338370387996),(978,229253879316557),(980,1540401502701559815),(982,68009641365157813406564492),(986,1540287703718486098),(987,2892057),(988,6936804533563372576901),(989,210015244755038),(990,188022797295701),(991,14021056788619290386500),(992,68726255427620),(993,210015244501075),(994,3416421),(995,4058770140507771895876),(996,1540284404713701407),(997,1387155418501259289),(998,3383639),(999,391858252256149512),(1000,1612459098283761702),(1001,3383607),(1002,2582850441485029261320),(1003,3556974612),(1004,5704687641),(1005,3416445),(1006,563009333559427132),(1007,1071984270166614182),(1008,210015244730471),(1009,66498963579883003948712076),(1010,423386199433093140),(1011,423386199231766545),(1012,1040457421158686884),(1013,27717001310),(1014,23019380830),(1015,188022797295667),(1016,2539573),(1017,1148557009039925468),(1018,186922815889428),(1019,843817),(1020,3383679),(1021,188022327517254),(1022,69824827531295),(1023,563017031013466192),(1024,1387154318519672857),(1025,9445872477612233072813),(1026,1148557009912430812),(1027,71334740735372763992096820),(1028,1612349146651205702),(1029,3137657),(1030,2810197),(1031,4612172462718186045500),(1032,1153061709319733436),(1033,1130506872912519316),(1034,3137889),(1035,2751668232),(1036,833250051756556328),(1037,76171071437359852419358856),(1038,2941271),(1039,391859901523238932),(1040,1711436585125773371),(1041,3416405),(1042,2892117),(1043,53332622893138),(1044,188572754493520),(1045,3514721),(1046,2892097),(1047,186923755429973),(1048,69825297309781),(1049,20737130544),(1050,3121493),(1051,4685936918815998263337),(1052,3579091735399239286804),(1053,1153061709319864508),(1054,21475860525),(1055,3137857),(1056,1148557008301686972),(1057,27716370470),(1058,3355836454),(1059,270242367599181832),(1060,382851053672497160),(1061,1387155418031357977),(1062,210563859578960),(1063,210579428720727),(1064,1153060608666992819),(1065,2547760),(1066,633902378470167534939766292628),(1067,32039854985043497118449708),(1068,846777897163399315),(1069,27918082128),(1070,8389599261),(1071,227055460081702),(1072,69827377741911),(1073,3416373),(1074,270245118056013844),(1075,2793781),(1076,25692699239112873404039188),(1077,2924885),(1078,30528992889958886600376340),(1079,896308140906790962),(1080,9334881263146218266772),(1081,1026904286313685016),(1082,3137584),(1083,436895898468384788),(1084,3514709),(1085,1148557009912398008),(1086,9445854497302006636713),(1087,1044936279962443912),(1088,3449209),(1089,210015244501051),(1090,21476384816),(1091,991280),(1092,66526158405652),(1093,3383655),(1094,4612235516962333696082),(1095,210015244501083),(1096,9335052421375286984858),(1097,454911396825137160),(1098,1531270607113969684),(1099,1720444885033345118),(1100,70126220762169645747732615),(1101,9445872513899069612189),(1102,1720563082667475031),(1104,123322977864093342544576590),(1105,68726255525948),(1106,197370861011054),(1107,21475328041),(1108,1121523316177813670),(1109,4026941478),(1110,103375702624076647056482324),(1111,3407932),(1112,9408979023553500029150),(1113,3121212),(1114,8389492796),(1115,21475328017),(1116,26391030841352),(1117,391858252256002086),(1118,9076816018191838306482),(1119,631419243840446821342454792354),(1120,3375152),(1121,1540282755446382662),(1122,1333156202632519718),(1123,3137879),(1124,11363649245956354228265),(1125,3449161),(1126,53331683229764),(1127,9445881522749001547998),(1128,170982581944430),(1129,68725181423641),(1130,32039670540121858879045636),(1131,11437458763888224944132),(1132,9298203974172413624516),(1133,1333091880732491801),(1134,1139514621721690274),(1135,3800421137434477273108),(1136,28723085360),(1137,229256563998780),(1138,563017030140936221),(1139,563017030140821564),(1140,169328817643556),(1141,47834259308582),(1142,114861087508179586625536036),(1143,12618144956902162448454),(1144,3136315825085141385224),(1145,572010484829143110),(1146,2793801),(1147,53332018757652),(1148,810701265616691252),(1149,13135613059885548470292),(1150,684616968859017240),(1151,9335097462319832735908),(1152,5172633493308538060460039984529478),(1153,1333121018595975206),(1154,1148555905367113890),(1155,22884327444),(1156,20804182054),(1157,229253879316548),(1158,2695216),(1159,1603340847750471748),(1160,671089676497059908),(1161,1878060425020088388),(1162,436900846740586566),(1163,210015244755054),(1164,46734747312148),(1165,188023401275411),(1166,208915733127276),(1167,38388006850642804537008153),(1168,572025879065829446),(1169,23623114846),(1170,9335160511064878760114),(1171,5192928284427870871782033651474580),(1172,2883681),(1173,2891836),(1174,6510329916),(1175,3407969),(1176,68725986926652),(1177,1612349146651181143),(1178,15033630807),(1179,1062975421308764229),(1180,4612235504316674703380),(1181,563017030409093168),(1182,55528894308390),(1183,4686035991410395021332),(1184,170980367065158),(1185,2621481),(1186,101716705206406),(1187,197368176328774),(1188,1531270607113789465),(1189,162730472685576),(1190,53332622835772),(1191,1711436586065690677),(1192,23018749990),(1193,572013783364026406),(1194,208915598884909),(1195,3514697),(1196,115466436739914813580197948),(1197,21542740048),(1198,238045945298952),(1199,756674562896945192),(1200,3547189),(1201,193520556818449),(1202,12101519022650443743240),(1203,186923755413586),(1204,3221430292),(1205,14021056788617746677780),(1206,208915598884965),(1207,187475122143333),(1208,153934379556884),(1209,1603350193599430724),(1210,1878069770868924484),(1211,810717758425391156),(1212,180326417072136),(1213,24763965520),(1214,1477219165248233497),(1215,1026919676791791668),(1216,1711436586065633340),(1217,15385147574503101579341),(1218,2621617),(1219,186926976639044),(1220,810727104274112564),(1221,3547433),(1222,102767107193236858792738836),(1223,981897982156111924),(1224,53331683229704),(1225,3579051200253008257049),(1226,1044961022799282245),(1227,53331683213320),(1228,1044961022798503973),(1229,9445881522749001416894),(1230,20804755494),(1231,12987264502454421159976),(1232,3984951637364395507720),(1233,4612235516961259929620),(1234,27917492244),(1235,25568682004),(1236,114861087508179586625601596),(1237,851279847053607069),(1238,59380138115120),(1239,53331011903513),(1240,55531847458886),(1241,1130506872711053460),(1242,12819218605),(1243,2531609),(1244,8560320698774472466596),(1245,188570942341128),(1246,828761849185280148),(1247,47834460266516),(1248,46734747500564),(1249,9445881522749001547966),(1250,117661570228358),(1251,109413085282471),(1252,153933305774085),(1253,7221171720671603680784827072421956),(1254,188022327394355),(1255,56630687997972),(1256,1720444885033213983),(1257,21542150152),(1258,2629729),(1259,1612349146651205719),(1260,794684),(1261,68727664902204),(1262,6510215216),(1263,794665),(1264,1400642026651025416),(1265,810731501514899477),(1266,1535786853340037188),(1267,69827377963068),(1268,69827109249055),(1269,66526762426453),(1270,69827377815605),(1271,69827377963102),(1272,9076843046387410583663),(1273,126452360929364),(1274,126458199326803),(1275,572025877991956511),(1276,186926976639058),(1277,9076843046387410083975),(1278,1022420481855627428),(1279,180324470497288),(1280,1022418282630906004),(1281,56630687997990),(1282,1144031961552838694),(1283,1135011021691650204),(1284,55531646148693),(1285,69826371108912),(1286,1819512526996881452),(1287,1657394489109307440),(1288,29058629680),(1289,572025879065493552),(1290,46733807788052),(1291,1612345298226176038),(1292,208915733127228),(1293,1135033560404377661),(1294,3547184),(1295,1135032458745126981),(1296,382843353399721992),(1297,382843353668198408),(1298,29058342932),(1299,1603372183831986244),(1300,126037453499358650271703108),(1301,77380587620352029118365877),(1302,572025879065337881),(1303,991273),(1304,210015244525659),(1305,1139540462862303411),(1306,1657385142790520909),(1307,1612349146651205673),(1308,24696938544),(1309,1026940575633997924),(1310,24763375624),(1311,153937332346899),(1312,8523620443),(1313,2539579),(1314,2539539),(1315,1878082963934691396),(1316,193522570109019),(1317,9335079445721964462180),(1318,130307430523052),(1319,1531279404348096532),(1320,2539603),(1321,5704458260),(1322,846776247694557221),(1323,1153060607593251003),(1324,29058474009),(1325,66527097954324),(1326,1477236208819552264),(1327,572010484359102495),(1328,1612358492500041798),(1329,55531847098393),(1330,12101519022650443505689),(1331,202326045212752),(1332,111230621286068629181153360),(1333,23623114829),(1334,24696938576),(1335,3137817),(1336,238050575900698),(1337,23690469470),(1338,14020660528478205673532),(1339,25502392427),(1340,208915598377019),(1341,68726255525936),(1342,1720444884831576111),(1343,25636626539),(1344,1720545490481061935),(1345,195720251220004),(1346,1139542110049312935),(1347,20804149295),(1348,208928685137965),(1349,1878069770868924493),(1350,25502392379),(1351,14021128846212858519629),(1352,563016480653590596),(1353,1612345298024915023),(1354,66522131365896),(1355,25300246536),(1356,8120377352),(1357,2539619),(1358,1603340847884836932),(1359,77380587498732848476881044),(1360,210015244607582),(1361,1603340847750348851),(1362,8120377364),(1363,2621629),(1364,108312969494662),(1365,21475860539),(1366,846776247694688277),(1367,6936791021115223023769),(1368,20736843796),(1369,195720251220036),(1370,210015244632123),(1371,14021056788617746849869),(1372,1819512527466668073),(1373,981902380337037398),(1374,3547196),(1375,186923084324932),(1376,4026736660),(1377,227057674862686),(1378,154486752968712),(1379,1477236207812411397),(1380,227056064061522),(1381,180333127974920),(1382,2941239),(1383,14942434715138039472204),(1384,1878047779361161236),(1385,194072326029406),(1386,229255355867204),(1387,1148557009912430780),(1388,6510329897),(1389,3221430280),(1390,1032519071120181582840877195332),(1391,1657393389127729200),(1392,5704491033),(1393,881501563282706316697627066372),(1394,103366442524835),(1395,14462706768234515324934),(1396,609136625549340423124380074134),(1397,126037305911864475387600964),(1398,1878060425020194884),(1399,3383346),(1400,491570),(1401,5132058759699407531524040141357188),(1402,74357498236005667501834374),(1403,6912606249),(1404,194069507227668),(1405,436900846606368788),(1406,77380661420849021262217422),(1407,77078356174455572153204908),(1408,572024230268117086),(1409,186923755462741),(1410,194072326152286),(1411,15053002578593220976646),(1412,18790686727),(1413,153937064288281),(1414,812187196989031197201966596121),(1415,574473698510493251341944684678),(1416,170431214927919),(1417,170431214927879),(1418,6287809451552326234636451158573060),(1419,8560118005450527875111),(1420,828761849185075237),(1421,1585320400517718047),(1422,13134536697925339521029),(1423,6789217039385266790485),(1424,68727597588540),(1425,9408961004756541432034),(1426,8120967262),(1427,188023401275474),(1428,572025879401390160),(1429,75566940541931965434445970),(1430,572013783833829458),(1431,1603411766250586180),(1432,4686035998008270037021),(1433,53332153090079),(1434,7248551953),(1435,196819494387791),(1436,210015244574814),(1437,1720444883556900895),(1438,60479649742896),(1439,454916894383276052),(1440,195719848419405),(1441,1153058409375654072),(1442,1585320400987488287),(1443,549505681570021429),(1444,1531279404347662361),(1445,1121526065091354820),(1446,1121523316177797229),(1447,1121527164602982497),(1448,1153058409308528824),(1449,1603350193733673028),(1450,1008927827197288604),(1451,1148557009912316094),(1452,3800484189481279455252),(1453,180324470562833),(1454,226504764604424),(1455,32644723813297375276466196),(1456,186923755413524),(1457,1603340847884836900),(1458,69827377963118),(1459,139652338819167),(1460,1032565307883643844397829382229),(1461,8120582182),(1462,15053020595191357734983),(1463,991285),(1464,9408884439712303276198),(1465,1135037410910355612),(1466,4612122914325856288828),(1467,153935184896025),(1468,671084178938839065),(1469,188574767784023),(1470,1121523316177100897),(1471,193522570109015),(1472,25692699239116721896177684),(1473,8449455562006065258644),(1474,21475860533),(1475,66526158405700),(1476,1387155418031472669),(1477,70126147096801536703266948),(1478,45943830283361617287807000),(1479,2809906),(1480,9335178538108174377117),(1481,23018545172),(1482,1544794052594778180),(1483,9187325324955051303060),(1484,262460819450183666109136388100),(1485,9408979025203304448222),(1486,2793569),(1487,1024053),(1488,841837009667789180456776400902),(1489,9335097462319832400004),(1490,18790686737),(1491,77380661420850670529659086),(1492,9335178530961348853917),(1493,24092491814),(1494,1126035161941164083),(1495,1878068121400131637),(1496,8449437547608159887508),(1497,202315508604967),(1498,1044962122512498852),(1499,138554371571901),(1500,202317522141225),(1501,208915598770229),(1502,193529012559952),(1503,911161349673182041492402323532),(1504,572017632325910608),(1505,1062977070777794597),(1506,193520556761119),(1507,70126220762165797121491079),(1508,69825901346857),(1509,208915598770235),(1510,210015244722286),(1511,68726255525973),(1512,991329),(1513,153937332576281),(1514,314468810017979606455237853228),(1515,119860593524820),(1516,815235655193903188),(1517,139654017433777),(1518,8449455565305607004329),(1519,9408911461862038323398),(1520,71335183677961894102401192),(1521,1121524411662123108),(1522,981897982155882520),(1523,32039855025580842439712786),(1524,27716730967),(1525,77380587633858430155210914),(1526,2793783),(1527,1720563082667499607),(1528,2547809),(1529,15906414724),(1530,170980367065173),(1531,51682885673013),(1532,53332153114655),(1533,76776087826073664924418232),(1534,6493907013966452818001),(1535,3800470679781909250086),(1536,1603336999258464292),(1537,15906414729),(1538,1657394487230062640),(1539,1148554809748234424),(1540,1697916439925268548),(1541,59152836575139768046038293449271525420),(1542,136894969708568),(1543,53332622671920),(1544,30829305680793252013326340),(1545,227056332455986),(1546,32038674249289996760563716),(1547,69825498415135),(1548,55617081717386495296479377),(1549,6789194545579271716903),(1550,3137596),(1551,161079661477892),(1552,1148557009912447198),(1553,572017632325910576),(1554,202317522280496),(1555,136905774579814),(1556,1008926177124515936),(1557,32039854985043494433767428),(1558,9335047910074916995096),(1559,1477234009930588228),(1560,59243969834169127742054424),(1561,1153060608667254963),(1562,85765463941141),(1563,71939646596761015184359593),(1564,103915929854108),(1565,8560329705974398263431),(1566,262470492295739758670963064836),(1567,202317387923497),(1568,202317387915335),(1569,1540300897388216351),(1570,563016480787832917),(1571,8523817054),(1572,117661570228361),(1573,572025878663061589),(1574,170431214952489),(1575,210015244755047),(1576,227055460081749),(1577,309517956961044677848734318638),(1578,1612349146651090995),(1579,1071984270166507591),(1580,210015244501039),(1581,841831266569084167774582398994),(1582,9335083949869669654692),(1583,12101519022649772417049),(1584,846783026726225688873306333205),(1586,188022327492615),(1587,9408979015306290380975),(1588,623978001639660807331530440857),(1589,188037292810310),(1590,25300754502),(1591,1121520016099434630),(1592,1603350193599184932),(1593,229254953099349),(1594,10773132750418941878293),(1595,1603336999258267693),(1598,274854729056008854737420501036),(1599,208915598770267),(1600,2539699),(1604,1035947774888738918),(1605,187473645461586),(1606,101167217795220),(1607,233653603762224),(1608,8043708269822064246824),(1609,9445881522747390468275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea037c1e51021 0x1cd4420409f8f9a 0x1fa609387e8913f 0x1ba631c74f0ff5) (w 0xd645b3406f8a5e 0x9f40f5825c96cf 0x2a1e0ea8a870436 0x1b428682fd00e1)) (q (w 0x3b410b84ab0242 0x29c3dc8aaf1706 0x27aa036c22304d2 0x4c00c40218042) (w 0x142a00cc00d002e 0x107c325407191ba 0x18403380650d16 0x92c08b81fa8d17))) (q (q (w 0xe3c633806e822f 0x31ee0098c9098f3 0x221a641c467091d 0x15244504c85839e) (w 0x5b2450c0990116 0xd42643c14300c2 0x16042cc853f053a 0x100c0da803b0282)) (q (w 0xcf41b08bcd043e 0x100e14b8c3c853b 0x15222c0c3b30dc1 0xa7261ec089012a) (w 0x1f343278823145e 0xebc1d4864d0ff2 0x130c32c85b5148a 0x11ac28a40218042)))) (q (q (q (w 0x51c2128172853b 0x2ed60938bb49923 0x1222010c02113d5 0x1fe428a49eb88d6) (w 0xa543f4878e992b 0x10e421b89330f32 0xa3451780210e56 0x1e3c0428bb0992f)) (q (w 0x79c64b8ab306aa 0x1f1421c843b0bc6 0x28bc395864f1046 0x130c326888b067a) (w 0x13d25d8c0210e82 0x132432787db086a 0x1e3a64bc0210876 0x326608681271506))) (q (q (w 0x24c10a82690d91 0x325c3d38aa5010a 0x178c0f382230d56 0x326421c833d0876) (w 0x2ec4264864f0f8a 0x84517872b0e82 0x10ec19e8b469763 0x865d880210872)) (q (w 0x109c0abc1570839 0x107411d8418968f 0x1b3404986ae9763 0x202440e8b26992f) (w 0x2c9a40ec73f0e9e 0x2e5622383dd172a 0x1baa64cc429180d 0x24c3594c9b8742))))) (q (q (q (q (w 0x287c1f84c9d8da2 0x24c35a4c9f8f2a 0x24c3524ca18d2a 0xecc3754ca38d86) (w 0xcf457c8b7e994b 0x136412a893895f3 0xa5402b874c9273 0x11ac23482e88e9b)) (q (w 0xd52653c49309be 0x14b44084ca98806 0x3fe29980fe9023 0x2d0a2f3c5e714c1) (w 0x48c22d4cab884e 0xd546328c3c995b 0x16cc4118b6902c2 0x23c25b4c33d0b5a))) (q (q (w 0x85c0b98085008e 0xcf411f86f4995f 0x85c08687c09963 0x2d40538cb11967) (w 0x32c455740b586b2 0x194030875703e2 0x8405380f501a6 0x203e11f880e9963)) (q (w 0x241c1aa4cb5867a 0x2146594cb7867a 0x1abc2238cb5196e 0x32c601082951962) (w 0x1f345f48a8b06f9 0x16ec2de80950fa6 0xdf619e827d1582 0xf3205ac0b51961)))) (q (q (q (w 0x1baa658c3611616 0x32ce3c3833d1666 0x1bd205ac0b50042 0x1b3412a86f5867a) (w 0x259a05ac0b50042 0x2dec3de4cb5973a 0x325c5604b7b873e 0x32e6357823f04d2)) (q (w 0x14640ea830f01a9 0x19dc13f80f101de 0x17ec0b085c50aea 0x33a187c3b30f7a) (w 0xf643ce80c91632 0x1e1c2978c671926 0x32ee1ca8a089633 0x141c38f82f11632))) (q (q (w 0x112448985f28e3f 0xecc18787bd0536 0x138c1f2871e861f 0x259a38fc7870a5e) (w 0x1e7458cc33d1916 0xe2c33e83bb18ce 0xc3c3d8871f070e 0x237413481af0d9a)) (q (w 0x1bac3c38715047e 0x434653430f8042 0x85c0a588830a32 0x58404287c50cee) (w 0xecc3de86530be6 0xeec0c087508297 0xe1c1c5867d08ba 0x14bc420883b1456)))))) (q (q (q (q (q (w 0x1ebc1f2814b0f62 0x52e01087870dd6 0xc3c64b8ac10d5d 0x1ebc0a5823f04d2) (w 0xcf43758b330042 0x1c2a05ac0b50042 0x51445f414b875e 0x1fec59382a50f3a)) (q (w 0x5b2187c715067a 0x49c346868b03ba 0x88409988b70f26 0x1a2e2fd85c50b6a) (w 0x22b2187c7b1061e 0x208c2b7868d82c2 0x86c385c5ad0b66 0x2c9c2e384428e3f))) (q (q (w 0x1f34322822118ca 0x2864335865f0b6a 0x6bc0f3830f09b2 0x97c13282131402) (w 0x53c19e80a71356 0x8fc3c981270e2a 0x19842f98b268443 0xff4212828d0f3a)) (q (w 0x7bc13881a907f2 0x49c19e82131402 0x352187c23f09e2 0x13ec0ea81cf05d6) (w 0x19a413f80e501c6 0x21e41d885c50ae6 0x2144fc86530bde 0x88436686eb061e)))) (q (q (q (w 0x3563c9833d047e 0x18464889cf0f39 0x38e04280a90eae 0x49c20f80d51706) (w 0xa3432d40d58f26 0x16f404287db0cc2 0x49c11f827d1582 0x21448c40e58d5e)) (q (w 0x35435780e5042e 0x843c98127067a 0x319445040d5816a 0xc2c1538b5c81cb) (w 0x79c38f86ae8443 0x85c1078085014e 0x1a2c3de42eb84d2 0x23740f386eb0766))) (q (q (w 0x1c5410b8213047e 0x194a187c793024e 0x1ebc1878085194a 0x1154619430f8042) (w 0xeec1db867d0716 0x14bc0938213124e 0x49c18787b101c6 0x843c9841f0f5e)) (q (w 0x86c0f3820e81c7 0x325c357870b1972 0x1e4c09382eb01c6 0x18fa071c0210f5e) (w 0x115c0c742eb84d2 0x840718cb2861f 0x110e22d818e81c7 0x2d605a80d501c5))))) (q (q (q (q (w 0x23745ee89fd0885 0x3560b98177036e 0x3f2071c96f12cd 0x259c07185eb0926) (w 0x208c4b340e3888e 0xab4530862301fb 0x116e1ba80b48887 0x15ce4fb8c4b0dc1)) (q (w 0x171e21384751645 0x27e1f6809f0c29 0x38a31fc29501c5 0x1832071c295067a) (w 0x1732322c06500c2 0xcf415682c31592 0x28042e389aa8b9b 0x7bc557465b842e))) (q (q (w 0x1e22345c9ab031e 0xcf422d80e3196a 0x1c7e17a845e88b7 0x10a4493c3fb07f2) (w 0x240250cc77f12df 0x5da480c1bd0372 0x70c0df8525099e 0x321c2fe806502da)) (q (w 0x196c3c682ad1202 0x7c4255833d0f2e 0x85c4d58213094a 0x28644b780a7191a) (w 0x29c10b8a0104ca 0x5d40238990837f 0x2dc425382a51202 0x2f8c3c685c7028a)))) (q (q (q (w 0x1b8a267c4b5065a 0x133c15689150742 0x49c34587970efe 0x323419e81bf0242) (w 0x2d41ba8573014e 0x7bc5b941bf88b6 0x2e0c500821307f2 0xd4a267c1270852)) (q (w 0xe7441187cd01ca 0x245430085ff072e 0x2282072c33d079a 0x1f6c1a984f909b6) (w 0x180415382af1046 0x1dfc19683cd01ca 0x133c11f86c506ea 0xfe22b9c33d042e))) (q (q (w 0x2e741a9465b97e6 0x1ea345c33d0efe 0xffc151807305da 0x67c27d81e3088a) (w 0xa2c0a18043047e 0x152c0bb817313fa 0x2a405180cb0192 0xd4c43c86690852)) (q (w 0x15cc04283750d16 0x2d422d81bf067a 0x1e5c4fb86e28087 0xe5c26d88e480e7) (w 0xa9c15788231142 0xcb41e680e50c02 0x1b141ba868b0efe 0xcf40df8043024e))))))) (q (q (q (q (q (q (w 0x85a021c45b016a 0x152a064c0a71356 0x1794445840907b6 0x32443cf82ad06a6) (w 0x133c04280a90c1a 0x5cc09981b70192 0x49c20f864502ee 0x10c38c87950852)) (q (w 0x10e05a833d08b6 0x39619e84430f01 0x3940dfc33d1969 0x110e58c878081cb) (w 0x116e161848107d9 0x6fc22144cf93ae 0x15ce1ba84270887 0x5140b98061168d))) (q (q (w 0xdd42b984430c8b 0x280410988dd094a 0x110e1ac8c8d042e 0x15ce15685e706a9) (w 0x179e1ee82ad099d 0xb641458bdb082d 0x5dc0b98147050e 0x39421380cb10fe)) (q (w 0x1a2e28880a90146 0x39634584b701c9 0x179c345ccb50f01 0x17ac44584ff0c36) (w 0xcf414a83550bca 0x51c30745e7810a 0x1354065852d02e6 0x2a405185e7084e)))) (q (q (q (w 0x12d40df878a8bcf 0x110c1ba80e50bce 0x6fe19e8b2681cb 0x6fc5f186450f19) (w 0xcb41e685ff0f9a 0x237425283750efe 0xd6410b8a010426 0x171432144438e12)) (q (w 0x2f8c5e3878c8bcf 0x17fc3e681be8c8b 0x1dfc19688a1879a 0x17f4030864506ea) (w 0x39422180a30152 0x6f4030817481cb 0x239630e89ca8887 0x434067833d0d15))) (q (q (w 0x24063788afe8d17 0x1a2a30ec61d07e1 0x2d402180e506ea 0x25be23084188d17) (w 0xf6c3fc89918a2a 0x259c30e85e50926 0x43419e8261008a 0x14b43c582950242)) (q (w 0x18761ba842709aa 0x11432384430fbd 0x8440f781f1031e 0x49409081050c3a) (w 0x259a221c42706ea 0x1f7e5bf861d904a 0x1a2c19e8cb50885 0x110e05a804301ca))))) (q (q (q (q (w 0x309c1ba87df0f01 0x12dc086833d019e 0x10c0728443016a 0x2dfc3c04443816a) (w 0x51c4c8468b8f42 0x109c65a878b0c8e 0x208c3fc86010d16 0xd5424983db0bca)) (q (w 0xcf414a8b5910da 0x1e02323c3751202 0xcf45ac8c2715f2 0x8341ba8647096e) (w 0x43422180850146 0x10c07281250242 0x2ccc37140e5816a 0x1dfc221c33d041b))) (q (q (w 0x2d4072864786ea 0x280428283f881cb 0x21fc06a468b842e 0xa2c5d140d5824e) (w 0x107c06a806500c2 0x2d40728429024e 0x1a7c33540438086 0x1e7c072c4d91302)) (q (w 0xab44a38a608fbf 0x84c11f81e70fbe 0x2a8c10d47df842e 0x17ac5b4861b104b) (w 0xa54223835510c2 0x21fe19e879f0d52 0x21fc19e82950ae5 0x10c19e87df010a)))) (q (q (q (w 0x58433b8c4e8ae7 0x1e343efc2ad06c2 0x15ce19e85730f2a 0x21fe0a281dd02dd) (w 0x84c11f81e715e1 0x4cc0b94947842e 0x30c10f80471323 0x286626c896c9397)) (q (w 0x19a450c89cb0d61 0x17bc43c85b50ae2 0x10c19e829506aa 0x251c04280b5084e) (w 0x238c2d649478ae6 0x84c11f81e70436 0x106a4e5c4d9042e 0x5bc02089ab037a))) (q (q (w 0x79c0998645041e 0x1b1410d821f0eee 0x272c04289390e16 0x251c3ca87090d4e) (w 0xcf42b98401084e 0x1b92020c043016a 0xdf611f86a906fa 0xf741568447013d)) (q (w 0x27e14a821706fa 0x186c5a980c10d51 0xd542f785eb0ae2 0xa5419e809f010a) (w 0x13fc31384ce813f 0x2c9c2f985f70f8a 0x27c3cf83dd055a 0x87204fc33d052a)))))) (q (q (q (q (q (w 0x79c099835517da 0x85c1078caf010a 0x1ecc3aa8447101e 0x27c2138c070d66) (w 0x2a9c10b409f867a 0xab42fd85c516f2 0x1a9c6038be3164e 0xcf4020809f0f2e)) (q (w 0xd641bb8043016a 0x273c3c640418086 0xdf661e82ce813f 0x18e410f8bb30281) (w 0xfcc30f87c50b6a 0x161416784490652 0x30f42a382a70752 0xcf463283610f7a))) (q (q (w 0x25404480cf052a 0x86c24d8c9e899f 0x17ec2f985b50f8a 0x17bc24d869e8ae7) (w 0x133c1aa886d0c8b 0x109c60387b30ae6 0x1f0435880cf0f3e 0x2d40a7833d052a)) (q (w 0x33e020810d0086 0x1f82267c5ad0435 0x26ea2b9cb27118e 0x304463282af0096) (w 0x79c10889ab035e 0xcf45b4821f0436 0x2a3409d8bd48eef 0x16d43ed883d043e)))) (q (q (q (w 0xd842fd85f30b8a 0x1ddc1478be70806 0x21841d783a90ae6 0x24c04480950d8a) (w 0x13640a7833d010a 0x14c2358c108277 0x30c63285738a2a 0x17942b887cd0ff2)) (q (w 0x25742fd47778bde 0x100c1b0804b101f 0x29143bb835517ce 0x1c2c1d783a9043e) (w 0x13640a7833d10c2 0x4ee19e813b0fbe 0x17e441e813f11ad 0x16d42e282ad012a))) (q (q (w 0x207c19e8b270bf6 0x301c5f187df855a 0x1e54353813b0f2e 0x41402180b5019e) (w 0x10c1ac83770082 0x33e0498cb68083 0x24c47282690d8d 0x125c3bb413b810a)) (q (w 0x16d4522821b043e 0x1e6a3bbc14f0bde 0x4ec1aa8777019e 0xa54278833d0d52) (w 0x2c642998cab0782 0xd641bb8043016a 0x204a067c0410086 0x122209dcb9104d2))))) (q (q (q (q (w 0x4ec36247778322 0x27a09dc0850126 0xddc09d85331956 0xd6402080cf0d4e) (w 0xfe2020c043016a 0xf845da854b1806 0x1c7a04fc1270852 0x85c1fd83f90352)) (q (w 0x33e09384291402 0xfec1fc803117e5 0x118c0b389328063 0x4ee35886b30d52) (w 0xcf43cf893f0f41 0x2f40b94167810a 0x15c431384090266 0xab41b085fb0bee))) (q (q (w 0x49c19e813b02ce 0xf6c4fe823f010a 0x10a464c80cf0062 0x84a05ec09f024e) (w 0x33e25184a50062 0x21f41bb85330179 0x1042148127019e 0x10602180b506b2)) (q (w 0x1fe410d84970a29 0x2ccc34a40438b6a 0x14b443e40b5867a 0x4840c740bd896a) (w 0x486108821703de 0x1ff4370413b9356 0x128e3d480c482cf 0x153a252cb330dd9)))) (q (q (q (w 0x4f4203471f8076 0x113462947a988ce 0x1d244fb86d89027 0x1d141ba873a91af) (w 0x109c63148e58042 0x3092499c0210e8a 0x6dc0a6802508c2 0x24e60b981770392)) (q (w 0x4cc0a38a170e7d 0x224a49cc1731272 0x224e02380671312 0x1d143e0810d1271) (w 0x24cc31e888b0042 0x259c2f287cd0bd6 0x10434e8893067a 0x224c1ed89729127))) (q (q (w 0x23944b385eb0c36 0x25fc39e833d0d3a 0x2e5439f48938082 0x4344c848e5884e) (w 0x1cec60388d69267 0x1d1c39e897f11ca 0xcf402080210e8a 0x1f343008cb091cb)) (q (w 0x17bc2f288230ae2 0x1cf444988e512ce 0x224e0208747067a 0x309424381cf1025) (w 0x1cfc1cb8b4f08c2 0x30bc0df83c3151a 0x13fc31e86010cd2 0x17ac41188790f9a)))))))) (q (q (q (q (q (q (q (w 0x1d1419e83510bca 0x1cfa0dfc32d0042 0x25ec24346699142 0x239623084451143) (w 0xa343348b4f1696 0xdd439d832d037e 0x1d1444987470d3a 0x235a0dfc0210082)) (q (w 0x10401087451932 0xddc02088930e8e 0x6fe1ac81bf0176 0xa02334c9e506a1) (w 0x116c40e45e78bce 0xcf439e897f07ba 0x1b6222dc74f0e7e 0x32643a4881d8ffa))) (q (q (w 0x17dc3e284ff08b6 0x32ac3a783610be6 0x1d140df833d0a66 0x1cf222dc0210082) (w 0x116c39d839f1412 0x124c17448938082 0x1cfc19685cc91af 0x224c3a4852d1956)) (q (w 0x843a281bf12fe 0x1736020845b0e76 0x2d3c5a5846114cd 0x21ec5bd87489127) (w 0x116c39d85cd0852 0x1040108745037e 0x6fe3fe86ea8083 0x116e0108041044a)))) (q (q (q (w 0xc1624883050911 0xcf44b3880d18c9 0xd4432283f08b9b 0x16b454d86688c8b) (w 0x15c0ed8ada901b 0x8941ac83789273 0x251e0e78280927f 0x840208819127d)) (q (w 0xabc4dd493f829e 0x5e408d495d98ca 0x161410f86450282 0x151c2da861b0afa) (w 0x259c2e685ef0bd6 0x25419e82951632 0x2b1406245858112 0x1a740a785848b9b))) (q (q (w 0x206434e833d1232 0x1cf40208021029e 0xa8c46c4585927e 0x25ee0e381e48c8b) (w 0x1d3a4c4c93f1039 0xd8409982a51152 0x17942da87cd043e 0xf845d349918bde)) (q (w 0xcdc19a88d9094e 0x24e434043378a62 0xcde3a483371273 0xf6249cc0f71271) (w 0xcde3a48531066e 0x72402380750d01 0xa0406287e701e2 0x17ec2dd85670aea))))) (q (q (q (q (w 0xf443de8be90db2 0x2c9a03ac33d072a 0x1cfc3a784610622 0x129c1ed83e10a46) (w 0xcdc1c688d881e3 0x26442788351051a 0x10a419e893900ea 0xe3c0e3806e8623)) (q (w 0xc443a3899b1162 0xb9449c807501e2 0x206434e86f7067a 0x1d2429884b5029e) (w 0x26441a980210e8a 0x1043a2833d1312 0x161449f873b0042 0xcf459986d88083))) (q (q (w 0x21f2020c93f0082 0x1d62148127019e 0x3c623984bb1161 0xe4a188c1ef031d) (w 0x89403a43378702 0xe3614a866880eb 0x16d43138c550435 0xf4659385fb0bee)) (q (w 0x148e1c3838b131d 0x7a410d890b0b59 0x93c37a4585867a 0x219237ac0410d03) (w 0x93c4d3894f092e 0x165a3f3c041012e 0x1bd43c94939839e 0x27aa49fc0210f5e)))) (q (q (q (w 0x274434a494f839e 0x197c3fc80970d66 0x268c020824f1302 0x1aca4c4c447067a) (w 0x111c4c484d90fce 0x1bb23f3c53106ea 0x1f9c4c4c7b30ffa 0x1ca3f3c93f0a62)) (q (w 0x24fc3f387950a62 0x1f6c12784f880e7 0x1f9e19e8b270be6 0x271249fcb370805) (w 0x2c9c2ed499188e6 0xea42f181610bba 0x16b42d9828f075e 0xcf410d85851062))) (q (q (w 0x2c9a2c2c4d903d2 0x17c619e85db8be2 0x24fa4d1c2af1855 0x124c26d813f0c4e) (w 0x1f9c2f888bb0bee 0x7a419e82ad164e 0x319408e45f1811a 0x1f4c43181610b76)) (q (w 0x86c04685ad0b66 0x53c0f4833d0eb6 0x476020824f07ca 0x1f342b788791159) (w 0x25c3e5859f0b4e 0x8408e87ae8b4f 0x25c27547e780e6 0x1041f28584915b)))))) (q (q (q (q (q (w 0xdd42d386b2927f 0x1cc020824f127e 0x14c44c487e70a62 0x1a043bf40738fce) (w 0x1bd410645a78082 0x83603985a7067a 0x12922d3c8671711 0x8340398789067a)) (q (w 0x6dc0a6411d823a 0x8360bb8173036f 0x1b92252c34d0da5 0x150c19e8b330be2) (w 0x2fda2f8c041049e 0x1e2437686818742 0x10408e80730deb 0x4761f4835480e7))) (q (q (w 0xfa619688290f69 0xcc23f3c28d1699 0x31841a848298c7a 0x16cc1d5882302c2) (w 0x1d6c3f88bf70b5a 0x1bac433c24f067a 0x24fe01087af0082 0x24fa4c4cb93164d)) (q (w 0x219c34a49a786ea 0x1fea433c9a70082 0xdd435849a7971e 0x1043ec893f10ce) (w 0x12d42c2878a90cf 0x1a94214822909aa 0x10a426a45858efe 0x38c2f885849377)))) (q (q (q (w 0x16160208073127e 0xddc2f8c2291955 0x1cc49f858506b2 0x25c55887ca80e7) (w 0x219c020824f00e6 0x10443386f480e7 0x12dc5a3407380e6 0x6fe0df87b08b0b)) (q (w 0x1a0437546f58a5e 0x1f2e5fa821a8d03 0x214c10d48678742 0x155413d485383d2) (w 0x24fe19482ce8aab 0x16cc0b08c5b06c1 0xea40f4833d0436 0xd4c020808d1046))) (q (q (w 0x7a4267833d1046 0x3642d644cf8082 0x3660f4833d0436 0x32924e5c5790ab5) (w 0xe2c33e49d18042 0xacc45d49e5870e 0x8434049eb827e 0xab44d346818082)) (q (w 0x1ec463c879d1413 0x26c36681e913a2 0x1e1c38a80730082 0x1ba4e8c3950042) (w 0x274406c406f871e 0x1a040208bf70082 0x27461d987e48d03 0x14b40b3c1670f15))))) (q (q (q (q (w 0x298603986810a66 0x1a04530852d16cd 0x29860208bf700e6 0x1e0254dc8670ddd) (w 0x2a8e1148cab06ea 0x2622267c4cf1061 0x2e9a418c097067a 0x1e2a4c4cb9b08f2)) (q (w 0x1a640374aaf89d6 0x2fda558c3eb05ca 0xfac5588c67072a 0xe1c5f543eb83ee) (w 0x138c4cd856118ce 0x8fc3ad45618d32 0x15841e7850b1583 0x2a8c35483eb0d4a))) (q (q (w 0x2a8e6138aaf09c6 0x275c1ca84611735 0x242c2f986231186 0xab425a833d052a) (w 0x7a45048aa29187 0x8a465586e49217 0x7a443383c106ee 0x1a0453084cf1216)) (q (w 0x28261ac804100e6 0x242c54dc1e91535 0x1cc3408a61099e 0x26ec3714aa38082) (w 0x7a443384b50452 0x282455188c306ee 0x1cc267890b0782 0xd6453086810082)))) (q (q (q (w 0xd7a039c0410fb2 0xdd439244cf92a2 0xa54434490b8d36 0x2d443bf49518226) (w 0x21bc20b4a098f02 0x18741e1486f8832 0x149418e899a8c3b 0xfd4428499b89c6)) (q (w 0x2e9a428c217172e 0x29c1c982db0702 0x89c378850b10a2 0x2bd2530c42309c6) (w 0x126c43641038206 0x1ef24a8c9511547 0x4cc454480f901e 0xa544a84aaf854a))) (q (q (w 0xe1c63d49518226 0x2b261d987ca958b 0x26ca57fc4550a0d 0xa545af49b38056) (w 0x133a5a6c78f168f 0x7a45644b59826e 0x11ac23488d69593 0x235e44185190a2e)) (q (w 0x4be1fb812f07f5 0x8025aec4750831 0x1145ae4201936e 0x2d0a4dbc4bb031e) (w 0xe242854b438456 0x1a9c4e886e296bb 0xd4c31085ee96bf 0x6741fc4b67867a))))))) (q (q (q (q (q (q (w 0x274436b419d97c2 0x7a443386d696d3 0x17b608985ec96e7 0x210241bc2ad106d) (w 0x11142f64b79871e 0x2b2437045ed95ae 0x4240858b2a971f 0x198c2944b2b802a)) (q (w 0x2e563e987f09727 0x1b5a5d1c47d1385 0x6ec0f04bb58742 0x1e2a03dc08100f6) (w 0x35c54141bb9536 0x262c48140d79542 0x24f609a893c9207 0x6640fd8c510b3d))) (q (q (w 0x44c19e8b590a8e 0x214a0fdc93d03d2 0x35c0fd485383b2 0x274046839f0226) (w 0x2a6e5b9872481af 0x6ea187c4e7061d 0xe4428341bb8a5a 0xb9c3174b5988aa)) (q (w 0x2dce5dc848905cf 0x2b5a5e3c0070205 0x1b5a442c445110a 0x31cc3004bdd968a) (w 0x31ec0f28b5c97c7 0x2d3c5ac847308ea 0x1bcc5ee8be30e4e 0xcb413186b909c6)))) (q (q (q (w 0x98c1f4872884c7 0x214c3998bb5067a 0x4344ca81de84c7 0x93406385a10ad2) (w 0x2d0a0efc05b03b2 0x25443cb842306ea 0x98c3c588ad067a 0x138c56080fe915b)) (q (w 0x1b14126875a932b 0xcf44a8877f132a 0x1b4c1518b8a8eb7 0x265621181090016) (w 0x1bc0f28b5d1851 0x11cc2718b59132a 0x108c1f08b2308ea 0x111415e848a932b))) (q (q (w 0x1f3431e8b4b06ba 0x2e042cf85a5051a 0x1b0c12681e91712 0x26642d0448b867a) (w 0xcf4349805b11e2 0x2bfc5f245a183b2 0x77c2b083b7079e 0x265424583750b42)) (q (w 0xf84591846108e6 0x76425b875b0846 0x16b43f843cf89c6 0xa542f6823f0cc6) (w 0xfaa245c33d0efe 0xfae04b848b06ea 0x122e17283750d85 0xf3c04d83eb132a))))) (q (q (q (q (w 0x2faa1e7c8ad04c6 0x16963bf87091496 0xcf42d283eb12a1 0x169c3fa43eb89c6) (w 0x169e36185a583d2 0xdd42b081df0b41 0x26541f084b70b4e 0x26c24541df8846)) (q (w 0x11d41f5899503be 0xe545cd8b5708e6 0x98c25b88ad079e 0x142c187850e83bf) (w 0x20c43d0430f83ca 0x98c3c584eb03be 0x17cc41187f4879f 0x122e5b3878087d7))) (q (q (w 0x1aa415683eb06b9 0x1ba1f5c33d0fca 0x2e9c0e382db1656 0xfac1ca8b9b16ae) (w 0x138c1ac848b06ea 0x266c5d143eb896a 0x16862d286c68917 0x9b22d2c6210bf5)) (q (w 0x31342d0426d8466 0xfac3fa85ef0b6a 0x1e042d28b2687d7 0xe544c445a1867a) (w 0x12d42718ab117ee 0xfac2d08375012e 0x77e13181df079e 0x26fc1e7c3750d35)))) (q (q (q (w 0xfae0ef82630e4a 0x1c941f58097079d 0x19b20efc26303be 0x2d3c230832d03b2) (w 0x43c5b94263873e 0x17bc2f585a90c7a 0x1604596410f83b2 0x2be45c743cf8f02)) (q (w 0x25445af43eb83be 0xa8c09745a1867a 0x2d0a2d3c0070b4b 0x77c2d085ed8846) (w 0x211a2d0c3eb06ea 0x43c1a9462180b6 0x1e62087c3af0752 0x10dc21c8a3902c6))) (q (q (w 0xcf405f835282c7 0x43c59640bf80b6 0x13c405f86a908c6 0x43e1ba833d12a2) (w 0x43a331c1e91711 0x43e0ef83eb0b42 0x208c1a881e901cd 0x23cc30085ff055e)) (q (w 0x1e3c073c33d16fe 0x2740fd40d781ae 0x1dfc3c181fb811a 0x35e06b858101ae) (w 0x43c06b8263171d 0x58c07340d783be 0xcf406b83cf03b2 0x278a06bc10f03be)))))) (q (q (q (q (q (w 0x18b40fd80e78766 0x77c2f680970d56 0x58e06b8375021e 0xcf435480e71659) (w 0x35c0b18375012e 0x1a6a06bc1df021e 0x39e0ef80d716d2 0x39c087c3751535)) (q (w 0x43c34d40e781ae 0x35e06b80e7012e 0x1b5a073c1cf0331 0xcb429687330e0e) (w 0x214c06b85330e4a 0x18f44428c3e81af 0x7642f785eb0b8a 0x58e1f2898c821f))) (q (q (w 0x16d43e6818d0db1 0x11845dc86430c6e 0xfa439f41df969e 0x77c4c641fb91f2) (w 0xcf40fd832d021e 0x4e42fc42638e92 0xfae39f874f079f 0xeac5a383b105c1)) (q (w 0x1ef424d81eb026a 0x1f3436c821b043e 0x58c2f785e50b6a 0x27120b1c741067a) (w 0x11545ab88a90df2 0x3444038beb0266 0x1a7423984750a46 0x108c1f083751646)))) (q (q (q (w 0x1cec1f581630e7a 0x13c419e835904c6 0x138c38e81d90dee 0x58e06b87490a5a) (w 0x43c0ef89670e79 0xcf40fd832d0e92 0x3145f48566821f 0x16c0378c67072a)) (q (w 0xdd437b869d05ca 0x58c087873b07d6 0x35c38e833d0e92 0x58e2c78978821f) (w 0x20720efc38f061d 0x31f206bc10f01ae 0xcf44e0410f88ca 0x214c397426383b2))) (q (q (w 0x2ba2187c0d70e8a 0x3d403643eb897e 0x3d6646813a80db 0x204a090cae50241) (w 0x10d4170413b886a 0x43e21b810e85c3 0x1582110c3250441 0x2a0c17445238976)) (q (w 0x1586134885885d3 0x148a036c38f00d9 0x10d45d045238a5e 0x2b5c0d389008b1f) (w 0x242a175c26905d6 0x17bc2b880c1196a 0x2b122d0c33d149e 0xddc46e88410de2))))) (q (q (q (q (w 0x2c8c113847308ea 0x1c9c21183e110f6 0x98c39986f30b42 0x1bba131c0d706b2) (w 0xd6450245a19666 0x17b63d087330272 0x18b61ca84611841 0x16d43e6818d0dc9)) (q (w 0x1e3452785ef0bca 0x8fc303466d867a 0x19b453081d9065a 0x89c1ba887b0f02) (w 0x280a336c52d0d52 0x1dfa336c66d0272 0x19b2377c6a706ea 0x1b5a2f6c5ed137e))) (q (q (w 0xdd4392866d9666 0x1ca4156881f0d36 0x35c19e82630bda 0x17b63fe86d684c7) (w 0x2f9c3c788a90f31 0xd840998355054a 0x1f34527821f148a 0x159c1d488230fa6)) (q (w 0x25c446f880f0ad2 0x293a37cc33d00b6 0x7645bd877f01b6 0x2df461140db867a) (w 0x1c1e0ec86e1073e 0x36a3adcad10b79 0x1b9206dc7fd0e0e 0x254a383c7fd106e)))) (q (q (q (w 0x36c38387810272 0x1ff434a40db867a 0x36c37c83750e0f 0x10206dc2630bda) (w 0x1aac03942638e82 0x274406c86d88df3 0x1f963d5807281b3 0x1cc21a84391699)) (q (w 0x186c55980728feb 0xcf414a8a4f0bd6 0x1cc3ec8740901f 0x20763c780729027) (w 0x36a40fc80f01b5 0x8a443d483180e6 0x204c41886ab0f56 0x10a440e481381b6))) (q (q (w 0x204e06d881f1026 0xdda40fc057018d 0x10a43fa48318a66 0x19c455047f5867a) (w 0x1d043c18baf073e 0xcf4039843b0872 0x1be241bc0db1026 0x204c06c883706ea)) (q (w 0x32c41840d981b6 0x35409380750d16 0x203c40e468b844a 0x3643fa83590d16) (w 0xbcc28340d981b6 0x1fd606c81be81b7 0x2122204cacd0811 0x17ea407c32900aa))))))))) (q (q (q (q (q (q (q (q (w 0xcf41af8813943a 0x20763978c9b03b2 0x210c2b3483181b2 0x11c631a8470906f) (w 0x208c5228c651951 0x16ec2de87d30f9a 0xab41e74635867a 0x19f4078879d079f)) (q (w 0x8fc42083870716 0xeac1d8863504f2 0x1e1c32983950dd6 0xcf439781d91062) (w 0x1a043fa80d90f46 0x306a06cc0d90f46 0x137c42b42798392 0x18d638386b28763))) (q (q (w 0x1cca329c1d913b9 0x59e0b38b7b13be 0x1ade34c80930d6d 0x1702383c2731335) (w 0x233c2308281191e 0x12d40ec8827072a 0x20ec222833d0a5a 0x32823fac52d04d2)) (q (w 0x36419e87f51666 0xba3fac167061e 0x69c10b402f84c2 0x323446e818f1076) (w 0x3ec5fe83c4904f 0xac09880b901a6 0x79c2ff82130cde 0x7141af87cb0f9a)))) (q (q (q (w 0x1d4429283950372 0x10b4413817d08ea 0xcf41ac802f05d6 0x14b425a84d509c6) (w 0x1d42015c227010a 0x2b6205cc52d096a 0x98405c80d3872a 0x89c26a802b10a2)) (q (w 0xc3c06c80850fea 0xae0b3852d096a 0xae015833d0cd9 0x1c4207dc16302b5) (w 0x1fba098c33312b6 0x58e43383a11026 0x852015c02b1039 0x217c0f38587118a))) (q (q (w 0x60438341c5899e 0x1bc44808c2902fa 0x12d4651826901d6 0x32ec61042618a5a) (w 0xbc413842d08ea 0x1dfc130822709aa 0x14b425a80d9010a 0x59c187802b0f0e)) (q (w 0x108c2398b22805f 0x7bc52a426187c2 0xe542a680b902aa 0x4e410f81c50b62) (w 0x2d6461482610f02 0xcf4651826901d6 0x76429684e3010a 0x89c1e78a088173))))) (q (q (q (q (w 0xc3c01783e50172 0x14b439280d9067a 0xae0b3802b0f0e 0x2a7c27381a701b9) (w 0x2e4413480eb0a1e 0x2032017c533071e 0xa5428480fd088a 0x4d40f585968173)) (q (w 0x162410f821b03a2 0x1344ae40dd8b5a 0x150407e80dc82cf 0x1b24362829502ce) (w 0x254049808900b6 0x24c35c40dd867a 0x37405b40fd8d36 0xdd407e8ca10766))) (q (q (w 0xdd464e8085005e 0xac06c8085005e 0x4cc2a7402f81ae 0x37623b80b78832) (w 0x4c00b8af315e9 0x1e6a06ec05b01ba 0x278410f4167879e 0x4e43fe86e4834f)) (q (w 0x3740b3805b034e 0x37c1e0833d09e2 0x128425484a701d6 0x1cca06ec5331722) (w 0x77c31a80dd0bda 0x434096845507ea 0x9a454f850f020a 0x328206ec533071e)))) (q (q (q (w 0x21406e8c9d0ffa 0xbc06b802b01b2 0xd7a017c02b06ea 0x189c0b08a370c5a) (w 0x4e410f85b10b66 0xcf404986c50d8e 0x15bc11f88e081bb 0x1b140ec80c50172)) (q (w 0x14cc19e809300b6 0x148a05cc4e31722 0xf0405c86ef1976 0x3741e786a88173) (w 0xcf41ba80fd0172 0xd3205cc4e31722 0x7bc1c384b3002e 0x23740c788410de2))) (q (q (w 0x984591871308ea 0x12d427183e10846 0x1e6c04986a881bb 0x1adc07e83cf01ba) (w 0xf0419e84f106b2 0x2e42718b910a22 0x35c01783750a66 0x9ca017c02b01b2)) (q (w 0x26cc5d440b98466 0x9a41c7808f01da 0x15d407080ee811f 0x35e3de85fb0b8a) (w 0x3c429389e517d5 0x12ec06b839518ce 0x226c36683cf0f3a 0xac06c833d09c6)))))) (q (q (q (q (q (w 0x76418786eb0e2a 0x1ec206bc02f0e5e 0xbc37580d70ffa 0x3760c187e081af) (w 0xbc01586f501ad 0x1f342b584a28057 0xbe2dd85bf0fa6 0x98a06bc6f90055)) (q (w 0xac06c80d7012e 0x1e64461878e81af 0x1f9425a89bb00e6 0x35c0dd82291956) (w 0x2dec37040d98056 0xac13180d91592 0x191a06bc0d706ea 0xd64345833d196a))) (q (q (w 0x36601580d7126a 0x1f9406c878308b5 0xac06b81f7017a 0xab414a82d681b3) (w 0x1e0c3cc878f065a 0x10a403984350872 0x36601580d9084e 0x38635480930d8d)) (q (w 0x275c14a8ad50c45 0x1cc21b87990f1e 0x36429980751956 0x35e01580d7044a) (w 0x3660ea81cf0b39 0xaa077c8dd0241 0x8406b87a30d02 0x237452b818e8057)))) (q (q (q (w 0x4861528aca81af 0xa020b3c7b70181 0x2f5a073c27d01ce 0x1afa0d3c3870716) (w 0x9442cd41bb871e 0x315c63641c58486 0x1fe45e684c708c2 0x1cda0e8c7d30d5a)) (q (w 0x1a820efc02b0fae 0x5845f742d78056 0x7a435e87f10b66 0x77e0ef82d685d7) (w 0x1b72137c26f02b5 0xa444d142d793d2 0x2fa2148c2cb0592 0x147436e42c9873e))) (q (q (w 0x16cc2da81610cf2 0x1cda187c02b0fe2 0xc3e18783338056 0x1b6a1e2c04b1821) (w 0x142a1e7cb79047e 0x442c243f5954e 0x1f2416083ca88b7 0x15bc0b0882b018a)) (q (w 0x1d7c1d087f10b66 0x1db435f86dd079e 0x77c048830f0056 0xea41a1835e82c3) (w 0xc3e1a2835e83bf 0xd160ec81db0cfd 0x24da1e7c04d0a8d 0x20cc46444a1888a))))) (q (q (q (q (w 0x12a604888648947 0x133e0f489410435 0x6363e987cd0319 0x240228ec17d1369) (w 0x804063452384da 0x7a412684a88403 0x87424c84088953 0x17e424e84099176)) (q (w 0x15d609c8a168a9f 0x45608a829907e1 0x153a1f8c1eb1829 0x148a2f6c139055a) (w 0xeec07845238a3a 0x86c24e8b2681e3 0x141c22a8bd68c4f 0x18d60e2827c8c5b))) (q (q (w 0x72e31a81cb0501 0x191e3f6884f1139 0x2f120a8c15116c5 0x17fa336c18d0bfe) (w 0x73c0e2418d831a 0x57c24a8b2c8cdf 0x1a0657286f682bf 0x712193c3270795)) (q (w 0x1a2e2ec827d128e 0x4140838c190c95 0x1ade00a800b0022 0x9f2035c06b01d9) (w 0x1a2a35ec5d90332 0xcb4536468b94d6 0x12641ad84048d93 0x1b6e53383f686b7)))) (q (q (q (w 0xfda011c02307d9 0xce41fbc2f105da 0xab463684c68673 0x1bd60cd82828ddf) (w 0x1faa37cc0870389 0x75450747078766 0x1e6e0298ac68e23 0x1ede06080870c69)) (q (w 0x151a3e4c7cd0c4d 0x5d2043c0871392 0x5c23e5c1710412 0x240c31547d7837a) (w 0x72a2bac5750272 0x86a0e5c5c50a8e 0xd6e24e835b159a 0x17fa0c6c18d1689))) (q (q (w 0xe7c19683cb0592 0x1fb602d8ada8593 0x205a3f7c88f11ad 0xecc32347f580b6) (w 0x1ff614a89748c8f 0xa540ff849d10d9 0x194426241ff8226 0x1e9c19687fe8ca3)) (q (w 0x10dc21d84350a5a 0x204e14a8ab2901b 0x205e21c84370809 0x122240ec1351731) (w 0x271c20b4827888e 0x21e434648318832 0x14bc37d468d8ade 0xe1c39a850a9067))))))) (q (q (q (q (q (q (w 0x42c259483b89ca 0xac39c48438212 0xac30448478e6e 0x213e3e28a9c9093) (w 0x1bf2428c2951539 0x217e38088598056 0x219655d802b17ad 0x1462433c4bd1161)) (q (w 0x2f7a436c3a308d2 0x30243cc473056e 0x153a442c0c50036 0x2f52447c13f0566) (w 0x152244ec253048a 0x1f4c2b58a45110a 0x165a456c5bb0b7e 0x1e42458ca89151a))) (q (q (w 0x14da3c8c4bd0772 0x22ee287850d09c6 0x12dc1f08423082d 0x7ac01b8c149187) (w 0x86c10f8885018a 0x16d45228571190a 0x24ea462c4c70cb2 0x18c422948c989b2)) (q (w 0xcac51a44538b3a 0x17c629685f08c63 0xfea46bc24d182d 0x305c36e48df8846) (w 0x137426d813a91c3 0x23ce127827a91e3 0x206a347c2ad0d1d 0x2004593481b8052)))) (q (q (q (w 0x15a42b388630f9a 0x1d7a048c0910182 0x42c20e48018056 0xef44c748f9820e) (w 0xdbc42f4903877e 0x4240bf8c6890bf 0x78a485c18b020a 0x5fc0b7820d00ce)) (q (w 0x61408381050022 0x7240ed86b683c7 0x1c242118926841b 0x4140bf84f10d06) (w 0xfec38446b78216 0x242c0158bd8924f 0x4408482270426 0x242e1b98701020a))) (q (q (w 0xab409c81e90811 0x19241b98701126b 0x5434c87151216 0xb7249bc0110016) (w 0x2c4408b84f71042 0x218c3ed8329064a 0x16ec2de85550fa6 0x1c3c12788f3088e)) (q (w 0x212438c42dd83d2 0x10a42fe82dd0aab 0x1bcc114820d03c6 0x19241b98701126e) (w 0x5434c84011216 0x78e38a800b0022 0x116a106c1d90bc1 0x155216ec10b020e))))) (q (q (q (q (w 0x1c3416e85e10d6e 0x1c04485864903c6 0x5434c871506e6 0x17820f1c0110016) (w 0x440ab42dd9286 0x219a0abc10b020e 0xe9c36a445b8772 0x1ade15482c28aab)) (q (w 0x41408487350429 0x1a02386c6f703c6 0x78c3868735019a 0x11541fe40cd8d32) (w 0xef41df82e28d33 0x1c36046872c85c7 0x3360f18b6f0199 0x102a0f1c2b10a81))) (q (q (w 0x1a02205c13f0562 0x8da396c23f049e 0x2ee211bc10b020a 0x1902410c05b147a) (w 0x2a9c56b45538aa6 0x154c24384470e32 0x2c00a85fd065a 0x19064ea85538022)) (q (w 0x11f423d82d108ba 0x6140bf8429084e 0x33419688210de6 0x754462447b88c2) (w 0x195431e8c251043 0x219e066870f0986 0x117443386410e29 0x11761f2817f05a2)))) (q (q (q (w 0x170c610882b1779 0x111422385530e32 0xcb445083e5065a 0x614200845d08fa) (w 0x154e2f38c2488bb 0x8de1fc823708bd 0x1b52106c20d0aa5 0x117449345e78742)) (q (w 0x1184085810508f6 0x308437d82d10546 0x18441ca871b0a5a 0x184c5e887150bce) (w 0x1554008800b002a 0xa944d785e088bb 0x5420c8421084e 0x42c08380110016))) (q (q (w 0x109c106447b819a 0x836008800b002a 0x155627183671085 0x118410688f90476) (w 0x184425c845d08f6 0x4400580150bce 0x11765e88715030a 0x55c47c85550e35)) (q (w 0x11ec230820d0a32 0x259c2fe420d896e 0xb4422282a307fa 0x414230847d090e) (w 0x2c00a81850216 0x1bc223dc6fd0022 0x11ec61082e3154e 0x210c19d87b50c22)))))) (q (q (q (q (q (w 0x2ce438d84b509c6 0x1fe431e820d0c26 0x18142e288230f9a 0xf2c30586010bfe) (w 0x44005801508ba 0x8365e88715065a 0x2c00a822505b9 0x1cb413e42dd8022)) (q (w 0x17145c286f705ba 0x1c645e887150c16 0x17b42f0420d841a 0x836106892885bb) (w 0x42c082817f046d 0xcb43fe83c8846f 0xcee31e8bbe85c7 0x1176147844d0f7d))) (q (q (w 0x1c1223dc0b306d9 0x84a2aac20d06de 0x122437b8639148e 0x1c6414a84470d06) (w 0xac19e81d90bfa 0x1bf42f0842309a6 0x424230858502ae 0x540858107020a)) (q (w 0x1c0425b80110016 0x1fc32545858aaa 0x1a04109874d04e2 0x41408484d30dfa) (w 0x2714189831b0316 0x33405d80690842 0x1bdc0bf818503c2 0x1c0442c87190d06)))) (q (q (q (w 0x178421185fd0aaa 0x12dc2c28419084e 0x4400581070216 0x2bdc309407f802a) (w 0x54008800b0bc2 0x9c40568214820f 0x2c084801502fe 0x33405d818b020a)) (q (w 0x17840ec8106815b 0x2c00a807f044a 0x10421641078022 0x1c3c1b78c070e02) (w 0x21420c5c1f70e0a 0x2604138c6650c32 0x1cb40c5871b09b2 0xf9410686fd020e))) (q (q (w 0x2c00a807f0c26 0x41e38c84470022 0x5406688d30c11 0x41c32480110016) (w 0x4400580150e32 0x93c04b8620820f 0x1bf40ec87190c92 0x33400a80110016)) (q (w 0xbdc17680808317 0xbc404042ed8546 0xbb41fe845f0d2e 0x4e429e42ed81ee) (w 0x75c2df858b05e3 0x192c0ec807f0c26 0x17840c580ad05da 0x78406680bb00d2))))) (q (q (q (q (w 0x1c240c282370852 0x42c1068705020e 0x2c00a817f020a 0x4e406840698022) (w 0x1a411f8215010a 0x184c08281090316 0x17840ec80cd00fe 0x41c38482370852)) (q (w 0x217c008800b002a 0x2222034c20d0e0a 0x1d2c3ab407f9642 0x4400a800b00d2) (w 0x1a45528756815b 0x2ab400880150016 0x2b411f81050212 0x13644ac40ad819a))) (q (q (w 0x2b45b7864881a3 0x5400580690eae 0x914306400b8022 0x73c11f859716f2) (w 0x1504140827d03aa 0x17142b880c50096 0x22404a86590032 0x18cc55284c30126)) (q (w 0xdbc3ab860906e2 0xb4c16c82df0b72 0x13041bd40118016 0x69403a8900802b) (w 0x149411c852d0a3a 0x181431e848708c2 0x14b425984451252 0x2ec00a867d15ae)))) (q (q (q (w 0x138c25e82890516 0xb640088c29065a 0x6600582df05a6 0xe94034ca4310ad) (w 0x20ac0578a6b0736 0x196432b836d0b6a 0x1d5c59284c3072a 0xa2414385b906e6)) (q (w 0x1d625e83590016 0x8fc03a80190c65 0x17840e781d504fa 0x44614828103b2) (w 0x2c16f82d305b2 0x1d61ca847a8033 0xa1c1b9832d0796 0xb4c16c80111852))) (q (q (w 0x2c14484bd05be 0x2b600c85c31056 0x2b4082c4c70ead 0x6600c85bf1102) (w 0xb640088bd11851 0x2b600582df05a6 0x76446c84290bc1 0x17143fe82811476)) (q (w 0x1824494860b0c02 0xb7c16982d90516 0x30a4306800b050a 0x2b433e80190022) (w 0x2c16982df05b2 0x6615e83ec8023 0x2b606288850789 0x291410d804b07e1)))))))) (q (q (q (q (q (q (q (w 0x15ac2d780c5110a 0xa241438074820f 0x1d625c80bb0016 0x11843098427082d) (w 0xa1c14585191672 0x248c61441098016 0x42433b882b06de 0x12e43fa85e100ea)) (q (w 0x2c16982d905be 0x41403ac0110c1e 0x4264108280820b 0x414085c6590b8a) (w 0x1d603a87570b72 0xdcc6148b250ead 0xb4c03a8be506e2 0x41600582df05b2))) (q (q (w 0x29ac614417f872a 0xc1c0ea885706e2 0x20ac58884050502 0xdfc2e285b51116) (w 0x193432b84970926 0x13143f08ab50cb2 0x2f942dc84631016 0xb7c16c82d300ea)) (q (w 0x4430781050016 0xdc41d38c28830b 0xa1c16f836d015e 0xd6414482d305b2) (w 0x61425c867c815f 0x41405784bf0c26 0x2f94008860f02fe 0xb7c16c82d300ea)))) (q (q (q (w 0x2cdc42b40118016 0x22404a854680eb 0x105c0e1847e815f 0x1043044105883a) (w 0x4455d81f70b72 0x2c16f82d305b2 0x111c5a58a3a82ff 0xcf44464185888a)) (q (w 0x12dc57a84230bfa 0x6140bf82870516 0x182414288650c1a 0xb4c16c80111576) (w 0x19a20c5c00b05be 0x17f414a818b0926 0x12dc0c28af50846 0x5fc14382850516))) (q (q (w 0x21943068abb067a 0xb6416982df0022 0xb720c2c6090016 0x2aec0c2861302fe) (w 0xb7c16c82d30022 0x1cc2f0417f8016 0xac30685b90d06 0xb4c16c80111576)) (q (w 0x17ea0c2c00b05be 0x184c2f08b2702ba 0xa2c46c84230852 0x5fc324833d050a) (w 0x4455d802b0c1a 0x2c16f82d305b2 0x5740c285fc82bb 0x576304817f0c92))))) (q (q (q (q (w 0x5743ab80210c11 0xb6416980111576 0xe320aec00b05be 0x5fe27a84950926) (w 0x61605180a90c21 0x62e03080650c21 0x218c5c4809b1129 0x1fc4002409b9046)) (q (w 0x1f6c21f4005948a 0x1b2c1a841d790c6 0x22620f0c8230f8a 0x434474405f80be) (w 0x8de0ec8154841b 0x1022143c1d90aa5 0x1a3a144c139055a 0x20dc06242d38742))) (q (q (w 0x197216cc04b027e 0x2a620cdc19b032a 0x113c27d42dd8096 0x8d4076425b84b6) (w 0xf8446f40e981d2 0x182c3748600846b 0x309c02c88c285bf 0x2b3c2cd405987c2)) (q (w 0xc4e4bb8bc085db 0x223218dc8a5146d 0x199430c83ed0932 0x2bb21bfc4d912da) (w 0x121c3ff86390926 0xe54607438d888e 0xbcc5a58ba703b2 0x2e44e143c585a2)))) (q (q (q (w 0x8aa05cc52d096a 0x11f21f8c4d506e6 0xe4c16d83f10846 0xf0425a814f078a) (w 0x11c0038b0e878b 0xa341798a230546 0x32b41ff869d07c2 0xf1438e842906e6)) (q (w 0x14b4271826d033e 0x30e405c823f0e6e 0x1444260880701be 0x2e63a3884715ae) (w 0x263c1798b4b0915 0x2e45ab899b077a 0x211c29684b51872 0x2b5c28884c1100e))) (q (q (w 0x308205cc0df0e8e 0xe244c783bf08f2 0x2e435d8b5903ca 0x1bdc260880715ae) (w 0x211c29684e30a22 0xcb445040b98e8e 0x11544818c2108c2 0x67e3a38847088a)) (q (w 0x308411981c7031d 0x9b424543c596ae 0x2d2c1c8852d096a 0x68c1e2890305e6) (w 0x211c37b8ad70172 0x144426088070e8e 0x240c1c88c39033e 0x2b5c05c81a3078a)))))) (q (q (q (q (q (w 0x1bdc260819f100e 0x2e63a388470a22 0x211c05c836f0e75 0x1bc29140b98e8e) (w 0x211c37b845b038e 0x24ba037c0b90e8e 0x25320cfc1e515ba 0x1d440d1c23f072a)) (q (w 0x67c0be81871202 0x1bdc19689930d76 0x25fc39e852d096a 0x1bc39d80b90e6e) (w 0x1d1c42383730d3a 0x2e65ce8b4880df 0x67e11f83951259 0x1cec5ab89030de2))) (q (q (w 0x1d1c423806f0f22 0x4e44ce831a80df 0x9b651b862b0b6a 0x1d2218dc3330e8d) (w 0x1d4c196806f0626 0xc4e200806f0e92 0x1254199c58d10ad 0x208c3fc87e1156a)) (q (w 0x7540e786010bfe 0xe8c5208b3d079a 0xf1619684631782 0x6b619781ad103d) (w 0x2524146889312fd 0x180430288230c7a 0xcb4189873f1252 0xdcc34e87370d76)))) (q (q (q (w 0x972189c31b0e72 0x2a1c140431b9486 0x37c3a085c50b6a 0x25dc1e543138626) (w 0x1bc3a483130c16 0x18943e8406f865a 0xdbc42343138b6a 0x1be037873b0e8e)) (q (w 0x30fa1f8c36f0e71 0x6440444098ba2 0x197c332888b0c32 0xbd440d401987ba) (w 0x10fe09483f907f6 0x207223cc0530595 0xc4c339447d83d6 0x1242189c5150cf2))) (q (q (w 0x59c1e641d383a6 0x122e328891c82cf 0x12ce029804b0a81 0xdc439c80210e6d) (w 0x98e131871c89a7 0xd8a291c82d116d 0xd8e231888b0ff2 0x1452292c55900b9)) (q (w 0xe9c1e54555892a 0x16161dc88328ab3 0xd522d7c3a7188d 0x16e608f8297003e) (w 0xb0c16580390569 0x17861d183268ba3 0x179e1f084251875 0xa022fec84f0c71))))) (q (q (q (q (w 0x132a304c74b0326 0x13a457e460f8216 0x2fac0e388ce8c23 0x2c6a309c4e30a4e) (w 0xdac29546198646 0x1f6c4d4436b86d2 0x17f424446218f8a 0x109465645fd88c6)) (q (w 0xbdc151464187c2 0x243c527402d805a 0x1f144118295088e 0x192e19288568c93) (w 0x1cc2328c13312dd 0xd1c492465d945e 0x3415086988ccb 0x252c39142a1825a))) (q (q (w 0x1a0e43a85148d03 0x1a3e05280ab02b9 0x1a66350802b0d45 0x1aee390802b0e45) (w 0x1b02365c12b18b9 0x1d7439c877b0b46 0x134e26987448b47 0x1b563b4802b0ef1)) (q (w 0xbde17e82f71695 0x7d611d818703e9 0xbf64a78c7f10ad 0x1ba614a8c090995) (w 0x293a02cc42300b1 0x15f429d80af0682 0x14ee02580530aee 0x166461e833f06a9)))) (q (q (q (w 0x320a37bc5c90b96 0x13da37ec8b1039e 0x13de129827b032a 0x162382c33d11d5) (w 0xdd426940598802 0x114e21a845289a7 0x26fa0f0c29503c1 0x29dc45847098126)) (q (w 0x1c5654187ee8e1f 0x2eec0eb84451785 0x75e12787db051a 0x6ae34b81ab01d1) (w 0x196a38cc00d02b9 0x196e1f087e9024e 0x281a38dc13b1239 0xe9c5e0472d82fa))) (q (q (w 0x1d4e26d84f88e8f 0x1dc43abc02b0ec1 0x12c61e80c08f6b 0x8bc10d47d1818a) (w 0x1fbe60e8514845f 0x165a3ffc02b0ec5 0x25c1208a950966 0x28fc0e781d50636)) (q (w 0x37c3cc888704fa 0x15c42da85c509e2 0xdbc3ce84c90cb2 0xac3b983710d52) (w 0x1e9c03948078ec6 0x293a405c76b1013 0x202c398481b867a 0xd6c1e8480b8ef6))))))) (q (q (q (w 0xf461b7880a86b7 0x202e19e89670f29 0x202c45481331295 0x16c19e8361054a) (w 0x15a441185ed0f3e 0x15b42a685670f9a 0x1ac402d80c50ed6 0x29921e8c37507a2)) (q (w 0x11d448244098812 0x207e11f8af09017 0xad2136c46304d9 0xdbc3bd46f78dee) (w 0x1f1447d43d187a2 0x2a8c43448219046 0xf4401087ae905b 0xb4400386449067))) (w 0x20de1f0810515ea 0xccc93d0331 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,11437359643463193247748),(5,163),(6,119860593524869),(8,118207298977924),(9,119860593524871),(10,15033630841),(11,119860593524883),(12,14056914439506230026321),(16,8120885333),(17,13134568224772870938629),(18,9187550532977523703905),(19,8560118009301034123397),(21,16979255381),(22,1613965),(23,176477454934023),(24,1044961022799282325),(25,8707908163813707972805),(32,761166616981053492),(33,238071984414830),(34,1040433780048076967),(40,10920927381589449711621),(44,1121527164602982526),(47,70126220762169645747806343),(49,562996688168853533),(52,93695662135244239982149676),(53,8117414157133615890445),(54,9335065910730336477337),(55,136901278269492),(56,77380587633858429484122274),(57,92915846799445),(58,7261365112529082334672294693421100),(59,92368640614409),(61,62870489056614781230874760),(63,563016479579537428),(65,12081062043),(67,14943123723544997019654),(71,626466576951970530033482834068),(72,463918593931976729),(77,1878047778421514269),(79,9298280536465791688873),(86,84628570716002654687010834),(87,1824004580007124998),(90,684600475513430040),(91,74357719601440902300770312),(92,454916894382858265),(94,9408979025202364457129),(95,391859899577081876),(100,55617266207344130883035289),(102,1335320),(103,9113736533432499347620),(104,14095024016102882517052),(105,14966071337),(106,76473118411300978417803400),(107,77380587498728999716487330),(108,224857241894961),(109,9445872513899808006341),(110,14094924830807067254822),(112,8486204919017993052181),(113,68726255444053),(114,572025878931275826),(115,222122824515637),(116,623988277361513036796581281932),(117,1153060607526084765),(119,76471347307691621823561876),(120,1148557008704381135),(122,6789217066326523355284),(125,3578974621465345032200),(126,6198808653876867432469),(127,9335178538108174434461),(128,23623114769),(129,609138741206458775317888958598),(130,76775866388575340004491462),(131,1896073720326619161),(132,175929981485081),(133,207266062876697),(135,4095641104608263618604),(136,2150185509078721687464053985058853),(138,1603336999258103813),(139,1387164214124494893),(141,10773132750418941878276),(142,102762421355449467036540948),(143,10773348927599370608644),(144,180333263233032),(151,626467786025566774630070681732),(152,794641),(157,4612176960270029504558),(160,10847144907794660253702),(165,572025877991956559),(166,126455515504774),(168,886472666585048120431806390313),(171,1108013067185864867),(174,9798992004),(175,69825901346903),(176,9334863232798682423321),(177,436896998315393055),(178,209462670016580),(179,53331682861076),(181,1112492474403037348),(189,1806001728584532012),(191,1711436585126109269),(193,1612356293946564646),(194,7896021699202881994838),(196,262474118076930293647676858374),(197,7895967656007152246870),(198,53332153073695),(199,102266259734690),(204,14905446648647250255913),(205,8121065517),(206,71335183677961894102442152),(207,14966825057),(209,122608230867024),(210,102266662445202),(211,1139534415615606868),(213,76171071383303461140668564),(214,53327991832593),(217,1612464595372122159),(219,126455716831366),(221,1139534415614607388),(223,1144050652847726677),(224,8560320698774472663204),(226,1819512527667970077),(229,130870130867690763435687940),(232,15238055566999756415063),(233,1657384041869320233),(235,15385629518489786556469),(239,188025011920983),(240,229254953082916),(241,1787985681679794180),(242,1139514621251829917),(250,9372081034555299676359),(253,8486312975171473522740),(254,1697926886695206991),(255,3726683702385613021204),(256,2213847999418284015624),(258,153937332379673),(262,169335864131637),(272,69824827482120),(278,69827377963111),(279,20804247611),(282,1121523316177797284),(283,162730472685604),(285,139654017376430),(286,1108009767241474203),(292,208915598368797),(299,756690507694317608),(301,208915598254109),(302,307041168527758110209454997532),(304,1148554809681158351),(305,810695767387177000),(309,69827176439902),(310,69825901404201),(311,216195324518277128),(312,1715930838569099349),(314,2080959),(315,572025879535591472),(316,6789163017631221293095),(322,887298196832829572),(323,7382769705),(324,56630687711273),(325,124804368744580),(328,54500498012690629842802972243997556740),(334,210015244730415),(336,76473007717344430653874309),(337,13691822212),(349,26391030841369),(354,1477236208819634246),(356,8523620439),(359,1837526928123871308),(361,56631359103007),(363,69827109249108),(364,56628204478471),(366,8120377351),(367,194069506990109),(368,4021845121114304888878),(369,563005485268844629),(370,810733705034899477),(371,37480722248671019294900268),(372,881443836964103230413219414052),(373,69825498636341),(374,314468810091802611547095023660),(376,1333122117772058649),(379,1121523316177870989),(382,63145794040992200672970539305695395884),(385,180326282944580),(386,202317387915312),(389,227057674674255),(391,188022797295635),(392,815249950523097250),(393,572024230268166182),(395,2751774745),(397,767560304968328315735957143580),(403,193520556818511),(408,24696963089),(409,6896281735733863701920085396799532),(411,1008928926910218396),(412,8560320698775747829966),(413,1052286514151715392830902485068),(418,11275468849),(421,69827377815600),(422,119861130453138),(429,60480052518999),(433,227057674805318),(437,9408965508355027689662),(446,262470492295739762519723646982),(447,4686036004056054014020),(454,563010433339490372),(461,193520556793887),(472,314473948358500805854194155564),(482,572015433705332821),(484,228704928907344),(487,1823980390281453572),(488,138555177050236),(495,222108194734179),(497,15436906723),(500,463924094242054226),(501,70126220933327874010955926),(504,1121520014353678388),(506,1441292635227504860),(507,1044961022799651021),(513,32039855016569794759639046),(516,3984951630218240794649),(517,196819964190727),(518,1121519466946756632),(519,619042261483807790925434208406),(521,1040454673118060696),(525,1071984270166769830),(527,1031423831812808851),(537,1720571878760570950),(542,25300836446),(543,76170886956420411069636741),(544,15385431335370928988245),(545,1026875697132134485),(552,1603350193599430733),(553,37480722248663321169739820),(557,1148557009174143191),(558,1711554783766814797),(559,138554371571884),(568,311994441502579288907440308268),(572,1477224662806241285),(573,609133602644441523648273203334),(574,32038415985864117714042884),(575,139654017433774),(581,69827377963116),(591,1945622115810689074),(592,1031448570488528965),(593,3726512548007385628713),(594,619045283798388354345298444434),(596,3557007385),(601,218254735982601),(614,20805214246),(615,51682885550133),(617,123707138973748),(629,1144051209650290712),(631,126456656355462),(635,1711543788650840109),(638,393254),(639,3481929),(649,14093884496543895789647),(653,9482775003198496850098),(654,1564845),(657,23689920529),(658,12090143720935419795259396),(660,27917778992),(669,12545105580344356315145),(670,1333091880732508185),(671,216055242866692),(672,218254266122244),(673,562996686692458516),(674,1751958533056086060),(675,222652312633348),(676,224851335888900),(677,76171514145718916993065096),(678,3481897),(679,56630687875110),(680,2810167),(681,7382769712),(682,210015244632147),(683,2793753),(684,1585336894332993567),(686,3350793),(687,3547409),(688,1139511872942481555),(690,1603338098971279396),(693,3449113),(695,3514649),(696,3547417),(697,63473212966837595363248768575976054790),(698,463926292795269161),(700,3219749),(701,1319612968828518444),(703,3350821),(704,1008876141962584151),(705,3252519),(706,9408979014756534509774),(709,3449129),(710,186922681647181),(711,102763306844201001100148742),(712,69825901371479),(713,262474117818675876615743135750),(714,1751958535203831884),(715,1783483730447679532),(716,1769972933713313868),(717,1819512527466643500),(718,1842030525603495980),(720,1143983581094928466),(721,9298122882436387487794),(722,626467786025566779028117192836),(723,626467786025566779028117192839),(724,3547445),(725,4612235510914549719069),(727,69827109330975),(730,3547447),(731,1612345298024710185),(732,841887481988622120654861598757),(738,3547457),(739,9408961000907847622825),(742,43985028718600),(744,99143944944950097314693188),(745,154487222845510),(746,2941257),(748,1824016129241759820),(749,463918596079894596),(750,1783483732595425356),(751,224307217989731),(752,193522570109007),(753,1878068121400131634),(755,1040457422433755271),(756,1265571975343562822),(758,6912925737),(760,9408979025202297249945),(762,3449175),(764,463918595878469670),(766,4685959440113609506864),(771,53331683147824),(772,21475827757),(774,1134987379439861884),(775,8121040921),(776,77380661402825826122817742),(777,77380661434359819607441570),(779,11363577184513824161817),(780,193520556695583),(781,3481957),(782,3726679203735935795280),(784,15385147566807593812028),(786,3449191),(787,188037292941399),(788,15033098265),(790,633901773896608808174005895252),(791,37480722248671019093557292),(792,1657385142790660173),(793,684627416702812184),(794,1819630178432040989),(798,3481969),(799,68726255427666),(800,1139537714687090857),(802,9298203974172413624452),(803,8523538463),(804,1878069770868924436),(805,32039854998554296000561196),(808,9076843046387409870887),(809,6510215209),(813,8560329707621384003716),(814,138549740404857),(816,1878069769795043388),(817,169330495365149),(818,9335160511064878801074),(820,3984951637365402255428),(822,6510272543),(823,1819512527667994653),(830,1117012568181407864),(832,10921436354321060249608),(833,69827176546352),(837,106397278519729434342834205),(838,1932092074602209300),(839,99516339626118),(843,16913375373),(844,139102583455768),(847,3547186),(854,2539687),(859,1477237307995709508),(861,139102583586856),(862,96717976684280812918972462),(868,24696938593),(869,9335083949869669720237),(873,9224493560170953719986),(874,139104865665144),(877,111229735725244657940938832),(884,66527702065237),(887,8121016407),(888,1148557009912176828),(890,175929175703597),(891,462801633352439191397284611399633321795590),(892,32038784929746193150550022),(893,77380661434351023514378446),(894,980563372645129426349283139664),(895,1024045),(897,77682819084263437972709545),(898,47834460635174),(899,227057674674207),(900,47834460299289),(901,1400667318572490772),(902,1787975784867209222),(903,1783634381123854382),(904,1657394489109307437),(905,9335097462319832539309),(906,14094915823607208460324),(907,11363649242107861958661),(908,981897982155833478),(909,114852638899383930502725678),(911,39034340573191),(918,138551150108828),(922,1548409),(929,202316515500080),(931,572017632325795871),(933,991292),(934,563005484462972945),(935,1035926876180766772),(936,9445881522749001416890),(937,208915598630972),(938,1144039658134085701),(939,139103522553943),(940,991249),(941,1445702215133593620),(947,32039854985043497118474284),(955,1657385143259996197),(962,208915598884893),(968,1148557008301646014),(973,1477236207812550661),(978,229253879316557),(980,196819494387759),(982,68009641365157813406564492),(986,139103523487844),(987,96724396223258462540472326),(988,6936804533563372576901),(989,210015244755038),(990,188022797295701),(991,14021056788619290386500),(992,68726255427620),(993,210015244501075),(994,3416421),(995,4058770140507771895876),(996,227069955727447),(997,70124671222156655263531144),(998,3383639),(999,391858252256149512),(1000,224868919058457),(1001,3383607),(1002,2582850441485029261320),(1003,72241877799447149084442760),(1004,5704687641),(1005,3416445),(1006,563009333559427132),(1007,4612163456618577174553),(1008,210015244730471),(1009,66498963579883003948712076),(1010,1144007222541082709),(1011,1121523316177084485),(1012,1040457421158785193),(1013,27717001310),(1014,3221561369),(1015,69827176546364),(1016,2539573),(1017,1148557009039925468),(1018,335897),(1019,843817),(1020,3383679),(1021,188022327517254),(1022,229256563826773),(1023,139103656788055),(1024,139103254085719),(1025,9445872477612233072813),(1026,1148557009912430812),(1027,1139537164662710374),(1028,1135000023152123989),(1029,9408970012505484394658),(1030,1157565308677742689),(1031,3136315830035829563397),(1032,1148557009912299708),(1033,195720251220053),(1034,3137889),(1035,196819762864198),(1036,833250051756556328),(1037,1531279404482338836),(1038,32038674240281149647765508),(1039,1548338),(1040,1878056575655247892),(1041,3416405),(1042,1603451898894786628),(1043,1657393389731881008),(1044,28522168337),(1045,3514721),(1046,30528513261094473681895444),(1047,186923755429973),(1048,74357719601440902301991080),(1049,1135030809477701717),(1050,3121493),(1051,628949711360451947674373505192),(1052,3579091735399239286804),(1053,1153060607929049209),(1054,21475860525),(1055,3137857),(1056,1148557008301686972),(1058,3355836454),(1060,1139490979067232343),(1061,1387155418031357977),(1062,210563859578960),(1064,1603340847884836949),(1065,434217),(1066,633902378470167534939766292628),(1067,32039854985043497118449708),(1069,27918082128),(1070,8389599261),(1072,69827377741911),(1073,3416373),(1074,1139530566855147724),(1077,2924885),(1078,210015244525647),(1079,609138438975003871652071751730),(1080,9334881263146218266772),(1081,1026904286313685016),(1083,436895898468384788),(1084,9408884439714182652111),(1085,1148557009912398008),(1086,9445854497302006636713),(1087,70126220762169095992148113),(1088,3449209),(1089,210015244501051),(1090,18790686725),(1091,991280),(1093,3383655),(1094,4612235516962333696082),(1095,6912925703),(1096,9335052421375286984858),(1097,111230362923552012587769936),(1098,1531270607113969684),(1099,1720444885033345118),(1101,9445872513899069612189),(1102,314474552821487180410968842286),(1103,1148557008301686905),(1105,68726255525948),(1107,21475328041),(1108,1121523316177813670),(1109,4026941478),(1110,224871670030342),(1111,3407932),(1113,3121212),(1114,8389492796),(1115,21475328017),(1116,26391030841352),(1117,9335169523762027266236),(1118,9076816018191838306482),(1119,631419243840446821342454792354),(1120,3375152),(1122,66527567380505),(1123,3137879),(1124,572025878931275824),(1125,3449161),(1126,53331683229764),(1127,9445881522749001547998),(1128,170982581944430),(1129,68725181423641),(1130,32039670540121858879045636),(1131,572010482547023901),(1132,9298203974172413624516),(1133,1333091880732491801),(1134,1139514621721690274),(1136,69825498611772),(1137,229256563998780),(1138,131407545114704),(1139,563017030140821564),(1140,169328817643556),(1142,114861087508179586625536036),(1143,12618144956902162448454),(1144,563017580701925422),(1146,2793801),(1147,53332018757652),(1150,684616968859017240),(1151,9335097462319832735908),(1152,9408979025202096079020),(1155,22884327444),(1156,20804182054),(1158,2695216),(1160,671089676497059908),(1161,1878060425020088388),(1162,436900846740586566),(1163,210015244755054),(1164,46734747312148),(1165,188023401275411),(1166,208915733127276),(1167,38388006850642804537008153),(1168,572025879065829446),(1169,23623114846),(1172,2883681),(1173,2891836),(1174,6510329916),(1176,68725986926652),(1177,8560118005450527793189),(1178,56630687735849),(1180,1783483730447704108),(1183,1837526928123895886),(1185,2621481),(1186,101716705206406),(1187,2621487),(1191,202318663221295),(1194,208915598884909),(1195,3514697),(1199,756674562896945192),(1200,3547189),(1201,193520556818449),(1202,12101519022650443743240),(1203,186923755413586),(1204,3221430292),(1205,14021056788617746677780),(1206,208915598884965),(1209,1603350193599430724),(1210,1878069770868924484),(1212,180326417072136),(1213,9335128966624020021405),(1214,1477219165248233497),(1215,1026919676791791668),(1217,15385147574503101579341),(1218,2621617),(1219,186926976639044),(1221,3547433),(1224,9408915964910768808070),(1225,3579051200253008257049),(1227,53331683213320),(1230,20804755494),(1231,12987264502454421159976),(1232,3984951637364395507720),(1234,27917492244),(1235,47834460635186),(1237,851279847053607069),(1238,59380138115120),(1240,55531847458886),(1243,631419546256495266526410383522),(1244,8560320698774472466596),(1245,9445854497301805334697),(1246,828761849185280148),(1250,117661570228358),(1253,2400521),(1254,188022327394355),(1255,56630687997972),(1257,21542150152),(1258,2629729),(1260,794684),(1261,68727664902204),(1263,794665),(1267,69827377963068),(1269,463918595878305799),(1270,69827377815605),(1271,69827377963102),(1272,9076843046387410583663),(1273,126452360929364),(1274,126458199326803),(1275,572025877991956511),(1276,186926976639058),(1277,9076843046387410083975),(1278,1022420481855627428),(1279,180324470497288),(1280,1022418282630906004),(1285,69826371108912),(1286,1819512526996881452),(1288,29058629680),(1289,572025879065493552),(1290,46733807788052),(1292,208915733127269),(1293,1135033560404377661),(1294,3547184),(1295,1135032458745126981),(1296,382843353399721992),(1298,29058342932),(1299,1603372183831986244),(1300,126037453499358650271703108),(1301,77380587620352029118365877),(1302,572025879065337881),(1303,991273),(1304,210015244525659),(1305,1139540462862303411),(1311,153937332346899),(1312,8523620443),(1313,2539579),(1314,2539539),(1316,193522570109019),(1318,130307430523052),(1319,1531279404348096532),(1320,2539603),(1321,5704458260),(1324,29058474009),(1325,66527097954324),(1326,1477236208819552264),(1327,572010484359102495),(1329,55531847098393),(1330,12101519022650443505689),(1332,111230621286068629181153360),(1333,23623114829),(1334,24696938576),(1335,3137817),(1336,238050575900698),(1337,23690469470),(1338,14020660528478205673532),(1339,25502392427),(1340,208915598377019),(1341,68726255525936),(1342,1720444884831576111),(1343,25636626539),(1344,1720545490481061935),(1346,1139542110049312935),(1348,208928685137965),(1349,1878069770868924493),(1350,25502392379),(1351,14021128846212858519629),(1352,563016480653590596),(1353,1612345298024915023),(1354,66522131365896),(1355,25300246536),(1358,1603340847884836932),(1362,8120377364),(1364,108312969494662),(1365,21475860539),(1367,1121523316176773159),(1370,210015244632123),(1371,14021056788617746849869),(1372,1819512527466668073),(1373,981902380337037398),(1374,3547196),(1375,186923084324932),(1377,227057674862686),(1383,14942434715138039472204),(1385,194072326029406),(1387,1148557009912430780),(1390,1032519071120181582840877195332),(1391,1657393389127729200),(1392,5704491033),(1393,881501563282706316697627066372),(1395,14462706768234515324934),(1397,126037305911864475387600964),(1399,3383346),(1400,491570),(1402,74357498236005667501834374),(1405,436900846606368788),(1406,77380661420849021262217422),(1408,572024230268117086),(1409,186923755462741),(1410,194072326152286),(1411,15053002578593220976646),(1412,18790686727),(1413,153937064288281),(1414,812187196989031197201966596121),(1416,170431214927919),(1417,170431214927879),(1418,6287809451552326234636451158573060),(1419,8560118005450527875111),(1420,56631627538517),(1422,13134536697925339521029),(1423,6789217039385266790485),(1425,9408961004756541432034),(1426,8120967262),(1427,188023401275474),(1428,572025879401390160),(1431,1603411766250586180),(1432,4686035998008270037021),(1433,53332153090079),(1434,7248551953),(1435,196819494387791),(1436,210015244574814),(1437,1720444883556900895),(1438,60479649742896),(1439,454916894383276052),(1440,195719848419405),(1444,1531279404347662361),(1445,1121526065091354820),(1447,1121527164602982497),(1448,1153058409308528824),(1449,1603350193733673028),(1450,1008927827197288604),(1451,1148557009912316094),(1452,9445872513899338244253),(1453,180324470562833),(1456,186923755413524),(1458,69827377963118),(1461,8120582182),(1462,15053020595191357734983),(1463,991285),(1464,9408884439712303276198),(1466,4612122914325856288828),(1467,153935184896025),(1468,1148557008301424797),(1473,8449455562006065258644),(1474,21475860533),(1475,66526158405700),(1478,45943830283361617287807000),(1481,3726548580652896616489),(1482,3383349),(1483,9187325324955051303060),(1487,1024053),(1490,18790686737),(1491,77380661420850670529659086),(1492,9335178530961348853917),(1493,24092491814),(1494,1126035161941164083),(1496,76775866388575340004229286),(1497,202315508604967),(1499,138554371571901),(1500,202317522141225),(1501,208915598770229),(1503,911161349673182041492402323532),(1504,572017632325910608),(1507,609138741206458775317888958597),(1508,69825901346857),(1509,208915598770235),(1510,210015244722286),(1511,68726255525973),(1512,991329),(1513,153937332576281),(1515,119860593524820),(1516,815235655193903188),(1517,139654017433777),(1520,71335183677961894102401192),(1522,981897982155882520),(1524,27716730967),(1528,2547809),(1532,53332153114655),(1533,76776087826073664924418232),(1535,3800470679781909250086),(1536,1603336999258464292),(1538,1657394487230062640),(1539,1148554809748234424),(1541,59152836575139768046038293449271525420),(1542,136894969708568),(1545,227056332455986),(1546,32038674249289996760563716),(1547,69825498415135),(1551,161079661477892),(1552,1148557009912447198),(1554,202317522280496),(1558,9335047910074916995096),(1560,59243969834169127742054424),(1562,85765463941141),(1563,71939646596761015184359593),(1565,8560329705974398263431),(1566,1842018978516606982),(1567,202317387923497),(1568,202317387915335),(1569,1540300897388216351),(1570,563016480787832917),(1571,8523817054),(1572,117661570228361),(1574,170431214952489),(1575,210015244755047),(1580,210015244501039),(1583,12101519022649772417049),(1586,188022327492615),(1589,188037292810310),(1591,1121520016099434630),(1592,1603350193599184932),(1594,10773132750418941878293),(1595,1603336999258267693),(1597,981897982156013608),(1599,208915598770267),(1600,2539699),(1602,991279),(1604,1035947774888738918),(1609,9445881522747390468275),(1610,227057674961006),(1611,9150287705672744869909),(1614,9371648634557662142485),(1617,8264843990133075779605),(1621,1153058409308160169),(1626,55531847458898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc40ec81630dd9 0x18720b1c8330f12 0xacc5ff461d865a 0x20ce2c8879e8567) (w 0x3a20b1c80902c5 0x2d2c1fc802d0246 0x28a2074c3e10356 0x131c3278795143e)) (q (w 0x100a0d5c23f0ed6 0xf1c01a8357074a 0x2a44fc860d0682 0x6ac20f8b83010a) (w 0x1e9c1cd827d047e 0x193c41186590b8a 0x1dac26386571056 0x6ae111865d0dda))) (q (q (w 0x1dec0d583710f11 0x1eba0d5c76b02c6 0x1dec0d5860d86e6 0x100a0d5c76b02c6) (w 0xd5c1a9833f0682 0x182c02681ca8807 0x1dea0e5c3cd132e 0x18363b581630c1a)) (q (w 0x6ae30681ab0cb9 0x16c32485690185 0x197658e88d48c1b 0x202602d82951441) (w 0x210e55c881d0a79 0x23c07b89ff0d0d 0x29644ef85d70ede 0x25c04987390d82)))) (q (q (q (w 0xa541f2814f010a 0x23e3bd880900b6 0x114432e48098c1a 0x11441be465d8932) (w 0x2c1a1bec3dd0562 0x15343404847987a 0x53c24d821d0b62 0xdf4423803b00b6)) (q (w 0x23c30f85ef1606 0x25f453283010eea 0xa544048a590bae 0x23c52c861f12e6) (w 0x28bc3a2408f852a 0x284432c437d80de 0x1ff431c468183b2 0x20261be84470922))) (q (q (w 0x19a2427c97506f9 0x118421088d507b6 0x209c09982a50076 0x18e4028853d12fa) (w 0x76422385890b9e 0xdd434e884f0cd3 0xcb419483250e76 0xf943a0897f1012)) (q (w 0x1cdc25b81d906fa 0x202639f8a2f0e8a 0x5462238151104d 0x5445478c7f021d) (w 0x18f41228253187e 0x1a043e287db1116 0x1314327864d0caa 0x5461be8809088e))))) (q (q (q (q (w 0xdf4223832d187d 0x5443a283750e76 0x2a7414a873682a3 0x54431c87c50d03) (w 0x5461be84471012 0xbc2340c61f0d01 0x1a740ec86811316 0xdf4223880902a2)) (q (w 0x11842a9873a85e3 0x1cf45a880590a62 0xbc628882f103b2 0xbc43a486470db1) (w 0x53c11585ed0e7e 0x7ac57842f18176 0x1c14050437d848a 0x31406080370072))) (q (q (w 0x2732001c0010006 0x1f3410f821b0076 0x158c00185670fa6 0x9f40e7825502f6) (w 0xdf4017883d0502 0x504200874e8007 0x73c1b085970b06 0x86c41e8281093a)) (q (w 0x1f4c3e685c3043e 0xdf43a085670ade 0xab40a0402f80de 0xde0e785970b06) (w 0x16ec3e980410009 0xdf438e80370502 0xc01788850182 0x94c12a82f10e82)))) (q (q (q (w 0x1f34635403780de 0x154452240418fa6 0x160c2a081411236 0x16ec14081cf0b2e) (w 0x22141be80370082 0xbc43a08003005e 0x1cda01bc06f04a6 0x13f40e7859b015e)) (q (w 0x3041be8253006e 0xbc43a08003005e 0x1d4c167402f80de 0x1043ed844d060e) (w 0x16f445689db17d2 0x2bc413e84970b76 0x1bc3a08003005e 0x8d2001c3750d3a))) (q (q (w 0x4cc08688a90242 0x232c2c5815911b6 0x174c062402f80b6 0x286057859a806f) (w 0x9aa001c00307e1 0x251c3874121874e 0x30406280890966 0x18042e285710fb6)) (q (w 0x5fa0a0c9290c16 0x954451417b84e2 0xbc612a860684d7 0xfc6300849511c5) (w 0xcb45a784611679 0x1cf40fd80030e76 0xc39d815103b2 0xdcc39c8737067a)))))) (q (q (q (q (q (w 0xdcc39c873704c6 0x2ee4017863a82a3 0x7641968b4f08c2 0x98e3e882ce83f7) (w 0x1a7403781410e6d 0xe0a880030e76 0x1be19182a91199 0x5461cb83431229)) (q (w 0x2b8a1a1c4671679 0x293c029853b0932 0x10542954397818e 0x12cc062441586da) (w 0x29ac30c826288cf 0x113c0e9439b8736 0x1d145e8873a83a7 0x532269c4d30006))) (q (q (w 0x20f4462403f807e 0x53626386590b8a 0x184227ec53b0235 0x1fe45e6454185b6) (w 0x1a722b1c4c90c9a 0x17143a084d30212 0xc3a284c90cb2 0x134e0458c148007)) (q (w 0x7ac0da898310ad 0x2d9410d821f093a 0x19642e284f70b6a 0xed432787db09b2) (w 0x19343fc87bb075a 0x23544b344f7898e 0xe1c1c58aba8b07 0x151c02688b88ba7)))) (q (q (q (w 0xa742cd8115103a 0x125c24d81ed03d6 0x16ec3fc844b0eea 0x76414085bd0f8a) (w 0xa042dd87d30436 0x23c3ae411583b2 0x184614c83ec8c0f 0x149e25d84e90a4d)) (q (w 0x22dc03c823f00d5 0x2a542e2855f010a 0x76c26180570cb2 0x1ae0f6847c80af) (w 0xe842d584951665 0x1daa03cc6dd0d7e 0x15021d0c77b02c6 0x16d4528447d877a))) (q (q (w 0x1df4010876c8abf 0x1b0401086be8b57 0x1dcc01087628d03 0x1b660d586b08d3b) (w 0x1dbc382c0210ebd 0x1c763ff87728e1f 0x3b239bc8010edd 0xbd411a820b0412)) (q (w 0x3b634b845f05f2 0x1a5e23f817d17c1 0xa8c1fc812d17c1 0x271416888d908be) (w 0x106420b817d0292 0x2dd20a4c3e11062 0x108c32d4739851a 0x1cf647a83568e77))))) (q (q (q (q (w 0x1e2217cc2f91695 0xc64637473f87a2 0x13b41c186d28633 0x13b60a28b708707) (w 0x423a0c83502fd 0x8942b082690f72 0x1d2614a88f68e8b 0x2d223a7c2530b39)) (q (w 0x1b023a0c4470e82 0x2db23dcc6bf0056 0x111456b47bb987a 0x20065e786a68fff) (w 0x7fe0ff84991059 0x23b21e4c1e10791 0x202622387c50fb6 0x1972416c9650d4d))) (q (q (w 0x13fc30d82cb009a 0x48434a404d852a 0xa5408981fe8cbb 0xe241c88bd683ff) (w 0x213e4ef8726906b 0x1df22d0c33d0b41 0x76441347e58fca 0xcf402d8036904f)) (q (w 0xde3f287330efa 0x210a42ccab710ad 0x2a2404a8089015e 0xac0b180bf151a) (w 0x15342b487db055e 0x1eac2b785c30ada 0x1f94399805b018a 0x1e2a01bc0370efa)))) (q (q (q (w 0xdc35983750b42 0xb442d340378efa 0xf8411d847f15ea 0xdcc3ec86b2817f) (w 0xdbc01b423b806e 0xd0402a81ca8b43 0x72e1968cb5132e 0x1e2a2d3c373006d)) (q (w 0x277c3c541fb83f6 0x2143a447e58b42 0x30ec3cb84af0422 0x14d43a282690bce) (w 0xc43e8225006e 0x1ccc21384b70476 0xde2d0878b0fca 0x1fa438180290a95))) (q (q (w 0xf8425b887d0cb6 0x7ec399465b8846 0x168411d80030cb6 0x1e5a0fdc5a70d66) (w 0xdc36881fb0172 0x16843c585a70d66 0x10fc39d40378eda 0x1a5205cc42707c2)) (q (w 0x7ee351832d031a 0x14d211dc2290d41 0x144435084f106ea 0x32aa2d0c23b1956) (w 0x63436e423b8476 0x169e606818d865a 0xdc11d85310ebe 0xa64148423b8b42))))))) (q (q (q (q (q (q (w 0xb8447783ed057e 0xc3c51888830f86 0x1fe4465876107b6 0x2d3c01287c50f9a) (w 0x11a430085ff0c06 0x2f041e5846108d6 0x30341cf832d0eca 0x17c41ba80370ebe)) (q (w 0x109c11d86a10ed6 0x1dbc3c180730477 0x1aac03986a28523 0xa46148823b06ea) (w 0x1ca15fca7700e5 0x7a415f865f1826 0x1b8a039c23b067a 0x8a405c833d0c7e))) (q (q (w 0x8ec19e8b3309e2 0x1ce14880730006 0xafe12785230201 0x18fc3b883e1087d) (w 0x1ce417c430f89e2 0x1dc41f0864501d2 0x168c213863f061e 0x150c04284f103d2)) (q (w 0x3a61968003049e 0x16a410e893311d1 0x13e4330866b0b5a 0x150c0f48495069e) (w 0x1a1c03380f301d2 0x7a412785a3057e 0x13c411484270006 0x1a1c43f80c881d3)))) (q (q (q (w 0x9ac59a810d0d82 0x2e43b884470f82 0x3a421384f10452 0xa44066823b00e6) (w 0x35420f818a80e7 0xe4411858281ab 0x18042248469009e 0x26c44d68b3d132e)) (q (w 0x76c14a832d0202 0xac06a87710eea 0x6c01c8524809f 0x26c44cb88770682) (w 0xa5402780e9996a 0xcb40a780d50ee2 0x2c5c484404f8056 0x182c2e285b50502))) (q (q (w 0x4c43438067079a 0x109c0278003065a 0xac11485f1006e 0x8ec03983a10522) (w 0x1ce01586de809f 0x1a8c14880b50475 0x2004352404f809e 0x13c1b9865b06de)) (q (w 0x197401b40b58476 0x89405a86b110f6 0x109c1b9836f0d4a 0x23f430e40d5809e) (w 0x21ec01b80d5092a 0x2d4358836f0d4a 0x8ec32d86a7044a 0x2d6027842706e6))))) (q (q (q (q (w 0x142c1b484ed03c9 0x12dc29684e30c26 0x93c45940d5884e 0x21ca098c0b50006) (w 0x17bc1a8828d1696 0x13e42228495157a 0xc12781311776 0x2d5a098c23b016a)) (q (w 0x8e61de86650472 0x115440282f31695 0x9844db823917ca 0xf840278427096e) (w 0x7cc36942918c82 0x15541a841f389ce 0x25842f782bf8cf2 0x7cc022841908c2))) (q (q (w 0x2d2c1468aa90692 0x109c25b845511fe 0xf8411d80b50006 0xdc320804f0bce) (w 0x33409886b10522 0x146447e86a485e7 0x11844b0867906de 0xd240f980450832)) (q (w 0x109c25b81290c66 0x13c2f383e10006 0x33414880370c82 0xc3e00482a285f3) (w 0x1140c787d70831 0x11845a786a4869f 0x12540f2851501fe 0x26c33c83510d26)))) (q (q (q (w 0x24242d685b51046 0x61c2738bb10266 0xc3c3198029069e 0xbcc17c8235051a) (w 0x179c3208291006e 0x13c21384b707c2 0x2d4001823b019a 0xafa07fc1310d62)) (q (w 0x24242d685b51046 0x1a4c16f83cc8523 0xefc2398c20857f 0xcb415f80d5185a) (w 0x2d400180cd0476 0x4c4358836f0d4a 0x7e449540d5809e 0xa541e483c31072))) (q (q (w 0x25e401c88d48263 0x13fc4b38b410232 0x16c441187c503c2 0x4c41d187f10b5a) (w 0xdc14a832d1362 0x8ec07f86a701aa 0x1a9435580b50006 0x13c1b9804f06de)) (q (w 0x82c3d68644809f 0x2d2c1fc802d025a 0x1a5205ac42307c2 0x1a841b786a313ee) (w 0x3b206ac6b10d4a 0x170205ac0b508b2 0x3dc140867b1052 0x40c0038645016a)))))) (q (q (q (q (q (w 0x1641b78c0708c2 0xc34980d5006e 0x12dc11f824f04aa 0x76421183e10d4a) (w 0x166358804f0d36 0x1f6c33087e709f5 0x1ac435088af016b 0x1884294405980b2)) (q (w 0x1a6c22381d9052a 0x16f414040d5809e 0x3b6027869b03b2 0x232c10c81531059) (w 0x30fc321863b0b6a 0x211207fc3250612 0x100407f8471026a 0x354122825303b2))) (q (q (w 0xa541f6849b18e2 0x1a6c35587db1432 0x1643538447009e 0x3b43e286a10d62) (w 0x209c34f864281ab 0xa541f6849b01aa 0x1a9c22380ed0f8a 0x13c34d86b100b2)) (q (w 0x1ac10f40598d42 0xdbc34c40d58436 0x1b7202cc6a500b2 0xa5431040ed8056) (w 0x2d43bf40ff888e 0x1c9445385bd01fe 0x1dbc3af802b0e7e 0x56c02a881c816b)))) (q (q (q (w 0x1f4c2c58a450432 0x91414085bb0b7e 0x4340f381d904a6 0x89c0538217172e) (w 0x93c12a80030d86 0xac39f80b5047e 0x1641b9876f0ebe 0x2d602787250f06)) (q (w 0x219208ccc771815 0x3400980170022 0xdd405a400d8716 0x11640ce401180b2) (w 0x26e202cc07b0102 0x13433340818256 0x32d41c6817f061a 0xcb4223829505c6))) (q (q (w 0x98423b80be809b 0x4205ac423096e 0x13c432240bf83f6 0x146a096c42307c2) (w 0x8d2098c4750622 0x40c59141538382 0x218c106417f896e 0xa0c22285bd07f2)) (q (w 0x190c1a2832d091a 0x19b435a419d92c2 0x1e419e80630383 0x93c0ce805901e6) (w 0x2d3c230804f0006 0xf04168833905ee 0x1661f084230022 0x14d41a680810261))))) (q (q (q (q (w 0xb5402c822716a2 0x3c00389fb025a 0xf0402784b70206 0xf8405f84f1019a) (w 0x1660088b4f0846 0x4402c866d0dc5 0x13c143872280b3 0x1643b88b4f08c2)) (q (w 0x76453d40598022 0x44027872300b2 0x1b72031c0110cda 0x18c37386d7009a) (w 0x16602c804f0022 0x134606406386e6 0xa1a026c6ab06b2 0x1a6c4278b4f08c2))) (q (q (w 0x1e61b98011009e 0x13434d408180b2 0x164027808100c6 0x115406d404d8022) (w 0x21ec11385a5025e 0xe8400384e30a5a 0x13c1f0842302fe 0x1ed43ca4059809a)) (q (w 0x166026837300b2 0x1bc40f7838317c9 0x1c4c46e8071031e 0x14b443d84750456) (w 0x108c5a7826109c6 0x16435386b107c2 0x1340668011009e 0xdc52f86e280b3)))) (q (q (q (w 0x13c39381d900b2 0x1aea02cc011065a 0x13402783a1050e 0x4402c8b4f08c2) (w 0xf3c0cc405980f2 0x128c07d808d013a 0x18e0f4811303fe 0x184a038c2950e41)) (q (w 0xcac08840798a5a 0xb84249849107de 0x18f451885171106 0x11ac23487f90f8a) (w 0x16ec2de85c1086e 0x2060ec82811416 0x3b2031c29500c5 0x30fa05fc0110cda))) (q (q (w 0x2b5c56e84450c72 0x9a42208638819b 0xc61f87b9044e 0x214c08a832d0396) (w 0x303414a86bb0eea 0x1341b983a100b2 0x3b206dc011009e 0xdcc1d080db0c8e)) (q (w 0x2fc1d040db809a 0x2e4a05fc04d06e6 0x76419680cd047e 0x1aec06d80370022) (w 0xa54027804d0742 0xdcc05f8059181a 0x33413487b881db 0x3b4001832d0396)))))))) (q (q (q (q (q (q (q (w 0x2fc6068775052a 0xe8435d80db006e 0x134008804f06e6 0x297c34a40bf80b2) (w 0xcb40ec80cd006e 0xa540e5869304d2 0x1a6c00880590d42 0x2fc35886ab009e)) (q (w 0x18a026c003009a 0x44350804d03b2 0x13c05f869b0d56 0x764460401180b2) (w 0x13e02085ba809b 0x159a02cc255123d 0x9543f74063992a 0x33612b8730817f))) (q (q (w 0x1b0206dc6470dc1 0x106a05fc4d9017e 0x4c38c40ed8572 0x3ce427877e8027) (w 0x4dc07dc325108d 0x30c29e8a6512fa 0x17ac2b8898b09fe 0x76402d82950bde)) (q (w 0x259c2ab80c48223 0x7643f680108227 0x4b63038770822b 0x19a2009c0170025) (w 0x11a41948a190fb6 0x111c13b8409086e 0xdfa00bc1d9052a 0x3104161412f888e)))) (q (q (q (w 0x4c631c85cf064a 0xb3c0bfc33f0c7d 0x111c0988b0d0652 0x19120ccc5cb0b9e) (w 0x6761f08149178e 0x30f40e5c1370575 0x2c0c1948325059e 0x44430681d90812)) (q (w 0x1d7c3c18725088e 0xd820fdc4010efe 0x16d42fa821f155e 0x7fe28a86790ce6) (w 0x14540ff855f0cf1 0xf840a940bf817e 0x7d441b41538846 0x4ac10186d31016))) (q (q (w 0x67416a834d02a6 0x894081800f02ae 0x7fe25b842307c2 0x11541c582090a1d) (w 0x1394432420b91fe 0x35e06b850b08ee 0x35c1c385010949 0x8d45a582030412)) (q (w 0x7fc389820b0546 0xf84081800f000e 0x89421184b702ae 0x4cc18b86ba81af) (w 0x35c0a483e10832 0x4405d837709a2 0x12dc0018423044a 0x81c3f180be81af))))) (q (q (q (q (w 0x3c0fa834d0da6 0x118416a82f702a6 0x20dc0a4819d0632 0xdc39f80b909b2) (w 0x301c29983d707a6 0x12dc1bb80d716a2 0x108c00180110176 0xf8425b80b6801f)) (q (w 0x196c392805b0846 0x2de008836f0006 0x11141fc810d04dd 0x764017863b0912) (w 0x1c9402d842307c2 0x196c05b84610022 0x3e007836f0006 0xdbc39281d91219))) (q (q (w 0x4440e586f6805f 0x25f453283010652 0x100439281d9005e 0x1d7c14a878306b2) (w 0x3c1b7877f0022 0x44025871e805f 0xb2c07d80c2816f 0xf6c4f885148173)) (q (w 0x14c29d8ae30926 0x1f142b786790172 0x87c2d685b30b6a 0xd6415282950802) (w 0x1254468821a80a7 0x21c465140bf893a 0x118405f8355010a 0x4cc20e841b095e)))) (q (q (q (w 0xa5405d84b700a6 0xdc112814f0022 0xa940018427017a 0x15ca029c36f016e) (w 0x87c10d80b9092e 0x16d42b887f9148a 0x100402985ef0bca 0x53c008829506b2)) (q (w 0xc21380bd006e 0x328c1cb4053816e 0x175c2b882950176 0x2de2e787c51046) (w 0x30ec1ed8a2713f9 0x1f1405b82690e8a 0xdbc00882950b9e 0xc1128427029e))) (q (q (w 0x5cc1ed8a26816f 0x19ba05cc1471876 0xa0413e8a45010e 0x17bc2e285b50ae2) (w 0x2ec65186c3149e 0x287430f40bf8f06 0x1d1402f80b90392 0xca419288d5017e)) (q (w 0xb143cd80470096 0x2d6c0298689058e 0xbc2138225016e 0xa543c180030022) (w 0x3c1b7877f0ebe 0x14e213887c805f 0x144400b85350e4a 0x5e39f8011096e)))))) (q (q (q (q (q (w 0xf6c15280471341 0x171c27681dd02ea 0x269202fc427028a 0x17c07a80850c92) (w 0x111c14a8003044a 0xdbc008874d0d12 0x1b0c00b803703f6 0x1dfc017873f0e82)) (q (w 0x441ac836f0ebe 0x25b200bc00f0006 0xdda017c29b02ca 0x17e00b80110176) (w 0x2de19e805b0225 0x206c1b08c650f75 0x208c54587cd1606 0x2e619e85690ace))) (q (q (w 0x2dc10d849b15c5 0xa5404a80af0afa 0x186c2f785b5055e 0x304008882f0bd6) (w 0x13f205cc0110172 0x31c407f87cf032e 0x17dc27f897d0f8a 0x208c40d8095052a)) (q (w 0x2e419e83610be6 0x10ec44640b98022 0x2e619e80b9086a 0x66205fc29515d5) (w 0x89405f85690fa2 0x1dd404782950e46 0xc00884010172 0x23c02987228173)))) (q (q (q (w 0x2e439f85330056 0x14e0018011096e 0x86c632829d0b25 0x17cc338883d043e) (w 0x23e26c85bd0b5a 0x3d433b80850d19 0x7ac2ce81af053a 0x176416783df0bc6)) (q (w 0x23c3ed898312aa 0x1640a583a90d8a 0x301c01b84d910c2 0x10040a78427044a) (w 0x58c008878f0006 0x1c9a02cc33d0056 0x1dc400880590fea 0x5c007805f00a6))) (q (q (w 0x15fc4aa811a80a7 0xfbc04782cf0fb6 0x136424d849d08a2 0x126c2238611088e) (w 0x16624e808f0f8a 0x11845a083db10dd 0x253c28a82fd0232 0x19e453a89551796)) (q (w 0x16d43e287db0c7a 0x16410d85ad0b62 0x218422383af0752 0x14cc01b873f09b2) (w 0x109c112887d180e 0x1d743b081150e42 0x5c02987650ebe 0xc25b8401001e))))) (q (q (q (q (w 0x11cc1df88ce801f 0x14e14a812e802f 0x3c1e086290021 0xa3c4658b0c80b3) (w 0x24a42e582cf0c06 0x21b41968a410fa2 0x754117885680bf 0xa0413e8a6b039e)) (q (w 0x15bc2b885c30c16 0x1f4c3fc886d00be 0x17fc1e6405f9482 0x1cac390832d00be) (w 0x3c008840113be 0x23e4ef800e80bf 0x31ea05cc05900bd 0x5c13480eb0de2))) (q (q (w 0x1c840a087310a5a 0x3c00184b70e46 0x3c4ef80c38022 0x2e605c803700b2) (w 0x94145814701d9 0xe5456140d7884e 0xf406383eb0ace 0x51c15c8175008e)) (q (w 0x1a3c61d837681d7 0x3ee134853481db 0x14d415c856102b9 0x9c20e81751892) (w 0x5140de847708ea 0x3ea013c0ed01ea 0x3b607a821108ea 0x5d407dc1c912d1)))) (q (q (q (w 0x14d428f840f007a 0x3ec075403d8782 0xddc01e852d006e 0x104407680850d1e) (w 0x9c25384af095a 0x8941e080bb08c2 0x109c25b800310fa 0xf6008800f0172)) (q (w 0x2ac05280d706ed 0xf0400180110176 0x202430040a5801e 0x1dc41ca832d0796) (w 0x14d41b5852b0ef6 0x43461b823f04d2 0x28044de8211030e 0x129c25780a501ea))) (q (q (w 0x3c1e0803d004a 0xc43e822500b2 0xf605c8427096e 0x2ec1f08027169d) (w 0x89400783c10022 0x109c25b800310fa 0x9d2013c03d0172 0x11c4e9403d8a42)) (q (w 0x6e411f87cb04fa 0x12bc07a8211028a 0x21f401e8025014a 0x4425b8427044a) (w 0x96013800f0006 0x277c061805f006d 0xf0405d837706b2 0x960088025001e))))))) (q (q (q (q (q (q (w 0xd5c079828d1125 0x1814411863d16c2 0xf0419689290c02 0x9435c8093001e) (w 0x9e04787210022 0x41a01ec5ff1251 0xa040ea81cf14fe 0x24a430586030b8a)) (q (w 0x3c01b803d0ff2 0x27c001403d8022 0x1dac50f899280b3 0x1d8202fc32d04d6) (w 0x17c3ca808f8282 0xf405e801100b2 0x3c0018027084e 0x1afc0a086ce80b3))) (q (q (w 0xf405e801100b2 0x940018027084e 0x11a409d400f801e 0x9e56983c6804b) (w 0x1bc428583810025 0x62201ec4e30a5a 0x2e542cf40598362 0x154a02fc10d1096)) (q (w 0x3a04fc1b1036a 0x25c5b040a58fe2 0x7dc0b087710eba 0x208c00880bb001e) (w 0x5843ae8097134a 0x4405d800f03ee 0xf840198b4a8157 0x17c3ae40338846)))) (q (q (q (w 0x2ec00781f702c2 0x25842f7405f8022 0x17c11a828d06ae 0x7dc0b0875d012e) (w 0x2ac00880bb001e 0x115c02288a880bf 0x224401985a506d2 0x108c1f0805f05aa)) (q (w 0x69400480830962 0x2382041c00f03ee 0x5d40238201012e 0x13443208045047e) (w 0x1434086803717b6 0x54c40285070d2e 0x12ac041801308aa 0xf84008800f03ee))) (q (q (w 0x622022cb4f0846 0x64c1208b090eca 0xa0413e82190c2e 0x19e42e285b50b52) (w 0x135c03181e90a2a 0x53c0d783670da6 0x43401b847f020a 0x11540a988050d2e)) (q (w 0x100402286650026 0x3c0fb8011096e 0x108c1f08b4f08c2 0xe44009404580be) (w 0x9344ec40638712 0x11403187d90d7e 0x42022c00f0022 0x1143af80838fb2))))) (q (q (q (q (w 0x116007805f06de 0x115423f82390025 0x7dc25b8be11062 0x60421183e1001e) (w 0x12a436140ab830e 0xda45a7838500c6 0x8e411e810508fe 0x3c00884b7068e)) (q (w 0x61c21183e106de 0x2e602f804509ce 0x4a4142834903e5 0x4c22a81531696) (w 0x11405585e70172 0x5da022c00b00be 0x8fc0e4850b09a2 0x139c0f488ab108a))) (q (q (w 0x115c00581c3031e 0x8d401482d10066 0x179c1a4815d0252 0x105c05a88a90266) (w 0x4405d836f0826 0x17c21183e1096e 0x2ae022800f03ee 0xa4442281db0d09)) (q (w 0x140c5a8894500fa 0xa3401680290156 0xd240ae8129046a 0xdc168803303d2) (w 0x1184454813304c2 0x2d42f3831f062a 0x2ec1b78413082e 0x108c1f084b70022)))) (q (q (q (w 0x17c022800f03ee 0xb40f9847a805b 0x2d418e818f0bce 0x22a420b84570386) (w 0x11416884130066 0x12dc1f084230016 0x4400781f70176 0x2422016c05f06de)) (q (w 0x9040c4403397e2 0x16ec08b8b0904fa 0x16cc3e988630ade 0xcc04f87f10b5a) (w 0x3c0f48401029e 0xb43b087650022 0xce02f836f0ebe 0x440198a630e41))) (q (q (w 0xb43b0836f0ebe 0x2d0446a402d80be 0x443ec800e8067 0x29cc2ac4011805a) (w 0x44041876a805b 0x1f4c0524011801e 0x440078b850b76 0x461128002801f)) (q (w 0x1eda01bc139046d 0x754117825d027e 0x9f43f8821f039e 0x17142da85710502) (w 0x19e43158432808b 0x12d41db854080bf 0x2eac3d4407d801e 0x118c3a34083827a)))))) (q (q (q (q (q (w 0x29624a8b00813f 0x28609e813f0141 0x126c24c811d0c2d 0x193c41186590b52) (w 0x1ddc1f740ab812e 0x8439140b58896 0x10f205ec7210173 0x2844e740c3874e)) (q (w 0x153c41e821b03d6 0xcf41b085fb0b6a 0x3c3948721055a 0x16ec32684c70e5e) (w 0x10c32640d78e56 0xdd439740438cb2 0x28fc23340eb8042 0x15c43ed863d0dfa))) (q (q (w 0x182c30086050b8a 0xdcc34d832d1252 0x1c8400787290e56 0xdcc34d40ed8e62) (w 0x29e053800281e7 0x1c8207ac1f10005 0x3b439186d717f2 0x11ac53e848e81db)) (q (w 0x17bc335896a81f7 0x41613280028207 0xa088c2270005 0x84c0014113841e) (w 0x45e1088002822b 0xa08cc2150005 0x28c001411d842e 0x2a605480028147)))) (q (q (q (w 0xa094c2230005 0x7bc0014125824a 0x51e12f8002825f 0xa093c1270005) (w 0x9a4001412b8256 0x54e13380028293 0xa0abc54b0005 0x200c00141619356)) (q (w 0x61e46e800282cb 0xa0cbc9fd0005 0x28ac00141999402 0x6965148002833b) (w 0xa0d8ca850005 0x2e0c00141b59136 0x72e5ec80028373 0xa0eec41f0005))) (q (q (w 0x2c7c001416b82d6 0x7c6649800283df 0xa0f9c1f705c9 0x324001406d80da) (w 0x33e06780028193 0xa0fac8550005 0x3bc00141f78ac2 0x7ee150800281df)) (q (w 0xa0ffc68f0005 0x6ac00142018d96 0x80e36c80028357 0xa0c2c1850005) (w 0x2fc00142078882 0xa7c44a87168007 0x1da40078762817f 0x82e4358b488413))))) (q (q (q (q (w 0x836284844510a2 0x1b72107c7d90eb9 0xac3b9407380e6 0x2a2c42b42118412) (w 0x84e22387db18fe 0x51e09781470231 0x1d3a10ac19907f5 0x118c2b14217848a)) (q (w 0x89616b875c8447 0x1b320b1c02b02c5 0x1fc418d42278d02 0x8ae2e285b504fa) (w 0x8be0f4824d15e1 0x8d657884970fdd 0x8de0428a530eb9 0x1fe43f08ab50761))) (q (q (w 0x73c0ea83250652 0x21442fe87c70c2a 0x8e623183dd052a 0x8ee24b8bab0305) (w 0x4e4189423d8626 0xdd43bc425788c6 0x5ee223817a84bf 0x8fc0428a110205)) (q (w 0x5dc0cb81990392 0x774093818b02ae 0x1dcc0bd87710852 0x1de411484f1001e) (w 0x55e3bc80bb181a 0x55c0c5c24f13b1 0x23520abc25f0ede 0x2cdc5a082b1003e)))) (q (q (q (w 0x32d44d881e116c2 0x21ec214877107ba 0x1f1444583c50efa 0xf3430085ff1046) (w 0x3c3b9832d0eea 0x97c3b787790452 0x2ec60681570ef6 0xac401941578ef2)) (q (w 0xa544d8896700de 0x3c3fb87728067 0x55c391877903bb 0x996331875c84c3) (w 0x75e12781d70cc1 0x45a133c74b04c1 0x131c32c85b51902 0x9e4443426984c2))) (q (q (w 0x18408981e70432 0x131c32c85b5024e 0x616134818504c2 0x6143918a2f04c1) (w 0x3d408b4185847e 0x6160c2826684d3 0x1a6c133c72b0299 0x4ae095811884d7)) (q (w 0x1c8a03cc4b500f1 0x3b4392836f02be 0x220427884c50e5e 0x2ce2137c8970ce6) (w 0x9d6262864d0ff2 0x9e60ea86f50911 0x1c840b183730e45 0x1cac02242858d36))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc59c8679050a 0x31ea022c26f04ea 0x20141df83bd08aa 0x1cbc07680790d76) (w 0x11439986f3164a 0x12f41dc861284df 0x9d637986bb0a5e 0x1ae407b8077152d)) (q (w 0x10bc1fb83d90f0a 0x193c1b887db0d36 0x2bf426284a709ae 0xee425e82750e62) (w 0x1de168836f0e5e 0xa1606680fd00fd 0x1c8203bc40100ed 0x19fa142c731050a))) (q (q (w 0xc8419a83d500ae 0x3dc5d2867e80af 0x15c41dc805707b2 0x1a6a02bc4c50cb2) (w 0x15e02b80f786e2 0x31ec02b83710509 0xdbc397807708fa 0x15e25e82750802)) (q (w 0x1cc41b8826b0e5d 0x1c9413a80570a62 0x1de022873304de 0x1cbc133c2670e61) (w 0x15e13a80570a62 0x1a6a075c0eb0e41 0xd743e680eb01ae 0x1dc391833d055a)))) (q (q (q (w 0x9bc39282750e62 0x11639080450e66 0x1cbc34d827504cd 0x12cc54a4077801e) (w 0x1cbc623873284cf 0x1ca403b8729001e 0x2c94392426f808a 0x1ca4007872f04de)) (q (w 0xdc4392426f808a 0x3c592872e84eb 0x9bc13a80450e52 0x1ca4007872f017a) (w 0x2f443974045808a 0x1de1b8807684df 0x1c92142c325090d 0x1ccc03b828797a2))) (q (q (w 0x42203bc00f0e5e 0x1ae2145c72f0e56 0x22ec1cc81490d16 0xa2c34d83710e4a) (w 0x108415b8c7b08aa 0xc340f381330cca 0x1fc410d821f08c2 0xf84022872b179a)) (q (w 0x19642da85c5097e 0x195c415864d0ff2 0x1dc007872f0996 0x13dc36b428b8e62) (w 0x1dc390872b0516 0x174203bc00f0e5e 0xd040f1428b8b92 0xd4416582c30036))))) (q (q (q (q (w 0x114c147832906ae 0x1cac09d819b0b2e 0x195c4ab864f1046 0x215a0cdc7210986) (w 0x66c24383290e22 0x195431e84630e56 0xeb436b419b8986 0x1cbc1f2819b008a)) (q (w 0x1b6a0cdc0770e52 0x2a4c192828d07b6 0x255c31e819b0606 0x193432b86551116) (w 0x114397842f0986 0x66e03b872908c6 0x1cc426b853307e9 0x17142318c4f0a2a))) (q (q (w 0x78e31b87f90c86 0x257c392836f0335 0xdbc397419b808a 0x19cc44084c30523) (w 0xa7e3948463156a 0x1934150c7f91569 0x2efa157c72f098e 0x19dc31e882b14d6)) (q (w 0x3b42788ab50cea 0xcb41cc83a3055e 0x1ca4231829f0e4a 0x3ec5d98182853f) (w 0x19343fc888b08c6 0x18ba07dc6550c7a 0x78c0e7894f0696 0x5e403b872907ca)))) (q (q (q (w 0x18bc31e894e8307 0x1cbc2618b650caa 0x1ca423183290306 0xeb44af872502f2) (w 0xa7c0cd86d7076a 0x5e61f2804500ee 0x1cbc0f181cf091d 0x1c940bc80fb0986)) (q (w 0x118c14f819b12be 0x1dc394804507ca 0xeb41da82ce81f7 0x60e076826e82f3) (w 0x1ccc0c1807904dd 0x1bcc022839501f6 0x66e1b78724808b 0x1ccc02280570e49))) (q (q (w 0x3dc03b872901f6 0x2e4022c0450e4a 0x1f3406b40578e42 0xab4075869b06c2) (w 0x1c84391833d02c6 0x3b4392800f0e52 0x11435d80570e5e 0x3345128102808b)) (q (w 0xdbc39186bb02c6 0xdd434d80fd0e42 0x3f455240578e42 0x15c39787210d36) (w 0x2e61b8872280ef 0x1cbc03b87210042 0x3ac05c405780ae 0xe3c135873080ef)))))) (q (q (q (q (q (w 0x15c03b80450e5e 0x1cac3ef87228173 0x1cc405c800f0e52 0x1a6c0228057071e) (w 0x28202bc72100ee 0x15a03bc403151a 0x1c9202bc0b906de 0x2e602b84f10306)) (q (w 0x308206bc057050d 0x35c3978ad711ca 0x52463d83bf065a 0x1c9402283890722) (w 0x58c391873100ae 0x1ea06bc7210172 0x31c0a9804701f2 0x15c417d82ef0de2))) (q (q (w 0x24a423e860b0726 0x6b433f800f097a 0xdcc34d872101fa 0x15c02287250a5a) (w 0x2e40b187230e62 0x1c9413780d70e42 0xb7c494407b80ae 0x7943ff40d78e42)) (q (w 0x308423081c7090e 0x18f4261872f16ae 0x24a430186051102 0xe4463d83bf065a) (w 0x1ec06b86b90712 0x15c39280450de6 0x2e40b187230e62 0x2cec36b40458e42)))) (q (q (q (w 0x130c397800f0e52 0x17fc30187f91102 0x15c392832d133e 0x712022c0450e66) (w 0x261c08c40579502 0x2e6042811880f7 0x215a06bc57117a5 0xe641d18631016a)) (q (w 0x2ce431e81b3156a 0x18142e2888b0ff2 0xf74395860b0bfe 0x3ae23180450e4e) (w 0x1f0c12e81f9149d 0x1cac13e86090e2a 0x1f1441186590b8a 0x1fe462c88830c9e))) (q (q (w 0x1c9c39084cb0c9a 0x3e627880df008a 0x2f2c4a781fd0425 0x1f6c22384d912aa) (w 0x3ee32a863d0c9e 0x2ac08d801f149d 0x208c1f683f30932 0x2afa00fc64f0f8a)) (q (w 0x132c327882300e2 0x2ae39080450e4e 0x7a081cc8505c1 0x18f4081894f0af6) (w 0x2972081c4cb0caa 0xf6c29d8417054a 0x1f1441183ed003e 0x7e32b89570c9e))))) (q (q (q (q (w 0x112424085990515 0x118439484bf003e 0x40c2708ab50fc2 0x19343fc83590e56) (w 0x1c84265865712ae 0x1ba200fc0450e4e 0xc0c07c41038896 0x1c40558103003e)) (q (w 0x195c4ab84c10862 0x1c9c26580fb0e62 0x7e3958721008a 0x1c423483030a31) (w 0x195c4ab864d0ff2 0x2ae02287270996 0x123c0e78abf05c1 0x152207ccab5090e))) (q (q (w 0x745b08ae3011a 0x105c2bc83db1802 0x174425f85c90b96 0x3e423084630e52) (w 0xb2c1618039054a 0x11439383590e42 0x3e4196827481f3 0x130421880710156)) (q (w 0x1fe432787c51046 0x18f432b89570c9a 0x11439384cb0caa 0x1c9200fc01f0d36) (w 0x2ae0a48ba91252 0x156c181896300b9 0x234386853f0bba 0x3ee4118b6081f3)))) (q (q (q (w 0x2afc07d809701f1 0x143a07cc4491046 0x14bc22d879112f6 0xe407c40fb871e) (w 0x2fa01cc32d0586 0x1c944bc8039013a 0x1cc427180ab01f6 0x1bcc3958445088e)) (q (w 0x208c32c85a900e2 0x195c41589570c9e 0x11439387210996 0x1c84374801f0e66) (w 0x216a00fc0450e4e 0x1f14075403995ba 0x4342b240ab8c02 0x24a205fc7c50226))) (q (q (w 0x52401c87330156 0x1ca4038832d01da 0x1cbc022800f0e4e 0x1cbc0cd8721003e) (w 0x7c14840ab803e 0x3cc04b874881d7 0x1c9402287270e42 0x7c39780ab01d6)) (q (w 0x124c597850c803f 0xad452e40ab89ae 0x17245718001003a 0xcfc16785990afe) (w 0x2972000c4991802 0x176a075c2cb0602 0x3c394833d00e2 0x1c8c39080210e5e))))))) (q (q (q (q (q (q (w 0x7e0228727003e 0x1ca4066827109f5 0x111c05e872f001e 0x1c9c1ac802b02c6) (w 0x2f600f8721008a 0x11f437d8b5500f1 0x33625c800f0a5a 0x7c390837301f9)) (q (w 0x66a076c0bd0e46 0x1c9c03880ed11ee 0x2f43918721008a 0x3ce049839681db) (w 0x3da07cc0ed04dd 0x208c038809b01e6 0x193c3e286590ae2 0x1ae4076872f0996))) (q (q (w 0x1c840228727003e 0x2f439180f90e4a 0x361c3800c803f 0xe1c20182ff0025) (w 0x3c64440458716 0x7cc35040718cfa 0x204c3c7409b986a 0x12ac05f8568817b)) (q (w 0xa54049820d0182 0x1df42228238817f 0x1b041c78b790a1e 0x443ae8775017e) (w 0x159c3db81ba817f 0x10409e88410b76 0xab42a787650eda 0x3b605f802b0c8e)))) (q (q (q (w 0x844076888f017d 0x2fe039800f0982 0x2fc076c3750d31 0x49442440bf8f6a) (w 0x72c08b811d01ea 0x62207bc02b0252 0x87c64282510486 0x3dc01a874b0c4e)) (q (w 0x1db4383807281ef 0x1d743b280f681f3 0x19342da87cd040e 0x13243dc86590c9e) (w 0x1b5434c812900da 0x1b605f814f0f6a 0x2fc03680bb06f1 0x16ac323807280db))) (q (q (w 0x1ce29986d50a5e 0x19642e281090d31 0x2fe3ba86d50986 0x1d7405f8129040d) (w 0x1b54261864f00e6 0x1b603685330f6a 0xab4027c04f04f9 0x1cd401580738412)) (q (w 0x2bba05fc06d047e 0xe5c5278567093a 0x24c4838093052a 0x1a8c0a7875d0416) (w 0x52405f87710d82 0x1d2c0ab40bf80da 0x2fe03680bf047e 0xac036823f00e5))))) (q (q (q (q (w 0x1b60368735017e 0x17e3f885b500bd 0x55c3ae87d90d45 0x133c1ca807880e7) (w 0x17c048876d0376 0x1cc07682ad0056 0x1b5400782110016 0x17e0368b6f00da)) (q (w 0x4b400785ed0421 0x17c00f86d50d32 0x44443d876c80e7 0x10042ba826d085a) (w 0xac3ab82090daa 0x17c00f807304be 0x17c517801e80e7 0x7443b6407380e6))) (q (q (w 0x3b6313871c817f 0x20ec07881a70c59 0x3de01580f909c6 0x109407b852f017d) (w 0x3b401584cb0c9a 0x196432685b50f9a 0x1cc517801f0996 0x118c1ad815e817f)) (q (w 0x1424526850a81db 0x222c3fc80dc81ef 0x73c32540dd88c6 0x1aac0878489090e) (w 0x1db4015877c81f3 0x10644c8841c81f7 0x1ecc469876c81fb 0x208c3ed87be8207)))) (q (q (q (w 0x52457087b8821f 0x1d7426082610d32 0xb4416d83928223 0x2960528afa829f) (w 0x3c3b987f7003d 0x7a440f803c82a7 0xeec491876e807b 0x16cc4158395007a)) (q (w 0x994360403d8fe2 0x1e4494876f071e 0x16cc431882b007a 0xf638087f10b5a) (w 0x444dd805f06ed 0x98425a852d007a 0xdda01ec1530982 0x130413089bb00da))) (q (q (w 0x5aa02fc1530022 0x17c088819d024e 0x145202fc1530022 0x2ad4176406d909a) (w 0x19e431882790a32 0x1f4c2da863d0b76 0x79c3b8821b0b62 0x47408b81af024e)) (q (w 0x1c043ba823701de 0x44007877308c6 0xf4299876f0efa 0x130413086a302a6) (w 0x1a8c107811100be 0x7a01ec4c104c2 0x49c00f405f82ee 0x28c07a811481df)))))) (q (q (q (q (q (w 0x28e051826881eb 0x44614a832f10ed 0x17fc478888b166d 0x239c1e687dd0926) (w 0x1e4c19683c8824f 0x20640dc811d021a 0x34e1ca80d3003e 0x1e742e787c50ac9)) (q (w 0xdb415282b9058a 0x1e4c08684b1052a 0x4a40dc811d022e 0x194c00f40b18162) (w 0x1da4069832d0162 0x98425e83710f0e 0x96c12484d28163 0x54e255811681a7))) (q (q (w 0x7a030c061003d 0x3c3b9415782e6 0x1dac3b2814c82d7 0xef41df801282e7) (w 0x1f6298807c82ef 0x1ee200bc4bb002d 0x3c5d3418386de 0x67609f82b28337)) (q (w 0x920a5c14b02c5 0x12ec07e402588d6 0x69e25d841481fb 0x7a0cac1950ecd) (w 0x10a400f41ad8452 0x716212801e8373 0x7a033c067003d 0x49400f406580ca)))) (q (q (q (w 0x50e0a1801e824b 0x7a0a2c145003d 0x5a400f41238246 0x4a6094801e82d3) (w 0x7a008c011003d 0x5b400f416f82de 0x5d60ba801e82db 0xfea00fc171003d)) (q (w 0x2fc39b417181de 0x3c3cc41cb86b2 0x119414241d18f46 0x1de40df876883c7) (w 0x2a4092811c837f 0x17c0db815683cb 0xb1c1468214836f 0x4cc0ab80470196))) (q (q (w 0x6e43f880ef0bf2 0x17dc3bf85b509fe 0x6b43fd8b190bf6 0xcf40078781055a) (w 0x2c643af40478ebe 0x1e02065c00f0f02 0x1f520d6c00f126a 0x16e20f4c29700aa)) (q (w 0x208c3ed803712aa 0x18ac311857d1316 0x126c0f685b70a8e 0x58c19e8289092e) (w 0xab409c81d903d2 0x67424d89ea806f 0x1d7c19e81ad006e 0x32c0078781008e))))) (q (q (q (q (w 0x1e042c0815e806f 0xdc3828786808f 0xd84183835e8197 0x5a407a815c82bf) (w 0x12ca0b4c06100ca 0x7c405c419d9236 0x102c07781870806 0x3da05cc00b0cc6)) (q (w 0x3de139851d0466 0x5c006c00d0c25 0x1a9c2228850802f 0x7a61dd8012835b) (w 0x48e22b812307f1 0xb3a0f6c0cb0edd 0x3bc21540d981b2 0x184356816d02ea))) (q (q (w 0x8fc0f280a302ba 0x1304140874b0392 0x19642da85c50252 0x13041bd8b6f0996) (w 0x7c652d8b3682eb 0x71c28480b90359 0x1e4422d82ff08c2 0x2e3429784e30b0a)) (q (w 0xee41e085110d62 0x222c3a5823f0c1e 0x193c41187c50c9a 0xdc426586590b52) (w 0x29b458588168173 0x19642b880b90d56 0x195431e864d1116 0x11205cc3710996)))) (q (q (q (w 0x3843098a950096 0x1e6440386a90a5e 0x193c41180b90f3e 0xee425e83710996) (w 0x4a40c240458016 0x2e410286a28173 0x6d42b8868100e6 0x132429784e30cb2)) (q (w 0x5d401080450742 0xdc40ba404596de 0x2c4458980d281c3 0x3e2069c099092e) (w 0xd42c740f998fe 0x208c04281ff03e2 0x616326888b0c9e 0x2e1c2ec8499166d))) (q (q (w 0x2c44146859b157e 0x61408c81e71862 0x954122869301f2 0x11743a5823f04a6) (w 0x1aa462286a701de 0x208c32c85b50d56 0x1934445864f0fb6 0x3e626586550c7a)) (q (w 0x29b43cc82c10809 0x53406284370872 0x165c0578266830b 0x291464282dd0b36) (w 0x19642da8253048a 0x18f40c240af8996 0x15c4326888b0caa 0x38407c84cb0cb2)))))))) (q (q (q (q (q (q (w 0x1d2a070c04516de 0x1dc405c86a3015e 0x38434e8775188a 0x1165b78021008a) (w 0x122404381cf0c69 0x6ec2228a450816 0x116c420850908c2 0x1d943b5852f09c6)) (q (w 0x15c4445863d030a 0x193432a85c50b6a 0xdc435084cb0cb2 0x1d8c0ba874b047e) (w 0x2fc3ae4087808a 0x2fe59b813a815f 0x1d8c04386ef0eb9 0x1e640844045808a))) (q (q (w 0x386099816e810f 0x19642e287650211 0x5d61de801281f3 0x1e1412a80d300fd) (w 0xc1442c849080ff 0x12bc03d40d398fe 0x1ee1ff83f9051a 0x19642e287a70211)) (q (w 0x111403d41858996 0x6b627181b480f7 0x21e32c85c5010d 0x6d641187db12d5) (w 0x1a920ddc0210edd 0x141408e41ed83da 0x3bc1fc803103e3 0x2edc08e41f387c2)))) (q (q (q (w 0xfe41fd803105ea 0x7e61f081c501de 0xc447f817503e9 0x71407781f310f2) (w 0x4bc089417587c2 0x130c0f0864e83e7 0x46c4e5805c83eb 0xaac184844b0662)) (q (w 0xc9400e82c51882 0x200ec29501d6 0x7d400e89671682 0x10045e8877f052a) (w 0x255c41180bb06b2 0x2f432a863d0cae 0x5d4261864f0f8a 0x1145b781290356))) (q (q (w 0x6141014001802a 0x1114146810e802b 0xef41398526803b 0x117c009817d0302) (w 0xfe40b8887905ea 0x1141f081c501de 0x4278853916de 0xa5441240eb8982)) (q (w 0x4075877f088e 0x193c3e286590b6a 0x6ea000cbd1098e 0x32000c00117a2) (w 0x5a006c3b90a5e 0x5e1dc84bb0a5e 0x1145b78001002a 0x4cc5b540158016))))) (q (q (q (q (w 0xa408c801f03ce 0x117c0d081a90546 0xfe41fd803105ea 0x1141f081c501de) (w 0x43e3fe86a681d7 0x193c3e280bd0215 0x130c327810f0986 0x5c00a80eb06e2)) (q (w 0x45b780450016 0x3c42e9889e802b 0x60008021008a 0x2dbc05c814d0d45) (w 0x8400083a10eea 0x1dc422386e8802f 0x5400083a1002e 0x2f443af40018042))) (q (q (w 0x3e435040158002 0x400a84c506e2 0x5c0578014802f 0x2a443b040158002) (w 0x2ecc06482bd01de 0x7ac01d8189035e 0x20f402086bf0936 0x2c42e821b043e)) (q (w 0x11420081290eca 0x1dac00b875d16de 0x193432c85b50b8a 0x5426386550c7a) (w 0x5cc35040178002 0x28bc0008015002e 0x563c1860e8003 0x31fa00bc4550fe5)))) (q (q (q (w 0x1f6c4118abf0942 0x116082812a8077 0x22f2057c1970061 0x14bc0d640bd825e) (w 0x3e61238a7881d7 0x170c2b5882b0735 0x35c30541058b7e 0xc8c2368bc081af)) (q (w 0xe9c016410f8746 0x182a095c6eb005b 0x67c408414d92c2 0x5ce005876d00f2) (w 0x13520bac1c507f1 0x235c37241858372 0x67e40387808313 0x1b20d4c4950fc1))) (q (q (w 0x29bc55a406d88c6 0x6b614b84788357 0x24a20b3c32d02cd 0x6b20a6c787029a) (w 0x63a0ddc2970e7a 0x2c0b0418f8016 0x61e005818682c3 0x3220fac00b117d)) (q (w 0x2c03c40c98016 0x33600580cc80f3 0x1aba005c00b0019 0x6a41a9400d8fb2) (w 0x15a42b388230ff2 0x3600687688353 0x17820fec3230d6d 0x215a102c513102a)))))) (q (q (q (q (w 0x1254300846f0f4a 0x9c1258241021e 0x305c0908a41078e 0x2c141e34027874e) (w 0x341b8814c8417 0xe8c1cc833a801b 0x29414a828f0c0a 0x118c59b8bbe814b)) (q (w 0x126419f80c10d52 0x208c445863d06a6 0x18042ff86050ae2 0x21dc1e6828f0c16) (w 0x27c36e414d865a 0x3c3b1820f865a 0x2cfc0a64211801a 0x1a520a6c32d012e))) (q (q (w 0x53435586a9004e 0x3410884f1001e 0x1a943ec875e804f 0x341b780270423) (w 0x1db406b8928804f 0xdbc01386b30f16 0x9644734027801a 0x93c26c88e681af)) (q (w 0x532109c76b065a 0x27b4358414d91a6 0x84c007814d0d52 0x1e220a6c027001a) (w 0x534352875f11a6 0x536013800d06de 0x9c0a681030d65 0xf340528876804f)))) (w 0xa5865a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089081),(1,15385413288531457646644),(2,11437359643463193247748),(5,9408979023552627531982),(6,136353871233077),(7,2040039),(8,136901613223976),(9,14631420108),(10,123153423269913),(11,9408979014206778736845),(12,14056914439506230026321),(14,1878131349962858581),(15,8560081975006121230376),(16,8120885333),(17,13134568224772870938629),(18,4686036005705858367546),(19,1144032513053622325),(21,16979255381),(22,69825498578975),(23,4612235513112969232461),(24,1044961022799282325),(25,881516070577031669127918034948),(27,1121519462786007127),(28,5172640921853623062224923334934596),(29,126038966321514534566322261),(30,139104932773974),(31,126455515504777),(32,27716673606),(33,25301082222),(34,8449410521610939695156),(35,1035951068121137239),(38,3375145),(39,5839044668),(40,10920927381589449711621),(41,69827377799253),(43,1000371015595913800335485181981),(44,262474118076943804446558969862),(47,8560118009300698333224),(48,84121834545192),(49,139103053660317),(50,84121834528808),(51,84122371432488),(52,93695662135244239982149676),(53,3910939451399428431876),(54,572024230133948496),(55,56631359037508),(56,981897982155620454),(57,139103523578070),(58,7261365112529082334672294693421100),(59,517285692445210998266691271582229301764102),(60,1148557009912316124),(61,841869352861051788079726764084),(62,140204444491995),(63,940928126220140154947703054365),(64,572012684523585577),(65,56631425908783),(67,1697983511476879385),(71,1026889441228890137),(72,463918593931976729),(77,85772107948053),(79,572013784035098655),(80,262474421304563420480747544597),(81,846777895284269108),(82,4686031501555669835796),(83,86321931657268),(84,84122639835188),(85,107603732989098573951705156),(86,84628570716002654687010834),(87,70126146993212147130081332),(88,5172628524015820398903995317010484),(90,13578406980197492211757),(91,454911396824817689),(92,8449572640197643239464),(94,9076816018191838306356),(95,886402851082049366701893959726),(97,207266465456159),(100,6789185535630768283700),(101,123155570753623),(102,77078356174453374338130076),(103,9113736533432499208244),(104,14095024016102882517052),(105,517290349103961353490780489808322322874412),(106,1396174161554251780),(107,4612235510913610194973),(108,3911115110478942519345),(109,123153825923159),(110,227057674805286),(112,8560118009300697546791),(113,68726255444053),(114,572025878931275826),(115,222122824515637),(116,250093207523079288174003027984),(117,1148557008301170740),(118,8523669591),(119,125905154768936),(120,1148557008704381135),(121,59157542524970948425174545473355358233),(122,828752501658509364),(123,9445872513899271020718),(124,208915598368821),(125,139654957023358),(126,77077581330138584218648710),(127,1878069770868924476),(128,23623114769),(130,11843287130214051864601),(131,1896073720326619161),(132,175929981485081),(133,207266062876697),(135,69825901371471),(136,454916894382784529),(137,846777896962129972),(138,828760198978109492),(139,846777896961998900),(140,846774597487591476),(141,10773132750418941878276),(142,846777896022474804),(143,10773348927599370608644),(144,69827176439839),(145,9335097462319832473640),(146,90718635196456),(147,4612149942520690212910),(148,101715093651496),(149,1116962534630105168),(150,1026938368556343321),(151,12550823988),(152,228705666981956),(157,4612176960270029504558),(160,68725986992153),(161,96218475716648),(162,127005338427432),(163,842263300809064500),(164,139100905775156),(165,69824827531343),(167,123160135065756),(168,53332421566534),(169,1130506872912248884),(171,8560118003803140194344),(174,9798992004),(175,188022327492687),(176,103915527053364),(177,8322211925),(178,9445872477611964604468),(179,6509764628),(180,8597011484801921089576),(181,136903559790678),(182,6789194543930004275240),(183,8560118009300832780328),(184,8560320698773867495464),(185,9335174018558983938132),(186,8707903660214080274472),(187,140202699579596),(188,15053115179580162408479),(189,68726389776469),(191,68726255476821),(193,1139547610023165980),(194,9445854497301805334568),(195,139100905914420),(196,8486074287140672806941),(197,8389402677),(198,6510272596),(199,12483674284),(202,32947139699609123953262641),(203,1022420481855488052),(204,1022418281489924148),(205,9445881521099935301838),(206,14648255082228632199177),(207,1139537160098857056),(209,122608230867024),(210,126037453499314668732710964),(211,5172633488774476053746941877870742),(212,1265581321192382484),(213,154489907429435),(214,1477227412390617093),(216,1139542110049198132),(217,1612464595372122159),(218,1878069769794977812),(219,70126183868674899044253736),(220,136904835899432),(221,382849950469488645),(223,139654621479032),(224,85768417239068),(226,128108608659496),(229,139096341872727),(232,8053940326),(233,1657393387718156329),(235,15385629518489786687541),(238,136903559659561),(239,188025011920983),(240,229254953082916),(241,202317388111951),(242,6936804518167793008680),(244,1148541615004664012),(246,123159664394264),(247,6788964835605768478772),(248,77682819030195499271618612),(249,846779546632224820),(250,77077544414117043620905126),(251,1139511871331786804),(252,9298199470569966436392),(253,76473007717344430653481012),(254,1477237309136560196),(255,86321663098932),(256,9335083949869669654580),(257,138546787024920),(258,572024229798355023),(259,15385431335365560148020),(260,8053899348),(261,69827377766494),(262,5192923331759506196561926157475865),(263,69825901371476),(264,123155503644725),(267,1842040974185308206),(272,69824827482120),(273,8523817063),(274,117656267989076),(275,136353804419100),(277,15975438872463469281308),(278,69827377963111),(279,434205),(282,8523726908),(284,4685959441763011436629),(285,67627347927078),(286,69826371182630),(299,69827176489001),(302,307041168527758110209454997532),(304,117658012811350),(305,84628718488138369597014041),(310,69825901404201),(315,572025879535591472),(316,202331615248429),(334,210015244730415),(336,227057674862651),(337,13691822212),(349,26391030841369),(356,8523620439),(359,1837526928123871308),(361,56631359103007),(364,56628204478471),(368,4021845121114304888878),(371,37480722248671019294900268),(372,881443836964103230413219414052),(373,69825498636341),(376,563003285104361501),(389,227057674674255),(393,572024230268166182),(395,2751774745),(403,193520556818511),(409,6896281735733863701920085396799532),(411,1008928926910218396),(417,463924093302210607),(433,227057674805318),(446,1024059),(464,16913186940),(472,314473948358500805854194155564),(488,138555177050236),(497,15436906723),(500,463924094242054226),(504,194072191590460),(517,196819964190727),(518,1121519466946756632),(545,1026875697132134485),(557,1148557009174143191),(558,1711554783766814797),(559,138554371571884),(581,69827377963116),(591,1945622115810689074),(592,1031448570488528965),(601,218254735982601),(614,20805214246),(629,1144051209650290712),(631,126456656355462),(654,1564845),(669,12545105580344356315145),(670,1333091880732508185),(671,216055242866692),(674,1751958533056086060),(675,222652312633348),(678,3481897),(679,56630687875110),(680,2810167),(681,7382769712),(686,3350793),(689,8523817070),(693,3449113),(695,3514649),(696,3547417),(709,3449129),(710,186922681647181),(712,69825901371479),(714,1751958535203831884),(715,1783483730447679532),(718,1842030525603495980),(723,136895707906072),(727,69827109330975),(730,3547447),(738,3547457),(742,43985028718600),(744,99143944944950097314693188),(746,2941257),(748,1824016129241759820),(751,224307217989731),(756,1265571975343562822),(758,6912925737),(772,21475827757),(775,8121040921),(780,193520556695583),(786,3449191),(798,3481969),(799,68726255427666),(802,9298203974172413624452),(803,8523538463),(804,1878069770868924436),(808,9076843046387409870887),(809,6510215209),(822,6510272543),(833,69827176546352),(862,96717976684280812918972462),(868,24696938593),(874,139104865665144),(888,1148557009912176828),(892,32038784929746193150550022),(895,1024045),(899,227057674674207),(900,47834460299289),(901,1400667318572490772),(903,123159664599136),(909,114852638899383930502725678),(910,139103657705574),(918,138551150108828),(923,139103255052384),(927,138555176222816),(928,563005484463005721),(929,202316515500080),(933,991292),(936,9445881522749001416890),(937,208915598630972),(938,1144039658134085701),(940,991249),(941,1445702215133593620),(962,208915598884893),(968,1148557008301646014),(980,196819494387759),(987,96724396223258462540472326),(990,188022797295701),(993,210015244501075),(994,3416421),(996,227069955727447),(998,3383639),(1000,224868919058457),(1001,3383607),(1005,3416445),(1006,563009333559427132),(1008,210015244730471),(1013,27717001310),(1015,69827176546364),(1018,335897),(1019,843817),(1020,3383679),(1022,229256563826773),(1030,1157565308677742689),(1031,3136315830035829563397),(1038,32038674240281149647765508),(1040,1878056575655247892),(1041,3416405),(1045,3514721),(1049,9298194910891219886167),(1050,1139532215585316948),(1054,21475860525),(1055,3137857),(1059,252565763055637102942576877574),(1067,32039854985043497118449708),(1069,27918082128),(1072,69827377741911),(1078,210015244525647),(1083,436895898468384788),(1084,9408884439714182652111),(1085,1148557009912398008),(1090,18790686725),(1091,991280),(1093,3383655),(1095,6912925703),(1099,1720444885033345118),(1102,314474552821487180410968842286),(1107,21475328041),(1114,8389492796),(1123,3137879),(1124,572025878931275824),(1125,3449161),(1127,9445881522749001547998),(1130,32039670540121858879045636),(1139,563017030140821564),(1144,563017580701925422),(1147,53332018757652),(1152,9408979025202096079020),(1160,671089676497059908),(1161,1878060425020088388),(1163,210015244755054),(1164,46734747312148),(1166,208915733127276),(1168,572025879065829446),(1169,23623114846),(1172,2883681),(1174,6510329916),(1176,68725986926652),(1180,1783483730447704108),(1183,1837526928123895886),(1185,2621481),(1194,208915598884909),(1217,15385147574503101579341),(1218,2621617),(1225,3579051200253008257049),(1227,53331683213320),(1230,20804755494),(1235,47834460635186),(1238,59380138115120),(1240,55531847458886),(1258,2629729),(1260,794684),(1263,794665),(1267,69827377963068),(1271,69827377963102),(1273,126452360929364),(1274,126458199326803),(1286,1819512526996881452),(1289,572025879065493552),(1290,46733807788052),(1292,208915733127269),(1293,1135033560404377661),(1295,1135032458745126981),(1302,572025879065337881),(1303,991273),(1304,210015244525659),(1305,1139540462862303411),(1311,153937332346899),(1312,8523620443),(1313,2539579),(1314,2539539),(1316,193522570109019),(1321,5704458260),(1332,111230621286068629181153360),(1333,23623114829),(1336,238050575900698),(1343,25636626539),(1349,1878069770868924493),(1350,25502392379),(1353,1612345298024915023),(1365,21475860539),(1370,210015244632123),(1374,3547196),(1375,186923084324932),(1383,14942434715138039472204),(1391,1657393389127729200),(1392,5704491033),(1393,881501563282706316697627066372),(1395,14462706768234515324934),(1400,491570),(1412,18790686727),(1416,170431214927919),(1418,6287809451552326234636451158573060),(1420,56631627538517),(1427,188023401275474),(1428,572025879401390160),(1432,4686035998008270037021),(1435,196819494387791),(1436,210015244574814),(1438,60479649742896),(1439,454916894383276052),(1440,195719848419405),(1449,1603350193733673028),(1452,9445872513899338244253),(1458,69827377963118),(1463,991285),(1467,153935184896025),(1487,1024053),(1492,9335178530961348853917),(1494,1126035161941164083),(1496,76775866388575340004229286),(1499,138554371571901),(1500,202317522141225),(1501,208915598770229),(1508,69825901346857),(1511,68726255525973),(1512,991329),(1528,2547809),(1533,76776087826073664924418232),(1536,1603336999258464292),(1538,1657394487230062640),(1539,1148554809748234424),(1542,136894969708568),(1551,161079661477892),(1554,202317522280496),(1562,85765463941141),(1566,1842018978516606982),(1569,1540300897388216351),(1574,170431214952489),(1575,210015244755047),(1583,12101519022649772417049),(1594,10773132750418941878293),(1611,9150287705672744869909),(1614,9371648634557662142485),(1617,8264843990133075779605),(1626,55531847458898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9f4230823f14d1 0x171431e83bf119e 0x5cc3058605106a 0x144425c852d1252) (w 0x6541414103865a 0x239c3a98493166e 0x3e41278bbb1262 0x17fc2e287db1116)) (q (w 0x1d8c494860b0c02 0xcb404b8765001e 0x30d404b81030ed6 0x3e6013800d02ce) (w 0xcfc59b8b110d79 0x222c1a9849d0932 0x17fc2e285b51046 0xf34147860b0c02))) (q (q (w 0x3c35486ab10ee 0x151a081c32d001a 0x233c23080e70816 0x12e43538b5902ee) (w 0x138c00786a90d56 0x222c019800d0a5a 0x17fc2e288230f8a 0x1aac1e6860b0c02)) (q (w 0xcb4006800f0d52 0x18040dc81d68067 0x1ac40bd83cd0d4e 0x3400786a90066) (w 0x26c046809d065a 0xd6407c8c0d0206 0x842013c027001a 0x9e006802706de)))) (q (q (q (w 0x31c2b387d31899 0x1d7c3c0809700b6 0xdbc01389df0d4a 0x1eaa013c00d001e) (w 0xce21a843b00da 0x1e4422d81c701ed 0x64594408d89c6 0x662238a1908c6)) (q (w 0x3204bc1890d8d 0x202006c02706e6 0x17a013c6e5074e 0x225a01fc16f007e) (w 0xcf41d98c43118e 0x73409a82ba8103 0x2761f081748137 0xcb41e183f107d1))) (q (q (w 0x39e33686ea818f 0x58a07bc24d1259 0x343bc8769173e 0x9ec41f891681f3) (w 0x1b1c2c886d08207 0x1df459886c0829b 0x1acc04887a082e7 0x1e2a0bac14d05d6)) (q (w 0x3401e8175008e 0x1e82023c0f9001e 0x53412c8b31018e 0x3e4007800d02e6) (w 0x1b0419680d6818f 0x1dec0b9839f09b2 0x31c41941738efa 0x5cc07c800f073e))))) (q (q (q (q (w 0x5d40b94189801a 0x5ce07c800f001a 0x25e0078591012d 0x23c422681950685) (w 0x35c3ee839d09ba 0xcb412680c702a2 0x1e843d587b3055a 0x3e4007814d0312)) (q (w 0x118c2f48b76818f 0x11c0b940d7855a 0x3c06b8780808f 0x7b43c5876f0d86) (w 0x11e07c800d008e 0x34130809701f1 0x32c063800d01f6 0x11e006804704c2))) (q (q (w 0x14b403c814f0335 0xe5407b409789c6 0x70407c8047012e 0x11e07c800d007a) (w 0x1b0c00780910f01 0xf402381ed0123 0xe82023c0f9001a 0x11e023800d0316)) (q (w 0x340f680910edd 0x1a8a023c04701f2 0x60c39f409184c2 0x8bc02380f90782) (w 0xf43bd4047973e 0x25c0b1818c812f 0x58c3af800d01f2 0x31e00680f9012e)))) (q (q (q (w 0x1f403c801703d1 0xe3c076807301f6 0x11c00783c1033e 0x3e404b80c707a2) (w 0x1a82006cb9f001a 0x2dbc006401786ea 0x11e2d78694801b 0x10ec21b85150f55)) (q (w 0x1f600087a080f3 0x1eaa063c0010f15 0xc9c2ec40cb8002 0x35e5358a49159e) (w 0x3ea07bc0010f2d 0x436840f98002 0x536000876c81f7 0x2f60c7800d0179))) (q (q (w 0x19343fc8a7f0c1d 0x32c08441518996 0x4ae196812a8197 0x6120b9cbf10435) (w 0x1a8a0bac00d0022 0x1c6a05cc00d0172 0x27bc1d487db1486 0xc2c32786590b6a)) (q (w 0x2d9423584c50c9a 0x86c09a8a0c8307 0x29fc0844185843e 0x1fe432c85c50196) (w 0x1e1a065c4c30c9a 0x15440ce412b8256 0x22140608597000a 0x13c2b38253018a)))))) (q (q (q (q (q (w 0x16156837d0082 0x35414985d90309 0x95c354418583be 0x48609086e48313) (w 0x1cb417881c9007d 0x63609c83168317 0x6da0cec5ed0d51 0x1aca0cfc15d00ca)) (q (w 0x11e3578001008e 0x63a0dbc00d0252 0x5940a1818703e6 0x34030805f02ae) (w 0x55c0a2818682cb 0x5740cf806503ca 0x19600680f502ca 0x5b40b2c13301b9))) (q (q (w 0x2cf41e681c90bfe 0x1e743d88463065a 0x1940e2816917a2 0x14dc0db80ef0406) (w 0x1b420e0c00d0782 0x2a4a03fc07d00fe 0x13ec491813b0926 0x1f401d8a8d09f2)) (q (w 0x6bc11f80d10eda 0x29c0648199023a 0x193c3ed86590b8a 0x20ac32687f91116) (w 0x1f600684c30cae 0x13644f387e11435 0x130c32687f909e2 0x34403f876c81a3)))) (q (q (q (w 0x1f6c31e86c900fa 0x196432786550b6a 0x654612407d8986 0xe643ed863d151a) (w 0x1f8410586710cea 0x2ca4226820508c6 0x1ec43ce84d9065a 0x13c40fc807d0f46)) (q (w 0x340db80ef0382 0x6bc11f812680fb 0xcb405380c9023a 0x2fa03fc00d0f3a) (w 0x136c26e888b0f52 0xf3447385ff0926 0x1fc36682550fba 0x3bc10181f90f3a))) (q (q (w 0x1fe0068001065a 0x50c4d6818700f5 0x18402f81570392 0x208c07780f5033e) (w 0x18600683cd0c02 0xefc1de819903f5 0x13bc0ae852b0152 0x11840e4816d0286)) (q (w 0x3bc07a84870922 0x1ee00684e3097a 0xf6c1df83bd03f5 0x13bc203815d0a56) (w 0x5b409981430386 0x12f407781c90906 0x1ec13f800d09c6 0x171407a823f030e))))) (q (q (q (q (w 0x18f42ff888b0c16 0x5a43ce83cd0c0a 0x343b480ef00c2 0x63c222807a8153) (w 0xd5c146820107fa 0x65c08e812f010a 0x1840b480a90226 0x181431e86011046)) (q (w 0xcb43b480ef079a 0x7c40324061801a 0xf840e2809d0062 0x1f4000807f00c2) (w 0x3405c81b701de 0x2a340124047808e 0x8ea030c91d16ca 0x1ee23182570272))) (q (q (w 0x39a023c9df008d 0x1b72023c04717a2 0x1eac084407d8b5e 0x2a6524826280ff) (w 0x761fd801d07f1 0x11c1e080bb06f5 0x4642d684cc808f 0x2fe018800d003a)) (q (w 0x2a2057c0af0239 0x170c2b5882b14d6 0xb4c36e40a98b7e 0x3462d380468193) (w 0x2442057c00d015d 0xfe41ff8199051a 0x5d419680af0a0a 0x80c07780110372)))) (q (q (q (w 0x13040b180910972 0x4e406e40f5801a 0x11c4ef80f4824f 0x2140cc40f581a2) (w 0xf34300801d036a 0x6e4057823f065a 0x3402380ef0022 0x34606880f513be)) (q (w 0x3bc00881b9015d 0x58c04b40f5801a 0x16ec0b2816e8277 0x27cc2a9827d0392) (w 0x16fc22781068287 0x6bc0abc27d116a 0x1d9407a823f02c2 0x443b6887b0ed6))) (q (q (w 0x1afa0b0c00d0372 0x21ec3b581610316 0x3c19681430eda 0x6e400880ef01a2) (w 0x3402380f5047e 0x29fc43680a88287 0x8fc13e85bb0ff2 0x586082827c8153)) (q (w 0x14d4406823f0dda 0x13541e080f50292 0x6e400880ef019e 0x11c0688141001a) (w 0x32740b341658286 0x275414141678176 0x21ec396803f0392 0x50c054816502ce))))))) (q (q (q (q (q (q (w 0x440dc80f5047e 0x344023800f01de 0xfe068818d001a 0x3d443d80a90f41) (w 0x5043cf80110372 0x194c006800f0ec6 0x344023803f065a 0x11e0068112807f)) (q (w 0x45a054c00d0229 0x3408c40d1801a 0x456006811c8227 0x4ba08bc00d0235) (w 0x3408f4119801a 0x47600681488237 0x69208fc00d030d 0x3412e412f801a))) (q (q (w 0x52600681b08287 0x33a0b2c00d03dd 0x340fb40cf801a 0x5be0068ae282cf) (w 0x81a0c3c00d0405 0x34053418b801a 0x63600681fe814f 0x51a001c00d0005)) (q (w 0x340b84147801a 0x46006801082e3 0x4a2077c00d01dd 0x340514129801a) (w 0x54e00681528147 0x2c2092c00d0249 0x3407940b1801a 0x5a6006816881e7)))) (q (q (q (w 0x31d20cac00d03c9 0x340fc4197801a 0x11600680448333 0x5b2006c00d01d5) (w 0x2ba075c133130a 0x2740e280650a0a 0x66204ec0ef0252 0x10dc08440af8252)) (q (w 0x131c32c8b650b8a 0x87c09e810682db 0x67e28881be8333 0x24620d2c5ed0eb9) (w 0x3ac06e40a18142 0x5a432c864d0b8a 0x27403284c30f02 0x4a41b987870a6e))) (q (q (w 0x19601f851101de 0x137c13c874305cd 0x16ec31b8bb90912 0x49c2318bc904ae) (w 0x28bc3c3409d83b2 0xf9404e8781001e 0xfc352818700ca 0x1e0451780ae80cb)) (q (w 0x13c41b98787045a 0x19601f86a500ca 0x1d6a00ac03f002a 0x1fbc13e828d092a) (w 0x14142318ca307fe 0x13543c0823f023a 0x12e407a81b90022 0x1d7c00a8787001e))))) (q (q (q (q (w 0x3bc03280bb007e 0x1e02075ca2f00cb 0x3ac3c3800f00f6 0xfc3c48065007e) (w 0x6e40088bfa80cb 0x144400a87870972 0x3ae032803f09e2 0x1e1c00782570f01)) (q (w 0x13640758015024f 0x1c3c00ac03f00ca 0x33c26a4065807e 0x6e407785110a6a) (w 0x1cdc03287870022 0x49a032c015007e 0xe8426c80650042 0x1d7c00a87370ede))) (q (q (w 0x1961b88015807e 0x4f419940eb8d42 0x37424a84df0552 0x171413c87e106c6) (w 0x18f432788230cb2 0x1fe42318ab50caa 0x1fe403c84c50c9a 0x144407584c50c9a)) (q (w 0x3741b886a881bb 0x79c08940dd802a 0x4cc0a28219023e 0x10c2da84610832) (w 0x71401884c50cb2 0x3bc06e83e1097e 0xdc43574043830e 0x54021836f01bb)))) (q (q (q (w 0x19411686a88087 0x541b780dd0086 0x1abc222848a80cb 0xf840e280af07f2) (w 0x3bc02184f100ca 0x121a021c01506de 0xd4c2228c3d127e 0x132a032c11d1752)) (q (w 0x21e1118043010e 0x16ec03287b70d99 0x1f4c411863d0ade 0xb642d685b10b66) (w 0x1e8c10d83b50106 0x135c24b8b3908c6 0x1f8426f84950926 0x1e7437580658f5e))) (q (q (w 0x541b780430ed2 0x9e40cc4083810e 0x19d42e285b50c7a 0x1e8c04186790ce6) (w 0x21c3ce84630086 0x1282041c01506de 0x2cdc0f182c307b6 0x189446583250552)) (q (w 0x1dc33a863d0ce6 0x208c3ed863d04f2 0x19c433a813f0b8a 0x1e8c3f083130cf2) (w 0x20c3b484d908c6 0xdbc07780870f3a 0x44a03bc043002a 0x87a041c18f0232)))))) (q (q (q (q (q (w 0x19642da85630ca2 0xf840e284bf0986 0x2f4038408780ee 0x105c20c82b7028a) (w 0x20a038c4bf0802 0x7a041c149028a 0x1c40418bb1037a 0xdbc04387af0246)) (q (w 0xa8c0148031097e 0x144407783f905ea 0xf840e28171002a 0x2fc3b4407180ee) (w 0x5f45d8813302da 0x1c4278845f176e 0x7141fc817105ea 0x10c03b83e1097e))) (q (q (w 0x5428880ef06de 0x1e72038ca2f0087 0xf9404e407786de 0x1c400a80770086) (w 0x20e39f87ae80ef 0x1f4c09a899d0539 0x1c406e40878ff2 0x1de00a8077001e)) (q (w 0x1de03b87f50085 0x13d205ec3251809 0x1fac3ed83ad004a 0x16ec2de837d0d06) (w 0x960ec84d91286 0x1dc26c82570dca 0x9437540bf8086 0x10c03880bf001e)))) (q (q (q (w 0x183c05c402580ee 0x9411280210eea 0xe8409d86d48087 0x10c012819e80e3) (w 0x1de0e480e08087 0x1de205cc7070db9 0x1c2c52240bf82d6 0x1dc11e40e18112)) (q (w 0x130405f84631426 0x3b437240778022 0x14cc1d080770c8e 0x3d4067823f02ea) (w 0x10c00781b90022 0x10e012801501de 0x10c0128a2f0ef1 0x72c0c183a080ef))) (q (q (w 0x1a2067c025007e 0x1f6c4c189550ea6 0x16ec2de846b0fa6 0x76426c88a70206) (w 0x614407889c80d3 0x1f4c3e6808701aa 0x1a41298861009a 0x1e8c1d0833d0296)) (q (w 0x1dc06786d50ed2 0x25a026c043004a 0x130404880bf145a 0xe8404e871c80ef) (w 0x10c026800f07ca 0xdd40c44087804a 0x13426c8015001e 0x6ea00ac0870086))))) (q (q (q (q (w 0x94c40e8329012a 0x38415d889d048a 0x26c0ec886100d2 0x1e644fa805b0442) (w 0x21c00a85ed0ec6 0x10c026800f00ee 0x5343b44015804a 0x10e0638786804b)) (q (w 0x1e12026c5c500fd 0x1a62de84970fb6 0x1de3bc80010ef9 0x435983710ef9) (w 0x131c32c804d002a 0x5401f80430002 0x11345888074809b 0x2a343a984970926))) (q (q (w 0x222c3ed878509f6 0x16ec2de86ff0fa6 0x10a03ac25504fa 0x1343bc803f01ba) (w 0x94c050407f802a 0x86c09e849d02ae 0x24e2043c37d043e 0x31441e82810966)) (q (w 0x1f4c2b785bb147e 0x21e1be80870b66 0x2763d1809b8f3a 0x147405981a7003d) (w 0xa41a384e90342 0x4c22f8009000e 0xfec43c82f50c8a 0x2741f081c507f2)))) (q (q (q (w 0x1de41dc802501de 0x34041807f0176 0x13400a80430f62 0x325c5294009807e) (w 0x2405d8015004a 0x269a004c04d00fe 0x3bc05380a903ce 0x2bc3ce82ad0252)) (q (w 0x1d411340138056 0xd64057879d0026 0x843d1802b02c6 0x4e00a80250012) (w 0x1abc3d1809b02c5 0x87400e85ac803f 0x11407e81e70266 0xbd4151845f000e))) (q (q (w 0x7141fc803107f6 0x1c24113801f07c2 0x1ec4015816301de 0x8400986af06b2) (w 0x1e0048015004a 0x13aa004c36f0819 0xfc00481ed180e 0x21a004c0110372)) (q (w 0x3c009c7810f06 0x1e2c43d87890012 0x1c00881b9002a 0x17ea004c03f0ebe) (w 0x3d4593823f157a 0x1df43b687a1067a 0x44004836f180e 0x54003800f0372)))))))) (q (q (q (q (q (q (q (w 0x2600086b2800f 0x1a4578401d8d5e 0x89c0b1825504fa 0x7ac1d58856803f) (w 0x1ef40af883d026a 0x170422e821f0436 0x208c3ed87d30f9a 0xcf42c485870a9a)) (q (w 0x13cc069402982c6 0x127c41187db0c7a 0x177c2d685b10b6a 0x91410b80d500d6) (w 0x4d40ec827b107a 0x35416081d28057 0x17043e980410c7a 0x55402a802b0b76))) (q (q (w 0x7640b1833d02b6 0x15408d402b8052 0x165409a857702b2 0x1f6c01d845d10ae) (w 0x269c2d682a71046 0x91408981e70436 0xf9413d883d047e 0x1c01481d902c6)) (q (w 0x1140fa4029821a 0x86c152813303ce 0x16ec3e98041043e 0xac08681470052) (w 0x1bac1f0800707ca 0x1c05385ed0f3a 0x843d887a3003a 0x7c00a802500fe)))) (q (q (q (w 0x54012807f06b2 0x543fa8006802b 0x7e3fb8780802b 0xfc0038015001e) (w 0x672014c01506de 0xfc0f6809106ea 0x54260800f000e 0x1e00387f50052)) (q (w 0x561d080f900e1 0x35c13e8057110d 0x1d7c03e87688053 0xc608e812e8057) (w 0x61c01482950d6a 0x16d42e286e300c2 0x20ac32787db0cb2 0x1fe451880c30cae))) (q (q (w 0x1c09484c70c9a 0x131c32687f914fe 0x131c32c85c51286 0x131c06186950056) (w 0x1d2c11f818a8053 0x1a94094877f0c9e 0xa451784c7000e 0x15f40b740298056)) (q (w 0xa60a880288057 0x244c2a383e70055 0x22c02487c503c2 0x4444cb86010132) (w 0xae14a832f0202 0x452014c0290255 0xee0c6815d024a 0x244a01fcb410b19))))) (q (q (q (q (w 0x1f42022c29b0892 0x154c16780d90356 0x118c520810f0892 0x1e9c3ca879f0472) (w 0x12600381870ed6 0x3034353817b0d51 0x23a026c007001e 0x641044055800e)) (q (w 0x13402a80530982 0x1261b9800f0092 0x130405f817b0eb9 0x1240038771012e) (w 0x8e43af40498052 0x1e0c3c0873f088e 0xa400780490efe 0x27c3714049800e))) (q (q (w 0x1c196800f0f1a 0x6e00d805c809b 0x21408688210ce1 0x135c0a980470fc2) (w 0x17fa023c50d1466 0x276449481430542 0xcb42a9803303aa 0x13c4231823d027a)) (q (w 0x156024851101be 0x154196802d0dc9 0x6a016c029001e 0x265c05282b103b6) (w 0xb3c2ae89b1167a 0x8e4224810f1482 0x118c278820f052a 0x14441968033065a)))) (q (q (q (w 0x6e0148049009a 0x1d8c65a84950241 0xa4026800f0036 0xa544c986b48037) (w 0x134196809f0dba 0x1d8c0498b3e8067 0x6c19680330d8e 0xb4014804d001e)) (q (w 0x2ad41d885148037 0x18c09782ff0ce2 0x1124225813d008e 0xa5411c823d088a) (w 0x1dfc3c1811d0ebe 0x44007878108c6 0x16f43db402d800e 0x8d411f812f0352))) (q (q (w 0x118c11e813f027a 0x1b0c3af8ca3052a 0x1e041b986a5005a 0x6c008877f0f06) (w 0xa40078049007a 0x9c3c6401b800e 0x6c003800f00f6 0x9b400d40278052)) (q (w 0x3c01387810efe 0xb2400dc0070052 0x4f437c80c0804f 0x153c027888f0ace) (w 0x6a014c2ad0082 0xdc400dc02701b6 0x14fc09c8ae6804f 0x2e2016c05102b2)))))) (q (q (q (q (q (w 0x1c03940218042 0x8aa01ec3d10067 0xa7432c85c50c12 0x1f143fc82950156) (w 0xe3c327864d0d42 0x1abc34984c5023a 0x61c00d86a70d56 0xdc40194041800e)) (q (w 0x61c02080338036 0x2d040bc87c28083 0x1674350829506a2 0x73c41187c50ff2) (w 0x193c32682510486 0x1abc262874b110e 0x1c01986a70d56 0x1a52019c1870082))) (q (q (w 0xcc00d86df06e2 0x106223848a8067 0xcc01387710122 0x1043574027800e) (w 0x1c01980270d4e 0x13041b78090804f 0x42a013c01b004e 0x131432687f900f2)) (q (w 0x10628880270067 0x1da403281070ce5 0x6c3d1828103aa 0x1bac231823d027a) (w 0xb840118b14808f 0x125c26f80b505d2 0x291459b87e1156a 0x222c3fc87c50c7a)))) (q (q (q (w 0x16ec2de85c10fa6 0xf7411e813d008e 0x1c3d1879308c6 0xfcc29d81168047) (w 0x121424182cb035a 0x2ad42eb85ef0c3e 0x19cc14a81430456 0x2b840ea81cf020e)) (q (w 0x1e4c140827d0ed2 0x10401380070f46 0xa74056821e808f 0x1b3408e838f0156) (w 0x29143b4829501e6 0x1fe441187c50ad6 0x16ec2de85bf0fa6 0x1e4c0138023008e))) (q (q (w 0x10400d83c10106 0xb462f4023800e 0x14f405e8769026e 0x232c2c5863d148a) (w 0x16ec2df85c10fa6 0x8c0ec805b1286 0x1c01380410f26 0x8c0b680268047)) (q (w 0x1da40298792805b 0x8e011802d000e 0x1e32016c36f0035 0x106003878f010e) (w 0x9a016c02d0045 0x19642e287750212 0xb404b8779098a 0x1f1415e8b52804f))))) (q (q (q (q (w 0x2484627806d0ce2 0x111c011800f0ee6 0xb43b8802709b2 0x15dc08b4023800e) (w 0x8432640278a8a 0x1aba010c023098a 0x8a016c0110252 0x11e01086eb0c8e)) (q (w 0x8c1ac803d0035 0x1e3404086e28037 0x1c011800f0ec2 0x3642358276807b) (w 0x640e88245113a 0x21841d483af0042 0x7ac06c40498046 0xea402488c901ca))) (q (q (w 0x27d4430802f075e 0xf400c81d10ec6 0x3c010802306b2 0x66023801b09b2) (w 0x1e4c00c800701ed 0x24016401b800e 0x22010c0190252 0x261402f40098032)) (q (w 0x19c2158c01021a 0x4a41ee87590d22 0x19642e28001003a 0x94262864f0f8a) (w 0x1c00c84010036 0x59c058803a8047 0x643d88129023a 0x180402288d4805b)))) (q (q (q (w 0x1bc1e680990562 0xa5465a88f71362 0x29c016402f865a 0x10c297808c805b) (w 0x6c01686cd005e 0x6400387b10f46 0x7400a81630046 0x7600c8187004a)) (q (w 0x2afc16740238196 0x208c3e287d1007e 0x24a430586010ae2 0x17540fe403b852a) (w 0xee1ee803b166e 0x47c106403d852a 0x14bc00681c70d9a 0xf4021879108b6))) (q (q (w 0x7400d8779004a 0x1ebc3d884e30f46 0x1e1a00ec0190046 0x741ac807301ce) (w 0x7600380230f5e 0x6c00e817b0049 0xdc4021401b8032 0x2c640148004803b)) (q (w 0xab42a7813d111e 0x1eac3078020800b 0x643b640218032 0x86401a80588047) (w 0xd44051849d02ba 0xa04304823f0486 0x8fc0ca402984fa 0xc407d827d0052))))))) (q (q (q (q (q (q (w 0x193c2e285b51046 0x8c3aa84c90cb2 0x843cb801b0f56 0x2600380190012) (w 0x243d981650049 0x1c00c80210f2e 0x216a004c0010066 0x1e4c01687af0ffa)) (q (w 0x1abc00d8209065a 0xac0744021800e 0x82414a80210d9a 0x2400d8793065a) (w 0x1de4357801d000e 0x182a00ec0190012 0x8630c83a514e2 0x844d8884710ed))) (q (q (w 0x12c0e781430462 0x4142e682810326 0xcb414a8bcf02c2 0x743c987a30dd6) (w 0x6c004820901be 0x173c2e84021800e 0xa541668a8b0652 0xae0bf80d88053)) (q (w 0x173432480890965 0xa401583250262 0x73c10b85970b96 0x2aac13e8281107a) (w 0x307a014c295088e 0x25404481971612 0x19240f0856b04a6 0xa42de85bf01fe)))) (q (q (q (w 0x84021800d0f5e 0x1ec43c987a30412 0x1c004801d0036 0x3c4005400d8032) (w 0x325c14a88f70086 0x12ec3c987af0412 0x1de43d8801b0f3a 0x24006801d0176)) (q (w 0x822005c0070032 0x34366800b0e82 0x6c0048793003a 0x38c00a400b800e) (w 0x8243c9800b06b2 0x1c00c801b0012 0x13041b980908013 0x64359800b8012))) (q (q (w 0x1e8458c8022801b 0x343cb8009001e 0x22006c019000e 0x3243b14015981a) (w 0x6e1ba8037001e 0x1bc40a783370335 0x7629684e30a16 0x56004801b0029)) (q (w 0x58c07180070885 0xdd400a800b006e 0x56350800b8012 0xbc349811d0071) (w 0xdbc3528295065a 0x1aa4355813b030e 0x1c3538009001e 0x1aa4353801502f6))))) (q (q (q (q (w 0x24007800d0016 0x2eb40b9400b800e 0x12d41f180cd06ca 0x1c1e084e3001e) (w 0x6040bb8750801b 0x5608e89010de2 0x2ec1e08377001a 0x1dac296800b096a)) (q (w 0x3600380090046 0x343af836f00e5 0x3600380090ed6 0x5cc11f81e701a1) (w 0x1d840068447116a 0x6e00380090022 0x2b7c14c8191004d 0x170c5a983ef0366))) (q (q (w 0x15bc3e2888b0c7a 0x3042b485670ada 0xcb400d808506fa 0x3c3b183dd0eca) (w 0x343b084470016 0x1d7200dc0070012 0x6c3af836f000a 0x343b187650ec2)) (q (w 0x1c0058009001e 0x14b425c8014800b 0xea006c0070012 0x1eac3d087970eaa) (w 0x24002800b001e 0xea00ac0070032 0x1e7c3ca87a7143e 0x68c066401b800e)))) (q (q (q (w 0xcb400d800d003a 0x4ec00583c1001e 0x5040048015000a 0x285200ac0050016) (w 0x1dfc00682951946 0x4ec39f836f0f16 0x1400580bb0012 0x3600c8007002a)) (q (w 0x4a00dc00f0081 0x2400a800f06de 0x4e0058005001a 0x18543e48775010d) (w 0x18fa00ac29516a6 0x16b4009801513ea 0x34008801b0006 0x24007800b000a))) (q (q (w 0x92002c9df0007 0x1ec2004c019002e 0x2e00c8003145e 0x92006c0050ebd) (w 0x2400640118032 0x341b7812c8013 0x1c00180090022 0xd640d282088013)) (q (w 0xc00884c10012 0x400287868013 0x1fd4357400d8016 0x34001800106e2) (w 0x18fc3c9400d8016 0xcf4005800100e2 0x1c004800d00ee 0x1400f40018032)))))) (q (q (w 0x160008003001e 0x40ee800106de 0x17b43c6400b8006 0x1c0058001001e) (w 0x1fdc00140078006 0x1aa405b8006801b 0x3c006800506ea 0x24001800b0002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h16 h27 h28 h31 h32 h33 h36 h44 h46 h52 h56 h58 h59 h64 h79 h106 h108 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1314 u28 28) u58 58),Z2594,Z3759⟩,⟨Z405,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u56 Z2862 56),Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1959 37),Z3192,Z3998⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3500,Z4134⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2646,Z3784⟩,⟨Z484,Z1757,(R u121 Z2935 121),(R Z3929 u106 106)⟩,⟨Z920,Z2011,Z3246,(R Z4023 u106 106)⟩,⟨(R u85 Z1106 85),Z2389,Z3564,Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1501 32),(R u101 (R u85 Z2745 85) 101),Z3831⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u36 Z1825 36),Z3052,Z3951⟩,⟨Z959,(R u57 Z2074 57),Z3321,Z4044⟩,⟨(R u85 Z1167 85),Z2435,Z3617,(R u85 Z1167 85)⟩⟩,⟨⟨Z175,Z1533,Z2806,Z3874⟩,⟨Z677,(R u101 Z1901 101),(R u57 Z3118 57),(R Z3972 u79 79)⟩,⟨Z1018,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3412,(R Z4116 u106 106)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u121 Z2516 121),Z3670,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1325,(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨Z463,(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1970 37),(R Z3206 u122 122),Z4002⟩,⟨(R u85 Z1068 85),Z2365,Z3509,Z4139⟩⟩,⟨⟨(R u65 Z65 65),Z1440,Z2688,Z3791⟩,⟨Z499,(R u36 Z1771 36),(R u121 Z2940 121),Z3933⟩,⟨Z925,(R u56 (R u36 Z2023 36) 56),Z3262,Z4027⟩,⟨(R u85 Z1111 85),Z2394,Z3570,Z4159⟩⟩,⟨⟨(R u36 Z148 36),Z1510,(R u56 Z2765 56),Z3841⟩,⟨(R u108 Z604 108),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3955⟩,⟨Z981,(R u121 Z2106 121),Z3327,Z4049⟩,⟨Z1182,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3644,Z1182⟩⟩,⟨⟨(R Z191 u100 100),Z1545,(R u56 Z2814 56),Z3878⟩,⟨Z719,(R u37 Z1911 37),(R u121 Z3143 121),(R Z3976 u79 79)⟩,⟨Z1031,(R u108 Z2201 108),Z3433,(R Z4121 u106 106)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2551,Z3710,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1337 u122 122),Z2633,Z3773⟩,⟨Z471,(R u36 Z1724 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3917⟩,⟨Z896,Z1983,Z3211,Z4008⟩,⟨(R u21 Z1077 21),Z2375,Z3515,Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1455 21),(R (R Z2699 u100 100) u120 120),Z3817⟩,⟨Z547,(R u36 Z1775 36),(R u121 Z2944 121),Z3938⟩,⟨Z932,(R u56 (R u36 Z2030 36) 56),Z3296,Z4032⟩,⟨(R u21 Z1130 21),Z2400,Z3577,Z4166⟩⟩,⟨⟨Z155,(R u32 Z1514 32),Z2770,Z3860⟩,⟨(R u108 Z611 108),(R u101 Z1889 101),(R u108 Z3097 108),Z3960⟩,⟨Z990,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3335,Z4088⟩,⟨(R u32 Z1193 32),(R u108 Z2466 108),Z3654,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1550 u96 96),Z2832,Z3882⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),(R u101 Z1934 101),Z3158,Z3981⟩,⟨Z1038,(R u108 Z2256 108),Z3439,Z4125⟩,⟨(R u121 Z1271 121),(R (R Z2565 u52 52) u58 58),Z3716,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2642,Z3778⟩,⟨Z477,(R u36 Z1728 36),(R u57 Z2926 57),Z3921⟩,⟨Z903,(R u101 Z1996 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4014⟩,⟨(R u21 Z1083 21),Z2385,Z3522,Z4148⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1484 85),(R u37 (R u21 Z2719 21) 37),Z3827⟩,⟨(R (R Z564 u79 79) u91 91),Z1811,(R u121 Z3028 121),Z3943⟩,⟨(R u27 Z945 27),(R (R Z2058 u100 100) u120 120),(R (R Z3316 u96 96) u120 120),Z4040⟩,⟨(R u85 Z1157 85),Z2414,Z3613,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1519,Z2798,Z3864⟩,⟨Z650,(R u101 Z1894 101),(R u57 Z3106 57),(R Z3964 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2170,Z3351,Z4100⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2485,Z3661,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z379 u16 16),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2852,Z3886⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1939 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z3992⟩,⟨(R u21 Z1044 21),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3489,Z4130⟩,⟨Z1305,(R Z2589 u122 122),Z3722,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1316,Z2613,Z3760⟩,⟨(R u65 Z449 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2863 56),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1960 37),Z3198,Z3999⟩,⟨(R u85 Z1064 85),(R u101 Z2307 101),Z3501,Z4135⟩⟩,⟨⟨(R u1 Z45 1),Z1434,Z2675,Z3786⟩,⟨Z488,(R (R Z1760 u100 100) u106 106),(R u121 Z2936 121),Z3930⟩,⟨Z922,(R u36 Z2016 36),Z3258,Z4024⟩,⟨(R u85 Z1107 85),Z2390,Z3566,Z4156⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1503 32),(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3952⟩,⟨Z968,(R u57 Z2076 57),Z3322,Z4045⟩,⟨(R u85 Z1168 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3618,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,Z1536,(R u56 Z2811 56),Z3875⟩,⟨(R (R Z694 u16 16) u46 46),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),(R Z3973 u79 79)⟩,⟨Z1020,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3417,(R Z4117 u106 106)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2537,Z3680,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1328,(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨Z466,(R u101 (R u65 Z1704 65) 101),(R u56 (R Z2882 u52 52) 56),Z3910⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1971 37),(R Z3207 u122 122),Z4003⟩,⟨(R u85 Z1069 85),Z2369,Z3510,Z4140⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1441 u91 91) u96 96),(R (R Z2694 u100 100) u120 120),Z3792⟩,⟨Z502,(R u36 Z1772 36),(R u121 Z2941 121),Z3934⟩,⟨Z927,(R u56 Z2025 56),Z3263,Z4028⟩,⟨(R u85 Z1112 85),Z2395,Z3572,Z4160⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1511 32),(R u56 Z2766 56),Z3854⟩,⟨(R u108 Z606 108),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3956⟩,⟨(R Z983 u91 91),(R u121 Z2109 121),Z3328,(R Z4082 u106 106)⟩,⟨(R u32 Z1187 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3651,(R u32 Z1187 32)⟩⟩,⟨⟨Z247,Z1546,(R u56 Z2815 56),Z3879⟩,⟨Z722,(R u37 Z1915 37),(R u121 Z3144 121),(R Z3978 u79 79)⟩,⟨Z1033,(R u108 Z2204 108),Z3434,(R Z4122 u106 106)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2560,Z3712,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1338 u122 122),Z2636,Z3774⟩,⟨Z472,(R u36 Z1725 36),(R u57 Z2923 57),Z3918⟩,⟨Z898,(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64),Z4011⟩,⟨(R u21 Z1078 21),(R Z2377 u106 106),Z3517,Z4145⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),Z2700,Z3823⟩,⟨(R (R Z559 u79 79) u91 91),Z1785,(R (R u121 Z2945 121) u122 122),Z3939⟩,⟨Z936,(R u56 Z2031 56),Z3302,Z4033⟩,⟨(R u21 Z1133 21),Z2401,Z3578,Z4167⟩⟩,⟨⟨(R u36 Z156 36),(R u32 Z1515 32),Z2778,Z3861⟩,⟨Z612,(R u101 Z1890 101),(R u108 Z3098 108),(R Z3961 u79 79)⟩,⟨Z992,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3337,Z4090⟩,⟨(R u56 Z1195 56),(R u108 Z2473 108),Z3656,(R u56 Z1195 56)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2849,Z3883⟩,⟨Z814,(R u101 Z1936 101),Z3167,Z3982⟩,⟨Z1039,(R u108 Z2259 108),Z3458,Z4126⟩,⟨(R u121 Z1280 121),(R (R Z2567 u52 52) u58 58),Z3718,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2643,Z3780⟩,⟨Z478,Z1729,(R u57 Z2927 57),Z3922⟩,⟨Z904,(R u101 Z1997 101),Z3239,Z4016⟩,⟨(R u21 Z1085 21),Z2386,Z3524,Z4149⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨Z565,(R Z1813 u100 100),(R u121 Z3036 121),Z3944⟩,⟨(R u27 Z953 27),Z2064,Z3317,Z4041⟩,⟨(R u85 Z1158 85),Z2416,Z3614,(R u85 Z1158 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1520,Z2799,Z3866⟩,⟨Z651,(R u101 Z1895 101),(R u57 Z3111 57),(R Z3968 u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2181,Z3352,Z4102⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2488,Z3663,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z401,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2854 u120 120),Z3895⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1940 101),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z3995 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3491,Z4131⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2591 u122 122),Z3724,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1320,(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),(R Z3907 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),Z3199,Z4000⟩,⟨(R u85 Z1065 85),Z2325,Z3505,Z4136⟩⟩,⟨⟨(R u65 Z63 65),Z1435,Z2677,Z3787⟩,⟨Z491,Z1765,(R u121 Z2938 121),Z3931⟩,⟨Z923,(R u56 (R u36 Z2017 36) 56),Z3259,Z4025⟩,⟨(R u85 Z1108 85),Z2391,Z3568,Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1504 32),Z2753,Z3833⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R u36 Z1840 36) u44 44),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3953⟩,⟨Z969,(R u57 Z2080 57),Z3323,Z4047⟩,⟨(R u85 Z1169 85),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3619,(R u85 Z1169 85)⟩⟩,⟨⟨Z181,Z1543,(R u56 Z2812 56),Z3876⟩,⟨(R (R Z697 u16 16) u46 46),(R u37 Z1906 37),(R u121 Z3137 121),(R Z3974 u79 79)⟩,⟨Z1023,(R u108 Z2197 108),Z3420,(R Z4118 u106 106)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2541,Z3707,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1331,Z2630,Z3767⟩,⟨Z469,Z1712,(R (R u56 Z2883 56) u64 64),Z3915⟩,⟨Z883,(R u37 Z1972 37),(R Z3209 u122 122),Z4004⟩,⟨(R u85 Z1073 85),Z2370,Z3512,Z4141⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1443 u91 91) u96 96),(R (R Z2696 u100 100) u120 120),Z3813⟩,⟨(R Z507 u106 106),(R u36 Z1773 36),(R u121 Z2942 121),Z3935⟩,⟨Z929,(R u56 (R u36 Z2028 36) 56),Z3291,Z4029⟩,⟨Z1128,Z2398,Z3574,Z4161⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1512 32),(R u56 Z2767 56),Z3858⟩,⟨(R u108 Z607 108),(R u37 Z1873 37),Z3085,Z3958⟩,⟨(R Z988 u91 91),(R Z2112 u106 106),Z3331,Z4084⟩,⟨(R u56 Z1189 56),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3652,(R u56 Z1189 56)⟩⟩,⟨⟨Z287,(R Z1547 u96 96),Z2823,Z3880⟩,⟨Z723,(R u101 Z1932 101),(R u121 Z3150 121),(R Z3979 u79 79)⟩,⟨Z1036,Z2222,Z3436,(R Z4123 u106 106)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2562 u52 52) u58 58),Z3713,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1339 u122 122),Z2639,Z3775⟩,⟨Z474,(R u36 Z1726 36),(R u57 Z2924 57),(R Z3919 u79 79)⟩,⟨Z899,(R u101 Z1987 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4012⟩,⟨(R u21 Z1080 21),Z2382,Z3519,Z4146⟩⟩,⟨⟨Z88,(R u85 Z1481 85),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1791 u33 33),(R u121 Z3026 121),(R Z3940 u79 79)⟩,⟨(R u27 Z941 27),Z2046,(R (R Z3314 u96 96) u120 120),Z4037⟩,⟨(R u21 Z1142 21),Z2402,Z3579,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1516 32),Z2796,Z3862⟩,⟨Z621,(R u101 Z1891 101),(R Z3100 u122 122),(R Z3962 u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3339,Z4093⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u108 Z2479 108),Z3658,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z300,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2850,Z3884⟩,⟨Z816,(R u101 Z1937 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3983⟩,⟨Z1040,(R u108 Z2268 108),Z3467,Z4127⟩,⟨(R Z1282 u91 91),Z2580,Z3719,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2644,Z3782⟩,⟨Z479,Z1730,(R u57 Z2928 57),Z3923⟩,⟨Z906,(R u101 Z1998 101),Z3242,Z4017⟩,⟨(R u85 Z1103 85),Z2387,Z3525,Z4151⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),Z3829⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R u36 Z1819 36),(R u121 Z3037 121),Z3948⟩,⟨(R u27 Z954 27),(R u57 Z2067 57),Z3318,Z4042⟩,⟨(R u85 Z1159 85),Z2420,Z3615,(R u85 Z1159 85)⟩⟩,⟨⟨Z162,Z1525,(R Z2802 u120 120),Z3868⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1896 101),(R u57 Z3112 57),(R (R Z3970 u79 79) u106 106)⟩,⟨Z1016,(R (R Z2191 u44 44) u59 59),Z3359,(R Z4114 u106 106)⟩,⟨Z1214,(R u57 Z2490 57),Z3665,Z1214⟩⟩,⟨⟨Z402,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2855 u120 120),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z3186,(R Z3996 u106 106)⟩,⟨(R u85 Z1060 85),Z2276,Z3495,Z4132⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2592 u122 122),Z3756,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1322,(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨Z460,(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R Z3205 u122 122),Z4001⟩,⟨(R u85 Z1066 85),Z2358,Z3508,Z4138⟩⟩,⟨⟨(R u65 Z64 65),Z1436,Z2682,Z3789⟩,⟨Z497,(R u36 Z1770 36),(R u121 Z2939 121),Z3932⟩,⟨Z924,(R u56 Z2019 56),Z3260,Z4026⟩,⟨(R u85 Z1109 85),Z2392,Z3569,Z4158⟩⟩,⟨⟨Z141,Z1507,(R u56 Z2764 56),Z3835⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3954⟩,⟨Z972,(R u121 Z2102 121),Z3325,Z4048⟩,⟨(R u85 Z1170 85),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3620,(R u85 Z1170 85)⟩⟩,⟨⟨Z184,Z1544,(R u56 Z2813 56),Z3877⟩,⟨Z708,(R u37 Z1908 37),(R u121 Z3138 121),(R Z3975 u79 79)⟩,⟨Z1028,(R u108 Z2198 108),Z3432,(R Z4119 u106 106)⟩,⟨Z1235,Z2548,Z3708,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1336 u122 122),Z2632,Z3769⟩,⟨Z470,(R u36 Z1723 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3916⟩,⟨Z894,(R u37 Z1974 37),(R Z3210 u122 122),Z4007⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2371,Z3514,Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1452 21),(R (R Z2698 u100 100) u120 120),Z3816⟩,⟨Z542,(R u36 Z1774 36),(R u121 Z2943 121),Z3937⟩,⟨Z930,(R u36 Z2029 36),Z3293,Z4031⟩,⟨Z1129,Z2399,Z3575,Z4165⟩⟩,⟨⟨(R u36 Z154 36),(R u32 Z1513 32),(R u56 Z2768 56),Z3859⟩,⟨(R u108 Z610 108),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u108 Z3095 108),Z3959⟩,⟨Z989,Z2126,Z3333,Z4086⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u108 Z2462 108),Z3653,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z288,(R Z1548 u96 96),Z2824,Z3881⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),(R u101 Z1933 101),Z3155,(R Z3980 u79 79)⟩,⟨Z1037,(R u108 Z2255 108),Z3437,Z4124⟩,⟨(R u121 Z1268 121),(R (R Z2563 u52 52) u58 58),Z3715,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1340 u122 122),Z2641,Z3776⟩,⟨Z475,(R u36 Z1727 36),(R u57 Z2925 57),Z3920⟩,⟨Z901,(R u101 Z1995 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4013⟩,⟨(R u21 Z1081 21),Z2383,Z3521,Z4147⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1482 85),(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨(R (R Z563 u79 79) u91 91),Z1808,(R u121 Z3027 121),Z3942⟩,⟨(R u27 Z944 27),Z2052,(R (R Z3315 u96 96) u120 120),(R Z4039 u106 106)⟩,⟨(R u85 Z1156 85),Z2411,Z3602,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1518,Z2797,Z3863⟩,⟨Z622,(R u101 Z1892 101),Z3105,(R Z3963 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3341,Z4098⟩,⟨(R u32 Z1199 32),(R u108 Z2480 108),Z3660,(R u32 Z1199 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),Z2851,Z3885⟩,⟨Z818,(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),Z3984⟩,⟨Z1041,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3488,Z4128⟩,⟨Z1288,(R Z2588 u122 122),Z3721,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2645,Z3783⟩,⟨Z480,Z1732,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3927⟩,⟨Z908,(R u101 Z2000 101),Z3245,Z4021⟩,⟨(R u85 Z1104 85),Z2388,Z3563,Z4152⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R u101 (R u85 Z2742 85) 101),Z3830⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R u36 Z1822 36),(R u121 Z3039 121),(R Z3950 u106 106)⟩,⟨(R u27 Z956 27),(R u57 Z2070 57),Z3319,Z4043⟩,⟨(R u85 Z1166 85),Z2425,Z3616,(R u85 Z1166 85)⟩⟩,⟨⟨Z173,Z1532,(R Z2803 u120 120),Z3873⟩,⟨Z671,(R u101 Z1898 101),(R u57 Z3117 57),(R Z3971 u79 79)⟩,⟨Z1017,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3399,(R Z4115 u106 106)⟩,⟨Z1220,(R Z2511 u33 33),Z3668,Z1220⟩⟩,⟨⟨Z404,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2856 u120 120),Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,Z3188,Z3997⟩,⟨(R u85 Z1061 85),(R u37 Z2290 37),Z3496,Z4133⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2593 u122 122),Z3758,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
