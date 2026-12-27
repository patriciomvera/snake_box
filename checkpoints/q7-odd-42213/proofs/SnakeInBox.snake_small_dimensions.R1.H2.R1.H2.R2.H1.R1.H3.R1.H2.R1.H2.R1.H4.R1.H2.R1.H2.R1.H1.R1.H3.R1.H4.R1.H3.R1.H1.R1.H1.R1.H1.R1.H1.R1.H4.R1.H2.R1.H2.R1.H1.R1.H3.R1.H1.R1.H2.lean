import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2737533 : Store4 := (node (node (node (node (node (lf 548869) (lf 4228341787) (lf 1044962122311188646) (lf 3277179)) (node (lf 10403094675) (lf 13758931077) (lf 679987) (lf 1925283)) (node (lf 125905692598437) (lf 1712209) (lf 141304157634784) (lf 1925334)) (node (lf 3288719399) (lf 139103322218709) (lf 3547567) (lf 3288719399))) (node (node (lf 4630585349) (lf 8389107757) (lf 876643) (lf 10939924496)) (node (lf 99516339626131) (lf 127008023044231) (lf 17181909224) (lf 15771959336)) (node (lf 127005338443943) (lf 14430134419) (lf 3326217) (lf 139653278580836)) (node (lf 401455) (lf 2089185) (lf 3391829) (lf 401455))) (node (node (lf 1122313) (lf 1564735) (lf 139104127393965) (lf 10469531676)) (node (lf 10478164998020038606868) (lf 1695949) (lf 2072701) (lf 14227767363)) (node (lf 101716168319113) (lf 14430126278) (lf 3375401) (lf 101716168319113)) (node (lf 12550840499) (lf 1153045214430625952) (lf 3424613) (lf 12550840499))) (node (node (lf 95118293049477) (lf 1597507) (lf 1076488969238724782) (lf 548899)) (node (lf 811043) (lf 14832738501) (lf 2089087) (lf 16913031292)) (node (lf 1053944579064430754) (lf 53332555767837) (lf 3506485) (lf 1053944579064430754)) (node (lf 846777897163571364) (lf 1062977070778040516) (lf 3457393) (lf 846777897163571364)))) (node (node (node (lf 1335429) (lf 16845856923) (lf 15638257893) (lf 3441021)) (node (lf 14161240211) (lf 125908377247941) (lf 2056371) (lf 16912769148)) (node (lf 125906229502117) (lf 12396644407632502292496) (lf 3252619) (lf 125359358771296)) (node (lf 3154436111) (lf 139103322218653) (lf 3342661) (lf 3154436111))) (node (node (lf 11074084997) (lf 68723570810909) (lf 1925347) (lf 13087408144)) (node (lf 117108525670533) (lf 15638077639) (lf 2056315) (lf 12080144436)) (node (lf 1384489) (lf 51132995510293) (lf 3408153) (lf 138553901154406)) (node (lf 401449) (lf 17114521807) (lf 3539285) (lf 401449))) (node (node (lf 1188972292932182020) (lf 1040447) (lf 1957999) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 1794255) (lf 1711436586065559612) (lf 15033172035)) (node (lf 8560081976655523119240) (lf 1794259) (lf 3522857) (lf 8560081976655523119240)) (node (lf 1482805) (lf 8634112179769926238370) (lf 3408231) (lf 1482805))) (node (node (lf 113809185431687) (lf 811075) (lf 7449747505) (lf 14227767331)) (node (lf 1859747) (lf 15906480269) (lf 210015244632126) (lf 123159530176596)) (node (lf 7315267629) (lf 68725718556749) (lf 3424567) (lf 7315267629)) (node (lf 846777897163456660) (lf 1062977070777794724) (lf 3359091) (lf 846777897163456660)))) (node (node (node (lf 1597575) (lf 4094124061) (lf 15638257833) (lf 3359103)) (node (lf 3557007381) (lf 179225630400578) (lf 137454121795762) (lf 11274838056)) (node (lf 8412526037914533249156) (lf 14027432081) (lf 3350935) (lf 136354475212896)) (node (lf 91277957943850287122137102) (lf 139103053652125) (lf 3342663) (lf 91277957943850287122137102))) (node (node (lf 13221666949) (lf 139100906021045) (lf 7315693645) (lf 125353990062096)) (node (lf 954848892909928580) (lf 114362498449544) (lf 8523833435) (lf 123157382692916)) (node (lf 26940786647049) (lf 12544200348022960848916) (lf 3522841) (lf 16912449643)) (node (lf 97318390276241) (lf 1144037465285902542) (lf 3408225) (lf 97318390276241))) (node (node (lf 9731907717) (lf 17114325179) (lf 8523735119) (lf 15771861020)) (node (lf 10805813393) (lf 5436448837) (lf 141304224768189) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 1810525) (lf 3260715) (lf 10994736881380318609442)) (node (lf 1387141674136125460) (lf 1603340847750594628) (lf 3539303) (lf 1387141674136125460))) (node (node (lf 13892706439) (lf 1859779) (lf 1657385143260282928) (lf 15033172003)) (node (lf 29139809902597) (lf 7449747535) (lf 1153061709118554302) (lf 15772319828)) (node (lf 15906250925) (lf 105181121531399715324264476) (lf 3277117) (lf 15906250925)) (node (lf 136901614280873) (lf 1612349146651181094) (lf 3408249) (lf 136901614280873)))) (node (node (node (lf 1089541) (lf 4094074925) (lf 16712016041) (lf 3473791)) (node (lf 5704687637) (lf 15503909063) (lf 3080313) (lf 123156577386536)) (node (lf 56628003282983) (lf 14430150867) (lf 3547567) (lf 15301697636)) (node (lf 8781505959783715618958) (lf 15101255887) (lf 3293515) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 139100905971869) (lf 68726792429645) (lf 10469269532)) (node (lf 10537361555) (lf 630851) (lf 16980599003) (lf 15772057652)) (node (lf 1333091880732491784) (lf 120960574963860) (lf 3227941) (lf 138555109113976)) (node (lf 1466419) (lf 23623114832) (lf 3514795) (lf 1466419))) (node (node (lf 86321394720901) (lf 21475344444) (lf 140203773452495) (lf 11274616867)) (node (lf 1335331) (lf 7315497029) (lf 1153060609606910140) (lf 1597547)) (node (lf 1433763) (lf 68725718605909) (lf 3375413) (lf 1433763)) (node (lf 101716973740181) (lf 125909316706469) (lf 3285391) (lf 101716973740181))) (node (node (lf 7674566190327676371080) (lf 11953868503918561476612) (lf 1007699) (lf 15435874339)) (node (lf 55528894275589) (lf 16040730831) (lf 141304224751841) (lf 15034138720)) (node (lf 15906349229) (lf 139103053766869) (lf 3440961) (lf 15906349229)) (node (lf 1531963) (lf 127008828350631) (lf 3506553) (lf 1531963))))) (node (node (node (node (lf 141841429446660) (lf 12819341499) (lf 1071984270166769830) (lf 3375485)) (node (lf 12013707411) (lf 15369674949) (lf 1666398938913718322) (lf 16643981347)) (node (lf 99517145063557) (lf 6510223439) (lf 3162371) (lf 16644751480)) (node (lf 4228259887) (lf 123709890928797) (lf 3178821) (lf 4228259887))) (node (node (lf 2483200005) (lf 8389107741) (lf 1007723) (lf 92368640737296)) (node (lf 117108525670547) (lf 8486466157489704943750) (lf 140754200363192) (lf 136350717116456)) (node (lf 127004935774343) (lf 14698569875) (lf 3178765) (lf 15435915366)) (node (lf 3288703017) (lf 17114554583) (lf 3424597) (lf 3288703017))) (node (node (lf 1140924421) (lf 516155) (lf 1135037413930598604) (lf 13087506460)) (node (lf 10478164998020038606860) (lf 1679555) (lf 68727731888189) (lf 14228676692)) (node (lf 128105521160357) (lf 1810651) (lf 3408169) (lf 128105521160357)) (node (lf 12148170899) (lf 1859683) (lf 3457381) (lf 12148170899))) (node (node (lf 918820095555379332) (lf 565315) (lf 1144045712696787118) (lf 1597475)) (node (lf 1351843) (lf 15906480325) (lf 210015244730478) (lf 17046683715)) (node (lf 1417261) (lf 68725987057741) (lf 3522869) (lf 1417261)) (node (lf 846777897163571348) (lf 1062977070778040484) (lf 3482023) (lf 846777897163571348)))) (node (node (node (lf 1597573) (lf 9224227824150620029082) (lf 128108608659625) (lf 3473789)) (node (lf 945853788618653843) (lf 125908377182341) (lf 1859795) (lf 17046683683)) (node (lf 125906229436549) (lf 15101206735) (lf 3260675) (lf 126458870415456)) (node (lf 7449468967) (lf 139103053717709) (lf 3211591) (lf 7449468967))) (node (node (lf 13221568645) (lf 68723570745373) (lf 2056427) (lf 116557896908816)) (node (lf 117110136348821) (lf 15637995657) (lf 8523849851) (lf 13087703092)) (node (lf 26940786663461) (lf 1531274456545771588) (lf 3424537) (lf 139653412798566)) (node (lf 3288670225) (lf 1761487) (lf 3293533) (lf 3288670225))) (node (node (lf 92918464454791) (lf 8523341871) (lf 8523735143) (lf 125354795368476)) (node (lf 8117414157133615939724) (lf 1794243) (lf 1711436585126035516) (lf 15033983072)) (node (lf 8560118005452542083208) (lf 2056411) (lf 3162411) (lf 8560118005452542083208)) (node (lf 33538661720085) (lf 1876069) (lf 3424615) (lf 33538661720085))) (node (node (lf 11745239183) (lf 1614019) (lf 7315529777) (lf 14228414548)) (node (lf 1351717) (lf 8707854109071898083468) (lf 141304358985967) (lf 125358553464916)) (node (lf 4094009381) (lf 68725718556701) (lf 3473719) (lf 4094009381)) (node (lf 417831) (lf 1892455) (lf 3391859) (lf 417831)))) (node (node (node (lf 1335443) (lf 8389107771) (lf 16712016101) (lf 3383707)) (node (lf 5704491029) (lf 14430101703) (lf 2039929) (lf 13087604776)) (node (lf 8412526040113556504708) (lf 15101206673) (lf 3416479) (lf 138553498501216)) (node (lf 16040468655) (lf 9298167940976811278492) (lf 3162443) (lf 16040468655))) (node (node (lf 13221798021) (lf 139100906021021) (lf 7315693613) (lf 9664552976)) (node (lf 172041) (lf 127556637982856) (lf 8523833403) (lf 125356405981236)) (node (lf 1333091880732508196) (lf 1531274456545656852) (lf 3440925) (lf 16913358972)) (node (lf 97318457409680) (lf 1843297) (lf 3440993) (lf 97318457409680))) (node (node (lf 11342520453) (lf 17114325167) (lf 8523735087) (lf 136349911810076)) (node (lf 15100813469) (lf 6241787981) (lf 141304224653533) (lf 15436636262)) (node (lf 1433773) (lf 53332555817045) (lf 3309867) (lf 1433773)) (node (lf 1387137825643986964) (lf 1603340847750594596) (lf 3309933) (lf 1387137825643986964))) (node (node (lf 44533509398541) (lf 1613893) (lf 202317522141232) (lf 15033720928)) (node (lf 55528894308389) (lf 7449731143) (lf 141304359002361) (lf 136353669906516)) (node (lf 12684992677) (lf 123709890978005) (lf 3350935) (lf 12684992677)) (node (lf 12416614568) (lf 1612345298024710182) (lf 3424633) (lf 12416614568)))) (node (node (node (lf 872488965) (lf 4094074909) (lf 1925227) (lf 3506559)) (node (lf 46732801187861) (lf 14430036103) (lf 3080313) (lf 125355600674856)) (node (lf 6912548903) (lf 14698586323) (lf 3383707) (lf 15772450916)) (node (lf 1450033) (lf 17114603735) (lf 3342667) (lf 1450033))) (node (node (lf 11208351879) (lf 139100905906333) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 12550643867) (lf 745549) (lf 16980598971) (lf 136351522422836)) (node (lf 101716168335525) (lf 117112082825364) (lf 3309861) (lf 139654620758136)) (node (lf 434227) (lf 193520556802128) (lf 3539297) (lf 434227))) (node (node (lf 95118293082253) (lf 175926021685296) (lf 140203773452463) (lf 11275624488)) (node (lf 303139) (lf 14027432133) (lf 1153060609606779068) (lf 16643981379)) (node (lf 1532079) (lf 68725718605853) (lf 3391797) (lf 1532079)) (node (lf 103916265447589) (lf 130307766132933) (lf 3375473) (lf 103916265447589))) (node (node (lf 7674638256168252850316) (lf 11953940561512599404548) (lf 1007667) (lf 15436374118)) (node (lf 88253503491431971867082756) (lf 1695943) (lf 141304291885304) (lf 15302574180)) (node (lf 15906218125) (lf 121510733455517) (lf 3473729) (lf 15906218125)) (node (lf 4228358203) (lf 131407143297191) (lf 3539321) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 1071983720075411622) (lf 3391869)) (node (lf 14161191059) (lf 14295801989) (lf 2056419) (lf 16644333688)) (node (lf 125906229469349) (lf 6510223437) (lf 3187075) (lf 16913186940)) (node (lf 7449485359) (lf 139103322218701) (lf 3227973) (lf 7449485359))) (node (node (lf 4630683653) (lf 33538661785629) (lf 1941739) (lf 98965710602256)) (node (lf 117110136283283) (lf 15637995717) (lf 17181909176) (lf 138549740404776)) (node (lf 127005338427527) (lf 8043744303020015894674) (lf 3277077) (lf 15772467302)) (node (lf 401453) (lf 1794263) (lf 3473749) (lf 401453))) (node (node (lf 2751537157) (lf 8523341883) (lf 1067481769849749676) (lf 116558702215196)) (node (lf 10478164998020038557708) (lf 1925325) (lf 1711436586065690716) (lf 1753155)) (node (lf 6789194545579406164104) (lf 16846135515) (lf 3424553) (lf 6789194545579406164104)) (node (lf 12550824083) (lf 6913040483) (lf 3539301) (lf 12550824083))) (node (node (lf 918828891648401540) (lf 581699) (lf 7449976913) (lf 1335363)) (node (lf 1368227) (lf 13758931085) (lf 1720444884832075838) (lf 17047249022)) (node (lf 3288703013) (lf 53332555702301) (lf 3359031) (lf 3288703013)) (node (lf 828761849185206420) (lf 1044961022799544484) (lf 3506545) (lf 828761849185206420)))) (node (node (node (lf 1204359) (lf 1548349) (lf 16712016103) (lf 3506557)) (node (lf 1220629) (lf 8412670172895966150788) (lf 1859763) (lf 17046986878)) (node (lf 6641602578041397330052) (lf 14027448465) (lf 3293443) (lf 15033262176)) (node (lf 4228243471) (lf 121510330736797) (lf 3227975) (lf 4228243471))) (node (node (lf 11074117765) (lf 95509714816837451367415836) (lf 1941613) (lf 14362476560)) (node (lf 117110136283269) (lf 15638077577) (lf 8389615707) (lf 116560312827956)) (node (lf 22542605918217) (lf 1531274456545771540) (lf 3473689) (lf 16643981419)) (node (lf 401425) (lf 2089175) (lf 3318163) (lf 401425))) (node (node (lf 9731907719) (lf 8523341883) (lf 7449927759) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 1053962173398220994) (lf 141304224768237) (lf 15301640259)) (node (lf 8560118009301034107016) (lf 1794203) (lf 3195179) (lf 8560118009301034107016)) (node (lf 11363464594523139899412) (lf 55531981545509) (lf 3457383) (lf 11363464594523139899412))) (node (node (lf 13892722831) (lf 1630403) (lf 202317522370640) (lf 1753123)) (node (lf 29140078370853) (lf 1695823) (lf 17249067247) (lf 126458065109076)) (node (lf 7315234853) (lf 68725718491165) (lf 3506487) (lf 7315234853)) (node (lf 516135) (lf 56631493189671) (lf 3252619) (lf 516135)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 136904835899561) (lf 3408255)) (node (lf 3556941829) (lf 15503843527) (lf 3080313) (lf 116559507521576)) (node (lf 1368103) (lf 1728595) (lf 3449251) (lf 139653010145376)) (node (lf 12819226791) (lf 15101288663) (lf 3195211) (lf 12819226791))) (node (node (lf 7231862348606289805445) (lf 103915996946589) (lf 8389501005) (lf 136349106503696)) (node (lf 18790645768) (lf 127557309087880) (lf 114248139091603012690067514) (lf 126455917625396)) (node (lf 1333088032240467976) (lf 121510330785989) (lf 3490077) (lf 17046683755)) (node (lf 97318457376912) (lf 23623114844) (lf 3473761) (lf 97318457376912))) (node (node (lf 11342585993) (lf 4228358193) (lf 69826438291503) (lf 138548935098396)) (node (lf 15100813457) (lf 7315529805) (lf 141304224522429) (lf 876611)) (node (lf 1417379) (lf 68725987057755) (lf 3326251) (lf 1417379)) (node (lf 1387141674136010772) (lf 1603336999258325028) (lf 3342701) (lf 1387141674136010772))) (node (node (lf 44533509398537) (lf 55531042086981) (lf 202317387923504) (lf 15301640227)) (node (lf 55528088969221) (lf 14027448519) (lf 141304359002337) (lf 138552693194836)) (node (lf 11611185293) (lf 139103322218715) (lf 3375425) (lf 11611185293)) (node (lf 16644513972) (lf 1612349146650951718) (lf 3449251) (lf 16644513972)))) (node (node (node (lf 1409359877) (lf 8389107765) (lf 893035) (lf 3539327)) (node (lf 46732801122309) (lf 15503777927) (lf 3080313) (lf 126455112319016)) (node (lf 6912598055) (lf 14295916691) (lf 3178761) (lf 136354743648356)) (node (lf 3288719401) (lf 1843415) (lf 3293521) (lf 3288719401))) (node (node (lf 13356032135) (lf 851282596235411612) (lf 139104127590605) (lf 92369446043676)) (node (lf 981886983818403986) (lf 745539) (lf 17114816731) (lf 138550545711156)) (node (lf 101716168335497) (lf 990909030104334484) (lf 3211559) (lf 139654889193596)) (node (lf 3959857203) (lf 17248821469) (lf 3375461) (lf 3959857203))) (node (node (lf 112710479126669) (lf 21475344432) (lf 131407143362735) (lf 12080021539)) (node (lf 319523) (lf 14832771277) (lf 1139548160517701820) (lf 16644595832)) (node (lf 1925295) (lf 53332555767885) (lf 3424565) (lf 1925295)) (node (lf 103916265447573) (lf 128108474179749) (lf 3408241) (lf 103916265447573))) (node (node (lf 7674638256168252850312) (lf 14295867589) (lf 811091) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 16040714439) (lf 141304291885280) (lf 15436791910)) (node (lf 8707709976289488437388) (lf 139103053766813) (lf 3506497) (lf 8707709976289488437388)) (node (lf 4094124083) (lf 1071984270166999238) (lf 3187075) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 12550824091) (lf 136904835916005) (lf 3416479)) (node (lf 12013756563) (lf 15369543813) (lf 2056403) (lf 16912449571)) (node (lf 125905424130181) (lf 6510223377) (lf 3227907) (lf 17047404670)) (node (lf 4228243495) (lf 123709890863261) (lf 3293509) (lf 4228243495))) (node (node (lf 4630814725) (lf 68723570810925) (lf 1958123) (lf 9664225296)) (node (lf 99516339626117) (lf 13356277897) (lf 16712007864) (lf 139649252048936)) (node (lf 783718705347707014) (lf 1744981) (lf 3375385) (lf 136354877866086)) (node (lf 3288670225) (lf 2089179) (lf 3490133) (lf 3288670225))) (node (node (lf 2751602697) (lf 516143) (lf 1135037413930401964) (lf 14362574876)) (node (lf 103914386186389) (lf 1695939) (lf 1711436586065690684) (lf 1753283)) (node (lf 8560118009301034123428) (lf 14832853147) (lf 3457321) (lf 8560118009301034123428)) (node (lf 837768498751226002) (lf 15504023779) (lf 3359079) (lf 837768498751226002))) (node (node (lf 9731956871) (lf 680003) (lf 7449976881) (lf 1597603)) (node (lf 1466531) (lf 15906611405) (lf 210015244730430) (lf 14363033684)) (node (lf 4094042157) (lf 68725987057693) (lf 3408183) (lf 4094042157)) (node (lf 846776247694688404) (lf 1062975421309026468) (lf 3539313) (lf 846776247694688404)))) (node (node (node (lf 1335431) (lf 4094124085) (lf 136904835915945) (lf 3539325)) (node (lf 1946329093) (lf 1630279) (lf 1728691) (lf 98967321215016)) (node (lf 8412490009117514285188) (lf 15101206733) (lf 3326211) (lf 15772418144)) (node (lf 7449600047) (lf 139103053717661) (lf 3293511) (lf 7449600047))) (node (node (lf 11074183301) (lf 103916399665309) (lf 8389501029) (lf 123154966773776)) (node (lf 810733704834072708) (lf 127557309087940) (lf 8389615675) (lf 14362771508)) (node (lf 26940786663433) (lf 1531270608053633044) (lf 3490073) (lf 16644923512)) (node (lf 97318524493969) (lf 2089167) (lf 3375457) (lf 97318524493969))) (node (node (lf 11342520455) (lf 8523341871) (lf 7449927727) (lf 10469859356)) (node (lf 8117414157133615890572) (lf 1679437) (lf 141304224768221) (lf 15302418532)) (node (lf 385069) (lf 14698569883) (lf 3244331) (lf 385069)) (node (lf 1387141674136125476) (lf 59930162274341) (lf 3506535) (lf 1387141674136125476))) (node (node (lf 11745222791) (lf 1728707) (lf 202317522370608) (lf 1753251)) (node (lf 55528357437477) (lf 5436465223) (lf 141304358887615) (lf 14227955796)) (node (lf 7315365933) (lf 105181121531399715726983196) (lf 3522871) (lf 7315365933)) (node (lf 170428463464486) (lf 1612349146651181126) (lf 3375481) (lf 170428463464486)))) (node (node (node (lf 873787397950718084) (lf 68723570860061) (lf 15638241449) (lf 3441023)) (node (lf 5704425477) (lf 13893165191) (lf 3080313) (lf 14362673192)) (node (lf 3154452519) (lf 6107603027) (lf 3514795) (lf 126459138850916)) (node (lf 16040452263) (lf 1843419) (lf 3244363) (lf 16040452263))) (node (node (lf 11208302727) (lf 139100905971885) (lf 8389500973) (lf 139647641436176)) (node (lf 1269787) (lf 127557309071496) (lf 17114833147) (lf 12080472116)) (node (lf 1333091880732508168) (lf 120960574963908) (lf 3522845) (lf 17047576702)) (node (lf 97318323159184) (lf 193520556802128) (lf 3490145) (lf 97318323159184))) (node (node (lf 9887797121270329483268) (lf 175926021685296) (lf 110621361574202983892762670) (lf 139648446742556)) (node (lf 123705863938193) (lf 6241755205) (lf 1153060609606910172) (lf 1925187)) (node (lf 1925293) (lf 53332555816989) (lf 3457327) (lf 1925293)) (node (lf 101716973740197) (lf 1603340847750348836) (lf 3211631) (lf 101716973740197))) (node (node (lf 6493974569610265067656) (lf 55531042021381) (lf 1007715) (lf 15302156388)) (node (lf 55528894341157) (lf 1712335) (lf 141304358969569) (lf 139652204838996)) (node (lf 15906218149) (lf 123709890977949) (lf 3408193) (lf 15906218149)) (node (lf 16644513960) (lf 128108608413863) (lf 3473785) (lf 16644513960)))) (node (node (node (lf 2483101701) (lf 4094009373) (lf 909419) (lf 9663963152)) (node (lf 10182981059645553156100) (lf 127008023109831) (lf 141303956185273) (lf 11275165736)) (node (lf 10847144907794660253730) (lf 14698602707) (lf 3293449) (lf 138553766936676)) (node (lf 3288719377) (lf 1843407) (lf 3375445) (lf 3288719377))) (node (node (lf 891803995215036551) (lf 1135011022429847708) (lf 139104127590573) (lf 98966515908636)) (node (lf 1286173) (lf 12175328519692063703106) (lf 17114816699) (lf 139650057355316)) (node (lf 101716705222821) (lf 120960574849172) (lf 3309863) (lf 101716705222821)) (node (lf 483379) (lf 17248821457) (lf 3391845) (lf 483379))) (node (node (lf 112711552868493) (lf 21475328048) (lf 1144045712696983758) (lf 12080930868)) (node (lf 417827) (lf 15906513101) (lf 1153060608667254972) (lf 16912449603)) (node (lf 1925307) (lf 68725987057749) (lf 3473717) (lf 1925307)) (node (lf 101716973625493) (lf 130307497435301) (lf 3441009) (lf 101716973625493))) (node (node (lf 7674638256168252833928) (lf 15369609413) (lf 811059) (lf 1335403)) (node (lf 88255274414894044026257412) (lf 1958095) (lf 141304291852512) (lf 1753195)) (node (lf 1433647) (lf 123709890928845) (lf 3522881) (lf 1433647)) (node (lf 8254890043) (lf 1071984270166999206) (lf 3219847) (lf 8254890043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ca25ac4230969 0x40c0f445b38bea 0x12ac273473f814e 0x131423c832a8e83) (w 0x1d1623c84e68e87 0x17742dfc6070b7d 0x1d2604c81d08e8f 0x184c2b2474b8376)) (q (w 0x18123a7c5270e9b 0x1d4e2d887518c0e 0x13923aac0450005 0x28c00b47578896) (w 0x1d6619b83390062 0x1d6e26b84870671 0x18423aec4b709ad 0x1d86301875f8c26))) (q (q (w 0x2b43b1c2850675 0x1d9e3a885dc8ecb 0x86c3b4c09103a1 0x1d723b6c4810ed7) (w 0x7c4253475d89e6 0x1dc61e283ee8edf 0x126430886130bdd 0x15742fa85328ee7)) (q (w 0x7360e680c50eeb 0x136a3bbc6070aed 0x184c2d74779896e 0x1df61dc877b8c22) (w 0x17a628d85e90905 0x10343bfc4f30941 0x1c2c38a87130e22 0x1e0e2fa855c8f03)))) (q (q (q (w 0xfa3c2c3ad0d7d 0x181c2d047878536 0x12623c5c5b10f13 0x10023c6c5150be6) (w 0x16e42db478f8532 0xee43c9c57d0f23 0x1e5e3bb855a8f2b 0x1e66289855b03a5)) (q (w 0x168a3cdc2990681 0xcc429985a38bea 0x9f419b40c5818a 0x1e7625b84d88a67) (w 0xfa3cfc24909cd 0x184c2ba47a18246 0x13d627a87788f47 0x7bc3d2c74d0ae9))) (q (q (w 0x6240f747a784ba 0x9f419f4189831a 0x1ea62b281ee831b 0x13723d5c1bb03a5) (w 0x176a3d6c351085a 0x11cc2e387af8c26 0x14d628b85348f63 0x16dc24c85170bf1)) (q (w 0x154c2d685988f67 0x78a3dac151057e 0x29400b47b78386 0x1eee20c84a68f73) (w 0x15523dec29b002d 0x17c22aac1510a22 0x12643dfc55b0c0e 0xce23e1c7ab0f83))))) (q (q (q (q (w 0x8e426d47c58632 0x1f2625d81608f8f 0xb323e5c38f0671 0xad23e6c37b071a) (w 0x156a3e7c2b305b6 0x1b7400b47d18c0e 0x16e42b046858d0a 0xcbc0e986dd8b4e)) (q (w 0x1e2c1dd47d38376 0x1f5e14d83408fab 0x97a3d1c7a30c21 0x1f5419947d98f2e) (w 0x1f762dc85a68fb7 0x128a36ec6dd065d 0x9b43de47df83e2 0x1f8621684de8f7b))) (q (q (w 0x15e43f1c5f50be5 0x9743f3c4970fcb 0x1fae3c485f08fd3 0x171a3f6c499065e) (w 0x1fc62de87ef8c26 0xb323f9c4b109cd 0x120419747f586fa 0x154e2a981508fef)) (q (w 0x13943d7c7af0c21 0x1fee1c487c68ff3 0x1d5a3f5c7eb0929 0x1e9412c47fd8f46) (w 0x1e0e3c186088f4b 0xd9c11484c903a2 0x1f343ac47ff8122 0x1f362fa86088eb3)))) (q (q (q (w 0x7523dcc0ad0f71 0x3cc3ecc1a90fb2 0x200e21784ca9003 0x1c1c279870506ce) (w 0x15dc30482590492 0x156c2ae85130a2a 0x1322402c1bb03a2 0xb9c166480786ce)) (q (w 0xbc19d833f0636 0xf9409d8177021a 0x201437d828307c2 0x39435780910436) (w 0x201625084a70e02 0x8fc15b802903cd 0x9f419f838b05ba 0xc6c18e82cd002e))) (q (q (w 0xd14248423f891e 0x9f400b82cd0386 0x8fc19d8339050a 0x49c0a9815b0f72) (w 0x39405f880503e2 0xcfa11fc4a70e02 0x5c1c6827d0152 0x1d6418d831d059a)) (q (w 0x1ee63cb81d08eb3 0x1e9a402c1a904bd 0x13cc38382490352 0xc0402082b69013) (w 0x203612481ee9017 0x1e9612487a503dd 0x964407c7770c09 0x204e30385429023)))))) (q (q (q (q (q (w 0x6a40e781330ab6 0x1e0c0e7481581e6 0x15142fa8578902f 0x124426783389033) (w 0x152e2fe854a9037 0x148a40ec28307c9 0x15e02b81510a96 0xcda291c48103a1)) (q (w 0x17d42b4454b86a2 0x17b428345698c2e 0x2086001854f103f 0xf841f28177088d) (w 0x209611b81609047 0x2092413c5f50a89 0x207c2cb42318462 0x132240fc2bf0006))) (q (q (w 0x6ec0e748258ea6 0x20ae2f685969053 0x1ea2416c47707a5 0x9243d347a98a36) (w 0x20be21e83e08f4f 0x7ba418c24904b9 0x6ec0f7483388fe 0x8cc11d8160906b)) (q (w 0x8ee1c887f48467 0x143a3fac0f307a9 0x70c045450f8a22 0xcac13983e08a23) (w 0x20e62d883b4906f 0x1cfc00b80a10f6d 0x20ee07981328f6f 0x20d241ec4ab0989)))) (q (q (q (w 0x29c067483f8492 0x210e25c84909083 0xcb21a4c3b10692 0x5821d8c3610136) (w 0x12e425d82cd0882 0x8ec11984df09b6 0x1d4e3a983ba908b 0x211e1da879304b1)) (q (w 0x1282424c1f10d5d 0x8740e8484b87ee 0xf8421786fa909b 0x2044264484f885a) (w 0x21463cb82589023 0x20941da485383a2 0x21560d4825c904b 0x131a25fc4bf02c1))) (q (q (w 0x87412f8857901e 0x216e21b84c690b3 0x119c263485d843a 0x14c628c853090bf) (w 0x21860d4842f10b1 0x1312431c3070771 0x24c31f4865885e 0x168e2d1860890cf)) (q (w 0x169c26484790659 0x158428a85170c12 0x87428ac74b0aba 0x21a604c85a786be) (w 0x1424435c5070005 0x92442a869690db 0x21be14c870690ab 0x15222a2c5b30a89))))) (q (q (q (q (w 0x14642b745498a32 0x1cfc0e180168adf 0x4840b045b383c6 0x21ce04c87aa90e3) (w 0x54228cc5190ac5 0x153c0a848219042 0x13142d1832c90eb 0xcb423c84c48b47)) (q (w 0x168a43bc59f0c06 0xf4243cc47b0902 0x165c15f487b88ee 0x8d411781608b2f) (w 0x16ce0f885b3045f 0x132243ec80f0995 0x1814195887f88f2 0x1782440c5130b42))) (q (q (w 0x220e2da85e18bc6 0x79a442c3bb08ea 0x6a441d48878912 0x22263fb81d29077) (w 0x1242445c09903a5 0x219a268c1e109a2 0x21c0e348678132 0x203423d879e911b)) (q (w 0x146c2b28611111f 0x224e0dc87a69123 0xf8a44ac0bb0415 0x1d3c05a4897887e) (w 0x139a3a7c099106a 0x226e406889988f6 0xa44ec7890a51 0x1eda281c5050a06)))) (q (q (q (w 0x1684196450583e2 0x178c2a347b78a26 0x1c1244fc52d0a8f 0xd841da48a18532) (w 0x12fe21584be9147 0x145e28b85b70769 0x222a2dbc25f0afa 0x13f2452c0db01be)) (q (w 0xfdc3b748a78766 0xa6445088690d5e 0x1d563aa80b49153 0xccc2628273109d) (w 0x14a428985a10c0a 0x153c28485070eaa 0x16dc110821302a2 0x19b4362835f0352))) (q (q (w 0x144c41c45078dfe 0x141c23c832d0b42 0x49c34b817f06be 0xfdc01e80e51152) (w 0x141e14c88a107f2 0x16ce07285b3024d 0x1bec2168479106d 0x168440184cb0992)) (q (w 0x84c41045b78c0a 0xd7c2db87558442 0x16de37f866d0d8a 0x144c2bb87551009) (w 0x5fc09086970b6e 0x25c04986470b66 0x21a43578507011a 0x1b1433686ff0e02))))))) (q (q (q (q (q (q (w 0xfe41fb803d04da 0x21aa283c8a10532 0x153c4398509003e 0x68428d81510ab2) (w 0x1e9c2b2820f0432 0x6ec406874f0f4a 0x17d429545098492 0x1bfc28487068a57)) (q (w 0x13cc08a86c50cda 0x16ce3db85768a9f 0x16c412e84690775 0x13942d085130aee) (w 0x924406847b065a 0xa642798707022a 0x159404983610a0e 0x120440645b78c22))) (q (q (w 0x1c1c08a85b70c23 0x1594283829909e6 0x146c2d783b48b6f 0xd222dbc3610b6e) (w 0x1a5c40482950372 0x16dc32382390a0a 0x9b4279854f0d5e 0xf408a80e50766)) (q (w 0x141614c850707f2 0x136c24484b70691 0xecc13682390476 0x12042d9423b8e02) (w 0x13c21a4c80d10aa 0xd24383854f896e 0x8ec32383610126 0x3943ef8127032a)))) (q (q (q (w 0x214211dc03d022a 0x86c278874b0482 0x21143838647096e 0x7cc35781210a12) (w 0x19b437f87010476 0x454072826d0d8a 0xa5425183f907f6 0xa641fb85070a0a)) (q (w 0x1ddc2d0423b8aca 0xec63b683b08693 0x1bfc284884910a9 0x191a284c6c50cda) (w 0x65442283b506c2 0x39438087070a9e 0x14242d7829504da 0x8ec28d857507f6))) (q (q (w 0x141c1fb85050946 0x1b9a0cac1150532 0x191a0cac1950532 0x11a41dc423b847e) (w 0x1c043ac823a847f 0x3941368299052a 0x6541fc83f7007a 0x144c2ad81d0832b)) (q (w 0xfde14583e48477 0xfe625582491021 0x131a1fdc4e109f9 0x25405a4505843a) (w 0x74423d84c88a0f 0x144c2ad86050a13 0x146e1dd85b10a27 0x142630685610a11))))) (q (q (q (q (w 0x15022b2c7930775 0x21440e745a18c26 0x69e0d3825e8b67 0x20ea2dbc4ab0f3d) (w 0x156e2ad86070a86 0x184e1f282e307c5 0x4ca3a7c273067d 0xc6419d47558a92)) (q (w 0x1db6111825e8eb3 0x212c43784f70df1 0x132a3bbc299032a 0xf4a2aec55d0f9a) (w 0x1f7e0e9879388fe 0x16042fa85630b82 0x11ba2b1c60f0c12 0x1ac03e47f98ff2))) (q (q (w 0x202622584e29007 0x185a41bc36b0659 0xf1c20048398bea 0x1f342e04845880e) (w 0x212e19083409093 0x1812427c413094d 0x3ac0f446059026 0x214617e84629027)) (q (w 0x177a42ac40d094d 0x172c23785df8bea 0x112c217886b87e2 0x1d1c237486f878a) (w 0x17062fa85c08e8f 0x172a450c42d09b1 0x178c2e648399072 0x16862d085c68b9b)))) (q (q (q (w 0x170a2e3c42f098d 0x101c25345c38bc6 0x1f363e685f29153 0x204a455c7730e81) (w 0x112c3764813811a 0x22be01c8400915b 0x1f2287c50f0005 0x1e8c27448b180ce)) (q (w 0x22d61e283f09167 0x17ca45bc29d0569 0x112c23745df8bbe 0x15fe2c0857e8be7) (w 0x13a245cc4ab0991 0x17d42e548bb9072 0x1ca4111864c8b97 0xafc41585848beb))) (q (q (w 0x5d4087427b84f6 0x71a2c2c0e3005a 0x109c22f41c781ce 0xa8e13682a288bf) (w 0xf22230c42708c1 0x9bc19243c984e2 0xa36135828c864b 0x118a093c0e5024d)) (q (w 0x10942214463884e 0x111621284448887 0x43a223c425088d 0x38c086410f81c6) (w 0x4460718110821b 0x2232089c0e30225 0x109c428482b840e 0x10ee20e843a90a3)))))) (q (q (q (q (q (w 0xa4208fc0dd023d 0x36c07d429184ca 0x9e6131827881f7 0x3f222bc41f08ad) (w 0x36c07f40fd81b6 0x1436286800281ff 0x542001c50b0005 0x15440a8450b8a9a)) (q (w 0x6462ab819082a3 0xafa2a6c593057d 0x166415f45518b2a 0xafe2cd82be8aaf) (w 0x12d2241c5eb0905 0x181c24144b58c02 0x6462f181908907 0x14da297c5b90a5d))) (q (q (w 0x17f42a645378b02 0x142e2ff850a8a9b 0x14e22a8c5ff0aa1 0x17b42c645398bda) (w 0xe2ec80028b03 0x147a0a8c5d902a1 0x16b42c3451f8b5a 0x16362d6858e8b0f)) (q (w 0x16aa2c7c5ad0b39 0x16b428645938b5a 0x155e2d685568a1b 0x5a290c5730a41) (w 0x9bc00b42c7858e 0x9ae135801684df 0x5a2b9c663002d 0x98400b45958db2)))) (q (q (q (w 0x9b6136801684c3 0x5a138c271002d 0xb2c00b42c38586 0x166634980168597) (w 0x5a2cdc6cf002d 0x1b8400b459d8d86 0x16b637280168b57 0x5a2dcc6c7002d)) (q (w 0x1b2c00b45d98da6 0x17ae35580168bc7 0x5a2f6c629002d 0x5416640178c86) (w 0x17f633382cc802b 0xb32005c00b0599 0x1a042fe40118022 0xf2607483c8859b))) (q (q (w 0x15ca2fec0e71055 0x19fc2ca40d981b2 0x98633282608ae7 0x1662138c0e904e1) (w 0x19dc2cd45958cb6 0x166e335859c8b33 0x16b22cec6890b55 0x19bc2dc45ab8d1a)) (q (w 0x16e633d85d88b5b 0x17aa2ecc6730bc5 0x18842f645e38cbe 0x5e31d80168bd7) (w 0xf9a2f6c0f30fbd 0x180626585ff885a 0x1952303c7e704bd 0x2082310c21b043a))))) (q (q (q (q (w 0x543424629837a 0x190e397800b0022 0x15dc331c5bf07a5 0x10bc430825f08ee) (w 0x144c2bb466781e6 0x86c1b5825f0d03 0x1e4c0e746938136 0x183c30485190b82)) (q (w 0x1aae079842f098e 0x1b0e222817909b5 0xce419f82e3090e 0x742363c3810eb6) (w 0x6ec24b86cb8f7e 0x125c3f282588d9f 0x1b6622586b48da7 0x18fa370c1ad0fd1))) (q (q (w 0x135a372c21d0446 0x170c1e946c38d86 0x73c3efc4770abe 0x1f9621780f30d56) (w 0x1fa3f3c3510769 0x199a415c05d0622 0x1f92333c1a9043a 0x1e7a355c6ab08f6)) (q (w 0x83412f47e58966 0x223601781e090c3 0x3d445ec58304f1 0x22fe1e983d10a9a) (w 0x12b41af83630606 0x171c265847508ee 0x15ec2df87510bc2 0x6a4217825f0aee)))) (q (q (q (w 0x230e2bf88309183 0x231625584c50c1e 0x1d441e984770989 0xeb439d48c78b7e) (w 0x6a421788c51193 0x207e18b881e918b 0x974237818f0aa9 0x12b42bf85e1057e)) (q (w 0x1f6a465c5a90b4a 0xcca466c3610126 0x24c44ec0b5113a 0xc1444248cf86c2) (w 0x7ec3da48d18862 0x97418b80ef030e 0xcb409c813704be 0x14ac3c485470af2))) (q (q (w 0x14b605a85290a5a 0x207c19688cb0bd1 0x21dc43c852d008a 0x74243bc42f0352) (w 0x1fde3e887890fee 0x137c26d81710f91 0x10b4224846e82e3 0x92437b879d0a9e)) (q (w 0x97412f8241041a 0x17842fd857f0352 0x4ca3e4c49d0bee 0xeb427f4879822a) (w 0xfc2469c3b31197 0x23561e2844b0236 0x1f2637988d30f91 0x234e1818305057d)))))))) (q (q (q (q (q (q (q (w 0x137246bc7f30a1e 0x1740f384450912 0x2366067858500b6 0xd0246dc43108d9) (w 0x23c05a48dd890e 0x238608d88b491bf 0x1eb61dd87ad08e9 0x1b9a471c12903ed)) (q (w 0x70444a47c98f92 0x23960f68136912b 0x239e20e841f08dd 0x23a606e80db0265) (w 0x2e40e183210115 0x152447248eb8142 0xcb4022881e91cb 0x23b61b08093016a))) (q (q (w 0x174e2ab85d30875 0x23be05a80970a1d 0x23bc478c0450a1d 0x23ce46983b891df) (w 0x221c26e48f591de 0x1dee3bd83b4910f 0xafa47bc3530fe6 0x11d4239843108a2)) (q (w 0x234c2da85e111f3 0x143a2dac8ef11ea 0x23c6478813901ea 0x23a424e85470bed) (w 0x177c24e48fb8d06 0xcba2efc72d11ce 0xd4c1da48fd811a 0x11d41a887e091ff)))) (q (q (q (w 0xb9c22247e18776 0x1d7c3a2832c9203 0xed42d885af0f12 0xcbc40983d48e8b) (w 0x99c13182690d9a 0x23bc47f88d29027 0x204e09481f71026 0x16fc3c485fb0a62)) (q (w 0x12742fc87910be2 0x177c47d84b70f5a 0x17dc2f085f90f22 0x1f823d6c7c9093a) (w 0x17843d684ff1026 0x14c43c485bf0f22 0x17ec2f885f90bee 0xecc24e88fb0bbe))) (q (q (w 0x10409c45df8f92 0x14ac2da47ad81d6 0x16d612e88f70af2 0xeb439d88138492) (w 0x1c7436d872d0d06 0x8b40a8857091f7 0x15c61ae88d0845b 0x1f242ef88fb0e05)) (q (w 0xe3c05588d88bbf 0x23ee32b86370f93 0x23c43f988d311f1 0x18b43e4864691f3) (w 0x27c00185248f93 0x14c405a81390046 0xd5c1da40038a92 0xf4c07a8278813f))))) (q (q (q (q (w 0x20c447d452587a2 0x154c022850c91f7 0x91c472821f1207 0x15fc12e825f0486) (w 0x239c482c54911d2 0x235e12488d6920f 0x235c31b80d10cad 0x241c001804511f6)) (q (w 0x15fc19381290392 0x152447485ef0ebe 0x17dc2f088e70bf6 0xce2001c307093a) (w 0xc641c788d78156 0x13fc00187e091f7 0x17842fc87910766 0xe2ef849d0bee))) (q (q (w 0x91c3f0c90311c9 0x241e08d83f29207 0x982001c3ad0005 0x1b8a484c0a5015a) (w 0x2436124890b875a 0x17ec2bf800304ba 0x3443164003893a 0x239432380470f92)) (q (w 0x15fc094825d120a 0x17dc2f088e70bf6 0x177c00186c5093a 0x1f263cd87268007) (w 0x1f22487c54911e1 0x243c2e887c991aa 0x1cb404f88d30d06 0x1f2204fc3190db6)))) (q (q (q (w 0x27c18c85af0fde 0x1f2612687e0813f 0x1f243f9890f057d 0xee42dd85af0ebe) (w 0x10cc218845308a2 0x1cb4341847508e6 0xee23e4c71d0db6 0x243e2f287e18f22)) (q (w 0x1f2638e809f0f92 0x1cec3e488fb0ca5 0x23ee17384da8f93 0x190a488c38b0a65) (w 0xc641d489110746 0x190a3e4c7c91227 0x1c0a48ac3ab074a 0xe00185df0f92))) (q (q (w 0x177e22587b111a9 0x1ec61e2844b07dd 0x23b43e4c3030775 0x181a476c57106c2) (w 0xee248bc003041a 0x1bcc489873b013e 0x1b6c396868311da 0x1e2429587910e3a)) (q (w 0x97c2bb85790afa 0x8e448b87030ca6 0x7ba001c003041a 0x442d5409f88f6) (w 0x1fa48bc7370016 0x22c248cc05900a2 0xc141dd48b1809a 0x3841e986749237)))))) (q (q (q (q (q (w 0x6a4001491d81b6 0x1b7c21783d08007 0x247e13182690d9a 0x171a490c35f0775) (w 0x155446949238956 0x13141dd84ad03fe 0xd7c46349258996 0x239c4794927885e)) (q (w 0x11dc25688be9253 0x24ae1d6873c917f 0x17ec2bf825d0492 0x63c492492d893a) (w 0x10bc077846f04ba 0xd7c4738751124e 0x84c1108902924f 0x15fc496825f04ba))) (q (q (w 0x23a42f885bf123e 0x178447385fb0a92 0xc0d4849d0bee 0x24b621184c49207) (w 0x11413c4925924a 0x22aa497c13907ae 0x115e22b855503f6 0x3bc22b818f04b9)) (q (w 0x175c29283c5125e 0x24a42a685510b06 0x22fc2e384c506aa 0x11d42378303060a) (w 0x1d442df857f085e 0x23a42fc87910be2 0x178447385fb0a92 0x120a22bc49d0bee)))) (q (q (q (w 0x12bc2644525837e 0x115a2ebc2170b07 0x1bec38281a9124e 0x178448f89030cda) (w 0x17dc2bf85bf0f22 0x12742fd85f10bf2 0x7dc0f444578006 0x1ce44628702917f)) (q (w 0x231600184570e3a 0x194c46bc31911ad 0xd441af83670de6 0x115c3818739118a) (w 0x61427240038006 0x98c19544578306 0x27c22b48c584ce 0x162204fc1830302))) (q (q (w 0x98c01282790a1e 0x249e21083d29207 0x39421381970461 0x24b620e892c9253) (w 0x160a497c1670995 0x21ec26245838426 0x10e621c82d11263 0x24ce0c281811169)) (q (w 0x24d602280970169 0xf4c49bc5c30bed 0x207a49cc3c50936 0x2314196833304ea) (w 0x16262c482789277 0x9e249ec5310bf5 0xf141e8493f85a2 0x108c20f84e29283))))) (q (q (q (q (w 0x251619489029287 0xcf24a3c29907f9 0xbc427149498632 0x1074493494b8772) (w 0x25361228258924f 0x79a43dc87b098d 0x442cc494f811a 0x24ba4a8c00b002a)) (q (w 0x11409c492f82d2 0x23a4410495381ea 0x227c09c495592a6 0x12cc2724139816a) (w 0xcec1708392913f 0x126c2e685f692af 0x256e00a826c92b3 0x1d0e16882d50e85))) (q (q (w 0x25324aec00b0b31 0x68c2a9494d8426 0x442d641a3833a 0x257e38080150016) (w 0x206612e8819026d 0x13a24b0c117048e 0x22cc12e49638ebe 0xe441be86429167)) (q (w 0x259e25d84dc92cb 0x4da4b4c8bb11c1 0xbcc1f945a18b42 0x25ae08d83c511c2) (w 0xfcc4b6c5910521 0x14c43f788ef12d6 0x46c1e285bb0b5e 0x1dee3bd874091df)))) (q (q (q (w 0x20424b5c2390ca1 0x962408c3670446 0x6744b0485790ae 0xd84049874492c3) (w 0x1ea63d4854092df 0x25c639b8015122d 0x257638d801112b9 0x1bda4b1c9630b5d)) (q (w 0x1d7c44d4973875a 0x13a24bac74d1137 0x112427449778c3a 0x46c2d083f292f3) (w 0x13cc3ce45a1878a 0x2396472825c92f7 0x6a41dc85bb0afe 0x25fe1af83b492fb))) (q (q (w 0x7924c0c3670769 0x2b400b41e58162 0xa6c4ad49838156 0x924408495b8526) (w 0x88c46049858956 0xa642768402930f 0x262e052826c9313 0x1d924c6c8d308e5)) (q (w 0xa0415b498f8632 0x12b426249918622 0x10dc43e825e9327 0x9f44ad487d8442) (w 0x22c19d8341069a 0x263c18c81c3014a 0x265e02682b4932b 0xa4c4ccc30d0569))))))) (q (q (q (q (q (q (w 0x29c46c83910016 0xaca46cc23900a2 0x23b24cdc7cf051a 0x173c29887890f22) (w 0xd024cec5d10b92 0x2944c1499f8632 0x9b41bd82cc9307 0x19444ca4017802e)) (q (w 0x5a4d0c01311d6 0x260c19d87c504fa 0xc641d5898f133e 0x26142ce40179342) (w 0xb141c9459d8b56 0x22c4ca87c5069a 0x167400981c3014a 0x5c05f898f0766))) (q (q (w 0xb3200bc3190fae 0x9c413680e71086 0x2654214881a8117 0x22c00981c3014a) (w 0x1f5c1a080171222 0x22e18c898f0756 0x10041fe8197024d 0x16760d485b4858b)) (q (w 0x9842b9881b8492 0x166c2cc85ab01b2 0x3441d288d88ae7 0x1bc4322862b1087) (w 0x18dc39b88429307 0xe9400548438cae 0x25ac00549958852 0xd04247831f03ce)))) (q (q (q (w 0xacc18680330062 0x25ae02882b50f9e 0x18c431386330b39 0x9244b589a18c3e) (w 0x2646028899092d7 0x193c32086390b39 0x1b5c2ce49a38492 0xe9446c841b0cfa)) (q (w 0x92409489a301a2 0x23641d2895c91b3 0x25ac14989a11322 0x15cc4c188430492) (w 0x268c32b48438252 0x210c475864b0c8a 0x210e045849f114e 0x245c453c04d0f9d))) (q (q (w 0x4246cc00d0c6e 0x229e378862b114e 0x206e31386331035 0x266c026861f0c62) (w 0xc7c1d588d9114e 0x229e002829b0fae 0x177a46cc84b0ae5 0x1bac37b86ed0352)) (q (w 0x9cc4ca82c5119a 0xad41598301061a 0x177e09480511322 0x18c4315881b0c6d) (w 0x177c46c461f8c3e 0x92422589688bbf 0x1bac37b86ed0c63 0x19f42ce871a9037))))) (q (q (q (q (w 0x25c400a82491286 0x9cc13182b70622 0x1d7c05a83330082 0x16c42d785310f12) (w 0xd8404983b50b76 0x16762b983a51036 0x6a446a89050ba1 0x1bbc36086f70dda)) (q (w 0x26741f948cd8dd6 0x1cac0d483c50236 0x1b8c39a868b0e42 0x23a447388ec91b3) (w 0x209c2f08791118a 0x15ec2be87890a56 0x6a412e85770af2 0x224c24848ed86c2))) (q (q (w 0x6a418f84b90236 0x1c6c4ae87170792 0xa4c14c824911da 0x1c4c888cd11b2) (w 0xa3c14c82930b3a 0x210c27e861f0bbe 0xecc1d6808b114e 0xad2003c003093e)) (q (w 0x10a41e4459d85ee 0xad401582ae8793 0xa3614682ae8bbf 0xed2045c3ad0115) (w 0x1cf4395835f11de 0x1caa421c6e30d16 0x25f22d0c7210b42 0x23d2449c047060e)))) (q (q (q (w 0x224c00348a78d9a 0x2336052833a800f 0x6e4446c88d03c5 0x15bc12c880d041a) (w 0x1372476c2490afe 0x2c4087839102ee 0x792058c1e303c2 0x2c411b8239021e)) (q (w 0xd8404987b68163 0xbac00a410f8aee 0x13342c282a50552 0xd0421584cf0972) (w 0x15cc0e1849109a2 0x13f409483ab0fae 0x1b5c40941e18766 0x4448b841b0cfa))) (q (q (w 0x2c42b983ab1036 0x121c2478321063e 0x13f41e4812903c2 0x1742058c1a90766) (w 0x1bdc08d88d511da 0xe4406741e18dda 0x29c06880590016 0x195c30f83a50472)) (q (w 0x1cdc2d088d9008e 0x239c36885b480b3 0x209c2f088d511d2 0x15d42bc857b0fde) (w 0x7960d4824904ba 0xeac1a0828f00b1 0x6a405881e103ca 0x22c1d683b309fa)))))) (q (q (q (q (q (w 0xc00384a7081a 0x97c087865680b3 0xc54446820d0472 0x7840f28059091e) (w 0xecc27e840d0162 0x1c253808b075a 0x139202cc1a90006 0x1e9c2ba847b0ebe)) (q (w 0x924225811b04ba 0x6a402c87210e2e 0xc00384a7081a 0x23341364007875a) (w 0x263c18c829b054a 0x22e47d897a80b3 0x21ba058c3610a2d 0x1bb437b86f50236))) (q (q (w 0x154c04b850c821f 0x43c0f2884283c3 0xeb420680170352 0x5e00180070942) (w 0x92425587fd04b9 0x5c390871f0e2e 0x12841d6840d0352 0x228200bc003000e)) (q (w 0x1641a0410f841a 0x24441d583a5059a 0x1f1c32b40598632 0x1bb211bc35106c2) (w 0x229a152c6eb11aa 0x23a447382a503ca 0x209c2f087910fe6 0x15f43f7875f0a56)))) (q (q (q (w 0x9742ba85790af6 0x16aa0f2c1a90492 0x17406887d71082 0x195c243823911d6) (w 0x187c1a88361046e 0x23bc44983b512e2 0x1bdc39583a50756 0x794371868b0e42)) (q (w 0x10341d6801700b2 0x5e00180070942 0x15e202cc4ab09c5 0x123c0f341e58b96) (w 0x2ac06783390b0a 0xa961d7895e846f 0x34411b838d06f6 0x8de09480470c5a))) (q (q (w 0xc6c13e82ed12bd 0xd5419c833f057e 0x1bfc362835106c6 0x183c2bb88e48553) (w 0x234c25684c50ea2 0x25842aa82a9110a 0x6a433680ab046e 0x8344c38647085e)) (q (w 0x1bec46082210426 0x8de00b86c50dfe 0x10bc2d1847710ed 0x84c022881f0166) (w 0xc0c2b888c10442 0x6a4217835f110a 0x25840f0852c8167 0x15c444283030166))))) (q (q (q (q (w 0x88411b86e706be 0x6a421788c10426 0x1c1437f86c50cda 0x12820f0c0170df6) (w 0xecc0f0823789fa 0x15244aa41e18006 0xafc25684c50c1e 0x1b9c05582a911a2)) (q (w 0x1554323842f0d8a 0x2492154c6ff0cda 0x2cc47781370c0a 0x113422782a906be) (w 0x46c109822110d6 0x10bc4c388c1078a 0x78420686fd0352 0x1bfc362866d0006))) (q (q (w 0x2ce00b86fb0e0a 0x786059877f0005 0x1d7c41385e111f1 0x9742ba85790af6) (w 0x6a40f087070492 0x1bec37f86c50cda 0x21844bd41e1802e 0x21ac2e8842d0afe)) (q (w 0x46c1e281a911c2 0xfcc478896c8553 0x15d42bc87ef104e 0x11342a7824104ba) (w 0x6a427982a90892 0x972154c11b078a 0x1c1c12488d503ca 0x103437e81a90552)))) (q (q (q (w 0x19b400180b303c2 0xe00b86fb0d8a 0x20da0f0c2f908c5 0x1ecc1da41e58126) (w 0x133e106894e8553 0x972268c7b30775 0x231436045179266 0x15c602081488a5b)) (q (w 0x15ce123811d03dd 0xee417882ef07dd 0x16862f884988b0b 0x16d613b80970665) (w 0xff4302c77707fd 0x120c30a461f89c2 0x1ede27c84a48eef 0x1fe23fec4f70949))) (q (q (w 0xcfa3fcc42f0956 0xdc45748138702 0x20de18384749037 0x132a420c44b09d1) (w 0x6541ff47538ea6 0xf1c1f0484387fa 0x2942ca486b880e 0xf1c421486f815a)) (q (w 0xa641574877880e 0x1ebe3d7846c9143 0xcda453c319066d 0xf141e948af8506) (w 0x884497825e91a3 0x239649b849491b3 0x2643f648ed923e 0x17ba3f6c26304ce))))))))) (q (q (q (q (q (q (q (q (w 0xf1c24848ef8e9a 0x23d60dd81d091e3 0xc619b80310671 0x231247cc78b1189) (w 0xd8419948c586be 0x217c27248fb8126 0x15dc30a860304ae 0x6ec10e84830bd2)) (q (w 0x924255826904ce 0x1fae3f588c48c07 0xcfa42fc4c111d9 0x1902482c0a9050a) (w 0x2a40dd81d10436 0x20448482610d52 0x54425a4917811a 0x91c124824302ca))) (q (q (w 0x86c12c81cf04be 0x15fc15e86d50cc2 0xce20a8c1bb0a32 0x12642fd8519122e) (w 0x125c49b83d0857b 0x245e1348263096b 0x236412f807300ad 0xd9c11183bb0186)) (q (w 0xae400086d50cc2 0x1ce08581e680af 0x30e22c829507f9 0x9a413381ff0a49) (w 0x149648b86cc8573 0x249600a800b04c1 0x742497c2830675 0x5dc08649378136)))) (q (q (q (w 0x255605c8640929f 0x241e1348265120d 0x78c08581c304c1 0xa64159495d83d2) (w 0x25a61c784dc92c3 0x982146c5df0519 0x1b222efc0810152 0x90c37180570736)) (q (w 0x1e4412c82470492 0x17e42bf85370ea2 0x88c24c85fb0be2 0x15e36280b70c82) (w 0xc6429bc28b0675 0x1fac1ce86c892d7 0x2e4130896b0d82 0x9824b5c0570d8a))) (q (q (w 0x15c4b58081014e 0x2e429b826092d7 0x1fb436083190bbe 0x1b1402b896b0d52) (w 0xf5202bc6df10be 0x12642f885378b7e 0x1b34134826310bf 0x79c0fb80eb020a)) (q (w 0x124c12c820d03c6 0x1b142fd857f121a 0xf1c40e490d8932 0x25b614183e892d7) (w 0x243604380811219 0x17c4241815112a9 0x9a413384990bf6 0x130448686a90376))))) (q (q (q (q (w 0xc64362415180ae 0x79c08181f68907 0xe74362490d83c6 0x123420b83e492ab) (w 0x42c14381e7117e 0x137421689170d9a 0xcbc0468493096e 0xc9c296835104ce)) (q (w 0x1e2447d86410472 0x1aa413184990be2 0x59c11648bf8fda 0xae612c809f0572) (w 0x22fc37182490fd2 0x15bc3c4875f11f6 0x17ec2f885ef0afe 0x1b5433087ed0932))) (q (q (w 0x243245fc4c104c6 0x244365490d9212 0x1aa40dd84990436 0x2f41038205121a) (w 0x1b04249834d017e 0x9844aa86c9117e 0xaf2365c05702a2 0x1b2c320838f0906)) (q (w 0x255436488bf0d82 0x15e02b815104c2 0x81404583af0015 0x12dc27986d7017a) (w 0xaf61d5800a82a3 0x1b1418c80310716 0x1372365c2610dae 0xbd400582dd087a)))) (q (q (q (w 0x243620982b70566 0x86c198834904b1 0x26e13182670136 0xc02082871219) (w 0x22340f88691119e 0x1b8c124809b0d52 0x5441b082050412 0x98c36b8641017a)) (q (w 0x1a4408580028137 0x223405381f103ce 0x1d402441518472 0x264439889d025a) (w 0x86404f85530a3e 0x97441a84b30776 0x1d7c2f485b104b2 0x1e242bf856f0a32))) (q (q (w 0x99c19585a90b3e 0x98c00086d50cc2 0x1d60dd824904d2 0xcae04d81510d52) (w 0x1fd2198c40d0da1 0x171244ec26904c6 0x242c36247558eaa 0x12a42f4432b8656)) (q (w 0x512467c26904ce 0x66c3488149093e 0x20fc12e8115025a 0x136c27986e30492) (w 0x1d2c020820d119e 0x15bc2988519016a 0x16a42cf80eb0afe 0x99c04c832f0fa6)))))) (q (q (q (q (q (w 0x1aa4096c1bb04c6 0x26c195835102a2 0x1b6c36586c104c2 0x2a04dc34d00ae) (w 0x5161e0839f05be 0x99c04c86dd0e95 0x2f411c86a904c6 0x5120a8c20d040a)) (q (w 0x1b5c1c484df01a6 0x1b120a2c15109f2 0x136c1c2800b0732 0x5440a280bd0412) (w 0x1b0404d86c909f2 0x1b6c1a686d70d96 0x1fea04dc26100ae 0xeac362414589f2))) (q (q (w 0x1f1c0a8c3910016 0x1c34842098dae 0x1b14053895d0e7e 0x54636b81508657) (w 0x1a44001843d0579 0x1b5c362832b03e2 0x137410481450d92 0x2f4244823902a2)) (q (w 0xd3404d85fd040e 0x26e13080570db6 0x520a2c5190b89 0xf220a8c6d70756) (w 0x124426e843d0f36 0x23ea103c089010e 0x1b0432083b50f16 0xe141c583910d92)))) (q (q (q (w 0x81c104c26306a2 0x1dd4060415182a2 0x544362420783a2 0x7c40d4869082a3) (w 0x97410d86a903c6 0x139c30e857f04b2 0xcae0f88690857b 0x2e432082490579)) (q (w 0x21e37180870102 0x21a15ec38b0f89 0x21e0a884a9096e 0x23ea0a8c40d0941) (w 0x92412c85770f12 0x19041ce890b0d92 0xaf436080b904c6 0x1b5c1a082fb002a))) (q (q (w 0x1b1410680890102 0x1b6c1a6809b010e 0x244103408180ae 0xcea043c1bb0452) (w 0x255c3e2409b85c2 0x26c19c42078632 0x242410386c48137 0x1b241b380870d52)) (q (w 0x21e05b86df0c82 0x21c13085df0ec5 0x2e4241834d0102 0x21e040834d010e) (w 0x1ca05bc7891189 0x1a4432080b3014e 0x1b7c44681f10446 0x88c3204073841a))))) (q (q (q (q (w 0x1aa403982610172 0x17a426481b90376 0x1b7c13482670956 0x242c3ee860d0b3e) (w 0x1b04364835f118a 0x1f3a039c6c50dbe 0x1b6a059c299081a 0x204043805700e6)) (q (w 0x21e27b84a080e7 0x81e25587770b6d 0xfba130c4130941 0x99422587571072) (w 0x92427242bd84d2 0xfbc2e686190907 0x99442a86d10896 0x167e36f84ab04d2))) (q (q (w 0x9722d4c4070941 0x177e48f85c50afe 0xf1c16282990d89 0x6a40a8849f0bbe) (w 0x1aa436881f10d22 0x167c1248603057a 0x1b6c04086df0956 0x6a4461405780ae)) (q (w 0x247c3f889068103 0xe6c36242bd8d22 0x15e03980570dc6 0xaf2039c3190fad) (w 0xaf620983310832 0x242a198c2e30889 0x15bc30c811b111e 0x1a4448385d10b9a)))) (q (q (q (w 0x167e20686d10832 0x1b24096835100e9 0x25fa03ac4a109f2 0x1b2412489750b5e) (w 0x4b608d890b073a 0x4b609680730d81 0x99c0dd82071215 0x1dbc354420784d2)) (q (w 0x4b60968691040e 0x112c12488bb07dd 0x1284103c4f30dc6 0x81a2efc26904ca) (w 0x1b7a103c26904ca 0x167c02b812d0bbe 0xbdc18f8010825b 0xdc15a87cf0682))) (q (q (w 0xa8424583408bbf 0x18362ef84008bfb 0x4b436882a10bfa 0x4b602b86d70b3e) (w 0x12822cfc1e10569 0xf6e3ad881307b6 0x17442fec56f1019 0x1b7614183e08d97)) (q (w 0x74239fc24909d1 0x4b4362475b811a 0x1dbe18c8910825b 0x1b141d9812d1195) (w 0x1d7c2db890a8eeb 0x1b7c24c86c50bde 0x1e7a3bbc12d0db6 0x12a425b86e30ee6))))))) (q (q (q (q (q (q (w 0x23e4360478b8db6 0x1f4e1a8838f076a 0xeac4a482e30021 0x1aa406387ed0d82) (w 0x1f4c3e384db09ae 0x136a063c34d0dae 0xeac10280110412 0x1b5c1a680c7017a)) (q (w 0x1dd43bb878b001a 0x1b1402b812d0db6 0x2f621e852480af 0x1b5433082b904b9) (w 0x10b405e40c78492 0x15c4aa86c8817b 0x4b6141833e80af 0x1b443488959120d))) (q (q (w 0x82618e8338840b 0xae636b80111249 0x81620484170409 0x24ba292c17b088d) (w 0x92412b4661863a 0x1dae0dd876a8dab 0x17bc10688cf09b9 0x1b3e0dd84970d9e)) (q (w 0x7ca3bac22110b5 0x103c25347778252 0x255400186c88f17 0x17242df889d0d52) (w 0x1a4436886cd120e 0x1f1e20c840d0826 0x12823e9c1a908e5 0x21a436447c78f8e)))) (q (q (q (w 0x87426547dd92aa 0x204e10e81ce8ff7 0x146a42dc1c903e5 0x24bc19b808d06a2) (w 0x1f7436083190506 0x1b144aa86c9043a 0xae61d182b88a37 0xcdc0ef83e905ce)) (q (w 0xc6414183a9125e 0xd7c3ea88c4911b 0x1aa23eac88d0d82 0x13f436487d50a36) (w 0x255426086c5094e 0x9f415c451b8f8e 0x1d4c1a883370573 0x1f7436083190752))) (q (q (w 0x10bc26084fd043a 0x1b243e3851b0d9a 0xcaa3a9c6c512aa 0x146c3a986a9000e) (w 0x1f1c4aa86c9094e 0x1e26082bd0d8a 0xfcc36080b70b91 0x1a4400b811b111a)) (q (w 0x13f4134826503e2 0x1b2436282bd094e 0x2de3e389550982 0x15415b83a90571) (w 0xc043ee81f30d82 0x129c27e83070c4e 0x1b2400386c5057a 0x1aa43e389550982))))) (q (q (q (q (w 0x5a05bc6d1016e 0x1a440f982c5078e 0xa6415a8055009a 0x189c15e84a7016e) (w 0x13040038301060e 0x1e36289550d92 0xf1c42285df0589 0x1b5c0f88691002e)) (q (w 0x1b1414c89550d92 0x15bc4bb4017881a 0x99618c879a816f 0x5c35480750d82) (w 0x10343e384f30dc6 0x1c36f86c510aa 0xa6430682c4802f 0x81c3684075881a))) (q (q (w 0x1f1c00386df002e 0x5e3be84e8800f 0xeea103c3c700e9 0x2341a880b51016) (w 0x1e4449782b9866e 0x17e414183190a62 0x81436086c50bf6 0x255436487eb0932)) (q (w 0x19215ec0070db6 0x137405e843f01a2 0x22fc06386e3096e 0x190411c80cd0192) (w 0x23ec1a886a9011a 0x1b0429687ed065e 0x1b7c02b826304ce 0x17ec2b7857f057a)))) (q (q (q (w 0x17bc3af85f10f12 0x1b6c4aa86c90932 0xae419d4057800e 0x1e4402b82830632) (w 0x1b142fd85f90a62 0x25543648499040a 0x12202bc0070db6 0x14ec05a851f10c6)) (q (w 0x1b3c354800301f6 0x10cc2168001011a 0x17ec29888ed122e 0x16fc1ea85f90f22) (w 0x255436484990be2 0x15c366826304d2 0x1b12000c0070db6 0x221a032c0010f8a))) (q (q (w 0x23ec35486410472 0x403286c10fda 0x1e244768917085a 0x17c42df83d501d6) (w 0x9a44aa86c90932 0x1b6c02b86cd04c6 0x17e43c887e7000e 0x1b6c4aa86c90932)) (q (w 0xa0c1574001800e 0x15e14e83fc800f 0xf82032c283114d 0x2f624583e5129e) (w 0x1292063c1a904ad 0xe0419b40cd89e6 0x9a60ba810c840b 0x96215cc23903cd)))))) (q (q (q (q (q (w 0x14415842bd843a 0xfce12888948657 0x146e15080670f41 0x43228fc19308c5) (w 0x10bc25a452d8066 0x5841198966896b 0xc7405285108bbf 0xc2c18780108a23)) (q (w 0x20c0ec81c68c1b 0x76631481d0838f 0x189e2558229100d 0x19b2314c37f0a65) (w 0x37c40946cd875a 0x6a447446cf81b6 0x247442484c48ea7 0xfc23bec675085e))) (q (q (w 0x10bc48e47a18896 0x24f405a46758cea 0x1f5602087c78932 0x3623eec4ab0d15) (w 0x3660058011002a 0x24ba3f5c5470ea5 0x122c40e47ed8632 0x37c06e880c900f)) (q (w 0x1372405c5fb0ade 0xd442168813841a 0xc1c1dd84750c0e 0x12c28d4849835a) (w 0x7c43a986588a37 0x151c2f7849d0d06 0x251a3a9c56b0e9a 0x1d4c4064887878e)))) (q (q (q (w 0x1b3434580df01ba 0x15ac2e687a08ea7 0x38406f80dd101a 0x1a0c405849481c3) (w 0x1d4c070867910aa 0x2152070c6cd0d16 0x22ec1f8467983e2 0x1d4e1d684fc8d9b)) (q (w 0x150a3d0c415094d 0x1f4436746638cc6 0x1972405c0e10cba 0x362446c0e10d9e) (w 0x36633e838d06f6 0xf8233ec5771009 0x1f04452488f85be 0x1efc0e948958d06))) (q (q (w 0x5ec222489d8932 0xd7448d417b85d2 0x36c06f889c888b 0x197244ec0e10cba) (w 0x1d3a452c0e1114a 0x1e642b348bb811a 0x36c06f80dd101a 0x73a3ccc0e10cba)) (q (w 0x1f743be48bf8f82 0x36434384130752 0xce431c8351071e 0x38432e808d0122) (w 0x1df60e9866d0632 0x1f7609480e103e5 0x37c3ee877d094d 0x36e070865d01b6))))) (q (q (q (q (w 0x36c3bec7eb0abd 0x1f761a0866c81b7 0x86c3d283ad0d15 0x1f7414980d90c72) (w 0x197406f80dd00ca 0x366336831901c2 0xe3c3e2808d0f31 0x1a1c3d2821b0c72)) (q (w 0x37441f85671016 0x19b4070865d01be 0x170c06c867481bf 0x13cc34386cf0abe) (w 0x197425080df0d16 0x36c32c841901c2 0x36e446868681b3 0x19c206fc35f0a29))) (q (q (w 0x13cc27b86870b4e 0x128441f80990d16 0x19a4070865d01ba 0x10642ac874d01b2) (w 0x19a206ec77d0cb2 0x36606e80d9114a 0x225206ec38f0f89 0x1456070865d01b2)) (q (w 0x169e33683190cd2 0x146431c87cb01b5 0x22742fd808d0122 0x36434185a70932) (w 0x145433480e10cba 0x36e174852481b3 0x174a045c4b70115 0x69443e40e1883a)))) (q (q (q (w 0x6d40a981b685d3 0x22e279808a836b 0x1d0a0dbc2d30871 0x13c342443986d2) (w 0x3cc3e145158d46 0xb8417280ca8a4b 0xd4c1ae82be8197 0xb961e287f485c3)) (q (w 0x23e06c808f0a19 0x169e26f817b019d 0x73c0c181fb1041 0x152428c88350266) (w 0x36408d81bb0ade 0x4cc0b381ce8ba7 0x6ec2a485190ba6 0x1ea409945d38236))) (q (q (w 0x238408d8933031e 0xf54012850c8c73 0x150c3e885bf03a6 0x3cc1e280010376) (w 0x740e9465981b2 0x40dd85190ba6 0x171423383d2803b 0x4d4099801d803a)) (q (w 0xf1408d85530cb2 0x107c07981bb0c72 0x722e9c0d911c2 0x4d409988e1083e) (w 0x74a00ec3c50236 0x5141ea413581f2 0x7f40f7463983a6 0x20cc1f841ef83f6)))))))) (q (q (q (q (q (q (q (w 0x6160c2818303fb 0x2d232cc71b12a1 0xf4232ec0d91206 0x2b44c546698862) (w 0x19c622d84028cdb 0x171a33ac4eb0921 0x16fc2f64683905a 0x126c2fd85f10a32)) (q (w 0xb6421987b48937 0x17b606c83d507a6 0x95a195c2850655 0x1d22343c60f0afe) (w 0x364281468b837a 0x1b3e06c881e8a07 0x21b2287c0d90a1d 0x364286474381b2))) (q (q (w 0x154e06c85528a1b 0x21d22aac0d90aa9 0x364285474981b2 0x1df606c893a8a17) (w 0x68a3ccc0d90f69 0x36411641a381b2 0x1ea606c8944845b 0x7623dac0d91041)) (q (w 0x14fc08f40d981b2 0x25ac37e41d98a1a 0x1024443453f8df6 0x1fae04c88528fbb) (w 0x140e02485030a39 0x14760e9813501e6 0x3f607e850d0a75 0x222c28e8131003e)))) (q (q (q (w 0x442ec41318132 0x147638780150016 0x68a3fac50f057d 0x68e12c825f0486) (w 0x1912405c0f303a5 0x21c240fc0990122 0x8c07e482181ca 0x138a07ec1cf03a2)) (q (w 0x20b62f7875f08a2 0x56e0a9815b0479 0x20ce09182a10801 0x185a436c21b126d) (w 0x46c2728133104e 0x1362438c4ab0896 0x15a43ac4250856 0x20d243ec429084e))) (q (q (w 0x12ac3ab48878236 0x10a421286dc911b 0x1fe622587f88dbb 0x3ac44ac41307c5) (w 0x227621484250266 0x4da452c4370f31 0x5bc2e948c38236 0x6ec44381cf049a)) (q (w 0x15043f7874d0fa2 0x3cc2a185bf07a6 0x1d541e94543878a 0x150e2a181328eab) (w 0x4da462c0910ca1 0xc35c4047808e 0x1ccc4b48650826f 0xf8c29683e09197))))) (q (q (q (q (w 0x14b6214842502ae 0x1fa2467c20d03cd 0x15bc44d48e98492 0x81244dc5fb0bde) (w 0x87446548ed8632 0x1094215820d0436 0x9241d687369197 0x240e01180fa91f3)) (q (w 0x241e0b5816f07a5 0x1552484c3ad0e01 0x95a485c20f0432 0x3cc2a1490d8f2e) (w 0x1fa439745438236 0x247647c8700922f 0x3ec29cc5390e91 0x12b41ac84c481f7))) (q (q (w 0x1fa2492c93f123f 0xf41a049378336 0x24f622787989277 0x2516214842507c5) (w 0x21f61ff887d024d 0x3cc46887f10ba5 0x574213887c8fe3 0x8543f8415d8852)) (q (w 0x85621786ab044e 0x15e4413889d0005 0xa355c1a904ba 0x7c40eb86a1128a) (w 0xc6424884f90e1e 0x129c214842b0e02 0x231442947f18942 0x57c0e382490f96)))) (q (q (q (w 0xc6424888cb0372 0x129c214842b0e02 0x1fc435c84f30e6e 0x46c35541c78942) (w 0x210c39281f10d42 0x10a421384f90e1e 0x13cc39b8249094e 0xd443a247f18942)) (q (w 0x6ec429820d09ba 0x9243f886b90132 0x13cc39b84250856 0x13e438781c70de2) (w 0x221c07e41c78942 0x8743ba85c70376 0x187428c856f0956 0x92444686150ea2))) (q (q (w 0xffc08a883e81fb 0x1a823f8c429084e 0x1c3c25381f10006 0x21f625083cb09ee) (w 0x1d3444ec5730f69 0x12bc2ba80f901ee 0x23e442b82590b66 0x1ae410e81bb0e02)) (q (w 0x1b5c20d842f10fa 0x187c39281c70e66 0x1aaa2d9c429084e 0x7c4350811b123a) (w 0x109c30f8725094e 0x128427b870f0852 0x21a436e86f08d57 0x16cc38d86ab0d72)))))) (q (q (q (q (q (w 0x71c39984f70e1e 0x6a43fc45b38942 0x57435082490e4a 0x129c0e3873303e2) (w 0x1c92355c5b30e6e 0x15bc3f886dd81fa 0x1ae410e85c70c1e 0x1cdc25586d70d56)) (q (w 0x1aae0e387330b66 0x92439281a910e1 0x1ccc0f8815d0d42 0x16cc39b84a7038e) (w 0x1aac38d894501d6 0x4ec1ff86dc82bb 0x25140ae86b90a5a 0x16cc39b86ab0e36))) (q (q (w 0x109c0e38733094e 0x1d5a0aec6d70852 0x18642e3846f04aa 0x1fbc2e687510bb6) (w 0x12ac225842f0b92 0x57420c86a0838f 0x1c6c33381368853 0x104c21484f30e66)) (q (w 0x1ae209bc4a502ba 0x129638d80030a86 0xed41a8886109b9 0x4dc25287368a5b) (w 0x1c9420984290352 0x1e6209bc15d081a 0x1c3a218c4330862 0x2352252c1370ffa)))) (q (q (q (w 0x83412f85750fde 0x1c3c0d484f910ea 0x129439b8429026e 0x16ce0e388d4826f) (w 0x10a439281370e66 0x57420684a50e6e 0x4de0ae84130e36 0x1cda214c40d02b9)) (q (w 0x3cc0e744a59212 0xe3c3f586f08d57 0x1ae411e82490376 0x12940af815703e2) (w 0x834215842509ae 0x57409b849f10ea 0x103446a872482af 0x129412f85750fde))) (q (q (w 0x4dc24f8875041a 0x55c35081a902ba 0x57e209871a82af 0x1ae20abc15d02ae) (w 0x103c0f8872501fa 0x129409b815d0dae 0x129209bc1570e66 0x1a840ab87330b66)) (q (w 0x57c2148725026e 0x2543da413782ba 0x57607583e682af 0x20c20afc245113d) (w 0x2042fd44298352 0x1cbc3508081893a 0x155446944a5826e 0x1b760d484748daf))))) (q (q (q (q (w 0x129439b839b0e01 0xd44409471b8e1e 0x1094215852c8e4b 0x17e43c885fb0afe) (w 0x4dc397871b093a 0x10ac28084f08a5b 0xecc2528737084e 0x14b412081370e36)) (q (w 0x12742fd857f04ba 0x1e62213c1370e5e 0x6a421344a58606 0x4dc48b44278d42) (w 0x226a280c70111f2 0x112c285853d023e 0x17bc3af84e90fca 0x109c094841b0932))) (q (q (w 0x6840d281370e5e 0x1c041cd873711f2 0x202220dc70f0a02 0x5a423644278956) (w 0x1c9412c450188e6 0x106c212842b076a 0x17ec2bf891d0e66 0x1cbc24e85f90f22)) (q (w 0xaf435c4425826e 0xd441b3865111ae 0x24744bf83b50de2 0x17e42bf87910e02) (w 0x109420d849d0bf6 0x1e6209bc1370e5e 0x4c405a441b8342 0x47c285853c8263)))) (q (q (q (w 0x92c1228552823f 0x10ae23b83f0884b 0x4ae12b812b1069 0xfc2285c4450f31) (w 0xac20c3c187031e 0x1e241d8452d8602 0x44c0a443b18a32 0x155c07785528a7b)) (q (w 0x1a8629080488ca3 0x141235cc4af098d 0x752378c41d0846 0x100a380c21901ee) (w 0x84c35c470f92f2 0x1c960d488e68e37 0x11b22f4c1ff0bd1 0x752179c2ef05e6))) (q (q (w 0x13a2397c0ed0432 0x19c01f473388a6 0xb6616c84748e6f 0xb61f3802d04d1) (w 0x9a646982d9057d 0x896076822503a9 0x8ca0b0c13702c1 0x4dc1174233826e)) (q (w 0xb6609b8822845f 0x2a118c1370461 0x4dc0b8400b826e 0x4609b801082e3) (w 0x256a00ac1370029 0x4dc03a47f1826e 0x81e09b820680eb 0x177a306c1370c19))))))) (q (q (q (q (q (q (w 0x4dc41045df826e 0x6fe0df85e8826f 0x178a07fc16d01fd 0x91c2a9416d8016) (w 0xc3c18589708bd3 0x54008816c9027 0x1806139860082db 0x208600580150b29)) (q (w 0x73a411c25302c1 0x8642a9486188f6 0x88c31e4871841e 0x21f604c86b090eb) (w 0xf52264c8610991 0x2e42d548c5878a 0x1de03580768173 0x32402d80bb02c1))) (q (q (w 0x14b205dc233019e 0x14b605a83b90082 0x73a12dc93304b5 0x2082465c21901ee) (w 0xd8432b48218022 0x91c0d087e891ab 0x23e604b850e8fd3 0x2022484c45309c9)) (q (w 0x115c12b48098962 0x2476229846e922f 0x12542f7875f0905 0x251642883fe9267) (w 0x19224a4c0930ca5 0x220c239494f8126 0x1de627987789107 0x171a080c101112d)))) (q (q (q (w 0x12fc1f947678ece 0x10fc0b043f382c2 0x8be11783f2897f 0x179a1f9c2e3088d) (w 0x115c48e48978afe 0x25460b2846e88af 0x2556227811d07e1 0x11ba21ac4351149)) (q (w 0xd2452c47505e2 0x68412e403580c2 0x255e20c84a080c3 0x92c48b495989ee) (w 0x7d60e481f4922f 0xa8a4adc1a11239 0xa8e15982b705ea 0x139412b84670a09))) (q (q (w 0x14643af85770c1e 0x25760e885590fa2 0xdac43687830ff5 0x25ae228879890db) (w 0xd661b483590f31 0xeea1e6c3cd065d 0x3940a34975860e 0x20e4420414781c6)) (q (w 0x25de18384729073 0x1f24bcc1ad04b9 0x1e544bc406d80da 0x114c4594795860e) (w 0x20de0d6883692f7 0x1e722f4c2430bd1 0x14643a5443f887e 0x243e487846c8f3b))))) (q (q (q (q (w 0xcb24bec7ef0039 0x15244be498386ba 0x3cc1e985c50b7a 0xbfc27845bd878a) (w 0x42c1f244f1896e 0x173400e4287850e 0x25f6079856b0a8e 0x4424a2c9450801)) (q (w 0x9fc4174987805e 0x1e8e3d18898905f 0x137244cc0050219 0x208a4c5c4b906fa) (w 0xe2427a425184a2 0x1186230854e8713 0x21c227ac74711a1 0x114c4b547478a1a))) (q (q (w 0x12fe25d84be9047 0x135e21e839109ad 0x17f216ac2d501c1 0x13a4366861d08fe) (w 0x35e06b807c8bfb 0x8cc26d84bf09bd 0x11862788460897f 0x21c2101c2030479)) (q (w 0x113449e423d8342 0xc4402e82ea8d9b 0x24f621e827f0722 0xc923d1c7a310a5) (w 0x742044c089069e 0xc960dd8249121a 0x1b3a1a7c2d70f51 0x98c13d426784ce)))) (q (q (q (w 0x10d620e843484f7 0x1b32218c41d0861 0x4740c246cd883e 0x76079801c830b) (w 0x17b2134c26304d1 0x5dc19845ed924e 0x1374247833d07be 0x7a41c781e30912)) (q (w 0x1eea19ec2390156 0x239c13443df83e2 0x122627c815084d3 0x11ca247c44b0bf9) (w 0x104c39042d585aa 0x1fbc2a3801c88e7 0x121624284dc803b 0x74a2a3c16b0459))) (q (q (w 0x1e8c12c45fd81e2 0xa7409288448d9f 0x18ee049863a8f47 0x1596183856512f1) (w 0x46c3d4c42b0ead 0x115405b85728f77 0x6842aa40b78492 0x2c138490d834a)) (q (w 0x154a493c011002a 0x3624b5c42512f6 0x36638081d501f2 0xee2380c4f90941) (w 0xc743e548839106 0xbc19f497b8146 0x96411e825c932b 0xf1c204881c847b)))))) (q (q (q (q (q (w 0x26760bb81129337 0x26861bc838b0c85 0x147c0a9c1530a79 0x2d40cd85708a7b) (w 0x694212457184be 0xf1c08383f69347 0x36643880d8934b 0x269e108821f0aa5)) (q (w 0x268e12c89a304bd 0x9724d4c02107a9 0x12c39b49ab833e 0x1cde0de81d08097) (w 0x26b61418313056d 0x97a4d7c0a30bc5 0x26c610c81d502ca 0xc9610c81a50649))) (q (q (w 0xb34008801504d5 0x9b2144c28b0512 0x9f418e831b059a 0xce414a829d050a) (w 0xa2e20682b5056e 0x100440d80e504dd 0xac153848b063a 0x10341458339067e)) (q (w 0x26ce0f988548517 0x26d61bc838b02d9 0x20d205dc0d10175 0x1e208bc24f022e) (w 0xbe4008407980ce 0x3cc1e942db85b6 0x26e6075899a936f 0xcda2e9c7ef0ba5)))) (q (q (q (w 0x26f61bc89bb8636 0x6ec2de810f0d55 0x5160a281d4821f 0x9ba1edc38107b5) (w 0x244436146ab859a 0x68e4d381a2937f 0x9724e0c3650775 0x68c0cec247033a)) (q (w 0x270e0d486068347 0x97c12c81a50bd1 0x270618289c0938b 0x34448c88b10b29) (w 0x237e02288de9163 0x271e188830d12e1 0xee41da835711a5 0x269c12380609393))) (q (q (w 0x272e2ab8061938a 0xc3403649cd9382 0x141c07c89a880db 0x7c01083d69353) (w 0x2746005826e939f 0x53c0d082d512b5 0x1cac2de8720829f 0x16f612486a685ab)) (q (w 0x100238cc9b70e31 0xa4adc2990822 0x1f3424b49b7909e 0x148e291832c93a7) (w 0x25724eac40d07f9 0x132a4aec4ab0376 0x275e2bb842f0ea2 0x205a4ecc42f08dd))))) (q (q (q (q (w 0x205e113885d01ee 0xffc1fe803d024d 0x11c644b8470807b 0x124242ec8e51281) (w 0x25024edc0e701d2 0x23bc41a49dd8b7e 0x277e22884e891df 0x25c05a80210665)) (q (w 0x16c43c485bb0a62 0x23642c1874893c3 0x1df62da877c93c7 0x137c26e84b709fd) (w 0xf94015814893cb 0x101c1fe402b820e 0x8413349e7878e 0x27a605a8333065a))) (q (q (w 0x21ea3b9c773013d 0x1e363c6860911ca 0x10ee2aa85d50875 0xf922eac30511b5) (w 0x87445f48db880e 0x3940748400917f 0x5b2472c66f0532 0x1d224f5c3a90746)) (q (w 0xbcc0b282910b02 0xfca2f9c8d10be6 0x5541f283e30efe 0x11821f9c0e901c6) (w 0xc644ed49ed89e6 0x88c36949ef896e 0xcfc1a884ca93e3 0xb321e7c273079e)))) (q (q (q (w 0x10f41f349f38756 0x27d607480e304fe 0x27ce1a0831f13e5 0x111c07480e30c25) (w 0x3a4071815507c6 0x1dbc14989f28c27 0x3c00980090b5a 0x19427f86c293e7)) (q (w 0x27cc16683790972 0x16b41d9876f13de 0x1b0e00780130012 0x4c00483a50b59) (w 0x161421849ef801e 0x16fc33f86650be6 0x17842fc87910be2 0x61c25984b10bee))) (q (q (w 0x138c23b83ef1082 0x17bc22587ef0ebe 0x23e44c144b3892a 0xa442c085910b2e) (w 0x19dc4fa82cd05da 0x11e425883ef0966 0x19fc33284e308ee 0x1d7c3f785f10f12)) (q (w 0x27bc22584950bde 0xae432f44b38d1a 0x39c04680990c76 0x843e342b981c6) (w 0xb341ae82ed04f6 0xc5418f832d065e 0x19fc1e589f513b6 0x16b424a85f10f12)))))))))) (w 0x12dc00780130012 0x4e38966 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,125356473065513),(3,1044961021927227590),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,572017632325795902),(14,15681592505930850148393),(21,70126147164344535259332741),(22,71335072983970160288530573),(24,120960574963845),(26,59243748473242993550229637),(30,8781695141208057561256),(35,1333091880732508177),(37,891805646093164679),(43,1071984270166999175),(44,210015244755054),(48,222122824515613),(50,125908847091925),(54,932341890627543176),(57,14430150791),(58,1121523315976626344),(59,6494042131851214160008),(60,7674566190327542120583),(64,8523817001),(67,140204444549345),(68,117661972979867),(69,1148557009912176828),(71,222655534047253),(77,117112082899092),(79,1720545490481061935),(88,235851754414109),(89,1121523315238346888),(91,69825900986415),(92,9371653139807094210686),(93,76472675441733133644497041),(94,70126147096801536703266948),(97,1148545463832297679),(98,227806659927749087301724176396),(99,175926021685289),(101,7564052382712339865754),(102,140204713124024),(107,68009751991577410062631048),(108,1000348642941862232041174974484),(109,16913375373),(110,1139528917520195732),(111,4612122914324513988628),(112,307042076661112988414421516332),(125,262460819671553603842240454660),(126,572025879065542709),(127,10773389486384832880644),(128,9335097462319832473769),(134,810742502202318980),(135,762648444787428043440544718889),(136,1026919682362613892),(137,1026919682631049348),(139,1396185707030372393),(143,32040297616812779986288679),(147,95668787273862),(149,96725502829752199701405733),(150,125908847075476),(152,51180957122878039484633643900955951120),(154,11363649242107861958661),(155,1040433780048076967),(156,216195324518236168),(162,1607818055877165076),(163,1044936280432255139),(167,7464241208394552344761579363385391),(168,17181909223),(169,4706083583113257596556229586518148),(171,32038969451243321323520021),(173,103915929854108),(174,1062975421309026341),(175,210015244632123),(176,102266259734690),(182,981897982156111924),(184,77380587498732848208527522),(189,15906668685),(194,1612459097813557295),(195,1612345298024652847),(196,170427658133519),(198,120960574922900),(200,128452426897000134244352014),(202,1121523314164293729),(206,21475221545),(209,1819630178432000029),(211,175925887311889),(218,11879645328),(219,14021128846212858519629),(223,1860040527677202491),(227,1616862093603823717),(230,227799103071384261606796066828),(236,3763433053903607095300),(240,139654017458350),(242,1531292598487629853),(247,170428396429350),(250,16644513845),(254,13209264933140576059430),(257,860291444757594268),(258,1139534415078768836),(259,1121523316177952936),(260,120960574455955),(266,563006585048571945),(274,11363433064927097757716),(278,307041168527758110209454997532),(279,9408654724793481052317),(280,1139514621721690274),(281,1139514621251829917),(283,1144052860529213664),(285,1878034033519509524),(286,1819630178432172085),(287,193521496367153),(296,140200551743650),(301,108210667235642776366841903),(304,17181909221),(306,15503909077),(307,3911092595229719101444),(308,123324010841229073163264048),(309,887298196832829572),(310,896305396087570564),(311,950348591616016516),(312,124804368744580),(316,1459212463857246212),(317,32040223973969267557703684),(323,1044961022799421573),(324,1031444175731146949),(325,9187519001181854236820),(326,8560316187478465282246),(328,21878128711),(337,8560325195776425787526),(338,140202364027084),(340,8120967260),(348,139099160354837),(350,175930249560117),(351,15053020595190753755202),(353,923326993851793540),(354,8560329705973257404550),(355,932334193106534532),(357,986377388634980484),(358,119860593524899),(362,76775276074692850508800041),(364,9298203974172413624516),(365,1076480171736342663),(368,123314344747336099095494722),(370,13134545706772720951337),(372,8389361709),(377,202317387915335),(402,69822545502228),(405,959381083127947397),(408,130307430326444),(414,1139527816062607517),(420,2793793),(423,6241689621),(428,2535563671855448907461402672087084),(452,1148557008301424797),(472,15976758422209103831069),(484,15436906723),(486,102762421355449467036540948),(487,940898810617582739228304310309),(493,77380587629359780612186260),(495,16711590057),(505,1148554809748267171),(507,8560320698775009263749),(508,69827377725500),(509,141304157438079),(525,262470492037476332793191866412),(530,1819524075560099884),(531,210015244755047),(532,21475876905),(533,1612356293946564646),(536,32946955232168386186657838),(538,37782953658532082238308398),(540,14021056788617746849869),(541,307042076882518952194490089516),(543,9445881522747860287661),(545,138554371768524),(546,193520556744781),(547,138554371571884),(555,14094969866804146307119),(559,139654017630414),(560,9445881522747927412910),(561,139654017433774),(568,1445715960773869616),(569,1144051210187161700),(577,210015244730478),(578,1139540463332327612),(580,139104932913377),(583,69825901084710),(589,4464598510126361813012),(594,2150175605558518084890695901233196),(601,76776124332183516254838869),(602,563016480653590596),(607,77380587539282836839481501),(612,114859316620739711664037924),(615,815249400095285269),(616,66526963794000),(619,9445872513899338244253),(625,5132016655530057046710628928626708),(632,1153061709319626942),(634,4058770141607484588068),(640,202317522141229),(641,297259566712823812),(642,1711436586065690677),(643,153935184723973),(644,15790975927630359339028),(645,58488181990141857073435361137167548460),(646,27179630596),(647,27448066052),(648,117110136324243),(649,15385147558008749203476),(650,9150242661430939549736),(651,13209309965288424849455),(652,3547445),(653,1040449722765156487),(654,1008926177124515936),(655,139654017433777),(656,3350793),(657,102770058275970783923052564),(658,544991083806138388),(661,3449113),(662,12987768944651993358356),(663,3514649),(664,3547417),(665,120960574963917),(666,3514653),(667,1878056576527925284),(668,1319612968828518444),(670,345766600184131144211914600390511276654724),(671,8560253137630484283492),(673,4685936921012739637289),(674,2892073),(675,307041168527758110209454940188),(676,3547433),(677,117112082825309),(678,14352044320389790793794),(679,1153061709319880894),(680,14499618272979467206722),(681,1819512527466643500),(682,1842030525603495980),(683,14942340130748496445506),(685,1391667813751791654),(686,1391681011582730300),(689,14056905428455328612372),(690,53332488470545),(692,3137847),(695,3547447),(696,792366258510066849786397949972),(697,170431214927919),(703,3547457),(704,3252551),(705,208915598639163),(706,13209454080476299665487),(707,3318085),(708,1837514832556367876),(710,3318087),(711,3318097),(713,3318109),(714,756685010740740136),(715,14610298737421724516418),(716,1026900988382969956),(717,954843394345042004),(718,127557241979016),(719,9372022477312031572104),(720,3407993),(721,37783433354950489835978772),(723,633901773084911518938060529812),(724,140754200355045),(725,1143994578694602878),(726,117657543164036),(729,572025879065829417),(730,1531279404817883141),(731,25636626557),(732,1035908187637710950),(734,139649251532840),(735,3416421),(736,3449189),(737,3481957),(739,1711436586065633340),(741,3449191),(742,3481959),(745,124825391359385098214801449),(746,1657385142790660173),(747,1711436584052023325),(748,1008886589873487968),(751,76473265944715673285705885),(752,3481969),(753,810728206269186100),(756,222108462866476),(757,657604719426961424),(758,7220787912409933663549492291813412),(762,1135033560404377661),(766,11363433067675876753413),(767,1031448572636463213),(768,940903649198728926824843747388),(769,69827377520693),(770,75264413966151874183225470),(771,8120664112),(774,123709689569415),(776,170432825810982),(777,138554036232355),(783,9408961004756541432034),(784,138548934582325),(787,14020097521897922011165),(788,123709354033357),(792,69825901404201),(796,30528992813381748808515604),(801,1117012568181407864),(808,17614319690372888063741565640026431525),(812,1026940575633997924),(814,1261054080252944392),(816,125908376780947),(817,1337628469735735332),(819,68726255165481),(820,1603336999258398788),(822,7859209291242790887558),(824,9408884439712303276198),(826,9482775003198496850098),(828,136904701288617),(830,27917778985),(832,11843372695856515293204),(833,114861087508179586625536036),(834,1116972980930379896),(835,209461126332464),(837,1387155418501308469),(841,562996686222655517),(848,1841994238900903940),(853,65894242622850078675615876),(860,1711436585125773371),(865,1139547059462103137),(867,9445872501804441968788),(869,197370860421158),(870,33551491928950896100589612),(871,571991241563480084),(873,8120680508),(874,175930383761456),(875,262472608100405034161413668908),(876,1035926878865449012),(878,202317387923497),(880,8120680465),(882,98966516506685),(888,208915598762037),(896,139104932921569),(903,115460976102887664131235902),(908,107602810147447198309589033),(909,208915598770235),(914,24696938537),(919,1387137825308483604),(921,210015244238895),(923,1387141674538803220),(927,25636626542),(928,210015244755006),(929,26642759684),(930,4685909894469320687636),(931,3911007014740493189124),(932,1783483730447679532),(933,169330495422517),(934,3383607),(935,120960574455877),(936,3416445),(937,141304157438167),(938,32644723813277031559643172),(939,1720444884832018494),(940,118211795779732),(941,1387190602873348146),(942,1148557009912430812),(943,3383679),(944,3137917),(945,117112082432133),(946,117112082702469),(947,1661896990164557884),(948,1387141674136125469),(949,20669964317),(950,175930249445405),(951,139102651064525),(952,1612349146651205702),(953,1396185711593791535),(954,208915598884909),(955,12416614441),(956,1148557009912299708),(957,572025878663102526),(958,102762605831901251879157780),(959,140204713124072),(960,8264708866752702627936),(961,3121461),(962,118209580613684),(963,968365188880334983),(964,3416405),(965,136904701313193),(966,4612231013362706186300),(967,1044962122311327910),(968,3514721),(969,1603340847750209572),(970,6510067729),(971,2629941),(972,262470492037476332793191841836),(973,15503909074),(974,238049972158517),(975,25636626554),(976,136904567095465),(977,1121523316177625223),(978,69823015305254),(979,69822344200230),(980,115465624213971494951698470),(981,169328347742228),(982,1333156208605265961),(983,210563859578960),(984,1612358492500041798),(985,2891897),(986,3911007013090755969028),(987,139104932864184),(988,1445688469291941908),(989,115465624213971494951698473),(990,968383332164452484),(991,3088693),(992,2531449),(993,66524010545172),(994,120960709206164),(995,8120336392),(996,193520556802127),(997,1139527817807241364),(998,3121529),(999,127557107761288),(1000,3416373),(1001,202317522141225),(1002,9194905620),(1003,14430126215),(1004,270245117452124180),(1005,3579082728199984545812),(1006,130857387729111),(1007,1391679912071176228),(1008,28790497360),(1009,3449209),(1010,25636626491),(1011,23624130657),(1012,991279),(1013,382840057213919282),(1014,125908511531156),(1015,3383655),(1016,8043748802220791185540),(1017,210015244476478),(1018,3911115110478942584836),(1019,15384967400829514850324),(1020,4686036001307274756144),(1021,1711436585126035509),(1022,140204444491960),(1023,4612235510911798231069),(1024,454896551270359060),(1025,7674638264415596716168),(1026,21475328041),(1027,1044961021927252132),(1028,210015244574811),(1029,11363649242107862130708),(1030,170432825540646),(1031,3121473),(1032,563017030140674077),(1033,1144038015041675390),(1034,3726512548007385571366),(1035,4612235513110821486637),(1036,279249567927812104),(1037,1044962122310688903),(1038,1044961022799683748),(1039,116558701961237),(1040,981897982156013608),(1041,314470321581096005162735452204),(1042,563017030140919868),(1043,3449129),(1044,169328817643556),(1045,7563957791726800871560),(1046,207266465661007),(1047,1139538264443338957),(1048,21475876912),(1049,8560329705974398263431),(1050,170428463489062),(1051,202317388062737),(1052,197370860855358),(1053,1333121018595975206),(1054,1711437685778645084),(1055,170432825565222),(1056,210015244574782),(1057,9187550532977523703905),(1058,1121523316177813670),(1059,53332488470588),(1060,111234163051921928396480529),(1061,14430027923),(1062,1387177408264028180),(1063,16711983288),(1064,139654017376430),(1065,279256165802983444),(1066,16711999672),(1067,563017030878871612),(1068,563017030878797872),(1069,12416516149),(1070,544994935452770372),(1071,544991086826258468),(1072,1387176309222187044),(1073,23623114769),(1074,1711436586065633372),(1075,98966516178965),(1076,68725986992181),(1077,1121526065091354820),(1078,4612172453919945277469),(1079,7859128219301800099880),(1080,1819512527668027438),(1081,169330495365156),(1082,756690507694317608),(1083,1121527164602982497),(1084,1333157302144147492),(1085,114861087508179586625601596),(1086,1008905279020638229),(1087,1711436584052219964),(1088,15385147558010427047996),(1089,60479649742896),(1090,486442092244631600),(1091,1396172513494868009),(1092,102770058244436240212721684),(1093,1387155418031472676),(1094,1720444885033345086),(1095,8560320698774741164228),(1096,27717001254),(1097,6509895697),(1098,1121526064957112484),(1099,3023169),(1100,810742502202318983),(1101,207266465169446),(1102,767554864691482106759353827332),(1103,1720444884026376251),(1104,1044962121573073092),(1105,193520556744733),(1106,202317387915312),(1107,120960709206212),(1108,136904701681848),(1109,69827377963070),(1110,1035944471051493460),(1111,125908847075538),(1112,62870636630565721706995752),(1113,69826370846768),(1114,1612349146651205670),(1115,1044962121102721159),(1116,1711437685778513980),(1117,120960573808661),(1118,1747442840008957956),(1119,563016477431971876),(1120,37782843027617681242554409),(1121,1333122117772058632),(1122,1603338098971279396),(1123,15385147566807594008612),(1124,136353871282296),(1125,1387164214124494893),(1126,959382182505652371),(1127,815249400095998013),(1128,1603340847884836900),(1129,15053020599039849799746),(1130,9371648620262064889941),(1131,990910129817165981),(1132,1711543788650594349),(1133,9187519006130528878756),(1134,16846086342),(1135,153934379589637),(1136,1612349146651205673),(1137,16644513833),(1138,15571148963),(1139,24696938544),(1140,8523817008),(1141,118209647976595),(1142,1139534415213011140),(1143,207262103019558),(1144,1126026915805282482),(1145,15054128489496455102530),(1146,169328817643540),(1147,572010485097603134),(1148,224855832674325),(1149,1531277205324726301),(1150,1531305792627163204),(1151,193520556793941),(1152,130307430523052),(1153,10773132750418941878293),(1154,120960574529669),(1155,1603336999258267693),(1156,1720444884831682607),(1157,1842030525804879918),(1158,224857241894961),(1159,60480388079696),(1160,139102516822221),(1161,9408979024651468054648),(1162,136353871921272),(1163,14094753694022032130095),(1164,7674638256169058181253),(1165,193520556802125),(1166,1657394489108856879),(1167,1711436585126027349),(1168,1585335794821406800),(1169,1711437685778587708),(1170,940932357460450251106844975108),(1171,124809201172684),(1172,1139542110049312935),(1173,138552894537852),(1174,208915598762076),(1175,125908377288852),(1176,114861087508179586625798212),(1177,69827176636526),(1178,153937332477957),(1179,11879260222),(1180,544994935452770340),(1181,118211594215559),(1182,1139536613564719249),(1183,1459212464192790532),(1184,1603340847884836932),(1185,25636626539),(1186,9371990951566763212966),(1187,1071984270166999255),(1188,1116978477548609557),(1189,14094897809210108289103),(1190,175930384293947),(1191,1008892084881104917),(1192,1657385143259996197),(1193,1333121018260430853),(1194,196819494387759),(1195,17181909161),(1196,140204444491945),(1197,1040455773166313638),(1198,4686035978764534849556),(1199,119861130412236),(1200,1044962121572974728),(1201,194072326029374),(1202,9335169515514481582200),(1203,1139540462862303419),(1204,9335178530960543547549),(1205,14905541226988002738220),(1206,1062977070777933988),(1207,572010484694761501),(1208,1144034165945630846),(1209,118211728097364),(1210,193520556802065),(1211,1657385142521823249),(1212,21475344401),(1213,139102516387987),(1214,1400676115739484201),(1215,193522435891285),(1216,193522435891229),(1218,69827377766429),(1219,1026919682362613909),(1220,9482774999350541738150),(1221,1139540462795194525),(1222,1010270297291035981310715248688),(1223,118211795656837),(1224,127557107327109),(1225,1711436585126035547),(1226,990909029164556421),(1227,1044949476047986823),(1228,1044948926292172936),(1229,127008962683044),(1230,1067478468093321348),(1231,14430150854),(1232,9335169515514951745656),(1233,1819630179841818684),(1234,8560329707623531487365),(1235,1819512527667970077),(1236,13135342843908778795013),(1237,175926021578769),(1238,8560320698225253294216),(1239,64381941429492603098791988),(1240,1441321209106374676),(1241,136904701280424),(1242,9335047913926496256052),(1243,1121497474432507945),(1244,127008962682917),(1245,120960977641668),(1246,139102919499972),(1247,77380587633862830148198610),(1248,193520556679197),(1249,8120664105),(1250,222122824515644),(1251,1144034166146474110),(1252,15054128489496454905885),(1253,96717976684280812919078941),(1254,871606505633623526136498110493),(1255,1603340847749865477),(1256,65894242622850079749456006),(1257,3121273),(1258,1121527164602958022),(1259,1445724206641414204),(1260,1657393389731881008),(1261,16778936483),(1262,1878060425154437188),(1263,210015244378174),(1264,194069977014277),(1265,119697677108564914904727598),(1266,9335169523762027266236),(1267,1121527164602982598),(1268,841883855432555732500256227348),(1269,1148536116171145268),(1270,9408979025202230313134),(1272,68727597416477),(1274,139103590523043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737533,get4 s2737533 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737533 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a148c29107dd 0xa441e286770572 0x19fc33285970b02 0x1e441dc8303088a) (w 0x12542f787ef0bf2 0x17e43c883b506a6 0xf2c00144e3892a 0xcbc010827b0092)) (q (w 0x17844ed83151092 0x1f1c1a984b70bee 0x14c44f482e10a42 0xae42f887890bf6) (w 0x17e43c884b3088a 0x1134332867f092a 0x1a2c366404989c6 0x155c22789b110e2))) (q (q (w 0x178c33f8665089a 0xae44f483530092 0x1e4422284e3089a 0x15fc29885190f12) (w 0x12542fd85f10bf2 0x3c00980090cfe 0xc29285e28093 0x166420885950572)) (q (w 0x12433d88e50812 0x19ac00780090026 0x4c00486850d86 0x15542c44049801e) (w 0x1ae41af827b86c6 0x17c401287510996 0x12743c68183034a 0x1a1433f86d30c0e)))) (q (q (q (w 0x10bc00780130012 0x197c46780490d12 0x9604680e301ce 0x231c1eb83510e9d) (w 0x3c00980090b36 0xd3c26542b98b7e 0x1d4415c81cb0f1a 0x9404c849d0be2)) (q (w 0x1a140248689085e 0x23400780130012 0x72e1aa8992804b 0x166c15cc7ed0cdd) (w 0x3c00480130132 0x180444042e1811a 0x1d4415c866b06be 0x79c106849d0be2))) (q (q (w 0x9433b82e10cbe 0x3a407180e7011a 0x2434280490d12 0x1312012c00f0026) (w 0xccc23c82730bfe 0x3a4071835f065a 0xb9c032866e8573 0x166c14183e7088e)) (q (w 0x17c43c487510572 0x3a40718155092a 0x2434280490d12 0x19dc012800f0026) (w 0x126c001865e8573 0xae421783cb0b2a 0x1a140248689004a 0xb8600780130012))))) (q (q (q (q (w 0x2d44e788370a05 0x17dc29885bf0bc2 0x199424e85fb0be2 0x1a2401282b9085e) (w 0x4c00486850092 0x961708129001e 0x4e2024c4130c25 0x3d40d488c1099e)) (q (w 0x199407180e7008a 0x130402485990cfe 0x9400780090026 0x51c02a81b281cf) (w 0x10640f881478296 0x38c0aa80e70cb6 0x39e012815901ca 0x158c0ea87df098d))) (q (q (w 0x178c04a821d01f2 0x1304024859901ce 0x9400780090026 0x14bc4e780b481cf) (w 0x7542af85610b86 0x196a0d9c09501f2 0x15dc29489350ae2 0xf9433582730fee)) (q (w 0x6cc33b8413103a 0x25407480e501c6 0x16c40a7850a8367 0x16943c482ed0bc2) (w 0xc5418f832f059a 0x92422589db11ee 0xfcc250868d099a 0x9cc2d688e50b72)))) (q (q (q (w 0x20741f183e50cd6 0x4c33b841313ea 0x3a4071800f0012 0x94344867f0cca) (w 0x14640dd8134829f 0xae604a89cf0b8a 0x1f442df87930269 0xae405a42cd81f2)) (q (w 0x8640a782cd0a52 0x9407381b3041e 0x6a440c40e7812a 0x1654124811b008a) (w 0x16e41f981f10d1a 0x4c20988e5109e 0x197c012800f0012 0xf7c32d414f81ce))) (q (q (w 0x197c0a781b38006 0x2252073c02501ce 0x6cc0a7c0e901c6 0xae601280e7085a) (w 0x1a24024842f0b31 0x9400780090026 0x38c0aa8146859b 0x19ea0a3c15901ca)) (q (w 0x14bc4d483c511ca 0x4d42af85610b86 0x55620c80950376 0x165402281a90271) (w 0x53c2cc80f902aa 0x10b415c85e3012a 0x3c004801301ce 0x742af4045804a)))))) (q (q (q (q (q (w 0x1034472401d8ab2 0x91c12187b481cf 0x199442b88170273 0x17aa0a7c1bb0cfe) (w 0x66c0d6814900aa 0x38c00780090026 0xc6433740e381ca 0x166c0a784a913b6)) (q (w 0x51c0f885e310d2 0x1994460865b0832 0xb3434480450cfe 0x2401280490b32) (w 0x197a072c013001e 0x124072821d0366 0x1a32024c0250d12 0x564120824913da))) (q (q (w 0x196c20c80e281cb 0x92071c0250352 0x112c4c640e781ce 0x51e33f86650fe6) (w 0x16b40a383ad0d19 0x15ec3af85e10a1e 0x1994072825d0aea 0x16e40718045004a)) (q (w 0x24009804901ce 0x1d9c2374025801e 0x116217844b0956 0x94339839d0b59) (w 0x260098009001e 0x1e32007c2490da5 0x132a009c273085e 0x6b412f40258652)))) (q (q (q (w 0x45420285b88093 0x39620c877e81c7 0x1a12073c0550565 0x112407141478932) (w 0x9c445988911082 0x15d43af800904da 0x6a4071c24904ba 0x39a0a7c3ad0b56)) (q (w 0x38c0d685eb0832 0x9b4135814f0b2a 0x51c1d685ab0012 0x13a411f851c81c7) (w 0x1d7c3c8825d073a 0x17ec2f785f90afe 0xb1c165824901c6 0xeb42d580090586))) (q (q (w 0x25e04b850c81c7 0x10041fe819708c5 0x51e2c0829081cf 0x1034162414f8b2e) (w 0x56620982d882ab 0xb2c0d9c0e312bd 0x8fe00482c3058e 0x85c11584570f31)) (q (w 0xb6210bc36d06b6 0x8ac26342b9911e 0x171a115c555086a 0x12ac41e882d042e) (w 0x1d7c2f88751085e 0x85e2fb85e10bde 0x15fc1e2818704b5 0x96e2f787ef0bf6))))) (q (q (q (q (w 0x61e1e281870a2d 0x183400a800b047d 0x13403c42c7861e 0xadc3d683e880f3) (w 0x10b421787210506 0x15e43a888270996 0x1a9c0d488050aee 0x11cc4eb88048597)) (q (w 0x195c40982230596 0x1a9c1a8838306e6 0x132c40788048597 0xa32170c223059b) (w 0x1322146c40d052a 0x1cf218ac7d10ea2 0xf6c363431f86be 0x1cec1ef86be8653))) (q (q (w 0x68e28681a28667 0x12441a283ab0511 0x1f1418c833b07b2 0x77c35387070006) (w 0x75e37b86bf03ae 0xccc0eb89b70d4d 0x1d520ebc73b0d7e 0x1cac1a2c11b078a)) (q (w 0x6a42398855085e 0xd3e35387b70e7a 0x6a439e842f0689 0x11cc0a8872b0652) (w 0x3ac1a781df093e 0xb8432b43298d4e 0x204a1a7c3510706 0xd3c19c828b0636)))) (q (q (q (w 0x6a421783450e56 0x1c84165812c868b 0x77c380873d068a 0xca425386a701d6) (w 0x1afc19981d70e2a 0x4420ebc6f70e76 0x442165c03307ba 0x201435343298506)) (q (w 0x3ac0ea87d10aee 0x75632b80910436 0x1cf410e83150cf9 0x1a9c07581d5071e) (w 0xc419441d586a2 0x261c19f4329866e 0x2652165c2cb0826 0xa0c05e43338066))) (q (q (w 0x44419482cb017b 0x7240ea82cb8666 0x2f449741d58e76 0x4ce0d48132817b) (w 0xca638a89ad0225 0xca40ba83bf00fd 0x15dc024863701aa 0x50409f88290fa2)) (q (w 0x8740e480eb0286 0x255c38a84f90e7a 0x73c23d85c6827f 0x17142e185190c16) (w 0x1c820a1c42f11a2 0x1e2c39581430f42 0x183c3fd4175843a 0xd4428c842f0653))))))) (q (q (q (q (q (q (w 0x41c19988290e42 0x1cf410e8175027e 0x255c075871509f2 0xbc3ac8706820f) (w 0xeea09fc6f70066 0xf5423582730a96 0x157c2e183c511a2 0x195a0bac5610f22)) (q (w 0x90c4bd85551392 0x5d4395851b0b56 0x15843c886e30e6a 0x1c1c18c81a50342) (w 0x9640248637027e 0x1f442bb80eb04be 0x255c08383b309fa 0x1bdc39d81d703aa))) (q (q (w 0x25ec3eb85aa827f 0x1c1c1c783190666 0x13f409f821b0cae 0x75408383b312ae) (w 0x75c39086f70e76 0x1cf43e58656820f 0x74c10e821b011a 0x4fe07581bb1052)) (q (w 0x86c39e89690cad 0x4fc2438829043a 0x3ac089817702e6 0xe3c19f41138392) (w 0x87410d873d0cae 0x44c019802f1052 0x1bdc0eb80eb020e 0xcdc16e82b6820f)))) (q (q (q (w 0xeac1d289710512 0x1c1c18c84a70282 0x75c0ea8107082a 0x25c2083c73b0dee) (w 0xc6431483730732 0x4fe24c81068227 0x14b20b9c08d0f55 0x1afc05285ab0536)) (q (w 0x1e44089871502e6 0x17ec2fc85310a32 0x19414180eb027e 0x1bdc3f6802f011a) (w 0xd0c17d82888227 0xff209fc3190682 0xbc19d417385fe 0x1a9c001811082eb))) (q (q (w 0xcc3ac41118226 0xbe37b8111005e 0x1c52019c31902e9 0x217a017c02f073a) (w 0x3ac3cd872b078a 0x44c13987210632 0x18e2088c1070dee 0x212c2d54175878a)) (q (w 0xa6420882b3009e 0x1cf4217893883a7 0x14c43c8852c83ab 0x1fc424b85fb0bf2) (w 0x23b44de89110e2a 0x1cac19d808d03aa 0x3ac346803303a6 0xbc08887210632))))) (q (q (q (q (w 0xbe37b81070226 0xce0b781690c0d 0x22fa083c31d1199 0xbc38341118376) (w 0x44e1c1812c805f 0x236a0bac0f302e9 0xe9414441d3878e 0x75e1bd833883ab)) (q (w 0x104c497848b07c9 0x29419c43338506 0xec42d84345863a 0x18144f3434f8b76) (w 0x24442943b1878e 0x88c12483bb8376 0xb041648392877f 0x1e20980068727))) (q (q (w 0xf563f882930015 0xf1c1ebc2ff01cd 0xa321ecc29910ee 0x275407382c105f2) (w 0xb06245879a851b 0xa641ec83db851a 0xf760e387b087b3 0x332072c0e50d79)) (q (w 0x39607286bd03e6 0x26cc35a86d90f75 0x9742ba87ef0ebe 0x4a407286bf0492) (w 0x20242a843e78352 0x277c20d43f38b16 0x9644838445113e 0x16fc3c8861904ba)))) (q (q (q (w 0x17242e785cd0afe 0x23dc1e287b10ba2 0x6844e5822c880b 0x111444f89df034a) (w 0x1e4430c825d04b2 0x17442e785cd0afe 0x92447b86b70d52 0x20bc1d283d48837)) (q (w 0x101435983ef0786 0x1adc354865f051e 0xc8407144058d5e 0x189401583410096) (w 0x15fc12e89790336 0xf0c08a84e50c3a 0x9241f783f508ee 0x2032025c0e50d7e))) (q (q (w 0x11dc1f684e50ad2 0x53a071c24908fe 0x1d220a7c4450b0a 0x277c0d28147828e) (w 0x15fc3af825d113e 0x25540a785bb0b5e 0x1aca1f6c24911ee 0xfb41e280e30096)) (q (w 0x1ad436c841b080a 0x92420c86b70d52 0xf9c34780e50d7e 0x10641ec86bd0d5e) (w 0x1abc07283e70d1e 0x10640f9404b864e 0x1ac427c87b70942 0xd02025c6bd0096)))))) (q (q (q (q (q (w 0xc643b783a507aa 0x12c35686bd0cbe 0x14057404b8d5e 0x15bc2e581fc81c7) (w 0x18a41cc816c81cb 0x10bc4a041fd8632 0x3d4331895287b3 0x11e0d5804681eb)) (q (w 0x139430e80e50c2d 0x6ae1f9829081cb 0xd2e041834b0921 0xd2c19c813f0675) (w 0x56209fc3c70632 0x56649782830916 0x5b61d283ab02d9 0xf9e22487dd0db1))) (q (q (w 0x1dbc14183d5055d 0x1afc21e89ea87db 0x17e21f7c6af07ce 0x27921f9c4950fc2) (w 0x11a412f820d0fce 0xe6c35883ef07e6 0x17ec2bf83e70d7e 0x1abc24a85f90f22)) (q (w 0xf9e260804b0d76 0x1abc03283a91369 0x24f4451863e87df 0x125c2fc87910d5a) (w 0x130402586bb07de 0x212431286af13d6 0x178425b85f90f22 0x12c35d84970bee)))) (q (q (q (w 0xe6c35843ef8982 0x10021f7c6af07de 0xa641e38409032e 0x1cfa1fac45f08c6) (w 0x101624a85ef0ebe 0x1aec1f383ef0d7e 0x1aea1f3c4c10096 0xfbe260804b080a)) (q (w 0xf4434782750ca1 0x17b421884110d5a 0x11dc258840304ca 0x226c3f2879f022a) (w 0x112435986b70d52 0x1b6414c845108a6 0x16fc12486af07de 0x125c2f7875f0be2))) (q (q (w 0x130402586bb07ce 0x53a1e8c6af0f0a 0x102c419414f91fe 0xa841a043e7878e) (w 0xcdc1c680ae8543 0x340b6827d0136 0x17720b6c319000a 0xf4435e434193ba)) (q (w 0x7f61ca81fc87a3 0x16da1f7c0a9135d 0x101624a85ef0ebe 0x972071c00d01c5) (w 0x19c03d441b82ce 0x5b41f7833880cf 0xf4203dc3510632 0x1ec31f86b106ce))))) (q (q (q (q (w 0x1d4443d407b83fa 0xd04237416d8b7e 0xf1c205810083fb 0x100415381d28203) (w 0xf1c209813d0282 0x25400f87c2854f 0xc4403c43418a0e 0xb601682ea80f3)) (q (w 0xdba175c0910c8d 0x79a15dc3710576 0x5e608483e302f2 0xdbe1f283f704d5) (w 0xdbe1b7810b047d 0xdc605080a7047d 0x38a1f7c29d047d 0xc6c19d833706f6))) (q (q (w 0x10d6333871c87ef 0xec2223c2e705b1 0x70c11f43b1880e 0x42e0f4810b03c6) (w 0x3f2205c40b1349 0x107421d40fd8c06 0x5ce14f81728877 0x2d222bc92d13c5)) (q (w 0x5941e9445f91f2 0x11ae255886488d3 0x1e3a239c2290ed1 0xcfa243c3c70812) (w 0x1e2223c3c7088e 0x924072407980ba 0x82605182088923 0x1bf221dc43b08d9)))) (q (q (q (w 0xd54184446d873a 0xad2184c2d3057e 0x6b4418449b827a 0x12a61ce8704893f) (w 0x22ba258c3831209 0x4aa1b9c31b06e6 0x68a095c56f0afe 0x277c4e641a38afe)) (q (w 0x15fc3af87910fe6 0x12742fd85ef0bf2 0xd043a344b38492 0x1f9411644c58002) (w 0x12ce00084b2898f 0x139a264c2650c89 0x17bc3af822d03fe 0x20c43b984c502ce))) (q (q (w 0x14c4124856f0afe 0x12cc007849d0bf6 0x9242f7875f0e82 0x1d7c3a0400f893a) (w 0x131614b82b483ff 0x1dd411584251211 0x15d42bb875f0ea2 0x12ac2ab82bf1346)) (q (w 0x8ae1ad836d0446 0x84c12286870d71 0x103443c83fe848b 0xf0c22484970d76) (w 0x178435a83d313b2 0x1142a487e30b82 0x88430786090c16 0x12ac217877501de)))))))) (q (q (q (q (q (q (q (w 0xd6e2a688bc808b 0x12b40c7865107a5 0x1ae42e3825708ee 0x276417885fb0afe) (w 0x178436e81b70352 0x16fc3a8842f0bee 0xeb4357418f8be2 0x1ac406983c085e3)) (q (w 0xc040db879906aa 0x11ac36e891d06a2 0x16fc3a885e10c7e 0x17c42fb8217105a) (w 0x12ac0228245092e 0x124c17886bf09f6 0x10bc26086a90d6e 0x26ca022c1a907a2))) (q (q (w 0x11435d86b50252 0x6de14e8996808b 0x155210bc40d1141 0x12b413489d9089e) (w 0x1ec3574245895e 0xbc61e8835f0d5a 0x154c3cc85871249 0xdb638d82d185a2)) (q (w 0x466227811907e1 0xf061e885b30089 0x3bc226844f06d9 0x176c46886dd13b2) (w 0x17243f785bf0ea2 0x234a077c1a9085e 0x1b321b6c42f0396 0x72c18288c10442)))) (q (q (q (w 0x1b721f8c42f0e36 0x1784109822105a2 0x17c42fb818f0ea2 0x1134217849710ba) (w 0x1ff435d418f889e 0x1ddc35486b7031e 0x1141e281a901ea 0xf441e086bf085e)) (q (w 0x7f407788e0831f 0x1aa421783c501ea 0xf440c780450d6e 0xbc41db418f8352) (w 0x84c08c855506da 0x17743a888c10442 0x7f407785e50f22 0x1aa421783c501ea))) (q (q (w 0x6a44ec80450d6e 0x3be0c786b107a2 0x72c43283630d99 0x25c2d14119885e) (w 0x9a449f8309062e 0x250436e8837048a 0x182430585c10bc2 0x161c2aa81a9085e)) (q (w 0x22120fec5530b1e 0x7f41f881190986 0x884077844d089e 0x63c35888c10426) (w 0x6a407a86a90d6e 0xf442178045078a 0x3be27b8260808b 0xfa207ac39d0d5d))))) (q (q (q (q (w 0x1f3c157814105be 0x1d4c250411984fe 0x106407a804b0982 0x1acc0f9884e8097) (w 0x116025868f008a 0x201a025c1f3094d 0x1aba07ac3370596 0xd7c1e84045808a)) (q (w 0x12642fc8791076a 0xaa20c7c0450d76 0x1ac40c786ad00f6 0x11635780450d76) (w 0x11203dc115090d 0x191a022c6af073a 0x257a0c7c6f90162 0x91616f81fd85ea))) (q (q (w 0x257a134c8ef092d 0x1d2a165c375070a 0xe9432c42d18f82 0x4ac41442df8756) (w 0x74405412b8a32 0x2a43b1401d8376 0x37e04c80de85e3 0x64200ec0990039)) (q (w 0x62422a811d030a 0xd043a14185849e 0x6361bf818c8313 0x2c624c80b10bf1) (w 0xfd20c8c7c90ef9 0x22a415382990b3a 0x111c435424f880e 0x101c4cd828303be)))) (q (q (q (w 0x11c412f43099152 0xf06107868a86db 0x12f4191c32311e1 0x15dc23d823a87a3) (w 0x8ee0d4880510b2 0x1c4a1f8c4f90df1 0x82411f43ff8952 0xa641464447920a)) (q (w 0xc022428d881a 0x11563338704889f 0x10bc2df87510d05 0x12be434844e88e3) (w 0x5540cb80370b3d 0x1e6225ec3c7108a 0x6ec42644398872 0xc9c160828c8987))) (q (q (w 0x1d2266c707051b 0x4842cf40758582 0x213c1038487054e 0x103414c84cd0762) (w 0x99437b43b18e0e 0x79a1d8c7070762 0x16aa266c1c3014a 0x18e2028c051009a)) (q (w 0x7ca267c1bb01e6 0x24c2271c33f015a 0x139e21785bf0ea2 0xacc20182db0569) (w 0x111c14e804f0246 0x25ec054823e89ef 0x13ee15080a981ba 0x208a285c24912b9)))))) (q (q (q (q (q (w 0x714478450f8432 0x4dc24341c58976 0x4de0808321038a 0xf1c01e88510979) (w 0x540d9403d880e 0x1d520d9c00b0022 0xf0c08a81e701d6 0x30c22c8403091a)) (q (w 0xc6c0eb40c3852a 0x5b41e78470838b 0x22da0ebc751085e 0xd9c19443219036) (w 0xc1432843298a32 0x10c423b847507a6 0x17843f9879f0fca 0x114c228875f0b7e))) (q (q (w 0x15d42bb857b083e 0x6a4000825d1166 0xe3c32343058492 0x10c62ba8830879f) (w 0x1a542de896f0c79 0x19e403a44538d32 0x12e40e1832288e3 0x1e8c22e895f047e)) (q (w 0x21dc143803d105e 0x10343bf8679078e 0x54427c84710df2 0x11c434b86f90006) (w 0xf60a8867909f2 0x1e64c880790585 0x5840e981db0415 0x2144af817904fe)))) (q (q (q (w 0x13ac27783d10112 0x19bc206867508b6 0xbf427e81c3078e 0xf1c14385ad02aa) (w 0x25c2f44089881a 0x16ec2bf825d0fb6 0x9cc49081a905d2 0x206c19082b30602)) (q (w 0xf1c43b8089053a 0x1a5c37f800306be 0x19e400083b30dce 0x1c1420684a702a2) (w 0x279a044c045007a 0x15d20bcc40d097a 0xec4124842903fe 0x19e437c8697010e))) (q (q (w 0x22401e8705081a 0x11433c8075008a 0x8fc1cb8010807b 0x1d9431483bd068a) (w 0x2260228151007a 0x1a6c3258223018d 0x18542bf875108d6 0x12ac12484830c3a)) (q (w 0x8fc1de8344818f 0xe0c06341c382a2 0x31a0e9c44906a2 0x1bfc32381f90456) (w 0x2ac031817d02c2 0x74c19c81df03ba 0x6d4201844908ba 0xad40e181b7006e))))) (q (q (q (q (w 0x224176830b052a 0x431487650886 0x122418484a9094e 0x103404383b10012) (w 0x11433c803d073a 0xa2c056826e80c7 0xc74245840d0642 0xc2c30689d08113)) (q (w 0xa5400540ad861e 0x224137815506fe 0xc6c18e80ad0642 0x19e400480630916) (w 0x18e01e840d008a 0x13f4044c4ed0c3d 0xa54005838b015b 0x54433c826f02aa))) (q (q (w 0xc7418d848b081a 0x206c15940c78012 0x2c355417d853a 0x192411183f88017) (w 0x5f406341b587fe 0x31e206848b066a 0x6de19d80090cd9 0xb820e1c00904d9)) (q (w 0x14420e9c649085e 0x9f40e18015068e 0x1d9414a829d036e 0x74c1ff41b7818e) (w 0x74e1a8837906f6 0x3ac41885370aed 0x13543c084cd0352 0xfac24983930982)))) (q (q (q (w 0x5541e1827302a2 0x74c00a81b7001a 0x19e434c82830e12 0xb32006c10704fa) (w 0x6a421780c3041a 0x2940a883fb0762 0xffc33c8699081a 0xe3c08382830e12)) (q (w 0x74c00a8351001a 0x19e434c82830e12 0x1be2006c10704fa 0x1d434b401580ea) (w 0xa0c33c80758006 0x21d435240c3820e 0x36061800c83bb 0xc34b893b1311))) (q (q (w 0x19e4279823f0612 0x30e3b2840d02a2 0x19e4061817900e9 0x18c00681b7018e) (w 0x42061c045007a 0x100a0bcc2dd05ee 0x9f401b801105fe 0x10340bc82af056a)) (q (w 0x74c1848708806f 0x1a642ec803706f2 0x1d940db800d0186 0xf40228679018e) (w 0x19e400a400d80c6 0xde14284e2802b 0x122c18d82db07f9 0x1a5a061c339067e))))))) (q (q (q (q (q (q (w 0x77c4cd800300e6 0x103425386790186 0xc00380748007 0x552001c0150cf2) (w 0xdc1a2800304e2 0xfbc33c840d094e 0x18c0068345006e 0x19e420684a7007a)) (q (w 0x88c3234003808a 0x362288016800f 0x5649a84450fe9 0x2042005c0110015) (w 0x261432340118956 0x6742a940378e0a 0x18e4b183b4807b 0x22c26d83430365))) (q (q (w 0xed203ac4b709e6 0x8cc3238361069e 0xc22d845900ea 0xebc03a408b8012) (w 0x153c12087eb041a 0x13cc00181bb0116 0x30e1b081908117 0x1d0c281819f0e91)) (q (w 0x5ac418820f016a 0x1d2c445880b026a 0x1d343e8852f0aea 0x6ec00085670ada) (w 0x31e00186fb0132 0x7640c0818b1165 0x202c09a8249101a 0x2640dd800107d6)))) (q (q (q (w 0x47a0aac0030df6 0x2d410c809f025e 0x203412c820f1062 0x2641f581bb0492) (w 0x158429785590ebe 0x31c0aa87d10aee 0x31e10d83ba813f 0x211409d8899024d)) (q (w 0xc0e482fd08ba 0xdf41c881b2824f 0xa643bf83da825f 0x4ee37383cb081a) (w 0x229c01882a104d5 0x262a0aac0090632 0x13dc0918149133a 0xe3c482844700aa))) (q (q (w 0x6b434b862d081e 0x8340cd81550352 0x13cc1d887a50f4e 0xf2c00181c90376) (w 0x5560a8838f12f6 0x54a0bcc20f10a5 0xad420181e10326 0x7cc11f804f053a)) (q (w 0x4542068855120a 0x25ec00181c902aa 0xf2c0a884f3071e 0xe2c0d9413b8276) (w 0x924063415386f2 0x31c26441558c8e 0x13cc1d881550492 0x4ee001813b02a2))))) (q (q (q (q (w 0x229c2ec813f0511 0x7cc0a983e70816 0xf1c20388a902e6 0x54427c83f10e12) (w 0xa09fc0030392 0x192a0aac249018e 0x1bec18c815509f6 0x5560a884f30762)) (q (w 0x49c4de896112bd 0x266c141882f054e 0x4044548407078e 0x554454887703e6) (w 0x40600181c9027e 0x21dc3bf83f50dcd 0x1bac20387010dd2 0x2112093c13b0202))) (q (q (w 0x49c14f82f90936 0x1c0437481f310ee 0x1b9c37584071152 0xc0e4813b0202) (w 0xac09b823e8203 0xbfc07381950a3e 0xf1c203877f10ee 0xc0e481f307ce)) (q (w 0x5fc4a2402b9152 0x39e1f58115023e 0x6b43e8852f0261 0x20d43d385670ada) (w 0xc943f5820f01ce 0x4a401586ff0492 0x22a43bf83b103e6 0x6ec00083c7080e)))) (q (q (q (w 0x40400180990392 0x1bfc04f81008057 0x22c1d880030056 0xac146408b8202) (w 0x4040a884f30116 0x10343bf828c8057 0xac0a8810107e2 0x22c12787dc8117)) (q (w 0x129c3bf83f103e6 0x724015840d02a2 0xe8c0d9402b8006 0x48415a82f903c2) (w 0x1f742438119054e 0x22a42068299040e 0x10341e380888117 0x16a401584fd0b52))) (q (q (w 0x27e01b81b48113 0x11ca073c3bf0c91 0x191c372842f0aba 0x4060e487050df6) (w 0x712056c02b0159 0x103405641198146 0x21a437340ad82a2 0xc0158705024f)) (q (w 0x49c37c41318df2 0x4de1d2851c824f 0x122c09dc79b0261 0x4f40f9413f815a) (w 0xbfc17b8403056a 0x103425380030392 0xac27e41558532 0x48c201417389c2)))))) (q (q (q (q (q (w 0x5cc1d884ed03e6 0x129c0a880030392 0x4020b9c29d081a 0x40601580030376) (w 0x27a0bfc3a70761 0x27e015835106f6 0x9ac08c803701cd 0xc04f83370062)) (q (w 0x249c0b9817f0056 0x4fc160848b01d2 0x4f42ce409f815a 0x7cc27e84590806) (w 0x129c01580030392 0x27c14a8151081a 0xac05682c10e0a 0x4f4160895a813f))) (q (q (w 0x103425387050166 0x7244d9802b013e 0xb7410b40ad8006 0x2ca073c27d114e) (w 0xec2059c95b027a 0x28c04180370cea 0x10040e1831d0136 0x544015813d00a6)) (q (w 0x4c413e817d1086 0x103404f878b0166 0x6b4217836c806f 0xc04188862d043a) (w 0x4c413e8037056e 0xc42184490166 0x1e2c056809f081a 0xd441c68100806f)))) (q (q (q (w 0x9f40738083866e 0x122c09d809f0112 0x2cc01b86fa815b 0x27c044878b015a) (w 0x2cc3c540378df2 0x1d4a01bc09f006e 0x20a056c1510056 0x122c056813104fa)) (q (w 0xde04f8089006e 0xdc00181c90095 0x21c1d84037881a 0x25741d8404b8492) (w 0x1b9c04c804b0742 0x12a42068003043a 0x118a015c02b006e 0xb241b984030a7a))) (q (q (w 0x13dc14e8123009e 0x191c1c184b1088e 0xec412480c70392 0xc01b840d010e) (w 0x724015885503e6 0x5540d940038006 0xae01b839501ce 0x22c015808707b5)) (q (w 0x10340018299006e 0xae10e850a8007 0x11201bc78311e9 0x1d84491404b83e2) (w 0x1932044c4270107 0x3f412486e50776 0xf7c25480450006 0x11cc3cb80488117))))) (q (q (q (q (w 0x27e11180550c6e 0xbec056c3970365 0xadc15a827d0167 0x39c1cb881281cf) (w 0x6ec43686f7013e 0x106421783df008a 0x6b434986f681cf 0xc4c409863706e6)) (q (w 0xad413f80b281d3 0x6ec04f80e9056e 0x39c39083df008a 0x10644ac808b0cae) (w 0xf7c022408b8952 0x2ce04185b6813f 0x1d440b6802503a1 0xbcc3b840258fa2))) (q (q (w 0x247c1b483590d9a 0x39e21784cb0e36 0x15cc073879d0c1d 0x942b385c90bba) (w 0x1cd421781bb0002 0xc395814301ee 0x22ec4a04025843a 0x182428c85c103a2)) (q (w 0xc4c06b40e78c1e 0x6b40a486370076 0x1b3201dc04f0336 0x35e237847505a6) (w 0x177428c875b03ad 0x12b401d80d70bce 0x39c28284cb0e36 0x9437b8383088e)))) (q (q (q (w 0x1cac0a180eb01ee 0x4001842f0166 0x9610e81bb0832 0xee4ac839d0e0d) (w 0x23404c81130dd9 0x3f4124895d0e2e 0x27c10e80250076 0x22c25489590006)) (q (w 0x9427c8956804b 0x6ec1248852804b 0x6cc30684c48077 0x2dc36b80168117) (w 0x13d2059c2490896 0x35e0d2843301ee 0x17844ef85d50355 0x15642af87ef0ebe))) (q (q (w 0xa42073c3c50896 0x112c2e8861d13be 0x4061d581b281d3 0x2412089c11b0265) (w 0x98434d4119871e 0x109c3b0846a8263 0x9dc07c86388267 0x4f618088b08277)) (q (w 0x11fc23e83cd1115 0x17c43c485fb0a32 0x25441e9413f8132 0xc1c35041518866) (w 0x2ac022415591a6 0x13040ee821d0157 0x5ce43f81e482db 0x4c20bec3ad0d4d))))))))) (q (q (q (q (q (q (q (q (w 0x5f427084fd0266 0xd7c1d980030d3a 0x1ffa098c6a50d2a 0x6843cc84ad0376) (w 0xba415e825f0402 0x144c2bb83b70606 0x18f429a87910182 0x229c1a8838d0a12)) (q (w 0xb3c34f869104fa 0xc6404d816d011a 0x114039886e8183 0x4c418c809b0182) (w 0x208204dc6970d4a 0x4c61d280c18756 0xd0c060409b8136 0x12b41aa88248267))) (q (q (w 0x5f604d869682db 0x21820bfc39f1041 0xcc12f850502ca 0x8d402240338432) (w 0x62e0f180448303 0x1120c9c1e70089 0x724057419583d2 0x29e0538044815f)) (q (w 0x112050c0a10089 0x77c02240a5814a 0x40e0818044833b 0x1120cfc1c10089) (w 0x4240224105820a 0x4360e4810c8213 0x1120d5c1db0089 0x8c402241b58472)))) (q (q (q (w 0x7064758044836f 0x1120e1c9290089 0x263c02241c591ae 0x75e336804483a7) (w 0x21f20adc1c902b5 0x72443341db8392 0x786117804483bf 0x80a0f1c33d0089)) (q (w 0x41c02241e58392 0x79e1b78044820f 0xfda016c1c90059 0xdc402241e98392) (w 0x38e0e480e283e3 0x3d2022c10b0089 0x72405e40f58392 0x1bcc00186ec817b))) (q (q (w 0xdec1c681b28217 0x7ce08b87b48393 0x17f20fcc5d30a81 0x9340f941ff812a) (w 0x3b607880ed106a 0x2ca06cc50d01b1 0x2643f58325041e 0x1d7c02c41f391ee)) (q (w 0x1a1202cc4970bde 0x2012100c04d0656 0x8a404882038d02 0x82e1148202840f) (w 0x24ba10bc30b058d 0xe40eb81e70916 0xe608382af056e 0x10bc21b853901fd))))) (q (q (q (q (w 0x89c07b814281ff 0x183c31388c881ef 0x1c0c0dd84730a32 0x74c0398684820f) (w 0x1dbc39c8107014a 0x41e38189150e06 0xcdc1a182dd0c85 0x75e15982930632)) (q (w 0x3ea0f3c16908d1 0x231c27385d7004e 0x1ba207dc42f0ea2 0x1b9c377800f073a) (w 0x1f443c485228447 0x122c41781b2844f 0xadc159833705ea 0x4d2115c28303d2))) (q (q (w 0x1c1c11586fb01ce 0x25ec3bf838f0b5a 0x86c04a87050c8e 0x1b1437f8255043a) (w 0x1be400186fd0032 0x106437381bb004a 0x25ec10e870481cf 0x13c2d6821b0c8e)) (q (w 0x66373801901ce 0x1ed419988cb0df5 0x73c046809501d6 0x1bfc225815f0076) (w 0x6ec3d2811d0d8a 0x15d43af80030dfa 0x92412c85770fa2 0x86c1e7870481cf)))) (q (q (q (w 0x3ac3ec411d843a 0x80c38241358d2e 0xa0c20983e909a6 0x4d4373811d06a2) (w 0x4742508697011a 0x1b9c209828301ea 0x1401482a2826b 0xc09a80bd0666)) (q (w 0x1637382830826 0xf8426982e702b1 0x24bc19f848b0942 0xa637382830826) (w 0x134c38280070599 0x1284216833706a2 0x67440e83e90916 0x104c01480ab109e))) (q (q (w 0x1fea014c6e70506 0x134c382811d006e 0x1284216833706a2 0x104c40e83e90916) (w 0x7f205ec6e70506 0xadc15981e905ba 0x129c00181410546 0x1b9c1418005800a)) (q (w 0xf8208ec08d017a 0x122c15b82b3048a 0x3d44dd83370282 0x129c04680bd023a) (w 0xcfa05ec6e70506 0xa0c05e8333000a 0xa434b40058dce 0x1625380050096)))))) (q (q (q (q (q (w 0x2232014c94b0f31 0x1b2c21540838106 0x173421540bd88f6 0x20fc225856b01ca) (w 0x46c24840e58492 0x4762e188c481eb 0x4d6351823b0e71 0x15da0e7c3670415)) (q (w 0x2a0d3c1a7062a 0x1982005c31d0636 0x87410140a38146 0xd441c7873903d3) (w 0xbc419b808d0a2a 0xa0c24580a3125e 0x10b40ae81a683fb 0x1a8c10082cd0c6a))) (q (q (w 0x87415684170556 0xe341c7873905b2 0x28c0fe828306a2 0x69e032870282bb) (w 0x1fb4381415d82ba 0x11d20aec15d0156 0x41c32940e181c2 0x1c0c3f6815d020f)) (q (w 0x7f61ce870282bb 0x8fa0aec15d0e22 0x2963f681d3014a 0x1c0c3f680ab020d) (w 0x4d2083c1fd0e22 0x10f42168739043a 0x2a016c08d005a 0x4b4245802d05f6)))) (q (q (q (w 0x105c1588107115e 0x1c441b98217056e 0x1ce2005c28302ba 0xe0c1c08653040e) (w 0x105c351800b06a2 0x1c441b98217056e 0x2e083815d0506 0x1ce43518091039d)) (q (w 0xa0c0eb82b6805b 0xb4381841702ba 0x1c0a016c00b020e 0xb432981c90752) (w 0xe3448a8702805b 0x8a401b8626826b 0x1cec09a86530122 0x1ce40058107005a))) (q (q (w 0xbdc158400b834e 0xa0c03289a10526 0x6ca016c00b02ba 0xb43814037861a) (w 0x4d61ce8696805b 0x23ca0aec1090325 0xcc121855502da 0x1e4415e825f0306)) (q (w 0x12642fd85f90afe 0x1a7c10e85a10fa2 0xce09a86990d22 0xd540b4894d0051) (w 0x141448b860706c6 0x15fc255821d1172 0x1e442f7875f0bf6 0x712014c4990bf2))))) (q (q (q (q (w 0x1a5c0608697071a 0xdec0e240c18066 0xce01986970182 0x3062fc87911301) (w 0x1a64019863d0932 0x4c2019c9d3026a 0xcc35281319222 0x4c2019c6970632)) (q (w 0xe7434c41318632 0x1a8c098809b02d3 0x25aa019c6970066 0x87c10889a70342) (w 0xee418185571346 0x1a6204dc5750b5e 0x1d4445c835f026a 0xcc34a84270c2a))) (q (q (w 0x1341cb808a8263 0x196c24f862300f2 0x13040be86990826 0x5fa03cc0a103e2) (w 0x127c311805d069a 0x34c03c80cf0192 0x1a6410681dd043a 0x125c351817d0262)) (q (w 0x1f8c30e857f0982 0x13a203cc4270c2e 0x17bc3af808b8b7a 0x28622584e1092e) (w 0x22e270844b0115 0x11fc04c820f03a1 0x33e10787368193 0x694237816f04ad)))) (q (q (q (w 0x18f40e0813c81a7 0x7ac04d80b30192 0x23fc00b8445029e 0x1a5c22586910d3e) (w 0x123c28c80330d2a 0x26e2bf849f0c46 0x28435184f904c1 0x26a03cc0790d4a)) (q (w 0x1e434c825d0336 0x17843c885bd01a6 0x186c3af857f0b96 0x22c30e86170c32) (w 0x208203cc44b09c2 0x1a9449e83a30752 0x1a5c431897f0c46 0x17e43c888a30c7a))) (q (q (w 0x1a9c01986950932 0x10f4410409b80f2 0x1a5c3ae83a90746 0x1a9c04d86a302fa) (w 0xe64410409b80f2 0x1e41cd86a68143 0x1e634b809b0d32 0x1a8a04dc24b0e65)) (q (w 0x1a541af80030552 0x59441440b38066 0xc27684fe8193 0x1f740cb865b097e) (w 0x1e434e8697090e 0x1a5434c88a30c7a 0xc8416240d38066 0x10241e38395042e))))))) (q (q (q (q (q (q (w 0x1ecc06941318532 0xc35180b30d4a 0x1a7434b81310d32 0x3ac444407980f2) (w 0x2641f083e304e6 0x34e20d86d28167 0x1d7c27085bd1119 0x4f634e84970bde)) (q (w 0xfa0b6c21b0075 0xd44154403f80e2 0xd44031407180f2 0xc34e844b00f2) (w 0x13842de80710d46 0x5f4279826080c7 0x18c35380710d46 0x1a5c098813c80c7))) (q (q (w 0x982038c0630d32 0x1e403886a3077a 0x282038c0630d32 0x286352838506ea) (w 0x1a6434b807900e2 0x3bc0fb407180c6 0x18c34c80710d4e 0x18f40ee817280e3)) (q (w 0x4c626080330d2a 0x1e41c383771041 0x28209ec0630d32 0x1e2403c83510262) (w 0x1a5c24c85f10ea2 0x4f203cc0630d32 0x213c35180790732 0x18c34c869700e2)))) (q (q (q (w 0x1a941af846a80c7 0xd4c0aa83f280e3 0x4fc4d487c70322 0x1a6c348869f0132) (w 0x1e242fd853100c6 0x17e43c885f10b7e 0x1e60198695093a 0x273c1a981550771)) (q (w 0x16fc3c487c70322 0x12742fc87910be2 0x17e43c8897e8143 0xe440994131893a) (w 0x3440da85a70267 0x284311808d0132 0x13fc031869b106e 0x17dc2f083b30926))) (q (q (w 0xcc34a83ad0932 0x137a050c69f0d22 0x124c27f81b50266 0x28421683ad0766) (w 0x17c43a8807100f2 0x1a6c01986950932 0x1c61d686a700c6 0x1e62d7875f0115)) (q (w 0x57c04d84a50771 0x17342ed861902a2 0x23fc222814f0fde 0x1a4434f85bf00f2) (w 0x1a6c1e280330d2a 0x53a03cc44b00c6 0x112c03c85b10b92 0x1a8c001869d078a))))) (q (q (q (q (w 0x1a6c348869f00e2 0x1a541d686a700c6 0x18e34b81690066 0x1a9a038c3ad0d2d) (w 0x1c4031803308a6 0x56c26d4033826a 0x1692031c4b708c2 0x240426d4071823a)) (q (w 0x1d7c3d4407989b2 0x6a4218844b0fde 0x22e12480030dfa 0x22c050c3a10e0d) (w 0xcc00186fd0236 0x113c2ad810e823b 0x1c1c27984b70df6 0xc37e811b0116))) (q (q (w 0x43e08e86f90066 0x13cc42d84130945 0x1bf408d808b0e0e 0x47608780330006) (w 0x10f413f81ab07d1 0x13c41d381b300ea 0x1d627984130946 0x94c12881b7087d)) (q (w 0x43c08e84f300ea 0xcc08d808b0e0e 0x1d600186fd0cde 0x243a045c4f312ae) (w 0x1ebc272410f885a 0x27e04f8074823b 0x4ce0dd824903e5 0x15fc41880190e85)))) (q (q (q (w 0xf143a4858d01d2 0x1bec107821910e2 0x4cc373800501ce 0x92420c86c50dfe) (w 0x9437c81bb016e 0x1c1c04f80030dfa 0xa92002c0750116 0x5340194019874e)) (q (w 0x1d6246818a804b 0xca045c1050065 0xb438e409f8f42 0x8a41b384ca81cf) (w 0x4160a5803281d3 0x1f1a09ac3ab026d 0xc37e41378a06 0xe8c1d481b2827b))) (q (q (w 0x4d61ce8134827f 0xfb2042c0850695 0x98c1ad414b8012 0x27604e813a829b) (w 0xca07fc41d01fd 0x1054019413b8362 0x54620c8032829f 0xca0aac4170065)) (q (w 0x6bc019415b8822 0x15602a803282d3 0xca027c04f0065 0x48401941038206) (w 0x48e09180328243 0xca029c0530065 0x12c01941418282 0xce0a480328097)))))) (q (q (q (q (q (w 0x216a086c1290219 0x24c06141298252 0x52604583e48187 0xf841f281770219) (w 0x12643e68028821b 0x5ce3a184568053 0x6c0e684810189 0x1c8a00dc01f0042)) (q (w 0x2712062c72d0006 0xe7437341778f72 0xa74091840282fb 0x54402584a682ff) (w 0x62e3af88408307 0x267c14788390f61 0x54407580328323 0x221c445819b022a))) (q (q (w 0x15bc28c8831107e 0x65e0dd82490afe 0x392086c48b0219 0x43419b40e58236) (w 0xf52086c4130506 0x1f1411f884b010a 0x19cc18c87d70ede 0xafa0d0c0030792)) (q (w 0x26c43da41a7921a 0x17403481b28357 0x25da033c06700fa 0x1fa43a44069835a) (w 0x15fc28c89b1035b 0x20da0d7c4990bf6 0x4dc3a181af083a 0x404c83410782)))) (q (q (q (w 0x17842fd85190a62 0x6220d7c4990bee 0x12642fd85310002 0x8640d8c7490313) (w 0x1c2c2b982d10782 0x15bc28c81af0e1a 0xe6c0dd84990bf6 0x90c0d287b4838b)) (q (w 0xd043f486d30c0e 0x1d1c24b85fb0a62 0x17ec29887e90682 0x71436086ef092e) (w 0x7140d786f8838b 0x1c141c48646835f 0xb44106821d0436 0x71437381c5035e))) (q (q (w 0x61c2da8172835f 0x27140df855282e7 0x10cc09b8267012e 0x4462893904ee) (w 0xf142f885bf0afe 0x12542f785fb0fd2 0x1f1c00f8136830f 0x241c48141378002)) (q (w 0x4dc04b853b138a 0x1d0a04bc585030e 0x19a2021c7490086 0x24f400c413784ea) (w 0x1bec1e28096830f 0x12dc424862d030e 0x17bc3f785f10b7e 0x1e4422285f70bc2))))) (q (q (q (q (w 0x12542fd857f0bf2 0x1b1437f80b10c8e 0x25c4bf8704812f 0x1e4437c86fd035e) (w 0x25e1d684950bf2 0x247c452843908e9 0x25e1d08096830f 0x25c0d7c4e112e5)) (q (w 0x1d2204bc0970dce 0x9a4123818911ce 0x41401281150336 0x1f0c0b580eb0faa) (w 0x14642f083c105a2 0x56c24e85fb0bee 0x25c24981f50132 0x13c029823e804b))) (q (q (w 0x16c09d807e820b 0x20bc00c405b81a2 0x27920c4c15b078e 0x16c15b812f0662) (w 0x18b41808055075e 0x6d40c488490772 0x17840ad80b10c8e 0x12642fc85f70f22)) (q (w 0x25c2498705096e 0x1be409883ad004a 0x1b9a012c3a1075a 0x662012c025075a) (w 0x484129806b02d2 0x1cbc0d6409788b6 0x2641e089350e86 0x17ec28c85310002)))) (q (q (q (w 0x17dc2f087250932 0x10ea097c0250932 0x3fc0c341318d9a 0x20143f482210426) (w 0x1d443c485fb0afe 0x6a42fb85e10be2 0x974110813881ff 0x24d42bf81a9100a)) (q (w 0x61e24a85fb0a62 0x1120aec18102b9 0x7c07f404583e2 0x152408981a91186) (w 0x151a07fc4950bf6 0x2c430387e903de 0x4bc0d4811301fe 0xeb437c86ff0d8a))) (q (q (w 0x12542fd85490ade 0xeb437e80250236 0x12540c785f881ff 0xa7409286708303) (w 0x8b40b181e10812 0x61c10681fb008a 0x181c12e88e30fd2 0x6a40c080bf089e)) (q (w 0x1b1409780090926 0x15fc1d686f90dfe 0x3fc01284950bf6 0xd8c48d40258742) (w 0x1b9c01281ae81ff 0x42864025804a 0x6ec2b981aa824b 0x58e3b7813e825f)))))))) (q (q (q (q (q (q (w 0xd0447a820f025d 0x60646a86f6825f 0x45c12487470255 0x6f40bc41178ade) (w 0x25e444b80688257 0x22cc18181a680d3 0x4ac367850f002e 0x4944d885e8802f)) (q (w 0x8f20bcc57f0a32 0x1caa0c3c57f024a 0x9543bc88830d9a 0xc0e889b1041a) (w 0xee42dd85190afe 0x264405c80ca8313 0xadc15a829b07aa 0x2402a80d1138e))) (q (q (w 0x2e403486368173 0x1cac0a886cd074a 0x1fac10682190ef2 0xc04c81bb0256) (w 0x242c46981888173 0x32e12182470376 0x113445a85010261 0x155c3f785e10606)) (q (w 0x5dc2ac855f03da 0x6ec26080cb0e96 0x1cac12182470132 0x1cd400181510efe) (w 0x232405c81510efe 0x41ae835306a2 0xd741a980168173 0x65a00bc2490132)))) (q (q (q (w 0x1a430e863300aa 0x5c20f80c51286 0x5a065c0010492 0x2e400080cb0e5a) (w 0x32e39180168173 0x2e437981630e75 0x26fc3de88dc8263 0xc6401681190412)) (q (w 0x138408cc4ff0012 0xecc1a886f30262 0x26640d941318172 0x177a0c4c00907aa) (w 0x1fc15b816905c6 0x62402e831100b6 0x18ac02a83a501a2 0x22b40a8824900d2))) (q (q (w 0x2e4098800312e6 0x2a202ec00906a2 0x17602e80b980e6 0xd84379876f1229) (w 0x792098c05d0ca6 0x13cc09f80630882 0x18e001875d0ef2 0xd84320864f002d)) (q (w 0x63e1a880630302 0x63c322881f02d9 0x1741a880630302 0xf24042418f8262) (w 0x1dbc03280858366 0x1f1401880af0756 0xc0c781998632 0x1761a8805d0262))))) (q (q (q (q (w 0x99439d80890e4d 0x1bcc005871d075a 0x17439c835f043a 0x9f409f84fc8113) (w 0x229c098c1510942 0x1ed20c7c3b306a2 0x130c12181a50046 0xaf412f85731052)) (q (w 0x8742bf856f0a32 0xd7c4b940238376 0xd7c08580fd031e 0x69e02e8089031e) (w 0x2640dd850d02ed 0x1ca4099892a82ef 0x69c37a86df0e62 0x224001805d031e))) (q (q (w 0x1bcc005843480bb 0x514172400b8982 0xe940d9408981e6 0x229c13e818f8756) (w 0x6ae094884e834f 0x2c0d386670dd6 0x2e1a8805d06be 0x1c9a0d3c3ab03a9)) (q (w 0x9cc26741ad84ca 0x1c740468337078a 0xd440d6802d0f8a 0x1cea0d7c31900ba) (w 0x1bcc36d872d002e 0x38200bc3ad035e 0x15ec3e885e10e5e 0x1f4a070c1a90aee)))) (q (q (q (w 0x15ec07085e1089a 0x13cc26b813e81c3 0xc1439541af896e 0xc03281630e2e) (w 0xc36880ca837b 0x6f408583ad0e56 0x2c394805d06a2 0x402065c0170006)) (q (w 0x25ca0dec3a5127a 0xd4404687c501ca 0x1cf20e2c0cb00ba 0x9f438f813f0a86) (w 0x1bd40d488a700ca 0x13cc0d789be827f 0x5d20e6c319096e 0x73403287210376))) (q (q (w 0x3944b988a704e6 0x1c7a09fc351027e 0x188445388010506 0x5d609f83510dea) (w 0x229c40082830e41 0xd4432b81810436 0x6660018198839f 0x8943cc41d186a2)) (q (w 0x1f44181809b02be 0x15d42bb80e10ebe 0xd5c10d825f1002 0x22b432281a906ca) (w 0x73c0e886ef0d82 0x71409f817500c6 0xc005805d06a2 0x1c82005c0cb002e)))))) (q (q (q (q (q (w 0x74094884f075a 0x5c02e800b01ca 0x11b4385400b8196 0x1760d38708802f) (w 0xc41ce80650341 0x4a43db409b8632 0x1c2204dc09b0dd2 0x10940c840cb873a)) (q (w 0x1c54386844b01ae 0x7340d3839d0196 0x35e0018017114e 0x35c37481510e01) (w 0x130415d85930136 0x26e05f800b06a2 0x874385808900b9 0x229c001839d04e6))) (q (q (w 0x4c202ec7c5011a 0xffc453805d073a 0x3f41cd86f680bb 0xffc02e810b0dd2) (w 0x17600583510136 0x22600180e5002d 0x1c24079814511a1 0x1de40d7842d041a)) (q (w 0x5c04487150eba 0x2260ed83510006 0x1d2c059820d0909 0x187430a85190f12) (w 0x26e09a8841087a 0x26a059c2490315 0xc00b83510492 0x2260448709029e)))) (q (q (q (w 0x27405b855901b1 0x1c341e281bb0166 0x22404dc1db0d92 0x1c5200bc003002e) (w 0x17400b8089875a 0xffa00bc39d0016 0x224001870b01fa 0x5e1ce800b002e)) (q (w 0x664374819902f9 0x9f4042405d87fe 0xc405783ab00ca 0xc18c88a70f8a) (w 0xe6c1df86f68063 0xc402e86e90c8a 0x18c01d871480bb 0x19241b5821b07fe))) (q (q (w 0x1741ce81df06a2 0x5e00b800b06a2 0x5c005839d0e21 0x5e23c87568017) (w 0x47201dc16900ed 0xc7c37b405d8896 0x1de4aa814680c7 0x183c074842f01cd)) (q (w 0x8a404888f50a32 0x58c0b6873a810b 0x6c28340af8122 0x86c11381770a52) (w 0x2bc39c401b8122 0x2c00d86f3010a 0x462042c6db0e5a 0x6b2057c38f02c6))))) (w 0x10bc3fd860f0046 0xb438e80af0e72 0xb636d872d0016 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,2040039),(2,16980582614),(3,117658214178877),(4,163),(5,118205553811509),(6,572010484359356478),(7,69827109404769),(8,572025878662856733),(9,887277854189723708),(10,7140101458947501095692049687527465),(11,1720444883556786238),(12,17114513612),(13,3911124121525816827933),(14,463926292661051433),(17,15975443376066922037301),(18,17114497145),(20,38388007003776739223027765),(21,69827377405972),(22,74961665925843059120996405),(23,139649050722388),(24,9187469458837173665845),(25,8560081975006121230376),(26,59243748473242993550229637),(27,119860794851473),(28,70126147105815334101467188),(29,6457081081462711713832),(30,14906410421716085211177),(31,932353985658028167),(33,32038969451239472898383881),(34,8449455563654527238196),(35,162730472685585),(36,21475328017),(37,136901613223976),(39,9195020328),(40,1143994579432841342),(41,9195003944),(42,9731907624),(43,1071984270166999175),(44,69827377963118),(45,7674624743720103247912),(46,4686022493257306079294),(48,222122824515613),(49,9372081013107238641757),(50,125908847091925),(51,539804727765020336780639010951),(52,60479649595409),(54,932341890627543176),(56,1535784104560721956),(57,14430150791),(58,1022420481855356980),(59,886398317499545347399426195500),(60,9445872513899270996140),(61,127008962699303),(64,8523817001),(65,4686036001307274756156),(66,9150553400457029918749),(67,140204444549345),(68,123159731748960),(69,125905154768936),(71,222655534047253),(75,1148544910317723688),(77,67704531835340249409167413),(78,3726683702385613094917),(79,136904567095336),(80,15101247614),(81,125908376854675),(82,1031442526463115316),(83,86321663090740),(84,1139528917520195718),(85,117108525670452),(86,15101182156),(88,66526963736605),(89,27717001319),(91,69825900986415),(92,139102651064477),(93,76472675441733133644497041),(94,572024780023980070),(96,207266331238429),(97,106398016389494582217973789),(98,8053940326),(99,4161183773),(100,1387141674136117293),(101,125358754791520),(102,140204713124024),(103,169328750534676),(105,175929981124653),(109,16913375373),(110,1139528917520195732),(111,563003285440004149),(113,85771907293237),(114,69825901010985),(118,767561211662715545255395246117),(119,140204444524769),(122,572024230268166185),(123,563006585048571949),(125,69288544843963013433794946123700699165),(126,69827377815605),(127,193522435891277),(128,14631493836),(129,90718635196456),(130,9799016488),(131,1117018615964434484),(132,125905692565556),(133,116556286443604),(134,75264081870705449968771113),(135,130299510661200),(136,68727597342756),(137,162734633459748),(139,130870905923696178330148868),(143,32040297616812779986288679),(144,127005338427432),(145,127004801294376),(146,3317764),(147,1008923978503266357),(148,12415574057),(149,34088820318228),(150,125908847075476),(151,53175408141029460405740483466693615636),(153,38387305946432196359766069),(155,1603336999258464333),(156,477417848613208068),(157,97318390079528),(158,16711860326),(160,101715899654184),(161,4612149944718371233828),(164,8560320698773867495464),(165,76473118411319672397537488),(166,32039855012066195602448388),(168,16712015912),(169,139103053717710),(170,15638241320),(171,32038969451243321323520021),(172,9298280535365206507668),(173,15638257704),(174,8449410521610939695156),(176,102266259734690),(180,97318524297256),(184,77380587498732848208527522),(185,63145591744317556652720310465176707138),(187,3911092585882662117380),(188,15975357784031146180612),(189,15906668685),(191,1071984270166253608),(192,9371900838335818244189),(193,16710533160),(194,128461577598996836237328431),(195,1950116916928880644),(196,8560271153131190100104),(197,227057674805310),(198,123709353992340),(199,1761484),(200,7933059288241638514750),(201,846774597487591476),(202,846777896022474804),(203,130875407064391690742308917),(206,101715899752500),(207,12550823988),(209,15975357785679608389636),(213,136904566022185),(216,4464589479287607115820),(217,14631420108),(218,139100905775156),(219,1139514621251829812),(222,1139536614235807889),(223,1860040527677202491),(224,118208037281844),(225,1139542110049198132),(227,1616862093603823717),(228,121510330744989),(229,1711436585126076507),(236,3763433053903607095300),(237,1008859098793811989),(240,9408623198495906701364),(241,1139527816062410804),(243,1603336999258169389),(244,563000534513295380),(247,170428396429350),(252,89766542590560852148322345),(255,1387137825644027909),(257,4612100382582011928596),(258,1139534415078768836),(266,563006585048571945),(267,15101280465),(273,116556756361300),(278,307041168527758110209454997532),(281,1139514621251829917),(283,1144052860529213664),(287,9798992004),(301,1697913691145994287),(304,17181909221),(306,15503909077),(308,66524614664230),(316,1459212463857246212),(317,20771337609745775837220521830676529156),(328,13209336990734614282318),(337,8560325195776425787526),(340,8120967260),(348,9298203974172413665476),(350,175930249560117),(351,15053020595190753755202),(357,1139534415615672526),(362,76775276074692850508800041),(367,125358755643492),(368,563009333223563293),(373,117658213589013),(386,69825767153705),(402,69822545502228),(404,11400650846886062104605),(416,153939748495365),(420,2793793),(441,125909182669013),(491,9372022477314246590662),(492,1603350193733673028),(494,572025879065829446),(511,16912449632),(514,8523849849),(532,21475876905),(546,193520556744781),(551,125350835552297),(554,1135024760619966505),(559,1842126184927215624),(561,139654017433774),(569,1387177408264028189),(591,21475876881),(596,16913277052),(599,1026889441027465257),(601,572023680243867677),(602,563016480653590596),(609,169333179719700),(611,7748194942845527981082972868935708),(616,66526963794000),(641,297259566712823812),(646,27179630596),(652,3547445),(658,544991083806138388),(661,3449113),(663,3514649),(664,3547417),(665,120960574963917),(671,8560253137630484283492),(674,2892073),(676,3547433),(680,14499618272979467206722),(682,1842030525603495980),(683,14942340130748496445506),(690,53332488470545),(695,3547447),(697,170431214927919),(703,3547457),(705,208915598639163),(706,13209454080476299665487),(707,3318085),(710,3318087),(715,14610298737421724516418),(730,1531279404817883141),(735,3416421),(752,3481969),(756,222108462866476),(762,1135033560404377661),(771,8120664112),(776,170432825810982),(792,69825901404201),(814,1261054080252944392),(819,68726255165481),(873,8120680508),(874,175930383761456),(880,8120680465),(888,208915598762037),(903,115460976102887664131235902),(908,107602810147447198309589033),(909,208915598770235),(929,26642759684),(930,4685909894469320687636),(931,3911007014740493189124),(936,3416445),(937,141304157438167),(939,1720444884832018494),(943,3383679),(949,20669964317),(950,175930249445405),(951,139102651064525),(953,1396185711593791535),(957,572025878663102526),(963,968365188880334983),(964,3416405),(968,3514721),(970,6510067729),(986,3911007013090755969028),(987,139104932864184),(991,3088693),(993,66524010545172),(994,120960709206164),(995,8120336392),(1000,3416373),(1003,14430126215),(1006,130857387729111),(1012,991279),(1014,125908511531156),(1015,3383655),(1020,4686036001307274756144),(1021,1711436585126035509),(1022,140204444491960),(1025,7674638264415596716168),(1030,170432825540646),(1034,3726512548007385571366),(1038,1044961022799683748),(1044,169328817643556),(1045,7563957791726800871560),(1048,21475876912),(1051,202317388062737),(1053,1333121018595975206),(1055,170432825565222),(1059,53332488470588),(1060,111234163051921928396480529),(1063,16711983288),(1073,23623114769),(1081,169330495365156),(1097,6509895697),(1102,767554864691482106759353827332),(1109,69827377963070),(1124,136353871282296),(1125,1387164214124494893),(1128,1603340847884836900),(1132,1711543788650594349),(1135,153934379589637),(1137,16644513833),(1140,8523817008),(1146,169328817643540),(1147,572010485097603134),(1149,1531277205324726301),(1150,1531305792627163204),(1154,120960574529669),(1155,1603336999258267693),(1160,139102516822221),(1161,9408979024651468054648),(1162,136353871921272),(1164,7674638256169058181253),(1173,138552894537852),(1175,125908377288852),(1177,69827176636526),(1179,11879260222),(1182,1139536613564719249),(1185,25636626539),(1187,1071984270166999255),(1188,1116978477548609557),(1191,1008892084881104917),(1194,196819494387759),(1202,9335169515514481582200),(1203,1139540462862303419),(1206,1062977070777933988),(1207,572010484694761501),(1209,118211728097364),(1210,193520556802065),(1214,1400676115739484201),(1215,193522435891285),(1237,175926021578769),(1244,127008962682917),(1246,139102919499972),(1248,193520556679197),(1249,8120664105),(1250,222122824515644),(1252,15054128489496454905885),(1253,96717976684280812919078941),(1255,1603340847749865477),(1263,210015244378174),(1264,194069977014277),(1266,9335169523762027266236),(1272,68727597416477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737533 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x26400582490e89 0x16ec4f08178815f 0x2fe04c856512ea 0x35e1da81870b75) (w 0x90c12382190f69 0x232206bc0d702ee 0x194c01686f3015e 0xed2016c711010a)) (q (w 0x582042c5310b76 0x2411940af8012 0x38600481b681b3 0x782073c00902e1) (w 0x2405d40e98012 0x2600480388177 0x1e243af80170659 0xb200bc5290a4e))) (q (q (w 0x9240c8402d873a 0x3ce0a882368073 0x26f40a982f70295 0x1d1208cc28300ca) (w 0x193405c86ed0132 0xc3958249018e 0xb7a05cc00b005a 0xc6401c89110232)) (q (w 0x250c0cb861c823b 0x5c05a81330082 0x10612480010132 0x4c602a893d0311) (w 0x624068819b1055 0x18ac1d2825d00aa 0x2cc03486450aea 0x104124844b018e)))) (q (q (q (w 0xb40a8800b023a 0x18dc0de86568083 0x46437b80bf0036 0xc2034c7350002) (w 0x1f5c1d580a902a6 0x35a018c02d0632 0xf1401886f7013a 0x10439a80690e42)) (q (w 0xb40dd81510172 0x32a018c0010016 0x192201cc0390232 0x6e38680010036) (w 0x2dc05a812b0085 0x1c3400081bb0c5e 0x1060ed83250492 0x104098809b0e11))) (q (q (w 0x76c00b801b074a 0x1c5412480390dd2 0x54400180310e16 0xb4079800b005a) (w 0xca42394017873a 0x5e1d680168037 0xc607283050e2d 0x20ec40a81ef03f1)) (q (w 0xb544be811b0866 0xe60dd872b0e42 0x199c25440318062 0x39438587170f6e) (w 0x213c01c80310006 0xb400b80030252 0x1c7c00e86f48063 0x4a4066401d8e52))))) (q (q (q (q (w 0x1f140e4864a8073 0x199c101808d0122 0x13841d4892b043a 0x12bc3754041819a) (w 0x334020801d0cce 0x760d580030252 0x1ff438582150e11 0xe409483ff109e)) (q (w 0x5c018801d0006 0x1c0c005c02d0016 0x7614b803e802f 0x24ba016c38f0175) (w 0x50424582a301c6 0xa0c09483e907c2 0x10bc37d884f0826 0x37c00d86e7085a))) (q (q (w 0x1c1411480030376 0x6e00b800b000a 0x1be400d800b0c8d 0x2c002401b8016) (w 0x6c1d983ff002e 0xbac01587068063 0x54400d80870016 0x130a00dc031002e)) (q (w 0x2443b685770fa2 0x191c00d80310352 0x14382401b8016 0x5a406c80e6800b) (w 0xcdc24582b88057 0x432018c283056e 0x1400b4039920a 0xa5c0e4403f8016)))) (q (q (q (w 0x41401882b30546 0x54400182830146 0xf644aa827a8063 0x183c38d87fb01f2) (w 0x50c07b85c50ba2 0x1bec01183c5085e 0xc00586ff0dfa 0xc4000821d002e)) (q (w 0x130400d80170016 0x2c37c803f064e 0x56404681e88047 0x1bec01c8351071a) (w 0x6c00b800b08aa 0x6e011803f0982 0x2c37e80fd0141 0x6c00b80238006))) (q (q (w 0x2c093401b807e 0xfa005c03f0036 0x2e00580170046 0x5e39583ad0df9) (w 0x6e39e83ad0e09 0x8e20e84210e31 0x1be2018c1ff022d 0x1d1c12c40398112)) (q (w 0x2540dd81850492 0x1060dd889c807f 0x10e37f83ad0e69 0x1a610c80c90da9) (w 0x21e00581d904d1 0x1c1c32b80dd0ded 0x33c08f883e8113 0x12742fd85190ade)))))) (q (q (q (q (q (w 0x924043409b8016 0x6c2043c09b012a 0x12742fd8519019e 0x25c05d409b8016) (w 0x191c424838f0c5a 0x22401283ad096e 0x1e4404d808d0132 0x1dac2fb85e10bf2)) (q (w 0x2c24e85fb0a32 0xeb41d086f8813b 0x26c04680990112 0x17ec28c876b013a) (w 0x26e0058017093a 0x27639083ad0df5 0x21e043809b0035 0x21e04387e90015))) (q (q (w 0x108c20f89330085 0x1c3a043c00b010e 0x15bc124883f022a 0x26e2f7875f0bf6) (w 0x23d2043c001010d 0x28e00587c302d6 0x24437680dd0c99 0x28a054c08d0132)) (q (w 0x2c059c4990f7e 0x1ca405480b2816f 0x26c04440b38016 0x28c04680990122) (w 0xeb424c85fb0a32 0x2cc14c815b0016 0x99437a40b9810e 0x2cc05c80b70132)))) (q (q (q (w 0x3ac29f40b3810e 0x1b9c10c88cb1052 0x17ec28c80a30132 0x1bf40ad80870932) (w 0x21e00581bb0166 0x1f0c2fd80f1022d 0x1c8c00b80a90932 0xc2051c0010016)) (q (w 0xc600081bb0a32 0xc42df84090045 0xa642fd85f10136 0x21c051800b0932) (w 0x1f7420483d68047 0x264292809d078e 0xa6401182650dee 0x2c1d680870146))) (q (q (w 0xde18880368047 0x1494076807b0e3d 0x99437a809910e6 0x14642b787310dbe) (w 0x2c00d84990bf6 0x8e04380230e52 0x14943e189b90df5 0xc4043407b8016)) (q (w 0x12642fd80230dfe 0x1d1c4e140318016 0x1b1403d80950fd2 0x2c38380250dfe) (w 0x8c37e80870062 0x96410780408047 0x44a1824900d2 0x23404c80888063))))) (q (q (q (q (w 0x40188043025e 0x15bc2bf876b0682 0x1d7c2fd85190a62 0x2c1d684990bde) (w 0x83c0ab40318046 0x6ec2b980010432 0x59412181568083 0x10430382591052)) (q (w 0x1464298857f025e 0x15bc0dd85730002 0x10600584990bf6 0xb401b81691005) (w 0xb602a83a701a2 0x1c1a034c6ff0081 0xc4034407b804a 0x1cc402040318046))) (q (q (w 0x19a011c0310046 0xc648c823f009a 0x1d4437880010051 0x2c01184990be2) (w 0x195c1d686468053 0xaf41a081388083 0x17ec0b2857f0a62 0x2c08884990c0e)) (q (w 0x40218023043a 0x9437b40298052 0x19e0aa896c809b 0x1c2c37c82650dd1) (w 0x6341cf80ac80d3 0x2640058223011a 0xcfc009809c810f 0x1040268383025a)))) (q (q (q (w 0x8c10e800b010e 0x4e0488099011a 0x15fc2b787ef007d 0x17ec2f785f700d2) (w 0x1c3436480390932 0xa400580990026 0x17ec28c84c28027 0x4c011800b0932)) (q (w 0x4e01b80308017 0x6ca011c3ab02a5 0xeac1d281c90a66 0x12cc32a40298632) (w 0x6c39887ed0156 0xc61ff800b0e0a 0x55414d804f0565 0xfe0058283014a))) (q (q (w 0x924027c18b0bdd 0x1d7c4a1800e80d3 0x1c1a043c49d0bde 0x81437c80870032) (w 0x19c40e843d0916 0xfc045828302aa 0x19200cc00b0062 0x1ed2011c0310046)) (q (w 0x7ec10f824711be 0x78c4e1825d0c8e 0x1b1424988e30352 0x12742fd85310afe) (w 0xc400c86ff0016 0x12c04f40198046 0x292018c00b0047 0x41a032c00b00e6))))))) (q (q (q (q (q (q (w 0x194002800b0032 0xdcc10b80088033 0x1ce005828302aa 0x162043c44b01e9) (w 0x14fa02cc0190896 0xf2c02c803f02aa 0x3a202cc00b0116 0x3440ae80550076)) (q (w 0x20dc020862d0156 0x10b42fb85e10182 0x64260806701b6 0x2074246803f0e0e) (w 0xe4005808b02aa 0x41c039849900b2 0x102402b403b8016 0x44c074801708b6))) (q (q (w 0x1d4075802f0212 0x8340558045032a 0xc9c41886070082 0x17ec2bf876d0a92) (w 0x2c00c81a9092e 0x2c083803b11c6 0xb8201dc031005f 0xd4432383e9085a)) (q (w 0x24bc19b80ab033a 0x213c00482b90916 0x6426082830826 0x19401d800b005e) (w 0x664b380ae8013 0x112c043811b0179 0x279421e8100805f 0xee00583a5036a)))) (q (q (q (w 0x2401282230ded 0x59c1af84c6807f 0x2c43b982a90016 0x9244a1883104b2) (w 0x1d7c2fd856f0afe 0x18a022c4990bde 0xecc00483510076 0x1c1c0588041076a)) (q (w 0x17e43c88025008a 0xfe004803f0932 0x4942c188d90079 0x16c44f0857f0ea2) (w 0xec39c403d8b76 0x1c0c1d9835106be 0x245201dc0090de6 0x1dec39c4057927a))) (q (q (w 0xec2b2863500ae 0x272a01dc2490e06 0x8422288fb0692 0xd8405a850313c2) (w 0x16ec22289ca80af 0x15c29785310afa 0x15c181800c80af 0x194c4a483610aca)) (q (w 0x1bcc12488f70076 0x1c0a006c72d0012 0x3401dc73b075a 0x52006c03f0002) (w 0x1d7c295879113be 0x23dc2ba85790afa 0x560d482491062 0x1cb400486f30002))))) (q (q (q (q (w 0xfc01d800d007e 0xfe3a98260801b 0x24085802f12e5 0x2c427804b0926) (w 0x24f4028818880af 0x144449863680a3 0xbc39e83a50382 0x13cc01f40598016)) (q (w 0x104c1d98059007f 0x2c427804b04c2 0x1954279818080b3 0x984004836100b2) (w 0x213c025802f00ae 0x151402340598016 0x704028404792ea 0x68a028c00b074a))) (q (q (w 0x195c1da85bb13c2 0x1cf439a863700a2 0x144279892a80a3 0x9842098059008e) (w 0x12c017811b00ae 0x25fa023c00b109e 0x13043a9403d807a 0x11e13083b3008e)) (q (w 0x31400a803f0e55 0x213c0258057008e 0x124c00183b304c2 0x2437340158016) (w 0x32023c015007f 0xf2011c00b0046 0x11c002835f0dfe 0x400680150046)))) (q (q (q (w 0x560058192801b 0x67a011c00b0155 0x2c0da403d8016 0x12e00580e0808f) (w 0x8b2028c00b0381 0x2c0e140578016 0x18e005844e80b3 0x29a032c00b01d1)) (q (w 0x2c07d40678016 0x1d6005814880e7 0x40a044c00b0115 0x2c0c1408b8016) (w 0x236308832e8017 0x140c0198021022a 0x253c41880b50336 0x127c3178055037a))) (q (q (w 0x15fc2b785310f12 0x424c85fb0be2 0x55404480090dd2 0xc43884091801a) (w 0x2460068091012b 0xbc38540998102 0x3404c87110006 0xbe00687130122)) (q (w 0x3404a8091880a 0xc043870a812b 0x12ac04a80910e22 0x3437c800d005e) (w 0x13c24e402f873a 0x2bc01e8014809f 0xca01ec0590242 0x5541248089126e)))))) (q (q (q (q (q (w 0x15fc24f862d00aa 0x52019c4990bf6 0x1d4025827311fa 0x1d5c37e83c70242) (w 0x20340dc847b0902 0x1e243af8033022a 0x17c42f787050ade 0x55424c84050bf6)) (q (w 0x224017803f0492 0xfe00287028067 0xc4019802f0e05 0x1c0a019c0810063) (w 0x12ac0438059827a 0xbc0198031007e 0xc602686f2805f 0xbc006839d0071))) (q (q (w 0x13603d87028067 0x2601780090066 0x36019800d0df1 0x3bc019802f0e0d) (w 0xfa004c009001a 0x1dbc0c7400d80f6 0x194c0088738805f 0x461248029005e)) (q (w 0x125436980690be9 0x924014802f04ca 0x3c37940118022 0x3a008c0110dde) (w 0x3e00887030dfe 0xbc32489f10e25 0x1c4437c82490052 0x2ba007c00f0dd2)))) (q (q (q (w 0x4ec0b480790976 0xe9400940118012 0x232009c05101a2 0x844286811f04ee) (w 0x1c24324894f00c2 0x4c004824904b2 0x1fa441880d30336 0x9242f887890ade)) (q (w 0x17ec2bf849f0c5e 0x15fc00084290932 0x92402784990bf6 0x17bc3af8943008a) (w 0x4a014c00f0932 0x1e5431a80118022 0xd7c39c80470492 0x83400887388067))) (q (q (w 0x159431a88470ef6 0x138438884ff0066 0x1e4406140118492 0xce2bb857d0f12) (w 0x18c008896f0ca5 0x3c01487110492 0x11437c40118012 0x3e0088703001e)) (q (w 0x2403180118016 0x1c2431880108053 0x3c00180290e16 0x12c00c400f8012) (w 0x661ce800e8023 0x4425c805f0365 0xb2c0bd806b09ba 0x66c036807f00fa))))) (q (q (q (q (w 0xc4c369825d041a 0x35424b85fb0afe 0x6412486e10c5a 0x18b402a8009001e) (w 0x1438287030dc2 0x1c0a002c2490032 0x6400282491156 0x84c1778076801f)) (q (w 0x1fe4041805d034a 0x112c1e283dd038e 0x10bc00780030dfa 0x1bfc37d80050956) (w 0xe00482490032 0x6a431888e900b1 0x2400c86fb0006 0xc004809c8007))) (q (q (w 0x3e011802c800b 0xa443e38465139d 0x1634047850d09a2 0x27044e5806106ae) (w 0x17c42df800f0c8e 0x16142fd857f0086 0x18b41e285ef0fde 0x17842fc87911092)) (q (w 0x1c1c25b84970bee 0x4001802f0df2 0x6c01787070742 0x4a007c0050006) (w 0xed431b83510056 0x10427f800310c6 0x17e43c880390162 0x341ce8003092e)))) (q (q (q (w 0x3c012873d0062 0x244c39c400d8006 0xc006873b0e06 0x16c0b48064801f) (w 0xee431a83010026 0x144082873b10c6 0x6638180118006 0x9743a18467139d)) (q (w 0x162c48382910bd2 0x15442cb89c508be 0xf1409b8557057e 0x241c0df80568037) (w 0x962d885bf0b5e 0x97c31a819b0025 0xc5c00d40138092 0x16c42df8531004a))) (q (q (w 0x1cb400080190b76 0xe432980130062 0x1cec00789550736 0x141e2800d0e06) (w 0x43c4f240138006 0xbb4226830312ca 0x1cec1cd80390026 0x1ce432980470e06)) (q (w 0x42009c003001a 0x194c00985cf0f22 0x1c0c39d839b0072 0x1c2008c003001a) (w 0x49413b85b5003e 0xd840308085016a 0xc439680110126 0x14007839b0072)))))))) (q (q (q (q (q (w 0xc00687030e76 0x1e4400c86528023 0xe4008857d0066 0x1cec39680050736) (w 0x3c018800d0e06 0x840a6400d8006 0x12d407f81cb0cba 0x1d440218327085e)) (q (w 0x16142fd85310be2 0x1e441e285ef0fde 0x3e00184970bf2 0x17ec2bf835f02e5) (w 0x1fbc2f887510f12 0xc2008c4970bde 0x340008011001e 0xf62007c003000a))) (q (q (w 0xe0c011833f04e6 0xb5c01382788023 0x10bc1ec88d100e6 0x96c0f385e90b0e) (w 0x104003876d04b2 0xf14193839d0022 0x16fc2fd857f0086 0x1e00184970be2)) (q (w 0x34003839d0099 0xc0078039000a 0x1e001803a800b 0x1a006c2471355) (w 0xbc0184005800a 0x118a003c0030e0e 0x1e1c0bf801d00de 0x14411f81050246)))) (q (q (q (w 0xe7401c80b10082 0x1cac001870702b6 0x402007c003000a 0x100401e80350502) (w 0x19c00a848d128e 0x2c40208047074a 0x56c1ce82990072 0x3c001808b00a6)) (q (w 0x1c1c002872b000e 0x14132872a800f 0xe2007c0030e0e 0x1c1c001839d12fe) (w 0x3c01885f90f22 0xc003400f8006 0x1c007873c800f 0x192003c0030932))) (q (q (w 0x15401b809700b6 0x5bc1218056801f 0x20dc3708049085e 0xe9c007862d001a) (w 0x17dc2f083ad0082 0x10c24c85fb0afe 0x360048003013a 0x844007c5551391)) (q (w 0x6940074011843e 0x4436986070486 0x17e43c8800d0fd2 0x1400b80430932) (w 0xe8401c40058006 0xc0038001000a 0x18c00580030076 0x600180390012))))) (w 0x4001839d0141 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h111 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2737533 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1461 21),(R Z2644 u123 123),Z3870⟩,⟨(R u65 Z437 65),(R u100 Z1751 100),(R u57 Z2928 57),Z4008⟩,⟨Z922,Z2011,(R (R Z3316 u96 96) u120 120),(R Z4128 u43 43)⟩,⟨(R u21 Z1130 21),Z2367,Z3620,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1515 32),(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨Z491,Z1811,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4029⟩,⟨Z969,(R u121 Z2106 121),Z3359,Z4147⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u111 (R u79 Z2418 79) 111),Z3708,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z141,Z1553,Z2799,Z3947⟩,⟨(R Z694 u16 16),(R u101 Z1889 101),Z3158,Z4081⟩,⟨Z1029,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3508,Z1029⟩,⟨(R u121 Z1268 121),(R Z2487 u108 108),Z3778,(R u121 Z1268 121)⟩⟩,⟨⟨Z290,Z1659,(R Z2855 u120 120),Z3989⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z3211,Z4100⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2342,Z3569,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1336 u122 122),(R Z2588 u122 122),Z3829,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1493 85),(R u100 Z2676 100),Z3876⟩,⟨(R u65 Z450 65),Z1755,(R u121 Z2941 121),Z4014⟩,⟨Z927,(R Z2033 u36 36),Z3322,Z4133⟩,⟨(R u21 Z1141 21),Z2371,Z3641,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1519,(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z503,(R u100 Z1850 100),Z3105,Z4036⟩,⟨Z989,Z2135,Z3433,Z4152⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u111 Z2425 111),Z3715,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u32 (R u27 Z1560 27) 32),Z2806,Z3952⟩,⟨Z720,(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4085⟩,⟨Z1038,(R u111 (R u101 Z2313 101) 111),Z3515,Z1038⟩,⟨Z1288,Z2537,Z3786,Z1288⟩⟩,⟨⟨Z333,(R u37 (R u1 Z1678 1) 37),(R u56 Z2869 56),Z3995⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4115⟩,⟨(R u21 Z1080 21),Z2346,Z3575,(R u21 Z1080 21)⟩,⟨(R Z1340 u122 122),(R Z2593 u122 122),Z3833,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1503 32),(R u100 Z2683 100),Z3880⟩,⟨(R u12 Z471 12),(R (R (R Z1787 u3 3) u36 36) u43 43),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4020⟩,⟨Z933,(R u100 Z2050 100),Z3328,Z4138⟩,⟨Z1154,Z2375,Z3651,Z1154⟩⟩,⟨⟨(R u65 Z70 65),Z1533,(R u56 Z2765 56),Z3910⟩,⟨(R Z507 u76 76),(R (R u100 Z1866 100) u108 108),(R u57 Z3117 57),Z4041⟩,⟨Z1001,(R Z2142 u58 58),Z3439,Z4158⟩,⟨Z1220,(R u111 Z2429 111),Z3759,Z1220⟩⟩,⟨⟨(R u100 Z180 100),(R u79 Z1595 79),(R u56 Z2814 56),Z3956⟩,⟨(R u79 Z805 79),(R u37 Z1906 37),Z3188,Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2329,Z3522,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3792,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z344 79),(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2883 56) u64 64),Z3999⟩,⟨Z897,(R u37 Z1961 37),(R Z3259 u123 123),Z4119⟩,⟨(R u85 Z1106 85),Z2355,Z3602,(R u85 Z1106 85)⟩,⟨Z1435,(R (R Z2616 u52 52) u59 59),Z3859,Z1435⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1511 32),(R u100 Z2693 100),Z3884⟩,⟨(R u12 Z475 12),(R u100 Z1799 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4025⟩,⟨Z943,(R u121 Z2093 121),Z3339,Z4142⟩,⟨Z1180,(R u111 Z2413 111),Z3668,Z1180⟩⟩,⟨⟨(R u65 Z118 65),Z1545,Z2770,Z3941⟩,⟨(R u79 Z645 79),(R u37 Z1874 37),(R u121 Z3137 121),Z4045⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2166 u108 108) u122 122),Z3491,Z4165⟩,⟨Z1235,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3763,Z1235⟩⟩,⟨⟨Z284,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2849,Z3981⟩,⟨Z830,(R u37 Z1911 37),(R Z3206 u122 122),Z4093⟩,⟨(R u85 Z1065 85),Z2335,Z3563,(R u85 Z1065 85)⟩,⟨Z1317,Z2577,Z3823,Z1317⟩⟩,⟨⟨Z401,(R Z1734 u36 36),(R u57 Z2924 57),Z4003⟩,⟨Z903,(R u101 Z1987 101),Z3302,(R Z4124 u43 43)⟩,⟨(R u85 Z1111 85),Z2361,Z3616,(R u85 Z1111 85)⟩,⟨Z1447,Z2636,Z3863,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u85 Z1475 85),(R Z2645 u123 123),Z3873⟩,⟨(R u65 Z440 65),(R u100 Z1752 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4011⟩,⟨Z923,(R u56 Z2019 56),Z3317,(R Z4130 u43 43)⟩,⟨(R u21 Z1131 21),Z2368,Z3632,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1516 32),(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨Z492,Z1817,(R (R Z3100 u122 122) u123 123),Z4031⟩,⟨Z972,(R u121 Z2109 121),Z3372,Z4148⟩,⟨(R u32 Z1193 32),(R u111 Z2420 111),Z3710,(R u32 Z1193 32)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 (R u27 Z1554 27) 32),(R Z2800 u120 120),Z3948⟩,⟨(R Z695 u16 16),(R u101 Z1890 101),Z3168,Z4082⟩,⟨Z1030,(R u111 (R u101 Z2304 101) 111),Z3509,Z1030⟩,⟨(R u121 Z1271 121),Z2488,Z3780,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z295 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4101⟩,⟨Z1076,Z2343,Z3570,Z1076⟩,⟨(R Z1337 u122 122),(R Z2589 u122 122),Z3830,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1496,Z2677,Z3877⟩,⟨(R Z455 u75 75),Z1758,(R u121 Z2942 121),Z4015⟩,⟨Z929,(R u100 Z2042 100),Z3323,Z4134⟩,⟨(R u21 Z1142 21),Z2372,Z3644,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1520,(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨Z504,(R u100 Z1854 100),(R u57 Z3106 57),Z4037⟩,⟨Z990,(R (R Z2138 u44 44) u58 58),Z3434,Z4153⟩,⟨(R u56 Z1201 56),(R u111 (R u79 Z2426 79) 111),Z3747,(R u56 Z1201 56)⟩⟩,⟨⟨Z173,(R u32 Z1562 32),(R u56 Z2811 56),Z3953⟩,⟨Z721,(R u101 Z1898 101),(R (R Z3184 u58 58) u64 64),Z4086⟩,⟨Z1039,(R u111 (R u101 Z2316 101) 111),Z3517,Z1039⟩,⟨Z1305,Z2541,Z3787,Z1305⟩⟩,⟨⟨(R u79 Z334 79),(R u101 (R u65 Z1692 65) 101),(R u56 Z2875 56),Z3996⟩,⟨Z883,Z1957,Z3239,Z4116⟩,⟨(R u21 Z1081 21),Z2348,Z3577,(R u21 Z1081 21)⟩,⟨(R u27 (R u11 Z1355 11) 27),Z2594,Z3835,(R u27 (R u11 Z1355 11) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1504 32),(R u100 Z2687 100),Z3881⟩,⟨(R u12 Z472 12),(R u100 Z1796 100),Z3052,Z4021⟩,⟨Z934,(R u100 Z2055 100),Z3331,Z4139⟩,⟨(R u85 Z1159 85),Z2379,Z3661,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1536,(R u56 Z2766 56),Z3912⟩,⟨(R u12 (R u11 Z567 11) 12),(R (R u100 Z1868 100) u108 108),(R u57 Z3118 57),Z4042⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3454,Z4159⟩,⟨(R (R Z1232 u96 96) u120 120),Z2435,Z3760,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u100 Z183 100),(R u79 Z1599 79),(R u56 Z2815 56),Z3958⟩,⟨(R u79 Z807 79),(R u37 Z1907 37),Z3198,Z4090⟩,⟨(R u85 Z1060 85),Z2330,Z3524,(R u85 Z1060 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3816,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z369,Z1712,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4000⟩,⟨Z898,(R u37 Z1970 37),Z3291,Z4121⟩,⟨(R u85 Z1107 85),Z2356,Z3613,(R u85 Z1107 85)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2618 u52 52) u59 59),Z3860,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1512 32),Z2700,Z3885⟩,⟨Z478,(R u100 Z1800 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4026⟩,⟨(R u27 Z945 27),(R u121 Z2096 121),Z3341,Z4143⟩,⟨Z1182,(R u111 Z2414 111),Z3670,Z1182⟩⟩,⟨⟨(R u65 Z126 65),Z1546,Z2778,Z3942⟩,⟨(R u79 Z647 79),(R u37 Z1875 37),(R u121 Z3138 121),Z4047⟩,⟨Z1017,(R (R Z2167 u108 108) u122 122),Z3495,Z4166⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z287,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2850,Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R Z3207 u122 122),Z4097⟩,⟨(R u85 Z1066 85),Z2339,Z3564,(R u85 Z1066 85)⟩,⟨Z1325,Z2579,Z3826,Z1325⟩⟩,⟨⟨Z403,(R Z1735 u36 36),(R u57 Z2925 57),Z4004⟩,⟨Z904,(R u111 (R u101 Z1995 101) 111),(R (R Z3312 u96 96) u120 120),(R Z4125 u43 43)⟩,⟨(R u85 Z1112 85),Z2362,Z3617,(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2639,Z3864,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),(R Z2646 u123 123),Z3874⟩,⟨(R u65 Z441 65),(R u100 Z1753 100),(R u121 Z2939 121),Z4012⟩,⟨Z924,(R u56 Z2025 56),Z3318,(R Z4131 u43 43)⟩,⟨(R u21 Z1133 21),Z2369,Z3635,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1517,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z495,(R u100 Z1847 100),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4032⟩,⟨Z981,Z2112,Z3417,Z4149⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u111 (R u79 Z2421 79) 111),Z3712,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1557 32),(R Z2802 u120 120),Z3950⟩,⟨(R Z697 u16 16),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),(R Z4083 u43 43)⟩,⟨Z1036,(R u101 Z2310 101),Z3510,Z1036⟩,⟨(R u121 Z1280 121),(R u57 Z2490 57),Z3783,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 (R u1 Z1672 1) 37),(R u56 Z2862 56),Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1938 101),(R (R Z3233 u59 59) u64 64),Z4102⟩,⟨(R u21 Z1077 21),Z2344,Z3572,(R u21 Z1077 21)⟩,⟨(R Z1338 u122 122),(R Z2591 u122 122),Z3831,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,(R u100 Z2681 100),Z3878⟩,⟨Z459,Z1763,(R u121 Z2943 121),Z4016⟩,⟨Z930,(R u100 Z2044 100),Z3325,Z4135⟩,⟨(R u21 Z1143 21),Z2373,Z3645,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1525,Z2753,(R Z3908 u43 43)⟩,⟨Z505,(R u100 Z1863 100),(R u57 Z3111 57),Z4039⟩,⟨Z992,(R (R Z2140 u44 44) u58 58),Z3436,Z4156⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u111 (R u79 Z2427 79) 111),Z3756,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u100 Z174 100),(R u27 Z1566 27),(R u56 Z2812 56),Z3954⟩,⟨Z722,(R u101 (R Z1904 u69 69) 101),Z3186,Z4087⟩,⟨Z1041,(R u111 (R u101 Z2317 101) 111),Z3519,Z1041⟩,⟨(R Z1309 u28 28),Z2551,Z3789,(R Z1309 u28 28)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3997 u43 43)⟩,⟨Z894,Z1958,(R u111 Z3245 111),Z4117⟩,⟨(R u21 Z1083 21),Z2349,Z3578,(R u21 Z1083 21)⟩,⟨(R u27 (R u11 Z1358 11) 27),Z2610,Z3854,(R u27 (R u11 Z1358 11) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,Z2688,Z3882⟩,⟨(R u12 Z473 12),(R u100 Z1797 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4023⟩,⟨Z936,Z2064,Z3333,Z4140⟩,⟨(R u85 Z1166 85),(R u111 Z2409 111),Z3663,(R u85 Z1166 85)⟩⟩,⟨⟨Z87,Z1543,(R u56 Z2767 56),Z3915⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R u100 Z1869 100) u108 108),Z3129,Z4043⟩,⟨(R (R Z1013 u28 28) u52 52),Z2148,Z3456,Z4160⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3761,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1608 32),Z2824,Z3959⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),Z3200,Z4091⟩,⟨(R u85 Z1061 85),Z2332,Z3525,(R u85 Z1061 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3817,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z372,Z1729,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4001⟩,⟨Z899,(R u101 Z1985 101),Z3293,Z4122⟩,⟨(R u85 Z1108 85),Z2358,Z3614,(R u85 Z1108 85)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R Z2619 u52 52) u59 59),Z3861,(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1513 32),(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z479,(R u100 Z1801 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4027⟩,⟨(R u27 Z954 27),(R u121 Z2100 121),Z3351,Z4145⟩,⟨(R u32 Z1187 32),(R u111 (R u79 Z2415 79) 111),Z3694,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1547 u96 96),Z2796,Z3943⟩,⟨(R Z669 u69 69),(R u37 Z1882 37),(R u121 Z3143 121),Z4048⟩,⟨Z1023,(R Z2168 u122 122),Z3500,Z4167⟩,⟨(R u57 Z1242 57),(R u111 Z2464 111),Z3775,(R u57 Z1242 57)⟩⟩,⟨⟨Z288,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2851,Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R Z3209 u122 122),Z4098⟩,⟨(R u85 Z1068 85),Z2340,Z3566,(R u85 Z1068 85)⟩,⟨Z1326,Z2583,Z3827,Z1326⟩⟩,⟨⟨Z404,(R u100 Z1749 100),(R u57 Z2926 57),Z4006⟩,⟨Z906,(R u101 Z1996 101),(R (R Z3314 u96 96) u120 120),(R Z4126 u43 43)⟩,⟨Z1128,Z2365,Z3618,Z1128⟩,⟨(R u21 Z1452 21),(R Z2641 u123 123),Z3866,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1490 85),Z2675,Z3875⟩,⟨(R u65 Z449 65),(R u100 Z1754 100),(R u121 Z2940 121),Z4013⟩,⟨Z925,(R u56 Z2031 56),Z3321,(R Z4132 u43 43)⟩,⟨(R u21 Z1140 21),Z2370,Z3639,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1518,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z502,(R u100 Z1848 100),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4033⟩,⟨(R Z983 u91 91),Z2117,Z3432,Z4151⟩,⟨(R u32 Z1199 32),(R u111 (R u79 Z2424 79) 111),Z3713,(R u32 Z1199 32)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 (R u27 Z1558 27) 32),(R Z2803 u120 120),(R Z3951 u43 43)⟩,⟨Z703,(R u101 Z1894 101),(R (R Z3180 u58 58) u64 64),(R Z4084 u43 43)⟩,⟨Z1037,(R u101 Z2311 101),Z3512,Z1037⟩,⟨(R Z1282 u91 91),(R u121 Z2516 121),Z3784,(R Z1282 u91 91)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1677 1) 37),(R u56 Z2863 56),Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1939 101),(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4114 u43 43)⟩,⟨(R u21 Z1078 21),Z2345,Z3574,(R u21 Z1078 21)⟩,⟨(R Z1339 u122 122),(R Z2592 u122 122),Z3832,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1501 32),Z2682,Z3879⟩,⟨(R u12 Z470 12),Z1765,(R u121 Z2944 121),Z4017⟩,⟨Z932,(R u100 Z2048 100),Z3327,Z4136⟩,⟨(R u21 Z1144 21),Z2374,Z3649,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1532,(R u56 Z2764 56),Z3909⟩,⟨(R Z506 u76 76),(R (R u100 Z1865 100) u108 108),(R u57 Z3112 57),(R Z4040 u43 43)⟩,⟨Z995,(R (R Z2141 u44 44) u58 58),Z3437,Z4157⟩,⟨Z1214,(R u111 (R u79 Z2428 79) 111),Z3758,Z1214⟩⟩,⟨⟨(R u100 Z177 100),(R u27 Z1571 27),(R u56 Z2813 56),Z3955⟩,⟨Z723,Z1905,Z3187,Z4088⟩,⟨(R u21 Z1044 21),(R u101 Z2320 101),Z3521,(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2560,Z3791,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3998 u43 43)⟩,⟨Z896,(R u37 Z1959 37),Z3246,Z4118⟩,⟨(R u21 Z1085 21),Z2352,Z3579,(R u21 Z1085 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3858,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1510,(R u100 Z2689 100),Z3883⟩,⟨(R u12 Z474 12),(R u100 Z1798 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4024 u43 43)⟩,⟨(R u27 Z941 27),(R u57 Z2070 57),Z3337,Z4141⟩,⟨(R u85 Z1168 85),(R u111 (R u79 Z2412 79) 111),Z3665,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1544,(R u56 Z2768 56),Z3917⟩,⟨Z618,(R (R u100 Z1870 100) u108 108),(R u121 Z3132 121),Z4044⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2164 u108 108) u122 122),Z3458,Z4161⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3762,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2832,Z3960⟩,⟨Z818,(R u37 Z1910 37),(R Z3205 u122 122),Z4092⟩,⟨(R u85 Z1064 85),Z2333,Z3540,(R u85 Z1064 85)⟩,⟨Z1316,(R (R Z2567 u52 52) u58 58),Z3820,Z1316⟩⟩,⟨⟨Z400,Z1732,(R u57 Z2923 57),Z4002⟩,⟨Z901,(R u111 (R u101 Z1986 101) 111),Z3296,Z4123⟩,⟨(R u85 Z1109 85),Z2359,Z3615,(R u85 Z1109 85)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z2630,Z3862,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1514 32),(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨(R Z484 u9 9),Z1808,Z3096,Z4028⟩,⟨(R Z959 u3 3),(R u121 Z2102 121),Z3357,Z4146⟩,⟨(R u32 Z1190 32),(R u111 (R u79 Z2417 79) 111),Z3707,(R u32 Z1190 32)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1550 u96 96),Z2797,Z3944⟩,⟨Z671,(R u37 (R Z1888 u5 5) 37),(R u121 Z3144 121),Z4049⟩,⟨Z1026,(R (R Z2169 u108 108) u122 122),Z3505,Z1026⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u111 Z2469 111),Z3776,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z289,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2853 u120 120),Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R Z3210 u122 122),Z4099⟩,⟨(R u85 Z1073 85),Z2341,Z3568,(R u85 Z1073 85)⟩,⟨Z1328,Z2586,Z3828,Z1328⟩⟩,⟨⟨Z405,(R u100 Z1750 100),(R u57 Z2927 57),Z4007⟩,⟨Z908,(R u111 (R u101 Z1998 101) 111),(R (R Z3315 u96 96) u120 120),(R Z4127 u43 43)⟩,⟨Z1129,Z2366,Z3619,Z1129⟩,⟨(R u21 Z1456 21),(R Z2642 u123 123),Z3868,(R u21 Z1456 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
