import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 128105521160329) (lf 14966972559) (lf 16980484301)) (node (node (lf 112709673787525) (lf 139653412798566) (lf 112709673787525) (lf 112709673787525)) (lf 11879702697) (lf 51682885550102) (lf 16980549813)) (node (lf 5838659591) (lf 68723570860085) (lf 53332690034775) (lf 3187075)) (node (lf 1859747) (lf 118211393151111) (lf 9003074085041038983332) (lf 3293533))) (node (node (node (lf 2483101701) (lf 15772057652) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 15101206673) (lf 17114718415)) (node (lf 1187857) (lf 837768498751226002) (lf 136904298930391) (lf 16711884985)) (node (lf 1794203) (lf 516143) (lf 140202699612375) (lf 3178789)) (node (lf 125905692598437) (lf 57179973926920) (lf 9076870068535266394278) (lf 3244399))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 8043744303020015894674) (lf 1908913)) (node (lf 5570224147) (lf 9002857885867424759972) (lf 14832853147) (lf 2072701)) (node (lf 10805797015) (lf 4026925088) (lf 53332488618016) (lf 3178801)) (node (lf 6912548903) (lf 1053962173398220994) (lf 15638257893) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 134704738771093) (lf 2023651)) (node (lf 10182981059645083369476) (lf 1531963) (lf 123709890978005) (lf 69827176546366)) (node (lf 270353) (lf 117111747289221) (lf 55531981545509) (lf 3162443)) (node (lf 468400752277372964) (lf 15906480269) (lf 1941739) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 6510223439) (lf 130307497500845)) (node (node (lf 13758472325) (lf 16913358972) (lf 13758472325) (lf 13758472325)) (lf 11879686289) (lf 122610110881943) (lf 17114800375)) (node (lf 2214780949) (lf 68723570810925) (lf 69825498701903) (lf 3260675)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 61029808365607) (lf 3277151))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 6107603027) (lf 140203773452463)) (node (lf 6493974569610265067656) (lf 32988906012708) (lf 136354476007638) (lf 8389615707)) (node (lf 14698111123) (lf 8523341871) (lf 14967038159) (lf 3326245)) (node (lf 99517413499013) (lf 745551) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 46734814781461) (lf 1007699)) (node (lf 12013707411) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 68726792364093)) (node (lf 10805764239) (lf 1859779) (lf 15101272273) (lf 3277117)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 15638257833) (lf 138548129792016))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 16040452263) (lf 8117540287063797563540) (lf 2056403)) (node (lf 12147925125) (lf 8254906427) (lf 16980353243) (lf 17114783983)) (node (lf 1319057) (lf 1026932878448541828) (lf 468429893160960036) (lf 3293515)) (node (lf 97318121824421) (lf 6376005711) (lf 1941613) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 483373) (lf 6510223377) (lf 69826438291503)) (node (node (lf 9731956871) (lf 139654620758136) (lf 9731956871) (lf 9731956871)) (lf 434227) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 2147663892) (lf 16980091067) (lf 12913288357932669026382) (lf 3326223)) (node (lf 55528894341157) (lf 5436399625) (lf 495453140528414758) (lf 3309923))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 6107586579) (lf 16040960177)) (node (lf 7674638256168252850312) (lf 103916265447603) (lf 6241869907) (lf 114248139091603012690067514)) (node (lf 14832328845) (lf 4228358193) (lf 1843297) (lf 3309863)) (node (lf 8412526040113757855906) (lf 1679555) (lf 57731273498665) (lf 3342715))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 46734747664404) (lf 679987)) (node (lf 1220629) (lf 4161159206) (lf 68725718605909) (lf 563017030879117372)) (node (lf 12819062935) (lf 5167947781) (lf 1859683) (lf 3293509)) (node (lf 127005338427527) (lf 14027432133) (lf 136904835899561) (lf 12080021539))) (node (node (node (lf 2751537157) (lf 15772450916) (lf 2751537157) (lf 2751537157)) (lf 1450033) (lf 9003002018649834291348) (lf 1728691)) (node (lf 954862087049461892) (lf 12819325083) (lf 15101305037) (lf 17114833121)) (node (lf 1335331) (lf 6912860231) (lf 130307766132933) (lf 3293521)) (node (lf 128104984289447) (lf 7449862223) (lf 68726792233005) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 14027448465) (lf 13503584176538449985582)) (node (lf 11745222791) (lf 417811) (lf 9076798002144061472918) (lf 16712130745)) (node (lf 155037179535378) (lf 1135011022429913260) (lf 123710025162959) (lf 3293461)) (node (lf 88255274378863047984037892) (lf 7046995977) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 14295916691) (lf 1941737)) (node (lf 3422724115) (lf 103916265447589) (lf 6376087579) (lf 17114816731)) (node (lf 990895282853200020) (lf 4161241136) (lf 53332555735073) (lf 3244331)) (node (lf 1368103) (lf 1794255) (lf 8121032805) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 134705007239381) (lf 2007267)) (node (lf 3556941829) (lf 136901614280873) (lf 68725718556749) (lf 9335178535360133824700)) (node (lf 999903581619568782) (lf 55531042086981) (lf 8634112179769926238370) (lf 3227975)) (node (lf 22542605918217) (lf 15906480325) (lf 893035) (lf 14228414548))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 3288702993) (lf 52232641372183) (lf 16712114389)) (node (lf 188423) (lf 9224227824150620029082) (lf 16980353237) (lf 2072801)) (node (lf 811043) (lf 56630687948871) (lf 9003074085041039229092) (lf 3277139)) (node (lf 101716705222821) (lf 14966972615) (lf 110016824868412175078228012) (lf 17046986878))))) (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 6789194545579406164104) (lf 16040714383) (lf 15906480301)) (node (node (lf 11611021453) (lf 16643981419) (lf 11611021453) (lf 11611021453)) (lf 11879702673) (lf 119311441748167) (lf 16443547861)) (node (lf 14429642899) (lf 4094074925) (lf 69825498701915) (lf 3195139)) (node (lf 1351717) (lf 127007486173319) (lf 1892455) (lf 3342685))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 1008921229322190992) (lf 17114718383)) (node (lf 44532435656713) (lf 1482805) (lf 136904298930389) (lf 9187586568371679461560)) (node (lf 14698111123) (lf 1040447) (lf 14967070935) (lf 3195173)) (node (lf 99517145063557) (lf 57179973910536) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 1744981) (lf 1712305)) (node (lf 3025491222364862709779) (lf 9002857885867424759956) (lf 16846151899) (lf 68727732019293)) (node (lf 10805797007) (lf 1614019) (lf 15101321433) (lf 3211569)) (node (lf 56627600613383) (lf 1679437) (lf 136904835916005) (lf 126453501706256))) (node (node (node (lf 1140924423) (lf 15033262176) (lf 1140924423) (lf 1140924423)) (lf 11879702671) (lf 134705007206597) (lf 2023635)) (node (lf 12147925139) (lf 4228358203) (lf 15101305051) (lf 69827176415294)) (node (lf 6509830161) (lf 125907840311429) (lf 59930162274341) (lf 3195211)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 1958123) (lf 15301640227)))) (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 53331750412305) (lf 9298226494919463764140)) (node (node (lf 13758734477) (lf 17046683755) (lf 13758734477) (lf 13758734477)) (lf 11879653521) (lf 135804250415303) (lf 16712130791)) (node (lf 1543675913) (lf 11658900734477227950124) (lf 69825364451415) (lf 3293443)) (node (lf 55528894308389) (lf 5436399685) (lf 56631493189671) (lf 3293535))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 5704933395) (lf 131407143362735)) (node (lf 7674566190327676371080) (lf 32988906012692) (lf 136354476007636) (lf 8389615675)) (node (lf 12684894363) (lf 17114325179) (lf 17114587351) (lf 3162407)) (node (lf 125906229502117) (lf 876635) (lf 1908841) (lf 3187075))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 51132995510293) (lf 1007667)) (node (lf 12013723795) (lf 4228276263) (lf 1810525) (lf 68727664902236)) (node (lf 12819112087) (lf 1613893) (lf 15101272225) (lf 3350935)) (node (lf 96218610196615) (lf 6241755205) (lf 136904835915945) (lf 139647641436176))) (node (node (node (lf 1140924421) (lf 139653010145376) (lf 1140924421) (lf 1140924421)) (lf 16040583343) (lf 9003002018649834406036) (lf 2056371)) (node (lf 14295408773) (lf 4501284810151336230938) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 1843361) (lf 1026937276495052932) (lf 486444291670442020) (lf 3342667)) (node (lf 101716168335525) (lf 7449747535) (lf 68726792429645) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 483375) (lf 12396644407632502292496) (lf 61029808201775)) (node (node (lf 11745239183) (lf 139654889193596) (lf 11745239183) (lf 11745239183)) (lf 3959857203) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 1476558856) (lf 12685058221) (lf 12913288357382577635406) (lf 3178773)) (node (lf 55528357404677) (lf 7047012361) (lf 468430992672604198) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 12470404365078758055954) (lf 1958121)) (node (lf 7674638256168252833928) (lf 101716973740197) (lf 8255152219) (lf 17114833147)) (node (lf 14832607387) (lf 4228358177) (lf 53332690051153) (lf 3326247)) (node (lf 8412490009117514285188) (lf 1794253) (lf 8121032807) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 50583239688212) (lf 67076786634802)) (node (lf 3556941843) (lf 4161159190) (lf 53332555767885) (lf 68726725247036)) (node (lf 12819062927) (lf 6778691653) (lf 6913040483) (lf 3342661)) (node (lf 783718705347707014) (lf 14832771277) (lf 16712016041) (lf 12080930868))) (node (node (node (lf 2751602697) (lf 136354743648356) (lf 2751602697) (lf 2751602697)) (lf 3288719401) (lf 1761367) (lf 9224480056518695862450)) (node (lf 1237015) (lf 16845889723) (lf 16980386013) (lf 2089209)) (node (lf 303139) (lf 6912925767) (lf 128108474179749) (lf 3342673)) (node (lf 101716168335497) (lf 14027448519) (lf 13429788191944845590604) (lf 16912449571)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 15101206733) (lf 17114718439)) (node (lf 13892706439) (lf 12550840499) (lf 9076798001593970114710) (lf 16712114409)) (node (lf 155037179789339) (lf 1564735) (lf 15101321431) (lf 3162395)) (node (lf 88255274414894044026257412) (lf 57179973926980) (lf 127008828350631) (lf 3342701))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 14698602707) (lf 1941713)) (node (lf 5570207763) (lf 101716973625493) (lf 14967087323) (lf 17114816699)) (node (lf 990895282853200012) (lf 4161241120) (lf 53332622934096) (lf 3260715)) (node (lf 3154452519) (lf 1925327) (lf 66527500738601) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 121510599237781) (lf 2007251)) (node (lf 5704425477) (lf 12416614568) (lf 12839366271999406669900) (lf 2089087)) (node (lf 999903581619536014) (lf 55531042021381) (lf 1876069) (lf 3260743)) (node (lf 26940786663433) (lf 13758931085) (lf 909419) (lf 14362001443))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 3288670225) (lf 51682885648454) (lf 16712114357)) (node (lf 5838659591) (lf 1548349) (lf 16980353229) (lf 2040033)) (node (lf 1351843) (lf 56630687883271) (lf 8707908163813707907236) (lf 3342675)) (node (lf 101716168319113) (lf 16040714439) (lf 16980484325) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 139104127590605)) (node (node (lf 13758505101) (lf 16644923512) (lf 13758505101) (lf 13758505101)) (lf 97318390276241) (lf 122610110881991) (lf 16443547829)) (node (lf 14429642887) (lf 8389107765) (lf 53332690001999) (lf 3227907)) (node (lf 29140078370853) (lf 127008023044231) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 1409392645) (lf 138550545711156) (lf 1409392645) (lf 1409392645)) (lf 1532067) (lf 1728595) (lf 16040714415)) (node (lf 44533509398537) (lf 29140480991253) (lf 123159866687700) (lf 2056315)) (node (lf 14698373275) (lf 8523341871) (lf 17114587355) (lf 3227941)) (node (lf 125906229469349) (lf 647245) (lf 9076843046387410583718) (lf 3309935))) (node (node (node (lf 4764803079) (lf 14227955796) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 51132995625029) (lf 1071986469257216176)) (node (lf 10134659219) (lf 9002839869819446395028) (lf 14698569883) (lf 68727732019261)) (node (lf 12819112091) (lf 1630403) (lf 15101321425) (lf 3309873)) (node (lf 6912598055) (lf 5436448837) (lf 128108608659625) (lf 15771762704))) (node (node (node (lf 2751537159) (lf 15772418144) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 121510330671253) (lf 2023603)) (node (lf 14295408787) (lf 4094124083) (lf 139103053766869) (lf 69826371108926)) (node (lf 794657) (lf 125908377182341) (lf 486445941139456068) (lf 3244363)) (node (lf 468400752277372936) (lf 1695823) (lf 1925347) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 6510223437) (lf 1957999)) (node (node (lf 918828891648401540) (lf 17047576702) (lf 918828891648401540) (lf 918828891648401540)) (lf 797232803100295312) (lf 119311441649815) (lf 16712130775)) (node (lf 2214780937) (lf 12685107381) (lf 69825364418639) (lf 3326211)) (node (lf 55528088969221) (lf 7047012421) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 6107619411) (lf 140203773255855)) (node (lf 7674638247921714299016) (lf 29140413874196) (lf 1794139) (lf 8523833435)) (node (lf 10403094669) (lf 17114325167) (lf 17114587343) (lf 3211559)) (node (lf 125906229436549) (lf 1486246157188972620) (lf 66527500755045) (lf 3219847))) (node (node (node (lf 10134560903) (lf 139652204838996) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 50583239802948) (lf 811091)) (node (lf 14161240211) (lf 3422871575) (lf 53332555817045) (lf 68727664902204)) (node (lf 14966595727) (lf 5704884293) (lf 15101206689) (lf 3178821)) (node (lf 127005338443943) (lf 7315497029) (lf 16712016101) (lf 11274616867))) (node (node (node (lf 2751537157) (lf 126459138850916) (lf 2751537157) (lf 2751537157)) (lf 16040452239) (lf 9002984002601856041108) (lf 1859795)) (node (lf 14295670933) (lf 12685107379) (lf 139103322218709) (lf 17114833145)) (node (lf 15100813457) (lf 1630279) (lf 486445941139210276) (lf 3178833)) (node (lf 92919941079177) (lf 6375989319) (lf 68726792429613) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (lf 876603) (lf 15101206735) (lf 69826438094895)) (node (lf 13892722831) (lf 3557187603) (lf 9076798002144061571222) (lf 2039929)) (node (lf 2147663880) (lf 16980091061) (lf 123710025195735) (lf 3227925)) (node (lf 55528894275589) (lf 7047094341) (lf 495453140528185382) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1925315) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 14430150867) (lf 1958097)) (node (lf 1204243) (lf 101716973740181) (lf 6376087635) (lf 16980599003)) (node (lf 846764701211852940) (lf 4228259873) (lf 53332690051105) (lf 3162411)) (node (lf 8412526037914533249156) (lf 1925325) (lf 66527500754985) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 121510330785989) (lf 2023669)) (node (lf 5704425491) (lf 3355754518) (lf 68725987057749) (lf 16980598973)) (node (lf 999887088542466190) (lf 5704818693) (lf 13060772241828668530722) (lf 3162439)) (node (lf 1384489) (lf 15906513101) (lf 1117020816129425576) (lf 1597603))) (node (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 3288719377) (lf 52232641470535) (lf 16980582645)) (node (lf 188435) (lf 12550824091) (lf 139103053717709) (lf 2089185)) (node (lf 319523) (lf 5839052807) (lf 130307497435301) (lf 3162451)) (node (lf 128105521160359) (lf 14966989007) (lf 13429720636300764741676) (lf 16912769148)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 123709085556881) (lf 16040911055)) (node (lf 13892968591) (lf 12148170899) (lf 123709622509781) (lf 16712114361)) (node (lf 1269907) (lf 516155) (lf 15101321423) (lf 3195163)) (node (lf 99517413531813) (lf 43985163288584) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 14430134419) (lf 1941681)) (node (lf 1812127763) (lf 103915996881045) (lf 14832853203) (lf 16846119099)) (node (lf 990895282450497676) (lf 34088887386144) (lf 53332622934048) (lf 3309867)) (node (lf 56628003282983) (lf 1794243) (lf 7047258153) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 134704738771141) (lf 2007219)) (node (lf 5704687637) (lf 16644513972) (lf 12839492374438441861196) (lf 69826438225983)) (node (lf 999903581216882830) (lf 11953940565911115702276) (lf 59930162520133) (lf 3293511)) (node (lf 57727649128487) (lf 15906611405) (lf 876643) (lf 14362632278))) (node (node (node (lf 92368171745412) (lf 136354877866086) (lf 92368171745412) (lf 92368171745412)) (lf 11215841098488869093392) (lf 51682885648406) (lf 16980549861)) (node (lf 712727) (lf 4094124085) (lf 9298167940976811344076) (lf 139654890193120)) (node (lf 1368227) (lf 12027736550504854511622) (lf 9003056068993060733092) (lf 3178845)) (node (lf 128105521160357) (lf 13893165199) (lf 15906676941) (lf 13087604776))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126455112319016) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8560081976655523119240) (lf 1712209) (lf 139104127590573)) (node (node (lf 11610988677) (lf 16912449643) (lf 11610988677) (lf 11610988677)) (lf 11879686313) (lf 135804653084887) (lf 16443416757)) (node (lf 117657878806662) (lf 8389107757) (lf 69825498701911) (lf 3252619)) (node (lf 55528357437477) (lf 963883583311200390) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 5839167571) (lf 140203773452495)) (node (lf 2951623176328392572936) (lf 33538661720085) (lf 136354006221012) (lf 8523849851)) (node (lf 12550627475) (lf 8523341883) (lf 140202699579599) (lf 3309861)) (node (lf 125905424130181) (lf 745549) (lf 9076870068535266164902) (lf 3342703))) (node (node (node (lf 2617434119) (lf 15772319828) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 51132995624981) (lf 1007715)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 16846119067) (lf 68727731888189)) (node (lf 14966595739) (lf 1728707) (lf 15101305049) (lf 3326257)) (node (lf 6912532487) (lf 6241787981) (lf 16712016103) (lf 136349106503696))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 11745419407) (lf 9003002018649834406084) (lf 2056419)) (node (lf 117110136283283) (lf 8254890043) (lf 14832853205) (lf 17114816751)) (node (lf 6509830161) (lf 954875284410613892) (lf 486445941139456036) (lf 3260747)) (node (lf 468400752277356552) (lf 5436465223) (lf 2056427) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 385069) (lf 53331750395921) (lf 69826438291535)) (node (node (lf 1216014783430647814) (lf 138555109113976) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1466419) (lf 135804250415255) (lf 17114783975)) (node (lf 2214764553) (lf 139100906021045) (lf 12913153249393756520526) (lf 3350935)) (node (lf 29140078338053) (lf 4765294601) (lf 495453140528414790) (lf 3342687))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 5839151123) (lf 1958125)) (node (lf 7674638256168252850316) (lf 32988905898004) (lf 6376104027) (lf 8523833403)) (node (lf 12684845197) (lf 139650796044462) (lf 9371954918371161194702) (lf 3227943)) (node (lf 6641602578041397330052) (lf 1695949) (lf 7047274597) (lf 3277179))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 50583239802900) (lf 811059)) (node (lf 7748434236364146507923) (lf 4228177943) (lf 68725987057755) (lf 68727664771132)) (node (lf 10403111055) (lf 6778626117) (lf 8302034753247350751392) (lf 3227973)) (node (lf 127004935774343) (lf 7315628109) (lf 15638241449) (lf 11275624488))) (node (node (node (lf 73733) (lf 15301697636) (lf 73733) (lf 73733)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 1859763)) (node (lf 117110136283269) (lf 12685107355) (lf 15101305045) (lf 2089213)) (node (lf 15100813457) (lf 5839118407) (lf 125909316706469) (lf 3211601)) (node (lf 101716705222823) (lf 7449731143) (lf 59930162339885) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 123709085573265) (lf 13503516619794991923246)) (node (lf 113811198713999) (lf 483379) (lf 9076770979996205891734) (lf 16712130793)) (node (lf 2147647496) (lf 16980091053) (lf 15101321435) (lf 3277077)) (node (lf 88253503491431971867082756) (lf 5436383241) (lf 495452590436827174) (lf 3244397))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 14698586323) (lf 1958065)) (node (lf 1543675923) (lf 103915996995749) (lf 8255168603) (lf 16980598971)) (node (lf 990879889287708812) (lf 4094042145) (lf 53332689952801) (lf 3195179)) (node (lf 8412526040113556504708) (lf 1695939) (lf 7047274537) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 121510599237829) (lf 2056437)) (node (lf 46732801122323) (lf 4161060886) (lf 68725987057741) (lf 16980353213)) (node (lf 999903581619568790) (lf 6778560517) (lf 15504023779) (lf 3211591)) (node (lf 26940786663461) (lf 14832738501) (lf 1925227) (lf 14227767331))) (node (node (node (lf 335881) (lf 139653278580836) (lf 335881) (lf 335881)) (lf 3288703017) (lf 52232641470487) (lf 16712114405)) (node (lf 5838659603) (lf 16845856923) (lf 14832804045) (lf 2072825)) (node (lf 417827) (lf 6912794631) (lf 9003074085041039229124) (lf 3227987)) (node (lf 128104447402121) (lf 16040730831) (lf 13429788191944845393964) (lf 17046683683)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 14027432081) (lf 16040911023)) (node (lf 927837190414786694) (lf 12550824083) (lf 136903762043093) (lf 16712016089)) (node (lf 1532059) (lf 8523341883) (lf 17114603743) (lf 3326235)) (node (lf 95119098552453) (lf 57179302821896) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 14698569875) (lf 1908945)) (node (lf 3422740499) (lf 6936804533563976614036) (lf 16846135515) (lf 9372081034554964132026)) (node (lf 990895282853150860) (lf 4161142816) (lf 53332622835744) (lf 3326251)) (node (lf 2751782919) (lf 1925339) (lf 8121032745) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 119311307415701) (lf 2056439)) (node (lf 46732801122309) (lf 16644513960) (lf 12839492372788973043788) (lf 69827176546398)) (node (lf 1318945) (lf 125908377247941) (lf 59930162520101) (lf 3342663)) (node (lf 26940786647049) (lf 14832738445) (lf 1007723) (lf 15033172003))) (node (node (node (lf 9731940485) (lf 138553901154406) (lf 9731940485) (lf 9731940485)) (lf 97318524493969) (lf 47834259308566) (lf 16980549845)) (node (lf 5838659603) (lf 8389107771) (lf 1826911) (lf 3162371)) (node (lf 1466531) (lf 127008023109831) (lf 9003074083391570215076) (lf 3277149)) (node (lf 128104447385737) (lf 16040845519) (lf 15906676909) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea358c5df0d61 0x141423d489586e6 0x13e436c489786f2 0x44244dc2fb1133) (w 0x1974164489d81ba 0x6a418982bf857e 0x68c15f42c981d2 0x1a9c371489f81d2)) (q (w 0x228e213847c9143 0x229636586490899 0x232453c6490dc5 0x37415548a987b6) (w 0xb52456c2911157 0x1202457c5930c9e 0x135c29e48b186e6 0xf6c1eb813c9167))) (q (q (w 0x1940368006916b 0x15ec32c8580916f 0xca40dd82d08af7 0x1c8439c8199042e) (w 0x1bfc38287010e0e 0x19bc2d04581800e 0x3f408848b98cca 0x22f603a81149177)) (q (w 0x11f245fc64b05a5 0x39400d48c18ca2 0x230e233846b0072 0x11a6238865b08d1) (w 0xb4a238c66908d5 0x109c22748c58522 0x23263488494918f 0x7ee16381fb0585)))) (q (q (q (w 0x124e24986630931 0x126641285fb1035 0x232e42585fb1081 0x163a466c2d90d45) (w 0x188c13748cf8aa6 0x234e3d6876291a3 0x15da46ac64d0ad1 0x192436f48d78bf6)) (q (w 0x694438822891b3 0x1b8a46dc17b033a 0x73c02f48dd8646 0x1c763d6871c91bf) (w 0xb42470c6650585 0xab212ac25904aa 0x1a3442e42598522 0x19fc42448e38d12))) (q (q (w 0x1e343b448e58cea 0x239e10b83ad0e7a 0x23a62f186230451 0x39c475c29d0585) (w 0x23be073801a91db 0x1cfe10b870f0e7d 0x11ea478c43508d5 0x193c2b448f3914e)) (q (w 0x13e433f846a91eb 0x139c27b83c091ef 0x1fc441b801a91f3 0x23ee08e801a906f) (w 0x1b8a47ec42708a1 0x194422848ff8d5a 0x1cf639e82169203 0x1322481c1cf0415))))) (q (q (q (q (w 0x11f2482c43f0246 0xc8c16b4907914e 0x230e47c88c29213 0x8a2477c0ef11dd) (w 0x1bcc42e48f98492 0x243614882aa9217 0x242a487c60b0c89 0x1b3a488c6cf0d4e)) (q (w 0x13fc46e49138d4e 0x245e191833e922b 0x244a48cc32305a1 0x1af4339491b860a) (w 0x247e32586ce923b 0x1e7a490c50708f5 0x185c491c3ad11a6 0x249e0c181e0924b))) (q (q (w 0xe1c461c4351185 0x24a602e817d068a 0x2372495c34b0735 0x24be48c892d8c96) (w 0x59c29f49318a0e 0x24d63d487049267 0x11ba49bc0070e72 0xdb41cd49398996)) (q (w 0x1c49a87649277 0x5a40ad4935875a 0x24fe2f486cc927b 0x19cc06782f70d7d) (w 0xa441544941853a 0x251632385669287 0x13544a3c3530899 0x252e03d820c9293)))) (q (q (q (w 0x253609084e90991 0x8a24a7c29105a1 0x15e2188c311062e 0x62c2b44317834a) (w 0x554178832e92a3 0x1c3c386495382b6 0x1c3e14e80ce8e1b 0x6942bc863d0419)) (q (w 0x344229495585b2 0x25662f486ca92af 0x11344adc64d0ac9 0x23ae07188ea92bb) (w 0x7824afc89f0036 0xc8c4a749618316 0x2596326845092c7 0xd024b3c64b05a1))) (q (q (w 0xc14367496984e2 0x25b60b2853c92d7 0x113a4b7c5fd0aed 0x13544b6497181ba) (w 0x25d60b480b092e7 0xd024bbc6bb0451 0x3f42404979860a 0x24624bec50712f7)) (q (w 0x148c24a497f851e 0x260e13889789303 0x78a4c2c0f30229 0x62c03b89878b7a) (w 0x262e0b289169313 0x1b2a4c6c4070a81 0x25642bc498f8d4e 0x264e18288ac9323)))))) (q (q (q (q (q (w 0x26563838705000d 0x15da4cbc651089d 0x13544cb49998cee 0x266e1a98452932f) (w 0x45a4cec17d03a5 0x16f41cf499f82ca 0xd2c45249a180ee 0x268e2bc857d0bd2)) (q (w 0xe7a4d2c11f02ad 0x1dc2de89a786a6 0x110c29884a49353 0x26b607982d69357) (w 0x206a4d7c43b1239 0xdb44d049b186a6 0x26d639f87a69367 0x1c3cf87ad0e05))) (q (q (w 0x3e428485db0c2e 0xb5c46e86e102ee 0xf3436549b785a2 0x26ee128833e9373) (w 0x25644dec98d0c89 0x13540b2833f04e2 0x16742cc83230d4e 0x26f626a89bc937f)) (q (w 0x6a4e0c07703c9 0x270e161889f053a 0xc344e2c1cd0451 0x37422949c78626) (w 0x272e06e82589393 0xd9a49bc937042d 0x15e42be803107b2 0x273633d81a512aa)))) (q (q (q (w 0x19cc35f822103a5 0xd9c21e829d0766 0x26642bc803b0036 0x19dc02e817d068a) (w 0x6941b383b50de6 0xd144cc85790076 0x1a9436549cf8cee 0x6c21e829d0ce6)) (q (w 0x1740be8345035a 0x15024e8c5e90cee 0x5943e589d38822 0x97c379863b015a) (w 0xc401a81d304ce 0x27442be83d906ce 0x5f41a289cf139a 0x273633b86c100ba))) (q (q (w 0x273e0c1834b0af9 0x3744e8c64b0555 0x1fec4b5c96b060a 0x1aec14f867293ab) (w 0x276626a896a93af 0x27644edc6f3104d 0x166434589bf139a 0x273626a84430b36)) (q (w 0xb424eec739042d 0x192c36549df8c9e 0x278e323856493c3 0x1354379899b10ed) (w 0x279e03b839e93cb 0x27923b2c7650759 0x8a24f2c9cd137e 0x270c4f4c313061a))))) (q (q (q (q (w 0x1bcc44649eb85b2 0xb644e189e913db 0x1740be8345039a 0x192436749c38cf6) (w 0x20424f8c44d13df 0x270c37988771352 0x26fc4ed80d106da 0x26fe4e689d913ca)) (q (w 0x224a4e1c3531391 0x279637989cd8dee 0x14944f9c1210991 0x18408b49f58d72) (w 0x27e62fd857893ef 0x2ca4fdc9010559 0xbc03e49fd82d2 0x280611f82c293ff))) (q (q (w 0x922501c0dd0559 0x59429f4a058106 0x1dc03a87b4940f 0x282e30385789413) (w 0x2502506c64b0dc5 0x6c21e8129018e 0x9944db815d003a 0x1b6c0be824b04ce)) (q (w 0x3cc48c82990c96 0x4a619181b905ae 0x250606d806f022d 0x26da507c4d30899) (w 0xa6437089411376 0x6e42c189190c96 0x1a4a0c32302ca 0x257a37fc7010dfe)))) (q (q (q (w 0x25044f2470185b2 0x3f423f4941937e 0x26de4f482c292bf 0x26ee213836d12bd) (w 0x22ea4dfc94110b6 0x231a508c0dd02ca 0x205a509c4d501ba 0x285633d84d512d6)) (q (w 0x284c50bc93113b5 0x284e0dc867b142a 0x25da50ac42712bd 0x149437549778bce) (w 0x246442e4a198d72 0x13fc29e4a1b8de6 0x6e44cb8a1a943b 0x265e4a089bf1376))) (q (q (w 0x27ae0be89eb03a5 0x1c50dc0f90229 0x1ce43838705116e 0x244418382ff042e) (w 0x59442a87db09aa 0x27ac12581cd1002 0x265c06880d501b6 0x26ec42b89d9102e)) (q (w 0x250402e83451426 0x3440884705937e 0x1c1637b87048e0f 0xe1a39cc42708fd) (w 0xc7c4da48b7868a 0x1b7c371825b0c2e 0x250602e899c9223 0xb524cbc9631099))))))) (q (q (q (q (q (q (w 0x62c4c349b58522 0x26fe0308114930f 0x27aa509c4cb08d5 0x1a8c24f83870776) (w 0x166434581cd05b2 0x5f402e88ef0cf6 0x194416a49eb868a 0x1bcc35f4a1f88fe)) (q (w 0xe1c1dc86f71443 0x15f2511c05d068a 0x6c4878a2586ca 0x288c3398439144f) (w 0x166434582b10572 0x5f433d859b0b3a 0x97c11082190dee 0xd141c383f3075e))) (q (q (w 0x289a158c05d0446 0x23bc1628a23853a 0xd141c383f3075e 0x6b44874a278cf6) (w 0x10e4514c01b121f 0xe1c1f983af0ce6 0x289c15b867b068a 0x864111825f0562)) (q (w 0x16642ce859b0dee 0x2884345817d00ba 0xe1c1dc82210dee 0xac602e8223068a) (w 0x230e1bf849f1185 0x1740be83450562 0x230a158c2230cf6 0xd140be805d0cf6)))) (q (q (q (w 0xa7451448c38446 0x288633d82c3057e 0x1912511c2b31445 0x10e42368a278aea) (w 0xb1c487801b0366 0x166451086a11446 0x23bc33d859b0b3a 0x86437b89eb02fa)) (q (w 0xfcc1d782b104be 0x88c1a288c3070e 0x1dc08a42b180ba 0x27ac15881d2870f) (w 0x14f2158c05d02fa 0x27a438045998a0e 0x1c0633d817d039a 0x6e449784ff0251))) (q (q (w 0x2134498883d108e 0x6e434585830de6 0x5f40e986f70b36 0x17433d88470e02) (w 0x4a61588705068a 0x45a0e9c6770af1 0xc1449f42b181b2 0x205437989968e03)) (q (w 0x1c1609487050372 0x4e2461c1b912c5 0x17445b48ef823a 0x265e04180ae921f) (w 0x1c6a48fc91f0555 0x127c494471b8f56 0x27b4494c679121e 0x27b607e8a1e93d7))))) (q (q (q (q (w 0x27ac1bf86f310ba 0x230c38281b906da 0x4e403f88fa9187 0x23ee22f8457027e) (w 0x14fa4f5c289015d 0x10444994a218822 0x288e03b81169267 0x11ba514c1690f95)) (q (w 0x2042515c2ab01a2 0x205a516c8010a0e 0x4a40dc88c3142e 0xcac3754a1786fe) (w 0x28c64bb8229145f 0x4a446188211251 0xb12094c705142e 0x1bdc4254705851e))) (q (q (w 0x24a609081389187 0x125250bc0d1089d 0xbd43394a33886a 0x9ec1a042f585ee) (w 0xeb4469878485ef 0xc6251ac51311a7 0x1aec51742ef85de 0x28de2f486d2945f)) (q (w 0x15f451cc3d90af1 0x28f637d886a9477 0x10d42364a3f8252 0x28fe3798a3e9483) (w 0x290e33c849f0d45 0x205a522c37f0949 0x19342c74a478922 0x24c0584a4988fe)))) (q (q (q (w 0x2936041813e9497 0x1242527c5190921 0x1142528c43b0a2a 0x15fa529c35311aa) (w 0x6cc1604a558696 0x239a10dc21b0536 0x164a52bc60f0c22 0xe2c2264a598c9a)) (q (w 0x297633b86a294b7 0xb0a52fc68b0b86 0x296423f4a618cd6 0x299608f82f894c7) (w 0x15a2519c49d1465 0xdcc23f4a678696 0x29ae02885a494d3 0x29b632c866f0581))) (q (q (w 0x29be32c866f0589 0x1682386c70d000d 0x1a4c2d24a718d1e 0x15fa539c5570b82) (w 0x244058423d847a 0x1a140d682c494eb 0x29e62a9859094ef 0x15fa500ca010589)) (q (w 0x1bd44484a7b8bf6 0x29fe21080b294fb 0x164a540c033027d 0x2a161b98a838aa6) (w 0xe7a543c6a50db1 0x2542024a8986e6 0x2a361b987389517 0x167a547c4ed08d5)))))) (q (q (q (q (q (w 0x1a9c3704a918aae 0x2a561a988749527 0xce01982410365 0xca454c0351151) (w 0x5fc150403382f6 0x1afe2f386be8543 0x15621c4c3450711 0xd1c22045598692)) (q (w 0xd9e1a183668883 0xdaa1b4c34306d1 0x1784305436b8686 0x6ce0bd81b28c17) (w 0x6d20d7c17b035d 0x5ec0db41b582f6 0x6c60bd81b0836f 0x17ca521c68d1485))) (q (q (w 0x17642fc45f38bb2 0x17de2ec85f68bf3 0x7222fac5d90be9 0x5cc0cb41c982ea) (w 0x18662ed8618832f 0x155230bc5db0c2d 0x5cc0cc45558bba 0x66e0b9819a8333)) (q (w 0x2892505c67d1415 0x16bc5424a258d06 0x86e112821a950b 0x295a44dc67f1135) (w 0x19ec4aa4a578bb6 0x23ee1a188fa92ab 0x1a2c0c1730b01 0x1c0c003470b8e16)))) (q (q (q (w 0x1e38480068e07 0x85a384c735042d 0x1cec10b47358e6e 0x1cde3b083ac842f) (w 0xeb239dc7630759 0x1da41d647618ece 0xeb63b583ac8ec7 0x10ca3b3c7770865)) (q (w 0x1dec21947698ef2 0x10ce3ba84328ed7 0x15523bac7930aa9 0x1ebc35845558f22) (w 0x1ac63d886b08eef 0x1d52395c7ab0e55 0x1eac3ce47558f56 0x1c263d587088ef3))) (q (q (w 0x10ca39bc7ab0e6d 0x1eb439144338f56 0x1c0e3d687028e47 0x1cea39ac7ad0e69) (w 0x1ea438a473b8f5a 0x1c963d487248e2b 0x1d3a397c7a90e5d 0x1ea43ac474f8f52)) (q (w 0x1d9e3d487668eb3 0x1a3adc7a30eb5 0x1e8c10b40078f46 0x1d863d18760842f) (w 0x1d4238cc78d0e31 0x1e343ae47518f1a 0x1dc63c687708ebb 0x1e2a3bdc78d0f01))))) (q (q (q (q (w 0x1e3438547818f1a 0x1d8e3c687628e17 0x1ca2388c74b0e21 0x1d2c38f47298e96) (w 0x1cce3a587328e3f 0x6a3a3c74b0e8d 0xedc00d474b906a 0xd1e1a3801a876f)) (q (w 0x6a1a1c3430035 0xd1400d478b9066 0xd261a4801a868b 0x6a1d8c3b10035) (w 0x1ff400d43bd877a 0x1e46417801a8f1b 0x6a3c9c8290035 0x20ec00d479d9072))) (q (q (w 0x1ea6415801a8f47 0x6a3d5c8310035 0x204c00d47ad905a 0x6e3dc801a8f5f) (w 0xf0200cc0190781 0x3c1e047b18faa 0x5600a83c0801f 0x1d2a1e0c7ed0f61)) (q (w 0x6042ac474b8fda 0x1e2e3f5878a8ab3 0x1dd21a4c1810691 0x5e42aa477582f2) (w 0x1e363e7878c8aab 0x1e4a3c8c7e50f21 0x1fd43ce47938fb2 0x1e8e3fc87a28f3b)))) (q (q (q (w 0x1eaa3d4c7dd0f51 0x1f843d647ab8fd2 0x1ebe3e987ae8f5b 0x255200dc7b30035) (w 0x5a447d47b18ba2 0x1f5647a82a88f73 0xa4c49b47fd8316 0xbc0d94813852a)) (q (w 0x20da414c2c51402 0x221400780150032 0x8c41e688e69057 0x20b62b385690bb2) (w 0x2652417c3731039 0x11f4240842f06ea 0x20ce1a988769063 0x21da41ac1a30589))) (q (q (w 0x16e442048398b72 0x23d62dc881a9077 0x22e247dc5b910e9 0x11ba4aac61b0b92) (w 0x18343704a978696 0x2a6e17d83409533 0x86c14d80370581 0x2a76019813e8437)) (q (w 0x2a7e2b386470d95 0x24d621584291269 0x193415f81830ad1 0x2a86229844d01a2) (w 0x24da551c9010555 0xb0a0dec1bd0386 0x265210dc29b0436 0x7042c84aa581ea)))))))) (q (q (q (q (q (q (q (w 0x23fe28188fe954f 0x462554c0e30f25 0x70453c40bd817a 0x2aae14d8a648233) (w 0x2ab608a82cf03c9 0xb440c68297126d 0x10ec4a64aaf83c6 0x33a4a6c6b50a46)) (q (w 0xa74558c43d0206 0x1e44559c0e3023a 0x4241694ab580fe 0x1d8c3cc85f8956f) (w 0x35407c870c8bf3 0x2ae608b811501b6 0x2aee07a80d50221 0x2af603680650e19))) (q (q (w 0xb4a55fcabb1572 0x1cfc386829701ea 0x6340c381bf0376 0xb4a560c1e703ca) (w 0x2b1607a8ac38532 0x2af65628abd1581 0x1132560c55d0ca5 0x140c29e4ac7899a)) (q (w 0x132c29e4ac9899a 0x2b36290882a9597 0x1d22567c65105a5 0x164a185c30b042e) (w 0x11aa3a4c5530382 0x1a0427c8ad181da 0x2b56077846a95a7 0x2b5e29485231055)))) (q (q (q (w 0x125256cc07f0165 0xd4c1d14adb81e6 0x6fc16a4add80ee 0x3c00a87a295bf) (w 0x20c0544ae1911a 0x159c43b4ae38122 0x5e42b387e295cb 0x3e45524ae782e6)) (q (w 0x24e60688938954b 0x221a574c4d50a81 0x2bae2ec85df0d9a 0x53e054814f0269) (w 0x4fc0d483dd0491 0x2ad4114800f01d2 0x24c090811f0f22 0x56c0ab8091012a))) (q (q (w 0x2ad655988710fca 0xda2576c0d108d5 0x4fc23783db006a 0x1b2a577c68701da) (w 0x1aa451a4af18bbe 0x194a579c9130d9e 0x1aac3674af5852e 0x66c385872695ef)) (q (w 0x2bee34886ea95f3 0x20da57ec1bb03c9 0x1b8257fc103020a 0xeb2580c24f04a2) (w 0x34408b4b03957e 0x2c1e16f82be960b 0x19408a804703c5 0x2c2e1a9895c9613))))) (q (q (q (q (w 0x2c3639b87950bed 0x2c3e2ec82310792 0x2c3c588c429128d 0x2c2c2a0853d07d2) (w 0x17645864b1382ca 0x2c561b683a0961b 0x2c0258bc2311619 0x259e127824d12ce)) (q (w 0x1db258cc0290ad9 0x75c1684b1b8e6e 0x2c762b2856d0c9e 0x38258fc2310bed) (w 0xb52590c6ff0e26 0x45a591c11503b6 0xd5c5904b258052 0x2ca62ee8566964f))) (q (q (w 0x2c1c3868183075a 0xcec58e82fb06ae 0x2dc07c8ae70646 0x45c08a8b0f01a2) (w 0xfa40ea8077081a 0x5dc3294b1d8a06 0x26841ab855d0dfe 0x9cc30c811906fa)) (q (w 0x12d425b87550ef2 0x8c42fb8b0d0f2a 0x3e408b80b707d2 0x1c0a3bcc077022a) (w 0x17743c2856506ae 0x15b2595ca350a26 0x1cf2593c0b7164e 0x634557870b063a)))) (q (q (q (w 0x2cac1d58b2703ae 0x1de4573827304ee 0x45c08a80b701f2 0xa8c58e8077081a) (w 0x150429e83e91626 0x185c370477982ca 0x2c4e3278592955f 0x2c76127824d05ad)) (q (w 0x2bc2593c18d03c5 0x1b0437e4af18bb2 0x78a596c6db1657 0x2cb2597c17502e6) (w 0x8bc3694b318a62 0x28d259ac5ed1667 0xfa45788b119622 0xd644ae4b378a82))) (q (q (w 0x2cee59b8b398bd6 0x2bda59ec077165d 0x4641be4b3f85fe 0x38400083571342) (w 0x1dc08b8115016e 0xdf44d04b418c32 0x1b2a5a2c75f1687 0x2d1e2f583c513c6)) (q (w 0x1c643ae87a71681 0xfa4578873d0e7e 0x2cf45a0cb3f0a82 0x59459a82a304e6) (w 0x2d262af8652966b 0x5945988b3b1669 0x60c58347798ef2 0x1de63bc896c966b)))))) (q (q (q (q (q (w 0x29e259dc0490b25 0x45a5a5c251049a 0x2d3e0368b4d81b6 0x24d25a8c5530acd) (w 0x2d4e227845306b2 0x2d561f683f10b1d 0x2c925abcb211445 0x2dc3864b2580da)) (q (w 0x77c0c68117022a 0x2cee0238b3a96b3 0x15925adc52b1125 0x63458c4b5d8aa6) (w 0xf2c1e7856c9633 0x1dfc06a84de96bf 0x2d863b28761132a 0x2c5a5b1c315160d))) (q (q (w 0x1e7c5574b65879e 0x1774473873b063e 0x2d7c2b38b510c8e 0x34416f870496cf) (w 0x77c0eb81171232 0x2d945738b670306 0x1de40ea84af0a12 0x1a0413b827302ca)) (q (w 0x2c7c39f879a8e0b 0x176c36f4ae78bb2 0x13340704b698bbe 0x2dac20488e696d7) (w 0xcec18f82170e2e 0x34405b8b0705f6 0x77c0c68115022e 0x754151818302e6)))) (q (q (q (w 0x14fc1e3827704e6 0x23fa5b6cb6902ca 0x2dbe5738b65063e 0x159c5a886471221) (w 0x159a5b7cb6916de 0x1b7c18f864715ce 0xf1c5b783eb0dca 0x5d40bb891896df)) (q (w 0x14fc5b68b6f16e3 0x9cc0b287790e0a 0x1241d0470584ee 0xf2c1d14b7396c2) (w 0x45408b8b7316eb 0x2d945b381df031a 0x59429984af0a12 0x1fcc443827704e6))) (q (q (w 0xc7c35786e296cf 0x14fc5b68b6e96e7 0x1de438287f316ce 0x1c1613b827302ca) (w 0x2c825b3c3cf0ac9 0x1c5c5b583ad09a6 0x3d407c870d000e 0xb1a003c115022e)) (q (w 0x154c59d4717862a 0x2db621a846e96d7 0xbec19d4b6f8d0e 0x221c377888a96ef) (w 0xcec18e89dd16f3 0x3444ca82bf05f6 0x45408b80f501f2 0x9cc0c181df031a))))) (q (q (q (q (w 0x112c08b4b7b84ee 0xc7416881db16ae 0x159c32785dd0e7a 0x1c2c3cd8b1f0ada) (w 0x2d7c13b82730e1a 0x137c1d48b4296fb 0x1e543cc87550ef6 0x78c2b681c1163e)) (q (w 0x2df40368b4f164a 0x2c245af838701ea 0x75415182df16f6 0x1d560b287050ef2) (w 0x1d543f986ef0fed 0x1dc1d047058e0a 0x2c7e2f6856c8eab 0x142429f83eb0dbd))) (q (q (w 0x2ca62ec8b289687 0x2dee2f6822f0d99 0x2a5a5bec31f0675 0x1a1c5bfc43501da) (w 0x5e43eb85691703 0x1b0c5a44b8382e6 0x278e4f186cc9693 0xd2c39b8b6f1089)) (q (w 0x1241d089a10812 0x2dc0708b210e26 0x59408a811701a2 0x135c15181df031a) (w 0x132c26a8b83099e 0x2dbe05b8b208e27 0x15b25c2c03b0685 0x3d45ab4b878d92)))) (q (q (q (w 0xb3c364833a96af 0x1b459281e30ada 0x594584838716ae 0x132c26a8b830546) (w 0x1c163bc87050e26 0x2dea389c4110745 0x78a3bcc5ed128a 0x9c1be89458382)) (q (w 0x1d940248b6f0eb2 0x14e42048115022e 0xd2c03b83a3073e 0x210434380ed16da) (w 0xa8c26a84d7099e 0x132c38287e310de 0xc540b48aee96af 0x9ec3e08b89886a))) (q (q (w 0x3441634b8b8996 0x111e2238652971b 0x76c0e081170aaa 0xa5c19d82d105ce) (w 0x9dc139873d063a 0x2e460328a1a971f 0x2aec5c8870b171d 0x21bc5c58841169e)) (q (w 0x2d5c0b288750fc6 0x2c941ae4b578e0a 0xdb403b840d073e 0x2c9642084350936) (w 0x7045c5c02703c5 0x1b44368117171f 0x3d4592870b0d26 0x2c965c887e301e6))))))) (q (q (q (q (q (q (w 0x45414c806d0e15 0x1cf43a98b251646 0x2e443f1886f0e7e 0x2c9627c8b889647) (w 0xc7419d82ff10ea 0x9cc0b288411646 0x2c8e13d87c104ee 0x1c2c392819b1611)) (q (w 0x144a584c73d13ba 0x185c32986e10852 0xb4417381c10eea 0x1e9c18e82970676) (w 0x2aec55f8b090f1e 0x13fc1f48b23169e 0x9cc13b853d0a82 0x1f8c43782a302ca))) (q (q (w 0x2afe20683ac9577 0x2cca584c5f50d95 0x2d5c55d4b238462 0x186c37547058e0a) (w 0x2cce1a58b6c9577 0x2d5e0c6806d03cd 0x2ab25c4c1d905a9 0x1c16382833f00ee)) (q (w 0x2ab6348861b0b4d 0x2e4e55980910f25 0x45c0f380d11669 0x2e56204853e966b) (w 0x2e041d14b978a12 0x2e4c0584b8180ee 0x2e6e076846e9733 0x5943824b9d886a)))) (q (q (q (w 0x2a7654e8b068e0b 0x124a5c2c17b1709 0x75459a4b9f89fe 0x2b6e56d8114966b) (w 0x2e861e283c912b9 0x1baa5cfc36d173d 0x10d45774ba38d4a 0x2e9e3d08616974b)) (q (w 0xb4a5d4c5090dc5 0xc8439a4bab85c6 0x17642ee8564975b 0x2ec635786e0975f) (w 0xa24141821b0451 0x2ece08183448437 0x10640aa8131015d 0x41404880150a52))) (q (q (w 0x25420c80ae976b 0x18741bf8404976f 0x2ee629480950832 0x2eee1e283c91149) (w 0x2ef63b187990be9 0x1e425dfc7a70c2d 0xc1c49b4bc1801e 0x1c162df87049787)) (q (w 0x1d5c0dc8b270e05 0x160c30d837d0b52 0x1aa43674b2786da 0x15a40c68b6e978b) (w 0xf9c59388530aa6 0x19b41cf83a30092 0x11a4235834b0cc6 0x1f6c15184430d0e))))) (q (q (q (q (w 0x2c9e05b80d10b76 0x12449a80070899 0xd4c204840d073e 0x1dc08a8b4f15ba) (w 0x140c58740078b76 0x191c2a989111662 0x2d5c58c856904ee 0x1241f38b6f031a)) (q (w 0xd2c42e839f0746 0x1c41e8469164e 0x1dc08a811701a2 0x1f6c15185310952) (w 0x1c1442885bb10aa 0x9cc13b8b40964f 0x2c1a5e3c5bb0a7a 0x2d040768253124e))) (q (q (w 0xd0419f82fb060e 0xbfc5be4927978e 0x9cc13b873c9683 0x2f1e19288e696fb) (w 0xcfa5b1c0ed16c5 0xa8c4934bc9864a 0x16ec29e87db03aa 0x1bbc42d49278886)) (q (w 0x214459384cb124e 0x20f2493c6db0e0a 0xa8c4938007800e 0x1c1442888550fb6) (w 0x1c27c885a924f 0x2c9c493885d1662 0x214442a87db0546 0x543d440078e0a)))) (q (q (q (w 0x1c1642b8019001e 0xcc163867115dd 0x2c9e0768927827e 0xe8a003c165000d) (w 0x2dc0704b318a66 0x2f362f586ca9797 0x12525e7c40d0a81 0x1dc1d14bd18956)) (q (w 0x14cc5c0884897a7 0x2ca5c0c4cb09aa 0x13dc5da803313fe 0x5a40768a9d160e) (w 0x21241a98aa093ff 0x1b3c17d89ff17ab 0x103451a84ad0d52 0x1f1c2a0840707d2))) (q (q (w 0x2214441827104f6 0x21645c081d505be 0xcfa5ebc00710e6 0x86c4ff4bd98642) (w 0x12b45ea821b8d0e 0xd043e382fb146a 0x101c1f4840d0822 0x1fc45c08bd70a82)) (q (w 0x21cc42c88851106 0x27fe00381d505be 0x2e0617f831d0675 0x2f641a083070e79) (w 0x10243b18b8116fa 0x1fbc26b84cf0a7e 0x1c4ff853d1106 0x2cc603b8b3093ff)))))) (q (q (q (q (q (w 0x3b45b6834b11ba 0x132c26a88490d0e 0x2f344734bd78d4e 0x140c19f827304ee) (w 0x2cfc19186a70a12 0x1a9c5eb88dd179b 0x21cc44187ef13fe 0x1baa4ffc00710b2)) (q (w 0x16f44ff4bd78cce 0x21224ffc00710e6 0x2a6c59a4bdb95ba 0x2cd621a849a9537) (w 0x12545eec4250899 0x1df426f4bdf86a6 0x2dcc4734be18e6e 0x2f96214844c97c7))) (q (q (w 0x2f6a5f3c6ef111d 0x16f413d87c7164a 0x223c2998a9b10e6 0x2f6e03b88730b7a) (w 0x1f1c18a8b2517a9 0xcfc43985bd04f6 0x75416f888f17b6 0x9cc5f14bd58646)) (q (w 0x2c944244bdb84ee 0x9ec3e38bdb099a 0x224444788830fde 0xf1c2048a9b17ce) (w 0x1dc43985bd0a7e 0x14f45f3889117aa 0x21645f3889117aa 0x1b62003c00713fe)))) (q (q (q (w 0x24b416949ff8d6e 0x2a6e1ab839e925b 0x1b2a592c5530ad1 0x261424d4bd58792) (w 0x4641f7859297b7 0x2fa60e085530b62 0x52605981490159 0x2ba5f5c36d0925)) (q (w 0x5940034bed80fe 0x11b41eb8368800f 0x2c0738bef88d6 0x10640b480aa97e3) (w 0xfa429e4bf3812a 0x2fde19188a097eb 0xe7a5fcc61f0b4d 0x127c56d4bfb8696))) (q (q (w 0x2c7a56dc68d086a 0x16f456e4b1f830e 0x2b2e565846695bb 0xda25fec0151709) (w 0x11b41eb8bff801e 0x140c3b14c0188d6 0x2df43718c038a12 0xd3c0f2833b05fe)) (q (w 0x1a9c2de88450fae 0x2cc45e64c058646 0x301e3718bcd8b7a 0x21143eb8c05980a) (w 0x2aba604c3230d4e 0x2fdc60185090f4a 0x301c3538323069e 0x21143eb8c090376))))) (q (q (q (q (w 0x3012557c6a70646 0x1f5c3538aaf0382 0x78a3ebc323108a 0x2abe55e8b9116b2) (w 0x1d9255ec27317b1 0x1d925acc5090a06 0x2abc1d64bd991fe 0x2462557c5030a12)) (q (w 0x2a9408a4c058c96 0x23fc5ca8764980f 0xd5c1a78c0716b2 0x1f5c4614c098646) (w 0x2104379884d0faf 0x2b6e03b800715b6 0x1cf20eec1dd067d 0x35406d870b163e))) (q (q (w 0x2c7e1a985bd022e 0x302e20884cb0a81 0x2772606c4af0a25 0x2c7c4f24c0f980e) (w 0x3046190831d0646 0x3042563c429158d 0x1bcc3fb4c119722 0x16f41918baf1822)) (q (w 0x2cfc58f4c1186a6 0xb4258fcabd09aa 0x301c4ee8c13852e 0xd4c2de8b25031a) (w 0x3e458f89e4982b 0x61c60a4c1785ae 0x30561a985bd164a 0x16f460a827303c9)))) (q (q (q (w 0x2f3e2698bce982b 0x30142de86e3155e 0x16f45d78c11182e 0xb3c08a4aaf86a6) (w 0x16f45978b1e9823 0x10242068b02963f 0x2cbc60bc8ff0746 0x2b8260cc5bd06a6)) (q (w 0x2792570c88d0032 0x30440df8b1f1832 0x2ebc2de8b2f155e 0x21da557c5bd06a6) (w 0x2df419f4b1f8de6 0x2cfc08b80db0e16 0xb5c07c80f509aa 0x545e04c1b8646))) (q (q (w 0x1bdc43a4bc190e2 0x21bc37988771836 0x2d645ca4c1b8fc6 0xd541a68c071606) (w 0x1f8c4378c1711fe 0xc8c0eec1dd0646 0x2abc60d86f310ee 0x2abe03b8adb000e)) (q (w 0x2b2e21a849f1595 0x300256dc52b1099 0x26cc24b4b03960a 0x1a3456d8435093e) (w 0x10d424f846a960b 0x305e2958876980f 0x300260dc6f31099 0x148c29487a301de))))))))) (q (q (q (q (q (q (q (q (w 0x127c5f88b05020a 0x13fc565834b086a 0x2c7c295888d0cf6 0x261424b4b059836) (w 0x2b2c1a589a106da 0x1a3433d8435093e 0x2c143eb84ff000e 0x127c58147d7800e)) (q (w 0x21042918529086a 0x1c33d87d710e2 0x2d123ebcaaf00ee 0x16f45978b911572) (w 0xd4c5a24acb86a6 0x14ac4454ab99572 0x16f45978c0e9607 0x2c1418e8c14960b))) (q (q (w 0x2c940c681871606 0x2af459784091596 0x13fc1a985bd0a7e 0x14fc2048ab8957b) (w 0x13fc0df81c102ea 0x24ba55ccc17157a 0x135429e4abd89fe 0x16f45d78c189597)) (q (w 0x2af40ee832306a6 0x2abc3eb8ab90646 0x16c43a441dd80ee 0x1f5e1fd86ea8e93) (w 0xb02557c40f0a81 0xb1255cc17f02f6 0xdb424d4abd8cd6 0xbec4f84b0381e6)))) (q (q (q (w 0x5940ee4b059542 0x2c7e14180ae83bb 0x1b2a597c0e70689 0xc8c4964b458d52) (w 0x167c134899c925b 0x17942ac4c0f8b4a 0x3056073846c8ab3 0x1afa4d6c9ad0925)) (q (w 0x10f41a34c17897e 0x307635386de9833 0x1a60fc085027d 0x24c0574c218de6) (w 0x3b44db4c238506 0x1a9c5e688dc936f 0x21543ed8c0902ca 0x2174428807702ca))) (q (q (w 0x216a5e6c1dd1842 0x1c5e68c098dee 0x244054400783ba 0x1d7e3af837c83bb) (w 0x14fa389c0750e25 0x8a25e6c39b07da 0x19cc14d82b3140a 0x186c37389e90ab2)) (q (w 0x65a502c6450c46 0xeb41ab8c218e52 0x191c35482330aca 0x30963658a9f0da6) (w 0x9f25e6c4091799 0x1b241a0833b049e 0xbec5834c278bda 0x309c2b689e30306))))) (q (q (q (q (w 0x1c4c5e683ad0e8e 0x1ffc0768b9d0696 0x132c26a84d7099e 0x2f2c08a4c299012) (w 0x2f2e1ab8397022e 0x1eaa615c3070681 0x2c4059809100fe 0x1f0c616c1691566)) (q (w 0x30c607682c6985f 0x2bcc32982fb051e 0x1b6c51a86a9096a 0x2bc429e854107d2) (w 0x15045a38c2f0aa6 0x452619c5410822 0x30cc37e4c358722 0x2d2c19f4c338a62))) (q (q (w 0x17ac2b24c378642 0x5a45cc4c39869e 0x2cdc16387bb01d2 0x2bcc32982fb051e) (w 0x2bc451a86a9096a 0x150429e83e9168e 0x15042088c2f0aa6 0x1c940cb4b378db6)) (q (w 0x30cc59b4b99804e 0x190410085c903fa 0x14c437e85ab0c7e 0x1ecc51841fd85be) (w 0xa1c14582810f8a 0x2acc1a347b38c8a 0x1f0c03c807b140a 0x186c2f18c2f0fd2)))) (q (q (q (w 0x14f427f87b30c6e 0x28c63488541080e 0x194c2c782cd1869 0x18345188a790aa6) (w 0x17a435484b50f66 0x1c1518c25146a 0x101c57886910db6 0x14f41f484ff168e)) (q (w 0x8a2518c5410822 0x28bc59bc2870502 0xe1441b4c338c8a 0x30ee0f581a3155a) (w 0x1bf261ec52b0dd5 0x7f416f85311462 0x25540e788369463 0xb1c00e829d12ab))) (q (q (w 0x212439480ed032e 0x15ac22683ad0306 0x192435482fb060e 0x17a436586d30c8e) (w 0xe543e3828b0c8a 0x101c20684110812 0x21f430d88830546 0x124261fc5b90b5e)) (q (w 0x30fc2a04c4186da 0x1c0fe8a3105be 0x2e320fec5310dfa 0xa3c195811711b6) (w 0x2a941688ab500de 0xcfc58e824d01e6 0x5a4384824b0642 0xbec2fa87950f2e)))))) (q (q (q (q (q (w 0xa2c36586cf046e 0x13fc51a87c10d52 0x14f420684110812 0x21bc3f18b3f0a82) (w 0x14c437e86db03fa 0x2f2c2b241fd85be 0x1d943a18715184e 0x133c26b84d50e76)) (q (w 0x2dfc5d74a318822 0x17246174ab5908a 0x65a100c6410402 0x15b41cf830700de) (w 0x309c5e5836d13c6 0x1d0c38a87250b3e 0x28c439d87650aa2 0x104426784d709aa))) (q (q (w 0xf641b44b7f8c36 0x30bc5028031171b 0x210c5ce828b086a 0x2dfc3e1887b0fd2) (w 0x2ad434882a30402 0x104420384cb09aa 0x8042a98a308403 0x132c26a8ab50546)) (q (w 0x80451a853e8403 0x133c26b86db000e 0x80626584d5156a 0x2eb2502cb9d1085) (w 0x309c19d8743063a 0x2e4a5d6c5ed0d92 0x5a405980b100fe 0x73403f88f89727)))) (q (q (q (w 0x16841c2834503d6 0x60c10341eb8b3e 0x154424885670b36 0x271c0f5459b8cda) (w 0x211c31d859b0b42 0x1eec5178ab31726 0x1a445ce84ab0fb2 0x1eca0f5c61b0b92)) (q (w 0x186c0f586430c7a 0x2d520f5c6910b92 0x2eb40f58a050aa6 0xfb41d0806100ea) (w 0x2f3429f834b09fe 0x1c29882010812 0x132c26a8ab51706 0xe6c033837c83d7))) (q (q (w 0x1e14606853e8403 0x166e26784d70e76 0x190e26a84cb156a 0xe6a47cc6b913e5) (w 0x281620489c786e2 0x182c00482450f71 0xa2c32283d906d2 0x16ac20384110f8e)) (q (w 0x1b6c51a4bcb8fe2 0x27a43dc4c0d9106 0x81c3e381cd039e 0x22143f8806100ea) (w 0x3036606853e984f 0xd2c4248c270739 0x28bc5598c3b166e 0x1fc434884ff07da))))) (q (q (q (q (w 0x303429f861b110a 0x3b430d846b1796 0x212443e8435173a 0x1bf42d585b90b5e) (w 0x135426582df0a62 0x7ac0fe84cf09ae 0x7f416f85310dfa 0x80610083a283d7)) (q (w 0x2c259bcb550a7d 0x24c196826f03e6 0x5a457789e90c46 0x101c20887c10516) (w 0x30ca5e5c8710fca 0xf644368c0d8c36 0x2f042d585b307a2 0x14fc51a83e5179a))) (q (q (w 0x14ac55988f91796 0x210421a8b9d0696 0x1f94439887110de 0x135426b84cf03d6) (w 0x1a4436d81fd0996 0x7ae16f85310dfa 0x7f62f583591149 0x2d32452cbf50a81)) (q (w 0x7141684b4d80d6 0x71c16a4bcb8642 0x27743858aa517eb 0xf9c2c74c278e7a) (w 0x2cde59b8c2f87d6 0x7aa606c5c91819 0xbec10d41eb82ca 0x1ed425687ff15e6)))) (q (q (q (w 0x10342088a351622 0x22942a0853d080e 0x1f3c36d85b91852 0x7ac402880b1012) (w 0x1c40685310dfa 0x1ecc2f48c248437 0x2d1c57884070822 0x1ece27f85c90c36)) (q (w 0x194a588c61914f1 0x1e43d54c25851e 0x1f0c1458ab3185a 0x15a41cb81169853) (w 0xb0c16080d10306 0x30a42a98653051e 0x1aa425a82fb113e 0x101c5788a3515e6))) (q (q (w 0x14f42a08411168e 0x30ce3cf861895e7 0x1b6c15187b315e5 0x16e429e85410d22) (w 0x29d23d9c007114a 0xbec44f879100f2 0x1aa414581690d9e 0x104451a8ab30f82)) (q (w 0x150429e8407081a 0x1b6c3d9886f114a 0x29d62e48b7e8f67 0x1b3461482fb113d) (w 0x2eb451886470aa6 0x1a44151841114ea 0x101c26a84cb1706 0x132c26a8ab5000e))))))) (q (q (q (q (q (q (w 0x1e4a518c4090f66 0x6740d182290396 0x18d4106820b145e 0x2acc1458b930c7e) (w 0x2e743ec88470f76 0xe841a5806100ea 0xfb427f8691179a 0x28c429f8a350a7e)) (q (w 0x135426586db156a 0x18d63d984cf09ae 0x28c61e883d91819 0x2ba31ac5b90c69) (w 0xcb40498159025e 0x101c097caef13d2 0x28d429f852b02d2 0x1c4c5e687c10516))) (q (q (w 0x21bc43887e50db6 0x2f0253ac841086a 0x30343e083d91772 0x1f9434884070822) (w 0x2f0255ac52b10e2 0x14fc51a83e51462 0x14ac55988f9156a 0xd2c53a85b310da)) (q (w 0x21bc4208435173a 0x133c31a87e510e2 0x1ecc26584d509ae 0x2c1231ac6910db6) (w 0x2fb441b47b386a6 0x13dc4158bb5012a 0x12b40978169110a 0x13fc51a8ab302d2)))) (q (q (q (w 0x221444187f10db6 0x1f1c204840d080e 0x14f442484350822 0x1ecc20887c70516) (w 0x2554161412f90e6 0x4bc2a047b3913e 0x15042d58c3e825f 0x4be4398007025e)) (q (w 0xf641b482c90c15 0x172430d864492ab 0x2c40fb826e9463 0x188c19680930c8a) (w 0xa2c0b48aef13d2 0x1fc420384110f8e 0x135442484cb110a 0x23e41e8882a83ef))) (q (q (w 0x22143f884ff181a 0x1b6c321853f07ca 0x21245ce84350d22 0x166a321c4cb09aa) (w 0x7dc321887d138e 0x10d443988830db6 0x13544248b9d0696 0xdfc55641f78996)) (q (w 0xf444f4882b039a 0x2acc60688f90f66 0x22143f886910a56 0x7dc2d585af10fa) (w 0x10d40768b9d12aa 0x4bc26584d51092 0xd02097c63510e6 0x148424841f784f2))))) (q (q (q (q (w 0x7ac097821a84f3 0x65a097c5310dfa 0x59409741eb846a 0xd6c06d8452825f) (w 0x166e30685908437 0x1b3c35286470dd6 0x190e51f85a08c6b 0x1ece34486db0b3e)) (q (w 0x11b247cc3050d99 0x13c53549558cf2 0x29ae2fe857a947f 0xe2253ac5e90ac9) (w 0x125c556c49507f2 0x2bce346843d156b 0x6ca5bfc5b3100d 0x6ca5c1c03b0ae6))) (q (q (w 0x2ca5c9c2c51402 0x10dc2374bad8106 0x296652c8894976b 0x2f062ff81ab0af1) (w 0x30a62cf81290b41 0x2a261dc5570af1 0x30fe4ce809304be 0x1e32621c435092d)) (q (w 0x39c3c64c4581c6 0x155c6144c4781de 0x2c32624c68b0b86 0x3ec3864c4b846a) (w 0x1d941d6883101ee 0x65c3928764989b 0x31461a98568989f 0x29da478c49d11e1)))) (q (q (q (w 0x256c2284c5381d2 0x31160748c4492b7 0x315626785010a79 0x315e1838b230681) (w 0x316625784b5089d 0x316e0ba817705a1 0x19ca62ec0dd08a1 0x11aa62fc6770aae)) (q (w 0x19e4630c4670072 0x31960e082d498c7 0xafc161829d1709 0x31a60b2811098cf) (w 0xb1a633cc6708dd 0x1a3c55d4c6b834a 0x31b620f83e29577 0x194a637c2e715e9))) (q (q (w 0x1a3c6064c718522 0x31ce2df839e981b 0x226263ac693092d 0xc8c19c48998cfe) (w 0x31e603a811698ef 0x31ee24a83f9092d 0x31f6346849f0929 0xcea63fc0dd1175)) (q (w 0xf5c2364c818646 0xa2c1054c8388d6 0x321e30f8644990b 0x1252644c27b067d) (w 0x124a645c49100b6 0x323e0828c8d8702 0x1a3421a849f1915 0x324e02884969923)))))) (q (q (q (q (q (w 0x3256030828b040d 0x1eca64bc1050935 0x3f416947b38c36 0x326e0e089309933) (w 0x2fda64ec0fd0229 0xe0424d4c9f8a0e 0x26e04d815a9943 0x328e32f86691915)) (q (w 0x32961c281cf14e5 0x11aa653c073022d 0x155c2be4ca98872 0x32b619182d29957) (w 0x1322657c43b1915 0x172c3514cb189c6 0x32d618282a89967 0x2ca65bc45f0589))) (q (q (w 0x226265cc41f010a 0x3444864cbb96ee 0x32fe1c48490997b 0x2602660c99d0b41) (w 0x10ec24a49818876 0x331618d83389987 0x186246bc67d11ad 0x19fc2334cc784ae)) (q (w 0x18bc2bc4cc989da 0x333626586d89997 0x15e2667c5b30b1d 0x117c2be4cd18bfe) (w 0x3356182833a99a7 0x1e4a66bc8c105a9 0x211c00a800f0032 0x2aae1958aaa99b3)))) (q (q (q (w 0xa0c114897713d2 0xe1460c4cdb8512 0x30663498493092a 0x237e1c2809111bd) (w 0x33762788085026d 0xb5418e80b7126d 0x82a66fc2d11796 0x167a670c1cd0502)) (q (w 0x1a4c45b4ce38d1e 0xeb2672c5a10b46 0x169a673c3cf095e 0x2f1a674c61b0d1e) (w 0xec0d74bc7864e 0x33b607682c499d7 0x27fe114831113fd 0x1c3a677c4d513e1))) (q (q (w 0xb4a387c43901ce 0x33c607e88c19182 0xa8606482b50541 0x9e215ac8130555) (w 0x1b3a13cc6910876 0x18242bf48138612 0xaa411a86d28c13 0x12c23f4cf38612)) (q (w 0x241a67ac10105aa 0xb52483c3230a0e 0x24643fb4cf781fa 0x5cc0bb8cb499f3) (w 0x33ee28388a282e7 0x288a0b9c1730fa1 0x3bc41a47d181a2 0x333422648358d0e))))) (q (q (q (q (w 0x1f3267fc42719fb 0x236423e4d018b7e 0x340e33882c491b3 0x228a682c1ad06cd) (w 0x5d467b4d0781fa 0x1e446f4cf782ee 0x34261e6839a91bf 0x1fda685c7610ed1)) (q (w 0xd9a686c6ef16e2 0x19a424d4d0f87b2 0x1bcc67c4d118dd6 0x1b7a67cc17502ee) (w 0x2372689c6a70a0e 0x3f467d4d158a0e 0x15e42ff89769a2f 0x199c32b81a5039a))) (q (q (w 0x340459e4d198b82 0x17042d08d190f9a 0x1bac32b8667025e 0x34343f981710c36) (w 0x33dc3ed852b0d22 0x316c18d86f50fbe 0x33e43f78b710fee 0x196c336831682e3)) (q (w 0x16b424d87cd0fc6 0x165c2c8836d0b6a 0x5d4306862f0c66 0xc5e67c87ef02f2) (w 0x126c1b685b30b25 0x5e418b86eb0cd2 0x33dc3ed852b0d22 0xb540798c5b0636)))) (q (q (q (w 0x2dc43fb817702ea 0x1f9a0baccf90fde 0x2c120b8c17502e2 0x2fe20bac3530b72) (w 0x3cc24d4177839a 0xc5e491861882f3 0x16842cbc3fb116d 0x5c60b881728f9b)) (q (w 0x5ce283837312f5 0x137a3edc66908dd 0x141c4b644df878e 0xf9c32489208fbf) (w 0x101c29f47e39686 0x1fbe0b283408fcf 0xd9a3d9c5c70f65 0x12745474b3d8076))) (q (q (w 0x1fca547c4350cfe 0x19ca0b8c1710dde 0x1fda35fc1210d7e 0x301a0b8cb7102e2) (w 0x10d463e47f38cf2 0x2dc63438b9c8fef 0x29e2541c5ad1505 0x16b45b54b9d8b5a)) (q (w 0x301e3458c2897f3 0x2b52614c68b18bd 0x41446f4ad58d0e 0x316e2e48ce091bf) (w 0x339a62fc16f19b9 0x17240bb4c7d8bb2 0x33762d68b5082ef 0x7f25f8c68717e1)))))))) (q (q (q (q (q (q (q (w 0x4457941fd89b2 0x17e62ec85f88023 0x319a4dbc687136d 0x16c408c4af38d0e) (w 0x319e2d88b248233 0x169a3bcc22d0ef1 0x2fc22d1c5a30cc2 0x136459c45a78872)) (q (w 0x2e861e38ba09673 0x2eea5a3c3c7168d 0x62c12c4bbb89b2 0xf5c1ed813a97e3) (w 0x133426983ac8277 0x25462a9895099c3 0x2dfa5fec01917f9 0x2cec49b4b7f8b7e))) (q (q (w 0xaa412782e3016e 0x253c16a81e1055a 0x24de0b881c10522 0x24dc0f0822f0551) (w 0xab249bc1c10522 0x78c1488937003e 0x62c2a981c10b62 0x339e0ca82ac926f)) (q (w 0x78a67bc427128d 0x2a120e1c1c300ca 0xdcc50a4cf98382 0x3f403b81129a03) (w 0x34661eb8b3c9a1b 0x346e21780f708fd 0xb8c6134d1d86e6 0x5c416a82d3038a)))) (q (q (q (w 0xb8c17282d09a3f 0x277e4ef85909a43 0xda2691c251049e 0x163a692c03b0ae6) (w 0x34a62a98d2786e6 0x11ec1cd8425152d 0x34ae07e8112952f 0x2042696c0f708f9)) (q (w 0x1e142884d2f8b76 0x34ce4458d318e76 0x2cba495c92b08d1 0xa6416a4b2f81de) (w 0x26e42264d3581fe 0xa45e14d3789b2 0x5c4227844d0d9e 0x34e6116819a9787))) (q (q (w 0x2be269dc7210335 0x8b406d80dd01aa 0x1dc0f281e30226 0x3f466b4af982e2) (w 0x1ba437386729a7b 0x1ba631486ea8dcf 0x15a42b282350bed 0x6400d4d3f8c9a)) (q (w 0x35063e28015001e 0x33226a1c4f30db1 0x12d43b44cc9893a 0x351e18386ce9a8b) (w 0x30620fbc16103ed 0x5c005851b0206 0x1ab428586de9a93 0x353645f86e09a97))))) (q (q (q (q (w 0x5c4285850d11cd 0x35462dc839a9a9f 0x14f26a9c2931155 0x25726aac53f078e) (w 0x5c44884d578b5a 0x295e0b88a569223 0x20b20dec1710379 0x5c437f482d82e2)) (q (w 0x1c0e0b887028dff 0x1c3249ac1711269 0x5c44ca470d82e2 0x1c2e0b8870a932b) (w 0x1cfa39ec1710e79 0x5c44ee473f82e2 0x1c260b8870893bb 0x85a39ac1710e69))) (q (q (w 0x5c4418421782e2 0x2d4e0b88b529063 0x239a5f1c17117c5 0x5c45be48e782e2) (w 0xc2e0b8830a96fb 0x2c825b0c17116c1 0x5c45b74b2182e2 0x2b9e0b88ae696df)) (q (w 0x309a552c1711549 0x5c46264c2782e2 0x337e0b88cde989b 0xad25e3c171178d) (w 0x3943c6417182e2 0x1c2c39881c8856b 0x137c3b0877e9ab3 0x356e385873c89bf)))) (q (q (q (w 0xdd430b89950f41 0x357644a892107de 0x19126afc4110f91 0x1c9a6b0c2430472) (w 0x22026b1c1990e16 0x1eb2344c6890d16 0x219400c800f002a 0x359e38683ac9acb)) (q (w 0xcec1a0831d16f9 0xb5432785909ad3 0x4f40a3813e9ad7 0x35b60c582ac828f) (w 0x1aac35485eb11cd 0x8126b7c6cf0da6 0x27126b8c20b005e 0x35ce2d189c582fa))) (q (q (w 0x1df639b877d09b5 0xaa415580271ac5 0x14341b7847a9ac7 0x8411681709aeb) (w 0x44408b82af01f6 0x35e60c882a89aef 0x1a4c0e783850b49 0x141428087649af7)) (q (w 0x35fe12886169afb 0x11ba6c0c34d1acd 0x11426c1c68701de 0x175c59c8d85926a) (w 0x36261488c989b0f 0x15e26c5c5c7180d 0x17841da8577167a 0x6e42d44b3d8bca)))))) (q (q (q (q (q (w 0x363e28388a09b1b 0x16826c8c051116d 0xa3c64c4d938b82 0x168402e859e9933) (w 0x365e2f285e31b2b 0x325a6ccc35308a1 0x7041684d9b870a 0x367e0e081e49b3b)) (q (w 0x1b826cec2911b39 0x60c52a4da194ae 0x17942f081e70746 0x368e06e811294ab) (w 0x369633b8a431679 0x1a346488435197d 0x25860e08960997f 0x168a6d3c6dd05ad))) (q (q (w 0x24c442b4da986da 0x167c0dc86931263 0x36ae2f285e30b46 0x22226d6c73f177d) (w 0xe41b34daf9132 0x15e467585769b63 0x17942f0821d19d7 0x36d637d88649b67)) (q (w 0x36de2f285e3180e 0x109c3398687108d 0x36e62f285e7084a 0x88c6ddcd971339) (w 0x36f62f185e50b42 0x211a6ddcdbb0b41 0x57c2a784ef142a 0xc8c5fb833f09fe)))) (q (q (q (w 0xdb46de869310ae 0x223437c888904e2 0x87414684210dea 0x57c4a94dbd8446) (w 0x16402a833f09fe 0x168c4ce832317ee 0x223437c888904e2 0x36fe11185e30dea)) (q (w 0x22dc02d805712a5 0x36ec1dd82230d26 0x36fc6de85430a96 0x88c2f285e30dea) (w 0x152e2df89c08a87 0x14bc02c80551279 0x338c349832f133a 0x89c2f1859f0b46))) (q (q (w 0x150c2f283bf0776 0x156111821d051a 0xa3628380fd1259 0xefe446854310ca) (w 0x215c34983851981 0x179411185e3077e 0x6e42a5405580aa 0x221402a868f0b42)) (q (w 0x9c42f285e31b6e 0x26a442340559016 0x190402a43bf893a 0x15e2297c5c900ab) (w 0x89c111887111b6 0xcfa2a1c5e50bc2 0x262c446454b82ca 0xb4246dc86504e2))))) (q (q (q (q (w 0xc6c2a5493d941a 0x219446d868f0dd6 0x236e13885e30bce 0xafc07480e30e95) (w 0x1bac18d833905f6 0x9c42f185e70d1e 0x1540f481ef039e 0x31c07483448e97)) (q (w 0xb0432a81570b3e 0xa3c0af80f3057e 0x246419f82d705f6 0x2234197832318ee) (w 0x73c0f781e90e96 0x88c3f685e30372 0x15413885e5044e 0x7a6567895e818f))) (q (q (w 0x215c19181ef81fa 0x1a3c349836d111a 0x178c06385a10b46 0x19546a140c78bca) (w 0xc140dc88890b42 0x179c19c894f05f6 0x9c42f285e10bc6 0x223434786ea8e97)) (q (w 0x178c2f3831b0646 0x31c3a588208fdb 0x1542e487ed11b6 0x1d2e21a8cc8818f) (w 0x13b433f843518c1 0x223419188f28fdb 0x215c29785a10d1e 0x17942f1805d070a)))) (q (q (q (w 0x236e1b680c709fe 0x2232479c52b018d 0x13fc479898b925e 0x17942d081b9018e) (w 0x22dc29786930bc6 0x168a46dc3bb11b6 0x262a297c5e30a5e 0x14bc0dc81f119c6)) (q (w 0x13fc02a85e50bc6 0x1f1202ac8db018e 0xcfc063c28b02c2 0x14be138832303e3) (w 0xb1a063c0c70681 0x44406882c303f2 0x7e617d833301fa 0x31a46dca6708dd))) (q (q (w 0x215c332827103f2 0x1954297888d0d22 0x36ba063c27103e2 0x17842f382fb060a) (w 0x144429a8d6e91e7 0x194c1bc84b70eee 0x2654217847f08fa 0x27742a982d5038e)) (q (w 0x175c39a8785042e 0x4041678cde8eef 0xc740c881950eee 0xce41a082a90556) (w 0xa445e582710bae 0x26523bbc05510f6 0x231c226802901ae 0x1b6421384cb19ea))))))) (q (q (q (q (q (q (w 0x23cc4ee8889108e 0xbec181830505fa 0x17842eb85e70eee 0x15443d82911796) (w 0x222467f88468eef 0xaa417d830511e6 0x15e42bb81830696 0x2084148877710e2)) (q (w 0x22343488857018e 0x17842f386550a5e 0x60c4a140c78bca 0x4fc14588a88eef) (w 0x27c455184cb01a2 0xd2c42388890632 0x15e42bd86830cfa 0x8741a0815f0eee))) (q (q (w 0x9c42f285e1044e 0x132c4e443198546 0x19f42bb86d90696 0xc144798889108e) (w 0x17842f3831905f6 0x59459b43198bca 0x2c323bbc05510f6 0x1be443248a98852)) (q (w 0x114c1e788a90eee 0x15a42b282a708a2 0x15443d85530b5a 0x211c18288890606) (w 0xc84473477791e6 0x211c1a987769153 0xc6618c887111e6 0x1dde1918c3d1119)))) (q (q (q (w 0x22324c5cc771119 0x22224d4c3230dea 0x26a419c83050df2 0xc643f749a984e2) (w 0xc6613889a910ca 0x9c428f87ef10c9 0x31c2f185e70dd6 0x9c44c58271198a)) (q (w 0x21c434285429317 0x2a4c3088d4e9353 0x175c353832311ba 0xb5a533c05510f6) (w 0x33165418cc188f2 0xde426a84d10a21 0xa64166847f1786 0x71c0e285d70ca6))) (q (q (w 0x65a664c05510f6 0x1b1c6ab856706b6 0x1c943c28cc90d8a 0x33140e289dd0e6a) (w 0x21ec2d685530bae 0x33c417f830700aa 0x2b2c4324cc583aa 0xccc37584ff0a3e)) (q (w 0x178c2f38cc50636 0xbfc59c8a67111a 0x36e44448847060e 0x208432e86810d0e) (w 0x197602a887b0b5a 0x7e613881f903e1 0x442533c027032d 0xc7419989dd1732))))) (q (q (q (q (w 0x175c11980fd05a6 0x14fc4324b9983aa 0x223437584ff0a3e 0x179c18d83230666) (w 0x32640fc451f8bc6 0x215c4d4898b0cba 0x326606383191042 0x8dc39a8c2f1865)) (q (w 0x159c18e83230a3e 0x2f2c6938b991932 0x262c32e81f9051e 0x154c06385d710ae) (w 0xc6441089a90b5a 0x1dda0fcc05510f6 0xc662f185e70636 0x147e11982370acd))) (q (q (w 0x31c138831903e1 0x1a4444640c783f2 0x22120f8c3190646 0x31e06381f98de6) (w 0x31e063852f1119 0x1bec432828d000d 0x258218cc80b05b6 0x24c4432452f8b62)) (q (w 0x197635186fb0d1a 0x19723bbc507140d 0x14bc410867b0632 0x21ec0e0827110e2) (w 0x2cf218cc80b00aa 0xa34297c857086a 0x1a6433986fb10ca 0x15e46d9865d0566)))) (q (q (q (w 0x179c0e083190cee 0x15443d85e50bc2 0x2d6218cc0c71016 0x25ac410465d932a) (w 0x3694423800709aa 0x22241468857093e 0xc6440586a10dee 0x367a18ccdb5018e)) (q (w 0x16d4138893180ee 0x25ae02a887b12c3 0x22124c5c6830af1 0x31c405831912d6) (w 0x70458989188633 0x2e6618388e692d7 0x2962498c5b51261 0x25844054a5986e6))) (q (q (w 0x156063805510f6 0x31e1bd810114c5 0xc64446805503f1 0x1c944ee40558c82) (w 0x134436541f9832e 0x2c4c16843198d52 0x13fc49e49618382 0x2c4e03b81e694c7)) (q (w 0x24f264cc37303dd 0x704191896b1982 0x331639f87a69983 0x1741c44cc98c32) (w 0x350e0c182a899ff 0x36d26abc2a70681 0x74a6d2c84713b2 0x1b320e9c5e50bc2)))))) (q (q (q (q (q (w 0xc8c3724daf8d4e 0x191428387e69b67 0x290c432885702ca 0x1542f085e30946) (w 0x5944de4db7911a 0x222402a85e10bc6 0x1a8c6db88470dee 0x36d24decdb50de6)) (q (w 0x26f434688571a2a 0x2224379888d0d4e 0x369441049bd8dee 0x22244de867b0cf2) (w 0x2f2c61349bd8dee 0x202c68a80069b4b 0x222435389bd05b2 0x36de379888d0dee))) (q (q (w 0x191420387771119 0x17842f180550de6 0xa8450989128eef 0x133c52b4227844e) (w 0x284e0c582a88543 0x215c21a82270ce5 0xc144ec88470eee 0x179c2ad8db71042)) (q (w 0x26f4350869d0d32 0x1bdc44685e51112 0x345429742278de6 0x1a642f382b30ce6) (w 0x222435389bd0d3a 0x1794379888d0dee 0x14be113887103a6 0x208434cc3051285)))) (q (q (q (w 0x21c40e981830a5e 0x36d437b8889044e 0x22543268d2683a7 0x14be213844c844f) (w 0x24aa34ec0dd1545 0x174c405477781da 0xd5c2b4492b83a6 0x1d944ca89bd831a)) (q (w 0x3ec07b853d099e 0x1dc0b281151166 0x141c689860f0bae 0x21ec2a9892b0b56) (w 0x223437d88650b8e 0x21c437b88890de6 0xaa2459c1d30b9a 0x211c21a8673051e))) (q (q (w 0x2084182818b13b2 0x24ac2f285e7000e 0x1bec432869b0d2e 0x173443886f71112) (w 0x74e459885703a6 0x245a34bc2fb0671 0xe2234dc27b02c2 0x3746cc48b380ae)) (q (w 0x146c24e84929257 0x345607980fd10ae 0x309a6dac06f1549 0x215a6dbc0d901a6) (w 0x34544234db98926 0x36ee55289dc9a2b 0x347a6dec0f50221 0x2c5268fc0d30612))))) (q (q (q (q (w 0x3043294b1580ee 0x265406982950226 0x2b12060c3a306ae 0x7ac2b24dbf8636) (w 0xc240de41eb8ad2 0xaa400e80d30602 0x60c0d781e3055a 0x208440585d7043a)) (q (w 0x370e0698d669b83 0x1b7a6e2c2930551 0x35da6e3c5090c1e 0x1a4442b84a915da) (w 0x93c37586550cc6 0xc141a0833b0636 0x74c2eb85e30bce 0x74c097885695db))) (q (q (w 0x12a43bb412f8d82 0x156c097847306e6 0x2bb441086870a86 0x1bf429f84ff0996) (w 0x135442385310d82 0x22140b285b30a82 0xa45b7454383a6 0xe8c6bbc3770eef)) (q (w 0x1dc3aa8115022e 0x211c57685431016 0x150427f84cb09aa 0x178c32284070a7e) (w 0x1bf40b280550bc2 0x22142d986c10a62 0x24cc13e454383a6 0x2bb439d84ff0e86)))) (q (q (q (w 0x2cdc6b784cb099e 0x21c42a987791872 0x14c42eb81d50b9e 0x93c4ec88470b66) (w 0x221418283410676 0x2bb26b7c16503a6 0x14fc2a084ff0996 0x276442381650a62)) (q (w 0x179c3488c3c95db 0xd7261ec31b0bc6 0xe7c6e4c70d0ea6 0x30f442b837301f6) (w 0x45c05b8aed081a 0x1dc2ad82b1022a 0xcec6b7880b0baa 0x160c0b2830513b2))) (q (q (w 0x2bb60e988850b66 0x86c62b8c4f0ad1 0x175c26a8353158e 0x1cea61ecc3902ca) (w 0x95c30c879f18aa 0x1a1c0978a851a52 0x30e459b8c3d108e 0x7542e788710aa6)) (q (w 0x1bf436d81650bae 0x22142d986c10a62 0x35da097c82103a6 0x15043aa83a309aa) (w 0x1dc0e988850b66 0x187b 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(7,1053962173398220933),(8,9187514495383337353363),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(25,125355601207437),(42,1925297),(77,8191286718314249896071),(94,155037179535383),(96,8052418701455096784774129522900998),(99,468430991934144519),(140,60480052568105),(148,1121523314164293729),(151,71032988846274876080398388),(157,923346238124064922),(163,1004423675800354956),(164,7674638251220450508936),(167,465518653411004255550139629704),(184,262461424171356899302904479748),(185,69825901371479),(186,55617265986644105547710549),(187,1108012515215138985),(188,9076798001593970114583),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(215,810742502202318980),(216,1026919682631073957),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(222,262474420308376188456381071364),(225,468430988847120391),(228,10847144907794660253702),(233,2040043),(238,6493974569610130817159),(244,47833453936662),(245,722988418740655753939327975428),(247,5839044670),(248,15772344383),(251,4026900497),(252,262460819671553603842240454660),(253,73751411787513494880026761),(254,68726255427661),(256,98531291680774055686422596),(267,1806001728584532012),(269,55531511914501),(275,495453140528382039),(286,73752924623199418436657316),(298,3355828239),(300,3557064724),(316,1148538315999994054),(326,8523620439),(336,2576175538225075449395465706487852),(344,29139205685253),(346,7859069662060277170216),(351,846777897163456660),(356,101167217877125),(375,1135011022027194523),(378,9076897086833086128283),(379,32988100558865),(389,37480611392548597437677612),(392,1139539361270186146),(395,38085258972476226283339822),(396,68726725238869),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(435,116561924366468),(436,125358017388676),(437,125358554259588),(451,2751725590),(452,126457663250566),(470,1837526928123871308),(472,923326993851793540),(475,932334193106534532),(478,986377388634980484),(479,71032693914591956730167337),(480,119860593524899),(537,14351972260597132320786),(544,981902380739747986),(547,4501446957881608257557),(564,990910679573102740),(568,9261364524272049627284),(585,999917878962077846),(588,1067452076055625780),(623,307041169708493863709477290060),(655,468429893160902701),(663,50583374045252),(673,1058473464170340449),(677,6510067760),(682,222108194734179),(684,15436906723),(701,1062977070777794724),(704,21103644616109065685745928690177458180),(715,131406002446470),(716,572010485164728352),(717,1076417492459208742),(721,1071984270166769830),(723,1026939476591943827),(761,1639378441399468108),(762,1639370194458083372),(763,1639378441399271468),(764,37480722248671019093557292),(772,73752924623204367514050724),(773,1135037413527748780),(779,1648378493358686254),(780,1648386740299874350),(794,42374132388109497791028127430919815206),(801,616568497283720817802066059390),(814,314468810091802611544410341380),(836,136905774579814),(843,12684083248),(844,8389042212),(845,8523161617),(846,46733808074805),(856,15053110685878018850874),(863,5152356035465265054677792481231003),(883,9408938487307757568178),(884,77078245480481981489201327),(895,213856219611140),(896,130300517498933),(897,216055242866692),(898,981902380337037398),(899,9999482902),(900,1751958533056086060),(901,222652312633348),(902,224851335888900),(903,959366236768223379),(904,3350799),(905,57181114761233),(906,3252501),(907,9335151479123860553876),(908,3318037),(909,3186971),(910,3219739),(911,3350811),(913,3219749),(914,3252517),(916,3350821),(917,3186983),(919,3252519),(921,3350823),(922,1769972931565568044),(923,1751958535203831884),(924,47834460635158),(925,1769972933713313868),(926,1819512527466643500),(927,1842030525603495980),(931,3350833),(932,56631627399209),(933,1139534415213011140),(935,3252549),(936,3318085),(938,57179973926953),(940,3252551),(941,3285319),(942,3318087),(943,15053002578593220976646),(944,1806001730732277836),(945,1824016129241759820),(946,1783483732595425356),(947,14647120165776485146642),(948,14757800630218742456338),(949,15052948535398095282194),(952,3318097),(954,224307217989731),(955,3099363781346339233798),(956,563007134804353069),(957,3318109),(958,32040076413534074370113612),(960,3318111),(965,80273342496875),(966,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(974,1134987379439861884),(977,1143994578694602878),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,810728206269186100),(984,9187509997278986576008),(985,140204444541154),(988,65592084914381524554621062),(998,609136625549358436973200851078),(1000,9999556640),(1002,3837377668281373466660),(1003,77078245480477032680317118),(1005,9261364524271848161428),(1007,69825498677335),(1009,4685909891720273322016),(1011,114905475432480),(1014,9335065929974877429893),(1015,6510051376),(1017,1121517267924459668),(1019,1121518367436087446),(1022,3837377668281373466665),(1033,563017029805056045),(1044,604183654732200676539210301577),(1045,1117012568181407864),(1046,2109620692289712716710386317246500),(1047,1035926876180766772),(1048,1787980734951243780),(1049,1144039658134085701),(1050,7859141737249454235781),(1051,1116972980930379896),(1052,1144039658134380649),(1053,1026937271394050132),(1098,56631157776466),(1099,463924093772251215),(1100,1139548160517644476),(1101,1139548160517644349),(1102,46732801212438),(1103,846777897163497605),(1104,69827377741886),(1105,51682885672982),(1106,53332488609824),(1107,69825297276990),(1108,32039854985043497454092332),(1109,46733271146546),(1110,5704745013),(1111,468430990793293846),(1112,56631157776406),(1113,126457663250575),(1114,923346238124015764),(1115,117661570228358),(1116,1071984270166614182),(1117,5838733332),(1118,2147663889),(1119,8254898198),(1120,51682885484566),(1121,136903425753172),(1122,4161183766),(1123,50583374045204),(1124,9408839395470833500310),(1125,1067469668241670228),(1126,75264709168100798149075113),(1127,495453140528439366),(1128,9408695258289840373902),(1129,1580821749363753036),(1130,468429892154327076),(1131,1139538264443338948),(1132,572017632124526614),(1133,4949452701291341344343972727504932),(1134,8523825246),(1135,1040449722765156487),(1136,9113790554088039424148),(1137,136905774579798),(1138,139104663568468),(1139,32039854985043497118449708),(1140,1148549309102653602),(1141,1098981675520925843),(1142,9002970478057333629075),(1143,990895282853150867),(1144,9003024538847128756372),(1145,129206910951477),(1146,1026919679208005684),(1147,1139529467276443796),(1148,68727664902197),(1149,1135032458745421929),(1150,47834460618772),(1151,69825498669118),(1152,46733808001044),(1153,70126220762169645747732615),(1154,1126021967399051411),(1155,69825498636310),(1156,8523137046),(1157,136903559987286),(1158,4026966036),(1159,117661570228391),(1160,38387896255756103330676780),(1161,69827377725500),(1162,14966317178),(1163,8523218976),(1164,8523235366),(1165,69827377725493),(1166,74357940935341590908985522),(1167,563000534983155732),(1168,572010484829143110),(1169,1652879343401680972),(1170,33551602663466231273193518),(1171,4949472510447700955404735215829140),(1172,990912327162527892),(1173,55531042127925),(1174,8523595798),(1175,8523595814),(1176,66527366086697),(1177,6510329873),(1178,32039670540121858879045636),(1179,477438192128532521),(1180,9002970490152766119957),(1181,109408386940996),(1182,69825297104934),(1183,130300517498940),(1184,109413085282471),(1185,4026966052),(1186,468430988847120392),(1187,55531511914578),(1188,563005485268770898),(1189,70124486732194071404748933),(1190,16980336855),(1191,4161183782),(1192,3837386693623106936873),(1193,9371945884229978734734),(1194,9187451443338951557268),(1195,81919790981188),(1196,130300517498972),(1197,3984965149813551693844),(1198,3984965149814021595204),(1199,5839142982),(1200,468430990793490473),(1201,8523259942),(1202,54431530385428),(1203,8523227183),(1204,11878760480),(1205,572014334193483817),(1206,6510329948),(1207,9003056068993060806852),(1208,50583239802933),(1209,68725987065941),(1210,936845489248256136),(1211,1148555905367113890),(1212,68723033899040),(1213,6308945990),(1214,69825498636358),(1215,12013527078),(1216,1108005919353659542),(1217,97315168100384),(1218,10133700616),(1219,454892702174330888),(1220,55528894308390),(1221,8707908163813708046500),(1222,114905475416096),(1223,69827377856604),(1224,604184865318429912086009036892),(1225,8389304373),(1226,218254266122244),(1227,7674638263316085088398),(1228,9187541525778134745284),(1229,55531511914516),(1230,95668787273862),(1231,6509723656),(1232,55530035380265),(1233,604184865318429912086008791125),(1234,999903583431557270),(1235,468429892288561160),(1236,1058473467928977508),(1237,119311373705301),(1238,8191327264457340993574),(1239,74357940935341591244529842),(1240,1026919676791791668),(1241,109408185516073),(1242,3557081110),(1243,70730019589193056174588066),(1244,563017029805252677),(1245,13355376725),(1246,468429893160738821),(1247,9194176534),(1248,57177826205734),(1249,55531511914549),(1250,8634116660276118233255),(1251,468430991464718404),(1252,50583239688245),(1253,5704687652),(1254,139654687867004),(1255,9003056068993059692581),(1256,67623992074260),(1257,53332488224785),(1258,6641584539998488272936),(1259,77078097897519442973646995),(1260,68725986992181),(1261,136901278285876),(1262,1783483730447679532),(1263,495453140528119846),(1264,68726725247027),(1265,4612172464368527114300),(1266,16711139452),(1267,57179302821929),(1268,1053946228801650850),(1269,7674624745369370738828),(1270,5839044646),(1271,68725651431484),(1272,563000536661000252),(1273,1126021967399051474),(1274,140202498285778),(1275,9194176532),(1276,9335151507164830122148),(1277,382843355278901268),(1278,936845489248239752),(1279,626471413061316077540284399778),(1280,9002839869819446468756),(1281,46732801359908),(1282,468430992605569092),(1283,6510329936),(1284,11275468809),(1285,9335097462319832473764),(1286,69825297104947),(1287,436895898602676292),(1288,53332153114677),(1289,454896551270432809),(1290,5839167558),(1291,81919790981202),(1292,1148553160883396798),(1293,2147549191),(1294,122602056810528),(1295,47833453740054),(1296,53332622442513),(1297,2751725588),(1298,8560320698775009263749),(1299,71939646587759314225987749),(1300,139648782286864),(1301,604181237950603217833564741682),(1302,9371909852130196578344),(1303,1148553160883421371),(1304,9408902454111483855017),(1305,9076811516241478590614),(1306,38085074455495893823635532),(1307,130300517253180),(1308,73753035317191154129739940),(1309,9003056068993060806820),(1310,139654687866976),(1311,9076843046387410083975),(1312,9002984003701568995476),(1313,1121523864994226360),(1314,8523404687681584226503),(1315,609133602681335011797570863156),(1316,4058752127208035762198),(1317,7674638264415596716168),(1318,8117414164280642797713),(1319,74357239914028594649227462),(1320,9076811514592278274246),(1321,468429892288282644),(1322,604185772012245137718694453256),(1323,38387490413869084560539692),(1324,468430992404308006),(1325,414377900465856583),(1326,9187586561774408368312),(1327,1121523316177961144),(1328,9261364506677715837076),(1329,122604069830694),(1330,1126004373065261234),(1331,10773132750418941878293),(1332,56630687973398),(1333,1044961021390258340),(1334,1022420481855627428),(1335,1022418282630906004),(1336,9408911461862038323366),(1337,1040457422433992870),(1338,1067410293070250052),(1339,8449437547608159715461),(1340,495453140528439334),(1341,9335151505515361108132),(1342,136354542370936),(1343,8301827554674377588872),(1344,8117414159882596286597),(1345,544992186539229222),(1346,56631627538470),(1347,9335151509363249086587),(1348,468430991934390280),(1349,8781650092566125265041),(1350,56630687997974),(1351,1139534415213011092),(1352,9076870068535266418886),(1353,69827377872958),(1354,1135032458745126981),(1355,4949452701289053749914950640992326),(1356,131400163344446),(1357,468429891281420293),(1358,614087176374680818892150145172),(1359,4612172464368527310884),(1360,465521072037195040879723323460),(1361,382843355748802580),(1362,26642407428),(1363,495453140528414761),(1364,7822234720708013883476),(1365,1148555356550946997),(1366,609136020532996765652402487430),(1367,436899746557460497),(1368,968371786755506323),(1369,14429888659),(1370,74357424381469331744276614),(1371,34088216174613),(1372,1098981675520925859),(1373,1148555359436914878),(1374,9261364504478491115668),(1375,15053020599039849799758),(1376,4501496501875354673202),(1377,4160929811),(1378,507923),(1379,53332421550148),(1380,572010485097603104),(1381,563003286044188704),(1382,77078171589914098054824056),(1383,5570543638),(1384,9003002018649834406069),(1385,1139529467276443829),(1386,8117540287063797440645),(1387,1117015317564457080),(1388,7674638256168252801157),(1389,1004420928631717972),(1390,55531042111529),(1391,27490542338055),(1392,1144034165945630846),(1393,6494033124651959386247),(1394,76775201828339497806086180),(1395,37480722140567033904218156),(1396,563003285440167968),(1397,16912310332),(1398,77077692019554692943847477),(1399,68916889244808477129744544),(1400,8389484636),(1401,544758000333941088814342766726),(1402,67076786634811),(1403,68725651243067),(1404,31435761041623611317862406),(1405,9408965508355497582782),(1406,468400752680050696),(1407,1117010915222388856),(1408,69827176046639),(1409,9076798001593969074199),(1410,455616642962511951453179519044),(1411,9150431836806961201300),(1412,110016861820443818581393452),(1413,486445941139406933),(1414,4575283472122610548780),(1415,4575283472122811891761),(1416,906210193757602915668940144678),(1417,57177826205732),(1418,109408386940969),(1419,4575283472122610548785),(1420,3984965149810598518789),(1421,1517771354580566092),(1422,3288719382),(1423,7674633752568625479820),(1424,3099287203109908037636),(1425,68725651152941),(1426,468430992873914404),(1427,604183656060510370532804591776),(1428,58830852235300),(1429,139654621560957),(1430,136354475270269),(1431,7859209291242790887558),(1432,3837359668728485675049),(1433,9003002018100078084165),(1434,9076798001594171441302),(1435,3837386691975785865248),(1436,563007134804648013),(1437,468430992672219143),(1438,1099007517265797332),(1439,8389361723),(1440,69827377455136),(1441,572024229395554336),(1442,68726725247067),(1443,563007134804615245),(1444,37782953708079925550268453),(1445,468430992873758767),(1446,46731391803397),(1447,46731995906053),(1448,486445941273698340),(1449,262473817100029646078455365636),(1450,468430992672809039),(1451,468429889805295621),(1452,14610393321811267543116),(1453,1135029716073300092),(1454,486445941273698372),(1455,468429892825489444),(1456,2515281262251981704483687591100420),(1457,9335169511114757439652),(1458,4575283473772683313201),(1459,3837377684776262672452),(1460,8523702366),(1461,468430992873545735),(1462,9003002018100078477460),(1463,3099287204209620992004),(1464,990910129817288885),(1465,8523595835),(1466,468425493906563080),(1467,12684083232),(1468,8456732779),(1469,563017030409003053),(1470,1819512527466668073),(1471,126455112474729),(1472,8389091360),(1473,1049447026616762533),(1474,108312969494662),(1475,37782769240639187515318308),(1476,225202523840102409),(1477,3837107435808439205893),(1478,130307430326404),(1479,3837386660634603618309),(1480,2751725575),(1481,604183654732200676539210301572),(1482,53332622827552),(1483,69825498570784),(1484,309517049676330112222100930606),(1485,9003002017000365523125),(1486,544996034964398118),(1487,972895727079120967),(1488,468429892288651341),(1489,9408947493956987895931),(1490,68916889253817325651927200),(1491,1783486482179801134),(1492,572024229395554366),(1493,33539064479766),(1494,7674638263316085088392),(1495,58830852235332),(1496,69826370846779),(1497,7932996257091530309764),(1498,9003002020299101733012),(1499,932341890627543180),(1500,127008023109777),(1501,68725181653069),(1502,32947139744651717431099436),(1503,1837529677708247086),(1504,9003056068993060610221),(1505,20771662150582052776581281220162371590),(1506,68725651497020),(1507,38387305887874955239481388),(1508,69822209974304),(1509,6912622639),(1510,468427692862636064),(1511,53332018831392),(1512,614092616688596178395094204566),(1513,57179973910569),(1514,563017029805285453),(1515,9408947493957323702462),(1516,119688342092277902572355646),(1517,74357129229057803178737672),(1518,116004651442244),(1519,609133602681357503402127097941),(1520,37480611536681379847323724),(1521,314468809981099630207420448812),(1522,50583642480708),(1523,140204376555640),(1524,56631627472937),(1525,999917878961684551),(1526,7674638256168252850309),(1527,73752887684684622807072900),(1528,55528894308372),(1529,113809185407112),(1530,56628204453895),(1531,8523849822),(1532,544992186538844167),(1533,108308875231240),(1534,8634058124478226407589),(1535,8634103167071704154309),(1536,4949487368146208612756414021615764),(1537,14942434715138039472204),(1538,8523833382),(1539,9187550532977523703905),(1540,136903559970902),(1541,121502544691217),(1542,631420755293017883389604470946),(1543,74357498236005667501834374),(1544,34637233782792),(1545,4161232934),(1546,73752444949314404689027219),(1547,1144052860663341242),(1548,69823657410009289765077124),(1549,136903425769556),(1550,69827377872990),(1551,8117490733720645304465),(1552,15089670863666976956420),(1553,936844940499099788),(1554,98414478770258),(1555,262474420308403212803259908100),(1556,9224493560170953719986),(1557,68722698330144),(1558,569517405508739995734220275814),(1559,468430992672694351),(1560,9002970478057132277924),(1561,1765480330611507246),(1562,44534985916438),(1563,468430992873742368),(1564,563007134804754509),(1565,9003074085041173471396),(1566,39048607932427327720979578705139654677),(1567,50781046356990708696547462),(1568,9076798002144061571143),(1569,9076770979996407218326),(1570,815243901531111464),(1571,7859128219301800099880),(1572,1121527164602982497),(1573,4575283472122610548773),(1574,32040002613045330979684356),(1576,468429893161099300),(1577,1031425481885761669),(1578,563003285842878496),(1579,68725651120160),(1580,52232909922324),(1581,1040432680737775752),(1582,46734747664437),(1583,1013422626436186257),(1584,9003002018649834406021),(1585,9187469459386929922181),(1586,56628204609558),(1587,463926291520102436),(1588,6509740052),(1589,73752924452054386326446228),(1590,8707854107422026244236),(1591,53881573187643),(1592,67076786634805),(1593,544974042382540808),(1594,8523368657784919343254),(1595,8523317296),(1596,2147647505),(1597,9076770979996205965462),(1598,1837528577726980174),(1599,47834460495904),(1600,8523317280),(1601,9002984002601856114836),(1602,8560118005452541927560),(1603,8707908164912011411631),(1604,34087612186641),(1605,9076798002144061571207),(1606,8191327264457945694343),(1607,999917878962151559),(1608,1121518367436087431),(1609,74356907868128915443753095),(1610,8560050449808729710601),(1611,9076798001593970114695),(1612,6912925758),(1613,572013784035156009),(1614,5838733320),(1615,69827377766487),(1616,74357129229057803783684231),(1617,1130525566757953671),(1618,1040457422433755271),(1619,22542136016913),(1620,9003002018649833898131),(1621,9003056070092773687460),(1622,8523235350),(1623,9076798003793396162695),(1624,9224385468831423414426),(1625,75264709168100248393285801),(1626,68723033915428),(1627,604180331256179953477579325604),(1628,923334691372802184),(1629,9335178530960542515232),(1630,9999712309),(1631,75264118773202451481403598),(1632,572014334193623081),(1633,9076798003793396162710),(1634,1652879341253935148),(1635,1648386740299874343),(1636,38085258972469627871150124),(1637,9003087595839921340580),(1638,9335178535360133562461),(1639,544996034964373574),(1640,9003056068993060544676),(1641,604184865318429941228973097109),(1642,68723637919776),(1643,51682885287958),(1644,981901280825409620),(1645,9408893419422357930129),(1646,544994935452770340),(1647,262474420013228281626552745988),(1648,15053020599040051159118),(1649,9408911461862038323398),(1650,71939646596776409689276550),(1651,454892702778163205),(1652,1148545463832068262),(1653,604186074354943536044875022504),(1654,9002970475858109022372),(1655,563003285440069692),(1656,6308945982),(1657,563000534513369133),(1658,47834259144711),(1659,55531511930965),(1660,56631627538473),(1661,572010484829167638),(1662,626473226745202394264494555204),(1663,126457663250599),(1664,6912925781),(1665,9002961468658854166676),(1666,8449563661043385147557),(1667,6308946005),(1668,490949539357368390),(1669,262470492332660276116754890770),(1670,5838807060),(1671,130306356584580),(1672,631423777755100336306609701014),(1673,572025879535558743),(1674,1058469620778434583),(1675,69825498636373),(1676,121510263562405),(1677,5839044627),(1678,6912925715),(1679,2535563674876877900183648356966404),(1680,4094124070),(1681,468430989384081446),(1682,128106796458149),(1683,495453140528414807),(1684,495453140528439383),(1685,5838635016),(1686,51682885648403),(1687,9371702663459204046949),(1688,38085074460002242498510924),(1689,76771438557433324471173196),(1690,5838782483),(1691,563017029335531597),(1692,10773348927599706152964),(1693,14315123789751604518916),(1694,6308945958),(1695,110016824845891427021455428),(1696,981897982155816976),(1697,90713736257586),(1698,14757823148216879308818),(1699,68727664771117),(1700,1040455223477985427),(1701,69826371084375),(1702,69826370846742),(1703,314468810017979606455237853228),(1704,544991085618315332),(1705,46733271195701),(1706,53332622811168),(1707,238717171012993045),(1708,30829305680793252013326340),(1709,32038674249289996760563716),(1710,2576140871672403003661194046357508),(1711,1134986279256858705),(1712,1071984268623061157),(1713,247606143699950350403966746630),(1714,1008926177124515936),(1715,32039854985043494433767428),(1716,1819512527600820256),(1717,495453140527923222),(1718,454892702778335252),(1720,8560118009301034123397),(1721,589330189420618157237992784041),(1722,69824827506767),(1724,454896551270432813),(1725,8560329705974398263431),(1726,14610298741271156154444),(1727,1648378493358686257),(1728,262470492295739758670963064836),(1729,8117526774614708363397),(1730,262468980880201815603684622340),(1731,39048607934904416909954503054121287684),(1732,5838979125),(1733,1121527164602957921),(1734,9076870067985174806567),(1735,572025878663061566),(1736,117661570228361),(1737,9076870067985376362662),(1738,9076870068535266394247),(1739,1108014716520554631),(1740,55531042127892),(1741,9076838537839242788999),(1742,56629010014249),(1743,468430989316923400),(1744,314473646016419480950440149036),(1745,46732801130504),(1746,32040334510303126428467204),(1747,572018181947047958),(1748,1071984270166507591),(1749,8671014676763920818273),(1750,33551602663459632861003820),(1751,69827377856572),(1752,116561924366485),(1753,8523726942),(1754,26642407433),(1755,262474420308416725801299705877),(1756,8670969632521310093398),(1757,3910970977696532848644),(1758,2147647507),(1759,1564691),(1760,4766811966053257698892452165206024),(1761,262470492037476325643882905604),(1762,32989308690468),(1763,572024229798355023),(1764,30226244885681618611650564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9438a8b8f01c1 0x2e3e2eb84cf09aa 0x1cfc354879b1611 0xc6c19f827311ce) (w 0x315c59f84ff0dd6 0x179c3488b8f0a7a 0x215a5c7c5d70bc6 0x10245c78c4f81fa)) (q (w 0x45c05b8c3d081a 0x175403b855b022a 0x150c576812f1016 0x59444285830b66) (w 0x74c36085310dfa 0x5a42ad8ba4825f 0x132c26a89a9108e 0x253c2a082fb1042))) (q (q (w 0x22dc0dc81f10676 0x365c2d084070846 0x178c2e48a3119c6 0x17942f083bb076a) (w 0x1a3c0b2853100aa 0x338c2038b1483e3 0x17942f085e30c8a 0x74c44285bf00aa)) (q (w 0x261c167833a8a87 0x2bb603b8115060a 0x2bb441080fd000d 0x4542a185c110e2) (w 0x21ec0f8880b00ee 0x14c40b286fd025e 0x36e2097c1d30d82 0x16cc1d0836d06e6)))) (q (q (q (w 0x254a0f8c1d3110a 0x3f442b8d7b013e 0x45407981f110f6 0x10843e2807502c2) (w 0x101c2a2854d0a92 0xeec11185e30c8a 0x1bd402a85e50bc2 0x4545fc80c0813f)) (q (w 0x1cd43a1827d00ea 0x2d041a08b0113ba 0x1b342f685530bae 0x1a9c0e98885060a) (w 0x3741a98aa28183 0x146c24e854e83e3 0x19c08781708447 0x34a41d0861100de))) (q (q (w 0x57c111885706e6 0x244c26585d70182 0x211c35386cd0bda 0x1c2a060c30503e2) (w 0x454158854397f2 0x194c209829500ea 0x239c39e84b10ee2 0x175c5a083411602)) (q (w 0xc1436685ed0aa6 0x151635381d3110a 0x215c25784b11129 0x15140af82230efa) (w 0x7c442380c1185e 0x175c18289130996 0x3062a98c3910ca 0xe841a9836d1a29))))) (q (q (q (q (w 0x356a258c1150746 0x2b1430885458ef2 0x175c1918a93067e 0x1bc03385499682) (w 0x88a258c4b10a9b 0xdc46c3477989de 0xe6c0378067021e 0x359a576c3530746)) (q (w 0x183c03780670a16 0x347469483a1152e 0x3b43bc885706e6 0x2bb4423868709de) (w 0x30e42eb84b102be 0x1522258c8210aa6 0x10d42368369003a 0x2fe41da8687093a))) (q (q (w 0x45c0688871022a 0x65a2a4c1d3110a 0x1c2c2f68aed8e4e 0xd4c06d85650ad2) (w 0x2dc5fc8549108e 0x74c4428115022e 0x313c41088710aa6 0x21c4432854d022a)) (q (w 0x15362688be48a93 0x142c23d4b1586a6 0x1de442b8373085a 0x1dbc39d8b15108e) (w 0x15240af81610826 0x30e406084b1185e 0x173c43d88710aa6 0x27c2d5863f0b92)))) (q (q (q (w 0x1bd444685d703aa 0x2dc6ad409f90ca 0xc1c0258325004e 0x79c5a08115022e) (w 0x5841a089c1067e 0x10843aa87c504f6 0x22142df85d7080e 0x1e52060c07703a6)) (q (w 0x17d458084b18e12 0x1b341a083cf0462 0x2d0435385d71226 0x2a4c2c6839e8a93) (w 0x79c0de83310052 0x2084583818303c6 0x152417d8305060e 0x45408b80b701a2))) (q (q (w 0x22142df85d71682 0x156c405807703a6 0x1de445688468a93 0x16fc3aa837310ae) (w 0x164a31fc1d3110a 0x6143278295037a 0xabc155838b06aa 0x175c06e869d1aa6)) (q (w 0x1f160e988850b7e 0x7414982770379 0x6bc6e081e303ce 0xe7c1a5857f0306) (w 0x1a0c42b83731a3a 0x18fc3e288470ef2 0x175c10e82a3060a 0x22142df85e50bc2)))))) (q (q (q (q (q (w 0x876405807703a6 0x2a4c0c1858d03c5 0x29541a583350afe 0x17942f087550746) (w 0x1dc0e988850b7e 0x1dbc2a6873a8c7f 0x175c1c583710826 0x183c2688bbc8f8b)) (q (w 0xcdc54989130d9a 0x60c0f3833504ee 0x1f141cf834b0afe 0x17942f085d71776) (w 0x74c44285bf0d4e 0x1df448947c58ab6 0x11ec19b850b14ab 0x60c21281e71aea))) (q (q (w 0xd2c1e2857f08de 0x1de442b8373073e 0x1f1442380ed09de 0x87441086850c7e) (w 0x17542a4815f02c2 0x16fc2f285d70b06 0x191403b81d3110a 0x2194446880b0182)) (q (w 0x8762f085e300aa 0xd04023870b16f9 0x175c18289870562 0x1dc08b8115016e) (w 0x1241ab8b208a93 0x16fc3aa83a315ba 0x2dc03b81d3110a 0x6e45be89c08c7f)))) (q (q (q (w 0x1a4c1be85a90eba 0x17942eb85e308e6 0x21ec0e988850b7e 0x9dc0f3475d86da) (w 0x11e442b4187830e 0x1241f3875d1222 0xefc520475d8bae 0x215c07d8b20877f)) (q (w 0xd5c4238687077e 0x1d744d0834b06a6 0x3442a488210c7e 0x2d0408a8117016e) (w 0x170443881870d4e 0x154060864510f6 0x16fc03b85e10bc6 0x215a1dfc1d3110a))) (q (q (w 0x2c0411188a11a9e 0x132c4238293066a 0x7c415481e716be 0x175c182818b1226) (w 0x16fc03b81870d4e 0x15260af81d3110a 0x27043be83371225 0x16a448881b90a16)) (q (w 0x11bc42b866306de 0x1a1c07684ef0ef2 0xdb41a5834f108e 0x175c3aa83a315ba) (w 0x1dc0c386a70bca 0x57c0e988850b7e 0x21c41df85491042 0x154322887b0b82))))) (q (q (q (q (w 0x219406085e10bc6 0x179658d84128a93 0xd4c58a89a107ce 0x142c58d463f8bae) (w 0x1d762eb89110826 0x1d741f583e90dbd 0x18fc423877910ae 0x57c0b08549168e)) (q (w 0x17044388187077e 0x304322821d10f6 0x27c40585bf00ee 0x219437a888d0d4e) (w 0x1542f085e3025e 0x79204fc1d3110a 0x44a060c1bd16fa 0xd6c2b4412f81aa))) (q (q (w 0x103432e421d831a 0x60c2a0853d0386 0xc5436c8b070996 0x179c5a780dd1042) (w 0x1bbc44685e10bae 0x45408b80b701a2 0x59440580770b7e 0x27c44486f910ca)) (q (w 0x32ea1dfc1d3110a 0x15262f085e7063e 0x10341d183cb0a81 0x300c5be89308c7f) (w 0x1d760e988850bae 0x132c36c82fb1901 0x211c2a4875d0a7a 0x160c2ea867d077e)))) (q (q (q (w 0x1bbc44685e10bce 0x202c03b85bf0c7e 0x21940b281d3110a 0xefe04f88890df2) (w 0x20844ca8047130d 0x2d6458680071632 0x175c28185090a0e 0x21c405b85bf00ee)) (q (w 0x2f222a4c1d3110a 0x1ab43b18be316fa 0x2dcc29f84091222 0x170443881870a92) (w 0x22342eb83bf10f6 0x18fc08b81150dde 0x221440580770b7e 0x1be4432816503a6))) (q (q (w 0x19721dfc09f1112 0xe8c29f80490052 0xefc32284070eaa 0x45408b80b70c7e) (w 0x21940b280770b7e 0x178c37786f9111a 0x221402a85e10bae 0x202c04f888903a6)) (q (w 0xd5c0138568877f 0x45c5fc80b7132a 0x154c0e98885022a 0xd4c06a84508a93) (w 0x226232ec5d7126a 0x4440698821062a 0x265432e8847154a 0x2d642a4806f00ce))))))) (q (q (q (q (q (q (w 0x179e2f085d70bce 0x10341a78b670a81 0x14f425988dc8cbb 0x2d8455281108ebb) (w 0x1d942a4806f00ce 0x19742f3853d0eba 0x22242eb8553166e 0x23cc640454982ca)) (q (w 0x19f44d48b3d1042 0x1d0a2ebc8710b9e 0x9f403780670e06 0x259c11783a10bcf) (w 0xcfc19d8ac506da 0x108c1918dab0142 0x21ec2e48645080e 0xed42f185d70a92))) (q (q (w 0x75402a85e10776 0x21940b286ef111a 0x175a02ac8890df2 0x21940b280550b72) (w 0x221437786f9111a 0x27c1df888903a6 0x27e18f8bb080ab 0x1b2a0e9c2570e7d)) (q (w 0x6fc4ca43b589b2 0x12bc36543bb93ba 0x3ec38643bf8d52 0xc04366442381ee) (w 0x7c4ca45498d56 0x17860b28cd48baf 0x3f40228043143d 0x1d7639a872c8bc7)))) (q (q (q (w 0xc7c39e47c58392 0x109c69b480b864a 0x211e0dc82d69043 0x164242bc22d0551) (w 0x135c55748658c8e 0x21ee080899490e3 0x221619c81d7129d 0x1642063c1c7018d)) (q (w 0xaa2444c25304b6 0xa4419c894f03ae 0x6e40c18202911b 0x251c1a988d491e7) (w 0x24c60b38c8891ab 0x266c32682a70ad1 0x6e44a749a9928e 0x2c6e06f8994955f))) (q (q (w 0x44a59ec18304b1 0x7925c7c06501f6 0x79a5d2c0450096 0x12bc5f24bb18056) (w 0x313e1f78c1c987b 0x1372644c50d08f6 0x33a26ec7610efe 0x5b43e5477f81c6)) (q (w 0x1c345d2847e9977 0x13445e24ba58846 0x2ebc2578b60978b 0xd4c4a383751742) (w 0xfb406d842715ba 0x35be5d085409a2b 0x35d618a84f31539 0x35d26bbcb150759))))) (q (q (q (q (w 0x35da6bac69502d6 0x17b43664d778e1a 0x365e2138d989b0f 0x34545d08baf1aed) (w 0x36c1f68add06a6 0xcd40f24d1581aa 0x2e440df806505ae 0x109c4af8d971a2a)) (q (w 0x203a68ac0fd1146 0xeb44018b391aea 0x1c344a384af19c2 0x109c4af83ed0ab6) (w 0x36c06880fd1146 0x34544048d9701aa 0x35d6213895f06ea 0x33826cbc07303cd))) (q (q (w 0x14d428281110846 0x78a6d5c427089e 0x3ec032847f0096 0x1b6435286de9b73) (w 0x372e37c886a9b83 0x15026e6c6ab0d99 0x373e670844d078a 0x2e943868d391b71)) (q (w 0xf1c5e94ba58e52 0x3746686844b1b73 0x176c6e9c3230dc1 0x37441d68dd58bbe) (w 0x1e3c23f83ed0a22 0x36c06a80fd174a 0x109c1518d751a1a 0x112c5988d07095e)))) (q (q (q (w 0xeb2598cd071a1a 0xc8c6a685db069a 0x109c23f83ed0a16 0x1a043428a949ba3) (w 0x8d411982c50da2 0x1cf45be81e70306 0x194c0dd828f052e 0xdd43ba870b15f2)) (q (w 0xeac25b807706e6 0x1a5416f8dd10a22 0x341c23f83ed01a2 0x35407e8ba50f1e) (w 0xa8c6ba8d0d01b6 0xeae2138b31089a 0xeac368c165070d 0x34e40f243ab81fa))) (q (q (w 0xe3c0894af983c6 0x8c08b4b3188fe 0x11442278dab0a6a 0x3f45984d39884e) (w 0x203a598c42708a2 0x375e26c8dab8df2 0x37666a385f5077d 0x27a4407824b1785)) (q (w 0xa3c14b82c3062a 0x15541d684b70ca6 0xdcc1ba870b0e1a 0x2024213869505be) (w 0xfb440286850f9e 0x163416b4bc380aa 0x2f0a6eecd4d1bb7 0x109c23f88a3069a)))))) (q (q (q (q (q (w 0x36c0688d750896 0xeac07e8b3101aa 0x12c48485109787 0x1d841d687890e1a) (w 0x12bc23f83ed1012 0x200c5e1844d1bae 0x228c59880d501b6 0x2f0e1d5842701fa)) (q (w 0x1c346bacdcf0759 0x5942808115008a 0x35406d88091786 0x109c23f83ed1662) (w 0xeae1d580fd1146 0x23e25e1c3751329 0x209a6e7c5d90bbe 0x36e42264dd78de2))) (q (q (w 0x3f42858dd1075a 0x375c213895f07da 0x2e9440c881f104a 0x109c06a80dd1a2a) (w 0x1a9c41083ac9b73 0x37626e8c50b0a1a 0x1e6c1d384af096e 0x109c06a80dd174a)) (q (w 0xfb41f487549baf 0x37443c78dd70a22 0x35468a8ba51b72 0xeac683881f084e) (w 0x34aa68acb3101ba 0x345668a80db00da 0x4526dcc359141d 0x108c0328dd182ca)))) (q (q (q (w 0x14146be83ad132a 0x34e406a80db0a02 0x109c6dc8d07103e 0x36e60b2854080cb) (w 0x33842268dd7878a 0x3540328ba5075a 0x109c40f8d3901b6 0xeac68385010a0a)) (q (w 0x14d463f40659a2a 0x341c03280dd089e 0xaba032c4271a2a 0x2cc25d2c3030322) (w 0x1943fd8c7f81ba 0xc1c6c343ab8756 0x361e17f8dcc9a2b 0x37661aa836f1acd))) (q (q (w 0x2e2a5d8c0231761 0x9c0f34b8b803e 0x17941d14ddf803e 0x177c2ee86529bc3) (w 0x61418182ae9bc7 0x379e35683ac9bcb 0x62c14881850b01 0x37a6048805e8b03)) (q (w 0x37ae35782e30dc5 0x170430d855719c5 0x29ee33e8a7a9bdb 0x1d926f7c7630aa9) (w 0x37126f8c4d909a2 0xb9c3584dc58602 0xba432946b18966 0xd341ba8dd89be7))))) (q (q (q (q (w 0x30e07f80c29bb3 0x1b4c6fac3cd0be9 0x155c30d8d929bef 0x1bbc6e54d938d1e) (w 0x37ee33385769bf3 0x2b0a6fec5c10aed 0x364c40e4ac381fe 0x21fa6ffc81b104e)) (q (w 0x38060dc81c11b26 0x364a701c607035d 0x37f2702cd350372 0x126433e8dfd8aae) (w 0x8a2703c81b103a 0x154188422980aa 0x27a602a89e88623 0x52007c055001d))) (q (q (w 0x15400c401580aa 0x300602a8c008033 0x26da5ffc05517fd 0x15460649b780aa) (w 0x336e02a8cda981b 0x2ff24ffc05513fd 0x1546b94bfd80aa 0x15602a89c49ae7)) (q (w 0x1fa24e2caf1110d 0x5f43f287f91b26 0x382e6c988609c13 0x1eba57ac6ab15e9) (w 0xc8439e4e0d801e 0x2b06560898e9c1f 0x1eaa708c0190f39 0x384e0078019002a)))) (q (q (q (w 0x33a2032c1d500c9 0xdb423f4e158b92 0x25c64b888269c2f 0xe6a70cc29119e9) (w 0x383270dc3ed07d2 0x3342706c019002a 0x38762e78cd18342 0x387e00780190f19)) (q (w 0x2382710c32d0451 0x23a437548e18caa 0x2c72474c66b0536 0x2b0c19f89950202) (w 0x315c39e4e238642 0x350c2bd4e25967e 0x350e36785e90c96 0x1b4a711ce231c49))) (q (q (w 0xccc45f4e25860a 0x11fa713c8210da6 0x108c08a870d008a 0xeb4213816501aa) (w 0x113401485010a0a 0xf347134e29884e 0xaa2713c427089a 0x375c7144e2b8c96)) (q (w 0x375e4638427089a 0x109c23f838f0899 0x11342ad8a949c53 0x1cfc3ba4e2d884e) (w 0x194c190855d0b16 0x157605c8ac31a6a 0x389c3c387811c45 0xe9401480fd0a22)))))))) (q (q (q (q (q (q (q (w 0xe96213844d074e 0x109c3bac3ed12bd 0x1e5c6bb85f49c47 0xccc16b804b132a) (w 0x11fc2ae8e29022a 0xefc5e28d4701fa 0x375c7118d31096e 0x231c213844d0052)) (q (w 0x231c6eb83a5167e 0x15762e28caa874b 0x694342837310fe 0x11341a58e2d10ea) (w 0xe94032880f12be 0x547084cab884e 0x158c6b14d77801e 0x358c11683389c23))) (q (q (w 0xc0c39e4e238552 0x3744124e2785fa 0x109c655844f074a 0x32ae06e8818874b) (w 0x158c714ce2b0d9d 0x233c6638a829c5b 0x173c2fd857a998f 0x1c2c2aa8c249c5f)) (q (w 0xc541ba8373058e 0x1bc4340885f034a 0x3764213895f096e 0x3446eb83a512be) (w 0x113422780d50052 0x29a40e44555884e 0xb5438583210e62 0xb1c1478cf505a6)))) (q (q (q (w 0x21dc07e81a5062a 0xa406a85550d02 0x33dc227844d01a2 0xeac1d28065084e) (w 0x15561ba847e8757 0x1cc60bf817b0589 0x25c46eb86f11955 0xe9421383ab089e)) (q (w 0x1a3c19686e8874b 0x155608085548757 0x36c08a85e316c1 0x135425780fd0dd3) (w 0xe9428284d30a6a 0x1dd469849719a72 0xe9426c84af084e 0x309637a88688eeb))) (q (q (w 0x1dd64b886ef0eea 0x15724b8c2ff0675 0x34c22aec685034a 0xe9425784d509b2) (w 0x34e267aca1507da 0x12bc29a84d30dd2 0x1ba650a83ed01fa 0x45269cc0930151)) (q (w 0xa1c114406380c6 0x47c1144dd78502 0x4fc09c80831bb3 0x1c840cc4e318622) (w 0x38d61e584509c67 0x224c1d286e91b95 0xe96683877519ea 0x17e0e5809900bd))))) (q (q (q (q (w 0x35e219ecb4b0679 0x37c422646e98606 0x2d2e00a8e1e8eeb 0x2b0c67ac2530391) (w 0xd541cf4d799a6a 0x108c1f383ac9b97 0x36c29f8ac91aaa 0x1d9270fc5070212)) (q (w 0xbec49f4bc39786 0x38de2688924927f 0x2efe0e48733177d 0xb5c2c682570096) (w 0x1434213847f1a9a 0x38e603283a50646 0x13726c0c3551b01 0x95c5df4e3b878e))) (q (q (w 0x1b9449e83ef0b1a 0x11ec02480650646 0xe961d288a3084e 0x2efe06a80db0e19) (w 0x8cc71ec22d0681 0x39061e584dc9c7f 0x185a71cc0fd1c71 0x38e41d24e4384b6)) (q (w 0x31762138c5c874b 0xce271cc2350551 0xce2722c6e11afe 0x295c3724e479602) (w 0x392e11981989c93 0xe92726c3c70735 0x15744374e4f9baa 0x176c693887906a6)))) (q (q (q (w 0x1941d288090bba 0x1a146354e518696 0x3442258baf10de 0x31ac728845098d7) (w 0x176436686cb05f6 0xa3c0328809103e 0x177421385df0ca6 0xe947278b79074a)) (q (w 0x177c2138c7080cb 0x19603283a50bba 0x11ea1d2c7cd0b49 0x1f3621388a31c3e) (w 0x2de61a483470ce5 0x4d22cdc5510b35 0xa046b84c6b810e 0x6845054d718ba6))) (q (q (w 0x387e0b081149417 0x20aa727c61f0b41 0x25dc5554e5189c6 0x30d42a04aab8452) (w 0x30d607e816512be 0x20aa729c16713a5 0x1be4447451d8a3a 0x395e37788909cab)) (q (w 0x2b8a72cc32314f9 0x173c2bc4ae380f2 0x9840ad4e5b8bf6 0x2c1626a8b0484c3) (w 0xeb272ecd0f0af1 0xc8c54c4e5f977e 0x32ce3458cb29533 0x343a530c31514c1)))))) (q (q (q (q (q (w 0xe62be85790072 0x343e3308665058a 0x8a2730c6fb0949 0xb0c15f829b033a) (w 0x2b8a732c9e91cc7 0x1bcc4494ae3850a 0x138c27880189ccf 0x39ae37d88229cd3)) (q (w 0x2244736c6f510cd 0x39c60b088bc9cdf 0x1baa739c24b1ab1 0x1be4412462d8c5a) (w 0x39de37a88269ceb 0x24ea73cc1a706cd 0x13c4728493b880e 0x39ee2ab8e5a9ca3))) (q (q (w 0x1eca73ec0750f6d 0x1547274e7f8aae 0xa446564e818452 0x3a162868bf69d07) (w 0x44a723c3251c8d 0x18342d14e8780ce 0x1954330857c9d13 0x3a36379886a9d17)) (q (w 0xb52454c31d1151 0x13444734e8f8372 0x174452e4e9189b2 0x15862b0845094bb) (w 0x2692258c4b10be9 0x3f474149a58656 0x3a5609081369d27 0x81274bc72f1af9)))) (q (q (q (w 0x359a74cc17b02fa 0x356a1bcc37b06f2 0xdb47444e9b838e 0x3a7637c88669d13) (w 0x1f1a74fc6671415 0x9fc1144ea19266 0x39042274ea3850a 0xc846ad4e4188a2)) (q (w 0x22dc2d44ea5863a 0x383e18e8e0e9d4f 0x22ea754c4110741 0x231e68388c70a6a) (w 0x167a2c0c1890b01 0x165c6074e179c2e 0x329e0b18ca68b2f 0xe7a755c18b1395))) (q (q (w 0x2641144ead86da 0x3ac6080847c9d5f 0x19f42bb8e030af9 0x3ace02c85a49c07) (w 0x21da4fcc67d13f1 0x18a42d04d2f9a5e 0x206c2dd87fa8c53 0x1a140d28e7a9d6b)) (q (w 0x3ade33e88729cf7 0x3ae64e58e4b1159 0x1a3c11480550c51 0x3aee2dc80648c53) (w 0x3af630d861d15c1 0x1322525c2831495 0x16c45a84ebf824a 0xa5614a82ac96a3))))) (q (q (q (q (w 0x3b0635a84e90db1 0x3882744c1b91d11 0x1bec40c4e218656 0x30ee2e08c3a9d87) (w 0x3b160398161022d 0x239a763c70b1c4d 0x5945114ec98496 0x3b360c282a89d97)) (q (w 0x110606684c50881 0x3a9a034c06903c9 0x131604e809904da 0x1ac23f6c49d0fd9) (w 0x16c44a846b18d8e 0x1de60b587788b63 0x2b9a4a8c67d1cb5 0x16d46cf4ae78462))) (q (q (w 0x32fe24f8cbe9b3f 0x30a703c6c11c0d 0x27a455540c38532 0x1cc63988e649557) (w 0x23a272dcab91cc5 0x195468748e98cca 0x131613384c49a1f 0x35e2691c1c51a45)) (q (w 0x2da44884d79800a 0x2bcc0048b8c9223 0x1b64338846f0aea 0x1a0427c82c30cd6) (w 0x2bce18a80ed057e 0x30a694c5af1a51 0x5a457140c3885e 0x23a60bf88e895c7)))) (q (q (q (w 0x792731c40d1619 0xfcc2cf4e6584f6 0x3b3e68088069d4f 0x28464138a1110d5) (w 0x1472768c16118f1 0x199c36c451d8a2e 0xd2c6fd86d89da7 0x33ec74e4dfb8996)) (q (w 0x1bbc37b889101fa 0x3b566c0845099f7 0x27fa156c1890559 0x1cc70f4ed78442) (w 0x9dc6f5830a80e7 0x5942a5833b04e6 0x14b4196862c9bd7 0x98613089528c5b))) (q (q (w 0x109c47e8dfb089d 0x254e67d80650b56 0x1f362838b690f99 0x37ee2df85b91009) (w 0x1b924e8c33313a1 0x141c490893d1d12 0x1942df88109c3f 0x19f467e4ed999f6)) (q (w 0xf441b34cfd8bf6 0x387e1918e1e9db7 0x200a76cc6ef1db1 0x16ac70f4edd8b7e) (w 0x3b742138cfb00ca 0x2dfc76c8cfb00ca 0x33f276cccfb00ca 0x3b6267ec34b062a))))))) (q (q (q (q (q (q (w 0x1bbc5084ed98df2 0x3b7641c80649423 0x1be45084edf99f6 0x21dc2d688809423) (w 0x3b8e2d9886c9dc3 0x217a772ce1f1031 0x16ac2138ebb1c3e 0x284667d8a1100ca)) (q (w 0x284270fcebb19f5 0x3b8c0324a118df2 0x284667d8a111c3e 0x17ec2bb834b18b9) (w 0x1942d585570cfa 0x3b944134c5d99f6 0x284421386ef18ba 0x1be467d80650b56))) (q (q (w 0xabc0c18e2e98bb 0x254c22882fb0696 0x17ec33e8ed9084e 0x20724a9ca1101ba) (w 0x31744a98a118b66 0x3b7a4a9ccfb00ca 0x109c61a4c5d8dde 0x387e2dc885e986b)) (q (w 0x31740328b310f9a 0x199c67e47cd99f6 0x1f340d289511c5e 0x1f364a98ed9084e) (w 0x254e3f285ad0fd1 0x29c262ec5b91dc5 0x5f40c087f90c36 0x316c6c88d7294e3)))) (q (q (q (w 0x1f3267dc2210c3e 0xbf46b147cd8df2 0x6540b84cfd8422 0x11a20b8cba5055e) (w 0x13e43c94ba5806e 0x358e00b800d0026 0x2f226b9c2fd16f9 0x3ac09f4d9184e6)) (q (w 0x69c5124e2f80fe 0xf441b44ebb8aae 0x3b7e01185689db3 0x46a771c2750a95) (w 0x37a208dc4b90e3a 0x36a40f744b980f2 0x211c07e8d4d0c1a 0xc8c2e4871d81fa))) (q (q (w 0x444199890c9b53 0x3b9607e829105a6 0x3f463486f11031 0x1bc66d48ee5104e) (w 0x30c396811b08f9 0xb8c6ac81c9085e 0x2434129806700de 0xa446c482d51a56)) (q (w 0x3a2446c40c381fa 0xb8e4be8cd70237 0x30a772c0e50f5d 0x3f414882591712) (w 0x2e2468687fa9713 0x1bc62c186f11a56 0xaba477c0e511dd 0xb8a5c4c3031c7a))))) (q (q (q (q (w 0x562171c50701fa 0x641a14e3d9bb2 0xd941af83c1002a 0x641a3846e9dcf) (w 0xf0400a800f17fe 0x3ba60b2833a97ff 0xe8c1d0834f1785 0x20c41f78ba69787)) (q (w 0x23da418c48111b2 0xf141cf4ba78952 0x11f412d88a69dd7 0x27ca418c83111b2) (w 0x229e27c86b5086e 0x1dc3cf81870e69 0xa5c0dd881b0c2e 0x353428685ab0b82))) (q (q (w 0x24b438e82d305ae 0x207c1918da90ff6 0x24b607e85831d26 0x2df26abcd5703cd) (w 0x3bb61a0833b063e 0x37e2777ce271ad1 0x178c6ac4ef1925a 0x3bd61f38b609de7)) (q (w 0x11cc70c8425174d 0x5947774ba78a62 0x94c5d3870b1ab2 0x3f41488d8905aa) (w 0x24b406885831116 0x3bc437880d301b2 0x1bbc42646f18dde 0x1bdc49687cd0de2)))) (q (q (q (w 0x2e9e27a8e0c8de3 0x24b470cc6ef104d 0x13945d346f18de2 0xd401880aa89cb) (w 0x10b423e492d86d2 0x34b2777c50b174f 0x5a47184d2d885e 0xca40dd894e9c63)) (q (w 0x3bde04880aa9de3 0x3be61e883f70029 0x30ea080c10115bd 0xa445094adf8cfa) (w 0x234604988d09df7 0x236a632c29118c9 0x79a46dc4250c9a 0x1f1a77ec18b0b7a))) (q (q (w 0x3a3c2d24eff80ea 0xdb404e84049e03 0x26f62de89bc9e07 0x34c06c85e30e15) (w 0x454190831d0e7a 0x3f46c486e90222 0xdcc4f64f058522 0xe0c2d44f078382)) (q (w 0xd1a0e8c62b03a2 0x95c473462b8782 0x225644a89109e13 0x1862785c42d0d5a) (w 0x4663cf811917d2 0x2e72786c553166d 0x279a5a8cb5103ae 0xa0c11449e786e6)))))) (q (q (q (q (q (w 0x2ae655c87d29e1f 0x202c3f18f0b0ec5 0x9dc19d853f1aaa 0x28b2785c5070682) (w 0xc0c44a4f118dde 0x15b244ac42d0d5a 0x8cc11b8f138716 0x2dcc40488950616)) (q (w 0xc940b2853f0fc6 0x2014216892111fe 0x5c406c8d5c9e2b 0x3c4a6aec0f71012) (w 0xc540768b070306 0xd045738d5d0ff6 0x352c5b986951e2a 0x248402488ff064a))) (q (q (w 0x1f8c26f842d08fa 0x20240b28d550a7e 0x1b043e688110fbe 0x201423986ef145a) (w 0x2f8226fc8050b72 0x3f423e47df96be 0x1b41584921885a 0x2d5c58b856c95cf)) (q (w 0x31366268357031a 0x222a3f1c7e30a7d 0x108c1c34d5d96d2 0xa0c6434f13875a) (w 0x16ec3608c4c990f 0x31363778d5d09be 0x313213dc27b1b2d 0x2a72626cb951242)))) (q (q (q (w 0x2a7627c80ed062a 0x3552626c1651899 0x31366268d9782ca 0x2d5c08b8b171631) (w 0x2c5e2dd8f1300da 0x60c0c58b63104d 0xf241e2856c9633 0x2c5c58c87df0a82)) (q (w 0x1414280888b02ca 0x1b043778c4d0a0e 0x137c2dd86950f9a 0x1f8e28387e28fbf) (w 0x5943f188951e15 0x9ec3e048958a0e 0x2a7458381690306 0x225440d80ed062a))) (q (q (w 0x1f34360853d17c2 0x5943f185070d2a 0x137c43786ef10ee 0x141c6cb8dfb0fbe) (w 0x137e3ef86ef10ee 0x2f823efce430dbd 0x14fc3e686c10812 0x22623f1cd5d1aaa)) (q (w 0x225618a8ad30cd2 0x1bbc29e89210fc5 0x1f8c2398f108fc7 0x11e45fd846895a7) (w 0x1dc511811501a2 0x14c434a84730952 0x5943f18ad309f2 0x12a444a86f08fc7))))) (q (q (q (q (w 0x17ec34a847316fe 0x137e3f184df0a62 0x1f8e13e829110ad 0xcea07fc0ff10f5) (w 0x21e243dc7631c1e 0x30ca44ac5db1a52 0x34a4542873b04ae 0x8c1ae4895912a)) (q (w 0x3c02569c3a10736 0x16a223cc36d08f2 0x34c3864b178cce 0x2941a04b1981b2) (w 0x31366968b209867 0x14f46aa842d1de9 0x3574240847d0a7e 0x389c42b83409a53))) (q (q (w 0xc843858d59184e 0x362406982d519fa 0x3f40b282911e0a 0x1cec1e18ebc90af) (w 0x35e42e4872d0b46 0x6e41b68d1d1102 0x2c842178d3512be 0x141428088a710ae)) (q (w 0x178c00f8d2909fe 0x31a414681151116 0x1b04377816501fa 0x137e26f81d50f9a) (w 0x11d632684750b1d 0x215e15881951dbd 0xf561ea83d10aed 0xc8416a8ef30229)))) (q (q (q (w 0x30c46280d901a6 0x1202453c0fd0522 0x22022c3ccd70b0e 0x10dc4fa4d298b66) (w 0x2b3e5678a6893eb 0x7ba6cbc4df1bf1 0x365c07e83231bba 0x37e60378a9a9bbb)) (q (w 0x1202721c029073d 0x16521bdc0fb06f6 0x120276fca49059e 0x3f40f78a490dba) (w 0x33f61498cfc9de7 0x1c0c1a8806f073d 0xfc42888d310f0a 0x2924240842d0bb6))) (q (q (w 0xdcc07e80c712be 0x1be443043519a3a 0x1682288c4df1bba 0x14423c2c59f121e) (w 0x9ec3df490f8de2 0x2a745b181690306 0x144434a88030de2 0x36a46cb427b89be)) (q (w 0x1c7213dc27b0a22 0x16e413d4a9d8646 0x9ee37c84df10be 0x1f921ecc3d90db1) (w 0xb7c57944df8b72 0x2d8e48786950fcb 0x9ec5b18e7b121d 0x326c72b427b8a22))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc433880d10fa 0x1c243a0451184f6 0x14425b1c27d121f 0xa8c37845118df2) (w 0x3a82288c5111937 0x3b418a892702d2 0x141c13d867f09f2 0x1444411827b1122)) (q (w 0x144613d88670dde 0x249e03b81651939 0x79a288c6f70a21 0xc8c40845638ac6) (w 0x144637c85109a63 0x2112260c4c109f9 0x2ebc1a5835316e2 0x21bc0c58b289b2f))) (q (q (w 0x377606e8eca9653 0x164273dc16705ed 0x3a862ee85db0b6a 0x2a4277ac353175d) (w 0x196c2484a918c3a 0x17742ed8cce9e03 0x333e06c89948bbb 0x21a21ddc1bb0775)) (q (w 0xa241144f058df6 0xeec55282d49e17 0x3c4614880d301b2 0x167a789c1c514f1) (w 0x2d724a0c5a11282 0x125278ac3530b5e 0x2c0c1d04f178caa 0x256c40d4f19822a)))) (q (q (q (w 0x9ac197495b9362 0x5fc0c0867284d7 0x20543e68816865f 0x3c7603a87ba9e37) (w 0x1f7413d87cd0f25 0x3c7e00b800d0026 0x1dc4c3824d03cd 0xfec13741e78316)) (q (w 0x3c8e1a98b5c9e43 0x3c9638287cd19b1 0xe22793c66d0921 0x3832794c3f3002a) (w 0x19547804f2b8836 0x27d627389f49e03 0x338e313837f19c5 0x3cb608a801f0221))) (q (q (w 0x30aa0c9c1930acd 0xbfc6a74c2b84ee 0x2cfc4ee4f2f860e 0x1045a94f3198ae) (w 0x2d4e10d8111022e 0x69c2be8031040d 0x155c2e1859e9e67 0x1746c94f358d16)) (q (w 0xc247664f379bda 0x6b45378a249d9b 0x3cee11981e09e73 0x24d279ec4cf0759) (w 0x114c22780410046 0x164a79fc111022e 0x2fe408a8043008a 0x27c459f8b989e83))))) (q (q (q (q (w 0x1a1c07688f09733 0x3d0e58e833e91e3 0x45414b80431ab5 0x3d0c16982d71e5a) (w 0x19c42484f45958a 0xd1c2484f478cca 0x2dc43c94f49868a 0x45a7a5c4cb09aa)) (q (w 0xd5c1cb811516de 0x16e42a98f410ad2 0x28c651886fc9e9b 0x284a7a7c5c30af9) (w 0x58417b4a13860a 0x192c380857a85ef 0xc1415782ab0306 0x1f3413d883e8e03))) (q (q (w 0x3d4e30586449ea3 0x38327aac0071001 0x3c6a7abc5270a42 0x284a78dc81704f6) (w 0x138c1e04a138522 0x2b7e2fd8ade9eb3 0x3d6e21a867f065d 0xe927acc4f11eb1)) (q (w 0xe960c0817d0026 0x1df2726c3cb1c99 0x1acc7ad4f5d879e 0x3d7e1178be28d67) (w 0x3532469c8d30a1d 0x5ec4c54f618646 0xb3c458498b8302 0x271e61789c69ec7)))) (q (q (q (w 0x25aa359c6910d65 0x2e7c49e4c2f8b6a 0x2e7e0e08323185e 0x29ea302c6050afd) (w 0x344253dc18102f6 0x56c34883fd0806 0x35e06b8b1a8807 0x2a2258dc3530f21)) (q (w 0x13fc6204a898696 0x31061f98388985f 0x3d960c0817b1475 0x33b60bd817f19d9) (w 0x1f4a7b3c36f0901 0x1c5c3e94c319862 0x5ec0bf80d101ba 0x1c5c34087d28e2f))) (q (q (w 0x133c5a2471781ba 0x3640698d5a968b 0x35b476681bf0602 0x1fac0f389871286) (w 0x1fae14880770316 0x1f4a4c3c4ef08d1 0xc146184d6d99da 0x30c60bd817f05f6)) (q (w 0x23c27b4c78f0a1d 0x142c75848f189de 0x34c26d870b085a 0x1dee3bd80d901ba) (w 0x1c2a3f3c4ff0fcd 0x11b2758c0d501b6 0x25527b5c49d0d06 0x1a1c2334f6d893e)))))) (q (q (q (q (q (w 0x3dc604181349edf 0x2e6e34384cb1735 0x14fa11ec2390479 0x1454645447788ee) (w 0x3dd6324847e9ee7 0x3dde08a8777022d 0xcfa5dac6871769 0x19b46034f799c1e)) (q (w 0x199c1eb83d89ef7 0x34c38143d98cb2 0x154c444833c9efb 0x77c11681f8867b) (w 0xd0419d82e9105a 0x7e62a98003067a 0x1c840cb81d91621 0x1cfc38486a70f4e))) (q (q (w 0xe17380030616 0xc2c00186c50acd 0x7e4173851f186e 0x2e43298de3096e) (w 0x154c08a811101a6 0x238c78386888007 0x320c692895483b3 0x34b20fcc67b057e)) (q (w 0x224a174cd791d2e 0x1a04530433d89aa 0x19c40fc86a28d8b 0x161c282887a83f3) (w 0x17b42f5816501fa 0x21ac0b28c550ad6 0xd2c4498b250df6 0x11ac23682fb0dae)))) (q (q (q (w 0x1a8c33188e311c2 0x22042a9888b0ba6 0x21dc33c82d91966 0x15ae0d2818301da) (w 0x1f2c36bc5d31909 0x6e408a806100ea 0xb6407e816513da 0xdcc251886b104e)) (q (w 0x20b6426849f10ba 0x217236bc2d90dad 0x1e44814a61993a 0x18462d89b69207) (w 0x224416c87f914c2 0x22442b5849f056e 0x1e40e786d694c3 0x1f2c53088ed0f46))) (q (q (w 0x224433c82d90346 0x220407e8165117a 0x127c435885d105a 0x209c426856b0946) (w 0x1dc64e456b9122 0x20b624f885d0daf 0x1a530c89114be 0x2984588c077193a)) (q (w 0x224451e88110572 0x1a8c5c1898694c3 0x59443586790946 0x8fc448868b14c2) (w 0x21724c3c2bd0572 0x11b421a8a619e0e 0x7643514c858cf2 0x204433c8c851706))))) (q (q (q (q (w 0xae611f82b9057a 0x204415c849f14c1 0xae644889871102 0x220215ec0f3070d) (w 0x20b440849879e0e 0x103426b8540905b 0x21ac0b2882c94c3 0xdfc548482d8946)) (q (w 0x14a464887a29707 0x19cc25f8ee71566 0x10d40d6846d0ade 0x217447180070fe6) (w 0x2042471c8110cf2 0x2202642c0fd070e 0x32144714d2598ce 0x209c41682b30576))) (q (q (w 0x7e416148e3909a 0x3f4383867911c2 0x7e64138891109a 0x217400385cd1485) (w 0x238c416881103f2 0x2244413856b0572 0x224451e8165109a 0x224c1828e2883f3)) (q (w 0x2e9215cc4cb09f2 0x16dc4f3456b8076 0x20b62e6896e8e0f 0x1202471c4e715c1) (w 0x10d47b6496f8a0a 0x40c08287a293cf 0x250c18289cc974b 0x7e644881f90306)))) (q (q (q (w 0x16fc2ab8d7b1021 0x1e8a642c5ab1a52 0x16fc6428811034e 0x3a5e07287a2990b) (w 0x209a7b6c0ed1099 0x3db40c180d104b2 0x12ec1fc8ee69eff 0x1a4c21a8c19092e)) (q (w 0x167c1ff84909f03 0xffc2494f838d26 0x13e437e4f8587f6 0x11ac0fc86950a62) (w 0x21343418f7f086a 0x3e1c277886a9f0f 0x2134341843508d6 0x1dc4a24f879efe))) (q (q (w 0x12b405a8d669f13 0x19c0378409081a 0xe7c1cd8bfd0f46 0x126c1b6837f070a) (w 0xec1a5888b0d26 0x250c0858d1e9f17 0x694413829104b2 0x222c03b806f1022)) (q (w 0x2d1268fc8810306 0x26543cb87650bea 0x250c06980d90612 0x25144084b4584b2) (w 0xddc5a28827034a 0xe8c1cf8409081a 0x60c44588931a3e 0x3e2c440834b0ab6))))))) (q (q (q (q (q (q (w 0x3e1c24e886b06be 0x209a4a2c84d086a 0x78c40881a51286 0x5947748115059e) (w 0x126c32f86d905f6 0x1a0c0c1839f06da 0x21ac22b85750696 0x213421a8f87093a)) (q (w 0x3c8424d4b45928a 0x197c773809704fe 0xc6c0dc8ec113fe 0xbec46282d51132) (w 0xa4412c89430216 0x209c34184350ff2 0x1dc40881a50342 0x15d40c18945168a))) (q (q (w 0xd2c38987cb08ae 0x21347c3849d10d6 0xadc1548826812f 0xbec36a8673051e) (w 0x358478742b78306 0x3b9c1ff83f50c8a 0xadc36c86b70d6a 0x15bc34184350ff2)) (q (w 0x121c42684570aea 0x2c4c40842b79f0e 0x1bf21ffc2710516 0x1f2c04b82b70d2a) (w 0x127443581f90e26 0x25e7c3884d0696 0x15475e829f135d 0xade3498a730b3e)))) (q (q (q (w 0x2414091866b019d 0x12141bf8bfd019f 0x16fc40881a1056e 0x115c04b8d29190a) (w 0x1a0c21a856f06be 0x21347c381f91efe 0xadc1bf88e2812f 0x37f440882430bfa)) (q (w 0x34a464285bf0aae 0x144c29d41238d06 0x1cfc473878f081a 0x78c589824d045e) (w 0x389441342b780ee 0xf9415b8811034a 0x1aa435584e715c2 0x17ec44986cb0da6))) (q (q (w 0x11cc0c1888b0bd2 0x1a0c5b681230996 0x127443580971efe 0xade42681f91f0e) (w 0x121e03380470229 0x121c12c80d3199d 0x163c12b86190f42 0x2d5424d836d0b26)) (q (w 0x209c0b2853d09fe 0x132c21a8183034a 0x121c7c48810890f 0x37f433085511102) (w 0x48c0c182b70aee 0x25c7bf868316da 0x7e47c3849d10d6 0x1a0c5b684f7109a))))) (q (q (q (q (w 0x25e42680971efe 0x3e1c24e816510d5 0x173c4084123909a 0x1a4c44085ab1f12) (w 0x372215bc0970306 0xe7c08a8029016e 0xdb403b8a230386 0x13fc2e7849b1022)) (q (w 0x60c2a0853d081a 0x1274435855b086a 0x2db426585ab1f0e 0x213434180970ae6) (w 0x48e15b81231efe 0x220215bc0771e31 0x25e04b85c10246 0x69c4138c651021))) (q (q (w 0x25c0798ba5035a 0x121e1488e8e8247 0x6942e288270b4a 0x25c246848f01e6) (w 0x48c44085571f0e 0x15be7598c0e8a27 0x220428985570b82 0x25c247848d0246)) (q (w 0x1b4440840979f0e 0x139c007412381e6 0x57c0a7451389ee 0x58c2088f18829f) (w 0x4522b9c077086a 0x1dc2b987cb029e 0xdfc527414f8912 0x138400744898d26)))) (q (q (q (w 0x2e942b9c56b09d6 0x48c435849d0912 0x17546b04123886a 0x3c040d883f307f6) (w 0x15cc23685190d0e 0x12745d2803b006e 0x48e09184350d2a 0x17560c182b9104d)) (q (w 0x53a355c473000d 0x8e411f856b091e 0xdc35581b10baa 0x3cc6978033005e) (w 0x53e091886b1022 0x53c2eac0070369 0x2044239812310d6 0x204423985d48247))) (q (q (w 0x13dc570414f812e 0x125c24a84bb07f2 0x10d42b5846d0caa 0x2b822eac0370076) (w 0xfd405646b598da 0x1f2c29186b50802 0x13221fac4ff1266 0x2cc1fe8ae10286)) (q (w 0x10441f187cb015a 0x126c1b68755080e 0x195432b845907ea 0xae45b643f5886a) (w 0x8e412185d507ea 0xdc35588270362 0x60c0a7802f0076 0x48c69780331022)))))) (q (q (q (q (q (w 0xbe42681f9012e 0x15cc23685191e2d 0xce24e8435006e 0x2b843d185191919) (w 0x11b427584e101ce 0xcc0da86871ede 0x3492019c49d086a 0x60c28d87f91832)) (q (w 0xd2c24e881110ee 0xbc43580330076 0x213404b81f90246 0x22047708b24805f) (w 0x6dc11f81468067 0x1a1c23183db092a 0x10d45f783690caa 0x48e01d8ba50076))) (q (q (w 0x50c105870f05b9 0x191405680b30b3a 0xe7c03085c907fe 0x50e38987cb06da) (w 0x536056814d0165 0x5340ff81ed0b49 0x1e8c0a1849b0516 0x1f2c440869311be)) (q (w 0x15a438985510aa6 0xd2c21a86950306 0xf445d2886b0076 0x20e41b48b8d07b6) (w 0xec43b8123093a 0xce01988768247 0x1a4c24b83851d2d 0xd2c21a81830066)))) (q (q (q (w 0xbc091845f0076 0x2e9442681f9012e 0x1a1c60a41238076 0x233c12b8cc88287) (w 0xdfc44085530b26 0x53e1f2888b06da 0x2b840a785291e01 0x38a418084f709ce)) (q (w 0x1a1c54f88270bda 0x3dfc234846d0996 0x48c41c84350306 0x21340fc809710ee) (w 0x19fc27c8466829f 0x10d40a788930363 0x11ba0a7c84d0246 0xc1444984f90cfe))) (q (q (w 0x96414882a901a2 0xf7451841b7904e 0x12b45dc8ae109ea 0x103451a87cb07fe) (w 0x14f420384090822 0x1a5444584cb0a82 0x7b6435816508e6 0x3b443d188df0f95)) (q (w 0x7b45b680d101ce 0x8c41a041ed8d0e 0x12cc2a04239846e 0x10c408a8653072e) (w 0x1d8c385829901ea 0x383c4b885f6847f 0x8e411f87990e7a 0x2cdc7a0834f06ae))))) (q (q (q (q (w 0xcc2a98c3719ba 0x6dc0d181ed1102 0x10d40c1888b02ca 0x21dc0a7849d10d6) (w 0x25c01781231072 0x286a017c84d03f2 0x10e40a1409780ce 0x1b3439f8c7c8247)) (q (w 0x22fc1b782970d9e 0xcd446081ef05a6 0x454139833704ee 0x222c2df80771626) (w 0x213413d88930306 0xbc42e80fd03f2 0x12bc1b78d328287 0x3b446d847d08fe))) (q (q (w 0x53e34384cb02ca 0x2c7413e831d121d 0x4541a0833b00ea 0x69443b85ed029e) (w 0xf3c3648943104e 0x9ec44981831116 0x2b920dbc81101fa 0x1b344138647034a)) (q (w 0x4520f6c1831286 0x15b423f838f029e 0x3b443b88db16be 0xc144138687034a) (w 0x60c26581b703da 0x204407e827b1126 0x21dc0d28826829f 0x6de0c18a9f1c4a)))) (q (q (q (w 0x12c1c78b211a55 0x3f40f78ac305ae 0x1cb468e8d7883db 0x383c39a80970e16) (w 0xd5c0f683210666 0xc843ae8cf483db 0x193416982d50aaa 0xcc2b485830c9e)) (q (w 0x22a2019c8771116 0x11fc35488bf06de 0xcc0f689ef0d9e 0x69443b85ed0bd6) (w 0x3f40c1888b0546 0x20440a781b7167e 0x217413d88930286 0x20e40fc884d005e))) (q (q (w 0x224c34c8827034a 0xbc42e884d04f6 0x50c408818303f2 0x34ac6bc80e0805f) (w 0x1cb467a80010bc6 0xb5470787350e32 0x3f41698321063a 0x3ec031827c8067)) (q (w 0x1cf439a870b0e86 0x18e1a0833b049e 0x4fa0a1c5bf1625 0xd720a7c13705de) (w 0x39e46fe41b7878a 0x330a0f6c67d15be 0x155c7a741f98a2a 0x148c773423f8cee)))))))) (q (q (q (q (q (q (q (w 0xbbe273846a8573 0x1a1c21c80e708d5 0xfd633a8eb6871f 0x155c34486431e69) (w 0x13545dd854087ff 0x3644601873c8803 0x107420b8e0c8863 0x116637b8824882f)) (q (w 0x3d22231cbbf1da1 0x12ce60c81050206 0xcea27ac4151e55 0xddc1cf4573845e) (w 0x110622082f48bab 0x26b2321c2970775 0x141c523467586da 0x484706468989fe))) (q (q (w 0x1ad620f8e0c8d57 0x19235fc2f50d7d 0x5e416b46d18b7e 0x1b56295882682f3) (w 0x19ca387c11f0269 0x31406484950986 0x3e0406586728193 0x324235846d097e)) (q (w 0x155c3498683086a 0x32e3498b828193 0x3b9c25fc5fd1bf9 0x3240658e0d0987) (w 0x1fec6bd8ebb0f5e 0x1f4c50885bf0aae 0x383238cc6830b56 0x1c6447a472d89ce)))) (q (q (q (w 0x3b9c29180ce8e33 0x33e21a845f08ae 0x1b2c26580e508dd 0x15dc41285e90d4e) (w 0x33c3aec6831c0e 0x32c2d985b9086a 0x35ec75d87af0206 0x155c2df87fb0b56)) (q (w 0x1c6638c88f51422 0x209a314c9d70c51 0x1ebc66886290e32 0x1a0c3fd8d7b1d76) (w 0x23d42df86930aae 0x16ac21a87d31422 0x22a600580c88e33 0x1d74067c103019d))) (q (q (w 0x209c06585830ab6 0x1ebc21a86930c52 0x17046688d7b1d76 0x22fe3e985570d06) (w 0x22fc0648ee70eb9 0x209c06585830ab6 0x1ebc21a86930c52 0x17046688d7b1d76)) (q (w 0x18a63e985570d06 0x3834067c0cf1151 0x33ac0d785fd0afa 0x32c2ab86830fa6) (w 0x1d7600586290b82 0x17fc2bb80cf1dcd 0x155c34187d30eba 0xe7a067c5c10196))))) (q (q (q (q (w 0xdb403b81e3139e 0x209c6ff8ded0372 0x17042ab85830ab6 0x132c01b846e8ebb) (w 0x17a42ff898f035e 0x381c6fe857d104a 0x155c2c186830ab6 0x259c4ee40378b82)) (q (w 0x78c04f8759045a 0x6e4306837d03ca 0x2f4c539859f07ce 0xfc1c28077073e) (w 0xdc1a583650f5e 0x160c21a8473103e 0x33c2e085570d26 0x1a0c31487fb0eba))) (q (q (w 0x32bc1c440378e32 0x40c3d740cf84f2 0x2e2c14c8b2084f3 0x3cc08981c105aa) (w 0xe7c1b683770926 0x1dc1a587190886 0x1d760e089088c53 0x1a947c284570db1)) (q (w 0x3ba437080f305f6 0x191430683231a9a 0x1c4c3db828b0832 0x1be440c86ef104e) (w 0x1c642e7834b0d06 0x1bc03389949153 0x17ec0f687fa917f 0x7b650888f50b7e)))) (q (q (q (w 0x236e40c84cb1319 0x236a471c6511d1d 0x22da46dc81902ca 0x13d2482cded1e6e) (w 0x55227ac8db09c6 0x59457448db8122 0x29c01281169213 0x10d4248402580d6)) (q (w 0x24f2053c68d093e 0x2cec5fa490f8382 0x148c2948e0c928b 0x26b669f8450931b) (w 0x66c1aa802708a1 0x273e5b98e488337 0x32a4ebc34d141d 0xc9439f40cb8b82))) (q (q (w 0xfbc37286df0d5e 0x1424204879b0736 0x1b0440f8b0d0bee 0x1f7e3ef86e2941f) (w 0x102436f83ef0735 0x14e408a4a1b8a12 0x19c1cf83a30092 0x36c3238a1b16c2)) (q (w 0x207c507895b0aca 0x208c40d85b9158e 0x134c4d886c108b2 0xe8c29986de948f) (w 0x2d843cf80670c2e 0x36c3238a1b0e76 0x207c4ad8f230aca 0x208c40d85b9158e)))))) (q (q (q (q (q (w 0x134c4d886c108b2 0x293e204853a92b7 0x38fc2b64a9f8a12 0x2b62561c1650472) (w 0x24d42264ad980f6 0x2ec6854ae581b6 0x3ddc3894b13896a 0x126a58ec075007e)) (q (w 0x2a92029c05700a6 0x173c5ac881b1bf2 0x8bc10589cf1e8a 0x152c19d87fb04e2) (w 0x393416e8165173e 0xdb41c08cff00a2 0x273e40e8695103e 0x1edc0dc84b90ff5))) (q (q (w 0x13fc499893d121e 0x12e640e89cf0926 0x1fea487c38518e9 0x18403c82711b3e) (w 0x2440b48ef7015e 0x119c3db83db07a2 0x13fc4c686551266 0x10d40828493092e)) (q (w 0x2d160b28c80939f 0x12644544b8385f6 0xd2c75684969153 0x10d423584690caa) (w 0x274e4e987b6971b 0x4140b48c931ded 0x3941b487af07b6 0x132c63187f308ce)))) (q (q (q (w 0x14fc29e87b7080e 0x1a3433c84351266 0x1bec40c84ff02ca 0x2fd60758ee4973f) (w 0xc401a8bf313a5 0x20640b28e0d17de 0x132c2368c830df6 0x274e21a867908d6)) (q (w 0x2e7c4e983b9197d 0x274e5cf8c9117ea 0x32443fb80c50689 0x32445fa4b9f814e) (w 0x1bec40c896d09fe 0x2ecc3fb4bfd8996 0x26343e980a71922 0x2ff4641846d06ca))) (q (q (w 0x2ece4e98679086a 0x119c5cf835f1319 0x274c5d98c630fe6 0x274e33c84350fa6) (w 0x10d45d9c105121d 0x30564e98bf517fb 0x2634053837f0e59 0x274c60a8c8308d6)) (q (w 0x2632396c4350cf2 0x41413c49d389ee 0x49e0938ab084f3 0x534558c28b0ff5) (w 0x9e45c6806100ee 0xf6c1b087130f6e 0x2064234834b07a2 0x8cc2b64b8d8e32))))) (q (q (q (q (w 0x146c5c6898c982b 0x274e396882313a6 0x156c41288a909c9 0x207431487fb165a) (w 0x13963968823006e 0xb840b284310a79 0xa2414582290ff6 0x5a449680b304c6)) (q (w 0xda43db8031006a 0xd2c3e9881f0e26 0x244c4c782370bd6 0x13e441242639036) (w 0x132c27a84e504c6 0x208c4e988190e32 0x14cc5fb44318e5a 0xdb41cd840704c6))) (q (q (w 0x19fc3418f01104a 0x10d41a5843108d6 0x208c4e988190e32 0xa5c78442638e5a) (w 0x2f1c54982d305ae 0x1424218cbf70a06 0x3cc11b85eb17ee 0x209440d8913131e)) (q (w 0x19fc34184cb092a 0x98c23684690caa 0x274c21a881f1032 0x153a272c4ef04c7) (w 0x101c3db816d82da 0xdb41cf839b00ea 0x11ac2348f010696 0x1c6421a826309ca)))) (q (q (q (w 0x98e4e9872d1046 0x1254234836104f1 0x98c64189d30caa 0x98e13184f7086a) (w 0x295c2fa855315e9 0x1a4c5498769103a 0x1d845e3879901ea 0x140c6018431092a)) (q (w 0x263c5fb823709fe 0x10d42218473103e 0x243c19184b889cb 0x98c21a84cf17ea) (w 0x12e639688230e32 0xf0c25c84e51225 0x243c5fa44b99032 0x1a9c25c8dc7103a))) (q (q (w 0x12e640c8263086a 0x273c0b480511ded 0x10d45fa890f103a 0x1edc131872d1046) (w 0xd2c1e883db0e26 0x12e4412867f08ce 0x208c38c84351032 0x1de225cc4f70e5a)) (q (w 0x34476887b7082e 0xece13183b30972 0x98c1d9810517e9 0x105e27389f28767) (w 0x328c1c084b99c1a 0x2fd44c681050926 0x98e1d98263086a 0x2b8c02f8dd902a9))))))) (q (q (q (q (w 0x17e0b481050122 0x19545b68b830f71 0x127440c87d30936 0xece5fa843504c6) (w 0xece1d980f318d1 0x17c131849d1032 0x132c6dc405f8fa6 0x18438987b700be)) (q (w 0x1fec1cd836d0746 0x1c6424e881917a6 0x1396131849f1046 0x3a52314c19f0079) (w 0xfcc02f472d89ce 0x383404a80ab09ea 0x1edc0b480610e5a 0xe0402f44f580ea))) (q (q (w 0x55408e81310f5e 0x9e40b48061012a 0x4c603a87b700fe 0x4845b686570991) (w 0x13d40988e0d09ce 0x4c6272834b086a 0x2441c086ab02a9 0x116c5fa805f020a)) (q (w 0x1d43db81690262 0x20644cf826300c2 0x277202fc263093a 0x56c552831b1826) (w 0x254015822d1a46 0x38340e08f891b3e 0x197c3498417103a 0x1edc0af80f30936)))) (q (w 0x329c511811306da 0x17c3fd80770eaa 0x206421a881f09ca 0x127c4118719093a) (w 0x5f84c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2109625644956748708408587375001619),(3,1026920227353051177),(7,119860593524869),(8,9187514495383337353363),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,360305563516649477),(23,139649050722388),(25,262474119147012591107388571688),(27,69823915659921623767523380),(28,73753035317191154599231637),(41,9076798001593969664135),(42,1040433780048076967),(47,4503227310610390524413330743263252),(49,2150150837689940035818604997001220),(50,66527433515093),(52,468400752277372935),(57,2751643665),(75,262151),(77,8191286718314249896071),(79,8523726907),(83,1121518367436087494),(94,155037179535383),(96,67128163980078898809941862308168925188),(97,459414994304696340),(99,57181517570055),(100,4685803661178187157829537433280644),(101,127008962699471),(103,631423777459952433327488295118),(107,1787975784867209222),(127,218258896773124),(128,47832111587335),(140,14462814863972964352041),(141,574473998380395573308752715798),(145,972894630655205523),(147,968376736168444051),(148,1121523314164293729),(151,46730720731144),(157,923346238124064922),(161,66523675041828),(163,1004423675800354956),(164,7674638251220450508936),(166,8228184702363708260488),(167,76170444013856571874508940),(182,8302034753247350751377),(184,32040260732335680246677510),(185,69825901371479),(186,55617265986644105547710549),(187,1108012515215138985),(188,74357129229057803178983462),(195,468429889603969032),(201,3984965149814423920645),(203,10773132750418941878276),(204,10773348923201055662084),(205,88255274563533723457126437),(215,810742502202318980),(216,1139529467276443844),(217,1026915284316102788),(218,1026919682362613892),(219,11953940565911451246596),(222,262474420308376188456381071364),(225,468430988847120391),(228,10847144907794660253702),(232,9076838540037728886919),(233,15089936610131060293671),(236,136905774579753),(238,6493974569610130817159),(243,468429890140889129),(244,47833453936662),(245,722988418740655753939327975428),(246,76472380428945836301164596),(247,5839044670),(248,55531041947701),(251,4026900497),(252,9076811514592278274198),(253,73751411787513494880026761),(254,68726255427661),(256,98531291680774055686422596),(267,1806001728584532012),(269,55531511914501),(270,3837377684775725506565),(273,8302025743299115614368),(275,495453140528382039),(276,102266259734690),(284,7315234848),(286,9003042556542897758381),(287,1121523316177797284),(298,3355828239),(300,3557064724),(304,9371945885879246176398),(305,7969961830872479948852),(309,139654017310906),(316,968372886065676340),(317,139102516093015),(326,8523620439),(330,29139474219027),(336,2576175538225075449395465706487852),(342,238718270792957957),(344,29139205685253),(346,7859069662060277170216),(347,609133602644441471966393999392),(348,8449613206687674122437),(350,10133774368),(351,846777897163456660),(356,101167217877125),(369,1044962115666583639),(372,32040297792475707589591059),(375,9002997515050207035540),(378,9076897086833086128283),(379,4026867729),(389,37480611392548597437677612),(392,139100905914530),(395,38085258972476226283339822),(396,68726725238869),(407,1126035163149123747),(414,9372080965826292457557),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,567510734566326359),(435,116561924366468),(436,125358017388676),(437,125358554259588),(444,262474421489161483201370275844),(445,56631157776391),(451,2751725590),(452,126457663250566),(455,990910679572979859),(466,1108013067185864867),(469,1148555359436914863),(470,1837526928123871308),(472,923326993851793540),(473,2475682201247112624802166957061204316999024660),(474,563017030879060045),(475,932334193106534532),(477,32038674240281149647765508),(478,986377388634980484),(479,68726725271643),(480,119860593524899),(490,9003056068993060839629),(492,1139535514053419196),(506,139104663568484),(511,75264413966151874383954022),(512,563003285440143392),(513,77077212323189069018562710),(523,1126021967331893458),(529,224855966539780),(536,314474552821496182662421118998),(537,14351972260597132320786),(544,74357940935338842264133787),(547,4501446957881608257557),(556,136901278269492),(561,224855832272902),(564,990910679573102740),(568,9261364524272049627284),(570,4058752127208572772435),(571,3579060209102335770647),(572,609136625549358371544742027314),(579,11207614486),(580,8523409190731657134287),(585,999917878962077846),(588,1067452076055625780),(600,32947139744644019507281964),(601,74357461301979627019059332),(604,619037122884937593954164441140),(607,1099005318041018564),(608,9298167940976408625307),(609,73752998423698609201070285),(610,9076838540038198648975),(622,37480611550193828399530060),(623,125355265302633),(648,1139536064345866327),(649,121510330744965),(654,1117016417612955768),(655,468429893160902701),(663,50583374045252),(673,122408203811973330150506500),(674,20771337627079353279534304513220460548),(676,68726724976693),(677,6510067760),(678,68725584339012),(682,5839142919),(684,15436906723),(686,1040457421158785193),(688,3726688205987186515988),(689,32947065962167475334619144),(693,990910679572848773),(695,74357498236005667501834391),(697,34088149164064),(701,1062977070777794724),(704,314468808652767403370537435142),(707,472934592031678486),(715,609138741206458775317888958598),(716,572010485164728352),(717,1076485112491466790),(721,1071984270166769830),(723,1026939476591943827),(728,463926291520200745),(746,468430990658830343),(747,1787940598146211846),(750,66527634972742),(752,68725986803765),(753,5838544903),(754,32040076400018327283007504),(755,14811038588914363713847305),(761,1639378441399468108),(762,1639370194458083372),(763,1639378441399271468),(764,37480722248671019093557292),(770,76473561133181838802059428),(772,73752924623204367514050724),(773,1135037413527748780),(779,1648378493358686254),(780,1648386740299874350),(788,59243748495756043347886213),(789,65894242622850078675615876),(790,1148555360443424943),(794,42374132388109497791028127430919815206),(799,468427692728123400),(801,32038415985864117714042884),(814,3837377684776531107872),(826,8191327264448818167846),(836,4990007616071193459708759317930036),(843,12684083248),(844,8389042212),(845,8523161617),(846,46733808074805),(853,927853685505220660),(856,1837537925454864445),(857,1148557007630540963),(858,8043721781721263382580),(863,628949711360505988119847649435),(866,1139548706783535252),(872,66526292647977),(874,1004420926484234292),(875,5838807072),(883,9408938487307757568178),(884,55528894382125),(888,139103724535895),(895,213856219611140),(896,8560320682276428357652),(897,216055242866692),(898,981902380337037398),(899,56630687858729),(900,1751958533056086060),(901,222652312633348),(902,224851335888900),(903,846779545021481100),(904,3350799),(905,57181114761233),(906,3252501),(907,139099160354837),(908,7933059317379904643124),(909,3186971),(910,1044962115666501694),(911,3350811),(913,3219749),(914,3252517),(916,3350821),(917,3186983),(918,986405427121127564),(919,3252519),(920,9002839869819178000532),(921,3350823),(922,1769972931565568044),(923,1751958535203831884),(924,47834460635158),(925,1769972933713313868),(926,1819512527466643500),(927,1842030525603495980),(931,3350833),(932,56631627399209),(933,1139534415213011140),(935,3252549),(936,3318085),(938,57179973926953),(940,3252551),(941,3285319),(942,69825900912662),(943,15053002578593220976646),(944,1806001730732277836),(945,1824016129241759820),(946,1783483732595425356),(947,14647120165776485146642),(949,15052948535398095282194),(952,3318097),(954,119688268305295010932834372),(955,3099363781346339233798),(956,123709488275664),(957,1002769818758124531896023425045),(958,32040076413534074370113612),(959,7748447760357436604563),(960,3318111),(962,74357719601440902302318798),(965,80273342496875),(966,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(974,1134987379439861884),(977,1143994578694602878),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,810728206269186100),(984,9187509997278986576008),(985,140204444541154),(994,262474118076930293647676858374),(998,16979255381),(1000,9999556640),(1002,3837377668281373466660),(1003,77078245480477032680317118),(1005,9261364524271848161428),(1007,13503588686185123004494),(1009,91880576138718383796715536),(1010,1139547059462250664),(1011,122609573044256),(1013,6014201575164118212649),(1014,1139534415213011077),(1015,6510051376),(1017,1121517267924459668),(1019,1121518367436087446),(1022,3837377668281373466665),(1029,1819524075560099884),(1033,563017029805056045),(1040,563017029469773901),(1044,604183654732200676539210301577),(1045,1117012568181407864),(1046,9187577552925684768964),(1047,1035926876180766772),(1048,4685932413567103057924),(1049,1144039658134085701),(1050,7859141737249454235781),(1051,1116972980930379896),(1052,1144039658134380649),(1053,1026937271394050132),(1059,11207688214),(1067,3837377684773577949189),(1074,554003234286264358),(1080,563003284902903825),(1085,32039854985043497252651040),(1090,279256165802909733),(1092,468430992672546863),(1094,34088887427113),(1098,569490503035076979502994800716),(1099,463924093772251215),(1100,1139548160517644476),(1101,1139548160517644349),(1102,46732801212438),(1103,846777897163497605),(1104,69827377741886),(1105,51682885672982),(1106,53332488609824),(1107,459414994304696352),(1109,46733271146546),(1110,5704745013),(1111,468430990793293846),(1112,56631157776406),(1113,126457663250575),(1114,923346238124015764),(1115,117661570228358),(1116,1071984270166614182),(1117,5838733332),(1118,2147663889),(1119,26642366473),(1120,51682885484566),(1121,136903425753172),(1122,4161183766),(1123,53332153114644),(1124,9408839395470833500310),(1125,1067469668241670228),(1126,75264709168100798149075113),(1127,495453140528439366),(1128,9408695258289840373905),(1129,32040076422541273759072332),(1130,468429892758446116),(1131,1139538264443338948),(1132,572017632124526614),(1133,8191075029339883053191),(1134,8523825246),(1135,1040449722765156487),(1136,1112492474403037332),(1137,11207860246),(1138,139104663568468),(1139,32039854985043497118449708),(1140,9408839381174900383916),(1141,1098981675520925843),(1142,9002970478057333629075),(1143,990909028627644563),(1144,123709488275637),(1145,6789194545577391874085),(1146,1026919679208005684),(1147,1139529467276443796),(1148,68727664902197),(1149,1135032458745421929),(1150,47834460618772),(1151,69825498669118),(1152,46733808001044),(1153,70126220762169645747806343),(1154,1148544913942167758),(1155,69825498636310),(1156,68725986992208),(1157,136903559987286),(1158,4026966036),(1160,4686022489958167199788),(1161,69827377725500),(1162,14966317178),(1163,8523218976),(1164,8523235366),(1165,69827377725493),(1166,74357940935341590908985522),(1167,563000534983155732),(1168,6308978775),(1169,1652879343401680972),(1170,33551602663466231273193518),(1171,6510272553),(1172,990912327162527892),(1173,55531042127925),(1174,68916446482411162749247630),(1175,8523595814),(1176,53330475032593),(1177,6510329873),(1178,32039670540121858879045636),(1179,477438192128532521),(1180,9002970490152766119957),(1181,114912320618564),(1182,69825297104934),(1183,130304812490874),(1184,74357719601440902301991080),(1185,4026966052),(1186,468430992672440327),(1187,55531511914578),(1188,563005485268770898),(1189,70124486732194071404748933),(1190,16980336855),(1191,4161183782),(1192,1139536614974103716),(1193,1035953269560516713),(1194,9187451443338951557268),(1195,81919790981188),(1196,130300517498972),(1197,42041460201784398583882841912754208814),(1198,3984965149814021595204),(1199,5839142982),(1200,468430990793490473),(1201,8523259942),(1202,54431530385428),(1203,8523227183),(1204,11878760480),(1205,572014334193483817),(1206,6510329948),(1207,436896997912920086),(1208,68723637968928),(1209,68725987065941),(1210,936845489248256136),(1211,1148555905367113890),(1212,68723033899040),(1213,6308945990),(1214,69825498636358),(1215,12013527078),(1216,1108005919353659542),(1217,97315168100384),(1218,10133700616),(1219,1144040757645729833),(1220,55528894308390),(1221,1062977070777933987),(1222,1004420928095289396),(1223,69827377856604),(1224,604184865318429912086009036892),(1225,8389304373),(1226,218254266122244),(1227,7674638263316085088398),(1228,9187541525778134745284),(1229,55531511914516),(1230,95668787273862),(1231,6509723656),(1232,55530035380265),(1233,604184865318429912086008791125),(1234,1148539963320828054),(1235,468429892288561160),(1236,31435797966661147397955637),(1237,119311373705301),(1238,901257829137542571259274493972),(1239,74357940935341591244529842),(1240,1026919676791791668),(1241,109408185516073),(1242,3557081110),(1243,7859141737249454276770),(1244,563017029805252677),(1245,13355376725),(1246,55531914207237),(1247,9194176534),(1248,57177826205734),(1249,55531511914549),(1250,16912310364),(1251,468430992672677956),(1252,50583239688245),(1253,5704687652),(1254,139654687867004),(1256,553977392339886100),(1258,6641584539998488272936),(1259,53332018872397),(1260,68725986992181),(1261,136901278285876),(1262,1783483730447679532),(1263,495453140528119846),(1264,68726725247027),(1265,4612172464368527114300),(1266,16711139452),(1267,1121514519011033236),(1268,103915996954786),(1269,7674624745369370738828),(1270,5839044646),(1271,68725651431484),(1272,563000536661000252),(1274,17114554581),(1275,9194176532),(1276,1139538264443338916),(1277,382843355278901268),(1278,936845489248239752),(1279,76473561164703735578198178),(1280,9002839869819446468756),(1281,46732801359908),(1282,468430992605569092),(1283,6510329936),(1284,11275468809),(1285,9335097462319832473769),(1286,69825297104947),(1287,344395665530030807660052178817445324554284),(1288,1035926878462746676),(1289,68726255165481),(1290,5839167558),(1291,81919790981202),(1292,1148553160883396798),(1293,4686022491057880162372),(1294,122602056810528),(1295,47833453740054),(1296,53332622442513),(1297,2751725588),(1298,8560320698775009263749),(1299,71939646587759314225987749),(1300,139648782286864),(1301,604181237950603217833564741682),(1302,9371909852130196578344),(1303,1148553160883421371),(1304,623996741908551423022083735721),(1305,9076811516241478590614),(1306,38085074455495893823635532),(1307,130300517253180),(1308,73753035317191154129739940),(1309,9003056068993060806820),(1310,139654687866976),(1311,9076843046387410083975),(1312,9002984003701568995476),(1313,1121523864994226360),(1314,8523404687681584226503),(1315,5132014184788134543217340514205740),(1316,4058752127208035762198),(1317,936844940499099784),(1318,8117414164280642797713),(1319,53332622934095),(1320,9076811514592278274246),(1321,468429892288282644),(1322,2576175536713659888930002244829244),(1323,38387490413869084560539692),(1324,468430992404308006),(1325,414377900465856583),(1326,9187586560124268249257),(1327,1121523316177961144),(1328,68725986926624),(1329,122604069830694),(1330,1126004373065261234),(1331,10773132750418941878293),(1332,56630687973398),(1333,1044961021390258340),(1334,1022420481855627428),(1335,1022418282630906004),(1336,127558852305022),(1337,1040457422433992870),(1338,1067410293070250052),(1339,8449437547608159715461),(1340,495453140528439334),(1341,139103590449315),(1342,136354542370936),(1343,8301827554674377588872),(1344,8117414159882596286597),(1345,544992186539229222),(1346,56631627538470),(1347,9335151509363249086587),(1348,887266308109557768),(1349,8781650092566125265041),(1350,56630687997974),(1351,1139534415213011092),(1352,9076843046387611984070),(1353,69827377872958),(1354,1135032458745126981),(1355,4949452701289053749914950640992326),(1356,16040059002),(1357,468429891281420293),(1358,127558852010071),(1359,69825498677327),(1360,465521072037195040879723323460),(1361,382843355748802580),(1362,26642407428),(1363,495453140528414761),(1364,7822234720708013883476),(1365,1148517422460141730),(1366,609136020532996765652402487430),(1367,11207688245),(1368,810745249436958760),(1369,14429888659),(1370,74357424381469331744276614),(1371,34088216174613),(1372,1098981675520778292),(1373,1148555359436914878),(1374,9261364504478491115668),(1375,15053020599039849799758),(1376,314474553411810015116620505138),(1377,468429893093851181),(1378,507923),(1379,53332421550148),(1380,572010485097603104),(1381,563003286044188704),(1382,77078171589914098054824056),(1383,56630687809558),(1384,9003002018649834406069),(1385,97926828761958442332684358),(1386,8117540287063797440645),(1387,1117015317564457080),(1388,7674638261117061832837),(1389,1004420928631717972),(1390,55531042111529),(1391,139103724937380),(1392,1144034165945630846),(1394,262471096758649569837196681222),(1395,29139809861637),(1396,563003285440167968),(1397,16912310332),(1398,14905203422929881440260),(1399,68916889244808477129744544),(1400,8389484636),(1401,139102516609205),(1402,68726054076475),(1403,68725651243067),(1404,722988418703555085364703068164),(1405,9408965508355497582782),(1406,468400752680050696),(1407,1117010915222388856),(1408,69827176046639),(1409,9076798001593969074199),(1410,455616642962511951453515063364),(1411,9150431836806961201300),(1412,110016861820443818581393452),(1413,486445941139406933),(1414,4575283472122610548780),(1415,4575283472122811891761),(1416,1026920227352682528),(1417,262472003489934794403223273493),(1418,68726255476821),(1419,9261373541367915528358),(1420,224853684822022),(1421,8412372896833289756741),(1422,40805083771656413066297361),(1423,7674633752568625479820),(1424,3099287203109908037636),(1425,68725651152941),(1426,468430992873914404),(1427,604183656060510370532804591776),(1428,1026879545892315177),(1429,139654621560957),(1431,7859209291242790887558),(1432,5839167508),(1433,9003002018100078084165),(1434,9076798001594171441302),(1435,3837386691975785865248),(1436,563007134804648013),(1437,468430992672219143),(1438,11073396756),(1439,8389361723),(1440,69827377455136),(1441,572024229395554336),(1442,8523620412),(1443,563007134804615245),(1444,37782953708079925550268453),(1445,981897982156013608),(1446,46731391803397),(1447,46731995906053),(1448,36574064813484140019458089),(1449,32040260876468462656159764),(1450,468430992672809039),(1451,468429889805295621),(1452,14610393321811267543116),(1453,1135029716073300092),(1454,486445941273698372),(1455,468429892825489444),(1456,2515281262251981704483687591100420),(1457,32038674262801896899411984),(1458,4575283473772683313201),(1459,3837377684776262672452),(1460,8523702366),(1461,468430992873545735),(1462,9003002018100078477460),(1463,3099287204209620992004),(1464,990910129817288885),(1465,8523595835),(1466,468425493906563080),(1467,12684083232),(1468,619044377583409274917980520580),(1469,563017030409003053),(1470,1819512527466668073),(1471,126455112474729),(1472,8389091360),(1473,12684615777),(1474,108312969494662),(1475,37782769240639187515318308),(1476,29140078297108),(1477,468396903785209861),(1479,47831507435527),(1480,2751725575),(1481,604183654732200676539210301572),(1482,53332622827552),(1483,69825498570784),(1484,2535563671553401951530278143426606),(1485,959382182505652317),(1486,544996034964398118),(1487,75263823593770421912248452),(1488,468429892288651341),(1489,9408947493956987895931),(1490,1144032512986611838),(1491,51683154124822),(1492,572024229395554366),(1493,33539064479766),(1494,7674638263316085088392),(1495,58830852235332),(1496,468412297619251205),(1497,1040450275608510599),(1498,8117553797861740028052),(1499,932341890627543180),(1500,127008023109777),(1501,68725181653069),(1502,32947139744651717431099436),(1503,224855832305670),(1504,9003056068993060610221),(1505,17614380564840007066381478426715422724),(1506,68725584339004),(1508,69822209974304),(1509,6912622639),(1510,468427692862636064),(1511,53332018831392),(1512,614092616688596178395094204566),(1513,57179973910569),(1514,563017029805285453),(1515,9408947493957323702462),(1516,119688342092277902572355646),(1517,74357129229057803178737672),(1518,116004651442244),(1519,609133602681357503402127097941),(1520,37480611536681379847323724),(1521,314468809981099630207420448812),(1522,50583642480708),(1523,140204376555640),(1524,56631627472937),(1525,999917878961684551),(1526,7674638256168252850309),(1527,73752887684684622807072900),(1528,55528894308372),(1529,113809185407112),(1530,959365686676734004),(1531,8523849822),(1532,544992186538844167),(1533,108308875231240),(1534,1040450275608535175),(1535,604183656060532902276514807956),(1536,604183655986736918782690312340),(1537,14942434715138039472204),(1538,8523833382),(1539,9187550532977523703905),(1540,136903559970902),(1541,121502544691217),(1542,77077728904088974469177506),(1543,74357498236005667501834374),(1544,34637233782792),(1545,4161232934),(1546,3984965149812410785837),(1547,1144052860663341242),(1548,69823657410009289765077124),(1549,136903425769556),(1550,69827377872990),(1551,8117490733720645304465),(1552,15089670863666976956420),(1553,936844940499099788),(1554,140204644991072),(1555,262474420308403212803259908100),(1556,9224493560170953719986),(1557,68722496970784),(1558,569517405508739995734220275814),(1559,9076770979996205047879),(1560,1098995418006528061),(1561,364824557313466377),(1562,53332488675413),(1563,468430992873742368),(1564,563007134804754509),(1565,1099008066954502308),(1566,52232909922372),(1567,50781046356990708696547462),(1568,126457864577158),(1569,9076770979996407218326),(1570,815243901531111464),(1571,7859128219301800099880),(1572,1121527164602982497),(1573,4575283472122610548773),(1574,28412966872743568478355460),(1575,572025878461669447),(1576,468429893161099300),(1577,1031425481885761669),(1578,563003285842878496),(1579,68725651120160),(1580,52232909922324),(1581,1040432680737775752),(1582,126459139006569),(1583,1013422626436186257),(1584,9003002018649834406021),(1585,9187469459386929922181),(1586,56628405936150),(1587,463926291520102436),(1588,6509740052),(1589,6936754982421592703109),(1590,8707854107422026244236),(1591,53881573187643),(1592,67076786634805),(1593,544974042382540808),(1595,8523317296),(1596,2147647505),(1597,9076770979996205965462),(1599,5839167541),(1600,8523317280),(1601,9002984002601856114836),(1603,8707908164912011403409),(1604,572025877991931983),(1605,9076798002144061571207),(1607,999917878962151559),(1608,1121518367436087431),(1610,8560050449808729710601),(1611,9076798001593970114695),(1612,6912925758),(1613,139103723774005),(1614,5838733320),(1615,69827377766487),(1616,74357129229057803783684231),(1618,1040457422433755271),(1620,9003002018649833898131),(1621,1008905279020638229),(1622,8523235350),(1624,9224385468831423414426),(1625,9187577554024525136041),(1626,68723033915428),(1627,604180331256179953477579325604),(1628,923334691372802184),(1629,1144038011215790096),(1630,9999712309),(1631,9187514498681872752846),(1632,572014334193623081),(1633,9076798003793396162710),(1634,1652879341253935148),(1635,906210194384796718875747663942),(1637,9003087595839921340580),(1638,9335178535360133562461),(1641,604184865318429941228973097109),(1642,68723637919776),(1643,51682885287958),(1644,981901280825409620),(1645,1148517422661386385),(1647,262474420013228281626552745988),(1648,15053020599040051159118),(1649,9408884439714182652111),(1650,71939646596776409689276550),(1651,454892702778163205),(1652,1148545463832068262),(1654,1098995419416273059),(1655,563003285440069692),(1656,6308945982),(1657,563000534513369133),(1658,10847144917140509089798),(1659,55531511930965),(1660,56631627538473),(1661,574474001590633498625774551209),(1662,3689614556259667820550),(1664,6912925781),(1665,9002961468658854166676),(1666,8449563661043385147557),(1667,6308946005),(1668,490949539357368390),(1669,262470492332660276116754890770),(1670,5838807060),(1671,74659729681894428019957924),(1672,631423777755100336306609701014),(1673,572025879535558743),(1674,68727664844845),(1675,69825498636373),(1676,121510263562405),(1677,5839044627),(1678,6912925715),(1680,4094124070),(1681,57181517258799),(1683,495453140528414807),(1684,1144040757646008425),(1686,6308945939),(1688,139649251532840),(1690,5838782483),(1691,563017029335531597),(1692,6494042131851214160008),(1693,14315123789751604518916),(1694,6308945958),(1696,981897982155816976),(1697,574473396463276071850569334837),(1698,14757823148216879308818),(1699,68727664771117),(1700,1040455223477985427),(1701,69826371084375),(1702,69826370846742),(1703,314468810017979606455237853228),(1704,544991085618315332),(1705,46733271195701),(1706,53332622811168),(1707,31434026881047496004640776),(1708,30829305680793252013326340),(1709,32038674249289996760563716),(1710,17046528094),(1711,1134986279256858705),(1713,139103053307988),(1714,1008926177124515936),(1715,32039854985043494433767428),(1716,1819512527600820256),(1717,495453140527923222),(1718,1098995419416125492),(1719,31435797989182994966487072),(1720,9187307307257403064453),(1721,14905446626656480796713),(1722,1010191112170163812991679184928),(1723,1135026966690889852),(1724,1324114371378741267),(1725,8560329705974398263431),(1726,14610298741271156154444),(1727,1648378493358686257),(1728,32039855016569794759639046),(1729,8117526774614708363397),(1730,262468980880201815603684622340),(1731,8389492795),(1732,5838979125),(1733,1121527164602957921),(1734,9076870067985174806567),(1735,572025878663061566),(1736,69822142816288),(1737,140203236565158),(1738,9076870068535266394247),(1739,8117535765865071181925),(1740,55531042127892),(1741,9076838537839242788999),(1742,56629010014249),(1743,544992182982221832),(1744,314473646016419480950440149036),(1745,46732801130504),(1746,32040334510303126428467204),(1747,572018181947047958),(1748,127004935446615),(1749,123706333429800),(1750,33551602663459632861003820),(1751,69827377856572),(1752,116561924366485),(1753,8523726942),(1754,26642407433),(1755,262474420308416725801299705877),(1756,6510313552),(1757,3910970977696532848644),(1758,2147647507),(1759,1564691),(1760,626471413061253009550160543838),(1761,262470492037476325643882905604),(1762,68723436593188),(1763,572024229798355023),(1765,468421095188398085),(1766,68726724984891),(1767,8389484597),(1768,6509740040),(1769,8523825262),(1770,1040491),(1771,102266461036706),(1773,499956188252192790),(1774,53332018634793),(1775,468400752277233669),(1776,2150192938532788860042512506683400),(1777,7181320242),(1778,29140078370836),(1779,15053115188926749458508),(1780,7305658333200229924999),(1781,314474250590041287800281006121),(1782,140203236565190),(1783,32040297805993104481304652),(1784,14610384314611744284750),(1785,441397847687389234),(1786,1639370194458026028),(1787,110016861721360227189096492),(1788,57181383213061),(1789,125355600846953),(1790,1099008066954502340),(1791,6641575533349660557364),(1792,9408974510600371904551),(1793,626467786025566774630070681732),(1794,1148544913941127187),(1795,9334935305786890158132),(1796,89618654216292),(1797,9408870925062982385760),(1798,981897982156111924),(1799,222108462866476),(1800,18112131077400955559801738128393388038),(1801,1035947774888738918),(1802,1148544911861424294),(1803,609138438975003871652071751702),(1804,139100301541428),(1805,57180980633668),(1806,1099004218327802025),(1807,1026943868463816800),(1808,140200551743650),(1809,247606748421128088847904817158),(1810,68726725247029),(1811,1819512527668027438),(1812,563000534983155748),(1813,67623992074276),(1814,37782953708079374922121269),(1815,8117526762517664243845),(1816,9335043388883439091857),(1817,14315123785353289572356),(1818,418881500093194260),(1819,2535576055185477931874643719323694),(1820,490925348289396781),(1821,37480611550193828399554638),(1822,67102393535080832861208718),(1824,307041169819174328701557522452),(1825,468412845562855429),(1826,110621398517228526578942012),(1827,69827176136751),(1829,10773348932546904498180),(1830,57180846399558),(1831,9076843046387410395302),(1832,1117016417478754424),(1833,6510313489),(1834,136354542354552),(1835,139104864944248),(1836,136354542321727),(1837,73751411801025943365296276),(1838,604184865318429938479120285828),(1839,32039855016569795229425670),(1840,136903762034900),(1841,37480722235160220412788780),(1842,468396903785177096),(1843,138555176239228),(1844,123709890871443),(1845,123707138703412),(1846,140204376522848),(1847,136347898544224),(1848,180241),(1849,52894267924096489921495044),(1850,123707138736180),(1851,123707138752564),(1853,53330340814865),(1854,98965710602249),(1855,140204444541157),(1856,609136625549358421578226147490),(1857,8523259926),(1858,69827377684559),(1859,1476558855),(1860,1044962114592628775),(1861,1112516666678870180),(1862,136904231075936),(1864,309517049787042102961060036652),(1865,8523538485),(1867,9371905338087692075134),(1868,1044936280432255139),(1869,262474420308385197304903254020),(1870,139104864895072),(1871,9335183032362221281449),(1872,544994385696464934),(1873,837766848812695697),(1874,3910993494593413103620),(1875,74357719601440902302277839),(1876,468427692258238472),(1877,55531041890345),(1878,109408386842632),(1879,837764099563708551),(1880,222656809050118),(1882,8412526037911579992116),(1884,10773348945741916471300),(1885,8560329707623531487365),(1886,1076487319165960318),(1887,9224371956933029675195),(1889,136901278040116),(1890,2751627281),(1891,32038784961280735921094660),(1892,52894415723250505335914540),(1893,6509895700),(1894,562979093835259945),(1895,1035920279111114792),(1896,163857),(1897,9335151509363719110844),(1898,262470492295757778017409187846),(1899,76473561164703736450613410),(1900,125358352932996),(1901,116562259910788),(1902,9371972879436846129237),(1903,4058752127208035762239),(1905,53330475081745),(1907,1031444175731146949),(1908,6510067772),(1909,468418896635412488),(1910,14905541226988136898592),(1911,69825095983126),(1912,69822545518633),(1913,572014334193623110),(1914,58830852235349),(1915,7674566190327542120583),(1916,1076480171736342663),(1917,55529364168745),(1918,454892702644117512),(1919,136349106503689),(1920,1103503968993730758),(1921,8781650092566125076551),(1922,138555176222816),(1923,6912925737),(1925,837766849148240017),(1926,3837386693625053306912),(1927,837766849014022289),(1928,119989798567733490413281301),(1929,495453140528439343),(1930,59380540940373),(1932,609133602644441471966393925640),(1933,1139528365549494324),(1934,116557896908809),(1935,139102583545977),(1937,486445941273698389),(1938,9335034403677772824780),(1939,9076820523440800456902),(1940,1035947775090065607),(1942,2147663877),(1943,314474552821487180410968842286),(1944,14610384314611676856352),(1945,604184865318429918686031954053),(1946,1121527164602982598),(1947,140203236565127),(1948,70126147105802138955186309),(1949,3837197513300155637798),(1950,123315045764145496264917068),(1951,32039928803546090067722260),(1952,36573843430036157654892551),(1953,34088014839830),(1954,477415648314785814),(1955,999917878962077875),(1956,609133602681357510002217107588),(1957,4361203391989789400602839052197981),(1958,299612623073537753018576175136),(1960,1139533859148005463),(1961,623993719446414914264226988204),(1962,8412679167448890220630),(1963,9408843898519966613556),(1964,123709890871459),(1965,9335178536458236108963),(1966,32947139726638968994431054),(1967,2576128491365168170659189323341870),(1968,8523726870),(1969,463922444504653863),(1970,1099005867796832419),(1971,51682885623830),(1972,15052975561944064507982),(1973,69219305176161721517637780),(1974,1144013821154672724),(1976,6936754982421592703121),(1977,74357239927539943622721671),(1978,67625804152854),(1979,3099363781346943107078),(1980,1819512526795538464),(1981,9187550532977523581025),(1982,1769943792024076292),(1985,574474002033400409435856822470),(1988,57181517193252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c202811f04d5 0x5a4247848b02aa 0x1840554131812a 0x3cc13c811300fe) (w 0x308c785445b82d2 0x132603f8bed091f 0x47408f83810f5e 0x4c422d81550936)) (q (w 0x1b6c21a87d3012a 0x552272c16904c6 0x1cb222dc16908b6 0x24c5fa82290106) (w 0x105c35e845b0122 0x5a42728e0d0242 0x1edc20384350fa6 0x127440c805f0822))) (q (q (w 0x8bc19f405f84c6 0xc8c7a28b4508b7 0x58c45e44e582ca 0x207c07984e489eb) (w 0x1da6131849d1032 0x56c0ab80950d55 0x110c5908dbf0d57 0x594796811500ce)) (q (w 0x20643b484f50f6e 0x5a402f8263093a 0x127440c84f50f6e 0x1247bb479984c6) (w 0x1ee620887130742 0x1aac204831b17b1 0x3841d0871502d2 0x42c40f80010092)))) (q (q (q (w 0x4c425c46ab816e 0x101c1b6849b0cbe 0x1aac7bb83a3073e 0x42431f87b90f6e) (w 0x17c3b487990216 0x1c6436d84350886 0x127c411849d1032 0x3d3440d405f84c6)) (q (w 0x1a4c5b6881d06be 0xe7c1b6849b0caa 0x2dbc7bb80270746 0x1c6406884350886) (w 0x13dc131849f1046 0x42408580f300be 0x19c6e8413181f2 0x4c4131849d1032))) (q (q (w 0x1ebc31482288973 0x2a41e880910126 0x4dc08f8ea30166 0x2d404287d302d2) (w 0x7c03b8b210ff6 0x4c425c8dd100c2 0x34402f844309ee 0x4c6131849d1032)) (q (w 0x1a9c36685e918d9 0xd845b6867f104a 0x4fc08e82fb0f5e 0x21427b8169026e) (w 0x12e602f838517ea 0x1440b4841f1ded 0x2141d784b90712 0x123c05744b980be))))) (q (q (q (q (w 0x2440aa811f083e 0x5a404287d3020a 0x98c24e88190766 0x12e402f84f70262) (w 0x1954599871280bf 0x3442a08f190996 0x58c03a8411022e 0x1c6421a805f0f6e)) (q (w 0x127c411849d1032 0x244057405f84c6 0x1b9412b8f5e8263 0x2d14497854b11fe) (w 0xf0c27f881f0646 0x206402f898d0812 0x13fc5038263093a 0x98c24e881900be))) (q (q (w 0x1a0c1b28b6c80bf 0xece1178f4484c7 0x59440f8ee90a96 0x12e602f86d4891f) (w 0x17c41386ef1049 0x318c5cf87f28c53 0x39da355c435093e 0x15c05646d580be)) (q (w 0xa2c24d841f010a 0x1fec07980610f6e 0x288c08881171da2 0x209c34880d117ea) (w 0x1b5440c816500be 0x2b23b4c4b9086a 0x14402b89a11562 0x1a4421a8c9706da)))) (q (q (q (w 0x1c4c3db805f104e 0x12e435588230e32 0xe7a02bc7d30996 0x1e6645f81151606) (w 0x1d9402b87af016a 0xf6c1e88bcd1036 0x2db41a5835f06c2 0x20640b284cf0ed2)) (q (w 0x1a4421a881f0daa 0xf0c38c805f104e 0x132c25c86ab1046 0x33923b4c6290fa6) (w 0x18e4178822904ca 0xebc1f1813d0c06 0x28c449887fa85e3 0xbc404283e10f6e))) (q (q (w 0x3ba419f82fb04e2 0xe2430d8abb0636 0x10d424a849b08ba 0xebc02f88270d22) (w 0x1da432c86570d82 0x12e4355862917ea 0x20640b287d30996 0xa2c4fe42f18daa)) (q (w 0x1edc3fd8061010a 0x3cc27a8387022a 0x1b5440c816505e2 0x107c73e8f1885e3) (w 0x20640b282f1080e 0x209c34884350daa 0x1aac411871900be 0xbc63e984cb0972)))))) (q (q (q (q (q (w 0x1fec14580530159 0x15c7bb806100ee 0x2c743db8085083e 0x322c24e881902ca) (w 0x1a0c40d82f1007e 0x1a4421a84430ed2 0x208c38c805f104e 0x1f4c26584b90d56)) (q (w 0xe044fa8e0c80a7 0x14c02f882700af 0x209c3488435192e 0x53a178c4b900be) (w 0x1fc01e819f02d2 0x19c59080b50f5e 0x4543db87fb00c2 0x44427a83871e5a))) (q (q (w 0xf640c816501e6 0x1bac18d8aa5091d 0x38341f283fb0eca 0x126c1b68df913ea) (w 0x207c230845d007a 0x209c34884350886 0x208c38c805300be 0x1f4c26584b90d56)) (q (w 0xbc426784d70d82 0x5a456c403d9032 0x1fec203814f8516 0x67e1b689a10736) (w 0x27d40b48bb71c19 0x3cc1c387fb0516 0x1c4c3db819f0936 0x2db41a58369006a)))) (q (q (q (w 0x209c3488435007a 0x1c640b2805300be 0x132c25c86ab1046 0xbc45fa855b0fa6) (w 0x1234545403d9032 0x117638987b70832 0x26840568ea30ff5 0x117424d836d07fa)) (q (w 0x1c4c01887b70832 0xd2c1b480350c42 0x1ae435d8b6d1c1a 0x1a4421a803d0cae) (w 0x1c64029805f104e 0x132c25c86ab1046 0xbc45fa855b0fa6 0x67c3db403d9032))) (q (q (w 0x12441a583690e26 0xbc45fa803d08d2 0x17c4138691086a 0x208c38c881900a6) (w 0x1f4c26584b90d56 0x1e643b2403d8ab6 0x1ebc1a580b5179a 0x207c5fa826316da)) (q (w 0x17c4138691086a 0x1aac411871902ca 0x1a0c3e984cb0972 0x41402b849a815b) (w 0x133c01e881b015a 0x14c21a881909ae 0x1a4425c86ef104a 0xf636a805f104e))))) (q (q (q (q (w 0x14e411805f13b5 0x154c54188f30ad1 0x173c2e4881b103a 0x1841cb80578ff6) (w 0x15a056c115070e 0x15e1cf806100ee 0x2fe461b89951e61 0x173c2e4881b103a)) (q (w 0x9cc2b1419f903e 0x2a943b28f31077e 0xbc63fd881f1036 0x6dc40e87510181) (w 0x1fec178855b006e 0x45c05b8029033e 0xdb40568057072e 0x10242068443103e))) (q (q (w 0x315c320853d0a82 0x1bbc4128b3f02ca 0x1c6402f8827007a 0x4541c880ac806f) (w 0x190401b849b01e6 0x17c4138691086a 0x1c6401e81650a82 0xc8c498403780a6)) (q (w 0x121424586ea80af 0x155c2e28a0a815b 0xd41ed83668183 0xbc606c8f7c833f) (w 0xac406c802104b1 0x1186504811288bb 0x3d4a245c5831129 0x5dc67d83af07e6)))) (q (q (q (w 0x301c33789b70502 0x1a2c16c85d31486 0x22dc1fc87d6891f 0xd8404083e28973) (w 0x34b429a81148103 0x10fc48e453581ee 0x158e15d8038887f 0x18a63fa817b15bd)) (q (w 0x31ca320c6851781 0xd8c302476980ee 0x181634281ad001e 0x182634281ab0c11) (w 0x1e663ff87cd1001 0x15da3dcc79b1be9 0x19440b47d79dce 0x1f5a44ac8151046))) (q (q (w 0x1f3442c47d78d06 0x12bc49248a99092 0x1b8c370825107e2 0xf3c3608aeb0672) (w 0xc1448986a711f2 0x13842758b4a917b 0x23ce489881089d7 0x1b4c12783c911cd)) (q (w 0x315c59f83410676 0x24761c88db8921f 0x17ec6fe8d1915bd 0x39141e789229263) (w 0x12bc35389130d9a 0x22841f886a70d9e 0x170c1ff49239526 0x2636328855487ff))))))) (q (q (q (q (q (q (w 0x30c44e7c6870fa5 0x273a4e9cee90bc2 0x38224e7cc31060a 0x281e2dc89f38b66) (w 0xb52505c1090675 0x3662518c2d319ea 0x1c9c37f8eb10856 0x2ac6033806f0e42)) (q (w 0x3312571cae508a5 0xb5a572cd7f12ce 0x36b412b8aeb81fa 0x207c49182ff060e) (w 0x1a9c46e83f10646 0x2c7678d8825102e 0xc1c19c82310d99 0x263c1e48d08965b))) (q (q (w 0x96c60e4b339c9a 0x47c0ac4b8d9142 0x2f1e2e28eba9783 0xffa5ecc68719d9) (w 0x1a1c47643ff8b06 0x49e14f812691db 0x2a425fac0ef1e71 0x10ec7b94a918b82)) (q (w 0x20b633b882c9863 0x105a631c4351ed5 0x16e44d34417886e 0x100e2968402934f) (w 0x12ca636c37f1f05 0x176c6d644b38d26 0x25be1b7896e98e7 0x33ea63ac5b71f11)))) (q (q (q (w 0x34c14a4c7d8432 0x32161908f42852b 0x3d02645caf11e61 0x2bc44874c8d8b5a) (w 0x324e2d9887e921f 0xd2c2258d431c49 0x2a744494c97860a 0x329e07e8e169947)) (q (w 0x5400783451bd9 0x2502570cae10032 0x32be32285a104be 0x7da664c9950ee9) (w 0x97c2d041f7860e 0x97e347866712ee 0x333e6f18def0ca5 0x1a142ae81a51cb9))) (q (q (w 0x2fc6c04cd18aae 0xe342688739199e 0x208421388fd089e 0x1f7a05fc0650b72) (w 0x333e3d383ad0a16 0x3ee1ba80fb0e71 0x109c64486a7017d 0x1942d58a9c817f)) (q (w 0x36c06a8cc899bb 0x257c598836f071a 0x1942138cdd1116 0x333a07dc0fb0dea) (w 0x1bd46514b319bce 0x3ec03285ab1947 0x2efc05f40fb8f9a 0x1a9c4108b310aaa))))) (q (q (q (q (w 0x324c2138c8910f2 0x16cc07d8d290f9a 0x1b3a05fc6f500ca 0x210207dc6a9095e) (w 0x3e45df4cc98f9a 0x22fc667c117022a 0x33762848b59075a 0x19c5528b6118d1)) (q (w 0x1d941d68ccf00de 0x134c26684d502ca 0x1c345df8dbc99cb 0x33ae667806f00ce) (w 0x2eaa2b3c22d0acd 0x3c1c43042e585ca 0x3bc4f3823f109e 0x2a425d5c1ad06ca))) (q (q (w 0x155c41680150706 0x394654482d8d16 0x32a676d8cae9523 0x155c34981ad034a) (w 0x1a142e08dfd1876 0x32ce16c8cb299db 0x192c1658b2d0775 0x2c7a165c299052e)) (q (w 0x9ec4214b1f8842 0xfb46274cf58f9a 0xb4c16582d6989f 0xfa460e42cb8646) (w 0x38741144cfb87d6 0xa247108e3c99ff 0x1ffa684c0af1846 0x165268cc80f04f6)))) (q (q (q (w 0xe7a68fc25304b6 0x35da0dbc3a1036e 0x22fc2ea4d2589e2 0x10ac4e38765126a) (w 0x1d43e44d2b8852 0x34ce783887e9a5f 0x22ba575c1c115d5 0x2b1269fc5b50382)) (q (w 0x1bfc14b80bb1be6 0x8d40f587210e12 0x154c5928b5d004e 0x32c60908cb08177) (w 0x3bcc283858d11b1 0x8bc7744d4381fa 0xc747a24d618a96 0x223a10ac2150422))) (q (q (w 0x45a6d6c6fb017e 0x223c03288fd0732 0xf9c2668b608733 0x14fc451853d0092) (w 0x109c443847b1aaa 0x228e06d8dad10d2 0x108c08a83930e71 0x14142808d7500ca)) (q (w 0x221c1cc80db1146 0x223c6d68869084e 0xe666d6886902ca 0x399a451c8b7181d) (w 0xe646d688690a0e 0x15bc24d43999a0e 0x23f621d86930a46 0x35d65858e630a81)))))) (q (q (q (q (q (w 0x340a55ec6571579 0x10ac6c0465b8cb6 0x36b6229844f0852 0x3b1a035c06b04f9) (w 0x1e9c6bf4dbd88ba 0x27c5d481c90e66 0x72618582e71a42 0x2a4c17f8ba915c9)) (q (w 0x72411783230d4e 0x139407c8dbd045e 0xc8c562891712ce 0x2dc20e4c165168a) (w 0x16b45ae473389f2 0x36641e789349b7f 0x15926e4c35308a6 0x13642f24dd1961a))) (q (q (w 0x1245df4dd989a2 0x17940b08ec5022a 0x2c5456e83e7075a 0xd4c2de87691672) (w 0xeec4e04b3980ee 0x1bec42c4de796fa 0x213c42a8b391bdf 0x156c7558817000e)) (q (w 0x1c37c884e9be7 0x216c2ad8eab102e 0x2efc3af4df39be6 0x385e2e38c0e8ebf) (w 0x2dc07c870b1bcd 0xdb43b48a230052 0x2cfc29e84ff0936 0x207c411871918ae)))) (q (q (q (w 0xf421a80f302ca 0x205402f88270d22 0x3d5c3e88c828e33 0x1c643fb8679093e) (w 0x205421a805f104e 0x182a38cc0f302ca 0x36ba123c24707c2 0x2e321f0c5ed0a3e)) (q (w 0x74c3d3451f8a0e 0x22fc77583a083a7 0x18643cf87a10e76 0x1e9e1c48a508f43) (w 0x294626a803d1029 0x2ce21dac5eb0769 0x2e367358531103e 0x2a146fc83e10379))) (q (q (w 0x207441785531a3a 0x2f0a1f0c5bd103e 0x1c3459883a7168e 0xd3c5a383a2950b) (w 0x2e43be8ac0968f 0x34b421781130a16 0xdd41ab8a850846 0x2cc4353875517a6)) (q (w 0x2e62de8077168e 0x20c428581610bc9 0x2d1c5988423022a 0x2dec39f4755903e) (w 0x2e43aa8b571602 0x1a9c1f085831662 0x2d1c298881f1cee 0x2e3440a86d5102e))))) (q (q (q (q (w 0x39da05cc5bd00ee 0x2e41b783a119f6 0x2e3440a86d5102e 0x78a05cc0770b7a) (w 0x26f40c685511b1a 0x249c40c418d8b7a 0x39dc40c40b98172 0x10b43b2840919f6)) (q (w 0x3c6c412881f08f6 0x142c73b43e188e6 0xfa46be87651032 0x1dc1d0881f07c2) (w 0xf862de89a1069e 0x1c544ca80e1171d 0x19468d8df907c2 0x1a9c6e943e18b7a))) (q (q (w 0x2fdc2838ec28eab 0x268622c86f3104e 0x20ba542c36108d1 0xa247874ac18b06) (w 0x2d1e758873c9663 0x1eda5bdc4d51439 0x15042038411029e 0x209c02f881509aa)) (q (w 0x20640b284590de6 0x2dec661414f8df6 0x116402f8279102a 0x1bec40c81650d1a) (w 0x31ea0a7c14f13b6 0x19b409f813d0282 0x15ec2bc819f1b62 0x1b0470684fd12b2)))) (q (q (q (w 0x244c17d81a7029e 0x1a342e986770d4e 0x17c22c881509aa 0x15ea0a0c6fb1032) (w 0x69c0a085fd06c6 0x295c78941418ba6 0x2cfc284830711ce 0x59447f853d1226)) (q (w 0x116426a8323103e 0x17c40a86fb1032 0x206c0fe84fd8b5e 0x17c40a881d0282) (w 0x3dec344414188b2 0x1bec40c837f0c3a 0x33ac1d646898d1a 0x3c1e1881f16f7))) (q (q (w 0x23fc29e85090d12 0x205426a85d3029e 0x206422c832300be 0x20640b281410df6) (w 0x11620a0c9db0df6 0x1a2637d881914a2 0x276e21a8b9f17dd 0xf0c27e8bbd0d95)) (q (w 0x20741a38381002a 0x4424983070a12 0x14f447f8c19092a 0x1a9c19182791226) (w 0x207c3e986f3104e 0x504344868d08b2 0x1bec40c8165029e 0x20643448165143a)))))))) (q (q (q (q (q (q (q (w 0x1a244b640118df6 0x13fc0a0c6fb1032 0x20544c28bde829f 0x1a540b2807700a6) (w 0x443fd86890d1a 0x206c37d8819029e 0x1a8a0a7c5cd00a7 0x53c029867705b6)) (q (w 0x205a008c68d0022 0x4600880539342 0x2c820a7c4d50a5d 0x1cfc3dc42799a36) (w 0x20640b28cea88b3 0x140c5e783ad0df6 0x59440f81410a12 0x127c40a86fb1032))) (q (q (w 0x14c37988270022 0x14e45f81148023 0xc620a0c5051729 0x13f63cd83ad0bea) (w 0x1f7a297c2391b5d 0x30ea344c7630f4a 0x20c4f547b98d06 0x2686210854e8fbf)) (q (w 0x1bc558864d03d5 0x288a4f5c1171b32 0x20640b285351642 0xdd40c68b3f0dea) (w 0x1dc1f0836d0172 0x209430d85bb00ca 0x205c00888231e36 0xf860388a9a8173)))) (q (q (q (w 0xf84038836d0319 0x59438c838680e3 0x63622186d51032 0x1eba1f0c19f0491) (w 0x2ac40f545358122 0x142c7978a548dab 0x1ebe299839a8e33 0x1652528c90f0a81)) (q (w 0x347c19f824d04a2 0x135c5ea853a94ab 0x2e3625584929537 0x2f4a5c7c73f09f9) (w 0x2a942184b95869a 0x207c4b685030eca 0x2e562068b948863 0x140c5de821b0861))) (q (q (w 0x135440f896d0a12 0xc8c55b4431902a 0x34dc1e6865108a6 0x25b635384d50802) (w 0x1b3c36582370862 0x2e7e40a84d50d4e 0x207441389bb1bd9 0xe642da8eb5193e)) (q (w 0x205440b8f1b112a 0x225600887fb1046 0x1fec00885bf1045 0xb5458185929377) (w 0x2c0e32884250c9a 0x11625e1c38b1211 0x191c5e586cb1a8e 0x11345e185930c9e))))) (q (q (q (q (w 0x207c0e08b03128e 0x116640a84d5167e 0x195c35289591bf9 0x155c4a082650dd6) (w 0x206c6ff834b0b82 0x186c40a8947089a 0x1c225e1c827103a 0x1e541688bd58642)) (q (w 0xd541a98df50776 0x37b449d8cae97bf 0x24ee30d85c10aae 0xc841998bcd11cd) (w 0x7f403883bb05a2 0x17a45ef893b1036 0x10ac4f786cb1a8e 0x2f0c32886490852))) (q (q (w 0x26ec22c881d0c36 0x207c41386910a56 0x205426a8b3f112a 0x3372038cb9f0ff6) (w 0x5946f58b95158a 0xc8c47f85bf103e 0x1fec40a80111046 0x206403888251c32)) (q (w 0xdb46f6882e80e3 0x207434780b888b3 0x63440b882719f2 0x205a05cc7fb00e2) (w 0x238c6ff482f81fa 0x11644178d3f08fe 0x63440b80b91036 0x443fd882300e2)))) (q (q (q (w 0x327c40b40b9904e 0x1c440c80b900be 0x3c6c02f8e188173 0x20920c6c0111046) (w 0x1c6038818d0172 0x2e62c38d4319ad 0x17c4c782370861 0x20544b686a70d9e)) (q (w 0x63640c805f131e 0x8d43288ab71ae9 0x23d44cd88d5128e 0x10c600888231036) (w 0xb4c2fc8109179d 0x8dc63b44598ca2 0x11c6d684590462 0x207c32882d105a6))) (q (q (w 0x23fc0c684310ab6 0x206402f8815153e 0x1cdc3ca85f288b3 0x10c42ad845913ae) (w 0x23fc54f8815103e 0x10c60c6881900be 0x116605b8b3b1b01 0xb4c0e382991b01)) (q (w 0x16cc2a8845905ae 0x173c33e8e070aee 0x113440d84990696 0x1c440f8947089e) (w 0x20940088823102a 0x103400f893488b3 0x20722c3c39b073e 0x6e41b6858d14e6)))))) (q (q (q (q (q (w 0x16cc1e189248be7 0x44411881f03da 0x161c2f9881a83db 0x36046d681ed1616) (w 0xb4c3708257008e 0x1944324842b05a2 0x2a7c40a881f08b2 0x209440c805f11fe)) (q (w 0x6361918431031a 0x3a020f6c5fd0c89 0x1a4c2ab80c11dae 0x23d450884990cfa) (w 0x208c3e985ab0b72 0x56a060c8250022 0x3cc0ae86d90256 0x1b846a684ff0d4a))) (q (q (w 0x1834135826d0dca 0x4ae11083230db6 0x3392136c4190d69 0x9b43db89330a12) (w 0xa040958645129a 0x1354412867d103e 0x132c02f88151032 0x1b62095c071031a)) (q (w 0x4ac18889ff1d3e 0x132c03887d30cfa 0x20540c684d5104a 0x3392095c81900be) (w 0x4ac4d88165179a 0x205426a80c1103e 0x2064038818d0996 0x83c523412b80be)))) (q (q (q (w 0x20942f485fb12b6 0x2b0c507420f89aa 0x207440d89b11e46 0x83c09585c90b9e) (w 0x30441284cd09a6 0x634265881509aa 0x30602f881900e2 0xb8a095cf6314b1)) (q (w 0x4ac038881d0b92 0x141c78d88251142 0x208c40c80c1102e 0xb8c508418d8022) (w 0x30440b818d0b56 0x30600888231032 0x63628280fd1ecd 0x247468d420f9032))) (q (q (w 0x4542f18f2d0e1a 0x83c40f8abf01fa 0x3c6c412881918aa 0x594008882308e6) (w 0x83e40c8db91032 0x346a136c1651031 0x178c59082e91582 0x9b408a81111e5a)) (q (w 0x3f410784d509ae 0x209403881d5103e 0x4441184731e36 0x29a4174420f9032) (w 0x3fe07f870d085e 0x3392136cbad0451 0x207c29e853f0812 0xf429e42e982ca))))) (q (q (q (q (w 0x20640b282e9102a 0x3862174c20f102e 0x13dc70644318182 0x23bc29a4459895a) (w 0x383404280811a12 0x30441387d308b2 0xefc2f484ad09fe 0xba407d816905f6)) (q (w 0x188401b86448103 0x28d41df85e90102 0x103420887b70516 0x3044138071103e) (w 0xfa420382dd09fe 0x10c441282e91b72 0x20641078817007a 0x323201bc8150022))) (q (q (w 0x309c4ca84fd0c9e 0x315c59f8c8b0e7e 0xf679f80d501b6 0xc8419f85b31a45) (w 0x17a4606881d007a 0x101c1f48a350632 0x1f4c26a84011212 0x3044138071103e)) (q (w 0x59417484ff041e 0x444118819006e 0xdc2188824806f 0xb5c0e08b1c806f) (w 0x3c6c07e88251526 0x208c191805f102e 0x92c4a0403d8022 0x17042ab807198e6)))) (q (q (q (w 0x206c30683f105fe 0x2a4c59688a11246 0x14c440f86a71672 0x205c40e86930646) (w 0x1fec01e8815017e 0x39d401b80111046 0x8740cd4081806e 0x1c244ee8721154a)) (q (w 0x9cc3278651052e 0x367c48c82d7045a 0x1dc04081c118ea 0x2054191881f0b7e) (w 0x4441187fb007a 0x16d433a896a807b 0x39da040c3230382 0xda01ec037007a))) (q (q (w 0x25c5a340c18dea 0x2cb40b08ed11682 0x13f20cdc3230d4e 0x143c1d3820f962a) (w 0xbfc63b42e98f1e 0xba43a3873f04fa 0x2cb4308860f0336 0x20943538a931142)) (q (w 0xdc298881f0df2 0xc8c40e803d03aa 0x209c02f881508e6 0x376c0f7419b8182) (w 0x3f44128a9305d3 0x4441188171e36 0x10c608484508023 0x209c191819b0021))))))) (q (q (q (q (q (q (w 0xda008c81d0182 0x316476a40c18df2 0xb5c084865101f2 0x2b9412b89171232) (w 0xfc41918ac518e6 0x2cfc26c8e368337 0x22841f8819b0426 0x17c40a8a93165a)) (q (w 0x2094353871d102e 0x160c40f83230182 0x39dc01e80110b92 0x3e47434011806e) (w 0x39045df878e806f 0x34f201ecb550a1e 0x22ca02fc0fd1b4e 0x1af417c40c187fa))) (q (q (w 0x84e6f988508337 0x1b8217cc3cb1371 0x116619181c1180a 0x2c8224cc0f5184d) (w 0x170432045359a6a 0xc9c17545878aae 0x4022f9c6af052e 0x334c15f45f9931a)) (q (w 0x332233ac68714da 0x139c49446b584f6 0x1f4e0b28b768f6f 0xf8e20f860107c5) (w 0x2b32130ccdb04c1 0xa6432145278a4e 0x216c1cc884a8c87 0x20561a585b08ff7)))) (q (q (q (w 0x160412c810b03c5 0x319419380f501f2 0x32c2193c1c1129e 0x348c12e45178a2e) (w 0xca412a8611038a 0x97622e8aa484ab 0x1baa2c0c30115ed 0x94c74d4817962e)) (q (w 0x94e14888c505aa 0x206634885211985 0x113a40dc8a516a5 0xf74305481d9d22) (w 0x217405f884c87bb 0x214c05f8842903f 0x20963418b6c9047 0x213a413ccf510a5))) (q (q (w 0x1ad4428482f9ea2 0xa8626b82a08d6b 0x22d244ac0d91b85 0xbf46a948a5823e) (w 0x36447138eec9167 0x3b2a47ac70b11c7 0x10fc00c491d81a2 0xd8e1b1800e887f)) (q (w 0x213a494c64b11f1 0x12f4614493b8f9a 0xc1c39f44bd8d7a 0x24a649482aa92b7) (w 0x25b61bf85290935 0x1dc29f8c2f0741 0x26c60038010931b 0x26e627884e3001d))))) (q (q (q (q (w 0x26ee43b8eab1099 0x1ff2507c9e9027d 0x13ec66c47fd8b7a 0x1d8c4714a1189d2) (w 0x29662898c60948f 0x29b630e837f0b45 0x2aa255bc9d91361 0x28fc3d14aa981d2)) (q (w 0x1ff618287fc9583 0x424d5c9ab1479 0x2332561c85d18fe 0x172c4d58ac30cf6) (w 0x37c467b48cd8d16 0x3541b78375132a 0x26ae686895f01b6 0x15e422088b51a09))) (q (q (w 0x18bc11489e91332 0x19ec34586410c3e 0x5ac0ac44418aae 0x1bec493886a9333) (w 0x233642e88cd1022 0x21da260c4c10269 0x7347274ac39386 0x28f44ec89e4959b)) (q (w 0x2bde33d8cb295cb 0x12fc08b80d11149 0x8a414d89af15c2 0x1904065861f13d2) (w 0x19ec3fc868b02ca 0xffc2e1855700ee 0x444668473000e 0x229637d886b15ca)))) (q (q (q (w 0x3444fbc9f70415 0x19bc2d182c30c6e 0x1e8c0e78d7b070a 0x1e8a570c89f11d6) (w 0x5dc6b883851566 0xc4c4f4830d00aa 0x19ec46687f915c2 0x2b9400882d902ca)) (q (w 0x229440885cb0d16 0x1ec2452c6fb10d6 0x155c668855d0062 0x91430547b18b86) (w 0xa7407382c6848b 0x2b864528f6c919b 0x170c1ffcccb07fd 0x445f888770aae))) (q (q (w 0x213433c802f15c2 0x2432570c0d1114a 0x2bdc0088ae5860a 0x117c570881113ca) (w 0x117e452884d01a2 0xd1c0e78a3f040d 0x329c31b8ebd06c2 0x10943368439086e)) (q (w 0x19e401787f908d6 0x172c22f87f310ba 0x2b86452884d0d16 0x25a458bc9bf0419) (w 0xa8c3788893060a 0x2c7607e886b02ca 0x152560c0311581 0x2b04104820d0476)))))) (q (q (q (q (q (w 0xb1415f829b053a 0x1a8458e801114de 0x1a2c2e58679005e 0x260a02ac8a5109a) (w 0x26fc103420982ca 0x224c10482d50372 0x82600886f10522 0x2174408805515c1)) (q (w 0x2294426845f0fe6 0x1fcc493885c80ab 0x21ac452884d08be 0x14045d3405580aa) (w 0x15637d80548477 0x19e4017855707fd 0xffe2e388a5109a 0x284c00881651621))) (q (q (w 0x1aa443d445f90ee 0x389436785ed0bd6 0x59428983e5060a 0x117c4088af70022) (w 0x27941ff887717de 0x19e444586fb10d6 0x119422a84570996 0x156452884d00aa)) (q (w 0x19e421a849f08cd 0x213424f8bfc87ff 0x1544f38e97114a 0x279c07588a5109a) (w 0x156452884d00aa 0xbc2e58af70411 0x21ac07e8165114a 0x82602a885d0df6)))) (q (q (q (w 0x82422ac9271021 0x15442e86fb10d6 0x128c22a886a8413 0x15442e884d0412) (w 0x375c58b4455914a 0x73c10244578536 0xbec07387a312d2 0x115c16082c5106a)) (q (w 0x59458e80110ff2 0x1a8434f802f0cf2 0x82407e84a310d6 0x15442e88a5109a) (w 0x29645f7405588aa 0x3c2898a848413 0x4fc0a2813c88ab 0x19d2045c4f70116))) (q (q (w 0x694665413d834a 0x12ca0a2c5571892 0x1bcc02a44578a56 0x119649d883e88bf) (w 0x190e169864305ad 0x1c62c1860d00e1 0x42378c3051119 0x14a405348359542)) (q (w 0x10dc177487b86fe 0x229631b80b285df 0x3a9249dca39047d 0x406148888d0202) (w 0x1ffa4b4c32308bd 0x1ffa4c1c91309aa 0xcb40ac49bf86a6 0x27a47b841598126))))) (q (q (q (q (w 0x38c08e81591556 0x4d40418aaa865b 0xb8c22f413582b2 0x2a165ab83ba9473) (w 0x2a864dc8e690689 0x18aa560c9730ffd 0x25f4538462b801e 0xdb41a287ad0f52)) (q (w 0x10dc77c859e95c3 0x2c4623584690cda 0x11cc317898b000d 0x4a42e383a50b42) (w 0x1eb43c68349068a 0x213a094caf70d16 0xfec6c58b1792be 0x10943368435116e))) (q (q (w 0xe3c1b6812915aa 0x2b543368e168253 0xfee0948af70d16 0x4a41fd83491c2d) (w 0x4a61c78af70d16 0xda41ed8a3f1ded 0x2fbc2348b110cda 0x1efc00480ed02d2)) (q (w 0x200c42780fd00e6 0x171c345812915ee 0x28e47aa438f8cf6 0x171c1c783fb95ee) (w 0x332a1c7c12917fa 0x19ec351846b0576 0x20b2588c5570d16 0x8fa58ec61d1dce)))) (q (q (q (w 0x2c7215dc4690576 0xe3c79a8b11086e 0xaea1c7c1290b8e 0x3d5215dca5f1dce) (w 0x10dc15d8b1712be 0xdb409483850706 0xaee57b8425071e 0xfec4018d0d109d)) (q (w 0xe3c1c28af70b8e 0xaec23580d10252 0x2c442d043fb8cf6 0xaec1fd85570b86) (w 0x1a2c094838f00ba 0xaee1c285a28253 0xe3e4e082ff1509 0x2b54077856b1a05))) (q (q (w 0x4437d812887f7 0x15ae7aa884e8253 0x1f5c11482b30979 0x187c317898b1876) (w 0x161c2ab85c70cf6 0x14f427f80a68567 0x15ac0038b4b06fe 0x171c57b816505c6)) (q (w 0x32ba25ec6f300aa 0x25041f9821907ba 0x25521eec61d0b3e 0x19b41638bef0076) (w 0x244c17d83dd0cde 0x132c25e8f051aca 0x1a2c2e38af70df6 0xf7633d86f300aa))))))))) (q (q (q (q (q (q (q (q (w 0xa7421c8c171851 0x36544a087ad0442 0x200c5d58d650c3a 0x12f62ab85c70d16) (w 0x12f4624861d0565 0x171c37986a307ba 0x1bec57b867b0d16 0x13e407684e709ee)) (q (w 0x2012094c0110252 0x5b2159c85f000e 0x15bc24943dd883a 0x6b41b1823e883b) (w 0x23fc66e86e4897b 0xc8c1c380f50adf 0x142c72f495582ca 0x2fdc74283b506ea))) (q (q (w 0x218c4018d0d142a 0x1a9c171885f107e 0xed600887fb0ad6 0x234a20ecf270839) (w 0x26cc20e4a8587e2 0x200c5fb835309fe 0x10763458f05107e 0x14f44d9c50916f5)) (q (w 0x2c4626a81fd11fe 0x1ffc4078d3102ca 0xacc20e80071012 0x1bec09483b508e6) (w 0x15457b85c70dee 0x12ca1dac0110de6 0x18bc61d817b035a 0x107627f867b1892)))) (q (q (q (w 0x3cc0a480730f7d 0x18ec31e819f0062 0x12f42bc823f1986 0x32c2ab84b3035a) (w 0x107440187e109fe 0x2bdc34585c70df6 0x2fdc78241498cf6 0x52437980550dee)) (q (w 0x31243068db2883b 0x1bcc02a8149083a 0x107630687548293 0x1fec37980551892) (w 0x4a400883b50292 0x158c220463d8dee 0x20fc50a836d1e6a 0x5241d2863d109e))) (q (q (w 0x1bec35183b50aae 0x19ec34581290b8e 0x52673081298022 0xe962e185571275) (w 0x33b42fe81211ac9 0x1214132826702ba 0x16844a08a45091a 0x170c2ab868b1e6a)) (q (w 0x4a425080110f62 0x1ecc3aa8054876b 0x155c78283b50c1a 0x30fa0a4c1490dee) (w 0xd24074807f1052 0x19b424d86a1020a 0x1a2c2d1859f0cde 0x2acc2e381290cf6))))) (q (q (q (q (w 0x13fc3068ead0022 0xd4c3538bf71ba6 0x1efc0af80770b7a 0x217c782880302c2) (w 0xed622f81290942 0x2b145c88b4f1ab5 0x11061918b411b22 0x1bcc02a86a71a2a)) (q (w 0x217c4318803076a 0xed678281290942 0x1efc0fd80d11da1 0x35ec481820b0cde) (w 0x23ac44f87ad039e 0xcfc19d827105f6 0x68c4a541fb8646 0x2acc14589030f5a))) (q (q (w 0x1540fd81610f7e 0x171c1da82d90de6 0x4a425080110cf6 0x4a4250883f0dee) (w 0x129409441498292 0x6e467441498292 0x52637d814883f7 0x31ca1dac6fb107d)) (q (w 0xb5c0c382970376 0x1554590418785a6 0x61a242c6510532 0x1dc07e85830b7a) (w 0x1f41f98a4a830f 0x3cd46ca89411146 0x61c42f85571756 0x1d543068c9d02be)))) (q (q (q (w 0xc8c28680730f7e 0x1dc379805517ee 0x3f4008868b1006 0x128c2e3849f109e) (w 0x32da0c3c1290292 0x15740d28e8105da 0x4f62ab8587027a 0x1f84176c9e90021)) (q (w 0x128609481490946 0x3bc3d68a991b29 0x2b3425088ed1cb6 0xb6437980550d4e) (w 0x4a40a484a30b8e 0x155634580110cf6 0xebc1f982450c89 0x5dc140861f18fa))) (q (q (w 0x19bc07682c30942 0x61c16c813d0aaa 0x4433d868b0d82 0x128c2e3849f0fc2) (w 0x3c1209ec1290292 0x28e209ec13d0dee 0x52609e81290d3e 0x10dc14d82f50335)) (q (w 0x187c58e89e90452 0x155c2c38c490b2e 0x1a2c24f87dd1eaa 0x4f409480110cf6) (w 0x282408b41878b8e 0x22d40af80d102d2 0x20b44f482f50276 0xa6c4d780cb002a)))))) (q (q (q (q (q (w 0x442c382290cf6 0x4a42528c490c3e 0x155c345813d0a62 0x4ec3348a648277) (w 0x5240c3829b13d2 0x187c00885870452 0x1dfa09dc13d1892 0x120c246834505ea)) (q (w 0x26bc25e813b181e 0x19ec34582290536 0x442c385570b8e 0x5240c384a50196) (w 0x312430f85310252 0xd9c11f413b827a 0x4ec006817b1eca 0x61c2e380110cf6))) (q (q (w 0xc8c588413b8292 0x202440787ff02ca 0x4409d8007100a 0x1bdc0a48187027a) (w 0x2acc1a4413b88be 0x35c42478051094a 0x5dc566861f18b6 0x4a410c821f039a)) (q (w 0xb6434586f70a62 0x4f409d85cb0022 0xd240e782ba8293 0x27da0bbc5cb180e) (w 0x22fc5ac4187839e 0x444565811701ea 0x1e74554878b03fa 0x5dc31b81870f22)))) (q (q (q (w 0x3b407480e3094a 0x19ec0a4873101a2 0xb6437b85310252 0x1bcc02a81650022) (w 0x52609e813b0b96 0x4409e867b0289 0x4ec0a481458b96 0x38c0bb84a48277)) (q (w 0x4a400880ed01d2 0x5da0a4c13d0a62 0x123c0d184a51566 0x19bc0c08a6f1402) (w 0x4a433d8c070292 0x1bdc2e5813d0a62 0x5160a2801105b2 0x3a4071818716f1))) (q (q (w 0x3a6414d82f301a2 0x187c31b826b0e62 0x4ec33d86f3028a 0x172c345801105b2) (w 0x4f2071c13d02ca 0x10ec252414582ca 0x543154149886e 0x1520c0c43f02ef)) (q (w 0x1ffa0c3c6f3083a 0xacc404849f1622 0x61c62480070ad6 0xc6c29881290022) (w 0x15409d80e3028a 0x30a20a2c13d0de6 0xbcc4d783c30302 0x183413589550536))))) (q (q (q (q (w 0x32c2ab8c491096 0x221c42d8007093e 0x4433d868b101e 0x154071813b0252) (w 0x1bdc0a2813d0de6 0x1c2838cf0800f 0x4ec18d86f300aa 0x93448b4007827a)) (q (w 0x76c3e240e39ab2 0x245c08b830312ce 0xc8c48c833b05fa 0x1b92094c29102ca) (w 0x2d643b289dd0c2a 0x4f65528e828277 0x10fa0a2c7c512c5 0x3243eb4181853e))) (q (q (w 0x32c652879d0c5e 0x1fd42ab8bc71892 0x1c15182db0dee 0x1a2c24f85c70d46) (w 0x21ec52c40c98cf2 0x61e21a849f0cf2 0x2fbc0728bb30f39 0x10d424f86790dee)) (q (w 0xb6a064c0c9030e 0x15ba0cdc0070546 0xf0c37380550646 0x19dc3458181053e) (w 0x594624860d0aae 0x1e745668cff016a 0x1a2c636819b1af6 0x1bdc42588870fea)))) (q (q (q (w 0x297c2e185570cee 0xd1c652819a816b 0x1bdc3fa80b5087a 0x66c52f40b594be) (w 0x6040d38cca8303 0x155c2e18c49016a 0xc0c09d40b58cee 0x22ac47f84d305fa)) (q (w 0x4ee191813d1336 0x374443829113ca 0x4f600e86f7000e 0x59422e80dd0275) (w 0x115c02a413b8522 0x1bdc44387f50276 0x1bdc43a813d000e 0x2d637b884b016a))) (q (q (w 0x221c43a813b13c9 0x1bdc42580070dee 0x167424d413b8192 0x18c40a485231e66) (w 0xe942bc83671aee 0x203c4e58183047e 0x187444e8ddd01e6 0x1bdc42585310d16)) (q (w 0x155c33b80b5000e 0x4ec0b28c490b86 0x178400340b58192 0x2d605a80c992d2) (w 0x127c0c3891513b5 0x20fa09dc6a70cf2 0x1f8402a813b115a 0x1bdc7828007060a))))))) (q (q (q (q (q (q (w 0xc140f8885e8277 0x4f637b8f05000e 0x20fc24f818708ad 0x1bec3f0813b027a) (w 0xd0a09ece7f0277 0xffc54882db194a 0x20fc24f81871486 0x15448984cb1326)) (q (w 0xa8c3f08305027a 0x19dc00386f71e0a 0x2d437d813b0b86 0x4ee1828c80816b) (w 0x32442d413d82ca 0x2d437d884f0dee 0x3260698110816b 0x6ec4ee8f111a19))) (q (q (w 0x52614880fd05aa 0x6061848e390d99 0x5261488ecd0291 0x3b344868f1113b9) (w 0x3a4c00341878522 0x1e37980b500aa 0x1c0202ac2d90021 0x40c24a40b58696)) (q (w 0x60c4c8419b887a 0x8fe18e8bd4843f 0x9163da8a091d51 0x9ae21d85231d7d) (w 0x1ffa14fca090229 0xace1b980fd0e72 0x4215dc7130f69 0x178c07f42d99736)))) (q (q (q (w 0x3fe07e8f2d022a 0x2d1a16dc6570fb5 0x2d2a179c1c5038e 0x280a17ac8e70786) (w 0x374327864d0ac2 0x45c6da8110874b 0x37ea20ec80916b2 0x4221bcb7f0196)) (q (w 0x2bcc4b380f91b7a 0x245c5628b4509ca 0x1a5440482df1a62 0x1f221ec1650db6) (w 0x310221fc0b117da 0x20c4cb80a900a2 0x19440040a98182 0x13545b0445f8ffe))) (q (q (w 0x103449a8ae31b32 0x2b1c1cd80670812 0x120e1a98df9134e 0x123e20485330d11) (w 0x128671788ef0f19 0x133c1d687470fc5 0xc444f4880f0022 0x101c204843f0126)) (q (w 0x2843e788090a7e 0x93c13882fb02d2 0x1396297880a897b 0x12bc51a8be10ec6) (w 0x155620f80b28a5f 0x20444fa8cb91695 0xe84030852f0a12 0x3ba413884bd0a66))))) (q (q (q (q (w 0x5a425082fb0682 0x132c12281651012 0xdfc239836d1c9a 0x1e32250c443070a) (w 0x12f64a68ab30c0a 0x361225fc67d097d 0x19c25f834b179a 0x4406e811700de)) (q (w 0x25342ab8b4b097a 0x120c26a8805101e 0xdfc1c284a10ffe 0xdb472681651012) (w 0x56a250c007101a 0x14402d80b10fce 0xff421f405b8122 0x9c402d88b707e6))) (q (q (w 0x5942f089790636 0xd2c3d7847a80b7 0x3b45688469084a 0x5a402d80110d0e) (w 0x12a40328d190ffe 0x14c426584a11002 0xdb4003880d048a 0x45c01480e087e7)) (q (w 0x35f438a88bf073e 0x1cb45ff40e19a36 0x360c1fec26306c2 0x10d43c6851300fe) (w 0x20041bf83851566 0x1ffc34380ed01c2 0x1504206853d1012 0x9140b4816507e6)))) (q (q (q (w 0x2c1a070c01106da 0x6b40748c2313d2 0x200440284b300fe 0x110c03284830956) (w 0x1f3c404801101c2 0x13fc2a084070a62 0x5a40b283f30a7a 0xdb4003880d048a)) (q (w 0x10fe06e8f3e81c3 0x144c03f83fd16d9 0x2cc413643fd82d2 0x1e3403e81271496) (w 0x243a093c1690f9e 0x19fc17d880f01f6 0x49c28983fd1c5e 0x5a4203837f070a))) (q (q (w 0x200402d8d18824f 0x49c07582b480b7 0x10fc3ff805b070a 0x914404816901c2) (w 0x1034204853d06da 0x20340b283f30a82 0x3884408405b800e 0x123410c815b087a)) (q (w 0x13e40b488f71c62 0xbd2070c7cf086a 0x24343c682fd0702 0x34407580e51712) (w 0x20243f2801101c2 0x16c34a80c102ca 0x20044a6836d048a 0x28d45df841c824f)))))) (q (q (q (q (q (w 0x49c3ff8bcf075a 0x49e27f81651012 0x36ea136c0651a31 0x243452a806f05fa) (w 0x34408b81111712 0x20243f280e10022 0x201c34a80c102ca 0x203c1b6824500b6)) (q (w 0x2a2070c26d1002 0x38842a8834b047a 0x20440ad8b551c36 0x316420e80f3024e) (w 0x9b406087cf0222 0x29545e7824502d2 0x19f402d880702ca 0x3843ff8483100a))) (q (q (w 0x203c404836d09fe 0x8f63778810824f 0x36c06a899516b2 0x1ffc0b28bcf024e) (w 0x203c40484ff01c2 0x2f02070c165012e 0x152c5a5831b07f2 0x2ac1388b31010a)) (q (w 0x1840b4894d0162 0x91402d80c10f9e 0x9b4400880f06da 0x594070853f080e) (w 0x1ffc33f8b6c8157 0x45c1a580d10896 0x14f426580ab073e 0x203c136880101c2)))) (q (q (q (w 0xd72055c16506da 0x1cdc386874d16d6 0x14f456584cf075a 0x1e6c5b58df481c3) (w 0x239c39f8995077e 0x14cc59f8c571916 0x102401480b701c2 0xe8408b81150c7e)) (q (w 0x3860b28a55073e 0xefc3cd80030be9 0x239c39f88bf096a 0x315c6458409081a) (w 0x42c0b28541167e 0xc6c2f08010824f 0x12a4246815b16e2 0x1ffc1a5846902d2))) (q (q (w 0x132c29984d50736 0x30429880d1024e 0x59452a82450d2a 0x16c40380ab01c2) (w 0x49e27f880906da 0x388419f82710151 0x10740ad88110636 0x3043e78e4d02d2)) (q (w 0x13fc1b6824500b6 0x594093811101e6 0x9b45528c8a84db 0x59452a81270222) (w 0x201c05580e100de 0x49e404836d00b6 0xd042a583071c1d 0x1d8c0b480b104e2))))) (q (q (q (q (w 0x355426784070812 0x184093853d0a7e 0x202412280ab01c2 0x304403816506da) (w 0x1c406405b80b6 0x38ac47c40ab900e 0x23c400840e1860a 0x9160768010824f)) (q (w 0x2edc5a5426d860a 0x344572880e856b 0x127c33c84351906 0x1bcc40883051306) (w 0x140c4d942f5901e 0x20243ff84d50a7a 0x3b464143f382ca 0x20441e183f3086a))) (q (q (w 0xfce008867b0de6 0x244c18382ff1b41 0x34c420ec4d50d4e 0x1ffc26a853d0a06) (w 0xbd40b283f3093e 0x201c40786f31022 0x27f217ac3c3000e 0x204408a806119b6)) (q (w 0x443e780fd051a 0x24cc3da808502ca 0x20040b2853f080e 0xfcc3798a2c87e7) (w 0x16bc40243f385ea 0x11bc299835f0742 0x1d9421286cf117e 0x25bc53484811eea)))) (q (q (q (w 0x34741b983c31012 0x108c45f82b08897 0xf0c40483ad0eca 0x225c20484768847) (w 0xc1433c844b0846 0x201c68e84f702ca 0x108e0b28c55000e 0x1ed404281691ded)) (q (w 0x35f429f8407014a 0x3dc1e18809117e 0xc140b2834100c2 0x3943c68111022e) (w 0x59421180d101d6 0xbd4400880f07e6 0x3541bc847e81ef 0x3f42278c5501b6))) (q (q (w 0x201c1e1880902ca 0x203c26a8427000e 0xbd440080f70ffe 0xbd6463880081ef) (w 0x2d2a1bcc305123d 0x31121f9cc7b0a46 0xe046224423820a 0x26045a585290926)) (q (w 0x203c4ec80110846 0x1fda211c68d01ee 0xfce21a868d07e6 0x414623813b0021) (w 0x4209dc16507e6 0x32442658c47123e 0x3443e7852b0d56 0x3dc09d881104da)))))))) (q (q (q (q (q (q (w 0x4ee40784230ffe 0xc7c5c482a11a25 0x204412285e10b32 0x200417a87ff0de6) (w 0x5940688007100e 0x48409682b484db 0x31140b4809102aa 0x4b40488260825b)) (q (w 0x27543e78c4502d2 0x135476887b501e6 0x4ec24f80d10ffe 0x287440780f704da) (w 0x127c3ff84d502ca 0x444407826d0276 0x1072096c16501a2 0x201c4088d3111fe))) (q (q (w 0x2f3c40786f3000e 0x33a09dc7ff02ca 0x2d2a067c3b90a42 0x9b625d82618a52) (w 0xc401a8bf3053d 0x32fc07981030f1a 0x1c13687f71922 0x1fcc4f380f702ca)) (q (w 0x4207bc12d0276 0x133c29e4103853a 0x20445168bf6825b 0x4ee40780f70de6) (w 0x3c2076c0ed141d 0x3c627789b91cd2 0x211214ec6830985 0x210215ac88704f6)))) (q (q (q (w 0x160c2e08831137a 0x18340dc85a305eb 0x236466b864d06da 0x3bca18fc47d0902) (w 0x38aa1f9c3730b66 0x8e41a088f9045a 0x1bd441f441d8606 0x108e426841d02ca)) (q (w 0x213421186ef1095 0xc4e18980108847 0x420d4c1a90021 0xb04008419d833a) (w 0xb1616280108583 0x42164c2c90021 0xb1c00842c38586 0xafe15f8010858f))) (q (q (w 0x42074c0e90021 0x3bc00840e781ce 0x112e33d801081df 0x4223bc6810021) (w 0x1a14008447b8d0e 0x68e0d180108907 0x4214dc29b0021 0xc3c008430d861a)) (q (w 0x6960d28010861f 0x420d5c1ab0021 0xa8c16e41ad835a 0x6be15181ae85bb) (w 0x420dac2a30369 0xa8c4ea4315862a 0x12ee50080108943 0x4225eca770021))))) (q (q (q (q (w 0x2acc00844bf94de 0x14be5b880108987 0x422aecb070021 0x169c008456195de) (w 0x15ae4db80108ac7 0x422b7cc2d0021 0x2b540084597988a 0x167662980108b33)) (q (w 0x422d3ccdb0021 0x2cbc008417582ea 0x171e1518caa8b87 0x422e5c8e90021) (w 0x238400846059556 0x18ae68780108c2b 0x380a318caf30021 0x2c9c008463d8546))) (q (q (w 0x1a065fa80108cf7 0x42342cf4b0021 0x365c008468797b2 0x1a2e5c980108d13) (w 0x4234fc6c50021 0x2ed400841238246 0x182630480108d43 0x42320c6410021)) (q (w 0x2af400846a399da 0x1b9e39980108d8b 0x4232dc65b0021 0x233400846758cea) (w 0x1c5655480108e03 0x422c3c5870021 0xcb40084731960a 0x4d609a8010865b)))) (q (q (q (w 0x421fdc3fb0021 0x3b4008473395a2 0x3b615180f08023 0x3c61ad890119cd) (w 0x8e011802113f5 0xa8e42480071085 0x1a9c3708a851141 0x33ec62783a086b7)) (q (w 0x1d3662c88d28e8f 0x214a156c0d90559 0x19ca3aac2a30f9a 0x181235dc6bb0536) (w 0xb1a3bfc2ed149a 0x15f23d7c29b061a 0x1a4459a47b1897e 0x1f6e17f895a8f67))) (q (q (w 0x4d609a815905d9 0x1a61dd80690e15 0x17d20acc1831649 0x1e543eec70b1bf2) (w 0x295c384873d077e 0x16340e382971666 0x2a4c30882d705a6 0x1f8e2d988a1158a)) (q (w 0x1f6c39e879b0fb9 0x234c07d83bf05fe 0x3b4420947dd9666 0x17d41ab83a30176) (w 0x22fc28783a7077e 0x1db43ca87890e16 0x1c2410b873d13ba 0x1f742c68919052e)))))) (q (q (q (q (w 0xfcc2d987e301f2 0x2cb454986110c1e 0x85e4508ac50d4e 0xc8c0ea8531108a) (w 0x36bc07d8f5c8edb 0x26f455247dd9226 0x17d42a982170fc6 0x1e6c28783a7077e)) (q (w 0xbfc3ed89dd0f1e 0x184459687dd060a 0x1a9c54988a10c1e 0xc8c2398531108a) (w 0x38540dc8534842f 0x34743d084748a6b 0x29a4567812b06e6 0x9e2095c0fd0476))) (q (q (w 0x4ac421853506da 0x2114483884d190a 0x25bc79688bb0ffe 0x4ae07e81150bc6) (w 0xc14069842300c5 0xe4c68d4063908a 0x212c031812b1642 0x178c42682150dde)) (q (w 0x22ec08a8f2d120e 0x18e0b2883d01fa 0x193442182f505c5 0x3f466b847d0382) (w 0x18e031883d0a0e 0x46e66b811b0901 0x17e0e0805f1ad5 0x179426583c9131d)))) (w 0x101c27f850b0a9e 0x257 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2109625644956748708408587375001619),(3,2040039),(7,119860593524869),(8,66498779175495411220709428),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(17,382835106726879237),(18,360305563516649477),(23,139649050722388),(25,262474119147012591107388571688),(27,163847),(28,73753035317191154599231637),(30,1382790499314526388742070898432938070023749638),(41,218255205777426),(42,136901614182452),(43,69825498259473),(45,7342560812601233383464),(47,4685941425714160279574),(49,963886877013450836),(50,66527433515093),(52,8214638364201466370806798356725764),(53,91880170278820815613009925),(56,4990047236500344108470494095163436),(57,2751643665),(64,67103352950395508716527657),(69,7859236318339858276500),(75,262151),(77,8191286718314249896071),(79,8523726907),(83,1121518367436087494),(84,8486398587000874860689),(85,92367030632488),(86,77078245444445487419154622),(90,8560320643240007475220),(92,4685936918816468164630),(93,17614380569795091068424546575303483398),(94,155037179535383),(95,123703179010133),(96,15436669071),(97,459414994304696340),(99,57181517570055),(100,29139205799955),(101,127008962699471),(103,9408947489558740271319),(107,1787975784867209222),(112,68726724927524),(113,314467599062801946743958192132),(115,117107988783156),(116,10000310324),(118,1013431426018877493),(119,117107988668468),(120,454910295165534213),(123,9298280527665604337704),(125,68725852823612),(127,1012754941934184457437209493536),(128,262469584678925240280568446980),(129,12013690932),(140,14462814863972964352041),(141,8560329651540451844118),(145,972894630654926900),(147,123709488275508),(148,38387305941928594584535046),(149,2509127865386850885490231779321352572614852624),(150,563003286044237856),(151,46730720731144),(152,7674638256168252833927),(154,631416521395998292612352188468),(157,1135044006570106920),(158,69827377766453),(160,53332153065504),(161,66523675041828),(162,2576128493781839105661245761847302),(163,1004423675800354956),(164,4612163447820537733161),(166,8228184702363708260488),(167,563003285574426692),(172,743151120033816644),(182,8302034753247350751377),(184,32040260732335680246677510),(185,69825901371479),(186,55615199933282455848132660),(187,981900731069595794),(188,74357129229057803178983462),(192,563017027187785773),(195,37782842842948655171092521),(198,6510272591),(201,3984965149814423920645),(203,10773132750418941878276),(204,10773348923201055662084),(205,1108007568621101203),(206,95119098552372),(207,14228693133),(209,92919806599220),(210,125905424130100),(212,95118829854772),(213,125905692565556),(214,125905155432500),(215,774711505958502453),(216,1139529467276443844),(217,1026915284316102788),(218,1026913085091250229),(219,97926828761958441661038596),(222,262474420308376188456381071364),(225,468430988847120391),(228,572015433638223912),(232,9076838540037728886919),(233,13540410107939457957927),(236,136905774579753),(238,6493974569610130817159),(243,468429890140889129),(244,47833453936662),(245,722988418740655753939327975428),(246,8781695140107338227888),(247,5839044670),(248,55531041947701),(251,8388976657),(252,9076811514592278274198),(253,1148545463832068135),(254,68726255427661),(256,98531291680774055686422596),(260,73752887684684622807548052),(263,1010196854899852879406389887020),(265,1026938368556703785),(266,3959685142),(267,557138005263216923155870048340),(269,55531511914501),(270,3837377684775725506565),(271,604184865318429890645330722853),(273,8302025743299115614368),(275,495453140528382039),(276,102266259734690),(284,7315234848),(285,53332421566486),(286,139099496235048),(287,213862125658156),(290,14295408692),(291,138554371768461),(297,262474420308416722501153996804),(298,572014334193319983),(300,3557064724),(302,218256615145495),(303,631425288912419899384035377314),(304,8228229759804418359336),(305,8449599695888791535749),(309,1126020867820282043),(310,8228243270603300470824),(317,139102516093015),(326,8523620439),(330,3557064723),(333,12550823988),(334,8523427206229543993549),(335,92368640671766),(336,314474553005990655443782287404),(337,116556286443604),(342,29140413915141),(344,29139205685253),(345,954855486892204072),(346,558512881428783188),(347,609133602644441471966393999392),(348,8449613206687674122437),(349,6198754584293865455656),(350,10133774368),(351,846777896022474804),(352,9002857885867223318580),(353,9002857885867223187508),(354,9002839868169239298100),(355,9002857882567748780084),(356,101166680678452),(357,4686036002952515338244),(364,959382182504931380),(365,1130524467044843668),(366,16644513845),(369,1044962115666583639),(370,4094124054),(372,499956189325934614),(374,103915527094324),(375,1098998720098902164),(376,216057591799814),(377,32040334631904714414153749),(379,4026867729),(380,68727664648261),(389,37480611392548597437677612),(390,12685107252),(391,139100906020916),(392,139100905914530),(393,12684992564),(394,16980090932),(395,38085258972476226283339822),(396,68726725238869),(399,571992375904181643271247044630),(403,4685950433464244674601),(406,77077212084472447358869556),(407,1126035163149123747),(414,9372080965826292457557),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,567510734566326359),(429,314474552821491685660534865982),(433,1031444175261311109),(435,116561924366468),(436,125358017388676),(437,125358554259588),(444,68725651185684),(445,56631157776391),(451,2751725590),(452,126457663250566),(455,2535563675180585130640901398667282),(460,138546787311701),(466,55531981676597),(469,1148555359436914863),(470,1837526928123871308),(472,923326993851793540),(473,3910989000341715157014),(474,136903425523796),(475,932334193106534532),(477,32038674240281149647765508),(478,986377388634980484),(479,68726725271643),(480,119860593524899),(490,9003056068993060839629),(492,1139535514053419196),(494,8302034753247350726801),(496,71334445664062866655125668),(497,9335043405928150999180),(505,69827109380183),(506,139104663568484),(509,73752592536779441709293620),(510,73752408055824055025148037),(511,1121517267924459716),(512,563003285440143392),(513,9408807865323961450646),(523,137453853434069),(526,68723033874464),(536,382851052866904087),(537,14351972260597132320786),(539,968387730613411945),(542,76472417160275260076728360),(543,32039928803546090067894304),(544,38388006936211196383404064),(547,4501446957881608257557),(549,16712114228),(554,8043753310768690528389),(555,9408879927867479441540),(556,69826371182633),(557,34088954470432),(558,3557031941),(559,7896161319035788394536),(560,92368640589844),(561,224855832272902),(562,1139533865390080096),(564,990910679573102740),(568,9261364524272049627284),(571,16980549684),(572,609136625549358371544742027314),(573,16443416628),(577,16443547700),(578,3210111799784886149124),(579,11207614486),(580,8523409190731657134287),(581,38084963802053049397657676),(583,2576168109073645569107383363969100),(585,999917878962077846),(588,262474420308403212803259949060),(592,6198669009303070220328),(600,32947139744644019507281964),(601,8523395679932774629508),(604,77078245480472634096861318),(605,9002839868169843277876),(606,8449437545956878884916),(607,1022418281489924148),(608,5111721884058794669231065699352716),(609,14429610036),(610,9076838540038198648975),(612,62871005538427247334113413),(622,37480611550193828399530060),(623,125355265302633),(626,122106193817080500637368352),(629,8302030245798761267240),(634,6509740049),(638,1010196854899893411803036221484),(648,1139536064345866327),(649,121510330744965),(651,137454054760658),(654,1117016417612955768),(655,572025878663061551),(659,9408956492909435781240),(663,990910129817288756),(673,122408203811973330150506500),(674,20771337627079353279534304513220460548),(676,68726724976693),(677,6510067760),(678,68725584339012),(682,7563957791725995524232),(684,15436906723),(686,9150431829659867054132),(688,68916889244808477129572404),(689,1026939476591665204),(691,3984965149814423953453),(693,7859141735599918301236),(695,569517405508717460693048934452),(697,34088149164064),(701,1062977070777794724),(704,68725651234869),(707,127008962355252),(715,756686660007526440),(716,8117540287063797047348),(717,1076485112491466790),(718,1031425481684066356),(721,1071984270166769830),(723,1148515222631358516),(728,463926291520200745),(737,7859209280796557885492),(739,1008859098793811989),(741,9408839381174766108724),(746,468430990658830343),(747,1787940598146211846),(750,66527634972742),(752,68725986803765),(753,5838544903),(754,32040076400018327283007504),(755,14811038588914363713847305),(761,69823015378970),(762,1639370194458083372),(763,1639378441399271468),(764,5838807047),(770,1148513574035144756),(772,8449626711987856973876),(773,1135037413527748780),(778,1112492474402766900),(779,1648378493358686254),(780,1648386740299874350),(788,127008962273404),(789,74659729681894428019818548),(790,1148555360443424943),(792,139102516609076),(794,42374132388109497791028127430919815206),(798,626467786025566774629265080373),(799,468427692728123400),(800,1044961022799355956),(801,3910988990995329368068),(813,950360687451996212),(814,3837377684776531107872),(826,574473397238435683150463270964),(829,604183656060510370531932110900),(832,8560320691626237272116),(834,4361203381411245748106015319760948),(835,117110337724468),(836,8117535725182939602996),(837,604183654732187160241427742772),(843,12684083248),(844,8389042212),(845,8523161617),(846,46733808074805),(847,1139548706783264820),(848,8117553797861739757620),(849,71939794170730649237487668),(853,9187478468785342161058),(856,1837537925454864445),(857,1148557007630540963),(858,1139536064412590180),(861,77078097897519442973646900),(863,628949711360505988119847649435),(866,1130504672546816052),(872,66526292647977),(874,2109620692289528204230353808859140),(875,5838807072),(883,1139528917520515124),(884,55528894382125),(888,68723637919785),(895,213856219611140),(896,9002970478055991173172),(897,216055242866692),(898,981902380337037398),(899,56630687858729),(900,1751958533056086060),(901,222652312633348),(902,224851335888900),(903,846779545021481100),(904,3350799),(905,57181114761233),(906,954845043612090420),(907,139099160354837),(908,21104029996758301994595533224288026670),(909,3186971),(910,1044962115666501694),(911,3350811),(913,3219749),(914,3252517),(916,3350821),(917,3186983),(918,986405427121127564),(919,3252519),(920,455599717226260582550557196340),(921,9003002018649834405940),(922,1769972931565568044),(923,1751958535203831884),(924,47834460635158),(925,1769972933713313868),(926,1819512527466643500),(927,1842030525603495980),(931,572025879132758024),(932,56631627399209),(933,1139534415213011140),(934,262472306053440099686055247892),(935,3252549),(936,3318085),(938,9335088446873300566118),(940,3252551),(941,3285319),(942,69825900912662),(943,30830781623002576042762246),(944,1806001730732277836),(945,1824016129241759820),(946,1783483732595425356),(947,14647120165776485146642),(948,66525151658025),(949,15052948535398095282194),(950,4564067098480084761353974413164596),(952,3318097),(954,119688268305295010932834372),(955,3099363781346339233798),(956,123709488275664),(957,1002769818758124531896023425045),(958,32040076413534074370113612),(959,631415917375819353564583698484),(960,3318111),(962,74357719601440902302318798),(965,80273342496875),(966,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(972,1139528367697362984),(974,1134987379439861884),(976,2555858464789203375760238098890770),(977,1143994578694602878),(979,609136020865056176677292982406),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,1098981124422664244),(984,604184865318294815094921658420),(985,9408839394920943370390),(987,986405429000274068),(988,1062976521022120100),(994,262474118076930293647676858374),(998,16979255381),(1000,9999556640),(1001,12684369982),(1002,3837377668281373466660),(1003,71335183677961896652873934),(1005,1842040974185308206),(1006,314474552821491688409179734076),(1007,936843840987472014),(1009,314474553374939051013309825046),(1013,6014201575164118212649),(1014,1139534415213011077),(1015,6510051376),(1017,1121517267924459668),(1019,1121518367436087446),(1021,138552828133500),(1022,563005483322351657),(1029,1819524075560099884),(1033,563017029805056045),(1034,887265758219247657),(1035,631423777755140872551546732710),(1036,1148538315999994006),(1037,32040260898990309553471508),(1038,2535563669437486587763303213531156),(1039,9371959417022582866041),(1040,563017029469773901),(1041,8486515701484524347494),(1042,8449599695888791928980),(1043,1139537163924217958),(1045,1117012568181407864),(1047,1139533865389334624),(1049,1144039658134085701),(1050,465521069196382937781298036788),(1051,1116972980930379896),(1052,1144039658134380649),(1053,1026937271394050132),(1059,11207688214),(1067,3837377684773577949189),(1074,554003234286264358),(1080,563003284902903825),(1090,279256165802909733),(1092,468430992672546863),(1094,34088887427113),(1098,32039854985043496782700550),(1100,1139548160517644476),(1101,1139548160517644349),(1102,46732801212438),(1104,69827377741886),(1106,8818480503926320889992),(1107,459414994304696352),(1108,1139547059529613432),(1109,46733271146546),(1110,5704745013),(1111,468430990793293846),(1112,56631157776406),(1113,5704736821),(1116,1071984270166614182),(1117,5838733332),(1118,572025878998401077),(1119,26642366473),(1120,51682885484566),(1121,136903425753172),(1122,4161183766),(1124,9408839395470833500310),(1125,1067469668241670228),(1127,495453140528439366),(1128,9408695258289840373905),(1129,32040076422541273759072332),(1130,468429892758446116),(1131,1139538264443338948),(1132,572017632124526614),(1133,8191075029339883053191),(1134,8523825246),(1135,1040449722765156487),(1137,14905541226987667136544),(1138,139104663568468),(1139,32039854985043497118449708),(1145,9371702662907501707304),(1146,314468808468245914488835981316),(1148,68727664902197),(1149,1135032458745421929),(1150,70126220951344472684806312),(1151,69825498669118),(1154,1148544913942167758),(1156,68725986992208),(1157,136903559987286),(1158,4026966036),(1160,4686022489958167199788),(1161,69827377725500),(1163,8523218976),(1164,8523235366),(1165,69827377725493),(1166,10000015401),(1167,563000534983155732),(1168,6308978775),(1169,4686036002956609306684),(1170,33551602663466231273193518),(1171,6510272553),(1172,563009331076177940),(1173,55531042127925),(1174,68916446482411162749247630),(1175,8523595814),(1176,9335151506615074267348),(1177,6510329873),(1178,32039670540121858879045636),(1179,477438192128532521),(1180,9002970490152766119957),(1182,69825297104934),(1183,130304812490874),(1184,74357719601440902301991080),(1185,4026966052),(1186,468430992672440327),(1187,55531511914578),(1188,563005485268770898),(1190,16980336855),(1191,4161183782),(1192,1139536614974103716),(1193,1035953269560516713),(1195,81919790981188),(1196,130300517498972),(1198,3984965149814021595204),(1199,5839142982),(1200,468430990793490473),(1201,8523259942),(1202,54431530385428),(1203,8523227183),(1205,572014334193483817),(1206,9076838533990616522902),(1207,53332153065494),(1208,68723637968928),(1209,68725987065941),(1210,936845489248256136),(1211,1148555905367113890),(1212,68723033899040),(1213,6308945990),(1214,69825498636358),(1215,12013527078),(1216,1108005919353659542),(1218,10133700616),(1219,1144040757645729833),(1220,55528894308390),(1221,1062977070777933987),(1222,4990007617582793113794749319684128),(1223,69827377856604),(1225,8389304373),(1226,218254266122244),(1228,1013431974700990606),(1229,55531511914516),(1230,95668787273862),(1231,6509723656),(1232,8302034753247350358161),(1233,604184865318429912086008791125),(1234,1148539963320828054),(1235,544991085953859592),(1236,31435797966661147397955637),(1237,37782843027612184959664169),(1238,901257829137542571259274493972),(1239,74357940935341591244529842),(1240,1026874047126208553),(1242,3557081110),(1244,123709890871429),(1245,9371972926716181389353),(1246,55531914207237),(1247,954855486757838888),(1248,57177826205734),(1249,55531511914549),(1250,16912310364),(1251,468430992672677956),(1252,50583239688245),(1253,5704687652),(1254,139654687867004),(1255,117108928127037),(1256,553977392339886100),(1257,959356339216982078),(1259,53332018872397),(1260,68725986992181),(1262,1783483730447679532),(1263,495453140528119846),(1264,68726725247027),(1265,4612172464368527114300),(1266,16711139452),(1267,1121514519011033236),(1269,257522056684557132460951076884),(1270,5839044646),(1271,68725651431484),(1272,563000536661000252),(1273,734156016614973540),(1274,17114554581),(1276,1139538264443338916),(1279,76473561164703735578198178),(1282,468430992605569092),(1283,89618654371945),(1284,11275468809),(1285,34088887181333),(1286,69825297104947),(1288,1139532215988371540),(1289,68726255165481),(1290,5839167558),(1291,81919790981202),(1292,1148553160883396798),(1293,4686022491057880162372),(1295,47833453740054),(1296,53332622442513),(1297,2751725588),(1298,8560320698775009263749),(1299,71939646587759314225987749),(1300,139648782286864),(1301,604181237950603217833564741682),(1302,9371909852130196578344),(1303,1148553160883421371),(1304,10847144909993683369990),(1305,9076811516241478590614),(1306,38085074455495893823635532),(1307,130300517253180),(1309,9003056068993060806820),(1310,139654687866976),(1311,9076843046387410083975),(1312,9002984003701568995476),(1313,1121523864994226360),(1315,314468809833471633321160417312),(1316,4058752127208035762198),(1317,936844940499099784),(1319,53332622934095),(1320,37782510945688110338900000),(1321,468429892288282644),(1322,468430990793367584),(1323,38387490413869084560539692),(1325,414377900465856583),(1326,9187586560124268249257),(1328,68725986926624),(1329,122604069830694),(1331,10773132750418941878293),(1333,1044961021390258340),(1334,1044962121573064870),(1336,127558852305022),(1337,1040457422433992870),(1338,1067410293070250052),(1340,495453140528439334),(1341,139103590449315),(1342,136354542370936),(1343,8301827554674377588872),(1344,8117414159882596286597),(1345,544992186539229222),(1347,9335151509363249086587),(1348,887266308109557768),(1349,8781650092566125265041),(1350,56630687997974),(1351,1139534415213011092),(1353,69827377872958),(1354,1135032458745126981),(1355,4949452701289053749914950640992326),(1357,563017030140936269),(1358,127558852010071),(1359,69825498677327),(1360,8302030241950000758918),(1361,382843355748802580),(1362,26642407428),(1363,495453140528414761),(1366,609136020532996765652402487430),(1367,11207688245),(1368,161085232160777),(1370,74357424381469331744276614),(1371,8412278300897062854697),(1372,1098981675520778292),(1373,1148555359436914878),(1375,15053020599039849799758),(1376,7822176160716235194408),(1377,9371972879434899955765),(1378,507923),(1379,53332421550148),(1380,572010485097603104),(1381,563003286044188704),(1385,97926828761958442332684358),(1387,1117015317564457080),(1388,7674638261117061832837),(1389,1004420928631717972),(1390,55531042111529),(1391,139103724937380),(1392,574474001959604417141375287428),(1393,32039928803546090068017158),(1394,8389042196),(1395,29139809861637),(1396,563003285440167968),(1397,56630687809577),(1398,14905203422929881440260),(1400,8389484636),(1402,68726054076475),(1404,722988418703555085364703068164),(1405,9408965508355497582782),(1406,468400752680050696),(1407,1117010915222388856),(1408,69827176046639),(1409,74357129228999522687541286),(1412,110016861820443818581393452),(1413,486445941139406933),(1414,4575283472122610548780),(1415,4575283472122811891761),(1417,262472003489934794403223273493),(1418,68726255476821),(1420,224853684822022),(1421,8412372896833289756741),(1423,8301823051074750234764),(1424,3099287203109908037636),(1425,68725651152941),(1426,468430992873914404),(1428,1026879545892315177),(1429,139654621560957),(1430,68727664525357),(1432,102266460979345),(1433,572025879132741702),(1435,3837386691975785865248),(1437,468430992672219143),(1438,11073396756),(1439,8389361723),(1440,69827377455136),(1441,572024229395554336),(1442,8523620412),(1444,37782953708079925550268453),(1445,981897982156013608),(1446,46731391803397),(1447,46731995906053),(1448,36574064813484140019458089),(1450,468430992672809039),(1451,468429889805295621),(1452,14610393321811267543116),(1453,1135029716073300092),(1454,486445941273698372),(1455,468429892825489444),(1457,32038674262801896899411984),(1458,4575283473772683313201),(1459,3837377684776262672452),(1460,8523702366),(1462,9003002018100078477460),(1463,3099287204209620992004),(1465,8523595835),(1466,468425493906563080),(1469,3911115114327367581728),(1470,1819512527466668073),(1471,126455112474729),(1472,8389091360),(1473,12684615777),(1474,108312969494662),(1475,37782769240639187515318308),(1476,29140078297108),(1477,468396903785209861),(1478,74961665957369359715844246),(1479,2535563673971069091792501285961772),(1480,2751725575),(1483,69825498570784),(1484,2535563671553401951530278143426606),(1486,544996034964398118),(1488,468429892288651341),(1489,9408947493956987895931),(1490,1144032512986611838),(1492,572024229395554366),(1494,7674638263316085088392),(1495,58830852235332),(1496,468412297619251205),(1499,932341890627543180),(1500,127008023109777),(1501,68725181653069),(1502,32947139744651717431099436),(1503,224855832305670),(1506,68725584339004),(1508,69822209974304),(1509,6912622639),(1510,468427692862636064),(1511,53332018831392),(1512,614092616688596178395094204566),(1513,57179973910569),(1515,9408947493957323702462),(1517,74357129229057803178737672),(1518,116004651442244),(1520,37480611536681379847323724),(1521,314468809981099630207420448812),(1522,50583642480708),(1523,140204376555640),(1524,56631627472937),(1525,999917878961684551),(1526,7674638256168252850309),(1527,73752887684684622807072900),(1528,55528894308372),(1529,113809185407112),(1531,8523849822),(1532,544992186538844167),(1533,108308875231240),(1536,604183655986736918782690312340),(1537,14942434715138039472204),(1540,136903559970902),(1541,121502544691217),(1544,34637233782792),(1545,4161232934),(1546,3984965149812410785837),(1547,1144052860663341242),(1549,136903425769556),(1550,69827377872990),(1551,8117490733720645304465),(1552,15089670863666976956420),(1553,936844940499099788),(1554,140204644991072),(1555,262474420308403212803259908100),(1557,68722496970784),(1560,9076811514592278274183),(1561,364824557313466377),(1562,53332488675413),(1563,468430992873742368),(1564,563007134804754509),(1565,1099008066954502308),(1566,52232909922372),(1569,9076770979996407218326),(1573,4575283472122610548773),(1574,28412966872743568478355460),(1575,69827377619015),(1576,468429893161099300),(1578,563003285842878496),(1579,68725651120160),(1580,52232909922324),(1582,126459139006569),(1583,1013422626436186257),(1584,9003002018649834406021),(1585,8449622213886928781460),(1586,56628405936150),(1587,463926291520102436),(1588,6509740052),(1589,6936754982421592703109),(1591,53881573187643),(1592,67076786634805),(1593,4095636594410358423596),(1594,6912548900),(1596,2147647505),(1597,9076770979996205965462),(1600,8523317280),(1602,3154378774),(1603,8707908164912011403409),(1604,572025877991931983),(1605,1783494178089844768),(1606,4464575992131244785671),(1607,999917878962151559),(1609,1135033558257049705),(1610,8560050449808729710601),(1611,70126146709430938404036629),(1612,6912925758),(1613,139103723774005),(1615,69827377766487),(1616,74357129229057803783684231),(1617,9298203975271857487959),(1620,40878588668249656953003796924999204996),(1622,8523235350),(1626,68723033915428),(1628,923334691372802184),(1629,1144038011215790096),(1630,9999712309),(1632,572014334193623081),(1633,9076798003793396162710),(1634,1652879341253935148),(1635,906210194384796718875747663942),(1638,9335178535360133562461),(1639,224855832395784),(1642,68723637919776),(1647,262474420013228281626552745988),(1648,15053020599040051159118),(1649,9408884439714182652111),(1650,477434893057040462),(1653,27448221728),(1655,563003285440069692),(1657,563000534513369133),(1660,56631627538473),(1661,69827377635407),(1662,3689614556259667820550),(1664,6912925781),(1667,6308946005),(1669,262470492332660276116754890770),(1670,5838807060),(1672,631423777755100336306609701014),(1673,572025879535558743),(1674,68727664844845),(1675,69825498636373),(1676,6198664521646495924264),(1677,5839044627),(1678,6912925715),(1679,468430990793498671),(1680,4094124070),(1681,57181517258799),(1682,9298172444576438665340),(1683,495453140528414807),(1684,1144040757646008425),(1685,2150192940648704223802339134832644),(1686,6308945939),(1687,138548129792009),(1688,139649251532840),(1689,1135033558256771113),(1690,5838782483),(1691,563017029335531597),(1692,6494042131851214160008),(1693,14315123789751604518916),(1694,6308945958),(1696,981897982155816976),(1698,14757823148216879308818),(1699,68727664771117),(1700,1040455223477985427),(1701,69826371084375),(1702,69826370846742),(1703,314468810017979606455237853228),(1704,544991085618315332),(1706,53332622811168),(1707,31434026881047496004640776),(1708,30829305680793252013326340),(1709,32038674249289996760563716),(1710,17046528094),(1711,1134986279256858705),(1712,6510067757),(1713,139103053307988),(1714,1008926177124515936),(1715,32039854985043494433767428),(1716,1819512527600820256),(1718,1098995419416125492),(1719,31435797989182994966487072),(1721,14905446626656480796713),(1723,1135026966690889852),(1724,1324114371378741267),(1725,8560329705974398263431),(1726,14610298741271156154444),(1727,1648378493358686257),(1728,32039855016569794759639046),(1730,262468980880201815603684622340),(1731,8389492795),(1732,5838979125),(1735,572025878663061566),(1736,69822142816288),(1737,140203236565158),(1738,9076870068535266394247),(1740,55531042127892),(1741,9076838537839242788999),(1742,56629010014249),(1743,544992182982221832),(1745,46732801130504),(1746,32040334510303126428467204),(1748,127004935446615),(1749,123706333429800),(1750,3911124121526621863942),(1751,69827377856572),(1752,116561924366485),(1755,262474420308416725801299705877),(1756,6510313552),(1759,544994935452770372),(1760,626471413061253009550160543838),(1762,68723436593188),(1763,572024229798355023),(1764,269902968825057839341090422788),(1765,468421095188398085),(1766,68726724984891),(1767,8389484597),(1768,2515276312909971404141324428410924),(1769,8523825262),(1770,1040491),(1772,309517049897758600050170773520),(1773,499956188252192790),(1774,53332018634793),(1775,468400752277233669),(1776,2150192938532788860042512506683400),(1777,7181320242),(1778,29140078370836),(1780,7305658333200229924999),(1782,140203236565190),(1783,123709420404822),(1784,14610384314611744284750),(1786,1639370194458026028),(1787,110016861721360227189096492),(1789,125355600846953),(1790,1099008066954502340),(1792,9408974510600371904551),(1794,1148544913941127187),(1796,89618654216292),(1797,9408870925062982385760),(1799,222108462866476),(1800,18112131077400955559801738128393388038),(1801,1035947774888738918),(1805,57180980633668),(1807,1026943868463816800),(1808,140200551743650),(1809,247606748421128088847904817158),(1810,68726725247029),(1811,1819512527668027438),(1812,563000534983155748),(1814,37782953708079374922121269),(1816,9335043388883439091857),(1817,14315123785353289572356),(1818,418881500093194260),(1821,37480611550193828399554638),(1825,468412845562855429),(1827,69827176136751),(1829,10773348932546904498180),(1830,57180846399558),(1831,9076843046387410395302),(1832,1117016417478754424),(1833,6510313489),(1834,136354542354552),(1835,139104864944248),(1836,136354542321727),(1842,468396903785177096),(1843,138555176239228),(1846,140204376522848),(1847,136347898544224),(1848,180241),(1849,52894267924096489921495044),(1853,53330340814865),(1857,8523259926),(1858,69827377684559),(1860,1044962114592628775),(1861,1112516666678870180),(1862,136904231075936),(1864,309517049787042102961060036652),(1865,8523538485),(1870,139104864895072),(1872,544994385696464934),(1875,74357719601440902302277839),(1876,468427692258238472),(1877,55531041890345),(1879,837764099563708551),(1880,222656809050118),(1884,10773348945741916471300),(1891,32038784961280735921094660),(1892,52894415723250505335914540),(1893,6509895700),(1894,562979093835259945),(1895,1035920279111114792),(1896,163857),(1897,9335151509363719110844),(1900,125358352932996),(1902,9371972879436846129237),(1903,4058752127208035762239),(1905,53330475081745),(1907,1031444175731146949),(1908,6510067772),(1911,69825095983126),(1912,69822545518633),(1914,58830852235349),(1917,55529364168745),(1918,454892702644117512),(1919,136349106503689),(1920,1103503968993730758),(1921,8781650092566125076551),(1922,138555176222816),(1923,6912925737),(1926,3837386693625053306912),(1929,495453140528439343),(1930,59380540940373),(1932,609133602644441471966393925640),(1934,116557896908809),(1935,139102583545977),(1937,486445941273698389),(1938,9335034403677772824780),(1940,1035947775090065607),(1942,2147663877),(1947,140203236565127),(1949,3837197513300155637798),(1950,123315045764145496264917068),(1951,32039928803546090067722260),(1954,477415648314785814),(1955,999917878962077875),(1956,609133602681357510002217107588),(1960,1139533859148005463),(1964,123709890871459),(1965,9335178536458236108963),(1968,8523726870),(1970,1099005867796832419),(1972,15052975561944064507982),(1980,1819512526795538464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac5e980290595 0x16fc08a815f108a 0xc7c2868d0d00ee 0x3c1c42186f91096) (w 0x4540b080fd107e 0x20f407e8077094e 0x46a031c0630d2a 0x46e07e871d0dba)) (q (w 0x1ffc1f98da91085 0x159a031c83d00c6 0x133c5de412b8462 0x1b3c3668dc709ae) (w 0x1db441f8b2d0d4e 0x9e619186a7108a 0x361c18382a1107d 0x1a9c366876d1ba6))) (q (q (w 0xf246dc42cb931e 0x20fc2818a570542 0x374c18382ff0596 0x156c3b6827917ee) (w 0x12ac04042798d4e 0x1a5410b88a109fe 0x1c2150c32300c6 0x248c1f8830705fe)) (q (w 0x17042ab88a11526 0x1c64218693108a 0x31cc03b896715f9 0x248c1f8830705fe) (w 0x16ec17ac8a11526 0x1ffc15080711082 0x1c61918063108a 0xa2c46f8ad90f25)))) (q (q (q (w 0xcfc0b087bb0842 0x2cb44218c7312ce 0x130c41f816b0d4e 0x1f7417f88bd00c6) (w 0x7540e48a9307e2 0x1c442283231142 0x1ffc2f08278863f 0x18c10b82a1107e)) (q (w 0xb2a13cc31f0646 0xc1c1828a570bd6 0x228419d89710a06 0x20fc42081651526) (w 0xc7c10b827900e2 0x143a038c0630646 0x1b8c25a87670f0e 0x1f341cc42178ca6))) (q (q (w 0x195433282c484f3 0x44c06882c48543 0x3d1c78080f318ca 0x2e1c46a42cb8926) (w 0x103c012431f86a6 0x1f12012c27d011e 0x23e67e8e230606 0xcec74182e50615)) (q (w 0x70c38543938646 0x36406988e30b6e 0x17d21ccc077022e 0x1b3c47c8423879e) (w 0x1cfc3cd8475860a 0xe640c28d911682 0x239a0c2c6a702ca 0xd4c39843999686))))) (q (q (q (q (w 0x8fc71945358b5e 0xc1464b8cee8a9f 0x253a2b3c4d506f2 0x108a12dc25704b6) (w 0x8446e285490316 0x1d9e49a892a8847 0x1014517809d0451 0x15ea3b6c6210a5a)) (q (w 0x24923c3c5ff0356 0x2da446c8c4f0b1a 0x135c2678d3d12fa 0x141c6c7898f0652) (w 0x16d402f478f81fa 0x19845eb405f81fa 0x1f9e51b857a8fcb 0x2652414c3051251))) (q (q (w 0x9e468c482d81a6 0x21ee2e08a9c9063 0x3f419182e91ba5 0x225e41882e98d4e) (w 0xc1443d847b0cf5 0x225c403883105f6 0x20240b584ef0fba 0x200c28684431062)) (q (w 0x139419d467b8a0e 0x10dc14e8b4a89cb 0x3d2243dcb7f1bf6 0x1454630846b018a) (w 0x1a0c27581f91862 0x37ec21b887b0d26 0x127421a87cf16fe 0x11840af89a0818b)))) (q (q (q (w 0x3a0c23d41f98222 0x34437a846b1022 0x3cc24e843503f2 0x118620a877883f3) (w 0x146c23084eb03f1 0x2824203816c83f3 0x119c1a5839f0736 0x12541b6865509de)) (q (w 0x31424e84350926 0x34c2062c51b03f2 0x19ec45041f98dea 0x20c40fc86f51022) (w 0x2042062c0c51002 0x248449241f98dea 0x3140c6880288c3 0x13ae022870c831b))) (q (q (w 0x3f42408f2d022a 0x14f46aa84cf075a 0x59441888091a5a 0x19ee0c680c51006) (w 0x6a618981a9058d 0x1f1244bc1ab058d 0x26d420e80d3184e 0x85664282150522)) (q (w 0xeb2019c3730065 0x315c26b8d7d01fe 0x2c8414c8d1b0066 0x3cb408a8067042a) (w 0x20c422188090222 0x19ec280818d02ca 0xce07e80c51006 0x3fe2d3807f176d)))))) (q (q (q (q (q (w 0x117413e8aa51ce1 0x1c243a089dd02ca 0xc141a08809049e 0x200c0b2841d0bc2) (w 0x31440185e1063a 0x8c45a08398831b 0x391c1a084d7099e 0xc1448988f902ca)) (q (w 0x140c09642158d4e 0xe6612d86e08533 0x307a130c52304c1 0x92c3ed450189ee) (w 0x47c12084e50452 0x4e409f83ad0ec6 0x19ee14c84cb09ae 0x239c1928b010a95))) (q (q (w 0x263c2a08d470792 0x1a9c5a082990cf6 0x19ee0b287cf1012 0x104420280950f69) (w 0x188402d8541080e 0x314401816510f6 0x2d2c019880104c2 0x3884082809a9063)) (q (w 0x4fc2978241170a 0x19ec40888310996 0x200c34a87cf0aba 0x6342618245018a) (w 0xf94019880104c2 0x106414f409b9696 0x11ac079848d0eda 0x20c471084cb02b6)))) (q (q (q (w 0x11ec21a87cf0d22 0x914062880302ca 0x274019880104c2 0x133c3b142619696) (w 0x204448984e509ae 0xbec18982ed04c2 0x20245a583e50136 0x200c0b2818d0f9e)) (q (w 0x2bc15d409b818a 0xbec1a0809904e2 0x15846fd878d0022 0xd7c1b083db07a2) (w 0x26c27b852f0696 0x200c0b284350f9e 0x20040c684c3018a 0x21ec389409b8066))) (q (q (w 0x314401852f0696 0x1ed460580331002 0x5940c6809b02d2 0x23f204dc0c51006) (w 0xe742d58b7f06da 0x1ed450487130822 0x31440180331002 0x1e3408288da815f)) (q (w 0x199c057816907fa 0x48435084170696 0x26c1dc84e70a46 0x11ec01988010986) (w 0x203a019c18d048a 0x2be019809b8dde 0x203c062843d1005 0xce05788110066))))) (q (q (q (q (w 0x2be01986f71019 0x2bc09d86fb1005 0x200a019c033101a 0x203a057c6fb01ee) (w 0x22ac18a40c597ee 0x1b7c6e0864b05f6 0xc8c2b9854a81ef 0x2b246aa80f714ae)) (q (w 0x2dcc2fd867d02ca 0x3de01987ff018a 0x3dc0c6c6f91005 0x25cc40740c5818a) (w 0x1ffc06288110dde 0x3140fc40f78066 0x3b42062c0f71006 0x2d434e40f781ba))) (q (q (w 0x4fa05ac30501ba 0x2a1a130c07f01d2 0x14fc611848f0622 0x59456387b50a7a) (w 0x1f3c40488031266 0x5a401987ff1022 0x1be440189330f6a 0xec1b383c307aa)) (q (w 0x2b7c6fe834b033e 0x155c33e86ef0bf6 0x31440385c10066 0xa7e0198ac0818b) (w 0x200c37a8bf71021 0x316062880f053e 0x33ac14fc3e909f9 0x242415dcbcf18ae)))) (q (q (q (w 0x2a4a1cec4d502ca 0x186c1dcc8111a62 0x20421edc60d101e 0x2e8c408443d8c36) (w 0x1a8a246c98f0d96 0x9942b3848d0bd2 0x13fc1ed85a11282 0x13543498557018a)) (q (w 0xf6e01987ff101e 0xec29884ab0965 0xcc2fd857715be 0xf6c33e8557000e) (w 0xf6e3e780c509fe 0x2662246c66b0a2d 0x99c2468673098e 0x2d2c21d899d04ca))) (q (q (w 0x200c06284ff0bfa 0x167c1bf8d9507b6 0x99e34985570b42 0x15dc2bc803b1951) (w 0x1a4c2ab803304ce 0x1bac4b1881084cf 0x195c241899d04ca 0x36542d081b904ce)) (q (w 0x1a4c2ab80c509fe 0x183436d83b884cf 0x6321dcc80f04ce 0x99c21e83b907b6) (w 0xee63ab820084cf 0x1a5a133c5c104cd 0x19f42fd86d9049a 0x1b8440786a510ca))))))) (q (q (q (q (q (q (w 0x201c30883251526 0x1bdc05743db84ce 0x8b41548314815f 0x275c17d88e70672) (w 0x192c35286490db2 0xcc3ff88090dc2 0xaa636d809f1a62 0x10f61a6840d0735)) (q (w 0x124222dc45b0675 0x203401984ab00b6 0x13fc334865f0a62 0x1236403880d0b66) (w 0x1b7424687d30db1 0x31428485030552 0x2bc40685b307b6 0x17ec33e8267100e))) (q (q (w 0xddc2eb418d831a 0x2eec599842b0746 0x37d42fa8453089a 0x374a154c5b3131e) (w 0xaa426c84af14ae 0xc1c3ed89dd0f36 0x2cb2154c6a705fe 0x123635386db1a62)) (q (w 0x2ef425883f1013d 0x244c26c848d0923 0x203c1548daf01f6 0x20342d983db031a) (w 0xcc3ff8809015e 0x99c40380c50ab6 0x8d44eb8bbc831b 0x38944f78e2901f6)))) (q (q (q (w 0x13542ad8809060a 0x99e01987ff101e 0x5a4258824b0efd 0x316418c8d4701a2) (w 0x1f3c4048a35096e 0x203c26a8b3f1022 0x2422154c0330ffe 0x1ed413382a9081a)) (q (w 0x156c40784d51ca6 0x1ffc0c68473018a 0x63440886ef0066 0x8f60c6823c84cf) (w 0x102411e8909101d 0x8f601987ff04ce 0x204411e86f51005 0x16cc22f418d831a))) (q (q (w 0x11e439c423d8066 0x15dc2f480fd13c2 0x8f440385570d1e 0x53c2b3834b0906) (w 0x16ac4018a2d09aa 0x9e4062845f017e 0xcc3ff818d1002 0x201c01982b2818b)) (q (w 0x2004062880d000e 0x18b447940c5831a 0xa6c2ae822905f6 0x6b416486650cd6) (w 0x36b20c6c78d097a 0x20240688597007e 0x2a4a11ec0330ffe 0x151c06242678c22))))) (q (q (q (q (w 0xb7c261818c8553 0x31426584a10f9e 0xaa464780330ffe 0x2fc4008519047a) (w 0x138c5a583e5101a 0x13cc40784a109e2 0xcc3ff80c50996 0x11c462418d8df6)) (q (w 0xf5c26042a9929e 0xe7456542b3833e 0x200c2ad880902ca 0xe7601987ff031a) (w 0x35c6d6409b8136 0x20245ac82a901af 0x13a427d8b4b07ca 0x132c29d839d101e))) (q (q (w 0x200c01987ff018a 0xf6e04d8811031a 0xf6c21e858d129d 0x10dc265853b0dba) (w 0x20440c68803101a 0x2d2c06588070136 0x203c06284e909f6 0x1ffc1ce82791002)) (q (w 0x14dc21f43db8066 0xf9401987ff1012 0x16c202443f881a 0x10443da8529012a) (w 0x10dc30683db080e 0x13ec5a582791002 0xe7440780c509d2 0x1ffc0c68803101a)))) (q (q (q (w 0x296c2c743db8066 0x10fc36f86470c92 0x36b221fc0330ffe 0xf94404837701ba) (w 0x132c27484fb1696 0x35a23cc0330ffe 0xe842ca8b590086 0x10fc29d8479087a)) (q (w 0x2024406843707b6 0xf940c688030996 0x13ec5a580cb100e 0x200440780c509d2) (w 0xcc3ff839d04f2 0x203c37b809b1022 0xdfc5bf40d7873a 0x6b41638f4700b6))) (q (q (w 0x130c1368c8f0f1a 0x19f413c88010956 0x2a7c06b823d062a 0x1ffc0c68803101a) (w 0x132c04d88110066 0x31427484fb1696 0x203c37b839d101e 0xf1479f405b873a)) (q (w 0x255c163409b88a6 0x38947168cee818b 0x5c206bc4d5060a 0x5947748341049e) (w 0x8f639d83b8831b 0x293a06fc0df01e1 0x65c39087371c36 0x114c46a8307004e)))))) (q (q (q (q (q (w 0x135406b8cef03fa 0x37ec56386ef101e 0x26fc40486f3101a 0xcc3ff805b100a) (w 0x9c1538c2081e3 0x23545638453075a 0x2a7c6fd85eb0bda 0x1354406898f1226)) (q (w 0x26fc404880f0276 0xcc3ff805b100a 0xe8c02286fe84db 0x65c5d0843d0e42) (w 0x116013842b161a 0x2a7c46a8947046e 0x15b21cecac712ba 0x3384586872914ce))) (q (q (w 0x29d436c43b989a6 0x30521e2c6a50c8e 0x1e544d64237846e 0xf1450d87370772) (w 0x2b1c36084cb09a6 0xee623b823705f6 0x1b041dc839d08a5 0x2c343238a1a873b)) (q (w 0x37421dcc56d0ad2 0x1144324864d1436 0x26a426983b9054e 0x2b1c3608237073a) (w 0x191c2478200846f 0x1cec79185650eae 0x1ffa1cec4d3161a 0x251a1dcc0330d3a)))) (q (q (q (w 0x257454f8453008a 0xf1450d4045958e 0x1b0402284cb073a 0x8f2022c477158e) (w 0x134c1ceca1b091e 0x3c8c2b28b0b0c8e 0x8d402243db958e 0x2d7c323839c808b)) (q (w 0x1142b48b2511aa 0x8dc1dc831507b6 0x11cc4048dfb158e 0x1ffc02d8805137e) (w 0x3c4408826d0066 0x203437b826c808b 0x1160788811008a 0xcc3ff81fd1b55))) (q (q (w 0x114401805b100a 0x37ec2d780aa81e3 0x2bb2055c05b100a 0x2fe411bc0db1d62) (w 0x3782136ce711da2 0x27ac228810d0852 0x271c5928bf9046e 0x8469542378aa6)) (q (w 0x1dd21cec4510226 0x65c695880f0e4a 0x8dc1ce80db0df2 0x114401880904da) (w 0x8d42a989c701e2 0x36fc3ff80ab164a 0x2bc4068033137e 0x1142057c05b100a))))) (q (q (q (q (w 0x2bc06e80df1a56 0xcc4df87ff1012 0x16c402855301e2 0xdf44d340af8156) (w 0x1d5c0f580010042 0x10a41d6873b0e52 0x269a000c64d18a2 0x65a06fc3a307ce)) (q (w 0x37c01083b99562 0x31442b282350002 0x11cc3ff88090c9a 0x16c4028033137e) (w 0x201c003880d01e2 0x1b52000c0ab015e 0x20146cc8027137e 0xcc3ff80ab00b6))) (q (q (w 0x191c68a83b887b7 0x1be4407802707b6 0x46cc80451006 0xcc3ff805b100a) (w 0x65c3238d148773 0x37c1d6872903d6 0x1be4407854d0772 0x200c4df8809004e)) (q (w 0x46cc80f1008a 0x1c406805b100a 0x1ffc05580af100e 0x12473841978066) (w 0x37c46ec875906fa 0x28e0518c3283d7 0x104c05181eb134d 0x1cec3ac876f0402)))) (q (q (q (w 0x7e2051c54d1be2 0x33ec0fc41eb989e 0xc7c05181eb1aa2 0x11340cb86f9101e) (w 0x11cc3ff88090002 0x16c4028033137e 0x203407880451006 0x2ac0578807000e)) (q (w 0x1b0c15284468003 0x1f5455189f10abe 0x26fc3ff830513c6 0x2ac02d88050066) (w 0x1144018dab0002 0x11636484528003 0x2fc40680071d9d 0x440080330ffe))) (q (q (w 0x20346fd845e8157 0x1e6405588030276 0x6019805b0002 0x26a45d78b670ecd) (w 0xce1a983a5032a 0x16e41580071c25 0x1cf2055c3f71d4d 0x271c019406980d2)) (q (w 0x25141a981f11396 0x269a019c2910aa6 0x1a2057c0430096 0x2034c321063a) (w 0x3c62d585bd1af6 0x23d209dc3290731 0x1e441b419595ce 0xff20cbc00100f6)))))))) (q (q (q (q (q (q (q (w 0xb452041eb81d6 0xe6c00f84ea83f3 0xc8c45e401f8746 0x3d407c86fe854b) (w 0x368c0218a308653 0x1c843958329136a 0x1f3442e40439d72 0xacc09f4399909a)) (q (w 0x3c1b18a6a8567 0x10e148804286c7 0x21720e1c1c30329 0x60c63a43b98dde) (w 0xfde640885c87b7 0x13943ed8b011791 0x21c414c8763075a 0x20b3c6a702ce))) (q (q (w 0x34dc5c7420d841a 0x196433782c287fb 0x6960d28000886f 0x10f65e78a350a79) (w 0x18120a7c14f04f1 0x10fe52585a7175a 0x1e443c985bb00c9 0x117e52e8000888f)) (q (w 0x11e62868cfb152d 0x287a246c5d30001 0x167c2d0836d0372 0xdb40fd448f81fa) (w 0xc6c0f782d703f7 0x186c07e848f0fca 0x170c16344a18d1e 0x12f61f88c72896f)))) (q (q (q (w 0x192c50684c19ba6 0x13960038852898f 0x13a626884d906b5 0x143a275c1650f7d) (w 0xbe46df43a7874e 0x183c38c42f98bd6 0x1a9c37088a10c22 0xa26144824889e7)) (q (w 0x28421b7c36f08f1 0x173c46b447989f2 0x145428c83c08a77 0x14562d889b08783) (w 0xd7c1e082df0595 0xb2e5c28001093a 0x263c6a583c70ef9 0x170470485e90236))) (q (q (w 0x1f643f4855b0f72 0x11ec16f868a8237 0xf9c08d87910fd6 0x34345e9839f01a2) (w 0x20dc05f85bf0fb2 0x3c1c03b87e9000e 0x2e141a580010f16 0x1ea4298834302fe)) (q (w 0xf064e78dae8237 0xd0c1b3898b0bd2 0x1e4c05a84828a33 0x1e8c28c835f1eca) (w 0xd244fc879d0686 0xb2a28cc6f5170a 0x1eac1a5876906da 0x17042e7800100ee))))) (q (q (q (q (w 0x1bec41b83430a32 0x376423183ac8597 0x1792231cae30a9a 0x1c5c76884510852) (w 0xf9c1bb84630fea 0xd9c1e18bd3073e 0x1eac03b82cb0f26 0x16ac2e785c10002)) (q (w 0xd0c1a5878b0a32 0x1de41b542cb8a62 0x1fa2165c2cb1db2 0x46c3d483f31b52) (w 0x1be43ce86fb106e 0x1fe208dc3430596 0x46e1a1811b0dea 0x1e542818b730e11))) (q (q (w 0x1502165c5f7161a 0x2cdc16583c9079e 0x154c3c58165186e 0x1eac6df8b25046a) (w 0x1eb43d187910696 0x1ea41b586b30236 0x24921e4c3430fea 0x152c37088ff1602)) (q (w 0x1a9450d83c30646 0x160c3498f5b06d2 0x1e8c1a5878b0792 0x1eb43d4836b0d66) (w 0x137c1a187f50236 0x32541cf43c98686 0xdb400d87690002 0xd2c1a485a50e26)))) (q (q (q (w 0x1eb41a1817d170a 0x1ff44d844638236 0x1a4c23185c90002 0xf243c887a90696) (w 0xd0c26f811b0f5a 0x4b607d812c8a33 0xd0413e87430e76 0x1c4c0b28c37139e)) (q (w 0xdac1a1878b138e 0x17ac59282350aa6 0xd2c08d87ad16ba 0x1eac28a87910f56) (w 0xd2c1e484df0a32 0x1e4408d87ad0686 0xc1465e846a8793 0x290c3798055182e))) (q (q (w 0xcbc24f82250ba6 0xd0c34684350cf2 0x145400042258d82 0x46c3d6834b044a) (w 0xdac00387ab0f22 0xd0c3d483c90fe2 0x89437b87f4844b 0x8961a183c90fe2)) (q (w 0x141c5a1829917c5 0x1c1c3d542998d4e 0xcbe112834b000e 0x1ff423d82df1ad9) (w 0x14443ce832f03aa 0x1e441a1834b03aa 0x122a197c22506d6 0x17243d58553138e)))))) (q (q (q (q (q (w 0x8ec08a8061040e 0x93c2f5829901fa 0x1fbc4f182710462 0x1e740b289cf13a6) (w 0x2e141a5878b04f6 0xdac3c8834302fa 0x4112811b0f5a 0x1d400d4299865e)) (q (w 0x2e1403082070516 0xcbc00085d302fa 0xcbe1a182990fe2 0x1fc40038a890f55) (w 0x89419783430532 0xcbe2d787aa8533 0xdae2d5879114e2 0xa643c88007065d))) (q (q (w 0x20dc1718952865f 0xa642d5836b065e 0x46c3d68343044a 0x27e41e0879c844b) (w 0x262c2f48349170a 0xa662d582250686 0xb8e22980dd0905 0x13544c785e90af2)) (q (w 0x1eb41a582990f26 0x16ac4fc879d0236 0xa661a48b85044a 0xa64112855b13e5) (w 0x1bcc3f8432f8686 0xd0c14c87f9065e 0x2d1437987f88533 0xd0c4e7811b0f5a)))) (q (q (q (w 0x8942e689f90f3a 0x3d941b38349170a 0x8941a185cd0cee 0xdae17d80c4865f) (w 0xdac67743c193e2 0x13544e4836b89aa 0x1c5c76543c982fe 0xd243fa89510002)) (q (w 0x89408d87ad170a 0xf22235c7930686 0x1e4c23584d505c6 0x46c3d68b850696) (w 0x1ea2171c343044a 0x118c2f486930f1e 0x2e142e087b914e2 0x8941a182e30532))) (q (q (w 0xcbc41b811b0f5a 0x22fc2ea870c8793 0x1d9416380d301b2 0x135c26782fb075a) (w 0x1a9c6e3898f1b5e 0x273c1a1446381a2 0x2cec08a446b85c6 0x7c38688bf0a72)) (q (w 0x135c26783ad0eca 0x1b3432386d3138e 0x17a406980d908d6 0x1eb414c83c90f56) (w 0x7e3c5834b0236 0x164410380611821 0x9c45be86190002 0x5944e987ef1112))))) (q (q (q (q (w 0x191c4e387630f4a 0x373436684d7099e 0x7c16382fb0da6 0x5fc2f4857108c6) (w 0x1eac068868302fa 0x89414c82e30792 0x2e141a1811b0f5a 0xb7a00fc78b0696)) (q (w 0x5fc5c282c5065e 0xb8c11283430d06 0x1aa44098b0888c7 0x1c343cd83ad099e) (w 0x103423180d301b2 0x1da45e9837106ee 0x7c4c585cf0002 0x1e2c06883c90f56))) (q (q (w 0x46c3d682e30696 0x8942ad832f106e 0x247a00fc2990686 0x14e451143c988d6) (w 0x14e41d1446b97a6 0xa2c1038061022e 0x11ae23580010b9e 0x6c0be8b850792)) (q (w 0xa6411283430e26 0xf2608d87ad0696 0x1b4a235c17d08d5 0x173c2bc85e9139e) (w 0x91423145158d06 0x6c1e4846b0a2a 0x2e141a583490e26 0x8941a182e30532)))) (q (q (q (w 0x7e00f811b0f5a 0x46e08d81650f59 0x2dc0ca82df0589 0x46c511838701a2) (w 0x1acc3d1876906ee 0x254478f87ab0002 0x1e2c00f87f50c52 0x5fc5c2834b0692)) (q (w 0x8941a182e30d06 0x2db200fc32f106e 0x19fc2218d630fa2 0x7c3a587ad02ca) (w 0x14443d440b78002 0x2de05b801f14f6 0x26c408dc6f90f59 0x7c53d87911d56))) (q (q (w 0x405b879304f2 0x372478a40b78f3a 0x65611c82ca82ff 0x150429f850317c1) (w 0x5fc0ca8565072e 0x154c61b8b370cba 0xa2c10385c90f56 0x6c020806100de)) (q (w 0x5ec7688111022e 0x1eb40b284df02fa 0x1bbc3d1878b0df2 0x7c53d8791016e) (w 0x358c5b6401b8f3a 0x34438b87d90cfe 0x6e3ce801f0036 0x1e7400d86f70fe1))))))) (q (q (q (q (q (q (w 0x1e8c146811a8037 0x1ea478f87f10dda 0x15fa00dc79d0036 0x7c1a485fb167a) (w 0x5f637b882a816f 0xec41db83bd04f6 0x1e8a0bfc79d0036 0x127c0d842258dde)) (q (w 0x1e7400f86e68363 0x1e8a11cc17f0f52 0x1eac37780d30386 0x37f40c185ab1446) (w 0x17ec2bf863d0002 0x7c1a4878b0a76 0x34427c846e8533 0xe5c29f42cb8cfe))) (q (q (w 0x389c6df8c0305c7 0x30dc59b865d032a 0x1e8c09485b90aa6 0x444020818d0dde) (w 0x1e2c14c8791022e 0x6c441b81650cfe 0x5fc3d4874b0f5a 0x6c1a382390596)) (q (w 0x2272020c01f0f3a 0x1043c980f302ca 0x2dc01987908253 0x125c32a86930f56) (w 0x3c941a383450252 0xedc1d8879d077a 0x12ac3c980dd0036 0xce34a85310082)))) (q (q (q (w 0x16e4000853b0f21 0xcc00f83490b7e 0xce3ce811b0f3a 0x5f205bcbcb1c4d) (w 0xec43ce83bd0066 0x1e72019c01b076e 0x9e415a41298dee 0x5de00c817682fb)) (q (w 0x1c0200dc0170035 0x91438a417f88f6 0x65635e826a831b 0x1d520d8c529191d) (w 0x5842754239904e 0xa66075845484d7 0x1cca14ec3af0539 0x1a4406742b588f6))) (q (q (w 0xb2e7ac8aa0819f 0xfea197c4f107b9 0x208413c434388f6 0x79e2de81e6875f) (w 0x13221e4c67d1261 0x176425843dd801a 0x115624187b087f7 0x3c4a231c01f0d09)) (q (w 0x176c492446b8c22 0x12c62ec8bbc892f 0xcb2264ce8504f1 0x11ec25b432d802e) (w 0x137e2d68cc6896f 0x4d2275c6a71c8d 0x3407f413582d2 0x37e2dc80de81ff))))) (q (q (q (q (w 0x3232011c0db0045 0xa1400044f18aa6 0xa1e1438000850b 0x20cec19d0001) (w 0x173c00045118ba2 0x14662e280008a2b 0x229cc5c90001 0xa04000428b8516)) (q (w 0x9fe13f80008503 0x203dc07b0001 0x68c000407980f2 0x7d60fa80008347) (w 0x20e5c1cb0001 0x73c00041cd839a 0x6860d08000839f 0x20d3c1a70001))) (q (q (w 0x7fc00041f383e6 0x15602a800083ff 0x2102c2050001 0x82c00042038406) (w 0x610380008417 0x6ca103c1d51339 0x7540d741b383aa 0x6d60ea81b4835f)) (q (w 0x1f216fc1d505bd 0x3d4064407d83aa 0x7562ed87a08193 0x2ec6df8b6508a5) (w 0xd6479f453b8b5a 0x31bc29d8449088a 0x126c34987ab0aa6 0x1abc5b98ba909fe)))) (q (q (q (w 0x3d1418580f301f2 0xcec5648d6112ce 0xd140b28323122e 0xedc1de8f25068e) (w 0x26c43c8801b0762 0x1e2c019879d0f9a 0x4a441b80410f26 0x1e7408d879d044a)) (q (w 0xcfc1d9833a8083 0x14541ed857e8237 0x17ec2bb8dfd0f56 0x1e7423b8349003e) (w 0x1e8a019c0410066 0x4a62658041931e 0x31d40c186390afd 0x7c1a48483044b))) (q (q (w 0x264c28a85c10f56 0x119a1acc7930066 0x1a0c631849d01da 0xece29587b281db) (w 0x1eac1ac86830449 0x7c1a485150b82 0xd664c98792844b 0x60c2be86830906)) (q (w 0xcc00f834918ea 0x9a41034445844a 0xd2434985a50b3e 0x1eaa134c225068a) (w 0x15f2134c269088a 0x159c222c483034a 0x119e0198349003e 0x15f42f4818301c1)))))) (q (q (q (q (q (w 0x119c3c986830fae 0x111401983b7077a 0x3861a4801f044a 0x3843d680ed06b1) (w 0x7c1a48269088a 0x8941db83470066 0x15dc12181ae81c3 0x1a0c2be40ed8afa)) (q (w 0x12a423641af8a2a 0xd1c23d8443031a 0x5ec112c473003e 0x9a659580328487) (w 0x35040ff81691495 0x188c20384110c8a 0x59411485410502 0x182c13486910d76))) (q (q (w 0x1ea407089b1033a 0x7c23d82d90486 0xec41a386c10692 0x1eb40bd83b7077a) (w 0x1a6401941ff8066 0x24e415742438306 0x192c51542699c52 0x17a436986cd0996)) (q (w 0x1a0c13481830afe 0x996132820684d3 0x10216cc5150889 0xc1401940419bda) (w 0x1e421d8c0dd121a 0xd142cf43bd8b72 0x1e8c1a4861b14e2 0x3c5402281f088cf)))) (q (q (q (w 0x1e8a022c0dd06a6 0x132c01986f31236 0xec43c9801f07fe 0x3714023854483e3) (w 0x62c4c481e71dfa 0x6f43d5404780ee 0xc0415385c103c6 0x1a0c13480ed0612)) (q (w 0xe1c06980470f22 0x7c3c580771446 0x16fc57384350692 0x20dc01983b10f26) (w 0x1a4c23340ed83e2 0x14e423341bd8a72 0x34c26b8d6684d3 0x2cdc42b817114a2))) (q (q (w 0x9a43d5855309e2 0xd04774824f025a 0x90c0d78791077a 0x3b410a87a30d22) (w 0x7c3c58165060a 0xec43c980330692 0x11a2076c1f1106e 0x1e8c48984cb197a)) (q (w 0x1eb424e801f0dea 0xc141d8879301da 0xdec48840ed8066 0x32246a783fb02e2) (w 0xa4c37a87a309d6 0x8d436183cf0ca2 0xde441482ab055e 0x13bc23480d102e3))))) (q (q (q (q (w 0xcc00f878b060a 0x5c20d7c0ed0f52 0x1ea4019878b060a 0x13cc45e417181da) (w 0x244c6d783cf1016 0x14542bb41f1860a 0x8c43c881430d06 0x1dec0f88d15046a)) (q (w 0x244c6d785e9079e 0xc1437a87a30d4e 0xd2400f878b02e2 0x20dc29884430066) (w 0x3b43d481af0946 0x1c0b987aa8287 0x135c2f886d282e3 0x1c2c1d68e0f02e7))) (q (q (w 0x34c04b896f0e1a 0x22ec62a81af81b2 0x1e2c0f8c0fd0676 0x50c3d6830502ca) (w 0x3b607687a90066 0xd620a1c68f04d1 0x1e8a076c03301da 0x1eb20b8c6f302e2)) (q (w 0x20dc0b882318df6 0x1eb429a879282e3 0xb6437d8a430f22 0x7c019848d00aa) (w 0x1c3d580ed0692 0x90e41b81710f52 0x3842e6817b0af9 0x20dc2258349003e)))) (q (q (q (w 0x9a60b887a901da 0x9a412189b10461 0x5c6076883702e2 0xc8c118c6f50f45) (w 0x1e441de8c508487 0x1c9c5be82d914ce 0x193c09387931d62 0xb4408b82ff060e)) (q (w 0x7c3c5833f0676 0x5c401980ed0692 0x9a612182d701f2 0x17043c989a70f21) (w 0x16a42d08a3306da 0xa9e0b883490d26 0xb641cf8b1b042d 0x7042d9858d0b12))) (q (q (w 0x146c1f882a70f56 0x3cc07a82cd0dc6 0x1a9c54981150c1a 0xcc0768349003e) (w 0x90c0b8853108e6 0x85e11882690372 0x3454121cb0116c5 0x1e8c35389171682)) (q (w 0x1d4019878b0dea 0x85c03b82d90f22 0x85e00f834901da 0x4243a684d91b59) (w 0x95c263426981f2 0xa9e16982d7052e 0x2cb41f882690fc6 0x1a9c1918bf71526))))))))) (q (q (q (q (q (q (q (q (w 0xcc0b8878b0462 0x85e10b853108e6 0x3b410b81270f25 0xb7c34380e0842f) (w 0x5c434a80ed1362 0x8c610b87ad08e6 0x2c4c59080030f89 0x4446428f2d05aa)) (q (w 0x1994147849b01e6 0x2942001c4ff08e6 0x9a62a083e901f6 0x1e4404b8a610005) (w 0x3841f482c7077a 0x15040c68231068a 0xbec17f8307139e 0x59429e826903fe))) (q (q (w 0xcc23186950f16 0x11ec0b882170f5a 0xe3c9843501da 0x6360b8869505bd) (w 0x30dc0ffc9951915 0x7240de423189e2 0x206c06a82310f56 0x1e441de821b02ca)) (q (w 0x7c3c5818d05b2 0xc07684630692 0xcc0b882170f5a 0x118c0ba8790831b) (w 0x85c3d6800301da 0xe0c6803302e2 0x5940bac2690a79 0x120c0708ab905f6)))) (q (q (q (w 0x1eb4231818d0006 0xe01980ed042e 0x17a43d583450081 0x15f42bb85b502f6) (w 0xd2400f848305b2 0x135403285ab01da 0x1ea40b880bf0f5a 0x1e8a020c0330006)) (q (w 0x1eac68b80e18286 0x1043c884470b5a 0x110c03280bf0f5a 0x10600187a902e2) (w 0x3820a1c5b902e1 0xc3d48539153a 0x10b45aa848a81c3 0x7a44af84810dba))) (q (q (w 0x154c693837301fa 0x3843d585531872 0xc3d480330286 0xb7c343822481c3) (w 0x5c434a80ed0dea 0x1043c980030f52 0xfbc230414381c2 0x147c689897d1536)) (q (w 0xa9a0c6c6a70a0e 0x1a9c1918dd31a2a 0x50c3d1805f037b 0x1ea401980e101fa) (w 0x3863c881710006 0xd142378ded0251 0x17a42be817b068e 0x1eac0688dfd0b82))))) (q (q (q (q (w 0x38416c8f071a1a 0x1ea4020879308f6 0x7c1a480ed0006 0x5bc53f40038066) (w 0xce03f801f8516 0xb1a070cb9d10e9 0xa2c2aa412988f6 0x195c07481a882f7)) (q (w 0xc4c63541a98cd6 0x3a40a58e2102a2 0x1b1431686048297 0x19120a8c0e90592) (w 0x1c43c42178a2a 0xa0411442259106 0x135471242a7850e 0x17f41af857a855f))) (q (q (w 0x216c6d7885c868b 0xd2632d846e868f 0x3f44af858b1369 0xb403e43598c9a) (w 0x326c13d8238805b 0x9c0cc423988e6 0xc041498dc50556 0xa0ccc7230e6a)) (q (w 0xafa072c0eb01ca 0x1bcc43340eb85f6 0x13dc1af846886f7 0xec618d8aba86bf) (w 0x28921decaad1885 0x111e28c8557034e 0x1f12230c3651481 0x298c040446384ae)))) (q (q (q (w 0xef621a83bc8103 0x10d455a80511885 0x7e2233c68d000e 0x3abc0b841f98062) (w 0x55c0ad811d023e 0x5c637b886882af 0xc8c491446995ca 0x131e2df81e488db)) (q (w 0xae015802904b1 0x11f623f83ed08f9 0x304a1aec74f06b9 0x11fe13b8b7d1c1e) (w 0x13ae0dc81c11c15 0x1b32279c3cf07f5 0x1e40ee451f8c8e 0x99e192826683bb))) (q (q (w 0x6a192c5b310c1 0x2e3200dc00d0026 0x312a1c4c3890f66 0x154c78a8b25138e) (w 0x80e0c182028a6b 0x13c114819d0419 0x13dc412453b8396 0x73472745459dce)) (q (w 0x7044ef45478a72 0x15762fd86a28aab 0x10ec03a81611e31 0x106c2108d770f92) (w 0x6942bd455f880e 0x3b9c2fe856d8a2a 0x233c0e984de8ae3 0x14ec10241d39506)))))) (q (q (q (q (q (w 0x54007800289bf 0x5620a800f8032 0x5c006801301d9 0x14ee61887a68033) (w 0x15ce0d085ff0f71 0x19f430381a10af1 0x2a60548e208aff 0x5d229acac70a69)) (q (w 0x221a0bac30509aa 0x2e2424c458b9b9e 0x227422e8bcb0933 0x5d443f80dd1166) (w 0x1bbc2c581650522 0xd2c2a8844482eb 0x9ba2cbcbcd166e 0x3884311809303e6))) (q (q (w 0x5a43c38229087e 0xd2c22a87af0516 0x2b8c06884071abe 0x165c6708f3f0a82) (w 0x6c28a81a50906 0x221c5e7809719d6 0x21d454a85348037 0x21fc0b28bcf0036)) (q (w 0x33ac107843c8037 0x315c2008af100ca 0x13542a0853d07d2 0x38843178afa83e7) (w 0x11142b687870cce 0xaca107c5150a56 0x33bc22982fb01a2 0xace26a834b033e)))) (q (q (q (w 0x1b6c00d816503e5 0x324a00dc6ef02ea 0x31742d585670dde 0x19b401c82c682eb) (w 0x321407984950ce2 0x9a427e82fb0e7e 0x315c2a084ff07d2 0x2cfc241853d0802)) (q (w 0x83a0f9c4d515e2 0x324c0f9815f0566 0x16e42d586910dde 0x5d40d286db140e) (w 0x7ce62e86950956 0xdaa134c5b3104d 0x934168828f072a 0x13f439f8321067e))) (q (q (w 0x100462b854107d2 0x13545788b3f0a7a 0x7cc1348c9302ca 0x16e40ba81a50906) (w 0x383a00dc01b18ba 0x1f6c1a0833b0256 0x3aa20bac3ad0ec6 0x1d427f80f317d6)) (q (w 0x6620f9c93309ea 0x9f43a1873b1e1a 0x25e420e812d049e 0x6660b283050bc2) (w 0xd8c20f81310005 0x83c0cf8bb7001e 0x93e1458515034a 0xe441c580bb022d))))) (q (q (q (q (w 0x2cfc2a08c5703a6 0x30dc59b8175099e 0x5a412788410aa6 0x1eec0cc80970986) (w 0x1bbc4258a6103e6 0x21143ec86db019e 0x16cc0b286950956 0x2b4a05dc01b1086)) (q (w 0x1d3c1138a510a66 0xeb43b281d50fb6 0x29545308c550916 0x347437781411096) (w 0x59405d883d06e6 0x6c42288430b66 0x1bbc434401b8db6 0x153c2a182528177))) (q (q (w 0x107419d831d1c1e 0x2d20ccc699060a 0x2ec022885f0a2a 0x35942a88a3a808b) (w 0x337a05ac3e5138e 0x114c00e82f3051e 0xd9c59f8c570782 0x33ac1d683c309b2)) (q (w 0x89e1a5854d012e 0x57c135832d049d 0x83c1a580b5044e 0x1f8428a81a50906) (w 0x19442788630a56 0xe7205ac83f0b66 0xeb411b872914ce 0x31444e385ed04da)))) (q (q (q (w 0x7f458a85531e2a 0x21a405a885f06a6 0x12ac06780450dde 0x21842d98065109e) (w 0x1a5400d8863107e 0x11637c887e8037 0x2d608482f305ad 0x3a113c6f90ff5)) (q (w 0x1bd400d4237812a 0x93e12e81108037 0x13c410d80d503fd 0x19bc06241ff986e) (w 0x120c2bd85790696 0x10210dc5e9018b 0x10600b800d0026 0x9764f8834b0fcd))) (q (q (w 0xa040e5809904dd 0x181471081430c46 0x86a04cc19d0346 0x1043ec414385f6) (w 0x23242128c708083 0x3cc07c870d0d62 0x59463480c91036 0x115a064c0dd0db6)) (q (w 0x8408b41cb803a 0x21a412c804302ca 0x93c4ee421b81ba 0x1bbc4c9821a84d3) (w 0x86e00d85830ab6 0x162c4348b5b0191 0x72c02183a50dde 0x264c2c186db115a))))))) (q (q (q (q (q (q (w 0x6c02086950956 0x72e37787fa8193 0x86c70f426d93b2 0x324136884f00ca) (w 0x120c4d140c98dea 0x9b614d82c08437 0x333c70780a5067d 0x59420583ad0ec6)) (q (w 0x20c14280b2814b 0x103c05240b382d2 0x161c2a38604814b 0xeaa142c68f0aae) (w 0xace34785470cce 0xa042a589770761 0x17a43228271050e 0x13fc1f48a350632))) (q (q (w 0x242429e8401080e 0x14e430d86db02ca 0x3a179c4d5138a 0x52c2498cc306fe) (w 0x6a41248abb0c06 0xbb40ce8287010e 0x14ac159860508ae 0x1a3c06486950956)) (q (w 0x72c064c0410036 0x1941c68a1486c7 0x10436082f3029e 0x123a179c3630036) (w 0x13fc25043638aae 0x14e4179884f1a0e 0x37a2064c01b0192 0xe140e78079020a)))) (q (q (q (w 0x32637a80c885e7 0xdae3978d791329 0x27741028aa5090d 0x1074190831d04e2) (w 0xb740b285e10fde 0x1a645728183004e 0x1a54377884b060a 0x14e4064883f108a)) (q (w 0x2ca1c5c6f50036 0x9243dd863b00f6 0x26404382ed03e6 0x210441d82a70452) (w 0x28bc26184570566 0x1a542558adb050a 0x186c37a883f0db6 0x10400d868f0716))) (q (q (w 0x13fc62640998192 0x45479684a10bc6 0x20fc0b280fd1176 0xe2c04c883d0a72) (w 0x6e37a80c90036 0x26619f8d730675 0x8a2059c9930089 0x2a0416340c98d76)) (q (w 0xc4c44b41f381d2 0xa6c4d742858906 0x42c3908af88627 0x6a194cb8b0652) (w 0xf540f6438b8b7e 0xe36377888683db 0x3740b28de504d1 0xe34190831d0036))))) (q (q (q (q (w 0x380479d830a84d3 0x9a437789b10fde 0xc7400d838d0716 0xfea134c4730642) (w 0xabc6778ecd079a 0x35e182829101ae 0x33ba157c23f1a75 0x15021c6c4d51bee)) (q (w 0xa7e200853d053e 0x1cfc3ca838d0666 0x2714190831d047e 0xc1c1cac6c109aa) (w 0x11cc4d887ef0ab6 0xc74190826901ae 0xc1c3f742698036 0xaba1cec5bb072a))) (q (q (w 0xc8418e87350232 0xe9613481ca8233 0x35c1ca855b1361 0xe56032831d0642) (w 0x78430281b911a1 0x1b4c3de82350b4e 0xe5411583071cf6 0x9a418d804100ca)) (q (w 0xc841d280d709aa 0xe941ce801b063a 0x2a9c43040d78036 0x191c3758abb0c1a) (w 0x13641fd42698d4a 0xaba1cac6cf0d9a 0x13ac26381e10042 0x1e5400d885f08ea)))) (q (q (q (w 0x1142010c863047e 0xd4c002842b1d62 0x844318e0f00d2 0x2ec348852b04d2) (w 0x213c00d831b01ae 0x377c4b2400581ae 0x840028bb1043a 0xc6c05d801b04d2)) (q (w 0x35c427852b0d22 0x6c368801b0b7e 0x8d427581e0800b 0x9a468a86cd10be) (w 0x19442786910a56 0x1405d83070036 0x1618d80d70716 0x12010c1ab0581))) (q (q (w 0x152c05d40058dea 0x152a06bc00500d3 0x3cc688421d800a 0x258416b860d06da) (w 0x8d634881c10aaa 0x78418f84eb10bd 0x60c16f82c0855f 0x2aec32b866b055e)) (q (w 0x1a5410e823510c2 0xce406b830505f6 0x35e29580050036 0x9966c98f3704c9) (w 0x367c0e0810d05ad 0x190c08681e4855f 0x217c5628b570776 0x35c157886104ca)))))) (q (q (q (q (q (w 0x2ec17f8863067e 0x874002801b0672 0x35c2a5884e81af 0x1a206bc065000a) (w 0x35c0028339060e 0x1a61488ecc800b 0xfea002c6f50009 0x1206bc9e11a6e)) (q (w 0xcdc14f40058716 0x1c2439f8795071a 0x2ada086c4d5167e 0x31a2086c10d0ab6) (w 0x7963858eb101ea 0x794700888708fd 0x1bbc0b28b91169e 0x21e210ec01b000a))) (q (q (w 0x17642ed886f16a2 0x21fc49b8874853f 0x6c002829f0dde 0x19400d821d1362) (w 0x9cc086421d8176 0x2c8c36089c500ca 0x6c002810d89aa 0x194414b80d6853f)) (q (w 0x14ac13440d78c96 0xc6c18e8331072a 0x35a134c2770d22 0xb441f782971d22) (w 0x218c134855512c2 0x35e13b8d230382 0x7f45f48b150ec5 0x213c0e0847f01ae)))) (q (q (q (w 0x87414f886310c2 0x16fc00d800500ca 0x195c0f640d78036 0x2d6c50c8abb001e) (w 0x155c13280cb0dde 0x9c400d86db0b82 0x35c30d868f000a 0x21d475589b083db)) (q (w 0x6c03281ed0dde 0x4340e5c0bb0396 0x37a086c01b000a 0x235458a8b9903be) (w 0x7b60fe827306a6 0xc1475582691109 0x1413981cb0d32 0x43400d8065109e))) (q (q (w 0x1ae42908aba843b 0x99435185fd001e 0x1d8a134c61b0196 0x75c0ef847f01be) (w 0x42c16a41d786a6 0x193c05180df03b6 0x75c18f856914a6 0x218c032858306a6)) (q (w 0x217c00284d103fa 0x194427821d04d2 0x43400d80d70396 0x874134885f03da) (w 0x72c0868863109e 0x35c002801b00ca 0x1637a801b0b7e 0x239c1fd851f166d))))) (q (q (q (q (w 0xc7418281868147 0x1b408c40d78642 0x1b60e08d9f03c2 0x4b405184d70c69) (w 0x26c42ad806d0662 0xc6c18e832101ae 0x70400288450db6 0x1b600d81651856)) (q (w 0xbec14784830041 0x3ba416889b11c42 0xb7c03685e1046a 0x10434a86ef1096) (w 0x7043488473000a 0x1436d8adb0036 0x860028843107e 0x1060e08b8b1175))) (q (q (w 0x1c2a036c47f1ef1 0x2114615806d0082 0x6c06381c11a6a 0x1bbc4258165000a) (w 0x8441e883f1086 0x1a9423a4021800a 0xc6c11f8abb0f2a 0xc14034818b110a)) (q (w 0x1bbc425852b0d32 0x6c0108005108a 0x210470281008083 0xc14034818b0312) (w 0x20f4377884b0d32 0x8400288450082 0x9a44d840418036 0x20fc0208021107a)))) (q (q (q (w 0x6c49380050036 0x16fc37a8005107e 0x126463440058036 0x6e0b282911796) (w 0x1eca010c1051941 0x1061b68391130a 0x3b2034c0750bcd 0x1e403d8137023a)) (q (w 0xa2c65c84f7010a 0xc04281dc80db 0x6a051c1eb001e 0x59422e890d05fa) (w 0x31e1168e0e8037 0x389c77483411286 0x2f2c00d80d30e16 0x21fc04b829108ba))) (q (q (w 0x25c38540ed82ca 0x2b9422e8e0f01a6 0x59407685e1083a 0x1f7c4bb40ed8b16) (w 0x106404a826f0dd6 0x3c18d81b90c42 0xa2c03688c5136a 0x6640af826b0212)) (q (w 0x34406980d913ea 0x3b4430886915ca 0x1400c86ef0b16 0x5a421f40198d22) (w 0x1c4c00187c900f2 0x14bc1a583d106c2 0x3312076c4c309ee 0x3842a986190256)))))))) (q (q (q (q (q (w 0x6e40fa8a2510ea 0xbec04e826f0fde 0x19ac0d481290c0a 0xc8418e86eb0fca) (w 0x1412286db0636 0x68c443815107ca 0x348c034811681c3 0x2b1422d833f1642)) (q (w 0x84001801d01c2 0x3c3108a2f054e 0x110c4fa84c301da 0x25c00284350d22) (w 0xd9410740e182ca 0x324c070887e81db 0x2070c0190dde 0x74a080c1a50a2a))) (q (q (w 0x2cfc2a08c570082 0x154c59b8175099e 0x298400286db186e 0x402085c5b302ca) (w 0xe0424d8059009a 0x2dbc0208e4280b3 0x110c08a81171e32 0x43600284350d22)) (q (w 0x28a08cc16901fd 0x1f04095c28b02d2 0x27d4261800f0ae2 0x132c344413788f6) (w 0x42e2d9810b138a 0xc07681190f81 0x42c09b80210986 0x16cc04b810d00ea)))) (q (q (q (w 0x1bbc00284350d22 0x15bc3e1410b82ca 0xa9c086871300c2 0x1aec04b834b07a2) (w 0x13dc2ac8c5d0a5e 0x10d4348800f0ae2 0x4de00289f508f6 0x1d43e184190add)) (q (w 0x317404b810d00c2 0x28bc00182a701da 0x130c09b86210042 0x1a440b280e10216) (w 0x38600c8005086a 0x43403a812b0f7d 0x1423d89f50986 0x28a085c325012e))) (q (q (w 0x9ac19689f50516 0x1423d810b02be 0x1d408c87be8217 0x84261810d0006) (w 0x25c3488005086a 0xcb407f80028233 0x8408c815f04d6 0x1a4407083250216)) (q (w 0x6600c8005086a 0x5c00680130005 0x335408488c4801b 0xc6c0dc88168027) (w 0x126c07988c5136a 0x10d4348862706fe 0x3400c4017800a 0x107c6978f188033))))) (q (q (q (q (w 0x3c3018645080e 0x1a4400b816513ea 0x1430d86ef086a 0x3c64190806881c3) (w 0x5942f087ef01a6 0x10d4348830515ca 0x180c3228407000a 0x1a4451782a7001e)) (q (w 0x2aea085c00d0456 0x466068831b05b6 0x38400b89f50215 0x8a415380050a72) (w 0xacc30d8691145e 0x26d2070c00d0032 0x6e44ee810b954a 0x4c1028321063a))) (q (q (w 0x1a644868183004e 0x3844318869060a 0xb7415382290456 0x186c29c82b3145e) (w 0x1bbc34886950032 0x22c00740e1801a 0x6a43378abb19c6 0x27d417680030252)) (q (w 0x1a4421a8d9b0986 0x8a40ce8245001a 0x14e4045c2b3145e 0x1a4407080190c36) (w 0x1782070c00d000a 0xf4c1e88ae50232 0x27d400786030c8a 0x23ec15385ab002e)))) (q (q (q (w 0x28bc11485730dde 0x384159861b0d22 0x387c00680050032 0xacc51782290ae6) (w 0x6430d80e10d22 0x32200bc00d000a 0x364c2ab8587039a 0x5c0454119801a)) (q (w 0x3842d580190c36 0x5e00680050d22 0x6610884b10a91 0x118200bc6f5002d) (w 0x35c378408b8d06 0x1dc6ab8a2281af 0x1c2c707809881c3 0xe1c5c8827701ea))) (w 0xab42df816501c2 0x38644380998522 0x95c6ef002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,9798992004),(2,17114497145),(3,2040039),(6,163),(7,14631420108),(8,66498779175495411220709428),(9,68723637919765),(10,123709689569484),(11,1148539965199556648),(12,37782621617138756137476149),(13,477438191860097044),(15,1013389640147730472),(16,9076798001593970188423),(17,46732801024005),(18,3390080791251400998552736499807782449195302917),(21,4630945797),(22,81922811281449),(23,139649050722388),(25,1013389639879270440),(27,163847),(28,73753035317191154599231637),(30,1382790499314526388742070898432938070023749638),(32,77077212323192360237850656),(33,3763586197732286857220),(34,126458937704550),(35,2535563675180585094608254679531524),(41,218255205777426),(42,136901613223976),(43,69825498259473),(44,40878406091895764278397132244477444136),(45,981897982155620454),(47,572023680042459177),(49,963886877013647444),(50,66527433515093),(52,1807988108998335414281),(53,91880170278820815613009925),(54,64382863780206538440220712),(56,954832948380508244),(57,2751643665),(60,79723788034088),(61,79723788017704),(62,75325540171817),(64,534855081420106551980709978150),(69,8449581681490282053765),(71,144296673259818647136000778128684145065990),(75,262151),(76,544993835538096169),(77,32039928803547739469381652),(79,8523726907),(81,40545875969112129981177812922989158440),(82,32040113293508673926430737),(83,1121518367436087494),(84,631418940612836207009224458385),(85,9076843046387410673871),(86,77078245444445487419154622),(87,544991085953605639),(89,1035951616199139381),(90,262474421304581442576174030869),(91,14905446649746761883698),(92,4685936918816468164630),(93,140202765942880),(94,155037179535383),(95,123703179010133),(96,15436669071),(97,459414994304696340),(98,584377824689692690899568074804),(99,1819512527802212389),(100,5172623589183318235867086624931892),(101,127008962699471),(103,1148544363515281623),(107,68726590709801),(111,4464566976134622248968),(112,9297717526030371430441),(113,314467599062801946743958192132),(114,14295408774),(115,117107988783156),(116,10000310324),(117,828752501322260532),(118,631418638971776185203910148136),(119,117107988668468),(120,8523413693776159121509),(123,5704687633),(125,68725852823612),(127,9408771810685399113780),(128,8449401510561984184360),(129,12013690932),(133,218256615194628),(134,5172564159292846051703710837440518),(140,631423777976501805285156225064),(141,58278277283862),(145,972894630654926900),(147,123709488275508),(148,7859159749997756579892),(149,77077212323143434654982197),(150,563003285842657312),(151,46730720731144),(152,7674638256168252833927),(154,77077212084469148891095092),(157,69827176079407),(158,69827377766453),(160,53332153065504),(161,574473395282612384192801513524),(162,2576128493781839105661245761847302),(163,1004423675800354956),(164,4612163447820537733161),(165,9408699754191275466804),(166,8228184702363708260488),(167,53332153114692),(171,549702807765550169407727108216),(172,743151120033816644),(179,4686036002956273893393),(182,8302034753247350751377),(184,136904231059552),(185,563003284903133229),(187,119860929085644),(188,74357129229057803178983462),(189,7563885725885284810792),(190,68177841971287),(191,959370085729984564),(192,563017027187785773),(194,314474552821523216356222607401),(198,4686036002956609593431),(201,3984965149814423920645),(202,120960977658043),(203,9150242665829321605160),(204,2535600813986300352799561926983684),(205,1108007568621101203),(207,14228693133),(208,125905692565544),(209,90718635196456),(210,125905154768936),(211,125905155432488),(212,138000320208948),(213,125905692565556),(214,125905155432500),(215,170158797699029968924747815348386838790165),(216,118761685901447),(217,1026915284114505769),(218,1026911433608568873),(219,97926828761958441661038596),(222,572025878998720534),(225,2576128494387962222432444892839954),(228,572015433638223912),(230,127005338427432),(231,127004801294376),(232,9076838540037728886919),(234,311994441428738269417878962194),(236,136905774579753),(242,1824011181103300612),(243,55528894357545),(244,47833453936662),(245,9002979499001959817349),(247,5839044670),(248,37782843009597784772223008),(249,73752592410659409078820916),(251,8388976657),(252,9002984003701568512133),(253,1148545463831027751),(254,68726255427661),(255,2535600813381837659193620312621077),(256,98531291680774055686422596),(257,6789194543928124440613),(258,8560118009300832780328),(259,95668719894569),(260,73752887684684622807548052),(261,8560118009300832550952),(262,8560118009300698333224),(265,1026938368556703785),(266,572025879267123253),(267,8781713154505847472168),(269,574473397570256365454703108148),(271,604184865318429890645330722853),(273,8302025743299115614368),(274,8053940326),(275,123709421158524),(276,102266259734690),(280,2535600813381837659193616755736580),(283,119860458823823),(284,1139477233024032821),(285,53332421566486),(286,2150192940346177625495452982542404),(289,314473646126955815360006520848),(290,14295408692),(291,138554371768461),(295,218256615145492),(297,262474420308416722501153996804),(298,572014334193319983),(300,3557064724),(301,7449518127),(302,70126146885093315647807548),(303,631425288912419899384035377314),(304,8117414157132810461236),(305,8449599695888791535749),(306,1148544913941979177),(307,69827377815599),(309,15033565217),(310,9002857887516893413428),(316,8322211925),(317,139102516093015),(319,97318524297256),(320,11879702568),(322,1031422182813761588),(323,11879686184),(324,8707709974639616860300),(325,11879456808),(326,8523620439),(330,3557064723),(332,981903480318443653),(333,12550823988),(334,1040457422635442381),(336,1112490274037334068),(337,116556286443604),(338,69827377807413),(339,102266460979240),(340,4161183751),(342,29140413915141),(344,29139205685253),(345,1148544913472086056),(346,990910679573217332),(347,609133602644441471966393999392),(348,8449613206687674122437),(349,2535563673971511890220261885747232),(350,10133774368),(351,846777896022474804),(353,9002857885867223187508),(354,9002839868169239298100),(355,9002857882567748780084),(356,101166680678452),(357,1013431426019287174),(364,1031448572635545640),(366,16644513845),(367,16644513833),(369,436900845532217353),(370,4094124054),(372,69827377815639),(374,103915527094324),(375,1098998720098902164),(376,216057591799814),(377,1040449721154461736),(378,38388006936221645636354089),(379,4026867729),(380,4612235524109293625421),(389,37480611392548597437677612),(390,12685107252),(391,139100906020916),(392,139100905914530),(393,74357940935341591244529716),(394,16980090932),(395,38085258972476226283339822),(396,68726725238869),(402,1035951067718557792),(403,4685950433464244674601),(404,31435760893004823614644245),(406,9408839364679943987252),(407,1013431976446238865),(414,9372080965826292457557),(417,8117540287062052216884),(418,1044961021927202980),(419,9372081014205542219836),(420,604181237950540160848691888180),(424,567510734566326359),(428,56631493320757),(429,314474552821491685660534865982),(430,14647165200672710238212),(431,1031443076219510932),(433,9076870068535266418775),(435,116561924366468),(436,125358017388676),(437,14647174209518815985668),(439,4949452701289053853514785641652303),(444,68725651185684),(445,140202765910112),(451,2751725590),(452,5172628536712161275826427070169222),(455,2535563675180585130640901398667282),(457,38387970042701608487485462),(458,309521885748574968614087933996),(460,1144053407936053374),(467,12913153249393488019533),(470,1837526928123871308),(471,67076048461901),(473,1148536116775272598),(474,136903425523796),(475,932334193106534532),(476,139102583242838),(477,32038674240281149647765508),(478,74357424381469331945603206),(479,68726725271643),(480,604168542421333481862440976436),(482,626471412470813048267707555908),(484,1139537714687484116),(492,1139535514053419196),(493,11073806377),(494,7674683292164526555269),(496,71334445664062866655125668),(497,9335043405928150999180),(505,69827109380183),(506,139104663568484),(507,1144031958868131872),(509,4021840609816753848364),(510,20771662150584470628220521474433597484),(511,1121517267924459716),(513,9408807865323961450646),(523,137453853434069),(529,13429792686745225437225),(536,382851052866904087),(537,14351972260597132320786),(539,1022420481855356980),(543,77076695575638383357132852),(544,38388006936211196383404064),(547,1040457422299242536),(549,16712114228),(554,70126147029240944149037108),(555,9408879927867479441540),(556,69826371182633),(557,4161118240),(558,3557031941),(559,9187586560124268249128),(561,274854729018971232707811794950),(562,1139533865390080096),(563,9187451444438664134793),(564,1121519458960449556),(565,572014334193737775),(566,572025879267164220),(568,9261364524272049627284),(571,16980549684),(572,139103053660244),(573,16443416628),(574,47834259382294),(575,1819512526862622758),(577,16443547700),(578,3210111799784886149124),(580,8523409190731657134287),(582,16712015912),(583,9076870068535266394199),(584,2576135922632550353235091686539308),(585,999917878962077846),(587,4095636601008770613294),(592,1148545463832264791),(601,8523395679932774629508),(603,527422607731875327527758118964),(604,77078245480472634096861318),(605,9002839868169843277876),(606,4095636603756207259692),(607,1022418281489924148),(608,38387896237737854114316332),(609,14429610036),(610,9076838540038198648975),(612,69824827531343),(622,37480611550193828399530060),(623,4705979597358883394684320961953832),(626,136903559790678),(628,314474552821491687309802381374),(632,544992186538917895),(633,4021840619162602684460),(634,6509740049),(638,1010196854899893411803036221484),(640,7859236316688711581841),(648,136904835899432),(649,121510330744965),(650,15638241320),(651,137454054760658),(652,128108608659496),(654,1117016417612955768),(659,9408956492909435781240),(668,15638257704),(669,74357424422003927817052366),(674,69219046921744689315553428),(675,1108012517094187048),(676,68726724976693),(677,6510067760),(686,76473339781261803480842292),(687,5111776354629818030010408486535272),(688,68916889244808477129572404),(689,1026939476591665204),(693,7859141735599918301236),(694,1062975419294580776),(697,1040457422299570216),(701,1062977070777794724),(703,9335097462319832473640),(704,68725651234869),(707,127008962355252),(716,8117540287063797047348),(717,1076485112491466790),(718,1031425481684066356),(721,1071984270166769830),(723,1148515222631358516),(728,463926291520200745),(739,1008859098793811989),(741,9408839381174766108724),(750,66527634972742),(752,68725986803765),(753,5838544903),(754,32040076400018327283007504),(761,69823015378970),(762,1639370194458083372),(764,5838807047),(770,1148513574035144756),(772,8449626711987856973876),(778,1112492474402766900),(779,1648378493358686254),(789,74659729681894428019818548),(792,139102516609076),(799,468427692728123400),(800,1044961022799355956),(813,950360687451996212),(826,574473397238435683150463270964),(832,8560320691626237272116),(844,8389042212),(845,8523161617),(847,1139548706783264820),(849,71939794170730649237487668),(853,9187478468785342161058),(858,1139536064412590180),(863,628949711360505988119847649435),(866,1130504672546816052),(875,5838807072),(883,1139528917520515124),(884,55528894382125),(897,216055242866692),(898,981902380337037398),(900,1751958533056086060),(901,222652312633348),(902,224851335888900),(903,846779545021481100),(904,3350799),(905,57181114761233),(909,3186971),(910,1044962115666501694),(911,3350811),(914,3252517),(918,986405427121127564),(920,455599717226260582550557196340),(926,1819512527466643500),(927,1842030525603495980),(931,572025879132758024),(932,56631627399209),(933,1139534415213011140),(934,262472306053440099686055247892),(936,3318085),(941,3285319),(942,69825900912662),(943,30830781623002576042762246),(944,1806001730732277836),(946,1783483732595425356),(947,262473816841743702751833014276),(948,66525151658025),(949,15052948535398095282194),(952,3318097),(955,3099363781346339233798),(956,123709488275664),(960,3318111),(962,74357719601440902302318798),(983,1098981124422664244),(987,986405429000274068),(988,1062976521022120100),(994,262474118076930293647676858374),(998,16979255381),(1000,9999556640),(1001,12684369982),(1005,1842040974185308206),(1006,314474552821491688409179734076),(1009,314474553374939051013309825046),(1014,1139534415213011077),(1015,6510051376),(1017,1121517267924459668),(1019,1121518367436087446),(1021,138552828133500),(1034,887265758219247657),(1036,1148538315999994006),(1037,32040260898990309553471508),(1038,2535563669437486587763303213531156),(1039,9371959417022582866041),(1041,8486515701484524347494),(1042,8449599695888791928980),(1043,1139537163924217958),(1045,1117012568181407864),(1046,1787958190533558276),(1047,1139533865389334624),(1049,1144039658134085701),(1050,465521069196382937781298036788),(1051,1116972980930379896),(1052,1144039658134380649),(1053,1026937271394050132),(1059,11207688214),(1074,554003234286264358),(1080,563003284902903825),(1094,34088887427113),(1098,32039854985043496782700550),(1100,1139548160517644476),(1101,1139548160517644349),(1102,46732801212438),(1104,69827377741886),(1106,8818480503926320889992),(1107,459414994304696352),(1108,1139547059529613432),(1110,5704745013),(1111,468430990793293846),(1112,56631157776406),(1116,1071984270166614182),(1117,5838733332),(1119,26642366473),(1120,51682885484566),(1121,136903425753172),(1124,9408839395470833500310),(1125,1067469668241670228),(1129,32040076422541273759072332),(1134,8523825246),(1138,139104663568468),(1139,32039854985043497118449708),(1149,1135032458745421929),(1151,69825498669118),(1154,1148544913942167758),(1156,68725986992208),(1157,136903559987286),(1158,4026966036),(1161,69827377725500),(1163,8523218976),(1164,8523235366),(1165,69827377725493),(1166,10000015401),(1169,4686036002956609306684),(1171,6510272553),(1174,68916446482411162749247630),(1175,8523595814),(1177,6510329873),(1178,32039670540121858879045636),(1182,69825297104934),(1183,130304812490874),(1185,4026966052),(1186,468430992672440327),(1188,563005485268770898),(1190,16980336855),(1191,4161183782),(1195,81919790981188),(1196,130300517498972),(1199,5839142982),(1200,468430990793490473),(1201,8523259942),(1203,8523227183),(1205,572014334193483817),(1206,9076838533990616522902),(1207,53332153065494),(1208,68723637968928),(1210,936845489248256136),(1213,6308945990),(1215,12013527078),(1216,1108005919353659542),(1219,1144040757645729833),(1220,55528894308390),(1222,4990007617582793113794749319684128),(1223,69827377856604),(1225,8389304373),(1226,218254266122244),(1229,55531511914516),(1231,6509723656),(1234,1148539963320828054),(1235,544991085953859592),(1237,37782843027612184959664169),(1240,1026874047126208553),(1242,3557081110),(1244,123709890871429),(1245,9371972926716181389353),(1246,55531914207237),(1248,57177826205734),(1249,55531511914549),(1251,468430992672677956),(1253,5704687652),(1254,139654687867004),(1256,553977392339886100),(1260,68725986992181),(1262,1783483730447679532),(1264,68726725247027),(1266,16711139452),(1267,1121514519011033236),(1270,5839044646),(1274,17114554581),(1276,1139538264443338916),(1279,76473561164703735578198178),(1282,468430992605569092),(1285,34088887181333),(1289,68726255165481),(1290,5839167558),(1291,81919790981202),(1296,53332622442513),(1297,2751725588),(1298,8560320698775009263749),(1299,71939646587759314225987749),(1300,139648782286864),(1303,1148553160883421371),(1305,9076811516241478590614),(1306,38085074455495893823635532),(1310,139654687866976),(1311,9076843046387410083975),(1313,1121523864994226360),(1315,314468809833471633321160417312),(1316,4058752127208035762198),(1317,936844940499099784),(1328,68725986926624),(1334,1044962121573064870),(1337,1040457422433992870),(1340,495453140528439334),(1342,136354542370936),(1347,9335151509363249086587),(1349,8781650092566125265041),(1350,56630687997974),(1351,1139534415213011092),(1353,69827377872958),(1358,127558852010071),(1359,69825498677327),(1362,26642407428),(1367,11207688245),(1373,1148555359436914878),(1375,15053020599039849799758),(1377,9371972879434899955765),(1378,507923),(1379,53332421550148),(1380,572010485097603104),(1381,563003286044188704),(1385,97926828761958442332684358),(1387,1117015317564457080),(1390,55531042111529),(1391,139103724937380),(1392,574474001959604417141375287428),(1394,8389042196),(1395,29139809861637),(1396,563003285440167968),(1397,56630687809577),(1400,8389484636),(1402,68726054076475),(1405,9408965508355497582782),(1407,1117010915222388856),(1408,69827176046639),(1409,74357129228999522687541286),(1415,4575283472122811891761),(1417,262472003489934794403223273493),(1418,68726255476821),(1420,224853684822022),(1423,8301823051074750234764),(1424,3099287203109908037636),(1426,468430992873914404),(1428,1026879545892315177),(1429,139654621560957),(1430,68727664525357),(1432,102266460979345),(1435,3837386691975785865248),(1439,8389361723),(1440,69827377455136),(1441,572024229395554336),(1442,8523620412),(1444,37782953708079925550268453),(1446,46731391803397),(1447,46731995906053),(1450,468430992672809039),(1452,14610393321811267543116),(1454,486445941273698372),(1458,4575283473772683313201),(1462,9003002018100078477460),(1463,3099287204209620992004),(1465,8523595835),(1466,468425493906563080),(1469,3911115114327367581728),(1470,1819512527466668073),(1472,8389091360),(1473,12684615777),(1474,108312969494662),(1480,2751725575),(1483,69825498570784),(1488,468429892288651341),(1490,1144032512986611838),(1492,572024229395554366),(1499,932341890627543180),(1500,127008023109777),(1503,224855832305670),(1506,68725584339004),(1509,6912622639),(1510,468427692862636064),(1511,53332018831392),(1512,614092616688596178395094204566),(1513,57179973910569),(1517,74357129229057803178737672),(1518,116004651442244),(1520,37480611536681379847323724),(1522,50583642480708),(1523,140204376555640),(1526,7674638256168252850309),(1527,73752887684684622807072900),(1528,55528894308372),(1529,113809185407112),(1531,8523849822),(1533,108308875231240),(1536,604183655986736918782690312340),(1537,14942434715138039472204),(1540,136903559970902),(1549,136903425769556),(1550,69827377872990),(1553,936844940499099788),(1554,140204644991072),(1555,262474420308403212803259908100),(1557,68722496970784),(1562,53332488675413),(1564,563007134804754509),(1565,1099008066954502308),(1566,52232909922372),(1569,9076770979996407218326),(1575,69827377619015),(1578,563003285842878496),(1582,126459139006569),(1583,1013422626436186257),(1584,9003002018649834406021),(1587,463926291520102436),(1588,6509740052),(1591,53881573187643),(1593,4095636594410358423596),(1594,6912548900),(1596,2147647505),(1597,9076770979996205965462),(1600,8523317280),(1602,3154378774),(1603,8707908164912011403409),(1609,1135033558257049705),(1612,6912925758),(1615,69827377766487),(1617,9298203975271857487959),(1622,8523235350),(1626,68723033915428),(1628,923334691372802184),(1629,1144038011215790096),(1632,572014334193623081),(1638,9335178535360133562461),(1639,224855832395784),(1642,68723637919776),(1648,15053020599040051159118),(1649,9408884439714182652111),(1650,477434893057040462),(1653,27448221728),(1657,563000534513369133),(1660,56631627538473),(1664,6912925781),(1669,262470492332660276116754890770),(1670,5838807060),(1673,572025879535558743),(1674,68727664844845),(1675,69825498636373),(1678,6912925715),(1679,468430990793498671),(1680,4094124070),(1682,9298172444576438665340),(1684,1144040757646008425),(1689,1135033558256771113),(1691,563017029335531597),(1692,6494042131851214160008),(1694,6308945958),(1698,14757823148216879308818),(1700,1040455223477985427),(1702,69826370846742),(1706,53332622811168),(1708,30829305680793252013326340),(1709,32038674249289996760563716),(1710,17046528094),(1711,1134986279256858705),(1716,1819512527600820256),(1719,31435797989182994966487072),(1723,1135026966690889852),(1726,14610298741271156154444),(1727,1648378493358686257),(1728,32039855016569794759639046),(1730,262468980880201815603684622340),(1731,8389492795),(1732,5838979125),(1735,572025878663061566),(1736,69822142816288),(1737,140203236565158),(1738,9076870068535266394247),(1741,9076838537839242788999),(1742,56629010014249),(1743,544992182982221832),(1746,32040334510303126428467204),(1750,3911124121526621863942),(1751,69827377856572),(1752,116561924366485),(1755,262474420308416725801299705877),(1756,6510313552),(1762,68723436593188),(1765,468421095188398085),(1767,8389484597),(1769,8523825262),(1770,1040491),(1773,499956188252192790),(1774,53332018634793),(1776,2150192938532788860042512506683400),(1777,7181320242),(1782,140203236565190),(1783,123709420404822),(1790,1099008066954502340),(1799,222108462866476),(1800,18112131077400955559801738128393388038),(1808,140200551743650),(1811,1819512527668027438),(1816,9335043388883439091857),(1818,418881500093194260),(1821,37480611550193828399554638),(1829,10773348932546904498180),(1830,57180846399558),(1831,9076843046387410395302),(1832,1117016417478754424),(1833,6510313489),(1834,136354542354552),(1835,139104864944248),(1836,136354542321727),(1842,468396903785177096),(1843,138555176239228),(1846,140204376522848),(1847,136347898544224),(1848,180241),(1849,52894267924096489921495044),(1853,53330340814865),(1857,8523259926),(1860,1044962114592628775),(1861,1112516666678870180),(1862,136904231075936),(1864,309517049787042102961060036652),(1865,8523538485),(1870,139104864895072),(1872,544994385696464934),(1880,222656809050118),(1884,10773348945741916471300),(1891,32038784961280735921094660),(1892,52894415723250505335914540),(1893,6509895700),(1896,163857),(1897,9335151509363719110844),(1900,125358352932996),(1902,9371972879436846129237),(1903,4058752127208035762239),(1905,53330475081745),(1907,1031444175731146949),(1908,6510067772),(1911,69825095983126),(1912,69822545518633),(1914,58830852235349),(1917,55529364168745),(1918,454892702644117512),(1919,136349106503689),(1921,8781650092566125076551),(1922,138555176222816),(1923,6912925737),(1932,609133602644441471966393925640),(1934,116557896908809),(1940,1035947775090065607),(1942,2147663877),(1947,140203236565127),(1950,123315045764145496264917068),(1951,32039928803546090067722260),(1960,1139533859148005463),(1968,8523726870),(1972,15052975561944064507982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752834 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da43b2804706b9 0x298409680d30812 0x288c57382b70082 0x1a441828165070e) (w 0x16fc00284350886 0x1060958dcf002e 0x21a400b886301ad 0x322020c6ef0082)) (q (w 0x3b9c00785570c12 0x56c20180c10126 0x11ec21a86910936 0x3fc0f54047801a) (w 0x32e2064c16908f6 0x8424d800f00a2 0x169c0648003020a 0x11a095c15f04d6))) (q (q (w 0x366c082849b0152 0x169c0b480c90006 0x27d426184350d22 0x25c0864047801a) (w 0x10400b80770b7e 0x1a4426189f50256 0x340028041086a 0x3b9c41240178dea)) (q (w 0x5e29580168083 0x1c9445f8e4b0529 0x8c2848b590ece 0xe5c6c2402380ce) (w 0x90a054c53f0812 0x2c2064cb4102ce 0x253444940b1846e 0xf94204800f15d2)))) (q (q (q (w 0x114451a82e2821b 0x43479f8935099a 0x1f2c14581691972 0x37400b84731116) (w 0x1d40378061179e 0x3bd4021410d80ce 0x24341b680230bba 0x3cc5e784ff0926)) (q (w 0x37408b806f113a 0x8c6ae80a88047 0x45c0378067021a 0x8e00b80dd179e) (w 0x25420c828b12e9 0x18fc00780611e3a 0x212c5f0894d0786 0x20b41274095908a))) (q (q (w 0x29845ac809708ba 0x8c00b884d108a 0x5a465c80b08153 0x4541588aa48163) (w 0x2d6414580b100c2 0x101c208840d0f76 0x212c04a894d0a82 0x211428485030152)) (q (w 0x1a542558023109a 0x237204ac0170a62 0x213410a8be10d5a 0x14f46aa8845002e) (w 0x8c04a853f0812 0x8e29886950956 0x32e40588419001d 0x59401140958516))))) (q (q (q (q (w 0x1b7c4e886e48047 0x4362bf89fe8153 0x3ae2095ced313f1 0x3e40f287270b72) (w 0x3740b28c6908ba 0x19f4086412d8046 0x155c42588cb0792 0x5c42682a5001a)) (q (w 0x210c34985570a8e 0x4b441d85b30b72 0x291a011c0230b56 0x436281840d0a6e) (w 0xddc24d8d8117b9 0x3774011412d86da 0x22341548ec6826f 0x55a0a8cef10646))) (q (q (w 0x3403f80831c42 0x56e6758ce082af 0x5a404a41678a12 0x1f2c0bac061012b) (w 0x5d43e34187822e 0x25340c4ced1022e 0x72e37b80dd033b 0x74e284860f0dc9)) (q (w 0x15fa0e5c1650395 0x17ec36c89ff0cce 0x34188887307ea 0x76e19188fe83af) (w 0x10640eec7130f8d 0x25344158625042e 0x14542fd81d70502 0xf2c1e78b5d10e6)))) (q (q (q (w 0x74c0ed8be10786 0xc8c44186c110fa 0x132c0e586ef1122 0x7b65cb8be083bf) (w 0x2ee41bf8eff17b5 0x1a4c4a68ad71056 0x76c0f681f58786 0x10d444186c103be)) (q (w 0x2124377889102ca 0x220c0f641df8396 0x83e51087c683db 0x2bfa108c25118e5) (w 0x126c4fc85770076 0x320444d865f0cce 0xa0431286451e52 0x16bc43981d70bf6))) (q (q (w 0x1bbc448843510fa 0x25344158ad70b56 0x1a4c0dc81788077 0x20ac01d837f14da) (w 0x10d4191894d15ae 0x16ac0b286ef1122 0x239442481df0786 0x7b201dc4cb0396)) (q (w 0x1bbc448803b03b6 0xee0e581650d82 0x5e61be82f10ead 0x5ea01dc6f70075) (w 0xe840308eff02d2 0xa9c101417b8112 0x72e006832b196a 0x2bec31986370415)))))) (q (q (q (q (q (w 0xe2402e80510396 0x20ac0bd8aff0766 0x1d941f2840906e2 0x21cc2d7845d132a) (w 0x220c29886570d06 0x34c295809705ba 0xa4443e89f515ca 0x16bc1cd405d82ca)) (q (w 0x10241b8804110e6 0x2db43b2834b07ca 0x17406880d9132a 0x25c4fa8ae501a6) (w 0x212426784d71106 0x223c26a887d02ca 0x17644884cb0076 0x32d40c18aaf0409))) (q (q (w 0x2a94029417b8522 0xc8418e89dd00a7 0x2b9422e80d302f6 0x594447888305ba) (w 0xa9c114822b0a72 0x186c2958a2f0566 0xec448869100ba 0xec447813d001a)) (q (w 0x5ee28c857880bb 0x306c3f980d115c9 0x4f402e84d50996 0x6841f0857a8397) (w 0x3a0d0c2870bfe 0x2f8429485230786 0x1aac19181d311fe 0x21fc44384cb0886)))) (q (q (q (w 0x56a0ebc00d000e 0x75c425832303a6 0x1c43f888702ca 0xec02e81cb13ca) (w 0x32c14e882a8077 0x56e44180d680bb 0x306a0e5c91d0fe5 0x75e26581cb09aa)) (q (w 0x62c08b80d30385 0x16dc03b81d7030a 0x56c0e582a3108a 0x594265803b09aa) (w 0x61629482b882b7 0x107c0688c231c61 0x83c08b8169010a 0x3c006807702ca))) (q (q (w 0x25340b2820f1772 0x14240fa8be08387 0x1bbc44881c30a06 0x220c01d84cb10fa) (w 0x223c21a844302ca 0x6d414441c382b6 0x308c0c2831113fe 0x214300841f07c6)) (q (w 0x14a456b816903d6 0x59426584ff041e 0xec0ad888f0cfe 0x56c5f341b5801a) (w 0x1014028807c8397 0x27420c86250162 0x38c402082630506 0x21ca020c00d129a))))) (q (q (q (q (w 0x2db4020834b0b62 0x132c107891d0cfe 0x70c0da888f02ca 0x2f4a020c03b02b6) (w 0x14cc2848be10796 0x72c44880410a06 0x56c441803b0b6e 0x2122020c1c30886)) (q (w 0xec02080519bba 0x6d637b887e8083 0x70e020800702b6 0x1bdc425881507fd) (w 0xec0ad80410996 0x6141ff41c38386 0x132c42588750d56 0x56c02086f7001a))) (q (q (w 0xee01d8ddd0386 0x13fc37d8bf710d5 0xed400686ab0de6 0x132c37b80419e0a) (w 0x69c000415b8076 0x1bdc4c98f048003 0x105a0adc03b02b6 0x1054415853b0cbe)) (q (w 0x160c28d87790836 0xec4338849093a 0x195c20b41a782b6 0x146c2598c610532) (w 0x132c0d3887d0912 0x219c424849d086a 0x69e006815b0076 0xee0ad803b1d39)))) (q (q (q (w 0xd6a0e1c0790005 0x264c0d341cb8646 0xee0ad803b111e 0xa8a0adc16318f1) (w 0x9fc69c41a79b3a 0x21fc26a884283af 0x77e19e884c83b7 0x7ae1b883771129)) (q (w 0x1a4c6cd84470005 0x1a4c6cd41ed886a 0x554060849a83eb 0x10ec28b81210cbe) (w 0x13dc273800e8183 0x10347648e308407 0x150454f87c70a06 0x344418e530a7a))) (q (q (w 0x3445a2830305fa 0x223c27c894d0312 0x6260b2803b1236 0x3c57f8157176d) (w 0x5a4058806d00f6 0x13fc203828b13ea 0x394c29e85410f8e 0xde406881650076)) (q (w 0x62444886ef111e 0x672036c8670076 0x276444780dd02ca 0x1b6433806d1092) (w 0x2c60368ecb10cd 0x14f42a08a9f0219 0x220c01d86ef1122 0x1514007410d82ca))))))) (q (q (q (q (q (q (w 0x2cc45098bb710e6 0x27d42958157134a 0x1f1c0b4891b1122 0xc141c38e7b01e6) (w 0x59401d810d111e 0x219c05880d1001a 0x1b4433805100da 0x1b6006822880a3)) (q (w 0xbb2058c00d0621 0x341db410d801a 0x676006856a8313 0x1812105c00d0b4d) (w 0x347184215801a 0x8a600684b2843b 0x97a11ac00d1c41 0x345984237801a))) (q (q (w 0x97e0068456847f 0x4d2008c00d0021 0x3425b4135801a 0x9a6006843e84c7) (w 0x137a13fc00d054d 0x340a54283801a 0x3600680ec8297 0xec37a89131121)) (q (w 0x3b6447830500a2 0x14607686f900a1 0x1b2010c66d0041 0x3b60eb80b10e1e) (w 0xc8c67588ff0759 0x622144c165050f 0x6140cd81898362 0x224c4ec884c8337)))) (q (q (q (w 0x220448d887e8363 0x2d1438580b6853f 0x44408b80f500de 0x59404b8893110e) (w 0x3b9a037c3790522 0x279c04582ef0336 0x19dc346806f01a2 0x2de003829f093e)) (q (w 0x21ac088c91b1e09 0x1bec37b80b70337 0x220448d81b4816f 0x2d1442641b5800e) (w 0x33ac55f42a7915a 0xc8c6dc88ff03a6 0x5944258893110e 0x6d415386f7060a))) (q (q (w 0x1bec23441b5816e 0x2dc0da883f0b8e 0x7144b140b78df6 0x2d140dac70b1c4e) (w 0x25c037845d01a6 0x1c14f8165110e 0x39c43e542af9236 0xef45f980f30563)) (q (w 0xd400481f90a26 0x3444f387f317de 0x1bdc14f82af00de 0x1c21a849f0cf2) (w 0x270c42140358d1a 0x5d43dd406f90da 0x5d60b28ed1022e 0x25340ba80d30369))))) (q (q (q (q (w 0x5d60b2809708ba 0x5d46dc840d0511 0xc8c03782a703a6 0x21144e1886e80df) (w 0x2dc01a800700de 0x1bc561884c80df 0x212a037c0b7006a 0x266c43a41759236)) (q (w 0x6c40ba89d901ba 0xd605b803500de 0xd437b86fb0335 0x1be37b8050806b) (w 0x34410482bd18f5 0x10d424f86791446 0x14401a80b70d1a 0x69a0bac1650076))) (q (q (w 0xd41918ecb01ba 0x26ec02881750076 0x14401a80b702ea 0x1bc08841758076) (w 0x1be0ba80510076 0x110c02884ef0081 0x5d4037886b0df2 0x26ec37b81108083)) (q (w 0xd405b81750082 0x144379803b00a2 0xee28e816c806b 0x5ea020c65708e1) (w 0x267a028c5570d06 0x35f41d688bf1632 0x1be0b28c550a0a 0x223c72b828d10b1)))) (q (q (q (w 0x3f40d78cd4816f 0x59462a830515ca 0x446441803510b2 0x5b603080951dfd) (w 0x2da0bac1970129 0x2de01a88670222 0x44601a8e9310b1 0x29f20bdc4971839)) (q (w 0x87205bc0b70222 0x1454000411189f2 0x1bc0b989dc8003 0x2e0406c80d3132a) (w 0xa4445d80971796 0x252037c165060a 0x5ce03d807f0e5a 0xd405b813d1811))) (q (q (w 0x66e37d884e827b 0x242c01a80b7027a 0x2e201ac0b7006a 0x1ec0e140b98a0e) (w 0x5ce0b98002827b 0x1f220d3ce930069 0x6be0308075012a 0x21ac1b9806f12f5)) (q (w 0x69c4f288811116 0x2dc37d86f3000e 0x1bec4304035806a 0x27743e2810a80df) (w 0x282c15540b7812e 0x24cc27f8f188217 0xddc03383a0834f 0xf9c02481788363)))))) (q (q (q (q (q (w 0x2db41a5876917a6 0x37441f867f09f2 0x16fc511811501a2 0xd44178f5100ee) (w 0x5e6413887e8093 0x177c2ed8dd31115 0x3cc1b68c42836b 0x3441a581130ed2)) (q (w 0x1dc24e8a8f0e96 0x3d40a841138d26 0x1e6c21141519d06 0x17e40a48b190b02) (w 0x72443041499a1a 0x58c20881a683f3 0x69e0e487be82c7 0xa2c10281b91231))) (q (q (w 0x9640c18ed1034e 0x38a104c5390522 0x2841358919012e 0x39cc08840e38522) (w 0x246419188690552 0x34c07181a70392 0xb7410480d101b2 0xd4148869503f2)) (q (w 0x2184011885281c7 0x8c41e4111806a 0x8220d3c035107e 0x4440d380dd05ba) (w 0x38e01a869501c6 0x12243bc851b0abd 0x127421a86930df2 0x69e37c885a8223)))) (q (q (q (w 0x38c0d381110089 0x2ce05988428223 0x6e40fcc28b0409 0x212c07b89190f92) (w 0xa4412c81830df2 0x1be442540f78a72 0xb7407b80dd0413 0xd434a81110166)) (q (w 0x5c42940b381c6 0x3b440c340f79102 0x152c1268e268223 0x1c2c7078ee9129e) (w 0x1ba44a6811101a6 0x59443b809708ba 0x21ac017889315be 0x44601a8291002e))) (q (q (w 0x110c08883b910b5 0x2172088c03501ee 0x14426886b026e 0x224a088c111006a) (w 0x4de0d380170df2 0x2cc0888187806a 0x215400b81b48167 0x23a059c0350166)) (q (w 0x245c56282a9049a 0x594148832312c6 0x1be401a85b910c2 0x3a047c0351926) (w 0x80c0368195053a 0x32c2ab85730a8e 0x146c6a481ec8223 0x1be442d88fb093a))))) (q (q (q (q (w 0xb840a24195806a 0x684324806d0276 0xac0c782fb08a2 0x10c45689cb006e) (w 0x37401a85b90b56 0x23ec34985570a8e 0x65437c885b1096 0x2cc01a808f01c6)) (q (w 0x20e40178ade806f 0x5c42d40438dde 0x8c435408f9126 0x10c22180050732) (w 0x3dc09b8035011e 0x375401b4023806a 0x3a4c011c0b30046 0x30940b288a6806f))) (q (q (w 0x8c11c80371126 0xd404c8023806a 0x114430403790f2 0x29ca01bc0370087) (w 0x78c3b481b906da 0x2b7c6fe81830696 0x1dc2df867d0bf6 0x2ce04c8034808b)) (q (w 0x38e01a85bf1652 0x424172822f1ab5 0x3bf40df829501b2 0x62c5f881e71df6) (w 0x38c024885f1312 0xd42df8b2900ee 0xd401180450046 0x21540594037806e)))) (q (q (q (w 0x8c01a8037105e 0x38401a40378df2 0x12601b88690046 0x221c14882ad02a1) (w 0x26ea01bc023006e 0xd400b80450226 0x3dc0478049034e 0xde0118035006e)) (q (w 0x5f404c40459d26 0x309401b8023006a 0xdc11c80451126 0x1a4c0884023806a) (w 0x11622e80b6806f 0x2d22024c2a50045 0x344c43140999a16 0x1d40b140b38bb6))) (q (q (w 0xc741908044816f 0x1fbc11685e11b9e 0x1160b283050d32 0x386427801710d5) (w 0xac2071c035008a 0x28cc3bc80f30842 0x1a4c28d88ad109a 0xc1407186f510ba)) (q (w 0x35a071c03501ee 0x12401180e31b9e 0x19b42ab8c0081c7 0x34429685250cb2) (w 0x1406184a1091e 0x186c3478539006a 0x21840b281f08187 0x21aa088cdcf060a)))))))) (q (q (q (q (q (q (q (w 0x12a408880c3008a 0x12401180350d2a 0x2202022c0e308e6 0x7e43e540c38dea) (w 0xb74088ce710372 0x12434a80fd136a 0x2fc017803501c6 0x38c02280c30a72)) (q (w 0x11437a80350092 0x18bc6ca8002808b 0x155c2e087b9144a 0x1146e781488093) (w 0x36da011c02301c6 0x26400c40458522 0x37142a48581099e 0x106c00a40198526))) (q (q (w 0x17d426786ca802b 0x29e4530879703d6 0x42455288650b2a 0x309c12981c504b6) (w 0x34c06c80350b66 0x6c470840998522 0xf3c00c8409140a 0xc046e285490b02)) (q (w 0x37401a85b30132 0x2b4a00cc29101a6 0x163c3a983ad07d6 0x6444a281eb1632) (w 0x250c32386a909ae 0x64184818119e6 0xa4406e80350b66 0x104c1d380a88033)))) (q (q (q (w 0xe8c1cf83710b1a 0x1e0412788bf0056 0x6c4ee8c270ee2 0x2b1411982fd1c4e) (w 0xc8c12c890d12c6 0x37542d9829104aa 0xae01180351da2 0x22fc1bb84f1036d)) (q (w 0x2664ee87510e16 0x32b41548ec70215 0x36414882550646 0x26439e40a981a6) (w 0x16cc05440998b66 0x8c01580351baa 0x99c5a080988057 0x2a605d886a8133))) (q (q (w 0xac011801b030e 0x215400b888a8037 0x2ec572801a8177 0x3ba200dc0350056) (w 0x389c4a187ef018e 0x2a40b280970e16 0x2ec14881871796 0x34c06c80a9806a)) (q (w 0xd405d80188187 0x136c1e38b748033 0x71c3548b190f06 0x1144da818119e6) (w 0x66418e8109021e 0x16cc1488bcb0026 0x34c06c80dd006a 0x2ec00d80c30032))))) (q (q (q (q (w 0x4e01a80230056 0xd200ccf5110d1 0x2d540ea402b87e6 0x22c45248d1f085a) (w 0x3f46c4835912be 0xd468e83730b66 0x4e01180130056 0xd40e08ea1064d)) (q (w 0x2a2015c0350b66 0x36401a80bb01ae 0x8c00d802b01a6 0x8c0098f070026) (w 0x21dc00b88508027 0x8e00283988037 0x3cf2015c0051099 0x16e4428403589ae))) (q (q (w 0x2a61bf8176808b 0x30e3db8501001d 0x31e43b87b91101 0x20619181c10101) (w 0x34e00983151131 0x1a404f858d17f5 0x259c185891905b2 0x116c562828f0cde)) (q (w 0xcec17d8129122e 0xc8c0b288870b66 0x35e00981a5011e 0x35a06cc0130625) (w 0x216c01b887f048a 0x74443f40d78026 0xc03681690186 0x6b414d87c918ea)))) (q (q (q (w 0x10dc02b81830356 0x130c15f82c30c2a 0xb7c068833b05f6 0x120c19180d71446) (w 0x23c42d81650d2a 0x35e14680578026 0x3b7c68e823b03a9 0x16cc1b981ef0642)) (q (w 0x2b8206ec0fd12de 0x145422381190872 0x3cdc6f6868f0906 0x170425040e38026) (w 0x5e44828ded07f2 0x224c02b847301ba 0x49c42d405781ae 0x35e009805710d2))) (q (q (w 0x14541f9871d02f1 0x42e06b832308e6 0x42c44980571849 0x34cc2e08ca28217) (w 0x42c06b805710d2 0x27e433380d280af 0x35e0d285fb0a2a 0x35a085c01300ae)) (q (w 0xb7c31840d78026 0x44e0098695021f 0x16fc5118329070d 0x44c08541198026) (w 0x104069405780ae 0x15422f404189f2 0xf7c1ff40d38026 0x31ec0c2814d001e)))))) (q (q (q (q (q (w 0x3cc4c087f708ce 0xb5c2038d5f04e2 0x10d42db898d0a96 0x127c34680d30382) (w 0x3c140b2800710fe 0x399c1918057111e 0x22a085c057111e 0x35c085408b81de)) (q (w 0x35c087810a81af 0x35e08586f70026 0x102077c69312d9 0x12a42fd8013048a) (w 0x15c44780d70a62 0x10602b888f1d3a 0x3024782828d1ccd 0x10202bc04101ae))) (q (q (w 0x30a020c0570dee 0x60c094405785f6 0x6ec48c81e1051e 0xbec17f821118e6) (w 0x176c6608923165a 0x4c19186a71526 0x4c0d68a2481af 0x43e59580408217)) (q (w 0x39c162413b8db6 0x3242a540e78206 0xc8c0b28b2d1752 0x5c08740c98d4e) (w 0x13d43bb815a8207 0x70a087c0130e26 0x5a404a80ff065a 0x1c14296810f0f7a)))) (q (q (q (w 0x21740b2809713ea 0xd1407084430206 0x4c0d2813b0a2a 0xdc071885c81ff) (w 0x4ec07f85b301ee 0x3f405c818c806f 0xfcc54e88608173 0x10405980b90a2a)) (q (w 0x10bc6f187648167 0x19c2428b2106d6 0x29840a081151e5a 0x8ec06e816518d2) (w 0x2cc033c01301fa 0x2e601b84430082 0x38c192835110c1 0x11cc05980b910d6))) (q (q (w 0x19bc3204037806e 0x28409f8129011a 0x26412182fb003a 0x110c5a089170676) (w 0x2cb40d28515068a 0x1041918ac50d4e 0x3da2046c013048a 0x17a41a383bf0fb6)) (q (w 0x5843de8421042e 0x1ebc13f816b011a 0x120c093824509de 0x1b6c29881a50d82) (w 0x18341338bf71baa 0x1043538dd30c1e 0x1bd442e408d8026 0x4a204cc013024e))))) (q (q (q (q (w 0x95c168828f048a 0x248c17d82ff18e6 0x2cb46ea81a5011a 0x1a9c6e983f10646) (w 0x4c020809917ee 0x4c045408d806e 0xa5c1ba84628117 0x7a459682d70bb6)) (q (w 0xfcc1918dd3195a 0xd42059c0fd0d4e 0xc6c0f740b98b66 0x24c2d1826f06da) (w 0x17fc317806d039a 0x9fc3e580c71102 0x156c12287af0dea 0x4c28a81a50906))) (q (q (w 0x2cc05c80fd1ce2 0xdc04685310082 0x20dc02c882a806f 0x9fc261800d13ea) (w 0x10d424182450f5e 0x14541a285270d22 0x360098037034a 0x18477f828b0201)) (q (w 0x3444840598026 0x216409380370276 0x452006c013006e 0x12a412282ef02da) (w 0x219c07e816508e6 0x16408a408d8026 0x3f40b289ed0372 0x11cc071887d06e6)))) (q (q (q (w 0x340208c9f1122 0x39a02cc03710ce 0x1edc0ba40b38026 0x31e009824502fe) (w 0x16472c8c990019 0x19942d240e3806e 0x20dc12281cf0252 0xcec1b682fb02fe)) (q (w 0x7a2073c01303de 0x4340e685a306da 0x5843e380c70c5e 0x14422380e702be) (w 0x3964071887d0aae 0x3407e81a50a2a 0x360098059006e 0x2a4c4b8874718e5))) (q (q (w 0x7040dd82cf01ee 0x1dc51181150652 0xde00985bf1856 0x36445a084c117ed) (w 0xbc07540518d4e 0x6e41678d930676 0x288c08a80d10652 0x30ac02885bf00ee)) (q (w 0x110c2ad80370b06 0x1b3201bc0130082 0x192c14b86cf09e6 0x9cc19a833705a2) (w 0x70463a8d9f045a 0x49c430405180ee 0x4c0b2805110a6 0x32c122805680b3))))))) (q (q (q (q (q (q (w 0x213c135886308da 0x160c0af804101c2 0x6ec4e040578026 0x2cb417f833718e6) (w 0xc8c2368dd30e8e 0x15c04c86a71baa 0x1642c185bf00ee 0xdc0b280410ab6)) (q (w 0x35a01bc00d05be 0x1bd4277888106de 0x34478385bf10c2 0x186c1b140579a1a) (w 0x1662e0886b0d1e 0xbc05982a10091 0x170454e80590dea 0x594221848300ae))) (q (q (w 0x10468680d10dae 0x3416f80370026 0xb5c1948116806f 0x59403b81c10b6e) (w 0x4ea024c0130646 0x1f1a02bc013024e 0x16dc29580471cca 0x224400680770382)) (q (w 0x11e009803700ae 0x99435c80ad05dd 0x21f402e8ded0c36 0x120c02b8891008e) (w 0x4c1228037001a 0x168a023c03710b2 0x13e03e804f0706 0x2cc0918237144d)))) (q (q (q (w 0xb7c0558ae10972 0x1a3c79b8ded04ca 0x18740858c9f1122 0x155c02085870b82) (w 0x3c0068f0710fa 0x12a41af848305de 0xdc02384730a62 0x321a02bc013048a)) (q (w 0xa84237819d0aea 0x91424186630cca 0x81a02cc0130b82 0x365402785a11496) (w 0x434061404f8f0a 0x164027861f0c3a 0x1cc0b587c70842 0x13bc12280fd05be))) (q (q (w 0x11cc2ab85c10216 0x3c1c43e805710ce 0x4c01b800d008e 0x130c0c48202801b) (w 0x22c0098435056a 0xa8201bc00d093e 0x69402a80d3048a 0x66a023c013001a)) (q (w 0x156c379885d0092 0x11c006800710a6 0x1bcc1fb404f806e 0x19d417d800d02ca) (w 0x213c0d280550a22 0xdc006804f0946 0x1bcc00640578026 0x15c024885d00b3))))) (q (q (q (q (w 0x214c02784a3109e 0x34003855b006e 0xc341408282806f 0x11c33a8013021a) (w 0x120c0d280b30006 0x3402a85110d02 0x3c1c03740478026 0x340238d8f000e)) (q (w 0x10619180370082 0x11c0208059130d 0x360068007006e 0x31201bc1f711cd) (w 0x1060098483199a 0x17ec4fc86670fa6 0x9740a1898e808f 0x19bc142404f8026))) (q (q (w 0x213202bc0130c82 0x36c202cc0051706 0x16402ec2c707b2 0x232c4fc856d0cde) (w 0x156c42680711096 0x69400680050906 0x1bf202cc0130a2a 0x142988323008e)) (q (w 0x3402c8515034a 0x199c02040478026 0x6942fd89f9062a 0x2b2a020c0130a2a) (w 0x224c0ef89090576 0x164023888b0082 0x59400680050ab6 0x14146884c808f)))) (q (q (q (w 0x30d468b81de80b3 0x16600280590f9a 0x1be36c87d10d3d 0x4c241808b862a) (w 0x1c4465884b02ca 0x34002884d0ab6 0x210c0e081188157 0x11c41e855b0196)) (q (w 0x11e4006816500b2 0x2134038884b0156 0x3402382df000a 0x7045a18d7e8157) (w 0x2df423f82e7013e 0xc8c6ea89170676 0x1ba056c7a502ca 0x120c26581df0bf6))) (q (q (w 0x4c0b2800d000a 0x19c45d28bd080df 0xafc30a82c3035a 0x13fc1f4809b01a2) (w 0xbec037853d0a82 0x2b442e888b1ad2 0x2ac5c88b4f03ca 0x59400285310906)) (q (w 0x3402c804705be 0x1ac66740478026 0x300c67089950e8a 0xb9c5b98b4316b2) (w 0x8bc26a84d30616 0x1d1413e40598026 0x142404d80a51d62 0x3e402c853d0a82)))))) (q (q (q (q (q (w 0xcec5628967045e 0x375448b8ac90236 0x4aa02cc1650646 0x135444785fb062a) (w 0x3442484830996 0x1ae0098515034a 0x1be00989590189 0x1a9c0d2891305f6)) (q (w 0x145400688490026 0x5a4134409b80d6 0xcb40cb40a58026 0x394c3e380a502d2) (w 0x242429e840709fe 0x2244035800d1092 0x1ae00981650136 0x27e42b6866f00b9))) (q (q (w 0x1ac44785fb062a 0x3424181a50a2a 0x17ec045405d8026 0x120c26584d5111e) (w 0x4c0b2800d1092 0x244c183844080d7 0x4c204dc1650117 0x1360b4804d02ae)) (q (w 0x167416481530b95 0xb4001813517da 0x2940b4832d009a 0x13fc72987c70416) (w 0x2244484853d080e 0x220c00688490136 0x17416f806b02ca 0xa1a016c013008e)))) (q (q (q (w 0x1360b28a9f179e 0xb444786ef1122 0x3442482df00d6 0xb6023805d1106) (w 0x11e54f8a61050d 0x86a02ecbbf1b59 0x34461406b8026 0x4c186826c814b)) (q (w 0x3a401884548157 0x9fc141820d0006 0x69424184c30156 0x339402640ad8026) (w 0xc8c43f888703a6 0x2944f280070dee 0x2bc404d404d805a 0x2b4252409b89aa))) (q (q (w 0x69402a862b01a6 0x4c00685cd0a62 0x2940248c1a814b 0x3434a855b0546) (w 0x15f4010800e8093 0x2fb40cf808500fa 0x8fc0498c231496 0x3424187af00da)) (q (w 0xf6c009805702d2 0x2b2c27f8909080e 0x12b408b80d102ca 0x2f3c20487cb146a) (w 0x21744848acb1ca6 0x5944c3888b1102 0x1bcc03b809b09aa 0x124052809b03b2))))) (q (q (q (q (w 0xb402685cd000e 0xb613c8c088043 0xb22024c0130589 0x4c161404d8026) (w 0x1f600982c680af 0x112a04dc0130489 0x4c23b40a58026 0x30e009847a8167)) (q (w 0xa6a062c0130905 0x4c18740c78026 0x35e009831481a7 0x12ea071c0130219) (w 0x4c25f40e78026 0x3fe00984c281d7 0x1582081c0131069 0x4c2b1410b8026))) (q (q (w 0x466009830a821b 0x2dba091c0131641 0x4c4d8412b8026 0x4d6009819c8263) (w 0x167209dc0130b31 0x4c2e541418026 0x51600982148287 0x1902093c013024d)) (q (w 0x4c35141498026 0x54600986c4829b 0x196a0a9c0130dcd 0x4c2c341578026) (w 0x58e00982b482b7 0x1cc2008c0130021 0x4c1a141778026 0x3a600980e882fb)))) (q (q (q (w 0x1eba0bfc01304c1 0x4c15041818026 0x1560098054830b 0x98a0c3c0130349) (w 0x4c1e041898026 0x63600981a28317 0xd220c7c0130ab9 0x4c16c41918026)) (q (w 0x4a60098128832b 0x6a20a5c0130295 0x4c0f941978026 0x66e00983288333) (w 0x219a009c0130201 0xa5c1fe40818102 0x99c6278b2d0ca2 0x7044b583231232))) (q (q (w 0x1242080c5b50d4e 0x13f43ed8daf178a 0x1b840588a86833b 0x63c1e4860d0c3e) (w 0x2c600680c50bf6 0x63e06c824b00d9 0x56c0a6861f00d9 0xc1c25e41a1801a)) (q (w 0x248c4508a9305fe 0xc06686be8347 0x38c06381990272 0x29cc727838500da) (w 0x17040ad8557018a 0x24fc03e40c78d26 0x13640c788e6819b 0x263c18c8d87001e))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc2f485fd07e2 0x2a4c306814d165a 0x155c00680c50646 0x1a4c06586a702b6) (w 0x34020883e831f 0x1d3471a844e8083 0xfb4328819b034b 0x25ac48c893d05ae)) (q (w 0xc8c02081c10b6a 0x1443588630ab6 0x1060068021107e 0x13c26c84d111a5) (w 0x374c0c3851507e2 0x218c2ad810117ee 0x10443486a7107e 0x34002886b08e6))) (q (q (w 0x66c40e40418042 0xb4416b8651052e 0x1a9c2c28dd28353 0x213c3fd8065142a) (w 0x14435804108ca 0x1060068021107e 0x36436c83d7001d 0x37f40d080d30d6e)) (q (w 0x213c2fd80cb0d26 0x20fc062827910d2 0x34e2ab800d0042 0x21ac0698863031d) (w 0x84006883f000a 0x34e010804110c2 0x17040698a9d109d 0x14435804110c2)))) (q (q (q (w 0x2b2020c021001a 0x72a056c5cd00aa 0x31d2069c4d909a2 0xdb424d866d043e) (w 0x3cc497896109fe 0x3142db80d305ae 0x11cc431800d107e 0x1c43080ad0382)) (q (w 0x1bdc43486a70646 0x10443385cd0d1a 0x1044338e8d0042 0x211c10240ad8042) (w 0x2ac435827f0646 0x3140c380550de6 0x218478380fd0b9a 0x2b44278021000e))) (q (q (w 0x106010804110ce 0x3c0a055c00d0411 0xe7c03684150c4a 0x17f40c081af001e) (w 0x15e401c85170696 0x19843318e8b0292 0x61c00680c50cbe 0x1b8a056c6f90a2a)) (q (w 0x13720a4c6ad095e 0x63e307858d1c9a 0x1b9432386490079 0x37540a4818f0dc2) (w 0x194c1668e70807b 0x360422484130d5a 0x1841cf83a1069a 0x1dcc0c0827f0026))))) (q (q (q (q (w 0x16246d6805d01a2 0x84062860f0b1a 0x1760e381b9030e 0x1ab45aa812d0b1d) (w 0x1b8437280f30c8e 0x71c01e805d1ec2 0x2b41918ac50042 0x324c2398dd50a36)) (q (w 0x10405585830df2 0x113461e8e3a807b 0x19b40ca834b0746 0x2d540d7836d0936) (w 0x3cc32780c10b26 0xb5c49e89191606 0x146c0b580ad007a 0x160c01086f91926))) (q (q (w 0x1040558dd50646 0x1be44478473011e 0x35da01ec0410df6 0x30ec03685fd01b2) (w 0x56c06586930a8e 0x31401e887f0aae 0xf602086f9030e 0x2a4c2ed84e9009d)) (q (w 0xc8c010800d00e2 0x15e401c80cc80bb 0x3406286610cca 0x2f438d87948157) (w 0x8406940ad8bea 0x3442488830183 0x61c28a803d00ba 0x33602086fb08e6)))) (q (q (q (w 0x1cf41fd8781074d 0x13a096cb2d0d96 0xf402e8849019a 0x3423981870a2a) (w 0x4a027c0410df6 0x9c43e58013827a 0xcec19c81b902c2 0x1432586c705a2)) (q (w 0x22fc6e540cd801a 0x1cf44ee83710e16 0x2b4175418f9d22 0xa5c17f8d8705a6) (w 0x7140e3818e815b 0xcfc6c084308343 0x63c2c882510c26 0xb4458180f90c9e))) (q (q (w 0x2ac05681a105ae 0x136426880cd165a 0xac28a81870ab6 0x2b142c18d290176) (w 0x2ae239800d000a 0x62c32583551b49 0xbec183866f00de 0x2ac12e806b167e)) (q (w 0x14540c380c5158a 0x11cc00680bb0056 0x1f2c145801280df 0x4e0dc82cf1ce2) (w 0x21942c983ef062d 0x3d40c740ab8c8e 0xdc419988af012e 0xc741908e91072a)))))) (q (q (q (q (q (w 0x15e42cd8216815b 0x1f2c2f484210516 0x2b418381f70d9a 0x156c26c84d10156) (w 0x1428a8187018a 0x2ae190800d0056 0x19bc03e8b03142d 0x97403582fb0cc2)) (q (w 0x34a403780130156 0x14540c380c501fe 0x2ec28d802b0b06 0x29f4239800d000a) (w 0xf402086fb009e 0x17f406c805a8027 0x1a4c2a38c3b00da 0x21f42ab815b0196))) (q (q (w 0x1b2027c187018a 0x1a4c2a380390302 0x17407b855702b6 0x145401e8013009e) (w 0x11cc00680c5030e 0x822009c0410df6 0x24640cd8651034a 0x176c307893d05ae)) (q (w 0x342ad84590b6a 0x70419184730042 0xa01ec6fb1caa 0x29cc063838501d2) (w 0x60c01c8048809f 0x6e448c81e3051e 0x16fc07f816b009e 0x10c2ab85c100ee)))) (q (q (q (w 0x1b6c00680c50df2 0x16c2718d2480b7 0x8402180cb0162 0x1bec16f803d0646) (w 0x224201ec6fb1caa 0xf409b805b97ce 0xbd201ec6fb08e6 0x2a4c2ed81010b7e)) (q (w 0xc8c006855b00e2 0x1ae0208013007a 0xc8c19f82770881 0x1b3c19b89c080df) (w 0x16dc069806f0d4e 0x11cc01081c100df 0x1ac00688491106 0x10437d8013007a))) (q (q (w 0x220c23980c08157 0x1bec01e800d1092 0x28fc0cf88a4815b 0x17a40018dfd029a) (w 0x246414789e10282 0x17042ab800d018a 0x10840dc815f0d26 0x58407f87c7009e)) (q (w 0x3944056808b02be 0x220c055887d0196 0x3436d806b1092 0xf436086fb05be) (w 0x452035c0410026 0x1dc02881170336 0x1462ad81c10b6a 0x66c1dd82ff1ad1))))) (q (q (q (q (w 0x25c5a780d51d62 0x1dc6158117022a 0xa3c024408b8b7e 0xcd40c182d10072) (w 0x3406289c103c6 0xe1416540ab80ee 0x2ac0dc8a73009e 0x16fc07f816b0116)) (q (w 0x22042ab85c10196 0x1405d802b00a2 0xb7c239800d0ab6 0x4c01e86c10df6) (w 0x1ac53e806b0082 0x6a2009c0410df6 0x176c0e085b504ce 0x2fdc1f886a7165a))) (q (q (w 0x1d3201ec3231526 0xb5c32881091a6e 0x145402e404f9232 0x6ec0554051830e) (w 0x208c0d185570b82 0xb7c045803d0b7e 0x2a4c05f85db00a2 0xc8c37c87fb00c6)) (q (w 0x156c34a8005103e 0xf60098041001a 0x2028c00d044d 0x9fc0368031039a) (w 0xe42fe818106ce 0x155c0ad8c3b032a 0x212442c8d0110fa 0x3140c385150df6)))) (q (q (q (w 0x104009803d001a 0x394430e8a8a8003 0x13fc210832f0076 0x2fdc1b6887d0f8e) (w 0x285407e8f0700e6 0xc64248859094e 0x1ba01ccf071079 0xe40e0802110aa)) (q (w 0x861918aeb001a 0x34345df83af0759 0x13241ba8bf70a16 0x89442982a3142a) (w 0x401880070042 0xf4028800d0d4e 0x29f2000c0410026 0x10401e80010df6))) (q (q (w 0x2a4c2ed835a8003 0x136459f812c801b 0x1344469817a8027 0x1ec019402189b2) (w 0x2cb40ce88a08067 0x2f465640398d4e 0xa5c17f85f30e3e 0x223a01dc8e7075a)) (q (w 0x3d4097403d9e0a 0x1fec01688a88083 0x176272885880a3 0x219a031c02b1091) (w 0x1442e406b81c2 0x75c071406f90b2 0x1fec011805080f7 0x55409080948047))))))) (q (q (q (q (q (q (w 0x5a4082809100f2 0x2dcc5898c6e80a3 0x45c31f8553166e 0x23ec03481c90232) (w 0x375411780c910ea 0x152c19d8ac512ce 0x419181650262 0x438987c080f3)) (q (w 0x2d9458785408117 0x7242c4808b0aca 0x2e140c4408b82ca 0x317445c85a303ea) (w 0x13fc306808b0b56 0x2dcc04f8ba90372 0x8bc08c86af1a42 0xcec4b38dd511fe))) (q (q (w 0x10d40b28131122e 0x5a4000834b0646 0x13e406b81530216 0x4360843501fe) (w 0x2465d482108117 0xe8a03cc08b00f1 0x300c2088075069e 0xd43a0853d04fa)) (q (w 0x11ac39f87090e7a 0x244549408b83a6 0x8bc04580918d4e 0x59448b833b1682) (w 0x419188731106 0x2d0411780908117 0xc8c0b289170676 0x4439808b0b5e)))) (q (q (q (w 0xd2c0b481dc8117 0x10d427c81530216 0xbec0458001111e 0x24619181650676) (w 0x3c00183d901e1 0x3e46ac80ef003a 0xe4c5628d2101e6 0x5a43e382750232)) (q (w 0x13e44a681530216 0x220c21a816501fe 0x21f417d822f111e 0x419188730b5e) (w 0x59448b833b0122 0x4c403c808b0646 0x943b040798002 0x35143a087110e1a))) (q (q (w 0x59409884330ed6 0x154c0e440258002 0x2dcc5a1802518de 0x3e411781190d5e) (w 0xcec562896711fe 0x1c4012c54b0236 0x210442288490646 0x40b2813100f2)) (q (w 0xc8c064802480f3 0x59403c885110aa 0x42a012c0010262 0x7d4021407989f2) (w 0x13fc00e8b250006 0x2dcc09580270052 0x1a408c811701fe 0x10d443481130b72))))) (q (q (q (q (w 0xcec1178967158a 0x218c08d80f9067e 0x441f885f0646 0x45c0138b248053) (w 0x154c4de806906ae 0xfc43858c730b5a 0x2d045fb8a930e7a 0x259c11780f90052)) (q (w 0x218c19f833b0236 0x442f8323158a 0x406b8078804f 0x26c02881728053) (w 0xcdc1c7404381fe 0x13fc1f880430fba 0x1a9c68a8bf71526 0x9ac2dc802910d2))) (q (q (w 0x10d4562802702be 0x219c42788630646 0x4012885f107e 0x9e09e8094804b) (w 0x7f41ad407984d6 0x1d6c100408b962a 0x143c26e87891742 0xf1446e8dd307e2)) (q (w 0xd4c19184cb0292 0x134c6b740918166 0x16609880588157 0x16343af40ad8002) (w 0x45c06f8d21013e 0x259c0348119134e 0x245c19d845b012e 0xd4c6ea8323158a)))) (q (q (q (w 0x40a03cc07900d3 0x1e416f80810122 0x21a407f894d01ae 0x12ac2dc83530116) (w 0x110c056885f0646 0x1e600080251baa 0x1f1a040c2fb0205 0x2534499809182ea)) (q (w 0x1354447816701fe 0x2dea04fc1651106 0x242056c16503fa 0x2b4447894d1ca6) (w 0x27c29e850901fe 0xc8c0b288ff1106 0x4c4433800110e6 0x4012807910ce))) (q (q (w 0x9402c884e80f3 0x212a012c00100f2 0x74c672405997ee 0x14f426a81db110e) (w 0x9400380590646 0x1e62d7817680b3 0x154521816500b1 0xcea02cc025091a)) (q (w 0x30e423583ad0fb6 0xc8c2a9809f8b5e 0x212c420884502ca 0x2c600086950546) (w 0x21d40b284d5008d 0x3392023c00110de 0xcea05ec4d5110e 0x11c1a983230102)))))) (q (q (q (q (q (w 0x1542468a430162 0x21e4056887e817f 0x11c05e80bf0b5e 0x140c2848a430162) (w 0x1c246805500b2 0x3022023c165004a 0x142404f405997ee 0x59442a80590a06)) (q (w 0x214402e85531812 0x9400086950646 0x2044894047808e 0x20fc43180d306a6) (w 0x15424685af1486 0x1c430885f109e 0x11c7828001004a 0x11e01286f7004a))) (q (q (w 0x17600080598262 0x80c63d80f30eb9 0x1a3421a849f02c6 0x94003805d10c2) (w 0x25fc03e4081808e 0x244c17d80a512ae 0x34c1a98c670306 0x217c040883f10c6)) (q (w 0x1c02e88610382 0x5c40008047004a 0x213a012c05d004a 0x96000802500b2) (w 0x39c0d94047851a 0x1763388bee80b3 0x443986b510e9 0x6437b88668103)))) (q (q (q (w 0x660238869004a 0x3d840f48ddb0379 0x217c04fc0fd0646 0x640008025008e) (w 0x443a86f90033 0x11e0938018804b 0x99c1f880130071 0x14c41918bf71ba6)) (q (w 0x9400c86a710de 0x442880471082 0x95c027833e8027 0xc8c00c853112ce) (w 0x1a9c6e98bf707e2 0x8459f8c728073 0x21bc00985310072 0x2fdc1f88323165a))) (q (q (w 0x9435380191ba6 0x49c42040138002 0x400c88510026 0x163414b8c728027) (w 0xb5c656850d04ae 0x2fdc0f78dd3165a 0x4c353832301fa 0x1440014013804a)) (q (w 0x5843e480218066 0x11c104806901fe 0x1be400c851b0026 0x82400c40258032) (w 0x17940a48be4809f 0x2b741a980df1742 0x11c027869b00ee 0x1b6c01285bb036a))))) (q (q (q (q (w 0xc8c00980190a62 0x2bd405a8230804b 0x10a40a4855301b6 0x7f401d81a30e9a) (w 0xfc400c85310072 0x2cb454985db1142 0xc8c0098ac50d4e 0x11e09380708077)) (q (w 0x31ca027c0190076 0x341d48bc505fe 0x176c0fe8039165a 0x4c00c85311526) (w 0x16b402386a70646 0x4c00c8025009e 0x340d38018801b 0x4a41ab8158804b))) (q (q (w 0x194c39e828f0e16 0x12d407c8b3f05f6 0x72c3f1814901f6 0x14c42a9826705f2) (w 0x215404d88a10032 0x2cb4562803b107a 0xe600986a70646 0x47c3de808300d9)) (q (w 0x4448b813902c2 0x248c1258b0105f6 0x13bc35383230346 0x5ac01d883d0136) (w 0x11401c88550032 0x36000800d004a 0x39409d84e11801 0x146c0fa82290912)))) (q (q (q (w 0x424e84350186 0x14c437c803c8023 0xe600c800d004b 0x1b400781250271) (w 0x191430f861d01c6 0x7c65c82470106 0x5bc14584210a72 0x146c010401f8002)) (q (w 0x22c424402181fe 0xc8c44180190a62 0x4c01c8019024e 0xe600c86fb001a) (w 0x6401c800d1bdd 0x5e429c8a9c801b 0x353416b81ef0b1a 0xe623980fd0646))) (q (q (w 0xe4009809f0019 0x3a245494039801a 0x21f429c81e905ae 0xec174800c8077) (w 0x6201dc32301fa 0x3401c803b004a 0x17bc0c98702804b 0x125c30b8c730f3e)) (q (w 0x12c12b864f052e 0x32b477782d707da 0x2b140f78f611182 0x16ec07e805f0646) (w 0x42a009c00d0026 0x4c01240398ce2 0x4a412081b28027 0x26c061813f0332)))))))) (q (q (q (q (q (w 0xe409a403b8002 0x64201cc00101c6 0xf7404283690366 0x86411080931846) (w 0x1cc3e384210072 0x5ac06184ef0136 0x1be444780310002 0x94239801905be)) (q (w 0x36006801301fa 0x4e08586710075 0x9600080590091 0x3600c86fb0019) (w 0x1f0423e8871006d 0x48c4fa8095085e 0x2e0479680610bc6 0x31546348c85022a))) (q (q (w 0x21dc002844302ca 0x400d886f01fa 0x400d80b9001a 0x21dc00b8081001a) (w 0x66006800110e6 0x110c014810f1451 0x594278801b801a 0xa600b84350b5a)) (q (w 0x3b647688cbb0445 0x2a3c3f6874b01a2 0x5c01480e109da 0x341dc8001001a) (w 0x2e2014c00d011e 0x64014803181ba 0x2b1c5bd4029801a 0x38201bc1650156)))) (q (q (q (w 0x20cc4e380370df2 0x1413c888b1126 0x154c2d6802900c6 0x16c000800d0032) (w 0x7fc40d4029801a 0xee0b285ad09aa 0x10c29185290145 0x3fc3e5828b02d2)) (q (w 0xf600680c3002e 0x1ef44fa810d004d 0x43c01e885d0952 0x594278803b00c6) (w 0x16b405d80290a62 0xee000800d0032 0x1f2a023c00d0131 0xeb40108ceb02c2))) (q (q (w 0x1bc1a98b15138e 0x30e40238063000a 0x16b405d803b01c2 0x3401480190aa6) (w 0xee1908ee28043 0x220c01a8b55041d 0x7dc01d873f1ca6 0x5945c088830142)) (q (w 0x1f1c0b48042806b 0xa42a9852b006a 0x642d788591122 0x242014c00d0042) (w 0x3fc0b683a30822 0x18c2558353019e 0x216444885830052 0x14c400c80210b5e))))) (q (q (q (w 0x8453e4019801a 0x66006801900d6 0x8600c800d0061 0x18c06185310119) (w 0x6401080fd151a 0x844488e6d001a 0x25c00d4019801a 0x20e4008806b02ca)) (q (w 0x220442e8063086a 0x6e000800d0032 0x3b4406f875f134d 0xfc17987cb00ea) (w 0x220441980ff0006 0x8643b885d0032 0x12aa014c001001a 0x51c09f849502d6))) (q (q (w 0x3bc00784fb0112 0x3a44a680d70d26 0x1f1411580ec8063 0x2bc0b4807f027a) (w 0xb543e58321063a 0xc40798e7105a6 0x3a403e828f0ce2 0xa4005818d01ae)) (w 0x2204059801b0886 0x21dc445885d0032 0x5c001001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,9798992004),(2,17114497145),(3,2040039),(5,9372085536497739677736),(6,127),(7,14631420108),(8,127008694264021),(9,8412706206640183181353),(10,15101280465),(11,17114521721),(12,16643842088),(15,623991603567940109844909981736),(16,5152346126500652062288353346363432),(17,963886876946563157),(18,9002839868168165425193),(19,119856566509608),(21,116556689252436),(22,136903559970901),(23,139649050722388),(25,123704789999656),(27,32040371597471899099709508),(28,990909028359323808),(30,968391025993515024),(32,5704409096),(34,1026938370905677910),(35,15101239382),(38,12349448325),(41,218255205744644),(42,16711622696),(43,1098981675520901268),(46,73752887684684620726698116),(49,136353669955668),(50,66527433515093),(51,38085775548868133456085032),(53,1117015861346697302),(60,55615199852217662891008068),(61,6973589915526579159080),(70,74962403836138401666097192),(75,262151),(76,123709353345110),(77,1745045),(83,1121518367436087494),(84,8523377664984241242311),(91,9076766473640685084689),(97,2007253),(111,4464566976134622248968),(112,1008875593884500054),(113,1548462),(117,124806919127188),(127,1761427),(134,125358822826131),(135,468427693197762566),(136,628943664443651306876809043990),(147,15101255893),(148,959370086669648020),(152,125350835830825),(158,80274080735272),(161,1148539963522310316),(162,17114185900),(165,140200551571589),(167,53332153114692),(168,138001058660500),(171,116010826104980),(188,1035945570361876582),(190,990910679573004421),(191,990895282853126277),(194,135802035404948),(198,11074052136),(203,16845742213),(250,1040453574143393927),(253,1148545463831027751),(254,68726255427661),(265,1026938368556703785),(274,8053940326),(282,17114325164),(286,2150192940346177625495452982542404),(303,1148544913069760644),(317,139102516093015),(319,12483698728),(332,981903480318443653),(337,116556286443604),(345,1148544913472086056),(367,16644513833),(375,1098998720098902164),(379,4026867729),(436,125358017388676),(445,140202765910112),(582,16712015912),(585,999917878962077846),(592,1148545463832264791),(610,9076838540038198648975),(651,137454054760658),(668,15638257704),(754,32040076400018327283007504),(932,56631627399209),(946,1783483732595425356),(1036,1148538315999994006),(1049,1144039658134085701),(1052,1144039658134380649),(1124,9408839395470833500310),(1171,6510272553),(1174,68916446482411162749247630),(1188,563005485268770898),(1219,1144040757645729833),(1237,37782843027612184959664169),(1244,123709890871429),(1254,139654687867004),(1270,5839044646),(1274,17114554581),(1303,1148553160883421371),(1310,139654687866976),(1313,1121523864994226360),(1362,26642407428),(1373,1148555359436914878),(1390,55531042111529),(1418,68726255476821),(1423,8301823051074750234764),(1446,46731391803397),(1488,468429892288651341),(1510,468427692862636064),(1583,1013422626436186257),(1649,9408884439714182652111),(1660,56631627538473),(1694,6308945958),(1776,2150192938532788860042512506683400),(1847,136347898544224),(1848,180241),(1902,9371972879436846129237),(1923,6912925737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2752834 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4403580b70079 0x6444086931072 0x4006885d086a 0x4401080628023) (w 0xda00dc001001a 0x5fa010c165179a 0x1d43e5807f00f6 0xf9406f89b900c2)) (q (w 0x4006816b10ee 0x2a9473885e48053 0x3840148765047a 0x20e44198b150042) (w 0x18c0fe801b003a 0x6400588930022 0x400688771116 0x40068edc8017))) (q (q (w 0x6e00680668023 0x4742378c5f06d1 0x13bc00f813d0872 0x30c00c88810136) (w 0x4435806304f6 0x6c4358033001a 0x3f44498e710f96 0x2c008806304f6)) (q (w 0x9c3de400b801a 0x5940868097021e 0x11c4fa884f0952 0x5c02280050886) (w 0x2182008c00b0002 0x5c0bc801b0dea 0x120200dc0050886 0x128427f8d3d03f6)))) (q (q (q (w 0x6400d80fd0a72 0x3a005c0110016 0x924337860319c6 0x9fc0c680870252) (w 0x28bc001814501c6 0x27d407f81f50566 0x14e4347809b0a56 0x224400c887d0c36)) (q (w 0x340058859086a 0x232440c80a88007 0x9240a586030926 0x9fc0cb80871576) (w 0x28bc0c680e3028a 0x12ac295825f0566 0x1a3c30d86f50006 0x224442c801910fa))) (q (q (w 0x232001c00d0016 0x14c4001800b0186 0x8c2138948801f 0xc00782a308e6) (w 0x400c800b10e6 0x340058e6f001a 0xdcc08889ec8007 0x1234521885d01fa)) (q (w 0xc003888100aa 0x1bcc006884d005e 0x2734001400b8006 0x3e00186f3001a) (w 0x220443b883300f1 0x2c0018055000e 0x1bcc000800d001e 0x3451e400b8006))))) (q (q (q (q (w 0xe001800b0de6 0x21ac005c9270261 0x3e0008003001a 0x4600180010025) (w 0x4061805d0049 0x4cc0ae40138006 0x50c0a28057013a 0x134083852d046a)) (q (w 0x4c004817d0532 0x434061809b05de 0x5c25482df0002 0xa004c0030d2a) (w 0x241bd80010016 0x3c1c0984009801e 0xac15180010006 0x11cc098400b801a))) (q (q (w 0x24005883e801f 0x24b40428b1e8013 0x145c26287cb002a 0x11bc01c82fb05ee) (w 0x6140ab815101d6 0x13bc0b58011130e 0xb7c04c809b024e 0x3400080c30d2a)) (q (w 0xdb43a4400b8006 0x261c42e851b014e 0x2c44880071102 0x4006800310ee) (w 0x34004884d005e 0x1aa004c0090dea 0xc000800d0262 0x4622180088017)))) (q (q (q (w 0x21dc2dd80650015 0xc00680091122 0x37c6f040138002 0xc00483530b76) (w 0x5845a68052802b 0x224c58a80150eca 0x2e84298888b0df2 0x1dc06f804115ba)) (q (w 0x2443b85bb06a6 0x4c0008003001a 0x2a009c00d1122 0x219c4398353029e) (w 0x440048013000a 0x1600986f50002 0x28f4000800f0005 0x12005c005001a))) (q (q (w 0x84c005c00b0de6 0x3600080090006 0x140038f0710d9 0x60018001001a) (w 0x340008cf90005 0x109c4d5802c800f 0x1a5411280010016 0xc0068005000e)) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h27 h28 h32 h33 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1035,(R u101 Z1999 101),(R u120 Z2793 120)⟩,⟨⟨Z286,Z4153,Z286,Z286⟩,(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨(R u27 Z532 27),Z1507,Z2383,Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,Z2593,Z3747⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u120 Z2057 120),(R u120 Z2840 120)⟩,⟨Z353,(R Z1282 u91 91),Z2255,(R u128 Z3097 128)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 (R u27 Z1558 27) 32),Z2420,Z3488⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2642,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2112,(R u128 (R u120 Z2903 120) 128)⟩,⟨(R u1 Z421 1),Z1336,(R u101 Z2311 101),Z3158⟩,⟨(R u79 Z751 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u85 Z1157 85),Z2159,(R u121 Z2936 121)⟩,⟨(R Z484 u14 14),Z1447,Z2356,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u12 Z794 12) 32),Z1756,Z2551,Z3661⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,(R u36 Z2016 36),Z2798⟩,⟨⟨(R u78 Z291 78),Z4159,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u120 Z1224 120),Z2203,(R u121 Z3026 121)⟩,⟨(R u12 Z566 12),Z1518,Z2390,Z3323⟩,⟨Z897,(R Z1814 u100 100),Z2607,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z2850⟩,⟨Z400,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),(R u57 Z3111 57)⟩,⟨(R u79 Z657 79),(R u27 Z1571 27),(R u79 Z2426 79),Z3496⟩,⟨Z926,(R u37 Z1879 37),Z2646,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2126,(R u57 Z2924 57)⟩,⟨(R u65 Z440 65),Z1340,Z2325,Z3178⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1704 65) 101),(R u128 Z2478 128),Z3602⟩,⟨Z959,(R u37 Z1908 37),(R u120 Z2680 120),Z3916⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1168 85),Z2165,(R u121 Z2940 121)⟩,⟨(R u78 Z502 78),(R u21 Z1462 21),(R u78 Z2365 78),(R u128 Z3242 128)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1761 u100 100),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨Z1016,(R u37 Z1960 37),Z2753,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u36 Z2029 36),Z2824⟩,⟨⟨(R u79 Z331 79),Z4166,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 (R u27 Z1239 27) 57),Z2217,(R u121 Z3037 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u78 Z1536 78),(R Z2406 u15 15),Z3390⟩,⟨Z901,(R u36 Z1825 36),(R (R Z2616 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4090,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u57 Z2083 57),(R u120 Z2889 120)⟩,⟨Z404,Z1315,(R u37 Z2281 37),Z3129⟩,⟨(R u78 Z706 78),(R u32 Z1608 32),Z2435,Z3505⟩,⟨Z931,(R u101 Z1890 101),Z2651,Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z459,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2335,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z762 79),(R u36 Z1725 36),Z2488,Z3639⟩,⟨Z981,(R u101 Z1932 101),Z2688,Z3983⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4143,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1182,Z2169,(R u121 Z2944 121)⟩,⟨(R Z509 u76 76),(R u85 Z1487 85),(R u78 Z2370 78),(R u128 Z3293 128)⟩,⟨Z830,(R u36 Z1771 36),Z2579,Z3694⟩,⟨Z1022,(R u37 Z1972 37),Z2773,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u120 Z2047 120),(R Z2830 u56 56)⟩,⟨(R u79 Z343 79),(R u57 (R u27 Z1251 27) 57),Z2221,(R u128 Z3085 128)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1548 u96 96),Z2413,Z3418⟩,⟨Z906,(R u36 Z1834 36),Z2630,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u121 Z2100 121),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R u1 Z414 1),Z1325,(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨(R u78 Z720 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2450,Z3521⟩,⟨Z936,(R u101 Z1895 101),(R u36 Z2661 36),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),Z2155,(R u121 Z2932 121)⟩,⟨(R u12 Z473 12),Z1435,Z2346,Z3209⟩,⟨(R u79 Z774 79),Z1729,Z2537,Z3645⟩,⟨Z992,(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37),Z3996⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u32 Z1196 32),Z2188,(R u121 Z2975 121)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1496,(R u78 Z2374 78),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2589,Z3703⟩,⟨Z1026,(R u101 Z1995 101),Z2778,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1036,(R u101 Z2000 101),(R u120 Z2795 120)⟩,⟨⟨(R u78 Z287 78),Z4156,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u120 Z1218 120),Z2198,(R u121 Z2980 121)⟩,⟨(R u79 Z551 79),(R u32 Z1511 32),Z2385,Z3319⟩,⟨Z883,Z1810,Z2594,Z3749⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R Z2059 u100 100),(R u120 Z2841 120)⟩,⟨Z371,Z1288,Z2261,Z3102⟩,⟨(R u78 Z651 78),(R u32 (R u27 Z1560 27) 32),(R u79 Z2421 79),Z3489⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2643,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),Z2117,(R u128 (R u120 Z2905 120) 128)⟩,⟨(R Z429 u137 137),Z1337,(R u101 Z2316 101),Z3166⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1692 65) 101),(R u128 Z2467 128),Z3546⟩,⟨Z946,Z1905,Z2675,Z3911⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4135,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1158 85),Z2160,(R u121 Z2937 121)⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),(R u78 Z2359 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z795 12),Z1757,Z2560,Z3663⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R u101 (R u85 Z2742 85) 101),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,Z2020,Z2804⟩,⟨⟨(R u78 Z293 78),Z4160,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u120 Z1227 120),Z2204,(R u121 Z3027 121)⟩,⟨(R u12 Z567 12),(R Z1525 u14 14),Z2394,Z3325⟩,⟨Z898,(R u36 Z1819 36),Z2610,Z3755⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u57 Z2074 57),Z2851⟩,⟨Z401,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R u57 Z3112 57)⟩,⟨(R u78 Z700 78),(R u79 Z1595 79),(R u79 Z2427 79),Z3498⟩,⟨Z927,(R u37 Z1885 37),Z2647,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2135,(R u57 Z2925 57)⟩,⟨(R u65 Z446 65),(R u27 Z1352 27),Z2329,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z756 79),Z1712,(R u128 Z2480 128),Z3613⟩,⟨Z968,(R u37 Z1910 37),Z2682,Z3917⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4140,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1170 85),Z2166,(R u121 Z2941 121)⟩,⟨(R u78 Z503 78),(R Z1470 u157 157),Z2366,Z3263⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1762 u100 100),(R (R Z2566 u58 58) u178 178),Z3670⟩,⟨Z1017,(R u37 Z1961 37),Z2770,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1050 21),(R Z2035 u56 56),Z2825⟩,⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1242 57),Z2218,(R u121 Z3039 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1543 78),(R Z2408 u15 15),Z3412⟩,⟨Z902,(R u36 Z1828 36),(R (R Z2618 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R Z2086 u33 33),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z405,Z1316,(R u37 Z2284 37),(R u121 Z3132 121)⟩,⟨(R u78 Z707 78),(R u32 Z1609 32),Z2437,Z3506⟩,⟨Z932,(R u101 Z1891 101),(R u36 Z2655 36),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u12 Z462 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z764 79),(R u36 Z1726 36),(R u57 Z2490 57),Z3641⟩,⟨(R Z983 u91 91),(R u101 Z1933 101),(R u120 Z2691 120),Z3984⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4145,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u32 Z1187 32),Z2170,(R u121 Z2945 121)⟩,⟨Z512,(R u85 Z1488 85),(R u78 Z2371 78),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1773 36),Z2583,Z3696⟩,⟨Z1023,(R u101 Z1985 101),(R Z2774 u56 56),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨(R u79 Z344 79),(R u121 Z1268 121),Z2222,(R u128 Z3089 128)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,(R u79 Z2415 79),Z3441⟩,⟨Z908,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2636,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u121 Z2102 121),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R u1 Z415 1),Z1328,(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨(R u78 Z721 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),Z2662,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2156,(R u121 Z2933 121)⟩,⟨(R u12 Z474 12),(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2351 u14 14),Z3211⟩,⟨(R u79 Z775 79),Z1732,Z2541,Z3647⟩,⟨Z995,(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37),Z3997⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,(R u32 Z1199 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨(R u12 Z521 12),Z1500,(R u78 Z2375 78),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,Z2590,Z3706⟩,⟨Z1029,(R u101 Z1996 101),(R u120 Z2790 120),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,Z2009,Z2796⟩,⟨⟨(R u78 Z288 78),Z4157,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1220,Z2201,(R u121 Z2981 121)⟩,⟨(R u79 Z556 79),(R u32 Z1513 32),Z2387,Z3321⟩,⟨Z894,Z1811,Z2600,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1069 85),Z2064,(R u120 Z2842 120)⟩,⟨Z372,Z1296,(R (R Z2271 u76 76) u100 100),Z3105⟩,⟨(R u78 Z654 78),(R u32 Z1562 32),(R u79 Z2424 79),Z3491⟩,⟨Z924,(R u37 Z1873 37),Z2644,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z2122,(R u120 Z2908 120)⟩,⟨(R u65 Z434 65),Z1338,(R u101 Z2320 101),Z3167⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1698 65) 101),(R u128 Z2469 128),Z3550⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),Z2677,Z3913⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4136,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1166 85),Z2161,(R u121 Z2938 121)⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),Z2361,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u12 Z796 12) 32),Z1758,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R u101 (R u85 Z2745 85) 101),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4031,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u36 Z2022 36),Z2806⟩,⟨⟨(R Z296 u69 69),Z4161,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1229 u96 96),Z2205,(R u121 Z3028 121)⟩,⟨(R u12 Z570 12),(R u78 Z1532 78),Z2399,Z3327⟩,⟨Z899,(R u36 Z1821 36),Z2613,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u57 Z2076 57),Z2852⟩,⟨Z402,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R u57 Z3117 57)⟩,⟨(R u78 Z702 78),(R u79 Z1599 79),(R u79 Z2428 79),Z3500⟩,⟨Z929,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2649,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u65 Z450 65),(R u27 Z1355 27),Z2330,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z759 79),(R u36 Z1723 36),(R u128 Z2481 128),Z3632⟩,⟨Z969,(R u37 Z1911 37),(R u120 Z2684 120),Z3981⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4141,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1171 85),Z2167,(R u121 Z2942 121)⟩,⟨(R u78 Z504 78),(R u85 Z1478 85),Z2367,(R u128 Z3291 128)⟩,⟨(R u79 Z812 79),Z1765,(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨Z1018,(R u37 Z1969 37),Z2771,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u120 Z2045 120),Z2826⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),Z2219,Z3052⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u78 Z1545 78),Z2409,Z3415⟩,⟨Z903,(R u36 Z1830 36),(R (R Z2619 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u121 Z2093 121),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z406,Z1317,(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨(R u78 Z718 78),(R u32 Z1614 32),Z2439,Z3517⟩,⟨Z933,(R u101 Z1892 101),Z2656,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),Z2148,(R u121 Z2930 121)⟩,⟨(R u12 Z463 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2341,(R u128 Z3188 128)⟩,⟨(R u79 Z772 79),(R u36 Z1727 36),(R Z2511 u33 33),Z3642⟩,⟨Z989,(R u101 Z1934 101),(R Z2697 u100 100),Z3992⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4146,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u32 Z1190 32),Z2181,(R u121 Z2973 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u85 Z1490 85),Z2372,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1774 36),Z2586,Z3697⟩,⟨Z1024,(R u101 Z1986 101),(R Z2776 u56 56),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R u85 Z1064 85),Z2052,(R u120 Z2838 120)⟩,⟨(R u79 Z346 79),(R u121 Z1271 121),Z2250,(R u128 Z3091 128)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 (R u27 Z1554 27) 32),(R u79 Z2417 79),Z3443⟩,⟨Z920,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2639,Z3818⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R u1 Z417 1),Z1331,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨(R u78 Z722 78),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z943,(R u101 Z1898 101),(R u36 Z2663 36),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),Z2157,(R u121 Z2934 121)⟩,⟨(R u12 Z475 12),(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2353 u14 14),Z3231⟩,⟨(R u79 Z776 79),(R Z1737 u33 33),Z2547,Z3649⟩,⟨Z996,(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37),Z3998⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4151,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1205 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u32 Z1501 32),Z2376,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1791 u33 33),Z2591,Z3742⟩,⟨Z1030,(R u101 Z1997 101),(R u120 Z2791 120),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4027,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1038,Z2011,Z2797⟩,⟨⟨(R u78 Z290 78),Z4158,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1221 120),Z2202,(R u121 Z2982 121)⟩,⟨(R (R Z562 u76 76) u91 91),(R u32 Z1515 32),Z2388,Z3322⟩,⟨Z896,(R Z1813 u100 100),Z2604,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u57 Z2067 57),Z2849⟩,⟨(R Z375 u136 136),Z1305,(R (R Z2273 u76 76) u100 100),(R u57 Z3106 57)⟩,⟨(R u79 Z656 79),(R u27 Z1566 27),Z2425,Z3495⟩,⟨Z925,(R u37 Z1875 37),Z2645,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z2124,(R u57 Z2923 57)⟩,⟨(R u65 Z437 65),Z1339,(R u101 Z2322 101),Z3168⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1703 65) 101),(R u128 Z2473 128),Z3551⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),(R u120 Z2678 120),Z3915⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4138,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1167 85),Z2164,(R u121 Z2939 121)⟩,⟨Z495,(R u21 Z1456 21),(R u78 Z2362 78),(R u128 Z3239 128)⟩,⟨(R u32 Z797 32),(R Z1760 u100 100),(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),Z2026,Z2823⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4165,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1235,Z2206,(R u121 Z3036 121)⟩,⟨(R u12 Z576 12),Z1533,(R Z2404 u15 15),Z3328⟩,⟨Z900,(R u36 Z1822 36),(R (R Z2615 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u57 Z2080 57),(R u128 (R u120 Z2887 120) 128)⟩,⟨Z403,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨(R u78 Z705 78),(R (R Z1601 u91 91) u96 96),Z2429,Z3501⟩,⟨Z930,(R u101 Z1889 101),(R u36 Z2650 36),Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z455,(R u27 Z1358 27),Z2332,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z761 79),(R u36 Z1724 36),Z2483,Z3635⟩,⟨Z972,(R u37 Z1913 37),(R u120 Z2686 120),Z3982⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4142,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1180,Z2168,(R u121 Z2943 121)⟩,⟨Z505,(R u85 Z1481 85),(R u78 Z2368 78),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u78 Z818 78),(R u36 Z1770 36),Z2577,Z3690⟩,⟨Z1020,(R u37 Z1970 37),Z2772,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R Z2829 u56 56)⟩,⟨Z336,(R u57 (R u27 Z1248 27) 57),Z2220,(R u128 Z3083 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1546 78),(R u79 Z2412 79),Z3417⟩,⟨Z904,(R u36 Z1831 36),(R (R Z2620 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R u121 Z2096 121),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R u1 Z408 1),Z1319,(R u37 Z2290 37),(R u121 Z3138 121)⟩,⟨(R u78 Z719 78),(R u32 Z1620 32),Z2444,Z3519⟩,⟨Z934,(R u101 Z1894 101),(R u36 Z2657 36),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2154,(R u121 Z2931 121)⟩,⟨Z469,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2343,(R u128 Z3200 128)⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),(R u121 Z2516 121),Z3644⟩,⟨Z990,(R u101 Z1936 101),Z2700,Z3995⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4147,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u32 Z1193 32),Z2183,(R u121 Z2974 121)⟩,⟨(R u12 Z516 12),(R u85 Z1493 85),(R u78 Z2373 78),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1775 36),Z2588,Z3701⟩,⟨Z1025,(R u101 Z1987 101),(R Z2777 u56 56),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),Z2252,(R u128 Z3095 128)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1557 32),(R u79 Z2418 79),Z3449⟩,⟨Z921,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2641,Z3820⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R u1 Z420 1),Z1335,(R u101 Z2310 101),Z3155⟩,⟨(R u78 Z723 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u27 Z944 27),(R u101 Z1901 101),(R u36 Z2667 36),Z3909⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R u85 Z1156 85),Z2158,(R u121 Z2935 121)⟩,⟨Z479,(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z2354 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1755,Z2548,Z3651⟩,⟨Z1001,(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37),Z3999⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4152,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨(R u27 Z528 27),(R u32 Z1504 32),Z2382,Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2592,Z3746⟩,⟨Z1031,(R u101 Z1998 101),(R u120 Z2792 120),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
