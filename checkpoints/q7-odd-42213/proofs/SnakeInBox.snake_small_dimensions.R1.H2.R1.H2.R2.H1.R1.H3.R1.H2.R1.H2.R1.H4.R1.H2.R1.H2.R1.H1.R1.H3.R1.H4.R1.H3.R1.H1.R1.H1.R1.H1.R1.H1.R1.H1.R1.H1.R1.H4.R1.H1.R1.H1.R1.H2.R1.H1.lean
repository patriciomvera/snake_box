import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2692195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157382692916) (lf 57349) (lf 57349)) (lf 6912598055) (lf 5436448841) (lf 3350935)) (node (node (lf 110511187370119) (lf 16644923512) (lf 110511187370119) (lf 110511187370119)) (lf 401425) (lf 14967070875) (lf 3350935)) (node (lf 117108257235091) (lf 1135011022429913244) (lf 1603340847750348836) (lf 3309933)) (node (lf 1286173) (lf 1477224663142154308) (lf 811091) (lf 10469228572))) (node (node (node (lf 4630585349) (lf 835651) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 1008921229322190992) (lf 3277079)) (node (lf 112710479126669) (lf 33538661720085) (lf 123709890977949) (lf 3457353)) (node (lf 1237015) (lf 811075) (lf 136904835899593) (lf 3424633)) (node (lf 121506572181645) (lf 1044949476249747592) (lf 2039929) (lf 1335326))) (node (node (node (lf 4764803079) (lf 16913072200) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 1531274456545771588) (lf 3227941)) (node (lf 7674638256168252850312) (lf 20804157462) (lf 123710025195735) (lf 3539285)) (node (lf 5838659591) (lf 125907840344261) (lf 7315693645) (lf 85771570872336)) (node (lf 417827) (lf 6241755205) (lf 1007675) (lf 12080930868))) (node (node (node (lf 40133852209159) (lf 125359358771296) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 188022327394326) (lf 3326251)) (node (lf 46731190509587) (lf 9224227824150620029082) (lf 141302345375905) (lf 3490145)) (node (lf 101715631349909) (lf 47833655336967) (lf 7449731119) (lf 85772107743256)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 3129466) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 95668720124038) (lf 5436416017) (lf 3547567)) (node (lf 110510650499205) (lf 97318457409680) (lf 53332555816989) (lf 3473729)) (node (lf 86321931657349) (lf 1564858) (lf 130307497435301) (lf 3408241)) (node (lf 51129237020685) (lf 114912455614661) (lf 2056439) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 5704933395) (lf 3473689)) (node (lf 1171471) (lf 1387141674136010772) (lf 123709890928845) (lf 3195211)) (node (lf 17044108140551) (lf 1859779) (lf 136355080077512) (lf 3539321)) (node (lf 8117414157133615890572) (lf 745551) (lf 3080313) (lf 1597470))) (node (node (node (lf 4764917767) (lf 14227914836) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 1531274456545656852) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 101716973658265) (lf 1843297) (lf 3473751)) (node (lf 83573018345606) (lf 125907571875973) (lf 139104127590605) (lf 98965710602256)) (node (lf 1466531) (lf 14832771277) (lf 141304224768189) (lf 14228414548))) (node (node (node (lf 40134925950981) (lf 136354475212896) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 999917328870719638) (lf 3473717)) (node (lf 46731190542357) (lf 4094074925) (lf 1153045214564843680) (lf 3375461)) (node (lf 828746454143238280) (lf 98530627489893313900199942) (lf 7449976913) (lf 98966247473176)) (node (lf 125906229469349) (lf 12322920481182758518798) (lf 17249042680) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 114912858284177) (lf 3211535)) (node (lf 92919001391241) (lf 3557187603) (lf 53332555702301) (lf 3178821)) (node (lf 117108257235077) (lf 2621500) (lf 1062975421309026468) (lf 3506545)) (node (lf 10478164998020038557708) (lf 128107132035269) (lf 2056419) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 14698586323) (lf 3326235)) (node (lf 113261375774854) (lf 101716973625493) (lf 123709890863261) (lf 3342667)) (node (lf 47830433718279) (lf 55531042054213) (lf 909419) (lf 3359103)) (node (lf 88521223381137) (lf 1794253) (lf 141303956185273) (lf 15033171998))) (node (node (node (lf 13355786375) (lf 16913170516) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 120960574963860) (lf 3424553)) (node (lf 14161191059) (lf 101716906541208) (lf 193520556802128) (lf 3178845)) (node (lf 153933305790484) (lf 8412670172896167502018) (lf 1957999) (lf 117657408552976)) (node (lf 55528357437477) (lf 15906480325) (lf 139104127525053) (lf 835619))) (node (node (node (lf 40134926082057) (lf 15772450916) (lf 40134926082057) (lf 40134926082057)) (lf 3288719401) (lf 1794139) (lf 3408183)) (node (lf 29139004465157) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3506533)) (node (lf 32437673631771) (lf 113812943986823) (lf 202317522370640) (lf 117657945423896)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 3162371) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 123709085556881) (lf 3522833)) (node (lf 24740957921293) (lf 12148170899) (lf 12839352759550854397980) (lf 3342663)) (node (lf 117110136348821) (lf 1597507) (lf 1612349146651181126) (lf 3424627)) (node (lf 88521223348365) (lf 1044949476249747652) (lf 1859763) (lf 10469859356))) (node (node (node (lf 7231862348606289805445) (lf 13422608456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 14698569875) (lf 3440927)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 139103053717661) (lf 3391829)) (node (lf 5838659603) (lf 46734412128261) (lf 1958123) (lf 3473791)) (node (lf 88521156264080) (lf 1053962173398220994) (lf 136905708339384) (lf 1925150))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 1761367) (lf 3195179)) (node (lf 1220629) (lf 4094124083) (lf 141302345490641) (lf 3375457)) (node (lf 101715094462613) (lf 1630279) (lf 909391) (lf 9664552976)) (node (lf 55528894341157) (lf 15906480269) (lf 1139548160517701820) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 1925222) (lf 84122371432583) (lf 84122371432583)) (lf 401453) (lf 16846135515) (lf 3522871)) (node (lf 83417800140907063963435012) (lf 139100905971885) (lf 59930162274341) (lf 3424615)) (node (lf 120407060603027) (lf 963883583311200390) (lf 202317387923504) (lf 10201423896)) (node (lf 56628003282983) (lf 53331750412361) (lf 3252619) (lf 13087703092))))) (node (node (node (node (node (lf 155653) (lf 125356405981236) (lf 155653) (lf 155653)) (lf 6912532487) (lf 6510223437) (lf 3416479)) (node (node (lf 110512261111943) (lf 2064491) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 9224371956933029675162) (lf 3375425)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 130307766132933) (lf 3342701)) (node (lf 51129237069845) (lf 1477220814650114056) (lf 811059) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 1597542) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1728595) (lf 3375385)) (node (lf 112710479093893) (lf 1387141674136125476) (lf 139103053766869) (lf 3490121)) (node (lf 17044108140563) (lf 1614019) (lf 136904835899561) (lf 3449251)) (node (lf 6936696433977169445004) (lf 1044949476249731208) (lf 3080313) (lf 11274616862))) (node (node (node (lf 1543626759) (lf 117661971955796) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 1531274456545771540) (lf 3309861)) (node (lf 7674638256168252833928) (lf 170427658059798) (lf 123710025162959) (lf 3359063)) (node (lf 84023517438318590189256710) (lf 112713432342661) (lf 7315693613) (lf 9663922192)) (node (lf 811043) (lf 7315497029) (lf 16980599003) (lf 1335363))) (node (node (node (lf 40134925950983) (lf 15033221216) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 1540278906820018198) (lf 3375413)) (node (lf 46732801122323) (lf 1548349) (lf 1153045214564942032) (lf 3514795)) (node (lf 6789122479188201341064) (lf 56629748359175) (lf 16040935630) (lf 10200793112)) (node (lf 99517413531813) (lf 7449731143) (lf 3129454) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 6510223377) (lf 3383707)) (node (lf 92919001325701) (lf 1466419) (lf 51133398294557) (lf 3506497)) (node (lf 99516339658901) (lf 1564846) (lf 1062977070778040516) (lf 3441009)) (node (lf 51131384569877) (lf 128107132035271) (lf 2023651) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 6107619411) (lf 3490073)) (node (lf 9961593105863934074886) (lf 101716973740197) (lf 139103322218709) (lf 3244363)) (node (lf 2080579607) (lf 1613893) (lf 136355080077480) (lf 3187075)) (node (lf 157232243359766) (lf 12175328519692063703106) (lf 3080313) (lf 13422362654))) (node (node (node (lf 4765048839) (lf 14227955796) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 121510330785941) (lf 3326247)) (node (lf 10134659219) (lf 136901614280873) (lf 193520556802128) (lf 3490135)) (node (lf 117657878806662) (lf 125908377247941) (lf 139104127590573) (lf 13087408144)) (node (lf 1859747) (lf 15906513101) (lf 141304224653533) (lf 14362632278))) (node (node (node (lf 22541666230281) (lf 16913268832) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715618958) (lf 1108007568553951382) (lf 3506485)) (node (lf 29138736029701) (lf 4094074909) (lf 1153045214430625952) (lf 3391845)) (node (lf 828750302635278472) (lf 98531217785703672605851654) (lf 7449976881) (lf 13087473688)) (node (lf 125905692565637) (lf 14027448519) (lf 17249042656) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (lf 1333091880732491784) (lf 123709085573265) (lf 3293455)) (node (lf 110511187435657) (lf 483379) (lf 51132995575837) (lf 3211591)) (node (lf 117110136316053) (lf 21475328048) (lf 1062977070777794724) (lf 3539313)) (node (lf 88521223397525) (lf 114912455598217) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 14295916691) (lf 3391773)) (node (lf 1187857) (lf 103915996881045) (lf 139103322218653) (lf 3359055)) (node (lf 5838675991) (lf 46734143692805) (lf 876643) (lf 3383707)) (node (lf 123705863938201) (lf 1695939) (lf 140754200477928) (lf 15301640222))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 117112082825364) (lf 3457321)) (node (lf 10403111059) (lf 136351858458792) (lf 23623114832) (lf 3277149)) (node (lf 1261021641035644936) (lf 7822338331541218279556) (lf 909415) (lf 123154966773776)) (node (lf 29139809902597) (lf 13758931085) (lf 1153060609606910172) (lf 1335398))) (node (node (node (lf 79790579942186610048679940) (lf 136354743648356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 401455) (lf 6241869851) (lf 3424567)) (node (lf 46731190509573) (lf 139100906021045) (lf 1053967672365564066) (lf 3539301)) (node (lf 50029859676187) (lf 118210990497927) (lf 202317522370608) (lf 123155503644696)) (node (lf 8412526037914533249156) (lf 13893165199) (lf 3187075) (lf 136350717116456)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 123709085524113) (lf 3391763)) (node (lf 42333143965709) (lf 837768498751226002) (lf 12839366271999003951132) (lf 3375433)) (node (lf 117110136283269) (lf 565315) (lf 1612349146651181094) (lf 3252619)) (node (lf 103914654638229) (lf 936859236700815496) (lf 1728691) (lf 15771861020))) (node (node (node (lf 1105927) (lf 13422649416) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1744981) (lf 3490079)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 139103053652125) (lf 3424597)) (node (lf 2080563207) (lf 55531042021381) (lf 1925347) (lf 3506559)) (node (lf 123156108116112) (lf 1679437) (lf 140754200363192) (lf 16643981342))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 188022327492678) (lf 3244331)) (node (lf 15944596496403) (lf 8254890043) (lf 123710025113761) (lf 3408225)) (node (lf 88520954929289) (lf 47834058006599) (lf 909359) (lf 15771762704)) (node (lf 55528357404677) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 2064547))) (node (node (node (lf 92918464454791) (lf 16643981414) (lf 92918464454791) (lf 92918464454791)) (lf 3288670225) (lf 14832853147) (lf 3391803)) (node (lf 83418980840616371454885892) (lf 139100905971869) (lf 1603340847750594628) (lf 3457383)) (node (lf 120409073885339) (lf 1646665) (lf 1007715) (lf 15771828248)) (node (lf 2751782919) (lf 5436465225) (lf 3260675) (lf 109963242962996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080431156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 6510223433) (lf 3449251)) (node (node (lf 84122371432581) (lf 2064619) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 1810525) (lf 3408193)) (node (lf 117108525670547) (lf 1135011022027194524) (lf 130307766132901) (lf 3285391)) (node (lf 51131384569883) (lf 1477224663142154248) (lf 679987) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 5839167571) (lf 3408153)) (node (lf 918828891648401540) (lf 1387141674136125460) (lf 121510733455517) (lf 3539273)) (node (lf 1677910035) (lf 1630403) (lf 128108474212521) (lf 3473785)) (node (lf 8117288054694580748428) (lf 647245) (lf 3080313) (lf 12080021534))) (node (node (node (lf 2617368583) (lf 123159530176596) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 1531270608053633044) (lf 3326245)) (node (lf 1204243) (lf 20804059158) (lf 123160269373646) (lf 3408215)) (node (lf 118207768879251) (lf 125908377215173) (lf 7315497005) (lf 10939924496)) (node (lf 1351843) (lf 7315628109) (lf 16980598971) (lf 1597603))) (node (node (node (lf 22541666164741) (lf 15033262176) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 135804653068439) (lf 3391797)) (node (lf 15944596496389) (lf 4094124085) (lf 1013431976714698912) (lf 3539297)) (node (lf 720660063086346376) (lf 56630687948871) (lf 16040935598) (lf 10939990040)) (node (lf 125905692598437) (lf 5302181903) (lf 25636585582) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 16912908340) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 101553310987325458780586000) (lf 3178761)) (node (lf 110511187370117) (lf 434227) (lf 53332555767885) (lf 3522881)) (node (lf 117108525703317) (lf 21475328048) (lf 1062977070778040484) (lf 3457393)) (node (lf 51131384569869) (lf 114912455614601) (lf 2023635) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 2064451) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 5839151123) (lf 3522841)) (node (lf 96216999387271) (lf 103916265447589) (lf 123709890928797) (lf 3260747)) (node (lf 47830836387863) (lf 46734412161093) (lf 128108407095464) (lf 3219847)) (node (lf 157232243359758) (lf 1695949) (lf 141303956300009) (lf 14227767326))) (node (node (node (lf 9597689991) (lf 15772319828) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 121510330671253) (lf 3375401)) (node (lf 10403094675) (lf 136901614280857) (lf 193520556802128) (lf 3539287)) (node (lf 1253401) (lf 117111747289221) (lf 1067481769849749676) (lf 109960827043856)) (node (lf 1351717) (lf 14027432077) (lf 141304224653501) (lf 15033720928))) (node (node (node (lf 40133852274697) (lf 15301656676) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 1108003719927611542) (lf 3522869)) (node (lf 46730922074117) (lf 4094009373) (lf 1859683) (lf 3424613)) (node (lf 828750302635262088) (lf 98531217821735768159698950) (lf 7449747505) (lf 109961363914776)) (node (lf 125906229436549) (lf 14966989007) (lf 17249009888) (lf 11275124776)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 101716168319113) (lf 123709085556937) (lf 3326223)) (node (lf 110512261177481) (lf 417811) (lf 12839366271999406669852) (lf 3227975)) (node (lf 99516339626117) (lf 2621488) (lf 56631493189671) (lf 3359091)) (node (lf 103914654638235) (lf 128106595131529) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 14698602707) (lf 3522845)) (node (lf 10035389090457605734408) (lf 846777897163571364) (lf 139103053717709) (lf 3211601)) (node (lf 2080563219) (lf 55530236715013) (lf 1007723) (lf 3408255)) (node (lf 123705863938193) (lf 1794255) (lf 1153058410315186360) (lf 835614))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 990909030104334484) (lf 3506473)) (node (lf 12013723795) (lf 136351858458776) (lf 193520556802128) (lf 3293533)) (node (lf 153933305790472) (lf 8412634141899923931268) (lf 7449927759) (lf 125353990062096)) (node (lf 55528894308389) (lf 15906611405) (lf 1153060609606910140) (lf 1335403))) (node (node (node (lf 79791760533807327459983364) (lf 16913301604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703017) (lf 12765696388745191374874) (lf 3473719)) (node (lf 46732801187861) (lf 139100906021021) (lf 1876069) (lf 3359079)) (node (lf 10404369013426501156891) (lf 118211393151111) (lf 1657385143260282928) (lf 125354526933016)) (node (lf 1368103) (lf 8781650092566125265038) (lf 3195139) (lf 16912810024)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 1008921229322191048) (lf 3178773)) (node (lf 86321394720901) (lf 1482805) (lf 123709890978005) (lf 3408201)) (node (lf 6641530511650192507012) (lf 581699) (lf 1612345298024710182) (lf 3375481)) (node (lf 121506840682637) (lf 8560226109437932765320) (lf 1126035161941164210) (lf 136349911810076))) (node (node (node (lf 1543577607) (lf 15772221512) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 51132995624981) (lf 3522847)) (node (lf 7674638247921714299016) (lf 846777897163456660) (lf 8265136760400524181660) (lf 3473749)) (node (lf 47830836371463) (lf 97926681079912863791333380) (lf 2056427) (lf 3539327)) (node (lf 303139) (lf 6241787981) (lf 2056315) (lf 2064414))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 188022327492630) (lf 3260715)) (node (lf 46730922074131) (lf 11585104750433446281242) (lf 141302345490593) (lf 3440993)) (node (lf 101715631349911) (lf 56630151028807) (lf 7449927759) (lf 136349106503696)) (node (lf 55528894275589) (lf 1695823) (lf 25636585582) (lf 98967321215016))) (node (node (node (lf 110510650499207) (lf 2064486) (lf 110510650499207) (lf 110510650499207)) (lf 401449) (lf 14967070931) (lf 3277117)) (node (lf 86321931657363) (lf 139100905906333) (lf 1603340847750594596) (lf 3506535)) (node (lf 102265051635858) (lf 44535120453701) (lf 1007699) (lf 136349643374616)) (node (lf 6912548903) (lf 6510223439) (lf 3293443) (lf 116560312827956))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 53331750363153) (lf 3514795)) (node (node (lf 92918464454789) (lf 16913465464) (lf 92918464454789) (lf 92918464454789)) (lf 97318457409704) (lf 53332555817045) (lf 3440961)) (node (lf 117110136283283) (lf 12819316910) (lf 128108474179749) (lf 3375473)) (node (lf 33537050976269) (lf 1477224663142137864) (lf 1666398938913718322) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 6107603027) (lf 3424537)) (node (lf 918828892453707908) (lf 1387137825643986964) (lf 139103053766813) (lf 3162443)) (node (lf 47830433718291) (lf 1728707) (lf 136904835670185) (lf 3506553)) (node (lf 8117414157133615939724) (lf 745549) (lf 3080313) (lf 548894))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 12544200348022960848916) (lf 3211559)) (node (lf 1543675923) (lf 170427658059798) (lf 122610177982670) (lf 3424599)) (node (lf 118207768879239) (lf 117111478853765) (lf 13429720636300764741676) (lf 92368640737296)) (node (lf 1368227) (lf 14027432133) (lf 141304224768237) (lf 13423108168))) (node (node (node (lf 40133852209157) (lf 15772418144) (lf 40133852209157) (lf 40133852209157)) (lf 11879702671) (lf 1108007568553951430) (lf 3424565)) (node (lf 29139004497941) (lf 4094124061) (lf 1153045214564941984) (lf 3342691)) (node (lf 828750302635278484) (lf 56630687883271) (lf 131407344681134) (lf 92369177608216)) (node (lf 99517145063557) (lf 7449731087) (lf 141304224751841) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 123709085573321) (lf 3211529)) (node (lf 110512261111941) (lf 3959857203) (lf 53332555767837) (lf 3547567)) (node (lf 99516071190661) (lf 21475328048) (lf 1044961022799544484) (lf 3482023)) (node (lf 10478164998020038606868) (lf 128106595147913) (lf 2023603) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 2064579) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 14430150867) (lf 3162395)) (node (lf 113809185431687) (lf 103916265447573) (lf 139103322218701) (lf 3293515)) (node (lf 1677910023) (lf 55530505183301) (lf 893035) (lf 3416479)) (node (lf 157232243326990) (lf 1679555) (lf 141303956299961) (lf 14362001438))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 120960574963908) (lf 3408169)) (node (lf 12013707411) (lf 136901614182553) (lf 23623114844) (lf 3391835)) (node (lf 1261021641035644936) (lf 125908377182341) (lf 1135037413930401964) (lf 116557896908816)) (node (lf 29140078370853) (lf 14832738501) (lf 141304224522429) (lf 15302156388))) (node (node (node (lf 40134926016521) (lf 15301697636) (lf 40134926016521) (lf 40134926016521)) (lf 3288719401) (lf 1108007568553853078) (lf 3359031)) (node (lf 46732801155093) (lf 11658617006051033448476) (lf 6913040483) (lf 3457381)) (node (lf 1269787) (lf 118211393167559) (lf 7315529777) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 141304157634784) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 114912724066449) (lf 3457297)) (node (lf 110512261243017) (lf 12550840499) (lf 12839366271999406604316) (lf 3293511)) (node (lf 117108525670533) (lf 21475328048) (lf 61029808136231) (lf 3391859)) (node (lf 86322065875085) (lf 128107132035209) (lf 1859795) (lf 10469818396))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 14430134419) (lf 3359007)) (node (lf 114910844690577) (lf 846777897163571348) (lf 121510330736797) (lf 3375445)) (node (lf 47830836371475) (lf 55531042086981) (lf 1941739) (lf 3441023)) (node (lf 123705863905425) (lf 1794243) (lf 140754200477880) (lf 876574))) (node (node (node (lf 11208417415) (lf 14362132566) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 120960574849172) (lf 3522857)) (node (lf 7748434236364146507923) (lf 136351858360472) (lf 141302345490653) (lf 3318163)) (node (lf 153933305774088) (lf 8412670172895966150788) (lf 7449927727) (lf 9664512016)) (node (lf 55528088969221) (lf 14832738445) (lf 1153060609606779068) (lf 1925283))) (node (node (node (lf 79791760605864921497911300) (lf 876646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 14967087323) (lf 3506487)) (node (lf 46732801122309) (lf 103915996946589) (lf 55531981545509) (lf 3408231)) (node (lf 10404369013426366930962) (lf 927851487757353094) (lf 202317522141232) (lf 10201382936)) (node (lf 3154452519) (lf 1712209) (lf 3227907) (lf 12080144436)))) (node (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 941365585509941392) (lf 3277077)) (node (lf 95118293082253) (lf 33538661834773) (lf 139103322218715) (lf 3424585)) (node (lf 7822122132367603810436) (lf 680003) (lf 1612349146650951718) (lf 3408249)) (node (lf 121508719763613) (lf 1044945627757707400) (lf 16712130775) (lf 16912711708))) (node (node (node (lf 2617319431) (lf 136352864600136) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 51132995510293) (lf 3178789)) (node (lf 7674638256168252850316) (lf 20804157478) (lf 9298167940976811278492) (lf 3490133)) (node (lf 5838725143) (lf 117111747322053) (lf 1941613) (lf 83572547584016)) (node (lf 319523) (lf 7315529805) (lf 1007707) (lf 11275624488))) (node (node (node (lf 22541666164743) (lf 16913186902) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 1540278906820018198) (lf 3309867)) (node (lf 29139004465171) (lf 12685107355) (lf 141302345474209) (lf 3473761)) (node (lf 88520954912905) (lf 56630687899719) (lf 7449927727) (lf 16912613392)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 25636585582) (lf 11274838056))) (node (node (node (lf 92919001325703) (lf 16643981419) (lf 92919001325703) (lf 92919001325703)) (lf 3288670225) (lf 16846151899) (lf 3326269)) (node (lf 99516071190675) (lf 851282596235411612) (lf 1603336999258325028) (lf 3539303)) (node (lf 119859250946194) (lf 44535120453641) (lf 1007667) (lf 16912678936)) (node (lf 56627600613383) (lf 53331750395977) (lf 3326211) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x116a444c35f08b5 0x12e43ce488b86ca 0x223617182eb0bb2 0x223e31387230db9) (w 0x224608a81e70579 0x1782449c42508b9 0x1cbc37548958afa 0x118244cc709112f)) (q (w 0x188c44dc60b0d86 0x227e07782a4913b 0x1ccc36148a1851a 0x19ba452c69b1147) (w 0x22a631188a78e66 0x22ae14681510582 0x7dc15f48ad81de 0x18fc32d81e1045a))) (q (q (w 0x17c42fb85f30bf2 0x4cc0a848af800a 0x22ce2a985de9163 0xee405380af0179) (w 0x64c066817c815f 0x6a416f817e8327 0x228c31148b5834a 0x17842bf82c0916f)) (q (w 0x181c39b86771173 0x22ee36386cb0c0a 0x114245ec58508b9 0xb0245fc5d30b26) (w 0x230e09f88c1851a 0x1172462c7330e61 0x231e212813f1176 0x11a6234858d08dd)))) (q (q (q (w 0x114a237c4c306de 0x232e08d88c9868e 0x16e2466c12d08c1 0x16242e948cf8596) (w 0x234e277851891a3 0x169c39887330e39 0x235e089845091ab 0xb3c46cc5270b75)) (q (w 0x1f7440685e711b7 0x237640587fb1002 0x237e36187330d6d 0x18cc470c72f0d09) (w 0x184439686a88c67 0x1ccc36c46118756 0x134c472c73111c7 0x182c38a858691cf))) (q (q (w 0xb2416687f28e2b 0x199e391866691d3 0x23ae37d870f0d91 0x1ae2476c58109fd) (w 0x23c636d88ef8e5e 0x1b0a479c5250a15 0x1b8c37048e391c6 0x134c47bc68b11eb)) (q (w 0x238433248f98626 0x23d426848e1861a 0x1c8c35d48fb8e76 0x116c2be85dc8d77) (w 0x112447884cc91fb 0x23fe19f844e899b 0x23a43ee82cf1015 0x24061b9846891d3))))) (q (q (q (q (w 0x1a0a481c2cb11b1 0x229c34149058e66 0x1a1c33382a8920f 0x163c15b4667861a) (w 0x242e19f84569213 0x1c1a486c28d054d 0x244637a890f8e66 0x244e4058113109d)) (q (w 0x203248ac9070629 0x1c9a48bc8510226 0x1b8637085a70c0e 0xeac32f86d70d5d) (w 0x167c2db4919845a 0x247641f88331237 0x41c48fc299056d 0xf941f388fc9243))) (q (q (w 0x248e29385b891fb 0x175a492c3730031 0x1804330492785c6 0x167c2dc4661845a) (w 0x1994397871e9253 0x24b648685a71257 0x116a497c42f08a1 0x160c27f4931912a)) (q (w 0x24d617d85d69267 0xc5249bc4b908a1 0xe8249cc4d311ee 0x199249dc39f078e) (w 0x20ac00c493d8e5e 0x1b8c335482b8fb2 0xa9c4a0c6bf127f 0xa344a2c4451287)))) (q (q (q (w 0x1bbc38786bc928f 0x252e27f84451293 0xc544a6c9050e61 0x1afe37186be929f) (w 0x24924a8c2cb0b69 0x6cc3d84925864a 0x7140e3822092a7 0x255e29f85da92ab)) (q (w 0x1a1c4acc7230e41 0xc544aec5a512b7 0x2586260890092bf 0x17824b1c7330de9) (w 0x170c24149658b7e 0x25a62c2844492cf 0x13aa32fc65f0459 0x243c398496b8966))) (q (q (w 0x24d24b6c5df121f 0x5e4241496f8966 0x225422e44398872 0x1e843d4801892e3) (w 0x25ce48383108f53 0x19be305866f0585 0x754333c27d0ccd 0x180c342831092eb)) (q (w 0x25e615289778cca 0x25f6175897b851a 0x12dc485497f81ce 0x260613e83169217) (w 0x260e3b782cd0ff9 0xafc4c2c57f0bc1 0x26263418310930f 0xc5a4b9c973057d)))))) (q (q (q (q (q (w 0x4240b6498b8502 0x263e1e8854e931b 0x24c24c8c3450a1d 0x181430387370d96) (w 0x181e15f86730cee 0x1cdc363c7230d8d 0x17844c9c45b1263 0x181e303857f0b0a)) (q (w 0x1b744cac7230d3d 0x19ca4cbc4d3070a 0x266639b86738e46 0x1d8a4cdc5e1057e) (w 0x1bc39f499d827e 0x267e38d85f680df 0x153a4d0c0050cb6 0x268e285850f04ae))) (q (q (w 0x153c12882570449 0x269e17c823e934b 0x269a4d4c7230ca1 0x1b7426942f385e6) (w 0x1a7e1c0869f0c0a 0xeac002899f0d55 0x269e14682a2933f 0x26ae35c872f0d39)) (q (w 0xc4a4d6c5490a15 0x1a1c18a49af85c6 0x1432302c6051363 0xa3415f49b38a92) (w 0xbd417e823e936b 0x26e60ea84fe936f 0x134c4ddc8e50bc1 0x17fe30085fe937b)))) (q (q (q (w 0x263a06bc29901ad 0x1434112850f04a2 0x1332300c2cb03d2 0x160427d498f81b2) (w 0x180c35c86eb0882 0x1b2e37186ca8dd7 0x270622d89bf8cee 0x247a4e1c6d9099d)) (q (w 0x754106491f8206 0x1b0c30589c2938b 0x170c2ce460b88b6 0x123c07a8442938f) (w 0x133c47b83109393 0x2736212845a9397 0x11824e7c40509a9 0x9f418a49d1937e))) (q (q (w 0x26fe4df82c293a7 0x1954351c6e30d45 0x18b6304862c93ab 0x11024ebc40b09a5) (w 0x3a43c349d98662 0x17e42fb80048f0f 0x180c31281568bef 0x276e03581548bf3)) (q (w 0x27763fd83311005 0xc524efc12102a1 0x182432b49e184da 0x19e630486788caf) (w 0x19b2486c0ef1219 0x2684116466d8c12 0x278e20284cc9343 0xafa32dc65b0459))))) (q (q (q (q (w 0x1aac1d549e58afe 0xbdc178823e8d57 0x1c36387870c85ef 0x13542bc89e78dbe) (w 0x844302865093d3 0x194619883808c0b 0x278a4f5c5eb0b65 0x1cbc31249ed891e)) (q (w 0x225c34e46658cca 0x27c613e89c493df 0x1c4a4f9c0e90f19 0x182634685790c12) (w 0xa9a4fac253056d 0x4ac45649f781de 0x1a8638786a093f3 0x11123c3c0ef0f0d))) (q (q (w 0x2740d449ab9356 0x180c35c844893f7 0x1b43a349fd8656 0x152c28649ff80e2) (w 0x280e09582c49403 0x1102502c8ef0c49 0x17c40024a07891a 0x1ae422145f18be6)) (q (w 0x1c3c32945f38c06 0x117a504c6290c07 0x282e09988b1116e 0x117a506c48f099d) (w 0x1c8c3134a0f937e 0x544508c6870c4f 0x1eba50ac3151427 0x55a50bc1330256)))) (q (q (q (w 0x24143614a1980ce 0x1a7a482c45b062e 0x15b4269469f880a 0x28761a7850e9437) (w 0x55250fc58508bd 0x55a508c3171422 0x1cac3174a2181d6 0x18ac49f82a48c5f)) (q (w 0x238c269493f82a2 0xd3c22b4a2388c2 0x289e47b84d4944b 0x10145114a29862a) (w 0x28b6247860a9457 0x194c38786751369 0x1ccc3264a2f93e2 0x28ce13d875e9463))) (q (q (w 0x16ea51ac13f0f79 0x25dc1514a37859e 0x28e604b816c92ef 0x9ec18b4a3b859e) (w 0x28fe09f87ac947b 0xc12520c2cd0b71 0x15ca180c3010466 0x290e2ee8305921e)) (q (w 0x291618a89070589 0x22a616288a902a1 0x13922fcc5f90d71 0x18a40aa4a4787d6) (w 0x844329c6530e1e 0x284e50983169493 0x1ba2525c42f08a5 0x160c27e4a4d8e66))))))) (q (q (q (q (q (q (w 0x842528c2a7149f 0x15ec2f24a5380e2 0x93415a45e58a32 0x295612885d50b2a) (w 0x295e0b881731231 0x15da398ca4d0e61 0x1c8c39b4a4d921e 0x10d4260846694b3)) (q (w 0xcc4476844494b7 0x1b0e51886c291db 0x237e44988df0885 0x2976038806b0e99) (w 0x1bda52fc5210b71 0x160428e4a618e5e 0x2996391870a94c7 0x177a533c6f90ae6))) (q (q (w 0x29a637c87230e6e 0x146a535c7070aed 0xac15c4a6794ce 0xb1a536c10f02da) (w 0x287e33a86c9143e 0x287a537c8990ae5 0x10542754a1f827e 0x1c8c3764a71895e)) (q (w 0xdfe1bf85768ddb 0x1752539c94909f5 0x296437c4a758a7e 0xace159851094b3) (w 0x1ae237dc70f0df5 0x128427346b994c2 0x28c437a4a618982 0x1bbe38786ee8deb)))) (q (q (q (w 0xada518c10b0579 0x121406c85d70b2a 0x140253bc441088a 0xadc0e6859514ea) (w 0x298c22f4a75857a 0x29e6451871c94c7 0x29ee21285a308ba 0x29f6014802b0579)) (q (w 0x114a53fc5531091 0x166415a4a818226 0x2a162cc82b89507 0x13aa543c42f1501) (w 0x17fc0024a898796 0x64404c8a568bff 0x13042344099831e 0x2a3612885109517))) (q (q (w 0xae2547c2390605 0x25342f14a9183da 0x2a562a983131527 0xae254bc4ef0a35) (w 0x299439049f593ea 0x24003814a8e43 0x2a662a9857294cb 0x1a3254dc4df02d9)) (q (w 0x2a76189868d8d1e 0x2a7e1af84ef0a39 0x1172550c5bd0bb1 0xd140f849319262) (w 0x178a551c2b908a6 0x1c8c37c4aa594b2 0x2a9e25584508df3 0x237a554c3eb0745))))) (q (q (q (q (w 0xb422948df884a 0x18f6347863c9557 0x1442556c5030ba5 0x4fc3da4aaf8b22) (w 0x210419888749563 0xa6e0e4829a9567 0x158a2b3c5390acd 0xc941bc45638a72)) (q (w 0x14e629c856486f3 0x13ca1bbc32506ed 0xc8c1a844f38652 0xd5e191835686a3) (w 0xd521a9c32306a5 0x71c10443558646 0x153629b854c8413 0x7c22a7c5370a9d))) (q (q (w 0x7140f741f1838a 0x7ce0e281f283df 0x151a2b2c59f0b65 0x6fc10245478a5e) (w 0xcf618d833c840b 0xdb21b4c31d06d1 0xc741b5436d863a 0x77e0de81de86d7)) (q (w 0x782278c53309e1 0x4fc16241e1837a 0xbe617c8a54956b 0x2ba4d2c5371349) (w 0x6f445740af8026 0x17f62fe8004837b 0x122fac5f50009 0x186c06440058bf6)))) (q (q (q (w 0x17ee32c822c8193 0xb72116c65d0459 0x1a9c1d542dd8cf6 0x196635483aa8c37) (w 0xeaa32ec6ad0755 0x1ac41d5467b8d5e 0xfa635983e88757 0x13c223ac6cf08e9)) (q (w 0x1c5c2c344f18dce 0x161e38c85868d4f 0xfa231bc7330c6d 0x1cbc06443e98e66) (w 0xb7639782dc8193 0x1a9a23ac72f08e9 0x1c3c30b46a78e5e 0x161e39185868c2f))) (q (q (w 0x18ea315c6e30c55 0x1a3c31a463b8dc6 0x186634786188c6b 0x17d230dc72b0c35) (w 0x1cb42fd45f58e5a 0x196639686588bf7 0x1a52320c71b0c81 0x1c14002468f8e36)) (q (w 0x8b6382822c800b 0x184a32ec7050cb9 0x1b5c34b46138dae 0x1a5e36b86d48d2b) (w 0x19ea2fec6d70bf9 0x1a0430a467b8dae 0x191634086448c2b 0x192a318c6810c61)))))) (q (q (q (q (q (w 0x1a0433f464b8d02 0x1a0641380188cff 0x621d9c3b30031 0xc8c00c4327864e) (w 0x1aa641280188647 0x6218cc3190031 0xca400c4325864a 0xebe1d780188653)) (q (w 0x621dbc3b70031 0x207c00c46ad8fc2 0x1ac640880188d5f 0x62359c8150031) (w 0x206400c46cf905e 0x1b5e41180188dab 0x62371c76b0031 0x1fe400c46e7903a))) (q (q (w 0x1c3e3a580188e0b 0xee200cc78b0031 0x1f141dc4017802e 0x3600683b88e2f) (w 0x1c5a009c0130771 0x1f5c34043b98fae 0x13ce0e584f28d03 0xc62354c7d50d51)) (q (w 0x72c19443198f86 0x13c60e184f08653 0x1aba356c7bf0d59 0x1f1c35846af8f9e) (w 0x1ace3e486b28d63 0x1b52367c7db0d9d 0x1f4c36b46d58f96 0x1b8e3b286e28daf)))) (q (q (q (w 0x1c12373c7cd0dcd 0x1d1438747058f82 0x663c180188e1f 0x2ba300c5230c01) (w 0x75452840af800e 0x1c664ae83168e2f 0xa8a38dc1d50a01 0xc9a391c1d51266)) (q (w 0x114422b8433068e 0xbac3cf472b8956 0xa4414789a08e5b 0xaa415281d30e5f) (w 0x27d401581f08e67 0x225c39147458572 0x5c4154723927a 0x1d2e440800d0026))) (q (q (w 0xb023b5c13f0581 0x1f1639e878b8cf2 0x1f5e2a682590bad 0x114422b83d10b26) (w 0xa923f0c4ab117e 0x1fe614685a51256 0x20460f482990571 0x169c40ac95b0621)) (q (w 0x1c6617587189033 0x207608081110d59 0x207e3fd835f1009 0x257a411c5531009) (w 0x79c15c48258502 0x1f5e3eb85d2904f 0x235c417c4330645 0xf443eb48af88ae))))) (q (q (q (q (w 0x22ec4494933889e 0x1c86390857892b7 0xbac1884a518b46 0x2ade47082a294ab) (w 0x178255cc485099d 0x4842364abb8b82 0x2afe1fb80c2957b 0x267a560c0330569)) (q (w 0x11224cfc429084e 0x10141c34ac381d2 0x28165028448958b 0x189c4d84ac782ae) (w 0x13fa564c1571363 0x3642c082bd039a 0x1532565c4490882 0x225c5654acd84ae))) (q (q (w 0xf545664acf91de 0x163c2ea85d7056a 0x25a41524ad18b12 0x2682569c93d11de) (w 0x30a4d0c1f903fe 0x4942fb4ad580ba 0x154c0fe851a95af 0x1a344e94ad989de)) (q (w 0x2b762d5872915b7 0x2b7e1fe84030755 0x15c2570c5950bb1 0x164c2364ae38a82) (w 0x2b9e072815695cb 0x22e2574c1fd152d 0x14c42b94aeb8256 0x18b43894aed8a5e)))) (q (q (q (w 0x2bc624383aa95df 0x1c0633d87010a8d 0x121c4b288e5099d 0x2bd614a82c095e7) (w 0x121c2204af7824a 0x2bee24384ce95f3 0x54257ec48512ad 0x153257fc0dd0246)) (q (w 0x22542214b0187aa 0x1b6c36c88ef118a 0x16141604b03899e 0x23bc4538443160b) (w 0x4ac0a886250c46 0xbbc116867c960f 0x187e002861e845b 0x2b7c244c489099d))) (q (q (w 0x2c2608c84508cfb 0xdc41cd4b0b8972 0x1c4447a84d2961b 0x2c4625a88fe961f) (w 0x17f2589c11b08a1 0x154c28c4b1581b6 0xd6443d8b1789de 0x2c6e1fe84d49633)) (q (w 0x15c254eca9d0e51 0x100c26a4b1d8a7e 0x17c0948154963f 0x14bc29885709643) (w 0x2b5e0978ad69647 0x6aa592c12b0581 0x231445c4b278c7a 0x1b9436c86791653)))))))) (q (q (q (q (q (q (q (w 0x2cb62178b089657 0x1102597c2610bbd 0x178a598c31f0636 0x14c42ef4b3384c2) (w 0x27945974b358a6a 0x14cc27e4b3784be 0x2cee2c1851c9673 0x3ea59ec25f0589)) (q (w 0x12428e40fb8c3e 0x98412f8a968c3f 0x194076815684c3 0x2d063778724967f) (w 0x110c2248337133d 0x11c30f4b319662 0x2d0e31687288c3f 0x13ea5a2c5a902aa))) (q (q (w 0xfe43554b4789de 0x2d2e05581ae9693 0x1b4c06e80db0931 0x2d36355865d0bee) (w 0x2d3e15d85950bad 0x16aa5a8c3c509f5 0xb8c1884b539686 0x134c1f085dc96ab)) (q (w 0x2ce62978b3896af 0x1aba5acc0370645 0x2d6e00680170026 0x2d7631486030421) (w 0x28260ab8a090425 0x2d625afc57b16ad 0x4842344b59838a 0x14bc29984fa96c3)))) (q (q (q (w 0x2d962e085de96c7 0x2d9e22983cf097d 0x1aaa5b4c0170649 0xfdc1d04b6b8d1e) (w 0x2dbe447815496db 0x5c00680130da9 0x23142f04b7190b6 0x2a8a5bac68316e7)) (q (w 0x232c14c810713ea 0x2dde34683109547 0x17825bacb750621 0x1a1c1884b798e7a) (w 0x23142f14b7b8c4e 0x2a4e549831496fb 0x2ca25bfc5c50bb1 0x2e063418b29914e))) (q (q (w 0x1bd41084b83862a 0x2e1e19a8382970b 0x13bc57483e30a39 0xf3c1aa4b8983fa) (w 0x41c5c5c45108a6 0x2cfc2fb4b8d8012 0x1bfa57fcb2115fe 0x3a45814b218cf2)) (q (w 0x23bc2224b8f891e 0x2be62138af89723 0x261a5c9cb7d0db1 0xd6455e4987918a) (w 0x2e5639e85e2957b 0x133a5cbc89716c5 0x2e1428e48f791ee 0x53a5ccc4ef03fa))))) (q (q (q (q (w 0x24e25cdc6770c56 0x2e7e13e8b9d880a 0x2c1a20ec3eb0839 0x71415a4ba181d2) (w 0x223c2694ba38392 0x2e9e08c8780974b 0x2da61b7837316d1 0x1a0c4b18ad90f69)) (q (w 0x2ea63d9827d062a 0x2eae095827d1705 0x229c1604ba99752 0x41c1924bad8d06) (w 0x2ec64f384d0975f 0xe8a465c42f1195 0x29121a1c4170686 0x10441d04bb383fa))) (q (q (w 0x24ec1ab839e976b 0x2ede59486229277 0xd0a5dccb2b09a5 0x14ec27943438112) (w 0x2eee083845289e7 0x110a5dec1fd0c09 0x2efe26788f191e2 0x1772560cac1056d)) (q (w 0x134a5e0c4cf11ca 0x1b8426a4bc387f2 0x9861308314978b 0xda25e3c3d106a9) (w 0x4ac0d74bc98096 0x2f3602e821e9797 0xb0a5e7c201057d 0x17f456b8bd18406)))) (q (q (q (w 0x14625e9c65f0cb6 0x134c5eac3e107be 0x2f661ac838097af 0xc7418d8381101d) (w 0x2f7612481de97b7 0x134a5efc8f50e4d 0x42c15b4be1880e 0x2f9620784e897c7)) (q (w 0x16da5f3c6a70e69 0x8e41854be98bce 0x43c0b643098612 0x12ac22b430b811a) (w 0x2fb628187d697d7 0x178a5f7c70d0ae1 0xcc41c14bf18e76 0x133c471845c97e7))) (q (q (w 0x2fde20e80bc97eb 0x134a5fcc53f09f5 0x2f7e20285a317be 0xc9a5fdc08502d9) (w 0xfc41bb4bfd8102 0x10dc2368bff88d6 0xd7428c4c018b3e 0x154c2f14c038aaa)) (q (w 0x2ec65d88576980b 0x2832603c3310999 0x4fc44946e18dc2 0xdc28381f09813) (w 0x59c027816c9817 0x303e542850e981b 0xcf62f886910679 0x7c615c89f503e1)))))) (q (q (q (q (q (w 0x2462348c3e306d5 0x17841f1855b0b82 0x228c462845b0bc6 0x154c3658bf09823) (w 0x168a609c88917e3 0x228c22e4c158e3a 0x3066217846c982f 0x306e08d81070d59)) (q (w 0x26f436c857d182d 0xcc456149bd89a6 0x26ee4dd84ce9587 0xfa260bc5590bb9) (w 0x228c2ac835b11fa 0x23ac28c43e9918a 0x23ac28e48fd88c2 0x3076217844e91d7))) (q (q (w 0x252a60fc9f51815 0x113a610c4ef0662 0xfdc2bb4c23868a 0xe1634d8384984b) (w 0x6aa613c4ab0bb5 0x29cc2224185830a 0x30a6198844894e7 0x117a615c4ef09f9)) (q (w 0x29e42d34c2d8266 0x2d065a085a294f3 0x169c617c8a70e39 0xa34619c2c11863) (w 0x167c1bb8466986b 0x30e614682a4986f 0x30ee227803508a1 0x2632502ca0502a1)))) (q (q (q (w 0xa645ac498d8116 0x112261ec2bd056e 0x1e9a61fc0e9091e 0xc7c18e845f027e) (w 0x31060b084e68f4f 0xa92621cb270d99 0xd1c22b4c459282 0x1a3452a4c47822e)) (q (w 0x2d565aa85d89893 0x169c38e88a30f4d 0xb240f482bc8f4f 0x291e2618a469897) (w 0x1392051c0a31169 0x257a626c4c3081e 0x62c1884c4f84f6 0x314e07a82a498a3))) (q (q (w 0x26e6190831b1371 0x5a262ac25703dd 0x142422a4c57812e 0x316e1a2845298b3) (w 0x133a62ec4b90bb1 0x248a62fc8ef0db6 0xa0449c4c61859e 0x104c2744c638816)) (q (w 0x11ac1f8846c98cb 0x319e2cf846a87e3 0x31a60958b2b099d 0x31ae38a86630549) (w 0x30fa636c28d1649 0x114a61fc68511de 0x1142637c451079e 0x1bbc27f4b6796ce))))) (q (q (q (q (w 0x1b6c4e74c718cd2 0x2eb41884c7391de 0x31de13d831498eb 0x115a63cc1fd1369) (w 0x1c45c24c7b8952 0x119c02c846a970b 0x1206240817e98fb 0x11a263fc3d10a99)) (q (w 0x2b6c37f437586ea 0x320639c8c0495b7 0x3204641c6fb162d 0x146437d8c80990b) (w 0x321e190831d0aa6 0x32262cf842f18f9 0x26ce4d983530a1d 0x15c2643cc871041))) (q (q (w 0x16ca645c4fb1132 0x22fc5f5858d0a06 0x323e33c82be991b 0xa92303c1fd0c0d) (w 0x324e1468c9185d6 0x30ca64ac42f1621 0x43449b4c338afe 0x264264cc42f192f)) (q (w 0x164c63e4c9b8b16 0x6542eb4c9d8b12 0x2a2654485da993f 0xe6a650c28d0d4d) (w 0x115a651c4150682 0x329e0898ca5868a 0x258623789610025 0xdd2654c43308a1)))) (q (q (q (w 0x328c4b04375828e 0x2586040814706e6 0x259a651c43318b5 0x311422249678982) (w 0x113c2c985d2988b 0xe6a655c3c70796 0x4cc4604cad811a 0xa042048576995f)) (q (w 0x32ce12c854e9963 0x2f6a65ac1b7083d 0xdec28c86fd0d46 0x20842a98321063a) (w 0xb3c48d4bdb901e 0x32e613e8576996f 0x24a25cac6791729 0x239c2f14cbb8596))) (q (q (w 0x32fe10a839e997b 0x1d1265dc5271975 0x4344974745812e 0x330e05080c29983) (w 0x20562d382e31029 0x204662c3ed0735 0x24ba663c14708d2 0xd1460e4cc98226)) (q (w 0x333621a846a9997 0x165c2878c550a15 0x333e0808ca298ab 0x2a4a668c08102d5) (w 0x335613e8cd38aa6 0x113a641cc830d91 0x44c15c4cd78956 0x336e1d884c499b3))))))) (q (q (q (q (q (q (w 0x2a762d582811539 0x33760f480ff0571 0x5a266fc09702d5 0x9540f747458e8a) (w 0x338617d82ba84ab 0x1aca671c0890735 0x2134009800d002e 0x3fc08786b299cb)) (q (w 0x7a414b82b499cf 0x33ae01b81ee99d3 0x2dfe11f89b716fd 0x33b607180f70bfd) (w 0x3400980170dc5 0x10d44b34cef8ef6 0x10540094967893e 0xacc2ec4cf1881e))) (q (q (w 0xb02159c5970b26 0x228c4538133117a 0x1cbe39782a499e7 0x224a47fc4a911fd) (w 0x4fc67ac6770d96 0x245455a4cf79186 0x33ee2b784d099f3 0x29e422e88d51129)) (q (w 0x2d4e5a9815094f3 0x161e2c387370bc1 0x2f25bdcb7b02a1 0x209a0ccc0c10332) (w 0xcc427f4cfd8236 0x169c5a1815699ff 0x29e60968a789687 0x246a680c06b02ad)))) (q (q (q (w 0x12ac6644d038bce 0x19d437d851a9a0b 0xae2683c2bf0aa6 0x19e41634d098b36) (w 0x148c2dd42c78dfe 0x34362178c5a9a17 0x134a687c5971321 0x6fc6834d1187ee)) (q (w 0x6fe3e881c30382 0x246a0e0caa50a35 0x26642ef41c3859a 0xd4e1e883528fa3) (w 0x3362552c2cd0b6d 0x2a8a683c5b90b1e 0xd1422a4aa38866 0x345617189569a27))) (q (q (w 0x345e1ec825b0a99 0x175a58fc48d163d 0x1cf44b84d198966 0x4cc68dc6791176) (w 0x347e04b81649a3b 0x1a9a690c3ed09d5 0xef424c4d238b7e 0xf7c2be845a9a4b)) (q (w 0x25042214b5796ae 0x30c661889b49a4f 0x2a9a544c4af1511 0x29644594d29885e) (w 0xc8619084f094b3 0x339a278c42f18cd 0xf246554c678226 0x33761648cdc9957))))) (q (q (q (q (w 0x2a8a673c2cd1a0d 0x3c6004aa3802a 0x22be08988ae9803 0x3372380c52f0e01) (w 0x10cc5c64cdd8532 0xfa61fd83e8971b 0x341e1cf80351275 0x34ae3f980950eb9)) (q (w 0x34b63f980831055 0x267c6768af10881 0xe0c1ff83f900c6 0x2bc60df80f70702) (w 0x34be243848d0755 0x2c560df80e51629 0x176c5a7859318b1 0x46417d84b90bae))) (q (q (w 0x95c63f845498b3 0x24d45a785db0b26 0x34c625c811905f6 0x1be52e806f0ed9) (w 0x26d252ecd170351 0x13f2699c1fd0cf2 0x2ba469986f30ad6 0x34d627781fd041a)) (q (w 0xcf269bc1dd054d 0x2504154433d837e 0x175424282e30886 0x129c49a4d398ba6) (w 0xf442ed4d3b8b86 0x2a0460f8cd89a7b 0x44c2db858d0b1e 0x106c2754c1f859a)))) (q (q (q (w 0x31c663882a69a7f 0x22de0a888b71125 0xd526a0c2d9057d 0x14626a1c0370a0e) (w 0x351e2778d4586be 0x2d6a6a4c13302a5 0xb245f14b5b90e2 0x352e093845c97c7)) (q (w 0x13ea6a6c35f08bd 0x46c5d74d4f8a82 0x4e414a82c2975f 0x17c430e80f8852b) (w 0x43c5fd40f9837e 0x51407f81668c3b 0x354609f897097f7 0x3e2690cd2109cd))) (q (q (w 0x3e609981390282 0x15da6a9c4b30bb1 0x305a6aac25f04c6 0x9143804c178afa) (w 0x22ca122c5710aee 0x2eb418748e791ce 0x11c0a14bad851a 0x2e320a1c2c1057e)) (q (w 0x11a26abc1071022 0x11a202bc05700b6 0x178a6acc04f00a2 0x150c48c4a4d949a) (w 0x6fc27f84fd0786 0x338e1a38ce28787 0x11726adc5bf0bb9 0x30cc2ef4d5d825a)))))) (q (q (q (q (q (w 0x357e34c836a9867 0x358620c84130019 0x358e3eb854b0ba5 0x133a6b2c59708a9) (w 0x295a6b3c4d3077a 0x6fc04c4a57837e 0x1cce0df87328133 0x17c24d0c1bf1341)) (q (w 0x6fc00245f1837e 0x17d60df85f4800b 0x17fa4cfc1bf133d 0x6fc2fb45ff837e) (w 0x17f60df85fc8bef 0x198232fc1bf0cbd 0x6fc32d4661837e 0x17ee0df85fa8cb7))) (q (q (w 0x2462598c1bf1661 0x6fc1164919837e 0x2bfe0df8afe845b 0x3ea5a6c1bf1699) (w 0x6fc56b40fb837e 0x2f4e0df8bd295af 0x1cba608c1bf1821 0x6fc676472f837e)) (q (w 0x33b608286ac837f 0x20aa6b4c52310d9 0x11726b5c0fd0212 0x26144bc4d6d8242) (w 0x17f432482049adf 0x35ce32e86d29ae3 0x10c2ff4d759a4a 0x60c06f81ab035a)))) (q (q (q (w 0x10c0d6418381e2 0x38c0df81770356 0x18c436881831a4a 0x359c1f083ab0c36) (w 0x18dc29884cf09a6 0x10e34588f50d06 0x197a0bbc4770989 0x321c02141838bfa)) (q (w 0x17842e08d6f0622 0x25e2021c5e312ca 0x25c11241ad81de 0x24410d461b8a4e) (w 0x18de0fa821a8c63 0x101e42084070ebd 0x1cf2368c1bf0755 0x10e0218d2596ee))) (q (q (w 0x35be27785530381 0x1dc6bbc5f10c19 0x7842fe864280ef 0x35ee2028a4c9af3) (w 0x2efa6bec4050aed 0x4cc45b4d7f890e 0x3400986e69b03 0xeaa373c867002e)) (q (w 0x1241ef8d838bfe 0x132c0128337018e 0x110c220845b1126 0x1cec47786c711ea) (w 0x361621287350e6e 0x361e25d84a719dd 0x36261fc835b0701 0xad453e82990dc5))))) (q (q (q (q (w 0x34f61e78d3c9b17 0x363607780e70f1d 0x363e0a38d5902c9 0xa8c15280231af1) (w 0xd840df83209b23 0x4b445b4d9386be 0x314e1758c529b2b 0x115a6cbc32d1b05)) (q (w 0x11526ccc3470222 0x14f42ea4d9b8236 0x166c5404d9d8a6e 0x44c60682b7187a) (w 0x1aac347836a9b3f 0x2b062c78ac09b43 0x2212604cc090f71 0x32c0b64da39b3a))) (q (q (w 0x102c5e24da582d6 0x36a60fe8a029b4f 0x20f46d5c5210a19 0x14dc1068a53039a) (w 0x51c3404a538a76 0x297a340cda502d6 0x160c6a24dad8b3e 0x36c60fe82109b5f)) (q (w 0x31e26d9c359162d 0x36de3268db5914e 0x17fc6af4db9841a 0x221462e879a9abf) (w 0xb0c2c28c2c9b77 0x1434675850a9b7b 0x33ae29d8537046a 0x2e0a3c5c1210f15)))) (q (q (q (w 0x3341924dbf827e 0x4cc5c14dc1806a 0x118645d84609707 0x59408480fd0649) (w 0xb8c6d14dc38362 0x1c7433c89869b47 0x37162d389878e52 0x19e40998b051859)) (q (w 0x2c1638e88a30e52 0x335a6e3cd530f35 0x10bc61d4dc9885e 0xbac6dd4dcb8956) (w 0x36ee29b853d05c6 0x13f26e6c05906f1 0x1982123c2470496 0x1ee26e7c2e505d2))) (q (q (w 0x42c1814dd18256 0x36e26e9c2b50572 0xe826dcc1fd03aa 0x2cec15f4dd58126) (w 0xda42ff86989677 0x35dc03a4dd787c6 0xd9c0a08a6280eb 0xa1e10582869aef)) (q (w 0x376632885691a8d 0x12ac426842513b1 0x37762c782b49bb7 0xdda6efc05b06f1) (w 0x4cc5094de180b6 0x379602187b89bc7 0x379e29d85370a19 0x1bd64e286f5152d))))))))) (q (q (q (q (q (q (q (q (w 0x21e26f4cc7910f1 0xc4434188c5180a 0x37ae4428d9d05c6 0x1a1c4d48a531751) (w 0xada529c27d062a 0x36ec4048ded8226 0x1cf4346831105c6 0x154c2dc858f0bc6)) (q (w 0x1b1c6044def90f2 0x154c42685e30e6e 0x37bc494885b10f2 0x9f46dc88709813) (w 0xb343f88ceb1012 0x302643c8c09059e 0x1b642bd89631a89 0x154c20284d311ce))) (q (q (w 0x37be3e285e299d7 0x37c609988bb117a 0x1dec43c8df38aa6 0x24a442d4df59812) (w 0x379c5d44df79bea 0x1dec16582ab0fe2 0x216c217859d1812 0x16bc29d853d1bea)) (q (w 0x3792155cdeb1bee 0x219c15588091b76 0x294a155cdeb0bce 0x21e416587f103fa) (w 0x14ee6fb8c090ef6 0xb8c2ec84851605 0x2024077828d12f2 0x213429b853d0a76)))) (q (q (q (w 0x219c604877b0556 0x26d2155cdeb0bce 0x145c4cd453b83ea 0x37c445d8461117a) (w 0xaac44244618266 0x273c6ed88668557 0x1bdc37e88ef11ea 0x294e2a984851a8e)) (q (w 0x174c529891b10b5 0x21c443c85370a7a 0xaac293883d0a46 0x2c0e0778ad294a7) (w 0x3512529ca531109 0x2443ad49119222 0x13ec4f783809813 0x36ee2a98cbc93df))) (q (q (w 0x179c4338ddb880a 0x21e4293883d14a6 0x294e44282ab0fe2 0xb8c24288f7062d) (w 0x14dc29e8d9d0ba6 0x23de4428a5304fa 0x133c36c896315b1 0x17641718a949bcb)) (q (w 0x23dc2f58de5090a 0x294c13e85370a7a 0x148443888790992 0x73410948f78556) (w 0x379e13e8b829bcb 0x9f447b8b9d1079 0x150448c48f794a6 0x253c2f04b9d8a86))))) (q (q (q (q (w 0x1f1645e87c4929f 0x22124c9c9931165 0x23de47b886717d2 0x2214568868d135d) (w 0x36e456c88090dfe 0x9f415585ad10f2 0x36e647b887114a6 0x1cdc2c086f91a89)) (q (w 0xd7c2a988b31326 0x1a344d78d9c9327 0xd7c28f86ff110a 0x16b42cf885b03fa) (w 0x21e441e855311ee 0x9f41558db90a42 0x75415148f794a6 0x1a0c4538de894a7))) (q (q (w 0x368e13e8da3061e 0xa3425c81ad1099 0x8d4165880905fe 0x14dc2e9877b047a) (w 0x16c46ce82e30a7a 0x21e211ac2ab11ee 0xc5c341896315b2 0x23dc2d88d9d05c6)) (q (w 0x8d43f8827d0556 0x20f40388bbc847b 0x8f4438852110f2 0xaac11a87f104fa) (w 0x1541bb42358ef6 0x8d611a8884847b 0xb343f88da31011 0x23dc2d88235059e)))) (q (q (q (w 0xcc422242358556 0x16c609281508557 0x20f627f8bdd09f5 0x13fa438c293057d) (w 0x116a43cc1d70676 0x354a47bc3df182e 0x2b6629b853d05f6 0x20225eec41b09c9)) (q (w 0x2b7a3cdc79b15b2 0x9f42bc4ad98cc2 0x36761fe89189aa7 0x1e6a6d1c55b0cb5) (w 0x197a3cdc0ef01d2 0xbac6e34db984e6 0x1e6c6e881509b8f 0x22042d187290c5a))) (q (q (w 0x219c442877b046a 0x12ac40a85d88ef7 0x14dc29e877b109a 0x219c44282351102) (w 0x1e6e24684d48ef7 0x14dc29e85ed0ba9 0x1a3418882e30992 0x8d444085ab0e52)) (q (w 0x1dee3bd884d910a 0x4cc020803f1b79 0x8142fd86469b7b 0x37ae2a985e49ba3) (w 0x4fc60acb291829 0x8d444087b91beb 0xb2430e86808f73 0x1d6c3f881b70122)))))) (q (q (q (q (q (w 0x8d4440882504fa 0x1ca434683150ef6 0x22043dc885b0b4a 0xb8c6e34681846a) (w 0x216e016816c8f73 0x1dec0db88250eb5 0x5923adc2351102 0xc3c06c82811812)) (q (w 0x484346877b0ff2 0x169439486790582 0x1ee414682351102 0x1a0440485370a7a) (w 0x37a43f845378eb6 0x169439486790a6e 0x1a0440482351102 0x1cca11ac867110a))) (q (q (w 0x289229bc2a9039e 0x9ec38c453d822e 0x1cce2bd851a8d03 0x1daa1f0c3e11231) (w 0x35da3adc13f117a 0x2c7c48c477b8406 0x50c00286208f73 0x50e1988ace800b)) (q (w 0xc5211ac84d0469 0x3dc2fb46218502 0x19ec0e8865e8fe3 0x21360968b529013) (w 0x219e19b8b510881 0x197632e86d3092d 0x552369c84d0f69 0x84a02fc13100be)))) (q (q (q (w 0x12c107484d80d6 0x17642de85dc9103 0x22f61408578910b 0x28960ea82eb0551) (w 0x2d4617481d90551 0x178a604c0810d9d 0xd6c6c146918d22 0xb6c38a4d778666)) (q (w 0x7401182129b8f 0xf7c1f185708047 0x37a64c282a687bf 0x17841f185bf0755) (w 0x16fc38a4df78bc6 0xcc41968d771b26 0x178a6bbc0e3084a 0x73c0de4d938ab6))) (q (q (w 0x196a6fcc1d5051a 0x151a13bc27704e2 0x12cc3c64dfb878a 0xf0419e4dfd906a) (w 0x1e626ffc443088a 0x2202700c8650966 0xf410748818082 0x83e440845f008e)) (q (w 0xbe288802f04a9 0x9561b080630705 0x2bd22c8c5910a15 0x741c348818272) (w 0x380e2a581ee95eb 0x2ba11fc235047d 0x8d430040af846a 0x26de11a89b68c03))))) (q (q (q (q (w 0x268a17bc23505ed 0x8d417949a3846a 0x3611a800c85e7 0x5a009c2350025) (w 0x8d45b44017846a 0x258611a896096d3 0x2dfa678c23519e1 0x8d46b04b7f846a)) (q (w 0x35861498dc6846b 0x32e26e3c00d0e09 0x5c3674e058aa6 0x5c00986d69c0f) (w 0x23bc4ec4e09801a 0x5c0098dc69c17 0x7240e282b89b8f 0x383e38685729c1b))) (q (q (w 0x384600680170d59 0x303a709c09d0071 0x1d32607c1e90a4a 0x4c7034e158122) (w 0x9041874e07801a 0x197a70bc2a31b22 0x28e270cc2e505d2 0x3bc4004a398366)) (q (w 0xd8422f4e1b8ee6 0x387627784fe88bf 0x1e1c3b080f50ed1 0x27c050854c8f0f) (w 0x1ca04fc1a90bb2 0x50422f4e1f8502 0x254e4a9878088bf 0x38863c081b10e85)))) (q (q (q (w 0x2440b64e238816 0x14fc5f787249c4b 0x17641ec80a497df 0xaf42ca81e3013e) (w 0x22445f18c4b0352 0x27e16482fb0216 0x1d8408181150dc5 0x389e0138dfe814b)) (q (w 0x38a617481d90545 0x38ae0d981b70e81 0x35e2708c0131c21 0x15da6bcc02705d2) (w 0x14fc2804e2d8aae 0x81c03f821a9c5f 0x38ce13182049c63 0x2bd26cbc3331b2d))) (q (q (w 0xce41b584450802 0x192432c85f50d2a 0x145c13182050c8e 0x178c4c385bf07c6) (w 0x23bc56e85e10272 0x1c9c35188c50e3e 0x228c212845b0092 0x98e53d85a30e3a)) (q (w 0xce606e80ed0bfd 0x219a1b5c3211a45 0xf8e44b88ef09de 0x60a324c55b0ae5) (w 0x178a4c3c0e301ee 0xdaa53dc9b51c66 0xccc1988d970bfe 0x98e643826286d7))))))) (q (q (q (q (q (q (w 0xf0401384f70679 0x177a19ec445054e 0x14d42d1871d118a 0x98e13184f78a62) (w 0x1df251cc10b1471 0x15da57ac79d01d2 0x3a43b949e793ce 0xf0432e4e338f26)) (q (w 0x283424788f08783 0x365c22248f1884a 0x34662f38d189c6b 0x1d2a250c4a10e95) (w 0x30b271bc4130832 0xcdc32e48eb91d6 0x1adc45188929c73 0x276271dc42513b2))) (q (q (w 0xf8c6fb4e3d98e6 0x2bcc6c2860b0db6 0x38fe2478425141a 0x23bc44b88671bed) (w 0x3cc36d857b0bfe 0x2bcc6c2860b0bc2 0x123c21288f1141a 0x9e41f38a5690cf)) (q (w 0xc4c0d781ab0bc6 0x1b2c346863d0e76 0x1b121f3c8930d9a 0x224c19b85410dd6) (w 0x4fc3dd43e787ce 0xfa41ad83848dd7 0x390667a82c0870b 0x21ec5f8cbf11125)))) (q (q (q (w 0xbec5184e4384c6 0x39162a5823e9463 0x390a500ca01047d 0x390e13186eb8dd6) (w 0xbcc6748a831401 0x2806110822504ca 0x33a60f480970a4a 0x219a723c35f1909)) (q (w 0x1dec2ff48678282 0x1b3a3bdc88b0756 0x21f2724c08b00fe 0x392e42084251826) (w 0xbdc11f829717c5 0x38f62478e3c9c9b 0xe8a727c3d10a9d 0x28e42f54e5186ae))) (q (q (w 0x341c02d82089473 0x186c11082b904ca 0x31842c780970a4e 0xeb41f58e508c37) (w 0xcac1d14e519276 0x13bc435894b09c2 0x1e7c43a887d11e2 0x1643a2816b01b2)) (q (w 0x79c49d8e5106f2 0x180451c861b039a 0x25c2c5858f0b76 0x10ec725852718c2) (w 0x1386721842508b2 0x180641a8e4710c5 0x222251cce3d0f2d 0x109451c835f1906))))) (q (q (q (q (w 0x2bcc6c28c049473 0x28e43c68839091e 0x13ea300cc870c02 0x15a66a383810ad2) (w 0x2fa451cca310c01 0x138a641c2b90b1e 0xeb41d883cb098e 0x2c5a723c7d70ba6)) (q (w 0x1ed43d58e4b86be 0x228c4b188c51aa2 0x391c24284430d6e 0x11642f38be90b12) (w 0x36451c8d51884a 0x10944444a399906 0x1b64451886d1907 0x2184247840509aa))) (q (q (w 0x20dc15c858f17d2 0x1c4a729ca310f2a 0x32c41898e558d1a 0x38c413682830eaa) (w 0xb8c1798d690aa6 0x179c5f48ad10b76 0x228c64143138f9e 0x123c20284d50db2)) (q (w 0x28c43ca831310c2 0x3fc08786af10da 0xc4e51c88371ca6 0x29da51ccab11379) (w 0x28e24a4ca751292 0x273251cc863080a 0xd7c27f86e91146 0x28e453ac33109de)))) (q (q (q (w 0x222c1e14a39839a 0x225c36385c10b7e 0xa2c39a87370d4e 0x39345f185e304ba) (w 0x1094300855305f6 0x78c0e681c5190e 0x20e45f4831309de 0x13841898be91472)) (q (w 0x38443346019c86 0x48471d486797ea 0x391c10b848502d2 0x28e622c85e70b76) (w 0x1e5c51c8e3d10c5 0x16240e6842514ea 0x138448482fb1c86 0x4841f387aa9473))) (q (q (w 0x391c10b848502d2 0x116441a85e70b76 0x3841b385fe87cf 0x23c471f860b01e6) (w 0x20e43c683e7091e 0xbec179825d1472 0x18042c4890905c6 0xc4c0e28c87084a)) (q (w 0x273a070ce4309c2 0x1b6c3cb8863091e 0xcc4610844511de 0x23c441a40f3884a) (w 0x3ce6a880f30f1a 0xf9e3cb88f110c5 0x38406c810b01e5 0x390c2708313039a)))))) (q (q (q (q (q (w 0x3ce609886c81c3 0x238c22d4313906e 0x10941894601939e 0x173428640e181c2) (w 0x7a44aa8a008627 0x1fc19489b291c7 0x7a466e88e30116 0x390c21d80e10a46)) (q (w 0x30941d140e189c2 0x252c4b1832b0e0e 0x218c2778b170aa6 0x1bec58b879692ab) (w 0x116c30586c9091e 0x179c2128955084a 0x2184516879492ab 0x9b406c810b12aa))) (q (q (w 0x16c02c82230e8a 0x24ec728835906f2 0x186c2f381cd03ce 0x25c2c788e30b76) (w 0x1384070852718c2 0x390c21284590876 0x1b2c616877e81c3 0x2102270cb170dfa)) (q (w 0x109443e84e106be 0x15a2270c87501c2 0x1b2444b86a10df6 0x156c6b845698d8a) (w 0x117c2ef806712ab 0x18b445188c502a6 0x26ce09986c10d6e 0x1af44b186a11bb1)))) (q (q (q (w 0x280653984450d6e 0x3a44a482fb0f2d 0x15fc4d9494981b2 0x4cc57b82c1058a) (w 0x111410586c10cf2 0xcc421287771292 0x163c5f449498bce 0x73450080d90572)) (q (w 0x13bc198842514ea 0x390c070894906be 0xd845a64949990e 0xe046c4848d01da) (w 0x1a844ec8af9088a 0x224c36286c911de 0x218c3bb8133080a 0x1dca4d9c331084a))) (q (q (w 0x15a46164a0199d6 0x26cc277835f1402 0x321c21283311292 0x15ca270c4e101c2) (w 0x2fc441c42418482 0x13842b4c76d0266 0x15ec47e44e181c2 0x21b42a9835f1326)) (q (w 0x138441b87750266 0x96472744e181c2 0x2a1415e850f0a1a 0xd4a12cc1e90a46) (w 0xd6287850d006a 0xd4e2c5858f0572 0x148c4a4c1e90b72 0x1386721843b09c2))))) (q (q (q (q (w 0xa4c4d9cbe716c9 0x15fc2ef4a2d8b82 0x19e44628a398582 0x2be646387bc94eb) (w 0x2be25f1cb21152d 0x390c27088d90bce 0x3086070877e97eb 0x219e212848f10cd)) (q (w 0x13fc2df843f1b09 0x301439a88970d4e 0xaf415b81cd0516 0x364433876105f6) (w 0x1dea433c4ef084a 0x224c243833b0272 0x1b1c37c8443088a 0x1cd439b88ef07c6))) (q (q (w 0x1dd42128867180a 0x321c3b98c210eee 0x8fa433cbf501c2 0xadc15e829703c6) (w 0x1ec217bc2f717eb 0x4cc4ad4c21918e 0x552433c867184b 0xd945114c2d9b7a)) (q (w 0xd046594a2387fa 0x37742878c838a1a 0x7a429389230b16 0x155c100851a99bb) (w 0x390c66e84e09aa3 0x179c46c4cdd90ce 0x1dcc24789ca9b7b 0x362c40882e3014a)))) (q (q (q (w 0x3094052c1e90dc6 0x238c041808f1b7a 0x1384293886719ba 0x1102070c0e11c86) (w 0x277458b84850d72 0x16242918e471006 0x109422c8be90b76 0x36f42f3881f100a)) (q (w 0x1ae646387a489c3 0x362240fc57b0785 0x1ae24e5c3e90d36 0xb2c37540e181c2) (w 0x552070c26301c2 0x9cc18a49b19362 0x38607086b893bb 0x1b2c37d873b0bc9))) (q (q (w 0xd942ae845b0d92 0x362e09687ba99bb 0x148c0f4835312a1 0x128625884a092a3) (w 0xb024a8c2cb12a1 0x1b2433c86fb1b5e 0x371a6d7cd4d0d9a 0x251a6dec49f095e)) (q (w 0x362c3be4dd983ba 0x192613986489c77 0xde271fc06102a5 0x39361cf83a307d6) (w 0x1d2a47ec36511f9 0x19b470b4e4f882a 0x162c2874e538d1a 0x23c607a88f09caf)))))))) (q (q (q (q (q (q (q (w 0xa344e4894118a5 0x82613282089283 0x15da132c2250442 0x24624e4c3f704da) (w 0x148c2dc4e598ab2 0x58c51d8e149cb7 0x39762ac8d5e9c2b 0x17ca72fc40b09a9)) (q (w 0x71c10e4e61890a 0x236c41b4e63838a 0x360a685cd0b0eea 0x35c2732c36706ca) (w 0x26d4440845f13ba 0x1adc34686791146 0x251c22281dd0d82 0x2b1222fc331084a))) (q (q (w 0x7c1c149ab9356 0xb9433c86a1037a 0x311436086bd05d2 0x399e1468947088a) (w 0x399c6cb85bf1325 0x33746d781410272 0x36be212835f0aa6 0x229c462864714f5)) (q (w 0xa9c19986630bea 0xf0a733c28d128e 0x17046a8865f03b2 0x225c35386fb0cf6) (w 0x1b14364848d090e 0x109444988df11fa 0x237e2a984ef051a 0x1be469b85bf0ef5)))) (q (q (q (w 0x19b41f186a70d8e 0x301439e87350e6e 0x4e4277828d084a 0x102c2bb46a791be) (w 0x37fc01384448ef7 0x237e49e88ef054e 0xb0267accf50ed5 0x4fc67a4915922a)) (q (w 0x5d4317863e99eb 0xba417281e1090e 0x110c00181390192 0x23bc46f82a5054e) (w 0x10944a0828d127a 0x326304830e8007 0x1cf46b8868d13b9 0x29ea0bac5e11336))) (q (q (w 0x3552304c6710e6a 0x29ec6b887390e1a 0x18be2fa8647136a 0x1c341c38e1f0af1) (w 0xef431786750d42 0xdac1d58441078a 0x18340df88ef051a 0x18ba4a0c0f70be2)) (q (w 0x25041fd835b1382 0x4e40a0820b084a 0x182407080f712b6 0x17d40ba86470b7e) (w 0x384146820b01ee 0x304c4ad81390282 0x38e42214175884a 0x24f44778c53088a))))) (q (q (q (q (w 0xeac691873486b7 0x18262778cdd180a 0x8fa4a0c33b1bb1 0x37da4cdc2850506) (w 0x1cf422089cd091a 0x19dc33c88ef0d96 0x29ea4e0c4250ce2 0x23144e685e30a2e)) (q (w 0x17d44da86471146 0x1b0435b81dd0cf2 0x5042128445128e 0x110a28bc95b0272) (w 0x27da1e0c4450782 0x191e07782a51af2 0xcc4221833d0b0d 0x156c549433d888a))) (q (q (w 0x251e1758c748b0f 0x27761018367141d 0x1cd253dc28d1c81 0x1094602860907c6) (w 0x178c4cc862e87c7 0x121c6978adf0ab2 0x18262ff80e10416 0xaa2691c2811529)) (q (w 0x24f44778ad31c4e 0x174a6aac3170d0a 0x16462a483410b22 0x30826bcc0ef1b01) (w 0x308657c8e430bce 0x197c2ad82731525 0x4f417482e50bfa 0x304c3bb4dd98086)))) (q (q (q (w 0x275a713c76d1c3f 0x279e205828113ce 0x270253dca7b01c1 0xe14317867106d6) (w 0xa3421284051826 0x17c43068073037e 0x29ec0a08c870272 0x3dc1058c2118c6)) (q (w 0x48406c8e1501c2 0x318c7108e43059e 0x4fc0708c2111e2 0x19e40de438594f6) (w 0x1b0417482e5003e 0x111428b8c451356 0x30846098e67051a 0x29ec0a083850272))) (q (q (w 0x109410580e1190e 0x18242f98670837b 0x304c0de83330c5e 0x30841058425080a) (w 0x29ec09c8141190e 0x1cd20dec38501c2 0x109460286a711be 0x6f43d54385851a)) (q (w 0xb3c6318e2119be 0x29ec09f81211c86 0x6f60708c2111e2 0x6f60de899d14f5) (w 0x23bc1f48c871c69 0x101426986db0db2 0x6f228bc4251afe 0x19720dec0e11af2)))))) (q (q (q (q (q (w 0x321c0ba45f38802 0x391a0bac0e101de 0x20d46fe84f50b12 0xb3c46d8d0b0b6e) (w 0x394c0df83e28c13 0x301417181410e7a 0xa3468c87771c82 0x1db429385b30b12)) (q (w 0x5d43048e1b0ec2 0x390c14e820b08b2 0x3d407181bd15f2 0x5d607080ef190e) (w 0x10946098ab112b5 0x38540908bf087c7 0x154c4f3874d0362 0x236c1f1878d1072))) (q (q (w 0x3640de8e43059e 0x5d60ba80e101ea 0x5d41468cf50ec5 0xc820bac0e101de) (w 0x236c41c43e38bfe 0x32fc72b46098eee 0x35a451b87628c1b 0x82c2128c1308be)) (q (w 0x321c0ba81bd1c86 0x3846bc80e1118e 0xcf42df835a88bf 0x1cd433688ef11be) (w 0x18246028cdd0e7a 0x35e472081410272 0x5d40de8e43084a 0x117c64380e1051a)))) (q (q (q (w 0xd6e6c28df6867b 0x50409c83850c11 0x117c19e895b1af2 0x390c0708175190e) (w 0xb3c3b14175837a 0xcf65878570837b 0xe1609f89310bc5 0x198c22fc9631a69)) (q (w 0xa340ea8db7054e 0x18be0e98df88c13 0x2772353c9bf08b9 0xcc44a249318282) (w 0x3584317494583aa 0x18be36086b70cf2 0x18ba4a1c9430885 0xa9415381d307c6))) (q (q (w 0xf8e14686c10cda 0x10fc2ed853f0e35 0x19c463c462f890a 0x18241468c8711be) (w 0x26ae0248e5c8e37 0x26fe2128c730885 0x1bcc374865708bd 0x117e27781d509fa)) (q (w 0x35f2438c8a710e1 0x160c4a549c18e1a 0x754198894513bb 0x29ee18d8d96928b) (w 0x1af433686ef0e2d 0x345438b4b0f8d82 0x14842d94bf18552 0x21bc1988a729843))))) (q (q (q (q (w 0x94e12981ee94e7 0x31ce07b8d271a6d 0x7ee0a081fb0d4d 0x24621efc3df1b41) (w 0x31ca353c3fd0ab6 0x277607b833b13ba 0x17842ad8559103d 0xd6a40fcabb0bc6)) (q (w 0x6fc6af83a50752 0x380c287435b81ee 0x7b428743a58a16 0xd6449d43a98692) (w 0x180c37d8d34997f 0xa5266ec1d50cea 0xa9438d8663114e 0x10940fe828d1262))) (q (q (w 0x64404d80988e37 0x110c57e87168133 0x26e49e88ef112e 0x5c00680130d61) (w 0x1c5e1a089ac8323 0x197a498cdf708b5 0x26d471481f71576 0x1b2c33c866d0e76)) (q (w 0x250c1ad845b0d9a 0x7ec0ea8c730bfa 0x256c09c8425051a 0x26b602187ba86b7) (w 0x198c45188c51261 0x10944a082a70bfe 0x24c64ad8139051a 0x31e257ec0ef177d)))) (q (q (q (w 0x2c3c2214c7399ba 0x321c43b835a99bb 0x218c68c879686b7 0x14fc3778c2a9a17) (w 0x7541548d390cd2 0x349e4a689849a2b 0x10942218d330d81 0xa3467a87a29a73)) (q (w 0x35a667b87b29ac3 0x1ec2303c35f0c0d 0x2bc45694d7f99ee 0x1b2435086c511de) (w 0x2bc62128cdc8d43 0x117266ec425177d 0x12c02489c50d86 0x321c13e860b1abe))) (q (q (w 0xd6e639835a8c17 0xd6c361cc7310c5 0x271639e8c0486b7 0xd6c6b44d859a66) (w 0xb8c4ba4d97890a 0x23bc59f8dfe9b43 0x36de39e87350c5a 0x116c57688b307bd)) (q (w 0x1c2439a8c87041e 0x9f404d864f0d8a 0x754212848d090e 0x37de384857287bf) (w 0x218c13e85530136 0x14fc2de8af107be 0x368421285db0bae 0x14fc2de8a4287bf))))))) (q (q (q (q (q (q (w 0x21b2521c5db0bae 0x365c1ef8af199aa 0x195c451820e87bf 0x1bcc3748da1837e) (w 0x1564305862f1a5e 0x3dc2128a430a62 0x9f40ea8c8701c6 0x182c2a98a428c17)) (q (w 0x275c03a460b84fa 0x1b1436d820f0426 0x182c17187230c9e 0x321c07180f7084a) (w 0x1b0c13e81d501de 0xf7c578835b087e 0xbac4ba435b9b2e 0x1e54639879687bf))) (q (q (w 0x26c29f8df68c17 0x2ce4732409b8bb6 0x1bbc1488b171ab6 0x19a46358963118a) (w 0x345415485bd0cc6 0xcec19b809b05c6 0x13bc2a9894b0636 0x26e13e81d5084a)) (q (w 0x29c469085c31c11 0x18be3bb81b31c8e 0x116404d88391af2 0x1b0e1ad8d690966) (w 0x26e417589a10f2d 0x14bc2a189f10552 0xa3c32b866d0dde 0x1b0435e8b0f0522)))) (q (q (q (w 0x754221894313ba 0x26c1ef87968d8b 0x26e21286c5090a 0x21b43ca82eb0e35) (w 0x20e204dc6c30136 0x30aa1efc4b30c5e 0xa3c4d9462f94de 0x150c2e989a10b7a)) (q (w 0x1bd4317852f0a7e 0x75413e84ef0aa6 0x12cc1ef8d69190e 0x38c07b842508b2) (w 0x182c1ad809b01de 0x26e6b0809b01ea 0xd6e59a87311671 0x109414681fb1261))) (q (q (w 0xf7e0ea8cdd091a 0xc541748c110d05 0xd6c1ef460b8086 0xf7e6b48c8703aa) (w 0x3862361c65713e1 0xc3c0fb86c58bfa 0x1a144da8881041e 0x24f445388a30c06)) (q (w 0x250415386630cd2 0x9f40ea8425051a 0xf7c430881b10ca 0x28ba04dc09b0bce) (w 0x386455b420f83ee 0x9f421281fb0bfa 0x83e107828d03aa 0x83a1efc55b1cb1))))) (q (q (q (q (w 0x38c64381d506b6 0x26c6b4820f81ee 0x97448c409b9ac2 0x1a121adc23f07ba) (w 0x355418b831b15a6 0x1cc62e28e448e47 0x284c09881270e45 0x12ec2e94931884a)) (q (w 0x36dc2f049418a92 0x24c417185d70b7a 0x1214098812704fa 0x321c2128afd116e) (w 0x152c1ad8cee916f 0x175c2ed85c30b8a 0x121424684870b22 0xb945df87650ef2))) (q (q (w 0x321c21282e305d2 0x24c62a9877686b7 0x109439180491209 0xd6c38d87768093) (w 0x175c2428cdc86b7 0x154c707471b85c6 0x1c6c024895a920b 0x38840b2404984fa)) (q (w 0x275c04680330242 0x23d472b83a51126 0x198c335832b1146 0x1c6c02182a5188a) (w 0x16242c580490522 0x109445b835b0b66 0x12629088f109ea 0x50460280030e69)))) (q (q (q (w 0x1fb41468cf512b6 0xe64384f50092 0xc3c2f085bd0e35 0x4e446f86850e6a) (w 0x1094146895b0282 0xc3f1827d190e 0x121469c400389ea 0xb8c17585d71a16)) (q (w 0xa340fd40498b12 0x4e413e87228523 0x12413e8bad0282 0x13d421285210b66) (w 0x33dc3d540038006 0xe6b0809b0006 0x1262f18d330e79 0x1d0a1adc9310eee))) (q (q (w 0xd6c71081650126 0x33d44ad8c630242 0x3bc07a80d9053e 0x31e4348845a86b7) (w 0x1a6445388a3118a 0x7ec18781bf0d06 0x109413e835b051a 0x26644da435b990e)) (q (w 0x38642ad81f70bc6 0xa7c0fd86918bfa 0x321c07180f7084a 0x10c3d546999076) (w 0x35841ad86990e37 0x1a664cc8c0486b7 0x3614431896b0f2d 0x59404683a50726)))))) (q (q (q (q (q (w 0x33dc4ad89530242 0x16cc2dd82d10b16 0xd6c07a80d90a42 0xfdc52643939ac2) (w 0x9f40d984eb0aa6 0x1db43c68dfd1072 0xd6c1c987e3106a 0x26c00180ef01ea)) (q (w 0x198469784428007 0xb940fb83e30ab2 0x26d459a85e305d2 0x1a143388735061e) (w 0x7ec6c2813911be 0x109413e828d12b6 0x7de6b08c8709ea 0x1fa41adcd8510c5))) (q (q (w 0x1c8e1df87008727 0x7de2f381f70725 0x321c07180f70d21 0x14cc5f38b348727) (w 0x7ec1c988b78a6a 0x26aa0fdc425053e 0x116c44985e3180a 0xc3c34188a3118a)) (q (w 0x38c07b842503f6 0x7dc6b0827d190e 0x323a001c09b0006 0x26e0e0873d0b06) (w 0xc35c41c18bc6 0x7de1e587d68007 0x176a0fdc1b309d5 0xa7e4db85d70e62)))) (q (q (q (w 0x249a0fbc1f70ba5 0x182c3da43938b7a 0x304c246848710ee 0x109464389bf04fa) (w 0x1cc660988628c17 0x3ca305c60b1afd 0x1112079c425128a 0x1afc22d8d5306fa)) (q (w 0x19a433588a30e1a 0xb8c29f85370cc6 0x20842128d0b0ba6 0x304c3da453790ee) (w 0x21da449cd95084a 0x14c42998aed1222 0x10944498e1e91bf 0x17841b587349127))) (q (q (w 0x15641f185bd088a 0x97452681390a6e 0x1f4c14f828d12b6 0x9f414888df1826) (w 0x224c0fd8c8707ee 0x25140c084b301e6 0x314a079c4c9084a 0xf8e3cb836b851a)) (q (w 0x1e5c1f182eb11c1 0x9f446f8daf07c7 0x251430580f3190e 0xa346bb40f3884a) (w 0x1b641b088ef0882 0x10944e786010db6 0x229422d4537990e 0xeac0df836104aa))))) (q (q (q (q (w 0x10fc24684871396 0x1094107886f0a6e 0x1a8422d4601990e 0x9740df8e1906c2) (w 0xa7c4e583ab0cf6 0x121421f848d090e 0x304c29b87d30f2e 0x321c07a84250c02)) (q (w 0x1094398827d11be 0x109470f436181e6 0x16f42e9445b81de 0x324341853f0e2a) (w 0xc8412e8e19061e 0x6fc2fe829f051a 0xa4410787d310da 0x12cc0fd83f71826))) (q (q (w 0x321c07180f7084a 0x1e5a148c27d11be 0xd8422d82911826 0x358421280f301ea) (w 0x9546c486d081e7 0x95621f848d090e 0x1c444ca88f50996 0x182a148c4050e16)) (q (w 0x73c6d043218bce 0x1c041d586a50d36 0x123424382550ab2 0xa4429b8cb90af2) (w 0x1014643827d084a 0x243c576420f841e 0x83e13e820f166a 0xc8410784250e61)))) (q (q (q (w 0x3862107c0f30bce 0x4f428b425584e6 0x1fbc3d189bd026e 0x3cc2f387e9080a) (w 0x37644de4137841e 0x4dc07b80e30f46 0x1fbc3ef87e9080a 0x3ce07985e7041e)) (q (w 0x7401189d51589 0x4f6259829e826f 0xe00180f30d71 0x12ec20b80a107b5) (w 0x27ea079c5490682 0x349c4bc420f8212 0x1c346a94291861e 0xd860db8bdc8643))) (q (q (w 0x267a22dc2cf19bd 0x10ac6ae431f863e 0x1d664380748a2f 0x27a29bc31d1abd) (w 0xb24674409f8366 0xbde70682f68c03 0x2fd212cc2cb04b1 0x1494306460b9746)) (q (w 0x1a6e2978b9c8c1b 0x34d218ec31d1cc9 0x2ce41e146a183aa 0x1ae617d891e8787) (w 0x1154284825718fd 0xadc2ca85d90b36 0xbec08c82bd0972 0xf445f685ba88ab)))))))))) (q (q (q (q (q (q (w 0x12ac2e9858d089e 0x1b462f385b70b12 0x27a388cc591a61 0xb8c6f1409f8966) (w 0xbec08589088e63 0x22962f387b09127 0x16ea46fc99d12b5 0x7f46b748e1859a)) (q (w 0x247e2a981c09223 0x231c493ccd50f69 0x250e46387aa9263 0x24c44a2c8c70f45) (w 0x1c8e39185769263 0x5d24a5cb910d09 0x27e43d849539076 0x25d640380e092d7))) (q (q (w 0x5d24a9c52712a5 0x1b1c4e6499d8ef2 0x1e924cfc3590e6e 0x38824d0cd951af2) (w 0x26743d5845b18c6 0x33d44ad88f10242 0x33d40de48f1851a 0x22942dd41bd851a)) (q (w 0xa3467a88f1037a 0x6f649889a112a6 0x275c0908e2108b5 0x1b1c47a845d141a) (w 0x178c1c287370e76 0x1da43fd88dd1046 0x82c21289a1037a 0x219407041bd9262)))) (q (q (q (w 0xa743bc80e0870b 0x20c04780a488b7 0x24ec4cf8c04814b 0x186c44981e707ce) (w 0x10ec22d8c61012e 0x2921f3c4c90596 0x254c1f388e3012e 0x382052c4c90596)) (q (w 0x29414e83e79076 0x16ec2f38384814b 0xa741658d81014a 0x2964988953037a) (w 0x5d4297853314e5 0x1bbc5b18174837b 0x109419882ab0d7a 0x116e4378174870b))) (q (q (w 0x6f2449c06d02ad 0x2cd20dec4250a46 0x14cc4038ca10e6a 0x24c421281750a6a) (w 0x23761658948914b 0xdec46e838508b5 0x29445281bd0876 0x127c72340a59262)) (q (w 0x1a6446141bd8b86 0x116e1758290870b 0x1a864b186030d41 0x390a29dc53b0445) (w 0x2041d040a5814a 0x15642a98536914b 0x230e590851c8a6f 0x37a2478c66f0c45))))) (q (q (q (q (w 0x63a498c8c5127a 0x24c4326418f8c66 0x9b431b46338c9e 0x19362df89188c6f) (w 0x3b464380f912b5 0x4cc4d840f981d2 0x23ac2c18a0e9263 0x309446f48eb8266)) (q (w 0x252613e8bbc91bf 0x4843da816900ba 0x2514166895b118e 0x237c052800301b2) (w 0x3a43c140038dd6 0x383c34448c78eca 0x289c31048df862a 0x2140b249458816))) (q (q (w 0x26864f9876c933f 0x26ae3b380e90f09 0x2cea4d9c0f50f2d 0x1b3436486790df6) (w 0x1b3639988b28d93 0x229c45186271859 0x2f3a399c6830d0e 0xa2afc55f172a)) (q (w 0x3bc4ba499d933a 0x267600180a5133a 0x38840b180910e85 0xb3c4ad8c630242) (w 0xc67b80f50f62 0x25d44ce80a501b2 0x380472341638006 0x148c2c480f502ea)))) (q (q (q (w 0x179c51b8be909c2 0x29422c81630992 0x58e001899d059e 0xc8a270cc250eed) (w 0x204447183490106 0x11843bc4811981e 0x138440888670a6a 0x29406c82cb1c1a)) (q (w 0x15a4001816312a6 0x109407c8e2688c3 0x11841bd829d014a 0x373449d40f982c6) (w 0x5a430d81e71ca2 0xb2c70680970c02 0x10ec22c895307ce 0x29406c8003053a))) (q (q (w 0x219a052c0f902c6 0x10ec1bd88dd10ee 0xc0b180a50596 0x3e605284251826) (w 0x10141af833113dd 0x14cc432887710de 0x3e429181750a5e 0x1bda07cc003014a)) (q (w 0x21bc6a38331172e 0x2940ba853110ee 0x3e42f388d912a2 0xc0b182cb0876) (w 0x2962a68b7e8007 0x3e613c82730cc1 0x390a0b1c2f30c15 0x3642001c2630006)))))) (q (q (q (q (w 0x26b2114c22905ca 0x225c5f843e785d6 0x197a212c1d5127a 0x118617282e90b0e) (w 0x1cba270c89d02a1 0x14ce5a882a903ba 0x16ca230c25508c1 0x12d470845698bce)) (q (w 0x10cc49b45878946 0x223c0a8460b820a 0x115a30dc12d09a6 0xc3d648118066) (w 0xc4412a831490cf 0x15241a5851084ab 0x128c25a874a913b 0x24ee200857091bb))) (q (q (w 0xc5c0ab826d1799 0x12ac259878e92a7 0x14ce70c853292b7 0xb9c1768db90629) (w 0xb9c176865e92eb 0xeac2a0893a933b 0xf1c1aa493b9ab6 0x13fe01084fe935b)) (q (w 0xa424dcc67916f1 0xc8a4dfc2e904f2 0xd2c1dc8013002e 0x29e43d649cb869e) (w 0x2d430c86e4939b 0x275668d88c08c33 0x4cc4b849d78266 0x10e621c801693bb)))) (q (q (w 0x19e41468b250f61 0x10ae215845c93df 0x15e42bb85451b45 0x9de35582770802) (w 0x359c26984891691 0x9601281368a8b 0x504063869111f1 0x321c13e89d5004a)) (w 0xa043a34025880a 0x13784fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,6287759922767895750000867054501892),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1333091880732368901),(18,32040113279991276095479829),(23,71335072983970160288530573),(26,70126147164364328548991125),(33,53330340913183),(36,60480052174889),(43,122060220457095),(47,1261055727171215367),(55,900803498021822473),(58,21761550277852453192908804),(59,178283314408939000453610389508),(76,386578382959305066761281567924922548912145),(77,210563859537958),(79,9335065910730336477337),(81,544759511306622050728527675525),(82,626466576767606675387157069981),(87,4422080338314117699579800034803847),(100,59378997100592),(107,7748447747163028619411),(112,761166616981053492),(121,9335083938325132976273),(124,224857241894961),(125,207993875794555023565875363844),(155,11275468849),(158,77380587539285585618550941),(161,1032498819066746063026261762121),(177,76471347307691621823561876),(186,92915846799445),(187,123160269398222),(193,262463237744553761983627837444),(194,10551956478464394240022),(199,11843224059474545426452),(200,981897982156275784),(201,102265387180181),(204,62870636581021727692275848),(214,382838957232504857),(222,9445872501804442018006),(223,15089819494550180372486),(224,7382818854),(225,1153058408234393753),(239,10773132750418941878276),(240,10773348923201055662084),(247,810742502202318980),(248,68915560935102388437680260),(249,1026919682362613892),(251,9445872513899271258321),(253,9445746396615687774361),(258,10847144907794660253702),(260,11879637126),(263,66497856775238581711151237),(276,6247229765882024544791083056513030),(278,32038784983802034472189980),(282,1013429776952729733),(286,113263121064079),(287,102266259734690),(288,1657385143259996197),(290,911157118063833467322133741634),(291,1603336999258267693),(297,851279296895164548),(298,222122824515637),(300,9298280535363058737300),(304,1612464595372122159),(305,8120885333),(306,8560118005452407636102),(315,8032745358954830512807285652668457),(323,97318457409577),(328,32988905996308),(330,170430141087763),(333,102266662445202),(335,77380587539282836839481501),(341,12544240880419607224340),(345,626468994951359375908892221589),(355,197365692940310),(366,15385134029617613914138),(377,1139514621721690274),(379,6789217066326523355284),(380,9445872477612233072813),(384,138551150149788),(386,210563859578928),(388,191),(389,7416419879479216906373),(393,77682819007702244307476644),(396,80273342496835),(398,262474421489161483201370275844),(399,32039670540121858879045636),(400,233653469315113),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(412,15089819494548301324294),(414,60480388079696),(417,1044947826981871749),(424,1026937276964864197),(425,611612505554079163135789801636),(426,1026932878649892996),(427,1026937276964839556),(429,123151745196073),(432,8302034753246343667857),(436,12027664488512367419398),(437,169330495365149),(438,12027736550504854511622),(442,999917328669024391),(443,113263121064070),(444,117661570228358),(447,13577299074346180280329),(450,56630687735839),(457,1153060607592718397),(466,626467786025566774630070681732),(468,8560320698774204096645),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,986377388634980484),(476,119860593524899),(480,56494339993988603185526910993064755220),(481,7220787912409933663549492291813412),(495,33551602609415338357899308),(496,2251609936497483573855380341899308),(497,702617622667501616),(499,1116958684795543581),(500,227054990254153),(504,1108003719927685270),(515,1135017066924613713),(526,1008921229187940551),(530,1032519373351505834276999733268),(533,188022595969046),(540,75566055071188231870718099),(554,1139527816062607517),(557,29140279599124),(559,486445391383273513),(560,222108462850101),(564,122060220711062),(567,1013428127551529110),(570,15385134047211947704346),(576,122608030015634),(580,193520556793885),(592,9150598491985956544632),(614,3579082728199984545812),(624,391851652166107156),(632,1121518367436087446),(633,1868003),(635,991339),(639,13134536697922050924549),(651,1540281106178498585),(665,8194856082979735404881305390972934),(667,4095501482570561929220),(668,1958062),(669,93700311138143062073606197),(670,1031445275242373253),(674,119696643127111071534956573),(675,1639370194458083372),(678,130307430383788),(679,138554371571884),(687,6912622639),(689,1958094),(690,140754200363223),(691,16040706222),(692,1139547611433074913),(707,9335047913926496157736),(712,77380587552798586611278025),(728,153933305774099),(754,1720571877619720262),(760,1751936540138848260),(761,2150173130585465942759040969359388),(762,1769950938648330244),(763,1787965337157812228),(764,187468410421256),(765,1769972931565568044),(766,1823994134176776196),(767,1842008532686258180),(768,76473007604734096521314457),(769,3481897),(770,26391030841352),(771,56630687899689),(772,463926290513469460),(773,139102516387987),(774,74659618875321500420219049),(776,9998612718994336612418),(777,3318031),(778,3350799),(779,3481873),(780,13023761630398553096200),(781,3579060207449779937300),(782,6789217058628868120709),(783,1612345298024325127),(784,2621457),(787,3449113),(789,3514649),(790,3547417),(791,4058770141607484588068),(792,55617081717386495296479377),(793,163281033789460),(794,3547421),(795,6789163017631221293095),(797,3514655),(798,3547423),(800,3252517),(802,3350821),(803,419244493120719170420333786172812253347846),(804,24696946735),(805,3350823),(806,304565289076457720656460890156),(808,12101519022650443767878),(809,163279154626568),(811,3547433),(812,14499618272979467206722),(813,1783483730447679532),(814,262472305979671133941301526556),(815,1819512527466643500),(816,1842030525603495980),(818,2531609),(819,270245117452124180),(822,3547445),(823,227052506890262),(825,3449143),(828,3547447),(829,14942340130748496445506),(830,123323420585954959595946013),(831,3350845),(832,544964694721667089),(838,3547457),(839,3252551),(840,262463237855265749974009298948),(842,3318087),(843,3318109),(844,2547815),(845,32946955232168386186657838),(847,53331213467716),(848,15681592505930850148393),(849,3514697),(851,2251609938613435822097804401524780),(852,80273342496875),(853,14610298737421724516418),(854,756685010740740136),(855,1026900988382969956),(856,900800198816596040),(857,954843394345042004),(860,1139511872942481555),(861,3449173),(863,3514709),(865,1950114167545733158),(866,262463237855265752722788368388),(867,3449175),(868,188573156950054),(869,3514711),(870,1720571877619720230),(871,138548264091780),(872,1139547610023633080),(873,544991635843522580),(874,963850593599782998),(875,80273342496870),(880,66526963736605),(881,684627416702812184),(883,1008926177124515936),(885,136347495620693),(886,3449189),(887,3481957),(890,33249260523574189116170278),(892,3449191),(893,3481959),(896,32946918338680239438708780),(898,810728206269186100),(902,3481969),(903,657604719426961424),(904,1153060607123431581),(906,1860053722890649650),(907,9335097462319832735945),(908,66524010643485),(909,900773256620376117),(912,207265190248496),(913,7464199113899375838353305048055852),(917,76472860084835697019748486),(918,138548934582325),(919,51177427936563469212387987540404125700),(920,851228161550262292),(921,1445703310819639303),(930,564561413225786108994502443156),(933,1117012568181407864),(941,188037292810271),(949,170430141186079),(957,1657385142521823249),(963,810733705034899477),(965,29059375154),(973,1585320400853270605),(979,8120885315),(980,80273342496798),(988,58488181990141857073435361137167548460),(994,210579428663318),(1000,20871856238),(1003,9445872513899271258316),(1008,9445872501804441968788),(1016,119989023840511190087385094),(1020,66524480446484),(1028,17614319690372888063741565640026431525),(1032,990909029164556421),(1034,1548409),(1036,991292),(1038,7859069664260307075112),(1039,115465550332414659264004132),(1041,12080504884),(1042,991249),(1043,6789217068525546537093),(1045,1116972980930379896),(1047,7859263343234412232836),(1054,881501563282706316697627066372),(1062,10920688686960572833809),(1069,7268845915344198598789),(1075,139102448705566),(1080,27716444198),(1084,13134536697925339521029),(1088,20804460563),(1090,14094452012776959737966),(1092,1540287703248683081),(1093,1540287703248683087),(1094,626473226892776360600414953525),(1095,2892057),(1096,6936804533563372576901),(1097,1261048029516038161),(1098,3129427),(1099,3416421),(1100,3023205),(1101,227054990180374),(1102,9335083949870810767524),(1103,11363577188362316300313),(1104,1387155418501259289),(1105,3383639),(1106,8560226109437932413063),(1107,3383607),(1108,20892398829588),(1109,29138736037908),(1110,46732801155094),(1111,66498779207020608142491780),(1112,153937466564628),(1113,25636585575),(1114,66498963579883003948712076),(1115,7181320242),(1116,25638125590),(1117,2809878),(1118,202317387923473),(1119,9445872506202152935572),(1120,20804182038),(1121,1400676115538296870),(1122,3383679),(1123,734172511369601045),(1124,959382182840926341),(1125,968391031363379333),(1126,1540278906014392345),(1127,1121531562716209321),(1128,1153060609405583580),(1129,1612349146651205702),(1130,3137657),(1131,990909030104211609),(1132,1153058407294894249),(1133,1153058407294771353),(1134,9335169515514951745656),(1135,7382859824),(1136,1153058409375244441),(1137,76473118411300978417803400),(1138,3137889),(1139,67077122302032),(1140,833250051756556328),(1141,3800421137436423536665),(1142,107606942186582415551791124),(1143,3416405),(1144,154484739457046),(1145,8707894651363880632489),(1146,3514721),(1147,1720563079983013967),(1148,53331683147824),(1149,210562987032656),(1150,4058747620859629395990),(1151,1013427028241260745),(1152,999917328266346631),(1153,1153058407294869673),(1154,233653469503536),(1155,2629943),(1156,1112492474403037332),(1157,959379434061930644),(1158,1387155418031357977),(1159,3137905),(1160,6913040425),(1161,9150274193224595308596),(1162,3355836438),(1163,1134991228736798772),(1164,262470492037476332793191841836),(1165,140754200223928),(1166,9445633786827888050248),(1167,843814),(1168,959370087072440467),(1169,1121531560635859113),(1170,7933005284632488460420),(1171,335902),(1172,136904768676024),(1173,3088693),(1174,66524010545172),(1175,120960709206164),(1176,47831977238536),(1177,633901773896644841369205645522),(1178,9445872513898734067869),(1179,1139527817807241364),(1180,6510215216),(1181,8276169015705129729179692703490114),(1182,3416373),(1183,2213848007114865426452),(1184,9445872513899338244253),(1185,109957001945160),(1186,6510313489),(1187,29140413816854),(1188,6912548872),(1189,1445702215133593620),(1190,3137857),(1191,999472),(1192,77380439965325850861543593),(1193,6491064389714467633450172006211604),(1194,274853518764904977228000968708),(1195,1153060607593250925),(1196,3449209),(1197,1139534415614607388),(1198,2629753),(1199,991280),(1200,8449622213886123122823),(1201,3383655),(1202,3129435),(1203,1139534415481462938),(1204,1531270607113969684),(1205,1008859098793811993),(1206,24764170350),(1207,9445872513899069612189),(1208,210029672849430),(1209,4026941478),(1210,1819630178432163869),(1211,32988906012708),(1212,32988906012692),(1213,4026966036),(1214,3557007380),(1215,3557007385),(1216,21475328041),(1217,9187433413538822389784),(1218,3129395),(1219,2150145887743171664255145149112326),(1220,3375164),(1221,21475328017),(1222,6789163015433608175749),(1223,5497566633712541106244),(1224,8560320698775009566884),(1225,67077122220105),(1226,3449161),(1227,436893149219569672),(1228,3137847),(1229,837766848812695697),(1230,1819512527667970077),(1231,5903647236803349586053),(1232,7379400274594278998037),(1233,9298203974172413624516),(1234,76171071437359852419358856),(1235,169328817643556),(1236,3449129),(1237,6198808653876867432469),(1238,1026935627428962436),(1239,21476384816),(1240,26389956968456),(1241,702617622667501589),(1242,20804182054),(1243,1139514621251829917),(1244,2547834),(1245,8188076124),(1246,53332153073686),(1247,3557138452),(1248,1914090321282146352),(1249,27649646684),(1250,3539047),(1251,9335160511064878760114),(1252,202324166713454),(1253,1031444175731146949),(1254,954829647295184921),(1255,193520556802121),(1256,170979897163798),(1257,2621481),(1258,5838905366),(1259,5838905369),(1260,12544240884268099321929),(1261,1261030437330010129),(1262,210029672849433),(1263,153941761531924),(1264,2621617),(1265,3579082728199514783764),(1266,20804755494),(1267,7382769681),(1268,486442092244631600),(1269,1135044011805704416),(1270,3579051196404717559828),(1271,1950181790396620825),(1274,828761849185280148),(1275,11363577184513824161817),(1276,46732801204249),(1278,1878109352683544596),(1279,756683907134595081),(1280,8264825948795927339032),(1281,170426852696089),(1282,3394583752915957235732),(1283,12544222866021097775172),(1284,1771072098453726330888),(1285,391858252255797268),(1286,193520556744733),(1287,3210102802481169088534),(1288,270242367599198216),(1290,26389956968468),(1291,14361501719),(1292,1261048029516038149),(1293,193521496367153),(1294,8560320698775009263749),(1295,1909574075458830367),(1296,1261037034399662085),(1297,463924093772226582),(1298,11363649242107258052628),(1299,176478126571600),(1300,53332488618032),(1301,436896997510266902),(1302,60479716868155),(1304,9334881263145278742681),(1305,138548129177641),(1306,16912146455),(1307,1153058409375146137),(1308,210027525554198),(1309,9187383865151929393300),(1310,175925887311889),(1311,116554071703575),(1312,1121531562716209305),(1314,3221536790),(1315,8302025743298712887456),(1316,1771072099553237975048),(1317,118211795779732),(1318,7382630448),(1319,1603340847750209572),(1320,66527701893168),(1321,11363649245956354228265),(1322,21475270685),(1323,2150128559605231334346751075393563),(1324,24093081703),(1325,1108009218089869510),(1326,71637267518359673010102420),(1327,1121531562515046584),(1328,9445746396066401747101),(1329,108211478892374323542409238),(1330,14362534021),(1331,4058770141607283261478),(1332,24093081710),(1333,226506777952304),(1334,6789217068524942598277),(1336,9445872500153832251552),(1338,238071984275478),(1339,6896653167013176954001666823831620),(1340,66526292205593),(1341,262470492295739760873408970758),(1342,846777897163235461),(1343,14227988564),(1344,959382182505652377),(1345,1022420481855627428),(1346,1022418282630906004),(1347,968391031027835033),(1348,9445872500153832145056),(1349,1013430327111630998),(1350,8449626707038779580580),(1351,1135011021691650204),(1352,8449437547608159715461),(1353,901168),(1354,6912704560),(1355,1612349146651205670),(1356,202317388111920),(1357,77681785940469776760602760),(1358,8120664081),(1359,13208332683068834390054),(1360,1139540462862303355),(1361,7859218300092588294291),(1362,1153058410314768537),(1363,1139534415078768788),(1364,8560221605838372503688),(1365,959382179284066437),(1366,77380587633865579531305157),(1367,1130533264211607716),(1368,6845816855),(1369,1135032463845400645),(1370,170430141087775),(1372,23624130657),(1373,3129403),(1374,1108003719926571031),(1375,6493974569610130817105),(1376,1112492474403037317),(1377,102762421323924269040902169),(1378,1477234008990973960),(1379,3394583752915957219336),(1380,26389956952072),(1381,7221379674953011468425913254453316),(1382,130307430383781),(1383,1032498819066746063026261762116),(1384,77380587620352029118365877),(1385,15384967400829514850324),(1386,7674638256168252833801),(1387,1787965337627713540),(1388,262472608100405034161413668908),(1389,2940969),(1390,991273),(1391,15053020599039849799746),(1392,1139540462862303411),(1393,1657385142790520909),(1394,1130538760830238870),(1395,1261023840260128773),(1396,1612349146651205673),(1397,210027524907033),(1399,3023129),(1400,15301640233),(1401,6510305365),(1402,9150287705672744869909),(1403,20803952659),(1404,16912146517),(1405,193520556793941),(1407,119996218156275477900419097),(1408,130307430523052),(1409,15384967400829514850329),(1410,207263780880409),(1411,414377897042845716),(1412,990909030104211613),(1413,1139527817807437981),(1414,7674777890300112208007),(1416,1139527817807634633),(1417,990909030104211589),(1418,14942159953224739758086),(1419,196819494412358),(1420,1612425019396128869),(1421,193520556802127),(1422,202326045212752),(1423,193520556744781),(1425,24696938576),(1426,170427658002457),(1427,238046348001302),(1428,3383318),(1429,2891798),(1430,990910129817165981),(1431,210014908588079),(1432,6896281739058667973788143892611076),(1433,25635987503),(1434,3129451),(1435,210027525054511),(1436,195720251220004),(1438,170427591024662),(1439,1261054627659587589),(1440,2924665),(1441,66522131365896),(1442,66522131382280),(1443,1603340847884836932),(1445,708183307841960762837047574534),(1446,17614157431096058850378155918396276740),(1447,77380587498732848476881044),(1449,66522131382292),(1450,1441290985758621916),(1451,115465403821309382422569039),(1452,108312969494662),(1453,1026940575633997924),(1454,1265537886321950728),(1455,1720568578346590287),(1456,122060220710935),(1457,195720251220036),(1458,25636487227),(1459,76170591758968490734878868),(1460,65894390187793823386845316),(1461,12064648055249806393410),(1462,1044945627757215825),(1463,194065480204296),(1464,981902380337037398),(1465,3383418),(1466,999484),(1467,3547196),(1469,32987026735124),(1470,3383406),(1471,76473265944715673285705885),(1472,2629654),(1473,5838864409),(1474,13245091034087286947865),(1475,12101519016052702380037),(1476,1612345298226110505),(1477,8412674679794329354372),(1478,1026937826452086931),(1479,53332018438169),(1481,2891886),(1484,3800484181232660586504),(1485,1400633229484130312),(1487,6510157865),(1488,414377897042878489),(1489,103366442524835),(1490,18858385488),(1491,959366236431695900),(1492,15301156889),(1493,2751717401),(1494,32988905996310),(1495,7859209291242790887558),(1496,495449291499372592),(1497,56628070391830),(1498,8560221605838304977032),(1499,2301974),(1500,6510215190),(1501,959382182505652371),(1503,436899747094741012),(1504,67077592064092),(1505,193520556695625),(1506,66526963794000),(1507,1067478469435760772),(1508,12027664488512367419431),(1509,157232243351566),(1511,170431214927919),(1512,1396172512689307655),(1513,421967749342159459622477478531062644752388),(1514,1612345298024800335),(1515,13209454080476299665487),(1516,1477290084553793604),(1517,13422428227),(1518,8302034753246343725201),(1519,8120967241),(1520,193520556646417),(1521,1400679964164792358),(1522,9445746397715132653728),(1524,1139547611433017528),(1525,1139534415078654100),(1526,633901773896644844117984641221),(1527,207273847537744),(1529,12101519022649973981192),(1531,4543764891207636187702396808429704),(1532,1603411766250586180),(1533,7932928713543084351635),(1534,63778253305456582278062212),(1535,74356870952117275618099334),(1536,1121514518138241171),(1537,1612345298024783945),(1538,3129447),(1539,30528956027997586645917716),(1540,9298064320797154025604),(1541,1049447026616762533),(1542,828750302635262087),(1545,56630687973449),(1546,991254),(1547,25636266063),(1548,1108003720128938134),(1549,7859128219301800099880),(1550,120960709206212),(1551,77380439983340797851664537),(1552,1153058410315161801),(1553,1031445275242807497),(1554,5839167513),(1555,9445872506202488479932),(1556,12544240884268099248148),(1559,3088695),(1560,8120606758),(1561,210014841978902),(1562,8120606742),(1563,75263823593768775598014598),(1564,169328817643540),(1565,120960574963845),(1566,7268863942938726662278),(1567,11843246591219194896409),(1568,77379554490089512451121301),(1569,188568324751382),(1571,990909029500035205),(1572,29058572317),(1573,8449455562006065258644),(1574,8302025743298712903840),(1575,8120508433),(1576,175928101806101),(1577,1387155418031472669),(1578,70126147096801536703266948),(1579,7416419872881677353108),(1581,1031441426750709908),(1582,9335178530960543547549),(1583,22884917340),(1584,1121531560635736217),(1585,794641),(1586,9445746397715132317841),(1587,815235655193903188),(1588,53332488216601),(1590,170427859329049),(1591,117112082899092),(1592,30528992813381748808515604),(1593,56631627259945),(1594,4026941462),(1595,21475172369),(1596,170431214952489),(1597,1013427027905642644),(1598,1108007568553951367),(1599,130307430326444),(1600,3473511),(1601,623991905946996016830192525476),(1602,6913040454),(1603,67),(1604,1121518367436087431),(1605,4058770140507771895876),(1606,5192923331458787924176897119510676),(1608,1387137825643929620),(1609,169328347684884),(1610,1139528917520589001),(1611,1139527817807241369),(1612,1139528917520195737),(1613,9113736533434445668516),(1614,138003609215111),(1615,77380587633858428141805723),(1616,1878068121400131637),(1617,1031441426146295955),(1618,1031445275242733716),(1619,8449599694788474871961),(1620,120960574455955),(1621,1153060607123661005),(1622,7674750867053080682629),(1623,170430141210649),(1624,202317522083857),(1625,138554371571901),(1626,68009789020199388517245081),(1627,1153058408234295449),(1628,202317522141225),(1629,1121514518205604009),(1630,7382769744),(1631,70126110207819734737518663),(1632,990910129816969369),(1633,62871706577752443885592712),(1634,8228180212511533465736),(1635,64987400661665223802036359),(1636,990910129817165977),(1637,1031445275377049801),(1638,1108007568822427798),(1639,1031441426146336915),(1640,7416419867933875028103),(1641,843824),(1642,843817),(1643,1139534415078768836),(1644,7859141737249454194841),(1645,123160269275341),(1647,7416419872882147139734),(1648,9334867750697129189524),(1649,7859249834636969386117),(1650,981901280825409620),(1651,9187523500931043066009),(1653,56631359103049),(1654,64381498707634834069553192),(1655,981897982155882520),(1656,1013429776953188487),(1657,27716673561),(1660,47831977345055),(1661,1585326998728441905),(1662,7859141737249454235781),(1663,13134536697925339783204),(1664,1261030437329993745),(1665,1139547610023649464),(1666,9335065929424987136153),(1667,70126110207819738898407560),(1668,950360688592978068),(1670,1031442526463664276),(1671,8560320691628049768612),(1672,23624032353),(1673,8449599694789079015572),(1675,15906668685),(1676,9335178538108174434461),(1678,20871569433),(1679,7416352313939464470676),(1680,1153045214430617760),(1681,6912704529),(1682,3137596),(1684,1139534415213011092),(1685,9150490359409638965264),(1686,74960817064825511073480744),(1687,123314344747336099095494722),(1691,11363649242107861958661),(1693,1153060607526084765),(1694,1153060606586691772),(1695,9445746396615218036881),(1696,170428396429350),(1697,1049450876786745509),(1698,13208364209366475923529),(1700,1261055726097432584),(1701,1540278906819649555),(1702,12618036865013211799574),(1703,1603336999258398788),(1704,196819494387759),(1705,202317387923497),(1707,7859213796492960931987),(1708,122060220211335),(1709,25636487259),(1713,9445872513898734256301),(1714,1022438075987951764),(1715,23623114829),(1717,9150292209824074612856),(1718,188026622500946),(1719,6913040422),(1720,252559716987521837668862312452),(1721,12876304794493026664514),(1722,2150165702038314504837535380291612),(1725,60479649685552),(1726,1657385142522028080),(1729,262470492037476332790507159556),(1730,6912647209),(1731,9335047910074916995096),(1733,1116958684124225559),(1734,954848886466486293),(1735,8191322730618124664967),(1737,3129391),(1740,990909029500002437),(1741,8117526774614708363397),(1742,2150175605558518084890695901233196),(1743,7859159753297432412313),(1746,828750302635253896),(1747,66526963793937),(1748,1396172512085401625),(1749,9187541524128665772196),(1750,1121522215726686392),(1752,1333122117772058632),(1753,196825936879717),(1754,227056063782953),(1757,6913007696),(1758,9335065932723052249140),(1759,5838864415),(1760,7342691439533838475398),(1761,492749102924242514252317917318),(1762,991270),(1763,981897982156111924),(1764,1139534415213011140),(1765,1139534415213011077),(1767,1842030525804879918),(1768,262474118076930293647676858374),(1769,623978001639660807331530440857),(1770,8560226109437932413073),(1771,274848683283127074027672223748),(1773,6913007689),(1774,1112492474403037348),(1775,117661570228391),(1776,113263121064103),(1778,1333156202632519688),(1779,5838807065),(1781,210030746722374),(1782,7859159753297432559769),(1783,7382384662),(1784,7382687769),(1785,6912925721),(1786,8120885279),(1789,1639370194458222636),(1794,202317052379177),(1795,138553096519884),(1796,119860593524838),(1797,15385039471619370270793),(1800,981897982156013608),(1801,59243416400319521383055493),(1803,53175367061162516977590561641689399302),(1804,1819512527668027438),(1805,8264952076524132671509),(1806,1603338098971279396),(1808,725163654659670032),(1809,5940540695809213317148),(1810,6789163015433339699345),(1812,1387164214124494893),(1813,1013398437112283152),(1814,1657381293090275375),(1815,1603411766250340388),(1816,55617081744409742328144007),(1817,8264843990133075779605),(1819,9150598490336890331256),(1821,1116976278525370391),(1822,3726679198787932069917),(1823,10330505457795518857223),(1827,77380587633862830483800278),(1828,1135000025098764425),(1829,1612345298226176073),(1830,8560253131035562279046),(1831,74961702832839809687953528),(1832,70126110207823037634510980),(1834,3023169),(1835,1112516666678870180),(1837,1121531562514907305),(1839,193520556802065),(1840,1878122546353291284),(1841,1044936280432255139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692195,get4 s2692195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c4958c930031 0xa344a3492b9056 0x27c61aa8cd6928f 0x2a244ad8d2119c9) (w 0x294a4f9c2e305d6 0x307c2dd49fb851a 0x28be218844e9427 0x199461c4a438946)) (q (w 0x39c49f4a5382a2 0x88a49fc28d0266 0x27443b54a6f812a 0x1d6a4e8c28d027e) (w 0x113a3adc8a71146 0x16342e98c3b178e 0x16044614a738b12 0x284a461ca0f0586))) (q (q (w 0x16144614a0f859a 0x164c22748c391d6 0x284e0fe8a9e91d7 0x27c2529c13314a5) (w 0x60a4f8c4ab1876 0x4cc4614a9f8526 0x230a55bc1fd1187 0x138a576c1fd06be)) (q (w 0x32c08e4afd881e 0x2c86576883e961f 0x335a59dc59313e1 0x175c5e38b498b26) (w 0xabc08d8b51984e 0x32ac59d4b798956 0x15a25c8c4ab03ee 0x32345534b958b12)))) (q (q (q (w 0x2ab45214b978956 0x140c5a44aad8b86 0x2e762558c270bae 0x2e525dec3b9064d) (w 0x2e5625585d7173a 0x16345cecb110fad 0x2d225e6c4ab0b12 0x29c427587d70722)) (q (w 0x16146a643918956 0x2672538c13f0ed6 0x26741884b4984ba 0x124624884d497cf) (w 0x9bc18a4bf187fe 0x2ff25facbe704df 0x366422881650866 0x22ec3e28970981f))) (q (q (w 0x1d6c4e147c5827e 0x23ae47585d69387 0x304a608c4231ad9 0x1f024c9c9930afa) (w 0xdc41cf4ba39746 0x1c743ad87a29827 0x100c2484c1f8b4e 0x30ae6b984988923)) (q (w 0x303e2288c11181d 0x297625c8a5d18b9 0x234a573c06515cd 0x134a608c55506ca) (w 0x2d5e46288a316ae 0xc5a60fcadd183d 0x115a13ac2ed04ea 0x4346074c2d821a))))) (q (q (q (q (w 0x19f633e84d2981f 0x1eac3d08c0f0f01 0x20641758c0f9c46 0x23d4267848509a6) (w 0x1d6c5ef88a30e4e 0xc4261cc5ab0e3a 0xb2433d81631692 0x1e843d283fd0226)) (q (w 0xc425a4cc870f6e 0x311633d897592ea 0x134c60f84891691 0x1d6c61c8c0f1ace) (w 0x228c394868d17be 0x133c24284d30e3a 0x2d262d5872711ea 0xd1404b85250745))) (q (q (w 0x71c318870e97bf 0x540058011038a 0x303e2cb87168c63 0x307e33d8e190621) (w 0x311261ccd370bf9 0x1d6c3b14c598922 0x2d24635c5ab0e3a 0x32362448c589693)) (q (w 0x2d22647c4051645 0x1c7445188c513ba 0xd141ce49dd8b56 0x1494471439d8a4a) (w 0x28840ee84fe91c7 0x2d26292899089ff 0x324e00f80210a01 0x25c645188c512e1)))) (q (q (q (w 0xde40098c0f1621 0x2f7c521839f07d6 0xc9a607c345012e 0x284c3ba4cdd801a) (w 0x33a63b687670eee 0x228c2f0857d1111 0x17f44ce4889918a 0x1f8c72587ea99eb)) (q (w 0x2b742d2871d12c6 0x342e08987e099ef 0x1c04125c24b062d 0x34560888c548e03) (w 0x346e2d588890e39 0x32e41df88f70e01 0x23143868d5b1532 0x1c74392868d1146))) (q (q (w 0x154c13e85ab0e52 0x13d468d87e3101e 0x29e43da43bf99ee 0x1fb2407c7770e03) (w 0x26721dfc3bf15ba 0x231460248f7962a 0x169454cc71d14f3 0x227412985d899ef)) (q (w 0xe6c1b880130a92 0x329c382808119e2 0x164c1a28a431b32 0x12ac61184330b2e) (w 0x22941b88e08913b 0x1cac218833f19e2 0x22963e98aa717d6 0x1e5c51281131009)))))) (q (q (q (q (q (w 0x203c45280d9021a 0x21b42d287290cda 0x1fb41df85a10a56 0x14ae4ee8cf710c6) (w 0x227461687190f2d 0x1dda38cc4ab068a 0x36413e87190da6 0x1fb4255852b194a)) (q (w 0x27741df8cf710c6 0x14ae0338b86877f 0x2f9a216c42d1a95 0x1c660a886d3962a) (w 0x8a2407c1b517b9 0x1c8c3244229851e 0x2302113c22704e6 0x1ca433c8cf71562))) (q (q (w 0x205415b46498b4a 0x44c46b82c90b36 0x12ac1df8649100a 0x277467b88630eee) (w 0xefc67b8700877f 0x192613f884c877f 0x12ac21280d90fc1 0x1c8e40a82ba8e03)) (q (w 0x1764426cacd0575 0x2c5450c85fc913b 0x27762c98a5c914b 0x28660f6834f0a21) (w 0x754512c2eb12ed 0x7f436186fe94bb 0x264c3f646c39426 0x84c03486909563)))) (q (q (q (w 0x18cc0a081390522 0x7544ea802504fa 0x181c431887710da 0x181c4024025990e) (w 0x1fea012cab1004a 0x9441c87e31b0a 0x27c41d684c6804b 0x6f472384e30b26)) (q (w 0x1fca0dec4ab1722 0x6f42f388730d86 0x6f601283bf08b2 0x179c539852d0ad1) (w 0xefc0de887b098f 0x20fa0dec0250956 0x12ac1df81bd098e 0x131c40541bd804a))) (q (q (w 0xefc01284ab037a 0x1fcc5078766804b 0x2fd414a85fc837b 0x1a4031868d0cf2) (w 0x7f45098b990dfe 0x21fc414835f04fa 0xefc3ce87f310e6 0x2b6c67440638e22)) (q (w 0x9450783bf037a 0x1a455b8ab080d3 0x18e1af802500c6 0x8341c084f91aa5) (w 0x258c32b86a30e0e 0x7f450986ff0dfa 0x1fcc202827d06be 0x1a61df886910e6))))) (q (q (q (q (w 0x163448485cf08a1 0x6f608982cd1482 0x2ac40de8ab71401 0xd7c031852d00d2) (w 0x2e7c4314063804a 0x1db2031c0630fda 0x20fc0128a0f1be6 0x1a60318839077e)) (q (w 0x6f413e8b830ed9 0x20fc3f180690a5a 0x18e01283bf00c6 0x21ec6858b210ef9) (w 0x9403183bf0fe6 0x6f65bc87e080d3 0x18c01280690da2 0x177c1718aa0804b))) (q (q (w 0x1ce42b9853f061e 0x258c37d868d0e0e 0x9f42a98e4b0dfe 0x20fc43987f310f6) (w 0x18c25580250bce 0x33cc36c4025877e 0x207a031c40509a6 0x9f4498406992ca)) (q (w 0x31741e8889c852b 0x2c2c22b85930b36 0x13e625c811905f6 0x1532319c2eb0e35) (w 0xcbc48c454d9a7a 0x1b0e21784668d23 0x2a4a38dc33116c5 0xb34406481f84fa)))) (q (q (q (w 0x229c63c887c913b 0x1cb413e830f0d06 0xb3c3fa889d1263 0x115c68a844e913b) (w 0x280607a897893e3 0x146c0e684ed0a19 0x13b630186fb041a 0x5f2509c58b1345)) (q (w 0x29ce06982df032a 0xed420f4aa18bae 0x308c0fb4ab18762 0x10c424f85c31562) (w 0x15d255bc84f1563 0x154c14083151caa 0x30842cf875110ae 0x174c29f83f703ee))) (q (q (w 0x9ac008823e8aeb 0xed42348de106ee 0x170c1d887d6959b 0x175c1718a9c95b7) (w 0x5f2585c49f0b86 0xab40b44b158476 0xb7c287819305fe 0xe342eb81f71ac6)) (q (w 0x11a42c583890716 0x10d44b38aa108d6 0x6cc27185c30762 0x322156c49f09ce) (w 0x4ac5a940c98a7e 0x106c0dc84e68713 0x2fbc2ed438d89c6 0x139c1c681950b46))))))) (q (q (q (q (q (q (w 0x106c3ab855307ee 0x1d444b382ad09c6 0x127c271841b1616 0x3c1bb4aa18006) (w 0xb7c539817d08d2 0x2d045a34a738bae 0xec41da8cb49617 0x2a8424f84e709c6)) (q (w 0x139c64f89669643 0xe225a0c49f0b86 0x1ebc3b8879101d2 0x29cc4b343898006) (w 0x2c8420f81b50712 0x170c1d883b51542 0xe2624f84e709c6 0x139c2e183b514e5))) (q (q (w 0x29ce5a08967093e 0x154c2b88b770e25 0x174c171853f10ae 0xfdc2e18a730bae) (w 0x2a86001849f09c6 0x6e22bac41b0ae9 0x21744b385d7032a 0x170c550841b0aea)) (q (w 0xc24f84e309ce 0xab442e4aa18712 0xc27185c30aea 0x107c24f8aa10712) (w 0xec41da8aa1036e 0xab624f84e309ce 0x127c2e188150bad 0x120c16f81928713)))) (q (q (q (w 0x127c2e18431154e 0x1f9413e8a948327 0x16cc0fb85231092 0x15d62eb82e309c6) (w 0x1b1c39d889508c5 0xd7c0d586390c76 0x120c424816f027e 0x20c442785750b1a)) (q (w 0x175c0c987ad1086 0x139c2e18a730712 0x1a220c9c2ad093e 0x180418b87e50642) (w 0x1d3c0dc82ff0502 0xb7c0ca82e30f92 0x2ac41fb84e70906 0x358c0fb82ad0836))) (q (q (w 0x175c27181930762 0x170c24f85d30a7e 0xb8c54e874e832b 0x6542c68c21156e) (w 0x2ac42e185d703ee 0x127c27181930836 0x72c2ce4193855a 0x5458a41958392)) (q (w 0x1ff400187fe855b 0xefc00186b285ff 0xe261b784668643 0x2d1a2bac4c315f9) (w 0xcc45a34a73912e 0xe262618388952b 0x1be4ff806f0fc5 0x1f224ffc4c317c9))))) (q (q (q (q (w 0x339254ec7cb0006 0xdda550cb710006 0x3722558c3eb0026 0x4c00b83b90646) (w 0x8d620c823519ca 0x64a55bc4c318c9 0x16245724afd8982 0x2c560388b6e95cb)) (q (w 0x11a4236847d0989 0x2d062ac85e29643 0x760aa801d02a1 0x230e10183671185) (w 0x17fa0edc1db09f9 0x229c3138af7003a 0x176a5a3c6830d0e 0x16f42f04b638bda))) (q (q (w 0x2de62cd8c6e96df 0x110c01e8021063d 0x860a881570892 0x257c2d38c2f1679) (w 0xa4c01f8182970f 0xb04162801d02aa 0x19e457b862d170e 0x2cda0c1c5a70e52)) (q (w 0x166c2334b9991aa 0xc9c2334bdd8b1e 0x1c0c2a34be5864a 0x100c57145478cc2) (w 0x2b8e17580428cc3 0x2a72515c35f1455 0x17ea54ec6d11a06 0x21c61b4869310e2)))) (q (q (q (w 0x374a5f7c5530dad 0x8ec0e281c90462 0x2c00a8bee985f 0x1cf43664bef8022) (w 0x319633a86790df6 0xb3438280490dad 0x2c2cf8c610d5a 0x2e8a64fc0150022)) (q (w 0x1bfc37a868d135e 0x1b5c57481fd04fa 0x1ab464f8dad0d5e 0x44005801518c2) (w 0xa2237acbef0b3e 0x8c410e82650122 0x8dc0e381c50022 0x9b4140863084cb))) (q (q (w 0x1b6c4fe82b28c63 0x108c71e84d50f9e 0x1f340ca848f080a 0x173c06c8c670032) (w 0x28c468185c90b9a 0xb340e182b50572 0x4400581c9002a 0x19d2159c59f038a)) (q (w 0x31e413e85531382 0x5429186ad0dae 0x35ea2e4c0110016 0x1ac42a9852d0c62) (w 0x1f4c008800b002a 0x340c2dc87cd0b92 0x1ac415987050b3e 0x172600a800b0022)))))) (q (q (q (q (q (w 0x1c34108837f0a3d 0x31e433a86030df6 0x9f436b855303fa 0xb3c35682b30e0a) (w 0x172400a80110016 0x5437a86b10fb6 0x319a159c0110016 0xb3415c8c2f0006)) (q (w 0x1f2c0e280110392 0x33ac358437f8566 0x99454e85270f9a 0x1f6c15987cb059e) (w 0x5400580110fb2 0x99402486ac84cb 0x441bf87050aa6 0x1d943ec80150016))) (q (q (w 0xc843ed40498fa6 0x16ac5be871c84cb 0x5413280488567 0xe02132c0110016) (w 0xd521bfcbd506ba 0x295400c45c998de 0x2c35987db1932 0x1ca43468011002a)) (q (w 0x2c00a86d50b4a 0x319c39146038022 0x7140e486030f82 0x7f46e246038022) (w 0x2e8a358c7d30c63 0x1ac43df82c9102a 0x1ac63b280490f82 0x7141a085490a21)))) (q (q (q (w 0x7f461846f58396 0x38c07b80048e47 0x18843874005851a 0x24ac39481b10d1a) (w 0x4400585a10b4e 0x284387492b802a 0x24ac0bf81a70c42 0xbac3ed87830976)) (q (w 0xec411d87f905c6 0x2c2d287290d1a 0x26d20bfc0150022 0x1f0c70c85fd0406) (w 0x38c07b8b770faa 0x19e41468bcf02fe 0x180c3e985a50e52 0x1d9402482650d62))) (q (q (w 0x59c68f82d282ff 0x5b429282d29257 0x37541cd81a106ae 0x30405883f3189a) (w 0x2c20d80930186 0x1220d0c2370022 0x68438743579032 0x4841368281159a)) (q (w 0x19e438682c10aee 0x154c2d287290e4a 0x2c427283f70ace 0x8c41dc84c1060e) (w 0x1f4c2d0823b046e 0x12cc00a80110016 0x48461a41a18366 0x6842618a4708d2))))) (q (q (q (q (w 0xa7421d84b30366 0x25943dc41a1851a 0x23d438e88c50f86 0x2f3c17282e90e4e) (w 0x1f342d387290cf2 0x1f6c17587830342 0x1f5414687d30c06 0x99436a817f06ae)) (q (w 0x2c00a87650092 0x1fc20bfc6b10022 0x15742f141a181c6 0x169c38e88c502fe) (w 0xdda024c0490fa6 0x301436b417f87d6 0x1b64132c8c50477 0x44005801509a6))) (q (q (w 0x33dc36b4307880a 0x44005801506af 0x4400a800b1056 0x231c67087c08acf) (w 0x7140e480d901de 0x2f2428c4603829a 0x25414445198a36 0x149c16582211cc6)) (q (w 0x324c0ab42898f7e 0x19a433586ef0c56 0x1ac607581dd0552 0x189459f89530f7d) (w 0x1f241958ad30d0a 0x1f3c29089910a1e 0x72c0e381c50d62 0x89c3dc46b181d6)))) (q (q (q (w 0x23bc1ee870d0db6 0x10d422283b90d7a 0x154c0ca8af30846 0x167c36b85b30b8e) (w 0x1f2419580030daa 0x1bd44c8850d0a1e 0x2c00a87cf0a42 0x1f0c0e581c50022)) (q (w 0x1f6c18387c70faa 0xa3469b41958ace 0x3ac64986f30cda 0x225c5278d36844f) (w 0x55a2e3c1dd127a 0x6542e38625044e 0x1f1c35882e505d2 0x6560758567060e))) (q (q (w 0x1f2400185650da9 0x9f430242279322 0xb2c35681fd00ca 0xc36a8dad0dae) (w 0x5429089910f92 0x72c0e280110016 0x159c3ed83070f8e 0x233a358c1950f82)) (q (w 0x2ea42cf87bf0a4e 0x4400580150daa 0x1af46f986d68d7b 0x2c0ca87c10d62) (w 0xc1c3e38011002a 0x7146d541958ace 0x19414a46b18396 0x65429f86b10d7a)))))))) (q (q (q (q (q (q (q (w 0xa242b383070f8e 0x8dc0e381c50462 0x8de2b383070f8e 0x18ac27f84ef0fa5) (w 0x34dc334866b0dde 0x2822144c0eb051a 0xa24357429584fa 0x14fc11b87050d62)) (q (w 0x440058015032a 0x6562b383070f8e 0x8de33186a10cd1 0x440058015044d) (w 0x72e29081cb038a 0xa0410f80950e1d 0x44005801504da 0x149c0e3c1c7038a))) (q (q (w 0xc1c3e3827d0f7e 0x19f407d42278ace 0x24545a38af7051a 0x5440aa803f0c06) (w 0x229c31388f5058a 0xc5434186870d16 0x89e11387d50f86 0x654113812b0f41)) (q (w 0x1e820cac0490fb6 0x12b422b422793f2 0x34f40cd84ea8513 0x2e5c1578b94860f) (w 0x1f2a0dec5e7037a 0x1b5c29185651326 0x179c008800b002a 0x13fe0ca87cd0fb6)))) (q (q (q (w 0x474275819b16a1 0x159e25587e11722 0x6f42b384ff05a1 0x534005801506f6) (w 0x1f6c2f38a9d0092 0x1c3a0dec1950f9a 0x7540da864f0c92 0x534382811d0e02)) (q (w 0x1ab435787e10092 0xe4400a80110016 0x1f1c0e58bcd0ad2 0x1f343ed85e7037a) (w 0x15344754391832a 0xa4227fc4ab184e 0x1c141c88527038e 0x36427f82e3055e))) (q (q (w 0x6f43e381cb0fc2 0x4400580150462 0x1f343ed85e7153a 0x89c02441bd832a) (w 0x4438281bd0f92 0xc120e3c0150016 0x176c459853f0aa6 0x25bc17d84b30b7a)) (q (w 0x1ab413e85e70dae 0x1f6c54e81c70596 0x2c00a81950f9a 0x280c3d041cb8022) (w 0xb8c1868683114e 0x9f40e5811f0576 0x71c16586ad03fa 0x1b5c3ed8a9d037a))))) (q (q (q (q (w 0x72400a8049029a 0x1f340e280110016 0xd5c415411f832a 0x2c00a811f032b) (w 0x12b4596400b8022 0x47e4ab84fa8023 0x119a0dec581090a 0x4ac3d441c58b3e)) (q (w 0x72604a839e838f 0x1a0a0e5c5a71055 0x9f4113c31504ca 0xb040308a9e8463) (w 0x19cc0aa801d15ee 0x11b409082658c4e 0x149c0e443058b3e 0x8ec39b83050322))) (q (q (w 0xa0413c82730e1e 0x1aa411886ad044e 0xc9419183b70632 0x2c19383af0766) (w 0x60a0e5c1cb0393 0x1a3418a8279038e 0xc6435481cb0e52 0x1b3a0e3c1c91056)) (q (w 0x9f435682cf17d2 0x1d2c5948683062a 0x11b409084c5182a 0x71c6778327064a) (w 0x2c1db83b3075e 0x71c2cf8194838f 0x19e45b082c0838f 0x169445987290afe)))) (q (q (q (w 0x71c005832511aa 0x7242cf874a8393 0xebc0e38be50dae 0x71e00583b70766) (w 0x37606e80ed0bf9 0x1aac0e4c68f0a31 0x89e29089a28397 0x1b3a118c4ad089d)) (q (w 0xecc0e3823b9542 0xc1600583b7075e 0x29745ad85210749 0x1b3c25c8019051a) (w 0xc8c1948305089e 0xecc105829d064e 0x65400583b7075e 0xebc1d983b70322))) (q (q (w 0x49c03b40198016 0xe7c04a8420824f 0x149c0ca43198732 0x64419283230632) (w 0x2c1d783b3076e 0x1b3a00cc0190d5a 0xc9c191801919ae 0xedc0e3823b0016)) (q (w 0x6600583af0766 0x64631686e5099d 0x121437186e71162 0x113c5408cd701b2) (w 0xc8c3678aa108a6 0xedc0e38b71064e 0x1c1400583af0766 0x33ac37340198032)))))) (q (q (q (q (q (w 0x1b5c16586cf0da2 0xa7435480e10d66 0xecc0e38b710032 0x65600583b7075e) (w 0x2a043718aed0dad 0x71c5b883270646 0x2c1db83af0766 0xc140ca86ad0032)) (q (w 0x2dc400186ce832b 0xedc1d783b3038e 0x934546423b8016 0xc1666b86e6849b) (w 0x71c5b88ceb0dad 0x2c1db83af0766 0xedc36783050032 0xc9c1d783b30646))) (q (q (w 0x6611d86b30016 0x31f211dc5531a89 0x130463e43058986 0x1a3431687188633) (w 0xd5e6c9865e8653 0x1b521c8c11108a5 0x1b521d2c0ff021e 0x1b521d7c08500f2)) (q (w 0x114a233c07f0116 0xaf4262cc6f1a86 0x15365cb87e089ff 0x164c1e88bed0b65) (w 0x114422b88bf0b1a 0x17262e48a8087a3 0x18b434586e51919 0x180e51181510c56)))) (q (q (q (w 0x192609288a517cd 0x7ca327c6530425 0x194e22b8ca5006e 0x14841a28c551845) (w 0x7ce329803303e6 0x3152329c0371021 0x832339cc5b068a 0x2a6c329420d84fa)) (q (w 0x11a2347c1110056 0x11c0aa46a1998a 0xb2462b46a980c2 0x1840978b448d5f) (w 0x1ace2198bba8d63 0xb542f38c010acd 0x160408f46bd9b96 0x225c581844505c6))) (q (q (w 0xfec2f9411f91de 0x1b5e2608ccc8be7 0x143a1c8c3470721 0xd142908c5b0b2e) (w 0xa2608682888dc7 0x1b9e219810708a1 0x298a377c00706f1 0x7f450f86c90df6)) (q (w 0x1b261af813f0fea 0x1be412c8e4b10e9 0xe1439b880d122e 0x210443e86c9180a) (w 0x137c42d46c98da2 0x25ea37acc3b08a6 0x245c396870181b2 0x1c16368810d0876))))) (q (q (q (q (w 0x217c387c3850f79 0x1b4443e85231252 0x1b44387887c8ecb 0x1bd463083548e1f) (w 0x10bc525859f18de 0x1d94387885f1236 0x20ba387c7050da2 0x30340b68451005a)) (q (w 0xb60d984ad0512 0x1c3c01689310fe9 0xb636887db0e0a 0x1ef449786c910bd) (w 0x355c724816d09be 0x245c40685b718c2 0x1b2621d86d1005a 0xd5451d84df1205))) (q (q (w 0x31bc2288a8119fa 0x964364858d0b1e 0x1b440168917101a 0x13b434442598876) (w 0x7c40fe8553061e 0x1bd443e82e31966 0x163c48485ad18de 0x9f421d89170b1a)) (q (w 0x1fd4016880d141e 0x33622d6c6d104b2 0xc8c1ca80d5098a 0x137c0b38c0d02da) (w 0x115a06ac4511502 0x33646068c0b09be 0x166c219832713ea 0x342437a40d581aa)))) (q (q (q (w 0x16b42dc80d50d1e 0x203448b8259141e 0x1b443ed843b005a 0x35615083c0805b) (w 0x11b212cc4051451 0xed425f4395828a 0xfb421044c5875a 0x2da41b7800c8b5b)) (q (w 0x1b2658a84d28d1f 0x371a37ac34b18f5 0x28da382c4190826 0xb417f470f8a46) (w 0x11a23b2c80d1236 0x3484271815d07d6 0x33543ee47838986 0x1ea638787a1900a))) (q (q (w 0x162c47f8345044d 0x179c40647b98b1a 0x28a3d4c7a90f87 0x2ba2051c3b10962) (w 0x57423744b194d2 0x395463b47c793fe 0x6dc38284ea8f93 0x1f366de880c8e0b)) (q (w 0x116440684ab05fd 0x1ffc26187cc8f9f 0x170c6e347cd8f9e 0x13ac69081f71956) (w 0x1f343d4854d02c2 0x1f3e40685e70eca 0x2aec03485bf1011 0x156446288970bc2))))))) (q (q (q (q (q (q (w 0x2a4c34186850ab6 0x1c141dd874918ee 0xbfc57e84c31b8e 0x1d94474827d0f9e) (w 0x1fdc3e6880d0bce 0x1ea440185a1100e 0x164c0ae846a8e0b 0xbfc0fb87650b3e)) (q (w 0x1c1427184e70f52 0x14b42d941f7901a 0x1d942cf87c7196e 0x7dc4068dbd05fe) (w 0x31042a641f78f52 0x7dc382880d0956 0x7de3e181f7005a 0x1342382c3c90745))) (q (q (w 0x149c2d947659656 0x1f0e29182d08f53 0x55400e862100ed 0x31843b4812b15ee) (w 0x167c3fd87f70fba 0x2c5c025881f00ef 0x1a3433c862d0df2 0x30146b7873d0e6e)) (q (w 0x10ec17f88051046 0x80c50147c7901a 0x18b447480770ed2 0x1cf413e868d0cf2) (w 0x20144118c051526 0x16843e388031b5a 0x20343fd843b05fe 0x19642df88b280ef)))) (q (q (q (w 0x2f5c0e542ff8d26 0x72432d41cb963e 0x1de03b87a48393 0x19e40fe89e50961) (w 0x36ca258cae90dfe 0x295c11647c78df2 0x6ac58b829307ca 0xc443308b251796)) (q (w 0x1c1c33c863d0df2 0x1cdc13c82730d06 0x178c5498b290e7a 0x154c40387f70256) (w 0x31843b487a5100a 0x20342cf85691002 0x1f363fd87a10a4e 0xd14521868f073d))) (q (q (w 0x1d243e680951006 0x4ac59486830c42 0x325463087690f4a 0x1ff440687c10b3e) (w 0x1fec03b87a10a4e 0x1dc3e287fe80ef 0x101465e40778f4a 0x1e8641180770e93)) (q (w 0x177c2bf822d18e9 0x1c42fc47c196ca 0x1b2455e89968bf3 0x1f3e03884050f9b) (w 0x2c3a3eac0070239 0x1af42a68567020a 0x159e68185e71b96 0x2c1a35ecbb702a1))))) (q (q (q (q (w 0x16f407485d7090a 0xc442ef87c105c6 0x9cc13286870e6e 0x1e940958a9304f2) (w 0x1fdc41185670ffa 0x20342f3837b100e 0x1e8440081f70ed2 0x1ffa3b4c07709ea)) (q (w 0x1dc3b487a59326 0x1de3d280768ed3 0x167c68187c30b65 0x179c3b4880300ee) (w 0x20343d0880103ee 0x7de0da84ea80ef 0xe0a03bc0771009 0x19c1c3476986c6))) (q (q (w 0x276c2058ba48f43 0x26e04d85de8f4b 0x167217fc2ff0a31 0x32c067846b08fe) (w 0x19c03085f6819f 0x1b0e2cf86c28b3b 0x316c1a28597044d 0x258c46285e4844f)) (q (w 0x4ac60a45e58aa6 0x187e30f8bd08f83 0x32541a2868f0731 0x202c41182b28f87) (w 0x2345fe42b380ee 0x72e57d81ca8fbb 0x281a3f8c3ad19b5 0x2d9448c47f7865a)))) (q (q (q (w 0x1ffe0888aaa8ffb 0xd52400ca730e11 0x32c19248038fe2 0x201e3618c8909e2) (w 0x120a3eac00f0fa9 0x11a2405c44f1b82 0x1c9c09086a317b2 0xc52408c5ab16a6)) (q (w 0x60c411c8190486 0x16ac394868d0307 0x30ec403892e905f 0x6d4272485b885e) (w 0x26c2bd8a66917f 0x20042b948c78aa6 0x42405148018aa6 0x1dfa004c1b30012))) (q (q (w 0x24b2051c7f5059e 0x233e51080eb003e 0x54a017c02f07b5 0x2b743fa406f80de) (w 0x34fa48ac3bf02a7 0x125248bc1b5095a 0xc8a1d3c49b074e 0x6224ac50f143a)) (q (w 0x271a24ac49503da 0x12d42ec449b886a 0x40c08a8018925b 0x1dbc00187708207) (w 0x213c001885c822b 0x254e05e81ba9263 0xf641e983cd005d 0x12943ea43d787ae)))))) (q (q (q (q (q (w 0xf662188453089e 0x255e08081110765 0x25be24e84a91c21 0x17c406e84290555) (w 0x184033863f0c86 0x18fe2cf8a408be3 0x83a300c00b0c01 0x179c5cb420f8362)) (q (w 0x27062f38b94935f 0x153218cc4350631 0x10dc1ca454d8bce 0x10de2518aac872b) (w 0x151a11ac4130469 0x157447e452f8a5e 0x157608985c88a8f 0x1ba1dec3bd1ae9))) (q (q (w 0xc6c323406f829a 0x1664380048637 0x1a208fc0ef023d 0x99c05840699672) (w 0x2032133c0c30176 0x622e4c77f01de 0x8bc5474647801a 0x271e001884691fb)) (q (w 0x4bc19c49db90aa 0x1e6a4f2c15702aa 0xce42d8479b87fe 0x279403380610bfe) (w 0x168c59387288673 0xb346d68c008b63 0xb6616c82c093cb 0x1c3c4188cfd0ab9)))) (q (q (q (w 0x168448e883b01c2 0xb342db858f0b1a 0x179c42040e18ff6 0x250e4a188308e1f) (w 0x1c3c48e80e1141e 0x3863fd85a1059a 0x32a2387cd250bbd 0x2bfc35547fb820a)) (q (w 0x27f620c8e08923b 0x6d45308ab709d6 0x1b4408682d0940f 0x281c42b80031092) (w 0x2122503c4b30bce 0x8d2504c003077e 0x6d425984eb14c2 0x9b456a8b42941f))) (q (q (w 0x382411a80a112be 0x10bc22880d9036a 0x212464c87770966 0x20e211aca0910ae) (w 0x13941fb841b1022 0x3643bb82350982 0x37242288c990656 0x282442b8849085e)) (q (w 0x16c211ac4b3036a 0x266c16945b18256 0x5ac0cb810b0172 0x5fc02880551b1e) (w 0xbec107417f88d2 0x51c61a83b7100a 0x16c43bb817f0242 0x1ed42f3841b10f6))))) (q (q (q (q (w 0x2984272816f02f6 0x1f4c260896702f2 0x6d400188570966 0x5ee20989fc82f3) (w 0x21b4195854907b5 0x156432e89d90882 0x17842f188950b7e 0x23141dd88771042)) (q (w 0x168c38f871d11de 0x1034528417f9072 0x246434d86b504f2 0x16fc2ad85590cb2) (w 0x208455d85e10bc6 0xdec05984c910ee 0x5fc079886d11aa 0xeec05085e710f6))) (q (q (w 0x139427584c31c12 0x604264817902f6 0xc42b81b50966 0x104c26184e48167) (w 0x179c43d823501e7 0x2cc0da84b3141e 0x1ec103821e82f3 0xbd450385091336)) (q (w 0x270409e84370ba6 0x45c2e18a43076e 0x1fec1e8817b1722 0x179c27589170e22) (w 0x5e442b83bf10f6 0x1f4c0da80b31092 0xb8c38040b38966 0x11f42eb8aa702f3)))) (q (q (q (w 0x34842738e090b86 0x179c38888050966 0xc4248a0910f6 0x66c4e0417b90ae) (w 0x38242078b910a9a 0x32ac0bd84db0326 0x2124504887b0bce 0x1fb20bdc8570006)) (q (w 0x17843d48735084a 0x16242de886d06aa 0x346447589c11a7a 0x201406c81170336) (w 0x179c0bd84eb0e22 0x2124504887b0966 0x21ec2a688570006 0x215c0018a091092))) (q (q (w 0x3824655830682f7 0x372442d892f0986 0x179c57e84b30fa6 0xa044a7417f82f6) (w 0x66c0c9cd190b7a 0xa4211ac0b30eae 0xb8c17d88050502 0x8d46908e091512)) (q (w 0x2cc3ab84b301b2 0x8d60bd85e715fa 0x22d40d280d31801 0x327461b40d389b6) (w 0x10542e9859301a6 0x2bf425983cb079a 0x25ea069c3ad0bce 0x12cc0fd877701de))))))))) (q (q (q (q (q (q (q (q (w 0xbec40282e30bce 0x26c20bfc17f1092 0x11a403682810242 0x15d41f587771072) (w 0x34c70487830986 0x2cc3ab84b302fe 0x5ec68185e715fa 0x2cc3ab8193046a)) (q (w 0x5ee412875681a7 0x2ce069887b0166 0x31d2069caa500ed 0x31b43de417f8e5a) (w 0xbb46018a568327 0xeec10084ef0356 0x247c43a83110256 0x1e7c42087bd1c0e))) (q (q (w 0x32ec26084c30a46 0x20b444189290022 0x1cdc37c863d0d1a 0x1cf433c819300ee) (w 0x6520d2c87d180a 0x135c1d086e70106 0xd6446c852709b2 0x33f411d84631082)) (q (w 0xb0414585830b0a 0x1dc0d2885f0266 0x19e436386f90326 0x21f4602873d0e6e) (w 0x203468e8192832b 0x6d405d41a58efe 0x1b4152875f0e5a 0x364420814f00ba)))) (q (q (q (w 0x114447f83d3078e 0x1b621784a9089e 0x2a403689f910a1 0x24f4315863b1796) (w 0x381c33886770256 0x130426181930f7a 0x1a144c5406d851a 0x1d7c3968c53127a)) (q (w 0x64e0d981b70f3e 0x8d627383c909d1 0x1da211dc9f90f79 0xdfc355831f0b3a) (w 0x64a17ac4270852 0x1cb44bd4193851a 0x21444418174860f 0x8ee11d885082eb))) (q (q (w 0x1fd21dbca3510bd 0x217a0bac85f02ea 0x28e21e6c87d1326 0x1bfc37d86790e72) (w 0x734136821c87a3 0x225c38683c30ae6 0x15fc16086710cea 0xf6e5b285df0d36)) (q (w 0x1e7c03b84ad1611 0x220c33c8329195e 0x356c1ed4329905a 0x35440fa83290e7a) (w 0x230c2a383d10a36 0x16343dc887509de 0xf3442085271246 0xb43bf887d0aa6))))) (q (q (q (q (w 0x217c3fa882d02ea 0xf444694175876e 0x714194c12106b2 0x154c2cf819508d6) (w 0x148c43a887d085e 0x1fd40ba859f0b72 0x20f407782aa832b 0xfec03085f1063e)) (q (w 0x14ac32883830a82 0x23bc44b86a3152a 0x13bc46986f70dfa 0xaac53c86b6838b) (w 0x11b43c5873c8707 0x16142be84230bbe 0x9e42a18800876f 0x1e7c17b825d0cbe))) (q (q (w 0x36407485c901ba 0xd8c1db8a2d0706 0x214455981c506b2 0x20b4441814d032a) (w 0x13bc2a989231082 0x167c2dc852310ea 0x6563fa817510fa 0x71c5ee882700ed)) (q (w 0x5b40a384dd0326 0x21441ca8e4902d2 0x167c0ca877f005a 0x1de0ba891b0fea) (w 0x1da0c9c1b71c49 0x1c1c4b18b1706b2 0x21040c9875f1962 0x16e429188751246)))) (q (q (q (w 0x5d443e85530b3e 0x1de0ca877f0fea 0x32c40e2ca790e0d 0x20321b1c55305ef) (w 0x263430e879f12fa 0x5ac6d28147038e 0xd8c3af81b70122 0x6543bf807701b2)) (q (w 0x167c491884110fa 0x5fa03bc7f502ea 0x13c442d8121095a 0x2034036828d0fb6) (w 0x1fd403b80a30596 0x28c165880d0476 0x692036c7f500ee 0x1b442f82cf0596))) (q (q (w 0x2142036c7f500ee 0x335443e407795f2 0x31dc3af406d80da 0x231c29f84ec82eb) (w 0x5fe2a981fd04fa 0x23b20cac06b1491 0x311a0d2c8ef112e 0x12746114383895a)) (q (w 0x20943af43958862 0x1b3a1edc1b7079b 0x3022206c10f01fe 0x5a414c808d811a) (w 0x17ac46c44138e8a 0x5a40908a2a884b 0x10944208d571c92 0x2144036886b10fa)))))) (q (q (q (q (q (w 0x37b2212c2c915f2 0x20643b582e30516 0x21442d287290cf2 0x109444382c915f2) (w 0x23f411f44258f7a 0x35c49089f505be 0x29b206bc4330532 0x270a21bc7ff0b36)) (q (w 0x10dc45787bd090a 0x1b4435816d181a 0x11ae57c88510fb6 0x2be442888151b3d) (w 0x1b3a235c46b110e 0x19f223ec08500f2 0x1b3a07dc0fb0bfe 0x291226bc147028a))) (q (q (w 0x136e21287f504fa 0x136c276c1fd10f9 0x217c21287f50242 0xb344af888689b7) (w 0x13c616487f504fa 0x14ae218849d11ad 0x332442f82c91229 0x151e03688870952)) (q (w 0xd342a3842503e1 0x1bd4664845710be 0xd3608984a916f2 0x21ac0368153110d) (w 0x135c235885e8a8f 0x44c0b3816d086e 0x1b440c8886886f 0x130c1ba8c3d05c6)))) (q (q (q (w 0x151c212885f150e 0x14ac1a68e0709e2 0x33221a6c11310d6 0x23d46fa885f1572) (w 0x221c1a685a90e4e 0x1ef421b8375859a 0x4ec0eb85fc884b 0xb1470e8bf5026a)) (q (w 0x1a3433c88970f3e 0x1d7c394871f0362 0x1fd40fe8c4f0b4a 0x1abc195887510fa) (w 0x20b44418a871a1a 0x2a8c04641d78226 0x10de089816918ae 0x221c6fa81d710bd))) (q (q (w 0x75e2128437059a 0x5d21bac3750f79 0x1ca4490868d08fa 0x1fd440c85ab05c6) (w 0xb8c490847c82eb 0x10de63b83110ebe 0x1b9c490819f01ad 0x10bc0cf84fe81af)) (q (w 0x1d6c42f8cc91252 0x1a0c06b847d0376 0x1f6c0ba8887086e 0x75c212834d0992) (w 0xdd40b487f50f7a 0x39240b440d78226 0x35c08982c91aae 0x2f7206bc7bd03ae))))) (q (q (q (q (w 0x2c423b824f17ee 0x23f42628b670606 0xae40cf82970376 0xf3c01b8031187a) (w 0x10bc0a384d7068e 0x13240898cc9150e 0x35c0ad815d069a 0x35c08984db084a)) (q (w 0x224426b86ae8063 0x214457c885f0216 0x28343cf40378062 0x206417180370163) (w 0x21442d3872711ea 0x35e0a988410062 0x73409d8e1d0409 0xaf411582d91a82))) (q (q (w 0x192c33f810b05de 0x2f0c2478d2f0f3e 0x220c43a8ab3159e 0x1ca433c829d105a) (w 0x1c9c47a871f112e 0x82c01888510b4e 0x2c20aec2e306f6 0xb8c0ae8c4b0216)) (q (w 0x1a344af83110486 0x169c39388f50e52 0x54c3de803110a2 0xf6c43540b181ae) (w 0xb2466f86e101af 0x214457c885f09ae 0xdc3cf810f0062 0x79c26b40378592)))) (q (q (q (w 0x217c01b86af057a 0xb24018885115f2 0x217c65d8887102a 0xde018885115f2) (w 0xf32058c2c90161 0xb24058886b0326 0x1b42f581c282bb 0x2be442f815d110e)) (q (w 0x278a0aec03110a2 0x148c24781759566 0x217c036863f10d6 0x2104018885115f2) (w 0x42c3cf80d9006e 0x2c4443403782ba 0xdc44380d7006e 0xb2408784d702d6))) (q (q (w 0x217c0ae80ff1c92 0xde018885115f2 0x110c213842914f5 0x51c66840b18892) (w 0x54e01b815281af 0x195c43e8a331b61 0x23420384d30dca 0x5ac206805d00f2)) (q (w 0x21ac01b87f502ce 0x221c1668bfb00da 0x214457c885f02a6 0x9ec47c408d8062) (w 0x1d7c2038a7d05c6 0x1034185861d02da 0x21ac046814709ae 0x54c443806d059a))))))) (q (q (q (q (q (q (w 0xc44288af910be 0x3792046c0370fea 0x195c2368d091466 0x134c4cb86e506b2) (w 0x21ac01b87f5080e 0x57c02e884100da 0xb342cf808d02b6 0xc44288af910be)) (q (w 0xa644f281f082bb 0x57c0ae847d010a 0x214457c885f02b6 0xb3404680370062) (w 0x5d4435415b910e 0x14ba0aec84100da 0x9d422482e7065a 0x1b6c34688ef1302))) (q (q (w 0x2ec426a85570dca 0x21f413e840513d2 0x123c420815d09ea 0x42c3cf806d10d6) (w 0xdc3fa816901b2 0x5760188851059a 0x1d7c13d84ed1489 0x123c13e825882bf)) (q (w 0x4840af81b10f3e 0x1fd4420815b02ba 0x1b4435808d006e 0x2360188851110e) (w 0x1474123804110e1 0xc5c13082111712 0x1a3432b889712c6 0x13bc37286db0db2)))) (q (q (q (w 0x29120adc1fd04fa 0x42c209815d8242 0x56c26a848f0f3e 0x1b4435888303fa) (w 0x36b443a887d06f6 0x217c046827d059a 0x221c018885115f2 0x1d20adc0370fea)) (q (w 0xf409a86f310f2 0xc543028a450d1a 0x102c3de827d03fa 0x21f443a84ef02b6) (w 0x534046837b1b5a 0x21ac16680370fea 0x2be442f888700da 0xde0a9803110a2))) (q (q (w 0x23d44b28b4118b1 0x1c74393868d118a 0x1b1201ec5ab0e52 0xf203acc87119e) (w 0xb6c2f0403d990e 0x1c74462808d845a 0x20bc09780750486 0x1a3418a8b99190e)) (q (w 0x1ca4316867915ee 0x1d601e88190b56 0x31720a9c12b0f69 0x242c2c9859b109a) (w 0x46425c82fb08a2 0xaac1e2831e82b7 0x1eba0afc3310892 0x109c2f94175964a))))) (q (q (q (q (w 0x81627a8ba883af 0x7e62ab81f90a35 0x197a108c1330e65 0x24c6e140dd81ba) (w 0x7cc687422b86e6 0x23d45ab41f3889e 0xeaa123c6830d16 0x160441e424f8672)) (q (w 0x55c15580670be2 0x986084899e84b3 0x4b4216801d0639 0x15f43fb4275919a) (w 0xb6e0978e3e84f7 0x30ca177c4ad117d 0xc0e2d4871d118a 0x8f20c1c12b0305))) (q (q (w 0xee4347423d87e6 0x134c12183e0862f 0x2ccc4b28abb1ace 0x231447a83110bc6) (w 0x1ca438e87270d1a 0xfac5b8433992be 0x2dc21bac3cb069b 0xe821e6c49f095e)) (q (w 0x7d41ac82231392 0x1bec386851b162e 0x1f9c04b85271902 0xf3e27785530962) (w 0x4a1edc05b073d 0x9da1f0c319060a 0xa4c16e42778bee 0x24416942dd8b82)))) (q (q (q (w 0x271a1f9c16502ce 0x1a541b44407877e 0x1de03b885e881b 0x104e08b81050031) (w 0x1822212c1171191 0x167c42b443781de 0x35c00c446b8b66 0x292a06bc30b17f6)) (q (w 0x190c41e430b987a 0xdbc26183f488fb 0x1dbc131877087eb 0x1e44131878e8963) (w 0x136e01b877e89af 0x215a276c0290765 0x101c42a44f19412 0x151e2f38afc8a57))) (q (q (w 0x277a2abc06d10d5 0x106427545758c5a 0x172625985da8b63 0x33ba168c29d05a1) (w 0x6d455b84eb0832 0x1e3c00187908bef 0x18ee25c892e8c13 0x1f3a321c0710f99)) (q (w 0x4b4364464b885e 0x19fe0018af88ca3 0xaea0fbc4b303ed 0x952357c299020e) (w 0x342422846b58bfa 0xb8c50846c5859a 0x45c00c46c78266 0x155a364c63b0c16)))))) (q (q (q (q (q (w 0x12367c5b30bce 0xc3d74005808e 0xf7e17483de8deb 0x1c062f189991181) (w 0x25b2399c46d0242 0x1d1664585710af6 0xafa3b4c68304a9 0x1614682c1000a)) (q (w 0x1e523c5c1470031 0x28023cfc84718a6 0x13aa3d4c2eb051a 0x2a823dcc4ab1722) (w 0x340098017038e 0x1ee23e6c4af0956 0xaca3e9c54d02c2 0x2b2c159430b8616))) (q (q (w 0x187460681c68fb7 0x71e1668bfb0216 0x1f8a3fbc025108d 0xc3fb47ff8e92) (w 0x201625d88b48fef 0x20363f183310fc9 0x71e0d881c70565 0x15e427e84031011)) (q (w 0x178455d869b0af6 0x231444b870d12ca 0x1a24298855b0ab2 0xc5454986830d0a) (w 0x1e42404c27d190e 0x2aec1ab48118972 0x1a0c02388c50bfa 0x31d40ee81d901be)))) (q (q (q (w 0x28944bd831112e6 0x2cac50d40df85d6 0x209e0998df11706 0x3372417c89b0d05) (w 0x213620a840f19e2 0x1ec2438c00d1779 0x194c68448798f8a 0x155a448cb130236)) (q (w 0x4c323489b8956 0x261459287aa8c8f 0x8161028854915f 0x16c2323c0170c8d) (w 0x2adc32345b1836a 0x16c60da85b114c2 0x16c245ac12b0f45 0x32f245fc5e70966))) (q (q (w 0x231e35588c38ab2 0x16142be87d10581 0x21c600988708fa3 0x1ff2464cc5f1851) (w 0x2d0413c82730ada 0x2bec58f84d5062a 0x1cd436d8685190e 0x233e5c984ce8ffb)) (q (w 0x235633c8c6d0f5d 0x129e25384bb0c8d 0x34da25dc2e51ba1 0x19960338a210cca) (w 0x196c1fc85611979 0x226438d43f98d56 0x123456b83f9191e 0x22b464388c90cca))))) (q (q (q (q (w 0x25e417482e515e6 0x25e21fcc28d01de 0x12d4323456185ca 0x4ac5dc46658946) (w 0x101432187a30e37 0x23264bf87908c87 0x23b639e867918d9 0x214a463cadf118d)) (q (w 0x191a47cc8450cfe 0x229c63648fd882a 0x34044478e5e922b 0x24861758a52922f) (w 0xb2c159492381ce 0x20c40018832929f 0x1eaa4b6c6d11a06 0x178c39e867918da))) (q (q (w 0xb2c3b682b3130b 0x20e42a9896d059e 0x235439e496d80da 0x1dc442b85530bc6) (w 0x26366118b9c91ab 0x1a6465749978956 0x265c424876f0d33 0x16342cf88d50006)) (q (w 0x236c2d982b30b12 0x179c4b685271206 0xc03648d580da 0x26662f3806c92db) (w 0x16ca4cfc9070c41 0x1b4403649999332 0xe8c219884c9363 0x270e1a283951846)))) (q (q (q (w 0x21f4424800308d5 0x23bc2e38b3088d7 0x121425387fd07ba 0x17542eb812f0a7e) (w 0x6b407782e3115a 0xa3442188c910b2 0x16242cf81151be2 0x2b6465e45c78b66)) (q (w 0x159403b48ad8abe 0xacc23585530b8e 0x11ae293890311b6 0xa342b2c5531159) (w 0xedc3e38736915b 0x22b429a88b70bbe 0x25ec4df8af305ca 0x14d60778553051a))) (q (q (w 0x9e42a181d90c5d 0x14d6643853483b3 0x1f1e5a0866105fd 0x19a44b188c50e1a) (w 0x19a627785530cc6 0x261a456cbe31369 0x7344d382a705ca 0xa0439f8095043e)) (q (w 0xa343bc826d04e6 0x1cf45a08518916f 0x2a4a464c5530dfe 0x22b40fa8203116e) (w 0x76429a87790cd2 0x167c65d8c610566 0xc2a98c870a4e 0x22de16783ce8a6b)))))))) (q (q (q (q (q (q (q (w 0x4540778af71871 0xa344568203116e 0x22de0018553190e 0x88c6838e511bbd) (w 0xb8c04a89091582 0x1884188826d0ea2 0xb2e16585b9062a 0x13d429388b70566)) (q (w 0x22de33c868d0006 0xb2e27a85270595 0x22dc16582550565 0xb2e00188590d1a) (w 0x1bfc389873d0f8d 0x14d442c86690596 0x11ac2f58c870006 0xb2e277855311aa))) (q (q (w 0x19ca106c1fd0419 0x1f745208e4d000e 0xd1429084530b1a 0x167c52d446b999e) (w 0x1f1e25c8c468a6b 0x139c20a84c11c21 0x1c6220ac9ff09d6 0x9e416c822d0406)) (q (w 0xc4446082c504e6 0x1a3433c862d062a 0x1cf437f8dea916f 0x25bc4e5844e91b7) (w 0x167c21783889207 0x258c37281ca92df 0x261e2a986230c5a 0x271e19d81dd18e1)))) (q (q (q (w 0x178a251c4a315b5 0x272c60e48ed91da 0x277e2be8bc09393 0x376100820301b9) (w 0x13f24f1c36f198d 0x33b2120c5430482 0xd144f849e5822e 0x30640908c1493d3)) (q (w 0x2c2c29f8b5493e3 0x113c665832b0fd6 0xf43f449f5885e 0x27d425c84ab0f0a) (w 0x1fd42c487ef12ba 0xda201ec9f10fda 0x17ec2c3869307ba 0x25763f782410fea))) (q (q (w 0x34341cf804f1835 0x25743f583450a42 0x12c28a8201145a 0xacc39e8679058a) (w 0xedc60286e90e0e 0x11641bd8b290e66 0x167c60c8121085e 0xf43f987ed0aa6)) (q (w 0x61467d43b786b2 0x1e8c3f484fb1526 0x1e141f084ef0622 0xcac19f87eb0c7a) (w 0x332c39e8b2d1836 0x1ba4159892f089e 0x1ccc1db8c050d06 0x4842a98b2b1652))))) (q (q (q (q (w 0x1fcc2cf87ed1832 0xf62178359007a 0xcfe3948a750e39 0xaca1dbc5a70fe5) (w 0x46415940118022 0x42e08582b28233 0x7c214cc2990565 0x16342cd85b90a0e)) (q (w 0x1b1444888d708ae 0x7c615985a111d2 0x141e44183bf1095 0x145610f82b10445) (w 0xa6a0f1c1e30565 0xb34159429b853a 0xad615a82b2859b 0xaca15cc2b90565))) (q (q (w 0x44c15942b7856e 0xaee15d82b28227 0x47215ec2bd0565 0x3fc159411d853a) (w 0x41e08382b281ff 0xaca087c10f0565 0x46c15942af855e 0xac615882b28237)) (q (w 0xaca164c2c90565 0xa5c15941e783ce 0xbc617882b2852f 0xaca0f4c1e90565) (w 0xa7416a41ed83da 0xb4e14e82d285ab 0xc020f7c29d03dd 0xbec1594301853a)))) (q (q (q (w 0x1b1646b82b285f7 0xaca46bc9350565 0x2a0415948e99482 0x257654382b2926b) (w 0xaca4f8ca770565 0xbcc15942f985f2 0x27d654882b285e7 0xaca4feca830565)) (q (w 0x2b441594a01950a 0x282656782b2940f 0xaca508cb8d0565 0x306c1594a1b969e) (w 0x287e5d382b2943b 0xaca510cca70565 0x30f41594a259896 0x70e0e182b29453))) (q (q (w 0xaca515cd050565 0x33641594a3398ce 0x28de14e8c54946b 0xaca465c8cb0565) (w 0x34ec1594a399992 0x290667382b29477 0xaca522cbfb0565 0x1c44159461d8c3a)) (q (w 0x291e6ab82b28e23 0xaca524cbaf0565 0x37741594a4b9b36 0x294614e8e1a949f) (w 0xaca3c3c29d0f0d 0x2424159409f813e 0x180630082b29213 0xaca1a9c3530565)))))) (q (q (q (q (q (w 0x25441594a319462 0x115622a82b292a3 0xaca35cc6b90565 0xea415948e191c2) (w 0x58e0b182b28753 0xaca471c8e30565 0xa745874a199432 0x13e627c82b294a7)) (q (w 0xaca495c29d1255 0x37b4159463f8c7e 0x15762ae82b294b7 0xaca373c6e70565) (w 0xa7412944ff89fe 0x1ace35982b284a7 0xaca2b3c29d0acd 0xa741eb4495892a))) (q (q (w 0xbe14e802e87af 0xaca1ecc29d07b1 0xa743ea41038206 0xde01b82b28fab) (w 0x7ca018c0310565 0x342415941f3853a 0x56e0ad82b294bb 0xaca26dc4db0565)) (q (w 0xe9415940d781ae 0xfce14e83f2874b 0x19ca357c6af0565 0x50c1594673853a) (w 0x224644882b28287 0xaca14ec29d13d1 0x2e645f342b38a2a 0x25a469b4515862a)))) (q (q (q (w 0x154c28c433b8676 0x424709496989de 0x129425b864693d3 0x2c4425c87d6894b) (w 0x16cc2e385890b1a 0x1e4446a852710a6 0x13d422f897f0fce 0x171e419814d0aa6)) (q (w 0x55c092801f0bf9 0x261c48688ab1c32 0x1f5e14680ef035a 0x183410a8aa90cc9) (w 0x14841a28b49089e 0x2322306c58d0b16 0x386434a87d70cda 0x22ac097828d035a))) (q (q (w 0xc6c22447d781de 0x12143fe893d11de 0xb8c09781250bae 0x210c07781ad1156) (w 0x16cc2dd85890c1a 0x2154290828d10b2 0xb942b2460d8416 0x2bcc07781ad137e)) (q (w 0x23543068852835b 0x31e22b2c83310be 0x15943f3817f0cea 0x5fe41988550a42) (w 0x210c2d984b911a1 0x235429388530fae 0x1f9c29f87910402 0x31cc2e3897f115a))))) (q (q (q (q (w 0x2164419817f09de 0x5fe42f8553102e 0x1cd457b8b6517a5 0x214c259811f0ce2) (w 0x3bc1fc8331138e 0x13bc146881710b2 0x25fc3c888ad0402 0xa042048a4c87f3)) (q (w 0x2e440fb87510acb 0xfe4421874910a6 0x13d40ec897f0f22 0x7de42f855306f6) (w 0x217c4d781791381 0x177c1c98e1682f3 0x1a3433688c5024a 0x1ca438e833f0406))) (q (q (w 0x21742d487231862 0x154c146881702f2 0x5e642f84ab10aa 0xf021c9ccf710b9) (w 0x19ac4b186bf1806 0x175c17188a10cc6 0x16f42bd857d0b7e 0x75c1c343c181de)) (q (w 0x2f4c00f8449088a 0x2bdc48682290636 0x19e433688ef132a 0x1cd439b81fd0406) (w 0xf04459809b0e7a 0x1e44259829f04ba 0x210c077897f137e 0x21640fb885502f2)))) (q (q (q (w 0x154c14688170f96 0xe4c2f3885310be 0x25da04dc85f10a6 0x301442c8dd105ca) (w 0x7d4023821b039a 0x229c14689b51182 0x5e6048820b118a 0x1eb20ebc3bf10cd)) (q (w 0x9f45d942298dea 0x212400188568727 0x1f4671882a8783 0x171e4c087f287f3) (w 0xaea306c40f11f9 0x13aa178c29705e2 0x27fc2508a611c9e 0x12542cb8c5a8943))) (q (q (w 0xe641d180511492 0x5cc5b543998d66 0x1c340d589690cc2 0x1cdc39c863d0df2) (w 0x21ec60285530e7a 0x4ac439882910fe 0x13243dd817707ba 0x217441f8d0d0f3a)) (q (w 0x20fc64a888682ef 0x229c6d4449590ba 0x34b40a7887b0c46 0x31b233ac05d0256) (w 0xa433a81071736 0xfb41cd812b00ba 0x12543a5868f0f76 0x20fc3ec80d9089a))))))) (q (q (w 0x5dc24ac47710ba 0x444129851082ef 0x44622784570b2e 0x94e41583830f39) (w 0x5a1c1c42f11fd 0x11bc23480151016 0x162461d8a53023a 0x11b200ac383085e)) (w 0xf840a486d7062e 0x3178712 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,93694924242949546480697365),(4,1013422626637553797),(5,163),(6,119860593524869),(8,1013428127953821748),(9,119860593524871),(10,2754448323039300348119596693294435511611473973),(11,119860593524883),(12,9798992004),(14,153933305790469),(16,6896712543703496560642099014475796),(17,1333091880732368901),(18,9335079439123485098071),(22,1121520016569073817),(23,4787215711312213236697871265628213),(24,138552760541236),(26,70126147164364328548991125),(27,16912687156),(30,7933059328927930572840),(33,53330340913183),(36,1335320),(43,122060220457095),(47,1261055727171215367),(49,53332153016345),(52,1720570777503809572),(54,16913473761),(55,84632186827337429963423764),(58,66527567814681),(59,16913187028),(70,115456326757688880268673052),(76,386578382959305066761281567924922548912145),(77,64681331811054693141356569),(79,9335065904132461371444),(81,1135044007710490648),(82,626466576767606675387157069981),(87,4422080338314117699579800034803847),(88,841831266642862133021270769670),(89,139103321694310),(100,130297497092144),(103,74357276821027540949966995),(105,1153058410314539060),(106,3791270979426341988727492238173705745409024028),(107,7933005276386017091636),(110,2150190459327278751536607739977749),(111,3911164643476230258717),(112,9187491968584946090036),(121,8302025743298712567953),(124,224857241894961),(125,58488181990140042983612546060434587652),(127,84122639949876),(129,86321663098932),(131,117107988783156),(133,86321931657268),(135,84122639835188),(136,4787215709498566198806902069207093),(137,117108257234996),(138,1139528367697231896),(140,117108525670452),(141,117107988668468),(142,5756068780064155664437),(143,8458398706495535794414775813185561),(147,14456814951072598404406563834676953092),(155,11275468849),(158,77380587539285585618550941),(161,1032498819066385770107799937076),(169,6845308951),(173,9335079439123552116788),(174,10133831718),(175,56494400865979539472231711412655800324),(177,76471347276163675183022132),(186,1396233538000797721),(187,41210591393907884802479755899443937305),(188,562182030734676761189592075653068592889900),(189,9664667750),(191,633900563642056093007616581657),(193,11806461201007570575385),(194,10551956478464394240022),(199,11843224059474545426452),(200,18858385500),(201,8301863588419735814289),(202,1771072099553237975057),(204,62870636581021727692275848),(208,14647097636781151133702),(210,15385039467770273890324),(214,262474421747406887535283421209),(222,881490688558545325553915420740),(223,15089819494550180372486),(224,7382818854),(225,1153058408234164276),(226,3022951),(227,9187446908949172985908),(228,487302628465916385529830490323858858819628),(229,487342837693925946801428306417017550340162),(235,139096341798942),(236,495452590638014509),(237,13134568224772871004165),(239,10773132750418941878276),(240,10773348923201055662084),(241,95119098552372),(243,92919806599220),(244,125905424130100),(246,125905155432500),(247,774711505958502453),(248,616560638343267845764611997736),(249,5050894464706615051717605921718325),(251,633889981445948273439629811737),(252,1612345298024521769),(253,9445746396615687774361),(258,1026938368556343321),(260,11879637126),(262,162734633459748),(263,8117414155484079988869),(264,176477454934023),(275,76171514145711771711250580),(276,139102583947294),(277,532374972757682964120619630737),(278,32038784983802034472189980),(280,1013427028241186973),(282,1153045214564819104),(283,1391668916484743209),(285,138552692613145),(286,13423403151),(287,102266259734690),(288,13578406980197492211757),(290,911157118063833467322133741634),(291,176478126530639),(293,175929175703597),(294,1031448572636569773),(295,5679337159514763458467753305325593),(297,614086269422120218439755694108),(298,222122824515637),(300,3969995475882491981817564496120655240205901844),(304,5903665252851260727429),(305,8120885333),(306,1042377552306031876766913732630),(307,62871743399174749788635270),(311,21475221545),(314,6937277362911205752382561066410009),(315,500913258204175573393513694477280084017156),(317,12544339966208680501321),(323,97318457409577),(324,1013427027301343385),(328,32988905996308),(330,184667377609375752),(331,12550823988),(332,12013690932),(333,102266595065909),(334,574473397349116154738472329269),(335,77380587539282836839481501),(341,12544240880419607224340),(342,10940022939),(343,103916265185332),(344,101715899752500),(345,70124191552762044386181172),(346,846777896962129972),(347,846777896961998900),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(355,197365692940310),(356,101716168220724),(357,5050844938640680835857746122940488),(358,136901614051380),(360,101716101103669),(361,136351858360373),(362,136351858229301),(364,170428396429334),(365,1261048029516038151),(366,229252201406490),(375,8302034749398522765457),(376,842263300809064500),(377,1139514621251829812),(378,32704756601788351189812915342715224059542629457924),(379,60480052338705),(380,9445872477611964604468),(381,139100905775156),(383,520010941839332877980816897041767957332034),(384,138551149953077),(385,8121073686),(386,9076811512392852299911),(387,138548934516756),(388,191),(389,64987621964039613358063668),(393,77682819007702244307476644),(395,609134509338806237921977499794),(396,1108009218089869447),(397,51177306289150288878322039418528088070),(398,262474421489161483201370275844),(399,32039670540121858879045636),(400,9334710100518767632471),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,896299346357444709),(412,1697923587086491714),(413,102770058316503180099354629),(414,60480388079696),(415,25300942870),(417,1044947826981871749),(422,8043744301370278731862),(424,1026937276964864197),(425,611612505554079163135789662260),(426,1026932878649892996),(427,1819664263292600364),(429,123151745196073),(432,8302034753246343667857),(433,6912811025),(436,12027664488512367419398),(437,169330495365149),(438,12027736550504854511622),(442,8744738593318865789014),(443,113263121064070),(444,117661570228358),(447,108210962383546307593183300),(449,1013428127954215113),(450,56630687735839),(454,77379554490089513524887704),(456,959382182840967301),(457,6912548886),(458,1031448024424554697),(460,574473397090839219710280876084),(462,69218862422772157221511304),(466,7895895596213285339188),(467,1567305453124878364),(468,8560320698774203703348),(469,15053020595190753755202),(471,7895895594564756512854),(473,932334193106534532),(475,206724830396456),(476,119860593524899),(478,262471399174598938578800623644),(479,139102516093015),(480,139102583947366),(481,7220787912409933663549492291813412),(486,9335065932723589333078),(487,616558824511888623642839130198),(488,24092983318),(491,8449626711985977663541),(492,8080633278767754698805),(493,8560194581489681236103),(495,274854728576330451828112572469),(496,9076811512392852275335),(497,702617622667501616),(499,1116958684795543581),(500,227054990254153),(504,1108003719927685270),(505,74959304463343812181368885),(506,71939388270291888180371598),(508,5030565007033908940007373970415736),(515,1139536058171293783),(518,14942250052158476574726),(521,117108525670534),(522,633893310309003800503710384168),(526,1008921229187940551),(530,959382182841000069),(533,188022595969046),(534,188022327025683),(539,3800484189479333339161),(540,75566055071188231870718099),(554,1139527816062410804),(557,29140279599124),(559,486445391383273513),(560,222108462850101),(563,7895967656007152246870),(564,122060220711062),(565,5050887032532649207402725435973780),(567,1013428127551529110),(570,15385134047211947704346),(574,1000363149867216657154738290692),(576,122608030015634),(580,193520556793885),(584,193520556679197),(586,5030589769764146062527506447663129),(589,9335160511064878801074),(592,633900261816934025358023565432),(593,1153060608130375893),(594,121510330744989),(595,139103053660317),(600,963886878691368984),(605,2150187976193165593699170983927814),(610,1135030266232430748),(611,626472923923402158253371097256),(614,3579082728199984545812),(619,963886878959804444),(621,16911859736),(624,391851652166107156),(630,7637681711578803675270),(632,139102583201894),(633,1868003),(635,991339),(636,1139536064345776180),(639,576944441355415021356473024564),(643,66527634841684),(650,14906410533870499610653),(651,1540281106178498585),(652,886463599641378489965073776712),(661,1139536064412590180),(663,4021840609816753848364),(665,8194856082979735404881305390972934),(666,1121520016971980998),(667,4095501482570561929220),(668,1958062),(669,93700311138143062073606197),(670,1031445275242373253),(674,119696643127111071534956573),(675,1139547610023682263),(678,1139547610023633044),(679,138554371571884),(683,16913473632),(686,68916630976875146406559796),(687,6912622639),(688,32439150198804),(689,1958094),(690,7382573073),(691,5132066192780510457893617891737653),(692,1139547611433074913),(698,238054401056788),(707,9335047913926496157736),(712,77380587552798586611278025),(718,14647043593583743614985),(726,1008928926104912016),(728,9445746396616157536401),(739,1441288231475675196),(740,9445872506202488275101),(754,27716804678),(760,841887784256970507512711421961),(761,262472305979671135590367641628),(762,1769950938648330244),(763,5192853998051469877235184657637400),(764,1535767607859421204),(765,1769972931565568044),(766,1823994134176776196),(767,1842008532686258180),(768,9335083936123962204212),(769,2150190462954831009652140807471124),(770,26391030841352),(771,56630687899689),(772,1139528367697264668),(773,139102516387987),(774,123709689569481),(776,9998612718994336612418),(777,3318031),(778,3350799),(779,3481873),(780,13023761630398553096200),(781,3579060207449779937300),(782,6789122479187865673780),(783,13209264929291949719559),(784,2621457),(787,3449113),(789,3514649),(790,3547417),(791,4058770141607484588068),(792,8121016361),(793,900773256620318749),(794,3547421),(795,6789163017631221293095),(797,1139528917520195732),(798,3547423),(799,1121523864993734708),(800,3252517),(801,74356870952099676586319897),(802,3350821),(803,14631420108),(804,53174799168551011043756972159742959622),(805,74356870965571441194770457),(806,304565289076457720656460890156),(807,1771072098453726347272),(808,29319661219451688064376857),(809,120960574595205),(811,3547433),(812,14499618272979467206722),(813,1783483730447679532),(814,262472305979671133941301526556),(815,1819512527466643500),(816,1657385142790660173),(818,139103053717710),(819,270245117452124180),(820,765078984613068993639406436418),(822,3547445),(823,227052506890262),(825,574473397090807676367725953077),(828,3547447),(829,14942340130748496445506),(830,15054128489496454905885),(831,712789),(832,544964694721667089),(838,3547457),(839,8043748802220925706402),(840,17614319690372887953074616395503091756),(842,3318087),(843,3318109),(844,56630687735833),(845,32946955232168386186657838),(847,53331213467716),(848,64987400661665223802011784),(849,3514697),(851,2251609938613435822097804401524780),(852,1261048030455603207),(853,14610298737421724516418),(854,756685010740740136),(855,959370085729984564),(856,66525352632327),(857,117111142899764),(858,96717976576180674074034180),(860,1139511871331786804),(861,3449173),(862,1677901844),(863,3514709),(865,1121518367436087494),(866,990909030103982132),(867,851228161550262280),(868,1139528917520195718),(869,3514711),(870,1720571877619720230),(871,1121531562716569696),(872,1139547610023633080),(873,792313664112040562865685569542),(874,963850593599782998),(880,66526963736605),(881,9187509990133503131796),(883,120960574447668),(885,136347495620693),(886,3449189),(887,117661570228357),(892,3449191),(893,3481959),(896,7382409238),(898,8560284658432313163912),(902,3481969),(903,8188182588),(904,1153060607123234868),(906,1860053722890649650),(907,9335097462319832735945),(908,6491064351629503745803994167164934),(909,53331682910233),(912,207265190248496),(917,76472860084835697019748486),(918,138548934582325),(919,51177427936563469212387987540404125700),(920,851228161550262292),(921,9076766473646993424437),(930,495455339417305156),(932,7382769737),(933,1117012568181407864),(941,27716673567),(946,53332488618006),(948,226526508171317),(949,170430141186079),(957,1657385142521823249),(961,77379554481079565893968025),(963,702645110458195989),(965,968358042658816132),(973,1585320400853246025),(975,93095700780472947628744754),(976,12101424440460393521157),(978,436871705521209361),(979,8120885315),(980,5704687645),(988,77380587534781988608737440),(992,8120426521),(993,5132024103121147955450897218740386),(994,712735),(995,1139527817203261573),(996,24763506705),(998,1139534415615705294),(999,74356870952060642312658969),(1000,7382654998),(1001,5192923331458751030684900537082009),(1002,702645114753835061),(1005,7221379674953011108132994792587316),(1006,7785431311701242953865),(1008,9445872501804441968788),(1016,15034212557),(1019,9335079431974511476823),(1020,66524480446484),(1021,120960574529683),(1023,900812291833602088),(1024,486445391383396400),(1025,8412724226537056411780),(1026,626463553899457148871869874316),(1027,75263823593770421912248452),(1028,6778789929),(1030,7822320299544079278120),(1031,8302034753246343700625),(1032,9335047914476721061916),(1034,1548409),(1036,991292),(1038,7859069664260307075112),(1039,901161),(1041,21475827757),(1042,991249),(1043,6510272537),(1045,1116972980930379896),(1047,176477455302678),(1054,881501563282706316697627066372),(1062,68010121084113462272213138),(1069,9187478468785342161058),(1080,981900731069595794),(1084,15033172055),(1088,20804460563),(1090,14094452012776959737966),(1092,227056064061513),(1093,1540287703248683087),(1094,626473226892776360600414953525),(1095,2892057),(1096,990909028358987828),(1097,1261048029516038161),(1098,3129427),(1099,3416421),(1100,3023205),(1101,1121520017106182240),(1102,1135044007711441049),(1103,11363577188362316300313),(1105,3383639),(1106,1002816059322052934992117514246),(1107,3383607),(1108,20892398829588),(1110,495452590638014502),(1111,1720545495380197401),(1112,153937466564628),(1113,25636585575),(1114,92361661292567),(1115,15975357806022251192342),(1116,25638125590),(1117,2809878),(1118,202317387923473),(1119,9335174021313736188049),(1120,20804182038),(1121,6510215247),(1122,3383679),(1123,123325043899433446640549954),(1124,15939455109795001581640),(1125,968391031362986036),(1126,1540278906014392345),(1127,7382769756),(1128,1153060609405583580),(1129,1612349146651205702),(1130,136904298537032),(1131,9445872513898733871156),(1132,1153058407294894249),(1133,28991873094),(1134,9335169515514951745656),(1135,7382859824),(1136,1153058409375014964),(1137,76473007604735745788543028),(1138,3137889),(1139,67077122302032),(1140,1121531562715979828),(1141,9445872497405590012092),(1142,60476696551449),(1143,3416405),(1144,154484739457046),(1145,8707894651363880632489),(1146,3514721),(1147,262463237855234218180017823750),(1148,123159665344608),(1149,210562987032656),(1152,999917328266346631),(1153,567044548113797287115417255976),(1154,233653469503536),(1155,2629943),(1156,1112492474402766900),(1157,959379434061930644),(1159,3137905),(1160,6913040425),(1161,9150274193224595308596),(1162,227052708159513),(1163,3579082704007037354001),(1164,262470492037476332793191841836),(1165,140754200223928),(1166,46525130010744942251767831227258888217),(1167,843814),(1168,391842306585731092),(1169,47832312815641),(1170,7933005284632488460420),(1171,335902),(1172,136904768676024),(1173,74960817127884703157878837),(1174,9335178530960543686844),(1175,120960709206164),(1176,1139547059529613432),(1177,633901773896644841369205645522),(1178,959382182505422900),(1179,1139527817807241364),(1180,6510215216),(1181,8276169015705129729179692703490114),(1182,3416373),(1183,391846156487073817),(1184,9445872513899338244253),(1185,116561655029832),(1186,6510313489),(1187,3557007382),(1188,6912548872),(1189,1445702215133593620),(1190,3137857),(1191,136901614182452),(1192,77380439965325850861445172),(1193,554660008236449403129098764424),(1194,274853518764904977228000968708),(1195,7859245309593845407878),(1196,3449209),(1197,1139534415614607388),(1198,968391031027605556),(1199,991280),(1200,8449622213886123122823),(1201,3383655),(1202,3129435),(1203,1139534415481462938),(1204,108210888596571662492221512),(1205,1008859098793811993),(1206,136904297865301),(1207,9187491976835310936265),(1208,27716673558),(1209,4026941478),(1210,222122824515613),(1212,32988906012692),(1213,4026966036),(1214,3557007380),(1215,3557007385),(1216,21475328041),(1217,9187433413538822389784),(1218,900780403445899289),(1220,3375164),(1221,21475328017),(1222,77380587633858431631900873),(1223,5497566633712541106244),(1224,8560320698775009566884),(1225,6912925769),(1226,3449161),(1227,77380587633861180410970313),(1228,136905708339425),(1229,837766848812695697),(1230,1819512527667970077),(1231,2547729),(1232,7379400274594278998037),(1233,9298203974172413624516),(1234,76171071437359852419358856),(1235,169328817643556),(1236,3449129),(1237,6198808653876867432469),(1238,1026935627428962436),(1239,9335174023513430990996),(1240,136904298897592),(1241,702617622667501589),(1242,20804182054),(1243,1139514621251829917),(1244,2547834),(1245,8188076124),(1246,53332153073686),(1247,3557138452),(1248,9335174023513430991036),(1249,574473397533615127272243871880),(1250,3539047),(1251,30528992889942942473682949),(1252,8449599697538193727694),(1253,1031444175731146949),(1254,954829647295184921),(1255,193520556802121),(1256,47833453862943),(1257,2621481),(1258,5838905366),(1259,5838905369),(1260,12544240884268099321929),(1261,1139536064413335652),(1262,626466576509383791248390987924),(1263,60479649841235),(1264,2621617),(1265,7933032307332046069895),(1266,7859069666459330330664),(1267,7382769681),(1268,59243416400322270162124933),(1269,1135044011805704416),(1270,3579051196404717559828),(1271,1950181790396620825),(1272,6896653167013176953948890064257076),(1273,5192923324204827119539711298215989),(1274,8449437545956878884916),(1275,11363577184513824161817),(1276,46732801204249),(1277,1387164214594281513),(1278,1022420481855488052),(1280,1022418281489924148),(1281,170426852696089),(1282,3394583752915957235732),(1283,77380587620352029118365748),(1284,1032498819066385770107799896116),(1285,391858252255797268),(1286,193520556744733),(1287,77380587521265688409940052),(1288,1026937826451808308),(1289,9298271529816292950212),(1290,26389956968468),(1291,14361501719),(1292,8707894651364685422644),(1293,77380587498732847335899188),(1294,7859069662060276514856),(1295,959348637736091676),(1296,8449599694788474642484),(1297,463924093772226582),(1298,8449455555407921709108),(1299,176478126571600),(1300,7268863942936511954996),(1301,9335065929424986906676),(1302,60479716868155),(1303,120960977641668),(1304,9334881253798960111668),(1305,689132665597231156),(1306,7859141735599247138868),(1307,70126147096801535897665589),(1308,990910129816936500),(1309,1153060607525888052),(1310,175925887311889),(1311,116554071703575),(1312,9187523500929902125108),(1313,139102919499972),(1314,7932928701997742448692),(1315,7859213796492155445300),(1317,8117526774614707970100),(1318,7382630448),(1319,1112492474402897972),(1320,8264825944947502260245),(1321,5756068781163868618805),(1322,21475270685),(1323,2150128559605231334346751075393563),(1324,24093081703),(1325,7859159753297231028276),(1326,950360687451996212),(1327,1121531562515046584),(1330,14362534021),(1333,226506777952304),(1335,70125113957525223174881425),(1336,12618969118932506058783),(1340,3383399),(1343,14227988564),(1348,9445872500153832145056),(1349,1013430327111630998),(1353,901168),(1354,13134568225872584286281),(1355,1612349146651205670),(1356,3088487),(1363,1139534415078768788),(1367,1130533264211607716),(1368,981899631423717575),(1370,170430141087775),(1371,9445746393866841620625),(1373,3129403),(1375,6493974569610130817105),(1377,102762421323924269040902169),(1378,1477234008990973960),(1379,3394583752915957219336),(1380,26389956952072),(1385,15384967400829514850324),(1387,1787965337627713540),(1390,991273),(1392,1139540462862303411),(1393,53329870970909),(1394,138003139313814),(1395,1261030437598470149),(1397,210027524907033),(1398,463918595274252313),(1399,3023129),(1400,15301640233),(1401,6510305365),(1402,9150287705672744869909),(1403,20803952659),(1405,193520556793941),(1408,130307430523052),(1410,207263780880409),(1411,414377897042845716),(1413,544994935452770372),(1414,7674777890300112208007),(1416,1139527817807634633),(1419,196819494412358),(1420,1612425019396128869),(1421,193520556802127),(1422,202326045212752),(1423,193520556744781),(1424,9076807008792956420246),(1425,24696938576),(1426,170427658002457),(1428,3383318),(1431,210014908588079),(1434,3129451),(1435,210027525054511),(1437,76473819383094721889534152),(1438,170427591024662),(1440,3129423),(1443,15090882344060360769542),(1444,8449626716386238996644),(1445,708183307841960762837047574534),(1446,17614157431096058850378155918396276740),(1449,66522131382292),(1452,108312969494662),(1454,1265537886321950728),(1455,1720568578346590287),(1457,9335169523762027266236),(1458,25636487227),(1461,12064648055249806393410),(1462,1044945627757215825),(1463,3129595),(1465,3383418),(1466,999484),(1469,32987026735124),(1471,76473265944715673285705885),(1472,2629654),(1474,13245091034087286947865),(1475,8120557590),(1477,8412674679794329354372),(1479,53332018438169),(1484,170432422879279),(1487,6510157865),(1488,414377897042878489),(1492,15301156889),(1493,2751717401),(1494,32988905996310),(1496,495449291499372592),(1497,56628070391830),(1498,8560221605838304977032),(1503,436899747094741012),(1505,193520556695625),(1506,66526963794000),(1507,1067478469435760772),(1509,157232243351566),(1511,170431214927919),(1513,421967749342159459622477478531062644752388),(1515,13209454080476299665487),(1517,13422428227),(1519,8449568166842304110745),(1520,193520556646417),(1523,1819630178432040989),(1524,1139547611433017528),(1525,1139534415078654100),(1528,1585320400316342301),(1529,12101519022649973981192),(1532,1603411766250586180),(1535,74356870952117275618099334),(1536,1121514518138241171),(1537,1612345298024783945),(1538,3129447),(1539,30528956027997586645917716),(1542,828750302635262087),(1543,626467786025512740781800366233),(1544,1612345298226176079),(1545,8560221605838170685575),(1547,25636266063),(1548,1108003720128938134),(1550,120960709206212),(1551,792313664997628419433094881326),(1552,1153058410315161801),(1553,1031445275242807497),(1554,5839167513),(1555,9445872506202488479932),(1556,12544240884268099248148),(1557,262471399174598936929398964252),(1558,990909029164490905),(1562,8120606742),(1565,120960574963845),(1567,11843246591219194896409),(1569,188568324751382),(1570,96717976684280812919078941),(1571,990909029500035205),(1572,29058572317),(1574,8302025743298712903840),(1575,8120508433),(1576,175928101806101),(1581,1031441426750709908),(1582,9335178530960543547549),(1584,1121531560635736217),(1585,794641),(1586,170981440938022),(1588,53332488216601),(1589,83571004596248),(1590,170427859329049),(1594,4026941462),(1595,21475172369),(1596,170431214952489),(1599,130307430326444),(1601,623991905946996016830192525476),(1602,6913040454),(1603,67),(1605,4058770140507771895876),(1607,202317320953929),(1608,1387137825643929620),(1610,1139528917520589001),(1611,1139527817807241369),(1612,1139528917520195737),(1613,9113736533434445668516),(1614,138003609215111),(1616,1878068121400131637),(1617,1031441426146295955),(1618,1031445275242733716),(1621,1153060607123661005),(1622,7674750867053080682629),(1624,202317522083857),(1625,138554371571901),(1628,202317522141225),(1630,7382769744),(1631,70126110207819734737518663),(1632,990910129816969369),(1633,62871706577752443885592712),(1637,1031445275377049801),(1638,1108007568822427798),(1639,1031441426146336915),(1641,843824),(1642,843817),(1643,1139534415078768836),(1653,56631359103049),(1656,1013429776953188487),(1658,262463237855234218179547938820),(1659,991335),(1660,47831977345055),(1663,13134536697925339783204),(1664,1261030437329993745),(1665,1139547610023649464),(1670,1031442526463664276),(1672,23624032353),(1673,8449599694789079015572),(1675,15906668685),(1680,1153045214430617760),(1681,6912704529),(1684,1139534415213011092),(1685,9150490359409638965264),(1686,74960817064825511073480744),(1687,123314344747336099095494722),(1691,11363649242107861958661),(1694,1153060606586691772),(1700,1261055726097432584),(1703,1603336999258398788),(1704,196819494387759),(1708,122060220211335),(1714,1022438075987951764),(1715,23623114829),(1717,9150292209824074612856),(1719,6913040422),(1720,252559716987521837668862312452),(1725,60479649685552),(1726,1657385142522028080),(1729,262470492037476332790507159556),(1730,6912647209),(1731,9335047910074916995096),(1733,1116958684124225559),(1734,954848886466486293),(1737,3129391),(1740,990909029500002437),(1742,2150175605558518084890695901233196),(1747,66526963793937),(1750,1121522215726686392),(1754,227056063782953),(1757,6913007696),(1759,5838864415),(1762,991270),(1764,1139534415213011140),(1765,1139534415213011077),(1767,1842030525804879918),(1768,262474118076930293647676858374),(1770,8560226109437932413073),(1771,274848683283127074027672223748),(1773,6913007689),(1779,5838807065),(1781,210030746722374),(1783,7382384662),(1785,6912925721),(1789,1639370194458222636),(1794,202317052379177),(1797,15385039471619370270793),(1800,981897982156013608),(1804,1819512527668027438),(1806,1603338098971279396),(1808,725163654659670032),(1812,1387164214124494893),(1813,1013398437112283152),(1814,1657381293090275375),(1815,1603411766250340388),(1816,55617081744409742328144007),(1817,8264843990133075779605),(1819,9150598490336890331256),(1821,1116976278525370391),(1830,8560253131035562279046),(1835,1112516666678870180),(1837,1121531562514907305),(1839,193520556802065),(1840,1878122546353291284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692195 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab41dc84c10905 0x16240a4832308de 0x2a2c0094149862e 0xe32009c37308de) (w 0xb7c63f85d90bd2 0x6e20bec17d0466 0x14e41178269015e 0x191c3068c4d07ea)) (q (w 0x13c029817d0906 0x113c0a4801308ca 0xc5c2c4859f1876 0x5261c18ccb085e) (w 0x5c26080151999 0x3c37380cb08de 0x4a007c1490706 0x1242278323028e))) (q (q (w 0x10bc0a68d990202 0x30d43be40158706 0x1d744cf8c6c8093 0x11944078c350f76) (w 0xe0c00981210092 0x5400780110b3e 0x3c0828c470032 0x3c0828317002a)) (q (w 0x11441c1842f002a 0x33dc443400f885e 0x12ac00b896f10fa 0x4e00784a9093a) (w 0x11341cd8d5909d9 0x15441818886802b 0xd1c00c805307ea 0x130c090801508a6)))) (q (q (q (w 0x1834347896f08de 0x12ac217800b0c8e 0x4c00784a9093a 0x127c257868e801f) (w 0x564e688428027 0xae200bc1b70c39 0x3f41d740498b1e 0x8b2029c16702d6)) (q (w 0x19e418888c105b2 0x15fc38741018d1a 0x36435e414998ea 0x165c38b864682fb) (w 0xe8c1cf844f07d6 0x34da0dcc34507b2 0x1b540dc88550cd2 0x217c3c8860b0972))) (q (q (w 0xb3c3b882eb01d6 0x9b440b88590446 0x235442988570036 0x149c421837b051a) (w 0x1e44305885e8373 0x6e404186d505d6 0x21520dcc8430036 0x7345e986e31c52)) (q (w 0x25ec15180d901d6 0x205c42c855316ca 0x31d409289730402 0x23144538857051a) (w 0xc44342893d0d06 0xcc12b81ee84d3 0x163472b850b08a6 0x204442f40338b16))))) (q (q (q (q (w 0x73433342ad85d6 0x172c42f42df8fce 0xd1429085130607 0x16cc06c82df1086) (w 0xd140f982ad0066 0x3932019c8430a42 0x19cc37180070056 0x210c1a285210066)) (q (w 0x172c1ea82268067 0x16342cb85b30a16 0xd142908c5b08ae 0xc0c22742279086) (w 0x162c2c6850b05bf 0xd1429085b90b76 0xb7c2d943039086 0x264472b85130b2e))) (q (q (w 0x89c18182b105bf 0x89e42183450a42 0x210c1a2852105bd 0xf641e4834c8563) (w 0x85472683a3073e 0xd1401985b918c2 0x142a019c2b11086 0x165c1d1839f06ea)) (q (w 0x7cc517844f042a 0xd142dc82b10066 0x217a019c2271086 0x7a428941f38bce) (w 0x12406942158a4a 0x172442f4227859a 0x27ec17182eb0f22 0x7cc22f82370a7e)))) (q (q (q (w 0x8de42a88570fce 0x271c35f831f088d 0xf741b580f50cd6 0x121425983cd0f22) (w 0x216429f85410ba6 0x5e43a842b1851a 0x2004374826d0502 0x80c10082b1152a)) (q (w 0xcc42a988ad03b2 0x179c5f488430b12 0x2354167885f005a 0x215c42a84ef046e) (w 0x2d94326417990ba 0xfec20088c51166 0x322c374827304f2 0x13bc1988a951002))) (q (q (w 0x281c5f442378aa6 0xb8c42f85e70563 0x226467f42df859a 0x89c3a881cd1962) (w 0x154c46a84ef0326 0x63a0c9c2cd10ae 0x3643d7831114ae 0xf3412e83dd0326)) (q (w 0x23443c882f3090a 0x179c5f4809f140e 0x14fc2a0854310be 0x205c3e58859046e) (w 0xb7c46a885510ae 0xb4421418f859a 0x1f9a016c2cd031e 0x215442b802d1222)))))) (q (q (q (q (q (w 0x215a016c85d02f2 0x154c632417999aa 0x5e43f3418f936a 0x148c0f985ba82f3) (w 0x21740168179059e 0x64e6ed8856805b 0x21520f9c02d10a6 0x7cc41982cb0c02)) (q (w 0x2174016885310ae 0x19e429d41f38876 0x178c549873d04da 0x20cc29380970aa6) (w 0x64c42e82cf10ae 0x217c016885303e6 0x7ce1408d7a8327 0x4040d8812100a5))) (q (q (w 0x2b8c39e82e90f22 0x1d443d78c050086 0x21640c7820103e6 0xb3c2a9802d10a6) (w 0x2ba029c85d10ae 0x158c1f78431075a 0x2b40f4826b1716 0x52c5328e31040e)) (q (w 0x119c0b4822f0506 0xc240dd8113148e 0x291c0b1846702da 0xdec02984550226) (w 0x64c421802d0f96 0x14e42e885f059e 0x149c60783cf10a9 0x64c42180531066)))) (q (q (q (w 0x2174167885710be 0x14c40f87e680a7 0x2064056c8570aa6 0x52e2e8854e815f) (w 0x1d44090807902d1 0xa6436a8c4f0582 0xadc3f381ed0516 0x1ca433c8a25057a)) (q (w 0x257a03cc0ad0b4e 0xad414582bf0c6e 0x1ca433c81e900fe 0x1e41d280ad0b4e) (w 0x1f9c56e80ac80f3 0x169a03cc2e300f2 0xa6415b41638672 0x1e603c80ae8327))) (q (q (w 0x5a2057c10d18b5 0xe20f9ca6505a6 0xe60f5851104b6 0xdc44ab81f30649) (w 0xd141cd83a30a42 0x10bc66787dd17be 0x52c15d41eb8016 0xe40f581ed1432)) (q (w 0xdc44ab8325194a 0xe6c2cb859b075a 0xd14667800b0fba 0x288425a80308073) (w 0x333c01c843110e2 0x7bc12689528063 0x12a41ea81650a22 0x164377844b096e))))) (q (q (q (q (w 0xe6c217837900aa 0xf5c00587dd068a 0x10c401c88710062 0x52e5ef8597199e) (w 0x36439687f9110d 0x32940178c2d0a92 0xe443880310296 0xd145ef83a30a42)) (q (w 0x2c3ee84310b2e 0xf2425f4031999e 0xa7429088868073 0x10c4018884d0072) (w 0x153a0a5c00b199e 0x2d2447981e50796 0x7ae0188597068a 0x52c086846b110d))) (q (q (w 0x52e0f5842f0016 0x15da006c3eb0019 0x1694392870d0aa6 0x218c3a9827f03d7) (w 0x21c42088bc50fd2 0x21341fb84850792 0x333c218800b0062 0x7e439741ed8296)) (q (w 0xa940e781d30b06 0x9c471641cf8552 0x258c39681ce83e7 0x169c394871d0cda) (w 0xec44187f510fa 0x3294616832701b2 0x321c1a281ed1b32 0x52e0a58ccf0016)))) (q (q (q (w 0xe7c1e583eb10e1 0x165c1a2852511e6 0x333c00587dd0862 0x1c5c00641ed8062) (w 0x362cb839f146e 0x19941e581111259 0x7e6218859310e2 0x1d42088c1110bb1)) (q (w 0xefc3f387910d02 0x28f46da8682844f 0x21ec3ae8593111a 0x12e421782270fe6) (w 0x1c82088c5930222 0x1f9c3a885a504fe 0x1f242bc4227877e 0x89c3f9875d04fe))) (q (q (w 0x7e420881110a7e 0xd140a5800d0a42 0xc41fb87dd085e 0x7b466784310016) (w 0x1eec0fe8cf8801b 0x1d7413f887b015a 0x9f40f541118fe6 0xfdc5e287e910c6)) (q (w 0x21c42088111090a 0x288408983c908d6 0xc442681ed001a 0x333c0058431085e) (w 0x1f9c15681ce801b 0x108426283bf09e2 0x19b41fb83c91646 0x1c3438e89630e52))))))) (q (q (q (q (q (q (w 0x1d7a018c5a50e4a 0xdc4332886b1b4e 0xec24280310736 0x33c458686468063) (w 0x308c1a283950952 0xe4466780190102 0x10445864111801a 0x1994267886a8297)) (q (w 0x169439388f50296 0x121406c8c870062 0x11dc01c40318102 0x278c234839b0cca) (w 0x73e040814706e6 0x2dc11140318062 0x79405341eb82d6 0xb844cd821f0172))) (q (q (w 0xc040f581610612 0x268c23d84790b32 0x16402d80550842 0xe7c26283c90072) (w 0xc42928c0f17be 0x20462d89350016 0x333c00c8111039e 0x340578c230722)) (q (w 0x31844434031868a 0x303c5ef83c91426 0x6408881cf0a4a 0x2bc6118391199e) (w 0xe60188345001a 0x221a053cc21110d 0x17bc05341cf913a 0x199450981cf14be)))) (q (q (q (w 0x2bc088838b07d6 0x308c1e48031068a 0x199444340a7801a 0x7cc1758098839f) (w 0x1b9436f86350e1a 0x1d743dd887f09a2 0x1fcc0e783dd0822 0x1484434887b0f3a)) (q (w 0x321c1fb80a7073e 0x121462d80d9126a 0x6408880310102 0x2bc6118391199e) (w 0xe601c8345001a 0xe6c2908371039d 0x20401880390746 0xe441a28ccf0032))) (q (q (w 0x21c2006c00d1846 0x328a018c4330862 0x1f40a54039820a 0x26625c88868103) (w 0xa340fe88f1029d 0x364696887b0266 0x332c22b853d10ba 0x1741a280390132)) (q (w 0x1d7204cc00d0efa 0xe5c1c783f9128a 0x12e42cb88691346 0x316c4858485095a) (w 0x26408c803908ae 0x262c6954039868a 0x18ac34582eb1302 0x1e7402e80e702ae))))) (q (q (q (q (w 0x266006877d0072 0xa0469686c70d5d 0x1fcc695808f03d2 0x29e02e800d0efa) (w 0x340405a81891cbd 0x1a2c313861711ea 0x102c13e86870d12 0x61c30c8e5e815f)) (q (w 0x2d2082c40b0316 0x245c314818d0c2e 0x2bc4c5810502ae 0x3ea057c27d0816) (w 0x39432a813111ea 0x73414a82130c9e 0x21fc414843b0d5e 0x2d6062827d0efa))) (q (q (w 0x2b9c0ab805f01f5 0x1a1c345862711ea 0x31405a82e31302 0x1d74044807d1056) (w 0x20a421d80a7015e 0xe43ce805d10fe 0x17e04c800d0efa 0x1254234836f039d)) (q (w 0x1df4065885d06f6 0x21746868ccb001a 0x5dc6ac408980be 0x332c01480890032) (w 0xdec02f885d1a1a 0xe601c800d0efa 0x4cc0fe8b5d029d 0x1f443d875d04fe)))) (q (q (q (w 0x3640148d2d0032 0x217402e800d0efa 0xa601c8869001e 0xd140148beb110d) (w 0x221a014c03910d2 0xd14014843319ae 0x3ea014c03910d2 0x1b644588ae701b6)) (q (w 0x41c00c40398c46 0x2eca02fcd0d1196 0x21ec3f9827d0266 0x183442e83990a4a) (w 0xd140058395001e 0x282a03ec00d0efa 0x115c22780d90846 0x1df4665885d068a))) (q (q (w 0x221a044c359001a 0xe204cc50516c6 0xa2c09981fd0cde 0x21fc4148099056a) (w 0x1fcc13e873110d2 0x149401d879d10f6 0xe7c41580d90232 0x22435984571122)) (q (w 0xd1421d8ccb10ba 0x1f4014800d0efa 0x346f3877c8073 0x7f40ae846880fb) (w 0x17c1b9887b092a 0x9f403e885d1a1a 0xe4006877d06f6 0x238c1ea89a480fb)))))) (q (q (q (q (q (w 0x1f43f98525042a 0xe601483450072 0xacc08d83db1055 0x32cc12882bb0d5e) (w 0x20aa03ec3d50a9e 0xaec357811b1826 0x166403e85d111ba 0x14940f482151692)) (q (w 0xb5a03ec029068a 0x1f4044c039001a 0x20a4099860280fb 0x1e7443d877d10fe) (w 0x217400680d90232 0x2d2204cc07d1996 0x2646b2808903d2 0xb5a044c07d068a))) (q (q (w 0x22443489c30a4a 0x34005803900fa 0x152444340398052 0x2414344402f805e) (w 0x14fc175827d0b8e 0x6412986530a22 0x10cc017803106e2 0xe6c01c8c230b2e)) (q (w 0xe8c29287f310f6 0xa443483950c1a 0x12ac443402f868a 0x9d2017c869005e) (w 0x3471d40318a2e 0x1b94688839c80fb 0x74270862d06b2 0xe4075802900fa)))) (q (q (q (w 0x1f6017800d0efa 0x1fcc03281d30529 0x1df401c80eb00fa 0x294c350407d801a) (w 0x332c46e84b906de 0x6c03e885d1a1a 0xe4014800d068a 0x2bbc0a7407d910e)) (q (w 0x1ac13f81210aee 0x1fcc3ae84690aa6 0xfdc20883ed10f6 0xdbc1cf839b0a4a) (w 0x343466580d911ba 0xa4006877d068a 0x6440a84029910e 0x121425c879d01ce))) (q (q (w 0x1df401c802f110e 0x11cc621406b801a 0x288c6b383bd0062 0x1eec09684cf09a6) (w 0x21fc414843b0302 0xa442e887b005e 0x343be86d90c46 0x262c09881268063)) (q (w 0xbac0a881571302 0xdec018879d01ce 0x1df403e80391052 0x1a0c014885d001a) (w 0x36430d40318c46 0xc7421184031a26 0x1eec466842d08ba 0x1f443f806b0856))))) (q (q (q (q (w 0xa442e887b005e 0x343be80311146 0x1df4014885d1b16 0xd9c5a54029801a) (w 0x1cf4231863d06ca 0x154c60288bb0fa2 0x9cc32f8613027e 0xc5417382ed0502)) (q (w 0x1fb43f787a30622 0x231460287ec805f 0x1ae2d2871d0063 0x279450e8ae30f09) (w 0x22647d8c0480fb 0x24bc2428099880a 0x1f8c3d187ed00fa 0x1ab45298c00814f))) (q (q (w 0x372c4f28a1d103a 0x1ac3f9842f154e 0x2bc05387e8815f 0x321462d87ea814f) (w 0x3c3f4803d00fa 0x1e8c21787ed014e 0xd14040858680fb 0x2a4c3f581371996)) (q (w 0x1fb401e8553190a 0x154c3ff803d80fa 0xc1448140818fda 0x10bc04087e90a8e) (w 0x1f403587f30b3e 0x51c32187668103 0x15a41ac87e908da 0x2043f5852d190a)))) (q (q (q (w 0x1fcc2cf807d0fda 0xf43f1842f00d6 0x44c0f8403d8fea 0x20609f894680fb) (w 0xba053c5e70fe9 0x1fb4602873d0d1a 0x1e8a017c03d0fce 0x12e43f6807d070a)) (q (w 0x1f9c3fa802f0f0a 0xbe03587f3007a 0x1fb40178df30ecd 0xc52017c03d0fce) (w 0x15ca01ec1b5026e 0xba413c82a30492 0x9e4125857280fb 0x1e146e781c6815f))) (q (q (w 0x13446fd848f0e06 0x18843a383150ade 0x14fc2ed85e70fd2 0x19fc3f384f50fde) (w 0x2bc3fa802f0fca 0x11c470840b585c6 0xe8c60f836f0682 0x1484049863f1baa)) (q (w 0x100c20283fd0fc6 0x3161fb87df0fde 0x1fa42f381b709d5 0x15cc1fb8137018a) (w 0x1f9c3fa80b50ae2 0xc4401787e50cfe 0x22da05ac68d0ece 0x2d43ef87ef116a)))))))) (q (q (q (q (q (q (q (w 0x1c3447a891f0402 0x301439e87390e76 0x2d667b87f30aa6 0x15fc171889f05f5) (w 0x224a062c5dd110a 0x2d43f640cb81de 0x36e4528514816b 0xdda002c0ef0009)) (q (w 0x3ae2cf85350632 0x17ec2bd86930a31 0x34a07dcb650bbe 0x1fd4069c5e70f52) (w 0x1e1401787e50b3e 0x44633f87e6820b 0x41601787e5020a 0x1bc08ccaef1961))) (q (q (w 0x11a455b81210e8e 0x154c3f18ab11c22 0x1be11a84e90fda 0x1ba075c3b501d5) (w 0x1f9408880eb014e 0x4143b389ab005e 0x1f9a037c02f0fca 0xbc3f280a792da)) (q (w 0x130c3e687f4820b 0x41605a8477020a 0x49e0178ba10fc9 0x49c3b387a90385) (w 0x1e143d1802f0fca 0x1f9405384df090a 0x2d4082806f005e 0x1bc03587f280df)))) (q (q (q (w 0x1ac25987f480d7 0x11c460406b816a 0xc436c406f936a 0x1fa424284050996) (w 0xc605a87e300d6 0x233a035cc3f0621 0x1fb42a980b5090a 0x416290863e814f)) (q (w 0x1f92093c57d1165 0x22ca096c02f0cfe 0x167c2b441318e6a 0x2d4c3f941378a42) (w 0x38442378121026e 0x12cc257849f1356 0x2d401787e50fea 0x29c3f4812d0fce))) (q (q (w 0x32b20a5c7670062 0x11bc0a286ad0692 0x127c0098e11081e 0x258405a87bf095e) (w 0x1f9c05387e90296 0xc63fa8031025a 0x1b62053ca99076d 0x367426940b594f2)) (q (w 0x1ce41208b651b26 0x72c4b186fb0e0e 0x225c05a8afb163e 0xbc3f287df0fde) (w 0x154c01887eb09de 0x1b6c37b81ca8297 0x1fb427785530296 0xc43f587df0fde))))) (q (q (q (q (w 0xbc3f2837b08b2 0x57653c86828297 0x179c3f68415007a 0x52c3f487f50966) (w 0x15642df80d4807b 0x17840348895045a 0x364c18888230bc6 0x23bc44b88c51576)) (q (w 0x1ca438f871d0d1a 0x52c01e87f30b4e 0xc43f587df0fde 0xf60c0802f0fca) (w 0x225411682a10555 0x1fbc188882300d2 0x23bc394868d0fbe 0x364c55d871f112e))) (q (q (w 0x1f942d5871d118a 0x60401887eb005e 0x17ca034c03d0fc6 0x2f8403940d5880a) (w 0x1ce07185f50c1e 0x1ca0a5c0f70675 0x101456283810082 0x1f8c6ed87ec8083)) (q (w 0x15a43fa4073807a 0x167c03981778fd2 0x1fcc01e80310a5a 0x2fe42ec403d80d2) (w 0x2fca034c5bd0af6 0x20f4000801f06da 0xeac32c86450d26 0x62c08cff084e)))) (q (q (q (w 0xbc3f2803d0221 0xbc06987e4807b 0x1f9c2cf803d0f0a 0x2672039c7f5025a) (w 0x5244b48d510d2a 0x11a41ee812107a2 0x13bc27180130f9a 0x295a009c55306f6)) (q (w 0x18f45e581ab07ca 0x9e40958c850776 0x1e8c70882010e7a 0x130c6b78c051526) (w 0x179c2a3860d0026 0x1efc3f785530fea 0x1fb401887eb0fbe 0x1cc3b3812d0fce))) (q (q (w 0x2f9a009c03d0f0a 0xff434683690d2a 0x1344139873d0096 0x334c6028c851ade) (w 0xc43f587ef016a 0x123c096837b0fda 0xf43c2802f0fca 0x18fa009c0130fd2)) (q (w 0xbc3f289ab01ea 0x4b43f3803d0f0a 0x1cc4f6817680e7 0x4c3f1880d0a5a) (w 0xbc3f280310fd6 0x1f9c2cf803d0f0a 0x3a412c4013825a 0x4e00980a6805f)))))) (q (q (q (q (q (w 0x1fb2018c8950881 0x10dc41c40138026 0xf641888d50fc6 0x1dba039c4c10e95) (w 0xac2053cd8d0f0e 0x79c19040b5929e 0x28cc15b82bd0532 0x3742069c0030592)) (q (w 0x2ad45c382ed05ce 0x1eb409f881914e2 0x27c2069c0d30076 0x23bc1988a09037a) (w 0x1d6c1144111912e 0x210c42580d2825b 0x1c7433c88a30222 0x16a430487290e3e))) (q (q (w 0x24c408a82c9013e 0x34e05a820b13b6 0x1b143b883bf0ef9 0x34c25585d70b26) (w 0x2cf467a40d3816a 0x20ac50a8b7b0076 0x286c3578a4b01b2 0x13ec0e680270656)) (q (w 0x2bdc160858309fa 0x21fc2eb8593190e 0x23da013c7110f3a 0xc4418a8b2f00c2) (w 0x1a0c39e88b102aa 0x19dc45386790c56 0x23da030c133190e 0xc5445886a9166e)))) (q (q (q (w 0x1a3431688c50622 0xb1464386f30dd2 0x1e7403080270266 0xefc099887f10e6) (w 0x9e2eb85bd0e22 0x19e43168af701b5 0x168c39486b10d1a 0x216442e879100c3)) (q (w 0x309c388853f004e 0x34c05a8c870956 0x160c5928228804f 0x12cc2ed853f09f6) (w 0x210c198802f09ae 0x1ca43168679190e 0x16a438f889711de 0x36e5b785d6805f))) (q (q (w 0x22c43588b870da5 0x141c09980db12b6 0x18b4462802f0006 0x16a4394871d0d1a) (w 0x34c01389db1262 0x9e1058c87016a 0x8a2017c7c50451 0x1a3464381150306)) (q (w 0x216449885a30e52 0x22cc2ac8000816b 0x314403482ab0bbe 0x50c30484850926) (w 0xcc405a82c9013e 0x1a8c017884310b2 0x1a344778897118a 0x1ca438f871d0e4e))))) (q (q (q (q (w 0x321c4ed89310b46 0x601385e70416 0xb2452d859b0d89 0x2d60c187ae813f) (w 0x168c394868d0ee2 0x34e643885910ba 0x220449d801d12a9 0x2224313870d058a)) (q (w 0x2d1c45388c507d2 0x1a0c34386890422 0x1eea00ec133190e 0x34c1df80db8f8a) (w 0x179c00084ab013e 0x741884001804e 0x763be887f10e6 0x1eec013c94f0da1))) (q (q (w 0x454013877c813f 0x82c013801c81a7 0xd7c4178310803b 0x4cc001801d1092) (w 0x4171881501a6 0x188c2be8b72803b 0xcc464382590556 0x229423e40d381d2)) (q (w 0xb6c0ab812500ce 0x34c360862d02a2 0xcc442b84ef190e 0x124c17a40d381d2) (w 0x55c56182ab00ce 0x18b44b186a30d7e 0x13bc37986e90de2 0x210c06980e90662)))) (q (q (q (w 0x82c643802710ae 0x206442e402790b2 0x21543c88771004e 0x417d82e3003a) (w 0xb8c40c8052803b 0x8a200ec001003a 0x205400e87c5013e 0x4cc27040018002)) (q (w 0x761af89d10ec6 0x1ddc05989210f2d 0xb3c3f080d9003a 0x21ea00ec5e70da2) (w 0x215a00ec01d1326 0x21743b885e703ee 0x400e885500a6 0x1dc44fc87ae803b))) (q (q (w 0x7401780531086 0x17045e9401d8002 0x38740ee8af716e6 0x1c7438f8897190e) (w 0x2f3c42c866d1c52 0x16a43948679051a 0x17f470c8818804f 0xcd442c8c8715ee)) (q (w 0x19e430f8bcf004e 0x258c14684ef0e52 0x1e42013c5a90e3a 0x2fac14480d91922) (w 0xbe19583311086 0x43462e8593126d 0x57c3c882e31086 0x14fc42c8c91054a))))))) (q (q (q (q (q (q (w 0x14c150881880a7 0x2c2c70e837f03ba 0x187c0138771005e 0x225c477867909de) (w 0x1a8c38e89630e3e 0x16a4394866d0e4e 0x742958001051a 0xfc0258bf2804f)) (q (w 0x35c412f895e807f 0x52c07189b5007e 0x1c7c4778679190e 0x1ca433687270d46) (w 0x38bc2ec403f8b52 0x35c2029c2e30542 0x321c187825f00de 0xa3406382c0813f))) (q (q (w 0x31c0ee809e818f 0x164c4da8053134e 0xfc42184ab154e 0x19e4346820b01b2) (w 0x1dc4017871f112e 0xa342d487290cda 0x4344ee8450807f 0xd5a029c1b30966)) (q (w 0x13ec1e284970d2e 0xaac2248581084e 0xb8c17280531086 0xfc64882a50f22) (w 0x23bc2648771005e 0x1c74462871f112e 0x16a4394866d1c52 0x742958001051a)))) (q (q (q (w 0xa340ba802710b2 0x742d487290cf2 0x1dac11440278002 0x1ca433c8027077e) (w 0x4146801d0b52 0x175c69e8b3a8003 0x217200ec4ab11d6 0x9e2558025098e)) (q (w 0x4541028aed0781 0x4009837b004e 0x1fdc4888848804f 0x9c0168003004a) (w 0xe000801306f6 0xc0008add0025 0x1c741df812c8003 0x296458b40038b56))) (q (q (w 0x51c480883e804b 0x175458085d6804f 0x21c03d882a805b 0x9b413e80b90026) (w 0x258c46286cc805f 0x297c3b6403f8aa6 0x19c56b854480a7 0x18ac47a815702a2)) (q (w 0xeb41da84bc813f 0x31e4ef8bbe8173 0x20ca069c94f0b6d 0x1b4446c88530e92) (w 0x2152088c8570aa6 0x236446a8951046e 0x253c42b881710b2 0x2e3c42941259086))))) (q (q (q (q (w 0x2b43b88843024a 0x5e2092c1790b42 0x7a452740d381a6 0x3984468412d940e) (w 0x15f4188853f0d0a 0x1e44387812501d2 0x34c09682e305f6 0x168405687711086)) (q (w 0x5e44a788570aa6 0x34e0bc894f0222 0x5f415b828b1bdd 0x5e44a788570aa6) (w 0x4462d080ad0ee2 0x9e438486611231 0x1a6c1e1862f112e 0x154c4b28b651682))) (q (q (w 0x9e4348412589de 0x1a6c2028d7b0e8a 0x1dc450b8110825b 0x492088c5a1015a) (w 0x7a442a8311129a 0x215c40b8859039a 0x49612e82e310a6 0xbfa09fc5230a19)) (q (w 0x1c345a08661025a 0x1a0c3448963118a 0x1c3c18885bf0b82 0x396a096c4ef0aa6) (w 0x4b442a813f0b16 0x253c42b881710b2 0x1f2c179825d024a 0x214c08882e30b9a)))) (q (q (q (w 0x34e0bc80d30bce 0x2b43b8817f10ad 0x29bc3a841118b42 0x49618a862104da) (w 0x258c389807d01f5 0x1a34462893d1682 0x7d409286830d0a 0x20cc2a98859031e)) (q (w 0x20cc293828d0abe 0x1f642b817901a6 0x2b5a07dc28d0359 0x1a3445b83150372) (w 0x196c34a88c903ea 0xba470c84ef115a 0xcc134885505ca 0x205c42c80fb1086))) (q (q (w 0x157c41985270aa6 0x1dc446a8853051a 0x16bc42b85a1015a 0x5e4069811100fa) (w 0x215c2a987490067 0x2b43b880d30136 0xce42b80330b42 0x4a03ec4091179)) (q (w 0x7a4009409b844a 0x4462cd82b681a7 0x49607f82990571 0x4b6418848f0f19) (w 0x20aa09fc0ff0325 0x1f6a0a1c145028e 0x11b20a5c6bb0dda 0x51c0b480510222)))))) (q (q (q (q (q (w 0x54601f87068223 0x4a0afc595056d 0xac00c41759cb6 0x4a015cc0d02da) (w 0x514600407f80fe 0x5e649985d282ef 0x23020bec2210025 0xec4402417f9372)) (q (w 0x47e198811e830f 0x27a20c4c1b104c1 0x3440674085810a 0x34600587c2819f) (w 0x1b420c6c0f7138d 0x3c2b341918fa6 0x6b616780128327 0xa1400941b98b76))) (q (q (w 0x71e0f18012837b 0x4a0e5c5230025 0x149400941cf8a4e 0x776141801283a7) (w 0x4a0f1c2190025 0x25400940918122 0x25e04b8012812b 0x4a045c08b0025)) (q (w 0x1ec0094087810e 0x20e041801280f7 0x4a0f3c1e70025 0x79400941e9840e) (w 0x23e047801283cb 0x4a0f5c2170025 0x253c00941ed8592 0x7ce10e801283e3)))) (q (q (q (w 0x4a0fbc21b0025 0x87c00941f98446 0x7be10581ee8027 0xb42102c20b0a59) (w 0x95c0f742078416 0x16e2105c50b0a1e 0x84e2cf8211835a 0xa105c63f0416)) (q (w 0x61c1a8400388b2 0x50c0a2809d010a 0x1bf46f540858362 0x68415341878e76) (w 0x80c009865b039a 0x9b413c82e503ea 0xc541888bcf136a 0xa3434686790cda))) (q (q (w 0x25c0e989c5042b 0x85e6c2882910fe 0x2aa039c4c300e5 0x13405f4045808a) (w 0x1bac427404d8186 0x5210cc85d017f 0x2440b5421b84c6 0x16cc10281ac843b)) (q (w 0x72c109421f8b6e 0x23c04180188427 0x45e08b8806811f 0x4a110c0711291) (w 0x2440dd422384da 0x3062112c16902ce 0x13c60c422797fe 0x7c42dc422986e6))))) (q (q (q (q (w 0x49c38a422f839e 0xd3c4ae4235918a 0x92608789f48483 0x7e60fa826d03f1) (w 0xaf2125c0d31481 0x2a5a126c10f03ce 0xd646424251858e 0x16e2129c59f1832)) (q (w 0x7340094257839e 0x27dc13681f5039e 0x19b418a89b518f2 0x966146868d0cf2) (w 0x2f40cc819d125d 0x10bc11340c18182 0x16602c87328333 0x13e02780511831))) (q (q (w 0x284414c80d30571 0x72c125405183da 0x89e045816c833b 0x82604d820902f9) (w 0x62125c99310c5 0x1fc04581eb024a 0x152c0f2850c83d7 0x1fc045801883cb)) (q (w 0x98643c885284b7 0x10207cc0f90755 0x321c0c14041887e 0x1eb2134c7ab0307) (w 0x60c3de426b8306 0x1e60f6807884e3 0x134a13ac1830f5d 0xa043bd428387fa)))) (q (q (q (w 0xa2619b8d4e850b 0x168c394868d04e9 0x7d4111429d90b2 0x9b402e809a8447) (w 0x5f402d82088543 0xa8e469887480b7 0x97c03788230975 0x1a344da83151032)) (q (w 0x1be2d387290cf2 0xad212fc60d09d5 0x60c3d94297852e 0x3112153c7290d1a) (w 0xaa624484910506 0x15cc2b8826d157d 0xab6138877e8557 0x16ac394868d0305))) (q (q (w 0x2472158c7b110ca 0xace58f828315f6 0x1ca434688830559 0x27f401a42ad8b56) (w 0x1940118d48806b 0x173c088830a8047 0x62032ca390226 0x1c6203dc07b010e)) (q (w 0x32643c940878c92 0x1eb215bc2eb10d6 0x3812163c78f15c6 0xa3c2b042c9880a) (w 0xb2e2ac8748851f 0x32f454983fd01f1 0xa3c4bd83df059f 0x265447a804085a3))))))))) (q (q (q (q (q (q (q (q (w 0x10607b86870d16 0x3e448c855b1af5 0x323c4878b3485a7 0xa3c4df82d285af) (w 0x3bc64382cb051f 0x954020828e8597 0x123424388c30cf6 0x12341658c87080a)) (q (w 0x25e2020c2d7090e 0x2f3c1018dcf0342 0x95434188a7136a 0x121c697867b0d56) (w 0xb42147c28d091a 0x312165c48d090e 0x1b6429f866d118a 0xff4269833d0dca))) (q (q (w 0x3bc16540c58aa6 0x1d6404a825885a3 0x20ec59a89e70e7a 0x321c168853110ee) (w 0xb4c43f82d085a7 0x73c10842d3990e 0x13bc516865a8423 0x20dc21e81a103b2)) (q (w 0x84c10082030596 0x20e43b6818f0aa6 0x6840df88c683b3 0x1ddc0c782030596) (w 0x7640e785b9035a 0x6862cf848d090e 0x6fe41d82110ef1 0x686643859f0342)))) (q (q (q (w 0x1eec02182e5059d 0x11c4b941d990fe 0x34bc6e785ff18ea 0x3dc0ec855b0ab2) (w 0x123424382cb01c6 0xb4c0d0828d10fe 0x12020c041190e 0x2d7c5eb4005920e)) (q (w 0x11e37286ff0e7a 0x1eea071c0950e7d 0x1a3412a40f78e36 0x76663687ba8343) (w 0x21ec2a98749107d 0x11c34b81a08597 0x5fa023cc2b0932 0x24942de8ae50242))) (q (q (w 0xa43e387fb02f2 0xb2c014c00b085e 0x1324242884f0bda 0x16fc47341798082) (w 0xcf2023c405008e 0x204c4258047078a 0x21240c08831080a 0x191a023c04114fe)) (q (w 0x686005868f176a 0xb2e3b788ed0f59 0x11c0e785b9035a 0x1040bc859f14fe) (w 0x1cfc13680c08083 0xd8c526823d083a 0x154c20287f10e66 0x10bc26487770eda))))) (q (q (q (q (w 0x3062023c59f009e 0x134c1ac86e50aea 0x2612060c4050d3e 0x30411ec8390aa6) (w 0x3264023832b0b3e 0x8cc11c80a4808f 0xfb4323849b0536 0x73c1b984f30742)) (q (w 0x13c0238c951996 0x24bc36487fb01b2 0x167c020885b183a 0x106005848502f2) (w 0x13e2698c490dc9 0x29602083e70f39 0x73c2a987490259 0x1e5c2cf81ad0b72))) (q (q (w 0xb443b04179891e 0x123c3c4879902f2 0x5e602080a5058e 0x332c32384f3019d) (w 0x4740cc83f1192a 0x33e2178a530faa 0x84c0d682571005 0x30744978c3b019e)) (q (w 0x167c0bc842f10b6 0x13242428041014a 0x4ac63a40418016 0x4760208886814b) (w 0x5e62cf81cf13d5 0x3043bf810d060d 0xcac06c81791082 0x13242428c1d125e)))) (q (q (q (w 0xa3405240c18b3e 0x84c4b182a2814b 0xd742aa877f0db2 0x20b414789f90506) (w 0x304428887d1106 0x1ef4020811d1082 0x30411d41998082 0x2a5c0fc85768477)) (q (w 0xff42aa86ff0e26 0x25c43a828f042a 0x8ec051877f1b5a 0x214443e8883105a) (w 0x1040cc81cf0182 0x4343bb4041823a 0xbf40f740a38f2e 0x4766c280408183))) (q (q (w 0x20e20cccae30f69 0x7e602081ef973e 0x332c11dc80910d9 0xba417286a6851f) (w 0x1ed402189391526 0x121c246882110ee 0x9f40fc828f1092 0x10608e8041090a)) (q (w 0x10bc4978c3b019d 0x2cc43140cf8b3e 0x7e61038d02823b 0x2182147cd850239) (w 0x1184052429b8326 0x15a43d888650ee6 0x94a052c59f0396 0x29414d855300b2)))))) (q (q (q (q (q (w 0x167c217892f0826 0x29fc2b24059823a 0x15a43a781cf1062 0x16442285e7141e) (w 0x340c42240598b3e 0xa3c02c81ad1982 0x10424283a70d2e 0x16602085570302)) (q (w 0x1dca052c1190195 0x2bdc2fe40cb92d6 0x198c39e85330cf2 0x6342af8c050406) (w 0x13bc146818f14f2 0x7740de8b7e8233 0x32c40e6875303ee 0x7d4374870719fe))) (q (q (w 0x8dc29f818f14f2 0x154c41a817704b6 0x21842dc84ef039e 0x32c1478213035a) (w 0x4742cf88651036 0x2c242804100b2 0x2a240608aae8197 0x242a48941078e)) (q (w 0x1e0c3068647043e 0x167c0fc81b303f6 0x3062f385471a06 0x1dd441b80a50ea9) (w 0x19c4636874283f7 0x10ec01e811f014a 0xbdc3b640a58bce 0x154c0fd80a50e7e)))) (q (q (q (w 0x3040d681cb039e 0x340c2f385690b62 0x104242811d0196 0x1042ab80590b3e) (w 0x1dbc6c6897c80b3 0x2962ab80cf0f1e 0x3063c3897d0f25 0x32e06081f90aad)) (q (w 0x1e5c3cc81190f29 0xdaa067c97d190e 0x1ddc3b08a790cc6 0x15a40e58787019e) (w 0x32c060859f0aae 0x1640208485014a 0x36415b897a814b 0x642060c845125e))) (q (q (w 0x151c60e800f1396 0x32e68185e70f06 0x155c0658d851091 0x340c2ab40cf8182) (w 0x304067811f835a 0x2d9407c830c8183 0x1a7437b873506fe 0xcc42a98ad30d0a)) (q (w 0x21840e784ef106a 0xd6c0d682130b72 0x3d4245849305d6 0x167c43288630f26) (w 0x9f422d40cf990e 0x47c6c287971366 0x16405280c1019e 0x1da202cc041090a))))) (q (q (q (q (w 0xe9c34b887b14f2 0x164020818110fe 0xc5448a8682814b 0x27e43dd40c18f76) (w 0x1643be80a5019f 0x1d740da8cc2814b 0x183413682811a56 0x47e26080731526)) (q (w 0x6cc14880d907e5 0x21a403980090286 0x16413e80a50082 0x8e4143804c8323) (w 0x3342408d6b0466 0x64417181a70352 0x38dc24280a50366 0x21a403980a10982))) (q (q (w 0x3282066c0590082 0x109c2df852f09de 0x1cd438380d50556 0x30142af8a79149a) (w 0xb9441f887b0aa6 0xa444df828d1baa 0x36413681e300aa 0x59406180bb04ce)) (q (w 0x213c066809102d6 0x38dc05085e91932 0x604414887f0b62 0xeec26084c30366) (w 0x121403980090286 0x164052804110d2 0x17842df865c8177 0x2a4c3418559118a)))) (q (q (q (w 0x2ec3ae8281062a 0x20a443f80730776 0x16402088690302 0x3366c2887a8177) (w 0x231406acc0510f5 0x16406641658d06 0x65c0178a6a8323 0xfcc02a855314f2)) (q (w 0x50c00c887b08d2 0x21427a81e0805f 0x269c32d81cd0c82 0x19c413c893d05ba) (w 0x26dc4608bad04ba 0x624107812105c6 0x5bc017801b0212 0x10642e189670872))) (q (q (w 0x21fc40780f31c6e 0x17a464c84e507ee 0x6e00581b309ce 0x1d7414081650629) (w 0x64424280bb0036 0x164052804110d2 0x1564bf877c805f 0x6dc10e40858f3a)) (q (w 0x3d4694884e814b 0x29e44c440bb81b2 0x1e7405d897c81e7 0x10402c8869005e) (w 0x1ed2017c059110e 0x23d4159404193f2 0x2ee0e785ba80b3 0x3d62ce8ad702a9))))))) (q (q (q (q (q (q (w 0x42626084c31391 0x7220aac3330f41 0x19c35a41659aa2 0x1b9433c81d880cf) (w 0xbc434883f139e 0x12e42f6802882df 0x2c1c3dd4029910e 0x5bc014884f01de)) (q (w 0x1df401780550f3a 0x15663487ba8053 0xbca0b7c00b047d 0x2c39541898016) (w 0x65e00583b28323 0x2dfa0d3c00b0d1d 0x2c09e41a98016 0x726005829e827b))) (q (q (w 0x216a0ecc00b100d 0x2c11541e18016 0x7ee005839883c7 0x45a10ec00b1249) (w 0x2c74446400b8016 0x1d74177831107ee 0x29e434187070c42 0x104c64e887b0aa6)) (q (w 0x12cc4278d290212 0x33c3be41178052 0x23140938442819f 0x49e312862311de) (w 0x21604280cf022d 0x4ac44685bd02fd 0x34a406c877d12f6 0x37245e387bb0052)))) (q (q (q (w 0x19a067c0291b96 0x2b1c34681290246 0x11243dd86c1140a 0x33c42780ef0662) (w 0x1df4414887f005e 0x221c0428873107e 0xc540e682a080cf 0x18ac34189f7029e)) (q (w 0x19c433b88a7127a 0xb541468c6d0256 0x1eec0e9877d01de 0x19c014800f109e) (w 0x3bc08c887a810b 0xa4033800f109e 0x21cc43f88290efa 0x9f40604029810a))) (q (q (w 0x1642014c0290efa 0x3ca033c3410e0a 0x30643d808585d6 0x1e72033c1d300cd) (w 0xbc04440c18182 0x20fc434840510f6 0x59c07e825a819f 0x25a443940fd82d6)) (q (w 0xff434a86f9042e 0x301404484610e6e 0x326442787bb0086 0x21fc0178459110e) (w 0x21a41bd80c10052 0x6a2067c0cf10f6 0xaac0de81dd0a7e 0x1cc26c80a10186))))) (q (q (q (q (w 0x1d74048801b0b62 0x221c38384b31962 0x33c0d9855314f2 0x20fc43d80c10052) (w 0x47c013401b819a 0x6cc1bd892b1ad6 0xa406080cf0036 0x1d72013c87b0aa6)) (q (w 0x1cc34183610c42 0x50c1608009114e 0x17a425980270242 0x6c14681b30942) (w 0x33401480c1019e 0x110c60b80208013 0x154c60182448037 0x1604213801b0eee))) (q (q (w 0x23143868443166a 0x1b7c31688ef12c6 0xcb437286db0db2 0x10145ed84cd09aa) (w 0x6e20280ef180e 0xdf40ff8b850a3d 0x861fd84490162 0x113a013c96b1089)) (q (w 0x1b2406c800b008e 0x1e5c21789370972 0x273c372868d14aa 0xa60e585b28017) (w 0x6c424800b10f9 0x2e01780091bb6 0x2c01780990eed 0x6e11e876c8017)))) (q (q (q (w 0x335441c400b8016 0xd644f788da808f 0x15a443185530e66 0x1ce217859f0396) (w 0x167c399832904a5 0x218c048c553085e 0x1cc0c9809990c2 0x15a40e5819280e7)) (q (w 0x1cc3b940a18b3e 0x10a418d40738142 0x198c35b84490886 0x29440938a7905b6) (w 0x15a44318845051a 0x3062cf84f50396 0x2cc053897d0f2d 0x22fc3aa40a790c6))) (q (q (w 0x30a2061c8610f3e 0x27ca066c84514a2 0xbac3a7878f036a 0x1d3a067c2a51852) (w 0x33c0778d8d141e 0x30c06680eb0bce 0x1a0c33186b70c42 0x304053828d14f2)) (q (w 0x12cc2fb40a780e6 0xdac65887610e7e 0x154c53c86630e0e 0x1dcc3b780eb0bce) (w 0x1cc01780a70eee 0x242ab80090016 0x28442040738016 0x72c01e88368143)))))) (q (q (q (q (q (w 0x167c05088410ad2 0x2403988350eda 0x18ec3c9403d8016 0x218a039c0d901ce) (w 0x4240ec40a199aa 0x2a9c053cdcb0956 0x191a060c42f0142 0x30e26181090952)) (q (w 0x2400580c10aad 0x1cc14a40c1807a 0x1c443081d510d6 0x167c06082050d9e) (w 0x1ce004803d0016 0x1dcc061889b03c1 0x3040c985568183 0x2c039877301d6))) (q (q (w 0x8d438340738012 0x16142be85811972 0x9f42fc84430042 0x211452888650aa6) (w 0x7e4004402190c6 0x2c01e80730042 0x240058557005e 0x9f466987768017)) (q (w 0x2e005803d0043 0x6a01ecd851071 0x6643cb400b8016 0x21404887948037) (w 0x84c2178c970036 0x27b2039c0090016 0x1d92060c7971366 0x3040d880fd0242)))) (q (q (q (w 0x21b419889450eae 0x10140d682131092 0x2c01784050112 0x246a039c0730012) (w 0x2c0d680730bd6 0x84c04c40738012 0x15f41ae80248133 0x80c2a089d9063e)) (q (w 0x63c0c682370d6e 0x2114277828d14f2 0x219443188610132 0x84c643802f00e6) (w 0x1b2039c0090016 0x167c0d6809997d2 0x1ce005800900e6 0x95464283fd0819))) (q (q (w 0x63c34182030112 0x2fa441a845914f2 0x20ec0d6859f1082 0x1cc41c8213106e) (w 0x1ce0058009005e 0x3060cb814707e1 0x32a061cb9f06b5 0xf8a065c06d0956)) (q (w 0x32c424887d0166 0x1cc6c280b384fa 0x1cc06180090016 0x1b0a005c073007a) (w 0x199406881a707da 0x2c441a28ccb1486 0xfdc3b2403d885e 0x20c60c83a10242))))) (q (q (q (q (w 0x1094364860b043a 0x1ce0e7859f085e 0x1e5c03980411091 0x24005877712fe) (w 0x23b43d94041805e 0x154c048803d0eea 0x2cd412c873c80e7 0x49c0ab80fb00ba)) (q (w 0x85202ecc8701de 0x22439e840b01c6 0xb2c02e8779180a 0x1cc2a98c87039e) (w 0x2c00481cf005e 0xf414d40418082 0x1dcc43180270122 0x2400581cf0082))) (q (q (w 0x2664004800b02f2 0x2c00481cf0b3e 0xf66c2823a804f 0xf46c2809910c5) (w 0x242cf82071b5a 0x842013c0270016 0x78c236403d8b3e 0x68c23d81a08083)) (q (w 0x6404e8343041e 0x1040a2814702b2 0x82a020c59f0362 0x10d40d083410686) (w 0x14846d680410b2e 0x1418740418126 0x289a002c0430522 0x1043ab8c770816)))) (q (q (q (w 0x1417182eb0f2e 0x212413e80b310c6 0x3614006803d08b2 0x240058027007a) (w 0x20244314005805e 0x3614436803d0166 0x2c0138005007a 0x1b2c44540058012)) (q (w 0xd9401281870afa 0x3c42df8d828013 0x25f45ba824707fe 0x4e41758a55009e) (w 0x2172005c9d50282 0x9e002802581b6 0x1e32017c28d01bd 0x1d3201ec79719d6))) (q (q (w 0x1d443ab875319d6 0x1de4005876c8083 0x2e01e8c8712fe 0x9c002803304c2) (w 0x14005885e8087 0x6e675801a8017 0x1413080430015 0x1400d80ac8017)) (q (w 0x14056803d0c66 0x1400580ad10f2 0x6e04087aa8017 0x217a01ece2102d5) (w 0x9c00280438066 0x16242c6898c809f 0xbc436405d8b66 0x21dc1e08777001a)))))))) (q (q (q (q (q (w 0x21443e8c87000a 0xbe005804f1246 0x1e5a027c1cf0371 0x48401e40739be6) (w 0xe142a989d513ce 0x143c88097035a 0x361401387970ec2 0x1e4400580730f2e)) (q (w 0x14130802f000a 0xbe05687708017 0x1ddc1e081ad0da1 0xf42f28988807b) (w 0x174a01ec03d06be 0x32ac323847f0192 0x13ac2738d2107ee 0x1b442a6820702c2))) (q (q (w 0x9f42f382eb0956 0x1cc04087ac80e7 0x9c2ab867f007a 0x1401782eb0992) (w 0xbc00d897f0016 0x45200dc00512fe 0x16242c68997127e 0xcc0e7804f0ad2)) (q (w 0xbac01385e7000a 0x584251825e807b 0x153402e82070a42 0x1ce2f384ab0da2) (w 0xf40398d850781 0x2c2648557000a 0x1e4200dc01b004e 0x17201ec7971326)))) (q (q (q (w 0xf43c6805d839e 0x1e4433f895b0bce 0xf626485570c12 0x1401e8d850f2d) (w 0x2e00d800b004e 0x20e409084051379 0x163412d825702d2 0x28c0d68c970c16)) (q (w 0x218c43e89d70eee 0x774009401b8302 0x191a01ec1cb0392 0x37cc02140738822) (w 0x10c00d8027000a 0x206013800b000a 0x154c02081c50509 0x43412d816d0362))) (q (q (w 0x6c3b6860b035a 0x984013800b0086 0x1c02020c0050102 0x16342dc40858aa6) (w 0x1d8a048c1ad192e 0x1040e78091070a 0x2c021801b19d6 0x140408261004e)) (q (w 0x1dfc2f5804e8083 0x21041af89d08123 0x20402087bd0122 0x9c021800b0036) (w 0x36fc3da401b800a 0x10c00d8d8504fa 0xf0200dc005004e 0x10c33f8851010a))))) (q (q (q (q (w 0x19fc51f8027000a 0x6c01380050086 0x740cd87b88037 0x142403d803c8083) (w 0x13ac4a08231083e 0x16242c688d11a42 0x4f4014819b03d2 0x12cc02e80411382)) (q (w 0x1534209860b0bce 0x132434c811c807b 0x10c00d806d0016 0x81a020c005004e) (w 0x1b442a6803d021a 0x4418403d80da 0x179c0dc804f0396 0x10401e81151b0a))) (q (q (w 0x6c264806d023a 0x9c00280430cfe 0xec00c40058016 0x6e643809e8017) (w 0x1de4013cc8702c5 0x106278887c807b 0x12027c06f0009 0x2f0c33d405d99ee)) (q (w 0x1e5a037cbf10912 0x212203dc87d023a 0x20e4020886d1a1a 0x1ce20b80728083) (w 0x20ca040cadd0009 0x2cd402740859286 0x142d2871d118a 0x9e42c8026800b)))) (q (q (q (w 0x16040805d0009 0x102027c6310f2d 0x14089843b0c62 0x2cd40378be68083) (w 0x1a3446288f504de 0x16ac394871d0e4e 0x3264643804f0082 0x302020c005006e)) (q (w 0x34c0f680510092 0x904217800d0226 0x18c4431404f800a 0x13c51584f50082) (w 0x1401b8a390cca 0xb240fe81508083 0xb342cf806480a3 0x13a02ec0050386))) (q (q (w 0x28e4332887b19aa 0xdc020800500ba 0x2b7403c4041800a 0x140208037077e) (w 0x7b40ba883e809f 0x140ce4065800a 0x246675887a8103 0x24443484ab0d89)) (q (w 0x297402480650102 0x3408980d303da 0x1f143da4049800a 0x12400680470c0e) (w 0xdc020804f015a 0x106156800d800a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139536065151549513),(1,16979533911),(2,53),(4,56631627538511),(5,9798975495),(6,15369674905),(7,123709488275657),(8,1013428127953821748),(9,8560081975006121230376),(10,963886876610691097),(11,8301863579623105798196),(12,9798992004),(13,129661205300301903387893780),(14,77380587534781988608737468),(16,10200883224),(17,89470841220003394889129989),(18,16644751480),(19,117655865139286),(20,1153058410315161640),(21,6789145001034830217362),(22,9445872513899270996140),(23,117655797940248),(24,1720561980806963268),(25,139104932773974),(26,4706086068665628226504392199807028),(27,16912687156),(28,9150616501986083668020),(30,83571004678168),(31,27716804646),(32,138553834774649),(33,16711860310),(34,9961593105865477586959),(35,13422362665),(38,7674638256168252833927),(40,56631358988329),(41,75264709100520411163590680),(42,1116958684795863065),(43,122060220457095),(44,8701846998428679695807542055919641),(45,8560185567693155401768),(46,1139547609352544409),(47,8449577176790337634356),(48,4464589487534816600089),(49,53332153016345),(51,77380587539274592313999400),(52,107603732989098573951705156),(53,3579051193655401619481),(54,16913473761),(55,122416726221243987178045469),(57,119860794826897),(58,66527567814681),(59,16913187028),(60,8449572640197643239464),(61,6845890588),(62,202317387866129),(63,84121834545192),(65,110510113611816),(66,117661972889672),(67,6491064351629762090302364765593606),(68,56631359144016),(69,84121834528808),(70,115456326757688880268673052),(71,110510717607976),(74,110510650499112),(75,110511187370024),(77,8560118009300698333224),(80,15033172009),(82,8301863579623441440808),(83,76473745600622026812989589),(87,202331615248429),(88,841831266642862133021270769670),(90,96721961320627716464590873),(92,1008927826794635420),(93,1153058407294894120),(95,136353669906519),(98,626464156591222786942002913305),(99,495449291499413524),(105,125905154768936),(106,25637617784),(107,7933005276386017091636),(110,2150190459327278751536607739977749),(112,9187491968584946090036),(121,843836),(122,119996218102232281298124804),(123,1116958684795764761),(124,32039854985043497655418929),(127,84122639949876),(128,15975357774684693430294),(129,86321663098932),(130,9187509991233014669364),(131,117107988783156),(132,8449622218285445210325),(133,86321931657268),(135,84122639835188),(136,609131486028015899737309896756),(137,117108257234996),(141,117107988668468),(146,828752501658509364),(150,7822320292946741272648),(152,27918286951),(155,9335174023513431007433),(159,846777895284269108),(161,9150553418602596302968),(164,7382466582),(165,1042402339380668812306992889908),(169,6845308951),(170,12101446962307156615173),(173,9335079439123552116788),(174,2629735),(175,1130506872912248884),(177,66527567814722),(178,59485184138905808780496886025861677100),(183,12483674284),(186,1121531562514907176),(187,1121514518138265747),(189,9664667750),(190,8560118003803140194344),(193,1441218408325832729),(194,10551956478464394240022),(196,139100905914420),(200,9335065928324669931654),(202,1771072099553237975057),(210,15385039467770273890324),(222,97318390079528),(223,9187586493044394098712),(224,7382818854),(227,95118829191208),(229,136904835899432),(231,136904835670056),(233,128108474212392),(235,139096341798942),(237,13134568224772871004165),(238,97318524297256),(239,10773132750418941878276),(240,1121518367771648213),(242,9335097462319832473640),(243,90718635196456),(244,96218475716648),(245,8597011484801921089576),(246,101715093651496),(247,109958008676393),(248,136901613223976),(249,8560118009300832780328),(251,6789194543930004275240),(253,70126147105815334437290036),(260,8560118002701749501992),(262,162734633459748),(265,1121522215726293032),(268,136353804877944),(269,963886876610715673),(270,968384434159108228),(272,56629748113433),(273,8560027915310200061991),(274,67706635002884023475404840),(275,6789122479188067000360),(276,9076766475296462413959),(278,32038784983802034472189980),(279,1121531560634777640),(283,32644908303264906803224642),(285,125351171465257),(290,911157118063833467322133741634),(292,8449437545957214429236),(293,123151745474633),(294,6936804518167793008680),(295,5679337159514763458467753305325593),(296,4058747622506413473814),(297,9187446939735296893029),(299,1121531560635858984),(304,15034138720),(305,8120885333),(306,1042377552306031876766913732630),(308,11806816993627154743321),(309,11806871036822683287577),(312,1441290427344699417),(314,11806880044021938044953),(315,500913258204175573393513694477280084017156),(317,12544339966208680501321),(321,23623114831),(322,202317522280465),(324,1603336999258464333),(331,846779546632224820),(332,12013690932),(334,117655865049113),(339,13909871918819610230809),(340,12987949038052909269021),(343,103916265185332),(344,123153423269913),(346,846777896962129972),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(358,136901614051380),(364,170428396429334),(366,229252201406490),(376,842263300809064500),(380,9445872477611964604468),(381,139100905775156),(393,77682819007702244307476644),(415,25300942870),(425,611612505554079163135789662260),(426,1026932878649892996),(436,12027664488512367419398),(447,108210962383546307593183300),(457,6912548886),(468,8560320698774203703348),(479,139102516093015),(480,139102583947366),(481,7220787912409933663549492291813412),(488,24092983318),(496,9076811512392852275335),(504,1108003719927685270),(515,1139536058171293783),(533,188022595969046),(554,1139527816062410804),(564,122060220711062),(570,15385134047211947704346),(594,121510330744989),(595,139103053660317),(600,963886878691368984),(621,16911859736),(635,991339),(636,1139536064345776180),(639,576944441355415021356473024564),(661,1139536064412590180),(667,4095501482570561929220),(674,119696643127111071534956573),(683,16913473632),(686,68916630976875146406559796),(690,7382573073),(726,1008928926104912016),(760,841887784256970507512711421961),(770,26391030841352),(772,1139528367697264668),(776,9998612718994336612418),(778,3350799),(784,2621457),(787,3449113),(789,3514649),(790,3547417),(798,3547423),(799,1121523864993734708),(805,74356870965571441194770457),(806,304565289076457720656460890156),(808,29319661219451688064376857),(811,3547433),(812,14499618272979467206722),(816,1657385142790660173),(828,3547447),(830,15054128489496454905885),(831,712789),(838,3547457),(845,32946955232168386186657838),(860,1139511871331786804),(862,1677901844),(866,990909030103982132),(872,1139547610023633080),(880,66526963736605),(883,120960574447668),(892,3449191),(893,3481959),(902,3481969),(903,8188182588),(904,1153060607123234868),(909,53331682910233),(932,7382769737),(941,27716673567),(965,968358042658816132),(973,1585320400853246025),(978,436871705521209361),(979,8120885315),(992,8120426521),(994,712735),(999,74356870952060642312658969),(1000,7382654998),(1025,8412724226537056411780),(1028,6778789929),(1036,991292),(1042,991249),(1043,6510272537),(1045,1116972980930379896),(1084,15033172055),(1088,20804460563),(1095,2892057),(1098,3129427),(1099,3416421),(1105,3383639),(1107,3383607),(1108,20892398829588),(1111,1720545495380197401),(1113,25636585575),(1116,25638125590),(1121,6510215247),(1122,3383679),(1125,968391031362986036),(1131,9445872513898733871156),(1135,7382859824),(1136,1153058409375014964),(1138,3137889),(1140,1121531562715979828),(1143,3416405),(1146,3514721),(1147,262463237855234218180017823750),(1148,123159665344608),(1156,1112492474402766900),(1160,6913040425),(1161,9150274193224595308596),(1164,262470492037476332793191841836),(1165,140754200223928),(1171,335902),(1172,136904768676024),(1176,1139547059529613432),(1186,6510313489),(1189,1445702215133593620),(1196,3449209),(1198,968391031027605556),(1200,8449622213886123122823),(1201,3383655),(1202,3129435),(1204,108210888596571662492221512),(1208,27716673558),(1210,222122824515613),(1216,21475328041),(1217,9187433413538822389784),(1223,5497566633712541106244),(1232,7379400274594278998037),(1236,3449129),(1238,1026935627428962436),(1239,9335174023513430990996),(1240,136904298897592),(1245,8188076124),(1248,9335174023513430991036),(1257,2621481),(1264,2621617),(1267,7382769681),(1280,1022418281489924148),(1281,170426852696089),(1283,77380587620352029118365748),(1284,1032498819066385770107799896116),(1286,193520556744733),(1290,26389956968468),(1295,959348637736091676),(1300,7268863942936511954996),(1301,9335065929424986906676),(1302,60479716868155),(1304,9334881253798960111668),(1306,7859141735599247138868),(1308,990910129816936500),(1309,1153060607525888052),(1312,9187523500929902125108),(1313,139102919499972),(1314,7932928701997742448692),(1319,1112492474402897972),(1325,7859159753297231028276),(1326,950360687451996212),(1340,3383399),(1343,14227988564),(1356,3088487),(1373,3129403),(1380,26389956952072),(1390,991273),(1392,1139540462862303411),(1394,138003139313814),(1397,210027524907033),(1400,15301640233),(1401,6510305365),(1402,9150287705672744869909),(1403,20803952659),(1405,193520556793941),(1410,207263780880409),(1411,414377897042845716),(1419,196819494412358),(1420,1612425019396128869),(1421,193520556802127),(1424,9076807008792956420246),(1426,170427658002457),(1428,3383318),(1434,3129451),(1440,3129423),(1446,17614157431096058850378155918396276740),(1449,66522131382292),(1452,108312969494662),(1458,25636487227),(1461,12064648055249806393410),(1462,1044945627757215825),(1472,2629654),(1479,53332018438169),(1484,170432422879279),(1492,15301156889),(1493,2751717401),(1496,495449291499372592),(1497,56628070391830),(1507,1067478469435760772),(1509,157232243351566),(1538,3129447),(1539,30528956027997586645917716),(1544,1612345298226176079),(1550,120960709206212),(1554,5839167513),(1565,120960574963845),(1585,794641),(1588,53332488216601),(1589,83571004596248),(1594,4026941462),(1601,623991905946996016830192525476),(1602,6913040454),(1603,67),(1605,4058770140507771895876),(1613,9113736533434445668516),(1614,138003609215111),(1624,202317522083857),(1630,7382769744),(1631,70126110207819734737518663),(1641,843824),(1642,843817),(1653,56631359103049),(1659,991335),(1660,47831977345055),(1665,1139547610023649464),(1675,15906668685),(1681,6912704529),(1684,1139534415213011092),(1685,9150490359409638965264),(1704,196819494387759),(1708,122060220211335),(1719,6913040422),(1720,252559716987521837668862312452),(1725,60479649685552),(1726,1657385142522028080),(1731,9335047910074916995096),(1737,3129391),(1750,1121522215726686392),(1757,6913007696),(1762,991270),(1764,1139534415213011140),(1765,1139534415213011077),(1768,262474118076930293647676858374),(1771,274848683283127074027672223748),(1773,6913007689),(1785,6912925721),(1797,15385039471619370270793),(1813,1013398437112283152),(1817,8264843990133075779605),(1835,1112516666678870180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692195 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb6402582770a6d 0x2c1457b82c50ab2 0x4cc19f830f0856 0x1c7445186790d1a) (w 0x195c01187250e1a 0x16ac394862d04fa 0xdcc041839e8047 0x141a2805f03a6)) (q (w 0x168c54c87768093 0xaea032c00d009f 0x1f043d54081889a 0x1762041c0650092) (w 0x1d2040c0050102 0x16ac38e88c5166a 0x17b4388879280eb 0x443c04091800a))) (q (q (w 0x1840c180750122 0x1c7434688c5166a 0x321c2d085ab0e52 0x20c0208061800a) (w 0x13dc13a408380ca 0x1941df829c8123 0x10656e80410106 0x19600281f102e9)) (q (w 0xdcc2908229073d 0x142cf834500be 0x34325877e80bf 0x19402f88410aae) (w 0x20e02088870b3e 0x1df4049c59f00c9 0x3da04cc041001a 0x20fc04c809d880a)))) (q (q (q (w 0x12602080490126 0x140c009826d11bd 0x26600280d30a7e 0x26404082e301e5) (w 0x32742c7887b0aa6 0x356402b834b07c2 0x3724083882b0212 0x21a46948dcb0956)) (q (w 0x10406980930092 0x1260028083085e 0x8202bc0a71a51 0x21ea040c049001a) (w 0x10401c883f0442 0xe600280810092 0x167c3e7805f008d 0x8844314047885e))) (q (q (w 0x17c0238057106a 0x12404180810072 0x9602080250073 0xe40218df310f9) (w 0x106012800d0efe 0x33ac0298c9b0ed9 0x7c40e586d104c2 0x11e002877701a6)) (q (w 0x26bc36882af1381 0x840234049800a 0x104012800d0086 0x395c12b400d8072) (w 0x72c0f880d3068a 0x37cc41c4047800a 0x14c031824a80a7 0xe4021800d008e))))) (q (q (q (q (w 0x11e02080250092 0x1cc09987a50ead 0xd1429081fb1486 0x14e0028df31072) (w 0x7f43a9827f0329 0x7ec52180730266 0x20d443183450a42 0x14e002804900a6)) (q (w 0x33ac20286510f69 0x3402380530496 0x9402480390086 0x1e43b8400d8082) (w 0x4ac1c94025800a 0x22c10440398f56 0x1de40b140418032 0x321c0f680478efa))) (q (q (w 0x2dc2d64049800a 0x26c0a383a108d2 0x35c033804100b6 0x34c09281d3012e) (w 0xa5c0b74053800a 0x5f417c81e90312 0x104002807f0136 0x1d2202bc005024a)) (q (w 0x1e3202dc83114fe 0x9ec122405f941a 0x10145a085531166 0x18c506879680c7) (w 0x1c7c477896500be 0x1c9c47a871d118a 0x16c2d187250e1a 0x17e643800d09ea)))) (q (q (q (w 0x7dc031c1f5007d 0x2ec426a826d0db2 0x20fc2a98405091e 0x17c43d884f0f3a) (w 0x28c4029805703d6 0x124069800d09b6 0x1426485ed004a 0x14e00284da8093)) (q (w 0x11e6438049008d 0x335443d404995ba 0x14746eb851a80bf 0xafc1068583003e) (w 0x4d445389631352 0x181434186870276 0x7f413e83151766 0x12402f8046803f))) (q (q (w 0x3fc00580b0808f 0x2e00280d9021e 0x16a024c1e902f9 0x1dc33f805703a6) (w 0x7b40698459001a 0x13242f68add000a 0x2fc0238c6b008e 0x1eb2023c047001a)) (q (w 0x23202dc00d0f82 0x2e6402fc0050486 0x2cd418a83110dc2 0x231439486790d1a) (w 0x11c02d85a70e3a 0x19e57d824e80b7 0xa040fa8d2b0025 0x4ac50a88a904da)))))) (q (q (q (q (q (w 0xec1418b4c80f3 0xea433b801911ea 0xa2c2cc8299164a 0x1e406c80ed0576) (w 0x123444382fb0f76 0x21fc006884f090e 0x20600281d301a6 0x34c03cc0790f75)) (q (w 0x4a041c00503a6 0x640b781dd03d2 0xea40f2808f0eba 0xaec2cc8299128a) (w 0xbc40e9888705f6 0x20c06c800501a6 0x16c64380470102 0x4c57a80788027))) (q (q (w 0x11c0a680d303a6 0x1402d800d109e 0xdec00f887a8027 0x213c643867f0f76) (w 0x4e02d8013001a 0x20fa02cc62b00b1 0x16c0238013013a 0xd601a82bc8027)) (q (w 0x189c47a879b00cd 0x293a023c6870d16 0x162c66a80d30626 0x1429088e111d2) (w 0x210c028821280b7 0x20c4006884919d6 0x136c006884900b6 0x1400689830ede)))) (q (q (q (w 0x33540f840518026 0x4146d6877700b7 0x3401a4067800a 0x123c4c74035800a) (w 0x144c3b08a010656 0xd42e682fb0a1a 0x84c014876d080a 0x136c06981f10396)) (q (w 0x168433f802f0b3e 0x7f401f4079800a 0x9f418a868303de 0x19fc017806700f2) (w 0x14600985a100a2 0x34c0f881cb0069 0xa2c1244067800a 0x4840a382c30032))) (q (q (w 0x42c0154079800a 0x1eb2040c0051462 0xdec0068849003e 0x146d681f108b2) (w 0x1402d8dac803f 0x16434589d280b7 0x16c43b80598f6a 0x146d681f1003e)) (q (w 0x346f98842803f 0x4c6438051003e 0x16c612804280b7 0x321c0098051003e) (w 0x20e33f804280b7 0x3400f805b1092 0x7e0288013190e 0x9b4341806303e5))))) (q (q (q (q (w 0x20c453f8d7b0622 0x72c0f880d3001a 0x4c00f806705c6 0x11c3c6405b800a) (w 0xcac59a8b4100d6 0xbec3418513118a 0x13242f583110b9a 0x16c023c00505c6)) (q (w 0x72c03383530b6a 0x4c64380d303e2 0x140068051003e 0x16c110803880b7) (w 0xa201cc051003e 0x34c0e58067008e 0x3442480830b3e 0x21dc4248059000a))) (q (q (w 0x321c006801f0072 0xad2009c0510026 0x1415c401f800a 0x11e00282bc8073) (w 0x43a028c005020d 0x1408d4059800a 0x18e00281de80b7 0x1b12035c00505f5)) (q (w 0x14489408b800a 0x23e00288d6811b 0x62204cc00512b9 0x14503409f800a) (w 0x29e0028a088147 0x287a056c0050459 0x1451440b1800a 0x2de0028a348167)))) (q (q (q (w 0x28e205fc0051195 0x1451d40c1800a 0x3260028a408187 0x293a065c0051489) (w 0x1448440cd800a 0x3460028352819f 0x1ae206dc0051461 0x1447040df800a)) (q (w 0x46002801081c7 0x18fa073c00509f1 0x1452d40eb800a 0x3be002855c81db) (w 0x13fa078c0050dcd 0x1407040f7800a 0xde002803681c3 0x56a07dc00514b9))) (q (q (w 0x1406b40fd800a 0x3fe002845481af 0xb32082c0051455 0x140854107800a) (w 0x42e00281128213 0x5a081c0050205 0x140f84017800a 0x34e00280d2821b)) (q (w 0x52a087c00503d9 0x1409f4113800a 0x45e002815e822b 0x79a088c0050221) (w 0x140e34119800a 0x47600281248237 0x93208fc00503d5 0x141174123800a))))))) (q (q (q (q (q (q (w 0x74c4b08040800b 0x496069810f023a 0x10404f807f0091 0x34c087811d006a) (w 0x7d44f081f6806b 0x1260838d028083 0x4ac501820104c9 0x1a34020803e80ff)) (q (w 0x218c08f87290e3a 0x21a42f680570b46 0x4c069810f0426 0x4c3b980530142) (w 0x10600982b1007f 0x104434810d1b59 0x252a093c013106a 0x1c3c188832b0afa))) (q (q (w 0x17342a98e330a26 0x16d443182e300d6 0x167c03381cb021a 0x49c1bd804110d2) (w 0x534009800d108a 0x28201fc0d3007e 0x4c435803f0026 0xfe009800d11f2)) (q (w 0x10601f8125009d 0x1d5c0fa80790149 0x474136828103ee 0x47c18a80d3021e) (w 0x33dc3bb810f006a 0x1694394868d0cf2 0xd601f80530082 0x10609281370ef9)))) (q (q (q (w 0x1d7400b81430149 0x29e43838cb100cf 0x154c0878213107e 0x2860868d0280f3) (w 0x1df4020807910f5 0xfc02980350142 0x3a40a98b52806b 0x10667b807b1092)) (q (w 0x1e601a8013001a 0xc545018d2b0445 0x1cf434686790c42 0x1e443d87bb180a) (w 0xd404980d303a6 0x1e404980d4823b 0x2bc03f87ba81ab 0x1ce434686790e1a))) (q (q (w 0x321c06a873d0e6e 0x21ec2a9803510fe 0x24c08e8079107e 0x20fa03ccadd006b) (w 0x21ea03fc76d01c2 0xd2049c7770092 0xfc029809319aa 0x1c4564409380f2)) (q (w 0x1ec09b883901d2 0x335443d884910fa 0xd4009800d04fa 0x4e0498079007e) (w 0xb7201ac557110d 0x1e6173807182e2 0x122c213817308e9 0x7d467c40938b7e))))) (q (q (q (q (w 0x26c0be87ad04da 0x34c258810f012e 0x3441881d31086 0x2d200ac00d002a) (w 0x942d387290d1a 0x321c00a826310b2 0x179c64140158026 0x16ec2c58e57019a)) (q (w 0x213c0e9810d00ca 0x196069800d1062 0x26e03b80831261 0xfc006801500ca) (w 0x1d6c3d640158026 0x2be56e801480cb 0x3405accd51091 0x4c05780150136))) (q (q (w 0xc03b4015801a 0x8640098025001a 0x242001c013001a 0x168c394868d0026) (w 0x4c006821b0006 0x4c00682190006 0xa42f380768007 0xc0e5810d01a2)) (q (w 0x4c01f800d01a6 0xf02001c01506f6 0x4c001807719aa 0x7740fb4003801a) (w 0x39407a8544801b 0x62009c8f50036 0x89200ac05100b6 0xa2c63a401b821e)))) (q (q (q (w 0x2cc5ac82e3016e 0x6c0908147028a 0x9608780990216 0x59c1f8819f019d) (w 0x640cf82268053 0xa40a381450166 0x304085842f094a 0x94014c10f0132)) (q (w 0x9603a803d15ba 0x2fc029852900ad 0x51c0a2814316b2 0x17b408780290036) (w 0xc3be80990216 0x6e00188731012 0xb640d783e502c9 0xf4439e86790c7a))) (q (q (w 0x154c2778c05190a 0xc439887f10f6 0x1a0c188831504f2 0xa63dd812b1652) (w 0x1eec01484050e35 0x9cc10180868053 0x334c0e086830c46 0x1ba01ec55314f2)) (q (w 0xfe4ba8087111e 0x229c3138af70025 0x4e34186870d16 0xfc36e812f04c9) (w 0x25d413c827300de 0x6a009c013062a 0x374200dc0250052 0x37146c982790276)))))) (q (q (q (q (q (w 0xc5445c8abb180a 0x1ca433c868d1012 0x1eb42d2871d118a 0x213c00188471096) (w 0x9c42e401b8036 0x2a64431401b8036 0x6c43480258b4e 0x9e0b188528037)) (q (w 0x1214014c0690bc1 0x58a01fc331112e 0x169c38e88c5166a 0x17140b74051990e) (w 0xc0de81dd005a 0x96028802480af 0x1d740908b810c41 0x14608481b102d2))) (q (q (w 0x2b9459080b90bad 0x4540518143043a 0x16e001810f0246 0x16c17180f310f5) (w 0x25c06b805100a6 0x21cc21d8809021e 0xc2f688690efa 0x1b6c2be8e0a80a3)) (q (w 0xb202dc9bb099e 0x43c06d81170236 0xb6001806b0212 0x1a600188731012) (w 0x1e7402dc48f00b5 0x20fc2f6805300d2 0x21a4439801b00a2 0x14600180250efa)))) (q (q (q (w 0x2f43dd80a91795 0x1cf402b80730c7a 0x318c2f0875d1a56 0x345c2de80c300d6) (w 0x221c03585db011e 0x17b402a8003090a 0x2aea02ac869107e 0x15202bc4d311ca)) (q (w 0x1e7202ac869013a 0x1445d48055171e 0xc00d802510d2 0x217442c80268037) (w 0x11a00dc01b102e 0x9608180190232 0xd544d683d30099 0x246a003c003000e))) (q (q (w 0x6c2f58043021a 0x20dc0098794804f 0xc643877510de 0x18f45e587aa808f) (w 0x178c0b2873d07ca 0xf4417682e7162e 0x94c27781210292 0x20ec41c878d0aa6)) (q (w 0x17412b80470eda 0x434019859f01fe 0x307440181e0808f 0xc026c42f1876) (w 0x144242808880a3 0x95c02e8777080a 0x132028c59f021a 0xc086859f04ae))))) (q (q (q (q (w 0x2c43db8012809b 0x12142e78c6901ee 0x95c494891b085e 0x144026859f021a) (w 0x6c0198c87008e 0x167c0024013804e 0x167c0848110800b 0x10146dd886c808f)) (q (w 0x1360018005106e 0x3640e681a50e69 0x16f408b801f1166 0x3e200fc5d915c2) (w 0x1cdc6be8b6512ca 0x361c08983dd0e16 0x14fc2a0801f090a 0xcc420285531916))) (q (q (w 0x1ac3b787790eda 0xc42028c4ef190e 0x1a3439c831500be 0x1a4c4b486ff0df6) (w 0x121424680c50cb2 0x154c0e082010302 0x31a43d5405595e6 0x321c418883b00aa)) (q (w 0x37c012804700a2 0x14009804d00d6 0x6c08680270066 0x1ed2028c5530e92) (w 0x1ddc41c84050e36 0x37c012804700a2 0xcc002810d00d6 0x2daa028c01b004e)))) (q (q (q (w 0x321439a83690126 0xa243d58b1b180a 0xec53c86d90dd2 0x7d4006405589de) (w 0x48414582510376 0x5b40b48039013e 0x6402c81190246 0x20c42a9804d00aa)) (q (w 0x1443c68013025a 0x3ac08f800502ee 0x6c08680270066 0x321c002876d037e) (w 0x6c01380330b3e 0x16c424400d9bb6 0x1400688390f2e 0x9c0198013009a))) (q (q (w 0x31a006c0510036 0x4b441c89a10aa6 0xe6002814d1062 0x301a02ac0331bb6) (w 0x1e5c424848f01d2 0x3401c840500aa 0x9c0198013009a 0x92006c0510036)) (q (w 0x5dc086806b008e 0x1c448c4013800a 0x3014642873506ba 0xb8c04f825d004b) (w 0x14fc242848b003e 0xe611b85430a82 0x29e41bf86b70015 0x6434e86f70222)))))))) (q (q (q (q (q (q (w 0x13bc4328123014e 0x2e00188610662 0x942df80930261 0x2c171809f04ba) (w 0x15042a187b10072 0x219440d8861046e 0x211400987930006 0x1441a805d02ee)) (q (w 0x2e086859f10c6 0x1cd45b2864d0bbd 0x121425380a707ba 0x15042a18201003e) (w 0xcc411b81c10a7e 0x206c073806b108a 0x2184002883510ca 0xc08688630aa6))) (q (q (w 0x219440d803c8027 0x1dcc002883510c6 0x3400580130f26 0x1600d80270066) (w 0x140018cd50475 0x218448880048017 0x16001800b10c6 0xc439840700a5)) (q (w 0x36635877c8017 0x173c0454013821e 0x73c071858d019e 0x1140d7401b84ae) (w 0x19fc3b7401f8c2a 0x163408c80ee804b 0xc08685b90192 0x2ac0b98610804f)))) (q (q (q (w 0xa143dd81af0356 0x1be43868c110cc2 0x1cf439b87390c7a 0x35bc60282030402) (w 0x21ec43f8c870aa6 0x20fc04b81690242 0x1e74006810b0016 0x14c1df801301fe)) (q (w 0xcbc07c400d800a 0x15ec34d857909f6 0x231438685e112ca 0x1b6c36c86df112e) (w 0x230c26980570ab6 0x21fc00684050e92 0x321c029800b077e 0x209c002400d800a))) (q (q (w 0x2c404800c8027 0x2602005c0050026 0xf0c01681d1015a 0x2594154857b0c12) (w 0x364c5a08abb0bc2 0x1a3444b88c511ea 0x1ca438f871d0e4e 0x212c0098c6b0b4e)) (q (w 0x2c4278077108e 0x19fc2f68459190e 0x21d2005c003000a 0x3600188730a56) (w 0x41c0858cd50035 0xc3ba886d106e 0x42c086801a805b 0xce3bb88390037))))) (q (q (q (q (w 0xc4368ceb0059 0x1eac090801e805b 0x1e3408f81690cfa 0x42c00d80271076) (w 0x7e00180e7021a 0x73c65e809516d9 0xd6400f876d0e7e 0x1b6431e86f9162e)) (q (w 0x279c100873d0e6e 0x35bc602800914f2 0x321c0028ceb0aa6 0x1b6409089708013) (w 0x101408f84d302d2 0x42c00d8033004e 0x43400280090eee 0x2c0028053005a))) (q (q (w 0x202401640098026 0x24005800500a6 0x32fc58b40098026 0x1cdc0be86f90232) (w 0x35bc602809703ea 0x4344238013004a 0x21246758085039e 0x1422c800b0106)) (q (w 0x212466a80030012 0x2c00284590106 0x21e400240098012 0xa9c2d340058012) (w 0x37c0d980808013 0x540c8400b821e 0xefc13180648027 0xc000401b80a6)))) (q (q (q (w 0x960368085003f 0x9e087804f0ef9 0x1a1c4ac85a510f5 0xb613e831519aa) (w 0xa046694027804e 0x1df406b81b70eba 0xce0028cf7005e 0x35c0db817b10f5)) (q (w 0xcc3bb8857000a 0xcc40144027804e 0x1c743b78897118a 0x4403584b30e3e) (w 0x1df43b0876d0b4a 0x14c00287710eea 0x1ea008c003004e 0xce00284c919aa))) (q (q (w 0x29200fc01f1065 0x1d0406580170f16 0x2c3ce88251c56 0xcc002810f003e) (w 0x2e01380530022 0x5c05281150f15 0x209440c875505c6 0xc002810f10e6)) (q (w 0x1fc2b280668023 0x14087855319ee 0x51c0528756802f 0xb8c08a81230032) (w 0x1408788251032 0x1f403c869a8033 0x1a1434480930e1a 0x159418a855b0ab2)))))) (q (q (q (q (q (w 0x212403f80670502 0x43c64380170032 0x1400f81050022 0x372419580288023) (w 0x111200bc0050956 0xcc444a84410316 0x225c46280170ede 0x1c7c38e82e311de)) (q (w 0x1df43b685a51032 0x1400f80110eea 0x9c005802d0006 0x2a643da400b80a6) (w 0x2e00587bb0b4a 0xda008c00315e1 0x2c2d0802f0092 0x2840364017800a))) (q (q (w 0x168401780170042 0x22005c0050016 0x102004c00310de 0x5e00284c9001e) (w 0x22ba00cc2710015 0xfc018401f80c2 0x231438f88ef05c6 0x9a440c83310e3a)) (q (w 0x6400b801f04d6 0x2cd439486790d1a 0x242d2871d118a 0x61422340098016) (w 0x23bc1cd80dd0656 0x2c64516863d0202 0xf443e8873d0e6a 0xc44602841b04f2)))) (q (q (q (w 0x1d7469583150256 0x21fc00586210f76 0x13bc002800f109e 0x154c0e0820110e6) (w 0x321c43d815d0006 0x137464e400f8012 0x2f1c00e80070bb2 0x12ac6e58dc9002a)) (q (w 0x18a003c0031a52 0xe1c0aa85010be2 0x1b04379856d0ad6 0x2b40808b650d4a) (w 0x4ac13287370662 0x2c1a00ac27904e6 0x18e400a80e9030a 0xb8c003884f04ca))) (q (q (w 0xc44136827304f2 0x21cc643812b062a 0x14264803510fe 0xc310875d107e) (w 0x24005800f0f76 0x231457587ba800f 0x1c007c683114e 0x274a003c0090016)) (q (w 0x2c0048007001e 0x265d58926800f 0x1c002806d0142 0x60c00540078016) (w 0x1694394868d10b2 0x1ebc003804310ba 0x75c0294007800e 0x169400d871c8017))))) (q (q (q (q (w 0x2c003400f800e 0x35c434d81da8017 0x156c2c182931ba2 0xcfc16082c50096) (w 0x2c0998b050856 0x225c67b84f70f4e 0x22043ad88a30e3e 0x23145a087290cf2)) (q (w 0x116400685a50e3a 0x3a005c5a1000e 0x13dc3d3800b0046 0x4344d8400b800e) (w 0x2c00288730022 0x43c3be400d8006 0x348c43d400f821a 0xac17181b70eba))) (q (q (w 0x3c42cd80fb01da 0x1b443be808d0116 0x12ac21d800b001e 0x23dc35e400f800a) (w 0x154c27783d11aa2 0x4cc43f800d190e 0x4c01d80fd0f3a 0x1c22c8001107e)) (q (w 0x52400180050016 0x4cc43d80018aa6 0x3c0058007021a 0x1c09980008007) (w 0x3c00186d110f6 0x1a000c00b000a 0xe00587bb0f8a 0x1426480010069)))) (q (q (w 0x3601680018016 0xd2007c1070041 0x1324006800f0da2 0x3600080050016) (w 0x600680090001 0xd401285e70175 0x1c22c80050992 0x4001810d0016)) (w 0xc33f80b48007 0x70002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h16 h27 h28 h31 h32 h44 h47 h52 h56 h58 h59 h62 h63 h64 h79 h108 h115 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z954 27),(R u56 Z2023 56),Z3328⟩,⟨⟨Z176,Z4157,Z176,Z176⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2317 101),Z3613⟩,⟨Z489,(R Z1549 u96 96),(R (R Z2567 u52 52) u58 58),Z3816⟩,⟨Z671,(R (R Z1839 u44 44) u52 52),(R u57 Z2926 57),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4089 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,(R Z2061 u120 120),Z3427⟩,⟨Z288,Z1305,Z2359,Z3656⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2687,Z3860⟩,⟨Z715,(R Z1869 u108 108),Z3052,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),Z3491⟩,⟨Z404,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2409,Z3715⟩,⟨(R u27 Z532 27),Z1750,(R u56 Z2765 56),Z3896⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),(R u63 (R u57 Z3118 57) 63),Z3984⟩⟩,⟨⟨⟨Z150,Z4133,Z150,Z150⟩,(R u21 Z1133 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3525⟩,⟨Z466,Z1496,Z2481,Z3762⟩,⟨Z603,Z1774,(R u63 Z2826 63),Z3918⟩,⟨Z906,(R u37 Z1961 37),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z988 u91 91) u115 115),(R u56 Z2030 56),Z3339⟩,⟨Z180,(R (R Z1232 u96 96) u120 120),Z2333,Z3617⟩,⟨Z496,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2586,Z3827⟩,⟨Z689,Z1845,(R u121 Z2935 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u57 Z2074 57),Z3436⟩,⟨Z300,(R (R Z1314 u28 28) u58 58),Z2366,Z3663⟩,⟨Z517,(R u101 (R u65 Z1704 65) 101),(R (R Z2694 u115 115) u120 120),Z3864⟩,⟨Z723,(R u37 Z1879 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4117 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),Z3505⟩,⟨Z429,Z1434,Z2435,Z3721⟩,⟨(R (R Z559 u79 79) u91 91),Z1754,Z2796,Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),Z3188,Z3996⟩⟩,⟨⟨⟨Z157,Z4138,Z157,Z157⟩,(R u85 Z1159 85),(R Z2218 u108 108),Z3568⟩,⟨Z472,(R u32 Z1511 32),(R Z2486 u108 108),Z3775⟩,⟨(R Z615 u108 108),Z1787,(R u56 Z2862 56),Z3923⟩,⟨Z924,(R Z1983 u47 47),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u52 52),Z2044,Z3384⟩,⟨Z184,(R u57 Z1245 57),Z2344,Z3632⟩,⟨Z500,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2592 u122 122),Z3831⟩,⟨(R Z697 u16 16),Z1856,(R u121 Z2939 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u121 Z2096 121),Z3449⟩,⟨(R (R Z352 u69 69) u79 79),Z1328,Z2370,Z3670⟩,⟨Z521,Z1726,(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨Z814,(R u101 Z1891 101),Z3096,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R (R Z2166 u108 108) u122 122),Z3510⟩,⟨(R u65 Z441 65),(R (R Z1441 u91 91) u96 96),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3742⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1759,Z2806,Z3908⟩,⟨Z896,(R u101 Z1937 101),Z3204,(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z161,Z4143,Z161,Z161⟩,(R u56 Z1189 56),Z2276,Z3574⟩,⟨Z476,Z1532,Z2511,Z3782⟩,⟨Z621,Z1798,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3930⟩,⟨Z932,(R u101 Z1995 101),Z3317,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1033,Z2052,Z3399⟩,⟨Z261,(R u121 Z1271 121),(R Z2354 u62 62),Z3651⟩,⟨Z504,Z1659,(R (R Z2615 u52 52) u59 59),Z3837⟩,⟨Z708,(R Z1865 u108 108),(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨Z87,(R Z4107 u115 115),Z87,Z87⟩,(R u85 Z1066 85),(R u121 Z2109 121),Z3463⟩,⟨Z400,(R Z1338 u122 122),Z2374,Z3708⟩,⟨(R u27 Z528 27),Z1730,(R u101 (R u85 Z2742 85) 101),Z3884⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u108 108) u122 122),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z2170,Z3519⟩,⟨Z459,(R u21 Z1452 21),Z2469,Z3758⟩,⟨Z594,Z1765,(R u63 (R u56 Z2814 56) 63),Z3912⟩,⟨Z901,(R u101 Z1941 101),(R Z3209 u122 122),Z4012⟩⟩,⟨⟨⟨Z172,(R Z4149 u115 115),Z172,Z172⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2310 101),Z3579⟩,⟨Z480,Z1544,Z2560,Z3787⟩,⟨Z651,(R Z1817 u115 115),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3934⟩,⟨Z943,Z2016,Z3322,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z956 27),(R u56 Z2025 56),Z3331⟩,⟨⟨Z177,(R Z4158 u62 62),Z177,Z177⟩,Z1214,Z2325,Z3614⟩,⟨Z491,(R Z1550 u96 96),Z2579,Z3817⟩,⟨Z678,(R (R Z1842 u44 44) u52 52),(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4090 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,Z2064,Z3432⟩,⟨Z291,(R (R Z1310 u28 28) u58 58),Z2361,Z3658⟩,⟨Z513,(R u101 (R u65 Z1692 65) 101),Z2688,Z3861⟩,⟨Z718,(R Z1870 u108 108),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1078 21),(R (R Z2140 u44 44) u58 58),Z3495⟩,⟨Z405,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2413,Z3716⟩,⟨Z534,Z1751,(R u56 Z2766 56),(R Z3897 u79 79)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u121 Z3137 121),Z3991⟩⟩,⟨⟨⟨Z151,(R Z4134 u115 115),Z151,Z151⟩,(R u21 Z1142 21),(R (R Z2196 u47 47) u59 59),Z3563⟩,⟨Z469,Z1500,(R Z2482 u108 108),Z3763⟩,⟨Z612,Z1775,(R (R (R Z2853 u115 115) u120 120) u127 127),(R Z3919 u79 79)⟩,⟨Z920,(R u37 Z1970 37),(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u56 Z2031 56),Z3341⟩,⟨Z181,Z1235,Z2336,Z3618⟩,⟨Z497,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R Z2588 u122 122),Z3828⟩,⟨Z690,Z1850,(R u121 Z2936 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u57 Z2076 57),Z3437⟩,⟨(R Z323 u5 5),Z1316,Z2367,Z3665⟩,⟨(R u27 Z518 27),Z1712,(R (R Z2695 u115 115) u120 120),Z3866⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z2150,Z3506⟩,⟨(R u65 Z434 65),Z1435,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3722⟩,⟨(R (R Z564 u79 79) u91 91),Z1755,Z2797,Z3905⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),Z3198,Z3998⟩⟩,⟨⟨⟨Z158,(R Z4139 u62 62),Z158,Z158⟩,Z1180,(R Z2219 u108 108),Z3569⟩,⟨Z473,(R u32 Z1512 32),(R Z2487 u108 108),Z3776⟩,⟨(R Z616 u108 108),Z1788,(R u56 Z2863 56),Z3927⟩,⟨Z928,(R u101 Z1985 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u52 52),Z2046,Z3388⟩,⟨Z185,(R u57 (R u27 Z1248 27) 57),Z2347,Z3644⟩,⟨Z501,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2593 u122 122),Z3832⟩,⟨Z698,Z1857,(R u121 Z2940 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),Z3452⟩,⟨Z353,Z1331,Z2371,Z3680⟩,⟨(R u27 Z522 27),Z1727,(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨Z816,(R u101 Z1894 101),(R (R Z3099 u108 108) u122 122),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R (R Z2167 u108 108) u122 122),Z3512⟩,⟨(R u65 Z443 65),(R (R Z1442 u91 91) u96 96),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3746⟩,⟨(R (R Z589 u28 28) u44 44),Z1760,(R u63 (R u56 Z2811 56) 63),Z3909⟩,⟨Z897,(R u101 Z1938 101),(R Z3205 u122 122),(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z162,Z4145,Z162,Z162⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2285 37),Z3575⟩,⟨Z477,Z1533,(R Z2537 u115 115),Z3783⟩,⟨Z622,Z1800,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3931⟩,⟨Z933,(R u101 Z1997 101),Z3318,Z4031⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,Z1036,Z2055,Z3403⟩,⟨Z262,(R Z1282 u91 91),(R Z2355 u62 62),Z3652⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3854⟩,⟨Z709,(R Z1866 u108 108),(R u121 Z2944 121),Z3956⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u85 Z1069 85),Z2117,Z3465⟩,⟨Z401,(R Z1339 u122 122),Z2375,Z3710⟩,⟨(R u27 Z529 27),Z1732,(R u101 (R u85 Z2745 85) 101),Z3885⟩,⟨(R (R Z827 u79 79) u96 96),Z1905,(R (R Z3104 u108 108) u122 122),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3521⟩,⟨Z460,(R u21 Z1456 21),Z2470,Z3759⟩,⟨Z596,Z1770,(R u63 (R u56 Z2815 56) 63),Z3913⟩,⟨Z902,Z1957,(R Z3210 u122 122),(R Z4014 u62 62)⟩⟩,⟨⟨⟨Z173,(R Z4151 u115 115),Z173,Z173⟩,(R u32 Z1199 32),(R u101 Z2311 101),Z3591⟩,⟨Z484,Z1545,(R (R Z2562 u52 52) u58 58),Z3789⟩,⟨Z654,Z1818,(R u57 Z2923 57),Z3935⟩,⟨(R u27 Z944 27),(R u56 Z2017 56),Z3323,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4043 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u56 Z2028 56),Z3333⟩,⟨⟨Z178,(R Z4159 u62 62),Z178,Z178⟩,Z1220,Z2329,Z3615⟩,⟨Z492,(R Z1552 u96 96),Z2580,Z3823⟩,⟨Z681,(R (R Z1843 u44 44) u52 52),(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u57 Z2067 57),Z3433⟩,⟨(R Z296 u69 69),(R (R Z1311 u28 28) u58 58),Z2362,Z3660⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1698 65) 101),Z2689,Z3862⟩,⟨Z719,(R u37 Z1873 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3496⟩,⟨Z406,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2432 u79 79) u127 127),Z3718⟩,⟨Z542,Z1752,(R u56 Z2769 56),Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u121 Z3138 121),Z3992⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,(R u85 Z1156 85),Z2215,Z3564⟩,⟨Z470,(R u32 Z1501 32),(R Z2483 u108 108),Z3764⟩,⟨(R Z613 u108 108),Z1782,(R (R (R Z2854 u115 115) u120 120) u127 127),Z3921⟩,⟨Z922,(R u37 Z1971 37),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),Z2033,Z3351⟩,⟨Z182,(R u57 (R u27 Z1239 27) 57),Z2340,Z3619⟩,⟨Z498,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2589 u122 122),Z3829⟩,⟨Z691,Z1851,(R u121 Z2937 121),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4099 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3439⟩,⟨Z332,Z1325,Z2368,Z3666⟩,⟨Z519,Z1723,(R (R Z2696 u115 115) u120 120),Z3868⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u101 Z1889 101),Z3083,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z2161,Z3508⟩,⟨(R u65 Z437 65),Z1436,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3724⟩,⟨Z565,Z1756,(R Z2802 u120 120),Z3906⟩,⟨Z883,(R u101 Z1935 101),Z3199,Z4000⟩⟩,⟨⟨⟨Z159,(R Z4141 u115 115),Z159,Z159⟩,Z1182,(R Z2220 u108 108),Z3570⟩,⟨Z474,(R u32 Z1514 32),Z2488,Z3778⟩,⟨(R Z617 u108 108),Z1791,(R u56 Z2869 56),Z3928⟩,⟨Z929,(R u101 Z1986 101),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4027 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1029,Z2048,Z3390⟩,⟨Z186,(R u57 (R u27 Z1251 27) 57),(R Z2352 u62 62),Z3645⟩,⟨Z502,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2610,Z3833⟩,⟨Z700,Z1860,(R u121 Z2941 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R u121 Z2102 121),Z3458⟩,⟨(R Z379 u16 16),(R Z1336 u122 122),Z2372,Z3690⟩,⟨(R u27 Z524 27),Z1728,(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨Z818,(R u101 Z1895 101),(R Z3100 u122 122),(R (R Z3974 u79 79) u115 115)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R Z2168 u122 122),Z3514⟩,⟨(R u65 Z446 65),(R (R Z1443 u91 91) u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3747⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1761,(R u56 Z2812 56),Z3910⟩,⟨Z898,(R u101 Z1939 101),(R Z3206 u122 122),Z4007⟩⟩,⟨⟨⟨Z163,(R Z4146 u62 62),Z163,Z163⟩,(R u32 Z1193 32),(R Z2299 u47 47),Z3577⟩,⟨Z478,Z1536,Z2541,Z3784⟩,⟨(R Z642 u5 5),Z1809,(R (R u56 Z2883 56) u64 64),Z3932⟩,⟨Z936,Z2009,Z3319,(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,(R Z2058 u120 120),Z3412⟩,⟨Z284,Z1288,Z2356,Z3653⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3858⟩,⟨Z712,Z1867,(R (R u121 Z2945 121) u122 122),Z3958⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4109,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),Z2124,Z3467⟩,⟨Z402,(R Z1340 u122 122),Z2377,Z3712⟩,⟨Z530,Z1735,(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z3105,(R (R Z3979 u62 62) u79 79)⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1129,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3522⟩,⟨Z463,(R Z1470 u31 31),Z2471,Z3760⟩,⟨Z597,Z1771,(R u63 Z2823 63),Z3915⟩,⟨Z903,Z1958,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4017⟩⟩,⟨⟨⟨Z174,(R (R Z4152 u62 62) u115 115),Z174,Z174⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2313 101),Z3602⟩,⟨Z486,Z1546,(R (R Z2563 u52 52) u58 58),Z3791⟩,⟨(R (R Z665 u69 69) u79 79),Z1819,(R u57 Z2924 57),Z3937⟩,⟨(R u27 Z945 27),(R u56 Z2019 56),Z3325,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z2029,Z3337⟩,⟨⟨Z179,(R Z4165 u62 62),Z179,Z179⟩,(R (R Z1230 u96 96) u120 120),Z2330,Z3616⟩,⟨Z495,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2583,Z3826⟩,⟨Z688,(R (R Z1844 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u57 Z2070 57),Z3434⟩,⟨(R Z298 u69 69),(R (R Z1312 u28 28) u58 58),Z2365,Z3661⟩,⟨Z516,(R u101 (R u65 Z1703 65) 101),Z2693,Z3863⟩,⟨Z721,(R u37 Z1875 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R Z2142 u58 58),Z3500⟩,⟨(R u1 Z408 1),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2434 u79 79) u127 127),Z3719⟩,⟨Z547,Z1753,(R Z2778 u62 62),Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z3186,Z3994⟩⟩,⟨⟨⟨Z156,Z4136,Z156,Z156⟩,(R u85 Z1158 85),(R Z2217 u108 108),Z3566⟩,⟨Z471,(R u32 Z1503 32),(R Z2484 u108 108),Z3774⟩,⟨(R Z614 u108 108),Z1785,(R (R Z2858 u115 115) u127 127),Z3922⟩,⟨Z923,(R u37 Z1974 37),Z3302,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u52 52),Z2042,Z3352⟩,⟨Z183,(R u57 Z1242 57),Z2342,Z3620⟩,⟨Z499,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2591 u122 122),Z3830⟩,⟨(R Z694 u16 16),Z1854,(R u121 Z2938 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4100 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u121 Z2093 121),Z3441⟩,⟨Z333,Z1326,Z2369,Z3668⟩,⟨(R u27 Z520 27),Z1724,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u101 Z1890 101),Z3085,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R (R Z2164 u108 108) u122 122),Z3509⟩,⟨(R u65 Z440 65),Z1440,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3735⟩,⟨(R (R Z586 u16 16) u28 28),Z1758,(R Z2803 u120 120),Z3907⟩,⟨Z894,(R u101 Z1936 101),Z3200,Z4002⟩⟩,⟨⟨⟨Z160,Z4142,Z160,Z160⟩,(R u32 Z1187 32),(R Z2221 u108 108),Z3572⟩,⟨Z475,(R Z1525 u62 62),(R u57 Z2490 57),Z3780⟩,⟨Z618,Z1796,(R u56 Z2875 56),Z3929⟩,⟨Z930,(R u101 Z1987 101),(R (R Z3316 u96 96) u120 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z2050,Z3395⟩,⟨Z187,(R u121 Z1268 121),(R Z2353 u62 62),Z3649⟩,⟨Z503,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2613,Z3835⟩,⟨Z702,Z1863,(R u121 Z2942 121),(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),(R u121 Z2106 121),Z3460⟩,⟨Z399,(R Z1337 u122 122),Z2373,Z3707⟩,⟨Z525,Z1729,(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨Z821,(R u101 Z1898 101),(R (R Z3101 u108 108) u122 122),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R (R Z2169 u108 108) u122 122),Z3515⟩,⟨Z455,(R (R Z1445 u91 91) u96 96),Z2464,Z3756⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1763,(R u56 Z2813 56),(R Z3911 u115 115)⟩,⟨Z899,(R u101 Z1940 101),(R Z3207 u122 122),Z4008⟩⟩,⟨⟨⟨Z164,(R Z4148 u115 115),Z164,Z164⟩,(R u56 Z1195 56),(R u101 Z2304 101),Z3578⟩,⟨Z479,Z1543,Z2551,Z3786⟩,⟨(R Z643 u5 5),(R Z1814 u115 115),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3933 u115 115)⟩,⟨(R u27 Z941 27),Z2011,Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R Z2060 u120 120),Z3417⟩,⟨Z287,Z1294,Z2358,Z3654⟩,⟨Z507,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3859⟩,⟨Z713,(R Z1868 u108 108),(R u121 Z3028 121),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4111,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2135,Z3488⟩,⟨Z403,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2379,Z3713⟩,⟨(R u27 Z531 27),Z1749,Z2753,Z3895⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u63 (R u57 Z3117 57) 63),Z3982⟩⟩,⟨⟨⟨Z149,(R Z4131 u62 62),Z149,Z149⟩,(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨Z465,(R u85 Z1481 85),Z2477,Z3761⟩,⟨Z602,Z1773,(R u63 Z2824 63),(R Z3916 u62 62)⟩,⟨Z904,(R u37 Z1959 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4020⟩⟩,⟨⟨⟨Z175,Z4156,Z175,Z175⟩,(R u56 Z1201 56),(R u101 Z2316 101),Z3604⟩,⟨Z488,(R Z1547 u96 96),(R (R Z2565 u52 52) u58 58),Z3792⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,(R u57 Z2925 57),(R Z3938 u62 62)⟩,⟨Z946,Z2022,Z3327,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
