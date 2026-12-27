import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (lf 16040468655) (lf 14832853203) (lf 141304157634784)) (node (lf 9887797121271134789636) (lf 136901614280873) (lf 140202833862875) (lf 3211591)) (node (lf 153933305790472) (lf 56630151012359) (lf 1071983720075411622) (lf 3441021)) (node (lf 56627600613383) (lf 14966989007) (lf 2056419) (lf 15435874334))) (node (node (node (lf 303109) (lf 15772336214) (lf 303109) (lf 303109)) (lf 3288670225) (lf 53332555767837) (lf 3457297)) (node (lf 7674638256168252850316) (lf 139100905971869) (lf 193520556802128) (lf 3408215)) (node (lf 1286173) (lf 13356277897) (lf 1007723) (lf 116557896908816)) (node (lf 1333091880732508168) (lf 14027448465) (lf 8389615675) (lf 15436374118))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 121510733455517) (lf 3326245)) (node (lf 1946361861) (lf 21475344432) (lf 8634112179769926238370) (lf 3539297)) (node (lf 123156108116120) (lf 1794255) (lf 139104127393965) (lf 123155503644696)) (node (lf 1532077) (lf 14698602707) (lf 141304224653533) (lf 11275165736))) (node (node (lf 9740061023700435124228) (lf 12416508055) (lf 53332690034775) (lf 3522869)) (node (lf 17044108140551) (lf 55531042021381) (lf 1062977070777794724) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1076488969238724782) (lf 123155772080156)) (node (lf 12684992677) (lf 1540282755446259734) (lf 141304358985919) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 123159530176596) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 16846151899) (lf 3227907)) (node (lf 112710479093893) (lf 11585104751532957909018) (lf 140202699612375) (lf 3162443)) (node (lf 101165808427158) (lf 14430101703) (lf 16712016103) (lf 3359103)) (node (lf 127005338443943) (lf 16040714439) (lf 1859763) (lf 16912449566))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 68725718556749) (lf 3211543)) (node (lf 188435) (lf 1564735) (lf 141302345474257) (lf 3539287)) (node (lf 121508719763613) (lf 127557309087940) (lf 2056427) (lf 16644177936)) (node (lf 128105521225897) (lf 123709085556881) (lf 16980599003) (lf 2031779))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 103915996995749) (lf 123709890928797) (lf 3424553)) (node (lf 5704458245) (lf 2621488) (lf 1603340847750594596) (lf 3457381)) (node (lf 319523) (lf 1053962173398220994) (lf 8523735143) (lf 15771828248)) (node (lf 1532067) (lf 1744981) (lf 1153060609606910140) (lf 139649252048936))) (node (node (lf 11342520455) (lf 104465954128038) (lf 69825498701911) (lf 3375425)) (node (lf 10256524826167014998022) (lf 15369609413) (lf 1612349146651181094) (lf 3457393)) (node (lf 99517145063557) (lf 14832738445) (lf 7315529777) (lf 16644276252)) (node (lf 15906218125) (lf 118211661586583) (lf 1153061709118554334) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 15772319828) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 1810525) (lf 3326211)) (node (lf 25840603766799) (lf 12550824091) (lf 1144037465621479630) (lf 3293515)) (node (lf 17044376608787) (lf 14430036103) (lf 136904835899561) (lf 3473791)) (node (lf 15503581351) (lf 16040714383) (lf 17181909224) (lf 12080930868))) (node (node (node (lf 882795696314450053) (lf 16644833376) (lf 882795696314450053) (lf 882795696314450053)) (lf 1466419) (lf 105181121531399715726983196) (lf 3424537)) (node (lf 14161240211) (lf 8523341871) (lf 1013431976714698912) (lf 3293533)) (node (lf 10551960982613777399830) (lf 127557309087880) (lf 7315693613) (lf 10200793112)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 9372081034554964132026) (lf 98967321215016))) (node (node (node (lf 7305658333200028598407) (lf 16912449643) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101167217918116) (lf 139103053717709) (lf 3195179)) (node (lf 5704687645) (lf 680003) (lf 130307766132933) (lf 3408231)) (node (lf 1859747) (lf 7315529805) (lf 8523735087) (lf 10469228572)) (node (lf 3288703013) (lf 14765695186) (lf 2089087) (lf 117659824472116))) (node (node (lf 92919001325701) (lf 104465551376534) (lf 69825498701855) (lf 3506497)) (node (lf 10268893319) (lf 15369543813) (lf 131407277777095) (lf 3391859)) (node (lf 125905692565637) (lf 5436465223) (lf 202317387923504) (lf 11274616862)) (node (lf 4228243495) (lf 122060220711062) (lf 1148555359906676926) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703017) (lf 68725718605909) (lf 3547567)) (node (lf 10035244958226898321416) (lf 139100906021045) (lf 53332690051153) (lf 3473749)) (node (lf 120407060603027) (lf 127008023044231) (lf 1925227) (lf 10939924496)) (node (lf 26940786663461) (lf 6510223437) (lf 140754200363192) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 123709890978005) (lf 3326235)) (node (lf 5704458259) (lf 17114325179) (lf 1153045214430625952) (lf 3440993)) (node (lf 123705863938201) (lf 1695949) (lf 68726792429613) (lf 10201096216)) (node (lf 483373) (lf 5839151123) (lf 208915598884956) (lf 117659019165736))) (node (node (node (lf 22541666164743) (lf 16913465468) (lf 22541666164743) (lf 22541666164743)) (lf 12416606375) (lf 8265136760400524181660) (lf 3326251)) (node (lf 10182981059645553131524) (lf 1728707) (lf 1062977070778040516) (lf 3539303)) (node (lf 55528894308389) (lf 14027432133) (lf 140203773452495) (lf 10469531676)) (node (lf 11879686309) (lf 1761367) (lf 1720444884831944766) (lf 12080472116))) (node (node (lf 11342585993) (lf 12416524441) (lf 69825364418639) (lf 3227973)) (node (lf 14429642887) (lf 125908377182341) (lf 1071984270166999238) (lf 3219847)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 811091) (lf 14227767326)) (node (lf 91277957943850287122137102) (lf 8255152219) (lf 141304224751841) (lf 1597547))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 12819226791) (lf 16846135515) (lf 3162371)) (node (lf 86321394720901) (lf 136901614280857) (lf 123710025162959) (lf 3227975)) (node (lf 88520954929289) (lf 56630687883271) (lf 136904835916005) (lf 3473789)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 2056403) (lf 876574))) (node (node (node (lf 565253) (lf 16644751446) (lf 565253) (lf 565253)) (lf 401449) (lf 68725987057741) (lf 3178773)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 141302345490653) (lf 3424599)) (node (lf 6241361947) (lf 15638077639) (lf 1941739) (lf 123154966773776)) (node (lf 1333091880732491784) (lf 123709085573265) (lf 8523833435) (lf 1335403))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 3557187621) (lf 139103053766813) (lf 3227943)) (node (lf 3557007385) (lf 2621502) (lf 1876069) (lf 3375461)) (node (lf 123156108116112) (lf 1925327) (lf 1067481769849749676) (lf 125354526933016)) (node (lf 1925293) (lf 14430134419) (lf 141304224522429) (lf 15771959336))) (node (node (lf 84122371432583) (lf 12819259559) (lf 69825498701915) (lf 3391803)) (node (lf 47830836387863) (lf 11953868503918561476612) (lf 1892455) (lf 3375473)) (node (lf 99517413531813) (lf 15906480325) (lf 1144045712696787118) (lf 125354795368476)) (node (lf 11611185293) (lf 12617996332616565440534) (lf 141304358887647) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 125358553464916) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 14698569883) (lf 3252619)) (node (lf 112711552966797) (lf 12819341499) (lf 140202699579599) (lf 3195211)) (node (lf 101165338640520) (lf 15503843527) (lf 136904835915945) (lf 3383707)) (node (lf 11342766215) (lf 13893165199) (lf 1728691) (lf 17046683678))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 68725718556701) (lf 3277079)) (node (lf 10403111059) (lf 4228341791) (lf 141302345474209) (lf 3359067)) (node (lf 990879889489084556) (lf 114362498449544) (lf 1941613) (lf 138548129792016)) (node (lf 128105521160329) (lf 15101206673) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 103916265447589) (lf 139103322218701) (lf 3457321)) (node (lf 5704687641) (lf 1597507) (lf 1603336999258325028) (lf 3506533)) (node (lf 1351843) (lf 1679437) (lf 7449927759) (lf 16644243480)) (node (lf 1925307) (lf 6241820741) (lf 1153060609606779068) (lf 12080144436))) (node (node (lf 84122371432581) (lf 104465954128022) (lf 53332690001951) (lf 3408193)) (node (lf 10256777031044682629126) (lf 13758931077) (lf 1612345298024710182) (lf 3482023)) (node (lf 125906229469349) (lf 15906480269) (lf 202317522370640) (lf 138548935098396)) (node (lf 3288719399) (lf 122060220809414) (lf 1153061709118554302) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 16644735060) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 53332555817045) (lf 3350935)) (node (lf 25840603750407) (lf 16845856923) (lf 1144037465621446862) (lf 3342667)) (node (lf 32437673631771) (lf 15503777927) (lf 15638241449) (lf 3506559)) (node (lf 15503515783) (lf 1712209) (lf 140754200363192) (lf 1335363))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 945853788618670227) (lf 8523341855) (lf 1153045214564941984) (lf 3318163)) (node (lf 10551960982613777399822) (lf 127557309071496) (lf 8389501005) (lf 10939990040)) (node (lf 8560118005452542083208) (lf 6107603027) (lf 2072701) (lf 11274838056))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 103366241173668) (lf 121510330736797) (lf 3244331)) (node (lf 5704687621) (lf 811075) (lf 130307766132901) (lf 3424615)) (node (lf 1351717) (lf 6241755205) (lf 69826438291535) (lf 10940022812)) (node (lf 7315267629) (lf 14295908548) (lf 69826438225983) (lf 123157382692916))) (node (node (lf 10268778629) (lf 12416622761) (lf 69825364451415) (lf 3522881)) (node (lf 118207768879239) (lf 125908377247941) (lf 128108608413863) (lf 3252619)) (node (lf 125906229436549) (lf 6376005711) (lf 1007715) (lf 12080021534)) (node (lf 3154436111) (lf 999917328870719638) (lf 141304359002361) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 26941055115281) (lf 68725718605853) (lf 3383707)) (node (lf 10035389090457605734408) (lf 139100906021021) (lf 193520556818524) (lf 3490133)) (node (lf 102265051635858) (lf 8486466157489704943750) (lf 893035) (lf 92368640737296)) (node (lf 10920688686960707141640) (lf 6510223377) (lf 2056315) (lf 15033720928))) (node (node (node (lf 1543626759) (lf 15772450916) (lf 1543626759) (lf 1543626759)) (lf 12148170899) (lf 139103322218715) (lf 3359007)) (node (lf 3557007379) (lf 17114325167) (lf 1859683) (lf 3473761)) (node (lf 123705863938193) (lf 1679555) (lf 139104127590605) (lf 13087473688)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 208915598770268) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 17047683198) (lf 22541666164741) (lf 22541666164741)) (lf 12416606359) (lf 9298167940976811278492) (lf 3457325)) (node (lf 1237015) (lf 1859779) (lf 1062977070778040484) (lf 3211631)) (node (lf 55528088969221) (lf 14832771277) (lf 140203773452463) (lf 13087506460)) (node (lf 12685025453) (lf 1540282755446358086) (lf 1720444884026638398) (lf 15772057652))) (node (node (lf 11342651529) (lf 16711622825) (lf 69825364418591) (lf 3293509)) (node (lf 963853893275631750) (lf 8412670172895966150788) (lf 1071984270166999206) (lf 3375485)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 811059) (lf 14362001438)) (node (lf 11879702695) (lf 6241869851) (lf 141304291885304) (lf 2031683))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 14832853147) (lf 3187075)) (node (lf 95117487743109) (lf 136901614182553) (lf 140202833862871) (lf 3293511)) (node (lf 101715631349911) (lf 12027664488512300269574) (lf 15638257893) (lf 3506557)) (node (lf 10847144907794593103878) (lf 14027448463) (lf 2056371) (lf 1925150))) (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 3288670225) (lf 53332555702301) (lf 3277077)) (node (lf 7674638256168252833928) (lf 851282596235411612) (lf 141302345490641) (lf 3473751)) (node (lf 6241361933) (lf 15637995657) (lf 1958123) (lf 125353990062096)) (node (lf 128104447402149) (lf 15101206733) (lf 8523833403) (lf 1925283))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 169328347856932) (lf 123709890928845) (lf 3375401)) (node (lf 5704491033) (lf 21475344432) (lf 59930162274341) (lf 3391845)) (node (lf 123156108083344) (lf 1794243) (lf 1135037413930401964) (lf 126454038577176)) (node (lf 1433763) (lf 14698569875) (lf 139104127525053) (lf 16644374568))) (node (node (lf 9731907719) (lf 12013854871) (lf 53332690034719) (lf 3277119)) (node (lf 47830433718279) (lf 11953940561512599404548) (lf 61029808136231) (lf 3408241)) (node (lf 95119098552453) (lf 13758931085) (lf 7449976913) (lf 126454307012636)) (node (lf 15906218149) (lf 122609976631495) (lf 141304358887615) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 126458065109076) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 16846119067) (lf 3260675)) (node (lf 918828892453707908) (lf 12685107355) (lf 1008928926708973774) (lf 3244363)) (node (lf 828750302635278472) (lf 13893165191) (lf 15638257833) (lf 3408255)) (node (lf 15503532199) (lf 16040845519) (lf 137454121795762) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 97318457409704) (lf 68725718491165) (lf 3375385)) (node (lf 12013723795) (lf 8523341883) (lf 141302345375905) (lf 3178845)) (node (lf 990895282651873420) (lf 1044949476048404616) (lf 8389501029) (lf 139647641436176)) (node (lf 6789194545579406164104) (lf 1008921229322190992) (lf 17114816731) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 2031723) (lf 13355901063) (lf 13355901063)) (lf 846777897163571364) (lf 123709890863261) (lf 3506473)) (node (lf 3557007365) (lf 565315) (lf 13134568224772871192612) (lf 3539301)) (node (lf 1368227) (lf 5436448837) (lf 7449927727) (lf 138548666662936)) (node (lf 1053944579064430754) (lf 1531274456545771588) (lf 1139548160517701820) (lf 13087703092))) (node (node (lf 92918464454789) (lf 101167016493206) (lf 69825498701903) (lf 3440961)) (node (lf 10268893331) (lf 15369674949) (lf 1612349146650951718) (lf 3539313)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 202317522370608) (lf 139648446742556)) (node (lf 4228259887) (lf 122060220809366) (lf 1153061709118423230) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 68725987057755) (lf 3416479)) (node (lf 43433863667727) (lf 9224227824150620029082) (lf 1144036915530088654) (lf 3178833)) (node (lf 50029859676187) (lf 127008023109831) (lf 16712016041) (lf 3539327)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 17181909176) (lf 1597603))) (node (node (node (lf 1543577607) (lf 139653010145376) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 1946361875) (lf 69823216705567) (lf 9445746397716005126304) (lf 3375457)) (node (lf 10551960982613777367054) (lf 745549) (lf 8389500973) (lf 92369177608216)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 1711436586065690716) (lf 13087604776))) (node (node (node (lf 13745036271623) (lf 17046683755) (lf 13745036271623) (lf 13745036271623)) (lf 103366442524836) (lf 139103053717661) (lf 3260715)) (node (lf 10182836931263069306884) (lf 1614019) (lf 128108474179749) (lf 3457383)) (node (lf 29140078370853) (lf 7315497029) (lf 69826438291503) (lf 92369446043676)) (node (lf 7315234853) (lf 120960574963908) (lf 1720444884832075870) (lf 125356405981236))) (node (node (lf 92919001391241) (lf 12416622745) (lf 52232909938719) (lf 3547567)) (node (lf 14429659287) (lf 117111747289221) (lf 127008828350631) (lf 3449251)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 1007699) (lf 548894)) (node (lf 7449468967) (lf 6376104027) (lf 141304359002337) (lf 15436636262)))) (node (node (node (node (lf 73733) (lf 126458199326806) (lf 73733) (lf 73733)) (lf 3288702993) (lf 53332555767885) (lf 3178761)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 1585320401457348688) (lf 3539285)) (node (lf 119859250954395) (lf 14027382981) (lf 909419) (lf 98965710602256)) (node (lf 1333091880732508196) (lf 12396644407632502292496) (lf 8523849851) (lf 15301640227))) (node (node (node (lf 2617434119) (lf 16644866148) (lf 2617434119) (lf 2617434119)) (lf 1532083) (lf 123709890977949) (lf 3522847)) (node (lf 5704491027) (lf 139650796044462) (lf 6913040483) (lf 3490145)) (node (lf 123705863905425) (lf 1794253) (lf 139104127590573) (lf 116558433779736)) (node (lf 1433773) (lf 14698586323) (lf 141304224768221) (lf 125355600674856))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 12819308711) (lf 9298154428528259072156) (lf 3359023)) (node (lf 17044108140563) (lf 1613893) (lf 1044961022799544484) (lf 3285391)) (node (lf 55528894341157) (lf 15906513101) (lf 131407143362735) (lf 116558702215196)) (node (lf 11879686285) (lf 1540282755446358038) (lf 141304358985967) (lf 16644472884))) (node (node (lf 6198790635083801870468) (lf 16711622809) (lf 69825364353055) (lf 3342661)) (node (lf 1253401) (lf 1630279) (lf 1044962122311188646) (lf 3391869)) (node (lf 1368103) (lf 7449731087) (lf 679987) (lf 15033171998)) (node (lf 12819243183) (lf 104576584825608357357961242) (lf 141304291885280) (lf 2031811))))) (node (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 14967070931) (lf 3195139)) (node (lf 112710479126669) (lf 1116994424494424216) (lf 140202833862863) (lf 3342663)) (node (lf 87971199107208) (lf 12027736546106338197510) (lf 128108608659625) (lf 3539325)) (node (lf 11745435815) (lf 14966972615) (lf 1859795) (lf 2031646))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 401425) (lf 68725987057693) (lf 3326229)) (node (lf 1204243) (lf 1135011022429847708) (lf 141302345490593) (lf 3490135)) (node (lf 103914654638235) (lf 15638077577) (lf 1925347) (lf 126453501706256)) (node (lf 101716168319113) (lf 14027432081) (lf 17114833147) (lf 2031651))) (node (node (node (lf 13355786375) (lf 16644882534) (lf 13355786375) (lf 13355786375)) (lf 101716973740197) (lf 139103322218709) (lf 3408169)) (node (lf 3556974597) (lf 21475344432) (lf 1603340847750594628) (lf 3424613)) (node (lf 303139) (lf 1925339) (lf 1957999) (lf 10201423896)) (node (lf 1532079) (lf 8043744303020015894674) (lf 1153060609606910172) (lf 138549740404776))) (node (node (lf 10268778631) (lf 12819161239) (lf 53332690001999) (lf 3350935)) (node (lf 47830836371463) (lf 14295867589) (lf 1612349146651181126) (lf 3441009)) (node (lf 125905692598437) (lf 15906611405) (lf 7449747505) (lf 10469859356)) (node (lf 15906349229) (lf 122609976631447) (lf 141304358756543) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 14227955796) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 9224371956933029675162) (lf 3293443)) (node (lf 17043571204103) (lf 16845873339) (lf 1144037465621479638) (lf 3260747)) (node (lf 101165808427144) (lf 15503909063) (lf 16712016101) (lf 3441023)) (node (lf 127004935774343) (lf 14966972559) (lf 141303956185273) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 97318457409680) (lf 105181121531399715726983244) (lf 3408153)) (node (lf 14161207443) (lf 4228243487) (lf 1153045214564942032) (lf 3277149)) (node (lf 990895282853224588) (lf 127556637982856) (lf 7315693645) (lf 85772107743256)) (node (lf 8560118009301034123428) (lf 1728595) (lf 17114816699) (lf 17046986878))) (node (node (node (lf 13356032135) (lf 2031851) (lf 13356032135) (lf 13356032135)) (lf 103366442524850) (lf 139103322218653) (lf 3522857)) (node (lf 5704491013) (lf 581699) (lf 1603340847750348836) (lf 3359079)) (node (lf 1466531) (lf 6241787981) (lf 8523735119) (lf 139648178307096)) (node (lf 1417261) (lf 120960574963908) (lf 1153060608667254972) (lf 116560312827956))) (node (node (lf 9731907717) (lf 104465954029718) (lf 53332689936415) (lf 3473729)) (node (lf 118207768879251) (lf 14295801989) (lf 128108608643271) (lf 3359091)) (node (lf 125906229502117) (lf 1695823) (lf 202317522141232) (lf 1335326)) (node (lf 7449485359) (lf 118211594469526) (lf 1153061708313116862) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 401455) (lf 53332555816989) (lf 3514795)) (node (lf 113261375774854) (lf 103916399665309) (lf 1843297) (lf 3391829)) (node (lf 10404369013426366930962) (lf 127007486173319) (lf 1117020816129425576) (lf 83572547584016)) (node (lf 1384489) (lf 5436465169) (lf 16712007864) (lf 14228414548))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 1482931) (lf 105181121531399715324264476) (lf 3522841)) (node (lf 3556974611) (lf 11732696719070832476190) (lf 1153045214564843680) (lf 3408225)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 68726792429645) (lf 98966247473176)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 208915598884972) (lf 116559507521576))) (node (node (node (lf 22541129293831) (lf 17047576702) (lf 22541129293831) (lf 22541129293831)) (lf 12819308723) (lf 139103053652125) (lf 3309867)) (node (lf 10182981046451145162756) (lf 1630403) (lf 130307497435301) (lf 3506535)) (node (lf 55528357437477) (lf 7315628109) (lf 110621361574202983892762670) (lf 98966515908636)) (node (lf 11068532859376786243596) (lf 14765695172) (lf 1720444884832075838) (lf 126455917625396))) (node (node (lf 10268844169) (lf 16711622837) (lf 69825364451359) (lf 3178821)) (node (lf 14429642899) (lf 125907840311429) (lf 131407143297191) (lf 3187075)) (node (lf 8412526040113757855906) (lf 6375989319) (lf 1007667) (lf 1597470)) (node (lf 7449600047) (lf 6241869907) (lf 141304358969569) (lf 1925187)))) (node (node (node (node (lf 4630585349) (lf 14362173526) (lf 4630585349) (lf 4630585349)) (lf 401453) (lf 68725987057749) (lf 3178765)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 193520556818512) (lf 3359063)) (node (lf 119859250946194) (lf 15637995717) (lf 876643) (lf 13087408144)) (node (lf 1333088032240467976) (lf 15101206735) (lf 8389615707) (lf 15302156388))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 1466515) (lf 139103053766869) (lf 3309861)) (node (lf 5704687635) (lf 21475344432) (lf 15504023779) (lf 3514795)) (node (lf 88521156264080) (lf 1695939) (lf 130307497500845) (lf 117657945423896)) (node (lf 1417379) (lf 14295916691) (lf 141304224768189) (lf 126455112319016))) (node (node (lf 9739988966106397196292) (lf 12819308695) (lf 1826911) (lf 3391797)) (node (lf 47830433718291) (lf 55531042086981) (lf 1062975421309026468) (lf 3309935)) (node (lf 55528894275589) (lf 14027432077) (lf 1144045712696983758) (lf 117658213859356)) (node (lf 15906250925) (lf 1540278906820018198) (lf 141304358985951) (lf 138550545711156))) (node (node (lf 24740957921293) (lf 101716973658265) (lf 123710025195735) (lf 3162439)) (node (lf 1677910025) (lf 56630687948871) (lf 1071984270166769830) (lf 3416479)) (node (lf 56628003282983) (lf 14027448519) (lf 1666398938913718322) (lf 15301640222)) (node (lf 11879702671) (lf 14967087323) (lf 141304291852512) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e17f846707b5 0x101c13883e70919 0x1bd435c43e78b16 0x9aa430c6310d73) (w 0x16742ec4863846e 0x219e1d883dc90cb 0x21a62da85750799 0x1b12435c5750bb1)) (q (w 0x21b637286c58dfe 0x18b430d869f07c1 0x21c6235886f8202 0xfaa439c46b07c1) (w 0x1c2c34f48758916 0x21e637f86fc90ef 0x126c2da887b8d6e 0x21fe29b842310fb))) (q (q (w 0x175a440c58909f5 0x160c2f448838a92 0x4bc146811e910b 0x160c1e8412b8256) (w 0x169c2e348878b8e 0x222e38587089113 0x16e42ec888d8df6 0x93a447c59d08f6)) (q (w 0xfc20d3c253034e 0xf4a448c4830612 0x22562c1889385de 0x16d444bc8790dc9) (w 0x38c43948998ad6 0x226e2f9888890e7 0x22763ee87df0fc2 0x166244fc4bd09cd)))) (q (q (q (w 0x1bfc33548a18a2a 0x22962d385ca9147 0x1c24453c70b0d69 0x15fa455c49f1153) (w 0x1f12377c61b0dde 0x1a9213fc27f0506 0x1a5a456c6d50dd6 0x143c3a548af8dfe)) (q (w 0x144c26c48b18e86 0x229e453869e9167 0x13f245ac18d09f9 0x1afc35e48b7861e) (w 0x127c45dc6711173 0x228c32f48bd858a 0xc3c1f748bf857e 0x230e2ba85d49183))) (q (q (w 0x1f72462c2e7079d 0x9fe13f87b1050a 0xfc2463c5a70b91 0xa0445048c98622) (w 0x233638586689197 0x1bea467c5f51149 0x18a407448d18e16 0x18a617383d681d3)) (q (w 0x234e208852b0b99 0x1b3c46ac70b0dc5 0x236628a859691af 0x1a4246dc2ed0fa9) (w 0x6ec19b86570d66 0x237e11d824e91bb 0x1962470c3110031 0xf4232cc1bb0c26))))) (q (q (q (q (w 0x21ac1ed48e38776 0x239e0c5826e91cb 0x172a2bdc57b0995 0xaa416348e98542) (w 0x23b622a83d091d7 0x23be22084530691 0x197a478c8bb058d 0x1ff400c48f38dfe)) (q (w 0x1bac34c47fd8f52 0x114c1eb46998d92 0xa8412748f585ce 0x23e615c81cc91ef) (w 0xb1c47dc8cd0e11 0x1a6e35f869a91fb 0x1d3247fc5f30b25 0xa042c94901883e))) (q (q (w 0x238616b88e09207 0x6ca482c1390ef9 0x1b3a483c14b029a 0x242e36189098e16) (w 0x9b2486c5a30bb1 0x16a4207490f8b16 0x244e118826c9223 0x1c2232bc6570375)) (q (w 0x24562eb88d591aa 0x4661e28119081d 0x6248bc8fb1105 0x9b23bbc76f0eee) (w 0x23da48cc14d029e 0x3b400c48f7846e 0xf4248dc80501e2 0x1bd438048ef91de)))) (q (q (q (w 0x247e29685ba923b 0x1f42490c4270b71 0x248e2cb82770186 0x23bc1de88f50691) (w 0x248e491875f11df 0x16da492c2230591 0x9dc39b4927911a 0x9f439e492984fa)) (q (w 0x24b62de858c9257 0x191a451c8a30df9 0x9140ce865f0dfe 0xb2232fc1590446) (w 0x1bd4336492f844e 0xbb426e49318c92 0x24d61de83489267 0xb9c49bc45107ad))) (q (q (w 0xccc1ad83d69273 0x197c3a1493b85ce 0x24ee49d80271266 0x117c23485f10e9d) (w 0x1bec30d869f07b6 0x109c49d85770b72 0x97439a89390e9a 0x165c0be873704f6)) (q (w 0x24f613b85969273 0x15f41e985831271 0x1cd4173817d1276 0x15f639b859704f6) (w 0x6449cc3bf07a5 0xbf416b82e70afa 0xf422bec04f029a 0x163249dc3bd0806)))))) (q (q (q (q (q (w 0xd241de893b04b2 0x23bc397893d0afa 0xc3c185873f0b2e 0x13d427b84f305ae) (w 0x11ac398457d8e92 0x24fe0a9819c9277 0x1c3c351c6f50d45 0xb1a4a1c3db1283)) (q (w 0x251e39889458566 0x18224a4c5a70bd1 0x14329894b8de6 0x13740f28544929b) (w 0xa7c0e6494f89b2 0x254e37a864892a3 0x1a324a8c29912a1 0x252e19b80051296))) (q (q (w 0x255630a86fd0b71 0x1a324abc2f9129d 0x15cc26449598de6 0x257611b825092b7) (w 0x13624afc46907b5 0xa8c0e649618a76 0x564265429b8536 0x259645485d892c7)) (q (w 0x2ca308c6130c21 0x8f42c646138476 0x185435b849a92cf 0x25ae43b86fa92d3) (w 0x126a353c6bf0d4d 0x25be20f896d8d6a 0x25bc30d869f07b5 0x24ec17e896f8762)))) (q (q (q (w 0x1cf4187873f0e9a 0x166c2ec49718afa 0x186c334894692e7 0x17cc3a783db0d3e) (w 0x6724a3c2230762 0x8f40e6497582b2 0x6344a3873492ef 0x25c42f9874f08d2)) (q (w 0x15f439e830f0e7e 0x186c4b6457d85fa 0x25b61ed89478d3e 0x16424b8c5a90b19) (w 0x15f62be897989e6 0xb0a43dc87b0941 0x1bf24bdc49b1176 0x107c4b4c5b912d2))) (q (q (w 0x25fe4a3887292fb 0x7324c0c223058d 0x228c2db49838b5e 0x16da4c3c2c9130b) (w 0x38c43849898a6a 0x18de30c863690e3 0x88c4c5c52d130d 0x263e1cd849e931b)) (q (w 0x124c8c0c50ead 0x16d2304c60b0c12 0x14b4263460b8a5a 0x11a44a3895e9327) (w 0x25be234896e932b 0x16d24cbc05d0201 0x8dc126499986aa 0x192635c86489337))))) (q (q (q (q (w 0x732327c6190c9d 0x186433041898312 0x19864a681ba8c33 0x257235cc16f1335) (w 0x32c3d8494d84ee 0x267e065857c933b 0x131a329c6530375 0x1a3419b49a18ae6)) (q (w 0xa7414b81cc8d1b 0x269645185ba9347 0x1bf41e685750b71 0x1ba234bc6150d2e) (w 0x269e35d86e98dd6 0x17c24d4c4a10ae2 0x17cc42049ab88be 0x161412949ad907e))) (q (q (w 0x26c61118974935f 0x26424d9c1e1049d 0x9dc4cd49918196 0x26d633682c69337) (w 0x136a4dbc27710c5 0x15dc2ec49b98a7a 0x181430180049377 0x181633582c88c07)) (q (w 0x31412789a30ed5 0x268c12749bd90a6 0x270611b8277137f 0x26f24e1c0af0b19) (w 0x5340c88277046e 0x1bac32549bd8afa 0x271e0718788938b 0x26f44e4c0cb0fbd)))) (q (q (q (w 0x108424d49bd8afa 0x273606d83e09397 0x93a4e7c46b0ee5 0x25fa4e8c23704ee) (w 0x1e140e6497f88d6 0x260a4e9c9b70572 0x101c1e349838a52 0x260c2c685f1015e)) (q (w 0x25340f089d304ce 0xf240a6823713a2 0x126c2cd89aa880f 0x185c37e86bd0b72) (w 0xb2433586710c2a 0x64420387728c2b 0x25fc27a84f705ae 0x1db2203c2fd083e))) (q (q (w 0x1f840c889c1018a 0x25bc0a6840710ae 0xb0a203c0cb05fa 0x6444e046178552) (w 0x1f44062875f029a 0x15f42038821133e 0xb22203c9bd061e 0x25fe11186fd8cd2)) (q (w 0x19b4318c6f50c61 0x26ae1598772933f 0x1ec43348223058e 0x257c34f818d0c36) (w 0xbf43e887e10762 0x27061598980937b 0x26f44e9c4f31279 0xc3c2f9857d0196))))))) (q (q (q (q (q (q (w 0x169c2f549d5880e 0x275c06589bc93af 0x164c27b827704ba 0xc3c279840713aa) (w 0x233434f44078afa 0x26f64398778919b 0xacc3bc49d585fa 0x1a7c30d8669058e)) (q (w 0x88c187880713aa 0x17cc40b818d0f6e 0x27562be840712f2 0xb5c410830b1245) (w 0x23141a4492389e6 0x16f62c685a90b7a 0x26541a484110c51 0x1f0c2de83af077a))) (q (q (w 0x16f24ecc2fd05ae 0x26c441d4935926a 0x24d429187db09b2 0x1f6a49bc645126e) (w 0xbb449a883b1362 0x24d6322893705ce 0xebc2c685290b79 0x24d430d869f12be)) (q (w 0xc3c185892313b2 0xb5c0c6859704b2 0x13d4279817d05fa 0x16f62be897913aa) (w 0x23bc491c0c30ed9 0x16f43f088570616 0x25e42f9857d05ae 0x13722dec9d313aa)))) (q (q (q (w 0x267c080493585f2 0x267e1878806926f 0x26f24eac223130d 0xb24334861b0d3e) (w 0xbf40c687b70446 0x101c4cf857d080e 0x186e16b88ee880f 0x23be1f088a7093d)) (q (w 0x1daa4cfc2f907ad 0x101c185861b0186 0x26f62de88530afa 0x160c4ecc2e707a5) (w 0xd242d685fc93b7 0x14a424b82d713b6 0x276e20385bd0616 0x27763dc84690f91))) (q (q (w 0x277e1df823f0b19 0x1f8430ac2230c29 0x19c449249e188d2 0x279635e86bf13c7) (w 0x109c4f089e78936 0x1f6c3d8861b0eae 0xc2c4e984f70fa2 0x165c12e827b061e)) (q (w 0x15f24f0c40709e6 0x1db22bec9e10186 0xf5a4f0c9950c2a 0xbbc4f089e98822) (w 0x277c2c68019075e 0x15f44ed87550ebe 0xb5c17e814d0c36 0x9ec18784f709ea))))) (q (q (q (q (w 0xc2c2c8825d04b2 0x101c2798597009e 0x265430a88568afb 0x641d782ef13d2) (w 0x20843e189df0b1a 0xbf40a6857d0a52 0x13c27b84f505ae 0x97412c827b061e)) (q (w 0x101e20384f30b2e 0x274c20389bd0fbd 0x22ec25044078b7a 0x16f6035809c8afb) (w 0x101c30ac27d0b2d 0x1c2c322440789e6 0x276e110872a937b 0x17624a3c94707c1))) (q (q (w 0xeec1f649e18566 0xa4c148858c93d3 0xa4e2b482c88523 0xf7a2dec0830b79) (w 0x19c416449eb81b6 0x1af635e86bf13db 0x88416449ef8942 0x16dc375870293e3)) (q (w 0x197c4d885770c96 0xa0c2cb465f8a5a 0x27d60f082a693e7 0x27de2ea88d50ad9) (w 0x164a4fcc551042a 0x9dc2c949fb84fa 0x9c29f817493fb 0xba419984d909ba)))) (q (q (q (w 0x32c40b49ff874a 0x27fc4a782ed1403 0x5f43e4865f1082 0x215c27a84f3029a) (w 0x20d42fc885d0482 0x13d60c68979080e 0x197e26e836309b5 0x13cc27a86150e9d)) (q (w 0x27fe16e83d689eb 0x13cc27a893d0fc1 0x280e279861489eb 0x402502c64f0339) (w 0x192e32586eb0c66 0x38c3be4a078342 0x1d8430d88089413 0x101c41780c30196))) (q (q (w 0x13d42fb8a030e82 0x186e185840712f2 0x17dc30d89d30fa5 0x13d6203897909ea) (w 0x1b0a30dc3bb07a5 0x11ec4f049798e16 0x245648a856c93a7 0xf7c4f0c57909cd)) (q (w 0x282e2a485d49407 0x2836089811511b9 0x15ba384c9790e11 0x1bd4387497991aa) (w 0x6f40e082bc941f 0x140c25f84fc9423 0x2400380fa9427 0x285e2ad81cc942b)))))) (q (q (q (q (q (w 0xfaa48ec91d0d8d 0xfba50cc3c108fe 0x1ff250dc0f70786 0x26f434f4a1d81ee) (w 0x287e07187788d3f 0x13a42db88d10d9d 0x165a468c4bd0a5a 0x13c1364a218a1e)) (q (w 0xe242b14a23809a 0x154c2aa88dc944b 0x15b446b84e68aa7 0x235e25f84fa8aab) (w 0x1b9a513c5090b2d 0x1b9e369856d0dea 0x9ac514c2030329 0x13a2515c58b121e))) (q (q (w 0x288c51446e78dce 0x3d41f7826d04d6 0x16742a488d09453 0x152429686e691a3) (w 0x9c1284a2d897a 0x21b42b64a2f821e 0x28ce2b984e69463 0x28d622583a50971)) (q (w 0x1b4a363c6f50d8d 0x1bac36a4a0f941e 0x28a407a89188dab 0x11fc21e84b29453) (w 0x1b3e4de86ce946f 0x5340fd80f10329 0x43a0fdc26904d6 0x24433049bd80e6)))) (q (q (q (w 0x4d40898111011e 0x14b42db408f8262 0x151c17e85009473 0x217423d87889477) (w 0x13cc1364a3d904a 0x1b2251fc0f507de 0x140c2cb46c98dd6 0x93c14589f49483)) (q (w 0x64413449f584a2 0x291617e84ea9487 0xcc2523c2dd0995 0x15244064a4980fa) (w 0x293602384fc9497 0x12527c35d0971 0x12141f846118c22 0x294e0ef84de94a3))) (q (q (w 0xaf252ac19304d9 0xacc4474a578516 0x23e615d88f8911f 0xa9a52cc42b0b71) (w 0x5cc1284a5b838e 0x297e2a385ea94bb 0x17ac530c20704d1 0x9b2531c5a70576)) (q (w 0x299611b88630406 0x299e16288fb0bb5 0x12f42744a698a92 0x218c5328a5694d7) (w 0x29b6189833094af 0xfb24d9c9b304a1 0x88c5344a6f890a 0x11ec1598a6894e3))))) (q (q (q (q (w 0x5f4154826e94e7 0x29de2a4856c94eb 0x43a53cc42b111d 0x19d43394a7b8956) (w 0x9a253ec2c50ce7 0x23e44314a7f8552 0x2a0e015812e9503 0x11ec4e9894107b9)) (q (w 0x93a543c59d150b 0x16e252bc23714ae 0x298c4a84a898b3a 0xbb40bc4a8b846e) (w 0x9a2546c25107a6 0x283c2ed4a8f8096 0x1b4e37a86d29523 0xf4a37ac44707a1))) (q (q (w 0x26941624a938052 0x23f44e94a958a5a 0x18f254bc2b30b3a 0x249c432463d8cea) (w 0x249e2ce89d28ceb 0x19e254cc2a90bd9 0x2566172833712b2 0x219254dc52d0a66)) (q (w 0x78c0bc4a9d88f6 0x16c254fc14b0056 0x14942af45b18a52 0xc6e16b831a8abf) (w 0x13022b0c5250ac1 0xb641e344c185b6 0xbee16a82fa878f 0x158a0cac14d0329)))) (q (q (q (w 0x148c2a145638a4a 0x151629185448a87 0x5d20bcc14b02f1 0x52c0bd41758296) (w 0x5de0a5817682f7 0x60a512c5251449 0x5240c241838292 0xb9616682e4830b)) (q (w 0xc1a182c2cf0609 0xb341714307859e 0x155e28e855685c7 0x246a0b0c14702c1) (w 0x4dc2de491b8f5e 0x2a8613d88d88b7b 0x2a6a551c42712d1 0x14742a94a9b8a36))) (q (q (w 0x183e30780048aa7 0x12303c6070009 0x19440dd40058c1a 0x6ee32a81ba8c1b) (w 0x7e20ebc65b03ad 0x198c14441f98cba 0x194634483368513 0xcda32ac68b066d)) (q (w 0x1a4419b465b8d1e 0xcde34983368cbb 0x15fa1fec6ab07f9 0x1c2c31d457f8de2) (w 0x7e638581f88c77 0xa221fec70b07f9 0x1bfc2bf42898dfe 0x188637586208aff)))))))) (q (q (q (q (q (q (q (w 0x18d20ebc6eb03ad 0x1bdc33f46358d7e 0x194637b86508cc7 0x1832303c6f90c0d) (w 0x1be432a460d8df2 0x190e37986428cab 0x1a0a33cc6f30cf1 0x1b74002467f8de6)) (q (w 0x6ee36e81ba800b 0x19ea32dc6dd0cb5 0x1acc342467b8d66 0x1a1635986b08d07) (w 0x1972307c6b30c1d 0x199c320465d8d66 0x18e633386388c83 0x62313c6670c4d))) (q (q (w 0xb6400c433f867e 0xb5616a801885b3 0x62333c7f90031 0xb5c00c42cb8596) (w 0xb6e16d801885af 0x6219dc33b0031 0x1ed400c4345868a 0x1a2e3f880188d13)) (q (w 0x62347c7e50031 0x201400c46919002 0x1aae3f480188d27 0x62358c7f50031) (w 0x1fb400c46b38e76 0x1b763e680188d7f 0x62375c71f0031 0x5c1a440198eb6)))) (q (q (q (w 0x1bc63ca8348802f 0xd22006c00d0691 0x1e9437840138026 0x13060a884c08693) (w 0xb2a333c7a30ccd 0x54416d42cb8f26 0x1a263c7868885b7 0x1a3a345c79f0d15)) (q (w 0x1eb4348468f8f2e 0x1a4e3d786928d23 0x1ac2355c7990d55 0x1ccc35946b18f42) (w 0x1afe3cd86be8d67 0x1baa36ec7910db9 0x1d4c00c46eb8e32 0x1bc61668a9a8033))) (q (q (w 0x161c2dd852b09bd 0x1bce1eb83d30822 0x91237bc159099d 0xb622bdc1590af6) (w 0xf441eb83bf05de 0x9c0bc46f9888e 0x15ea37fc2511366 0x1ff22bdc8f30d8a)) (q (w 0x213c0068013002e 0x19ac36284c88e17 0x14b44c682c90ae6 0x3b416a471982b2) (w 0x3b43fe471f81e2 0x27d4134473b81e2 0x1e560f385ca8eb7 0xd8c2c187a18a86))))) (q (q (q (q (w 0x221c1e883d70f4b 0xa9c12747b5888e 0x16be2c285af1366 0x1f5a3e6c8f904d5) (w 0xb5c19747e58a92 0x1fa607680f10e3e 0x8dc3f6c16904a1 0x1e863d085c68fe3)) (q (w 0x22242d383cf06c6 0x3b436e47f5888e 0x104424d47f981e2 0x1c6611187189003) (w 0x56c402c67705c5 0xe5426484c70ca2 0x15cc2cf841f0846 0x1ba451c85bb0ae2))) (q (q (w 0x19ac33786c510f2 0x2636111852d0592 0x21e426485730b69 0xecc4a54a9b8d8a) (w 0x193c0d143b3876a 0x14bc1cc89a8876b 0x18c433682c89297 0x2a9e0f28542954b)) (q (w 0x19860bf81810cc1 0x15b2554c5a70bd9 0x5f40ce4aab8a8e 0x2abe11c824e955b) (w 0xcda558c4631219 0x15aa559c3950732 0x160c1f74ab58a5e 0x12844698570956f)))) (q (q (q (w 0x2ae6232849a91a7 0x15b255dc6731249 0x67255ec51b0a3a 0x18aa0a4c149028e) (w 0x2e401e80eb000a 0x18dc08081a10192 0x1842075c64f0292 0x3ac06480b901c2)) (q (w 0x126a075c6370202 0x2afe209862b88c6 0x184255cc4131571 0x151c2b74ac18172) (w 0x2b1633982c89587 0x16c02c80b90c11 0x2ae43468ab301d6 0x94a563c399072a))) (q (q (w 0x14c0d14ac982a6 0x16ac2e54acb82a6 0x2b3e1598786959b 0x200640089730b95) (w 0x20044b9c4710f0d 0x19a4338888b1172 0x17fc42d8acf058e 0x12f42ab4801892e)) (q (w 0x14c40ab856d0992 0x1b3437686590db6 0x2ae45638ab30caa 0xabc35e8399072a) (w 0x21343d387870556 0x195640085d10ff6 0x3ac02d80591581 0x234c55c86ed066e)))))) (q (q (q (q (q (w 0x127a075c5a70d7a 0x2b1e23786db8d7a 0x3aa4a5c41d1295 0x1e9c32a8787158e) (w 0x252c40087fb109a 0x254c56481a281d7 0x2ae45608ab28cab 0x16c02c87871583)) (q (w 0x1ba445c88d30caa 0xb1c336866f0ce2 0x1fec42687a701d6 0x20f440085a7046e) (w 0x1431240eb9026 0x189620b862a800b 0x172a315c30d0655 0xc2443a465586ce))) (q (q (w 0x234e22888c49003 0x1c2c563c43f07a1 0x2b261dd880111a6 0x2b463398acf058d) (w 0x117c24d841107a1 0x213c260830f07d6 0x3e43fe4ad38776 0x1c2c1848a1b07de)) (q (w 0x2b4c2c685a9112a 0xeec4698ad10d82 0x3ac411885b046e 0x3ae07588231592) (w 0x139a568c0b50c1d 0x2b5e25e8ad58a92 0x2b6617e830f108e 0x163407c88950ff9)))) (q (q (q (w 0x8dc5698a1b07de 0xeec564885b15b2 0x22e441e80c51026 0xb2433486711212) (w 0x3ac15088230ed2 0x34009869281d7 0x1bc0524ac990ae 0xe642504ad38106)) (q (w 0xad615a85d895b7 0x2b7602c80e10201 0x1ffa075c22301d5 0xb3416987ef1326) (w 0x2b8620f84a095bf 0x146c29085b710a1 0x2b962ce8a3895c7 0x2a6a573c8151016))) (q (q (w 0x1e743d5852d083e 0xdec24f4147828e 0x2af455983370ade 0x2ba643c891e8f57) (w 0x16842dc4aeb883e 0x247e48f885895db 0xaa42e985ef10b5 0x151c22f8601058e)) (q (w 0x1ba445c856d0936 0x1c1c38187050ce6 0x21642968497123e 0x15340bf86e68ba7) (w 0x3e450e46e78ae6 0x3ac2e9883c923f 0x238c40945d38446 0x174c208841f143b))))) (q (q (q (q (w 0x3ae075882310b2 0x174e16882cd0799 0x1a52577c23704a5 0xc3c1f54af18ca2) (w 0xb8c308867c95e7 0x132257ac2cd0046 0x26842da4af78a3e 0x14de29b834d15f3)) (q (w 0x13aa002c00501b1 0x7ac53540d9807e 0xdec27341ef83de 0xf406c4afb86ee) (w 0x2bf61a682e281b3 0x133a57fc4bd098d 0x10d2267c35306ae 0x182435780b9016a))) (q (q (w 0x1752580c68d0cb6 0x131a581c5210a3a 0xc3c27c4b0586ae 0x127c1ba85d4960f) (w 0x146c57b4b0988da 0x14e629c85b695ef 0x16da585c2ad0585 0xbc16a49a19342)) (q (w 0x2c3e15582c2961b 0x17b20e9c1d30b75 0x16c0d14b118c02 0xeec4604b1382b6) (w 0x2c5e1dd83d4962b 0x2c3258cc2a90bb1 0xabc1634b0d8296 0x2c762d285d69637)))) (q (q (q (w 0xb5a58fc17d04e1 0xd444344b21802e 0x19fc3464869869a 0x1af635e849a9647) (w 0x86432b4b25883e 0x4c3554b278422 0x2ca64108017001a 0x2cae334888b0bb1)) (q (w 0x68215bc665056d 0x2a32332c2c71262 0x2a36449823b1366 0x2cb618880f907dd) (w 0xb0a597c6730585 0x222c2ed4b319656 0x115c221870a9667 0x16ae2d585cc966b))) (q (q (w 0x131a59bc6370201 0xeec5794b39923a 0x2cee2a385d495e7 0x2aba59ec2fd07e1) (w 0xaf41344b3f851e 0x2d060a681c50392 0x18225a1c6970cd5 0x2d1656e80b90192)) (q (w 0x11c45a3c59d12d1 0x26164c282c29693 0x2d2e23684630cb9 0x2b2642b80171591) (w 0x231a599cb330d69 0x14b42b84b4d8be6 0x2d4620f849a969f 0x215a5a9c4270935))))))) (q (q (q (q (q (q (w 0x2d5629285290bd2 0x2c82430c861093d 0xfaa590c3090622 0x21e457c4b578922) (w 0x2b042504af98d8a 0x1c1431b88b915ba 0x2ae43d54ac18e0e 0x2b764d3849c8f57)) (q (w 0x9dc0754b598ae2 0x2d761dd889296b7 0x2d7e1d382eb0665 0x14d45b0c9a50591) (w 0x2d9645182c896c7 0xcc25b3c30f07e1 0x11041a44b6980ca 0x26d200cc01905ae))) (q (q (w 0x1bc5af49b58c62 0x130629384c096bf 0x2dae19880290651 0x16325b6c2fb0651) (w 0x286c1f582db0bbe 0xb2c333898c8bbf 0x177c18f83d296df 0x2d741dd8237165a)) (q (w 0x2dc60758b5b0b2e 0xd1416b833f16ad 0x8dc5968b41151a 0x125c5b88b5d0776) (w 0x20525a0cb5b032e 0x2d5e40787e3131a 0x1eaa5b7cb6f0d21 0x263402c87890c22)))) (q (q (q (w 0x22e456f8ae30202 0x21e40a386310dd2 0x19bc33880b90d8a 0x6c164866b0cda) (w 0x3e45ab894b16de 0x179c4db414781b6 0x1bc45a147ab87e2 0x11bc56085bb0592)) (q (w 0x107c592801b08ca 0x202c4d6877f0d16 0x51c41c879d0fde 0x286c2f985d10446) (w 0x2d0407587ab01f2 0x25344a9893e828f 0x9a40be82c90cda 0x1e7611b858d0bc2))) (q (q (w 0xfa61f489191455 0xfa426082230f39 0x14240a38311032e 0x51e0758b5b0b2e) (w 0x1e7623882b314e1 0x1eae3bc880d102e 0x1db43a8879d0ec9 0x142447b87ab018a)) (q (w 0x51c2cb84970bfa 0x51e5a080eb16b6 0x15823d5c2770b29 0x2aa44a4893f8416) (w 0x195632a8b4c9297 0x51e07581470f55 0x1bc17583a70655 0x167448b82c69583))))) (q (q (q (q (w 0x100e20185b0922f 0x132453581990ad9 0x3e41f84ae38dd2 0xf0c16c4b258622) (w 0x126c45485d49683 0x2d0e2ce85d49153 0x2d5e13b8a8b13a1 0x209440f87e71319)) (q (w 0x3aa5adc1471036 0x17cc5ab4b6f927a 0x2dc61598a6696af 0x2dd63bd8b7388e2) (w 0x20745bbc2230a92 0x1e645ab88270a12 0x2dbc0a380eb1042 0xe0c2b140eb96b6))) (q (q (w 0x7be0f782c6828f 0xc1257dcafb093d 0xdc42734b5b8082 0x2bee57d8b6f86ea) (w 0x127a10ec21d0591 0x61c1344b7988de 0x2df624483ea96f7 0x174427c84f509f5)) (q (w 0x2e06176817896ff 0x22625c1c39f096d 0x1c325c2c5490b3a 0x16744fb4b878afe) (w 0x17e42ca49f78a92 0x2e2e03b810e9713 0x24525c6c5f70b29 0x286a48ac52d0b3a)))) (q (q (q (w 0xf1c2c64b8f861e 0x2e4e22383d69723 0x43a268c4d10f41 0x1ba42b74b958dfe) (w 0x2e6629689a0972f 0x42a526c0451499 0xf725cdc26d008a 0x2ce42dd4b9d8aea)) (q (w 0x229c1ee4b398a5a 0x2cb25cfc49b114f 0x3d41f64ba18776 0x2e962ba89689747) (w 0x13c10384f70329 0x2e9e035810e89ef 0x1582023c0470d11 0x15c25d4c38909e2))) (q (q (w 0x19c16c4bab8736 0x2ebe2358b9e975b 0x26a6113839b1351 0x11c45d8c5490bb5) (w 0x269c2504bb38566 0x13540bc4bb58ade 0x24742dd4bb7805e 0x2ee62ba8b9e923b)) (q (w 0xbbc5c04bbb92d2 0x180c33b82e49703 0x21ee43d85ba8cef 0x2ef612889b302f1) (w 0x101e27c840709f5 0x13625dfc46b093d 0x29825e0c503097e 0xeec1f74a618416)))))) (q (q (q (q (q (w 0x2e065c083d69787 0x26da5e2c1931425 0x652547c237151e 0x259424d4bc78096) (w 0x140c25f840692cb 0xf8445684e69793 0x264e25e89929797 0xca222cc33908b1)) (q (w 0x23542b54bcd861e 0xf3a5e7c5491416 0x2e041284bd185da 0x21dc4848a0297a7) (w 0x1ae614e86b89407 0x13225eac0f91785 0xedc5cf4bd7897a 0xb225ecc41508c2))) (q (q (w 0x12fc2c641d383a6 0x2f76038810e97b7 0x272a5efc41f0ba5 0x10ac2e949cb88d2) (w 0x2f8617783d68ba7 0x12c25f1c0890255 0xb2a5f2c483073e 0xcaa5f3c017001a)) (q (w 0xb344b14be985e2 0x7940ba4beb85a6 0x1bce17686f297db 0xf4a5f7c07b0215) (w 0xc3c1974bf185da 0x2fd622a85cc97e7 0x23625b6cb6b16d9 0x28143664bf7850a)))) (q (q (q (w 0x133636284cc940b 0x12da5fcc5670bb5 0xe1c1f74bfb8746 0x17cc5544bfd87da) (w 0x3006284859097ff 0xb1a601c48b07d9 0x283c2734c058442 0xb4c16785491416)) (q (w 0x140c2c84c078b3a 0x302e22283d69813 0xfb2606c5f70b21 0x150a607c3eb009a) (w 0x21b42b54c1186c6 0x1c643e54c13898e 0x24fc2f64c158f66 0xbb426c4c178bd2))) (q (q (w 0x162c2e1824e9833 0x234a60dc3d307ae 0xeec4764c1d8776 0x303e2c18c0e983f) (w 0xf5a610c3a50961 0xf0c0594c2385da 0xf42612c0ef0476 0x4c5f34c27877e)) (q (w 0x7a42a24be78fee 0x30ae1df8bf09853 0x2442616c4bf09b9 0x120c5f3491188fe) (w 0x1cc1954c2f88fe 0x30ce36a8ad69863 0x15ba61ac1e70a89 0xf0c4604c378446))))) (q (q (q (q (w 0x30ee45585da9873 0xca261ec07b0dfd 0xc2c1984c3f85da 0x310e235849a9883) (w 0x9c2622c2ed162d 0x5f40d04c478552 0xf041f64c4984e2 0x30be5f38c2f1897)) (q (w 0x1362626c6150ff5 0x2fb62c384dd17da 0x6ca627c27d0ff5 0x19c0864c51831a) (w 0x2e6e0788b9a98a7 0x313262ac1390211 0x9c2626c7fb0a1e 0x17cc2ca4c578c2e))) (q (q (w 0x2b7c34c8bde98b3 0x30cc35246998ffe 0x200c284895f0fe6 0xb3c34c8c590b2e) (w 0xf8a34cc7ef05a2 0x9b406d877508d6 0x2ce25efc2d1059e 0x2f7c2c583cf0822)) (q (w 0x21dc48484eb02fa 0x2b7c28486c30fe6 0xb341678c590ffe 0x1f2a5efc7ef05a6) (w 0x1b143d98c1b17d6 0x301c3688bf70ffe 0x16543f782cf15ae 0x165c5ef880308d2)))) (q (q (q (w 0x2f7e62686990fc6 0x2f7c603c5090fe5 0x2f7e62787fb0b2e 0x165c1f783250215) (w 0x306e07a826b0b16 0xcac2f383810921 0xf040338b250622 0x14245fb8a29032a)) (q (w 0x165c2ca820304c6 0x313c3fd8c1b092e 0x2b5a131cbdf0fce 0x1fcc3d98beb1216) (w 0x179c401850917ee 0xfb42ca85970f96 0x98c136890f046e 0x313c07a82cf1836))) (q (q (w 0x1f9c3fd8c4d0fde 0x1c0c51c426397be 0x200c2ce8adf0d92 0x1ffc62687ef171a) (w 0x9f413187eb1712 0x42409c875884c7 0x2f7e2c5826a9217 0xf3a253c4a70211)) (q (w 0x98c3fd4c33888e 0x31360c6826c84c7 0x124262dc0290215 0xc7c30a4c5d867a) (w 0xbb41314c5f9436 0x5f42758c0698c3 0xf6a603c2d3059e 0x318e16882cf08d6))))))))) (q (q (q (q (q (q (q (q (w 0x318c2f383ed0fcd 0x200c5c687eb0eea 0x9b411886ef0b3a 0x2424603890f04de) (w 0x165456f86c310ee 0xb4c16887fb0b2e 0x3052377cc610b66 0x1fbc377827504f2)) (q (w 0x10fc5f346ef98c2 0xfbc1e889d9070e 0x1bbc3ff83bb07da 0x1a9436a8c0697cf) (w 0x165c16882cf12be 0x2f9c3f34c0784fa 0x200c5c487eb180e 0x9f437787ff18b2))) (q (q (w 0x2fe45df4be78ff6 0x19cc35a8713058a 0x257c35488770d4e 0x1dd42388ba10fce) (w 0x9b4154823f0596 0x1fac4018be704de 0x9f45c48c5918b6 0x98c16882cf0ff6)) (q (w 0x1c7a377c6ef0ffe 0x98c3c986ef05de 0xce42f384908ddf 0x143c1e082fb0b2a) (w 0xb2c2cb8b2d164a 0x316c3778c5f1836 0x242a165c26301ea 0x2b7c365869b0ba6)))) (q (q (q (w 0x22443ff8c2f05d2 0x98c07a82cb1712 0x12ba165c6ef0fc6 0x2b5c22f88030bee) (w 0x1b0c43b890907b6 0xbec56f836106b2 0x98c16882cf0fde 0x21dc4f542fb8dde)) (q (w 0x2b7c17d86c318b6 0xb441678b891442 0x98e16587e704c6 0x1f9c37786990fc5) (w 0x98e13187eb0596 0x1fca165c50f0c29 0x1fec1658263144e 0xbee03d810c84c7))) (q (q (w 0x2b521accc3d0215 0x612169c2d3059e 0x313c13141858c86 0xd860f1817484c7) (w 0x25722e9c273049d 0x94a34cc27302d6 0x1bc195469b8542 0x3400b868e8ddf)) (q (w 0x2d02485c8110026 0x27ae1f883ed0632 0x228256ac02f02e9 0x12fc45a4adf84f6) (w 0x22a62ce88a89683 0x2e860e6829b0b55 0x2f9e05f80d30c21 0x1aca34bc41f0d2d))))) (q (q (q (q (w 0x1d240068013002e 0x10ec1e0891097f3 0xe7c1d280129223 0x305647c89d6980f) (w 0x171c0f3828b0399 0xf045be4c1b8b96 0x24862ce892096fb 0x1b40b2822b0361)) (q (w 0x59607a83f080db 0x23125a0c5071681 0xe442b048c5888a 0x23c44c7420d841a) (w 0x24c40a44c2f844e 0xec420f8b9e8293 0x313e5978714987b 0x52611181490591))) (q (q (w 0x28a262dc27711b1 0x9cc3f84a29947e 0x9cc11b83588fe3 0x64446b4a3f8d32) (w 0x230e46183dc91af 0x26e262fc58b04a1 0xeec5f849b982de 0x31962c3893298c3)) (q (w 0x13a2583c4bf160d 0xa0c2ca4a919522 0x31a62fb859298cf 0xcca546c3bf1519) (w 0xd7426c4c6b86ba 0x31be13e859498db 0x150a638c27b0b2d 0x2b6a639c36b03d2)))) (q (q (q (w 0x9f45c44c75883a 0x31e622785ca98ef 0x12e263dc07b020d 0xacc1614c7d8702) (w 0x32061a7843498ff 0x2c241b8857512bd 0x524638878c9613 0x5260a4878d0a2a)) (q (w 0x30e23c6c27b0b25 0x5243d34c3981de 0x1e9e1dd86f48293 0x1ce2641ca0f1415) (w 0xdac614426384c6 0x2a3e13b8a8e8e73 0x300a614c0cb04c5 0x169c2d74c038776))) (q (q (w 0x2a3600a8a8c8b5f 0x1fd232ac5a70ca9 0x85437347f58bea 0x2d8e10f8b628dcf) (w 0x124a5e9c9b317a5 0x1952247c48f0682 0xd3c29b44938be6 0x195621488688a6f)) (q (w 0x21a63e280790e51 0x3216209841d066d 0x2b424b1c4bd12c5 0x4ba568c1490182) (w 0x1640cf4c7398e6 0x52433b4c878302 0x32262fa89488cef 0x51a645c3ab0971)))))) (q (q (q (q (q (w 0x169c2c64c8d8402 0x324606f83dc991f 0xfca649c52f098d 0x10641e643f38782) (w 0x5243088677066e 0x10a44cc83cc992b 0x155a4ccc879115e 0x188c06a41f583ea)) (q (w 0x42206ac1490c06 0x11ac4134c9781de 0x11a43c54c9988e2 0x163264ccc990ef6) (w 0x256c51c4c9b8bba 0x247648e8bd692b7 0x285e2808525142d 0x252263ecc7d0965))) (q (q (w 0x113c2e649498be6 0xe7c24384b4993b 0x22ae4558a0a896b 0x176a2e9c2370ba5) (w 0x14c446e497992f2 0x52426584c906aa 0x32861878a18993f 0x1752377c2ef0ddd)) (q (w 0x230a651c5a308e6 0xf72652c0e308f6 0xc1a23ac0e308ea 0x11e446e4ca78d0e) (w 0x1c1a654c14908e6 0xe8c0064cab94fa 0x161c1ea4cad8752 0x32c60718100995f)))) (q (q (q (w 0x32ce24f834f0935 0x2832047c149011d 0x5242a94a0d8292 0x19860a486608aa7) (w 0x181a301c1490c05 0x5241d946078292 0x18460a486108767 0x183a304c1490c11)) (q (w 0x52432b460f8292 0x19660a486588caf 0x1832329c1490ca5 0x5240dd460d8292) (w 0x23760a488dc8377 0x2d12593c149164d 0x5245804b458292 0x160a480049603))) (q (q (w 0x2f9a57ac14915e9 0x144463841498292 0x32d606d83dc97cf 0x320465bc65b0d5d) (w 0x4cc01d86109973 0x33409180bb0262 0x4c401d81329977 0x2fc0a481170077)) (q (w 0x18e43568cbb1902 0x32cc1ba83370ca2 0x18ec28e849b093e 0x45e33888b90cd2) (w 0xf7231cc505160d 0x104447146ad81ce 0x126c3f387e31903 0x21dc45c8c631852))))) (q (q (q (q (w 0xb0c3348671022e 0x219455885d90b4a 0x45e23882b30bb6 0x13ea614c27d144d) (w 0x318e25f818d0a0e 0xc3c65dc26109fd 0x32f62848a27162a 0x45e1598c4f022d)) (q (w 0x2a4625e85491521 0x18430ec6030c39 0x584307863e80c3 0x194c32181828c7f) (w 0x190e23485da8307 0x5c00680130d7d 0x184419b4c4f905e 0xf0c07b83ec997f))) (q (q (w 0x330e2c285c69983 0x32c662c0c30eb9 0x162428684fa998f 0x7a40f3812e9993) (w 0x6260a681889997 0x27a2532c27514c9 0x8431f4ccd81ea 0x181c074463f848a)) (q (w 0x6f40e382a481d3 0x35605480d48c0f 0x333e23384610d19 0x9ac4bbc18712ed) (w 0x1f32668c27b04de 0x29724bbc26f12ee 0x23e42f84cd384ea 0x335e0ac81a299ab)))) (q (q (q (w 0x3366346867f060d 0x163266dc59d1105 0x148c60c4cdd846e 0x152448a4c198a4e) (w 0x2bc6578839c99bf 0x237259ecb3d09d9 0x2dc57a4ce18a6a 0x9a45e3826a99c7)) (q (w 0x281650284c8978f 0x329a672c46913ed 0xbf44e64ca78c22 0x339e28089cd84e2) (w 0x2b5626d8ad509b1 0x33a629385230386 0x1e12675c3b90afd 0x4dc0834ced8566))) (q (q (w 0x30ce1dd8c3299df 0x2392678c90f07d9 0x9a2472c8771116 0x8d43304cf3846e) (w 0x187402f4cf58466 0x18760cb822c80bf 0x33de2cf84190b69 0xab41604afd95fa)) (q (w 0x33ee2a688dc99f3 0x136a67ec1170f09 0x29aa67fc5270a46 0x2f5a680c9750d9e) (w 0x19ac33086c50a62 0x340405b80c7055a 0x88c0ac8a710592 0x30643ed87c31076))))))) (q (q (q (q (q (q (w 0x1464234827704f6 0x101c42285490fee 0x17cc42b85270a4a 0x17e441786150e92) (w 0x3aa60cc5970b22 0xa0412387c319fe 0x18543a485f9105e 0x306441083bb0b1a)) (q (w 0x16442cb85270a52 0x17cc67e8856848f 0x17e441782470fb6 0x32c3ed42478b22) (w 0x165c123881104ee 0x1f0a123c6150e92 0x24f43ed871904f6 0x91e2cb824710a6))) (q (q (w 0x20ec49e827b19d1 0x2b8a123c597048e 0x1c0438189090d8e 0x2042293c4bd0df6) (w 0x2046208841f11c6 0xfb41f8804f1455 0x21e451c4ae399e2 0x33a62ce86d11833)) (q (w 0x33b64458ced0bb5 0x1f0a67ec4710f09 0x305a67fc2470a2a 0x125c1a38343091a) (w 0xd0e29482470a12 0xd0c42b84690d79 0x148c29485c70822 0xd1e4108cff0446)))) (q (q (q (w 0x14b41a18ce510ad 0x33fc111834710a6 0x143c41d8509108a 0x26321a1c821048e) (w 0x214c67f87f70a32 0x143c41d83430be6 0x55c54d4343848e 0x167c37386b711ba)) (q (w 0x126c1cc83950b42 0x1fdc28c8b5910fa 0x29cc3c243478a5a 0x88c410834310ae) (w 0x91c284884519fe 0x17c41548a948687 0x214c408834708be 0x88c29285290be6))) (q (q (w 0x20ec284884519fe 0xd0c2ca82470a1e 0x152467686fc8687 0x1424422834310ae) (w 0x33f41238cff0446 0x23721a1c34310ae 0x20ba1a3c5310a5e 0x262a28cc343171a)) (q (w 0x88c5c488530b3a 0x215c67f8343105e 0x91c287883b0a32 0x14a422785c68687) (w 0x250c50545198a46 0x1bf66748ad68dcf 0xaa45aa845f12f5 0x104442b85250bd6))))) (q (q (q (q (w 0x163c29485230b8e 0xa92292c2470686 0x1494417851904ee 0x148c0e581c3118e) (w 0x91c1a1858f10ae 0x72e13d83428387 0x20ec38c82770fb5 0x72c3e181c310a6)) (q (w 0x70e123850f0686 0x91228cc50f1075 0x32c671452382b2 0x14bc13b87db0af6) (w 0x2b5c274856d0082 0x142442284bd0a92 0x19ac33789090dd2 0x1d240e182c90cd2))) (q (q (w 0x1f0c11182470686 0x9f412385190396 0x54c26f41c38686 0x55c10c81a28397) (w 0xd0e1568b1c848f 0x15c228cc3ab0961 0x70c42745258446 0x167c1fa85b48387)) (q (w 0x127c20a8ab28a53 0x39430847498936 0x16842db40df81be 0x1f0e1ca88dc8f0b) (w 0x23723edc59d1415 0xd3c2b847f7842e 0x208630085e89023 0x20be15882ad0cad)))) (q (q (q (w 0x31fa41dca331105 0xc8427048458ce6 0x15cc274484f864a 0x215e2a48a0b10a7) (w 0x7c60f881f709d1 0xb1a4a1c231163d 0x34c304498b844e 0xe402081a09537)) (q (w 0xdcc2b741a1860e 0x17d4554430786f6 0x184418183de86f7 0x14cc2b84b1f81be) (w 0x2c141e64b558caa 0x1abc2194b0585be 0x16408044338cb6 0x38c3b8465b81ca))) (q (q (w 0x2d6602e81a28d5f 0x19da671c041033d 0x20bc1614ce5859a 0x14842db4ced8432) (w 0x6645354cfd8a36 0x33fe59382be8333 0x23da681c0670d21 0x9d41364d0584ea)) (q (w 0x215c53a8bb09a0f 0x34260c984fc94eb 0x341a685c2750e99 0x84c3294d07846e) (w 0xad62d282b48427 0x137a686c5510bb5 0x10643464d0f8a7a 0x86c1094d118852)))))) (q (q (q (q (q (w 0x7ac02f819e8427 0x98c30486530426 0xaac15786528427 0x1984109819c8437) (w 0x16a4564421384c6 0x345664c88349a27 0x67a671c03919c5 0x338c1ef803d006a)) (q (w 0xf61aa8570806b 0x67e21983571021 0xd8626f802b06c1 0x67e18383f5033d) (w 0xf6559803d066d 0x20460a7814d04d1 0x3b4671c0f10d21 0x346623d87729a2f))) (q (q (w 0x255a0e6c1c30399 0x70c14d49578386 0x268e0e189a28537 0x23e24a7c1c3129d) (w 0x70c4a848f98386 0x2a2e0e18a8a92a3 0x1f32540c1c31501 0x70c00647cd8386)) (q (w 0x4e0e18012801b 0x26fa00bc1c3002d 0x70c5ab49bf8386 0x2c860e18b2096af) (w 0x305260dc1c31835 0x70c6034c158386 0x2e860e18ba0980f 0x3342656c1c31959)))) (q (q (q (w 0x70c66a4cd18386 0x6260e1818899ab 0x3a20e1c1c312ed 0x15c24bbc2630152) (w 0x155e2b58557042a 0x35268dc00d0db9 0xb9206ac26301ce 0x298466a4d1d8cfa)) (q (w 0x8dc13a82509a3f 0xdac66585429a43 0x942665c12f0b9a 0x5c3484d238296) (w 0xe7c603800d1a4b 0x169c6654d27874a 0xe7c5644ccb8542 0x4c3584ac9874a))) (q (q (w 0x1822694c00d002e 0x32c3a74d2b8606 0x5c0098d1a9a5b 0x348e0a78d229a37) (w 0x1a22697c6e90ad9 0x171a698c00d002e 0x15dc1224d3386ba 0x30b62838c2c9a6b)) (q (w 0x349600680131a49 0x34de3a080cb0fa5 0x132a69acd350b71 0x14f42e44d39897a) (w 0x347e2d38d1e8b93 0x264439780d10e6d 0x34f606587429a77 0x24143a84d3f8faa))))) (q (q (q (q (w 0x350614d88a4920b 0x348c4d98d1f12a1 0x2dea68fc2370ba6 0x174c14e89a311f2) (w 0x2dee4e787d2853b 0x306a6a0c5f51a81 0x350e2d385ed0576 0x3c44734d458bea)) (q (w 0x351e069897691cf 0xf6a0e1c8f90385 0x4c6984d498d4e 0x31447b876c9a63) (w 0x35362a6856e9a97 0x31326a7c0e30f15 0x162445a4d51846e 0xcda6a9c50d189a))) (q (q (w 0x2afc65980df06e2 0xb3c23480c9093e 0x355e14a81cc9aab 0x1df26acc47b0ee1) (w 0x3243084d5b88f6 0x12f45824d5d8172 0x318a582c6c5115e 0x15b26afcb41144a)) (q (w 0xa6c0974d618aa2 0x35960f281cc9ac7 0x1ea23adc2370eb5 0x359e0a58791129a) (w 0x35a627e8a2509f5 0x1d2a6b5c8d90f0d 0x35aa6b6c769018a 0x31dc3ef4d6b88f6)))) (q (q (q (w 0x8dc14e885a9adf 0x17dc450429d91b2 0xa74450c7dd0fc2 0xaec68a4d719ace) (w 0x93c4d1818704d2 0xd042b04d15846e 0x35ce2c685f1078e 0x2dea6bac9a70add)) (q (w 0x359c1ec8d711a2a 0x8dc3f6873a9a2b 0x1a4a3f6cd6d17de 0x1304634858d015e) (w 0x2a3c0c681a5051e 0x27d43ad82a7136e 0x8dc4d9824f0d32 0x1d3a634c94d02d2))) (q (q (w 0x31dc68f8d719a96 0x1e1a634c7ed18d2 0x35e64188d7788d6 0x246c3b680c50e9d) (w 0x270c6b94d7b94ae 0x1d6c530818d0982 0x347c54088f919aa 0x26cc0b48d7b0b5e)) (q (w 0x1a646348d79129a 0x117c1ec83c9046e 0x270e5c687dc8eb7 0x34543ad87e116f6) (w 0x211a3adcd671ad6 0xb8401086c51a72 0x38c06a870d1aa2 0xec454389d301b6)))))))) (q (q (q (q (q (q (q (w 0x16740908699107a 0x1fb43c388f710b2 0x3b463b86908043 0x3143a040d581e2) (w 0x236401047ed8ec2 0x2dee072860e8043 0x8601088d90fb9 0x2892634cbf70fb9)) (q (w 0x3134664826f0416 0xf6a664c18d1aa6 0x1a9c45c88671aaa 0xbac1954d158762) (w 0x1cec5404d1f874a 0x1fc442d8d6d1aa3 0xb626a9c2371366 0x634260858d015e))) (q (q (w 0x2a0447c8a8f04d2 0x26cc0b48d7b0b5e 0x1a6414e8d53129a 0x2d5433b429d846e) (w 0x2d8c329821715d2 0x2bb461e80e50c12 0x22bc43c86e9079a 0x107c5a886b70d76)) (q (w 0x14543c685f30fbe 0x31a439b80b90192 0x1f2c1d888a10fa6 0x8414e87dd0fc2) (w 0x2a1a010cd670eb6 0x11ec3c3429d81c6 0xaf615e88108cef 0x6ba3adc5110b2d)))) (q (q (q (w 0x17cc56f48a18a2a 0x22962f988a4950f 0x1a9c36a871310ad 0x17e463c4b558d4a) (w 0x1adc6218772987b 0x142c2c94c69915e 0x9ec13987dc98f3 0x28e2010c0211aa7)) (q (w 0x10f43854d55912e 0xe8c1d4870a9ad7 0x28ce2a48a329ae7 0x15126bcc2271529) (w 0x35ee26e84db06c6 0x35f637d888b19b5 0x12ba6bfc609199d 0xce419e835d092a))) (q (q (w 0x15b224ac7a10b8e 0x2e1c58e4d8183a2 0x360e5d78730970f 0x2192481c5f31205) (w 0xbfc47748658562 0x33826c2c467072a 0x113400b4ce18a66 0x15cc64f4d87887a)) (q (w 0x15c41ba856c993f 0x26d64da81009b13 0x6a60d581a90145 0x32220d5c0e30f0d) (w 0x11346b54d8b8ab2 0x1204243870a9ad7 0x363e18680129b1b 0x4e45ee873b0219))))) (q (q (q (q (w 0x32c3a54bdd80f6 0x3443b48bdd1b23 0x32c0104bdd8042 0x2f7413c874b1b27) (w 0x358610b8d609b2b 0xc6a6cbc2fd07b5 0x3666197833306fe 0x1c2a6cdcd930e99)) (q (w 0x2a846ca4d9d874a 0x219a6cfc6011b2b 0x107c2348a8912d6 0x36865fb8d9e92d7) (w 0x25bc08b803f1a8d 0x9bc2f288809b47 0x1d02626c18d189a 0x364e6d08d951b26))) (q (q (w 0x8406580db1b05 0x25aa6c1c3b1083e 0x54c5eb496b9b46 0x8ac62681b70e8a) (w 0x1c5c28a86c700f2 0x14b42dd89a90e02 0x360c4b5874f0386 0x32c399841f04f6)) (q (w 0x364c06587430042 0x6de6cf80211b42 0x313238bca2305ad 0x36846cd496b8a16) (w 0x6de6cf8be7036e 0xcaa626c50718a1 0x106446e4c518716 0x8fc3fe4d838852)))) (q (q (q (w 0x36562a78ca69b27 0x20c26cdc39b0941 0x2f763a5827917ba 0x524299852d1a39) (w 0x21e434b85bb01a6 0x2ebc68ec6b701ce 0x107c1d8846b16a2 0x21643fd8bdd0f0e)) (q (w 0x367e01080cb0042 0x9b26d0c4810e15 0x9ec63c4da381da 0x367c0db8ade98f3) (w 0x52c0a681ae836f 0xc0c17f8cbe9b3f 0x357c105826e997f 0x358a6d2c18d18c6))) (q (q (w 0x4dc56982290106 0x2efc1c9839b0e52 0x219c20888770d6a 0x11ac3d483b1175e) (w 0x1e1c068876915a7 0x6dc01080db0e76 0xbee41882fb1ac7 0x9aa6d3c8f1177d)) (q (w 0x369c15488e71b26 0x4dc394839b044e 0x1e1c068876905f6 0xbee01088311ac6) (w 0x732473c21b185d 0x216a6b1c22b0452 0x117c3d48d450cee 0x840688769089e)))))) (q (q (q (q (q (w 0x1c2a6c9c831036e 0x364a6d3c43b0896 0x28d44184d939aee 0x36ae08b87869b53) (w 0xbea6d6c85b0042 0x1e1c24b81b715a6 0x9e401080d10ed2 0x2b4e1138baa85f7)) (q (w 0xbee5ee82fb0e95 0x31ea6d7cdab10b5 0x73c4734c7b81b6 0x39c13c86090386) (w 0x31ec09b87290f0e 0x2fc06880d30ed2 0x36c3d487fb0042 0x364c5ee82fb1b5a))) (q (q (w 0x113c6a041c38e96 0x239e1598bb085f7 0x70e01080cb0385 0x841208bf71a6d) (w 0x2f760e181b70bf2 0x31ee3988bf70385 0x2f765ee81170041 0xe6c1138d75131d)) (q (w 0x2f765ee8c7a9a83 0x17cc5ee8bf70e9d 0x8406581c3036e 0x2f7663b882a836f) (w 0x6de0db8adf0385 0xf6c63a8ab9197d 0xec435086b718f7 0xa6c2e54d9388d6)))) (q (q (q (w 0x34ec39982fa9b5b 0x269c24f4db19a6e 0x14244fd456b8ad6 0x15fc2d18cbe934f) (w 0x219c5e586a1160a 0x29d24fdc4bd0762 0x242444583dd01b6 0xe345544b0590ee)) (q (w 0x16422f5c5a70bd6 0x2a7c4d74bcb8a1e 0x36ce1ca8b00935f 0x127c63a8abf00b2) (w 0x3241d88101173e 0x21dc35a86a90c6e 0x327a6dac46910ce 0x176c2ec85510a9e))) (q (q (w 0x19c3fe4c9f856a 0xbc40b984dc9b6f 0x241e03d89069b73 0x30b26ddc55b09f5) (w 0x215a0b6c2f102da 0x36ea42bc9091116 0x25820c4c1cd0312 0xfc653496185d2)) (q (w 0x36de0398db6985b 0xfc06c88ad12bd 0x76426d40d992ee 0xab42a9497795aa) (w 0x233a2a9c5d90baa 0x31f468945d9889e 0x36ee4d3874e9a27 0x219a6dec9a717f1))))) (q (q (q (q (w 0x19a443b83db185a 0xaa44a4845f1302 0xec46dd85eb0ab2 0x30b61b7826309c6) (w 0xf726dfc9a71a7d 0x10401f89750d3e 0x98c1118995194e 0x269c69b4dc188d2)) (q (w 0x30b46df8dc11b87 0x34c05f8dbd06de 0x36f627183b10196 0x13aa6e2cc6f0e89) (w 0x1d3a367c9750d9e 0xed26e3c0cb18de 0x26a4366818100be 0x2d342958bd7140a))) (q (q (w 0x371425e82231b8e 0x32c13180bf01a6 0x31bc69b43b582b2 0x68a1dac3b51b93) (w 0x36402f88670d3e 0x26545b98d410606 0x371425e82230a92 0x2fc06983b108d2)) (q (w 0x37240ac80cb04c6 0x34fa1dac3b501b3 0xed61da869f98de 0x17aa6e2c0cb1b89) (w 0x2fe43998dcb91f2 0xa8c6e38c6f0196 0x110c22b8dbd076a 0x45c3bf43b58822)))) (q (q (q (w 0x36f41da80d91052 0xed6208844308ae 0x36f660a855b0535 0x1dfa555c6e51555) (w 0x88c6e6c54916e6 0x25226e7c829106e 0x5445c84dd1891a 0x156c14d8015029e)) (q (w 0x172c3d0833d1ba2 0xf246168dbb0b4e 0x2b742b74b9187b2 0x37041ca854f15bb) (w 0x219a616c4690446 0x191c35080351a8e 0x45c61683cb0af6 0x5645c88dc308d2))) (q (q (w 0x32c1d884e31b7e 0x2aaa5c8c0bf01a6 0xcf45eb8dd10d8a 0x171c3d0852b0672) (w 0xf646e28dc70b4e 0x1812555c22302b2 0x2e4455546058af6 0x17a34fc69f076a)) (q (w 0x1adc01a81a3131e 0x11a42bd86470d42 0x98c05f80d30762 0x372411181590196) (w 0x1a7c6e780d90796 0x305206cc3b51722 0xa8c6de43b58ab6 0x3646378d3a8d3f))))))) (q (q (q (q (q (q (w 0x31f42d48d2881b3 0x1d1409c8495146a 0x2e462b089d69557 0x4e42e38a4f0f41) (w 0x113c42587450b4e 0x125451a8d12949f 0x1256227874f0272 0x91406d823104e1)) (q (w 0x186443b88670576 0x281436686c302fa 0x56411184bd17ae 0x305c22f85c70a56) (w 0x22c42d387a10672 0x1e8451a81391b62 0x293c24a85a7181a 0x125c06583d91802))) (q (q (w 0x2aaa24ac0d9089e 0x28c45eb4a05889e 0x166c1198b869463 0x14c42e38661105e) (w 0x183c518851b0a56 0x12f42a48d010302 0x293e13181590446 0x28145278c771a7d)) (q (w 0x113c24a85d11802 0x2fc06983b107b2 0x34ea24ac0d90196 0x36424a8a0598ee) (w 0x1256637873481b3 0x1252527c46b0ee1 0x8b206cc0d90196 0x1256052809d03fe)))) (q (q (q (w 0x2aae4de891b0211 0x1c26581870915ed 0x2e1e6148dcd106d 0x30bc4b68d2b0435) (w 0x132439683cb0a62 0x12f409b86c50996 0x32644258aab1b26 0x564614827d0f16)) (q (w 0x20d43b688550e9e 0x16cc1d883d9135a 0x34c06885f30bf2 0x2aae0658263017e) (w 0xf742a78b970d49 0x5246a38c851566 0x11a406582630762 0x1a8401a4b978826))) (q (q (w 0x2e5c2bd80358c8e 0x88c1d883cb022e 0x2e5e23481590e12 0x14c44fd82330cad) (w 0x28c43078d4702fe 0x15241818b731a02 0x1c245cb8c2d132a 0x2fc06983b108d2)) (q (w 0x88c0ac80cb04c6 0x14c467c82128e13 0x28c433486450302 0x20ac2a48b051a02) (w 0x5641d88c2904fa 0x356c2fc882d0446 0x32c2fc87091a6e 0x2e1a109c0bf01a6))))) (q (q (q (q (w 0x84c4148d3f0446 0x84e06c85f91556 0x350438d81371715 0x30a413e87bf0a92) (w 0x3443aa80cb0e6a 0x84c3dd87c913ba 0xf6406c85f90be6 0x84e165874e81b3)) (q (w 0x171a384cbcb01b1 0x1cc24fdc53b08ae 0x17cc1094aab8596 0x2e1e06c80cb0e12) (w 0x143c5cbc5f30b21 0xc0c5aa83da985b 0x32c5554b558302 0x34da617c1171557))) (q (q (w 0x1c242fc8c2f0596 0xf7206cc0d9170e 0x127c2098ab301be 0x19c443b88b90936) (w 0xec416480c90cd2 0x1cda384c7cb0fb2 0x273c111870918de 0x2cda384c0d90f62)) (q (w 0xf7438e86a900ba 0x1dcc51a80e30276 0x1cdc69d844f0f42 0x9f45e585a70762) (w 0xbec50249cf971a 0x117c4a48bff0416 0x1f8438487d3139e 0x1c2606c87b10f22)))) (q (q (q (w 0x11a41118d1513d9 0x27b65b98772939f 0x1cdc4d38a058fca 0x269e11187d9139e) (w 0x20bc33785311a5d 0x1f543078a670592 0x1cdc5e580b90192 0x1ec411187cb0fb2)) (q (w 0x1f5c1d88b5518ee 0x1f9468c87b11802 0x1c244d387d31802 0x289a384c0d90f62) (w 0x273c50289a79252 0x17e43e982230fb2 0x4324e7c5f30fc2 0x43609b89bd0ff2))) (q (q (w 0x3643d889cf0e11 0x1c261ae87a081b3 0x2e424e7c1390971 0xa2c1524a058bd6) (w 0x1c2638485c6854b 0x235658188d51579 0x235a59bc86d0a49 0x61410d4b878ab6)) (q (w 0x152c67d4185855e 0x36a425a8da09723 0x1ab40a444b58966 0x1b045df8ab91566) (w 0x1e1c2358abb0d52 0x1f143fd884d0762 0x31ea0a4c0d90fba 0x191432688771172)))))) (q (q (q (q (q (w 0x12d2617c46b0762 0x20c42fa8139089e 0x3443a587690292 0x3643ee885b0196) (w 0x23cc4dd82448293 0xb04334866b1116 0x12d633b87870566 0x1ab41ed8d950bb5)) (q (w 0xb0433488771116 0x138c3c3847b0566 0x1f1411187fb0762 0x1f7405f80d30292) (w 0x20bc53442c181b2 0x19dc1118b550c1e 0xb0442384b502aa 0xec40a480d3017e))) (q (q (w 0x88c3ee87fb109a 0xf1a0a4c0d90f8a 0xa54058c0b10816 0xfca160c23d12ce) (w 0x8dc66943f38912 0xece16883b28817 0x17a23ac3b708e9 0x98c074405f84c6)) (q (w 0x12d61678ca681d3 0x25aa33bc0cb1a8d 0xb344ac46ad84f6 0x25ae1678cd892b3) (w 0xd1a5aac51b19c1 0xb3c65f43478a36 0x2e4628e8b9098f7 0x67a01ec2cd0079)))) (q (q (q (w 0xecc64a419f957a 0x135c0f28c108767 0x16142e6858b07aa 0xa8412a8455049e) (w 0x32160718bae89af 0x289a01ecabd0079 0x17e46004c9584ee 0x32fe13b8c58994f)) (q (w 0x334e1118a730ef9 0x6da66cc7d90041 0x2c0c0104ce18e8e 0x36c43386a70e26) (w 0x8623482411992 0x33263a788b11819 0x239a67cc50f1081 0x16141384cfb88f6))) (q (q (w 0x153c2a484b49a27 0xf7453e86a89a33 0xaa46024a7d8762 0x2abc6b24d2b8be2) (w 0x298c545824d118e 0x23341f1424d84ea 0xcac11082fd057e 0x94409e802f0e52)) (q (w 0x8dc3e28073145e 0x121c5c142bf84ea 0x93611b824c918f 0x1d643b38db50ea9) (w 0x23dc2d98d4b018a 0x11a42108b9e94c7 0xec4531874f0e5e 0x23dc06d87ed11ee))))) (q (q (q (q (w 0x26d2531c27714ae 0x298c06c49b580ba 0x3264453849e94c7 0x2f72453c3b107b2) (w 0x229c3dd883519a6 0xd0418d832b0726 0x2edc2df858d078e 0x1bfc5cd80db01da)) (q (w 0x253452b89b3049e 0xf241ec80d9046e 0x30a4260827d0c2a 0x16fe5318c6f0596) (w 0x183c0be8b270335 0x36c07f80e504e2 0x19c456782c2914f 0x11a4426874b1a2a))) (q (q (w 0xacc15a8cfe94c7 0x222c01f80e90c1e 0x1ad44ca8b9f0ce6 0x2f44e584210d82) (w 0xec46828769019e 0x3f423487fb109a 0x20c442d8a630292 0x1d4a01fc5bf0f8a)) (q (w 0x19ba05ec733018a 0x32fc0a440cf9a5e 0xec45d740e9807e 0x2d7c2778ac0856b) (w 0x79464781790a86 0x4b42e681450162 0x1e1c15a84111996 0xf643a585a70356)))) (q (q (q (w 0xa845778a9f0792 0x52411b80e91ada 0x32143c34145807e 0x1634058812d0822) (w 0x169c1d881450982 0x2a7c1e483d90e96 0x3a46b682a115de 0x51601f8149046e)) (q (w 0xb040e68505170d 0x2c022dfc8f9097e 0x3614209841d190e 0xec40718c85185e) (w 0x211c3c380b90192 0xf242d983d90b7e 0x1ea43fd884d0b4e 0x54c0a2816f0542))) (q (q (w 0x1d2c6b682a115de 0x3a43e2803f0292 0x2a0406d8bae828b 0x1e1c3b489b30842) (w 0xec413a8d05046e 0x262a2dfc7a90292 0x5122bec39b0afa 0xfe074803f0b7e)) (q (w 0x8dc20589b31aa1 0x41a0a2c7a904ea 0x15645bf45bf80d6 0x20c23a9c4bf0a06) (w 0x2e2201fc03f01d2 0x3143aa40e984ee 0x3a401f498b8e6a 0x3443b140d981b2)))))))))) (q (q (q (q (q (q (w 0x4bc4d78c9c81d3 0x4be150844f18e6 0x38c11182b31369 0x4ec3c3874b0e52) (w 0x176442d812f0272 0x3643e2803f0542 0x1ea4126412f8292 0x3640978d6d0292)) (q (w 0x5e406d82be849b 0x8dc12889b306b2 0x32d41ac42bf84ea 0x19a413a823710ee) (w 0x1e1c23d82b3058e 0xec4126885b0446 0x4bc6b681490f8a 0xacc15f424d81b2))) (q (q (w 0x12b45ca42bf88f6 0x1e1c15f8275046e 0x4bc6b681490762 0xfc12685f510b6) (w 0x38c542412f81b2 0x216c15fc787049b 0xa8447485d90b36 0x35b4065844f0fba)) (q (w 0x36401f83b10e96 0x1cec5328950895b 0x9d411b840b049e 0x364256812f0f52) (w 0x233443344ad8292 0x11ec1598a7c8bb3 0x216c3a5878701c6 0x12b43e282230bea)))) (q (q (q (w 0x220a466c0d9007e 0x1cec52b48e990a6 0x4bc46682750816 0x36401f84ad0bea) (w 0x366670803f8292 0xfc06c80cb19b1 0x4be5fb803e81b3 0x1e439340d981b2)) (q (w 0x6d44c78bb10042 0xaa40fe86b50e26 0xf7413488770d4e 0x1fb406d818708d2) (w 0x8dc47b8a5712a2 0xa0469183b10ba6 0x35c401f80d91206 0x36428a89030502))) (q (q (w 0x362010c12f007e 0xfc01085f91196 0x3662a18ba08043 0x4be10f82170cb1) (w 0x8442681c3007d 0xfe6cb84fc8043 0x151c13882a90bb5 0x36c27e84ff0b12)) (q (w 0x222c4af83dd05fa 0x7320a4c46910ee 0x6220e1c951159a 0x9a40c4c589047a) (w 0x357a140c18d11f2 0x6e431f44ad8416 0x150e15987708373 0x299c3348d1911c9))))) (q (q (q (q (w 0x20222e9c469058e 0x1fb6409863f994e 0x20f441485f90b21 0x7942e08b80919b) (w 0xbb4499859109b2 0x140c25f87ed0b83 0x23961768b928fdb 0x23b2481cd75093d)) (q (w 0x1e544444995877e 0x22e462147958b4e 0x272e1bc84b4935f 0x24ca489c17d1225) (w 0x2e72531c4bf0a0a 0x31c24e9c9d308f6 0x6ec15b4a7d8a16 0x10fc228870a8377))) (q (q (w 0x2a160fe81cc856f 0x2732557c21f105d 0xaa42a384ff1102 0x5242ba886b0baa) (w 0x526445887708d2 0x1756223844f0eb9 0x220616d82d71169 0xb22256c4ad18c5)) (q (w 0x183c4e6c2c3155e 0x14042c48268955f 0x21ac17e85470552 0x222c1ee83e11186) (w 0x11546d64ac190ee 0x111c61187b4959b 0xf5c3d2888695df 0x339a3d2c45511da)))) (q (q (q (w 0x16042c2859b1676 0x166c43b888b1632 0x14341d7803e9603 0x1e841b183d5195e) (w 0x20c201fc4550b8e 0x5c16a43d595de 0xbe417983490026 0x31c02c8aae8b8f)) (q (w 0xf544094b19816e 0x141c01f43d58042 0x11a40c68b010292 0x168c15f403f90ee) (w 0x27341ca865d076e 0x19a435a8cb3093e 0x21343fd8769007e 0xfe1ea80c308d2))) (q (q (w 0x2c644e68b7b0201 0x2dc06386690c5a 0x1e1c07189d2857f 0x1f1415f88771116) (w 0x204c01f884d0ff6 0x394557403f8042 0x22d21eac0b7018e 0x1be447683130b0e)) (q (w 0x30c3d487690a1a 0x2abe01f85d10bfe 0x9a42ae8a1101b1 0x161c1de85010e16) (w 0x64c18982e70b16 0x239437c83d70dea 0x2abc14387a90ed2 0xfc2e885ff0baa)))))) (w 0x1fc0210186 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389877416327517323706372),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,4482939947130961613721524744781852),(16,16979255381),(26,15348082927576656674823),(29,10551960982613777399815),(30,123324010841229073163264048),(31,42041865976272350186100686710259490841),(35,7342560826347343609896),(47,885524789128048197636),(48,19948751844240868136501252),(54,8560068465856640852101),(71,389300641935207681905832873525591345864708),(88,117661972979867),(94,89620667891797),(103,176478999117872),(106,9187491942746289111164),(111,15089828501747556081668),(116,1026906483659022389),(117,8412530502476195242009),(134,55617229237288741343658036),(139,69825498357791),(140,9224371956933029240979),(149,8117549265122436989068),(151,224857241894961),(162,1148554259790733465),(163,139654017458350),(164,124830151204883445431672919),(176,10773348923201055662084),(178,122060220711065),(182,127008962322565),(186,810742502202318980),(187,1026919682631073957),(188,1026915284316102788),(189,1026919682362613892),(193,32038674249289998237229062),(194,32040297639329678275895302),(196,77077581330112742876848290),(202,1035923583082487942),(204,108202919603131817482592293),(207,911161349156650691078725697564),(208,98538375230493961503506473),(211,846776247694729353),(212,70427603671345663134802062),(213,136345280520215),(219,92915846799445),(220,6247229765882024544791083056513030),(221,38085074311363110877102110),(225,77380587498728999716487330),(229,1062975421309026341),(230,102266259734690),(233,1711543788650594349),(235,15680218877804174147596),(247,13209309965288424849455),(248,1612345298024652847),(250,13503584176538181550119),(252,124825649438156246720233486),(253,69520245219349387025907865),(262,16040902799),(265,1144051209918726168),(269,1783483730783207455),(270,21475205137),(291,1333121018059104264),(294,4686022481711024300057),(305,548888),(319,101715093651496),(320,77077581330115491655917730),(324,15385134030717125541914),(328,124258908332187),(329,21475729489),(333,1139514621251829917),(334,4686035992509906411545),(338,860291444757594268),(346,3579082729299831414806),(347,1139547059999383758),(350,1144016572282945699),(351,1020100979677027704074622279705),(352,75566202618122521378521275),(357,16711983257),(361,196821105041475),(362,887298196832829572),(363,896305396087570564),(364,950348591616016516),(365,124804368744580),(369,1459212463857246212),(370,1459221259950268420),(381,9408979012004332454045),(386,1468220762757849094),(387,202316515500080),(397,1035945575865442438),(411,15053020595190753755202),(413,923326993851793540),(415,932334193106534532),(417,210015244632123),(418,986377388634980484),(419,32946955232168386186657838),(420,119860593524899),(428,8412544059460740653206),(432,71335072983970160288530573),(445,1148557008301703358),(473,462804790350093481308189430282135533568004),(474,77380661434351570115723426),(483,981902380739747986),(490,792320012448517733493183291415),(499,8265145763751085457574),(500,69521167678161807784345734),(505,1148538315932745878),(510,124826092304153396034289690),(513,1144052860663341242),(515,9187550532977523703905),(517,125906229338245),(537,2515281263158786803703400460992540),(556,8265136760400524206236),(570,1540281106178498585),(583,139653010940118),(585,1148557009912176828),(586,62870489056614781230874760),(595,9482639886410763673750),(598,1144041314314608809),(602,3763487110841554223108),(608,15436906723),(614,15385071001765436489764),(615,1603336998922854436),(616,633901773896644844117984641221),(619,1139527816062607517),(634,1121523314164293758),(635,131404995559591),(652,1013431976714305681),(657,1387164214124494889),(658,202317387923497),(659,14056914439506230026281),(660,1711436585126060123),(667,14021128846212858519629),(668,1711436586065633325),(673,92367500075048),(674,138554371571884),(681,7748194942240954539450896461873196),(682,4058770141607283441712),(683,911234490275600572310266429481),(687,139654017630414),(688,131407076245678),(689,139654017433774),(693,495455339148984400),(701,1878056574514536489),(702,53332488470545),(703,1878068121400131634),(725,1139540462862303419),(727,1148555906038276252),(728,1144052860663316666),(734,7674552683927042113669),(735,720660063086321797),(736,76473745614135025456554152),(739,1031444175731146949),(740,9445872513899338105005),(745,314466089639624962973710204932),(748,1445707163271602198),(751,636378257146731710388489994372),(757,1153061709319626942),(769,1751936540138848260),(770,454900949316927529),(771,103915929854108),(772,1787965337157812228),(773,1711436586065633372),(774,1769972931565568044),(775,1823994134176776196),(776,1842008532686258180),(777,945855437886111891),(778,16712007833),(779,2621631),(780,3547445),(781,14430150852),(782,97318457409577),(784,3481873),(786,1585336894333083677),(787,3350805),(788,14765695181),(789,936862535100989575),(792,3449113),(794,3514649),(795,3547417),(796,130857387729111),(797,3383583),(798,3547423),(799,9335174024612069245012),(800,3350821),(801,14093884489946423287870),(804,2892073),(805,163279154626568),(807,3547433),(808,14352044320389790793794),(809,1783483730447679532),(810,14021056788617746849869),(811,1819512527466643500),(812,1842030525603495980),(813,1261055727171215367),(814,14942340130748496445506),(815,1044961022799618212),(816,2150190453584585897409895756611588),(817,3187015),(818,279249567927812104),(819,80273342496875),(825,3547457),(826,4686036011753105244222),(827,382835107398082566),(828,3252549),(829,3318085),(831,3252551),(833,3318087),(834,3318109),(836,756685010740740136),(837,1026900988382969956),(838,14610298737421724516418),(839,954843394345042004),(840,1134987379439861884),(841,1143994578694602878),(843,1878069770600489028),(844,15369412777),(845,1139510223473770653),(847,77380661434351571055165597),(849,3449175),(851,3514711),(853,963850593599782998),(854,9482775008696390197398),(855,756652568838610967),(856,1035908187637710950),(857,684627416702812184),(860,1031425481885720733),(862,53332622934064),(863,1008886589873487968),(866,3416421),(867,3449189),(868,3481957),(871,255046177085610725577148669990),(873,3449191),(874,3481959),(877,53332622835760),(878,810728206269186100),(883,38387896242240905932324934),(884,3481969),(885,657604719426961424),(887,959381083127947397),(888,4612176960270029594628),(889,1711493766777700477),(891,13134568224770857803817),(892,1139534415078375558),(894,572025879065829446),(895,8412544059460740776073),(900,9445872513899271258321),(901,136354073264332),(907,7342632901535245418628),(908,68726255165481),(911,887298197302730884),(924,16913375373),(925,136349710737540),(932,123323420671528301392281666),(937,1148554809681158351),(941,136904567095465),(955,80273342496798),(962,208915598770235),(966,140754200363177),(970,1153061709319733421),(974,572013784034779167),(976,9445872513899271258316),(978,1153060608130326685),(979,139103322169557),(981,17181909173),(986,1153060608130425045),(993,2150175605558518084890695901233196),(998,9408668237791386419350),(1005,1720444885033345118),(1010,1035926878865449012),(1012,8560018917463640047748),(1014,76473745609631421935910996),(1016,12148088965),(1018,9408979013657022865618),(1019,262470492037476332793191866412),(1020,810732055700734004),(1022,136349240836228),(1024,140202162667727),(1026,1747442840008957956),(1032,12752191651),(1040,77078319285482021759746270),(1047,1819524075560099884),(1053,115465624213971494951764030),(1058,29059178527),(1063,1062975419496824969),(1065,1612356293946564646),(1067,1860056472005361702),(1071,12618036870511105556559),(1072,154487894032464),(1073,104465954152598),(1074,1720444885033271343),(1075,1540282755446382614),(1076,136348636086288),(1077,1720444882952806462),(1078,3023205),(1079,3468379737509561810952),(1080,3579060201952221798408),(1081,12618009843414641926169),(1082,1148536116574019782),(1083,3383639),(1084,3416445),(1085,563009333559525456),(1086,4612235516962065334364),(1087,4612235513113774637133),(1088,70126220694607953212260484),(1089,1720444884832018494),(1090,1153061708313116883),(1091,1153060608667254997),(1092,1153061709319864540),(1093,3383679),(1094,3137917),(1095,572025878327517215),(1096,123709488226454),(1097,14295908485),(1098,16846069893),(1099,3121521),(1100,4612235518062315143248),(1101,1148557009912430812),(1102,8707854093673433104436),(1103,1612349146651205702),(1104,9187307307807158878372),(1105,3121473),(1106,1148557009912299708),(1107,27039899103714223679352012553544010042142288396292),(1108,4686036005155297280092),(1109,4686022490508124471376),(1110,2941271),(1111,3416405),(1112,128103306002456),(1113,1062975421309026473),(1114,1044962122311188649),(1115,1044962122311327910),(1116,3514721),(1117,2892097),(1118,436900846270660656),(1119,20737146928),(1120,127008023134358),(1121,115465033918161135642271766),(1122,123709354033357),(1123,1153061707440578720),(1124,122060220317831),(1125,140754199945385),(1126,1139538264375197792),(1127,1148557008301686972),(1128,572025879065829414),(1129,139102516822221),(1130,69826169782320),(1131,1071984270167023791),(1132,16711614633),(1133,959375034605666356),(1134,262470492037476332793191841836),(1135,103366442524819),(1136,968383332164452484),(1137,14765711573),(1139,1720444883556876319),(1140,115465624213971494951698470),(1141,21476401200),(1142,139102516822173),(1143,3579091736498750930966),(1144,23689936944),(1145,3416373),(1146,14295867549),(1147,139100570427549),(1148,140200551743650),(1149,3137857),(1150,25703202864),(1151,1148557009912398008),(1152,9297843613625530097688),(1153,495449291633590320),(1154,725163659088871452),(1155,1044936279962443929),(1156,3383655),(1157,981901280825409620),(1158,1720444882952871998),(1159,116010826121366),(1160,1139534415481462938),(1161,101165136502823),(1162,4686036005155565453360),(1163,572025879065509936),(1164,12349366422),(1165,1143998428126150782),(1166,4612172463818771496996),(1167,136353871487108),(1168,1711437685778554909),(1169,1144000075715223577),(1170,2621481),(1171,1720444885033213983),(1172,136901613223960),(1173,1121512867863625752),(1174,9482765988852080984242),(1175,2621457),(1176,2629929),(1177,1044961022799683748),(1178,8560320698775009263749),(1179,176473294159880),(1180,14295793811),(1181,684600476050317336),(1182,16712007861),(1183,131407076245695),(1184,3137879),(1185,104463671386151),(1186,175930383663135),(1187,3579091739247999762454),(1188,1148557009912447198),(1189,9445881522747927675086),(1190,16711590052),(1191,9298203974172413624516),(1192,1139514621721690274),(1193,3449129),(1194,229256563998812),(1195,76170886956420413016080517),(1196,32040223973969267557703684),(1197,14021128846213328445476),(1198,12349513892),(1199,12618144956902162448454),(1200,1139538264443338957),(1201,13134545706772720951337),(1202,4686022487209388245054),(1203,137454121795771),(1204,563017030140936284),(1205,32040297760945562395926534),(1206,3579091739247999860806),(1207,4686035998007800537158),(1208,1139534965237235890),(1209,136347965464671),(1210,10920927384338698674214),(1211,71335183677961894102442152),(1212,4685968442363652587568),(1213,53332622934078),(1214,563017030140936277),(1215,3375145),(1216,21475344425),(1217,1148555905367113890),(1218,68727664902206),(1219,68727664902192),(1220,208915598884909),(1221,756690509506453544),(1222,4612163455519736479785),(1223,193520556818449),(1224,98966516178969),(1225,1603350193733673028),(1226,139102516387987),(1227,1261030437330010129),(1228,15385147574503101579341),(1229,136901815607460),(1230,810740297608003609),(1231,125908847075461),(1232,14021128846213328445508),(1233,851279847053607069),(1234,176480005750876),(1235,136904700231704),(1236,59380138213393),(1237,98964569841716),(1238,9482747975546707083364),(1239,1932097572630618143),(1240,1333121018595975206),(1241,101167217918125),(1242,2287612460463764455441),(1243,136901949825174),(1244,9335097462319832539309),(1245,1720444882952634419),(1246,101165808427141),(1247,6789217068525882196125),(1248,175930383605791),(1249,1148541612387106868),(1250,3481897),(1251,1134975281656963095),(1252,1135006070466060313),(1253,4095636590559383044100),(1254,222122824687722),(1255,9445746396615687774361),(1256,16711647413),(1257,14094852773211485233174),(1258,68727664902185),(1259,1153061709319880894),(1260,14295908557),(1261,1134986279256465449),(1262,9371909852130196578344),(1263,137454121820307),(1264,1612349146651058246),(1265,3506217),(1266,2891817),(1267,53332622934057),(1268,122060220833942),(1269,8523395679379461947524),(1270,6641399884167764148272),(1271,53332488618032),(1272,21475172369),(1273,136904768397465),(1274,9298019301845659697308),(1275,4686036004056188305456),(1276,4686022493256701829161),(1277,9445872513899338244253),(1278,140754200363189),(1279,14765695045),(1280,1144030862040801305),(1281,15237506057473788264470),(1282,9445881522747927412910),(1283,1771072099553237975048),(1284,1008859098927800343),(1285,1720444884832018526),(1286,2150128559605231334346751075393563),(1287,3137895),(1288,17047216301),(1289,1121523316177813670),(1290,117657945956485),(1291,631419243840446821342454792354),(1292,123709756727494),(1293,14430027923),(1294,136354207555668),(1295,954810955395702807),(1296,16711983288),(1297,109413756452999),(1298,139654017376430),(1299,16711999672),(1300,70427862038360933298143385),(1301,69521019982594984262156422),(1302,4686036001307274641446),(1303,6789217068524942598277),(1304,4058770141607484588068),(1305,1612358493842235462),(1306,1153060607928934560),(1307,9445746396066401747101),(1308,208915598884965),(1309,1040455769877504071),(1310,1144052858179518559),(1311,99517144965270),(1312,136904701681848),(1313,1040435979876712623),(1314,1612398074918617126),(1315,1603389776018030628),(1316,574467049676703749769207529604),(1317,1035944471051493460),(1318,1044962122310688903),(1319,756658070088245288),(1320,1148541614467629206),(1321,8449626707038779580580),(1322,1040432680938946695),(1323,139650326241430),(1324,1711436586065502237),(1325,1135011021691650204),(1326,1031425481885761669),(1327,1153061709118161007),(1328,131403989008559),(1329,127008962683044),(1330,99517547618454),(1331,572017632124321840),(1332,572013783833624624),(1333,1612349146651205670),(1334,1044962121102721159),(1335,1148541614467727510),(1336,572013783833624617),(1337,572013783363747871),(1338,115465624470698665555320926),(1339,1657394489109307440),(1340,4686035992510107738141),(1341,9482639885311252045960),(1342,16711999657),(1343,101167016493119),(1344,9408668239440653861014),(1345,8117414159882596360325),(1346,860289795288826018),(1347,140204713124009),(1348,208915733127260),(1349,77380661434328480975593634),(1350,959367887847751827),(1351,136901949825159),(1352,4685936921015491215398),(1353,117112082342021),(1354,563005484933038128),(1355,572025877991653407),(1356,1153061709118423103),(1357,14647097636781151109126),(1358,14093884498192089202719),(1359,125355601207437),(1360,2039977),(1361,563017030140936221),(1362,2302000),(1363,130307430383781),(1364,1153061709319749822),(1365,1121522207001321502),(1366,1333157302144147492),(1368,1720444883154198590),(1369,15053020599039849799746),(1370,1657385142790520909),(1371,138003139313814),(1372,1585320401255964703),(1373,3547177),(1374,24696938544),(1375,1585336894333083733),(1376,1022608294704956338390071697430),(1377,202326179184688),(1378,3547184),(1379,139102919499986),(1380,1144038015041675390),(1381,1333156208605265961),(1382,77380587633854580723564701),(1383,16644038719),(1384,1823994134915129350),(1385,202317388062737),(1386,71335183677961894102401192),(1387,1612358492500041798),(1388,13208985767694482530405),(1389,193520556802125),(1390,4058720597063177470000),(1391,17181909161),(1392,1585335794821406800),(1393,69521425950584990816551062),(1394,208915733127269),(1395,14020660528483910279252),(1396,229256563826780),(1397,1878069770869022805),(1398,208915598639163),(1399,140754468741333),(1400,262472305868950137102397882384),(1401,127008492937429),(1402,378344154771636230),(1403,195720251220004),(1404,15385147566807594008644),(1405,13209454080476299665487),(1406,940932357460450251106844975108),(1407,1603340847884836932),(1409,210015244607582),(1410,124828379849043371237236818),(1411,1071984270167023831),(1412,945892588104301574292467490895),(1413,21475876923),(1414,108312969494662),(1415,21475319839),(1416,77078319285482020820205758),(1417,10920927381589449711621),(1418,127008023158934),(1419,120960709206212),(1420,792320012448423150753377624073),(1421,175925082054687),(1422,1720444884026376251),(1423,8296352310013454361379438493581316),(1424,8043748802220791185540),(1425,12064648055249806393410),(1426,14899929223),(1427,1819512527466668073),(1428,981902380337037398),(1429,1445725307562344510),(1430,14430126215),(1431,3547198),(1432,69827176415294),(1433,1589840494832894014),(1434,1139547059999326365),(1435,196270073970729),(1436,563005485335937092),(1438,108207052178234428816678950),(1439,138001260150965),(1440,127008962560169),(1441,1720444885033402462),(1442,119996218156275477900419097),(1443,572025878663118940),(1444,572025878663102495),(1445,122408425186410819356295234),(1446,1148557009912430780),(1447,1657393389127729200),(1448,1585335794821480533),(1449,1585335794821480477),(1450,37782953658532082238308398),(1451,1148557009911980194),(1452,10920688686960572833809),(1453,1468220762757849127),(1454,14430150789),(1455,127557107327109),(1456,68726725247024),(1457,8389361709),(1458,3121200),(1459,127008492937366),(1460,1044949476047986823),(1461,127557309087877),(1462,8560316187478465282246),(1463,1612345298024800335),(1464,572017632124207135),(1465,572017632325533727),(1466,7895778481180013936688),(1467,7895778477331723239465),(1468,1585320400517718047),(1470,140202431144134),(1473,1153045214564835488),(1474,4686036004056188289104),(1475,1148545463832322223),(1476,139104932864184),(1477,101165808427153),(1478,140204444491960),(1479,15503909011),(1480,33551491928950896100589612),(1481,139103322153156),(1483,140204713124072),(1484,1711563579859968068),(1485,101167016386695),(1487,3579091739247999860758),(1489,122060220809369),(1490,563003286044246099),(1491,828750302635237509),(1492,131407277514926),(1493,1657384043010195473),(1494,7785255666367503343748),(1495,3579082729299630088214),(1496,1720444883556876350),(1497,1720444883556900895),(1498,495449291499372592),(1499,1049447026616762533),(1500,4538335942979625869334),(1501,4612122919274464075798),(1502,8412544059460740776068),(1503,1585320400987488287),(1504,1121526065091354820),(1505,118211795796118),(1506,1121523316177813639),(1507,8486358059002610696360),(1508,1121527164602982497),(1509,17181909221),(1510,1044962121573073092),(1511,4686022493257306194000),(1512,125908847075538),(1513,8117526760320050544808),(1514,118211795796103),(1515,1603340847884836900),(1516,563003285842878486),(1517,1126026915805282482),(1518,9335174024058354057312),(1519,116011228922006),(1520,14765695109),(1521,66498963782546637051805829),(1522,1013430876867518624),(1523,16711983273),(1524,1031438677165801605),(1525,1603336997177827369),(1526,70126147096801536703266948),(1527,101166412406934),(1528,15369674962),(1529,1044962121572974728),(1530,9335178530960543547549),(1531,16711491737),(1532,981897982155882520),(1533,9445746397715132317841),(1534,118211594543254),(1535,1148557009912316094),(1536,17181909223),(1537,1148536116775346326),(1538,175926021529617),(1539,123709689569415),(1540,140754200355045),(1541,123709353992388),(1542,140204444549345),(1543,138003609215111),(1544,130307430326444),(1545,4058770140507771895876),(1546,9445881522748464136354),(1547,9445881521098660233422),(1548,229256563998821),(1549,77380587633858430155210914),(1550,139102651064525),(1551,139102651064477),(1552,1013431976714674336),(1553,15369732309),(1554,968373436022988947),(1555,14765695123),(1556,16711999641),(1557,15369674899),(1558,140204713124069),(1560,936857587298803845),(1561,1139534415213011140),(1562,138554371571901),(1563,202317522141225),(1564,127008022667411),(1565,4685968444013859700798),(1566,9335178538108174434461),(1567,1044961021927227590),(1568,1044962121103302792),(1569,1585320401323089951),(1570,125908847091925),(1571,97867676172351),(1572,89467521215953768823463944),(1573,122060489285782),(1574,8523427187534893187208),(1575,1008926177124515936),(1576,936862535101046920),(1577,828750302635278471),(1578,1013411081765462166),(1579,175933807181974),(1580,140204713124024),(1581,16711590057),(1582,1144037465621381325),(1583,116010826244260),(1584,15369691349),(1586,1044961021927252132),(1587,140754199945369),(1588,12581490159535329566772),(1589,1067480668794552456),(1590,8560320698774741164228),(1591,17181909145),(1592,16712007849),(1594,193520556744781),(1595,139104932864153),(1596,140754200354985),(1597,262474421489161483201370275844),(1598,1153045214430617760),(1599,21475876895),(1600,14430150749),(1601,1616862093402497118),(1602,3579082729299630088217),(1603,10920936384940078211079),(1604,1148557009174143198),(1605,1153045214430232721),(1606,139654017458353),(1607,1148557008368713906),(1608,12617996332616565071891),(1609,1603336999258398788),(1610,16711999669),(1611,968375085693083795),(1612,139652338819167),(1613,9482775003198496850098),(1615,520010609877134894409316602545002395238431),(1616,127008694296791),(1617,1720444884026613847),(1618,115465033918161135172050969),(1619,139104932913377),(1620,2576128491667288936085707345477676),(1621,25568985136),(1622,1013429776952729733),(1624,1261055726500126728),(1625,193520556818509),(1627,12876304794493026664514),(1628,20605184100368234344513846969725632540),(1629,8781695141206178603159),(1630,1121527164602867925),(1632,14899929235),(1633,1153060608667254963),(1634,954848888547090457),(1635,116558701961241),(1636,9187491942194855313432),(1638,122060220833945),(1639,119687567288493311217205314),(1640,9187334327205899813014),(1642,9408965508355497230498),(1643,10920927384338698674184),(1645,1720444885033345086),(1646,137454121795765),(1647,4686036001307274756144),(1649,9297848146915528573052),(1650,3689691126247949647876),(1652,197370861035621),(1653,15385134050510213890067),(1654,14906410433264178569257),(1655,707149264204210312),(1656,999917327125627030),(1657,104465954152614),(1658,2150190453584401461496005454520324),(1659,1711436585126027349),(1660,1144051210187161700),(1661,1720444883556818975),(1662,25502392427),(1664,33249260523574189116170278),(1665,9297848144166145523836),(1666,139100368904345),(1667,99516943638678),(1668,1044962122311188615),(1669,1135008823070654488),(1670,1720444882952634415),(1671,9335083949869669654692),(1672,119688268305299409180672066),(1673,138001461330070),(1675,1134991228871409788),(1677,981897982156111924),(1678,58654720855398045476014700823958511639),(1679,1013422629388877957),(1680,12148048025),(1681,12349513891),(1682,1135026966690889852),(1683,1135030815786934396),(1684,1035947774888738918),(1685,96723474534678689472651281),(1686,1143997876692230197),(1687,233653603762224),(1688,981897982156013608),(1689,9445872513898734297293),(1690,14020912673430140526628),(1691,1008905282778824789),(1692,1603338098971279396),(1693,98966516727893),(1694,1026904284635766837),(1696,60479649857553),(1697,9445881522747390787746),(1698,9408979012007554154658),(1700,1932095923027591238),(1702,1657381293090275375),(1703,1143983580423331863),(1705,12416524340),(1706,202868284932197),(1707,619027450555899340452879679642),(1708,756674562762661928),(1710,1842018981268103174),(1712,202318663221295),(1713,837766848812695697),(1715,1335348),(1716,9371990951566763212966),(1717,1117016417478754461),(1718,136349912072277),(1719,9187491957589830238260),(1721,1117016417277452433),(1723,136345952182359),(1724,563005484933038097),(1725,9298203974172413362340),(1726,1715941285405974590),(1727,2150175607069896720337864199553028),(1728,1657385143259996197),(1729,2535563671855448907461402672087084),(1730,463924093772226582),(1731,1013431426018943123),(1732,202317387915312),(1733,9408979015306290381007),(1734,1148554259522642124),(1735,119860459266183),(1736,136349643087925),(1740,8560325195776425787526),(1741,193520556802065),(1742,1117016417277452494),(1743,1044936280432255139),(1745,828760199112368275),(1746,9371986446864805601430),(1747,1139547060267884750),(1749,136347965464629),(1751,139654620520501),(1753,168797668231353643618488548762674979192836),(1755,136349710696585),(1756,1044961022799421573),(1765,9445881522746383761570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe01f80211025 0xf8446180591395 0xfc3ee40d98202 0x15764e9877c807f) (w 0x1ed22eaca7d007d 0x40237ac5f91812 0x1bd42ae48e5954a 0x20a22aec88b10ee)) (q (w 0x272e28181a302b2 0x272c3f68cd71199 0xf5433689530fdb 0x1fac01f802101fe) (w 0x23363dd8223105a 0x19a43228b190fd9 0x1eec11188cd0aba 0x8437a87eb105a))) (q (q (w 0x23922aec5d5007e 0x19c458c87ed8446 0x2dc06380d90c6a 0xf84167888b1606) (w 0x1d5406cc87708d2 0x138c1ee83af11da 0x233643b84690186 0xb4616782d112bd)) (q (w 0x20bc4a98155114d 0xf542e9866d055a 0x394063860f0446 0x9743b882d1016e) (w 0x14242cb814904b2 0x222c58188cd01c6 0xb5a453c46910ee 0xb9c1df83bd0692)))) (q (q (q (w 0xf44185831305de 0x233628483310666 0x13f4526814d05b1 0xa41908587077e) (w 0x142446683d107ae 0x127c20883930643 0x229c35a88cd8936 0x15742ea803f08d2)) (q (w 0x229e010863e8abb 0x20bc4a981550335 0xf5430785d30cda 0x5f406c80e501fe) (w 0x229c15f85090292 0x2dc06384e30446 0x843db880f0fc6 0x3662ea803f0aba))) (q (q (w 0xefc18e8d0905b1 0xf4419082ef0b0e 0x1af207fc50907ae 0x1ec411180ff0822) (w 0x1f4c23487911542 0x52601087cf0dea 0xfa0cdcced0591 0x2bba01fc0d90292)) (q (w 0x3663b687610bea 0x1e920a4c03f10b5 0x17d415fc4551846 0xed456643d58292) (w 0xed62d384550f2a 0x20c22aec119002d 0x30c01f80d907aa 0x1da206cc0211026))))) (q (q (q (q (w 0x285413843d58186 0x13ec18982d70bca 0x162c2c383bf116a 0xed40c6850d11da) (w 0x16447243b58f52 0x21cc5df8395096a 0x38c56286a90d82 0xed43e282230f0e)) (q (w 0x2dc06384e307b2 0x36606c814907aa 0x127c65980391b65 0x21cc23a8c430202) (w 0x204a0a4c0e308d6 0x3fc06cc02101b2 0xfc3b684550f5e 0x17cc60043b58186))) (q (q (w 0xce419e848c8ba7 0x3642e983b4891b 0x10444f28c42876b 0x1edc31f869f0b96) (w 0x17cc2d3879718f2 0x205c061875d0ef2 0xed401080d9007e 0xed62288d1a81b3)) (q (w 0xed22eac0d90fb9 0x174c3f043b5887e 0xfe06c85d5007e 0xa601680290139) (w 0xf72016c1550ca5 0x11ce23985d5876e 0x98c301862301ad 0x180e01f874a8bcb)))) (q (q (q (w 0x31c420889e70e69 0x1bd43a0873301fe 0x1bd43a084690a12 0x1d3c010873d0c06) (w 0x3fe30185d3007e 0x1c6a2e9ca3b07b5 0x176a301c223044e 0x15ea2e9c86b0ba6)) (q (w 0x250c4ba462393fe 0x22fc291463f8a46 0x1e9611a8af48deb 0x229e21f83bd079d) (w 0xf4245ac2dd15fd 0xd8c1eb48bf877a 0x22262d388890f42 0x12ba3d0c48d0f41))) (q (q (w 0xd2416c48e5873e 0x257e2438d8a9287 0xb1a4bac4250941 0x272e15882118422) (w 0x274e50585751609 0x10d24bac39912e9 0x1e942bd4435996e 0xbfc44f47a58a46)) (q (w 0x2c2424f49e78a96 0x21524ffc88b10ee 0xee41ef4a3b9606 0xb22552c0df0c22) (w 0x14141994aaf8432 0xe9c1d08d30959b 0x2c162c384de9603 0x127c24d84171565)))))) (q (q (q (q (q (w 0x2c662a48ca29613 0x2cee1eb871f0215 0xbb403d85130665 0x2dfe1d08c4096f7) (w 0x2e0606380b70c21 0x24ca4e9c88b13a5 0x3416c4b958a26 0x111c2fa8888973b)) (q (w 0xcac0be8a449743 0x39418183e0948b 0x318e1dc8c90985f 0x280a28cc13b0a31) (w 0x15b2501c0e50606 0x8cc0dc4c73843e 0x2d661128b588373 0x17362e68aa704a5))) (q (q (w 0x9ce0c6827319e5 0x31e60b982f909bd 0x216a59bcb3717ad 0x243464f4c91959e) (w 0x2fd41b185cc921b 0x23b41eb85830b16 0x1dc22e6c4550542 0x327e3e48c9d822e)) (q (w 0xfaa651c0f51181 0x1ab43c64caf890a 0x275442846ad8a16 0x1e36290851b0be6) (w 0x16644eac25f0bd9 0x29740754599890a 0x3dc3e087470cce 0x2a04547827301ea)))) (q (q (q (w 0x8dc3d189b311f2 0x207c13b8b8d105a 0x4c00b801884e7 0x276424483ef001a) (w 0x27a460183bb07a2 0x6606580c3101e 0x199c0658b5d101d 0x3d407b80f90e8e)) (q (w 0x214438c883894bb 0x1d1c13e8c591482 0x297435680190f82 0x215440f82730fb2) (w 0x2e32139c843109a 0x1ab62c185ed04be 0x2bcc65e85e31801 0x9dc51080ea94bb))) (q (q (w 0x1b2438185b6951f 0x148428d815915ee 0x6542f38b2495e7 0x1f646838a65136e) (w 0x2a843e0859515e6 0x3d427182cb1072 0x300e13e8c5910a2 0x88c65acaa10f81)) (q (w 0x146c62c8851130e 0x2a9a65ec8550a42 0x266c5a6849309a6 0x2132269c9fd1516) (w 0x5c333499b997a 0x624fec013001a 0x1f642608c8f04b6 0x2bcc428401984ee))))) (q (q (q (q (w 0x164428788390032 0x1e34065880f0776 0x9ec13b87c10fb2 0x207c42a84e3109a) (w 0x663a3899b04e6 0x21323c6c3bb07d5 0x215413980191806 0x11c43c14019903e)) (q (w 0x266e159878284e7 0x2af411185150f81 0xaa422f85da9517 0xfc2553c26f19e2) (w 0x220c22f884309e6 0x266c28e85210bb6 0x2a2c371888b154e 0x9f407a851d0c2a))) (q (q (w 0x307c3b344f3909a 0x1f6406580c3101e 0x1d1c42685f90f56 0x266e40f801909e6) (w 0xc246608b6b0ccd 0x149c2db4a8b964a 0x145442188390f82 0xe7c54585090a1e)) (q (w 0x213428e85210a36 0x266e40f899b10a2 0x146c545c2b31309 0x643c188510a42) (w 0x10ec22589fc8a43 0xf0469989fc957b 0xc8c1f549fd8b06 0x17e4257859113fa)))) (q (q (q (w 0x266c2908abd109a 0x88c5334521903e 0x211438a499b8566 0x147415985db13fb) (w 0x64290845f0f06 0x17441398a3a8a43 0x28ee1118b7284e7 0x32d2139ca0f04e5)) (q (w 0x20b43a3884d151e 0x1474139889e951f 0x210c17e8a211072 0x88c2aa4273861e) (w 0x146c139827b0f82 0x210c17e851f0a3a 0x32c4074273861e 0x224c407451d8776))) (q (q (w 0x147459686670196 0x1f6442682731436 0x1d1c290882d151e 0x6640f801909e6) (w 0x1272139c50909f1 0x106c2f2446f88de 0x98c304868d1a22 0x1476574866a89e7)) (q (w 0x2dbc1b9857907b5 0x147e235877886e7 0x3f4290c92b1719 0x249c4468ae68bcb) (w 0x14b42b6492b8b66 0x67467a8244951f 0x2ba62fa894a957b 0x2ac14681270235))))))) (q (q (q (q (q (q (w 0x2f44384411b8b96 0x204c1de843b0b52 0x2bce5e58708824f 0xf04488811b07d9) (w 0x208c21d84b30b52 0x8425785a915e6 0x2f2c093411b8876 0x10ec25785a90e12)) (q (w 0x5442c6411b8236 0x13c1384127829e 0x1f3c01087d087db 0x244618483ea8e13) (w 0x2bfa579c48311c9 0x13bc2604c038d8a 0x136c0f18ad489df 0x2446241891083c7))) (q (q (w 0x330465acb6b05b1 0xe7c1848911164a 0x120c5c14cbd8906 0x2ca4010890a9707) (w 0xfac2c38500997f 0x334e2c383ea9997 0x5c1a482d51865 0xea4656890b0026)) (q (w 0x2fee2418bfa8693 0x176a619c47f0235 0x13e2656c46d0a9e 0xb5218ac559062a) (w 0x40266bc0f901ee 0x12141bd401d803a 0x1b4c0cc84c886f7 0x27dc386870f0d8a)))) (q (q (q (w 0x14b425e87db0a92 0xf4c200845a8333 0x11141e7440187ae 0x162c4ec45c78b8e) (w 0xb5c16c83ea99b3 0x2ad61cc8ab499c3 0x339e1118a970ef1 0x205c520892b0ef1)) (q (w 0x9f463b8815171a 0x1edc296852699db 0x143c5fb880b15ce 0x27cc676880d1496) (w 0x31dc40a8b8d102e 0x3d452b4ae784fa 0x9f45c68ae7100e 0x26cc47c8a5695cf))) (q (q (w 0x1e5c40380f5136e 0x1c82676c23704fa 0x8141c9839b013e 0x20340fd8195166e) (w 0x1edc405852d0a12 0x694205802b004e 0x205407682690d1e 0x1e5c2f98a8111f2)) (q (w 0x1eac4f98ae71012 0x9440a98b9b1366 0x20320d2c23704fa 0x1edc1598a711852) (w 0x3b43bc868f02d2 0x69440b8a5708d2 0x8dc13e82511736 0x6966768ae71012))))) (q (q (q (q (w 0x13720fdc7191029 0x167c5aa42058a06 0xb2c4054a718b42 0x9f462c88150e32) (w 0x2fdc3db81a50f9e 0x11ec571880695cf 0x292c4cd879708be 0x2fdc3db8ae7102e)) (q (w 0x266e3bc8c2904fa 0x2d541ee85750b6d 0xabc155887910ee 0x127c45e86b70d6a) (w 0x2f6423582270736 0x109c5dc8aa2917b 0x22f439081370eba 0x36c3f18c59102a))) (q (q (w 0x45c40b89bd08d6 0x1f3c13e80db1b0a 0x201c614880d034a 0x3c4347877901ea) (w 0x245a0d2c99b01da 0x179440b48bd8446 0x31dc40a82cb1256 0x201c3bc81a51012)) (q (w 0x17f20d2c99b01ea 0x54427e45e58b86 0x1e64187892b829a 0x122c2448d1a8f33) (w 0x71413e82bc9337 0xa0c12842bd8392 0xaf2571c14b029e 0x281215ec7a90ba2)))) (q (q (q (w 0x9f462c4ae78be6 0x1e3c28a89069773 0x1eb4165868b0e32 0xaf4349827d1772) (w 0x443d48ae30dba 0xaf639980150016 0x49e2d383bb024d 0x1dba399c4851911)) (q (w 0x10442dd49078566 0x131616e84c507ae 0x2a6a571c44d1841 0x52c32f4a9b817e) (w 0x6fc26d854502a2 0x2dca32fc1510296 0x1a6c3c84c218a92 0x52c0a780cb017a))) (q (q (w 0x53e15e80bd81fa 0x1e4c34dcb230609 0x2d6c2734b238f46 0x53c3cb4b5b89d2) (w 0x322633e82e2829f 0x4400a800b0ff9 0x197e287865e99db 0x6cc6cf8079045d)) (q (w 0x8be49e8cec8367 0x2c4c32380230999 0x33ce1208d66899b 0x5340a581bf0365) (w 0x6ce28a827b038a 0x5467980c70db9 0x1e620dfc0110016 0x1e3a3ccc50901fe)))))) (q (q (q (q (q (w 0x1e8c3c9898d0366 0x33b432f868b0f5a 0x6ce008800b002a 0x89c0d880790dd5) (w 0x440058015041e 0x1e3c28a814d0296 0x1e620d8cced0446 0x3f46768509045e)) (q (w 0x1e8c3c98148845f 0x19b4318866910ee 0x1e5a0a4c6711172 0x5243558127017a) (w 0x4400580150eee 0x10459140bd8b66 0x15bc27384e90732 0x220c2a485730c86))) (q (q (w 0x2f43d78ab1195a 0x6cc11786b1037e 0x1ba4334888b1212 0x540d882c70cde) (w 0x1eba05ec0110016 0x2f41548ae7120e 0x33b40e281b3045e 0x303451240bd857a)) (q (w 0x49e2818a1309f6 0x2a3a0a4c5f70f55 0x1a241118a39112e 0x1eb42ce892b0a16) (w 0x17dc2fc87af144a 0x5405e879b038a 0x30042a380110016 0x2f43cd81270d16)))) (q (q (q (w 0x540a68151038a 0x13ea0d8c0110016 0x5440a681b10a12 0x16746aa856c82a3) (w 0x1e6a0d8c52d0a92 0x22843c741b3971a 0x1ebc0d8820f0446 0x5340a582770366)) (q (w 0x540a886b1017a 0x52e3d680110016 0x60c44582a91639 0x10437d827b1022) (w 0x227c51c81eb043e 0x15242ce88d10362 0x54435887a319d2 0x2c00a87190f1e))) (q (q (w 0x9ec5c641518022 0x1e3c05e879b0367 0x1b740a887af0e32 0x2c00a87ad0296) (w 0x197c3cf414b8022 0x2f2c3da414b8296 0x1e6c0a581518bf2 0x1ff40a5814f017a)) (q (w 0x2e008800b002a 0x16e2008c5010d61 0x3d41f740bd8832 0x52e00582d905ae) (w 0x53e3d582370bbd 0x16d20dfc3d30d1d 0x8dc64741c58a66 0xb5c0a787fc83d7))))) (q (q (q (q (w 0x6fa0a7c00b05b2 0x2c16c82d50196 0x52c359814f0dba 0x125c2488ce08297) (w 0x52c005833f068a 0x151c2a48010829f 0x984344822314ce 0xb6c5c485f915be)) (q (w 0x52c34987770566 0xb641f5845f07de 0x9ca008c00b05ae 0x245c53386b10a8e) (w 0x2c16b82db0446 0x6fc5508688837f 0xfac22f80110d22 0x1ddc159814f189e))) (q (q (w 0xcec19f82d7068a 0x52c349800b05b2 0x32430740118ffa 0x81c2b1414b8172) (w 0x2d6a0a7c4fd09f2 0x253a0dfc68d0cfe 0x1c64345422f8a1e 0xb6c65f8691045e)) (q (w 0xcec19f801105aa 0xb541e9800b068a 0xaf63fe800b05b2 0xca419780790759) (w 0xb6416a83d28923 0x32c359450b8016 0x1c2c28a832f00f6 0xaf4344850b0d1e)))) (q (q (q (w 0xcfc1a282d705aa 0x1a3a15ec00b0676 0x124425483cf036e 0xb5433388cb0652) (w 0x4459482d905ae 0xcec19f83450a2a 0x1ff415e86dd0016 0xcac03b80fa8923)) (q (w 0x149413586eb0726 0x442ca85e115a6 0x16c45c68c4f0d12 0x163424882d5167e) (w 0xaf436e8277046e 0xb6419d833f068a 0x1ba416d800b05ae 0x16342cd860b0e06))) (q (q (w 0x8bc345852d046e 0xb6416a82db0e16 0x2c19d833f068a 0x12462d982bd0dba) (w 0x9dc59f8b8d0b61 0xd142d982bd0dba 0x107c6278cdd0016 0xb5416d83cf0d1e)) (q (w 0xcec19f834505b2 0x104415e86dd0016 0x1eaa248c7fd0922 0x1c2c1e78237125a) (w 0xb6c2488691197e 0xd1400882d905aa 0x1b74005833b067e 0x76452942bd857a)))))))) (q (q (q (q (q (q (q (w 0xcee13e8b8c83b3 0x46a1a2c57507bd 0x31b44a744918bea 0x9c19644a98652) (w 0x13640f2835d02ea 0x3c4355450b929e 0x7c40f745df81da 0x3415e41ef897a)) (q (w 0xe94603801703e3 0x31f425c84810bc3 0x1382321c5f70966 0x210417683331596) (w 0x254c2dd852b0a5a 0x2494335866d10f2 0x249232fc7c90446 0x197c67c851d8a3a))) (q (q (w 0x1f2420884391592 0x199e45189248cbf 0xc2c5b6467f8b76 0x21e469a468b8a12) (w 0x1b0435b86190d27 0x1a4e47986928d63 0x160c1b184d10b21 0x13461e883d7110e)) (q (w 0x1ace42d8c5b0fc1 0x2e2442e865f17a5 0x17962f283d68cbf 0x197c2f28bb70b2d) (w 0x216c0f0824b0492 0x78642d824b0b2a 0x1282124c64b0345 0x274442d45e58846)))) (q (q (q (w 0x205c3f086b303c2 0xbc26a817a83c3 0x197e491874e8c97 0x2492359cc430f15) (w 0x217434986eb8cd6 0x1f240a9865f08aa 0x192c1eb465f8822 0x1e4e01783d68eef)) (q (w 0x1ddc3cbc2ed17d9 0x1dde3c9817b07a2 0x1aca32fc2410cbe 0x104449286711172) (w 0x1e4c1e983bb104e 0x1e5c5f846b3805e 0x5ec2618cf90f2f 0x5ee12087c90d66))) (q (q (w 0x1ace0138a7b0f25 0x12ac1e78a1117bd 0x1acc0ba891b0212 0x31bc30a827d0c96) (w 0x197c0bd88350482 0x15dc51c417b90b6 0x1b2430c8703048a 0x192e2968bd70d9a)) (q (w 0x197e1dd802f07a5 0x216c0f08aa102f5 0xe341f5417b902e 0xe341f841e189f2) (w 0x1104006438d8712 0xc1c0d046b388a6 0x312a0d0c3dd07be 0x12fc102430788fe))))) (q (q (q (q (w 0x2fc42c384dc840b 0x4223ccc2ed0a1e 0x2b3418d479f84fa 0x20ca3d1c00700e6) (w 0x21723d7cc59171a 0x1ebe3d788351712 0xf44332817d121d 0x1e7c08584ab00a6)) (q (w 0x289c424466598de 0x199407a882514e6 0x1ebc15987c70446 0x2fdc5c48789092e) (w 0x1e7e068876a8ccb 0x19fa3d7c5f71801 0x12bc3dac52d0822 0x1f7c28783230faa))) (q (q (w 0x17dc2c185a7195e 0x6ce0d987b1090a 0xaec12f838d0ac1 0x1ebc0d985ed0bd2) (w 0x303424285f7171a 0x194c10d82108367 0x21e458781d3168a 0x1b0435b86730c6e)) (q (w 0x1f2c22f8b510ee6 0xad2108c41f0fb2 0xd0422d42b581c6 0x143c61f48118672) (w 0xc3c07f87d09107 0x2c84184800c910f 0x12c0578cb4912f 0x53c1c681e10706)))) (q (q (q (w 0xc3c5e484bf1426 0xce41c1868a8097 0x302a0f0c273029e 0x26ac45e427385e6) (w 0x185428887b105e7 0x17e43ef85f70fc2 0x11345f148a198de 0x9f452048cb867a)) (q (w 0x1f52450c8a10fae 0x1ec420888a10a3a 0x23466b786150a2a 0x1d5c483c42b0cfd) (w 0x163c4de490f8272 0x1f840cc845f0966 0x1f3c296890f0c86 0x14245f087b10fae))) (q (q (w 0x1f546b786150a2a 0x1652468c8d11142 0x3f449487f9094e 0x153c6c144a791a2) (w 0x243e1108a968ff3 0x246e07980ef0db9 0x27ac17e86fd0fad 0x246e3c8891b07e2)) (q (w 0xacc54e8c190e19 0x246c3e889238b3a 0x17dc3f085f90fbe 0x1f5446884a718de) (w 0x16f2253c7731142 0x16f603983a118a2 0xfba450cc2d0fbd 0x95c12f858d09de)))))) (q (q (q (q (q (w 0x17cc2ca85910b4e 0x13be45083bb0fbe 0x17ac2448c1d1a35 0x1f7c2f984ef17fe) (w 0x17ac1da888889df 0x23e21dac7df0be6 0xebc64248898f2a 0x95c01f84c1191e)) (q (w 0x1dcc3ef892904fa 0x1f4420884470fa6 0x1f7c62c83b509de 0x17cc3c883b51112) (w 0x1f7c2f98bcb0fbe 0xfc0d98708807f 0x2a1c3ef42578fbe 0x14241c68c16876b))) (q (q (w 0x25242ca8b9704be 0xfc38485f30b4e 0x23c424d44ef8fbe 0x88c15484ef08be) (w 0x95c3e983b50f62 0x1e442d38c1b0822 0x95e15d87df0be6 0x17cc5cb85091409)) (q (w 0x24921dac7df04ae 0x2a1c3d88223019e 0x181c22b889d0a56 0x266c2a38493076a) (w 0x1c2412b8bff13ae 0x1f7c2e885f3007e 0x33e55087b0807f 0xfc3f087e51476)))) (q (q (q (w 0x2dcc2a38cba84af 0x13be11180ce876b 0x7842c383ef076a 0x95c284830f144e) (w 0x1f7c1e487090986 0x299a12bc03f0fc2 0x143c02587e509de 0x1e4415982570faa)) (q (w 0x11c43ef83c90e12 0x6fa025c03f0fc2 0x1dca0dfcc7515f6 0x5fc1a3404b8096) (w 0x1ba45358b1d0ada 0x11dc23e89091116 0xb1c53386690cde 0x1dcc12bc2230566))) (q (q (w 0x1f5c3f285150f62 0x2f2c60085910faa 0x1f2c02587d30bf2 0x12e01f87e10fbe) (w 0x1f443e983b51629 0x3fc6538509110e 0x1f3c01f87e10fbe 0x17e45e5404b8096)) (q (w 0x95c3e987d5076b 0x12c3eb87e51766 0xacc16386691116 0x1f7c3e582230ee6) (w 0x12e3d8803f0fc2 0x12a23bc22313d9 0x11dc3d8404b84fa 0x2e2451387d30fca))))) (q (q (q (q (w 0xfc3f087df0096 0x244468d403f9542 0x53a025c3bb118a 0xc3c28484bf197a) (w 0x12945b586dc88ef 0x23041f580f901ee 0x11dc0f085870b22 0x1424650830f0096)) (q (w 0xacc48b404b8f22 0x1f5c179803e88ef 0xe6c43042f38f62 0x56c26644ef932e) (w 0x16445d483ea82b7 0x346a266c5ed0b06 0x2b42c645c78b8e 0x10f469d87ce90c3))) (q (q (w 0x221443a48878872 0xd6c1cf8d1a90eb 0x1f4c3ee84a7110e 0xe0c1bf8874910f) (w 0x2a8449287b090eb 0x104425086c10ce6 0x221e3ee88870726 0x8ba086c0770219)) (q (w 0x22265f882ed0b0e 0xb1c111827b0f61 0x2d143d8489d8fba 0x227410d892918e2) (w 0x1f743ec87cb0c6e 0x22743608ae0913b 0x2b8244ec7dd007e 0x2d8c44e86711172)))) (q (q (q (w 0x20ea44ec7dd007e 0x20ee2a489091116 0xca2450c02312b1 0x230660e82ed112e) (w 0xaf2450c8a10799 0x159c16448c582da 0x23c644b83f091a3 0x12fc282820709f9)) (q (w 0x157e2af8563061e 0x273248dc0670655 0xfc3ee492d8cba 0x2ba24cbc5b312b3) (w 0x1cc5d649d1890a 0x6fe55f81be93db 0x3172508c2ef0655 0x2241b64a138672))) (q (q (w 0x3dc1364a5385d6 0x11844504a73847e 0x107c15a48a18762 0x29ee60186e4856b) (w 0xbca543c5a111b9 0x227a54ecc0115be 0x12c2fe489f99d2 0x174401f85b3153a)) (q (w 0x227c5f387d49593 0xeec1f582f305fa 0x2b243eb87e5007e 0xb7436289929597) (w 0x171c1e7870d0faa 0x11fc24184a30fb6 0x2b243eb8acb08be 0x16cc2e883bb0bfa))))))) (q (q (q (q (q (q (w 0x305a2e3ca9d007e 0x21e44d04a9d8b5a 0x82c2b149a18d8a 0x152453d856c9593) (w 0xbbc66b8b1494f7 0x4e400488ca9597 0x239c5078ad69197 0xc143318694941f)) (q (w 0x1041b88227073a 0x13a444f8bcf13ee 0x167425e854919d2 0xdc41b946638a5a) (w 0xdce23489fe86e3 0x76e14581db1509 0xdb244fc32507dd 0x30c3af436186c2))) (q (q (w 0x27fe3e889f78e7e 0x1822171c01f05c5 0x322a06ec0dd01c2 0x10c2542c13b0892) (w 0x342219ac437066a 0x2b2427d44318626 0xb04127825d11f2 0x9843094437846e)) (q (w 0x9c2309c237049e 0x235e0c888d70416 0x9c41c4828b086d 0x5411b84bf09fa) (w 0xf0c1df85830382 0x9741274437815e 0x35ea12ec2370516 0xb0443182990496)))) (q (q (q (w 0xefc2c181c1097e 0x13ea125c0af0786 0x12fc125825d086e 0x16344c18d688497) (w 0x5425f82370496 0xa3c30981c1038e 0x12fc125858d0522 0x79c129424b846e)) (q (w 0x73412ec16f09b6 0x5411b84bf0322 0x16a400b428b8496 0x25bc411429192c2) (w 0x2164409883110b6 0xf444a7831d095e 0x16c4201833d0812 0x2bc2c682910bf6))) (q (q (w 0x298446b827701ee 0xe2412e81cd170e 0xa2c27e84fb05fa 0x8dc25f80150496) (w 0xc5c46b8562802b 0x64c27e84fb009a 0x1aaa125c4bf046e 0x54125868f0042)) (q (w 0xb5a125c4bf1b72 0x5340c9828b9b72 0x5425f84fb09f2 0x2c44a88d56829b) (w 0x323c2d3855b11f2 0x8dc25f89b90496 0x10c458640b1829a 0xcf42a2894f09b6))))) (q (q (q (q (w 0x12fc4c1858d078e 0x92e0588015046e 0xa4611b84bf04b9 0x12fc0c98a2509f9) (w 0xcfc0a7414d829a 0x5425f814d05ae 0x15120a6c2910496 0x5cc26e84db05ee)) (q (w 0xa4405884bf029a 0x13f4026828a8163 0x12fc058819111ae 0x2c60058015046e) (w 0x53626e893505a9 0x13e40c982d702e6 0x2c00a84bf09f6 0x5cc15e424b8162))) (q (q (w 0x97447c414d829a 0x13446b8271144a 0x12fc0a6819309fa 0x2c40058015046e) (w 0xc6468440b18496 0x136c14c8544829b 0xb5458682f704a6 0x5cc008424b897e)) (q (w 0xa440e6824b09ba 0x8dc27e892b0322 0x12fc058814d002a 0x25c200ac0b1061e) (w 0x368c38b40b18782 0x64611b840b04ea 0x158a125c08d0929 0x175a12ec5b10682)))) (q (q (q (w 0x11ec533428b91fa 0x3c452a42918566 0x26cc3e68a568533 0x24dc4a242c1846e) (w 0xbde0a9824885ab 0xc5e39e80210e7d 0xc663db80210f71 0xc762808ac904e1)) (q (w 0x5219fc16f1a1d 0x3443aa40158a0a 0x8441144038f6e 0x27c0a144099026) (w 0xd941af8360886f 0x18221afc36906d6 0x1c2a1b5c0c10cb6 0x177a24ac439088a))) (q (q (w 0x120424844fd81ea 0x140624588748923 0xd22269c5f309a5 0x12fc09343498746) (w 0xe8e19c868a824f 0x1d2a160cd230581 0x8844da455b9992 0x16a61a78cb88443)) (q (w 0x24322d8c8f30f49 0x27243a645d795ee 0xb5c05682688bbf 0x36940c684ad0862) (w 0x2b600584bf1682 0x23e2309c23f1189 0x6f452d468b8016 0x1aae2428d448d1f)))))) (q (q (q (q (q (w 0x1e9640d80211015 0x335243ac9fd124d 0x23160e081c70ac2 0x1372305c59d0c15) (w 0x22da46bc50505e2 0x253a45bc4bf0a0a 0x2d1434648fd86ce 0x12e41d48d28921b)) (q (w 0xea609d8a3717f6 0x20740108a851019 0xea622785f90752 0x113c25c8a370691) (w 0x113c47143498276 0xea61d48846924f 0x844068151108d 0x249e493892b903a))) (q (q (w 0x89c22f8b2b1289 0xacc2fc835d095e 0x24de5798d28926b 0x233c2cd884b126a) (w 0x166e3c08c3d0b9e 0x273c2e7c0cb0e89 0xa843eb85f9089e 0x24da467c927101a)) (q (w 0x30cc22788cf074a 0x30cc2cd892b0bf2 0xea4393844f0bf2 0x7121d4c8471256) (w 0x71c11641c586a6 0xc8c2cc41c78382 0x34946258a190b5a 0x17dc24284af0a02)))) (q (q (q (w 0x14062c189d4845b 0x17dc1f886ad195d 0x13c460b4599890a 0x12142f48339181a) (w 0x5da278c5990bee 0x17bc2668031037a 0x1eac660825f0d22 0xc7c19284af06d2)) (q (w 0xcf42fb8bcb1a4e 0x14542c18a6f171a 0x12142788c0f181a 0x140448841778b32) (w 0x17dc5c684851122 0x117218fc43d1a4a 0xfaa183c9e9060e 0x17b42c185ad112e))) (q (q (w 0x12142fb8b8d04be 0x12143d6831f060e 0x6da0bbc177045a 0x2a843e341b790a2) (w 0xc1e09e8b8a845b 0xc7e39585d91809 0x3521b4c2b30f11 0x117601f8283137a)) (q (w 0x20fc298807f03ad 0x6c2058153011e 0x3d406a894d147a 0x3014334866f0c76) (w 0x1dac3c4872b0566 0xfc22e8139027a 0x17dc42e87ff10a2 0x36c1168c6f0446))))) (q (q (q (q (w 0x1fc09c879e80ff 0x43c035831e80ff 0x1e244128a3d0566 0x217413e80f501aa) (w 0x36c1168c6f0bee 0x1cc083406b80fe 0xaa411886f480ff 0x8b4111826f04da)) (q (w 0x23e165883f04fa 0x26c44e2866f1301 0x20fc116808f02fa 0x17dc42e83690596) (w 0xb02047c06b18de 0x23c01f828300d6 0x205413e866480d7 0xef4693406b80d6))) (q (q (w 0xb02047c32107a2 0xcf41e340d584ee 0x161c5f6822f0012 0x95c3c441d78a1e) (w 0x2884424883f0a92 0x8b43ff8277144e 0xcaa0bbc17710ba 0x8dc4a686ff005e)) (q (w 0x8c65b5850f04ee 0x20543b5844917c1 0x1d343ef85df0186 0x65c118831f80d6) (w 0xbdc1164231845a 0xc7c4a6806b0e9a 0xeac39589db00ba 0x8b4035874d0462)))) (q (q (q (w 0x8dc5108bbc8463 0x2aec36642f784ee 0x20fc16e89630643 0x1dac2248c2307ae) (w 0x1f7c2ef80c3102a 0x65c06d823105ee 0x8c6116806b0e9a 0x193c30c88eb0c7d)) (q (w 0xb744b186cd0ce6 0x308c1eb8223107e 0x30c40a876b0892 0x1ac3a687df0bbe) (w 0x8c406a8369845a 0x1dac224808e81ab 0x1f7c2ef80c3102a 0x23e035874d192a))) (q (q (w 0x1dac2248c270d21 0xda40618815009a 0x1d343ef85df063e 0x23c42480d500d6) (w 0x240bb80fa8463 0x8dc17b8a571446 0x354118814904ee 0x65c035808f1092)) (q (w 0x2b8c44b406b845a 0xef421c8bd0811f 0x3ee2f3826a81ab 0x162c2c78a2b164a) (w 0x1b041b941778a12 0x2162116c62d0c6e 0x1cc681423180d6 0x17e4f8805e85ef))))))))) (q (q (q (q (q (q (q (q (w 0x19cc32780350346 0x34c05f86cd0d8a 0x5641d88d390196 0x32c05f805e863f) (w 0x56433586470346 0x17e111831f05c2 0xda64f388ad10bd 0x22e44338c430ced)) (q (w 0x2af4322864d10ee 0x2fc1e58609199e 0x23cc3628bd70a62 0xb8416f815900be) (w 0x1b3a02fc223063e 0x12f402f81810606 0x214441f85091092 0x8c441988590ffe))) (q (q (w 0x216428787c70446 0xc7e06d82c080bf 0x216401f845d84ee 0xfc47589b6899b) (w 0x3b44de8ce289e3 0x13c45a2874d026e 0x1ad45df839b0e56 0x1dac34686730c6e)) (q (w 0x108420e86a910ee 0x13345cf88670826 0x20fc1b4878908d6 0xec43ff88510a1e) (w 0x1f1c11182311066 0x216402f803f04ee 0x17c284884880bf 0x24f401f405f90b2)))) (q (q (q (w 0x21621b4c05f10b2 0x9042ef805f0c2a 0x345a02fc1b706d2 0x162c51741b78fe2) (w 0x4240878d171526 0x298c176850a86d3 0x333c5844413897e 0x107600286090c22)) (q (w 0xda2118c2311065 0x2a3417b436984ea 0x3f4685810b17de 0xd6c0e3809e85ef) (w 0x1a3c1538401012e 0x1e4c09488110286 0x9444d98b0d153e 0x3b4078840b049e))) (q (q (w 0x125c0db8d17046e 0xbdc08181050462 0x3d451f409786d2 0x25c40a805f104a) (w 0xfc417e883a8207 0x3cc629410588be 0x71e11b826c836f 0x3d411b81771451)) (q (w 0x1ac08187ad0bfa 0x20944f98c670506 0x216404b881500be 0x9440a9891c812f) (w 0x222c2eb41038a5a 0xd3443d41778d8a 0xec463483cd06aa 0x1f3c3e8870900be))))) (q (q (q (q (w 0x1ba454782e4854f 0xb1c24d81f70d76 0x19f432b8b27199e 0x196c6ae814b0c12) (w 0x1f64339863703a6 0x2e41e682a70f96 0x17c57683b10192 0xb963e887090f9e)) (q (w 0x23740fb8a8f1141 0x18d433881d3058e 0x19743048b270cb6 0x2d442338461199e) (w 0x2bb417286c10dda 0x2e415387cb0fb2 0x1f44384805f0192 0x35fc5a841d38f9e))) (q (q (w 0x1c1431b88b90cb6 0x2e406481d30e0e 0x1c2402f87cb0fb2 0x74e15387cf0fa2) (w 0x119c2308d5d066d 0x18dc35b865b16a2 0xa9c0e9869d115e 0x1f643e7870900be)) (q (w 0x17920e9c7d10f96 0x119c23083371566 0x2a5c3b941f78e92 0x1f842e382230fa2) (w 0x1ec44cb87df181a 0x2d0a153c7dd1542 0x266444585391952 0x1b8c15882ad10f2)))) (q (q (q (w 0x167454789150dca 0x32ac3c242e58762 0x2ab427d42f7855a 0x12ec2a387dd0a12) (w 0x1ba43eb84c9151e 0x1c0c0d8864f0d8e 0x26240ab87070e02 0x20120d8c59d0a5a)) (q (w 0x21b426343698ca2 0xf3c2a382dd151e 0x64c2c384bb09fe 0x309c36e83130862) (w 0x1f3c2968be10a12 0xf3611189590822 0x1f5a263c0e30fd9 0x2da21e6c7dd079a))) (q (q (w 0xf3433f44cd8626 0xb921e6c9590a5a 0x117c3e889f90ff2 0x190c25887e10096) (w 0x256429687cb0fb2 0x2e62172c4110446 0x13c6362895910f2 0x281c37481f5151d)) (q (w 0x2d1406e863305aa 0x125c1ce877300ba 0xf3411189590f96 0xb562848bcc83eb) (w 0xe761e4841f03a5 0x117c1548d130bd9 0x21bc1108a150bee 0x38c03e87e109ea)))))) (q (q (q (q (q (w 0x4ec3b9871d152e 0xbf43e88737032e 0x37c3f6407d80a6 0x182a110c397066e) (w 0x16740d882f705ca 0x1b746c386430fc2 0x1f4110871d00de 0xca4199831300a6)) (q (w 0x1f441ce87d30746 0x13c416e82e105aa 0x88c26187cb0fb2 0x1cdc1c985090792) (w 0x21e429b852d19ee 0x7d203ec6c512b2 0x197432886df0d2a 0x10642148d110fa6))) (q (q (w 0x2c4c3e587d9083e 0x1b9454783750c8e 0x1cdc483875700fa 0x1f5c3ee83cd0a5a) (w 0x52a0fac22312b2 0xec434381a101ca 0x35843e886590cae 0x1f8402581b105ee)) (q (w 0x256429687cb0fb2 0x1f5c3ee83cd0446 0x1f5c3ee8509181a 0xc3c22f8cd28297) (w 0x1f4c0e98b51080e 0x2a3c2a381f50296 0x191c35086b70dca 0x1cdc483875700fa)))) (q (q (q (w 0xf2411189590a5a 0x1f5c3ee83cd0a12 0x1f4c20f867e80fb 0x2564296807d094e) (w 0x86a03ec7dd079a 0x2aec376414b968a 0x14b4111807d0ae2 0xf5c3e7407d92b2)) (q (w 0x4320d0c411083e 0x109c33f41d39252 0x74c38e41f58eae 0x1f4c0fa80fd15a6) (w 0x256429687dd094e 0x7d4086871c83a7 0x1f7425387d30a5a 0x1f4c0d089a912b2))) (q (q (w 0x2bfc16e87dd094e 0x1f40e986e50d8a 0x1f7449489590a5a 0x1f644c6410d81fa) (w 0x2bf20d0c9590f96 0xd3432b88dd0cf6 0x19ac43c81d38f0a 0x5fc27441f58592)) (q (w 0x2b1437642218a9a 0x1f2c3ec81f50ae2 0x279c11189590a5a 0x1f425e87d10442) (w 0x55c19084c883eb 0x6843e981b303ea 0x1cdc111815b0fc2 0x14b403e84bd021a))))) (q (q (q (q (w 0x71432e41a192b2 0x149c417852906ee 0x2b5c3f28cdf0332 0x1f2c3ec859d0362) (w 0x256403e84e30a5a 0x6860d081b18446 0x55c2a5854d03a5 0x1b8c5eb8525151e)) (q (w 0x1b4448486c510f2 0x56c0d082230a5a 0x12f408687370446 0x1f2c4ac807d0a5a) (w 0x26343e9415b8fb2 0x56c1908afe8343 0x56e4ac807d0a5a 0xa1a0d9cac50d99))) (q (q (w 0x56e086819702b6 0x14b453d8ce90361 0x1f6111807d12b2 0x1f43f0815b1385) (w 0x107c64087ce80fb 0x1f6403e81a082b7 0x1f5403ec9590f96 0xf5a0d8c50f0343)) (q (w 0x140c15341c585ea 0x88c48b87d50fae 0xfc55087b100fa 0x1f45e587d483a7) (w 0x17dc0facadf0f62 0x74e0e987e1054f 0x1f842ce824d0ee5 0x1f3c1d8803f054e)))) (q (q (q (w 0x74e253873703a6 0x74a126ca61178d 0x17dc5e541d39356 0x1f540e987e1054f) (w 0x74e55087b100fa 0x7d42fb82f30fc1 0x74c3e8804b1542 0x12a2025c1f50bee)) (q (w 0x25920e9c3eb0b0e 0x56c01f41f588e2 0x7d20adc04b0fa6 0x1f4a0fac7730566) (w 0x117c0ad804b12d2 0xb8601f87e10b3a 0x12c3e98211007d 0xb961dd89d88423))) (q (q (w 0x1ec439b82110f9e 0xbce170899b1542 0xfbc2c580fb18dd 0xb8417980f504fa) (w 0x43416587d481f7 0x1f3a086caa10f62 0x43439b821113b2 0xf9455087b11336)) (q (w 0x1dc67740fb81f6 0x12c0fa87d28423 0x3ec3f0859d02b6 0xe4c44e40fb807e) (w 0x330436e41f58666 0xc4403e87d505e2 0xb8607d8aa10f62 0xfc466b82f10341))))))) (q (q (q (q (q (q (w 0x2a843d8879105c2 0x7d43e741a181f6 0x1514270865f004e 0x1dcc2f88561037a) (w 0x225c2c08c4b04be 0x1f4c0ad8791045e 0xc2402585910bfa 0x288466083110dba)) (q (w 0x1f43ea81d3061e 0x3ec0d08aa10f62 0x2d620fac03f0b66 0x1f3c0a98ae10c92) (w 0x221c1ae8c4509c2 0xe6c03e87d5007e 0x26a2117c04b0fa6 0xccc013884f0a56))) (q (q (w 0x7d45af871d045e 0x74c1888cc10dba 0xfc2d9807d0faa 0x1ec40ad804b0fa6) (w 0x2a84086873701f6 0x2a843d881b10342 0x56e47e84d881f7 0x6861e7877718c9)) (q (w 0x161c5f680271265 0x684443833307a6 0x1f3c0cb807d0faa 0x1f4c01f80fb073a) (w 0x1f3a0d0c1b10096 0xe7403e81a111b6 0x3ec02587d3007e 0x2d9429c403f819e)))) (q (q (q (w 0x23ec4e5404b8432 0x19c445c837280fb 0x15d44aa40cf8cd2 0x11ac621896d0d6e) (w 0xfc086873681f7 0x43607b8010807f 0x213a01fc03f0fb9 0x59c0d78c4d03be)) (q (w 0x6345a085070502 0x7344c189668343 0x7d62d386008363 0x31ea117c0f50421) (w 0xb861f08281803a 0x21cc0718c630501 0x1414209428188d6 0xbd61a08a9c85e7))) (q (q (w 0xdce24084871651 0xb021bac02306d1 0xa3c0e6439d84ea 0x20e041809e851f) (w 0x63413481a10959 0xe8e565832e8343 0x7121e6ca331415 0x16bc01f41c5888a)) (q (w 0x209402f881487cb 0x129e24482f48827 0x2382256c59d0ce9 0x4662d684890232) (w 0x30e4187891b0579 0x41c03382bc89d3 0x122462544f180fe 0x1406222862889eb))))) (q (q (q (q (w 0x26f464b81b70579 0x141e11a8cea836f 0x142e02780450655 0x3312086c0f90219) (w 0x2922292c03f1322 0x237227bc19309ee 0x25c3a645278f0a 0x14a66598434812f)) (q (w 0x201a29cc1a50e79 0x10c22b0ccc113be 0x2f022c0c503097e 0x267c4ab82f906ce) (w 0x74a17cc503097e 0xbe4403830f05e2 0x178c2b08581057a 0x140c25f84070bba))) (q (q (w 0x32c24b8c090bfa 0x6c20e9c015007e 0x235c0eb8bc103ca 0x2c25f82f905e2) (w 0x30242fe8b8717ce 0xf6400a8503092e 0x31c308456183a6 0x196c0fb82bd014e)) (q (w 0x19c431888b90862 0x203c3db89250cda 0x32c28184bf0fc6 0xaf22c7c015007e) (w 0x15842c789df0862 0x101c2ee8be703a6 0x30242fe8503097e 0xbe415e41d3892e)))) (q (q (q (w 0x12a217cc4bf13be 0x44254c30f05e2 0x160417c84131982 0x101c2ee85e303a6) (w 0x30242fe8503097e 0x12fc25441d3892e 0x75c0b881b08953 0x12fc17888d70952)) (q (w 0x2e1c5f3800b002a 0xba45fc44a98a06 0x330464d83c503ae 0xbe425482bd047e) (w 0x101c2ee85e3002a 0x30242fe8753097e 0x140c30a81d3092e 0x140c25f843117ce))) (q (q (w 0x75e30a874c83a7 0x12a62d683c517b5 0x6c40ba80af19a1 0x2f04102853f11f2) (w 0x2e1c254801705d2 0x5428184bf0ea6 0x151456a40af847e 0x12a6358849a8363)) (q (w 0xc5c2b0c0cb100d 0xbc446b802717e6 0x12fc0e9850301fe 0x2dd22c0c015007e) (w 0x151c18c88270446 0x2bc5c7801501fe 0x2c2038581057a 0x12fc281843103a6)))))) (q (q (q (q (q (w 0x5b447f80ac815f 0x74c28180af04f6 0x2f9c2e040ad8596 0x74c28184bf015a) (w 0x8fc1e18bda815b 0x140c25f814d161a 0xbe42ee85fc815f 0x140c25f84311802)) (q (w 0x5d40138bf2829b 0x81400a8bc103ca 0x17e4619416d8a06 0x5b4178810c83a7) (w 0x101e2818b068787 0x6f455b85dd1449 0x12fc26d8ad5015e 0x2be60480150a06))) (q (q (w 0x20d422f8b710ef9 0x88c62784f51896 0x6f451245818f76 0x17e460681b1029e) (w 0xe3405783630b02 0xf0c20385471812 0x5428184bf02da 0x241c3af40af815a)) (q (w 0x2a5a0a7c7b9100e 0x1d3c398816d8446 0x53c1e1c5250e6a 0x2427b80a10276) (w 0xe4417c858d078e 0x9745e282590682 0x28940938563028e 0x6c40de81c103be)))) (q (q (q (w 0x12fc2fc806b0e72 0x5428186151482 0x17f2004c52b1812 0x220a7c81901fe) (w 0x3443af400986c6 0x28409d83c3100e 0x2f141c882f909ee 0x49c2b1814704ba)) (q (w 0xbc0de81c1144a 0x25dc26d8ad503c6 0x53c2fc806b0012 0x140c30a8c09097e) (w 0x2022004c015007e 0x17dc3a080cb029a 0x140c30a8009172e 0x266048015007e))) (q (q (w 0x140c25f8c6b129d 0x2f040f28175004e 0x2062050c205002a 0x2ca093c0ff0bf2) (w 0x5c1e28bdb081a 0xba4178830b05ae 0x64c13082590016 0x28400484fb09f2)) (q (w 0x18546048a41024e 0x2600a8503097e 0x22050c06b1065 0x184a004c0ad015e) (w 0x9ec00581a10862 0x2625f85030012 0x2b631788790f09 0xaf2057cb4b1399))))) (q (q (q (q (w 0xdaa059cbe1184e 0x118443e412798c6 0x30a439a41478b3e 0x5364d38a7d0e32) (w 0x1d0a0a7c6671511 0x536004814d1852 0x1f242ce8a8b0ee1 0x14b438c81a18f5e)) (q (w 0x206c43a877e8363 0x3034189884117aa 0x6f622485090166 0x6f40efc0cb1015) (w 0x53453e80090362 0x6c464a803e8363 0x1ef429681a08363 0x6f6061803e8343))) (q (q (w 0x6f40f1c7190ec5 0x29f400481a1007e 0x53664a81b1029a 0x6863ae80210ebd) (w 0x5360a68ca700d5 0x219c2ba8aa30009 0x1b0431b8b9f003a 0x126c35a887718c6)) (q (w 0x6c615d8a42800b 0x1d320dec5870861 0x1d0c39f871901fe 0x34c45808c40840b) (w 0x18401980b30882 0x96602987b30e36 0x19c430888b903ed 0x23d412c892f00aa)))) (q (q (q (w 0x31c05b80c30eaa 0x32c3db87b30f82 0x1964056810080ab 0x1e140dd40ad81be) (w 0x1adc31b88791962 0x87c05681f70d82 0x2b616482c3042e 0x22e408080df03ed)) (q (w 0x2b433686710c62 0x17f42e880c700aa 0x3643e3852d1802 0x1ecc3de87350f72) (w 0x53453e80090f82 0x142413b803f04fa 0x184402c824880ab 0x21b42ab40ad81be))) (q (q (w 0xcdc250852f099e 0x233423084671566 0x2b44f286e109c6 0x104c60085fd0ba2) (w 0x31c11180d910a2 0xfc38c8159016e 0x2cc0de83d0815b 0x20944ff880708aa)) (q (w 0x142413e8719015a 0x2b613b803f0196 0x196c0dec61103ed 0x19b433886311172) (w 0x206c06c883f124a 0x31c13e80ad1072 0x2b613b803f016e 0x1f9c38c80d90ffd)))))))) (q (q (q (q (q (q (w 0x24056803f0fde 0x15413b827d029a 0x9f40048055040a 0x27ba02ac277007e) (w 0x14e41e582d50726 0x782056c2dd0c36 0x15ea06cc509061e 0xfc02a86eb015a)) (q (w 0x88c004874304ee 0x2b653e827d0e6a 0x78624585590bd1 0x1bc1c08a130759) (w 0xb5450d83eb05b6 0x14241878b2d17e6 0x12ec52342058b0e 0x202c0ac80d9040a))) (q (q (w 0x78448540d98196 0x1a7c24985cb0886 0x1b1406c85f30b4e 0x2406587b70dd6) (w 0xfc0a68a7d0016 0x1494056805504ee 0x186a06cc0ad04ee 0x36402a800b1596)) (q (w 0x32c52e87b681b3 0x81652e805483c3 0x32c0fdc1fb1015 0x29f400481e1040a) (w 0x2b402a8277007e 0x17f4600405581b2 0x289c06c814d00aa 0x2b6075803e80ab)))) (q (q (q (w 0x1bd206cc0410309 0x2092075c233055a 0x21e44ad41858e32 0x20220f0c52d0d8a) (w 0x181469b82dd0c36 0x3fc40c8223007e 0x9dc01f87191066 0x20a43dd8a2704fa)) (q (w 0x2453e814d00aa 0x113421e800c8013 0x53643a877080ab 0x81622184571215) (w 0x1dc212cc0cb0159 0x88c547425d9692 0xb6e32a88dc85ab 0xb6211dc23b04a5))) (q (q (w 0x18e08385bf00c6 0xa0e1418c5f07a1 0x2be217cc4610ba9 0x89c36d43638a5a) (w 0x2bb429987f68723 0x21ea1d6c21f0b76 0x89c5b043c38a66 0xf1e4c48526878b)) (q (w 0xaf2203c0210ef5 0x4465f440d81e6 0x111c0068013002e 0x10344f540118896) (w 0x103407789ea881b 0x268426281e0881b 0x29b2218c8790a5a 0x115c09544c5949a))))) (q (q (q (q (w 0x133e2f98d428257 0xe941cf8c071739 0x13de006894289b7 0x13e61e8879318bd) (w 0x28c04e81dd0119 0x77600981f0811b 0x7c62268d87087a 0x13da0eec01703b9)) (q (w 0x2ccc24d40138026 0x172c1ff81dc887b 0x11362d385f30926 0x110e221845703b9) (w 0x10fe21f845103b9 0xd3637b834d0ae1 0x17dc32188c703e1 0x115e4468ae488a3))) (q (q (w 0xd3c5c844938fb6 0x20ba27bc56d0ae2 0x2f5c2b6868303a2 0x1b1c3748b5b19b6) (w 0x1c043818b6f1116 0x12f430588990df6 0x1674296854919d2 0x140e25e8b3889f7)) (q (w 0x336a08dc5f90235 0x14261598c7f11f6 0x57451845258efe 0x1e5a0aec21f0a62) (w 0x27b44f98d99000e 0xbb4287800907a6 0xbbc6cc45579856 0x15ee22a8be08ac7)))) (q (q (q (w 0x12cc1d2847f1a61 0xbd22c0cb830972 0xfa240c0090902 0x160c1e9458f849e) (w 0x14c46c084c88b23 0x159450187be8b33 0x12643e285b50012 0x21e443b834507c2)) (q (w 0x1ef21a2c62f0c5a 0xdd43688bf106c6 0x15e41d884eb0f6e 0xf8458f8499075e) (w 0x1f0455980df0732 0x234427643638f66 0x1aa435286730daa 0xe401b800306c6))) (q (q (w 0x1efc00487c48007 0xd1408080030073 0x41ca830317b2 0x11a000c03901ca) (w 0xefc1948333133e 0x34c2001c2ed079e 0x11e1dd880105ca 0x1e3c30d82ef19ad)) (q (w 0x2df402343459786 0xd1617e8344808f 0x8dc51081030f79 0x267400487bf04ee) (w 0xd8e3db87c7083e 0x13ae3e3841f04b9 0x13b609b827d1715 0xfa22b2c6bd0c06)))))) (q (q (q (q (q (w 0x2e8c67883f1009e 0x1594201404f81ea 0x117c2f38863007e 0x2413e80f5009e) (w 0x1cd43e387b7083e 0x1edc27587c918de 0xfa1b1c3630e6a 0xb941b143e98206)) (q (w 0x100e47a875485cb 0x318c17044eb96a6 0x1b0435a863710ee 0x11745ec87c109d6) (w 0x243df803f0696 0x1ee43e38a4f0f72 0x1a3c5e342e185ca 0x2edc1eb845313ea))) (q (q (w 0x93c12889b313e6 0xb8439a827f19b2 0x1dc2127c03f0012 0x118455142e181f6) (w 0x3341708c7b0b3e 0x1efc3e084270176 0xd2c20182e18012 0xb943e3824f0f72)) (q (w 0x100e29689a8849f 0x1dc418fc31f175d 0x107c1d8803f04fe 0x1ee412787b70f8e) (w 0x167c63d44eb85ca 0x1dc423580fb12d2 0x1f0427580bf01a6 0x107c00487bf0696)))) (q (q (q (w 0x1ee412787b70f8e 0x457040fb85ca 0x18241ef88770d6a 0x32405c8c7b199e) (w 0x267422e8bd9173e 0x1f043d980fb0e6a 0xec400487bf0696 0x93c3db87c7083e)) (q (w 0xfa000c2e50f72 0xe641e140fb936e 0x13d44308688849f 0x130469883110b5a) (w 0x318440082ef008e 0x41b1861b0776 0x9743e342e58012 0x1f241b188e30822))) (q (q (w 0x8dc01f425d85ca 0xc46201871a85cb 0xd8e44187bd0dde 0xefc34480650621) (w 0x220c3de83d30656 0x2428187be8623 0x1ef41b1831105ba 0xe1c20887c71106)) (q (w 0x41ff8d310702 0x165c26a8bbc8623 0xf441eb858b06c7 0xfc13f828309f2) (w 0x13e41b18c5e8507 0xd8e1e8858b07ae 0xffe01f83c384ee 0x18440198be10d11))))) (q (q (q (w 0x2dc0638423066e 0x1ecc3578bd9173e 0x100e1b7845f0f82 0x5842d084bd0a0d) (w 0x8d412281d111ba 0xcdc313864101ae 0x8d613e8b9a82c3 0x58426ac01b0d12)) (q (w 0x243df87c10f66 0xb0c16481ed0e6a 0x1aa435086730c32 0x2e7c1ee84270846) (w 0x9f459d416197b2 0xefc3c78be113da 0x10544b444eb87a2 0x21e41d645658b3e))) (q (q (w 0x108c65986bd0d6e 0xeb62b287c10f66 0xb8431384d501ad 0x159405483ad066e) (w 0x117c3e087b302c2 0x1cd41b7858b0792 0xf441d783bf0806 0xf441de8d310f72)) (w 0x43e3831107fe 0x184ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76171514118690171530256424),(1,70126147137343281077485608),(2,20771155060631400615686471342157381638),(4,2040039),(5,163),(6,119860593524869),(8,1139534415615705294),(9,981900731069595794),(10,15504023733),(11,119860593524883),(12,876630),(14,153933305790469),(16,16979255381),(20,7674732831760427630725),(22,119687567112829833253822501),(26,15348082927576656674823),(28,11275124776),(29,10551960982613777399815),(30,123324010841229073163264048),(31,1474612),(35,9408807868623033270312),(37,563017030408970281),(39,8486502191233519386777),(42,1013431426018943109),(47,138546787311701),(48,19948751844240868136501252),(49,63776814450411633946804369),(53,138555177050236),(54,8560068465856640852101),(62,210564999929897),(63,87971199107205),(65,62870636581019528467644549),(70,515044717463179285298995593348),(71,557140121105158535093331165341),(75,138550612819992),(80,138555176222816),(86,8412152194057900466201),(87,96718751519599949393788994),(88,1139534965237276850),(89,14765695110),(94,1711436586065551445),(103,1445725305884565583),(106,125909182669013),(108,32040297675368920990933023),(110,14647012049144898576388),(111,15089828501747556081668),(116,1026906483659022389),(117,4685927890723740713001),(125,136901949571124),(127,1139537711398584407),(129,55617266225337084955893852),(130,124829523650771927402537022),(134,14429642884),(139,69825498357791),(140,631415919036265032420110344324),(141,1139547610023706843),(147,8052963448264860111174443603304473),(149,76472601794367327743131788),(151,224857241894961),(162,1148554259790733465),(163,4612172460519632625751),(164,140204444491957),(165,5679337158002905140103077129609241),(166,756674564775927848),(167,69827377725481),(168,139104932864213),(173,9298203974172413763780),(174,495452590638014509),(178,122060220711065),(182,572025877991596063),(186,810742502202318980),(187,8458787381582317729335089106812959),(188,1026915284316102788),(189,139649050722388),(193,32038674249289998237229062),(194,9298122839000980299817),(196,77077581330112742876848290),(200,8449505101601765081241),(202,1035923583082487942),(204,4686036001307275018281),(205,1819630179841818665),(207,911161349156650691078725697564),(208,1139528367697264668),(210,136903425990740),(211,846776247694729353),(212,70427603671345663134802062),(213,136345280520215),(216,1148544910921973935),(217,2924592),(219,118209849327769),(220,762601289780520574314646487046),(221,38085074311363110877102110),(222,7139717697535322614285582689419268),(223,487342838038736814490699823327676000280642),(225,77380587498728999716487330),(226,123709353992325),(227,101167217819798),(229,1062975421309026341),(230,102266259734690),(233,1139547610023682263),(235,1135044010865295384),(236,1031448572636569773),(237,105016045478050),(238,14631420108),(239,1026937269984337945),(240,229256563826724),(241,8412417927876459175964),(245,1148557008368713909),(247,1612464595372122159),(248,123709890871453),(250,1157565308813115616),(251,123323420671528301392224322),(252,124825649438156246720233486),(253,9298185950418524610601),(258,9335047913376740253780),(262,16040902799),(264,86321931665553),(265,1144051209918726168),(269,1783483730783207455),(270,21475205137),(272,1612345298024521769),(278,1265581320789745743),(279,118208037331089),(280,16912449632),(282,136901144289415),(285,103366241058963),(291,1333121018059104264),(292,1771072098453726347272),(293,4219246329085584953432720050028676),(294,8818579599613415014568),(295,68725987049549),(299,38387453520386983784161311),(300,8412152194060115058713),(302,9298280527665604337704),(305,548888),(313,125909182619853),(319,101715093651496),(320,56830176156968597781785874137180528665),(321,75263749797762188202901544),(324,15385134030717125541914),(325,572024230267830320),(327,1130507421997170850),(328,572017631654445087),(329,21475729489),(332,1040432680938971271),(333,1139514621251829917),(334,4686035992509906411545),(338,860291444757594268),(339,140204444524769),(346,4612122915425703157785),(347,1139547059999383758),(350,9798992004),(351,140754468642973),(352,12349513878),(357,16711983257),(360,1540300898059345987),(361,196821105041475),(362,1657393389731881001),(363,896305396087570564),(364,950348591616016516),(365,4237604392511168465614293986215336967884095532),(369,1459212463857246217),(370,1466420),(377,76170850062925117764567208),(378,1153061707776245979),(379,572025879401029680),(380,1540284404982276118),(381,9408979012004332454045),(386,1468220762757849094),(387,123707407409297),(394,9408884439714182652111),(395,1139528367697231896),(396,1139528367697362984),(397,1035945575865442438),(398,628943363761912096187147927702),(399,55617265860527372123127839),(400,2924585),(410,12839492374438441811996),(411,15053020595190753755202),(413,140204444491929),(415,9335083949869669720237),(417,210015244632123),(418,968391029147885608),(419,32946955232168386186657838),(420,77380587521265688409940052),(422,911231467296937210140686680105),(428,8412544059460740653206),(431,8449626711986783191181),(432,4787215711312213236697871265726632),(433,9187469457735716085928),(436,262470492258846274375257702404),(437,983009019209995691254937231378),(440,13209409044479287631951),(441,9408852910117939150934),(442,32039855012066195602448450),(445,1148557008301646014),(454,131406069620886),(456,53332622835729),(462,12147957910),(465,70126220901801577107701896),(468,1139537164662710374),(473,462804790350093481308189430282135533568004),(474,139104932896993),(481,1121517267789979816),(482,68726725246993),(483,63140865403073974915611321311773081646),(486,14094924830806597419078),(490,136349911261209),(498,1148555906038071348),(499,8265145763751085457574),(500,55617155306169767685750836),(502,896320791397974151),(505,1148538315932745878),(510,124826092304153396034289690),(512,9298167936577825177756),(515,139102582906910),(516,139104865665236),(517,125906229338245),(518,8523395679379461972100),(521,138552828133500),(526,479135186863234665203041524270774616113156),(536,229262469603429),(537,2515281263158786803703400460992540),(538,2515281262251981731506388558430236),(539,554660008236449403129098764424),(542,4685968444013859799102),(543,139103053717710),(545,139103053660317),(550,9408979025201760682172),(552,1148554809277939869),(555,210565000568933),(556,8265136760400524206236),(558,16711589911),(567,12986944727638283509791),(569,1540300897656692758),(570,1540281106178498585),(571,572025879065395231),(576,1153061709051338971),(582,123160269340877),(583,139653010940118),(584,140204712927451),(585,572025879065829470),(586,1117016417478811854),(595,1153061707776221399),(596,4612122919274463797284),(598,572025879401316414),(602,3763487110841554223108),(608,15436906723),(610,1044962122311270535),(611,391835709650182152),(614,1044962121102794887),(615,9408979025201693687970),(616,1153060609539670229),(617,9408979025199143231650),(619,1139527816062607517),(621,8302016733900568805522),(628,8523364150336061382788),(629,9187469457734642114600),(630,136899735003281),(631,3579091711206292111377),(632,87971199107218),(633,2535563671855190644014079054757892),(634,140202431144086),(635,7464194160325571712986632149139500),(636,990909028359381125),(637,38388006936221095813677142),(638,84122774044758),(640,15101239501),(641,563006585048891460),(643,15385134050510213914643),(644,69827377815583),(645,114362363994247),(652,1013431976714281105),(654,68726255484969),(655,954816453692547156),(656,9408960997608372469784),(657,1387164214124494889),(658,1026890542418288740),(659,63140865368411048762361011645593272364),(660,479138177808791629520348145696749822427164),(667,14021128846212858519629),(668,136903425425432),(673,92367500075048),(674,138554371571884),(681,7748194942240954539450896461873196),(682,4058770141607283441712),(683,75264081843683854621360281),(685,1013393487498608664),(686,75566055071188231870718099),(687,1144045712361316558),(688,963886874261626905),(689,70126184003809825900249221),(690,68725987065947),(693,495455339148984400),(701,139102516387973),(702,53332488470545),(703,1878068121400131634),(704,77379554481079563276517416),(711,103366442500148),(712,16846069956),(716,13578406980197492211757),(724,2515281262251981731508037960089628),(725,1139540462862303419),(728,126034243315472134490628102),(734,7637834838364650610821),(740,9445872513899338105005),(742,1139536064345972893),(743,1035911484024725557),(745,7748727289405614060789395989651518),(751,1135006072345428053),(752,123709689569486),(757,1153061709319626942),(769,11275468849),(770,454900949316927529),(771,103915929854108),(772,1787965337157812228),(773,1711437685778587740),(774,1769972931565568044),(775,1823994134176776196),(776,1842008532686258180),(778,16712007833),(779,2621631),(780,3547445),(782,97318457409577),(784,3481873),(785,15385575466496554344489),(786,1585336894333083677),(789,936862535100989575),(792,3449113),(794,3514649),(795,3547417),(796,130857387729111),(797,3383583),(798,3547423),(805,563006585048571940),(807,3547433),(808,14352044320389790793794),(809,1783483730447679532),(810,14021056788617746849869),(812,1842030525603495980),(813,1261055727171215367),(814,14942340130748496445506),(815,118211795525765),(816,2150190453584585897409895756611588),(817,314474552710833742515486244940),(825,3547457),(828,3252549),(831,68726725247017),(834,3318109),(836,756685010740740136),(837,17114325164),(838,14610298737421724516418),(839,138551150108828),(841,1878069770264682532),(843,1878069770600489028),(844,15369412777),(845,262470492332633250670230126598),(849,3449175),(851,3514711),(853,9408979012007419895970),(857,995412629462950021),(860,1031425481885720733),(862,53332622934064),(863,1008886589873487968),(866,3416421),(867,3449189),(868,3481957),(873,3449191),(874,3481959),(883,38387896242240905932324934),(884,3481969),(885,3407913),(887,959381083127947397),(888,4612176960270029594628),(889,1711493766777700477),(890,3726521555206640369705),(892,1139534415078375558),(894,572025879065829446),(901,136354073264332),(907,7342632901535245418628),(908,68726255165481),(911,887298197302730884),(921,1148557009174143191),(924,16913375373),(925,136349710737540),(941,136904567095465),(955,990909028090839205),(962,208915598770235),(966,122060220833990),(969,120960574595205),(970,1153061709319733421),(971,8560320691625969123460),(972,136904567333028),(974,572013784034779167),(976,633901773896604306773737439446),(977,567041223198826934165619024005),(978,1139536064413335652),(979,139103322169557),(981,17181909173),(986,121504424304681),(993,2150175605558518084890695901233196),(998,9408668237791386419350),(1005,1720444885033345118),(1012,8560018917463640047748),(1014,22541666271240),(1018,9408979013657022865618),(1020,21104030009140724628202379155176013868),(1022,136349240836228),(1024,140202162667727),(1040,77078319285482021759746270),(1047,1819524075560099884),(1053,1860056472005165118),(1058,29059178527),(1065,1612356293946564646),(1067,1860056472005361702),(1071,12618036870511105556559),(1073,104465954152598),(1074,1720444885033271343),(1076,136348636086288),(1077,1720444882952806462),(1079,3468379737509561810952),(1080,3579060201952221798408),(1082,69827377684511),(1083,3383639),(1084,3416445),(1085,563009333559525456),(1087,4612235513113774637133),(1088,70126220694607953212260484),(1090,1153061708313116883),(1092,1135044010664698060),(1093,3383679),(1095,572025878327517215),(1096,123709488226454),(1097,14295908485),(1098,16846069893),(1099,981902929958592674),(1101,1148557009912430812),(1103,1049456924771401865),(1105,3121473),(1106,1148557009912299708),(1107,139102919499972),(1108,4686036005155297280092),(1109,4686022490508124471376),(1111,3416405),(1112,128103306002456),(1113,1062975421309026473),(1114,1603389776487833701),(1115,127008962699430),(1116,3514721),(1117,2892097),(1118,572025879065509929),(1119,14765744341),(1120,626467786025530756280627101858),(1121,115465033918161135642271766),(1122,77078245408419438575181986),(1124,122060220317831),(1125,1013422626637553797),(1129,139102516822221),(1130,69826169782320),(1132,16711614633),(1134,262470492037476332793191841836),(1135,103366442524819),(1136,968383332164452484),(1137,14765711573),(1138,1153045214564942031),(1139,1720444883556876319),(1140,115465624213971494951698470),(1141,21476401200),(1142,139102516822173),(1143,3579091736498750930966),(1144,8191336271656999207062),(1145,3416373),(1146,14295867549),(1147,139100570427549),(1148,140200551743650),(1152,9297843613625530097688),(1153,495449291633590320),(1154,725163659088871452),(1155,563009332753801245),(1156,3383655),(1158,46525130010744942251767831227258888217),(1159,4686035992507154948113),(1160,123709488251087),(1161,101165136502823),(1163,572025879065509936),(1164,12349366422),(1167,136353871487108),(1168,1711437685778554909),(1169,572025878931496991),(1170,2621481),(1172,136901613223960),(1174,96718751519596099962241090),(1175,2621457),(1176,2629929),(1180,14295793811),(1181,684600476050317336),(1182,16712007861),(1183,131407076245695),(1184,3137879),(1186,175930383663135),(1187,3579091739247999762454),(1188,1148557009912447198),(1189,9445881522747927675086),(1190,16711590052),(1191,9298203974172413624516),(1192,1139514621721690274),(1193,3449129),(1198,12349513892),(1199,1148557008704381135),(1200,1139538264443338957),(1201,13134545706772720951337),(1204,563017030140936284),(1205,32040297760945562395926534),(1209,136347965464671),(1210,193520556679197),(1212,4685968442363652587568),(1213,53332622934078),(1214,563017030140936277),(1215,3375145),(1216,21475344425),(1218,68727664902206),(1219,68727664902192),(1220,208915598884909),(1221,756690509506453544),(1223,193520556818449),(1225,1603350193733673028),(1226,139102516387987),(1232,1878069771338817604),(1233,851279847053607069),(1234,176480005750876),(1238,9482747975546707083364),(1239,1932097572630618143),(1240,1333121018595975206),(1241,101167217918125),(1245,1720444882952634419),(1246,101165808427141),(1247,6789217068525882196125),(1248,175930383605791),(1251,1134975281656963095),(1253,175930383654953),(1254,222122824687722),(1255,9445746396615687774361),(1256,9408979014756534509774),(1257,15237839337041427152983),(1259,1153061709319880894),(1262,9371909852130196578344),(1263,137454121820307),(1264,1612349146651058246),(1265,3506217),(1266,2891817),(1267,1612345298226176079),(1270,950348592085876873),(1272,21475172369),(1274,9298019301845659697308),(1275,963856092365504565),(1277,9445872513899338244253),(1280,1144030862040801305),(1282,9445881522747927412910),(1283,1771072099553237975048),(1284,1008859098927800343),(1285,1720444884832018526),(1286,2150128559605231334346751075393563),(1287,4685936921015491280927),(1288,959381083127873669),(1290,117657945956485),(1291,631419243840446821342454792354),(1293,14430027923),(1294,136354207555668),(1295,954810955395702807),(1296,16711983288),(1302,4686036001307274641446),(1304,4058770141607484588068),(1306,1153060607928934560),(1307,9445746396066401747101),(1308,208915598884965),(1309,572017632325476383),(1314,108206535583841319622860898),(1317,1035944471051493460),(1320,1148541614467629206),(1321,8707854109071897763973),(1323,139650326241430),(1324,1711436586065502237),(1327,1153061709118161007),(1330,99517547618454),(1331,572017632124321840),(1332,572013783833624624),(1333,1612349146651205670),(1336,4612240021110173220910),(1337,118209849376915),(1338,115465624470698665555320926),(1339,1657394489109307440),(1340,4686035992510107738141),(1343,101167016493119),(1344,9408668239440653861014),(1345,8117414159882596360325),(1347,2535605765745977991584529250631724),(1348,208915733127260),(1351,1657393389731881008),(1352,4685936921015491215398),(1354,563005484933038128),(1355,572025877991653407),(1356,1153061709118423103),(1357,1787975785739886598),(1360,2039977),(1361,563017030140936221),(1362,1012738318503066872746860396548),(1363,115460348701902382260281454),(1364,1153061709319749822),(1365,1121522207001321502),(1367,21475205161),(1368,1720444883154198590),(1369,15053020599039849799746),(1370,1657385142790660173),(1372,1585320401255964703),(1375,1585336894333083733),(1376,1022608294704956338390071697430),(1377,202326179184688),(1378,3547184),(1379,139102919499986),(1383,16644038719),(1384,1823994134915129350),(1385,202317388062737),(1387,1612358492500041798),(1388,13208985767694482530405),(1389,193520556802125),(1390,4058720597063177470000),(1393,1013431975707672733),(1397,1878069770869022805),(1398,208915598639163),(1399,140754468741333),(1400,262472305868950137102397882384),(1402,378344154771636230),(1407,1603340847884836932),(1408,981899629007347752),(1409,210015244607582),(1410,1062975420302393508),(1413,21475876923),(1414,108312969494662),(1415,21475319839),(1416,77078319285482020820205758),(1417,10920927381589449711621),(1419,120960709206212),(1420,1720444883556851799),(1421,175925082054687),(1426,14899929223),(1430,14430126215),(1431,3547198),(1432,69827176415294),(1434,1139547059999326365),(1435,3984960646213588557860),(1436,563005485335937092),(1437,66498779220531407024619652),(1438,108207052178234428816678950),(1442,119996218156275477900419097),(1443,572025878663118940),(1446,1148557009912430780),(1447,1657393389127729200),(1448,1585335794821480533),(1450,37782953658532082238308398),(1451,1148557009911980194),(1452,1333088032106160145),(1453,108210888628097960200814670),(1454,14430150789),(1457,8389361709),(1459,127008492937366),(1461,127557309087877),(1463,1612345298024800335),(1467,7895778477331723239465),(1468,1585320400517718047),(1469,1031441426616230041),(1470,140202431144134),(1471,1044962121035686024),(1472,1842008535035224070),(1473,1153045214095073440),(1474,4686036004056188289104),(1476,139104932864184),(1478,140204444491960),(1480,33551491928950896100589612),(1481,139103322153156),(1482,1031448573777354916),(1483,140204713124072),(1484,1711563579859968068),(1485,101167016386695),(1487,3579091739247999860758),(1488,1148557008503054549),(1489,122060220809369),(1490,563003286044246099),(1491,828750302635237509),(1493,1657384043010195473),(1495,3579082729299630088214),(1496,1720444883556876350),(1497,1720444883556900895),(1498,495449291499372592),(1500,140204713123993),(1501,4612122919274464075798),(1505,118211795796118),(1509,17181909221),(1512,125908847075538),(1514,118211795796103),(1515,1603340847884836900),(1518,9335174024058354057312),(1520,14765695109),(1522,1013430876867518624),(1524,1031438677165801605),(1525,1603336997177827369),(1526,70126147096801536703266948),(1528,15369674962),(1530,9335178530960543547549),(1531,16711491737),(1532,981897982155882520),(1534,118211594543254),(1535,1148557009912316094),(1538,175926021529617),(1539,123709689569415),(1544,130307430326444),(1545,4058770140507771895876),(1546,9445881522748464136354),(1547,9445881521098660233422),(1550,139102651064525),(1551,139102651064477),(1552,572013784034836511),(1553,15369732309),(1554,968373436022988947),(1557,15369674899),(1559,12618036868861837647879),(1560,936857587298803845),(1562,138554371571901),(1563,202317522141225),(1564,127008022667411),(1565,4685968444013859700798),(1569,1585320401323089951),(1570,125908847091925),(1571,97867676172351),(1572,89467521215953768823463944),(1578,1013411081765462166),(1579,175933807181974),(1580,140204713124024),(1583,116010826244260),(1584,15369691349),(1585,1540282755445891091),(1591,17181909145),(1593,202317522370605),(1594,193520556744781),(1595,139104932864153),(1596,8707894651364685815941),(1597,262474421489161483201370275844),(1599,21475876895),(1601,1616862093402497118),(1602,3579082729299630088217),(1603,10920936384940078211079),(1604,1837514832556367876),(1606,139654017458353),(1608,17047683135),(1609,1603336999258398788),(1612,139652338819167),(1614,756674562896601128),(1615,1144006670838833192),(1616,127008694296791),(1617,127008023134361),(1618,115465033918161135172050969),(1620,2576128491667288936085707345477676),(1623,1148541614467727558),(1625,193520556818509),(1627,12876304794493026664514),(1630,1044958823038181538),(1632,14899929235),(1633,1153060608667254963),(1635,116558701961241),(1637,8781690632659889864870),(1638,122060220833945),(1642,9408965508355497230498),(1645,1720444885033345086),(1647,4686036001307274756144),(1650,3689691126247949647876),(1651,7821991513130841833513),(1652,197370861035621),(1659,1711436585126027349),(1661,1720444883556818975),(1662,25502392427),(1664,33249260523574189116170278),(1666,139100368904345),(1667,99516943638678),(1670,1720444882952634415),(1672,119688268305299409180672066),(1678,58654720855398045476014700823958511639),(1679,1013422629388877957),(1680,12148048025),(1685,96723474534678689472651281),(1686,1143997876692230197),(1687,233653603762224),(1691,1008905282778824789),(1693,98966516727893),(1694,1026904284635766837),(1696,60479649857553),(1697,9445881522747390787746),(1700,1932095923027591238),(1702,1657381293090275375),(1703,1143983580423331863),(1705,12416524340),(1708,756674562762661928),(1713,837766848812695697),(1717,1117016417478754461),(1718,136349912072277),(1721,1117016417277452433),(1723,136345952182359),(1724,563005484933038097),(1726,1715941285405974590),(1729,2535563671855448907461402672087084),(1730,463924093772226582),(1732,202317387915312),(1734,1148554259522642124),(1735,119860459266183),(1736,136349643087925),(1740,8560325195776425787526),(1741,193520556802065),(1742,1117016417277452494),(1747,1139547060267884750),(1749,136347965464629),(1751,139654620520501),(1755,136349710696585),(1765,9445881522746383761570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af425481d10435 0x2ebc0738a9b12f6 0x1dc4054c41f0762 0x35e22f87c10f66) (w 0x39e15a8929063d 0x107c06b803f0ee2 0x1f1c00087b70762 0x39a000c25d0f72)) (q (w 0x35e01f83b1083e 0xb2c3de82370205 0x1efc13f82830822 0x35c3db803f0012) (w 0x251c181800481cf 0x10441e1400588d6 0x39c39a845d000a 0x1ecc01f80d70f6e))) (q (q (w 0x1ef2002c0090f7e 0xf5c37982dd1732 0x1a8436288790eee 0x10442118c7b07c2) (w 0x90400487bf0f82 0x35e06380b70aca 0x38c06b8ba51909 0x1f0423580a90f6e)) (q (w 0x9342f840d78f66 0xb0c2c1858b0552 0x9f416e866b07a6 0x1ef425e8b390862) (w 0x1cd408b87c90596 0x1405487b701ae 0x243df877108d6 0x13aa073c7b30f82)))) (q (q (q (w 0x35c39a80e70822 0x11ac00280a90f6e 0x163e087b30ee2 0x7bc381821f0a4d) (w 0x19ac36886c90592 0x2a6296843115fe 0x9743dc80010009 0x9f402740018f8e)) (q (w 0x1efc23b8770800b 0x35e0b1803e809f 0xfa073c251007d 0x9dc01f410390c6) (w 0x58e129803e82c3 0xfa0e8c255007d 0x69c01f416982d2 0x8de13a803e834f))) (q (q (w 0xfa11cc239007d 0x5ac01f424d852e 0x5be0b7803e82d7 0xa1a0b9c173007d) (w 0x9040ba42518482 0x94e150803e82eb 0xfa12ac29f007d 0x268c01f427591ee)) (q (w 0xa0e4a6803e84ef 0xfa143c9b3007d 0x254401f429793ea 0xa8652b803e853f) (w 0xfa170ca81007d 0x2d5c01f4311937e 0xeb635c803e863f 0xfa1e1cc25007d))))) (q (q (q (q (w 0x9045f6435986b2 0xffe34c803e87c3 0xfa201c95d007d 0x102c01f445d94ca) (w 0x12a612086068817 0xfa26acd05007d 0x90469b44eb9a0e 0x15e61208d3a8a4f)) (q (w 0xfa26bc4d7007d 0x70c01f4145828a 0xa9612082a48387 0xfa2cdcc79007d) (w 0x1eac01f44d389a6 0x3fe12080fe8b5f 0xfa2dac5cd007d 0x7ac01f45bf91be))) (q (q (w 0x5260a4803e83d7 0xfa2e0c2410bbd 0x9041af42c18582 0xd86120836086bf) (w 0xfa0c8c191007d 0x5401f433f867e 0x71e0e3803e802b 0xfa179c24105e5)) (q (w 0x348401f45c798be 0x175649e803e8b9b 0xfa04bc097007d 0x8ec01f439d873a) (w 0x90612087968477 0xfa27cc4f9007d 0x1b4440403f86c6 0x1b60c6823f0312)))) (q (q (q (w 0x62640980091019 0xd8e25e854916b5 0x175e220845303b9 0x2dfa2ecc673015d) (w 0x17ba2eec0790a1a 0x23920fac5f103ea 0x2fe43a684870f6a 0x1cd4240850102a2)) (q (w 0x17dc5e587431542 0x1cd438c81488bbf 0x17dc5e587431542 0x274412f88908bc7) (w 0x2e2418b85e586f6 0x242ef85e300d6 0xd542d845df8e96 0x254c4b18bd7190e))) (q (q (w 0xb1c335866d0d8a 0x56406581890446 0x2f5a1aacaa10632 0x226c111852b0366) (w 0x774254844b0752 0x2aa450285eb089a 0x1e940ac83550552 0x242d785e50632)) (q (w 0x2a842fb84811796 0x101c3bc41b39712 0x624010881c86ab 0x1ac0a881b2880f) (w 0x369c35541b38bbe 0x145a2f1c7330ab2 0xcac04f82f11ac6 0x23e409f806f010a)))))) (q (q (q (q (q (w 0xbec0868cbd0572 0xe7c5c183891122 0x82c2f189d1041a 0x2c204837b0e66) (w 0x21642fa8aef0bea 0x1bbc3fe41b38366 0xcac09f82b980ca 0x77425b85e90712)) (q (w 0x2c61584db0b06 0x308c2248d8d01aa 0x16cc44482ed17e2 0x1ca217dc5010366) (w 0x5bc2cd80530496 0x54c34981a316b2 0x19ac33684df12a6 0x19fc11189250a56))) (q (q (w 0x144c3e282fb0956 0x11242c384db129e 0x2fc461588890822 0x2c06a82ed1846) (w 0x14040d985b30bbe 0x6a42e388928497 0xc2c19980c30a2e 0x23437780290056)) (q (w 0x24943e24029813a 0x211c45a832a8057 0x20f401485dd0716 0x24bc39440298ed2) (w 0x19cc363802b0052 0x12542dd87070e02 0x14b428084b10822 0x19ac4974029907a)))) (q (q (q (w 0x2ac62b41a98862 0xef420782ef0ffa 0x13340c6806d0b5a 0x143424a870b0666) (w 0x10c4335802b0bba 0x1b641e85011b1a 0x140424a88bf0e15 0x10b420d80a885f7)) (q (w 0x2bfc36487030b76 0x22141e940a98a5a 0xf5c19584ab0712 0xbec1b780a905ba) (w 0xa409f806d108e 0x1fec42685df0016 0x92c41e85011b1a 0x19aa014c1b30ed2))) (q (q (w 0x20f403c802b0862 0x6a60d4872880db 0x6a2036c83d00da 0x20f403680290756) (w 0x6a2014c1b30496 0x14046c684490a32 0x6cc125883d0052 0xcac03282bc8053)) (q (w 0x1b644283890dde 0x11241cf813f096d 0x12040ee848711ca 0x1d520d4c5f70a02) (w 0x1ecc3df87bd0152 0x30c0f140a98f82 0x1b2054c2dd0152 0x6a405483d3077e))))) (q (q (q (q (w 0xe7c47284490b5e 0x12040ee836f090e 0xa400485f71542 0x6cc2ef85010496) (w 0x1b61cf85e08053 0x16cc06581fb0f6d 0xa42ef8aa10292 0x19ac01540a98366)) (q (w 0xf2c4d0402b8152 0xa4409802b0cfe 0x1f140d9883d0a5a 0x9340b1402b8152) (w 0x101408e41a98472 0x28dc6ce84b8823b 0x2c120d9cb831ad6 0x5cc01883d30e72))) (q (q (w 0x13a20fdc9390ffa 0x17c2125c30f1862 0xfc42ac8ccb04ce 0x93618783eb0b06) (w 0x200217dc423049d 0x8dc08143eb8776 0x21dc31881268207 0x66c093c6690cda)) (q (w 0x105c234865d0d1a 0x196c5684405884a 0x8b41618aaf105e 0x2492116c405019e) (w 0x216a093c7fb024e 0x21643c388470a12 0xeec48881dc880b 0x103e47184450872)))) (q (q (q (w 0x106e21d844b112d 0x31c3048cb30d19 0x17e010805e8873 0xe7218ec5870639) (w 0x4f45d3444b81ea 0x19c0798106890f 0x1c0138d988973 0x143c00482410f32)) (q (w 0x27da120c80705da 0x5ac27044cd88aa 0x11dc41344e98a26 0x88c23b45018ef6) (w 0x2e343bd882708ef 0x207463b882504fa 0x208c55087b90012 0xaa46be85b68b8f))) (q (q (w 0x33a4535817d04de 0x16de29685490b3a 0x208a22bc45719b5 0x28ec3dc45dd97ee) (w 0x2440e85490bba 0x17862e388191046 0x20942f08bb9104d 0x2e4442945e19046)) (q (w 0x179e330859f0bc7 0x16cc0c28a211035 0x208c2ee87b90bc2 0xb0420584fc8bdb) (w 0x17be17283e889fb 0xfc20884fd1036 0x208c2ee8009103a 0x242f7881c807f))))))) (q (q (q (q (q (q (w 0x17b401f8807083e 0x171c40c85e11046 0x206c1658822807f 0x1dec411827d007e) (w 0x13f662c8826807f 0xc22e3c5c50a89 0xc60b884df03d2 0x21640b8c88f0f0d)) (q (w 0x36ac41841e98822 0x208c42d81e90df2 0x161c0188cd51846 0xe24186838705ae) (w 0xbb419583330a1e 0x160c1dd8c2b13da 0x171c0b141e98016 0xc40f481730b36))) (q (q (w 0xce418682d71846 0x27b419585870b16 0x5ce1768c2b0016 0x5cc18d850b0321) (w 0xcac19985050776 0x30ac00589ed05da 0x5d40ec84368323 0x11141b3810709be)) (q (w 0x12402687a308a6 0xccc28283bb0636 0x2c4f682ed0656 0x5cc009819106be) (w 0x2dec2c38c2b077a 0x216445e885a8093 0xaa447c88470f8a 0x14ec18d804d04e2)))) (q (q (q (w 0x64402483610a7e 0x5cc009831b0a16 0xccc195850f0a0a 0x161c2c582ed16f6) (w 0x2c4f683bb077a 0xd6c22d40499856 0xef402484db1846 0x15120b9c00b1856)) (q (w 0x2e54459816706ba 0x59e024858705da 0x6464f886930cd5 0x208442d41d98f8a) (w 0x54c26f852b170a 0x1ca4179884703b2 0xe0c1d0837f0702 0x155c208801310b2))) (q (q (w 0xbb40b983d711ea 0x136c1c985870b06 0x30ac1de800b0092 0x320b3c1670776) (w 0x8546a6400d86fe 0xd741bf801282e7 0xbb428988b3065e 0x2c4f683bd0b0e)) (q (w 0x320ecc0491856 0x161c19783e112c2 0x7a621f83d6801b 0x6740be80f100a1) (w 0x8944f8866d12a6 0x11a456e405185b2 0x335442d419d8a92 0x144018819d042b))))) (q (q (q (q (w 0x20c44238729044a 0x54c1dd803f0f8a 0xf5c208858709be 0x8940ce40518b06) (w 0x1f1441888470e52 0x2ecc3c342d7807e 0x34ac42d42d99116 0x1bb4371867305b2)) (q (w 0x211c39482250ae2 0x14429587c51062 0xe0c1c283a10702 0x143c282832303d2) (w 0x160c1768167001a 0x12426d839313da 0x76461583bd0016 0xcfc16b8214801b))) (q (q (w 0x67442d40518822 0xe4c02886010bd2 0x211c418803f0822 0x14143e28729044a) (w 0xe841bf8381065e 0xd6c2ab80130706 0x136c0ec800d1846 0xef41dd89ed0092)) (q (w 0xbb400585830b0e 0x18ac0ee400d9856 0xbb406a8445180e 0x30ac15e806717a2) (w 0x18aa024c00d1126 0x345f840518742 0xefc1de8012801b 0x13602683ec82cf)))) (q (q (q (w 0x1c1445c8c430f0d 0x35dc41141d98b76 0x146032805083d3 0x85643b888b1185) (w 0x1a4022825104d9 0x161c5f842518086 0x14ac0e5819085af 0x1f1415c867f0e52)) (q (w 0x253c1938513064a 0x1044229845510b2 0x64661582d705da 0xf3c059858b04a1) (w 0x64600682ed0322 0xbb42748c35034d 0xaa452f885a834f 0xe6c2be819d176a))) (q (q (w 0x211c15c82230e52 0x141419383250f8a 0x20c44a78601034e 0x112422a858b0b0e) (w 0x2fc42c888f50822 0x31844118c2b07ae 0xf540c8c2ed0322 0x1f120cec00d0e96)) (q (w 0x4946cd41a787fe 0x19c431088b90136 0x24bc1cd82230cde 0x196c4ba841c8137) (w 0x19c431888b90182 0x1ff405389250cda 0x26c394806f00ca 0x21343fd83c9034e)))))) (q (q (q (q (q (w 0x1d2c0c8876900a6 0x208a04dc19d001a 0x26e04d80a798c2 0x11413882a9122d) (w 0x30c0b140458086 0xaf2060c4df186a 0x8940608027008a 0x211c3e282b90e52)) (q (w 0x253c2828513064a 0x216442d858b0b0e 0x9cc5c9802917e2 0x1da4006874b05da) (w 0x20c406a806d0322 0x30c3a540458136 0x112060c00d0137 0x56a022c2ed1272))) (q (q (w 0x49642384bf0a0a 0x111c24a830d03f5 0xbb406a806d0656 0x35dc35e415b808a) (w 0x30d40b141918822 0x17140b1419d86ce 0x13a45ca8589033a 0x1e1a0cec2ed02d6)) (q (w 0x152445441a79842 0x117c35e41cb88d2 0x1f14111819083f7 0x29c0ad819d1062) (w 0x11241ea40a79846 0x343a588311846 0x304053415b814e 0x159410b8a868183)))) (q (q (q (w 0x2d8c6bb86bd12d2 0x2164127884d0ff6 0xdbc1f5882302b6 0x104406087690bae) (w 0x64632d8b808183 0xcba0cec4750501 0x211c0e588230612 0x114176894f097e)) (q (w 0x216c208885902b6 0x11622985d70182 0x30402285050809 0x4944b987da808b) (w 0x1da449086fb1116 0xbb4060885b008a 0x7da022c85902b6 0x11461140c18322))) (q (q (w 0x24244f083da808b 0x119c2a582ff10ee 0x22e400e81bc824b 0x31c63d415b8c6a) (w 0x1a9c617815a837b 0x11422a8c2282b7 0x343a580a707aa 0x11a42a48214808b)) (q (w 0x1eec00087c4814f 0x3ee06180fa849f 0x1ad415480a701b6 0x9462a4849b087a) (w 0x1f22139c61717fd 0x1dc43e2827318fe 0xa06339892e84e7 0x11c15ccac7112d))))) (q (q (q (q (w 0x11e1dd88d30f1e 0x11c45078bf10f79 0x1eec1a280470f92 0xeec00487bf081e) (w 0x1eea023c7710f8a 0x1f14023825d081e 0x97603684ae808f 0x46e3e285f90236)) (q (w 0x12bc28485f70f91 0x1f1c00487bf0756 0x17dc17a825c85af 0xb5c3018a970f92) (w 0x1ee4004811b0f8e 0x46e3b887c5008e 0x1f24014833b0f89 0x1f1c02387b910ea))) (q (q (w 0x46e3b8811b088e 0x1dc413988bb1885 0x350c20880470f72 0x1eec00085f30f1e) (w 0x24b216bc7c50236 0x19a435a849f072a 0x36c15480fa85b3 0xb6444582150bb6)) (q (w 0x15241288425082e 0x243df87b30f82 0x3ee3e280470f72 0x9f44e9866904e5) (w 0x44ee80fb0e6a 0x1ee43e280090f7e 0x1f2408d87bb008e 0x32742da40fb85ae)))) (q (q (q (w 0x1d5422a84cf0f92 0x46c3dd800101f6 0xf3a10ac7c50f1e 0x143c17685d507c2) (w 0x1d5422a857b042a 0x46c3dd800101f6 0x30c3aa40fb8f8a 0x8562f9848e8237)) (q (w 0x134439a84550235 0x11c10a87c518de 0x46e24b87c501f6 0x125c08d831f091d) (w 0x1f1407d80470f1e 0x46c0a887ba8237 0x31bc3e2411b8f8a 0x1f1400087bb0152))) (q (q (w 0x5343e442158236 0x1f1c02387b9042a 0x2f2c3e240478236 0x143c0014047808e) (w 0x1eec02384a3094a 0x3ec3e2811b0002 0x17dc24987c88007 0x117c00087bb008e)) (q (w 0x1efc08d87c701f6 0x1ef2023c7c50012 0x1752001c0470006 0x180c4a240478a1e) (w 0x1dc207dc13b0ee2 0x536445811b91ce 0x87c12281d50ad9 0x106020818283ab)))))))) (q (q (q (q (q (q (q (w 0x856001898b0f6d 0x1bb2139c2b11a19 0x15ba16bc543165e 0x89c02742d9842e) (w 0x13e00485190e36 0xe32179ca7900bd 0xa743b842f584be 0x32c2ea429d8f92)) (q (w 0x1f1428782cb0e6a 0x1f12186c0030f6e 0x1a2450d83250c2a 0x4e407a807f020e) (w 0x16ea03fc1390972 0x2ee4000431b883e 0x1fc3dd87c5193e 0xc8c13f81b68647))) (q (q (w 0x30845dc87c884ff 0x2400087bf0c06 0x9fc09b87710f8a 0xaa03fc07f0f76) (w 0x24fa015c07f061a 0x45ff89490706 0xac3dd87c50012 0x1b04140871a80ff)) (q (w 0x117c244849f1602 0xac3dd839300fe 0x1c6c44f808280ff 0xe6c11f825b0d12) (w 0xf9c2b5858d165a 0x151c10682070402 0x226c60a820b0a56 0x113422182a30536)))) (q (q (q (w 0x1fc3c7845f0916 0x2426085f30b2a 0x45cb85a7061a 0x252a03fc02b0f76) (w 0x1fc5ff894905ea 0x2400085f30b2a 0xae3e2802b0f76 0x6fc24d85d90db1)) (q (w 0x1fe25e854918ea 0x11b455a859911b9 0x1ba40f7834308c6 0x19cc484888b0236) (w 0x1f0436086b50d76 0xc343de84bd0f66 0xb6446e40838a92 0x127a08dc46d0932))) (q (q (w 0xd0c08d82730f86 0x1b5437187110b32 0x31d40df807f1212 0x1f043628083157e) (w 0x12f400187b70f66 0x1fe2a4830d0f7a 0x1fc35b86d1037d 0x243df84bd0a92)) (q (w 0x1ef43d987c10f8a 0xac3e483d9061a 0xe203fc0030f6e 0xc343de845f0cc6) (w 0xb5c27b411b87b2 0x1f143d980090f7e 0x10a408d85190c06 0x182c4c48cf70f0a))))) (q (q (q (q (w 0x1fc3dd80030f6e 0x167418687bd0a5a 0x13a08dc02b0f92 0x243df87db08be) (w 0x46c37d888b0f8a 0x1f243e3807f0f76 0x13ec01c404f8056 0x1f043e3804f0822)) (q (w 0x1f241ec830d0f7a 0x117c0a640398056 0x1b407d84af0cd2 0x17e40e987bf0b02) (w 0x113c01587c90012 0x1f1403f87bb0072 0x1adc36280828057 0xec4054829c8073))) (q (q (w 0x1ee402f830d0f8a 0x3f400187b70056 0x1fe249805e809f 0x4e422887c91ab2) (w 0x243df804f0e6a 0x1ee418687bd0f8a 0x93c00187b70056 0xae001802b0632)) (q (w 0x1c6c39a827d060d 0x1c1c339892f018a 0x14b43e2824f0b76 0x1ef4010805f0856) (w 0x1d5400187b7061a 0x16dc3e4404f8056 0x3d413e87c7090a 0xc343de8c77000a)))) (q (q (q (w 0x243df804f0f72 0x133a002c02b042a 0x17cc253894b08b2 0x117c23887c90012) (w 0x1ee401580030f1e 0x143dd8001009e 0xc7c3e4404f8ee2 0x1e3c24d80d10072)) (q (w 0x108400080090f7e 0xac3aa80030f6e 0x600287bb009e 0x1f12001c30f02c9) (w 0x124412e40018002 0x42002c4850bea 0x11fc38540118876 0x331c2bc873c8057))) (q (q (w 0xf5c38f839c8073 0x172a027c5cd0f26 0x20e2d38a050952 0x7c29786111911) (w 0x2b5a00fc4cb0992 0x3cc46440fb9906 0x31c307819a8237 0x242444588e8829b)) (q (w 0x23c1f841658a92 0x2f62cf80bc811f 0x66e40b8021104d 0x5320dfc30f195d) (w 0x536339864f190e 0x2440e8b7709f9 0x176437642018002 0x82e1118c371206)))))) (q (q (q (q (q (w 0x5fc46e84630d79 0x206c0758d0102ba 0xe641ca80cb0482 0x88c3f3881f176a) (w 0x152401f873f0002 0x3ea106c009103a 0x237434083f9060a 0x34040ae81810c1a)) (q (w 0xe641ca82411036 0x299c48182ad0562 0x406585490446 0x2440e803f0e7e) (w 0x206a10ac81f0fce 0xd4c36289630482 0x126461b820b0dca 0x207c10680cb042a))) (q (q (w 0xfc39f80010fce 0x82e004881d0a92 0x17cc01f84cd09a1 0x5841058827100e) (w 0x8040b080cb0402 0x1cfa100c03f0e7e 0x201a105c03f0196 0x80440c820b02a2)) (q (w 0x20642fc85ae8417 0x806550820b0402 0x11720b5c16b0001 0x3cc3fe420b81ea) (w 0x8e414a40ef81de 0x8562c2858e841b 0x211cc51f1011 0x14e440942418eb6)))) (q (q (q (w 0x96e1728298849f 0x9fe55087190001 0x1a32140c4270b75 0x8dc1704295822a) (w 0x307415c429981ea 0x2440e429b8776 0x9d613a8788853b 0x9d415cc1610f0d)) (q (w 0x1e9c062877884eb 0x9d63c482750ea2 0xb5e1ec8a210159 0xb5c16ccaa10001) (w 0x9d43be82b90f0e 0x4116825084eb 0x1df43a88c9911b2 0x2e243c084d70f16))) (q (q (w 0x1e1c004816109a6 0x1e0c13a877b06aa 0x9463b787890eea 0x9d6244848b03b9) (w 0x812095c33d0255 0x5c009420588aa 0x5e24283728027 0x96a15cc5f70901)) (q (w 0x245ee425b846e 0x936245824c85af 0x103215ac2b500bd 0x2458842e18016) (w 0xc160048c9085eb 0x2312183c00b1181 0xb341b441c98392 0xb361668374861b))))) (q (q (q (q (w 0x51a0fac00903e9 0x4dc0314147882a 0xc661cd839080c7 0x95a191c52f0699) (w 0x24643e642578a92 0x852193c2e5064b 0x8562c28287051e 0x2142c2850001)) (q (w 0x35c000422b8456 0xa3e288800081af 0x2195c5150001 0x9ec000432f8a1a) (w 0x8a6114800084f7 0x203ac0750001 0x1ec000407980f2 0x1c6038800080f7))) (q (q (w 0x2034c0690001 0x9e4000416982d2 0xcf66a9800084f3 0x20c3c1870001) (w 0x634000418f831e 0x62e0c58000831b 0x20d7c1af0001 0x6d400041ad835a)) (q (w 0x6560cb81948003 0x5d20bcc19702f1 0x65c28b4175832e 0x13740f28174832f) (w 0xa142cb417589b2 0xb9411b858e836b 0x1aa438a8ca4867f 0x213400488428687)))) (q (q (q (w 0x1c4c36b83cc868b 0xce43d488f0869b 0x3d408543418682 0x11ba1aac27900f6) (w 0x1c2b1435b872a 0xae241802a800f 0x9b415485890ba5 0x63456080db04de)) (q (w 0xaf21aec88b10ee 0x157c1c184c516d6 0xc3c31c8505097e 0xd863598be086bf) (w 0xd845be84410231 0x3b415e411987d6 0xaec0ca436181e2 0x30e411f8a7304d6))) (q (q (w 0x1cc03d8067057a 0x6d21b3c0f50216 0x9f41b341b5851e 0x20221b9c83106d3) (w 0x13421bac0cb18c2 0xdfe05085f308aa 0xe0e36883931489 0x162c1df82350579)) (q (w 0x1a3c0ca8268846b 0xb9419f8b9b052e 0x63c27f4297846e 0x1d40a143858626) (w 0xe8a03ac10b0212 0x13da1c6c32f061e 0x19fc3c2859f02ae 0x88c2968a3903c2))))))) (q (q (q (q (q (q (w 0x19bc374866b10f2 0x5f459e4157924a 0x222c53a8aa708be 0x1c8a1c8c5491212) (w 0x2ec21cec2b3180a 0x742082c88b020a 0x2f5415e43a382d2 0x197c14143bf8e2e)) (q (w 0x5d62c3817487ab 0x6521edc2370541 0x29cc101c26b0406 0x9b2135c23f01ee) (w 0x1afc076823f0406 0x9f4004806700e6 0x9bc0c381cc80cf 0x80e3e688f9047a))) (q (q (w 0x2cda11ec32b0c29 0xbc0f082690706 0xa1c07388f902a6 0x20cc38c852d05ca) (w 0x20ac25e879b18b2 0xbf4508402f8012 0x1fc50783931012 0x152423d82b312f2)) (q (w 0x1afc3be802f106a 0x2441580f101da 0x1854111850f1052 0x8f4033810b047a) (w 0x5ac201402f84fa 0xf7c1bb83dc80cf 0x5ae017883080ff 0x6be13481db035d)))) (q (q (q (w 0x143c1768175079d 0xbc471881883c3 0x9be2348c2e805f 0xb021c1c0d703a1) (w 0x3e40e340ed81da 0xe0a0e3c33d0316 0x206212ac33d04aa 0x4bc19b438382d6)) (q (w 0xc04273412f8592 0xf3e2998b908603 0x1d82033c33d00cd 0xe545bc43dd81a2) (w 0xb0c155812e87bf 0x1ec13c810e825f 0xb7c64942ab8272 0x362416d857085bf))) (q (q (w 0x14cc2dd42db99ee 0xf8668880bd0d1a 0x6b21f3c139021d 0xc020edc26703b6) (w 0x1bc42b98ce50a96 0x2f42dd85b90a66 0x99e43c841f0d2e 0x652180c3830e81)) (q (w 0x1342f88271040e 0x14144b0404d8b16 0x2ae44864195897e 0x13da103cc7507be) (w 0x2a0c0b142718832 0x7fe0ff861c8707 0x23e24284f5011d 0x77204ec1ff0139))))) (q (q (q (q (w 0x92c1708b7d05d6 0x12da0ffc30f049a 0x124451a806d002e 0x16430440178bea) (w 0x2e8c02683f085c3 0x108c56d404d81ea 0x65c0378be887db 0x106c5b5895f027e)) (q (w 0x140368011089e 0xaf41ec8491002e 0x462428cc1164a 0xe64559896b1549) (w 0x3d40814017872a 0x9d414d878c8207 0x305a09fc00b183a 0x129c0ee82e70b22))) (q (q (w 0x28e40dc429b87d6 0x46447a88968373 0x38421c41198016 0x1d2a070c101016e) (w 0x1cc21ffc27b04f2 0xd546c8440381ea 0x4fc42d440585b2 0x101460f8812881b)) (q (w 0x36ac206440585b2 0x10143b484211026 0x20c2a082a4880b 0x133c45285f304ea) (w 0x20e00580091136 0x2f0a152c2d90809 0x45c42d8119123e 0x204c3b48be10f0e)))) (q (q (q (w 0x104442c841f084e 0xa3c2c94119854a 0x46616c8118851f 0xf7c07082e10d19) (w 0x203c22f80c7016e 0x22e433686310fc6 0x238c20f89250ce2 0x3862088423082a)) (q (w 0x37430480590fd9 0x6c05b83df0d1a 0x3845928cc1057a 0x203c49286711172) (w 0x108c20a88e30fc6 0x238c3bc841f0822 0x6e2088119083e 0x107c00d88e3049d))) (q (q (w 0x307c42c401b8822 0x37606187690036 0x374070c0cb1025 0xfcc13280b081bb) (w 0x65445b831503ba 0x2c618784bf0a0a 0x18120cac4111439 0x2c41af42658446)) (q (w 0xf2c13240b1907a 0x2c40ca8119054b 0x216406e874b1872 0xc2058c8470036) (w 0xaf40ee88f905d6 0x134660858713da 0x117c5d1811b0682 0x20f410887290632)))))) (q (q (q (q (q (w 0x3d42d384f504ca 0x88c2718c2110b6 0x4641e587870016 0x10843b4801b10b2) (w 0x3743a580b1032a 0x17cc4fd82748063 0x2c600585a7099e 0x20da06ec27d036d)) (q (w 0x311416e811b8c0a 0x9d60048223162e 0x88c42480b10235 0x45c3c0411b8012) (w 0xf2c08d884b022f 0x2421087650822 0x46420882750312 0x2f5a08dc0310036))) (q (q (w 0x14ac40581590642 0xb8640b889b0162 0x3ac0ae86611a01 0x1de2175c5490446) (w 0x238c11182e11842 0xb84663824e85c3 0x46420888e3102a 0xb8608d80310036)) (q (w 0x170413282cb107d 0x26b463743158796 0x2c410943199a7a 0x32c20882a50632) (w 0x2aac3bf40b1862a 0x2c411182a51842 0xa9416580e88163 0x46417080b10af2)))) (q (q (q (w 0x6e08d80310036 0x202a018c3a91055 0x2c64718809076a 0x2d6440b89311399) (w 0x17e41a487210bca 0x203c404873d1712 0x24058815911c6 0x2c447181a48163)) (q (w 0x3a620788288163 0x202408cc27b1711 0xcd434280b111c6 0x48400d84110b66) (w 0x46e28487788163 0x17dc15c848504b9 0x202408d8817054b 0x284471811b8312))) (q (q (w 0x2c600d84110162 0x241409b86690739 0x3d413e80dd0722 0xdcc41a42b98242) (w 0x2401882b905c3 0x6c0588527047a 0xacc1da877e862b 0x299a18cc54914ce)) (q (w 0x294c661810d188e 0x28c40be806d0a56 0xc640ee81591a02 0x152412e845f0906) (w 0x4362fc822303a6 0x43608680051a59 0x74c086806d139d 0xc545c4827b0bf2))))) (q (q (q (q (w 0x2400d84110062 0x3c135410d8162 0x149c058400f8012 0xae4415426b8036) (w 0x9ac11e82e10012 0x11dc398426b8036 0x242e780cb0573 0xc5638c852485c3)) (q (w 0x34b418cc2a70151 0x6c08680a105c2 0x372170c26b0162 0x37613582e10272) (w 0x1cc43a182b308ad 0x173c13d82410196 0xa9469642418012 0x1ec08742418482))) (q (q (w 0x3741208139050a 0x2c408680a104d6 0x239a058c01b0822 0x19a422f87791116) (w 0x20c40b892504ba 0x9ec47181d30bf2 0x238c0c488091712 0x15e4471811b0142)) (q (w 0x20e058801b0822 0x692017c02f1011 0x422017c02f081e 0x3d413e82b3120a) (w 0x31dc050842b117a 0xb5c05040dd87ba 0x2406e87650856 0x10ac63b80a081bb)))) (q (q (q (w 0xf7415280dd0eda 0x9fc3b140dd8822 0x2e24050842b0213 0xf7406e8285036a) (w 0x10440588083005e 0x1e9c409402f8036 0x2c601781948107 0x376111819f11cd)) (q (w 0xbc3a580cb0161 0x232c07782108163 0x2c400d88310056 0x2a6c01640ef805e) (w 0xec47982450512 0x10cc40985a307f6 0x1fec42685b3183e 0x19ac015834b0242))) (q (q (w 0x299c31d854f0aa2 0x19a444589bb044e 0xacc0778729180a 0x121442d845f0f0e) (w 0xae017801b1062 0x4e401585fb0365 0x6c41880b1090a 0xffc0db402b805e)) (q (w 0x4e4015802d81fa 0xbc00d88310162 0x35cc1e08ba28057 0x374001884681df) (w 0x19a4337888b0dd2 0x16cc0778729180a 0x1fec2e882b30bf6 0x12cc25887870242))))))))) (q (q (q (q (q (q (q (q (w 0x20c405881390056 0xe208801b005e 0x2c09c80f5011d 0x20c4058800310b6) (w 0x4e4016801b005e 0x6c01788310162 0xae06880828007 0x1da2041cccd1025)) (q (w 0xbc41880030056 0xdf4279402b8036 0x222c099803b0bb6 0x33409186690c76) (w 0x1e1c15982c30176 0x2c407e884d08be 0x1da40158859085a 0x2c4666802f0006))) (q (q (w 0xac42c842b1026 0xae01780030ed2 0x1442c842b0105 0x2c4015885b090a) (w 0xbc41880030ed2 0x81a001c4110036 0x240439e40059172 0x215c020834c8037)) (q (w 0x22e42d2853103da 0x15ac4818c3b0d6a 0xae2a4849f1156 0x1552017c5510ff1) (w 0x138426e852b0976 0x2dac19982fd004e 0xa6c42d403b85e2 0x126c1c6845f015e)))) (q (q (q (w 0xe6c33988b910d2 0x21ec38387050732 0x180441e852d0b76 0xc60f804510b2) (w 0x2c41887fb109a 0x1d2c04d876901c2 0x2ff45ae891e8107 0x1c6442c88e3087e)) (q (w 0xeec0418045107a 0x20f438c88588107 0x1d2c04180e08137 0x2be00581cc8107) (w 0xa7a058c00b04ed 0x2c3f440dd8016 0x43600586f881df 0x225a08dc00b0621))) (q (q (w 0x2c60a41238016 0x6560058a168267 0x70a0cfc00b19a9 0x2c59d41b78016) (w 0x7360058cbc8387 0x27b20e9c00b063d 0x2c03142078016 0x90600584ce80c7)) (q (w 0x852122c00b11c1 0x2c6e542158016 0x13e005804e84bb 0xefa135c00b0531) (w 0x2c0ed42778016 0x6be00581ae83b7 0x23a101c00b0405 0x2c008408f8016))))) (q (q (q (q (w 0x20c20780e08017 0xb7428140118e96 0xa2624583408107 0xa6603d82790215) (w 0x26a14dc3550021 0x204a04dc045027e 0x216c04d829f81a2 0x20c43b4829b1b56)) (q (w 0x26c207829e8137 0x88c0d3409b8ed2 0x69e418885b0536 0x5cc24e846516a9) (w 0x8941cd8bab06b6 0x224151812c854b 0x724122868b023e 0x13d41f88cc1009a))) (q (q (w 0x1272026c5a701ea 0x2261cd845f13ca 0x2cd427a804d0e15 0x1ca2026c0f50512) (w 0x216402680890422 0x3d414d809b0006 0x4442381a71062 0x1ca457682a4809b)) (q (w 0x84443c86e91172 0xb24335866f0ce2 0x88c07a8787009a 0x26c3fd80030536) (w 0x1360088831108e 0x4402681390059 0x8bc394402d8136 0x3d40828669180a)))) (q (q (q (w 0x26c3c3885b0566 0xb601688470022 0x4e401680f5011d 0xb6008809b009a) (w 0xacc54488a31301 0x18c0448728809b 0xc07a8ca316ce 0xb4418829b1872)) (q (w 0x4aa031c0110136 0x113c5f2870b06ca 0x4e40d98c390bf6 0x3284036824b0136) (w 0x226008802d00c6 0x1b4044848503fd 0xb400880631942 0x19cc47589d68023))) (q (q (w 0x12845da86c10a8e 0x48c1c0878c805b 0x3114453843f060e 0x18e1dd88d305da) (w 0x2ca044c2d90021 0x32c406408f8bae 0x26c22a82748137 0x53c06188490eca)) (q (w 0x1d42082c0090e8a 0x30c3bc8789183e 0x88c610814f0196 0x88c0828c210e62) (w 0x41600880890006 0x143c2fe80631401 0x18e3a784971796 0x21743b68c1f1401)))))) (q (q (q (q (q (w 0x18c42087190186 0x4404481050e9e 0x2f2c2fc837480c7 0x4140a780a0820b) (w 0x47e12b877c820b 0x103c074882b0fd6 0x30c3b240e98012 0x30da091c82b0752)) (q (w 0x1b44372836316de 0xbaa095c4bd0a92 0x2dc5f589630046 0x1834340812b0d8a) (w 0x3ac0ae8d0102fe 0x3a4091854903be 0x88c1ec80190012 0x440448063020a))) (q (q (w 0x1343bf40238006 0x41401180a10e32 0x18c00880890006 0xed415c874c8047) (w 0x194a026c0090e8a 0x34040bf81811536 0x1343a180eb02ba 0x1d042a4840f0e7a)) (q (w 0x88c01182630e8a 0x4404480190012 0x2802011c06307b2 0x8c3a78835081e) (w 0x32c40a402380c6 0x15cc1108a70809b 0x21e445c85b906b6 0x19ac33887791212)))) (q (q (q (w 0x249440687e30cd2 0x318402680cb0cfe 0x18e0048bcb0be6 0x30c47185d70ec5) (w 0x96440540e98e32 0x23c3b541058e32 0x4fc59680e90186 0xfc2047c3eb0776)) (q (w 0xc2424585eb04be 0x254c643880c81d3 0x19b40ac80cb0b62 0x2449281df0cd6) (w 0x129c07481dd0696 0x23c00485f318b2 0x414026412380c6 0xf64031808f0246))) (q (q (w 0x1341538374809b 0x23e065880880c7 0x2409f8c590bca 0x2a44144105809a) (w 0x13408280a10e32 0x19842f1404d80c6 0x21e457685b9017a 0x2fc06985331212)) (q (w 0x2d8c33f86690cd6 0x75c630873d124a 0x98c5e5850f0be6 0x13400487450e8e) (w 0x3a40fd894a80c7 0x1c643a685f318b2 0x88c00480630e86 0xc643a04063809a))))) (q (q (q (q (w 0x224011804d00c6 0xb2c001c0110006 0x45c16b40238022 0x212c41b87191092) (w 0x26c2026c23d0012 0x254c42085231226 0x19ac336839111e6 0x9f411182c90cd2)) (q (w 0x8c11e804d01ea 0xc1b480110006 0xd4c60940038022 0x4621a85a906ae) (w 0x15d4011c6a710bd 0x11a417f80fb069a 0xbfc23c86e6809b 0xd4c1a78c1280c7))) (q (q (w 0x3a665b842e8113 0x3a2044c3570111 0x3a602f83f508d2 0x60a008c0c30021) (w 0x1b4c1198a6b03de 0x1c3c18186730afe 0x2c6407d87150e1a 0x3a400885a307ee)) (q (w 0x12f4044815d00be 0x15d46a440898a92 0x11e4074c0fb069a 0x7c0d140fb85fe) (w 0x60432786c50a0e 0x2c6468087150e1a 0x4411181590b46 0x20f425e80fb0112)))) (q (q (q (w 0x10244238549008a 0x1fec42c805f01fe 0x1d2c0018823109a 0x21d43c3401190b6) (w 0x44001882310b6 0x1e1c42283428023 0x211c42d85490e96 0x2164001882301fe)) (q (w 0x96012830c8113 0x216c00881710111 0xdb2008c0031046 0x2bfa044c08b0a7e) (w 0x2dc166815b0d96 0x4ba045cd850a5a 0x14b416689a10cd6 0x23bc1bc856a820b))) (q (q (w 0x1e1c2968105072a 0x14b40a3884d0ff6 0x32c4098045107a 0x6ac001882310b2) (w 0x21643a5842303d2 0x211c001882301fe 0x11441e852d03b2 0x3fc42c80cb1026)) (q (w 0x1d2c0018823108e 0x41600181e881ff 0x90c24f829317ad 0x19cc362857f0d6a) (w 0xbe435486a110ee 0x12f421a83f907ee 0x6f208bc0c31b0a 0x251c5cf83b70772))))))) (q (q (q (q (q (q (w 0x2b4c0304117822e 0x26c4080801d18c6 0x18dc32788770dd2 0x1ad435d84e50606) (w 0x32cc2b588ef0d82 0x41408b852f0732 0xc411884d0ff6 0x6ac022883d0792)) (q (w 0x22a00ec0031046 0x1fec0828bbb0846 0x208c2968147109a 0x108c16640618006) (w 0x1ad443d89a1024a 0x37c0fb8ab30d6e 0x192c0a3815f00c2 0x11441e801d0a5a))) (q (q (w 0x208c42687fb0792 0x1d2c07f80e10006 0x20c40148010803b 0x463a580e1003a) (w 0x258a00ec94108e5 0x1b341378cb315ea 0x5640a686a90d82 0x70a030c0b70196)) (q (w 0x15ec0e1408b97c2 0x1ec04540e188aa 0x9e403a40ff84f2 0x8ac042809e80eb) (w 0xe241c58387033e 0xe84085873b0dde 0x9e403d80ff056e 0x3840a140858b4e)))) (q (q (q (w 0x1ec13c810f010a 0x167c1db83fc810b 0x19641cc8ab3141a 0x2c3c1ad849d055e) (w 0x1c1433988b90586 0xa045b187070df6 0x10444d2409f884e 0x1cec1138be10592)) (q (w 0x1da409b810b0e52 0x208c42687fb013e 0x43c3c381050006 0x2164296807b04f2) (w 0x4424b8daf010a 0x16c2042c045107a 0xc8c4d881a3006e 0x19bc36289530dd2))) (q (q (w 0x88c492866b0cda 0x20f4042809f82b2 0x2eea042c3c9008a 0x17c20f8b511a3a) (w 0x214409878701c3 0xc41187fb020a 0xcc46468000810b 0x2164223808a81ff)) (q (w 0xc92045c7871246 0x2f842c587950e76 0x12422387f50bea 0x41603d810a8203) (w 0x12ac2c88a991af1 0x2f841778d8d0822 0x216414c873b038a 0x1ca4045885b0202))))) (q (q (q (q (w 0x124087883d027a 0x1ec13c80031046 0xa7c00880851062 0x21441882ab0ed2) (w 0x111c204408b8022 0x12437a883c8203 0xacc59888130aee 0x443c3847b05e6)) (q (w 0x208c42d80851062 0x22c39482250006 0x1cec27841238ed2 0x496204857b132a) (w 0x1e1c092890f10b1 0xc41181230272 0x21441880110116 0x1baa091c72910b6))) (q (q (w 0x12441e812b8c46 0x22c00184090202 0x40600880851062 0x1c6441e8049053d) (w 0x22c3b4810110b2 0x40600880851062 0x44001812510b1 0x4940b68786824b)) (q (w 0x208c42d808b0202 0x20c4091813d0006 0x17c2091c011010a 0x43c083825f1586) (w 0xe7c2d6855d1b6e 0x894258839300da 0x1ca44f8866f0dd2 0x4e457181230116)))) (q (q (q (w 0x21441880110202 0x20402b8098821f 0x237430f86090122 0x34c29986510d1a) (w 0x2d8c576836f017e 0x48420881f10cfe 0x2f43378621044a 0x15e4f8866b10f2)) (q (w 0x13c4029823f1891 0x22439d868b020e 0x36341d288cb05d2 0x19b44a98057021e) (w 0x1ca4112878713e2 0x124409884d0ff6 0x4940918719107a 0x20c404581010272))) (q (q (w 0x16f2024c011010a 0x7c4083873b05e2 0x29202bc0770272 0x21c1748089013a) (w 0x1dc02b85191b1a 0x1c6441e80490756 0x22c0808139024a 0x48c04288310022)) (q (w 0xc01f89f68023 0x1d34006883e8093 0x1de16c801080af 0x20da040c2131081) (w 0x2372042c745001a 0x15dc17f839903aa 0x282c1e6856f055a 0x21453485491632)))))) (q (q (q (q (q (w 0x2042348b0304e6 0x242444588f30dd2 0x2494334866b0cde 0x98c004809f0446) (w 0x17c061853905b2 0x31bc45840878022 0x14e402b85f3172e 0x21c16c80c3013e)) (q (w 0x21e024805f0022 0x21e42dc8aed0bcd 0x214334866b1212 0x2ec066851b0a66) (w 0x19fc38c892516c6 0x24068853905b2 0x440618263084e 0xec0ba4087810e))) (q (q (w 0x1d8c28782ed17e2 0x1524481839300c2 0x88c3b3875908d2 0x1d9402f875d05b2) (w 0x32143a8403b8012 0x104416e83d3075e 0x2f2c3b184d104ca 0xb6401d876d0be6)) (q (w 0xee02f876b0eba 0x19c431888b90181 0xb64030c9250cda 0xee3b387590076) (w 0x88c2a482910ea1 0x1dac62c82d90eda 0x42413e80090eca 0x4401d872f0596)))) (q (q (q (w 0xee04380030ebe 0x1d8400180c30601 0xfc39f403b8076 0x22623c8b54810f) (w 0x24244458ca90799 0x261c33485350a66 0xab42ce8223124a 0x42045c8bd0562)) (q (w 0x14e2048c03b02a2 0x80401080910186 0x4424b80a10006 0x30c04240218076) (w 0xae2042c7190012 0x20443a877f0596 0x21604287190186 0x17dc63780c30ab5))) (q (q (w 0x4402480850ba2 0x1dc01087190076 0x30c06885388043 0xb8a010c0110042) (w 0x2440d040498cf2 0x4400184970142 0x422042c0210076 0x214008827b1442)) (q (w 0xbf404540918042 0x17dc03683290eda 0x2f2c28780d505da 0x1d9c3ac80030ebe) (w 0x244042803b03c6 0x4400480210eca 0xec16580388077 0x84042809103c6))))) (q (q (q (q (w 0x80441240218022 0x229c02881dc8073 0x1461d081dc8077 0x15ec0f0812b106d) (w 0x25fa042c4550012 0xd2c01d408b814e 0x99433e82dd05c6 0x17402d872d0c22)) (q (w 0x21040ac80b70492 0xee01982231006 0x78401d85f309a1 0x17c045857b0166) (w 0x2c6201dc08508aa 0x2e045628ab30e2a 0x11a42a4890301ca 0x1a9c1a640918446))) (q (q (w 0x235404882cf05a2 0x2466a7822308d2 0x169c2f987a10481 0x15ec0f080910133) (w 0x8422a80850076 0x1dc00880030072 0x1b9417c803c8077 0x99436186c510ee)) (q (w 0x92402d801f0c22 0x20fc25e8159016e 0x2cc5f0803303c2 0x36143ff822300be) (w 0x1e2201ec0091092 0x16400f86cb135e 0x12f40ac80b70492 0x10442298889107e)))) (q (q (q (w 0x88c02f8021007a 0xe400488490ffe 0x78200fc0110006 0x271c00f403d97c2) (w 0xc00880390076 0x7458c401f80ee 0x3404518817f068e 0x15240ac80eb01f6)) (q (w 0xdfc01e88351052 0x20ac01c87eb0446 0x28422a80030012 0x8400f8a090022) (w 0x1dc00880030072 0x23b42bd8234803b 0x8400880090e8a 0xee11a88ec803f))) (q (q (w 0x84610857b0e62 0x1dc00f83010446 0x7e00e80030022 0xf404c803b0e9d) (w 0x8422a801f0af6 0xc0088077003a 0xf445f08234803f 0x258c024821a8077)) (q (w 0x193c3628c050346 0x127436086b70ce6 0xec208878908d6 0xe6c59b852f0a62) (w 0xe402f84ed0e56 0x212442882230006 0x15c0ac80110012 0x74180801f0e9a)))))))) (q (q (q (q (q (q (w 0x76001802100ee 0x34ba00fc5290935 0x2494099866f0a8e 0x229444d82a30a56) (w 0x1e92024c5f30446 0x2d3411c853d022e 0xb412e83990546 0x17cc0248411040a)) (q (w 0x203c010808b0336 0x202403b82230fc6 0x7440a8009080e 0xc008803900be) (w 0xe402f801d143e 0xc5a016c0030022 0x7440a802d034a 0xc008803900be))) (q (q (w 0x740a8806a803b 0x464035402d8022 0x66a02bc011003a 0x1e94024877904ae) (w 0xb43f180571796 0x113c001803900be 0x8400484970062 0x74008806b0bf2)) (q (w 0x6ec2d081b8803b 0x67463181ed043e 0x21dc16182c9185e 0x19cc31b861910f2) (w 0xbec36086b70d6a 0xf42298888805b 0xc0c2881b0063 0x742d980210022)))) (q (q (q (w 0xcdc31881908093 0x119c49282fb0cda 0x2442187f308c2 0x20dc208803c80af) (w 0x15c11187190d7a 0x6743ba40578012 0x18c445c8cfd0182 0x19b4338887710f2)) (q (w 0x249417d86690cd6 0x74008804900ae 0xc4414404980ee 0x1dc02485b30e32) (w 0x1260088021003a 0x15e043893b0601 0x15a02cc00d0efd 0x1c6402c80030092))) (q (q (w 0xc042358077003a 0x15e0018049010e 0x1c642d980310e85 0x27c445d849c8063) (w 0xec39284110736 0x15c018800d09da 0x8400880770e32 0xc0248301003a)) (q (w 0xc6284877a801b 0x20dc18a80a91081 0x3f403b803d0e32 0x1124008801d0012) (w 0x1d0a024c021001a 0x9fc03b803d0076 0x1124008801d0092 0x1b9a006c021001a))))) (q (q (q (q (w 0x10a46c18ca905fe 0x158201dc59d0762 0x32c00680030472 0x17f4147880a807b) (w 0x1262d985d10926 0x159c2b48853078d 0x1b5c01b82c9042e 0x56c43786710e0a)) (q (w 0x127c06f8b81072a 0xf4024802d03ee 0x31c17d841518f6 0x203c3f1827b016e) (w 0xc2b080090136 0x4400e80cb001a 0xf4016849a806f 0x2404d80370396))) (q (q (w 0x203c00185610022 0x3400e80cb0fc6 0x32c40787e300c2 0xc00e800d0ac2) (w 0x42016c00d011e 0x1e0201bc00d0a72 0x16ec38288b91886 0x240da88370a5a)) (q (w 0xb2c41b403d883e 0x1d1401e87190093 0xb4398403d8012 0x3664041877e80af) (w 0x1ec08580f1036a 0x107c0048057050a 0x4400e803d0656 0xc1808087006e)))) (q (q (q (w 0x11ac0704057805a 0xc04043803700ae 0x15e01682630006 0x2f436b80230de1) (w 0x21e413386970636 0x2fc06986eb0762 0xdc01e80570e32 0xc0168301010e)) (q (w 0x2072011c01d0022 0x2400e80030062 0x32c673402d8022 0x7403b800d005a) (w 0x202c1538816805b 0x1c64006802d0196 0x8c008801d00ee 0x240248744805b))) (q (q (w 0x21e401a40318e32 0xec27981551312 0x1674131842900c6 0x245c15682b10762) (w 0xd606980bf0446 0x1f6c58c808914ed 0x1bec381888b0dd2 0x2a2467e8034806f)) (q (w 0x245c15882ad006e 0x98c11185390062 0x4e422880808063 0xb404380310ab6) (w 0x4400180770e32 0x8c006801d0042 0x26f41b08c548007 0x9a2006c13904fa)))))) (q (q (q (q (q (w 0xe9c0284011830e 0x119c1b8849e803b 0x3d41ed402191ba 0xc1298bf48047) (w 0x23b42c58162805b 0x9da018c00304a6 0xc0114035801e 0xde00180668047)) (q (w 0x140440e403b924a 0xb9401a403d8012 0x11201ac00302c2 0x2ba022c003008e) (w 0x3cc1f740478b56 0x12024c2bd048a 0x17c01c40058c6a 0x19403782bc80a3))) (q (q (w 0x1600289e280af 0x163a02cc00301cd 0xc0b1405b8006 0x18e00181d080c3) (w 0x5ba032c00305c9 0xc12940678006 0x1de001892880df 0xa0a03dc0030161)) (q (w 0xc14340818006 0x21600180dc8107 0x2b2044c00307c9 0xc08d408b8006) (w 0x24600183ac811f 0xd6204cc0030785 0xc205409b8006 0x27e00184d4813b)))) (q (q (q (w 0xa82050c00309d5 0xc0a240a58006 0x2a600181b6814f 0x16ba056c00303a5) (w 0xc2da40b18006 0x2de00185be8167 0x52205dc00303d5 0xc16040bf8006)) (q (w 0x5600180148183 0x1732061c00307d1 0xc04b40c78006 0x32e001823a812f) (w 0x8da066c00309ad 0xc0b040d18006 0x35600184f881a7 0x94206ec0030351))) (q (q (w 0xc10a40df8006 0x396001820c81c3 0x5a2073c00304b5 0xc02740eb8006) (w 0x3c60018326809f 0xcf2079c00304d5 0xc06b40fb8006 0x406001820a81af)) (q (w 0xe8a083c003067d 0xc07641098006 0x43e001825481db 0x71a08bc003052d) (w 0xc1ea41198006 0x48600183828237 0x40a091c0030895 0x14420440038006))))) (q (q (w 0xa7441141038826 0x4ae0228812824b 0x4ac096c0d31441 0x21403380628257) (w 0x15bc1a8869a80cf 0x20ec374818114ee 0x19bc2d1847d02ca 0x25141458a670cd2)) (q (w 0x4be2a482230566 0x543fd88470f0e 0x4ce01b83d90032 0x344080806701e5) (w 0xf6400c800480cf 0x1d2c01b87fb0256 0x2164099885b00ce 0x33c8310f0e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560118009300832550952),(1,14429962393),(2,32040113270980227744653337),(3,8560325195777566638213),(4,2040039),(5,77078356169950323996295209),(6,136904298438809),(7,1121514517064474665),(8,855785096216961064),(9,119860929085644),(10,1892581),(11,465523892287833935297345225051994960478212),(12,876630),(13,9298113859840010592280),(14,14631444625),(15,58488547095799759462919609156178034716),(16,32705024531957786492596703319439691634372833034284),(17,17047412889),(18,32039855012066195602448421),(20,140202833780888),(21,314468810313190573576662155304),(22,1139548160517644445),(23,2576175538225186111841110736715820),(24,139102516445341),(26,1121514519010508841),(27,1876008),(28,136903559970902),(29,2621669),(30,9372067503407800959024),(31,14362550358),(32,32039153918680209994088487),(34,1876181),(35,9335115471767989502124),(36,968389378874425476),(37,563017030408970281),(38,4685936921015692746831),(39,14765695129),(40,136903559970901),(42,1013431426018943109),(43,9799082121),(44,12349489316),(45,12617973938),(47,8322211925),(48,12617924772),(49,12617973924),(50,179),(51,1117018616703410300),(52,9195020328),(53,138555177050236),(54,15101280465),(55,16980091037),(56,84121834528808),(58,1008892088706842664),(59,16711622680),(60,9731907624),(61,12685000861),(62,210564999929897),(63,1540278906820091926),(64,2039972),(65,12349489325),(66,16980091054),(67,14362001432),(68,140204578373788),(69,1026874047126118425),(70,515044717463179285298995593348),(71,101167016558749),(72,125906430828701),(75,16912449560),(76,118207836004499),(77,1026921882056859798),(78,15369183365),(79,16979828889),(80,11141324950),(82,17047158934),(83,140204377415833),(84,1153060607593136300),(86,17114833145),(87,12483674284),(88,2097401),(89,139103523479709),(91,12617973907),(93,140204712935634),(94,208915598630997),(95,17114800353),(96,1507478),(97,6789203528585176719452),(99,1343641),(101,12617810067),(102,139102516609181),(103,1445725305884565583),(104,1515673),(105,2039993),(106,120960574750853),(107,11611185192),(108,32040297675368920990933023),(110,12550701213),(111,8321744921),(112,16845832366),(114,1126004373065261210),(115,15503401095),(116,4685936921015491420230),(117,11074052136),(118,12349284499),(119,1044919236324032644),(120,140200081981590),(121,140202162356377),(125,1515560),(127,628945781834876217835606048808),(129,117661972267093),(130,101165338640424),(131,1540249),(132,103366442131496),(134,139103322153094),(135,16979959848),(139,1135033560404795433),(140,14429511720),(141,136903627808901),(142,121508518396059),(143,67704531835340249409011753),(144,8117414167029421940869),(145,1761433),(146,14362132566),(147,119995037605198702007525401),(149,1876052),(150,2040037),(151,38387305946426147770540063),(153,136354811535487),(159,140204712845525),(163,563009333559517271),(165,5679337158002905140103077129609241),(171,563006585048678441),(179,117112150016204),(181,123155570753623),(185,1657381293090267177),(187,8458787381582317729335089106812959),(188,1026915284114505769),(189,139649050722388),(195,11745419304),(196,14227914836),(197,11208286248),(198,15503515688),(199,127004801294376),(202,77077544414117043620905126),(203,1117020816129425449),(204,4686036001307275018281),(214,6789194543930004275240),(215,70124671235668553455927336),(216,1148544910921973935),(223,1148544913673740498),(230,127558450077903),(237,57733181584610906826932264),(238,14631420108),(250,9408911461311812714686),(252,124825649438156246720233486),(257,1148519071593185320),(259,116008745582729),(270,21475205137),(272,1612345298024521769),(276,97318524297256),(278,2576128492271973256361501207535641),(280,16912449632),(291,1333121018059104264),(294,140203236450511),(295,14227767320),(299,4685936921013611995167),(305,548888),(312,61147023374732768369352574224845635628),(315,7933059319582753439876),(317,16711622696),(328,572017631654445087),(330,980480550526275350749570637851),(346,436896998315253785),(350,9798992004),(351,140754468642973),(361,196821105041475),(362,1657393389731881001),(364,2039848),(365,4237642539859651407796473772545810763698520108),(367,1603336999258464333),(378,77078319285472674971369662),(379,572025879401029680),(384,123159664394264),(386,17047543871),(398,628943363208509773975861379222),(405,16712015912),(407,15638257704),(413,140204444491929),(418,876646),(419,32946955232168386186657838),(426,14429659176),(430,124830114099704672834740264),(432,10268893316),(435,140202162454681),(436,140204444410009),(437,983009019209995691254937231378),(445,1148557008301646014),(450,1071984270166253608),(473,462804790350093481308189430282135533568004),(482,68726725246993),(487,309518561534693502997133475884),(495,193520556695583),(496,119697676230352540797616194),(499,1013411081765462152),(501,140202162692303),(502,193522435891277),(512,9298167936577825177756),(513,118207633670168),(519,15101255893),(521,138552828133500),(536,229262469603429),(543,139103053717710),(555,572025879065829438),(570,1540281106178498585),(579,1013411081496961157),(582,123160269340877),(598,572025879401316414),(602,3763487110841554223108),(608,15436906723),(611,391835709650182152),(631,3579091711206292111377),(637,38388006936221095813677142),(652,1013431976714281105),(654,68726255484969),(656,9408960997608372469784),(667,14021128846212858519629),(681,7748194942240954539450896461873196),(701,139102516387973),(740,9445872513899338105005),(747,121510330744989),(751,140202833281048),(773,1711437685778587740),(786,1585336894333083677),(792,3449113),(797,3383583),(798,3547423),(809,1783483730447679532),(810,14021056788617746849869),(813,1261055727171215367),(816,2150190453584585897409895756611588),(825,3547457),(837,17114325164),(838,14610298737421724516418),(849,3449175),(862,53332622934064),(866,3416421),(873,3449191),(884,3481969),(885,3407913),(887,959381083127947397),(894,572025879065829446),(925,136349710737540),(962,208915598770235),(974,572013784034779167),(1065,1612356293946564646),(1074,1720444885033271343),(1076,136348636086288),(1077,1720444882952806462),(1080,3579060201952221798408),(1083,3383639),(1084,3416445),(1087,4612235513113774637133),(1093,3383679),(1096,123709488226454),(1098,16846069893),(1111,3416405),(1116,3514721),(1137,14765711573),(1155,563009332753801245),(1156,3383655),(1163,572025879065509936),(1167,136353871487108),(1170,2621481),(1174,96718751519596099962241090),(1176,2629929),(1193,3449129),(1214,563017030140936277),(1215,3375145),(1218,68727664902206),(1223,193520556818449),(1225,1603350193733673028),(1246,101165808427141),(1248,175930383605791),(1253,175930383654953),(1257,15237839337041427152983),(1263,137454121820307),(1267,1612345298226176079),(1283,1771072099553237975048),(1287,4685936921015491280927),(1290,117657945956485),(1293,14430027923),(1302,4686036001307274641446),(1317,1035944471051493460),(1320,1148541614467629206),(1321,8707854109071897763973),(1324,1711436586065502237),(1333,1612349146651205670),(1343,101167016493119),(1351,1657393389731881008),(1352,4685936921015491215398),(1354,563005484933038128),(1355,572025877991653407),(1361,563017030140936221),(1367,21475205161),(1368,1720444883154198590),(1383,16644038719),(1388,13208985767694482530405),(1397,1878069770869022805),(1398,208915598639163),(1400,262472305868950137102397882384),(1413,21475876923),(1414,108312969494662),(1415,21475319839),(1417,10920927381589449711621),(1421,175925082054687),(1426,14899929223),(1430,14430126215),(1432,69827176415294),(1442,119996218156275477900419097),(1443,572025878663118940),(1447,1657393389127729200),(1452,1333088032106160145),(1454,14430150789),(1457,8389361709),(1476,139104932864184),(1480,33551491928950896100589612),(1487,3579091739247999860758),(1488,1148557008503054549),(1495,3579082729299630088214),(1515,1603340847884836900),(1544,130307430326444),(1569,1585320401323089951),(1578,1013411081765462166),(1593,202317522370605),(1599,21475876895),(1616,127008694296791),(1625,193520556818509),(1632,14899929235),(1647,4686036001307274756144),(1652,197370861035621),(1659,1711436585126027349),(1661,1720444883556818975),(1672,119688268305299409180672066),(1679,1013422629388877957),(1696,60479649857553),(1718,136349912072277),(1729,2535563671855448907461402672087084),(1732,202317387915312),(1735,119860459266183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xaec34580850b91 0x169c03385f506f6 0x19e099885910b6 0x2f42dd83cf10a5) (w 0x242443c8a5915da 0x5f416286690cd6 0x28415481cf0ed2 0x1cec00180f30122)) (q (w 0x143a5809d01a2 0x64418841f0f0e 0x216c3fd812b07b2 0x211c03382230266) (w 0x1ca2001c037002a 0x152c2b78519072e 0x10442158d110ed2 0x19bc37482230ff6))) (q (q (w 0x24c32a83b28123 0x15340fc8173012a 0x2d8c57686530cc2 0x3245a280b90122) (w 0x4ac1ec80190986 0x121400a88470ff6 0x4cc42d81230e96 0x19ac43c88af0cd2)) (q (w 0x19bc374866d0c62 0x88c0338003058e 0x2d8a049c787006e 0x18c40a58b450122) (w 0xf6400c803b0cda 0x211c3fd812b00ce 0x1d2c2428037002a 0x4cc42d80030246)))) (q (q (q (w 0xe09687870126 0x2a5c148805f1495 0xc0438015008a 0x1d2a00ac0370446) (w 0x4b400a885b014e 0x21e437482da802b 0x2d141f0403b915e 0x21dc43c863100fe)) (q (w 0x38c334866b0cda 0x1fec42689250762 0x11440988230206 0x4b401b80150006) (w 0x1674234897c8007 0x4b40018786802b 0xa340bc80ca8007 0x238c04c811d0382))) (q (q (w 0x3ac02c40378006 0xaf407b80c0808b 0x19407d8119008a 0x20c4045874a80cf) (w 0xc03385d10046 0x31fc06f407f9046 0x24e06287688123 0x25605b81090579)) (q (w 0x2c204cc0db0149 0xb6403f409d8bfa 0x19408d82768143 0x2de07a80a4814f) (w 0x2da052c4030149 0x1e7405240b98ba2 0x1fc05080770ba2 0x1dc091874480ef))))) (q (q (q (q (w 0x284045807f0012 0x4bc3be40778006 0x20ac41687eb0142 0x1de03f800900ee) (w 0xfc40c808b0e7d 0x1de00180a100ee 0x61c0c580850129 0x54405407f81f6)) (q (w 0x2645cf40158006 0x11a42e883b1083e 0x7c1b5868c812b 0x1af200fccb300be) (w 0x2662348219045a 0x28615882ad0ca5 0x7a052c5a51661 0x222c31888b91562))) (q (q (w 0x19a43368671019e 0x2d405286531396 0x264050809908d2 0x21343fd8469024e) (w 0x26f409480d4803f 0x1f603e88648133 0x352050c08302f1 0x20c02d81790b86)) (q (w 0x2c406980650102 0x2c2c010405b8006 0x19cc35186d31172 0x154c38a870f0e26) (w 0x1f8c0c48b47082a 0x1f40698095101e 0x11a400a887f0096 0x1d200ac59d00ee)))) (q (q (q (w 0x1d2c04b809f06c2 0x8607d8065008a 0x24b203ac0031079 0xe6433486b50c4a) (w 0x11a401589d3009a 0x21a4051404d81f6 0xe4c05481fd0412 0x127c0a087290822)) (q (w 0x9a435a898f0936 0x1da4026884706ba 0x1fc08787fb109a 0x8407e8859057e) (w 0x17442ff846901f6 0x8603b807500ca 0xf642718197000d 0x5dc335404d8006))) (q (q (w 0xc1416287870cd2 0x5e4013804d108e 0x31c068808302a6 0x11a42e882630e96) (w 0xc111807500ca 0xafc00f8768809b 0x17fc010804d10b2 0x17c40980770ba2)) (q (w 0x29fc256401f80ee 0x3ec3b4808f030e 0x1d42968aa300ca 0x7c2ce807708d2) (w 0x211c18284ac8043 0x1d40cc852d0ba2 0x7c03b802108d2 0x16c010c2d9003f)))))) (q (q (q (q (q (w 0x13600f85d1013a 0x2023c085008d 0x304402381870452 0x1e424d832d0822) (w 0xe4c17e87210d6a 0xac0748d4113a6 0x11a413d832b021e 0x24525880f0826)) (q (w 0x7c02881891016 0xc026807707b2 0x34c4e9897e8003 0xf6402881890002) (w 0x13400f807708d2 0x400a80208003 0xb62000c01f009a 0x20c4004882b023e))) (q (q (w 0xc00088290fd6 0x562e880228003 0x7e00180a100b1 0x861238931155d) (w 0x563a58015010d 0x115a011c0d30171 0x29ac0be82690552 0x1d0c3a2854919d2)) (q (w 0x34c5c4806b0046 0x54004808700ca 0x24400ac0030002 0x64c448831c8047) (w 0x1942e880f9165a 0x2d64394402b8002 0x484030813b02a6 0x35b40378001089e)))) (q (q (q (w 0x4bc423802b057a 0x1fec00c806501fa 0x286c207881312a6 0x19a4484883d15b2) (w 0x8c4011866d00ce 0xc0008015092e 0x360c3bc40158f0e 0x167456789848047)) (q (w 0xc015c83d0a5a 0x17e40584015802a 0x136000804780d6 0x1fbc41b812f0efd) (w 0x5400c82d90012 0xbc547405b8006 0x203443c86e90c16 0x337c335866f0fe6))) (q (q (w 0x14b417b82b31382 0xddc011402f8446 0x66416984fb0442 0xbdc25e86fd19d2) (w 0x12c01782230a5a 0x3c053805b0b3a 0x13400c82d901a6 0xbc3c080150012)) (q (w 0x3c053805b0096 0x1674069801905b2 0x3e00a8009009a 0x5600780391045) (w 0x5f413482a91309 0x4942a48ce914d6 0x3ec00a859d0a5a 0xc032800f1036))))) (q (q (q (q (w 0x5401e88228033 0x174400780190446 0xc4c07f8384801f 0x1a42e8832f031e) (w 0xd1c6398040802b 0x4d408a811303e6 0xbfc31e86e90262 0x283c54887150e22)) (q (w 0x2134423854919f6 0x3343b4883d0ff6 0x1d2c07182b308f6 0x3ec3c38447009e) (w 0x125c118805f1026 0x66001800f0002 0x3ec00080150219 0x8c402f88130032))) (q (q (w 0x560078001092e 0x1fec423825701bd 0x111c027874b107a 0x3c02f8813002a) (w 0xc00084970462 0x44425a83e28033 0x254c098886b1626 0x19b431d88771116)) (q (w 0xa444e0854f0cd2 0x3c23d82b301c6 0x6427180df0446 0x2cc08687690066) (w 0x111c027874b107a 0x17c40984970462 0xc00a8001001e 0x134000c0030056)))) (q (q (q (w 0x6616c8000802b 0x9a40be8a2d0efd 0x34c03289170552 0x641118a970002) (w 0x1e040018015001e 0x88c54b80010012 0x600a800f0032 0x3e1eb82e702cd)) (q (w 0x277a00ac5d711c5 0x4200cc2bd0112 0x4607d80650576 0x1a2c06b81db00c5) (w 0x62c13682690086 0x194022808f0032 0x1d2a00cc01101f6 0x247c101402386aa))) (q (q (w 0x216c07d80d701d6 0x1ec031402b8002 0xbc0498022805f 0x4441180fb0056) (w 0x130442d80191026 0x8e001800109c6 0xae07d873b0209 0xce07d80710215)) (q (w 0x121c394852d0789 0xcc06d8baf1062 0x10ac3c383b1107a 0xac084807b0ed2) (w 0x17c008874b01f6 0x216c00c88130046 0xc00084e30982 0x3c406b802e8057))))))) (q (q (q (q (q (q (w 0x9c2019c01101f6 0x19bc43c86e90f0a 0x17c29682c50cd6 0x35c0d6820f152a) (w 0x9a4154868b039e 0x3ec032818b00d2 0x20f4011805f0ff6 0x130442d80191026)) (q (w 0x8e001800109c6 0x35c34580e5015d 0xaf401780e10156 0x4403d80330046) (w 0x24c00080fb10b6 0x216c00c88130056 0xc00084e30982 0x3ac01780928047))) (q (q (w 0x204c07d80110046 0x138c260885b0032 0x4600180010056 0x18a00ac3eb0029) (w 0x9a442d868b01ae 0x3ec0328847031a 0x6ba00cc0010022 0x1a2c06b8019065e)) (q (w 0x216c423818d04d2 0x4008806501f6 0x6615a877e8023 0x62008c2d90021) (w 0x19406140198006 0x279c0128bd68047 0x122012c52d1326 0xeec00a8b5d006e)))) (q (q (q (w 0x26400f40158022 0x302015c107022e 0x44032801f142a 0x4408d8034805f) (w 0xd629088128067 0x40bd80c70e9d 0x26c00380ee806f 0x65c4ef820701a2)) (q (w 0x169c09f80bb0e96 0xc2608065015a 0x34401540078022 0xba015c01100ca) (w 0xac3a580d30066 0x123417a4007800e 0x225434580850802 0x20c0d88b0d0132))) (q (q (w 0x41c0738015003e 0x1d2c06380d101da 0x19401b80070012 0x25a003c24f0022) (w 0xaa00ac0031742 0x542ef84e30b66 0x1baa00fc007006e 0x4419d883d0862)) (q (w 0x243a2402b8006 0x5400f802b0e96 0x205a00ac007006e 0x40038015006a) (w 0x5ec040885a800f 0x4fc41940158002 0x44001808b1032 0xae069802e803f))))) (q (q (q (q (w 0x7c1ec80fd10b2 0xaf2017c007002a 0xccc17782e71b1e 0xef402b801d0662) (w 0x13040cb80bb13be 0xc00880ad0b4e 0xb40f28178803b 0xc00880310af6)) (q (w 0xf7c6598294805b 0x18c445c836b0262 0x19b433880b50c76 0x11ac11182c70cd2) (w 0xf42018c01101c6 0x21c2007c43f001e 0x38c0108a0701b2 0xe3c04640218022))) (q (q (w 0x15641d086ef03ea 0x14c00783390616 0x50401882a90042 0x13bc394801d09c6) (w 0x3f4111846b01c6 0x1fec41e884d1062 0x2b42d3802d0ed2 0x2b43c380030022)) (q (w 0x1c00a801f005e 0xfb40128016801f 0x22e4589865b169e 0x1b144a986310dd2) (w 0x19bc33888771212 0x51c334866b0cda 0xc008852d0116 0x20f43fd8015924a)))) (q (q (q (w 0x1c0078223109a 0xf6401580030022 0x4400380fd0116 0x55c41540178006) (w 0x20a43f588310012 0xc008800f002e 0x4014885a801f 0x5e003800f01fa)) (q (w 0x216a00ec00f008e 0x55c420401f8002 0x2405f884b1006 0x400e800f002e) (w 0x204a007c0030022 0x40078817015a 0x5c00a8814802f 0x203c00382231012))) (q (q (w 0x4400787e31016 0x204c40b80bf0006 0x20c2003c001001e 0x3e00880030116) (w 0x36242b8853715e1 0xf2400340158a5a 0x1d2c0688366802f 0x3e00f8823001e)) (q (w 0x766218aeb0d6d 0x17c20f883d0f0e 0x20c40078003000e 0x93468f8012801f) (w 0x4e0df830f1942 0x33dc1238b9105a9 0x254c37482df0f0a 0x19b433786c510f2)))))) (q (q (q (q (q (w 0x4425e852d0cd6 0xec3194021800e 0x2c6c10e814b0c5e 0x17401082c7161e) (w 0x73402a85190e52 0x1fec4268847032e 0x12145928cc1057a 0x241c3b487870446)) (q (w 0x48c3a5883d0a5a 0x860018011000e 0x294c03081e70329 0x9c02c80dd04c2) (w 0x294403681dd00aa 0x328412680130b0e 0x1da401081bf061e 0x2c118852d120e))) (q (q (w 0x48c5928cc1057a 0x125c41e848500ca 0x44003801f001e 0x1cc1b0400b8006) (w 0x4e06883e718aa 0x7e008805d098d 0x21e437484750029 0x19ac33788770d8a)) (q (w 0x88c00f89250cd2 0x1d2c3c380158022 0x1fec41e884d0026 0xc0818823092e) (w 0x1da2009c007002e 0x40c2968013120e 0x44007883d0016 0x2e0018017000e)))) (q (q (q (w 0x22c3a7827d016d 0x4400583d9106a 0x1aa007c0010006 0x3c0698b8902ae) (w 0x2440188411096 0x400180110016 0x1d0c00d851c801f 0x2b41ec808b012e)) (q (w 0xc00b801106d2 0x20ac0ab82308027 0x2400988290fd6 0x2c0018011015a) (w 0x2c00780bf001e 0x2ebc06d80c0801f 0xfc1d8827d0efe 0x2c0078051083e))) (q (q (w 0xfa009c003000e 0x3c028841f003a 0x5e00380130016 0x14420f827d0045) (w 0x4c003800b001e 0x4e007803f02d6 0x20a440d80190e85 0x1c0018013001e)) (q (w 0x107c06980228027 0x1c005800f00a2 0x206400a877c8033 0x6441687eb0602) (w 0x2c00780510026 0x5c3c04013800e 0x1e0200bc00b0012 0xd1400b8745000a))))) (q (q (w 0x2400987f31056 0x1600380110016 0x2c00780bf104d 0x2102004c001000a) (w 0x4002800b017e 0x241c02840038006 0x1c008800b001e 0x1d3c00a878a8023)) (q (w 0x14b4008876d001a 0x3c02888551006 0x140018009092e 0x2fc00380010016) (w 0x50016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h60 h64 h79 h91 h100 h108 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),(R u101 Z2307 101),(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z272 u5 5),Z1435,Z2411,Z3644⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1784,(R Z2646 u123 123),Z3876⟩,⟨Z946,(R u101 Z1986 101),(R u121 Z2939 121),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4128,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u32 Z1199 32),Z2342,Z3395⟩,⟨Z403,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3718⟩,⟨Z671,(R u100 Z1848 100),(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨(R (R Z1014 u28 28) u52 52),(R u100 Z2044 100),(R u57 Z3112 57),Z4004⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,Z2362,Z3496⟩,⟨(R u10 Z470 10),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2537,Z3764⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1895 101),Z2799,Z3931⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3198,Z4028⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1375 91),Z2383,Z3570⟩,⟨Z517,Z1732,(R Z2593 u122 122),Z3825⟩,⟨Z906,(R u101 Z1936 101),(R Z2855 u120 120),Z3952⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3241,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u101 Z2316 101),Z3321⟩,⟨Z291,(R Z1470 u30 30),Z2420,Z3661⟩,⟨(R (R Z614 u74 74) u108 108),(R u100 Z1796 100),(R u100 Z2681 100),Z3880⟩,⟨Z969,(R u101 Z1996 101),(R u121 Z2943 121),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,Z2346,Z3424⟩,⟨(R u10 (R u1 Z408 1) 10),Z1553,Z2475,Z3724⟩,⟨Z713,(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2746 85) 101),(R Z3915 u60 60)⟩,⟨Z1033,Z2052,(R u121 Z3137 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1319,Z2368,Z3510⟩,⟨(R u10 Z474 10),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z3935⟩,⟨(R u85 Z1069 85),Z2117,(R Z3206 u122 122),Z4033⟩⟩,⟨⟨(R u100 Z177 100),(R (R u91 Z1389 91) u123 123),Z2388,Z3614⟩,⟨(R Z533 u27 27),(R u100 Z1750 100),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨Z923,(R u101 Z1940 101),(R u56 Z2875 56),(R Z3958 u60 60)⟩,⟨(R u85 Z1112 85),Z2211,(R Z3258 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),Z2329,Z3327⟩,⟨Z308,(R u85 Z1490 85),(R Z2432 u79 79),Z3668⟩,⟨Z619,(R u100 Z1800 100),Z2688,Z3884⟩,⟨(R u91 Z980 91),(R u101 Z2000 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4138 u60 60),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1235,Z2352,Z3434⟩,⟨(R u65 Z450 65),(R u32 Z1562 32),(R Z2483 u108 108),Z3747⟩,⟨(R Z747 u16 16),(R (R u100 Z1869 100) u108 108),(R u56 Z2766 56),(R Z3919 u79 79)⟩,⟨Z1038,(R u57 Z2067 57),Z3155,Z4017⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,(R (R Z1338 u74 74) u122 122),Z2372,Z3519⟩,⟨(R u10 Z478 10),(R u37 (R u1 Z1677 1) 37),Z2579,Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u56 Z2815 56),(R Z3940 u79 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3211,Z4040⟩⟩,⟨⟨Z181,(R (R u91 Z1393 91) u123 123),Z2392,Z3618⟩,⟨(R u91 Z546 91),(R u100 Z1754 100),Z2626,Z3835⟩,⟨Z928,(R u37 Z1959 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3963 u79 79)⟩,⟨(R u21 Z1140 21),(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4124,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1193 32),Z2335,Z3339⟩,⟨(R Z374 u16 16),Z1533,Z2437,Z3712⟩,⟨Z651,Z1811,Z2700,Z3899⟩,⟨Z990,(R u56 Z2025 56),(R (R Z3104 u108 108) u122 122),Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),Z2356,Z3449⟩,⟨(R u10 Z463 10),(R u91 Z1592 91),(R Z2487 u108 108),Z3760⟩,⟨Z816,(R u101 Z1889 101),Z2771,Z3926⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨Z149,(R Z4165 u60 60),Z149,Z149⟩,(R u91 Z1369 91),Z2377,Z3525⟩,⟨(R u10 Z484 10),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3792⟩,⟨Z898,(R u101 Z1932 101),Z2849,Z3947⟩,⟨(R u85 Z1103 85),Z2170,(R (R Z3234 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1428 91),Z2399,Z3635⟩,⟨(R u91 Z558 91),Z1758,(R Z2641 u123 123),Z3868⟩,⟨Z932,(R u37 Z1970 37),(R u57 Z2926 57),(R Z3970 u79 79)⟩,⟨Z1154,(R u37 Z2284 37),Z3302,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),(R u101 Z2310 101),Z3317⟩,⟨Z284,Z1436,Z2413,Z3645⟩,⟨Z596,Z1785,Z2675,Z3877⟩,⟨(R Z957 u27 27),(R u101 Z1987 101),(R u121 Z2940 121),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4130 u60 60),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u56 (R u32 Z1200 32) 56),Z2343,Z3412⟩,⟨Z404,Z1546,Z2464,Z3719⟩,⟨(R u10 Z678 10),(R u100 Z1850 100),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨(R (R Z1015 u28 28) u52 52),Z2046,(R u57 Z3117 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u10 Z1296 10),Z2365,Z3501⟩,⟨(R u10 Z471 10),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2541,Z3775⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1896 101),(R Z2802 u120 120),Z3932⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3200,Z4029⟩⟩,⟨⟨Z172,(R u91 Z1378 91),Z2385,Z3591⟩,⟨Z519,(R Z1734 u36 36),Z2594,Z3826⟩,⟨Z920,(R u101 Z1937 101),(R Z2856 u120 120),Z3953⟩,⟨(R u85 Z1108 85),(R Z2196 u59 59),Z3245,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),(R u101 Z2320 101),Z3322⟩,⟨Z293,(R u85 Z1475 85),Z2425,Z3663⟩,⟨(R (R Z615 u74 74) u108 108),(R u100 Z1797 100),Z2682,Z3881⟩,⟨(R u91 Z970 91),(R u101 Z1997 101),(R u121 Z2944 121),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,Z2348,Z3427⟩,⟨(R u65 Z443 65),(R u32 Z1556 32),Z2477,Z3733⟩,⟨(R Z719 u74 74),(R (R u100 Z1866 100) u108 108),Z2753,Z3916⟩,⟨Z1035,(R u100 Z2055 100),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1325,Z2369,Z3512⟩,⟨(R u10 Z475 10),Z1659,(R (R Z2565 u52 52) u58 58),Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u56 Z2812 56),(R Z3937 u60 60)⟩,⟨(R u85 Z1073 85),(R u10 Z2135 10),(R Z3207 u122 122),Z4036⟩⟩,⟨⟨Z178,(R (R u91 Z1390 91) u123 123),Z2389,Z3615⟩,⟨(R Z538 u27 27),(R u100 Z1751 100),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨Z924,(R u101 Z1941 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3959⟩,⟨(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4121 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,Z2330,Z3328⟩,⟨Z317,(R u85 Z1493 85),(R Z2433 u79 79),Z3670⟩,⟨Z621,(R u100 Z1801 100),(R u100 Z2689 100),Z3885⟩,⟨(R u91 Z982 91),Z2011,(R (R Z3100 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u57 Z1242 57),Z2353,Z3436⟩,⟨(R Z455 u74 74),(R u32 Z1563 32),(R Z2484 u108 108),Z3756⟩,⟨(R Z748 u16 16),(R (R u100 Z1870 100) u108 108),(R u56 Z2767 56),Z3921⟩,⟨Z1039,(R u57 Z2070 57),Z3158,Z4020⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R (R Z1339 u74 74) u122 122),Z2373,Z3521⟩,⟨(R u10 Z479 10),(R u37 (R u1 Z1678 1) 37),Z2580,Z3787⟩,⟨Z883,(R u37 Z1910 37),Z2823,Z3942⟩,⟨(R u21 Z1080 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3231,Z4041⟩⟩,⟨⟨(R u100 Z182 100),(R u91 Z1422 91),Z2394,Z3619⟩,⟨Z547,Z1755,Z2630,Z3854⟩,⟨Z929,(R u37 Z1960 37),(R u57 Z2923 57),(R Z3964 u79 79)⟩,⟨(R u21 Z1141 21),(R Z2222 u123 123),Z3291,Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4125,Z35,Z35⟩,Z1194,Z2339,Z3341⟩,⟨(R Z379 u16 16),Z1536,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3713⟩,⟨(R (R Z665 u69 69) u79 79),Z1817,(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨(R Z1010 u28 28),(R u56 Z2031 56),Z3105,Z4000⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 Z1271 121),Z2358,Z3460⟩,⟨(R u10 Z465 10),(R u91 Z1597 91),Z2488,Z3761⟩,⟨Z818,(R u101 Z1890 101),Z2796,Z3927⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨Z155,(R Z4166 u60 60),Z155,Z155⟩,(R u91 Z1370 91),Z2379,Z3531⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3820⟩,⟨Z899,(R u101 Z1933 101),Z2850,Z3948⟩,⟨(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4045⟩⟩,⟨⟨(R u100 Z187 100),(R u91 Z1429 91),Z2401,Z3639⟩,⟨(R Z560 u79 79),Z1763,(R Z2642 u123 123),Z3873⟩,⟨Z933,(R u37 Z1972 37),(R u57 Z2927 57),(R Z3971 u79 79)⟩,⟨(R u85 Z1156 85),(R u37 Z2285 37),(R (R Z3312 u96 96) u120 120),(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3318⟩,⟨Z285,Z1440,Z2414,Z3649⟩,⟨Z597,(R Z1787 u36 36),(R u100 Z2676 100),Z3878⟩,⟨(R Z962 u27 27),(R u101 Z1988 101),(R u121 Z2941 121),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1201 56),Z2344,Z3417⟩,⟨Z405,(R Z1547 u96 96),Z2469,Z3721⟩,⟨(R u10 Z689 10),(R u100 Z1854 100),(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨Z1019,(R u100 Z2048 100),(R u57 Z3118 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2366,Z3508⟩,⟨(R u10 Z472 10),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2560,Z3776⟩,⟨(R (R Z828 u79 79) u96 96),(R u101 Z1898 101),(R Z2803 u120 120),Z3933⟩,⟨(R u85 Z1065 85),(R u121 Z2109 121),Z3204,(R Z4031 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1381 91),Z2386,Z3610⟩,⟨Z521,(R Z1735 u36 36),Z2613,Z3827⟩,⟨Z921,(R u101 Z1938 101),(R u56 Z2862 56),Z3954⟩,⟨(R u85 Z1109 85),Z2207,Z3246,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),(R u101 Z2322 101),Z3323⟩,⟨(R Z298 u69 69),(R u85 Z1481 85),(R Z2430 u79 79),Z3665⟩,⟨(R Z616 u108 108),(R u100 Z1798 100),(R u100 Z2683 100),Z3882⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1230 u96 96) u120 120),Z2349,Z3432⟩,⟨(R u65 Z446 65),(R u32 Z1557 32),Z2481,Z3742⟩,⟨(R Z722 u74 74),(R u100 Z1867 100),(R u56 Z2764 56),Z3917⟩,⟨Z1036,(R Z2061 u120 120),(R u121 Z3143 121),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4156 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1336 u122 122),Z2370,Z3514⟩,⟨(R u10 Z476 10),(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R u56 Z2813 56),Z3938⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2138 u44 44) u58 58),(R Z3209 u122 122),Z4037⟩⟩,⟨⟨Z179,(R (R u91 Z1391 91) u123 123),Z2390,Z3616⟩,⟨(R u91 Z541 91),(R u100 Z1752 100),(R (R Z2619 u52 52) u59 59),Z3832⟩,⟨Z925,Z1957,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3960⟩,⟨(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1189 56),Z2332,Z3331⟩,⟨Z320,Z1496,(R Z2434 u79 79),Z3689⟩,⟨Z622,Z1808,(R u100 Z2693 100),Z3886⟩,⟨Z985,(R u56 Z2019 56),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),Z2354,Z3437⟩,⟨(R u10 Z460 10),Z1569,Z2485,Z3758⟩,⟨(R Z749 u16 16),(R u37 Z1875 37),(R u56 Z2768 56),Z3922⟩,⟨Z1040,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R (R Z1340 u74 74) u122 122),Z2374,Z3522⟩,⟨(R u10 Z480 10),(R u101 (R u65 Z1692 65) 101),Z2583,Z3789⟩,⟨Z894,(R u37 Z1911 37),Z2824,Z3943⟩,⟨(R u21 Z1083 21),(R (R Z2168 u74 74) u122 122),(R (R Z3232 u59 59) u64 64),Z4042⟩⟩,⟨⟨Z184,(R u91 Z1423 91),Z2395,Z3620⟩,⟨(R u91 Z548 91),Z1756,Z2636,Z3861⟩,⟨Z930,(R u37 Z1961 37),(R u57 Z2924 57),(R Z3967 u79 79)⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3293,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4126,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u32 Z1196 32),Z2340,Z3351⟩,⟨Z401,Z1543,(R (R Z2459 u16 16) u64 64),Z3715⟩,⟨(R (R Z668 u69 69) u79 79),(R u100 Z1845 100),(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2033 u36 36),(R u57 Z3106 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4145 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2359,Z3467⟩,⟨(R u10 Z466 10),(R (R Z1603 u79 79) u96 96),(R u57 Z2490 57),Z3762⟩,⟨Z821,(R u101 Z1891 101),Z2797,Z3929⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3187,Z4026⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,(R u91 Z1372 91),Z2380,Z3536⟩,⟨Z513,Z1712,(R Z2591 u122 122),Z3823⟩,⟨Z901,(R u101 Z1934 101),Z2851,Z3950⟩,⟨(R u85 Z1105 85),(R (R Z2193 u44 44) u59 59),Z3239,(R Z4047 u60 60)⟩⟩,⟨⟨Z188,(R u91 Z1430 91),Z2402,Z3641⟩,⟨Z565,Z1765,(R Z2644 u123 123),Z3874⟩,⟨Z936,(R u37 Z1974 37),(R u57 Z2928 57),(R Z3972 u79 79)⟩,⟨(R u85 Z1157 85),Z2299,(R (R Z3314 u96 96) u120 120),(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u101 Z2313 101),Z3319⟩,⟨Z288,(R Z1446 u96 96),Z2416,Z3651⟩,⟨(R (R Z613 u74 74) u108 108),(R Z1788 u36 36),Z2677,Z3879⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),(R u121 Z2942 121),(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2345,Z3420⟩,⟨Z406,(R Z1550 u96 96),Z2471,Z3722⟩,⟨Z700,(R u100 Z1863 100),(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨Z1029,(R u100 Z2050 100),(R u121 Z3132 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4151 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1316,Z2367,Z3509⟩,⟨(R u10 Z473 10),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2806,Z3934⟩,⟨(R u85 Z1066 85),Z2112,(R Z3205 u122 122),Z4032⟩⟩,⟨⟨(R u100 Z176 100),(R u91 Z1384 91),Z2387,Z3613⟩,⟨Z530,(R u100 Z1749 100),(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨Z922,(R u101 Z1939 101),(R u56 Z2869 56),Z3955⟩,⟨(R u85 Z1111 85),Z2209,Z3247,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2325,Z3325⟩,⟨Z305,(R u85 Z1482 85),(R Z2431 u79 79),Z3666⟩,⟨(R (R Z617 u74 74) u108 108),(R u100 Z1799 100),(R u100 Z2687 100),Z3883⟩,⟨Z972,(R u101 Z1999 101),Z3096,Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1232 u96 96) u120 120),Z2350,Z3433⟩,⟨(R u65 Z447 65),(R u32 Z1561 32),(R Z2482 u108 108),Z3746⟩,⟨(R Z723 u74 74),(R (R u100 Z1868 100) u108 108),(R u56 Z2765 56),Z3918⟩,⟨Z1037,Z2064,(R u121 Z3144 121),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4157 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1337 u74 74) u122 122),Z2371,Z3515⟩,⟨(R u10 Z477 10),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R u56 Z2814 56),Z3939⟩,⟨Z1076,(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122),Z4039⟩⟩,⟨⟨(R u100 Z180 100),(R (R u91 Z1392 91) u123 123),Z2391,Z3617⟩,⟨Z542,(R u100 Z1753 100),Z2623,Z3833⟩,⟨Z927,Z1958,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3962 u79 79)⟩,⟨(R u21 Z1133 21),(R (R Z2220 u108 108) u123 123),(R Z3262 u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u32 Z1191 32) 56),Z2333,Z3337⟩,⟨(R (R Z352 u69 69) u79 79),Z1532,Z2435,Z3708⟩,⟨(R Z643 u5 5),Z1810,(R Z2695 u120 120),Z3895⟩,⟨Z989,(R u56 Z2021 56),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2355,Z3439⟩,⟨(R u10 Z462 10),(R Z1579 u27 27),(R Z2486 u108 108),Z3759⟩,⟨Z814,(R u37 (R Z1888 u5 5) 37),Z2770,Z3923⟩,⟨Z1041,(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨Z147,Z4161,Z147,Z147⟩,(R u91 Z1368 91),Z2375,Z3524⟩,⟨(R u10 Z481 10),(R u101 (R u65 Z1698 65) 101),Z2586,Z3791⟩,⟨Z896,(R u37 Z1913 37),Z2832,Z3944⟩,⟨(R Z1102 u30 30),(R (R (R Z2169 u74 74) u108 108) u122 122),(R (R Z3233 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1424 91),Z2398,Z3632⟩,⟨(R u91 Z554 91),Z1757,Z2639,Z3866⟩,⟨Z931,(R u37 Z1969 37),(R u57 Z2925 57),(R Z3968 u79 79)⟩,⟨(R u21 Z1144 21),(R u37 Z2281 37),Z3296,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4127,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2341,Z3372⟩,⟨Z402,Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3716⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1847 100),(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨(R (R Z1013 u28 28) u52 52),(R u100 Z2042 100),(R u57 Z3111 57),Z4002⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2361,Z3495⟩,⟨(R u10 Z469 10),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u121 Z2516 121),Z3763⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1894 101),Z2798,Z3930⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),Z3188,Z4027⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1373 91),Z2382,Z3564⟩,⟨Z516,Z1729,(R Z2592 u122 122),Z3824⟩,⟨Z903,(R u101 Z1935 101),(R Z2853 u120 120),Z3951⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3240,Z4048⟩⟩,⟨⟨Z261,Z1434,Z2409,Z3642⟩,⟨(R u10 Z567 10),Z1782,(R Z2645 u123 123),Z3875⟩,⟨Z943,(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3973 u79 79)⟩,⟨(R u85 Z1158 85),(R u101 Z2304 101),(R (R Z3315 u96 96) u120 120),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
