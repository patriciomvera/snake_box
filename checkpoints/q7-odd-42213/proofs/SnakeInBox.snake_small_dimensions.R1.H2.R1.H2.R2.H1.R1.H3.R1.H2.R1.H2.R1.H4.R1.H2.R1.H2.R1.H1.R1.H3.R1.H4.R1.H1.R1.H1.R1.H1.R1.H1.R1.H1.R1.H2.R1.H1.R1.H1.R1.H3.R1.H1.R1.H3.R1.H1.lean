import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 7896134315035445444742) (lf 129757741613220)) (node (node (lf 900812294115631236) (lf 139647641436176) (lf 900812294115631236) (lf 900812294115631236)) (lf 11215841098488869093392) (lf 7449862223) (lf 16040960177)) (node (node (lf 117110136283269) (lf 116561118134336) (lf 117110136283269) (lf 117110136283269)) (lf 136902151184553) (lf 972894631594852500) (lf 1148555359906676926)) (node (node (lf 15100813457) (lf 15301697636) (lf 15100813457) (lf 15100813457)) (lf 106115557171377) (lf 105181121531399715726917660) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 12101532530700077006856) (lf 1071983720075411622)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 53331750412305) (lf 2056403)) (node (node (lf 18790662152) (lf 15033172035) (lf 18790662152) (lf 18790662152)) (lf 103916399665309) (lf 972895731106496662) (lf 3383707)) (node (node (lf 55528894308389) (lf 17047683198) (lf 55528894308389) (lf 55528894308389)) (lf 1630403) (lf 140202833862871) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 44533509398541) (lf 98967321215016) (lf 44533509398541) (lf 44533509398541)) (lf 20669964324) (lf 15101206733) (lf 8523833403)) (node (node (lf 156132597514252) (lf 125357748158536) (lf 156132597514252) (lf 156132597514252)) (lf 9298023808194401632412) (lf 1117015867454570696) (lf 3424537)) (node (lf 125906229436549) (lf 125907840344261) (lf 1585320401457348688) (lf 3539273))) (node (node (node (lf 40134925950981) (lf 9663963152) (lf 40134925950981) (lf 40134925950981)) (lf 91277957943850287122137102) (lf 7315497029) (lf 69826438291503)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 12819259559) (lf 14295916691) (lf 16980590828)) (node (node (lf 846764701413179532) (lf 123159664394326) (lf 846764701413179532) (lf 846764701413179532)) (lf 17114341567) (lf 53332555817045) (lf 3375401)) (node (lf 127004935774343) (lf 56630687899719) (lf 1876069) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 101716705222793) (lf 1646665) (lf 61029808136231)) (node (node (lf 42333143965709) (lf 105563585773596) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 14966989007) (lf 130857723101360)) (node (node (lf 954862087049461892) (lf 126456722931776) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819341499) (lf 52232641470487) (lf 3227907)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 7121298999747529801888) (lf 69825498701915) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 119311039013061) (lf 57731139051561)) (node (node (lf 9731956871) (lf 548899) (lf 9731956871) (lf 9731956871)) (lf 3557187603) (lf 53331750363153) (lf 1728691)) (node (node (lf 2293768) (lf 15435874371) (lf 2293768) (lf 2293768)) (lf 106115557138589) (lf 119311441764553) (lf 3326221)) (node (lf 55528894275589) (lf 46734412161093) (lf 17114603743) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 1925325) (lf 15906676941)) (node (node (lf 10035389090457605734408) (lf 109962437656616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 101716973625493) (lf 123709085524113) (lf 17114816731)) (node (node (lf 156136825397260) (lf 16644636744) (lf 156136825397260) (lf 156136825397260)) (lf 69823350956091) (lf 6241869907) (lf 3293467)) (node (lf 1026919682362613892) (lf 125907571875973) (lf 123710025179297) (lf 3260747))) (node (node (node (lf 4899282953) (lf 9664225296) (lf 4899282953) (lf 4899282953)) (lf 12819226791) (lf 14027432133) (lf 17114718439)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (lf 101167016493206) (lf 8043744303020015894674) (lf 16980476092)) (node (node (lf 14966546583) (lf 15772336214) (lf 14966546583) (lf 14966546583)) (lf 1564847) (lf 51133398294557) (lf 3506473)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 57731139018789) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 44535120453641) (lf 131407143526599)) (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 16040714439) (lf 1007715)) (node (node (lf 1252047976952643590) (lf 138551351017536) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12819325083) (lf 1540278906820018198) (lf 3318163)) (node (node (lf 319523) (lf 138553901154406) (lf 319523) (lf 319523)) (lf 869299194036617376) (lf 69825364451415) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 7969930299079227113608) (lf 876643)) (node (node (lf 13892722831) (lf 15033172003) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 123709085573321) (lf 16711876792)) (node (node (lf 10537361555) (lf 2031811) (lf 10537361555) (lf 10537361555)) (lf 139101174472861) (lf 136903762043081) (lf 3457297)) (node (lf 95119098552453) (lf 46734143692805) (lf 140202699579599) (lf 3342661))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1794243) (lf 15906480301)) (node (node (lf 97317584773257) (lf 125355600674856) (lf 97317584773257) (lf 97317584773257)) (lf 828761849185206420) (lf 1728595) (lf 2072701)) (node (node (lf 103914386186381) (lf 123159530176596) (lf 103914386186381) (lf 103914386186381)) (lf 12953575611) (lf 6376087579) (lf 3490077)) (node (lf 56627600613383) (lf 125908377182341) (lf 123709958062240) (lf 3178833))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 16040452239) (lf 15906480269) (lf 17114718383)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 12416622761) (lf 186923151433810) (lf 1720444884832075838)) (node (node (lf 999903581619568790) (lf 125359358771296) (lf 999903581619568790) (lf 999903581619568790)) (lf 1581121) (lf 53332555767837) (lf 3244331)) (node (lf 26940786647049) (lf 113812943986823) (lf 13134550210374361710628) (lf 3359067)))) (node (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (lf 483373) (lf 12101532530700077023300) (lf 130857387704518)) (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 16040714383) (lf 811059)) (node (node (lf 1237127) (lf 14227767363) (lf 1237127) (lf 1237127)) (lf 9224227824150620029082) (lf 122610110881943) (lf 3449251)) (node (node (lf 29140078370853) (lf 16912449643) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 11068532859376786243596) (lf 972891882211803272) (lf 1925347)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 169328347856932) (lf 123709085573265) (lf 8523849851)) (node (node (lf 12550627475) (lf 17047249022) (lf 12550627475) (lf 12550627475)) (lf 139100905906333) (lf 136904298930377) (lf 3293463)) (node (lf 125905424130181) (lf 97926090784102505085681668) (lf 9371954918371161194702) (lf 3408201))) (node (node (node (lf 40134925950983) (lf 3408255) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 6241787981) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 16644374568) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416606359) (lf 6107619411) (lf 208915598884956)) (node (node (lf 720662262378037388) (lf 15772319828) (lf 720662262378037388) (lf 720662262378037388)) (lf 1581247) (lf 14967070875) (lf 3211559)) (node (lf 96218610196615) (lf 8412670172895966150788) (lf 1859683) (lf 3375445))) (node (node (node (lf 110512261177481) (lf 9664552976) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 6376005711) (lf 131407143362735)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (lf 16711622825) (lf 119311307530437) (lf 140204511707358)) (node (node (lf 10805813393) (lf 16644833376) (lf 10805813393) (lf 10805813393)) (lf 175926223028272) (lf 68725718556749) (lf 3457325)) (node (lf 10920940888539839889416) (lf 127008023109831) (lf 129757741859012) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 11215908654132681342992) (lf 7449731087) (lf 15906513073)) (node (node (lf 810733704834072708) (lf 117660629778496) (lf 810733704834072708) (lf 810733704834072708)) (lf 1116998273120764072) (lf 117112082825364) (lf 3162371)) (node (node (lf 15101075617) (lf 15772450916) (lf 15101075617) (lf 15101075617)) (lf 106115557171361) (lf 105181121517887267174711324) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 1215997189231337478) (lf 11274616867) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 7084346957107568115856) (lf 53331750395977) (lf 2056371)) (node (node (lf 2293782) (lf 15033983072) (lf 2293782) (lf 2293782)) (lf 139100906021045) (lf 999917878962077846) (lf 3178761)) (node (node (lf 55528088969221) (lf 139654889193596) (lf 55528088969221) (lf 55528088969221)) (lf 1728707) (lf 15101321431) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1695949) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 105564391079976) (lf 44533509398537) (lf 44533509398537)) (lf 103915996995749) (lf 123709085556881) (lf 17114833147)) (node (node (lf 1279072873654468620) (lf 126457259802696) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 9298010295745849426076) (lf 1117015867454554312) (lf 3473689)) (node (lf 810742502202318980) (lf 112713432342661) (lf 193520556818524) (lf 3162443))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 5167947789) (lf 69826438094895)) (node (node (lf 5570224147) (lf 13087703092) (lf 5570224147) (lf 5570224147)) (lf 12819161239) (lf 14698602707) (lf 139105000063164)) (node (node (lf 10805797015) (lf 125358687682646) (lf 10805797015) (lf 10805797015)) (lf 1564859) (lf 68725987057755) (lf 3408169)) (node (lf 11745419399) (lf 47833655336967) (lf 59930162520101) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 44535120453701) (lf 13208364209916567371846)) (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783057) (lf 16040730831) (lf 130857723101360)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 52232641372183) (lf 3252619)) (node (node (lf 123708011454609) (lf 15435915366) (lf 123708011454609) (lf 123708011454609)) (lf 869299194305118384) (lf 53332690001999) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (lf 128655344124076) (lf 119310502109321) (lf 1621353597059760200)) (node (node (lf 96216999387271) (lf 13422362659) (lf 96216999387271) (lf 96216999387271)) (lf 11289668610479358230546) (lf 12396644407632502292552) (lf 137454121795762)) (node (node (lf 1269787) (lf 15436636262) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 136903762043093) (lf 3244303)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 1695939) (lf 15906676909)) (node (node (lf 97316510998665) (lf 116559507521576) (lf 97316510998665) (lf 97316510998665)) (lf 103915996881045) (lf 14027399313) (lf 17114816699)) (node (node (lf 88521223397525) (lf 138551887888456) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956079) (lf 6241869851) (lf 3375389)) (node (lf 1026919682631049348) (lf 125908377247941) (lf 123709622460577) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 13087408144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419407) (lf 15906513101) (lf 16040911055)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 104465954029718) (lf 1744981) (lf 2089087)) (node (node (lf 14966841487) (lf 16644751446) (lf 14966841487) (lf 14966841487)) (lf 17114325167) (lf 68725718605853) (lf 3522857)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3473751)))) (node (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 57729259986953) (lf 131407143526567)) (node (node (lf 112709673787525) (lf 117658213859356) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 13893165199) (lf 1007699)) (node (node (lf 1237139) (lf 139650862661696) (lf 1237139) (lf 1237139)) (lf 16845889723) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 417827) (lf 139653412798566) (lf 417827) (lf 417827)) (lf 869298094524989600) (lf 69825364418639) (lf 3211583))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 936859236700815496) (lf 1007723)) (node (node (lf 11745222791) (lf 15301640227) (lf 11745222791) (lf 11745222791)) (lf 1532083) (lf 14027448521) (lf 16711876792)) (node (node (lf 12550643867) (lf 16912449603) (lf 12550643867) (lf 12550643867)) (lf 103915996946589) (lf 123709622493385) (lf 3522833)) (node (lf 125905692598437) (lf 55530236715013) (lf 14967038159) (lf 3227975))) (node (node (node (lf 1140924423) (lf 3539325) (lf 1140924423) (lf 1140924423)) (lf 3288719399) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 126455112319016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 5839167571) (lf 68727732019293)) (node (node (lf 88521223348365) (lf 125358553464916) (lf 88521223348365) (lf 88521223348365)) (lf 12953575611) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 10846892702916925472774) (lf 7822338331541218279556) (lf 123709957996704) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 123154966773776) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 1062963875027648652) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622837) (lf 186922681647172) (lf 1720444884831944766)) (node (node (lf 999903581619568782) (lf 126458870415456) (lf 999903581619568782) (lf 999903581619568782)) (lf 175926223028272) (lf 68725987057741) (lf 3260715)) (node (lf 57727649128457) (lf 127008023060679) (lf 13134568226422339960868) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 12101424440460528091144) (lf 130857387704486)) (node (node (lf 112710479093893) (lf 10469859356) (lf 112710479093893) (lf 112710479093893)) (lf 11879686289) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (lf 106115557187765) (lf 119311441649815) (lf 3482023)) (node (node (lf 24741763391493) (lf 17046683755) (lf 24741763391493) (lf 24741763391493)) (lf 680003) (lf 140202833862875) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 647245) (lf 2056427)) (node (node (lf 1187857) (lf 2031651) (lf 1187857) (lf 1187857)) (lf 169328347856932) (lf 14027448465) (lf 8389615707)) (node (node (lf 14698373275) (lf 116561655005256) (lf 14698373275) (lf 14698373275)) (lf 7084401006900703232156) (lf 1008925627905638600) (lf 3326231)) (node (lf 99517413499013) (lf 97926681079912863791333380) (lf 1843297) (lf 3424585))) (node (node (node (lf 1140924421) (lf 3441023) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819308711) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 846764701413228692) (lf 16644735060) (lf 846764701413228692) (lf 846764701413228692)) (lf 17114341567) (lf 14698569883) (lf 3227943)) (node (lf 127005338443943) (lf 1630279) (lf 6913040483) (lf 3391829))) (node (node (node (lf 900799099506311300) (lf 15771762704) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416605737) (lf 7449747535) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (lf 106115288703145) (lf 119311307415701) (lf 140204511707326)) (node (node (lf 12953329821) (lf 138553498501216) (lf 12953329821) (lf 12953329821)) (lf 175926223028272) (lf 51132995575837) (lf 3359023)) (node (lf 10920940892388331929608) (lf 118211393151111) (lf 129757741858980) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 8486466154191170060422) (lf 61029942616103)) (node (node (lf 15944059559941) (lf 92369446043676) (lf 15944059559941) (lf 15944059559941)) (lf 106114751783081) (lf 100949364644900102929432590) (lf 15973843152)) (node (node (lf 954848892909928580) (lf 123158187999296) (lf 954848892909928580) (lf 954848892909928580)) (lf 1531963) (lf 118761551593620) (lf 3187075)) (node (node (lf 106113677893777) (lf 16644866148) (lf 106113677893777) (lf 106113677893777)) (lf 106115557105825) (lf 1826911) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 119311039013063) (lf 57731273498665)) (node (node (lf 1216014781417381894) (lf 12080021539) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1466419) (lf 44535388905489) (lf 1859795)) (node (node (lf 18790662152) (lf 15301640259) (lf 18790662152) (lf 18790662152)) (lf 139100906021021) (lf 999917328870719638) (lf 3178765)) (node (lf 55528894341157) (lf 1859779) (lf 140202833862863) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1679555) (lf 13429788191944845393964)) (node (node (lf 10035389090457605750796) (lf 11274838056) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 103916265447589) (lf 14027432081) (lf 16980599003)) (node (node (lf 156136825397274) (lf 13422649416) (lf 156136825397274) (lf 156136825397274)) (lf 9298023808193998979228) (lf 1794139) (lf 3490073)) (node (lf 1026919682631073957) (lf 125908377215173) (lf 193520556818512) (lf 3195211))) (node (node (node (lf 4899086345) (lf 98965710602256) (lf 4899086345) (lf 4899086345)) (lf 12819243183) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 104465954128038) (lf 14430134419) (lf 16980590780)) (node (node (lf 14966595739) (lf 126458199326806) (lf 14966595739) (lf 14966595739)) (lf 17114325179) (lf 53332555816989) (lf 3424553)) (node (lf 15503581351) (lf 56629748359175) (lf 59930430971973) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 828759099802173604) (lf 40136939708425) (lf 13208364209916567371814)) (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460911) (lf 14027448463) (lf 15973613744)) (node (node (lf 5838659603) (lf 15772155968) (lf 5838659603) (lf 5838659603)) (lf 12685107355) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 1008911880453062800) (lf 15772467302) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 869299194305118368) (lf 69825498701911) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 119311039013001) (lf 893035)) (node (node (lf 113809185431687) (lf 14227767331) (lf 113809185431687) (lf 113809185431687)) (lf 1482931) (lf 12396576851988690042896) (lf 2040024)) (node (node (lf 1270046982634954770) (lf 1597547) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115557073053) (lf 123709622509769) (lf 3293455)) (node (lf 88255274378863047984037892) (lf 42336097181701) (lf 14967070935) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 1794255) (lf 16980484301)) (node (node (lf 114908697043081) (lf 117659019165736) (lf 114908697043081) (lf 114908697043081)) (lf 846777897163571364) (lf 15101206673) (lf 16846119099)) (node (node (lf 103914654638235) (lf 139651399532616) (lf 103914654638235) (lf 103914654638235)) (lf 1432179870104240174) (lf 6376087635) (lf 3391773)) (node (lf 1368103) (lf 117111747289221) (lf 123709958062288) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 15906480325) (lf 16040911023)) (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (lf 104465551376534) (lf 1531274456545771588) (lf 69826438225983)) (node (node (lf 855771900466610318) (lf 138552827412566) (lf 855771900466610318) (lf 855771900466610318)) (lf 2089151) (lf 53332555767885) (lf 3162411)) (node (lf 22542605918217) (lf 118211393167559) (lf 13134568226422340206660) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 828759099802157192) (lf 57729796874309) (lf 127008828350631)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 16040845519) (lf 1007667)) (node (node (lf 14429642899) (lf 13422362691) (lf 14429642899) (lf 14429642899)) (lf 12550824091) (lf 119311441748167) (lf 3350935)) (node (node (lf 811043) (lf 2031723) (lf 811043) (lf 811043)) (lf 1597507) (lf 12913153249393756520526) (lf 3277119))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 972888033719779464) (lf 1941739)) (node (node (lf 13892706439) (lf 15435874339) (lf 13892706439) (lf 13892706439)) (lf 1466515) (lf 114912858284177) (lf 16711876792)) (node (node (lf 14698127515) (lf 16913031292) (lf 14698127515) (lf 14698127515)) (lf 139100905971885) (lf 136904298930389) (lf 3227927)) (node (lf 99517145063557) (lf 55531042086981) (lf 17114587351) (lf 3293511))) (node (node (node (lf 2751537159) (lf 3359103) (lf 2751537159) (lf 2751537159)) (lf 4228259887) (lf 1679437) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 11275165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 103914654638229) (lf 126458065109076) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117051) (lf 14967070931) (lf 3227941)) (node (lf 10847144907794593103878) (lf 8412634141899923931268) (lf 1013431976446263456) (lf 3293521))) (node (node (node (lf 110510650499205) (lf 125353990062096) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1695823) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 16644472884) (lf 99516339626131) (lf 99516339626131)) (lf 12953526441) (lf 1531274456545771588) (lf 1720444884026638398)) (node (node (lf 999903581619536014) (lf 15033262176) (lf 999903581619536014) (lf 999903581619536014)) (lf 175926223028272) (lf 53332555702301) (lf 3309867)) (node (lf 10920688686960707141640) (lf 118210990497927) (lf 130307497681061) (lf 3277149)))) (node (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 12101532526851584983048) (lf 127008761233574)) (node (node (lf 112711552966797) (lf 16644276252) (lf 112711552966797) (lf 112711552966797)) (lf 12953460905) (lf 1712209) (lf 1666398938913718322)) (node (node (lf 1761431) (lf 14362001475) (lf 1761431) (lf 1761431)) (lf 106115557187741) (lf 999917878962176198) (lf 3514795)) (node (node (lf 55528357437477) (lf 17047576702) (lf 55528357437477) (lf 55528357437477)) (lf 811075) (lf 15101321435) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 745549) (lf 1941613)) (node (node (lf 26939175837705) (lf 16912449571) (lf 26939175837705) (lf 26939175837705)) (lf 20669964338) (lf 14027432137) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 117661166649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401697964) (lf 1117015867454570708) (lf 3375385)) (node (lf 125906229502117) (lf 97926681115943859833552900) (lf 53332690051153) (lf 3457353))) (node (node (node (lf 2751537157) (lf 3506559) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 5436448781) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819308695) (lf 14430150867) (lf 208915598770268)) (node (node (lf 846764701413228684) (lf 138552693194836) (lf 846764701413228684) (lf 846764701413228684)) (lf 12953575599) (lf 16846119067) (lf 3309863)) (node (lf 11342766215) (lf 47834058006599) (lf 15504023779) (lf 3424597))) (node (node (node (lf 900812293645844612) (lf 16644177936) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416605713) (lf 6375989319) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (lf 136902151184565) (lf 118761551708356) (lf 140204511576254)) (node (node (lf 15100813469) (lf 139653010145376) (lf 15100813469) (lf 15100813469)) (lf 21475369008) (lf 68725718556701) (lf 3178801)) (node (lf 10920940892388331913224) (lf 127008023044231) (lf 125909249589412) (lf 3277151))))) (node (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 14027448519) (lf 15973843120)) (node (node (lf 954862087519248530) (lf 125357211287616) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228341787) (lf 1761367) (lf 3195139)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 106115288670369) (lf 53332690034775) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 119310502125705) (lf 57731273269289)) (node (node (lf 1216014783430647814) (lf 12885426211) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3959857203) (lf 53331750395921) (lf 1859763)) (node (node (lf 18790662152) (lf 15302418532) (lf 18790662152) (lf 18790662152)) (lf 106115557138605) (lf 123709622509781) (lf 3244301)) (node (lf 55528357404677) (lf 1613893) (lf 15101321423) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 1794253) (lf 16980484325)) (node (node (lf 10035389090457605750792) (lf 13087604776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103916265447573) (lf 15101206729) (lf 16980598971)) (node (node (lf 1279072873654468620) (lf 15772221512) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1564735) (lf 6376104027) (lf 3522841)) (node (lf 1026915284316102788) (lf 117111478853765) (lf 193520556802128) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 105562780467216) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 7315496973) (lf 13503584176538449985582)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (lf 104465954128022) (lf 14698569875) (lf 139105000063164)) (node (node (lf 14966595735) (lf 14362173526) (lf 14966595735) (lf 14966595735)) (lf 17114325179) (lf 68725718605909) (lf 3457321)) (node (lf 15503515783) (lf 56630687948871) (lf 59930430971941) (lf 3408215)))) (node (node (node (node (lf 106662426886276) (lf 3539297) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 57729796874311) (lf 13208337187768711561254)) (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 14966972615) (lf 15839396016)) (node (node (lf 5838659591) (lf 16644571200) (lf 5838659591) (lf 5838659591)) (lf 16845873339) (lf 1540282755446358038) (lf 3293443)) (node (node (lf 303139) (lf 16644882534) (lf 303139) (lf 303139)) (lf 869299194305052832) (lf 69825498701903) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 972891882211819716) (lf 909419)) (node (node (lf 11745239183) (lf 14362001443) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 12396644407632502292496) (lf 2039992)) (node (node (lf 1270064576834265106) (lf 2031683) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139101174472877) (lf 136904298930391) (lf 3326223)) (node (lf 99517413531813) (lf 55531042054213) (lf 17114587355) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 1925327) (lf 16980484269)) (node (node (lf 97317584773261) (lf 123156577386536) (lf 97317584773261) (lf 97317584773261)) (lf 846777897163571348) (lf 8265082710607389065360) (lf 9372081034554964132026)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (lf 1432213954964701230) (lf 8255168603) (lf 3440925)) (node (lf 56628003282983) (lf 125907840311429) (lf 1013431976446263456) (lf 3457359))) (node (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 13758931085) (lf 17114718415)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 1531274456545771588) (lf 1720444884832075870)) (node (node (lf 999887088542466190) (lf 139652339056726) (lf 999887088542466190) (lf 999887088542466190)) (lf 17114325167) (lf 68725987057749) (lf 3195179)) (node (lf 26940786663433) (lf 127007486189767) (lf 13134568226422340206628) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 368675) (lf 57729796874249) (lf 131407143297191)) (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 14966972559) (lf 811091)) (node (node (lf 14429642899) (lf 13423370312) (lf 14429642899) (lf 14429642899)) (lf 16845856923) (lf 122610110881991) (lf 3416479)) (node (node (lf 1351717) (lf 2031851) (lf 1351717) (lf 1351717)) (lf 565315) (lf 12913288357382577635406) (lf 3326271))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 972891882211819656) (lf 1958123)) (node (node (lf 13892968591) (lf 876579) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 15101206735) (lf 2056315)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 136903762026697) (lf 3277079)) (node (lf 125906229469349) (lf 55531042021381) (lf 17114587343) (lf 3375433))) (node (node (node (lf 4899020807) (lf 3383707) (lf 4899020807) (lf 4899020807)) (lf 7449485359) (lf 5436448837) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416606375) (lf 5704933395) (lf 208915598884972)) (node (node (lf 103914386137229) (lf 14227955796) (lf 103914386137229) (lf 103914386137229)) (lf 12953575599) (lf 16846151899) (lf 3326245)) (node (lf 11745435815) (lf 8412670170696942895236) (lf 123709555343520) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 5436465223) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (lf 16711688377) (lf 186923151433796) (lf 14093884496544365527102)) (node (node (lf 999903581216882830) (lf 15772418144) (lf 999903581216882830) (lf 999903581216882830)) (lf 21475369022) (lf 68725987057693) (lf 3326251)) (node (lf 10920940892388331929636) (lf 127007083520135) (lf 130307497435301) (lf 3293533)))) (node (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 12101532530700077023240) (lf 130857387475110)) (node (node (lf 774704907479523460) (lf 138548935098396) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879653521) (lf 53331750412361) (lf 2056419)) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (lf 139101174472891) (lf 999917878962176150) (lf 3547567)) (node (node (lf 29139809902597) (lf 16913465468) (lf 29139809902597) (lf 29139809902597)) (lf 1614019) (lf 123710025162959) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 745551) (lf 68726792429645)) (node (node (lf 44531361882121) (lf 17046683683) (lf 44531361882121) (lf 44531361882121)) (lf 169328347856932) (lf 114912724066449) (lf 8523833435)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 9298023808194401697948) (lf 1117012018962530504) (lf 3408153)) (node (lf 125905692565637) (lf 117111747322053) (lf 1585320401457348688) (lf 3490121))) (node (node (node (lf 4899020805) (lf 3539327) (lf 4899020805) (lf 4899020805)) (lf 7449600047) (lf 6241755205) (lf 69826438291535)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 12416508055) (lf 14698586323) (lf 139105067180221)) (node (node (lf 846763051944411276) (lf 139652204838996) (lf 846763051944411276) (lf 846763051944411276)) (lf 140200686117039) (lf 1126021967331868826) (lf 3326247)) (node (lf 15503532199) (lf 56630151028807) (lf 1053968771944571074) (lf 3473749))) (node (node (node (lf 900812294115631238) (lf 138548129792016) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416572945) (lf 7449731143) (lf 16040960209)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280873) (lf 118761551708308) (lf 140203706269886)) (node (node (lf 12953329809) (lf 126459138850916) (lf 12953329809) (lf 12953329809)) (lf 106115691389105) (lf 68725718491165) (lf 3211569)) (node (lf 97318121824421) (lf 8486466157489772093634) (lf 1062975421309026468) (lf 3293535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14324d2c3e10a19 0x201a4d3c3e70b16 0x26ae3a089a99086 0x26be09189ad8b86) (w 0x3ec0dd833305a9 0x26c615682e68377 0x26ce07d81b505a9 0x143a4dac6b90de5)) (q (w 0x1a4c27649b789a6 0xd7c11549b98daa 0x1a4c379435586aa 0x26f642688129377) (w 0x1cf439087e50a25 0x14724e0c127137f 0x215c3f249c38b62 0x212a4e3c7b7138b))) (q (q (w 0x272e40289c9909a 0x15cc4e6c5c30daa 0x17400049cf8c7e 0x9c405c49d180aa) (w 0x2756353861a93a7 0x114c05080ad01ad 0x191c01683d4815b 0x1b1437084fd09fe)) (q (w 0x271439e49d789be 0x114a4edc50f13b3 0x143a4eec5a70b3a 0x1a8427f49df8d36) (w 0x1b824f1c6e113c3 0x134c27849e58d86 0x27a642b885493cf 0x27ae08083c70a01)))) (q (q (q (w 0x4f24f6c69b0579 0x23b24f7c2b50566 0x254a4f8c8f70c8e 0x8aa4f9c95d0c8e) (w 0x182a1a9c35306ba 0x14dc47349f58bb6 0x24024fbc8f511ca 0x27e648788ff0a6e)) (q (w 0x20143a6c84d0e99 0x27f636186e493f7 0x27fe3f288570fb1 0x28064bc8183121d) (w 0x280e3c488430e9d 0x1e7215cc2b90292 0x211c3e24a05909a 0x282619589fc940f))) (q (q (w 0x2154505c8571005 0x1a72507c5c5141b 0x8aa34ec721107e 0x1ab44bc483f86de) (w 0x284e42187889423 0x1faa50ac3610df9 0xbaa50bc823107a 0x1a5c2f84a1986da)) (q (w 0x28761b682e69437 0x201450fc84d0fb5 0x288e32385f89443 0x202a505ca0b0fc9) (w 0x28963d1880b901a 0x244a513ca050f0d 0xfcc2904a29943a 0x28b642187dc9457))))) (q (q (q (q (w 0x28be0a484f50e9e 0x1bba518c5a30a3d 0x21344024a338d26 0x28de1df84fc946b) (w 0x1b8a277c4d309dd 0xab450e4a398d86 0x28f61fa85229477 0xb0251fc8570f35)) (q (w 0xdcc520c79f1426 0x15442a585c09487 0x1546148822a8a97 0xd3a522c3bf0a09) (w 0x291e34a82a70dde 0x1ce2524c6470dd1 0x1c743a847118e22 0x1dd440087ca8e73))) (q (q (w 0xb3a3a8c21f0882 0x293607c8a4b8562 0x3a527c0f9001d 0x6bc16a4a5187ea) (w 0x295619586e494a7 0x1dde10f87150eed 0xbaa52bc4dd09fd 0x1b9252cc35903ba)) (q (w 0x1b1c1154a5b866e 0x1cd6420873494bb 0x8aa39dc7150e75 0x21343c34a5f8476) (w 0x24c6498800e94c3 0x1e32531c64d0dd1 0xafc532c7e1101a 0x20f43ef4a6789e6)))) (q (q (q (w 0x17c42798a69902e 0x29b651085c694d7 0xbaa537c2b5001d 0xd941154a7183ae) (w 0x29ce51f885486cb 0x289c1be4a7586f6 0x29b653684f694ef 0x1aba53cc80d0fc1)) (q (w 0xe8452842ff85fe 0x29ee31e86e894a3 0x1bca53ec8571039 0x191c3424a7f8d7e) (w 0x2a0e362855e9503 0x87a542c69b09e5 0x124433e47758eea 0xfdc53782e8950f))) (q (q (w 0x4dc2af4a6f83be 0xa54347413789ce 0x26ec2874a898c9e 0x2a362bb81489517) (w 0x213a547c29d0425 0x210c4274a919426 0x2a5654886d89527 0x1b62527c101149d)) (q (w 0x9d41be4a978aee 0x2a6e31e86889533 0x212a54ec79b06ed 0x2a7e1bb8a05940a) (w 0x1e1c550c84d0ec5 0x1d94421879e9547 0x15662ac85b8954b 0x2a9e0ba816d091e)))))) (q (q (q (q (q (w 0x1aaa554c3c50bf9 0x12f421c4aab8d9a 0xaea557c3bf155b 0x1aca54ac577152a) (w 0x2ace29b8ab185e6 0x5da55ac5370d59 0x281c41a4ab785b6 0xd2c55cc6650882)) (q (w 0x2af642187e89577 0x2b062868abf90b6 0x201c3ddc8430f75 0x1714562c41f1587) (w 0x2b2636186f8958f 0x1c22565c2630d19 0x43b88acd9082 0x2b4619a822a959f))) (q (q (w 0x2b42569c8430ec9 0x2b343e34ad18646 0x1b5a566c4410002 0xc4c3674ad58c7a) (w 0x2b5e15a86ab05ce 0x1b6256cc6a30e01 0x2b762e38adb9396 0x17ba56fc8410f8d)) (q (w 0xab41684ae18d22 0x2b962c6850c95c7 0x2b9e3ed884d0f71 0x157a574c0730429) (w 0xce41154aeb826a 0x6842f84aed864a 0x2bc650686f295df 0x3ca389c7150e25)))) (q (q (q (w 0x1a5c2f647158562 0x204c57ac4ed15e7 0x8aa409c7170fb6 0xb4416783630486) (w 0x1aaa57bc2ad1362 0x27144244af98566 0x1fb640687ec95f7 0x8aa525c0f51495)) (q (w 0x200c2e14afd8566 0x143457fc7e50e42 0x2c0e2b784d31603 0x16e42aa86c50d55) (w 0x2c1e2b884f0960b 0x1b1c22986590455 0x2bb437486e50d8a 0x2c2e31e86849613))) (q (q (w 0x1e1a586c6b90db1 0x272c2e34a35946a 0x2c3e1a8838c9397 0x1432588c4250d19) (w 0xdda589c7210fca 0x17e2512c5c3144a 0x2a7c36c4b158c92 0xaf45138376962f)) (q (w 0x121c3288452944f 0x2c661d0868d0d0e 0x170a58dc6510d09 0x109458d4adb95b6) (w 0x1ab411585170a76 0x18ec36486cb08a6 0xb6c37f86fb091e 0x2c7627585bb0742))))) (q (q (q (q (w 0x2c7e34682410d09 0x185c0f28b1d0d5d 0x2c8628b86f8963b 0x2c8e37f85170d59) (w 0x196a592c52b0d59 0x1ab2593c685163e 0x10943424b299622 0x8ac3568b290482)) (q (w 0x123c31d86cb0802 0xe84594c6ff0df6 0x2cac16d86ae9657 0x185c026850703ca) (w 0x2cb616d8b229657 0x98c597c6cb0455 0x123c3468b1f0df2 0x25a429b8401090e))) (q (q (w 0x1abc3568b2d129e 0x1341d08b1d1656 0x281436b4b1d8c2e 0x240c598c37d1657) (w 0x1a1413a863d05ee 0x100424386b90d1a 0xe844b7894f0a6e 0x2cce3568617009a)) (q (w 0x100459ac4870d19 0x1d2a59bc3a11622 0x15dc0a2850d138a 0x4cc355888909a2) (w 0x8ac0bb812b062e 0x124c243848f163e 0x240448685370802 0x1d2e35683db0742)))) (q (q (q (w 0x2ce643481791115 0x2cc254cca990d19 0x2cee34282750c7a 0x2cf630b84870d1a) (w 0x10042128b3b1621 0x185c02683a1167a 0xb6c16f82d70e96 0x13435c858d03ca)) (q (w 0x1ab459982f70c2a 0x272439f474b8c2e 0x22842bb81290dba 0x98c115863d0266) (w 0x26743468b1f0d0a 0x1efe40687be9623 0xb7c55b4b338ed2 0x121c24780691622))) (q (q (w 0x14dc200894d0926 0xe843a588dd12be 0x1d2e3568617009a 0x1343a58203166d) (w 0x5c23a5c6ad0c2e 0x1cfc0944ab782f2 0x212c59dc7171623 0x1a1c31e86d7167b)) (q (w 0x1d1e38f8746967f 0x1ae459f4b418252 0x1c643a08128967f 0xdf45a2c79f1687) (w 0x185c59f8275168f 0x24ec0ef88cb00d2 0x2cfc17b8900967f 0x1d2c1f98b2512be))))))) (q (q (q (q (q (q (w 0x2cfe2d6851e8e97 0xd4a3a5cb1d0e95 0x2d261c98391065a 0x1d2c3574b4b82f6) (w 0x2d361d784ec8e97 0x13dc5a7ca2d109d 0x17f431e83a70daa 0x1a4c2784b518bf6)) (q (w 0x213c3f08b538db2 0x1e243c687190e3a 0x1c2c38480008e3b 0x6845a889888f13) (w 0xaf41608695032e 0x13c23f0c56f0e3a 0x213c34d87190fba 0x2d5638e86d9057a))) (q (q (w 0x23725abc2f70d5d 0x2c740ef86150fc2 0xbdc35a47e18e96 0x13c44ff8ae496b3) (w 0x2a843ed4b5b89a6 0xebc31484f703f2 0x114c366822a9543 0x1a34343846b0c96)) (q (w 0x9a4131838a96bb 0xafc34d84f096bf 0x4a25b0c7870fb6 0xd6417349ad935a) (w 0x1d2c2b78b5496c7 0x1a123f0c7e10d72 0x18f42f38419093a 0x1c643dc884f0daa)))) (q (q (q (w 0x13dc3ed87dd0e2e 0x65c5a888d1075e 0x1f762ae80f28bcf 0x7d25b2c2f31181) (w 0x2d7438d82750ece 0x1aac47981290e86 0x1a40f282d705e6 0x14ec28a83f916ca)) (q (w 0x16ec1d086ad0d5e 0x13ac30a8617039a 0x10243f0874b03be 0x23b40348aa096bb) (w 0x1072550c2f31182 0x11ac32d4b6595ce 0x1aba5b3c6870d1a 0x15bc0e68b5d1542))) (q (q (w 0x2a863f0874b03be 0x23e45aec2f30d5d 0x2dae034812896d3 0x1ae45a84b6d91ba) (w 0x1f6c38b873f16da 0x15bc2fe83a709ee 0x2dc6314841c96df 0x23b25b9c0691621)) (q (w 0x1ae42f34b7585e6 0x1c5c39f8b7316da 0x2dd41d784f70fb6 0x2a840cb8b6f0d5e) (w 0x15bc30a861707b6 0x1f8458e874b03be 0x2a8609981708bcf 0xfcc474858d1605))))) (q (q (q (q (w 0x1abc17983db11ca 0x179e3a587e10bce 0x1abc2f382f311f1 0xf4a2f3cb1d0fc2) (w 0x2aaa3a5c02f08d2 0x8ac22987e189c6 0x2c0e31a864b0c92 0x23b258ec06916e1)) (q (w 0x20ea5b6c8e5075e 0x42c0914b6f8eee 0x2dd613a837a96e3 0xb9a5bbc49d0d11) (w 0x2c0a5bcc1e515fa 0x192c0f28b7905c2 0x112456b42e18c6a 0xbc00783d3088e))) (q (q (w 0xb8617085f90bf6 0x1d92224c2ad0599 0x1c7c3b547659352 0x26a60ed822a8ed7) (w 0x8aa56bc13302b9 0x1c7c3c74b7b8266 0x1e3e567821e8e3f 0x2b8a567c1bd0891)) (q (w 0x2b0c2e34b7d85e6 0x65c1d385fc96ff 0x2e063ed8b6109ee 0x1a5438ec71d0579) (w 0x2e164608b8396aa 0x13c23b8c771043d 0x1a442f64b87969e 0x2e2e034841c9713)))) (q (q (q (w 0x8aa5c6c7c70881 0xc841154b8f8636 0x1a4c36c43218666 0x1f6c42584ed1723) (w 0x2b0c20c4b938e2e 0xebc5364b958b8e 0x1b0c59086ac972f 0x2e664a6894b1643)) (q (w 0x2be2596cb2d0d5d 0x2c7c131822b0d8e 0x2e5c24e8b9b8d1a 0x26744c486ad0a2a) (w 0x2e5e5cc8b2d1346 0x1ef438d87430251 0x2e7e314841d173b 0x2c240ed88dd00d2))) (q (q (w 0x26744c488a1075e 0x15c41ed83a11346 0x1b242d78aea9743 0x2e645968ba09747) (w 0x2e661fc83f30c2e 0x2e5a5d0c0510251 0xfcc30a86171732 0x185c59689a2972f)) (q (w 0x2e6632385fa965b 0x2e963c3884d0e7d 0x2e6c323874b0bf1 0x2c8428a899d1732) (w 0xe845cb8b2d0d5a 0xfcc27586150c2e 0x2c864de87b88e97 0x1f6c596ca85057d)))))) (q (q (q (q (q (w 0xac1674b978f0e 0x2ea6010807c974f 0xb3a5d5c84d172d 0xc043574bad8486) (w 0x2ebe41e87bc8603 0x2541274bb18e86 0x2ed657384f29767 0x218a5dbc2f30891)) (q (w 0x171a5dcc06900ca 0x2ef60948bbb9356 0x17ea5dfc2f31361 0xe9c2794bc18caa) (w 0x2c6411e86e89787 0x1b1c229822b0cb2 0x1aac31d86598d8a 0x185c35783a105ae))) (q (q (w 0x2f160f283f90c2a 0x2f165e285150d59 0x1cfa5e3c6950de5 0x2f2e2798bc9943e) (w 0x2f3638287030001 0x261c0cb8b030bf5 0xf6c1d08b1d172e 0x261c58185f8972f)) (q (w 0x1ef45cb83a7075e 0x1cfc3a187170e36 0xbcc16b88f70252 0x2e7a38dc0690742) (w 0x14541708987075e 0x1a438d86b30a36 0xe840ef81e511b6 0x13ac30a804d07b6)))) (q (q (q (w 0x252c3a586eb07f2 0xb862f38bc507e6 0x1f94390873d0245 0x1d2e39e81268e37) (w 0x1e123dec7e50e42 0x20f43b34b03938a 0x7d45cbc7430ecf 0x1bfc4d14b9f8252)) (q (w 0xf6c2868ae50b0a 0x1e141604bc58c2e 0x2f145e7c7e50e42 0x14425e2c4d305b6) (w 0x7c41be49d993b2 0x1c5c39f879d0252 0x17f41d384f30fb6 0x77c46d81a1130e))) (q (q (w 0x2f140cb84d30c2a 0xb844b68b5d11ee 0x7c417b891083e3 0x15c42e141f18d5e) (w 0x2f460858512978b 0xafa5e9c36d0e01 0xd1c5df4bd58e3e 0x18ec5974bd78216)) (q (w 0x13c45e48122965f 0x63c0c982be97b3 0x1b242d7870097b7 0x7c62f381f097bb) (w 0x2e045b081a112c5 0x1d06421874096c3 0x2f7e0918b818f3e 0x2bfc5724be186f6))))) (q (q (q (q (w 0x134c5ec4be38b1a 0x2f9e36186fa97cb 0x5c25f4c4d315c9 0x3c0838031019e) (w 0x114c0e2855b09ce 0x19343238b091736 0x2c7c34282a30c6a 0xb5c5f38b050d1a)) (q (w 0x77c0f282f305b6 0x185c02683a10216 0x109c21286af0c2a 0x1ab429d83ef0846) (w 0x16ec27582e103e2 0x21345b040cf86e2 0x224c09185710e7e 0xbcc4668b0911d2))) (q (q (w 0x25a435781df03ca 0x41c2698510820f 0xf6c1d087e5019e 0x1ab429d83ef0c2a) (w 0x16ec27582e103e2 0x2c2458388a0819f 0x2f9c4b7899d09a6 0x41e35781e505b6)) (q (w 0x213631a863b0dc1 0x2c1615f86950ddd 0xeec22081a108f6 0x1c2c42d87a90f8e) (w 0x1c0c38487190e0a 0x1fa42e2856d0ac2 0x43402e89d109e6 0x134c5f4858d17c6)))) (q (q (q (w 0x220c445889b110a 0x2c1a381c893110e 0x1634474870593da 0x4a438185710b86) (w 0xbcc4268b090246 0xe8408381df03ca 0x1024357861707b6 0x7c4356853b07de)) (q (w 0x1cf42dd84eb05c2 0x1c8440187d90f0a 0xbdc48140cf819e 0x244c16d8be6820f) (w 0x2222381c6af16ae 0x24340f28b09160e 0x1f9439087d905ee 0xe8408384d317d2))) (q (q (w 0xf6c30b87030d5e 0x1ab429d83ef019e 0x16ec27582e103e2 0x7c629b8400819f) (w 0xcea170c3a1129e 0x2bb418687038496 0x2dba384c6e50dc2 0x1bcc12f86650692)) (q (w 0x2cdc356470b8dde 0x1c6630b804d0a0e 0x1f1e0948ba5057d 0x5da3f4c05f0251) (w 0x1c265cd86a10e12 0x121c24782db05be 0xe84200844f0926 0x1f92426c04d0a0e)))))))) (q (q (q (q (q (q (q (w 0x1344572837d147e 0x10944ac895f1736 0x18541ed884d0a6e 0x2f9c17986ad019e) (w 0x185c35781e505b6 0x1c2238cc71904ea 0x1c262498487091e 0x240448685370802)) (q (w 0xbcc16f82db0e32 0x185430b804d0742 0x79435786ad019e 0x14dc4a747198a0e) (w 0x1964355484d87e6 0x256429d83f90a2a 0x185430b85bb0742 0x25a4384451585ae))) (q (q (w 0xb6c28a852b05c2 0x1c6442682f305be 0x185430b804d03ca 0xbdc35786ad019e) (w 0x2f5c4dd42e18d5e 0x1f9442a8ae50a26 0x14dc35945158b1a 0x77c2f388da8cb3)) (q (w 0xf442fe470985c2 0x100430b8b348e33 0x2c94131804d0742 0x2e04093484d9566) (w 0x240c03489d186fa 0x2a940fa4a3f927a 0x244c4a6837d00d2 0x2c2603481269567)))) (q (q (q (w 0x1e6c584837d13f1 0x2acc28a87210e7a 0x196c3448275147e 0x1384085800f0382) (w 0xc2438086ab177e 0x123c115831b061e 0x1004221844f090e 0x65c121852b0a6e)) (q (w 0xab45be86b3059e 0x293c384884d05e6 0x1340e683db0742 0xb8406786150c2e) (w 0x1c5c42586d48a2b 0x21362f3895c8e13 0x145617080cf0a2a 0x7e251fc0631381))) (q (q (w 0xe22527c1a10c52 0x33c4264ab382f6 0x4c40ad40cf85c2 0xaf434a86d8909b) (w 0x1c5c3c3884b166b 0x2cde3ce83769097 0x171254dc2751535 0x49a5b0c5131416)) (q (w 0xa6c06c4b6f9762 0x17145058ae49737 0x2f5e1e885049763 0x1f943c389ed15c9) (w 0x1cf439f87210e2e 0x1c860348a4e8e2f 0x1e1e466858d11b9 0x1f9627082b50d55))))) (q (q (q (q (w 0x1a458e8b33149d 0x2fae09880f29667 0xd9c3804bed81ee 0x268c38b812897df) (w 0xb6c46d86ff00d2 0x23dc4b6894b05f2 0xfe41f785e70d5e 0xb8430b83db091e)) (q (w 0x2c940f842e18a2a 0x203a0f8c3a10d5a 0x1e3459a45159682 0xb840f845e790a2) (w 0x1d82067c04d019e 0x4d40ad41f190ae 0x1c5e26e851e85c3 0xc5618b83150d55))) (q (q (w 0x1fee2208a070ff5 0xc3419e4a078b2e 0x2cd63658bee867b 0x14425f7c26b0171) (w 0x9fc1be4bf18216 0x2e3e1938b8e97e7 0xcfe19f82230689 0x79416d8b231651)) (q (w 0x1abc30b804d0742 0x2c8e29c86ac868b 0x1f6a594c3af1665 0x2cce27987db9676) (w 0x2a8c0fa4b3b874e 0x2cec2fe81970582 0x1a44af868d04ea 0x2ca44c488dd129a)))) (q (q (q (w 0x257c4a684d3090e 0x14d429c896f0802 0x2d7447c86ad0a5e 0xd144be81df11ba) (w 0x1341d083db039a 0xd1606786170c2a 0x13b230ac5a30b9d 0x2a8e1d786dd169e)) (q (w 0x1402594cbdf06f9 0x15f438e4b3b89ba 0x2f7e42b88108e3b 0x17ba5aac57d16a9) (w 0x1b625fac2bf0d32 0x2fde2be89e7169e 0x2fe6346846b0d0d 0x2fee1fc83ef0a75))) (q (q (w 0x1bda5fec06903f5 0x182a5ffc60b0d22 0x300e2888c018d2e 0x1ac2602c57d13cd) (w 0x8ec1664c078a5e 0x302612086e30d46 0x36a605c28d0721 0x15f42784c0d815e)) (q (w 0x21565ef8854981f 0x1ac25efc84310b5 0x177430e4c118a6a 0x2b9e57384209827) (w 0x1b5c549ca931029 0xab45d38bb6982b 0x138c2cc851c974f 0x45c2728520982f)))))) (q (q (q (q (q (w 0xebc50d84f29833 0x26dc4ff84f09437 0x1a4031886c9837 0xc74196822a983b) (w 0x307e2d486fc863b 0x1aca610c2990725 0x2e1c36c4c238a72 0x28a25c3c6b90afa)) (q (w 0x71c1664a298216 0xba2612c223055e 0x24c2613c04b009a 0xb3c22480e50056) (w 0x9140b04c29855a 0x197c33087509857 0x30be2ee861a985b 0xf844f389ff0a21))) (q (q (w 0xc745874c3189a6 0x2d2414c828d0456 0x2d261468b8e961f 0x1b6a610c3271841) (w 0x18fc27a8c33969e 0x210c40a44f5876a 0x30d653485ec902b 0x27725efcbdf1041)) (q (w 0xd4a4eec8e311e6 0x30de1c683930532 0x13ca411c83d1045 0x30e620484d316da) (w 0x175261dc4b70ba9 0x207261ec4b70b3e 0xf6c31041f183e2 0x20f440b481d8cba)))) (q (q (q (w 0x30fe1318390902f 0x1872620c0af04e5 0xe9c2394c4387b6 0x4cc18c4c458c7a) (w 0x31261ad82e4988f 0x1b8a38bc5270e2d 0x99452f4c4b8c8e 0x3136021861c94bf)) (q (w 0xb3c16a82af14bd 0x1a7c37d4a5f8726 0x31461aa8c0a989f 0x1be2629c6a70599) (w 0x131c3464c558cd2 0x1c4e389800098af 0xb9262cc0670841 0x2e3a61fc357187e))) (q (q (w 0x316e1c9839106ae 0x5d262ec81f0c19 0x2a406d4c5f815e 0xd961b5836498c3) (w 0xb42631c2270681 0x9b41724c658382 0x26c413482e898cf 0x1b1c1158c69855a)) (q (w 0x31b62ed860c98d7 0x10725d6cbad05a1 0xc3c3554c6f976a 0x1e963d387a498e3) (w 0x372639c3651361 0x9c0b04c75899a 0xf842ed860e98ef 0x2afe55f850e98f3))))) (q (q (q (q (w 0x21f257bcc6915ed 0xd6c4d84c7b84fe 0x31fe058849a98fb 0xe42640cb2f0df5) (w 0x412641c18306a6 0xb92642c0090006 0x210c4104c878092 0x8ac1ab8c0a9043)) (q (w 0x17e2421c32f063e 0x8aa605c6490782 0xd0a644c32f063e 0x18621a1c221044e) (w 0x134c60d4c8b8bba 0x323635c86f09837 0x1bfc37e8671165d 0x110456f87aa991f))) (q (q (w 0x20fc6474adf8776 0x30da41fc669166a 0x17fa5a4cc5b1692 0x32463708c5b8d3e) (w 0x2cbc11583670df9 0x1a8c31a86e29927 0xcac1c682cf14be 0x252c1d7898694bf)) (q (w 0x9c12281c6992b 0x274e24c89d2992f 0x1b3a5f7c04517dd 0x18dc33e46cf8c76) (w 0x101e1d084068cfb 0x100a1ffc3a107fd 0xe942ef44038742 0x10061d084008bbf)))) (q (q (q (w 0xf62274c3a309d1 0xe7c1e943d9873e 0xf561cf83d487a7 0x10121ebc39f07ad) (w 0x18d432d44058742 0x2a1e31b8a868cb7 0x191263ec2ef18f9 0x18b432146458c5a)) (q (w 0x74e0c881d28c87 0xaaa0eac19103a9 0xe5c1de42ab8326 0xeee1cb83ba877b) (w 0x6aa1f5c39907d5 0x18bc33341ab831e 0xee61cb83b88ccf 0x6b2332c62f0cc9))) (q (q (w 0x46452c41ad831e 0x2e9e1798ba694b3 0x302263cc62318f1 0x89458c4c09866a) (w 0x13d62bc84f49633 0x29ba4ebc45113ad 0x18bc6164a6f8742 0x2b600580ac985b)) (q (w 0x2387c70f0001 0x1c3400047078e0e 0x1c363b6821e8003 0x87a3b6c76f043d) (w 0x1de411c421f8ee6 0x9863bd82608473 0x1102155c7830555 0x1f14220476f8f86))))))) (q (q (q (q (q (q (w 0x1de63e484408ee7 0x11023bdc7cb0881 0x1f3c24244418f9a 0x154e3f88552890b) (w 0x154a130c85704c1 0x20f4398455390ae 0x8e641e82388e63 0x1d12242c83d0909)) (q (w 0x1e9c3a94745901a 0x1cce3d387328ea7 0x1c323c1c8450f21 0x21143b7470d908a) (w 0x1c1e42387068edf 0x1dca3b6c8470ed9 0x21043aa4773908e 0x1d6e420875a8eab))) (q (q (w 0x1eca3c8c8410f55 0x210441447a79082 0x1eb641c87ac8f57 0x87a000c8390001) (w 0x20e43bc421f9072 0x1cb6400872c8ef3 0x1eba3a4c8010e91 0x20043da47af9002)) (q (w 0x1ed640087d48f67 0x1ffa3e1c8010fed 0x200438747c59002 0x1dee400877a8e1f) (w 0x1cba3cbc7990f2d 0x1e643ab472f8f32 0x1d7e3cc875e8eaf 0x3a394c7990e51)))) (q (q (q (w 0xe8c007444b8896 0xe7e1cf800e8747 0x3a3ccc92d001d 0xe840074395872a) (w 0xe961d2800e8743 0x3a222c445001d 0x231c007445188a2 0x1f2e493800e8f93)) (q (w 0x3a3e6c917001d 0x23f400747cf9236 0x1fc649a800e8fab 0x3a3fbc939001d) (w 0x24ac00747ff923e 0x2036491800e9003 0x3a414c8e3001d 0x2234007483990d6))) (q (q (w 0x360068452801f 0x114a003c00708a5 0xbd452c400b8016 0x20f65bc82ea88a7) (w 0x2b2420c44713ad 0x6845fa40ad8006 0xaa4153878e908b 0xb0415e819f108f)) (q (w 0x2c006893090af 0x10e2435c997000e 0x1872446c4c70792 0xa5419d48c783be) (w 0x1ba4370868f0d8e 0x130434248e38c8e 0x92c37248fd8c92 0x2eb41a082ce922f))))) (q (q (q (q (w 0xb9a48dc6a30d96 0xf84477491f86ca 0xf8c3c4492391ca 0x249e287851309b6) (w 0x24ae15681b505a1 0x28ba496c4b70b99 0xe4249ac3b7010a 0xac166493986ae)) (q (w 0x296661282af13af 0xe3460482650456 0x58252fca5f0726 0x13545664b79992e) (w 0x2f2427b4bf589ae 0x15c4612c1291793 0x2dfe5bf8420992f 0x2fd264cca1f09ed))) (q (q (w 0x16142924c9b80aa 0x287c54282bc993b 0x90452e4a8594c2 0x1e3a64fc6e90dca) (w 0x1bf23c7c1cf03a2 0x4744d84ca18d86 0x297e1958a5e9947 0xb3c0158247038d)) (q (w 0x1ba437286a3059a 0xabc52c82ce994b 0xa5c145822a94b3 0x29fe2c48a7e852f) (w 0x311a653c6a10a41 0x161437c42af855e 0x63c0fb4ca98cba 0x1b1418c4cab8322)))) (q (q (q (w 0x21ac11581310562 0x2a405880af1262 0x36c0478097012a 0x2baa656c99701ba) (w 0x32be36285ad09c6 0x252425a84bf10d5 0x32b60288069195a 0xac4272811501e5)) (q (w 0x1cda658c0f50262 0x326a39bc1110002 0x15c409484f100ba 0x32ce08e8b629937) (w 0x13b265ac2ad05de 0x16242e14cb78ac2 0x328265dc5611973 0xbbc2244cbd8b6a))) (q (q (w 0x27a44dd84f0997f 0x170c4028803143e 0x330e2d5886a9983 0x3282662c6c70dc9) (w 0x159465c4cc786c2 0x332623780a09973 0x332e43381791111 0x270a666c0ff09fd)) (q (w 0x16b443549c387da 0x47428f8ccf8b66 0x334626e8529146e 0x1c005800d0fa9) (w 0x1a41d7842099a7 0x1c00587f699ab 0x1d406e47f7933a 0x1bc6304cd7811e)))))) (q (q (q (q (q (w 0x33661b0838e98c3 0x28f266dc2ef05cd 0x15bc2e34a3d8236 0x11bc01483d499bb) (w 0x337e07f81610a06 0x13fa670c6330da9 0x1aec5034ce38a52 0x1af436c4ce58db2)) (q (w 0x335c630893099cf 0x338e26e8ce299d3 0x46c4984ceb81fe 0x95c3784ced822a) (w 0xe5c2764cef84aa 0x19743454cf18736 0x33d615682d299e7 0x191267bc11d0a41))) (q (q (w 0x33e6316876f105a 0xa0e141870d0ef9 0x12b43e8c76f0fa1 0x33f6119864499f7) (w 0x33fe15682ef059d 0x340626e85290a3d 0x3282620c3691881 0xe5c58e4d0386da)) (q (w 0x1cec2204d058732 0x342631885ee9a0f 0xd6c1c58327191d 0x18b46704d0b85de) (w 0x18fc1da881299c3 0x343e0bf8cd89a1b 0x18fc22b8b890da9 0x178e2f1869c9a23)))) (q (q (q (w 0x4a2689c03b0c1d 0xed45fa4d1580ba 0x345e67884f109ee 0x11f468cc4810c15) (w 0x34761958cfe9a37 0x1a32689c0391a25 0x176c2f64d1f8cd2 0x348e03481f89a43)) (q (w 0x1122692c49f1719 0x12b2693c2ef0656 0x17ca21fc43f087a 0xbb22f9c45f08ca) (w 0x193c1a94d29823a 0xb4c35186e49a57 0x33f43bb88329a5b 0x18bc3774d2f8c5a))) (q (q (w 0x1b043794d318c66 0x11942f64d338692 0x34de33486fe9a6b 0x344a69cc4cb0d11) (w 0x13742814d3b8bb6 0x34fe034841e9a7b 0x17146a0c47b0ddd 0x18b46844d438b1e)) (q (w 0x351632086d69a13 0x178a6a3c34906ed 0x2e2436b45e38da6 0x336e1568cda9713) (w 0xe7a6a4c49f083d 0x12a42104d4b805e 0x19045708d449a9b 0x5e42948cde9a9f))))) (q (q (q (q (w 0x337e26e8337199a 0x1f2a071c0e309e1 0x3546003800d0016 0x1c026a9c2330db9) (w 0x14a45154d558cd2 0x1d140914d5789ba 0x1d0c3b381fa9ab3 0x2e5e5cb81fc9ab7)) (q (w 0x19a430f4d5d8252 0x35863488d429abf 0x358e26e80ff0a05 0x334a5bccb7919e9) (w 0x15468b490d921a 0x153c2f586d499a7 0x1e245fa8b8d09da 0x7f40fd80e30072))) (q (q (w 0x34546708cd3024e 0x19922a7c47919e2 0x1ca43eb4cd3906e 0x1ca622e808d095a) (w 0x2b22678c6c10de1 0x193c51c4cf58cde 0x3626b3c3351acb 0x126a6b4c0b10976)) (q (w 0x2c425d866b07f2 0x341d04d6b8b66 0x323c14c838e9adb 0x190a6b7c36102f6) (w 0x19926b8c77b1062 0x18f43474d739076 0xe3c695868e9aeb 0x35de3388ad09a57)))) (q (q (q (w 0x35e613b827b0ee9 0x35ee33681e50c35 0xd6c6858299191d 0x1c00587fe9a17) (w 0xe2a4b4c969001a 0x21f26bec2ef06b2 0x2e7421084a902f2 0x358c1d381eb16f2)) (q (w 0x13fc294894900d2 0x15dc44e80ff09ba 0x2de62b7895b12d6 0x2b0e2e28ac30841) (w 0x16d408e817918bd 0x26841b5827f10fa 0x25ac2bb889d121e 0x36063d28d469aff))) (q (q (w 0x163c21087510f82 0x360e2b185730b7a 0x36163cd89e90de5 0x127c3a883491a8e) (w 0x35fc35c8d831586 0xc841288b4704f6 0x14a44a4806916f2 0x3fc6b184ff074e)) (q (w 0x158c4ad889d09ba 0x22ec2b785770ae6 0x25ac4978997132a 0x5e46744b79921e) (w 0x132c6c1ccb11aff 0x361e13f887d04ea 0xdda6c4cb6b1291 0x87c3ca8d8b869e))))))))) (q (q (q (q (q (q (q (q (w 0x20143d289c919ce 0x265445d85c7101e 0x256a6c6c27b04ee 0x1d1c5168d011936) (w 0x1b64429884f023a 0x265445d8a070d76 0x326e2c2896b125e 0xc1c2cb87c51af1)) (q (w 0x1e943a98377028e 0x18fc22e86dd10a6 0xdf2183c479087a 0x363e40787c58f4a) (w 0x1e541a74d918b8e 0x5c414d8b7a9b27 0x2dee4cb817919d2 0x19a429286a50c31))) (q (q (w 0x18c5a34d9587e6 0x34343ce837c9b2f 0x34044f58cec9b33 0x153c4ad84dd0a52) (w 0x27243a08ad31a22 0x1e743cf8a1f137a 0x25ac45d894906fa 0x2d1a2a7cd910b0a)) (q (w 0x36346c84d1180d2 0x22741838c9a9b1b 0x25ac4ca88bb1b0e 0x2cf436c430788f2) (w 0x1a42518a070d76 0x24bc4ca83071292 0x3392183cd8d08f2 0xdf4251879d1392)))) (q (q (q (w 0x363423c83070a9e 0xc1e4c2892f132a 0x1e5440787a51b15 0x27246738277043e) (w 0x22ec4ca85c3100a 0x170a2a7c30704f6 0x1a45a047959b1e 0x153c3ca4a079292)) (q (w 0x351c3a84307860e 0x20143d28d0d0a9f 0x205457a4b3d901e 0x115c36a884f145a) (w 0x2cf42e38cfb0c7e 0x22ec4a48d0112b6 0x205635c892f132a 0x203c1d587a50a9d))) (q (q (w 0x16242c785c716fe 0x339c5028d468a9f 0x1a4251854e95eb 0x9dc13d88150ea2) (w 0x24bc4ca88bb04fe 0x16242c7858515ea 0x36646cb8cfa8a9f 0x363c68085c712b6)) (q (w 0x161449789951292 0x4742a785890b1e 0x4742a78d1112d6 0xc1c35c8adb12d6) (w 0xc1e487898516f2 0x22722a7c3af1849 0x15bc2bb895b19d6 0x2cf634f8700902b))))) (q (q (q (q (w 0x357c6ca861905c6 0x2c325bcc3f30cd2 0x35e41be879d1392 0x19ac43584550ef6) (w 0x149435284e30c32 0x2bd42c78589023a 0x22ec2c28b791342 0xfcc487892f132a)) (q (w 0x16d45bc4af5902a 0x20144e48b0d1342 0x18944c78af50b86 0x26143148949102a) (w 0x147a183c96b060e 0x47c290481599da 0x3e427f4af587ea 0x27ac57a893116f3))) (q (q (w 0xefc2184c9b89ba 0x16ac01f886b097a 0x13744e1851d0a42 0xd9437e4ce587ea) (w 0x13ca675c6c31ace 0x13742924d01943e 0x33541ed895b1a1b 0x16f45a087c1083e)) (q (w 0x252403489850c52 0x2b142e34d8b8b0a 0x36360e8860e958b 0xd246c7cb4506ed) (w 0xf6c56284a30ea2 0x265445d84dd0a4a 0x1a44c28629125e 0x13b26c8c27b04ee)))) (q (q (q (w 0x148c26883db16ca 0x256c2a183af0a3e 0x36445a34b659292 0x162408e8d8b16ca) (w 0x161467589a10b1e 0x267c48789970b76 0x1a44c28629060e 0x27f25b2c96b1292)) (q (w 0x359c1b28be71aee 0x362e4cf8d77932e 0x1b046c2cd8506ed 0x7e26c8c7510692) (w 0x36563b582ed039a 0x36442b28cdf1139 0x171266fc459093e 0x22ec66f8d918a2a))) (q (q (w 0x21f44cf892f132a 0x268413b827b04fe 0x243c4a480691b16 0x2d0442f86f299bf) (w 0x127c3a883490d82 0x15b42b083af1586 0x9dc13d8cdf12b6 0x18a449789951176)) (q (w 0x26844a48069130a 0x1a45a3890f1b16 0x26b2360c90f1292 0x34cc3a84ac380d2) (w 0x337e26a84ec9683 0x25ac5b286c11359 0x1b064a48069060e 0x2d963a0879f06ed)))))) (q (q (q (q (q (w 0xa3c5bd83630455 0x132c0bc8ce90536 0x9fc5a34b7b932e 0x21f4674c063168f) (w 0x15c444e8cb116f6 0x33444ad811d0b0a 0x4746588b7a9a67 0x38422e814296f7)) (q (w 0x48c2e3873719f6 0x287c3a38753100a 0x2dec44e8d170fc6 0x17402a806310fa) (w 0x25ac49789951176 0x325c44e41438812 0x21f467d8b7b076a 0x325e204892f132a))) (q (q (w 0x365e1e1809b08e5 0x2d1c64b4d998c9a 0x256c6998143177a 0x16142c7858919a2) (w 0x14a464d414392d6 0x325e13a8d82968f 0x29743734c9b913a 0x326c1be4a5d851e)) (q (w 0x21f4265880f0f4a 0x325c43e4c9b80c6 0x29cc37a4c9780c6 0xa6c52e4d3386f6) (w 0x5e46678cad0c9a 0x265c1a38b7b195e 0x297619b806310fa 0x171423d8c971a65)))) (q (q (q (w 0x18c43e84cb1936 0x256c2b8889d14ba 0x2d025bdc99f168e 0x27a41bd827704f6) (w 0x171440788030f4a 0x227452e8b7b19f6 0x22ec2b0856d0ae2 0x10244cf892f132a)) (q (w 0x29760318b4712b6 0x13c409184d70e6d 0x201450f880f0e8e 0x17402a8a5d0b86) (w 0x26840a1892f1176 0x256c48783071b16 0x26144b586c1168e 0x2dee3a38d1494bb))) (q (q (w 0x1b9a64bcd871139 0xa3c64f4c9b8d8e 0x1274250887d1b06 0x325c3e2880f0b8a) (w 0x265c2b8889d066e 0x26b45a3895b133e 0x33ec5078b408f8b 0x325e13f827704f6)) (q (w 0x1ddc0e6819d173d 0xd1c1a4834b05da 0x1e7c1bd811d0882 0x15842b68c971686) (w 0xab449789951176 0x256c52e87c5135a 0x26844c28143168e 0x243c4b583071b16))))) (q (q (q (q (w 0x148a0a1c6c10812 0x323a183cced199e 0xd5464046c186aa 0x10723e2c299051a) (w 0x32d44b549ad8766 0x3fc67f41438286 0x7c40fc4a5d8652 0x32060bf8d2a968f)) (q (w 0x21aa64bc63d19e5 0x5fc1c74cad8d8a 0x132c6404cf38542 0xfb428e4c818542) (w 0x1864136822a99ff 0x193c34f86c70c3a 0x21aa695c6e90dca 0x12f44354d838cd6))) (q (q (w 0x298c4354d878966 0x2a7e54f8b0c9b17 0x50a6cdc4790b85 0x2e9c0e3414396ba) (w 0x187a5d3c2f30892 0x2d141bd4d9d8cda 0x2b4432786e29b3f 0x1ae456d4da18456)) (q (w 0x36960058d4a9b47 0x186a6d3c00707a9 0x36a633486f90d3e 0x36ae37c869f0c31) (w 0x36a66d48669019e 0xdda58bc577162d 0x16243bd4dad9656 0x16245c64daf8b1e)))) (q (q (q (w 0x15c46604db18b1e 0x32de26a8cb69983 0x1fde4ce800d0fed 0x257a4cec69d0fb1) (w 0x14ac27f4db38b6a 0x1cf40944db589ba 0x2ebc1ed8b1c9b6f 0x36ee08e8a1c9b73)) (q (w 0x170a6dec4910e01 0x129c2e34dbf8ade 0x370e2bb85c29b83 0x371614c828d0455) (w 0x371e29286a50c39 0x3e07f8101001d 0x35b26e4c2a10725 0xe826b6c3ed07ea))) (q (q (w 0x13744f54dcb81f2 0x373e35b86d49b9b 0x3a502ca0506f9 0x132c21b400f81f2) (w 0x18e42ef4dd180de 0x10dc011842e8bbf 0x37561ec842e9ba7 0x13c26ebc0f90a01)) (q (w 0x376e2e18dd99442 0x1bc24ebc9d7059d 0x14c43564ddd93d2 0x378627283a29bbf) (w 0x1bba6f1c747104d 0x1bba506c5c3141a 0xab46dd4de58d72 0x8ac1b386fa9bcf))))))) (q (q (q (q (q (q (w 0x37a614d828f165e 0x12a46f5c0691b21 0x37be3378b269bdb 0x27926f8c09702c1) (w 0x2bc06c4df38c9a 0xdbc37d4df5851e 0xc841674df78ce2 0x2a40694df981fe)) (q (w 0x37a66f4868c9bf7 0x17b26a6c0651a99 0xf526fec3ab0c7e 0xf6c20d4dff88da) (w 0x346e68d85c49c03 0x380e40c8a7909d9 0x287c31f83b51371 0x366c2e349b99392))) (q (q (w 0x381602d81289b37 0x381e23d84770c15 0x20d43334d1b9a36 0x36c00e80d88ccf) (w 0x382613e837c906b 0x1472705c1d705c9 0x8d40d54e0d8b56 0x383e1db84f68357)) (q (w 0x1a44380865d0c19 0x186a348c6d90d6e 0x38463758619068a 0x1712709c4910805) (w 0x740504e158952 0x101a00ec0d901b6 0x191c3704e17891e 0x30da70dc6c51c33)))) (q (q (q (w 0x19a43e248439086 0x31360208c4c8f8b 0x143a70ec6490d1d 0x28e2505c5c31416) (w 0x19c4644838b0d02 0x193c3744e1f97ce 0x388e3498ada9c43 0x134136861703d1)) (q (w 0x147c24784029c4b 0x30841aa838c9c4f 0x2f343d483ba9c53 0x272e4e586dc9c57) (w 0x140a716c09501b9 0x6f42fd4e2f89be 0x27144db4e318c96 0x1864067861a9c67))) (q (q (w 0x38de2ee85fa9c6b 0x319a71cc5dd0bf1 0x4643e44c6784de 0x13742904e3b8226) (w 0x40407c87c89c7b 0x39060f38c129c7f 0x321e1568c87177d 0x13da5bbc63d16ed)) (q (w 0xf842894e43875e 0x391e02481e89c8b 0x170a724c1cd05d5 0x177471a4af195e2) (w 0x393611a8cf89c97 0x249c086810f0e25 0x182a727cb8d0882 0x13f2728c513142e))))) (q (q (q (q (w 0x137427e4e53874e 0x395e29886b29cab 0x2cba72ccc990f71 0xd9437f86fd18ce) (w 0x3976146838a9cb7 0x212252bc52714ad 0x29f46014ddd9bba 0x98c0f44c03938a)) (q (w 0x3986263868e9cbf 0x26da731cc3509e5 0xccc5674e658b0a 0x399e07d8c64959f) (w 0x562734c11f1c79 0xdf2735c16702d2 0x131c2ea4d539aa6 0x13c2737c52d1cdb))) (q (q (w 0x1aaa738c5470a9a 0x35643c64e738bba 0x13fa73ac2bd1ab3 0x48a73bc4fd005a) (w 0x15c427b4e799792 0x2f162c68bc49cf7 0x1bfa73eca650579 0x14b42e64e7f8ce2)) (q (w 0xf1c2824e81898e 0x13342e94e8381fa 0x3a1e392808c9d0b 0x19d4744c3ef0c31) (w 0x3a3605b81749d17 0x3a3e33785a50dfd 0x12362ea848d02e9 0xb52748c2470385)))) (q (q (q (w 0x140a749c1b705f6 0xf1428045f78bee 0x3a362d38e8c9d2b 0x3a5e1f984c71ba5) (w 0x3a6633785b70dfd 0x375274dc0bf0e51 0x131c296864d1ba6 0xcbc3714dd59cc2)) (q (w 0x3a7e32a86c31d3b 0x3a861ce839715dd 0x206a751c6c31bed 0x123c2904ea58e3e) (w 0x14ac28f4ea78a3e 0xaf450181449d53 0x1a743c282bc9407 0x28c62978a309d57))) (q (q (w 0xc4618b83110df9 0x1ab218bc1890ba5 0x6042ea4ead8a5e 0x1474025851e9d5f) (w 0x3ace26e852b1d63 0x175a75ac11b0a49 0x5f42e84eb78982 0x3aee2dd853a9d73)) (q (w 0x3af61cb839b09e5 0x19a47084ebf943e 0x3b063348e4a9c23 0xf52761c5850b99) (w 0x49a762c6470c9a 0x14a451b4ec780ca 0x1492765c4dd1d93 0x12cc21c4ecd87f6)))))) (q (q (q (q (q (w 0x3b463508eb09d9f 0x174a769c5a31479 0x99c3424ed58b52 0x3b6627084fe9daf) (w 0x1a2a76dc6471935 0x17742fe4edd84ca 0x3b862d385ce9dbf 0x13ca771c5991505)) (q (w 0x1a843704ee59cfa 0x11ac774c4fd1dcf 0x16a4757446b88d2 0x3bb650786f49dd7) (w 0x372777c6c31895 0x3bce2628ef1812e 0x1a3277ac4b30d19 0x100c28e4ef78cde))) (q (q (w 0x39561e28e549df3 0xbb259fc4e3167d 0x138c28f4efb868e 0x17f474885f89dfb) (w 0x180277fc6a51d23 0x1b0c70c4f018c96 0x3c160ef82e89e07 0x33d2783c34716e9)) (q (w 0x1d6c0ea4cf58b4a 0x3c2e12281c29e13 0xbb2786c64b0bf5 0xbc41674f0f86da) (w 0xbc40db8ae29e23 0x197456c8f0e9e27 0x2b66307860b039a 0xf6278ac0750861)))) (q (q (q (w 0xf662178dd308da 0x37be22184b71bdd 0x2c003800d0f9d 0xd9c157495992b2) (w 0x8ac5978321055f 0x378278bc29b051e 0x3786291851f07fa 0x2fa278cc09702b1)) (q (w 0xa142a84f1b87ce 0x19b414486868aa3 0x101a78ec6e915da 0x10bc21c84910086) (w 0xf840f6841c9e3f 0x151c2204f2198f2 0x14d43564f2388ca 0x15bc35c89cc9e4b))) (q (q (w 0x3ca601781c29e4f 0x17ec795c5f90486 0x191c52486e10d3e 0x3cbe19b88889e5b) (w 0x182c307825b03a5 0x31fe25a8c7e83a7 0xab417980ff05a1 0x15bc35c8a0c9e63)) (q (w 0x8ac5768c9a9e67 0x3cd62b78b929937 0x3cde27080f90e29 0x2f9a771c4e31dc5) (w 0xc241154f3986ca 0x3cee37286e10496 0x3cf6015801f0415 0x3832423c8470579))))) (q (q (q (q (w 0x1ae454b4e0d89c6 0x3cfe23b83ea952f 0xf8463c8a170a25 0x3d062bb8ada942f) (w 0x367a5b2cb650245 0x35a6cfc06304fe 0x348a0a9c0db02a6 0x22ea691c18f0322)) (q (w 0x14a46e64f4396ba 0x3d161d785f09b9b 0x75c7a3c36905d5 0x30be0f28c2e9e93) (w 0x22ca7a5c3f31825 0x28cc2874f4d8c8e 0xf142f888b29467 0x22b42998439074e))) (q (q (w 0x3d3e0ca818f09a6 0x3d4613a865d1a71 0x38da7a9c0630251 0x2c8c4554f558c8e) (w 0x2f060de8bc09eaf 0xc627acc66917cd 0x11b41e94f5b81ce 0x1c0435085249ebb)) (q (w 0x32761ed8c9c9ebf 0x3d8635c858d0ddd 0x2e3a7b1c56f13cd 0x31467148c2118a2) (w 0x38a630d84910801 0x2294530818f057d 0x140a7b2c1931e86 0xbdc45d4f67878a)))) (q (q (q (w 0x3bd63378ef49ed3 0x189c4598ec11169 0x14dc45888ab0c52 0x22aa7b5c6ad1e4a) (w 0x3dae7b58d23156a 0x3d3c7a88f611161 0x22ac02888610996 0x32ac69181f904fe)) (q (w 0x21643b1818f0322 0x64c34e878b102e 0x1b5c31e8785032a 0x2f6c38f88530d72) (w 0x4a2655cf43114a 0x106a7a7c37d03e6 0xe9c1ee85931a82 0x22d44168e390ede))) (q (q (w 0x18a431388b30c86 0x85c55a88ab00d2 0x32ac31e88b71152 0x1a7436b854908ca) (w 0x3dac45f86b9161a 0x1ee43b181950326 0x1c7c429878510b2 0x22947b288bb17b6)) (q (w 0xbe445188ad1e86 0x1abc7b488a71176 0xacc17242179176 0x22a617c86ae8a93) (w 0x189c45a85dd1c21 0x1d9c45488a31a46 0x3d0c4528bdb0f16 0x22943c28bda916b)))))))) (q (q (q (q (q (q (q (w 0x2c8c45848b79e86 0x1e3453c84f10ade 0x22fc45a88ab17b6 0x64c45b869d0d72) (w 0x3d0c45284d3032a 0x3d5c45848b5842e 0x13c4279856f075e 0x22945ed878d14f2)) (q (w 0x134c45a88b31e86 0x22ea10bc8bb042e 0x5e460648b596ae 0x18c13a88610996) (w 0x4a41be8aed00a2 0x14e44588b071106 0x29e43a284d31172 0x2f6c530879d0f1a))) (q (q (w 0x3d32430cf43114a 0x1b8443088ab075e 0x29e435b84f30dca 0x2f6c3c2878d0d3a) (w 0x134c0ca81930d5a 0x85c45e88a91146 0x229445a88a71176 0x3cb445941959e86)) (q (w 0x3d0c4528191149e 0x14dc45588a300d2 0x1d8c53082ba8323 0x1abc35682f90322) (w 0x3d0c452818f0326 0x85c45e8195115a 0x6463508502831f 0x30320c9c6711911)))) (q (q (q (w 0x12242eb4195850e 0xa1e22c8582842f 0x175a0c7c18f1175 0x2b92430c4c70a66) (w 0x220e6a184770d26 0x28ca453c2b3188d 0x22aa40ec513103a 0x63c457853116d6)) (q (w 0x228c3c687450d5a 0x3d0c4528bdb1152 0x228e2b78b82831f 0x1a1c347848b0cf9) (w 0x22ae2668614914b 0x1a3a456c02f07a5 0x298a457c64d0982 0x63c45d48b18662))) (q (q (w 0x22ce1798c86831f 0x3b4a45ac4dd1d51 0x14a472a48b78a5a 0x22ee178892a9173) (w 0x3c6245ec2a11a1d 0x18b479148bf830e 0x246e361891a9257 0x37ba4dcc5791371)) (q (w 0xbbc5a44bdb889e 0x321e3148cd49693 0x353a655c52919c9 0xc0404cd5845e) (w 0x1e443e407f80fe 0x1c4498407991b2 0x6bc693408191b2 0x15842b6844099cb))))) (q (q (q (q (w 0x2bbe2ed8aee9a1f 0x1ba469686a10bed 0x17de07f83370dca 0x19cc691c00d1b49) (w 0xf5410284290d1a 0x8ac017846d038e 0x91c27f8503059e 0x1a8435186c70d8a)) (q (w 0x296c69686e90c76 0xafa31dc0ff066e 0x2b9c2764d2d8352 0x7e26a0c4d3075e) (w 0x38aa6a7c1d100aa 0xa6c3474da5831e 0xb02715c64f1bdf 0x1c6c4db4a6594ca))) (q (q (w 0x39563628a5a8e37 0x191c625869f0bf5 0x3b4e2ef86aa9d53 0x17c278cc7b51061) (w 0x29f45d788171e42 0x134c5a687d90fbe 0x11b43744f218bb6 0x3d0e4fc86ac9e47)) (q (w 0x3d3626d810d0a21 0x3a942f84f5187c2 0x131c29f4ea5857e 0x1bf27abc5d10ba6) (w 0x2d3c6074f6586da 0x3da634a869b0db2 0x176c7b5c3e10c15 0x35464c18d509edb)))) (q (q (q (w 0x3dbe32783350dd1 0x19c41258f3b191d 0x19346a8859b1592 0x260c67a89fd0dc2) (w 0x14cc2e64cf58d86 0x4342874f71898e 0x4341f38acc9ee7 0x2b360c789b70a1a)) (q (w 0x372a7bac3e10a21 0x42c50b4dcb8202 0x19cc1ff804e942f 0x8d43224f7784e2) (w 0x3de634b85f10bda 0x2c003800d1071 0x85c2e8487b90f6 0x3dee26085d2842f))) (q (q (w 0x3df61ac82f505d5 0x21127bfc52709f9 0xab47884f81937a 0x3e0e1f98c169e23) (w 0x1bba78ac3c71e29 0x1d427c2c6bf0b22 0x3e1e0c785910b26 0x140a7c4c2a70579)) (q (w 0x11642e14f8b8d4a 0x63c3854f8d8b8a 0x30b60c78c2c8e17 0x1e3a42bc18f10ad) (w 0x63c5e6478f831e 0x60c78000979b 0x2fd2383c18f0e0d 0x63c3894bf5831e)))))) (q (q (q (q (q (w 0x1e260c787888e27 0x1dd2387c18f0e1d 0x63c3bb4775831e 0x1dc60c787708eef) (w 0x1db2386c18f0e19 0x63c10f476d831e 0x249e0c78926843f 0x1cda68bc18f1a2d)) (q (w 0x63c5a04737831e 0x1d460c787509683 0xa0a6bcc18f1af1 0x63c6974283831e) (w 0x393e0c78e4e9a5f 0x1a3a0c7c18f108d 0x127c3a84847893a 0x3e463bc87f49f1f))) (q (q (w 0x1c3c3ba4287850e 0x19943c488369f27 0x2694572847f07c6 0x33ec13e8750906f) (w 0x258c0d088cc9f2b 0x3e6633e86889f2f 0x2bbc2f784610c89 0x1a22322c1a10bb6)) (q (w 0x1c8a7cdc2470476 0x376a035c06b179a 0x1bd2391c5870ac2 0x2c4064f9d8b1a) (w 0x3e7e4bb800d000e 0x3e8632684bd0d09 0x10627d1c7130881 0x147a7d2c49f07ba)))) (q (q (q (w 0x1a3a7d3c4e5022e 0x5940b04fa98c8e 0x68415f416582be 0x64e0c98be69f57) (w 0x3eb610980210419 0x1c727d7c6a30dc1 0x5827d8cbf70d2a 0x18027d9c24d0496)) (q (w 0x89c19d4fb5837e 0x87c6c94fb78442 0x364e1788448843f 0x3ee60f083fd0c39) (w 0x3eee2c585871719 0xb9c57ec1d715f9 0x247a7dec2f905d6 0x1c0257ec2eb15fa))) (q (q (w 0xea47d14fbf86ca 0x3f0e08085029f83 0x3f1634f86a70631 0x7f27e3c0430801) (w 0x13430c4fc98342 0x3f2e31c86370c36 0xfae5c687a707d5 0x3be23d3c3fd1d69)) (q (w 0xb0275aceb309ba 0x391c1734ef98342 0x391c1724fcd85ca 0x265a66dc2ad19b6) (w 0xbdc4cb4e478d5e 0x62c2eb4e479c8e 0x3f462978b589f9f 0x2f426b9c7771ae5))))) (q (q (q (q (w 0xf4a5e8c2ed07b6 0x3ca42fc4fd3805a 0x18d41128fd58bf6 0x13343424fd78c72) (w 0x18dc71a89771fb3 0xe827edc6390c6a 0x265a7eec02d01ce 0x391c11282a31fb6)) (q (w 0x38d44cb4fdb8452 0x25de31c863712ee 0x3f7e29785390801 0x3f2c30c82030d6a) (w 0x113c31b89970c36 0x80e4bb8fdb0c72 0x39da227c4dd1efd 0x2dc4176463989ba))) (q (q (w 0x25de45489968d6b 0x27144f489bb1349 0x574012815a96e3 0x15f47b4899c9eff) (w 0x1e3a7e5cc0f133b 0x36c27edc2a70552 0x6846ae4fe18f12 0x3f5c03489831fc7)) (q (w 0x189c13a82f311e6 0x251c46b8203131a 0x18d431b86850996 0x8a472382250546) (w 0x80e4cb89770d5e 0x7f2112c36d183d 0x134734422980d2 0x13420148d783d2)))) (q (q (q (w 0x251e3138f2091e7 0x1a1a46bc52b11ad 0x80e10186350c6e 0x18d627983b71599) (w 0x1d7231bc9c51ee9 0x30b24bbc1d30e1e 0x65c16049838ac6 0x269434b8f6a931b)) (q (w 0x3d8442d8abd1042 0x2c8420c49978b1a 0x2d3c5a64b218bda 0x7f25a7c6d5169b) (w 0x100a60fc37d154a 0xebc2794e47808e 0x3f5e1ac83909e43 0x84a7f2c02b0385))) (q (q (w 0xbbc66d4fe780a2 0x3fa61a38a7e99b7 0x6ae2f881ab0bd9 0x1bba2f6c2a70575) (w 0x2a127f5c58f0cbe 0x149c2e74fed875e 0x33547c94fef8b46 0xebc2b38cde99ab)) (q (w 0x13642c8850c99bf 0x1c344164ff187c2 0x3fce3c7860e905b 0x7f27fac70f1af1) (w 0x12ba7fbc19d04f6 0x44c5f647d18fa2 0x17c25f6c4e1056a 0x11027fcc1a3076e))))))) (q (q (q (q (q (q (w 0x117c2e34ffb8b26 0x171a7fec4a30842 0x34d625183ab1a6a 0x1852678c34919e1) (w 0x38c39b46158a5a 0x4a402e870e9fff 0x400e0348420a003 0x1c4a802c4db0f11)) (q (w 0x1b5a803c10d021e 0xbd41c846bd8d7a 0x402e2b685c6a013 0x174c2e884c90a7d) (w 0xd2c1a48774a01b 0x40261ac9008a01f 0x215a808cbef02e9 0x2f5a809c2c10332))) (q (q (w 0x8bc15d4bd781fa 0x405e22d86dca02b 0xf4a6e0c5731b81 0x287c38250198046) (w 0x43c092501b8e3e 0x16a4681501d80aa 0x1c4c1f48510a03f 0x9ac0f45021a00e)) (q (w 0x3c3c1b68175008a 0xaac34e502382fa 0x346210ec633043a 0x408a155cacd07ce) (w 0x11fc6f24d198b52 0x2e32811c5930a1a 0x43c4821d0556 0x653e89c509a6)))) (q (q (q (w 0x10d421984c70a79 0x141c1ed8ba1043b 0x10d62d48e848557 0x16a45d0c36d0dfd) (w 0xdb47ac50258cd2 0x3cbe1958f2ea04f 0x7526cec1e51b39 0x7560fc81fd04a6)) (q (w 0x3474693802b0209 0x40ae8038d0ea053 0x329201ec03d03f1 0x1adc377502d8656) (w 0x9ec3b8502f8dce 0x5c2068da4a063 0x5c2068adea067 0x39c4288812508fa))) (q (q (w 0x13c4279845f136e 0x287447c440d89a6 0x18b431986d6a06b 0x35bc1968c8ea06f) (w 0x36941ee84409adf 0xe64087810d200e 0x40ee0d282c0a073 0x10ba81ecff7201d)) (q (w 0xf747d1503f898e 0x3c243b850418762 0x410e35382ec9e13 0x1872635c20318d5) (w 0xd4c173504583ce 0x1d640ea50478406 0x41260cc82c08eb3 0x7f235fc6bf0881))))) (q (q (q (q (w 0x2a4027504b8466 0x413e23b85c4a09b 0x3ce2828c6691915 0x80c1b24f398406) (w 0x1802829c2ed06cb 0x1ed425750558c8e 0x13cc22f8da4895f 0x97405347b589e2)) (q (w 0x24447818906814f 0x415e78188f684bb 0x2636323898d1921 0x41061d483e32081) (w 0x7e201ec0370079 0xf42888039006a 0x41660be8f56807b 0x1832785c0271e15))) (q (q (w 0x183615482a70f1e 0x160282dc6690df5 0x186a2f9c5f30a8e 0x107282ec5dd0cd2) (w 0x17e202cc3e300b2 0x27c471c505f8d3e 0xd52830c8ed11de 0x80c11543558406)) (q (w 0x2b610180ac8457 0x20f21a9c20306a5 0x80c57b483d8406 0x2d2e1018b4a95ef) (w 0x2bb25b3c20316cd 0x80c1904aed8406 0x2e3e1018b8e8643 0x2c9a18ec2030639)))) (q (q (q (w 0x80c61b4b278406 0x20fe101883e986f 0x320a5a4c2031691 0x80c6444c838406) (w 0x2b461018ad09913 0x31ca649c2031925 0x80c48f4c738406 0x1e1018006923f)) (q (w 0x327a52fc20314bd 0x80c14b4c9f8406 0x2e101800a852f 0x3202006c2030019) (w 0x80c6754c818406 0x34ae1018d2a99d7 0x1b026d0c2031b41 0x80c6d346c18406))) (q (q (w 0x37e61018df89b4f 0x371270fc2031c3d 0x80c6f44dc58406 0x31461018c509bd3) (w 0x210a3e2c2030f89 0x80c58748438406 0x35b61018d6c961f 0x3cea72dc2031cb5)) (q (w 0x80c2a84f3b8406 0x3c761018f1c8aa3 0x326a78bc2031e2d 0x80c6914c9b8406) (w 0x3ef61018fbc9a47 0x26a27dfc2031f7d 0x80c0c949a98406 0x80e1018afc8327)))))) (q (q (q (q (q (w 0xbaa57ec0071051 0x60474250638232 0x419e00687f0a0cb 0x1a32834c36d05c9) (w 0x11e420c506b8cba 0x19c462b447d88fa 0x340058afca0db 0x41be0d98f0c95fb)) (q (w 0x80a780c1b31e01 0xd94647507186da 0x1c00687c8a0e7 0xe341a88550a0eb) (w 0x154449c43518726 0xd461a8831f1912 0x39fa49ccdf71925 0x176c2f74df786de))) (q (q (w 0xacc0b18318a0ef 0x74a101c2030456 0x23c01850799a26 0x41f601b8510a0f7) (w 0x419a83fc6950575 0x1b62833c0070016 0x19c4568507fa0fe 0x420e1f18510a103)) (q (w 0x82a842c5db0be1 0xb941b281af052a 0xc845295087807e 0x34a529c36b06ca) (w 0x14c0935089815e 0xa2414a822aa117 0x423e099822aa11b 0x2bb40b0815b012a)))) (q (q (q (w 0x424e80f88daa123 0x8aa84ac1b71b25 0x80a84bc36906c6 0xd6c1c582850522) (w 0xa1679f85c48407 0x101c24784910df1 0x16bc2db890c8523 0x42660d78d929e7f)) (q (w 0x28a284dc01b0f69 0x1a1a514c10b16c6 0x41d25b1c669052a 0x15c445050758016) (w 0x3c1435388c6a13b 0x42861568f04a13f 0x418a851c6a705c9 0xc6411550a583ba))) (q (q (w 0x2b4484b8a70a14f 0x3f9a855c3352153 0x3f9e09081d70512 0xd42856d08d0425) (w 0x1b1c11550af8306 0x154464150b18dc6 0x3f02859c32f063e 0x4644064fc18762)) (q (w 0xebc20650b58226 0x97c33250b789e6 0x109c15990ac8ccb 0x109e0ef909f1e0a) (w 0x174a856c2350575 0x2a8411550b9896e 0x33bc1ba50bba12e 0x2c3e0be8b0ea17b))))) (q (q (q (q (w 0x386482fc64720bd 0x22bc1338fa0a17f 0x40e428650c195da 0x4316259867ca187) (w 0x30ca863cdc5071d 0x3c42619cc0f0afa 0x425c70550c98642 0xab41678bad0642)) (q (w 0x46408989309c17 0x433645488f4a197 0x4322714ce290c39 0x268452982e503ae) (w 0xc8484c4a53855a 0x432c1758369212e 0x3d407d893103ba 0x15c46ec4e0b9c16))) (q (q (w 0x3f2a84cc4d3178a 0x2eb48544fcb8d72 0x176c7e5899f059e 0xab486590a1131e) (w 0x134c45d8f13130a 0x2245174fcb913a 0x3cf2854c57b076a 0x2b4419181d7211a)) (q (w 0x267c15690cb13ae 0x429a79ec4d3170e 0x39c84b8c6b14e2 0x275c6c98105035e) (w 0xab42758f3d2156 0x134c44e8b87133e 0xba26c9ce0b1f96 0x3ec49881dd210e)))) (q (q (q (w 0x26841568a5301ea 0x22ec8654a539b26 0x1a4245dc2ad143a 0x29e42c28a7d10a2) (w 0x15f46078c1b0fb2 0x275c2698ad1133e 0x7340eb81df131e 0x394082836d05ca)) (q (w 0x227415684eb0216 0x268452988bb143a 0x433445482ad1b26 0x109c7e382128d23) (w 0x9bc248822b052a 0xbac4ea88c70d66 0x109e17482b30d4e 0x23d245dc5851ec9))) (q (q (w 0x1a44529c2f905e2 0x364e5c3889c8d23 0x21aa705c66d0c35 0xaba79ec4b90986) (w 0x84a157c22b165e 0xde27e3c28903b2 0x13342eb4fcb84f2 0x1b142d38d8aa10f)) (q (w 0x429e2d3886a9b17 0xcdc52d8d8b1ead 0x42e252dc17d133e 0x19cc3454d8b8b4e) (w 0x433e2d7886aa193 0x1b62868c57117b1 0x380c2f84b4d969a 0x17ec0168f5c9c07)))))))))) (q (q (q (q (q (q (w 0x37646df4f5d8bfa 0x16346ecc56f09a6 0x43562658c0ca1a7 0x74a86bc56f17b1) (w 0x343c219875f07b6 0x171468d83a7093a 0x287c411880309e6 0x74e3f387eb138a)) (q (w 0x29ac73181a719f1 0x74c78d8acd076e 0x134c391858d0ada 0x163450541a78bb6) (w 0x1abc47a41d389a6 0x30d661a84ec9e37 0x4366443833111bd 0x8ac435867318ad))) (q (q (w 0x1b1c362864d211a 0x131c54486e50dd2 0x436e09a886a98af 0x1c0286ec8510da9) (w 0x61c742467b8cf6 0x43865d7841ea1bf 0x2ffa6b2caed1ac9 0x1fac3f6882310ba)) (q (w 0xf9c2c9865f0a1a 0x438e0ee893097ff 0x4396178810b2155 0x439e4cf833718ad) (w 0xf844c785dd1eb9 0xf0430050e99292 0x169443550eb8c92 0x16dc86750ed8b36)))) (q (q (q (w 0x3a4c6298f5ca19f 0x24e62c2893898a7 0x24aa749d0d1110d 0x26dc15485932042) (w 0x1f9c3ec81a90bc6 0x34042798a6b1cc6 0x2022f1c5db09a6 0xf6c06f821d00ee)) (q (w 0x7ac28385112042 0x17ac36b4e63925e 0x1c7c4e485eb8582 0x3fea877c7ef0fce) (w 0xedc87789b71cc6 0x13d42b385e3074e 0x24bc26984eb1706 0x2b322f1c6b90d22))) (q (q (w 0x6a48038e639ff6 0x2e0c27a8a6b0ace 0x34043f3881f1a26 0x1ae4348892f09a6) (w 0x398a680c5db1342 0x43c80390ef0ace 0x34041db83b51706 0x24bc34884d30bc6)) (q (w 0xfaa680c9a10d72 0x26dc2888593006e 0x134c39f87e7024a 0x27242f58a849a27) (w 0x13d42b38d1314c2 0x24bc26984f59706 0x3eb22f5c4090d72 0x3c1453782b3211a))))) (q (q (q (q (w 0x17ac08581df213e 0x26143488d01131e 0xd2c85e45eb9342 0x40ec0d4818f14df) (w 0x21643f1871f0582 0x178c27a4d018f3a 0x1ae4348892f09a6 0x2a1468044f58812)) (q (w 0x15c09245e389e6 0x77c2134d01821e 0x164c1f38e50884f 0x3c162c98fc09cc7) (w 0x27143a28a790819 0x38a2206c7850f1a 0x425c7de4e2983be 0x42366ac82c09ff7))) (q (q (w 0x18d285ecc270741 0x1cfc39e8a1f138a 0x15b40d380510252 0x43c269872303d6) (w 0x18d66ed858d0e36 0x1fc2878c50b0c1d 0x1d42879c1130232 0x190a87ac5790ace)) (q (w 0x13041e9482d905a 0x2a861b38aa0a1ef 0x21aa87cc4b710d5 0x174410b859d0982) (w 0x102429f90fb8bae 0x1614085871aa1fb 0x39843289096a1ff 0x874353820905da)))) (q (q (q (w 0x263c1ed81df118e 0x43bc1db8acd0a1a 0x13d408785e3074e 0x1ae449785e10bd6) (w 0x167443585670af2 0x3d5c2c290ff0b4e 0x141c5c190fd1292 0x2e1c44e817d09d6)) (q (w 0x82634889a109a6 0x425c10281ff05d5 0x43ac3248f011cc2 0x43fc10489850782) (w 0x3d5c2ce85a710d6 0x22740be90fd1292 0x141c4d084d3170e 0xda417641ff89d6))) (q (q (w 0x1304328868e840b 0xa54364866f10d6 0xdb464786fd0dfe 0x267c4bc81ff0b52) (w 0x267c34888a3121e 0xf8484f898e83ff 0x21aa104c50d07b6 0x13d62ce85a71d6e)) (q (w 0x40222f5ce7d181d 0x2dda463c29d0306 0x3d8436a85bf0cba 0x40225bbc6b90b1a) (w 0x40e420f4c8f853a 0x2142a581211a82 0x1942548d4d0112 0x227443e8149028a)))))) (q (q (q (q (w 0x1d1c647817b02fe 0x1f7c5d787e30ea6 0x134c2788a1f100a 0x21646389790ade) (w 0x1704121858520e5 0x2fe02880bf042a 0x433c6a0c4bd0d1d 0x42c83881770496)) (q (w 0xd0c05c80bf0242 0xbd4229812b0716 0x227443e8a8d028a 0xd84647817b02fe) (w 0x1f8c3a98747056e 0x21445bb89a11dea 0x27a450f880514f2 0x15bc26984f10fb2))) (q (q (w 0xa744cf88c712f2 0x7fc4cf80851292 0x46471440858d22 0x22a404240bf884e) (w 0x7fe29c8e6c810b 0x56205fc2f9017d 0x163431a48c7826a 0xf9c7d1463589a6)) (q (w 0x5420e4b7787d2 0x38a62b484f0991f 0x178a736c5612081 0x41f40924e7d8d2a) (w 0x3bd6087873f0fce 0x40aa7d1d0db02e1 0x134c27984f1076e 0x34b481585c2a013)))) (q (q (q (w 0x1f8c50f871f100a 0x413c5f44d2da012 0x104421b8948a073 0x171402883db093a) (w 0x2714402812917d2 0x1f8c3ec8a1f0e8e 0x13ac28385bb0a7a 0x41f6245886a886f)) (q (w 0x822310c4010c41 0xebc27987d9138a 0x193c115420989a6 0x263a86dc6e9213f) (w 0x3e8486750ef9eb2 0x43f63618c550cd2 0x43fe70c869f1731 0x1b94576836f0df9))) (q (q (w 0x194c86751018d86 0x440e36191010dc2 0x167443590c114c5 0x362c87d8f570a7e) (w 0x141c27590c182fa 0x1dda882c979010a 0x40ec7c4900f1f96 0x1cfc3a28a610f46)) (q (w 0x4a402d90069f97 0x11043bd8fcb0246 0x16442c984d32152 0x21f40c0900ca20f) (w 0x141c2758585220e 0x806c89d125e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37726170792566875208543278356156506557366801580036),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,959366236432547868),(14,515044718053547161499015979150),(30,846840451219166216171825692679),(44,99135754523020228232028167),(53,178283314408939000453610389508),(60,1117003217700716560),(63,109962438246537),(64,9150490364358582894632),(66,9297920179767735935061),(83,1216014784571498502),(86,4422080338314117699579800034803847),(95,9187519004480456163497),(103,1121523314164293729),(113,1531274456545288211),(131,1121513967375269952),(155,1126021967331434643),(161,1026920227353051177),(169,62870636581021727692275848),(178,1004406081533935756),(199,762603103169222970812621963268),(200,138003005079700),(201,1148557006153957565),(202,7674633757517434462344),(211,1232228193740237304365467808449038656825987040381373841414),(213,7221260807318735326679160785797124),(214,10773348923201055662084),(221,828761848849604741),(233,4685909894469455093782),(234,732949363142068955020605325318),(248,2941225),(255,1121520017173192864),(257,77078245241767559188258977),(258,97868280283286),(260,5030493194722721641935521943560265),(267,123709555335328),(270,74961296977444191730172040),(271,4649056922773817245740),(274,17114808545),(276,10920940906132697063460),(277,12483674284),(284,15680218877804174147596),(302,1148523466418061376),(304,124825649438156246720233486),(321,32038895664264827462058000),(322,871608318874778997689204400134),(323,20605184100368234344513846969725632540),(328,9408965503956914069638),(331,106115355779217),(341,84633957912958237242220615),(343,9408686253839297642653),(348,3394439627833014984716),(368,986391683225854100),(383,16711590057),(384,16711688361),(387,9150557956290641444996),(392,140202632241307),(394,124258908332187),(395,1013431975909269661),(398,106115557081245),(400,103915996954781),(414,9298023808193998979227),(415,1135012671898681500),(417,1135011022027219100),(418,1121523314164293758),(424,1139516820946231456),(425,12953575596),(426,140200686117036),(434,17114325164),(458,80273342496835),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(476,11953868503918762827780),(477,11953940561512800755716),(478,11953940565911115702276),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404100),(492,71637267500358471861739718),(501,2150187984958800258232302042628102),(511,1035945575865450695),(512,963883583378350214),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(518,93393430725381527368646678),(531,9187518997881372876950),(538,140202833346705),(539,103070076279218182380249173),(543,1513259508011958288),(544,15053020595190753755202),(546,112709740839044),(548,103366442524836),(549,113809252466820),(551,123709488275652),(552,120406322233476),(553,12953395335),(565,1139529467276435661),(574,12101532538946816909380),(578,128452427041132916653998094),(582,68010268680582949835636886),(599,14942295089804420415504),(628,981902380739747986),(631,1531274456680013892),(634,1117016417613054112),(650,2891784),(676,104466155503782),(677,1585320401255923739),(679,454914145604149256),(680,106115355779241),(681,124826092304153396034289690),(684,9371954918370892693659),(751,15436906723),(753,172883715272957966974168034506967022477318),(755,235303877705781),(757,4612068869479248314397),(758,169328750534692),(761,59157704398011392666285937046048768028),(763,1139536614101786781),(774,3991983132392807325053001755908692344842821636),(778,1013428127618637984),(784,589329282504815960586917822598),(794,2241454944436375894476757417411085463613775938),(795,15237474523479968129046),(796,118761685950597),(797,1139536064345972893),(801,1639370194458083372),(802,7383678546517717019819654160678953),(812,136903493492920),(813,1135037413527748780),(818,1648378493358686271),(819,1765480330611507246),(829,9408965499558397722799),(830,1144045712428351662),(840,761165517469425716),(846,1860053722890649650),(858,153944380031142),(862,208915598770235),(863,123315119627687931564097602),(864,140202632290476),(871,1144052860663316666),(897,8744621485983115149468),(898,12545173132139743846429),(899,1769950938648330244),(900,1878069772278399068),(901,7748194942241065255946334895611948),(902,1751958533056086060),(903,1823994134176776196),(904,3318039),(905,1842008532686258180),(906,7748447747163028619411),(907,1013431976379195542),(908,1031448573777313925),(909,51682885672982),(910,562996686222671901),(911,3547445),(912,10920927395334150496294),(913,436899197473169490),(916,24483625863555102978187268),(918,3318031),(919,3350799),(920,3481873),(921,3547409),(922,3252503),(923,3173137230899041058820),(924,3514653),(925,3350807),(928,3449113),(930,3514649),(931,3547417),(932,3318043),(933,27649032200),(934,3416349),(936,262470492037476332793191841836),(937,3547421),(938,3252517),(939,3350821),(940,970634455147771775115824529414),(941,3252519),(943,3350823),(946,2892073),(947,3481897),(949,3547433),(950,1769972931565568044),(951,14352044320389790793794),(952,1783483730447679532),(953,14499618272979467206722),(954,1819512527466643500),(955,1842030525603495980),(956,14794766178158820032578),(957,14942340130748496445506),(961,3187007),(963,9371909852130196578344),(964,1787965337157812228),(967,2150190453584585897409895756611588),(968,3252549),(970,436900847075991600),(971,3350847),(972,80273342496875),(978,3547457),(979,1040453574143393927),(981,3252585),(982,3285317),(983,3318085),(985,3318087),(986,6896266878942124277331461853462532),(989,3449161),(990,23018520584),(991,3514697),(993,3318109),(994,140203236270257),(995,29140413874184),(996,756685010740740136),(997,1026900988382969956),(998,900800198816596040),(999,954843394345042004),(1000,262472305868950137102397882384),(1002,864771401797632064),(1005,2793480),(1006,75868175800576053846638739),(1008,1017933926738911410),(1010,137454121820307),(1012,18791079941),(1014,3514711),(1016,1134987379439861884),(1019,1144034165945630846),(1021,12950091770787864870978),(1023,963850593599782998),(1024,1035908187637710950),(1029,3514721),(1030,1008886589873487968),(1033,126034501659974905484714052),(1034,9150584978438899777668),(1035,3481957),(1038,7748727289405614060789395989651478),(1040,3449191),(1041,3481959),(1044,810728206269186100),(1046,32947139744644019507281964),(1050,7674638256168252850309),(1051,3813600310836138461948333715317828014259191812),(1052,657604719426961424),(1054,1040435979876663446),(1055,140203236507820),(1056,1139531116745236680),(1057,139101174431904),(1058,107605761626497342771732521),(1059,15839133777),(1061,229256563753013),(1062,846764701413179539),(1066,3137893),(1067,762603103169222970812622249990),(1072,123709353959584),(1077,136354073264332),(1085,981897982155816976),(1089,945892588104301574292467490895),(1094,8449622214435878797445),(1105,68725986992181),(1106,1144044063160664238),(1107,1126004373065261213),(1108,2039977),(1109,1013428677843878033),(1110,954875284611965093),(1111,139103322087600),(1112,139101979811997),(1113,136901949825159),(1114,1121518367436087446),(1115,123709488177287),(1116,125908511531209),(1117,17114808415),(1118,140200686092433),(1119,8301958157414907936913),(1123,986376289861664908),(1131,75264118741675602070536359),(1137,76473007636265341965115548),(1145,1035941177416278183),(1150,130857253478605),(1158,981897982156210240),(1163,139105000071341),(1165,77078282130749907755303060),(1167,1148519071996018838),(1169,8486403092793753395252),(1171,983027757818548728225922727940),(1173,15053034108739421585474),(1174,123709958062287),(1176,136349240836228),(1178,30528771529029999468355589),(1180,140204511166559),(1187,255046176864326375480163336233),(1196,981901280825409620),(1204,981902380337037398),(1211,59485062437019034444379781391863300100),(1217,21104030009139818081447655068085469228),(1222,1387247788820561973),(1227,314474552969101674194794111049),(1230,103065538357658600845492253),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,1040433780048076967),(1237,2892057),(1238,99135754586070623149162501),(1239,53332622934038),(1240,104465954152598),(1241,6936804533563372576901),(1242,1720444885033271358),(1243,1540282755446382614),(1244,1878069770868924493),(1245,1720444882952806462),(1246,3416421),(1247,1265563178176659478),(1248,423386198426435592),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3416445),(1253,563009333559525456),(1254,4612235516962065334364),(1255,4612235513113774637133),(1256,35737349308424),(1257,131401304367238),(1258,130857387319462),(1259,846777897163571333),(1260,1265559329550417942),(1261,1265563178176757782),(1262,1013432525396541492),(1263,1540282755446104086),(1264,138003206545556),(1265,1139540462594072724),(1266,17114833132),(1267,186923151450197),(1268,3383679),(1269,7969952822025367494789),(1270,20670210101),(1271,119858781192347),(1272,1067452076055625780),(1273,1067469668241670228),(1274,13208364209916567396422),(1275,977380080823631924),(1276,977386677893398592),(1277,2892061),(1278,17114833084),(1279,2810197),(1280,136350247157824),(1281,414360306131902490),(1282,25569009712),(1283,238060912050217),(1284,140204712665269),(1285,3579091739247999860758),(1286,4686022494356415168604),(1287,210562987049040),(1288,15034155104),(1289,3449141),(1290,140204511576257),(1291,45640750174646680762785830),(1292,140200081932438),(1293,107606942200102011332534308),(1294,140200082030742),(1295,3416405),(1296,2892117),(1297,139103590695108),(1298,436900847075991614),(1299,35738289086514),(1300,828760196427284503),(1301,8523368657784919367830),(1302,3449173),(1303,3394583760615424368652),(1304,1121520016703504534),(1305,115465033918161135642271766),(1306,2892085),(1307,972894631594926281),(1308,140204713017532),(1309,140200082055318),(1310,999917878962102407),(1311,3468379737510635552785),(1312,21542379556),(1313,292768064196706340),(1314,972894631259349140),(1315,945882303675396962261567692846),(1316,16980418748),(1317,846777897163399315),(1318,959370087072440467),(1319,89464237222577360865640456),(1320,968384434159108228),(1321,12416524340),(1322,139104999710901),(1323,123709488275604),(1324,8412562077158187901096),(1325,74961702814827058767831164),(1326,117110941851805),(1327,76472970675218802156044448),(1328,3416373),(1329,16980222140),(1330,22884556836),(1331,3136315825087020679204),(1332,2924885),(1333,31435797993682746101760036),(1334,436899747094724676),(1335,14094753694022032171055),(1336,855785096015585430),(1337,3137857),(1338,210560839303216),(1339,20737171504),(1340,3514709),(1341,16980082797),(1342,3383655),(1343,1720444883154198590),(1344,139104194699472),(1345,1139532766213980314),(1346,229253879201845),(1347,1144045712428294318),(1348,139102180974761),(1349,115465033918152339079282710),(1350,1279091020159754252),(1351,869295894495019144),(1352,3121461),(1353,3121509),(1354,37783433305389451108974621),(1355,1711437685778554909),(1356,175937834057793),(1357,130855843242033),(1358,27649384510),(1359,572025878327337022),(1360,9408839379524223475862),(1361,37782916814591228576940105),(1362,2629929),(1363,628941247698974383220416757902),(1364,1031448573777617060),(1365,1017933926403367090),(1366,972890232944361608),(1367,972894631259349128),(1368,16711876789),(1369,7121298999747529801885),(1370,16711852233),(1371,8191210138978240086161),(1372,274854729019115366590001463342),(1373,21103746043025664075431042373938323519),(1374,3449175),(1375,1724930340168548374),(1376,1724930340168548422),(1377,436900847076057129),(1378,31435650392705809278091272),(1379,31435650401713008532832264),(1380,140204713033950),(1381,130855843782823),(1382,3813571725788028250200155760373684982306095108),(1383,1031425481885720733),(1384,139100905971886),(1385,3449129),(1386,208923115102330),(1387,846779545021554828),(1388,7261734054629726982670368962789446),(1389,563017030140936284),(1390,563017030140919888),(1391,2150183033198643116711202311913476),(1392,13134635782615975370788),(1393,101167217803412),(1394,12618144956902162448454),(1395,12581147876616525348872),(1396,6789194545579271790725),(1397,1126021967331868829),(1398,139100905914525),(1399,107598235332395619655786537),(1400,4686022487209388245054),(1401,13134568226422340083780),(1402,972895731106521223),(1403,101167217688724),(1404,137454121795771),(1405,3121495),(1406,981897982156111924),(1407,188572754493532),(1408,3579091739247999860806),(1409,2810165),(1410,115463779539564123392483364),(1411,1531277205324840989),(1412,153936527171606),(1413,15973613677),(1414,208915733127260),(1415,123708011643037),(1416,3407880),(1417,1860038328989663302),(1418,125909249663172),(1419,4612235510912603635741),(1420,1071976571437711533),(1421,130855844028589),(1422,12101519016052702871593),(1423,15973613741),(1424,267426484283635819374929559620),(1425,16711950537),(1426,16711868629),(1427,1135037963283595468),(1428,4362469398),(1429,176480005865580),(1430,12545173125541533229092),(1431,140204578291884),(1432,563017030878896176),(1433,46734747664392),(1434,140203706269883),(1435,27917819966),(1436,88515182559248),(1437,972895731307806868),(1438,1148548762098712766),(1439,120411020517526),(1440,519972560299795235629690440237428496515116),(1441,3448840),(1442,2629640),(1443,13245230641827243393032),(1444,12953493664),(1445,106115221553309),(1446,37783433323425292444385353),(1447,309521886043794948981476966473),(1448,69219341839917903522791509),(1449,1711554783766872149),(1450,563017029335293981),(1451,2040001),(1452,16711876801),(1453,4685909894469455093830),(1454,2039989),(1455,869298094524981415),(1456,3579091736498750930966),(1457,1148547662855119017),(1458,4362584086),(1459,1135037963283333292),(1460,139654687866932),(1461,18791079977),(1462,8412616116498780954676),(1463,22078996488),(1464,124826276812127629019258942),(1465,27917885481),(1466,175933739245630),(1467,2150190460839210870385628521054212),(1468,972894631594729619),(1469,29058473989),(1470,136901345706132),(1471,31435650392705809278074888),(1472,2629913),(1473,68725651447861),(1474,6641584539998488272936),(1475,572025877857714205),(1476,114861087508179586827198532),(1477,12101532526851584983081),(1478,14610298737421724516418),(1479,106115557138606),(1480,208915598639187),(1481,1878069770264944708),(1482,31435650392705809278091332),(1483,10367538570177045364744),(1484,139103590695076),(1485,7674624745369370738828),(1486,2695176),(1487,216195324652584968),(1488,17114710238),(1489,140202431103133),(1490,2531609),(1491,9187505472788638302376),(1492,900812295524917382),(1493,1878047778421514276),(1494,828761849185280148),(1495,3481929),(1496,38386973864500975182151750),(1497,71333560125763489279221905),(1498,180875367694404),(1499,136901815607460),(1500,92368641007625),(1501,154487894016080),(1502,53332488617992),(1503,136901949825174),(1504,1139536614974202029),(1505,186930197864530),(1506,12987079838376353505309),(1507,1720444882952634419),(1508,154487558414404),(1509,154487088627780),(1510,1751936540138848260),(1511,23018774564),(1512,103370500236973927715029079),(1513,140204511707358),(1514,238047824592932),(1515,1031443076219117701),(1516,50583239802902),(1517,1148556458747240655),(1518,140203706245310),(1519,3137895),(1520,35738289045526),(1521,4685909894469455069254),(1522,50583374045206),(1523,140204713033918),(1524,12618144956902162473030),(1525,7748434238013413949587),(1526,14295474323),(1527,113260906021007),(1528,1540314091527749702),(1529,175926222856209),(1530,262468981064678267941168398340),(1531,563017029469773853),(1532,15973589168),(1533,8523404687681584226503),(1534,10920940906132697063462),(1535,38387232159450403762200638),(1536,13208364209916567248966),(1537,124825649627337670324174870),(1538,1531292598621872157),(1539,136904298913976),(1540,1139511872942645421),(1541,125909249663177),(1542,7674638264415596716168),(1543,1531292598487629853),(1544,136904298897592),(1545,127008962560166),(1546,196271215165548),(1547,1013430327178879174),(1548,118761685827731),(1549,423388948346871830),(1550,109960826789897),(1551,3837215527698396643336),(1552,869295895300382880),(1553,136904298799288),(1554,50583239688200),(1555,109413756452999),(1556,9150431838457100951686),(1557,6936754985170774499476),(1558,314470321470415540720478142508),(1559,130857387729071),(1560,3800443658184346378262),(1561,4612235516961259929629),(1562,267426484283635825972804730948),(1563,106115490054304),(1564,102767107193236858792910900),(1565,1013431976446255264),(1566,1013428677844263072),(1567,869295895099072672),(1568,1071953480082833553),(1569,127008760971335),(1570,936861431831044165),(1571,9224227824150620029085),(1572,1148524020201046182),(1573,139105000005820),(1574,127008760733831),(1575,140203706310846),(1576,1148524020201070752),(1577,4645196746266301799042285558898852),(1578,140204511650014),(1579,9335169517713169547433),(1580,99135754491495030840434705),(1581,1130533264211607716),(1582,15348186522466875359270),(1583,8191210148874247389329),(1584,7674750854956036792455),(1585,9298023808193663434908),(1586,8449437547608159715461),(1587,131403989008559),(1588,101167217893526),(1589,9335183005970720981142),(1590,13208364209916567396390),(1591,31435207625808195483107336),(1592,1017928977191755954),(1593,1148519072197345430),(1594,8301827554674377588872),(1595,6936718953624775065733),(1596,13208332683068834390054),(1597,1116971876787560489),(1598,140200686035094),(1599,8781650092015966797969),(1600,1139521219596877969),(1601,1013416031379914924),(1602,116558702747783),(1603,12101519022650443767849),(1604,139101174472878),(1605,130857387729094),(1606,1720444885033402430),(1607,99135754459968184181366789),(1608,1139540463466348708),(1609,140202632134828),(1610,9298185943824139460677),(1611,114361021358189),(1612,229254349103172),(1613,1139540459775164573),(1614,968389378672681031),(1615,139100838830254),(1616,140204712902846),(1617,118210252177589),(1618,9335079425378516115624),(1619,1130522268155822230),(1620,140204510666847),(1621,9408956488511255027847),(1622,1139548711078707404),(1623,139102919516317),(1624,118209647976595),(1625,118210453504178),(1626,14429986997),(1627,1531277205727518788),(1628,1585336894333083677),(1629,1585336894333083733),(1630,140204712845502),(1631,106115490029732),(1632,4685909895568832315421),(1633,9408956492909435797708),(1634,16980082875),(1635,140204712902849),(1636,887303695062114436),(1637,864779643436367888),(1638,972894631594729629),(1639,136354408882380),(1640,136353871995081),(1641,1783486482179801134),(1642,34714633589413080599290772618992969846256446783492),(1643,62871559003799854209179781),(1644,1148524020469465248),(1645,8486371573100229017768),(1646,1585335794821406800),(1647,12544348975607361216585),(1648,208915598762076),(1649,118211795820692),(1650,1139516820744937641),(1651,208915598639163),(1652,4362412049),(1653,140204712902837),(1654,136353871487108),(1655,1720444884831576111),(1656,1720444884026400827),(1657,106115624304785),(1658,1148557008503054436),(1659,118761685926086),(1660,37480722203628425615786028),(1661,262470492148165809933201719312),(1662,1639378441399271473),(1663,8191327264458147487945),(1664,153937466957831),(1665,17114833118),(1666,1477236208014221353),(1667,10293760624173689438274),(1668,1603340298196131876),(1669,140202632290485),(1670,999917329072046230),(1671,123314344747336099095494722),(1672,40136536883241),(1673,566250962201062673701670034863768805589014),(1674,18790817797),(1675,841831266974935055394060419076),(1676,77077507516114300250071190),(1677,108211847831768195333365839),(1678,139101174407316),(1679,140203236393136),(1680,13134568226422474448964),(1681,981897982156251301),(1682,980480551227314684194674253890),(1683,139101174407332),(1684,118210252128422),(1685,139103724683452),(1686,144296507045551183650236801157543720534039),(1687,37480722140567033904218156),(1688,210015244607582),(1689,4685968442362645954608),(1690,881519697280694527872081698889),(1691,140203236507838),(1692,1071986467176579217),(1693,13208337187768912502791),(1694,118211795779732),(1695,12101532530700077023273),(1696,129756131041456),(1697,14094897809210108289103),(1698,1711436586065633325),(1699,175930383802427),(1700,99135754568059523376398344),(1701,108312969494662),(1702,12101532540045925842961),(1703,10920940922624901677063),(1704,1026940575633997924),(1705,14020966716625669070893),(1706,1148555359436914878),(1707,1040449725718405270),(1708,2531350),(1709,10367538570177045381128),(1710,468400752277356552),(1711,140203236311206),(1712,14094897809208564785231),(1713,968391031027835037),(1714,1148557004878749853),(1715,140204712566957),(1716,932341890627543180),(1717,127008023109777),(1718,8043748802220925706372),(1719,1148539963723727005),(1720,269902968788186869195566759980),(1721,33551602663459632861003820),(1722,13960085613),(1723,140204713115829),(1724,14905446628855839596585),(1725,15503999151),(1726,106115490029744),(1727,74961075566961964667256977),(1728,238052790771771),(1729,1117024114731335884),(1730,572024229194113086),(1731,136354073288905),(1732,153948272525353),(1733,15101190304),(1734,108202698242201285109817351),(1735,4362584072),(1736,53332622835720),(1737,9150287691929185067090),(1738,1072113504565287500310502473736),(1739,8707800064226833440901),(1740,9334989362732958195845),(1741,193520556802127),(1742,15503769775),(1743,35738288988177),(1744,1139548157161939118),(1745,572025878663118940),(1746,247610980104290664207699984388),(1747,8412697195593711812805),(1748,1148554809681100897),(1749,1148548762367148230),(1750,563017030878896190),(1751,122408425186410819356295234),(1752,119688342092277903713206338),(1753,1004420928631717972),(1754,136903627808916),(1755,3375112),(1756,15680628734509202309161),(1757,140202162454706),(1758,9408965499558397796542),(1759,1585335794821480533),(1760,1585335794821341201),(1761,1585335794821480477),(1762,12953534641),(1763,8523395679381877997718),(1764,869298094524858513),(1765,959376134184804486),(1766,968391031363379333),(1767,1711505855499567196),(1768,972888033719361671),(1769,972891882211819653),(1770,626466576952123676612821041328),(1771,7969952822025031950483),(1772,563003286044205141),(1773,436900847076155474),(1774,1715941285204705342),(1775,16711868617),(1776,8523395679932774531204),(1777,2941209),(1778,1720444885033402462),(1779,140202162454709),(1780,140203706155153),(1781,436900846270750761),(1782,436900845800726545),(1783,129756332138641),(1784,7564011834922329342097),(1785,17114833101),(1786,936844940499099788),(1787,17114579119),(1788,7859141737249454276765),(1789,6493974569610130817159),(1790,107599010100150317097787465),(1791,1067478469435760772),(1792,12101960372664677203976),(1793,257522057164280582913217036324),(1794,18790621189),(1795,13208337187768711651407),(1796,175926222888977),(1797,127008761045158),(1798,1148538315999994054),(1799,1531279404817883141),(1800,140204444541154),(1801,1076486768202145926),(1802,1585320401457192977),(1803,1035950524204638342),(1804,16980590821),(1805,16980418779),(1806,125908041703600),(1807,1148557006153957560),(1808,16980082861),(1809,563003286044246099),(1810,131404995559591),(1811,569517707998579934010404946054),(1812,1531273906789957661),(1813,139102180974737),(1814,62870636653085369849487496),(1815,120410819035284),(1816,125909249466541),(1817,1860038328989687830),(1818,1121527164602957921),(1819,129757876101284),(1820,129757876101316),(1821,92369111253032),(1822,972895731307823254),(1823,7859128219301800099880),(1824,127008962560135),(1825,1531279404817883209),(1826,12618036868861838041110),(1827,1035941177416278159),(1828,104465953898535),(1829,1121527164602982497),(1830,37480722203628425615786021),(1831,56826646987983072070380302455825514500),(1832,272378244514564324466885181462),(1833,118761551708229),(1834,139102919237789),(1835,136903627710648),(1836,180875837481028),(1837,1148539963119648940),(1838,869299194305118383),(1839,1035925232349929606),(1840,129757473218736),(1841,314470019275912684101796749334),(1842,1540353673946374166),(1843,8449437547608159789189),(1844,972895731307823239),(1845,1004389038701052044),(1846,17614238568164834107939210088591933458),(1847,1013431976379097248),(1848,186923352809557),(1849,1126026915805282482),(1850,3557179414),(1851,118761551708293),(1852,50583239688214),(1853,1531277205324726301),(1854,172881056715514734135695860051527869030406),(1855,140202632265903),(1856,123709958054089),(1857,972894630990553221),(1858,123709957603473),(1859,14315015698960621871108),(1860,1071983720075485385),(1861,1148544913740783817),(1862,8301967182757513920662),(1863,140202833731774),(1864,8449626707038980866180),(1865,54407417703705208844353558),(1866,8449581680390569533588),(1867,8523409190731657060485),(1868,17114456254),(1869,24483625863555102776827908),(1870,1139548160517480621),(1871,1148557008569901229),(1872,13134550210372281212969),(1873,17114833071),(1874,31435797993673398306619428),(1875,972895731106570390),(1876,139103590383780),(1877,549493036112322610),(1878,16711950551),(1879,1013431976446263441),(1880,999917878962176135),(1881,1121518367436087431),(1882,616563660990074482535658275016),(1883,123709555318944),(1884,123709958062237),(1885,977398781112287329),(1886,22817710147),(1887,27985092675),(1888,1148554809681158241),(1889,123709555343455),(1890,1139541011276013700),(1891,153936527015953),(1892,968391031967555785),(1893,118211795853513),(1894,8191322758109539254407),(1895,972891332455989384),(1896,1130525566757953671),(1897,1126026365982359730),(1898,140202833739936),(1899,129756332171439),(1900,118761551200403),(1901,139103590383803),(1902,1071986467646464175),(1903,127008962543780),(1904,1013428677374501024),(1905,1139534415481462938),(1906,382851052867067954),(1907,16980476115),(1908,1139540462594072772),(1909,1148541614534819985),(1910,4685968444013859700798),(1911,140204712960188),(1912,62871706577752443885592712),(1913,7563957791726800871560),(1914,228704257720327),(1915,140201692881072),(1916,169331569106985),(1917,97867676172351),(1918,999919528296767638),(1919,8449559153044570308740),(1920,125907236135081),(1921,17114833125),(1922,172881056593832657425963186654783232688134),(1923,175934679687233),(1924,32040297616812779986280454),(1925,98967322140813),(1926,125909249400996),(1927,140199679279254),(1928,103366241099924),(1929,125906229469332),(1930,65289853509024612403519621),(1931,1148517422661345425),(1932,2990417),(1933,12349505588),(1934,1139540463600345245),(1935,72241804197143180798927044),(1936,1531279404348096585),(1937,139101979844796),(1938,16711950549),(1939,4686036004055785652309),(1940,887308094182588581),(1941,71335072983966311997833381),(1942,139103590318248),(1943,1139514621720789020),(1944,1121513417351659677),(1945,4686036005155297280085),(1946,1878069770600489028),(1947,959366236768223379),(1948,140204713033900),(1949,139104999694510),(1950,1117016417277452433),(1951,1148540514217754688),(1952,563017030140936221),(1953,1121501865969254464),(1954,107598235323386772274618404),(1955,101166815166614),(1956,101166815191190),(1957,1040457422434017446),(1958,188022327394323),(1959,1441305819433410601),(1960,1540287703248609299),(1961,18790817809),(1962,139103724937380),(1963,9150598492536249680032),(1964,140204712976574),(1965,75564874335441879278198931),(1966,8449626715836416032917),(1967,77077802650529023699435670),(1968,14093884498193632993367),(1969,1531292599292977237),(1970,17114808542),(1971,1031441426750709908),(1972,563000536660860957),(1973,108202919607636519910301769),(1974,108202919607636520111628361),(1975,16980025517),(1976,123709958037705),(1977,1540282755446358035),(1978,12618036865013211799574),(1979,4848065412375731341483195644313735),(1980,901327947572963502295234478148),(1981,123709957972128),(1982,106114214838422),(1983,846764701413228677),(1984,126041880375620437686001705),(1985,8523409192380991725769),(1986,1720444884026613847),(1987,2576128491667288936085707345477676),(1988,20670013493),(1989,124808865546388),(1990,193520556818509),(1991,17614238560735380151456110419145769004),(1992,12876304794493026664514),(1993,262463237744553761983627837444),(1994,144294679032498808326202026140991415001134),(1995,8412679160296561352741),(1996,76775497444674020832575662),(1997,130855843766437),(1998,14093884489946423287870),(1999,1008926177124515936),(2000,139104194502857),(2001,614085362469514625425823998102),(2002,99135754568063921825587268),(2003,122060287959187),(2004,139103590547632),(2005,1387164214124494889),(2006,828759099802173573),(2007,16980476083),(2008,562997787881807901),(2009,1067448230181314708),(2010,1062975419295572101),(2011,864795044384989340),(2012,1040455773166313607),(2013,119687567288493311217205314),(2014,1121500772364001430),(2015,1148555359906676908),(2016,2150158272886700121074969509773318),(2017,959382182505652357),(2018,1022421581635739802),(2019,828758550046113927),(2020,89464348029142593159110664),(2021,8296505868377000569016056218558481),(2022,8486358059002610696360),(2023,1013428677374386321),(2024,136904298913985),(2025,954875284611965077),(2026,8707894651362471149736),(2027,106115221553312),(2028,130857723240593),(2029,2150190453584401461496005454520324),(2030,896324638145159302),(2031,9187491977934352736390),(2032,2576128492272046993798198600974340),(2033,3837377660034230853640),(2034,810742502202318997),(2035,1261109062478929942),(2036,1720480069539602523),(2037,14093884496543895789647),(2038,1878056575655551029),(2039,1013428127954239648),(2040,12618144960200965808201),(2041,3991977687542609296293890848450006720660520964),(2042,2150098845719447346883892655210500),(2043,89464348029149190027550728),(2044,107598235323386772274356229),(2045,136900741767318),(2046,106397573658627413568462856),(2047,841827035181132546334219354116),(2048,14943123743887035875334),(2049,12101532530700077006889),(2050,14647106653327127003140),(2051,1842020080779714564),(2052,6896281739058852450239932426371095),(2053,1585320400853270605),(2054,337597495687322773494492992851841548558389),(2055,14905541226988472623148),(2056,67102983902946036691419280),(2057,93091199117336788429250566),(2058,1387137825644093485),(2059,1711436584052203597),(2060,954875284611965065),(2061,15976758422209103831069),(2062,153937466695687),(2063,17114833121),(2064,1012738319093439253098075930628),(2065,115465033918169381509677135),(2066,17114652897),(2067,17114833127),(2068,9335007370533055725714),(2069,2150175606465433851069546549665796),(2070,9335079428127295185064),(2071,115461750888651257893732446),(2072,119687567144357779625852969),(2073,247610980067397176060280905734),(2074,6789212564924643917876),(2075,25502392427),(2076,871613155500394659892387553359),(2077,169331569106989),(2078,67132017694849742826171789060352581640),(2079,1013428676904665284),(2080,2150158273491421285300415744196626),(2081,124807321796758),(2082,127008761233543),(2083,869295895099048086),(2084,169328347815977),(2085,89464532510089730620424200),(2086,7305658333200229924999),(2087,1585320401457242183),(2088,140203236565190),(2089,1148515773058433174),(2090,139103590449316),(2091,1148543811141468212),(2092,9150598492536249680029),(2093,140204511649982),(2094,140203236565158),(2095,139105067114692),(2096,7231934393003637768244),(2097,104465954029703),(2098,15101313169),(2099,1135026966690889852),(2100,140200082030758),(2101,13960085615),(2102,1148541613527924911),(2103,125909249401001),(2104,1148519071593341078),(2105,17114579116),(2106,981897982156013608),(2107,13134568226422474448932),(2108,886453928013460644046087454743),(2109,59243416400319521383055493),(2110,1117024113858846924),(2111,14020912673430140526628),(2112,1148557009240957109),(2113,12617964804669790404615),(2114,13134550211474074664996),(2115,123709554950289),(2116,6494042131851214160008),(2117,153933104422919),(2118,3557064726),(2119,95669055627419),(2120,9334836215603663110289),(2121,1148541611312906280),(2122,125906699329705),(2123,1564844),(2124,572010484829167645),(2125,56494218272293882079912872692806729734),(2126,9371648620262064889941),(2127,139104127238318),(2128,1040432681140428950),(2129,124807321944230),(2130,104465954054279),(2131,1117016417613070540),(2132,3726625153942800277521),(2133,9334903782793823985814),(2134,1387168612171005997),(2135,1139534413736378537),(2136,1139540460714705068),(2137,9335065917328748642473),(2138,123155436830816),(2139,56831393532348856878730955387725955094),(2140,123709957988512),(2141,8191138089630942077078),(2142,896317492863058052),(2143,16980418756),(2144,9335169517714042159261),(2145,465523892247261688449806176431551201599492),(2146,9372022476213258363054),(2147,869299194305134752),(2148,1062963875161702575),(2149,16644235396),(2150,12080980020),(2151,140204377366732),(2152,436895898602283030),(2153,572025878663061589),(2154,7416383847383662993544),(2155,563003285440184342),(2156,9334903780586948034588),(2157,139100838903982),(2158,1927609368179474524),(2159,123709957578897),(2160,15680200880999730036744),(2161,1116985627528806532),(2162,1139514621721649175),(2163,74961702756263220376477820),(2164,614087478311041851218494939207),(2165,125907840344228),(2166,1148554259522642124),(2167,1148557009844944998),(2168,886396504000112941366606348311),(2169,138548599619708),(2170,2535563671855448907461402672087084),(2171,8301989711202689261700),(2172,1117016417277452492),(2173,136354543108256),(2174,1148557009845280969),(2175,16980418724),(2176,140204712902813),(2177,1148557009845264541),(2178,614069342394182412318945239125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x425c883c1df05d9 0x3edc7d08a890cfa 0x175c3748faf0a7e 0x167443584c10c9a) (w 0x13ac80f8f571b16 0x19458851098a0e 0x3812885c3af150a 0x11043bd90071f96)) (q (w 0xbb2702c4d32152 0xacc186817717de 0x425c36286e50676 0xa24883867c9f97) (w 0x19347d088af1f5e 0x21ac2ce8fca9f43 0x2a2484b901f1f42 0x403c1b94fa1898e))) (q (q (w 0x40ec0a480bd1f97 0x1d1c38f87530252 0x24d43f1870f0f4a 0x11d4702493589e2) (w 0x252449a85691f42 0x44240c0887d2216 0x1c6c085810d021e 0x134c80f89a1201a)) (q (w 0xdc44978085056e 0x441444e869112f2 0x34b45d78fa49f43 0xebc2798e7d0fbe) (w 0x163438d810f09a6 0x3e96705822a9cfb 0x425c17686a70566 0x42a43278f1ca153)))) (q (q (q (w 0x252431a898f03be 0x163438d810b1cfa 0x1a4449780850da2 0x37cc86746359f42) (w 0x3c764d08e7d9a06 0x3a6a31ac0850c6a 0x14342e084770822 0x40ec0a485850026)) (q (w 0x27144028d030252 0x26843a3871f0ea6 0x42643f187d9143e 0x18d444e8b070ae2) (w 0x3e84348808509a6 0x12dc2608d228c6b 0x43fc47190bf0d8a 0x426c16048e39c32))) (q (q (w 0x3a6e5308a1f150a 0x26141b882b711c5 0x18d48828979010a 0x340c4d046918d22) (w 0x2f0a7d0c5850b1a 0x268426990bf086e 0x2f0e7d089852206 0x227484c8f031341)) (q (w 0x18d44c286911786 0xbd48574635810a 0x18d448780850d23 0x19b4203509b92f2) (w 0x191c64483d90ce6 0xa74347838b0d1a 0x170424e84a91292 0x2c1c2b88a1f100a))))) (q (q (q (q (w 0x5fc0bd887d113a 0x141c275845306b2 0x3e8417a835109a6 0xd44361820288a7) (w 0x14f4229420385ea 0x114e27585070b76 0x21431a890f2136 0x109e17c8426810b)) (q (w 0x1ab284dc8230c15 0x141c27590af8a76 0x3400387cca207 0x441e1328c9ea20b) (w 0x44360d083af14cd 0x2b942788e6d09e5 0x1e143c689c514f2 0x1d940fe4e6d89a6))) (q (q (w 0x123c24385d28ecb 0x31662548c58a21f 0x1b0c37d84951941 0x444e5ae88dea223) (w 0x2b3288ac9ab1ea5 0x34542b687b513fe 0x27fe26987231bb6 0x41ae15084cb20d5)) (q (w 0x443488bc69914d5 0x44663de89b6a21b 0x44360d083af2219 0xa5a88dc7bd1ee9) (w 0x5fc6e48391063e 0x2e5c092511d86b2 0x3f061cb8fc0972f 0x211288fc0692235)))) (q (q (q (w 0x1f8c3ef871f102e 0x448e13682eaa243 0x43c3f1871f2025 0x449e591894ca24b) (w 0x1c7c4de863d1089 0x143c3f787e70dd2 0x1c7c160512989a6 0x44b60d08a64a257)) (q (w 0x402423a8a631219 0x44a447d86c5225a 0x1872894c6e50b1a 0x2bb40f283692086) (w 0xf9c08588891212 0x26dc583900907b6 0x1e344e28a7915ca 0x68489482c10f0a))) (q (q (w 0x163447d88c309a6 0x3cb2894cb571152 0x241c454912f856e 0x404a894cb572252) (w 0x44c688c840d00aa 0x38d2897d12f120d 0xaa415e51338cba 0x15450f87b5226b)) (q (w 0x10343f3806900ba 0x1634269850f2232 0xce43388f38881b 0x2224372913795da) (w 0x1b8431e9121160e 0x194c37051218d86 0x241c6818f3f2273 0x44a448986c32242)))))) (q (q (q (q (q (w 0x22a45ab88c309a6 0x6845e789b69e7f 0x443459188fe979f 0x241445488c309a6) (w 0x175a79fcb571e7e 0x44ba890c4c90a72 0x444c5ab88a91e7e 0x2d5c4854f3f96ae)) (q (w 0xd5279fcf3f2253 0x1a7c372513b8c9e 0x1b9289fce35227b 0x8aa8a0c90d0d8a) (w 0x2fec6954c47988e 0x24243568a632282 0x42a25fdc5bb09d6 0x45065768d2b83ca))) (q (q (w 0x219c44484cb1c56 0x143c7a98b070216 0x1e344e2874514f2 0x6845fd82c10f0a) (w 0x14ec484858d09a6 0x16ec28384eb0d5a 0x22a45ab912f1186 0x450e45488c297f7)) (q (w 0x3cfc5fd912f0c4a 0x2d5c88988a916ae 0x230c312825c97f7 0x244c81389091152) (w 0x3cfc3688b5717f6 0x2fee5d2812484bb 0x44be47f86292285 0x7ac8a2cb5d1e59)))) (q (q (q (w 0x14e489789072286 0x3cfc12e86ad120a 0x90c0e1425d96ae 0x3714335868c9e7f) (w 0x1b14363886b1b0e 0x451e059822aa25f 0xf04794912f1d39 0x177432385f90bf6)) (q (w 0x19dc64489fc9d3b 0x3a7e74f835517ce 0x3ca41e9832f1e45 0x191c2fc85fb005e) (w 0x15c444e512f8bba 0x3d6489d8686a293 0x17f289dc7c50cd2 0xe3a8a5c3c90382))) (q (q (w 0xad4172514d9912 0x12cc347514f86a6 0x1b146e283c11a46 0x84a8a8c5fb0bf2) (w 0x1a7c8a851538aa2 0x45463238c4b1db6 0x3b7a33bc67717cd 0x26128aac3c90372)) (q (w 0x26128abc62522a2 0x18c6ae51598c02 0x9d4150887d22b7 0x26f453d8844a2bb) (w 0x5a48544a7b94c2 0x7d44bc81cd0ba6 0x1d0c50f8767160e 0x22746c381290e7e))))) (q (q (q (q (w 0xc6403181330276 0xa8436382b310fa 0xdfc1c382991b8a 0x26140d084d304ea) (w 0x1d1c7a94169a2a2 0x2c1c43e87e3070f 0x5ec44e8a0102fe 0xd641c7515f89a6)) (q (w 0x263c4a4915f02d2 0x457c61b416984ba 0xd420b4c25d02d2 0x97417a84531402) (w 0x9740b4916191b2 0x458e2c28f5682d3 0x9740b482ef11e9 0x40a4072883ca2cb))) (q (q (w 0x13ac1c6817b1a3a 0x32942ee8bc106a6 0x71c6048d7c994b 0x45946524c099a4e) (w 0x9740b488f5131e 0xd4c1724ca583d6 0xab40ef8ce51a3b 0x329446c902985f6)) (q (w 0x9744c7816911ea 0x1a9c621850c82d3 0x42c22082ed0b26 0x15ec1db8d13200e) (w 0x29e427884f30ad2 0x1e143c68a61138a 0x134c4c281a10582 0x79444e892f132a)))) (q (q (q (w 0x7ac74e4c43931e 0x32244c789491886 0xcac198835311ea 0x310e12e8169065e) (w 0x322419783550ced 0x3eb48a780808cef 0x26a42a882f522a6 0x19dc4d08c4311b2)) (q (w 0x25240b4832f063e 0x311a0b4c25d131e 0x261233bc2ed03ca 0x37148ae8edb0342) (w 0x457c1ac838f11ea 0x26a612e915704ba 0x1cfc7a988bd10f9 0x28e245ec98514f6))) (q (q (w 0x331c86788bd0ca6 0x7ac8a88c08917b 0x26a417782ad13ae 0xe2c67283529353) (w 0x4582621c2fb053a 0x9744a4825d1352 0x449458349a982d2 0x44c2623c4d321a2)) (q (w 0x15ec3b94ca5979e 0x143427883e70ad2 0x1e143c689c514f2 0x134c383819f0582) (w 0x29e47148acc998f 0xed43c2878d138a 0x68453582c1076e 0x3ea2672c4d30bb6))))))) (q (q (q (q (q (q (w 0x34543da4e29898e 0x1cfc809878d14f2 0x43c0868ce51d36 0x322412884d3194a) (w 0x22744ca892f11ea 0x38a23dac32b0662 0x329631289851b8a 0x161428384eb1ead)) (q (w 0x25e4652915f0f6a 0x23d46448251188e 0x24bc1958331113a 0x5a44d4831f132a) (w 0x25e20b4c25d1292 0x97417a90b308a6 0x9744d4816911b2 0x114e1a990c682d3))) (q (q (w 0x1f323dac64d20e9 0x26a600680070016 0x4432652cba50581 0x39b44c64ce58c52) (w 0x39b487d89789cdb 0x4343138c6f074e 0x44bc4c783e12236 0x134c672898503d6)) (q (w 0x457c0348995125e 0x5a4204853f11ea 0x31be12e850709d6 0x4582246c5a70919) (w 0x3712637c25d18de 0xd4c1c58e6d9db6 0x349c177832b037a 0xab44eb8c091eaf)))) (q (q (q (w 0xcac0f58c0985de 0x6dc6294fa998de 0x40a44c74c5385f6 0x21462989850c46) (w 0x10242758fa911b2 0x2654637832b02d2 0x311c4bc408584ba 0x322480f889d04a2)) (q (w 0x263c31388bd0662 0x134c67289851d3e 0x22f647a892f132a 0x2364101835b0325) (w 0x9744d08a09117a 0xb02042c08502d2 0x1f9c38f8a850bd2 0x42c85441698fde))) (q (q (w 0x127414f868e8327 0x17a63278b628407 0x216042825d121d 0x976334866b0fed) (w 0x3ce233bd0970ced 0x22f647c87f78cd2 0x1a7c3638d7b21b5 0xd9c1154a098dca)) (q (w 0x42a4067843286cf 0xe9c3fb88810996 0x48c27980510216 0x1d1453c8f530252) (w 0x134c0d082c10f1a 0x1b1437048bd917a 0x1a3c34384bd04ba 0x25f212ec64f047a))))) (q (q (q (q (w 0x2c8c12e88bd0fee 0x3af4827900884bb 0x29e44058ae51a62 0x1e143c689c513d2) (w 0x134c0d082c10e36 0x42c8a048bd8b1a 0x163484c871b110e 0x2d8c19c888696c7)) (q (w 0x10ca5b1c8bd2132 0x42c02890a90c2e 0x3e7c2a28d130252 0x2484301866b0cfe) (w 0x311e326864f12ea 0x18c43984cb1531 0x1e743c687450252 0x1a3254cc2c114c2))) (q (q (w 0x9242394c53851e 0x1b1c7cf833b097a 0x311c57686e10d8a 0xed454c866d0cd6) (w 0x1d1453c84f3074e 0x684160878d14c2 0x134c12e8b6311d6 0x926591808506e2)) (q (w 0x2c7c16d84251abd 0x19a47ac8f3904bb 0x161482c900c884b 0x22f44bc82ab0a1a) (w 0x13cc1d390fd1342 0x1e344e2874514f2 0x141c27582c10f0a 0x684042899509a6)))) (q (q (q (w 0x2a661478c0c8557 0x92612482ab11e9 0x42c57683391a55 0x42642c6871b112e) (w 0x1ab44b884251312 0x9244c286af1646 0x167400342499412 0x60406e81710142)) (q (w 0x19fc0288c1d0216 0x4a4091864d0d02 0x8ac363830d0dc2 0x286336866b15da) (w 0x187c85481190801 0x2bb40be81e51b16 0x16740f391048557 0x60474290a91b16))) (q (q (w 0x1b8460e810b0c9a 0xcec36381290246 0xdc484b80a10556 0x133460e81288143) (w 0x284327823d0d1e 0x14ec160878d0e8a 0x2394356850709d6 0x25040d08a09010a)) (q (w 0x286124894911ca 0x1a1a124c66b1d11 0x2f1c15f430d84c6 0x12b42c385c0884b) (w 0x401c3eb8d0f0882 0xed47a98123134e 0x1cfc3f38805076e 0x18942ed8a7b14d6)))))) (q (q (q (q (q (w 0x24dc4c489930342 0x2d8e4fe84d31336 0x30364a6853912f9 0x3032623c53912e5) (w 0x2845b186ad13fa 0x2d8c4fe88f896c7 0x171488a887a96c7 0x21ee24e84b30996)) (q (w 0x425c176826d1595 0x42c43d8acb8456 0x2b2a43dc58d0e36 0x1b1c43d4c6f8966) (w 0x193c32686a30d8a 0x14ec43dc6e90dca 0x1ab428384eb0b76 0x134c89684f09a27))) (q (q (w 0xaa41538f929d13 0x94438f869d2092 0x17bc115881b1022 0x18f432786b70d8e) (w 0x3bd41db86e90dca 0x18942ed8a7b14d6 0x24844ba869d8342 0x29ee269897112e6)) (q (w 0x24544a0869d1285 0x344c53d8539128a 0x2d8c05084d30d5a 0x14e443d88ea8d3b) (w 0x2d8c34e88e50d5a 0x29e458388988d3b 0xb04338878d15da 0x206a43dc9931e72)))) (q (q (q (w 0x176c2f78a7ba256 0x193c43d8b078c4a 0x48a43dc1a10c7a 0x1d1453c89a72012) (w 0xb043c2878d138a 0x1b0c4cd89371326 0x134c0d0887b0dc2 0x269c25685c090f7)) (q (w 0x1f9c40287d30176 0x3a6c663823d0546 0x43c08685710d1e 0x225c22a84bd0c9a) (w 0x16145768d510e36 0x340c75185af0b6e 0x25fc4c089251312 0x13ac356853b10f6))) (q (q (w 0x2141b884d30a0e 0x189483b487b8b76 0x311e623894296c7 0x1e2c31e881716c5) (w 0x331e0d082c10dc2 0x311c6638cf512e1 0x21ec3568c0d0d86 0xc3243dc69d0142)) (q (w 0x1cfc4ff430d84da 0x1034087810d1d36 0x25fc4c08925081b 0x22f6269858d117a) (w 0x42c17683471485 0xcec09f85f3179e 0x19140fb822d039a 0x1c3c3fc88331af2))))) (q (q (q (q (w 0xa9c74490211a12 0x1d9c40b8ef50552 0xe5c1db8eab138a 0x1b1c3c2878b14c2) (w 0xb0453586a30d6e 0x68431285db198e 0x2141b886d109a6 0x250429c89708be7)) (q (w 0x22f43568c470be6 0x17ce34e80a110f6 0x11743eb843f19f5 0x5244d390210b82) (w 0x20142c28f531a2a 0x340c3a38753138a 0x13c43f187d9143e 0x221c7498571021a))) (q (q (w 0x238447884d3226e 0x1fac4118d1a887f 0x45668b8d1006 0x29aa43dc4d30f12) (w 0x15b443d81a3076e 0x1c8c6ed810f021a 0x176c31284d30e36 0x10fc47c858d10f7)) (q (w 0x23c4356853911d6 0x2f1a21fc8e511c2 0x10fc47748bd94e6 0x28434e85f311da) (w 0x1ba431e8b06887f 0x7dc84b8e488be7 0x20cc3228cfd045a 0x18940d0810b200e)))) (q (q (q (w 0xdc436883030246 0xed41db8085125e 0x18942ed84d314d6 0x1d1447a81a116c6) (w 0x1e2c3c68767102e 0x2844c781a10582 0x28621f88f5130a 0x10a40fbc23b0d1d)) (q (w 0x10a62fc8fd50bf6 0x17ea050cf2d0141 0x17ea0fbcfd503ee 0x1b9a21fcfd50476) (w 0x98c34446458d8a 0x41d432686e08d3b 0x1b0c68185af0b6e 0x1b1c637907493ff))) (q (q (w 0x193432786a30d8a 0xaf458189a6960f 0x2b32581c4d31a5a 0x10b41db81a702d2) (w 0xa9434a8acb0bc6 0x42c39186d11606 0x376c2b6871b021e 0x234a0d3c4d3010a)) (q (w 0x2bb419281a71a56 0x23543278b070dca 0x42c84c8885118a 0x69c4694b078e36) (w 0x1b1c57683391af6 0x2c1c37086e90d3e 0x23743c39099110a 0x235428386ad13fe)))))))) (q (q (q (q (q (q (q (w 0x234446088c9118a 0x232459188cf1e5a 0x3fca050c0a111b2 0x30b20d3c2a9054e) (w 0x2c1e37986ef0692 0x440a5e3c1cd149d 0x2f3e2dd80a10812 0x2c82606c4d319c9)) (q (w 0x311e24e863d07b6 0x1b1c637cd7b0455 0x42c88d4cc78d3e 0x1a8c663897f1596) (w 0x19346a884b70d8e 0x1b9437486c50c9e 0x134c606897100d2 0xce433682aa99cb))) (q (q (w 0x43c78242ab95da 0x410426985110a1a 0x271415e82a919fb 0x4a439f873d14c2) (w 0x130476b4d098ad2 0x15146a8864d115e 0x446c80387f90b02 0x1b4428382ab12fe)) (q (w 0x362c57689250812 0x34244b8889702fa 0x13c4279845f0762 0x33d44c480690fb6) (w 0x30344c0892512e2 0x2f3c05084d319ca 0x1a43ed8c388b03 0x22b22c0c0a10b02)))) (q (q (q (w 0x1a7c2fc85fb1e46 0x3aea3fcc6471896 0x13ac20486ad0a0e 0x339684b8174979f) (w 0x1bda2c0cf2d0b01 0x403c2c2837304ae 0x1c3c0c781811d0a 0x1a5415481a910c6)) (q (w 0x235477282c12216 0x1f644f487a5118a 0x237477a871f2076 0x1b4404287e32126) (w 0x134c1d784f3143e 0x95e4608bcf119e 0x160412b8f2d11a1 0x90c52442578142))) (q (q (w 0x17747ea85818bf6 0x29244c246f78c8e 0x1a7c7ea4bcf981a 0x191c19c8cf59c32) (w 0x23645e78c0d130a 0x3426050825711ea 0x1b1c19d82430bf5 0x2141b88e190d3e)) (q (w 0x2f3c60689850c8e 0x95c46c8d0911ea 0x169c2e640a18142 0x20f684b883c84af) (w 0x2f3e3b187e70079 0x4462606c73f1ea5 0x1d42684c10f00aa 0x7941024d13854e))))) (q (q (q (q (w 0x160632a85809a57 0x289a696d01f12f1 0x156c27448bd917a 0x2be418c80f181e2) (w 0xe9c542455b8566 0x2cc13886209c93 0xa466440b7816e 0x18862968f8284e3)) (q (w 0x428231cc5270c71 0x18945774cc985e2 0x10d60c0843495df 0x2fd2742c17d1fdd) (w 0x16d46754bf58736 0x34be1198d2e99d7 0x3ad26d2c3971b49 0x1b448304e898a56))) (q (q (w 0x3a6e1cc90329d27 0xd42157c321055d 0x15f47b4435185ea 0x2b7e1cb8ade9d3f) (w 0x41021f5c39907d5 0xe645bb4eb58732 0x2de13580b696ef 0x3dda6eace291ba9)) (q (w 0x13643914ebb8cda 0x35be1b08d6e8e47 0x18ea385cd310e15 0x188c7b645f78bee) (w 0xde01b8e9a8c77 0x3aea4a3c3af128d 0x1bac5144e9b84da 0x2b362698acc9453)))) (q (q (q (w 0x10ba75dcb5d0141 0x186275ec3a707b6 0x22a475d4ed7890e 0x1ba4363909e9d77) (w 0x3c165768ee58dca 0x3c8e25986730d19 0x2b3434a83b70bc5 0x15b439181691606)) (q (w 0x1c6c08784d31bb6 0x19409445e38b1a 0x3da617b8c229607 0x39f27b6cb770c1d) (w 0x178c4c74e7d9d76 0x3c1411081d72152 0x426444e892f1786 0x21475d89950c6a))) (q (q (w 0x26842c6871b0216 0x3aec4bc8ebb1cfa 0x455480689848bc7 0x42a408590cb0e36) (w 0x141c27589a12182 0x2140ef84c71512 0x1fdc75d85e3132a 0x1fde2f184c71512)) (q (w 0x21f449a85691c09 0x43c1f391090302 0x1c6c286810b021a 0x24bc269900d02d2) (w 0x263c4ca863506e2 0x141c05090c1113a 0x3aec47a808509d6 0x5a4471898482d3)))))) (q (q (q (q (q (w 0xdc428384eb2182 0x23d405085e3010a 0x34b44d041699d76 0x178c2dd87f702d2) (w 0x5a675d88f50142 0x429a2f1c6a305d9 0x3c0c4c247f78b3a 0x2684813898f0c46)) (q (w 0x24d64ca80850c6a 0x10dc44e8f211785 0x25e449a858d2132 0x5a44a480a109a6) (w 0x64c38d49359d76 0x21f480684cd1c56 0x1d1c0ef8b032182 0x3c8431187e3131e))) (q (q (w 0x18d4269850709d6 0x407c4d08995010a 0x430447141939d76 0x13ac49a8193130a) (w 0x28447a83710a0e 0x3aec0b48949010a 0x1f640858e328143 0x5a62698f210412)) (q (w 0x263c44e8d2b1e09 0x24bc4ca887b2132 0x163405082ad056e 0x156c11541939d76) (w 0x2f045688cc7212e 0x82615685dd1a56 0x134c2778ebd17c5 0x178c136869c90f7)))) (q (q (q (w 0x1b1c5e090970456 0x19146c386e70d3e 0x191c0508ebb066e 0x24d67a9887c8d3b) (w 0x21ec40784cb0e8e 0x1a7444e8571178a 0x16340c98985086e 0x8244c741939d76)) (q (w 0x3c844d28985086f 0x1cfc39e8a1f138a 0x64c4a480690252 0x28426984eb0a0e) (w 0x1c6c0858ebb0b1a 0x163427585070a7a 0x64e75d89a112f2 0x2044988fc71e09))) (q (q (w 0x227419b89b31496 0x236405082f12132 0x45245f140819d76 0x3c4c84a90e9066e) (w 0x25240b48985036e 0x26842c684d309d6 0x20405082f11d76 0x26844bc819311b2)) (q (w 0x1b4452d40819d76 0x34ac5688a0882d3 0x234ec2ad0327 0x1f8c3ec87471a2a) (w 0x18f456890b090f7 0xe9c1388c351bea 0x21f410e81811c56 0x1434028806307b6))))) (q (q (q (q (w 0x1f643a389c50252 0x131c26984f10fc6 0x13ac75d80a102d2 0x197c84d421d8a0e) (w 0x2b345bb84410fd6 0x21ec27983b70e26 0x189410e857b0ad2 0x134c34e898f0bb6)) (q (w 0x342415b892f132a 0x1c6c086810b11b2 0x2044d08169113a 0x3aec28384eb0142) (w 0x36847ad8104843b 0x31ac5388f1113ae 0xbc4156810b21ca 0x1d1c7f38ad090f7))) (q (q (w 0x134c28787ef18ae 0x26ce05082f11d76 0x2a244d9909710f5 0x13ac368821d21ce) (w 0x3aec04084c70142 0xed40f68e02843b 0x176c31280010c1e 0x29f44c78d150252)) (q (w 0x1f8c3ec869d0e8e 0x42c086810f0a16 0x24bc2698bd909e2 0x3aec46c80a1056e) (w 0x3240438fca8003 0x1d0c3a287310f46 0x12ac031827f0252 0x1dec0c087d310fa)))) (q (q (q (w 0x26542bd85d30ee6 0x446c85bb125e 0x164c2c284c70812 0x8740b4889d0b22) (w 0x28404089a1010a 0x675d850709d6 0xa24043cfad2195 0xbc456890ab03ae)) (q (w 0x39c18c8da0843b 0x30a40828c6b14e2 0x429410e8f1113ae 0x41788a89212e) (w 0xab4275850702d2 0x20426380a11d76 0x8ac34f8bc08003 0x99c5688edb1896))) (q (q (w 0x261471486470d0a 0x28475d84c70002 0x2dac46c40018102 0x432c10e89d68103) (w 0xbc4311898f1992 0x3aec04289950c6a 0x1d1c04080a1055a 0x25242698f210fc6)) (q (w 0x10da042cebb0002 0x141c28789a50216 0x1072073c4d309d6 0xf843138f5119fa) (w 0x432c104410580d2 0x4144c78e370382 0x27145d780e70b22 0x2364040873d0e86))))))) (q (q (q (q (q (q (w 0x24bc4ca84eb0a0e 0x44a489a10142 0x3aec04289850c8e 0x40db90fe8003) (w 0x3aec0508085130a 0x425c62f90ba8003 0x27f48408f38810b 0x28400080e79ace)) (q (w 0x16dc33a8c7e8003 0x41609a81708143 0xafa0b4ca610849 0x27a40b44209833e) (w 0xdda0b4c79b0f3a 0x104219421d917a 0x16dc1b7867a884b 0x12ae0be85d2886f))) (q (q (w 0x174a25cc4b90ba5 0xf4a31ac17d0fee 0x16742e8467b88d2 0x1f4e2588ee08d3b) (w 0x38da43dc6a705cd 0xd924d9c5dd1e56 0x157a2f4cf590bd2 0x11dc1f54a4b8276)) (q (w 0xbb41a386f494b7 0x187430f86a70cba 0x2b9428783db0216 0x2b362c689c513d2) (w 0x2f0e5688cc50455 0x2f164d08ab512bd 0x2f8e6bd8aed1411 0x19de371864f0ced)))) (q (q (q (w 0xf6c33b8d9d15d9 0x16342878ae50216 0xddc0f28efa9853 0x48c085867715da) (w 0x30a43f787a50e8e 0x19de5f1869f0d4e 0x2f8e44e8ab51121 0x30a64bc8ab512a1)) (q (w 0x403c40587b30509 0x874160822d0f1a 0x23644c281a1107a 0x180c4ca830311ea) (w 0x7cc1be428586e2 0x3be446547b391b2 0x1ab44fb853712a6 0x1d1c38f81290f66))) (q (q (w 0x3d3a61ac7ef0f4a 0x1e3453087450f3a 0x254c46581a10582 0xa1435689f70a6e) (w 0x143c572810b021e 0x30d62c68001186a 0x3d4c7c68cfb0b89 0x27a43a2880b1a86)) (q (w 0x315e15f87850f1a 0x23644c28c5f8342 0x232a63fc99511ea 0x14dc4a9895718be) (w 0x136463f86ad13ee 0x317e34d86930736 0x30d6000858d186a 0x481386771789))))) (q (q (q (q (w 0x2f142048c348cef 0x4a261ac001204e 0x29843a2879d0f66 0x26140d082c10f1a) (w 0x30a459188f511b2 0x33ea3d9c001186a 0x3e342e28cb908ee 0x1d144058ae51ea6)) (q (w 0xb043c2878d138a 0x24644ab88cb0342 0x1ab44fb853712a6 0xa1261ac58d0812) (w 0x2f3c2878ae50216 0xb043c28a61138a 0x23d446c89850342 0x1ecc33b8be3186a))) (q (q (w 0x409c5e2858d0812 0x10242c68c5f0002 0xa160009027178a 0x24d233bc06310f9) (w 0xb043c687450302 0x23644c281a110c2 0x30a4591895b11ea 0xb02142c001050a)) (q (w 0x329409447b394c2 0x1a45e7c1a1178b 0x23744c488f917c7 0x2b343c24c29929a) (w 0x30d678281e50582 0x3e342e28cb914b5 0x27144058ef515ca 0xb043c2878d14c2)))) (q (q (q (w 0x16343018c35111e 0x136462b4a5b928a 0x68452d869b0d26 0x24544648941128a) (w 0x1ad252dc58d11ca 0x1a9c56683470e7a 0x3c146bd81e5043a 0x18a447646b58b1a)) (q (w 0x105c5d84c359182 0x1712209c58d0826 0x27144078ae5081e 0x104c094873d0e8e) (w 0x1c7c4f6440f8b1a 0x1bbc6a18aba8827 0x217c7c68d311376 0x13642098417901e))) (q (q (w 0x30d420786930736 0x36da207c58d0c06 0x23040f28069159a 0x171235ac6b51e0a) (w 0x27144058ae50822 0x403c81d87850f1a 0x2354468870f043a 0x43c034805f118a)) (q (w 0x16340918129021a 0x1a54117870a9577 0xf7415e82c106fa 0x27144f487a315ca) (w 0x1cfc39e874514c2 0x2aee2c686031576 0x7ec65c82771681 0x1d9c40781cd1fee)))))) (q (q (q (q (q (w 0x1d0c3a389e9159a 0x4a424f84a30e7a 0x238444380691bd6 0x2aec46088f111da) (w 0x103e207858d0d6a 0x105e1cd8693082d 0x104c09480691181 0x103c26c84170e8e)) (q (w 0x30a42c6860314b6 0x3c944af440fa04e 0x3c9449f44139342 0x296e4a4893b0d6b) (w 0x26f42668d751089 0x9fc39f886f14c2 0x1a46ae812904ea 0x232c4a886290342))) (q (q (w 0x3c22422c95311ce 0xafc527803d054e 0x9ec53089c50ece 0x1cfc39e874304ee) (w 0x18a40d081291aba 0x233c4b8897500d2 0x2aee0d087b2807b 0x20446c89850e7e)) (q (w 0x180c01e8bb19e4a 0x23d479288ea807b 0xf60008845007a 0x1a43e3c1a10f8d) (w 0x30a6467897111d6 0x30a47928bb111e9 0x296c422803d0d36 0x2f1201ec40f0002)))) (q (q (q (w 0xa1401e440f80d2 0xa164ed8122807b 0xafa0b4c16906f5 0x2116154810d1ab2) (w 0x41224edcd430e15 0x5a4387900f14ee 0x17402a858d108a 0x136c086828482d3)) (q (w 0x29de2708bea850b 0x63a4dfc9bf0245 0x2fae81d82c10352 0x3e02614d00f0439) (w 0x403c1bb4c5794c2 0x31fe591895098bf 0x177435686470851 0x332613b8750998b))) (q (q (w 0x240201ecf2d0079 0x27a45824cfd96ae 0x2c1640788030e3e 0x4132684c0f71db1) (w 0x79c1fb811900de 0x455a8cfc9a5b 0x2f8c4834d59807a 0x36765ab88ff1acf)) (q (w 0x36766ce8b5711bd 0x3ff415382531a5d 0x2ebc40782bf149e 0x1d1c5308c570ece) (w 0x4a46ae873f0e86 0x367262bc1a100d2 0x2412697c03d1ab2 0x35663578f2505ee))))) (q (q (q (q (w 0x48a6cec2f71821 0x2d5c4614e039356 0x38147968d2e9c0b 0x41ac43e4d2f807a) (w 0x36442e28063160a 0x19b43464b058342 0x32041508c891c67 0x12746528f5310fa)) (q (w 0x252489d89a1160a 0x315a582c1a11f42 0x2c163688b050c52 0x1a1c42083cb1b05) (w 0x191c2a085f9087e 0x261262bc5dd1d3a 0x256c2838c57160a 0x16ec46c88f50002))) (q (q (w 0x1c640158504960b 0x2c144874c5787a2 0x38ca582cd2f007a 0x21845048c89070a) (w 0x1cfc0404385898e 0x26141c289491576 0x256c46c88f50dee 0x2c1448789790002)) (q (w 0x279201ec03d1a5e 0x3222040c6c3122e 0x13645724385815e 0x23c07e8160922f) (w 0x169c0588174960b 0x32962ee8aa89903 0x2c40ba848901b5 0xe3488383929a5f)))) (q (q (q (w 0x360e4548fa08727 0x42c2f1864f212d 0x27a440e4e7d83be 0x2684091873d138a) (w 0x360c3618e7d1152 0x77c89e86e90dca 0x3eb412381ca903b 0xa9415e41cb841a)) (q (w 0x163410e4e7d85da 0x39f41a3836d1342 0x39f648781df0216 0x163428784d9082d) (w 0x17a448789a1082f 0x48c39e8747138a 0xf430188a91cfa 0x39f6132822a8bd3))) (q (q (w 0x8ac19d81790329 0xbb41598faf0496 0xddc061834710fa 0x42c24e881d06fa) (w 0x4a409185c500a2 0x77c6c188a9121e 0x29843a2880b0f3a 0x65601e85e90f1a)) (q (w 0xf40ca88a912f1 0x21aa0cac03d219a 0x17a635086c5146e 0x1b8445784b71959) (w 0x42a412582951512 0x207645481df1412 0x59c7b84a898216 0x27b48414cad90c2))))))))) (q (q (q (q (q (q (q (q (w 0x261453089c517d6 0x238c39f873d0696 0x2524155812316ca 0x141c504881d195a) (w 0x243c4ad892f132a 0x407c4d08a8911ea 0x2d12155c0011152 0x43843a1481d80a2)) (q (w 0xf4155819491c7 0xacc2a88fac832b 0xd647be82e52196 0x65445481df05ea) (w 0x27545e8403d807a 0x1bbc1a3865d0c3e 0x163456686931376 0xf520cac9e9138a))) (q (q (w 0x3b9c51b42ab88d2 0x3dc41445518c9a 0x213607b884c9413 0xdf2544c0f71261) (w 0xe7a566c2c1045e 0xf441e5800b001a 0x2f460f382ea968b 0x369c00683a30a05)) (q (w 0x3c12656c00b000e 0xe6c2864d8383ca 0x11fc6694da78732 0x249e2898a33124e) (w 0xf8e02b83e31381 0x3e1453f834b106d 0x163424f8e4f09b2 0xe4e0c48392906f)))) (q (q (q (w 0xf8a383c7070eb1 0x97c4dd43e3821e 0x1d664938a330a1e 0x249e36284df15d5) (w 0xe4a519d0f90c69 0xe6c57243938662 0x27a43ac43998732 0x1d2e3a58759938a)) (q (w 0xdf41bb83491af1 0x3a7609b800c99a7 0x424275dc3bf0a05 0x32e46924ebd82f2) (w 0x1c3a692cf8d0b8a 0xda42f14ee18552 0x1b8415987029dcf 0x1c0e2f182ed0dca))) (q (q (w 0x114a06ac0a901a9 0x1b9437486c70c9e 0x3bd61ea84fc88a7 0x191c8a8832f19e9) (w 0x3bee26f84fc99eb 0x29844e289df0579 0x29c2788c73f0e7a 0xd6417a81d7010e)) (q (w 0x21e18f8dc51912 0x4352788cf110245 0x3d4c094887d00a2 0x33d44c28abb0e7e) (w 0x404a789c8d9056e 0x1a4094873f14c2 0x2aec606887c9e57 0x3c4c4c2817f181b))))) (q (q (q (q (w 0x43c795894919ea 0x265449782b71e22 0x3224128831f1b8a 0x114a043c08711b2) (w 0x1a5c2864cf582f6 0x5b42ac81749e27 0x30322acc0af1a5e 0x34be46c835919e6)) (q (w 0xbee14e82fb0715 0x2522621c32b1885 0x302279cc87d00ca 0x1aaa604c32b1886) (w 0x8f43454c438616 0xe8c6214f4f8c9e 0x34003800b0456 0x3d6474c85af0bbe))) (q (q (w 0x3cec75186c31942 0x1b0c78180810dca 0x140a621cea31be6 0x1c00583a30206) (w 0x3d663298b45001a 0xdbe361836f1e75 0x1b8473b8dff09f9 0x3d6e34d8ae49e77)) (q (w 0xb9417381cd142d 0x238e4718128942f 0x7c663c81f1149d 0x74447d890b1e55) (w 0x3cae03481f1039e 0x2d125b7cb6f083d 0x392c71c866b1c36 0x340814e1b8c8e)))) (q (q (q (w 0x21042608cad000e 0xe0c43085d7042e 0x125434543838662 0x140a7bbc4b72172) (w 0x43227bec5ff1fca 0xc7e18f8c891b8a 0x71a62ac59b18a9 0xab469382ef13ae)) (q (w 0x16dc6fb4f818656 0xdc450084529f07 0x68c1d985f088a7 0x3b927d4c6291f27) (w 0xcc467a4ee59912 0x3ebe1b08e9899eb 0x32b27e3c67f0ba5 0x3f9642089e30c9a))) (q (q (w 0x40a77ace771de9 0x2f8c4674fe781ca 0x19343508ef49fdf 0xe0e1c186e90dca) (w 0x1b946ff86a109f9 0xb1e16381010dd2 0x3f9412bc4b704ad 0x2d147ac8ee89deb)) (q (w 0x44e400583a29dd3 0x13f46848bd70d42 0x2f0a774cb451dd2 0x11c0ba4bc39ede) (w 0x314e3388c529eb3 0xd9a7f2cb1f06c9 0x721b3ce991f06 0x171a00ec221051e)))))) (q (q (q (q (q (w 0xdea7f9c4a30aea 0xa14800500984ee 0x40361e38fc2a003 0x140a804c34b2011) (w 0x8aa648cc910596 0x3cbc86c5029851e 0x335c63087c89e5f 0x3e442c14c6182f2)) (q (w 0x40ce02e90069f23 0x27a44e288830b89 0x4106698899a9107 0x2b9200ec0af0039) (w 0x350c23b885b157a 0x416613d837ca09f 0x1bba830c08f07a9 0xec1f546658cca))) (q (q (w 0x1ea201dc50d0a1e 0x394c20e43eb979a 0x143e4d283e109a2 0x12d625f84b520e9) (w 0xf8434b90790a25 0x128c2204e53934a 0x1d6c7f58b8ca0d7 0x2694729869309b2)) (q (w 0x27a46988a7d138a 0x18bc31d898a9ca7 0x1dcc12d8666a0ef 0x96e83b863b18f2) (w 0x107c20c80170779 0x41de1e284328ccf 0x1a1a80ad01506f9 0x80417650818cfa)))) (q (q (q (w 0x2e2a100c6a710f6 0x14cc2a84b8b87c2 0x420e26f8ba28aa3 0x424621c8043085d) (w 0x2182849c11905d9 0x17c4d6509b8306 0x43c1f48512935b 0x136e26d8f72a13f)) (q (w 0x25de1f08f5112ed 0x1c3a5efcbdf1ed5 0x79c84947e98fd2 0x42861138bc29ee7) (w 0x263c852cb571211 0x381670288d8a14f 0x243c7d080871a5d 0x3cac4834087930a))) (q (q (w 0x21e702808716ae 0x21c697cfef12e1 0x2d5c47f4087a14e 0x2b1a043c0871292) (w 0x219447c84a90b1a 0xbdc1ac911d1c3e 0x237c491862700d2 0x23bc47588e51182)) (q (w 0x25da043c08711ea 0x200c70fc9c514fa 0x2b1c2e2805700be 0x1c343be4f2b87c2) (w 0x6941a4834b0502 0x18f42f7837706fa 0x19cc3da470d8dc2 0x8ac147868d0d1e))))) (q (q (q (q (w 0x1c3436386c51c56 0x394c431879b1022 0x3cac24e84a30952 0x1e1c46e85db0c46) (w 0x234c46a88d1118a 0x1edc20e470d8a0e 0x403c3d88b71077a 0x67c0cc90070e1e)) (q (w 0x43c034862707c2 0x178c372477d821a 0x5b403e815103c6 0xa3c54c88351bea) (w 0x5e47828369015e 0x128c3be8bc48f6b 0x26242c68ac71382 0x1a45f189251302))) (q (q (w 0x1df600083e10c4e 0x1c343be8be312fd 0x1c360438c431a5e 0x211413d870f1851) (w 0x25145e7805d02d2 0x25342c681a1122a 0xfa44e04169927e 0x5a43bec10f00aa)) (q (w 0x24fc621894d0b1a 0x1c344a088c91286 0x32e46164169810e 0x203c31d83491fee) (w 0x1d1c53e8b710ece 0x221c094873d0e86 0x12a408588650f6a 0x2b1c4e0849d0946)))) (q (q (q (w 0x238462188f90b1a 0x239446080690c4a 0x23bc47688eb1246 0x2362043c08702d2) (w 0x2f3c4c241699e4a 0x1ed65d880868e1b 0x1ed45d8cf251291 0x3b0c28747b5810e)) (q (w 0x2bf44e28baf0982 0x4a412b873d0e86 0x14d4312884100d2 0x23bc47688e51182) (w 0x21e04387b511ea 0x27144f48f93106d 0x4a439f873d137a 0x3e0448789c1021a))) (q (q (w 0x128c254887d1c56 0x3e844d08ac7093a 0x176c312806901ce 0x24bc4ca898511b2) (w 0x2d7404383e112f2 0x2d744c74257810e 0x1d4212bc257010e 0x2d744a4450f8692)) (q (w 0x40f212bc257010e 0x1d1c3b58b712002 0x43c31287c10f6e 0x1ed603483e11382) (w 0x1ed469f849d1595 0x265449789c10216 0xab47b790a10c4a 0xf8403480e71342))))))) (q (q (q (q (q (q (w 0xdec376863a8f6b 0x1f043db87a514fa 0x110480389d0906f 0x20dc5c583ab0766) (w 0x1644832887d04fe 0x243c3da85850b26 0x1a40738f811342 0x265449782571ede)) (q (w 0x23644c28625010e 0x3bd2073c949131e 0x39c29a8c11058e 0x1712043c257010e) (w 0x21a073c0670eca 0x271420b4257807a 0xb1e093873d0e8e 0x1a4163810b0325))) (q (q (w 0x243c6bb89a1055a 0x95c46c86031812 0x64e4bc8949010e 0x39e13f84a901cd) (w 0x21c0c98b5d0079 0x31ea12bcf250327 0x1e8c2c2837d20ca 0x49c00887450e96)) (q (w 0xab4695810b2196 0x2364034892f0c06 0x35dc4d0890f1786 0x331c37242c7807a) (w 0x21c1638948882f 0x114a163c19304ae 0x21c01e82c70656 0x64e12b81930b76)))) (q (q (q (w 0x35ec30c8b190455 0x1bec34f86c90d96 0xb1e1ad86690f8a 0x114e752869b14d5) (w 0x1d2e0d08629075e 0x34823b2c10118c9 0x1abc4ca47b594d2 0x195419c8a38906f)) (q (w 0x1c006879893a3 0x328488885ab0016 0x226c89c89d106ca 0x1cfc5308a1f0e0a) (w 0x1d2c03489810252 0x228c4cc86c30c62 0x27446ef894493a3 0x2744592895693a3))) (q (q (w 0xbe417988d511e2 0x259c4cd8837132a 0x27467568994906f 0x20de4b3883712ea) (w 0xd640ba838519e5 0x28e63358c8a870b 0x259a534c11d0e2d 0x47417349d193a2)) (q (w 0x2652614c3471813 0x135c39b4c7b96ba 0x13742958cf69a5f 0x35de796899899ef) (w 0x35da729c62d1e4e 0x149426884f10ade 0x287c7298585023a 0x1d2c4c081290e7e))))) (q (q (q (q (w 0x23540348cf712ae 0x265447886311152 0x35de4f684f099ef 0x23543a58f2d1301) (w 0x255c4a286311152 0x228c4cc8e5391e2 0x161408e88b512ae 0x22a47964ec391e2)) (q (w 0x21644e486d69deb 0x18b477a89991a62 0x21546904f2d8c66 0xff44c586231a62) (w 0x13f407b83a7073e 0x13742958db51cee 0x3c9c2bb89571136 0x18ce319862d139a))) (q (q (w 0x18cc4cc8b251ca5 0x25147618f2d1302 0x18ce4ca894519ee 0x25d463d89951bbe) (w 0x20de4b3883713a2 0x3c4a42ac4670119 0x1b6a4e6ce0708f2 0x1b6e2be82bd1522)) (q (w 0x30dc641831b1b89 0x1fb485b431b9842 0x2746269874514f2 0x30864ad84c71081) (w 0x25ac77181631df9 0x17442e68c210002 0xbd453841638d5a 0x31ee01a81289843)))) (q (q (q (w 0x3882641c04d05d9 0xa5c8a64cf7865e 0x27541764e21815e 0x38845f789d31ca7) (w 0x5d429280470806 0x113409d8359023a 0x58c2968ee309c6 0x23a209dc1830b32)) (q (w 0x25aa4e9c8e70002 0x60c421813b05ee 0x14cc70c80868277 0x60c42182f712b6) (w 0x1b1452a803d0002 0x60c34e81eb0276 0x38861a888d894ab 0x1ac429a83511195))) (q (q (w 0x60c52a8e2105ee 0x297a09dc13b0002 0x21a52ac35105de 0xbdc421486190c2) (w 0xf4430884392b6 0x218670c835114aa 0xcac0de83530719 0x2d121c6cd2705de)) (q (w 0x30fc7be83811eee 0x4ec1978c890dbe 0xe34351869f06a2 0x21844218a490d42) (w 0x14cc10b85e8871b 0xf442180871ed2 0xd44430838d14aa 0x3d5c81640878306)))))) (q (q (q (q (q (w 0x355c6ff421785de 0x7a44ad844f0dd2 0x411c1748221065e 0x240028c07022e) (w 0x36744b5432f856a 0xcbe043832f129e 0x21c4a78c0712b5 0x18e408184fe86a3)) (q (w 0xe4c4b584dd0a4e 0x21c19783511b3a 0x30641cf432f842e 0xe0c7658af51ada) (w 0x1374293844f0c72 0xd4617b896b0276 0x1a4527825303f9 0xd444ad42538342))) (q (q (w 0x21c10b832f05ee 0x253c7e8895a865f 0x167c7744351810e 0x13742938639102a) (w 0xd4409d8d9d12d6 0x1a440438217065e 0x85e1d78d20810f 0x3f52197c4910d15)) (q (w 0x25aa1a8c5fb048a 0x21c000838396ae 0x167c2968cfe871b 0x17a653082bc8727) (w 0x13cc36fc3a71319 0x287c53085e90d36 0xbbc47a8abb130a 0x2c44043838d1fa2)))) (q (q (q (w 0xe347e8887d00c6 0x327c5af82e48bd3 0x2056372838b0d46 0x1b7e4c286df1509) (w 0xe347e880871576 0x18c094873f14c2 0x21c19588f4810f 0xd641c68fd1102a)) (q (w 0xe347e8887d0bd2 0x62c2d185d2810f 0x3f44043813b1e7a 0x1e3c0fd4087871a) (w 0x1a4404388d88277 0xe8a043c38d1fa2 0xe4c51e8fa71ba6 0x167c29684b107da))) (q (q (w 0x13cc31e8af2871b 0xe4e50f89bd0dd2 0x12c65dc8c1d1191 0x1c1cf8d6d207d) (w 0x17a6296800b001a 0x1a464b4800112b1 0x1e3e243800b0805 0x58a40ac4c115f9)) (q (w 0x60c73741638b32 0x5c27b48438b46 0x287c40787470252 0x146c2024861900a) (w 0x47c08b839e880b 0x25a613d8c1e92b3 0x48c09480351a2d 0x13482e4a4f9c1e))))) (q (q (q (q (w 0x4e41a04a55a0a2 0xd062b184408273 0x13c401a801717e9 0x297e091812909ee) (w 0x1472579c27919f5 0x22aa5afc3a10746 0x44cc6f248ab8302 0x307e2548ac6980f)) (q (w 0x27146018ca90a25 0x3dd42a6825a9807 0x26f44e28a7d1bfa 0x2dbc39f873d08f2) (w 0x176c30189c1024e 0x239a2a6c3e10c46 0x254c0348bcf16ba 0x30fc45488ca987f))) (q (q (w 0x20943df89ac987f 0x2b543004825a0f2 0xb0415e81970d2a 0x110c2348f98993f) (w 0x27144f68f749953 0x48c39f873d14c2 0x2f962be8be499ff 0x23944608c352005)) (q (w 0x3c8268bc8e716da 0x1652693c74b0d2e 0xf7c20c45958ff6 0x12647af44199c0e) (w 0x1d4224cc1750926 0x135c27847fb8946 0x37fe5488a969b3b 0x19bc703c4030a49)))) (q (q (q (w 0x383e37e86ff0d42 0x403a710c4870805 0x4747874e6f9b5e 0x3b8e88784009d87) (w 0x1472774c11d0109 0x14ac2804f138a5e 0x15dc00785029e5b 0x3cf615686aa801f)) (q (w 0x3ecc2ff82431855 0x1a5c2848f2a8487 0x30ae2cc8eb08a13 0x82a758c6930a21) (w 0x10ca178c2f103ba 0x13347e74f57897e 0x31f40248c489ebf 0x3527b4c2ad05de))) (q (q (w 0x272436e4f6f80de 0x272483f4f778f3a 0x9541a74f7d94c2 0x176c3128d1a869f) (w 0x1efc4d689769f03 0x204440c89c514fa 0x1d424bbc3e10bb6 0x15c70f4f938afe)) (q (w 0x15cc2e34e1f80be 0xfe451c4fa18946 0x8ec12388a49f67 0x2da44d048a58442) (w 0x3f3e55a894c96d3 0x2f127e8c6ad1341 0x25340348fef832e 0x2c52800c8dd0a6e)))))))) (q (q (q (q (q (q (w 0x40047e8502d9f16 0x1cfc0914fd19342 0x162c24f8b60a003 0xbc0158f2ca07b) (w 0x22a44d04f2d89ba 0x2da64af8b691fa2 0x3f4682382b30455 0x375a82ec5db1d49)) (q (w 0x422c1404dd789c2 0x1db4387877f021e 0xdf41bb82550eea 0x96612c821e8edb) (w 0xdf41bb8255043d 0x170c23c84ac8eff 0x14cc2e750798b8e 0x56419e8160a0ff))) (q (q (w 0x296652c8dc4867b 0x41721dec4570779 0x166477e505d8342 0x422e2d68b449dfb) (w 0x40fa853c069158d 0x98c826503f87e6 0x15660548aa70ab2 0x30ca553c4e116f1)) (q (w 0x20125bcc6950d36 0x3692619c80f2036 0x38c02a806908c6 0x3454094814909ee) (w 0x1d1439c8a790246 0x8be11782c088c7 0x287c4f3c9e711d1 0x36bc3ba501b8ade)))) (q (q (q (w 0x19446a050aba012 0x42c62c68da29a83 0xfb66b683ed000d 0x3ef26b6c3cb0a09) (w 0x176c3118e510216 0x95c01e88ef1246 0x20435689f70a6e 0x32845f385850cba)) (q (w 0x2c9447484eb11ee 0xdbc47b408191da 0x20682b808104af 0x23aa1b7c26f0455) (w 0x95c65e4fbd9d5a 0x20647b808113a6 0x206212bc8a91181 0x377c4e94cbd9016))) (q (q (w 0x415e47288f709d6 0x2392859c00303d1 0x415e82b88e7156a 0x274c85bd1450325) (w 0x415c20488f70a0e 0x37d2860c6af05f2 0x1d1c58150c9898a 0x12a403284210f82)) (q (w 0x35a66b4867ca19b 0x2db431187b51c85 0x23dc31e864713e2 0x3edc33e47b58812) (w 0x12a45dd8b0293e3 0x46c08a8b5e9777 0xe9c7494b5f9bc2 0x1f6c2b88e7b1c86))))) (q (q (q (q (w 0x230482b806911ee 0x1a43ed4de19152 0x3a4e82b88a91182 0x1a3c17b848b13e1) (w 0x65c6ae82750d0e 0x2db435787f90c02 0x1ed47498e7b074e 0x23dc6f086030c4e)) (q (w 0x415c03484090102 0x15c427588a91182 0xc08147b5910e 0x1ed459288e693e3) (w 0x3c123dad0c111d2 0x360c30f4d5d8cda 0x3a4e3d283769bc3 0x2c7417687c1068e))) (q (q (w 0x37841ed851b019e 0x239c20488ed16da 0x1ab445488c10a56 0x1ed46ae8e350d4e) (w 0x23dc82b90c111d2 0x23dc3da8d5d1c96 0x3cbc6ae913e9bc3 0x23dc6f087b5027e)) (q (w 0x378677a88f69abb 0x2d2a6e4c1851b91 0x18f437186c71b8a 0x31643dc89bd042e) (w 0x3cbc17b8dc910ca 0x189c3da813f11be 0x22a44608d5d11de 0x415c2048b6d11ee)))) (q (q (q (w 0x4304474852b11ce 0x33e2371cde111da 0x32dc10b8f811a6a 0x26f453e88091fee) (w 0x1edc5d7876b143e 0x176c31387c10f72 0x26f47bc8f208f6b 0x20c4094873f143e)) (q (w 0x288465b48318ef6 0x127c25188311976 0x1b8c3dac7b51a2e 0x14ac4738b6d00d2) (w 0x23a420488f111c2 0x189c04088f92182 0x22a44608d5d11de 0x1b8e6f088ed20ae))) (q (q (w 0x23842758b6d0f69 0x23b4313840911e2 0x1d0a3dac8c100d2 0x25640948ca71b72) (w 0x13f473b8f3b074e 0x1a43da88e709ba 0x2304204808111f2 0x357447790571152)) (q (w 0x23a43718de111da 0x237a040c8f72182 0x1b8c358808105ee 0x1ac625b88148103) (w 0x274a371c0811f79 0x23ac47b86e31e4a 0x61c2eb40818102 0x1a34125836e8dc7)))))) (q (q (q (q (q (w 0x10721b7c3090d1e 0xa3433e47b587ca 0x73462e48158d0a 0x197431e81cb1026) (w 0x176c311868d0d1e 0x204e6278e348397 0xc52418c31d071d 0xbdc78d4a2181e2)) (q (w 0x16d46b74c4f91ea 0x317659288f498b3 0x337a40ac8150d1d 0x19b45b34ca7943e) (w 0x364265bc31d065a 0x12a45de4d178952 0x30dc146831c9a6b 0x3b8a5a5cb4b02f6))) (q (q (w 0x1774645861b009a 0x12f470e4c379646 0xa346448e6c9917 0x36e625085be9abb) (w 0x3a428f85570d55 0x192471c455781ca 0x14926f0cb451b93 0x15c3c44e1d823a)) (q (w 0x5ec0b84e6d80be 0x29542004ef5823a 0xf7c7e04f1ba0a2 0x137428e4f2f87ca) (w 0x192c71c4f3b8a56 0x3ef64d387509ef3 0x2b22264c4c91dd5 0x1bca564c66f0b62)))) (q (q (q (w 0x5e477446658cca 0xad408b82e88de7 0x1c41f890769dd3 0x138407b85029dd7) (w 0x40145c65057878a 0x40162c6865f134a 0xe82504c0fd1411 0x3cec75988b501ca)) (q (w 0x27c600489f09d67 0x157e27e8fdd0abd 0x2b5a79dc0a901b1 0xa2e1458297063a) (w 0x11ca14bc3d11a79 0x36d256bcb450c92 0x13742958e771d66 0x3f7635c8f409d67))) (q (q (w 0x2e264de89c91711 0xf1e1e389591aad 0xa6014846f07a5 0x164c80784650ef5) (w 0x379437886d70db2 0x1c7c4f488531f0a 0x273283bc6b90f0a 0x163444149cd88ee)) (q (w 0xc2411e8e7c9107 0x12fe25f8f6e847b 0x4cc1768bef02d9 0x12c40924e7d8566) (w 0x96e301825a8963 0xecc26c8d3b2009 0x37f42f889a50a26 0x216c4de8abd1042))))) (q (q (q (q (w 0xf842ed858d10b2 0x323a2f8c623132e 0xe426c90050766 0x269431d85131bfa) (w 0xf842f8862318f2 0x2af442c89bd0b1a 0x176c42d88210f76 0x10042478dbc8be3)) (q (w 0xf340498472891f 0x13c422f8da48127 0xfdc8224c8f89e6 0x2aae2738aaa87ef) (w 0xab416782df0e29 0x30bc13782ec8e2b 0x302c2004d3b83ca 0x18742488dbd801a))) (q (q (w 0x139c27280090bba 0xc2416d82ce9edf 0x92400642cf855a 0x17ec23683d32183) (w 0x156c4d882c50bfa 0x138435080050bba 0x3be27380ef09ca 0x3bc1678f6f0c35)) (q (w 0x36f2077c5dd01d6 0x186c1768491022e 0xc4c36680090c3a 0x177415680ef0d56) (w 0x17ec23690c0859f 0x26c41648f5d0bfa 0xb3c38a80f901ca 0xc5418786cd0626)))) (q (q (w 0xab42ee80ef0d56 0x794718822a81df 0x3c32167c0ef0bba 0x34ec174822b0592) (w 0xb3c07782ad01ca 0x92c16944e78bba 0x3e9438ac1bd0bf6 0x177407782cf09ce)) (q (w 0x3d7463240ef855a 0x31c2167c1c12296 0x1134169822b09d2 0x17ec2008f5d0c96) (w 0x139e00181c12296 0x12c69d8ad1082d 0x2f0415681e70c3a 0x4178bba))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,527425932573040667241065750621),(14,7674764365205163180177),(20,116561655931021),(27,3689691127350883926025),(29,56826647007791321735487001621160362056),(30,139103724535895),(44,99135754523020228232028167),(53,178283314408939000453610389508),(60,1117003217700716560),(63,109962438246537),(64,136901278269492),(66,8191129075834416185489),(67,16980385985),(73,8707822583874506072197),(80,9408879922918737887377),(83,1216014784571498502),(86,4422080338314117699579800034803847),(91,8523413693230765957263),(95,9187519004480456163497),(103,1121523314164293729),(106,7674566190327542120583),(113,1531274456545288211),(115,257520848090801436303577874449),(119,127008962420883),(120,117661972979867),(130,8191340761509778399382),(131,1121513967375269952),(155,1126021967331434643),(156,76169411036720840517574803),(157,3300654586388159899674493626128887333768986628),(161,1026920227353051177),(169,62870636581021727692275848),(177,1139534415481471191),(178,1004406081533935756),(180,123709353689128),(199,762603103169222970812621963268),(200,138003005079700),(201,9335079439123485098071),(202,15238051027666000945239),(211,3991977687542609296293890848427492571015880708),(213,7221260807318735326679160785797124),(214,10773348923201055662084),(221,828761848849604741),(229,2542568098137664431524370533035937511407951940),(233,4685909894469455093782),(234,732949363142068955020605325318),(248,255046176679795866753950859272),(251,8707894651364350263464),(255,1121520017173192864),(256,1022421580360491158),(257,129753714663505),(258,97868280283286),(260,1387137825644027909),(267,107598382910852910686052425),(270,572008834085142581),(271,4649056922773817245740),(274,17114808545),(276,10920940906132697063460),(277,12483674284),(279,169328347848749),(284,15680218877804174147596),(286,12819341489),(289,69219341984059482428383380),(292,127008761307337),(297,89464348029153588610981929),(299,136901277679656),(300,4649056922773817229351),(301,59485508650031222213458178638443257922),(302,631421359645184164321138516141),(304,124825649438156246720233486),(312,108313439338637),(321,32038895664264827462058000),(322,6308945939),(323,20605184100368234344513846969725632540),(325,7121240437557399003276),(328,9408965503956914069638),(331,1031442526463230085),(341,1026935627428962436),(343,1148517422460141725),(348,3394439627833014984716),(355,17114652865),(359,69219342056123125189722245),(368,986391683225854100),(376,6678514081137014407303),(381,869299194305093801),(383,16711590057),(384,16711688361),(387,9150557956290641444996),(390,15839125671),(392,140202632241307),(394,124258908332187),(395,1013431975909269661),(397,1013416031379955872),(398,106115557081245),(399,9335115465172194959549),(400,103915996954781),(407,1062963875161890992),(414,623979814880775734392358338700),(415,1135012671898681500),(416,1010196854899879905402200621122),(417,1135011022027219100),(418,1121523314164293758),(423,1432213954964701233),(424,8707894651362471116941),(425,12953575596),(426,140200686117036),(434,17114325164),(435,17114456236),(439,114362028630192),(449,14362878038),(450,9335052406527920095377),(451,29058474001),(454,123709488226505),(457,126039851594060299825225796),(458,80273342496835),(460,1540300898059345987),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(476,11953868503918762827780),(477,11953940561512800755716),(478,11953940565911451246596),(483,1040449725718405317),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404100),(492,71637267500358471861739718),(497,51682885574663),(501,1463706163987136516),(502,981902929958609095),(507,127008761258119),(511,1035945575865450695),(512,963883583378350214),(513,1035941177416278150),(514,8486479664990051819654),(515,1035945575865442438),(518,11601851326022516525268698726946157741856665280553),(519,40135731519524),(521,139653077254228),(523,1139537714687156359),(524,886464203882927368394676707396),(530,7674750867053080797319),(531,1121523315170943126),(532,71335072983981706570006696),(538,17114603665),(539,140204511453359),(543,8707894651362471190696),(544,15053020595190753755202),(546,112709740839044),(548,103366442524836),(549,113809252466820),(551,123709488275652),(552,120406322233476),(553,31435797993682745162113060),(561,15827756825788771803165),(565,1139529467276435661),(574,12101532538946816909380),(578,128452427041132916653998094),(582,8302007724501015724182),(583,77078245336349749439611014),(588,77077212323189069018562710),(597,123709957996701),(599,14942295089804420415504),(600,1261117858101985302),(602,8043721778971679006760),(604,1013431975841890449),(607,7564070381716679786631),(612,1148541614534762641),(621,188022797295635),(627,38053735733816059364589012919568711813),(628,981902380739747986),(631,1531274456680013892),(634,1117016417613054112),(644,17282053273579747290263394208086032407),(647,21103644591356310488466182758950354988),(650,2891784),(676,104466155503782),(677,1585320401255923739),(678,2555893126203498307718973206216712),(679,454914145604149256),(680,1139534415078727881),(681,124826092304153396034289690),(683,68312389455026564260602003),(684,42207532655818064186526375102639046791),(685,75566202618122521378521275),(687,5071152112487018891551840580837510),(704,139103590695085),(714,262472306053458114634320543810),(751,15436906723),(753,138001461330070),(755,235303877705781),(756,8302016736099391078601),(757,4612068869479248314397),(758,169328750534692),(760,63639366473739561333462656788430659650),(761,76471494530323300605042724),(763,139102516584605),(774,3991983132392807325053001755908692344842821636),(778,1013428127618637984),(784,1040455223679312073),(793,7933000770585151496289),(794,1117016416606322845),(795,15237474523479968129046),(796,123709488275589),(797,13208364209366677250121),(801,1639370194458083372),(802,139104060399804),(812,136903493492920),(813,1135037413527748780),(818,115465919361883271307444302),(819,6653432566578965862614287772098630),(827,136349105856521),(829,954878033391034500),(830,1144045712428351662),(840,9335034403677772824780),(846,123709756735648),(856,1013429776953016372),(858,1121513418626170952),(862,208915598770235),(863,123315119627687931564097602),(864,140202632290476),(871,1144052860663316666),(877,37783433354946639397535773),(879,126041881028721548425076789),(881,1013428677374091409),(889,999917326320246929),(891,1139537714687148200),(897,76471642496132496156229782),(898,12545173132139743846429),(899,49183545467200383874201322732220628996),(900,1878069772278399068),(901,945824577910268267328631742508),(902,1117018055470555144),(903,1823994134176776196),(904,3318039),(905,1842008532686258180),(906,8449626698792509481108),(907,1013431976379195542),(908,1031448573777313925),(909,51682885672982),(910,562996686222671901),(911,3547445),(912,10920927395334150496294),(913,53332421566549),(916,24483625863555102978187268),(918,3318031),(919,3350799),(920,3481873),(921,3547409),(922,3252503),(923,3173137230899041058820),(924,3514653),(925,3350807),(928,3449113),(930,3514649),(931,3547417),(932,3318043),(933,3726683702386955296809),(934,3416349),(936,262470492037476332793191841836),(937,3547421),(938,3252517),(939,3350821),(940,8376949633909195151592244694401028),(941,3252519),(943,3350823),(946,8449568153646822473861),(947,3481897),(949,3547433),(950,435607954788804544792258213469948158820356),(951,14352044320389790793794),(952,1783483730447679532),(953,14499618272979467206722),(954,1819512527466643500),(955,1842030525603495980),(956,14794766178158820032578),(957,14942340130748496445506),(958,463922444504473607),(959,11806483719005640540204),(961,3187007),(963,9371909852130196578344),(964,1787965337157812228),(967,8486484173537817460935),(968,3252549),(970,436900847075991600),(971,3350847),(972,80273342496875),(978,3547457),(979,1040453574143393927),(981,3252585),(982,3285317),(983,3318085),(985,27984830500),(986,99135754595077822269685767),(989,3449161),(990,23018520584),(991,3514697),(993,3318109),(994,140203236270257),(995,454892702778335240),(996,756685010740740136),(997,1026900988382969956),(998,900800198816596040),(999,954843394345042004),(1000,262472305868950137102397882384),(1001,1013428677307343008),(1002,864771401797632064),(1005,2793480),(1006,75868175800576053846638739),(1008,1017933926738911410),(1010,137454121820307),(1012,14943123747737004294150),(1014,3514711),(1016,1134987379439861884),(1019,136354543165644),(1020,1139536614034833596),(1021,17614238560735380225243086713983975468),(1023,963850593599782998),(1024,1035908187637710950),(1029,3514721),(1030,1008886589873487968),(1033,9408961004756473987169),(1034,9372008965414309183681),(1035,3481957),(1038,2629769),(1040,3449191),(1041,3481959),(1042,48851238470740615188563245700779008005),(1044,810728206269186100),(1046,32947139744644019507281964),(1048,7121298993149788815517),(1050,7674638256168252850309),(1051,876630),(1052,657604719426961424),(1054,127005942448278),(1055,140203236507820),(1056,1139531116745236680),(1057,123709488177345),(1058,47832312872979),(1059,15839133777),(1061,229256563753013),(1062,959370085461631123),(1066,9887945740058032709636),(1067,762603103169222970812622249990),(1072,194069977014277),(1077,136354073264332),(1085,124807321944214),(1089,15238595941778422685775),(1094,8449622214435878797445),(1105,68725986992181),(1106,139653413183653),(1107,1126004373065261213),(1108,2039977),(1109,123709555400849),(1110,954875284611965093),(1111,139103322087600),(1112,139101979811997),(1113,136901949825159),(1114,1121518367436087446),(1115,123709488177287),(1116,125908511531209),(1117,17114808415),(1118,11843381704155617280053),(1119,8301958157414907936913),(1123,986376289861664908),(1131,75264118741675602070536359),(1137,468418346611163144),(1145,1035941177416278183),(1150,130857253478605),(1158,981897982156210240),(1163,12618144956902430924870),(1165,77078282130749907755303060),(1167,1148519071996018838),(1169,8486403092793753395252),(1171,1139532766214004893),(1173,15053034108739421585474),(1174,123709958062287),(1176,136349240836228),(1178,153948272066601),(1180,140204511166559),(1187,31133566511758590756855849),(1196,118210721669252),(1204,3837215526049129201672),(1211,7241077751165384189679242490216454),(1217,21104030009139818081447655068085469228),(1222,1387247788820561973),(1227,314474552969101674194794111049),(1230,103065538357658600845492253),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,981897982156275784),(1237,2892057),(1238,12101532542244949114885),(1239,53332622934038),(1240,104465954152598),(1241,8707903660211597377704),(1242,1720444885033271358),(1243,1540282755446382614),(1244,1878069770868924493),(1245,1720444882952806462),(1246,3416421),(1247,51682885550102),(1248,423386198426435592),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3416445),(1253,563009333559525456),(1254,108211478896886720404004943),(1255,4612235513113774637133),(1256,129661205255272507137081366),(1257,1139528367697461300),(1258,130857387319462),(1259,846777897163571333),(1260,1265559329550417942),(1261,7748752016770491247400335016730668),(1262,1013432525396541492),(1263,1540282755446104086),(1264,138003206545556),(1265,1139540462594072724),(1266,17114833132),(1267,12544749839404973596724),(1268,3383679),(1269,7969952822025367494789),(1270,20670210101),(1271,119858781192347),(1272,98966516703367),(1273,1067469668241670228),(1274,13208364209916567396422),(1275,977380080823631924),(1276,977386677893398592),(1277,2892061),(1278,17114833084),(1279,140204712460328),(1280,136350247157824),(1281,414360306131902490),(1282,25569009712),(1283,238060912050217),(1284,7859123709654858776628),(1285,3579091739247999860758),(1286,4686022494356415168604),(1287,210562987049040),(1288,15034155104),(1289,3449141),(1290,140204511576257),(1291,470472832083651593937569374281),(1292,140200081932438),(1293,107606942200102011332534308),(1294,140200082030742),(1295,3416405),(1296,1017931177758515355),(1297,139103590695108),(1298,436900847075991614),(1299,35738289086514),(1300,1148519071995133975),(1301,8523368657784919367830),(1302,3449173),(1303,3394583760615424368652),(1304,1121520016703504534),(1305,1117016417277411485),(1306,2892085),(1307,972894631594926281),(1308,127008962633926),(1309,140200082055318),(1310,999917878962102407),(1311,3468379737510635552785),(1312,21542379556),(1313,292768064196706340),(1314,972894631259349140),(1315,945882303675396962261567692846),(1316,16980418748),(1317,1126021967331868859),(1318,959370087072440467),(1319,102769025321361849212117070),(1320,968384434159108228),(1321,12416524340),(1322,140203236565127),(1323,123709488275604),(1324,68915893008024212008738984),(1325,109957605916744),(1326,117110941851805),(1327,102769025321356900939972684),(1328,3416373),(1329,16980222140),(1330,22884556836),(1331,3136315825087020679204),(1332,123709958054101),(1333,31435797993682746101760036),(1334,436899747094724676),(1335,14094753694022032171055),(1336,855785096015585430),(1337,3137857),(1338,210560839303216),(1339,7859114702455671259283),(1340,3514709),(1341,23958298660),(1342,3383655),(1343,1720444883154198590),(1344,139104194699472),(1345,1139532766213980314),(1346,229253879201845),(1347,1144045712428294318),(1348,9150544413602230616196),(1349,115465033918152339079282710),(1350,1279091020159754252),(1351,869295894495019144),(1352,3121461),(1353,3121509),(1354,37783433305389451108974621),(1355,1711437685778554909),(1356,936844940499099784),(1357,130855843242033),(1358,27649384510),(1359,572025878327337022),(1360,9408839379524223475862),(1361,37782916814591228576940105),(1362,2629929),(1363,118761551470739),(1364,1031448573777617060),(1365,1017933924859789459),(1366,972890232944361608),(1367,972894631259349128),(1368,16711876789),(1369,7121298999747529801885),(1370,16711852233),(1371,8191210138978240086161),(1372,274854729019115366590001463342),(1373,229254952820777),(1374,3449175),(1375,1724930340168548374),(1376,1724930340168548422),(1377,436900847076057129),(1378,31435650392705809278091272),(1379,31435650401713008532832264),(1380,140204712845519),(1381,936850989021233302),(1382,1441321209911746605),(1383,1031425481885720733),(1384,139100905971886),(1385,3449129),(1386,208923115102330),(1387,69219046912734741281742988),(1388,7261734054629726982670368962789446),(1389,563017030140936284),(1390,563017030140919888),(1391,262473514794756239832910438404),(1392,13134635782615975370788),(1393,101167217803412),(1394,12618144956902162448454),(1395,12581147876616525348872),(1396,6789194545579271790725),(1397,1126021967331868829),(1398,139100905914525),(1399,13134545706772720951337),(1400,4686022487209388245054),(1401,17614096561584327188257083269163917359),(1402,972895731106521223),(1403,101167217688724),(1404,137454121795771),(1405,3121495),(1406,981897982156111924),(1407,188572754493532),(1408,3579091739247999860806),(1409,18791079953),(1410,7859159740101682143365),(1411,63473212966837899587181743815665393708),(1412,153936527171606),(1413,15973613677),(1414,208915733127260),(1415,123708011643037),(1416,3407880),(1417,1860038328989663302),(1418,125909249663172),(1419,4612235510912603635741),(1420,1071976571437711533),(1421,130855844028589),(1422,12101519016052702871593),(1423,15973613741),(1424,267426484283635819374929559620),(1425,16711950537),(1426,16711868629),(1427,1135037963283595468),(1428,4362469398),(1429,176480005865580),(1430,12545173125541533229092),(1431,140204578291884),(1432,563017030878896176),(1433,46734747664392),(1434,140203706269883),(1435,27917819966),(1436,88515182559248),(1437,972895731307806868),(1438,1148548762098712766),(1439,120411020517526),(1440,519972560299795235629690440237428496515116),(1441,3448840),(1442,1031444175731146949),(1443,13245230641827243393032),(1444,12953493664),(1445,12953518237),(1446,37783433323425292444385353),(1447,309521886043794948981476966473),(1448,69219341839917903522791509),(1449,1711554783766872149),(1450,563017029335293981),(1451,2040001),(1452,16711876801),(1453,4685909894469455093830),(1454,2039989),(1455,1040453574210543748),(1456,3579091736498750930966),(1457,13134568225872583925796),(1458,4362584086),(1459,1135037963283333292),(1460,139649050722388),(1461,18791079977),(1462,8412616116498780954676),(1463,3837283095438648590344),(1464,124826276812127629019258942),(1465,27917885481),(1466,175933739245630),(1467,262474421489161483201370275844),(1468,563009332753883165),(1469,29058473989),(1470,136901345706132),(1471,31435650392705809278074888),(1472,2629913),(1473,68725651447861),(1474,6641584539998488272936),(1475,572025877857714205),(1476,15385147566807795408964),(1477,99135754595085519187116073),(1478,14610298737421724516418),(1479,106115557138606),(1480,208915598639187),(1481,1878069770264944708),(1482,31435650392705809278091332),(1483,3837138962656104988680),(1484,139103590695076),(1485,7674624745369370738828),(1486,2695176),(1487,216195324652584968),(1488,17114710238),(1489,140202431103133),(1490,2531609),(1491,9187505472788638302376),(1492,900812295524917382),(1493,1878047778421514276),(1494,828761849185280148),(1495,3481929),(1496,123709353951304),(1497,71333560125763489279221905),(1498,180875367694404),(1499,136901815607460),(1500,92368641007625),(1501,53332488560657),(1502,53332488617992),(1503,136901949825174),(1505,16980025518),(1506,3557064712),(1507,89466672318906876014436360),(1508,154487558414404),(1509,154487088627780),(1510,1751936540138848260),(1511,55528894308360),(1512,1040435979876483207),(1513,140204511707358),(1514,238047824592932),(1515,1031443076219117701),(1516,50583239802902),(1517,1148556458747240655),(1518,140203706245310),(1519,115758705980227952252215369),(1520,35738289045526),(1521,55530236583977),(1522,562997787881611286),(1523,140204713033918),(1524,12618144956902162473030),(1525,93091199274969922682601478),(1526,14295474323),(1527,113260906021007),(1528,1540314091527749702),(1529,175926222856209),(1530,32039670540121858879045636),(1531,563017029469773853),(1532,15973589168),(1533,20736819208),(1534,10920940906132697063462),(1535,38387232159450403762200638),(1536,13208364209916567248966),(1537,1022615550694565007523274342422),(1538,1531292598621872157),(1539,945861454169715186086032711774),(1540,118210252177586),(1541,125909249663177),(1542,1116971879203512361),(1543,1531292598487629853),(1544,136904298897592),(1545,127008962560166),(1546,196271215165548),(1547,1013430327178879174),(1548,118761685827731),(1549,423388948346871830),(1550,109960826789897),(1551,31435650401709160040374280),(1552,869299193432580246),(1553,136904298799288),(1554,50583239688200),(1555,109413756452999),(1556,118209849475135),(1557,8302021240249378291847),(1558,314470321470415540720478142508),(1559,130857387729071),(1560,3800443658184346378262),(1561,1589824000480419869),(1562,8412526037910505988148),(1563,75264413961647174977241248),(1564,102767107193236858792910900),(1565,1013431976446255264),(1566,1013428677844263072),(1567,1121521665768587337),(1568,1071953480082833553),(1569,2089213),(1570,936861431831044165),(1571,586846752337617685906125824068),(1572,1148524020201046182),(1573,139105000005820),(1574,127008760733831),(1575,12953485364),(1576,1148524020201070752),(1577,140201692618897),(1578,1148555359436939483),(1579,1031448573979041925),(1580,140202162528413),(1581,1130533264211607716),(1582,118211795648564),(1583,14906410433264178700332),(1584,515043811359164434478686937128),(1585,9298023808193663434908),(1587,131403989008559),(1588,101167217893526),(1589,9335183005970720981142),(1590,13208364209916567396390),(1591,127008761135276),(1593,1148519072197345430),(1594,8301827554674377588872),(1595,6936718953624775065733),(1596,13208332683068834390054),(1597,18790670343),(1598,140200686035094),(1599,1121512868937465940),(1600,8301967182756507205777),(1601,896320791397974151),(1602,116558702747783),(1603,12101519022650443767849),(1604,139101174472878),(1605,125907840344240),(1606,1720444885033402430),(1607,841829452995864779944466890756),(1608,626468994951327850161744879797),(1609,140202632134828),(1610,9298185943824139460677),(1611,114361021358189),(1612,229254349103172),(1613,1139540459775164573),(1614,968389378672681031),(1615,14020912730611725082677),(1616,140204712902846),(1617,118210252177589),(1618,1040457422299799716),(1619,15385147562958632165449),(1620,76775497444672370961154222),(1621,9408956488511255027847),(1622,68916815457829984342179988),(1623,139102919516317),(1624,118209647976595),(1625,118210453504178),(1626,14429986997),(1627,76170850058410522416906397),(1628,1585336894333083677),(1629,1585336894333083733),(1630,2924897),(1631,106115490029732),(1632,4685909895568832315421),(1633,9408956492909435797708),(1634,76473745609631424151191720),(1635,139105067131052),(1636,17614096554156082120668583234478899241),(1637,864779643436367888),(1638,972894631594729629),(1639,136354408882380),(1640,136353871995081),(1641,14906410433264178700329),(1642,34714633589413080599290772618992969846256446783492),(1643,62871559003799854209179781),(1644,1148524020469465248),(1645,8486371573100229017768),(1646,1585335794821406800),(1647,12544348975607361216585),(1648,208915598762076),(1649,118211795820692),(1650,999893686014886030),(1651,208915598639163),(1652,4362412049),(1653,140204712845493),(1654,136353871487108),(1655,1720444884831576111),(1656,1720444884026400827),(1657,106115624304785),(1658,16980123805),(1659,16980123821),(1660,37480722203628425615786028),(1661,262470492148165809933201719312),(1662,136903425425472),(1663,463918595274350614),(1664,153937466957831),(1665,17114833118),(1666,1477236208014221353),(1667,10293760624173689438274),(1668,118761551274131),(1669,140202632290485),(1670,999917329072046230),(1671,123314344747336099095494722),(1672,40136536883241),(1673,2150158270771006118239079124811820),(1674,18790817797),(1675,436900845800529928),(1676,77077507516114300250071190),(1677,108211847831768195333365839),(1678,869295895099048102),(1679,140203236393136),(1680,13134568226422474448964),(1681,981897982156251301),(1682,8032705751221024315005589015511069),(1683,12544240880419003080745),(1684,118210252128422),(1685,127005539819670),(1686,127007083077767),(1687,25995041442042112378978308),(1688,210015244607582),(1689,4685968442362645954608),(1690,436899746288902152),(1691,140203236507838),(1692,1071986467176579217),(1693,1040457419950776470),(1694,118211795779732),(1695,12101532530700077023273),(1696,112713432170669),(1697,14094897809210108289103),(1698,1711436586065633325),(1699,175930383802427),(1700,99135754568059523376398344),(1701,108312969494662),(1702,12101532540045925842961),(1703,10920940922624901677063),(1704,1026940575633997924),(1705,14020966716625669070893),(1706,1148555359436914878),(1707,1040449725718405270),(1708,136903492632640),(1709,10367538570177045381128),(1710,139103590424753),(1711,140203236311206),(1712,14094897809208564785231),(1713,968391031027835037),(1714,1148557004878749853),(1715,8412580028876480487465),(1716,628945781760990156851004973196),(1717,127008023109777),(1718,1031443076219510932),(1719,140202632290461),(1720,269902968788186869195566759980),(1721,33551602663459632861003820),(1722,13960085613),(1723,1531393204271358005),(1724,14905446628855839596585),(1725,15503999151),(1726,106115490029744),(1727,74961075566961964667256977),(1728,238052790771771),(1729,139103724429469),(1730,572024229194113086),(1731,136354073288905),(1732,153948272525353),(1733,15101190304),(1734,108202698242201285109817351),(1735,4362584072),(1736,53332622835720),(1737,9150287691929185067090),(1738,1072113504565287500310502473736),(1739,8707800064226833440901),(1740,9334989362732958195845),(1741,193520556802127),(1742,186923151433747),(1743,35738288988177),(1744,1139548157161939118),(1745,572025878663118940),(1746,30225949719762040749342724),(1747,188022797295683),(1748,1148554809681100897),(1749,1148548762367148230),(1750,563017030878896190),(1751,122408425186410819356295234),(1752,119688342092277903713206338),(1753,1004420928631717972),(1754,136903627808916),(1755,3375112),(1756,12986944728738600443921),(1757,140202162454706),(1759,1585335794821480533),(1760,1585335794821341201),(1761,1585335794821480477),(1762,12953534641),(1763,8523395679381877997718),(1764,127008962617540),(1765,959376134184804486),(1766,968391031363379333),(1767,1711505855499567196),(1768,972888033719361671),(1769,972891882211819653),(1770,76472860093848946206097584),(1771,972894630655205523),(1772,563003286044205141),(1773,436900847076155474),(1774,1715941285204705342),(1775,16711868617),(1776,8523427206229543993549),(1777,2941209),(1778,1720444885033402462),(1779,140202162454709),(1780,140203706155153),(1781,436900846270750761),(1782,436900845800726545),(1783,129756332138641),(1784,7564011834922329342097),(1785,17114833101),(1786,936844940499099788),(1787,17114579119),(1788,7859141737249454276765),(1789,6493974569610130817159),(1790,107599010100150317097787465),(1791,1391682112235249693),(1792,12101960372664677203976),(1793,2891798),(1794,11274813480),(1795,569519521387309359252768997510),(1796,175926222888977),(1797,127008761045158),(1798,1148538315999994054),(1799,631418941461494533986939224198),(1800,140204444541154),(1801,1076486768202145926),(1802,1585320401457192977),(1803,1035950524204638342),(1804,16980590821),(1805,9335174024613211054177),(1806,122060220809414),(1807,8376892688969767052955846304923657),(1808,1035942826683719814),(1809,563003286044246099),(1810,131404995559591),(1811,569517707998579934010404946054),(1812,1139536614907257008),(1813,139102180974737),(1814,62870636653085369849487496),(1815,120410819035284),(1816,125909249466541),(1817,127007553093807),(1818,1121527164602957921),(1819,129757876101284),(1820,129757876101316),(1821,92369111253032),(1822,972895731307823254),(1823,7859128219301800099880),(1824,127008962560135),(1825,1531279404817883209),(1826,12618036868861838041110),(1827,1035941177416278159),(1828,229261395533877),(1829,1121527164602982497),(1830,37480722203628425615786021),(1831,56826646987983072070380302455825514500),(1832,272378244514564324466885181462),(1833,1071983717659230358),(1834,139102919237789),(1835,136903627710648),(1836,180875837481028),(1837,1148539963119648940),(1838,869299194305118383),(1839,1035925232349929606),(1840,129757473218736),(1841,314470019275912684101796749334),(1842,1540353673946374166),(1843,8449437547608159789189),(1844,972895731307823239),(1845,1004389038701052044),(1846,1787969188669833225),(1847,2576128492272046993798201755557932),(1848,186923352809557),(1849,1126026915805282482),(1850,3557179414),(1851,118761551708293),(1852,50583239688214),(1853,1531277205324726301),(1854,62266690315162513912807568),(1855,140202632265903),(1856,123709958054089),(1857,972894630990553221),(1858,1013428127954239645),(1859,14315015698960621871108),(1860,75264118773201901591314632),(1861,1148544913740783817),(1862,8301967182757513920662),(1863,140202833731774),(1864,8449626707038980866180),(1865,29058670654),(1866,8449581680390569533588),(1867,8523409190731657060485),(1868,17114456254),(1869,72241213829253783685759111),(1870,9224371949235441213587),(1871,68725181407261),(1872,13134550210372281212969),(1873,17114833071),(1874,31435797993673398306619428),(1875,972895731106570390),(1876,139103590383780),(1877,549493036112322610),(1878,16711950551),(1879,1013431976446263441),(1880,1540298698364862486),(1881,136904097587413),(1882,262470492369558262365773406226),(1883,123709555318944),(1884,123709958062237),(1885,959382183109795988),(1886,1139506373773656209),(1887,27985092675),(1888,1148554809681158241),(1889,140202162405542),(1890,1139541011276013700),(1891,153936527015953),(1892,968391031967555785),(1893,118211795853513),(1894,8191322758109539254407),(1895,972891332455989384),(1896,1130525566757953671),(1897,1126026365982359730),(1898,140202833739936),(1899,1071983720075501775),(1900,118761551200403),(1901,139103590383803),(1902,1071986467646464175),(1903,127008962543780),(1904,14942159966420623998980),(1905,8301998713454074265734),(1906,16980123822),(1907,138000454697110),(1908,118209849376915),(1909,69218862422775455957721223),(1910,4685968444013859700798),(1911,140204712960188),(1912,62871706577752443885592712),(1913,7563957791726800871560),(1914,8191322748762549624986),(1915,140201692881072),(1916,169331569106985),(1917,120411020501188),(1918,1013430327178879126),(1919,8449559153044570308740),(1920,125907236135081),(1921,17114833125),(1922,16979968157),(1923,175934679687233),(1924,32040297616812779986280454),(1925,98967322140813),(1927,140199679279254),(1928,51682885410838),(1929,9187491980683735875782),(1930,65289853509024612403519621),(1931,1148517422661345425),(1932,2990417),(1933,9408879935014238273736),(1934,16980574334),(1935,72241804197143180798927044),(1936,1531279404348096585),(1937,113812943798447),(1938,16711950549),(1939,4686036004055785652309),(1940,887308094182588581),(1941,17282053276058650089243089998583447592),(1942,1121514519010779269),(1943,262474421489152474352848510994),(1944,1121513417351659677),(1945,4686036005155297280085),(1946,1878069770600489028),(1947,959366236768223379),(1948,136352864796681),(1949,7674638256168252833927),(1950,137454121795765),(1951,851279296895164548),(1952,563017030140936221),(1953,1121501865969254464),(1954,107598235323386772274618404),(1955,101166815166614),(1956,101166815191190),(1957,1040457422434017446),(1958,188022327394323),(1959,1139541561568633005),(1960,1540287703248609299),(1961,18790817809),(1962,139103724937380),(1963,7564070402610823307400),(1964,8191250689517230932103),(1965,12618144956902162350131),(1966,8449626715836416032917),(1967,123709555220625),(1968,14093884498193632993367),(1969,1531292599292977237),(1970,17114808542),(1971,1031441426750709908),(1972,140200686035079),(1973,108202919607636519910301769),(1974,487301963811353673864738312059618219671556),(1976,123709958037705),(1977,127006345150599),(1978,12618036865013211799574),(1979,176480005750876),(1980,127008962543789),(1981,123709957972128),(1982,1878069770264682532),(1983,846764701413228677),(1984,108211847827263496127111209),(1985,17114456239),(1986,1720444884026613847),(1987,2576128491667288936085707345477676),(1988,20670013493),(1989,124808865546388),(1990,193520556818509),(1991,17614238560735380151456110419145769004),(1992,2515281262251981731506388558430236),(1993,20771337599841348607198328976205774877),(1994,144294679032498808326202026140991415001134),(1995,8412679160296561352741),(1996,76775497444674020832575662),(1997,130855843766437),(1998,14093884489946423287870),(1999,1008926177124515936),(2000,1585335794821341257),(2001,614085362469514625425823998102),(2003,122060287959187),(2004,13134536697924534214661),(2005,1387164214124494889),(2006,828759099802173573),(2007,17114456257),(2008,562997787881807901),(2009,127008962699471),(2010,1062975419295572101),(2011,864795044384989340),(2012,1040455773166313607),(2013,119687567288493311217205314),(2014,3813571725788089097428966604677465285943738412),(2015,1148555359906676908),(2016,262470492295739760873408970758),(2017,959382182505652357),(2018,1022421581635739802),(2019,1076490618170753184),(2020,89464348029142593159110664),(2021,122113314269300151913152556),(2022,8486358059002610696360),(2023,1144051208844984392),(2024,869295894830612630),(2025,954875284611965077),(2026,8707894651362471149736),(2027,106115221553312),(2028,130857723240593),(2029,2150190453584401461496005454520324),(2030,572025878663118877),(2031,9187491977934352736390),(2032,2576128492272046993798198600974340),(2033,3837377660034230853640),(2034,140203706155199),(2035,810733704968315012),(2036,1720480069539602523),(2037,14093884496543895789647),(2038,1878056575655551029),(2039,11073396744),(2040,12618144960200965808201),(2041,1585320400316342301),(2042,2150098845719447346883892655210500),(2043,89464348029149190027550728),(2044,107598235323386772274356229),(2045,136900741767318),(2046,106397573658627413568462856),(2047,841827035181132546334219354116),(2048,3407894),(2049,12101532530700077006889),(2050,31241013746371141844342455478259598410942477549572),(2051,1842020080779714564),(2052,1441221704109383721),(2053,1585320400853270605),(2054,959382182841196677),(2055,14905541226988472623148),(2056,67102983902946036691419280),(2057,93091199117336788429250566),(2058,11807303351597028229165),(2059,1711436584052203597),(2060,954875284611965065),(2061,126038412712005298064891956),(2062,153937466695687),(2063,17114833121),(2064,1012738319093439253098075930628),(2065,115465033918169381509677135),(2066,17114652897),(2067,17114833127),(2068,102266461061265),(2069,2150175606465433851069546549665796),(2070,1031441426415124628),(2071,115461750888651257893732446),(2072,119687567144357779625852969),(2073,15089828501748629823497),(2074,6789212564924643917876),(2075,25502392427),(2076,871613155500394659892387553359),(2077,169331569106989),(2078,3579060206902843064342),(2079,8523409190731657060548),(2080,210023767433310),(2081,124807321796758),(2082,127008761233543),(2083,869295895099048086),(2084,169328347815977),(2085,89464532510089730620424200),(2086,7305658333200229924999),(2087,871548175553122928988525305935),(2088,140203236565190),(2089,1148515773058433174),(2090,139103590449316),(2091,1031441426146369683),(2092,175926222889001),(2093,140204511649982),(2094,31435871794160492026937385),(2095,139105067114692),(2096,68916298890444174362026125),(2097,104465954029703),(2098,15101313169),(2099,1135026966690889852),(2100,140200082030758),(2101,1010191112170163810792387452994),(2102,1148541613527924911),(2103,125909249401001),(2104,1148519071593341078),(2105,17114579116),(2106,981897982156013608),(2107,6267579042081335271672296522653740),(2108,106397868775004646683508752),(2109,59243416400319521383055493),(2110,1117024113858846924),(2111,8302034749398523125920),(2112,9372008965414174720174),(2113,140202431127709),(2114,13134550211474074664996),(2115,123709554950289),(2116,6494042131851214160008),(2117,8449613206687674122437),(2118,3557064726),(2119,95669055627419),(2120,972891882211803271),(2121,104465551376519),(2122,125906699329705),(2123,1564844),(2124,572010484829167645),(2125,123709353959617),(2126,9371648620262064889941),(2127,1540287703718486023),(2128,16980074677),(2129,124807321944230),(2130,136904633532480),(2131,31435650401713008532832297),(2132,127005137092758),(2133,435582533303409925842092692381444505698345),(2134,1387168612171005997),(2135,1121519466880598216),(2136,572025878663102551),(2137,1035923583082487941),(2138,123155436830816),(2139,9335174014715659878487),(2140,123709957988512),(2141,8191138089630942077078),(2142,896317492863058052),(2143,16980418756),(2145,465523892247261688449806176431551201599492),(2146,9372022476213258363054),(2147,869299194305134752),(2148,923334141616988300),(2149,16644235396),(2150,468427692459982865),(2151,140204377366732),(2153,572025878663061589),(2155,563003285440184342),(2158,1927609368179474524),(2159,123709957578897),(2161,1116985627528806532),(2165,125907840344228),(2166,1148554259522642124),(2167,1148557009844944998),(2168,886396504000112941366606348311),(2169,138548599619708),(2170,2535563671855448907461402672087084),(2171,8301989711202689261700),(2176,140204712902813),(2177,1121519465940050005),(2185,136902083084340),(2186,23689764881),(2187,31435797935134300738838564),(2191,3800421137436624887830),(2192,1121520015763570833),(2193,1076464776895651990),(2195,1144051209650290760),(2196,16710983744),(2197,29058572324),(2202,20669964307),(2203,140204712632477),(2209,136902083084328),(2210,139104932896936),(2211,102266125279367),(2213,1031448572972146821),(2220,1117022463114641508),(2221,468400752277356561),(2225,9150598488138068525151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c3e780010ffd 0x1634799441781de 0x26844b5895b12f2 0x19e4200861c9783) (w 0xb4c56881e5185e 0xc0e0914b1eba 0x267c15685dd082e 0x139c1d044179782)) (q (w 0x186c30c8c2f03ce 0x139e07782ad0bba 0xfdc1cf4bc18cd2 0x1c542fe802d1eba) (w 0x3bc15685dd037a 0x17e433f85cc8e2b 0x13a42aa844707a6 0x14fc20b83130d56))) (q (q (w 0x309c02582f305da 0x17741fb81e70c3a 0x139c32e80ef055a 0x31c65ae893098cb) (w 0x2f0411580ef18ca 0x15542e64c658e2a 0x19ac33f86ab000e 0xb4c20b853f061e)) (q (w 0x17ec7ae82f3079e 0x7048a582cf0bfa 0x17741158bc118ca 0x1c54273865d055a) (w 0xe848a58400859f 0x19e469d861d0096 0xab42ee82cf03ca 0x2a167c4e701de)))) (q (q (q (w 0x1aac26f8b45162a 0x100402582ed0626 0x38c411582ad0c2e 0x19ac16785dd1af6) (w 0x79c0e089308803 0x17f438c839e882f 0x139c5ae841689cf 0x3bc200861d03ce)) (q (w 0x139a200c2cf0bba 0x18640f383a10382 0xb3c07785dd0c36 0xfdc8a58c70859f) (w 0x3bc2ee82cf0802 0x10060e08c70859f 0x105e2ee80ef09ce 0x1a273c3fd2089))) (q (q (w 0x15561cf83cf0cd6 0x1f842aa84010bf9 0x18640f287150456 0x105c07782ad0c3a) (w 0x10062ee82cf09ce 0xf3c00387e118dd 0x1c541d081c10bfa 0x139c20b80ef055a)) (q (w 0xb3c20083f90bba 0x6f419a82d281df 0x100613b821e859f 0xd4c5c781bd197d) (w 0x232c00088cc882f 0x19e674f871c8aab 0x25aa38acb450bf1 0xc0a38ec95b0002))))) (q (q (q (q (w 0x2f0617682eb055a 0x1d42632c3c51ef1 0xddc36e825508b6 0x31be6a98ce706fa) (w 0x31c622184470b71 0x345469dd01d0f11 0x17142b18f8e9b7b 0x379274fcf8d0b86)) (q (w 0x13ca12fc9b504be 0x8dc42a4a6594ca 0x10160258404846f 0x282242ac5a314d1) (w 0xd5c6104a0981fe 0x30860c08c8094d3 0x30aa51bc533146d 0x14b481f4c2b89c6))) (q (q (w 0xd5e1ab84169903 0x2e2a20bc5b70931 0x8f41b744998c4e 0x2e2e1ac8ef486df) (w 0x398a6b9c62f1ae5 0x5e40424e638cbe 0x11b62368ca8810b 0x4172654c3dd2079)) (q (w 0x6141454ef58c4a 0x3c3613f915a8517 0xa1a648cc910dd1 0x86c579428788b2) (w 0x11660348e1e8437 0x142210dc21b1f29 0x3384637439b8736 0x2bce2638d1e8a13)))) (q (q (q (w 0xea637c3c11b91 0x1b2462a4ce1a082 0x347e5bc85ea98ab 0x15226e4c59d0955) (w 0x40dc220454986ca 0x98c30d4e1fa00e 0x1992597c69f165e 0x1afc41d84410b22)) (q (w 0x18841e085e88d7f 0x318a2f4cc811f66 0x151c36c46218442 0x12dc6a845478d76) (w 0x44a94c638982 0x39b40944c8192c6 0x3dbe251900a9e67 0x3de604e865108e5))) (q (q (w 0x381e00481171c0d 0x12fa68ec2ef1a39 0x2540ae44bf812e 0x3e3e1ae8353063a) (w 0x3dec3648e991351 0x16a40be822506da 0x17ec4a04f95929a 0x23941608ef9032e)) (q (w 0x26a47e6865105e6 0x1a8c3648e991c22 0x8941b690730d3e 0x1c7c46485a91bee) (w 0x3e544478c0f0fc6 0x44a584d3129a 0x168c2e84f959292 0x402e0c390869f4b)))))) (q (q (q (q (q (w 0x24b281ec5a321bd 0x41bc115492d8b3e 0x29c643d8a71207f 0x40fe35382b3207d) (w 0x29c2820caed0dcd 0x1072538c2e70566 0x1ed21dec41f077a 0x10645c68bf51cda)) (q (w 0x3c823dac4d509ae 0x22a446d504589a6 0x3f263148fc8a0bb 0x421e3a5869914cd) (w 0x3212860cb5d0101 0x7a457b9097159e 0x42c4d88c6905d2 0x447a868c0ef055a))) (q (q (w 0x11e47e050d589a6 0x13cc4d28d3f1ce2 0x1d0c50f89c5175e 0x189c269873f0e7a) (w 0x1a8c50e4e7187c2 0x2ed424c50d9844a 0x164c7e04bb589a6 0x39c409450db8b22)) (q (w 0x264486a810d021e 0x25b482e80691332 0x39c629a895d0a5e 0xe9c870cfef1dbd) (w 0x4a439f8a1f09e6 0x41744a580691ce2 0x4304297896d09a6 0x421a738c53512ba)))) (q (q (q (w 0x39c44c38c950342 0x25b44ae84d32182 0x252c82e852f0a6a 0x1f8c34c8bd4992b) (w 0x1d2e0d08d270e96 0x286e50f89bd1435 0x2bda1f5c3eb0779 0x32543564bd585e6)) (q (w 0x131c0c085d6992b 0x32565918c949a4f 0x2cca738d11714cd 0x220a599c05d076e) (w 0x417639e8747101e 0x16343f7880f2071 0x2efc7d588f6a073 0x5c4cf8c8f00d6))) (q (q (w 0x3e7434a834709e6 0x2fa43f6885d1a86 0x11ec250849f0fb2 0x24cc2e2888308ee) (w 0x40e438f858d09a6 0x23dc7d588da991f 0xdc4cf8bbf084e 0x1bbc1a3869509e6)) (q (w 0x11dc23f89911dda 0x27144f48be9134e 0x323c4028803143e 0x134c28390390e3e) (w 0x32544cf40378b1a 0x2fa60dc8214884f 0x267c2138ec112f5 0x19a412e8364991f))))) (q (q (q (q (w 0x1abc35686691026 0x323c4c386291296 0x236c4cf842712f6 0x323e5ae899e84bb) (w 0x41cc34f864b0851 0x22ee2c288bb1d83 0xbb2760cec10df9 0x99c35381c32166)) (q (w 0x322c21486850476 0x419c32490eb097a 0xdb474c8ec10b5e 0x323c45d871b0216) (w 0x189c4c3894b0d5a 0x267c12e89910c4a 0x134c206425d91b6 0x266447b840d8b1a))) (q (q (w 0x22ee213897b1266 0x22ec17990d10e35 0x13ac3128627130e 0x9744d1858d11b6) (w 0x22ee4cf842712f6 0x23de8038b7b0fc5 0x18ac415871b09e6 0x2f2a415c4d31266)) (q (w 0x1a46f58129082a 0x36940088e90882b 0x43c20a882b074e 0x376c38d82850ada) (w 0x134c4c385dd01de 0x22ec4c8858d11b6 0x109c4bd825d1346 0x417401b8128882b)))) (q (q (q (w 0x1c6c087810b050a 0xde213897b0b1a 0xec8038b7b0fdd 0x1c6c2b680370882) (w 0x24cc4cc8ddb0e46 0x109c4bd858d09a6 0x9744d188db0e47 0x236c20a86291176)) (q (w 0x10561e08f5684bb 0x20ae4888b57133d 0x204a45dd0c1133d 0x2c7c56548138cd2) (w 0x1a8c3659067097a 0x3a6437f86fb0b5e 0x16bc37e4acb86da 0x10940f44b7b8d92))) (q (q (w 0xa6c6a044259c4a 0x109417682b30456 0x39c478683a710fe 0x2f2e25e88db0342) (w 0xf042fc84252085 0x12f45e589870c92 0x2b2c3388b7b20ce 0x2b2e1b68e991026)) (q (w 0x15b459980372055 0x268c3918ddb081a 0x266438d810b1596 0x109c4bd84d31266) (w 0x236c41588bb04ba 0x11ca01bc99f0812 0x1944879823f0786 0x419c56584bd1a82))))))) (q (q (q (q (q (q (w 0xdb48398b7b1d32 0xdc2c2858d1346 0x974213897b09a6 0xde41588bb133e) (w 0xdc4cf84272205 0xdc454899e806f 0x138c2d68e1c847f 0x1b3426f8e7284bb)) (q (w 0x92411590670566 0x31bc63285dd1af6 0x1036213897a8787 0x13c426a84d71f81) (w 0xab4174442789ee 0x10462088a6c8e47 0x102427586af0a7d 0x14fc3a588e905e6))) (q (q (w 0x1f42415c40909d6 0x337c23b88bb8af2 0x3d4c6438b1d09ee 0x20643a387bf14f2) (w 0x22ea565c3af1036 0x2ac44b548bb8ace 0x20ae3a588e91056 0x110427888f721ad)) (q (w 0x23de2c3858b09a6 0x23e436a86b71ec9 0x33742c2858d08b6 0x29e440288511b7e) (w 0x406c4024bcb943e 0x2f2c276845719ba 0x23a44e9823f09a6 0x279c47344ed91ce)))) (q (q (q (w 0x201447b8dbe93cf 0x8fc27689e7143e 0x238447888e713a6 0x40cc09444ed91d2) (w 0x3ddc1be48f78246 0x196a4e9c27b0c82 0x97a126c24d08e2 0x1adc5e944718b1a)) (q (w 0x279e21f86868cb7 0x13b6275856f09d9 0x14c429c89f711d6 0x31744734bcb91ca) (w 0x3f9437d4bd38ade 0x19a462a869f0d62 0x2ed447746b19c22 0x2db475688e90d62))) (q (q (w 0x3c9447384090bc2 0x2db45da4c8f91ea 0x34426d2c4090bc2 0x3b064328e7184fe) (w 0x3adc4ee4f578302 0x239c29a8f570ba2 0x313c46f88f51b4a 0x3c4e2d18f128ba3)) (q (w 0x17447abcead11d1 0x337c66445d191ea 0x1dac50f8bfd1fee 0x1a4314885f10b2) (w 0x27443b48ff69993 0x3e14285834b0ea2 0x7346648de50de2 0x18a430c861d0cba))))) (q (q (q (q (w 0x142e1ed86b900d2 0x3ea43a390070249 0x23c461c8acb0fc6 0x274603485e111c2) (w 0x1afc2208ca710b1 0x23c428585d913a2 0x2d3a285c8ef11c2 0x30e24e8c63f0af2)) (q (w 0x142c58e87b9143e 0x274420485e116da 0x1432285c6b909a6 0xf742c98b1d138e) (w 0x3ab447484d30a16 0x174479288e716da 0x313c46f8c8f11f2 0x16ec20485e111ea))) (q (q (w 0x17461ee8d488a17 0x237a565c3cd0a09 0x3f3261ccc4f1a22 0xe9c24c4c8f98ce) (w 0x33261a48d9e994f 0x1af26a4c29b2051 0x1a3431e865d1bba 0x21942668d490d1e)) (q (w 0x230418283491992 0x313c46f86b91152 0x27742e943058102 0x7dc26681810c92) (w 0x3b042ee88a9099a 0x23e4182850b11da 0x313c46f80810d62 0x1f02285c8a91182)))) (q (q (q (w 0x133469f8865070e 0x189c2048923093a 0x2774255438791de 0x221c3ed8c048957) (w 0x382468a813a8d63 0xc143d287470ed6 0x28fc47c87ef021a 0x3dec2c285a9134a)) (q (w 0x2384478817d0956 0x23bc31384091246 0x1ac413f838709a6 0x23040348c4f11be) (w 0x20209dc0811152 0x23f447643058d62 0x25c6fa8da50cfa 0xe1c2d489dd0b4e))) (q (q (w 0x23bc09d88650302 0x22a44608069060a 0x4ec43281810ba6 0x230479288e7070e) (w 0x1ab209dc50b1152 0x22a446080811796 0x5f42eb413b8276 0x4ee09d8f56860b)) (q (w 0x4ec4758bd30101 0x35148118b40870f 0x27244e289e92012 0x203c40288030f4a) (w 0x360442f44ab8d72 0x1712285cb410ea2 0x35122ebc58d209e 0x4022358c27b140a)))))) (q (q (q (q (q (w 0x142c4da87db94e6 0x12ac2eb877b201e 0x238447890b10ac6 0x1ae4358858d139e) (w 0x313c46f813b11d6 0x29cc23844ab8102 0x202c44145d7a012 0x25a247ec79b0f46)) (q (w 0x128c3a890050336 0x163484f8627158e 0x13ba0cdcae509b2 0x1a7c4f344ef8ade) (w 0x3e0c64986f90c96 0x23024eec66f0b6e 0x127c22088f7017e 0x15cc3a3880b0b8a))) (q (q (w 0x283442f885d0ac6 0x163471a865d1ec2 0x23a470888f90d72 0x239404088e111e2) (w 0x301a05fc13b11d6 0x23ac6df880313d2 0x279e04088e70276 0x20a2506c8051edd)) (q (w 0x3fec77482951f5a 0x28fe08e82f903be 0x128c6d7900f153d 0x30d403489d316fe) (w 0xebc2738a3f1182 0x237c47088f10bc2 0x279c04088e7189e 0x23ac356852b070e)))) (q (q (q (w 0x272436c4bcb8276 0x30e25e9c6b910b2 0x36bc5e98cf11af2 0x2041c388e111e2) (w 0x237c460813b11d6 0x1eec7004bd3989e 0x3dbc57e880704ba 0x23ac22a84a30752)) (q (w 0x1ab429588e70276 0x279c460806917a6 0x392c32e86ad0a56 0x23b47d9813b11d6) (w 0x23e42738a3f1796 0x2fe70880bf11ca 0x97624f83dd158d 0x273c26c850b8a16))) (q (q (w 0x163425585d70d62 0x20447088f10d72 0x313c46f813b11d6 0xdb440944ab80d2) (w 0x30d425588f91027 0x4ec47588a91182 0x36a24f3c8e911da 0x28fe09d88eb0b6a)) (q (w 0xe1c09d8af111d5 0x20125e5c0810d72 0x14ac47383871726 0x425a603c0810d5a) (w 0x184470e4c39963e 0x301c66e849d1872 0x23ac1a38bcb0b0a 0x14ac47386a50276))))) (q (q (q (q (w 0x20451f88f90d5a 0x12745858f268c23 0x1a42928b7f0b0a 0x230461a80cf0c26) (w 0x1844454811d1a52 0x1a94353813b11d6 0x1ab429588e7070e 0x2042ee8a3f11f2)) (q (w 0x18463288688819f 0x14ac4738b6d019d 0x1ab405f85dd13ce 0xd1c54f40bf91ca) (w 0x33e2b7811d05ce 0x14ea309c9b91419 0x23ac35684eb019e 0x20462788df0276))) (q (q (w 0x26d41a38a16819f 0x3174474858d0be2 0x238447880cf11ce 0x2394040813b11d6) (w 0x33e47680bf11de 0x3092255c4ab04ad 0xbe446049e780d2 0xe1c4738b6d13ce)) (q (w 0x33c25588e90a56 0x239447686230d5a 0x2192067c0bf11de 0x18f46a68cdd0406) (w 0x287c5a78baf100a 0x1aec66f84d50fbe 0x80e040813b11d6 0x12ae24f83df1729)))) (q (q (q (w 0x80c4f3c9e71181 0x104461242038c46 0x2ebc4048dbe8823 0xbe44608b1d0b2e) (w 0x80c3bc87fd0822 0x239c5b686130956 0x23c4283852b070e 0x4ec47586ad11c2)) (q (w 0x239447686230102 0x96a101c0bf11de 0x6aa2cbc7b714fa 0x10744d6805712ee) (w 0x176c47085970932 0x4ec47586230956 0x128c31f8b208357 0x161c26c8b008c27))) (q (q (w 0x11043ab81aa8ef3 0x238447884ab0c26 0x2043bc86230bb6 0x200a0d5c13b11d6) (w 0x127c2e18ac508b2 0x116631185db0b16 0x1d5e3f5882304b5 0x1d5c7a88e6d0a99)) (q (w 0x11642208b8d200e 0x1de40d583ab0766 0x23ac04088e111e2 0x16f45b744598276) (w 0x401c3898e6d07c6 0x1fac3ab8f508fd7 0x15cc2208b8d0c46 0x11642b188e111e2)))))))) (q (q (q (q (q (q (q (w 0x1d5e040813b11d6 0x23843ab85971359 0x11642b985630c46 0x165e09d88eb0102) (w 0x162c24f90a71e55 0x80c47489230b2e 0x176c09d88eb11c2 0x23bc47288ed0c46)) (q (w 0x42c81a4203817e 0x1d5c65485968eaf 0x239409d88eb1246 0x20122cbc0bf11de) (w 0x72a3abccdd1932 0x12a443289e7053e 0x239c5b68757093a 0x165c474852b070e))) (q (q (w 0x23ac35680cf0406 0x239447680810276 0x170a067c0bf11de 0x2ebc4028b1d193a) (w 0x42c27b87df143e 0x35d469041cb9cf2 0xa7c27b87df102e 0x12a443281cb1182)) (q (w 0x239c5b68757093a 0x23ac356852b070e 0x23b431180810276 0x1aa405f88ef11ca) (w 0x42c40d541cb819e 0x6ae040813b11d6 0x35142cbca931a41 0x16342f88b070c82)))) (q (q (q (w 0x1aba3abc6230d72 0x158c3ab82038406 0x238447886130356 0x237c09d88eb0102) (w 0x23b431185db189e 0x72c474892311ca 0x35120d5c0bf11de 0x265c583900515f6)) (q (w 0x80c35c858d0be2 0x140c4438a090066 0x238447885630aee 0x20462788df11d6) (w 0x1aa405f88ef0c46 0x72c29d88e9019e 0xeac1d386ad0276 0x239447681ab0766))) (q (q (w 0x33c8588458819f 0x248c09d88eb0102 0x2fc47781cb11d2 0x300a067c8e511da) (w 0x2bf439e8b150d3e 0x2dec3138b09168a 0x22a41b688c113ba 0x7345a38f6a8357)) (q (w 0x65c37d8f0f0cba 0x180434f86a70bb2 0x192458a80690c4e 0x22a45a28afd1182) (w 0x42c1b68e9916f6 0x1cf45b541ab8356 0x2dc41a4819a8397 0x265c24f81cb138a))))) (q (q (q (q (w 0x1a431385d7158e 0x20447088f11182 0x23ac2c68c4f11be 0x2fb4443419b8276) (w 0x2bc40ee85771052 0x3c041a382e907a2 0x3d247fd8a71207e 0x20435c813b11d6)) (q (w 0xa7c57441cb85f2 0x20a425481b910ca 0x42c08c811316c2 0x4ec475858d0396) (w 0x6ac47c819b05f2 0x1ab428389230a76 0x2fc477813b11ca 0x406410a419b819e))) (q (q (w 0x6cc780829508da 0xbe408e8f491ff6 0x23a429580cf017e 0xcfa0d5c6ad0336) (w 0x93c234878f1746 0x1a94014868f0a4a 0x41bc0d98f01052a 0x16d46fb8c930c96)) (q (w 0x33c05f86d10216 0x1ab40cd88e90a56 0x39e20e5c081189e 0x37dc6498f01074e) (w 0x239c1c381cb0b6a 0x1ab40cd88e90a56 0x37ba0d5c1ab019e 0x16d46fb8c930c96)))) (q (q (q (w 0x2f4c3768a9e8397 0x21940e588f91b46 0x2b1424e84a30952 0x6ac46080690c4e) (w 0x237c09d88eb11ca 0x33c05f88ef189e 0x2040cd88e9070e 0x6ae50f8426819f)) (q (w 0x10420e5ccdd100a 0xf7c1f281cb0816 0x1ab41c3852b11ce 0x23c4040813b11d6) (w 0x23bc0cd88e9019e 0x95a05fc8e5017e 0x102429889f709da 0x4ec47586ad017e))) (q (q (w 0x2545cd40818102 0x33e0118fb4817f 0x1c0209dc5770b8d 0x17120cdc5250c2e) (w 0x14242e341cb893e 0x354c3bf42038aee 0x116c36a425799ce 0x3d9a1c3c5730b7e)) (q (w 0x40fc173441189c2 0x1dc5f4445994d2 0x20604088f488db 0x2ae2276cfaf1e35) (w 0x17c21045bf8ac6 0x184e2498e468be3 0xa741958d5d14b1 0x1bb635c8a948c2f)))))) (q (q (q (q (q (w 0x2022d2c5a52171 0xcac0404701971e 0x1d5e415894e8657 0x37d23bfc57112b9) (w 0x2bc0bc817302a2 0x1fae3348ba08f1f 0x1f2c26f830b01e5 0x2bc0548d510456)) (q (w 0x1f2a185c16d0162 0x208e5f687fd8232 0x20a684185b71aa1 0x23c0ab88230615) (w 0x25c0a88179012a 0x16742d38d508617 0x16cc2d68d509057 0x25484b830a90cb))) (q (q (w 0x336066849a8617 0xfec134826f009e 0x4d408d800b02ea 0x5e4426815b0f96) (w 0x2194057830b011e 0x23c41143fb812e 0x33602180cc8937 0x334027848701b5)) (q (w 0x5d4134826f04ca 0x1f2c09a800b0936 0x25c0bc884d02b6 0x336057830b011e) (w 0x5e413288230ab1 0x1046204265811e 0x99406d40cb8196 0x20a41fd80af0196)))) (q (q (q (w 0x354424484951056 0x25c0bc830b05c2 0x2fb43e540cb819a 0x5b2065c08f0196) (w 0x4cc84b80cd9046 0x23c04a80cb0456 0xc2c1708d510162 0x332065c09702f2)) (q (w 0x1f2c054814f02f2 0x425c04780cb01ee 0x2efc4c240cb812a 0x228c0408a0b0216) (w 0x134c2c28095212e 0x258c00089870ade 0x25c415897110ca 0x4da065c0cb12a6))) (q (q (w 0x354411587cb0d9a 0x25405880af0152 0x336065808f012e 0x5cc0ba81310ff9) (w 0x32c0478179019a 0x572065c095212e 0x32c0bc822b0612 0x65c12740cd815e)) (q (w 0x33bc24090f482e7 0x27a41ba89b50de2 0x99642988490f4a 0x1bc4185c4811ae1) (w 0x430c4db4375936a 0x28c44b18d710b26 0x2a1455e801b130a 0x1b5c1ba885910b6))))) (q (q (q (q (w 0x3e2415e869b04ca 0x228c4b889251302 0x1b5a132cb830af2 0x214c4da86f10616) (w 0xc2e3c2871f13d2 0x15e418582650581 0x99649289811706 0x26244c386b7120e)) (q (w 0x2e8c5418e9d1f1e 0x35442a280cd045a 0x2c41a3813102f2 0x3dc4a980eb02d6) (w 0xf5a066c0f50102 0x8ac12584730856 0x173c11e830901ba 0x202185c4c302ba))) (q (q (w 0x2bb40ae43759146 0xc2c4b88375130e 0x3dc07a8953019a 0x2bc09880cb02f2) (w 0x32c0bc815902d6 0x130c41540cd8262 0x14424e8d9112e2 0x57411e80d301b2)) (q (w 0x5e4066816f0b0a 0xc72066c1310196 0x44c066416b86ba 0x403c0cc8a64819b) (w 0x26d46708eb50ef6 0x27144f4850d2046 0x3114279416f89a6 0x5bc42487d90dae)))) (q (q (q (w 0xbe446881e90c06 0x26142b382ed05ce 0x130c26986b91706 0x20ac4b1898908aa) (w 0x228c4b885a30b52 0x56407b80e912a6 0xc845768081130e 0x5c40b68585015e)) (q (w 0x5e449289810226 0x4c406f80090196 0x3940ac40e9819a 0x241c18e80af02da) (w 0x4c4065817901d2 0x5e4098815d019a 0xa8419e40cd8196 0x3641eb8f790212))) (q (q (w 0x25c441584cd097e 0x2a406581791146 0xadc27580cd0f96 0x193423940d98da2) (w 0x12fc1eb80e9898a 0x261c000896310ca 0x1f2c065817901b2 0x1f02066c4eb019a)) (q (w 0x16c466140d98e66 0x5666f0890c8213 0xea185c91b0101 0x8fc4ae403ba046) (w 0x15bc278435d92da 0x2aa40158e9086eb 0xf5e29b83c51d2a 0x1a1c347826f2189))))))) (q (q (q (q (q (q (w 0xe0465b426f86fe 0xfee340843e86ff 0x10ae15e8ba50251 0x35ca21fcbfb0579) (w 0x37fc160449b985a 0x1a062ce8aea8ab3 0x1b242d5813714a1 0xfc61f8842e826f)) (q (w 0x4222399cd9b149d 0x5b23fec1e91cbe 0x20224bc171092e 0x168483942ef85de) (w 0x20a61f98dd29047 0x202432c2991a81 0xfc17548879692 0xe8421748c18082))) (q (q (w 0x237e08f811712b2 0x238660c8efd07d9 0x2912472c5991d01 0x342c04048e78a66) (w 0x23ae65a808091d3 0x202476ca5d0101 0x2a6464448ef9b42 0x78c055827291e3)) (q (w 0x23d611a82c08157 0x116c2568f190c85 0x15bc2bb8890895b 0xbec3e28e5e91f3) (w 0xfb429242fb8716 0x246e2b989828f8b 0x248e36b8a910581 0x43da4bbc4630f45)))) (q (q (q (w 0x12c0ba4983805e 0x2af47ad82ba93bb 0x3d8442f885b0e3e 0x27de24f8dea93cf) (w 0x3e2480490ab0ea2 0x203c8248f6f1976 0x1d143a38a610f46 0x282603481290e7e)) (q (w 0x412467890090eed 0x29844f487a30d7e 0x1cf43a2905d0946 0x1a40948deb0e7e) (w 0x2574295896d0b1a 0x282e4cc89331412 0x252c1e1853106b9 0x22a435688db1416))) (q (q (w 0x197407780810c06 0x177470889a31c6a 0x13e43ee87e48787 0x44c1e98d2309f6) (w 0x1a3c0178d4b08d2 0xfec33585fb0852 0x177471a80ef1152 0x2836555800c8fbb)) (q (w 0xf2400387e10a75 0x8ac506839f07a2 0x16ec3ee864b0c92 0x177471a866b1af6) (w 0x57c4f388928fbb 0x26cc1a8819716d2 0x36b458b863d0bf6 0x2d1473986b70aba))))) (q (q (q (q (w 0xf6c1a384fb09f2 0x390402582ed0a76 0x1f740f383f709ce 0x19ac708865d0b76) (w 0x228c2ee8e351152 0x253a0afc0ef0102 0x212426f89e91ec2 0x1f8436686d70d56)) (q (w 0x2da4003822b0d72 0x3a4458a863d0c96 0x19740af8e391dbe 0x22a43358d7b1c22) (w 0x20445185dd1c6a 0x5e4449415f81de 0x11c4f386ed01a6 0x11a426784e7189a))) (q (q (w 0xd446a5819716d2 0x17e42fd84290d1e 0x8ac609864b07b6 0xa9415a82b305ae) (w 0x19742dd86af02be 0xfec3358d7b1c22 0x228c2ee8e351152 0x1ab41e180ef0102)) (q (w 0x170c7be880481a7 0x34c454914482bf 0x3bc45486f681a7 0xacc3f0800685af) (w 0x3f5411581c30c92 0x17e433d81f686a3 0x2d441a8864b037e 0x35ec07786ad0a76)))) (q (q (q (w 0xb5c48886b91202 0x2d5c2ee8e111226 0x177471a866b0b76 0x240416b89110ade) (w 0xc5411542d796ae 0x13ec0b0815b012a 0x26ca1a8cb051d22 0x219c665835115aa)) (q (w 0x272440588891c2a 0x163442c885d1e82 0x197429589031ec2 0x38d4335815909be) (w 0x244c70d89110d72 0xb5c35685dd1c22 0x22a40778d7b11fe 0x5665ab80d30bba))) (q (q (w 0xfcc27182df0a41 0xb5e2988e571e96 0x3d8c48084df07ad 0x240c7b08859143e) (w 0x31bc488890d05ae 0x244c4548159198a 0x3bc7088b570cd6 0x34c2ee8e350cba)) (q (w 0x56654886d681a7 0x253416bc6b91245 0xf0e297816286a3 0x1b5a1ebc3cf000d) (w 0xaf431e83f78d2a 0x65c38f88510bf6 0x13cc53287e314f2 0x32544bd43fb89a6)))))) (q (q (q (q (q (w 0x11a62488fde8853 0x17ea267c00112c1 0x1a404085dd1fde 0xe7a290c8cf127e) (w 0xacc18a81e701e6 0x3ce6bd822b2152 0x42d4079864b0a41 0x14dc27d84f907a2)) (q (w 0x438429a80ef0bba 0x14dc467893f00d2 0x3ce07780810a6a 0x13e604082d712f9) (w 0x228227dc6cd0ab5 0xcf216bc08105ae 0x2de436d452182fa 0x24ea16bc08105ae))) (q (q (w 0x1adc16b88cb081e 0x425c290833f0ab6 0x8ac27c85390a5e 0x192c0cb8f0b0056) (w 0x38e476f8e910c7a 0x38445ab80ef0102 0x451421485dd1af6 0x260c0fb42d781e6)) (q (w 0x19fc61b41f78bf6 0x13ea27cc52f0b96 0x125430e800705b6 0x174c61b8ee3067e) (w 0xc07785dd067a 0xcfe0be833e867b 0x124c30d82df02ed 0xc4c1eb8a390cd6)))) (q (q (q (w 0xc4e2ee8a210d9a 0xb6c2268fdf1825 0xc4c739831909d2 0x451419e85c9067e) (w 0xacc7e980290d5e 0x19241e98003000a 0x192c1158a2109f2 0x14e46bd80ef03ee)) (q (w 0x2582014c5dd0a5e 0xa42ee895107f6 0xb5c1d38b5701e6 0x3bc04091450852) (w 0x24fc5428b7283ef 0x233c4a881f70a62 0x3cc16b83a70052 0x1ab45ab80ef0102))) (q (q (w 0x24ea014c8a901a6 0x2bfc28940d3987e 0x7de6808bea81e7 0x1cfa16bc4db1b79) (w 0xaf2189c1290726 0xc6634d869302b2 0x3ae219ec3f70579 0x4449433f8b46)) (q (w 0x1d2c49e43939122 0x15544b1894f07a7 0x24043a588fe87af 0x158c28543f7920e) (w 0x1ae485885d7139e 0x23dc22043fb8b1a 0x223c3a58896892b 0x13ee3a5898689f3))))) (q (q (q (q (w 0x418a0a1c1430101 0x14c4508450b86b2 0x2542290c74b127e 0xa44b88521164a) (w 0x156e5208bf28a43 0x157649f84cb10e6 0x2543448e252151 0x335c06e90b5049a)) (q (w 0x161401d424d82f2 0x180c8548085068a 0xf6c126829b17e2 0x134c4ba80290866) (w 0x401b85790ace 0x8e412c403b927e 0x35e435c8a4303ea 0x22c2f286bd0dae))) (q (q (w 0x2f343ae872503aa 0x144092810d0e1e 0x1d14429901d0076 0xedc4e289e90ece) (w 0x1c7c44a8579074e 0x21cc3c2878b0f1a 0xb0433c8b8314ca 0x401b84d30ab6)) (q (w 0x25d4490860312a2 0x14844b0855d03d6 0xde01489710342 0xdf436b865d1535) (w 0x1e7442990770077 0x3be4530871f0d62 0x2ad401b408b8d72 0x17647524037927e)))) (q (q (q (w 0xf6c784861d054e 0x94c3018b1d00b2 0x68403481f9039a 0x43438340598c52) (w 0x1641d98125203a 0x1cfc3b187b91fee 0x6844ba89210c06 0x1ecc03489610c52)) (q (w 0xa429089710342 0x2d5c4824037806e 0x22a44674037806e 0x2d740404037806e) (w 0x2c9a01bc03700b3 0x8e67ef8443096e 0x258a126cb5509f1 0x2afc6f2425987a6))) (q (q (w 0x1a040038f7b0b0a 0x1974335869f0d4a 0xd160be861f0c3a 0xd1211cc4690471) (w 0x5f412c84d31dc6 0xb7c001810b01a6 0x3c945ae80810d5e 0xf4e591811d0052)) (q (w 0x3c94014824d01a5 0x11a65ae80810d72 0x22a290c27f1651 0x21d4438886910f2) (w 0x2f9408345218a42 0xbdc04085211112 0x255c48c808a8a43 0x14844a7890112a6))))))))) (q (q (q (q (q (q (q (q (w 0x131c29c88291a4e 0x1abc17b83d308d2 0x3c940148b5d0102 0x964040408b8216) (w 0x3ab417980d3007a 0x22c64a86af1646 0x1552045cf250052 0x3c943578ead05f2)) (q (w 0x134c1a2888487a7 0x3ab411c88cd16aa 0xc08580290d5a 0xb7c5ae80810d72) (w 0x325417c8f251196 0x22e357808b07a6 0xb7c11c8d5f11b9 0xf4c35786ad1152))) (q (q (w 0xd1604580030052 0x26241e9c74b1299 0xf411c8d5f08d3 0x2c8c16f80d304b2) (w 0xa435786ad1d5a 0x20404580031e4a 0x2372045c34516ba 0x12c11c434588d2)) (q (w 0x18747b983a48473 0xb6404586d10472 0xa435682df05ba 0x20401e83d68117) (w 0x3254089808a8473 0xbe47568b230472 0x22e5ae8f250052 0x1aba16cc3f71185)))) (q (q (q (w 0xd12045c0370116 0xaf434a8a6f204a 0x1cfc42c871f03ee 0x41147f687e30f3a) (w 0x235446288d11192 0x2c6c1b241f7919a 0x1a7c37d8d5118c6 0x19a462a8bdb0e96)) (q (w 0xa41a28f951c22 0x57216ecb5d0102 0x133404a80f106de 0x367c116887504ca) (w 0x159c35c8347212e 0x2162078c17d1706 0x20ac6f28f791c92 0x2c7c2e9865d0b0a))) (q (q (w 0x20ac082426582fa 0x4160be84c118c6 0x3aac42482a902dd 0x2be431e85d90dae) (w 0xb418784e908e6 0x33445f815d000a 0x8ac0998e7d0196 0x169c41590a903ca)) (q (w 0x174c6e482650b0a 0x26040be80f1020a 0x1bac2698603124a 0x15e42b386b9049a) (w 0x7dc12c82dd1706 0x34c04082f705b2 0x1abc17c8239192a 0xa47928b5d0116))))) (q (q (q (q (w 0x19747ec4005806e 0x18f4320907710da 0x24541a882c10ab6 0x143a581a1128a) (w 0x7dc12c82dd0dd6 0x34c11c82d9192a 0x2d740408f250052 0x1abc17c82f7006e)) (q (w 0xdc75680371646 0x2fac51a8e9e800b 0xf8c10e834b0692 0x273c2df40378b1a) (w 0x3d8423888830b86 0x21244f486b90b1a 0x202045c8511016 0x22c6a240cb85fe))) (q (q (w 0x3ff46d74037806e 0x334c804808b9d3e 0x2572066c06912d2 0x3c64c388db0e96) (w 0x4162b88f051109 0x15c38f91350e6d 0x39e461287e300be 0xebc28381051c86)) (q (w 0x34aa082c74b118a 0x5be353861f0a36 0x4146bd866d03ca 0x409c5048344820b) (w 0x20dc082892511a2 0x14ac16c80050a0e 0x1abc17b88a90d5a 0x4160148b5d0102)))) (q (q (q (w 0x3c146bd866d02dd 0x2f8c465416f9b06 0x14ac078810512a6 0x2d7404088a90d5a) (w 0x29e407140f18052 0xd402e878d0e6e 0x2f3c2b88ef9211a 0x68449d8915111e)) (q (w 0x252c464894102de 0xa4283852b01e2 0x22a45ae8081000a 0xf449e40f18d5a) (w 0x2f8c4b141059296 0x204014803d119a 0x3f8a0b7c8a916ba 0x37aa0fbc0690c52))) (q (q (w 0x7dc13a868d093a 0x180c2c68a0b0cba 0xa44c3896d0102 0x5bc48888a911b6) (w 0x3c43568b5d020a 0x7de00286af05ee 0x5bc0fb88131345 0x2d7400280f1020a)) (q (w 0x350c3bb8d0e81e3 0x203c82484f12012 0x298450f89e90f46 0x1cfc39e87450e8e) (w 0x4a434a869b054e 0x3b847d541058f8e 0x5be3d1878d19a6 0xdbc6c1866d1ca5)))))) (q (q (q (q (q (w 0x15c4372839315da 0x202c091810b0e66 0x331c0b7874514f2 0x18c43884cb1c56) (w 0x25bc082805d00aa 0x24744a78107204e 0xf42aa883712c6 0x3c455a853106ba)) (q (w 0x2d7404080050052 0x3c635786ad1152 0x94c1bb80cd043d 0x2ebc3d1880f0bda) (w 0x1d143a38a610ece 0x1a44b4873f0e86 0x103c49e40cd8c52 0x3e5c451894f156a))) (q (q (w 0x22a40028029119a 0x4165ae808101e2 0x254c4658be31275 0x41429585311146) (w 0x1ab445480050052 0x4165ae808101e2 0x276a083c8130009 0x1ac43d9880510b2)) (q (w 0x2040d0858d0d72 0x7de55a894082df 0x180c4fc816f12a6 0x3c408288a30052) (w 0x20435686af05ee 0x3d8211cc00516ba 0x1dec55c8cd314e6 0x15cc2b189f70bae)))) (q (q (q (w 0x5bc56d89251302 0x6520b7c58d0d72 0x1f043db876b178e 0x448038758849b) (w 0x19940f3883b0faa 0x163430189e9032a 0x351414141e791f6 0x94c11485ed1c2a)) (q (w 0x21243b087851006 0x2fb412685d103ce 0x242c44481a10c52 0x30fc034816f120e) (w 0x3d0401486030472 0x41445186b90b1a 0x20435782f701e2 0x23220b7c00516ba))) (q (q (w 0x232c4618ab5006e 0x180c46a88c511a2 0x228c35c88a90052 0x1abc17b80f1020a) (w 0x5bc0028b5d0102 0x144098912806f 0x1a40668128820b 0x266c0d08ab5129a)) (q (w 0x23744c4895f126e 0x20445188a90052 0xdc08280f116ba 0x41c00286af05ee) (w 0x19ac1fc861e800b 0xddc53989b48053 0x28aa066c58d006f 0x214c12b40f191be))))) (q (q (q (q (w 0x47b1823e820b 0x137429584fc820f 0x79e40585e682df 0x354a11ccacb000d) (w 0x1cfc3a289c90f46 0x9662678950849b 0x282132c4df09fd 0x2b8436b40a187de)) (q (w 0x39cc16186e68507 0x232a161c6c509be 0xe8a16cc8c9075e 0x1d5c4b142dd800e) (w 0xbfe240859485ef 0xd1648080011205 0xb721a8ca1f2089 0x14c44a542dd8016))) (q (q (w 0x14ac49e439386ba 0x25dc1be43ef8a6e 0x232429888cc87f3 0x24ec298894e88d3) (w 0x14dc4a543ef87de 0x15c439943938726 0x133e5ab89028903 0x2e32274c5b51a05)) (q (w 0x253a28dc7890756 0x16b47cf45219146 0x16fe7018cdc8abb 0x1c7c40b88530505) (w 0x1b5a141c2bb0f16 0x1ae459842bba15a 0x172e1d38c9e8b93 0x42c68c86a30449)))) (q (q (q (w 0x10d425845d3800a 0x14443f787470812 0x234c1f084d30ba6 0x1ff417244b1800a) (w 0x38ec84b8ba9011e 0x2df457b8bad0232 0x174e0bc82ad000a 0x157e362855f09fd)) (q (w 0x292a2ebcd491069 0x2022f2c4e30b5a 0x1334431466599d6 0xca619480808cd7) (w 0x1e1a17ec2fd18a1 0x2b6c46585851d66 0x19ee46e86b91146 0x41d2355c57715b9))) (q (q (w 0x2d1427e46db987a 0x6f419382cc8ddb 0x6141508ef0859b 0x3e0078080830b) (w 0x150237bc9d70101 0x1402392c4ff1d76 0x2d5c46c45018d42 0xf344638cac8e67)) (q (w 0x5e40478d3d052e 0x151e2a385088eaf 0x23623acc3471941 0x23623e3c8d3000a) (w 0x3fc04047dd8a72 0x1ff626085cc8fc3 0x204e3238b451c71 0x20a63388edd0df5))))))) (q (q (q (q (q (q (w 0x41ca415c8a31195 0x20ac02c483b8b6a 0x2ad42da8e889093 0x212622180051092) (w 0x351445fc3cb11a1 0x2c34377891b02de 0x234c462885310be 0x8741a486b9000a)) (q (w 0x230c08e88b50b0a 0x1b3c76948df96ae 0x235c479822721d6 0xaf40cb82a505da) (w 0xd1c46f871f0582 0x38f445a8585043a 0x111c2218005023a 0x230c46d884911ba))) (q (q (w 0x20ac29584dd16ae 0x2ac404046cf91b6 0x22d62b78a9e9057 0x22d41a382f31945) (w 0x204415852b1196 0x236c42488dd0d9e 0x1aa367cb571186 0x4a407080350026)) (q (w 0x1d4c54681450246 0xbcc51d406b8e8e 0x370c424c10b0f0e 0x1e8c3a0880b0246) (w 0xd1c45948d78f3e 0x38fc44288d706ee 0x2045ab88c301fe 0x243629b8a4491bf)))) (q (q (q (w 0x2f522e9c2f30ba5 0x188c46849238216 0x140c2de83cb16de 0x2e3426886d91cda) (w 0x32a47ba85131d62 0xf8422a88d5118a 0xf2c64f49779ea2 0x1cfc0d48a6111a2)) (q (w 0x401c7368129178a 0x23544628441171a 0x188c45f498388aa 0x127c268839b0a06) (w 0x3d444bb8983134e 0x14469890d1192 0x22fe2b187788737 0x72a4bbcf331719))) (q (q (w 0x202c4bb81cb8b16 0xe6c42988510e8e 0x115446a88c51ea2 0x243446483e1117e) (w 0x260a1cdc00511a6 0x200c0e58123021a 0x1f9c4e287471392 0xf8445f839b0fde)) (q (w 0x14469890d1192 0x3eec00987888737 0x370c546810f021a 0x201439c81230252) (w 0x15dc42585e70e7e 0x218c25a8c60921b 0x39b43c488c900b6 0x5e406a44b5918a))))) (q (q (q (q (w 0x12740618863012e 0x9d425a8fbb0b8a 0x111c22a88d5118a 0x25de028810d0066) (w 0x1a6c00a89a71c3d 0x212c15e82c10ac6 0x1e744e28a611392 0xa9c3b849838f36)) (q (w 0x203c38f82bd045e 0x9d412a8977096a 0x234c4c1837706fa 0x24344428447000a) (w 0x235422a8b571186 0x8be0868033118a 0x1a6c15382551f79 0x2b342b1837706fa))) (q (q (w 0x212c4e287a3057a 0x1cfc39e874514c2 0x48c1178128896b 0x3f407b87c9096a) (w 0x231448688850736 0x115400288d311aa 0x236c02c8b571186 0x36fa117c6cf119a)) (q (w 0x1d1c5c281231092 0x41c50f88050fc6 0x232c1cdc8cd0ade 0x8be46d86cf045e) (w 0x2dea367cbbf0101 0x20446b8377068e 0x420c4428b571186 0x214a424c39b1196)))) (q (q (q (w 0x80c7f98dc100d6 0x10ec035c79d100a 0x15dc424890d1096 0x23142a29083110a) (w 0x232c46688c311aa 0x1aa21dcb570736 0x15dc486884b087a 0x5dc0a5817480d7)) (q (w 0x1f2405a836d0297 0x1ac44280fd01ee 0x16dc23a88d5118a 0x5dc188813c80d7) (w 0x2d446b8377068e 0x3fc71f80f9110a 0x41d42db806b0102 0x232c46688c30876))) (q (q (w 0x212a035cb570736 0x2d639f84b50ae6 0x234c46a88c511be 0x232c46688c3000a) (w 0x2b3207fcb570736 0x279a0acc23302b2 0x246c38783e7002a 0xdf40ac900f0ea2)) (q (w 0xd2c2b185731306 0x237c06690b10692 0x43403588dd0d72 0x48c094810b021e) (w 0x23341cd88cb01fe 0x1446988d5118a 0x34ba035cb571186 0x15bc6df8ddb10c2)))))) (q (q (q (q (q (w 0x1e945ba815281ff 0xdd483a87e30976 0x161429284d109c6 0x309c020804501fe) (w 0x31a40f48033190a 0xbcc15683470e46 0x230c00288c5177e 0x15bc5c2806b0a0e)) (q (w 0x218c0858b571196 0x11a4465856f1776 0x1ac356852b0a0e 0x1c22019c8db045e) (w 0x127c39f824d1ae2 0x48c34984d505b2 0xcc86b8e790b7e 0x2d5c46188d5118a))) (q (q (w 0x15bc28384690a62 0x1ac356852b1196 0x29b2019c8db045e 0x15bc01983a90946) (w 0x1ab429584691196 0x8bc46d806b0a0e 0xab45d690728067 0x4745ea406b85e6)) (q (w 0x3a645bd907481ff 0x15bc07f8b8482a7 0x36d4465803311b6 0x42c446e40ff8066) (w 0xac615880808623 0x26fa1cdce231601 0x20ac29b88c907c2 0x1446980811246)))) (q (q (q (w 0x12d4094443b8b0a 0xf841cd8573087b 0x271480288dc88d3 0x200c40484850b5e) (w 0x127c0e580a320ea 0x1cac5c6825508ea 0x194736837706fa 0x434234805f1306)) (q (w 0xe6c1f185731e22 0x14dc46483e1117e 0x1446988d5118a 0x28e5ab88c30b0a) (w 0x10f44c1815906f9 0xd2c2b185730ea2 0x19ec35c80cd0692 0x235446285b711ba))) (q (q (w 0x230c23a800511a6 0x5662c28f1116ae 0x9545668d130579 0x2b6a0e5c37706fa) (w 0x41d21cdc6bb0ac6 0x28c27f84df02b2 0xcc11788db0876 0x26ba051c0ff119a)) (q (w 0x16141798af70216 0x232c45180810ade 0x28e01988db0146 0x420c83a866f1741) (w 0x15dc442856f1196 0x10ee5b88a9c82b3 0x27244d2869b0575 0x1e6c3ce89c514c2))))) (q (q (q (q (w 0x21441a8e3a8577 0x218c0bc80b10976 0xaec1be827504fa 0x11d43bd900f045a) (w 0x15cc2b188d5118a 0x10ec35c8577110a 0x144698b571186 0x2ee40858ab68577)) (q (w 0x41d409a84691e22 0x1e1c21d83470576 0x2354462815911ba 0x15dc4428b571186) (w 0x233400288d31192 0x27042e98bb882b3 0x234c46483e10f0e 0x1aa15dc8cd000a))) (q (q (w 0x248c15d80a30066 0x28c11781590102 0x15dc442803301fe 0x15bc4658ab511b6) (w 0x129c4e5403391b6 0xdb40a9406b8c7e 0x3fc01988cd0622 0x2dea019c8db045e)) (q (w 0x37d457640a386da 0x214c5a94153812e 0x1d4c0a441598fc6 0x202117c57d02b2) (w 0x6bc04042bb8666 0xb461688080835f 0x2020ddc1bb0101 0xbcc04043119362)))) (q (q (q (w 0xc9e193808085e7 0x202169c2d30101 0xadc08142d585aa 0x3ee07d80808207) (w 0x20207ac0f50101 0x40404040f981f2 0xb2616480808203 0x2020dac1b50101)) (q (w 0xadc19d42ad855a 0xc8e19180808667 0x2020dbc1b70101 0x70404041bd837a) (w 0xc0e15b83028383 0x7220e1c2b70385 0xadc0e241c9856e 0xb161628080838b))) (q (q (w 0x202165c2cb0101 0xcd40404337866e 0xcee2248080866b 0x2e1221dcbb70101) (w 0x2bdc0404449856e 0xc86190808088d3 0x202242cb7d0101 0x2eb404044b598fa)) (q (w 0x16fe56880808b5f 0x2022e9cc730101 0xadc1a1467b98d2 0x1c2666680808687) (w 0x202395ccb10101 0x35f40404787997e 0x20ae5d380808f93 0x202424c9eb0101)))))))) (q (q (q (q (q (q (w 0x22cc04048d79bf2 0x237e62880809167 0x202486cde70101 0x399c0404923959e) (w 0x260e79b808092ef 0x2024d7c2b71dfd 0x2b8c04049b19b9a 0x275e79880809367)) (q (w 0x2024edcf170101 0x17dc04049eb9caa 0x282615b8f288bef 0x202505cdcb0101) (w 0x3f0c0404a0d99b6 0x285e15b8fb69423 0x202510cc6b0101 0x425404042af855e))) (q (q (w 0x28c68a580809457 0x1c0a01ec2b70079 0x32440404703856e 0x28ee8508080946b) (w 0x20251fcbc30101 0xadc748431b8636 0x18ce15b86329487 0x202525c2b71fcd)) (q (w 0x3cf40404a4f954e 0x297615b8f3e94b3 0x202178c2f10101 0x29340404a699bae) (w 0x29c615b8f0a949b 0x202539cf690101 0xd5c04040ef81de 0x2a0e718808086af)))) (q (q (q (w 0x27c2167c2cf0101 0x1d9404042b7856e 0x27c668e80808ecb 0x202391c7230101) (w 0x40340404a939ac6 0x185e30b8080952b 0x20217dc2fb0101 0xbf404042c38586)) (q (w 0x206166808085fb 0xb3600b80151659 0x2a6e4ad800512a9 0x1ae437882ff1369) (w 0x2a7682f8c4a85ff 0x2a9e54d800112c9 0x1bb629384dd0dd9 0x437a544ce831511))) (q (q (w 0x44542e1459b8b36 0x27143a082d69557 0x334c16bc79b0f3e 0x15942c6877b171a) (w 0xa143c44ab18aea 0x34541a48771203a 0x41741bb90592012 0x2ac62c68ab111fa)) (q (w 0x203c65c8f8d1681 0x1cf43a3905d13d2 0x43ba55bd00920b2 0xddc67d83471f02) (w 0x26140c9840917e6 0x7ac49789951e06 0x3e342b285070e3a 0x370c4cf85c30b8a))))) (q (q (q (q (w 0x2adc53e880f1342 0xb5c6de873d0e8e 0xb5e142892f132a 0xcf2349c6931e81) (w 0xee219eca611392 0x137451b4ab788be 0x2ae673b8a4a946f 0x2afe26e852d0e2e)) (q (w 0x2382565cead1261 0x238651b852d01ca 0x2afc45b89b11595 0x3a12470c8e10b46) (w 0x14b427f88e1098e 0x3bf400348e189ba 0x14b4446802121d6 0x26c60be8f7a911b))) (q (q (w 0x1be636485ab0df1 0x3fac2b985631ae1 0x28de35c86d90dae 0x1ba431c8ec5089d) (w 0x411f463991c2 0x298450f8d76847f 0x2b2e0cc904a957f 0x1e744f489c9146d)) (q (w 0x11943214a378f36 0x3a7a321c6d90dae 0x202c0454acf9b5e 0x190c42788510f76) (w 0x334c6a387771066 0x103c0cc8a372012 0x22e31386b900d2 0x143a207cd430ea1)))) (q (q (q (w 0x143e1bb900920b2 0x29da419c3d11421 0xe0c4814a378562 0xc6e0c1831a8707) (w 0x116253bc5771095 0xbd41a9846d1496 0x116614e83c51e02 0x3462ea80d10d19)) (q (w 0x1a942708c570205 0x17561e284fd0a0a 0x302c0388ecf0015 0x1a9426f89af0746) (w 0xf1427e8bd71a12 0x12cc77545d58baa 0x138416e89af0746 0x12cc1f84ad1878a))) (q (q (w 0xe8c27e43f18016 0x29a61e285d514d2 0xfc61f884bd2121 0x212651886a51091) (w 0x21241e283f114d1 0x16346c843f18baa 0xf1477d83f08bab 0x138426f82dc87e3)) (q (w 0x10401f82ec9093 0x12c6414a698866 0x192c0de86008097 0x16de2db8b3c95ab) (w 0x2cf226fc4df15a1 0x29a2568ce170cde 0x2b442034a698096 0x2b8684b8a6895a3)))))) (q (q (q (q (w 0x2aa435383c515aa 0x24c407c8f8a95c7 0x14dc5718a9515d3 0x2aa435283c507e2) (w 0x163488a85c495c7 0x2bde1b286fa95d7 0x2ba41788aeb11b1 0x21f454a8af71342)) (q (w 0x132c21686830cfe 0x1a7c3528ae3093a 0x14cc4bc8aa90c02 0xfc4294853712d6) (w 0x2aaa178c3c515aa 0x6dc46c83c5001e 0x12f4259884905e2 0x25e42c684cb10fa))) (q (q (w 0x14dc294896b0a66 0x78c4f8400f87e2 0x7d2216c2ad141a 0x27e413f81fd0c0a) (w 0x425c6f2800f085a 0x203c401876b13d2 0xf1456a858d0b8a 0x25ac077898f032e)) (q (w 0x14cc4bc849d0a52 0x2364265887d00c6 0xfc429b82f1036e 0x41ca007c4eb0812) (w 0x2b5400789a1219e 0xfc429b84bd078a 0x27246e78a58801f 0x104449841f5900a)))) (q (q (q (w 0x432c2e98a690592 0x170c2c689a1212e 0xf1456a852912d6 0x14dc4bc82ad0382) (w 0x7d2164c3f10a66 0x425c534893109c2 0x17e431e82ad0592 0x2b5417881c1001e)) (q (w 0x7d61f88537078a 0x3d9c2708ae11261 0x7d42bb889d0fc2 0x3c156853312f2) (w 0x2b5417881c10a6e 0x1a220fac3c507e2 0xbbc5068c8f051a 0xa3615680ef06ae))) (q (q (w 0x323c1728e5f0d11 0x2f040768fc48593 0x1a3c1338e5f0456 0x24c416482c50d0a) (w 0x2b541f8853714d2 0xab407781c1078a 0x3c0fa85f5051a 0x2b5484b82f1036e)) (w 0xf878a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,2040039),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1031441426146107444),(14,7674764365205163180177),(20,127008023109798),(25,1135044006570106920),(27,572025878461554750),(29,114859759716414395868110913),(30,139103723774005),(37,109414159106183),(44,2039860),(53,4612140935322240917521),(60,1117003217700716560),(63,109962438246537),(64,8449478081654073696308),(66,999893685813559441),(67,16980385985),(69,172884213733461342611802763350783052652585),(73,8707822583874506072197),(80,1148544912465666193),(81,2089179),(83,1216014784571498502),(85,8781505959783715446919),(86,4422080338314117699579800034803847),(90,5699666615676275420161756730236981),(91,8523413693230765957263),(95,7674624745370176069774),(101,16711491636),(102,4686035998007800373310),(103,1062975417751773317),(104,71939388301821483685126281),(105,1121521665769537620),(106,7674566190327542120583),(108,2695441),(113,1531274456545288211),(115,257520848090801436303577874449),(116,1139523418821107852),(119,15504023604),(120,69823436044574059931443332),(121,3579091739247999762454),(122,86321663205428),(124,117107988783156),(125,86321663090740),(127,9298280527665604337704),(128,117107988668468),(129,702643465285042229),(130,130575795002109404621013057),(131,186923486994517),(132,1148554259388358860),(155,77077101642721328830324868),(156,76169411036720840517574803),(157,1585335794821365789),(161,1026874047126208553),(165,8191210138977971642510),(169,76472232859501796672118929),(172,237502900961365),(175,4612122919274463797284),(177,1139534415481471191),(178,1004406081533935756),(180,123709353689128),(181,106115691421853),(183,136903627808964),(185,8707709976289488240677),(194,7674768878700193783944),(199,762603103169222970812621963268),(200,138003005079700),(201,9335079439123485098071),(202,15238051027666000945239),(205,5172633488774476053746941877870742),(211,3991977687542609296293890848427492571015880708),(213,126034427818946618085416966),(214,10773348923201055662084),(215,95119098552372),(218,92919806599220),(219,125905424130100),(221,828757449729155124),(222,125905692565556),(224,125905155432500),(225,774711505958502453),(226,1026915284316102709),(228,1026913085091250229),(229,6491133676272589314955955927523381),(233,4685909894469455093782),(234,732949363142068955020605325318),(243,194072191664181),(248,255046176679795866753950859272),(251,1121521665835827272),(255,1121520017173192864),(256,1022421580360491158),(257,63145470000283397004500115044417675293),(258,97868280283286),(260,1387137825644027909),(267,107598382910852910686052425),(269,17614096561584327188257083269163991089),(270,572008834085142581),(271,4649056922773817245740),(274,17114808545),(276,10920940906132697063460),(277,12483674284),(279,68725181227020),(283,1207024624592855044),(284,8043753310768690528389),(286,12819341489),(287,8322211925),(289,69219341984059482428383380),(292,127008761307337),(294,1265580220942393389),(297,89464348029153588610981929),(299,114859759347119225349832769),(300,1139533865390080096),(301,59485508650031222213458178638443257922),(302,31435650401716857226207240),(303,1720444885033271343),(304,124825649438156246720233486),(306,120411020501140),(311,76775497444670171669586105),(312,108313439338637),(321,37782916828106973113630756),(322,6308945939),(323,2515281262251981731508037960089628),(325,869292045398843532),(328,9408965503956914069638),(331,1031442526463230085),(341,1026935627428962436),(342,1466420),(343,1148513574035103796),(344,12013690932),(347,85771907293237),(348,3394439627833014984716),(349,103915459944500),(353,626468995025186888999563993140),(354,103916265316404),(355,17114652865),(357,103914923008052),(358,12545173125540526235653),(359,9335083923479846879284),(360,828760198978109492),(361,846774597487591476),(362,846777896022474804),(363,982999348172499781776480477213),(364,7822320299544079278120),(366,981900731069595794),(368,986391683225854100),(375,12953526324),(377,16711622708),(379,8412679184485817327657),(381,631407757716949871962086228020),(382,1148554807130456116),(383,63473212974266446591045718230008610878),(384,16711688361),(385,1116998273120665653),(386,123709555343517),(387,9150557956290641444996),(389,77078282130749906077515828),(390,15839125671),(392,104465953898548),(393,76471494534826902380118024),(394,124258908332187),(395,1013431975909269661),(396,68726725173301),(397,123708011642932),(398,106115557081245),(399,9335115465172194959549),(400,103915527053364),(401,139100906020916),(403,106115557072948),(404,106115556941876),(405,139101174472756),(407,1062963875161890992),(409,7084401006900166230069),(410,139100905906228),(411,139100905775156),(413,103366442385460),(414,229256563884085),(415,123709555400861),(416,1010196854899879905402200621122),(417,1135011021691519029),(418,1139528367697559616),(423,1432213954964701233),(424,1878056575789867081),(425,12953575596),(426,140200686117036),(430,138552828133500),(434,17114325164),(435,17114456236),(439,13960208573),(442,1531292599292960850),(447,76170850058410522416980125),(449,14362001472),(450,9335052406527920095377),(451,114860939934234693262360653),(454,123709488226505),(457,1135044009858662472),(458,80273342496835),(460,1540300898059345987),(461,68725987065947),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(476,11953868503918762827780),(477,11953940561512800755716),(478,6653432566578965862610439078215684),(481,1139547610023682263),(483,1040449725718405317),(489,76774168810667520505061417),(490,1026932878649892996),(491,626466576546281789593043517493),(492,71637267500358471861739718),(497,51682885574663),(501,446467747392665424327541270107945043017732),(502,981902929958609095),(503,1121515609998917704),(504,125908578640073),(507,68916594038346598693904425),(508,30226540074116997601107997),(509,11602063187185955664374763390166295152227896336392),(511,1035945575865450695),(512,311992928832496105195600969769),(513,1035941177416278150),(514,1035947224730230935),(515,1035945575865442438),(518,16912449632),(519,4259921471595942850919671708045275787168170028),(521,139653077254228),(522,8449532134196792926344),(523,9408807865323961450646),(524,886464203882927368394676707396),(530,591804859687790478531419766951),(531,102762605791365006472323078),(532,138555176222816),(533,3557179400),(538,17114603665),(539,140204511453359),(541,136901815468084),(542,20771337624602265345176693797611282440),(543,29140413759496),(544,15053020595190753755202),(546,112709740839044),(548,6198669009303070220328),(549,113809252466820),(551,123709488275652),(552,120406322233476),(553,31435797993682745162113060),(556,567040920709059050185877004341),(561,15827756825788771803165),(564,101165137297460),(565,1139529467276435661),(566,8449514110450958409861),(568,14093884498192760496175),(574,12101532538946816909380),(576,871612556682229075378531115037),(578,136900204724276),(582,8302007724501015724182),(583,77078245336349749439611014),(586,693278461854838530937994100777),(587,932349587209011350),(588,12101528030948740333609),(589,2576140869556192473976843096408108),(597,31435871776159289402007620),(598,32946918298147842523758608),(599,14942295089804420415504),(600,5172631011079016243928082286190632),(602,140200685781044),(604,1013431975841890449),(607,7564070381717485133959),(612,1148541614534762641),(615,136903559659584),(621,188022797295635),(623,69218862436284605572087861),(627,127008761372807),(628,17114833111),(630,9408879935014238224577),(631,12544348973408069525572),(634,1117016417613054112),(636,68916151118271621449981980),(637,76170738909512337499529257),(640,1130522268021588116),(644,7708107968795103873711117114556481),(645,106115221471367),(647,6490685541978368007296442444554281),(650,2891784),(653,17614319690372887953074616392818409476),(656,7896161295394677637173),(675,7708107968795214563182758626607169),(676,1148520721666113702),(677,1585320401255923739),(678,2555893126203498307718973206216712),(679,454914145604149256),(680,1139534415078727881),(681,124826092304153396034289690),(682,1139528367697362984),(683,68312389455026564260602003),(684,4686035998005518434333),(685,292763115588976657),(686,8265145765950108827744),(687,626464763342037829934531534982),(704,139103590695085),(714,262472306053458114634320543810),(715,14056905430107952029764),(717,1148541614735728785),(722,140202833731744),(727,828760199582089268),(731,1148548762098589886),(735,139100905914420),(740,572025879401078832),(741,14020912730606959894581),(744,99135754568063921825587208),(746,572010484829126664),(747,7674683292164526555269),(751,15436906723),(753,138001461330070),(754,137453652074683),(755,235303877705781),(756,1040457423105220809),(757,4612068869479248314397),(758,169328750534692),(760,12101532530700077006853),(761,76471494530323300605042724),(763,139102516387892),(774,3991983132392807325053001755908692344842821636),(776,1071971074282225837),(777,126457260597391),(778,1013428127618637984),(779,1139516820946296884),(784,1135012671898640540),(793,7933000741446751100981),(794,1117016416606322845),(795,15237474523479968129046),(796,1139534415213011132),(797,13208364209366677250121),(801,14021164875011286925356),(802,139104060399804),(812,136903493492920),(813,140203706269819),(818,140204712845364),(819,6653432566578965862614287772098630),(821,1013424826398081040),(827,136349105856521),(828,68725181423645),(829,101166815035444),(830,1144045712428351662),(832,1126023616599310493),(840,9335034403677772824780),(841,563003286044172317),(846,123709756735648),(853,563017030140821533),(856,4612235513111626752041),(858,1121513418626170952),(862,208915598770235),(863,8276168942867201505423600160178242),(864,140202632290476),(871,136901949571124),(877,557138912105551946918499975208),(879,126041881028721548425076789),(881,1013428677374091409),(886,8449622215536330580174),(889,999917326320246929),(891,846777896961876020),(892,140203706245335),(896,106115557081140),(897,76471642496124798903697461),(898,12545173132139743846429),(899,49183545467200383874201322732220628996),(900,972894631594532916),(901,945824577910268267328631742508),(902,1117018055470555144),(903,1823994134176776196),(904,3318039),(905,1842008532686258180),(906,8707894651365021622478),(907,1013431976379195542),(908,1031448573777313925),(909,51682885672982),(910,139104865665236),(911,3547445),(912,10920927395334150496294),(913,101166211055668),(914,74961665921339463051092116),(916,24483625863555102978187268),(917,118208037281844),(918,3318031),(919,3350799),(920,3481873),(921,12953387048),(922,3252503),(923,3173137230899041058820),(924,3514653),(925,3350807),(928,3449113),(930,3514649),(931,3547417),(932,3318043),(933,454910296507981865),(934,3416349),(936,262470492037476332793191841836),(937,3547421),(938,3252517),(939,532378599793567361825581965445),(940,140204712902719),(941,3252519),(943,3350823),(946,8449568153646620778548),(947,3481897),(949,3547433),(950,435607954788804544792258213469948158820356),(951,14352044320389790793794),(952,1783483730447679532),(953,14499618272979467206722),(954,1819512527466643500),(955,1842030525603495980),(956,436899747497435206),(957,14942340130748496445506),(958,463922444504473607),(959,9298113844446847803421),(961,3187007),(963,106115489890356),(964,1787965337157812228),(967,67103057689934427164221585),(968,3252549),(970,436900847075991600),(971,3350847),(972,80273342496875),(978,3547457),(979,1040453574143393927),(981,3252585),(982,3285317),(983,3318085),(985,27984830500),(986,32704756601788517444756623521200286780203114971140),(989,3449161),(990,23018520584),(991,3514697),(993,3318109),(994,67103426737417438858125462),(995,11275124776),(996,106115489988660),(997,1026900988382969956),(998,900800198816596040),(999,954843394345042004),(1000,262472305868950137102397882384),(1001,1013428677307343008),(1002,864771401797632064),(1005,1724948480633724969),(1006,1013429226660233256),(1008,117108525670452),(1010,137454121820307),(1012,14943123747737004294150),(1013,17114652894),(1014,3514711),(1016,1134987379439861884),(1019,136354543165644),(1020,1139536614034833596),(1021,17614238560735380225243086713983975468),(1022,123709958062285),(1023,963850593599782998),(1024,1035908187637710950),(1029,3514721),(1030,1008886589873487968),(1033,9335092958719668560078),(1034,9372008965414309183681),(1035,3481957),(1038,2629769),(1040,3449191),(1041,140202833797292),(1042,48851238470740615188563245700779008005),(1044,1148555359772344495),(1045,9187505472788034289716),(1046,32947139744644019507281964),(1048,7121298993149788815517),(1049,1031441426750152756),(1050,7674638256168252850309),(1051,876630),(1052,657604719426961424),(1053,17114521772),(1054,127005942448278),(1055,140203236507820),(1056,1139531116745236680),(1057,123709488177345),(1058,47832312872979),(1059,15839133777),(1060,117112150016204),(1061,229256563753013),(1062,959370085461631123),(1066,15101255893),(1067,762603103169222970812622249990),(1072,194069977014277),(1074,112713432309933),(1077,136354073264332),(1085,124807321944214),(1089,15238595941778422685775),(1091,12953321524),(1094,69219305176157872622583941),(1105,68725986992181),(1106,139653413183653),(1107,1126004373065261213),(1108,2039977),(1109,123709555400849),(1110,954875284611965093),(1111,139103322087600),(1112,139101979811997),(1113,136901949448244),(1114,4686035998007666155582),(1115,123709488177287),(1116,125908511531209),(1117,2535563672762438451610998977085456),(1118,11843381704155617280053),(1119,563003285842878534),(1120,104465953792135),(1123,986376289861664908),(1131,7859141735599918260276),(1135,1148524020200898612),(1136,123709488275657),(1137,468418346611163144),(1138,123709756727497),(1139,1013427027905683604),(1140,140202632290356),(1141,14429986868),(1142,117110941655092),(1143,1139548157161881652),(1144,76472232805458601143574664),(1145,1035941177416278183),(1146,169332105977901),(1147,1842126185061433385),(1148,954848891298914397),(1150,1445725305884565583),(1158,140202162454580),(1163,12618144956902430924870),(1165,2576175538225075449395465035399212),(1167,1148519071996018838),(1169,1031425481348718644),(1171,1139532766214004893),(1173,15053034108739421585474),(1174,123709555400911),(1176,136349240836228),(1178,153948272066601),(1180,140204511166559),(1187,31133566511758590756855849),(1196,118210721669252),(1204,3837215526049129201672),(1211,8449437545957482864692),(1217,959351393092788276),(1222,1387247788820561973),(1227,314474552969101674194794111049),(1230,103065538357658600845492253),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,981897982156275784),(1237,2892057),(1238,12101532542244949114885),(1239,8449559153043764707381),(1240,123709957972125),(1241,101166076821556),(1242,1720444885033271358),(1243,1540282755446382614),(1244,1878069770868924493),(1245,1720444882952806462),(1246,3416421),(1247,51682885550102),(1248,423386198426435592),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3416445),(1253,563009333559525456),(1254,108211478896886720404004943),(1255,4612235513113774637133),(1256,37783433323421443952320585),(1257,4612140932571649646633),(1258,130857387319462),(1259,1121513416210751540),(1260,1265559329550417942),(1261,1148515222295814196),(1262,8191250689517230866567),(1263,1540282755446104086),(1264,138003206545556),(1265,1139540462594072724),(1266,17114833132),(1267,314474552969070140199497277476),(1268,3383679),(1269,139102919041076),(1270,20670210101),(1271,119858781192347),(1272,869292596161462324),(1273,1067469668241670228),(1274,13208364209916567396422),(1275,436900846203641897),(1276,977386677893398592),(1277,2892061),(1278,17114833084),(1279,140204712460328),(1280,136350247157824),(1281,414360306131902490),(1282,25569009712),(1283,238060912050217),(1284,887303695867617333),(1285,959376132037197876),(1287,210562987049040),(1288,959382182505259060),(1289,3449141),(1290,140204511576257),(1291,864795044049289269),(1292,140200081932438),(1293,15385052987366054633508),(1294,140200082030742),(1295,3416405),(1296,9335183005970116821044),(1297,139103590695108),(1298,436900847075991614),(1299,35738289086514),(1300,1148519071995133975),(1301,125906699231284),(1302,3449173),(1303,3394583760615424368652),(1304,1031448572971753524),(1305,1117016417277411485),(1306,76473265985269512959197236),(1307,7859020123015071555636),(1308,127008962633926),(1309,16980074548),(1310,999917878962102407),(1311,16979968052),(1312,21542379556),(1313,8449626707038175264821),(1314,972894631259349140),(1315,945882303675396962261567692846),(1316,16980418748),(1317,702644564997996597),(1318,959370087072161844),(1319,118761551192116),(1320,968384434159108228),(1321,12416524340),(1322,140203236565127),(1323,123709488275604),(1325,109957605916744),(1326,851272699623800885),(1327,102769025321356900939972684),(1328,3416373),(1329,16980222140),(1330,382851052867067940),(1331,3136315825087020679204),(1332,7674750865953166606471),(1333,31435797993682746101760036),(1334,436899747094724676),(1335,14094753694022032171055),(1336,92370050850869),(1337,140200685658164),(1338,210560839303216),(1339,1878069770600226845),(1340,3514709),(1341,23958298660),(1342,3383655),(1343,1720444883154198590),(1344,139104194699472),(1345,125909249400884),(1346,229253879201845),(1347,1144045712428294318),(1348,74961370768924083443900550),(1349,115465033918152339079282710),(1350,1279091020159754252),(1351,869295894495019144),(1352,3121461),(1353,968391031027638324),(1354,959382182840803380),(1355,1711437685778554909),(1356,936844940499099784),(1357,14227914836),(1358,139103590449340),(1359,572025878327337022),(1360,9408839379524223475862),(1361,37782916814591228576940105),(1362,2629929),(1363,1139537163924963430),(1364,1031448573777617060),(1366,972890232944361608),(1367,972894631259349128),(1368,2576128492271973256361502818246685),(1369,7121298999747529801885),(1370,16711852233),(1371,11953909040713455673348),(1372,65289853518007069492551733),(1373,229254952820777),(1374,3449175),(1375,229254349103157),(1376,1724930340168548422),(1377,436900847076057129),(1378,31435650392705809278091272),(1379,31435650401713008532832264),(1380,140204712845519),(1381,89464532510094128935411720),(1382,1441321209911746605),(1383,4516380041379105864276142906669658923491246124),(1384,77077507525141292794757254),(1385,3449129),(1386,125907236134964),(1387,69219046912734741281742988),(1388,7261734054629726982670368962789446),(1389,563017030140936284),(1390,563017030140919888),(1391,262473514794756239832910438404),(1394,12618144956902162448454),(1395,12581147876616525348872),(1398,139100905914525),(1399,13134545706772720951337),(1400,4686022487209388245054),(1401,1148544913673625776),(1402,972895731106521223),(1405,3121495),(1408,3579091739247999860806),(1409,18791079953),(1411,63473212966837899587181743815665393708),(1412,153936527171606),(1414,208915733127260),(1415,123708011643037),(1416,3407880),(1417,1860038328989663302),(1418,125909249663172),(1420,1071976571437711533),(1423,15973613741),(1425,16711950537),(1426,16711868629),(1429,176480005865580),(1430,12545173125541533229092),(1431,9408970011955728621740),(1433,454910297111863301),(1434,140203706269883),(1435,27917819966),(1436,88515182559248),(1437,972895731307806868),(1439,120411020517526),(1441,3448840),(1442,1031444175731146949),(1445,12953518237),(1446,37783433323425292444385353),(1450,563017029335293981),(1451,2040001),(1452,16711876801),(1453,4685909894469455093830),(1455,1040453574210543748),(1456,3579091736498750930966),(1457,13134568225872583925796),(1458,4362584086),(1459,1135037963283333292),(1460,139649050722388),(1463,3837283095438648590344),(1464,124826276812127629019258942),(1467,262474421489161483201370275844),(1469,17114554558),(1472,2629913),(1473,68725651447861),(1475,572025877857714205),(1476,15385147566807795408964),(1477,999917327729533082),(1478,14610298737421724516418),(1480,208915598639187),(1481,1878069770264944708),(1483,3837138962656104988680),(1484,139103590695076),(1486,2695176),(1487,216195324652584968),(1493,1878047778421514276),(1495,3481929),(1496,123709353951304),(1497,71333560125763489279221905),(1498,3800421139085892550697),(1502,53332488617992),(1506,3557064712),(1508,154487558414404),(1511,55528894308360),(1512,1040435979876483207),(1515,1031443076219117701),(1516,50583239802902),(1517,1148556458747240655),(1518,140203706245310),(1519,115758705980227952252215369),(1520,35738289045526),(1521,55530236583977),(1523,140204713033918),(1525,93091199274969922682601478),(1526,14295474323),(1527,113260906021007),(1529,175926222856209),(1530,32039670540121858879045636),(1531,563017029469773853),(1532,15973589168),(1534,10920940906132697063462),(1535,38387232159450403762200638),(1536,13208364209916567248966),(1538,1531292598621872157),(1540,118210252177586),(1541,125909249663177),(1542,1116971879203512361),(1543,1531292598487629853),(1544,136904298897592),(1546,196271215165548),(1547,1013430327178879174),(1548,118761685827731),(1549,423388948346871830),(1550,109960826789897),(1551,31435650401709160040374280),(1552,1013423728363749521),(1553,136904298799288),(1554,50583239688200),(1556,118209849475135),(1557,1013430327178879111),(1558,314470321470415540720478142508),(1559,130857387729071),(1560,3800443658184346378262),(1561,1589824000480419869),(1565,1013431976446255264),(1569,2089213),(1571,586846752337617685906125824068),(1572,1148524020201046182),(1577,140201692618897),(1578,140203236532443),(1580,140202162528413),(1581,1130533264211607716),(1583,14906410433264178700332),(1586,1040457422299799725),(1587,131403989008559),(1590,13208364209916567396390),(1591,127008962617545),(1592,1144037465621446861),(1594,8301827554674377588872),(1595,6936718953624775065733),(1596,13208332683068834390054),(1597,18790670343),(1599,1121512868937465940),(1600,1139536064413335652),(1602,116558702747783),(1603,12101519022650443767849),(1604,139101174472878),(1605,125907840344240),(1606,1720444885033402430),(1607,8818579599613415014568),(1609,140202632134828),(1611,114361021358189),(1613,1139540459775164573),(1618,1040457422299799716),(1619,12101951378110745747497),(1621,9408956488511255027847),(1623,139102919516317),(1625,118210453504178),(1628,1585336894333083677),(1629,1585336894333083733),(1630,2924897),(1632,4685909895568832315421),(1635,139105067131052),(1639,136354408882380),(1640,136353871995081),(1641,14906410433264178700329),(1642,34714633589413080599290772618992969846256446783492),(1643,62871559003799854209179781),(1644,1148524020469465248),(1646,1585335794821406800),(1647,12544348975607361216585),(1649,118211795820692),(1650,999893686014886030),(1651,208915598639163),(1652,4362412049),(1654,136353871487108),(1657,106115624304785),(1658,16980123805),(1659,16980123821),(1660,37480722203628425615786028),(1661,262470492148165809933201719312),(1662,136903425425472),(1663,463918595274350614),(1665,17114833118),(1666,1477236208014221353),(1667,10293760624173689438274),(1668,118761551274131),(1670,999917329072046230),(1671,123314344747336099095494722),(1672,40136536883241),(1674,18790817797),(1675,436900845800529928),(1677,108211847831768195333365839),(1679,4612172453921891459101),(1680,13134568226422474448964),(1682,8032705751221024315005589015511069),(1684,118210252128422),(1685,127005539819670),(1686,127007083077767),(1688,210015244607582),(1689,4685968442362645954608),(1690,436899746288902152),(1691,140203236507838),(1692,1071986467176579217),(1693,119996218165282677155053572),(1694,118211795779732),(1695,12101532530700077023273),(1696,112713432170669),(1698,1711436586065633325),(1699,175930383802427),(1700,12483698833),(1703,10920940922624901677063),(1706,1148555359436914878),(1707,1040449725718405270),(1708,136903492632640),(1709,10367538570177045381128),(1710,139103590424753),(1711,140203236311206),(1712,14094897809208564785231),(1714,1148557004878749853),(1715,8412580028876480487465),(1716,628945781760990156851004973196),(1717,127008023109777),(1718,1031443076219510932),(1719,140202632290461),(1720,269902968788186869195566759980),(1724,14905446628855839596585),(1725,15503999151),(1727,74961075566961964667256977),(1730,572024229194113086),(1731,136354073288905),(1732,153948272525353),(1733,15101190304),(1734,108202698242201285109817351),(1735,4362584072),(1736,53332622835720),(1737,9150287691929185067090),(1738,1072113504565287500310502473736),(1739,8707800064226833440901),(1740,9334989362732958195845),(1742,186923151433747),(1743,35738288988177),(1747,188022797295683),(1749,1148548762367148230),(1750,563017030878896190),(1751,122408425186410819356295234),(1752,119688342092277903713206338),(1753,1004420928631717972),(1754,136903627808916),(1755,3375112),(1756,12986944728738600443921),(1757,140202162454706),(1758,14647975850254233051154),(1759,1585335794821480533),(1760,1585335794821341201),(1761,1585335794821480477),(1762,12953534641),(1763,8523395679381877997718),(1764,123709756670109),(1768,972888033719361671),(1769,972891882211819653),(1770,76472860093848946206097584),(1772,563003286044205141),(1775,16711868617),(1776,8523427206229543993549),(1777,2941209),(1778,1720444885033402462),(1780,140203706155153),(1781,436900846270750761),(1782,436900845800726545),(1784,7564011834922329342097),(1785,17114833101),(1786,936844940499099788),(1789,6493974569610130817159),(1790,107599010100150317097787465),(1794,11274813480),(1795,69521425950599287018160275),(1796,175926222888977),(1797,127008761045158),(1798,1148538315999994054),(1799,631418941461494533986939224198),(1801,1076486768202145926),(1802,1585320401457192977),(1803,1035950524204638342),(1804,16980590821),(1806,122060220809414),(1808,1035942826683719814),(1811,569517707998579934010404946054),(1812,1139536614907257008),(1813,139102180974737),(1814,62870636653085369849487496),(1815,120410819035284),(1817,127007553093807),(1819,129757876101284),(1822,972895731307823254),(1825,1531279404817883209),(1826,12618036868861838041110),(1830,37480722203628425615786021),(1831,56826646987983072070380302455825514500),(1832,272378244514564324466885181462),(1835,136903627710648),(1836,180875837481028),(1837,1148539963119648940),(1838,869299194305118383),(1840,129757473218736),(1841,38387232159456451411697686),(1842,1540353673946374166),(1844,972895731307823239),(1845,1004389038701052044),(1846,1787969188669833225),(1847,2576128492272046993798201755557932),(1848,40136536825873),(1850,3557179414),(1851,118761551708293),(1852,50583239688214),(1853,1531277205324726301),(1854,62266690315162513912807568),(1855,140202632265903),(1856,123709958054089),(1857,972894630990553221),(1858,1013428127954239645),(1859,14315015698960621871108),(1861,1148544913740783817),(1862,8301967182757513920662),(1863,140202833731774),(1865,29058670654),(1867,8523409190731657060485),(1868,17114456254),(1869,72241213829253783685759111),(1871,58488567378209363114513462012817031212),(1872,13134550210372281212969),(1873,17114833071),(1875,972895731106570390),(1876,139103590383780),(1877,549493036112322610),(1878,16711950551),(1879,1013431976446263441),(1881,136904097587413),(1883,123709555318944),(1886,1139506373773656209),(1887,27985092675),(1889,140202162405542),(1891,153936527015953),(1892,968391031967555785),(1893,118211795853513),(1894,8191322758109539254407),(1896,1130525566757953671),(1897,1126026365982359730),(1898,140202833739936),(1899,1071983720075501775),(1900,118761551200403),(1901,139103590383803),(1906,16980123822),(1907,138000454697110),(1908,118209849376915),(1910,4685968444013859700798),(1911,140204712960188),(1913,7563957791726800871560),(1914,3800484180133484576809),(1915,140201692881072),(1917,120411020501188),(1920,125907236135081),(1921,17114833125),(1922,16979968157),(1923,175934679687233),(1926,468410098126192657),(1927,140199679279254),(1928,51682885410838),(1929,1121520016703504582),(1930,65289853509024612403519621),(1933,9408879935014238273736),(1934,16980574334),(1935,72241804197143180798927044),(1936,1531279404348096585),(1937,113812943798447),(1938,16711950549),(1941,17282053276058650089243089998583447592),(1942,1121514519010779269),(1943,262474421489152474352848510994),(1946,1878069770600489028),(1948,136352864796681),(1949,7674638256168252833927),(1952,563017030140936221),(1953,1121501865969254464),(1954,107598235323386772274618404),(1955,101166815166614),(1958,188022327394323),(1959,1139541561568633005),(1960,1540287703248609299),(1961,18790817809),(1962,139103724937380),(1964,8191250689517230932103),(1966,8449626715836416032917),(1967,123709555220625),(1968,14093884498193632993367),(1971,1031441426750709908),(1973,108202919607636519910301769),(1974,487301963811353673864738312059618219671556),(1975,1585320400853246025),(1976,123709958037705),(1977,127006345150599),(1978,12618036865013211799574),(1980,936861435589664925),(1981,123709957972128),(1982,1878069770264682532),(1983,846764701413228677),(1984,108211847827263496127111209),(1987,2576128491667288936085707345477676),(1988,20670013493),(1989,124808865546388),(1990,193520556818509),(1992,2515281262251981731506388558430236),(1993,20771337599841348607198328976205774877),(1995,8412679160296561352741),(1996,76775497444674020832575662),(1997,130855843766437),(2000,1585335794821341257),(2001,614085362469514625425823998102),(2002,123709555400864),(2003,122060287959187),(2005,1387164214124494889),(2007,17114456257),(2008,562997787881807901),(2009,127008962699471),(2012,1040455773166313607),(2013,119687567288493311217205314),(2015,1148555359906676908),(2016,262470492295739760873408970758),(2018,1022421581635739802),(2019,1076490618170753184),(2020,89464237222577361335427080),(2021,122113314269300151913152556),(2023,1144051208844984392),(2024,869295894830612630),(2025,954875284611965077),(2027,106115221553312),(2029,2150190453584401461496005454520324),(2030,572025878663118877),(2032,2576128492272046993798198600974340),(2034,140203706155199),(2036,1720480069539602523),(2037,14093884496543895789647),(2038,1878056575655551029),(2039,11073396744),(2040,12618144960200965808201),(2041,1585320400316342301),(2042,2150098845719447346883892655210500),(2043,89464348029149190027550728),(2044,107598235323386772274356229),(2047,841827035181132546334219354116),(2048,3407894),(2049,12101532530700077006889),(2051,1842020080779714564),(2052,1441221704109383721),(2053,123709554925713),(2055,14905541226988472623148),(2056,67102983902946036691419280),(2057,93091199117336788429250566),(2058,11807303351597028229165),(2059,1711436584052203597),(2062,153937466695687),(2063,17114833121),(2064,1012738319093439253098075930628),(2066,17114652897),(2070,1031441426415124628),(2071,115461750888651257893732446),(2072,119687567144357779625852969),(2075,25502392427),(2077,169331569106989),(2078,123709487816849),(2080,1139548160517324957),(2081,124807321796758),(2083,869295895099048086),(2084,169328347815977),(2086,7305658333200229924999),(2088,140203236565190),(2089,1148515773058433174),(2090,139103590449316),(2091,1031441426146369683),(2092,175926222889001),(2093,140204511649982),(2094,1265581320789745743),(2096,68916298890444174362026125),(2097,104465954029703),(2098,15101313169),(2100,140200082030758),(2101,1010191112170163810792387452994),(2102,1148541613527924911),(2104,1148519071593341078),(2105,17114579116),(2106,981897982156013608),(2108,106397868775004646683508752),(2109,59243416400319521383055493),(2110,1117024113858846924),(2111,8302034749398523125920),(2112,9372008965414174720174),(2113,140202431127709),(2114,13134550211474074664996),(2117,8449613206687674122437),(2119,95669055627419),(2121,104465551376519),(2123,1564844),(2124,572010484829167645),(2125,123709353959617),(2126,9371648620262064889941),(2129,124807321944230),(2130,136904633532480),(2131,31435650401713008532832297),(2132,127005137092758),(2135,1121519466880598216),(2136,572025878663102551),(2138,123155436830816),(2139,9335174014715659878487),(2140,123709957988512),(2141,8191138089630942077078),(2142,896317492863058052),(2143,16980418756),(2147,869299194305134752),(2148,923334141616988300),(2149,16644235396),(2150,468427692459982865),(2151,140204377366732),(2153,572025878663061589),(2154,3800421139085892329494),(2156,140202833543318),(2157,2576128491667288976621953020477446),(2158,1927609368179474524),(2159,123709957578897),(2161,1116985627528806532),(2165,125907840344228),(2166,1148554259522642124),(2168,886396504000112941366606348311),(2170,2535563671855448907461402672087084),(2176,140204712902813),(2185,136902083084340),(2192,1121520015763570833),(2193,1076464776895651990),(2195,1144051209650290760),(2196,16710983744),(2197,29058572324),(2203,140204712632477),(2209,136902083084328),(2210,139104932896936),(2211,102266125279367),(2220,1117022463114641508),(2225,9150598488138068525151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a947b382cb0dcd 0x191c82a85f90d3e 0x14dc1e2800f133e 0x24e42e1400f87e2) (w 0x42c442889a11016 0x2f12076c63d0dba 0x370410d41f58cee 0x35fc38f887d0bda)) (q (w 0x171c2848bed10a6 0x20142c5858706fa 0x10247be815f0f3a 0xdf2146c995125e) (w 0x3a164c377069e 0x2a442f642f19482 0x38241648d710d7a 0x2fb46bf887d05e2))) (q (q (w 0x162c2c687730f26 0x158c4ca892f0bc2 0x13ac4fc828d0ae6 0x14a44b5800f0812) (w 0xfc4299853712f2 0x1af42508d708593 0x1c7c40588530b8a 0x86610c85ed0f1a)) (q (w 0x1714178c21b06f9 0x1e34530880b0f3a 0x44ac407434f8582 0x8641a784a10b8a) (w 0x3e2c60588488433 0x35fa1a7c3c51ece 0x13846bf435781ee 0x86443e83571ece)))) (q (q (q (w 0xa342b185730592 0x25ac4ca892f0bc2 0x14cc29b89790a52 0xfc427589f9001e) (w 0x37047dd42198812 0x16c40587890b8a 0xb045e2878d00a6 0x24bc24e84cb10fa)) (q (w 0x14cc4bc8845132a 0xfc4294853712d6 0x1ecc007428d801e 0xb0438f81048593) (w 0x86444e85770ab2 0xb243ce837d04ea 0x27e40078995051a 0x14dc4bc84eb0812))) (q (q (w 0x802082c3f10a66 0x29748658377068e 0x2984373802b0f3a 0x17e4160869f1f16) (w 0x27e4082899f0c8e 0x14dc2758409078a 0x8060cb800f07e2 0x292c2ac90711341)) (q (w 0xe2c1c88155113a 0x137c7b3835305ea 0x65c29989791916 0xfc429b90bf133e) (w 0x6e41e28f01001e 0x5720dcc201053a 0x29a46c3817b026a 0x8641ad826e8433))))) (q (q (q (q (w 0x29c482b89311566 0x17e4353823b14ba 0x70c63283590c96 0x3c10083c50372) (w 0xbb210cc3f10a6e 0x86415b8a4b03d2 0x192c2fc86a706b2 0x70c7b3822118ca)) (q (w 0x3c1e28201135e 0x211469d42198372 0x15cc3f78b8d0e8e 0x26848588ae50ac6) (w 0x10cc1ed8e170d82 0x134423a84b30492 0x847b38f8b069e 0xc008802b037e))) (q (q (w 0x267c0dc88d90432 0xf140cb8201217e 0x14cc4bc8995125e 0xfc4294853712d6) (w 0x19fc534402b801e 0x19dc6c841b98df6 0x806534849d0996 0x1bec82986710849)) (q (w 0x15dc85889a106aa 0x39607b80e5113a 0x42c421982911341 0xadc0818577003e) (w 0x6e210cc96b113a 0xd4c10041b986aa 0x24c40dc89a10b1a 0x25ac072821901fa)))) (q (q (q (w 0xd5437d40e591b2 0x21f403185d51342 0x39424e84cb0cfe 0x14a44b5853312f2) (w 0x1a7c82a899f194a 0x3e2c300864b0d4e 0x3c1e2802b1552 0x3961f8853711b2)) (q (w 0x2d43f389a70929 0xcf418c85630ae6 0x236407289f901da 0x265449784eb0812) (w 0x14a44b5853312f2 0x267c652898f001e 0x1a7c1f8853720aa 0x2aa4300864b0c7a))) (q (q (w 0x401a072c3c50056 0x10f40918441002a 0x15cc05a87e7134e 0x3b419e83190ac6) (w 0x13ac20489f9020a 0x14cc4bc8995125e 0x263c007852912d6 0x14dc82a899f194a)) (q (w 0x192c31e869f07e2 0xf140158aa90c02 0x11b482b90e281db 0xd4c17a845905ca) (w 0x1a9c00783f10a6e 0x18043258aa91f16 0x39414e83c50056 0x1d0447b400f81da)))))) (q (q (q (q (q (w 0x3960e790128057 0x1c4c3a187671a9d 0x6416040ed91ee 0x663a68a610282) (w 0x4160f68fdb057d 0x233c0a0c03311b1 0x3c945aa88ca8373 0x323c35b88db05e6)) (q (w 0x1fac37f86fd0d46 0x27fc0a088cf0b52 0x41fa0e7c8d906da 0x1e5c1a641ed898e) (w 0x6f416942018d7e 0x9be59288d88433 0xcc4668537216d 0x5a4467826f11b2))) (q (q (w 0x5a435688d882d3 0x64e55a819282d3 0x3fe75680ff119d 0x134c4d28b231191) (w 0x3fc01988cd119e 0x232c55e88d9228a 0x19ac342426f82d2 0x1b5c87a863d1c12)) (q (w 0x197c46780590892 0x37941a480330cba 0x97c4da88d90d72 0x23544668555047e) (w 0xa360b488cb118a 0x216c14680ff11b1 0x9be137879f109e 0x40bc34a82bd066d)))) (q (q (q (w 0x451446c428d8dde 0x41d2137ce0504de 0x27942d885ab0ca6 0x23640198d030aaa) (w 0xa4613788dd02d2 0x1554164c5a11a05 0x3ab446c431982d2 0x2a121a7c291119e)) (q (w 0x22121aac9c90b96 0x1f9c50f8c0f0962 0x2c8c46483e10a1a 0xd3c46684d311b2) (w 0xa44467831911b6 0x5a4465826f11ba 0x23c07d816084df 0x9be13787c682c3))) (q (q (w 0x17ec1d381971659 0x30ac20142918bf2 0xd3e2978319982e 0x1f1207fd14501fd) (w 0x1a7c35086c51816 0x3fe07f88d886af 0x29e43d2885104ad 0x2214602857d02b2)) (q (w 0x5a4465823f11aa 0x2c8c46484b11186 0x2d5c46588cd0dd6 0x155446c8033119e) (w 0xd520acc16901fe 0x218c581873f14c2 0x7fc46490df00b2 0x5f4465823f0b0a))))) (q (q (q (q (w 0x155446c8033119e 0x9bc07f88cd02d2 0x7fc5fb888483ff 0x8fc0ac88dd0d72) (w 0x5a446580ff119a 0x14226834e81ff 0x8fc7d8805882b3 0x5a44658ead119a)) (q (w 0x1d641bb41ff910a 0x2afc2e1879d0b0a 0x230c0b488cb1866 0x115c52f42578e66) (w 0x11e42a3426f89ee 0x298c4148aec869f 0x23621aac4bd0c9a 0x168c74043c59bbe))) (q (q (w 0x3a8c6b2883a87e3 0x10b646c80330823 0x1ba2224cf6f0f69 0x114a22cc141066e) (w 0x234400288d30bb6 0x114e0b488cb01fe 0xcdc22c864f1055 0x5040b482d908a6)) (q (w 0x232407f88d10c46 0x236400288d3078a 0x50419b843a88a7 0x33e222cc19711b2) (w 0x207c68d8cbb1ede 0x232c4628fed100a 0x234431185db02d2 0x1446986d101fe)))) (q (q (q (w 0x1124279446d91ba 0x206453e8a791016 0x69423682171022 0x235422984590352) (w 0x5a446582d9118a 0x234431185db0282 0x234c1e288c901fe 0x50621688d9000a)) (q (w 0x26f48428fed08b1 0x234c31181410f72 0x232446588d9000a 0x23440b483c505b2) (w 0x188c3e3414181fe 0x6a646480ff11a2 0x168c0be89b10db5 0x233c29783c502b2))) (q (q (w 0xdf20a0c8d90282 0x131c18243c58186 0xd443f3442d8fba 0x1d7c412902086a3) (w 0x16442c989d10882 0x3d3425888dd0d72 0xf841a8850d1eea 0x231446a88c90352)) (q (w 0x234c2ed84d3047e 0x5a446588d9000a 0x3fc4688141119a 0x5042aa81b9085a) (w 0x73c46e414182d2 0x232c11f84d3170e 0x6e60a0888502d2 0x7fa0e7c727046d))))))) (q (q (q (q (q (q (w 0x95c33241ff8282 0x8d467c8cb911ba 0x205c40282171e8a 0x29b43ef8a1f0946) (w 0x15c436884ab1c86 0x6a40ff88cf0066 0x232c46288c905b2 0x23340a0888502d2)) (q (w 0x1446985db0372 0x23346ef80ff11a2 0x12e2019c8d90372 0x39144b540ff8b4e) (w 0x122c76b41419292 0x17c2bd87b482d3 0x29e40948e431e42 0x20643a38a7d0f7e))) (q (q (w 0x176c311881b1022 0x161483241a9875e 0x7fe326868a8373 0xca11ac5650ef1) (w 0x334a12bc6291f72 0x24c216ccd150e1e 0xd46019807300da 0x199a216c0fd0ead)) (q (w 0x11265c687d10f22 0x81608f81e30409 0x85a229ca2b0065 0x44c17642178c46) (w 0x23e43bf889e88b3 0x122e591893c88db 0xf5a24acabf1621 0x3c943568539228a)))) (q (q (q (w 0x28221ebc8a900b2 0x3bbc7548a9d114a 0x1745e244ab800a 0x258c7cb85f28963) (w 0x7ac00289650956 0x1dac6a782d88957 0xeea259c7a50e8e 0x15b45338c2d18da)) (q (w 0x9ec0f981ef0f5e 0xaa407184d70692 0xddc1be8cd31976 0x1a402a84b105b2) (w 0x29e43c28a7d178a 0x48c530879d1016 0x7be160878d0e8a 0x39ec17683a70849))) (q (q (w 0x2bb411588930566 0x7bc4b78c5317ce 0x132c085836f1c56 0x21c449e83ef0246) (w 0x18c034874514f2 0x259c1608bc50f1a 0x25840028965123a 0x12ac0f586ad07ae)) (q (w 0x7cc8a28f9683e7 0xca0f9c05903d6 0xe0c0f983bb9152 0x36e21c1c96b03e7) (w 0x85401943d78b1e 0xa7614e8032842b 0x223a0dbc1b70065 0x8fa1f7c93b0ae2))))) (q (q (q (q (w 0x38b4157442589de 0xca255ca9913b6 0x2a3c01942118422 0x137e2d9855c8973) (w 0x1374765855f07d9 0x9ec3bb44e187ea 0x40241bb837d0692 0x1fdc04b80d489df)) (q (w 0x2fc84b80851182 0x93a06ac4cd0152 0x3d40ad424f8536 0x2a40b645098262) (w 0x15566ef89308a8f 0x3b522acc67d0d09 0x2d5c498455d8306 0x16ae79289308abf))) (q (q (w 0x21ac29b80cb216d 0x1fc4222844b08a2 0x1144222886b0d5a 0x290c0c945378896) (w 0xe9443585371152 0x1114228844b073e 0x2c9449841938fe2 0x26a20c9c1930ffe)) (q (w 0x1fc422886910aaa 0x14de0c9844b088a 0x1144435874b0775 0x1f3c29b844b088a) (w 0xc0401945378326 0x288c29b87ca8603 0x14de3f8839f074a 0xcc0a18f131019)))) (q (q (q (w 0x1a441d183a10196 0x112c22287f108a2 0x14dc0c987cf047e 0x64e00682dc8197) (w 0x8fa16ec6cd0bc9 0x168c26f43a1980a 0x11160bc84be8747 0x8e2225d0d3047d)) (q (w 0x110c6f0423981fa 0x616262818488a3 0x3fa1afc35f1cb9 0x36fc11f40ff8302) (w 0x94e3148252897f 0x27c226fcdd9047d 0x13947034537855a 0x16c6316882c8aab))) (q (q (w 0x155a2e5c8e11ba9 0x18b46b840eb81d6 0x9762c5825c8aaf 0x39f22e9c0fd1cd5) (w 0x15bc45d45d586c6 0x17ce35c8a6e8bcb 0xca068c4cd01a1 0xa5401942938526)) (q (w 0x6c60d88032852b 0xca0d7c1af0065 0xbd401942f985f2 0xa7e14f803285eb) (w 0xca144c2890065 0x1b4019407380e6 0x1c6038803280db 0xca0dac1b50065)))))) (q (q (q (q (q (w 0x75c01945f594a6 0x7660ec803283af 0xca0edc1db0065 0x77c01941e183c2) (w 0x6ce0d9803283bf 0xca03bc0770065 0x7740194207840e 0x836106803283bb)) (q (w 0xca105c20b0065 0x83c01942138426 0x7a60f581e88067 0x70a0e3c1eb038d) (w 0x7ac0e441c383d6 0x7160f581c48393 0xa8a03fc1eb00fd 0x7ac03e420f83d6))) (q (q (w 0x7ae0f5830280fb 0x24c2151c62907f5 0xe7c51140cb8196 0x32e06587f1074a) (w 0x70a181c5b51a19 0xfee2fc85fd048e 0x20322fec1df0c39 0x24c406588a31d5a)) (q (w 0x181459287ce8c0b 0x17b401c8cd48c0b 0x68439082531f92 0xbd4175403980d2) (w 0x75c18e45ed83be 0x4741ac82eb0712 0x1814498461d85ea 0xe4617a83908c0b)))) (q (q (q (w 0x382462f462d853a 0x157e2af87d48ca7 0x11047ed863f0505 0x22fc4b481f104ba) (w 0x211407683e100d2 0x3b60d084b10c4a 0x1e7439f901d05b1 0x3b455a87cc83e3)) (q (w 0x20041dd83fb0f96 0xe7c3cc8395000a 0x157c30287ff074a 0x3b606585ab101a) (w 0xa0e1bb825517d5 0x342076c0ed1261 0x10e478f842f1c2e 0x203441c84c70a72))) (q (q (w 0x2d5c3ea88a31e1a 0x1d2c0d086250f9a 0xeec40083fb0f96 0x3b43e78931000a) (w 0xe941cf80cb0c0a 0x31d2065c93100b2 0x23c14f80d1830e 0xe560ef803281db)) (q (w 0xe7e14a81b30065 0x841038ee90195 0xfee17a84b8874b 0x3c3c1b684172021) (w 0x1cc06e4417823a 0x32a039c0910526 0x3674387409183ba 0x1494211851e885f))))) (q (q (q (q (w 0x33b430083c1199e 0x1cda211c6010792 0x4a41548035002a 0xcdc09182c1057a) (w 0x10e638f87470002 0x52400980010e6d 0x15c43a9814501c2 0x48c0948035113a)) (q (w 0x1cda21cc7470872 0x2afc39f8129006a 0x1a6c51744b981c2 0x5400b80130572) (w 0x28b450987048573 0xae425c81450e9e 0x12e655f873f0252 0x23fa28fd1291329))) (q (q (w 0x157e5ab89031bbe 0x16ae36283310dc9 0x171c2e2858f1a1d 0x199632f89f48c0b) (w 0x8aa335c2950429 0x1b7233bc2950512 0x2bd4544467f8ade 0x1a0e26e852909fe)) (q (w 0x13741e680fd0a05 0x3122348c95b0d0b 0x32a35ec1df05ea 0x1e006800b000e) (w 0x253a005c52f1259 0xf2c300400d8b46 0xa7434746bf8c92 0x111e22384508d9b)))) (q (q (q (w 0x2c0c43e829f0d1d 0x1304160878d0e8a 0x1afc3248197036e 0x111c4c786270db7) (w 0x1c1629a85331292 0x1b3626086490d99 0x3cea390c0a903d1 0x23b404f428b8516)) (q (w 0x431a399c0270386 0x6240ab814f1f8a 0x17fc7c58025013e 0x182a012c3530e66) (w 0x19742ec8b031bc6 0xa64122868b0bfe 0x21f42608473004a 0x252436683e10e0a))) (q (q (w 0x113c4b5898f0a66 0x9632485350796 0xadc176834303d1 0xa844438a4b071e) (w 0x21c2ff86a71f16 0x70c443409f8316 0x25c04c8353013e 0x62c261809308e6)) (q (w 0xf2c3668649004a 0x15ac4e68448804b 0x29f45d78149083e 0x1d0c4cf874d138a) (w 0x4a4531873f0e7a 0x26542dd84550596 0x27e03483e1125e 0x107c2b584790891)))))))) (q (q (q (q (q (q (q (w 0x27145d78149134a 0x1cfc39e87430e9a 0x267c0a7c3e10252 0x64428186e109a2) (w 0x16ec22a81c3013e 0x265438285e109d6 0x14cc4a48069125e 0xf2c227896b131e)) (q (w 0x11ec224409f8a6a 0x2ebc26c8f6b083e 0x1cf43a1814f14fa 0x1764370899f0252) (w 0x227404f85ff18b6 0x11cc04180970132 0x13ac2dd84550126 0x24bc4ca87050bc2))) (q (q (w 0x113c4b5898f07c2 0x14cc4a480690796 0x27e26180bb0a6a 0x7f40e8801b07d5) (w 0x2af45698f5117fa 0x1eec24c806907c2 0x27e324809e829f 0x9fc0a7879f17e5)) (q (w 0x13ac04f887d029f 0x263c49787050bc2 0x25241e5844f12d6 0x14d4012890f0a66) (w 0x14cc36d8948804b 0x9622380250a6a 0x27e0ee811f05d5 0xe420abc2a9057d)))) (q (q (q (w 0x4dc706419186b6 0x16d420b41379d06 0x181c3048ad8848b 0xb2e7138e3c857f) (w 0x2ab21c8c3d11675 0x39a406543eb8782 0x3cb42424417a17a 0xbe4359441f8202)) (q (w 0x111e53a86f085f3 0x7a2165c4dd0595 0x45c77482e704d2 0xd1c10e4269856a) (w 0xbac0eb822a889f 0x130e48f83650566 0x287450c82b50121 0x4cc8a380ca8123))) (q (q (w 0x140e0b881750262 0x84a2ffc1b71365 0x11942d8460783be 0x42d484b831088cb) (w 0x37ea304c1b5035e 0x8f410646b380da 0x198464646cd85ca 0x3f6c7b646618696)) (q (w 0x159c3698eab0552 0x29e45b184f10c82 0x1e2c3c68a7d102e 0xb041da83b70f0a) (w 0x176c31281a114d6 0x40721dac23f09a6 0xede08783e913b2 0x305432081a50bdd))))) (q (q (q (q (w 0x121c19741a58c82 0x3f4402481e8865f 0xa746e282990a92 0xd7e1ad838b06be) (w 0xc9c38081d70a6d 0x421420c8e4c864f 0xfea10bc5db042e 0x852038c07103ba)) (q (w 0x764020822b035e 0xfa65a28d3c83b3 0x39d220cc4890a49 0x76c70545378216) (w 0x2e6445788ac8a93 0xc3c34f86770bf2 0xc3e3238a491c32 0x17643438c470d19))) (q (q (w 0x19b42a482890c3e 0x83c345454983b6 0x70a30fc67d1e9e 0xa543474641805e) (w 0x6dc300468d8c96 0x1b6e58f8b2e8da7 0x257200fc01f00f5 0xf3c62d407b89f6)) (q (w 0x3dea0dfc657037e 0x12dc77b43cf8312 0x6260c4883089f7 0x1a0ecc1d90419) (w 0x13043084657896e 0x149c0c18fa48c23 0x1bc605787208307 0x3e920c5c18b1fad)))) (q (q (q (w 0x82472747058a4e 0x8264d2869b09b2 0x169e34e85a7000d 0x6ce32a81b30bf5) (w 0x90612082470429 0x1c8a2fdc1af0675 0x1c862fa81dd023e 0x17ee2fa83350bf5)) (q (w 0x1a847688e130a39 0x20ba28ec6fd0dfe 0x26620d6c1ad0eaa 0x6b43214733a06e) (w 0x190e5bd8006835b 0x2c4003474d9d1e 0x13ee27d80068e9f 0x138e36484e30d01))) (q (q (w 0x2b246578355000d 0x131c30a43558d86 0x3e242d8833c8c2b 0x1d561e4907a8d87) (w 0xdd2335c1af0cd5 0x15bc50f89c91722 0xb8c11e820a86eb 0x77c4ea8ec285c7)) (q (w 0x37cc37c80068eaf 0xa4c06e46f99592 0x84a149c179012a 0x41a20edc28903b6) (w 0x84e15685f503be 0x413235ec2ad0d79 0xff40f0806d0236 0x36ac33b8b1883c3)))))) (q (q (q (q (q (w 0x19a42d48b35107e 0x448c7df43fd98aa 0x7a23acc22106d6 0x9ac0f4475f815e) (w 0x2864354819a8ef3 0x66e6dd811d0d46 0x1dfe07d8c7705a5 0x2eca10cc2bb0431)) (q (w 0x195619b81bd0caa 0x1d560e080750ea9 0x1de23afc75f02d9 0x1140f44779808a) (w 0x118623085b08f23 0x19a482d86db15e5 0x127c0d545b1898e 0x1bf436480068357))) (q (q (w 0x118236dc5a11d1e 0x15bc33f8f3519ce 0x19c42df44619392 0x398233fceef0df2) (w 0x3dec27d46f98c96 0x61e14d81870b36 0x82227dcd970385 0x3b322cdc0690ba2)) (q (w 0x52c15b411b8236 0x32c04b86b28ba3 0x1492359c42d000e 0x1aca024c8f30092) (w 0x277420146b382f2 0x2409e47978c26 0x1014201813d82ee 0x3f414b44058c26)))) (q (q (q (w 0xe60ab8038852f 0x88c70e8c590809 0x147450a86c90d82 0xd6c37f866f1a6e) (w 0x1d640cd81e882af 0x36ec50c86a3009a 0x1361b6811d1c3a 0x27a0cdd09d12bd)) (q (w 0x1d3c06d409f86b2 0xa7c06dc1791de6 0x36c25d8006880b 0x1dca28ec29f1de6) (w 0x75c64446c18a8a 0x54486480068e9f 0x2bc379816d0b66 0x474576833906d2))) (q (q (w 0x33920a8ccaf02f2 0x12ec05880bf0b66 0x343a3acc179023a 0x1e662c7877389de) (w 0x1ebe2c484a30a1d 0x1c3d9c133092d 0xcc465788b1218e 0xa9c513433182f6)) (q (w 0x1ed600d8ade854f 0x1efe3d2871f1599 0x1f1602881790a39 0x1d1453087a30395) (w 0x1f1443e47c78e7e 0x1b7a3e2cb030252 0x181236fca611fda 0x2b343a88777093e))))) (q (q (q (q (w 0x1d1c53087a3101e 0x32bc3e2873f0e8a 0x181649789950692 0x1f2e1bb86df0f39) (w 0xd2c3e546058c0a 0xeec20889a10c0a 0xeec4a485610ada 0x127c32f8eec8f97)) (q (w 0x1a8c37347cd8b1e 0xb0481d87b48f9f 0x21f23daca61150a 0x9d43eac07901b6) (w 0x1ed43ce837d1c12 0x26542b685610ea2 0x1f766c38409125e 0x209c42f8d611a35))) (q (q (w 0xa4c85447eb901e 0x12840ef807910fa 0x203c3f585c5131e 0x37c06547f18b1e) (w 0x1c4408887ff83ba 0x1f3c80780351a52 0x10e43df81290246 0x19346cb87f10e8e)) (q (w 0x361c3ee847510d6 0xd241a5811d195e 0x24bc4ca8507068e 0xeec3e584111342) (w 0x1d443da8b368e23 0xa9e153856d0ac2 0xa9e153858f0439 0x10444d0892f132a)))) (q (q (q (w 0xeec3e587110812 0x4443a08c7a8fe3 0xddc5b282a90f3e 0x9e43ea4801944e) (w 0x294213ccd8704ea 0xe9c21983ed1b32 0x4445fa80df09e6 0x4a40288035059a)) (q (w 0x1e7c5308a1f0e82 0x9e41bd8be10f3a 0x26542838caf1b0e 0x26542b68d0f0e76) (w 0x32bc13c40df925e 0x37c2c786631a66 0x1f2c38887f101bf 0x4461dd84111342))) (q (q (w 0x287c4f489bb1e41 0x15b42b0860484f3 0x6ca166c4111342 0x191c3738c9b0d3e) (w 0x2eaa0d9caed130a 0x193c39f809d02e6 0x42a43e2886b052a 0x77c014811d195e)) (q (w 0x188c4c783af15da 0x44416682510366 0x1e4202887c813b 0x1ffc69440799b0e) (w 0x10e409187cf0e6e 0x203c029805b0e8e 0x1e425085c51b22 0x163c435864d1b2e))))))) (q (q (q (q (q (q (w 0x32bc6c387dd08ea 0x24bc28383470692 0x2744a484111342 0x26844978995054e) (w 0x37a088c09d0822 0x10444d081110696 0x200204ec09d1292 0x37e41b87cd1a0e)) (q (w 0x42204ec3bb0139 0x1f12084cd031be6 0x199433341118e8e 0x8b4854417387be) (w 0x26541bb900f023a 0x5cc153c98f03be 0x201c3d28a7d0f76 0x17143d6880f1006))) (q (q (w 0x163c24f87f50f86 0x24bc4ca8f910b06 0x29fc749885e82e7 0xa7c3ac86b2859b) (w 0x3ce468b440597da 0x101421cc94910fa 0x26842a2858909e7 0x21f2302c95b0212)) (q (w 0x25246578405219a 0x18140b9845f12b6 0x268409f86d11292 0x40520b9c09d0212) (w 0x197c1a5900f148e 0x203c38f87a50f9a 0x163c2e2880313d2 0x203c3d282a7093e)))) (q (q (q (w 0x1fcc3e185c50f06 0x3e442c1858f093e 0x1a22153c92f132a 0x21ac2928673090e) (w 0xa24657811d199e 0x188c4c281b30c8e 0x32bc435448789ba 0x121c4c781df0052)) (q (w 0x1a0c0b9894908aa 0x121a2c1c09d12b6 0x34a435387150886 0x191c0eb82cd068e) (w 0x268431189850366 0x151408486831292 0x95c34f9040859b 0x2fb485480cb0442))) (q (q (w 0x1a442288ced130a 0x77c014886b0c9a 0xa9c2a282cd131e 0x1a0c4a481730b06) (w 0x4fc36881091342 0xa61dd809d12b6 0xd1c2f181d71f31 0x26842ef87e5043a)) (q (w 0x19f450b86e4813b 0x5ce38a86890d3e 0x95e03681dd2099 0x2761b881730139) (w 0x2740ef844f1a51 0x24c12b80cb056a 0x10e432684c5053e 0x16b42d985170a32))))) (q (q (q (q (w 0x4244d08585199e 0x8ac0eb82ec813b 0x5dc11689ef062a 0x177c06f8347201e) (w 0x11344c7811d0a0e 0x265449784750ef6 0xa540c68ce482e7 0x191c3444257853e)) (q (w 0x100c710849102e6 0x5ce70e86131292 0x35c1a3818d0f2d 0xaac1ea846f01be) (w 0x252449785bb06e2 0x1b9a153c613131e 0xe7c36282dd0666 0x34f4153864707d2))) (q (q (w 0xadc08d81dd0086 0x184c12b81730006 0x387408e85bb0a0e 0x4244d084dd06e2) (w 0x32c15a8d288087 0x8742628093068e 0x1cd440040938872 0x5ce6d78db1201e)) (q (w 0x5cc10e83470e05 0x10c0ef90a9045a 0x2654283809d023a 0x4244d08371125e) (w 0x77c32680928087 0x3e9c1658585199e 0x13fc67682b70206 0x268426e80431cee)))) (q (q (q (w 0x138418340438212 0x14a47658e77199e 0x15944ad84dd0086 0xa444e85710aea) (w 0x177c07540298776 0x3a9c76588b9000e 0x292c15b81030596 0x4443e0404389ba)) (q (w 0x12a469e83a70836 0x52c0bc887d1e72 0x38741ed861302ea 0x420c2da836d023a) (w 0x22744a489a109ba 0x267c2b7857712b6 0x291443540938052 0x32ac4e181371512))) (q (q (w 0x1d5a04ec4dd0a52 0x268404e80930cd2 0x15dc44e856f12b6 0x13ca049c029133e) (w 0x37a04ec5850b5a 0x382420740eb868e 0x2ebc3d289e91012 0xe9c20d87c10f6e)) (q (w 0x37c1a4834b1a7a 0x5e443e8f390952 0x184c07581750296 0x47404e852507b6) (w 0x24bc4ca8507131e 0x2764a486b909ba 0x12742628f391b21 0x161466786510d1e)))))) (q (q (q (q (q (w 0xe540118d3c81bf 0x1e9c06580fd0362 0x474854829501be 0x137404e81df17da) (w 0x2bd45f680ca8047 0x8c294809d9d06 0x22742b185730126 0x15bc4ad84dd0aee)) (q (w 0x8e1dd8029133e 0x425c11582b305cd 0x1362da804c8053 0x24e7d9845110d5) (w 0xdc40f584dd0099 0x37e0348b42809b 0x334c804827b159d 0x1e7c4038d4706fa))) (q (q (w 0x265402689a101be 0x22743418949125e 0x29ec577404d92b6 0x40e4a080eb8342) (w 0x1e8c4c089250395 0x1cfc3a281a114c2 0x37ac0948bc5093e 0x2164583411180d2)) (q (w 0x18942ed8abb034a 0x250c4a689410d72 0x16b45a28111122a 0x5bc2c285b50b66) (w 0x178a088c0051d66 0x1bf470786a10092 0x141b6811d1d32 0x15bc4af8db30093)))) (q (q (q (w 0x4de2b985630222 0x1a409b8bcf0115 0x2a6c4ab89191276 0x15cc2b1804d0222) (w 0x446011856f0aee 0x192409bcf7909f5 0x4420b9c3c121d6 0x15dc2b9804d1bbe)) (q (w 0x422a026c0230ade 0x27dc7c841118b66 0x134275892f132a 0x24c38641a58046) (w 0x2274657894900d2 0x8c026899f131e 0xb62049c89d0d06 0x93a0e5c7a50e8e))) (q (q (w 0x7265768c9b0392 0x13140748df50222 0x5e421680970c9a 0x161421c85b3199e) (w 0x8c44e804d133e 0x134681899e849f 0x17444f48fe884af 0x33b4065873d0152)) (q (w 0xa9e07e80f70252 0xaae75e82210de5 0xa9c6f584a30349 0x22744cf84390556) (w 0x93c12b89a100d2 0x696011804d1292 0x3e4422f8b9d2005 0x6942c485bd0b1e))))) (q (q (q (q (w 0x189c12782571342 0x2654011894900d2 0x24c275804d125e 0x2612049c89d0d06) (w 0x2f145e781971eaa 0x355a0d2c94900d2 0x69467185291572 0x143a0d2c13f09ba)) (q (w 0x4243d189a10fd6 0x189c09487450e8e 0x24bc4ca894900d2 0x13f41d380ea849f) (w 0x93c0078529130a 0x15d42b281a5131e 0x267c01184dd0126 0x191c1484093809a))) (q (q (w 0x26145308a1f0bba 0x25246c4874b0e7e 0x365c6fa81c881d7 0x35ac435864d012e) (w 0x684786887d02f2 0x6966578d870bc2 0x26146378a39000d 0x3ac1f98caf034a)) (q (w 0x57409880ca834b 0x193404b84451b2e 0x132c657817910d6 0x93e0d0855a8393) (w 0x7240bc8153000d 0x54e6578d871ad6 0x18ac25087ab1719 0x21f4031824f1b22)))) (q (q (q (w 0x1024497899502a6 0x6964c781a501d6 0x1e7c3a081531269 0xd544d081a50f32) (w 0x15b42b0892f132a 0x263c0758571113a 0x1344cf809312b6 0x1e6414640eb8046)) (q (w 0x3e2482489a1185a 0x27a43d18f030c8e 0x1cf43a2898514c2 0x25246c4874b0e7e) (w 0x15b42b0892f132a 0x7220a9c571113a 0x6840f741a58eb2 0x24bc1aa89a10393))) (q (q (w 0x4dc87541ef932a 0x30b414641378782 0x27a45308f892092 0x343c277879b0f3a) (w 0x191c09b886b08ea 0x32bc6c381ef130a 0x15842b683551342 0x15c444e8995125e)) (q (w 0x24c4ad80eb02a6 0x4de011804d133e 0x15408280a504c1 0x30b46bc8751201e) (w 0x412468a81291ea6 0x29843a0872f1f12 0x1e6c3ce879f1a1e 0x4dc3cc858f1b5e))))))))) (q (q (q (q (q (q (q (q (w 0x8c0a983551342 0x1344cf892f132a 0x15c444e856d0ac2 0x156075809312b6) (w 0x1a7c5cc86410bf1 0x25fc049c6471c32 0x226478282210e96 0x250c5928a9b0ae2)) (q (w 0x13401189911bbe 0x1dca052c055000a 0x1d143a387a30fd6 0x2574274895e81d7) (w 0x2adc77a4105964a 0x345409482a900d2 0x353c27787b105b2 0x1d8c39f879d0342))) (q (q (w 0x141c3128abb106e 0x13402a80a5020a 0x341448a41058046 0x377c55d87b9020a) (w 0x5ba082c02300aa 0x25744c38eb30222 0xc3408e8ee6826f 0x2c944a989f31c32)) (q (w 0x13402a81371e0a 0x39dc0214105820a 0x1426e852b1b6a 0x1b1c2c0822a826f) (w 0x1fe470c8a170d3e 0x54e6ef813712a6 0x3c15b8a4b0595 0x13742958db51cee)))) (q (q (q (w 0x140a9895d130e 0x2f8c1f7415386e2 0x4140a98ddf026e 0x41602a804d0046) (w 0x1a409480eb1311 0x260449289410c4e 0x13a478282210126 0x3ac09441539bbe)) (q (w 0x1a075c62700d2 0x21fc028875907d6 0x1a0b7cf530252 0x1d4424e847502e6) (w 0x412480487990b8a 0x29843d1880f1f12 0x5bc39f87450e8e 0x252c1c9811d167e))) (q (q (w 0x24cc2b6856101d6 0x5be0a989871332 0x377c024c5b50091 0x54e0a9816f1346) (w 0x20dc3a589150391 0x141c6ef84e907a6 0x1ec6ef894a82df 0x13ac0a985e102de)) (q (w 0x226c44580ea80f7 0x377c0cd83ef0ae2 0x13ac03d846d09d2 0x13402a80a5020a) (w 0x55431c40238046 0x562026ca570e0a 0x1304182405591ca 0x14bc0058055000e))))) (q (q (q (q (w 0x8c592895100f7 0x24c3a58970814b 0x4165c08bf281d7 0x25c3248df50ab1) (w 0x42020a9c179098a 0x1bcc110829b0c96 0x5563ac81530746 0x566002800904d1)) (q (w 0x33a4439800502a9 0x24fc3a589710dd6 0x25f20aac6ad0a62 0x1ab429881550092) (w 0x2b341d881ac82ab 0x5541dd416f8f46 0x5ce40e837682ab 0x1ec01181550149))) (q (q (w 0x130400685cc80f7 0x141c0058055000e 0x3609b89510a5e 0x25c4370869f0b01) (w 0x24fc075874b0c9e 0x10a41dd80559bbe 0x1842052c8950afa 0x1b1c115867d1a92)) (q (w 0x298c3708a170c3e 0x2c003864d0982 0x2e1e184e9000a 0x8c0068ead0149) (w 0xc64435400d80f6 0x180c74284c1096e 0x25e44ad852711c2 0x2d7a03dc00d0046)))) (q (q (q (w 0x1ec4c785a31cee 0x25e44ad852709ba 0x1a03dc00d0046 0x168c0be89b12172) (w 0x261470c86c5014b 0xcfc29689490e96 0xc9433b88ae81d7 0x58c496886b14c6)) (q (w 0x2c0c81e887c826f 0x55436f873e82ab 0x3ac09b852d1292 0xdec5c08d8881d7) (w 0x8c0758978826f 0x1f2075c00d00f6 0x192c05480d1019e 0x1bcc05f829b012a))) (q (q (w 0x39c44c2887d099a 0x5f430a89490e96 0x1ec01189790b46 0x1b406540a9801a) (w 0x1bcc2aa829300e6 0x5f42d184cd0eb2 0x2a147f6816e80db 0x1cfc3a28a611392)) (q (w 0x21f479c8b03178a 0x185403680cf9292 0x2a4011897902fa 0x1ec075899f0d72) (w 0x11e42f2406d801a 0x1ee442c841b0dea 0xebc8ac40d1950a 0x1a2432e80d1074e)))))) (q (q (q (q (q (w 0x34a40ae83470496 0x32c1ed82b50262 0x2546e383a500a2 0x1bcc0ef829300e6) (w 0x168c4978995023a 0xa7c26680bb1292 0x1854067806d03c2 0x1ae4011897902fa)) (q (w 0x3403d80eb133e 0x26c4003406d8152 0x1684271817d0b4a 0x344bc806d1342) (w 0x21544ad406d8046 0x227401189790afa 0x1a039c00d00da 0x1ee3fe8163125a))) (q (q (w 0x168c03d8073133d 0x1ce006802312f2 0x1cfc581906510f9 0x25242be899f0dbe) (w 0x1cc293852d12b6 0x25e403685a3113a 0x2442006c00d0046 0xfda011c9050ade)) (q (w 0x3c1411083bb0126 0x241448085711112 0x16ac2d9800680db 0x15c427c40739162) (w 0x33e5f189528153 0x14ac04980730152 0x141c006855f0a62 0x1544a8407399ee)))) (q (q (q (w 0x1b4180807301a3 0x1ab4298852b001a 0x8e011890080e7 0x14ac03980eb96ae) (w 0x157a039c00d0d5a 0x2a402a40cf819e 0xc0404980cf19ea 0x34283806d19ee)) (q (w 0x1ab429880731d66 0x340398eb301d6 0x3467a890e80ab 0xcbc20c831e80db) (w 0x1b141e88b4512b2 0x191c6ae8e19131a 0x1cfc53084dd1492 0x3c4a480690252))) (q (q (w 0x2522039c00d121e 0xf1c02140a997c6 0x14a467184fd1cee 0x1b403989850152) (w 0x27a021c05509ba 0xa9429b406d85ea 0xd4c0eb82e505d6 0x3b9467b804305ea)) (q (w 0x10e0068055121e 0x256c2b88cf51139 0x15448789790086 0x5ac0b84043801a) (w 0x5ec08a8131109a 0x27e0bd861c80e7 0x2a624f8a0f1fd5 0x3a0c0398a510a45))))) (q (q (q (q (w 0x3ce460f40cf8a52 0x27a075c94910fa 0x34487809f853a 0x25e44cf8577113a) (w 0x1e9c08d8796822b 0xa5c0658e1d06b2 0x1cc0bd84dd001e 0x26f400880388237)) (q (w 0x1ee4065876b0e3e 0x34fc5b780470f82 0x47442783db02ea 0x18a406f8e1d06b2) (w 0x1374497899500d2 0x33b406740398342 0xe44a485291d06 0x5ec039811b130a))) (q (q (w 0x3448785850b7a 0x15dc44e856f12b6 0x11e7ac8e1c8073 0x5ec26280970515) (w 0x11c6678439019f 0x3c0bd84dd06b2 0x34f206fc29719da 0x32c07b80730222)) (q (w 0x21aa039c29701be 0x5d409a84930d0a 0xd6408e8e1d1716 0x11a06fc17b09ba) (w 0x37c67680cb06b2 0x15dc44e817b09ba 0x34487856f12b6 0xc4864807e808f)))) (q (q (q (w 0x14a418e832d038a 0x26c1e6823902ca 0x16b42d9817b01fa 0x37b476489488063) (w 0xc406580cf10fa 0x1cc26e8047199e 0x15dc44e81150072 0x10c4cf856f12b6)) (q (w 0x1544bc800d121e 0x256c2bb889d17da 0x25e4021899f0ade 0x61479c403180aa) (w 0x167c376403980a2 0xec42f840438b32 0x15f40c1895a808f 0xc4043899f113a))) (q (q (w 0x2e2a02ac00d121e 0xc5c25b886b026a 0x344878055079e 0x3ab401885a30062) (w 0x1dc10a400d8062 0x135c26a8f2e8063 0xbac3a7838a80ab 0xbd408e835900e7)) (q (w 0x1ce17a80728137 0x52204dc29d0135 0x128c254876f1d0e 0x2b742c4858f0ea6) (w 0x2a5c35c8fdd10a6 0x26842da8156819f 0x26540068949019e 0x6c41168031125e))))))) (q (q (q (q (q (q (w 0x75c065822b0022 0xbac35482b50566 0x47403683591966 0x26c4cf82f5053a) (w 0xba2018c89d12f2 0x3ce469a406d83ba 0xc204dc94910fa 0x287c7ff4031813e)) (q (w 0x39ba04fc80510c2 0x2b341bb85c31fe6 0x1d1c53087a3101e 0x280a067c73f0e8a) (w 0x17c39b82a901c2 0x33c0918129006a 0x3de2c28d0281bf 0x29dc407899f0b86))) (q (q (w 0x456006873f0e8e 0x5144cf87390bcd 0x1cdc2da80e11a06 0x17c497800d0a0e) (w 0x4540918129006a 0x3428380df1342 0x2274487892f132a 0x37e4a489790062)) (q (w 0x203c2e1834f0b8d 0x1d143a389c90f46 0x32bc20240e18e7e 0x16242c787fa8237) (w 0x2b741a583490f7e 0x1ae454f885315b6 0x26c08d899f161a 0x25244978995001a)))) (q (q (q (w 0x1bca08dc979121e 0x171c2c2849d0526 0x4a440280510b86 0x24bc070809b1096) (w 0x2684208899f001a 0x46e4bc890f0236 0x25c61283a701d1 0x1d6428e886b00a2)) (q (w 0x267c08e8b3f02f2 0x256c2a188a30136 0x37c4bc800d0236 0x1efc0c740df8062) (w 0x95401a82b90e3e 0xdf409181290fc6 0x1cfc23c826f06ee 0x2afc2e185c70f3a))) (q (q (w 0x34668895b1866 0xd6487892f132a 0x3a601a86831139 0x115c6d7821b1f95) (w 0x170c2e38cbb07ae 0x203c5668f8909ee 0x1d1c5308a1f0f46 0x3f2a08dc73f0e8a)) (q (w 0x30c3d287bf1b5e 0x170c2e387e3094e 0x16c39b809f01c6 0x46c091812900a6) (w 0x342838caf00f2 0x267c204892f132a 0x267c1aa89a11146 0x243c074895b1146))))) (q (q (q (q (w 0x25e406f8035113a 0x12e480040318062 0x4741c24035957e 0x267c067890f02fe) (w 0x1cfc08a8a771342 0x1a456181290b0a 0x265400689490136 0x33444bc8031125e)) (q (w 0x94c2ab409b913a 0x3e2436a8fa10ea2 0x27243b3880f2092 0x1cfc3a1874714c2) (w 0x2b0c09485890b1e 0x33ca04fc6b900d2 0x27c4d040c386b2 0x267c497899518b2))) (q (q (w 0xc404d894919ea 0x27204fc00d12f2 0x27c04ec52909ba 0x268204fc09b121e) (w 0x171c084849f0f5e 0x3843d1880f133e 0x2b0c09487450e8e 0x2654006894900d2)) (q (w 0x25e404f809d125e 0x1eba04dc09b0062 0x2b6c429849f0f4a 0x27635c8b0d15ba) (w 0x27e6c48abf0e7d 0x3449785070069 0x33e04d895b12f2 0x37e3ac8b3f000d)))) (q (q (q (w 0x38e1ac811d0661 0x25e407188a3133d 0x33c44e809b12b6 0x5440d240e3921e) (w 0x27c674887d01d3 0x38c451899f001a 0x26c4ad80cf113a 0x23c2018c03112f2)) (q (w 0x11a04dc0c302fe 0xbb2023c3b11cb2 0x184c70e86a90ef2 0x33e7ed81fa8187) (w 0x256a071c5a30de5 0x10c03d41099706 0xc418781158a4e 0x55e42a80308237))) (q (q (w 0x46c084c99f0212 0x188c690411b801a 0xe54393898f046e 0xa7c15481971cda) (w 0x19415e82c10292 0x205c0288f3900be 0x1f7c612871f0ea6 0x24bc72183af0fc6)) (q (w 0x55c4ad40659292 0x227408d898500ca 0x2f240aa4065801a 0x34026895b075e) (w 0x46c4c281090062 0x1364a4800d00ca 0x55c032c09f12b5 0x172a026c04d001a)))))) (q (q (q (q (q (w 0x14b40b188af07da 0xc41f8804c813f 0x1360be86148063 0x2a04133838d0cf9) (w 0x4262638e290bd2 0x223a08dc0c302e9 0x46a01ac915006a 0x2e043d7411b823a)) (q (w 0x135c1f28fe082ab 0x203c2788d3f0b82 0x1d0c3a38a1f175e 0x309409483a90e7e) (w 0x3632023c04700d2 0x29f427884270d2e 0x1cfc39e849f143e 0x309409480470816))) (q (q (w 0x2b9c27b404780d2 0x29f460084f082af 0x102c39f873d143e 0x34fa0aecc250252) (w 0x287c5d784f100aa 0x1a40ab873f0e86 0x156034812902ba 0x55e01883012285)) (q (w 0x5764bf874b12a9 0x25420b1cb570061 0xc20b2c9710e96 0x11c480416b964a) (w 0x242c47d800d02d6 0x244c47f81570c4e 0xc400281631212 0x11c7568904808f)))) (q (q (q (w 0xc4024803102c6 0x55e5c18428808f 0x24a44c9809d1321 0x2b0c0aa8128813b) (w 0x1a45de849f00d2 0x1cfc75f891882ab 0x58e034812902aa 0x1a40b1849512bd)) (q (w 0x141c59288370776 0x33a40a8886c82c7 0xd4451894b0ff2 0xeec28381631276) (w 0x3ab40684035964a 0x2c9401a895102ae 0x21201ac3bb1d5a 0x54c00340d18536))) (q (q (w 0x24643a5892482a3 0xeec01a863302aa 0xc4023816b001a 0x25040e4893a82a7) (w 0x54c48a89451286 0xc41dd8035000a 0x54e023816b001a 0x25344af874b1311)) (q (w 0xd40b5815302af 0x3401880470776 0x58e24a895282a7 0x2a0b7c33f1121) (w 0x58c3a5816f027e 0xdc403481650a5e 0x2a0b1c3bb006a 0x14bc1b884cd0dc6))))) (q (q (q (q (w 0x7f455d87628017 0x2c60e886d04fe 0x24fc4a081a10c4a 0xd400281631286) (w 0x22ac437400b8776 0x58e0b2852f1706 0x24fc436852f1155 0x214c3d28bf302c6)) (q (w 0x55c0058429161a 0xeec01a815302d6 0x2e023800d0062 0x364aa88a31321) (w 0x377c01880490015 0x3ce4090400b8062 0xb7c37881748063 0x25e40be81ec806b))) (q (q (w 0x3aba023c5850b1a 0x946b640498fee 0x54e05a81228243 0x58e7dd8e6d0879) (w 0x5ae39e869b0c6d 0x5be00589bf12d5 0x26847d78df310d5 0x1504420816f0b1a)) (q (w 0x2c4b5808712f2 0x1b043c9416f921e 0x144034834d0a3a 0x423a0c1c1251f12) (w 0x432c49884970156 0x12ec05880bf106a 0x3fac0c1887c830b 0xe1c70a8471136a)))) (q (q (q (w 0x2724401885d02f6 0x1fb444e87470e3e 0x3d043f787e7138a 0x2654497858d0282) (w 0x5bc4cf86b9121e 0x2c4b5898f07c2 0x12dc31a41419292 0x5ac21f41838886)) (q (w 0x25244b58f390062 0x5ac09240318016 0x62c17a8069087e 0x25244b580310542) (w 0x243c0a089790016 0x2702018c9a1131e 0x211c35541418b0a 0x41cc35b82990ca2))) (q (q (w 0x15dc07985850dfa 0x2524005896b07c2 0x3ebc051886b06c2 0x5ae260855c81e7) (w 0x22746b780390281 0x21ac0b5897901e6 0x267c0188faf0146 0x25ac4c783e102de)) (q (w 0xc60058949121e 0xe676389ab1c29 0xbd40ef90a30bf9 0x2a2c238820081e7) (w 0x27a44078f89070e 0x1d1c53089c9138a 0x1a4092873f0e7a 0x180c1ed83dd01e6)))))))) (q (q (q (q (q (q (w 0x181a079c58d0d72 0x494028806905ea 0x3cc28987ef0e8e 0x24bc01c887d0542) (w 0x267c4a4890f132a 0x25ac4d0858d007a 0x243c01883590016 0xe6018890f058e)) (q (w 0x177471b8fc70c31 0x14442c2898507b6 0x1a6c4ef81970342 0x2c4b582bd0582) (w 0x1cf44e2873f14c2 0xd643168069024a 0xc401c89791402 0x2682018c949121e))) (q (q (w 0x30c40e9898f058e 0x2c4b5823f0ade 0x27148b189b68073 0x28043168b090e7a) (w 0x256c1ac803912f2 0x2524487896b0062 0xa7403940318016 0x5ec18e83888073)) (q (w 0xa9479c842a80e7 0x26840c88a2902fe 0x1cc44e85772162 0xbac0eb8039133e) (w 0xd64085829d05ea 0x2c4b5890f0062 0x2ebc7dd859a81e7 0x1d0c3c48a61138a)))) (q (q (q (w 0x67c251873f0e7a 0xf845e288e30252 0x2654497862700d2 0x263c4a4800b12d6) (w 0x203c1c3859a824b 0x29844e489c5175e 0x1cfc39e87430e8e 0x49407941418c4e)) (q (w 0x25ac018810d021e 0x13b44c240f38016 0x2f1485881a11342 0x25ac01e899f0aee) (w 0x4964a480690016 0x34ac13986a7016d 0xe3c18e866d03ca 0x175205bc17b06b2))) (q (q (w 0xa846e28133092e 0x2dc0b5c17b06b2 0x3cc2f68125113a 0x2c01883590216) (w 0x29f40d340b7921e 0x1cf434c819f0332 0x1a4581842b178a 0x10d433e40f38c4e)) (q (w 0xa84679834317f2 0x21f461090650fee 0x21c4ca892f01e6 0x2c4b5898f07c2) (w 0xf3c7d141259292 0x29f4332820882df 0x206c408871f138a 0x68440a863d0bde))))) (q (q (q (q (w 0x3adc01289850bb6 0x1fdc4d084550982 0x60c0b785850b52 0x263c1f08627024a) (w 0x25244b58995125e 0x1afc3fb41258016 0x34ac4c280b902ea 0xa940cb81a11ee6)) (q (w 0x12ba05cc42b178a 0x26b43ae842107ba 0x2ebc38381d50766 0x18a4160878b0ece) (w 0x115401289850342 0x2ec8328f5f0fee 0x4943018d8b0172 0x25e4500862d00d2))) (q (q (w 0x42c4a4892f016e 0xc41ac810d021e 0x96487800b12d6 0x126435182f51451) (w 0x16142c38fc10dfa 0x27145d789a5134e 0x2d6c3ec87df1342 0x243c4ca856f020e)) (q (w 0x8fc269810d021e 0x2de005896b07c2 0x207c38f80e50c1d 0x17ac55f87e30d32) (w 0x8fc269857d0742 0x227427a816e8173 0x123431686270172 0xf8405b89791402)))) (q (q (q (w 0x25244ca892f131e 0xc41ac810f0216 0x14fc4ad890f12d6 0x8fa05bc00b004a) (w 0x15f403240bb9146 0x2c4b5895b047e 0x22740b5818880cb 0x35ec05d897900ca)) (q (w 0x17b43a589850bba 0xd64012895b016e 0x25ac4a480310216 0xfea012c90f0016) (w 0x432c018c1d700ee 0x243c1ac80391912 0x130c0b38c928073 0x3ebc5bd886b10ca))) (q (q (w 0xd0c2bb90b11342 0x18b41c58039133e 0xa741ac800b12d6 0x9444e890f05ea) (w 0x1cc01880ca8073 0xa741ac803917da 0x94487807105ea 0x1a3c64583d88063)) (q (w 0x2dec2038d8710d6 0x227484c89a11f5e 0x2c4ad835912d6 0x64458689a08073) (w 0x29e4428803902f6 0x14f411f856f020e 0xa74038803112b6 0x243c012800b12d6)))))) (q (q (w 0x1445e240318b76 0x267c60684cb0136 0x73c54640398342 0x1ce40318b631b7a) (w 0x2f1425888170e8a 0x2114160878b0f1a 0x24bc01c80658342 0x94487800b12d6)) (w 0x1cc031131e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(2,2040039),(3,14631420108),(5,1761333),(6,9298194957618987671605),(7,15369674953),(12,1878030183618002949),(14,7674764365205163180177),(15,900801848755167366),(17,9298167936027263213632),(18,136352864141365),(20,101166748106902),(21,1896240299089870889),(24,9150620941804842164264),(25,792724804889280552),(26,569519520464859544133446017065),(27,572025878461554750),(28,74961886773297808199295005),(29,114859759716414395868110913),(30,139103723774005),(33,1031448024693006549),(35,74961260034392254388625495),(36,9150598489237312077969),(37,109414159106183),(38,123709488177309),(42,272378849014390136827382669353),(44,2039860),(50,2535556246633507596799176966742045),(53,4612140935322240917521),(54,828760198038478888),(60,9150566955790159380496),(61,1139534415682797783),(62,900795251014271017),(63,109960827576361),(64,8449478081654073696308),(66,999893685813559441),(67,16980385985),(69,172884213733461342611802763350783052652585),(72,1148519070116642856),(73,1139536611349274665),(78,42208100602875657554710113780989698089),(79,1139534415212912816),(80,1148544912465666193),(81,2089179),(82,123709689618589),(83,1216014784571498502),(84,38387896242242555669504073),(85,8781505959783715446919),(86,4422080338314117699579800034803847),(90,5699666615676275420161756730236981),(92,144297005627726728850032801125157212233734),(95,7674624745370176069774),(97,569519521387264314457046769705),(101,9798992004),(102,4686035998007800373310),(103,3300654586388159899672982579552849538878341124),(104,999896434592628881),(105,1121521665769537620),(106,614086268352024420628267409543),(108,2695441),(109,8043717261627418091656),(111,7969961825923134308497),(112,10367633172710677823553),(113,1013428125202358417),(115,257520848090801436303577874449),(116,9335169512215611154577),(117,74960780162312020108755014),(118,8301741978034516303912),(119,15504023604),(120,69823436044574059931443332),(121,262474420861895618002814312465),(122,86321663205428),(123,17114832991),(124,117107988783156),(125,86321663090740),(127,15101190289),(128,117107988668468),(129,68916150879573695380496425),(130,154485746114577),(131,186923486994517),(132,9372085526059359592649),(136,1031446924644491461),(138,1139536614907371733),(141,69521425950593788385951785),(144,1031448024021835924),(155,9150485816223700746281),(156,76169411036720840517574803),(157,1585335794821365789),(158,549711270910478342657527627911),(160,3133424861849890146800422255752537301894733865),(161,1026874047126208553),(165,8191210138977971642510),(167,17282053281007387562837634959150489617),(168,76775276079247034248568977),(169,2535563674878206218888141754245142),(170,314468810091789099099482497065),(171,76775202215699644770852905),(172,1121514517064474665),(174,69521647297957990096085033),(175,4612122919274463797284),(176,6936696433976565342260),(177,1393940871747516498951741343574481128609194002),(178,68917036814194787297435689),(180,127008761323727),(181,106114751635606),(185,9194446910),(194,5030626903733235826676345607438481),(195,9408852909565431488657),(196,8301904132362797957277),(201,119860929085644),(202,15238051027666000945239),(212,883921228384465493431780130845),(213,1032474032877309665139051012102),(215,95118829191208),(217,9335169489672669528104),(218,90718635196456),(219,125905154768936),(220,15100682335),(221,828757449729155124),(222,125905692565556),(223,1130529414310109317),(224,125905155432500),(225,774709854475821097),(227,1026915284114505769),(229,1072094461326919099477649408006),(234,732949363142068955020605325318),(235,11745419304),(236,56221839806623085169639464),(237,1040432680737505320),(238,11208286248),(239,15503515688),(243,194072191664181),(244,1035923583015108649),(245,1116998273119723561),(248,1030004499991310746274620579858),(249,139104932773974),(250,1116971875982188580),(251,1121521665835827272),(255,1139541561568764080),(257,63145470000283397004500115044417675293),(258,118209446797447),(259,101715899654184),(261,6789194543930004275240),(262,828759099600830504),(263,7084346957107567919145),(264,828753601908244520),(265,140203235115048),(267,32705069114395361789558216706421112410616195743810),(268,8449410521610939695156),(270,572008834085142581),(271,4649056922773817245740),(274,17114808545),(276,10920940906132697063460),(277,12483674284),(279,68725181227020),(282,436899197473046557),(284,8043753310768690602117),(286,12819341489),(287,8322211925),(288,1067454278367510568),(289,69219341984059482428383380),(290,1148536114426151056),(292,127008761307337),(294,1265580220942393389),(300,1139533865390080096),(301,59485508650031222213458178638443257922),(302,3837359664329499680776),(303,1720444885033271343),(306,120411020501140),(311,102769025321356900939997262),(312,108313439338637),(316,1032566819040810269695499903038),(321,6491133676272995089276333822713862),(322,6308945939),(323,2515281262251981731508037960089628),(324,11879702568),(329,7674624743720103247912),(330,11879686184),(335,11879456808),(337,1416267478904474746426018383767448649891913736),(342,1466420),(343,1148513574035103796),(344,12013690932),(349,103915459944500),(351,7261734054629726982674217320636455),(353,626468995025186888999563993140),(354,103916265316404),(355,17114652865),(356,140204712927447),(359,9335083923479846879284),(360,828760198978109492),(361,846774597487591476),(362,846777896022474804),(363,982999348172499781776480477213),(364,6491064357977840128398478928920582),(368,986391683225854100),(369,57733181584610906826932264),(375,12953526324),(376,53171269989668312690467255199698788410),(377,16711622708),(378,12953526312),(379,8412679184485817327657),(380,16711876648),(381,631407757716949871962086228020),(382,1148554807130456116),(383,63473212974266446591045718230008610878),(385,1148536116775272598),(389,77078282130749906077515828),(392,104465953898548),(393,76471494534826902380118024),(397,123708011642932),(398,106115557081245),(400,103915527053364),(401,139100906020916),(403,106115556081704),(404,106115556941876),(405,139101174472756),(410,139100905906228),(411,139100905775156),(413,103366442385460),(414,229256563884085),(416,1010196854899879905402200621122),(418,1139528367697559616),(424,1116972981668618280),(427,76473819387596672383656086),(430,138552828133500),(431,1148544361770221752),(434,17114325164),(435,17114456236),(439,13960208573),(442,229256563794005),(447,76170850058410522416980125),(449,16980295766),(451,114860939934234693262360653),(454,123709488226505),(456,8449581681490282053765),(457,1135044009858662472),(460,1540300898059345987),(461,68725987065947),(464,186922815889437),(466,7932847639952155000872),(474,262474421894989857770447478825),(475,463918595878232071),(476,11953868503918762827780),(477,2039848),(478,6653432566578965862610439078215684),(482,1441196415341699081),(497,51682885574663),(504,15101255881),(508,30226540074116997601107997),(510,140203236532264),(511,1035945575865450695),(512,311992928832496105195600969769),(515,1035945575865442438),(518,16912449632),(521,139653077254228),(522,8449532134196792926344),(523,65289927318509558187573380),(527,1121514519010517044),(529,74962108710752326002483364),(530,1531277205459083332),(532,138555176222816),(535,122416283436329225825599492),(538,17114603665),(539,140204511453359),(541,136901815468084),(542,20771337624602265345176693797611282440),(544,15053020595190753755202),(546,923348435066822791),(547,4686022494354267422768),(548,29961965646353113882593929260879361990813391798288),(549,69825498636373),(553,125906698272808),(556,104465551376531),(560,126035128831256813606649900),(561,15827756825788771803165),(562,4021840619162602684460),(564,101165137297460),(565,1139529467276435661),(574,12101532538946816909380),(576,871612556682229075378531115037),(578,136900204724276),(581,1121520016635379784),(583,77078245336349749439611014),(586,50583239565320),(587,932349587209011350),(588,12101528030948740333609),(589,2576140869556192473976843096408108),(597,77076695566629534834950196),(598,32946918298147842523758608),(600,29139809894405),(601,71947041400352959583199549572197416978),(602,140200685781044),(607,1585320401457307733),(612,1148541614534762641),(615,136903559659584),(621,188022797295635),(623,53332622893141),(625,1148541614736203933),(627,127008761372807),(636,68916151118271621449981980),(640,1130522268021588116),(641,67102393526067036201074820),(644,846764701413171252),(645,106115221471367),(647,6490685541978368007296442444554281),(650,2891784),(653,17614319690372887953074616392818409476),(655,876608),(656,7896161295394677637173),(675,7010483408622471749767),(676,69821922911600524665585704),(677,1585320401255923739),(678,2555893126203498307718973206216712),(679,454914145604149256),(680,1139534415078727881),(681,124826092304153396034289690),(683,32946918338680239438708780),(714,262472306053458114634320543810),(715,14056905430107952029764),(723,1013432526202044576),(727,828760199582089268),(728,1148544913673625790),(731,1148548762098589886),(735,139100905914420),(740,572025879401078832),(745,8228207209916887302277),(747,7674683292164526555269),(751,15436906723),(755,235303877705781),(761,14094753694022233497647),(762,12415565864),(763,139102516387892),(765,139099831173160),(767,1031425479670136872),(772,8264970098069467463720),(774,3991983132392807325053001755908692344842821636),(779,1139516820946296884),(784,1135012671898640540),(790,106115624075304),(794,1117016416606322845),(795,15237474523479968129046),(797,13208364209366677250121),(801,140201558638782),(802,139104060399804),(809,14906410433264178700305),(810,76473007492139706985095220),(811,123709689569484),(812,136903493492920),(813,140203706269819),(816,14093884498193162969135),(818,108203546796935026236317766),(821,828757448319205416),(827,12483698728),(828,68725181423645),(829,101166815035444),(830,1144045712428351662),(831,1148557008570081332),(832,1126023616599310493),(838,125908041441320),(841,563003286044172317),(846,123709756735648),(856,4612235513111626752041),(858,1121513418626170952),(862,1148544911524921384),(863,125908377247908),(865,1032535084664253895887445934124),(870,6973698020061322969128),(871,136901949571124),(873,1062975419294580776),(877,1148541614467678398),(889,999917326320246929),(891,846777896961876020),(892,1031448023216292013),(896,106115557081140),(900,972894631594532916),(901,945824577910268267328631742508),(903,1823994134176776196),(905,1842008532686258180),(907,1013431976379195542),(908,1031448573777313925),(909,51682885672982),(910,139104865665236),(911,3547445),(912,118206560108584),(913,101166211055668),(914,74961665921339463051092116),(916,24483625863555102978187268),(917,118208037281844),(918,3318031),(920,3481873),(921,25503432811),(924,3514653),(928,3449113),(930,3514649),(931,3547417),(932,3318043),(934,140202833707198),(936,262470492037476332793191841836),(937,3547421),(938,69218419471201666581176372),(941,3252519),(943,4665424676533369262663500282511401),(946,8449568153646620778548),(947,3481897),(949,3547433),(950,435607954788804544792258213469948158820356),(951,14352044320389790793794),(952,1783483730447679532),(954,1819512527466643500),(955,1842030525603495980),(957,14942340130748496445506),(958,463922444504473607),(959,6936777500419930759220),(963,106115489890356),(964,1787965337157812228),(967,67103057689934427164221585),(968,1035923583015182377),(970,436900847075991600),(978,3547457),(985,7637807833260030664854),(986,8458027275215042306548526664294445),(990,23018520584),(991,238048629923885),(994,10331293693842240905256),(995,695754341933368757990963290165),(996,106115489988660),(1000,262472305868950137102397882384),(1001,1013428677307343008),(1005,1724948480633724969),(1008,117108525670452),(1010,137454121820307),(1012,14943123747737004294150),(1013,15938558894019246301263),(1014,3514711),(1019,136354543165644),(1029,3514721),(1033,9335092958719668560078),(1035,3481957),(1040,3449191),(1041,140202833797292),(1044,1148555359772344495),(1049,1031441426750152756),(1051,876630),(1053,17114521772),(1054,127005942448278),(1056,1139531116745236680),(1057,123709488177345),(1058,47832312872979),(1060,117112150016204),(1061,229256563753013),(1066,15101255893),(1067,762603103169222970812622249990),(1077,136354073264332),(1085,124807321944214),(1089,15238595941778422685775),(1094,69219305176157872622583941),(1105,68725986992181),(1107,1126004373065261213),(1111,139103322087600),(1113,136901949448244),(1114,4686035998007666155582),(1115,123709488177287),(1118,11843381704155617280053),(1119,563003285842878534),(1120,104465953792135),(1123,986376289861664908),(1131,7859141735599918260276),(1135,1148524020200898612),(1137,468418346611163144),(1139,1013427027905683604),(1140,140202632290356),(1141,14429986868),(1142,117110941655092),(1143,1139548157161881652),(1146,169332105977901),(1147,1842126185061433385),(1150,1445725305884565583),(1158,140202162454580),(1163,12618144956902430924870),(1165,2576175538225075449395465035399212),(1169,1031425481348718644),(1171,1139532766214004893),(1173,15053034108739421585474),(1176,136349240836228),(1178,153948272066601),(1187,31133566511758590756855849),(1211,8449437545957482864692),(1217,959351393092788276),(1227,314474552969101674194794111049),(1230,103065538357658600845492253),(1234,12618036868861838114889),(1235,12618036870511105556559),(1238,12101532542244949114885),(1240,123709957972125),(1242,1720444885033271358),(1243,1540282755446382614),(1244,1878069770868924493),(1246,3416421),(1248,423386198426435592),(1250,3383639),(1251,2810185),(1252,3416445),(1253,563009333559525456),(1254,108211478896886720404004943),(1255,4612235513113774637133),(1257,4612140932571649646633),(1258,130857387319462),(1259,1121513416210751540),(1264,138003206545556),(1265,1139540462594072724),(1267,314474552969070140199497277476),(1268,3383679),(1269,139102919041076),(1270,20670210101),(1277,2892061),(1278,17114833084),(1280,136350247157824),(1282,25569009712),(1283,238060912050217),(1285,959376132037197876),(1288,959382182505259060),(1293,15385052987366054633508),(1294,140200082030742),(1295,3416405),(1296,9335183005970116821044),(1298,436900847075991614),(1300,1148519071995133975),(1302,3449173),(1304,1031448572971753524),(1305,1117016417277411485),(1306,76473265985269512959197236),(1307,7859020123015071555636),(1309,16980074548),(1310,999917878962102407),(1311,16979968052),(1316,16980418748),(1318,959370087072161844),(1319,118761551192116),(1322,140203236565127),(1325,109957605916744),(1328,3416373),(1329,16980222140),(1330,382851052867067940),(1332,7674750865953166606471),(1337,140200685658164),(1339,1878069770600226845),(1340,3514709),(1342,3383655),(1344,139104194699472),(1345,125909249400884),(1347,1144045712428294318),(1350,1279091020159754252),(1353,968391031027638324),(1354,959382182840803380),(1356,936844940499099784),(1359,572025878327337022),(1360,9408839379524223475862),(1361,37782916814591228576940105),(1362,2629929),(1363,1139537163924963430),(1367,972894631259349128),(1368,2576128492271973256361502818246685),(1370,16711852233),(1373,229254952820777),(1374,3449175),(1376,1724930340168548422),(1377,436900847076057129),(1378,31435650392705809278091272),(1379,31435650401713008532832264),(1381,89464532510094128935411720),(1382,1441321209911746605),(1384,77077507525141292794757254),(1386,125907236134964),(1387,69219046912734741281742988),(1389,563017030140936284),(1390,563017030140919888),(1398,139100905914525),(1400,4686022487209388245054),(1401,1148544913673625776),(1405,3121495),(1408,3579091739247999860806),(1409,18791079953),(1412,153936527171606),(1414,208915733127260),(1415,123708011643037),(1417,1860038328989663302),(1418,125909249663172),(1425,16711950537),(1426,16711868629),(1429,176480005865580),(1433,454910297111863301),(1434,140203706269883),(1436,88515182559248),(1442,1031444175731146949),(1445,12953518237),(1446,37783433323425292444385353),(1451,2040001),(1452,16711876801),(1453,4685909894469455093830),(1456,3579091736498750930966),(1457,13134568225872583925796),(1459,1135037963283333292),(1460,139649050722388),(1463,3837283095438648590344),(1464,124826276812127629019258942),(1467,262474421489161483201370275844),(1469,17114554558),(1473,68725651447861),(1475,572025877857714205),(1476,15385147566807795408964),(1478,14610298737421724516418),(1481,1878069770264944708),(1483,3837138962656104988680),(1484,139103590695076),(1487,216195324652584968),(1495,3481929),(1496,123709353951304),(1497,71333560125763489279221905),(1498,3800421139085892550697),(1502,53332488617992),(1506,3557064712),(1511,55528894308360),(1512,1040435979876483207),(1515,1031443076219117701),(1516,50583239802902),(1517,1148556458747240655),(1518,140203706245310),(1519,115758705980227952252215369),(1521,55530236583977),(1525,93091199274969922682601478),(1526,14295474323),(1527,113260906021007),(1529,175926222856209),(1534,10920940906132697063462),(1535,38387232159450403762200638),(1540,118210252177586),(1541,125909249663177),(1544,136904298897592),(1548,118761685827731),(1549,423388948346871830),(1550,109960826789897),(1552,1013423728363749521),(1553,136904298799288),(1554,50583239688200),(1556,118209849475135),(1558,314470321470415540720478142508),(1559,130857387729071),(1565,1013431976446255264),(1569,2089213),(1572,1148524020201046182),(1578,140203236532443),(1581,1130533264211607716),(1587,131403989008559),(1592,1144037465621446861),(1596,13208332683068834390054),(1599,1121512868937465940),(1600,1139536064413335652),(1602,116558702747783),(1603,12101519022650443767849),(1605,125907840344240),(1611,114361021358189),(1613,1139540459775164573),(1619,12101951378110745747497),(1623,139102919516317),(1628,1585336894333083677),(1630,2924897),(1632,4685909895568832315421),(1635,139105067131052),(1639,136354408882380),(1641,14906410433264178700329),(1643,62871559003799854209179781),(1644,1148524020469465248),(1646,1585335794821406800),(1647,12544348975607361216585),(1651,208915598639163),(1652,4362412049),(1654,136353871487108),(1658,16980123805),(1661,262470492148165809933201719312),(1662,136903425425472),(1663,463918595274350614),(1668,118761551274131),(1672,40136536883241),(1674,18790817797),(1679,4612172453921891459101),(1682,8032705751221024315005589015511069),(1684,118210252128422),(1685,127005539819670),(1686,127007083077767),(1688,210015244607582),(1692,1071986467176579217),(1694,118211795779732),(1696,112713432170669),(1698,1711436586065633325),(1699,175930383802427),(1700,12483698833),(1706,1148555359436914878),(1708,136903492632640),(1709,10367538570177045381128),(1710,139103590424753),(1711,140203236311206),(1715,8412580028876480487465),(1716,628945781760990156851004973196),(1718,1031443076219510932),(1724,14905446628855839596585),(1727,74961075566961964667256977),(1730,572024229194113086),(1731,136354073288905),(1732,153948272525353),(1733,15101190304),(1735,4362584072),(1736,53332622835720),(1737,9150287691929185067090),(1738,1072113504565287500310502473736),(1743,35738288988177),(1747,188022797295683),(1750,563017030878896190),(1751,122408425186410819356295234),(1755,3375112),(1758,14647975850254233051154),(1760,1585335794821341201),(1761,1585335794821480477),(1762,12953534641),(1764,123709756670109),(1768,972888033719361671),(1769,972891882211819653),(1778,1720444885033402462),(1780,140203706155153),(1784,7564011834922329342097),(1785,17114833101),(1786,936844940499099788),(1790,107599010100150317097787465),(1804,16980590821),(1806,122060220809414),(1808,1035942826683719814),(1813,139102180974737),(1815,120410819035284),(1817,127007553093807),(1832,272378244514564324466885181462),(1835,136903627710648),(1837,1148539963119648940),(1840,129757473218736),(1841,38387232159456451411697686),(1842,1540353673946374166),(1846,1787969188669833225),(1848,40136536825873),(1852,50583239688214),(1855,140202632265903),(1861,1148544913740783817),(1862,8301967182757513920662),(1867,8523409190731657060485),(1868,17114456254),(1869,72241213829253783685759111),(1871,58488567378209363114513462012817031212),(1872,13134550210372281212969),(1878,16711950551),(1883,123709555318944),(1889,140202162405542),(1897,1126026365982359730),(1900,118761551200403),(1901,139103590383803),(1908,118209849376915),(1913,7563957791726800871560),(1917,120411020501188),(1921,17114833125),(1922,16979968157),(1923,175934679687233),(1926,468410098126192657),(1927,140199679279254),(1928,51682885410838),(1930,65289853509024612403519621),(1933,9408879935014238273736),(1934,16980574334),(1937,113812943798447),(1938,16711950549),(1941,17282053276058650089243089998583447592),(1948,136352864796681),(1952,563017030140936221),(1953,1121501865969254464),(1955,101166815166614),(1960,1540287703248609299),(1961,18790817809),(1962,139103724937380),(1966,8449626715836416032917),(1968,14093884498193632993367),(1973,108202919607636519910301769),(1976,123709958037705),(1977,127006345150599),(1980,936861435589664925),(1983,846764701413228677),(1984,108211847827263496127111209),(1987,2576128491667288936085707345477676),(1988,20670013493),(1989,124808865546388),(1990,193520556818509),(1992,2515281262251981731506388558430236),(1993,20771337599841348607198328976205774877),(1997,130855843766437),(2000,1585335794821341257),(2003,122060287959187),(2005,1387164214124494889),(2009,127008962699471),(2013,119687567288493311217205314),(2023,1144051208844984392),(2025,954875284611965077),(2034,140203706155199),(2039,11073396744),(2040,12618144960200965808201),(2041,1585320400316342301),(2042,2150098845719447346883892655210500),(2043,89464348029149190027550728),(2044,107598235323386772274356229),(2049,12101532530700077006889),(2051,1842020080779714564),(2052,1441221704109383721),(2053,123709554925713),(2055,14905541226988472623148),(2059,1711436584052203597),(2062,153937466695687),(2063,17114833121),(2064,1012738319093439253098075930628),(2066,17114652897),(2070,1031441426415124628),(2072,119687567144357779625852969),(2077,169331569106989),(2081,124807321796758),(2083,869295895099048086),(2084,169328347815977),(2088,140203236565190),(2092,175926222889001),(2094,1265581320789745743),(2096,68916298890444174362026125),(2097,104465954029703),(2098,15101313169),(2101,1010191112170163810792387452994),(2102,1148541613527924911),(2105,17114579116),(2108,106397868775004646683508752),(2110,1117024113858846924),(2111,8302034749398523125920),(2113,140202431127709),(2114,13134550211474074664996),(2121,104465551376519),(2123,1564844),(2125,123709353959617),(2130,136904633532480),(2131,31435650401713008532832297),(2132,127005137092758),(2135,1121519466880598216),(2136,572025878663102551),(2138,123155436830816),(2141,8191138089630942077078),(2149,16644235396),(2151,140204377366732),(2154,3800421139085892329494),(2156,140202833543318),(2157,2576128491667288976621953020477446),(2158,1927609368179474524),(2159,123709957578897),(2165,125907840344228),(2166,1148554259522642124),(2168,886396504000112941366606348311),(2170,2535563671855448907461402672087084),(2176,140204712902813),(2185,136902083084340),(2192,1121520015763570833),(2195,1144051209650290760),(2196,16710983744),(2203,140204712632477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197431e8d3910f9 0x1d147b08b631ea6 0x1e2c3c689e9102e 0x2c4b582c10f0a) (w 0x42c5cb40718342 0xa8443e806302d6 0x35fc0fa407384ea 0x1c44d08b7b1b0e)) (q (w 0x684312835900e6 0x267c5f6800f130a 0x261401c889d19ea 0x263c012890f001e) (w 0x152c22040398062 0x5242568467028a 0x15bc68f806511ee 0x3d4c50f88050ea6))) (q (q (w 0x1f8c38f90490e8e 0x1f644e289a7047e 0x30b2032c4d3020e 0x1ae47b08545070e) (w 0xc7466c89a10b72 0x5c40b68585015e 0x35fc8658131092e 0x5fc032889d19ae)) (q (w 0x3e2443e84cb0542 0x20144288f532092 0x29e43a3871f13d2 0x41c3f187d9143e) (w 0xc401c895b047e 0x10244ca892f131e 0x16ec4878359004a 0x432a018c00b12d6)))) (q (q (q (w 0xe60b581331efe 0x2d2c1bf838f1b8a 0x2274007817b06b2 0x268435c858d1e82) (w 0x25ac01e899f058e 0x243c01280310016 0x1c4451895a80e3 0x25ac018803d133e)) (q (w 0xa8449a40318016 0x1f8c31e87471cc2 0x21c4cf83a11a3e 0x1c6005896b09a6) (w 0x26146458f2310d5 0x26544978189076a 0xe2039c00b12d6 0x1cc01ccdc50702))) (q (q (w 0x1c444e8b0f1b92 0x256c1ac862d098e 0x38cc0c44073a136 0x1c444e8b0f0072) (w 0x426c4ad8073131e 0x25e450084c70c5a 0x243c01283590062 0x1a3c235907c804b)) (q (w 0x2692018c8410d0e 0x1cf453089c513da 0x403c5b840398e7e 0x349440788030f7e) (w 0xe409487e91cda 0x33fc086810f0b1a 0x944ca892f1e3a 0xe6005896b1292))))) (q (q (q (q (w 0x39b46e18fa11f75 0x2d453b8129100a 0x33fc0868039133e 0x25244b58995125e) (w 0x2e6201cc0250016 0xbac74d82072086 0xda40eb80b304e6 0x2f5c0d990cb0196)) (q (w 0x1c638e8d090bc2 0x37477990611df5 0x5e424e835101b6 0x188c2ed80eb1e56) (w 0xf844978071130a 0x1c74684896b1292 0x1b1c1b188a680e3 0x1c4144867715da))) (q (q (w 0x4402038c96b0b1a 0x1ce4d08df3219e 0x4a2038c99f00e2 0x3c44803805f016a) (w 0x42c405485730882 0x196a03bc6b90b1a 0x128c4358add0cde 0x16140b184550ae6)) (q (w 0x25244b58995125e 0x228c4ad90830016 0x26e01c889d004a 0x265449780b50f89) (w 0x2274005894912d6 0x268484180250072 0x228c4ad88bf00ee 0x24bc01c889d00e2)))) (q (q (q (w 0x944bc8541132a 0x2c4b5898f07c2 0x8b474f40719292 0x65408588032152) (w 0xd2c1a481df1e22 0x2654497858d006e 0x25ac01e899f1292 0x123a054c0250016)) (q (w 0x186c4ea804b0d3e 0x19a40ef836d1abe 0x1c400580a91342 0xa1c561407192f2) (w 0x3fc40e587ee8153 0x2704563810d0152 0xf8411f858d07c6 0x2a6034862704ba))) (q (q (w 0x1ca05bd13713f9 0x263c01c889d0152 0x2654497899f007a 0x2c4a4802512d6) (w 0x38201cc07112f2 0x1a45848b6f0b7a 0x2ec086809a8177 0x22c4d0862707c2)) (q (w 0x25ac4bc899517c6 0x1c401280390016 0x10f2045c92f1292 0x189c0458ac70946) (w 0x2654497898f07c2 0x1c4034800b12d6 0x944bc80391292 0x15dc07081288117)))))) (q (q (q (q (q (w 0x24c47cd87188137 0x5a46178bed0456 0x19a452a8f1b166a 0x17742c2858d1342) (w 0x256c5f189850116 0x26c44e896b1146 0x252403880690072 0x24bc012800b12f2)) (q (w 0x432c5e880ca81b7 0x2fb401b834717ae 0x39601288a312b6 0x3f4092c3d10a01) (w 0x29541b68931091e 0x2fb407289a120a2 0x26141b881eb01b6 0x1504451895b17c6))) (q (q (w 0xe404d889d0116 0x25e44a4807100d2 0xe649780250016 0x1d24387812f0031) (w 0x268480785910692 0x29843d1901f159a 0x43c086873f0e8a 0x24bc67f8b031b1e)) (q (w 0xf44c78949132a 0x419443e8f3912d6 0x9401c800b0b0a 0x249c4d88a328033) (w 0x2c38e8019113a 0x664cf85850072 0x29844e289ed0a19 0x1fda038c73f0e7a)))) (q (q (q (w 0x419454c867d03fe 0x60426680ff053e 0x2c0c094887d00a2 0xf8401c901f00e2) (w 0x25ac4cf803d131e 0x22e00c89490016 0x2c4b580710251 0x64045806900e3)) (q (w 0x267c01e898f07c2 0x66005894912d6 0x2c342f98acd1f25 0x27a44e485910b26) (w 0x3e243a287a30e7a 0x261201ec73f14c2 0x130432e868d0c76 0xdb44c7874d0dfe))) (q (q (w 0xf44d083fd20e6 0x2654497873d14fa 0x22742c280391292 0x9400c800b12d6) (w 0x179c39c81488117 0x16442c98b8d0afe 0xdb404c874c81b7 0x20c06d89a120e6)) (q (w 0x133414f8e6d01ba 0x21f408680510302 0x22c58181230252 0xe44a48995125e) (w 0x2c4b5889d0b0a 0x8cc3bb40838032 0x351c045c37d1256 0x1e8c58686d70cc2))))) (q (q (q (q (w 0x1cf43a289c913d2 0x3a3204cc6b90e7e 0x17cc04540dd86d2 0x1e8c58686d71a8e) (w 0x1cf43a289c913d2 0x1ae42c981290e7e 0x2c4b58995125e 0x1d32045c0250032)) (q (w 0x42ea072c36d1362 0x13341498a992196 0x22c0288f3901da 0x5f42c280e51342) (w 0x22a041c0390106 0x22e041894900d2 0x192c4c78ca718b5 0x41cc8128225175e))) (q (q (w 0x4a44c281970e86 0x2c4b58bcf178a 0x252404180690b0a 0x20e01c808b1342) (w 0x42a44d0822d0e15 0x1c40ef902507ba 0xaf44d28695131e 0x29844e289e913da)) (q (w 0x4a4085873f0e7a 0x2c4a4896b1e22 0x1c604180250072 0x1e8c5668beb08c9) (w 0x1d14530884b067a 0xd24045c1290e7e 0x24bc1f18d850696 0x20c35c8949132a)))) (q (q (q (w 0x2c4b580250032 0x4be2d480e481db 0x43620a2c3491fe9 0x2c4b58f110216) (w 0xdc403881eb0106 0xe407689a1004a 0x1b5c64b8de480e3 0x403c3df885310be)) (q (w 0x24bc1428d850e1e 0x17c02b8083132a 0x3ce414f8039099a 0x25ac4a4807100d2) (w 0x6401286b90016 0x15e2ce80848033 0x268403884351e71 0x1c7200cc0390032))) (q (q (w 0x22406d40399ee2 0x16c80387890882 0xf409485930b22 0x21f202fc10d021e) (w 0x14cc557805f0092 0x131c33c812312b6 0x267c01e812900a2 0x16142c689790072)) (q (w 0x227449789950032 0xf6005896b004a 0x17e01e80f71341 0x4ec1e2845d19f5) (w 0x1ce4405879d151a 0x15dc04d85e71096 0x256a038c5870b16 0x1cfc50f83a11ee2))))))) (q (q (q (q (q (q (w 0x64005896b0252 0x1b2416d86fc8107 0x91c120886b0066 0x1a347308d4117b6) (w 0xce83984c7052a 0xed44ad85330991 0x2bcc37c898f130a 0xcc031887d0536)) (q (w 0x24bc839808300a2 0x64005896b132a 0x267c03889790067 0x227401e89a100be) (w 0x2c4b58995125e 0x161400c8409004a 0x11c88089a0807b 0x16144b5899f0e3a))) (q (q (w 0x1cfc3da900e808f 0x299202fc1291b1e 0x48c8038015002e 0x1dec269805f0f8e) (w 0x565c185790882 0x131c0be907f12b6 0x16342c8859312f2 0x10244b58995125e)) (q (w 0x6401e80470b0a 0x1f1a00bc0250016 0x370202fc0e10ae6 0x1e247dd857303ce) (w 0x2a846a4408380b6 0x20c43e81791afe 0x48c085810f021a 0x24bc5f6805f0252)))) (q (q (q (w 0x162c2c38585132a 0x228c4ad90831b0e 0x5c4d08047004a 0x64005896b007a) (w 0xf42c280e4808f 0x11c4bc80171342 0x220c65c82f0802f 0x202c3ce85c51f1a)) (q (w 0x2fac3c2878d14c2 0x3c7410e834b0692 0x24bc38e800f130a 0x43c00c8409132a) (w 0x9444e80171e22 0x370a01ec00b12d6 0x267c023c57703ce 0xf644e8017007a))) (q (q (w 0xe601c85510fed 0x25e400c800b0e3a 0xec6f24083807a 0x1c7c4f4879d10a6) (w 0x26145f5878514c2 0xd2c33c895b001e 0x24bc4d086b9043a 0xf44bc84c7132a)) (q (w 0x43c041899f0032 0x9444e80171e22 0xca01dc00b12d6 0x25e444e803b0b52) (w 0x1e2019c083007a 0xb641e28f910a8a 0x17147c685c31106 0x1d14405879d0252))))) (q (q (q (q (w 0x2fac3c2878d14c2 0x3c4410e810f0696 0xcc09f8995125e 0x1c740078985047e) (w 0x267c01282850032 0x1cc00b800b12d6 0x18d201dc033133e 0xec4bc84c70aa2)) (q (w 0x64005899f0e3a 0x351424d403b8066 0x202c4298de51106 0x1e143c6871f13d2) (w 0xd2c1a489cf17d6 0x24bc4d080370d72 0x3c44087839b132a 0x2614005896b002e))) (q (q (w 0x94451895b001e 0x17a01ec0190076 0xe6c6c881290942 0x1e8c141837c80bf) (w 0x1ce39f874514c2 0x273c3cd8b771625 0x3e2434a869b0eda 0x1cc086839b057a)) (q (w 0x1712039cf11021e 0x2984405879d078a 0x1cc4c740838f1a 0x17c041903b00b6) (w 0x420c03c892f132a 0x2c4b58033007a 0x256c0078985002e 0x9400c803b1146)))) (q (q (q (w 0xa940ef8f0e80e7 0x17c04182bd00e6 0x644ca892f00f2 0x256c01e90830216) (w 0x5c78880331146 0x2c4b580250076 0xacc6a48d7e80bf 0x7ac6748a1d10fa)) (q (w 0xf48418d8700be 0x3c444ad810b17da 0xdc4005896b1146 0xec01980170032) (w 0x298447a403d804a 0x194c13e879d0b92 0x16c3c4870f0ee2 0x1e4149805680b7))) (q (q (w 0x20f202bc87d098e 0x1e240f48771045a 0x7ac02e82eb01aa 0x16c43e8a9900ae) (w 0x42c087808b00a2 0x26544978f11050a 0x25ac00c84c706e2 0x25e4019817d0016)) (q (w 0xd241a58347007a 0x9400b803b043a 0x4bc01940179342 0x5e00b803d12f2) (w 0x2b1a00ccac10ddd 0x12a4012c3e10c4e 0x27ec0a3403380ce 0x15dc3498b008077)))))) (q (q (q (q (q (w 0x9ec0d08460807b 0x1e540af880504aa 0x8fc2b784bf144a 0x16e03488e280af) (w 0x51202ec19f0961 0x17e5128795021e 0x32a033c1f312d9 0x128c56240738232)) (q (w 0x23dc83540798ae6 0x960348025117e 0x207c47b8f810881 0x133a041c73f100a) (w 0x2582045c0170016 0x344b940d58a42 0x24408980ca801b 0x2582048c0910232))) (q (q (w 0xeec00b40db9e4a 0x1b0c13b837c81cb 0x38453087a30ae6 0x4a40cc873f0e8a) (w 0x3860348be3178a 0x3a640038b452059 0x24f2076c0a306da 0x253c48e8ab501c2)) (q (w 0x5c033808b01ca 0x5c4a780db0016 0x16740a840db8016 0x21c4070d0df01fe) (w 0x1bac33c8e711126 0x19c04580d5000a 0x13ac00580e505ee 0xaf207bc01701b6)))) (q (q (q (w 0x6645308767019e 0x3c3402e873f0e86 0x1a4313827f1606 0x33c21a8870819f) (w 0x259c48e80f712de 0x354072800512ca 0x19c06d84eb0116 0x354245800b002e)) (q (w 0x2c03380db09d6 0x2d5c7a1408b802e 0xf8445f807681ab 0x24544a2815280ef) (w 0x169c61d800681b7 0x3de29a8eb70d3a 0x3fe6088659127d 0x3fc12c8c231275))) (q (q (w 0x2c5207fc23f0852 0x5a09fc007168a 0x14852414796ae 0x2ac40aa4149802e) (w 0x175c05580ca82ab 0x4d400384890ce6 0x2bc042816d18e2 0x39c43b8179051e)) (q (w 0x2fb44bf81a10c52 0x8841138093212e 0x2c7888f050216 0x22642c685bb0dd6) (w 0x24a44c5814902aa 0x5c002808b01ca 0x1c3c47e8cd28157 0x401c08680af8882))))) (q (q (q (q (w 0x15cc2b1805d1e22 0xf8c0558991013a 0x24a437580e50b1a 0x22c00b80051316) (w 0x3c944b9409d8292 0x27600b8005013a 0x274055cab51285 0x24a04ec017000a)) (q (w 0x39e32386e90672 0x12744338e2b0125 0x39431390a70066 0x359c0a3808b07c2) (w 0x22c072858d028e 0x197c0124033813a 0x244435c89970282 0xcc0a388fb1216))) (q (q (w 0xf8407286270b1a 0x2412012c09d0116 0x5c01281471e4a 0xce0aa80a8804b) (w 0xe5c1cc89c70931 0x18c45ef8d308153 0x1dc01941418c5e 0x189c2c680a90282)) (q (w 0x334c22b877a8067 0x1d145d787a30932 0x1a45b781270e86 0x164c2c883e10c4e) (w 0x1740a28d8e80ef 0x43c054c0691a22 0x9403b8145821a 0x1de04580e5013a)))) (q (q (q (w 0xf8c4e0810d0151 0x9403483e100ee 0x1de04580e5013a 0x1a1a054c0f712e1) (w 0xa6c32580951ad2 0x17cc42b41558442 0x1c7c19e885d1596 0x1f9c3f687a50ed6)) (q (w 0x3c94490415f8fde 0x3c944ba4163802e 0x94019816300ee 0x274045801701ca) (w 0x3c546e880ca804b 0x2ad447f40778996 0x5a600b802516ae 0xa14558805d00bd))) (q (q (w 0x223a02fc58d1e22 0x39455a894101ce 0x197c4f340e7802e 0x1dd45bb84410332) (w 0xd242b990070e1e 0x174086810f0696 0x36c01b90b10736 0x2ba06dc58d1296)) (q (w 0x4340878573200e 0x54c858839b00ba 0x2aec0f840af8b1a 0x9407381a1108a) (w 0x22c072816900be 0xf6c48b8cfa81cf 0x1fac03b85c51f1a 0x12cc43f87ef101e)))))))) (q (q (q (q (q (q (q (w 0x68431288451e1a 0x227c007898717da 0x2bc07380db0726 0x274072801700be) (w 0x5a4045858d004a 0x26f43128ea080ef 0xe6400787e7124a 0x2ad44a240db922a)) (q (w 0x22c07280db00ee 0x1de00b8025013a 0x13ac00b8ab514b5 0x1ad2012c077004a) (w 0xd1203bc1f7001e 0x8c5ad409d96b2 0xf8404e81471202 0x14ec04580170292))) (q (q (w 0x16ec00580250812 0xcc553800c8047 0x5c002800b0046 0x16ec01280e50116) (w 0x9422589008047 0xce00b8b570116 0x2574807822d0125 0x25544ab8919015e)) (q (w 0x15c0128017000a 0xcc04580e50b1a 0x1743878cd3117a 0x1df4142891912ae) (w 0x5c002805712aa 0x3942c68033004a 0xa3c78240938116 0x2d8c265863d0d1e)))) (q (q (q (w 0x12cc786881b10de 0x24c64081a10c4a 0x2bc448895d050a 0x255c49d891900be) (w 0x8c019805712aa 0x5c002800b0b1a 0x8e012808b01ca 0x30b422086311ed5)) (q (w 0x3e248248ff1139a 0x1cf453089c514fa 0x1a402d81290e7e 0xec438983e10c4e) (w 0x435408684d3076e 0x2ed41cb8bb50752 0x39400b814919fa 0x2412019c0250116))) (q (q (w 0x2d5c47f80579646 0xce01180170066 0xcc072814519fd 0x255c00289550116) (w 0x16e01280171232 0x57444c80e110ed 0x1bac00b8005001a 0x134c5c38001004a)) (q (w 0x16c11f803319d2 0x269202fc0e50116 0x134c11f90db02be 0x6e443c40938c4e) (w 0x24a04ec9750282 0xedc086809d072e 0x17c31390d5176a 0x1a402d84d319d2))))) (q (q (q (q (w 0xcc01180e50116 0x17e63f893a80b7 0x16c0118025002e 0x27629c900a8127) (w 0x344a1889910ee 0x16c0128017000a 0x33a42698b870002 0x22c049823f0066)) (q (w 0xf9c00c400181ca 0x52006c5930cbe 0x345c1856700b6 0x8fc35c80330002) (w 0x6045809309a6 0x25d444d809d10f1 0x2ce48904015928a 0x448a892110d2))) (q (q (w 0x5c5c38ce9002a 0x134c02d802301ca 0xcc0458093047e 0x1dbc26c90208003) (w 0x3d441de87a90f62 0x128c24f89c5175e 0x4a4471873d0e86 0x189c0348be300ba)) (q (w 0x3940a4801587c2 0x2b5c00340198116 0x5c89480188047 0x5c5ab88fa8033) (w 0x9400c8d58804b 0x5c06a801719fa 0x244c09790ae8033 0xedc05c8b571112)))) (q (q (q (w 0x524894862707c2 0x5c0058409004a 0x134c275800101ca 0x10ca012c0190116) (w 0xa6c20381c300ea 0x322c22290eb0782 0xdb474c80a3000e 0x5c07280050016)) (q (w 0x3fe430640338996 0x241c31285db1f56 0x132c6f480330cba 0x205c7a9904910ce) (w 0x1f7c3a3871f14fa 0x41c44487e30fb2 0x147c00c80e500ca 0x448988ff11f6))) (q (q (w 0x140128b571212 0x23fc02b808b002e 0x6600b802516ae 0x28c0038fef0d7d) (w 0x44c9836d1d32 0x1a400b800512fe 0x144aa8bcf01ca 0x960728069002e)) (q (w 0x15e03480bb1381 0x394000899b0029 0x260202dc08b004a 0x26c00a89991e06) (w 0x39401280690032 0x227a00ac05b0116 0x12747bc40659e06 0x1afc07e88e30386)))))) (q (q (q (q (q (w 0x3a645a2800701da 0x1a4032836d0146 0x2dc44b406581ca 0x1102032c065130e) (w 0x1ee403c89c90e66 0x97480387b1077a 0x1b4445f805700ba 0x54032405780d2)) (q (w 0x9431383e100ae 0x16c04580e50032 0x102400b800b215e 0x560728be30b76) (w 0x183c0858585057d 0x29f45848da70c16 0x1f043db8747138a 0xe7449b849906da))) (q (q (w 0x189c1f08015072e 0x4072808b004a 0x15e0978898802b 0x16e4af8f2512f9) (w 0x182c0858d95104d 0x65c2c2865d1ca2 0x176435f86fd0df6 0x4fc003869f0d4e)) (q (w 0x1961b680a31d32 0x2a40c080f310e9 0x189c032898112e2 0x941f0800100b6) (w 0x5404580e500d2 0x3cc4374065802e 0x941f080e5086a 0x255c000805b0116)))) (q (q (q (w 0x540328951002e 0x960728069179e 0x5401281631231 0x962be8494802b) (w 0x144c9805712e5 0x944518001002e 0x1a400a808b047e 0x30840a8405781ca)) (q (w 0x13340aa8dc9212e 0x2284067817d1102 0x144cd815712fa 0x13ac2048001002e) (w 0x42c00c823f1146 0x22c5da839721aa 0x1a7c112405b81ca 0x1ab458a853b00cb))) (q (q (w 0x28c1b68e99000e 0x59409784f88127 0x39400b800b0126 0x8fc45184eb0812) (w 0x2ed41d3805b0116 0x5411f802500ae 0x56072808b00d2 0x15e00280ab12a9)) (q (w 0x400a8fcf12bd 0x1c4023405b802e 0x1c648a8945008f 0x40a049c5870735) (w 0x131404b83b90046 0x2d447b8c1d0f62 0x174038888f087a 0x1c22a8df31296))))) (q (q (q (q (w 0x22c1b680a31d32 0x251400c805701ca 0x5c02d8ab5122a 0x310c02d4023802a) (w 0x1a7c414820e80bb 0x43ac60586490476 0xdc407280331916 0x3a6400384bd0032)) (q (w 0x20a019c0a306da 0x115401989531576 0xdb40518e99000e 0x24ec00b805b00ae) (w 0xd7402388910126 0x255c48c800b00ba 0x22c0728019002a 0x30745e7400b8046))) (q (q (w 0x2ad407280f70302 0x1dc55a893f002e 0x17c0058017002a 0x2e00a80170016) (w 0x400b912712f9 0x22c11f88a3002a 0x307401240018016 0x24fc097888f086a)) (q (w 0x8fc451801501ca 0x56000800b0116 0x8ec0e1802708e5 0x192464590eb0782) (w 0x25d449083b512e2 0x5425e8b2312e6 0xdb40518e99000e 0x8fc45180e5000a)))) (q (q (q (w 0x5c000800b0116 0x2e76c80ca8003 0x29200ac1d705c9 0x149c03d4017995e) (w 0x8e26086568033 0x46a012cd8b000d 0x139c06540338b46 0x15e7d98812808f)) (q (w 0x16e74586750b6d 0xd0202ed0971a51 0x136c096405f8ae6 0x161c26c86bb0aa6) (w 0x1a040034071938a 0x239c3e989e11092 0x4343c440778a66 0x1de0be807680f7))) (q (q (w 0x8aa041c2b508b1 0x12ec05f90970f66 0x37c4003408b8162 0x151c065409b85c2) (w 0x231c04a808f212e 0x90a047cbed026a 0x16e45a280851f16 0xcdc3734085811e)) (q (w 0x3e4065408f8002 0x17d439085ff0eca 0xb4a04ac001055a 0x1f8419b87090d52) (w 0xb0c7aa409d8002 0x15e000864700ae 0x98c13880d70319 0x32c03e81e90e56))))))) (q (q (q (q (q (q (w 0x46c061804b1c42 0x13741e881111c3a 0xab402e9097023a 0x2c944cf407d8002) (w 0x2a60808390814b 0x1f2055c11512f1 0x2be3f08a930432 0x3c05280570b76)) (q (w 0x2c600082ad012a 0x1fac65c8ff30a1d 0x1d143a387a3101e 0x2e609480b58c4e) (w 0x26844c780b1113a 0x2654052867f00ae 0x243c04a8069125e 0x2ac000800f1292))) (q (q (w 0x292202bcb25014a 0x15c05280010656 0xa240ec893080af 0x1d942df832301f2) (w 0xab42fa84530bfe 0x2564cf8001036e 0x265416b82351719 0x278a052c58d125e)) (q (w 0x3492055c0010fc2 0x26542c682d70a2a 0x3c74058c069125e 0x252432380ab113a) (w 0x3c2dd8541001e 0x243c4cf805712d6 0x19cc5404095812a 0x1b1451a8b45096e)))) (q (q (q (w 0x191c70c8a3f0d42 0x44cf809512f2 0x191c6ae8030812b 0x2540438541001e) (w 0x16402b899f001e 0xc8c76d40318002 0x402c40578002 0x2ee000831a812b)) (q (w 0xb4205fc001146d 0x2a2061c2b101f2 0x406140a98002 0x10e02187168187) (w 0x834108823d1181 0x33e00081dd0bea 0x2a408b811f0195 0x424a021c5270086))) (q (q (w 0x2a600082ad03c6 0xffc04d807f009d 0x8ac06e81e30166 0x5f43f0815b0266) (w 0xc6a027c0010232 0x24c203fc00105de 0x114c0618765019e 0x415681b70bea)) (q (w 0x1f603e8d3c8137 0x26c15680af1139 0x3c02180ef06e2 0x24bc4ca80b90002) (w 0x263c4a4809b00d2 0x10c4bc800f01de 0x1f2057c00112d6 0x12c50581e90442))))) (q (q (q (q (w 0x4741b68ec30606 0x10c15680ef001e 0x26c05789a10002 0x33b2021c37112d6) (w 0xbbc04090470eca 0xab44b58043121e 0xa3c0c240438002 0x2fc04290970116)) (q (w 0x42c0bc87e10432 0x2704075865d113a 0x1bac2c689970162 0x16ec2838627055a) (w 0x3bc4c783e10062 0x252404d80690086 0x24c203ec001001e 0x21ac0548437024a))) (q (q (w 0x35b41328bed055e 0xdb415687e10432 0x155c36e40858002 0x23dc39f824d1392) (w 0x2684042889d0aee 0x16ec2a085e100fa 0x1e445f84410a0e 0x9744ca892f07c2)) (q (w 0x3bc4c786270062 0x2524021809b00d2 0x24c203cc001001e 0x2fb4156804f0efe) (w 0x20ca027c00102fa 0x5f474685031092 0x1f600087e10242 0x284439e84d10c6d)))) (q (q (q (w 0x42c865812707a2 0x1fdc027832100fa 0x1f8410c8121212e 0x1a4077898f055a) (w 0x10c28389490136 0x403c8979001e 0x1f6313814e809f 0x1f444e4857f202d)) (q (w 0x2dbc39f85930b22 0x1262042c1271382 0x3fc44e68449075a 0x271453e8baf0e1e) (w 0x1cf43a183491af2 0x4a46c78d1111c6 0x1f4042810d021e 0x13ac2f0804f113a))) (q (q (w 0x1a449789950062 0x10c1f0809b0c4e 0x3bc4c7800f1292 0x1d32027c00100f2) (w 0x8941b68c5b0796 0x16a483981bd0c96 0x1e44bc804f1342 0x1634561404f8002)) (q (w 0x1fc4bc40798aee 0x10c04d803100f2 0x23b444e800f1292 0x3e000804f121e) (w 0x3c4d090cb0969 0x13c48782ef0eca 0x1072007c001055a 0x1d8403081f90036)))))) (q (q (q (q (q (w 0x164007401b8f6e 0xdd4402400f8002 0x80a021cdc30063 0x1f8c53c87a510a2) (w 0xc411f8093020e 0xc611f80430b16 0x12aa021c7810501 0x108a027c00102f2)) (q (w 0x191c5cc80598d4a 0x29e422d90dc80c3 0x1e67a9826f19f6 0x2a0c1b283670c85) (w 0x2eca03ec0011816 0x6ac39f40858c96 0x1d52045c129177a 0x8fc033409b8002))) (q (q (w 0x1bc03a80ca80cf 0x1d600082ba80df 0x6ea057c00105a1 0x418840b18002) (w 0x2e600082ee8167 0xb5205fc00105a5 0x43f040c38002 0x35e00080f881ab)) (q (w 0xab206dc0010201 0x40de40dd8002 0x39600081c081c3 0xcaa073c0010589) (w 0x419b40eb8002 0x3ce000833481db 0x10ea07bc0010675 0x436740f98002)))) (q (q (q (w 0x406000846881fb 0x1212081c0010641 0x438041118002 0x47e00084b4822b) (w 0x16fa090c0010b5d 0x433d41258002 0x4ce00088ea825b 0xc2a09ac0010e55)) (q (w 0x43c3413f8002 0x51600087c88283 0x23a20a3c00111dd 0x40a141498002) (w 0x53e00088d68287 0x237a0a8c0011165 0x437b41538002 0x55e000890c82ab))) (q (q (w 0x25da0adc0011245 0x44c1415d8002 0x58e00089d682bf 0x17da0b2c00113d5) (w 0x488941698002 0x5b60008a2082d7 0x28c20b7c001055d 0x451d41718002)) (q (w 0x5fe0008a3e82f7 0x29320c1c001149d 0x453941858002 0x62e00082ce8313) (w 0x1c8a077c00101dd 0x454a418f8002 0x65600086168323 0x23b20ccc00105f5))))) (q (q (q (q (w 0x407a419b8002 0x206000808081eb 0xbf20cfc00105e5 0x419441a18002) (w 0x3ee00080fa834b 0x2b520b0c00102c1 0x40db41a78002 0x6b600081b48357)) (q (w 0x17d20d8c0010a11 0x40d741b38002 0x6d60008452835f 0x17ea0dbc0010bfd) (w 0x433541b98002 0x6f600086088377 0x1c820e0c0010da5 0x419341c38002))) (q (q (w 0x726000841e838b 0x1af20e5c0010cfd 0x432a41cf8002 0x766000821883a7) (w 0x1652000c0010425 0x32a0f0c5790ace 0x192c02c41e781f6 0x16641d807d01c2)) (q (w 0x1f609185930131 0x1a3433b906d0455 0xbd405d41eb898e 0x7be50387e283db) (w 0x1b620f8c52f05f1 0x3d420f9c4410ace 0x7d638990070f7a 0x11040f98afb1fe1)))) (q (q (q (w 0x2ed41d883a903ea 0x134c35c800d076e 0x19c38e41f380d2 0x6c4065406786ba) (w 0x4940eb86cc83eb 0x6cc0d580dd133e 0xa20fbc3bb036a 0x1abc4ad4029823a)) (q (w 0xa20fcc1b3001e 0x6ac36681d70d1a 0x127406e81b50366 0x22741ba88050276) (w 0x40c0fb81f912f2 0x6cc0d586cd03ae 0xa604a81b501ba 0x69c11583091811))) (q (q (w 0x213c51684f7074e 0x40c44e857d161a 0x6cc0d586cd03ae 0x7a0d3c1b501ba) (w 0x1a340dd81eb099a 0x69c4d088230446 0x6dc0e1802903e2 0x7e0fc81f70366)) (q (w 0x1b74016863d0381 0x268453c88510122 0x25e4225856f020e 0x1abc0d981b712d6) (w 0x7e400f81f70366 0x57407a80ca8053 0xb60d981b701ba 0xdbc87686cb0df9))))))))) (q (q (q (q (q (q (q (q (w 0x6ac26390eb03d6 0x1947ae41a7836a 0x22745c389a1034e 0x25ac26980cf005a) (w 0x6dc0da81ab001e 0x7c01481f70366 0xd200fc3bb03f2 0x2544ad40298302)) (q (w 0x256a032c00f005b 0x62c05641a7801e 0x32140208415089a 0x9b40f48a870cfa) (w 0x21f426580e90d12 0x374007827504fe 0x106323801f01de 0x2b60318d5b1ea5))) (q (q (w 0x105466783570dcd 0x37417380e70c8e 0x1840709097023a 0xa3c136868881d3) (w 0x132c07483f503d2 0x3bc028806310fa 0x38402e8647003e 0x1045cf80dd00c2)) (q (w 0x65c070805d039a 0x1bac00f80dd00c2 0x25c6fa8c9a8083 0x37c0bc81d3098a) (w 0x3622028c11d0c8e 0x2524497889d016a 0x9fc028887c80c3 0x7a028c01f04ea)))) (q (q (q (w 0x1d146c440b5826e 0x34a40e68bfd0ed2 0x18402880b5068e 0x1044a485430c4e) (w 0x20dc00f80dd001e 0x25e4077898f0a0e 0x72c4d04041933e 0x1060208051933e)) (q (w 0x22dc4468fa70195 0x1861c6811d0b46 0x316a019d0970065 0x60401940b59fa6) (w 0x9fc524887d01e6 0x2d2019c01f01de 0x3cc0c5814714c6 0x7340cb805d0442))) (q (q (w 0x1d9c0198bfd0452 0x25246c486270e86 0x267c323810900ae 0x37400786eb131e) (w 0x14400f804101de 0x1bcc07080848067 0x7c13a827f10fa 0x19445a80328083)) (q (w 0x128c03c405192f2 0x36bc2c780990b12 0x20dc6bc8adb15ba 0x7c35c892f0a0e) (w 0xcc2b780510692 0x25e4077898f00ca 0x14450286d880a3 0x1ae403289790ade))))) (q (q (q (q (w 0x1d402040518066 0x15f444e85a301c6 0x21f4028803300ca 0xcc54f801f04fe) (w 0x26d40f08a9e8083 0x111c3cd865f13d2 0x141c41b804106f6 0xcc35c892f00ca)) (q (w 0x1442dd80ef131e 0x7c07780288083 0x21f413f80ac80af 0x34a417381cd00ae) (w 0x1041a3811d0b46 0x10600f80dd00a2 0x2524028852d00c1 0x263c00f80410c4e))) (q (q (w 0x1e8c1bb404181de 0x7c2b785e108c6 0x3b0c2da803480a3 0x21f40bc815706da) (w 0x7c07780dd04fe 0x9ba02bc0411342 0x202c66e85c308f2 0x1e7c3d18a1f0e82)) (q (w 0x227402b837b0f3a 0x15bc283883700a2 0x146032803312f2 0x2274673846310a1) (w 0x9dc13d8057043e 0x10428388370bc2 0x7c01989790ade 0x76202bc06500a2)))) (q (q (q (w 0x7a40b780450296 0x11600f80ef01ba 0x5dc072814d017d 0x81413580cb0296) (w 0x9140c68135008a 0x16d406e8ec3023a 0x5e41fc889c80bb 0x3b0c2da805d006a)) (q (w 0x1441a3805702ae 0x3742f089790ade 0xcc1b8801f01de 0x14602089a100ca) (w 0x227432e857d00a9 0x21f426681870d16 0x141c41b827504fe 0x208c32585a10066))) (q (q (w 0x1044d0805100ca 0x3bc4c789490c4e 0x7c09b8033803e 0x73467682ec80ab) (w 0x1b6c37e8bfd037e 0x189c3a183470ece 0x25240198d8900aa 0x1442d0882300b2)) (q (w 0x3bc4c7801f01ba 0x2fa019c0411342 0x425a020c0e501f6 0x7a40078c8502b6) (w 0x3f4080818f025a 0x67c00f80ef023a 0xd1c0a840338066 0x254019896a80a3)))))) (q (q (q (q (q (w 0x15e225897880ab 0x140a02cc055034e 0x6c46bf405d82fa 0x5f413a827f10fa) (w 0xf0453481f480c3 0x21f2032c17d01ba 0x1943fb8035015a 0xbb40e6817d01de)) (q (w 0xd600f806101ba 0x35fa020c0dd0081 0x367c07a887d0536 0x3741a3909703b2) (w 0x10401a4061803e 0x9ac3fb8174806b 0x1e6073810321d6 0x5f406e82ed006a))) (q (q (w 0x2cac5f94035898e 0x26c300887d0c7a 0x21607283c901f6 0x131c03080352196) (w 0x7cc00f4035803e 0x302c3fb409b847e 0x432c056c05d10f6 0xd4030815d02b6)) (q (w 0x37404d8949098e 0x3bc4c7892f0d72 0x134c02c8d93132a 0xd60d38055047e) (w 0x1740ba82210f21 0x3bc02080650fee 0x374176817d003e 0x5f406e82ed00f2)))) (q (q (q (w 0x21400f4041898e 0x1040ad80ac80bb 0x131c030805d2196 0x364c01a86271292) (w 0x3bc35c8059131e 0x69c269823f003e 0x28c6c3403580aa 0x192486781768083)) (q (w 0x9ac06586890262 0xbb433880a904c6 0x433a02cc36d01ba 0x5bc02280e121d6) (w 0x1161b680dd05da 0x1760b88ad11ba5 0x3bc02280a900b2 0x432a022c04106da))) (q (q (w 0x104022811900ba 0x24bc0778031113a 0x25e4019853d06da 0x69c00780351342) (w 0xedc045403180aa 0x15bc018894900d2 0x134c11f801f12f2 0x2654077898f034e)) (q (w 0x302c0f7403180aa 0x89444e869f0742 0xdb4018812f0e9a 0x7c0d380351342) (w 0x7a200fc09500aa 0x4cc4b540318c42 0xd600f890f0067 0x15a022c01f121d))))) (q (q (q (q (w 0x11405c80350176 0x396a02ac00f12b6 0x22742be8c1b0b0a 0x287451490cb02ba) (w 0x256c03380551342 0x141c02280b90102 0x7c06e800f006a 0x554065400f812a)) (q (w 0x36c065401f830a 0x6b4057403581ae 0x40202ac0db008b 0x15467680cb01ae) (w 0x256c0a181b30386 0x7a02bc00f01ba 0xbac0eb81dd024a 0x6cc06e81b9212e))) (q (q (w 0x15e02b896a80b3 0x32c06b81170201 0x3740d981c300aa 0x15e02b897880bb) (w 0x287c66f89b905fd 0x31402980a680c3 0x202c24040538192 0x1e7c3d18a1f0e82)) (q (w 0x2c484b40658f3a 0x47409a82e70196 0x1e60e181b301ba 0x10a040c0dd1851) (w 0xde43308daf0182 0x2b743ce885908ba 0x267c35c8375045e 0x77c11681b9131e)))) (q (q (q (w 0x474173818f212e 0x22742b880811982 0x25e40a181b300f2 0x37441b890f125e) (w 0x10e4b5800f00ae 0x32c06d81ad0185 0xbc0e34057830a 0x22e07a81e6810b)) (q (w 0x26e6fe8cbd1f41 0x85a021c0330085 0x29e53e8baf0c46 0xd2054c3bb0085) (w 0x2b608082e903ba 0x105a030c9e900c1 0x14ac06e80b58392 0x3060a180a88177))) (q (q (w 0x56405a40c5801e 0x10c29580dd033e 0x67c02140b58152 0x1cf41a380608193) (w 0x47409480fd0e7e 0x1a402189751242 0x35e00789710152 0x35c4bd80ed0625)) (q (w 0x395c49f8069075e 0x189405a89510192 0x10c002897312e2 0x2d600780c50152) (w 0x1d0c2b4857b014d 0x35c0948c250e7a 0x24fc1d781a900d2 0x56405d8e5712a2))))))) (q (q (q (q (q (q (w 0x2a405a8895033e 0x25cc4ba892112e2 0x3c0218005018a 0x10c06089608087) (w 0x75c7a34043801e 0x77483140a98366 0x16438e40b58366 0x15486580430a0e)) (q (w 0x141c38e81b301ba 0x2d9a05dc99f0086 0x37409086d118ce 0x53c00782890366) (w 0x3060d980dd01aa 0x304062c44b12b5 0x2ec35c8f41113a 0x2ee1dd80430b1a))) (q (q (w 0x274282864f0109 0x40c2042c00f0156 0x94451287950692 0x2762c681251562) (w 0x1b9c35b8ab115e1 0x163416b809d0c9e 0x2c02055c92f132a 0x10cc1ed80a50aea)) (q (w 0x38bc2688d8717fe 0x71c01780210322 0x2614312858d0156 0x2ac43ca4021801e) (w 0x1dc2052c58d04f6 0x84055c34b0692 0xb5c04e80bf014a 0x24bc2c68169113a)))) (q (q (q (w 0x2892010c0dd132a 0x294055858d1562 0x35444e809d85ae 0x2654497858d0042) (w 0x193412481928043 0x6440478f8b1c5e 0x2fc0e38cc7005e 0xbe00780dd01da)) (q (w 0x1a841248725000d 0x193c322808f0d3e 0x272017c0ed005e 0x23e4ca892f0b1a) (w 0x141c010802f131d 0x10c047889d01aa 0x842a080848043 0x267c047889d01aa))) (q (q (w 0x2ec48780430a0e 0x86021823f12b6 0x246c2e180711005 0x1ea017c58d185a) (w 0x32c80e8b610022 0x3dcc82e847f08f6 0x3d84017898f0e16 0x37435889cf125e)) (q (w 0x1ae42c689851e82 0x34b44c7402f801e 0x447c0887d0196 0x1714387805f0942) (w 0x202c80e84db0b86 0x21743a38abd1042 0x2fb4017885f10b6 0x403c3b887770e92))))) (q (q (q (q (w 0x24bc06683470692 0x3d0444e86b1132a 0x3c35c858d130a 0xbe3ed825e8023) (w 0x444a480690545 0x26544c286b1005e 0x10c35c858d125e 0x8405d890f001e)) (q (w 0x71a008c043018a 0x25400840218242 0x3ac0ca81448023 0xbe00880b9133e) (w 0x66c44e85772161 0xbe0218011005e 0x163401784df12b5 0x460088b570086))) (q (q (w 0x12644d681d10a35 0x3d447f88c790cca 0x1d0c4e28a7d175e 0x1a41f081290e7a) (w 0x67c1dd80ff0c52 0x25d4490850712e2 0x10c4bc800512e6 0x2b2017c00f0022)) (q (w 0x4402a90b501ba 0x26d202fc19f01ba 0xba41a381cd21e2 0x67c06e810b01fa) (w 0x49a038c9e914fa 0x1c473185130132 0x176c4ba8921138a 0x25cc02183e112e2)))) (q (q (q (w 0x36dc0078011000a 0x189432c893f00d2 0x144b9819f00be 0xbc4b8890512f2) (w 0x25e2017c00f0022 0xbe0178b570022 0x33c5c3808b1129 0x67c0de811101f2)) (q (w 0x254411f84d312f2 0x17e0088043005e 0x2714038807d136d 0x24142ed89751242) (w 0x10c0178951047e 0x144b9805f0c4a 0x3c008897112f2 0x43d4217877480e3))) (q (q (w 0x351c8048d15203a 0x1c43cd873d0fb2 0x2414006805f0d62 0x25c426989751242) (w 0xbc4a8823f0d72 0x25e400289730086 0x25e45ab800f0022 0x5ec33b400d8022)) (q (w 0x35403b4011813e 0x2fb403980a8805f 0x10e06e8055029e 0x17e00780951309) (w 0x3ba40b681df1da5 0x55406584e5022e 0x3740d981c30372 0x1a940234071801e)))))) (q (q (q (q (q (w 0x3a5c1f980f11832 0x92023c4c70a5a 0x3b40b28a6302fa 0x11dc13f87d0804b) (w 0x15ec20e8c8706e6 0x30945d787a30ad2 0x1a41d787430e8a 0x26544a4889d1b12)) (q (w 0x1de0b5890e80e7 0x15a42bd81a9014d 0x39e44c7873d0e86 0xebc08585490246) (w 0x3b44ad812d113a 0x1c40d9805d024a 0x3ab4008892f1292 0x342dd840d00be))) (q (q (w 0x263c1ef87508023 0x2ebc695819d083a 0xd2c1a481251436 0x1cfc3a185690af6) (w 0x4a461280730626 0x1a406e811d075e 0x24bc4a4889d12b6 0x3ab402f800d0b76)) (q (w 0xfc42d180170032 0x342dd840d0022 0x4404380768023 0x342dd840d106e) (w 0x77c1d286cc8023 0x70c4c7812503b6 0x18a431180710366 0x3ab41f8894901ba)))) (q (q (q (w 0x16ec20683830022 0x1cf2008c05f001a 0x25246c4873f04f2 0x256c2be854e802f) (w 0x1843db4019913a 0x5c2ca847d0f72 0xebc497800d0b76 0x5e2bc85671292)) (q (w 0x11d4081816117dd 0x3dcc3a881e50196 0xd2469481750236 0x15e400b83470696) (w 0x37449785a30ace 0x4d442a895b023a 0x1ae403c86b102fa 0xebc612800d009a))) (q (q (w 0x1e4026894900d2 0x3442a895b106e 0xa200bc133121e 0x2fcc6c4887d008e) (w 0x34a40d987a50e8e 0x2c341a3808110a6 0x5c44e857d153e 0x37442a890f12b6)) (q (w 0x3ab400685a30266 0x5e02f8011001a 0x263a014c6291291 0x18a403c405d808e) (w 0x17c006804d1292 0xa40f6404d802e 0x1746c440299086 0x214c0d987470c4a))))) (q (q (q (q (w 0x15f454f86d90102 0xa4487885512b6 0x1ae4006804d113a 0x3ab400b805f0022) (w 0x2544b54011801a 0x432c02c40118022 0x103438e80dd00aa 0x5e283800d0b76)) (q (w 0x32c090813902bd 0xa602a8057006a 0x6bc14a81730415 0x77405a8347212e) (w 0x15402190cb0052 0x5c1b886d101ba 0x432a014c0110366 0x22c06180b3035a))) (q (q (w 0x1148654043816a 0x10c04581030152 0x22a021c0dd016a 0x2c406190cb00da) (w 0x10c84b81af00ea 0x256c2698d9301ba 0x440d980170052 0x5c0f6890e802f)) (q (w 0x840574017801a 0x120c0634021801e 0x11047c386ef08f6 0x1cc436c856b0afe) (w 0x1e743d089e91392 0x18c13f8bf30f36 0xd2014c7770d72 0x239c1df84310096)))) (q (q (q (w 0x3740c1804900de 0xd2c1a4802910fa 0xac4954029868e 0x2a7c1bb85930f3e) (w 0x1ae40088d851b5a 0x1ae435880290057 0xbc01c889d133e 0x141c02f84c70a66)) (q (w 0x24bc4ca80170022 0xa6006807f121e 0x60414788af0039 0x3c3200ec025099a) (w 0xd243b887890346 0x3fdc5529058805f 0xa141f1802e8073 0xbe02f86290022))) (q (q (w 0x22480180d900a5 0x164c7c384a50756 0xe4807872d005e 0x21f413f8d9f0692) (w 0x94128889d003a 0x24bc4ca801102fe 0x18a4006807f121e 0xa44a4806900be)) (q (w 0x42140ea401d802e 0x68c1d989bd0ece 0x36f43c4873f0e86 0x1a4314828507c6) (w 0x4346de40258eb6 0xeac5c4873f024e 0x1dc40128f870c7e 0x1ac4015834b0692)))))))) (q (q (q (q (w 0x1a400e899f0d72 0x17c01489490c52 0x24bc4ca80170022 0x76006807f121e) (w 0x35fa012c037047d 0x5840d890cb01a2 0x40c1b4878e8053 0x21f401285850052)) (q (w 0x134c6c9817d1b3e 0x131c03f890f047e 0x2ccc3874029801a 0xae269810f021a) (w 0x1c6c2c990f517b1 0xd2c1a4900f0056 0x8fc35c86b109a6 0x173a015c05f0022))) (q (q (w 0x21f42c2853f099a 0xac6cf80250052 0x8fc2698d9302fa 0x1fc487801d12b6) (w 0x3400b8995125e 0x3604a80110a0e 0x5441728031003d 0x160cf80dd000a)) (q (w 0x2f400984790e51 0x4a409d85c30462 0x19439f880506fa 0x15f44ca8375045e) (w 0xf2008c95b113a 0x165a009c58b07ce 0x18fc4e586dd08ae 0x32c09f87e4802f)))) (q (q (q (w 0x3741b58014803b 0xd400e40158366 0x6bc17180f6803b 0xba4172803f06ca) (w 0x1540a7801d03ba 0x7600a81b301ba 0x7e04581030185 0x26840d9815712d5)) (q (w 0x6cc0484025801a 0x1bf2014c00d1342 0x26841b686d90d6e 0x42c60d8585001a) (w 0x8fc2be80dd143a 0x22741d08a7910a2 0xa400181ad003e 0x744ad81b3002a))) (q (q (w 0xdc430185df1342 0xe007800d004a 0xc4d08001131d 0x2682000c3bb001a) (w 0x7141af4003801a 0xc48782f5039e 0x13a000c3bb0002 0x268200ac4cb00de)) (w 0x76006894d156a 0xfcab512f1 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,40),(1,2081016),(2,76171514073642631861338153),(3,14631420108),(5,972894627433595012),(6,127),(7,229),(8,614082338309935348178873811009),(9,4612149942521160130589),(10,1148528416435355793),(11,37782769249650786762981453),(12,74961222938224529806794760),(13,124523196671875395038265349),(14,17047396424),(15,123159598145632),(16,828760197904236585),(17,15101280465),(22,1736788),(25,16644579414),(26,14295408774),(29,1589821247943032844),(30,4612122919274128392221),(32,140204377252041),(35,127008694264009),(40,16711213119),(45,1148544912465666238),(51,117661972267093),(53,4612140935322240917521),(55,110510717673609),(65,12752044179),(73,68725987041367),(74,249),(77,37782769240641938240675913),(80,1148544912465666193),(81,2089179),(87,101167016476820),(91,17114833053),(92,1581241),(105,1121521665769537620),(106,14295474325),(110,179),(128,12349259924),(129,12685000861),(130,154485746114577),(131,186923486994517),(136,16711450772),(138,12953559214),(143,17114341526),(151,17114603677),(158,549711270910478342657527627911),(160,12953551012),(161,125350835830825),(164,17114579137),(167,959367887646474397),(169,140200686059680),(175,117108324352147),(177,136903493189789),(196,17114341511),(204,77076142299432357417246854),(207,2039993),(208,140204444229792),(210,12953559197),(216,103364831715475),(244,1035923583015108649),(247,187483377172521),(274,17114808545),(284,8043753310768690602117),(287,8322211925),(301,59485508650031222213458178638443257922),(302,3837359664329499680776),(356,140204712927447),(464,186922815889437),(512,311992928832496105195600969769),(518,16912449632),(521,139653077254228),(530,1531277205459083332),(538,17114603665),(625,1148541614736203933),(645,106115221471367),(678,2555893126203498307718973206216712),(728,1148544913673625790),(745,8228207209916887302277),(930,3514649),(943,4665424676533369262663500282511401),(964,1787965337157812228),(970,436900847075991600),(1041,140202833797292),(1066,15101255893),(1119,563003285842878534),(1178,153948272066601),(1187,31133566511758590756855849),(1230,103065538357658600845492253),(1240,123709957972125),(1250,3383639),(1252,3416445),(1257,4612140932571649646633),(1294,140200082030742),(1295,3416405),(1310,999917878962102407),(1342,3383655),(1361,37782916814591228576940105),(1370,16711852233),(1377,436900847076057129),(1446,37783433323425292444385353),(1460,139649050722388),(1478,14610298737421724516418),(1481,1878069770264944708),(1496,123709353951304),(1517,1148556458747240655),(1518,140203706245310),(1526,14295474323),(1527,113260906021007),(1529,175926222856209),(1569,2089213),(1572,1148524020201046182),(1578,140203236532443),(1651,208915598639163),(1674,18790817797),(1706,1148555359436914878),(1735,4362584072),(1758,14647975850254233051154),(1786,936844940499099788),(1842,1540353673946374166),(1855,140202632265903),(1868,17114456254),(1889,140202162405542),(1923,175934679687233),(1927,140199679279254),(1938,16711950549),(1976,123709958037705),(1977,127006345150599),(2013,119687567288493311217205314),(2034,140203706155199),(2051,1842020080779714564),(2066,17114652897),(2105,17114579116),(2108,106397868775004646683508752),(2113,140202431127709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755836 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x9655a8c43133d 0x2ad45f680151269 0x5443e81050002 0x400e8ab517da) (w 0x1ac7dd87948053 0x2e32015c00104fe 0x24c2bb8013002e 0x10cc1ed803c8027)) (q (w 0x1c22a83bf1f76 0x5e33480a117ba 0x4e00086250025 0x41e4046812b0075) (w 0x1c037845502be 0x19a4050801717ba 0xac43e8013131e 0x401c6de87d70e4e))) (q (q (w 0x24bc4ca810b021a 0x50c4c2857713a6 0x3c0008d15156a 0x10041bb40138246) (w 0x27243d18ce706fa 0x104009873f0e8a 0x22742bb89d306da 0x2ad44ca89850052)) (q (w 0x34000801d004a 0x59c0a94013801e 0x243c05c811f0292 0x7a012cab5002f) (w 0x4e00e80250026 0xdac73f80270ba5 0x3540a780210202 0x40cf80dd02c6)))) (q (q (q (w 0x4c04a8948803f 0x742d48f708027 0x2ec4009401d8026 0x363a009c02d003a) (w 0x2684088803500a2 0x76000800d00d2 0x45401a81e30a15 0x244c05c8141015e)) (q (w 0x4c5b480dd003a 0x73400d401d801a 0x2e347878a7d0f12 0x42c086810f04b6) (w 0xf842a6809b117e 0x265406e898f0bb6 0x2614314825d125e 0x3c006800100d2))) (q (q (w 0x2c74c82388037 0x3747b980d52106 0x1614561400b86da 0x13fc2bb86a11aaa) (w 0x3dcc0058035113a 0x10242a0899f0036 0x141c1b68c4301ba 0x2e00780010286)) (q (w 0x2c00dc01f0009 0x41b68c4306e2 0x2c00d89788017 0x4c1b88c4306da) (w 0x682005c001003a 0x2874002814902ce 0x40cf80dd06da 0x2c6218017003e))))) (q (q (q (q (w 0x34c4ad4005803a 0x4c20480050017 0x342098005801e 0x2fbc09e81e8802f) (w 0x4bc1b680a31e1e 0x41cc21a82210446 0x15345ed85a90216 0x103406e8069131e)) (q (w 0x261449785bb1886 0x3400780011e4a 0x3c9442a896b204a 0x2c00280170026) (w 0x1600780130812 0x4007814312f1 0x3627580048017 0x25c0d88df50205))) (q (q (w 0x5e5f980008027 0x20c09881130ebd 0xdb400a81790012 0x287c08340098002) (w 0x5e43e80170f3a 0x4a004c0050012 0x1c00b801502f2 0x243348bdd00b6)) (q (w 0x44002836d0082 0x2c11f898512f2 0x14001890f1292 0x1092004c00f001a) (w 0xebc204800b03de 0x144bc8009130a 0x3b0a004c00f0002 0x11c411822103d2)))) (q (q (q (w 0xc2d08a3d01ba 0x252400080090a5a 0x16c43348fe48017 0x26741d04011898e) (w 0x4bc44e82250d6e 0x2614008898f0bb6 0x25ac26980671292 0x1400180090016)) (q (w 0x1a005c00f001a 0x2dc27189b117b6 0x3c00180090b42 0x46164899e800f) (w 0x2c00380690031 0xc0048011130a 0x1e0078001001a 0x46001812f0011))) (q (q (w 0x8c3458f070df5 0x263c3ce8c550cd2 0x251c5c986b70c7a 0x22742be8b4d1546) (w 0x25ac03384d30022 0x243c00583af000e 0x140048003130a 0x254007800d0002)) (q (w 0xd6c0c481988003 0xc05c80dd1892 0x1e00081a50002 0x522004c0330001) (w 0xe843ec89c51cca 0x227408f810b0012 0x40028003000e 0x12a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h30 h44 h58 h59 h64 h79 h81 h91 h110 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,Z1813,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z193 u76 76),Z3917,(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1205 u56 56),(R u37 Z1972 37),(R u120 Z2889 120)⟩,⟨⟨Z505,Z4068,Z505,Z505⟩,Z1438,(R Z2167 u122 122),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z812 79),Z4142,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1643,Z2353,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R Z1844 u44 44),(R Z2646 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),Z2020,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4085,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1532,(R Z2220 u123 123),Z3341⟩,⟨⟨Z898,(R Z4166 u60 60),Z898,Z898⟩,(R u101 (R u65 Z1698 65) 101),Z2414,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z369,Z4017,Z369,Z369⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4106,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,Z1550,(R Z2274 u76 76),Z3434⟩,⟨Z929,Z1750,(R (R Z2457 u16 16) u44 44),Z3660⟩⟩,⟨⟨⟨Z157,Z3898,Z157,Z157⟩,Z1154,(R u37 Z1911 37),Z2824⟩,⟨⟨(R u1 Z417 1),Z4036,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1378 91),(R u121 Z2100 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z723 u110 110),Z4124,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u79 Z1589 79),Z2330,Z3508⟩,⟨Z972,Z1773,Z2541,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1818,Z2613⟩,⟨⟨Z262,Z3946,Z262,Z262⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z509 u76 76),Z4072,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u85 Z1475 85),Z2183,Z3321⟩,⟨⟨Z819,Z4147,Z819,Z819⟩,Z1653,Z2385,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),Z1855,Z2663⟩,⟨⟨(R u79 Z331 79),Z3989,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1245 57),Z2029,(R u121 Z2944 121)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4089,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1538,Z2251,Z3380⟩,⟨Z903,Z1723,(R u79 Z2418 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1892 101),(R u120 Z2791 120)⟩,⟨⟨(R Z379 u16 16),Z4022,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1328,Z2055,(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R Z4111 u60 60),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,Z1557,(R u37 Z2281 37),Z3447⟩,⟨(R Z933 u81 81),Z1754,Z2468,Z3666⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3904,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 Z1391 91) u123 123),Z2112,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u79 Z763 79),Z4128,(R u79 Z763 79),(R u79 Z763 79)⟩,(R u91 (R u79 Z1596 79) 91),Z2336,Z3514⟩,⟨(R Z985 u81 81),Z1785,Z2557,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,(R Z1039 u116 116),Z1825,Z2632⟩,⟨⟨Z285,Z3950,Z285,Z285⟩,Z1219,(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4077,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u85 Z1487 85),(R (R Z2194 u44 44) u59 59),Z3326⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4152,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1657 u128 128),Z2394,Z3606⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,(R u21 Z1079 21),Z1866,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z335 79),Z3999,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),Z2042,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),(R Z4098 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1542,Z2257,Z3395⟩,⟨Z921,Z1727,Z2425,Z3641⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z1129,(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z396,Z4026,Z396,Z396⟩,(R Z1338 u122 122),Z2064,Z3158⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,(R u91 Z1580 91),(R u37 Z2291 37),Z3456⟩,⟨Z946,Z1758,(R (R Z2484 u110 110) u128 128),Z3689⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1422 91),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z773 79),Z4133,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1606,Z2342,Z3521⟩,⟨Z1001,Z1798,(R Z2565 u58 58),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1046 21),(R Z1839 u44 44),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z289,Z3954,Z289,Z289⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4081,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1496,Z2203,Z3333⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1102 u30 30),(R Z1870 u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2046,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z656 79),Z4102,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1546,Z2266,Z3428⟩,⟨Z925,Z1734,Z2429,Z3653⟩⟩,⟨⟨⟨Z151,Z3882,Z151,Z151⟩,(R u21 Z1140 21),(R u37 Z1907 37),Z2799⟩,⟨⟨Z403,(R Z4031 u60 60),Z403,Z403⟩,(R u91 Z1370 91),(R u57 Z2076 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z719 u110 110),Z4119,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u91 (R u79 Z1585 79) 91),(R u101 Z2317 101),Z3500⟩,⟨Z968,Z1763,Z2488,Z3707⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,Z1190,(R u37 Z1960 37),Z2851⟩,⟨⟨Z495,Z4049,Z495,Z495⟩,(R u91 Z1429 91),Z2145,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u79 Z805 79),(R Z4138 u60 60),(R u79 Z805 79),(R u79 Z805 79)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2346,Z3531⟩,⟨(R Z1013 u28 28),Z1808,(R (R Z2588 u116 116) u122 122),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,Z1814,Z2594⟩,⟨⟨Z247,Z3941,Z247,Z247⟩,(R Z1206 u56 56),(R u37 Z1974 37),(R u120 Z2901 120)⟩,⟨⟨(R Z506 u76 76),Z4069,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1446 u76 76),(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨⟨(R u79 Z813 79),Z4143,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1644,Z2354,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z1846,Z2650⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3981,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1229,Z2022,(R u121 Z2941 121)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4086,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1533,(R Z2221 u123 123),Z3351⟩,⟨⟨Z899,Z4167,Z899,Z899⟩,(R u101 (R u65 Z1703 65) 101),(R u79 Z2415 79),Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R Z2776 u56 56)⟩,⟨⟨Z372,Z4019,Z372,Z372⟩,Z1319,Z2052,(R u121 Z3132 121)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4107,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1551,(R Z2275 u76 76),Z3436⟩,⟨(R Z930 u81 81),Z1751,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3900,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1156 85),(R u37 Z1912 37),Z2826⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1384 91),(R u121 Z2102 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z751 79),Z4125,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u91 (R u79 Z1591 79) 91),Z2332,Z3509⟩,⟨(R u91 Z979 91),Z1774,Z2548,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,Z1819,(R Z2615 u59 59)⟩,⟨⟨(R Z269 u5 5),Z3947,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1216,(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u85 Z1478 85),Z2188,Z3322⟩,⟨⟨Z823,Z4148,Z823,Z823⟩,(R Z1654 u128 128),Z2387,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1859,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,(R Z1256 u27 27),(R Z2032 u56 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,Z1539,Z2252,Z3385⟩,⟨Z904,Z1724,Z2420,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1894 101),(R u120 Z2792 120)⟩,⟨⟨Z391,Z4023,Z391,Z391⟩,Z1331,(R u120 Z2056 120),(R u121 Z3144 121)⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,Z1562,(R u37 Z2285 37),Z3451⟩,⟨(R Z934 u81 81),Z1755,Z2479,Z3668⟩⟩,⟨⟨⟨Z164,Z3905,Z164,Z164⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u91 Z1392 91) u123 123),Z2117,Z3211⟩,⟨⟨(R u79 Z770 79),(R Z4130 u60 60),(R u79 Z770 79),(R u79 Z770 79)⟩,(R u91 Z1597 91),Z2339,Z3515⟩,⟨Z989,Z1788,Z2560,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1040 u116 116),Z1828,Z2633⟩,⟨⟨Z286,Z3951,Z286,Z286⟩,Z1220,(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4078,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u85 Z1488 85),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4153,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1658 u128 128),Z2399,Z3608⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,(R u21 Z1080 21),(R Z1867 u116 116),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z343 79),Z4001,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2043 120),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z647 79),Z4099,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1543,Z2260,Z3399⟩,⟨Z922,Z1728,(R u79 Z2426 79),Z3645⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3879,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,(R Z1339 u122 122),(R u57 Z2067 57),Z3166⟩,⟨⟨Z708,Z4116,Z708,Z708⟩,(R u79 Z1582 79),Z2299,Z3458⟩,⟨(R Z957 u27 27),Z1760,(R (R Z2485 u110 110) u128 128),Z3690⟩⟩,⟨⟨⟨Z179,Z3909,Z179,Z179⟩,Z1180,(R Z1957 u110 110),(R u120 Z2842 120)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R u91 Z1424 91),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z774 79),Z4134,(R u79 Z774 79),(R u79 Z774 79)⟩,(R (R (R Z1627 u16 16) u28 28) u30 30),Z2343,Z3522⟩,⟨Z1008,Z1799,(R Z2567 u58 58),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),(R Z1840 u44 44),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z291,Z3955,Z291,Z291⟩,(R u120 Z1224 120),Z2009,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z556 79),Z4082,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1527,Z2205,Z3335⟩,⟨⟨Z895,Z4160,Z895,Z895⟩,(R u37 (R u1 Z1677 1) 37),Z2411,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,(R Z4011 u60 60),Z353,Z353⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u120 Z2047 120),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z660 79),Z4103,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1547,(R Z2271 u76 76),Z3430⟩,⟨Z926,Z1735,Z2435,Z3654⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3883,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1142 21),(R u37 Z1908 37),Z2804⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,(R u91 Z1372 91),(R u57 Z2080 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z720 u110 110),(R Z4121 u60 60),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u91 Z1586 91),(R u101 Z2320 101),Z3501⟩,⟨Z969,Z1765,(R u57 Z2490 57),Z3708⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3913,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1193,(R u37 Z1961 37),Z2852⟩,⟨⟨Z502,Z4065,Z502,Z502⟩,Z1431,Z2158,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u79 Z806 79),Z4139,(R u79 Z806 79),(R u79 Z806 79)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2347,Z3536⟩,⟨(R Z1014 u28 28),Z1809,(R (R Z2589 u116 116) u122 122),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,Z1815,Z2601⟩,⟨⟨Z258,Z3943,Z258,Z258⟩,Z1213,Z1983,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z507 u76 76),Z4070,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1447,(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨⟨Z817,(R Z4145 u60 60),Z817,Z817⟩,Z1646,Z2382,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),Z1849,Z2651⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3983,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1235,Z2024,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4087,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1536,(R Z2222 u123 123),Z3372⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2416,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1890 101),(R Z2777 u56 56)⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1325,(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z4108,(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,Z1552,Z2276,Z3437⟩,⟨(R Z931 u81 81),Z1752,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3901,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1157 85),(R u37 Z1913 37),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2106 121),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u79 Z754 79),Z4126,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u91 Z1592 91),Z2333,Z3510⟩,⟨(R u91 Z980 91),Z1775,Z2553,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u116 116),Z1822,(R Z2616 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3948,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1217 120),(R u101 Z1988 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z516 12),Z4074,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1481 85),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨(R Z829 u76 76),Z4149,(R Z829 u76 76),(R Z829 u76 76)⟩,(R Z1655 u128 128),Z2388,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z1862,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z3995,Z333,Z333⟩,(R u121 (R u91 Z1265 91) 121),(R Z2034 u56 56),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4093,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1540,Z2254,Z3388⟩,⟨Z906,Z1725,(R u79 Z2421 79),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z392,Z4024,Z392,Z392⟩,(R Z1336 u122 122),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨⟨Z700,Z4113,Z700,Z700⟩,(R (R Z1574 u15 15) u27 27),(R u37 Z2287 37),Z3452⟩,⟨Z936,Z1756,(R (R Z2482 u110 110) u128 128),Z3670⟩⟩,⟨⟨⟨Z173,Z3906,Z173,Z173⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z443 65),Z4042,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2138 u44 44) u58 58),Z3231⟩,⟨⟨(R u79 Z771 79),Z4131,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u91 (R u79 Z1598 79) 91),Z2340,Z3517⟩,⟨Z992,Z1796,(R Z2562 u58 58),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u116 116),Z1830,Z2636⟩,⟨⟨Z287,Z3952,Z287,Z287⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z551 79),Z4079,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1490 85),Z2198,Z3328⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1659,(R Z2404 u15 15),Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R Z1868 u116 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z344 79),Z4003,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 (R u91 Z1277 91) 121),Z2044,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4100,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1544,Z2261,Z3425⟩,⟨Z923,Z1729,(R u79 Z2427 79),Z3649⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3880,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1131 21),Z1905,Z2797⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,(R Z1340 u122 122),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,Z1583,(R u101 Z2313 101),Z3491⟩,⟨(R Z962 u27 27),Z1761,(R Z2486 u128 128),Z3694⟩⟩,⟨⟨⟨Z180,Z3910,Z180,Z180⟩,Z1182,Z1958,Z2849⟩,⟨⟨Z491,(R Z4047 u60 60),Z491,Z491⟩,(R u91 Z1425 91),(R (R Z2142 u10 10) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z775 79),Z4135,(R u79 Z775 79),(R u79 Z775 79)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2344,Z3524⟩,⟨(R Z1010 u28 28),Z1800,Z2574,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),(R Z1842 u44 44),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z293,(R Z3958 u60 60),Z293,Z293⟩,(R u120 Z1226 120),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4083,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1529,(R Z2217 u123 123),Z3337⟩,⟨⟨Z896,Z4161,Z896,Z896⟩,(R u37 (R u1 Z1678 1) 37),(R u79 Z2412 79),Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1875 37),Z2753⟩,⟨⟨Z365,Z4013,Z365,Z365⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u120 Z2049 120),(R u57 Z3112 57)⟩,⟨⟨(R Z669 u69 69),Z4104,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1548,(R Z2272 u76 76),Z3432⟩,⟨Z927,Z1737,Z2437,Z3656⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3885,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1143 21),(R u37 Z1909 37),Z2806⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,(R u91 Z1373 91),(R u121 Z2093 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z721 u110 110),Z4122,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u79 Z1587 79),(R u101 Z2322 101),Z3505⟩,⟨(R u91 Z970 91),Z1770,(R u121 Z2516 121),Z3710⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z3915 u60 60),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1196,(R u37 Z1969 37),Z2858⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,Z1433,(R (R Z2164 u110 110) u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u79 Z807 79),Z4140,(R u79 Z807 79),(R u79 Z807 79)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2348,Z3545⟩,⟨(R Z1015 u28 28),Z1811,(R (R Z2591 u116 116) u122 122),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,Z1817,Z2607⟩,⟨⟨Z261,Z3944,Z261,Z261⟩,Z1214,(R u101 Z1985 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z508 u76 76),Z4071,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u21 Z1461 21),Z2170,Z3319⟩,⟨⟨Z818,Z4146,Z818,Z818⟩,Z1649,Z2383,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z1853,Z2657⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3987,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1242 57),Z2026,(R u121 Z2943 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4088,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1537,Z2250,Z3375⟩,⟨Z902,Z1712,(R u79 Z2417 79),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u120 Z2790 120)⟩,⟨⟨(R Z378 u16 16),Z4021,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1326,(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4109,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1553,(R u37 Z2278 37),Z3439⟩,⟨(R Z932 u81 81),Z1753,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R u85 Z1159 85),(R u37 Z1915 37),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u91 Z1390 91) u123 123),(R u121 Z2109 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u79 Z757 79),Z4127,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u79 Z1595 79),Z2335,Z3512⟩,⟨(R u91 Z982 91),Z1782,Z2554,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3764,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1038 u116 116),Z1824,(R Z2618 u59 59)⟩,⟨⟨Z284,Z3949,Z284,Z284⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z521 12),(R Z4076 u60 60),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1482 85),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4151 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1656 u128 128),Z2390,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R Z1865 u116 116),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z334 79),Z3997,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R Z2035 u56 56),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4097 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1541,Z2255,Z3390⟩,⟨Z920,Z1726,(R u79 Z2424 79),Z3639⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,Z1128,(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z393,Z4025,Z393,Z393⟩,(R Z1337 u122 122),Z2059,Z3155⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,(R (R Z1579 u15 15) u27 27),(R u37 Z2290 37),Z3454⟩,⟨Z943,Z1757,(R Z2483 u110 110),Z3684⟩⟩,⟨⟨⟨Z174,Z3907,Z174,Z174⟩,(R u85 Z1170 85),(R u101 Z1938 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1421 91),(R (R Z2139 u10 10) u44 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z772 79),Z4132,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1599 79),Z2341,Z3519⟩,⟨Z995,Z1797,(R Z2563 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1045 21),Z1837,Z2639⟩,⟨⟨Z288,Z3953,Z288,Z288⟩,Z1222,(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1493 85),Z2201,Z3331⟩,⟨⟨Z883,(R Z4157 u60 60),Z883,Z883⟩,(R u37 (R u1 Z1666 1) 37),(R Z2408 u15 15),Z3612⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R Z1869 u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z346 79),Z4005,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R u120 Z2045 120),Z3105⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1545,Z2263,Z3427⟩,⟨Z924,Z1732,(R u79 Z2428 79),Z3652⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3881,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1133 21),(R u37 Z1906 37),Z2798⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,(R u91 Z1369 91),(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z714,Z4118,Z714,Z714⟩,(R u91 Z1584 91),(R u101 Z2316 101),Z3496⟩,⟨(R u91 Z967 91),Z1762,(R (R Z2487 u110 110) u128 128),Z3696⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,Z1187,(R u37 Z1959 37),Z2850⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,(R u91 Z1427 91),(R (R (R Z2143 u10 10) u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z776 79),Z4136,(R u79 Z776 79),(R u79 Z776 79)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2345,Z3525⟩,⟨(R Z1011 u28 28),Z1801,Z2586,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1843 u44 44),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z294 u69 69),Z3959,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1227 120),Z2016,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),Z4084,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1530,(R Z2219 u123 123),Z3339⟩,⟨⟨Z897,(R Z4165 u60 60),Z897,Z897⟩,(R u101 (R u65 Z1692 65) 101),Z2413,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u37 Z1879 37),Z2770⟩,⟨⟨Z366,Z4015,Z366,Z366⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2050,(R u57 Z3117 57)⟩,⟨⟨Z671,Z4105,Z671,Z671⟩,Z1549,(R Z2273 u76 76),Z3433⟩,⟨Z928,Z1749,(R (R Z2456 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3886,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1144 21),(R u37 Z1910 37),Z2823⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R u91 Z1375 91),(R u121 Z2096 121),Z3193⟩,⟨⟨(R Z722 u110 110),Z4123,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1588,(R Z2325 u110 110),Z3506⟩,⟨(R u91 Z971 91),Z1771,(R Z2537 u81 81),Z3712⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3916,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1199,(R u37 Z1970 37),(R u120 Z2888 120)⟩,⟨⟨Z504,Z4067,Z504,Z504⟩,Z1435,(R (R Z2166 u110 110) u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u79 Z811 79),Z4141,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1637,Z2349,Z3546⟩,⟨Z1016,Z1812,(R Z2592 u122 122),Z3755⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
