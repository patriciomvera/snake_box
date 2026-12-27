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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (lf 12819243183) (lf 114912858284177) (lf 16980590828)) (node (node (lf 86321394720901) (lf 17047576702) (lf 86321394720901) (lf 86321394720901)) (lf 16711622825) (lf 1117015867454570696) (lf 3326251)) (node (lf 10537361555) (lf 1630403) (lf 1013431976446263456) (lf 3342687)) (node (lf 1026919682362613892) (lf 119311039013001) (lf 139104127590605) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681342992) (lf 6107619411) (lf 3162371)) (node (lf 927837190414786694) (lf 4362510381) (lf 51133398294557) (lf 3326271)) (node (lf 87971467526284) (lf 112713432342661) (lf 130307497435301) (lf 3424615)) (node (lf 1384489) (lf 1925327) (lf 16040714415) (lf 2031651))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 118761551708356) (lf 3211535)) (node (lf 10403094675) (lf 12953575611) (lf 69825498701903) (lf 3457353)) (node (lf 106113677893777) (lf 56629748359175) (lf 131407143526599) (lf 3449251)) (node (lf 876603) (lf 1062963875027648652) (lf 811091) (lf 139649252048936))) (node (node (node (lf 4899086345) (lf 126459138850916) (lf 4899086345) (lf 4899086345)) (lf 101167217803412) (lf 972895731106496662) (lf 3522845)) (node (lf 5838659603) (lf 1581121) (lf 17114587355) (lf 3490133)) (node (lf 55528357404677) (lf 8486466157489704943750) (lf 876643) (lf 98965710602256)) (node (lf 11879686285) (lf 16040845519) (lf 2056315) (lf 13087801408)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 14027432137) (lf 2089087)) (node (lf 112710479093893) (lf 1116998273120764072) (lf 6241869907) (lf 3227955)) (node (lf 14698373275) (lf 46734412161093) (lf 123709555343520) (lf 3473761)) (node (lf 56627600613383) (lf 972888033719779464) (lf 9298226494919463764140) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 15772221512) (lf 13221601413) (lf 13221601413)) (lf 12953460911) (lf 14295916691) (lf 3260675)) (node (lf 10035389090457605750792) (lf 8389140525) (lf 68725987057741) (lf 3440961)) (node (lf 14966546583) (lf 125908377247941) (lf 1062975421309026468) (lf 3342697)) (node (lf 10920940888539839889416) (lf 5436448837) (lf 16040960209) (lf 11274838056))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 12550840499) (lf 118761551593620) (lf 3457297)) (node (lf 14161240211) (lf 1581247) (lf 12913288357382577635406) (lf 3195211)) (node (lf 1008911880453062800) (lf 118211393167559) (lf 130857387704518) (lf 3391869)) (node (lf 1925293) (lf 7449747535) (lf 2056419) (lf 109963242962996))) (node (node (node (lf 92918464454791) (lf 138553766936676) (lf 92918464454791) (lf 92918464454791)) (lf 12819259559) (lf 119311441764553) (lf 3326247)) (node (lf 14429642899) (lf 106115288670369) (lf 17114587343) (lf 3424599)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 1925347) (lf 116557896908816)) (node (lf 15906218125) (lf 1712209) (lf 8523833403) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 2031683) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14027432081) (lf 1720444884831944766)) (node (lf 1216014781417381894) (lf 12550824091) (lf 14967070931) (lf 3424565)) (node (lf 1279072873654468620) (lf 55530236715013) (lf 1053968771944571074) (lf 3375461)) (node (lf 127005338443943) (lf 745551) (lf 69826438094895) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 8043744303020015894674) (lf 3350935)) (node (lf 7674638247921714299016) (lf 8389042205) (lf 51132995575837) (lf 3547567)) (node (lf 999903581619536014) (lf 7822338331541218279556) (lf 61029942616103) (lf 3211631)) (node (lf 101716705222823) (lf 6241755205) (lf 15973843120) (lf 117659019165736))) (node (node (node (lf 1140924423) (lf 139652339056726) (lf 1140924423) (lf 1140924423)) (lf 1482805) (lf 1540282755446358038) (lf 3326231)) (node (lf 117110136283283) (lf 17114341567) (lf 123710025162959) (lf 3342667)) (node (lf 811043) (lf 118210990497927) (lf 57731273498697) (lf 3359103)) (node (lf 1417261) (lf 7449862223) (lf 1859763) (lf 125356405981236))) (node (node (node (lf 110510650499205) (lf 16644882534) (lf 110510650499205) (lf 110510650499205)) (lf 101167016493206) (lf 136903762043081) (lf 3457321)) (node (lf 1761431) (lf 106115624206496) (lf 1585320401457348688) (lf 3359067)) (node (lf 125906229469349) (lf 12101532526851584983048) (lf 13429720636300764741676) (lf 15771762704)) (node (lf 4228259887) (lf 44535388905489) (lf 17114816731) (lf 15772155968)))) (node (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 1728595) (lf 140204511707326)) (node (lf 11745239183) (lf 4362559517) (lf 53332555817045) (lf 3277117)) (node (lf 720662262378037388) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3506533)) (node (lf 11745419399) (lf 1794253) (lf 16040911055) (lf 13422362659))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 11879653521) (lf 186923151433810) (lf 3547567)) (node (lf 1204243) (lf 69823350956091) (lf 53332690034775) (lf 3227975)) (node (lf 15100813469) (lf 47834058006599) (lf 13208364209916567371814) (lf 3482023)) (node (lf 828759099802173604) (lf 15906513101) (lf 15839396016) (lf 11275165736))) (node (node (node (lf 2751537157) (lf 15772418144) (lf 2751537157) (lf 2751537157)) (lf 101167217918116) (lf 122610110881991) (lf 3473689)) (node (lf 117110136283269) (lf 1564847) (lf 15101321423) (lf 3375445)) (node (lf 29139809902597) (lf 127008023044231) (lf 1621353597059760200) (lf 3506559)) (node (lf 7315234853) (lf 14027448463) (lf 2039992) (lf 16644472884))) (node (node (node (lf 900812294115631236) (lf 2031851) (lf 900812294115631236) (lf 900812294115631236)) (lf 12416622761) (lf 136904298930377) (lf 3195179)) (node (lf 18790662152) (lf 581699) (lf 193520556802128) (lf 3342685)) (node (lf 125905692565637) (lf 119311039013063) (lf 15906676909) (lf 98966515908636)) (node (lf 4228243471) (lf 12396576851988690042896) (lf 2072701) (lf 13422362691))))) (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (lf 16040468655) (lf 15101206735) (lf 2072826)) (node (node (lf 95118293082253) (lf 16913465468) (lf 95118293082253) (lf 95118293082253)) (lf 106115288703145) (lf 1117015867454554312) (lf 3359023)) (node (lf 12550643867) (lf 1728707) (lf 123709958062240) (lf 3375457)) (node (lf 1026919682631049348) (lf 972891882211819716) (lf 139104127590573) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 106114751783081) (lf 5839151123) (lf 3187075)) (node (lf 44533509398537) (lf 4362510365) (lf 53332555767885) (lf 3350935)) (node (lf 10805797015) (lf 125908377215173) (lf 129757741859012) (lf 3457383)) (node (lf 22542605918217) (lf 1794243) (lf 131407143362735) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 3557187603) (lf 118761551708308) (lf 3293455)) (node (lf 12013707411) (lf 12953575611) (lf 69825364451415) (lf 3490121)) (node (lf 123705863938193) (lf 56630687948871) (lf 131407143526567) (lf 3187075)) (node (lf 10994736881380318609442) (lf 1695823) (lf 811059) (lf 105565196386356))) (node (node (node (lf 40134926016521) (lf 15301697636) (lf 40134926016521) (lf 40134926016521)) (lf 12416606375) (lf 999917878962077846) (lf 3227941)) (node (lf 5838659591) (lf 4362592305) (lf 140202699579599) (lf 3539285)) (node (lf 55528894275589) (lf 1646665) (lf 1007723) (lf 105562780467216)) (node (lf 15906250925) (lf 14966972559) (lf 8523849851) (lf 109964048269376)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 114912724066449) (lf 69826438225983)) (node (lf 112711552966797) (lf 516155) (lf 8255152219) (lf 3277107)) (node (lf 981886983818403986) (lf 55530505183301) (lf 1859683) (lf 3490145)) (node (lf 10846892702916925472774) (lf 972891882211819656) (lf 1957999) (lf 10469859356))) (node (node (node (lf 11074183301) (lf 16644636744) (lf 11074183301) (lf 11074183301)) (lf 11879702673) (lf 14698602707) (lf 3293443)) (node (lf 10035389090457605734408) (lf 8389140509) (lf 53332555702301) (lf 3473729)) (node (lf 14966546575) (lf 117111747289221) (lf 129757741613220) (lf 3178861)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 16040960177) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 12148170899) (lf 1761367) (lf 3522833)) (node (lf 7748434236364146507923) (lf 17114341567) (lf 123710025195735) (lf 3244363)) (node (lf 303139) (lf 127007486189767) (lf 130857387704486) (lf 3416479)) (node (lf 1532079) (lf 5436465167) (lf 2056403) (lf 116560312827956))) (node (node (node (lf 110510650499207) (lf 139653278580836) (lf 110510650499207) (lf 110510650499207)) (lf 12819161239) (lf 136903762043093) (lf 3375401)) (node (lf 14429642899) (lf 869299194036617376) (lf 9371954918371161194702) (lf 3473751)) (node (lf 99517413531813) (lf 57729796874309) (lf 2056427) (lf 117657408552976)) (node (lf 1062946280693858444) (lf 53331750412361) (lf 17114833147) (lf 125357211287616)))) (node (node (node (node (lf 106662426886276) (lf 2031811) (lf 106662426886276) (lf 106662426886276)) (lf 35737416622121) (lf 15101206729) (lf 1720444884026638398)) (node (lf 1216014783430647814) (lf 16845856923) (lf 16846151899) (lf 3506485)) (node (lf 88521223397525) (lf 55531042086981) (lf 1876069) (lf 3391845)) (node (lf 11342766215) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 11274616867))) (node (node (node (lf 1543577607) (lf 123159530176596) (lf 1543577607) (lf 1543577607)) (lf 12953460909) (lf 1744981) (lf 3416479)) (node (lf 7674638256168252850316) (lf 8388976669) (lf 68725718556701) (lf 3178821)) (node (lf 999903581216882830) (lf 8412634141899923931268) (lf 61029808365607) (lf 3244399)) (node (lf 101716705222821) (lf 7315497029) (lf 130857723101360) (lf 123156577386536))) (node (node (node (lf 2751537159) (lf 125359358771296) (lf 2751537159) (lf 2751537159)) (lf 3557187621) (lf 1540278906820018198) (lf 3375385)) (node (lf 99516339626117) (lf 1564859) (lf 140202833862871) (lf 3178833)) (node (lf 1351717) (lf 127007083520135) (lf 57731273498665) (lf 3383707)) (node (lf 401453) (lf 14027448519) (lf 1728691) (lf 126455917625396))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 104465954029718) (lf 123709622493385) (lf 3506473)) (node (lf 14429642887) (lf 869299194036617376) (lf 1585320401457348688) (lf 3178845)) (node (lf 125905424130181) (lf 12101532530700077023240) (lf 13429788191944845393964) (lf 16644177936)) (node (lf 7449485359) (lf 53331750395921) (lf 17114816699) (lf 16644571200)))) (node (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 5839167571) (lf 140204511576254)) (node (lf 13892722831) (lf 8389140539) (lf 68725987057755) (lf 3211583)) (node (lf 87971467575444) (lf 97926681115943859833552900) (lf 13134550210374361710628) (lf 3539301)) (node (lf 15503581351) (lf 1925325) (lf 16040911023) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 12953460881) (lf 186922681647172) (lf 3383707)) (node (lf 1812127763) (lf 69823350956079) (lf 69825498701915) (lf 3375433)) (node (lf 12953329809) (lf 56630151028807) (lf 13208337187768711561254) (lf 3359091)) (node (lf 828759099802173576) (lf 15906480325) (lf 1007715) (lf 15771959336))) (node (node (node (lf 4899020805) (lf 16644833376) (lf 4899020805) (lf 4899020805)) (lf 101167217918100) (lf 119311441649815) (lf 3490073)) (node (lf 810733704834072708) (lf 17114325167) (lf 17114603743) (lf 3391829)) (node (lf 55528894308389) (lf 8486466157489772093634) (lf 1621353597059530792) (lf 3539327)) (node (lf 368653) (lf 14966972615) (lf 16711876792) (lf 138550545711156))) (node (node (node (lf 1155085) (lf 16912449643) (lf 1155085) (lf 1155085)) (lf 16711622837) (lf 1008925627905638600) (lf 3244331)) (node (lf 18790662152) (lf 680003) (lf 123710025179297) (lf 3211615)) (node (lf 125906229436549) (lf 119310502125705) (lf 16980484301) (lf 105563585773596)) (node (lf 7449600047) (lf 12396644407632502292496) (lf 8389501021) (lf 13423370312))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 123709085573265) (lf 16980590828)) (node (node (lf 112710479126669) (lf 17047683198) (lf 112710479126669) (lf 112710479126669)) (lf 136901614280873) (lf 1794139) (lf 3178801)) (node (lf 14698127515) (lf 1859779) (lf 123709957996704) (lf 3408225)) (node (lf 1368103) (lf 7969930299079227113608) (lf 130307497500845) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 11879702697) (lf 14430150867) (lf 3227907)) (node (lf 10035244958226898321416) (lf 8389140533) (lf 68725987057749) (lf 3375425)) (node (lf 14966595739) (lf 117111478853765) (lf 129757741858980) (lf 3506535)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 140203773255855) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 11289668610479358230546) (lf 972894631594852500) (lf 3326223)) (node (lf 14161191059) (lf 140200686117051) (lf 69825364418639) (lf 3539273)) (node (lf 123708011454621) (lf 56630687883271) (lf 127008828350631) (lf 3219847)) (node (lf 1433773) (lf 5436465223) (lf 679987) (lf 12080144436))) (node (node (node (lf 4899282953) (lf 15772450916) (lf 4899282953) (lf 4899282953)) (lf 12819308711) (lf 999917328870719638) (lf 3326245)) (node (lf 1252047976952643590) (lf 175926223028272) (lf 14967038159) (lf 3359063)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 1941739) (lf 13087408144)) (node (lf 11611185293) (lf 16040714383) (lf 8389615707) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 15101206733) (lf 1720444884832075870)) (node (lf 774704907479523460) (lf 4228341811) (lf 6376087635) (lf 3375413)) (node (lf 1286173) (lf 55531042054213) (lf 6913040483) (lf 3514795)) (node (lf 11745435815) (lf 972891882211803272) (lf 69826438291535) (lf 16644276252))) (node (node (node (lf 13221666949) (lf 138551887888456) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 14430134419) (lf 3318163)) (node (lf 6493974569610265067656) (lf 3557138461) (lf 68725987057693) (lf 3506497)) (node (lf 855771900466610318) (lf 125907840311429) (lf 1892455) (lf 3309933)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 15906513073) (lf 109962437656616))) (node (node (node (lf 7305658333200028598407) (lf 16644751446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532083) (lf 52232641372183) (lf 3277079)) (node (lf 99516339626131) (lf 12953575599) (lf 140202833862875) (lf 3260747)) (node (lf 319523) (lf 113812943986823) (lf 127008761233574) (lf 3441021)) (node (lf 1925295) (lf 6375989319) (lf 2056371) (lf 117659824472116))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 104465954128038) (lf 123709622509769) (lf 3408169)) (node (lf 1237127) (lf 106115624272048) (lf 1843297) (lf 3490135)) (node (lf 125905692598437) (lf 12101532530700077023300) (lf 1941613) (lf 125353990062096)) (node (lf 1433647) (lf 53331750412305) (lf 16980599003) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (lf 26941189333009) (lf 14027399313) (lf 14093884496544365527102)) (node (lf 9731956871) (lf 1126004372998078618) (lf 14698569883) (lf 3522869)) (node (lf 86322065875085) (lf 55531042021381) (lf 59930430971941) (lf 3424613)) (node (lf 15503532199) (lf 1695949) (lf 13503584176538449985582) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (lf 11879686289) (lf 1531274456545771588) (lf 3449251)) (node (lf 7674638256168252850312) (lf 11658900732827557789724) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 10805813393) (lf 8412670172895966150788) (lf 61029808136231) (lf 3285391)) (node (lf 101716168319113) (lf 7315628109) (lf 130857723101360) (lf 125355600674856))) (node (node (node (lf 4899020807) (lf 126458870415456) (lf 4899020807) (lf 4899020807)) (lf 169328347856932) (lf 1540282755446259734) (lf 3408153)) (node (lf 117108525670533) (lf 17114325179) (lf 15101321431) (lf 3211601)) (node (lf 29140078370853) (lf 127008023109831) (lf 57731273269289) (lf 3408255)) (node (lf 7315267629) (lf 14966989007) (lf 137454121795762) (lf 12080472116))) (node (node (node (lf 900812293645844612) (lf 139653412798566) (lf 900812293645844612) (lf 900812293645844612)) (lf 104465551376534) (lf 136904298930389) (lf 3522857)) (node (lf 18790662152) (lf 106115221553312) (lf 193520556818524) (lf 3277149)) (node (lf 99517413499013) (lf 12101532530700077006856) (lf 16980484325) (lf 138548129792016)) (node (lf 4228243495) (lf 53331750363153) (lf 16846119099) (lf 138551351017536)))) (node (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (lf 35737416572945) (lf 6107603027) (lf 140203706269886)) (node (lf 11745222791) (lf 3959857181) (lf 53332555816989) (lf 3277119)) (node (lf 87971467575436) (lf 117111747322053) (lf 13134568226422339960868) (lf 3359079)) (node (lf 15503515783) (lf 1695939) (lf 17114718415) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 16644735060) (lf 10134560903) (lf 10134560903)) (lf 7084346957107568115856) (lf 186923151433796) (lf 3178761)) (node (lf 5570224147) (lf 1432179870104240174) (lf 53332690001999) (lf 3408201)) (node (lf 15100813457) (lf 56630687899719) (lf 13208364209916567142438) (lf 3391859)) (node (lf 828759099802157192) (lf 13758931085) (lf 1007699) (lf 16644374568))) (node (node (node (lf 40134925950981) (lf 138553498501216) (lf 40134925950981) (lf 40134925950981)) (lf 828761849185206420) (lf 999917878962176198) (lf 3522841)) (node (lf 954848892909928580) (lf 2089151) (lf 140202699612375) (lf 3424597)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 893035) (lf 85771570872336)) (node (lf 892973) (lf 16040714439) (lf 16711876792) (lf 139650057355316))) (node (node (node (lf 42333143965709) (lf 16913358972) (lf 42333143965709) (lf 42333143965709)) (lf 12953526441) (lf 1117015867454570708) (lf 3260715)) (node (lf 2293768) (lf 811075) (lf 123709622460577) (lf 3277151)) (node (lf 810742502202318980) (lf 119311039013061) (lf 16980484269) (lf 10469531676)) (node (lf 91277957943850287122137102) (lf 123709085573321) (lf 1711436586065690716) (lf 14227767363))))) (node (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 14027448465) (lf 2072812)) (node (node (lf 112711552868493) (lf 139654889193596) (lf 112711552868493) (lf 112711552868493)) (lf 136902151184553) (lf 6376104027) (lf 3211569)) (node (lf 120407060603027) (lf 1613893) (lf 1013431976446263456) (lf 3440993)) (node (lf 56628003282983) (lf 936859236700815496) (lf 139104127393965) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 13422649416) (lf 11074117765) (lf 11074117765)) (lf 106114751783057) (lf 14698586323) (lf 3252619)) (node (lf 10035389090457605750796) (lf 4362444829) (lf 53332555767837) (lf 3408193)) (node (lf 14966595735) (lf 125907571875973) (lf 125909249589412) (lf 3539303)) (node (lf 10920940892388331929636) (lf 1679437) (lf 9372022478413690945710) (lf 105564391079976))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 1482931) (lf 117112082825364) (lf 3440913)) (node (lf 10403111059) (lf 12953575599) (lf 12913153249393756520526) (lf 3162443)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 131407143297191) (lf 3375485)) (node (lf 1532077) (lf 6376005711) (lf 1666398938913718322) (lf 13087703092))) (node (node (node (lf 79791760605864921497911300) (lf 16644866148) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416508055) (lf 123709622509781) (lf 3309863)) (node (lf 1237139) (lf 106115691389105) (lf 17114587351) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 1958123) (lf 109960827043856)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 8523833435) (lf 117660629778496)))) (node (node (node (node (lf 1597575) (lf 1597547) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 123709085556881) (lf 1720444884832075838)) (node (lf 918828892453707908) (lf 16845889723) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 6241361933) (lf 46734143692805) (lf 15504023779) (lf 3539297)) (node (lf 96218610196615) (lf 745549) (lf 69826438291503) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 11879686313) (lf 14698569875) (lf 3326211)) (node (lf 7674566190327676371080) (lf 8389042221) (lf 68725718556749) (lf 3522881)) (node (lf 999903581619568790) (lf 125908377182341) (lf 61029942616135) (lf 3342701)) (node (lf 92919941079177) (lf 5436448781) (lf 15973843152) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 1540282755446358086) (lf 3293463)) (node (lf 117108525670547) (lf 140200686117039) (lf 15101321435) (lf 3293515)) (node (lf 417827) (lf 127008023060679) (lf 130857387475110) (lf 3506557)) (node (lf 128655344124076) (lf 7449731143) (lf 1859795) (lf 123157382692916))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 104465954128022) (lf 136904298930391) (lf 3424553)) (node (lf 14429642887) (lf 106115624272032) (lf 53332690051153) (lf 3539287)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 68726792429645) (lf 126453501706256)) (node (lf 3288719399) (lf 53331750395977) (lf 16980598971) (lf 12885778496)))) (node (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 35737416622097) (lf 15101206673) (lf 140204511707358)) (node (lf 96216999387271) (lf 4362559541) (lf 1126021967331868826) (lf 3178813)) (node (lf 720662262378037388) (lf 97926090784102505085681668) (lf 13134568226422340206660) (lf 3457381)) (node (lf 127004935774343) (lf 1679555) (lf 17114718439) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 12953460905) (lf 1531274456545771588) (lf 3482023)) (node (lf 7674638256168252833928) (lf 1564735) (lf 1826911) (lf 3342661)) (node (lf 12953329821) (lf 1630279) (lf 13208364209916567371846) (lf 3342703)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 15973613744) (lf 126455112319016))) (node (node (node (lf 1140924421) (lf 15033262176) (lf 1140924421) (lf 1140924421)) (lf 101716973625493) (lf 119311441748167) (lf 3424537)) (node (lf 117110136348821) (lf 17114325179) (lf 140202833862863) (lf 3342673)) (node (lf 55528357437477) (lf 118211393151111) (lf 57731139051561) (lf 3441023)) (node (lf 368677) (lf 16040730831) (lf 2040024) (lf 15772057652))) (node (node (node (lf 900812294115631238) (lf 2031723) (lf 900812294115631238) (lf 900812294115631238)) (lf 12953526453) (lf 136903762026697) (lf 3162411)) (node (lf 2293782) (lf 565315) (lf 193520556818512) (lf 3293533)) (node (lf 125906229502117) (lf 119310502125765) (lf 15906676941) (lf 92369446043676)) (node (lf 7449468967) (lf 12396644407632502292552) (lf 9372081034554964132026) (lf 139650862661696)))) (node (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 11215841098488869093392) (lf 5704933395) (lf 1148555359906676926)) (node (lf 13892968591) (lf 8389091381) (lf 68725718605909) (lf 3309887)) (node (lf 86321998758028) (lf 125907840344261) (lf 130307497681061) (lf 3408231)) (node (lf 1035923583082487942) (lf 1794255) (lf 17114718383) (lf 15301640227))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 119311307415701) (lf 3178765)) (node (lf 10134659219) (lf 1432213954964701230) (lf 69825498701911) (lf 3424585)) (node (lf 15101075617) (lf 47833655336967) (lf 13208364209366475784230) (lf 3252619)) (node (lf 876591) (lf 15906480269) (lf 1007667) (lf 138549740404776))) (node (node (node (lf 2751602697) (lf 139653010145376) (lf 2751602697) (lf 2751602697)) (lf 99517749035156) (lf 999917878962176150) (lf 3293467)) (node (lf 1237015) (lf 17114325167) (lf 14967070935) (lf 3473749)) (node (lf 55528894341157) (lf 8486430125394151096454) (lf 909419) (lf 92368640737296)) (node (lf 11879686309) (lf 13893165199) (lf 16711876792) (lf 12885450816))) (node (node (node (lf 9887797121271134789636) (lf 17046683755) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16711688377) (lf 1117012018962530504) (lf 3309867)) (node (lf 1270046982634954770) (lf 1614019) (lf 123709958062288) (lf 3318163)) (node (lf 1026915284316102788) (lf 119310502109321) (lf 15906480301) (lf 13087506460)) (node (lf 11879702695) (lf 14027448521) (lf 16980590828) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a444c33d089d 0x1c1a445c343097a 0x223e32b888d8e82 0x5d4130489189ea) (w 0x91c137489381a6 0x34c0b78260912b 0x22662f18610912f 0x10d244dc41b08a1)) (q (w 0x73a44ec5fd0b7a 0x1842162c2c5059e 0x1d2c38942cf8b7a 0x18ec3728454913f) (w 0x228e07d88a18ca6 0x1aec452c7530dc9 0x1d263a58748914f 0x22a627a85fd0e0a))) (q (q (w 0x282455c56f0952 0x17442a548ad841a 0x15d40168332915f 0x17b42ff84410886) (w 0x229432948b1884e 0xe9245ac4511167 0x110a45bc4d9099e 0x22ee2ff88b98b96)) (q (w 0x10e245ec5eb0bfd 0x1d4c3a848bf8836 0x36419284449183 0x20fc2ba88349187) (w 0xb0c16681ce918b 0xb3628685368587 0x1f643e484770f95 0x1f8c23b87e4918f)))) (q (q (q (w 0x17ac30148c98fe6 0x1b943a986d89197 0x216c09f87f2919b 0x23463a286c8919f) (w 0x404983930c82 0x1d4c38140018006 0x13dc320c7510007 0x2356466843a91a7)) (q (w 0x1cee31d873b0b8d 0x1baa46bc5d710b5 0x9ca46cc7230e72 0xb7413748db85ba) (w 0x237e3a586da91bb 0x15d429148e18e0a 0xe00186e491c7 0x1fda385c70d0e15))) (q (q (w 0xd3c23048e591ba 0x23a63a086dc91cf 0x13ca475c5bd0c19 0xc7422048ed91c2) (w 0x10de20d843691df 0x1a92478c35108c5 0xc7422448f38ea6 0x23de2ba860691eb)) (q (w 0x1b3a316c62d0c9d 0x70c1c9867f0dfe 0x23e6125825a8c9f 0x34400948fb81a2) (w 0x23fe1a8801291fb 0x1a060e186310d01 0x73a480c5c30a35 0x18c432849038bde))))) (q (q (q (q (w 0x24163a5868e8ca3 0x181a409c8130025 0x1c3434949078af6 0x242621d82550dc2) (w 0x242e38b87390dbd 0x13e2486c51b0876 0x634139490f91c2 0xb5616a81ce9223)) (q (w 0xb94479c8f30ea1 0x243e487843c9227 0x1762370c70d0dc1 0xc0447f4285850a) (w 0x24562b6860691ff 0x1c4448bc7530e39 0x246e2f386109233 0x10ea48ec5ed092d))) (q (q (w 0x19fc0e1491f8b8a 0x15f411785b88cff 0x248e16784509243 0x19b247ec0d911f9) (w 0xc8c29349258e96 0x24a62fa85d4924f 0x175a495c4090719 0x994099492d88ee)) (q (w 0x1ba63a086e8925f 0x1afa498c44f0eae 0x24ce38386bf8e82 0x24de27b893586e6) (w 0x16da49cc5eb0c2d 0x1cfc312493b83fe 0x24fe002867b127b 0x1b2a4a0c7410cdd)))) (q (q (q (w 0x24f61c98005127a 0x1754137828f0bed 0xa4c2fb4943849e 0x251e2e6861e928b) (w 0x9724a4c73f0d95 0x12fc227494b848e 0x1b6c3a586bc929b 0x254603781bc929f)) (q (w 0x146a24bc105092d 0x1904308495382b6 0x18be318862e92ab 0x145a318c24b0195) (w 0x256621a89578b82 0x1c4e31986db0e26 0x17524adc24704b5 0x22943a3495d849a))) (q (q (w 0x1bb638686ec92bf 0x69a47cc0cd11f1 0x9340e7496182b6 0x18ec38184f492c7) (w 0x106c4b2c44f0dca 0x129c21c4967894a 0xe942c381ce92d3 0x181c30185ed0bde)) (q (w 0x25b62b685ae92d7 0x9524b7c3e90b6d 0xb04177497182a6 0x25ce1f4896c8583) (w 0x148a4bac3790b6d 0x15fc1d249778aee 0xc042db85b107a6 0xde42bf85ae92f3)))))) (q (q (q (q (q (w 0x175c0e7845908f6 0x15ac2f885f3074a 0x99430e861907b6 0x25ee21984ed0602) (w 0x25f62db81e30b5d 0x25ec2ec497f839e 0x185a4bdc5470336 0x11642eb498188b2)) (q (w 0x11ac2eb44598c3a 0x16bc4be85889307 0x25d64ba85d6930b 0x25d40f183790b5d) (w 0x17cc1ae81cf0bae 0x187430c83db0ad6 0x17624c3c30112eb 0x112c0cd898704ca))) (q (q (w 0x11624c3c5470096 0x17cc0e7498984ca 0x25f430b81ff1317 0xd741e983db0b6e) (w 0x2624418884b08ee 0x25ec4c385d90bae 0x25ee2a3804b0602 0x9ec3f382a50f99)) (q (w 0xac43bd498784fe 0x25f40e781330206 0xd741ef83d307b6 0x1f943f887c308ee) (w 0x25fa4c6c5d70602 0xa943bc497f8206 0x1c0c27a84ad12fe 0x10644a285d492ff)))) (q (q (q (w 0x25fc31d86e5089e 0xe841e983db0266 0xc041b1835d073e 0x231a4a2c5f9066e) (w 0xf7c4a2497f854a 0x26344bf836306ba 0x994133826304f6 0x12c18084bf0336)) (q (w 0x175c4c3827f0a8a 0xaac3c849458a8e 0x25f40ff81cf0206 0x1b0a4bfc8810b6e) (w 0x263633986c38e1a 0xf6c4bf8267125d 0x11dc1ae83df07a6 0x9fc4a288410fee))) (q (q (w 0x175c2a3804b0602 0x251632a80fc925f 0x18e432e497f8c66 0x3f24c7c0fd0cbb) (w 0x1aa44c8c6350cae 0x9ec15287ca9327 0x265413f87e4932b 0x117a497c92f1306)) (q (w 0x25ec497499589be 0x265e09b82f4925f 0x10d2497c92f0bb1 0x23a43a64999861a) (w 0xc1c2fe843d1337 0x267629285270ada 0x189631386250009 0x1fdc313c27f0bb1))))) (q (q (q (q (w 0x177a4cfc97b054a 0x16bc1bc89a184fe 0x15b44a687e71347 0x18d4372874d0bfa) (w 0x10e436c86dd0c76 0x178c25283370b8a 0x56c4ce8844934b 0x23344a649a782a6)) (q (w 0x268a4d4c41b0872 0x18d43a685fd0ada 0x1f9c4d382550d22 0x15142a3834f134a) (w 0x178c15283371352 0x261c2ef4691894a 0x26a421984ed08f6 0x267c3488337094a))) (q (q (w 0x249436d4987925e 0xc342ab843d0352 0xe942fa81ce924b 0x16dc2d883b90af2) (w 0xac013811e8773 0x77c0e7817d0526 0x1fc43bd85d50772 0x66c2ec827f04c6)) (q (w 0xc042eb899d08ae 0x268e1aa85450a8e 0x8ec0a0827f05e9 0x1943b387e30f02) (w 0x24943f1476780be 0x7fc17649a58fd6 0x189c4d249a7840a 0x9440c289a30ece)))) (q (q (q (w 0x12942f182b1054a 0x24bc0ca899f0d22 0x171421c4691930e 0x1a3c36d82550ecf) (w 0x224644880fc930f 0x1faa4d1c2c904dd 0x54c0ad899d0c4e 0x12942a282a50d22)) (q (w 0x1a464cf85e3125e 0x14541b683e90b5d 0x1af43a685fd0ada 0x1b6c36e86330c6a) (w 0x26743da830d087a 0x9fc3d3463582a6 0x1a4436ec5d9054a 0x9ec3d24691832a))) (q (q (w 0x84433881a4933f 0x3f432c83b90c6e 0x98c13d85d50fae 0xd544cf80650336) (w 0x175c2ec847b08ae 0x151c0c284ed0602 0x24bc0ca84330a8a 0x24921dcc3630d22)) (q (w 0x9ec3d287d100ca 0x267e4a78370924b 0x6141dc89250bb1 0x1a444978195094a) (w 0x249613d85d88773 0x19407e49a58fba 0x26724d6c7c11357 0x18cc32a89ad0bc6))))))) (q (q (q (q (q (q (w 0x149c183843d0db6 0x155c1b849af894a 0x26ce03289449363 0x18d24dac27b0fa1) (w 0x19544d989ad0bc6 0xc3421e86db0c66 0x54c4d785d9136a 0x15142a383370772)) (q (w 0x25ec4978195094a 0x40c09743b98d22 0x259e25f89668c6b 0xcdc3e4834f0f9a) (w 0x1a441dc85d904f6 0x9ec3ee43b9925e 0x25ec34885d90772 0xbc1db83308773))) (q (q (w 0x24a621589288d23 0x15e42bb81cf074a 0x1944d8492f8aca 0x1f2418687d092f7) (w 0x26be3408736935b 0x9ba1d9c3b30bf9 0x24ba4d8c19b12c6 0x15e40cd89b104d2)) (q (w 0xe6c4a142698aca 0xbc00983310732 0x9a613485230a4a 0x19ba1cdc24704b1) (w 0xa3c2ea466f911a 0x19d631c8674911b 0x73a4a1c1030239 0x18e434a49b38206)))) (q (q (q (w 0x1a5649f81c28c73 0xe6a49fc56d0bf9 0x9ec4a549b582ee 0x26de49984f89297) (w 0x17f233dc67b0385 0x1b643a384390b7a 0x26e603283708e8f 0xdb2365c6cb0725)) (q (w 0x175a4ddc4f91266 0x20b44c0c5eb1302 0x26242ec49bd905e 0x73c2f7895c9313) (w 0x26fe2db897d03fe 0x1b0431b865901f9 0x270e2ab83711383 0x25ac0c887c100ca))) (q (q (w 0x221c440886b061a 0x125a4e2c3370602 0x27124e3c5f109c2 0xd3c2a389bd1312) (w 0x262444349bd86aa 0x15d429249898a8e 0x1a3c3a58654938b 0x15d434885229393)) (q (w 0x115c44089c5137e 0x26f44c485d71302 0x10cc2a285470602 0x227c35e4691869e) (w 0x247e48f82549103 0x96a347c68f0db6 0x8403a49818056 0x26f63a5868e9313))))) (q (q (q (q (w 0x1b02143c2870bb1 0x273632c89cb8e72 0x10ea4e7c08303d5 0x9ec1cd49d1929e) (w 0x3f444784f893a7 0x275e13d889493ab 0x10ea4ecc5830a49 0x161c30349db860e)) (q (w 0x17b42f783a5039e 0x98c2ea856b0b0f 0xd542a285d90602 0x115c2eb49dd8336) (w 0x16fc30849dd93ba 0x278646f865493bf 0x188400249e38876 0x24bc29249e58c46))) (q (q (w 0x25ec347886902a6 0x148a4f3c3370602 0xc1c1868869125e 0x18cc31b86c113ce) (w 0x1f6c07e86550cb2 0x194180827b04c6 0x21a418689c28c6f 0x177422d845704d2)) (q (w 0x66c3df80650c6e 0x12c19b8301032a 0x18241aa84330a8a 0x9a61a7882d0d22) (w 0x9a231bc6270fe9 0x3da134c3b913ba 0x1a46372863b0ca6 0x1b9431d865301f5)))) (q (q (q (w 0x19c639c86708d83 0x3f40d2892f8cb2 0x12dc30e88869387 0x151c19b844f129a) (w 0x16241df894293bb 0x10544be85af039e 0x188c35983190a26 0x20b43ba81350c42)) (q (w 0x17c070878f000a 0x128c00c806500a6 0x1a3c07e80f712d2 0x18cc32986d9130e) (w 0x277437286e70c76 0x6540cd82650f7e 0x20543d1887d0a8e 0x22cc22943bf8836))) (q (q (w 0x1754249812e8b13 0x1e3c2178107026a 0xc9c15183a50026 0x17c41687750696) (w 0x18cc32a80fd00ca 0xc1c1dd843b0db6 0x56c43485270a4a 0x99c13282630f7e)) (q (w 0x15140258301032a 0xefc0a9841b10fa 0x9a442789250fb6 0x41c13f87f4820f) (w 0x129c27a41078bb2 0x188606f8454877f 0x262a311c63904a9 0x278407b46338ad6)))))) (q (q (q (q (q (w 0x53c12a463b8872 0xee4083468f8296 0x195e3a08656820f 0xb9407b86e58d52) (w 0x22ce2f5861890fb 0x25aa4c3c41b1299 0xc040cd85af0aca 0x11ec1a583790a8e)) (q (w 0x10cc13481070bae 0x9fc3f3410789da 0x262e23b835c84d3 0x26ba4eec3011062) (w 0x18440fd85930572 0x272412a49af8c1a 0x172c30149c981fa 0xe844dfc3d3137e))) (q (q (w 0x12c225830106ba 0x27a6151878293cf 0xd2c23b883b12d5 0x41c2a2830113ce) (w 0x25ae2a3819b0bae 0x279e1a784771061 0xd5422b85870ba9 0x13b4180883b08f6)) (q (w 0x26fa131c2630a8a 0x98c23589dd1096 0x12c0cd896b13ce 0x175c08385450a8e) (w 0x4d409042638bb2 0x151623b85dc88af 0x3ea2c3c32f0a4d 0x9ec4ad496b80ca)))) (q (q (q (w 0x23f6025830111fa 0x23f44dfc3b9107d 0x228a47ec263020e 0x155c0d449dd80be) (w 0x4dc17549e782b6 0x98c08389be85d7 0x26fe080811a820f 0x27ae22a800309ed)) (q (w 0x2ca4e6c9cd01f5 0xcbc22449ed846a 0x27c603289e693df 0x27ce3d884bf0f81) (w 0x27d6214824f0ba9 0x1944bd898d13cd 0x27de08080ca931b 0xa8c3c749f9819e))) (q (q (w 0x25f411e8131026a 0x99413387f50b6e 0x1f6c140819b04fe 0xf4c1ef83b90bb2) (w 0x23f4131854707b6 0x175c4c1898a84c7 0x263c38743b98602 0x41c13183b891fb)) (q (w 0x1d4c33541078096 0xee6082811a84c7 0x17524c5c42508bd 0x1bea148c2930522) (w 0x1324149c39311a2 0x28610380a091a3 0x66c132845912e9 0x17642a3804b0602))))) (q (q (q (q (w 0x25d623c85d688b3 0x1b6a4c6c30d1319 0x25fe21d86db92fe 0x15d44fdc2a5110d) (w 0x263443587f70b5e 0xd74420882f07a6 0x175c237847508f2 0x24943ee85d904fe)) (q (w 0x116442f81950f82 0x12c1808337030a 0x140222cc1070a8e 0x19d40d3498d89aa) (w 0x27fe212844493fb 0x1462500c7530e21 0x1772501c2550b86 0xd2c23d4a0588d6))) (q (q (w 0x1940d54a0786aa 0x14dc2dd86149413 0x282e2e085368c2b 0x12cc45f4a0d88a6) (w 0x284623785da941f 0x18042e681df04b1 0x26405a4a1383c6 0x1d465008750942b)) (q (w 0x176a500c7410ead 0x143c2a64a1788ea 0x253e4a783749433 0x2606123898113a5) (w 0x286e21584cb08b9 0x2876075842d08c1 0x287e44d88cd0871 0x3d2510c4db0c35)))) (q (q (q (w 0x8cc17a40f58cba 0x289623c85dc9447 0x9c2472c0df11c9 0x204a513c0490096) (w 0x96c1cd80bf0056 0x22041b84a29848e 0x28b60f281209457 0x28be2c6858f0c9d)) (q (w 0x114a518c50f0a95 0x106c19e88bf119a 0x8a416081ce919b 0x1c52160c2f50466) (w 0x1c3438c47158e82 0x242e48585169467 0x22da500ca010e41 0x1c8a45bc7c70fae))) (q (q (w 0x26b421d47238e72 0x141a51ac3630836 0x13442834a378806 0x98c38e4a398806) (w 0x1c5e39c871684c7 0xbca38ec099041d 0x40c14a4a3b89f6 0x28fe165826c947b)) (q (w 0x146a4c5c4671315 0x40c08d4a41860e 0x29162ba86009487 0x962523c5c90c31) (w 0x165c30b4a498ba2 0x293620985b69497 0xdd2317c62f0009 0x1c7c29c4a4f80c6)))))))) (q (q (q (q (q (q (q (w 0x294e04c813094a3 0xb5252ac0950169 0x5ec12e42d585b6 0x295e104826c85b7) (w 0x91c44a820504e1 0x296e2f781cf14b3 0x1aba52ec50d0a71 0xb5444a46af8d62)) (q (w 0x2986013812094bf 0x298e19e850d0a75 0x1862532c2cb1129 0x28cc32d4a678c66) (w 0xfc02180ac9467 0x29ae023826c94d3 0x148a390c7410e41 0x15223a0c577063e))) (q (q (w 0x106c50f4a6d8a1e 0x29be2f1860e943f 0x187430d859f0c65 0xe4c4a486b494e3) (w 0x172429446b58632 0x73c16b861a9293 0xc344344a738c66 0x7940bf4a75905a)) (q (w 0xf944564a77804e 0x28602180a0915b 0x169a2fbc56b0bed 0xc041b045a78ace) (w 0xd6e180835a86c3 0x14421afc30106bd 0xc041ae4511860a 0x10c6181843086bb)))) (q (q (q (w 0xcc219ac2ff0669 0xbfc199433185fe 0x299613b8a648667 0x15c22b9c55d0ae5) (w 0x5340c545718aba 0x9160a782448317 0xc6218dc2f70635 0xbe41a3431985ee)) (q (w 0x5960a58164868f 0xc5a2cac55f0b29 0x157c2c9431785ee 0x59e0a581668b27) (w 0x26020b4c14b02d1 0x1544531498184f6 0x25e60e4897894c7 0x28ba458c3a31161))) (q (q (w 0x18ac0024a2f8abe 0x1631480048c57 0x70a314c6770385 0x19f40e146778cf2) (w 0x7f634181fc8387 0x91233cc6890489 0x1b1c1c942458d16 0x1a0e36483928cfb)) (q (w 0xe4a344c6cd0725 0x1b441c9468b8d9e 0x123e378848e8727 0x7f22e3c73d0b8d) (w 0x1d4c24741fd8ea6 0x171e3a585c6891f 0x196a324c7390c91 0x1ac4330465b8e1a))))) (q (q (q (q (w 0x192e358864a8cc3 0x19f2314c7430c51 0x1d1433b467d8e86 0x1a0e3a286828cef) (w 0x1ae2331c73f0cc5 0x1cfc33c46b18e7e 0x1639a80048cf3 0x1a220e1c7350385)) (q (w 0x1bfc32146898e6a 0x197e37f865e8c87 0x18aa35cc6ff0ded 0x1bfc345462b8dfe) (w 0x1a8635186a08d17 0x1992322c6a30c89 0x1a8c33446658d46 0xe761ce80128cd3))) (q (q (w 0x4a181c3030025 0x203c00942ff85fe 0xc0618080128d47 0x4a182c3050025) (w 0xe8c0094397872e 0x1b1e3d580128747 0x4a364c8090025 0x1ffc00946cd8ff6)) (q (w 0x1b463f080128d9f 0x4a378c8170025 0x200400946f79036 0x1c3640680128dff) (w 0x4a39ac8050025 0x1d9400947398f8e 0x4e3bf80128e7b 0xe92008c0110749)))) (q (q (q (w 0x3c1d2400b8016 0xe964d88272801f 0x280a39fc3991161 0x44409474382b6) (w 0x1d1643c800b001e 0x1d2e20983270719 0x16ba3a9c1950a99 0x96a3b2c577081a)) (q (w 0xcf43e9477f8b9a 0xcfc31247ab8f92 0x1f1e22884550846 0x1f8615282ab0ef1) (w 0x9623fdc40309fd 0x29dc09047ff8056 0x107c20e893c9003 0x20264f0843c900b))) (q (q (w 0x203e253880d81fa 0x193a40bc9b706e9 0x10740ab81f50516 0x10e40d681ab05ca) (w 0x195c46f86710d52 0x206e07e86550cb2 0x1192458c8df0879 0x78c48149b1896e)) (q (w 0x1a520f1c6070c06 0x186a34ac1870312 0x79c0bf49b78bd6 0x173412c825b0056) (w 0x73a4f0c6070c06 0x246a113c231044e 0x172c23042318976 0x9261248a3c9237)))))) (q (q (q (q (q (w 0x280e2c584b70c2d 0x40412585ed0529 0x2644098745039e 0x21404180950136) (w 0x21e405b80b50102 0x137c215849694f3 0x102c3a24a7b8bda 0x19453c882b0802)) (q (w 0x3a40654401809e 0x334080824b085a 0x394002864c8197 0x29e632084f48c9b) (w 0x29f624c84bb0462 0x91c13b80f11345 0x2a0624c843494ff 0x1264541c4bb09e9))) (q (q (w 0x2a1e13b839a950b 0x180a544c4dd0e89 0x70c34c4a8b8bde 0x12745414699856a) (w 0x2a361de808e9507 0x2a3e3b181350ef5 0x1d12548c0d70885 0x117c549c4e509be)) (q (w 0x109423488ef01e2 0x3c00886d0952b 0xc341ba4a978016 0x1c405b4a9980ca) (w 0x1ac52a4a9b8102 0x2a7616882f094ab 0x1e7a54fc27704dd 0x52e0a581510a32)))) (q (q (q (w 0x13e2478c0ef11e1 0x5d40f54aa1894a 0xef4014833282eb 0x2a8e06b8121088e) (w 0x204a552c4690885 0x2a9252aca9b14aa 0x2a9e06b8aa5884a 0x2aa607480ef1025)) (q (w 0x7c60f881f30c1d 0x2aae17d82f70869 0x97a556c58b0b69 0x3c42304aaf848e) (w 0x19f439585729563 0x18a43424ab38aba 0x19f436942218442 0x117255ac3f90da7))) (q (q (w 0x7542b94ab7869e 0x91c13b825a9573 0x1094234845e9577 0x1c7616c871c957b) (w 0x25ea55fc2dd136d 0x1462560c2f905ee 0x19e433d4ac38ac2 0xb2c176428d851a)) (q (w 0x14342e3467984ee 0x15bc18987128b8f 0x2b1e01c853a958b 0x2012564c05901f9) (w 0x2aac21c843d0626 0x2b2e1e885369557 0xdc5634acd879a 0x2b3e2868516958f))))) (q (q (q (q (w 0x9d2568c3eb0d95 0x17343014ad381e2 0x1a043974ad584be 0x183255cc55d1572) (w 0x184256bc5630abe 0x145a56cc2b90bd2 0x143456343b5876a 0x2b76212844695b7)) (q (w 0x183256fc06506e5 0x2b8626084f70792 0x2a7a561c55d1585 0xfac1b94a9f848e) (w 0x2b9601782fe95c7 0x2a8a573c3f506e9 0x1094548813508d2 0x2f605e84389547))) (q (q (w 0x2c008800f0d91 0x2bae2b885fc95d3 0x239a576c5970c3d 0x3da577c42508d2) (w 0x19c40d54af18cb6 0x24bc0d64af38cb2 0x153a57ac0fd125f 0x16ec5704af78b2e)) (q (w 0x109406b844695f3 0x20064008aae95f7 0x2a5a57ec2b70c21 0x1ccc2c947f18fe2) (w 0x2bfe2f4860e952f 0xf9a580c57d1179 0x26c203859906aa 0x4418043e789ca)))) (q (q (q (w 0xea41d6889c9607 0x29c411982f0960b 0x15c2583c2d1026e 0x164a584c68b0e5a) (w 0x15b42dc4b0b8e6e 0x2c3e44780fa961b 0x2c4610982190cfd 0xb9415482bb0c9d)) (q (w 0x166c0cd854a9627 0x19e41198a70962b 0x3c37f46798596 0x212e42580110016) (w 0xbb2163c2c705d9 0x2c6613b8b178592 0xdd41fa81350ee5 0xc1c0d088011382))) (q (q (w 0x11a4415806515f6 0x1e3406b84250886 0x129441e884d095a 0x13dc49983749003) (w 0x2c6e09a8a549267 0x84420a8b1d8196 0x20aa58fc21d0ee6 0x2c8e58f8b219356)) (q (w 0x2c9627c870f0cba 0x2c94593c2ab0f19 0x2dc5348988964b 0x15fc0f5498994ee) (w 0x26240e787450106 0x4c408180990136 0xb7409a812f04ea 0xfbc468848501e2))))))) (q (q (q (q (q (q (w 0x21dc0d08b1f1056 0x91c426881110f2 0x1dcc10884b7110a 0x2c9c1e383e9043a) (w 0x26ca4c4c84d164a 0x295409782350456 0x17c3b98415026a 0x21e44c780cb01e2)) (q (w 0x1e3417282b7109a 0x29a638786af0556 0x1c3c32e8b21096e 0xa6c33b4a7789f2) (w 0x2c9602f83f90daa 0xb9415fc69d057d 0x19c414d86ab0386 0x26ca34ecb250356))) (q (q (w 0x4d452a812f046a 0x173c2a446ab90f2 0x26ce1a7859708ca 0x1dcc592c05f1035) (w 0x204443b87a10d56 0x1a72594c84d01e2 0x61459481ed0552 0x32c07882dd04ea)) (q (w 0x12dc12388770f42 0x20f453b83c707d2 0x21344158885154e 0x1aac0f686768d3b) (w 0x132406580f10df6 0x12dc42688770f42 0xaa415b83c707d2 0x1dcc35382e50536)))) (q (q (q (w 0x1a741c783f3158a 0x29dc4268aa7107a 0x5d234ecb271056 0x73c040857f046a) (w 0x26c08188130e8a 0x4c409780950132 0x3c416e8135090a 0x21e443b88d10196)) (q (w 0x12dc442884d1022 0x1dcc5938a77078e 0x29dc34e83ef07ea 0x1e320bac8671312) (w 0x197442682ab1646 0x1a760ba84f50e1e 0x13d442684e714d1 0x20ac032898e8df7))) (q (q (w 0x1c3c34e86fb11a3 0x5d6442817509ea 0x2b1434ec29b0c9d 0x1c544ac46fb8e0a) (w 0xea42fe874d11d2 0x1bec27c8ab50ade 0x1e844158abd107a 0x1bee2f1881110ee)) (q (w 0x130440b830b0d39 0x193c03283ef0976 0x87410982190df6 0xa6c40888770f42) (w 0x1a7625d84c1096e 0x1bea38acb251569 0x1a9c17282a90576 0x20f438a83f3158a))))) (q (q (q (q (w 0x20ac5348abd09f2 0x12dc40888770f42 0x3c434e84bb0982 0x1944ea46fb909a) (w 0xfbc4c98b128e2b 0x1a7437d80650e2a 0x1e8426084bb01e2 0xa6c426881110ee)) (q (w 0x1bee17188988d3b 0x4ac40980d3022d 0x2a4c04280af012a 0x1dcc5348415026a) (w 0x13c032805f1056 0x1e3437d898f0196 0x1c3c38182ab1182 0x20040ba869d09ea))) (q (q (w 0x45e3f98867109a 0x1e32095c30d1019 0x1294256883d154e 0x1a762e4861e82eb) (w 0x2bdc4d9854904d6 0x2aba135c34f0b2e 0xc841c38021003e 0x6743a288130812)) (q (w 0x10ac2a4854d0b32 0x3c423285cf085a 0x9aa00fc34f096e 0x1dca135c88509ce) (w 0x84410e85b9082a 0x1dcc04084568df7 0x694409805f01a6 0x32c13a8185033a)))) (q (q (q (w 0x1bec17282b701e2 0xaac2b685150f1a 0x1d2413585e30bfa 0x1c3c38286af0cea) (w 0x1fcc123801f09ea 0x20ac0ba855310e2 0x25ca00fc8670aae 0x7c08b41758b16)) (q (w 0x2aa422f401f909a 0xd440798460822f 0x204c068844284d7 0x115e21288c304d6) (w 0x17ac58082d50c35 0x1bee46f843a8a2b 0x20f43a6c42508c9 0x1b141b98a99066e))) (q (q (w 0x219c2ab84ef131e 0x200625b882b00ca 0x14ea474c93509f1 0xa643c649358312) (w 0x23a41f7864f1546 0x1e842128465066e 0x219c2ab881110ee 0x1dcc10c821300ca)) (q (w 0x267c21a4959843a 0x117c2318419066e 0x20ac41e8483061a 0xaec153867e92e7) (w 0x26264c982e50572 0x1dcc3458aa30f1a 0x256438a83f507de 0x12ec078880112e6)))))) (q (q (q (q (q (w 0x12dc28a88850982 0x21e443b87a109da 0x7c44187f31022 0x20ac03288670aae) (w 0x232c4414515909a 0x1bcc14c84b48e2b 0x6a2400c67d0c9e 0x256633a8275030a)) (q (w 0x25ce24e8aa30f19 0x20061d583eb1002 0x20044cfc8fd09ed 0x204443b87a10866) (w 0x84c10c821d0ee6 0x20063f9882b00ca 0x17a44c7875b0c21 0x24cc1f5864f0572))) (q (q (w 0x20f42518499061a 0x1e8410982191002 0x219c2ab881110ee 0x1c54442882b00ca) (w 0x262425a48018fe6 0x19433e868b0de6 0x21dc3d0843312e6 0x77428e46f39022)) (q (w 0xb9415c82b502ae 0x19f434b89910d52 0x20f42538499061a 0xfd41f587730de6) (w 0x1c3c38d84f70756 0x21dc1288801131e 0x19443385571022 0x1fcc38a88851056)))) (q (q (q (w 0x14760328890856b 0x10d234bcad90c9d 0xad444846f3883a 0x19400f884d0a2a) (w 0xb4c0e742b59056 0x295411a822b0d56 0x145643c8415026a 0xaec0ed800100fd)) (q (w 0x191c17280ab0152 0x17c10e89910d52 0x18fc06585150ee6 0x128c253867d0f1a) (w 0x12dc408887709de 0x20f407884bb0982 0x32c28a4001952a 0xebc088407f81e2))) (q (q (w 0x193455a80bb0153 0x198438280f709f2 0x2aac37188df0cba 0x17c3b9807f0f1a) (w 0x21dc3d0805900a6 0x4461b1884d1022 0x1fc189880f0f19 0x204443b8773156a)) (q (w 0x87440d41db86c6 0xc8404483c0875f 0x204c31fc57b0a2b 0x15342cc819d0e8a) (w 0xd3c23285cf0a92 0x29ec1d7855310e2 0x21dc3d0878d0196 0x2a5441e80f11022))))) (q (q (q (q (w 0xfcc34589891106 0x27541f481db043a 0x2a5441e80010222 0x1e8425b84c10976) (w 0x6426881110ee 0x2c72088c46908ad 0xebe3c681db8422 0x8ac22bc9030c09)) (q (w 0x2a4c200857b0cfb 0x1fc53d813503a2 0xadc15c82bb0d32 0x1c3c35783af05ca) (w 0x21e443b87a104a2 0x1e3402f8773082a 0x230430943af9106 0x17c0ed87728d57))) (q (q (w 0xb94479861283b7 0x15ec11a867c9003 0x29ec09a8a930802 0x1dcc43c82b700fe) (w 0x76c400407f80be 0x10541d784f70792 0x1e3403f805f0ee6 0x220c088883d094e)) (q (w 0x84c10c869683b7 0x1c0c35788c105ca 0x76c55a84f70e1e 0x128c253878d00fe) (w 0x204443b87a10932 0x44441e83631106 0x107c326407f80be 0x1c3c32e843901ee)))) (q (q (q (w 0x1fc27a870511be 0x20443d0805900a6 0x7c38a88850002 0xad4088883d0fe6) (w 0x2b2203fc867109a 0x2c7c3c641db8cba 0x6140ab81a4875f 0xaec06f82750d32)) (q (w 0xb9407d82b70572 0x1006357865d0cea 0x78a33ec5ef0c09 0xfb43b98b1d0456) (w 0x100438784f707d2 0x944253878d075e 0x220c43c88770f42 0x2244088883d048e))) (q (q (w 0x2ad44698696875f 0x100610e82130432 0x1a040c281571385 0xadc15c82bb04ea) (w 0x1aa417280f10726 0x126425184011322 0x91c40888770f42 0x20f403f83af1122)) (q (w 0x221443380010222 0x1fcc426801f0e2a 0x29c2000c2b506c6 0x272c1ba401f858a) (w 0xb14533407f8cb2 0xdc2088c2330452 0x29fc42642b58622 0x35c55d40018002))))))))) (q (q (q (q (q (q (q (q (w 0x100613181a8875f 0xbc234cc56d1559 0x2ada40dc23b0276 0x1172448c469084a) (w 0x8240e749038692 0x17242f7854d0a92 0x24ce30386030afa 0x25ce1ff84090e89)) (q (w 0x22624c4c9070e89 0x2494000498f94f2 0x264651980fc8003 0x9ec1cd898102fd) (w 0x264e4c982e49367 0x270e0e7857d0c01 0xcca519c00f15c9 0x17242a54a558016))) (q (q (w 0x1522533c5970c2e 0x165c08386170b92 0x12ec3454a6794ce 0x12ec3654a698982) (w 0x10745404a778982 0x1aae355870294f3 0x2a06212846b0885 0x25ea551c65301f9)) (q (w 0x2372553c9cb066e 0x129427a4aab81e2 0x2abe25684f4955b 0x2ade1198229039d) (w 0x4e06b80d90025 0x2c0a55ec23b05e9 0xc021a8c34906a2 0x10944614ac581a2)))) (q (q (q (w 0x2c062f085fc95b3 0xe2a009c0d10025 0x1442581c06b082a 0x8c1c145118ad2) (w 0x3442224b138716 0x2c7e4708438963b 0x1ffc12d4b2389ea 0x2c96460860e8fff)) (q (w 0xc0a594c4710bad 0x19743934b2b885a 0x13d4320860c965b 0x2cbe2f1860c8c83) (w 0x1862555c2471555 0x8ac31981cf05ae 0x1944cf4b31846a 0x261259ac3f51667))) (q (q (w 0x21409049858b3a 0x2ce62bd88bc966f 0x2cee11580990165 0x2b259ec0d704b5) (w 0x2cc42db40ad812a 0x2b9e0308ae69663 0x2cfe185856f0a2d 0xdba5a0c3bb0665)) (q (w 0x2b3427b436f866e 0x1c643708434959b 0x15bc189889c9687 0x14da44ec74911be) (w 0x2b345a2c3c9078a 0x16563988594959b 0x1cc605a801d0165 0x152a0b2c1d902c9))))) (q (q (q (q (w 0x1166304854908b2 0x23a5a3c3f509ed 0x7605980b5003a 0x2912047c3db06c1) (w 0x165c0884b498bda 0x2d2e2bb85b88223 0x2d3627a800308a1 0x22cc17685ab1179)) (q (w 0x22ce2be86068b57 0x12c1048547033d 0x117c1ed835e969f 0x288c16282ee96a3) (w 0x279435983189447 0x2d4e04180b68633 0x14925aac427088d 0x226a5abc57902ee))) (q (q (w 0x41c2a54b59914a 0x143c2924b5b8a92 0x2d7e287852296bb 0x118252bc20b14ad) (w 0x29ac4eb4b61884a 0xc3421e4a6b848e 0x2d9619e845496c7 0x13d25b3c047033d)) (q (w 0x143c5ad495592aa 0x384071862e96d3 0x2dae36583930f8e 0x2db622a88d90a6d) (w 0x11025b7c3070881 0x11c42ee4b71884a 0x2dd645886bc96e7 0x187430d8a570c65)))) (q (q (q (w 0xc344864b7785aa 0x229448b8a0c96f3 0x2dee0ff819e941b 0xb6a5bec90b0875) (w 0x3cc5b04b7f81a6 0x11b420985069703 0x121c24684389707 0x2e1628785d4890f)) (q (w 0x110a578caf10d25 0x3da5c3c441005a 0x2e2e2538b899012 0xefa5c6c4a70879) (w 0x167c30e43bf897e 0x104c23684fe971f 0x35419284489723 0x2e5620b85049727))) (q (q (w 0x4c21a5c34b0a91 0x135c30e409f813e 0xf6409844d78b3a 0x79c0be43d98a0e) (w 0x5c414182608a0f 0x14862908446972f 0x27a5ccc3230889 0x104c589409f89b2)) (q (w 0x13a430e4b9b869e 0x160c45e4b9d8b3a 0xbf417b8952917b 0x27f64fe871a973f) (w 0x11825d0c6390e35 0x117a5d1c45f07b6 0x19b40d64ba588d6 0x2ea610e82e4974f)))))) (q (q (q (q (q (w 0x175a5d5c1450a09 0x12422f4bad88de 0x10942358baf88ba 0x2ece07784649763) (w 0x14225dac04708c1 0x4e42814bb7881a 0x2eee276847a9773 0x2da222cc59708b1)) (q (w 0x12dc27f4bbd8b2e 0x15d42bd8332977f 0x2f0e03080fa9783 0x10945e2c46911dd) (w 0xd5e1ab8464978f 0x23c25e4c3ff0719 0x10a42214bcb89aa 0x19f62ba867c979b))) (q (q (w 0x14025e7c50f0a4d 0x132c48e4bd189b2 0x2f4e2e585fe923b 0x234c3094bd58882) (w 0x2f662f58a4497af 0x10445edc085016d 0x2f7e2ce85b697bb 0x26525b8c32316e1)) (q (w 0xadc13a49958856 0x2f8e215845e97c3 0x141e29385070a45 0x15e42954be58b9e) (w 0x2fa60ca827097cf 0x14925f5c1e502f9 0xb7413a4bed8af2 0x2fc613c825a97df)))) (q (q (q (w 0x6142c5894717dd 0xe124a3c53b0a6e 0xeec19a438580e2 0x261219ac3831626) (w 0x1b3a4c2c3950806 0x20ec007800b0022 0x18cc16b82489077 0x8d411581cf0493)) (q (w 0x117c1ac8b2a97e7 0xd0c4c34b2b88c6 0x2fde23a85d697eb 0x2fe625285e31151) (w 0x62a5fdc02f02f9 0x62e29b853b03ee 0x2ff625285e30c81 0x115248ec42b1239))) (q (q (w 0x236619e8a6311b2 0x264e02f821d1325 0x2b625ffc9250f41 0xc3428d4ad988d2) (w 0x63416c82729803 0x28c60cd8a309807 0x1142602c34f1431 0x17c07e48eb91d6)) (q (w 0x27660bb89d8980f 0x1192604c3bb0661 0x26c2605c61f0b96 0x12fc30649b1866e) (w 0x129445f4c0d8bc6 0x304606f8464981f 0x304e2a583dd06b9 0x1e8260ac323088d))))) (q (q (q (q (w 0xa943ca4c1784fe 0x176460b879717fe 0xa042ec47978f42 0x52e48a814a982f) (w 0x1a3439d85e10c05 0x106c0a8814f0d1e 0x2ffc3ca87970f46 0x279c47b879e829f)) (q (w 0x1945ff8795029a 0x53623b87990f26 0x23dc3cf85570295 0x1e4c0a6866d113e) (w 0x175c23b87990502 0x1e8c0a7879b0bb2 0x172c223414b8f2e 0x53e1ea8508829b))) (q (q (w 0x1e820a8c3ab0969 0x11cc284414b8296 0x16f44a6468d8826 0x28f23cbcae1078a) (w 0x26ac3cc479b849a 0x175c0a5879d08e2 0x305c3c986930cb6 0x52e5ff87950d1e)) (q (w 0x16c42dc83d70b4d 0x15ec20685b887af 0x52e0a587a08d1f 0x2e92349c27b14d5) (w 0x11b45e54793884a 0x1e662348b708f2b 0x26123cec4af1139 0x9dc160479f8742)))) (q (q (q (w 0x1e8e2ab8a988f43 0x1de03b800700f1 0x1dca03cc4af1609 0x204a039c7bd00e6) (w 0x2a1a44ec7bd00da 0x128c1c9498582d6 0x14344a94a3d8932 0x2b542e5852092a7)) (q (w 0x148606b86030c0e 0x1684519c0111465 0xccc0d9837d0b6e 0x73c01783bb02fe) (w 0x79c221844704b6 0x172c2e685ef0bda 0x180c56a86070ad6 0x58c12a41b381ae))) (q (q (w 0x62402981a88ad7 0xc660a5831894d7 0x15f454cc2350b71 0x1a46348889a95ab) (w 0x1492582c5ed0c05 0x2dc62ba8a450b92 0x181a5d2c5110ba9 0x23242eb4bcb8776)) (q (w 0x25be2c5896e97ff 0xcf421180e108a5 0x9545d0851a9833 0x1414209847e9743) (w 0xb7430d4c1b8a06 0x307e19e8536983b 0x21945744c218a1a 0x104c23984fe95d3))))))) (q (q (q (q (q (q (w 0x309607084509847 0x113c07083431279 0x114a49ec14b1136 0x3645624c27867a) (w 0x12bc1d98434958b 0x23621d9c74911be 0xd6c02648d981be 0x15ca106c20d0b42)) (q (w 0x170428d851703b2 0x2c008873c9853 0x140a39ec771001e 0xc44d414f829e) (w 0x1412001c4a509e2 0x119c2204771881a 0x30b644f87429857 0xe125f8c24717e1))) (q (q (w 0x130c3064385864a 0x13143274c2f8bce 0x111a618c14b0986 0xeac27a4c338b9e) (w 0x52c4d74c3589ee 0x28be0a58a2e935f 0x279234ac14b0d29 0x52c00249e58296)) (q (w 0x20160a58804800b 0x1892317c14b0c5d 0x52c31546258296 0x19fe0a5867e8c57) (w 0x19ea340c14b0d01 0x52c314467b8296 0x19de0a586768c53 0x1f1a0e1c14b0385)))) (q (q (q (w 0x52c32647c78296 0x1a5e0a586968c9b 0xa32327c14b0c9d 0x52c588428d8296) (w 0x8860a582209623 0x2daa55cc14b1571 0x1a2437a414b8296 0x19fa0a8c1510deb)) (q (w 0x18943994b6b8c56 0x25341e7833f0b26 0x86c32747339112 0xf94058421b956a) (w 0x30de2be81e50b66 0x16ca61cc5a70b65 0x18f261dc1e703be 0x2c8a033c06713ca))) (q (q (w 0x184a31ec4b90932 0x14345bc4c3d897e 0x2c007873496f3 0xe4a61fc8590022) (w 0xce41b64c418c5e 0x3ac22f4c4387d6 0x15d42dc4c45885a 0x47c0928120988f)) (q (w 0x4960ad8254823f 0x31260dd80210371 0x482625c5cd0bfd 0x28ac28b41e983d2) (w 0x70e0e182be9457 0x153215fc2790735 0x258a0cbc19706b2 0xa04139826f031a))))) (q (q (q (q (w 0x31361848c4092c7 0xa52627c0d9088d 0xd72628c5c90ba2 0x56c0d64c538082) (w 0x152c025854898ab 0xd1a62bc5690ace 0x2eca1a3c6cb0d62 0xc1c21e46b186b2)) (q (w 0x9b45b3826e9767 0x27f64fe851898b3 0x91c54f8b6704d9 0x2d9e2ec8878953f) (w 0x2d9e5b3827f10f1 0x2c2a62dc46f1341 0xcdc3104b0b8d02 0xb4198462184ea))) (q (q (w 0x14945fd852298bb 0x15a42b281c918bf 0x216420b85ae98c3 0x15a42b2856716b6) (w 0xb4060830098c7 0x8f4631887898cb 0x318e0e68b670392 0x159c42c8b5b10f1)) (q (w 0x11e41ae48598ad2 0x6c42ef8c6788de 0x21e42a58c570a92 0x318c2b483a10ace) (w 0x109461541b190b2 0x15a62128b868743 0x21e22efca41088d 0xa843404859982e)))) (q (q (q (w 0xb3c4444a41852e 0x46a615c8a51182 0x1a5262bc11d004a 0x29da631c2410486) (w 0x56c57a4c698c4a 0x3184032886518d7 0x1554108827b0fae 0x20a43dd81b110de)) (q (w 0x15942b385af082a 0x7345b381c9047a 0x193a0d8c8590bb2 0x163c33d41c98552) (w 0x6c60d88878839b 0x6b23ddc2dd1441 0x12c5da47d780ca 0x216634087369053))) (q (q (w 0x2972432c04b06bd 0x16c2437c96104c6 0x6c60d885650ace 0x159621d83151279) (w 0x159e0c5862b0ccd 0x307a43cc49b145d 0x1ba439088890b82 0x258625f8c0d0eae)) (q (w 0x220628b888106d9 0x266e2fe899b1331 0x10ea52ec04506bd 0xb241794b67861a) (w 0x2a7e13b8a9e976b 0x145a630c2b70461 0x18320b2c51b02ca 0x140228bc4c10b1a)))))) (q (q (q (q (q (w 0x2daa636c4d508ce 0x127c3794c6f83a6 0x130c22746f3861a 0x1caa638c33d0842) (w 0x1a5429d472b8c52 0x55c10c81ac98e7 0x86636983fa82af 0x10a412780e713f1)) (q (w 0x57418a851a87f7 0xdd41d884f88da7 0xed427c49f987de 0x2bfa1dac3ef0616) (w 0x11b44c64aff8572 0x31d605e864c931b 0x31de07e80590c55 0x189263cc06506e9))) (q (q (w 0x38c3174c7b8846 0x9f41794c7d81c2 0x320625184f898ff 0x320e15d82b90cfd) (w 0x4c263fc2c918fd 0x106c1d94c858142 0x27be06a89ee990f 0xcc22ddc5bb0a71)) (q (w 0xfb432740238046 0x14c07180f89913 0x323626d8abe9917 0x158c0e082450e75) (w 0x916245873a8383 0x122e49e83431595 0x131422783cf165d 0x70424586ca9597)))) (q (q (q (w 0x229420d80050c4a 0x104c23e4005922e 0x2e520e0c389070e 0xb7430e438989b6) (w 0x372245c59709b6 0x323e55d8a870056 0x6a2648cc7d1479 0x1784306403b8076)) (q (w 0xd9c18c4c938c0a 0xd9c35a4c958032 0x114c07c83cd0032 0x10ec1d8889b090e) (w 0x1f721b3c41b0872 0x7742b946b591ba 0x15ce3978572992f 0x310264cc1571905))) (q (q (w 0x9d264dc30f0672 0x6c452d4c9d8ba2 0x327e0ce854c94b7 0x2bf62f08afd04dd) (w 0x32860d882c304dd 0x1d0a2f3c5e70725 0x2540264c97992e 0x17a414586109947)) (q (w 0x32961e284f68bd3 0xb52653c59714d9 0x15d429542d58362 0x32ae0fc80929953) (w 0x326a64bc72f192d 0xea64dc309067e 0xcc0d4403b806a 0xee01d8453006e))))) (q (q (q (q (w 0x14e25f5c02717d5 0x14e612182410d2a 0x152a656c2530e75 0x148a657c50f0b2e) (w 0x6c41624cb18b92 0x73e0d881ce858b 0xe92161c1b10585 0x6c416043a58362)) (q (w 0x1e860d887a08583 0x297a539c1b114e5 0x6c40054a5f8362 0x78e0d881e28017) (w 0x3a113c1b1044d 0x6c4008400f8362 0x24ce0d889328023 0x7a4e1c1b11385))) (q (q (w 0x6c452a401f8362 0x2ade0d88ab694ab 0x288a598c1b11661 0x6c40884a238362) (w 0xd460d883508223 0x2fca5bbc1b116ed 0x6c422b4bf38362 0x28ce0d88a3288af)) (q (w 0x15c20d8c1b112c5 0x2c39c41dd83ba 0x32ce076827292c7 0x1bc265ac13d1729) (w 0x4dc3ae4cb78022 0x9b23aeca8f0276 0xf1c1b64cb985ba 0x3c4b143cd879a)))) (q (q (q (w 0x5b45f649638022 0x2f9e0b68be69977 0x1b1a538c2d514e1 0x2e3a363c00b0022) (w 0x143428c4b8f85be 0x2b1e563818a997b 0x32da65fc03508a5 0x19fa65bc00b001e)) (q (w 0x73a660c2970542 0x73a661c225045e 0x46c0418cc58206 0x5c415f4cc78242) (w 0x332e0b58ca09993 0xb4c0e74ccd84c2 0x5ac15f4ccf85b2 0x13842748c3e99a3))) (q (q (w 0x37c4d188e4987f 0x1b1e00786c691cb 0x1d4a4d1c4a70f21 0x2fa2669cbe90ba2) (w 0x17441364cd5848e 0x33660c98cb299af 0x6ea66dc295039d 0x17bc0e74cdd9986)) (q (w 0x31361878c4c99bf 0x338607380ed0e69 0xd9e21d830d06cd 0x33722c9c1fb0b25) (w 0x334c5f4837b049a 0x100c282437b832a 0x333c31a81ce97d3 0x337609c877a8c6b)))))))) (q (q (q (q (q (q (q (w 0x32c2671c1390581 0x169a658ca450aea 0x75c0b34ce587fe 0x75e55b82f082cf) (w 0x339e07680e71025 0x1532674cc170fb1 0x33446674c139826 0x204c0c98ce704e6)) (q (w 0x33464ad80cd01a6 0x106c1df84a7163d 0x33ae3ff8ce6877f 0x244466d4ced848e) (w 0x5ac0608ccf14b6 0x33b43ff82bf01ba 0xaac44182470866 0x3346668895b0f1a))) (q (q (w 0x33841f484bf0005 0x2de43668a25070e 0x9b40ca81af0e1a 0x333c57283010d92) (w 0x54c06f841b01da 0x17540c68cde8007 0xc14378830304da 0x18ca0d7c0ed199e)) (q (w 0xc0c13685d5031a 0x3b466786f7060a 0x33412389d302d6 0x305c668463381a6) (w 0x1c3644b8ce68def 0xb0a572c2471999 0x64c1384ccd82d6 0x1c3457280cd1026)))) (q (q (q (w 0x1c3612387f3112e 0x5ac1238003035d 0x3344e98cc90c66 0x3334368400381a6) (w 0x275c138819313a6 0x256c06680d30006 0xe37b82470e1a 0x2fc421980bf191d)) (q (w 0x332c15f41af8fe6 0x6be12387f3035e 0x256c05f898101b9 0x73a15fc1af0866) (w 0x5ac28880c5111a 0x26044e98cc90da2 0x29644eb8cd504b6 0x91c0d782710326))) (q (q (w 0x32840b589d28c67 0xc0d782bf0c66 0xe67482470dee 0x8bc1bd8c530375) (w 0x177410583dd039e 0x174413988af0ea6 0x18aa0d7c271049a 0x12dc60e42bf802a)) (q (w 0xa0413c87d886f7 0x152a001c0030bbb 0x103c3a246338b36 0x9240e74405880a) (w 0x8940c781ba8493 0x17b426c8988831f 0x1c3626c87448def 0x1bde30186f71835))))) (q (q (q (q (w 0x1d123a9c4d917d1 0x2d0c28d488d89c2 0x14940168c0892b7 0x2c7c5564a598a4e) (w 0x12fc572c4a50836 0x2d0e252863a963f 0xe1c33483370315 0x2b3418383e9147a)) (q (w 0x1c8c381843b09ee 0x1b9c37588a511be 0x2df40b08ab28317 0x2fd449e8315121a) (w 0x18f425f84a30316 0x2d320b0c50d0836 0x1f620c5c41b097e 0x242c21a46698bb2))) (q (q (w 0x1d142d08a4c9217 0x17b42bd8cc3039e 0x248430186070bde 0x4143a24a4d8826) (w 0x16962d2861e96fb 0x2e5203fc07f01f5 0x272c1b9461f8286 0x1c8c3ac8614972b)) (q (w 0x163422786eb0dda 0x14aa30ac343098a 0x22325fac577063e 0x292452c488d89d2) (w 0x23546134a49972e 0x6ba46ac30d0836 0x32b436c41af832a 0x31325cbc43b121a)))) (q (q (q (w 0x6546094c09898a 0x6c666781b09827 0x1592629ca270601 0x195432988df114a) (w 0x128c0b0804f01fa 0x38c20d863d0342 0x58659184bf0d22 0x1bc22b2c44d0a75)) (q (w 0x193a656c0e701da 0x15c2661c4af093e 0x103419845718e56 0x332e20187448e57) (w 0x9d2666c2a50005 0x33344414cd185b2 0x334c4384ccd8fe6 0x334e2278337067a))) (q (q (w 0x1d12476c8ed0871 0x336e26784d9176e 0x337e11b813f18fd 0x1e3263fc23718fd) (w 0x31fc09b8ce98562 0x33be20485b899db 0xc6668ced1105 0x6bc0768c12999b)) (q (w 0x333660b8ccc9827 0x462609c2811825 0x12fc0b04119820a 0xd0c62041618836) (w 0x5c1b84c41868a 0x170c2df8b9699db 0x1b9c65f80f899e3 0x4ba65fc0e30caa)))))) (q (q (q (q (q (w 0x18ac6414b7d96fa 0xc546484cf380ae 0x33d620d843b0872 0x1c142b58c9109e9) (w 0x33d437188df0c72 0x33e610b880099ef 0x20aa652cca5130d 0xcdc1f483690716)) (q (w 0x3f44c384f7009e 0x237c32e88a50e0a 0x13b423e86e30db2 0x334a1c5c4330896) (w 0xc3421d86d9114a 0x15f40e74cd38836 0x1bda67ec60719f7 0x112c21986f78272))) (q (q (w 0x1e3267fc85b199a 0xa8c0014d018546 0x310a67fccff0f1a 0x33c436f8cf71396) (w 0x1a4420d830d0876 0x18cc0e74c43897e 0x9d42e8824d19e3 0x6544598cf7999e)) (q (w 0x310c415816110e2 0x17e425f869101be 0x33fc0018811199a 0x2afc59c888c8007) (w 0xc621c88502c3 0x23dc4334003999a 0xe0018ccd19ff 0x12dc25f8abf1109)))) (q (q (q (w 0x32c41c589da999b 0x219c46588850836 0x8dc17649db999a 0x1fcc681c27d0592) (w 0xa040d74d058006 0x341e3918536835f 0x10cc684c47b0bad 0x199c5634d0b8896)) (q (w 0x384071862b0e3e 0x143446a81630df6 0xcf420d8b79061a 0x80610081e28ccf) (w 0x1bee0ad830d1211 0x1412337c66f0359 0x293a1edc3db07a6 0xf844db48d587ea))) (q (q (w 0x1f0a527c5eb0c32 0x223c6034ac7924a 0x67c05f827096f3 0x343e2e1890c9a1b) (w 0x1b0444d46fb8df6 0x56c18686fa9a23 0x344e3608c268df7 0x3e268ac13b1579)) (q (w 0xbdc626492f925e 0x345e0328d12989b 0x1d0a68cc2cb0b55 0x181c31c889f0ada) (w 0x114468dc6ef0dce 0x31f464b4d1d8836 0x170c5cb86d30626 0x1b7c31c871704aa))))) (q (q (q (q (w 0x56c2fc841b0dc6 0x1fc25cbc4bf1a3a 0x2e5c67a83c3120e 0x34743ef85e10bda) (w 0x305c3d38603097e 0x23dc3f54b978c4e 0x2e5e3138b97192f 0x17fa67ac58b16b5)) (q (w 0x232c3fb4d1d8b02 0x1d0a5cbc627172e 0x25d43f14915922a 0x305c3d3841b0df6) (w 0x325c3138b970fd2 0x2b1e3138ac70c4e 0x2b1c5cbc6270fdd 0x347e2e48602958f))) (q (q (w 0x24ca690cb050fe1 0x175c4838d21140e 0x189c27684330fda 0x281e60b87a69267) (w 0x2b1c4998c970aa6 0x155c50349338c4e 0x1fa423c8c970fc6 0x189c56389330bae)) (q (w 0x2b1e2cc85b69267 0xcc264bc09d039d 0x148c292802f1796 0xc9c0bd85269797) (w 0x28cc1ff85b89a43 0x148c2f68ab7063e 0x291433e85c90a4a 0x154c4338a338aea)))) (q (q (q (w 0x349602f8af49a47 0x349e108823b0ee6 0x2456482889f1229 0x614282812919ed) (w 0x19c44b481a510b6 0x3f432a865911be 0x40c084878d12e6 0x9343b9829500be)) (q (w 0x8cc55b823b0bde 0x106c10882e705d2 0x4a6519886702b6 0x1b8c174c65d180d) (w 0x233c09d89690ee6 0x25a620d81370f1a 0x4a4694c2c905e1 0x24cc438882b12d2))) (q (q (w 0x4a44b482c08253 0x340c3de41299266 0x4a649981291a07 0x1f6260dc4b71835) (w 0x34ae499812904ee 0x2aec64780bf0749 0xb0c21982ef026e 0xe964f0850f13b2)) (q (w 0x2a1c0bf8a131631 0x21c469583a493c3 0x68449981290fb2 0x284e161826c874b) (w 0xa0c1238195130a 0x1f641d287bd130b 0x4a649988710252 0x349c33e815b10cd))))))) (q (q (q (q (q (q (w 0xb2417887d9156e 0x24cc691893312d2 0x68451989e0874b 0xe9413b82470ffe) (w 0x24cc41589331a06 0x104c62341298252 0x25a616181d6874b 0x1b3255dc57b0d8d)) (q (w 0x1b36008800b001e 0x33fc37dc5570df5 0x4a43ec8b198836 0x13641ec4c479266) (w 0x24cc6238d0287b3 0xbb433e8ab6988f 0x2a1c13b81770586 0x9dc12387ff13c2))) (q (q (w 0x323e62381a113c3 0xa0e14181711491 0x219c2a8898510e1 0x323c3de8d050506) (w 0x311c09483630866 0x16e2094c93310ee 0x1fca141c3e90472 0x33f2094c1291266)) (q (w 0x180c2e485ef162a 0xb5e16b81ce9267 0x25f4132837915ed 0x26161158a1486f3) (w 0x16c21a5c5990695 0x277c12a4a1583fe 0xfe425c84f29493 0x31f436b8a3d0726)))) (q (q (q (w 0xc4c60380f71116 0x19543738705062a 0x154c2868915121a 0x2064435887502b6) (w 0xfe6465841b10fe 0x232c417847910bd 0xfe649983f90bae 0xfe61fc88cb0fb9)) (q (w 0x105427b8b790e79 0x24ea36bc3e907fe 0x73c66782750412 0x1a4406f86d70e7b) (w 0xffc39e46d7897e 0x17b42f786d69277 0x180c2be857b0b9a 0x13b423d86d78c0e))) (q (q (w 0x2bde2eb844b0866 0xa84121824116d5 0x73c38881ed0e76 0x15f42f085ef0a32) (w 0xc5430386030ada 0x143448a890d197e 0x215c120c15b0aa6 0x106c42988551006)) (q (w 0x904412473b8252 0x11e441387f91046 0x106c2eb8af70e76 0x9061fc89330252) (w 0x175c23c86d70f9d 0x9061fc82410f92 0x28521fcc5531979 0x1c8c56646d78412))))) (q (q (q (q (w 0x24f436587030dd6 0x1cee20d8625000a 0x1cec0ae83151219 0x2c8c07180e10946) (w 0x154c20d86910c7a 0x2c444fe473b8a1a 0xa5c121862b0d2a 0x1c6c31c82a104aa)) (q (w 0xc54303856d07f2 0x1b9c01d850d121a 0x4a448a866d02b6 0x204443b85530836) (w 0x1f64433893310e2 0x77c2dc403b8482 0x317c292837d0483 0x23dc01d437d8a46))) (q (q (w 0x317c12085248077 0x317c0ef85248483 0x28562f6860493fb 0x17fa57bc1ff0b65) (w 0x138427486c70af6 0x1b1a5b5c5eb157e 0x17342f685ef1276 0x37c301857b0afa)) (q (w 0x2dac4f986070d22 0x25d43d987ad0896 0xee01d87bd0f5a 0x184430682b9145d) (w 0x2dae0c289e69277 0x13b401d83631a15 0x1bee20d86fa988f 0x17bc647cb15039d)))) (q (q (q (w 0x37c6894cbd8b92 0x173465e88610e7a 0x15ec57484030bde 0x180c30385ed0afa) (w 0x106c37d885300ca 0x113c0718c088df7 0x114e64d841b08a6 0x1bee62386fb0075)) (q (w 0x1bec03286db1469 0x17245e546fb8076 0x2eea574c575148a 0x2eee1b185d70896) (w 0x1bea5e5cccf0261 0x154433346fb91ee 0x199c49987b68ccf 0x1ed2333c7a50f52))) (q (q (w 0xec37d866711ee 0x1f6458c87bc8ccf 0x13fa01dc03b0cce 0x18ac660466789b2) (w 0x2c6661f8abe8df7 0x320a604c655180d 0x14c6884c3f8d16 0x66c6684c4781c6)) (q (w 0x32424a84309937 0x9344ae82950193 0x25760148a8c892b 0x33522b4c4670ad1) (w 0x154c4a94a8d84f2 0xe2609e838892a7 0x2012636c13918d9 0x139c55f480585f6)))))) (q (q (q (q (q (w 0x7560ea8ab8997f 0x325218cc2f70631 0x323458c4ab985f2 0xd1e17c83469633) (w 0x832620c2f91881 0x108431e420d8b36 0x21be2a9886e8c7b 0x2bf261bc235186d)) (q (w 0x2b5c4d74afd8b9a 0x6ce29081b2935f 0x2ae2290c5511841 0x8241064035806a) (w 0x2ae62038c36841b 0x24f2472c60911c9 0x249401d493d8836 0x7140068d0c8077))) (q (q (w 0x260412d89b301ba 0xea610c24704f6 0x17bc67d403b982e 0x16da61bc6030c0e) (w 0x3f264ac3ff0b42 0x9fc5124cd580c2 0x58601d8160944b 0x30dc18a81ed0df5)) (q (w 0xe2c21d881113b6 0x4a425f803b10ee 0x1a4407080e30836 0xec0b08885097e) (w 0x34020b0c03b10b6 0x4a422584330dee 0x1f640b0803b0fb2 0x173413a41618076)))) (q (q (q (w 0x1c36267870c8717 0x334c36c80df16b1 0x30da4edc41b16ce 0x21dc39d88711936) (w 0x58412382511022 0x73a39dc03b097e 0x276465e8ccf092a 0x2d66123850f1936)) (q (w 0x73c1c5820915ed 0x17242f789d9199e 0xec50a89730c0a 0x1dca104c57502c2) (w 0x8244334af7980e 0x21c2104c03b0e76 0x2224433873b96b2 0x194c46f88a516ce))) (q (q (w 0x20ac03280fd0caa 0x106c219844b0412 0x37c01d84bf02c2 0x221442d84bf0d22) (w 0x63c61b42098076 0x225c47c889d1026 0x58413c83bf0f1a 0x219a0c7c03b0f7a)) (q (w 0x12fc41589db1992 0x58413c803b110a 0x216c10487bd031e 0x120c7c03b110a) (w 0x1b8c36c865d1592 0x2cec2b684568413 0x2b54183895d1216 0xcdc3b981c1027a))))) (q (q (q (q (w 0x3f4227804f00be 0x1b8c36c865d114a 0x1bdc209841b0872 0x70622584330076) (w 0xe4c375858d1a0d 0xc54317893d1882 0x12c425082090876 0x21c428685530382)) (q (w 0x204443b841b1266 0x3843de8c4704a2 0x221437b878d0d22 0x112c2198161031e) (w 0xec52641c18076 0x256a0e0c18f0382 0x1429d83130346 0x2b2407e850d0aa6))) (q (q (w 0x24cc32e891710e2 0x38c22686e30db2 0x106c31d843901c2 0x1ef40b082511022) (w 0x43c05540058076 0x87407e86590c92 0x1b543b983f700be 0x12c42828683027a)) (q (w 0x1ef4276881110ee 0x12dc2098363000a 0x1bdc3c684c3098a 0x63c44281290382) (w 0x1601d844b0866 0x244406082951385 0x1ffc51480dd14b6 0x24846678cd917e2)))) (q (q (q (w 0x112c37b800504f2 0x58401d82470866 0x2762002c18f0826 0x19f452281cf0b92) (w 0xe942ba85af0406 0xec209800510ce 0x1ef2002c18f02c2 0x33ac54640c19356)) (q (w 0xc13c855110e2 0x91c01d812910ee 0x1b8c32e80c102c2 0x14415841b16ce) (w 0x37c39d40038076 0x10cc22584511112 0x114c1b840dd8836 0x19419e85551832))) (q (q (w 0x5ec6738b58821f 0x130c087887116ba 0x196445289cb01ba 0x112c3de80c10ca6) (w 0x58440888770866 0x15d4002882b110a 0x1601d800310ce 0x219c002817116e1)) (q (w 0xe01d81610006 0x166678a530c69 0x2922001c8cb0005 0x56412a403b920a) (w 0x1a9c460803a8183 0xfc1c3403b8d4a 0x13a416f85a481bb 0x4a609c8504821f)))))))))) (q (q (q (q (q (w 0x56609c870d0a09 0x140a0b0c3b70661 0xff45e8418f899e 0x8261d483188383) (w 0x184a16fc5d104dd 0x17442c58275056e 0xcdc06f854d0a9e 0x2294460894d08a2)) (q (w 0x17c3b943a5897e 0x27e414b81d4877f 0x227c4e5870f0e86 0x196432e8213120a) (w 0xfde07e8af50caa 0x114e032815b0aae 0x12863d285570fa1 0x20ac40e8bf71041))) (q (q (w 0x1940ad89c88963 0x56c03283f68b4b 0x18d645a80f687ef 0x95201dc03b05c9) (w 0x192612180e115e2 0xec31582bb1981 0x16402984bf0c92 0x108c07086348077)) (q (w 0x19f621489f68c6b 0x30b236ac8a101ed 0x25d441946f7920a 0x175c2ba837c8e77) (w 0x84c32747438a1e 0x227631387e4912f 0x328a450c0cf1799 0x6741a980ed00d6)))) (q (q (q (w 0x23e648a8654916b 0x1942ab890b81fa 0x2fdc13f87e89243 0x9fc50b493d8bb2) (w 0x270e44780f692b7 0x11224e4c6270f4d 0x276e19785870056 0x4824fbc4211299)) (q (w 0xbd24fcc08101aa 0x60a100c2ef0402 0x60e0dc8c4903ce 0x172c2f688ef0e89) (w 0xbbe5ca86588373 0x162c2a788af0c41 0x16f4167860d056e 0x230445284bf074a))) (q (q (w 0xa64153867e85eb 0x15ac1888900874b 0x2f4c477456b82c6 0x33c4df46218af6) (w 0x26fe06788129203 0xca4007801105fd 0xc0c2234a17865e 0x3c0058a550022)) (q (w 0x29260cd8c369453 0x293617c82fb089d 0x23ac3e383cf152d 0xcfc45147c788aa) (w 0xaec399433f80aa 0x52c2108c2f0462 0x320c172473387d6 0x1cce25f873294a7))))) (q (q (q (q (w 0xcfa100c1450401 0x7ec167433f81c6 0x1f1e3e388eb08a2 0x23ae2f68427092d) (w 0x253252acccb02b1 0x1f1a17cc2f905f6 0xb9217dc8a51182 0xc7422347c78d5e)) (q (w 0x2a362108450863b 0x2b4254bc135198d 0x2b4661a84f71506 0x2ba578c2d90715) (w 0x15f44b440af812a 0x25a630186070bde 0x11025acc3330881 0x30243b94b5d884e))) (q (q (w 0x4dc4b44b95922a 0x2f462e0844e92d3 0x177e20c85c10bbd 0x154c164881b1729) (w 0x2e563de893310e2 0x2f4e3b980611055 0x3c18180db088d 0x160450b80110016)) (q (w 0x2e1c5a084408b03 0x61446c4bf18bfe 0x3f246cc26d04de 0xe2c30142ef85de) (w 0x298c13189e6985b 0x27364e6837284c7 0x2d7c2cc8b49142d 0x2b7a5a4c57516d2)))) (w 0x2c624b7c52112de 0x13345254b199672 0x1497 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,16979255381),(2,8191129075834416185489),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,959366236432547868),(14,515044718053547161499015979150),(15,140202632290476),(17,954875284611965065),(26,3689691127350883926025),(29,172881056634390042645432302397737694167049),(51,178283314408939000453610389508),(57,1117003217700716560),(59,109962438246537),(60,14021056788617746849869),(63,3837283095438514372616),(71,1035950524204638342),(79,8301967182757513920662),(80,113260906021007),(84,10478165009568131948570),(86,6493974569610130817159),(87,7674566190327542120583),(94,1531274456545288211),(96,1387137825644027909),(100,117661972979867),(101,118209647976595),(110,7674750867053080797319),(122,29058318344),(131,1121523314164293729),(135,140204511453359),(136,140203236270257),(139,9150584978438899777668),(140,986376289861664908),(143,122606083801228),(146,1387164214124494889),(148,123709957996701),(149,454914145604149256),(165,56826646987983072070380302455825514500),(166,138003005079700),(167,123709555335328),(168,20605184100368234344513846969725632540),(171,89464348029149190027550728),(172,1117016416606322845),(176,954878033391034500),(178,7221260807318735326679160785797124),(179,1315106069458231300),(180,10773348927599370608644),(186,7449976913),(193,71637267356225689452093606),(197,4685909894469455093782),(199,123709756735648),(203,1040455773166313607),(215,1121523315170943126),(216,136900741767318),(217,139102516584605),(220,76473819473161766634635465),(224,1013428677307343008),(225,4649056922773817245740),(228,2535563670948496279326200072454190),(230,119688342114800850189107244),(231,12483674284),(234,4575283464424686755886),(235,106115624288416),(237,29058473989),(238,200118431940684),(241,16979992750),(244,1067448230181314708),(248,1720444884831576111),(254,124825649438156246720233486),(256,1139534413736378525),(260,30226134187202777844858884),(262,72241213829253783685759111),(268,262472305868950137102397882384),(269,144294679032498808326202026140991415001134),(272,32038895664264827462058000),(275,106115355779217),(280,1720444883154198590),(288,8707894651364350263464),(290,15237452008780970213426),(292,1148517422460141725),(305,255046176679795866753950859272),(308,1121513967375269952),(309,972895731106521223),(321,129753714663505),(322,16711590057),(323,16711688361),(326,32038858743756181790359570),(328,124258908332187),(329,12950091770787864870978),(346,99135754586070623149162501),(351,1824030971037630470),(352,12953518240),(353,12953575596),(354,140200686117036),(355,106115221553327),(358,13208364209916567396422),(359,1720444882952806462),(362,17114325164),(363,140200551760044),(365,8449437547608159715461),(367,124807321944214),(372,29058474001),(373,869299194036617373),(375,468418346611163144),(378,15238051027666000945239),(380,1540300898059345987),(381,8376949633909195151592244694401028),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(395,11953868503918762827780),(396,30225949719762040749342724),(397,11953940565911115702276),(398,959382183109795988),(408,954875284611965060),(409,1026932878649892996),(410,71637267500358471861739718),(415,51682885574663),(419,262474119257666047147497807878),(421,127008761307337),(424,8043748802220925706372),(427,8191322758109539254407),(429,1035945575865450695),(430,963883583378350214),(431,1035941177416278150),(432,1035945575865442438),(435,56831393532348856878730955387725955094),(439,12101960372664677203976),(444,631421359645184164321138516141),(445,17114808415),(446,71335072983981706570006696),(450,65289853509024612403519621),(452,17114603665),(453,138001461330070),(457,15053020595190753755202),(459,112709740839044),(461,12349513892),(462,113809252466820),(464,123709488275652),(465,120406322233476),(466,1819512527936405533),(471,117110941851805),(473,15385147574503101579341),(474,881519697280694527872081698889),(476,120407261946004),(479,136349105856521),(486,12101532538946816909380),(491,1144044063160664238),(492,8302007724501015724182),(493,123708951290016),(499,127008023109777),(507,307040565540763480723246456873),(508,13134568225872583925796),(509,14295474323),(512,13245230641827243393032),(514,1117016417277452433),(536,981902380739747986),(539,1531274456680013892),(553,37480427087245694137180201),(555,139104060031148),(556,140204444541154),(579,186923352809557),(581,17114652897),(583,124826092304153396034289690),(586,9224389968032534347963),(587,1126021967331868829),(592,8412526037910505988148),(600,109957605916744),(619,140202833731774),(643,8449626707038980866180),(648,15436906723),(650,8707800064226833440901),(651,14093884496543895789647),(654,436900847076057129),(656,13208364209366677250121),(668,3991983132392807325053001755908692344842821636),(674,136903493492920),(690,886396504000112941366606348311),(691,59485062437019034444379781391863300100),(692,123709488275589),(693,107605761608481293115760645),(696,32947139744644019507281964),(697,1837536825003573292),(704,626469297182805273467113865372),(707,1031448573777313925),(708,1265559329550417942),(713,1648378493358686271),(714,1765480330611507246),(722,454903698096013353),(723,1144045712428351662),(725,1148557006153957560),(733,13208422760010325221414),(739,15385134053259932745778),(750,12416524340),(751,107602256925267323051991076),(755,123315119627687931564097602),(756,210015244501051),(763,1144052860663316666),(778,38387232159450403762200638),(783,123709957578897),(784,1139529467276402889),(785,238047824592932),(786,1787965337157812228),(787,2040001),(788,1751958533056086060),(789,1823994134176776196),(790,3318039),(791,1842008532686258180),(792,7748447747163028619411),(793,127008761045158),(794,6308945939),(795,138555176222784),(796,3547445),(797,50583239802902),(798,53332421566549),(799,9334989362732958195845),(800,4686022494356415168604),(801,3318031),(802,3350799),(804,47832312872979),(805,3547409),(806,3173137230899041058820),(807,262470492037476332793191841836),(808,3350807),(811,3449113),(813,3514649),(814,3547417),(815,3318043),(816,3547421),(817,3252517),(818,3350821),(819,123709555343567),(820,12349505588),(823,13023869716791220797448),(824,3481897),(826,3547433),(827,1769972931565568044),(828,140202632290485),(829,1783483730447679532),(830,7859114702455671259283),(831,1819512527466643500),(832,1842030525603495980),(833,14499618272979467206722),(836,14794766178158820032578),(837,14942340130748496445506),(838,123709353959584),(839,139103322087600),(840,51682885672982),(841,136901949825159),(842,2150190453584585897409895756611588),(843,519972560299795235629690440237428496515116),(844,114361021358189),(846,1148548762098712766),(848,3350847),(849,80273342496875),(853,1589840494832894014),(855,3547457),(856,1040453574143393927),(858,6789212564924643917876),(860,3318109),(863,3449161),(864,23018520584),(865,3514697),(867,981897982156013608),(868,1026900988382969956),(869,14610298737421724516418),(870,981897982156275784),(871,954843394345042004),(872,864771401797632064),(873,107598235323386772274356229),(874,51682885550102),(875,15839125671),(877,2793480),(878,1121488674581028904),(880,3514709),(882,2629913),(884,3449175),(886,3514711),(888,1134987379439861884),(889,12544348975607361216585),(890,12876304794493026664514),(891,15385071003414905135145),(893,262463238002839705312464781316),(895,963850593599782998),(901,3514721),(902,136354543165644),(905,126034501659974905484714052),(906,17114792060),(907,3481957),(910,1071953480082833553),(912,3449191),(913,3481959),(917,8301989711202689261700),(920,7674638256168252850309),(921,34897165191585312543060225168235924368211384090628),(922,1008886589873487968),(924,810728206269186100),(925,1121512868937465940),(926,936850989021233302),(927,1139531116745236680),(928,125909249663177),(929,76473745609631424151191720),(930,136354073264332),(931,1855551773201891413),(932,3416445),(933,8449622214435878797445),(934,999917329072046230),(936,3137893),(937,15101190304),(942,88514981232656),(946,130857253478605),(947,186923151433779),(952,123709957972128),(959,138001058799764),(969,1121518367436087446),(970,123709488177287),(971,945892588104301574292467490895),(972,125908511531209),(973,137451705688221),(974,1878069770868924493),(975,1148556458747240655),(976,12953493664),(977,12101519022650443767849),(981,8486403092793753395252),(989,17114808545),(995,238048629997616),(1003,10920940906132697063460),(1008,98966516506689),(1016,981897982156210240),(1021,123709958062287),(1023,101167217918085),(1024,4685968442362645954608),(1026,32039670540121858879045636),(1028,154487558414404),(1030,50583239688200),(1031,436895897662758920),(1033,136349240836228),(1035,31435650392705809278074888),(1037,12953567377),(1044,972895731106242695),(1053,981901280825409620),(1061,981902380337037398),(1068,1652879341253935148),(1074,1035941177416278183),(1079,33249260523574189116170278),(1084,21104030009139818081447655068085469228),(1086,35738289045526),(1088,267426484283635819374929559620),(1092,12618036868861838114889),(1093,12618036870511105556559),(1094,140204377366732),(1095,2892057),(1096,1040453574143418569),(1097,828761848849604741),(1098,104465954152598),(1099,17614096554156082120668583234478899241),(1100,1720444885033271358),(1101,1540282755446382614),(1102,136903425425472),(1103,3416421),(1104,118761551274131),(1105,423386198426435592),(1106,3383639),(1107,2810185),(1108,4612235516962065334364),(1109,4612235513113774637133),(1110,131401304367238),(1111,130857387319462),(1112,229254349103172),(1113,2072749),(1114,127007083077767),(1115,1013432525396541492),(1116,138003206545556),(1117,1139540462594072724),(1118,140204712960173),(1119,186923151450197),(1120,3383679),(1121,7969952822025367494789),(1122,1067469668241670228),(1123,977380080823631924),(1124,977386677893398592),(1125,2089213),(1126,3800443658184346378262),(1127,136350247157824),(1128,238060912050217),(1129,210562987049040),(1130,99135754568056224505733137),(1131,15034155104),(1132,470472832083651593937569374281),(1133,140200081932438),(1134,140200082030742),(1135,3416405),(1136,2892117),(1137,139103590695108),(1138,1148519071995133975),(1139,8523368657784919367830),(1140,31435650392705809278091272),(1141,1139532766214004893),(1142,3579091739247865643088),(1143,972894631594926281),(1144,999917878962102407),(1145,3137857),(1146,972894631259349140),(1147,2072805),(1148,10368209637311875817513),(1149,117110337872019),(1150,2891784),(1151,968384434159108228),(1152,117108727062675),(1153,8191327264458147487945),(1154,3416373),(1155,2072781),(1156,3136315825087020679204),(1157,9334520931187173957640),(1158,31435797993682746101760036),(1159,436899747094724676),(1160,855785096015585430),(1161,210560839303216),(1162,15385724025360873857065),(1163,3383655),(1164,2941285),(1165,1130522268155822230),(1166,1139534415481462938),(1167,12545173125541533229092),(1168,1139466235961319465),(1169,115465033918152339079282710),(1170,2039989),(1171,1031448573777617060),(1172,1017933926738911410),(1173,972890232944361608),(1174,16711852233),(1175,3837138962656104988680),(1176,1724930340168548422),(1177,2072807),(1178,108202698242201285109817351),(1179,31435650401713008532832264),(1180,140204713033950),(1181,63473212966837899587181743815665393708),(1182,136903492632640),(1183,1711498158918287452),(1184,3449129),(1185,102815075901580),(1186,3407880),(1187,7261734054629726982670368962789446),(1188,1130533264211607716),(1189,136901345706132),(1190,12618144956902162448454),(1191,12581147876616525348872),(1192,6789194545579271790725),(1193,13134545706772720951337),(1194,4686022487209388245054),(1195,13134568226422340083780),(1196,1072113504565287500310502473736),(1197,136904298897601),(1198,108313439338637),(1199,3121495),(1200,314474552969101674194794111049),(1201,981897982156111924),(1202,3579091739247999860806),(1203,4686035998007800537158),(1204,16980123805),(1205,153936527171606),(1206,15973613677),(1207,59489605877511312760592448349188702249),(1208,169335864074290),(1209,136354073288905),(1210,16711950537),(1211,125909249663172),(1212,1071976571437711533),(1213,12101519016052702871593),(1214,15973613741),(1215,46734747664392),(1216,16711590021),(1217,16711868629),(1218,936844940499099784),(1219,12618144956902162473030),(1220,139104865697998),(1221,1013431976379195542),(1222,1013428127618637984),(1223,4686035998008270356542),(1224,2924552),(1225,35738288988177),(1226,120411020517526),(1227,106115221553309),(1228,12544240884268099321929),(1229,309521886043794948981476966473),(1230,69219341839917903522791509),(1231,53332622835720),(1232,16711876801),(1233,9371648620262064889941),(1234,139654687866932),(1235,106115221545127),(1236,4685909894469455093830),(1237,18791079977),(1238,8412616116498780954676),(1239,945824577910268267328631742508),(1240,968389378672681031),(1241,1121521663688933544),(1242,125906430894253),(1243,140204712902846),(1244,12101532526851584983081),(1245,31435650392705809278091332),(1246,1878047778421514276),(1247,9150544413602230616196),(1248,2695176),(1249,2891798),(1250,139103590695076),(1251,140202431103133),(1252,136900472471592),(1253,3481929),(1254,3837283095438648590344),(1255,8707655931444088512657),(1256,180875367694404),(1257,16711590052),(1258,53332488617992),(1259,136901949825174),(1260,1139536614974202029),(1261,1031448573979041925),(1262,3468379737510635552785),(1263,1720444882952634419),(1264,139101174407336),(1265,154487088627780),(1266,1751936540138848260),(1267,89464237222577360865640456),(1268,954848888547188789),(1269,3579091736498750930966),(1270,7674624745369370738828),(1271,1031443076219117701),(1272,10920927395334150496294),(1273,9371909852130196578344),(1274,137454121820307),(1275,12618144956902430924870),(1276,959354692097417349),(1277,1144052852273455157),(1278,8707894651362471190696),(1279,972895731307806868),(1280,3137895),(1281,140204510666847),(1282,136903627808952),(1283,136902083084328),(1284,10920940906132697063462),(1285,13208364209916567248966),(1286,124825649627337670324174870),(1287,1531292598621872157),(1288,136904298913976),(1289,869295895099048102),(1290,16980476123),(1291,1031444175731146949),(1292,127008962560166),(1293,1013430327178879174),(1294,118761685827731),(1295,423388948346871830),(1296,140204511600830),(1297,140200686059680),(1298,136904298799297),(1299,109413756452999),(1300,68916815457829984342179988),(1301,267426484283635815526437519368),(1302,779213455983091860),(1303,314470321470415540720478142508),(1304,130857387729071),(1305,139103590490305),(1306,102767107193236858792910900),(1307,1013431976446255264),(1308,1013428677844263072),(1309,68010305578567000300912816),(1310,123314344747336099095494722),(1311,1148524020201046182),(1312,1842030526073315374),(1313,102815075901588),(1314,16980590821),(1315,140203706310846),(1316,16980435111),(1317,1148555359436939483),(1318,188022797295683),(1319,140204712779966),(1320,15348186522466875359270),(1321,122113314269300151913152556),(1322,1117016417277411485),(1323,131403989008559),(1324,8449626715836416032917),(1325,9335183005970720981142),(1326,1035941177416278159),(1327,1148519072197345430),(1328,743181909983658117),(1329,13208332683068834390054),(1330,140200686035094),(1331,1148554809681100897),(1332,122408425186410819356295234),(1333,10920940922624901677063),(1334,130857387729094),(1335,1720444885033402430),(1336,17114579116),(1337,140202632134828),(1338,9298185943824139460677),(1339,119688342092277903713206338),(1340,1531277205727518788),(1341,139102919516317),(1342,572010485097603134),(1343,14429986997),(1344,136903627808916),(1345,1585336894333083677),(1346,1585336894333083733),(1347,12953493668),(1348,9408956492909435797708),(1349,2072763),(1350,1540282755714834454),(1351,864779643436367888),(1352,972894631594729629),(1353,136354408882380),(1354,136353871995081),(1355,95668048920721),(1356,129756332138641),(1357,62871559003799854209179781),(1358,140200685994144),(1359,8486371573100229017768),(1360,1585335794821406800),(1361,3375112),(1362,118211795820692),(1363,15680628734509202309161),(1364,136353871487108),(1365,140202162454709),(1366,1585335794821480533),(1367,1585335794821480477),(1368,118761685926086),(1369,37480722203628425615786028),(1370,262470492148165809933201719312),(1371,12953534641),(1372,9334984841538728763528),(1373,9335119974269313155112),(1374,106115221422225),(1375,17114833118),(1376,1477236208014221353),(1377,1603340298196131876),(1378,959376134184804486),(1379,127007553347760),(1380,18790817797),(1381,115465033918169381509677135),(1382,108211847831768195333365839),(1383,13134568226422474448964),(1384,8032705751221024315005589015511069),(1385,118210252128422),(1386,139102180974737),(1387,210015244607582),(1388,968391031363379333),(1389,13208337187768912502791),(1390,118211795779732),(1391,12101532530700077023273),(1392,14094897809210108289103),(1393,99135754568059523376398344),(1394,563003286044205141),(1395,12101532540045925842961),(1396,139103590580424),(1397,940944446718709452741915803692),(1398,1148555359436914878),(1399,1040449725718405270),(1400,138000454697110),(1401,10367538570177045381128),(1402,468400752277356552),(1403,153948272066601),(1404,14094897809208564785231),(1405,968391031027835037),(1406,14094442976985704554590),(1407,1720444884026400827),(1408,1711505855499567196),(1409,972888033719361671),(1410,2072795),(1411,140202632290461),(1412,269902968788186869195566759980),(1413,33551602663459632861003820),(1414,13960085613),(1415,23689609224),(1416,14905446628855839596585),(1417,972891882211819653),(1418,15503999151),(1419,12953518256),(1420,17114832992),(1421,74961075566961964667256977),(1422,7969952822025031950483),(1423,572025878663061589),(1424,153948272525353),(1425,436900847076155474),(1426,1860056473280561214),(1427,136349911851073),(1428,16711868617),(1429,8523395679932774531204),(1430,2941209),(1431,1720444885033402462),(1432,140203706155153),(1433,436900846270750761),(1434,436900845800726545),(1435,923325895078477969),(1436,17114833101),(1437,936844940499099788),(1438,959367887847833757),(1439,107599010100150317097787465),(1440,1067478469435760772),(1441,563003285440184342),(1442,13208337187768711651407),(1443,1585320401457192977),(1444,9335174024613211054177),(1445,125908041703600),(1446,3579091739247999860758),(1447,131404995559591),(1448,569517707998579934010404946054),(1449,62870636653085369849487496),(1450,120410819035284),(1451,125909249466541),(1452,68916741670855888527229060),(1453,1121527164602957921),(1454,120411020501188),(1455,129757876101316),(1456,972895731307823254),(1457,1531279404817883209),(1458,12618036868861838041110),(1459,1531279404348096585),(1460,1121527164602982497),(1461,89466672318906876014436360),(1462,272378244514564324466885181462),(1463,118761551708229),(1464,16980418724),(1465,136903627710648),(1466,180875837481028),(1467,1148539963119648940),(1468,23689764881),(1469,1035925232349929606),(1470,614085362469514625425823998102),(1471,8449437547608159789189),(1472,972895731307823239),(1473,1013431976379097248),(1474,1126026915805282482),(1475,118761551708293),(1476,50583239688214),(1477,436895897662758934),(1478,1531277205324726301),(1479,17114579119),(1480,123709958054089),(1481,972894630990553221),(1482,9335169500118768197685),(1483,16710983744),(1484,8449581680390569533588),(1485,8523409190731657060485),(1486,17114456254),(1487,13134550210372281212969),(1488,31435797993673398306619428),(1489,972895731106570390),(1490,1126026365982359730),(1491,15348159470078624301064),(1492,1441187619047546897),(1493,1013431975909269661),(1494,16711950551),(1495,999917878962176135),(1496,1121518367436087431),(1497,186930197921877),(1498,106115221553312),(1499,123709555318944),(1500,123709958062237),(1501,1121512861958070345),(1502,1148554809681158241),(1503,123709555343455),(1504,1139541011276013700),(1505,153936527015953),(1506,968391031967555785),(1507,118211795853513),(1508,972891332455989384),(1509,999893686014886030),(1510,118761551200403),(1511,127008962543780),(1512,1540285504695230534),(1513,136352864796681),(1514,1139540462594072772),(1515,4685968444013859700798),(1516,17114833125),(1517,62871706577752443885592712),(1518,7563957791726800871560),(1519,140201692881072),(1520,97867676172351),(1521,999919528296767638),(1522,8449559153044570308740),(1523,125907236135081),(1524,123709957988512),(1525,98967322140813),(1526,125909249400996),(1527,140199679279254),(1528,76473782489601626668155080),(1529,1148517422661345425),(1530,125907840344228),(1531,16711950549),(1532,4686036004055785652309),(1533,887308094182588581),(1534,4686036005155297280085),(1535,1121501865969254464),(1536,107598235323386772274618404),(1537,101166815191190),(1538,1040457422434017446),(1539,18790817809),(1540,27917623313),(1541,77077802650529023699435670),(1542,14093884498193632993367),(1543,1531292599292977237),(1544,999917328870719511),(1545,9187519004480456163497),(1546,1031441426750709908),(1547,2039977),(1548,1540287703248609299),(1549,9150598488138068525151),(1550,17114808542),(1551,108202919607636519910301769),(1552,75264118800221847940300956),(1553,123709958037705),(1554,1540282755446358035),(1555,12618036865013211799574),(1556,901327947572963502295234478148),(1557,124826276812127629019258942),(1558,139100972957846),(1559,1720444884026613847),(1560,2576128491667288936085707345477676),(1561,124808865546388),(1562,193520556818509),(1563,2072750),(1564,76775497444674020832575662),(1565,130855843766437),(1566,14093884489946423287870),(1567,2576128490155799620174094575067180),(1568,262474421489161483201370275844),(1569,16980574334),(1570,122060287959187),(1572,828759099802173573),(1573,16980476083),(1574,262470492295739760873408970758),(1575,959382182505652357),(1576,124807321968794),(1577,896317492863058052),(1578,89464348029142593159110664),(1579,87971467575429),(1580,8486358059002610696360),(1581,136904298913985),(1582,954875284611965077),(1583,8707894651362471149736),(1584,1720480069539602523),(1585,2150190453584401461496005454520324),(1586,896324638145159302),(1587,9187491977934352736390),(1588,2576128492272046993798198600974340),(1589,3837377660034230853640),(1590,1013428127954239645),(1591,262463237744567273882021576708),(1592,12618144960200965808201),(1593,3991977687542609296293890848450006720660520964),(1594,841827035181132546334219354116),(1595,14943123743887035875334),(1596,12101532530700077006889),(1597,14647106653327127003140),(1598,1842020080779714564),(1599,12953395360),(1600,1585320400853270605),(1601,14905541226988472623148),(1602,67102983902946036691419280),(1603,15385147574503235821645),(1604,17614238560735380151424580822902341649),(1605,153937466695687),(1606,17114833121),(1607,127008761135276),(1608,2150175606465433851069546549665796),(1609,14094452012770717974622),(1610,113812943798447),(1611,102266125279367),(1612,67132017694849742826171789060352581640),(1613,127005539819670),(1614,124807321796758),(1615,127008761233543),(1616,869295895099048086),(1618,871613155500394659892387553359),(1619,140203236565190),(1620,139103590449316),(1621,1216014784571498502),(1622,138548599619708),(1623,140203236565158),(1624,16980418756),(1625,104465954029703),(1626,15101313169),(1627,1135026966690889852),(1628,140200082030758),(1629,125909249401001),(1630,139105067131052),(1631,17114833111),(1632,1819512527936462894),(1633,2535563671855448907461402672087084),(1634,95669055627419),(1636,15369412777),(1638,1139547051676917847),(1639,1564844),(1640,97868280283286),(1642,18791079953),(1643,124807321944230),(1645,1117016417613054112),(1646,1013415480079679516),(1647,15101075625),(1648,123155436830816),(1649,123708011643037),(1650,9372022476213258363054),(1651,16644235396),(1652,136349911851061),(1654,99135754459968184181366789),(1655,129756131041456),(1656,1040455771220181158),(1657,21103644531931259114139731069113540614),(1658,1121523315975774305),(1659,127005137092758),(1660,38387453479834795660140561),(1663,16980574308),(1664,136349911359541),(1668,1121519466880598216),(1669,1121519465940050005),(1671,31435797935134300738838564),(1674,12953518225),(1675,3800421137436624887830),(1676,140204712665272),(1677,12655605902451860217897),(1678,139105000005837),(1679,2072803),(1680,1031448572972146821),(1682,468400752277356561),(1684,12953452704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c13b87ff02fd 0x13a45c74c47848e 0x574188851a9947 0x2e72665c557198f) (w 0x15ec51442d185a2 0x2d62669c73f1176 0x2fc06d4b59970e 0x1ecc032890a99b3)) (q (w 0x15ec2e58b5899d7 0x11025acc6070c06 0x181c3018b410b96 0x100c3334cfb81b2) (w 0x2f52669ccd30ccf 0xc0a2c0ca170b02 0x27bc2e58d1d001e 0x285c2c084411142))) (q (q (w 0x2f5602281308b03 0xb5a67ec97d05a9 0x7216bcb9d1946 0x13e200ec1c50456) (w 0xb92681c3ef0956 0x18d463b4d058426 0x313e1928c4e98ef 0x73a682c2bb1a09)) (q (w 0x1bd425a4d078456 0x343602c8c7c8deb 0x2304452879709ed 0x7604c801c8f2f) (w 0xf143ab86e91299 0x2041994d1195c2 0x164e2c9860c8667 0x113c2288039068d)))) (q (q (q (w 0xd1e4f286b28073 0xcf420c8b6f06e1 0xfbc1c944519112 0x157c290886c8d67) (w 0x1a0c0fb859493cb 0x7de4f2852114c6 0x26e22cac5c90c09 0x11cc31049b9867a)) (q (w 0x271e21389c68c43 0x1061c680410705 0xad21c6c0ed04e9 0xd1422a42b580b6) (w 0x108c61249e581c6 0xcf460c85668847 0x28065008c1e8acf 0x1fb25b7c19d0719))) (q (q (w 0x344e4388c258c4e 0x1fca4e4c9c90f79 0x11525cac867172a 0xb6461680df1a36) (w 0x12fc1318185186e 0x189c3f587f700ca 0x27245ca833d0aaa 0x33ac4294b959196)) (q (w 0x344c4e48555172a 0x20ac31387e29393 0x12fc49b49c99392 0x16ac3b087dd07ea) (w 0x19413f82c91a2a 0x1e943e187ab0aaa 0x1f643e987cf0f92 0x245c2b345ab9392))))) (q (q (q (q (w 0x16c38189c9914a 0xcf449b84f700aa 0x87c3148684972b 0x16e42d08aba8c53) (w 0x2b540e7822b0b6e 0x1d7c30185ef0bda 0x15445ca83e907ea 0x1ed43d489f30a1a)) (q (w 0xfda342c44b0f6e 0x30b21fbc5550bf2 0x261439880750332 0x30dc16c80990456) (w 0xa8c3c3875f826a 0xfa41fa80df0eda 0x21ac25f89371146 0xcf42aa806507ee))) (q (q (w 0xfdc229886087ef 0x309a1fbc5f90d0a 0x194c44f88a50bbe 0x338406a80fb0caa) (w 0x30dc16c8c2d01be 0x98c0c2815b0aaa 0x1ecc03282a30f0a 0x232c1fb885510a6)) (q (w 0x154c48543f78b56 0x192410986fa88a7 0x209c22980590076 0x2084417815b0ff2) (w 0x14c1a288a28077 0x20bc25f803b01c6 0x1eb441288211196 0xee2d583f71046)))) (q (q (q (w 0xae40ab8a83145d 0x30ac338870f0a42 0x194c32c865d122e 0x1d843af877901fa) (w 0xfa41f783f501be 0x1f7425f89371146 0x1942a987c51196 0x1f3c3d587c90f4a)) (q (w 0x16ac01d87d30fa2 0x8740318ba68077 0x219c3b9815b122a 0x114e5fb87bc87ef) (w 0x1af438f822912dd 0x219c3f98915186e 0x1c722d5c555067a 0x148461b82110b16))) (q (q (w 0x19b438f8185035a 0x56c48a826307ee 0x1945fb88670b56 0xfde01d84530aaa) (w 0xec1fb8bf710e1 0xfdc5fb882a87ef 0x2efc22843f78076 0x258c45289cb081a)) (q (w 0x3f433386530cb2 0x11d42a9873f00ca 0x1f4c3e887c90f4a 0xee01d83f70fb2) (w 0x22944608cc70e65 0x3f432a8653113e 0x311c3f988a301c2 0xfbc1fa877315aa)))))) (q (q (q (q (q (w 0x3334442893707d2 0x14342a980651196 0x204443b88670f7a 0x249401d833d10b6) (w 0x249443843f78076 0x20aa1fbc3f70076 0xfde1fb803b124a 0x19d46158c771931)) (q (w 0x154c36286bb0cba 0x19419e88a301c6 0x2b7c1f4873c88a3 0x204445180df08a2) (w 0x22cc545855310ee 0x1944658885048e 0x182c2904451867a 0x1aec357891705ca))) (q (q (w 0x1a2c1d244538d8a 0x87422989b90616 0x13142618cb50ee6 0x22143f98451096e) (w 0x30dc0f688cb188e 0x21dc40883f71166 0x154c01d81b30f1a 0x20ac43887bd10ce)) (q (w 0x11d467d8cd288a3 0xee1fb803b08a2 0xfde031866f09ed 0xfda228c9330075) (w 0x180a1fbc21d07ea 0x25e40e74453997a 0x17c42f98b150a92 0x165c08886190b92)))) (q (q (q (w 0x171448641118596 0x155c18685ab9742 0x36416d45df82b6 0x182e2ec887685b7) (w 0x3c00580110d45 0xb544db8a4f09ba 0x177c4318d1d117a 0xa9443d85eb0ac2)) (q (w 0x1374594882689bb 0x13744c1883889bb 0x9fc3dc87d50fde 0x182c43b828104f6) (w 0x21da26ec84910fe 0xb2440d45eb975a 0x199e2cc8a6c8c17 0x2122337c0f11315))) (q (q (w 0x249443b45eb8bd6 0x10942358ab08d0b 0x1c7647b887a8d47 0x1c72399c55d17f2) (w 0x119420c8439094a 0x237c39984b701e2 0x177c43180fd0caa 0x1ee403286a31072)) (q (w 0x21dc3ea8561182e 0x41c29f886c8d47 0x9fc1648273030a 0x12943a387ef122e) (w 0x15842af855d054a 0x23dc431453f866e 0x158460b87b90bbe 0x1c763ea8839104e))))) (q (q (q (q (w 0x1e4c41c853f10f6 0x14fe3ea84b701e2 0xa943f7827f1409 0x23dc43d8bf91072) (w 0x2b3a399c7d50aba 0x21b42a88ad70ea2 0x33c18382ff06b2 0x11ac5408b870882)) (q (w 0x12b441c878b084a 0x158c2ae88a917f2 0x21ec4c1871c8ac7 0x14fc39988630ac6) (w 0x21dc41386a3104e 0xb3448c8ac28a7f 0xb362af855302b6 0x1a1443b8b290a7d))) (q (q (w 0x212426e85eb10ae 0x10242d38c3a89bb 0x2f422b1c1c5072a 0xd9a2f5cb45078e) (w 0x106c32d86e10dda 0x20f4209873e86cf 0x24740918be28d0b 0x13fc3428003109a)) (q (w 0x9d2091c5d70a06 0x89c17846858096 0x22b445782748d47 0x1141af86a30142) (w 0xb24078813108ca 0x2474215839f0212 0x4fc265812308da 0x1f2c00187cc8213)))) (q (q (q (w 0x1da4030881c8d47 0x42413f884c8e3b 0xea084c13f0582 0x9fc41e8473148a) (w 0x24cc001813f0582 0x63c0d081090bda 0x31fc3de4733827e 0x11d463f87ae8e8f)) (q (w 0x1ccc3a3827f0bb6 0x4260848003027e 0xb02346c68d0075 0x1a34399c83d04fe) (w 0x1a365228c7f1266 0x2894239814f0371 0x23dc49987330076 0xee09f8c7f0d1a))) (q (q (w 0xe843038aef1681 0x9c40e2819f107a 0x2450880eb1942 0x21320a7c24f001a) (w 0xec0a7883112b6 0x20c4508883c829f 0x36c22141b98076 0x213421284670ad2)) (q (w 0x53c0dc895b0402 0xbfa0a7c9e10076 0x2f1c1358351143a 0x119c1d0856916b2) (w 0x9fc4268109084a 0x279c0f781ac8373 0x20f2100c15b00ca 0xec0a7827f0372))))))) (q (q (q (q (q (q (w 0x20c462d883c829f 0x13442c041b98076 0x10942338569022e 0x6e4084895b109a) (w 0x337c01d89e1029e 0x45e1868ace8077 0x53e29281e518bd 0xec00186271099)) (q (w 0x134423689028373 0x1f6448a8cfe8b03 0x25140dc8c5b04ee 0x6e462d877300be) (w 0x78c4d3826c8d1b 0xb2430182ed0b9a 0x1412346c68d03c7 0x424202814709aa))) (q (q (w 0x10160dc8c5b0d1a 0x1ef2346c6950355 0x6e462d8cdf080a 0x11b419a8606880b) (w 0x21c44158973069e 0x23dc43385530aae 0x2c4c18143358f7a 0xd242c088f1188a)) (q (w 0xff6268846d07fa 0x10cc08483350809 0x6e462d8cdf0076 0x10ec2b689568077) (w 0x42646f889f0c0e 0xcd642580031075 0x48a202c40d12c5 0x4fc5c141238996)))) (q (q (q (w 0x194587458189aa 0x3f400c843c8e67 0x1c1446f870f0cba 0x3cc07582fe8e8f) (w 0xaa414d8c308ea3 0x329c0258cae8ebf 0x20ee24d83928edb 0x10e401980191009)) (q (w 0x212607b80fd087a 0x72243fc2171569 0xc0c22e48ad8536 0x33d459748af8602) (w 0x22f61fa89369167 0x186c4d08ab71475 0x9342e6827f0596 0x240c15287e49207))) (q (q (w 0x1152481c8cb107e 0x242e4528a0d1406 0x232c486c2a5107d 0x1c9c38e80f49233) (w 0x6141608a63028e 0x24643f2827f147e 0x3d641a83631206 0x2cfc613848d03ed)) (q (w 0xf1c44f88a5122e 0x3ec4e686550ca6 0x1544286852d1146 0x2e3c62c40fb867a) (w 0x9ec60b82dd09b6 0x14b407a87cb048e 0x1ebc032826281eb 0x6143e5826f0502))))) (q (q (q (q (w 0x28841c589d70b9a 0x20d407a80df05ba 0x3d4245883681eb 0x112c1b18d0881eb) (w 0x24cc48640f581ea 0x189c3f289250f96 0x1f2c09f87a0891b 0x6e441f87830562)) (q (w 0x338c2258bbb1066 0x6e65dd883304fe 0x18bc2c68c710725 0x331c60c85210616) (w 0x227c452891712a6 0x14342ab866d0cd6 0x1bee60c86fa8e3b 0xfe41888711114a))) (q (q (w 0xcf428685571456 0x98c0c3818902b6 0x331c37d47a180ca 0x1c7c392889f0dda) (w 0x15b42da858b0a42 0x8743b484170f42 0x61c38e81ad0422 0x1ff40ad82630312)) (q (w 0x14342ab80651072 0x39c44986ce8df7 0x9b41388ccf01da 0x54c1cd471d848e) (w 0x1c740c280650352 0x298c393867504f6 0x9ec2ab871d030a 0x1f9437d87cb1842)))) (q (q (q (w 0x68424688370372 0x20cc07a8841106a 0x305c3d740f59776 0xedc61c40f581ea) (w 0x128463c41b9872a 0x1f2c4d687c90f4a 0x177c2e08b66876f 0xa4e14984c6891b)) (q (w 0xdb65a2833b06d9 0x4c41ef83e51815 0x1bee20f843887cb 0x172c2ce835f08c9) (w 0xd7a38ec61b0c3a 0x3c45f7472587a6 0xf6e1ed835c8f43 0x1172481c0f10009))) (q (q (w 0x11ac222490d88de 0x12b400984469233 0x247612385d48027 0x7a60f48a2d0a51) (w 0x6da4a2c4cb175d 0x2ba0dbc2790326 0x154c56640af80d6 0xad42b342798a1a)) (q (w 0x1c6445289170d86 0x159e19e850d0e22 0x255e02d80551391 0x256e1f784a909f1) (w 0xf5a4b7c3550ccd 0xf5e0e281df03ce 0x20ba4bcc9a51109 0x175c44249a5925a)))))) (q (q (q (q (q (w 0xa9447b8886934f 0x27ea4e4c7f7136f 0x21443fb89c908a2 0x2146313847708d6) (w 0x269a4e4cc3312ed 0x27aa428c88510a2 0x24624d3c4bd07d6 0x2466212802f0056)) (q (w 0x25e44288c171109 0x14345d048519082 0x27862148b1c92f3 0xc6a4f3c4730a01) (w 0x56c4bc431b8752 0x27ce2658be292f3 0x24da501c4df142d 0x22fc3e64a0580ca))) (q (q (w 0x284625288df117f 0x28866828a690cfd 0x2a512c57f19dd 0x13da1a4c3510692) (w 0xca422443518e66 0x28b646587da8e67 0x1f3a51dc065101d 0x305c3d24a3f975a)) (q (w 0x2a2e3858718949f 0x1f6c2198b290d45 0x1c0cf4ab18f92 0x1f2c49687c89577) (w 0x23dc2284ab19562 0x1f6c22586a31587 0x17641408ab106c6 0x1b1432e8cd4961f)))) (q (q (q (w 0x2c761fa806106ea 0x2cac07780e9115d 0x1e9403286da81d3 0x26b2457cab1182e) (w 0x1f6c4578b8d15d2 0x1de42198ab106c6 0x2cae00380da915f 0x1f3445789830f95)) (q (w 0x166c61b48af961e 0x2926524854e9683 0xcdc515856d0c01 0x1f4425089ad1492) (w 0x19423587cb06c6 0x17242eb8c170f4a 0x1f345a08b5b0a16 0x2da43ed8ab1161e))) (q (q (w 0x1f6a515c7db1682 0x50455e4a4991ee 0x17bc55b8996957b 0x227c08b856d0c02) (w 0x2af43b088d50d7a 0x155445787c304fe 0x305c3d28a2b0fa6 0x2ac41b189ad0fb6)) (q (w 0x2c3c3e6846b0f96 0x2aca300ca490fa2 0x29e408b8279076a 0x227c48b870902ae) (w 0x1aec4e5867511be 0x14342aa86c50d7a 0x227c6148b66876b 0x1cb407e865511be))))) (q (q (q (q (w 0x238453c48af8d16 0xfac1f788af150a 0x18041dac3b5076e 0x11ac3e589ad00ca) (w 0x1f341b187d50f8a 0x155451687dd161e 0x305c3d28a2b0fa6 0xede52487d11562)) (q (w 0x1f1421989ad0769 0x1f442aa83630faa 0x19621dac7a500ca 0x1d4407e891b154e) (w 0x11045c38bf1060e 0x1941da87cb084a 0x1e941b18a2d0fba 0x28ac3e98ab1182e))) (q (q (w 0x1f341db8a490fa2 0x1f0a1dac7db161e 0xedc2ed83b504fe 0xede2018404876b) (w 0x1a8a202c3b5147d 0x1f3c3ed840517ee 0x57457a43b5876a 0x176e1a08370880b)) (q (w 0x2942300cb250db1 0x15b40c18713030a 0x15442db85b90b16 0x291c5ad41838a1a) (w 0x32606482908e27 0x19a63ec827f0cd1 0x1f62457c4e7160d 0x237c37948d59306)))) (q (q (q (w 0x246e1fa899e91c3 0xf6a4cbc3f513a9 0x143c536854b0096 0x10245a5404b92ea) (w 0x28b61f684f09457 0x30c22f84930ba9 0x15dc5af40c3817e 0x13e251fca170927)) (q (w 0x3c423249c39386 0x16c02a8624948f 0x3c409b812e9493 0x329c3b6835c94a3) (w 0xd0419d8c4c8edb 0x11ac212845c94db 0x29e62bc8b5e88bb 0x24e62ce84e31271))) (q (q (w 0x240a2c9c5930c21 0xd642304903826a 0x93c0758270954f 0x10a406784469563) (w 0x31ec3654abd8646 0x2c3e25f858d1112 0x2ec43c980bf0601 0x3bc553445d88ba)) (q (w 0x193c15482bc8f27 0x184459781fb0bd2 0x1846345869f0bc6 0x2ca34fc00d1655) (w 0x250c11340b3812a 0x250e1978adc844f 0x11ac5c3845d1501 0x1d44577445d884a)))))))) (q (q (q (q (q (q (q (w 0xef41984325864a 0xf142f540298052 0x17ae25f8796877b 0x4b2057c40b015d) (w 0x93408182750142 0x7de29681f68817 0x164c2f481fb10b1 0x178c2618c2f1132)) (q (w 0x108456d8b0e8bd3 0x146c44484550622 0x227c3748721167e 0x143425f87550eae) (w 0x146e2a88961067a 0x1084587831119d9 0x148422a8b3f006e 0x146c2a88a631112))) (q (q (w 0x1d5444f84bf067a 0x1d5c39086bf0dd2 0xec418c451b8a1a 0x327a290c43b0872) (w 0x99c318435386a6 0x9d2318c24704b6 0x1e5e0cd8a310416 0x2166008874106b9)) (q (w 0x34287854d07ba 0x96a217c42f085a 0x4212dc24704ca 0x143c24a4a318696) (w 0x2a9e21684290b96 0x2a9c12d842f0a95 0x216212dc50f018a 0x152c13a83dd01d6)))) (q (q (q (w 0xa3c2fa800d0a9a 0x143c123825b0baa 0x14941dd8a3087bb 0x225412b8a590a4e) (w 0xf7431880d1017e 0x175414885f5051e 0x96e123850f04b6 0x143c0cd8b57039d)) (q (w 0x95c5f643dd84b6 0x2fc3cb8271039e 0x143c1ee825b048e 0x18c60bb825e885f) (w 0x96c1ee842f19e2 0x97a12dc2470a1e 0xf760bd8d2114b2 0x10be28789d908a5))) (q (q (w 0x216c229c4bf17f9 0x2166442884d107a 0x10be42c842f1105 0x15240ce83dd0601) (w 0x96c123850f0a96 0xbfa4ecc59710b3 0x149c0168a5906a6 0x91c28781770c62)) (q (w 0x16a427f402d84b6 0x12441cc83310a46 0x10bc14785d50862 0x12413d827508fe) (w 0xd4c0ce854d144e 0x162c12d82470a1e 0x2494409442f90b2 0x73c12d842f0923))))) (q (q (q (q (w 0x143c1ee802d13b2 0x34841ae43dd848e 0x1e5c2a680490602 0x143c1ee819b0b46) (w 0xf7642c825b048e 0x109c50b8977001d 0x12413a828f0baa 0x73c123854706ba)) (q (w 0xf742878b1516ae 0x5ec409435d8b32 0x161c17f442f833a 0x249421745478a4e) (w 0xd742a6819d0a8e 0xd761ee850f04b6 0x674180817b0a8d 0x96c287854b0a92))) (q (q (w 0x348424843dd87ba 0x143c1ee835d06a6 0x5ec248435384b6 0x143c12d854706bb) (w 0xd661ac8c9e87bb 0xbfc19685990015 0x10bc1ae8526885f 0x66c01681cf1252)) (q (w 0x96c123854d0a92 0x143c1a9835907ba 0x2c4948c8e86bb 0xc040bd8527065a) (w 0xf7412d8247005a 0xd741aa850f06b2 0x5dc543402d86a6 0xc3d8425b8586)))) (q (q (q (w 0x285c29143538f5e 0x20f4001884c86bb 0x9cc123828887bb 0xc8c53c442f84ea) (w 0xe541cc84ea8923 0x151e64586248a4f 0x7ec59745879592 0x135433745a39132)) (q (w 0x1e5e23988ee8cdf 0xf9242cc42b1289 0x15544dc43e589d2 0x25161648a5091df) (w 0x124dcc55f1615 0xeec0dc4005826a 0xeee19c89a68373 0x89a4bcc55312f1))) (q (q (w 0x87469242278282 0x5461d58150934f 0x255a0dfc1bf10fd 0x16420243ab80ca) (w 0x6fe0df821a880b 0x48210dcad70c21 0xc7c249461197d6 0x21fe2f88a4a8927)) (q (w 0x164a4abc4cf0251 0x179c39b83930986 0x211400188348987 0x178c1548aea8bcf) (w 0x27663aa8749094a 0xf02513c3ef1901 0x284a518c08b0afe 0x2140574a1384ee)))))) (q (q (q (q (q (w 0x292e26a8502815f 0x1fea528c4d50c3d 0x32ec0e747fb89a2 0x244616f891114b3) (w 0x29662e8824d14b1 0x2446137824d1221 0xc6e1b9831b06e1 0x1b2c4028a490bb5)) (q (w 0xdb620e841f06da 0x31522edcc170f7d 0x170c4844a798aae 0x24941da4a878bbe) (w 0x22544da8cce954f 0x106c68b4adb81be 0x121c1e38c4c95d7 0x272c21d888915be))) (q (q (w 0x194c32c88df114a 0xcf42aa841b0caa 0x106c4e888ee95df 0x38c57780fc93a3) (w 0x21ec4398aeb01c2 0x11bc42785db00ca 0x1842577c475107e 0x5f43c7802b0272)) (q (w 0x2f3c5af81e70546 0x195446f843b060e 0x684577863701fa 0x106c2ed882d00ca) (w 0x2a9c128846f109e 0x2a1a0f3c475107e 0x79c4348a7502b6 0x213c41f841b154e)))) (q (q (q (w 0x20b42ed846f08ea 0x1b8c2e1862283cf 0x12360ad848d0bbe 0x175a18dc3470635) (w 0x24220f3c97503ce 0xc544bf43479a1e 0x1c3c2f5431580b2 0x32922e1c6530cba)) (q (w 0x176e25f86ef0e1e 0x19c4eb81250fb5 0x10ec00c88830a42 0x2b8461e85bf056e) (w 0x1b644c386ed0eb2 0xf141e483ed07d6 0x106c40a84f70bd6 0x19e2ed8639097e))) (q (q (w 0x6bc3ed81250f7d 0x10ec01a888313ae 0x2f5c30682b70b7e 0x222c1e283cf10e6) (w 0x237c45288c1130e 0x18e403387050e06 0x12fc20d844b0bb6 0x19e0f38882806b)) (q (w 0x322c56480e10631 0x237c32b843b01ee 0x6be20d86a70d52 0x220c0338bbd10b9) (w 0x165c1bc82d48b7f 0x17642eb85970e26 0x16fc4348557105a 0x1efc441806710ba))))) (q (q (q (q (w 0x16fe492888286f3 0x29c42e4857906f9 0xdee25b837b0bb7 0x9d22edc5db0c35) (w 0x80c2e8817d1576 0x28ac1be85af03be 0x32dc2bb8bf50812 0xb745ce85db09c2)) (q (w 0x16fc1bd869101be 0x1554434882d0bae 0x220c1bc88730aa6 0x31044c343798f7e) (w 0xdee32a86e71592 0xa5c32785c31591 0xdec46f82a10a42 0x128c07181af1a0a))) (q (q (w 0x2c8c31e86910c6a 0x1f6c0d7c4bf0836 0x19c42e881510f6 0x9ec56d869086f7) (w 0x21a431387f506f6 0x12fc3df85530aaa 0x19c42e8379110e 0x76c371437b9106)) (q (w 0x1a4421d837d98fa 0x106c40a85590e52 0x3f41b589e28a43 0x141a2acc0651666) (w 0x14841838319002a 0x18d425180e30ab2 0x143c0168b230d22 0x12fc3df841b10d2)))) (q (q (q (w 0xde4443837b10e6 0x3f218cc06710ba 0x37c31a85c3006a 0x217425f869101c6) (w 0x76c377403580ce 0xd41c9803918fa 0x2c8c31e86910946 0x12fc20d881510f6)) (q (w 0x1efc01cc06710ba 0x155c1bd8379110e 0x220a0edc7bf0632 0x220a18cc7f50c4e) (w 0x165c3894379954e 0x10244be873c86f7 0x13842e685f3196e 0xb745ce861d0c32))) (q (q (w 0x17c4270861a8a43 0x2d3c06e819e89c3 0x73c11a8a2481bb 0x1dd406e8275049a) (w 0x56c1a389a7060e 0x32722acc4090f7e 0x15dc18f852301ba 0x32dc204855910d2)) (q (w 0xdec290859f09c2 0x324206ec2dd173a 0x6bc2518315006a 0x37444380391646) (w 0x205443d869101be 0x76c033885d0836 0xd8c3df831906f2 0xc841e040359106))))))) (q (q (q (q (q (q (w 0x28942bf8cad03c2 0x2e7465b80dd0812 0x221c16e8a7109c2 0x106c01a84b7097e) (w 0x220c0ed806710ba 0x342a01ac31906f2 0xd601a888300ce 0xe601a8c171105)) (q (w 0x37621584df148d 0x9342fa84271709 0x2c541a581cf196e 0x6be24984910a1e) (w 0x3132033c06710b9 0x10f421c841d083e 0x786123827083b7 0x86218cc369121d))) (q (q (w 0x10f437983c5095e 0x1b8460387a312f6 0x1c6c38c865d0d86 0xdf45a14219861a) (w 0x12f420d83930872 0x178460e43218972 0x12fc1d687dd0bfa 0x1d3c5568aa1096e)) (q (w 0xde646f86e10e0a 0xea45508a110e09 0xe420d8379086a 0xde63e587cd0d46) (w 0x2ab21bec8bf0f95 0xdf446f87050642 0x1f2c351803906f2 0xc863e687c50faa)))) (q (q (q (w 0xde607b8d0d01f9 0x16c21bec4bf0b45 0x129419043c593fa 0x231c3e783218866) (w 0x10d63e4847108f2 0x137e25288d50f95 0x17241db8cfd0c31 0xede22c859710fe)) (q (w 0x1f341db89d10fa5 0xd8c28989ad175a 0xede3ec8bf70f96 0xd8c28989ad13a1) (w 0x156609c87e08a43 0x15642818bb7116d 0x1f6429087cb08ea 0x2432281c6690f86))) (q (q (w 0x2eb43e6455989aa 0x140e3ec85030aff 0x28240ab86f3112d 0x1d6c3aa867511be) (w 0x55a2dfc0650aae 0xaec32783670ce6 0x2cbc3078c2f089a 0x15342c581850b7e)) (q (w 0x178c03285570a92 0x31f407c4157866e 0x8643718ccb0cba 0x144c3e287d5146a) (w 0x23843aa421980ca 0x142c10c84c30726 0x1f4c3e287d502ae 0x15bc257899a82af))))) (q (q (q (q (w 0x1af446f8a348433 0x144c4d6815712f6 0x178c20d821906c6 0x25ec453844e82af) (w 0x106c0ab8339098a 0x1f2c4d68bad0f9a 0xedc3ee850317ee 0x144c3ec86690f86)) (q (w 0x2b8a0abc4ed06c6 0xcac22442198672 0x1f0c3f083b486cf 0x295c62c43b78cd2) (w 0x140e11a8d06889b 0xed4334829b0f85 0x15dc45b85048a93 0x105c1208417027a))) (q (q (w 0x258a2dfc50f182e 0x15e42bb823d158e 0x8f628789570482 0x2d7c0a78c5d0241) (w 0x8f4206804b0b52 0x2c542df83b70272 0x15240ab87d10a1e 0x112c33483b517ee)) (q (w 0x53e1b18c170f4a 0x2b7c3b082e90d89 0xd8c3d583e9082e 0x4a20abc7d30aaa) (w 0x1b6c5074129916e 0x2b24346423d8ef2 0x152432e86750552 0x22244ee86ef01c2)))) (q (q (q (w 0x4e40948771096e 0xd8c3d587c50faa 0x55c20d87d30aaa 0x19a43e1823d043a) (w 0xed460b87a500ca 0x8f611e83b48253 0x14842d387650fa1 0x22dc26c80851676)) (q (w 0x1d8409e815709b6 0x19411e87d30252 0x4f42828c170f4a 0x1f2c0ab81290ec2) (w 0x53c60b87a517ee 0xed421a85d68253 0x4a60948c170f4a 0x15fa0a7c1390a11))) (q (q (w 0x137c1da41298252 0x2c8a0abc1290f9e 0xa6c1548a2f083a 0xa342e3423d97fa) (w 0x38438283cf1372 0x13d44b2829b0576 0x19041548955169a 0x1a5a146c4bf0bc6)) (q (w 0x230468282a91596 0x1c3c38186af114a 0xede14d864e85d3 0x10d625f8d1109ed) (w 0x226426fc8f31a09 0x10d43458c83076e 0x1f54146849b05d2 0xaa425f88ab0f8a)))))) (q (q (q (q (q (w 0x1f0c09487cf0bc6 0xdf2146c3b50cd2 0x17aa174cd0511e6 0x10d635286ad0e16) (w 0x155449b83ef0391 0x7264a68421097e 0xf1221bc4a5086d 0x29cc30b85790b92)) (q (w 0xf162ce84e91946 0xe4c1bc8c130f49 0x197438584f707d6 0x1d6c3ac849b0952) (w 0x2d6c2c58c0d0c82 0x11643ee85e3097e 0xed43e287d50f9a 0x13a609487cf0f92))) (q (q (w 0x2ab438188c11165 0xed43e581290f9e 0x14863828a268a13 0x312439c43b38766) (w 0x6540d88ab1045e 0x28822a4c0f10502 0x183c3ad829b0d5e 0x205c1f78a691906)) (q (w 0x1e9425080650552 0x2d6c2c583590a92 0x1f143ea8513061a 0x178c3e586690f86) (w 0x11ac0ab8509076a 0x15fe09487cf0bae 0x27622d3c2a91905 0x169c30745bf8e5a)))) (q (q (q (w 0x1f143ea8a690b7e 0x178c2eb846b0f96 0x1f0c09487cf076a 0x1afc1b745a78cd2) (w 0x289c4b1870701ba 0x1f3c1d383ef0612 0x175c23587cb0252 0x14243d280650b4e)) (q (w 0x2da42c585d708d6 0x1f444b781290f9e 0x1f741ac85490afe 0x37622c84e90f92) (w 0xdbe1f58339126d 0xaa44558421076e 0x178c25f828d05d2 0x1f3c1da87c50faa))) (q (q (w 0x19433487c30252 0xdee16e837a851b 0x1e94250828d0fba 0x1f4409487cf182e) (w 0x139c53343b78f9a 0x1f3a274c1290f9e 0x178c0ab812912aa 0x7c41724509876a)) (q (w 0x1abc3ce88ad1182 0x1f5438787050e06 0x1f2c33487c30f8a 0xed42f185d708d6) (w 0x15fe4be8cce8a93 0xfa42bf8541148d 0x130425d85491542 0x1f3c15b8509096e))))) (q (q (q (q (w 0x11ac3e585cf0252 0x1f4427487dd0bae 0x2fe2284c3b50a1e 0x205c25b83e912da) (w 0x41c2a1806508ca 0x3c456987a50942 0x4a43e78509182e 0x1f2c0ab85cf0ba2)) (q (w 0x13a43ee85d708d6 0x1f2c4d683b50a1e 0x37428783b708d6 0x219206ec7c90bae) (w 0x172c2fb8a47073e 0x26645178600820f 0xece25285e30766 0x41c1d984190ba9))) (q (q (w 0x333c16981d10536 0x3c41378271056e 0x1482083c6090bf2 0x12ec08341d18f3a) (w 0x11ec0e8823d096e 0x175c3e28433094a 0x1f0c09487cf0f92 0xed428887d10cd2)) (q (w 0x2362083c0dd0fa6 0x12fc28d8899056e 0x41c3e588d50f9a 0x4a43e787c50faa) (w 0x3743e987c9076a 0xa3452741078fa2 0xece032880c851b 0x26b41d982810f49)))) (q (q (q (w 0x1f3423581570f96 0x15442eb8107051a 0x3743e987c90fa2 0x2a841418760820f) (w 0x272c382856d15ce 0x107436f88df1336 0x4a43e785e50de6 0xcec4dd4283876a)) (q (w 0xecc3d2428d87d6 0xa0e2a882830767 0x2ab218cc3191019 0x25ec26489cb0e12) (w 0x1bf418c82810f4a 0x74414682830d12 0x11ac0ab87cb135a 0x175c3e287d50896))) (q (q (w 0x15441da81290f9e 0x3743e987c90fa2 0x1aec48b81f683a3 0x1542b381648507) (w 0xa0c4778371056a 0x1544146850d0f8a 0x22020b2c1290f9e 0x25921dbc3ef0ade)) (q (w 0x592250c4b90842 0xa341db83930cca 0x154428687c50faa 0x4a43e783b50942) (w 0x23a41d5870282cb 0x143425e83eb09ea 0x1c8c0fb43ab8aa2 0x292407d44c98dd6))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c63e84c91832 0xc2c18883ab0726 0x1f143ea84a102ca 0x13a609487cf076a) (w 0x292419f84ef1399 0x3062284cc7d0c5e 0x1b2c2a885090992 0x1f143ea84a90726)) (q (w 0x4a43e784e90936 0xa0c15a44c9876a 0x126c2a887c50992 0x1f3c1da84e90952) (w 0x28145ca42838252 0x1eac14184bd07d6 0x1f3c3e281d10f9a 0x1f442a8850d0252))) (q (q (w 0x74606e87d30f92 0xa0a15ac0df0d69 0x1f3c3d582b50776 0x3743e987c90252) (w 0x2a8445887048507 0xecc11c8182856b 0xad41f483f50ec2 0x11ac0ab87cb135a)) (q (w 0x41c0e882830f9a 0xed409487cf0bae 0x3743e987c90fa2 0x25ec4d884f4820f) (w 0x1b7c46f89cb0e0a 0x60e5c480df087a 0x1b7c38b8b0d159d 0x60c3d28239087a)))) (q (q (q (w 0xad41f483f50ec2 0x11ac0ab87cb135a 0xed409487cf0bae 0x1f4c3e487d10aa2) (w 0x41e08385d301ba 0x60e25f851b0435 0x1f541d584a102ca 0x14342a883b70f8a)) (q (w 0x5961da81290f9e 0x12fc28d82a91275 0x7442ec42838bc6 0x5940e8c49b0506) (w 0xed43e287d5076e 0x19a43e181290f9e 0x1f243e885510a1a 0x1f4c08387cd0f56))) (q (q (w 0x1f540e8416581ba 0x19a43e187cf0f8a 0x1f3406e87d3076a 0x5941858129020e) (w 0x13a20e8c7c90fa2 0x7441d584a10306 0x1f3c1da87c50faa 0x41c3e687ab0252)) (q (w 0x59418580dd0fa6 0x242a083c7c90fa2 0x258c32989770b92 0x13842aa896b142e) (w 0x305c16e87a5078a 0x6142008c1e82cb 0x54c30c8bef0b16 0x14ac2e485d10a16))))) (q (q (q (q (w 0x15dc4bb80650aaa 0x305c50b89630f4a 0x37c16e8b9d09c2 0x194c4d5416582ca) (w 0x30ac15c81c88307 0x24dc1f58183114a 0x1e94032855505d2 0x1f0c1da87c50faa)) (q (w 0x4a43e784bf0cd2 0x1ce41fd87788307 0xcbc4aa8193095a 0x29645f382b704e2) (w 0x1f3c60181b11222 0xa041da85e30252 0x1d8411c89508393 0x27ac39c83f502e6))) (q (q (w 0x72406f80ed01ce 0xa0409487cf097e 0x11ec0b287dd0306 0x1f242eb844b0f56) (w 0x41c06e87d30252 0x6e401181bc82cb 0x6c40b68be7045e 0x37414080f11806)) (q (w 0x5943e6846b020e 0xa40f540238bae 0x15e40b68be7045e 0x41c2738b8f14e6) (w 0x175c0b287cd08d6 0x15e454c40238046 0xa62738b8f14e6 0x169c14d82a9145d)))) (q (q (q (w 0xa43ee823d0976 0xfa41f783f50ec2 0x1e94032855511d2 0x1f3c3e487c50046) (w 0x1f4c33487c30252 0x55c083851301ba 0x5943e6846b0f96 0x76a011c3b50bae)) (q (w 0x2a84382802991be 0x41c1b28318820f 0x11ac3e5833b0682 0x4a43e785d702ae) (w 0x1f3401187d5076a 0x1f2406e87d302ca 0x231c1908a4e8047 0x175c011836308e2))) (q (q (w 0x8e1da81290f9e 0x13da06ec08313d9 0x7cc29e410787d6 0xeb42fe412983de) (w 0x30520abc4a909e2 0x8c3ec41658852 0x5ce168876c8047 0x29720c1c05b06e9)) (q (w 0x129c41f41b187be 0x6f60a981ea8373 0x726208857b0781 0x2a220e8c64b0d89) (w 0x28fc3f8423d89c6 0xad63bf80228507 0xba64278039107d 0x2e64493802b0a0d)))))) (q (q (q (q (q (w 0x339218cc4770646 0xb9c2d885b90416 0xb9e26784968417 0x822190c34d0705) (w 0xf8c0964209883e 0x9dc011433b825e 0xd362698a7084ef 0x3ac3a883010705)) (q (w 0x27cc1a4437581e6 0x132c5c84383943a 0xece23988f48757 0x8a1dac6790045) (w 0xebc01143b794fe 0x66404b820e875f 0xf1634d82bc812f 0xf8e09b8a43156d))) (q (q (w 0x100625284ad0f05 0xf1224bc4a910f1 0xbc39543c58cee 0x133e02481308993) (w 0x193c271c3eb1665 0x2a1414b8d051442 0x1ab438782a1144e 0x19407e865b0cba)) (q (w 0x2bfc682868089d3 0x230435684c30542 0x194c32d85c307de 0x12fc03280fd1666) (w 0x14266828cc089e3 0x20fc23584f1109d 0x13a643d881509d2 0x20b40d7847105d1)))) (q (q (q (w 0x305c2eb87bf09d2 0x162c01680230a5a 0x143c22c888716b6 0x13c61528022835f) (w 0x6be47b81af005a 0x15dc12689290015 0x146e62f81cf02fa 0x5e429181610481)) (q (w 0x11ec4ce851b0af2 0x1f9458a802d0bae 0x1fdc47b87f50bc6 0x13b4313850f08b2) (w 0x12942878b5b0b32 0x189c3f288f70fea 0x20c14881ce82c3 0x141c21f81210236))) (q (q (w 0x2d1c3b18a8f13f2 0x1d64158870b0ef6 0x11ac3f38c0d097e 0x166414184270b16) (w 0x2d243fa802316b6 0x175c28784590fee 0xb458a87e302c2 0x189c0d7850f182e)) (q (w 0x10ac133846082c3 0x11c45b98c05069e 0x1f9421383188507 0x30343aa88df181e) (w 0x1fd43f882830fce 0x305c0b087430926 0x116431385990fee 0x143c5ad858b005a))))) (q (q (q (q (w 0x11bc0914161835e 0xa0e196800a835f 0x210a148c1e710b9 0xa943f443198006) (w 0xb4011847508b3 0x118647b82910c4e 0x482249c4590045 0x8c158877b19ba)) (q (w 0x12562fa84948a37 0xac24984f10a35 0xb45e7850717d6 0x23dc148850f0c4e) (w 0x149426482408927 0x13f42d4804a8483 0x99424a44c988de 0xf6c1f0854d0016))) (q (q (w 0x1c28785050096 0x152c13381328097 0xa0c333859907be 0x143c06485f5051e) (w 0xe7c6338a188507 0x2e1414a843104ca 0x176402584fb0506 0xcc40038009049a)) (q (w 0x73c06484c90aee 0x2c5401682410af2 0x1164287846f08f2 0xb401184610926) (w 0x175c47b82910c4e 0x2072004cc1702c2 0x108c2c3404b81ea 0x3f408486548193)))) (q (q (q (w 0x906154868082c3 0x1f8a126c4d51771 0x9963f587e5091a 0x8a141c48d10d1) (w 0x11c446b40018002 0x20ca147c48d1042 0x24429828f1306 0xc1528034851f)) (q (w 0xa3c42181a11066 0xa4201ac821125a 0x20cc2288295854a 0xa3c4218853091a) (w 0x68401a83630012 0xd431387e8806b 0xa3e60b87b2806b 0x24940114035806a))) (q (q (w 0x20c201ac0350663 0x1234417404b8096 0xf8613287a687b7 0x24cc1f082a503cd) (w 0x24940118bf70012 0x1764140827f006a 0x8a01ac03512ea 0x114c3f341e7850a)) (q (w 0x20fa140c2a50fee 0xa1643487bf091a 0x17442a7845b1935 0x30dc58a859b0336) (w 0x175c23582850337 0x244928023182e 0xa140cd882c850b 0x24cc416419b8bae))))))) (q (q (q (q (q (q (w 0x1942ab8c6a850b 0x16dc1f48b328863 0x13a42c584310422 0x213c011852d097e) (w 0x305c3df800910d2 0x249414289330fea 0x176413f819b0bae 0xdec443419b806a)) (q (w 0x66e01a89330336 0x24b4238893305d1 0x9a20cdc5d70336 0x8c0cd85d9054a) (w 0xa941f04269924a 0x24134846b08e2 0x176413f85d7182e 0x9a649280230336))) (q (q (w 0xa04476817517f1 0x182422584a50836 0x13c44644175897e 0x9fc0cd826902ea) (w 0x249401185d70bb2 0x2dac17a4281806a 0xa1636286bb0cea 0x1b4400a8c7d05f5)) (q (w 0xbd42c9819d0e6e 0x1f7c25f852d1182 0x2d1c0e98220833b 0x1c0c10087d7053e) (w 0xa1410c819d0cd6 0x1dec0ad855707f6 0x19427887eb0fde 0xac4004828101ea)))) (q (q (q (w 0x9a40ba85e3097e 0x8c2ec827f0336 0x1e9a004c035124a 0x9fc0cd8c17054a) (w 0x2449280230bb2 0xd41bd87f68013 0x3d649284f0806b 0x9fc00480350336)) (q (w 0xd542a740098bb2 0xdd447340358b32 0xc607803882eb 0x67625c8a8c8337) (w 0x9a6212846b0881 0x20ca140c3670015 0x109c22142858632 0x1eb418687ae85eb))) (q (q (w 0xc66005830285f7 0x1f9a1b3c3d10525 0xc621bac7e50006 0x11c44164319801e) (w 0x1aac27a437b85d2 0xdec23b882c87a3 0xf8631387e686f7 0x1cc2218c59117ad)) (q (w 0x181c3df44538a06 0x10f408b856d0bf6 0x11662a888df113e 0x110222dca390d8d) (w 0x5dc12c4461942e 0x50411d8bda84b3 0x4e00980228283 0x120223cc7ff0045))))) (q (q (q (q (w 0x111218ec443063a 0x46451444458b96 0x20456e89430656 0x243de4493826a) (w 0x35c01144958f6e 0x132620684fe81af 0xcc2274c4e714e1 0x1282278c7bf0dba)) (q (w 0x275c01144fb8936 0x4cc089813089fb 0x92e12580228227 0x1382282c9810045) (w 0x5ac011451b85ba 0x97612e802282d7 0x8a290c8930045 0x9ec011453d912a))) (q (q (w 0x97e12f802284f7 0x36a130c2610045 0x34c01140db84a2 0x336066802281a7) (w 0x8a068c0d10045 0x95c01140d981b2 0x5be0b7802284af 0x8a123c2470045)) (q (w 0x5dc011417182e2 0x5ee0bd802282ef 0x5f2144c2510511 0x9440c0417d84a2) (w 0xe6e1cd80228303 0x8a2a0c9d30045 0x299401145439296 0x152e52f80228a93)))) (q (q (q (w 0x8a2a7ca910045 0x26cc01140cb8196 0x15be46180228acf 0x8a2bfcb3d0045) (w 0x2aac01145938d26 0x166e4da80228b33 0x2f922d3cb7f0045 0x2b6401145b184a2)) (q (w 0x16fe5f980228b6f 0x2fea0d9c1b30045 0x2b1401145c784a2 0x176654f80228bab) (w 0x8a2edca5b0045 0x332401142498492 0x17ae69080228bbf 0x14fa283c2510a0d))) (q (q (w 0x94466c453f84a2 0x17d648e80228be7 0x8a0dbc1b70045 0x23ec01145f793c2) (w 0x18061288bea8bf7 0x8a016c02d0045 0x2d5c011425b84b6 0x185e31880228c23)) (q (w 0x8a128c2510d3d 0x284c01142db85b6 0x7860f080228c3b 0x8a311cafb0045) (w 0x9640114631989e 0x6400b891e8047 0x20f400488368033 0x183c1b3889884b3)))))) (q (q (q (q (q (w 0xc42343678bc6 0x1094230463784b2 0xa6c120446188ce 0x18f65c989be8483) (w 0x13d2266c4cd0c3d 0x170c61f461f96f2 0x12741538c071326 0x195c064464b8956)) (q (w 0x199635286a9114a 0x1c3c5418c350d2d 0x194c32e85c31182 0x1c52333cd05054e) (w 0x199c3878885155e 0x21dc33285870cba 0xc5a332c6351022 0x10943cb43178762))) (q (q (w 0x262c5c385f28ccf 0x204a334c42508da 0x2fc1c14679975a 0x19e205fc66708da) (w 0x135433487950b6e 0x104c63640bf817e 0x10942368443017e 0x2fd44f9800a817f)) (q (w 0xe0e236874b0042 0xe822dbc1390ee1 0x2fc30385691782 0xe600180388ad3) (w 0x2d9a125c24b0cf9 0x4fc1604667900a 0x10a44ed80da8583 0xc8c22084490b9e)))) (q (q (q (w 0x1b45e4800e8cd3 0x109c2d883030e82 0x11044f788a10b9e 0xc82036c6690646) (w 0x1102190c00f07fe 0xc8c03685f70606 0xc8420480408bef 0x17ac2e7856e8083)) (q (w 0xc8c02085f68643 0xc8c5ae806d0642 0x10a421383188083 0xfc01e827480db) (w 0x124342403d870e 0x15e40bb852a807f 0x190434c88a88093 0x167434e43218bc6))) (q (q (w 0xfc01e456f811e 0x15be2b78360807b 0x1242cecccf0079 0x17de49385d10646) (w 0x19a640980d11865 0x10423b85f70c62 0x17de49385cf0646 0x19e625f8b7909ed)) (q (w 0x1ef233ec2d50c31 0x221433481b70cf2 0x16a43b986310cfa 0xfa420a83810b5a) (w 0x14ac2e485cf0bee 0x2134239885b124e 0x124020846908ee 0x4c30f41b78646))))) (q (q (q (q (w 0x6dc0b887bd0646 0x1dcc20483ff00da 0x11cc42d84bf082a 0x10423b8469109a) (w 0x17640cc861c8027 0x14c40d24381848e 0xe04464821d035a 0x23046678b2f0026)) (q (w 0x13dc38787030cea 0x54c1918049097e 0x11a4426802d10e2 0x17c239885b07d2) (w 0x5c43de84150ee6 0xd8c0208477036e 0x223453840138866 0xc8c0248013110a))) (q (q (w 0x4e02084770812 0x1c143a48b010be9 0x95c0b288128703 0x333c673854b007a) (w 0x213427a84bf110a 0x5ec191804908d2 0x11cc23b885b048e 0x10a41c041658082)) (q (w 0x594667803d1026 0x4c291856d048e 0xc8c02481b702f6 0x204a0b2c04108ee) (w 0x35c60a84290b3a 0x216c0b284ad0f1a 0x11dc009824708e6 0x10402481b702f6)))) (q (q (q (w 0x8a42d941658646 0x96c13b85d9089a 0x314212bc247005a 0x2dec0e7842f018e) (w 0x204c2d785b90406 0x1240208477007a 0x91c016817b0646 0x4c0b2851f04ae)) (q (w 0x12466781b702e2 0x32c444140138646 0x11dc19180130093 0x192415f40138082) (w 0x19fc0be88a513ca 0x8dc38181fb1372 0x2554320829f055e 0x21dc408832109ea))) (q (q (w 0x25cc25f85e302a6 0x1b2063c7450786 0xc8c60a8c330e82 0x2324152801282cb) (w 0x124020843306c6 0x12602084770646 0x2f9c161827d05d9 0x1240dbc2370646)) (q (w 0x4dc082811c8407 0x82a12bc03d12e6 0x204c17582570596 0x17440ef8601157a) (w 0x124416485790a46 0x124191820302fa 0x77e02084770026 0x9442f9819f04e9)))))))) (q (q (q (q (q (q (q (w 0x148c2e882c903be 0x30540e284910af2 0xc8c02485b102fa 0x151a0efc2030026) (w 0x1bbc365865d0c92 0x31c4a6849b0952 0xcdc047801f110a 0xf0c1ff834b070e)) (q (w 0x59420c84270e82 0x5e40108c151866 0x77c00380150056 0x32c444182030f7a) (w 0x204419181530092 0x2134239885b10ee 0x4c020846908ee 0x18642d4803c803f))) (q (q (w 0x10541df899e8057 0x33a2047c03d07d2 0xb1401540c7819e 0x12fc161808e8057) (w 0x354409802b110a 0x1ef442680c719d2 0x220c234847310b6 0x15e42e885c91952)) (q (w 0x7c4938c330a56 0x10423b80130646 0xac15288c88057 0x220c009843306c6) (w 0x7c02084771952 0x4e02481b70646 0x7e0d18c6304a9 0x279a015c4f10f79)))) (q (q (q (w 0x1a8415e40418826 0x260c3de40498986 0x1ec423b8ac2811f 0x23e04787bd09e2) (w 0x23e04785d70f79 0x13c2063c92d08a1 0x2afa0b2c7bd11ee 0x34c09041a389a6)) (q (w 0x54c48f41b78102 0x77e2918525060e 0x80e50d885906bd 0x7bc2dd420b88de) (w 0xd4c01541ef83e2 0x1ebc07a803883e3 0x23c3de86270f4e 0x241cf820a81eb))) (q (q (w 0xe415883308417 0x23c3d78bad0f62 0xea442442578eee 0x2ca43de425b887a) (w 0xb1626a8b90857f 0xb2e3de8cbf09e1 0xaa175ca2706d9 0x14342d542ed8c0e)) (q (w 0x5943da80090f6e 0x159a190c08f0f5e 0xbec19082ed0afa 0x1ed42a8802b011e) (w 0x1edc15f87ad02ca 0x1ef2176c7bd0012 0x2aca190c1530a82 0x1c7c5668a85144e))))) (q (q (q (q (w 0x1ebc3d484590e0a 0x1ed42a8850d011e 0x243db85f902ca 0xbac21d43238f82) (w 0x1c6448b86e10e16 0x57c19181170e22 0x1ee4176832102c6 0x23c3d782fb0f52)) (q (w 0x1ed42a8850d0056 0x1edc15f87ad02ca 0xae16587bd0012 0x1edc01584590d79) (w 0x1eb43d787bd0012 0x1ed404782bf05f6 0x154424a402b82ca 0x57e3d681650f6a))) (q (q (w 0x135409c85b708b5 0x1ecc23782bf0416 0x23c0f887bd0056 0x1f020b1c2570057) (w 0x7645598a83197e 0x1c5c38281171802 0x243c36f88df07de 0x129c2fc828d16c6)) (q (w 0x57c0b187b309e2 0x1ebc3d487ad05f6 0x1ec40158777011e 0x243db850d01ea) (w 0x1ec459481650f6a 0x2132015c7bd01ea 0x1282047c82b16ca 0x65c01540f5893a)))) (q (q (q (w 0x18ac28441178aae 0x1a4409415f9592 0x124a037c02b00de 0x664668416381aa) (w 0x177c015416581e6 0x10040dc878e832f 0x15b44c885188373 0x154c28680650c0e)) (q (w 0x7660ad8009108e 0x17b41158c951095 0x1dac4838603186e 0x23e40ec881f180e) (w 0x76600488470aa6 0x2dc465883d70b8d 0x21120f8c00917b2 0x7660d081f103b2))) (q (q (w 0x197433a8a6b02bd 0x76419841f18d5e 0x95e60b802a83b3 0xa3642681d983b2) (w 0xaa15fc4c11459 0x5c40154237846e 0x2074253878082e3 0xbae21b80388597)) (q (w 0x26142df8b530491 0xbee6828a4085db 0x7aa190c38f098d 0x33408d4323846a) (w 0x25409643538202 0xe06594881286db 0x1d1423b81e71585 0x1bc41cb839d0746)))))) (q (q (q (q (q (w 0xe8c1cb87450bae 0x141c063438f873a 0xc143a2838f182e 0xe5c1d1839d05fe) (w 0x260c40940c78de2 0x1b32063c0c70dfe 0x1bc41d183350702 0xe06063839d072e)) (q (w 0xe8c3a2848d04ad 0x1b3c1c0839d072e 0xa1c0154381818e 0x238c1c086c8850f) (w 0xe0637882ff060a 0xac00085590e69 0xcd4181830103ce 0xe741cb86f10746))) (q (q (w 0xe0406386cf0072 0x79e0088318818f 0x2ba180ca0f0071 0x2c7c01c40af826a) (w 0xa0606a82808607 0x50218cc395147d 0x259c01c41418822 0xe066438038866b)) (q (w 0xe2100c5570401 0x15742b8438f95ca 0x30e06280c2872f 0xdba062c55d1611) (w 0x7cc0f7436f897a 0x2a627780a883df 0x17a20f9c2d30815 0x8b401543918722)))) (q (q (q (w 0x8be117802a845b 0xaa0b5c16b0055 0x9f401542238446 0x8e611c802a84fb) (w 0xaa112c2250055 0x5bc015406980d2 0xe762ee802a82df 0xaa0c6c18d0055)) (q (w 0x65401541918322 0x5b60b6802a832b 0xaa0dac1b50055 0x6ec01541938326) (w 0x67e0d0819e8057 0x5f20bfc1a102fd 0x6840c0417d8342 0x1de0d080768303))) (q (q (w 0xa2203ac1a100e9 0x31c40941a18342 0xc1417f88e2818f 0x1d32063c0c70de2) (w 0x6542a641bb89ce 0x189c15286d08513 0x31ba063c813018e 0x80453c829f006e)) (q (w 0x9ca01bc06513e2 0x2ed217fc19504fa 0x9f4179430584fa 0x322c0af42f3846e) (w 0xcc21cfc6a70caa 0x111a1d1c813018e 0xf9464243bf8852 0xf960788bef05ba))))) (q (q (q (q (w 0x18aa1ffc1930745 0xddc22f44018df6 0x14ac18f8a9308ca 0xdde29583271552) (w 0x28f2204cb9710ed 0x102e27c84f70982 0x109e1178225039d 0x11a4221826b0c79)) (q (w 0x3542234429884a 0x20f4195c4250656 0x3c00583a2885f 0x11bc3fd400b8022) (w 0x4626a8830801f 0x10de2bb83290a55 0xc62223c2370b71 0xa943f9444d8732))) (q (q (w 0x17fc441844708a3 0x15dc0b8835d0b92 0x21c42aa840d086e 0xe641ca882b089a) (w 0x111a22cc47508e6 0x67a223c40d0aee 0x89c059445b812a 0x5f41d7808c8167)) (q (w 0x31440eb4027804e 0x940468145022a 0xb0c01385291866 0x33545968536804b) (w 0x16d4294858b0a16 0xf04012823303ca 0xcf422c8773081a 0x21c4239882b088e)))) (q (q (q (w 0x11d419483a1109a 0x8ec17840258aee 0xf0404382c3028e 0xca42bb8025081e) (w 0x9e1558882804b 0x11d401287f3120e 0xca41e080850f1a 0xc6a043c40f08ea)) (q (w 0x28240d681890036 0xcf437489411832 0x23635f88ef00ca 0x24a043c577010d) (w 0x190c1df83a30062 0x1e3433f80d70112 0x220c15582a9054a 0xb9414581f9120e))) (q (q (w 0x2ac1e5821d10ee 0x15dc1e0807b014a 0x2343548647081a 0x1940438773043a) (w 0x204422c85130866 0xca41d0884d10e2 0x943f984731056 0x1144441403188ea)) (q (w 0x14ac2e481710bfe 0xe641ca857706ba 0xc401284750652 0x3546734025889a) (w 0x1ee12182548063 0x251a043c4e707c9 0x2d82046c5330a6a 0xcbc4ff409396a2))))))) (w 0x45618f892a814b 0x51e6298b810745 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026874047126208553),(1,16979255381),(2,999893685813559441),(4,2040039),(5,14631420108),(7,136904298913999),(8,1013432525932642388),(9,15369674953),(12,12545173125540526235653),(14,7674764365205163180177),(15,51177428028172845508226540979454287876),(17,1031425481684394036),(18,1031448024290336973),(19,138555108630557),(20,126034427818946618085416966),(21,828759099600601128),(22,15504023604),(24,1117009816113569941),(26,127008023109798),(27,402915093772010783991493785836502584016900),(28,8322211925),(29,16980385985),(30,7674750865953166606471),(31,109414159106183),(32,1013431976244879520),(36,4259615213976084822127613064076123623452524590),(37,9187505487084370067540),(51,16912449632),(52,79723788034088),(54,117112150016204),(55,1116972981668618280),(57,1117003217700716560),(58,900795251014271017),(59,109960827576361),(60,14021056788617746849869),(61,169328347742227),(63,3837283095438514372616),(67,1148536114426151056),(70,7261734054629726982674217320636455),(71,103372308125991632708026390),(73,569517707998593450306912305286),(75,8781505959783715446919),(79,8301967182757513920662),(80,113260906021007),(82,8449581681490282053765),(84,85837312288875471045894170),(86,6493974569610130817159),(87,923348435066822791),(89,62871263783835430745636999),(94,1531274456545288211),(95,123709488275657),(96,1387137825644027909),(97,8338914728396796895379),(98,32946918338680239438708780),(99,80273342496821),(100,119998506430757941472149545),(101,118208037281844),(102,86321663205428),(104,117107988783156),(105,86321663090740),(107,117108525670452),(108,117107988668468),(109,702643465285042229),(110,7674624745370176069774),(116,1040453574210543748),(122,436899197473046557),(125,2555893126203498307718973206216712),(131,1585320401457242185),(132,15385724025360874119236),(135,140204511453359),(136,17114652865),(137,8191210138977971642510),(138,1031443075682607240),(139,69823804979414295523401801),(140,986376289861664908),(143,122606083801228),(145,1139534415481471191),(146,1387164214124494889),(148,13208337187766832341039),(149,454914145604149256),(160,923344037020311688),(163,65289927318509558187573380),(165,56826646987983072070380302455825514500),(166,138003005079700),(167,123709555343517),(168,2515281262251981731508037960089628),(171,114860939934234693262360653),(172,1117016416606322845),(175,53174799220554466331840345984330776582),(176,9334520931189321662472),(177,64987622045113203347824773),(178,118209446797447),(179,1315106069458231300),(180,10773348927599370608644),(181,95118829191208),(182,125905692565544),(183,90718635196456),(185,9408879935014238224577),(186,69823436044574059931443332),(187,125905692565556),(189,125905155432500),(190,774709854475821097),(191,1026915284114505769),(192,1026911433608568873),(193,12101532530700077006853),(197,4685909894469455093782),(198,11745419304),(199,123709756735648),(200,127005338427432),(201,11208286248),(202,15503515688),(203,15368355880),(205,186923486994517),(206,1540284404982276118),(207,1035923583015108649),(208,1116998273119723561),(209,140204712927447),(215,1139547610023682263),(216,126457260597391),(217,139102516387892),(218,101715899654184),(219,720662261773934644),(220,1135023664799686749),(221,1148536116775272598),(222,1062946280693661733),(223,17614096561584327188257083269163991089),(224,1013428677307343008),(225,4649056922773817245740),(228,1139523418821107852),(230,119688342114800850189107244),(231,12483674284),(232,2695441),(234,4575283464424686755886),(235,106115624288416),(236,139104932773974),(237,102762605791365006472323078),(238,200118431940684),(239,102770058924568306241937461),(240,101166211055668),(241,16980123832),(243,119860929085644),(244,69219341984059482428383380),(247,115465624213968196416708655),(248,589390163151691444905570710102038645342226),(249,7600900819470121091216),(251,59485508650031222213458178638443257922),(254,124825649438156246720233486),(256,10920927395334150545449),(257,69521536649081426923864264),(260,247613700593267213242439090180),(261,1121520016971981000),(262,72241213829253783685759111),(268,99135754568063921825587208),(269,945824578020912700774846922818),(272,32038895664264827462058000),(273,106114751782952),(274,11879702568),(278,97318390079528),(279,11879686184),(280,1720444883154198590),(283,12953460776),(284,11879456808),(286,1148554259388358860),(288,1842040974185340974),(290,15237452008780970213426),(291,1466420),(292,1148513574035103796),(293,7859020123015071555636),(294,123709555400861),(296,85771907293237),(299,2039848),(300,14227914836),(301,102769025321356900939997262),(302,828760198978109492),(303,97867541938228),(304,101166076821556),(305,255046176679795866753950859272),(306,68916594038346598693904425),(308,136903627808964),(309,972895731106521223),(315,12953526324),(316,108211847827263496127111209),(317,16711622708),(318,12953526312),(320,8043753310768690602117),(321,76170738909512337499529257),(322,1139533865390080096),(323,16711688232),(324,127008761233448),(326,16980295766),(327,136904230830120),(328,138555176222816),(329,262472306053458114634320543810),(330,1135044001738006581),(346,138001058529332),(351,12987079838376689000465),(352,15101075640),(353,12953575596),(354,15101255881),(355,106115221553327),(357,7822320292946741272648),(358,3948067158065498464297),(359,1720444882952806462),(360,17114456257),(362,17114325164),(363,17114456236),(365,8449568153646620778548),(367,124807321944214),(371,1126023616599310493),(372,138552828133500),(373,1531277205459083332),(374,77076695566629534834950196),(375,468418346611163144),(377,106115624075304),(378,120411020501140),(380,1540300898059345987),(381,123624471543818438381576233),(383,1040437629546577960),(384,186922815889437),(385,69825498636373),(386,106114684551208),(394,454910297111863301),(395,11953909040713455673348),(396,1040457422635442381),(398,74961665921339463051092116),(400,12913153249393488019533),(401,1062944630822281356),(402,1040449725718405317),(405,968391031631618181),(408,2039860),(409,68916298890444174362026125),(410,572010484829167686),(413,932349587209011350),(415,51682885574663),(419,31435797935134300738854948),(420,981902929958609095),(421,127008761307337),(422,140202833797292),(424,3579091732649990234134),(425,87971467518004),(427,8191322758109539254407),(428,127008761372807),(429,1035945575865450695),(430,8707894651365021622478),(431,1035941177416278150),(432,1035945575865442438),(435,63473212974266446591045718230008610878),(438,7010483408622471749767),(439,3837359664329499680776),(442,1139528367697559616),(443,74962108710752326002483364),(444,1842126185061433385),(445,1135044009858662472),(446,14093884498192760496175),(448,1878068120661958733),(449,69219305176157872622583941),(450,65289853509024612403519621),(452,17114603665),(453,138001461330070),(454,104465551376519),(455,53332622893141),(456,945824578020966750568317640748),(457,15053020595190753755202),(459,4021840609816753848364),(461,12349374516),(462,12415565864),(463,8437796863928817633481692595691538),(465,9798992004),(466,1819512527936405533),(469,123709756727497),(471,117110941655092),(473,1013427027905683604),(474,140202632290356),(475,14429986868),(476,120407261946004),(477,436896997912944662),(478,108211478896886720404004943),(482,3910998008641085620268),(486,12101532538946816909380),(488,4685968444013859799102),(491,139653413183653),(492,8302007724501015724182),(493,76774168810667520505061417),(494,139104865665236),(496,136903559659584),(497,106114751635604),(499,127008023109777),(507,257520848090801436303577874449),(508,13134568225872583925796),(509,14295474323),(510,123709488226505),(511,91819019894824),(512,122416283436329225825599492),(514,468429889805295621),(516,876608),(517,1010265462214946821299805749314),(529,188022797295635),(531,12483698728),(532,1117010919383703709),(535,9150553447190301286484),(536,38386973864497126689980463),(538,1445725305884565583),(539,125908377247908),(546,1130522268021588116),(553,7674683292164526555269),(555,139104060031148),(557,8486285992060509085737),(558,136904097587413),(560,8449622215536330580174),(572,101167016222772),(579,186923352809557),(581,17114652897),(582,454910296507981865),(583,124826092304153396034289690),(587,2576175538225075449395465035399212),(600,109957605916744),(612,123709958062285),(614,1148541614735728785),(615,8191250689517230866567),(619,140202833731774),(622,876630),(623,1724948480633724969),(624,17114554558),(625,436900846203641897),(628,17114521772),(637,563003285842878534),(638,136901949571124),(641,12483698833),(642,16711196724),(648,15436906723),(650,8707800064226833440901),(651,14093884496543895789647),(653,2089179),(654,436900847076057129),(656,828757449729155124),(659,1144037465621446861),(668,3991983132392807325053001755908692344842821636),(670,104465953898548),(671,7933000741446751100981),(673,136900204724276),(674,136903493492920),(676,140200685781044),(679,972894631594532916),(689,9371981930072179581093),(690,886396504000112941366606348311),(692,139103322169557),(693,107605761608481293115760645),(695,77077507525141292794757254),(697,1837536825003573292),(703,959367887646335028),(704,123709488177345),(707,14647975850254233051154),(708,1265559329550417942),(713,136901949448244),(714,16980476131),(716,140202162454580),(717,125906430828596),(721,1720444885033271343),(722,454903698096013353),(723,8449437545957482864692),(731,123709957972125),(737,1265581320789745743),(746,959376132037197876),(749,9335183005970116821044),(755,1139536064413335652),(757,1031448572971753524),(761,702644564997996597),(765,117110337593396),(773,1581201),(776,125909249400884),(778,38387232159450403762200638),(779,1031422182813761588),(784,1139534415078727881),(785,968391031027638324),(786,1787965337157812228),(787,2040001),(788,32038674262801896899411984),(789,1823994134176776196),(790,3318039),(791,1842008532686258180),(792,959382182840803380),(793,127008761045158),(794,6308945939),(795,1139537163924963430),(796,3547445),(797,50583239802902),(799,9334989362732958195845),(800,4686022494356415168604),(801,3318031),(802,3350799),(804,47832312872979),(805,21103644608692004916113431087076843537),(806,3173137230899041058820),(807,262470492037476332793191841836),(808,3350807),(811,3449113),(813,3514649),(814,3547417),(815,3318043),(816,3547421),(817,3252517),(818,982999348172499781776480477213),(819,6896281739058409687844818612436996),(823,15101255893),(824,3481897),(826,3547433),(827,1769972931565568044),(829,1783483730447679532),(831,1819512527466643500),(832,1842030525603495980),(833,14499618272979467206722),(837,14942340130748496445506),(839,139103322087600),(840,51682885672982),(842,2150190453584585897409895756611588),(855,3547457),(856,1040453574143393927),(857,1010191112170163810792387452994),(860,3318109),(864,23018520584),(869,14610298737421724516418),(873,107598235323386772274356229),(874,51682885550102),(875,15839125671),(880,3514709),(882,2629913),(884,3449175),(886,3514711),(889,12544348975607361216585),(890,2515281262251981731506388558430236),(891,15385071003414905135145),(901,3514721),(902,136354543165644),(906,17114792060),(907,3481957),(910,631418941461494533986939224198),(912,3449191),(914,1035942826683719814),(920,7674638256168252850309),(921,1031443076219510932),(925,1121512868937465940),(927,1139531116745236680),(928,125909249663177),(930,136354073264332),(931,194069977014277),(932,3416445),(937,15101190304),(942,88514981232656),(943,2576175536713622981926657091706926),(947,186923151433779),(952,123709957972128),(969,1040450275608510599),(970,123709488177287),(972,125908511531209),(973,137451705688221),(974,1878069770868924493),(975,1148556458747240655),(976,140202162405542),(989,17114808545),(995,238048629997616),(1021,123709555400911),(1024,4685968442362645954608),(1026,32039670540121858879045636),(1028,154487558414404),(1030,50583239688200),(1031,436895897662758920),(1033,136349240836228),(1037,12953567377),(1044,972895731106242695),(1053,1010196854899879905402200621122),(1064,17046683732),(1074,1035941177416278183),(1079,33249260523574189116170278),(1086,35738289045526),(1092,12618036868861838114889),(1093,12618036870511105556559),(1094,140204377366732),(1095,2892057),(1096,1040453574143418569),(1100,1720444885033271358),(1101,1540282755446382614),(1102,136903425425472),(1103,3416421),(1104,118761551274131),(1105,423386198426435592),(1106,3383639),(1107,2810185),(1109,4612235513113774637133),(1110,309517049676330112222436532270),(1111,140202162528413),(1114,127007083077767),(1116,138003206545556),(1117,1139540462594072724),(1118,31435650401709160040374280),(1120,3383679),(1122,1067469668241670228),(1125,2089213),(1126,3800443658184346378262),(1127,136350247157824),(1128,238060912050217),(1129,210562987049040),(1132,470472832083651593937569374281),(1133,140200081932438),(1134,140200082030742),(1135,3416405),(1138,1148519071995133975),(1140,31435650392705809278091272),(1141,1139532766214004893),(1142,3579091739247865643088),(1143,12101528030948740333609),(1144,999917878962102407),(1147,2072805),(1150,2891784),(1151,968384434159108228),(1152,117108727062675),(1153,999917326320246929),(1154,3416373),(1155,2072781),(1161,210560839303216),(1162,15385724025360873857065),(1163,3383655),(1164,1121514519010779269),(1165,436900845800529928),(1168,1139466235961319465),(1169,115465033918152339079282710),(1174,16711852233),(1175,3837138962656104988680),(1176,1724930340168548422),(1177,2072807),(1178,108202698242201285109817351),(1179,31435650401713008532832264),(1180,140204712845519),(1182,136903492632640),(1183,1711498158918287452),(1185,1031442526463230085),(1186,999917327729533082),(1188,1130533264211607716),(1191,12581147876616525348872),(1193,13134545706772720951337),(1194,4686022487209388245054),(1196,1072113504565287500310502473736),(1197,1585335794821341257),(1198,108313439338637),(1199,3121495),(1200,314474552969101674194794111049),(1202,3579091739247999860806),(1204,16980123805),(1205,153936527171606),(1207,127008962699471),(1208,169335864074290),(1209,136354073288905),(1210,16711950537),(1211,125909249663172),(1212,3800484180133484576809),(1217,16711868629),(1220,139104865697998),(1221,1013431976379195542),(1222,1013428127618637984),(1223,4686035998008270356542),(1224,2924552),(1225,35738288988177),(1226,120411020517526),(1227,436899746288902152),(1231,53332622835720),(1232,16711876801),(1233,9371648620262064889941),(1234,1144051208844984392),(1235,468410098126192657),(1236,4685909894469455093830),(1239,945824577910268267328631742508),(1243,1144040207889735733),(1244,4095636594410358423596),(1246,1878047778421514276),(1248,2695176),(1249,53332488618006),(1250,139103590695076),(1251,140202431127709),(1252,1031441426415124628),(1253,3481929),(1254,3837283095438648590344),(1255,8707655931444088512657),(1256,3800421139085892550697),(1258,53332488617992),(1263,1720444882952634419),(1266,1540287703718486023),(1268,954848888547188789),(1269,3579091736498750930966),(1271,1031443076219117701),(1272,10920927395334150496294),(1274,137454121820307),(1275,12618144956902430924870),(1276,959354692097417349),(1277,1144052852273455157),(1280,115758705980227952252215369),(1281,8449613206687674122437),(1282,31435650401713008532832297),(1283,136902083084328),(1284,10920940906132697063462),(1285,13208364209916567248966),(1286,124825649627337670324174870),(1290,16980476123),(1291,1031444175731146949),(1294,118761685827731),(1295,423388948346871830),(1297,140200686059680),(1301,125907840344240),(1303,314470321470415540720478142508),(1304,936861435589664925),(1305,139103590490305),(1307,1013431976446255264),(1309,3579051196404717658141),(1310,123314344747336099095494722),(1312,1842030526073315374),(1314,16980590821),(1315,122060220809414),(1316,1787969188669833225),(1317,123709555400864),(1318,188022797295683),(1320,123709487816849),(1321,122113314269300151913152556),(1322,1117016417277411485),(1328,743181909983658117),(1329,13208332683068834390054),(1332,122408425186410819356295234),(1333,10920940922624901677063),(1334,262474421489152474352848510994),(1335,1720444885033402430),(1336,17114579116),(1339,119688342092277903713206338),(1340,89464237222577361335427080),(1341,139102919516317),(1342,572010485097603134),(1344,136903627808916),(1345,1585336894333083677),(1346,1585336894333083733),(1349,2924897),(1353,136354408882380),(1354,136353871995081),(1355,95668048920721),(1357,62871559003799854209179781),(1358,140200685994144),(1360,1585335794821406800),(1361,3375112),(1362,118211795820692),(1364,136353871487108),(1366,1585335794821480533),(1368,118209849376915),(1370,262470492148165809933201719312),(1371,12953534641),(1372,9334984841538728763528),(1375,17114833118),(1376,1477236208014221353),(1380,18790817797),(1382,108211847831768195333365839),(1384,8032705751221024315005589015511069),(1385,118210252128422),(1386,139102180974737),(1387,210015244607582),(1390,118211795779732),(1391,12101532530700077023273),(1392,14094897809210108289103),(1396,139103590580424),(1397,3800421139085892329494),(1398,1148555359436914878),(1400,138000454697110),(1401,10367538570177045381128),(1402,468400752277356552),(1403,153948272066601),(1404,14094897809208564785231),(1406,14094442976985704554590),(1409,972888033719361671),(1410,2072795),(1411,140202632290461),(1416,14905446628855839596585),(1417,972891882211819653),(1419,12953518256),(1420,17114832992),(1421,74961075566961964667256977),(1422,468427692459982865),(1424,153948272525353),(1427,136349911851073),(1428,16711868617),(1432,140203706155153),(1433,436900846270750761),(1434,436900845800726545),(1435,923325895078477969),(1436,17114833101),(1437,936844940499099788),(1439,107599010100150317097787465),(1443,1585320401457192977),(1450,120410819035284),(1454,120411020501188),(1456,972895731307823254),(1459,1531279404348096585),(1462,272378244514564324466885181462),(1463,127006345150599),(1464,16980418724),(1465,136903627710648),(1466,180875837481028),(1467,1148539963119648940),(1470,614085362469514625425823998102),(1475,118761551708293),(1477,436895897662758934),(1481,972894630990553221),(1482,17282053276058650089243089998583447592),(1483,16710983744),(1485,8523409190731657060485),(1486,17114456254),(1487,13134550210372281212969),(1489,972895731106570390),(1490,1126026365982359730),(1492,1441187619047546897),(1493,1013431975909269661),(1494,16711950551),(1497,186930197921877),(1499,123709555318944),(1505,153936527015953),(1506,968391031967555785),(1507,118211795853513),(1509,999893686014886030),(1510,118761551200403),(1513,136352864796681),(1514,8191250689517230932103),(1515,4685968444013859700798),(1516,17114833125),(1518,7563957791726800871560),(1519,140201692881072),(1520,97867676172351),(1524,123709957988512),(1527,140199679279254),(1530,125907840344228),(1531,16711950549),(1532,4686036004055785652309),(1535,1121501865969254464),(1539,18790817809),(1540,27917623313),(1542,14093884498193632993367),(1544,999917328870719511),(1548,1540287703248609299),(1549,9150598488138068525151),(1551,108202919607636519910301769),(1553,123709958037705),(1554,136904633532480),(1559,1720444884026613847),(1560,2576128491667288936085707345477676),(1561,124808865546388),(1562,193520556818509),(1563,2072750),(1565,130855843766437),(1569,16980574334),(1570,122060287959187),(1573,16980476083),(1574,262470492295739760873408970758),(1579,87971467575429),(1584,1720480069539602523),(1585,2150190453584401461496005454520324),(1586,896324638145159302),(1588,2576128492272046993798198600974340),(1590,1013428127954239645),(1592,12618144960200965808201),(1593,3991977687542609296293890848450006720660520964),(1594,841827035181132546334219354116),(1596,12101532530700077006889),(1598,1842020080779714564),(1601,14905541226988472623148),(1604,17614238560735380151424580822902341649),(1605,153937466695687),(1606,17114833121),(1609,14094452012770717974622),(1611,102266125279367),(1614,124807321796758),(1616,869295895099048086),(1620,139103590449316),(1621,1216014784571498502),(1624,16980418756),(1625,104465954029703),(1628,140200082030758),(1630,139105067131052),(1631,17114833111),(1632,1819512527936462894),(1633,2535563671855448907461402672087084),(1634,95669055627419),(1638,1139547051676917847),(1639,1564844),(1642,18791079953),(1643,124807321944230),(1645,1117016417613054112),(1648,123155436830816),(1649,123708011643037),(1651,16644235396),(1652,136349911851061),(1657,21103644531931259114139731069113540614),(1659,127005137092758),(1660,38387453479834795660140561),(1663,16980574308),(1664,136349911359541),(1665,1585320400316342301),(1666,1441221704109383721),(1668,1121519466880598216),(1676,140204712665272),(1679,2072803),(1684,12953452704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c606c89190a85 0x24a0c4c9130c1d 0x8140cf4093884a 0x93c0758ab104de) (w 0x236c12783fe835b 0x325c1d141f991ba 0x4bc09881010206 0xae0ca802a840b)) (q (w 0x29ba034c0690159 0x322a056c2bb0b1e 0x89e07183450b12 0x18ca119c4bf13c9) (w 0xec3f241918322 0xc6e017817c849f 0x2522141c283107d 0x5e62c28179065a))) (q (q (w 0x2f7a194c1450ee1 0x514178432d8806 0x119c09f8a4a868b 0xe6604c845a827f) (w 0x171421080c10295 0x136400540c19112 0xb241a2414b831e 0x160c0b685248743)) (q (w 0xefe0b5839a82db 0xe740c980f303c1 0xefe1ce83be83c3 0x2a122c4890489) (w 0xf2e26b83c189c2 0x2a1f2c09b0015 0x10ac173432d865a 0x241c00543ff8be2)))) (q (q (q (w 0x10ae49c8a7b081f 0x14aa223c4131319 0x8b405b444d9766 0x32e2116c1350106) (w 0x1146123839d032a 0x97a22cc207033d 0x116222dc0d314c2 0x10c0cf44598086)) (q (w 0xa61f5802888bf 0x135c30d85f10015 0x1dc4196447789a6 0x50e11a8143099a) (w 0x302196c51502f9 0xd5a060c0650432 0x44c12840ef81de 0xe8c04280688433))) (q (q (w 0x1192034c1630016 0x1a2023c865008e 0x133c1af4069826a 0x3408543578362) (w 0x3544a1410b8266 0xde03d803686bf 0x1ea244c9a31081 0x199c3318a4902ce)) (q (w 0x15400c84c114ee 0x2f741f280b480ab 0x2d611c807b826a 0x2f7403d84070015) (w 0x121434141678472 0x8fc5f089de87cb 0x3742728bca847f 0x4d407884070136))))) (q (q (q (q (w 0x124e17d8a3c8923 0xbec1c944958982 0xf1224dc4bb07de 0x40c19d41fb83f6) (w 0x241c0eb800b078b 0x4a20ebc13714f6 0x197439080fd06d2 0xfac3ad87570c9e)) (q (w 0x28bc5eb88010c26 0x59a094c2970542 0x3f43b9804f026a 0xfac205436999aa) (w 0x1c3c150864f0d02 0xae453d83690cba 0x1f1a205c81110ee 0x13dc030870f043e))) (q (q (w 0x29a41f58687133e 0xa84660864f0cee 0x204443b840b052e 0x272c02a837280c3) (w 0x196419b890511be 0x3c41b484630caa 0x21dc25184b709de 0x277c4b840559022)) (q (w 0x22c48288c103d6 0x33dc32a8653045e 0xd43a280f106d2 0xd43a2857b032a) (w 0x1540948871032a 0x32fc44280610576 0x128c12b88771022 0x13b42418a7b0932)))) (q (q (q (w 0x15612b882b0866 0x4a6039807b0ee5 0x21dc0f5ca411479 0x2be4566440b9022) (w 0x128638787270eb6 0x1cc3b9822d19ed 0x13dc43883ed032a 0x8b6260870f0942)) (q (w 0x12f60c980b90745 0xcc569862d01ca 0x3f407b8c4b1906 0x1454116865d0542) (w 0x102c1e187450af6 0xaec0788a7b12e6 0x221443b844b056e 0x130e12b8055197e))) (q (q (w 0x16cc1f6858b17ad 0x1abc1728211043e 0x25cc3a2822d0af6 0x13041e180f114f6) (w 0x19dc3438cbf110a 0x204443b81eb0542 0x95c02a84c3052e 0x84410b8128843f)) (q (w 0x18fc47f412992e6 0x10ec18383870692 0x6407288050172 0x195c07e804f0066) (w 0x1a9c354890511be 0x25cc09482e510fa 0x194443b844b14f6 0x204443b84a3147a)))))) (q (q (q (q (q (w 0x200453d81288033 0x6600c84c10b22 0x221402a84c3043e 0x2d9a019c257197e) (w 0x15646f88c1059e 0x2214251849900c1 0x17240b64061997e 0x219c2ba860508ae)) (q (w 0x22c0de89bc8173 0x1d14117857d0caa 0x3c453d8cf706d2 0x21c41868195006a) (w 0x1840f680b90aa2 0xa8431440618066 0x16345eb880107da 0x22e14b81eb0982))) (q (q (w 0x25cc03980b50ee5 0x193425e8ad280e7 0x15c32e80f71896 0x13dc4cf870f00a2) (w 0x15ec28a807307da 0x102c1e184c10e8a 0x112c15b8a7b12e6 0x20ac65f88851022)) (q (w 0x290439440b580c2 0x21dc05a808b0ab6 0x32fc44280331022 0xaec00c403380c2) (w 0x20ac65f88850066 0x8f200cc25700c2 0x1fa019cabf1672 0xf9c1aa8bd31822)))) (q (q (q (w 0x20ac53d8a930e8a 0x2904641843080c3 0xfac37c86b90542 0x21dc37a84b50982) (w 0xa5c314407f9022 0x1c2c1728b470542 0x8c43ad87590d5e 0x1244034408b8976)) (q (w 0x246a034c3fb0472 0x2d6415877317a6 0x221424284bb00d2 0x1dca072c83d0066) (w 0x20ac53d8069163a 0x39403f83b1107a 0x221408685f91056 0x16ca072c0190066))) (q (q (w 0x1d1423285a107a6 0x89453d80f11526 0x154443380b90aea 0x29ec3a24129884a) (w 0x4a44388195006a 0x10a4072882b074e 0x4a20b6c019107a 0x2b4c2e8835d072a)) (q (w 0x7b40c6808b056e 0x154443380b90aea 0x10a4415888510ee 0x45a045c4850066) (w 0x219c1fd83a30b2a 0x1d142bd842f0632 0x22c4388195006a 0x3940b6807f090a))))) (q (q (q (q (w 0xcc44284291056 0x6441e810d0bf2 0x6612b8d0104ae 0x1e6400585110185) (w 0x36c0498ba3178e 0xd621285f304a2 0x2e4c13583fb0745 0x22e152888280ff)) (q (w 0x1d1200cc2570032 0xe2a049c96f0632 0x186c38e85cb008e 0x2416e80f1173a) (w 0x15dc518832c808f 0x280a061c31f17ea 0x138c37a40db89ca 0xa94219881110ee))) (q (q (w 0x10fc0e440e58032 0x45e09a8085166e 0x24e2ab809310cd 0x11043c98c6516c1) (w 0x21408b8b37023a 0x10bc55480b5026a 0x1e3421284331526 0xa9444184b710e2)) (q (w 0x3a2094c78d0852 0xf9c0058163022e 0x45e4488a7b016a 0x1bd41d383b100c1) (w 0x45c25d84ef0982 0x29ec0498abf110a 0x21c409488911056 0x10cc40888770032)))) (q (q (q (w 0x1e341528883084a 0x1abc32e815e80c3 0x115c0c083228127 0x10440e48b3b01b6) (w 0x4d40b180850af6 0x12dc05a84e51526 0x643c682a51106 0xa9455f8882822f)) (q (w 0x8644608c608253 0x2aa41d18653012a 0x58e06a80cf01fa 0x5b654b81c51205) (w 0x58c59983ef01c9 0x1943c680b502da 0x20ac08b8129110a 0x270463c40b58032))) (q (q (w 0x13bc26086f50762 0x4a444280b50976 0x20ac0328555022e 0xa9440888770032) (w 0x1e3421480610866 0x15d40ef40618546 0x241446f80b58a1e 0x2c84246865510ce)) (q (w 0x4041d140e59056 0x2140578515023a 0x29ec09a87450af6 0xaec6444117882a) (w 0x264c14b82a1133e 0xf9c08b411d80be 0x4a408e87728253 0x10ac442881110ee))))))) (q (q (q (q (q (q (w 0x2bda0b1c87101ca 0x125435486570252 0x21dc215888502c6 0x1e3425184991022) (w 0x20f443880e5094e 0x64152888300c2 0x28bc24a8c9281cb 0x15d414b82a1110a)) (q (w 0x219c46086ad17b2 0x2c8424686530cb6 0x126440888771056 0x124408b41298946) (w 0x221408e81178ee6 0x128c43b88110856 0x4a4253878d0932 0x220c030883d01ca))) (q (q (w 0x7f208ec019054a 0x320c029801f0122 0x301c5178b110c9e 0xa5c1508ac901fa) (w 0x28f448286570c8a 0x29a435286a70d52 0x221408e84950982 0x204443b80190856)) (q (w 0x128c24c82a51106 0x18441e84a70f1a 0xc6c291406181ca 0x15d452285c9138a) (w 0x71424688610123 0x20944c18259186e 0xa9400c88731652 0x193a072c0610012)))) (q (q (q (w 0x7c0c386390942 0x56c2028af510de 0x184a00fca2f0aa6 0xb8c53486f70eaa) (w 0x7c1098b1103aa 0x154c1508297145e 0x1ab42508492803f 0x210208ec65b0cba)) (q (w 0x4a64c1883f197e 0x20a438888c1047d 0x31c4bc895301e6 0x2e1c45084b7060e) (w 0x109422e826908d6 0xc5c4bc40c7907e 0x2b2407e824300ca 0x29ac17d86b702be))) (q (q (w 0x19b432a86a702b6 0x31c2a9891509ba 0x18407281290896 0x1fe20afc019054a) (w 0x245435e815f1582 0x18409480c71652 0x39400c8553054a 0x117406d8268818f)) (q (w 0x2bc2094c83f10d2 0x231452286d701e2 0x4a461b8983106a 0x31e06382a500c2) (w 0x11ac5408b870069 0x27a4094c009084a 0x21aa063c061018e 0x155403280fd023a))))) (q (q (q (q (w 0x24443188071046 0x2ca465f8c37038a 0x19408e80fc82bf 0x454005411d8aaa) (w 0x3f43ba804f0922 0x30c0054115980e 0x13dc32783e90786 0xa5c1508d05092a)) (q (w 0x196c32e86ad0e1e 0xdec0788995022a 0x128c24c811d105a 0x57c434887b102a) (w 0x11e27380468187 0x57c06188871652 0x12343fc801e8187 0xf6c251849909ba))) (q (q (w 0x4562258b29197e 0x56c4bc85c5068d 0x2ca4416415f8aa6 0x30c28981150506) (w 0x1df408e40c38866 0x122416584a70f16 0x30c0dc8cbf1652 0x18407280c70866)) (q (w 0x82a00cc019054a 0x10340a740618756 0x3c03080c38016 0x644c1883308de) (w 0x2442468852818f 0x208461b81c504ae 0x6bc06140e59652 0x64072846f001e)))) (q (q (q (w 0x340d640c3818e 0x30c14a400d8012 0x4427f40c38032 0x3c030800b081a) (w 0x4a4419846f0896 0x123447b88528023 0xa42030cb291042 0x31e3c284b301ca)) (q (w 0x3e0d7800f081d 0x640088bad018d 0x80c3a240118186 0x14b4636840d0806) (w 0x216c41e8467017e 0x3a205fc0110032 0x2fc43884d5170e 0x216c41e8467084a))) (q (q (w 0x2a05fc0110032 0x135409c85b717d2 0x12344338a450bda 0x30e126846d1056) (w 0x31e09187fb1311 0x39666a8a510ee5 0x347c4388191186d 0x39432a81090aa2)) (q (w 0x20ac47b8867061a 0x30e06180c708da 0x31e17286e51641 0x2fc00c80c310b5) (w 0x66008808b0022 0x132409187fb0015 0x4400c8d00817f 0x1fa425287f48023)))))) (q (q (q (q (q (w 0x95c04882648033 0x2a061cc37038a 0x3a64838b0509ca 0x1f92030c0611065) (w 0x42631380198032 0x442eb846b01d2 0x8a413f82c681d3 0x117400880c3186e)) (q (w 0x4242eb847101d2 0x30e00880e908ba 0x3a64a980651321 0x42600889690fe5) (w 0xd208ac9211055 0x2a942208b87064a 0x23dc433811508d2 0xd606184250212))) (q (q (w 0x426111827d058d 0x4561618a930409 0x1fcc61b80350211 0x45201ac0110186) (w 0x25a43c641098106 0x216c01a883d094e 0xd600880c30fe6 0xc1208ac1371201)) (q (w 0x234c28b411d826e 0x23fc231412387d6 0x4a62348b93022a 0x20ac3b98bd31179) (w 0x1fcc11b811c829f 0x220c256878d0022 0x3bc1ab411d90b6 0xe8c52382c90d62)))) (q (q (q (w 0x4dc212801306be 0x5401b40ef822a 0x1b141d186750c72 0x4c456f89cd008a) (w 0x291c16480f1066e 0x204443b80650aae 0x4a201bc15b084a 0x20ac2348b931552)) (q (w 0x4540778867006e 0x1fcc25b84ef026e 0x1e34252883d0022 0x2f545234037895a) (w 0x104404280b2808b 0xcac3a240b3826e 0x2514098810507be 0x109416480f1148e))) (q (q (w 0xb2402240ef826e 0x10940778aa90746 0x20f4256878d026e 0x11600887f3094a) (w 0x22606a8089023d 0x1dcc59a8bc51055 0x2a4c04483a30166 0x47401b8425008a)) (q (w 0x129441e84ad0f1a 0x443f980351106 0x1e341fd80c310b6 0x220c252883d095a) (w 0xd6061885b006a 0xde027814117a5 0x11626584d108c1 0x20f2044c30f0305))))) (q (q (q (q (w 0x220c3c684b3027e 0x443f980350076 0x3be13e8ce28187 0x1d1408ac1051289) (w 0x30c1948bab0806 0x135401a80110fe6 0x4601a8bad006a 0xd620f841d14d9)) (q (w 0x16e187805b101d 0x30e11b827d162d 0x9c208ec2b11105 0x2f4c4cb411f8326) (w 0x31d2094c82b0ee6 0x58e382874711be 0x1e340b6c2a30fe5 0x29ec03441818186))) (q (q (w 0x1fcc00881290116 0xc1c0e4406990b6 0x1d140278085101a 0x265409a849102ce) (w 0xa94094888301e2 0x44034883d0906 0x30c0c0885b0fe6 0x5b4214878c80d3)) (q (w 0x29a40df8a52810b 0x13e454282bf0752 0xa8414b843d09ea 0x197446f86ad0e1e) (w 0x294a0c0c6550cb6 0x28c35782a114d2 0x13d427c86e307e6 0x15c3268163017a)))) (q (q (q (w 0x60407b80fd00a2 0x442258a7b00e6 0x220c1b1881110ee 0x220c2158885054a) (w 0x1fcc042883d054a 0x216c034816d0f1a 0x1d9c09240698186 0x1fca042c90511be)) (q (w 0x4409482a30c16 0x28e3c68a9510b6 0x256c32782010189 0x1c3c157829f0bfa) (w 0x196432e87490ce2 0x3f425d84c10caa 0x22142f180650a3a 0x220c4088877115e))) (q (q (w 0x1a4051882b12d2 0x1fa094c01110b6 0x4a403fc469084a 0x2212094c0a30fe6) (w 0xcc0b6c3eb0936 0x1ab4387888309f2 0x3f432d865d054a 0x4441580650a3a)) (q (w 0x4a403f881110ee 0xce051806910b6 0x107c1b5836518e5 0xa7427c88710b82) (w 0x1c3c05a82ad0872 0x219c48288df122e 0x16c32a86530cba 0x20ac590848d1476)))))))) (q (q (q (q (q (q (q (w 0xac4441881110ee 0x1dcc0428c0880b7 0x16c519860b10ce 0xac444187f30022) (w 0xcc41e806910b6 0x17f4441405b8546 0x54c0aa8ca9018a 0x17142de83eb04aa)) (q (w 0x1c3c21c848709f2 0xc2448288df0e92 0x203432a865d060e 0x1944088b210a3a) (w 0x44415848d10ce 0xcc41e885b00d2 0xb2407881d680ff 0xea426080c48147))) (q (q (w 0x17f455684f9150a 0x237c3a4870f087a 0x2d62f186550cba 0x50405b8a9b0211) (w 0x1dcc02784150476 0x3dc60380fd01be 0x21405a4109826e 0x204400881090caa)) (q (w 0x220c15788af110a 0x20f442d80690146 0x1fcc02d878d0066 0x2f640b6407f80fe) (w 0x219c356870f09f2 0x123428e865b0cba 0x204443b882b1642 0xdda051c2a51106)))) (q (q (q (w 0x171420c825502a6 0x4448288df0872 0x19546038116816b 0xa9444180110146) (w 0x219c2ba80b48213 0xa944418109010a 0x1e3403f80110146 0x216c019883d00b6)) (q (w 0x2dd4044403380d2 0x116413a405b861e 0x1a60d88a470ba6 0x1fcc03fc03b0239) (w 0x3bc3c680898066 0x1fca051c0330fe6 0x1a205ac033027e 0x16dc098874512de))) (q (q (w 0x135416480f1022a 0x2d441e848d10ce 0x1e340a280a31056 0x22601987f30112) (w 0xcc04485810fe5 0x22447b808a8113 0x2d668080888147 0x20f4186880901c9)) (q (w 0x22c01980110ad2 0x22405a80a310ce 0xce01982c51056 0x4c2044c139088d) (w 0x6aa051c0f100d2 0x126a05ac18703de 0xd0463440e58dca 0x10e456f84f3083e))))) (q (q (q (q (w 0x197446f89cb0e1e 0x3f418486550cb2 0x16e02d8065101a 0x10e40ed85c11269) (w 0x194c1f588df122e 0x3f402d83650caa 0x10f202dc065101a 0x282c21c4109929e)) (q (w 0x195432988df122e 0x45640680fd06ca 0x272c21c803515bd 0x42432a865911be) (w 0x19407e811500ca 0x1c14542801e806b 0xcc1438a06803f 0x318c33889f08213))) (q (q (w 0x169418881d30cb2 0x56c0748af501fa 0x189c01940e980ca 0x214c2468832822b) (w 0x1fbc3ef80e8822f 0x260c01941298aaa 0x4fc02d87e4827f 0x15543f787df0022)) (q (w 0x1fb43fb87e30212 0x16e0198009022a 0x45402d8bad0fd1 0x16e01980470066) (w 0x3f2084c2a510e5 0xfac032851d01ca 0x2ba2072c06513aa 0x205407241159306)))) (q (q (q (w 0x4544fd8141854a 0x45612b844b09ba 0x4541528ae91059 0x2eb403041159306) (w 0x95c4c18115052a 0x45611a800480c3 0x201a0a2c2a51059 0x14fc07287fd091a)) (q (w 0x4fc008825700c2 0x7a072c03300b6 0x20740af80850626 0x1fe441388251046) (w 0x18400485f901ca 0x4fc008803304ae 0x13740a0401f80b6 0x95c225801f028a))) (q (q (w 0x7e008803300b6 0x20bc420848d10d5 0x95c030813f003e 0x7e008803300b6) (w 0x95c030800f022d 0x184007882080c3 0xcc00f813f052a 0xcc023805b0022)) (q (w 0x4c2007c0331652 0x102008c2670732 0x12dc25f885b0272 0x3c36a884c803f) (w 0xb4459c87448067 0x1cfc01984bf110a 0x213401d885b0902 0x1a6a019c7f3001e)))))) (q (q (q (q (q (w 0x19415e816707ca 0x10607c829f009e 0x204c19d80971989 0x26c06e873119ce) (w 0x1043b94047880e 0x2d1c1be88990a2e 0x1c0c3ac813702ae 0x1bb43c6865d0e92)) (q (w 0xac437786e7114a 0x21dc40884bf011e 0xcc44185e30fe6 0x3c4268871067a) (w 0x100c0ac40419056 0xfc4517405b872a 0xa7c1578c7106e6 0x19644528a0d1396))) (q (q (w 0x19419e80f90ca6 0x213440887730aaa 0x220c438800f1056 0xac43c680ef1036) (w 0x1fcc020885b0592 0x21c419e80331106 0x2214415800f109a 0xdc25b88a28083)) (q (w 0x1d14158878d160e 0x220c02082d10a36 0x2134438833d0066 0xce007882b0fe6) (w 0xde5e1888f168d 0x9f40ca8cd70511 0x248c1be80488083 0x2304387829f02ae)))) (q (q (q (w 0x194c32e8749114a 0x10403280f90caa 0x178c29683370672 0x9f40154041897e) (w 0x197407c804f00ca 0x8ec02084550dde 0x21dc40880370ee6 0x24cc441882b0fe6)) (q (w 0x3c4268885097e 0x4443f980330592 0x472015c0330fe6 0xc40f940379266) (w 0x8ec55b83e300b6 0xdc3c640318742 0xac42d88cf0062 0x2212015c7f30066))) (q (q (w 0x23340c588710222 0x3c4268039094a 0x229460d889a8067 0x233c179896b0ca6) (w 0x20f4164803310b6 0x20ac3f9884d0056 0x30c3f9402b801e 0x20440748cfe8067)) (q (w 0x21c4019855510ee 0x206c0a740419056 0xcf41648885097e 0xbba024c82b109a) (w 0x2cc3b9804f87ea 0x138414087451026 0x1e341fd804905a2 0x13b424082c90562))))) (q (q (q (q (w 0x194007884d067a 0x126438882b0aaa 0x272c38781570181 0x19744828749114a) (w 0x155432a86530cb2 0x104024888280c3 0x34a2020c7f30066 0xcec0f94049826e)) (q (w 0xb2411d8ab70206 0x1e340248085826e 0xac06f8041006e 0xca45be40378fe6) (w 0x220c0188ce88083 0xdc42d88cf0076 0x9f447240318fe6 0x313430d88ef0b9a))) (q (q (w 0x222444584b70972 0x1b7c44288a51396 0x12940cd89a90db2 0x38407187f310ee) (w 0x213419e80390836 0xac401c4037801e 0x1e3466d80408077 0x216c46783d90076)) (q (w 0x37c4158871006e 0x1fcc426802b0592 0x3c018847f107a 0xe441f7821a806f) (w 0xce447688c1055e 0x66c19a84bf0db2 0x10601c841b094a 0x3c426803b1079)))) (q (q (q (w 0x1e3404283448093 0x2214020885b0092 0xbfc246886702e6 0xc441e80370a5a) (w 0x20ac01580df0592 0x3c42688771022 0x75437b402b8fe6 0x19541f98215053a)) (q (w 0x17c603899f15ea 0x206c3b98ccd02b6 0x3c42682c91106 0x21c42a987f30562) (w 0x37c49740318066 0x8ec3b9805f010a 0x154c16482f10422 0x4dc009886702b6))) (q (q (w 0x4c43380310f1a 0xcc438802b0fe6 0x12140ab8a2e8063 0x221427585e3181a) (w 0xcec09784b7153a 0x2a6c58d8ce70202 0x8ec09d803b0f1a 0xabc14f8773082a)) (q (w 0x2304382874f180e 0x1b6446f86e10cba 0x20f401c819b0dc6 0x204443880330062) (w 0x13b43f982c90056 0x339a015c00f109a 0x2adc042810318ae 0x4dc164803185e2))))))) (q (q (q (q (q (q (w 0x24cc44182b10f1a 0x1e32015c7f30056 0x216c467807f0062 0xae3f982c90056) (w 0x32744e240318546 0x83c139820d036a 0xe8c16c818d013a 0x144c4f780b919ce)) (q (w 0x2d7201bc3dd1142 0x1ec05b8bdd0666 0x2e5409a83e900de 0x219c2a8850d029e) (w 0x20ac19e8811006e 0xde1ee88a1109a 0x17bc020c2d30f35 0x213425f8037084e))) (q (q (w 0xaa01bc8831886 0xc43c68037054a 0x3c438885b0902 0xac499808a806f) (w 0x54428e4037806e 0x31c404986ee8093 0x228c49b80e10092 0xcf401c84bf067e)) (q (w 0x1be032855506de 0x24cc43880311886 0x213443b88111106 0x216c007882b0056) (w 0xde01582a5006e 0x295203dc32f0889 0xc43c688eb0b6e 0x12dc01b800f07ba)))) (q (q (q (w 0x340401540319106 0x1c34475874480ff 0x16c112868f010b 0xdc1ee807f186e) (w 0x219a045c00f1106 0x2edc625802511b2 0x16c16c80850af6 0x68403f8c370272)) (q (w 0xf7443880310116 0xb8442688831266 0xdc007882b0056 0x27a012c02b054a) (w 0x16dc1e5403185b2 0xf7201bc4db05ba 0x7c621405b9846 0xa94426888307ba))) (q (q (w 0xac007802500fe 0x16c310870c803f 0x29042b9851880b7 0x113c129858f0a5e) (w 0x1bd42108245185e 0x2294460870f09ea 0x1954329865d113e 0x267c07e83ed07e6)) (q (w 0x216150850d0072 0x1dcc045c2391635 0x7c4cf808507d2 0xfec012801310ce) (w 0x1fc4088877021a 0x220c499887107ba 0x216015800f109a 0x12141188cf300e5))))) (q (q (q (q (w 0x8cc61a84f50dea 0x170c45288c10e1e 0x21dc40886530cba 0x33e2039c039021a) (w 0x18ac33d8c830b1e 0x22a02bc0570c4a 0x38c02b8773082a 0x94042807301ee)) (q (w 0xa5c150801f0c6a 0x1fc408887707f6 0x220c499887107ba 0x15e015800f109a) (w 0x339c2818afd0081 0x105409a89f91636 0x269c0f887730eb6 0x15c0d0815b0aa6))) (q (q (w 0xb8443b881107f6 0x4c433887100fe 0xac31a802507ba 0x3c42688831266) (w 0x7e4418c43003e 0x216c209862102b1 0x3c44183dd003e 0xac152807f004a)) (q (w 0x96498860c803f 0xae19e8555126d 0xaa020c9b90c81 0xe202bc06307ea) (w 0x1941774063854a 0x1fe0ec884e80e7 0x23a2042c8a50339 0x1aca045c4a907de)))) (q (q (q (w 0x19401584fb06f2 0x7c00783e08057 0x7e407383a2811f 0x48a049c1f901da) (w 0x95c00f409f8982 0x2c50b89c88167 0x2de28d82dd173a 0x7c03f82a5011d)) (q (w 0x189c5ff408f801e 0x52c51b800a8173 0x30623a8bb7031e 0x30e0058a1712ed) (w 0x3092072c627003d 0x122073c01f0012 0x25ac1a88653010a 0xe8a024c2a30776))) (q (q (w 0xf542d08453012e 0x4b429381050016 0x4d41158099000a 0x56c2ab83f70ede) (w 0x24466783fb10c2 0x30dc06f81c50396 0x182400785f90092 0x1e2425f84ed0866)) (q (w 0x202c43680e70546 0x7c004808f0166 0x39c00f80090212 0x21609c80c08093) (w 0x12404bcbf710a9 0x2092024c01f0012 0x7c0048049125a 0x1d8c56a80908093)))))) (q (q (q (q (q (w 0x1554502805707d2 0x394047833d0166 0x15c09487ea80af 0x23c05984bf01ca) (w 0x163401540578092 0x1fd42f1896100c2 0x15c07287df0fde 0xcf40598555097e)) (q (w 0x1fa2015c049011e 0x7c01580e517ee 0x15e151806e8057 0xbdc17c88a711dd) (w 0x15845008ad680c3 0xa9402b406f8abe 0x155425f806100de 0x214c042878680af))) (q (q (w 0xac02b82a311ee 0x7c04780b30092 0x124059855501d2 0xac02b801f052a) (w 0x18604780b30092 0x1be00f8bf71005 0x1bc0308bf710ad 0x7c059802b00ae)) (q (w 0xe8a015c049011e 0x18620a83851606 0xac313892d0fc5 0x23dc411406f803e) (w 0xe7a048c01f125a 0x56c2a98649122a 0x1bc01580490122 0x2ad2048c08f0166)))) (q (q (q (w 0x13dc61a833713ee 0x1bbc38784a100c2 0x19244d381f10eea 0x21a41fd815b0aa6) (w 0x5141bd878f0026 0x7c15182a50122 0x12fc01580490166 0x2e7a030c06f011e)) (q (w 0x1b9c403889f0aa6 0x1be3fc82f90026 0x1bc030892d104d 0xac024808f0166) (w 0x24b42584049803e 0x1240158433003e 0x1264d083748057 0x3943f280191351))) (q (q (w 0x7c073833d0092 0xac1b1847b011e 0x42200cc4ed001e 0x3c00c80570c6e) (w 0x2cc047801f0012 0xc0c3f240198056 0x7c313808f0056 0xc9c1eb817c8093)) (q (w 0x20743048cb116e2 0x2400c82a5107e 0x12405980630056 0x30da02bc01f011e) (w 0x10542b685b90456 0x269c38d876907f2 0x179c0ad855303e2 0xa9441f863500ae))))) (q (q (q (q (w 0x20dc41c881d0ffa 0x12fc00c804900c6 0x2cc00f8009001e 0xa1200cc02b011e) (w 0x307a001c003049e 0xef451783930ac2 0x245c14f82af18e2 0x1cc07e8653114a)) (q (w 0x18bc19e855500ca 0x38420d8227061e 0xbdc4e8830915d6 0x7c073889d13a2) (w 0x6400182e90166 0xe015800f011e 0x1f8c024c9750fd1 0x6400f80030c4e))) (q (q (w 0x3c574804a8007 0x15e015801f06c6 0x15c030c2a505d1 0x18c001802b001e) (w 0x207202bc003011e 0x64015801f0e76 0xd0c012401980ae 0x62012c4c50b1a)) (q (w 0xe001808f00c6 0x664358d1910d1 0xae3138cb10fe9 0xac3f5827f0031) (w 0x19644e588ef060e 0x23c00f80e901fa 0x2cc2aa80650006 0x2dc3f5401981ce)))) (q (q (q (w 0x5f2015c6270fee 0x25421b841101ba 0x2e743ae83a30016 0x354067851b05ba) (w 0x1fdc3bd87eb0ec6 0x2cc00f86270056 0x15ac34a402b8006 0x19b40708905113e)) (q (w 0x61c1108a79125e 0x13c015815b04c6 0x39c19e855500ca 0xa7c157808f0166) (w 0x7c44e80190562 0x1f7a00cc01f172e 0x24f2015c01f0c4e 0x7c44e802b0032))) (q (q (w 0x342200cc01f0172 0x189c3bd87f7006e 0x7c00783630076 0x6404784330006) (w 0x5f403883868057 0x2fd418f823506c2 0x146c0058a2b015e 0x2400782dd173a)) (q (w 0x13e20a801f0166 0x143409286d30a71 0x13c2c587eb0aa6 0xabc3b184151662) (w 0x18e448b8717180e 0x1b8c36c86df0cba 0x2cc01d819b0ef6 0x1f7c20480190072))))))))) (q (q (q (q (q (q (q (q (w 0x1fb400187f70fc6 0x7c004802b0c4e 0x189c3f18049011e 0x42200cc01f0056) (w 0x2e7428d800b1672 0xc43a801905ba 0x21aa015c01f0012 0xee00c8003136e)) (q (w 0x1e3a024c2a30031 0xfa4518404f97b2 0x10dc06a82ef02fa 0x2e7450b800b016e) (w 0x19402782dd0a36 0x232c434404f8166 0xcf41528049009e 0x2cc00c802b0aaa))) (q (q (w 0x3c684803b011e 0xee2768363003e 0x155401d82cd01d1 0x23c015833d0166) (w 0x37c25b808c8077 0x25ac52685370a76 0x1aec32e88a5122e 0x206447782dd0d8a)) (q (w 0xcf401d82f705fa 0x2cc047802b0aaa 0x25c41b402b8006 0xee015801f0012) (w 0x1264208bf710bd 0x14dc06f89590e4d 0x54c25b858b16da 0x142c21b861b0c32)))) (q (q (q (w 0x30c00585c90ba2 0x13e16e851b173a 0x214c01b82b10f0d 0x2c641488555009e) (w 0xec19e80030092 0xac04780b300ca 0xac43c1403b803e 0x124646803705d2)) (q (w 0x20cc00f800f0006 0x1e4201dc02b0076 0xa52024c85f010a 0x146c5ce800b1672) (w 0x144c025804905ba 0xec1518363001e 0x7c00180190056 0xac031808e8057))) (q (q (w 0x18c00c402b8032 0x2694420403b811e 0xe00f80030056 0x2e740058b390289) (w 0x24b400c82dd0a36 0x7e015801f0006 0x3c03088cb0005 0xe01d801f0032)) (q (w 0x2fa007cbcd0745 0x1d4c005401988ce 0x29a4083868a803f 0xe8a015cd031506) (w 0x333c569403b86b2 0x13e254883a8093 0x1794247842301fd 0x15e45284b90842))))) (q (q (q (q (w 0x22e403682e70015 0x18623983b30382 0x182031c0e10c49 0xe9c1cb40618272) (w 0x333c1e281ce80db 0x1be04d840701ba 0x1ce1dc8b370015 0x204667836d0745)) (q (w 0xfec08281190106 0x1461981e88103 0x1604084eb142e 0x97a015c02b0749) (w 0xc06b854f0ba6 0x257405881488103 0x1d40cf80cb03fe 0x1a401f87250746))) (q (q (w 0xcbc06d8a470146 0x12466780f1084a 0x292024c003048e 0x185c024406981b2) (w 0xaa03ac0d70c46 0x2304338870f016a 0x194c32c865d122e 0x65a015c0fd0aaa)) (q (w 0x3d436540838006 0x12fc40888770cca 0xc06b88ba810b 0x199447e8ad0811b) (w 0x1944088877097e 0x24647b8882811f 0xcc204ac0030662 0xc12540978006)))) (q (q (q (w 0x1a600180688133 0x262a04dc3ad0189 0x3cc1d14045808a 0x119c022806901d6) (w 0x91c0cc838c808b 0x1dc02640698006 0x66404e835b00e6 0x46c08181cf0062)) (q (w 0xc076813901ae 0xc13b82c08063 0x1260248adc809b 0x20c12380750f19) (w 0x4c022802d05c2 0x204443b802b0006 0x21c4415808300ca 0x11442d8013005a))) (q (q (w 0x122015c003109a 0xfc2ea819f038a 0x3c416e87a10376 0x114123802d0026) (w 0x20c01588850006 0x2aa2015c2e1109a 0x9dc0118ca105b6 0x91c426802b0fe6)) (q (w 0x8ac023402b8006 0x2640028ccf00de 0x37c09a80d70c2e 0x228c0a7858b0f1a) (w 0x182425f8961011e 0x13b42258555048e 0xb4438833d012a 0x20ac04180650056)))))) (q (q (q (q (q (w 0x204a002c0030026 0x1d14034810f00f6 0x1ccc17a83fb0492 0xb7412380d70c2e) (w 0x144428b270006 0x25422584ed0902 0x204a002c0130056 0xfec123803108b6)) (q (w 0x35c30b80030272 0x112c041802d048e 0x1442d80130056 0x1604a8b270006) (w 0xc625684bf0a39 0x254018804d10b5 0x4c415802b0106 0x143f983af0f1a))) (q (q (w 0x339c2a440138006 0x9dc16d8013110a 0xc12380050fe6 0x22c2c788ac800b) (w 0x1944b0809f09f6 0x4e2f18555067a 0x1740d4801b06e1 0x1200dc6bb0cd6)) (q (w 0xe2002c0030662 0x12ec04d402b8556 0xc657084f509f2 0x237c3a4893f0899) (w 0xc09a82ec807f 0xc601885fc808b 0xdda023c1dd0bf9 0xb5c1e040498b9e)))) (q (q (q (w 0xc3a0861105aa 0x1be2bc89ce80bb 0x3f44ea80290ca9 0x1ce01c807e8053) (w 0x1ae03580710745 0x1482038c00304b9 0xc29e40758006 0x1ee001827680ef)) (q (w 0x98203fc00304bd 0xc06b408b8006 0x25600180d0811f 0x91a04cc00301b1) (w 0xc0b4409b8006 0x27e0018176813b 0xe6a052c00302f5 0xc27e40af8006))) (q (q (w 0x2ce00185048163 0xeda05ac0030a91 0xc06540b78006 0x2fe00182b48173) (w 0x2060c0030769 0xc2bf40018006 0x31600185928187 0x1662065c00308f1)) (q (w 0xc2cd40cf8006 0x35600185a681a3 0x176a06bc0030365 0xc12440d98006) (w 0x37600185ea81b7 0x185a072c0030bf5 0xc01640e78006 0x3a60018630805b))))) (q (q (q (q (w 0x332077c003075d 0xc01140cd8006 0x3ce001827a8047 0x6da069c00301a5) (w 0xc0b740f58006 0x3fe001835281f3 0x5aa081c0030739 0xc1df41058006)) (q (w 0x42600181e0820f 0x116a086c00302e1 0xc228410f8006 0x12bc24f82928007) (w 0xfe2f1803e8223 0x12208bc0d30745 0x13a402e809f0af2 0x19541c0875e8093))) (q (q (w 0xb0202ec0f70bc6 0x234437140f784fa 0xe4c24f80468233 0x1b0460c40478e5e) (w 0x31c208dc62f18fa 0x46c1c9804712be 0x89c4e8830f0612 0x19420d85e3004a)) (q (w 0xba403983dc808f 0x46e07f83a280e7 0x20f208ec13d0021 0x4960028123812e) (w 0x301a094c0051079 0x2a2096c05f15e6 0x1b8c2608ab50cc2 0x2ec54284f509f2)))) (q (q (q (w 0x13743268163017a 0x8244e140a9894e 0x1640548b8b0c76 0x20c289805f00a6) (w 0x31141d14053894e 0x3c426a87950706 0x27c037405987fa 0x84410e87731206)) (q (w 0x1e4517406f8106 0x237c3a4870b1542 0xb940c486a70d5a 0x12dc154829b00de) (w 0xaac4aa8a7d0f1a 0x24425285e31022 0x216c0168871024a 0xc2054c2e300f3))) (q (q (w 0x19cc3a488c10e16 0xc62f1866d0cd6 0x69c0d580170139 0x144c33d86630062) (w 0x61405482a90106 0xadc15d82b915a6 0x26c42d84a500f2 0x2044092844b09ba)) (q (w 0x135403740178122 0x5c04882ab0f1a 0xe5c380832080df 0xaa414d85fd0482) (w 0x23043a488990222 0x1a94353858f0b1a 0x144c03782e50312 0x2044092844b09ba))))))) (q (q (q (q (q (q (w 0xb443880910bc6 0x472037c01709da 0x4b205dc083005a 0x61405d8773043a) (w 0x3c426a8ad304de 0x26c00b806f056e 0x195456440178106 0x144c0a9809d007e)) (q (w 0x4d43c6403f8106 0x17c3b9801100a6 0xc4331803f034a 0x112c26e85130cf6) (w 0x20c00b85551022 0x9bc15c82bb0152 0x1294569818501e2 0x21c4092809110b6))) (q (q (w 0x26c03c82b7005a 0x2a4c0368bf88063 0xae41548031096e 0x144c42d80790576) (w 0x162018c091024a 0x1554415803108da 0xb44388083002e 0x1e842738010802f)) (q (w 0x1dcc09a80cf05ba 0x20c016809b043a 0x96a018c017110a 0x1c2c55084f5078e) (w 0x1aa435688df0cae 0x1e3401882e50d4e 0x129422584dd0556 0xc6092809110b6)))) (q (q (q (w 0x36c021811301cd 0x20c016809b033e 0x44c052807e807f 0xfc0b282070746) (w 0x3c404381490172 0x10e273809b0f42 0x10c0088135164d 0xadc06787a109ce)) (q (w 0x20c016809b0062 0x5c442809105c2 0x162c25980348063 0x105c0a185b50f1a) (w 0x1374108821d0ee6 0x15e426980910896 0x22140188125069a 0x21c44158555002e))) (q (q (w 0x31c01ac083005a 0x2aa413a40438106 0x186c5048179030a 0x196415b867108ee) (w 0xd459080430aaa 0x134c1a680491056 0x21c4041809b0062 0x5e00b8885005a)) (q (w 0xc605280d300fd 0x3c405880d1199d 0x213400bc01701e6 0xc0c42d4035812e) (w 0x12601a81290087 0x2c6a029c1390409 0x84410e877301fe 0xf408d40598272))))) (q (q (q (q (w 0xf609c809b063e 0x1c34008812d0ee5 0x61409c802d007a 0x20c02c809b04ea) (w 0xc604d80308023 0x3343b982351635 0xadc66780e71326 0x4202cc0830136)) (q (w 0x339a008c4130062 0x104c02c80110062 0x20c28980468023 0x1d0438640478072) (w 0x344673805305be 0x104c008805901aa 0x204404d80471056 0x2c9c43b802d10e2))) (q (q (w 0x4a401a80390092 0x4c40e2845e8023 0xc401e870d00a6 0x9d409c8083005a) (w 0xc467384130136 0x1554415841300b2 0x1244388b270022 0x4a401c8083005a)) (q (w 0x146c4b94011806a 0x15dc44681328063 0x81c1d185b30202 0x9d42cf806903fe) (w 0x223201ec2dd0136 0x36c01f809f17ea 0xfe16e809b04ea 0x11e06e856f1625)))) (q (q (q (w 0xb401f8069007a 0x339a01ec03105ba 0xc401e80ed008e 0xb74016802b0f1a) (w 0x44442801708fa 0x5e01a8129000a 0x20ac03282270051 0x20c42d84a5002e)) (q (w 0x21c4094841b0072 0x5e01a8877005a 0x172418087410231 0xdc1e587bb0f1a) (w 0x4444282dd002e 0x25c01a80830252 0x1fcc05b884c8023 0x443f940178022))) (q (q (w 0x5c16080428053 0x1441e802900f6 0x287c25b8b76805b 0x339c06a878d0966) (w 0xb444288dd11ca 0x1ec011883d00e6 0x1400b844b0052 0x1604b80110136)) (q (w 0x4607280cb0745 0x5e04a80990745 0x8e04c80f900e1 0x333c13981930021) (w 0x40c014c09b020e 0x1bcc3ce8366805b 0x144655403591be 0x333a01ec0ab014e)))))) (q (q (q (q (q (w 0x2e413783a300ea 0x424081809b01e2 0x9bc0838cce807f 0x216c000810301e2) (w 0x10e42680050136 0x45a023c02f02fd 0x2a2c4ad4049819a 0x95c0214051967e)) (q (w 0xd6460803480a7 0x14a02cc10d028d 0x1b600280698002 0x26c079800d00b1) (w 0x36029804308d6 0xd202cc0f30085 0x2c432a8653056e 0x215c40180f101fa))) (q (q (w 0x214c02980650086 0x58442e406f800a 0x2084032830d00de 0x34419805916e6) (w 0x2442a88530aa6 0x1403680530086 0x340348842801b 0x64c659400d800a)) (q (w 0xb41ee40538206 0x8c673800d0896 0x112c1ee81030136 0x30a02cc883001a) (w 0x20f2034c1030136 0x1e34034806d8606 0x3402c87f30556 0x15f4023405984ae)))) (q (q (q (w 0x1404680810892 0x30d42c386ca808f 0x192c55c877280d3 0x22e44aa800b06fe) (w 0x18142f085ed029a 0x12fc304857d0ac6 0x2592037c81110ee 0xe1c19b80850956)) (q (w 0x2d5420c89730c2a 0x5fc017802101d2 0x154c29684bf00de 0x732010c00510ce) (w 0x19ea037c3d10532 0x84038c2bb0572 0x1e34332807f054e 0x26c43b84bf01ae))) (q (q (w 0x19ec10988008043 0x12ac24e8299145e 0xa9c25f806f097e 0x1e3433282a700e2) (w 0x204425f8021011e 0xd2c0f3402190ee 0x18146198b550af6 0x5fc65e802f01d2)) (q (w 0xbe002809b00fe 0x172c1a5831d0015 0x15f450a86050b92 0x8c4034402f805e) (w 0x10d446086570e16 0x341435286a90d5a 0x12fc31a82990cf6 0x19941538071054e))))) (q (q (q (q (w 0x1a643b8811097e 0x112c010802f10e1 0x34034878d011e 0x8424080468043) (w 0x220c034878d011e 0x1643f9800d0896 0x860068039107a 0x197437480c90cf5)) (q (w 0x22643ad87570536 0x11e15484bf005f 0x125c27a80570e05 0x18a02bc4bf145e) (w 0xe8c64589eb002a 0x2dbc2e183cf0792 0x303402b8871135e 0x26c15488ab1022))) (q (q (w 0x178c25f88670556 0x22d44384057800a 0x5413c87730746 0x13dc315804f07da) (w 0x1c2c645842309ea 0x1d6432e86e90e42 0xfec02b875b0eae 0x320c33d86810cbe)) (q (w 0x204402382b70572 0xaac3c682a910ee 0x5600284bf10ce 0x102023c4df0b45) (w 0xdbc14d8241009e 0x20ac03285570026 0x219c1548047002a 0x178c25f881110ee)))) (q (q (q (w 0x1643f98005001a 0x25c006806d0042 0x1ec0f188828027 0xacc0fd40158026) (w 0x12b4320898f0516 0x178c43b80ef0f1a 0x4c17084bf002a 0xe3c41e4015801a)) (q (w 0x189c00684bf002a 0x338413840138026 0x3448b8a63030a 0x1404d801310a6) (w 0x8c6708028802b 0x86079809b0026 0xadc0c285651131 0x26c06f80b104e2))) (q (q (w 0xa6460891701e6 0x215407980b30029 0x19455180130012 0x3cc01085451042) (w 0x216a00ac01310b6 0x226a010c013051e 0x2304056802900ba 0x143442b8803114a)) (q (w 0x5441980390fd2 0x21540108553001a 0x4c429885b0012 0x100433f4029800a) (w 0x34145648c8b1986 0x1a9432986d90536 0x9401082a90052 0x106c42b88030fd2)))))))) (q (q (q (q (q (w 0x5441980390bc6 0x216c0048855001a 0x4c42d86270026 0x3604780608013) (w 0x4e002809710cd 0x2ac406c81951749 0x32c1d1842d01d6 0x26c0818109020e)) (q (w 0x173c01d4015800a 0x2e6c1a78175143a 0x7a010c41308da 0x7e58289070272) (w 0x20ac032830d02c1 0x13b400a8066804b 0x9441e40298012 0x135400c8bad0026))) (q (q (w 0x13b40338029058a 0x155c00a40198012 0x645d682c51056 0x242768067051a) (w 0x15432940158026 0x664158b210caa 0x1e3441e84b30255 0x1af401a86ba804b)) (q (w 0x13b400c8293079a 0x20ac18688110012 0x28200cc4af093e 0x193c1d183c301ea) (w 0x2b4c09880a316de 0x6415b82bb0572 0x204426a849f095e 0x19bc41e80f10136)))) (q (q (q (w 0xfc15481390172 0xc3440680090112 0xfc044882b00ca 0x24337883d09ba) (w 0x1fcc59380b70fe6 0x540048bad016e 0x155c41540198026 0x20ac2ab803e8053)) (q (w 0x6400980090112 0x160401480f6806b 0xa415587f28053 0x5400480350f1a) (w 0x245d680190026 0x5404b884c802b 0x8c673802c802b 0x13b403383dd0136))) (q (q (w 0x339a00cc44b0012 0x124045807701f2 0x47c024402980a6 0x41403a808b19ce) (w 0x2c9c04d8029199e 0x6600a81030032 0x2400c80f70fe5 0x1fc0f2817e8033)) (q (w 0x140478121021e 0x16c013878c8053 0x1fcc00a844b001a 0x72006c009009a) (w 0x105c09e822b0d1e 0x5744d3401d803e 0xcfc15c867b0c4a 0x4c2ab80150c6a))))) (q (q (q (q (w 0x31e40e8803c804f 0x30c41f8830b00fa 0x320c3218027098a 0x8744c982b9054e) (w 0x7b43c6801d0ee6 0x21dc00a8c37003e 0x2402687f31022 0x3441580130aae)) (q (w 0x4e4014400d8032 0x220c155809b0f1a 0x1343f98019001a 0x11c017400d8012) (w 0x45458d401d8072 0x12dc07a80ff19ce 0x21dc4c98773003a 0xe459381391022))) (q (q (w 0x24209804d0fe6 0x38418a862a803f 0x18ea013c41b01c6 0x9c34884c51986) (w 0x106c15d82b91906 0x4c00a80390552 0x11fc20b85008027 0x7400f8773096e)) (q (w 0xaa409c80131326 0x3441e8039164e 0x21dc408804d0fe6 0x5422580090032) (w 0x3140084009812e 0x27d2006c0f30136 0x4600b83a3017e 0x9b416a8105015d)))) (w 0x26c01180110326 0x12404540118206 0x40c067884c8027 0xac009110a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125350835830825),(1,17114652712),(2,229),(4,127),(5,14631420108),(6,16711852222),(7,972894627433595012),(8,140202900889640),(9,101166076895366),(10,16643702824),(11,14295408774),(13,124523196671875395038265349),(16,127008694264009),(18,74961222938224529806794760),(21,47834460594205),(24,140204377252041),(25,16643522600),(27,17114603677),(28,8322211925),(33,16644833366),(34,1148532264726044808),(36,10537312390),(37,9187505487084370067540),(40,37782769240641938240675913),(51,16912449632),(53,110510717673609),(57,117661972267093),(61,1581241),(63,11946721428),(71,14295474325),(73,140200081653800),(75,249),(77,179),(80,113260906021007),(90,17114341526),(96,17114579137),(109,140199410892957),(124,11074052136),(125,2555893126203498307718973206216712),(127,10738704531),(129,1515560),(133,549711270910478342657527627911),(140,187483377172521),(145,1736788),(150,468400752277372945),(205,186923486994517),(207,1035923583015108649),(209,140204712927447),(225,4649056922773817245740),(251,59485508650031222213458178638443257922),(299,2039848),(320,8043753310768690602117),(373,1531277205459083332),(422,140202833797292),(439,3837359664329499680776),(452,17114603665),(509,14295474323),(511,1148541614736203933),(581,17114652897),(637,563003285842878534),(648,15436906723),(653,2089179),(654,436900847076057129),(731,123709957972125),(786,1787965337157812228),(813,3514649),(823,15101255893),(824,3481897),(869,14610298737421724516418),(906,17114792060),(975,1148556458747240655),(976,140202162405542),(1064,17046683732),(1125,2089213),(1135,3416405),(1144,999917878962102407),(1163,3383655),(1174,16711852233),(1251,140202431127709),(1297,140200686059680),(1336,17114579116),(1398,1148555359436914878),(1403,153948272066601),(1427,136349911851073),(1463,127006345150599),(1486,17114456254),(1492,1441187619047546897),(1494,16711950551),(1527,140199679279254),(1531,16711950549),(1565,130855843766437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2444281030125 0x4c015878c8033 0x40c00c800701f2 0x14444428011107a) (w 0x1400480150a5a 0x22140018870800f 0xe12b8009000e 0xca003c0091109)) (q (w 0x112001c2570006 0x2212008c41500d6 0x4e004882f125a 0x2bda00ac92d0e29) (w 0xc49683fb0022 0x54c0fa81a48033 0xaa414d807f0386 0x196c33886ad1752))) (q (q (w 0x17c10e80190cb2 0x23c1fd80110ee6 0x5449688770136 0x2c9c00480030026) (w 0x560098015125a 0x2d406081271445 0x24b43f9801980f6 0x20aa009c013002a)) (q (w 0x4e0918013012e 0x6a00ac00910a1 0x2fbc48b8625030a 0x38407181f70d96) (w 0x3ec02884fb01be 0x26c438850d067a 0x155c1b7881110ee 0x24001806510ce)))) (q (q (q (w 0x2e74140401b800a 0x2dbc04789c7001e 0x1472007c2dd0136 0x12b42e58aed096e) (w 0x3c00b878d0886 0x1204441801b16de 0xb74465809b06c6 0x1400180010896)) (q (w 0x216a007c2dd001a 0x4c16e800f001a 0x112c000400d802a 0x3441e88330096) (w 0xc002801306c6 0x284085819e8003 0xdc16e851b17de 0x29c41c481c5038e))) (q (q (w 0x3ec3cf84db01be 0x19c04d806510e2 0x219c40884ed1196 0x24002800317ee) (w 0x2fdc337884d0916 0x3600080150026 0x3441e8bad0095 0x14000801306c6)) (q (w 0x66a006c4330003 0x4b2007c6a711be 0x2ea414d81c303ea 0xc0008039043a) (w 0x4d407f40138012 0x3c00940118022 0xaa443b80110ee6 0x1fa009c0010072))))) (q (q (q (w 0x70c0f680db1876 0x1241548ba90536 0x443b9809b16de 0x4c2a988710b2e) (w 0x2c9c43b803105ba 0x10c01c886710b6 0xc00387f31056 0x3c00280090002)) (q (w 0x26000885b0086 0xd8c021811905d5 0x216c0048867061a 0x2600280030002) (w 0xd340e2819f0f41 0x134c478809b0042 0xc004846d000e 0xdc593400f9056))) (q (q (w 0x1fcc004800f00e6 0x3e0068001000e 0xffc2db879f0015 0x1c00484d31196) (w 0x68c441400b800a 0x2c03280248023 0x240088867001e 0x14001800d000e)) (w 0x1c01b80088007 0x1fcc0018073164e 0x604b800d0002 0x25c0008019000d))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),Z2044,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z284,Z4161,Z284,Z284⟩,(R u91 Z1429 91),(R Z2274 u76 76),Z3525⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1698 65) 101),(R Z2483 u110 110),Z3757⟩,⟨(R Z933 u81 81),Z1862,Z2796,Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1206 u56 56),(R u57 Z2076 57),Z3317⟩,⟨(R Z349 u69 69),(R u30 Z1511 30),Z2336,Z3612⟩,⟨(R (R Z723 u94 94) u110 110),Z1751,Z2586,Z3787⟩,⟨Z989,(R u101 Z1896 101),(R u120 Z2842 120),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),(R (R Z2164 u110 110) u122 122),Z3384⟩,⟨(R u65 Z437 65),(R u91 Z1580 91),Z2390,Z3656⟩,⟨Z817,Z1775,Z2632,Z3861⟩,⟨(R u21 Z1057 21),(R Z1957 u110 110),(R u57 Z2926 57),Z4033⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4141,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R Z1340 u94 94) u122 122),(R Z2220 u123 123),Z3458⟩,⟨(R u12 Z516 12),Z1606,(R u79 Z2424 79),Z3713⟩,⟨Z902,Z1817,(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),Z3105,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R u120 Z2049 120),Z3211⟩,⟨Z291,(R Z1446 u76 76),(R u37 Z2281 37),Z3557⟩,⟨(R u79 Z660 79),Z1723,(R (R Z2487 u110 110) u128 128),Z3761⟩,⟨Z946,(R Z1868 u116 116),Z2804,Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1217 120),(R u121 Z2100 121),Z3323⟩,⟨(R Z378 u16 16),(R u30 Z1515 30),Z2343,Z3616⟩,⟨(R u79 Z763 79),Z1755,(R Z2592 u122 122),Z3800⟩,⟨(R Z1013 u28 28),(R u37 Z1906 37),(R u120 Z2888 120),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1268 121),(R (R Z2169 u110 110) u122 122),Z3395⟩,⟨(R u65 Z450 65),(R u91 (R u79 Z1585 79) 91),(R Z2408 u15 15),Z3663⟩,⟨(R Z829 u76 76),Z1796,(R (R Z2641 u116 116) u123 123),Z3874⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u121 Z2939 121),Z4038⟩⟩,⟨⟨⟨Z173,Z4146,Z173,Z173⟩,(R u91 Z1378 91),Z2251,Z3506⟩,⟨(R u79 Z551 79),Z1649,(R u79 Z2428 79),Z3719⟩,⟨Z908,Z1825,(R u101 (R u85 Z2745 85) 101),Z3907⟩,⟨(R u85 Z1112 85),Z2011,(R u57 Z3118 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4097 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u120 Z2053 120),(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z322 u5 5) u15 15),(R u85 Z1490 85),(R u101 Z2313 101),Z3566⟩,⟨(R (R Z693 u10 10) u16 16),Z1728,(R Z2537 u81 81),Z3775⟩,⟨Z969,(R u37 Z1879 37),Z2826,Z3960⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1222,Z2112,Z3328⟩,⟨Z402,(R u30 Z1519 30),Z2347,Z3620⟩,⟨(R u79 Z775 79),Z1760,Z2601,Z3820⟩,⟨Z1020,(R u37 Z1910 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4024⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4132,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3430⟩,⟨Z495,(R u79 Z1589 79),Z2413,Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),Z1800,Z2650,Z3880⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z2943 121),Z4042⟩⟩,⟨⟨⟨Z180,(R Z4151 u60 60),Z180,Z180⟩,(R (R u91 Z1391 91) u123 123),Z2257,Z3512⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z1656 u94 94) u128 128),(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨Z924,(R Z1842 u44 44),(R Z2776 u56 56),Z3913⟩,⟨(R u21 Z1131 21),Z2024,(R u121 Z3143 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4101,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,Z2064,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u79 Z334 79),(R u30 Z1503 30),Z2330,Z3602⟩,⟨(R Z719 u110 110),Z1735,(R Z2563 u58 58),Z3782⟩,⟨(R u91 Z979 91),(R u101 Z1891 101),(R u120 Z2838 120),Z3993⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1227 120),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3339⟩,⟨Z406,Z1557,Z2383,Z3645⟩,⟨(R u79 Z807 79),Z1770,(R Z2616 u59 59),Z3830⟩,⟨(R Z1037 u116 116),(R u101 Z1934 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4028⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4136,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1336 u94 94) u122 122),Z2201,Z3436⟩,⟨Z505,(R u91 (R u79 Z1596 79) 91),(R u79 Z2417 79),Z3707⟩,⟨Z897,Z1811,(R (R Z2668 u56 56) u60 60),Z3885⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4157 u60 60),(R Z193 u76 76),(R Z193 u76 76)⟩,(R u91 Z1422 91),Z2266,Z3519⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3749⟩,⟨Z928,Z1849,(R u120 Z2792 120),Z3944⟩,⟨(R u21 Z1143 21),(R Z2034 u56 56),Z3158,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4085,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1159 85),(R u120 Z2045 120),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u128 128)⟩,⟨⟨Z287,(R Z4165 u60 60),Z287,Z287⟩,Z1431,(R Z2275 u76 76),Z3536⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2484 u110 110) u128 128),Z3758⟩,⟨(R Z934 u81 81),(R Z1865 u116 116),Z2797,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1213,(R u57 Z2080 57),Z3318⟩,⟨Z372,(R u30 Z1512 30),Z2340,Z3613⟩,⟨(R u79 Z751 79),Z1752,(R (R Z2588 u116 116) u122 122),Z3789⟩,⟨Z992,(R u101 Z1898 101),Z2851,Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1245 57),(R (R Z2166 u110 110) u122 122),Z3388⟩,⟨(R u65 Z440 65),(R u79 Z1582 79),Z2394,Z3658⟩,⟨Z818,Z1782,Z2633,Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z2927 57),Z4035⟩⟩,⟨⟨⟨Z160,Z4142,Z160,Z160⟩,(R u91 Z1369 91),(R Z2221 u123 123),Z3491⟩,⟨(R u12 Z521 12),(R u30 Z1608 30),Z2425,Z3715⟩,⟨Z903,Z1818,(R u37 (R u21 Z2720 21) 37),Z3903⟩,⟨(R u85 Z1106 85),(R u101 Z1999 101),(R u57 Z3106 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),Z2050,Z3231⟩,⟨Z293,(R u30 (R u21 Z1449 21) 30),(R u37 Z2284 37),Z3559⟩,⟨(R Z669 u69 69),Z1724,Z2488,Z3762⟩,⟨(R Z957 u27 27),(R Z1869 u116 116),Z2806,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4111 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1218 120),(R u121 Z2102 121),Z3325⟩,⟨(R Z379 u16 16),(R u30 Z1516 30),Z2344,Z3617⟩,⟨(R u79 Z765 79),Z1756,(R (R Z2593 u116 116) u122 122),Z3810⟩,⟨(R Z1014 u28 28),(R u37 Z1907 37),(R u120 Z2889 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1271 121),Z2170,Z3399⟩,⟨Z455,(R u91 Z1586 91),Z2409,Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,(R (R Z2642 u116 116) u123 123),Z3875⟩,⟨(R u85 Z1066 85),(R u37 Z1962 37),(R u121 Z2940 121),Z4039⟩⟩,⟨⟨⟨Z174,Z4147,Z174,Z174⟩,(R u91 Z1384 91),Z2252,Z3508⟩,⟨(R u91 Z554 91),(R Z1653 u94 94),Z2429,Z3721⟩,⟨Z920,Z1830,(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨(R Z1128 u94 94),Z2016,(R u121 Z3132 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4098 u60 60),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1187,(R u120 Z2054 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1493 85),(R u101 Z2316 101),Z3569⟩,⟨Z698,Z1729,Z2541,Z3776⟩,⟨(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z3981⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1223 120),Z2117,Z3331⟩,⟨Z403,(R u30 Z1520 30),Z2348,Z3632⟩,⟨(R u79 Z776 79),Z1761,Z2607,Z3821⟩,⟨Z1026,(R u37 Z1911 37),(R u120 (R Z2908 u116 116) 120),Z4025⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4133,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u30 Z1293 30),(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨Z502,(R u91 (R u79 Z1591 79) 91),Z2414,Z3689⟩,⟨Z883,Z1801,Z2651,Z3881⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u101 Z1985 101),(R u121 Z2944 121),Z4043⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R (R u91 Z1392 91) u123 123),Z2260,Z3514⟩,⟨(R u91 Z558 91),(R Z1657 u128 128),(R (R Z2457 u16 16) u44 44),Z3742⟩,⟨Z925,(R Z1843 u44 44),(R Z2777 u56 56),(R Z3915 u60 60)⟩,⟨(R u21 Z1133 21),Z2026,(R u121 Z3144 121),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,(R u57 Z2067 57),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 Z335 79),(R u30 Z1504 30),Z2332,Z3608⟩,⟨(R (R Z720 u94 94) u110 110),Z1737,(R Z2565 u58 58),Z3783⟩,⟨(R u91 Z980 91),(R u101 Z1892 101),(R u120 Z2839 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1228 120),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3341⟩,⟨(R u1 Z417 1),Z1562,Z2385,Z3652⟩,⟨(R u79 Z811 79),Z1771,(R Z2618 u59 59),Z3833⟩,⟨(R Z1040 u116 116),(R u101 Z1937 101),(R u57 Z2923 57),Z4029⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4138 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R Z1337 u94 94) u122 122),Z2205,Z3437⟩,⟨(R Z506 u76 76),(R u91 Z1597 91),(R u79 Z2418 79),Z3708⟩,⟨Z898,Z1812,(R (R Z2672 u56 56) u60 60),Z3886⟩,⟨(R u30 (R u21 Z1084 21) 30),(R u101 Z1995 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4048⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u91 Z1424 91),(R Z2271 u76 76),Z3521⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2468,Z3752⟩,⟨Z929,Z1853,(R u120 Z2793 120),Z3946⟩,⟨(R u21 Z1144 21),(R Z2035 u56 56),(R u30 Z3178 30),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2046,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨Z288,(R Z4166 u60 60),Z288,Z288⟩,Z1435,Z2276,Z3545⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2485 u110 110) u128 128),Z3759⟩,⟨Z936,Z1866,Z2798,Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1215 120),(R u121 Z2093 121),Z3321⟩,⟨(R Z374 u16 16),(R u30 Z1513 30),Z2341,Z3614⟩,⟨(R u79 Z754 79),Z1753,(R (R Z2589 u116 116) u122 122),Z3791⟩,⟨(R Z1010 u28 28),(R u101 (R Z1904 u69 69) 101),Z2852,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1256 u27 27),(R Z2167 u122 122),Z3390⟩,⟨(R u65 Z441 65),Z1583,Z2399,Z3660⟩,⟨Z819,Z1785,Z2636,Z3868⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u57 Z2928 57),Z4036⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4143,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u91 Z1372 91),(R Z2222 u123 123),Z3496⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u79 Z2426 79),Z3716⟩,⟨Z904,Z1819,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R u57 Z3111 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1171 85),(R u120 Z2051 120),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z294 u69 69),(R u21 Z1458 21),(R u37 Z2287 37),Z3563⟩,⟨Z671,Z1726,(R u57 Z2490 57),Z3763⟩,⟨(R u91 Z967 91),(R Z1870 u116 116),Z2823,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,(R u121 Z2106 121),Z3326⟩,⟨Z400,(R u30 Z1517 30),Z2345,Z3618⟩,⟨(R u79 Z771 79),Z1757,Z2594,Z3816⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),(R u120 Z2901 120),Z4022⟩⟩,⟨⟨⟨Z139,(R Z4130 u60 60),Z139,Z139⟩,(R u121 (R u91 Z1274 91) 121),Z2188,Z3427⟩,⟨Z491,(R u79 Z1587 79),Z2411,Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,(R (R Z2644 u116 116) u123 123),Z3876⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z2941 121),Z4040⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,(R (R u91 Z1389 91) u123 123),Z2254,Z3509⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1654 u94 94) u128 128),Z2435,Z3722⟩,⟨Z922,(R Z1839 u44 44),Z2753,Z3910⟩,⟨Z1129,Z2020,(R u121 Z3137 121),Z4072⟩⟩⟩,⟨⟨⟨⟨Z35,Z4099,Z35,Z35⟩,Z1188,(R u120 Z2056 120),(R Z3237 u59 59)⟩,⟨(R u79 Z331 79),(R Z1496 u94 94),(R u101 Z2320 101),Z3570⟩,⟨Z702,Z1732,Z2554,Z3778⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),(R Z2830 u56 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1224 120),(R (R Z2138 u44 44) u58 58),Z3333⟩,⟨Z404,(R u30 Z1525 30),Z2354,Z3635⟩,⟨(R u79 Z805 79),Z1763,Z2613,Z3823⟩,⟨Z1029,(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128),Z4026⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4134,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨Z503,(R u91 Z1592 91),(R u79 Z2415 79),Z3690⟩,⟨Z894,Z1808,Z2657,Z3882⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4044⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4153,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R u91 Z1393 91) u123 123),Z2261,Z3515⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R Z1658 u94 94) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩,⟨Z926,(R Z1844 u44 44),(R u120 Z2790 120),Z3916⟩,⟨(R u21 Z1140 21),Z2029,(R u121 Z3150 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1199,(R u57 Z2070 57),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u79 Z343 79),(R u30 Z1506 30),Z2333,Z3610⟩,⟨(R (R Z721 u94 94) u110 110),Z1749,(R Z2567 u58 58),Z3784⟩,⟨(R u91 Z982 91),(R u101 Z1894 101),(R u120 Z2840 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4121 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1229,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3351⟩,⟨(R u1 Z421 1),(R (R Z1574 u15 15) u27 27),Z2387,Z3653⟩,⟨(R u79 Z812 79),Z1773,(R Z2619 u59 59),Z3835⟩,⟨(R Z1041 u116 116),(R u101 Z1938 101),(R u57 Z2924 57),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z157,Z4139,Z157,Z157⟩,(R Z1338 u122 122),(R Z2217 u123 123),Z3439⟩,⟨(R Z507 u76 76),(R u91 (R u79 Z1598 79) 91),Z2420,Z3710⟩,⟨Z899,Z1813,(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u101 Z1996 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4049⟩⟩,⟨⟨⟨Z262,Z4159,Z262,Z262⟩,(R u91 Z1425 91),(R Z2272 u76 76),Z3522⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2479,Z3754⟩,⟨(R Z930 u81 81),Z1855,(R u120 Z2794 120),Z3947⟩,⟨Z1154,Z2042,(R (R Z3179 u58 58) u64 64),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R u120 Z2047 120),(R (R (R (R Z3210 u94 94) u110 110) u122 122) u128 128)⟩,⟨⟨Z289,Z4167,Z289,Z289⟩,Z1438,(R u37 Z2278 37),Z3546⟩,⟨Z651,Z1712,(R Z2486 u128 128),Z3760⟩,⟨Z943,(R Z1867 u116 116),Z2799,Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1216,(R u121 Z2096 121),Z3322⟩,⟨(R Z377 u16 16),(R u30 Z1514 30),Z2342,Z3615⟩,⟨(R u79 Z757 79),Z1754,(R (R Z2591 u116 116) u122 122),Z3792⟩,⟨(R Z1011 u28 28),Z1905,Z2858,Z4019⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2168 u110 110) u122 122),Z3394⟩,⟨(R u65 Z443 65),(R u91 Z1584 91),(R Z2404 u15 15),Z3661⟩,⟨Z823,Z1788,Z2639,Z3873⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4037⟩⟩,⟨⟨⟨Z164,(R Z4145 u60 60),Z164,Z164⟩,(R u91 Z1375 91),Z2250,Z3505⟩,⟨(R u91 (R u79 Z550 79) 91),Z1637,(R u79 Z2427 79),Z3718⟩,⟨Z906,Z1822,(R u101 (R u85 Z2742 85) 101),Z3906⟩,⟨(R u85 Z1109 85),Z2009,(R u57 Z3117 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z298 u69 69),(R u85 Z1488 85),Z2299,Z3564⟩,⟨(R u30 Z691 30),Z1727,(R u121 Z2516 121),Z3764⟩,⟨Z968,(R u37 Z1875 37),Z2824,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1221 120),(R u121 Z2109 121),Z3327⟩,⟨Z401,(R u30 Z1518 30),Z2346,Z3619⟩,⟨(R u79 Z773 79),Z1758,Z2600,Z3817⟩,⟨Z1018,(R u37 Z1909 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4023⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2191 u44 44) u59 59),Z3428⟩,⟨Z492,Z1588,(R u79 Z2412 79),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),Z1799,(R (R Z2645 u116 116) u123 123),Z3878⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),(R u121 Z2942 121),Z4041⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,(R (R u91 Z1390 91) u123 123),Z2255,Z3510⟩,⟨(R u79 Z556 79),(R (R Z1655 u94 94) u128 128),Z2437,Z3724⟩,⟨Z923,(R Z1840 u44 44),Z2770,Z3911⟩,⟨(R u21 Z1130 21),Z2022,(R u121 Z3138 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1190,(R u120 Z2057 120),(R (R Z3258 u123 123) u128 128)⟩,⟨Z332,(R u30 Z1501 30),(R Z2325 u110 110),Z3598⟩,⟨(R Z718 u94 94),Z1734,(R Z2562 u58 58),Z3780⟩,⟨Z972,(R u101 Z1890 101),(R u120 Z2837 120),Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1226 120),(R (R Z2139 u10 10) u44 44),Z3335⟩,⟨Z405,Z1553,Z2382,Z3641⟩,⟨(R u79 Z806 79),Z1765,(R Z2615 u59 59),Z3825⟩,⟨Z1036,(R u101 Z1932 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4027⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4135,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1328,Z2198,Z3434⟩,⟨Z504,(R u79 Z1595 79),Z2416,Z3696⟩,⟨Z896,Z1809,Z2663,Z3883⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u101 Z1987 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z4045⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z4156 u60 60),(R Z192 u76 76),(R Z192 u76 76)⟩,(R u91 Z1421 91),Z2263,Z3517⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3747⟩,⟨Z927,Z1846,(R u120 Z2791 120),Z3943⟩,⟨(R u21 Z1142 21),(R Z2032 u56 56),Z3155,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R Z3263 u123 123)⟩,⟨(R u79 Z346 79),(R u30 Z1507 30),Z2335,Z3611⟩,⟨(R (R Z722 u94 94) u110 110),Z1750,Z2574,Z3786⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),(R u120 Z2841 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2158,Z3372⟩,⟨(R u65 Z434 65),(R (R Z1579 u15 15) u27 27),Z2388,Z3654⟩,⟨(R u79 Z813 79),Z1774,(R Z2620 u59 59),Z3854⟩,⟨(R u21 Z1052 21),(R u101 Z1941 101),(R u57 Z2925 57),Z4032⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4140,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1339 u94 94) u122 122),(R Z2219 u123 123),Z3447⟩,⟨Z512,(R u79 Z1599 79),(R u79 Z2421 79),Z3712⟩,⟨Z901,Z1814,(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4065⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4160,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 Z1427 91),(R Z2273 u76 76),Z3524⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2482 u110 110) u128 128),Z3756⟩,⟨(R Z932 u81 81),Z1859,(R u120 Z2795 120),Z3948⟩,⟨(R u85 Z1156 85),(R u120 Z2043 120),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
