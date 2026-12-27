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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (lf 4094042157) (lf 114912455614601) (lf 1941613)) (node (node (lf 15944059559941) (lf 13087801408) (lf 15944059559941) (lf 15944059559941)) (lf 1532083) (lf 12396576851988690042896) (lf 8523833403)) (node (node (lf 18790662152) (lf 139653010145376) (lf 18790662152) (lf 18790662152)) (lf 68723570810925) (lf 136903762043081) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 680003) (lf 14967070935) (lf 3391829))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 1679555) (lf 69826438291535)) (node (node (lf 927837190414786694) (lf 14362001475) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819308723) (lf 1728595) (lf 16980484285)) (node (node (lf 156134677913626) (lf 17046683755) (lf 156134677913626) (lf 156134677913626)) (lf 139100905971885) (lf 1794259) (lf 3309867)) (node (lf 1026919682631049348) (lf 97926681115943859833552900) (lf 15101272273) (lf 3342687))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 1712333) (lf 16040960177)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 22817710162) (lf 3227907)) (node (lf 12819112079) (lf 12953575599) (lf 15101239453) (lf 3326271)) (node (lf 1384489) (lf 56630687899719) (lf 129757741858980) (lf 3424615))) (node (node (node (lf 2751602697) (lf 139649252048936) (lf 2751602697) (lf 2751602697)) (lf 97318390276241) (lf 14966989007) (lf 2056403)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 1540278906820018198) (lf 3326221)) (node (lf 123708011454621) (lf 1441187619047702576) (lf 69825498701911) (lf 3408201)) (node (lf 828759099802173604) (lf 8486466154191170060422) (lf 130857387704486) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 119311039013001) (lf 13429788191944845393964)) (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 114912858284177) (lf 17114816731)) (node (node (lf 2293768) (lf 16644866148) (lf 2293768) (lf 2293768)) (lf 106115557187741) (lf 136904298930377) (lf 3309863)) (node (lf 125905692598437) (lf 1728707) (lf 17114587351) (lf 3539285))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 1794255) (lf 17114718439)) (node (node (lf 44533509398541) (lf 15301640259) (lf 44533509398541) (lf 44533509398541)) (lf 12819259559) (lf 6107619411) (lf 1720444884832075870)) (node (node (lf 103914654638235) (lf 139654889193596) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401697948) (lf 16846151899) (lf 3309873)) (node (lf 56627600613383) (lf 125908377215173) (lf 6913040483) (lf 3473761))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 13758931085) (lf 130857723101360)) (node (node (lf 14161191059) (lf 13422649416) (lf 14161191059) (lf 14161191059)) (lf 136902151184553) (lf 14564368595) (lf 3326211)) (node (lf 999903581619568790) (lf 140200686117039) (lf 16980287693) (lf 3440961)) (node (lf 57727649128457) (lf 56630687883271) (lf 1892455) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 109963242962996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686289) (lf 16040714439) (lf 1728691)) (node (node (lf 954862087519248516) (lf 126458199326806) (lf 954862087519248516) (lf 954862087519248516)) (lf 35738222026781) (lf 122610110881991) (lf 3424537)) (node (lf 319523) (lf 175926223011888) (lf 12913153249393756520526) (lf 3539273)) (node (lf 828759099802157192) (lf 57729796874311) (lf 57731273498697) (lf 3416479)))) (node (node (node (node (lf 106662426886276) (lf 139647641436176) (lf 106662426886276) (lf 106662426886276)) (lf 12685025453) (lf 972888033719779464) (lf 16980484301)) (node (node (lf 9731956871) (lf 15772155968) (lf 9731956871) (lf 9731956871)) (lf 169328817643556) (lf 114912724066449) (lf 2072701)) (node (node (lf 10537361555) (lf 15772467302) (lf 10537361555) (lf 10537361555)) (lf 139100906021021) (lf 1117015867454570696) (lf 3424553)) (node (lf 99517413499013) (lf 55530505183301) (lf 193520556818512) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 1679437) (lf 17114718383)) (node (node (lf 97317584773257) (lf 1597547) (lf 97317584773257) (lf 97317584773257)) (lf 101167016493206) (lf 14295916691) (lf 140204511707358)) (node (lf 10805813397) (lf 1564735) (lf 15101288661) (lf 3391797)) (node (lf 96218610196615) (lf 125907840311429) (lf 59930430971941) (lf 3375461))) (node (node (node (lf 1140924423) (lf 117659019165736) (lf 1140924423) (lf 1140924423)) (lf 11215841098488869093392) (lf 1695823) (lf 1007715)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 4228341787) (lf 119311307415701) (lf 3482023)) (node (lf 10805813393) (lf 17114325179) (lf 1135030266031145164) (lf 3547567)) (node (lf 10920940892388331929608) (lf 113812943986823) (lf 13208364209916567371814) (lf 3244399))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 7084346957107568115856) (lf 16040714383) (lf 16711876792)) (node (node (lf 1252047976952643590) (lf 138552827412566) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 68723570860061) (lf 972895731106496662) (lf 3244315)) (node (lf 24741763391493) (lf 869299194305118384) (lf 15101321435) (lf 3260747)) (node (lf 1433773) (lf 57729796874249) (lf 893035) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 745549) (lf 139104127590573)) (node (node (lf 13892722831) (lf 13422362691) (lf 13892722831) (lf 13892722831)) (lf 846777897163571348) (lf 123709085524113) (lf 1711436586065690684)) (node (node (lf 12550627475) (lf 2031723) (lf 12550627475) (lf 12550627475)) (lf 106115557073053) (lf 8255168603) (lf 3162411)) (node (lf 810742502202318980) (lf 55530236715013) (lf 193520556818512) (lf 3211615))) (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 7315497029) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 16913031292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622761) (lf 8043744303020015894674) (lf 1148555359906676926)) (node (lf 10805797015) (lf 1432213954964701230) (lf 14698586269) (lf 3522869)) (node (lf 11745419399) (lf 8412670172895966150788) (lf 13134550210374361710628) (lf 3506533))) (node (node (node (lf 1140924421) (lf 11275165736) (lf 1140924421) (lf 1140924421)) (lf 106114751783057) (lf 6375989319) (lf 811059)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 12819325107) (lf 52232641470535) (lf 3178761)) (node (lf 15100813457) (lf 17114325167) (lf 1826911) (lf 3227975)) (node (lf 101716168335497) (lf 127008023109831) (lf 131407143526567) (lf 3359091))) (node (node (node (lf 756683911430455428) (lf 16644472884) (lf 756683911430455428) (lf 756683911430455428)) (lf 11289668610479358230546) (lf 53331750412305) (lf 8523849851)) (node (node (lf 1237127) (lf 15033262176) (lf 1237127) (lf 1237127)) (lf 35738221912093) (lf 119311441764553) (lf 3440925)) (node (lf 55528088969221) (lf 869298094524989600) (lf 140202833862863) (lf 3211601)) (node (lf 1925295) (lf 12101532530700077023240) (lf 1941739) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702989) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 42333143965709) (lf 109964048269376) (lf 42333143965709) (lf 42333143965709)) (lf 1466515) (lf 12396644407632502292496) (lf 17114833147)) (node (node (lf 2293782) (lf 126459138850916) (lf 2293782) (lf 2293782)) (lf 68723570810909) (lf 123709622493385) (lf 3326245)) (node (lf 88255274414894044026257412) (lf 811075) (lf 17114587355) (lf 3424597))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 1794253) (lf 69826438291503)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 12416606375) (lf 5839167571) (lf 139105000063164)) (node (node (lf 1279055281468424204) (lf 17047576702) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 139100905971869) (lf 2056411) (lf 3326251)) (node (lf 1368103) (lf 117111747322053) (lf 15101272225) (lf 3375457))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 15906513101) (lf 15906513073)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 106115288703145) (lf 186922681647172) (lf 3252619)) (node (lf 14966546575) (lf 1581247) (lf 16980385997) (lf 3350935)) (node (lf 22542605918217) (lf 47833655336967) (lf 125909249589412) (lf 3457383))) (node (node (node (lf 4899086345) (lf 105565196386356) (lf 4899086345) (lf 4899086345)) (lf 11879686313) (lf 16040730831) (lf 2056371)) (node (node (lf 810733704834072708) (lf 139652204838996) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029082) (lf 1540282755446259734) (lf 3277079)) (node (lf 123708011454609) (lf 175926223028284) (lf 69825498701903) (lf 3424585)) (node (lf 792726454291169416) (lf 8486466157489704943750) (lf 127008761233574) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 972891882211819716) (lf 16980484325)) (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125476) (lf 15101206735) (lf 17114816699)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 1008925627905638600) (lf 3326247)) (node (lf 99517145063557) (lf 1859779) (lf 17114587343) (lf 3359063))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 1925327) (lf 16040911055)) (node (node (lf 44533509398537) (lf 15302418532) (lf 44533509398537) (lf 44533509398537)) (lf 12819161239) (lf 5839151123) (lf 1720444884832075838)) (node (lf 103914386186381) (lf 9298023808194401632412) (lf 14967070875) (lf 3227955)) (node (lf 10846892702916925472774) (lf 117111478853765) (lf 15504023779) (lf 3490145))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 1941709) (lf 130857723101360)) (node (node (lf 10403111059) (lf 15772221512) (lf 10403111059) (lf 10403111059)) (lf 1116998273120764072) (lf 119311307530437) (lf 3350935)) (node (lf 999903581619568782) (lf 17114341567) (lf 14295867549) (lf 3473729)) (node (lf 10920688686960707141640) (lf 98531217785703672605851654) (lf 61029808365607) (lf 3309933))) (node (node (node (lf 92918464454791) (lf 116560312827956) (lf 92918464454791) (lf 92918464454791)) (lf 12953460905) (lf 13893165199) (lf 137454121795762)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 119311441649815) (lf 3473689)) (node (lf 417827) (lf 106115691421873) (lf 12913288357382577635406) (lf 3162443)) (node (lf 876591) (lf 44535120453641) (lf 57731273498665) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 972891882211819656) (lf 16980484269)) (node (node (lf 96216999387271) (lf 16644571200) (lf 96216999387271) (lf 96216999387271)) (lf 103916265447589) (lf 15101206733) (lf 208915598884972)) (node (node (lf 12550643867) (lf 16644882534) (lf 12550643867) (lf 12550643867)) (lf 106115557138605) (lf 1117015867454554312) (lf 3457321)) (node (lf 125906229502117) (lf 42336097181701) (lf 193520556818512) (lf 3490135))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 5436448837) (lf 16040714415)) (node (node (lf 6493974569610265067656) (lf 2031683) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 104465954029718) (lf 14698602707) (lf 140204511707326)) (node (lf 103914386137229) (lf 69823350956091) (lf 16980386011) (lf 3424565)) (node (lf 127005338443943) (lf 125908377182341) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 2751537159) (lf 123156577386536) (lf 2751537159) (lf 2751537159)) (lf 11215908654132681342992) (lf 5436465223) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819341499) (lf 14295802005) (lf 3514795)) (node (lf 12953329821) (lf 1564847) (lf 1008926177527169180) (lf 3178821)) (node (lf 10920940892388331913224) (lf 127008023060679) (lf 13208337187768711561254) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 1466419) (lf 8781650092566125265038) (lf 16711876792)) (node (node (lf 1237139) (lf 139652339056726) (lf 1237139) (lf 1237139)) (lf 35738221977645) (lf 999917878962077846) (lf 3293467)) (node (lf 55528357437477) (lf 869299194305118368) (lf 123710025162959) (lf 3293515)) (node (lf 1532077) (lf 12101532530700077023300) (lf 909419) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 745551) (lf 130307497500845)) (node (node (lf 11745222791) (lf 13423370312) (lf 11745222791) (lf 11745222791)) (lf 828761849185206420) (lf 14027399313) (lf 208915598770236)) (node (node (lf 981886983818403986) (lf 2031851) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472877) (lf 6376087579) (lf 3195179)) (node (lf 1026919682631073957) (lf 55531042086981) (lf 23623114832) (lf 3277151))) (node (node (node (lf 4764917767) (lf 15301640227) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 5167947789) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 17046683715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711622837) (lf 1744981) (lf 3162371)) (node (lf 12819112091) (lf 12953575611) (lf 16980336797) (lf 3211583)) (node (lf 15503581351) (lf 1630279) (lf 130307497681061) (lf 3539301))) (node (node (node (lf 2751537157) (lf 15771959336) (lf 2751537157) (lf 2751537157)) (lf 12953460911) (lf 7449731143) (lf 679987)) (node (node (lf 99516339626117) (lf 14227955796) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 52232641372183) (lf 3178765)) (node (lf 15101075617) (lf 1581121) (lf 53332690034775) (lf 3293511)) (node (lf 97318121808009) (lf 127008023044231) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 900799099506311300) (lf 138550545711156) (lf 900799099506311300) (lf 900799099506311300)) (lf 1482931) (lf 53331750395977) (lf 8389615707)) (node (node (lf 14429642887) (lf 15772418144) (lf 14429642887) (lf 14429642887)) (lf 68723839311917) (lf 136903762043093) (lf 3490077)) (node (lf 55528894341157) (lf 1597507) (lf 15101321423) (lf 3293521)) (node (lf 128655344124076) (lf 12101532530700077006856) (lf 1958123) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 123709085573321) (lf 16980599003)) (node (node (lf 18790662152) (lf 15301697636) (lf 18790662152) (lf 18790662152)) (lf 68723570745373) (lf 136904298930389) (lf 3211559)) (node (lf 99517413531813) (lf 1614019) (lf 140202699579599) (lf 3473749))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 26939175837705) (lf 15033172035) (lf 26939175837705) (lf 26939175837705)) (lf 12819308711) (lf 6107603027) (lf 2089087)) (node (node (lf 156134677913612) (lf 16913465468) (lf 156134677913612) (lf 156134677913612)) (lf 139100905906333) (lf 1794203) (lf 3178801)) (node (lf 25841275035655) (lf 125907840344261) (lf 1013431976446263456) (lf 3408225))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 1679557) (lf 15973843152)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 136902151184565) (lf 186922681647172) (lf 3260675)) (node (lf 855771900466610318) (lf 17114341567) (lf 15101173917) (lf 3375425)) (node (lf 26940786647049) (lf 56629748359175) (lf 1062975421309026468) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 12080144436) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766673) (lf 14027448463) (lf 1859795)) (node (node (lf 954848892909928580) (lf 123159664394326) (lf 954848892909928580) (lf 954848892909928580)) (lf 1548349) (lf 12617996332616565440534) (lf 3375385)) (node (lf 1008911880453062800) (lf 1441187619047702576) (lf 69825364451415) (lf 3457353)) (node (lf 828755251310133384) (lf 1646665) (lf 130857387475110) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 16644177936) (lf 1597575) (lf 1597575)) (lf 7315234829) (lf 7969930299079227113608) (lf 15906676941)) (node (node (lf 918828892453732493) (lf 126456722931776) (lf 918828892453732493) (lf 918828892453732493)) (lf 169328817643570) (lf 14027448465) (lf 16846119099)) (node (node (lf 1270046982634954770) (lf 139653278580836) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 103916399665309) (lf 1117015867454570708) (lf 3375401)) (node (lf 125906229469349) (lf 1613893) (lf 9371954918371161194702) (lf 3408215))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 1794243) (lf 16040911023)) (node (node (lf 114909770817679) (lf 15435874371) (lf 114909770817679) (lf 114909770817679)) (lf 104465954128038) (lf 14430150867) (lf 1720444884831944766)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 14698569883) (lf 3277107)) (node (lf 10847144907794593103878) (lf 125907571875973) (lf 1053968771944571074) (lf 3514795))) (node (node (node (lf 13356032135) (lf 109962437656616) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 1679501) (lf 15973613744)) (node (node (lf 12013723795) (lf 16644636744) (lf 12013723795) (lf 12013723795)) (lf 4228358203) (lf 14564368581) (lf 3416479)) (node (lf 999903581619536014) (lf 1564859) (lf 16980287645) (lf 3506497)) (node (lf 10920940892388331929636) (lf 118211393167559) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 110510650499207) (lf 117659824472116) (lf 110510650499207) (lf 110510650499207)) (lf 11879653521) (lf 16040845519) (lf 2040024)) (node (node (lf 5838659603) (lf 15772336214) (lf 5838659603) (lf 5838659603)) (lf 33539064504349) (lf 999917878962176198) (lf 3490073)) (node (lf 1351717) (lf 106115557171377) (lf 123710025195735) (lf 3195211)) (node (lf 876603) (lf 57729259986953) (lf 57731273269289) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (lf 15906250925) (lf 972891882211803272) (lf 15906480301)) (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 101716973625493) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 14698127515) (lf 138553901154406) (lf 14698127515) (lf 14698127515)) (lf 106115557138589) (lf 1794139) (lf 3506473)) (node (lf 125905692565637) (lf 55531042054213) (lf 23623114846) (lf 3539287))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 7315529805) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 2031811) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 104465551376534) (lf 14430134419) (lf 140204511576254)) (node (lf 10537312397) (lf 69823350956079) (lf 15101288605) (lf 3473717)) (node (lf 11342766215) (lf 7822338331541218279556) (lf 13134568226422340206660) (lf 3424613))) (node (node (node (lf 4899020807) (lf 125355600674856) (lf 4899020807) (lf 4899020807)) (lf 106114751783081) (lf 6376005711) (lf 1007667)) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (lf 12685107355) (lf 972894631594852500) (lf 3547567)) (node (lf 15100813469) (lf 17114325167) (lf 1135030266031079580) (lf 3227973)) (node (lf 92919941079177) (lf 118210990497927) (lf 13208364209366475784230) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 12080472116) (lf 110512261111941) (lf 110512261111941)) (lf 3959857203) (lf 1712209) (lf 16711876792)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 35738221977629) (lf 999917328870719638) (lf 3375389)) (node (lf 29139809902597) (lf 869299194305052832) (lf 140202833862871) (lf 3342667)) (node (lf 1925293) (lf 12101424440460528091144) (lf 876643) (lf 3408255)))) (node (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 13892706439) (lf 14227767363) (lf 13892706439) (lf 13892706439)) (lf 846776247694688404) (lf 15101206673) (lf 16980599021)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 12765696389844703002650) (lf 3244331)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 15101321433) (lf 3293535))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 7315496973) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953526441) (lf 186922681647172) (lf 3187075)) (node (lf 12819112087) (lf 12953575611) (lf 15101239501) (lf 3277119)) (node (lf 15503515783) (lf 47834058006599) (lf 125909316706469) (lf 3359079))) (node (node (node (lf 4899020805) (lf 16644374568) (lf 4899020805) (lf 4899020805)) (lf 11879702673) (lf 7449862223) (lf 1666398938913718322)) (node (node (lf 117108525670533) (lf 15772319828) (lf 117108525670533) (lf 117108525670533)) (lf 16845889723) (lf 1540282755446358086) (lf 3244301)) (node (lf 106113677893777) (lf 35738356260913) (lf 69825498701915) (lf 3342663)) (node (lf 101716168319113) (lf 7896134315035445444742) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 900812293645844612) (lf 139650057355316) (lf 900812293645844612) (lf 900812293645844612)) (lf 12550840499) (lf 53331750395921) (lf 8389615675)) (node (node (lf 1761431) (lf 16644833376) (lf 1761431) (lf 1761431)) (lf 68723839311901) (lf 123709622509769) (lf 3522845)) (node (lf 55528894275589) (lf 565315) (lf 17114603743) (lf 3342673)) (node (lf 1417261) (lf 119310502125765) (lf 1925347) (lf 92368640737296))))) (node (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 119310502109321) (lf 13429720636300764741676)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 14027448521) (lf 16980598971)) (node (node (lf 18790662152) (lf 15772450916) (lf 18790662152) (lf 18790662152)) (lf 106115557187765) (lf 136903762026697) (lf 3227943)) (node (lf 95119098552453) (lf 1630403) (lf 14967038159) (lf 3490133))) (node (node (node (lf 11074117765) (lf 16644276252) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 1695939) (lf 13503584176538449985582)) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (lf 12416508055) (lf 5704933395) (lf 69826438225983)) (node (node (lf 88521223397525) (lf 17047683198) (lf 88521223397525) (lf 88521223397525)) (lf 7084401006900703232156) (lf 14967070931) (lf 3211569)) (node (lf 56628003282983) (lf 112713432342661) (lf 1859683) (lf 3440993))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 15906480325) (lf 15973843120)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 136901614280873) (lf 22817710148) (lf 3293443)) (node (lf 999887088542466190) (lf 12953575599) (lf 16980385949) (lf 3408193)) (node (lf 57727112224777) (lf 56630687948871) (lf 129757741613220) (lf 3539303))) (node (node (node (lf 4899282953) (lf 13087703092) (lf 4899282953) (lf 4899282953)) (lf 12953460909) (lf 14966972615) (lf 1859763)) (node (node (lf 954862087519248530) (lf 125358687682646) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738222026805) (lf 119311441748167) (lf 3408153)) (node (lf 303139) (lf 175926223028272) (lf 69825364418639) (lf 3490121)) (node (lf 828759099802173576) (lf 44535120453701) (lf 1071983720075411622) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 936859236700815496) (lf 15906676909)) (node (node (lf 918828892453707908) (lf 12885778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328347856932) (lf 14027432137) (lf 9372081034554964132026)) (node (node (lf 1270064576834265106) (lf 15435915366) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100906021045) (lf 1117012018962530504) (lf 3408169)) (node (lf 125905424130181) (lf 46734412161093) (lf 1843297) (lf 3424599))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 1053962173398220994) (lf 17114718415)) (node (node (lf 97317584773261) (lf 15436636262) (lf 97317584773261) (lf 97317584773261)) (lf 104465954128022) (lf 14698586323) (lf 1720444884026638398)) (node (lf 88521223348365) (lf 9298023808193998979228) (lf 16846119067) (lf 3375413)) (node (lf 11745435815) (lf 125908377247941) (lf 1876069) (lf 3539297))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 15906480269) (lf 15839396016)) (node (node (lf 14161207443) (lf 138551887888456) (lf 14161207443) (lf 14161207443)) (lf 4228341811) (lf 14564368533) (lf 3449251)) (node (lf 999903581216882830) (lf 17114325179) (lf 16980222109) (lf 3522881)) (node (lf 10920940888539839889416) (lf 127007486189767) (lf 13208364209916567371846) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 12953460881) (lf 14966972559) (lf 2039992)) (node (node (lf 5838659591) (lf 16644751446) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 999917878962176150) (lf 3522841)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 140202833862875) (lf 3244363)) (node (lf 10994736881380318609442) (lf 57729796874309) (lf 57731139051561) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 647245) (lf 139104127590605)) (node (node (lf 11745239183) (lf 139650862661696) (lf 11745239183) (lf 11745239183)) (lf 846777897163571364) (lf 15101206729) (lf 208915598884924)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472885) (lf 6376087635) (lf 3522857)) (node (lf 125906229436549) (lf 46734143692805) (lf 193520556818512) (lf 3359067))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 5436448781) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953526453) (lf 14698569875) (lf 140203706269886)) (node (lf 6936696433977169445004) (lf 1432179870104240174) (lf 16980336853) (lf 3506485)) (node (lf 15503532199) (lf 8412634141899923931268) (lf 13134568226422340206628) (lf 3457381))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 11879702697) (lf 7449747535) (lf 811091)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 16845873339) (lf 1761367) (lf 3383707)) (node (lf 12953329809) (lf 2089151) (lf 1135026967093543068) (lf 3342661)) (node (lf 101716705222823) (lf 127007083520135) (lf 131407143526599) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 15772057652) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 53331750412361) (lf 2056315)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 68723839311925) (lf 123709622509781) (lf 3391773)) (node (lf 55528894308389) (lf 869299194036617376) (lf 15101321431) (lf 3178833)) (node (lf 1532079) (lf 12101532526851584983048) (lf 1007723) (lf 3441023)))) (node (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 1695949) (lf 1957999)) (node (node (lf 13892968591) (lf 14228676692) (lf 13892968591) (lf 13892968591)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 16980598973)) (node (node (lf 156132597514252) (lf 16913358972) (lf 156132597514252) (lf 156132597514252)) (lf 103915996946589) (lf 1827035) (lf 3260715)) (node (lf 1026919682362613892) (lf 97926681079912863791333380) (lf 123710025179297) (lf 3318163))) (node (node (node (lf 10134560903) (lf 2031651) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 14027432133) (lf 16040960209)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 16711688377) (lf 186922681647172) (lf 3195139)) (node (lf 14966595735) (lf 140200686117051) (lf 16980386005) (lf 3309887)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 129757741859012) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766697) (lf 14027448519) (lf 2056419)) (node (node (lf 117110136348821) (lf 16644735060) (lf 117110136348821) (lf 117110136348821)) (lf 12550824091) (lf 1540282755446358038) (lf 3293453)) (node (lf 123705863938193) (lf 1441187619047702576) (lf 53332690001999) (lf 3375433)) (node (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 130857387704518) (lf 3449251))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 53331750363153) (lf 8523833435)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (lf 33538661785629) (lf 136904298930391) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 581699) (lf 140202699612375) (lf 3375445)) (node (lf 3288703013) (lf 119311039013063) (lf 2056427) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1372495c3c109b9 0x1e9a496c3c70abe 0x1654497c6e90fbe 0xa7a499c1031263) (w 0x24d606d8191063e 0xa7a49bc27b055d 0x1ab249cc0db0316 0x128c26f493b8cf2)) (q (w 0x85c10c8136927b 0x1a4c32984bc927f 0xcfc1a481fa9283 0x250e32986ac867f) (w 0x138a4a2c7e90f65 0x251e37286d70f16 0x16142764949820e 0x25363f9878a9297))) (q (q (w 0x1e944a7c7e90fcd 0x16544a9c69312a3 0x17824abc60312ab 0x25405b49598cce) (w 0x1ac204ac42f011e 0x2534372495b8cc2 0x137a4afc4df12bb 0x128c26049618cb6)) (q (w 0x25963f987f092c7 0x259e08880d5026d 0x25a62b983cd09e5 0x3844b5c3ab09a9) (w 0x25be17a828c92db 0x182c43849718cb6 0xd1c0fd497390f6 0x16a42e7433d867a)))) (q (q (q (w 0x21a4283886a868f 0x141c442497590f2 0x1bda4bbc8931106 0x25e63d286f78fd2) (w 0x25ee3c587f30efd 0x25fe26e897d897e 0x260647e815b1125 0x1be24bfc4a312fd)) (q (w 0x4944c1c7330fbe 0x1fa43a342898512 0x261e3f1876c930b 0x1fc44c4c7f30f45) (w 0x1b5c3ec865c9317 0x26361ac81fa8fb3 0x1cca4c7c66d11f9 0xd2c35a49918fbe))) (q (q (w 0x1e424cac5891327 0xaca4cbc7c30fae 0xd5c157499986ae 0x26763f487809337) (w 0x164c25f899f8f4a 0x182c2df49a18946 0x1e2a4d2c3a91347 0x1eb43d549899312)) (q (w 0x1cc24d4c74d134f 0x266c44b49ab930a 0x26be1e984f0935b 0x1be44d8c7df0f05) (w 0x1aa24d9c125098a 0x267c2c949b58ca6 0x12fe25184be936f 0x266a4dcc6830d45))))) (q (q (q (q (w 0xf5427949bb84f6 0x26fe3f98744937b 0x164a4e0c7f30fc9 0x97c0fd451b8a36) (w 0x271633186a29387 0x1dca37dc6d30df5 0x7bc20e87210f3e 0x272631881fa938f)) (q (w 0x9fc14c49cb8bf6 0x36400849cd81b2 0x27460c2829e939f 0x1c8e0f786cb0e45) (w 0x274e1a181b50565 0x1cc24eac6590b71 0x22d400849d78fd2 0x1e1c3d68736916b))) (q (q (w 0x130c4edc28f13b3 0x1edc3eb878493bb 0x27862dc84c313bf 0xaca4f1c99f0b35) (w 0xd3c0fd49e5835e 0x279e4df87f0869f 0x26ac1b449e986ce 0x278e4f184c693d7)) (q (w 0x19ba4f6c7ad0f0d 0x1fcc3de42c7858e 0x1ab24f8c7b113df 0x182c32249f38cfe) (w 0x27de33482b093eb 0x130a4fcc53b085d 0x1c840f749fb8cb6 0x27f6234863c8e43)))) (q (q (q (w 0x193a4ffc26b06ed 0x137a500c61304c6 0x9ac0f34a039286 0xf641e788c0940b) (w 0x28264c887ea940f 0x282e1818697051a 0x1a5a506c7df0fd5 0x28461488a0f9412)) (q (w 0x19aa4e7c0e1139d 0x18043244a138a46 0x26164c287e6942b 0x1fa43874a1786c6) (w 0x1d2250dc7311433 0x163250ec7110fbe 0xea42e14a1f8a56 0x288e346866a9443))) (q (q (w 0x1052512c2430395 0xa2a513c3a3091e 0x19ca514c303141e 0x28b62838a2b8576) (w 0xa32517c5070cd9 0xa940a74a318cb6 0x1e3e3ef878e9467 0x1d8a51ac4dd0fee)) (q (w 0x28de3d387638fbe 0x28ee2cc8a3987f2 0x193251ec6830d61 0x1f743604a3f8462) (w 0x290e001871d1483 0x1c42522c32103f5 0xc3c52247118fbe 0xc520876e948b)))))) (q (q (q (q (q (w 0xb743474a41883a 0x291e141866b055e 0x1642524c2e10d1d 0x198c35c495392a6) (w 0x1b343f386969497 0x293e4a88696949b 0x19442db4a518b36 0x295613d829a94a7)) (q (w 0x1d8252bc56109b9 0x7a252cc7810fd2 0x185c2df407180e2 0xc4419281fa94b7) (w 0x27e62a789f894bb 0x1ab252fc1770b71 0x1b2c3644a619316 0x1b2e13f80d28d93))) (q (q (w 0x298e25e86570b69 0x1ece36687810f66 0xa641a6821703f5 0x299613d89370536) (w 0x1f92533c2810cd5 0x1eb43c94a69929a 0x29ae0bb81cc8f27 0x1652536c28103f5)) (q (w 0x1e2c36b8a6f8f46 0x19aa539c4dd14e3 0x16342938a758d0a 0x29de30086448a4f) (w 0x166a53cc6790d2d 0xcec1b9495192a2 0x29f623a8a7694f7 0x137253fc3ff0c99)))) (q (q (q (w 0xd8a540c6d70f16 0x2a162ca8a839352 0x1a5a543c60d0b7d 0x26ac1b14a89942e) (w 0x185421749ab851a 0xe1c326864708be 0x2a3630a86449517 0x2a32527ca4f0b29)) (q (w 0x7ec274850b07fe 0x1a24345842f0cda 0x1adc35984670bfe 0x12ec2c78387054a) (w 0x193410a8644951b 0x6ec546866e951f 0x13a43584a8d8bba 0x1adc274866c9523))) (q (q (w 0x2a4e27d866c89d3 0x2a563228a8f0c39 0x191254bca7f0cd9 0x19b454b821507fe) (w 0x17fc34583dd03f6 0x2a5e35b86b308ce 0xa943374a99870e 0x13426b81bb1532)) (q (w 0xa942744a998bba 0x2a7634581fa9537 0x193454786b10462 0x141c1ee845f08ce) (w 0x19b454d88d311da 0xe1c5468a990cde 0x1a52546c5dd009a 0x2a7e1b48a99930a))))) (q (q (q (q (w 0x221c4368aa185ee 0x90c30082bf0576 0x117c33c864d0c8a 0x234c28383dd1547) (w 0x1774026838711e6 0x117c3264aa58cda 0xe1c53f83dd154f 0x13744a686f49553)) (q (w 0x205c25083030242 0x42c17081130cd6 0x119c54781fb029e 0x141c1ee846b08be) (w 0xe1c442889110c6 0x19aa37ac66d0776 0x1e2c26e84a11492 0x119c0a78a6f0dae))) (q (q (w 0xf941ee84290856 0x292634883bb070e 0x19141218601153d 0x177422f864d153f) (w 0xffc54f8a7e9557 0x25d417b8aab07ba 0x29fe2ee804d070e 0xf941ee846b1491)) (q (w 0xa8c15d86f514fe 0x15840dd82a5054e 0x176c02683870cf2 0x17743368aa5057e) (w 0x1a6c4a786e68deb 0x44c41582fd0212 0x191411881fb0c02 0x2926491864d151e)))) (q (q (q (w 0x1c543b3c7ad0ecd 0x29241538a3294ff 0x11ac22f846700ce 0x225c28383dd11a2) (w 0xafc37a886111c6 0x19b42ee804d070e 0x1bd40eb8aa88deb 0x1bd633685dd009a)) (q (w 0x1b34519c6e70211 0x1a5454fc7e71493 0x1bba552c6470c02 0x2aae08486ef8daa) (w 0x2a9617b86791549 0x1d2436786e90211 0x90c557c369155b 0xaec43582f7154a))) (q (q (w 0x6dc42780670bba 0xafc4424aa5917e 0xf4c54988e3154a 0x160427746f58dea) (w 0x1bd654686f4954b 0xde41bb83190679 0x19ba559c1531563 0xe5425e46f58dea)) (q (w 0x2ade23a859a956b 0x131c55cc9b10fd5 0x170c300838d0d26 0x194c2604abb8b82) (w 0x1fac3c38abd8d2e 0x1ccc39b86cf0da6 0x1b0c36080028da7 0x5dc55d890c8d83))))))) (q (q (q (q (q (q (w 0xa34148865502da 0x1302361c2f70da6 0x1fac32d86cf0f06 0x1e1e3698697051a) (w 0x225c55fc2bf0cdd 0x6dc2ed88610d86 0x19d2361c6f5151a 0x19141ff8ac1857e)) (q (w 0x180452b88871587 0x1b3c3c587eb0d26 0x13043bf87830dae 0x2b1633c83bb0cb6) (w 0x5b40bb8abb11cd 0x13044bd8a56958f 0x18045614ac98946 0x1ccc36787eb0d26))) (q (q (w 0x2b144438ac7051e 0x2b242ed85dd07a6 0x19e43c382f70776 0xf7455186748e67) (w 0x1342c783870a16 0xeec56484bb0bba 0x2a8e37a86c30e66 0x131c0e78a190f01)) (q (w 0x7ea50cc3950bde 0x110c307842f0d1a 0x10ba561c64d0c8e 0x664346802f150e) (w 0x19ac561820f03f6 0x19bc15f82a31122 0x19b455d84e70376 0xf642ed85dd070e)))) (q (q (q (w 0x57415f8378958b 0x200c441881b04de 0x220a563c06100ce 0xdc2565c88b1432) (w 0x2b2a566c2370462 0x68c5628ac7157e 0xc0c17b82e5050a 0x1b0c39986790f0e)) (q (w 0x1cce55186f5036e 0xa3c551c65b0981 0x422562c7310f02 0xd0c1574ac79262) (w 0x2aec55f888a9597 0xbdc399816d02ee 0x19e437a85db0f0e 0x11d432247338d86))) (q (q (w 0x1a4c30085b107e6 0x1b3436787610fd6 0xe5426387810f06 0x1b3e0b68abb10aa) (w 0x1e1c17b82bf108d 0x1b0c33c87330cde 0x34a361c6f5036e 0xaec422452f8a5e)) (q (w 0x90c38981ca8e67 0x4243758ac30da2 0xa8c15d866b10ee 0xf6439980670376) (w 0x19b4337850b09ce 0x17740d1858f070e 0x1bd40db84bb0bb6 0x2862399c3e50d86))))) (q (q (q (q (w 0xaec422887100ce 0x1934221861c8f07 0x1e0c33744438c8e 0x1bd40db81a30e66) (w 0xaec33747338d86 0x42250cc87d0f07 0x2b3e4308ac380ce 0x1b9c56786791575)) (q (w 0xe3426387810d9a 0x17bc1fb4ad18b86 0x2b560338a3295a7 0x1b3a56bc2bb10e1) (w 0x1b9c56a8acf0cf2 0xe5426387810d9a 0x5b4568866f15ae 0x176c2ee83bb0e66))) (q (q (w 0x1b0c54686f5036e 0x1cce08981488d9f 0x21a41e98ac910d9 0x1b3c33782bb0776) (w 0x21f2367c6f50d86 0x1b0c33786cf0576 0x10fc1da46c3951a 0x12cc51146cf805e)) (q (w 0x18340fd842f0deb 0x2b4a546c5f90c1e 0xe544384acf80ce 0xbdc3c34ad190d2) (w 0x2b5e39187d495a7 0x1a4a56cc0eb0205 0x90c1b34adb8872 0x2b7e23a864895bb)))) (q (q (q (w 0x2b860dd8a6d055d 0x6ec57082a91519 0x291a154c5f90c1e 0x441da8423084a) (w 0xaa42df85c1005e 0x109613d82968553 0x1c5a523c2dd0cd5 0x6cc0fd47178daa)) (q (w 0x2b8e08981fa8367 0x7ba36ac6d50e71 0x180434947399486 0x2b960c984249487) (w 0x166a573c2bb14a9 0xe342e14ae9946e 0x1e0456284c702da 0x1b4e369828c95d7))) (q (q (w 0x2b4c17b8aed8caa 0x2bbe423884515a7 0x130238ec71d03dd 0x2bce3498af19572) (w 0x1f9426086530d25 0x19442da4af58efe 0x2be603383f695ef 0x7ea3b7c76f0839)) (q (w 0xc340fd4afb860e 0x194c34b430d863e 0x1b343c087e7097a 0x166c51b83f295fb) (w 0x2bfe1ca89e2946f 0x2a463418a910cd9 0x19ba580c8d1119e 0x1a1c5334a9b9536)))))) (q (q (q (q (q (w 0x1934547823103f6 0x139c57f84751607 0x24a4491890d0cda 0x42257fcb011536) (w 0xfdc3b286d10dd6 0x177457f4b018bde 0x24a257fc3d30bb6 0x170254dc5dd1536)) (q (w 0x1fa43734b058c16 0x1b3c2df4b078e62 0x248c5828b030c16 0x2a6c3368a9109ce) (w 0x176c2ee838715fe 0x1d82367c3d30976 0x27ec1474a91928a 0x2bfe39887811537))) (q (q (w 0x1c3a584c1510179 0xac14c4b0b928a 0x1f6010807c961b 0x19ba587c2170531) (w 0x1f5c3b242c98592 0x882589c6eb1623 0x29642614b158112 0x2c6615d8424962f)) (q (w 0x2c6e03380630ff9 0x42458ec92f0b35 0x2c8615d8936963f 0x2c0a591c6190b81) (w 0x2c96342842f0882 0xe1c151866b0bfe 0xf642ed85dd0cde 0x2c9c273866c964f)))) (q (q (q (w 0x2ca632a86ac964f 0xa595c99d0dcd 0x170235dc6bd0d76 0x2bfc485816d151a) (w 0x1af61dd8387159e 0xe544858a8d0b7d 0x1b443b286bd071a 0x42437386eb0d9a)) (q (w 0xe1c15d82a310f6 0xe5458046bd80ce 0x13ac27382a91216 0x217c03386bd0ce6) (w 0xeec1c381b70376 0xf6425d85db009a 0xf4c46786cf0d4a 0x1302154c6c3164e))) (q (q (w 0x41a35ec6cd0f02 0x1b3e3c586d70dca 0x1bac368c7d70e25 0x1d9608481cb0e27) (w 0x295c2ac86b71251 0x2a362ee83bb09ba 0x2a343c686cd1589 0x1382546c4a3054a)) (q (w 0x14a40a4495d92ba 0x12dc08b81510cd6 0xbd421780111052 0x203c1b483cf075a) (w 0x19c03081c5119e 0x1b3437387470212 0xe3422384c30f02 0x5dc48585c30b82))))) (q (q (q (q (w 0xa9c15282a310be 0x176c0268387036e 0x2a340b684a3123e 0xaa4478878310f6) (w 0x71415f8894838b 0x3ac27141c58cde 0x247e36a828e8a53 0x2a3607583311641)) (q (w 0x40a54ec5ff1539 0xa3a57fc4c11656 0x1ae2580c16702d6 0x712593c6890b06) (w 0x5dc47341c58d86 0x1ba2562caeb158a 0x2bae3a486e98fbe 0x2bfa596c28105c5))) (q (q (w 0x1a0c3594b2f8946 0x2cce2518a569663 0x39c01880af0291 0x66c29684b70022) (w 0x182c4fc8b03085e 0x191413885f90c22 0x2cc4293864d151e 0x6ec15d82a50546)) (q (w 0x1341c380eb036e 0xffc33785db0bba 0x142c1e783fd0806 0x12ec15481c50cda) (w 0x2b12057c35b0b1e 0x21b408186e70fd2 0x19bc0db82bb10a2 0x66c25184e08337)))) (q (q (q (w 0x176c1dd878b015e 0x258c47940af8552 0x66e33782a51662 0x1aa2201cac911d9) (w 0x207a293c28f0caa 0x25c42604ac59592 0x16542b0886d166b 0xaec20189f9158a)) (q (w 0x17741dd83870336 0x19b428583cf0cde 0x163c25d82a9038a 0x1b5c3d1877f0e5e) (w 0xafc44340af815e 0x225c1528b308337 0x1302201c66f157e 0x2b163c586d70efe))) (q (q (w 0x100c3378ac90335 0x71405783bb0bba 0x141c1ee40af8552 0xaa61c388d3038b) (w 0x2b5a201c4c90cd5 0x1ab411786250666 0x2aa43364ad78d52 0x2aa62ee804d09ae)) (q (w 0x2cde0848b07051d 0x100a59cc05d0211 0xa8c201cb030cc2 0x142c1ee842b08be) (w 0x13426b858f070e 0xda44df878a9677 0x207425082f514ae 0x237447189f91606)))))))) (q (q (q (q (q (q (q (w 0xf3c28383ff12ea 0xeec1c38b3b07ca 0xaec33680af0bb6 0x177433782a51662) (w 0x100a4dfcaa90486 0x141c1ee840388be 0xa8c4df88851122 0x176c2ee804d070e)) (q (w 0x135c337866d015e 0xf4c28388d2937f 0x139c592866a93f3 0xe1c46e850b07b2) (w 0xa8c2ed85dd0b1e 0xaa4476840289cf 0x27e415184e709f6 0x176c2ee804d137e))) (q (q (w 0xafc337866d015e 0x2a344a142a98cde 0x1e2c3f88a5709c6 0x141c33944038ac2) (w 0x6dc361885e89cf 0xecc2e147f18552 0xf742ee8aa6937f 0x2a4c118804d070e)) (q (w 0x2bac08349f9945a 0x2304443806706d2 0x19c50e81ca945b 0x2a3644b88d106d2) (w 0x25da553c067020d 0x1b943a28aa706d2 0x28b454684030dae 0x65c30e86490486)))) (q (q (q (w 0x2c8425880eb0022 0xb5c16986b90cd6 0x117c23381fb060e 0xb941ee841f0856) (w 0x5b410b84fb0a0e 0x9ec57386730532 0x273c3f889f90576 0x1340d183bb070e)) (q (w 0xaa405785db0bba 0x1b343f386928807 0x273e36188e08fe3 0x100e15480af0806) (w 0x27e60bb85ef039d 0x2be15480af139d 0x1a5a4e7c0890171 0x2a361468a2d8caa))) (q (q (w 0x1f9e36687310fce 0x166250ac2431429 0x1b9a554c4e31312 0x41a37bc1210dee) (w 0x9a405c4b039626 0x16644c48a569627 0x1cc44b88a56964b 0x1b9c36b86cd0f16)) (q (w 0x19c40946cd8dca 0x1cc6075814c8daf 0x21823c5c06713f1 0x19aa59dc8510ac2) (w 0x27e259ec4b10506 0x29fe0338acf14fe 0x2cfe06b811101a5 0x4225a0c3510d71))))) (q (q (q (q (w 0x5340a888290d9a 0x24a43268a8f04e2 0x217c44a86b700ce 0x6ec15f82a5054e) (w 0x21ec47888cf0582 0xf641e786c30cde 0xeec233845f08d6 0xaa620182a90bba)) (q (w 0xe1c3368a930389 0x100e55587ae838b 0x1b0e3f687371519 0x13405782a90389) (w 0x7164d4859a815f 0x1b4a154c7f30e19 0x12b427746cd8606 0xb8416f866a8da7))) (q (q (w 0x11fc3d5859a85bf 0x261c3cc47ab8f5a 0x2d024c3c56b083a 0x8e40504a8d8d16) (w 0x2d0e12783689683 0xcaa57dc31315f5 0x7cc1974b45842e 0x13a454b43298652)) (q (w 0x1341c381bb054a 0x19b2197c66f0bba 0xe5453f44e98a12 0x1e06524878094ff) (w 0x2a5e1c68a498986 0x5b41488a1b0395 0x24a417b8a970b86 0x193432282430c16)))) (q (q (q (w 0x234403388e3112e 0x117c53f890d10c2 0xf7447188d10946 0x13fc282850911e6) (w 0x21f433782bf0cda 0x24040db88610f06 0xe1c1dd81a3065e 0x2bc2ee85db009a)) (q (w 0x176e25684d4865f 0x1e1a53fc2fd06d1 0x19642db4a978606 0x1a5a5a4c28f168f) (w 0x2d2e18189631572 0x7425a6c4fb0ce5 0x195c2e74b4f80ce 0xa5a5a9c4e116a3))) (q (q (w 0x8543518663041e 0x2d5e12d837696ab 0x19c25acc0970175 0x16ac2f14b5b8a0a) (w 0x296652c83fa96bb 0x2c62506ca0d0f69 0x13b2586c27b161a 0x13c25afc4b30ada)) (q (w 0x24f25b0c0f7096a 0x1844014ac5958a 0xc640fd4b6380ce 0x15f435a43098612) (w 0x2d9e377810096cb 0x1ef25b4c26706f1 0x142433949c19382 0x2bc6578869696d7)))))) (q (q (q (q (q (w 0x3ac4d64b6d8cf2 0x9f40ce829696df 0x27042e74b7183e6 0x12c02682b09383) (w 0x30c01588b496e7 0x2dd613d8299084a 0x271a5bbca9107ed 0x10525bcc6210c46)) (q (w 0x16ac2f04b7b892e 0x258c4bd84e096fb 0x29ea4bdc4a30782 0x99c12d81fb0612) (w 0x96c57d4a7b9562 0x2da61898b689563 0x1ed25bfcab90d31 0x28342db47b58fbe))) (q (q (w 0x1a6630281730d32 0x16d25c0c7ad0f71 0x99c19e4b8393be 0x1f0a5c2c37306f2) (w 0x122c2d247c38fae 0x2e262bb85a4970f 0x2e2e24585730b49 0xac2154c2a90f79)) (q (w 0x1eda3dec1a301d6 0xb4c5a247b78fae 0xdda3ebc29b0532 0x44c171459f8b3e) (w 0x2e361a282ac968b 0x1a8a369c4f70da5 0x10c2f14b8f8c16 0x2e4e32f86b29723)))) (q (q (q (w 0xa5a5cac33f16ad 0x18a43584b978cce 0x2e6e333829a9733 0xa5cec4970c99) (w 0x1941fd46c98d92 0xddc1a08afa973f 0x1efc2e84ba186f2 0x2e9604b814c9747)) (q (w 0xd3a5d3c0910175 0x7dc195434f86aa 0x2eae0cb829a9753 0xac25d6c23b0559) (w 0x2ebe13d8937046e 0x17425d8c68703f6 0x2c3c14d4bb38b52 0x2ed62ba84ee961f))) (q (q (w 0x19aa5dbcb1707ed 0x1d443a74bb985ae 0x2eee24e80bc8e9f 0x2ef61e085a90ba5) (w 0x24da532cbaf14c9 0x2642394bbf868a 0x2f0e54e86b29783 0x2ca5c0cb810dd9)) (q (w 0xdda5e2c041008a 0x3925e3c15b067a 0xab25e4c00b000a 0x1f7c3e04bcb8092) (w 0x7ec1a08b568f83 0x16fa3efc31b0616 0x7ea5abc60d074a 0xcb25e6c31b0616))))) (q (q (q (q (w 0x2cc2196c1f103ee 0x177a5e7cbcd046a 0x128c5624bd18b56 0x2f4e33c86aa958b) (w 0x1adc35a86311539 0x18a4546898d17ab 0x2e845588b84931b 0x2e8632f85c49563)) (q (w 0x2a740fd83510d69 0x9c10c819c97af 0x2d060228b4097b3 0x18f22ffc5ff0d1d) (w 0xe1c1f1463d8bf6 0xf7e1c383de87c7 0xf722d6c38b0b59 0xe2425c43dd870e))) (q (q (w 0xee61c283b88973 0xeda1dac3850769 0x13f44b443b7870a 0xf861c383e08d1f) (w 0x27f230ec5f90c39 0xadc5df49698bf6 0x18262f8860893fb 0x6aa303c5f10c0d)) (q (w 0x5a40d641ab82d2 0x9e60b58278835b 0xe7a1d0c37d0741 0xdfc1e5439f86fa) (w 0x5fe0b3817e8797 0x1892313c5f30c4d 0x59c0c046258be6 0x60e0b381828303)))) (q (q (q (w 0x2c324e9c0f913a5 0x17a45de4b0d8576 0x2d561908b54977b 0x2de2545c1f51515) (w 0x3404a4b798be6 0x1b1e3638002812b 0xa35fc6bf0005 0x1c640f740038d8a)) (q (w 0x1c6638d81ee8d8b 0x9e20f7c71f03dd 0x1cb413c471b8e56 0x1c7e3b5841c84f3) (w 0x1072395c76d0839 0x1dcc20e472d8ee2 0x10763ba841c8ed7 0x197228ec7970a39))) (q (q (w 0x1fcc28e465d8fb6 0x19763f4865c8a3b 0x1bf2376c7ad0dd9 0x1f8436246fd8ea2) (w 0x1c7e3f0871e8d8b 0x1c6235fc7e30d7d 0x1f8c39547198fc6 0x1bfe3ee86fe8e57)) (q (w 0x1d52383c7dd0e0d 0x1f743ac47518fba 0x1c6e3ee871a8eab 0x7ba001c7d30005) (w 0x1f4c39641ef8fa6 0x1b7e3cf86de8e5b 0x1d6a379c79f0de5 0x1e7c3bd47598f3e))))))) (q (q (q (q (q (q (w 0x1db63cf879c8eb7 0x1daa363c79f0d8d 0x1d0c3a0476b8f3e 0x1c0e3a187028e83) (w 0x1b82385c7430e15 0x109c00846e18e86 0xe261c48010884f 0x421c2c3850021)) (q (w 0xdec00847439162 0xe1e1c3801086f7 0x421c5c38b0021 0x10b400844218842) (w 0x1dc64258010885b 0x423b9c8ab0021 0x227c00847759136 0x1e5e44080108ef7))) (q (q (w 0x423cec8b90021 0x228c008479f917a 0x1f4e45780108f5b 0x423edc8a70021) (w 0x206400847dd90ce 0x3e007842e8023 0x10ba004c009085d 0xaf44e9400d801a)) (q (w 0x1f8657082b2885f 0x2521b5c36b179d 0x5dc5a44095800a 0x9dc13a87388fc7) (w 0xa4414681750fd3 0x125c1d484148fe7 0x3400788b49033 0x1052425c91b0012)))) (q (q (q (w 0xa62433c497075a 0x198c3458b0f0656 0x226e1a782ae9103 0x17c41028439138d) (w 0x21ca44fc5b70b72 0x1b02451c8690782 0x137c27184ab0786 0x22ae0c5829a914f)) (q (w 0xbf440a48af84f6 0x2044d948b185ee 0xd241bb48b9873a 0xdda1b5cbcd06d6) (w 0xdac1b948bd8682 0x274e015829686d7 0x2902570cb7104fa 0x131a5a4c4a7094a))) (q (q (w 0x2efe0848b719656 0x271a574cae907f5 0x12940b9822b059a 0x74c0e8836906ce) (w 0x267436887490982 0x42437386eb0dd2 0x2f6e4ce84c6979f 0x13d25eec0531691)) (q (w 0x27ec1464bdf8ab2 0x1e1a5f0c9d7133a 0x6a439c478795da 0x1a0c35a4739834e) (w 0x2f8e07e893695db 0x2b8613e8ae10531 0x966132825903f5 0x2d12132c55d13e5))))) (q (q (q (q (w 0x1564358427d84fa 0x3d406949f38c3e 0x354088827f096a 0x3c400186e297cb) (w 0x130402d8bdc81e3 0x262c2ca46e38212 0x2f9e2ae826517bb 0xadc5f4c0fd1595)) (q (w 0x15742ca4beb84f6 0x2fbe2c48aec97db 0x13025f8c2b70849 0x1e8c4ce89651286) (w 0x212a5f9c5950f4a 0x2bb42368bf58afe 0x11240474bf79662 0x2fee222884a97f3))) (q (q (w 0x2fde4dc844b17ed 0x212a4a5c3cd1295 0x13bc5fec5870b02 0x12b427c854901fa) (w 0x34007879697ff 0xe541fd4c018012 0x343cf4c0380ce 0x2f2602c9230012)) (q (w 0x2e9a603c08700e6 0xd2c1ba4ba780da 0x302e15b82ae9813 0x8824dec0fb1379) (w 0x17dc34941918322 0x1a5c33d8986981b 0x19f633e8696981f 0x2e9c45a42f185e2)))) (q (q (q (w 0x152c4254ba7980e 0x12b427c894b0a72 0x3d407d88b49297 0x89c11486aa9823) (w 0xe041be84bc9827 0x305e30f864a982b 0x13c260cc27b0539 0x1f243044c1b81fa)) (q (w 0x1c9260ec5f10e3e 0x1dda129c2530d8a 0x1dde24087258e3e 0xa6260fc2050c11) (w 0x13ba610c27b056e 0x2bb2611c4ad09f2 0x17d42db4c2586ae 0xb3c38d871c984f))) (q (q (w 0xdc41898bd4859f 0x303238dc2b7068a 0x16a432e4c0d8be2 0x30a6100869a8cbb) (w 0x30ae301839b0f65 0x302233ec2eb0cf9 0x2bdc3494c2d82ae 0x174a617c6030866)) (q (w 0x8945d94c318076 0x16c0844c338452 0x131c1cd8b48986b 0x173a61bcc150982) (w 0x116622c8c3988ba 0x30c261dc3171841 0x18a43264c318072 0x30fe2d485b4987b)))))) (q (q (q (q (q (w 0x1092620c067039d 0x1202621c2b7062e 0x212622c41b0832 0xad2623c125086e) (w 0x184c19e4c4981fa 0x307c39187cc9897 0x17cc3544c1f8be2 0x1a043564c4d8bee)) (q (w 0x18a435b4c4f8666 0x314e24d864898a3 0x315631483d30bbd 0xd8a62bc5a91861) (w 0x19c1fc4c5985ca 0x166422b86a898b7 0x17c46134c5d8ac6 0x18141008694984f))) (q (q (w 0x3186199836298bf 0x302a57bcaf70d29 0x11dc1fc4c0b84f6 0x3196017838498c7) (w 0x1302633c47f07f5 0x343b940c18182 0x1a4a634c009001e 0x8146144c6b8c0e)) (q (w 0x31b631486b89853 0x742637c6ed0205 0x74a638c6eb0da2 0x31ce08487138e26) (w 0x317263ac6290bc9 0x22446004c778ca2 0x30060298c369123 0x12f428c85b30d25)))) (q (q (q (w 0xe43608b490ede 0x41c0e981d10182 0x305461a8c0d1802 0x1f44312451988aa) (w 0x1204370877c8b67 0x1aaa370c437010a 0x11142aa4c798d02 0x18bc51e4c7b89aa)) (q (w 0x31fe30989b898fb 0x3c1c34c818642 0x10cc21a89409907 0x2f541338374990b) (w 0x181a643c34b02a6 0x1892644c76b0f96 0x18043274c8b8faa 0x323e3438b44991b))) (q (q (w 0x312e1ba8c4b0c9d 0x3182648c6311489 0x92c3904c6185d6 0xcd44e34c93848a) (w 0x178264ac36705f6 0x2f5264bc62d0376 0x1c6e1a2871b04ce 0x3c004800d0f59)) (q (w 0xd0c1b848ed91da 0x1d3c6304c99856e 0x1d144b286ac9937 0x327e0a88ba6993b) (w 0x2034121849b17ca 0x2b0c4664ca1849e 0x1bbc652cca11947 0xd8a653c59b0f5e))))) (q (q (q (q (w 0x209c17e8ca98672 0x19f40f7873d194e 0x1ebc3d2874f129e 0x91448c883f0b36) (w 0x2f1403e4ca78496 0x88203ecbd9017a 0x7ec42580890c2a 0x44c04b809900fa)) (q (w 0x5440a482b5029a 0x261c28a80fd06ae 0x70465088cd08f6 0x23bc459891b1232) (w 0x90c2ac892704f6 0x115423a824f101a 0x308c37188de80fb 0x1fac07e86ef1362))) (q (q (w 0x261c33d86970fde 0x23bc4598919107e 0x324a110c2fd0ab2 0x48c168856b0eda) (w 0x1fbc3a786fd06c6 0x106430184370d36 0x2a7a168c2fd08aa 0x19ec466869700ce)) (q (w 0xbf416889870442 0x329c22a807d104e 0x23bc4598919107e 0x974571407d9212) (w 0x5445d3814904d2 0x3f4030880d0936 0x23bc48d8aab17ca 0xbf441383670662)))) (q (q (q (w 0x1b8e3d7874f06d2 0x1ebc3778ca30ab2 0x19f438c476d8b36 0x12044d887790fd6) (w 0x2f1602d80611802 0xd9c19cc73d0671 0x1b4433e874b03de 0x2f1455581d10fde)) (q (w 0x5241348ae28e97 0x2b8e48d8151174e 0x18a427a86650bbd 0x1845e74bc587a6) (w 0x20fc571880d1803 0x23bc07e88b31232 0x1d2c17d86989957 0x244c2d48cab0446))) (q (q (w 0xd5c15a81a3178a 0x261c33d8be501fa 0x9ec4598919107e 0x1db422a84750ab2) (w 0x2334493894b11be 0x88c38c469991de 0x2f9407e879915c6 0x23bc48c883f0ad6)) (q (w 0xcc422a84750ab2 0xda41b382eb05f6 0x11f4615880d0e8e 0x252c46f86990832) (w 0x2334493876d11de 0x308c4b68c108d33 0x146446f84ad09f2 0x253c3748711185e))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c3a4899d128a 0x1a6441382fd06d2 0x1564477883f119a 0x9a40c845198eda) (w 0x212c0fd80870c2a 0x25c04c8113116a 0x14540a681490122 0x2f9407e835702a2)) (q (w 0x22cc48d8919130e 0x11542ac892711de 0xbf455741918eda 0x11fc4068191104e) (w 0x1db428c806708f6 0x1db203ec90900fa 0x8820c8c8ef194e 0x20fc650882705a2))) (q (q (w 0x88622a88ef1232 0x261c33d8a9f0d2d 0x884466806708f6 0x115417288b31232) (w 0x253c60742218322 0x14641b4847b0e8e 0xb940c884550442 0x2424459891900fa)) (q (w 0x1ebc3a78ca880fb 0x19f412281ef0e7a 0x24642ca87a5129e 0x209a0c8c24b107e) (w 0x23bc0c882fd194a 0x1f42ca87af0dde 0x23bc2c486e28323 0x19c55542218b2a)))) (q (q (q (w 0x64411082d1919a 0x249c03e85950f5e 0x64663089c680fb 0x1ebc3d2874f1856) (w 0x26c43da8a628443 0x180c21986930fd6 0x237c110859b0eee 0x246441f88cd1846)) (q (w 0x642110c6791166 0x2ba43d783910e9e 0x6462ae85630b36 0x146633e898518c1) (w 0x271c033847b0321 0x93c122824b0442 0x14644598919107e 0x6462ae85630ab2))) (q (q (w 0x88234ccc010eed 0xda41b382fb066a 0x1a6423e8c2b0e8e 0x1b8c611859b11be) (w 0x22cc48c883f119a 0x6442ae85630ab2 0x2c7a110c8ef01fa 0x32541b4469980ce)) (q (w 0x1a6423d8aad0e7b 0x3f40c8822100ce 0x246441f85630aba 0x64628c88ef1166) (w 0x4da110c35d1275 0x2440a188b501b6 0x5445fe808b016a 0x233440686e30936))))) (q (q (q (q (w 0x2f94027806700c2 0x259441382211556 0x1ebc3d182e505fa 0x19e40c88595149e) (w 0x224c48488ef00fa 0x50e1ca8bbe80fb 0xaac0c8c65f0d71 0x18a463a8bc50bbe)) (q (w 0x253c53c422187a6 0x30643a382e50dc7 0x324c010801f0e7a 0x123c1d3876b081e) (w 0x6f442588b50862 0x12cc2ef85e30c56 0x3f427a8665096a 0x249c28c85630aba))) (q (q (w 0x246441f85590442 0xe9e1e988931166 0x88649385890441 0x93c327849b1019) (w 0x11145fe45198486 0x203424d8ae3081e 0x6ec0e5804f00c2 0x3f45f282b50346)) (q (w 0x209c28c83670662 0x1a4c17e86010b62 0x253c110867914f2 0x1ebc3d2874f0e2e) (w 0x224c13d83a70b2a 0x23342f5891307a6 0x29f2110c9090bde 0x88403e43a78c3e)))) (q (q (q (w 0x3044277407d91de 0xf5407f84f08443 0x14ac1e68bfa8a33 0x3640698b6109aa) (w 0x88428c88b501ee 0x14ae256896d04f6 0x1a0c640834f0d69 0x1cf64ce84c28b63)) (q (w 0x166a3a5c4ad09e9 0x6a42e9476d9472 0x252e55683628f33 0xccc2a6882705d2) (w 0xeec3b6847b138e 0x246441f84ad09ea 0x19c48485ef1166 0x2eda4c3c24b048a))) (q (q (w 0x13bc27984a10776 0x233446f8513072a 0xcd417c87209473 0x2ab41b383690666) (w 0x1dac2a6882714c7 0x28e44c3869908f6 0x249c2b1855d01fa 0x20fc2c785590b62)) (q (w 0x224c459891b1232 0x24242f7807d124a 0x1a6647788cd00ce 0xd3c5988c9117ed) (w 0x261e492891b1902 0xba451ccc9d06c5 0xad40d181ce94fb 0x100c2cc4a9f8e2e)))))) (q (q (q (q (q (w 0x2aae0338ac68807 0x12f25e2cc4f138d 0x1a645634bf7894a 0x7ea34cc8cd00ce) (w 0x9a412e8ae3069a 0x246c24d8151174e 0x47a571c0fd17ca 0x1ddc05f811f886e)) (q (w 0x1e94081859b01e2 0x1e244ce86ef0dfa 0x20345718827186e 0x20fc02d805300c2) (w 0xf9447788b31232 0x1ddc1cd8bbe95c7 0x2e9e1f288b31232 0x212a5e7c24f179d))) (q (q (w 0x19942ef862b0a9e 0x17ac48983d309ea 0x20fc413853b179e 0x237c07e88b31232) (w 0x1dac531892517fe 0x2c7c5d3824f08fa 0x15745ff88df15c6 0x246441f85590ac6)) (q (w 0x298e49288ef1166 0x3c2295c4f90a55 0x1bbc2608103094e 0x16543d2899d0f5e) (w 0x153c29d884a95c7 0x16c0298ae2974f 0x249c53188b3107e 0x237c449807d130e)))) (q (q (q (w 0x242447786990a56 0x2b8e3778c348a57 0x2b1a5e7c6ed0211 0x249c4848a630a56) (w 0x224c477807d130e 0xcfc5ea407d8d32 0x1a6615481d08a57 0x11fc3758b1107f5)) (q (w 0xcfc5e14987820e 0xfda531c26704b6 0x2fac4774ac78732 0x37c610407d80fa) (w 0xaa40e74bc3862a 0x30060ab8c4a97f7 0xdd2607c601182d 0x300260bc26f02ae))) (q (q (w 0x13b2600c26f0936 0x18ac4254c19879a 0x121c247884a9843 0x135422283b69857) (w 0x15540a880b4876f 0x30be2148099091a 0x1a8a50bca1714f1 0x2f7449d4c4b8d0e)) (q (w 0x324622a8594989f 0x42203ec78300f9 0x2c340ce4b819702 0x179264ac2bb084a) (w 0x2ab41b34c9d8c5a 0x291430986a29943 0x6940e84ca583f6 0x329e33c8a4e834b))))) (q (q (q (q (w 0x1782654c00d18c9 0x32ae31486b10cbe 0x32b6358865f0bbd 0x32ae6558629015e) (w 0x1daa544c2fd1511 0x1dba657c5630aba 0x1792658c5630aba 0x3012503c62b140e)) (q (w 0x1dfa491c923001e 0x1b940844c058fb2 0x26a64d485949967 0x1ae265ac0fd1335) (w 0x11f42cd4cb788d2 0x99c12d81fa9973 0x4c609880e49977 0x320a65ec26f06f1))) (q (q (w 0x1a4a641c3cd07aa 0x26141b44cbf8cee 0xf342c384ec930b 0x16b62fe85ac9983) (w 0x330e20980230815 0x1352662c3b90815 0x267c2604cc781b2 0xa62665c5951993)) (q (w 0x259435549d393a6 0x333e4d38594999b 0x1aa2668c5010cd9 0x1aa24c5c5951316) (w 0x9ec65a4cd38cf2 0x7ec1a886b2996b 0x3356134825d153a 0x2a5266bc0670805)))) (q (q (q (w 0x25c05c4cd98c5e 0xd643594cdb84ba 0xc3414c4cdd8c62 0x2440594cdf81be) (w 0x335666a864c99c3 0x104a671c4d30539 0x18c6334ce58776 0x339e619836698cf)) (q (w 0x16d2674c3bf1871 0xfd2675c3910c06 0x11642cc43f58776 0x180c1cd894088b3) (w 0x166a4a0c94f133a 0x114c2e74c919922 0x116622c8ced88ae 0x2e23e7c7cf0c4d))) (q (q (w 0xda200ec0bb003a 0x6bc15640b9849a 0x5fe104817e99df 0x1742678c39d098d) (w 0x194435c8cf38c3e 0x178267ac6970cee 0xcbe35285df065e 0xf7a67bc2f70d29)) (q (w 0x11fc2cc4cf988d2 0x33f624285a499f7 0x4d40474cff8af6 0x2ec1098025089a) (w 0x119c1f14025816a 0xdae1a2836a826b 0x298a3efc7df1709 0x1045c84a638c52))))))) (q (q (q (q (q (q (w 0x3406306864e9723 0x340e2ca898909bd 0x2f341b886411371 0x293a682cb310c62) (w 0x17740df4d078ca6 0xdca684c04d0476 0xe7a685cb69067e 0x1a6a1cfc6bb0ea6)) (q (w 0x22405e495192a2 0x183c0c985c09a1b 0x177c05785e09a1f 0x344e2d585c09a23) (w 0x2eb268ac5ab0b7d 0x3e43b84bad847a 0x12b42784d1781e6 0x38406c87709a33))) (q (q (w 0x34760de8b5c9a37 0x2f2e13d8bcb1641 0x131a56fc60115bd 0xf042714d1f872a) (w 0x348e02481be9a43 0x3442530ca610b29 0x3bc3644d258b56 0x1dbc20e88a701da)) (q (w 0x138c4cb85ce9a4f 0x34ae28086729a53 0x2a72696cbdb0ec1 0xd3c35b86b5175a) (w 0x2ade55b840e9a5f 0xdc2698c39513c1 0x42c0904d3384b6 0x25344f78b529a6b)))) (q (q (q (w 0x34de11881be96a7 0x24f269cc4970c9d 0xc7c5724d3b8ab2 0x34f606d8baa95cb) (w 0xda269fc0ff1a31 0x350617d8c299852 0x350e27e84970b49 0x19aa6a2c5170981)) (q (w 0x31bc39b4d478b56 0x2dc65b8810298df 0xa326a4c5610b29 0x18c435b4d4b93b2) (w 0x1b6e36d80849a9b 0x18d46a7c3cf0bbd 0x18bc2bc86b69aa3 0x1694232814c9aa7))) (q (q (w 0x355610d819888cb 0x355e0c682c3053d 0x330a6acc3a909a9 0x1ada6adc3d3092e) (w 0x1b826aec62f0b16 0x330c6624d5f814e 0x358618d86a2998b 0x358e1c1837d14bd)) (q (w 0x1eea6b2c68319b9 0x13ec2774d678daa 0xa344c181209ad3 0x35ae16282989307) (w 0xb6e17082db0d69 0x173a170c24f06cd 0x13fc3364d6d8c3e 0x35c60ac85a49adf))))) (q (q (q (q (w 0x13ba07dc0fb1769 0x13ec5dac4ed0096 0x153c1da4d73895a 0x35de2c7850a9aeb) (w 0xcba60ac99d1829 0x18a4692432f8c52 0x35ee03181069af3 0x2ed26bec3030519)) (q (w 0x15dc4de4d7f8cc2 0x312e3058c4a9b03 0x170a6c1c2330c95 0x352c2614d858b56) (w 0x35c62be8d709b0f 0x2e3a6c4c2f70515 0x22c05e4d8b8d06 0x19326c7c4951b1b))) (q (q (w 0x118c3234d91890e 0xea42054d938c9e 0x191a6cac3cd090e 0xf7c2764d978c66) (w 0x2a962598aa49b33 0x13ba6cdc3310569 0x19942df4d9d8966 0x170c6aa85be9b3f)) (q (w 0x171a6d0c6651aab 0x6dc1584da38c1e 0x31f62bc8c7c9b4b 0x6626d3c7070359) (w 0x45c0694da98432 0x183c2e040d3896e 0x36ae1ab82b4822f 0x29526d6c2b90531)))) (q (q (q (w 0x36aa6d7c2b9031a 0x173c0d1861f1496 0xbdc1b14a4b8ba6 0x330c22383b89b63) (w 0x122c66c43b98816 0x3c3bd4cd9883e 0x237646e800d0012 0xc3413ec35104f9)) (q (w 0x9a412e81fb153a 0x270e12a89c29b67 0x1054234804307c5 0x14143364db58816) (w 0x36e633c89549b6f 0x205a6ddc02f0331 0x8b40d54dbd8646 0x2f020d5c5cf0ba6))) (q (q (w 0x19e44c544898912 0x12c406c86ca9783 0x37061a78b309b7f 0x370e015801f03bd) (w 0x1a5a3f4c7e90519 0x1a8a6e2c6790606 0xf2a6e3c65f063a 0x5ac6c44dc988a6)) (q (w 0x265c2714d8982ce 0x293a4cbc3c1177a 0x8446e14dcb85fa 0x373e1a08cee9b9b) (w 0x3286030824f1941 0x2de05d812f016d 0x4be0b381691881 0x20fa455c0e11155)))))) (q (q (q (q (q (w 0xe542dc4c418f06 0x374e1a982b29ba3 0x6ec5be4dd5835e 0x375e1e98b5c96fb) (w 0x4224dac9b509bd 0x18444dc4dd980c2 0x2c8e0c98b229bb7 0x377625684f91ab1)) (q (w 0xb8a6efc6291661 0x111c1da4de1818a 0x1ae433084f49bc7 0x379e1218ade9bcb) (w 0x20d25efc3bb17bd 0x15843544de99b6e 0x2e5457d4deb8cf2 0x27fa5cacd0b16d2))) (q (q (w 0x59c14749ff868a 0x5ac620882f13ae 0x5ae15f883e82cf 0x20f2685c62f1b21) (w 0x36462f6883b1af2 0x141c41c88330bde 0x20ca6f6c66d1b6e 0x37b66f6812f145e)) (q (w 0x7261b481c90211 0x1c3c6f68a791085 0x362436a87ef05ee 0x31044178167107e) (w 0x20fc160882d106a 0x20fc337816b1062 0x5ae14082ac82cf 0x1302418c2c10cdd)))) (q (q (q (w 0x2c046c4c73713da 0x37b6620882f0946 0x37b46f4416782ce 0x2f3e0338bce9bd3) (w 0x1c5409789f91b21 0x31044178169179e 0x133468a4bcf80ce 0x20f46f7c60b1b23)) (q (w 0x4bc4fc85ed1076 0x19c620882f02d2 0x4be2838833105a 0x15840978ccf0e29) (w 0xb044168bcf1086 0x19bc33685071066 0x59c4208ded106a 0x2f32097cde91072))) (q (q (w 0x4bc41f41678c62 0x114c3298a56825f 0xa045a2416998ba 0x14045618832906b) (w 0x1bb4336812f106e 0x2c04418882d0e6e 0x18f2097cc41105e 0x20b6323864f08c6)) (q (w 0xed2417c49d1711 0x4bc41f4833805e 0x20de15d8bca825f 0x360241cc4ad1ad1) (w 0x140c40c483b89fa 0x20f615c88ae9033 0x365241fc26f1859 0x1a0c440484189f2))))) (q (q (q (q (w 0x22062158cd89087 0x300a457c2b71561 0x107c6174ab18bde 0x39c00380e89603) (w 0x217403b880c81cf 0x217403788b480ef 0x2f2e0c28c4281d3 0x4c6002800b0261)) (q (w 0x32a252fc5a914bd 0x5f41474bcf801e 0xe5452c84bc9807 0x14c0e74c2d8946) (w 0x4bc1cf4c2f8352 0x3106134864e873f 0x27641484ca98c26 0xb946b4c4c119b3))) (q (q (w 0x197c2e04d818d46 0x19aa6cac60b171e 0x1d6c3e54de98b5a 0x37b64bb866c8eb7) (w 0x37c62e084451065 0x37ce25580ed09c1 0x359c2dc4df58782 0xd5c35a4d67851e)) (q (w 0x195432d8af09bef 0x37ee1e085ce9bf3 0x241c6344dfd8b52 0x31f4299854318d3) (w 0x380607684de9bff 0x137407683c71481 0x1382520c12f127a 0x12cc27a4e038782)))) (q (q (q (w 0x267456d84bc9c0b 0x3ac4cb4adb929e 0xc4226808c932f 0x8243044e07899a) (w 0x382632b85b90b6a 0x26262c889891279 0x382e1a182bd0565 0x36b2706c9450fc5)) (q (w 0xbec34b4dad84f6 0xfc02184f29c1f 0x384e1e98b5e9c23 0x385633f85650d51) (w 0x271a0a3c159028d 0x385e09785650ace 0x2b5a70cc2750519 0x4bc5bc4ad7825e))) (q (q (w 0x1fce09787f296f3 0x227a39cc12f0e71 0x4bc35d489f825e 0xe09780028d77) (w 0x2d2235fc12f0d7d 0x4bc3644b49825e 0x1b0609786c08d93 0x1c82363c12f0d8d)) (q (w 0x4bc3914721825e 0x1c76097871c8e47 0x1c62362c12f0d89 0x4bc0f74719825e) (w 0x229e09788a683df 0x3c261bc12f186d 0x4bc5e240f1825e 0x271e09789c6978b)))))))) (q (q (q (q (q (q (q (w 0x324a167c12f059d 0x4bc1294c93825e 0x307e0978c1e84a7 0x1fa2693c12f1a4d) (w 0x11d4327412f825e 0x189436087d08fd3 0x24ac52b845b0786 0x1ddc12689c68fa3)) (q (w 0x239c0bb88509c37 0x387e31e86489c3b 0x388610d820f0c91 0x388e03486bb0db1) (w 0x6060c086c70e01 0x1f6a380c5a91a61 0x23ec0078009001a 0x184424786449a63))) (q (q (w 0x389e364841c9c4b 0x38a625a80f709dd 0x154a715c60b0c9d 0xa3a716c6a30d0a) (w 0x59c5984e2f82ee 0x79c01081e082cf 0x2d2c32a86cc9c63 0x2dde5bb85b49697)) (q (w 0x38ce0f881f7064d 0x10920f7c1ef0671 0x156c3b743398572 0x6bc5364e358abe) (w 0xb0415982af14db 0xacc536889a9c6f 0x38e61a786b894db 0x389a046c21f0119)))) (q (q (q (w 0xae4455421f871e 0x197c33382e29157 0x38f60bb81d29c77 0x17ec2f0804d0bbd) (w 0x1d541e54e3f8bfa 0xe3426343cb8ede 0x35cc2568d988eab 0x390e0bb82909c83)) (q (w 0x39161568d23055d 0x9ec6058d230559 0x391e337891a9a47 0x391e72382bf1235) (w 0x322a724c4ff1581 0xeec2944c8b8e46 0xb41da4529856a 0x39360b685c09c97))) (q (q (w 0x393e2e08dbb0b7d 0x39462fe85f903ea 0x344447d849d0c89 0x246c2fe85f90bf6) (w 0x7e472381f504e2 0x23ec688891a9ca7 0xf7247dc5fd0bf6 0x75c33a84ff0a12)) (q (w 0x246c2f08e3f0bbe 0x394c2fe842b0bf6 0x27dc27741d791f6 0x17f6418891a8857) (w 0x19d617382f30e45 0x25344b289431255 0x27de6fc8c0491f7 0x1ce2602c2fd0982))))) (q (q (q (q (w 0x32c271fc27504ee 0x5dc6394cb18d82 0x21dc7288067120e 0x24442f682430576) (w 0x126c465885b03ae 0x9c42fc85fb0c8a 0x19bc0fc8e4703ea 0x1b243ae41d78bfa)) (q (w 0x7e617d89c683eb 0x2d920ebc1d71235 0x19c0e945fd86ae 0x6fc0268d3e8ebb) (w 0x21de39187d490b7 0x216a465c04d07bd 0xaa45d9485b89f6 0x17ec323490794d6))) (q (q (w 0x380a0ebc1d70bf2 0x1b1c38445f9929a 0x195c6fd45fb8356 0x1fdc3c787c11256) (w 0xfca488c5611bd6 0xda248dc5b51522 0x2ae455a4a919352 0x5dc1454ab98d26)) (q (w 0x287650e81d29767 0x11c1ef4e4786d2 0x394e1a183769ca3 0x16d2691c2b71a45) (w 0xa2a0bfc5b902fe 0x18843544e5584ea 0xe545f04e578ac6 0x396e1ca8bf69cb3)))) (q (q (q (w 0xf04254856509b9 0x1b1636287c89cbb 0x324a3e4c7390ba5 0x92c0e94e5f8d8e) (w 0x1c94241417382e6 0xa0c0798b3e8907 0xe742dc47258962 0x11ec2cd4b3f82f2)) (q (w 0x31e61998c789cc3 0x1b1a731c0c101e1 0xfea732c10900b6 0x12ac3604e6780ce) (w 0x3b407786c89cd3 0x39b615e83769cd7 0x39be19a83330e41 0x532736c3431cd9))) (q (q (w 0x128c56d4e719682 0x194632885d09ce7 0x174273ac4350d35 0xed273bc22b045e) (w 0x267459a4e798046 0x3bc0824b358daa 0x15f46124e7b80a6 0x7d60fa8dc89cfb)) (q (w 0x39ac36483c909c1 0x11411c81be9cff 0x5546d58357029a 0x7b413c87d89d03) (w 0xf1c61c41ed8bee 0x15f474042799482 0x7b413c876e9483 0x253425180030d82)))))) (q (q (q (q (q (w 0x125c286400393de 0x1ada0f6c411081e 0x18a42be827986ae 0x3a061ab8dde9873) (w 0x36f2741c6050d29 0x6ec64e4dbd862e 0x74c11281ac993b 0xf40e741ad839e)) (q (w 0x17dc67b888e807b 0xbd41484e858be2 0x82c3044e8782ee 0xc645ea46098522) (w 0xef420e4c87990e 0x3bc0768e6b073e 0x5ec1484e8986fe 0xbec7414e8b85e6))) (q (q (w 0x3a3673e88d09d07 0x389a747c4970815 0x1c72748c397077a 0x199c15a4da79b4e) (w 0x2ec60eb8bb09d27 0xaba74ac1bd0bc5 0x6b274bc1d7067a 0xbcc14847058e0a)) (q (w 0x19fc20e4e9982de 0x5dc30487e28cff 0x1a0416686ac8c13 0x3a763148bd09d37) (w 0x3a7e47a8e7d1219 0xd3a6e0c1d71b81 0x151c411434f83ae 0x151c40d4ea191ea)))) (q (q (q (w 0x182c2e34ea39186 0x39561778e549d4b 0x1822753c6a10b89 0xf0c74846098f9a) (w 0xb4c4e44e91871e 0x3a9410b8bd5147a 0x27260eb8683171e 0x73a01bc0370079)) (q (w 0xdc2708039006a 0xf66128900806f 0x17426d4c0271b51 0x1ce613b82750e72) (w 0xa42143c2870fb1 0x1aca3ecc16f05fe 0x18a42f04ea98c52 0x15c1fb4eab8b56))) (q (q (w 0x197c2df40578786 0x3abe30c81989d5b 0x21c443989731a29 0xcfe0eb833e9d63) (w 0x2520fdc1d703f5 0x75c19e409583ae 0x1f860eb87e0867b 0x2aca532c1d714c9)) (q (w 0x75c2214ab383ae 0x29760eb8a5c8887 0x2bea186c1d70619 0x75c1844afb83ae) (w 0x2a560eb8a948613 0x26325c2c1d71709 0x75c457498d83ae 0x2f1e0eb8bc6915f))))) (q (q (q (q (w 0x29125e6c1d71799 0x75c5eb4a4583ae 0x226e0eb889a97af 0x962004c1d70011) (w 0x75c006425983ae 0x3e0eb800e801b 0x16c2600c1d71801 0x75c65245b183ae)) (q (w 0x14ae0eb852a994b 0x341266fc1d719bd 0x75c65d4d0583ae 0x33560eb8cd49977) (w 0x298a5cac1d71729 0x75c3ef4a6383ae 0xdae0eb836a8fbf 0x320a53dc1d714f5))) (q (q (w 0x75c6974c8383ae 0x270e0eb89c29a5f 0x2f3a6d9c1d71b65 0x75c71b4bcf83ae) (w 0x38e60eb8e389c6f 0x59a0d9c1d70365 0x75c536416783ae 0x29b6219859a83af)) (q (w 0x1f72105c20b0c0d 0x3e41594eb38012 0x3ade007879c9d6b 0x24007800d0fa5) (w 0x3aee1ab82ac9d73 0x2f1a75ec61f0c99 0x2e7275fc26b16d2 0x6bc57d4ec18c62)))) (q (q (q (w 0x3c0068eb29d87 0x3b160c481169d67 0x75a6d1c1891b45 0xd3c5ea4ec786ae) (w 0x24007877097ab 0xdcc19d89c29d93 0x270c45e433b86f2 0xcee19d830b179a)) (q (w 0x35321b9ccdd17ad 0x16a42db437986b2 0xa0409c82e28b6f 0x6aa09cc1d703f6) (w 0x21c01841ab9862 0x22f617b869a83af 0x3ada618c6550515 0x1c8275bc009001a))) (q (q (w 0x204a765c2e705e6 0x30c434b4ecd85fa 0x3b3e3188a449863 0x77a768c5a90b71) (w 0xab41a7818504c6 0xc344e84ed3807e 0x41a4e8c355069e 0x98c0fd4ed580a2)) (q (w 0x44c0fd4ed784ae 0x3b6e0c683389db3 0xa7c76ec1851d2d 0xd4c1a681fa9dbf) (w 0x95412f81389dc3 0x166209cc34506e2 0x162c44842559b92 0x61419c425f8b06))))))) (q (q (q (q (q (q (w 0x3c00680109b93 0x162c69840118012 0x2b2c5b74ee38b06 0x347644acb81d6) (w 0x369613d8da496df 0x2e72764c6670559 0x3ad25cec26b1b6a 0xb8c0fd4ee5836a)) (q (w 0x291477089e49dcf 0xcea775c3211dd3 0x1a1c0fd4eed82b6 0x270c5e34eef8d46) (w 0x87a778c31b0616 0x3e43ed421f872e 0x8bc3124ef381e6 0x3b8439981fa8c4b))) (q (q (w 0x29ee0aa8a7a9deb 0xdd2756c60b1d59 0xc0c5bf4ef79976 0xc346d64b7f8982) (w 0xc347708cee9df3 0x3bee13d8299161e 0x3bf607c80f31169 0x3be277fc83110f1)) (q (w 0x249c4e882ad035e 0x3b0c3cb49d184f6 0x3e477080f3055a 0x373c57d4ec384f6) (w 0x3b841868dc89b9f 0x3bf41598dc986a6 0x35406d88b5036a 0x33246a44ef99df6)))) (q (q (q (w 0x3012780c4a31993 0x2c3c7744c058cf2 0x16a460289250532 0x9ec77e8da51226) (w 0x128c41e8daf1212 0xbf45784c05904e 0x20c4d94af18cf2 0x3b5c6e14ee98736)) (q (w 0x274c522830f035e 0x2bc4492827b1dfa 0x27947734dc38946 0x6140628ee11762) (w 0x3bac4e9833901ca 0x249413d84bb1b86 0x3014251882715e2 0x3b4c1584c059df2))) (q (q (w 0x35406d88b5036a 0x3014493827b13a2 0x266c41e8efc93a3 0x1fb467a483d84f6) (w 0x1dfc4f6855913de 0x291449284c1158a 0x244c4e984a305ca 0xab40d181af036e)) (q (w 0x3ac06180e506ae 0x266c67ac27b0976 0x301449389d1107a 0x3724156483d84f6) (w 0x274613d830d035e 0x3bcc23a85611311 0x1c043ba8b6b081e 0xab40db81d50fa6))))) (q (q (q (q (w 0x3b8463283870ee6 0x5b407584a301f2 0x19ac0d78a9c9313 0x1e7c1c58389055a) (w 0x2c640c280f91dc2 0x36c06a827b13a2 0xaac6e68ee08f3f 0x20f6418883c980b)) (q (w 0x1f5e14c8a450fad 0x370e18a89391df9 0xcf26e4c27b1dbd 0x6d41584dcd830a) (w 0x370c6e480d5116a 0x9ec44983151272 0x61413d8988862b 0x274458c8edb0f3e))) (q (q (w 0x1e5a3cfc0db01aa 0xc340da8b191b9a 0x1e7c5908baf0562 0xc5477d80d501b6) (w 0x249a18ac83d04f6 0x1a5c0d78679171a 0x36b413d82e515f6 0x249426089ed0fda)) (q (w 0x260475f479f9876 0x249c562856111fa 0x224c3cf80eb19ea 0xcf44f2479f8946) (w 0xce249cc31315f6 0x224c3cf89391dba 0x62c761433984f6 0x9ec5738299161e)))) (q (q (q (w 0x22241dd8ab68f3f 0x25343d28b6b09c2 0x25ec3bf899d1106 0xab40db888d0982) (w 0x2c3400f802d180a 0x12ec3cf80c301ca 0x3ac19c827b0946 0x2bec19e8cee8f3f)) (q (w 0x24e613d8d6b161e 0x3924c4c27b1b9d 0x24e40618989161a 0x1e7e19c84bb0f3e) (w 0x1fb434b86791359 0x291444a84c113da 0x7ea49cc4a305ca 0x6142d680c9148e))) (q (q (w 0x2c3458c8edb0f2e 0x2c846d287d71272 0xce415881b5175e 0x61458c47d784f6) (w 0x1e7c3eb89891d2e 0x9ec41e83150672 0x4c36343159dfe 0x1e7e2ac8df68673)) (q (w 0x1f5e16082b910f1 0x2bc44134315862a 0x24e631685e0907b 0x122c4c4c5351095) (w 0x9f24d6c5a50a8a 0xd9213ec1fb153a 0x15ec42549d18492 0x2ade319864a948f)))))) (q (q (q (q (q (w 0x301652286a104ae 0x378a677c5831095 0x33d62e185c1005a 0x340a6b5c4a31995) (w 0x21e26e1c4a30ac2 0x2e0c25e4dc98cde 0x205418e88629707 0x373e3f686929b9b)) (q (w 0x1ae26f1c62f1095 0x2c441fc463b8c76 0x31fe52e8c7e8d73 0x3afe15c80eb1dd5) (w 0x2492602c48b1809 0x15144c44ec38a8e 0x18341d285c69313 0x15bc2bc884a9da7))) (q (q (w 0x33be2c58cee9dbb 0x33d276fc51f0aa5 0xdca5cbcd57172e 0x25f470143738ab2) (w 0xf8a4bec3950946 0x355e208841508be 0x130c4f082870efd 0x63c1d685c6850f)) (q (w 0x3be62b3821e9dcf 0xe1a71bcee11c6d 0x136c2e94efb96e6 0x1b1636286069e07) (w 0x1cca782c4930769 0x2b4c18a473386a2 0x3c261a982b49e0f 0x3c1e4498f071249)))) (q (q (q (w 0x26224dbc9b70981 0x352a4d6c9ad0af6 0x39b26a5c4c10606 0x2b7a785c26b02b6) (w 0x37ac34985910c3e 0x39b256fc6790ac2 0x3a241fc4e6d84d6 0x20428d8101185a)) (q (w 0x18c23f8c670106 0x203418181250242 0x39b40a98157104e 0x2c443c486fd0dde) (w 0x13044ce87a50f0a 0xc5478588fd0946 0x85c2ac8bd48103 0x13c05381e90b26))) (q (q (w 0x3a26247864e814f 0x3b1c0a7821d19de 0x284053810101d6 0x10bc0858371065a) (w 0xc0c0928121057a 0x54c0ab8827101a 0x1bbc142834b1cda 0x249c68587890dfa)) (q (w 0x1e944f687ed15be 0x13043bf8965133a 0x249478588fd0946 0x249404088cd04d6) (w 0x20641883151e0e 0x2861e483c71c4d 0x1652053c01707ed 0x104c4664adf8f4a))))) (q (q (q (q (w 0x13c1dd847507d6 0x1e940848b330b32 0x1dfc4ce86ef129a 0x135c2c7850d0f12) (w 0x150c4254b338976 0xf742f34e278a66 0x18a47128cee8bcf 0x532712c6831732)) (q (w 0x28043228ee108e2 0x25ba736c60b0916 0x36262a388271b12 0xc4452e8ed71b2d) (w 0x312c76b8d928623 0x14ec425860b0622 0x151c04043118a9e 0x27443914d9391fa))) (q (q (w 0x1d347458e191cde 0xbd437386ed13ae 0x42402c8e6a93a3 0x10743b589d10206) (w 0x159c17a84a31dd2 0x34d40a349d18aca 0x3ac3c480990dfa 0x150c57f84c11096)) (q (w 0x15644e8880d0a66 0x209c17a88b30946 0x5245008ee093a3 0x122c37e81210216) (w 0x130442587890af6 0x209c25185330a86 0x2f840318a329a6b 0xd7a763c2f5072a)))) (q (q (q (w 0x3a2c09280a51cde 0x1bbc36a86fd0212 0x22e43c486c70e9e 0x56440682f50982) (w 0x3ac07680ef1a6a 0x249c45cc9d1158a 0x22cc04084a31cfa 0x209c18a82f511fa)) (q (w 0x24e40fd4d359b26 0xad433382811273 0x2ccc2604ee99dc2 0x2cce69a84a30ac2) (w 0x249c612854f19dd 0x357a599c0811666 0x13742c9845307d6 0x3a2c0928559002a))) (q (q (w 0x25343d28c250212 0x249c37786d50dfa 0x3c043c4877f133a 0x2ccc41382f50982) (w 0x34d418a80810946 0x43c36086f09667 0x4240928121002a 0x9d43c486ef0dfa)) (q (w 0x3b40778d890982 0x22cc2518565165e 0x364c413831505ea 0x23f40408e7d124e) (w 0x5c10381808de3 0x1bf40848291024a 0x13043c486ef0daa 0x1bc456280ed01de)))))))))) (q (q (q (q (q (w 0x2ccc45981c10946 0x364c413831505ea 0x158461289268303 0xc4448442078ab2) (w 0x5b422285c68623 0x33bc597c60b0de3 0x249c36a8c250522 0xbd42608f010f12)) (q (w 0x24240c08311104e 0xc5404084a31666 0xc4615e8eec8303 0x23f40c088930102) (w 0x18cc31683e2862b 0x19343058bcd0772 0x2334135864f06e2 0x1e942c9847508fe))) (q (q (w 0x55c40684c1133a 0x135c25d842f0686 0x81c15e833b0946 0xcec3418138885f) (w 0x14342174139857a 0x10be25d84d70b1e 0x2040c08893062a 0xc56285866c8103)) (q (w 0x1b1c3df87090355 0x5f439e80ed01de 0x1c041ca85a912fa 0x2772380c3c10946) (w 0x1302384c177072a 0x11fc5cf473d93b6 0x18bc2c58a3c92fb 0x1ad416c866a93b7)))) (q (q (q (w 0x22440fd851f0a42 0x1a0c4dc8ddb0c32 0x18662d7897285b3 0x3762599c78310c5) (w 0x126c75e4b9f925e 0x30c1584d3584de 0x19644f04d5f837e 0x20ca384c7091b27)) (q (w 0x182c68a85c10a86 0x5dc1ca87089067 0x3af63678e028e13 0x3bb62b38565043d) (w 0x962783c2e50521 0x55c65e83770616 0x1c4c08242598686 0x87e1be821e8e27))) (q (q (w 0x1f8a785c0671d79 0x1e243c286d50f6e 0x3c3e3ec87f29e1b 0x3c4607787890daa) (w 0xafc789c3451a09 0xe6c73586089e2b 0xa4432c8287167e 0x1e1436a87b7051e)) (q (w 0x5dc34884a30f12 0x19dc4b18561158a 0x3c34260428790fe 0xa1c78bcd810c02) (w 0x20c442381770946 0x44449f4287957e 0x31940a88099004a 0x142c20284071b76))))) (q (q (q (q (w 0x19b42e08e2d1122 0x197c68a8d1d088a 0x2c22012c69d0d0a 0x36ec7168219041e) (w 0x17042028407088a 0xf04441866d0b7e 0x37644008025111a 0x13041dd87890dde)) (q (w 0x135c25d869d1592 0x163c14288470946 0x20c4012cb8f0cbe 0xa1e55f82871116) (w 0x297440b8c470b25 0x37643f986dd0446 0x1b5437e87a50d82 0x3b40b781750dde))) (q (q (w 0x36043c4899d01de 0x128c35084c1158a 0x1a7c172856110fe 0x20c44238287080f) (w 0x187c6884287957e 0xc943188dc0927f 0x5dc78b4b0994ba 0x1bc46c04c478d06)) (q (w 0x222c612825f0c2e 0xa1c44b8683188e 0x20c455f88470946 0x185e3c084c0850f) (w 0x311e03386f18946 0xa1c44484e91106 0x2ccc55f8831108e 0x2afc4474287957e)))) (q (q (q (w 0x1792143c2871a3b 0x184c19f4f178c56 0x2d165a281fa9e33 0x1e9461a81f50b25) (w 0x2b243c4899d0dde 0x370c07780ed0982 0xf942b0887f0946 0x135c25d866d0a16)) (q (w 0x20c455f88470b1e 0x3c6e418884683eb 0x101c0124f1d8bd6 0x7d478e888b108e) (w 0x2ccc4188abf050e 0x184c1a74025957e 0x5dc6c081f59bbe 0x1a0c2518831108e))) (q (w 0x71c14844079666 0x1bbc36a88470212 0x218c26087891062 0x18dc16c82e5148a) (w 0x222c2d58d250c6a 0xb6614384a3080e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,37726170792566875208543278356156506557366801580036),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(14,7674638256168252850309),(18,626472920196623859379962814528),(27,846840451219166216171825692679),(30,1139533865926246496),(43,99135754523020228232028167),(56,6789194545579271790725),(59,1117003217700716560),(62,1026920227353051177),(64,9150346227178059522133),(70,1067465272343003277),(74,4422080338314117699579800034803847),(80,2150190460839210870385628521054212),(83,99135754459968184181366789),(87,1121523314164293729),(91,62870636581021727692275848),(92,1441187618913361937),(96,186922681163795),(105,8080475631340185878675),(115,116560313417877),(116,9150490364358582894632),(120,3173137230899041058820),(125,9408852906269715611783),(139,125909249400996),(143,1279066829561765914),(151,6247244621162532862840330510188548),(152,116559038292103),(154,1035950524204638342),(156,1148557006153941161),(161,55531042054152),(163,8302034716959037333646),(179,1148557006153957565),(180,945892588104301574292467490895),(181,104466155503782),(185,89464348029149190027550728),(191,7221260807318735326679160785797124),(192,74959636293042663605313601),(193,10773348927599370608644),(200,1148548762098712766),(205,1121513967375269952),(210,89464347790448513903558663),(213,886453928013460644046087454743),(214,732949363142068955020605325318),(217,1040433780048076967),(226,21542740048),(228,11807177272798499799081),(235,59243416400319521383055493),(246,74961296977444191730172040),(247,4649056922773817245740),(250,140204713025767),(252,20771337592410081520240230993746149422),(253,12483674284),(259,1139547051676917847),(261,1639370194458083389),(271,262470492295739760873408970758),(272,9150584978438899777668),(297,32038895664264827462058000),(298,871608318874778997689204400134),(300,139101174431889),(303,1148540514217754688),(306,1720444883154198590),(316,17114710238),(318,9408686253839297642653),(323,9335173954784692183104),(324,2213848007115603681292),(340,2941225),(355,16711590057),(356,16711688361),(359,32038858743756181790359570),(360,238060912050217),(364,5172640921855209892042828581347392),(365,140202632241307),(367,124258908332187),(368,1441187619047546897),(376,208915598368797),(388,106115557081245),(390,103915996954781),(392,139103321989289),(394,1121519466880598216),(404,1135012671898681500),(406,1135011022027219100),(407,140204444541154),(412,1824030971037630470),(413,1139516820946231456),(414,12953575596),(415,140200686117036),(419,13208364209916567396422),(423,17114325164),(437,1148557006153908384),(441,140204511166559),(444,17114579119),(445,80273342496835),(450,108311694327940),(451,109411205955716),(452,116008275722372),(453,124804368744580),(463,247610980104290664207699984388),(464,11953940565911115702276),(467,7449976913),(474,954875284611965060),(475,68916741670855888258367620),(476,71637267500358471861739718),(485,2150187984958800258232302042628102),(494,963883583378350214),(495,1035941177416278150),(496,1035945575462789254),(497,1035945575865442438),(506,12101960372664677203976),(513,53332622835720),(526,15053020595190753755202),(528,112709740839044),(530,103366442524836),(531,113809252466820),(533,8191327264456402321558),(534,120406322233476),(535,76473708544973498563092565),(545,1135037963283333292),(556,108211847831768195333365839),(562,68010268680582949835636886),(577,262472305868950137102397882384),(580,8781650092015966797969),(604,981902380739747986),(607,186922815889476),(627,136903493492920),(628,16711950537),(652,972895731106521223),(653,1585320401255923739),(654,15237560095721782919194),(659,115463779539564123392483364),(660,103370500236973927715029079),(661,140202632290476),(663,75868175800576053846638739),(719,68010305578567000300912816),(726,15436906723),(728,140204712902837),(729,1783486482179801134),(731,13134568226422474448932),(749,972895731307806868),(755,589329282504815960586917822598),(764,15237474523479968129046),(765,59485062437019034444379781391863300100),(766,17114808545),(767,1144052860663316666),(771,1639370194458083372),(772,8276104624689716095012824806760489),(779,5704925192),(780,1067479017848799284),(782,1135037413527748780),(786,1648378493358686271),(787,1648386740299874350),(797,9408965499558397722799),(798,1144045712428351662),(808,13208422760010325221414),(814,15385134053259932745778),(826,15089914069593136472110),(830,208915598417979),(831,123315119627687931564097602),(839,1013428127551529110),(844,13245230645675735433224),(860,15680200880999730036744),(861,1751936540138848260),(862,27985092690),(863,1769950938648330244),(864,1787965337157812228),(865,235303877443637),(866,32947139744644019507281964),(867,1823994134176776196),(868,1842008532686258180),(869,7748447747163028619411),(870,562996686222671901),(871,23018520584),(872,3481897),(873,1013431976379195542),(874,3547445),(875,756690504204386313),(877,14315015698960621871108),(879,3318029),(880,24483625863555102978187268),(881,229256698241084),(884,3449113),(886,3514649),(887,3547417),(888,5839167496),(889,3318043),(890,1017933926738911410),(891,154485410471962),(893,3514653),(894,3547421),(895,3252517),(896,2109625644956453574011460407173160),(897,3350821),(898,970634455147771775115824529414),(899,3252519),(900,31435797935134301074399273),(901,3350823),(904,3449129),(905,3837138962656104988680),(907,3547433),(908,1769972931565568044),(909,140202632290485),(910,1783483730447679532),(911,14352044320389790793794),(912,1819512527466643500),(913,1842030525603495980),(914,14295474323),(917,14499618272979467206722),(918,14794766178158820032578),(920,999903581619470359),(921,9408839379524223475862),(924,3991983132392807325053001755908692344842821636),(926,382851051860410404),(928,3350847),(929,80273342496875),(933,999917329072046230),(935,3547457),(936,3252549),(938,22818627669),(940,3318087),(941,2990417),(942,10920940906132697063460),(945,3449161),(946,216195324652584968),(947,3514697),(949,14942340130748496445506),(950,3837359660480806305800),(951,14610298737421724516418),(952,756685010740740136),(953,1026900988382969956),(954,900800198816596040),(955,262470492148165809933201719312),(957,954843394345042004),(960,2793480),(961,2039989),(963,68725181481013),(965,10920927395334150496294),(967,3449175),(969,3514711),(971,864771401797632064),(972,108202698242201285109817351),(974,1134987379439861884),(975,17114808415),(981,235851754315793),(982,963850593599782998),(985,15385071003414905397316),(986,3449189),(987,3481957),(990,101167015452695),(992,3449191),(993,3481959),(996,3991977687542609296293890848450006720660520964),(999,1765480330611507246),(1000,3813600310836138461948333715317828014259191812),(1001,1035908187637710950),(1003,12416524340),(1004,1387137825308483613),(1005,1008886589873487968),(1006,810728206269186100),(1007,139101174431904),(1008,1040435979876663446),(1009,107605761626497342771732521),(1011,229256563490869),(1012,15839133777),(1016,229256563998828),(1017,6247244621162532862840330510475270),(1036,1031448024021803144),(1046,1144044063160664238),(1047,1013428677843878033),(1048,2039977),(1049,76473081517835923696025800),(1050,1126004373065261213),(1051,136901949825159),(1052,1121518367436087446),(1053,123709488177287),(1054,74959156772283884069601345),(1055,140200686092433),(1056,1031442526463713481),(1057,77078282130749907755303060),(1061,136354073264332),(1069,75264118741675602070536359),(1075,8449622214435878797445),(1083,1652879341253935148),(1088,1148556458747240655),(1096,981897982156210240),(1101,1148519071996018838),(1103,484579372508127609298420768501293839138852),(1105,8486403092793753395252),(1107,983027757818548728225922727940),(1109,959366238378991749),(1111,12953493664),(1112,810733703222796349),(1114,136349240836228),(1116,12706374316379608298946459654065393809451775954252817876033565),(1118,1711436585125814325),(1125,1035941177416278183),(1134,981901280825409620),(1142,981902380337037398),(1149,124826276812127629019258942),(1155,272378244514577812723161440294),(1160,314474552969101674194794111049),(1165,267426484283635819374929559620),(1167,238047824592932),(1169,1144034165945630846),(1173,12618036868861838114889),(1174,12618036870511105556559),(1175,2892057),(1176,18858385502),(1177,6510329878),(1178,828761848849604741),(1179,104465954152598),(1180,1040455771220181158),(1181,1720444885033271358),(1182,1540282755446382614),(1183,1121523315975774305),(1184,1878069770868924493),(1185,1720444882952806462),(1186,3416421),(1187,1265563178176659478),(1188,423386198426435592),(1189,35738289143816),(1190,3383639),(1191,3416445),(1192,563009333559427132),(1193,4612235516962065334352),(1194,563017030879158366),(1195,4612235513113774637133),(1196,130857387319462),(1197,140203706269907),(1198,1265559329550417942),(1199,1265563178176757782),(1200,1540282755446104086),(1201,22817726549),(1202,3383679),(1203,6936791011218812985484),(1204,1144045712428294318),(1205,7969952822025367224453),(1206,7969952822025367494789),(1207,1387144422915194909),(1208,1387154319325175837),(1209,1067452076055625780),(1210,977380080823631924),(1211,977386677893398592),(1212,2892061),(1213,463918596079820822),(1214,99135754568056224505733137),(1215,423386199433461828),(1216,136350247157824),(1217,270245118056046618),(1218,209461327659056),(1219,31435650307130815865298952),(1220,136354543026333),(1221,572024230268117086),(1222,140203236507820),(1223,15034155104),(1224,3449141),(1225,140204511576257),(1226,140204511518913),(1227,45640750174646680762785830),(1228,140200081932438),(1229,140200082030742),(1230,3416405),(1231,2892117),(1232,3579091736499086557252),(1233,139103590695108),(1234,1139536614974464201),(1235,3514721),(1236,21542740062),(1237,292768064666509362),(1238,1117016417142833309),(1239,8523368657784919367830),(1240,3449173),(1241,3136315825087490269196),(1242,115465033918161135642271766),(1243,436900846606368848),(1244,140204713017532),(1245,140200082055318),(1246,999917878962102407),(1247,1031448573777313925),(1248,14056914437307206746182),(1249,106115355779241),(1250,139104060145843),(1251,262470492037476332793191841836),(1252,1148557008570138820),(1253,140203773083820),(1254,959370087072440467),(1255,62870636653085369849487502),(1256,2821381865109811150177762854482869572055081013),(1257,846777897163571333),(1258,13134550210372348305444),(1259,3416373),(1260,2793781),(1261,17114833103),(1262,3136315825087020679204),(1263,2924885),(1264,31435797993682746101760036),(1265,53332018856004),(1266,855785096015585430),(1267,3137857),(1268,210560839303216),(1269,169878909059120),(1270,3514709),(1271,3383655),(1272,2941285),(1273,140204510666847),(1274,139104194699472),(1275,103065538357658600845492284),(1276,89464237222577360865640456),(1277,186922681532467),(1278,140200686035094),(1279,1148524020200972448),(1280,139102180974761),(1281,115465033918152339079282710),(1282,869295894495019144),(1283,1040445324516835400),(1284,3121461),(1285,563017027187785757),(1286,3121509),(1287,169882936098876),(1288,563017027657572388),(1289,124259512500402),(1290,130855843242033),(1291,572025876515373116),(1292,139654687866932),(1293,2531625),(1294,11843278096073809494024),(1295,9371954918370892693659),(1296,1031448573777617060),(1297,1017933926403367090),(1298,10921269651312637935624),(1299,972894631259349128),(1300,4612235486722340978717),(1301,16711876789),(1302,208915598377011),(1303,16711852233),(1304,169330361204789),(1305,3407880),(1306,1724930340168548422),(1307,3837359660480806305860),(1308,4686022485558174400572),(1309,31435650401713008532832264),(1310,140204713033950),(1311,130855843782823),(1312,77077507516114300250071190),(1313,208923115102330),(1314,139100905971886),(1315,1117016417613070540),(1316,46734747664392),(1317,7261734054629726982670368962789446),(1318,229256563998780),(1319,563017030140936252),(1320,563017030140821564),(1321,13134635782615975370788),(1322,101167217803412),(1323,12618144956902162448454),(1324,12581147876616525348872),(1325,1139536614974398660),(1326,139100905914525),(1327,107598235332395619655786537),(1328,572024229395677246),(1329,140203236270257),(1330,101167217688724),(1331,137454121795771),(1332,3121495),(1333,89464348029142593159110694),(1334,193520556679237),(1335,27649646686),(1336,23019135070),(1337,436900846740586566),(1338,1139534965237235890),(1339,15973613677),(1340,208915733127228),(1341,123708011643037),(1342,38387896201692564689477661),(1343,1441220604597764125),(1344,1860038328989663302),(1345,194068164886588),(1346,436900845264027708),(1347,125909249663172),(1348,563017027993190429),(1349,1071976571437711533),(1350,140203706269883),(1351,15973613741),(1352,436900845264011312),(1353,16711868629),(1354,1135037963283595468),(1355,563017029335293981),(1356,1445724208050831420),(1357,12545173125541533229092),(1358,140204578291884),(1359,1072113504565287500310502473736),(1360,4612235516959917514800),(1361,22817710131),(1362,120411020517526),(1363,153936527171606),(1364,3579091736498750930966),(1365,53332622778409),(1366,2629640),(1367,35738154827784),(1368,12101519022650443767849),(1369,106115221553309),(1370,1531279404348096585),(1371,1062963875161702575),(1372,37783433354955437638303817),(1373,8449626689443103457365),(1374,1711554783766814780),(1375,2040001),(1376,16711876801),(1377,18791079977),(1378,51682885672982),(1379,99135754586070623149162501),(1380,572010484829167686),(1381,828760196427284503),(1382,869298094524981415),(1383,12101519016052702871593),(1384,8412616116498780954676),(1385,68725181521973),(1386,27917885481),(1387,7748194942241065255946334895611948),(1388,2293911),(1389,15385147574503101579341),(1390,175933739245630),(1391,27918082142),(1392,8412562077158187901096),(1393,29058473989),(1394,1031425481885720733),(1395,136901345706132),(1396,3837359660480806289416),(1397,2629913),(1398,140204712902846),(1399,7084360464604760547368),(1400,4686035991410395062301),(1401,563017030879060050),(1402,226507784814677),(1403,940942028867007175288410374204),(1404,12101532526851584983081),(1405,106115557138606),(1406,1878069769795043388),(1407,5704925206),(1408,9298167933275330412680),(1409,22078996488),(1410,139103590695076),(1411,2531609),(1412,140204712632477),(1413,2924841),(1414,136901815607429),(1415,828761849185280148),(1416,3481929),(1417,7674624745369370738828),(1418,71333560125763489279221905),(1419,180875367694404),(1420,136901815607460),(1421,92368641007625),(1422,18858385488),(1423,6510215176),(1424,136901949825174),(1425,1139536614974202029),(1426,38386973864500975182151750),(1427,140203706245310),(1428,1720444882952634419),(1429,2793753),(1430,1126004373065261210),(1431,139103590522917),(1432,140204713033918),(1434,15976758415610691887133),(1435,29140413874184),(1436,18791079941),(1437,9371909852130196578344),(1438,137454121820307),(1439,107598235323386772274356229),(1440,113260906021007),(1441,1441187618913329169),(1442,75564874335436931207626909),(1443,13134568226422339821604),(1444,262468981064678267941168398340),(1445,562997787881807901),(1446,136903627808952),(1447,10920940906132697063462),(1448,13208364209916567248966),(1449,124825649627337670324174870),(1450,1139511872942645421),(1451,125909249663177),(1452,7674638264415596716168),(1453,136904298897592),(1454,127008962560166),(1455,1013430327178879174),(1456,118761685827731),(1457,109960826789897),(1458,140204511600830),(1459,29058318344),(1460,869295895300382880),(1461,136904298799288),(1462,572025877857714236),(1463,981897982156013608),(1464,5704810518),(1465,109413756452999),(1466,9150431838457100951686),(1467,267426484283635815526437519368),(1468,314470321470415540720478142508),(1469,1013428676904648840),(1470,130857387729071),(1471,37783433354946641343717405),(1472,2924552),(1473,32644834507279763442909252),(1474,106115490054304),(1475,1013431976446255264),(1476,1013428677844271264),(1477,1013428677844263072),(1478,1148524020201046182),(1479,139105000005820),(1480,127008760733831),(1481,140203706310846),(1482,1148524020201070752),(1483,4645196746266301799042285558898852),(1484,140204511650014),(1485,1022418282630906004),(1486,4665511347147453021144332090482857),(1487,23689764881),(1488,1130533264211607716),(1489,15348186522466875359270),(1490,8191210148874247389329),(1491,139104865599645),(1492,9298023808193663434908),(1493,8449437547608159715461),(1494,131403989008559),(1495,101167217893526),(1496,9335183005970720981142),(1497,11363649245956354228265),(1498,999917878962176135),(1499,31435207625808195483107336),(1500,1017928977191755954),(1501,8301827554674377588872),(1502,13208332683068834390054),(1503,5704810504),(1504,572025879535558750),(1505,117110941851805),(1506,519972560299795235629690440237428496515116),(1507,1013416031379914924),(1508,116558702747783),(1509,1139516820744937641),(1510,139101174472878),(1511,981897982156251301),(1512,130857387729094),(1513,1720444885033402430),(1514,17114579116),(1515,140202632134828),(1516,125355601207437),(1517,27985092676),(1518,25703489630),(1519,968389378672681031),(1520,1878047778421571637),(1521,118210252177589),(1522,118209647976595),(1523,69825498669118),(1524,118210453504178),(1525,14429986997),(1526,193522570109019),(1527,140204712845502),(1528,106115490029732),(1529,572010485298929726),(1530,9408956492909435797708),(1531,186923084324932),(1532,887303695062114436),(1533,13245230641827243393032),(1534,136354408882380),(1535,1139547059596730569),(1536,1139521219596877969),(1537,1387164214124494853),(1538,9335065925025330012329),(1539,62871559003799854209179781),(1540,1148524020469465248),(1541,106115624247446),(1542,25502392427),(1543,114361021358189),(1544,136353871487108),(1545,1720444884831576111),(1546,27985092675),(1547,106115624304785),(1548,8191327264458147487945),(1549,118761685926086),(1550,37480722203628425615786028),(1551,37480722140567033904218156),(1552,1117024114731335884),(1553,999917329072070806),(1554,17114833118),(1555,1603340298196131876),(1556,14020966716623857090605),(1557,136354073288905),(1558,31435797944143150066507784),(1559,10920940922624901677063),(1560,14020912673427993042980),(1561,13208337187768912715823),(1562,18790817797),(1563,102762605831897403118108676),(1564,17114652897),(1565,139101174407316),(1566,140203236393136),(1567,13134568226422474448964),(1568,129756332138641),(1569,139101174407332),(1570,1513259508011958288),(1571,47834460659753),(1572,118210252128422),(1573,139103590383803),(1574,210015244607582),(1575,572025878663118910),(1576,140203236507838),(1577,1071986467176579217),(1578,1148544913740849353),(1579,13208337187768912502791),(1580,175934544551998),(1581,12101532530700077023273),(1582,14094897809210108289103),(1583,14020088513049668231213),(1584,1441221708136063035),(1585,99135754568059523376398344),(1586,108312969494662),(1587,12101532540045925842961),(1588,1026940575633997924),(1589,114861382656092462492778540),(1590,1148555359436914878),(1591,2531350),(1592,10367538570177045381128),(1593,468400752277356552),(1594,140203236311206),(1595,14094897809208564785231),(1596,1720444884026400827),(1597,623989487689483388551901184148),(1598,140204712927439),(1599,1148557004878749853),(1600,140204712566957),(1601,8043748802220925706372),(1602,14021056788617746849869),(1603,1148539963723727005),(1604,269902968788186869195566759980),(1605,33551602663459632861003820),(1606,13960085613),(1607,9334908288592877338781),(1608,23623114831),(1609,14905446628855839596585),(1610,9187505472788638302376),(1611,15503999151),(1612,106115490029744),(1613,1950128466028929083),(1614,15503769775),(1615,74961075566961964667256977),(1616,35738288988177),(1617,153948272525353),(1618,1139548157161939118),(1619,572025878663118908),(1620,139102180974737),(1621,1148554809681100897),(1622,1148548762367148230),(1623,122408425186410819356295234),(1624,2576128492272046993798198600974340),(1625,3375112),(1626,140202162454709),(1627,9408965499558397796542),(1628,193520556679185),(1629,12953534641),(1630,869298094524858513),(1631,208924054626412),(1632,972895731106570441),(1633,972891882211819653),(1634,68916741666351189388239046),(1635,7969952822025031950483),(1636,572010484829167698),(1637,53332622876754),(1638,1860056473280561214),(1639,28790497374),(1640,16711868617),(1641,1720444885033402462),(1642,140203706155153),(1643,436900846270750761),(1644,187470759501860),(1645,936844940499099788),(1646,17114808495),(1647,7859141737249454276765),(1648,6493974569610130817159),(1649,7859200287893102149796),(1650,972891882211311687),(1651,886461786031288140784655122479),(1652,108202698242201286787850313),(1653,107599010100150317097787465),(1654,13208337187768711651407),(1655,140204377366732),(1656,186923755413509),(1657,13208945174268498165798),(1658,8449626715836416032917),(1659,14020088513050138124341),(1660,1076486768202145926),(1661,1585320401457192977),(1662,8302034751047723458720),(1663,1013428677307343008),(1664,125908041703600),(1665,436900846740586518),(1666,1148557006153957560),(1667,563003286044172348),(1668,131404995559591),(1669,140201625723056),(1670,62870636653085369849487496),(1671,125909249466541),(1672,1121527164602957921),(1673,129757876101284),(1674,129757876101316),(1675,92369111253032),(1676,972895731307823254),(1677,7859128219301800099880),(1678,16710983744),(1679,186923755413577),(1680,12618036868861838041110),(1681,8486371573100229017768),(1682,1121527164602982497),(1683,56826646987983072070380302455825514500),(1684,272378244514564324466885181462),(1685,136903627710648),(1686,22079512644),(1687,1148539963119648940),(1688,1008926177124515936),(1689,869299194305118383),(1690,110513871790191),(1691,1035925232349929606),(1692,129757473218736),(1693,1540353673946374166),(1694,8449437547608159789189),(1695,972895731307823239),(1696,1711543788650373165),(1697,1013431976379097248),(1698,186923352809557),(1699,1126026915805282482),(1700,193522570109015),(1701,4612068869479248314397),(1702,140202632265903),(1703,1071983720075485385),(1704,1148544913740783817),(1705,140202833731774),(1706,8449626707038980866180),(1707,69521204585161854402232454),(1708,8449581680390569533588),(1709,8523409190731657060485),(1710,17114456254),(1711,569508035226801808340373627014),(1712,1139548160517480621),(1713,13134550210372281212969),(1714,17114833071),(1715,31435797993673398306619428),(1716,382851052330197028),(1717,53332622893141),(1718,13208945174268498165830),(1719,16711950551),(1720,1148541614534819985),(1721,1121518367436087431),(1722,9335007374382420172932),(1723,977398781112287329),(1724,1148554809681158241),(1725,153936527015953),(1726,1387177408264028189),(1727,1130525566757953671),(1728,76473782525558396882952228),(1729,1071986467646464175),(1730,127008962543780),(1731,3136315825087490465842),(1732,626472621580636210329752608818),(1733,140204712960188),(1734,62871706577752443885592712),(1735,7563957791726800871560),(1736,1062976521022152917),(1737,31435797935134300738838564),(1738,139103590383780),(1739,129756265054383),(1740,569519521424225367597751271558),(1741,97867676172351),(1742,999919528296767638),(1743,129757741736132),(1744,8449559153044570308740),(1745,125907236135081),(1746,1040432681140428950),(1747,32040297616812779986280454),(1748,98967322140813),(1749,140199679279254),(1750,103366241099924),(1751,125906229469332),(1752,1441220604597878837),(1753,1148517422661345425),(1754,72241804197143180798927044),(1755,16711950549),(1756,572025879401341022),(1757,887308094182588581),(1758,1139514621720789020),(1759,959366236768223379),(1760,140204713033900),(1761,572010484829167638),(1762,1711437685778194461),(1763,1139540463332106397),(1764,12349505588),(1765,4612235510914549817373),(1766,9334903780586948034588),(1767,235303877951596),(1768,107598235323386772274618404),(1769,101166815166614),(1770,101166815191190),(1771,1040457422434017446),(1772,18790817809),(1773,140204712763580),(1774,1031442526463664276),(1775,140204712976574),(1776,75564874335441879278198931),(1777,1148554260462125260),(1778,77077802650529023699435670),(1779,130849199235121),(1780,1126026365982359730),(1781,14093884498193632993367),(1782,1121501865969254464),(1783,1139537714687451349),(1784,8707894651364618862789),(1785,188022327394323),(1786,1540287703248609299),(1787,17114808542),(1788,68725181481011),(1789,108202919607636519910301769),(1790,108202919607636520111628361),(1791,1148557008503054436),(1792,1540282755446358035),(1793,12618036865013211799574),(1794,999919528229519510),(1795,4401810298439009532121807196323973),(1796,901327947572963502295234478148),(1797,106114214838422),(1798,126041880375620437686001705),(1799,1711436586065338413),(1800,999917878961578119),(1801,8523409192380991725769),(1802,1720444884026613847),(1803,2576128491667288936085707345477676),(1804,169328817692725),(1805,144294679032498808326202026140991415001134),(1806,8412679160296561352741),(1807,76775497444674020832575662),(1808,130855843766437),(1809,178283314408939000453610389508),(1810,1148557009845280969),(1811,139104865755342),(1812,122060287959187),(1813,139103590547632),(1814,76473265962750964663812252),(1815,1387164214124494889),(1816,828759099802173573),(1817,864795044384989340),(1818,119687567288493311217205314),(1819,136900741767318),(1820,1148555359906676908),(1821,1022421581635739802),(1822,89464348029142593159110664),(1823,2150190453584401461496005454520324),(1824,616563660990074482535658275016),(1825,1387164214594281513),(1826,8486358059002610696360),(1827,31434469656952309457125384),(1828,136904298913985),(1829,954875284611965077),(1830,129757741858853),(1831,8707894651362471149736),(1832,1035941177416278159),(1833,106115221553312),(1834,1387177408666705956),(1835,14093884496543895789647),(1836,15385039467770274086965),(1837,1531279404750774345),(1838,12618144960200965808201),(1839,2150098845719447346883892655210500),(1840,193520556679241),(1841,102761867890066411646664708),(1842,14943123743887035875334),(1843,12101532530700077006889),(1844,14647106653327127003140),(1845,1842020080779714564),(1846,626466879183610102716579446934),(1847,14905541226988472623148),(1848,67102983902946036691419280),(1849,15385147574503235821645),(1850,1711436583313973308),(1851,13208337187768711503919),(1852,954875284611965065),(1853,153937466695687),(1854,17114833121),(1855,1012738319093439253098075930628),(1856,17114833127),(1857,14020088513049668362285),(1858,1711473419906539573),(1859,11363649248705133223965),(1860,129756131041456),(1861,1387164214929825837),(1862,1139534414205665352),(1863,1013428676904665284),(1864,2150158273491421285300415744196626),(1865,124807321796758),(1866,127008761233543),(1867,869295895099048086),(1868,1387144422915153961),(1869,1720444882952626235),(1870,140203236565190),(1871,1139536058506838112),(1872,1139536056761974812),(1873,1139520663330553884),(1874,139103590449316),(1875,9335083949869669785764),(1876,140204511649982),(1877,140203236565158),(1878,139105067114692),(1879,76473302878739515617616004),(1880,7231934393003637768244),(1881,981897982156111924),(1882,104465954029703),(1883,1135026966690889852),(1884,1035947774888738918),(1885,140200082030758),(1886,3800421137436624732168),(1887,1139514621721649175),(1888,1148541613527924911),(1889,136354542624892),(1890,125909249401001),(1891,30528513220560427768061969),(1892,124807321944230),(1893,14905446628856040955950),(1894,6198808639032118452264),(1895,1148557009240957109),(1896,13134550211474074664996),(1897,125907840344228),(1898,153933104422919),(1899,12483698857),(1900,95669055627419),(1901,125906699329705),(1902,1148554259522642124),(1903,1008928926306238620),(1904,1564844),(1905,1148541065248735328),(1906,104465954054279),(1907,1062975419631083653),(1908,127005137092758),(1909,9334903782793823985814),(1910,21103644603738431296487039146972561414),(1911,1139540460714705068),(1912,9335065917328748642473),(1913,123155436830816),(1914,8191138089630942077078),(1915,869299194305134752),(1916,172881056593832657425963186654783232688134),(1917,896317492863058052),(1918,16644235396),(1919,12080980020),(1920,69825498636373),(1921,886396504000112941366606348311),(1922,8301989711202689261700),(1923,169337474687012),(1924,97868280283286),(1925,3800421137436624887830),(1926,12581165904211053289513),(1927,6247244621162532862840330309050374),(1928,56660493471171542485117528483832242199),(1929,140204712665272),(1930,140204713124033),(1931,127007486165158),(1932,1148557009106772159),(1933,136902083084328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x360426081c70f01 0x222c3c1860b10c6 0x223441888470bd6 0x9444b868305b2) (w 0x9614384a3157e 0x3c6a16ccb070209 0x20ca203c8830bde 0x101c44584bb0b56)) (q (w 0x9433688890a12 0x3c6a203cabf050e 0x220c203888d0bda 0x19b455f88890a12) (w 0x9668e8287004a 0x32ec143c62b0c99 0x1a14343884b1856 0x18de3158644880f))) (q (q (w 0x3582419c09b03f5 0x17041d28dbb080e 0x101e2d5860b0b7e 0x16fa599c51f1095) (w 0x16ac3058d619be2 0x16fc75785c29e3b 0x377c78c86469d5f 0x242278cca630c52)) (q (w 0x65c2e14f1f8bde 0xa0c1564f21875a 0x121c3274f23867a 0x1a1465d83a5179e) (w 0x79a792c5c10b7e 0x197c7924f279386 0x3c963058b8f1896 0x193a794c5eb1212)))) (q (q (q (w 0x38b63058e2d0882 0x2034795c06118e5 0x1b9a796c24304de 0x18430b4f2f8d7a) (w 0x128c1378617901a 0x128c0ab86169e63 0x3cc41a183748c2f 0xcea798c0250c2e)) (q (w 0x9415e842f1302 0x94798833b90ba 0x6745aa8c989e63 0xcf41564f339886) (w 0x9ec0db8bcb1e6b 0x5dc6b44f378586 0x3cee25189091e73 0x233479d81c1080d))) (q (q (w 0xc5c43c82e51226 0x3a2203c0251e62 0xaf47938e311e46 0x101c42e81b31386) (w 0x2334798831b0616 0x2d120d9c0251226 0x242218dc2b50376 0x32ec7968c4b02ee)) (q (w 0x185c1a1837510f2 0x947948407804a 0x376441f880c968b 0x20fe25186bd0dce) (w 0x274c0e08f251e65 0x2d165a282b704f6 0x9ac1b88bcb0679 0x2d1419d4bcb8586))))) (q (q (q (q (w 0x6cc01288cd004a 0x2bfc78884c08367 0x5d46b44b458946 0x3ce26b4c4a30d7e) (w 0x125c7154f118946 0x3c8e0bb8d809c57 0x2f345a2c2231689 0xc5c18e882710f2)) (q (w 0x6cc48c88b305ca 0x10bc47e4f27804a 0x217401282bd1de2 0x6ce01281b31e4e) (w 0x3c004800d0ee9 0x3bc65838290885f 0x3c3a384c5ef0e11 0xb945e686d50446))) (q (q (w 0x3bc26e84070f2a 0x2b2447e89ad104e 0x244c1e08ebd0bda 0x128c38489091e3a) (w 0x185c03389191166 0x6cc1f2850f10f2 0x3bb401284d70976 0x17b45db80ef01da)) (q (w 0x3c7448983c11d7a 0x22cc48c83e50976 0x21e4384890900ce 0x101e01284a30366) (w 0xcea232c57b08c9 0x32ea19dc025080e 0xcf41b884079896 0x310c15b83170326)))) (q (q (q (w 0x9ec4e98f330c2f 0xc5c0e089ad856e 0x6345cb4bb78676 0x3cdc48942c38586) (w 0x20416189090bd2 0xf9425d8bb710ba 0x246419d83170366 0x2d144134081804a)) (q (w 0x20fc172831d179a 0x6ce43c88b31232 0x4e40b3c34502cd 0x2dd209cc1b310ba) (w 0x30ec4fe836b0262 0x249c09c8317056e 0x20604080250976 0x3ba2098c3cf1e2d))) (q (q (w 0x9b4327413981d6 0x9444941b388ea 0xe9452d40258102 0xa1e24382868103) (w 0x26e2161c24f1439 0x389449341f583ea 0x344431681fa8677 0xdae309865f0d0e)) (q (w 0x20fe688861f1315 0xc6c69882a70261 0x9cc17a88210a76 0x1e2436a828f0522) (w 0x3b84308869d0982 0x121c31b41318c26 0xbd4410854f1a62 0x13043c486d50522)))))) (q (q (q (q (q (w 0x5dc09886a30d0a 0x19bc2748f0110de 0x2bfa098c0250946 0x3b843f0863781d6) (w 0x14cc610469d8c26 0x125c34e86450a86 0x4c41658f0111fa 0x4c6012835b0946)) (q (w 0x1a76314862b1245 0x370218dcee10635 0xc6c41589238c52 0xa3c148827305ea) (w 0x2bfc3c480eb0daa 0x9425181770982 0x296e491887c943b 0xdae309836b143a))) (q (q (w 0x1bbc6548dd91021 0x1a743c481fb091e 0x1a1c68884c10c5a 0x26e4351865f0d0a) (w 0x24021b5c4a306d6 0xcec274836b03ea 0xbd466c41318262 0x163c19dcea30982)) (q (w 0x128c26b84bb0a16 0x7ea1b5c869004a 0x5dc1b54a1d86a2 0x2334434836b8cda) (w 0x7d448641318262 0x242427488f51e02 0x2bc20741318262 0x248c408849b1dd2)))) (q (q (q (w 0x130c02780eb071a 0x27b46ec81090206 0x5dc14887370dda 0x3c8a0faca5b0946) (w 0x18a434e887d0d0a 0x8443278647091e 0x248c480469d8c26 0xb94251869d03ea)) (q (w 0x97432641f589d2 0x3c0479c886e8d3b 0x13a417284a303ea 0xa941ff8c7483eb) (w 0x377c6e083ff951e 0x9745ac49238c52 0x7d4788887894b7 0x3c0448641f585ca))) (q (q (w 0x13a433688f51246 0x4c40fa89090cde 0x21a41b588c48263 0x353a098c131119a) (w 0x2ca414741f58c56 0x12042ad859286d7 0x24b4735877d083a 0xe741cd8dd90206)) (q (w 0x2784373878d0f4a 0x5dc2f585a90d7a 0x248445d890d122e 0x20d40fd49238946) (w 0x184c34183571aca 0xa8433548359372 0x154c28f852115da 0x248c34188351bb6))))) (q (q (q (q (w 0x163c2d684bb0cde 0x234428489008543 0x2d1628488f69247 0x5dc3f1833b0bd6) (w 0x1e1436a87b71d3e 0x26e430084c10f12 0x94251866d1246 0x2bb2150c1310542)) (q (w 0x20d41a785530a3e 0x26e46ed85090c26 0xa84434887d0cda 0x8ec51f42a18976) (w 0x20d60fd8ee1056a 0x1b543db8e7f0c11 0x1cf43c4878504ee 0x27841cd839d0982))) (q (q (w 0x17ac25181770b52 0x229435e878d0c13 0x1a4425188f511ee 0x23140bb833a8e7b) (w 0x19b4780873d0a12 0xa8409880250946 0x1424780886e8e7b 0xa8439e88690cda)) (q (w 0x128c3508d808543 0x28fe1728f108e7b 0x28c49684810b25 0x9c43c687a50ef2) (w 0x193c35e8d690422 0x123c30880ef01da 0x15646348ac50862 0x30946b285830b16)))) (q (q (q (w 0x28fc48188a9121a 0x135c25d866d0a16 0x94172835b0946 0x17ac2db47798b1e) (w 0x28fe5a288c68b6f 0x1cd430087b70b6d 0x2d160bb82911b02 0x28fc5a28dff11e9)) (q (w 0x1de433689230d06 0xa8417281310946 0x2d1631986448ef3 0x1cbc1be894d0c11) (w 0x17ac2d4829113c2 0xb9434884a302ee 0x231428488f496b3 0x3c043368a3f16b2))) (q (q (w 0x1de615081310ef2 0x10dc3be8c450eed 0x4944968e7f0b26 0x1e942ac8dd9186a) (w 0x309437786fd129a 0x13043c4877f133a 0x2c2440a8aff01da 0x219443a82e50946)) (q (w 0x2054780887c902b 0x21a4336850910de 0x2ca64f38b28902b 0xa843bc881510e5) (w 0x2ccc35a42a18262 0x18446e0834f0c5e 0x1de634189b90c26 0x182240accef1849))))))) (q (q (q (q (q (q (w 0x128c35e878d0d22 0x242409889131166 0x193a098c2a110f2 0x170420282a1841e) (w 0x16ac68a86099c9e 0x147c76985528d7b 0x36045848c2502da 0x1af448b86831372)) (q (w 0x182c26b84bb0a16 0x3a32599c4a30cda 0x2cce5998b5989d2 0x1af42e0816d0675) (w 0x2ccc7808a3f0b56 0x19b430580250946 0x19b435e8df08677 0x393a35ec5ab1a2a))) (q (q (w 0x204432f849b1952 0x28fe30589b90d46 0x1744202861f0c89 0x70c0e386590b8e) (w 0x1a7c39e828d02da 0x37640848a3f05ca 0x1e2436a86ef0c16 0x128c260877f13de)) (q (w 0x135c25d858f0a16 0x17462518cc90cda 0x2c245ac8edf0079 0x36040b685c7088a) (w 0x12ec49186831372 0x16fa01ec66d0c16 0xcd41af46098c12 0x2e3c17287f3048a)))) (q (q (q (w 0x229447c86090cbe 0x3a64336860b09d2 0x3ac0a38b6286bf 0x42c111863d08e2) (w 0x3c3c32281030212 0x16842ce82f50242 0x232444c88c31d46 0x39ec01e86a506be)) (q (w 0x1bbc36a86fd0ba2 0x128c26087890e9e 0x19b425d860b0d7a 0xf609880250676) (w 0x85c0df80050331 0x154c0758ed31b56 0x30942ac851f158a 0x2e3c25d8b0919ba))) (q (q (w 0x51c664887c828f 0x197c333886f0946 0xf443484e90c12 0x182c25d86bd0cda) (w 0x10dc050403d8262 0x25fc4d0851504ee 0xe342a98d871366 0x5d448985c71da6)) (q (w 0xb94712882702da 0x1a0c4dc8b091b02 0x246430584a30976 0xcee103858f1166) (w 0xa8672782a10b81 0xcec1afcf01124d 0x83c2e0433b90f2 0xb2c72245d19c9e))))) (q (q (q (q (w 0x151c108832705a6 0x197c33385ab171e 0x125c32282350ba2 0x233430588fd1c56) (w 0x2334012835b0676 0x42201ec131007a 0x28c36c86ef00d2 0x130413886bb0f12)) (q (w 0x193c6c0821102fa 0x3b46ed848f0c22 0x162c5628b6f01de 0x30946b285590b06) (w 0x21241ad84a30d06 0x332a034c025109a 0x128c26b80691676 0x1652034c855108a))) (q (q (w 0x26740a387a51676 0x182432f86670982 0x1a430586bd0cda 0x217442684e910a6) (w 0x128c26b84bb007a 0x9dc13a87c8807b 0x28e0d189f880d3 0x7ea098c4a30e11)) (q (w 0x197c3438147992e 0x13740778ef88677 0x1b6674884a309c2 0x3582384cc470079) (w 0x1fce3058b8f0cbe 0xf9433684d71aed 0x2d24bfc4bb1247 0xa4011800908e2)))) (q (q (q (w 0x9c40b685c7076a 0x19143278d810422 0x151c2d085a31c66 0x135c18a85430a66) (w 0x182c012835b0946 0x12ec3f9869f0cda 0x28fe770814c9343 0x40c77080990e61)) (q (w 0x18ac7638a8f0ffa 0x168c2ce8b6f1026 0x150c29985470b42 0x130c01287890dde) (w 0x1c02398c4a3072a 0x1cc433647018bd2 0x25fc429870110ae 0x2152380c8451092))) (q (q (w 0x1c2442287011342 0x38b2380c03d07ca 0x174410b802f1aea 0x16ac72785bf0b82) (w 0x81c53947098c16 0x244c1e088fd0946 0xf9409889090e12 0x1c0443c885d0976)) (q (w 0x39341484709807a 0xbd426087890daa 0x2e3c32f8547104e 0x242430580250946) (w 0xf043e447318262 0x27bc68989130bda 0x1dfc0b6816f02ea 0x196413b82751b02)))))) (q (q (q (q (q (w 0x128c6c4869f0982 0x182c01288b31232 0x21e439881311212 0xf4380885d0e12) (w 0x4c677087e0807b 0xda34fc6c71d95 0x3092380c70f0f1a 0x1b9c6ec47099dc6)) (q (w 0x1f862c18b6e8e63 0xc9a4bfc275138d 0x6ec784432785a6 0x2abe0338aae9343) (w 0x26aa584ce7d11f9 0x14b425c49ab9652 0x299c17180d181a2 0x8fc2f3452d8502))) (q (q (w 0x2fe204dc09f0136 0x113c046409f8052 0x8fe27e8e12811b 0x22aa227c57f1c09) (w 0xae46d245e784f6 0x297e2f58a5e9157 0x16c2594c3811691 0x81460f45b18b12)) (q (w 0xe7e1be839e9667 0x3ac25a4c4fb1c81 0xc3413e4b598d22 0x1c2673e870884fb) (w 0x2821e5c37f0795 0x8e404d40a186fe 0x133e2678e068137 0x321a483c5eb120d)))) (q (q (q (w 0x313456b4b978696 0x2ede2f48dfc95af 0x2b2a4ffc2bd13fd 0x1e0c01e4acb8d4a) (w 0x307e2ac8cce97f3 0x3940f8800b1abd 0xaec5868299192a 0x20c45fc4c3b84f6)) (q (w 0x121c319864c97f3 0x321e0318108988b 0x2cc424784451b69 0x135c7128357102a) (w 0x14345fc835f17f2 0x2fe426b84bb11fa 0x22cc25188b886bf 0x151c41382f51232))) (q (q (w 0x2fe443c8025007a 0x312c16a814e9173 0x212c77e847108da 0x150c77386451dae) (w 0x24243058e2b0a66 0x125c5008ee11172 0x22e65fc803d06be 0x163c45c8b09124d)) (q (w 0xad21afcbf906be 0x15c452348b98cc6 0x1cf45978814948f 0x244c2f489090ef2) (w 0x21e449386831d02 0x3c0448c80250302 0xd7c466803d11fa 0x4e4562473d97f2))))) (q (q (q (q (w 0x20344e8849d1952 0x1bbc0db8c870a8e 0x2ad42f487891226 0x246401281810946) (w 0x4e65fc8e7d124e 0x1bbc0ac8c871019 0x212c07587891cda 0x150c57f8963148e)) (q (w 0x1cf409c89090a66 0x233401e88790946 0x7ea01ecbf906be 0x291419d8ee10a5a) (w 0x9ec2d589a11646 0xcee6ec880c8273 0x23f21afc1391225 0x2fe4493873d9e02))) (q (q (w 0x2a3c244827093a3 0x212c31583cf050e 0x26842a185330b3a 0x3392584c49704f6) (w 0x253408484dd009e 0x13043c4877f0dde 0x3bba597c4970946 0x2e0c66d8601148a)) (q (w 0x564654838d013e 0x1841dd880d03da 0x253408484dd009e 0x13043c4877f0dde) (w 0xf42a384970946 0x17ac26b84bb17f2 0xd6c58489130b52 0x9456280eb10ba)))) (q (q (q (w 0x2cbc5fc803d13a2 0x3784072409f93a2 0x27946d689d3194a 0x9ec0758ebf1762) (w 0x28045628ee10572 0x12ec348809f1d86 0x2fe44e88497007a 0xe6c0e189e0813f)) (q (w 0x16a42f580030ba6 0x27bc4898c350212 0x1e243bf8b090dde 0x3ac07680ef09b6) (w 0x22cc2518aff0982 0xf4142802506b6 0x5642d28bf910ba 0x1bbc0848061101a))) (q (q (w 0x128c42e84c10f12 0x27c2b28559092e 0xe5fc89d1124e 0x6bc12b8e311df9) (w 0x27e15c8a451dd6 0x279406282e31949 0x274c5ba80e51762 0x3b84772809f1b5a)) (q (w 0x151c00182b91402 0xf45fc827b0976 0x2c8a001c9d1092e 0x312c5c781fb0cbe) (w 0x182c3228235148a 0x125c00189091c56 0xe4e8803d17f2 0x274a062cac310b9)))))))) (q (q (q (q (q (q (q (w 0x244c4558efd013e 0x24640c082b90bd2 0xf413d8bf9004a 0x2ad43c486ef018a) (w 0x2fe400188cd0946 0x24ac075835e804b 0x128c25d84d709be 0x37d436c83f6813f)) (q (w 0x39603383c10bda 0x344c0cb8efd0271 0x27c2b280e51226 0x1b94375894d1622) (w 0x12ec26b885d018a 0x249c01e88b31232 0x24243058003119a 0x389a001cbf9004a))) (q (q (w 0x24240018edb180a 0x27445fc803d004a 0x3b845d28ef48007 0x1de47678dc0804b) (w 0xf4001809f9902 0x18d4244400397f2 0x275c1b5403d8b16 0x3960ba828e818b)) (q (w 0x1d143a389650189 0x4e64d58362818b 0x18ea0c0c041081d 0xed20f6c58b06b2) (w 0x10cc1cf42e3887e 0xd7e33382ae86b3 0x187c15a83310d5d 0x3ac2f185e50cce)))) (q (q (q (w 0x259452b84df0776 0xe2a1b5c561129a 0x1226006800f0012 0x136e4938a2f11c5) (w 0x153c29d854d11b9 0x1b6600181f50c77 0xc6e35186130635 0xeec18d8c9d14b9)) (q (w 0x158426f8a5701d6 0xd8c0dd8d9a9157 0x3ac18d82e514ba 0x1e543a786ef0206) (w 0x1b6432f86671156 0x209c517881c8637 0x23f451788d48db3 0x269c3ac82549157))) (q (q (w 0xa440fe87371cde 0xbd40bb81310272 0xb2c43c885d1212 0x9561ad85c91232) (w 0x275c37687470391 0x213c0bb82910e6e 0x25d428382f511ae 0x3ac07782550cda)) (q (w 0x1b6453884df14ae 0x7262b080030636 0x1d663d78177123d 0xa3c4e8cccf0e6d) (w 0x21744848a0182ee 0x28044274b0990f2 0x19b44ba850711ae 0x724500c65b1612))))) (q (q (q (q (w 0x136a0e4c0030ac2 0xc6e0018e810636 0x3a0426d83e50391 0x14fc46f41c98006) (w 0x22ae45584e91613 0xa420e4c0030392 0x213c0bb8b2393a2 0x25d428382f511ae)) (q (w 0x2cbe2b083e50cda 0x137c52b80eb04a9 0x1cbc4eb894d0e02 0x242417a81770522) (w 0x1b64597887910ba 0x15841f281c90636 0x28040018e8109b6 0x3a0426d83e50ac2))) (q (q (w 0x18440641c98006 0xc0e488aa84ab 0x39841738b328393 0x25143d782910fc6) (w 0x1b9c377824513ae 0x17bc18dc10918e6 0x21f426dc06702ee 0x1b664688861121a)) (q (w 0x153440d82f51645 0x5dc00188bf0ac2 0x1c06434884d118a 0x21c2455c31511bd) (w 0x2c92500c8450bde 0xfb62b083ed07e2 0x1ebc52b83e90b31 0x42437286ef129a)))) (q (q (q (w 0x1b5a1f4c56107da 0x1bbc36a810912e2 0xfc63d7859487db 0x28041f4854d07da) (w 0xfac2cc43e98ac2 0x1cdc4a689a714ae 0x4e47378e8b0e5e 0x215440986c705ea)) (q (w 0x19c02e884910b2 0x40c08480ed01de 0x1b5e2b089310ac2 0x7445f682451789) (w 0x1b443d781a302e6 0x1bac377896506d6 0x42423b847b0dca 0x21c4432806719ae))) (q (q (w 0x153436b884510ea 0x21121f4c3e90ac2 0xfb436bc10900ce 0xfa42a683f10dde) (w 0x163c26b87011156 0xc74086d90ac2 0x36dc47143e98d22 0x36dc46143ed924e)) (q (w 0x1c0646688bf0db3 0x251424e8c8d0fc5 0x93c373880513ae 0x19c63981090486) (w 0x213c46a85ef02ee 0x369a3f1c8d710d6 0xa3c4fc803704ea 0x92c4eb894d0da2)))))) (q (q (q (q (q (w 0x1b9c37286eb048a 0x17bc0bb810918e6 0x214c47a88f900ce 0x21ba01bc5c90a7e) (w 0x1f8c01b88791b6e 0x5dc59b40378006 0x21bc591c0671157 0x14fc592c85311ea)) (q (w 0x1c043f180370cb6 0xc6a01bc3e90006 0xda18dc17700ce 0x257c08140378392) (w 0x31606283668393 0x9dc0768c6f051d 0x1f8e62e8ad687d3 0x39bc76589eb1d31))) (q (q (w 0xfa406286c7066a 0x31602d80530ac2 0x72625580ed0391 0x4ba4a3c9470205) (w 0x257e745829102fa 0x38324f5ce6f0271 0x39bc1b14b2f93ae 0x2dd627488d4966f)) (q (w 0x36dc4294b8391be 0x19b43058608974b 0x36442854bf98b56 0x3522602c66d0c16) (w 0x424637c6ef0f5e 0x2fe46024c9580ce 0x2e0a64ec4d70b1e 0x36dc35e4b83945e)))) (q (q (q (w 0x2e0c35ec60b180a 0xdc00184d7193a 0x237c2d589a49707 0x325449349a58006) (w 0x26964d288cd1d02 0x2694602c53f11f9 0xdc5c1800311be 0x14dc2a48b6e934b)) (q (w 0x213c51786bc9707 0xc26b89a510ba 0x2afc4424037806e 0x1b544b285268d7b) (w 0x1af2293c7af0f46 0x269601b8003145e 0x3a040848c6f112d 0x327655f888300ce))) (q (q (w 0x398413a82251665 0x1b443d7828f13f2 0x1bac37789d7165e 0x19c0848c730dce) (w 0x269464e4cc982ee 0xafc44449a5806e 0x1af464ec66f1b6e 0x269601b8003134a)) (q (w 0x211a667c92f0205 0xdc4d28cdd957e 0x149c69a880c934b 0x5dc201859900c2) (w 0x2f34316864c8a4f 0x37644068c0104de 0x249c29384751262 0x149e10388cd1e32))))) (q (q (q (q (w 0x1a4429385ef1991 0x14dc1d78c208a4f 0x182c2df85d10c8e 0x149c4844c018b56) (w 0x21e400188df1802 0x269401b889310ba 0x149e0018b08806f 0xde4d2803711fa)) (q (w 0xad24d2c0971799 0x2640a64c2184e6 0x2372672c57b1993 0x2882689c5330a86) (w 0x20c446f4d358b56 0xcc46104d498006 0x81c17a8a85051a 0x6dc4188893104e))) (q (q (w 0x81a610c54d01d6 0x1ebc6a7c5951062 0x308661081030dde 0x784718821b0341) (w 0xdc6108d488343 0x35262a4884a9843 0x8cc0fd4d5f8a6e 0x1cdc4d38d4e8467)) (q (w 0x23f2610c0371842 0x3bfc01b8c211062 0x20c45844c21806e 0x13c5564b098006) (w 0x1ae635c86ea955b 0x2c2601b8b091841 0x3bf414089c31c61 0xaf41a18e0b055a)))) (q (q (q (w 0xdc5848831036e 0x14dc2a48010806f 0x14a24e1c54d0023 0xcc430f85e512b2) (w 0xdac32989430d52 0xdae4b2894d0ac2 0x14fc294c5471039 0xba417c87209613)) (q (w 0xbb417f872085d3 0x300c1cc89d485ff 0x7fc1b449d582fa 0x359a0ffc2f30522) (w 0x93c0e94c218732 0x3400783849a9f 0x13726b0c3b3075e 0x16ca6b4c37f0702))) (q (q (w 0x138c4da88a708b6 0x1541e189488b67 0x99419a87d08787 0x11dc69384a91c2a) (w 0x1f46737836684cb 0x1c12132c56104c9 0x3bc1e146bf8d7e 0x137c11789428787)) (q (w 0x295a26fc5b3136a 0x137a1c0c37f0702 0x324a26fc94d12ca 0x16ce1b483630666) (w 0x2d2382c2770d8d 0x2d1c5d948a78122 0x286c148494382ee 0x2f346228d5e936b))))))) (q (q (q (q (q (q (w 0x286e792830b1976 0x182c1d48d9f1ab1 0x1de60b38778968f 0x1a0c2a4825f0d69) (w 0x25344b0828c84bf 0x35d637386e513ae 0x2f346af86a11b2d 0x40a350c30b1976)) (q (w 0x275c7874d759aea 0x35de03381090dce 0x3cac13a8c331665 0x24240bb8b2f1c5e) (w 0x11f44668a1b1e52 0x27bc3d7859308fe 0x1b9c37286ef13ae 0x286e42e86911bb2))) (q (q (w 0x357c0d18a25050d 0x258446680eb056a 0x1ebc7178cfb04e6 0x1bbc4eb894d0da2) (w 0x376437386e50dd6 0xd0c60b880d00c2 0xa14600890902ee 0x195c26e428790ba)) (q (w 0x28961218a6a92c3 0xd0c60b8a1b1019 0xa1e2b082871226 0x2f2a50dcce30b89) (w 0xd446ae4a6b862e 0x203403188cc86a3 0x357c1a881fa9797 0x15246408cef06f2)))) (q (q (q (w 0xc5c53589ac86a3 0x11d42838db4935b 0x269c6fd85930eea 0x2ecc397873713de) (w 0x187c26b85a90bd6 0x29ac7578c6894d7 0xe2c17a866b04e6 0x3ae45b78389070a)) (q (w 0x3c004800d0022 0x3574598825f0ab2 0x15243418aed1bbe 0xd5c41885370a9a) (w 0x97e32d8a568023 0xab415781a3132d 0x1ae635c8108932f 0xaa65de82a913f1))) (q (q (w 0x1b1c4eb894513a9 0x72408482ff0dce 0x223c2f588171aee 0xaa40d381a910fe) (w 0x3bc408442ff80ce 0xfe2535c2f513ab 0x37bc3364b039606 0x30ce236864a9803)) (q (w 0xc2c5e68cbb156d 0x1c262a487088617 0x6722b7c56f1731 0x9ec62182b713a6) (w 0x162c1bc4ab7862e 0x31a624688089887 0x32060bc83990b71 0x27bc27187bd1779))))) (q (q (q (q (w 0x35723dec3c1129a 0x15246984ce38696 0x30c0714d318a6e 0x361e0bb8a6a9aef) (w 0x1a7263ecc7d1a25 0x2a3c1a7469d8c62 0x35746218a1c9b13 0x36461228366943b)) (q (w 0x3992032c0651a9d 0xcd46c84d4f8392 0x366e12e81fa9b23 0x3a9a6cfcdbd1b99) (w 0x246b0800f0716 0x36962a48537001a 0x16626d6c05b1cd5 0x5a64b2894d02d2))) (q (q (w 0x36d617c824b06d1 0x1d4a312c6250d51 0x69c31346bb8d76 0x195c0d584e28c4f) (w 0x189a6dec92b0782 0x1b242e785d30faa 0x1dba26cc4ab09b2 0x194c25487071cae)) (q (w 0x27bc4a6892b1b7a 0x243a313c965189a 0x1f3a6dec5f3176e 0x2edc5de872b045a) (w 0x641d0422d9b7a 0x103a3e7c3f907e6 0x14dc7594dbd8752 0x2be61e08af89b83)))) (q (q (q (w 0x373620a80430815 0x226efc0f90569 0x2b1a6f0c487091e 0xf242714ac780ba) (w 0x12ac7004def81de 0xf046fa85fa8957 0x2ce659c86c68bf7 0x17126f8c1bd1bbd)) (q (w 0x20522e2c1970766 0x2afc44648158a92 0x21726ffc9131bfb 0x1de44494cdd99ba) (w 0x1de478a80108ef3 0x23f478a88888ef3 0x1a8414347798ef2 0xbfa143c893124e))) (q (q (w 0x222c44b85610a9a 0x1de466e8287157e 0x1ef42b2889e850f 0x1b941398275128a) (w 0x4245928c730dce 0xaa40d38d3108a2 0x16a40bb82bf00ce 0x23d447e88891202)) (q (w 0x33742f68287114a 0x220a143cdff0ef2 0xa1e14388cd157e 0x21f423f85611475) (w 0xd0c12c8d050ffe 0x228c2f68067057e 0x21bc434884510c6 0x966143887910e6)))))) (q (q (q (q (q (w 0xa1e4a689ef0bf5 0x166402a805d0f46 0x205217fc3c11476 0x1c2412c835b0022) (w 0x11ec3138a6e8d43 0x21842d485e905fe 0x215c42a88491676 0x1a4418d42ff89ae)) (q (w 0x1d7c1fb431b8bda 0x39bc3ab88fb0742 0x5d40b78e6b0d8e 0x3bc03385ed0782) (w 0x1534411462781da 0x252423d862714d6 0x241448685611476 0x17b4033831b1152))) (q (q (w 0x240a18dc0030782 0x1a4417f831b09b6 0x361c2a6882085ff 0xbfc47a885300ce) (w 0x206a17fc2590d42 0x136e6c3831b8a9a 0x92c3638ecb13d5 0x16c06283e9048a)) (q (w 0x5dc44c88c909b6 0x31646188d10ac2 0x3bc02983c91291 0x23442b080c509b7) (w 0x230c466835b0022 0xbfc462884d118e 0x276c6e0401184b2 0x2fb45bc40c58a92)))) (q (q (q (w 0x1ebc5db833302e6 0x1bbc4f788fb0da2 0x11ec08486e50dd6 0x31443e85611476) (w 0x211403385eb10ca 0x21c443788a310d2 0x4612c801110e6 0x233212ccdb710b9)) (q (w 0x14fc00842ff9b6e 0x259464082648023 0x1b9c3728945129a 0x224c4a480ed0212) (w 0x11fc4068ca9156e 0x249c51d847508f6 0x17ac033809f040e 0x2464484885d0b52))) (q (q (w 0x441e088fd1166 0x244a132c0110f06 0x99613280110f06 0x2332313c333138d) (w 0x4613280110f06 0x42132c1b91169 0x1a8601b80118a7e 0x2a123bccc6f020d)) (q (w 0x353c0b982e91cde 0x1d3c37787171b22 0x1de407785950f5e 0xd44493856100ce) (w 0x246445989ad1126 0x209c42e89090bde 0x23f446686a10a9a 0xd443c1803686a3))))) (q (q (q (q (w 0xd4629f80118022 0x325c2ef8a8b03f5 0x1acc32f86890d16 0x1a861a2862914c6) (w 0xe546b3865b13c1 0x2eaa3bcc1770bde 0x277c61f489f81c2 0x277e6b78918935b)) (q (w 0x278625684f709d9 0xd0c0a689a5182d 0x27ae07e8ce4934b 0x1b4a531c62b17a1) (w 0x277c4754b2581fa 0x2eae07e82ae93bf 0x1e0c48c4bd18662 0x341625380f098df))) (q (q (w 0x306e25684fb1835 0x3f427a84a10981 0x26743d785950ab2 0x236c08486e70dde) (w 0x20c442c80671836 0x17544874c1b9232 0xd0c15981a3015e 0x2bd444789ef057e)) (q (w 0x17d42f985f115a6 0x28c426045d58776 0x275c4ce82e51463 0x42448286e70fe6) (w 0x20c442c80670ef2 0x21d446d88c90bea 0x236c2ea891d15eb 0x21d42ac80fd1072)))) (q (q (q (w 0x17dc2f889548bab 0x24745498af48bef 0x232460d85d50bee 0x27c461345d59232) (w 0x17cc2f58177068e 0x246466885d48bef 0x23ac4ef88f918de 0x2bd61818a4e93e3)) (q (w 0x258260dc43d0109 0x32ea4b0cced08aa 0x2da45c28bc7060e 0x2da602682b4860f) (w 0x2f1e435800310d9 0x309e4028063117d 0x14fc46f82bf0fbd 0x8940e947df82b6))) (q (q (w 0x31be0bb806713f2 0x192a698c395187d 0x8647274d4f88d2 0x2afc47742198b82) (w 0x37fe3ef80031b83 0x30662b984fd1831 0x275c4ce8aa31c5d 0x692700c6e71547)) (q (w 0xe3c10f89c7048e 0xa3460c82ed119a 0x196c25084a7094a 0x267436887d90982) (w 0x2efc37386eb13ae 0x389c41384510212 0x69603088b30a8e 0x37fc72482b710f2))))))))) (q (q (q (q (q (q (q (q (w 0x20343ef800313be 0xdc2702cdff1c92 0xc5c30b8ab716aa 0x277c70281a510f2) (w 0xd0c18887df0006 0x6966ff8e49101a 0x58c713834313d5 0x21746ff8e49034a)) (q (w 0x6966ff8e490622 0x26f47148cc30711 0x13f424283cd1832 0x3c7448944858ae6) (w 0x389c24288cd0bda 0x21740d287df0976 0x3c7c6ff8e490622 0x6947138485119a))) (q (q (w 0x37fc724831110ba 0x13f42b98cfc834b 0xe146418e8e8623 0x13f4006800f0012) (w 0x23b400188dc8c2f 0x277e33284ec8fbf 0x27ae2bb815b1a85 0x1bbc0848019098d)) (q (w 0x2ade3d2899d0f5e 0xf825aac3a90b8d 0xf642ef43e189d6 0x3dc1c24c198c6a) (w 0xbec7234cfd81fe 0xbac70b4d438496 0xd461b4e0585f6 0x30de67881030212)))) (q (q (q (w 0x13674e804d1d55 0x2e6e0cb8b9b137d 0xcaa08cc1190655 0x2ca2096c12d05aa) (w 0x131c26080350032 0x1dda16ac1030212 0x19f40fc42498492 0x20ba0fcc94f15fa)) (q (w 0x24fc669432b82b2 0xddc1408cba905f 0x2e1419689ff1c8a 0x11fc51d493f868a) (w 0x13944f98bb693ff 0x13961e0894d13de 0x1ad45608cbb0b3d 0xa0433182bf068a))) (q (q (w 0x33a464084d88b3f 0x27bc27287b709c6 0x2ecc3978735129a 0x6a42cf888505ee) (w 0x20c442780670552 0x1a9444e82730cc6 0x23841e085e90b52 0x320471f44e598fa)) (q (w 0x1cbc3d881731766 0x167e2f485a90e1a 0x25345a989f309c5 0x196c61084d893e7) (w 0x2d4c2718e0308ba 0x6a42cf894d13de 0x213c03381770552 0x236c44e82f71062))))) (q (q (q (q (w 0xf042f485a90d4a 0x117646b8c7d11c2 0x58c3e38c2716cd 0x29ec0d1893f177a) (w 0x117444282bf171a 0x235c1f2828509ca 0x8b222ecc7d0b92 0x27bc6758e030a2e)) (q (w 0x1b9422a8945129a 0x25240838b030dce 0xf042f485a90b92 0x15f41bc8e4489b3) (w 0x9ec15d883106ae 0x11762e4845d10d6 0xb0442780670551 0x198c0d1886b055e))) (q (q (w 0xd5c5b288b91642 0x117646b845d01d6 0x117622e8c3911b1 0x117426b83e50629) (w 0xbdc371870e88bb 0x1b543da894289cb 0x180467b87ef0fd6 0x93c402849d0c9e)) (q (w 0x5dc27281d30486 0xdc47082f70cf2 0x2afc442878310d6 0x2354033845d11c6) (w 0x139646b85ef1246 0x316c2db861f1bcd 0x2c443db8bb703a6 0x1cbc39a89ef0da2)))) (q (q (q (w 0x19c0bb83030522 0x22ba28bc3c10bde 0x207428b886b02b6 0x238427288d911ae) (w 0x135c49188d51bfe 0x248c46a82bf14f6 0x188472e841c8a2f 0x37d45db83910d92)) (q (w 0x25344f78a5f1902 0x17bc387870d128a 0x37d434f47b58b52 0x1b544a68bb30d3f) (w 0xe643dd87b11c7e 0x16a42f78b770b6e 0x69c0d481770782 0x1a7a3ddc0670552))) (q (q (w 0x25143c9859f1902 0x2edc3df87c513de 0x1eec300864b0c3e 0x90c1278805093a) (w 0x69c3da817303a6 0x22740bb82a90352 0x16a42f7806711b6 0x3cc49a877a8b3f)) (q (w 0xab41588ee101f2 0x127466d469f84f6 0x2b9c2128133061a 0x73c127816d100a) (w 0x68c0aa8067169e 0x1f1c38b82bb0d3e 0x17bc34f81a3177a 0x1a9c1b141338576)))))) (q (q (q (q (q (w 0x27bc3de874d176e 0xb9408486e50dda 0x9ec15d81331876 0x145c442859f10d6) (w 0x70403384e511b2 0x235422e88e311ae 0x20c442741339246 0x1d9c56341338266)) (q (w 0x387a0d5c1ab0f8a 0x380a22ec41f087e 0x1b944eb894d12e2 0x399a272c1030dce) (w 0x2b4443488451402 0x195c55a451790d6 0x15fc759459f8ef2 0xefc1f9469f8b0a))) (q (q (w 0x11c46f243f399da 0x271a238c14d08d6 0x129c26047b588f6 0x1ef65048dc48f77) (w 0x198431783df09e9 0xf7a3e2c6b50d6e 0x32bc73748af88be 0x24fe2ba86d29247)) (q (w 0x924a1c0fd1b55 0x13fc2764ac181fa 0x2d9627d84d496a7 0x2ed25b3c27b0cd5) (w 0x6d40ef4c218ada 0x124420742b98572 0x16a473b8ce6984f 0x31f603688a69877)))) (q (q (q (w 0x32063a3894f0d35 0x2eca618c94f1861 0x28b64eb894f145a 0x1162618c9d71861) (w 0x17ea673c5a90bd6 0x25344f78767158e 0xf042d487b10f72 0x17402a82868bf7)) (q (w 0x1d9e1ec8a62850f 0x7c4107821b1059 0x286650c8926905b 0x30c2674ca2f11a1) (w 0x20ac2a6892905ee 0x19b44934ced94d6 0x379e1d48da09bcb 0x20b26ffc2f713a9))) (q (q (w 0x664266821b1a2a 0xb0c5a14e07850a 0x2d0c58088108587 0x14e42a587470012) (w 0x20ac34882f719da 0x33b6468806714d6 0x9c676854d1251 0x20ac6db8e070042)) (q (w 0x19c0b6889714d6 0x9e430850711a2 0x14e42a58b010011 0xbdc161881119db) (w 0x67c2f789290042 0x9c4868bd90022 0x5b444b8a6b1056 0x13ec4798db7050a))))) (q (q (q (q (w 0x218428388d100ce 0x464938de5157e 0x2d0a013cde71ab1 0x10520cfc47f038a) (w 0x1b9c08141c59bc2 0x20462568b648587 0x12b4017802b16c9 0x44418892696cb)) (q (w 0x7ea008c8e31432 0x2250cce970502 0x359a5ecc54b0a72 0xc0c1484de58b52) (w 0x331e2588cc69bcf 0x1c9c0778ed504a1 0x89c39087190d8e 0x1202393c36906c6))) (q (q (w 0x381e2cd859508aa 0xe82570cae11975 0x5dc6f243a18866 0x15b62b68d9c9bcb) (w 0x2dfa705c3d31d1d 0x1e925bfc6550cb6 0xe7a59ac7af166a 0x30402980670876)) (q (w 0x30d40848125098e 0x1bb437d89ed0206 0x10ee79287f2873f 0x383601580c7070d) (w 0x2674709c96310d9 0x389643c85011c3f 0xd5c07880330f89 0x162407584d71956)))) (q (q (q (w 0x1b143494e2d90ca 0x38b443e86791b22 0x38b66a0867d10ea 0xfdc23b803b1651) (w 0xe542f78ab51562 0x19c55380c11c5a 0x21e471288690a16 0x2adc3a786ef0ec6)) (q (w 0x12ec43a87af0f4e 0x2ac64a7899d0b1e 0x38b66c88caf0e41 0x1e92720c6151d11) (w 0x10a42aa4e259c4a 0x15846534e47883e 0x320c1e68008994f 0x11842208eb29907))) (q (q (w 0x31443d4e498a3e 0x39360338bbe818b 0x21ac43485c7071a 0x2f1c6688831108a) (w 0x7ea732c87b018a 0x28f41698e67847a 0xc9c5f74e6d95da 0x39b434f854f179a)) (q (w 0x2f1c4dc8e65042e 0xc9e30c887b018a 0x153c19381671c65 0x399410b8e6d0d3e) (w 0x3145e386191372 0x35bc437416790f6 0x21a45688e4c842f 0x3145e3886b19a2))))))) (q (q (q (q (q (q (w 0x20c4422816710f6 0x59e29d8eb2818b 0x1ee2193c8311089 0x33445e3469f934e) (w 0x26e6434887b0976 0x21a25f7c005037d 0x26e64dc886b145e 0x21140628c9510f9)) (q (w 0x399633782c11372 0x22c736c49519b5 0x17a44d68d1e9cef 0x1804305897315a2) (w 0x18f24b9c3e510f6 0x2c7464349ad9c66 0xe345ac4e3388fe 0x21ec3c084c71a3e))) (q (q (w 0x20c442289b900ce 0x2114033878096b3 0x26b23c0c9b91062 0x191c32782bf08c6) (w 0x171c0b68c730486 0xe34568866f0fe6 0x17b44b98781098e 0x31443d8b590b92)) (q (w 0x21144dc806707ca 0x38a231c4bb1062 0x2a4c4354781800a 0x118e732886d08c6) (w 0x68c2da8b0b03a1 0x179430085a70486 0x16d63228d110c9a 0x59e315854f02cd)))) (q (q (q (w 0x25ce2da847515d1 0xcc43a78c590d45 0x2ddc15a87690c02 0xeec27580af159e) (w 0x21c45008ad112e6 0x19c27d886b07ca 0x197c3368831108a 0x59c68885a70cce)) (q (w 0x26e4732886d08c6 0x118c0b38d2510f6 0x11d428b44eb90f6 0x1ecc1dd87610b6a) (w 0x169c6e3860116ee 0x21c45008ad11a22 0x15343f9816710d6 0x118c08e8d9f07ca))) (q (q (w 0x21ec275886300ce 0x59e41888451372 0x21ec231831d0875 0x10ee732886d1526) (w 0x14ec12e8d971d65 0x29740cf854f0ffe 0xf9427d87f305ca 0x21b42318831108a)) (q (w 0x218c43d89b91cca 0x10ee33686190876 0x2aca275c15d1979 0x180435186871976) (w 0x25f43b089451a62 0x367c15f84eb0ffe 0x17b4231811d10c6 0x20c4422816710e6))))) (q (q (q (q (w 0x26e41f28ad110f6 0x399443684fb10d6 0x307208ec43b10e2 0x34c467384eb9cc2) (w 0x27bc3d4817317ee 0x2c4438b899d128a 0x17b43b487610ebe 0x25147048ab48b6b)) (q (w 0x1f2c08486e7133a 0x267c5fb46198ed6 0x11dc23d861917da 0x47428bc5b50a2e) (w 0x13ec4358ad100ce 0x21b41f2887510ca 0x17b4062887d1cca 0x20c4422816710e6))) (q (q (w 0x47621d88711372 0x219425d8ad10a2d 0x21c42f683e510ea 0x21aa28bc84500ce) (w 0x31443e85170a9a 0x21cc4dc84631062 0x31643d843b02ce 0x19c406282bf10c5)) (q (w 0x47610b80c5823a 0x21ec08e8db7178d 0x31ca062c0c510de 0x874733411d82f2) (w 0x59e169864f0c9a 0x1dfa10bc3c507ed 0x68c5d1443b999a 0x187c30081a10f66)))) (q (q (q (w 0x16a42f4864d0c9e 0x118e5c98d108343 0xb7a28bc30906e9 0xafc6e440d181a2) (w 0x16245cb45b590f2 0x19c654988788c33 0x110a343c66d10f1 0x1ece18483190c5a)) (q (w 0xc2243dc47f163d 0x2acc0a98b8504b6 0x25f62478d0092e7 0x101e12d8bcd080d) (w 0x345223cc4790b21 0x26b66b0899f8c1a 0x13d24dccccf0b35 0x1543604ab381fa))) (q (q (w 0x54c0a44b0b80ba 0x1341ee4b5981fa 0xefc10f404d9d3a 0x16843364b77878a) (w 0x166a2d0c87910de 0x2a0e29c88b11506 0x1e944ce896310d5 0xeec56c844e970b)) (q (w 0x2b661938878889f 0x113c56c85ed18b5 0x14044348cab10e6 0x1d8c3778b8510da) (w 0x1ad41988a830f4e 0x166c3d78e490a46 0x3142d0868708ea 0x113e2da886310f2)))))) (q (q (q (q (q (w 0x2ac41c783f51565 0x1d8c418884500ce 0x21a443587a50f4e 0x11d428084fb0b36) (w 0x168406285211c92 0x2a0e43c85b510c6 0x392454180fd1b39 0x29e429c88b09507)) (q (w 0x2ac62b0893d10d6 0x14e44358e250cd9 0x53c056849f02ca 0xcc455880eb0292) (w 0x253c4a689651276 0x15842cb87a50f46 0x392423a8a8310da 0x218c2d0858f0882))) (q (q (w 0x21f429284290b6a 0x2b643c80c5089e 0x113e27d84ad09d9 0x1a1c4ba88310dad) (w 0x12ec2cd87af0dde 0x110423a80ad0aa2 0x3142d0858f0d22 0x183c68a40ad90f2)) (q (w 0x165e24c8d708aa3 0x168631785851479 0x2b02312c6250d59 0x11dc2c8468782a2) (w 0x3dc15846d78ac6 0xf446de4a838506 0x39a43b74ab180de 0x2b062b086211256)))) (q (q (q (w 0x3a6c4e382fb066d 0x19e43568cd3045e 0x1e02356c76b0e7e 0x272c71c473f8016) (w 0x272e33c8af48f03 0x26743d786d51461 0x253c57b4ad98f4a 0x11241da4af7928a)) (q (w 0x1a2c76b44498052 0x25825c2c64d0d62 0x15840b4496188a6 0xb4c108823282d3) (w 0x8ce2488c7c8423 0x44c15a8b410289 0x172411644918502 0x3a6c1178876845b))) (q (q (w 0x159470a893b0c4a 0x315c56048778cf2 0x24ac27183990952 0x1e3c3e08ceb0b72) (w 0x15843fa87f7128a 0x17a448883c10b52 0x2b041cc80a69683 0x138c67580390952)) (q (w 0x17a45de892b176e 0x25142b083c11682 0x1f043b1878f0fea 0x32da01cc5a90fee) (w 0x3a52053c3dd08ce 0x12dc50943d787ae 0x284e25b8a228f83 0x9ec14c82a70d95))))) (q (q (q (q (w 0x2df411e82b48d97 0x2d5c1ee423d8376 0x178c2348a23801e 0x12dc25a800b0b56) (w 0xb4c15282989683 0x7d40074b9384f6 0x170422383b51747 0x14b449b82930b86)) (q (w 0x12c433080070b56 0x33e25b80cf096a 0x33c5c98b410bc1 0x288a064c5ab0192) (w 0x178415a846901ee 0xb74346800b0bc6 0x16ac13d80c90cd6 0x17042238ba2819f))) (q (q (w 0x24dc14a8cf50b86 0x33c36580d90186 0xb7c16b868d05ba 0x9ec2d580c90cd6) (w 0x6ec68781fa8193 0x45a067c0c90b56 0x8f415881fb052a 0x33c064827b0186)) (q (w 0x87414e40c38b56 0x24e408bc1930b82 0x16ac06480cf0186 0x12e45dc40c384f6) (w 0x183c214829d03f6 0x3c842e083dd19ea 0x2f02064c005032e 0x3241c340cf8ac2)))) (q (q (q (w 0x17842ef8b7d037a 0x326061827b0b56 0xb467a83d70709 0x16ac0c981170b86) (w 0x12e208bc0c304f6 0xad416e866b0a42 0x16ac0de85e30096 0x22d210ec0c304f6)) (q (w 0x30c10e82df8f06 0x2210ec11703f6 0xb5c315866b0a42 0x170c67a83b1053a) (w 0x7ec10e81971e42 0x45c064827b0b56 0xe1c79083dc843b 0x18e411e85e30096))) (q (q (w 0x9ec2d5821d0376 0x32064c0c90186 0x19ac2578d61150e 0xf7402582b505ba) (w 0x343c0fd827b0bba 0x18ac06485ab192e 0x6f40cb88b4843b 0x170c4df8384847b)) (q (w 0xb743c1823c85bb 0x30c10e85e3037a 0xb7210ec0c90b56 0x177c0de8387032e) (w 0x32406185ab0bc2 0xf5c79082de8193 0x30c2d580c9043a 0x8760cb82de8193)))))))) (q (q (q (q (q (q (w 0x8f62d580c305ba 0x2216ec3db1d29 0xb7e1c283b10c56 0x1bd416f821d0b85) (w 0x177c0dd811703f6 0x8f4061827b0bc6 0x8762d580c905ba 0xec400486f5028d)) (q (w 0x45c1c381970b86 0xb7411e80c304f6 0x32410e83d90b56 0x3262598a748187) (w 0x45e0c983210539 0x2fc20a3c24503dd 0x87619e8afb0326 0x8f6427800310a1))) (q (q (w 0x16fa16fcdf90d99 0xc47743db9ac2 0x14e439f43dd91be 0xb2a25bc4af09aa) (w 0x177615a82b304f6 0x15422efc24f14fd 0x10d44e345518752 0xda41b1869b044e)) (q (w 0x1b0231ccd410cfa 0x1a52365cc351cf6 0x81617d8361040a 0xd8649d822f19a5) (w 0x212a366ccd90985 0x52a49cc5310a7a 0x14fc689414b8226 0x8361068c1a937f)))) (q (q (q (w 0x2c921f0c04b07c1 0x5646724a238aee 0x2c960708b9a94eb 0x382a5a0c4b31841) (w 0xd0410e4b7d89fa 0xd062c58470843b 0x59a238c5ed15f1 0xd0c5ac41678422)) (q (w 0xb7e18182de95f3 0x922f9c5f31915 0x111c22e402582a2 0x11762f58de4888f) (w 0x9225acc24f1e55 0x19c14341eb83d6 0x47602d811c8493 0x386a143c9d71c85))) (q (q (w 0x313435641eb83d6 0x18e660686388d5b 0x267a5c9c4971879 0x1a242b7499f874a) (w 0x2dfe5bf8d4a8adf 0x5aa069c28301a5 0xbec05c416b869e 0x2a7411885e08173)) (q (w 0x122c2394a9d8cbe 0x10742b2862488e7 0x185a33fc67f0faa 0x2df43b3823f074a) (w 0x185e0f88ba8847f 0x235a5bec67b0d2d 0x31aa5cdc8e70006 0x1fec3a78679040a))))) (q (q (q (q (w 0x3cd2102c7f5129e 0x2e845c74ba3856e 0x22c1194ba98c16 0x2e262208b888467) (w 0xd7c4f28ec503f5 0xfda4f2c2af0502 0x85a1d0c3f90742 0xfcc3b78b291616)) (q (w 0x2ad210bc4a5094e 0x20c442f43f38946 0x2ca62f78e3c87f3 0x2ee620584451989) (w 0x3c2a5fbc7830189 0x2c5c2384c0d8946 0x26744b14b178946 0xfe462388ce9837))) (q (q (w 0x238427f88f107f3 0x196448f4c218a0a 0x5dc2cf87790f12 0x1aee35d83a08b3f) (w 0x19b23bcc2bb14c9 0x277248fc4e91842 0xe7452449dd9b26 0x1ebc0b44a4980b6)) (q (w 0x2492610c6e50dde 0xcb45664c47923e 0x311c6bc88fe959b 0xffc1a74c4d924a) (w 0x19b431484630c52 0x242c2f788cf0cde 0x249462388ff189a 0x1e0c49243ff90be)))) (q (q (q (w 0x197c3078608989b 0x15643cf8c5797aa 0x315e62b86b48f3f 0x199c0cc8bef0569) (w 0x1824322820f046a 0x1834769848f12fa 0x357462b85831d6e 0x1e7c56280eb06ae)) (q (w 0x242c467866d189a 0xffc48a85eb0bda 0x23fa1ffc85f124a 0x1e7e4948c471e02) (w 0x2b8c3c443ff87fe 0xe946134ae39cd6 0x225455f892497df 0x2fde5fb8924984f))) (q (q (w 0x20d2231c62908c5 0x1a2c75b848f151e 0x1adc35985830cc6 0x1ad241ac3571aba) (w 0x6fa2c1c6890b06 0x39020c0cd090302 0xad414081fb04d2 0x2d641c6880f0302)) (q (w 0x123c42f817713ba 0x16fc0c08e92901f 0x203c485860d074a 0x18c42c18eb7091e) (w 0xd5c6ae8463106a 0x2b14075879f101f 0xffc62388ff0946 0x1e7e4928c2717ee)))))) (q (q (q (q (q (w 0x15844948637101d 0x311c47f84a30f3e 0x309c5fb892507fe 0xffc1fc892487ff) (w 0xfe4418892487f3 0x12cc2c08ab287ff 0x1a342578d468c6f 0x7d40fd8eb70502)) (q (w 0x267c2a885ab192e 0x1e7e62388fe8aa3 0x87a407cde10819 0x131c26084a5094e) (w 0x2d6613d82b0906b 0x143a1f5c3eb13c5 0xaec1f284bb0cde 0x12ec287859f10da))) (q (q (w 0x28ac4774bf787ca 0x2fde2cf886d17ee 0x10742608ae315fd 0x2b8e2ad855f0946) (w 0x21f434986771bed 0x166c2ac8561086a 0x27b43d287ed0b2a 0x387c3d24c27933a)) (q (w 0x309c25e84330b36 0x21b45e383ff0946 0x384c43544bd90d6 0x1e945718594978f) (w 0x21ac25e8bc7133a 0x12f6436886510ea 0x2b8e0818dad0211 0xbec3028c8106d1)))) (q (q (q (w 0x15841b046058496 0x309e2e88646978f 0x21bc25ec4bb0979 0x21a4280850912ea) (w 0x2d4e2bb8b52988f 0x2ae2626cd6f10d9 0xef46314c578c06 0x3144588aae98b3)) (q (w 0x3912458c5b510c6 0xe342384c63975a 0x31f61348d9a98d7 0x19c6db86f110d5) (w 0x19b2378c831108a 0x1bc44188845188e 0x129466546f1989a 0x2f0417582fb16f2))) (q (q (w 0x28825e0c679149e 0x311e3328da10042 0x116c2f982cf0cb9 0xbac19a80ed0f4a) (w 0x2984681859514e6 0x19e44c58605194e 0x326c3fd42cf8ac2 0x3a0a32ecbc5138e)) (q (w 0x2f1617d824b130a 0xb3a626c9e71b21 0x218c378886f10ea 0x2f1a167c0c50b6a) (w 0x350a640cd9113ce 0x11ec4e38ac102e2 0x15846f785ed1476 0x309a0b8ca570952))))) (q (q (q (q (w 0x2f5c358860f0cbe 0x295e317858b1886 0x21f433c8561107d 0x21bc062886d065e) (w 0x2594417483f8de2 0x1bc443785950f46 0x1e94730482f818a 0x1f7256dcadb1583)) (q (w 0x38dc54182631c62 0x309e07e82c1036e 0x1fec175874f1c59 0x32bc73786ab142e) (w 0x19c3028ae908f6 0xb7461388451402 0x16bc1ca8d110c3e 0x16d4431886510ea))) (q (q (w 0x20bc062867910d6 0x1bc4437866d09f6 0x253c7078e6e9887 0x1f2c33c87f5040a) (w 0x1a1c0cf87fe840b 0x39bc45881fd05f6 0x81463c86ab1926 0x19e44328875195e)) (q (w 0x1bc44378559018a 0x1f2e2da8863108a 0x1e9c31b876307e9 0x11ec1c78e611d66) (w 0x21ac378886f0862 0x19c3e5866d09f6 0x349430f882f108a 0x21c43b386f110de)))) (q (q (w 0x21f416e8c271886 0xfd6197883f10d2 0x1e9e23b83bd1475 0x2f144ab84a90cba) (w 0x19e42b082cf1902 0x21bc062886510ea 0x19c2da88630de2 0x118e1ab8462859f)) (w 0x211450082cf10fa 0x21c4378886f1062 0x65d90da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,139649050722388),(14,7674638256168252850309),(18,999893685813559441),(19,567041827846181653771925487748),(27,139103724535895),(28,63639366473739561333462656788430659650),(30,9408879922918737887377),(38,9408879935014238273736),(43,99135754523020228232028167),(50,89464347903048400192700433),(52,3991977687542609296293890848427492571015880708),(56,6789194545579271790725),(59,1117003217700716560),(62,1026920227353051177),(64,1139536614974398665),(70,130302598054029),(74,4422080338314117699579800034803847),(77,8523413693230765957263),(79,140204713115829),(80,262474421489161483201370275844),(81,89466672318906876014436360),(83,77078245336349749439611014),(86,14027227188),(87,1121523314164293729),(91,62870636581021727692275848),(92,1441220604597739537),(96,186922681163795),(97,15504023733),(98,136901278269492),(100,1139534965237276850),(103,572025879535558743),(104,1017931177758515355),(105,986374640124461203),(114,1387137825644027909),(115,116560313417877),(116,9150490364358582894632),(120,3173137230899041058820),(125,9408852906269715611783),(139,9335083925129450070164),(140,76169411036720840517574803),(142,468429889805295621),(143,1279066829561765914),(150,1135012671898615963),(151,6247244621162532862840330510188548),(152,127005942448278),(153,9187505485976468881481),(154,1035950524204638342),(156,4685896368825488080949),(161,55531042054152),(163,311992928832496105195600969769),(165,8191210155471317213326),(179,13960208573),(180,15238595941778422685775),(181,1148520721666113702),(184,140697017952657109649500109063499774734865579457403109595974803464),(185,89464348029149190027550728),(191,7221260807318735326679160785797124),(192,591804859687790478531419766951),(193,10773348927599370608644),(200,1148548762098712766),(205,1121513967375269952),(207,3578997148810605830161),(208,310372082292195365176314762333487995887684),(210,16980385985),(213,48851238470740615188563245700779008005),(214,732949363142068955020605325318),(217,129753714663505),(226,8043753304170949574789),(228,6308945939),(235,59243416400319521383055493),(245,17614096561584327188257083269163991089),(246,140204511453359),(247,4649056922773817245740),(250,127008761307337),(252,567611759361717769254123101766724893548590),(253,12483674284),(255,1441321209911746605),(258,1000371311075851365818445692993),(259,1139547051676917847),(261,1639370194458083389),(262,1207024624592855044),(264,12819341489),(267,32704756601788517444756623521200286780203114971140),(268,8707894651362471116941),(270,125907034955957),(271,262470492295739760873408970758),(272,9150584978438899777668),(278,59485508650031222213458178638443257922),(281,7564070381717485133959),(286,1139528367697362984),(287,1040457423105220809),(292,1022569908321504767206524207113),(297,32038895664264827462058000),(298,136349105856521),(300,123709353689128),(303,12618144956902162350131),(306,1116988926063689860),(316,17114710238),(318,1148517422460141725),(323,1878056573977665577),(324,2213848007115603681292),(336,8707894651364350263464),(340,255046176679795866753950859272),(348,6678514081137014407303),(353,3407894),(355,16711590057),(356,16711688361),(359,5050765688110640822905033158197289),(360,238060912050217),(362,12545047036297980002380),(364,20736819208),(365,140202632241307),(366,127008761372807),(367,68725181423645),(368,1441187619047546897),(369,954878033391034500),(372,14905446628856040898589),(376,208915598368797),(383,123709353951304),(387,1013416031379955872),(388,106115557081245),(389,9335115465172194959549),(390,103915996954781),(392,1013428127551529120),(394,1121519466880598216),(397,1139527817135456284),(403,136901277679656),(404,1135012671898681500),(405,123709555400849),(406,1135011022027219100),(407,140204444541154),(412,1824030971037630470),(413,153948272066601),(414,12953575596),(415,140200686117036),(416,9408807865323961450646),(419,13208364209916567396422),(423,17114325164),(424,9335079439123485098071),(428,30226134187202777844858884),(431,124807321944214),(432,1720444885033271343),(437,15238051027666000945239),(441,140204511166559),(444,17114579119),(445,80273342496835),(448,1540300898059345987),(450,108311694327940),(451,109411205955716),(452,116008275722372),(453,124804368744580),(463,15827756821938803384349),(464,6653432566578965862610439078215684),(467,7449976913),(474,954875284611965060),(475,68916741670855888258367620),(476,71637267500358471861739718),(481,51682885574663),(485,262474119257666047147497807878),(491,127008761258119),(493,8707894651365021622478),(494,139104865665236),(495,1035941177416278150),(496,1035947224730230935),(497,1035945575865442438),(500,47832312872979),(501,3579051196404919205897),(502,139653077254228),(504,28991823966),(505,1531279404482338889),(506,9187519004479516475444),(508,1134999473396310101),(511,138546787311701),(513,53332622835720),(515,139103590424753),(526,15053020595190753755202),(528,112709740839044),(530,103366442524836),(531,113809252466820),(533,8191327264456402321558),(534,120406322233476),(535,981897982156275784),(541,1535797300109885502),(545,1135037963283333292),(547,9371981930071911170222),(548,116561655931021),(551,1121518367436087494),(556,108211847831768195333365839),(558,3800484180133484576809),(561,140204444541025),(562,8302007724501015724182),(568,12101528030948740333609),(569,8781663611061588770958),(572,1585320401457242129),(577,262472305868950137102397882384),(578,123709488226505),(580,124809201172684),(584,62266690315162513912807568),(597,188022797295635),(603,8080646798915438805127),(604,981902380739747986),(606,7896017164812633407529),(607,186922815889476),(615,537330358696168155776319291525),(620,2555893126203498307718973206216712),(621,463922444504473607),(623,8376949633909195151592244694401028),(626,31133049917344037193621526),(627,136903493492920),(628,16711950537),(629,7139715222561938421753404415557676),(651,7121298993149788815517),(652,972895731106521223),(653,1585320401255923739),(654,15237560095721782919194),(659,139104865755223),(660,1139534415010627612),(661,140202632290476),(662,75566202618122521378521275),(663,75868175800576053846638739),(680,9298199470571913814140),(694,1013430327178879126),(695,140203236532443),(705,17114554558),(715,1148541614534762641),(719,454910296507981865),(720,140204712845519),(726,15436906723),(728,140204712845493),(729,122113314269300151913250857),(730,12953485364),(731,13134568225872583925796),(738,8707894651364685815941),(744,8707894651362471190696),(746,968383883127906401),(749,972895731307806868),(750,9150449856153273024662),(751,11806479192864413949969),(755,117110136447109),(761,4095636594410358423596),(763,3948067158065498464297),(764,15237474523479968129046),(765,7241077751165384189679242490216454),(766,17114808545),(767,1144052860663316666),(770,563005483120959529),(771,1639370194458083372),(772,71335072983981706570006696),(779,1135012671898640540),(780,140202162528413),(782,1135037413527748780),(786,115465919361883271307444302),(787,21103644591356310488466182758950354988),(795,14698602694),(796,7708107968795030046200775557259324),(797,139102046625876),(798,1144045712428351662),(808,13208422760010325221414),(814,75264155693711094803144756),(824,118211795648564),(826,15089914069593136472110),(830,208915598417979),(831,8276168942867201505423600160178242),(835,999917326320246929),(839,1013428127551529110),(844,13245230645675735433224),(846,140201692618897),(847,2924897),(848,17114652865),(854,7748194943147316844747545991725117),(860,468418346611163144),(861,446467747392665424327541270107945043017732),(862,136903425425472),(863,49183545467200383874201322732220628996),(864,1787965337157812228),(865,235303877443637),(866,32947139744644019507281964),(867,1823994134176776196),(868,1842008532686258180),(869,14647975850254233051154),(870,3136315825087490465828),(871,23018520584),(872,3481897),(873,1013431976379195542),(874,3547445),(875,1585336894332985417),(876,1121513418626170952),(877,14315015698960621871108),(879,3318029),(880,24483625863555102978187268),(881,229256698241084),(884,3449113),(886,3514649),(887,3547417),(888,136904298627124),(889,3318043),(890,1017933926738911410),(891,154485410471962),(893,3514653),(894,3547421),(895,3252517),(896,109957605916744),(897,3350821),(898,14942159966420623998980),(899,3252519),(900,140204712829024),(901,3350823),(904,3449129),(905,3837138962656104988680),(907,3547433),(908,1769972931565568044),(909,140202632290485),(910,1783483730447679532),(911,14352044320389790793794),(912,1819512527466643500),(913,1842030525603495980),(914,14295474323),(915,3568500365629886830938179358595844207177515012),(917,14499618272979467206722),(918,14794766178158820032578),(920,27917623313),(921,9408839379524223475862),(924,3991983132392807325053001755908692344842821636),(926,1117015861413732437),(927,98966516703367),(928,3350847),(929,80273342496875),(933,999917329072046230),(935,3547457),(936,3252549),(938,22818627669),(940,1589826197356167209),(941,2990417),(942,10920940906132697063460),(945,3449161),(946,216195324652584968),(947,127008962699471),(949,14942340130748496445506),(950,3837359660480806305800),(951,14610298737421724516418),(952,756685010740740136),(953,1026900988382969956),(954,900800198816596040),(955,262470492148165809933201719312),(956,136901345591444),(957,954843394345042004),(960,1148555358832640172),(961,2039989),(963,68725181481013),(965,10920927395334150496294),(967,3449175),(969,3514711),(971,864771401797632064),(972,108202698242201285109817351),(974,1134987379439861884),(975,16912449632),(979,31435650401716857226207240),(981,235851754315793),(982,963850593599782998),(985,76170850058410522416906397),(986,17614238560735380225243086713983975468),(987,3481957),(989,22817710099),(990,1391682112234889245),(992,124259512238227),(993,3481959),(994,631418941461494533986939224198),(996,3991977687542609296293890848450006720660520964),(997,338956964106891144121559469772544548610100),(999,6653432566578965862614287772098630),(1000,122113314269300151913152556),(1001,1035908187637710950),(1003,12416524340),(1004,1387137825308483613),(1005,1008886589873487968),(1006,810728206269186100),(1007,9335034403677772824780),(1008,9408843893572164190248),(1009,7748752016770491247400335016730668),(1011,229256563490869),(1012,15839133777),(1016,229256563998828),(1017,1139536614034833596),(1031,65894427067769522454855813),(1032,1121514519011033236),(1034,140204713115861),(1036,1031448024021803144),(1046,139653413183653),(1048,2039977),(1049,102266125279367),(1050,12544263398417475641350),(1051,136901949825159),(1052,1121518367436087446),(1053,123709488177287),(1054,74959156772283884069601345),(1056,1031442526463713481),(1057,77078282130749907755303060),(1061,136354073264332),(1069,75264118741675602070536359),(1075,8449622214435878797445),(1083,63473212974266446812411151264040591404),(1085,53331213033480),(1088,1148556458747240655),(1096,981897982156210240),(1101,1148519071996018838),(1103,8449568153646822473861),(1105,8486403092793753395252),(1107,7674566190327542120583),(1109,454892702778335240),(1111,1035942826683719814),(1114,136349240836228),(1116,138001461330070),(1118,1711436585125814325),(1125,1035941177416278183),(1134,981901280825409620),(1142,981902380337037398),(1149,124826276812127629019258942),(1155,33249260523574189116170278),(1160,314474552969101674194794111049),(1165,267426484283635819374929559620),(1167,138555177050236),(1169,2576128492272046993798201755557932),(1173,12618036868861838114889),(1174,12618036870511105556559),(1175,2892057),(1176,18858385502),(1177,6510329878),(1178,828761848849604741),(1179,104465954152598),(1180,136354543083726),(1181,1720444885033271358),(1182,1540282755446382614),(1183,1148541614467752086),(1184,1878069770868924493),(1185,140202162405542),(1186,3416421),(1187,51682885550102),(1188,423386198426435592),(1189,35738289143816),(1190,3383639),(1191,3416445),(1192,563009333559427132),(1193,4612235516962065334352),(1194,563017030879158366),(1195,4612235513113774637133),(1196,130857387319462),(1197,140203706269907),(1198,1265559329550417942),(1199,6247244631740855199448113017634822),(1200,108211478896886720404004943),(1201,22817726549),(1202,3383679),(1203,6936791011218812985484),(1204,1144045712428294318),(1205,7969952822025367224453),(1206,7969952822025367494789),(1207,1387144422915194909),(1208,1387154319325175837),(1209,12953518237),(1210,977380080823631924),(1211,977386677893398592),(1212,2892061),(1213,463918596079820822),(1214,125907840344240),(1215,2150158270771006118239079124811820),(1216,136350247157824),(1217,270245118056046618),(1218,209461327659056),(1219,31435650307130815865298952),(1220,136354543026333),(1221,572024230268117086),(1222,140203236507820),(1223,15034155104),(1224,3449141),(1225,140204511576257),(1226,140204511518913),(1227,470472832083651593937569374281),(1228,140200081932438),(1229,140200082030742),(1230,3416405),(1231,127008962617545),(1232,127005539819670),(1233,139103590695108),(1234,9335052406527920095377),(1235,3514721),(1236,21542740062),(1237,97020982920442816758251573),(1238,8523427206229543993549),(1239,8523368657784919367830),(1240,3449173),(1241,3136315825087490269196),(1242,163281503690788),(1243,436900846606368848),(1244,6510215190),(1245,140200082055318),(1246,999917878962102407),(1247,139103322095700),(1248,14056914437307206746182),(1249,139102516789276),(1250,139104060145843),(1251,262470492037476332793191841836),(1252,1148557008570138820),(1253,4686035998008270037021),(1254,959370087072440467),(1255,62870636653085369849487502),(1256,20737433694),(1257,846777897163571333),(1258,32988905897992),(1259,3416373),(1260,2793781),(1261,17114833103),(1262,31435797935134300738854948),(1263,1022439175701061830),(1264,1013431976379195590),(1265,53332018856004),(1266,1031428780621897878),(1267,3137857),(1268,210560839303216),(1269,123709488177345),(1270,3514709),(1271,3383655),(1272,876630),(1273,1022615550694565007523274342422),(1274,139104194699472),(1275,103065538357658600845492284),(1276,89464237222577360865640456),(1277,186922681532467),(1278,140200686035094),(1279,31435650401709160040374280),(1280,8412526037910505988148),(1281,115465033918152339079282710),(1282,869295894495019144),(1283,1040445324516835400),(1284,3121461),(1285,563017027187785757),(1286,3121509),(1287,169882936098876),(1288,563017027657572388),(1289,1017933924859789459),(1290,130855843242033),(1291,572025876515373116),(1292,869295894830612630),(1293,584376917884760118676226982052),(1294,17114456236),(1295,9371954918370892693659),(1296,1031448573777617060),(1297,15101255893),(1298,89467041267314542250369062),(1299,972894631259349128),(1300,4612235486722340978717),(1301,16711876789),(1302,15385147562956551528489),(1303,16711852233),(1304,1531393203801391157),(1305,3407880),(1306,1724930340168548422),(1307,3837359660480806305860),(1308,4686022485558174400572),(1309,31435650401713008532832264),(1310,140204713033950),(1311,999893686014886030),(1312,77077507516114300250071190),(1313,208923115102330),(1314,139100905971886),(1315,136354543165644),(1316,454910297111863301),(1317,7261734054629726982670368962789446),(1318,229256563998780),(1319,563017030140936252),(1320,563017030140821564),(1321,13134635782615975370788),(1322,101167217803412),(1323,1148543812953866408),(1324,12581147876616525348872),(1325,936844940499099784),(1326,139100905914525),(1327,13134545706772720951337),(1328,572024229395677246),(1329,127008962633926),(1330,101167217688724),(1331,137454121795771),(1332,3121495),(1333,292763115253374984),(1334,193520556679237),(1335,27649646686),(1336,23019135070),(1337,436900846740586566),(1338,1013423728363749521),(1339,15973613677),(1340,208915733127228),(1341,123708011643037),(1342,38387896201692564689477661),(1343,1441220604597764125),(1344,1860038328989663302),(1345,118209849376915),(1346,436900845264027708),(1347,125909249663172),(1348,563017027993190429),(1349,1071976571437711533),(1350,140203706269883),(1351,15973613741),(1352,436900845264011312),(1353,16711868629),(1354,1135037963283595468),(1355,563017029335293981),(1356,1445724208050831420),(1357,12545173125541533229092),(1358,9408970011955728621740),(1359,1072113504565287500310502473736),(1360,4612235516959917514800),(1361,1878056575655387177),(1362,120411020517526),(1363,153936527171606),(1364,3579091736498750930966),(1365,53332622778409),(1366,2629769),(1367,328798510952874025),(1368,69218862422775455957721223),(1369,122060220809414),(1370,1531279404348096585),(1371,23690125317),(1372,37783433354955437638303817),(1373,8449626689443103457365),(1374,1711554783766814780),(1375,2040001),(1376,228704928768073),(1377,18791079977),(1378,51682885672982),(1379,12101532542244949114885),(1380,572010484829167686),(1381,1148519071995133975),(1382,76169447907695389121503388),(1383,12101519016052702871593),(1384,8412616116498780954676),(1385,68725181521973),(1386,27917885481),(1387,945824577910268267328631742508),(1388,194069507047477),(1389,37783433305407045442838601),(1390,175933739245630),(1391,27918082142),(1392,68915893008024212008738984),(1393,1842126185061433385),(1394,1031425481885720733),(1395,136901345706132),(1396,3837359660480806289416),(1397,2629913),(1398,140204712902846),(1399,7084360464604760547368),(1400,4686035991410395062301),(1401,563017030879060050),(1402,4612235510914549719069),(1403,126035128867289459990233148),(1404,999917327729533082),(1405,106115557138606),(1406,1878069769795043388),(1407,5704925206),(1408,9298167933275330412680),(1409,3837283095438648590344),(1410,139103590695076),(1411,2531609),(1412,139103321096220),(1413,1787969188669833225),(1414,136901815607429),(1415,828761849185280148),(1416,3481929),(1417,7674624745369370738828),(1418,71333560125763489279221905),(1419,3800421139085892550697),(1420,136901815607460),(1421,92368641007625),(1422,18858385488),(1423,6510215176),(1424,136901949825174),(1425,454903698096013353),(1426,1031441425005715589),(1427,140203706245310),(1428,89464237222577361335427080),(1429,2793753),(1430,1126004373065261210),(1431,15385071003414905135145),(1432,140204713033918),(1433,4575283464424686755886),(1434,1589817402068475933),(1435,122113314269300151913250860),(1436,14943123747737004294150),(1437,9371909852130196578344),(1438,137454121820307),(1439,107598235323386772274356229),(1440,1013430327178879111),(1441,1441187618913329169),(1442,129756332417199),(1443,9335083944373252595860),(1444,75264118773201901591314632),(1445,562997787881807901),(1446,136903627808952),(1447,10920940906132697063462),(1448,13208364209916567248966),(1449,1121520016703504582),(1450,1062975420436652196),(1451,125909249663177),(1452,101167217819798),(1453,136904298897592),(1454,127008962560166),(1455,1013430327178879174),(1456,118761685827731),(1457,109960826789897),(1458,1121514519010779269),(1459,137454121795765),(1460,896320791397974151),(1461,136904298799288),(1462,572025877857714236),(1463,981897982156013608),(1464,5704810518),(1465,109413756452999),(1466,1121512868937465940),(1467,262474421489152474352848510994),(1468,314470321470415540720478142508),(1469,1013428676904648840),(1470,208915598630972),(1471,4612172453921891459101),(1472,2924552),(1473,1139527817538895912),(1474,1148548761763053737),(1475,1013431976446255264),(1476,1013428677844246688),(1477,1013428677844263072),(1478,1148524020201046182),(1479,139105000005820),(1480,127008760733831),(1481,1148544913673625776),(1482,1148524020201070752),(1483,140202632290461),(1484,140204511650014),(1485,1139536064413335652),(1486,4665511347147453021144332090482857),(1487,23689764881),(1488,1130533264211607716),(1489,869294245831606438),(1490,1121513416478687272),(1491,139104865599645),(1492,1139536612960993444),(1493,118210252177586),(1494,131403989008559),(1495,101167217893526),(1496,9335183005970720981142),(1497,11363649245956354228265),(1498,999917878962176135),(1499,13208364209366677250121),(1500,8412688191693260398790),(1501,8301827554674377588872),(1502,13208332683068834390054),(1503,5704810504),(1504,2576175535807002435722125913899073),(1505,117110941851805),(1506,4612235513111626752041),(1507,14093884498192760496175),(1508,116558702747783),(1509,136352864796681),(1510,139101174472878),(1511,981897982156251301),(1512,118209849475135),(1513,1720444885033402430),(1514,17114579116),(1515,140202632134828),(1516,117111814070405),(1517,27985092676),(1518,25703489630),(1519,968389378672681031),(1520,1878047778421571637),(1521,118210252177589),(1522,118209647976595),(1523,69825498669118),(1524,118210453504178),(1525,14429986997),(1526,193522570109019),(1527,8449532134196792926344),(1528,106115490029732),(1529,572010485298929726),(1530,9408956492909435797708),(1531,7895661374394757357609),(1532,76473745609631424151191720),(1533,13245230641827243393032),(1534,136354408882380),(1535,1139547059596730569),(1536,1139547610426417365),(1537,1387164214124494853),(1538,139104865656928),(1539,62871559003799854209179781),(1540,1148524020469465248),(1541,106115624247446),(1542,3800421139085892329494),(1543,114361021358189),(1544,136353871487108),(1545,1720444884831576111),(1546,27985092675),(1547,106115624304785),(1548,1148544913740849359),(1549,27985109077),(1550,37480722203628425615786028),(1551,28791529569),(1552,1265581320789745743),(1553,999917329072070806),(1554,17114833118),(1556,14020966716623857090605),(1557,136354073288905),(1558,31435797944143150066507784),(1559,10920940922624901677063),(1560,1878069768117198884),(1561,1062972121566273712),(1562,18790817797),(1563,12545047036299053801550),(1564,17114652897),(1565,108210667240147478123126831),(1566,140203236393136),(1567,13134568226422474448964),(1568,129756332138641),(1570,113812943798447),(1571,567040921078029975302104744073),(1572,118210252128422),(1573,139103590383803),(1574,1724948480633724969),(1575,572025878663118910),(1576,140203236507838),(1577,1071986467176579217),(1578,1148544913740849353),(1579,37783433323421443952320585),(1580,99135754568063921825587208),(1581,12101532530700077023273),(1582,14094897809210108289103),(1583,14020088513049668231213),(1584,1441221708136063035),(1585,8818579599613415014568),(1586,108312969494662),(1587,12101532540045925842961),(1588,1008921229388414992),(1589,12101951378110745747497),(1590,1148555359436914878),(1591,89464348029153588610981929),(1592,10367538570177045381128),(1593,468400752277356552),(1594,140203236311206),(1595,14094897809208564785231),(1597,623989487689483388551901184148),(1598,12483698833),(1599,1148557004878749853),(1600,38388006895679900658032681),(1601,981902929958609095),(1602,14021056788617746849869),(1603,18791079953),(1604,269902968788186869195566759980),(1606,13960085613),(1607,9334908288592877338781),(1608,23623114831),(1609,14905446628855839596585),(1610,572010484829069353),(1611,15503999151),(1612,106115490029744),(1614,136903492632640),(1615,74961075566961964667256977),(1616,35738288988177),(1617,153948272525353),(1618,1139548157161939118),(1619,572025878663061564),(1620,139102180974737),(1621,1148554809681100897),(1622,1148548762367148230),(1623,122408425186410819356295234),(1624,2576128492272046993798198600974340),(1625,3375112),(1626,140202162454709),(1628,193520556679185),(1629,12953534641),(1631,208924054626412),(1632,972895731106570441),(1633,972891882211819653),(1634,68916741666351189388239046),(1635,972894630655205523),(1636,8191286718314249896081),(1637,53332622876754),(1640,16711868617),(1641,1720444885033402462),(1642,140203706155153),(1643,436900846270750761),(1645,936844940499099788),(1646,11274813480),(1647,7859141737249454276765),(1648,6493974569610130817159),(1649,17114456257),(1651,108211847827263496127111209),(1652,1144051208844984392),(1653,107599010100150317097787465),(1654,623989487504750198048697680005),(1655,140204377366732),(1656,186923755413509),(1657,13208945174268498165798),(1658,8449626715836416032917),(1659,14020088513050138124341),(1660,1076486768202145926),(1661,1585320401457192977),(1662,118210721669252),(1663,1013428677307343008),(1666,25995041442042112378978308),(1667,563003286044172348),(1669,140201625723056),(1670,62870636653085369849487496),(1671,125909249466541),(1672,1121527164602957921),(1674,129757876101316),(1675,92369111253032),(1676,972895731307823254),(1677,7859128219301800099880),(1678,16710983744),(1679,186923755413577),(1680,12618036868861838041110),(1681,8486371573100229017768),(1683,56826646987983072070380302455825514500),(1684,272378244514564324466885181462),(1685,136903627710648),(1686,22079512644),(1687,1148539963119648940),(1688,107598382910852910686052425),(1689,869299194305118383),(1690,1040457422299799716),(1691,1035925232349929606),(1692,129757473218736),(1693,1540353673946374166),(1694,8449437547608159789189),(1695,972895731307823239),(1697,37782769078483210838769672),(1698,186923352809557),(1699,1126026915805282482),(1700,1139547059798057166),(1701,4612068869479248314397),(1702,140202632265903),(1703,1062963875161890992),(1704,1148544913740783817),(1705,140202833731774),(1706,8449626707038980866180),(1707,69521204585161854402232454),(1708,8449581680390569533588),(1709,8523409190731657060485),(1710,17114456254),(1711,139104865657038),(1712,1031444175731146949),(1713,13134550210372281212969),(1714,17114833071),(1715,31435797993673398306619428),(1716,188022797295683),(1717,53332622893141),(1718,13208945174268498165830),(1719,16711950551),(1720,1148541614534819985),(1721,1121518367436087431),(1722,423386197755600918),(1723,810733704968315012),(1725,153936527015953),(1726,1387177408264028189),(1727,1130525566757953671),(1728,76473782525558396882952228),(1729,1071986467646464175),(1730,127008962543780),(1731,3726535066004918345736),(1732,140203706155199),(1733,140204712960188),(1734,62871706577752443885592712),(1735,7563957791726800871560),(1736,1441221704109383721),(1738,139103590383780),(1740,569519521424225367597751271558),(1744,8449559153044570308740),(1745,125907236135081),(1746,9335083942723515293860),(1747,32040297616812779986280454),(1748,98967322140813),(1749,140199679279254),(1751,125906229469332),(1752,1441220604597878837),(1753,1148517422661345425),(1754,1441187617906696221),(1755,16711950549),(1756,572025879401341022),(1757,887308094182588581),(1759,959366236768223379),(1760,14362878038),(1761,572010484829167638),(1762,1711437685778194461),(1765,4612235510914549817373),(1766,972891882211803271),(1767,235303877951596),(1768,107598235323386772274618404),(1769,101166815166614),(1770,101166815191190),(1771,1040457422434017446),(1772,18790817809),(1773,140204712763580),(1774,1031442526463664276),(1775,104465551376519),(1777,1148554260462125260),(1779,1387177408263913501),(1780,1126026365982359730),(1781,14093884498193632993367),(1782,1121501865969254464),(1783,1540287703718486023),(1784,127006345150599),(1785,188022327394323),(1786,1540287703248609299),(1789,108202919607636519910301769),(1790,136904633532480),(1791,562985691106279432),(1792,1265567026332999721),(1793,12618036865013211799574),(1794,21104029996757999467943174895263260718),(1795,12988021090697735634960),(1798,896314743211597958),(1799,1711436586065338413),(1800,999917878961578119),(1803,2576128491667288936085707345477676),(1804,169328817692725),(1806,8412679160296561352741),(1808,130855843766437),(1809,178283314408939000453610389508),(1811,139104865755342),(1812,122060287959187),(1813,1139536614907257008),(1814,435582533303409925842092692381444505698345),(1815,1387164214124494889),(1817,6510157841),(1818,119687567288493311217205314),(1819,136900741767318),(1821,1022421581635739802),(1823,2150190453584401461496005454520324),(1824,112713432170669),(1827,138553499181212),(1829,954875284611965077),(1830,46734143684649),(1831,8707894651362471149736),(1832,1035941177416278159),(1833,106115221553312),(1834,1387177408666705956),(1835,14093884496543895789647),(1836,15385039467770274086965),(1837,1531279404750774345),(1838,12618144960200965808201),(1839,2150098845719447346883892655210500),(1840,193520556679241),(1841,102761867890066411646664708),(1845,1842020080779714564),(1846,923334141616988300),(1847,14905541226988472623148),(1848,67102983902946036691419280),(1849,15385147574503235821645),(1850,1711436583313973308),(1851,923334141617086609),(1852,954875284611965065),(1853,153937466695687),(1854,17114833121),(1855,1012738319093439253098075930628),(1856,17114833127),(1857,14020088513049668362285),(1858,1711473419906539573),(1859,11363649248705133223965),(1861,1387164214929825837),(1867,869295895099048086),(1868,1387144422915153961),(1872,1139536056761974812),(1873,1139520663330553884),(1874,139103590449316),(1876,140204511649982),(1878,139105067114692),(1881,981897982156111924),(1882,104465954029703),(1885,140200082030758),(1888,1148541613527924911),(1892,124807321944230),(1893,14905446628856040955950),(1894,6198808639032118452264),(1896,13134550211474074664996),(1897,125907840344228),(1900,95669055627419),(1901,125906699329705),(1902,1148554259522642124),(1904,1564844),(1908,127005137092758),(1913,123155436830816),(1914,8191138089630942077078),(1915,869299194305134752),(1917,896317492863058052),(1918,16644235396),(1920,69825498636373),(1921,886396504000112941366606348311),(1922,8301989711202689261700),(1923,169337474687012),(1924,97868280283286),(1926,12581165904211053289513),(1927,6247244621162532862840330309050374),(1928,3726634162790181806121),(1929,140204712665272),(1933,136902083084328),(1934,1139537714687410376),(1936,1031448572972146821),(1938,1139536613296578748),(1943,18858287186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc443785891955 0x1bc4530886e905f 0xd9a41fc0c50cf2 0x25040fc89651826) (w 0x1ebc3d287a30e9e 0x16d4431886510ea 0x19e433684fb10d6 0x2a3c77041f9818a)) (q (w 0x22c42eb8ab29163 0x15740fc859b08ea 0xcc441f85590ac6 0x21f433286f110de) (w 0x7e62d58871105e 0x156423a8a771b71 0x176403384f515d2 0x31244228a01015e))) (q (q (w 0x21bc0fc883101fa 0x21f433286670de2 0x2b4406285ab105e 0x16ac32e84fb10d6) (w 0x7e6434866d07ea 0x17fc55984291195 0x2de421d43f58cc2 0x10ee33c8adb156a)) (q (w 0xfd421d84a10cd5 0xd3450b81fd05d6 0xabc15883311dc2 0xfd6352869101fa) (w 0xfd221dc9411581 0x10ec5e085590aba 0x19b443284bb0a16 0x218c378886f10d2)))) (q (q (q (w 0x3142d688710b6a 0x265a1fac1f910e6 0x158401c893b0662 0xfd4435867110da) (w 0x1bc4437886510ea 0x7e44398869018a 0xb3c19343f590e2 0x39341608844859f)) (q (w 0x21b427d886b15a2 0x17a433683f5059e 0x7e4439886910e2 0x166c0d987fe859f) (w 0x2c443d2860118ce 0x12943c2899d1572 0x1bc4437867b1cb6 0xefc51b41b3818a))) (q (q (w 0x393442243f588ee 0x6ce2f481b30baf 0x16521f5c3eb177d 0x2b3c2b58b110f52) (w 0x1e6c1f582c1108a 0x10ec1fa81b30e5a 0x135c27d886b15a2 0x21bc336886510ea)) (q (w 0x21c42f480c50de2 0x6ce0fc887310d2 0x10ee3af89ef0459 0x2b1c02a85fb02fd) (w 0x219421d847107ee 0x21bc2f483f50b52 0x180c48d417f8de2 0x12a4539443b88f6))))) (q (q (q (q (w 0x1c0c0bf456b8ab6 0x21d41fa843b083a 0x15ac2f485a910ca 0x5fe378886f018a) (w 0x16543b682490f45 0x17a42d4855f08ee 0x1e443e1822c8493 0x37d458584d88bb3)) (q (w 0x10743b78e6b0bb2 0x5fc1c883990492 0x31443288750ad6 0x228c2ecc6f110de) (w 0x21c40d9886d0bf7 0x6ce0fc887310d2 0x7e443985fb10d1 0x175c13681a08bf7))) (q (q (w 0x278c23a847f0ffe 0x21b427d886b15a2 0x19b416781b30bf6 0x21a443886f110de) (w 0x16520d0c1f910e6 0x2c443d28acf17be 0x3ac2638785133a 0x323461f41b396e2)) (q (w 0x9b426387850f6e 0x11fc3ff81b3108a 0x21ac56889e308ea 0x1bc4437866d09f6) (w 0x21cc43488710bd2 0x6860d0866903f2 0x329c2b080390d59 0x9242b5817f0073)))) (q (q (q (w 0x17a421d886510ea 0x314378886f0b52 0x6ce5068c3e82ff 0x228c434817f10e1) (w 0x7e443981a110da 0x15ac01c85d882ff 0x31443288750492 0x21b445186f110de)) (q (w 0xe440fc88730342 0xe6434887102fe 0x1b94543865f13e5 0x17b45538d611d66) (w 0xd5c4228a570b06 0x2fec6fd417f9062 0x1acc6d5861f0346 0x197c33385a702da))) (q (q (w 0x2a1c03385ed0b8e 0x358475988450c1a 0xd5c6ae85831062 0x2b0a0bfc17f01d6) (w 0xccc0b841a18dca 0x11dc0d0894d11f6 0x17b46408a3b1222 0x219443a884500ce)) (q (w 0x15842da8863018a 0x29820b8c6f110de 0x1bc443789e50662 0x68616080c50cf2) (w 0x63c3ff826d00e1 0x3cc55487dd08fe 0x15840d080eb01f2 0x5c416086f110de)))))) (q (q (q (q (q (w 0x228c285817f10fa 0x1bc4434866d09ae 0x1c601c81f910e6 0x98c2238e7903d1) (w 0x375471b81891b46 0xe40fc82c101fa 0x19b4038886d09f6 0x98c056864e82e3)) (q (w 0x16241bc8bd70c1e 0x5c4038886d0072 0x2f5c3078c40815b 0x2de20b8c58906f2) (w 0x1a9c50b82eb05f6 0x21f45e0855d0f96 0x11ec23f87ff02e2 0x19c2f6876d08ea))) (q (q (w 0x21a443280ad108a 0x16d443186f110de 0xe42d781f910e6 0x1c443684fb10d6) (w 0x20d201cc0c50cda 0x166c3d280ad933a 0x3141f383ea818b 0x13ec43583bf078a)) (q (w 0x21d4378886f0cda 0x21cc038886d0072 0xc9a01cc86903f2 0xf942808975097a) (w 0x1bc4437866d0072 0x1c60448b128073 0x166a062ca1f0289 0x1a4a0b8c2fd0c72)))) (q (q (q (w 0x21e20bfc591086a 0x338c02640398072 0x62602e83fa809b 0x2b820d0c46b1ca1) (w 0x7e61358317080e 0xe2124c6791451 0x125c5ce42cf95f6 0xc5e18b8038864f)) (q (w 0x9e21bccbf711a5 0x16145fa42798c52 0xfae4d68890877f 0x23821fdc8430071) (w 0x272a21dc8f107fe 0xac6aa44478ac2 0x141c1d48d591442 0xdb61b687b2897b))) (q (q (w 0x4222c2c6410ba1 0x35f22c8cd7d160e 0x2de42f942d985b2 0x17463de8de68b6b) (w 0x102a2ebc303141d 0x129c1ac45d987a2 0x17ee6488c3686b3 0x11be0a4846f0289)) (q (w 0x2f5215bc2b70071 0x2b3450c46418aea 0x197619e8c0b0566 0x1692338c2671c81) (w 0xfc15946f18a3e 0xe1c20547038082 0x1cb607f80f719fa 0x3400783850815))))) (q (q (q (q (w 0x1214396856d1906 0x15b4641479189fa 0x1e6e27e80f716c2 0xe238dc71b0071) (w 0x2f0c01c47a997d6 0x1ef665280388f67 0x9023e1ca5b1799 0xcda049c1b90126)) (q (w 0x82414847cb8e76 0x12043ad86068fbb 0x7c2134481886a 0x1c6638c87ca8c0f) (w 0x3c123adc39f0e99 0x97c14547cb805e 0x1fec3fb86d50f1e 0x2fe478e425f9bd6))) (q (q (w 0x11dc66b47ff9802 0x20be6c88e2d138e 0x20bc41fc2e71c31 0x1ebc74c8e6117da) (w 0x1bb437789d70e9a 0x19c417c1090dce 0x364476585b29087 0x211645b88428b67)) (q (w 0x140421d4863923a 0x217c43188cf0aa2 0x30c01c88310cda 0x15462d5832f1252) (w 0x1344265852f1679 0x10fc07983b5179e 0x1824327802f18ca 0x20c42c2862b0b82)))) (q (q (q (w 0xbe2d58d110186 0x142a265ca13001d 0xecc1d680090dea 0x18340fd84cb070a) (w 0x325c2c7802f0c1e 0xbe2d58d110c56 0xf5c16e84cd0a15 0xbe2d5858f005e)) (q (w 0x12bc4b28deb11a5 0x1a3467b866b0fca 0x240fd86790dea 0x2a1c300860f0022) (w 0xbc68a8d851aaa 0x18ac64b832f0c3e 0x2b4c2d58d111062 0x207a017c0c30072))) (q (q (w 0x97c12480b302a2 0x127c16e8b91008e 0x31940b68011087e 0x1704304864f0432) (w 0x2d7430783bb0b7e 0xa0c14082a303f6 0x163c337802f04e6 0x18ac64b832f0c3e)) (q (w 0x3444418858505ee 0x30c01c8ad30b56 0x1e92017c66d0aa2 0x1ffa023c5951862) (w 0xbe061802f1062 0x183414086f50011 0x86672781fb0332 0x6542df82e30541))))))) (q (q (q (q (q (q (w 0x142c55d82190c1e 0x221464b80c30cda 0x225c78e88950cf2 0x163c55f85ab065e) (w 0x8662d58d110c56 0x158457a8539102d 0x18ac1f584fb110e 0x225433c80391a22)) (q (w 0x16ac19788971802 0x20c406182190cda 0x13c210ccabf005e 0x375c1e984b3054e) (w 0x12f2124c5011a56 0x26744b18885095e 0x9244438deb0fea 0x2fe44cf88951122))) (q (q (w 0x18ac44b88310432 0x187c061832f157e 0xbe01785ab1a22 0x19e41488a090d29) (w 0x195467b421985ee 0x1fb42e0828d0c02 0x1e244f6816d0daa 0xbdc25184c30d9a)) (q (w 0x97e48f88fe8493 0x1ffa151c00311c9 0x33b440442e38186 0x1fbc410874f1686) (w 0x36a40108cf714d6 0x36146aa860102da 0x19e403384cd1a2a 0x222448088c305ee)))) (q (q (q (w 0xe4282850710a6 0x16ac1978abf0186 0x24021ebc2e304be 0x86601c88890432) (w 0x52c004846b14c5 0x1a3429643eb8a6a 0x16741f583290aae 0x3b8406185ab0b46)) (q (w 0x5b40fd821909fe 0x355454386010c1e 0x2afc0618d151b0a 0x97c2d58c97065e) (w 0xa8210cc3d705c6 0x351a150c5c10f96 0x4da197c68d0a42 0x12e42ab8a6705ae))) (q (q (w 0x1c06885a3065e 0x7ec72583b50502 0x1124150860f0c1a 0x325c061850909fe) (w 0x2392068c2e30b56 0x22242d588d50492 0xe3455f83d701a2 0xe4171825f0432)) (q (w 0x2f8456a41378186 0xbdc09b85011186 0x344429888911aa 0xe41eb8219071a) (w 0xb8c12f8abf0186 0xbe418802f0cda 0x138a068c133117d 0x12ac365413794e2))))) (q (q (q (q (w 0x92617d87228433 0x239c469859f1181 0x167c44142a1847a 0xa4216bc88b110a) (w 0xa1c51942e393ae 0x28b43a3432f80ce 0xf5e2c384f4876b 0x3ad203ec07d0071)) (q (w 0x14044c743eb8686 0x235221fc59f1186 0xbc47a843f1526 0xc56983f8887f) (w 0x10fc47281c111aa 0x33dc30f8a1487f3 0x28bc1fc444994fe 0x169c6b343f99186))) (q (q (w 0xeec6d385e304ea 0x31bc2e48acf00ae 0x5dc03381cf0346 0x3b435f40578bde) (w 0x15c1cc81051cf6 0x1b9c387876102e6 0x5dc47c88a50b92 0xb8c03388e50bde)) (q (w 0xd4412f82f702ee 0x239447a859f11aa 0xfe41f2802f087e 0x2afc44440578382) (w 0x20c4429405780ae 0x1e0c01c405780ae 0x234a02bc05704eb 0x167c46840d181a2)))) (q (q (q (w 0xa821fcc861121a 0x211a21fc039006e 0xafc56982d785ae 0x10fc48f80d10072) (w 0x36dc3c1866f0582 0x15c2748057005e 0x257a02bc0571ade 0x10fe09c833513a2)) (q (w 0x11ae2b083c305ee 0x221a163c2c70071 0x33e5698897019e 0x127e2ca8e61195d) (w 0x167c47044b98b66 0x204a25ec90b10be 0x9dc2ac896f0d0e 0x1e9465480f10b2a))) (q (q (w 0x17402a84750daa 0x278c3c4899d0ffa 0x347c5b88e33177e 0x167c424839509ae) (w 0x3a0442183f88997 0x27c426588a910aa 0x13ec16b805709ae 0x19bc15f88310cda)) (q (w 0xfe601787830072 0x132e29d854f11b9 0x27e427a8c1f0e29 0x179433281a3054e) (w 0x132c31583d91a22 0x213c0338d87103a 0x15c25e83f911ae 0x20c433684fb05ae)))))) (q (q (q (q (q (w 0x1e0c01c866f057e 0x19941eb43f9805e 0xf645038d11054e 0x15c33784d70c56) (w 0x165432d875887af 0x27b42fd43d99996 0xa4439b8ad90dda 0x32a440144bd85ca)) (q (w 0x10bc19884411942 0x12f435186851172 0x3f40bb8ee90c26 0x10bc3088d80897b) (w 0x2acc31b86610942 0xf642ac84bd015e 0x21340bb84d713e2 0x13ec16b88bf118a))) (q (q (w 0x19bc15f88310cda 0x15c01787830072 0x2be1fc88cf07ae 0xf5e46780371181) (w 0x361c1ecc54d103d 0x2144473819b00ce 0x1e0c01c802f006e 0xe21fcc66f1062)) (q (w 0x2254418885f10c6 0x142c3c183d707f2 0xafc057866d0b1e 0x24a225ec0570cde) (w 0xf5c1fc84bd08c6 0x15c2c780af0a16 0x3cba057c66d0f06 0xf5e45581090cb6)))) (q (q (q (w 0x1cdc2d987051c5d 0x269c2fd43f98e9a 0xfe437689ed097b 0x23cc1eb805b00a6) (w 0x2284469819b1d02 0xdc11e89f111ce 0x2bc51785010876 0x1e0c01c8057005e)) (q (w 0x2be337866d1062 0x31bc6d884b903dd 0x1b443a687af1caa 0x1bac37686ef13ae) (w 0x17bc0338d430dce 0x230403389d487af 0xbdc56988d3145e 0xbc4288e1d0336))) (q (q (w 0xe4057866f1062 0xcbc45f419b8f06 0xbdc56988d7109e 0x66c27d850105ae) (w 0xafc3368831005e 0x1e0c01c80af0cde 0xb5e23180568337 0xb8c3d287f50fc5)) (q (w 0x158433c82f7178a 0x36e2171c03902ee 0x128c06789b7074e 0x33e2b086a509ae) (w 0x235c197ca2f1189 0xbc2e4897705c6 0xafc057819b019e 0x1e0c01c866d0cde))))) (q (q (q (q (w 0xbdc52742e380ae 0xe9e2b086790072 0x1d7c38b80a306d5 0x39ac26f40a38ed2) (w 0x6f43ea87970026 0x17244b2836b0c4a 0x94a0dec87f0ac2 0x1d7472a8cfb18be)) (q (w 0x1c3439787a318de 0x28c62c81bd0fca 0x205c0bb85ef0e4a 0x19c1d3888b111e) (w 0x2bd401782e30266 0x66c06786790ac2 0xe433782bf015e 0x2132051c0570f06))) (q (q (w 0x213c4238a2f08d6 0xbc42c884910aa 0x2bc0cd80cf1062 0x1e0c01c866f057e) (w 0x225a051c0a300ae 0x3952067c05708c6 0xf5c084413393ae 0x5dc51788d100ce)) (q (w 0x243447188bb1242 0x2b4c418802f10c2 0x33c05787830072 0x15c33782bf0146) (w 0x279c49d402f85ae 0x1cb44d740579b62 0x9fc06c829c8147 0x33e4d386c2815f)))) (q (q (q (w 0x1bb44a7874d1851 0x23520cdc2fb0dce 0xf3c01e41bd8546 0x94e5298cf6807b) (w 0xa8e4268395109d 0x217a16bc0090711 0xe9e42382e39d9a 0x2ec05a8213011d)) (q (w 0x2d61bc88e6811f 0xb5a109c99d07e5 0x13ec46042d7801a 0x1d6c53f43798a0e) (w 0x140442843f385fa 0x140446943f9909a 0x221a1bcc379117e 0xe443b74463957e))) (q (q (w 0x2b4c469446b8d82 0x1edc3f782528973 0xbdc14587350daa 0xa2e33c8aa084a7) (w 0x8d40f8861d1a71 0x125c6628a9512d2 0x290433185fc8997 0x215c4bd802f01d6)) (q (w 0xd4c0df44d1805e 0x1dc414182af0562 0x31f400e44df9a2e 0x14b62d880388a43) (w 0x14be3fe8b1b130d 0xe22a8c2c51729 0x2e2c5b742c5858a 0x64c18982968b0b)))))))) (q (q (q (q (q (q (q (w 0x14ec2d08b6e852f 0x9bc6c6459d8a9e 0x162c3f0415d82ba 0x16c64e980388b47) (w 0x13522f2c58b1991 0x2afc42e44d58cc2 0x131c53682d48c13 0x10c457461390b2)) (q (w 0x68404489cf0166 0x2ce5be86388087 0x217230ec33115d9 0x2172312c857005e) (w 0x37c01c462b8a12 0x1a441d382f70c6f 0x358468a466b908e 0x360c35946858c16))) (q (q (w 0x2b4c423468d8c62 0x213c37acabf0d9b 0x1cb62c48bd48e0b 0x2d22382c70504e9) (w 0xbc3828a2f0b12 0x1fbc53c4705883e 0x1d6655f884705ee 0x7dc76985ff1bd1)) (q (w 0x9cc15a885b1196 0x1b54148828d02da 0x156409c83310eb2 0xbc07e8d191072) (w 0x218417b8423083e 0x2afc423885f0e0a 0x213a0fbc4fb095a 0x2afc42381f715a6)))) (q (q (q (w 0x28ac01c41f790be 0x1bbc4ce84bc8847 0x1fec3fa87f9040a 0xbec1758b790d56) (w 0x2f8a102c679142e 0x32bc10283310576 0x13ec4278bc10aba 0x21840fb80390846)) (q (w 0x217c42c88490e0a 0x2afc423802f10ae 0x5471141f78862 0x40c08480bf006a) (w 0x1bbc37e81250242 0x2cec15d89ba840b 0x108e081859501d6 0x1d243a686e9134e))) (q (q (w 0xd8c19888368bff 0x211c3358d1b0bfe 0x1de2382c039157e 0x54360475981d6) (w 0x49407780ed1c6a 0x1bec08181090b2a 0x1f9c36186e70f4a 0xbdc3f386e68eb7)) (q (w 0x1d6c2a588128f07 0xbdc21888591092 0x217c13a8abf108e 0x2bba3e5c1f710a2) (w 0x1e943c486ef0846 0x214455f8963133a 0x7dc3e5884f0847 0x2c8401c41f790be))))) (q (q (q (q (w 0xd8c19885828f97 0x19ac42380390bfe 0x1f56211884f157e 0x398465c82050fdd) (w 0x8163a387a502e2 0x1f543ad87e7082e 0x212428a85391026 0x19ac428884710b2)) (q (w 0x105e55f8423109e 0x1d6c3f384190409 0x53c093814c840b 0x1dc404e8357024f) (w 0x81440980dd01ae 0x162c22888591092 0x53c16d811a81bb 0x2742ff83630662))) (q (q (w 0xe406f8d1b01b2 0x105c5b7858b01ba 0x213c3358851108e 0x1c1204ecabf0846) (w 0x108c42788470f06 0x329c43040dd957e 0x40c075809d01bf 0x108c427866b01ba)) (q (w 0x341204ecabf10a2 0x3762ca8ccb156e 0x12343a78add016d 0x12cc2608b6f0f12) (w 0x3742ac84f50942 0x2f245b98041008a 0x2d645d781bf0066 0x2c8415d827b0662)))) (q (q (q (w 0x135c423802f1092 0x2afc4278aef013a 0xfe471987fd01d6 0x27433684fb09ae) (w 0x1fc2019c85f03ee 0x11dc373819b1912 0x40c32984a50546 0xcc57f8b711372)) (q (w 0x2afc42388591092 0x213c26b83f90a02 0x7dc04e866d09f6 0x11ec4f1403390be) (w 0xfe44278033071e 0x27426b866d09f6 0x2f52019c1f710be 0x27615d827b161e))) (q (q (w 0x2dba05bc0fd0ef1 0x2bba06ecd5d0b06 0xcc42f8abf016e 0x161c5b740b7909e) (w 0x17a429742058a3e 0x8c0148b0110aa 0x3ac07a87710766 0x81441c8d731692)) (q (w 0x163c0178857109a 0x2dc408838d03ee 0x3343e040238066 0x35cc22787711906) (w 0xeac2d682051072 0x2dc40880231bba 0x8e01981f7005e 0xe42c582f701bd)))))) (q (q (q (q (q (w 0x1ebc37781070eb2 0x2afc423804f0b2a 0x119c28384130ab2 0x9fc01c402988c2) (w 0xcc014885e816f 0x147c5b7802310a2 0x341c539402983ee 0xf043ac8136819b)) (q (w 0xe40178857109a 0x156417b80cc84ff 0xa442683c104fe 0xcc55f884710be) (w 0xbc42b802310a2 0x1e0c08440298ab2 0x7fc4bf828c819b 0x9fe1b18369044e))) (q (q (w 0x24ca16dc67b149d 0x156415d8a6501d6 0xa442786f50072 0x2542014c03310be) (w 0x213a1fcc60308fa 0x104e5b784230a72 0x329c43083571ab9 0x104c55f884705ee)) (q (w 0x8c428885f03ee 0x27459d89328827 0xa420980390eb2 0x372014c0330046) (w 0xe9c42880df06ae 0x217c0fb80230052 0x2c3401c4023957e 0xce1ab85828053)))) (q (q (q (w 0x2763c487ef1579 0x27604e86fd0249 0xe206ec31f0071 0xa6c01c40df830a) (w 0x7de49a8038830b 0xe214dc9370071 0xaec01c42998532 0xc4e18980388577)) (q (w 0xe214ec29d0071 0x259c01c429f853e 0x38e14280e2863f 0xe206dc0db0071) (w 0x36401c40d581aa 0x386070803881b3 0xe214ac2950071 0x9ec01c418b8316))) (q (q (w 0xc3e187803884f7 0xe20c6c18d0071 0x65c01c41938326 0xb2e14282ca832f) (w 0xca20ccc2850331 0xa4c01c4329850a 0xc8e19180388527 0xe2190c3210071)) (q (w 0x2c6401c43a7884a 0x105e53280388827 0xe2186c30d0071 0x27f401c442395ce) (w 0x113e5878038884b 0xe2233ca450071 0xa141964501975e 0x14be5f28038865b))))) (q (q (q (q (w 0xe22ffcc0b0071 0x326401c466b97e2 0x1c164b680388deb 0xe23acccdf0071) (w 0x2e5401c475b906e 0x1de665a80388ee3 0xe23e0cae50071 0x36fc01c47d59a7a)) (q (w 0x1f8e1428da08fc3 0xe23f2cdaf0071 0x36cc01c47f194aa 0x20261428dba8fff) (w 0xe2073c28501cd 0x348c01c45e78bce 0x20de5d880389023 0xe213ec27d0071))) (q (q (w 0x27c01c48399db6 0x216e7908038813f 0xe201bc285006d 0x171401c48639436) (w 0x219659280388b8b 0x3552183c3070071 0xa142ea4869850a 0x21ae1428d768bab)) (q (w 0xe2436cb670071 0x331c01c42b98572 0x21c64e6803890df 0xe2061c0c30071) (w 0x343c01c421d843a 0x45e08b803890e7 0x1cfa25bc285096d 0x227c01c473f850a)))) (q (q (q (w 0x21e65d1803890eb 0x311a43ecb590071 0x2bc01c4891850a 0x7e60fc8038815f) (w 0xe2013c285004d 0xa5c01c42858aa2 0xe744fd8c028073 0xe760b78290852f)) (q (w 0x9222a8cead171d 0x1104425424985d6 0x2e7c2ca489f8a3e 0x22cc49886ca9147) (w 0x194c6e548ab8392 0x3c07a868e915f 0x181a07ac53d0a62 0x1036269840d1c22))) (q (q (w 0x12b4206896b084d 0x3d427e883b079a 0x35bc49c8573092e 0x3b4c2b6800881eb) (w 0x8627e88670042 0x103629985431905 0x134e344857f0d61 0x28c21ffc00307fd)) (q (w 0x23c22bfc9d7133a 0xf6617b82f507b2 0x1a5a303c6e30e8d 0x269c24f486785ee) (w 0x181c2d988670fda 0xeda303c2f70cf2 0x84432343b78962 0x36d431346479662))))))) (q (q (q (q (q (q (w 0x221a313c3631b22 0x56c18348679b82 0xf661ec8886860f 0xf6a443c3030fcd) (w 0xf6e2aa84890c16 0x249c4928447104d 0x111e31f86b1145e 0x2d540ee81d50561)) (q (w 0x19b447741d5888e 0x111c0ea898e888f 0x21ac06384f3092e 0x356400f80e300f2) (w 0x12bc28f85370a46 0x125c24d848707b6 0xea4208840b0882 0x38e29b83da818f))) (q (q (w 0x1e20eac8410a92 0x22440b18d59003e 0xea409a83270b4a 0x1932193c819092e) (w 0x3562058c5a50162 0xea403a801f1122 0x13ce0ed81988913 0x1742420c0fd1845)) (q (w 0x42435ced302da 0x3b4c25d886b0b12 0x3d40ea851f0aaa 0x21043368925104e) (w 0xf8a0eac0f503aa 0x22f220fc41f133e 0x1b5432487ef0c02 0x224c0cc8de703b6)))) (q (q (q (w 0x391c23483271c42 0x355c1f184010912 0x209c0ea80c70752 0x351a0edc92502da) (w 0x12bc2918d591c1a 0x76c1e7893907b6 0x76e0ea80c7083e 0x355c71084f30c91)) (q (w 0xdc615802b08d2 0x14dc5a3860b1abe 0x23bc06383a903b6 0x2e14493402b83aa) (w 0x1e430082430516 0xc9c449864d0162 0x10042448e4708d2 0x355c09a83e3124a))) (q (q (w 0xac69a8ea50b8e 0x28bc0ea80c70752 0x2d5c40c85548057 0x2d1c013866500de) (w 0x1439f84b71ab2 0x2ac2013c3a90056 0xb5c3f18389090e 0x1762015c3a90962)) (q (w 0x22d2058c00d090e 0x126c03c81dd09ce 0xe2c208840b1442 0xac6ac80d7070e) (w 0x9c2a585390162 0x12240e2402b8752 0xea401385390056 0x2c442d8426804f))))) (q (q (q (q (w 0x356429c866505ae 0x9c43786370a96 0x125c1ed402b8752 0xe1c21084270816) (w 0xac1d4802710de 0x2c42478dcc8057 0x216c332870480f3 0xea403c802a8163)) (q (w 0x3bea015c0270162 0x199c6ac85c7052a 0xea4013886f0162 0x254a03cc02b095e) (w 0x23f449386790ac2 0x18fc3588447124a 0x14dc29880790c02 0x2ed46e684750a46))) (q (q (w 0x147c43780b1085a 0xac25783a9004e 0x2c746ec40798cda 0x3a447e880d018f) (w 0x14c433680790822 0x10b46e6849b08ea 0x9c43780b10056 0x31c42e40798752)) (q (w 0xa5427388fd101a 0x126c03c8a21031a 0x10b46ac8dcd08ea 0x2c40158531095e) (w 0x9e1d4802710de 0x29fa015c54d01c5 0x9ac4be40798486 0x10401f82b48163)))) (q (q (q (w 0x12c5b440c7881e 0x183c0c985c68097 0x1914236802a81c7 0xea430585491392) (w 0x642015c0270a06 0xca459640e98b16 0x147c292852b0f02 0x7161a786890a72)) (q (w 0x19e44c58c0f12a9 0x4d4317819083ab 0x31e02580c6826b 0x31a09ac13507c5) (w 0x199c1d480e31dc2 0x36445a41919442 0x1f820edc7e50bce 0x22d4057812d1dfa))) (q (q (w 0x160c2aa40af8d22 0x20342b08c9f124e 0x2d0c2ca83310486 0x1d3c4d3836306d2) (w 0xb9434d87ef0fda 0x2bc00380e1053a 0xf944bb81db10ba 0x38c27c88ef0976)) (q (w 0x18043338ed30d22 0x141c47e81910b8e 0x28841d480270a06 0x17fc4328efc800f) (w 0x1c096c21d056e 0x133a003c0270a0e 0x2e7c2cc419197b2 0xd3c35941db8ac2)))))) (q (q (q (q (q (w 0xae40ed885c83bb 0x76c09680ae83b7 0x20340c881dd124e 0x121c20486430c7e) (w 0x197c00384750936 0x140c47e8a210b8e 0x9c27c850711de 0x2172003c3a901c6)) (q (w 0x2034003818d1146 0x140c47e85610936 0x9c28384f911de 0x249c6778bd4815f) (w 0x123c1d480e3015e 0x21b2057c0270a0e 0x15844aa412d8a46 0x32fc43641918cf2))) (q (q (w 0xad20edc7a5129e 0x3bf4392827d04ca 0x16542b089271dc2 0x1324096855503b6) (w 0x141c477850311fa 0x180413d869109f2 0x1c0cb8b570b7e 0x4b61d4802701c6)) (q (w 0x2044631825b0c91 0x9ec061821d056e 0xab469b864883b7 0x32c71d41dd98c6) (w 0x8d469b81fb0bba 0x77414986450c9e 0x9c28380c7116a 0x30c0cb83a901c6)))) (q (q (q (w 0x4b42dd81db04f6 0x3b84003818d015e 0x119a003c3a901c6 0x357c2438b8f168a) (w 0x249430585bf0cbe 0x9c28383a9000e 0x1b547838b8e800f 0x249c2b085950f5e)) (q (w 0x5b4243865f0056 0x182c7528d5f0b7e 0x23bc28188fd0752 0x1c01384f90a0e) (w 0x269c1b985948057 0x22f465387ed124e 0x378a057c60105ee 0xcfc29586b30a3e))) (q (q (w 0x31c0c88926818f 0x180430780af1126 0x3b4c51085c70cbe 0x23bc28188fd0752) (w 0x141c015892509f2 0xce2057c007004e 0x6644a68def07d2 0x1e8c11785f30e42)) (q (w 0x262c177830104d6 0x329c0ea859514c2 0x19e40b689191166 0x212c2288c2b0ac2) (w 0x31c10781d4818f 0x209c29c854b1856 0x249c33c856115ea 0x197c44f8992818f))))) (q (q (q (q (w 0x83c2df864f1a16 0x2bc06383a90c1e 0x23bc003802b124a 0x141c28188fd09f2) (w 0x9544ea40cb804e 0x25f442e826f025b 0x209c2aa83030162 0x338c42540b1924a)) (q (w 0x32c0e280b10a96 0x23bc28188fd018e 0xac492800709f2 0x2bc0b680270a0e) (w 0x1c9464f880c8163 0x395441381eb1972 0x18e43f786d51bce 0xda42cd824308ea))) (q (q (w 0x1d1c3d2855f0ab6 0x25dc17b8c31008e 0x2494057816d0162 0x22cc25d83e50056) (w 0x23bc28188fd1232 0x1c01384f90a0e 0x9e0d38f0e800f 0x1b2437586d1185d)) (q (w 0x25e4090402b95c6 0x38fc14740af8b2a 0x8c42e40b18386 0x168a065c853018f) (w 0xd5c11e8aed0a92 0x36dc54b884e8323 0x318c33b885f0576 0x9e435b86b50cc6)))) (q (q (q (w 0x64406388530afa 0xcda0c8c85d06ae 0xa720e2c67f0e82 0x2a4c42e41d58326) (w 0x28f43178b8283b7 0x217412c88530046 0xcc404c814e83bb 0x2a14075810b0ffa)) (q (w 0x35d45c180af1c66 0x141c426827505ea 0x2afc423802310a2 0x76c0ee8b3b10ba) (w 0x2172057c25910a6 0xd42057c0af0cda 0x153440941dd945e 0x9644298023015e))) (q (q (w 0x11b432240af90ba 0x2bc3058b8308c2 0x21740ed885103ba 0x2bc0118ba4815f) (w 0x39dc10240af90ba 0x217c1928a5d004a 0x2bc42783ff10a2 0xe340b68a9a83b7)) (q (w 0xf7a102c5bf0b82 0x87627f8b5f1682 0x89660982250ca1 0x8720edc15103b5) (w 0x9d210ec02f0852 0x35bc42883ff1696 0x95640980af109e 0x1f04770425990ba))))))))) (q (q (q (q (q (q (q (q (w 0x217c36682bb0eb6 0x2bc427835b0a8e 0xaec3ea84de84b7 0x151c42f86cd04f6) (w 0x213c12d802f06b6 0x337412c885d015e 0x214c34880c684b3 0x18c4323425b84b2)) (q (w 0x1a0c5c7860b08ce 0xd8a132c25b10be 0x16543a385590c3a 0x213c17a8b350afe) (w 0x9e63048847015e 0x99413c859d1025 0x214442f825910a6 0x2bc427825b07fe))) (q (q (w 0x1ff407e81da84cb 0x214c42687f31c66 0x213c1ff885104b2 0x76e12d885f015e) (w 0x1b9c13f89d90c25 0x1b5c5f68e610e8e 0x211c17a8b350afe 0x204c4248859157e)) (q (w 0x76c42e80af109e 0x2184426825910a6 0x9d442e41db84ca 0x10cc16a41db83b6) (w 0x334411e425b898e 0x21740ed8023015e 0x115417b80b283b7 0x76c12c88528167)))) (q (q (q (w 0x966668885c83b7 0x9966b28c7f0e59 0x85a13fc85d0046 0x33c455a82179cc2) (w 0x213c151884910b2 0x215c2f485a9015e 0x76c42a885d005e 0x1ec44f78259109a)) (q (w 0x16e43dc89a713da 0x17a42d480af0546 0x96442681db10aa 0xa5642e802f10ae) (w 0x217406383230825 0x2fb427542b982da 0x2f6c3d287bf08b2 0x16a4057884f1092))) (q (q (w 0x1a440ed88550bd2 0xb56430802f10ae 0x27b44d382170985 0x34c43d887b913de) (w 0xae40be817b05aa 0xa8c4248859052a 0x16a406380af109e 0x21340ed88550bd2)) (q (w 0x2174017885704b2 0xa8c4278d2d04fe 0x76c42a80af04b2 0x21542f48624818f) (w 0x16120bdc84d03b6 0x96410e81550a8a 0x2174063885309fe 0x5f60558368818f))))) (q (q (q (q (w 0x2dbc01788810995 0x14d42a281db015e 0x2bc42e823d0c56 0x84c3c64217818e) (w 0x1c2c0d58e7e8427 0x15942b38c57083a 0x37cc26888610cf2 0xf0410984dd1c06)) (q (w 0x212442c884d02f6 0x215c2d484a307fe 0x2bc427885d005e 0x76c42a80c710a2) (w 0x31c11e80cb042e 0x64443040c7815e 0xc26b82e316da 0x2bc42783ff0946))) (q (q (w 0x32e66e80c71026 0x196c32985d712dd 0x64636189ed098a 0x9520d5c6dd0419) (w 0x9e42964213818e 0x82460e8bed10c2 0x1edc3d28d311ba2 0x278c3c2899d08f6)) (q (w 0x8c34883f51a3e 0xa8c0bd821310a6 0x2bc4278849109a 0x32c42880c71026) (w 0x215401788570b52 0x32c4288cd103b6 0x3484477402390ba 0x304427a40af919a)))) (q (q (q (w 0x30d436385b2818f 0x120c3a887ce8197 0x6e4784417b8ede 0x20e401141db81fe) (w 0x84e07982b48413 0xb9410bc57f1465 0xa8446087f300ce 0x36dc33688d30a12)) (q (w 0x876418802304ea 0x2d62d7854d0169 0x18040588a250c9d 0x1e2478687170daa) (w 0x14ec4768451186e 0x4246ec88070936 0x17ac2a788a111d6 0xde4460802f11d2))) (q (q (w 0xbd440f80b50cda 0x2d41bc8e0105e6 0x2d617a881f0cda 0x36542a8882d1011) (w 0x234a11ec02f1b16 0x275c4ce829707b2 0x239c05a8c350dce 0xd6c0e082e5047a)) (q (w 0x95602d89d4816b 0x27b44d385fb06f1 0x275439b80670dda 0x87447288eb0522) (w 0x239c70e80b50cda 0x32a11ec1c1047a 0x1d3c3778717185e 0x14c06080ca84b3)))))) (q (q (q (q (q (w 0x275c3a389ed13aa 0xa4439b86ed0206 0xad41c681808197 0x2cc40fd8281098e) (w 0x32a406588f30d3a 0x40c24d80eb02ce 0x27b440388c106f2 0x1cdc03080670dda)) (q (w 0x2284475829113aa 0x2d40e0866d005e 0x33cc3224181847a 0x10143df81c70386) (w 0x234c285857f177e 0x17041c684cd0b4e 0x5b470e860b0b8e 0x23a433680b50302))) (q (q (w 0x9d40e0821d005e 0x6064188022816b 0x23bc05ac867016a 0x71e2b184788387) (w 0x8a0f4c1e90045 0x634011421d84d6 0x1ffc686827c831b 0x26d4594423d94b6)) (q (w 0xc0c34d426b82ee 0x7960f2802284f3 0x277a13fca050045 0x1c8a14acc5507a6) (w 0xd8c1b483330496 0x2f6214bcd910cea 0x22c45342a18b16 0x3b840128703148e)))) (q (q (q (w 0xa8e24e809100e2 0x22d215cc4190ad1 0x2afc45a42d599a2 0xb8e6db88b485af) (w 0x141c16383db06a1 0x10b4425854d0a0a 0x19b43ce8421084e 0x109c21684211096)) (q (w 0x20c443481dc8647 0xe141c5884b0646 0x1e74210842d084e 0x1eb454988b483bb) (w 0xb5421741dd83ba 0x10843ce842d0fbe 0x60216ac1dd084e 0x1084216884b0b3e))) (q (q (w 0x7743bd82d5084e 0xb26164802285ab 0xe2c4d182d50ee5 0x1f6a16ac79d070a) (w 0xb1c011807d16a6 0x10b43ef8389070e 0xffc21384210f3a 0x77616a81dd0ef6)) (q (w 0x8ca163c461113d 0x12540ae423382a2 0xb561a48d3282bb 0x31ba191ce7307fd) (w 0x9ec43c43278bde 0xce62f886c48653 0x1e9a19fc5f11911 0x8a411243498abe))))) (q (q (q (q (w 0x8a61a68490844b 0x21da0c8c3030321 0x984011434d8836 0x98e131802284c3) (w 0x8a0c3c1870045 0xb0401140df81be 0xaf615e80228583 0x8a136c26d0045)) (q (w 0x1ac011425784ae 0x1be037802280d7 0x8a0c5c18b0045 0x6bc01143518fae) (w 0x6c60d88022835f 0x8a0dbc1b70045 0x1d4011418f831e 0x7660ec802280eb))) (q (q (w 0x8a0dac1b50045 0x77c01141e183c2 0x79e0f3802283bf 0x6fa011c1e30045) (w 0x7040ce41bf8382 0x6660e08198833b 0xb2a0f1c1c104e1 0x77445a41c18382)) (q (w 0xe2c1c289a283bb 0x1d2a0eec1dd0f3a 0x86c0cc42718b12 0x178a165c5bf0b86) (w 0x2b4c3cb4373836e 0x22d40ee8379957e 0xe1c549877a870f 0x6dc15e82b2870f)))) (q (q (q (w 0xdbc0d783088713 0xaf407e83430566 0xe1e1c388b48753 0x8741bbc2bd06ed) (w 0xf6605c8b36879f 0x94a16bc2d70f2d 0xd2420e8e3f0c06 0x19c2b58d430552)) (q (w 0x17ac1f4802b0782 0xae17b817704aa 0x1dcc0158a2f0ee9 0xbc3e981810596) (w 0xe2c1c2874306f6 0x1f6c16b83870f5a 0x257a015c1dd05c6 0x94e6d8822705ee))) (q (q (w 0x22d2015c02b1169 0x774015877b06f2 0x2eea015c8b504ea 0x21e043826d02be) (w 0x9fa0afc1b70045 0xd0473841dd857a 0x9fe07e8dab06ae 0x1b1a165c1b50055)) (q (w 0xff427742d78f76 0x171c1d28bfd09ea 0xb8e2e383ad1822 0x1b9c084803501e1) (w 0x26ca1a0c0bf0afe 0x6400a82890cb6 0x26445184019802e 0xd0409086f91362))))))) (q (q (q (q (q (q (w 0x15fc37381090032 0xd0668e89188513 0x7a21a3c621068d 0x95c0fd437984c6) (w 0xaf45c6437b84c6 0x240154385836e 0x171a004c00f001a 0x193a006c60d075e)) (q (w 0x9b4327400f843a 0x3a1c3cc87101a 0x6fa007c4930c1a 0x6c35d40918122) (w 0x37d45a781d30352 0x19c1e0878f0e22 0xaca1c5c76308e2 0xdda1edc1b501fe))) (q (q (w 0x162413f4377868a 0x172c2e68a4a84ff 0xff61d985da87eb 0x100677d8d3f0055) (w 0x10160708b650845 0x1aaa160c2c10ce5 0x8dc0df440993d2 0xa0c07b8a83055e)) (q (w 0xacc0d781fa846f 0x102e44d834f0502 0x266c4cc82830595 0x44c419802a8597) (w 0x10460a4814d0222 0x79a20cc18d0fe1 0xbbc70c41e7836e 0x3bcc770829a8837)))) (q (q (q (w 0x338220fc18b01be 0x8440f0406b80d6 0x188c5e94421855a 0x257473d4427866a) (w 0xaa1e4c0ef0792 0x117c6a7442d97b2 0x111e61984f4885f 0x5ac50c8049037d)) (q (w 0xb5410e8cbb04ce 0xca20b5c34506e2 0xb5618982cf035e 0x376c23384410d19) (w 0x8a189c6830c22 0xaf41ed4329830e 0x6d40ee4441868a 0x37c0f4406f80de))) (q (q (w 0x6c60d8804103f6 0x1a8a223c42f088d 0x14cc0044451862e 0x694442445f8a86) (w 0x183c131864e88c3 0x11e60c685c688db 0x3ee2ba80fb1b31 0x30f4243ca8f1539)) (q (w 0x7c03d44898c52 0x6541d88ba0803f 0x11a407d407b8c36 0x12b427b89e10d6e) (w 0x58428b40fb8aea 0x6c60d881e0832b 0x2e242988b8b0011 0x56e27b815b0763))))) (q (q (q (q (w 0x394a048c0970121 0x13dc1d8416382c6 0x12a40728d268763 0x22072c92b0cb6) (w 0x22234c5310af6 0x125c29885a50af2 0x22248c5030a7a 0x13f418886f10896)) (q (w 0x85410d81e88623 0x112e06f83a6842b 0xd440da80ff10f9 0xd44190844a892b) (w 0x35fc67c84ec8897 0x12be35a86b70cc2 0x22258ce851239 0x130e6a984b78b06))) (q (q (w 0x75a262c0990011 0x37c1bc41d7875a 0x13263aa85c686f3 0x2af2265c46d0e59) (w 0x77a266c99d129e 0x22155c2ab0422 0x197c2448c190926 0x12262b785751732)) (q (w 0x168418984d30011 0x22413080bc8627 0x6dc75d426182a2 0xe12267c27b06a2) (w 0xdec545438584f6 0x15f4546898d195a 0x6fa268c56f0c52 0x8e40df44d3812e)))) (q (q (q (w 0x75606e81d489bb 0x75e0cb807303ad 0x1372269c4d30289 0x1140df44dd808a) (w 0x10e621c833889bf 0x18a475484871725 0x11dc0564487892e 0x1ad43448008815b)) (q (w 0x10e2275c5751aa6 0x253c45e8afd0cfa 0x18c4233443985ee 0x34e2189cd8b0626) (w 0x316407244ed8c1e 0x14dc00440e580ce 0x13ce2a485a109df 0x24015808b00d5))) (q (q (w 0x12427a406b97b2 0x54403540499196 0x53c005811a80d7 0x46e0d083e107be) (w 0x24fc07a813d01f5 0x2aca07dc4890762 0x186408d40438086 0x1a2429581f31566)) (q (w 0x18bc62884af1326 0xaba08dc3450d6e 0xd0c1ed41d983b2 0x363c26280ba8763) (w 0xf6e13680bb82a2 0x363c05d848d0011 0x145439540bb84da 0x12be0d78bcc87c3)))))) (q (q (q (q (q (w 0x161c0958e6d0011 0xd4c04b8687028a 0x54407e8a5d064a 0x161c51f412b8a76) (w 0x3f4246809900e2 0xa5c20e432582a2 0x1c6214bc55d08f6 0x44c237422f845e)) (q (w 0x14ec2a78ef70012 0x7fa18ec153063a 0x2ea1a9c74f0daa 0x424406804f02a2) (w 0x5b475244c5990e 0x2f841488909071a 0x1d1c27ac9d71cb2 0x31dc22c450786c6))) (q (q (w 0x11663d787c70ff6 0x30ac03b83db1019 0x9b4192806a80ef 0xa04157406b8e4a) (w 0x22e21edcee103f6 0x1ad43e286610092 0xbc1ab80fd1aba 0x16ac30582048093)) (q (w 0x1b5422c89c6840b 0x31cc48380b1034e 0x2de42f58177023a 0x2cbc3fa86ae8163) (w 0x324c599835d195e 0xb9c5bc80b1048a 0x17ac0bb80cb05e6 0x1262c480488163)))) (q (q (q (w 0x5dc22e865b13b9 0x2bac5a140cb8bd6 0x2c11b411d9bb2 0x10c3434237805e) (w 0x10e0a884b30b02 0x328a173caad06c5 0xe72179c36715d6 0x19c5c0439d8602)) (q (w 0x2ff4208445d94be 0xaf41d8433d867a 0x226044833c8763 0x27fa19ec1530751) (w 0xea6466880d1796 0x320a19ec21d0679 0x5745e540d381a6 0xe5c0c444b3809e))) (q (q (w 0x142615e8a7a8313 0x7a208ac11515f1 0x12945bb450b80ea 0x1745df44a5894e) (w 0x12bc1b84517872e 0x3f41a184af8566 0xaf4257451f857a 0x147e10e851e895f)) (q (w 0x11fc38f86db0249 0x15742b186fd08f6 0x19e44e587ef14a2 0x46a291c3031b8a) (w 0x233429189270b12 0x7f428588b31232 0xac0fd8013030e 0x19a41418281035e))))) (q (q (q (q (w 0xec41a18be90566 0x249415e821d01fa 0x46e41388fd0a3e 0x220c3c1b50561) (w 0x21ea1d8c54b0a72 0x142e466880d1796 0x203a194c0750651 0x1d41d58429079a)) (q (w 0xcf408d43cd97b2 0x2adc4ce8e628237 0x3984491433d8f4a 0x1ebc0ff83630b2a) (w 0x1bb437789d70e9a 0x260a28fc2f50dce 0x1740788277017e 0x147c0818109006a))) (q (q (w 0x13cc492452385ea 0x1b0a292c6e7110e 0x13cc09089250df6 0x22cc26b80f1017e) (w 0x40c084803500ba 0x135c29189270a4a 0x224c17a88b31232 0x249c2ac861c89e7)) (q (w 0x135c29185950a0e 0xbd456c88b31232 0x13cc46f8ad3124a 0x23f408d8893104e) (w 0x2cc2cd44f3919a 0x253c3a687af0b2a 0x2ce37386ed0dde 0x1ed2035c53b00d5)))) (q (q (q (w 0xccc1a9855d0ac6 0x1fbc5278a51066a 0xbdc53c8679142e 0x2464285806b124a) (w 0x23f444988cd1166 0x11d4130868680d7 0x13c2ca859b0ab2 0x142c3f381090f4a)) (q (w 0x249445980b305ee 0x224c035892704ca 0xc945d3406b91fa 0x2b4c28589250a0f) (w 0x23f4449806b11be 0x272a035c11b09e6 0x2ffc61189250ab2 0x289c1df44f381fa))) (q (q (w 0x424075804f1846 0x13cc49385250206 0xd4c09743bf89f2 0x89c01a80190daa) (w 0xda408181090f12 0x1b9c22a825b06c6 0x15fc2ca859b0e8e 0x24641df88df15b2)) (q (w 0x224c00cc2f51166 0x35c2a580d2806b 0x1464608802b09e2 0x209c25684f9079a) (w 0x7ac3e840d3806a 0x2fb40e38433195e 0x20fc26385950b36 0x26743a687af03fe)))))))) (q (q (q (q (q (q (w 0x1b9c37686ef13ae 0xd4c65787d081af 0x1e2423e80ab0e9e 0xcf406085950b36) (w 0x424028805901e2 0x14ec03b80d70206 0xf94459891909ae 0x9944938ad3124a)) (q (w 0x34c46f8ad3124a 0x1ac01a88271126 0xb0a01ac11b11fa 0x2692028c57f0512) (w 0x147c449815701fa 0x14944438927124a 0x2aac08485590dce 0x2464466850b00ce))) (q (q (w 0x1ae47e80351166 0x224a055c82717fe 0x408740d3932a 0x324c36f86f3041a) (w 0x19ec06985df14fe 0xbc413c86970cee 0x1bec3f78121024a 0x1b0c3a389270daa)) (q (w 0xc0c44385d11bce 0x24240bb80ab124a 0x2464413806b000e 0xc9c19f4001806a) (w 0x106c3498e61138e 0x253c36887af073a 0x1b9c37586ef13ae 0x2aac084855d0ac6)))) (q (q (q (w 0x305a035c67900ce 0x1ac49340ab8686 0x249445989190c32 0xd400088cd0a9a) (w 0x3304216406b91fa 0x13e425687250a32 0x4449806b01a7 0x11dc14b892680d7)) (q (w 0x2cc2a6892481af 0x22cc46680670212 0xd447e806b01a6 0x152c00440018002) (w 0xfbc1f387c880d7 0x166c4898657094e 0x8143ec84c105da 0x26742bf89ef0f5e))) (q (q (w 0x1b94377890913ae 0x167c72685170dce 0x22cc48c88cd1946 0x1cc2069c2df124a) (w 0x2ac484880d1546 0x135c02882e51e4a 0x249444980d31166 0x237c01a88fd05be)) (q (w 0xd406980190002 0x6600088df11fa 0x2ea419f86931249 0x11dc147816d02de) (w 0xb942cd865b0ca6 0x15fc3d784c11a8a 0xe3c4eb899d129e 0x2efc37386ef071a))))) (q (q (q (q (w 0x19c4598ca31556 0x34e466859f1212 0x43e1928aa50011 0x237c47e80d30069) (w 0x3f418e40d38002 0x158c19f411b8686 0x16542cd8bed0866 0x253c3d784c70d26)) (q (w 0x19e437386ef133a 0x2f46038088825f 0x13c24d826f02ba 0x376408480eb101a) (w 0x4ba044c1530206 0x22cc04486e71546 0x1e1c1808619124e 0x23f401a811b124a))) (q (q (w 0x64413800111be 0x35a044c0d31126 0x1ebc172859b1b16 0x1bbc484857f0e9a) (w 0x167c55586e70dda 0x22cc48c88cd1946 0x2032069cad3124a 0x5b417140d78a0e)) (q (w 0x130432d84a1051e 0x35a08dc9d7133a 0x2b4c49286e71bb2 0x2424305811a81af) (w 0x2b4c49280d71546 0x64413808901a6 0xd447e800111be 0x2ac0ab87c28003)))) (q (q (q (w 0xe5c69681888033 0x19a426e82b4806b 0x22044c1a11566 0x2ae27e868f0ada) (w 0x1b54146827317d1 0xc0c33c86970fde 0x444981a5124a 0x224c2848827057a)) (q (w 0x2cac68f40d38002 0x3c07589090202 0x3ec27587c511be 0x15d42448441068a) (w 0x58c5e580d3124e 0x87400088cd057a 0x31945bd400f9126 0x34e015807503d2))) (q (q (w 0x1e6c07b86710cb9 0x58415e806f01a6 0x13f424b8d390622 0x224c0d2821d001e) (w 0x56c449400f8002 0x1b9c65140d78002 0x249418180fb8afe 0x237c0008893034a)) (q (w 0x22208dc00f01ae 0x15140a6884b0ece 0x15dc1a180fd022a 0x35c46f859f1212) (w 0x209c0b0800f119a 0x3e00088930236 0x400789eb1125 0x35e56988de801f)))))) (q (q (q (q (q (w 0x389c373848b070d 0x182c29f88df09ea 0x208ac8cd0002 0x249406b811b9446) (w 0x209c17a8115025f 0x17a461f4115801e 0x57c36e8913041a 0x9b413b816d1616)) (q (w 0x18c4b78291024a 0x1edc0278bcb00ba 0x1e145df86d50dfa 0x22cc68f83950f12) (w 0x237a031c2f5119a 0x45448480630236 0x2031c00f104e 0x151c49280d70a82))) (q (q (w 0x18e031800f0002 0x237a08ac5470001 0xbd408d80fb81f6 0x454031800f104e) (w 0x232031c00f025e 0xc420a85c70932 0xc603a83ad031e 0x15dc04086650441)) (q (w 0x18c27e8c110156 0x39c27e80310002 0x206000806301ea 0x204046c40d1771) (w 0x18c27e80f5092e 0x3b4c3c840818002 0x125c33c8a1102da 0x249a08ac00100c6)))) (q (q (q (w 0x13f401881150996 0x125c49282f501ce 0x407a88270102 0x2dea018c063001e) (w 0xe3407e8c4903b2 0x282c0c8833104e6 0xbd427e8679142e 0x237c4138081124a)) (q (w 0x18c007800101ea 0x2ac15383288103 0x98c720802b01a6 0x2ee41ea86411c52) (w 0xc404089270aea 0x18c07a84fd092e 0x12144c440318002 0x403180310103))) (q (q (w 0x8d4242863c8063 0x125c715823f13ea 0x18c2428e2681a7 0x9cc5d540e78002) (w 0x19e450b8a0b0662 0xbd41ad80310382 0x39c492800f104e 0x6fc07e842a81cf)) (q (w 0xa5432089bd03e2 0x13f407389270aea 0xc40e0800100c6 0x18c040800f06b6) (w 0x2240a640018002 0x206c17a8050801f 0xc0c52840319132 0x3e07e800e80a3))))) (q (q (q (w 0x18e0d3822503a1 0x164c25383c51961 0x2c443d784c118b6 0x1b9c37586ef133a) (w 0x19c5df8109071e 0x195c3cc4035806a 0x26744f784c1106a 0xf9c37386e508ee)) (q (w 0x19c5df8109006a 0x20652c84c6806b 0x26744f78b510981 0x4241f386e70dca) (w 0x129462d4089977e 0x1bac4ce8b110982 0x22403380810dce 0x15cc29e80088103))) (w 0x39e17a82168113 0x20603380810211 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644759605),(1,16979255381),(3,15369674953),(4,14631420108),(6,125908377247908),(7,69521425950593788385951785),(8,139649050722388),(12,1139525067887222920),(14,7674638256168252850309),(15,900801848755167366),(16,69219305176157872622583941),(17,792724804889280552),(18,999893685813559441),(19,51177428028172845766521490408034508806),(20,136901815214132),(21,9798992004),(23,2040039),(24,60452046752238758145826869),(25,2089179),(26,2576128494387962420615020236259369),(27,139103723774005),(28,8449478081654073696308),(30,1148544912465666193),(33,69521315270129345189093521),(35,4612122919272316313636),(36,140204444410056),(37,109414159106183),(38,9408879935014238224577),(40,4612235510913610194973),(43,4686035996357056512053),(49,7748766923128263027132948168384520),(50,89464347903048400192700433),(52,3991977687542609296293890848427492571015880708),(53,119861063303325),(55,110513871708200),(56,7674624745370176069774),(58,110510113595432),(59,9150566955790159380496),(60,1441249195926757405),(61,1130529414310109317),(62,1026874047126208553),(64,33249371217576920529575977),(67,8301741978034516303912),(68,1013432526336352469),(70,626466576952128181862454132937),(71,515044717463179285298995593348),(72,1035919733248090153),(73,8781505959783715446919),(74,4422080338314117699579800034803847),(77,8523413693230765957263),(78,562996686692261900),(79,140204713115700),(80,262474421489161483201370275844),(81,69823436044574059931443332),(83,77078245336349749439611014),(85,1013428127350202518),(86,126034427841464616423596038),(87,103372308125991632708026390),(88,11602052036813190245563720414960177457452957474857),(89,10367633172708932984885),(90,139104932773974),(91,12013690932),(92,1441220604597739537),(93,8043501078399138463784),(96,186922681163795),(97,15504023604),(98,5152286703870634715870868393869454),(99,9150584977888808321156),(100,1139534965237276850),(101,3800484189480340070441),(102,68723839246344),(103,194072191402037),(104,9187505487084370067540),(105,9372085526059359592649),(106,86321663205428),(107,1117009264209567797),(108,117107988783156),(109,86321663090740),(110,103915459944500),(111,95118829191208),(112,117107988668468),(113,125907236134964),(114,255944746921214765678304919773894848500792100573847593),(115,382841706011402248),(116,1148548762098589886),(120,3173137230899041058820),(125,9150539933636129890345),(135,7969961825923134308497),(139,9335083923479846879284),(140,76169411036720840517574803),(142,35738154770449),(143,1279066829561765914),(147,8191210138977971642510),(149,1139528915909582993),(150,9150233611895184891940),(152,127005942448278),(153,1878069768050090020),(154,77077507525141292794757254),(155,436900846740488214),(156,4685896368825488080949),(161,55531042054152),(163,311992928832496105195600969769),(165,8191210155471317213326),(177,1013416031379914897),(179,13960208573),(180,15238595941778422685775),(181,1148544361770221752),(184,63145470000283397004500115044417675293),(185,89464348029149190027550728),(189,29961965646353113882593929260879361990813391798288),(190,11806281034482084618249),(191,114860939934234693262360653),(192,2039848),(193,10773348927599370608644),(194,828760198978109492),(195,828760198038478888),(197,90718635196456),(198,125905154768936),(201,125905692565556),(202,8301904132362797957277),(203,125905155432500),(204,774709854475821097),(205,154489772843053),(206,1026915284114505769),(207,3578997148810605830161),(210,16980385985),(213,1783485376896278532),(214,732949363142068955020605325318),(215,11745419304),(216,56221839806623085169639464),(217,14056905430107952029764),(218,11208286248),(219,15503515688),(222,1139533865390080096),(223,1035923583015108649),(224,1116998273119723561),(225,16980295766),(226,4259615213976084822127613064076123623452524590),(228,6308945939),(234,8449410521610939695156),(235,69218419471201666581176372),(237,118209446797447),(238,106114013265960),(239,6789194543930004275240),(240,828759099600830504),(241,7084346957107567919145),(242,828753601908244520),(243,1040432680804614184),(246,140204511453359),(247,4649056922773817245740),(250,127008761307337),(251,828757449729155124),(252,1139516820946296884),(253,12483674284),(259,1139547051676917847),(260,125906698272808),(261,1639370194458083389),(264,12819341489),(265,104465551376531),(266,1067454278367510568),(267,46733271146504),(268,119998506430757941472149545),(270,12953460776),(271,262470492295739760873408970758),(276,7600900819470121091216),(278,59485508650031222213458178638443257922),(279,4095654601112622153772),(281,923348435066822791),(283,1121514517064474665),(286,77076695566629534834950196),(292,15089999660526313381934),(297,53175367123071609712747290764941598726),(298,270245117452124165),(299,11879702568),(300,589390163151691444905570710102038645342226),(301,12545047036297980026958),(303,138555176222816),(304,7674624743720103247912),(305,11879686184),(309,30528070440149266177794056),(310,11879456808),(312,1148536116775272598),(314,2039860),(317,1466420),(318,1148513574035103796),(319,1148536114426151056),(322,1148554807130456116),(323,1878056573977665577),(325,4686036004053637832752),(329,103916265316404),(332,846777896961998900),(333,104465953898548),(334,846774597487591476),(335,846777896022474804),(336,1148540514821447813),(337,614086268352024420628267409543),(340,255046176679795866753950859272),(341,57733181584610906826932264),(347,12953526324),(348,12913153249393488019533),(349,16711622708),(350,12953526312),(352,16711876648),(354,136902151184436),(355,16644825297),(356,16711688232),(357,1148519070116642856),(359,106115557081140),(360,238060912050217),(362,106115556081704),(363,14943393970311716192260),(364,4611924736697375571976),(365,563003286044237884),(366,127008761372807),(367,68725181423645),(368,1441187619047546897),(369,74962108710752326002483364),(371,75320909086780),(372,14905446628856040898589),(377,9150485816223700746281),(383,123709353951304),(387,123708011642932),(388,106115557081245),(389,9335115465172194959549),(390,103915527053364),(391,139100906020916),(393,1148557008570081332),(394,1121519466880598216),(395,139101174472756),(397,1139527817135456284),(399,6936696433976699617332),(400,139100905906228),(401,1878068120661958733),(402,118211392807057),(405,123709555400849),(406,1135011021691519029),(407,1121521665835827272),(412,4021840609816753848364),(413,153948272066601),(414,13023788672340570857478),(415,32946918338680239438708780),(416,876608),(419,108203546796935026236317766),(420,3837359664329499680776),(422,7748194943147759620655658113146924),(423,17114325164),(424,12415565864),(425,238048629923885),(428,247613700593267213242439090180),(431,124807321944214),(432,1720444885033271343),(437,15238051027666000945239),(438,76170850058410522416980125),(441,127008761233448),(443,1148524019664027688),(444,828757448319205416),(445,12483698728),(448,1540300898059345987),(450,1148544911524921384),(452,1040437629546577960),(453,69952732903825852033677450750739218473),(462,1387177408263987241),(463,15827756821938803384349),(464,6653432566578965862610439078215684),(467,103366442385460),(468,74960780162312020108755014),(472,14295875741),(474,11843372700804317618217),(475,68916741670850387210559620),(476,71637267500358471861739718),(481,51682885574663),(484,463918595878232071),(485,262474119257666047147497807878),(487,106115624075304),(491,382498151756754483437504540055394782093348),(492,1000352270494192435406595129361),(493,101166748106902),(494,139104865665236),(495,1035941177416278150),(496,14500127188533453094978),(497,1035945575865442438),(500,47832312872979),(501,106115221471367),(502,139653077254228),(504,28991823966),(505,37782621594613609295847453),(506,7261734054629726982674217320636455),(508,4612140935321234145297),(509,77078282130749906077515828),(510,8449581681490282053765),(511,8322211925),(512,65289927318509558187573380),(513,53332622835720),(514,1121514519010517044),(515,139103590424753),(516,4686022494354267422768),(517,1148519071593185320),(520,67102393526067036201074820),(521,136901815468084),(523,101165137297460),(524,1031425479670136872),(525,169333179768885),(526,15053020595190753755202),(527,8264970098069467463720),(528,6973698020061322969128),(529,136900204724276),(530,140200685781044),(531,14093884498193162969135),(535,129756265242800),(540,1032479775385601762875501035564),(541,138552828133500),(543,21103644618596734414470504948653531142),(545,1135037963283333292),(547,71334556403085101264928918),(548,7708107993881532259955217197867037),(549,139099831173160),(551,828760199582089268),(552,1139548160517480500),(556,15938558894019246301263),(558,3800484182883270303785),(559,16980385998),(560,1139534415010627648),(561,136903559659584),(562,8302007724501015724182),(563,139100905914420),(564,123710025146572),(565,17614319690372887953074616392818409476),(566,125908041441320),(567,932349587209011350),(568,12101528030948740333609),(569,8781663611061588770958),(572,1062975419294580776),(576,32946918298147842523758608),(577,262472305868950137102397882384),(578,123709488226505),(579,1148544913673625790),(584,1148541614333436064),(586,118206560108584),(591,122416726315824528765820994),(597,188022797295635),(599,9334921800490532651048),(600,1711506409751666741),(601,9150508408447664627721),(603,140201558638782),(604,7896161295393939267637),(606,129669839200705278041137237),(607,186922815889476),(609,140202833707198),(610,10331293693842240905256),(612,1531353631047319637),(614,229256563695676),(615,140203235115048),(616,140203236532264),(617,4665424676533369262663500282511401),(618,1130522268021588116),(620,2555893126203498307718973206216712),(621,463922444504473607),(623,1035923583015182377),(626,31133049917344037193621526),(627,136903493492920),(628,16711950537),(629,1148541614467678398),(630,1031448023216292013),(631,139102516789452),(640,101166815035444),(643,1139547059596271761),(653,1585320401255923739),(654,15237560095721782919194),(656,7674683292164526555269),(659,139104865755223),(660,1139534415010627612),(663,118208037281844),(680,139103590449340),(693,53332421566534),(694,1013430327178879126),(703,229253879136309),(705,17114554558),(712,562979093835128840),(715,1148541614534762641),(719,454910296507981865),(726,15436906723),(728,846777896961876020),(729,122113314269300151913193513),(730,2576140869556192473976843096408108),(731,13134568225872583925796),(738,8707894651364685422644),(746,968383878228877365),(751,11806479192864413949969),(754,9408771827179080302737),(763,3948067158065498464297),(764,15237474523479968129046),(766,17114808545),(770,563005483120959529),(771,2576175536713696705847059521380393),(779,1135012671898640540),(787,435582533303392589543607963695422059651101),(795,117108525670452),(797,139102046625876),(798,1144045712428351662),(800,140202833797292),(821,106115489890356),(824,112713432309933),(830,208915598417979),(834,9335092958719668560078),(835,999917326320246929),(838,1148555359772344495),(844,13245230645675735433224),(847,2924897),(848,17114652865),(854,7748194943147316844747545991725117),(860,468418346611163144),(862,136903425425472),(863,49183545467200383874201322732220628996),(864,1787965337157812228),(865,235303877443637),(867,1823994134176776196),(868,1842008532686258180),(869,14647975850254233051154),(871,23018520584),(872,3481897),(873,1013431976379195542),(874,3547445),(876,1121513418626170952),(880,24483625863555102978187268),(881,229256698241084),(884,3449113),(886,3514649),(887,3547417),(889,3318043),(890,106115489988660),(891,154485410471962),(893,3514653),(894,3547421),(895,3252517),(896,109957605916744),(897,104465953792135),(898,7969952822025367101492),(899,3252519),(900,140204712829024),(905,3837138962656104988680),(907,3547433),(908,3910998008641085620268),(909,140202632290356),(910,1783483730447679532),(911,14352044320389790793794),(912,1819512527466643500),(914,14295474323),(915,3568500365629886830938179358595844207177515012),(918,17114521772),(921,9408839379524223475862),(924,3991983132392807325053001755908692344842821636),(926,1117015861413732437),(935,3547457),(940,7859141735599918260276),(941,136901949448244),(942,10920940906132697063460),(946,216195324652584968),(947,127008962699471),(949,14942340130748496445506),(950,3837359660480806305800),(951,14610298737421724516418),(952,1148524020200898612),(955,262470492148165809933201719312),(956,140202162454580),(961,154489772843061),(963,68725181481013),(965,10920927395334150496294),(967,3449175),(969,3514711),(975,16912449632),(980,14429986868),(981,235851754315793),(985,117110941655092),(987,3481957),(990,1139548157161881652),(992,1031425481348718644),(997,136901949571124),(1002,8449437545957482864692),(1006,1387168612640792621),(1008,959351393092788276),(1011,229256563490869),(1012,15839133777),(1017,1139536614034833596),(1034,140204713115861),(1046,139653413183653),(1047,2576128492271235292022411700281352),(1051,9335183005970116821044),(1053,123709488177287),(1054,74959156772283884069601345),(1057,314468810091703526858204553257),(1058,5111481694370810988110962934325289),(1061,136354073264332),(1069,1031448572971753524),(1073,584376917884760118676025540660),(1080,959370087072161844),(1081,125909249400884),(1082,8449568153646620778548),(1086,101166211055668),(1088,1148556458747240655),(1091,229256563433501),(1109,14647831740565594759209),(1111,4612122919273859915805),(1114,136349240836228),(1116,138001461330070),(1149,124826276812127629019258942),(1160,314474552969101674194794111049),(1173,12618036868861838114889),(1174,12618036870511105556559),(1175,2892057),(1180,136354543083726),(1181,1720444885033271358),(1182,1540282755446382614),(1185,140202162405542),(1186,3416421),(1187,51682885550102),(1188,423386198426435592),(1189,35738289143816),(1190,3383639),(1191,3416445),(1192,563009333559427132),(1195,4612235513113774637133),(1196,130857387319462),(1197,140203706269907),(1199,6247244631740855199448113017634822),(1200,108211478896886720404004943),(1201,22817726549),(1202,3383679),(1204,1144045712428294318),(1208,1387154319325175837),(1209,12953518237),(1212,2892061),(1213,463918596079820822),(1214,125907840344240),(1216,136350247157824),(1218,209461327659056),(1220,136354543026333),(1221,572024230268117086),(1229,140200082030742),(1230,3416405),(1232,127005539819670),(1235,3514721),(1236,21542740062),(1237,97020982920442816758251573),(1240,3449173),(1243,436900846606368848),(1244,6510215190),(1246,999917878962102407),(1247,139103322095700),(1248,14056914437307206746182),(1249,139102516789276),(1250,139104060145843),(1258,32988905897992),(1259,3416373),(1261,17114833103),(1270,3514709),(1271,3383655),(1272,876630),(1275,103065538357658600845492284),(1281,115465033918152339079282710),(1291,572025876515373116),(1294,17114456236),(1297,15101255893),(1299,972894631259349128),(1303,16711852233),(1306,1724930340168548422),(1308,4686022485558174400572),(1313,208923115102330),(1315,136354543165644),(1316,454910297111863301),(1318,229256563998780),(1319,563017030140936252),(1320,563017030140821564),(1325,936844940499099784),(1326,139100905914525),(1328,572024229395677246),(1329,127008962633926),(1332,3121495),(1333,292763115253374984),(1335,27649646686),(1337,436900846740586566),(1338,1013423728363749521),(1340,208915733127228),(1342,38387896201692564689477661),(1343,1441220604597764125),(1344,1860038328989663302),(1345,118209849376915),(1346,436900845264027708),(1347,125909249663172),(1348,563017027993190429),(1352,436900845264011312),(1353,16711868629),(1356,1445724208050831420),(1359,1072113504565287500310502473736),(1361,1878056575655387177),(1363,153936527171606),(1364,3579091736498750930966),(1365,53332622778409),(1367,328798510952874025),(1375,2040001),(1378,51682885672982),(1379,12101532542244949114885),(1380,572010484829167686),(1381,1148519071995133975),(1385,68725181521973),(1387,945824577910268267328631742508),(1391,27918082142),(1393,1842126185061433385),(1400,4686035991410395062301),(1401,563017030879060050),(1402,4612235510914549719069),(1403,126035128867289459990233148),(1407,5704925206),(1409,3837283095438648590344),(1410,139103590695076),(1412,139103321096220),(1413,1787969188669833225),(1416,3481929),(1418,71333560125763489279221905),(1419,3800421139085892550697),(1423,6510215176),(1425,454903698096013353),(1427,140203706245310),(1431,15385071003414905135145),(1433,4575283464424686755886),(1436,14943123747737004294150),(1438,137454121820307),(1439,107598235323386772274356229),(1441,1441187618913329169),(1446,136903627808952),(1447,10920940906132697063462),(1451,125909249663177),(1453,136904298897592),(1456,118761685827731),(1457,109960826789897),(1461,136904298799288),(1464,5704810518),(1466,1121512868937465940),(1468,314470321470415540720478142508),(1469,1013428676904648840),(1471,4612172453921891459101),(1475,1013431976446255264),(1477,1013428677844263072),(1479,139105000005820),(1483,140202632290461),(1485,1139536064413335652),(1488,1130533264211607716),(1493,118210252177586),(1494,131403989008559),(1497,11363649245956354228265),(1499,13208364209366677250121),(1502,13208332683068834390054),(1506,4612235513111626752041),(1507,14093884498192760496175),(1508,116558702747783),(1509,136352864796681),(1510,139101174472878),(1512,118209849475135),(1514,17114579116),(1515,140202632134828),(1516,117111814070405),(1518,25703489630),(1523,69825498669118),(1526,193522570109019),(1527,8449532134196792926344),(1529,572010485298929726),(1534,136354408882380),(1538,139104865656928),(1539,62871559003799854209179781),(1540,1148524020469465248),(1542,3800421139085892329494),(1543,114361021358189),(1544,136353871487108),(1546,27985092675),(1547,106115624304785),(1549,27985109077),(1552,1265581320789745743),(1554,17114833118),(1557,136354073288905),(1558,31435797944143150066507784),(1562,18790817797),(1564,17114652897),(1565,108210667240147478123126831),(1570,113812943798447),(1572,118210252128422),(1573,139103590383803),(1574,1724948480633724969),(1575,572025878663118910),(1577,1071986467176579217),(1579,37783433323421443952320585),(1582,14094897809210108289103),(1584,1441221708136063035),(1588,1008921229388414992),(1589,12101951378110745747497),(1590,1148555359436914878),(1592,10367538570177045381128),(1593,468400752277356552),(1594,140203236311206),(1597,623989487689483388551901184148),(1598,12483698833),(1602,14021056788617746849869),(1603,18791079953),(1607,9334908288592877338781),(1609,14905446628855839596585),(1610,572010484829069353),(1611,15503999151),(1614,136903492632640),(1615,74961075566961964667256977),(1616,35738288988177),(1617,153948272525353),(1619,572025878663061564),(1623,122408425186410819356295234),(1625,3375112),(1628,193520556679185),(1629,12953534641),(1633,972891882211819653),(1640,16711868617),(1641,1720444885033402462),(1642,140203706155153),(1645,936844940499099788),(1649,17114456257),(1651,108211847827263496127111209),(1652,1144051208844984392),(1653,107599010100150317097787465),(1655,140204377366732),(1658,8449626715836416032917),(1661,1585320401457192977),(1663,1013428677307343008),(1678,16710983744),(1684,272378244514564324466885181462),(1685,136903627710648),(1687,1148539963119648940),(1692,129757473218736),(1693,1540353673946374166),(1700,1139547059798057166),(1701,4612068869479248314397),(1702,140202632265903),(1704,1148544913740783817),(1705,140202833731774),(1709,8523409190731657060485),(1710,17114456254),(1711,139104865657038),(1712,1031444175731146949),(1713,13134550210372281212969),(1716,188022797295683),(1717,53332622893141),(1718,13208945174268498165830),(1719,16711950551),(1720,1148541614534819985),(1722,423386197755600918),(1725,153936527015953),(1726,1387177408264028189),(1731,3726535066004918345736),(1732,140203706155199),(1736,1441221704109383721),(1738,139103590383780),(1746,9335083942723515293860),(1749,140199679279254),(1755,16711950549),(1756,572025879401341022),(1761,572010484829167638),(1765,4612235510914549817373),(1767,235303877951596),(1769,101166815166614),(1772,18790817809),(1775,104465551376519),(1779,1387177408263913501),(1780,1126026365982359730),(1781,14093884498193632993367),(1782,1121501865969254464),(1784,127006345150599),(1786,1540287703248609299),(1789,108202919607636519910301769),(1790,136904633532480),(1791,562985691106279432),(1794,21104029996757999467943174895263260718),(1795,12988021090697735634960),(1799,1711436586065338413),(1803,2576128491667288936085707345477676),(1808,130855843766437),(1812,122060287959187),(1815,1387164214124494889),(1818,119687567288493311217205314),(1821,1022421581635739802),(1823,2150190453584401461496005454520324),(1824,112713432170669),(1827,138553499181212),(1829,954875284611965077),(1835,14093884496543895789647),(1838,12618144960200965808201),(1839,2150098845719447346883892655210500),(1840,193520556679241),(1845,1842020080779714564),(1847,14905541226988472623148),(1850,1711436583313973308),(1853,153937466695687),(1854,17114833121),(1855,1012738319093439253098075930628),(1857,14020088513049668362285),(1859,11363649248705133223965),(1861,1387164214929825837),(1867,869295895099048086),(1872,1139536056761974812),(1873,1139520663330553884),(1882,104465954029703),(1888,1148541613527924911),(1892,124807321944230),(1896,13134550211474074664996),(1897,125907840344228),(1900,95669055627419),(1902,1148554259522642124),(1904,1564844),(1913,123155436830816),(1914,8191138089630942077078),(1918,16644235396),(1920,69825498636373),(1921,886396504000112941366606348311),(1928,3726634162790181806121),(1929,140204712665272),(1933,136902083084328),(1943,18858287186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d64948ad311c5 0x2c63d28bed0161 0x45600082c91e35 0x1bac71f86d10f15) (w 0x42459183990402 0x5dc22e89d518e6 0x2afc000411b80ce 0x23d42cf88d4825f)) (q (w 0x576549800082b7 0x21fc0ae80351109 0x220c08a85ed111e 0xbc097888d112e) (w 0x35bc44440358002 0x124000812f006a 0x2b4c12f40358002 0x293c35389c0822b))) (q (q (w 0x285c53c837f0706 0xbdc2f686070cf2 0x19c456882e825f 0x1b9c60a889c82bf) (w 0x58603381091086 0xb940b0821711c5 0x27c40c080670fe6 0x21120b0c4d71526)) (q (w 0x3d4097c15f025e 0xbc26b89f102c2 0x200a07aca930302 0x1fcc172811d0256) (w 0x22fc0188ad3119e 0x2a4c0c084d701ea 0x321c63486448063 0x15fc00486e70c66)))) (q (q (q (w 0xb9452e854f0a76 0x39c41087f30c16 0x35bc46a88c300ce 0x2a4c01888d5022a) (w 0x92018c1811ade 0x10e2c0804304d2 0x3d645f8ad3119d 0x210c44e859f1151)) (q (w 0x5740c080310baa 0x2c208ac001006a 0x22fc0658aa30736 0x226446488c7118a) (w 0xc40178691022a 0xd40ae80010302 0x3d44f8812e8163 0x60401784d70162))) (q (q (w 0x2c60ae8001006a 0x2344471859f1219 0xc40ae80b10197 0x2c600080350302) (w 0x39e46b80e71d41 0x93c5c581591009 0x14a417a826b137e 0x56c27f80e70b3e)) (q (w 0x39e0c0803100ce 0x13fc22f81591715 0x275c7438ea281eb 0x200c12781d30e1e) (w 0x5dc2f580f516c6 0x39c46388c3118a 0x39e0c08031005e 0x13fc569832b1009))))) (q (q (q (q (w 0x13fc19540f582b6 0x2d0c07a88c31006 0xbdc53c87ef0e9e 0x57406580e704be) (w 0x40c080310162 0x33440008049006a 0x2f2c08040018002 0xa9c048814c8063)) (q (w 0x24ec1b08718806b 0x35d2024c56512ca 0x196c2fc409185ea 0x251c47740b18dca) (w 0x338c6a440cb8002 0x14dc0658561124e 0x447781a511fa 0xf8439d40cb9126))) (q (q (w 0x13c03383370176 0x3b6205dc1050836 0x3bf445a846f0126 0x123404c8071003a) (w 0x395c05d880c8127 0x5fc67d8bc71276 0x253c3d187f902a6 0x1e4c41386ef0daa)) (q (w 0x2bd43ca878d129a 0x24644598561015e 0x32c49286791126 0x447789130782) (w 0x2c416c40af919a 0x23344778bcb0062 0x2c408240318002 0x58c15e806705b2)))) (q (q (q (w 0x2334477803104de 0x150441340318002 0x2bc47e80310163 0xf0406589251126) (w 0x233400088ef1226 0x15644a44031924e 0x18543f48050815f 0x1ad45ea867704ce)) (q (w 0x23bc1e081370ab2 0x212c1a588cd0002 0x24e2028cce30066 0x12cc05740bb99c6) (w 0x23f40288827172e 0x338c019884b0176 0xf0406589250062 0x233444988ef1226))) (q (q (w 0x24bc67d40318002 0x3b241b940519af6 0x712057c2bd036e 0x106c0bf8a03178e) (w 0x253c4a689650f5e 0x1b9c37286ef13ae 0xef40578067020a 0x158433c85c90776)) (q (w 0x19c15e81e6815f 0x1e543778105009e 0x203413780af09c6 0x224c48c88b300a2) (w 0x158401b8925119a 0xd0c00088ef124e 0x224c35088930062 0x298c49c40518062)))))) (q (q (q (q (q (w 0x5dc27089090776 0x24946be8de70cb6 0x275c00088ef006e 0x414372894d0dce) (w 0xf3c0338541104e 0x14447e89810686 0xc646688930062 0x370c48986a1124d)) (q (w 0x14600088ef12f6 0x26041e78f2f154d 0x237c251834300a2 0x233444988ef0062) (w 0x87425740318002 0x54c184836e80a3 0x9cc5e58590815f 0x249c1bb8acb02ae))) (q (q (w 0x2bc4138303194e 0xacc0d78051124a 0xd0c075821d057a 0x447788930062) (w 0x305c1858d5e8177 0x11d423f860b101a 0x22cc08d86b91212 0xf0444983431232)) (q (w 0x17b4033800111de 0x32e46689130176 0x25345888e3501c9 0x1b9437586c113ae) (w 0x4240ba847b0dce 0xf0418189d50d72 0x92072c5ed00ce 0xc2418c8097018a)))) (q (q (q (w 0x187c1378c170126 0x249c2b089110752 0x23bc1e0858f0686 0x1ae2049c153119a) (w 0x338c1d840c588fe 0x39441387250126 0x447789191166 0x249448988cd0bda)) (q (w 0x3bc07580bb0196 0x224c477803101da 0x13448440938002 0x27546538177124e) (w 0x23bc01b89250606 0x2ee46680670002 0x268412086670135 0xdd4184862d0376))) (q (q (w 0x8a204dc1530686 0x9bc65d811308de 0x26c065c1530686 0x24c1c480bb104e) (w 0x4018834301d6 0x27bc03440939126 0x1b9432c817502de 0x19c643859113aa)) (q (w 0x321a034c3030bda 0x11bc406810b0dee 0x209c181893914ea 0x26040d289250a82) (w 0x3ac466809311fa 0x24e44980310686 0x11c433182bd1595 0x15642ad821f0d6a))))) (q (q (q (q (w 0x2534588892b125a 0x2b243bf8785124e 0x3bc449891912c6 0x23bc1e084a301da) (w 0x9c2e9409b8002 0x1e2432c87bf0daa 0xc0c4b18d4b0afe 0x209a013c3ff0946)) (q (w 0xf3c2f680271312 0x26c47e898108ca 0x246445989130782 0xd0c07780eb119a) (w 0x237c44988ef0062 0x26e00080930a1e 0xc041a6847b0d59 0xef43c389b712ca))) (q (q (w 0x258c56485610efe 0x3ea05dc3ff0946 0x23bc46f83ff0606 0x32c0ca40e58002) (w 0x2ec47e80e5104e 0x1342d58927192e 0x17241c4859f1212 0xd0c04988df0136)) (q (w 0x22cc466803101d6 0x224c00088ef1232 0x6bc03a81dc8063 0x1445e68efd009b) (w 0x2f5a028c8930686 0x212c338840b027e 0x329c4938ce30b06 0xb940288925065a)))) (q (q (q (w 0x447783cf06e2 0x224c15e821d0686 0x13401540518062 0xd0c0288725015e) (w 0x224c03782bd043a 0x25f41dc404d8062 0xf8c615884b0c9e 0x3c044938ce30b06)) (q (w 0x446f834311de 0x874037804d0a1a 0x163c44980310002 0xbb45998b2e809b) (w 0x2754373847d048e 0x1846ec840318e6 0x13c4ea405182ee 0x126c60b801905ca))) (q (q (w 0x203410380508033 0x23bc1a189250032 0x49200cc1770002 0x1842db86cb0356) (w 0x9543db86ed0df6 0xc0c39a873713aa 0x1460bb83e91bce 0x447788b30032)) (q (w 0x244c2f580311126 0x314c4064019809a 0x16dc6ec861f0c02 0x25943db86ed1bd6) (w 0xa4439787350e6e 0xb940bb800111de 0x1c4a037c15306ea 0x203403080cb01d6))))))) (q (q (q (q (q (q (w 0x4b203ac24304de 0x249c2c18c2b193e 0x1d41ba806f05ca 0x24240bb85eb0686) (w 0x24943928153000e 0x242400c88270a9a 0x244c0188893000e 0x146c20e4019809a)) (q (w 0x494240843d0242 0x2dfc028830315c6 0x37644ce87a50dfa 0x1e2436a839d0dde) (w 0x1dfc4a6892d07fe 0x2de2028c4a312c6 0x19e46f5851502fe 0xc2460489270b1a))) (q (q (w 0x5240a28559012e 0x327c77e811108de 0x55c0288827180e 0x106c406849b04de) (w 0x1e943f68dd9073a 0x27b437786d512ca 0x258c3c4877f133a 0x13400c88df07fe)) (q (w 0xf9448c88b31226 0x163c44983430062 0x2f6200cc00111de 0x44c71d8efd03ea) (w 0xdb41ba8cbb0196 0x1c0a9834312e6 0x19e42b08af5104e 0xdc49286a1124e)))) (q (q (q (w 0xc400c800111de 0x1241e5404d9126 0xbbc1808453086a 0x26dc579877f0076) (w 0x258c5648ac50f0e 0x158402688df0946 0x249435089270cf2 0x246400c85c9006e)) (q (w 0xf94449800111de 0x33fc49c40198062 0x9bc19d403b8a06 0x1e2430086ef1a72) (w 0x694492896316fe 0x12600088ef0946 0x24244be8c451095 0xdd40ca82e51e22))) (q (q (w 0x412026c00111de 0x18406580eb1e5e 0x14d4026826f101a 0xd0c1e78049104e) (w 0x23bc01d88df0946 0x6447e89810002 0x24aa00cc8930062 0x1b944eb894d12e2)) (q (w 0x39bc47d40318dce 0x16543d787a306a6 0x3bc2b080311672 0x249a018c4e501da) (w 0xf74018803b902a 0x233400c89191166 0x38d2018c00111de 0x1e9458585951cc2))))) (q (q (q (q (w 0x24943c188870212 0x22cc27280ed0062 0x446688ef1232 0x15341ee40318032) (w 0xbdc6534049924a 0x23343c184c4809b 0x14e400c8031104e 0x209c0248ad311be)) (q (w 0x244c00c88fd0062 0xdac537406f8002 0x44778561036e 0x12c32f80a680eb) (w 0xd5c63a85e112b2 0x1d44938629036e 0x1be47e806f0002 0xc403ac54d104d))) (q (q (w 0x249401b83dd1226 0xc647e800111de 0x33201bc0b3154d 0x2334037809380ce) (w 0x422018c0190062 0xecc26a406f8166 0x26e29f83dc812f 0x29e0188001124a)) (q (w 0x1b9c4a782f714f1 0x11b45db8908815f 0x130c35b84930c3e 0x13445ea83571226) (w 0x1b944f780af124e 0x23bc2ac8031119a 0x2ee00c80a70002 0xbdc36186fb0249)))) (q (q (q (w 0x9b405e807f0197 0x20340278159093a 0x233405d8c870212 0x6405388270062) (w 0x2ee37186e680ff 0x6405382f70212 0xd5c2a284c2817b 0x296c77e8ef481cb)) (q (w 0x2f2c043849d04c2 0x39449380bd009e 0xc403f81550ab2 0x233403380bc80ff) (w 0x31ac5d0408780fe 0x17f4588860f1226 0x5b43758bd51872 0x361c53581091212))) (q (q (w 0x6400088ef104e 0x233403f80670ab2 0x3940188087124e 0x1fe0188087124e) (w 0x21e00c80cd014d 0x334a05ec3331cbd 0x1fbc3fd8695181e 0x28e43638e6f06a6)) (q (w 0xbdc48c88b30392 0x127402e805500fe 0x19c5e5826d0062 0x447788cd010e) (w 0x15605380190cf2 0x143a02ec5710049 0x35c41ab85e51272 0x23bc6ba80eb02b2)))))) (q (q (q (q (q (w 0x6405382f70002 0x21c5e5849d00fe 0xc60188055124e 0x39ac20e80830195) (w 0x4242b3856500b2 0x26449c4055815e 0x1544068159011e 0x140c5bd8a270756)) (q (w 0x125c16f810311be 0x24940578109009e 0xc42b088fd0136 0x6441388b31232) (w 0x309202ac00111de 0x1fe02a89270ab2 0x166c0be84370eed 0x1bec4d38747024a))) (q (q (w 0x157c03786c30fce 0x24e2041c2f50ab6 0x237c00380879102 0x424373899d12c6) (w 0x23e018800111de 0x8c34482a50d69 0x220410d82151096 0x98c2368d391c82)) (q (w 0x165a011cbd5092e 0x242478888df0a06 0x184406826909da 0x2f54047804f0046) (w 0xbd4018800111de 0x20c47e80238032 0x154493807f124a 0x23bc48c88b3104e)))) (q (q (q (w 0xc41f280190002 0x150406b40558ab2 0x124477856111fa 0x1fe00c800100aa) (w 0x1b0471a80cf1971 0x1ccc63e408f80b2 0x23c4068151193e 0x40c07580ef01da)) (q (w 0x22cc39280b30212 0x30ac17b85591232 0x6456988df0a72 0x15403f89270092) (w 0x23e018800111de 0x1fc49380e500a9 0x10fa02ac08f11fa 0x1c484803b05ea))) (q (q (w 0xc448c88b307ba 0x209c02a809101de 0x1fe00088ef0032 0x1fc49280cf0b29) (w 0x209c00c82f500aa 0x23f4000809a80ff 0x1124669408f80fe 0x1b544b287470fde)) (q (w 0x24244af872f13ae 0xcd416f88df000e 0x22cc49386790272 0x1fc47e84971232) (w 0x3bc04789250062 0x209c17a80551aea 0x29e00088ef0032 0x209c053857d0045))))) (q (q (q (q (w 0x8e047807f11fa 0x12601180010091 0x334c0b48e830b69 0x1b544b289a70fde) (w 0x255c4af872f0e6e 0x15c33c83350666 0xb6c48c88b3124e 0xbdc02a8d7501de)) (q (w 0x1c484800111de 0x12400c8ad311be 0x94c1b440578062 0x1b9c37689d70e9a) (w 0x284540407f85ee 0x196c39389570e8a 0xb6c146841b0caa 0x35d4077807f01da))) (q (q (w 0x5f42cc407f85ee 0x1cdc4eb89a70e8e 0x16403f8912811f 0x2464037808f1d16) (w 0x8c29c80771166 0x15417b800111de 0x2b4c46f80071212 0x1fe00c80310092)) (q (w 0x1fc13981b71b55 0x1dc037808f051a 0x14e407580311166 0x8c56988df00ae) (w 0x12417b80551aea 0x1fe00088ef0032 0x20341408c7d193d 0x1fc0e0811d1336)))) (q (q (q (w 0x1c9402b85391856 0x2b4c6ba88df01d6 0xc41ad800111de 0x12417b802300aa) (w 0x275c3ee40578032 0xf6412687470516 0x16436086c70e3a 0x98402e405985ee)) (q (w 0x176406849700ee 0x6fc38e81fd0261 0x16c15982a30d82 0x203452d805d0382) (w 0x3bc066804f00b2 0x22cc6ba81c901d6 0xc424b835b1232 0x8c0aa800111de))) (q (q (w 0xcd4198805711fa 0x12417b81390666 0x66493801900aa 0x15c47e80e50045) (w 0x28d435440198032 0xc64bc81228047 0x10e2024c8af14e5 0x1e94113824b02ee)) (q (w 0x16545428a91008e 0x1ae2023c3ff05ee 0x5d412a405580ce 0x2a4407780bc80af) (w 0x2d44784059950a 0x1de07c802a80bb 0x107203fc47b0ed9 0x1e943df8ae319ce)))))))) (q (q (q (q (q (q (q (w 0x4231408f8dce 0xe2c3a440a18032 0xb2c079802a814f 0x2392057c2cb01f2) (w 0x60400c40b39b6e 0x2304033806e816b 0x2d446988a1145e 0x400c805d0142)) (q (w 0x400c88d30166 0x17425c80a08167 0x6405984bb0002 0x155c2228a868143) (w 0x17f401980e50cbe 0x32e55f8dec8167 0x22066c9db0c75 0x14f42988469170e))) (q (q (w 0x139c46140cf8a0a 0x2dac45f40d796b6 0xffc12f80d7037a 0x246b08a8681af) (w 0x3d655f801881cf 0x3ee00c802f1bf9 0x2d4456890f1086 0x33a080c019005e)) (q (w 0x36dc47b410582aa 0x6401781010227 0x45651788c68203 0x40600c802f0202) (w 0x2842b08aab0169 0x3d46db8888823b 0x1daa07ac019023a 0x1d3423885b30866)))) (q (q (q (w 0x41c37586ed1622 0xf042f680671606 0x252a090c5670aca 0xbd45578057017a) (w 0x36dc41040bd80ce 0x48e05e80190a9a 0x325409080ed01de 0x28405a810101ea)) (q (w 0x252407681228243 0x19c1e081210786 0x2d408080f5192a 0x33c47a41218142) (w 0x484049825e8247 0x2d407a8c950032 0x36dc45240f58142 0x36dc47c41218032))) (q (q (w 0x2d464a812101ea 0x220a07ac0a10032 0x6407a8abf145e 0x72402b8058824b) (w 0x1662b082f50122 0x24600c8a2f0635 0x242095c04d119d 0x2d4092805901ea)) (q (w 0x9641f840598142 0x5dc2f583e90123 0x16409580071216 0x3d408080b5009a) (w 0x16609280a10ac2 0x22a44a285eb1ac5 0x22641c080070f1a 0x16451788c8824b))))) (q (q (q (q (w 0x40405080b5024a 0x1c0202cc01901ea 0x3d425d8019145e 0x1c36c405980b2) (w 0x3c0444240f5865e 0x6455f80a100b2 0x236c6498a908203 0x2d42b0804700b2)) (q (w 0x26ac08083330142 0x236c02b86c70b66 0x236426d81c9113a 0x16400c802f008e) (w 0x28405a85610202 0xeb44168198824b 0x49417285511b2a 0x13447088bf0d4a))) (q (q (w 0x11c02c802f023a 0x28408080b50ac2 0x17ac048411d8032 0x72408e8b9b02ee) (w 0x236c44e804d11c2 0x1584080804711b2 0x2d400c802f0002 0x6f2023c0590142)) (q (w 0x37ea001c00308c2 0x25845bc841d0bea 0x27bc20d839d1cba 0x1b9c37289d7129a) (w 0x17b403380550212 0xf241cb86c90782 0xe3c60680ed0946 0x1af458b837d162e)))) (q (q (q (w 0x10ec05a801901f6 0x405080470006 0x13a4444400380b2 0xc55f8883009b) (w 0x2f2001c0470032 0x2c2427280ed01de 0x23640508003016a 0x6444e88db005e)) (q (w 0x15602c804711aa 0x402a80930875 0x15605a800300b2 0x154048cad307fd) (w 0x22fa02ac0030142 0x16400c809396ea 0x8a023c055008e 0x8e2b38621078e))) (q (q (w 0xc0508091008d 0x1c7c2548e7e8007 0x37d41d087530eae 0x11ec23b894d1622) (w 0x42435c86e50dd6 0x17b4033811b00ae 0x3c4c48540478782 0x11c07d4055921a)) (q (w 0x225202cc0a1016a 0x15205ecabf0aa2 0xe3405e888b057e 0x4243758b1108e2) (w 0xc05080190236 0xb9405a85ed00ce 0xec202ac0fb00b2 0x205c05ec3571aba)))))) (q (q (q (q (q (w 0xc00c8abf112e 0x1af402a80590606 0x15600c8d1d0032 0x16600c8abf10fd) (w 0x1af402c80551939 0x15600c80cb0032 0x205c44b80e50629 0xf041e48027157e)) (q (w 0x16407d8d1d0bda 0x2d400c800107ca 0x28425184bb0006 0x1cc207402780aa) (w 0xe9413483e30332 0x244be82331da6 0x41ab8d5d0066 0x126c00c80b5005e))) (q (q (w 0x38bc59f873880b3 0x187c44585eb0b52 0x200424d8cd500b2 0x27bc3db8dd9073a) (w 0x1dfc3c286ef0daa 0x1444b188170f12 0xd0402a83ff016a 0xc44b888310fe)) (q (w 0xbc0138abf111a 0x220c02680a10032 0x9e00c8027157e 0x3448a816d1bfd) (w 0x357401980090a92 0xc48b802706ae 0x19c00c802f1206 0x4cc649404d816a)))) (q (q (q (w 0x1afc1b486c70e1e 0xf5c02b83b51cf6 0x20942a6891505ee 0x5dc2f78d8707d2) (w 0x22b448788d9009a 0x19c0508019005e 0x11a026c027016a 0x1fc20e404785ea)) (q (w 0x15ac02b80371cd6 0x20ac2a6892905ee 0xc4908349008e 0x2d42f6802700ce) (w 0x146050804d0782 0x24146ca89db1b49 0x29ac023891d02da 0x134033802700de))) (q (q (w 0x11e02880a1016a 0x2f441489db1385 0x253c258841c80ab 0x1d5c1d0876100fe) (w 0xdc02b83491cd6 0xd6c34882f70ad6 0x144471403780ce 0x11c02a40518006)) (q (w 0x1342f683c1006e 0x14405080b5004e 0xf9400c8001062a 0x38fc5d940378b1e) (w 0x11e38b86d502e6 0x17b401b85f70235 0x28402683c1016a 0x3ac2ac83f4806f))))) (q (q (q (q (w 0x2a9c6b485cf0ba6 0x1d7c377894d13de 0x22ec23883570ed2 0xf0401b837d0706) (w 0x2d4050804d0bda 0x44c46c40378006 0x13601b8019005e 0x1464718db71201)) (q (w 0x173c0758a9f0f8d 0x5b42ac861f1a52 0x169c00686b50d66 0x39c004865f0cce) (w 0x361ab80331aba 0x56441180691015 0x241447a812301ca 0x1c2412f85ed001a))) (q (q (w 0x1341e0800300a2 0xdc05080b500ce 0x39f4059400d8032 0x4068800300a2) (w 0x3446a801907ca 0x414415400d806e 0x35b435940519202 0x3ac02388b90f8e)) (q (w 0x16a42f684d900ae 0xaa40d183c10bee 0x152412f82f700ce 0xd5c0198d5d0012) (w 0x42d780d100a2 0x1340068d8707ca 0xc0138067006e 0x3600c80a1016a)))) (q (q (q (w 0xdc00681211139 0x3404880a0801b 0x244013400d804e 0x197c2fe40378142) (w 0xbc08a88d8808f 0x3467488e2809b 0x2b7a001c0190006 0x2324028c083110e)) (q (w 0x156c16d40559132 0x1541d8881a80af 0x35740048549119e 0x9c05083570066) (w 0x3400c8003145e 0x193c1218a9080ab 0x2074247861105ea 0x3344ed80090ab2))) (q (q (w 0xc0138033184a 0x1a60068055117e 0x83c32f868d03c5 0x25f47698b570c1a) (w 0x9c1ad80b500b2 0xd5c6ae8009091e 0xa1c04740598066 0x24218805911ae)) (q (w 0x1341ab80331aba 0x15c45f80190006 0x10ec028881d05ee 0x236c44e800100d2) (w 0x28405a8027001a 0x2d8c6c3400180aa 0x33c2a081591036 0x28bc0068027016a))))))) (q (q (q (q (q (q (w 0x3d451788c30032 0x24c0008019001a 0xdc00680190002 0xe1db802a8003) (w 0x3a006c1af0559 0xb74015400f8aee 0x9e3b386848033 0x3a201bc54909dd)) (q (w 0x3122026cd510c6a 0x12ac08640519dc2 0x156c254867b0a3a 0x3b43604055929a) (w 0x3f42a280aa80b3 0x1be141821280d3 0x189a041c4310671 0x1aa047c49f05d2))) (q (q (w 0x3f406183250086 0x36401540438002 0xd4424a841910ea 0x9a035c00104f6) (w 0x2a4c49240278a6e 0x24e07083fc8123 0x23a050c54d0121 0x11640318bed1cc2)) (q (w 0x2594368874d0f5e 0x1bac37686ef13de 0x424031c5ed0dca 0x244c0508827011f) (w 0x2441898027124e 0x1ac03388b31232 0x400388cd1126 0x9e5498091180a)))) (q (q (q (w 0x18cc32582c7018d 0x1714431819303f6 0x271401b865f085e 0x182c2038c4b08a2) (w 0x2440008317095a 0xb145a64037804e 0x9e0008027006e 0x36412b81b11169)) (q (w 0x106443a8467061e 0x63413d83510412 0xea01bc9250002 0x23bc00388cd192a) (w 0x301401b8925004e 0x9e0008275124a 0xde000830f1895 0xc1a01dc00104e9))) (q (q (w 0x3640c2406b8002 0x40494091816e 0x24600080908127 0x222050c435067d) (w 0x22627b86d30ada 0x7840f282110e05 0x2ae00081b506a2 0x24c07b80ff0055)) (q (w 0x377a044c4f70112 0x24e000827b0372 0x2ce00082b7060d 0x24443a80ab1169) (w 0x9ec0c683510412 0x67c40640918002 0x233414e82e50086 0x22447e80070122))))) (q (q (q (q (w 0x2d6000863704f6 0x203403287ab0e29 0x209c05a816d0086 0x30c48980910bda) (w 0x1c04488fd119a 0x22cc48c808f0002 0x244c466809100ce 0x22447e80070186)) (q (w 0x312032c00111de 0x10c138880d0776 0x2442f6806701fa 0x1c0618913119a) (w 0x10e000808911fa 0x9c40258e4707bd 0x9c34880fd06ae 0x22413d80c3000e))) (q (q (w 0x19449380430002 0x21d4608404391de 0x224c15b80391d2e 0x413d88ef0086) (w 0x23340488c950087 0x25c45a404b800e 0x9f4425809303da 0x7542a585390e4a)) (q (w 0x41ab827b0c6e 0x253c19f869a80cb 0xbf457186e70336 0x12c4938065104e) (w 0x135c2c785110b5e 0xf0403f856b083a 0x9c1a489191166 0x19c06189130bda)))) (q (q (q (w 0x1c46680430122 0x150447e404b8002 0x29c2ef40658096 0x39d203fc5ed049e) (w 0x159c2b28483129e 0x41c4a48b030dce 0x5ec1c984708113 0x2c443638e5d12c2)) (q (w 0xccc649894d13de 0x2abc35c86e50dd6 0x3b407781091296 0x209c17e807f0112) (w 0x9c25d85af00ca 0x17b403388b31232 0x233402183c10122 0x12c0618913000e))) (q (q (w 0xebc26140278002 0x183c2fe83571742 0x249c2be8bd50326 0x402588fd004e) (w 0x325405988fc804f 0x1c46680430122 0x1092003c0271126 0x21d400389271dfa)) (q (w 0x9ec0138893056e 0x6c1fb40078002 0x1d7c386805f039e 0x413a80068037) (w 0x9e26687a4800f 0x5c2021c2fd0b2a 0x1e244f6874f0fda 0xffc17e805712c6)))))) (q (q (q (q (q (w 0xbf4021855f004e 0x1ca4128402787fe 0x166c2ae80a08087 0x1322025cc5d0b2a) (w 0x17e4ce894f1486 0x19600081510479 0x1a5a025c04b0d25 0xb8a03fc6930416)) (q (w 0x182c58280898cca 0x27b421a8dce811f 0x2466ec825b0eee 0x21cc1a78a1d096d) (w 0x2c5204bc00116ae 0x2b437340a18c1e 0x75a053c109163e 0xffc02e40ad8002))) (q (q (w 0x1b4039802a80bb 0x1ce00080dc80db 0x7da05ac0010309 0x414d40b78002) (w 0x3160008298817b 0xa72063c001056d 0x414f40cb8002 0x33e000831e819b)) (q (w 0x36206ec0010c6d 0x407040d98002 0x39e000827a81c3 0x64a074c0010305) (w 0x40cb40f58002 0x3fe000829281f7 0xc82080c001062d 0x41d341058002)))) (q (q (q (w 0x44e0008412821b 0x105a08ac0010f95 0x4186411b8002 0x4860008422823b) (w 0xb3a014c0010051 0x421241238002 0x4ae000844e824b 0x1402096c00108cd)) (q (w 0x43d4412f8002 0x4ce000852e8263 0x19aa09bc00107f5 0x437a41398002) (w 0x52600087bc828b 0x1c120a9c0010e35 0x403e41578002 0x56e000875880fb))) (q (q (w 0x1dc20aec0010eb5 0x42d8415f8002 0x58e000877882c3 0x1f520b4c0010f81) (w 0x43f0416f8002 0x5ce000883682e3 0x27a0bac00104f9 0x442d409f8002)) (q (w 0x5ee000887082ef 0x30a08bc001022d 0x443e40c38002 0x5fe00081f882fb) (w 0x3520c1c0010f65 0x401c40d58002 0x61600082ba8073 0x36a0c4c0010509))))) (q (q (q (q (w 0x407140db8002 0x636000818c81c7 0xd420c5c0010315 0x406f418f8002) (w 0x646000820881bf 0x112a0c9c0010831 0x41bc41958002 0x666000841e832f)) (q (w 0x12520cdc00108f1 0x416a419f8002 0x69600084048343 0xe120d3c0010625) (w 0x40ea41ab8002 0x600084ce8363 0xaa02fc67900bd 0x183c04441bb81b6))) (q (q (w 0x226396809701ea 0x1b9c05d83231c09 0x7ea04bc1030cf2 0x125c236837b1d82) (w 0x70615e806a837b 0xb020e2c2d10f11 0x1f3403f41c789fe 0x39ac3678df480ff)) (q (w 0x29a472e41cf8d92 0xe3c0e7841d00fe 0x8c1e48b17072e 0x8e03384a30cf2) (w 0x17621d805d07b9 0x249409681af0841 0x6440c7818d01ce 0x3f41ed407f8302)))) (q (q (q (w 0x1c33788de839f 0x11b40e741d3831e 0x63c0c68421035e 0x166c23a80e70322) (w 0xb9447e84cd0f4a 0xec0c8807f03a6 0x7ec1698baa839f 0x26c4263838d01c6)) (q (w 0x6bc1728a790fd6 0x39c0c7818d0842 0x127400f40e38322 0x7cc2368197037a) (w 0x71c07189270c82 0x63c0c9819f039e 0x66a00fc1d300fe 0x2bc34d802d0c02))) (q (q (w 0x258c49389ed0fda 0xb9447788fd1e02 0x19bc0c781930322 0x74c00f807f031e) (w 0x5bc06a802a805b 0x38e0c7819301ce 0x59c76e868b0d69 0x63424b8ed3037a)) (q (w 0x11c67a41678322 0x209c578892702ce 0x23bc25180ab01c6 0x64c0c8818d000e) (w 0x7c016807f031e 0x224a00fc18103a6 0x19bc00f81910342 0x56401a401f831e))))))))) (q (q (q (q (q (q (q (q (w 0x11e01d88de805b 0x1c46f407f800e 0x10a408b809481c7 0x18f45e4804117de) (w 0x192411d81bf12d2 0x93c406849b0a0e 0x30c07380070486 0x3762020c60b003e)) (q (w 0x7ea04ac06118e2 0x4cc01581db191e 0x1bf408f416781ce 0x166c3c485630eee) (w 0x30405f8bed0b2a 0x2fe4f880f1067a 0x2dc457f83591371 0x184029805b017e))) (q (q (w 0x154a029c01f0b5e 0x103c5f785bd0192 0xabc07f8167000e 0x3ec77080fd01ce) (w 0x16e24d808f01ea 0x6fc12e823b0c91 0x203424d805b07aa 0x7c061804f00c2)) (q (w 0x23c07a80510c16 0x68c020876501ce 0x23c0b680f500a2 0x106352801f01ce) (w 0x13e07e854f021d 0x22cc41380631945 0x203202dc8cd00ce 0x13e00f824f009e)))) (q (q (q (w 0x328a031c2f3003d 0x68c5a787150dda 0x13c03183311892 0x233428985ed00b6) (w 0x7c07380070082 0x30c48984d713e2 0x249a020c92511fa 0x104027c925034e)) (q (w 0x84714802a8083 0x121407e85771076 0x3e770800e8043 0x117c330848b088d) (w 0x2e8202dc60b171e 0x56400740639c96 0x93c02d880d020a 0x3f400f80c30486))) (q (q (w 0x5242a18062801f 0x5b402881f1022e 0x3c5a7875d0346 0x328c2f686eb0da2) (w 0x182c0698037119a 0x1c3528913124a 0x7c02080c301ce 0x3d4050400f809e)) (q (w 0x90c127880d0d0e 0x32145bc4037803e 0x26744a789a70b36 0xd9c20487470e9a) (w 0xb9417d82eb006e 0x2f9c50b88270ab2 0x19e44598a8914c2 0x30c489807f001e))))) (q (q (q (q (w 0x11ec048404191fa 0x32bc2b180bb0aba 0xd746498a4f14a2 0x19e445984d713e2) (w 0x3c0208333003e 0x12a027c8fd00fe 0x1c544a78965134e 0x12e33c870f0e1a)) (q (w 0x7340e8801701d1 0x16bc38e86ff0096 0x26147074017803e 0x13c00b805185f6) (w 0xcd41998c490346 0x39c47e80410662 0x19e445984d713e2 0x15dc01b4017801e))) (q (q (w 0x285c17282fd104e 0xae201bc017001e 0x1a4c12483390f42 0x24ec50b8e0f0cfa) (w 0x188c3108965129e 0xd9c20487450e8e 0x135c4f885af006e 0x30c489800f0cf2)) (q (w 0xb201bc0170b1e 0x25202dc01f0186 0x68c02d880d049e 0x3f42bb8c49055e) (w 0x39c00b80370662 0x1b9c61a4017803e 0x16bc0b680e900be 0x5444134037803e)))) (q (q (q (w 0x184406803500a6 0x12c37f80370396 0x135c4f885af0e3a 0x7c00b85ed1166) (w 0xabc1998335009e 0x23f462481a301fa 0x30c489807f001e 0xde07380410662)) (q (w 0x15645fe80831b71 0xcd41998051006e 0x16bc47e8041009e 0x8201bc00f0cf2) (w 0x17b4466803709fa 0x30c489801f002e 0xe7c3a68362802f 0x8600f85af05fa))) (q (q (w 0xd5c4a185890069 0x93c406815102c6 0x249c00f80c301ce 0x115412d4037802e) (w 0x1ba44d3859b0b2a 0x1d1c3a4874d133a 0x84413803706ce 0x3c47e84d713e2)) (q (w 0xe7c3f6402180fe 0xd740f788270cfa 0x16bc122824b006e 0x3c00b84d713e2) (w 0xde03f8021003e 0x5d402281270361 0x7c06180e7037e 0x3ec09480ca8083)))))) (q (q (q (q (q (w 0x8e40158127029e 0x594099804103b6 0x39c4a180fd04fe 0xfcc41340458b12) (w 0x1624022803502a2 0xcc401b81631286 0x30c07385af0042 0x1fc007835b003e)) (q (w 0x202007c017124e 0x203424e864b0c3e 0x135c4f88243049e 0x3c03f86410c1e) (w 0x23342f68017124e 0x8600f80c31226 0xad201bc01f05e6 0x2d3c03d81a31822))) (q (q (w 0xcc436884eb0d6a 0x328c01b85ed0dd6 0x190404488cd0042 0x7c073800f0aea) (w 0x5c49380c31226 0x3ec06d80ca801f 0x2f240b48ee0802f 0x5f409781bf000e)) (q (w 0x30c07e81150236 0x3e0078185003e 0x23ba010c33102b9 0x38a01bc03b001e) (w 0x1042022c0370e7a 0x29d44c4404b82aa 0x2032027c24f101a 0x15145238035012a)))) (q (q (q (w 0xad40d181550186 0xd600f804f01ce 0x327a00bc0e7002d 0x328406a880d04d2) (w 0x39c1988ee10362 0x291c0a6404f803e 0x3fc08e8ed30472 0x180454c8b4280a3)) (q (w 0x5c2e3880d05ca 0x3ec1d680db015a 0x13c01a8efd00a7 0x8a01ac01f092e) (w 0x8e1ff801f0b5e 0x12c1af8b57148d 0x5bc0b48efd00b7 0x233424b8035009e))) (q (q (w 0x22cc33c80e70046 0x20f448c80c31226 0xdc1ff84a3008a 0x7c426f402381c6) (w 0x1514523804b029a 0x55400f80c3002e 0xad402880e7056a 0x7a00bc15501ce)) (q (w 0x5a402d403580a6 0x13c01a8efd002e 0x8c2f688cd092e 0x19e40228913107a) (w 0x128c1ff801f0186 0x30aa00bc03701c6 0x33bc0a740238066 0xac32481110c1a))))) (q (q (q (q (w 0x18c404982310472 0xce1ab80e7056a 0x10407a8ed319dd 0xd5c07382b502ea) (w 0x5dc09a8cc2806b 0xd404980330083 0xce01183570186 0xcc07c80411df9)) (q (w 0x30c01388270046 0x3c28683571166 0x1c00b892711fa 0x29a007c03701c6) (w 0x3c46680670792 0x38c251801f11fa 0xdc48c80c31226 0x258c5ab81c4801f))) (q (q (w 0x3c26185fd0cbe 0x38c00b892706ae 0x3e01d8037003e 0x23ba00bc617037d) (w 0x3c449801f8262 0xce0078892804f 0x31c013806b0e79 0xd600388df0066)) (q (w 0x2b2c56285591a5d 0xe446f8035124e 0x1c0138033018e 0x1e01d800f01ce) (w 0x3e0bd81610055 0x9e06c80e10055 0x384019c18b0169 0xac06c811a806b)))) (q (q (q (w 0x63c0cf80351822 0x1c07388df00fa 0x6d4096800e806f 0x65477082b3035e) (w 0x23ba01cc18f01ce 0x3dc08d4037806e 0x67c01a802b01b2 0x23f2020c0e7031e)) (q (w 0x1ba425e4037806e 0x1d1c3a4874d133a 0xac05b8ee0808b 0x39c07e8133055e) (w 0x2f42025c19f031e 0x2a4021404f81ce 0x10dc1b28427195e 0x27452887470fea))) (q (q (w 0x249433c82fd099a 0x6dc0fe81951226 0x3f4157817d1dc2 0x12c413804f17e6) (w 0x22cc47e807d031e 0xdc07389f11126 0x33201bc8ef000e 0x5ec01580e10316)) (q (w 0x14606a81ba8087 0x14e675869f1cc1 0x60401bc01f006d 0xac40da802680b7) (w 0x694200405f8236 0x1ae03e805a80c7 0x8dc031407b800e 0xdc27d80e7030a))))))) (q (q (q (q (q (q (w 0x61401b406380b6 0x206033814280ff 0x235403f8d2b1186 0x16c01b88f500c6) (w 0x239201bc00700f6 0xde003803700d6 0x374a02dc3d10055 0x3ad2031c18f035e)) (q (w 0xf72035c18f036a 0x3bf401b84d70072 0xf740c780e7006a 0x1ee492803709ae) (w 0x4ac3488bad0885 0x1c12b818f01ce 0x63c07380dd02b6 0x20e78088de80ff))) (q (q (w 0x224c6e5882700fe 0xdc2b0807b0cf2 0xbe4548407b8302 0x1c7203fc5610496) (w 0x29f2044c3350666 0x26a46c8408f8d02 0x1fc2b0808f0e3a 0x1584455807f0112)) (q (w 0xdc49280751232 0xffc46f807b1126 0x86438e4075806e 0x1fdc17586ef0f1e) (w 0x1fe49d8a390ff6 0x22633c8bc50ac2 0x2de42ca80550f45 0x4c02c40558ac2)))) (q (q (q (w 0x115c0158e7b1552 0x2b5c6f88c2108b6 0x22cc6f580551226 0x372c0738bc512ae) (w 0x1c33c85611212 0x1c74379872517ba 0x22419883331cde 0x209c5e289191166)) (q (w 0x19e42b089091b96 0x31341b04013800e 0xdc2b0801300ab 0x20c03a807b1126) (w 0x4ac0ce4013806e 0x4e01d801280b3 0x2494080817f0289 0x8ba03ac013018e))) (q (q (w 0x262c62782cd060a 0x24640c18827194e 0xd6c2b080750cf2 0x237a03ac0370026) (w 0xdc2b080751ad6 0x11aa009c013157e 0xd1c2388ac70352 0x2c446fa8e5d177a)) (q (w 0x1b94375894d13de 0x17bc03383c10212 0x23d40c2818101ae 0x23dc47c88a509ae) (w 0x4c01b88fd005e 0x3bcc1584075800e 0xdc4f78bbd0346 0x1c073801311ea))))) (q (q (q (q (w 0x3bcc073805e80f7 0x6140738013006a 0x68c781893a80bf 0x3ac08a82b10662) (w 0x25944f7818501ce 0xa417280ba8107 0x16a4041807b020e 0x23dc01b818511ea)) (q (w 0x32cc0038013005e 0x17ac27388c300ce 0xbc47b818500be 0x4c03a88f511fa) (w 0x1444104029800e 0x48408980ab15e2 0x222447e81850332 0xa446a83ff0946))) (q (q (w 0x24f202fc013006e 0x25942138083012e 0x16a447c88a5129a 0xa446a83ff1112) (w 0x23dc02f85eb006e 0x4c47a88fd005e 0xb5c3904075800e 0x31846c88c351cf6)) (q (w 0x1d43a286e50efe 0x2294444805f178a 0xffc33c88f511f2 0x4c01b802911aa) (w 0x4c47e8abf000e 0x13f424b808c8027 0x18a014c0070a7e 0xd40ad872500ee)))) (q (q (q (w 0xec484403781ce 0x6dc6f4405f800e 0x12d407b8a8302e6 0x67c0ca81610056) (w 0x1d600380e7031e 0x28c5b086650031 0x125c27e8d5b07a6 0xe540758b708033)) (q (w 0x10409688df025e 0xa44668075031e 0x163c3cf805f1ade 0xa43cf40418026) (w 0x20446f40298b1e 0x35bc02f88cd00eb 0x1e7c02080290a7e 0x1e7c0e180130b1e))) (q (q (w 0x2332014c0130b1e 0x237c02580690102 0xb2020c0131446 0x177c651880d0032) (w 0x31240c7874f0dde 0x29e4198804f0fde 0x10441382fd142e 0x15dc09880e71126)) (q (w 0xa40098d6f0026 0xec477402980be 0x3bf401c40298052 0x1e7c1ee80e7006a) (w 0xb626b80130b1e 0xbf406280dd104d 0x4640b8403985ca 0x10c013802b0256)))))) (q (q (q (q (q (w 0xb9c0ef4041806a 0xcc477080df04c6 0x3bf402081b500d6 0x39c01a8039006e) (w 0x63c016835b0d22 0x62c77e40378052 0x1ac02880cd017a 0x18c0198efc8073)) (q (w 0x1ac01c8051023a 0x61c028403381ce 0x1cc05b80cd1dfa 0x39c0198ee101be) (w 0xdc46f84a3107a 0xb6014818f005a 0x4c01681c11125 0x1c02c80b4805b))) (q (q (w 0x177c52687468067 0x7201bc2fd0cf2 0x1fbc77e874f00f2 0x24e453c809914ea) (w 0xcc401b880d02b2 0xde17e8a16803b 0x209c49282fd003a 0x135c24b85410136)) (q (w 0x2cc449802d0052 0x149c014401d8026 0x3b440d640398026 0x5e41cc89450da2) (w 0x1b2c36086e70dd6 0x19c2f781c90786 0x3b436540418e0e 0xe4457b86e7020e)))) (q (q (q (w 0x1c740208e170c06 0xbf401b83350666 0x249433c8bc50162 0x23342f780670072) (w 0xb4014805f003a 0x2cc44988b31232 0x15403f401d8026 0x3bf201bc3ff0cf2)) (q (w 0x3b84012814b0a42 0x15644c4809900e2 0x2464650880d006e 0x128c41e81551166) (w 0x125c059889307fe 0x292436340258026 0x2bfc25180ef01da 0x19e45e284a31cde))) (q (q (w 0xe602f802907fe 0x19c62b84831859 0x159c2b288cd0bde 0xe46508037004a) (w 0xffc2518679178a 0x2cc449801d11be 0x163c01689191166 0xec014805f0026)) (q (w 0xab400b800e8027 0x614073802f02ba 0x5422a86e0801f 0x166c2ca8203014a) (w 0x1b9c3d28a7f0212 0x2464266809d008a 0x5646f882705fa 0x5e2af83c70091))))) (q (q (q (q (w 0x254434d84330365 0x4dc59e401d8c06 0xd5400640258056 0x92006c18f01ce) (w 0xaac0864025804e 0xab401f834f01be 0x56c01281b50562 0x340c780e7006a)) (q (w 0x14408e80cc804b 0x63c0b188ee8053 0x2ba015c013124e 0xb60098927031e) (w 0xd5c34b86770d69 0x2b142ac8013124e 0xbf4073899b01d6 0x258c4f687ed07fe))) (q (q (w 0x140c58029104e 0x237c0c7800d005a 0x17242d68927004a 0x1c009802b06b6) (w 0x249c0008912800b 0x60c08013000a 0x5aa002c013124d 0x224c15e81ab0342)) (q (w 0x60c08001000a 0x3624d806d00c9 0x4c4688a2f124d 0xa651788fc804b) (w 0xae517809f1249 0x28bc392800d0675 0x8ac0e5402d8002 0xbac06581ef02da)))) (q (q (q (w 0xb845a180b905ca 0x1bac37686d10e9a 0x2034030824f005a 0x39c06e8725001a) (w 0x940158a2f1232 0x2a42016c0130002 0x412783f91c6a 0x5c00e876e805f)) (q (w 0x12200bc2fd00ae 0xe8c71a840f0776 0xf459380090862 0x17ac00b401d8c52) (w 0x42c01840178002 0x10c40b88e07010a 0x74593800900da 0x5c4898629007a))) (q (q (w 0x1df436e802f101a 0x3ac0768e6b0d96 0xbf430288b31232 0x30d4517807d1212) (w 0x5e08180070002 0x19f41b4814706c5 0x1b9c376894f0e9a 0x18141ab8023002e)) (q (w 0x2424016882705fa 0x940158a2f1232 0x5e00380130002 0x4940a9813f02bd) (w 0x28bc00ec893018e 0xac00b80288057 0xa846a64017804a 0x3740ad803306aa)))))))) (q (q (q (q (q (w 0xa6000818501ce 0x5e00b803b1199 0x11cc0b8815700b5 0x4f40a0813b12b6) (w 0x15f449c8d530c5e 0x942488a2f0a06 0xbfc00b4025802e 0x252a00bc047004a)) (q (w 0x48417280270042 0x4c03389270226 0x6e41f540218002 0x4e405a8123004e) (w 0x39c0108897018e 0x4600980170022 0x6a010c03b013d 0x36ac4f786c10346))) (q (q (w 0x3b4077822d0ede 0x1364029856b01d6 0x39c48985a90782 0x17bc1a488b31232) (w 0x4c00080671212 0x35745ec401b800e 0x39c6f880dd0006 0x2aaa001c00706ae)) (q (w 0x31ec3308c6d0ab2 0x37c40018b27004e 0x1444492801b0c52 0xd5c01080e707ca) (w 0x1c000807d09ae 0x6e014800e8007 0xd5c010835b0006 0x6c47e40038002)))) (q (q (q (w 0xd6c01083570006 0xe0008011002e 0x3c0a9813f0311 0x61407383571336) (w 0x8400e80290002 0x1f2001c0110006 0x237c46a80d109ae 0x1c00b83e50006)) (q (w 0x4c1f680038002 0x36dc29f8086801f 0x3e001800f000e 0x3c46f8d6f01a1) (w 0x1c001801707ca 0x1c03e88fc8007 0x12ec001400f8002 0x5e22680ce8023))) (q (q (w 0x22c00b8cdb0239 0x8ac34c8c3a802f 0x2d0c17082eb03de 0x43028061049e) (w 0x3cc269401b8026 0x544005806f0222 0x2e0008357001a 0x6c00ecc1b0e8d)) (q (w 0x2464489800b101a 0x1c00183ff1212 0x7bc11580948017 0x93c5a182e105d6) (w 0x4c000800307fe 0x340a880168037 0x203400e801a801b 0x2c9c0268009001a))))) (q (q (w 0x181448c800b0c52 0xd5c01183ff1212 0x2e00380010006 0x88c0ba8e210195) (w 0xb8417282eb03de 0x37c402886051686 0x24006880d01ce 0x244c3148b27009a)) (q (w 0x8c1ab800b0bd6 0x242447e80151232 0x224c466800f07fe 0x4c0018001000a) (w 0x3c00e80070022 0x98006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,84),(2,2081016),(3,229),(4,136354475802696),(7,16644833366),(8,213),(12,127008694264009),(15,16644579414),(29,249),(46,117661972267093),(58,1117009262599020585),(114,17114603677),(115,179),(146,17114341526),(169,17114579137),(223,1035923583015108649),(226,187483377172521),(579,1148544913673625790),(607,186922815889476),(766,17114808545),(800,140202833797292),(1185,140202162405542),(1190,3383639),(1201,22817726549),(1246,999917878962102407),(1275,103065538357658600845492284),(1693,1540353673946374166),(1732,140203706155199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xf9400781c5097d 0xc0048909072a 0x250a004c0070002 0x6432081f1037e) (w 0x142ba89bd01ce 0x2334000800909fa 0x121c3148d888017 0x27dc4b1400d892e)) (q (w 0x209c17e85fd0cee 0x3448985a901ca 0x128c02e88cd1212 0x224c004800b11de) (w 0x1c0088003000a 0x4008890900ea 0x7c000c03b000e 0x253469d8152800f))) (w 0x3ac00389630efe 0x40018005024a 0x76 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h44 h58 h59 h64 h79 h81 h91 h110 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3903,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),Z1851,Z2753⟩,⟨⟨Z258,Z4066,Z258,Z258⟩,(R u121 (R u91 Z1274 91) 121),(R Z2034 u56 56),(R u57 Z3118 57)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4140,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1518,Z2257,Z3495⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),(R u79 Z2421 79),Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u101 Z1890 101),Z2823⟩,⟨⟨(R Z349 u69 69),Z4083,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1368 91),Z2064,(R u110 Z3204 110)⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),Z4160,(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,Z1544,(R u110 (R u101 Z2307 101) 110),Z3524⟩,⟨(R Z934 u81 81),Z1737,(R u110 Z2472 110),Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u110 (R u101 Z1933 101) 110),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1429 91),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3321⟩,⟨(R u79 Z758 79),(R u91 Z1584 91),(R u110 Z2368 110),Z3612⟩,⟨Z989,Z1773,(R (R Z2589 u116 116) u122 122),Z3787⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4033,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1220,(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,(R u85 Z1493 85),(R (R Z2194 u44 44) u59 59),Z3380⟩,⟨Z819,(R (R Z1628 u28 28) u64 64),Z2388,Z3653⟩,⟨(R Z1037 u116 116),Z1815,(R (R Z2642 u116 116) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z1862,(R Z2777 u56 56)⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,(R (R Z1309 u10 10) u28 28),Z2044,(R u121 Z3143 121)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z4145 u60 60),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1529,Z2266,Z3505⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R u79 Z2427 79),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R u120 Z2837 120)⟩,⟨⟨Z369,Z4087,Z369,Z369⟩,(R u91 Z1378 91),(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,Z1549,(R u101 Z2316 101),Z3550⟩,⟨Z946,Z1752,(R u57 Z2490 57),Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u101 Z1938 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1438,(R u110 Z2144 110),Z3327⟩,⟨(R u79 Z773 79),Z1588,(R u110 Z2372 110),Z3616⟩,⟨Z1008,Z1785,Z2594,Z3810⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,(R u120 Z1224 120),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨(R Z511 u76 76),Z4126,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1503,Z2201,Z3434⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2404 u15 15),Z3660⟩,⟨(R Z1041 u116 116),Z1824,Z2650,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3917,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1104 85),(R Z1868 u116 116),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z331 79),Z4074,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2050,Z3158⟩,⟨⟨(R u79 Z645 79),Z4149,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1536,(R Z2274 u76 76),Z3510⟩,⟨Z926,Z1724,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3721⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,(R u85 Z1156 85),Z1905,(R u120 Z2841 120)⟩,⟨⟨Z396,Z4093,Z396,Z396⟩,(R (R u91 Z1391 91) u123 123),(R u121 Z2100 121),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u110 Z710 110),Z1553,(R u110 Z2356 110),Z3564⟩,⟨Z968,Z1757,Z2554,Z3775⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4024,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1205 u56 56),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1461 21),Z2158,Z3335⟩,⟨(R u79 Z805 79),(R u79 Z1595 79),(R u110 Z2376 110),Z3620⟩,⟨(R Z1014 u28 28),Z1798,(R Z2616 u59 59),Z3821⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,Z1229,(R u101 Z2000 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4131,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,Z1510,(R Z2220 u123 123),Z3445⟩,⟨Z895,(R Z1654 u128 128),(R u79 Z2412 79),Z3666⟩,⟨(R u85 Z1060 85),Z1837,(R u37 (R u21 Z2710 21) 37),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u37 Z1875 37),Z2797⟩,⟨⟨(R u79 Z335 79),Z4079,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1337 u122 122),Z2055,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u79 Z656 79),(R Z4156 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1540,(R u37 Z2290 37),Z3517⟩,⟨(R Z930 u81 81),Z1728,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u37 Z1911 37),Z2851⟩,⟨⟨Z403,Z4100,Z403,Z403⟩,(R u91 Z1422 91),Z2112,(R Z3263 u123 123)⟩,⟨(R u79 Z751 79),(R (R Z1579 u15 15) u27 27),(R u110 Z2362 110),Z3570⟩,⟨(R u91 Z979 91),Z1763,(R Z2565 u58 58),Z3782⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4028,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1216,(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z495,Z4117,Z495,Z495⟩,(R u85 Z1484 85),Z2181,Z3351⟩,⟨(R u79 Z812 79),(R u79 Z1599 79),Z2382,Z3645⟩,⟨Z1023,Z1808,Z2633,Z3833⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4047 u60 60),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1256 u27 27),Z2020,(R u57 Z3106 57)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4135,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1514,Z2251,Z3454⟩,⟨Z899,(R Z1658 u128 128),Z2416,Z3690⟩,⟨(R u85 Z1068 85),(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1079 21),Z1853,Z2770⟩,⟨⟨Z262,Z4067,Z262,Z262⟩,(R u121 (R u91 Z1277 91) 121),(R Z2035 u56 56),(R u121 Z3132 121)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4141,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1519,Z2260,Z3496⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R u79 Z2424 79),Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z1891 101),Z2824⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u91 Z1369 91),(R u57 Z2067 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4161,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1545,(R u110 (R u101 Z2310 101) 110),Z3525⟩,⟨Z936,Z1749,(R u110 Z2474 110),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u101 Z1934 101),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1431,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322⟩,⟨(R u79 Z765 79),(R u91 (R u79 Z1585 79) 91),(R u110 Z2369 110),Z3613⟩,⟨Z992,Z1774,(R (R Z2591 u116 116) u122 122),Z3789⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4035,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1221 120),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨(R Z506 u76 76),Z4123,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1496,(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z823,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2390,Z3654⟩,⟨(R Z1038 u116 116),Z1817,(R (R Z2644 u116 116) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R Z1865 u116 116),(R u120 Z2790 120)⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2045 120),(R u121 Z3144 121)⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,Z1530,(R Z2271 u76 76),Z3506⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),(R u79 Z2428 79),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u120 Z2838 120)⟩,⟨⟨Z372,Z4088,Z372,Z372⟩,(R u91 Z1384 91),(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z705,Z1550,(R u101 Z2317 101),Z3557⟩,⟨(R Z957 u27 27),Z1753,(R u121 Z2516 121),Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4021,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,(R u110 (R u101 Z1939 101) 110),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1446 u76 76),Z2145,Z3328⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),(R u110 Z2373 110),Z3617⟩,⟨(R Z1010 u28 28),Z1788,Z2607,Z3816⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1504,Z2205,Z3436⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,(R Z2408 u15 15),Z3661⟩,⟨(R u21 Z1052 21),Z1825,Z2651,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R u85 Z1105 85),(R Z1869 u116 116),(R u120 Z2794 120)⟩,⟨⟨Z332,(R Z4076 u60 60),Z332,Z332⟩,Z1325,(R u120 Z2051 120),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),(R Z4151 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1537,(R Z2275 u76 76),Z3512⟩,⟨Z927,Z1725,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3722⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R u120 Z2842 120)⟩,⟨⟨Z400,(R Z4097 u60 60),Z400,Z400⟩,(R (R u91 Z1392 91) u123 123),(R u121 Z2102 121),(R (R Z3259 u123 123) u128 128)⟩,⟨Z714,Z1557,(R u110 Z2358 110),Z3566⟩,⟨Z969,Z1758,Z2560,Z3776⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4025,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1206 u56 56),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R u85 Z1475 85),(R u110 Z2161 110),Z3337⟩,⟨(R u79 Z806 79),(R u91 (R u79 Z1596 79) 91),(R u110 Z2377 110),Z3632⟩,⟨(R Z1015 u28 28),Z1799,(R Z2618 u59 59),Z3823⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,Z1235,Z2009,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4132,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1511,(R Z2221 u123 123),Z3447⟩,⟨Z896,(R Z1655 u128 128),Z2413,Z3668⟩,⟨(R u85 Z1062 85),(R Z1839 u44 44),(R u37 (R u21 Z2716 21) 37),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u37 Z1879 37),Z2798⟩,⟨⟨(R u79 Z343 79),Z4080,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1338 u122 122),(R u120 Z2056 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4157 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1541,(R u37 Z2291 37),Z3519⟩,⟨(R Z931 u81 81),Z1729,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3754⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4001,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u37 Z1912 37),Z2852⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,(R u91 Z1424 91),Z2117,Z3317⟩,⟨(R u79 Z753 79),(R u91 Z1580 91),(R u110 Z2365 110),Z3608⟩,⟨(R u91 Z980 91),Z1765,Z2574,Z3783⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4029,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1217 120),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨Z502,Z4118,Z502,Z502⟩,(R u85 Z1487 85),Z2188,Z3372⟩,⟨(R u79 Z813 79),Z1606,Z2383,Z3649⟩,⟨Z1027,Z1811,Z2636,Z3835⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4048,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 (R u91 Z1265 91) 121),Z2022,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),Z4136,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1515,Z2252,Z3456⟩,⟨Z901,Z1659,(R u79 Z2417 79),Z3694⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z1855,Z2771⟩,⟨⟨(R Z270 u5 5),Z4068,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2042,(R u121 Z3137 121)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4142,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1520,Z2261,Z3500⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2425,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z365,Z4085,Z365,Z365⟩,(R u91 Z1372 91),(R u57 Z2070 57),Z3211⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u46 46),(R Z4165 u60 60),(R (R (R Z697 u10 10) u16 16) u46 46),(R (R (R Z697 u10 10) u16 16) u46 46)⟩,Z1546,(R u110 (R u101 Z2311 101) 110),Z3545⟩,⟨Z942,Z1750,(R Z2486 u128 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u110 (R u101 Z1936 101) 110),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1433,(R (R (R Z2142 u10 10) u46 46) u58 58),Z3323⟩,⟨(R u79 Z771 79),(R u91 Z1586 91),(R u110 Z2370 110),Z3614⟩,⟨Z1001,Z1775,(R Z2592 u122 122),Z3791⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,Z1222,(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨⟨(R Z507 u76 76),Z4124,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1500,(R Z2196 u59 59),Z3432⟩,⟨(R Z829 u76 76),(R (R Z1630 u16 16) u64 64),Z2394,Z3656⟩,⟨(R Z1039 u116 116),Z1818,(R (R Z2645 u116 116) u123 123),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3915 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1086 21),Z1866,(R u120 Z2791 120)⟩,⟨⟨(R Z297 u69 69),Z4072,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 Z2047 120),(R u121 Z3150 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4147,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1532,(R Z2272 u76 76),Z3508⟩,⟨Z924,Z1712,Z2429,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨Z388,Z4089,Z388,Z388⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u110 Z707 110),Z1551,(R u101 Z2320 101),Z3559⟩,⟨(R Z962 u27 27),Z1754,(R Z2537 u81 81),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u110 (R u101 Z1940 101) 110),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4111 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1449 21),(R u110 Z2154 110),Z3331⟩,⟨(R u79 Z775 79),(R u91 (R u79 Z1591 79) 91),(R u110 Z2374 110),Z3618⟩,⟨(R Z1011 u28 28),Z1796,Z2613,Z3817⟩⟩,⟨⟨⟨Z174,Z4040,Z174,Z174⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z516 12),Z4128,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1506,(R Z2217 u123 123),Z3437⟩,⟨Z883,Z1643,Z2409,Z3663⟩,⟨(R u21 Z1057 21),Z1828,Z2657,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1106 85),(R Z1870 u116 116),(R u120 Z2795 120)⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1328,(R u120 Z2053 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4152,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1538,Z2276,Z3514⟩,⟨Z928,Z1726,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u37 Z1908 37),Z2849⟩,⟨⟨Z401,(R Z4098 u60 60),Z401,Z401⟩,(R (R u91 Z1393 91) u123 123),(R u121 Z2106 121),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u110 Z715 110),Z1562,(R u110 Z2359 110),Z3568⟩,⟨(R u91 Z970 91),Z1760,(R Z2562 u58 58),Z3778⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4026,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1213,(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,(R u85 Z1481 85),(R Z2167 u122 122),Z3339⟩,⟨(R u79 Z807 79),(R u91 Z1597 91),(R u110 Z2379 110),Z3635⟩,⟨Z1018,Z1800,(R Z2620 u59 59),Z3825⟩⟩,⟨⟨⟨Z183,Z4044,Z183,Z183⟩,(R u57 Z1242 57),Z2011,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4133,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1512,(R Z2222 u123 123),Z3451⟩,⟨Z897,(R Z1656 u128 128),Z2414,Z3670⟩,⟨(R u85 Z1064 85),(R Z1840 u44 44),(R u37 (R u21 Z2719 21) 37),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3950,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u79 Z344 79),Z4081,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1339 u122 122),(R u120 Z2057 120),(R u110 Z3192 110)⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1542,(R Z2299 u46 46),Z3521⟩,⟨(R Z932 u81 81),Z1732,(R u110 Z2462 110),Z3755⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u37 Z1915 37),Z2858⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,(R u91 Z1425 91),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3318⟩,⟨(R u79 Z756 79),(R u79 Z1582 79),(R u110 Z2366 110),Z3610⟩,⟨(R u91 Z982 91),Z1770,Z2577,Z3784⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4031 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1218 120),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R u85 Z1488 85),(R (R Z2191 u44 44) u59 59),Z3375⟩,⟨Z817,Z1608,Z2385,Z3651⟩,⟨Z1029,Z1813,Z2639,Z3854⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4049,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1268 121),Z2026,(R u57 Z3112 57)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4138 u60 60),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1516,Z2254,Z3458⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),(R u79 Z2418 79),Z3696⟩,⟨Z1076,Z1846,(R u101 (R u85 Z2745 85) 101),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),Z1859,(R Z2776 u56 56)⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,Z1293,(R u120 Z2043 120),(R u121 Z3138 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1527,Z2263,Z3501⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R u79 Z2426 79),Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3958 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u101 Z1894 101),(R Z2830 u56 56)⟩,⟨⟨Z366,Z4086,Z366,Z366⟩,(R u91 Z1375 91),(R u57 Z2074 57),Z3231⟩,⟨⟨Z698,(R Z4166 u60 60),Z698,Z698⟩,Z1547,(R u101 Z2313 101),Z3546⟩,⟨Z943,Z1751,Z2488,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,(R u101 Z1937 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1435,(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3325⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),(R u110 Z2371 110),Z3615⟩,⟨Z1005,Z1782,(R (R Z2593 u116 116) u122 122),Z3792⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4037,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1223 120),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨(R Z508 u76 76),Z4125,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1501,Z2198,Z3433⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2399,Z3658⟩,⟨(R Z1040 u116 116),Z1819,(R Z2646 u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R Z1867 u116 116),(R u120 Z2792 120)⟩,⟨⟨(R Z298 u69 69),Z4073,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 Z2049 120),Z3155⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4148,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1533,(R Z2273 u76 76),Z3509⟩,⟨Z925,Z1723,Z2435,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨⟨Z393,Z4090,Z393,Z393⟩,(R (R u91 Z1390 91) u123 123),(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z708,Z1552,(R u101 Z2322 101),Z3563⟩,⟨(R u91 Z967 91),Z1755,Z2541,Z3764⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,Z1199,(R u101 Z1941 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1458 21),(R u110 Z2156 110),Z3333⟩,⟨(R u79 Z776 79),(R u91 Z1592 91),(R u110 Z2375 110),Z3619⟩,⟨(R Z1013 u28 28),Z1797,(R Z2615 u59 59),Z3820⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z521 12),(R Z4130 u60 60),(R u12 Z521 12),(R u12 Z521 12)⟩,Z1507,(R Z2219 u123 123),Z3439⟩,⟨Z894,Z1653,Z2411,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1830,Z2663,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u37 Z1873 37),Z2796⟩,⟨⟨(R u79 Z334 79),Z4078,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1336 u122 122),(R u120 Z2054 120),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,Z1539,(R u37 Z2287 37),Z3515⟩,⟨Z929,Z1727,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R u37 Z1909 37),Z2850⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R u91 Z1421 91),(R u121 Z2109 121),(R (R Z3262 u123 123) u128 128)⟩,⟨Z718,(R (R Z1574 u15 15) u27 27),(R u110 Z2361 110),Z3569⟩,⟨(R u91 Z971 91),Z1761,(R Z2563 u58 58),Z3780⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u120 Z1215 120),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨⟨Z492,Z4116,Z492,Z492⟩,(R u85 Z1482 85),Z2170,Z3341⟩,⟨(R u79 Z811 79),(R u91 (R u79 Z1598 79) 91),(R u110 Z2380 110),Z3641⟩,⟨Z1020,Z1801,Z2632,Z3830⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,(R u57 Z1245 57),Z2016,Z3105⟩,⟨⟨(R u91 Z554 91),Z4134,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1513,Z2250,Z3452⟩,⟨Z898,(R Z1657 u128 128),(R u79 Z2415 79),Z3689⟩,⟨(R u85 Z1066 85),(R Z1842 u44 44),(R u37 (R u21 Z2720 21) 37),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u79 Z346 79),Z4082,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1340 u122 122),Z2059,(R u110 Z3194 110)⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z4159,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,Z1543,(R u110 (R u101 Z2304 101) 110),Z3522⟩,⟨(R Z933 u81 81),Z1735,Z2468,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4011 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1427 91),(R (R (R Z2139 u10 10) u44 44) u46 46),Z3319⟩,⟨(R u79 Z757 79),Z1583,(R u110 Z2367 110),Z3611⟩,⟨(R Z985 u81 81),Z1771,(R (R Z2588 u116 116) u122 122),Z3786⟩⟩,⟨⟨⟨Z157,Z4032,Z157,Z157⟩,Z1219,(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z504,(R Z4121 u60 60),Z504,Z504⟩,(R u85 Z1490 85),(R (R Z2193 u44 44) u59 59),Z3378⟩,⟨Z818,(R (R Z1627 u16 16) u28 28),Z2387,Z3652⟩,⟨Z1036,Z1814,(R (R Z2641 u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨Z247,Z4065,Z247,Z247⟩,(R u121 Z1271 121),Z2029,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z558 91),Z4139,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1517,Z2255,Z3491⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),Z2420,Z3707⟩,⟨(R u21 Z1077 21),Z1849,(R u101 (R u85 Z2746 85) 101),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
