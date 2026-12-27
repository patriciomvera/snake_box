import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2638333 : Store4 := (node (node (node (node (node (lf 155653) (lf 8412526040113556504708) (lf 1695949) (lf 140754200477928)) (node (lf 756688309476966532) (lf 3288719399) (lf 119311307415701) (lf 3326231)) (node (lf 117110136283283) (lf 34088551759894) (lf 1859683) (lf 11275468816)) (node (lf 14832607373) (lf 106115691372719) (lf 1958123) (lf 16912810108))) (node (node (lf 1409359877) (lf 6715398561535624495238) (lf 15906513101) (lf 68726792364093)) (node (lf 1187857) (lf 12819226767) (lf 1108007568621060246) (lf 3260715)) (node (lf 1252030384766599174) (lf 8254906427) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 999903581619568790) (lf 141300197744817) (lf 139104127393965) (lf 126456051843126))) (node (node (lf 7231862348606289805445) (lf 368675) (lf 14027448463) (lf 1139548160517701820)) (node (lf 1812111379) (lf 797232803100295312) (lf 16846135515) (lf 3227973)) (node (lf 12282159239) (lf 68723839311917) (lf 131407143297191) (lf 12215148598)) (node (lf 10805780625) (lf 1728707) (lf 7449976881) (lf 15301640259))) (node (node (lf 7305658333200028598407) (lf 3288703013) (lf 14698586323) (lf 3227907)) (node (lf 1220629) (lf 32988906012708) (lf 16980353243) (lf 3277149)) (node (lf 972865490711117960) (lf 16980123837) (lf 8121032805) (lf 1925283)) (node (lf 10773132750418740527108) (lf 1026932878448541828) (lf 2056419) (lf 138552693194836)))) (node (node (node (lf 9518817198302440767492) (lf 56628540137479) (lf 1695939) (lf 2056315)) (node (lf 13758505101) (lf 3154436111) (lf 990909030104334484) (lf 3178789)) (node (lf 99516071190661) (lf 135801968320663) (lf 1876069) (lf 13087408144)) (node (lf 990895282853200012) (lf 12819292335) (lf 8389501029) (lf 13087703092))) (node (node (lf 4630683653) (lf 128104447402149) (lf 13758931085) (lf 68726725247036)) (node (lf 97317584773263) (lf 1450033) (lf 16711885013) (lf 3211569)) (node (lf 10268893319) (lf 12819325107) (lf 1892455) (lf 116558433779736)) (node (lf 1318945) (lf 1153027620231151792) (lf 1957999) (lf 138550679928886))) (node (node (lf 4764803079) (lf 10994736881380318609442) (lf 16040845519) (lf 7449862207)) (node (lf 3422740499) (lf 3557187603) (lf 9224371956933029675162) (lf 3227975)) (node (lf 18143619768329) (lf 11658900734477227950124) (lf 9076843046387410583718) (lf 1597475)) (node (lf 1335331) (lf 6778626117) (lf 7248609328) (lf 1925187))) (node (node (lf 1140924421) (lf 7315234853) (lf 14698569875) (lf 3318163)) (node (lf 29138736029701) (lf 32988905898004) (lf 16980353229) (lf 3195235)) (node (lf 1794203) (lf 16980091053) (lf 136904835915945) (lf 16912769148)) (node (lf 125905692598437) (lf 12027736546106338197510) (lf 1859763) (lf 136354743648356)))) (node (node (node (lf 1597573) (lf 96218610196615) (lf 1925339) (lf 1007707)) (node (lf 13758734477) (lf 4058562945784431820814) (lf 14967054535) (lf 3326245)) (node (lf 14295408773) (lf 1107986125593821334) (lf 486445941139456068) (lf 9664552976)) (node (lf 10403111055) (lf 35738356162593) (lf 8389500973) (lf 12080472116))) (node (node (lf 11074084997) (lf 128104984289417) (lf 8707854109071898083468) (lf 139105067180253)) (node (lf 6493974569610265067656) (lf 11215908654132681342992) (lf 136354006204568) (lf 3178813)) (node (lf 10268893319) (lf 16845856923) (lf 495453140528414758) (lf 15771828248)) (node (lf 4362346513) (lf 1153027620096835744) (lf 909391) (lf 125357211287616))) (node (node (lf 10134560903) (lf 1925293) (lf 14027440332) (lf 7382745150)) (node (lf 10403094675) (lf 12550840499) (lf 68725718605909) (lf 3195211)) (node (lf 17593863946248) (lf 12685107381) (lf 7047274597) (lf 14228414548)) (node (lf 811043) (lf 55531042086981) (lf 811091) (lf 16644595832))) (node (node (lf 84122371432583) (lf 12684992677) (lf 46734814781461) (lf 3178773)) (node (lf 10182836929063844724740) (lf 103366241173652) (lf 778319) (lf 3309933)) (node (lf 10805797013) (lf 35738356211759) (lf 136355080093864) (lf 1376323)) (node (lf 99517413499013) (lf 15503777927) (lf 2040055) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 127004935774343) (lf 7315497029) (lf 16846119099)) (node (lf 13892722831) (lf 16040468655) (lf 14161600663) (lf 3326247)) (node (lf 1237015) (lf 4094124083) (lf 486445941139210276) (lf 10200834072)) (node (lf 14966841499) (lf 292768064666468384) (lf 110016824868412175078228012) (lf 105565330604086))) (node (node (lf 13221601413) (lf 1044928033423917192) (lf 7449862223) (lf 141304224522429)) (node (lf 7674638256168252850312) (lf 106114751766697) (lf 6376087635) (lf 3211583)) (node (lf 12282159251) (lf 68723839311931) (lf 128108608413863) (lf 1376419)) (node (lf 1581217) (lf 680003) (lf 7449731119) (lf 136352327729216))) (node (node (lf 13355835527) (lf 1532067) (lf 6107603027) (lf 17249009856)) (node (lf 12013723795) (lf 12550824083) (lf 68725718556749) (lf 3342667)) (node (lf 7969714099905612644488) (lf 12953559221) (lf 860263) (lf 15436374118)) (node (lf 1859747) (lf 117111747289221) (lf 2056439) (lf 126458065109076))) (node (node (lf 92918464454789) (lf 15906349229) (lf 46734747664404) (lf 3211543)) (node (lf 99516071190675) (lf 1499191) (lf 770140) (lf 3187075)) (node (lf 14832328845) (lf 4228309039) (lf 909419) (lf 15436415078)) (node (lf 6641602578041397330052) (lf 57179302821896) (lf 2023607) (lf 16912449643))))) (node (node (node (node (lf 155655) (lf 1368103) (lf 1679555) (lf 140754200477912)) (node (lf 9731940485) (lf 4228259887) (lf 990910679573217476) (lf 3293467)) (node (lf 10268876933) (lf 105015642841239) (lf 6913040483) (lf 98965710602256)) (node (lf 846764701211852940) (lf 12953575607) (lf 1925347) (lf 100067638165556))) (node (node (lf 2483101701) (lf 8486285992611741450374) (lf 14027432077) (lf 68727664902236)) (node (lf 26940249612297) (lf 16040583343) (lf 1108004269683425430) (lf 3309867)) (node (lf 10268893331) (lf 4501284810151336230938) (lf 1044961022799544484) (lf 105563317338136)) (node (lf 999903581619568782) (lf 106115557105825) (lf 1135037413930598604) (lf 12214689846))) (node (node (lf 1105927) (lf 483373) (lf 14966972615) (lf 1153060608667254972)) (node (lf 3422724115) (lf 1466419) (lf 14832853147) (lf 3342661)) (node (lf 1253401) (lf 68723570810925) (lf 9076870068535266394310) (lf 12885426211)) (node (lf 12953329817) (lf 1859779) (lf 7382859880) (lf 15302418532))) (node (node (lf 1122313) (lf 4094042157) (lf 14295916691) (lf 3252619)) (node (lf 29138736029715) (lf 32988906012692) (lf 139103053717709) (lf 3293533)) (node (lf 155037179789339) (lf 12685058221) (lf 991337) (lf 16643981347)) (node (lf 10773348923200854310916) (lf 1630279) (lf 2056403) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 10846928735012479320070) (lf 1794255) (lf 1024123)) (node (lf 112711552868493) (lf 7449468967) (lf 990910679573102740) (lf 3195173)) (node (lf 117108257235077) (lf 855784546461073558) (lf 59930162520101) (lf 116557896908816)) (node (lf 990895282450497676) (lf 864796144299327662) (lf 7315693645) (lf 116560312827956))) (node (node (lf 4630814725) (lf 128104984289447) (lf 15906611405) (lf 141304224768237)) (node (lf 114910844559503) (lf 4362477615) (lf 14564368537) (lf 3244337)) (node (lf 12282175639) (lf 12819325083) (lf 56631493189671) (lf 125354526933016)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 909415) (lf 12885450816))) (node (node (lf 2617434119) (lf 1433773) (lf 14966972559) (lf 8188182622)) (node (lf 5570224147) (lf 3959873587) (lf 1810525) (lf 3293511)) (node (lf 18143619751945) (lf 106115557187765) (lf 9076870068535266164902) (lf 1335363)) (node (lf 303139) (lf 5167947781) (lf 1007715) (lf 1597547))) (node (node (lf 1677795333) (lf 7315365933) (lf 1744981) (lf 3326211)) (node (lf 46730922074117) (lf 103915996995749) (lf 1135028616763703500) (lf 3228003)) (node (lf 14698111123) (lf 1564735) (lf 136904835899561) (lf 12080971828)) (node (lf 99517145063557) (lf 15503843527) (lf 1728691) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 1053962173398220994) (lf 1007675)) (node (lf 918828891648401540) (lf 11879702695) (lf 16577716441) (lf 3211559)) (node (lf 14295670933) (lf 1107989974220062870) (lf 486445941139456036) (lf 15771762704)) (node (lf 14966546583) (lf 35738221944865) (lf 7315497005) (lf 15772057652))) (node (node (lf 13221568645) (lf 792726454291169416) (lf 1695823) (lf 139105067180221)) (node (lf 7674566190327676371080) (lf 106114751783081) (lf 1794139) (lf 3277117)) (node (lf 12282175639) (lf 9224227824150620029082) (lf 468430992672604198) (lf 136349643374616)) (node (lf 1297071879269580816) (lf 1597507) (lf 909359) (lf 126456722931776))) (node (node (lf 11208302727) (lf 1433763) (lf 14027440272) (lf 141304224751809)) (node (lf 12013707411) (lf 12148170899) (lf 6241820749) (lf 3244363)) (node (lf 17593863929864) (lf 139100906021045) (lf 66527500755045) (lf 15301640227)) (node (lf 1351843) (lf 55531042021381) (lf 811059) (lf 16912449603))) (node (node (lf 92918464454791) (lf 11611185293) (lf 51132995510293) (lf 3227925)) (node (lf 10182981044251920580612) (lf 99517749035156) (lf 1827035) (lf 3342701)) (node (lf 10403094669) (lf 4362592311) (lf 136355080077480) (lf 1597608)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 16712130743) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 127005875364007) (lf 7315628109) (lf 1135045110511911098)) (node (lf 11745222791) (lf 12819226791) (lf 14966907031) (lf 3162411)) (node (lf 30238247673875) (lf 4094124059) (lf 130307766132901) (lf 10939990040)) (node (lf 12819030159) (lf 35738289045536) (lf 139104127590605) (lf 13087719478))) (node (node (lf 11074183301) (lf 1044931881915957384) (lf 14027448519) (lf 1153060609606910172)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 8255168603) (lf 3326271)) (node (lf 12282159239) (lf 68723570860085) (lf 131407143526599) (lf 12080021539)) (node (lf 10805780625) (lf 811075) (lf 131407143362735) (lf 138551351017536))) (node (node (lf 11208417415) (lf 1925307) (lf 5704933395) (lf 3162371)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 12839492372788973043788) (lf 3162451)) (node (lf 972865490711134356) (lf 139101174472885) (lf 8121032807) (lf 876579)) (node (lf 1351717) (lf 125907840311429) (lf 2023651) (lf 14227955796))) (node (node (lf 92919001325701) (lf 15906218125) (lf 50583239688212) (lf 3227927)) (node (lf 117108257235091) (lf 34088551858214) (lf 6308986912) (lf 3219847)) (node (lf 14832607387) (lf 11732417495893935570990) (lf 876643) (lf 1376363)) (node (lf 8412526040113757855906) (lf 6979895304) (lf 2039929) (lf 16913358972))))) (node (node (node (node (lf 286727) (lf 30239724199943) (lf 1794253) (lf 136905708339416)) (node (lf 95117487743109) (lf 7449485359) (lf 990910679573217428) (lf 3211553)) (node (lf 12147957909) (lf 100617327796375) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 990879889287708812) (lf 12953575599) (lf 2056427) (lf 105565196386356))) (node (node (lf 4630585349) (lf 8486322024707295297670) (lf 14832738501) (lf 68727664902204)) (node (lf 97316511015049) (lf 16040452239) (lf 1108007568620961942) (lf 3326251)) (node (lf 100615582834835) (lf 12819341499) (lf 1062975421309026468) (lf 10201096216)) (node (lf 999903581619536014) (lf 141300197630113) (lf 1067481769849749676) (lf 15772074038))) (node (node (lf 1543577607) (lf 483375) (lf 16040714439) (lf 8255299679)) (node (lf 5570207763) (lf 3691421747) (lf 16846151899) (lf 3162439)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 9076870068535266394278) (lf 12886237248)) (node (lf 12953329809) (lf 1613893) (lf 60480388137008) (lf 15435874371))) (node (node (lf 1140924423) (lf 7315267629) (lf 1794259) (lf 3260675)) (node (lf 46730922074131) (lf 29140413874196) (lf 14832804045) (lf 3318163)) (node (lf 1269907) (lf 139100905971885) (lf 136904835916005) (lf 16644333688)) (node (lf 99517413531813) (lf 6912860231) (lf 2056371) (lf 15301697636)))) (node (node (node (lf 1204357) (lf 10847144907794593103878) (lf 1925327) (lf 8389615707)) (node (lf 11610988677) (lf 4228243471) (lf 14564352199) (lf 3227941)) (node (lf 117110136316053) (lf 1107989974220161190) (lf 55531981545509) (lf 125353990062096)) (node (lf 990895282853150860) (lf 1581121) (lf 7315693613) (lf 125356405981236))) (node (node (lf 9463472261) (lf 128104984289445) (lf 14832738445) (lf 141304224768221)) (node (lf 114908697043081) (lf 4362477613) (lf 16711884953) (lf 3309873)) (node (lf 1253527) (lf 16845889723) (lf 61029808136231) (lf 126454038577176)) (node (lf 2214797329) (lf 9445602264933595480224) (lf 7449927759) (lf 13087801408))) (node (node (lf 4764917767) (lf 1417379) (lf 16040714383) (lf 8188182590)) (node (lf 3025491222364862709779) (lf 3691405331) (lf 6241869909) (lf 3342663)) (node (lf 17593863946260) (lf 12953559227) (lf 9076870067985174806694) (lf 1597603)) (node (lf 319523) (lf 6778691653) (lf 1007699) (lf 1925315))) (node (node (lf 1677860873) (lf 11879686309) (lf 51132995625029) (lf 3350935)) (node (lf 46732801155093) (lf 103915996881045) (lf 1826911) (lf 3309923)) (node (lf 14698373275) (lf 35738356244535) (lf 136355080093924) (lf 12215189558)) (node (lf 125906229469349) (lf 13893165191) (lf 1126035161941164210) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 100616656707719) (lf 1679437) (lf 16980599003)) (node (lf 9731956871) (lf 12819243183) (lf 14967054487) (lf 3227943)) (node (lf 117110136283269) (lf 9076653868811560468630) (lf 468429893160960036) (lf 136349106503696)) (node (lf 12819062927) (lf 35738289143856) (lf 68726792429645) (lf 136351522422836))) (node (node (lf 10000375941) (lf 1044931881915957412) (lf 6375989319) (lf 141304224653533)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 6376104027) (lf 3309885)) (node (lf 12282159251) (lf 1548349) (lf 495453140528185382) (lf 138548666662936)) (node (lf 1319065) (lf 565315) (lf 7449927759) (lf 12885778496))) (node (node (lf 13355786375) (lf 1532079) (lf 14027423888) (lf 17249042680)) (node (lf 14161191059) (lf 12550856883) (lf 8389369941) (lf 3260747)) (node (lf 119307280490633) (lf 16980091067) (lf 7047274597) (lf 15302156388)) (node (lf 1368227) (lf 97926681115943859833552900) (lf 679987) (lf 16913031292))) (node (node (lf 92919001325703) (lf 15906218149) (lf 50583239802948) (lf 3277077)) (node (lf 10182981059645083369476) (lf 846776247694688404) (lf 1827023) (lf 3285391)) (node (lf 12684845205) (lf 4362592303) (lf 1925227) (lf 14228455508)) (node (lf 125905692565637) (lf 6979895364) (lf 2023655) (lf 16643981419)))) (node (node (node (lf 873787397950718084) (lf 127005338427527) (lf 14027432133) (lf 2072701)) (node (lf 13892706439) (lf 11745419407) (lf 1108007568621060294) (lf 3195179)) (node (lf 30238247673863) (lf 8254890043) (lf 130307497435301) (lf 11275534360)) (node (lf 855771900466610318) (lf 35738154827808) (lf 139104127590573) (lf 116560447045686))) (node (node (lf 13221666949) (lf 1044931881915941000) (lf 14966989007) (lf 1153060609606910140)) (node (lf 1204243) (lf 106114751766673) (lf 6376087579) (lf 3350935)) (node (lf 1237127) (lf 35738221977645) (lf 131407143526567) (lf 12080930868)) (node (lf 12953329817) (lf 1614019) (lf 131407344877742) (lf 14227767363))) (node (node (lf 13355901063) (lf 1053944579064430754) (lf 12470404363979179180050) (lf 3187075)) (node (lf 12013756563) (lf 1482805) (lf 139103053766869) (lf 3277139)) (node (lf 972861642219094152) (lf 12953559213) (lf 8121032805) (lf 1925155)) (node (lf 55528894341157) (lf 125908377182341) (lf 2023635) (lf 15772319828))) (node (node (lf 92919001391241) (lf 8707709976289488437388) (lf 121510599237829) (lf 3277079)) (node (lf 12147925139) (lf 34088551858198) (lf 770080) (lf 83572547584016)) (node (lf 14832378005) (lf 106115691405495) (lf 1007723) (lf 1925288)) (node (lf 8412490009117514285188) (lf 6979878920) (lf 141303956185305) (lf 138555109113976))))) (node (node (node (node (lf 286739) (lf 56628540203047) (lf 1925325) (lf 140754200363224)) (node (lf 11611021453) (lf 4228243495) (lf 972894631594852500) (lf 3326241)) (node (lf 14295441557) (lf 105015642742935) (lf 15504023779) (lf 105562780467216)) (node (lf 990895282853200020) (lf 12819325111) (lf 1941613) (lf 12080144436))) (node (node (lf 2483200005) (lf 97318121824421) (lf 15906480325) (lf 68727664771132)) (node (lf 114908697059465) (lf 8781505959783715618958) (lf 1108007568218308758) (lf 3178801)) (node (lf 10268893331) (lf 16845873339) (lf 1062977070777794724) (lf 13087473688)) (node (lf 999903581216882830) (lf 869299194305052832) (lf 1135037413930401964) (lf 136351656640566))) (node (node (lf 2617319431) (lf 483363) (lf 13893165199) (lf 8255299647)) (node (lf 1812127763) (lf 3959857203) (lf 16846119067) (lf 3211591)) (node (lf 13745439023113) (lf 11658900736126696767532) (lf 8781695141208057757862) (lf 548899)) (node (lf 106113677861009) (lf 5704884293) (lf 7382827056) (lf 15436636262))) (node (node (lf 1677795335) (lf 4094009381) (lf 1728659) (lf 3293443)) (node (lf 46732801122323) (lf 270245118056103956) (lf 16980353237) (lf 3162467)) (node (lf 1532059) (lf 16980091061) (lf 128108608659625) (lf 16912449571)) (node (lf 95119098552453) (lf 6912794631) (lf 1859795) (lf 15772450916)))) (node (node (node (lf 1335429) (lf 100617059377319) (lf 1794243) (lf 8389615675)) (node (lf 13758472325) (lf 7449600047) (lf 14564352151) (lf 3309861)) (node (lf 12147925125) (lf 1107989974220161174) (lf 59930162274341) (lf 126453501706256)) (node (lf 14966841505) (lf 35738356260913) (lf 8389501005) (lf 126455917625396))) (node (node (lf 10000343173) (lf 128104447385737) (lf 15906480269) (lf 141304224768189)) (node (lf 114909770817673) (lf 4362477585) (lf 136903762026649) (lf 3326257)) (node (lf 100615582834823) (lf 12550824091) (lf 495453140528414790) (lf 10201423896)) (node (lf 4362346521) (lf 1153027620231053472) (lf 7449927727) (lf 116561118134336))) (node (node (lf 4765048839) (lf 1532077) (lf 8781650092566125265038) (lf 8188051518)) (node (lf 10134659219) (lf 12282405043) (lf 8389369947) (lf 3162443)) (node (lf 13745371906056) (lf 139101174472891) (lf 1908841) (lf 14227767331)) (node (lf 417827) (lf 5704818693) (lf 1007667) (lf 16643981379))) (node (node (lf 9739988966106397196292) (lf 15906250925) (lf 51132995624981) (lf 3211529)) (node (lf 46732801122309) (lf 103366241173668) (lf 778331) (lf 3342691)) (node (lf 12550627475) (lf 4362592315) (lf 128108541542568) (lf 12886278208)) (node (lf 125905424130181) (lf 127007486173319) (lf 16712130791) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 127005875314855) (lf 6241755205) (lf 16980598971)) (node (lf 11745239183) (lf 11879702671) (lf 14564253847) (lf 3309863)) (node (lf 7822230218758660702340) (lf 4228358203) (lf 486444291670442020) (lf 138548129792016)) (node (lf 14966546575) (lf 35738289143840) (lf 68726792429613) (lf 138550545711156))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 7449731143) (lf 141304224653501)) (node (lf 7674638256168252850316) (lf 106114751783057) (lf 6241869907) (lf 3326269)) (node (lf 1237139) (lf 35738222026805) (lf 495452590436827174) (lf 1376291)) (node (lf 1319057) (lf 581699) (lf 7449927727) (lf 15772155968))) (node (node (lf 11208351879) (lf 1925295) (lf 1728595) (lf 17249042624)) (node (lf 10403111059) (lf 12282388627) (lf 8389369933) (lf 3293515)) (node (lf 720660063086346376) (lf 106115557138605) (lf 8121032807) (lf 15435874339)) (node (lf 1466531) (lf 125908377247941) (lf 67076786634802) (lf 125358553464916))) (node (node (lf 84122371432581) (lf 12684992653) (lf 50583239802900) (lf 3162391)) (node (lf 10268876947) (lf 103366241058964) (lf 6376103969) (lf 3252619)) (node (lf 14832328853) (lf 4228341815) (lf 893035) (lf 15302197348)) (node (lf 125906229436549) (lf 4698177544) (lf 16577781943) (lf 16644923512)))) (node (node (node (lf 1089541) (lf 127005875298439) (lf 14832771277) (lf 68727732019293)) (node (lf 927837190414786694) (lf 16040452263) (lf 999917878626533526) (lf 3244331)) (node (lf 1252013892092182534) (lf 4228341811) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 999887088542466190) (lf 106115691421873) (lf 130307497500845) (lf 125356540198966))) (node (node (lf 13221798021) (lf 385069) (lf 16040730831) (lf 1153060609606779068)) (node (lf 1543675923) (lf 106114751733905) (lf 14967087323) (lf 3178821)) (node (lf 1499287) (lf 68723839311925) (lf 127008828350631) (lf 12214255651)) (node (lf 12953329809) (lf 1630403) (lf 131407344681134) (lf 14228676692))) (node (node (lf 13356032135) (lf 1417261) (lf 1745107) (lf 3195139)) (node (lf 7748434236364146507923) (lf 33538661834773) (lf 14832853205) (lf 3178845)) (node (lf 972865490711134344) (lf 139101174472877) (lf 860261) (lf 1335403)) (node (lf 55528894275589) (lf 954875284410613892) (lf 2023603) (lf 136353669906516))) (node (node (lf 684626317392527492) (lf 1433647) (lf 121510599237781) (lf 3293463)) (node (lf 14295408787) (lf 30239925518358) (lf 753696) (lf 10939924496)) (node (lf 14832279693) (lf 12953575611) (lf 1941739) (lf 16644374648)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 1153058410315186392) (lf 8412526037914533249156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a3ffc4e70c81 0x532185c30b0bbe 0xd8c17b431381da 0xc3a0f8c10f03e2) (w 0x7ac17b4801859e 0x182c3274803821e 0x9c41398182900b 0x188c2e68474900f)) (q (w 0xf342af85189013 0x1734327480b8b12 0x203e07682e2901b 0xd641784811858a) (w 0x197434481e29027 0x151240ac0090cb6 0x193240bc5df0bd2 0x1b40a848198b56))) (q (q (w 0x20762e782fc9037 0x129240fc2c505f9 0x18ea24fc49f0bba 0xe1412e44a58bb2) (w 0x6f40af482186fe 0x20962ab85c69047 0xc3a413c5d10a29 0x182c32548298bf2)) (q (w 0x20b6305864c9057 0x7940f687e704b9 0xdcc327482f83a6 0x20ce10c80609063) (w 0x67241ac1b502bd 0x177c1784837836a 0x20ee0da81569073 0xb9241ec2b904b9)))) (q (q (q (w 0xa2417d483f858a 0x6d40cf4289851a 0x21060488188851b 0x2092334c6690cfd) (w 0x1b9436b467f8b56 0x210e12483ff0d46 0xbc2422c2150621 0x79417b484785a6)) (q (w 0x92433686a49093 0x212e22f84848d4b 0x21361c182150615 0x18fa427c2d7061d) (w 0x185c12e485186ce 0x19ee37b867a90a7 0x215608281070f15 0x121242bc5ab0ca1))) (q (q (w 0xb3c178485989ce 0x1a06336868090b7 0x7242ec26d04b9 0x1caa3e8c7650fa2) (w 0x59400e485f8aba 0x218e0b280de90c3 0x219e07f886585ae 0x21a610b85f70a95)) (q (w 0x44c435c36705e1 0x21be107830a90db 0x1cd2438c2c305c9 0xe0c187487389aa) (w 0x21de2f584a290eb 0x193a43cc3730735 0x17ac188487b8c22 0x1854264487d8bba))))) (q (q (q (q (w 0x22060de815690ff 0x11e2441c4e10825 0x1a8c12448858baa 0x11a40b584c88d47) (w 0x1d042fc8310910f 0x21aa444c1d503ae 0x1624314486b859e 0x223604180b09117)) (q (w 0xbea447c60b0c4d 0x16243eb489186e6 0x224e313862509aa 0x225614d8293074d) (w 0x58244bc33f111d 0x85c3ba48998206 0x22760b980b09137 0x17b244fc4270b4d))) (q (q (w 0x175417148a18c32 0x22961e283f49147 0x1812453c5cf1061 0x22ae29c88a98bde) (w 0x1a7c456c6f70cc1 0x6a427e48af8012 0x148c13a85a69163 0x9d411e48b38a3e)) (q (w 0x97245ac5a704de 0x22aa45bc35306ca 0x22b436948ab8952 0x186a456c3ff0012) (w 0xb5c2f6830f065a 0x22ee26b84f89173 0xb8245ec33f0c49 0x18c1fb48bf858a)))) (q (q (q (w 0x230e2e585129183 0x11d2462c2cf05e5 0x138426448c7879a 0x232e30a88c982d2) (w 0x232a466c1690991 0x1cc41df841308ca 0x166c28f48cb87d6 0x233e1e283cd0e56)) (q (w 0x1812468c59b0a41 0x234e29c85ef091a 0xb6446ac6170bd9 0x7a400e825d11af) (w 0x166c28f852107b6 0x236e2e982fa91b3 0xfd246ec2c505f5 0x84c46c872b0abe))) (q (q (w 0x7542f783e3077e 0x1ca4467873100be 0x1c7429c853f1156 0x972465c8cb11a6) (w 0x220a1aac35506d2 0xf4218488389d2 0x104c12e801d0b42 0x6240b4816701a2)) (q (w 0x10c64418355031a 0x104c00e8615110d 0x220c21880890106 0x7401d827c919f) (w 0x62430b80d104ba 0x108c0558641031a 0xd5446784510842 0x220c0ea829d013e)))))) (q (q (q (q (q (w 0x67c195838a8157 0x19b43354423834a 0x19b616980de8cd7 0x8f4291826f113d) (w 0x11ea44fc1ed0a42 0x17b419880df01c2 0x74246849705b2 0x148c0f78605119f)) (q (w 0x22d42cf842704ba 0x234e02f81d5077e 0x7bc30288cf04b9 0xefc469852103d2) (w 0x1354398805f03aa 0x188a467c7290e6a 0x157c39548d38b0e 0x23061f188c1119e))) (q (q (w 0xb642f686090c45 0x181412e801d091a 0x147c0f481ef0b0e 0xf141e6872b0a46) (w 0x7541df88c1119f 0x1cd426a873100be 0xefc46748c18e52 0x1354398805f03aa)) (q (w 0x1ca41f183f50e6a 0x237e2e88510919f 0xf341fa48e188ea 0x230646088ce91c7) (w 0x2302467c60b11a5 0x14fc29c85ef0426 0x9c412e48c19156 0x200417982f1070e)))) (q (q (q (w 0xb542f648e5859e 0x69424b860491cf 0x23ae1e2851e91d3 0x230646588c10e39) (w 0x74423c0fd108d 0xb5412e48cb9006 0x23be087886a91db 0x2372478c60b0c45)) (q (w 0x124430248f386e6 0x230646085390bde 0x97247ac6150bd9 0x185430b84130b42) (w 0x220c1aa86430c7e 0x23e62f7860091ef 0x6e447448fb8a72 0x23f60ed82e491d3))) (q (q (w 0xeaa47fc33f0c4d 0xf343d8490186fa 0x24162c4879e9207 0x17fa483c1af09fd) (w 0x226c3ce49098952 0x24362c886249217 0x1e72487c5c10c49 0xd74410491191e6)) (q (w 0x244e0dc83b1075e 0x21e248ac3cd08f5 0x188a48bc2a9035e 0x148248cc60b0b12) (w 0x135447f491b91a6 0x24543cf491d8c16 0x24860dc83aa923f 0x198633186610011))))) (q (q (q (q (w 0x11da331c1b90349 0x1dda491c2e50baa 0x6b427f4925922a 0xa7414d88e8924f) (w 0x24a60b381a091d3 0x1e32450c4651141 0x4640a6492b879a 0x24be1e6879e925b)) (q (w 0xc3a498c2a90735 0x24ce0ea821b11da 0x24d630e838d0cad 0x24bc10b83cd0eed) (w 0x101420388b8926f 0x148401f801d07be 0xb3c17748b98a3e 0xb5419685ec9273))) (q (q (w 0x86c0ea825d1266 0x200c169801c9277 0x84c12e493d85e2 0x24d649a88fa927f) (w 0x1dda4a0c5890f19 0x246a4a1c6230b12 0x22e42bf893b04ea 0x115c4a18605092e)) (q (w 0x17c0ea85ef077e 0x182c30e853f0a72 0x22e24a1c21708d6 0xefc3028497091a) (w 0x250e4a184749173 0x24ea4a2c36b0c99 0x15fc13a8497091a 0x24dc28f85230c0a)))) (q (q (q (w 0x17bc17c8943078a 0x24de26a853f0a72 0x20fa4a1c1670311 0x59c12e494781da) (w 0x6a40d281a1053a 0x195c41084ff03aa 0x234c28f494983aa 0xf7a4a5c4d50c16)) (q (w 0x148411e842700f2 0x88438182b903d2 0x252427f824b035a 0xefc3c2879303aa) (w 0x1354235861d00be 0x3b423d49499296 0xf1426a8949129b 0x181424884971296))) (q (q (w 0x252e278864e9293 0x1b3c12483ff06f2 0x78c491494f8d36 0x1f944a7865d0d12) (w 0xf3c1e683c70ea6 0x11ec23b83b508b2 0x182c313833b0686 0x9224a7c4d501da)) (q (w 0x240c23d48af915e 0x3b44a7891e92a3 0x2504311491f89aa 0x24dc4a4891f1283) (w 0x182c29f85390bde 0x24d447d88c109aa 0x24d60f98938923f 0x186c12a88b90441))))))) (q (q (q (q (q (q (w 0x119c16984050bda 0x148401f801d07be 0x17c0ea83bf0a3e 0x182c26a88d29173) (w 0xf7c20388b891a7 0x147c290803f03da 0x17bc1df891f11a6 0x1874235853f0a72)) (q (w 0x234e483876e9173 0xcfc07685cf05c5 0x241c3c248ff91fe 0x1a7e34f8248926f) (w 0x6bc4a4c4d509fd 0x1b4e36983fe929f 0x232a492c4d51249 0x6fc04f48cb86b2))) (q (q (w 0x1874465865692a7 0xd2c12e495583aa 0x247c4aa892492af 0x22e447d805f077e) (w 0x24962af88e29173 0xbc416788e90441 0x181424883591196 0x17c0ea83bf0cae)) (q (w 0xd4412e48cb8c3a 0x232c48f48e986c6 0x38447d85390bde 0x173431348b99172) (w 0x18c0a948cb88ea 0x25561f18924923f 0x109c1ef80331169 0x235a4acc5210a46)))) (q (q (q (w 0x7a400e825d08ce 0xfc43048d783de 0x257601d82f092b7 0x256c28f81fd03f6) (w 0x17b4315862f034e 0x7ec16182fa83f7 0x92c14e829b06e6 0x80c0ea82210eda)) (q (w 0x256e018808083f7 0xefc05884530861 0x10c6139826d0efa 0x1c044afc2af0735) (w 0xb5c187836b036e 0x1dda4b0c3bf003a 0x7d60fa8963924a 0x7d44b080ab0861))) (q (q (w 0x1df40fd821b1276 0x7541f1876f035e 0x12344ad84910ca6 0x23ec2f78605092e) (w 0x14e429f88c107d6 0xbc20fac3bf00be 0x235412e41fb84e2 0x1e32138c1e505a6)) (q (w 0x80c492879f11e6 0x10c449287b08863 0x15fc1ef851e8863 0x17b246ac8d7080e) (w 0x10c416982710b0a 0xf8c1df801d11aa 0x14e402f81d50bde 0x84c10b846b0a7e))))) (q (q (q (q (w 0x7ac0f7843091ab 0x12340fa821711aa 0xf8c47d86530c0a 0xb920fac5390bde) (w 0x194c300443181da 0xbbc31785ec91ab 0x22443d2825c91af 0x256e10181d506ca)) (q (w 0xaec38349619006 0x25843db806d04ba 0x54c0ea8063047a 0x1edc0f8825c92c3) (w 0x2584070893c92cb 0x7541df896512b6 0x6bc4b2493d80be 0xb4c168801d127a))) (q (q (w 0x7541df88d70586 0x2ac211493d80be 0x6a40d787b70157 0x2ae0db80aa92b7) (w 0xca40d380a90341 0x97430b85ed065e 0x1b411e87070576 0x1e14076815300c6)) (q (w 0x2ac04f40a98f6e 0x69a055c3bf00be 0x185c2f6832f0652 0x37606e82da92c3) (w 0x9f24b2c9250e19 0x104c4b282bb0116 0x18ac31786150a42 0x9740d380dd0bda)))) (q (q (q (w 0xefc05589610716 0x22e1f181d5127a 0x13242f6832f04b9 0x104c31a862b0b3a) (w 0x22a055c8d90a42 0x14e429f82170426 0x1e9447987928117 0x2a4101808b11b3)) (q (w 0x24f41df805f12b6 0x14e429f82170426 0x24943cf408b83aa 0xabc46c80ab10f2) (w 0x24f44ad80a90116 0x18142488497091a 0x80c0ea83e3077e 0x85c1f5853f00be))) (q (q (w 0x17bc29c88d50426 0x2a60d784fc8117 0x180446081f50115 0x2242045c5390bde) (w 0x69c0b882f50586 0x20c0c640ab834a 0x43c38081b702e3 0x4dc43c801d055e)) (q (w 0x23cc3b583670156 0x220c3b783bf035e 0x233420940ab877e 0x1df444186410b42) (w 0x14844b14883877e 0x123449d88830c56 0x17bc3028491092e 0xd541df83eb11ee)))))) (q (q (q (q (q (w 0x1df429c853f0436 0xcca441c3e303aa 0x13b405548d982ce 0x1db414e829b0152) (w 0x7543be88830442 0x1dbc1f5805f0406 0x22e04581f51182 0x22a055c06d0e01)) (q (w 0x22e29c85ef11aa 0x193a0fac59d0a41 0x1ac0a948838b9e 0x134c23a48d581d6) (w 0x197432d800891ef 0x197649287ea8cb7 0x5bc0d08953034d 0x7a400e825d1042))) (q (q (w 0xefc32e895903de 0x14e402f81d507c6 0x1fec1f5846b0a7e 0x181424b84910426) (w 0x5be3c085390bde 0x17bc0b786570c01 0xe0c1d3416f8a72 0x22e4045816e8cbb)) (q (w 0x5be1b588008117 0x22e60e581cf0861 0xbfa49dc1bf074d 0x7ac00e493d858a) (w 0x224416188d704e2 0xefc24687750426 0x14fc02f820303aa 0x23ec32987af0fba)))) (q (q (q (w 0x14e42f786050116 0x226a138c08b1216 0x9c43c589110116 0x194c04582030f5e) (w 0x132c242427191f6 0x9c645582709137 0x148a455c4a90c09 0x3a40a948d787ba)) (q (w 0x24460dc83a69217 0x17b4193832d0cae 0x7412e848d05b2 0x7bc11381e90c0a) (w 0x17c0ea83bf12b2 0x6540c449538fba 0x2ec0588451083e 0xcd41d38821010e))) (q (q (w 0x195c15f81b91126 0x18c036870b0c16 0x254c3eb855f07f6 0x23ec1f587750426) (w 0x17bc1f187dd0fc2 0x230429f853903aa 0x61a045c2710116 0xdac1cb427182ca)) (q (w 0x230604380b69127 0xb8c47dc5cf0c4d 0x61c041886092a7 0x2186240847d031a) (w 0x17b24acc0e10911 0x218a4adc46305ae 0x118c433496181fe 0x14e4455808a90cf))))) (q (q (q (q (w 0x224228408b8bde 0x7044b1c0b10172 0x259e256860492cb 0x22c29c89698bde) (w 0x25ae0b481868117 0x23ca4b6c1650339 0x3840ad496f8406 0x25ce0da815a92e3)) (q (w 0x189a4bac06307f5 0x117c250497789aa 0xcc419785ec92f3 0x16441a186248663) (w 0x25f6031815692f7 0x67a4bfc29d013d 0x6c427f498182ca 0x255e1ab89569307))) (q (q (w 0x26161a6835d04b9 0x148c4c3c4270a41 0x262e22f84869313 0x255a4c6c12b061d) (w 0x263e1d783ab056e 0x177c31e851b05dd 0x181e30386030bb2 0x18f42f2826d05dd)) (q (w 0x25c05c499184de 0x26562d5864a9327 0x17bc2b285070a91 0xb3c4ae8938932f) (w 0x266623384a292bb 0x255a4cdc5f90272 0x14924cec35b0ff6 0x240c23c499f878a)))) (q (q (q (w 0x268e28185309343 0x269602e805f0621 0x15124d3c4450b7d 0xa6c11149a98a0e) (w 0x26ae2f5887d061e 0x14c24d6c05302bd 0xe044c249af8b56 0x14ba4d8c3af0762)) (q (w 0x4cc44449b38b96 0x26de2c48624936b 0x26e625185390621 0x26ee0af802f02b5) (w 0x26f62f785650c09 0xeba4dfc10505ed 0xd5c4ab88210526 0xec415e88209383))) (q (q (w 0x25c15349c38756 0x255c4e08821056e 0xc324e0c9c306ae 0x59c0c349c58436) (w 0x272631e87fa938f 0x21724e5c5ab0fb1 0xbdc168885d852a 0x121a4e6c3b105e2)) (q (w 0x17a417749cf821a 0xff24e9c52113a3 0x17a417949d5878a 0x27662fa854c93af) (w 0x224e7c45f139d 0x9bc292466b8cd6 0xcd41b583aa93b7 0x277e10f831093bb)))))))) (q (q (q (q (q (q (q (w 0xbca4f0c0970349 0xa6c18849e383ee 0x171a4f2c2cf1002 0x17dc40049e78b56) (w 0x7ee0fd82f293d3 0x27ae101836b0615 0xc324f6c5ab0b89 0xa740d249ef86d6)) (q (w 0xc2a4f8c3890616 0x182432049f38526 0x279447249f58b0e 0x14c02b80b091cb) (w 0x26d617c89b493ef 0x27e61af834f04b9 0xeba4fdc5070a85 0x15324f9c38113e6))) (q (q (w 0xcc24349fd8b52 0x28061c1830a93ff 0x18f2501c5e10a49 0xbc44e685e50afe) (w 0x1faa4e6c35b0756 0x9cc0fe4a05879a 0x15c4bf4037806e 0xde0e9803692ff)) (q (w 0x186a16dc1d705b5 0x16042de461b8b0a 0xfce1df83f28b7b 0xf821efc3bd07bd) (w 0x75411043e1877a 0x8960ea82248443 0x16fa111c1d50445 0x15fc2d145bf8b02)))) (q (q (q (w 0x16962bf85a48b47 0x7f22d3c57f0b4d 0x74c0fc41fd83a6 0x7fe0e981fe83f3) (w 0x2002100c1d30401 0x17c44844a078be6 0x37619780dc9213 0x273a197c5f11155)) (q (w 0x74c42e48ab8956 0x269e2c089a690bb 0x1662409c1051025 0x73410545998aee) (w 0x8360e6820c8417 0xf5222ec3b908b9 0xedc1f443d5876a 0x7860e581e087d3))) (q (q (w 0x78a282c57b0a09 0x4ec42641e38396 0x273e2f9898c909b 0x24ca1b2c3651321) (w 0x15fc45a49338bee 0x26460df89c2916b 0x27024d5c5dd1355 0xef443049c1837e)) (q (w 0x270e2ac89e690c3 0x2240ac1cb1029 0x197c00446678cce 0x2633280088cbf) (w 0x922332c69b0491 0x1a84124469b8d3a 0x1a7636783fe8493 0xffa350c6d107fd))))) (q (q (q (q (w 0x1b5c1ff46cf8daa 0xffe36c83fe8da3 0x117236ac6dd08b9 0x1bac282445d8db6) (w 0x1b6637785048daf 0x141236dc6e90a09 0x1b9c28246dd8dda 0x19de37c86768a0b)) (q (w 0x1992362c6f90d89 0x1be434e46658df2 0x117637c845c8d3b 0x1a2a282c6f90a09) (w 0x1bec32f468b8df6 0x1a6e37d869a8cbf 0x1b6a350c6fb0d41 0x1bdc33946db8df6))) (q (q (w 0x1a3637b868c8ce7 0x1b0234ac6f70d29 0x1bdc36446c18dee 0x1b5e37b86d68d93) (w 0x922004c6f50011 0x1bd436742498dea 0x1a0e37286828d9f 0x1b8a365c6e50d95)) (q (w 0x1b9433346e38dca 0x1b4637286d08ccf 0x1a4235dc6bd0d75 0x1af434c46918d7a) (w 0x1ade35e86b68d33 0x1aba343c6bd0d0d 0x1f3400e46af8d7a 0x1026204801c8d7b)))) (q (q (q (w 0x721e0c3c10039 0x1d2400e43bd877a 0x1b9e3e5801c8dcb 0x721d9c3b30039) (w 0xf0c00e43bf877e 0x100e201801c8787 0x72207c40f0039 0x1f0c00e46e98ee6)) (q (w 0x1bb63df801c8dd7 0x72377c7ad0039 0x1e6c00e46f58faa 0x1be63e3801c8def) (w 0x7237dc7270039 0x1c2400e47278f12 0x6e00d8412803b 0x104a384c74d0825))) (q (q (w 0x5c20940118022 0x104e3b08708802f 0x37235ec7610d79 0x72437240dd83ae) (w 0x1b9e3af86e68dcb 0xf0a1d9c74b0765 0x74436c43c383b2 0x1b760e886dc8db3)) (q (w 0x1b6a282c1d10a09 0x74436b46db83a2 0x1ba639c86e88daf 0x1bb2375c7550dd5) (w 0x1d1437746ed8ea2 0x1bd63b486f48ddf 0x1be237bc7410ded 0x1c6c37d46f98eb2)))))) (q (q (q (q (q (w 0x1c2639e87268df7 0xc2a00ec6ff0039 0x15ac44f46ff9266 0x1d260db88608e4f) (w 0x22ba3a6c5870a49 0x1f423b9c2c9058e 0x1fdc00880170036 0x85c2fb85488f13)) (q (w 0x1eb616282e28f37 0x1efe0f682d305e5 0x1f0e07d810b0dd1 0x1e3a3e3c5890b91) (w 0x15743c647cb8b56 0x1f562b087d68f9b 0x1512430c5630b91 0x27dc188489f842e))) (q (q (w 0x2c2457c5f90282 0xbba499c2950542 0xdc0c649e78076 0x11644564a0985ee) (w 0x76c28a48ad88b6 0x11d407085d105ee 0x9d42d24a0b88f6 0x18f431f82ef0856)) (q (w 0x129a13ac5d90bbe 0x22141714a0d89da 0x18fc1378852941f 0x12a430148538c86) (w 0xadc12e4a118be2 0x46c3304a13857a 0x21ee277887a942b 0x170a50bc5e50c81)))) (q (q (q (w 0x178c2514a198b16 0x185c16888d89437 0x15dc2bc85c4943b 0x13cc23288c8943f) (w 0x4dc06f48c98c2a 0x3f40b282d308ce 0x1fdc50987149443 0x2433e4a238eca)) (q (w 0x51417e4a258242 0x1b443788598944f 0x28a620c847a8de3 0x28ae08d82cd05f9) (w 0xb3c516c13f10e9 0x133423a4a2f8bf2 0x133427784fa9463 0x28d628685d69467))) (q (q (w 0xd261a482490d65 0x7f233ac0090ce9 0x6dc3834a3784da 0x28ee276864e9473) (w 0x1e2251ec1150909 0x14ba51fc4f509e6 0x290e2818a418b56 0x4400b801b0ddd)) (q (w 0x291e28785c8948b 0x27d62e189f50c95 0x210a524c5cf05f5 0x13e42d8861309a6) (w 0x292e43d86510c9e 0x2c2526c5870b85 0x294604a8a4f810e 0x294e2bb85790b85))))) (q (q (q (q (w 0x72c0e885130ea5 0x295e21c85c294ab 0x170a50ac11d1429 0x18943fc4a598b56) (w 0x26da52dc5770afa 0x1ac41a24a5d8c16 0xf8252fc69d068b 0x63424484290072)) (q (w 0xb2c2eb4a618226 0x299627a849e94c7 0x1f42533c60f0c4d 0x1932534c137027a) (w 0x11d2535c283050a 0x1942536c3b9076a 0xfea537c283050a 0x29245354a7187c6))) (q (q (w 0x1bd2524c2830502 0xffa539c1410272 0xa041804a758d5e 0xc642eb4a778506) (w 0x16541e888e094f3 0x29ee19c8a668b2b 0x14ca07ac67501e9 0xf444564675809a)) (q (w 0x29f6536847708f6 0x144233ac04b0ce9 0xd6c49c4a7f8a06 0x1b8407284da9503) (w 0x2a0e36986cf0cc2 0x2a1617a85e50c7d 0x2a1e2be85790c95 0x2a261b786130c9d)))) (q (q (q (w 0x19d2545c41b0a21 0x117c2444a8d8a06 0x2a4627884fc951f 0x2a4e2cb82630c49) (w 0x175a54ac36f072d 0x3d230fc61f0a16 0xfc1de4a97817e 0x165c4618a929533)) (q (w 0x6c00b86ea9187 0xf145474a938022 0x2a7608a86f49537 0x26761ad87691339) (w 0x122254fc4ed1009 0x193a550c45f0226 0x74c54c4aa386d6 0x2a9609f83149533))) (q (q (w 0x2912553c4ed093d 0xf8c5534a458f6e 0x2aa6309864c954f 0x1baa555c179016d) (w 0x1b243694aad827a 0xce454a4aaf87d2 0x2ac622c8474952b 0x2ace27484e10f11)) (q (w 0x127a55ac6170c81 0xbf255bca69147e 0x44c42d48a7914e 0x10543c44ab986b2) (w 0x2af61f1849e9577 0x1214243842507c1 0x2b060068101157f 0x1b42561c01107c1))))))) (q (q (q (q (q (q (w 0x1b4a562c4f109de 0x28c2563c4f109de 0x12a42424a3188b2 0x13d45224ac988be) (w 0x10ec2284acb89e6 0x263c1518956959b 0x263e0df89911382 0xbba4e0c4d309fd)) (q (w 0xfa2567c1d703a6 0xf8c2534ad18d8e 0x152256ac11915a7 0x1ea256bc4a70bce) (w 0xcd44654ad989aa 0x16244704adb9416 0xd6417b4add89aa 0x2b861ac8ace95bf))) (q (q (w 0xefc0eb88f50825 0xdcc4534ae38786 0x150c14f8220914f 0x13b427e4ae58a92) (w 0x126444489aa95cf 0x279c178449985f2 0x279e30588189357 0x2da574c4670781)) (q (w 0xe244e24aeb812e 0x2bb604a80b0938b 0xde01b85eb05e9 0xff2577c6cd07d1) (w 0x10d427e4af180da 0x20c37c4af387ea 0x288405c80bb012a 0x44c17a4af5836e)))) (q (q (q (w 0x2be621383e095ef 0x2bee1db83b507e9 0x8da57ec3e507e9 0x81c17d4aff80c6) (w 0x82417f4b0186e2 0x1a7c3338a151607 0xf8c1fa4b058d46 0x2b6e1e68ada960f)) (q (w 0xb605c802d016d 0x782584c20f0619 0x3ac23d4b0b84d2 0x22c2a24b0d87a6) (w 0x12b43014b0f8a86 0x6b427e4b118be2 0x67c150809e9627 0x16ac4154b158342))) (q (q (w 0x48c09486e8962f 0x277e2fb89de9633 0xfca58dc3cd07f1 0x161c2884b1d80aa) (w 0x2c8609984a0963f 0x88a591c55d0eed 0x2c9602f829f0a82 0x1ba2593c6530c05)) (q (w 0x21f42514b2980e2 0x13b427c4b2b8266 0x2cbe22183f2965b 0x119c598c4a30942) (w 0x4a40af4b338be2 0x14ba59ac0710376 0x1de22d6c5ad07ca 0x1440b04b378ab6))))) (q (q (q (q (w 0x4b40ad4b3982b6 0xbcc0fd81fc9677 0x2cf62ce864083fb 0x69259fc4610911) (w 0x3844be4b41813e 0x3dc08186e89687 0x2d1e2838520968b 0x55a56dc56115b5)) (q (w 0x147a5a4c10300ee 0x2c25a5c5650a0e 0x128a5a6c0970526 0x3f43744b4f88be) (w 0x45408086e896a3 0x2d5602d822296a7 0x244a5abc2a90f8d 0x2c3a1a6c34d1426))) (q (q (w 0x2d662f785650a0e 0x2d6e2f785650c01 0x192a5aec6531421 0x1a343694b5f8b62) (w 0xd361a6899096c3 0xe9a5b1c3cd0a29 0x11e25b2c1bf1426 0xd8c49a4b67879a)) (q (w 0x2da608789e2926b 0x171a5b5c141169d 0x237c23c4b6d855e 0x140c2a8851291bf) (w 0x2d460878b508a27 0x11da5b7c4d709fd 0xbea5b8c4b50972 0x20b25b9c1cd039e)))) (q (q (q (w 0x11e25bac5a906d6 0x2dde1da83b901da 0x12125bcc5070bd9 0x22625bdc483007a) (w 0x4b4250489980f6 0x29b626a8a6c96fb 0xbdc17882d31531 0x2e060d7814c96ff)) (q (w 0x1ef25bfcb7f0911 0x243c3264a6d94da 0x2e0e16285d6921f 0xfd25c2c5a916b1) (w 0xed41db8b878ac6 0x2e2e0f682f69713 0x1512531c31d14c5 0x17d42514b8d844e))) (q (q (w 0x2e461b08642971f 0x12225c9c1bd02b5 0x1a340f14b958a3a 0x2e662cd8640972f) (w 0x54a5cdc3730729 0x110c2514b9d80da 0x12a42504b9f8942 0x28ec2504ba18be2)) (q (w 0x2e8e2718ac89477 0x2e960dd807d02ad 0xe5a5d3c5ef0bfd 0x10942434ba986e6) (w 0xcfc1cb4bab890a 0x2e9e2b28ba6975b 0x12825d7c3731031 0x127a5d8c49d00ba)))))) (q (q (q (q (q (w 0x2ed609e8bb387da 0x18142568b770e49 0x156429747258be2 0x2dde1dd83b70b56) (w 0x17c422f84a91761 0x2ee622485be976f 0x148a5ddc13d094d 0x16c2514bbd87be)) (q (w 0x2f063058bae977f 0x129a5e1cb890f9d 0x41c42c4bc587da 0xe9a5e3c45f0956) (w 0x178c31f4bc99042 0x17642f18bb09797 0x2f3e0948156979b 0x2eca5e8c4630909))) (q (q (w 0x141c2914bb38262 0x2f561a0890c97a7 0xb145ebc37305f9 0x2f6e13c85a697b3) (w 0x18125eec4651761 0x2ddc3e24bdf8ad2 0x2bea5f1c5ef17c3 0x2f8c3004be58a9e)) (q (w 0xcfc1704be397ca 0x2fa619787bc97cf 0x29b65f2832f14d9 0xf7c31b803d05ed) (w 0xcbc291852111a2 0x1c945f44be583da 0x1f042838be50f0e 0x2bec2a7855f0ee2)))) (q (q (q (w 0x29b43e98b770f8a 0x1272392cbc317c6 0x46417f47c187e6 0x434255884a94db) (w 0x119427984a095f7 0x2f0e23284a096ef 0x17225f1c5f30c09 0x6c41ce4be98b0e)) (q (w 0x2fb6070815697d7 0xc3a5f7c5f90629 0x85c1884bf18bd6 0x2fd608682f297e7) (w 0x17e402980551655 0x25e62fc89789657 0x2fde0f680f905e5 0x29025fcc1a902bd))) (q (q (w 0x15221dbc3bb076e 0x2312520c545134e 0x12042914bfb83da 0x12841f88ae897fb) (w 0x20ca574c5f5093e 0x1bb2419c3f1012a 0x16fa5ffc0f70206 0xb441774c018532)) (q (w 0xacc41e4c0383da 0x30162fa8544907b 0x301e20d84b507fd 0x210a473c5f711cd) (w 0x7e2604c37706f2 0xa2c1054c0b807e 0x1e6a606c52f0a66 0x105c1fa4c0f8a0e))))) (q (q (q (q (w 0x92435983469823 0x13f2609c28f062e 0x16b260ac3fb0292 0xd5455a45ad8ab2) (w 0x13544654ab584ba 0x5c00d86fa9197 0x19b260bc7310022 0x972336c4630202)) (q (w 0x18ec13c8c19864a 0x4ac1854c1b8c7e 0xec0178232983b 0x1dce3b982e2983f) (w 0x129a610c0fb090d 0x308e04f83eb0896 0x1a7a607c567181d 0x7344484b97972e))) (q (q (w 0x73c5f34c25839e 0x25ca5f3c73b0396 0x1cda613c4ad01c2 0x73417f4c298ad6) (w 0x4ac39f8c2b839e 0x309e6138c2d8232 0x1b92617c10913c5 0x43c3724c318276)) (q (w 0x15ac40587529867 0x30d63b387370396 0x23a2584c3811611 0x7344d74c378392) (w 0x162452a4c3983a2 0x1d5a61dc75314ab 0x132c44749af935e 0x1cdc2b389ae987b)))) (q (q (q (w 0x30fe2a781d1039a 0x30ea422c1411089 0x2d8a61fc54f187e 0x21b2620c1d10396) (w 0x21b661f8767059e 0x310e0f6836705dd 0xb3c6218c410ea5 0x1d3c61f87670a9e)) (q (w 0x2712436c73710da 0x3f461949c58bee 0x30fe1678311042a 0x30c40f5802f0471) (w 0x33c43683071887 0xc3402d8c32860f 0xb3c61f80cf060e 0x33c1848c42860f))) (q (q (w 0x30da184c30710da 0xb3c1778c338eba 0xc2c14a8234986f 0xc244368c37041e) (w 0x83c1c4830a90db 0x85406886e4986f 0x9741c3830b0666 0xec17681e5186e)) (q (w 0xc1c2ec830910da 0xbb6167875d0392 0xe2418581351861 0xbcc0f58c33041e) (w 0xbb617682cf05e2 0x1cda183c21b1351 0x17ac17942ed85da 0x5c00d86e48613))))))))) (q (q (q (q (q (q (q (q (w 0x159c39b43338022 0x26a61b58b7290db 0x1902618c5630ec5 0x132c2c38c33866a) (w 0x6c427f85c9073a 0x1cc4194c3f855e 0x17b429d84a69067 0x311620c83f49887)) (q (w 0x311e1768c250e7d 0x1b52624c4cb09f1 0x287441e46d58d9e 0x1d740e481b9074e) (w 0x2dcc1b5873706b6 0xbb439f8c250e86 0x309621383de943b 0x274a61aca1d1869))) (q (q (w 0x189c31183350b0e 0x202c3a9873703da 0x12a43a784d5186a 0x28743b3860b0396) (w 0x30d6276899493a7 0x28743b38c291875 0x17c44e986050a9e 0x311c488874293a7)) (q (w 0x30a608c84a69223 0x29563a9855d14a9 0x274c3b18a1d0ece 0x28760de8bc893a7) (w 0x24425e4c34b1805 0x26a4623874306b2 0x2f2441e82ed0e7e 0x1d740e48c470e86)))) (q (q (q (w 0x12dc36a42ed8e6e 0xbb617689d29223 0x55a4d4c4590bad 0x1b924e9c12f00ea) (w 0x55c188807b05ae 0x1b962fb821713a6 0x1cda5e4c6550755 0xbb45f346e58dca)) (q (w 0x139426f833297cf 0x6e41d84c038eba 0x311e45c87189877 0x3102480c9011079) (w 0x9ec2d24c418ac2 0x73c1724c4b885e 0x3136176873b0396 0x1c62627c0ed08ed))) (q (q (w 0x73c45c82e5184e 0x309e176873b0396 0x264a628c5e30911 0x155c61c4993856a) (w 0x314e2fb83069873 0x169262ac2d511b1 0x6bc1ce426f84de 0x31662a7832e98af)) (q (w 0x31641978569135d 0x7360e881cd0e6e 0x2b1a4d7c4d512a5 0x309c3a74c598d82) (w 0x4b44b941cd839a 0x309e03d816092e7 0x1d8a199c75d0665 0x244261cc1cd1872))))) (q (q (q (q (w 0x175c2d8841708e6 0xf8c32584f907ea 0x182425084a309da 0x1c0e785d90bc6) (w 0x158c3ad874703a2 0x25d23a3c1cd0ec6 0x6a424f815907c6 0x132c27c84ff09da)) (q (w 0x38419a87470c7e 0x73c61682e505c2 0x158c176873b0396 0x31323a3c1cd0ec6) (w 0x1d6e61681b512e2 0x13a4488c03f07bd 0x25c632185210a3e 0x123412e861711cd))) (q (q (w 0x170c2d48543060e 0x141c4b885870b3a 0x7242fc8c390eae 0xcd462087530eba) (w 0x7343b1856305c2 0x12ac3a781cb039e 0xc1e176873b0eb6 0xe3c3a181c30759)) (q (w 0xe3e1b583350552 0x161c31e85e112e1 0x1cfc5b9838f0b92 0x73c1708335060e) (w 0x1d3c62087530396 0x1d8c3ad85630956 0xc1e176873b039a 0x1cec27388b90e9d)))) (q (q (q (w 0xcd4170438f85da 0xbb439d81cb039e 0xfac2dd85428eb7 0x16742cd825d0666) (w 0x30e43ab875b0c86 0x17642f086170c2a 0x1c641c7875d0392 0x1d6c31f4333860e)) (q (w 0xc1c38c838f0666 0x12241e285168667 0x384076874f08be 0x1cec0e881cb189a) (w 0x1d6c321858705da 0x1c641c783330ea6 0x21b43a94307860e 0x1d1c255874f1882))) (q (q (w 0xcce18381cd0ec6 0x1cdc28a85670ea5 0x1d3c2738a8f078a 0x384199871901da) (w 0x1cec0e881cb189a 0x746183854f05da 0x744183cc390ead 0xcce5f381d18ece)) (q (w 0x27cc4d889851201 0xb820e4c75d0392 0x72439f8b7313ba 0xbb439d81cb039e) (w 0x1d0c61681c30e6e 0xbb439d8c470666 0x2a3c2b188a48393 0x303c1f183eb1806)))))) (q (q (q (q (q (w 0x1d3c18381cd0ec6 0x313407087370392 0x7343b181d114aa 0x2dcc1b589208393) (w 0x1d0c19a81c90e7e 0x72c0e78be705c2 0x7260e882ed0e76 0x17b20e8c1cd1861)) (q (w 0x374183c1690c36 0x2bcc1f443338662 0xfd41fe86c50296 0x2a3c1a383c50d62) (w 0x30e430e84e7071a 0x3840e886550cb2 0x22e417082e50e9e 0x9040e58005039e))) (q (q (w 0xbb439d81cd048e 0x47c61541d18392 0x1cfa002c007000a 0x19dc3ab80050dca) (w 0x70c1a386b11872 0x30b41238241071a 0x38432c861d0e32 0x72c0e782e105ca)) (q (w 0x724176873b039a 0x73432a400583a2 0x1b72002c0050392 0xeec36b40078776) (w 0x72e1dd86d88393 0x1b6a0e6c3bb0a09 0x117c5d041cf8776 0x9062a98a8c83a3)))) (q (q (q (w 0x2de2123c5ef161d 0x17e45b542ed8bde 0xeee2fc8844871f 0x301a282c13d1065) (w 0x154452145178aee 0x1b5e0098b328aa7 0x308a36cc5770de1 0x17dc4dc46db8bea)) (q (w 0x1b9613088c28dbb 0x2f92378c5f51885 0x100422947198ad6 0x176c2a5445388aa) (w 0xb4c5fb44558a8e 0x152e2318ac08a8f 0xffa39bc0cf1331 0x2e5239dc4cd09a6))) (q (q (w 0x18fc3218a850bc6 0x1cfe089836709ce 0x178c244803f15f1 0xd9c4288a850c86) (w 0x1e623a1c4e70226 0x312c0c64747827e 0xb923a9c6430e9f 0x109c321475783be)) (q (w 0x199c2d986a28eb7 0x173c16482c70c96 0x142c6850f05ca 0xc5c18c82fa8ebb) (w 0xa0c46d85308ec7 0x1f9c5494767850a 0x21162e884769067 0x1442436c4cb09fd))))) (q (q (q (q (w 0x22e62e883c90b16 0x3c2461c1b50349 0x236e002865b0ce2 0x239e09380f902b5) (w 0x240608681eb15bd 0x2b3c12b82b31439 0x4341ac82f703ca 0x13fc0d48bce92e3)) (q (w 0xf8403a84890996 0x25c412e84070d7a 0x17ac5678b8b1202 0x79417882d105a6) (w 0x2406086835905ee 0x29624b8c58910c1 0x6c00e49758b12 0x266638980170022))) (q (q (w 0x13e24d8c4d509f1 0x171a25bc4b70972 0x2d7a4dcc2810516 0x99436c49dd8b9a) (w 0x189a521c5c30b8e 0x9dc60c4a558682 0xa340c281870542 0x12c08f42778342)) (q (w 0x152a150c2fd05f6 0x127a3dfc1010f7e 0x127a546c05b00be 0x210a549c05100aa) (w 0x133c26b85c90dca 0x1932560c0050b12 0x15841fa4acf903a 0x2cce163880e961f)))) (q (q (q (w 0x196a525c0051495 0x14004465b800a 0x197e002865e8013 0x19aa456c0051159) (w 0x14330466b800a 0x199e00286668cc3 0x1a92351c0050d45 0x1434f46a5800a)) (q (w 0x199600286648d3f 0x92234dc0050d35 0x1453e4249800a 0x28960028a2494fb) (w 0xd22421c0051085 0x145414349800a 0x3d600280f49507 0x285254bc005152d))) (q (q (w 0x145824a15800a 0x2dae0028c12960b 0x1dca5b9c0051811 0x145cb4773800a) (w 0x12a42558732800b 0x18142f787a096f3 0x12b43944b9597c6 0x3dc08187d0972f)) (q (w 0x199c34b820c9743 0x1b3e36786e0979f 0x2e5a370c6670d45 0xc425cbc5fb16f2) (w 0x159c2a24817902e 0x8ca5f2c507042e 0x1f40af4be780fa 0x1a541054bf78382))))))) (q (q (q (q (q (q (w 0x15ac5f14c038d3e 0x302633583fe980f 0x304e27484e1182d 0x3066103837911b9) (w 0x119c2fc81390941 0x1d6e212875a9847 0x30ae11d80310469 0x632616c5e50c75)) (q (w 0x24fa618c27b04f2 0x2a4c0ac493f83aa 0x17744c64c398262 0x4cc4bc498d8bd6) (w 0xb8c013881492f3 0x2140584c4185c2 0x170a042c0771426 0xfc42a44c438b62))) (q (q (w 0x236a623c5f50432 0x83c4764c4d817e 0x23b62f9830b061e 0x2fca62dc3c71811) (w 0x15a43be4bf38bee 0x160c2c0824718bb 0x318610b854c98bf 0x318e2bf85850c79)) (q (w 0x147c488c9110a41 0x31962c1857f080e 0x2f92633c2030a89 0x190c3fd4c698bee) (w 0x31ae2bf84cb09aa 0x2c1a636c5270fcd 0x147c22a8c6f878a 0x16243f382fb0406)))) (q (q (q (w 0x15fc2c082c510c2 0x17dc44f48618b06 0x160443087a5113f 0x25c441948618b06) (w 0xdac15488610ace 0x103462f87f70ac6 0x16144e484070822 0x1df41d0839f0afe)) (q (w 0x20bc2b3852090c3 0x17243be85890fce 0x15fc12d82570552 0x1fec43087930b06) (w 0xe842b1839f18c6 0x2e32417cc5f0fee 0x8b62c18581045a 0x21862a2805f0a85))) (q (q (w 0x55a4b8c22b0ef9 0x135456d49c9820a 0x17b406a86bc95b7 0x160c2c289ab05e2) (w 0x31c60828730971b 0xc425ddc3f11775 0x207c3d24c738266 0x57c067816098eb)) (q (w 0x49409786bc98ef 0x31e61b589e6824b 0x20be4178c7b8fde 0xe7e1cf83a118c5) (w 0xe7e1cf882f0ff5 0x3192417c0ed029d 0x117c3e04c7d865e 0x14d23e0c5f1176e))))) (q (q (q (q (w 0x16444214c7f957a 0xc345aa830e9903 0x320e2ef881296ab 0x270a642c33b0f59) (w 0x31743f749c38552 0x160c2c082471386 0x150a62ec9c30fde 0x321e2c185810bea)) (q (w 0x1df403682bf0e25 0x31743fb856307f6 0x31741f18c8698bb 0x104460b89c30fde) (w 0x3172643c407081a 0x16042fa854d07c6 0x31764e187ef0b06 0x3172644c63b0ff5))) (q (q (w 0x10342088c1712e2 0x1fea62ecc87080e 0xf41ef4c878ffe 0x32361f189d89917) (w 0x323e2c1857f0a3d 0x302e2908c0b0a3d 0x91c648c5630fed 0x16042c189c30fde)) (q (w 0x115411385209927 0x323c1e283f507c6 0x1fbc2c1857f0b02 0x12ac4c54c8f9386) (w 0xf143ae87dd01c2 0x2494324806500d2 0x150c1f183fb07ea 0x1e9416282fb0bea)))) (q (q (q (w 0x1f242ba8203042e 0x16042c189c30fde 0x26642e485c718ba 0x323c41982a9057e) (w 0x103420384111926 0x1fbc2c18581180a 0x55a032c77d1386 0x49442740698206)) (q (w 0x2dac17e41258d7a 0xb8407081570232 0x1d76162838d107e 0x1d742878c8d161d) (w 0x1fbc2c185750b02 0x190a3aec5890b1a 0x6a41d283a310da 0x8ac62e857f0eba))) (q (q (w 0x171c2b487f70462 0x153c2e485890ff6 0x1df42b388330552 0x1034203841100ca) (w 0x1e921d1c9c30fde 0x1df411583a3183a 0x19662e839f00ca 0xe8e02e80591185)) (q (w 0x69404f80a51391 0x6f41cf840d04ae 0x239c1df40a598ba 0x4b405284911376) (w 0x29662e81bd0ec2 0xfc405280650f25 0x150a052c9c30fde 0x1f9a1cfc54d12e2)))))) (q (q (q (q (q (w 0x320c1cf4411879a 0x160c2c080650f26 0x2944e187ef18ba 0x29602d89ac80cb) (w 0x15fc1e283cd18d9 0x117c2558b7c873f 0x17d427681af0e62 0x318a3aec0650f6e)) (q (w 0x16241cc87fb066a 0x19642e385c90c92 0x153c2b485670fce 0x1edc3ae877d0552) (w 0x21e43d2439980ca 0x17d41cc8545042e 0xaa42c185810eba 0xe663be80650f6e))) (q (q (w 0x150c1f1839f170d 0x91c3fb85f5045a 0x8b63be85830b02 0x16042fa89550a99) (w 0x159c11587e70b06 0x1df41cc87dd045a 0x132c2c48c88845b 0x1f9c32c84f90b92)) (q (w 0x16142a785690ace 0x1df403282a90afe 0x160444f4399845a 0xe64602475d8b06) (w 0xbea3b0c5830b02 0x1d84101884f9106 0x1d743d2822d06e6 0x1943db83990efa)))) (q (q (q (w 0xe6643e84a0845b 0x1d8634982670d35 0x160c2c085f718c1 0x19fe154867e913f) (w 0x321a473c22d0fde 0x15fc2c28335067e 0x25c6077875692ab 0x7824ccc2cf0619)) (q (w 0x4b40ab49ad804e 0xe6a587c1051387 0x245c3db4b6b835e 0x245e256873100ca) (w 0xdac5c3c13f0615 0x245c3d282a90736 0x1edc0d788e70fee 0xcf4352491780ca))) (q (q (w 0x12b43984c5d866e 0x239c3fb891718db 0x62401a8186922f 0x320e2f88604806b) (w 0x245e47387f7122e 0x1b3247fc4d511fd 0x3dc35e4c878cd6 0x2cd444c86bc9913)) (q (w 0x48c5d2489998ee 0x1a3434f4b3581ee 0x1834268862298ef 0x153c15485c6991b) (w 0x8b43f789170b56 0xdcc5c387a4922f 0x21f42534c8f86d6 0x177c1774c93827e))))) (q (q (q (q (w 0x128c58e8158992b 0x2efe02f8bbe992f 0xb8264cc05f07e5 0x19043fd4c9b83b6) (w 0x35408786bc993b 0x17cc16788c50bda 0x160c12b8585044a 0x239c3fb8227045a)) (q (w 0x6bc63848c5922e 0x1943db893118e3 0x1e9403287b706e6 0x231648b88c5042a) (w 0x1943db82a918ad 0x89c46282f7066a 0x177c3028c6d122e 0x239c3fb88c505e6))) (q (q (w 0x231648b82270456 0x1943db82a910f1 0x6a425680a480cb 0x95c17c822500ca) (w 0x245c47387f7045a 0x2962568be280cb 0x1943d289170456 0x1e4a032c8e70fee)) (q (w 0xe7c462822d929a 0x8ac113832f0fba 0x1cc447387f7122e 0xcd4507494d80ca) (w 0x13543fd8c6d8c82 0x15fc2c2894d0996 0x1cc4462879301da 0xcbc3ee839f00ca)))) (q (q (q (w 0x1fdc48b822b044e 0x1892032c77d11ce 0x17c4300439f8c16 0x239e0768b66918b) (w 0x170a48bc5f112cd 0x31f43f385890aa2 0x160412387ef0b56 0x194c4a6c7fb0b06)) (q (w 0x21b432048c5918a 0x15fc2c2836712cf 0x11ec2658c6c993f 0x31b664f879301da) (w 0x1f7463e87e7079a 0x6bc2bf8585065e 0x23143db89170e62 0x31f649287e6918b))) (q (q (w 0x318a462c8c51299 0xba24a6c65306c2 0x15ac3be4c9f83b6 0xf842414ca18fce) (w 0x23142a789749947 0x317c3f7894d0ff6 0x317e1e68510929b 0x2536462894d1941)) (q (w 0x210a5c3c383170d 0xd9c1164ca1862e 0x2c443ee8731079a 0x318c31d84cb1422) (w 0x15ac3f3857f0b0a 0x323c4f3422d918a 0x16ac631c9a30406 0x1edc2a7822d0ff6)))))))) (q (q (q (q (q (q (q (w 0x1fbc2b587e7129a 0x2b72116c8c50ad2 0x1f444c4add879a 0x6bc0d887310e26) (w 0x161463648998352 0x154a636c3cd0afe 0x4b424f8c8f87c6 0x1f043ee8c6d0e62)) (q (w 0x1f9c20684fd09da 0x1edc2fe88990ad6 0x15a43f7822d129a 0x1fea116c8c50efa) (w 0x1f9c2d5822d18c6 0x1df42b4856b0fde 0x25343db88c50a9e 0x2266083815a845b))) (q (q (w 0x210a296c52d0b8d 0x11da462c58d0b16 0x1641f9494d88ae 0x31b60358a1498c7) (w 0x1a7a652c383075d 0x285441f82e304ce 0x1f242ba806b028e 0x46c0a64ca7858a)) (q (w 0x51c6428ca69953 0x14545858510990b 0x329e0718c089617 0x192a655c2c705c1) (w 0x2a5a656c4f10b6a 0xf345074a978052 0xb245124caf81da 0xb5c09a89609963)))) (q (q (q (w 0x105c27f496188c6 0x2a2c27f4cb387fa 0x28540a64a8b8792 0x32de1b78aa8996b) (w 0x6bc3db83610ffd 0x188a65cc57f0b0a 0x189265dc60d096a 0x210a65ec60f0676)) (q (w 0x1d743f74cbf89ae 0x8b43fb854f0aae 0xab41ca475d8efa 0x1f72661c3411983) (w 0x1f9c27e89251972 0x160444f8be507c6 0x170a662c7310efa 0x300c663c5c704ca))) (q (q (w 0x14c42978287009e 0x26542d585cb0c26 0x15d42fc8cc50fde 0xe723aec75d05f2) (w 0x15fc2c282ad1866 0x1d763ae87fa9867 0x210a648c22d1921 0xd841d34cc989a6)) (q (w 0xdac03284fd0352 0x1d743d283730f6e 0x33143f7475d8ff6 0x33163ae87fb10ae) (w 0x227c5f283e318f9 0x331244fc77d0b02 0xf8c60a4c7d8bf2 0x80c3f785f50a9a))))) (q (q (q (q (w 0x193c4278857103a 0x1e9439885830b02 0x1d76648875d18fa 0x26dc31183171581) (w 0x17d45f287e70b12 0x192c3f785b30b62 0x15d42c0860b162e 0x2b063ae877d0f92)) (q (w 0x20125d6c1af1759 0x2432560c75d1582 0x135c1d68b73066a 0x13f427c81a9099e) (w 0x182c32a864b0b62 0x187403287c90aea 0x1edc1b5822d0eba 0x201456087a506e6))) (q (q (w 0x170a3aecc910eba 0xf241fa490d8836 0xab415586a29583 0xeec5c64c159552) (w 0x1df41b385f9059e 0xaac59986a2971b 0x30cc2e38ac5066a 0x15d426584d318d6)) (q (w 0x1cc40d7875d0f92 0x13fc1c6822d0cb2 0x17e444f87ef0b56 0x1cc40d78b8d0f26) (w 0x30ce1558842971b 0x1904635c4cb120d 0xe5c19a857f0b0a 0x1cc40d787a506e6)))) (q (q (q (w 0x2b4c29a4b8d971a 0x16ac18782030bd6 0x1fbc09f83831402 0x1d7427685f9113e) (w 0x67a44fcb8d0f6e 0x4f4569c0b102f2 0x200c35e809500e6 0x15fc2c28a210c82)) (q (w 0x1d74276877d00ca 0x285417e4c7d86c2 0x1f242ba8ac716e6 0x33163ae84f10e62) (w 0x332e2c1857f0a49 0x332c3f383d11989 0x76c13383c50056 0x20fc1628b7108f6))) (q (q (w 0x31f43c980ed1022 0x6a40d684f70e26 0x2e343db87310eba 0xf463fd889f0f4a) (w 0x95c2c2899d12cd 0x33124cec7fb0afe 0x2dc40a982670046 0x3b4408883f058a)) (q (w 0xf444e0899d0f26 0x2e343db889f0f4a 0xf4639887fb0eba 0xe3432c84e70c75) (w 0x227e116857f0b0a 0x227c3db836112cd 0x1cc465c857f0b0a 0x158c3fd83d10fba)))))) (q (q (q (q (q (w 0x1a4a1e8c22d0fee 0x163c2e147fb8d36 0x259e21a83f4913f 0x20023fdc7fb0419) (w 0x17e409f8bf318f6 0x26761e8877d059e 0xdcc3db83590751 0x187432a806506d6)) (q (w 0x32fa5c6c22d07a2 0x6bc5ea8907152a 0x182c39887c90aea 0x1d7427884ef07a2) (w 0x1edc1ac8c3a98f7 0x2e3432685b318f6 0x182c32a899d0f4a 0x8b41e8861d00ca))) (q (q (w 0xdd41b786a2933b 0x1edc0dc83ae971b 0x25ec44f8ac5171a 0x15d430586490caa) (w 0x18743ae80650f92 0x1e4c1b5822d07a2 0x29c42a643af933a 0x237417e8203190a)) (q (w 0x17d465287a5058a 0x19542d987ef0372 0x1604305864d13ce 0x1edc30e80650b06) (w 0x26743c983af175a 0x158c398822d07a2 0x20621d7c22d0fee 0xd641d343d19366)))) (q (q (q (w 0x1cc608283ae8b03 0xeba3aec6131031 0xcc24547ef81ee 0x1d43f786bc933b) (w 0x29c610185348fdf 0x14c261dc0390319 0x16ac4ca8c7b8b96 0x32161b0864098fb)) (q (w 0x2ea652c07b00d1 0x172265cc08308a2 0xa3c2984cc584d2 0x9842e44ccd850e) (w 0x288435e4ccf84d2 0x55c389805300ee 0xebc0d481b118e2 0x2004188836b072e))) (q (q (w 0x17e41d78133059e 0x1ec458815698e3 0x85417186bd01c2 0xc3c18582c305ae) (w 0x17e41d781330efa 0x1edc1b58c710f26 0x1af416183ba99a3 0x2cd4070810305c6)) (q (w 0xe5c0d88713174a 0x1df459ac3af0266 0x1edc638879319a2 0xa84004867c974b) (w 0x12c05f80270013 0x1eb440f88dd05c2 0x2c3c3c9867d858a 0x6a40d8871300fa))))) (q (q (q (q (w 0xebc0a187c9072e 0x1e943be8b0f86e6 0xf7a5d2c7b7174a 0x56c0ab84ab0066) (w 0x1602638c3af080e 0xdac27e80650352 0x3844404581974a 0xb0c092807b05c6)) (q (w 0x17e4185830f042a 0xebc3be836b0266 0x22062c08793174a 0x1d404f896d0d79) (w 0x6a40ab807b00fa 0x3841d7840d04ae 0x1ec119496d89fa 0x49c17f86bd0406))) (q (q (w 0xebc03281190262 0x1eb417081db12da 0xdac44087a5058a 0x16062c087930efa) (w 0xff2440c1c3075d 0x1d435e85470822 0x10461d7806300f6 0x24043ee88811392)) (q (w 0xebc3be812d075e 0x40c0924901974a 0x17e41d7830b042a 0x22040ab496d8706) (w 0xc2c10a812500f6 0x25b41c183af0bf2 0x25b433e87a492db 0x1e4c2c081430f92)))) (q (q (q (w 0x2e941d7877d1202 0x4640998c748cfb 0x1e4c2c083af0cfa 0x31240c645819202) (w 0x327233ec6bd0106 0xf345058adb0996 0x16141f088ab0fba 0x8b43fb857f080e)) (q (w 0xbdc0f587e7075e 0x160419a87311716 0x16163c9822d8efa 0xeec11982c311f9) (w 0xebc03a8065042a 0x19844dc869e8e63 0xf343ab847908b6 0x20fc0ed8ccb0fce))) (q (q (w 0x1e941b982c511ba 0x1af402183df0e62 0x101c070810301ee 0xcf41d787c90aea) (w 0x1edc4aa87dd066e 0x1af423388648fef 0x240445889d29203 0x1ec0ab4901875e)) (q (w 0x240645883af1202 0x132c07783cf08f5 0x59433c81870cbe 0xebc0a187c9023e) (w 0x2544b247c9817a 0x19420681b10e26 0x19f44b6c7b7075e 0x6c43e4871300fa))))))) (q (q (q (q (q (q (w 0x237440f804b09fa 0x22c448087a506e6 0x1f7419a83af0fee 0x1edc2c2858112aa) (w 0x2f643d2467d8efa 0x161433e81190266 0x17222c2c3af0f6e 0x220432e467d84d6)) (q (w 0x16142c0833500ca 0x76c3f782328cbb 0x1940708c1f107e 0x1f2435e47ef875e) (w 0x1fbc0ab807b00ea 0x237417e82030096 0x19444083a706d6 0x19743d282c5075e))) (q (q (w 0x8b43c98581066a 0x226232ec5850efa 0x226625587ef8386 0x16141d7865d0fba) (w 0xdac44083a68cbb 0x160419a806505fa 0x1e9416281190b0a 0x1e4c1d7865d0266)) (q (w 0xf34505422d845a 0x16161e688268b03 0x19761d781031911 0xebc08284111075) (w 0x1cc432e44118efa 0x6c4436473181c2 0x24c389818d104f 0x9440ab807b00fa)))) (q (q (q (w 0xeba128c3af080e 0x274c092483b836a 0x1ec19a8b3506d6 0x1cc441d815704a2) (w 0x4963be83af0bf2 0x19420684071971 0x257a128c3af00f6 0x94438984078362)) (q (w 0x12c19a87c90d7a 0x207c1d781b511ba 0x1e9458787f706e6 0x1e4c3be87b7024a) (w 0xf340f142518822 0x32c0738479107e 0x19e434482a10002 0xe6c140869b0cca))) (q (q (w 0x2374128807512da 0xb1419e8337103e 0x4943d28b0f06e6 0x50c2ba84110f26) (w 0x4963db877d075e 0x8cc1b5820311b9 0x20fc19a81db074e 0x21343d282c505c6)) (q (w 0x194070865d00ea 0x1492032c3af0386 0xf343f38c65045e 0x31c40ab806307fa) (w 0x70c208879300ca 0x49423585830afe 0xfca032c77d075e 0x208c1c54125881a))))) (q (q (q (q (w 0x17d409280750746 0x12ac4bc849f0942 0x1df403287dd08be 0x13b41d7825b04ae) (w 0x1961d7812d045a 0x192092c0ef0cc1 0x182432540659922 0x183c312422d8c82)) (q (w 0x9461b9864c845f 0x1ba212bc1670339 0x924359425b83ee 0xd645044249868e) (w 0x41443543a3820a 0x103619c822e875f 0x215a1d1c1c30745 0x1cea208cc7d13d6))) (q (q (w 0x87c2a445758cd6 0x1824551830e8aff 0x75412e45838bb2 0xc3c188837d0702) (w 0x15ec2eb465d80ca 0x10dc2e146b38afa 0x1c4e2d986508d7b 0x182398c59d0a49)) (q (w 0xc5c327477d812a 0x1b4400347938c26 0x1e00385d68f4b 0x32aa3dbc3610f31) (w 0xcd464f47c98676 0x1f9e02283fa8fbb 0x1fde1ff84190b91 0xc32411c4190db1)))) (q (q (q (w 0x1a41dc1d703aa 0x7e2003c6450b56 0x19412e486b8b3a 0x2086032882084bb) (w 0x239237fc0650dfd 0x194489488180ca 0x1c9e03287269163 0x23a21aac06506a9)) (q (w 0x19445948e580ca 0x23a603289569167 0x2172480c0651309 0x1944c8485d80ca) (w 0x255603289f89227 0x4245bc065116d 0x194429401180ca 0x255e0328a1290a7))) (q (q (w 0x6a00bc065002d 0x194561401b80ca 0x25b6032898e92bf 0xd324c2c06516c9) (w 0x19460d434d80ca 0x20f6032883c931f 0x9da4c8c0651569 0x19450e427780ca)) (q (w 0x23b603288ec9393 0x24fa042c0650109 0x1c9446d406580ca 0x24fe47482f691b7) (w 0x1c224e9c2a9074d 0x4ec18549f98022 0xd1633283449413 0x284e008801b0ded)))))) (q (q (q (q (q (w 0x4400d80170df1 0x28e60dc8a38943b 0x27e600d801713f1 0x2a8e0eb81d305e5) (w 0xe9a55ac2a91161 0x2c3e4108ac3907a 0x2cd6008801b0dd1 0x2d963c180ed0e41)) (q (w 0xb82314c33f0c51 0x159c5e94ba58b9e 0x3104130839497a7 0xcf43514c1b85c2) (w 0x140c28a4c1f866e 0x21c04485a498cb 0xe5a638c18d0c82 0x7b45e94c758672))) (q (q (w 0x324615a80b09913 0x97264ec0970161 0x61c0438c9f82ce 0x24e2655c355031a) (w 0xe1c12e4cb983da 0x140c6064ccb8712 0x33460b38ac2981b 0x2912669c1ad0e0d)) (q (w 0x26c0304cd589c2 0x6c427e4cd78422 0x9de0b2827699b3 0x336e07e810f0df5) (w 0x284a59ac0171669 0xdf412e4a13802e 0xdc4155839a86fb 0xd544e3825c86e3)))) (q (q (q (w 0x2c3e0b38b0e938f 0xafc0494cdd830e 0x33740c183a7085a 0x2822216cb0f1042) (w 0x48c13b4b0f842a 0x7ac16986ee84ef 0x146266ec2f705e2 0xae44104cdf8b0e)) (q (w 0xdf61c0837c99c3 0x8321c0c3cf18b5 0x3ac3354c5b8d32 0x9841ce4ce381ca) (w 0xe061da838099cb 0x9da673c5b30c99 0x82c4d142778032 0x303c4d38be48417))) (q (q (w 0x9a41704be58bee 0x19342e0839499d3 0x25f64be83fc8b83 0x24a6665892904b9) (w 0xe52668c90119a1 0x16cc2e24ceb94d6 0x33b64aa83aa8b8b 0xdea662ccc505d1)) (q (w 0x8d2677c69b0d72 0x33ce6158cf18402 0x274a67ac26703c5 0xd1267bc5c706d6) (w 0x2c244744cf984d6 0x2b8657087449613 0x23e2584c2cf1611 0x2e143c748f98ad2))))) (q (q (q (q (w 0x33ee0f481f4970b 0xd6440188490859 0x33f614d81a49093 0x294262dcc5b0e75) (w 0x16ac4d94a5180e6 0x33fe14d825c9367 0x9724dfc367137d 0xa540d24d018b3a)) (q (w 0x341609186f69a07 0x341e03d80750de9 0x1482684c4270b4d 0x239417b4d0b984a) (w 0x16a42a24d0d820a 0xad411a4d0f8c9a 0x15a45ca4d118426 0x2f7e2f78bde972b))) (q (q (w 0x3092684c2791a11 0x30962918521007a 0x344e2ed85df05e6 0xbdc16881e504b9) (w 0x294268ac8e505e2 0x81c2984a518576 0x163c64045af8b5e 0x345e07e86f69903)) (q (w 0x1e1268cc1230e11 0x13c1804d1b86c2 0x347e1ef88b29a3b 0x3092690c1ab1035) (w 0x32525c5cb8b13a2 0x14042884d2383da 0xeac2ce88209a4b 0xdd46754d278c7a)))) (q (q (q (w 0x171615585c499d7 0x283a694c067029d 0x332c4764d2b8056 0x34b62ed852291db) (w 0xefa682c1291a09 0x3b449649a5934a 0x32960da8ca4925b 0x1bba149c2930449)) (q (w 0x24041d34d2f81ee 0x23b6476886f0572 0x34be03a8d2f02b5 0x210a698c5b11085) (w 0x1812699c4d909a2 0x143423c4d358ad6 0x6e41c188ec9a6f 0x34e640c87f091db))) (q (q (w 0x2f9469dc3890629 0x5a40c24d3d842e 0x35062b586009a7f 0x10c26a1cc2b0401) (w 0xbf26a2c2c503b6 0x351e1b982c50232 0x2e26a4c6111329 0xcf40f14d4b8132)) (q (w 0x9726a6c2e305ca 0xad412e4d4f812e 0x17dc69e4d518576 0x354e0d783129a7b) (w 0x9226aac3350319 0x5940c44d5784ce 0x33562748cd49ab3 0x6e44588ce10755)))))))))) (q (q (q (q (q (q (w 0x1d863b0820c99c3 0x108a6adc29510a5 0x35762dd8449089a 0x33b26afc0cf0621) (w 0x15643d94ced9076 0xb0c4f788829ac3 0x358e04d825c93df 0x148a6b2c5b31085)) (q (w 0x1fa2435c51f10d6 0x16c2a44d678abe 0x251c67a88109ad3 0x2e2e0f68b8a99eb) (w 0x205a6b5c4e10c7d 0x5b426448178bee 0x35be62a825c9adb 0x1bfa13dc27b0305))) (q (q (w 0x4ac0af4d719996 0x35d63338c1e9ae7 0x3402698c5b31a61 0x332c6b74d018c2e) (w 0x18ea6b7c6410b3a 0x190a31dc59b09d2 0x34061aa863f1a02 0xd5412e85a10c85)) (q (w 0x34ee10d8d3a9aef 0x2c435c3df10d5 0x35ee32485c69af3 0x307a0b1c4bd02c5) (w 0x40c0b844bd8556 0x34ee2fb8d3a82e3 0x25e25ffc10717fd 0xb3c61749798956)))) (q (q (q (w 0x34160958d04985f 0x22b245cc55f1171 0x155c4f643b98772 0x1f0625487c0915b) (w 0x324a4f6c5f515ad 0x17e41cc4ad78bf2 0x31363928c4c8733 0x2202649caa31a29)) (q (w 0x3c0424d159546 0x32062bb8c80810b 0x1d9a462c5771189 0x17942c14767840e) (w 0x33460dc8cd08b07 0x10b26bec3771551 0xed43fb442d8372 0x1fde1b38846876b))) (q (q (w 0x14745bf800b15f1 0x179432085eb0912 0x44c17b84e705e2 0x1cfc3a14af986ce) (w 0x1d0e0db8a508e7f 0x9da042c1c70109 0x6e442441c781ee 0x21261aa8d6e84ef)) (q (w 0x20e21daca1f0769 0x1c7241cc367020a 0x92c4244a1f8152 0x185c67d825c94a3) (w 0x1cb25bfc8490bc2 0x9bc1d84d6f8ab2 0x179418a426f8c7a 0x27844944d7f8bb2))))) (q (q (q (q (w 0x5a40d049e19996 0x360e03b81589b03 0x1a92681cd030845 0xc3a6c2c2ad0556) (w 0x1db26c3c5db0bd2 0x156c3c74d8986e6 0x36362f0863e9b17 0x31026c7c2a317c9)) (q (w 0x34626c8c243066e 0xb241724d198252 0x2e3438986a29b27 0x13742718b349b2b) (w 0x3fc23188589b2f 0x2e462738b909b33 0x235c6cdc03b0915 0xadc4294d9d87ba))) (q (q (w 0x7541884d9f875a 0x86c12e4da183ae 0xe5c25e839a9b47 0x35c26d2cb8d097b) (w 0x6326b8c5f71b42 0x6926d3c0830222 0x10f405c4da98132 0x14926d5c099034a)) (q (w 0xec26d6c59b07ae 0x2c26adc3ab1ab6 0x1ac4854daf80f2 0x36ce32988f89b63) (w 0x235a6dac2ad1719 0x1e6a6dbc50703de 0x31a26dcc3c3077e 0x36d41ce4d8f9b1e)))) (q (q (q (w 0x28641ff4db5872e 0x36d411f8c1e9b77 0x1cc3be4da59b4a 0x36f616382e29b6b) (w 0x9c26dfc0ff0e11 0x3394174427181fe 0x327c0d14ce5867a 0x370621f843d054e)) (q (w 0x343a6e1c33d0f59 0x343e2ec85e10c12 0xef26e2c5630b85 0xf5c20980170036) (w 0xf042444dc787ba 0x5c008895f0036 0x6dc3a94dc98826 0x37360d783969b97))) (q (q (w 0x1bb2628c3e118a1 0x61c0c6808302ca 0x31c40448c509b9f 0x3146273818d1b4e) (w 0x1c9432d867101e5 0x19c60db8caa81e7 0xfbc2a6844d00c1 0x32ae04a80b298e3)) (q (w 0x267a1bec37d0dfd 0x2f7c3ba499f8b0e 0x374e0f282ee9ba3 0x74c0eb835b05dd) (w 0x348e1ad8d229bab 0x16ec10e83ef0a99 0xfbe2ac8778843b 0x18f26ebc0710e11)))))) (q (q (q (q (w 0xd9c68d4dd98bc6 0x2d7e2e78b5e9a37 0x2ca26edc21d1669 0xdc0c64b2980ee) (w 0x1b3c26d403794c2 0x377603881568d9f 0x190a6efc33d0d35 0x2f9c00e4de18cb2)) (q (w 0x3c00a81d303aa 0x941ea4be78032 0x1b3a6f1c3fb07ea 0x19aa6f2c5c30836) (w 0x13fa6f3c0e901c6 0xf8c29a4de59bca 0x37ae41083a69bd3 0x147a6f6c5610f61))) (q (q (w 0x37be2288421083a 0x30726eacdd50e79 0x36426f8c5350406 0x33a44564d91858e) (w 0x24ea674c2ad067a 0x17dc4cc4df3857e 0x37d605f80f29333 0x37de0fb83dd0a49)) (q (w 0x1d3a6fcc299046d 0x139c1b08b910372 0x2e461b788428e9f 0x37ee30983770c9d) (w 0x13aa56ec55f15b9 0x158c52944c38986 0x37fe2af8a529bfb 0x278a700c48f10f9)))) (q (w 0x85c3bd4e03822a 0x230a702c1330616 0x129c7028c99088e 0xc3c2f5830b09da) (w 0x251454381330bf2 0x38163d185790afa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,14905469166097913233458),(4,163426825565241264323659087876),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,7674638256168252850309),(26,990895282853200005),(27,564567156693371961605902041236),(50,1040433780048076967),(52,720660063086248069),(66,58337533764408135539343493),(69,136904701436071),(82,136904768413849),(84,6308765721),(85,92368640614409),(110,100067639189659),(121,3099161102320341663748),(122,25389877416323669033009156),(146,119989023840511190087385094),(177,155037515333659),(183,1107986125795016767),(184,8117414157133347430533),(227,999920074293977235),(228,218259904036963),(229,224307217989731),(230,213861857525859),(231,216060880781411),(232,136904097570966),(240,1315079681447600132),(241,1315106069726666756),(248,12148121733),(250,9335097462319832473764),(252,810742502202318980),(253,99517749108884),(254,8412530547011919970436),(255,1026919682362613892),(256,1026919682631049348),(261,727941992397229697565156818950),(262,1324114368627269638),(270,9076838540037728886919),(272,819750800968704134),(273,1035923583082487942),(274,1035927981531652230),(278,9335115471767988977758),(279,68726724984891),(288,544992186538844167),(291,1121527164670107874),(292,37480611406061045989883948),(296,67077591801911),(299,855786744276238478),(301,8449424029661579591814),(302,102266259734690),(311,633901773896604295776607633568),(312,990909028627644563),(314,9445872512250003554485),(315,869294245227544724),(317,8744603462786767601812),(324,30239925592079),(326,999883789940473998),(329,1035927981732978822),(336,10256668958399333072914),(365,837769598330101906),(374,9224493560170953719986),(387,76171403451734880096239771),(388,116010624778388),(389,104465886920854),(393,382835107532316694),(407,16712007893),(408,1108009767241474203),(409,76171403451734879827820699),(418,32038895677780574549164076),(420,37480611392548597437677612),(422,140750441693329),(426,139100905914530),(434,1153060604975915181),(440,35737819275296),(446,8523265057398753345686),(448,32039855016569794759639046),(455,972894630789439623),(460,999917876814332054),(463,8389492796),(465,8412706195644597207193),(471,139100503318681),(473,80273342496835),(474,15053011587991498956848),(475,6980165699),(476,32039670540121858879045636),(477,100617260703879),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(488,495453140528185406),(490,11953940565911115702276),(495,116561924366468),(496,125358017388676),(500,1468229558850871302),(503,15436415081),(505,126457663250566),(511,15053020595190753755202),(513,923326993851793540),(515,4362584081),(516,932334193106534532),(518,68726725025851),(519,986377388634980484),(520,824241202161049694),(521,119860593524899),(529,67102467358087024095707278),(534,58337607546889627984101508),(536,382835108740366361),(553,1712272),(554,1071984270166769830),(558,1751949738708197394),(588,8486452642841458180230),(591,122060287819926),(594,1153060609405583580),(603,745555),(606,14905446628856108064800),(609,1135028616360984731),(642,127004935594119),(649,59380540940324),(651,15053034108739421585474),(662,468430990860484647),(675,1031423831812808851),(677,1026939476591943827),(681,6913040454),(698,262471398990104467993576652804),(703,74357498236005667501957255),(704,6936790980428728860757),(705,138000991436894),(706,468429892288667684),(714,4612154448320146350157),(716,13429788191944442740780),(721,138554371768524),(722,130307430383788),(723,138554371571884),(726,6913015887),(727,468430992672481327),(734,16040902830),(735,16040706222),(736,549499082285498428),(738,59380607754287),(771,77380587629359780008001717),(781,138555311210682),(783,37782953708079925550268453),(788,563009333223759925),(797,1153060609606852813),(813,1751936540138848260),(814,9076667379610442629270),(815,1769950938648330244),(816,1787965337157812228),(817,999905232900243598),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,959366236768223379),(824,9335043388883439091857),(825,3252501),(826,468430992672219143),(827,3186967),(829,3252503),(830,57178698678317),(831,11879260263),(832,3350807),(833,3318043),(835,3350817),(837,3219749),(838,3252517),(840,3350821),(842,3252519),(844,3350823),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(855,3350833),(857,7181320242),(859,3350845),(861,3350847),(862,59380607868999),(864,3252549),(866,3187015),(868,3252551),(869,3318087),(871,307041169708493863709275947074),(872,14942340130748496445506),(873,14610298737421724516418),(874,262470492258868793473375944722),(875,1121522765549191315),(876,307042076661112988414421516332),(877,69823214498964601050357894),(878,70428452361207183754805398),(880,262463237744553761983627837444),(881,3318109),(882,563007134804353069),(883,80273342496875),(884,92368775725188),(885,1026900988382969956),(886,954843394345042004),(887,864771401797632064),(888,75566682310035130392395926),(890,1134987379439861884),(891,819735405523927094),(892,1035908187637710950),(893,684627416702812184),(895,1040435979809554582),(900,810728206269186100),(905,6308741167),(908,77682819084263437972709545),(914,67),(915,76171514145718916993065096),(920,9335083949869669654692),(923,1108004268877717651),(925,15053020596840490975298),(927,140754468642997),(929,95119098388615),(931,105563250229302),(932,65592084914381524554621062),(934,1031448572636463213),(935,9445872501803636498580),(937,77380587534779238151618708),(939,454892702778163205),(941,1153060606586691772),(942,6912720955),(944,262474118187664802384907116550),(945,33539064520742),(947,468430989786751023),(953,2150098844208105591415719610859524),(958,7305658333200229924999),(964,1117012568181407864),(969,6308732987),(973,8560329705973257527465),(978,262474119626695511910847709250),(982,32989040254996),(987,1139514621787897910),(991,972894629648474259),(992,1121522765952360654),(993,959359089875525766),(995,68726456885296),(996,68723436593188),(997,126455917699124),(998,1026919679208005684),(1000,1116972980930379896),(1002,1026937271394050132),(1006,103914922221588),(1011,57179302453255),(1015,972894630453649558),(1019,16980025491),(1021,32040297616812779986280454),(1023,1139548160517644476),(1024,1107989974220185750),(1025,103366241099909),(1026,8389378110),(1027,779213455983067284),(1028,563009333223923780),(1029,68726255427620),(1030,6308913214),(1031,382838957232504857),(1032,382838957366747161),(1033,106115020243097),(1034,30225580658762184805892100),(1035,8781695141205171814550),(1036,8188125246),(1037,17593863946257),(1038,67624126308374),(1039,34088551882774),(1040,106115691282594),(1041,307042076661112988413951754284),(1042,66527836299312),(1043,14831591441),(1044,104465887019158),(1045,8389509214),(1046,8389509182),(1047,382835107062530056),(1048,67076518060087),(1049,1026940575633997924),(1050,118757524684936),(1051,855768601864618126),(1052,139104798285977),(1053,135252682399907),(1054,869296994543542434),(1055,30240126828564),(1056,8117490733721517818010),(1057,262470492037476332793191841836),(1058,54432000286740),(1059,12617949331),(1060,76473782494107423305220258),(1061,120960776315028),(1062,106115154387079),(1063,51681207705638),(1064,1153060609606779061),(1065,77380587498732848208527522),(1066,84122639433780),(1067,6912983102),(1068,1139529467276443796),(1069,103366375415956),(1070,105015844151461),(1071,1026904286045216792),(1072,9076870068535266394247),(1073,945853788350218387),(1074,945856537129287827),(1075,117110270509203),(1076,8781695141206178586793),(1077,5132024103121443089840328007811204),(1078,1810464),(1079,855784546259771542),(1080,98409847750676),(1081,1134990675222896664),(1082,1107991623487602838),(1083,1108004268877963414),(1084,35737819283488),(1085,745534),(1086,116010759012502),(1087,9335052421375286984858),(1088,9076622342513583374484),(1089,6308741171),(1090,46733808001044),(1091,1126021967399051411),(1092,10939973686),(1093,68726255484988),(1094,6493974569610265034885),(1095,8389361724),(1096,35737819299878),(1097,105007723020320),(1098,869298093920936096),(1099,68725651284021),(1100,117110941622422),(1101,972894631594459229),(1102,53198639719287136334233736),(1103,68726859563085),(1104,1108009767845454002),(1105,45633759518740),(1106,13221298246),(1107,51681409032214),(1108,136904768807128),(1109,117111143178393),(1110,66527702081584),(1111,55314924080981030422544519),(1112,140750441808034),(1113,9298203974172413624516),(1114,9298226493818341236872),(1115,1139514621721690274),(1116,6778675277),(1117,8389378125),(1118,563017030878896181),(1119,32989040255012),(1120,7674638263316085088398),(1121,999903581149773966),(1122,32946955232168386186657838),(1123,55531511914578),(1124,2072795),(1125,68725181546556),(1126,1126021967399051474),(1127,15905824860),(1128,9335097462319832735908),(1129,105564391309337),(1130,46731391868933),(1131,8560320698775009263749),(1132,1126004373065261234),(1133,1918569481602930360324),(1134,34088551882790),(1135,3984965149813551693844),(1136,3984965149814021595204),(1137,57181383336006),(1138,103915996954786),(1139,454910297111961625),(1140,869298644079460514),(1141,1062977070778040389),(1142,9187347844052095877270),(1143,139100503318661),(1144,8389492828),(1145,35737819324454),(1146,9335160511064878760114),(1147,46734747738180),(1148,140754200354985),(1149,68725651243059),(1150,90713266470932),(1151,562996687028002841),(1152,106115557081250),(1153,1026926273861558336),(1154,1026920778988101686),(1155,6174547993),(1156,140754200363221),(1157,238708374114467845),(1158,60480119611469),(1159,563017027791847473),(1160,71335183677961896250147013),(1161,1153027620096721041),(1162,55531511914516),(1163,16712007833),(1164,8389435484),(1165,70126147164337935236415580),(1166,68725181521973),(1167,75318694191124),(1168,140750441922748),(1169,414377898519330836),(1170,6778691654),(1171,6174220305),(1172,67102135280663800927486102),(1173,1026919676791791668),(1174,680090276534157337),(1175,1026920776303419446),(1176,97311141642272),(1177,7047444454062500708488),(1178,125906363785389),(1179,864790090676076569),(1180,103366375415972),(1181,869299194305052817),(1182,30240126844950),(1183,7121258459652959781012),(1184,8412526014272146997300),(1185,990895284665188492),(1186,12818792558),(1187,382836208453320729),(1188,8389304352),(1189,8187928638),(1190,116004651442196),(1191,68725181521945),(1192,8412580039323250327572),(1193,563000534983155732),(1194,1139516821281816738),(1195,869296994543485073),(1196,990909030104334357),(1197,9224480046622218576019),(1198,103366375415941),(1199,1026940575633998021),(1200,14295687315),(1201,7600851279873414643848),(1202,7600851276025123946632),(1203,57180980633668),(1204,136904768807065),(1205,990912327162527892),(1206,1153027619626958993),(1207,91813583446069),(1208,454910295165779973),(1209,14496768148),(1210,68726456901733),(1211,68727664713788),(1212,122060086370457),(1213,68727664451629),(1214,5903647236803349250116),(1215,113260906021007),(1216,999887088274006158),(1217,6174547985),(1218,7121298999747663904913),(1219,8560320698774472663204),(1220,1044961022799618212),(1221,118761551593620),(1222,116011228913817),(1223,77380587633858430155210914),(1224,9335115471767049961634),(1225,7674633757517434462344),(1226,8188125278),(1227,1121523316177813670),(1228,1040435979809628326),(1229,118760544854163),(1230,8117540287059636330629),(1231,1031448570488528965),(1232,8412580035474758303764),(1233,495453140528439334),(1234,74356280534697629862477956),(1235,16040648878),(1236,549493036716564530),(1237,103366241173637),(1238,1315079681447600149),(1239,562996686692458516),(1240,8389378133),(1241,67626945273926),(1242,12282257561),(1243,68727664844860),(1244,6979706919),(1245,972865490711134341),(1246,136904701681880),(1247,139100368961689),(1248,5704884256),(1249,87971199090824),(1250,127005875388591),(1251,76472675441738631538278548),(1252,7121289985950399873177),(1253,126458065182804),(1254,77380587377131808972079252),(1255,1121500773102272665),(1256,124807187701924),(1257,869299194304921649),(1258,13221298184),(1259,124806717800596),(1260,1071983720075411622),(1261,8449626707038779580580),(1262,6308913231),(1263,1040432131183132807),(1264,67102135271651103980306577),(1265,1031423832416747653),(1266,1107986125795221654),(1267,8389451838),(1268,1040435979809628310),(1269,100615380787239),(1270,8560329703774234132630),(1271,1107986124787925043),(1272,999899734335553686),(1273,9445602261084432236694),(1274,9335043396576530464862),(1275,6494006103054195196039),(1276,981897982156111924),(1277,9076870068535266418886),(1278,9076838540037124833391),(1279,7969952822021810364549),(1280,106115154362518),(1281,1130533264211607716),(1282,1135032458745126981),(1283,1121500773102297238),(1284,104465886920839),(1285,56826191711672146827321412),(1286,1108000970342842463),(1287,382843355748802580),(1288,17181909205),(1289,981897982156128310),(1290,14647012062339038109700),(1291,1139540462862303411),(1292,60480119677005),(1293,1130538760897347734),(1294,1035947774888738918),(1295,92369178050625),(1296,1482899),(1297,9150454357554480742416),(1298,2435213424755130548228),(1299,2287643990609495269397),(1300,490942942623146004),(1301,34088551653395),(1302,135252883726514),(1303,12953510069),(1304,6107603012),(1305,6107602976),(1306,4501460462632102674469),(1307,1026918033095172228),(1308,10805051408),(1309,9076770977243399667774),(1310,8117540287063797440645),(1311,136354408792184),(1312,9076843046387410387110),(1313,307042379040186887254869377090),(1314,981897982156210240),(1315,468429891214639141),(1316,3691388975),(1317,32040002590515786896752684),(1318,15905701992),(1319,6494033124651959435400),(1320,76473782494107423305212066),(1321,876648),(1322,563017029805154349),(1323,59380608000079),(1324,7248609383),(1325,16912310332),(1326,8389435452),(1327,17614096554156082120664081284723015724),(1328,68916889244808477129744544),(1329,441397847553171511),(1330,118761148956822),(1331,68725651243067),(1332,136349576364152),(1333,8187682863),(1334,83016819294246),(1335,6308634671),(1336,752161617890566214),(1337,1135007721545826428),(1338,11252991316006586122306),(1339,30239858483222),(1340,549493036112388155),(1341,68725651284027),(1342,262473817100029646078455365636),(1343,486445941273698372),(1344,1139516820879220900),(1345,168797668150216573936684183442075429158916),(1346,77380587498732848476881044),(1347,876638),(1348,6308765755),(1349,468429893161033760),(1350,122060287565959),(1351,120960574849172),(1352,647200),(1353,122060287320199),(1354,68723839295520),(1355,25389988159855548839403526),(1356,108312969494662),(1357,120960574455877),(1358,76170185763930494244798588),(1359,14966300734),(1360,120960574849205),(1361,12148039828),(1362,1107989974220161190),(1363,118757322907719),(1364,7382483003),(1365,66800826171964430826479758),(1366,1026903737967345764),(1367,262474119257666047147430658054),(1368,50583642480708),(1369,1139547059999326328),(1370,140750441693233),(1371,9150557950242924298360),(1372,117110941868213),(1373,1117012568180719693),(1374,122060287426631),(1375,8412688192243149996164),(1376,57181383270470),(1377,58337681405932863178948768),(1378,1824016129577287746),(1379,1783483732930953282),(1380,136903963353236),(1381,122609238278208),(1382,14027423943),(1383,60477300727830),(1384,1765467134257324038),(1385,549712177088217122676359151752),(1386,1108007568217268247),(1387,122059079737510),(1388,1135007167897313334),(1389,815220260151795797),(1390,8389435477),(1391,106115020128404),(1392,12148039744),(1393,5132058759699407531524040141357188),(1394,609136625549358428175966994566),(1395,1826848),(1396,8523395679929217761412),(1397,7674638264415596716172),(1398,6493974569610130817159),(1399,1837524728295251974),(1400,57179168251921),(1401,57179906801696),(1402,69520909288624140028280934),(1403,959370086871089316),(1404,16980287669),(1405,120960574726297),(1406,57181517504580),(1407,8560081976655523119113),(1408,463906499438460975),(1409,463901001544548359),(1410,144296838723706290810476723457673614475268),(1411,13355515972),(1412,74356059200793093166407842),(1413,88255422209552704338296836),(1414,454914145603756037),(1415,104465886945415),(1416,17181909145),(1417,6308438033),(1418,67102983767830900373586054),(1419,8389451870),(1420,92369245626500),(1421,468429892288561160),(1422,126457663250569),(1423,1067410293070250052),(1424,9076798002143725805721),(1425,125355600846953),(1426,131404995559591),(1427,1139547611432943809),(1428,756688859836850313),(1429,972878135094747271),(1430,1826908),(1431,126458804101254),(1432,9076834030940744499334),(1433,382838957635182617),(1434,119860593524904),(1435,126455112474729),(1436,972865490711117959),(1437,118757994471572),(1438,9335178527112722612397),(1439,990912328840544404),(1440,549707644132965457773498335366),(1441,720660063085305865),(1442,92369245610118),(1443,1062977070912282788),(1444,720660063086321797),(1445,1121526065091354820),(1446,6457112614906776092808),(1447,1108004269884752022),(1448,99517077823622),(1449,959366237707739270),(1450,74357424264358147099312296),(1451,97315168518245),(1452,136905171460325),(1453,140754200355045),(1454,139104932765889),(1455,6308880435),(1456,10810269458237556883522),(1457,468429893161099300),(1458,6715425574331791884309),(1459,55531042127892),(1460,125906229543045),(1461,35738289045529),(1462,60480119382033),(1463,8389238816),(1464,52232909922324),(1465,262470492037476332793527459884),(1466,16040583293),(1467,135254628827286),(1468,119311306784792),(1469,990910679573217413),(1470,1108007568621060249),(1471,626467786025539745885078233250),(1472,35735805804564),(1473,549493036112338997),(1474,9187509971985520967732),(1475,12953510054),(1476,991299),(1477,8560320691076750287017),(1478,1819512527936544812),(1479,1040450275272867990),(1480,2150158270771006118245676999884844),(1481,972883632652992660),(1482,9187518998979877322806),(1483,136903760969752),(1484,9335178527112722751676),(1485,35738154885168),(1486,17593863929873),(1487,1108004269683499158),(1488,1116976830227726456),(1489,1139547609218261140),(1490,67623992074276),(1491,1153058409308528856),(1492,35738154885152),(1493,972894631594926228),(1494,562985691710398489),(1495,67077122039863),(1496,1108007568621060231),(1497,999917878424838279),(1498,122060287893639),(1499,136904097570951),(1500,16040845486),(1501,1108012516826038407),(1502,70126147164364328817426564),(1503,1108004269683171463),(1504,68726389481527),(1505,1108007568822435990),(1506,9076797998844989325447),(1507,16980287641),(1508,9298276011972826202272),(1509,1153060607593439420),(1510,138003609223303),(1511,30830043577577798159613956),(1512,990910679572709523),(1513,1040457421158686884),(1514,68727664549933),(1515,35737819299862),(1516,35737819324438),(1517,138554371571901),(1518,1108007568822435975),(1519,136904701575337),(1520,1884227),(1521,136904768684215),(1522,1040457420286312617),(1523,792726454089752592),(1524,15905652784),(1525,35738154827793),(1526,720660063086247957),(1527,855784546461073558),(1528,1108001519562055830),(1529,1040432131183288470),(1530,959366238378950809),(1531,972870438513459345),(1532,972861642218995745),(1533,1031424932129874068),(1534,70126147164367078200475797),(1535,84122639843412),(1536,16040706225),(1537,32038674285319895036256262),(1538,1071984270166999206),(1539,1121522215793647785),(1540,262470492037476332790507159556),(1541,71335183677961894102401192),(1542,88859885128368867582066694),(1543,1040457421293019305),(1544,57180846399558),(1545,1139532215585275928),(1546,14905464665794807316529),(1547,981897982155882520),(1548,56628540252207),(1549,2028404388097684947838993942331398),(1550,104465886920857),(1551,14905446628856040955950),(1552,7969952822025031721107),(1553,122060287697043),(1554,8560320698774942154901),(1555,7969754636150751002757),(1556,1108007568218308631),(1557,1044931881915957381),(1558,1153060608667254963),(1559,1031424932129742981),(1560,1067474069577007252),(1561,2150158270771006118245676664365100),(1562,14966276199),(1563,100617059377302),(1564,8191327234217752035463),(1565,8117454704923626340485),(1566,14832083004),(1567,1139548151658061841),(1568,247607957346947703477347958790),(1569,7248609359),(1570,59930363666502),(1571,1044962122310951047),(1572,1810526),(1573,15906668685),(1574,1918569482702643314692),(1575,414377900465627161),(1576,76472970765292992317259921),(1577,8781695141208258961583),(1578,1126004373065261239),(1579,35738154827801),(1580,1463728159387648066),(1581,2150187985865752886364204899295238),(1582,15089914069593136472110),(1583,486445941139456085),(1584,74357719596934552016576681),(1585,126457663250575),(1586,468430992873914404),(1587,9076870068535266394151),(1588,1071983720276615337),(1589,14831591449),(1590,14647012062339038109705),(1591,13356277864),(1592,609136323133350497794323972231),(1593,1107986125593821337),(1594,562985691710447648),(1595,1319612968828518444),(1596,12818817127),(1597,554003234286264358),(1598,57181517627430),(1599,67103352657652185947758630),(1600,37782953658532082238308398),(1601,16712007896),(1602,1139548160517701825),(1603,1472713363241877508),(1604,1040457421158785193),(1605,116561924366485),(1606,68726725238869),(1607,13355507813),(1608,52896740328292604724740232),(1609,99517480640660),(1610,135802303979684),(1611,4990042280206125018747905296744596),(1612,126457663250599),(1613,90713736257586),(1614,6494042131851214160008),(1615,95669055668379),(1616,2150158270771006118244577354039340),(1617,68916889258320926755881092),(1618,92919001432197),(1619,17614096554156082120614521895129235460),(1620,247715573369307155),(1621,7674566190327542120583),(1622,8188125263),(1623,454910295635566617),(1624,19949268510720161354924036),(1625,57179772289032),(1626,119988322814685248619708420),(1627,7382507579),(1628,1031427681043259561),(1629,68726725271643),(1630,68726724976693),(1631,2535563671855633374902139767603244),(1632,35738289143853),(1633,68723839320109),(1634,3837193012449508696084),(1635,7382827053),(1636,2150165702038351384808285639393324),(1637,105015642783906),(1638,468430992672546863),(1639,6979690533),(1640,7121298992049941659803),(1641,864770297587572761),(1642,1139532215585603648),(1643,7305698876042572267655),(1644,6308765713),(1645,815235105438089240),(1646,58035376132518366397120576),(1647,1067410293070004260),(1648,1153027620096778402),(1649,15089819494548301324294),(1650,292763115857379348),(1651,8187789359),(1652,4464575972337015734317),(1653,67074571862063),(1654,633901773748872709502720655520),(1655,32038895686787773938122796),(1656,574473093641755076055350427780),(1657,70126110063690805182537894),(1658,88255274563518880117104644),(1659,7121289977150145626175),(1660,32947139582506186584784942),(1661,9335097462319832473769),(1662,8191142590481790320782),(1663,860289794953240738),(1664,9445872502353861918882),(1665,67102467358088673363148942),(1666,84122774044726),(1667,9297920205609078169724),(1668,138554371514557),(1669,70126147164364328347664516),(1670,815247201072857241),(1671,1130531065322324030),(1672,8560329677933764706449),(1673,9113736533434378395812),(1674,1107986125795016852),(1675,6715430076285440786486),(1676,810732055700734004),(1677,139100905013300),(1678,319789662094934023),(1679,76170886956420412948971652),(1680,35735805804561),(1681,9335165016312028504233),(1682,1022376496021151812),(1683,633901773896608793328585293984),(1684,13745371906055),(1685,3136216737647807332357),(1686,1112516666678870180),(1687,4381475894446865923553052784099392),(1688,33551602609415338357899308),(1689,2535563671855448907461402672087084),(1690,1121531562515169449),(1691,3726688205987186515988),(1692,1117019159613341758),(1693,1040432131183337622),(1694,8523427186985741394070),(1695,990912325283381388),(1696,1153058410315161769),(1697,574473093641755076055350427813),(1698,743140671451734041),(1699,83017490423861),(1700,6912983131),(1701,7674777876553801015432),(1702,88255274473445787856699396),(1703,837764099563724943),(1704,837766848812695697),(1705,382841706011369494),(1706,990879888884990013),(1707,37480611406061045989883941),(1708,990895282853142668),(1709,77380587498735597725696160),(1710,72241841050086835198623894),(1711,9076622340864584360083),(1712,126456722956352),(1713,837764099563708551),(1714,274854728576339464525260996652),(1715,136354743648361),(1716,74357498236005667501695111),(1717,1153060609606770876),(1718,9224371956933029675195),(1719,126454038601752),(1720,127005875339414),(1721,972878135564640392),(1722,2150098845719558045365482201071620),(1723,77380587498742194661343394),(1724,5132024103121443089840328007811207),(1725,57180980502576),(1726,7382458423),(1727,1130507972356915350),(1728,999919526551486614),(1729,65287897906426778783719557),(1730,1842030526073356337),(1731,124807321936022),(1732,100066832949311),(1733,1035926878462746676),(1734,1153060608063275196),(1735,1040457420823257257),(1736,30225580753349873957486598),(1737,29139474219027),(1738,14905446644799228035116),(1739,1139532216055480488),(1740,139102718173331),(1741,8117540287062857785477),(1742,70126147164368727669645445),(1743,5192923322692747408753945948192913),(1744,135252212474006),(1745,8523233532201361793186),(1746,1819512527936462880),(1747,8117526762517664243845),(1748,8191286718314249896081),(1749,62568921720526574835605640),(1750,9335083949870810767524),(1751,53198971783196262018416773),(1752,29139205824517),(1753,1139547610426122409),(1754,7305671852795540676743),(1755,8560329707623531487365),(1756,574474000446768720772995268740),(1757,1010192321428087880139038900290),(1758,32989308690452),(1759,7859123705255805616180),(1760,4239536171769933726358021562695822),(1761,292764215905984532),(1762,8121073772),(1763,1031444175731146949),(1764,68916889267328125742186644),(1765,77380587534779238151520401),(1766,35738289143833),(1767,544757697290703325330637111380),(1768,1121523315305513044),(1769,846776247694762153),(1770,139101174259764),(1771,54407307243950137368674356),(1772,1153060608667181244),(1773,609136323133400058282623959175),(1774,5903647236803349586055),(1775,118780872779648457616302126),(1776,9335169523761758601404),(1777,11953958589106255134790),(1778,2515291169701821464155092869988384),(1779,15089733919008555704326),(1780,896276805966422054),(1781,7121289985950399873184),(1782,1026926276277772352),(1783,1044961022799651022),(1784,57430728629137086601814086),(1785,869299194304995473),(1786,3099161103420054618116),(1787,8707894651364685815941),(1788,72241877799447149084442760),(1789,6308716599),(1790,991339),(1791,876645),(1792,119311173083302),(1793,1031441424804364421),(1794,10268532790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2638333,get4 s2638333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2638333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641b584ed0ca1 0x32e43bd4e078616 0x382609f849e9973 0x1b9a113c2270751) (w 0x32e2705c1390282 0x17e43af89e5116e 0x23bc7054cb9827e 0x80c2aa89a291df)) (q (w 0x23bc5f983110fda 0x15e465c87e50ef6 0x20b2477c2cf0bf2 0x23bc3fc813f02de) (w 0x129a0b7c5f90af2 0x251418748ef88ae 0x25162fc85790afa 0x26543f685690f35))) (q (q (w 0x17a42f584a709da 0x4fc2fc857d128a 0x1fb24a2c7f50ef6 0xc2c101808b0a6e) (w 0x15e447f87b50706 0x11da29bc3e30af6 0x15ac5bf48a39146 0x15dc2af8c5e9347)) (q (w 0x30dc4d1457b8af6 0x132c2bd87e50ef6 0x1f6c29b87f909fe 0x1d7c276813f03a2) (w 0xb229bca870f22 0x1b9c4ab84470876 0xb54045805f1932 0xe0c43a830b05ae)))) (q (q (q (w 0x6bc38887b5027e 0x251429b81a9035a 0x37f43fa85f90ebe 0x1e8c702872f02de) (w 0x14de099831482df 0x2e822bdcb2f0945 0x20d45c982311906 0x10b425687648463)) (q (w 0x12b45d0442d82aa 0x3294118842d02ae 0xdac0de83a70572 0x12b469788348463) (w 0xdcc3dc81b5194a 0xefc2f884a2885b 0x112c04f82530782 0x3dc0ba81a1106e))) (q (q (w 0x26ec5c9836b0462 0x1d403e842d037a 0x2e4c03a8ba1106a 0x882118c42d106a) (w 0x10b62a2854300be 0xf34388c55514fd 0x54456a83fa90eb 0x1ac1628cb0928b)) (q (w 0x5340a982e3008a 0x24ac46f878c808b 0xe2e151838a91bf 0x268e0eb81d90bd9) (w 0xea253fc06d0e15 0x29fc0a943a9907a 0xb5418183a894ff 0x30ac03f823a8607))))) (q (q (q (q (w 0x2b5609f84a68753 0x141c2a681d51b45 0x2dfe2f3854c965f 0x148c69685e70939) (w 0x10ec00b83f298bf 0x286e2ec8a1a994b 0x13c4658c5b10ca1 0x544010814c9973)) (q (w 0x148c01982369a5b 0x1ac1fe4d2f83de 0x164c20c8b051b47 0x37f627785c31486) (w 0x28ea414c3831051 0x28ee2ec85e30c12 0x1b8253bca770735 0x34b40a882cb008e))) (q (q (w 0x28ac53b82fd0602 0x177c2f5849c8dc3 0xefc1e0849c94ef 0x135455086ec9c0b) (w 0x1bcc2cc4e0b8996 0x15942914e0d8d4a 0x1bfc15188169c1f 0x3202708c24b0436)) (q (w 0xeaa306c60f0c1a 0xbe45ca460f9202 0x22d601988b4972b 0x384e0ea81d90a91) (w 0x276270ac5ab0df1 0x2f9a4ecc1d903aa 0x1ba270bc2a9055e 0x386e3ac8e198ad2)))) (q (q (q (w 0x6470ec56b0dd1 0x171a70fc015001e 0x14a42d5856f1c2e 0x181470f8e1b0a9e) (w 0x3c00a84ad0be2 0x3c00c86ef0032 0x386e38d8765002a 0x1ce270fcdc707c1)) (q (w 0x171c1fd82a915fe 0x16a42b181d503a6 0x17d42a4854507c6 0x2bfe3ac81d903aa) (w 0xbd2710c5670dd1 0xcd419f873d10aa 0x2df2711c1d303ae 0x12ac22f880509da))) (q (q (w 0x5400c800f0dda 0x38965e3876896fb 0x6400786ed16fa 0xdcc37b4b7d802a) (w 0x2df41b585371c4f 0x6437781d503ae 0x1d5229bc015001e 0x14dc1f189251c42)) (q (w 0x2bfc3ac85f513b2 0x14de0078019002a 0x1ce25bec373159d 0x3c37785c71c2e) (w 0x542d4854f0032 0x2fd229bcaff0a6e 0x169a57fc1d303ae 0x22942924bf587ae)))))) (q (q (q (q (q (w 0x4cc2bd8978914b 0x15ee255845f0bf2 0x1eb40708c3d0909 0x1bb4255845f1c46) (w 0x389400a8019001e 0x3c376857b0dee 0x14dc29480150032 0x5400780190dde)) (q (w 0x15ec57f873c8af7 0x5400780190dda 0x25e6551873c8af7 0x1c6c4bc81050e79) (w 0x2a8e2cd852492f3 0x2257fc4650825 0x2616280e701de 0x184429784351085))) (q (q (w 0x20642d588570b96 0xcf43af874b06e6 0x2c0420a87ad066e 0x3c37b82c50ab6) (w 0x23ca70bc019002a 0x1d2c60f86670412 0x90417f4e238ebe 0x1a3433081e30412)) (q (w 0x9063af874b0d3e 0x389646e82090011 0x1d2c130824106da 0x39c0778e23117e) (w 0x14dc1628b011c2e 0x26d437b857b0dde 0x3c38d8e1b12f2 0x388c5cd8019002a)))) (q (q (q (w 0x2c0470b80e701de 0x26d437b857b058a 0x1c6c70d853712f2 0x5400780190dde) (w 0x1d2c71287ac8483 0x26d437b83730af6 0x1bbc70d853712f2 0x1c6c00a800f0032)) (q (w 0x385e464841286db 0x1da2092c0e70249 0x25e41b6833f1c2e 0x3c00c86ef0482) (w 0x29f46a64241802a 0x82415080090002 0x1a3460f866911ba 0x1a943a5873b0d3e))) (q (q (w 0x2c0412084330ebe 0x26d429b86f7058a 0x25e41b68337067a 0x1bbc38d8e1b0af6) (w 0xdcc00a800f0032 0x6437789b50dee 0x90638d8015001e 0x39c07783e70cc1)) (q (w 0x2b141e3847b07ea 0x1a8c352873b09f2 0xdb63af874b0d3e 0x14d229bc97d0e35) (w 0x14da2bdc20907ce 0x11da4dac47b01c2 0x385e0738a7d88b6 0x13bc2bd89b50702))))) (q (q (q (q (w 0x26d63af84f90c92 0x3843d6826705c9 0x13543b48361031a 0x156c1b689b50996) (w 0x2641bb83790126 0x3c12684f51186 0x90438d81bd058a 0x13cc6c048c386d6)) (q (w 0x1c6c0de88c30826 0x210a209c36b0482 0x1d2c2e88459199a 0x1adc1a348c38ebe) (w 0x230c23b84d50e76 0x1eb4172831704ce 0x230e162875f0e96 0x26d607084730a6d))) (q (q (w 0x5404f8b2d0349 0x1f9c17f4ccd84a6 0x1a1432f820907ce 0x333405084ff0366) (w 0x6f4162874b136a 0x3bc073840106d6 0x104c20a855b1186 0x9041c6871b025a)) (q (w 0x127c22383f28827 0x545fb86e88d0b 0x1f9e00780190e36 0x20dc0d084f5013d) (w 0xb0204fc253002a 0x27c0ba83a70462 0x1d94256815b0fce 0x94c126836b0826)))) (q (q (q (w 0x1c6c0968241037a 0x156429683fa813f 0x57c03183a70552 0x8c6120871b037a) (w 0x1baa160c55b07f5 0x181423d856b079a 0x17c4593876909aa 0x127c1f182c10eca)) (q (w 0x540ba82310332 0x57c031800f0032 0x5d6120871b037a 0x1a6c33c8a7d023d) (w 0x13544a983430676 0x2c9c3b482070412 0x8c6120875f0be2 0x127c58a8447033d))) (q (q (w 0x13b46fd836c8827 0x1eb417282670826 0x5d411887d10ab6 0x9040de8207058a) (w 0x6400a871b025a 0x19fc1194175801e 0x5d425681550fa2 0x6438d81d503a6)) (q (w 0x19920bac015001e 0x78c1dc868914c6 0x99c1e783c7079a 0x14ac3d682e50a6e) (w 0x18c3e8855b0582 0x5d45c98157095a 0x81c10482c50ebe 0x4b412081bd0e72))))))) (q (q (q (q (q (q (w 0x6400a800f0e36 0x28415f8be682eb 0x1ce4104800902ea 0x1d2c04f82fd11ba) (w 0x27e16282410e36 0x1bb438d88990481 0x3c00c812d013e 0x1baa04fc71b002a)) (q (w 0x10ec1f941759116 0xe0c682830a8463 0x3c00c809f0dee 0x90438d81d5002a) (w 0x172c4ca409f92f2 0x16d427885590a5e 0x27e04f82c187ca 0xdb60ec81d31311))) (q (q (w 0x2aa4352851709fd 0x6bc3af874b10ae 0xab42d5838d0482 0x16ac1b985c70b86) (w 0x171c15582c10ab2 0x169a160c5590b56 0x2e32209c52106da 0x1d7c3a5852b958a)) (q (w 0x171c2e182ad0836 0x241c0d784fd0c92 0x1f442b1838d0482 0x14b600a8019001e) (w 0x135c3108a571085 0xe5c3af874b18ea 0xaac15684b5035e 0x14de1c6824116d6)))) (q (q (q (w 0x345c0a68c6d02a5 0x1cf417a893901c2 0x75c36886d3183e 0x1d2c0e98015001e) (w 0xcd41c682410ebe 0x16a44ec8e148cf3 0x134c6088de507c6 0xaac29b84f10cf2)) (q (w 0x13f448384b516d6 0x3c00c8563072e 0x6bc3af874b002a 0x2b8a29bc38d0482) (w 0x642a683eb15fe 0x7640ea8015001e 0x1bdc09f8da08cf3 0x5400780190582))) (q (q (w 0x14dc3b286f90be2 0xb0600a8019001e 0x3c00c8e190a89 0x19fe0ec81d5002a) (w 0x5400780191c31 0x222e4d38e128fcf 0x17c4160867f0fce 0xb0629b876504a6)) (q (w 0x94c0ec888b048d 0x2a9437b45378bde 0x3c0eb801906e6 0x17c41b581d5002a) (w 0x20ea160c2c10a5a 0x6437b83830bf2 0xb043a28015001e 0x74c12684128a5b))))) (q (q (q (q (w 0x2ffc242441383b2 0x117c25584f90996 0x5400c800f0dda 0xa1c1bb86648cff) (w 0x78c17f82fd0d12 0x158c1fe806b0292 0x1a440f147e784ce 0x105c01583d50d86)) (q (w 0x1eb441f82670fce 0x14b416285090ebe 0x52c4ea8a8e8d87 0xd6457b47e781c2) (w 0x132c3f386c30e7a 0x19fc37d84fd09f2 0x1d140e981d70dda 0x5400c800f0582))) (q (q (w 0xf8c45241d78ac6 0x276441dc59b0d87 0x16a43ac85f50cf2 0x1da41b089f50b56) (w 0x75c27c84cb09aa 0xb043a281d903a6 0x27643ac41d78ac6 0x222e4fa85ab0b52)) (q (w 0x226634d86a90561 0x1da41f183611115 0xb043a28add124a 0x75c37584f90996) (w 0x158c00a800f0032 0x229605182b09117 0x17242e182851131 0x922461c5890676)))) (q (q (q (w 0x1da46fd89f50b66 0x20fc19a81dd1186 0x2982461c75f0f5a 0x1f9c461873d06b2) (w 0x117c33f86fb035a 0x13e4265888b0dda 0x75c37584fd0352 0x14b416087450ac6)) (q (w 0x75e00a8019001e 0x1cf233fce1d0825 0x19fa445c2c115c2 0x19fe00a800f0032) (w 0x194c461cd410e71 0x17c416087450cfe 0x1d624c4c1d70eca 0x14de2a785590a6e))) (q (q (w 0x1d4a4dac3351021 0x194c27c84cb0372 0x45c4da8add0ed2 0x14b416087450ea2) (w 0x1bac16e81d70eca 0x5400780191312 0x1d6a445c1431116 0x101430d865306c2)) (q (w 0x3c12c848307c2 0x17c422f89a30952 0xb043a2888b1892 0x1d6e4c481d70eca) (w 0x186c20284c11945 0x2b74376845f1346 0x1c6c2568b270ed2 0x17c44c486eb0eb6)))))) (q (q (q (q (q (w 0x3c00c81d70eca 0xb043a28259002a 0x32f4530873c83af 0xcd422f88430372) (w 0x23c44db84cb09ae 0x32ec3af874b0c16 0x3c00c86eb0b12 0x1b9421c8285002a)) (q (w 0x157c2c485c90b86 0x5400780190dd6 0x1da40eb82c10e8a 0x268c205861a8dcb) (w 0x117c12c85f10f82 0xde46408dc48e37 0x1c6c3e8882d06ee 0x3c00c86f90b56))) (q (q (w 0x1c6e3b4874b002a 0x16fc2d386c30a99 0x268c30d840b080a 0x13c422f871b0bea) (w 0x1b94209854f09de 0x7640ea81d3049a 0x13b4296825904a6 0x3884709424d83ae)) (q (w 0x94c2fa8679134e 0x9340ec81d31b5a 0x94e00a8019001e 0x2b3c35483170d35) (w 0x5241588dd50f5a 0x13fc49383fd0296 0x1d9c20d85930832 0x1d2c4128a431b8a)))) (q (q (q (w 0x14b416087450ebe 0x13bc284824d0c3a 0x27c2ac81d709e2 0x6412986f90b56) (w 0x2422129c015001e 0x94c3b286531c3a 0x1d1400a800f0032 0x2312129c24d0582)) (q (w 0x1f442d78dc51afa 0x1be428185ab16ba 0x13c4277852d0e96 0x93412986eb0abe) (w 0x64160874503ae 0x231212cc015001e 0x19346e2837706f2 0x2374023820c8827))) (q (q (w 0x2b141fd8dd50d2e 0x19e42a6841507c6 0x104c2d485b30c92 0x1d7c3a581d903aa) (w 0x157c27884ef0a5a 0x182429482530dd6 0x117c12c85f51346 0x3c0eb82c10e8a)) (q (w 0x94e12680150032 0x9341298b5d0ec9 0x3022126c2c10e8a 0x245422d88b90042) (w 0x28c43af874b118e 0x249402481d712ce 0x1bac1e6855f07fa 0x1d4400a800f0032))))) (q (q (q (q (w 0x2a0c65a4253849a 0x1b241f4809f00d6 0x94c27b84d30da6 0x24944b383fd0092) (w 0x157c1e68add1462 0x5400780190dd6 0x75c296875f0e96 0x290a129c24d0ea2)) (q (w 0x104e2b18259800e 0x164e32985f11185 0x19e62a6883b0cf1 0x16a42d587590bea) (w 0x164c3e885631486 0x134c26a876909e2 0x540078019096a 0x1d2c0ec81d503a6))) (q (q (w 0x1d440eb82c10e8a 0x1b0e1298509049a 0x7640ea81d30cf1 0x1d2c52185a91c2a) (w 0x6400782530a12 0x2b4233cc769002a 0x52c010865f013e 0x11d423d804908b6)) (q (w 0x1d2c33c83c707ea 0x1d442b186c309fe 0x75c27784f1049a 0x170c5148a428cf3) (w 0x27c27885ab0296 0x13bc33c85f50df2 0x94c28481d70e96 0x6400786c309fe)))) (q (q (q (w 0x9343a88563002a 0x1b961bc8c808cf3 0x13bc27888f106ee 0x642fa86f913ce) (w 0x1c6e3a58015001e 0x1d642d48e210a89 0x163c5b989e70c9a 0x64478860b0b22)) (q (w 0x7640ea8015001e 0x1c220eac75f0e96 0x163c4044759903e 0x267c2e1475b878e) (w 0x7640e9843912ce 0x1f442b1825303ae 0x1d9600a8019001e 0x75465d899f1461))) (q (q (w 0x1f4433c871b0eca 0x74c00a800f0032 0x1d440eb852d03b2 0x7563618253049a) (w 0x1d140ea85930cfd 0x23c20eac2530582 0x7640e984d50e9a 0x1d441fe83c504a6)) (q (w 0x1f442b181d5049a 0x164e00a8019001e 0x1be404f8cf51ba9 0x290c34685a913b2) (w 0x164c3b484ef0da6 0xf1c1e783e3086a 0x1f442b183fd07f6 0xb043a2875f0e96)))))))) (q (q (q (q (q (q (q (w 0x9343a881d70a5a 0x3c0ea82530a12 0x275204fc0150032 0x75604f853703aa) (w 0x74c0ea8e1d0a45 0x3c129809f03b2 0x1c2200ac0150032 0x243c5cd409f8f5a)) (q (w 0xc520eac60b06e6 0x75e2fc813f0706 0x1be20ecc13f13c1 0x16a42d582030a9a) (w 0x4fc37b8acf0602 0xefc1e184a70232 0x1be2126c0150782 0x9344f382538bea))) (q (q (w 0x1c2460f83948583 0x292c42886d1055a 0x16cc30484cb09a6 0x32e4328864f09f2) (w 0x1bb440286f510f6 0x13b425584ad0cb2 0xecc37384a70946 0x541c683c1077e)) (q (w 0xa40048c4c8a5b 0x173433a847708ea 0x206456784f70b96 0x1bd45e386ed10ae) (w 0x1be42ab85ab105a 0x17c42fa86f70fa2 0x305c096852d0bf2 0x102420783b3035e)))) (q (q (q (w 0x389a296c0150806 0x34ec1aa45378bf2 0x1bd437c8c2d0c86 0x132c26a85ab0b0e) (w 0x158c27c85c70b92 0x12b437687d10cb2 0x13b40d78c170956 0x1bdc09f84a70946)) (q (w 0x10241df840f06e6 0xe3400a83c10806 0x14b629685370722 0x183442184d10c4d) (w 0x4b425344d18b22 0x183657384a68b27 0x19e600a83c1077e 0xef4705852d09fd))) (q (q (w 0x188a33fc6f5002a 0x15a46dc46c38b1e 0x15644f58c7c8e37 0x5438d86f910ae) (w 0xefc09f860c8e37 0x183629680150782 0xb2c17e47458be2 0xab415583970692)) (q (w 0x1c2433f861d10f2 0x46425486ed0626 0x1b9c27684a71c0a 0x14b400a83c1077e) (w 0x1d1437b83730be2 0x1be42b485428cff 0xf0c32888570b52 0x1ba433f8015077e))))) (q (q (q (q (w 0x17c43a286f706e6 0x210c5458dfc8cff 0x172c25d852f086a 0x279c40c8aa90b9e) (w 0x1be42ab85ab10ae 0x46457384a70bea 0x28ac15682ab0dc2 0xecc37383730736)) (q (w 0x14b400a83c1077e 0x318233fc67f0fa2 0x215c32886f90b52 0x1d1600a83bf0786) (w 0x2b5226cc4d90eb5 0x17e4306474b89da 0x13f2306c67f0dee 0x1d36276867f8a5a))) (q (q (w 0xab442189c10dd9 0x14bc1cd8435178e 0x173c2e584bb1602 0x20b437a88191552) (w 0xecc37385570b56 0x100c3068c170a5a 0x19fc00a840f0812 0xf041df85928977)) (q (w 0x12ec2f887888a5b 0x17e42fa86f70df2 0x183460b874d0a5a 0x5420784090806) (w 0x4b43a684a68977 0x183460b84bb0a6e 0x100c20483bf081e 0x210a25dc0150782)))) (q (q (q (w 0x172c19082650b5a 0x20944ca85c3050e 0xc862b185ab18fa 0x1ba229bc1bd13a5) (w 0x25fc41b81671586 0xffc34381b30142 0x171c2d485b10a9a 0xd8419086f90a6e)) (q (w 0x135426984cd0dea 0x6f42b184fd09f2 0x12ac24a87d10dda 0xecc37383c3095a) (w 0x102425d8a45077e 0xdac00a8403081e 0xc82050c4ed0286 0x120c37684d3099a))) (q (q (w 0xef41d986e70996 0x1be427c80150782 0x128c2f885f50fa2 0x4b400a83c1077e) (w 0x6cc24980a08367 0x16b439d40a189da 0x6ce4ca84f90b96 0xf1c23d8b4307f9)) (q (w 0x6cc2788ac50e76 0x170c13286a30d4a 0xde42d581bd0b8e 0x158c37b86f906ee) (w 0x17e42fa87d10dda 0x127c25384ad0956 0xecc373812d0142 0x12ec52283c1077e)))))) (q (q (q (q (q (w 0x54201840f0812 0x145c49382b08143 0x99434d86a50d52 0xecc37385c70b86) (w 0x1f4437c85570b56 0xde41bb84bb09e2 0x28437d85f90dee 0x199a0d9c5f10bea)) (q (w 0x13e2249c0e501d6 0x18442e183210836 0x155c2d581b3132a 0x17c42fa87d10df2) (w 0x145a0d9c3b30dce 0xac4589892709e2 0x99434d86a50d52 0x16ac190c5c70b86))) (q (q (w 0x12ec1d986e70a6f 0xde41bb80a10df6 0x150c14f85be8b27 0x84c374460d8a92) (w 0x4640a286788cff 0x1c2233cc2c505fe 0x29140708679127e 0x100c20784090976)) (q (w 0x2e7400e4679802a 0x1a1e1d38df30352 0x1a1c19a88e9013d 0x884114822b0cf2) (w 0x103c25d8a450dee 0x28437d836b0806 0xefc20481b30c1a 0x19fc10183c3002a)))) (q (q (q (w 0x8862548486813f 0x27e04f82170dd1 0xdac374813f10dd 0xefc04f854d0b7e) (w 0x5420483c30366 0xecc37383208453 0x16fc13f85a90976 0x1bec1bb809f0a9a)) (q (w 0x6cc306854f0142 0xf0c00a83bf0812 0x24e204fc2290dee 0xb3c584830d044e) (w 0x8a62c986f6844f 0x106c278826516e5 0x13f42e18825096a 0x6b42d58557124e))) (q (q (w 0x1b41e683fc8457 0x28442a786eb0dda 0x8ac3c486011a82 0x89c37b896d003a) (w 0x12ec52283b30dce 0x6cc05086fb06d6 0x100c204809f0df2 0x89e3748015081e)) (q (w 0x102425d8a2f1489 0xc8600a840f0806 0x741ad86171309 0x1b9c2fd822b0caa) (w 0xdac25d8a450766 0x27c37c80a10df6 0x5420784030812 0x164e19086f7044e))))) (q (q (q (q (w 0x22cc376880b0dd5 0xef41e185fd0952 0x12ec52286530dea 0x54201840f0812) (w 0x19fe61a849c8cf3 0xd2c17781db0cf2 0x164c3c486530c36 0xefc1e185ed0c12)) (q (w 0x6cc25d8a450782 0x100c204809f0df2 0x164e1138015081e 0x541e083bf0cfd) (w 0x182c04f86f90366 0x1a1e2ac89748cff 0x17f4459874d8dd6 0xf0c32986f50cfe))) (q (q (w 0x1be425d8a45077a 0x103c2018409013e 0x7233fc227002a 0x1954115835b130a) (w 0x164c168867f0fa2 0x1b9c11383210dee 0xdac25d8a450766 0x27c37c80a10df6)) (q (w 0x5420784030812 0x1be42ab8228844f 0xefc253813f013e 0x8ae00a81b30782) (w 0x102425d8b871489 0x8a400a8403081e 0x8ac2768c7d0406 0x8a604f86f90aae)))) (q (q (q (w 0x18f42d28d410dd1 0x17b416d824f069e 0x1bd432989950c12 0xf041e184ed162e) (w 0x1be40d984bb148a 0x8a43c48227013e 0x54201840f0812 0x15ac32988b28457)) (q (w 0x58c27c43219a82 0x1a0c39d845b019a 0x1a8c352869f0cc2 0x16b417281dd03be) (w 0x1ba419086eb0a06 0xbfc376820901da 0x129c70281190952 0xecc37383c30456))) (q (q (w 0x29141e083bf077a 0x27c37c81b30976 0x103c20482290f12 0xde41bb80150806) (w 0x89c38486f7058a 0xc0a050c0a10df6 0x1bd4186865306c2 0x31f438d8b170406)) (q (w 0x6cc1b586e90ab2 0x1e24050809f0df2 0x102425d8a450452 0x1d2c00a840f0806) (w 0xf041df81b30142 0x23b4374409f802a 0x102425d8a45027e 0x28600a8403081e))))))) (q (q (q (q (q (q (w 0x29144028b270de9 0x10242f8809f0976 0x58e00a840f0806 0x382c4b686530de9) (w 0xef458984f9003a 0x12b437d84bb148a 0x103c201840902c6 0x194c6cf41b3802a)) (q (w 0x13540c386f50332 0x2c4c27c801d0996 0x540dc8811066a 0x1bb40d98709022e) (w 0x58c25684a90df6 0x28437b84bb148a 0x5420784030812 0x4640d9875882c7))) (q (q (w 0xf041df8163094e 0x28437b85f1013e 0xd2c30d4163802a 0x19e41d541b386b6) (w 0x12ec522861b065a 0x54201840f0812 0xeac42e83b0844f 0x6e411386530c2e)) (q (w 0x17b40d982ef03b6 0x29142f883c10786 0x100c20784090976 0x349c13741b3802a) (w 0x89e00a86530372 0x1834459874d0df1 0x10241df83bd0786 0x8a637a80150806)))) (q (q (q (w 0x17f44b689270039 0x89c37a84d50452 0x89e00a84030dda 0x169c26a852502e9) (w 0xd6c1ab82eb0dea 0x6cc2f28227066a 0x1bec376881f0e12 0x381429681190952)) (q (w 0x1bdc0b184ed094e 0xef41e185f10142 0x12ec52283c1077e 0x54201840f0812) (w 0xd6452240a1813e 0x100c20784090976 0x17d41264163802a 0x13b416041758df2))) (q (q (w 0x6ce04f86f5100a 0x193427685ab02e9 0x144a0bac09f0c9e 0x325437581db118a) (w 0x1be410386e91a46 0x93437b85f505f6 0x29141d984ed145e 0x32e40d981630976)) (q (w 0x184c2e7809f10f6 0x103c204840302ea 0x213c37b4163802a 0x15342f68203059e) (w 0x194437c85a90bea 0x5d4304816310ae 0x27c1e083bf0786 0x183437c4163802a))))) (q (q (q (q (w 0xefc1e1854f0aae 0x155c12980150812 0x1bea0bac0a10fa2 0xecc37384ab0a6e) (w 0x172c2d78aa90976 0x173c17e8119093e 0xefc2fc86f70c9a 0x5d42d5885709da)) (q (w 0x27c2fa86f9002a 0x127c0a184b08367 0x19342e782fd0232 0x13b41df85f90dee) (w 0x1be400a85ab10ae 0x6cc050809f0bea 0x8a61338cc8844f 0x2441f87ad08ee))) (q (q (w 0x2aa41d986e7044e 0x8242d786110b9a 0x10d40b1870911ba 0x1bdc32685cb0a5e) (w 0x5d42d588570bf2 0x1bb404f85f50df2 0x27c12641758366 0x8a417141b382ea)) (q (w 0x184c23b85b30862 0x193c40686511106 0x1b9c07681b309da 0x32e40b187090766) (w 0x292a0d9c09f10f6 0x1be42d986ff04be 0x13b442b86510706 0xecc3738133094e)))) (q (q (q (w 0x12ec52283c1077e 0x103c2018409013e 0x27f437c4227802a 0x129c27688570ca2) (w 0x237417e82030232 0x305c11386f7058a 0xf0c0b187090366 0x100c20483bf081e)) (q (w 0x5d404f80150782 0x15cc2ce87fe8367 0xe0c10d86ff12aa 0x237437b8745027e) (w 0x16a42a1854d0406 0x194438486090df2 0x1bd40b1864f10ae 0xefc1e184ed100a))) (q (q (w 0x103c20484bb148a 0x5d40d986ed0806 0x93400a809f0142 0x2e9204fc09f02ea) (w 0x2864bd834303ba 0x58e12a832d16a9 0x15ca0bac26d13b5 0x6ce2a68543042e)) (q (w 0x89e0a88a9702a5 0x8a633684630661 0x231a115c5b11055 0x2aba126c6230b9a) (w 0x24941fe86bd0092 0x94e1e684d3099a 0xbc2137c8fb05cd 0x11d2160c5e50c5e)))))) (q (q (q (q (q (w 0xfc6cd42e78b0a 0x2ec22080b085d7 0x882190c1c50607 0xb5412e422188be) (w 0x110c6e3434b8cba 0x117c57484a3097e 0x112424e434f8bea 0x127a1d8c5f50a86)) (q (w 0x37a1d9c4450892 0x103e443816b0bca 0x10d6033804b02a1 0x2b92221c6550699) (w 0x137c00844459ad2 0x9941ce458589ca 0x4740a8459384d6 0x26e45e745a580ce))) (q (q (w 0x19761b5881e8c5f 0x383a0e3c1b5038d 0x13cc6e346798a0e 0x1a0e26f84848cff) (w 0x118e23181010909 0x1af6131826105d1 0x1b9e01d80d3077d 0x12fc21e841f13f1)) (q (w 0x1bfe07f82208ddb 0x2e7c17684c51b8d 0x117c2f780cf01a6 0x126c1d8471b8952) (w 0x121425f834f13f2 0x1c2437f83d70e36 0x1cf422f84a9188e 0x121224dcdb70a0e)))) (q (q (q (w 0x1bfe23584cb10aa 0x27e238dc60b1281 0x21dc18a474589c2 0x14c4297820307c6) (w 0xefc4368b7a8a63 0x2ec40e8849d026e 0x1cf40d7865109da 0x1d2e22f84a90be2)) (q (w 0x215c276812d03a1 0x14a43e5874b0e3e 0x17c42548b270f0a 0x2c3c598474b8f2e) (w 0xdac1b98783027e 0x117c59387850e96 0x14a42f887970952 0x1e342c388748e97))) (q (q (w 0x13fc26588490c82 0x12b438f81af06aa 0xc3c2f285eb1662 0x1e0c09f8b0f186e) (w 0x1e5c39e836b06e6 0x1d2c3c585290be2 0x156460a85c68e9b 0x16ac32884d3158a)) (q (w 0x1e2c3a687910f0e 0x2fda3a5c4ff0e96 0x1c7c38184ad025a 0x1d2c3a6c1af0362) (w 0x194c68d8ce08e97 0x1e5c39e874b0f0a 0x1d462568bde8e97 0x125c70889a7102d))))) (q (q (q (q (w 0x17a409f8bf28eb3 0x1d6e10b87590f36 0x1d8c15682ab0691 0x1e443afcb6b072e) (w 0x23545e7476586e6 0x2dac51584350556 0x1d6c3c183730eca 0x15a43c384a90f16)) (q (w 0x1e5c6d987850e9a 0x1d2c3c787510e3e 0x1e2c24d8c508eb7 0x3840758ae9036e) (w 0x1ac69681530232 0xaac19a8bcf003e 0xe5c51584350e06 0x1cf43af840716d6))) (q (q (w 0x1c7c3a687910f0e 0x1e0c1b985690ea2 0x36cc3c2875b172a 0x126e3cb874b0f1e) (w 0x2ba409e81371c09 0x126e24d876a8e97 0x144a3a6c2b90401 0x1d6e2c688ad04c2)) (q (w 0x148429184271169 0x26c424d475f83de 0x1da60ed8b628ecb 0xd12388c5890e21) (w 0x28b241dc37706f2 0x1d943c548498be6 0x26f42ac878e8ecb 0x92c679484f8f2a)))) (q (q (q (w 0x213c2af878c90bb 0x2f7c3e585c2909f 0x1e5424d878d0b12 0x320a427c84f0ed6) (w 0x1dac3ca884f0ad6 0x21de0b489f8909f 0x182c4f38b850c99 0x12a4427488b8936)) (q (w 0x135431148ad8f2a 0x182c456878b1167 0x126c1bc87871902 0x13e2456c3770f2a) (w 0x1e5424d84cf09de 0x16c4278882a916b 0x22b2461c7950936 0x2502456c8c3116a))) (q (q (w 0x1e2c26a860b1116 0x22b424d884f0952 0x111c331488b8f2a 0x129c0458c990cc7) (w 0xe0c09f85eb0616 0x12a43b284ed1092 0x222c3c185f3109e 0xcc418347658f2a)) (q (w 0x213e0b38182860f 0x34c25084c50bd9 0x3642f640d3819e 0x121424384c1069e) (w 0x141c2fa845f01a6 0x371c279840e81a7 0x36622f848108fa 0xb6a069c00d01a5))))))))) (q (q (q (q (q (q (q (q (w 0xe3c2f685bf04aa 0x2ec41f884c50a9a 0xd3e2fa845f177e 0x121c01d8bd30ed5) (w 0x34c1a7870907ba 0x34e283845f0e7a 0x147c1a7c5670ed5 0x27e46e384830856)) (q (w 0x34e283845f01a6 0x34c1f5834f0761 0x2ee2069c50708be 0x12442a485430426) (w 0xd3e2b385070bea 0xb6420a88a113f1 0x151435f80651bc6 0x1ac03385a90cb6))) (q (q (w 0x11ac3c383fb1b8a 0xf8c05e85090ac6 0x147c2c38bd303d2 0x17d425383eb01b2) (w 0x1c7c1a7813708be 0x311c6db87090956 0x1dac2b3850701a6 0x4fc2fc84a681a7)) (q (w 0x1ac033866081b3 0x1c2468c8980869f 0x29c03b80af00e2 0x30c20940a78dda) (w 0x2b1c562867301e2 0x11dc46383c7079e 0x115c22f878b08ea 0x1e1c0a1812d094e)))) (q (q (q (w 0x10cc37684cb0f22 0x3472057c4ef0876 0x290c1c083fb0c92 0x231c1e380e50296) (w 0x115c3c1847508ee 0x127c24e8119027e 0x1c7c3ff84b10f16 0x18b431a8639015e)) (q (w 0x17ec37687910f0e 0x13bc21d84330c3a 0x2be26584f909fe 0x1e143818d1b1225) (w 0x1cf438f81af035a 0x167467f854c8187 0x11d42e1892b0f96 0x161c3c5873d0ac6))) (q (q (w 0x178c22b85e70c7a 0x694253817b0656 0x1bb4265812d033e 0x110421d843f0352) (w 0x12721c7c0c301e3 0xe3c207c45f0956 0x30e21d86ed0186 0x362c3e685f513f5)) (q (w 0x1f2c526438f8a9e 0x3c42ec85f50c7a 0x139c0cf865902f6 0xe340d7871f025a) (w 0x10ec1c784410bf6 0x3c60d486ed087e 0x208405880851bad 0x694195816502f2))))) (q (q (q (q (w 0x1bb439e812d033e 0x292429b40858882 0x171c15480850e3e 0x1e0c22987cb1afa) (w 0x1e1c2fa85f90f1e 0x10fc21d838f0f22 0x30a042c7850352 0x13fc0788085015e)) (q (w 0x10fc21d838f0996 0x2be2fc8b20810b 0x21620f80850e89 0xc82061c41f08a1) (w 0x1e1415f808300f2 0x4dc483876b0812 0x13ac22f84a7027a 0x114456684530816))) (q (q (w 0x107c37684cb0e7a 0x3c638f85f5010a 0x102c27585f5081d 0x107c3768451159a) (w 0x2f0a078c0f1010a 0x2540cf417b825a 0xe3e1e3847a8657 0x9ac207c3731075)) (q (w 0x223c52c89e70f06 0x13ac22f849d0bf2 0x1e442288acd0816 0x158c20f86ed0996) (w 0x2143cb80f10f1e 0x279c135883a8827 0x3643c1888f14b2 0x117c255871f035e)))) (q (q (q (w 0x2b3427f840b09d6 0x132c3c8841308a2 0x2143cb841f0dda 0x216078878f0ac6) (w 0x5ea061c40b0185 0x582078c5f1095a 0x13ac08384af014e 0x187420f80c3036a)) (q (w 0x29e04287950936 0x2143b288270f09 0x30c05387028187 0x117c24e40a78e3e) (w 0x29a061c5f10952 0x1d943c284cb120e 0x30c2754085810a 0x29e20f8acd0816))) (q (q (w 0x23120bdc5ab07a1 0xf462888cb90b66 0x2332209c6751605 0x27e220fc4fd09da) (w 0x1c2221fc4f309ea 0x3643c14481826e 0x121e2e6845704a2 0x129a260c4ed1c11)) (q (w 0x127a182c5eb060a 0x2a0a262c12d087e 0xf1c47b462d89e2 0x192c21b83f48c73) (w 0x1241f4467389e2 0x76235fc3f507fa 0x13c427c41d9836e 0x8ec3a682388ddb)))))) (q (q (q (q (q (w 0x141c2b38c468e8b 0x1f3633983b88e9b 0x17342e88b630046 0x24545b383fd0836) (w 0x1d942b1879111be 0x1b5241dc92b0f1a 0x210a062c4b9018a 0x16bc50c84b99afa)) (q (w 0x16be2d585030eb6 0x132c376838108e9 0x28ac4808091031a 0xdac1c2882110f6) (w 0x45c3c181b9034a 0x115c22f81d70f16 0x2f7425089f90bd6 0x50c02180130f22))) (q (q (w 0xfb4005873d151a 0x2e3a009c49f00b2 0x1cc3b5411787e2 0x10a420e81b71956) (w 0x10fc58984830e06 0x117c09e849f09da 0x1b560d78ba883af 0x17e416b81390621)) (q (w 0x222e08589fe8eb7 0x1daa450c10b1339 0x1c22456cd1900f6 0xfe444583c51842) (w 0x10fc2628a9307c6 0x139403184ab08be 0x215442544c58ac6 0x1316255846b098a)))) (q (q (q (w 0x8845d584bf1c3d 0x15438480fb1592 0x74444584a3173e 0x117c26287950be2) (w 0x572110c8ad0956 0x12ac110846b10aa 0x195c5084221825a 0x17ec3b28656898b)) (q (w 0x212e24d861d1422 0xefa42ac1111b7d 0x30c5db81d1019e 0x22b609e81169117) (w 0x1e5a240c13d0901 0xa0c65048b589ce 0x171c4f3858f09de 0x23c413587cb162e))) (q (q (w 0x1e3c37688b5111e 0x158c3c8878701a6 0x230e265884b0f2a 0x132c461871b1169) (w 0x32aa38dc45f090a 0x21540eb81b700aa 0x1c0c38d82210e3e 0xf1420e842915e2)) (q (w 0x88438f845f0906 0x139442587950ac6 0x212e26f88cc83af 0x127c5e683ed13f2) (w 0x117c42a843f027a 0x67a0ebc1d70e36 0x2543a18cd7193e 0x69238dc1b7027a))))) (q (q (q (q (w 0x1e144808097070a 0x2a3c3a483350daa 0x75c110871f0e7a 0x6dc22f80d90f06) (w 0x644058474990aa 0x1e140c282bf0323 0x4642408b810106 0x6dc110871f0e92)) (q (w 0x22d639e871b10aa 0x24dc4fc82bf1a95 0x22d4265808509be 0x18c5788703036e) (w 0x1dac1fa83e307fa 0x1c7c25487950ac6 0x102461c1d70442 0x2154384804183ce))) (q (q (w 0x4fc4338743010e 0x34fa433c73d03b2 0x10ec45a48cd89be 0x27e404c80b3010a) (w 0x1c0c0db8063119a 0x2ce110871f00da 0x5e438483ed1169 0x18c04c819f02ca)) (q (w 0x1c0c0418481036e 0x2356110871f00da 0x23544fc84df151d 0x2ce46183c50166) (w 0x2541f68877033d 0x11fc42a88b5027a 0x1b438181b70166 0x75c110871f00c6)))) (q (q (q (w 0x21c6d787088167 0x6940b288210e86 0x212c4fc8099033e 0x1c0c25382bf0bb2) (w 0x6b408c83e30f0a 0x53c1fd81a9035e 0x117c39e80b302a6 0x1e54110871f0ac6)) (q (w 0x2ce3b581d70952 0x213410b866307e5 0x27e223fca010706 0x6fc04188cd0642) (w 0x120403c80e1057e 0x98c1cd44818166 0x1b8637086d50cc7 0x206a426c1af06e6))) (q (q (w 0x12043b5481b835a 0x21343c2881b0e06 0x46424b80d90f06 0x1c7c22f87910f0e) (w 0x21da240c1d70442 0x21de0d281a10132 0x6340ca8085016d 0x255c043835d0306)) (q (w 0x1e1443b837f1042 0x21639e81a9035e 0x11f40438d551b99 0xe0c43381d90f0a) (w 0x21dc1b58a2b0f06 0x3d4031876b0e7a 0x544033846b0f0e 0x206c38180851a5a))))))) (q (q (q (q (q (q (w 0x1c7c0eb80e10902 0x1c0c0db80b30442 0x216110871f1036 0x51c23ec04d07f5) (w 0x89e11383fc8903 0x2140a381450902 0x1c7c23587870166 0x12a43ca85630442)) (q (w 0x1e1c113408583ae 0x12a43ca856308d6 0x1c7c0a2814703ae 0x1c7c0a3847d0442) (w 0x12a43ca85630442 0xf6454740b383ae 0x6140b28709028b 0x19c0a881a9028f))) (q (q (w 0x384110871f0086 0x2cc042808909ca 0xfec21b8c80844f 0x13dc2678dfb1056) (w 0x182c44786250f06 0xd743cb827f03b2 0x1e1419a83611202 0x5440d481af031a)) (q (w 0xd76044873d0f0e 0x25c384804104b9 0x2ec058841d012a 0x6dc0c281671aa2) (w 0x1dac05e80890e7a 0xd74031802101ea 0x1e1c27280b3044e 0x214110871f08d6)))) (q (q (q (w 0x12a43ca856301c2 0x54c38f404183ae 0x6dc0a340b38442 0x3d642a808909ca) (w 0x1daa0a3c08507e2 0x2c40cf81671aa2 0xfcc02c8055036e 0x75c39e8497028e)) (q (w 0x51e04280890802 0x279c65c85af1485 0x1e3c3c887870f96 0x6941b5822790f6) (w 0x6dc20a813d012a 0x18c45a876a886f 0x21543a4811906ba 0x117c06c8783086e))) (q (q (w 0x1e542b182210e3e 0x139402081d70952 0x3d2020c147010a 0x1042fa84a7027a) (w 0x106042845f028e 0x13fc2658a9b15e1 0x6b403680b301c2 0x88438f80410e06)) (q (w 0x75c25487950ac6 0x255c48089428083 0x6641d34085856e 0x1cf4059c0850312) (w 0x1e34069878e81eb 0x1e5c30589b7162e 0x22407a83351a36 0x6a40d784cb0f0a))))) (q (q (q (q (w 0x1c0c21f84fd09f2 0x1e5402084ed1626 0x88438f81d70952 0x34e1ee8a8e8083) (w 0x12a45bd888b1591 0x4f45e240f588be 0x75e5bc8484828f 0x33ea15bc2a30b7d)) (q (w 0xf7a1aec5070ace 0x61221bc0390852 0x119c39b84a301ae 0x2e7c58e84a281af) (w 0x3a4011883e887f 0xdfc12b447d9216 0x2a9212bc1b712ae 0x127c2f583e314e2))) (q (q (w 0xb92240c13f0942 0xc522d7c4790baa 0x86c62986258546 0xc9417847378bee) (w 0x36c4f44325859e 0x27a206ac0d5064a 0xc9c196885b019e 0x141c2fb80d50bda)) (q (w 0x40461240cf859e 0x7cc290827905ea 0xb3c283821b04ba 0x357a06ac0cf0032) (w 0x3562fb80d5059e 0x7cc290827905e9 0x97409a873681b7 0x6406780d501b6)))) (q (q (q (w 0x36a00cc2cf0a0e 0xb3c28381f3184a 0x148c46b83bc819f 0x3540fb809e81ab) (w 0x35600a85070032 0x36e2fb83f10afd 0xbd429083530b4d 0xef401e8a9907b6)) (q (w 0x96c29143258a0e 0x86c067825d064a 0x17dc2a48c0f1c26 0x36c06a8019059e) (w 0x18cc2d3425b8a0e 0xbd400884650bda 0x148c2908c2507b6 0x17dc06783bf03ee))) (q (q (w 0x36c06a8019059e 0x6612d83eb0a0e 0x3c0e9836d1779 0x141c06d80d50032) (w 0x6623288f4801f 0x7dc00883db1545 0x3563ad809e819f 0x141c2fb8019019e)) (q (w 0xfc40078539059e 0x14e44cc425b87d6 0x167c6654325801e 0x1492192c325002a) (w 0xc9406a81f707b6 0xfc400785390a0e 0xf45ed8524864b 0x26940fb89e31356)))))) (q (q (q (q (q (w 0xb3c28385f70eb6 0xc940078539002a 0x138c30d403d84b6 0x131c22f83d70912) (w 0x96c27a801a84b7 0x19b411484a7098e 0x117c2f6803d0272 0x8a62fb8507059e)) (q (w 0xbd4318842b17b5 0x96e06981f71bee 0x2fbc192c449056d 0x50410f84a70a9a) (w 0x45412d43278bee 0x27c080822884b7 0x117c2f6832704b6 0xf416785070bee))) (q (q (w 0x2cbc10d86248453 0x5416785f704ba 0x4bc4ef425b807a 0xb3c617809f025f) (w 0xd441b1825a864f 0x17dc09c888084b7 0x2dd418a4351802a 0x27c1a9c21f0a9a)) (q (w 0x17dc12d82f503ee 0x1e0401e82cf0a0e 0x4fc007856706a2 0xc9e07c832684b7) (w 0x17dc3c0835316a1 0x159c01e82cf0a0e 0x96e09f825b001e 0xd4607e810f013d)))) (q (q (q (w 0x4fc2fb83271a29 0xc9c258899a864f 0x3c2b2803d0452 0x153415b831486a7) (w 0x64067809f043e 0xb3c12d803d027e 0xc561a985f70a0e 0xbd21b1c1f30e61)) (q (w 0x22dc04f81f706a2 0xecc2a6821b043e 0xc9c00a83150962 0x159401e8229027e) (w 0x141c167825b001e 0x1dfa007c3530bee 0x10a45a5403d8ac6 0x95430d421f885e))) (q (q (w 0xf344704229934e 0x182c2e088bc84b7 0xc5c67c4315867e 0xd4e0948ddc864f) (w 0x7dc17882d3013d 0x116c5b3436d85ee 0x1a24347865b0926 0x23c21d9c06700d6)) (q (w 0x68a1dfcc11188a 0x194c58843db82ce 0x74e0e986e6885f 0x5c2078c4f301e1) (w 0xd5c6e941718382 0x131e09f882886af 0x212a2bfc5f91549 0x13a46bb459f88c2))))) (q (q (q (q (w 0x17062b08b1a8b4f 0xec2312c5771c19 0x17d43a543b187d6 0x58e16a81628c63) (w 0xc9a053c43d014d 0x6dc4f043278aee 0xb9e1e682e68c67 0x364a042c1c50109)) (q (w 0x6dc6e7466d81c6 0x6ce2fb81b28dcf 0x325a296c4ed0a59 0x11046e04731973e) (w 0xde08980368e6f 0x22298c5f90a61 0x4404f40098e4a 0x1d260b481650023))) (q (q (w 0x1ace35987a50bad 0x141c64481ed1a15 0xe7c13488be8e97 0x474671475b8686) (w 0x2e023d2c15302a2 0x1ac0338a151506 0x6bc36983ff0f4a 0x20a626984cd09aa)) (q (w 0x19c3358ce31951 0xbf23d2c7a500d6 0xbda425c319062e 0x21c0c448558212) (w 0x219e1c288211202 0x16f243bc0ff17a1 0xfb40d2844f0546 0x105c36145bd827a)))) (q (q (q (w 0x22061aa87fe8d87 0x212c135858f14bd 0x14d245ac6270c46 0x360245bc287051e) (w 0x2bc438b48c3836a 0x237e096815e91ab 0x6ae0d582af10f1 0x1c5a474ca0507f9)) (q (w 0x2c68f48ed835a 0x141c3068ae50802 0x129c06c844491eb 0x111623285f509e6) (w 0x23de09881270de9 0x4340b087bf1a0d 0x1efe25581b50f02 0x23a21a9c1bb06a5))) (q (q (w 0x158c0318d070a8e 0x6d44e187bf0fc2 0x56c61388f68a8f 0x2c442568657037a) (w 0x11ea2a3c5470ffa 0x116c1c047bf940a 0x4142a348e988b2 0x11ec47484768a8f)) (q (w 0x151e2a3878091d3 0x23de392847d1ae9 0x23ee08e8725179d 0x1bd41f88b7f094d) (w 0x13b42d488fb003e 0x1d8c6fd8cb70406 0xdcc51583491442 0x1fcc2fa87f904c6)))))))) (q (q (q (q (q (w 0x47447b87970232 0x1b5439287f9109a 0x21e452483731456 0x304427f48fb835e) (w 0x1a8436583e9121f 0x252c10686930d2e 0x21ec1a4831d0ec6 0x213408e88f704c6)) (q (w 0x28ac43c8a490e4a 0x14a40d786d506e6 0x320426b86229227 0x182c19c894b1086) (w 0x292439289130c47 0x21e4131837310f6 0x188a489c6d5035e 0xdcc43d8a490e4a))) (q (q (w 0x36d4387462384c6 0x105450e82af07da 0x7c34986f90d42 0x252c1018bcf041a) (w 0xd24464831d0ec6 0x1de4510862311f6 0x464131887b0f1e 0x1c94426811d11ee)) (q (w 0xdcc51588791492 0x188e48981af0daa 0xee237cc4e71541 0xf3423d8b670836) (w 0x244e6718aee91f7 0xffc5b986810541 0x1a062ea845908b6 0x2d9c47d85cd0ce5)))) (q (q (q (w 0x1e2a49fc3cd0f22 0x25b626a894b8082 0x126a4c0c2ab16d5 0x195c301496d92da) (w 0x17ec3b2849b0c3a 0x340c4b2449b8be2 0x100420584ea92cb 0x26262ac83fa89d7)) (q (w 0xffa24dc4ad0935 0x1d9449b49998f4a 0x126c38f896d0bf6 0x164e2c9839e8937) (w 0x182c47883270c4d 0xb5c6978708864f 0x159c3a68d3d0532 0x85c2838c6917ca))) (q (q (w 0x13040544709827e 0x126c02081430962 0x1e14384892b160e 0x1e2c2b1813f1402) (w 0x85c24d87950082 0xc9425340a98ed6 0x1e3449283e30366 0xc2c43e85e91b1e)) (q (w 0x884099878b17e6 0x2a438f849b0bee 0x9f2054c76b042e 0x155c6f841b3886e) (w 0x1f2c3c7849b0f2a 0x2fc406c42218152 0x1042192c5f90256 0x1e542ab812b09da))))) (q (q (q (w 0x130624d80a90f1e 0x97c2e386391865 0xdac665887b1972 0x1e4439e8325090e) (w 0x1f2c65b85570f0e 0x126c3ca80a90f1e 0xdac11043258982 0x155c19283e302f6)) (q (w 0x126c054878f0f2a 0xc960818d828443 0x1c0c3c68a510c65 0x178c1f18c3f124a) (w 0x132c27684a1093e 0x6bc48384b109fa 0x17e4110871f0e7a 0x1e540548d8b027e))) (q (w 0x8863cb849b08d6 0x279c5ea889f0a55 0x8843e58b170c16 0x1e3c3c387911b16) (w 0x252c24d87950152 0x443 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,14905469166097913233458),(4,25691961310803128121204742),(7,127008962437301),(8,981897982155833478),(9,4990022473164869146265911707467801),(10,163),(11,119860593524871),(12,1139545960823349426),(13,119860593524883),(14,657604719426961424),(22,7674638256168252850309),(26,990895282853200005),(27,68916889244796382031970464),(30,16644374633),(32,14295662644),(34,2435240462846508867604),(50,1040433780048076967),(52,720660063086248069),(66,8117436684477937098892),(69,136904701436071),(79,9798992004),(80,68726255165485),(82,136904768413849),(83,1135044010127794383),(84,127005875404852),(85,92368640614409),(87,999917878626410649),(89,552187755562648385462631276684),(97,136904097571014),(98,262472003416143311759844327445),(103,76473007717344430653874309),(105,1031445275242299525),(106,100616455110788),(107,74357055446578508348940428),(108,122059885166775),(109,1044962122311065735),(110,100067639189659),(120,16711901337),(121,3099161102320341663748),(122,1121518367771631778),(139,1040450275272474759),(146,14647097636781151133702),(151,1040432131183157383),(162,990909029768396933),(163,1108007568218382471),(177,9261373536966916104360),(183,876598),(184,990895282383364229),(186,1031448572636569773),(189,57181517430846),(200,53198639719288235845845128),(213,35737819095057),(217,71334445664062866655125668),(227,122060555886739),(228,218259904036963),(229,224307217989731),(230,213861857525859),(231,216060880781411),(232,136904097570966),(233,896314743211597958),(234,68723839303735),(235,8117526774611486638104),(236,999899734134243473),(240,1315079681447600132),(241,1315106069726666756),(248,12148121733),(250,9335097462319832473764),(252,810742502202318980),(253,99517749108884),(254,8412530547011919970436),(255,1026919682362613892),(256,1026919682631049348),(261,727941992397229697565156818950),(262,1324114368627269638),(270,9076838540037728886919),(271,1121523316177870989),(272,100617394069556),(273,1035923583082487942),(274,1035927981531652230),(275,569506824197738066751019999284),(276,1135045110847455431),(277,8389378127),(278,9335115471767988977758),(279,68726724984891),(280,126457864577158),(288,12886237208),(291,1121527164670107874),(292,37480611406061045989883948),(294,563009333827960917),(296,67077591801911),(297,267427088857244117076498096194),(299,7121240438656440869006),(300,549916910087789438655783173883431850885170),(301,486445941139406933),(302,102266259734690),(311,4612100382582011887636),(312,990909028627644563),(314,9445872512250003554485),(315,869294245227544724),(317,8744603462786767601812),(324,30239925592079),(326,999883789940473998),(329,1035927981732978822),(336,10256668958399333072914),(347,16040706239),(352,1157564209300938900),(365,837769598330101906),(371,468429892758446116),(373,990910679572848773),(374,9224493560170953719986),(385,7637744768020833730696),(386,9076797992246309183655),(387,9298267022916855414939),(388,116010624778388),(389,104465886920854),(393,382835107532316694),(394,68723839320117),(400,7637821338010592051336),(402,7969714099905612619909),(403,4612100384781706362926),(405,8191075029339883053191),(407,16712007893),(408,1108009767241474203),(409,76171403451734879827820699),(418,32038895677780574549164076),(420,37480611392548597437677612),(421,74356059173766546995822742),(422,140750441693329),(423,1787965337627672585),(424,12147925126),(425,84122572824711),(426,139100905914530),(427,869294245831614633),(430,1139537714687090857),(433,9335083949869669720237),(434,1153060604975915181),(438,1031427680908771462),(440,35737819275296),(446,8523265057398753345686),(448,32039855016569794759639046),(453,1076465876877131958),(455,50583239761940),(460,999917876814332054),(463,8389492796),(465,8412706195644597207193),(468,70124191552762044587573382),(471,139100503318681),(472,8560329705974465708239),(473,10810246937489835237385),(474,15053011587991498956848),(475,6980165699),(476,32039670540121858879045636),(477,100617260703879),(478,887298196832829572),(479,68726456688710),(480,950348591616016516),(481,124804368744580),(488,2251604988062499688624511932416058),(490,11953940565911115702276),(493,999903583431557262),(495,116561924366468),(496,125358017388676),(500,1468229558850871302),(503,15436415081),(505,126457663250566),(511,15053020595190753755202),(513,923326993851793540),(515,4362584081),(516,932334193106534532),(518,68726725025851),(519,3910993503941745344556),(520,824241202161049694),(521,3837386691972967055367),(527,1126020867820240928),(529,67102467358087024095707278),(534,609138438975003871658447847592),(535,139104932602009),(536,382835108740366361),(538,21442624430087),(539,14228693133),(543,9076834030940744499337),(545,1135043458492547217),(546,8560329705974666936488),(553,1712272),(554,1071984270166769830),(558,1751949738708197394),(561,990910679572979859),(574,247727118711201797),(575,8191250691168042033302),(576,609133602681244931553988771943),(585,14942245541958624911366),(588,8486452642841458180230),(589,16711581748),(591,122060287819926),(594,1153060609405583580),(603,745555),(604,2231327526893721222966990631977004),(605,80273342496833),(606,14905446628856108064800),(609,1135028616360984731),(610,138555176952000),(611,12953510066),(616,20771398479255089426400010074128334894),(620,8389304397),(629,138553297895631),(642,127004935594119),(649,59380540940324),(651,15053034108739421585474),(662,74354915340510592469336159),(664,534847527699899905044141367394),(667,262474724200137150584995561497),(675,138550613057660),(677,1026939476591943827),(681,6913040454),(698,262471398990104467993576652804),(701,495453140528062471),(703,104465887019174),(704,6936790980428728860757),(705,138000991436894),(706,121510330744965),(713,562985691576115232),(714,4612154448320146350157),(716,13429788191944442740780),(719,137453853434069),(721,138554371768524),(722,30238717452295),(723,9445872489157440684194),(726,6913015887),(727,382843355278901268),(734,69521425919072437271642247),(735,16040706222),(736,544991085953859592),(738,59380607754287),(771,77380587629359780008001717),(774,9076843046387410649286),(775,9445602264932655841440),(781,138555311210682),(783,37782953708079925550268453),(785,3911178174067127017497),(786,37480722248663321169739820),(788,563009333223759925),(790,168797668190788824411000695415506850594820),(791,31435834743030412382093316),(792,1040453574210109572),(793,8191178622027722571921),(796,5704925261),(797,1153060609606852813),(813,1751936540138848260),(814,105007051874326),(815,1769950938648330244),(816,1787965337157812228),(817,292768064733552672),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,29139474259987),(824,9335043388883439091857),(825,67077189263428),(826,468430992672219143),(827,3186967),(828,1121523316177797284),(829,3252503),(830,57178698678317),(831,1031446924510216389),(832,2150145892881844370974054807863320),(833,986407079945846932),(834,8486502191780993294470),(835,8389451877),(837,3219749),(838,3252517),(840,3350821),(842,3252519),(844,3350823),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(855,3350833),(857,2474706541639984282934696663859250),(859,3350845),(861,3350847),(862,29140346839060),(863,1468230659973169220),(864,3252549),(865,68727664648261),(866,3187015),(868,3252551),(869,3318087),(871,307041169708493863709275947074),(872,14942340130748496445506),(873,14610298737421724516418),(874,35738154885145),(875,1121522765549191315),(876,307042076661112988414421516332),(877,69823214498964601050357894),(878,70428452361207183754805398),(880,262463238002880242657853120534),(881,3318109),(882,309517956370694817696558039095),(883,66498742345049960996716628),(884,92368775725188),(885,1026900988382969956),(886,753743),(887,864771401797632064),(888,75566682310035130392395926),(890,1134987379439861884),(891,819735405523927094),(892,139102516707509),(893,684627416702812184),(895,7969952822022145548340),(904,68726389776452),(905,6308741167),(908,77682819084263437972709545),(909,67102688660462515377995911),(914,67),(915,76171514145718916993065096),(920,609136020532974220163387932820),(923,517521505343009488080813179040),(925,15053020596840490975298),(927,140754468642997),(929,95119098388615),(930,574473094121388434720839237764),(931,105563250229302),(932,113263389139078),(933,70126220964851420994281604),(934,127008962322567),(935,9445872501803636498580),(936,136904701190297),(937,77380587534779238151618708),(939,454892702778163205),(940,8560329701025522311334),(941,68723168157741),(942,6912720955),(943,9298203974172413337733),(944,262474118187664802384907116550),(945,33539064520742),(947,468430989786751023),(948,743151119899574357),(953,2150098844208105591415719610859524),(958,7305658333200229924999),(964,1117012568181407864),(969,6308732987),(973,8560329705973257527465),(978,15089819494550314680345),(982,32989040254996),(987,1139514621787897910),(991,9298185902040550121492),(992,1121522765952360654),(993,959359089875525766),(995,68726456885296),(996,68723436593188),(997,126455917699124),(998,2474716446369039922653287514423300),(1000,1116972980930379896),(1002,1026937271394050132),(1006,103914922221588),(1011,8117526716329652068373),(1015,972894630453649558),(1019,16980025491),(1021,32040297616812779986280454),(1023,1139548160517644476),(1024,1107989974220185750),(1025,103366241099909),(1026,8389378110),(1027,779213455983067284),(1028,563009333223923780),(1029,68726255427620),(1030,6308913214),(1031,382838957232504857),(1032,382838957366747161),(1033,106115020243097),(1034,30225580658762184805892100),(1035,8781695141205171814550),(1036,8188125246),(1037,1677901841),(1038,67624126308374),(1039,34088551882774),(1040,106115691282594),(1041,307042076661112988413951754284),(1042,66527836299312),(1043,14831591441),(1044,262471398990104467996731170841),(1045,8389509214),(1046,8389509182),(1047,382835107062530056),(1048,67076518060087),(1049,1026940575633997924),(1050,118757524684936),(1051,855768601864618126),(1052,139104798285977),(1053,68915892971940980505870342),(1054,869296994543542434),(1055,30240126828564),(1056,8117490733721517818010),(1057,262470492037476332793191841836),(1058,54432000286740),(1059,12617949331),(1060,136902151168178),(1061,33539064520726),(1062,3911007016939650490390),(1063,846779545021481100),(1064,1153060609606779061),(1065,77380587498732848208527522),(1066,846776246755074181),(1067,6912983102),(1068,1139529467276443796),(1069,103366375415956),(1070,70126110063690805383864486),(1071,1026904286045216792),(1072,9076870068535266394247),(1073,945853788350218387),(1074,945856537129287827),(1075,66498041382293656504058001),(1076,8781695141206178586793),(1077,5132024103121443089840328007811204),(1078,1810464),(1079,855784546259771542),(1080,98409847750676),(1081,1134990675222896664),(1082,59380540940373),(1083,120960776315027),(1084,35737819283488),(1085,745534),(1086,116010759012502),(1087,9335052421375286984858),(1088,9335178530960543432866),(1089,6308741171),(1090,46733808001044),(1091,1126021967399051411),(1092,10939973686),(1093,9187478464933494169732),(1094,6493974569610265034885),(1095,8389361724),(1096,35737819299878),(1097,105007723020320),(1098,869298093920936096),(1099,68725651284021),(1100,32038895664264827462058000),(1101,972894631594459229),(1102,53198639719287136334233736),(1104,8117540287059971874949),(1105,414377898989232148),(1106,91880723694654925561929737),(1107,51681409032214),(1108,136904768807128),(1109,117111143178393),(1110,127008090243207),(1111,55314924080981030422544519),(1112,140750441808034),(1113,68727664902229),(1114,170161456337568177856763592359962047053846),(1115,468430990793498671),(1116,6778675277),(1117,8389378125),(1118,563017030878896181),(1119,32989040255012),(1120,7674638263316085088398),(1121,999919526551429270),(1122,32946955232168386186657838),(1123,55531511914578),(1124,2072795),(1125,68725181546556),(1126,986405427121127564),(1127,15905824860),(1128,9335097462319832735908),(1129,105564391309337),(1130,9297807599672656166937),(1131,8560320698775009263749),(1132,1126004373065261234),(1133,1918569481602930360324),(1134,34088551882790),(1135,118757994471560),(1136,3984965149814021595204),(1137,57181383336006),(1138,103915996954786),(1139,454910297111961625),(1140,3911124121526621863942),(1141,1062977070778040389),(1142,1134986279256334361),(1143,1108007567412609107),(1144,8389492828),(1145,35737819324454),(1146,5111776356745770318781379828433064),(1147,17613589451819682152951149798828949510),(1148,140754200354985),(1149,269902968825057839341090422788),(1150,90713266470932),(1151,562996687028002841),(1152,106115557081250),(1153,1026926273861558336),(1154,1026920778988101686),(1155,6174547993),(1156,140754200363221),(1157,238708374114467845),(1158,60480119611469),(1159,57179772600352),(1160,71335183677961896250147013),(1161,252565460565896254307178815494),(1162,55531511914516),(1163,16712007833),(1164,8389435484),(1165,70126147164337935236415580),(1166,68725181521973),(1167,75318694191124),(1168,140750441922748),(1169,414377898519330836),(1170,6778691654),(1171,6174220305),(1172,67102135280663800927486102),(1173,1026919676791791668),(1174,680090276534157337),(1175,1026920776303419446),(1176,97311141642272),(1177,7047444454062500708488),(1178,125906363785389),(1180,103366375415972),(1181,869299194305052817),(1182,30240126844950),(1183,3651103631021662824328238083391492),(1184,8412526014272146997300),(1185,990895284665188492),(1186,74357129206481519785484296),(1187,382836208453320729),(1188,8389304352),(1190,116004651442196),(1191,68725181521945),(1192,8412580039323250327572),(1193,563000534983155732),(1194,1139516821281816738),(1195,869296994543485073),(1196,990909030104334357),(1197,9224480046622218576019),(1198,103366375415941),(1199,1026940575633998021),(1200,14295687315),(1201,7600851279873414643848),(1202,36890255534833754831213707048405549192),(1203,57180980633668),(1204,136904768807065),(1205,990912327162527892),(1207,91813583446069),(1208,454910295165779973),(1209,14496768148),(1210,68726456901733),(1211,68727664713788),(1212,10939170840),(1213,68727664451629),(1214,5903647236803349250116),(1215,113260906021007),(1216,35738289037337),(1217,6174547985),(1218,7121298999747663904913),(1219,8560320698774472663204),(1220,6912786440),(1221,118761551593620),(1222,116011228913817),(1223,77380587633858430155210914),(1224,9335115471767049961634),(1225,7674633757517434462344),(1226,8188125278),(1227,1121523316177813670),(1228,2150158272886700134584118386360345),(1232,8412580035474758303764),(1235,16040648878),(1236,549493036716564530),(1238,1315079681447600149),(1239,562996686692458516),(1240,8389378133),(1241,67626945273926),(1243,68727664844860),(1244,6979706919),(1245,972865490711134341),(1246,136904701681880),(1247,139100368961689),(1248,5704884256),(1249,87971199090824),(1250,127005875388591),(1251,76472675441738631538278548),(1252,7121289985950399873177),(1253,126458065182804),(1254,77380587377131808972079252),(1255,1121500773102272665),(1256,124807187701924),(1257,869299194304921649),(1258,13221298184),(1259,124806717800596),(1262,6308913231),(1263,1040432131183132807),(1266,1107986125795221654),(1267,8389451838),(1270,8560329703774234132630),(1271,1107986124787925043),(1272,999899734335553686),(1273,9445602261084432236694),(1275,6494006103054195196039),(1276,981897982156111924),(1281,1130533264211607716),(1282,1135032458745126981),(1283,1121500773102297238),(1284,104465886920839),(1285,56826191711672146827321412),(1286,1108000970342842463),(1287,382843355748802580),(1288,17181909205),(1289,981897982156128310),(1290,14647012062339038109700),(1291,1139540462862303411),(1292,60480119677005),(1293,138003206422678),(1295,92369178050625),(1296,1482899),(1297,9150454357554480742416),(1298,2435213424755130548228),(1299,2287643990609495269397),(1301,34088551653395),(1303,12953510069),(1304,6107603012),(1305,6107602976),(1306,4501460462632102674469),(1307,1026918033095172228),(1308,10805051408),(1309,138003206029374),(1310,8117540287063797440645),(1311,136354408792184),(1312,9076843046387410387110),(1313,307042379040186887254869377090),(1315,468429891214639141),(1316,3691388975),(1318,15905701992),(1319,6494033124651959435400),(1321,876648),(1322,563017029805154349),(1324,7248609383),(1325,16912310332),(1326,8389435452),(1328,68916889244808477129744544),(1330,118761148956822),(1331,68725651243067),(1332,136349576364152),(1333,8187682863),(1334,83016819294246),(1335,6308634671),(1337,1135007721545826428),(1338,11252991316006586122306),(1339,122060287819955),(1340,549493036112388155),(1341,68725651284027),(1343,7822068051780827291668),(1344,1139516820879220900),(1345,168797668150216573936684183442075429158916),(1346,77380587498732848476881044),(1347,876638),(1348,6308765755),(1351,120960574849172),(1352,647200),(1354,68723839295520),(1355,25389988159855548839403526),(1356,108312969494662),(1358,76170185763930494244798588),(1359,14966300734),(1360,120960574849205),(1363,118757322907719),(1364,7382483003),(1365,66800826171964430826479758),(1366,1026903737967345764),(1367,262474119257666047147430658054),(1368,50583642480708),(1369,1139547059999326328),(1370,140750441693233),(1371,9150557950242924298360),(1372,117110941868213),(1373,1117012568180719693),(1374,122060287426631),(1375,8412688192243149996164),(1376,57181383270470),(1378,1824016129577287746),(1379,1783483732930953282),(1380,136903963353236),(1381,122609238278208),(1382,14027423943),(1385,549712177088217122676359151752),(1387,122059079737510),(1388,1135007167897313334),(1389,815220260151795797),(1390,8389435477),(1391,106115020128404),(1394,609136625549358428175966994566),(1395,1826848),(1396,8523395679929217761412),(1397,7674638264415596716172),(1398,6493974569610130817159),(1400,57179168251921),(1401,57179906801696),(1402,69520909288624140028280934),(1404,16980287669),(1405,120960574726297),(1406,57181517504580),(1408,463906499438460975),(1410,144296838723706290810476723457673614475268),(1411,13355515972),(1413,88255422209552704338296836),(1414,454914145603756037),(1416,17181909145),(1417,6308438033),(1418,67102983767830900373586054),(1419,8389451870),(1420,92369245626500),(1423,1067410293070250052),(1425,125355600846953),(1426,131404995559591),(1427,1139547611432943809),(1428,756688859836850313),(1429,972878135094747271),(1430,1826908),(1433,382838957635182617),(1434,119860593524904),(1435,126455112474729),(1436,972865490711117959),(1437,118757994471572),(1438,9335178527112722612397),(1439,990912328840544404),(1440,549707644132965457773498335366),(1442,92369245610118),(1443,1062977070912282788),(1444,720660063086321797),(1445,1121526065091354820),(1446,6457112614906776092808),(1447,1108004269884752022),(1448,99517077823622),(1449,959366237707739270),(1451,97315168518245),(1452,136905171460325),(1453,140754200355045),(1455,6308880435),(1456,10810269458237556883522),(1457,468429893161099300),(1458,6715425574331791884309),(1459,55531042127892),(1460,125906229543045),(1462,60480119382033),(1463,8389238816),(1464,52232909922324),(1465,262470492037476332793527459884),(1467,135254628827286),(1468,119311306784792),(1469,990910679573217413),(1470,60477502054422),(1473,549493036112338997),(1476,991299),(1477,8560320691076750287017),(1478,1819512527936544812),(1480,2150158270771006118245676999884844),(1481,972883632652992660),(1483,136903760969752),(1484,9335178527112722751676),(1486,17593863929873),(1487,1108004269683499158),(1488,1116976830227726456),(1489,1139547609218261140),(1491,1153058409308528856),(1492,35738154885152),(1493,972894631594926228),(1494,562985691710398489),(1495,67077122039863),(1496,1108007568621060231),(1497,999917878424838279),(1498,122060287893639),(1501,1108012516826038407),(1504,68726389481527),(1507,16980287641),(1508,9298276011972826202272),(1509,1153060607593439420),(1510,138003609223303),(1513,1040457421158686884),(1514,68727664549933),(1515,35737819299862),(1516,35737819324438),(1517,138554371571901),(1518,1108007568822435975),(1519,136904701575337),(1520,1884227),(1521,136904768684215),(1524,15905652784),(1525,35738154827793),(1526,720660063086247957),(1530,9298226492169678004396),(1532,972861642218995745),(1533,1031424932129874068),(1534,70126147164367078200475797),(1535,84122639843412),(1536,16040706225),(1537,32038674285319895036256262),(1538,1071984270166999206),(1539,1121522215793647785),(1541,71335183677961894102401192),(1542,88859885128368867582066694),(1543,1040457421293019305),(1544,57180846399558),(1545,1139532215585275928),(1547,981897982155882520),(1548,56628540252207),(1549,2028404388097684947838993942331398),(1550,104465886920857),(1551,14905446628856040955950),(1553,122060287697043),(1554,8560320698774942154901),(1556,1108007568218308631),(1557,1044931881915957381),(1558,1153060608667254963),(1560,1067474069577007252),(1562,14966276199),(1564,8191327234217752035463),(1565,8117454704923626340485),(1566,14832083004),(1567,1139548151658061841),(1568,247607957346947703477347958790),(1569,7248609359),(1571,1044962122310951047),(1572,1810526),(1573,15906668685),(1575,414377900465627161),(1577,8781695141208258961583),(1578,1126004373065261239),(1579,35738154827801),(1580,1463728159387648066),(1581,2150187985865752886364204899295238),(1582,15089914069593136472110),(1583,70126147146352128928809124),(1585,126457663250575),(1586,468430992873914404),(1587,9076870068535266394151),(1589,14831591449),(1591,13356277864),(1592,609136323133350497794323972231),(1593,1107986125593821337),(1595,1319612968828518444),(1596,12818817127),(1597,554003234286264358),(1598,57181517627430),(1599,67103352657652185947758630),(1600,37782953658532082238308398),(1602,1139548160517701825),(1603,1472713363241877508),(1604,1040457421158785193),(1605,116561924366485),(1606,68726725238869),(1607,13355507813),(1608,52896740328292604724740232),(1609,99517480640660),(1610,135802303979684),(1612,126457663250599),(1613,90713736257586),(1614,6494042131851214160008),(1618,1035947775090065607),(1619,17614096554156082120614521895129235460),(1622,8188125263),(1623,454910295635566617),(1624,6308880446),(1625,57179772289032),(1627,7382507579),(1628,647230),(1629,68726725271643),(1630,68726724976693),(1631,2535563671855633374902139767603244),(1632,35738289143853),(1633,68723839320109),(1634,3837193012449508696084),(1635,7382827053),(1637,105015642783906),(1639,6979690533),(1640,7121298992049941659803),(1641,864770297587572761),(1642,1139532215585603648),(1644,6308765713),(1645,815235105438089240),(1646,58035376132518366397120576),(1647,1067410293070004260),(1649,15089819494548301324294),(1650,292763115857379348),(1651,8187789359),(1652,4464575972337015734317),(1653,67074571862063),(1654,633901773748872709502720655520),(1655,32038895686787773938122796),(1656,574473093641755076055350427780),(1658,88255274563518880117104644),(1659,7121289977150145626175),(1662,8191142590481790320782),(1664,9445872502353861918882),(1665,67102467358088673363148942),(1668,138554371514557),(1670,815247201072857241),(1671,1130531065322324030),(1672,8560329677933764706449),(1673,9113736533434378395812),(1674,1107986125795016852),(1677,139100905013300),(1679,76170886956420412948971652),(1680,35735805804561),(1682,1022376496021151812),(1684,13745371906055),(1685,3136216737647807332357),(1687,70126147164344535259332741),(1688,33551602609415338357899308),(1689,2535563671855448907461402672087084),(1690,1121531562515169449),(1691,3726688205987186515988),(1692,1117019159613341758),(1693,1040432131183337622),(1697,574473093641755076055350427813),(1698,743140671451734041),(1699,83017490423861),(1700,6912983131),(1702,88255274473445787856699396),(1703,837764099563724943),(1704,837766848812695697),(1705,382841706011369494),(1707,37480611406061045989883941),(1708,990895282853142668),(1709,77380587498735597725696160),(1710,72241841050086835198623894),(1712,126456722956352),(1713,837764099563708551),(1714,274854728576339464525260996652),(1715,136354743648361),(1717,1153060609606770876),(1718,9224371956933029675195),(1719,126454038601752),(1720,127005875339414),(1721,972878135564640392),(1724,5132024103121443089840328007811207),(1725,57180980502576),(1726,7382458423),(1727,1130507972356915350),(1730,1842030526073356337),(1731,124807321936022),(1732,100066832949311),(1734,1153060608063275196),(1736,30225580753349873957486598),(1738,14905446644799228035116),(1739,1139532216055480488),(1740,139102718173331),(1742,70126147164368727669645445),(1743,5192923322692747408753945948192913),(1744,135252212474006),(1745,57179168251909),(1746,1819512527936462880),(1747,8117526762517664243845),(1748,8191286718314249896081),(1749,62568921720526574835605640),(1752,29139205824517),(1753,1139547610426122409),(1757,1010192321428087880139038900290),(1758,32989308690452),(1761,292764215905984532),(1762,8121073772),(1763,1031444175731146949),(1764,68916889267328125742186644),(1765,77380587534779238151520401),(1766,35738289143833),(1768,1121523315305513044),(1772,1153060608667181244),(1773,609136323133400058282623959175),(1775,118780872779648457616302126),(1776,9335169523761758601404),(1777,11953958589106255134790),(1779,15089733919008555704326),(1780,896276805966422054),(1781,7121289985950399873184),(1782,1026926276277772352),(1783,1044961022799651022),(1786,3099161103420054618116),(1788,72241877799447149084442760),(1789,6308716599),(1791,876645),(1792,119311173083302),(1793,1031441424804364421),(1795,972878135967268974),(1803,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2638333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c14082850a69 0x6e43c24487916e 0x274c2e344c18442 0x1e5c68d87cb0a57) (w 0xe0c020878b09aa 0x156c26082210f0a 0x2a43c7849b0f2a 0x17de4c684b08a6b)) (q (w 0x88a29ac53509fd 0x27c4253805708fe 0x6942fc898d0616 0x1a1202bc13f0706) (w 0x15c38f84b10026 0xe0c054849b034a 0x8843c280410bf2 0x4e2608b2d027e))) (q (q (w 0x1e542ad813f0821 0x13dc054878f0936 0xc9a009c5350026 0x1e0c26a837306f2) (w 0x319c3b140a98026 0x32042fa85070ace 0x16a43e589410b66 0x182c31388f1105a)) (q (w 0x21ec376876b0f0e 0x147a110c0130f06 0x17d4283854318de 0x18e223fc5a90f96) (w 0x290c260c64d0b9a 0x1e2c3c3850908fe 0x1a0229ac87b0082 0x231c2c683fd0296)))) (q (q (q (w 0x1e3449589150b16 0x4c3c187870f22 0x13fc2b186ed0f16 0x1a0624d87950082) (w 0x159c3e584c1044d 0x1e0c2b186810a6a 0x1bb43c5876b0026 0x88424d87950082)) (q (w 0xb0c00c44c18b0e 0xfac10189f905f6 0x14d42a185450b36 0x1e342fa85070ace) (w 0x371412d85a90f96 0x8843cb84c10ac6 0x1e2c3b580130f06 0x126c3ca80410dda))) (q (q (w 0x1aa445283fc8443 0x2314312869b078e 0x19242e38dc504ca 0x1bb427f84f909de) (w 0x126c3ca87870f22 0x1e0c1b9837906ee 0x8842b180a90026 0x126c3ca80410f16)) (q (w 0x8862778c808153 0x130624d85630f29 0x24fc2e586731225 0x94c1d9806b1616) (w 0xff402487910f0e 0x1e2c05484c1124a 0x2fb441d42538082 0xdcc65c8aae8d03))))) (q (q (q (q (w 0x6d409686810f0a 0x18c02482530e3e 0x24ac492852907fa 0x1e1c3c8878d0ada) (w 0x1e2c26084cd09a6 0x10400987830152 0x99431246858936 0x20946be8dc506f2)) (q (w 0x1e3c381c7cb044e 0x134c34285090ace 0x2a43c584d50982 0x10400987830ed6) (w 0x1c0a342c49b0f2a 0x1e5400987830a52 0x9942e347038936 0x14242c3862508fe))) (q (q (w 0x4c3c1837906ee 0x166c1f589f88e13 0x37142d4847f0a86 0x17d43cb88c90e12) (w 0x1424381878f0a0e 0x61a23fc49b0f2a 0x5b45e981d30352 0xf142328019083e)) (q (w 0xfd44fc83550c2e 0xf8c1f5821300ca 0x166c2d485430a8a 0x11fc65c85351486) (w 0x17d43a6850706ba 0x1cf428487030f1e 0x1e5c26684d30f0e 0x132c3c584d50982)))) (q (q (q (w 0x1a14020876b0152 0x32e42948aae82db 0x1e543c38791044e 0x74e00987830936) (w 0x94a113c12d0d01 0x6e4113871f0a6e 0xdcc1bb83790f0a 0xff4031804903a6)) (q (w 0x5b43c6892b124a 0x2a426984cd0982 0x1e1c3c880410f16 0x23ba009c0130f06) (w 0x1064928b6707c6 0x23a4054c11d1a51 0x171c132889882db 0xee423c41d38b86))) (q (q (w 0x94e2238c62844f 0x2a7220fc35b0025 0xddc19144478202 0xbda191c6130596) (w 0x345223fc9d117fa 0x13cc419449b8bba 0x2b422744c189ea 0x137c4b540ad80aa)) (q (w 0x16c39b80b88a6b 0x130202dc6eb00a2 0x16c41944c18112 0x6940b4816512ae) (w 0x2240db81a307b6 0x21c41084c10106 0xb6446c405b8eaa 0x97448086eb0c32)))))) (q (q (q (q (q (w 0x26404b80951066 0x21c3aa882100b6 0x236202dc0830112 0x186444382d90302) (w 0x254419825d0dd6 0x21c3aa8099012e 0x60626080830112 0x68c0d281651559)) (q (w 0x130404181b70302 0x10ec09e80608303 0xa6c14a80ad0172 0x1d54665825d0716) (w 0x95409e8422815b 0x2b63aa8ccb015a 0x20cc0b4813d033d 0x130404481b7015a))) (q (q (w 0x16e043818100b6 0x1bac0b28137033d 0x130404181b700b6 0x37c0bf84c880b7) (w 0x1bac234832d0652 0x2540ca883304ba 0x16c0cd8099012e 0x22404184c10302)) (q (w 0x210a02dc755010e 0x339c42140ad8d86 0x5fe402864d0872 0x2dca0c0c3851201) (w 0xf6a0cdc80d13ba 0xa564ab82bd1042 0x27a05ac0830169 0x26cc4ca4329822e)))) (q (q (q (w 0xe2e0988116865b 0xd6c329860704e9 0x3fc04f4275964e 0x26ba234c11107b7) (w 0xa6c11244c181da 0x201445d8b72844b 0x1d9c14845378eb6 0xde414485b7040e)) (q (w 0x186623e8a148c0f 0x299a148ca490521 0xa1c6ab46818676 0x1a1617f82fd1096) (w 0x112e0d0844b0339 0x5060a08139013d 0xc2a375c0ed1245 0x210a381c05300a2))) (q (q (w 0x2ae40094709997a 0xe7c13482e88e3f 0x151c39a47378686 0x1d5632b8b5a8e7b) (w 0x141c33c8bf50a41 0x21c42f647658aca 0x1d923b3c0130c56 0x9e413d41f983f2)) (q (w 0x26f213cc8070a42 0xb6c00c427b8952 0x269c509825505b7 0x340058ae507d6) (w 0x302a3b2c50710d6 0x10042cd85bf0496 0x11ea3b2c5070eca 0x1dae265863511d6))))) (q (q (q (q (w 0x7bc37b84670ecd 0x2d945a5867903b6 0x2d6c3b28c470f3a 0x17bc4de8247095a) (w 0x1d9e13d85650a0e 0xcc11c816700c9 0x14741ef8c8b0316 0x10dc1ae859b0c6e)) (q (w 0x37bc0db80b68a3b 0x16ec14c82a50752 0x10dc28e89910426 0xd74623876b0ece) (w 0x17bc5b28b5b0eca 0x159428382470e82 0x26f413d84ad0f3a 0x141c38c876c8a3b))) (q (q (w 0x15942f786010a3a 0x18de02e81a48a3b 0x2d923b2c5650e95 0xf1426a847b095a) (w 0x26f43af87a90eca 0x1594283851d0f3a 0x1d944678b4a8ecb 0x14743d4879d09aa)) (q (w 0x329a28ec9bd0952 0x14743b6476581d2 0xb8c0718c408a3b 0x1dae1c687548ecf) (w 0x85c6038759181d 0x2c943ac47838aca 0xbb42478d708eb3 0x14840fa848f8c56)))) (q (q (q (w 0x26f406d8b5b1532 0x1e0c007886b001a 0x7d628385650ed6 0x7d45a5859d091d) (w 0x18342008449060a 0x26f45ad87590a92 0x159428382470bde 0x7d628e87830ed6)) (q (w 0x18d44ad8d9d013d 0x16fc1258c0b0c56 0x242406d845f0762 0x159400787830952) (w 0x91c0fa85ef0a0e 0x14743b585650a0e 0x14743c1876e81b7 0x112418240db81b6))) (q (q (w 0x21243ac85490c1a 0x91c06d89bd0f06 0x14742b285070bde 0x17a424b879a81b7) (w 0x85c2f7830d0616 0x2b5a0fac56917c6 0x269c15b8449042e 0xfea0fac1f50546)) (q (w 0x125c5f1448f8abe 0x7d443488170ad2 0x1e720fac569042e 0x27a28ec4a915ba) (w 0x9323accda704e2 0x14743cf424d8b12 0x14760fa87a901b6 0x1fdc1b388030975))))))) (q (q (q (q (q (q (w 0x1e0e5628da48977 0x6bc1e6847b09a6 0x2d943c2c1af09fa 0x1e643d187250026) (w 0x36c3cf87211b66 0x14043b489d08f0f 0x12ee1b384bb188e 0x12b4254879d0f0e)) (q (w 0x14746d987990abe 0x7d406d879f0ad2 0x22b437b41f597be 0x1da60fa876c8a3b) (w 0x277a3c3c3410d49 0x2574423809f0276 0xb3c00a89c511ca 0xca60a083288f17))) (q (q (w 0x50419482d70db9 0xca62738ac88283 0x1ddc3ba87710f09 0x1e3656e87748dbb) (w 0x7423c7cadd0eed 0x132c27c84ed027e 0x117c197814116f6 0x1e043c787750952)) (q (w 0x365c09f8b9e8f1f 0x117c197814116f6 0x33b23c8c5ef0952 0x1dbc32983830372) (w 0x1e2c00980ed0dba 0x1dd409f8d710496 0x1b762f7878f0f22 0xc2c2f5808b0945)))) (q (q (q (w 0x4cc25685ef139e 0x5040c789ba8117 0x26ea0a0c133015e 0x119c097809f036a) (w 0x29404581410bd6 0x1b7438e8133095a 0x5bc3b481f501b6 0x36e56e872a8117)) (q (w 0x2dea097c8e50319 0x44c68a41418b0a 0x1b764b086e883eb 0xb6a261c4c30305) (w 0x10046bc42db801a 0x141c4d385bf15ca 0x1e2e48f823a8ed3 0x322438c80330e4d))) (q (q (w 0x141c2f786010e96 0x40417a47198aca 0x1c41e0472785a6 0x8d2192c159064a) (w 0x30a1e0c2130566 0x120a3a5c3eb09ea 0x2b7a3c7c45f0952 0x350a3c8c0130226)) (q (w 0x92c1098d11056a 0xabe1578bea8f2b 0xca46cc8111013d 0x2f7a3cdc8ad0f2f) (w 0x25ec38447cb972e 0x16062af85808e13 0xb94004c04b0011 0xb141b98bd911e6))))) (q (q (q (q (w 0x34c2406c1db100f 0x1c6406d4817867a 0x1f2c2b4891708d6 0x1cd42af84ba904b) (w 0x245c38c872b104a 0x12ee3e5846b0ad2 0xd541b4829919e1 0x140428885870c82)) (q (w 0x86462384550bc2 0x14242b4800b07e2 0xa643ca83a88e33 0x11523cac2130ad2) (w 0x84c2b48795160e 0x132c2f0864106aa 0x2c1c2a447958b0e 0x942412c3550426))) (q (q (w 0x90441286410c12 0x157c1e684cb071a 0x161c3ca82470b52 0x142404585690bde) (w 0x1cd41e6855f0e32 0x12ec3e584cb09aa 0x91a38cc38d0482 0x157c2e185a91a4a)) (q (w 0x1f2c2b483cd0e32 0x1e564648c168e33 0x232460b8c9b11a1 0x90419a83550b76) (w 0x1902412c507071a 0x1e541b9859b1a1e 0xb1441285bf0426 0xfac4b789968f2b)))) (q (q (q (w 0x1c643958b590f2a 0x1f2c2b484d50e6a 0x132c04584bb0026 0xbf400482fa8e33) (w 0x2d1c3954009858a 0x76c31485870b12 0x22c19f82c505c2 0x12ec00987190ad2)) (q (w 0x185c16c82ec8c53 0x22c40688d085b3 0x1f2c25d80130ad2 0x1e5631487350a0e) (w 0x22c009880d0f95 0x209600683de901b 0x19412e8df90a89 0x9544b78a409067))) (q (q (w 0x209437d80331066 0xd743ca880d0cf2 0x15a42f785070e9a 0x1f2c1c6824108d6) (w 0x1cd404584bb0026 0x80c4f640338c52 0x13b45ec88f30232 0x1cac49283e309f2)) (q (w 0x12ec00987cb0066 0xce2b487190116 0x269c600854110b9 0xce3a880328977) (w 0x1cd43e589bd01b5 0x18a601987231b66 0x36cc39a80db0f95 0x69238cc0330e46)))))) (q (q (q (q (q (w 0x150415283a9037e 0x300415b84970922 0x347c200860d0b7e 0x141c3a68b590ebe) (w 0x11ac2b485ef0e32 0xcc3918db30f96 0x12ec30640338c52 0xce3a880328753)) (q (w 0x1c7225dc131013d 0x16fc21645418066 0x12ee25d8ae88c53 0xef238cc33514b9) (w 0x1e3c5bd80fb0716 0x2ba23a8c45f1592 0x1dba25dc4bb024e 0x1eb400947958066))) (q (q (w 0x56c19a80e106b2 0x22c0de812d074e 0x2a7c25d47cb895a 0x540de812d1376) (w 0x27a25dc4ad06d6 0x2d5c3e5480d81f6 0x12ee4b4854f0976 0x1f2e1f5812d14c9)) (q (w 0x1dda412ca0b0025 0x12b44de80330976 0x1e54019842f0f02 0x17bc2dd8768885f) (w 0x12ee2b2808b05f2 0x1c720fcc24b03f1 0x1a0a217c033085e 0xcc3bb446188c2)))) (q (q (q (w 0x1da63b5842e8d07 0x1da23b5c9870cf1 0x1da601987770c3a 0x1dc45088270e01) (w 0x56c59c81230dd2 0x1dd40da84af02c2 0x1da4217803315ba 0x41c3ba40778a82)) (q (w 0x1504019807715ba 0x195c58840778ed2 0x159448b85408247 0xcc3c041618d06) (w 0xf343ba407780ee 0x13f425a86ce895f 0x157c25783fc8a83 0x56403181610066))) (q (q (w 0x257a341c12d036a 0x1d445d184dd0f96 0xe3412086831316 0x1dc0b08509085e) (w 0x45c22b847880ef 0x3dc08186e90262 0x5840198775095e 0x27a08bc07701c2)) (q (w 0x117c08580fb0716 0x1c742568077022e 0x5940d340338066 0x16fc15280b680ef) (w 0x2f7c37440fb9802 0x45417583088217 0x42e231810b147a 0x44c55f85eb03f9))))) (q (q (q (q (w 0x1594085800b17be 0x1152085c5ef0c0a 0x42c009411587e2 0x4600b80108217) (w 0x1e044de89190eed 0x5e2658bdf04ea 0x4208bc657174d 0x139408b854b0e96)) (q (w 0x42c00b84e709be 0x2b743c040178026 0x2f7c3ba87770217 0xb020b0c565022f) (w 0x18c43218641021e 0x19442e184ed0b0e 0x20a20fec3670a9e 0x1dd46c481fd0b62))) (q (q (w 0x1c94265877b0ede 0xbe45ef8033002a 0x5c46981610116 0x586019801317be) (w 0x10b2008c01b0021 0xbb4114861b04aa 0x27c68f82d3080a 0x22c17c88f50a0e)) (q (w 0x584454401b8bde 0x2b1c65886d282c3 0x26f413a811683fb 0x5e00b801302c2) (w 0x45e2b285070ed5 0x4a0b0ca0d0c9d 0x2be4009422991ca 0x14845ed82f684eb)))) (q (q (q (w 0x6c0fb8c25022e 0x17bc47a848d07e2 0x141c00b808b05f2 0x4c5ad86530aca) (w 0x1804329810a8037 0xd943c0410b8bde 0x22c41d58add1042 0x42c2fe83590372)) (q (w 0x12a400d87750eee 0x6e0098015002e 0x20841d388d91079 0x17a41ab810b8372) (w 0x200c04f8c470bc2 0x15a400a8359108e 0x1dbc00dc01b0026 0x1c9441484fe85d7))) (q (q (w 0x1dd41b98cb9035e 0x1dbc04580330ef6 0x6c0098af905db 0x12a44a487748613) (w 0xc2417581af0f02 0x452175c033002e 0x15a412383c30432 0xc2610c878a822b)) (q (w 0x195a1abcc4706a1 0x4c17b838b86ce 0xfc43fb809e8787 0xa6461585490cae) (w 0x10161ab8c930426 0x1bc21c5c38b05e1 0x24c4184442f827a 0xe2c070835106e6)))))))) (q (q (q (q (q (q (q (w 0x6c04584050bd2 0x15a42f780130c02 0xc2601981af05d6 0x4c08780fd0229) (w 0x91c2f4838b022b 0x180400d830908c7 0xbac2b485ef0026 0xbc42f48c468613)) (q (w 0x202c3dd836719ba 0x4c30083c303b6 0x1ebc17585690bde 0xf0e00d80170952) (w 0x5f4565844d0345 0x19042748cd502ee 0x161c2c487bb06ce 0x4542f085010a22))) (q (q (w 0x1ebc48183c306ae 0xc243d884a90abe 0x15a4009801b002e 0x10145ac411585d6) (w 0x4c300801b0a0e 0x45417585690bde 0xd44224842e822b 0x1784151838b0b7e)) (q (w 0x118c20285e70bd2 0x4c2f785690c02 0x6c17681150036 0x320200bc0170952) (w 0xb6c435401b8b62 0x141c4888b4a822b 0x18d45ad41778aca 0x124403b809e82fb)))) (q (q (q (w 0x13a40084077892e 0x34bc03b42a389c2 0x300415b860d054a 0x1d34032825d180a) (w 0x159428385ef06ba 0x4540084065802a 0x302c125862880ef 0x17bc03280770b36)) (q (w 0x5c16e808b05f2 0x1962b285070952 0x22c17c85ef0c51 0x1de12a85650a0e) (w 0x183424882a30991 0x141c2f784650662 0x45603286170aca 0x7bc1de846705b1))) (q (q (w 0x442cd81171696 0x19403b874d022a 0x59c0c54065802a 0x5414f825d06aa) (w 0x309420081770b3a 0x27c0f78679086e 0x12ec4cb874d08ce 0x141c2f783eb0a86)) (q (w 0x5c16e84a90aca 0x10040bb817d00ca 0x129a03bc0650952 0x112403b811594da) (w 0xfac4cb85430406 0x17bc283856500ca 0x1960458017058a 0xe5c34983371bbd))))) (q (q (q (q (w 0x26e45ec811d041a 0x1ebc0d7837311e6 0xcc00b85291b66 0x1f5c2af87db0116) (w 0x12a43ba84a900ca 0x19841a7890a80ef 0x18640fe4117823a 0x133426987250626)) (q (w 0x170a0bbc0ed122a 0x1b4c34f85b10b1a 0x5f450a831282fb 0x5dc1bb83791b62) (w 0x1c9448a84d3099a 0x32ba0bbc55f01da 0x5f61bb83791aae 0x5f417e814907f9))) (q (q (w 0x3b42af82e502ee 0x1ec44818177858a 0x16e4328417d8f6a 0x7f656386d30d3e) (w 0x36c42698a151bfe 0x21ec1898725122a 0xdcc171833d066e 0x95616281af01da)) (q (w 0x6bc392811703f9 0xe3a08bc11b06e6 0x9543f2811709a6 0xc4c43d8337067a) (w 0xb140d7837305c6 0x5da08bc17d01da 0xe343bd8777095e 0x45c6d9817d822e)))) (q (q (q (w 0x1874254806500ee 0x1960458033002e 0x1de3928a1517b1 0x1e6a08bc0651ba1) (w 0x45e08b806508be 0x95626e84e30021 0x290214fc0651379 0x14a410187fb04fe)) (q (w 0x5c5ef817c85b3 0x11ac032861d0116 0x19614f8033022e 0x50208bc2a50339) (w 0x50622f84a90e96 0x2afc07f88ad0de9 0x50422f84a900ca 0x16fc5ef81f882fb))) (q (q (w 0x141c2b28b590762 0x12a422f814102fa 0x5f6032801705ba 0x134c19b833d03f9) (w 0x1dc48a880f10f6 0x36c4076872506e6 0x1e0203bc2c5035e 0x1faa0fcc06517be)) (q (w 0x5c03287f900ee 0x1943dd808b0066 0x1dc1c6817680ef 0x1fe404587eb140a) (w 0x5c01980650fc2 0xadc08b407782fa 0x59409b84010b7e 0x1d343af86f51a3e)))))) (q (q (q (q (q (w 0x6e42b2850700ca 0xadc19981a0822f 0xfac24684970922 0x6e408b850711ea) (w 0xb7404582f90bde 0x7e42b28065002e 0x45e03b8b5902fa 0x47419b82d911e5)) (q (w 0x17bc6e18313101e 0x5c076808b058a 0x1fe43f08033035e 0x19408b87bb0a0e) (w 0x1de03b856502fa 0x246a08bc0650ea9 0x207a0bbc60b11fa 0x25420becb73142a))) (q (q (w 0x3b426a88ff022e 0x45e03b80170066 0x2afc07f88ad0ddd 0x26f4254814108be) (w 0x3fe08b87af0952 0xca08bc3730115 0x3fc08b8017175a 0x22b41ed40ff80ee)) (q (w 0x50422f84a9157e 0x384373411784f6 0x7e63c687768283 0x7f65ef811700ee) (w 0x9ee66881b90345 0x4641b58cd1034d 0x152410182ff11ba 0xfac224844d0b76)))) (q (q (q (w 0x5416282dd0752 0xbf41b5827a834f 0x11342dd89ed0232 0x9ee00a82c50892) (w 0x92c14fcd430781 0x14f413d85bf1802 0x22c2f781a70a76 0x69e2b4801705ba)) (q (w 0x92c10982b3053d 0x10c424787d684f7 0x1fc15f823503b6 0xb740a1874500c6) (w 0xe945a0407f858a 0x1fc61582bf0742 0xf8c24b849107e2 0x1fe16e827b08aa))) (q (q (w 0xbc2d1842b1861 0x79c046823d04fa 0xdac09b8160811b 0xae404683a7013e) (w 0x86448081b90216 0x54305807f0a7e 0x17a42f082dd04f6 0x13d408a407f8bce)) (q (w 0x115410185e7058a 0x69c123807f07d6 0x5c2b481fd0bde 0x45c01980770116) (w 0x1dc0fc88f900ca 0x1b451c407f822e 0xe9c1c681a902a6 0x3b426a8176811b))))) (q (q (q (q (w 0x5c03b808b058a 0x1fc2b285070066 0x3ec2488b14802f 0x4dc0b28def0c1a) (w 0x347c200821f0372 0x1d345ef875f013e 0x1942f780170eea 0x2d642b28507022e)) (q (w 0x2ea200bc0ff00fe 0x1960d78033867e 0x128203bc37919cd 0x1bba03fc467026e) (w 0x144a045c137027a 0xd2207dc58d03ba 0x2f6415582ad1096 0x1db46c4839b072e))) (q (q (w 0x4643bd81af027e 0x3fe3c086530ede 0x3fc085c12d0e39 0x45605583fa81ff) (w 0x45e23284f31ad9 0x5863bc83ef14b1 0x1c020bbc3590025 0x2dec37441a795e2)) (q (w 0x6e444a822283f3 0x130406c805f066a 0x4fc00985eb0616 0x2dcc3b68a2f098e) (w 0x13c427789e706d6 0x16442c78b1709da 0x12b43ba871d14b2 0x1dec3b885590952)))) (q (q (q (w 0x171a0fec0170ef2 0xd84490421f94d6 0x19341b587810ca6 0x88e00b87790b56) (w 0x161c0b0424783fa 0x5c329835b0c7a 0x9ec627801284f7 0x1e0412386090b9a)) (q (w 0x1c74254877503fa 0x29343214247895a 0x16ac12384cb06c2 0x15640fe87810ca6) (w 0x378a0fec0170ef2 0x33d2123c5890b1e 0x2b1458b427b8d1e 0x1a8c459858f053f))) (q (q (w 0x1dec3b8860b1832 0xcec1a180170ef2 0x58c62a42d98982 0x1db42f98383130a) (w 0x1ce4260833505b2 0x23620b1c701002e 0xb661ac82d106fe 0x1ce41ac8c791309)) (q (w 0xb6e00980170ef2 0x2d4404a813d04ad 0xb441bf82f1074e 0x58c009835905b6) (w 0x6a439c81ad0e02 0x7f409689ba82c7 0x253425142db8352 0x15407084d50be2))))))) (q (q (q (q (q (q (w 0x6a40ad80f7013e 0x7f416d8b19106a 0x58e4a481630e3a 0x68e0d182951555) (w 0x6b438e812d0fdd 0x7f60b1877503fa 0xb6e00b8c790ef1 0x26405384f50345)) (q (w 0x137c0fe8b350e02 0x1dd430e873909ca 0x68e16d81a902c6 0x1ce40fecc3501e9) (w 0xb6e30580170ef2 0x21b40b187750346 0x58e0b1877505b6 0x161c31e86090445))) (q (q (w 0x194c00b816106c2 0x290a0b0c1630f02 0x58e37684f909de 0x5120d1c12d1725) (w 0x204400941458222 0xe9a111c33506b2 0x1de216dc1b9010a 0x34dc21842eb93ce)) (q (w 0xbb607685d30ba2 0x11c43ba8c490911 0xc260708457078a 0x1dc427c84b70d9d) (w 0x11bc27c43318ef6 0xc24288858b0662 0x175c540801305c6 0x193c52e831f0f02)))) (q (q (q (w 0x76c2d886130f26 0x1e4c163876d05c2 0x13e426688c516e6 0x193c32585b30b62) (w 0x162c2ae877b0ee2 0xc260b0877f0b1a 0x184c308864707a1 0x59404786e8863f)) (q (w 0x10cc33380430e92 0x171c53788430d46 0x39c0c68187063e 0xb8c28781df01c2) (w 0x162c3bd877105c2 0x184c30885cf0b1a 0x132c3c0830906c2 0x157427e81a909f2))) (q (q (w 0x171a0efc1610efe 0x92418fc5b314de 0x16341c6877b03be 0x1dfc2ae83090c26) (w 0x21843bc41df82c2 0x17642f085a90b56 0xd843ac87ff045a 0x132c0d48b130e02)) (q (w 0x2f1c38e430989f2 0x1dd42b984fd0612 0x161c0b0850903be 0x9620efc5890f02) (w 0x158c27686cf0082 0x2a84172801284b3 0xfd46f183c50a1a 0x1dd422f80d907c6))))) (q (q (q (q (w 0x96430584d50bae 0x13b42b184ff0996 0x1b0456284ef09e2 0xd3c06480cb0232) (w 0x1ac50a876d0bf2 0x1dc43bd8ac702a6 0x23dc0094259829a 0x213457c8a49023a)) (q (w 0x362443c8a2b0daa 0x6bc3bd87710eda 0xb404043318ede 0x154118402d8172) (w 0x94c04388c10162 0x94c118802c8103 0xaa40d2805d005b 0x50c08a85c704a6))) (q (q (w 0xdac19681b909da 0xf8c29785cb0c9a 0x1ba202ec7790b56 0x6340c480d10076) (w 0x2cd42cd80890a4a 0x13543c088c906c2 0x3460df84f90996 0x338c23b84f704b1)) (q (w 0x13bc27883ff0772 0x19c3bb850701a2 0x24941e283c7079e 0x1dec08a83f507f6) (w 0xfc40b0877f0ee2 0x3461f1805d07d6 0x23c41238c5909f1 0xf8c3bd8771077e)))) (q (q (q (w 0xd843ac433381a2 0xfc46cb8357837e 0x454199878107d6 0x3443ba83e300ba) (w 0x1e041f883568667 0x1dd41f1805d022a 0x17619984cb01a2 0xf8c08a87390885)) (q (w 0x17602e861d02c2 0xcce6d382710dd1 0x1dca1abc5931719 0x2a8400982ad12b2) (w 0xfec1e2806b00ce 0xe746e6828307ea 0x1dc40db8333066a 0x132c08a81af0ef6))) (q (q (w 0xfc402e876f07c6 0x33c374428388be 0x3782199c8c91442 0x141c00b85250fba) (w 0x2bcc11343598b36 0x1ac0338359078a 0xccc00980ed02a6 0x1e044648507166a)) (q (w 0x1dd447184d50eee 0x1dec1f583f10506 0xf8c60884cb035e 0x3722113c05d0ede) (w 0x2a3c06983d9119a 0xa0e0db85850106 0x1743b78227120d 0x125c4f88330844f)))))) (q (q (q (q (q (w 0x139c0db88590ce2 0xcce02e873908be 0x28540648c0d1a99 0x1a7c33386890d26) (w 0xcdc60f86650d36 0x114243806b00ce 0x3840a9814d19ca 0x1dc457c83330026)) (q (w 0x89c3bc81af0ef6 0xf8c02e876f022a 0x270412c40c98f02 0x13b40648775035e) (w 0x2b1a199c05d0ede 0xccc07580e50cc2 0x3243ba81af1382 0x1dec02e876f09da))) (q (q (w 0x14040ba43338ee2 0xfe429981d9078a 0x19c21a802d0eda 0x1ddc19980430b4a) (w 0x6dc064877511c6 0x1de40d781430e72 0x1743b78115044e 0x6bc27e84ed07c6)) (q (w 0x4a016c05d0ede 0x694550836b175a 0xf1424581b7092e 0x132c26a83f50eea) (w 0x45412980e1120e 0x1743b78227005a 0x962016c4ed07c6 0x6bc01683e31822)))) (q (q (q (w 0x1dbc483805d0ede 0x1dbc0d784fd00ba 0x44c009402d80ba 0x12b44a7871c8193) (w 0x4563ba81610ede 0x1e040b0894f0edd 0x58409141758eea 0x127c02f84988247)) (q (w 0x2be09980af0732 0x5d60ba81230e39 0x12a422f81071755 0x2b9c3e0422782ea) (w 0x5843b781af002e 0x5d4113871d0802 0x4160828012844f 0x2cd2199c33f12a5))) (q (q (w 0x4c41accb9f09e6 0x1dd422f87c31762 0x1354199810486b7 0x1e042f884ad06b6) (w 0x38411381610ede 0xd6e09e8b508667 0x13d424f83ed16a1 0x4c1ad8b77166a)) (q (w 0x1c74113878111fe 0x17c40b0876f0666 0x17c41ac81d086b7 0xcc00941d188be) (w 0x4f409f8b530eda 0x5843b781af03a2 0xd6c3ba82270e3a 0x4a019c7810666))))) (q (q (q (q (w 0x12a408a41d1940e 0x1cc2019c7810066 0x4b425686d7064a 0x6c40d787010e3a) (w 0x1dbc00b87390352 0x234a08ac5f102c2 0x2cd2113c71d02c2 0xcce25f832589ea)) (q (w 0x2b242658123044d 0x4a019c03302ea 0x133c27d412385a6 0x44e089812e82eb) (w 0x1d9a097c5b3043d 0x25ec19d82c714ba 0x35ec1cd421f8c16 0x23040ca8866844f))) (q (q (w 0x2e2a0cac821057a 0x1b0c1fe42bd8ace 0x7960f2801285a7 0x4a1acc8130025) (w 0xbcc00942ef85de 0x7c60f8801285e7 0x4a1adc8010025 0x43400942f185e2)) (q (w 0xbd617a8012821b 0x4a17bc2f70025 0x3f4009410f821e 0x3e607c801281fb) (w 0x4a080c1010025 0x7ac00941098212 0xb3e167801283d7 0x4a168c2d10025)))) (q (q (q (w 0x7cc00941ed83da 0x7de0fb801283e7 0x8020ffc2dd03fd 0xd9c009420185ba) (w 0xd9e428801286bb 0x4a1bfc9390025 0xb7406e438b9a2a 0xb76455801281bb)) (q (w 0x4a1b2c3650025 0x279400941fb83f6 0xe964e880128733 0x4a1d4c9d70025) (w 0x273400943bd9442 0xf065508012877f 0x4a1e1ca610025 0x152c00943d190b6))) (q (q (w 0xfe6542801287b7 0x4a200caf50025 0x24d4009440596a2 0x10be5b480128857) (w 0x4a21acbfb0025 0x1cfc009444395f6 0x115664a8012889b 0x4a231cadb0025)) (q (w 0xe8c00943af875e 0x11c666d80128747 0x4a243cc890025 0x3434009427784ee) (w 0x123668980128917 0x4a247c9bf0025 0x20e40094499908e 0x13063fb80128977))))))))) (q (q (q (q (q (q (q (q (w 0x4a01bc0370025 0x33c00942c18582 0xd461a88012819f 0x4a1b6c36d0025) (w 0xd8c00944dd9c06 0x3e007801286c7 0x4a271c5470025 0x215400944fb8df2)) (q (w 0x14be39e80128a27 0x4a0fac1f50025 0x11fc009449b8936 0x14ce393801288ff) (w 0x4a223c4470025 0xb64009453b8b02 0x44e089801285b3 0x1d5a009c2bd0025))) (q (q (w 0x10c215ec3d3110a 0x9401184790baa 0x1f7c00b87d8804b 0x14f64f9860e87a7) (w 0x14fe0778d2b05d1 0x151e26f84e50021 0x210c03583cb07f9 0x15645158d7d160a)) (q (w 0x194427784f1058a 0x2c042e382ad0b56 0xf2e1b985ab0ab2 0x323469985951085) (w 0xea4291454b8b12 0x159619c87868abb 0x15a63f989190fc5 0x16063cf87110f51)))) (q (q (q (w 0x16162b187db0c45 0x164e29489cb1059 0xc3a2c2c3730b0a 0x20ba2cac25d05aa) (w 0x177c17945a38232 0x1c545118a4e8b73 0x3dc20145d3849e 0xcf43fd44038206)) (q (w 0x13f22f7cd911836 0x2a444214605958a 0x13e409782208c1f 0x223c19d88f10dda) (w 0x2452110c60b0ac6 0x2dcc4f3461981c2 0xa2c14788dc8c37 0x18a61dc88e68517))) (q (q (w 0x5f231ec8ed0e69 0x13c456384f708fa 0x2f6c17b417d8e4a 0x191e0d78ae688fb) (w 0x19aa1abc357072d 0x7cc17a46798092 0x99454a860e8d07 0x33ac1ce84d7099e)) (q (w 0xcfc44788bd035e 0x21c36d460f8c16 0x6940c6805904a6 0x6e4253892901c2) (w 0x17e409f84ed04b2 0x2dcc147876d1056 0x132c3b8877b06d6 0x9fc48084cf09ae))))) (q (q (q (q (w 0x1a940bf80598e72 0x182c54884d707fe 0x5fe3bd84cf0ee2 0x19ac06980430db9) (w 0x38407480e30eee 0x1d6c39b85970eda 0x135c26783ff02fe 0x117c1cf86270996)) (q (w 0x1dec3b8860f0ede 0x1720bfc60b1522 0xb7c06c86b30ac2 0x96406285b70eda) (w 0x201432684ed02fa 0x2a443b8877b00b2 0x210c27f83430c16 0x117c23587710ef6))) (q (q (w 0x5d202cc3431522 0x2dbc02c417589de 0x183c3b7817f02ea 0x88202cc77b0ee2) (w 0x19320bec77109ae 0x310c421417f8516 0x4bc267862104b3 0x182c3b8877b0442)) (q (w 0x5f60be85630686 0x6a16fc4f30649 0x13dc4158805051e 0x5f41cf8627099e) (w 0x1663b8860b00b2 0x158c0bec7e709f9 0xa3e19d82c705c6 0x314346861f03c5)))) (q (q (q (w 0x3a414784f1158e 0x189c17184cb09ae 0xcec11782c70f92 0x1dc43bd80590486) (w 0x226a02cc60b08d6 0x1c74255810708be 0x1663b8822100b2 0x3162fc813303e9)) (q (w 0x13b461c83bd1531 0x223c19a82f51062 0x2e7c0da85df0c16 0x2cd4062876d025a) (w 0x2eac37f82dd08c2 0x16422f810d0956 0x12ac08681a30ede 0x17d461440c580b2))) (q (q (w 0x158c17588b500ba 0x103c43d880509da 0x23c431386ed04d6 0xe3422f87710ef6) (w 0x1c7438f876d0c16 0x208202ec059018a 0x129c0d285df0d06 0xb7c09e83ed013a)) (q (w 0xe42148dc70dd2 0x132c0c683c1006e 0x6e41de853500ba 0x117c39c80c902ee) (w 0x9fc2b2403780b2 0x59c139835704ba 0x61c0c683ff0da2 0x13fc0ba84cb09ae)))))) (q (q (q (q (q (w 0x6bc3b887390ef6 0x1dbc062871d05ee 0x10cc02c80c9006e 0x133c3684039966a) (w 0xcd4447835709ae 0x1dec59a84330072 0xdc3b781af0ee2 0x69a01cc0c50e3a)) (q (w 0xe7404d82a9016e 0x2c8c3748113066a 0xf64214841d0786 0x13941e083c507ae) (w 0x6bc22f87390072 0x31438e80370ede 0x2bc201cc059077a 0x21b41e083c50ac6))) (q (q (w 0x16401c81b70e02 0x1c7401b876f035e 0xf8c2224037818a 0x2bc41fb854f166e) (w 0xcaa01cc7010156 0x6dc14186e9027a 0x167c1e285e10072 0x137c2798169167e)) (q (w 0x1c741de80370816 0xde02c80c9018a 0x139c1b081c51b4d 0xb7c06c83308073) (w 0xb457887010072 0x122459183c507b2 0x139c22f811101a6 0xdc3c08bc70e3a)))) (q (q (q (w 0xb457380d88073 0x1c740d7845f0ac6 0x16601b8781178e 0x1e045e383310e39) (w 0x1661c68059006e 0x17601b82750f01 0xe142ec859d1101 0x117c0d284a71042)) (q (w 0x22405940c58372 0x1ce404a80c505be 0x158c016836109ce 0xdc3c08bc70e3a) (w 0x18b2059c13d0372 0x2e744858cb309de 0x2ac0d68b13124e 0x158c3b8877b0e02))) (q (q (w 0x1de42c38a588157 0x20842fa808704fa 0x95c0dc81a5094e 0x108405b40c58e72) (w 0xb7c27e80890612 0x7fc2b980c509da 0x2ac04a80b304ae 0x9c43748043027a)) (q (w 0x1ce42b1802d0372 0x1c74273845f0bf6 0x1dbc1b08039178e 0x17402c80370f02) (w 0x4dc6cb81f8806f 0x30c25184f5027a 0x1dfc2f884a908be 0x154c3bc4039806e))))) (q (q (q (q (w 0x120c6e38777002e 0x117c27984f51b2e 0x1dfc01c83e30952 0x3fc5084039806e) (w 0x12a422f80390942 0x187401b877f0be2 0xde01b877f0066 0x296201cc6d11b49)) (q (w 0x161c64240598aae 0x1dfc4ca860900b2 0x33a4167405982c2 0xdcc027857f1806) (w 0xa1c2e7836b1b12 0x2654328832d0406 0x1dec2ab8c7d1512 0x12b450f405d8b56))) (q (q (w 0x172c02e877f0a62 0x362409f836b132a 0x36f202ec5ab0ca2 0x1743b740ab866e) (w 0xfbc58b878100b2 0xdd438940598a52 0x2ce268839e80bb 0x2de041810f0319)) (q (w 0x4f416f8a1b1731 0xef405b86e90c62 0x64c50d40c38e72 0x166c04486410312) (w 0x197416d40c585be 0x4fc041876d0227 0x31424f86310232 0x13543c083610186)))) (q (q (q (w 0x6bc27c87010ede 0x13f4589802d0352 0x1dfc39c803d0962 0x1dd402c8779002e) (w 0x1dd2062c71d006e 0x1aca0bac0371362 0x190411686090b62 0x98c13088be8327)) (q (w 0x17242d8828b1086 0xd840c985870b86 0x37ec31c84f9099a 0xdc3ba87710ef6) (w 0x2fc6e14193858a 0xdcc02585ef0ff6 0x229c448805d1512 0x14243b8877b058a))) (q (q (w 0x99c50741a780b2 0x11b4237819b107e 0x64c22c84f909a6 0x1dc43bd81a70ede) (w 0xdc3ba803d0a12 0x1e0402c8779002e 0x874306419382ea 0x19041f8825d0a36)) (q (w 0xb041b682d103e6 0x356c0828359091e 0x1ce420f84fd0352 0x1de42fa80c50a0e) (w 0x66e0ba878100b2 0x19c42cd8ddb0dd1 0xef44648de102e2 0x3364380835d020a))))))) (q (q (q (q (q (q (w 0x17d406285070e72 0x1e0402c8779002e 0x64c0cd876f02ea 0x34ec32c8c2c82e3) (w 0x64e00b8de106aa 0x16742cd82df0c65 0x1dbc66c87010326 0x4cc0ba87810e72)) (q (w 0x1de406281710eda 0xd7c59e419380b2 0x4cc0c9837d0b06 0x5d43c081710eda) (w 0x1643bc8739018a 0x3166c4882c80b3 0xe4c2c388eb1195 0xf42e384ff0b86))) (q (q (w 0x1e0426a80170a0e 0x5c62d480370eea 0x147c1e2803d07e9 0x150c1f188f10b0e) (w 0x17d4283876f02e2 0x1dd43c084d5002e 0x29b40d24171806e 0x252431c81a90baa)) (q (w 0xa743b687631086 0x1dec13f8c53070a 0x182c4bb826b0ee2 0xdc3ba84d511e2) (w 0x88400741758406 0x5c3bf84d50ee2 0x10b20c9c0370eea 0x64c283854502ea)))) (q (q (q (w 0x20b46be86e482eb 0x64c3b681750b52 0x5c427784f111e2 0x13b43b8878109aa) (w 0xdc3ba85f500b2 0x9942b185c682e3 0xfc1ef84150db2 0x14242c3851f0a42)) (q (w 0x18742778dc502eb 0x5c3bf80370ee2 0x16427881710a0e 0x71c25841938b52) (w 0x148401f8a990c62 0x218427687390a3e 0x17d40c980590a0e 0x1db201fc037002e))) (q (q (w 0x9743248c5305f6 0x185408b8dc50586 0x16742cd8b350032 0xfac101803f0b0e) (w 0x5c40c985430a8a 0x17d428380590e72 0x1c0201fc0170efe 0x86c3198d7f187e)) (q (w 0x340409f824b0712 0x1dbc32c891d0f02 0x153c02c84ed0e72 0x5c01b8775007e) (w 0x17dc2534117801e 0xe0c1858539093e 0x17d400b84ed006e 0x16408b813f02e3))))) (q (q (q (q (w 0x44c0614117807e 0x206c38082230106 0x1ce425880d10372 0xdc3ba803f0a9e) (w 0x1c7408b876d002e 0x135411088b48187 0x1e0430584ef09e2 0x4dc09e86e90186)) (q (w 0x1dc43bd838d025a 0x1dfc01b877500b2 0x46408b876d002e 0x1fec02383fa8187) (w 0x33c31840d197aa 0x125c06887810032 0x80c2a683e307d6 0x339c2d482c30596))) (q (q (w 0x2f6440e82fd0602 0x30c3b78d8916fa 0x13b439c877b0232 0x17d4283852900b2) (w 0x45c3b6803f0a9e 0x33c26086e88187 0x642a683f107d6 0xc042d482c30406)) (q (w 0x141c5be8bd905fa 0x1dbc6c4876d0bea 0x146c1fc4019822e 0x19641ae81050c86) (w 0x1c72067c03f002e 0x14a43bd80cf0c46 0x1dbc3b6803f0a9e 0x196468040cf822e)))) (q (q (q (w 0x14242f7827f01a3 0x1bcc2cc85c48227 0x1a4419b87fb078e 0x35343d68dc308f2) (w 0x44c00080bf08b6 0x33c47982c50096 0x1ce43bd87810032 0x153c29485090ee2)) (q (w 0x5c01b8775007e 0x45c3b78d890eda 0x38416182f08033 0x72c22c8b710bae) (w 0xcd419c85651086 0x7545ea8ce70872 0xc5426c860b018a 0x1dec3b78d890032))) (q (q (w 0x14a402c85090ee2 0x45c3b680370eea 0x164426a88f08033 0x339c1c6877b068a) (w 0xb2c01b87750c16 0x1db416580b30032 0x1644168439022e 0x1dd426c860b19ce)) (q (w 0x2ce3bd8771006e 0x1a4c0e789a90d41 0xbec17e804b041a 0x31416280b2818b) (w 0x182c4168ce70872 0x14243b8877b09b2 0xdc3ba852900b2 0x162059c1170eda)))))) (q (q (q (q (q (w 0x107c17840c589de 0xe040218350819f 0x31406780e108f2 0x1754166864d0872) (w 0x1643bd82c30b9e 0x45c3b680370eea 0x31605987810032 0x13c44dc8c5b11d1)) (q (w 0x1dec06780e10227 0x6429480590ee2 0xbf402580b30f02 0x45c3b680c505f6) (w 0xdc3ba803f0a9e 0x12c428986e8818b 0x129c250851b07e2 0x17942f581230c82))) (q (q (w 0x13b401b841f018a 0xfc2fa801700b2 0x2cc3c080190186 0x2ce07680088033) (w 0x237402588dd0226 0x1dc43bd8019103e 0xfc2a7852900b2 0x45c3b680370eea)) (q (w 0x30e36386be8033 0x994521869b078e 0x13c46e285c71902 0x19241bc837709de) (w 0x153c08b876d0032 0x5c294877f007e 0xdc3ba87710ef6 0x1ba00cc0590a12)))) (q (q (q (w 0xff424980210146 0x27041e3866f08f6 0x290c34d86a309a6 0x37142e38c8104ca) (w 0x1dc43bd877f0af6 0x1dd43bc85ab0ab2 0x2ecc59a403f806e 0x1c7425680f1168a)) (q (w 0x105427f8115035e 0x1dec35286250e76 0x1dbc01b87750ee2 0x316019861d02c2) (w 0x314067c2ad0b8d 0x5843b785ab0ab2 0x15643b6803f0b86 0x2ba01fc7790b56))) (q (q (w 0x1cec48340af895a 0x1dd43b8877b0d4a 0x33c0b0876f006e 0x5843b780af0e3a) (w 0xfc3bc85ab0ab2 0x28c1f3806e807f 0xff41fa814b0042 0xf1c4e0866f08f6)) (q (w 0x994521869b09a6 0x1dfc6e285c71902 0x1dec27784f1007e 0x13b401b87750ee2) (w 0x14243bc85ab0ab2 0x15a057c01900b2 0x17e424084b1036a 0x2aa43b7876d06d6))))) (q (q (q (q (w 0x1de401b8cb71afa 0x58465b876e80af 0x16ac2ac84ed00ae 0xaac2e340578ef2) (w 0x16ac2ac81610ede 0x4bc4dc8c7a818b 0x1de42d58559019f 0x33e2d580ce81e3)) (q (w 0x6402b80f1015d 0xf1c1fa401980b2 0x166331839680af 0x2be535828118f5) (w 0x3c62f880ff0941 0x253c1f3802111b5 0x15c1fe847b08b6 0x3fe26a83c70c72))) (q (q (w 0x384202804311d1 0x44e01b87750ef6 0x2e3435185b71059 0x119c09c84a6822b) (w 0xf1c5b041178bf2 0x11ec01581e308b2 0x4e607686eb08ee 0x212c18082050689)) (q (w 0x12c40f4193823a 0x1dc4110419b91ba 0xcc3bf80190996 0x30f400c41a78c3a) (w 0x1c404a8964839f 0x161c29281f70dd2 0xe4c2e483bd025a 0xf44d884ff09da)))) (q (q (q (w 0x1c040e0838d09d6 0x132c3ba80331306 0x1c7401b80190c3a 0x73c0d3800f0a0e) (w 0x10dc21284c283eb 0x4140e7833503ea 0x69c4c187010382 0xdc00c861d0996)) (q (w 0xa7c08a41cf8e3a 0x29ec3058a5501fe 0x1dec0e78779166e 0x69c00c84cb0ee2) (w 0xcc3bf80370eea 0x20845e440ff8c3a 0x70c0bb82f703e6 0x69c08280ff0ede))) (q (q (w 0x187401987390e3a 0x1754513894881ff 0x64c43d838108ea 0x1db40b6840f01ca) (w 0x9ac19a877b07a2 0x1dd437688f1111e 0x4e40898907006e 0x223c478826b0dda)) (q (w 0x132c28487710ef6 0x3fc01b80190eea 0x31465b803e81cb 0x5843bc876f0b56) (w 0x13e427784ed002e 0x13842748b350866 0x132c28480e50f02 0x42c253403f8032)))))))) (q (q (q (q (q (w 0x176c2f3813907c6 0x171c0ba826500ae 0x15c42d58dc502c6 0x13b43b8877b0ef2) (w 0x142407284f909de 0x1dfc01e80190996 0x321a062c0370eea 0x1afc22d804901de)) (q (w 0x18e402b847b07fa 0x16746ec4057878e 0x24a406c865906aa 0x1db409f81710436) (w 0x150c2a6820311ba 0x15c0b185a90c92 0x14a428383eb0bea 0x6a401f803d018a))) (q (q (w 0x1ce427c84ff09da 0x1dd426585090ee2 0x13a459a8433006e 0x3943c0801909c2) (w 0x5e45948932807b 0x2640d2828d0846 0x1c041de8333025a 0x132c1c68983036a)) (q (w 0x97410e857080af 0xb441b683df0a3e 0x18d40fb81f30bd2 0xefc17b83590976) (w 0x1ce402b876f0386 0x1bb401e811306ba 0x13a459a84cb006e 0x3943c0801909c2)))) (q (q (q (w 0xb41f58b3680af 0x1ba40fb82f514ee 0x12c41de8333176a 0xf4089835d0e3a) (w 0x132c01b877f0dda 0x6427084e9166a 0x15a00cc0e50f02 0x3943c08019075e)) (q (w 0x3c200cc03f007a 0x190c2f18609186a 0x5c3bc861d0c82 0xf630b82d8805b) (w 0x10342e28c430a95 0xfe2c4860b17aa 0xbb40f0802716cd 0x15e28885190ba2))) (q (q (w 0x643bb84af1461 0x2602062c0370eea 0x15a072c8c506ea 0x157c07285c518ee) (w 0x150c1f185c081cb 0x144402b85010766 0x30e35080c280af 0x1de42fa80570b16)) (q (w 0x32dc1b788190b52 0x1dc43bd80e50c26 0x1ddc2af80370eea 0xab42e440578032) (w 0x2bca072c55f0b1a 0x259c32885c70722 0x31407280570b62 0x157c2fd8573095e))))) (q (q (q (q (w 0x15e01b80190eee 0x1a7c5b38125075d 0x1744ee8d890092 0x32dc32883fd07ea) (w 0x1e0425785b112ce 0x643bb855f007e 0x1dec3b880370eea 0x2ac425a864a80bb)) (q (w 0x171c15588c50c22 0x19aa062ccb70b86 0x8c47d8b0b01ce 0x1a2c2808b630a22) (w 0x17d436386cd0a86 0x16a42d587790d7e 0xfd402483e3018a 0x1dd43b8877b07fa))) (q (q (w 0x643bb855f006e 0x17ec2b984af00ba 0x1c7400c8777006e 0x774247405d80ae) (w 0x1742c6851903b6 0xfc3c080570e3a 0x1dd425787710ef6 0x643bb855f006e)) (q (w 0x76c0bb82f6807f 0x19e41fa405781c2 0x15c07383fd0e76 0x17446218b67004e) (w 0x1dec288825b0a32 0xdc3ba84af0ee2 0x1dbc00c87770abe 0x49447d4057807e)))) (q (q (w 0x8c0ef84f1158e 0x1dd43b8877b0a16 0x643bb858b006e 0x172c33986d280bb) (w 0x1742d78515024a 0x28c42c587710ef6 0x12bc1fa83fd0092 0x1dd400c87770abe)) (w 0x5d806e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,14905469166097913233458),(4,3136225745947647475733),(7,127008962437172),(8,14631420108),(9,8523427202929331085364),(10,163),(11,2040039),(12,1876136),(13,37783027531083367066320942),(14,657604719426961424),(18,3136185197056112009221),(22,76473745632144475492417704),(25,16913473704),(26,990895282853200005),(27,1745064),(28,262470492037476332793661661216),(30,139101174456372),(31,11275280449),(32,9076797965852526419988),(34,2435240462846508867604),(43,11275280492),(44,35738289020960),(45,125354057506916),(46,106114147262517),(50,562985691240636441),(52,720660063086248069),(59,8187732015),(63,135254830153875),(64,8486398587000874860689),(66,8117436684477937098892),(69,105563250786368),(70,7121298999746991693844),(79,9798992004),(80,68726255165485),(82,136904768413849),(83,1135044010127794383),(84,30238247649287),(85,35738087759892),(86,20771662150581448055358514477337526316),(87,495453140528013359),(89,382840056878374933),(90,7674638247921714266245),(91,8117414157132810461236),(97,262474724163351756526422884418),(100,14295408692),(103,6980165679),(104,76473708707131129070993570),(105,1031445275242299525),(106,100616455110788),(107,74357055446578508348940428),(108,122059885166775),(109,1026904286313488408),(110,100067571884085),(121,3099161102320341663748),(122,1121518367771631778),(124,84122639949876),(125,56631627259949),(126,10000425012),(128,117107988783156),(130,10268876852),(132,84122639835188),(134,117108257234996),(135,10000310324),(139,122059079737491),(145,12013690932),(146,14647097636781151133702),(151,8188133423),(156,2150183033803364289939448478924825),(160,66498742345048310990667797),(162,120960574922885),(163,1108007568218382471),(176,16711688360),(183,876598),(187,12953559092),(189,57181517430846),(190,8117526716333745709077),(191,549473243091083311),(192,106115691421858),(200,53198639719288235845845128),(202,66498594793639010098217105),(205,34088551882759),(209,118760209064084),(213,35737819095057),(217,71334445664062866655125668),(227,122060555886739),(228,218259904036963),(229,224307217989731),(230,213861857525859),(232,1121500773102043188),(233,33249371217555478240673808),(234,68723839303735),(235,8117526774611486638104),(236,999899734134243473),(240,1315079681447600132),(241,1315106069726666756),(242,95119098552372),(245,92919806599220),(246,125905424130100),(248,11610923060),(251,125905155432500),(253,97868145918004),(254,9187469457734239207527),(256,1026915284114505781),(261,727941992397229697565156818950),(262,1324114368627269638),(270,9076838540037728886919),(271,4611983288441944350726),(272,563016480049348661),(274,1035932929870848134),(275,468426592411320352),(276,103915527094324),(277,8389378127),(278,9335115471767988977758),(280,126457864577158),(288,12886237208),(291,11954053169647574483014),(292,37480611406061045989883948),(294,68726255485013),(296,67077591801911),(297,15436669071),(298,139103053717710),(299,7121240438656440869006),(300,2190762711918100972628067471441964),(301,486445941139406933),(302,102266259734690),(311,4612100382582011887636),(312,990909028627644563),(314,16980287540),(315,869287647687901236),(316,70126147164342885387813012),(317,122105197512728497008877572),(321,959379980260876421),(324,30239925592079),(325,61026586763311),(326,999883789940473998),(328,4058562949632722518030),(329,1035927981732978822),(330,67102504229050576308150414),(336,10256668958399333072914),(337,16980353230),(343,4362567697),(347,16040706239),(350,454910295165534213),(359,12282388532),(360,12550823988),(361,563017030610558984),(366,117111142948916),(371,468429892758446116),(375,103366039732276),(376,103366039601204),(377,97867541938228),(378,846774597487591476),(379,103365100077108),(385,7637744768020833730696),(386,9076797992246309183655),(387,9298267022916855414939),(389,104465886920854),(393,382835107532316694),(394,68723839320117),(399,6980091951),(400,7637821338010592051336),(401,32989308706842),(403,4612100384781706362926),(404,139104932765844),(407,16712007893),(420,37480611392548597437677612),(421,74356059173766546995822742),(422,140750441693329),(423,1787965337627672585),(424,10000318516),(425,84122572824711),(426,139100905914530),(429,1107989974219931700),(430,16980090932),(433,9335083949869669654580),(434,1153060604707446836),(435,1153060609606778932),(438,1031427678694064180),(440,35737819275296),(447,103366375276596),(453,1107986123714625588),(455,50583239761940),(460,1107986125392363572),(463,8389492796),(465,8412706195643724668980),(466,124807187562548),(468,124805576818740),(471,139100503089204),(472,8560329705974465708239),(473,10810246937489835237385),(474,15053011587991498956848),(475,6980165699),(476,32039670540121858879045636),(477,100617260703879),(478,1204276),(481,68916889244808477129572404),(485,262474420603618676925429858329),(489,116556286443604),(490,11953940565911115702276),(493,1026939476591665204),(496,125358017388676),(500,1468229558850871302),(505,126457663250566),(508,77380587498732847335899188),(511,15053020595190753755202),(512,69520909266089098856939572),(513,923326994321678470),(515,4362584081),(516,932334193106534532),(518,68726725025851),(519,3910993503941745344556),(520,824241202161049694),(521,3837386691972967055367),(527,139101174472756),(529,67102467358087024095707278),(533,125906363719732),(535,125906027847732),(536,382835108740366361),(538,1031424931324395572),(543,9076834030940744499337),(545,120960574496820),(547,9298118361792853803060),(549,932349587209011350),(550,140754468642868),(553,1712272),(554,135802303840308),(558,1751949738708197394),(561,563016480653484084),(564,14295408774),(568,684629065969598488),(574,9298226478422493921332),(575,70126147123832480853164084),(579,1040457421158686772),(581,783716505988833332),(582,9113736533434378256436),(583,139099228020788),(588,12617670708),(589,950360136756658228),(591,122060287819926),(594,1153060609405583580),(599,116559507660869),(603,745555),(604,2231327526893721222966990631977004),(606,14905446628856108064800),(608,16979746868),(610,138555176952000),(611,12953510066),(622,1031441424602669108),(625,138548733771828),(637,139102516707380),(642,127004935594119),(651,15053034108739421585474),(654,69823436022040664470487094),(661,7121298999745918648424),(662,74354915340510592469336159),(663,138546787024920),(665,959370085729984564),(666,986405429000274068),(667,309517049823958109107152937013),(669,846732261457567796),(670,77378373754333264455401622),(671,46733271146501),(672,307041169708466838812842541088),(675,14832804046),(686,8560320682279046381620),(692,1135033565236215900),(698,262471398990104467993576652804),(701,495453140528062471),(704,9298185933927125385270),(705,138000991436894),(706,64077680670575512410054681),(713,954831847392182334),(714,74355948493302104738513046),(719,137453853434069),(721,680090276534099976),(722,30238717452295),(723,9445872489157440684194),(726,6913015887),(732,135800693096500),(734,69521425919072437271642247),(735,16040706222),(736,544991085953859592),(745,614076596539639125725982687248),(770,1824016128302137376),(771,468430989786759215),(780,81920395018325),(781,2535563674877947923944210799452204),(785,3911178174067127017497),(788,2150185507567564412943017328033796),(791,31435834743030412382093316),(792,1040453574210109572),(795,8191250689517230866567),(797,1153060609606852813),(798,1134990678645768225),(803,14965809177),(813,1751936540138848260),(815,1769950938648330244),(816,1787965337157812228),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,29139474259987),(824,9335043388883439091857),(825,67077189263428),(826,468430992672219143),(827,3186967),(828,15089756444153048276996),(829,3252503),(830,57178698678317),(831,1031446924510216389),(832,68725651234869),(834,307041168638452087100130238486),(835,8389451877),(838,3252517),(840,3350821),(842,3252519),(844,3350823),(846,14352044320389790793794),(847,1783483730447679532),(849,1819512527466643500),(850,1842030525603495980),(855,3350833),(857,2474706541639984282934696663859250),(859,3350845),(861,3350847),(862,29140346839060),(863,1468230659973169220),(864,3252549),(866,3187015),(868,3252551),(869,3318087),(871,307041169708493863709275947074),(872,14942340130748496445506),(873,14610298737421724516418),(874,35738154885145),(875,1121522765549191315),(876,307042076661112988414421516332),(880,262463238002880242657853120534),(881,3318109),(885,414377898519330841),(886,753743),(891,819735405523927094),(893,684627416702812184),(897,104465886683271),(900,20771662155538044358540889757403488302),(908,12684599397),(909,67102688660462515377995911),(914,67),(925,15053020596840490975298),(929,95119098388615),(931,105563250229302),(935,9445872501803636498580),(937,77380587534779238151618708),(939,454892702778163205),(940,8117526762517664243846),(941,68723168157741),(942,6912720955),(944,262474118187664802384907116550),(945,33539064520742),(946,2150158270771006118239077379776518),(947,247607957346947703477348016134),(958,7305658333200229924999),(961,32040039443471537870905376),(962,262473816841689653508990771220),(964,1117012568181407864),(967,136903963353284),(968,117110941712436),(969,6308732987),(971,1139547609419653254),(978,15089819494550314680345),(982,32989040254996),(987,1139514621787897910),(991,9298185902040550121492),(992,1121522765952360654),(995,68726456885296),(998,2474716446369039922653287514423300),(1000,1116972980930379896),(1002,1026937271394050132),(1011,8117526716329652068373),(1021,32040297616812779986280454),(1026,8389378110),(1027,3136239256746529685528),(1028,563009333223923780),(1030,959350843269759108),(1032,382838957366747161),(1034,30225580658762184805892100),(1035,2251609936497299061378097418289205),(1036,8188125246),(1037,1677901841),(1039,34088551882774),(1040,106115691282594),(1041,307042076661112988413951754284),(1042,56823350899569048402034740),(1046,8389509182),(1051,855768601864618126),(1054,869296994543542434),(1055,30240126828564),(1056,8117490733721517818010),(1057,262470492037476332793191841836),(1058,54432000286740),(1061,33539064520726),(1063,846779545021481100),(1065,77380587498732848208527522),(1067,6912983102),(1071,1026904286045216792),(1072,9076870068535266394247),(1073,945853788350218387),(1074,945856537129287827),(1079,855784546259771542),(1081,1134990675222896664),(1082,59380540940373),(1083,120960776315027),(1084,35737819283488),(1085,745534),(1086,116010759012502),(1087,9335052421375286984858),(1089,6308741171),(1092,10939973686),(1093,9187478464933494169732),(1094,6493974569610265034885),(1095,8389361724),(1097,105007723020320),(1099,68725651284021),(1102,53198639719287136334233736),(1105,414377898989232148),(1111,55314924080981030422544519),(1112,140750441808034),(1116,6778675277),(1119,32989040255012),(1120,7674638263316085088398),(1121,999919526551429270),(1122,32946955232168386186657838),(1123,55531511914578),(1124,2072795),(1128,9335097462319832735908),(1130,9297807599672656166937),(1131,8560320698775009263749),(1134,34088551882790),(1135,118757994471560),(1136,3984965149814021595204),(1140,3911124121526621863942),(1144,8389492828),(1145,35737819324454),(1149,269902968825057839341090422788),(1152,106115557081250),(1153,1026926273861558336),(1154,1026920778988101686),(1155,6174547993),(1158,60480119611469),(1159,57179772600352),(1161,252565460565896254307178815494),(1162,55531511914516),(1163,16712007833),(1164,8389435484),(1166,68725181521973),(1171,6174220305),(1172,67102135280663800927486102),(1174,680090276534157337),(1175,1026920776303419446),(1177,7047444454062500708488),(1181,869299194305052817),(1182,30240126844950),(1185,990895284665188492),(1186,74357129206481519785484296),(1187,382836208453320729),(1188,8389304352),(1191,68725181521945),(1192,8412580039323250327572),(1194,1139516821281816738),(1200,14295687315),(1201,7600851279873414643848),(1203,57180980633668),(1208,454910295165779973),(1209,14496768148),(1210,68726456901733),(1212,10939170840),(1213,68727664451629),(1214,5903647236803349250116),(1215,113260906021007),(1217,6174547985),(1218,7121298999747663904913),(1220,6912786440),(1221,118761551593620),(1223,77380587633858430155210914),(1224,9335115471767049961634),(1225,7674633757517434462344),(1226,8188125278),(1228,2150158272886700134584118386360345),(1232,8412580035474758303764),(1238,1315079681447600149),(1243,68727664844860),(1244,6979706919),(1245,972865490711134341),(1248,5704884256),(1249,87971199090824),(1251,76472675441738631538278548),(1252,7121289985950399873177),(1253,126458065182804),(1258,13221298184),(1267,8389451838),(1270,8560329703774234132630),(1271,1107986124787925043),(1272,999899734335553686),(1275,6494006103054195196039),(1281,1130533264211607716),(1284,104465886920839),(1287,382843355748802580),(1288,17181909205),(1289,981897982156128310),(1290,14647012062339038109700),(1291,1139540462862303411),(1292,60480119677005),(1298,2435213424755130548228),(1301,34088551653395),(1304,6107603012),(1305,6107602976),(1306,4501460462632102674469),(1307,1026918033095172228),(1308,10805051408),(1309,138003206029374),(1311,136354408792184),(1312,9076843046387410387110),(1313,307042379040186887254869377090),(1315,468429891214639141),(1316,3691388975),(1321,876648),(1324,7248609383),(1325,16912310332),(1326,8389435452),(1332,136349576364152),(1337,1135007721545826428),(1338,11252991316006586122306),(1339,122060287819955),(1340,549493036112388155),(1341,68725651284027),(1343,7822068051780827291668),(1345,168797668150216573936684183442075429158916),(1347,876638),(1348,6308765755),(1351,120960574849172),(1352,647200),(1354,68723839295520),(1355,25389988159855548839403526),(1363,118757322907719),(1364,7382483003),(1369,1139547059999326328),(1370,140750441693233),(1371,9150557950242924298360),(1373,1117012568180719693),(1374,122060287426631),(1375,8412688192243149996164),(1376,57181383270470),(1378,1824016129577287746),(1379,1783483732930953282),(1380,136903963353236),(1381,122609238278208),(1382,14027423943),(1385,549712177088217122676359151752),(1388,1135007167897313334),(1390,8389435477),(1397,7674638264415596716172),(1398,6493974569610130817159),(1400,57179168251921),(1401,57179906801696),(1406,57181517504580),(1408,463906499438460975),(1410,144296838723706290810476723457673614475268),(1411,13355515972),(1413,88255422209552704338296836),(1414,454914145603756037),(1416,17181909145),(1417,6308438033),(1418,67102983767830900373586054),(1419,8389451870),(1423,1067410293070250052),(1427,1139547611432943809),(1429,972878135094747271),(1430,1826908),(1433,382838957635182617),(1437,118757994471572),(1438,9335178527112722612397),(1444,720660063086321797),(1446,6457112614906776092808),(1447,1108004269884752022),(1455,6308880435),(1459,55531042127892),(1462,60480119382033),(1463,8389238816),(1464,52232909922324),(1465,262470492037476332793527459884),(1468,119311306784792),(1469,990910679573217413),(1470,60477502054422),(1473,549493036112338997),(1476,991299),(1478,1819512527936544812),(1480,2150158270771006118245676999884844),(1483,136903760969752),(1486,17593863929873),(1487,1108004269683499158),(1488,1116976830227726456),(1492,35738154885152),(1493,972894631594926228),(1495,67077122039863),(1496,1108007568621060231),(1497,999917878424838279),(1498,122060287893639),(1501,1108012516826038407),(1504,68726389481527),(1507,16980287641),(1509,1153060607593439420),(1510,138003609223303),(1514,68727664549933),(1515,35737819299862),(1517,138554371571901),(1518,1108007568822435975),(1520,1884227),(1521,136904768684215),(1524,15905652784),(1530,9298226492169678004396),(1532,972861642218995745),(1535,84122639843412),(1544,57180846399558),(1545,1139532215585275928),(1548,56628540252207),(1550,104465886920857),(1551,14905446628856040955950),(1553,122060287697043),(1554,8560320698774942154901),(1565,8117454704923626340485),(1568,247607957346947703477347958790),(1569,7248609359),(1571,1044962122310951047),(1573,15906668685),(1579,35738154827801),(1582,15089914069593136472110),(1583,70126147146352128928809124),(1586,468430992873914404),(1589,14831591449),(1592,609136323133350497794323972231),(1593,1107986125593821337),(1597,554003234286264358),(1599,67103352657652185947758630),(1600,37782953658532082238308398),(1607,13355507813),(1608,52896740328292604724740232),(1612,126457663250599),(1614,6494042131851214160008),(1618,1035947775090065607),(1622,8188125263),(1625,57179772289032),(1627,7382507579),(1628,647230),(1629,68726725271643),(1631,2535563671855633374902139767603244),(1632,35738289143853),(1633,68723839320109),(1634,3837193012449508696084),(1635,7382827053),(1637,105015642783906),(1639,6979690533),(1641,864770297587572761),(1642,1139532215585603648),(1644,6308765713),(1647,1067410293070004260),(1649,15089819494548301324294),(1653,67074571862063),(1655,32038895686787773938122796),(1658,88255274563518880117104644),(1659,7121289977150145626175),(1662,8191142590481790320782),(1664,9445872502353861918882),(1665,67102467358088673363148942),(1668,138554371514557),(1677,139100905013300),(1680,35735805804561),(1688,33551602609415338357899308),(1690,1121531562515169449),(1692,1117019159613341758),(1698,743140671451734041),(1699,83017490423861),(1700,6912983131),(1702,88255274473445787856699396),(1703,837764099563724943),(1704,837766848812695697),(1705,382841706011369494),(1707,37480611406061045989883941),(1708,990895282853142668),(1709,77380587498735597725696160),(1710,72241841050086835198623894),(1712,126456722956352),(1713,837764099563708551),(1714,274854728576339464525260996652),(1715,136354743648361),(1717,1153060609606770876),(1719,126454038601752),(1720,127005875339414),(1721,972878135564640392),(1726,7382458423),(1727,1130507972356915350),(1730,1842030526073356337),(1731,124807321936022),(1732,100066832949311),(1734,1153060608063275196),(1738,14905446644799228035116),(1743,5192923322692747408753945948192913),(1744,135252212474006),(1745,57179168251909),(1746,1819512527936462880),(1748,8191286718314249896081),(1749,62568921720526574835605640),(1757,1010192321428087880139038900290),(1758,32989308690452),(1762,8121073772),(1763,1031444175731146949),(1765,77380587534779238151520401),(1776,9335169523761758601404),(1779,15089733919008555704326),(1780,896276805966422054),(1781,7121289985950399873184),(1782,1026926276277772352),(1786,3099161103420054618116),(1789,6308716599),(1792,119311173083302),(1795,972878135967268974),(1803,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2638333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9c1d189130e39 0x172c2e884cb0ce6 0x1dc428a8c6505ce 0x1dd400c8777095e) (w 0x41417b40c5806e 0x8c58583b30e3a 0x17406281db0a16 0xd841fe83f50092)) (q (w 0x1dbc02b85890f02 0x1dd42578771007e 0x643bb855f006e 0x259c66c806e807f) (w 0x49432f86d30cde 0x3bc15e405781ce 0xfd4024805680bb 0x15e51883fd09a6))) (q (q (w 0x19045c686090c99 0x241c27e84cb158a 0x14442c3858b0b1a 0xcc0d7835d0b56) (w 0x157c25787710ef6 0x1de428181610ede 0x15bc48b871d0eee 0xfc3bf8019002e)) (q (w 0x24507406f806e 0xcc265802d066a 0x12e2016c0370eea 0xb427c84f109de) (w 0x1db46c488f3040e 0x3ec3b8877b17c6 0x162c2c381610ede 0x1de428185ab0a22)))) (q (q (q (w 0x643bb855f002e 0xce0768784805b 0xcc38e84ad0059 0xdc3ba87710ef6) (w 0x5843b780190eee 0x1dfc00b856f00de 0x1ddc01b84af007e 0x2c7c32040198032)) (q (w 0x42016c6090b96 0xacc00c40338866 0xfe0f582f6806f 0x1702037c6091031) (w 0x1902023c047009e 0x66c3fd40c599be 0x153c623801881cb 0x3ee625818881e3))) (q (q (w 0x1f4207fc37902fd 0x42e00c807900e6 0x62089c1110505 0x31ec40c4115886a) (w 0x7a400c41258b56 0x32fa0b1c27d02c3 0x162448c840d1976 0x1cb40078cc30e56)) (q (w 0x10e42d585b3062a 0x1cbc3928805105a 0x3e1c1872306d6 0x19e20b6c2170031) (w 0x5c61fe83f50042 0x5d608d811d0cb5 0xf4a0bccad90f39 0x14a400b87fd09aa))))) (q (q (q (q (w 0x64e03e801882ff 0x6d4225897f106d 0x73e04b8c90834f 0x620ddc1bb1b51) (w 0x8f400c41df83d6 0xfe01f801883d3 0x620f2c1e50031 0x4c40af807580ea)) (q (w 0x7ce2b5801883d7 0x620f5c1bd03d5 0x7b400c41f58432 0x7fe2f482f083f3) (w 0xbca102c5eb05e1 0x270a07cc0f90246 0x24cc12e41bd837a 0x25e40828276842f))) (q (q (w 0x171a10cc0190286 0x8cc00c421b9396 0x84e10980188447 0xfa009c0130031) (w 0x814251403f8212 0x576098815d00aa 0x62102c5e505e1 0x20f400c422f9a6a)) (q (w 0x5c09386d68467 0x8e400c4127895a 0x8f618b8aa88473 0x1fc2132c58f14b1) (w 0x42139c5590ac6 0x7ec665427787d6 0x122a140c2cf0e06 0x55c01885b90732)))) (q (q (q (w 0x50c12081a90212 0xe2a084c12b071a 0xeec00c42838be6 0x218c2968804850f) (w 0x1c42fc835b06d6 0x55c0a18241059e 0xa3e1d784e30936 0xa3c14088650039)) (q (w 0x6c408281570936 0xe340a182410352 0xa1a00ec1090256 0x21bc00c4109859e) (w 0xa060d786fc8257 0x22bc297865906c9 0x17ec16786fb001e 0x332c0f88087035e))) (q (q (w 0x4fc1de8da106b6 0xa040d4838d0bf2 0xdfa007c01d0362 0x21c3a189f7146e) (w 0x43c23882290856 0xa0c18883991996 0x90439985f303a2 0x6a41c682cf035e)) (q (w 0x740d88281001e 0xc45a6830c83a3 0xbcc0418ccb0452 0x1bec2f981fb05e2) (w 0xb3c120873308e2 0x74409d8135035e 0x6a41c681b10502 0x62007c00f003a)))))) (q (q (q (q (q (w 0x5dc009401d842a 0x2b743cf82210027 0x241c3cc879d0e4a 0x4e2018c61d02f2) (w 0x245442282670b5a 0x1c9407686eb1146 0xd3c33a814e8277 0x116c1e386d311d2)) (q (w 0x11dc23d8b710b5a 0x1bda0e8c563108a 0x127c17a813d03ee 0x52c1fd83e314ee) (w 0x24bc1fe41fb81c2 0x7440fdc14b03f6 0x13b409d83bd02ee 0x1e8c39284ff09f2))) (q (q (w 0x4ee48387990ac6 0x12820e8c0ed03f5 0x115c03380130b46 0x245423b88e90f3e) (w 0x1bb4318800d03a2 0x13fc3db84f909da 0x17d43cc87a30e82 0x1e8401887a90f3a)) (q (w 0x1e742b189070276 0x6bc3c184fc801b 0x9ac16382488063 0x4bc0ed82e90862) (w 0x24bc32086091406 0x1edc07687a3078a 0x1ac3e6413b8b0e 0x11e41fe85cd00ce)))) (q (q (q (w 0xc7453c41d18ac6 0x1b4c42181c91666 0x16c42d585b30d7a 0x11b409d8dc50b92) (w 0x3b401881d1079a 0x135426587a30e4a 0x4ee2b184cd09a6 0xf1449784870031)) (q (w 0x1b4c3d086c90d7e 0x1c946e285b10b56 0x133426985630f46 0x7dc28e857083f7) (w 0x24bc501851f03da 0x19042f185e1078a 0x7b42c381fa83db 0x2a0a0f6c4cb0f4e))) (q (q (w 0x19c035814b15e6 0xef40f683fd03a2 0x13340bc813b06ba 0x12c400684d509a6) (w 0x158c3d187250286 0x24ca006c79d0f4e 0x6141aa840300e2 0x2240e081990312)) (q (w 0x59c6a880188277 0x1c404a80b1033a 0x4ec044812d0382 0x1d0446484f51426) (w 0x6760e08b488277 0x59437b41d1825a 0x4ec201818503a2 0x284c04481c10e82))))) (q (q (q (q (w 0x85a09dc8c909ea 0x6943a1816702e6 0x1d0409d8019051a 0x25403881290382) (w 0x264c0448ca48253 0x64282871b039e 0x1c40e088c90276 0x1c63a081290ce2)) (q (w 0x40c04181cf0ce1 0x71c00c86f700fa 0x7043a080710276 0x13a42708a1280e3) (w 0x240cd88e880fb 0x4a611b80188013 0x2ed209dc8fb10e9 0x6c4140418589ea))) (q (q (w 0x73e00b87c08383 0x21920e8c5df0609 0x36841a54135826a 0x7de2b0825a83db) (w 0xa520fdc1b70eb1 0xa1405742158372 0x6e2d9801a815f 0x23ea10bc60b19d5)) (q (w 0x2742de42218aee 0x9607580248453 0x62075c2b90031 0x79c00c42378576) (w 0x90615f801883cf 0x6212dc5670031 0x1ec00c426b856a 0x1e603c801880f7)))) (q (q (q (w 0x62039c0730031 0x84400c420f841e 0x7be0f780188423 0x6211ac2350031) (w 0x7e429140198476 0xa060b6830a8477 0xc2c1d3820f1201 0xbe409f83831112)) (q (w 0x35603d80d48507 0xa0a143c5f918e5 0x5d4342428f8482 0x18541b08d6a852b) (w 0x13f4278873a853b 0x4bc421429f89fe 0xace30584d709e2 0x47c344800103c5))) (q (q (w 0xcdc19e86690cca 0x82417182e5183e 0xb1417d80b305fa 0x47e1358aea8003) (w 0x826283825b0a41 0x14da15ac075013d 0x3dc04f42b9899e 0xaf600e8a088577)) (q (w 0xaea15fc33d1981 0x4cc0af815b1656 0x1340a742c19376 0x119c09a42cb8092) (w 0xb6e0f9891685b3 0xcba16fc1111115 0x7bc46b42eb83e6 0x31fa176c25b0a0e))))))) (q (q (q (q (q (q (w 0x104470384ed0406 0x2a9c0bd42f18b56 0xf7416e417b90ae 0xbee0fc82f285bb) (w 0xc062f88c8f169d 0xbea06ac16d01a9 0x8e2091c3db0246 0x27a149c1e90526)) (q (w 0x6940b281671ac6 0xa441f42fb8342 0xcec6de40298056 0xc260398aec860b) (w 0x2052186c2410759 0x7940f4431d879e 0x14e108805304ba 0x972192c3eb0a85))) (q (q (w 0x2bf41dc432b81d6 0x140c4b88b830826 0x1c8439582c5079a 0xcb639787290e5a) (w 0x1902029c0530469 0x9f2198c4cb06aa 0xcce0b08087046e 0xd162ce81610a41)) (q (w 0x1ee03a807b013d 0x362fd800d0e41 0x15a1a5cd8507fd 0x2bf409d405788e6) (w 0x2c0400083cd00ba 0x5c202ec0b3058a 0x19f2073c0e708e6 0x7e42b6413b84c6)))) (q (q (q (w 0x1a220b8c2230032 0xbd214accf5052a 0xd4404f82c303be 0xef408c813d05fa) (w 0xbf65e6809e8587 0x1f6382807d00e1 0x1c821abc1931ae5 0xfea007c1af001e)) (q (w 0x1b42768119157a 0xb621accb131036 0x4216cc07b02aa 0x1ec034435b8132) (w 0xa52034c133013e 0x251c40882c50e4a 0x8c010883e852b 0x27a010c02907fa))) (q (q (w 0x1674199402380f2 0x8e402f82928053 0x8e6120893a80bf 0xc0c13e842108a1) (w 0x57a1afc0870176 0x84317415f80f6 0x109c23e43658e4a 0x7e42908523184a)) (q (w 0x1ec21bec50704b6 0xf14404437f95ba 0x7e429085230b0e 0x8dc05d43818a0e) (w 0xe0205dc1b7010e 0x4f43be438184b6 0xe461f881f500e6 0xac21ccc30917fd))))) (q (q (q (q (w 0x1f1c05085c3050a 0x1ab435f83d50b12 0x1b4c36886c10d92 0x4fc6a987208143) (w 0x12c45d842858232 0xe9461243a3813e 0x5dc1a8836c875f 0x1e6410c872086db)) (q (w 0xb3405f82fe8767 0x8e0398022859b 0x4404f80890611 0x1540b841138226) (w 0x258a02ac3f31932 0x18dc1f94171837e 0x6b45ce43bb84a6 0x23740cd8364877f))) (q (q (w 0x150427f43c19456 0xf5650a893c87a3 0xe2c17981df14e5 0xbce08482cf088e) (w 0x7640db808101b1 0xf666e38a8e8103 0x117c255810d1755 0xf7e46487ba87b7)) (q (w 0x1e0a1f7c9490f5d 0x13f446487e11382 0x13f21efca5307be 0xab41b7888f0566) (w 0x25241ce83970fb6 0x12cc1ef83ef067e 0x13241b5806e873b 0x23240b488c30fe6)))) (q (q (q (w 0x13fc27684cb025a 0x86a1efc46509fa 0x195427f84d5156a 0xfbe00a85fb0c3a) (w 0x2c521efc39d07be 0x5a45dd88c3032a 0x13fc27684cb025a 0x70c232840b09fa)) (q (w 0xf7c1ce80150bea 0x5b41c18c1c832b 0x13544648734873b 0x11440ca872909fe) (w 0x129a0cac7250816 0x17e41f6801d1c02 0xfec1f18116803b 0x10208bc06300f6))) (q (q (w 0x37145218587094a 0x1eec3d9812d0b56 0x67a1efc5fb0cb2 0x2742298257113a) (w 0x6f4081809f0452 0xf7c09681c700f6 0x1cec3c180e7036a 0x13b421984d509a6)) (q (w 0x13fc52984cb096a 0x1eba1f6c01509fa 0x106c3c186cf07de 0x294c1f689cb1b8a) (w 0x1c9427e84ff096a 0x11242a643ed8866 0xa1c43e85e9094e 0xfac2fa813302da)))))) (q (q (q (q (q (w 0x150c12d879e850f 0x179c2d486451706 0x129c52181c908ae 0x39c563812d0082) (w 0x14a426a829f09a6 0x72625a84ed0bea 0x192434c820d11b9 0x1246e286cd0b66)) (q (w 0x3044659841b0d7e 0x162438443f3882e 0x1b3c30586b3025e 0xb14253845707e6) (w 0x294c0e4879d025a 0x13f427f84ed096a 0x14a42fa83eb050e 0x726219872507da))) (q (q (w 0x142414186130659 0x371452182a9118a 0x1cb42d580cf0b8e 0x317a143c1b90e4a) (w 0xf34395825b03de 0xfac31886bf078a 0x1b2439182870a52 0x13542698ac70f06)) (q (w 0x13f427f84ed096a 0x724394872f0962 0x5421987250bf6 0x19b20cac1950022) (w 0x4ec1a7862903c6 0x2b1c348802500ce 0x270414f8153008a 0x13f42788b8901da)))) (q (q (q (w 0x2514033821e804b 0x182c4bd85d90566 0x23240b487e10992 0x13b42658b8908ca) (w 0x9427f84fd096a 0x1e0c1ac82b0808b 0x331c28b841b0d5e 0x1f644e580af1b8a)) (q (w 0x13c427f8b890436 0x24f2057c02509fa 0x34071806706ca 0x46409f814d02a2) (w 0x2bc29483eb093e 0x13f427680450022 0x294c2fd81430962 0x82c5214045832a))) (q (q (w 0xaf20a6c5ab019e 0x5341ef87a10706 0x2d9c0f141698086 0x1eb441f83b90276) (w 0x100c02181690042 0x1ec20a83df037a 0x100a0b4c015038e 0xb240ab866b0086)) (q (w 0xf3c2368a43000e 0x14a42fa86bf0082 0x4b40e3807b02d2 0x1e0c26584ed036a) (w 0x1b2434a868d158a 0x13fc07384d5158e 0x13c420a84ef07fe 0x1e00a872509fa))))) (q (q (q (q (w 0xec12d850711a1 0x23c1e6818d0e56 0xd8429486310d7e 0x1c8c39a81b9050e) (w 0x17ec26a80070962 0x132c27784f109da 0x2b1c364878309fe 0x105427e872514a6)) (q (w 0x1e72003c015008a 0x55c1ce80e10f5a 0xacc03d833b07de 0x4b40e3860b12f6) (w 0x1ca426d87af036a 0x1e0c34e86df000e 0x13c427784cb14a6 0x105427e84ff09da))) (q (q (w 0x282003c725008a 0xf443188359003e 0x9427887830a52 0x13fc27684b5015e) (w 0x11420a8b8909fa 0x294c2fd81430962 0x27a003c015000e 0x4cc0ab401f8206)) (q (w 0x1161b980088083 0x23e41f8d570f59 0x1984050c0bf1a99 0xe4c5f48642815f) (w 0x168413e4169866a 0xd844e48091032b 0x27bc17141c7802a 0x1c120e4c05702da)))) (q (q (q (w 0x3652038c7a900e2 0x1b440b4834b198a 0xaf41c4898e8417 0xaec020421b802a) (w 0x1c3a10fc193033a 0x5a4208853f0392 0x1c940d4821b043e 0x1c409685830bf2)) (q (w 0x2a1c2fd838d0cb2 0x6c448e84cb09ee 0x87c1c887f28393 0x1c40e487170822) (w 0x24740d881a9025a 0x1eb20e4c4f70996 0x2cc02e828b0ec2 0x23cc1b9804b0ca2))) (q (q (w 0x2a241628bd7100e 0xc3c16b806880bb 0x722034c5f9057a 0x17627b8a8700ba) (w 0x64c04c8d0315a5 0x1ea4382807d00e2 0x23a4021809e80e3 0x72607080f70206)) (q (w 0x1ea403e84f500e1 0xb640ad4071825a 0x4b40e480710082 0x6c41c681a9008a) (w 0x15e4128816e80e3 0x1bb4038407d8afa 0x17603e891d00ba 0x15c1718b5f0415)))))))) (q (q (q (q (q (q (q (w 0x17ec32c81690a7e 0x247439a838d0e4a 0x2a2426984cd0996 0x15e02e807d09ee) (w 0x93c05d85a71599 0x76424f80230496 0x196427c84ed1846 0x1c8414280150bf6)) (q (w 0x1cd402b86ed008a 0x1f402e84b10382 0x1c2fd838d123a 0x96c2d48860808b) (w 0xf344978a430a0e 0x5343d086bf0bea 0x3dc00f40578086 0x61c0b2807a803f))) (q (q (w 0x1b2402b405d837a 0x135439d86d30d32 0x33da02bc4d3099a 0x7c02b8cb90b62) (w 0x1e643d487b700ba 0x34c200fc4d50996 0x193c328825f0c26 0x7c034836b1996)) (q (w 0x11439281a9025a 0x13dc54384d3099a 0xd1a00fc015000e 0x39c3d6883f04ce) (w 0x11cc1fe40578d6e 0x171c0e9808f0146 0x135465c85b106f2 0x1942038c4f71bf6)))) (q (q (q (w 0x1cea05dc3790516 0x15e6fd805700e2 0x13540228725003e 0x7e00384f7150e) (w 0x129a038c1170081 0x5941f180df0bbe 0x18c03d83fb08ce 0x1c43cc81bd025a)) (q (w 0x72427c81a909da 0xff2038c6ed02de 0x74c5b980a3078e 0xddc1bc8cc70b8e) (w 0x1c9427780090c92 0x1c4004c4f90dda 0x114003801f14a6 0xdc09f81ec803f))) (q (q (w 0xe0c1d3807181d6 0x1c8c0d487210bf2 0x1cd41b080570147 0x1cbc39284f709aa) (w 0x223c39a40578e46 0x28a06fc33506c2 0x1c8c02b80df0012 0x1c022801f0e5e)) (q (w 0xd84070805c8013 0x1924295401f811e 0x1e4c599404586d6 0x4ec44182e280af) (w 0x1cec35d884306f6 0x134c266872501da 0x74c2d8831f00ae 0x5bc27b8057063e))))) (q (q (q (q (w 0x4e202bc1af035a 0x1bac451891504ce 0x1c9407680570dda 0x15e004800702de) (w 0xff41e783cd0529 0x6bc26a86850292 0x28e4a38811058a 0x385c23d89150639)) (q (w 0x2a1c05140df8e4a 0x2a413380df09ee 0x1c02b8811128e 0x1eba004c00901da) (w 0xe6402040578706 0x332c0c98087046e 0x540d481b10e16 0x6a4099806900ae))) (q (q (w 0x28e15f87fa80af 0x23cc1b9804b10ae 0x37ec16287db17ae 0x1f6c00f87e081bf) (w 0x8ac29b401f8f5e 0x2ec06f801f099e 0x6a426584f71bf6 0xd9200fc7bd0fb6)) (q (w 0xcdc1918819018e 0x23cc02583730c26 0x282063c2c517ae 0x16ac33386891432) (w 0x1fec35186651086 0x8415f89b9018e 0x23cc1b9804b10f6 0xb143de87db17ae)))) (q (q (q (w 0x12e394801f0dda 0x1b2c0e5850d0d7d 0x1a5c34c85d705ca 0xd9410680cb017e) (w 0xb143098d7d0b56 0x37d404740a19372 0x207c46e89b90142 0xd8401080450336)) (q (w 0x1163d787db0fc2 0x23c434080ff1901 0x6a427780450c16 0x12c27c86ed0f7a) (w 0x1ca402b879d003e 0x50200fc009000e 0x1f6c3f0808f06c2 0x16c41c882b90f5e))) (q (q (w 0x1ef43ed81d31396 0x2ec6fd84cb0e16 0x904141879d09ee 0x6bc3d781ad0e16) (w 0x16ac1e040458352 0x15e6be83770097 0x74a025c6490095 0x15c02585c71492)) (q (w 0xa0c3ce87db0097 0x1ebc0d6870b0482 0x11427c81a9035e 0x158c0038009003e) (w 0x9740b381a6800f 0x208412080371482 0x141c1b083451392 0xa6c2114009802a)))))) (q (q (q (q (q (w 0xe665c8038803f 0x962022cbe1035e 0x974320825f0b0e 0x179416a820f06aa) (w 0xdbc1b5830f0616 0x24b4047c01506ea 0x6bc00b8be1008a 0x171c12f8d648177)) (q (w 0x32e4022834b1ae2 0x1f3c09f808f0156 0x5bc2fc80ed0176 0x133401c404585f2) (w 0x16cc62e403989a6 0x1cec1a58651072a 0x13dc26984cd1972 0x1c3c25683568177))) (q (q (w 0x215c05fc0170e5a 0xe40d481b109ee 0x23c39282f902de 0x17e426984cd0996) (w 0x4fc39282f902de 0x2e8400e8bb2811f 0x169c3a98a3f0f12 0xe241c383551a02)) (q (w 0x37e46481b500d2 0x4fc04787330cb2 0x13341c684cb008a 0xca022c01509a6) (w 0x97c32088430b42 0xb54107825d06aa 0xdd4187830b0bca 0xce00a836b06de)))) (q (q (q (w 0x23e00a813301bd 0x2ac1cb88170ca1 0x4fc46480328157 0x12b4093815e8067) (w 0xc206fc1b5025a 0x6d446f40e78e4a 0x45e06f872081ef 0xe427b8dfb0175)) (q (w 0x2ee08b87a68073 0x134c07387250072 0xe41b980ba8073 0x1142698a5301ce) (w 0x13c43d2873a8073 0x133436884bc808b 0x2aa05dc1af09a6 0x134c26680bb09e2))) (q (q (w 0x2ee1b981af01da 0x1942073c19301ed 0x18ea08bc4f10b6a 0x1e9c3c4813f1afe) (w 0x31745d481399192 0x1f3c3fa8cb90e76 0x4e20a0c38d0cb2 0xfac15b814106e6)) (q (w 0x340410985490a8a 0x153c1c684cb0cb2 0x9cc2fa8d670a0e 0x34209cc0150072) (w 0x64c4b140d1802a 0xa6415287150e66 0x6a40d881af07d6 0x84c09c85490a8a))))) (q (q (q (q (w 0x141c2fa80d104fe 0xe342658d6704e6 0x285209cc0390a9e 0x3b416283130eae) (w 0x2ec16d872c8283 0x15642af87ed0fc6 0x53639280bb802e 0x5c0a685590f41)) (q (w 0x13343c180aa829b 0xcc076816f09a6 0x132c2ac87c50e5a 0xbe40b784d3099a) (w 0x5c2a7814d014a 0xce01c81390be2 0x156405d80bf0f41 0x6c40d78725002e))) (q (q (w 0xe409c80330352 0xe654886ce8067 0x13b415480810e29 0x16ac32885c716da) (w 0x3692040c0150fe2 0x2434052c4db0dc6 0x6bc3fa87f10b56 0x1c5419a8dca8157)) (q (w 0x29a4690839705da 0x11a41f584a70232 0x28fc4648bbb0022 0x132c1b98039082a) (w 0x117c3e787f50c3a 0x1ccc1c68659035e 0x17d401987df178e 0x2fe13b80d88177)))) (q (q (q (w 0x1fd430e84150071 0x28fc05f40398f9e 0x2ec3d388c90072 0x6bc22f861d0156) (w 0xcc3ef8bc70e66 0xe427784fc8073 0x1f7c5e38733035e 0x124443f40398066)) (q (w 0x27c24283d902d6 0x15241f583f108d2 0x141c06885f50426 0x153c6b3827305da) (w 0x132c3ef845f0072 0x352201cc033071a 0x1f6c48680a509de 0x1ca45cb80e6814b))) (q (q (w 0x2ae0d881af0e16 0x272c1e9861d0149 0xcc01c80ab002e 0x1cac09e8300814b) (w 0x5c39684a907ae 0x2ac17583e08157 0x1e5c5e386470157 0x3d43c784a916f6)) (q (w 0x132c01c80a508be 0x15641e940a5802a 0xe4052854f065e 0x41c0eb40338066) (w 0x1e2201cc45f0e66 0xe4404f40a5828a 0x28fc15781450e2a 0xfac052809e8177))))))) (q (q (q (q (q (q (w 0x2ec06c8bbb0b3e 0x25842fc845f1afe 0x296449816d027e 0x26541b784f10695) (w 0x1fc4139808118ae 0x182c03287a7014a 0x1f3c3fa8039035e 0x133c3ef845f067e)) (q (w 0x132c3fe84d509ae 0xe3426240398066 0x2060f9860080cb 0xe3434386570fae) (w 0x19426a83d30be2 0x1cd2052c0330072 0x1fe43e9803101be 0x19405287e109a6))) (q (q (w 0x1652018c0330072 0x19fa019c0151996 0x67404f403989ea 0x351c0bd406586a6) (w 0xda401440a586e6 0x10ec3be809e8053 0x24cc4b180b90106 0x67c0d281650046)) (q (w 0x2ee04b826b036e 0x8c04f81ef0251 0x9ac05d8137027a 0x4fc17840bf83e6) (w 0x27c01d835e81a3 0x62418481650046 0xda412581b70ce2 0xee00a8087046e)))) (q (q (q (w 0xc2c1a2820f0065 0x2943d340d99b0e 0x39e041809e814b 0x1eea094c1330581) (w 0x4de3d7813389aa 0x22c09ccb07169d 0x5163d88551078a 0x17c400b87b30072)) (q (w 0x117c5bd878f01ea 0x2c9c00a84a90996 0x5362f880310952 0x290a0adc5f1045d) (w 0x134c266861d1522 0x2ea0afc5590b56 0x108c05dc1a50536 0x5a600b849f04a6))) (q (q (w 0x1d1c665812b0065 0xce00a85f105f2 0x2c411880d70045 0x9ac04b811f0612) (w 0x2b2c01d80891322 0x13f40d481ad0e0e 0x5400b85f109da 0x12842f1833081af)) (q (w 0x17c4019813f0496 0x5043cc412b802a 0x1ed427e8ac70256 0x14442c384d30f56) (w 0x5c3d985590a06 0x9ac04b888c82d7 0x5a401189910116 0x4ac383807f0076))))) (q (q (q (q (w 0x35c0b581a9035a 0x1ec428185110b0e 0x132c2ac815b1206 0x5c3d987230be2) (w 0x210206bc0150f5e 0xcc0cc818f06d2 0x7cc2f88acb01b2 0x10746a285268257)) (q (w 0xa40448991023e 0x13f40d481ad0e0e 0x2b2c095859b0f32 0x540f984ed092a) (w 0xd142f08330823f 0x36401983890b3a 0x540f985f1027e 0x25c67e80be8257))) (q (q (w 0x108c2cd835a817f 0xa446480bf1322 0x9ac64e40bf802a 0x7bc03c829282d3) (w 0x1c1c05f808b027a 0x4ac0af81a9035a 0x132c28481f3023e 0x2fe00b87b30f56)) (q (w 0x2f41f283e70ae9 0x1d5c03180231312 0x9ac04b82c50162 0x22401989910f32) (w 0x6a40d687070076 0x132c2768acb09fa 0x161c07687ab0f6a 0x1ecc6b085030a22)))) (q (q (q (w 0x1c1a08fc015002e 0x132c019803b15e2 0x882095c0171ac2 0x140c28885a51522) (w 0x57e07682c50eae 0x2ee04b81b70175 0x22c04180790161 0x264413580970176)) (q (w 0x334c00a803b036e 0x47c095879902be 0x140c28885870996 0x1ec400b87b31ac2) (w 0x1c8c06b80bf1206 0x125c22740b18f5e 0xa6422984f5034a 0xeb46cf8011052e))) (q (q (w 0x6e432183850b36 0x541b0829d1a02 0xd840dc8d5a8177 0x2c432984cb002a) (w 0x7f2058c031029a 0x1eec3d981370c16 0x5400b80310996 0x35e343872a817f)) (q (w 0x4f409c411f8e6a 0xf14234832f0a9e 0x132c3c784a91592 0x6e429e412b8be2) (w 0x4e600a8383027e 0x5363f984d50fb1 0x13f20afc8730e51 0x6e414182410c7a)))))) (q (q (q (q (q (w 0x6a4147863c82d7 0x53458b816a831f 0x3ac494416b802e 0x4fc0dc828313e2) (w 0x5ae00a816b09da 0x8d40f480730449 0x251c19a81db0472 0x18f4039c2411022)) (q (w 0x66600b81f309fa 0x14441f283e70441 0x25c407683cd07ea 0x1fac2818551058a) (w 0x5c0a687e10332 0x53458b815f02f2 0x15645214199802e 0x5043f5419d8a12))) (q (q (w 0x1fe42698ac7033a 0x5c0a685ab0fc2 0x67627884f709de 0x1eb418283431085) (w 0x306427b85a51bce 0x13c427784d707fe 0x67426a87db034f 0x5ac39281790332)) (q (w 0x4ac00b814d02be 0x1d92058c0b1017e 0x27a05fc3e507ce 0x1b3a095c46901a6) (w 0x13bc27881471576 0x11ac3e787f509da 0x36ac089416b88be 0x904011803b1042)))) (q (q (q (w 0x6e41b082711192 0x8a43c44199802a 0x5ac36785f5082a 0x1fd427684ef09e2) (w 0x114c589846b0f9e 0x132c09e81990e2a 0x5ae46481b90c3a 0x11a404f8c3b151d)) (q (w 0x6e4138816b033b 0xc43dc84cb06c2 0x9744aa8b3c82d7 0xc2c2f282d5041e) (w 0x541c1813f098e 0x2c40b587328363 0x1fd402284fc82d7 0x9046f540458f9e))) (q (q (w 0x1140d687150052 0xc43dc81b906c2 0x2c40b587df0e66 0x6c43d34045802a) (w 0xc43dc84cb008a 0x3ec32040458162 0x2b1a07dc61702ce 0x1f3c3fa84f70282)) (q (w 0x19420a0c7e909a6 0x6c626984cd16e6 0xf940b880631311 0x9042d581b10866) (w 0x8c0448d5880c7 0xa9c2dd81710f12 0x25c03187f10426 0xb9407d81dd04ba))))) (q (q (q (q (w 0x1fd4265803b1042 0xb143f483610f9e 0x1ee438a82410372 0x50427e81ad002a) (w 0x18e01880ed1192 0xa0c07d89f10655 0xd8427681b9027e 0xa3c38a4097802a)) (q (w 0x25c27e81a9035a 0x1f7c26580630f4e 0x8ca031c0310f72 0xd840dc828301f6) (w 0x1140314097802a 0x116058816b0e66 0x59413881810341 0x6e4176812b14d2))) (q (q (w 0x5422f85f51776 0x162403b870880c7 0x69c3f880630fd2 0x133c01887b90996) (w 0x1f3c26b84f10c16 0x13b426a87df0fea 0x3ec09c87a681f7 0xf6207dc0310f72)) (q (w 0xe4427a84f308d2 0x2c5c3f8406380c6 0xc43dc84cb00c6 0x2c4c38a84d50fbe) (w 0xe4438c81fa80c7 0x4e434387f08273 0x2c4c38a80630fd2 0x3ec26a87df0996)))) (q (q (q (w 0x11439986550ffa 0xbb404f40458162 0x18e22f85f51776 0x2eea058c1b90505) (w 0x2c4c38a40fb8bea 0x5061e78da28273 0x75c5bd81eb1019 0x50c3ef845f16f2)) (q (w 0x17d4096800882d7 0x1ee4022800984b6 0xe8417d41818062 0x8a400881c701d6) (w 0x54464812d0386 0x3ac01b89908343 0x69e00a859b038e 0xa3410a81730611))) (q (q (w 0x1e240d0844108a6 0xd846ad81a7147e 0x40c464812d0386 0x28fa0d0c0151742) (w 0xdc17d89910b36 0x6840b089c91042 0xd84096805d0206 0xc43dc84cb0386)) (q (w 0x1ff40c08015008a 0x6413682008303 0x129c0a38c9900be 0x8b200cc5e30bb2) (w 0x16ac320801909da 0x2e840aa85110b0e 0x4b404b805d0206 0xf346b381c306c2))))))))) (q (q (q (q (q (q (q (q (w 0x132c01887b902d6 0x1fc428180450ada 0x660c087fd0fd2 0x3ec62581970311) (w 0x15342f085e70c82 0x18404e809b0b7e 0x2e840aa81f507e2 0xd84265812d00ba)) (q (w 0x11401887b90386 0x1ff40c080190bea 0x68c03a8ba08033 0x11400c805f81ee) (w 0x11200cc0310f72 0x2de408381c31676 0x50c00c84d50fbe 0x37c01887b9008a))) (q (q (w 0x249c38a4019808a 0xa244dc82908063 0x664018404586f2 0x6e4138819d027a) (w 0xc627383610032 0x25e04180790641 0x6e404c81a514d2 0xbc0c840df8482)) (q (w 0x127c0c6818914d2 0x37c3c483bb0112 0x208459682410372 0x13fc0d687150076) (w 0x541b080191192 0xbe39980310962 0x1e456684b1156d 0x37c41085d31182)))) (q (q (q (w 0x6b438a82410132 0x640dc84f509fe 0x13a455987330062 0x353a017c015005e) (w 0xd403c817102ce 0x9040dc863101be 0x1c5401d80151042 0xd8425884ff035a)) (q (w 0xc427c84ed005e 0x25a01ac0190e66 0x2acc0d687150482 0x12c401a84ff0c62) (w 0xc400c84f909da 0xbe00a802f0e66 0xc62fc80710161 0x13fc0d6834d0e29))) (q (q (w 0x1ccc01780190caa 0xd0c34f402f802a 0x6448340358676 0xbe01787330f72) (w 0x44c135835510a5 0x232401d81d909ea 0xee00a81b709ce 0xfea038c8970ff9)) (q (w 0x21c0b1404f809e 0x21e00a825c80f3 0x22c204bc0151041 0x541aa40b1802a) (w 0x3de00a890081bf 0x2612081c0150811 0x541a64163802a 0x5ae00a899082cf))))) (q (q (q (q (w 0x332a0b8c0151391 0x542d34181802a 0x63600a8d008313 0x2120c8c015138d) (w 0x5412b4085802a 0x3d600a80f4832f 0x14a0ccc01505bd 0x94c1464015802a)) (q (w 0x4b42338165094e 0x65c0b9830280a7 0x8a404e8453033e 0x1ec0de81739742) (w 0x4b40e184f500a6 0xdc0b84197805e 0x6842cd816102d6 0x70c559878900ba))) (q (q (w 0x5ae4648361005e 0x4b40de886300f5 0x5ca0b8c5df0bba 0x13d40cb817102aa) (w 0x5c6017812d0386 0x5ac02e86190fd1 0x70c00c81711566 0xd8401784ab0fbe)) (q (w 0x5c604b83aa82d7 0x2c401b80eb01ee 0x70c0b581738caa 0x1ee4017805f005e) (w 0x10ec3be87d082d7 0x59449980b90106 0x6ec0cf84231a06 0x4b40da84f50132)))) (q (q (q (w 0x37c4a181888133 0x2acc3c4808902d2 0x1c5446481930132 0x23cc20387fd0406) (w 0xe343d38373123a 0xbc25587df036a 0x2e8403d80408133 0x2acc51f801d00a6)) (q (w 0xe1c2fc808f0312 0x6d409680690712 0x6404c8071005e 0x7409480a4803b) (w 0x1fc42ac802f036a 0x760b5838d0cb2 0x25ca020c05f005d 0x1043dc4053820e))) (q (q (w 0x2e840fa8c708083 0x179c233807b037a 0x28fc3c483eb094e 0xbc3dc801d0bea) (w 0x13a430c805c80bf 0x232400487e900be 0x70c00e801906c2 0x10425587df0f72)) (q (w 0x1ee40e18173005e 0x26017812d005e 0x37c2df8d8d0a99 0x18404e809b0546) (w 0x5545d083f103ea 0x213c04340418bea 0xd7a02ec16901be 0x17406f823703ce)))))) (q (q (q (q (q (w 0x101a02ec08302d2 0x35438a87a706e6 0x7401780750326 0x74020815680bf) (w 0xbc0da838d0cb2 0x1ff2020c00900be 0x12ac3ef8041123a 0x1c52020c009005e)) (q (w 0x2e841b984070722 0x17c09481590f4e 0x740178041036a 0x26017812d0012) (w 0x5c200ec33b1901 0xbe05881b901d6 0x9ea020c3610ca6 0x50427c838f158a))) (q (q (w 0x1b44ea405f81da 0x16740b087070a4e 0xcc3cc40618052 0x14240f9805f00c2) (w 0x3b44a887b50f56 0x10439187af1ac2 0x1ca202fc4a9002e 0x12a400c8061920e)) (q (w 0x4fc06c40698012 0x81c00040718302 0x1c2000c37311e6 0x1c82038c1f30be2) (w 0x70401480710002 0x5c396872b09fe 0xdcc05940018e5e 0x17602e809e8053)))) (q (q (q (w 0x4d41dc80230086 0x231c2e68457195a 0x38407780290e42 0x13fc0d481c1122a) (w 0xf3428185110b16 0x1cbc3968d6f0002 0x640348017120e 0x2400c805f0012)) (q (w 0xc430d879c8003 0x2c5c656859109de 0x1564305826514b2 0x1ebc3de87db0fc2) (w 0x1cc3d0405f8fb2 0x25240d6870f0062 0x1fcc56e87e303e6 0x1ca034c0170f66))) (q (q (w 0x1c5c3d481670bfa 0x6b400b87bb031e 0x8e403c809680e3 0x1e6448287050482) (w 0xccc38340738b0e 0x1cc01880330f62 0x9bc19a8cf50b0e 0x1644562868f03c6)) (q (w 0x2c5c1328a590aee 0x5040d68071049a 0x3b4034855909fe 0xc430d87208067) (w 0x296465684ef0b22 0x1cd43058b1704ca 0x1cbc391872d1ade 0x12a402f8be10066))))) (q (q (q (q (w 0xce0048019002e 0x1cd434380810e55 0x195c00b89070e5a 0x17c400c8033071a) (w 0xd2000c0010012 0xce67a8c190d1a 0x15a2038c9070f5d 0x8c05a4073802e)) (q (w 0x1fc0538253157e 0x3d424e8199039e 0x17c41178b27002e 0x1c3203ac24108be) (w 0x13b458b40798d0e 0x17c4117807900ea 0x151c43b811280f3 0x90403a84f509e6))) (q (q (w 0x6a42f88b270c7a 0x1cc27f81ad00f2 0x17c4593805f045e 0x1a202fc017071a) (w 0x17c2f88b27071a 0x1a600c80090002 0x1eb2039c0ed0f7d 0x1f94018879f0066)) (q (w 0x3b40a0807315ba 0x6402f80690ab2 0x17c4000822f164e 0x47c39640318012) (w 0x5c593822f0062 0xc600080090be2 0xce00b89070f65 0x1ed202fc15b0011)))) (q (q (q (w 0x1a62be816f175e 0x139c08881450905 0x17c427f81af0652 0x6402f807108be) (w 0x2400080330012 0x254202fc0310032 0x8bc038c0ed120e 0x401885f100be)) (q (w 0x17fa02fc0190012 0x1a1c3d8407383e6 0x284403040758f76 0x1cc32b807100ea) (w 0x64019805f0cae 0xc400080090be2 0x24000815a8067 0x444055848280bf))) (q (q (w 0x4194879709ce 0x1c82030c45f0012 0x1ca448a802901a2 0x402f872b00c2) (w 0x1cb401887231ade 0x6400480170066 0x1cd403980d68053 0xcc39680290cae)) (q (w 0x242f880170062 0x157c3f140018002 0xdfc3d740298ab2 0x13fc0968bf88063) (w 0x64093807b095a 0x2e7a000c0090002 0x2b12004c1030262 0x374183401984ca))))))) (q (q (q (q (q (q (w 0x106c20b85108067 0x33bc40c405f8d9e 0x161c10440618c16 0xbc01b80f680e3) (w 0x1874017c6550162 0x1d6075808680e7 0x24a039c0730f71 0x1eb203cc59b0b3a)) (q (w 0x13bc2788709003a 0x182c60c855904ca 0x1b04123401d962e 0x13bc56380bf14b2) (w 0x7458b855904ca 0x96c10989ec803b 0x443d9808b07d6 0x63446480bb0072))) (q (q (w 0x122406983d709ce 0x2fd203dc45f09ce 0x148c29081b904f2 0x17d412d85070066) (w 0xbe403d87bb0fe6 0x1d3c3f5407b88be 0x1ee070807b0f62 0x12413080bd1881)) (q (w 0xff41fa85c900c6 0x14841e285870072 0x1ec171407f8a46 0x1ee45f81db058a) (w 0x158c1fe814b09fd 0x262c24283c50996 0x20e00080e108be 0x141c1d882550909)))) (q (q (q (w 0x1cb4395873504b6 0x38403d845f0106 0x5f203dc2c505c6 0x158c3f68af10096) (w 0x38424483c50002 0x71403c408388be 0x17b406e818b030e 0x96c28385210c56)) (q (w 0x139c06980830bea 0x196407082f906c2 0x117c00085fb0caa 0xf14578804a80f3) (w 0x139c3f3848909fa 0x38403c85630fca 0x117c00085fb0caa 0x96c283807e8097))) (q (q (w 0x12c2b1872d0e56 0x76c16282e30e4a 0x12025c001117e 0xf043ad800586f2) (w 0x22fc013856300ae 0x187452d82c505c6 0x1c41cf40798002 0x76c03c872d0e56)) (q (w 0x12e025807b117e 0xd3c330804f05fd 0xf041bc869f142a 0x13e39282c500ae) (w 0xb8c071802714a6 0x22fc0ee8563058a 0x1fea038c04b0002 0x3cc16680c10646))))) (q (q (q (q (w 0xfd4016804901fe 0x139c24483c507fa 0x297439a845f06c2 0x1cbc391804b03ba) (w 0x9c07080710ac6 0x416288bf05c6 0x15c002404988d6 0x158c52983c10042)) (q (w 0x416282e504ce 0x3a409d804e800b 0x158c529804b81c6 0x4aa002c001000a) (w 0x64413883d9043a 0x141c12d834509ce 0x24a027c5f50a6a 0x60c04b84e5061a))) (q (q (w 0x19540198279030e 0x17ec22f85f5009e 0x141c176825b0002 0x91410687628067) (w 0x1ac432f83470d26 0x1c9434281750236 0x1fec1ea404f84ce 0x182c19d80ff006a)) (q (w 0xb943ab8267009e 0x12c39282c50152 0x4002856114a6 0x37142d886be800b) (w 0x1a242c383c50d8a 0x76c0f185210a46 0x141c12d80010276 0xca025c72d0e56)))) (q (q (q (w 0x12c41f80e10372 0x1cb419a82f90e56 0xce00085630042 0x116162828b0089) (w 0x135c2678c430da1 0xcec48c85890d46 0x32e40cd80a08097 0x92418b884b0ec6)) (q (w 0x4ec01980450096 0x142b1872f0e46 0x1600087250092 0x14019c0070001) (w 0x21e452480e4800b 0x6bc1b988f300fa 0x6bc5d4833d066e 0x1140cd80a28093))) (q (q (w 0x1cbc1b980c711e6 0x400280490ac6 0x16ac6638b04800b 0x156c303872500ae) (w 0xb8c07188bf004e 0x156c5298001058a 0x4ec12440458002 0x181c392801d00ae)) (q (w 0x11ac00082c50ab6 0x42ad8a53008a 0x294c1e58001000e 0x42ad8725058a) (w 0xd84116401d800a 0x162c39a8ac509ce 0x1c9445f81e314ba 0x2c5a022c5870e5e)))))) (q (q (q (q (q (w 0x92402240198032 0x1a8c2e180210e46 0x35f4663869f0d1a 0x231405740458e5e) (w 0xdcc5eb887b1972 0x1a8c3468019008a 0x15ec6be80070d3e 0x16ac60c8cc70b86)) (q (w 0x156c00e872f0042 0x41628725000a 0xfec1658120800b 0xb8c164834f029e) (w 0x7633d80011712 0x6b4010c2b10769 0x38c1a78cb307fa 0x21ec65c86d1003a))) (q (q (w 0x1a943328cef0d4e 0x45c4869f0d46 0x206c15885c8803b 0x1aa435f8a250a1e) (w 0x1d9c022c65f0d8e 0x38c17080271712 0x1172024c00105c6 0x1a240e685d7096e)) (q (w 0x12dc53a404b83c6 0x14342e485d70562 0x13440d83c90a1e 0x12403383fd07f6) (w 0x9c071804b1712 0xb1c59982e105c6 0x126000801d0c26 0x13e2d884f10c95)))) (q (q (q (w 0x12600e86130092 0x9c3358dbb0ecd 0x9e17180e305c2 0x19c1fe850f1045) (w 0x173c30582e1004e 0x4bc6e284ef09e2 0x2e2402485b3063e 0x52c48740498002)) (q (w 0xfa443d83fb07fe 0x19ac35c86c706f6 0x139c3f340578cbe 0x1ea40c787ba80e3) (w 0x1c6000800700e2 0x19c1fd804d02a2 0x173c074897b00ae 0x333c33682e105d2))) (q (q (w 0x90c11f8cc70b62 0x1260008b890092 0x78c1f486c50d11 0x13fc1e8806b1822) (w 0xff2026cb8902a6 0x1afa015c06b0056 0x1b1435581ad0042 0x1a24348868d009a)) (q (w 0x11ac02581e30006 0xac2d885b3000e 0x1b32001c00105ca 0x17241f482b10d5e) (w 0x2e741e8858b1582 0x16cc0008b89004a 0x32c51a40218b62 0x1afa012c14f07fa))))) (q (q (q (q (w 0x1ab436482b1148e 0x33445c86d10da6 0x840d680250292 0x16c42d98b89008a) (w 0x8600082e50056 0x9603382cb07f5 0xc6c43d80210005 0x92430983170632)) (q (w 0x16cc01280490276 0x21ec05686be8007 0xcec01a8cef0d92 0x16cc2d880030c16) (w 0x4024813b1712 0x1a2436286be8007 0x8636c81e30832 0x8450c850f0185))) (q (q (w 0x13c42e782e50056 0x92418f812f09de 0x8f46e2813b1712 0x4bc67740218002) (w 0x84012c60b105a 0x12409d8003047a 0x172435582b08007 0x32cc20d806d069e)) (q (w 0x1c45c484ff07a2 0x38c07680010276 0x16c42d980490006 0x21ec16988428043) (w 0xcec01a8cef069e 0x16cc2d880210c16 0x4024813b1712 0x1afa001c00301c6)))) (q (q (q (w 0x13c456286c50832 0xd1c18f86b10d6a 0x409d8b890492 0xc6e2823d004a) (w 0x1400080490276 0xe000856314a6 0x13c436584170d7d 0x13f46d280218f06)) (q (w 0x6bc0008b89120e 0x2c4c2768944804b 0x158c52980248057 0xfea001c0010006) (w 0x9a012c3e700ce 0xb1c4ca8cad09de 0x331c067801d0c26 0x42ad80250b56))) (q (q (w 0x8f40308248803b 0x16ac0678cc7003a 0xedc52980010ab6 0x1e0a00ec0010ab6) (w 0x241c27e8dc50836 0x740d780010b56 0x42ad8a53076e 0x9e4b0803a803b)) (q (w 0xe002801d0005 0x13b41018de903a1 0x131c09f84110616 0xa0200ec5ab0706) (w 0x1c843918383027e 0x13fa01ac0050006 0x8627e8da50042 0xee0008027000d)))))))) (q (q (q (q (q (w 0x85c4bd804f1721 0x182c18a84d7099e 0xec39a833f111e 0xe3432c80210382) (w 0x1c942fd872d006a 0x158c00287210e5e 0x1c8a010c0010006 0x1cd200ec721003a)) (q (w 0x1a8c37e8019004e 0xe3465b8b6d0cb2 0x33c6638007003a 0x1cbc39080210b56) (w 0x1400187250ac6 0x1d2000c0010bf6 0x3ec04f4003806e 0x17d40d6802a800b))) (q (q (w 0x27a003c06d08be 0x371c0698039028e 0xacc478401d88be 0x20b4402887b0036) (w 0x25cc08380008043 0x14a000c0010956 0x401940278956 0x48c2dc80088003)) (q (w 0x117c255810d03f2 0x954004c00105ba 0xae00084e30886 0xce3d485f905e5) (w 0x1b54311875d0691 0xcc01ac00106e6 0x13f411382ad0556 0x1cd40d787f90ac6)))) (q (q (q (w 0x1e42015c0010056 0x401587bb03f2 0x2df408c817a8057 0x1132019c5ab06e6) (w 0x42fd803b8cb2 0x413a802a808b 0x12600082748057 0x45426e8101013d)) (q (w 0x12e00082cf0212 0xee000838d0075 0x13ec17a85df0039 0x14cc46484e70192) (w 0xe4002401d8002 0x1ff2002c45f07ba 0x72015c02b05d6 0xd74015800103f2))) (q (q (w 0x2f7200ec0010056 0x3e4008809f097e 0x110c015c2dd0b72 0xe608680090956) (w 0x1cb427683bd00c5 0xdcc00e89e7100a 0xf6c015404d8002 0x43400484ab0886)) (q (w 0x2600081f9009a 0xf6c00081f90071 0x24391402b8002 0x40fc87910056) (w 0x82468485228013 0x7e400e861d04b6 0x14cc00240398002 0x1eca01cc0390476))))) (q (q (q (q (w 0x2a5c1df404d8f22 0x74c0008af11036 0x16ac012837306ee 0x4bc529872513ce) (w 0x132012c60b0ac6 0x96c01c404d8002 0x94311804d0a0e 0x740fc846b14a6)) (q (w 0x2600480010ac6 0x34e201cc0010f21 0x1411d404d8c16 0xef4026850704b6) (w 0x4004801d06e6 0x1401c87b8800b 0x16000800903f2 0x14025802b0e41))) (q (q (w 0x2f5426782b28013 0x158c30584ff09fa 0xe43cc800f152a 0x7e43d187250286) (w 0x4004801d000a 0x12c3d340098096 0x16e2002c009000a 0x140fc822f0192)) (q (w 0x2f6c29040098002 0x18742ae83a907ae 0x11fc0648001003a 0x140fc81f30012) (w 0x357419240058002 0xa8c283825b0bea 0x28ec019863f0e5a 0xd7416184b10ac6)))) (q (q (q (w 0x1ccc1b9838d0cb2 0x40db8721000a 0xe044f3872c8013 0x1bf4004852f02be) (w 0x1c843948373080e 0x7e4247852e8013 0x7540bc400f8002 0xbdc19a861d111e)) (q (w 0x3c0008005020a 0x14004800103f2 0x41403240098002 0x5e44c18705077a) (w 0x192007c001025a 0x7600081050982 0x23c44168a7b0035 0xc9c4f3401b89aa))) (w 0xdf430587b3025e 0x142b1852f026e 0x8640fc848f0002 0x15c0090002))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,12953534641),(2,1876181),(3,1040448618890469393),(4,1117018613883609112),(6,954863186762211382),(7,9298113876336442875958),(8,14631420108),(9,1040457422232625204),(10,8560127016499953066036),(11,2040039),(12,14942425707939254558786),(13,4612091389127525146686),(14,139098489798801),(15,549703412929526327364786765966),(16,37782843041111437425983532),(17,9799082121),(18,4612231010612786159641),(19,1745049),(20,15436906601),(21,9150616484940432220184),(22,76472675504762084393787460),(23,16913465537),(24,1026937276158943296),(26,307041170114209627395135471641),(27,12953460911),(29,139104865656897),(30,139101174456372),(31,103364361756724),(32,16980582593),(34,139102516674681),(35,544991085953605639),(36,2072789),(42,9150621001737286582324),(44,35738289020960),(45,125354057506916),(46,76470461715341901288243334),(47,20605184127606240271359037104739434562),(52,12885778535),(55,16845168702),(57,136347831435328),(59,8187732015),(62,876609),(64,140754200477925),(66,990898032773046412),(67,12483674284),(70,7121298999746991693844),(75,12953575596),(79,9798992004),(91,8117414157132810461236),(98,626473225859542459765907554340),(100,14295408692),(103,6980165679),(109,1026904286313488408),(115,80274080768134),(117,12953460909),(120,127008760717417),(126,10000425012),(130,10268876852),(132,12282028084),(133,1116972981668618360),(135,10000310324),(138,125906363514932),(139,6912860222),(146,57181517365286),(153,1135012665455452224),(155,1135023667215573056),(156,1116971880478916633),(160,57180309102597),(166,1135033564162474077),(174,74356907746500389289123892),(177,869299194305134737),(182,15503646887),(183,876598),(186,14351864157159685283844),(187,12953559092),(191,1135034113918435421),(192,12819292332),(194,14497210503),(202,76472122102469014796402828),(213,35737819095057),(217,71334445664062866655125668),(239,11074052148),(240,1315079681447600132),(242,11611185204),(248,11610923060),(249,16712016101),(251,544994935318478933),(252,15369281588),(255,124807187431476),(258,138001326964788),(262,1324114368627269638),(264,11745419399),(268,12953264180),(273,96768164659336),(275,468426592411320352),(278,9335115471767988977758),(288,12953460881),(301,15638257893),(306,68726456901709),(336,10256668958399333072914),(346,84122438541444),(353,846759747234750516),(359,12282388532),(360,12550823988),(371,468429892758446116),(375,103366039732276),(379,103365100077108),(382,1130525566757388420),(385,7637744768020833730696),(420,37480611392548597437677612),(421,262470492037476332793661702193),(424,10000318516),(430,16980090932),(431,56826007555014423200538760),(433,9335083949869669654580),(435,1153060609606778932),(438,125907034488884),(440,35737819275296),(448,8523427155094132138036),(453,1107986123714625588),(465,614092616614764163351176167556),(466,124807187562548),(471,70126147101300737210228788),(473,819690320177823768),(476,32039670540121858879045636),(478,1204276),(481,68916889244808477129572404),(489,116556286443604),(508,77380587498732847335899188),(511,15053020595190753755202),(512,69520909266089098856939572),(515,4362584081),(518,68726725025851),(519,3910993503941745344556),(527,139101174472756),(535,125906027847732),(543,9076834030940744499337),(550,140754468642868),(554,135802303840308),(561,563016480653484084),(564,14295408774),(582,9113736533434378256436),(583,139099228020788),(588,12617670708),(608,16979746868),(663,138546787024920),(669,846732261457567796),(692,1135033565236215900),(704,9298185933927125385270),(706,64077680670575512410054681),(713,954831847392182334),(770,1824016128302137376),(785,3911178174067127017497),(813,1751936540138848260),(825,67077189263428),(827,3186967),(842,3252519),(849,1819512527466643500),(872,14942340130748496445506),(880,262463238002880242657853120534),(914,67),(945,33539064520742),(958,7305658333200229924999),(1002,1026937271394050132),(1042,56823350899569048402034740),(1071,1026904286045216792),(1082,59380540940373),(1084,35737819283488),(1085,745534),(1095,8389361724),(1123,55531511914578),(1124,2072795),(1130,9297807599672656166937),(1136,3984965149814021595204),(1140,3911124121526621863942),(1144,8389492828),(1153,1026926273861558336),(1155,6174547993),(1162,55531511914516),(1164,8389435484),(1171,6174220305),(1175,1026920776303419446),(1191,68725181521945),(1201,7600851279873414643848),(1210,68726456901733),(1214,5903647236803349250116),(1228,2150158272886700134584118386360345),(1232,8412580035474758303764),(1238,1315079681447600149),(1243,68727664844860),(1267,8389451838),(1288,17181909205),(1291,1139540462862303411),(1305,6107602976),(1308,10805051408),(1309,138003206029374),(1311,136354408792184),(1316,3691388975),(1343,7822068051780827291668),(1354,68723839295520),(1369,1139547059999326328),(1375,8412688192243149996164),(1379,1783483732930953282),(1390,8389435477),(1398,6493974569610130817159),(1414,454914145603756037),(1416,17181909145),(1419,8389451870),(1438,9335178527112722612397),(1462,60480119382033),(1463,8389238816),(1478,1819512527936544812),(1483,136903760969752),(1496,1108007568621060231),(1504,68726389481527),(1509,1153060607593439420),(1545,1139532215585275928),(1589,14831591449),(1622,8188125263),(1627,7382507579),(1633,68723839320109),(1635,7382827053),(1642,1139532215585603648),(1649,15089819494548301324294),(1677,139100905013300),(1712,126456722956352),(1726,7382458423),(1749,62568921720526574835605640),(1762,8121073772),(1776,9335169523761758601404),(1782,1026926276277772352),(1789,6308716599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2638333 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6142978c13142d 0x5dc1b6801905de 0x35f466386a30b0e 0x1cb42d580cf1b8a) (w 0x7e425885630026 0x1c8c39783b30e4a 0x4002802b0012 0x1ccc10c87b88033)) (q (w 0x2600080090032 0x43c00884f50745 0x2f2c1fc85d90b36 0x23241ae83671bc2) (w 0x660008005077a 0x1f841c686590286 0x40fc80050b0a 0x16ac106402b98d6))) (q (q (w 0x35f43b18ac70d2a 0x135426983491bf6 0x47427f800104c6 0x21e437083971492) (w 0xce0d7837300fa 0x1c940a1800d0056 0x29fa015c009000a 0x25c0b1870b035a)) (q (w 0xb4417b80e1000a 0xe600081f905de 0x167407581b306c5 0xbc20f83a50072) (w 0xe6000800503f2 0x1eba01ec0010079 0x2401580050072 0x279c1c087b28073)))) (q (q (q (w 0x223c4788591081e 0x43da81330f76 0x12e0158039005e 0x10fa026c6590031) (w 0x96c11184b100a2 0x140a180150422 0x23200ac00103f2 0x2cf40438037012e)) (q (w 0xbbc07085e505a2 0x132c68d804d05ee 0x13e00081f90286 0x12c40c2835100b9) (w 0x28e466a83bd0046 0x50c493804d0e0e 0x13600081f9000a 0x21c01b801506a1))) (q (q (w 0xb4423d83c506c6 0x11541d280e10bd6 0x13420f82f705de 0x5600081f9009e) (w 0x12a01bca331331 0xac0048039002a 0x240a1800c802b 0xbda00ac005002a)) (q (w 0x338c474402b875e 0x135400c87fc8073 0x1f7c32c81430996 0x7e40048907000a) (w 0x6600080150f72 0x15409c80890109 0x128c2768a3f1566 0xdb409e8bb1030a))))) (q (q (q (q (w 0x4c22a81430962 0x107c17785eb000a 0x6400081f90ffa 0x1ca009c0150012) (w 0x4c00287df129e 0xaa004c009002a 0x7e40f98001000a 0xd7432b40138002)) (q (w 0x204009800102ee 0x140f981f9091a 0x7c2002c0090002 0x417b40098002) (w 0x5600080c88027 0xb3a00cc00103c1 0x420f402b8002 0x136000835c8097))) (q (q (w 0xe2a027c00106cd 0x41de40518002 0x156000882480a7 0x5da02bc0010785) (w 0x4200405d8002 0x18e000842e80c3 0x118a032c0010899 0x4247406b8002)) (q (w 0x1c6000849880db 0x14ba039c0010981 0x407e40758002 0x1ee000853a80f3) (w 0xd4203fc0010209 0x405b40818002 0x21600082188107 0x812043c00103fd)))) (q (q (q (w 0x40ae40898002 0x23600081de8117 0x452047c00103c9 0x401f40938002) (w 0x26600082c2807f 0x42204dc0011359 0x1e404f40018002 0x14049802b00c6)) (q (w 0x55a002c0050002 0x1fc0da808d056a 0x18e096806d00a6 0x1c8a03cc0270e65) (w 0x18143514093804e 0x15a050cb6f013b 0x11a402840579472 0x14609f85f90002))) (q (q (w 0x1624661840d0041 0x8402280748043 0x1cbc42f872b06e6 0x9c00287250e42) (w 0xd45e08622804f 0x1ea454a80a0806b 0xaac03e80350076 0x158c27e8227055a)) (q (w 0x9e3928027035e 0x1dc19c83410141 0x1943fe860b072e 0x1fd41b98079035e) (w 0x1c9432c80270f4e 0x8400e87e0804f 0x101c3858725025a 0x1f6c3ce87d506e6)))))) (q (q (q (q (q (w 0xd200ec0050fae 0x1ca40d7805906e2 0x1e743ea8373003a 0x1401387db0fbe) (w 0xcd40038056803b 0x24644db87b30996 0x37b43d8860b004a 0x1e00287af08be)) (q (w 0x24c00380650f75 0x743cc87af0f72 0x7602880078cb2 0x80c0b681250fb1) (w 0x4fc187831106d6 0x17e400e87df0faa 0x1e00280070056 0x1c8200ec06300e9))) (q (q (w 0x3e3908063001e 0x2240ed84cb0189 0x1fc026806d00aa 0xa8433b86888043) (w 0x175422d82690136 0x11d423d88e105ce 0x6c00e4025879a 0x1c392837310f6)) (q (w 0x94265804e803b 0x11ac04c84b11476 0x134395885f06e6 0x7400d8075000a) (w 0x1c9432c837310f6 0x1c235800f000e 0x11ac019800c801f 0x1c00781430e4a)))) (q (q (q (w 0x1fc0da897c801b 0x1ccc09687e9079a 0x3c404f400f800a 0x1cc01f80870037) (w 0x6a00ec07f009a 0xcd401f808700a6 0x5fc03a807f111e 0x15543f88733003a)) (q (w 0x11ac00780050fd2 0xbf2007c00d000e 0x6e026804f0106 0x2acc0c280e70605) (w 0x6dc27e84ed0036 0x101c15487150216 0x19643fe80530736 0x1fa423584b115ba))) (q (q (w 0x6bc3d3814306e6 0x1c006800f000a 0x1ac0108074801b 0x1c8c3d88ded1206) (w 0x3400387b9000a 0x19cc1dc89a0801f 0xff4016814b00ce 0x4dc269804d0282)) (q (w 0x1ed43d8846b0996 0x13f427c80051206 0xda00dc0051bda 0x7627884d309ee) (w 0x5d432d804705fd 0x642ea845b0d12 0x7dc17388c704d2 0x37b400d801d161a))))) (q (q (q (q (w 0x1e643da87b9001e 0x1c392800d0f62 0x240c04007800a 0x4fc029830f013e) (w 0x42fc80098056 0x25c1d34007800e 0x4a006c05d0372 0x3e040809f011a)) (q (w 0xb2009c02f000d 0x23c0ca4019879a 0xc008800d0122 0x12c401e88c9030a) (w 0x1cc0078049010a 0xe00980070096 0x62f880010011 0x21ec08b858b1331))) (q (q (w 0x1fcc0d7837310ea 0x1eec3f087f90fd6 0x2e5a003c00500ea 0x1f5a004c00501b6) (w 0xf4a008c005129e 0x2b741b985fb0b26 0x1c00480310022 0x1602003c005002e)) (q (w 0x1c3ce87a1125e 0x284458886030e4a 0x1400b85f10002 0x124003c0030cae) (w 0x12b403f808a8013 0x6dc57640118be2 0x1c34154805b0046 0x1340078b6d0b8e)))) (q (q (q (w 0x1f8c2ac85ab00e6 0x143d88005002e 0x6e03786408027 0x171c65b887b0695) (w 0x162c00d8c130866 0x16ac1b985110b0e 0x1cbc390855f079a 0x140c392804d0e52)) (q (w 0x1544281805e803b 0x21d42c3801a8043 0x6e30e84cb0042 0x1a432884ef120e) (w 0x1c941b985ab022e 0x1cc0078011003a 0x240098001009a 0x2452010c003000e))) (q (q (w 0x1b446718b8d0036 0x13c42c5858d07fe 0xf3427e851109de 0x840b7879d0aa2) (w 0x4c281801d035e 0x4402180010e4a 0x1c0268073001e 0x1df200dc0090006)) (q (w 0x10ec21e8dab003e 0x6dc04a806112c6 0x4f438782a90046 0x1cb40d781ab10f2) (w 0x400b801b0f42 0x134039800f0022 0x1932008c003000e 0x16ac27f84cb0032))))))) (q (q (q (w 0xddc1bc809c8033 0x14442c6858b0032 0x13dc11640198a06 0x161c00c807b0996) (w 0x1e6428185ab0a22 0x1ecc3d78d611206 0x13439280110f6a 0x2400980170002)) (q (w 0x60028003000e 0x34011808f06bd 0x6fc120805d00a6 0x12a400a8abe800f) (w 0x1f5a004c00508be 0x1f841e9800512ea 0x1406d8074801b 0x13bc01c83fe8023))) (q (q (w 0x13541328b17195a 0x143f287eb0c16 0xf3400388d48027 0x1e392801315ba) (w 0x44003814d0ad1 0x10c0148009001a 0x174038800f0016 0x404285fb002e)) (q (w 0xc02080050006 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h20 h28 h36 h44 h48 h56 h58 h59 h63 h64 h78 h79 h92 h100 h107 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2638333 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z934,(R u101 Z1889 101),(R (R Z3100 u92 92) u122 122)⟩,⟨(R Z191 u100 100),(R u21 Z1130 21),Z2158,Z3430⟩,⟨Z495,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2488,(R Z3900 u20 20)⟩,⟨(R u78 Z717 78),Z1584,(R u101 (R u85 Z2742 85) 101),(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z37 1),Z983,(R u101 Z1934 101),Z3178⟩,⟨Z353,(R u85 Z1169 85),(R u107 Z2219 107),Z3522⟩,⟨(R (R Z538 u15 15) u43 43),(R u21 Z1462 21),(R Z2589 u122 122),Z3924⟩,⟨(R u79 Z773 79),Z1641,Z2799,Z4058⟩⟩,⟨⟨Z87,(R u21 Z1045 21),(R u101 Z1988 101),(R Z3209 u122 122)⟩,⟨(R u1 Z411 1),(R Z1231 u120 120),(R u101 Z2310 101),Z3635⟩,⟨(R u107 Z558 107),Z1515,Z2639,Z3986⟩,⟨(R u78 Z814 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2863 56),Z4087⟩⟩,⟨⟨Z139,(R u21 Z1077 21),(R u121 Z2096 121),Z3321⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3746⟩,⟨(R Z617 u92 92),(R u78 Z1542 78),(R u36 Z2661 36),Z4008⟩,⟨(R Z904 u20 20),(R Z1761 u100 100),(R u121 Z2939 121),Z4122⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z956,(R u101 Z1894 101),Z3105⟩,⟨(R u78 Z288 78),(R u21 Z1141 21),(R Z2168 u122 122),Z3488⟩,⟨Z499,Z1387,Z2541,Z3905⟩,⟨(R u78 Z721 78),(R u79 Z1596 79),(R u56 Z2764 56),Z4037⟩⟩,⟨⟨(R u1 Z44 1),Z1019,(R u101 Z1938 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z387,Z1182,(R u107 Z2252 107),Z3546⟩,⟨(R u79 Z543 79),(R u85 Z1484 85),Z2594,Z3929⟩,⟨Z777,(R Z1654 u92 92),Z2806,Z4063⟩⟩,⟨⟨(R u1 Z92 1),(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u63 Z3231 63)⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),Z2325,Z3645⟩,⟨Z570,(R Z1525 u14 14),Z2644,Z3990⟩,⟨Z830,(R u36 Z1724 36),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1083 21),(R u121 Z2109 121),Z3326⟩,⟨Z473,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3767⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),Z2682,Z4014⟩,⟨Z922,(R Z1791 u43 43),(R u121 Z2943 121),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z968,(R u101 Z1901 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z293 78),(R Z1154 u151 151),(R u107 Z2201 107),Z3496⟩,⟨(R u78 Z503 78),(R Z1391 u92 92),(R (R Z2562 u58 58) u178 178),Z3912⟩,⟨(R u79 Z761 79),Z1614,(R u56 Z2768 56),Z4044⟩⟩,⟨⟨(R u65 Z64 65),Z1034,Z1957,Z3192⟩,⟨Z400,(R Z1203 u20 20),(R (R Z2275 u100 100) u112 112),Z3598⟩,⟨(R u107 Z547 107),(R u85 Z1493 85),(R (R Z2616 u59 59) u179 179),Z3935⟩,⟨(R u48 Z797 48),(R Z1658 u92 92),(R u63 (R u56 Z2814 56) 63),Z4071⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1064 85),(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),Z2335,Z3663⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1532 78),(R u56 Z2648 56),Z3996⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,(R u57 Z2926 57),Z4098⟩⟩,⟨⟨Z172,(R u85 Z1107 85),Z2126,Z3412⟩,⟨(R Z480 u14 14),(R (R Z1337 u92 92) u122 122),(R u63 (R u48 Z2390 48) 63),Z3816⟩,⟨(R u78 Z698 78),Z1558,(R (R Z2698 u100 100) u120 120),(R Z4020 u20 20)⟩,⟨Z926,(R u107 Z1811 107),(R u121 (R u107 Z3028 107) 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z972,(R u37 Z1911 37),(R u121 Z3150 121)⟩,⟨(R u79 Z335 79),(R u85 Z1159 85),(R u107 Z2211 107),Z3506⟩,⟨Z512,(R u21 Z1452 21),(R (R Z2567 u58 58) u178 178),Z3920⟩,⟨(R u79 Z766 79),(R (R Z1630 u64 64) u160 160),Z2778,Z4050⟩⟩,⟨⟨(R u65 Z68 65),(R Z1039 u92 92),(R u37 Z1972 37),Z3200⟩,⟨Z404,Z1219,(R u37 Z2287 37),Z3608⟩,⟨(R u107 Z554 107),Z1504,Z2630,(R Z3982 u20 20)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 (R u1 Z1677 1) 37),(R u63 Z2826 63),Z4076⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1069 85),(R u57 Z2070 57),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨(R u65 Z446 65),(R u121 Z1280 121),Z2346,Z3670⟩,⟨Z613,(R u78 Z1538 78),(R u56 (R u36 Z2653 36) 56),Z4004⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R u121 Z2935 121),Z4117⟩⟩,⟨⟨Z179,(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3424⟩,⟨Z488,Z1341,(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3866⟩,⟨(R u78 Z706 78),(R u63 Z1571 63),(R u37 (R u21 Z2716 21) 37),(R Z4027 u20 20)⟩,⟨Z930,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 (R u107 Z3041 107) 121),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z936,(R u101 Z1890 101),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u78 Z284 78),(R u21 Z1131 21),(R Z2164 u122 122),Z3447⟩,⟨(R u78 Z496 78),Z1379,(R u57 Z2490 57),Z3901⟩,⟨(R u78 Z718 78),(R u79 Z1585 79),(R u101 (R u85 Z2745 85) 101),Z4034⟩⟩,⟨⟨(R u1 Z38 1),Z985,(R u101 Z1935 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z370,(R u85 Z1170 85),(R u107 Z2220 107),Z3524⟩,⟨(R u79 Z539 79),(R Z1470 u157 157),(R Z2591 u122 122),Z3925⟩,⟨(R u79 Z774 79),Z1646,(R Z2800 u120 120),Z4059⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R u101 Z1995 101),(R Z3210 u122 122)⟩,⟨(R u1 Z414 1),Z1235,(R u101 Z2311 101),Z3641⟩,⟨Z565,Z1518,Z2641,Z3987⟩,⟨(R u78 Z815 78),(R u101 (R u65 Z1704 65) 101),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4088⟩⟩,⟨⟨Z141,(R u21 Z1078 21),(R u121 Z2100 121),Z3322⟩,⟨Z462,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2372,Z3747⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1543 78),(R u56 (R u36 Z2664 36) 56),Z4011⟩,⟨(R Z906 u20 20),Z1765,(R u121 Z2940 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z957 u20 20),(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z289,(R u21 Z1142 21),(R Z2169 u122 122),Z3489⟩,⟨Z500,(R Z1388 u92 92),Z2548,Z3907⟩,⟨(R u78 Z722 78),(R Z1601 u127 127),(R u56 Z2765 56),Z4039⟩⟩,⟨⟨(R u1 Z45 1),Z1022,(R u101 Z1939 101),Z3186⟩,⟨Z389,(R u56 Z1191 56),(R u107 Z2253 107),Z3547⟩,⟨(R u79 Z544 79),(R u85 Z1487 85),Z2610,Z3932⟩,⟨Z794,(R Z1655 u92 92),(R u63 (R u56 Z2811 56) 63),Z4065⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),(R u101 Z1999 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R u57 Z1248 57),Z2329,Z3649⟩,⟨Z576,Z1527,Z2645,Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1725 36),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1085 21),Z2117,Z3327⟩,⟨Z474,Z1319,(R Z2376 u112 112),Z3769⟩,⟨(R u78 Z651 78),Z1553,Z2688,(R Z4017 u20 20)⟩,⟨Z923,(R u107 Z1808 107),(R u121 Z2944 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z969,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z296 u69 69),(R u85 Z1156 85),(R u107 Z2202 107),Z3500⟩,⟨(R u78 Z504 78),(R Z1392 u92 92),(R (R Z2563 u58 58) u178 178),Z3913⟩,⟨(R u79 Z763 79),Z1620,(R u56 Z2769 56),Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R Z1036 u92 92),Z1958,Z3193⟩,⟨Z401,Z1213,Z2276,Z3602⟩,⟨(R u107 Z548 107),Z1496,(R (R Z2618 u59 59) u179 179),Z3937⟩,⟨(R (R Z798 u14 14) u15 15),Z1659,(R u63 (R u56 Z2815 56) 63),Z4072⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1065 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3303⟩,⟨(R u65 Z440 65),(R u121 Z1271 121),(R u48 Z2340 48),Z3665⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1533,Z2649,Z4001⟩,⟨(R u85 (R u65 Z862 65) 85),Z1732,(R u57 Z2927 57),Z4099⟩⟩,⟨⟨Z173,(R u85 Z1108 85),Z2135,Z3415⟩,⟨(R Z481 u14 14),(R (R Z1338 u92 92) u122 122),(R u107 (R u79 Z2421 79) 107),Z3817⟩,⟨(R u78 Z702 78),(R u63 Z1560 63),(R (R Z2699 u100 100) u120 120),(R Z4021 u20 20)⟩,⟨Z927,(R Z1814 u100 100),(R u121 Z3029 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z980,(R u37 Z1913 37),(R Z3155 u127 127)⟩,⟨(R u79 Z343 79),(R u85 Z1166 85),(R u107 Z2214 107),Z3517⟩,⟨Z515,(R u21 Z1455 21),Z2580,Z3921⟩,⟨(R u79 Z767 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2796,Z4052⟩⟩,⟨⟨(R u65 Z69 65),(R Z1040 u92 92),(R u101 Z1985 101),(R Z3205 u122 122)⟩,⟨Z405,Z1220,(R u37 Z2290 37),Z3612⟩,⟨(R u79 Z555 79),Z1507,Z2632,Z3983⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1678 1) 37),Z2851,Z4077⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1073 85),(R u57 Z2074 57),Z3317⟩,⟨(R u65 Z447 65),Z1282,(R Z2354 u14 14),Z3697⟩,⟨(R Z614 u92 92),Z1539,(R u36 Z2655 36),Z4005⟩,⟨Z883,Z1757,(R u121 Z2936 121),Z4118⟩⟩,⟨⟨Z181,(R u85 Z1112 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3425⟩,⟨Z489,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3868⟩,⟨(R u78 Z707 78),(R Z1574 u15 15),(R u37 (R u21 Z2719 21) 37),(R Z4028 u20 20)⟩,⟨Z931,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3052,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z953,(R u101 Z1891 101),(R (R Z3102 u92 92) u122 122)⟩,⟨Z285,(R u21 Z1133 21),(R Z2166 u122 122),Z3470⟩,⟨(R u78 Z497 78),Z1381,Z2511,Z3902⟩,⟨(R u78 Z719 78),(R u79 Z1587 79),(R u101 (R u85 Z2746 85) 101),Z4035⟩⟩,⟨⟨(R u1 Z39 1),Z988,(R u101 Z1936 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z385,(R u85 Z1171 85),(R u107 Z2221 107),Z3525⟩,⟨Z541,(R u85 Z1475 85),(R Z2592 u122 122),Z3926⟩,⟨(R u79 Z775 79),Z1652,(R Z2802 u120 120),Z4060⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1050 21),(R u101 Z1996 101),(R u63 Z3225 63)⟩,⟨(R u1 Z415 1),(R u57 Z1239 57),(R u101 Z2316 101),Z3642⟩,⟨Z566,(R Z1521 u14 14),Z2642,Z3988⟩,⟨(R u78 Z817 78),Z1712,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1080 21),(R u121 (R u107 Z2102 107) 121),Z3323⟩,⟨Z463,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3756⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,Z2675,Z4012⟩,⟨Z920,(R u36 Z1771 36),(R u121 Z2941 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z959 u20 20),(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨(R u78 Z290 78),(R u21 Z1143 21),(R u107 Z2198 107),Z3491⟩,⟨Z501,(R Z1389 u92 92),Z2551,Z3910⟩,⟨(R u78 Z723 78),Z1606,(R u56 Z2766 56),Z4042⟩⟩,⟨⟨(R u65 Z62 65),Z1028,(R u101 Z1940 101),Z3187⟩,⟨Z392,(R u56 Z1197 56),(R u107 Z2259 107),Z3550⟩,⟨(R u107 (R u79 Z545 79) 107),(R u85 Z1488 85),Z2613,Z3933⟩,⟨(R u48 Z795 48),Z1656,(R u56 Z2812 56),Z4066⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1061 85),(R u101 Z2000 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u57 Z1251 57),(R u48 Z2330 48),Z3651⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2646,Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1726 36),(R u57 Z2924 57),Z4094⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1103 85),Z2122,Z3328⟩,⟨Z475,Z1331,Z2382,Z3773⟩,⟨(R u78 Z654 78),Z1554,(R (R Z2694 u100 100) u120 120),(R Z4018 u20 20)⟩,⟨Z924,(R u107 Z1809 107),(R (R u121 Z2945 121) u122 122),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z970,Z1905,(R u121 Z3137 121)⟩,⟨(R u79 Z331 79),(R u85 Z1157 85),(R u107 Z2203 107),Z3501⟩,⟨Z505,Z1393,(R (R Z2565 u58 58) u178 178),Z3915⟩,⟨(R u79 Z764 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2770,Z4047⟩⟩,⟨⟨(R u65 Z66 65),(R Z1037 u92 92),(R u37 Z1969 37),Z3198⟩,⟨Z402,Z1214,(R u37 Z2278 37),Z3603⟩,⟨(R u79 Z550 79),Z1500,(R (R Z2619 u59 59) u179 179),Z3938⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 (R u1 Z1666 1) 37),(R u63 Z2823 63),Z4073⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1066 85),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨(R u65 Z441 65),(R u121 Z1274 121),(R u48 Z2341 48),Z3666⟩,⟨Z606,(R u78 Z1536 78),(R u36 Z2650 36),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),Z1737,(R u57 Z2928 57),Z4100⟩⟩,⟨⟨Z175,(R u85 Z1109 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3417⟩,⟨(R Z484 u14 14),(R Z1339 u122 122),(R u107 (R u79 Z2426 79) 107),Z3823⟩,⟨(R u78 Z703 78),(R u63 Z1562 63),Z2700,(R Z4023 u20 20)⟩,⟨Z928,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R u121 (R u107 Z3039 107) 121),Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z981,(R u101 Z1932 101),Z3158⟩,⟨(R u79 Z344 79),(R u85 Z1167 85),(R u107 Z2217 107),Z3519⟩,⟨Z520,(R u21 Z1456 21),Z2586,(R Z3922 u20 20)⟩,⟨(R u79 Z771 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2797,Z4054⟩⟩,⟨⟨(R u65 Z70 65),(R Z1041 u92 92),(R u101 Z1986 101),(R Z3206 u122 122)⟩,⟨Z406,Z1222,(R u37 Z2291 37),Z3613⟩,⟨(R u107 (R u79 Z556 79) 107),Z1511,Z2633,Z3984⟩,⟨(R u79 Z809 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2854 u120 120) u127 127),Z4081⟩⟩,⟨⟨(R u65 Z129 65),(R u85 (R Z1075 u69 69) 85),(R Z2086 u43 43),Z3318⟩,⟨(R u65 Z449 65),Z1288,Z2361,Z3703⟩,⟨(R Z615 u92 92),(R u78 Z1540 78),(R u56 Z2658 56),Z4006⟩,⟨Z901,Z1758,(R u121 Z2937 121),Z4119⟩⟩,⟨⟨Z184,Z1128,Z2154,Z3427⟩,⟨(R u78 Z491 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3895⟩,⟨(R u78 Z710 78),Z1580,(R u37 (R u21 Z2720 21) 37),(R Z4029 u20 20)⟩,⟨Z932,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),Z3095,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z954,(R u101 Z1892 101),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u78 Z287 78),(R u21 Z1140 21),(R Z2167 u122 122),Z3475⟩,⟨(R u78 Z498 78),Z1384,(R u121 Z2516 121),Z3903⟩,⟨(R u78 Z720 78),(R u79 Z1591 79),Z2753,Z4036⟩⟩,⟨⟨(R u1 Z43 1),Z1016,(R u101 Z1937 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z386,Z1180,(R u107 Z2222 107),Z3545⟩,⟨(R u107 Z542 107),(R u85 Z1482 85),(R Z2593 u122 122),Z3927⟩,⟨(R u79 Z776 79),(R Z1653 u92 92),(R Z2803 u120 120),Z4062⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1053 21),(R u101 Z1997 101),(R u63 Z3226 63)⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),(R u101 Z2322 101),Z3644⟩,⟨Z567,(R Z1524 u14 14),Z2643,Z3989⟩,⟨Z820,(R u36 Z1723 36),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1081 21),(R u121 (R u107 Z2106 107) 121),Z3325⟩,⟨Z469,(R (R Z1313 u58 58) u154 154),(R u78 Z2374 78),Z3765⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),Z2677,Z4013⟩,⟨Z921,(R u36 Z1775 36),(R u121 Z2942 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z967,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨(R u78 Z291 78),(R u21 Z1144 21),(R u107 Z2200 107),Z3495⟩,⟨(R u78 Z502 78),(R Z1390 u92 92),Z2560,Z3911⟩,⟨(R u79 Z760 79),Z1608,(R u56 Z2767 56),Z4043⟩⟩,⟨⟨(R u65 Z63 65),Z1031,(R u101 Z1941 101),Z3188⟩,⟨Z397,(R u56 Z1202 56),Z2265,Z3551⟩,⟨Z546,(R u85 Z1490 85),(R (R Z2615 u59 59) u179 179),Z3934⟩,⟨(R u48 Z796 48),(R Z1657 u92 92),(R u56 Z2813 56),Z4068⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1062 85),Z2009,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u121 Z1265 121),(R u48 Z2332 48),Z3661⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1530,Z2647,Z3995⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1727 36),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1106 85),Z2124,Z3352⟩,⟨Z479,(R (R Z1336 u92 92) u122 122),(R u63 (R u48 Z2385 48) 63),Z3774⟩,⟨(R u79 Z656 79),(R u63 Z1557 63),(R (R Z2696 u100 100) u120 120),(R Z4019 u20 20)⟩,⟨Z925,Z1810,(R u121 Z3027 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z971,(R u37 Z1910 37),(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R u85 Z1158 85),(R u107 Z2205 107),Z3505⟩,⟨Z509,(R u21 Z1449 21),(R (R Z2566 u58 58) u178 178),Z3916⟩,⟨(R u79 Z765 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2771,Z4048⟩⟩,⟨⟨(R u65 Z67 65),Z1038,(R u37 Z1970 37),Z3199⟩,⟨Z403,Z1216,(R u37 Z2281 37),Z3604⟩,⟨(R u107 (R u79 Z551 79) 107),Z1501,(R (R Z2620 u59 59) u179 179),(R Z3981 u20 20)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 (R u1 Z1672 1) 37),(R u63 Z2824 63),Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1068 85),Z2064,(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R u48 Z2343 48),Z3668⟩,⟨(R Z612 u92 92),Z1537,(R u56 Z2652 56),Z4003⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4116⟩⟩,⟨⟨Z178,(R u85 Z1110 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3422⟩,⟨(R u78 Z486 78),(R (R Z1340 u92 92) u122 122),(R u48 Z2439 48),Z3854⟩,⟨(R u78 Z704 78),(R u63 Z1566 63),(R u37 (R u21 Z2710 21) 37),(R Z4026 u20 20)⟩,⟨Z929,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R u121 Z3040 121),Z4157⟩⟩⟩,⟨⟨⟨Z35,Z982,(R u101 Z1933 101),Z3166⟩,⟨(R Z349 u69 69),(R u85 Z1168 85),(R u107 Z2218 107),Z3521⟩,⟨(R (R Z534 u15 15) u43 43),(R u21 Z1458 21),(R Z2588 u122 122),Z3923⟩,⟨(R u79 Z772 79),Z1634,Z2798,Z4057⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1044 21),(R u101 Z1987 101),(R Z3207 u122 122)⟩,⟨(R u1 Z408 1),Z1225,(R u101 Z2304 101),Z3632⟩,⟨(R u107 (R u79 Z557 79) 107),Z1513,Z2636,Z3985⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u120 120) u127 127),Z4082⟩⟩,⟨⟨(R u65 Z130 65),Z1076,(R u121 (R u107 Z2093 107) 121),Z3319⟩,⟨Z455,Z1294,(R u78 Z2362 78),Z3742⟩,⟨(R Z616 u92 92),Z1541,(R u56 (R u36 Z2659 36) 56),Z4007⟩,⟨Z903,(R Z1760 u100 100),(R u121 Z2938 121),Z4121⟩⟩,⟨⟨(R Z189 u100 100),Z1129,Z2156,Z3428⟩,⟨(R u78 Z492 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3899⟩,⟨(R u78 Z715 78),(R u79 Z1582 79),(R u101 (R u85 Z2736 85) 101),(R Z4031 u20 20)⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),(R Z3099 u122 122),Z933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
