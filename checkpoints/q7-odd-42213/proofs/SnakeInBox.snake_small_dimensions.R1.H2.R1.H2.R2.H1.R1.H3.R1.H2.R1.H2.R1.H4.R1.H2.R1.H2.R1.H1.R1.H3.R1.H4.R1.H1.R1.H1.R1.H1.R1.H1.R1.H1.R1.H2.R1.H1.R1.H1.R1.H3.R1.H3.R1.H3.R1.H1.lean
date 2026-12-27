import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2728202 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4094074917) (lf 1761367) (lf 3195179)) (node (lf 1187857) (lf 106115557187765) (lf 15101321435) (lf 3359079)) (node (lf 1466531) (lf 565315) (lf 1925347) (lf 16644374568)) (node (lf 4094042157) (lf 5167947789) (lf 16980599003) (lf 4094042157))) (node (node (lf 9463472261) (lf 105015642742935) (lf 136904298930391) (lf 3424567)) (node (lf 434205) (lf 7084401006900703232156) (lf 53332690051153) (lf 3187075)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 69826438291503) (lf 117660629778496)) (node (lf 4228259887) (lf 7449731143) (lf 139104060407996) (lf 4228259887))) (node (node (lf 13355901063) (lf 864792845495992488) (lf 53332555816989) (lf 3293509)) (node (lf 12550627475) (lf 12953575611) (lf 1876069) (lf 16644177936)) (node (lf 127005875298439) (lf 127008023044231) (lf 15973843152) (lf 15034024032)) (node (lf 35737416605737) (lf 123709085573321) (lf 3252619) (lf 35737416605737))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 16980353229) (lf 3539287)) (node (lf 855771900466610318) (lf 35738356260913) (lf 13208364209916567371846) (lf 1597603)) (node (lf 101716705222821) (lf 745549) (lf 1859795) (lf 139653010145376)) (node (lf 12953460905) (lf 5839151123) (lf 3375385) (lf 12953460905)))) (node (node (node (lf 1597573) (lf 103366442524850) (lf 188022797295686) (lf 3326251)) (node (lf 10035389090457605734408) (lf 139100906021045) (lf 140202833862863) (lf 3539303)) (node (lf 55528357437477) (lf 1614019) (lf 68726792429613) (lf 117659824472116)) (node (lf 7315365933) (lf 15906513101) (lf 16846119099) (lf 7315365933))) (node (node (lf 13221601413) (lf 855785096552431766) (lf 16711885001) (lf 3522875)) (node (lf 14429642899) (lf 1564735) (lf 193520556802128) (lf 3416479)) (node (lf 56628540153895) (lf 56630687948871) (lf 16040911055) (lf 16644571200)) (node (lf 7449600047) (lf 14966989007) (lf 1720444884831944766) (lf 7449600047))) (node (node (lf 1140924423) (lf 1116998273120764072) (lf 68725987057693) (lf 3195211)) (node (lf 121508719730843) (lf 140200686117047) (lf 13134550210374361710628) (lf 13087506460)) (node (lf 22542605918217) (lf 119310502125765) (lf 15973613744) (lf 1925320)) (node (lf 11215908654132681342992) (lf 14027448465) (lf 3350935) (lf 11215908654132681342992))) (node (node (lf 112711552966797) (lf 68723839311931) (lf 9298167940976811278492) (lf 3293535)) (node (lf 10805813393) (lf 175926223011888) (lf 127008828350631) (lf 15033720928)) (node (lf 828759099802157192) (lf 1679555) (lf 2040024) (lf 15772467302)) (node (lf 1466419) (lf 1728659) (lf 3490073) (lf 1466419)))) (node (node (node (lf 1335443) (lf 1499191) (lf 999917878962176150) (lf 3375413)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 14967070935) (lf 3285391)) (node (lf 99517413531813) (lf 1613893) (lf 15906676941) (lf 139650057355316)) (node (lf 12684992677) (lf 15906611405) (lf 1711436586065690684) (lf 12684992677))) (node (node (lf 4764803079) (lf 136901614297269) (lf 104576584825608357357961242) (lf 3375425)) (node (lf 14429905047) (lf 69823350956087) (lf 1013431976714764448) (lf 3359103)) (node (lf 100617059377319) (lf 118211393167559) (lf 16040714415) (lf 14362894422)) (node (lf 12819226791) (lf 13893165199) (lf 140204511707326) (lf 12819226791))) (node (node (lf 2751602697) (lf 94905178124558541550665754) (lf 123709890977949) (lf 3342667)) (node (lf 990895282651873420) (lf 12819325111) (lf 130307497435301) (lf 15771861020)) (node (lf 10920688686960707141640) (lf 119310502109321) (lf 1007667) (lf 123159664394326)) (node (lf 106114751783057) (lf 15101206733) (lf 3383707) (lf 106114751783057))) (node (node (lf 1216014783430647814) (lf 35738221977629) (lf 53332690001999) (lf 3440993)) (node (lf 15100813457) (lf 106115557171377) (lf 127008761233574) (lf 2031651)) (node (lf 1433773) (lf 1925327) (lf 2056315) (lf 16912449643)) (node (lf 3959873587) (lf 14832836819) (lf 3178789) (lf 3959873587)))) (node (node (node (lf 73733) (lf 170428463505446) (lf 15101272279) (lf 3506485)) (node (lf 945853788618670227) (lf 103915996946589) (lf 17114587351) (lf 3391859)) (node (lf 125906229502117) (lf 112713432342661) (lf 15906480301) (lf 15772074038)) (node (lf 15906218125) (lf 5436465223) (lf 139105000063196) (lf 15906218125))) (node (node (lf 13355786375) (lf 106115288703145) (lf 16846119067) (lf 3506497)) (node (lf 10537361555) (lf 11732417495893935570990) (lf 1859683) (lf 3506559)) (node (lf 127005875314855) (lf 118210990497927) (lf 9372022478413690945710) (lf 2031811)) (node (lf 16040452239) (lf 1712209) (lf 3162371) (lf 16040452239))) (node (node (lf 110510650499205) (lf 16845873339) (lf 15101305037) (lf 3408215)) (node (lf 14966595735) (lf 140200551833775) (lf 129757741613220) (lf 11275624488)) (node (lf 10920940892388331913224) (lf 936859236700815496) (lf 1666398938913718322) (lf 16644751446)) (node (lf 97318390276241) (lf 15101206673) (lf 3326223) (lf 97318390276241))) (node (node (lf 11745222791) (lf 68723839311901) (lf 69825364418639) (lf 3375461)) (node (lf 303139) (lf 869299194305118368) (lf 909419) (lf 100066832859176)) (node (lf 1925307) (lf 6241787981) (lf 8523833435) (lf 17047683198)) (node (lf 12148170899) (lf 14765719762) (lf 3424553) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3244331)) (node (lf 44533509398537) (lf 106115557187741) (lf 123710025162959) (lf 3408231)) (node (lf 1859747) (lf 581699) (lf 2056427) (lf 105565196386356)) (node (lf 7315267629) (lf 7315628109) (lf 16980598971) (lf 7315267629))) (node (node (lf 11074084997) (lf 855785096552530086) (lf 136903762043081) (lf 3473719)) (node (lf 434181) (lf 9298023808194401697964) (lf 1585320401457348688) (lf 3219847)) (node (lf 8412526040113556504708) (lf 15369543813) (lf 13503516619794991923246) (lf 123158187999296)) (node (lf 7449485359) (lf 7449862223) (lf 2089087) (lf 7449485359))) (node (node (lf 13356032135) (lf 1116998273120780468) (lf 68725718605853) (lf 3342661)) (node (lf 14698111123) (lf 140200686117051) (lf 59930430971941) (lf 10940022812)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 15973843120) (lf 15302459492)) (node (lf 35737416605713) (lf 14027448521) (lf 3260675) (lf 35737416605713))) (node (node (lf 112710479126669) (lf 1548349) (lf 14832738461) (lf 3359067)) (node (lf 999903581619568790) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 1638435)) (node (lf 6789194545579406164104) (lf 647235) (lf 1859763) (lf 15772450916)) (node (lf 11879653521) (lf 6107586579) (lf 3408153) (lf 11879653521)))) (node (node (node (lf 1204359) (lf 101167217918116) (lf 122610110881943) (lf 3178801)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 15101321423) (lf 3309933)) (node (lf 55528894308389) (lf 1630403) (lf 13429720636300764741676) (lf 12080472116)) (node (lf 11879686309) (lf 14832738501) (lf 2072701) (lf 11879686309))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 1117015867454570696) (lf 3211583)) (node (lf 118209782145171) (lf 35738356244535) (lf 123710025179345) (lf 3441021)) (node (lf 56627600613383) (lf 47834057990151) (lf 16040911023) (lf 1638467)) (node (lf 11879702695) (lf 16040730831) (lf 1720444884026638398) (lf 11879702695))) (node (node (lf 2751537159) (lf 4228358203) (lf 68725718491165) (lf 3244363)) (node (lf 846764701413228684) (lf 12953575599) (lf 13134568224772871192612) (lf 13423050780)) (node (lf 26940786647049) (lf 110514274869385) (lf 15839396016) (lf 2031816)) (node (lf 106114751783081) (lf 123709085556937) (lf 3449251) (lf 106114751783081))) (node (node (lf 918828891648401540) (lf 68723570860085) (lf 1826911) (lf 3318163)) (node (lf 12953329821) (lf 106115691421881) (lf 131407143297191) (lf 15302156388)) (node (lf 483373) (lf 1925325) (lf 2039992) (lf 16644882534)) (node (lf 3691421747) (lf 14698602707) (lf 3522841) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 1396149973036711974) (lf 972895731106496662) (lf 3391797)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 17114587355) (lf 3309935)) (node (lf 99517145063557) (lf 1459208065340948484) (lf 15906676909) (lf 105565330604086)) (node (lf 11611185293) (lf 14832738445) (lf 1711436586065559612) (lf 11611185293))) (node (node (lf 4765048839) (lf 106115288719529) (lf 14967087323) (lf 3408193)) (node (lf 118209782145159) (lf 69823350956079) (lf 1013431976714698912) (lf 3383707)) (node (lf 96218610196615) (lf 127007486189767) (lf 140203773452495) (lf 15033983072)) (node (lf 11745419407) (lf 16040845519) (lf 140204511576254) (lf 11745419407))) (node (node (lf 9740061023700435124228) (lf 12819341499) (lf 16980353243) (lf 3178833)) (node (lf 990895282853224588) (lf 140200551866551) (lf 129757741859012) (lf 16644276252)) (node (lf 10920940892388331929636) (lf 119311039013001) (lf 811091) (lf 126458199326806)) (node (lf 12953460911) (lf 14027432081) (lf 3178761) (lf 12953460911))) (node (node (lf 9731956871) (lf 68723839311925) (lf 69825498701911) (lf 3490145)) (node (lf 15101075617) (lf 106115557171361) (lf 130857387475110) (lf 2031779)) (node (lf 1925293) (lf 1053962173398220994) (lf 8523849851) (lf 16913358972)) (node (lf 3691405331) (lf 14564352197) (lf 3309863) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 101717107957927) (lf 14564384969) (lf 3522869)) (node (lf 237587) (lf 139100905971885) (lf 17114587343) (lf 3539315)) (node (lf 125905692565637) (lf 15369576645) (lf 9298226494919463764140) (lf 16644489270)) (node (lf 8707709976289488437388) (lf 6376005711) (lf 139105000063164) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 136902151184565) (lf 9224371956933029675162) (lf 3522881)) (node (lf 12550643867) (lf 11732696719620923932718) (lf 6913040483) (lf 3539327)) (node (lf 127004935774343) (lf 127007083520135) (lf 16040960209) (lf 16913031292)) (node (lf 1450033) (lf 53331750412305) (lf 3187075) (lf 1450033))) (node (node (lf 110512261111941) (lf 16845889723) (lf 16980386013) (lf 3424599)) (node (lf 12819112079) (lf 17114325175) (lf 1892455) (lf 12080930868)) (node (lf 101716168335525) (lf 972888033719779464) (lf 2056419) (lf 15772418144)) (node (lf 11879686313) (lf 8265082710607389065360) (lf 3457297) (lf 11879686313))) (node (node (lf 13892706439) (lf 68723570810925) (lf 12913153249393756520526) (lf 3391845)) (node (lf 319523) (lf 869299194305052832) (lf 1007723) (lf 13423149096)) (node (lf 1053944579064430754) (lf 7315529805) (lf 8523833403) (lf 1053944579064430754)) (node (lf 12550856883) (lf 14497235140) (lf 3457321) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 103916265447589) (lf 188022797295698) (lf 3260715)) (node (lf 10035389090457605750796) (lf 139101174472891) (lf 140202833862871) (lf 3424615)) (node (lf 1351717) (lf 680003) (lf 1941613) (lf 13087703092)) (node (lf 3020201997) (lf 14027432133) (lf 17114816731) (lf 3020201997))) (node (node (lf 13221568645) (lf 855785096552530070) (lf 15101272265) (lf 3506487)) (node (lf 1243022086335774724) (lf 9298023808194401632412) (lf 193520556818524) (lf 3375485)) (node (lf 1368103) (lf 8412634141899923931268) (lf 13503584176538449985582) (lf 12885778496)) (node (lf 4228243495) (lf 7449731087) (lf 1720444884832075870) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 1116994424628740264) (lf 68725987057741) (lf 3227975)) (node (lf 6241624093) (lf 106115691372719) (lf 13134568226422340206660) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 130857723101360) (lf 15436677222)) (node (lf 35737416572945) (lf 114912858284177) (lf 3293443) (lf 35737416572945))) (node (node (lf 112711552868493) (lf 35738222026805) (lf 16980353181) (lf 3277149)) (node (lf 999903581619536014) (lf 175926223028284) (lf 13208337187768711561254) (lf 1638563)) (node (lf 828759099802173604) (lf 12175328519692063703106) (lf 1728691) (lf 16644866148)) (node (lf 12953460881) (lf 1761491) (lf 3424537) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 103366241173668) (lf 122609976533143) (lf 3211569)) (node (lf 7674566190327676371080) (lf 106115557138605) (lf 17114603743) (lf 3342701)) (node (lf 55528088969221) (lf 1728707) (lf 13429788191944845393964) (lf 15772057652)) (node (lf 12685025453) (lf 15906480325) (lf 68726792364093) (lf 12685025453))) (node (node (lf 882795696314450053) (lf 106115288719541) (lf 6376104027) (lf 3277119)) (node (lf 12282159239) (lf 69823350956091) (lf 1013431976714764496) (lf 3506557)) (node (lf 56628540137479) (lf 56630687883271) (lf 17114718415) (lf 1638595)) (node (lf 12819243183) (lf 14966972615) (lf 14093884496544365527102) (lf 12819243183))) (node (node (lf 1140924421) (lf 4094124083) (lf 12839492372788972978204) (lf 3260747)) (node (lf 990879889489084556) (lf 140200686117039) (lf 13134568226422339960868) (lf 117658213859356)) (node (lf 57727112224777) (lf 119311039013063) (lf 1007715) (lf 16913072252)) (node (lf 97318524493969) (lf 14027432137) (lf 3514795) (lf 97318524493969))) (node (node (lf 918828892453732493) (lf 68723570860061) (lf 53332690034775) (lf 3375457)) (node (lf 15100813469) (lf 106115691389105) (lf 130857387704518) (lf 15436374118)) (node (lf 876591) (lf 1695939) (lf 16711876792) (lf 2031723)) (node (lf 3959857203) (lf 14430134419) (lf 3293467) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 170428463505458) (lf 999917878962077846) (lf 3424565)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 140202699579599) (lf 3342703)) (node (lf 125906229469349) (lf 13758963909) (lf 16980484301) (lf 13423263798)) (node (lf 15906218149) (lf 15906480269) (lf 14020088513050138345532) (lf 15906218149))) (node (node (lf 10134560903) (lf 136902151184567) (lf 16846135515) (lf 3440961)) (node (lf 2293768) (lf 69823216705591) (lf 1013431976446263456) (lf 3408255)) (node (lf 127005338443943) (lf 113812943986823) (lf 140203773452463) (lf 15301640259)) (node (lf 16040452263) (lf 14966972559) (lf 140203706269886) (lf 16040452263))) (node (node (lf 110510650499207) (lf 12685107379) (lf 14832853149) (lf 3211601)) (node (lf 12819112091) (lf 17114325179) (lf 129757741858980) (lf 138548935098396)) (node (lf 10920940888539839889416) (lf 972891882211819716) (lf 811059) (lf 14362173526)) (node (lf 11879702673) (lf 15101206729) (lf 3211529) (lf 11879702673))) (node (node (lf 11745239183) (lf 35738221912093) (lf 69825498701903) (lf 3514795)) (node (lf 106113677893777) (lf 7121298999747529801888) (lf 57731273498665) (lf 16912769148)) (node (lf 1532079) (lf 1679437) (lf 8389615707) (lf 17047576702)) (node (lf 12282405043) (lf 14832836805) (lf 3375401) (lf 12282405043)))) (node (node (node (lf 303109) (lf 105015777091751) (lf 16711885015) (lf 3359031)) (node (lf 434195) (lf 139100905971869) (lf 9371954918371161194702) (lf 3252619)) (node (lf 125906229436549) (lf 13490495621) (lf 1957999) (lf 13087801408)) (node (lf 1433647) (lf 7449747535) (lf 139104999932092) (lf 1433647))) (node (node (lf 13355835527) (lf 136901614280873) (lf 1810525) (lf 3547567)) (node (lf 14698127515) (lf 11732696719070832541742) (lf 15504023779) (lf 13422952464)) (node (lf 100617059360903) (lf 127008023109831) (lf 16040960177) (lf 17047249022)) (node (lf 35737416622121) (lf 53331750395921) (lf 3195139) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 12550824091) (lf 15101304989) (lf 3473751)) (node (lf 14966595727) (lf 17114325167) (lf 57731273252903) (lf 12215148598)) (node (lf 92919941079177) (lf 972891882211819656) (lf 2056403) (lf 16644833376)) (node (lf 12953460909) (lf 1728595) (lf 3522833) (lf 12953460909))) (node (node (lf 13892968591) (lf 68723570810909) (lf 12913288357382577635406) (lf 3424613)) (node (lf 1351843) (lf 869299194036617376) (lf 1941739) (lf 123156577386536)) (node (lf 1417261) (lf 5436448781) (lf 8255135803) (lf 1417261)) (node (lf 12282388627) (lf 14765670596) (lf 3522857) (lf 12282388627))))) (node (node (node (node (lf 1335429) (lf 846777897163571364) (lf 188022327492678) (lf 3309867)) (node (lf 10035389090457605750792) (lf 103916399665309) (lf 15101321431) (lf 3457383)) (node (lf 29140078370853) (lf 811075) (lf 68726792429645) (lf 13423247412)) (node (lf 7315234853) (lf 14832771277) (lf 17114816699) (lf 7315234853))) (node (node (lf 11074117765) (lf 828762948696850582) (lf 16711950553) (lf 3522871)) (node (lf 12282159251) (lf 9298010295745849426076) (lf 193520556818512) (lf 3391869)) (node (lf 30239724216359) (lf 1630279) (lf 17114718439) (lf 15772155968)) (node (lf 4228243471) (lf 14027448519) (lf 1720444884832075838) (lf 4228243471))) (node (node (lf 1122313) (lf 1116998273120780456) (lf 53332555702301) (lf 3162443)) (node (lf 10478164998020038606860) (lf 12953575607) (lf 13134568226422340206628) (lf 105563585773596)) (node (lf 1384489) (lf 114912455614661) (lf 130857723101360) (lf 1638507)) (node (lf 11215841098488869093392) (lf 15101206735) (lf 3326211) (lf 11215841098488869093392))) (node (node (lf 95118293049477) (lf 35738222026781) (lf 139103053652125) (lf 3211615)) (node (lf 999903581216882830) (lf 175926223028272) (lf 13208364209366475784230) (lf 14362632278)) (node (lf 828759099802173576) (lf 1695949) (lf 137454121795762) (lf 138553766936676)) (node (lf 7084346957107568115856) (lf 1794259) (lf 3473689) (lf 7084346957107568115856)))) (node (node (node (lf 1597575) (lf 103366442524836) (lf 999917878962176198) (lf 3326257)) (node (lf 7674638247921714299016) (lf 106115557138589) (lf 140202699612375) (lf 3211631)) (node (lf 88253503491431971867082756) (lf 1859779) (lf 16980484325) (lf 16644472884)) (node (lf 15906250925) (lf 13758931085) (lf 1711436586065690716) (lf 15906250925))) (node (node (lf 2617319431) (lf 101717107974313) (lf 6376087579) (lf 3350935)) (node (lf 14429642887) (lf 35738356211759) (lf 8302034753247350751392) (lf 3539325)) (node (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 17114718383) (lf 14362001475)) (node (lf 16040468655) (lf 16040714439) (lf 140204511707358) (lf 16040468655))) (node (node (lf 2751537157) (lf 4228341787) (lf 15101305051) (lf 3293515)) (node (lf 990895282853224602) (lf 17114341567) (lf 130307497681061) (lf 123155772080156)) (node (lf 57727649128457) (lf 119311039013061) (lf 1007699) (lf 17047289982)) (node (lf 11879702697) (lf 114912724066449) (lf 3547567) (lf 11879702697))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 69825498701915) (lf 3408225)) (node (lf 12953329809) (lf 106115691389089) (lf 130857387704486) (lf 1925283)) (node (lf 10994736881380318609442) (lf 1794255) (lf 16711876792) (lf 2031851)) (node (lf 3557187603) (lf 14698569875) (lf 3522845) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 170427993702438) (lf 999917328870719638) (lf 3473717)) (node (lf 10403111059) (lf 139101174472861) (lf 14967038159) (lf 3482023)) (node (lf 125905424130181) (lf 125907840344261) (lf 16980484269) (lf 117659958689846)) (node (lf 15906349229) (lf 1695823) (lf 1711436585126035516) (lf 15906349229))) (node (node (lf 11208302727) (lf 136901614297257) (lf 14967070875) (lf 3473729)) (node (lf 1270046982634954770) (lf 69823216672815) (lf 1013430876934635680) (lf 3441023)) (node (lf 100616656707719) (lf 127008023060679) (lf 140203773255855) (lf 2031683)) (node (lf 16040583343) (lf 8781650092566125265038) (lf 1148555359906676926) (lf 16040583343))) (node (node (lf 110512261111943) (lf 12685107355) (lf 139103053766813) (lf 3359063)) (node (lf 12819112087) (lf 12819292335) (lf 125909249589412) (lf 139648446742556)) (node (lf 10920940892388331929608) (lf 7969930299079227113608) (lf 679987) (lf 15772336214)) (node (lf 106114751766697) (lf 14027399313) (lf 3293455) (lf 106114751766697))) (node (node (lf 13892722831) (lf 68723839311917) (lf 69825364451415) (lf 3539297)) (node (lf 123708011454621) (lf 869299194305118384) (lf 893035) (lf 17046986878)) (node (lf 1925295) (lf 5436448837) (lf 8389615675) (lf 16913465468)) (node (lf 12550840499) (lf 120960776290500) (lf 3408169) (lf 12550840499)))) (node (node (node (lf 565253) (lf 101717107859607) (lf 123709622509769) (lf 3408183)) (node (lf 237573) (lf 139100905906333) (lf 1843297) (lf 3449251)) (node (lf 6641602578041397330052) (lf 125907571875973) (lf 69826438291535) (lf 13423345728)) (node (lf 3288719399) (lf 6375989319) (lf 1139548160517701820) (lf 3288719399))) (node (node (lf 11208417415) (lf 136902151184553) (lf 68725987057755) (lf 3227973)) (node (lf 120407060603027) (lf 106115691405495) (lf 8634112179769926238370) (lf 123154966773776)) (node (lf 127005875364007) (lf 118211393151111) (lf 15906513073) (lf 14362935382)) (node (lf 35737416622097) (lf 1513254010252525584) (lf 3227907) (lf 35737416622097))) (node (node (lf 86321394720901) (lf 16845856923) (lf 139103322218653) (lf 3490135)) (node (lf 14966546575) (lf 1581121) (lf 61029808136231) (lf 12886237248)) (node (lf 101716705222823) (lf 972891882211803272) (lf 2056371) (lf 138553498501216)) (node (lf 11879686289) (lf 6107619411) (lf 3277077) (lf 11879686289))) (node (node (lf 927837190414786694) (lf 68723570745373) (lf 140202833862875) (lf 3539301)) (node (lf 1368227) (lf 869298094524989600) (lf 1958123) (lf 15771959336)) (node (lf 3288703013) (lf 7315497029) (lf 17114833147) (lf 3288703013)) (node (lf 1482805) (lf 14765719748) (lf 3162411) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19c62f2869f0ce1 0x16a23bdc1f50449 0xb340bd477d8ae6 0x153c2d442c38586) (w 0x19ee354867a8eff 0x17842e886570811 0xe3c0354781816a 0x1e0e24a840e80d7)) (q (w 0x18723c2c6b30cad 0x1e262f087878d66 0x19bc3c5c6a90d4d 0x1e3e252858f0f1b) (w 0x23c8c507088a 0x13ba3c9c04b009e 0x15742d747958ac6 0x1e661f383f88f2f))) (q (q (w 0x1e6e2d485510429 0x172c2e686b70c4a 0x10122e5c65b0cbe 0x15741fc45cd8aae) (w 0x8523cfc5990f3b 0x15fc2cc47a183d6 0x1e9635986b08f47 0x1e9e24183310829)) (q (w 0x5ea3d4c31d07f5 0x1c1a160c2c10596 0x1c7a3d5c70f0852 0x16723d6c7290852) (w 0x3cc39447af8afe 0x1aa431947b18eba 0x1ed635186488f67 0x1ac43dbc6b30cd9)))) (q (q (q (w 0x1eee16e817a8f73 0x15ba30ac69f0c29 0x1a5c32e47bd847a 0x1edc32b47bf8d0e) (w 0x19ce33a86728f6f 0x1ecc30947c18c72 0x1f1619b84128f87 0xfda3e3c54f0b49)) (q (w 0x15fc2cd47c9862a 0x1f3619c84148f97 0x18c23e7c2b10b51 0x1e1c31847d18d66) (w 0x1f560eb817a8fa7 0x84a3ebc31507fd 0x143c2d047d98c3a 0x1f762af859a8fb7))) (q (q (w 0xd94303866b0c9d 0x7e410447df82de 0x1f8e19c80148fc3 0x18260b785c90c11) (w 0x13223f2c3e507f1 0xa742ce47e78aaa 0x1fae2c1817a8fd3 0xd723f6c46507f1)) (q (w 0x184a1adc35b070a 0x1ce400a47ef8d52 0x14542d047398de6 0xb4c0bd446788ce) (w 0x1ac63e886b085a7 0x15aa3e1c7c305d1 0xc2c3f147d1847a 0x1a0635986808fc7))))) (q (q (q (q (w 0x5ba2bcc5790b51 0x1dfc20246078c0e 0x1fc60f081668eff 0x85a3f9c7d305c9) (w 0x1aaa30ec5d10c3a 0x1a7c35546158c2a 0x1fde30a85928feb 0x1f5a3fcc4350acd)) (q (w 0x1fcc10947fb88c6 0x1ecc35347fd8562 0x12723d9c2e50d4f 0xc6c26b449d886e) (w 0x20062c485668fff 0x9f422487f70405 0x200e21485688fef 0x1a3a402c21d01cd))) (q (q (w 0x1a3e29183650f6a 0x16ba32dc69f0cb5 0x1a7c31048078afe 0x16a410986218d6e) (w 0x202e14d817a9013 0x202a2fcc69f0bf1 0x1e342c9480b8512 0x203e0f58202901b)) (q (w 0x100a408c1f50415 0x7ac109481388e6 0xa2c14f817a902b 0x205e08584c88517) (w 0x171a40cc7b90b51 0x7e404c45c78b92 0xb440c8817a8b93 0x7d43bd820b0412)))) (q (q (q (w 0x20760fd85669037 0x189432fc6750cbd 0x208633684a4903f 0x100c411c6570ba2) (w 0x209e2828540904b 0x12a2414c5730b25 0xee4413478d8f1a 0x20ae1a68548904f)) (q (w 0x20b625287c105c9 0x164a417c51109a5 0x14641b947b38f66 0xc2c2a48543074e) (w 0x1292419c15f1063 0x63c2a0480d901a 0x10742b448358a92 0x150441a851a906f))) (q (q (w 0x5ec419856a9073 0x3fc0a185030b0a 0x20ac2b448338086 0x20ec0af856a9077) (w 0x20cc2d783ad0686 0xc2c0d8814305aa 0x20ce200804301fe 0x20f60d5815f0285)) (q (w 0xd0c2b4856b1056 0xc2c41985b5075a 0x20ce200804301fe 0x20ec0c7834d0a81) (w 0x161c1a1817b0ad2 0x16d42d883ad0a06 0x8742b5483b8616 0x1004419813f1076)))))) (q (q (q (q (q (w 0x20ce275804301fe 0x6ac41dc58702f5 0xeb42a488350b5e 0x1d5c2148343074e) (w 0xc2c4198569106e 0x20ce275804301fe 0xba441fc6a70b21 0x207e40f82169083)) (q (w 0x1522421c1eb0812 0x20ac1a18845874e 0x8d40a181ab108f 0x212602180ff0616) (w 0x6ac423c30b108d 0x212e02180ff0286 0x39c05d80a10d8d 0xe9c1d6883502f6))) (q (q (w 0x1c0c21483430762 0x1c0e2b4830b0e4e 0x15040dd85051081 0x13ac1d385491083) (w 0xd34420882a909b 0x1eac139884d0686 0x1c0c27580430616 0x4fc10e821f0462)) (q (w 0x10c07f85731096 0xd3627585691092 0x8c436b80a10e21 0x6ac0bd81430176) (w 0x1dd407f8549106a 0x50c10f88048e07 0xeb42a487030356 0x10a41a183b1074e)))) (q (q (q (w 0x10c07f830b069a 0x211a1a6c56909d6 0x13ac021834d02be 0x173c2f5434d8ad2) (w 0x20cc41b834c8bd7 0xbf414982c0869b 0x15aa381c0eb05fe 0xee4254434d869a)) (q (w 0x17042df8000900b 0x1f662e887d89057 0x892419c3db0a81 0x8d42b54841858e) (w 0x213621c80989093 0x150c2a483890a35 0x214602880b4909f 0x81a429c6090d29))) (q (q (w 0x173c2fe485583ea 0x189e2e786268bfb 0x186a42bc0bb02f5 0x180c0b745cf8b9e) (w 0x186e2aa82128c07 0xd9242cc54d0989 0xa040bd464b8c96 0xa64143817a90b7)) (q (w 0x50c2c1881c90bb 0x20d40d5815f02f6 0x10ea40ec0ff0a92 0x1614249885f817a) (w 0x218e28784d490c3 0x184e30986a90bc5 0x15aa432c1910411 0x15443e74867847e))))) (q (q (q (q (w 0x21ae31a82e690d3 0x16fe2e085bf0f25 0x2d22e0c5510b51 0x16e400047898f12) (w 0x8c42b545b98b76 0x17442f080b48b77 0x1a5c2fd45d18cae 0x101a32bc5e70bf7)) (q (w 0x140c41d4793903e 0x161424985b69077 0x21be13c82e490db 0x18d42f2c69f0bc9) (w 0x21ce2bf85b090e3 0x212a41ec0ff1079 0x10a41a1484b883a 0x20dc43bc30b10eb))) (q (q (w 0x4fc4254845908a 0x212e2b484eb026a 0xa2c12b81970541 0x159c1f8859d0b32) (w 0x148c156885290f3 0x214e2d285a90352 0x211e20088470ad1 0x20742ae887901cd)) (q (w 0x87410d821f01cf 0xe9c1d680ff0286 0xc2c1a183710762 0x13a421480430802) (w 0x212c0a182310ad2 0x13ac2b5804301fe 0xe9c1d680e6903b 0x57c42340e78762)))) (q (q (q (w 0x15ac2758043103a 0x10c0af88448763 0x20762b5856909d6 0x107443b875701cd) (w 0x8c410f821d0436 0x212c1d8881d0286 0x13a4275804301fe 0x15a2073c56b0ad2)) (q (w 0x39c11a883d108a 0x39e27580430ad6 0x2d210ec32309ad 0x1eca118c2e910e2) (w 0x33a1d8c5730562 0x1edc25344e98172 0xc8c1ff481d8812 0xfa40fe8566907b))) (q (q (w 0x211e05c8098908b 0x1d32425c2d50b6d 0x39e0738333069a 0xc2c2b4883710e9) (w 0x39e02180e7069b 0x104243ac0bd019d 0x9742b3487787ca 0x1ed4333425d84be)) (q (w 0x199e23e825f86ca 0x212a151c2570545 0x6cc03f47b58b0e 0x6ce0e282e880ff) (w 0xa92425c28d10b5 0x1f4c10c485b8322 0x109c2b447d385ce 0x21ee2fe815290f3))))))) (q (q (q (q (q (q (w 0x150a43ec27905d1 0x16b21c4c5490712 0xbf22d6c4e10a9a 0x1d4049487f83a6) (w 0x220e25e84f09103 0x103a3fac7f50cf9 0xfb420948858906 0x2ac39c48878156)) (q (w 0x1af2445c03f1113 0xa4c0bd488d80a2 0x77417f42838506 0x147c29087de911f) (w 0x223e146888e9123 0x19f21e5c3cb096d 0x774160467d8d3e 0x1a1a449c2f905fe))) (q (q (w 0xf1c25a46878d2e 0x225e24384b4912b 0x120e1e384830969 0x82c104825310b5) (w 0x226609f822290b7 0x98244dc3dd080d 0xb24111489d8176 0x21de20c8876913f)) (q (w 0x50a450c0bb019d 0x228e0d88221007e 0x13c2452c50f0b35 0xb0c43f48a78072) (w 0x22a629385ae90ff 0x1ba455c5630415 0x171c000406f872a 0x22b603980928b8f)))) (q (q (q (w 0x88a169c2d905a5 0x6c411348af836a 0x138a458c1f50ef6 0x219410548b38976) (w 0x18ee31e863a90cb 0x1dea40dc8b11035 0x1dc1db477b8592 0x22d641d85b09163)) (q (w 0x82c1fd831b0241 0xdc01d808a916f 0x3cc16082fc9173 0x1a1634f86849177) (w 0x134a34fc45b07f1 0x5ea45ec511062e 0xa9a142c295050a 0x13b2153c17102ea))) (q (q (w 0x15cc2d348bf897a 0x16cc297883a9183 0x9e436548c38b6a 0x1eec46148c58e9a) (w 0x16ca3ddc5270f6a 0x231e41d817b05aa 0x1fa035c02900d5 0x3fc451403b8076)) (q (w 0x14e627f853880ff 0x12fa1a2c30b0689 0xc2c1a144bf861e 0xc9618483248687) (w 0x50a3d3c41f0f4d 0x3fc0a2414381fe 0x146e27e851a828b 0x47a090c0fd0241))))) (q (q (q (q (w 0x3f4091411f81fa 0x1dee116877a8247 0x142a286c4f70a19 0x3ec097450b89ee) (w 0xcbe181832e825f 0x1492087c0f9021d 0xc04189452589f2 0x148e27c85228627)) (q (w 0x20c22b6c2370ad9 0x13e4448483182e6 0x17162e280009123 0x22dec5bd0001) (w 0x17fc0b740018b86 0x17fe300816e8b87 0x9420b7c60502dd 0x191c1b242518c52))) (q (q (w 0x181632483648c03 0xd92314c64d06c9 0x19441b246478c9e 0x10c6331843086cb) (w 0x1562324c6990ab1 0x1acc21845598d36 0x192635486488863 0x17a22edc6970bb5)) (q (w 0x18f42f745e98cea 0x177631e85dc8bdf 0x170a128c63d04a1 0x1a8430045c38d42) (w 0x16f635185bc8c03 0x18122ffc6a30bfd 0x1a7431f46058d46 0x18fe34e86448c7b)))) (q (q (q (w 0x5ba000c6910001 0x1a44314416f8d22 0x175e33585d68c53 0x19022f6c66b0bd9) (w 0x19ac33446418cd6 0x171633585c48c8b 0x1762323c66b0c8d 0x18bc30745d98c5e)) (q (w 0xdb61b680148c1f 0x52186c30d0029 0xc2c00a43098612 0xc3e18780148617) (w 0x521b4c3690029 0x1c7400a462f8e5a 0x193e39d80148c9b 0x52328c73d0029))) (q (q (w 0x1ccc00a46638e62 0x19ae38280148cd3 0xdca00ac6c90029 0x1b841b940138026) (w 0x2600483728ceb 0x19d2007c00f06e5 0x40c25f43738dde 0xc3e081830e897f)) (q (w 0x1932317c6e50c5d 0x1bd4327464d8dbe 0x194637b86508c9f 0x19a2331c6e70cc5) (w 0x1b6c33546698dd2 0x5636180148cd7 0x19d608587e70405 0xffc1f4831d0619)))))) (q (q (q (q (q (w 0x482348c45b07f2 0x1a5e10588650046 0x19d63f7867b0ce9 0x2400780130e71) (w 0x189c10a46998ede 0x1224007469b8d76 0x65c2ce469d88fe 0x219415282088d43)) (q (w 0x892351c55f0b0e 0xc441fd46a985a6 0x1ace23285a08623 0x163a361c7c30405) (w 0x19ec3c584c70a9a 0x16740c787ea8d93 0x15fc2d9418f8b42 0x1bbe0fb82088dc3))) (q (q (w 0x22ca2bcc46f0af1 0x7dc44e47058252 0x3ec07c81528e3b 0xfb4054809881f3) (w 0x2d207dc0b903f2 0x12c2e3472d8bd6 0x1ee42524731809e 0x1cee0f882148e67)) (q (w 0x55c08481270c12 0x7cc10a473d82b2 0x1f0c398873c8f87 0x8b405888408e63) (w 0x129239ec71b03ea 0x8b442a47e788de 0xecc24786988fd7 0x852420c8730dc2)))) (q (q (q (w 0x41410648a38aae 0x232e2c1859c9193 0x1f9a000c0010bbd 0x16fc30145df8882) (w 0xb9c15582af0e5a 0x3e431d82e904ea 0x1e6a07cc09b0bfa 0x1a622dfc40f08d6)) (q (w 0xe442ce47e78716 0xe462bf87cb1082 0x1f223c1c3310f05 0x124434c47c988c2) (w 0x26c2e24491892e 0x1a6422983f89083 0x1244466c40f0662 0x1932467c3e50f92))) (q (q (w 0x1936004800f0026 0x234602f80590129 0xbea456c0551159 0x8b411248d3859e) (w 0x1f3605787cc91ab 0x106c1fc48d78e72 0x106c46748d987ca 0x189c3d2879a91b7)) (q (w 0x1dc23cdc6770cda 0x1dc627b84fb0b22 0xff41c780290649 0x13ec2c7438f81a6) (w 0x164c2ba866691bb 0x23862bb859291bf 0x22b439c426d84da 0xc4426248e391a2))))) (q (q (q (q (w 0xf9419b876b0976 0x115423186988623 0xf9420d83f90f06 0x2a4057873891cb) (w 0x2226059888891cf 0x91a474c51d0a8d 0x23ae107820d03ea 0x182a476c04b0169)) (q (w 0x13320e4c1c90b86 0x180432948ef803e 0xcdc2074601877e 0xc4c2e386428ca7) (w 0x23c6180801f0c87 0x23ce0fa822d0411 0x23d61f2841b0821 0x230a47bc2db0dc1))) (q (q (w 0x8b416482f7051a 0x183e307836491f3 0x23ee0d0819f0431 0x165a46ec4f711b9) (w 0x9a447048fd8302 0x23fe293854491c3 0x163a480c0ef11a5 0x240e283837710b2)) (q (w 0x22ca000c0010149 0x1382052c1a3033e 0x15220cfc39f0746 0x12ec26243a38a4e) (w 0x43608688ee9167 0x20ac332809b0899 0xb02477c64b0c52 0x157c2ce49058a2e)))) (q (q (q (w 0x13e42d24907841a 0x15ec2d444fb89f6 0x149c2da4909855a 0x129c1ce85a49217) (w 0xab4172490d88ea 0x216642c8590921f 0xc2246ac1f511a9 0x163417249118056)) (q (w 0x244e00e81548b1b 0x16da47ec18311f9 0x106c3e249158a4e 0x52410b47c587ca) (w 0x245e29384f28293 0x1932488c0fd1221 0xe2c234464d8e4e 0x145c3e5491987f6))) (q (q (w 0x1bbc0bd491b8536 0x247e009830a923b 0x142e323868b0a15 0x2d2291c6950a45) (w 0x11ac25286718ce2 0x1a2e1f2841b081e 0x1a5617d89050a95 0x243a482c52f1015)) (q (w 0x704303490f84d2 0xacc3ef4921837a 0x13ba491c2e704ee 0x230a492c52b027e) (w 0x23e616488f903ba 0x4c004800f0cc5 0xb1c17b46638eae 0x1e942d44757845a)))))))) (q (q (q (q (q (q (q (w 0x106c3a545a98c62 0x249e21e83e507f2 0x3a447149298eb2 0xf5c496c0fb1257) (w 0x24be0e286c10376 0xaf417249318e96 0x1d6405888f49267 0x191449048f588d6)) (q (w 0xb94063824f08fa 0x165c357863b0bde 0xe6c1b0850706fa 0x23d43a540c784f2) (w 0x75442b424f8e36 0x3a447180e303be 0x2c402886c107ae 0x1dbc379872d01f6))) (q (q (w 0x1b4c17382a90eb2 0x19dc31d82e904f2 0xdf631682bc86c3 0x238c07181df10ad) (w 0x11f63b786f301d2 0x149c20b856109d9 0x18ec49945ef866e 0x6f40b7862d0cee)) (q (w 0x1294337878b11c2 0x18b60e086f10eda 0x9e4322c9310da5 0x18b612787590c5a) (w 0x12943ac849906c1 0x1de4127862d0e96 0x1a9c487462d8e36 0x248c174485791c2)))) (q (q (q (w 0x23d6170877c91c7 0x18c04680df0195 0xd841eb80e90922 0x11c028874b0d82) (w 0x1e9436988f50e5a 0x19dc336826304f2 0x15cc12784a5101a 0x1d6438d89290c5a)) (q (w 0x23943a540cb8e52 0x171206fc4490da6 0x26c4708921013e 0x19bc2f5878b11da) (w 0x7c4128424f8cee 0x164c2ff86af0556 0xefc2ba842f0caa 0x12a41cd80c70cce))) (q (q (w 0x24bc3698279049e 0x1cdc3b686f10e96 0x7040de81c50eb2 0x1ca4065877901be) (w 0x1b4a063c7650eb2 0x19dc07c825191ca 0x237a07cc7370eda 0x18cc33d878b1206)) (q (w 0x9421b0c39b05d2 0x3e4254836104f2 0x37c39b876d0e96 0x1d9406387590ef2) (w 0x1912063c0cb0e52 0x1cdc3b686f1049e 0x1d2a127c0df094a 0x37c252824f01f2))))) (q (q (q (q (w 0x1ca43ac8779018e 0x43441540c78196 0x17ac33e87c311da 0x163c35786ab0c4e) (w 0x70430187df0a0e 0x141c1b240df837a 0x17e42c7873101f3 0x18cc31a87870f16)) (q (w 0x11bc06f82e70c62 0x215c158857308ea 0x37c39987ce81bf 0x32c0638573124e) (w 0x1d9439b876d0de2 0x2362063c7290eb2 0x156c2db40cb887a 0x17bc276807f01bf))) (q (q (w 0x1fe19b8527122e 0x18cc131878b1051 0x248401188e311d6 0xf3418c864706b2) (w 0x50434c873906ea 0xfac27684f10a52 0x2c420b856107da 0x1de442b847508de)) (q (w 0x1bc40a3846b00fe 0xcdc39487370eda 0x126403f410d8196 0x9460a38779049f) (w 0x7142a583d70d81 0xe2c06943618376 0x11f407483590922 0x14436083d700be)))) (q (q (q (w 0x5040a88739008e 0x3ec1158125027e 0xd8417382a90162 0x9e428284c30da6) (w 0x15cc414858f04c6 0x18ec2fe878b04a2 0x43425286770cde 0xcdc394871b03ea)) (q (w 0x1d2c06584f50ed6 0x53c345410d8eca 0x13d43b5874b066e 0x12a428e882684a3) (w 0x1e2c33985a70b1e 0x18c431986390f4a 0x94417343618ae6 0x93c3bc82b106c2))) (q (q (w 0x1dac3a580cb021a 0x1d640a380c709ea 0x1042063c7290eca 0x219445b410d9112) (w 0x235c127c7a903f2 0x1bcc235810d048e 0x104a128c3e50f52 0x1f9a059c3390166)) (q (w 0xfe41fd84370662 0x1ce40558099110e 0x1ea40fa810d0166 0xd6c34c410d87ca) (w 0x103c209848f006a 0xd8619c83e50f06 0xe421dfc63b05c9 0x246c1698873120a)))))) (q (q (q (q (q (w 0xe463bb876f0de6 0x99c1f6c5a905c9 0x10be48487de8823 0x166221bc80b1239) (w 0x1a6428a8547070e 0x16c42478495035a 0x246c21b852f100e 0x1ddc3b786f30afe)) (q (w 0x4321c8c391048e 0x1e942d5410d8836 0xb9c35885aa886f 0x1d64086871a88fb) (w 0x106c128410d8e96 0x1e942df4251828e 0x129433b866d0c4e 0x1ea439c83390196))) (q (q (w 0x51c1f2841b049e 0x91c12882b10de6 0x1de43a5810d0422 0x51c3ac80c70722) (w 0x124420a40c78e52 0x21a410a410d91ce 0x230a127c7870f4a 0x15342ca42518586)) (q (w 0x60c0bf8181098e 0x22d21c8c78b0cf6 0x16560ee81d30586 0x142415a82b70c11) (w 0x1e1c2fd858f0e62 0x178c2f085e70f16 0xa3c47945a98ae6 0x17be07786948b7f)))) (q (q (q (w 0x1c142fcc50511d1 0x14448086c08c5b 0x11ac12881dd051a 0x552322c6f30ede) (w 0x1c1434485fd1192 0x16cc28e855f0cab 0x94414682cf0b6a 0x1dac09486f30ede)) (q (w 0x51c235877900fe 0x862333c7590e7a 0x191433346958f12 0x1fc3b584f50ef2) (w 0x11ac3ac81470ef2 0x163c2e380f88c8b 0x3e6337878b0136 0x131426685550291))) (q (q (w 0x1abc35586270cfa 0x18041bd83770b1e 0x15cc06580f90952 0x13c39b876d0de2) (w 0x1a620a4c0510096 0x145c032859b0b02 0x1bcc3bb82fb0582 0x19607781e50ede)) (q (w 0x1aac25c867d0995 0xddc2c7833709e2 0x534300837b0ed6 0x3e40a484a909ea) (w 0x212c03285730196 0x1cc03a80770286 0x24b404a80930da6 0x1b040f283d701de))))) (q (q (q (q (w 0x11c027804b00a2 0x1db437886f3028e 0x8443b287370ede 0x23b404f80f880cb) (w 0x1a2a07cc6770bd6 0x1aac33e841b0622 0x12a4300837b0b1e 0xf5c49686d301f2)) (q (w 0x1cdc3b686f10102 0xad439d40818196 0x1e1c1c888fb0c0e 0x2d42f185e10b52) (w 0x1db437883650c8e 0x79404040f98e6e 0x12a407c83bd0d82 0x1d6406585730ce2))) (q (q (w 0x79407782fa8103 0x20446d877681f3 0x1d6439e846f08ea 0xcdc34540818c8a) (w 0x52606584f50ed6 0x5360f283d70bdd 0x11bc03281490101 0x1d9439e864508ea)) (q (w 0x1963a580c70eb2 0xc641e6869706ad 0x102c206888b0d32 0x1dec44f848f092a) (w 0x1bcc0fa822d11f2 0x1c141d084e48103 0x52609484bb09ea 0x14742af80510ca9)))) (q (q (q (w 0x24042da85b30d82 0x77427a8129059e 0x1fc128876b051a 0x1fe3b786f3028e) (w 0x149c2ca85270711 0x1c6c24c807e851b 0x1d940a387790102 0x1fe3a580c70eb2)) (q (w 0x20620d83e50ca5 0x1e2c340862d0b1d 0x32c252866f0cda 0x1f2446643118ae6) (w 0x2043b583110eee 0x1cf43b283e50836 0x14436083d703ca 0xc6628e85a48623))) (q (q (w 0x1fc3ac80650621 0x1daa03fc74b018e 0x1d9403f84f50102 0x129203fc7590e96) (w 0x5ea040c6710196 0x160c27884ed036a 0x16842ce85170ab6 0x1fc0408758818f)) (q (w 0x1a62032c0650e96 0xfea03fc3c3079a 0x12441f2841b062a 0x1963ac874b00ca) (w 0xfe41fd838b0649 0x11a4074808c8103 0x2361b780770792 0x1df2065c5830b35))))))) (q (q (q (q (q (q (w 0x20dc03241b58e66 0xe4629584f28623 0x5ec40585170b35 0x10362b9880c8817) (w 0xc92237c00f1221 0xe2c1fc44c58012 0x13ba266c3fb098a 0x16a629385af0ab6)) (q (w 0x17be2d7855b09d9 0x16a62d4852701ce 0x84c316c6270d11 0x112413c87b28c8b) (w 0x195641f82e48ca7 0x19b2333c7d90be9 0x1f042524437886e 0x195e32b80b48d17))) (q (q (w 0xef4254415782ae 0x1cb622484a48d2f 0x1cc60ee81d302f5 0x1cce08080fd040d) (w 0x247a39dc23b0ad5 0x85219cc3310672 0x154439ec6310f0e 0x1e2613c865305ca)) (q (w 0x163a3d9c3e50f51 0x1a9c17447c18ae2 0xcc424b840e8d4f 0x93e158824e8fcf) (w 0x12fa413c5e510d5 0x941aa44bf8a02 0x18c4173483f86ba 0x15a242bc2b1049e)))) (q (q (q (w 0x1ee42d244238846 0x15cc2d247b9894a 0x19c633884a690d3 0x1e8a41cc52d1071) (w 0x1cfa435c51508c2 0x1d404843118622 0xb742d8488783aa 0xb5c44c488b8a5e)) (q (w 0x227e42e82089133 0x19603288030621 0x129a188c38d0649 0x4b410b419f833e) (w 0x138245ac6070b8a 0x67e0cf839d0732 0x8604980210121 0x103a048c1c305d1))) (q (q (w 0x149c276440f891e 0x13b407384ee916f 0x233613985909193 0x235e24583c10969) (w 0x16621d6c3ad0689 0x237e2c088db8a1e 0x1652471c3a70685 0xdc45348e98a4e)) (q (w 0x23ae288854a914f 0x101247ac54f0809 0x23ee25287b78f6e 0x241644782c305f1) (w 0x2034484c54f11f5 0x1e363c68596921f 0xff248ec0610129 0x46426a491f87ce))))) (q (q (q (q (w 0x12f426a49238a26 0x24b625e84d29253 0x220a457c1b7115d 0xfc0a2492f8282) (w 0x24c623287ae807f 0x232240cc8190949 0x1efc2704933897a 0x1efc27249358812)) (q (w 0x1f9620c87e48f7f 0x23ea0a2c1ab0289 0x10fc236893787be 0x23f647e82e89273) (w 0x12f42b3493b84ee 0x8240fc8910927b 0x172a49fc3fd041e 0x16d24a0c4730562))) (q (q (w 0xc741ff49438a5e 0x251e19984ec928b 0x12242da49498a66 0x65408f494b8a5a) (w 0x253e14b85a0929b 0x16d24a8c31b07f5 0x167a4a9c52d0936 0xc0440b495588ca)) (q (w 0x21ec33f4307860e 0x255e2bf888a90f7 0xfea4acc23b0411 0xfe24adc3f90716) (w 0x1cf417249199232 0x257e0e282e692bb 0x15a23e7c5730f9d 0xcfc20a44218842)))) (q (q (q (w 0x2bc20b433f815e 0x105e1e884b6815f 0x23224b0c51d09e5 0x156c46449638a4e) (w 0x13524b2c5270b62 0x106c3e44967840a 0xf0c1af496987ca 0x25b624387cc92d7)) (q (w 0x32a4b7c3e907f1 0x6b42a340cb8a1e 0x25c625e84d68a8f 0x16d24b9c48b095d) (w 0x16624bac3a90756 0xac410a49778aba 0x25ee2bf88a492f3 0xf4e1e980630129))) (q (q (w 0x15224bec8030e55 0x25f439b497f8786 0x135c4a684d292fb 0x236a4c0c561129b) (w 0x64c08f49838afe 0xfbc05f8098930b 0x8bc08a8810817f 0x261e13982e49023)) (q (w 0x20e61b383c71071 0x1c724c4c5cd042d 0x20ec42e871d85aa 0x262e0ef81d502f6) (w 0x263608a81f7040d 0x150a3eac1cb0fa9 0x1684145852b039e 0xe0c2168364931f)))))) (q (q (q (q (q (w 0xad415b87de8707 0x264e015811e9323 0x13544cac4d30322 0x143c3ed85990ab6) (w 0x22c61e288b0932f 0x8524ccc3e90b91 0x8563c287870b9a 0x16640cb825302f5)) (q (w 0xfac207499b8b3a 0xac4239877e87d7 0x112413c880c881f 0x1ece20d87b2933b) (w 0x10124cfc2d70451 0x14543e547c78f8e 0x268e2b2820a9343 0x1b8a40fc81f0809))) (q (q (w 0x149c43946e39006 0x1b8e37186f0934b 0x1bc62b984730b49 0x26321c8c1350721) (w 0x212a4c6c2390502 0x21fe482888f10fe 0x241627783af0685 0x25fa4d3c31b07f9)) (q (w 0x8dc2b5497f8a5a 0x143c1fa892c9353 0x15741fe49ab932e 0xf5421284b6935b) (w 0xe642a78812896f 0xeac29c49af921a 0x1a7a29cc5430a96 0x119a34fc3e50832)))) (q (q (q (w 0x107c4b649b1852e 0x24060f2890092db 0x1e621c1c4f70705 0x1094348479988a6) (w 0x1a8e2bf86a28d23 0xd8241cc3711071 0xd9c04643618836 0xd9e27a8704811b)) (q (w 0x240a146c36b0519 0x174360470586f2 0x15c39c405d8e02 0x12ec40b49038e02) (w 0x1b8c04f8840902f 0x11be009846e9083 0x5841a785490a62 0xac1c68121064a))) (q (q (w 0xfe41fe820902f6 0x160c2c080fd032a 0x1684281855d0abe 0x119414e87e9120e) (w 0x7ac313821682c3 0x199c0a947e98252 0x4a427a80a50352 0x18742fa40a586ce)) (q (w 0xc4a30ec12903d6 0x1324263801b06fe 0x18740aa87e90cfe 0x4a427a86070c82) (w 0x42c0f580a50976 0x296371836709f2 0xf8e2be83e30ab1 0x1566325863d0625))))) (q (q (q (q (w 0xf8c321457d86fe 0xdfc0c180a50afa 0x1fa433f84c9098e 0xd9c27c814912fa) (w 0x13940aa803102a6 0x1b8c25d812909ea 0x4ac02581548293 0xa743ed81608257)) (q (w 0xe342d0416188ca 0x1e1c3c2898886cf 0x1326401871e87c7 0x84a2bec3e1080d) (w 0x138a109c24b049a 0xa6c2d0424d8c36 0x1094256461b8a2e 0xd241fc464187aa))) (q (q (w 0x7cc10b464387fa 0xb41c9806c83e7 0x14d42db406d87ea 0x7ac39e82e28727) (w 0x11e43ef46678562 0xff239ec6e308ee 0xde425247e98ac2 0x1b8c4294379894e)) (q (w 0x2246371889090a7 0x16f22dcc6e30b71 0x1b8c2e345bd8dc6 0x20ae371882a8b8f) (w 0x181a2e2c6e30b89 0x1b8c30446078dc6 0x180e37186028c13 0x17fa2e1c6e30b85)))) (q (q (q (w 0x1b8c0b745ff8dc6 0x10be371842e82df 0x24823efc6e30fbd 0x1b8c0e449078dc6) (w 0x23be37188ee8393 0x23c2000c6e30001 0x1b8c45a48f18dc6 0x1b8e3718990916b)) (q (w 0x4ba490c37906c9 0x1992097c5c50be6 0x70c3ef45f38c52 0xefc35d46298c02) (w 0x131c1bf850c877f 0xdfe08584bb102e 0x143602985b90ba5 0x4c004800f0cd1))) (q (q (w 0x171c1b245b98eb6 0xba415589068ba7 0xe2c1b3466585ca 0x59c011816486cf) (w 0x6640cb80d28717 0x5be0b7837c8eb7 0xdf6238846d0c95 0x9862ad856304c1)) (q (w 0x2052057c341015d 0x79441949898252 0x13f41b8836b09fe 0x8ec2b7834f084e) (w 0x134c26a85411326 0x140427e84ff02e6 0x54a1b5c7630ede 0x1c34094810b0c3a))))))))) (q (q (q (q (q (q (q (q (w 0x6ec11a823b0e32 0xdae37f836b09ea 0x80c15a81890149 0x1e1c3f781eb1312) (w 0x19ec26385f50d02 0x13d425d810b0bee 0x88c01f822486e3 0x17de43d84c68beb)) (q (w 0x7d446a803f0445 0x18762b5876e807f 0x1dba0a9c37102a5 0xdae0f0861d06d6) (w 0x1da428084ff1191 0x1824291436b86d6 0x148e19384088a03 0x18763b989550da1))) (q (q (w 0x134a1b5c36b0edd 0x1922368c4d51326 0x11cc42b464987c2 0x11cc4a084088dff) (w 0x1da645184068ec7 0x98c13882730c39 0x43a30ec4fd0a06 0x1194150401d803a)) (q (w 0x5cc3e585990fa2 0xdac27e81790a06 0x26a43d08718821f 0x9cc17186310f0e) (w 0x1f442d8870d0552 0x1c9c0dd84ff0a06 0x43e087877306d6 0x1dba0bcc1a90fbd)))) (q (q (q (w 0x10a43a4410f821e 0x187433342a18ede 0x1c9c38c81bb0e1a 0xa842b687bd06d6) (w 0x43e3b7810f0eea 0x13d4094810b02a5 0xa8632b815882a7 0x13fc2a083d70e91)) (q (w 0xdac0b981e709fa 0x180a087c10f02ee 0x80417441738a42 0x79e3f987a082ef) (w 0x43c27e84ff0a85 0x173434d85aa821f 0x80623982b11282 0x1d8c2e684df1011))) (q (q (w 0xac410084731282 0xdae21f889085c7 0x1a6a27ec68b05d1 0x1f3c27fc5cb0b9a) (w 0x42c10145038562 0x16ae23984088adb 0x80a01fc22d007d 0x147c2d241ed83da)) (q (w 0x241c174447588ea 0x4240e081588c3b 0x7f405388468caf 0xab4303466787d2) (w 0xa4069468b8566 0x15362a684e28053 0x1a6e254837b0b2d 0x138a34bc4450d2d))))) (q (q (q (q (w 0x21a2271c1a50352 0x1c3623c84030742 0xaea38cc5090b21 0x70430142bb8c56) (w 0x1d262bb85908e4f 0x1c923b7c2b10b4d 0x9dc38c4725919a 0x14d416e88728e33)) (q (w 0x1d2613487488a6b 0x244a3b9c14109e1 0x1cc02247758032 0x1ef629388be80e7) (w 0x1c4e36282970e25 0x1c20f6c26b03d9 0x9c4c24071834e 0x40407f8222804f))) (q (q (w 0x1f2e29384ee834f 0x156c26947cf897a 0xcbe094832e9013 0xb0a419c0c505c9) (w 0x43c0bd42c3821e 0xb0608782c082f7 0x1c0a40dc10f1035 0x43c4274703821e)) (q (w 0xa2e087828a908f 0x212a427c10f10b9 0x43c141484b821e 0x215e08788928507) (w 0xb4a3ddc10f0f75 0x43c45d42d3821e 0xa16087828490bb 0x231a405c10f1015)))) (q (q (q (w 0x43c354487b821e 0x2608780088d53 0x3a0c7c10f031d 0x43c009400f821e) (w 0x1a76087869c8027 0x31a0a6c10f0299 0x43c2ca40c7821e 0x102e087840a8b2b)) (q (w 0x942266c10f0999 0x43c2624251821e 0x224e087889e898b 0x21fa398c10f0e61) (w 0x43c474487f821e 0xce60878338913f 0x1f52451c10f1335 0x43c4c747d5821e))) (q (q (w 0x22fe087898a9177 0x1b8a087c10f08dd 0x2433541898312 0x19ae056822888df) (w 0x193a371c2af0c0d 0xb6c111464f8026 0x4c007846e918f 0x23a6445887a88df)) (q (w 0x131a489c2dd1285 0xb740bd49858976 0x262e13985969313 0x193a4c7c5510405) (w 0x181a327c009001e 0x164a4c8c26504de 0x3f4105498f931e 0xb742da499b8202)))))) (q (q (q (q (q (w 0xe4e16e83928b6b 0x5ea4d9c0490169 0x524dac2d705a2 0x560048013001e) (w 0x16e6249849b0b71 0x5a215fc2bf02f5 0x1f5608a898d0faa 0x19a215fc2c5057d)) (q (w 0x80a334c0a7015a 0x143c4044187830e 0x1cc417d480991b6 0x2b40538738931b) (w 0x241648284f0936f 0x17124dcc17d0fbd 0x8bc38749bb802e 0x14ac27749bd846e))) (q (q (w 0x5ec41d871c937f 0x1efe3df84068e3b 0x27060e7813302cd 0x1a624e1c48b0d31) (w 0xca440e49c58926 0x2726284873c938f 0x1a62413c8270169 0x14dc2db49cb8a5a)) (q (w 0x201c0db88a28a6f 0x16b20dbc57f0dc2 0x197432f86870d72 0xca423c851f0806) (w 0x144418b84d88b5b 0x11fc24486988cbb 0x271624d89c4939b 0x211a4e7c5170581)))) (q (q (q (w 0x274614182930a5e 0x24d24e9c46b11d1 0x1a6249ac4790652 0xf342a549d5878e) (w 0xcb419485d293af 0x2586193896093b3 0x25e223ec1bf08f9 0x145c0bd497983d6)) (q (w 0x1daa4eec5a113b7 0xaac37149df934a 0x27864df817a8dc7 0x26d4115856303f6) (w 0xe4414580c693c7 0x2796145859c8723 0x23224f3c0fd10c5 0x1a040a443198632))) (q (q (w 0x131c33f86790bfa 0x27a60f584bb0216 0x14b44f5c49b100d 0x27be29484f293db) (w 0xbda4f8c55b0b39 0x264a2cdc59b139e 0x134c26a82950522 0xc7c08e84d69327)) (q (w 0x2636160898c863f 0x4c004800f0c5d 0x69e16381a6939f 0x27ba065c0cb0e61) (w 0x9042b549ef8666 0x14a41b9817a93e7 0x16042c188c90a56 0x27d628a85170ab6))))) (q (q (q (q (w 0x156c2c1892513b9 0xb540bd49dd8b3a 0x27d64fa859c93ef 0x22024fcc1d50a91) (w 0x1a434c49fb83aa 0x27f606780d3017a 0x26124a3c529128d 0x14c42a0498589ea)) (q (w 0xb9435885c08a63 0x23da2e0c2b10ffa 0x62c2a547fd938a 0x1b4426a834f11ef) (w 0x23dc26a434f89a6 0x62c26a48f78da2 0x115c2cf49ff8da2 0x4944b044578b02))) (q (q (w 0x262616a898892c3 0x156c2c1892502f5 0x156c2b883189403 0x12b624584ac8633) (w 0x273a501c3bb094d 0xa2a502c4930936 0x80a503c59d0a6a 0x13d440b4107820e)) (q (w 0x279e08189e6902f 0x1c723eac2390fa9 0x266c40d471d909e 0x276618189d89037) (w 0x27a21bfc4f506fd 0x42c0a449e989ea 0x13ee27d88528293 0xe3419283511381)))) (q (q (q (w 0x1ccc0fb817b07f2 0x24fc00181950242 0x167c2b283fd09a2 0x83c23282090abe) (w 0xa5c4e8438d853a 0xb5616a840a89a3 0x16742d0858313b5 0xcd41ac440b8516)) (q (w 0x1a042fd814890a7 0x270602f89b6927f 0x102a4e1c4811385 0x18b427249d19226) (w 0x14d416a89a489cb 0x14cc45842d58afe 0x15543c9462d8936 0x14441345558f7e))) (q (q (w 0x2d402383588f7f 0x14bc1b9887a904f 0x2812458c8070a5a 0x255c474880b1342) (w 0x1bba474c91b0afe 0x27142da42898512 0x14da2dac6f30e3a 0x232216ec49b05ba)) (q (w 0x12ca29bc4bd0a66 0x18c24edc0ed1386 0x25ca504c2e7042a 0x265449443c18782) (w 0x1e142024929897a 0x117c45d497388e6 0x5ea22fc9e70a1e 0x1bda465c80b1196))))))) (q (q (q (q (q (q (w 0x1f2e07f81030f96 0x3c0098009061d 0x279e43c8740932b 0xb92505c90d09f5) (w 0x15fc5034a0d8d16 0x26ae4d58568940f 0x283e28789290fb5 0xcec056805500e5)) (q (w 0x11944a740738282 0xbec0e8818e9423 0x15fc35087a2831f 0x5e61d0817883a3) (w 0x1a86245807701c9 0x24a3d1c4bd0ffd 0x284e03b80e50752 0x5941c581950245))) (q (q (w 0x114c23086988247 0x6560d6817a82cb 0x5622984610029 0x169428e852309e5) (w 0x1e1423989730a9e 0x9d430341ad8f4a 0x25dc3e4438b84ce 0x6fc17345238a2a)) (q (w 0x25ce4b087c68f93 0x281a4bbc5ab07c6 0x1e944bb4a0788ca 0x1d024bbc4730f0a) (w 0x11944f24a159006 0x4d420586c493cb 0x238a50bc0ff0272 0x152405683f90692)))) (q (q (q (w 0x14ac4f185610fd2 0x102c14f8925039e 0x119409c89dd0722 0x160426283fc91c7) (w 0x4c18449dd8aba 0xc8c1908373001e 0x4c18683fc9433 0xdcc0078009098a)) (q (w 0x286e09f840a898b 0x48a50ec1390359 0x285c2878123839e 0x90c23288bb0816) (w 0x1b4a50fc6dd0d8a 0x100450f86f311c6 0x3fc50d48e38142 0x14ac3ca88989437))) (q (q (w 0x1b4c2328a1b0816 0x238c124871b0de6 0xc1420147958142 0xafc0c744038606) (w 0xa5c069875b00d6 0x3dc4a3842a80d7 0x1fb41b3869900d6 0x16742ae858107fa)) (q (w 0xa5c2328a1113e2 0x100438d86f30da6 0x1ae38787950142 0x11942c083e710bd) (w 0x22ec09a8122831f 0x276a091c45f0816 0x1674233858113aa 0x1d94085820304c6))))) (q (q (q (q (w 0x1d740918701141e 0x1fbc32f86bb081e 0x25e430f86250c4e 0x1bcc369872908ca) (w 0x90c38781eb0142 0xa2035c06b0422 0x251c215831101ee 0x16041fe83f90d32)) (q (w 0x1f6c4f8859d0aba 0xa5c23289b11422 0x1ac20080a10da6 0x287436740298e1e) (w 0x11cc410406b8d8a 0x10f423286cf00d6 0xc94001834c80d7 0x143c2a487e9074e))) (q (q (w 0x3de0e789bf0a2a 0x102c45d83910a56 0x10a450b86dd0d8a 0x21e403585691352) (w 0x562035c0290142 0x17a42fd863902ee 0x2852091c0b50bce 0xa40acc569084e)) (q (w 0xc0c182881282ef 0xf9c1b9830a8487 0xcec18e831507d2 0xd741af83f90666) (w 0x3fc18643058852 0x15841f484f1114e 0xfe41ff80250696 0x1b2a012c429060a)))) (q (q (q (w 0xc6407f813f13ca 0x11cc05087a5035a 0x102c29589f8860b 0x1bec37286cb111a) (w 0x129c05a843d0772 0xc4623980a1094a 0x90418285e10cda 0x5dc2b4856b0852)) (q (w 0x253a035c06b0052 0x1c4c232817793ea 0xb7c2b582350d8a 0x1ae050802900d6) (w 0x25e44a086210efd 0x3da182c4730562 0x10a445d8391026a 0x1194205852b0ad2))) (q (q (w 0x15241d389dc81ef 0xa5c0e9859d018e 0x3dc12089ab1362 0x1ba4232840b0a56) (w 0x10a4213856b0d9e 0x3dc36343198ad2 0x5da1a5c8670dbe 0xc420bbc465052e)) (q (w 0x25dc2f0866d0696 0x15a42148319060a 0x1ac10880a10052 0xd1c3b9830c80d7) (w 0x9418e856107d2 0x241a012c3ff07f2 0xc1617482e5055a 0x1ac01487ab0ad1)))))) (q (q (q (q (q (w 0x1ae193889a8053 0x1b4a188c31507f9 0xa43798779140e 0x10a401243198142) (w 0x28436b84650e9e 0x9601483190dee 0x15ac0bb80f70481 0xa437b86d7004a)) (q (w 0x27aa012c3190142 0x281c00a40f78a66 0x3dc4d287cb1146 0x942bf80a10a6a) (w 0x118423740258052 0x222c45184930936 0x15fc36d89a51152 0xa601280290e22))) (q (q (w 0x11dc07bc3df0809 0xd1e1f084048633 0xade15b81271029 0x16842c185171319) (w 0x7bc478434b8b3a 0xd7605086d2869b 0xd9e23280eb0695 0x284c070849d01c9)) (q (w 0xf9c2b340e580ea 0x40408183730723 0xc3412a85668203 0x4c004800f02f6) (w 0x254c24984bf06e6 0x255c2bf86e1134a 0xdbc24d88b084ab 0x167412a88a30202)))) (q (q (q (w 0x21ac2bf898303a2 0x28400a410192ae 0x5608089ed08ca 0x261433f85fd0ee9) (w 0x4a427a810b13d2 0x7462ab88128203 0x200c12ac0a10d95 0x1bac08086ec874f)) (q (w 0x253c1a585050db2 0x11940bb80eb052e 0x21243624177874e 0x69a1d3c1770142) (w 0xa5c1a586dd046a 0x5dc1d3846501d6 0x150c1d5800882ef 0xa54178811f0a96))) (q (q (w 0x134c26c855b114a 0x114c230856907ea 0x5dc4cb850f0ad6 0x69e1fa84d282ef) (w 0x14a41fa88df1431 0x15a42878933125a 0x85c2a984e4852b 0x1b94474434b8f26)) (q (w 0x258c37643a79006 0x155c1a5445f8206 0x157c2cd434b8aaa 0x1ccc144873112b2) (w 0xa2626482910476 0x244a233c47f1151 0xa5c1b3446f8936 0x1276167895286cf))))) (q (q (q (q (w 0x1e643cf85150989 0xd2e094834a898b 0x1f6c4cb855b12cd 0x139628788db0ad6) (w 0x116c26283c70959 0xdce1b9830c895b 0x1e1c3c283270ed1 0x2d409285e109e6)) (q (w 0x186c46541258d2a 0x254c23789f6898b 0x154e323890688df 0x12a22aac38b0cc9) (w 0x6f4173455f888e 0x15562aa82af0b03 0x16022c1c31d07f9 0x156c4c945818566))) (q (q (w 0x166e28788db0fb6 0x134a2cec1d502f5 0x1ccc36d45a18a0a 0x11362f9844c8c37) (w 0xd362b6834d0ce9 0x1e943c289af094d 0x1adc32d88128be7 0xba2310c90d0732)) (q (w 0x209a332c2750382 0xbc41546c5864e 0x28c04e85c68d8f 0xe6422088ee8daf) (w 0x129c25283790812 0xdf41de855e8733 0x16f42ea80530732 0x14e00c809b1056)))) (q (q (q (w 0x21ccc31b06b1 0x64018805307c2 0x100c05a84050812 0x100e05185c480a7) (w 0x172c2f084f900a5 0xac44bb82010f36 0x1374204405388e6 0x148a26ec78507c6)) (q (w 0xe2a291c42508b6 0xf9c430455f9082 0xd7c01c83548b7b 0x12de07984b68073) (w 0x17561e183cd0011 0x1ff236cc32d0811 0x5dc38f46dd90d6 0x27ca0bbc7070e96))) (q (q (w 0x5dc3a582df0422 0x71c2e1860a8dbf 0x1bae232879e8c17 0x7042f1867b06fd) (w 0x1a3427a8123016a 0x162c04e80a30b8e 0x17c31741238e56 0x39404580a7015a)) (q (w 0x75416b80e900ea 0x28436584650816 0x48c023888d0dca 0xcb43c0405f8802) (w 0x11cc02f80e58096 0x1c543a080150e9e 0x1d0c37d87450dbe 0x1d2a00ac70702ee)))))))) (q (q (q (q (q (q (q (w 0x5600a805f90f2 0x11cc171894111e9 0xde415687de8247 0x1dfc32b85810bbe) (w 0x1e942fd86390cee 0x179c2f485eb0f0a 0x1e0405a83290bc2 0x18720bbc47309ea)) (q (w 0x21043bf838b055a 0x18ec3c287a50b02 0x24d216bc6770cda 0x129c1bc8601073a) (w 0x12c02882d70bbe 0xe9c3a7847302ee 0x12ec39587470512 0x1b2c37d874309ea))) (q (q (w 0x543a0874b02c2 0x4f439c40158e8a 0x1d2c21384ac827b 0xe2c1724015802a) (w 0x25041a341778b02 0x5de23981770b8a 0x14e0ff80530df1 0x2d4018809f02ed)) (q (w 0x25dc3b186310bc2 0x1d1c36587150562 0x25f40b0858b00a6 0x285400a80290b76) (w 0xe9c3a740318e96 0x543a580290062 0xc414480288063 0x1d2c43c80150e96)))) (q (q (q (w 0x13b4418817a802b 0x156c2c28587124a 0xb24293889f0b62 0x14e392870a8063) (w 0x2032058c0b110ed 0x1cc20bbc44904fa 0x215c42e827d8502 0x10c1154281911e)) (q (w 0x13540c986d08513 0xb2622a85bc8327 0xb5e299833d09d9 0x129a171c0190169) (w 0x178433680b50106 0x1b1c05a437f842a 0x17ac3e1821905c6 0xd9434b86770c4e))) (q (q (w 0x180c304837f08e2 0xb9c13b8269037e 0x174a1bfc93905ca 0xb8c05a8697005e) (w 0x19cc3e1821908e2 0x18e43c382150bca 0x24e41bf86310c6a 0x1ef402187ce86ff)) (q (w 0x41e13d81068087 0xe2e08e88ab0439 0xa92060c0c10549 0xd92064c0c904ae) (w 0x6fc3004257887e 0x3fc08184f0874f 0x3fc0068904895b 0x97c23d400d8206))))) (q (q (q (q (w 0x1ffa12fc51f01ff 0xf2a07ec10301fa 0xa4430d410388b2 0x24fc30b43cb8db6) (w 0x12c223dc1eb0c22 0x113c2584587870e 0x16f622e87e48963 0x174e0f5827312b9)) (q (w 0x111421f84710fbd 0x186e21e83fc8c2f 0x101a30ec1f50acd 0xb3415246578a9e) (w 0x58a152c25302e2 0x165a117c22f026e 0x263a166c6330f16 0x185a346c7ef0f16))) (q (q (w 0x12a425381a10556 0xaf230bc2e905ca 0x13d40cf42bd8342 0x10a43a7419f8976) (w 0x1b463bc86c78ad2 0x17de09484bb0bed 0x1154231808d0011 0x203c30980b4811b)) (q (w 0x1b6e3f4882e8c27 0x221afc5d506bd 0x221236fc46308aa 0x116420b433d867a) (w 0x1bb61f483fa882f 0x171430689b3038d 0xb940d086070bfe 0x1094257460d85d2)))) (q (q (q (w 0x33415180d28def 0xa8e3778730819b 0x1bda377c45507f1 0x14644eb46f788ba) (w 0x1036239840c8df3 0x22383c9090f71 0x21f219cc3390662 0x1a14126470b859a)) (q (w 0x15a4387424d8c4e 0x1aec12686b68e1f 0x14ac423424d8b4e 0x1df22d3c2830526) (w 0x74c14144ff89fe 0x1c4638180eb10ae 0x13fa387c7ab0e1d 0xf34475471388e6))) (q (q (w 0x74c14280ca8e4b 0x1cce1dd84a28197 0xd0a3adc5111259 0x24b2021c7bd0086) (w 0x125440347638a26 0xcd41cc44958a5a 0x3c4257439980ae 0x19ec3c58858895f)) (q (w 0x17ce23985f28eeb 0x636129818d0329 0x2ec115803b01c1 0x284366403b83f6) (w 0x6c18941958e12 0x94e19d87728037 0x2002189c3ef0ff1 0x87c2e443ef87de)))))) (q (q (q (q (q (w 0xd0a10fc1f50412 0xebc0558013117a 0x2c27884ef0456 0xfa42b3825b0b12) (w 0x96410f84bd03ea 0x12f41f4856704ba 0x248c0bd40ab83ea 0x2ac00884bd027e)) (q (w 0x13540cb820c827f 0x2ac09f89e10232 0x460fa84bd0022 0x1bca055c5bb0e71) (w 0x3f4006413f8b76 0x2864417800e801b 0x8ac12d856707ce 0x7d427583430082))) (q (q (w 0x12f4492892302f6 0x1ce20cbc529001a 0xc2210fc141023a 0x87a10ec4d7043a) (w 0x13c40a0821d0b76 0x3425e8011032e 0xc2c08e821c832f 0x12f427784ed0282)) (q (w 0x2aa10fc00d0022 0x87c0cb8253063e 0x2aa0cbc011097a 0x12f4008821d023a) (w 0xd043b94011827e 0x12f40cb80110157 0x4fe0de816e8023 0xafc42581190fd5)))) (q (q (q (w 0x87650c84d2832f 0x8ac11481f50491 0x94e0e2887c843f 0x1f7a12cc31b0ec5) (w 0xb942cb81a106f6 0x68649d88e105d2 0x27c12dc8ed1055 0x1df40d48868857f)) (q (w 0x113c22c86988683 0xebe24685b88687 0x1a82058c4870161 0xb140cb44eb81e2) (w 0xb1627c8500832f 0x1efa0a4c1eb0291 0x5b41d344f1838a 0xe9e27a85f682db))) (q (q (w 0x31a280c2790e15 0x1fbc1a640c7895a 0x5b60b68628869b 0x34a0d0c8dd0341) (w 0x64601380cd0322 0x1d6a029c4f700a5 0x16142334317862e 0x2fe0fe80be88cf)) (q (w 0x242256c2d31185 0x6ac277456784ee 0xeda0d5c55b1076 0x10b42c943c7878e) (w 0x5fc26345b98aea 0x55400c847a8b93 0x42c0948371101e 0xac41df876e8033))))) (q (q (q (q (w 0x121c2c38896877f 0x121e24084b088f7 0x55a021c5370085 0x28c0a444b180a2) (w 0x52631186870bf6 0x11744a24537842e 0x2f4228843a8b0f 0x17ac33b85f2817b)) (q (w 0x21e43bb443b8bc2 0x42608483a688a3 0xe9e2c284930b65 0x7ec2c483e71279) (w 0x24944a3817b0c9e 0xc5c12c84bd0dea 0x1146228875e84b3 0xba21abc5d506ad))) (q (q (w 0x70413b8509059a 0x6641ca851a8b67 0x146e2398340872b 0x2572281c4730a05) (w 0x1da22fbc26903e2 0x17d2311c7870f0a 0x77c2ce45f5915e 0x260401187fe8b3b)) (q (w 0x1c3421746298ac2 0x1e143d285810e32 0x19bc336863b0f16 0x129a343c5730cee) (w 0x1c62310c4730c42 0x1a8613b81c10d4e 0x146a353c6b10b01 0x17ca37ac5810d62)))) (q (q (q (w 0x17ce31886390ce6 0x2092384c5190a89 0x22ca385c46d07be 0xdec2c7470d8fea) (w 0x22b21bdc4450946 0x170a251c1e507ae 0x664037458f855e 0xbe413e82fc80df)) (q (w 0x9f614882a28333 0x1c3a151c5730fed 0xa4438745c39096 0x7e00f85588523) (w 0x250423985cd12b9 0x173622a88748ab3 0x1c3a38cc2cb0505 0xb040cc46a38d46))) (q (q (w 0x8ec4cd823b111e 0x137e26f85aa8333 0x7220ccc1990e1d 0x4a429b41c980a2) (w 0x16ae21489508a6f 0x60c15b82130391 0x52400c815509ee 0x13d4080815306e2)) (q (w 0x14e200cc1290216 0xbb416082cb0a26 0xf8c2f088508203 0x20dc39f414988e6) (w 0x3e435e814902a7 0x3e642487150df6 0x1644083837b0a15 0x1844336832907be))))))) (q (q (q (q (q (q (w 0xf8c421881f0d4a 0x1cac41b873f08e6 0x4a42b981eb0e8e 0x215c08080f882ab) (w 0x643a1815504c6 0x1b9416f87450252 0x1bec0cc88490e2a 0x169a07cc5a31006)) (q (w 0x1c4c39f410185e2 0x25dc0a94155906e 0x79435e88510bc2 0x4040aa82a905f6) (w 0x1b2c2c586e50982 0x14f44ff41c98142 0xbec15481548427 0x12f429582830426))) (q (q (w 0x15ac0e487431266 0x7fc05086cb01f2 0x66442487150dca 0x273a07cc8030df6) (w 0xb0c2d889750b0a 0x150c2a483890a26 0x9520aac6e50b2a 0x1b2a0e4c6e50506)) (q (w 0x20ec2b180a1113a 0xbec0ee87310426 0xb3c29786e503fe 0x1d0c0aa852f0392) (w 0x134417d41558e9e 0x79416784c10dca 0x7263a788510d7a 0x2943a2889f11a5)))) (q (q (q (w 0x15b408381ed04c6 0x178c2f087ef0d02 0x1d3c0f586e50392 0x3e40aa82550216) (w 0x200c42487150df6 0x952052c8670332 0x8fc0f082ff052e 0x152c1d589ce81f3)) (q (w 0x143c22984610a86 0x1b9400a859b0196 0x2943a680f902a6 0x2960ac88030332) (w 0x29405080eb0d95 0x153c40c40a59006 0x1c3a065c47311f6 0x14da052c0a50e76))) (q (q (w 0x120405e40f983d6 0x41e22c87d6817b 0x3820a9c33506a9 0x1c3a070c0e3076a) (w 0x7bc3244155845a 0x7260ee86f88333 0x1c3a083c425020d 0x16fc38741dd91f2)) (q (w 0x8b631582b883df 0x74c39882831141 0x10f44d3423f81d6 0xade1bc844c84ab) (w 0x8b215cc44506d5 0x744101422d8bfe 0x1aec35b85cf0cb6 0x3a40c841d18de2))))) (q (q (q (q (w 0x15a421487148323 0x16044c883048597 0x96612c874c85db 0x43c1f9884d1089) (w 0x152c4888385014e 0x26a4109852909aa 0x29e25e88c90022 0xc22087c3ef0025)) (q (w 0x14440bd810f0646 0x14a449280a70a26 0x1b32053c4bd1192 0x41436880d103a2) (w 0x141426a89290326 0x15c421c86550ca6 0xfd41f98a19127a 0x10411583270552))) (q (q (w 0x29c0a080ab125e 0x9cc29489630a3a 0x1c3c25e88c91352 0x16241c840a78022) (w 0x20bc289800902f6 0x2494053892d129a 0x12f446489a90a52 0x3a436640a78022)) (q (w 0xf40e882a30116 0xe141ed80ab114e 0x64c48881050da2 0x134c26a834f0a96) (w 0x5ec4418513064e 0x7a40fe81fb0436 0x147424f856b014e 0x9cc294892512c6)))) (q (q (q (w 0x12f446489a90426 0x32045c0110e1e 0x15a412c808b083a 0x1294346866e801b) (w 0xb2c14a800c8117 0xb2c424871f001b 0x19341f385aa814f 0x212429480a7062e)) (q (w 0x3425e88c90596 0x29e43c875e801b 0x143c2b481a709c9 0x64436740ab897a) (w 0x23dc29483db0142 0x12f44ff854309aa 0x264184410f8e1e 0x278c0fd825d0282))) (q (q (w 0x43a04cc92502f6 0xc8c33480990a26 0x1ba419083f507e6 0x212405584bd0852) (w 0x33204cc4270022 0x6cc35f80e9011a 0x28435786cf0c76 0x144c0138023119a)) (q (w 0x24b44b8894d0a0a 0x1d8413985730132 0x1c3c21386fd0e46 0x12f44b188490022) (w 0xb2c2b480ab014e 0x3616589a9001a 0xafa013c8230811 0x9dc304408d868e)))))) (q (q (q (q (q (w 0x153c4ce80008133 0x19dc2f588fb05c6 0x12943368785068e 0x196032870e8003) (w 0x1882053c5bb0e1d 0x1f4438740ab8d0e 0x13cc0af8388821f 0x57e4d482ca8283)) (q (w 0xa63a680290e7d 0xa20c8c2db12c9 0x200c16585bb106e 0x64e401873e8053) (w 0x7a62b481a7883a 0x282a0c8c1910595 0x17120fec66f0d6a 0x181c3ef80a30656))) (q (q (w 0x1fbc3c581ed00a6 0x1bd43c8843f03fa 0x9cc04e880d0d42 0x1c3c08584730ae6) (w 0xd8c05540538606 0x7b42b682c50aae 0x1e4427c81fd0fde 0x42c02981d10d42)) (q (w 0x9cc406843f0dea 0x14e239870f0ae6 0x14c055c8030e85 0x7a400684db0f5a) (w 0x15a42b582350052 0x360ac82cb0b76 0x1bea014c40305d9 0x340af80539006)))) (q (q (q (w 0x1df2006c1910d8e 0x26fa0afc9870d62 0x8320c8c9f1026a 0x5fc30641d183f2) (w 0x3de23680f683fb 0x80c3b881fd05d1 0x1fbc3c585e90c62 0x27430f86250f0e)) (q (w 0x164a0fec2730146 0x195c30488cd0706 0x11c43c587850ee2 0x1e042f185e102fe) (w 0xcc05a86130462 0x7f410b812f005e 0x9cc0f382af0556 0x28c04e81eb12fa))) (q (q (w 0x79c1548964805f 0x4be00686c70992 0x1a406980d501a1 0x126c2d4406988c6) (w 0x25944c480690c9e 0x98c26d845f0592 0x132401786d5025e 0x136c00681470d8e)) (q (w 0xbe0ff80250142 0x17a43c5863911f9 0x17da034c2770bc6 0xbc08740d18556) (w 0x39c4df402f90ce 0xa5c063840b13e2 0x39e1f386ee818f 0xdca097c3330c59))))) (q (q (q (q (w 0xac406541fd8012 0x1c7c281874c8197 0x7f600781fc8427 0x86e2368441126d) (w 0x5211ac5730ca5 0x16342634015852a 0x52c31886790002 0x854504804b029e)) (q (w 0x12e4154846b024a 0x149c4b285a90e86 0x1d34363804312c6 0x1bec39f80150426) (w 0x344be8429083a 0x2943d6810f02b2 0x10dc25240018ad2 0x496214874c802b))) (q (q (w 0x1c8405083670d99 0x9400686e712f2 0x9020a5c00103fe 0x8442b5840b0322) (w 0x119400081ff001a 0x28417286cd04c6 0x9437387210562 0x646006800103fe)) (q (w 0x6440ca8465018d 0x1b9c0a587870c62 0x31e00081ff004a 0x114c23089ed0cc5) (w 0x52c45189648297 0x1b1c2bf86e70a6a 0x40ff8025018e 0x1c7a063c569083a)))) (q (q (q (w 0xb3c120414b814a 0x168c2b58965005e 0x3400081ff0422 0x200c063874c805f) (w 0x656401814a8323 0x340c881e90a06 0x9ec0c385908323 0x200c0c889e6830f)) (q (w 0x7a401781918d8e 0xbc0a083ae805f 0x102419385270ad6 0xaa43d086250cbe) (w 0x22a4235800112ca 0x7a400689630ab6 0xe5445c402f8322 0x150c25583a907b6))) (q (q (w 0x227c17785490712 0x6c401782410286 0x197c2048327122e 0xaa423587a10c4a) (w 0x149c2ad89651152 0x10c4b185690ad6 0x31c00081ff0422 0x117c00684011006)) (q (w 0x60f484db0322 0x25ba006c23d0e1d 0x116c320402f88ba 0x31e155858e8087) (w 0x1c3a0a0c59d0041 0x8ec3874143851e 0x6c623987068323 0x7a6231841b0fad)))))))))) (q (q (q (q (q (w 0x10aa104c2090e1d 0x1052109c95b0622 0x16e40d042158152 0x14bc2a385b08477) (w 0x7e60fc870e847b 0x9662ba843f1019 0x97628383bd0f19 0x1c3a147c2db074d)) (q (w 0x44438742958532 0x81e103870e8223 0x1c3a105c20b0e1d 0x83c387420d841a) (w 0x8e611c870e841f 0x1c3a089c1130e1d 0x7dc38741f583ea 0xa1e143870e83ef))) (q (q (w 0x1c3a08ac1150e1d 0x47438741198232 0x9260ff8248823b 0x902122c1ff0489) (w 0x7fc08f424183fe 0x816102870e823f 0x1c3a14bc29d0e1d 0x215438742998536)) (q (w 0xa7640d870e8537 0x1c3a151c84f0e1d 0x219438742ab8ef6 0xbbe42d870e85db) (w 0x1c3a17fc80b0e1d 0x7fc15343039156 0x3ee07d870e854f 0x1c3a182c8d50e1d)))) (q (q (q (w 0x1d5c38743119236 0xc86479870e862f 0x1c3a191c8930e1d 0x2664387432b90fe) (w 0xd3e0ff89808667 0x1c3a1b1c8110e1d 0x584387436b917e 0xfe01f870e82c3)) (q (w 0x1c3a1b8c7d50e1d 0x1f8438743738e3a 0xe0e1c6870e86f7 0x1c3a1c2c5b50e1d) (w 0xc7c38742d585aa 0x960ff8024863f 0x1c3a1c6c4c50e1d 0xa04387438b8716))) (q (q (w 0x3360ff80cc8503 0x1c3a1c8c61d0e1d 0x44387422f845e 0x65e0cb870e8023) (w 0x18a21d4c9230e1d 0x268c38741ff83fe 0x7460e8870e8757 0x83213ec27d0e1d)) (q (w 0x135a143c1f7050e 0x9a404c43038606 0x10cc1c386988133 0xf9420d8782875f) (w 0x18ec2c0855e876b 0x71425284fd0cee 0x1e142f2808c87b7 0x1a2a046c6310c6a))))) (q (q (q (q (w 0x192c04682e50cca 0x111c22084730c8e 0x1a2c476884087df 0x17cc21d82e50cca) (w 0xde421743ef87de 0x10ec3d286770bbe 0x160433285e10bd6 0xaa40cf89de87e7)) (q (w 0x98c0d982e50c02 0x1db44c187af0eca 0xde421e84410e6e 0x1cb43bb84a5094e) (w 0xfcc34086770ef2 0x23415f85e10bd6 0x23604d87370eda 0x1cb21f9c54f1339))) (q (q (w 0xfe21fac3f30f6e 0x1e9a201c3e5083e 0x116422780130152 0x1ea41b6440b8806) (w 0x107c4b686f307ca 0x10841a184210816 0x10b407f44038806 0x110c12f40ff8896)) (q (w 0xf8c4b9840884bf 0x1722205c7a50f0a 0x123c2d741838306 0x9c44ae441d8b0a) (w 0x43ac427183d6 0x6342a1441f8ea6 0x3cc140442d90e6 0x2654287821c8503)))) (q (q (q (w 0xf9c4a8421d88d2 0x16c0ff8950885f 0x15a41ae41ff8636 0x15c4b5800e886f) (w 0xf9c1a7830d117a 0xfdc41e896f0ac2 0xe6221cc31b01fa 0x7f41a7830d0786)) (q (w 0xe6618d80fd07d2 0x54e00783c302a5 0x118c22a839912a1 0xd7a226c4370872) (w 0x10e422a844d03fe 0xdb20ffc31b086e 0x15840fe8153063e 0x3f43fd895101ce))) (w 0xd7e18d81ff0dda 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(4,119860593524869),(6,136901614182452),(7,119860593524871),(8,127008962437172),(9,119860593524883),(10,4685968444013859799102),(12,38387195256942410892484649),(13,178125984538633),(14,1315079681447624741),(15,3911115110478942609474),(16,7674638256168252850309),(18,139103723774005),(19,436900847076171846),(20,6490685541977482505021463168434182),(23,123709554925715),(24,1148544911525994658),(28,972891882211803271),(29,510088727061914898414886371472),(31,69520355926838175625183284),(33,139103322226889),(41,16711483432),(46,1117003217700716560),(47,1843400),(50,1026874047126208553),(52,1265580220942393389),(53,188030649950295),(54,547235087936270812604686991493),(55,130302598029444),(56,1216014784571498502),(57,1040442027123286151),(63,136354073288905),(64,1026939476390772868),(69,37782510954696407897251876),(70,982999348172499781776480477213),(72,1441187618913361937),(76,15089999660526313381934),(82,2040001),(83,16711606324),(85,16711975012),(87,1040453574143393927),(88,15101255863),(89,7969961829224622252167),(94,1126023616599310493),(95,986388934245400723),(96,76169411036720840517574803),(99,14352044306644888641580),(100,9298154414233064145051),(101,4685909894469454929975),(102,623988277804234894565610455093),(104,68723839295543),(111,1148548762098712766),(112,932349587209011350),(114,463922444504473607),(115,14698610845),(123,188022998655063),(124,463926290647785513),(125,118208037281844),(126,15369576611),(127,2535563672762512274618839613325341),(128,623991603678498999639901225117),(129,1013428677173125280),(131,15101173961),(132,32644797613767974040477737),(134,9150557956290641444996),(135,16711491636),(136,95119098552372),(137,92919806599220),(138,125905424130100),(140,125905692565556),(142,125905155432500),(143,774711505958502453),(144,1026915284316102788),(145,4685936918815998222391),(146,138555176984700),(149,10920940922624901677063),(151,1148544912465666193),(158,9150409315510222209156),(159,2555846072995808093765112258986025),(160,62871005538427247334113413),(161,106115556941876),(162,1035925232349929606),(164,38386973832958182852706321),(165,16711745600),(166,9334957830937624461457),(169,8043753305820553052295),(170,106115288719412),(171,468400752277372936),(172,2039904),(175,4686035996357056512053),(176,16979828788),(178,139104865722574),(182,2150158271677774314969489882955825),(183,38085074311363111413989420),(185,119688342114800850189107244),(187,4612235510914549719069),(188,2251609936497299083896645445173292),(189,102266259734690),(193,13134550210374361554989),(195,114859316620756203868667949),(196,21103705478202829551900480125868154935),(198,105016045478050),(199,139103120875677),(200,136902151184436),(201,16711860310),(202,2039872),(203,8449478085502699847732),(204,15385134050510213914643),(207,108211847827263496127111209),(208,63144820480369490933441471402446692412),(211,16711884886),(213,77078282337941328869294242),(214,15238051027666000945239),(216,572017632325894231),(217,1441187618913329169),(218,4686035998008270356542),(219,1148557008100360354),(228,112713432309933),(232,103365100068916),(238,9408839382824301903924),(243,292768064666525749),(244,118211258949789),(246,1387177408666705956),(247,106115154288692),(249,170427993604115),(250,12282388532),(251,12550823988),(252,12013690932),(254,981900731069595794),(255,125908578541621),(256,4685968444013389815863),(258,103916265316404),(259,846777896962129972),(260,103366442500148),(261,101167016476724),(262,103366039732276),(263,103366442385460),(265,9150593987837110665421),(266,999917878962077843),(269,53332421566493),(270,69219268309697920373457052),(271,74960485221615859089588374),(278,32038895686787773938122796),(279,55314850262481736611979316),(280,35738154827784),(282,4686035998006323953693),(284,106115288604724),(285,63144820480370397701593158669165928508),(286,1148555359772344495),(287,990898032773185693),(288,864792845495894069),(289,1540300898059345987),(290,1116994424628641845),(292,1116998273120665653),(294,314473646274736963220564008998),(295,1860056471401144375),(296,1148539963723579554),(297,11806479192864413949969),(298,125908175888477),(299,1010196854899879905402200621122),(300,563003286044237884),(301,14647975838707683049476),(302,37782658542159797596684305),(303,1416267479735343670697610428981491993435193373),(304,1022421581635739802),(310,1711436584052023325),(312,292768064330965021),(318,9334921797192064974900),(320,1013416031379800116),(321,869298643609600157),(322,1139516821281816738),(323,102815344336948),(324,7342659925882862485639),(325,1139514621251829917),(326,1148544912331382946),(327,17114554551),(328,139101174472756),(330,103915459944500),(331,139100905775156),(332,139100905906228),(333,846777897297674292),(334,101167351906356),(336,468400752277356552),(337,851275997957562420),(338,9408974489714014150812),(339,1135011021691519029),(341,1148524020133707828),(347,58488547095799759462933123253595029532),(348,2576175538225075449395465035399212),(349,14462814842529937571886),(350,11732696719070832541745),(351,14647975838707683139602),(352,106115691282594),(353,1148524020670759074),(354,4095636594410358423596),(356,17114554525),(357,16711598134),(358,1445724207111176252),(361,1148522920622260386),(362,1148557008703864884),(363,1148544913740849359),(366,140204511453359),(369,2293765),(374,101167016550452),(375,76169411045734638318485556),(383,1139514621251829812),(385,1031432079156740148),(386,869299193969295412),(387,13134550210372281212969),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(392,140204712501300),(393,1017935026518900883),(395,869298094457880628),(396,188025011920983),(399,1031448572971753524),(400,106115490046004),(401,6789203555527171481652),(402,1026932878649892996),(405,9408708773485896532020),(407,98530332310453589293457414),(409,84672462872628),(412,8043748802220925706402),(414,8523409190731657134287),(415,999917878962151559),(416,1720444885033271343),(417,136354543149262),(418,1035945575865442438),(419,188022797295635),(421,3837386685926659776553),(422,1032473428561901739074327486470),(423,8449559153043764707381),(427,65894427067769522454855813),(429,972890232944377992),(430,16644276277),(431,125908578541725),(432,1148554258851373191),(433,125906363686964),(434,15053020595190753755202),(435,139101174251677),(436,923326993851793540),(437,9408636703796895031348),(438,932334193106534532),(440,8449478073406662443060),(441,9408623198495906701364),(444,193520556818509),(445,103366442246196),(446,119687567288493311217205314),(447,2535563673064448460008581669249041),(449,139100570230836),(450,77078171657462042869342260),(452,15973589168),(453,125906430500916),(454,1139531663682060340),(455,68916889231292180689322141),(456,1126024165750923316),(457,1148555359436914863),(458,138554371768461),(460,69219046903725342667604021),(465,140203236393136),(467,17114554558),(468,125909249400884),(469,116010826104884),(470,1035950524204638342),(471,1117015317967151310),(472,4686035995257544867895),(474,140202162643145),(479,4686022494354267406391),(480,8302025743848468717728),(483,8781663611061588770958),(485,1139516820946182196),(489,7563957791726800871560),(493,172881056634407381664037072744169768886278),(497,1860038328989442086),(501,1148538315999994054),(502,4686022485558174400572),(503,21103644608692004916113431088352010269),(505,4612122919273859915805),(506,4612122919274128351261),(513,15101255881),(517,15238051006223309529143),(518,4686035998008136097852),(519,115465033918153988346748983),(520,38387896201692564689477661),(523,123709555318944),(526,140203706245335),(527,14362132566),(528,16711950551),(529,16711868617),(534,9408979019155319005346),(535,125908779991241),(536,124826092304153396034289690),(541,1265581320789745743),(552,16912449632),(555,1139540462795194525),(563,140203236532443),(567,140201625485474),(570,14093884496543895789647),(573,1013428677844246688),(574,38387453479834795660140561),(577,1013428677844263072),(579,123709756735648),(584,136354408882380),(586,140204712845519),(590,17114456257),(593,905329638712156295),(598,1148539963052490914),(599,8302034753247350751377),(600,468400752277372945),(603,123709823721665),(607,15436906723),(612,16711680064),(614,8412697201091672654024),(616,77077433585028865186873501),(622,15237483539476121313335),(623,103367843550001706660716583),(625,13208337187768711503919),(628,990895282853224595),(629,1013423728363749521),(632,35738288988177),(637,945824577910268267328631742508),(638,3579091739246523285552),(639,4686035996358532907063),(640,4612172457769041264669),(641,4686035998007800373303),(645,269902968788186869195566759980),(646,19948751844240868136501252),(653,14093884498192760496175),(657,139103322087625),(658,1648386740299874350),(664,129756332417199),(678,13208422760010325221414),(681,2150158270771006118245676664365097),(682,122113314174702019078856733),(684,38386973832963681820311607),(691,1441220604597739537),(700,1720444883154198590),(702,188022327394323),(704,1441221704109383721),(705,120960373563525),(707,1013428676904329349),(720,125909249589357),(726,38387232159450403762200638),(729,4612140932571649646633),(734,15101255837),(736,4685896368825353822246),(737,869298643609600052),(738,1823994134176776196),(739,1842008532686258180),(741,1544804497485185079),(742,120409141018781),(743,3547445),(744,2809864),(745,562985691710414901),(746,119860794826885),(747,3318031),(748,3350799),(749,3481873),(750,3547409),(754,3449113),(756,3514649),(757,3547417),(758,3318043),(759,1148548762367148230),(761,1445725305884565583),(762,72241804080033096134967464),(764,114361021358189),(765,3481897),(766,3547433),(767,1769972931565568044),(768,32039854998555396720312336),(769,1783483730447679532),(770,14499618272979467206722),(771,1819512527466643500),(772,1842030525603495980),(773,32038674262801896899411984),(774,435607954788752551008192305154008006410244),(775,11252991316006586122306),(777,270246217769058312),(778,3121461),(779,3925366737142386083887481836387264635949473836),(781,14094467165),(785,1860034479557951543),(787,3547447),(791,109960961769604),(797,3547457),(798,3252549),(799,3252551),(800,123709958095049),(801,120960373563591),(802,1616826354777866278),(803,14942340130748496445506),(805,14610298737421724516418),(808,1143994578694602878),(809,4612235510912603635741),(810,4612235516959917588540),(811,188024743452742),(813,3449175),(814,125907840344228),(815,3514711),(819,12282208403),(821,855785096552431751),(824,53332622835720),(825,3514721),(826,126034354072493372836585513),(829,3416421),(830,3449189),(832,3383655),(834,3449191),(837,14905541226988472623148),(838,15385147558008749203492),(839,274854729019115366590001463342),(840,1139534414273069190),(842,34088551759880),(843,1585335794821341201),(844,136354073264332),(845,114860939934220949031329852),(846,1148541615004549255),(847,16980386007),(848,4612235513111626752041),(849,9408969986663806894132),(851,1724948480633724969),(852,77075810226508334890238102),(857,139104060145821),(865,2398346974700297912356),(866,1261122258363514951),(867,17047691390),(868,126035128867289459990429732),(872,2080894),(875,224854557499398),(876,1540287703718486023),(877,125908847009988),(878,140204713115831),(879,121509860581509),(880,140204712902846),(881,14905446628856175190060),(885,139104060375197),(886,14497120403),(888,14093884498193632993367),(891,8302034746649273958557),(895,4685909891719199383600),(897,869295894964748445),(898,114861087508177387602452557),(900,1071971074282225837),(901,436899747497435206),(902,14056905430107952029764),(904,106115221438621),(905,4686035998007800348727),(908,869299744127860893),(914,125907840344240),(915,119687567144357779625852969),(920,106115355779234),(921,12986944728738600443921),(924,136349240836228),(926,2576128491667288936085707345477676),(932,1711436585125814331),(954,126035128867289459990233148),(958,1720444885033271358),(960,51682885550088),(962,3383639),(963,3383607),(964,4612122903329531944989),(965,3416445),(966,4612172460519632535612),(967,4612235516962065334364),(968,4612235513113774637133),(971,140203706269907),(973,1589840493758890039),(974,16846127320),(977,127008962584740),(978,3383679),(980,118761350307973),(982,14564196416),(984,136350247157824),(985,14430052485),(986,140203706269883),(988,4686022494356415168604),(989,1148544913472061602),(992,1711505855499567196),(994,127008023060630),(995,14094852773213029253207),(996,1441187619047596049),(997,15503483006),(998,999917878962102407),(1001,292768064330924070),(1004,1860020734655873062),(1006,139104060145843),(1007,262470492037476332793191841836),(1009,7933005284632488460420),(1011,972895731106570441),(1012,15235514564),(1014,139102718148765),(1015,3416373),(1016,869295894495019144),(1017,170978420703292),(1023,125909249630372),(1025,2040009),(1026,193528073035868),(1027,140204713033950),(1028,139103590645956),(1031,1387141674270367780),(1033,12618144956902162448454),(1035,13134545706772720951337),(1036,4686022487209388245054),(1038,436900846740570182),(1042,3579091739247999860806),(1043,1261122258363531460),(1044,1711437685778513980),(1045,1787965337157812228),(1046,3579091739246523301948),(1047,125909249663172),(1048,1071976571437711533),(1049,1441203012411834397),(1050,15973613741),(1051,2040023),(1052,1148556458747240655),(1053,1148555905367113890),(1055,972891882211819653),(1057,3468379737511575330854),(1058,137454121574547),(1059,1135037963283333292),(1064,18790817809),(1065,7674777890300112208007),(1073,139103590695076),(1077,17114833101),(1078,140203706245310),(1079,1441220604597878813),(1080,2629913),(1084,2040033),(1085,1148539962448511138),(1086,1441220604597764125),(1088,7674638264415596716168),(1091,936844940499099788),(1092,1117010917370028164),(1093,17114808495),(1096,314470321470415540720478142508),(1098,1013431976446255264),(1101,188030649032774),(1106,139105000005820),(1108,140204511650014),(1111,1076461478293684399),(1114,421967749342159459622661963987299036446724),(1115,140203236540614),(1118,125909249663177),(1120,1720444885033402430),(1121,1148539963522252962),(1122,1135017067729657917),(1123,1148519072331612326),(1126,14020088513050138124341),(1127,1139547059663855817),(1128,62871559003799854209179781),(1129,1148524020469465248),(1131,1013428677307343008),(1132,14765711561),(1133,139105000005852),(1136,1711436584052072507),(1138,1148554258851373213),(1139,136353871487108),(1142,18790817799),(1144,41786072514566),(1149,436900847076171858),(1151,1148547662855405744),(1152,140200686092433),(1153,9150490364358582894632),(1157,140203236507838),(1159,4612122919274464075836),(1162,1148555359436914878),(1163,140203236311206),(1164,9298167939327409668252),(1166,62870636653085369849487496),(1167,14765744324),(1168,1010265461440143036158426333250),(1171,16644759645),(1173,74961075566961964667256977),(1176,140204712624285),(1180,68725987041367),(1185,140202632265903),(1186,120960776216709),(1187,127008761307337),(1188,1148544913740783817),(1189,140202833731774),(1193,17114456254),(1194,1139548160517439645),(1199,1441187619047546897),(1200,127001042673703),(1204,139102650998985),(1207,14765719699),(1212,1396185707835744309),(1213,140204712960188),(1214,67),(1215,140201625723056),(1217,140204712960220),(1219,1441220604597878837),(1220,140200551743650),(1221,14020088505352482988085),(1226,124809201172684),(1230,4612235510914549817373),(1231,828762948495523990),(1232,140204712763580),(1235,125908847050953),(1238,16846127300),(1241,18790621191),(1242,105015642783906),(1243,136351724003460),(1244,428359293447726618612752400430),(1245,1824030971037630470),(1246,101717107875892),(1247,127008761045158),(1248,9150409305613543809165),(1249,136354543165644),(1250,140204377366732),(1251,3800466180030908203087),(1252,172884213794315999365151217887529065201710),(1253,1148554260462125260),(1254,1148554259522642124),(1256,9408979010358152020125),(1257,1148555355477000287),(1260,262474421489161483201370275844),(1267,16711745632),(1271,127007486189734),(1277,936844940499099784),(1278,74961518311344329976971421),(1280,9335183031809378451618),(1281,1585320401457242129),(1282,140202699489480),(1286,122113314269300151913250860),(1290,16711942240),(1292,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728202,get4 s2728202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd541fb83d50439 0xc2c1b4836d061a 0xd7c18d86ed01fa 0x54c1e68038843b) (w 0xc7c2b087a88073 0xc6c01c821c82a7 0xe621781ff02a6 0x7f20a9c2550d19)) (q (w 0x269a0ffc3e907ce 0x6ec43e421d88aa 0xdb402b8852861b 0xd562358250863f) (w 0xd6401b80350455 0x1ed403e817a806f 0x1f6296849b076e 0x1362020c0410511))) (q (q (w 0x37a144c5130232 0xf9c1cc435f8936 0x1ee42fc878e86d3 0xb744ca43998ae6) (w 0x156c1b9846308aa 0xeb429680de85bb 0xde0208036876f 0xda020c3b70689)) (q (w 0x3141f74345936a 0xa2407e8344818b 0xede3ff85630636 0xfde28189890ef1) (w 0x10be1fb82c10e51 0xa24212875d01fa 0x10a43ac871b0636 0xdc221bc0390836)))) (q (q (q (w 0xd541f1437180ae 0x21440a485e10ef2 0x24c07a806e8293 0x1541ac803d011e) (w 0x4a40a486c103ca 0x1d7407e83710e02 0xa2420d8759084a 0x1e8c3b5831b09b2)) (q (w 0xe4214871b0006 0xc7c1d3800e807b 0x140c3bc8303048e 0x1c6c21b803d0f5a) (w 0x3f40058003076e 0x10a43ac84250eba 0xc6c32e80390836 0xe9c03e86988017))) (q (q (w 0x140c1fb87790082 0x26dc199403d8eb2 0x1ce40e887e90192 0xe9c23440418b16) (w 0x1b04239892b0ef2 0x6cc25282a90376 0x18ec33982e505d2 0x98c2cb86af0d5a)) (q (w 0x1040028583041a 0xf438d83630e02 0x106c3ac80fd0f5a 0x19743d1858b0512) (w 0x186c26c85050ac6 0x1094214875d0016 0x1ffc2b0831b0072 0xc141c589b6800b))))) (q (q (q (q (w 0x6c201ec19702aa 0x230c2a487790a3a 0x74c23482eb0866 0x170c0a187e90416) (w 0x1be2b1875d03a2 0x5240dc80210d81 0xbcc17881290a92 0x8e410687010b86)) (q (w 0x1c6c03787390716 0x2c30d8005007a 0xa24212875d01fa 0x1dac32e831b0b16) (w 0x10a420d87590f46 0x1ffc2b085630072 0x160c36f806c800b 0x16bc20687788017))) (q (q (w 0x74413187e9075e 0x15842ad861b0e72 0x17ac428870080db 0x129c394867706e2) (w 0x16c43bc84730a06 0x3f438d806d086e 0xee42ad841b0eb2 0x1d7436084d90a76)) (q (w 0xd4c00584250852 0x158400283d70786 0xe418d82890ffe 0x144239867080db) (w 0x1f616985b080df 0x1be117806f0e01 0x1de4037803d0081 0x1b04005806d00fa)))) (q (q (q (w 0xf0c1a9853f0a76 0x158400283b907ae 0x3f43ff84d90ab6 0x10a43ac84250eba) (w 0xc6c14480390836 0xc84131890e800b 0x87436983db0e52 0x1db439b831b0c36)) (q (w 0x1fc00281150e02 0x1b641e683c303fe 0x1b04253866d0f0a 0x1d7423983b907ae) (w 0x1dac20d8759084a 0x2e01c84290022 0x2c3bc89c50959 0xf3418d828901fa))) (q (q (w 0xe42005c0390852 0x11cc3c7403d886a 0x1f041c840418ae6 0x8aa036c66f0f16) (w 0x26dc3338373027a 0x12942398779136a 0xfc401e846900da 0x1d64212875d087a)) (q (w 0x7d42c5841b0852 0xfa41a28738807b 0x141401e81f5134e 0x10a400588bd09a6) (w 0xe41448005023a 0x151201ec0fd0636 0x55401f85f503a6 0xfe0fa8011032e)))))) (q (q (q (q (q (w 0x17d411181450a89 0x87c04b826080db 0x152c0d7814502f6 0x1ce403682050a82) (w 0xa2401c8429006e 0x7d4008811d0636 0x2c01e84cf007e 0x26d407e8005022a)) (q (w 0x2e18d828901fa 0x22f42ae89c50b6d 0xdcc3f489a70a5e 0x10bc21e84490da6) (w 0x1de407e831b0512 0x1d64005871b0a06 0x10a4212875d0836 0x22f41c240118072))) (q (q (w 0xa2407e83730a5e 0x1c6c28187790636 0x1d7420d87590016 0xde01c8429084a) (w 0x3f401b82dd0fd1 0x140c3bc831b0512 0x106c3ac800b0e36 0xe421484250eba)) (q (w 0x19dc34d87de806f 0x17ac03482af0f16 0xf605a86950bc6 0x53c344863b10f9) (w 0xd64193834b09ce 0x1474094803d008e 0x12e425e80df0ed6 0x24e4068876d0e6e)))) (q (q (q (w 0xf613c85030ef2 0xb8c362857d0b89 0x17ac3c2855511da 0x165c35786a50c76) (w 0x11c401e84d30a0a 0x1b4c1fa827908d6 0x1db439b8011006e 0x1408a8701085e)) (q (w 0xc6c144800b0e36 0x10943ae841b0eb2 0x2e07e80390852 0x11ac23982510ef1) (w 0x106c3ac831b0512 0xe421484250eba 0x17ac413401181fa 0x9c33b8327006f))) (q (q (w 0xcd401b403d894a 0x101439c81fd0cc2 0x247c1ee83e9117a 0xf421e89a70fd2) (w 0x2c3948011023a 0x106c3ac80050636 0xe421484250eba 0x17ac33b88048017)) (q (w 0x2c1eb86c110a2 0x1d7400281150e02 0x95401c84250852 0x2c1e683c303fe) (w 0x229429882fe800b 0x15844d381650786 0x1ddc28784d30ab6 0x10a418d80fd000a))))) (q (q (q (q (w 0x11941ae40058072 0x2e00280390852 0x1de433989d30949 0x9cc4c5840d0d5a) (w 0x10cc4e540118a0a 0xde16182510b62 0x1ca401b80410ef1 0x156c28285130022)) (q (w 0x3f432e87ff09b2 0x1d64212875d0636 0x2c3bb843d0836 0x4600280390852) (w 0x1e1436c809d1375 0x6a41628607023e 0x9ac13d81e10cda 0xe6425288190f72))) (q (q (w 0x15cc3b68737081a 0x1a641cb807f08e6 0xdc0c58398806f 0x1b4c22a846300fe) (w 0x1de42b9847302ee 0x11541ae403d887a 0x118c24e8698807f 0x1d7401e803f06ba)) (q (w 0x1420d8759084a 0xe4214800b0eee 0x24ac360403d8022 0x5b438d86970cce) (w 0x2840f6880f0da6 0xee40d086af0b9e 0x11b417484a90376 0x22c319866f08e2)))) (q (q (q (w 0xf43d682730d1a 0x2c3bb8011020a 0x1d743b68737087a 0x106c2148759084a) (w 0x5b2005c0050072 0x173c36081ed0d2e 0x68433386af1256 0x11c423682e90952)) (q (w 0x1a3404586330cde 0x46139876d0e6e 0x9cc4c382bd05d1 0x54c362889a807b) (w 0x18cc31a87850bca 0x106c3ac831b0c62 0x1eb400282730852 0x18540f6403f8072))) (q (q (w 0x24401e850b0e92 0x199c49586c1007e 0x11c423986050c56 0x9cc3b687370982) (w 0x44222843f0422 0x106c3ac80050f5a 0xe421284290eba 0x1d241dd850a807b)) (q (w 0x173c33986af094e 0xfe0b581ed0c32 0x18cc253816d05d1 0x10630c87ef0ce6) (w 0x171c20280490ba1 0x10410185570146 0x10604e827306ca 0x6cc04880a30c19))))))) (q (q (q (q (q (q (w 0x129c33b863b0bd6 0x9cc01f80410776 0x22f40ff403f813a 0x2c18d89a70fd2) (w 0x269c1f4892a8083 0x111401e803f0d82 0x1cdc2608011087e 0x2c20d87590eda)) (q (w 0x1421284290eba 0x102008c0390f5a 0x1e14035403d8786 0x11c30889a706b2) (w 0xc6c38d8613101e 0x10a4005841b0eb2 0xe43d6800504e6 0x16842c8403f807a))) (q (q (w 0x80c0a985510ac2 0x1418d87ef0f16 0x6ec008835c80d3 0xfc034863305d2) (w 0x1eb40028273007a 0x1dda008c0390852 0x10a418d80111012 0x46082800b0072)) (q (w 0x2c3928369134d 0x440f08117000a 0x2c1a789a6807b 0xfe01e80050636) (w 0x192c2f5809d04b5 0x204c21f84450cc2 0xeb41288779006e 0xf0c4a38359064e)))) (q (q (q (w 0xf741f388bd072e 0x8c4d387e90082 0xfc00180170236 0x20243bb803d0e02) (w 0x1cdc18d80fd0022 0x1d64212875d0eda 0x1401c841b0852 0x1fa43ff40038016)) (q (w 0xe005831b0006 0x162f2809b057d 0x1f1a005c8ed0dad 0x463d2878508e6) (w 0x83201bc3d50ded 0x14c38040398232 0xfe03d8044807b 0x1061cd82730475))) (q (q (w 0x1c2a029c08305d1 0x4ac01440698882 0xf2014c63b0bfa 0x64c3ac406b821e) (w 0x1be0b4803c80db 0xf203dc143041d 0x7e4105407d83c2 0x25e09387d2811f)) (q (w 0x27ec1b5891d06e5 0x3d63f8803c8193 0xba07ec4250b0d 0x200c379402f884a) (w 0x1b92087c62f0612 0x18ba08ac6f31006 0x4c0fe41179006 0x46e24b833e8233))))) (q (q (q (q (w 0x9f208ec0ef0945 0x1094081412b8796 0x1e00381408207 0x156209ec4f90d1d) (w 0xc0400f41418562 0xee168803a803f 0xf20a2c1d70079 0x76c01e414983b2)) (q (w 0x446088803c829f 0xf20a9c1cb0079 0x8cc01e4165846e 0x5ae11c803c82d3) (w 0xf20c5c1e30079 0x73401e4197839e 0x15e02b803c8343 0xf2089c1130079))) (q (q (w 0x4c401e41af937a 0x4ce099803c8263 0xf209ac1350079 0x4e401e413b8276) (w 0x16e02d803c8273 0xf20adc15b0079 0x4dc01e415d82ba 0x36006803c826f)) (q (w 0xf20b1c1630079 0x51c090403d82ce 0x47e0a3811e8243 0x9220b3c147048d) (w 0x51c12241b1828e 0x51e0a382408373 0x149c3e5830b09d9 0xec20e5c651061e)))) (q (q (q (w 0x5a417e41cd84e6 0x159c50641cf80fa 0x45e08b873883a3 0x15ba0b2c1650ad5) (w 0xde44ec400d801a 0x75e0b480f483a7 0x1ba0ecc16b05ed 0x65c0bd406f829e)) (q (w 0x2408b414f829e 0xff2004c013001e 0x1b7c4a2400f8756 0x16c02b81168027) (w 0xcec09d84f283b7 0x8a4098817a8277 0x78635482d303f6 0x10120f1c5ff0575))) (q (q (w 0x45a0fec407073e 0x11cc36c42038026 0xbfc1c3823c840b 0x15fc28a89a10b32) (w 0x15c09b81d6843b 0x4ee293813a843f 0x47a115c135137d 0x20d40d5411f8056)) (q (w 0x12ca0d5c5270746 0x22117c44f08fe 0x3cc23d84870906 0x122c00442338832) (w 0x12240044237890e 0x40c1ea822f096a 0x8dc25a4103884a 0x44414d422f882e)))))) (q (q (q (q (q (w 0x2211cc1af0532 0x444037423b80ee 0x8840c6816280df 0xe24249800882c7) (w 0x170c152852f1286 0x6360a1829112fe 0x6ac16b83d10011 0x119c24288a90ab6)) (q (w 0x87420e80088357 0x16c0e5421d892a 0x52404a41cb80ae 0xe4a030c0e900c2) (w 0xf204ac22b0ab6 0x231a0a4c197026a 0x8860fa81af0272 0x1eec2f7814f1061))) (q (q (w 0x119c293848d0f6a 0xe614a8038847b 0x86410b81f103c5 0x7c62388a0283c7) (w 0x20ea10bc4530011 0x149c48a80df0456 0x4540d5422b822a 0xf4c11d80928357)) (q (w 0x8ee0c5809381d2 0xa12120c3c90011 0x6a411642458262 0x17411d86c08353) (w 0x20dc493422d80fe 0x5ec0fd82248477 0x15aa0fdc115136a 0x4540db4147828e)))) (q (q (q (w 0x218c08f84d2836f 0x47e28788db0ab6 0x2e4274871901c5 0x2a608a80eb0152) (w 0x105205cc7cd022d 0x106c4a280a90fc6 0x7a424840a9822a 0x106c4a288e70152)) (q (w 0x38e001874a8153 0x43205fc0bf0671 0xbda086c07f107e 0x4540b48229048a) (w 0x118c22a8008844b 0x115419c810c848b 0x454054841b08c6 0xd5a054c35d0e96))) (q (q (w 0x16c18e836f0662 0x104254410d8026 0x1e2c31c8677094a 0x1062f185e90bd6) (w 0x8ec0e688cf0eed 0x2fa123c41b0e52 0x222408b841303d2 0x434123871b0166)) (q (w 0xf94472841b0ef2 0x1d2c08a80a10da6 0x1f9c10140a98152 0x106c1f286670166) (w 0x1f9c00988e68167 0x1c6c00c876b0f8a 0x1d9420d83e50166 0x4e47287790006))))) (q (q (q (q (w 0x7343bb846511b1 0x1de411d80b30e36 0x4c3a5401991ca 0x4c00c874a8027) (w 0x5ea009c0a906ba 0x4541604019822a 0x2ce08a87028153 0xa8a05fc1150515)) (q (w 0x4542e1410d822a 0x73608a828282f7 0xa120f4c11505a5 0x45417f4203822a) (w 0x91e08a887a8477 0x1a42124c1151185 0x4541b64251822a 0x53608a814c84ab))) (q (q (w 0x77212dc1150519 0x45419141dd822a 0x9ee08a873084d7 0xce213ec1150655) (w 0x4541b54283822a 0xa2608a89b4850b 0x1342145c11506e5 0x454500428d822a)) (q (w 0xa6608a8366852b 0xc2151c1150719 0x4543884031822a 0x8fe08a823e854b) (w 0xb52080c1150201 0x45414042bb822a 0xaf608a842c8503 0x2742160c1150fc5)))) (q (q (q (w 0x45406442c3822a 0xb1608a846e8193 0x58a0c6c1150319 0x4540a74163822a) (w 0x78608a81e0829f 0x8f210ec1150439 0x8cc3944115822a 0x51405482f88467)) (q (w 0x9520a2c0b301d6 0x1164004423d8236 0x4e41b801284ab 0x1d7401bc0ed006d) (w 0x11ac169c47305a3 0xb764e184ae85ab 0xbd2112c07d0449 0xea175c0eb039a))) (q (q (w 0x79413d80bb01c2 0x22d201dc0eb058e 0x189c0cc80a3030e 0x1aec35a86a50c22) (w 0x1c4c15a86f10022 0x211c3bc851d0ae6 0x734149828d033a 0x7ac3b6873705f6)) (q (w 0x12ec00987590e36 0x1de2070c7770eca 0x38415482cf0e26 0x1b4c14c80eb0eee) (w 0x4c3ac80030142 0x1f43a5876b0e36 0x3e43b240e18e52 0x1c6c3a5800301c2)))))))) (q (q (q (q (q (q (q (w 0x109411740e18ed6 0x1d743d880f987aa 0x3863a580e1030f 0xbec3bc82a90e25) (w 0x1ddc152810111a6 0xf5c495419981d6 0xc03e8198845f 0x9438d80a10da6)) (q (w 0xa920ccc0130eb2 0x28436981990372 0x1d2c39480e1030e 0x4c402d81d681c3) (w 0x89410189b700b7 0x91a0c3c729058e 0x1a640e481e101b2 0x10343bc849d074e))) (q (q (w 0x61c3bb82a70892 0x1d640e782f704c6 0x5a403e82c70026 0x3843a586d30e52) (w 0xbac02d8116830f 0x1f416381870cce 0x1d2c394821f02d2 0x27643c0405b81c2)) (q (w 0x15cc028879104b2 0x8bc360416988e6 0x98c051809d02d2 0x1d64075876d05f6) (w 0x14415041698026 0x61e0dd81e50d82 0x16c412283151359 0x250c297849d138a)))) (q (q (q (w 0xbec0b481cd0ef2 0x42c27a82c7030e 0x199c07580030eca 0x28436982990eee) (w 0x1dac070874b0e52 0x1b7c067405b80b6 0x2ec13089b7128e 0x40417d827b0076)) (q (w 0xc07582c7054a 0x14ac4fe80188077 0x2ec1ca85450a52 0x173406780d300fe) (w 0xec36940bb8006 0x1de42b9847302ee 0x1d6401287770062 0x1d2c070805b0026))) (q (q (w 0x235c1a140318e52 0x1d743d884b7084a 0xc6394874b0062 0x1e94008851b0279) (w 0xb0a01dc5e10876 0x10202dc86b138a 0x1b8c05a8647088a 0x1db439b871b0ba6)) (q (w 0x37c27740cf8062 0x5f4067813905b6 0x11c404a87b50032 0x943bb846b08da) (w 0x33e29380130eb2 0x119416a82c30ef1 0x34e23587590eee 0xd7423582d30eb1))))) (q (q (q (q (w 0x138206fc0130e96 0x149446681ed0986 0x1b8c349865702de 0x24432389d9037e) (w 0x18e4222898705d2 0x1fbc3c587850d02 0x178c2f085e90082 0x972048c4bb04e6)) (q (w 0x4061b280e1888a 0x33c3b580910169 0x11b43b68737045a 0x37c3bc82c908e2) (w 0xc400187650eb2 0x1d2c009835d01a6 0xba2067c09d0146 0x18e422281ed0aa6))) (q (q (w 0x178c2f480410fde 0x33c08580b504e6 0x11c4236876d0e6e 0xc400187650eb2) (w 0x1d2c009835d01a6 0x12436b81008083 0x18cc222868c819f 0x6ec36b82e906ca)) (q (w 0x8b4049804b0216 0x10402380cf0d82 0xc164876500fe 0x1db439b846d08e2) (w 0xd7406982730eb2 0x1de401880130e96 0x11ac1ae82d101be 0x148c4e140418e96)))) (q (q (q (w 0x62c49540438086 0x1a2c290847c8097 0x13441585c50c06 0x12e1eb804a809b) (w 0x19dc36b80f71241 0x17ac21d832d0f0a 0x34e05a87810bc2 0x1984029c63b00a5)) (q (w 0xf741938405103a 0x37e02383fd06b2 0x173201fc335007d 0x11406e8079017e) (w 0x1a640c780e70692 0x43c4db8137007e 0xfe3338315063a 0xf9c03f80df0459))) (q (q (w 0x34c023803f07fa 0x1194020876d0e6e 0x1dac091871b06ba 0x1de40098759004a) (w 0x132022c74b0062 0xff41f3822d0092 0x1db439b8047007e 0x9bc13280d308ca)) (q (w 0x1043b68737008a 0x1c6c1ae874b013a 0x1d64012876b0246 0xfe01887790026) (w 0x8141bc88f1102d 0xa433086770cfe 0xa604e810b09ea 0x1cdc012876b007e)))))) (q (q (q (q (q (w 0xc3b280410eda 0x4c3ac87790e96 0x18c40e840258062 0x4e44d981ad0b8a) (w 0x1db439b876b0076 0x33a01dc5030e36 0x2764069881d0776 0x28c3b687370076)) (q (w 0x1e441398259013a 0x4c3ac87790ae6 0xc3b280410062 0x1b043a580250eee) (w 0xd74333874b0096 0x943bb85030e36 0x4c3ac80310ef2 0x171421d88ec8077))) (q (q (w 0xec350868b0fbe 0x9643c882b3055a 0x1ddc139857302be 0xc43b68737004a) (w 0x1d9404e80a30082 0x1d643bc874b0006 0x270c37b40258026 0x1d741ea810701da)) (q (w 0x961ae874b004a 0x941ae846500b5 0x1fa445b876a8077 0x207418a83270652) (w 0xfe1cb83bb0d32 0x245c1f181390e35 0x24419380330ed6 0x2d43c086d70bc2)))) (q (q (q (w 0x111401f80cf06ca 0x1db439b890f087a 0x9642d1809d0146 0x1d9400987590082) (w 0xec3bb82730006 0xb243a5822d0062 0x2142019c35d004a 0x24a01fc1b310e2)) (q (w 0x184c36180470376 0x2704066404583d6 0x24ac0ea81df03f6 0x3a4022871b0cce) (w 0x941ae82c900fe 0x22c21e82df0362 0xc3b280330216 0x1ddc13980410e96))) (q (q (w 0x1b02020c0310076 0x9cc0198041007e 0xc6018803b0eee 0x1d7408389cd006d) (w 0x1d2c1ae80250062 0x5140a981cc804b 0x271448540318166 0x2092019c2cf04b6)) (q (w 0x194a01bc44907e6 0x191c3ef86e30aee 0x1061e280088077 0x45a022c2b70949) (w 0x67c1b2404b815a 0x178c33786830016 0x9400981928017 0x2450c86da8027))))) (q (q (q (q (w 0x13614782db12a6 0x1e1400884df07c5 0x654012401188e6 0x1aec2078a1480b7) (w 0x25e431286270cbe 0x1e6009805b004a 0x92045c2631261 0x281437040918d8e)) (q (w 0x22c36540938552 0x21ac049827103ce 0x2442b48803024a 0x22e03c802500b6) (w 0x11ac23889b90491 0x1984029850c8127 0x10243c0881d025a 0xdd44ec80931086))) (q (q (w 0xabc4a982c90012 0x174c06889390552 0x1d043a287470d96 0x200c05180a1013a) (w 0x94000897d0122 0x22c02d82730026 0xb2c012405380f2 0x6dc296821680f3)) (q (w 0x1e2045c86b100e 0x21e4012405380a6 0x14e012816500a6 0x1ae4174847502d9) (w 0x1024330865f0c76 0x28c04e89d9103a 0x103422282590ae6 0x11cc0af82ad04e6)))) (q (q (q (w 0x246395874700f3 0x121c11b88950011 0x20ba04ec427082e 0x51a051c0091432) (w 0x2b60298025014a 0x1d1204ec0ed0139 0x94059c0011006 0x1acc14f811e817f)) (q (w 0x1d0c365850f08ca 0x33601280531006 0x332048c0910e99 0x28423980bf0052) (w 0x336009805300b6 0x24400180290ecd 0x2fc0298079019a 0xa602d801308e6))) (q (q (w 0x1cd433d84f5060d 0x1cac12180030cb2 0xa4401874680f3 0x2fc009805300f2) (w 0x5640124029804a 0x279a014c02900f3 0x2ae05580918006 0xa601280290d8d)) (q (w 0x7a05fc46d04b1 0xd3433a80e508e2 0x1343a184f50016 0xdd439587470166) (w 0x14c05086cb048a 0x21ac3a68273017e 0xa3c16d89530012 0x9405680291006))))))) (q (q (q (q (q (q (w 0x2e03c801300b6 0x85a009c1310445 0x14cc1af401f88c2 0xf3c02040259292) (w 0x1060d088808053 0x79408e88d1022d 0x95a026c3d701de 0xd1c05b4053888a)) (q (w 0x11b41ef85750862 0x2f4004405b8f0a 0x41c1e0879d03fe 0x1e6076845d084a) (w 0x190441c844f04a9 0x2b624680a18006 0x125c08d8215022d 0x114c00f831d0506))) (q (q (w 0xf9420d88d907f6 0xa5c4aa40b792d2 0x2c10640bd8016 0x1fb42b2820c819b) (w 0x32067c00b052e 0x20dc3a5400d8016 0x1a432540d38006 0x11cc39b876d011a)) (q (w 0x1ae005806a80d3 0xc3a640dd81c6 0xaf41d9801e81bf 0x143c4bd89830116) (w 0x1d0409187148117 0x64426480e58e8a 0x4001856b014e 0x34c0c9800b10f2)))) (q (q (q (w 0x22c3a740d381c6 0x22e06f80d30006 0x1ea069c00b0501 0x3fa03dc00b02d6) (w 0x158c1d440df8a3e 0x23e005808e81cf 0x7cc2be81fd065d 0x25f431f882b07c2)) (q (w 0x2c0aa828081ef 0xe6005803881ff 0xfe407d823d0489 0x38a080c00b07ca) (w 0x39c01c410b8ad2 0x156c05140398016 0xe414582c51116 0x42a01cc00b0592))) (q (q (w 0x38a051c0e3034e 0x28c04587130122 0x1fcc10c40e78562 0x23ea085c129118a) (w 0x241ba809307e6 0xabc2248953074e 0xe408586cb0552 0x2443a3893901a2)) (q (w 0x1d3c4be808b0b16 0x28c06e80e70006 0xe607180b301c6 0xe601c80030e29) (w 0xe407180030295 0xe00580e3014e 0xb9431885510fb1 0x32201cc2790ca6))))) (q (q (q (q (w 0x83a045c00b01d2 0x16408b40918016 0x2c103405580aa 0x24e005820a80b3) (w 0x642051c00b0411 0x2c0aa40c98016 0x38e00581f881bb 0x7da073c00b03e9)) (q (w 0x2c148410b8016 0x46e0058296821f 0xa7208ec00b0535 0x2c086411f8016) (w 0x48e005817a821b 0xaaa053c00b014d 0x2c17641258016 0x4e600582ee825b))) (q (q (w 0x3ea09ec00b0475 0x2c35140fb8016 0x51e0058310828b 0x7720a9c00b062d) (w 0x2c03241558016 0x566005826a80cb 0xcca0afc00b04f9 0x2c14241658016)) (q (w 0x586005816082d3 0xdea0b6c00b0515 0x2c15141778016 0x4ae005812a82f7) (w 0xe0a0bec00b03dd 0x2c0a141878016 0x62e00582ba8287 0x5aa0c7c00b050d)))) (q (q (q (w 0x2c089416b8016 0x64600581ae8227 0x762088c00b0221 0x2c0c641938016) (w 0x6560058238831b 0x3a037c00b00dd 0x2c00e400f8016 0x666005821c803b)) (q (w 0x34a005c00b0441 0x5ac06940c98192 0x6860a180a281a7 0x15320d3c10b0031) (w 0x6b612685510c8a 0x2e20d7c28f00fd 0x40205cc7b30836 0x1dda080c7b30836))) (q (q (w 0x40405b86d3046a 0x1d6438d82b10e96 0x24a05bc75d0e52 0x222408f41018226) (w 0x39c03281910202 0x28a05bc003016e 0xa241148131027a 0x47e0c880e7032a)) (q (w 0x2de3ae80b70eb1 0x224042804900e1 0xb9c04180b48093 0x1e6c31885e1094e) (w 0x3d2038c2b1049e 0x1f40c9408382d6 0x44c0484085821e 0x15c09980828113)))))) (q (q (q (q (q (w 0x20e061891880af 0x62044c089022d 0x28c085811100ae 0x5dc03d8113022e) (w 0x22200cc16b0286 0xac090405782ee 0x145c3ee80588113 0x5ac04280a90222)) (q (w 0xd6c2484059821e 0x1ecc48180b90582 0x2140418164810b 0x5ac018408391ce) (w 0x1ecc20d80828063 0x194018874b07ca 0xc05b87590eba 0xc402c80b68063))) (q (q (w 0xc6001875d00ca 0xc041c06500d6 0x1704283825e810b 0x9e432a83b1035a) (w 0x4a415884f50ae6 0xc421187408123 0x20c3a84031810a 0x1d92018c0030062)) (q (w 0xcd408b40838006 0x1bc0d38158810b 0xe74307406f8292 0x129c0e383790632) (w 0x6040d1879b0b96 0x804158814100e2 0x11cc3b687290dfe 0x267a038c03112fa)))) (q (q (q (w 0x19aa051c1910262 0xff2054c191026e 0x76c1f4896f06a2 0xf60bd8197007a) (w 0x39c08089b7023d 0x1c43bb871b0322 0x162c4578846816f 0x65c0c880e7025a)) (q (w 0x64407381590006 0x1ca438d899d0da6 0x11cc03880b70ae6 0x222038c06b0062) (w 0x1bac06783ff0a2e 0x1b4a044c00308ca 0x32c15886311066 0x1ca43bb824f030e))) (q (q (w 0x2de239821102ce 0xde402282bf0c95 0x13f41568726808b 0x4f41f7819d105a) (w 0x206205cc47304c6 0x145c2cf8571018a 0x1db4239808d0172 0x111c41240c38e6e)) (q (w 0x16b41ac832700d2 0x160c48f83dd00fe 0x30c090802b0046 0xc3b284f508e6) (w 0x9d41f784fc8047 0x5ca034c4730382 0x10f4416801504ce 0x1a4239808d0046))))) (q (q (q (q (w 0x180a00ac7370eda 0x54011c2b3055a 0x23405c80cd00d2 0x1cdc23981610da6) (w 0x46200ac0e70eda 0x1fa448f8515128e 0xa540158583017a 0x46c06684650242)) (q (w 0x22015c00301ce 0x156c2ae89470426 0xac28b8457017a 0x1042015c11b08ca) (w 0x15e402240b98af6 0x17cc3d285e50ce6 0x160431886350c72 0x11cc04d80b90c06))) (q (q (w 0x234034802300d2 0x8e3b6873708e6 0x100400a802b0ed5 0x5601880230da6) (w 0x1b4c00a842b0111 0x10043bb871b0046 0xc405b87290062 0x13c05a401580e2)) (q (w 0x180c47683471056 0x1adc13485eb0cb6 0x11cc3be83ed0d76 0x19b2011c5730d42) (w 0x224415c84a500b6 0xe7440e402b88e6 0x1bc401584fb0742 0x267435087910e6e)))) (q (q (q (w 0xc2b984730eca 0x45c039876a8057 0xeec00b819f0d82 0x129425385c500a6) (w 0x1a1433988ed068e 0x1adc35c85eb0cb6 0x17b4333802b0d76 0x8c156868b0c12)) (q (w 0x1c6c350876d0e6e 0x1d944ce86d30a06 0x5e001857308e6 0x1d2a011c6a70681) (w 0xc42398023002e 0x5600a80710e52 0x39200bc12d0241 0x1c52011c0310422))) (q (q (w 0x44018023014e 0x600a84c9002a 0x74a00ac0590eed 0x19b404d821b013e) (w 0x1dac27a80110696 0xa643b687650da6 0x8e00184730eee 0x1ddc087814d0d81)) (q (w 0x8c20585e110a2 0x4ac0a9402388e6 0x1c6c06e8777021e 0xc400080150046) (w 0x9fc0bc40158e96 0x6d43dc80270496 0x112410d890f0f22 0x202011c57308e6))))))))) (q (q (q (q (q (q (q (w 0x684089842b0aca 0x8c369807b0032 0x10044be876d0eca 0x40b580150062) (w 0x6243c740198006 0x11cc3c88939081a 0x1782013c97d0ae6 0x1b043b588510022)) (q (w 0x13a411f804d0176 0x9a008c14301d6 0x4421e8245072e 0x1b4c23984ff0b16) (w 0x25f43b687650046 0xc4000874b0006 0x6a2008c019002a 0x1ee40da824b04fe))) (q (q (w 0x5f43698449081a 0x15cc008876d0e36 0x416f8473002a 0x600080a50062) (w 0x60008a150eb9 0x3da008c44b1391 0x20a00ac8ed05c6 0x66000849f0156)) (q (w 0x564333804b0145 0x1332011c0e70202 0xf9419e83f9089e 0x1142013c0030832) (w 0x1b4000849f0d3e 0xc620180008057 0x1daa022c5bd0001 0xec41df83ed01be)))) (q (q (q (w 0x1143698279004e 0x25f42b98001093e 0xac401580310eda 0x2013c0010466) (w 0x1c6a013c0270842 0x9c21080010162 0x2743ac40278002 0x32018c001004e)) (q (w 0x242006c001084e 0x1c82022c001093e 0x1b3400680450192 0x1cbc00c802b0062) (w 0x29c38b841f0eaa 0x3601380010eb2 0xfb2013c0430e95 0x3441d886550022))) (q (q (w 0x1db400686d304f2 0x642b982b10e6e 0x403c874a8023 0x8644b088c08057) (w 0xc63c387a50c46 0x18c4015886f0da5 0xefa015c76b0062 0x1b4c00882790a42)) (q (w 0x15cc000874b00f2 0x1ddc015c2b10056 0x1ca4000800d004e 0xc60c8871b02d6) (w 0x5ec12881330079 0x127c228845b0e96 0xc4015803d8002 0x3040b2402b801a))))) (q (q (q (q (w 0x40402b8117025a 0x11409c80a8808b 0x39c0808023136e 0xb7c2c5802b0e36) (w 0x1ca2011c031007a 0x8e000802301a6 0x25a015c565071d 0x461588011037a)) (q (w 0xc086802b02b1 0xc94090800e8057 0x1d4443800700c6 0xf64015817102ea) (w 0x1e422e84f10d82 0x1ddc008800301da 0xb7c1588167004e 0x1e38d80230002))) (q (q (w 0x1ca407980f90e95 0x24a003c001000e 0x21a007c003002e 0x1cf42d2839d074a) (w 0x164c221844b06ca 0x18dc3d2878b0bb6 0x71412986310c66 0x182413c857300a2)) (q (w 0x5e08382dc8023 0x26dc31d830d0041 0x20a403b84eb0d5e 0x3c400b843d0686) (w 0xacc15680110d82 0x1432540118552 0x11e423b85070c6a 0x341f6865505ca)))) (q (q (q (w 0x4413c80190ae6 0x1ddc2b982790d42 0x109403c80430da6 0x8c006801907aa) (w 0x3fc39487370eda 0x163a580070002 0x600288790001 0x7c0048493036d)) (q (w 0x164358147058a 0x1e3bb80010ef2 0xc4a006c24511b1 0x45c1fc891901c6) (w 0xf941da800d06c2 0x162c201841b0f66 0x3600087790eb2 0x32008c2af0f91))) (q (q (w 0xc00384db097e 0xca401b400d8e96 0x1a74050401788e2 0x3f40178117020e) (w 0x19bc00e86c88033 0x14c2f885070d2e 0x9dc04c80c70fbe 0xeec4e3401f855e)) (q (w 0x6c3ba402188e2 0x70c31e86330462 0x1f7c32585090ace 0x7e157801f01c2) (w 0x7402483810995 0x19dc33785dd0cf6 0x17c42838697077a 0x1b8c06387df0bae)))))) (q (q (q (q (q (w 0x76157827705c2 0x128402481850995 0x137433d85db0036 0x18c431986370462) (w 0x14242b381c30c7a 0x14c3ef864b0bb2 0xdfc15784bb088a 0xb342b3401b8042)) (q (w 0x6c12e87df0a12 0xabc010801f003a 0x5b200dc4bb06fe 0x3a401480610082) (w 0xb2400d86c100ba 0x643ae893901a2 0x1c2c5808312fa 0x3438d87790eda))) (q (q (w 0xddc38640198002 0x76283878d0b2e 0xec30085090f19 0x182a00fc44904f2) (w 0x19f417484cb02fe 0xddc35786ab0c76 0x7c283878d0b2e 0x1e24157844904f2)) (q (w 0x5c49c80d10036 0x2b43ae401b8976 0x25f400c86d30036 0x1db4003858b0106) (w 0x4006871b0ef2 0x51442240078e96 0xb64009400d822e 0x472009c19101ce)))) (q (q (q (w 0xd40f4811102c6 0x3409b82270446 0x644073810102b2 0x12fc00387790026) (w 0xc00082df09b6 0x27bc1228642800f 0x434066400d922e 0xfa4006815b026a)) (q (w 0xe5447f401381c6 0x17540c7802d029e 0x76c08b8113063a 0x4e001813b0026) (w 0xfa4047815d0019 0x4c000806f0396 0x22006c2c90316 0x66c2b1851905ae))) (q (q (w 0x53c0898067019a 0x1ed408b816d021a 0xb2407d80af012a 0x1c3b585270932) (w 0x43ac83e50ef2 0xcdc1f589188027 0x1de429381990836 0x4c3a5800107ca)) (q (w 0x1dac3bc87590356 0x1c22009c001000e 0x8ac03f8009029e 0x11ac43680250f6a) (w 0x11243c4890f0552 0x1ddc00686d304f2 0x1dac0098527000a 0x43bc871b000e))))) (q (q (q (q (w 0x4543b5400d8e96 0x343ae8779000e 0x2c3b5400d8002 0x4003800d0ef2) (w 0x43bc400780d6 0x63416781928017 0x1c394874b00fa 0x78a003c06b0016)) (q (w 0x4094821909c6 0x38c007400b800e 0xabc0938038801b 0x11c4399400f800e) (w 0x9b42c985750fbe 0x14043c586730a0e 0x94c0e286330c72 0x1c22485b304f2))) (q (q (w 0xf5c02a808a8027 0x1c0e284b08033 0x8600086d08037 0x240407789fb0245) (w 0x1c00180648047 0x1b04023808a804b 0x9e0038851016a 0x442b381f10fbd)) (q (w 0x18e449c80d10d2e 0x462f586770bd2 0x3a449588d10019 0x9c00886c102d2) (w 0x1ddc3b682c900fe 0x360038803000a 0x189c2f587850029 0x141c2cb86af0d4a)))) (q (q (q (w 0x4c3018471003e 0x3c13c85b3121e 0x24e400686d30892 0x59c002877701a2) (w 0x1d943b6897d05be 0x1c01080251006 0xf5c011400d8006 0x214405a86c1008e)) (q (w 0x1c01088030e52 0x60c28481088023 0x1dac27a84bb0016 0x1a0400287770066) (w 0x178c2f0867b0f0e 0x1db400687290022 0x1c01088030eca 0x2e401871b0006))) (q (q (w 0x2c006c8030eb9 0x200c36e87768017 0x6442886c08023 0x4e00388030cce) (w 0x5bc08281a502a1 0x159c1318269019a 0x17ec31c895f0366 0x71400985e70bd2)) (q (w 0x199c00c86c100a2 0x200c3b680e70422 0x400380210022 0x5c00e864a8027) (w 0x5613c80bf0892 0xdf41ac8327006d 0x21b40048375062a 0x52004c527025e))))))) (q (q (q (q (w 0x243b5800709ea 0x1b0404d8047057e 0x1cdc3b6803f016a 0x200c032876504f2) (w 0xb92004c003000e 0x18e447082e9027e 0x242f185e90f16 0x9e42d982db035e)) (q (w 0x1d9400986d30892 0x4410888030eda 0xc00080070042 0x3640af40018016) (w 0x1ca406e812502aa 0x400640099006 0x6010800b0012 0x5a404583d30481))) (q (q (w 0x1c1430b400981d2 0x1e2c31c86770fbe 0x7040de82e10cf6 0x1a542f185e90bd6) (w 0x1c03280b502ae 0xb24004400b8006 0x3c00e801e8013 0x2436588c50892)) (q (w 0x34449c800b008e 0xca435e80050e9a 0x1c54094834b0036 0x1d0c27a872b0e8e) (w 0x2cc3a0814b00ca 0x1c00080210e96 0x43a580a70006 0x5943d480848003)))) (q (w 0x36c06a8797078e 0xd0c4a5852d01ae 0x200c212848d0c82 0xe00080210206) (w 0x1805f0001 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h11 h12 h15 h16 h28 h36 h44 h58 h59 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728202 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u10 Z1305 10),Z2170,Z3519⟩,⟨Z353,Z1527,(R u79 Z2412 79),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z4031 u60 60)⟩,⟨(R u21 Z1078 21),(R u37 Z1912 37),(R u121 Z3137 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1384,Z2255,Z3575⟩,⟨(R u12 (R u10 Z471 10) 12),Z1547,Z2437,Z3866⟩,⟨Z932,(R u106 Z1755 106),Z2824,Z4069⟩,⟨(R u21 Z1131 21),(R u37 Z1970 37),(R (R Z3210 u122 122) u128 128),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u76 76),Z2333,Z3639⟩,⟨(R u79 Z656 79),(R u79 Z1582 79),Z2541,(R Z3915 u60 60)⟩,⟨Z982,Z1811,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4105 u36 36)⟩,⟨Z1193,Z2042,Z3322,Z1193⟩⟩,⟨⟨Z287,Z1496,(R u106 Z2372 106),Z3724⟩,⟨(R u79 Z771 79),Z1608,(R Z2615 u59 59),Z3992⟩,⟨Z1026,(R u37 Z1875 37),(R u121 Z2942 121),Z4140⟩,⟨(R u120 Z1226 120),(R u57 Z2080 57),Z3432,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1337 u74 74) u122 122),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3525⟩,⟨(R Z379 u16 16),Z1533,Z2416,Z3792⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2771,Z4040⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),(R u121 Z3150 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1392 u123 123),(R u106 Z2263 106),Z3596⟩,⟨(R u79 Z551 79),Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3875⟩,⟨Z945,Z1782,(R u120 Z2838 120),(R Z4076 u60 60)⟩,⟨(R u21 Z1144 21),(R u101 Z1986 101),(R (R Z3234 u59 59) u64 64),(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1446 u76 76),Z2345,Z3663⟩,⟨Z707,Z1586,(R Z2565 u58 58),Z3948⟩,⟨Z992,Z1846,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4109 u36 36)⟩,⟨(R Z1206 u56 56),(R u120 Z2047 120),Z3328,(R Z1206 u56 56)⟩⟩,⟨⟨Z293,Z1504,Z2379,Z3755⟩,⟨(R u79 Z805 79),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2636,Z4000⟩,⟨(R Z1041 u116 116),(R u101 Z1890 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z4149⟩,⟨Z1235,(R u121 (R u106 Z2100 106) 121),Z3437,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,(R Z2219 u123 123),Z3563⟩,⟨Z403,Z1539,(R u79 Z2421 79),Z3823⟩,⟨Z920,Z1712,(R u120 Z2791 120),Z4049⟩,⟨(R u85 Z1107 85),(R u101 Z1939 101),(R (R Z3180 u58 58) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1424,Z2299,Z3614⟩,⟨(R u79 Z557 79),Z1560,(R Z2484 u128 128),Z3880⟩,⟨Z967,Z1796,(R u120 Z2842 120),Z4084⟩,⟨(R u85 Z1166 85),(R u101 Z1997 101),(R (R Z3259 u123 123) u128 128),(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1470,Z2359,Z3670⟩,⟨(R Z722 u74 74),(R u79 Z1591 79),Z2586,Z3956⟩,⟨(R Z1010 u28 28),Z1859,(R u57 Z2925 57),Z4124⟩,⟨Z1216,(R u120 Z2051 120),Z3341,Z1216⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1512,Z2387,Z3760⟩,⟨(R u79 Z812 79),Z1643,(R (R Z2644 u116 116) u123 123),(R Z4011 u60 60)⟩,⟨(R u85 Z1060 85),(R u101 Z1896 101),Z3105,Z4158⟩,⟨(R u57 Z1248 57),(R u106 Z2144 106),Z3488,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z1366 u11 11) u28 28) u59 59),(R u106 Z2250 106),Z3569⟩,⟨(R Z455 u74 74),Z1543,(R u79 Z2427 79),Z3835⟩,⟨Z927,Z1751,(R u120 Z2795 120),Z4060⟩,⟨(R u85 Z1112 85),(R u37 Z1959 37),(R (R Z3205 u122 122) u128 128),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1431,(R u101 Z2322 101),Z3618⟩,⟨(R u79 Z645 79),(R Z1574 u15 15),Z2488,Z3885⟩,⟨Z971,Z1800,Z2858,(R Z4098 u60 60)⟩,⟨(R u85 Z1171 85),Z2011,Z3317,(R u85 Z1171 85)⟩⟩,⟨⟨Z180,(R u85 Z1482 85),(R u106 Z2366 106),Z3718⟩,⟨(R u79 Z757 79),Z1597,(R (R Z2593 u116 116) u122 122),Z3982⟩,⟨(R Z1015 u28 28),(R Z1867 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4130 u60 60)⟩,⟨Z1220,(R u120 Z2057 120),Z3390,Z1220⟩⟩,⟨⟨(R u79 Z343 79),Z1516,Z2399,Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u128 128),(R u37 (R u21 Z2716 21) 37),Z4018⟩,⟨(R u85 Z1073 85),(R u37 Z1907 37),(R u57 Z3117 57),(R Z4166 u60 60)⟩,⟨(R u121 Z1271 121),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3510,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1310 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨Z372,Z1529,Z2413,Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z4035⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),(R u121 Z3138 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1389 u123 123),Z2257,Z3577⟩,⟨(R u12 (R u10 Z473 10) 12),Z1548,(R (R Z2456 u44 44) u64 64),Z3868⟩,⟨Z934,(R u106 Z1758 106),(R Z2829 u56 56),Z4070⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),Z3211,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1443 u76 76),Z2339,Z3641⟩,⟨(R u79 Z657 79),Z1583,Z2554,Z3942⟩,⟨Z983,Z1813,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4106 u36 36)⟩,⟨Z1196,(R u120 Z2043 120),Z3323,Z1196⟩⟩,⟨⟨Z288,Z1500,(R u106 Z2373 106),Z3733⟩,⟨(R u79 Z773 79),(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),(R Z3993 u36 36)⟩,⟨Z1036,(R u37 Z1878 37),(R u121 Z2943 121),Z4143⟩,⟨(R u120 Z1227 120),(R u57 Z2083 57),Z3433,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1338 u74 74) u122 122),Z2203,Z3545⟩,⟨Z400,Z1536,(R u79 Z2417 79),Z3816⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),(R Z2776 u56 56),Z4044⟩,⟨(R u85 Z1103 85),(R u101 Z1936 101),Z3158,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1393 u123 123),(R Z2274 u76 76),Z3608⟩,⟨Z554,Z1554,Z2466,Z3876⟩,⟨Z946,Z1783,(R u120 Z2839 120),(R Z4079 u36 36)⟩,⟨(R u85 Z1156 85),(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1449 21),Z2349,Z3665⟩,⟨(R Z718 u74 74),(R u79 Z1587 79),(R Z2566 u58 58),(R Z3949 u36 36)⟩,⟨Z1001,Z1848,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R Z4111 u36 36) u60 60)⟩,⟨Z1213,Z2048,Z3333,Z1213⟩⟩,⟨⟨(R Z296 u69 69),Z1507,Z2382,Z3756⟩,⟨(R u79 Z806 79),Z1633,Z2639,Z4002⟩,⟨(R u21 Z1046 21),(R u101 Z1892 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R Z4151 u60 60)⟩,⟨(R u57 Z1239 57),(R u121 Z2102 121),Z3439,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1363 u28 28) u59 59),(R Z2220 u123 123),Z3564⟩,⟨Z404,Z1540,(R u79 Z2424 79),Z3824⟩,⟨Z923,(R (R Z1734 u36 36) u42 42),(R u120 Z2792 120),Z4050⟩,⟨(R u85 Z1108 85),(R u101 Z1940 101),(R (R Z3181 u58 58) u64 64),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1425,(R u101 Z2304 101),Z3615⟩,⟨Z558,Z1562,(R Z2485 u128 128),Z3881⟩,⟨Z968,Z1797,Z2849,Z4086⟩,⟨(R u85 Z1167 85),(R u101 Z1998 101),(R (R Z3260 u123 123) u128 128),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1475 85),(R u106 Z2361 106),Z3689⟩,⟨(R Z723 u74 74),Z1592,(R (R Z2588 u116 116) u122 122),(R Z3958 u60 60)⟩,⟨(R Z1011 u28 28),Z1862,(R u57 Z2926 57),Z4126⟩,⟨(R u120 Z1217 120),(R u120 Z2053 120),Z3351,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1513,Z2388,Z3762⟩,⟨(R u79 Z813 79),Z1644,(R (R Z2645 u116 116) u123 123),(R Z4012 u60 60)⟩,⟨(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4159⟩,⟨(R u57 Z1251 57),(R u106 Z2145 106),Z3505,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1369,(R u106 Z2251 106),Z3570⟩,⟨(R u12 (R u10 Z460 10) 12),Z1544,(R u79 Z2428 79),Z3841⟩,⟨Z928,(R u106 Z1752 106),Z2804,(R Z4062 u60 60)⟩,⟨Z1128,(R u37 Z1960 37),(R (R Z3206 u122 122) u128 128),Z1128⟩⟩,⟨⟨(R u65 Z126 65),Z1433,Z2325,Z3619⟩,⟨(R u79 Z647 79),(R Z1577 u15 15),(R u57 Z2490 57),Z3886⟩,⟨Z972,Z1801,(R u120 Z2888 120),Z4100⟩,⟨Z1182,Z2020,Z3318,Z1182⟩⟩,⟨⟨Z183,(R u85 Z1488 85),(R u106 Z2367 106),Z3719⟩,⟨(R u79 Z758 79),(R u79 Z1598 79),Z2594,Z3984⟩,⟨Z1017,(R Z1868 u116 116),(R u121 Z2939 121),Z4136⟩,⟨(R u120 Z1221 120),Z2059,Z3395,(R u120 Z1221 120)⟩⟩,⟨⟨(R u79 Z344 79),Z1518,(R Z2404 u15 15),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u128 128),(R u37 (R u21 Z2720 21) 37),(R Z4022 u36 36)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u57 Z3118 57),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z1274 121),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3512,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1325,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3522⟩,⟨(R Z377 u16 16),Z1530,Z2414,Z3787⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2753,Z4037⟩,⟨(R u21 Z1082 21),(R u101 Z1932 101),(R u121 Z3143 121),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1390 u123 123),(R u106 Z2260 106),Z3578⟩,⟨(R (R u10 Z484 10) u42 42),Z1550,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3873⟩,⟨Z936,Z1761,(R Z2830 u56 56),Z4073⟩,⟨(R u21 Z1140 21),(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),(R u21 Z1140 21)⟩⟩,⟨⟨Z139,(R Z1444 u76 76),Z2343,Z3645⟩,⟨(R u10 Z690 10),Z1584,(R Z2562 u58 58),Z3945⟩,⟨Z985,Z1817,(R u120 (R Z2908 u116 116) 120),(R Z4107 u36 36)⟩,⟨Z1199,Z2044,Z3325,Z1199⟩⟩,⟨⟨Z289,Z1501,(R u106 Z2374 106),Z3746⟩,⟨(R u79 Z775 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2618 u59 59),(R Z3994 u36 36)⟩,⟨(R Z1037 u116 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),(R Z4145 u60 60)⟩,⟨(R u120 Z1228 120),(R u121 (R u106 Z2093 106) 121),Z3434,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1339 u74 74) u122 122),Z2214,Z3546⟩,⟨Z401,Z1537,(R u79 Z2418 79),Z3817⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),(R Z2777 u56 56),Z4045⟩,⟨(R u85 Z1104 85),(R u101 Z1937 101),Z3178,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z87 u74 74),Z1421,(R u37 Z2278 37),Z3610⟩,⟨(R u79 Z555 79),Z1557,(R Z2482 u128 128),Z3878⟩,⟨Z956,Z1785,(R u120 Z2840 120),(R Z4080 u36 36)⟩,⟨(R u85 Z1157 85),(R u101 Z1995 101),(R Z3237 u59 59),(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1452 21),(R Z2354 u42 42),Z3666⟩,⟨(R Z719 u74 74),Z1588,(R Z2567 u58 58),Z3951⟩,⟨Z1005,Z1849,(R u57 Z2923 57),(R Z4112 u36 36)⟩,⟨Z1214,(R u120 Z2049 120),Z3337,Z1214⟩⟩,⟨⟨(R Z297 u69 69),Z1510,Z2383,Z3758⟩,⟨(R u79 Z807 79),Z1637,(R (R Z2641 u116 116) u123 123),Z4004⟩,⟨(R u21 Z1052 21),(R u101 Z1894 101),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4156 u60 60)⟩,⟨(R u57 Z1242 57),(R u121 Z2106 121),Z3447,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2221 u123 123),Z3566⟩,⟨Z405,Z1541,Z2425,Z3825⟩,⟨Z924,(R u106 Z1749 106),(R u120 Z2793 120),(R Z4053 u36 36)⟩,⟨(R u85 Z1109 85),(R u101 Z1941 101),(R Z3183 u58 58),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1427,(R u101 Z2310 101),Z3616⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1566,(R Z2486 u128 128),Z3882⟩,⟨Z969,Z1798,Z2850,Z4087⟩,⟨(R u85 Z1168 85),(R u101 Z1999 101),(R (R Z3262 u123 123) u128 128),(R u85 Z1168 85)⟩⟩,⟨⟨Z174,(R u85 Z1478 85),(R u106 Z2362 106),Z3690⟩,⟨(R u79 Z753 79),(R u79 Z1595 79),(R (R Z2589 u116 116) u122 122),Z3959⟩,⟨(R Z1013 u28 28),(R Z1865 u116 116),(R u57 Z2927 57),Z4127⟩,⟨(R u120 Z1218 120),(R u120 Z2054 120),Z3352,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1514,Z2390,Z3763⟩,⟨Z817,Z1653,Z2651,Z4014⟩,⟨(R u85 Z1066 85),Z1905,(R u57 Z3111 57),Z4161⟩,⟨(R u121 Z1265 121),(R u106 Z2154 106),Z3508,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1372,(R u106 Z2252 106),Z3572⟩,⟨(R u12 (R u10 Z462 10) 12),Z1545,Z2429,Z3854⟩,⟨Z929,(R u106 Z1753 106),Z2806,Z4066⟩,⟨Z1129,(R u37 Z1961 37),(R (R Z3207 u122 122) u128 128),Z1129⟩⟩,⟨⟨(R u65 Z127 65),Z1435,Z2329,Z3620⟩,⟨(R u79 Z648 79),(R Z1579 u15 15),(R u121 Z2516 121),(R Z3906 u36 36)⟩,⟨Z979,Z1808,(R u120 Z2889 120),Z4102⟩,⟨Z1187,Z2026,Z3319,Z1187⟩⟩,⟨⟨Z186,(R u85 Z1490 85),(R u106 Z2368 106),Z3721⟩,⟨(R u79 Z759 79),(R u79 Z1599 79),Z2604,Z3986⟩,⟨Z1018,(R Z1869 u116 116),(R u121 Z2940 121),(R Z4138 u60 60)⟩,⟨(R u120 Z1223 120),Z2064,Z3399,(R u120 Z1223 120)⟩⟩,⟨⟨(R u79 Z346 79),Z1519,(R Z2408 u15 15),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1657 u128 128),(R u101 (R u85 Z2736 85) 101),Z4025⟩,⟨Z1076,(R u37 Z1909 37),(R u57 Z3124 57),Z1076⟩,⟨(R u121 Z1277 121),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3515,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1336 u122 122),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3524⟩,⟨(R Z378 u16 16),Z1532,(R u79 Z2415 79),Z3789⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2770,(R Z4038 u36 36)⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),(R u121 Z3144 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1391 u123 123),(R u106 Z2261 106),Z3579⟩,⟨(R u79 Z550 79),Z1551,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3874⟩,⟨Z941,Z1765,(R u120 Z2837 120),Z4074⟩,⟨(R u21 Z1143 21),(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R Z1445 u76 76),Z2344,Z3661⟩,⟨(R Z695 u16 16),(R u79 Z1585 79),(R Z2563 u58 58),Z3946⟩,⟨Z989,Z1845,(R (R u120 Z2909 120) u128 128),(R Z4108 u36 36)⟩,⟨(R Z1205 u56 56),(R u120 Z2045 120),Z3327,(R Z1205 u56 56)⟩⟩,⟨⟨Z290,Z1503,Z2375,Z3752⟩,⟨(R u79 Z776 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2620 u59 59),Z3998⟩,⟨(R Z1040 u116 116),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4146⟩,⟨Z1229,(R u121 (R u106 Z2096 106) 121),Z3436,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1340 u74 74) u122 122),(R Z2217 u123 123),Z3551⟩,⟨Z402,Z1538,Z2420,Z3820⟩,⟨Z904,(R u101 (R u65 Z1704 65) 101),(R u120 Z2790 120),(R Z4047 u60 60)⟩,⟨(R u85 Z1106 85),(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1422,(R u37 Z2291 37),Z3613⟩,⟨(R u79 Z556 79),Z1558,Z2483,Z3879⟩,⟨Z959,(R Z1788 u36 36),(R u120 Z2841 120),Z4083⟩,⟨(R u85 Z1159 85),(R u101 Z1996 101),(R (R Z3258 u123 123) u128 128),(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1461 21),(R u106 Z2356 106),Z3668⟩,⟨(R Z720 u74 74),(R u79 Z1589 79),Z2574,Z3952⟩,⟨Z1008,Z1855,(R u57 Z2924 57),(R Z4113 u36 36)⟩,⟨(R u120 Z1215 120),Z2050,Z3339,(R u120 Z1215 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1511,Z2385,Z3759⟩,⟨(R u79 Z811 79),Z1638,(R (R Z2642 u116 116) u123 123),Z4008⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R (R (R Z3104 u116 116) u122 122) u128 128),(R Z4157 u60 60)⟩,⟨(R u57 Z1245 57),(R u121 Z2109 121),Z3458,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2222 u123 123),Z3568⟩,⟨(R u65 Z443 65),Z1542,(R u79 Z2426 79),Z3830⟩,⟨Z925,Z1750,(R u120 Z2794 120),Z4055⟩,⟨(R u85 Z1111 85),Z1958,(R (R Z3184 u58 58) u64 64),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1429,(R u101 Z2317 101),Z3617⟩,⟨(R (R Z639 u5 5) u15 15),Z1571,(R Z2487 u128 128),Z3883⟩,⟨Z970,Z1799,Z2852,(R Z4097 u60 60)⟩,⟨(R u85 Z1170 85),Z2009,(R Z3263 u123 123),(R u85 Z1170 85)⟩⟩,⟨⟨Z177,(R u85 Z1481 85),Z2365,Z3716⟩,⟨(R u79 Z756 79),(R u79 Z1596 79),(R (R Z2591 u116 116) u122 122),Z3960⟩,⟨(R Z1014 u28 28),Z1866,(R u57 Z2928 57),Z4128⟩,⟨Z1219,(R u120 Z2056 120),Z3388,Z1219⟩⟩,⟨⟨(R u79 Z335 79),Z1515,Z2394,Z3764⟩,⟨Z819,(R Z1654 u128 128),(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨(R u85 Z1068 85),(R u37 Z1906 37),(R u57 Z3112 57),(R Z4165 u60 60)⟩,⟨(R u121 Z1268 121),(R (R u106 Z2164 106) u122 122),Z3509,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1375,Z2254,Z3574⟩,⟨(R u12 (R u10 Z470 10) 12),Z1546,Z2435,Z3861⟩,⟨Z930,Z1754,Z2823,(R Z4067 u36 36)⟩,⟨(R u21 Z1130 21),(R u37 Z1969 37),(R Z3209 u122 122),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1438,Z2332,Z3635⟩,⟨Z651,Z1580,Z2537,Z3909⟩,⟨Z980,Z1809,(R u120 Z2901 120),(R Z4104 u36 36)⟩,⟨Z1190,(R (R Z2034 u36 36) u56 56),Z3321,Z1190⟩⟩,⟨⟨Z284,(R u85 Z1493 85),Z2371,Z3722⟩,⟨(R u79 Z765 79),Z1606,Z2613,Z3988⟩,⟨Z1020,(R Z1870 u116 116),(R u121 Z2941 121),Z4139⟩,⟨(R u120 Z1224 120),(R u57 Z2076 57),Z3417,(R u120 Z1224 120)⟩⟩,⟨⟨(R Z349 u69 69),Z1520,Z2411,Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1658 u128 128),(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),(R u121 Z3132 121),(R u21 Z1077 21)⟩,⟨Z1288,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3517,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
