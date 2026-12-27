import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362173526) (lf 57349) (lf 57349)) (lf 26391030841380) (lf 7449747535) (lf 9224480056518695862450)) (node (lf 92919001325703) (lf 11745419407) (lf 1108007568553951382) (lf 3277089)) (node (lf 10182836929063844724740) (lf 16711622837) (lf 15504023779) (lf 3285391)) (node (lf 105014031999119) (lf 15369609413) (lf 7584194661) (lf 15033172003))) (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 1712209) (lf 1153058410180968632)) (node (lf 13758472325) (lf 11879702697) (lf 1810525) (lf 3309867)) (node (lf 5838675991) (lf 12550824091) (lf 1892455) (lf 126453501706256)) (node (lf 811043) (lf 14027382981) (lf 7584211023) (lf 11274977320))) (node (node (lf 13221666949) (lf 1925307) (lf 132506252353741) (lf 17248952545)) (node (lf 2951623176328392572936) (lf 3959857203) (lf 6510338127) (lf 3342661)) (node (lf 13745439023113) (lf 516143) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 95119098552453) (lf 876635) (lf 62129789829200) (lf 12080472116))) (node (node (lf 11208351879) (lf 15906218125) (lf 51132995624981) (lf 3244303)) (node (lf 3025491222364862709779) (lf 6936804533563976614036) (lf 53332689952801) (lf 3162451)) (node (lf 10671579283) (lf 140750240546992) (lf 136904835899561) (lf 1294443)) (node (lf 56627600613383) (lf 6241755205) (lf 679987) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 6375989263) (lf 16712130791)) (node (lf 9731907717) (lf 16040452239) (lf 1794139) (lf 3227941)) (node (lf 99516071190675) (lf 16711622825) (lf 55531981545509) (lf 3187075)) (node (lf 999886538786652302) (lf 56630687948871) (lf 7584194605) (lf 15435874339))) (node (node (node (lf 2483134469) (lf 16108052592) (lf 2483134469) (lf 2483134469)) (lf 876589) (lf 62128917192781) (lf 884828)) (node (lf 87420906365063) (lf 11879686313) (lf 53332555767885) (lf 3260721)) (node (lf 87421443301523) (lf 4094124085) (lf 61029808136231) (lf 136349106503696)) (node (lf 1859747) (lf 15637995657) (lf 110620845065368920025317422) (lf 126455112319016))) (node (node (lf 1543577607) (lf 4094042157) (lf 16174948497) (lf 3195139)) (node (lf 936828446616682632) (lf 12550840499) (lf 123710025195735) (lf 3293511)) (node (lf 13745371906056) (lf 12819341497) (lf 136904835916005) (lf 136349643374616)) (node (lf 125905424130181) (lf 1794253) (lf 141303419363537) (lf 1597524))) (node (node (lf 13356032135) (lf 7449485359) (lf 46734747664404) (lf 3277077)) (node (lf 12013723795) (lf 9002857884217955877012) (lf 53332622835744) (lf 3178845)) (node (lf 102815008776339) (lf 581699) (lf 16175145129) (lf 11274616867)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 2007267) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 14027448463) (lf 141303956300009)) (node (lf 92919001391241) (lf 62125695688745) (lf 423388948615282714) (lf 3162407)) (node (lf 99516071190661) (lf 1531963) (lf 55531914428452) (lf 10939924496)) (node (lf 53328528744465) (lf 14430101703) (lf 132507057823949) (lf 1335403))) (node (node (lf 9463472261) (lf 1433773) (lf 12396716465226540220432) (lf 7449862207)) (node (lf 96217938911367) (lf 16174686381) (lf 12839366271999406669900) (lf 3244349)) (node (lf 118207768879239) (lf 1548475) (lf 60480052314150) (lf 92369177608216)) (node (lf 29139809902597) (lf 114362498449544) (lf 131407143362735) (lf 136350717116456))) (node (node (lf 2617434119) (lf 7315365933) (lf 6107603027) (lf 3293443)) (node (lf 1204243) (lf 1482805) (lf 123710025097375) (lf 3244363)) (node (lf 828746454143238280) (lf 17248542897) (lf 132506789404841) (lf 12080889908)) (node (lf 6641602578041397330052) (lf 1925327) (lf 9445818464107210014928) (lf 15033983072))) (node (node (lf 22541129293831) (lf 4228243471) (lf 52232641372183) (lf 3326231)) (node (lf 1220629) (lf 3422871575) (lf 123709958095056) (lf 3228003)) (node (lf 14832328853) (lf 1630403) (lf 893035) (lf 548899)) (node (lf 783718705347707014) (lf 15906480325) (lf 2023651) (lf 15435874388)))) (node (node (node (node (lf 1335443) (lf 15772450916) (lf 1335443) (lf 1335443)) (lf 101716705222793) (lf 16040845519) (lf 1153058410315284712)) (node (lf 1207006484530044932) (lf 62125695639569) (lf 14967070931) (lf 3162411)) (node (lf 1677910035) (lf 4228341787) (lf 8707908163813707907236) (lf 9664364560)) (node (lf 1335331) (lf 15503777927) (lf 1957999) (lf 16644333688))) (node (node (lf 10000375941) (lf 1433763) (lf 132506252353743) (lf 7382745150)) (node (lf 1187857) (lf 16174686353) (lf 1826911) (lf 3350935)) (node (lf 963853893275631750) (lf 1548461) (lf 131407143297191) (lf 10201235480)) (node (lf 55528894275589) (lf 127557309071496) (lf 1974385) (lf 117659824472116))) (node (node (lf 10134560903) (lf 11611185293) (lf 102157552558725185994768402) (lf 3211529)) (node (lf 5570207763) (lf 32988906012692) (lf 1008928926708908190) (lf 3178833)) (node (lf 101165338624136) (lf 104466222612656) (lf 136905372803301) (lf 14362591318)) (node (lf 3154452519) (lf 1679437) (lf 9445818464106941382832) (lf 15436636262))) (node (node (lf 9739988966106397196292) (lf 12819243183) (lf 51682885550102) (lf 3293467)) (node (lf 29138736029701) (lf 3355754518) (lf 140752589652176) (lf 3309933)) (node (lf 120956615032972) (lf 55531042086981) (lf 1958123) (lf 688163)) (node (lf 26940786663461) (lf 15906480269) (lf 2056371) (lf 16643981396))))) (node (node (node (node (node (lf 155653) (lf 15772336214) (lf 155653) (lf 155653)) (lf 22542538801160) (lf 6375989319) (lf 16712114405)) (node (lf 10268778631) (lf 16040452263) (lf 1108003719927611542) (lf 3293473)) (node (lf 10182981044251920580612) (lf 136901614280873) (lf 1876069) (lf 3309935)) (node (lf 122608365592727) (lf 15369543813) (lf 62129722662989) (lf 15033720928))) (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 62128917192783) (lf 16846119099)) (node (lf 13758734477) (lf 11879702673) (lf 53332555817045) (lf 3326251)) (node (lf 5838659603) (lf 16845856923) (lf 61029808365639) (lf 9664552976)) (node (lf 1351843) (lf 13356277897) (lf 7584210991) (lf 117659019165736))) (node (node (lf 13221798021) (lf 1053944579064430754) (lf 132505178579089) (lf 141303889133792)) (node (lf 2951695233922430500872) (lf 3557187603) (lf 6376087639) (lf 3162439)) (node (lf 18143619768329) (lf 12819325087) (lf 9076870068535266164902) (lf 10201423896)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 62129789829168) (lf 15772057652))) (node (node (lf 13355835527) (lf 1433647) (lf 51132995510293) (lf 3293455)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 53332555735073) (lf 3227987)) (node (lf 12550660251) (lf 140750106329264) (lf 15638241449) (lf 1925278)) (node (lf 3154436103) (lf 7315497029) (lf 6577340466) (lf 16107044931)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 7449731087) (lf 16712130775)) (node (lf 92919001325701) (lf 8781505959783715618958) (lf 6376104027) (lf 3260709)) (node (lf 12147925139) (lf 16711622809) (lf 59930162274341) (lf 3219847)) (node (lf 999903581552459926) (lf 56630687883271) (lf 7315693645) (lf 15436374118))) (node (node (node (lf 2483200005) (lf 16643981419) (lf 2483200005) (lf 2483200005)) (lf 385059) (lf 53331750395921) (lf 884796)) (node (lf 113809185431687) (lf 97318390276241) (lf 6510321749) (lf 3309873)) (node (lf 118207768879251) (lf 4094074925) (lf 60480052543558) (lf 10604445720)) (node (lf 1351717) (lf 15638077637) (lf 132507192058063) (lf 11275165736))) (node (node (lf 2617319431) (lf 7315267629) (lf 8855446076609906966672) (lf 3227907)) (node (lf 936845489248256140) (lf 12148170899) (lf 123710025195679) (lf 3342663)) (node (lf 17593863946248) (lf 12819341489) (lf 15638257893) (lf 1294371)) (node (lf 99517413499013) (lf 1925325) (lf 141303419314385) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 4228243495) (lf 50583239688212) (lf 3326229)) (node (lf 12013756563) (lf 9002857885867424645268) (lf 53332488618016) (lf 3211615)) (node (lf 120407194820755) (lf 680003) (lf 16712016041) (lf 11275624488)) (node (lf 96218610196615) (lf 15906513101) (lf 2007251) (lf 14362001492)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 14966972615) (lf 141303956299961)) (node (lf 10268844169) (lf 26941055115281) (lf 14967087323) (lf 3211559)) (node (lf 12147925125) (lf 4228358203) (lf 59380406452260) (lf 92368640737296)) (node (lf 158331889188880) (lf 15503843527) (lf 132507057823917) (lf 1925283))) (node (node (lf 10000343173) (lf 1417379) (lf 15101206735) (lf 901214)) (node (lf 113810124955783) (lf 11879653521) (lf 15101305051) (lf 3277117)) (node (lf 118208171532435) (lf 12685107381) (lf 495452590436827174) (lf 98966247473176)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 1080995317913796814) (lf 12080144436))) (node (node (lf 4764917767) (lf 11879686309) (lf 5704933395) (lf 3326211)) (node (lf 1543675923) (lf 33538661834789) (lf 122610245099679) (lf 3260747)) (node (lf 84122707067016) (lf 17248526521) (lf 16712016103) (lf 1294403)) (node (lf 8412490009117514285188) (lf 1794243) (lf 9445818464107210014896) (lf 15301640259))) (node (node (lf 22541666164743) (lf 7449600047) (lf 51682885648454) (lf 3162395)) (node (lf 29138736029715) (lf 4228177943) (lf 140752589668572) (lf 3309923)) (node (lf 12684845197) (lf 1728707) (lf 909419) (lf 1597475)) (node (lf 1035923583082487970) (lf 13758931085) (lf 2023635) (lf 876628)))) (node (node (node (node (lf 1597587) (lf 131956697071716) (lf 1597587) (lf 1597587)) (lf 128105521225897) (lf 14966972559) (lf 1153058410315284664)) (node (lf 9731940485) (lf 11215841098488869093392) (lf 16846151899) (lf 3195179)) (node (lf 47830433718291) (lf 279256166205636634) (lf 9003056068993060733092) (lf 117657408552976)) (node (lf 303139) (lf 127008023109831) (lf 7584211047) (lf 98967321215016))) (node (node (lf 11074117765) (lf 1532079) (lf 15101206733) (lf 141303956250849)) (node (lf 26940249612297) (lf 8855234388183685070992) (lf 53332690034775) (lf 3178821)) (node (lf 963857191810515078) (lf 12685058221) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 88255274378863047984037892) (lf 745549) (lf 62129856946257) (lf 123157382692916))) (node (node (lf 11208302727) (lf 15906218149) (lf 14698602707) (lf 3326217)) (node (lf 1812127763) (lf 29140413874196) (lf 1843297) (lf 3211601)) (node (lf 155035032051730) (lf 1153025970829459632) (lf 16175145189) (lf 15033679968)) (node (lf 56628003282983) (lf 5436448837) (lf 9445818463007429755056) (lf 876611))) (node (node (lf 9740061023700435124228) (lf 11879702671) (lf 122609976631495) (lf 3326235)) (node (lf 46730922074117) (lf 4161060886) (lf 1859683) (lf 3342701)) (node (lf 120958896783508) (lf 55531042021381) (lf 1925347) (lf 1335380)) (node (lf 22542605918217) (lf 1695823) (lf 1859795) (lf 123159664394326))))) (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 26391030841352) (lf 7449731143) (lf 16712114357)) (node (lf 11342520455) (lf 12819226767) (lf 1108007568553853078) (lf 3326241)) (node (lf 10182981059645083369476) (lf 136901614280857) (lf 59930162520133) (lf 3342703)) (node (lf 122608365592719) (lf 1026932878448541828) (lf 62129722662957) (lf 15301640227))) (node (node (node (lf 4630585349) (lf 136354877866086) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 53331750412305) (lf 138004414546106)) (node (lf 918828891648401540) (lf 16174686383) (lf 6510321755) (lf 3178801)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 61029808365607) (lf 15771762704)) (node (lf 1368227) (lf 15638077639) (lf 7449927759) (lf 123156577386536))) (node (node (lf 7231862348606289805445) (lf 1417261) (lf 16175079633) (lf 3162371)) (node (lf 114908697059465) (lf 483379) (lf 6376054863) (lf 3211591)) (node (lf 18143619751945) (lf 12819226783) (lf 9076870067985174806694) (lf 15771828248)) (node (lf 99517145063557) (lf 1695949) (lf 62129789599792) (lf 131953475846196))) (node (node (lf 11208417415) (lf 3288719399) (lf 50583239802948) (lf 3178773)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 53332622934096) (lf 3277139)) (node (lf 14698143899) (lf 1597507) (lf 16712081641) (lf 16107421808)) (node (lf 6912598055) (lf 7315628109) (lf 2023669) (lf 16107724912)))) (node (node (node (node (lf 1204357) (lf 15033262176) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 14966989007) (lf 16577781975)) (node (lf 10268778629) (lf 1450033) (lf 6241869907) (lf 3309861)) (node (lf 10268876933) (lf 136901614182553) (lf 59380406698052) (lf 10604380176)) (node (lf 999903581552459918) (lf 12027664488512300269574) (lf 7315693613) (lf 876579))) (node (node (node (lf 4630683653) (lf 16644923512) (lf 4630683653) (lf 4630683653)) (lf 876603) (lf 62128917192721) (lf 753724)) (node (lf 96217938927759) (lf 132503030833321) (lf 6510321741) (lf 3326257)) (node (lf 87421443301511) (lf 1423171021246464044) (lf 60480052543526) (lf 10200834072)) (node (lf 29140078370853) (lf 14027366537) (lf 132507192058031) (lf 15771959336))) (node (node (lf 4764803079) (lf 4094009381) (lf 1728595) (lf 3252619)) (node (lf 936845489248256136) (lf 12550824083) (lf 123710025162959) (lf 3162443)) (node (lf 17593863929864) (lf 12819308721) (lf 136905372803303) (lf 1335454)) (node (lf 125906229502117) (lf 1695939) (lf 141303419314353) (lf 14362894422))) (node (node (lf 1122313) (lf 3154436111) (lf 1761367) (lf 3211543)) (node (lf 14161240211) (lf 4228276263) (lf 141302345490641) (lf 3318163)) (node (lf 120409073901723) (lf 811075) (lf 9150666052579048063144) (lf 12080021539)) (node (lf 127005338443943) (lf 14027432077) (lf 2007219) (lf 15033172052)))) (node (node (node (node (lf 1335431) (lf 126459138850916) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 16040714439) (lf 141303956283577)) (node (lf 11342585993) (lf 62125695672361) (lf 14832853203) (lf 3227943)) (node (lf 810731505810817156) (lf 4094124083) (lf 9003074085041039229124) (lf 98965710602256)) (node (lf 158336117121048) (lf 15503909063) (lf 1080994218401956012) (lf 16107044899))) (node (node (lf 11074084997) (lf 1532077) (lf 16174948559) (lf 901182)) (node (lf 113811198828687) (lf 16174686377) (lf 15101305037) (lf 3309885)) (node (lf 118208171532423) (lf 12685058221) (lf 128108608413863) (lf 10201096216)) (node (lf 55528088969221) (lf 127556637982856) (lf 1080995317913600174) (lf 13087703092))) (node (node (lf 4765048839) (lf 12685025453) (lf 6107619411) (lf 3350935)) (node (lf 1812111379) (lf 33538661720085) (lf 122609976598687) (lf 3293515)) (node (lf 101165338640532) (lf 17248526513) (lf 136904835915945) (lf 1597598)) (node (lf 8412526040113556504708) (lf 1925339) (lf 8892402629997261095088) (lf 15302418532))) (node (node (lf 22541666164741) (lf 4058562945784431820814) (lf 51682885648406) (lf 3244315)) (node (lf 46730922074131) (lf 4161159206) (lf 1153045214564942032) (lf 3342691)) (node (lf 14832607387) (lf 1859779) (lf 876643) (lf 1335363)) (node (lf 1035923583015338118) (lf 15906611405) (lf 2023603) (lf 1925204)))) (node (node (node (node (lf 873787397950718084) (lf 136354743648356) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 16040714383) (lf 1121531563521933496)) (node (lf 11611021453) (lf 11216124826914795126824) (lf 14967070875) (lf 3244331)) (node (lf 1677910023) (lf 12819341499) (lf 9003074083391570215076) (lf 123154966773776)) (node (lf 319523) (lf 127008023044231) (lf 62129856897103) (lf 11274838056))) (node (node (lf 13221601413) (lf 1925295) (lf 16174948557) (lf 17249018097)) (node (lf 44532435656713) (lf 1466419) (lf 6510338139) (lf 3227973)) (node (lf 1253401) (lf 1564735) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 88255274414894044026257412) (lf 745551) (lf 62129856946225) (lf 125356405981236))) (node (node (lf 13355786375) (lf 12684992653) (lf 14430134419) (lf 3244301)) (node (lf 3422740499) (lf 32988905898004) (lf 53332690051153) (lf 3244369)) (node (lf 155037179535378) (lf 140750240579768) (lf 132506789388457) (lf 15302115428)) (node (lf 2751782919) (lf 6241787981) (lf 811091) (lf 1925187))) (node (node (lf 92918464454791) (lf 16040468655) (lf 1108007568553951430) (lf 3178785)) (node (lf 46732801155093) (lf 12416622761) (lf 6913040483) (lf 3162479)) (node (lf 120958896783500) (lf 11953868503918561476612) (lf 2056427) (lf 14362001443)) (node (lf 26940786663433) (lf 5436465223) (lf 1859763) (lf 125358687682646))))) (node (node (node (node (node (lf 286727) (lf 136353804124246) (lf 286727) (lf 286727)) (lf 26391030824968) (lf 7449862223) (lf 16443547829)) (node (lf 92918464454789) (lf 16040583343) (lf 9076798001593970114710) (lf 3178789)) (node (lf 10268876947) (lf 12416524441) (lf 59930162520101) (lf 3252619)) (node (lf 855771350710796430) (lf 1630279) (lf 7584194637) (lf 15302156388))) (node (node (node (lf 1409392645) (lf 16107044971) (lf 1409392645) (lf 1409392645)) (lf 368675) (lf 62127843434513) (lf 7315628093)) (node (lf 1216014783430647814) (lf 132503030849681) (lf 6241869909) (lf 3211569)) (node (lf 10256777027746147745798) (lf 1548349) (lf 56631493189671) (lf 131951059927056)) (node (lf 1466531) (lf 14027382921) (lf 7449927727) (lf 125355600674856))) (node (node (lf 1105927) (lf 3288703013) (lf 15101206673) (lf 3187075)) (node (lf 792713258540826760) (lf 417811) (lf 12913153249393756520526) (lf 3227975)) (node (lf 17593863946260) (lf 105015844126878) (lf 132506789404901) (lf 131951596797976)) (node (lf 125906229469349) (lf 1679555) (lf 62129655382064) (lf 688195))) (node (node (lf 13355901063) (lf 4228259887) (lf 50583239802900) (lf 3227925)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 53332622934048) (lf 3293523)) (node (lf 12550627475) (lf 565315) (lf 136905372803241) (lf 16644292728)) (node (lf 6912532487) (lf 14027432133) (lf 2056437) (lf 16643981379)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 16040730831) (lf 2039929)) (node (lf 11342520453) (lf 26941189333009) (lf 6376087635) (lf 3326245)) (node (lf 12147957909) (lf 1116994424494424216) (lf 59380406698020) (lf 9663963152)) (node (lf 999903581552427150) (lf 12027736546106338197510) (lf 110016382146554406048989228) (lf 1925155))) (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 7248511036)) (node (lf 113810124972175) (lf 11879686289) (lf 6241820749) (lf 3178813)) (node (lf 118208171548823) (lf 12685107381) (lf 56631426072614) (lf 10939990040)) (node (lf 55528357437477) (lf 127557309087940) (lf 132507191861423) (lf 131952670539816))) (node (node (lf 1543626759) (lf 7315234853) (lf 5839167571) (lf 3260675)) (node (lf 936845489248239752) (lf 837768498751226002) (lf 123710025162911) (lf 3195211)) (node (lf 101715094446217) (lf 17248542905) (lf 16175145191) (lf 11275583528)) (node (lf 125906229436549) (lf 1794255) (lf 132506789224625) (lf 15033172035))) (node (node (lf 13745036271623) (lf 7449468967) (lf 52232641470535) (lf 3277079)) (node (lf 7748434236364146507923) (lf 4228276247) (lf 1153045214564942032) (lf 3162467)) (node (lf 981886983952621714) (lf 1614019) (lf 1925227) (lf 12080930868)) (node (lf 127004935774343) (lf 14832738501) (lf 2056439) (lf 15301640276)))) (node (node (node (node (lf 1597575) (lf 15301697636) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 13893165199) (lf 141303956185273)) (node (lf 11342651529) (lf 62125695672337) (lf 14832853147) (lf 3309863)) (node (lf 1237015) (lf 4228341811) (lf 9003074085041039229092) (lf 13087408144)) (node (lf 158336117121040) (lf 14430036103) (lf 1067481769849749676) (lf 16107462768))) (node (node (lf 13221568645) (lf 1925293) (lf 14027448465) (lf 770110)) (node (lf 927837190414786694) (lf 132503030800529) (lf 123160135155916) (lf 3326269)) (node (lf 711652314142883974) (lf 1548469) (lf 127008828350631) (lf 13087473688)) (node (lf 55528894341157) (lf 127557309087880) (lf 1076488969238724782) (lf 12080283700))) (node (node (lf 9597689991) (lf 15906250925) (lf 5839151123) (lf 3178761)) (node (lf 3422724115) (lf 32988906012708) (lf 1008928926708973774) (lf 3342667)) (node (lf 101165338640520) (lf 17248493745) (lf 15638257833) (lf 1294420)) (node (lf 1368103) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 15435874371))) (node (node (lf 22541666230281) (lf 11879702695) (lf 47834259308566) (lf 3277083)) (node (lf 46732801122323) (lf 4161159190) (lf 140752589668560) (lf 3178861)) (node (lf 103364428988556) (lf 1613893) (lf 1941739) (lf 1597603)) (node (lf 1384489) (lf 14832738445) (lf 2056419) (lf 16107044948)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 1153058410315186360)) (node (lf 13758505101) (lf 11216124826914795126800) (lf 9224371956933029675162) (lf 3260715)) (node (lf 47830433718279) (lf 12819325083) (lf 9003074085041038983332) (lf 125353990062096)) (node (lf 417827) (lf 8486466157489704943750) (lf 62129856897071) (lf 13087604776))) (node (node (lf 11074183301) (lf 1532067) (lf 14027432081) (lf 17249018081)) (node (lf 1771031555610981269512) (lf 434227) (lf 6510338135) (lf 3293509)) (node (lf 18143619768341) (lf 516155) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 99517413531813) (lf 876623) (lf 62129856716849) (lf 126455917625396))) (node (node (lf 10134610055) (lf 15906349229) (lf 51132995625029) (lf 3260685)) (node (lf 5570224147) (lf 101716973625493) (lf 53332690051105) (lf 3342673)) (node (lf 155037179789339) (lf 140750240579760) (lf 16712016101) (lf 15436333158)) (node (lf 6912548903) (lf 7315529805) (lf 811059) (lf 1597547))) (node (node (lf 9731907719) (lf 12819226791) (lf 999917328870719638) (lf 3211553)) (node (lf 46732801122309) (lf 12416622745) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 120958896734348) (lf 11953940561512599404548) (lf 1941613) (lf 14362632278)) (node (lf 26940786647049) (lf 6376005711) (lf 1728691) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa418c0fd028d 0xcec170c2e10bda 0xb82175c1130396 0x11d2419c113038a) (w 0xfcc0524835889e 0x20e607e82d8906f 0xbfc172483b857e 0x177c17c483d866e)) (q (w 0x17a428f483f8a5e 0x76417a45198a32 0x1a740dd822f0682 0x192c323864d0d0e) (w 0x2da28fc0090c8a 0x17f429e42898512 0x4840a348418bea 0x21162cd86349087))) (q (q (w 0xbda423c5e108e9 0x113c2334849857e 0x58408581769097 0x4a4096801c909b) (w 0x11fc2f98484909f 0x1216266839108ff 0x21461a183450485 0x55a429c4fd0a55)) (q (w 0x179430f4855860e 0x1886185861f8c42 0x1ec242bc70b0d9d 0x187a42cc30b060e) (w 0xe542a0485b8ad6 0x217e1ca848290bb 0x216439883090e91 0x102e205863290b3)))) (q (q (q (w 0x1202430c02105b5 0xbf43984863899e 0x113c234486585fe 0x71c40c824290cf) (w 0x11fa434c1a3037e 0x17d4172486b872e 0x21be336812690db 0xb6a438c2a90485)) (q (w 0x9b417a4873857e 0x111427c426d84e2 0xbfc183879a90eb 0x21e62cd85c490ef) (w 0xf0c35086ed0da9 0xb2c172487b845e 0x21fe2b5861c90fb 0xb82440c3970039))) (q (q (w 0x19543514883837e 0x17ac24146a3845e 0x221e2cd8638910b 0x22261da83e7076d) (w 0x90a338c6550ce1 0x1fa400e488b84a6 0xe5c24147e98f32 0x223e2cd85c0911b)) (q (w 0xdc444048918b02 0x68c0d282209103 0x2256264886a9127 0x61a44bc4cf08fd) (w 0x41c00e489981ca 0x22762f084689137 0x88a350c6a1045d 0x16da44fc55703de))))) (q (q (q (q (w 0x19042ec48a1882a 0x22961f885d09147 0x104c24983ef07ad 0x562453c4f709f2) (w 0x1d5400e48a9821e 0x4c409587558e9a 0x213c3ac48ab825e 0x22b6455877f0f9a)) (q (w 0x1f243bd884f0ead 0x15a415a8222909f 0x226e086889a915f 0x1892458c09302a5) (w 0x126e11e823b0936 0x1802459c10d02b1 0x12fc23948b58c46 0xf0c42b86fe916f))) (q (q (w 0x1c1c32548b98b52 0x22f6004869d1177 0x145428d825b0b29 0x2445d86d0917f) (w 0xbc10148bb8786 0x230e15f82d69183 0xbd2462c7070da1 0xafc17a48c78bbe)) (q (w 0x232e0d985109193 0x1432329c6550ca5 0x22da32ac4650bba 0x39c09c48cd889e) (w 0x21f6085887c8273 0x1cea467c1b30401 0xe1c39c8395119a 0x35606a815a91a3)))) (q (q (q (w 0x177423448d388ce 0x235e304861891ab 0xe1c45b48d98a6a 0x6cc28948db889e) (w 0x237e193835e91bb 0x1742470c44f08e5 0x17442cb85d904ae 0x9dc10581f091c7)) (q (w 0x12fc09084788417 0xb5a473c38711cb 0x9dc15f835f064e 0x6cc0d281f104fe) (w 0x1edc3f783090f42 0x1a446c86050c06 0xd8419c885091b3 0xcc41ae48e986c6))) (q (q (w 0x23a4154824310a2 0x1fd40d281ed0eae 0x23b61ca87ea91d7 0x1a40d2827703e1) (w 0x23c621684e891df 0x1fd40d288e90ead 0x236646c88eb11de 0x23ae18485350c3d)) (q (w 0x145c477c57f0c51 0x1934325800891e7 0x193630188f28c97 0x1ff247ac6030a29) (w 0x19360d581b30c9a 0x14d41ca82bf05b6 0x23de255884b0a6e 0x23e616d85e108cd)))))) (q (q (q (q (q (w 0x236446880fd11ed 0x23dc1ca87a291ef 0x23ac25580fd1096 0x62a475c8d111b2) (w 0x23343dc48f782c6 0x23ee1c38605072a 0x1d6247ec0770295 0x23ec30c48ff897e)) (q (w 0x14d430488d911d6 0x22d622d88b491b3 0x11aa475c3e30c51 0x7b412148fb81e2) (w 0xd6419e86349203 0x241614685bd1207 0x21ca483c16302f9 0x22f4117490981fa))) (q (q (w 0x242e07e88f8917b 0xf0a34ec69d045d 0xcbc12146d18da2 0x3f416d490d8676) (w 0xb3e07582ce921f 0x191632386450011 0x2342323c12108ed 0x3f442548e791ce)) (q (w 0x45c23c49118956 0x24562c086289227 0x12ac3fe863d100a 0x113c32349178c06) (w 0x245e1c389171233 0x246e0cd819f121d 0x19363d1864d1215 0x182432683090c39)))) (q (q (q (w 0x245c25585370a6a 0x23441ca88d911b6 0x247603b871a8c9b 0x182448fc3010c39) (w 0x19343dc89170a6a 0x23441ca88d911b6 0x234608e814a8c9b 0xbe2105c1a50415)) (q (w 0x178423b48d9857e 0x248607c814c922f 0x23b2491c1b30405 0x32a326c64d11ce) (w 0x1c2433948e7813a 0x23b60b080ee8ce7 0x4e60c68139031d 0x182430e830b0c99))) (q (q (w 0x5940bd49258a6a 0x24a60b08186924f 0xbe244dc89b02a9 0x75c44d892b822e) (w 0x19340348371034a 0x622496c2bf0c2a 0x4bc44d492f81ca 0x249649689249137)) (q (w 0xc8619183210c01 0xc8e2c4832b0c55 0xb3c23d849b0c01 0x8ec0978187031e) (w 0xf0c42b86ea8477 0x11ee14080b6859f 0xc3424dc09702b1 0x24b6302861c90af))))) (q (q (q (q (w 0x8ec3a84931860a 0x18540f8828104fe 0x8ee03481a5061a 0x69411d889b0ea1) (w 0x1824498806906e2 0x249432685370a6a 0x1ee446687b68477 0x24c411d8925070e)) (q (w 0x8ee32685350c12 0xce619883390485 0x14d4326823b0c41 0x14d626784f08477) (w 0xee229bc3f10a2d 0x177c287464d806a 0x174a492c2db1137 0x14aa498c5d907d6))) (q (q (w 0x2432499c4770bba 0x24d61b0835d0546 0x18ca49bc0ad0199 0x14042a049398b36) (w 0x5fa49dc6090a92 0x132423e493d813a 0x1174241493f88b6 0x250e27e852c9283)) (q (w 0x8d416481d305c5 0x251e0d582e0928b 0x21ea20ac4150b69 0x14ba4a4c5a50b4e) (w 0x154c30e494b8bba 0x253e0ef8530929b 0x166c4a149518b36 0x25562cd852c92a7)))) (q (q (q (w 0x170a4abc59b0a55 0x159441449598b36 0xd8c158885092b7 0x133c27b495d86ba) (w 0x10e426684f692bf 0x258625a84f88873 0x258e26484b309e5 0x18aa4b2c08d1165)) (q (w 0xcc0aa49678b02 0x180c30e496982ae 0x25b6304854912d7 0xd824b7c54d0c3d) (w 0xcd4486885104ee 0xd8c157885092e3 0x2b4145497386ba 0x24344b888510546))) (q (q (w 0x11da4b8c973066a 0x58c192494b9296 0xcc01a82e092eb 0x25e60b1817a92ef) (w 0x25ee13f806503e1 0x25f63fb859b0fe1 0x150213cc2791115 0xdc28d488b80ba)) (q (w 0x17a42fe82e292ff 0xb9a4c1c5171303 0x15124c2c5e90bfa 0x194c00449878c1a) (w 0x262605480cc8ca7 0x262e30381cf05cd 0x4ea4c6c399076d 0x251a006c00d0016))))))) (q (q (q (q (q (q (w 0x13f42974947864e 0x107e057841e931f 0x264638c82990fed 0x264e222854f076d) (w 0x14ea4cac85106c1 0xe644c949978a02 0xf0c46286bc9333 0x16042c388c586fe)) (q (w 0xcd415883629337 0x4ee165813a866b 0x267601d825903a5 0x20da144c41d0511) (w 0x18423d403d807a 0x20de0d2897a88f7 0x7ca4bdc1a31339 0x15f431241f3834a))) (q (q (w 0x16de2bc85b68afb 0xe7a2d9c5790b65 0xdbc1c2439f86e2 0x7c60d281f0870b) (w 0x16d20fac1a503e9 0x15dc2ca45b58af2 0x165e2bb85968b2b 0x7420e9c1a303a5)) (q (w 0x68c0ea41d18346 0x18962bc88a083ab 0x105213cc1a304f1 0x43c41e44158af2) (w 0x163e2b8858e907b 0x11620f4c19d03d1 0xd9c1bf445986d6 0xe361b4838c86ff)))) (q (q (q (w 0xdf21c7c369071d 0x15cc2d4437d86ce 0x13fe2ba84fe8b53 0x6f20ddc19b0375) (w 0xbfc45441bd8336 0x227e042889e9143 0x229a454c6091299 0x8fc4a248a786de)) (q (w 0x25362b8899a928b 0x147a4a4c5731291 0x1944004451f8336 0x192632480088ca3) (w 0x8ba004c64f0011 0x1a6c117464f8d32 0x8be34f822e8d33 0xf0a34dc6cd0785))) (q (q (w 0x1b4c1e1469f8d9e 0x1b3e36a83c28d9b 0x11621e1c6d70785 0x1b8c22c46d38dce) (w 0x1b5e37284588dab 0x13fa22cc6e108b1 0x1bd427f46e18de2 0x1b9637984fe8dc7)) (q (w 0x1a4227fc6ef09fd 0x1c2436146918e12 0x1b9e38486fc8d87 0x1a6a327c7090c9d) (w 0x1c2422c469b8e12 0x13fe38484fe88b3 0x1a62324c70b0c91 0x1c2c34f46998e16))))) (q (q (q (q (w 0x199e38386668d3f 0x1a52344c7070d11 0x1c1c35e46958e0e 0x1b1e38386c68d7b) (w 0x1b8236ac7070da9 0x1c0434546e18e0e 0x197e380865e8d17 0x22354c7010d51)) (q (w 0x1c0411740098e02 0x1b3638086cc845f 0x19e2331c6ed0cc5 0x1bb434146798dda) (w 0x1afe37686be8d07 0x1942364c6ed0d91 0x1bb436746518dda 0x1b4e37686d28d9f))) (q (q (w 0x19ea347c6b90d1d 0x1ae432d467b8d72 0x19ae35c866a8cb7 0x1a1235bc6b90d6d) (w 0x1ae435646858d72 0x1ae63f0801c8d5b 0x721e6c3cd0039 0xdbc00e437386e6)) (q (w 0x1bb63b9801c86df 0x72377c7df0039 0xdc400e436586ca 0xdd61ba801c86e3) (w 0x721e3c3c70039 0x1e7c00e43d387a6 0x1bce3ea801c8de3 0x7237ac7c90039)))) (q (q (q (w 0x1f3400e46fd8fca 0x1c1e3ec801c8e03 0x72384c7370039 0x1ed400e470b8fa2) (w 0x7638b801c8e6f 0xf5a00dc01b07ad 0x441eb47178eee 0x5e00b83d68023)) (q (w 0x1ae21ebc7930e2d 0x66437646b98f26 0x1bbe3c886ee8ddb 0xdd21b2c77506c9) (w 0x68437143758352 0x1b960d086e48dc7 0x1b8227fc1a109fd 0x1dac37846e18342))) (q (q (w 0x1bce3c386f28de3 0x1bf237ac77b0de9 0x1dfc38046fd8f2e 0x1c1e3c587068e03) (w 0x1c2a384c72f0e11 0x1dbc39b470b8f06 0x76388801c8e2f 0x2492388c3671299)) (q (w 0x15fc28e47378366 0x1dde04189988ee7 0x6c416182c11179 0x1fa23cfc2dd05b2) (w 0x20b400880170036 0x88412981d48f6b 0x1f260f78557113e 0xb9a3e6c2bf05b1)))))) (q (q (q (q (q (w 0x1efa3e8c1c70596 0x81a3eac7c50b36 0xb5a3ecc29900ee 0xfc17147df8366) (w 0x1f964a282c90fc3 0x2496170897b02fd 0x251622984511175 0x13aa44dc89b05ed)) (q (w 0x6ac288494d8852 0x119407885dd05c2 0x12e4243499988d6 0x227644e82d89337) (w 0x26760ed81e11179 0x1f9616487e505c9 0xabe15782a30485 0xd624cfc1190c95))) (q (q (w 0x77c29649a1867a 0x15124d1c4fd0b36 0x12f431b49a5872a 0x108c21483c2934f) (w 0x81417981489353 0x26b608586f49357 0x170206dc0db02b9 0x7f417d49af8b06)) (q (w 0x77c4a141fd8292 0x26ce16489749363 0x7e428784fb1349 0xb1445e49b583ae) (w 0x80c17a81b5136f 0x16642de89b49373 0x1fbc0ef87f10c1a 0x26e40ff850e936b)))) (q (q (q (w 0xbd408e81190bbe 0x1fbc2de89b505f6 0xa443f987c70ef2 0x251423349b5852a) (w 0x26e627184230852 0x26e2469c8d30921 0x26e603a8073028a 0x251432886e50bc5)) (q (w 0x77c0ee82ed01ea 0x81c10289ab0056 0x26e621184291372 0x26ee2b885730b85) (w 0x26f60ce819b0401 0x6d40ee80f51179 0x81c10289ab035e 0x117409980ee9357))) (q (q (w 0x42c0b082cb137f 0x20b415787289383 0x1f9415747998f32 0x4fc17b482d86ae) (w 0x271627086369387 0x22ee0da85831175 0x194a4e3c3e308d5 0x52c07d80f5023a)) (q (w 0x3d40a349c9829a 0x1cc32949cb8232 0x272c4e489cd80ea 0x12a426083c29393) (w 0x273e4d484eb09d2 0x194c162811905ed 0x6bc0ee81d90d46 0x27461038205036a))))) (q (q (q (q (w 0x4644e9c2c705ed 0x27544e689d093ab 0x27460788468939b 0x139a4ebc4a308c9) (w 0x11aa4ecc4a3097a 0x178417b49db805e 0x273e4ec89ce93bb 0x74a4efc0090cd1)) (q (w 0x6d41be49e184a6 0x14ba4f1c50d0a1e 0x279e27e89e583be 0x27a626a84d30f69) (w 0x12024f5c4fd12ad 0x50c10149ed822e 0x6740cf819b05f2 0x27c60ee82f893df))) (q (q (w 0xbdc07d81dd136d 0x7f64ea81fd05f6 0x26de04d8089019d 0x33a4f9c07f1311) (w 0x117c2f149f5886e 0x15c42b985c088bf 0x684287878493ef 0x4744cf49f98336)) (q (w 0x21ae09a886a933f 0x14324fdc4ab0c51 0xd9c1b689fd8b02 0x18a42de863493ff) (w 0x26d431a4a018956 0xa341af833d1402 0x26d626d85b90c86 0xd9c1b689fd0fa5)))) (q (q (q (w 0x280e25584ea9403 0x1fba502c5710c55 0xcdc4da4a0792ce 0x28262c089fa936b) (w 0x193c505c6af0659 0x7f43168313141b 0xbdc22689ec83fb 0x1a8437282c50bc6)) (q (w 0x18c440a86cf0c1a 0x168c2d084b9097a 0x26ec2e284e50b36 0x27b44dc89c493db) (w 0x26f431485870b12 0x280450484ab1376 0x28044e489ce9373 0x26d44dc89bb137a))) (q (q (w 0x271618986369373 0x75c10081af065a 0x1fc430683950a8a 0x1aec4f184fb09fa) (w 0x13744d4869b0d6e 0x16644b38629094a 0x171c2e184230852 0xb444dc87ef0b02)) (q (w 0x1ade4da89bb1402 0x18d24dac33d06bd 0x1b3c35089b98626 0x223609a888c939f) (w 0x1faa4f1c4d508fd 0x160431489ed8956 0x1ade35b87fd141f 0x28464db89f30fd1)))))))) (q (q (q (q (q (q (q (w 0x284e09981350fd1 0x18d250ac9151039 0x119250bc26704d2 0x18e250cc36b06ce) (w 0x1b7a50dc26704d2 0x16a431946df9392 0xa7c32786a4943b 0x1b6634d86d8943f)) (q (w 0x209c3f18a218862 0x177c0fc82f49447 0x18341ca847c944b 0x28a62ba850e944f) (w 0xf0a515c5a90c69 0x15c42c5829f0d5a 0x13043148a170492 0xbea516c62d097a))) (q (q (w 0x7f60fe826704ca 0x287c517c3150bc5 0xdac3b887db06da 0x18b45168a170492) (w 0x28c613382f48fb7 0x1f6a519c5710c51 0x1dc3ed4a358322 0x27240ce819b0406)) (q (w 0xffc5198a190786 0x18a42c584bd09d6 0x28e627e85e2946f 0x21ec4e782c50b52) (w 0x80a4e7c6cf0e06 0x273a51dc19d0336 0x28ec3e386cd0dae 0x1dc0a6814b01a6)))) (q (q (q (w 0x9242c58a370fb6 0x18b425e8629142e 0x13ac1ff8a330d6e 0x273e124862e8fb7) (w 0xde432a4a378b1a 0x162c3144a3d8b16 0x277e4ef8104947f 0x28d635b8a350fb5)) (q (w 0x286c18989ef143d 0x6444f7c62d0c6e 0x28cc51b8a3509ce 0x14c2974a358d6e) (w 0x1d407d814c946f 0x290e27e850e9483 0x119c23583791289 0x101c2954a459432))) (q (q (w 0x14451b4a478806 0x29261ed837c946f 0x292e1f083e50a25 0x118424680d908b1) (w 0x29362b9863281b3 0x1432527c33705c1 0xe5429d4a5187ca 0x295627e8a3694a7)) (q (w 0x52252bc4490765 0x178c22c80d901be 0xc5c189862b0a0e 0x18dc52686a5143e) (w 0x12ac0c884df053e 0x3661238a17094a 0x30426e84251439 0x197c3548099053e))))) (q (q (q (q (w 0x295433286690dce 0x34c4ef8105009e 0x6d406c814b029a 0x12b4255824703fe) (w 0x1004319404f942e 0x28a206cc4c109d2 0x92431541058ae2 0xcfc31b41ff8b1a)) (q (w 0x64426f8a1f062f 0xbcc515465f942e 0x1dc101814b03be 0x1a7c35286ff053e) (w 0x41432f80d90d36 0x129425682d1009e 0x178a027c1ff142e 0x34c4ef41ff8a0e))) (q (q (w 0x197e021836e8a0f 0x12ac3e38779009d 0x1fba027c6b7146a 0x2342334c04f0956) (w 0xac10146e780e6 0x3d406f846691a3 0x287631882f481bf 0x4400d80170de5)) (q (w 0x28ae02787ee9453 0xa7c215858f0c51 0x273e12589ce946b 0x1bec2758a17146a) (w 0x272c32486a71392 0x290437387850fa6 0x4fc4e383c28df7 0x7f426084bd0d5a)))) (q (q (q (w 0x273c31489ef053e 0x1bec50b819105a2 0x1e143e986691456 0x13e35b804f102e) (w 0x7f60da8075040d 0x52c0a680510a0d 0xe12334c9bd040a 0x5fc4db83b307e6)) (q (w 0x112415c854f072a 0x77c3fb87190fe2 0x3c44ef82c705f2 0xcdc37382d1028e) (w 0x1bd41fd80168df7 0x59404d809f0da2 0x5fc3fa87f30e32 0x271e4e0833702f6))) (q (q (w 0x1bd422482b91311 0x271c08987f70e32 0x4643ab864b1382 0x18da37dc6e70df6) (w 0x26f437d49898972 0x1f1c334807700da 0x1bee25082d103fa 0x271e4e080a90de9)) (q (w 0xae406689b70eae 0x27263fb87190892 0x1adc25684a50df5 0x33237dc4ab009e) (w 0x112415c89b7138e 0x27224e3c7f70e32 0x22437a49c980da 0x271c4e0871900fe)))))) (q (q (q (q (q (w 0x64435b80898eae 0xcf431b46fb8df6 0x1bee25586fa938f 0x11fa32fc1a30cbd) (w 0x1dc4e449cb8972 0x1f1c16881fd0cd2 0x1952334c04f0d6e 0x272a1edc3db07be)) (q (w 0x10c232ac117070e 0xffc50c80770dbe 0x1b7e27584e707b6 0x26421880a7017d) (w 0x197433086dd03b2 0x37c0d780510c96 0x29040a58207040a 0xf6c1ff86df1432))) (q (q (w 0x1adc4de84eb09ce 0x26633486fb009e 0x1adc04c81910111 0x2fe18982f68113) (w 0xc4c06fc4c10c6d 0x192c12886b1065a 0x119c22986290c5a 0xb440398145148a)) (q (w 0xf6e5198a1903fa 0x4fc17b83131355 0x1194235862d0bc2 0x28640ec86290a16) (w 0xf6c10382051466 0x13c04c8089137a 0xdac2f1404f8df6 0x15c42ba850c8113)))) (q (q (q (w 0xf6e27d85108133 0x18a232ec01b06e1 0x1be42c7466187be 0x198412886698d9e) (w 0x12ac275862d0c52 0x205c06c87ef13b2 0x1c142d446df8fa6 0x26ae36386d08df7)) (q (w 0x11244db89f30de5 0x1d7438f89c10572 0x13c40d86df0322 0x15fc2ed404f8d6e) (w 0x4400b87008dbf 0xcb24e4c8030036 0xf0c35a89cd067e 0x28fc2c689cb8d9e))) (q (q (w 0x18b431484bd0fb6 0xb4406c89ed09ce 0x1ff440087cb0efa 0x28b44e547db809e) (w 0x162c31684c1097a 0x28324e5c6290b1a 0x272c31b833f0682 0x27b431686290b1a)) (q (w 0x20043e5877d05a2 0x13c3ed87fd0322 0x1144232404f8d6e 0x284c4f4847e8d6f) (w 0x4741c6852e8fb7 0x1b1c0a581df09fa 0x18c44d849cb8da2 0x273e15c835e939b))))) (q (q (q (q (w 0x13f44d884050a5d 0x1b2c1c649df83be 0x45c1c3847e93db 0x28361ca83b693df) (w 0x10f43da4a2b8a9e 0xffc2734a2d886a 0x29562d68542946b 0x1b3a52cc0170cbd)) (q (w 0x1b4252dc4c1097a 0x150a52ec4c1097a 0x275a52fc5ab0726 0xa1c48649d788a2) (w 0x24d64b98971126a 0x13aa4b8c4ab09cd 0xcdc1ad442b8856 0xac4152824286b7))) (q (q (w 0x69c0d182e294c3 0x45c1c3848694c7 0x1d5c49a871894cb 0x298a49ac77b0fea) (w 0xe5c32e4a67866e 0x5c37e465d8722 0x5da534c8290036 0x135423e4a6b82ca)) (q (w 0xe141da4a6d8722 0xa0c0f84a6f9112 0xeda538c5410a76 0xeba539c07f0892) (w 0xeba01bc3b7006e 0x1f841724a75870a 0x29de0ef82008fc3 0x143c4a181f90b85)))) (q (q (q (w 0x250e22e837283f3 0x288a53cc9a30eb9 0x130451f89cb00ee 0x12ac27384eb13b2) (w 0x1f8c41387f71046 0x28243f849cb9036 0x24ac23f4a239346 0x177c1c384e70972)) (q (w 0x166c0ef852d0a62 0x288c3f788150956 0x187431e85531396 0x182c30283010c36) (w 0x20b448149cb809e 0x1d7c38683370b36 0x299c0fb87630eca 0xabc0c183588e1b))) (q (q (w 0xdc435c847d0906 0x10fc15789b68307 0x5dc0b284b70796 0xcdc089809b02fe) (w 0x60e4468182905b 0x25ec0e98253018d 0xdcc17180a900fe 0x270441681830bfe)) (q (w 0x1c820c1c3370fca 0x136c0c187271346 0x1c86533819103ee 0x1c3439081830e3d) (w 0x1874533863d0aa6 0x272c0c883010c36 0x18140fb84db0c16 0x2a40634183809e))))))) (q (q (q (q (q (q (w 0x13c180861e8e1b 0x1c86027863d0aca 0x7e627e859b03f1 0x1ff43908a0f1009) (w 0x103c2da41838306 0x20b650c87c68e43 0xe32481ca4709d1 0x1afc37c49cb80aa)) (q (w 0x13aa37cc58f06fe 0x79c17c4a0f946a 0x1a74328899f1447 0xff42954a358d42) (w 0x11aa481c9030802 0x187a523c37b01f6 0x13da53dc5650c7a 0x29fe2688a7d8866))) (q (q (w 0x62c0c48285016d 0x6c541c4cb1503 0x2a0a542c4330876 0x16042e14a83879e) (w 0x42404186f0950f 0x562544c15502ae 0x2a360468a8b8222 0x218a547c1610de1)) (q (w 0x16c4454863825e 0x2a4604183729117 0x55a4b5c55f12d5 0x1640ac4a93825a) (w 0x1aec1bf4a9582aa 0x73428b4a978c8a 0x4343784a998b26 0x8ec29e4a9b820e)))) (q (q (q (w 0x140428b4a9d8a76 0xcc415788e8953f 0x15242808a9c9543 0x48423a4aa38c12) (w 0x2a9e2d08632954b 0xd624b9caa112e5 0x10842e24aa1855e 0x2aae22285da9553)) (q (w 0x119a556c44509ed 0xbd2557c48b091e 0x191a558c19d033e 0x11a2559c36b06d2) (w 0xc7c13c4ab581fa 0x1d4a18fc36306ba 0x4bc3a94ab782ca 0x2aee31f84f29573))) (q (q (w 0x286255ec08b1165 0xdb40444abf8956 0x2afc3e34089857e 0x2b0e55987ca9583) (w 0x13c2562c44509dd 0x294a563c4cd0866 0xda423b4ac98c1a 0x82429e4acb86d6)) (q (w 0x1f1c2508a18959b 0x2b3e28887d29433 0x54a568c1610ea5 0x2b561b28ad3811a) (w 0x55256bc25b03a1 0x11dc3e54ad9860e 0xdac1b481171572 0x2b465688ad49573))))) (q (q (q (q (w 0x279242fc60d10bd 0x2b4256ac36d06d2 0xdac3e389d11572 0xc7c1704ab986ce) (w 0x71c17e82e0863f 0x1804190857c95a3 0x2b543eb85010c1a 0x3ac561879d156e)) (q (w 0x73c0e3836501da 0x2b3c55c87350c0e 0x3ae1b683670356 0x1f3c1ca8445006d) (w 0x1f2c0c187d70a9e 0x28043238ad50fc6 0xcdc17082fd0f3a 0xc861b5836906ca))) (q (q (w 0xad417e85690439 0x263c3f1879d03ae 0x1f4c1b48a0115aa 0x15f442f87d68afb) (w 0xc8407680e71586 0xba415e85e281db 0x181c1b6836b066e 0x2ae439a80eb01da)) (q (w 0x3c423487c681d7 0x3ae1b3836b01d6 0x3ac076c0890f65 0xc8601b8a7481d7) (w 0x21fa2bec2bf0bc5 0xc041724601861a 0x28062a988d690ff 0x1f5e3eb8ad50f39)))) (q (q (q (w 0x55253acabf0f9d 0x154c4444ab78616 0x18fc30f4ab9872a 0x153430c4abf8616) (w 0x152446b454d8c12 0x11f403384809587 0x2b560418156959f 0x11fc206845b002d)) (q (w 0x182c1db88890906 0x121a56dc05b00ca 0x18ec30c4add826a 0x2b6c2a04adf8c16) (w 0x2b86032848295b7 0x17a4301888b14dd 0x2c2a983990c32 0xda44ab4ae38c12))) (q (q (w 0x181443f495786da 0x204183822290ff 0x2b9e0eb82fa95cb 0xd62574c0f102a5) (w 0x2cc0c74aeb90a2 0x2bbe267886a95db 0x2bc655987cb0ea6 0x2bce04188a101d9)) (q (w 0x2bc65798af10e69 0xec257ac43b09e1 0x1f3a57bc43b0702 0x3ae0758ac115e2) (w 0x219a560c33702f5 0x190427c4af181e2 0x11740774af9888a 0x2bee09581090596)))))) (q (q (q (q (q (w 0x22562428895002d 0x225250cca1915f1 0x20c098839715ee 0x152c2b187d6912b) (w 0x2bde13085948faf 0x2bf657b87d70a31 0x10cc57fc7d70771 0x73c57e80449603)) (q (w 0x3ac57d83650222 0x22fa581ca1915e6 0xed4581839f0a02 0x2c0430387dd0fae) (w 0x2bfa3ebca1915e6 0x2b2a3ebc7d70876 0x2bec3e58153022e 0x1f5c1c183650212))) (q (q (w 0x13c23ebcaf301d6 0x12e408b8753150a 0x20b44708acb0942 0xd9457d87cb0f8e) (w 0x2bcc3eb8093011a 0x1f5e07587dd06d2 0x117407781330ea5 0x2acc3e580eb0596)) (q (w 0x73c1c18afc950b 0x2bbc278836507da 0x12843a98179099e 0x2acc3e58a85105a) (w 0x1f5c39a8a1901d6 0x1f1c1b3836b13a2 0x1f4c4ff87e281d7 0x54a075ca1901d6)))) (q (q (q (w 0x3ac076473580da 0x10440628a8081d7 0x3160c4815300ae 0x150a076c08d0761) (w 0x81a208c60d072a 0x12d42784753837a 0x1f5e12f85948fa7 0x187224fc4b3093d)) (q (w 0x117442f482d8aaa 0x182c56d8a7093a3 0x5524ffc553072a 0x45c17b4a19821e) (w 0x2ace28089fe950b 0x110e221809f019d 0x11fc041840d0761 0x43c0bd4adb8262))) (q (q (w 0x1f1c0758a7495e7 0x29d61cc853a81d7 0x16da57dc45b0901 0x11141dc4afd84fa) (w 0x2c0624984d895ff 0x13c2581c3c909b1 0x181c1734b058972 0x2c2604b8156960f)) (q (w 0x1bd2585c84705f1 0x1fd400b80110036 0x42408886f4961b 0x12041ce8942961f) (w 0x16d24a1c60d08fe 0xb241714b1184fa 0xa844384b13838e 0x2c56227847690e3))))) (q (q (q (q (w 0xf0a58bc0410709 0x21ea58cc3e50916 0x74258dc33f0682 0x10dc20f4b1d8086) (w 0x3dc07f8652883f 0x2c86255862c963f 0x4400b801b0e11 0x38c4974b238e8a)) (q (w 0x48442382f6925f 0xc7618e8242908f 0x29a6414801114d1 0x18ac01586531631) (w 0x2c9616b862d05b2 0x1f32593c32b0c59 0x25d44384b2988c6 0x2cae2fe85f706be))) (q (q (w 0x1a2409289f10375 0x2cb6350869d0ca2 0xcac16b824f0c5d 0xbe402a84768c5f) (w 0xb2c3764b2f824a 0x1e142c089f89663 0x2cd614c89bc9667 0xbe259bc0770299)) (q (w 0x28ea59cc19f033a 0x6c3764b3b80da 0xbe259ec011002e 0x2cfe0cf819d0242) (w 0x260a5a0c33d1561 0x294a4c1c1c70ac6 0xa341ac4a538a02 0x2cf25a2c9bd1687)))) (q (q (q (w 0x2cf63c784d309aa 0x2cca5a3c4b91271 0x187431e87950abe 0xc0430586050c36) (w 0x178c22787789693 0x2d2e3be81a1033e 0x113c2f14b499692 0x2d3e25f8938969b)) (q (w 0x25560d0819d12a9 0x212a5a8c4bf0c65 0x2344504b538956 0x4c409586ed16ab) (w 0x17fc41e4b5790be 0x2cc25abcb570bd6 0x7b448682e312ee 0x66410e822503de))) (q (q (w 0x2952598c2fd0f1e 0x45c2434a5583da 0x24344d08ab096b3 0x1e3c0cc82b514aa) (w 0x155c17e83950c1a 0xe04154859494ab 0x71c28b851b1662 0x1e5459986070a02)) (q (w 0x33252ac55714aa 0x2cd4146870f0e42 0xa0c4458061137a 0x152c2a0853b14e2) (w 0x18343ca8b330a02 0x2ac652a8769072a 0x178c226899b0c65 0x14ec538859900ca))))))))) (q (q (q (q (q (q (q (q (w 0x18340d0819f0a82 0x2ac42a78a55072a 0x1e0459d89929337 0x2ac44cd8501009e) (w 0x1cb41ca8a550ed2 0x13e5a4846d16ae 0x1cb43c0c2ff1431 0x67417c81170242)) (q (w 0x13e027877d033e 0xbf4303832f1625 0x13c4aa8788865f 0xcc44c86ec9327) (w 0x26144bf86ec9133 0x89402d86070fa2 0x264c3ca855d043a 0x1e3c0cc832f10e2))) (q (q (w 0x1d2a3e8c1c705fa 0xcc37680e31132 0x7d413f82810fa2 0x1574112821d00b6) (w 0xcbc43889930f2a 0x1e3c0cc82fd038e 0xfb459e427f809e 0x2b40c780c7019a)) (q (w 0xa3403680770e1e 0x24343a589bd1476 0x66459c8b45022e 0x1da459f877d0f1e) (w 0x43c0a8419984fe 0x28ec036811707db 0x1bb613f87691672 0x1bb43968b410331)))) (q (q (q (w 0x1ab44aa829e8333 0x1dc202838d0d96 0x26f451d852d0a5e 0x89c0d08007033a) (w 0xbfc3968b3f0456 0x1e2413f87690332 0x11442f14199809e 0x1de41c686c50d3e)) (q (w 0x1dc4003819f08da 0x10144fc858b0f1a 0x1e140d0852f0a5a 0x67402787890332) (w 0x64427340079696 0x6662cc8b50809f 0x686003891b0ed9 0x1c3b6819b10e5))) (q (q (w 0x8ae0368202844f 0x187a13fc4a91299 0x1ab631e85670612 0x1bb60cf819d1255) (w 0x1c3e183808b02b1 0x16da3a5c12b13a1 0x1dc62e985db081e 0x1de23bec32706c5)) (q (w 0x45c56c872d0342 0x3c40cf819d05f2 0x1b4574419d844e 0x1cb43768a3b05b6) (w 0x66c0cf87790342 0x1c3b6819d0ed2 0x66e1b686e4800f 0x1b8a0cec36d0dc1))))) (q (q (q (q (w 0xdb427f419f86da 0x89e1fc8af68343 0x2a721b6c3ef162d 0xcdc57944ff8c12) (w 0x1b8e2b88b188dc3 0x260a372c4af1479 0x2c3e446ed8c0e 0x1da60d48b2a8e5b)) (q (w 0x14fe29f85f10a85 0x28fa2a1c0850e59 0x12bc330472d87ba 0x1da62bd87688edb) (w 0x1de61da804114dd 0x1e163d880950e51 0x21ca3c4c0e31281 0x12a41e1478d8366))) (q (q (w 0x13f4465478f8946 0x1ec600d8a588f2b 0xc4c0698a371179 0x80416d82d704ce) (w 0x77c15f88c905f2 0x92416b47c9800e 0x77c15f87c90402 0x80c07582bf10c2)) (q (w 0x1f260d984fd03be 0x178a3e8c9b10ae6 0x3fc1964861833e 0x6e60dc82da9133) (w 0x22f60f080730405 0x20d2465c007152d 0xc5417a491b8242 0x231c29649418626)))) (q (q (q (w 0x522463c26904ce 0x2064514494d8242 0xf0c253846492ab 0x25fe00386531196) (w 0x260e09182c705f1 0x261625788eb08c9 0x1c32286650201 0x266e12381bc9327)) (q (w 0x26f6095810902a9 0x22824e8c1211615 0x6c00e49f9812e 0x286639280170022) (w 0x48409181251325 0x110425a84f49453 0x123424784e48883 0x1cdc23188dc9477))) (q (q (w 0x1b5a51ec5810c52 0x97418e4a3f891e 0x6240bc817b050a 0x14409341798316) (w 0x11fa093c2f705ea 0x21ea12ec05900ba 0x144428783e30b0a 0xe5449f4285800e)) (q (w 0x130c319431d8c1a 0x2956365838e927f 0xa441174a598ca6 0x8141628681052a) (w 0x1b9c0398b2f032e 0x2964003864700aa 0x113c32380fb01ea 0x12842334a59800e)))))) (q (q (q (q (q (w 0x21ea54ec4f1152f 0x2ac600384c3098a 0x139a41cc2c11071 0x2522574c4e907ba) (w 0x1c3cf4949800e 0x2676003899c8f3f 0x191245dc0071175 0x1c0044645800e)) (q (w 0x192600386488013 0x194a4a2c0071289 0x1c3254653800e 0x194600386508c97) (w 0x1a8a350c0070d41 0x1c34e46a3800e 0x193e003864e8d3b 0x8ba34cc0070d31))) (q (q (w 0x1c522422f800e 0x21ee003887a948b 0x141a50fc007143d 0x1c4cf4507800e) (w 0x28d60038a34933f 0x2c92579c0071635 0x1c58f4af7800e 0x1e0038b2c9627)) (q (w 0x2c66083810d0fd1 0x2c6e328869703d1 0x1a82529c54b14a5 0x6cc3d14b1f8ca2) (w 0x16dc2ea4b258ffa 0x96c12985d49657 0x195e3228656965b 0x1c2a598c4c50c71)))) (q (q (q (w 0x203c00d8011002e 0x2cd632983c29667 0x12ac23582d50c59 0xbe42ef852c9673) (w 0x7941a088c89677 0x2cfe0d982da967b 0x2d0611180350439 0x97e130825f02fd)) (q (w 0x14fc480c1a51201 0x1a6c37484b0968b 0x18d413788c89693 0x129c579887b1697) (w 0x2d5e1958329095e 0x168431983ff0b81 0x2d76069899296b7 0x13c2134c2690b51))) (q (q (w 0xbda5afc3f507d6 0x2d8e15f8b618242 0x200a5b2c5530c3d 0x155c5b3cac91096) (w 0x23e25b4c57b0af2 0x2da43d68b6b8366 0x39c052817696d3 0x5640aa86b90126)) (q (w 0x3f43a28965152a 0x2db61e5823701e2 0x2da4250898909e5 0xd2c5b68351067a) (w 0x2a5c27c4b6f869a 0xd2c5b68351088e 0x11142e84a97869a 0x14f25b8c5770af2))))) (q (q (q (q (w 0x146428a82090bca 0x2dc415d846906ee 0x2b24401844f152e 0x15e411b854b16da) (w 0xd342bd8577047a 0x2dbc40c834b06a2 0x20642a58b668413 0x2ccc5b684ab16d2)) (q (w 0xf441e585790412 0xd2c1a6857b07aa 0x2a5e25f86368413 0x2d9e39282b91051) (w 0x1fd24c4c9890901 0x193c35d42098412 0x942318a4904de 0x1cdc28985c70b86))) (q (q (w 0xca431488cf040e 0x6cc2c089670656 0x54407888729493 0xbdc464811703f6) (w 0x2b325b4c06d057e 0x2b362bd8579042e 0x29d62bd857914e9 0x113c5b7c6471645)) (q (w 0x174033880302ae 0xf441e58387073a 0xb8a5b9c7f507aa 0x4840d589c9110a) (w 0x55c59182fb0402 0x83c02d88370f5a 0xa345b9854503ae 0xf541e883cb0af2)))) (q (q (q (w 0x20de53a833d0af6 0x1f0a442c32d0c55 0x55c3a24837906e 0x200c58a81170242) (w 0x2dce1c383a9072a 0x2dcc2a2820f03e1 0x2dce2bd823d0af2 0x200c22788a116dd)) (q (w 0x7c41c3820d1592 0x15e45b9853d0a76 0x1fd41a6857b047a 0xf2c1ea82090f86) (w 0x43c3a2420d87a2 0xd2c41b820c96df 0xe3a106c209069a 0x2abc41bc6d10d8e))) (q (q (w 0x2c542028985108e 0x1f742b781210c6a 0x2dbc5b9c44f0a42 0x3c408586b9008e) (w 0x18343f082e51006 0xd3419e820d0bca 0x1fd410487c30696 0x8dc56681d2841b)) (q (w 0x43c5b98b2296df 0x140c5b782e101e2 0x178c4c286d1033a 0xf441e5844f0986) (w 0x14843ee856f07aa 0x18d420380470016 0xe7456e4b6f8c6e 0x12e45b789c916e7))))))) (q (q (q (q (q (q (w 0x90411e8637068e 0xcf41ea83d10796 0x17fc15e87f5069a 0x17d41a582090f86) (w 0x45c4c44b6f841a 0xaf42fa833d05ee 0x1d124c4c20d0bfe 0x26244018b611516)) (q (w 0xb2c5b786b912ee 0x8243e1820d057a 0x8261a5834d067a 0x8362f285f50fc1) (w 0x2a2a3f0c12f068d 0x77c17a498992ee 0x56410a81d29517 0x262411b810f05c2))) (q (q (w 0x1ae210ac34d0696 0x2a540aa82e501d2 0x262410a8607021e 0x2a2a074c34d0696) (w 0xd2e19e8215857e 0x55c4c4c1171091 0xcf41a587ad0102 0x1f0c1048821069a)) (q (w 0x41c0aa434b81d2 0xafc17b81171517 0x3a43e1834d067a 0x5621a5c34b0d72) (w 0x25a25b7c15701c6 0xd3419e834b1312 0x13aa074c0e90f86 0x2d9a1a5c191085a)))) (q (q (q (w 0x18d4102859b00ee 0x2c8c19e828d03be 0xf2c1e883d501d2 0xad43d682091042) (w 0x208419e88451052 0x166c54340e98412 0x26260ef82048413 0x187a5bac1b31211)) (q (w 0x6442754b778ab2 0x228459184ab16f3 0x2dc41d68b330fea 0x145c2e88b1d0842) (w 0x15dc2bc82370a2a 0xf4415c8a190af6 0xeb62ad83cb07aa 0x173428b81ab14ed))) (q (q (w 0x15ec2bb828d075a 0x156c28a43ad8f5a 0x2dee07e814894ef 0x27243a2812f0901) (w 0x12e425f81910ec6 0x2ccc25584e509d6 0x156c2e88b710842 0xf541e883cb0af2)) (q (w 0xddc2354b7d8aee 0x8040d582d50a32 0x2ccc255862d03be 0x1fd45be86410b9a) (w 0x17942f586070f86 0xa3415c8a19075a 0x15dc1ea83d10796 0x2abc34f43ad8f5a))))) (q (q (q (q (w 0x25fc21780f70db6 0x161c1ff804d0bba 0x1714298852d0c66 0x190c26d859b12b2) (w 0x6c441487dd0ade 0x1f0c3fa8201040a 0xa34303860303be 0xeb415d80b90f5a)) (q (w 0x25fe11e82371032 0x2dbc0ab81310d71 0x194c2ce89ec96fb 0x1774229852d0a5e) (w 0x2df4591807308d2 0xf441e588671392 0x27b603687dd07aa 0x3c45b682e10f85))) (q (q (w 0x1eb41c187f513da 0x8c28e83771052 0x15dc10082050356 0x1eb24f6c7ad0af6) (w 0x1b642174b6d83be 0x25fc5b689ec8db3 0xd5440c83ad051a 0x182c4b5497f86ae)) (q (w 0xc9c250862c93db 0x12e427b4b6d86ba 0x2df62e286330842 0x162421184bd15e5) (w 0x25642e286330b0e 0x1f742b7859b108a 0x2df65be882896ff 0x166c5be8b7f1665)))) (q (q (q (w 0xf541e883cb051a 0x25fc40c83ad1052 0x25fe2c4887a875b 0x187a5bec1df11b1) (w 0x43c1734b7f8abe 0x6ac0d987c305fe 0x27425c0c28d0402 0x4bc3b14b8383be)) (q (w 0xedc1c389ea970b 0x2e260ef88ce970f 0xa345c44b8b8f86 0x20f25c6c7ad075a) (w 0x1dc1024b8f8bea 0x2d325c9c1df1723 0x18c417d4b4d858a 0x2d5409686b8972b))) (q (q (w 0x1d8c036815716de 0x28645c987451312 0xa344d188290572 0xeb41ea83d10796) (w 0xeb41468b8b0f5a 0x254c5b34b8b8f5a 0xbfc5918b9303be 0xeb45c58b8d0f86)) (q (w 0xf441e5828d0f5a 0x2d5c23543ad87aa 0xddc3fa883b01fa 0x109c5c388190a32) (w 0x15bc2cd85c50842 0x2c8c3e187dd0aee 0x86c10982fd0432 0xacc50c828d060e)))))) (q (q (q (q (q (w 0x20a41e583d507a2 0x1712109c3ad056a 0x1f3210ccb33085a 0x13d210dc49b01e2) (w 0x1084216880f16da 0x166c49c85c50972 0x286415a88290426 0xf2c1ea83d10566)) (q (w 0x2d9e14680e9075a 0xee403380410d71 0x126c1db8b6f02ae 0x108440c8563012e) (w 0x166c4ac85c50b02 0xeb415a828d1052 0x18fc10c40418426 0x166c1ea83d10796))) (q (q (w 0x231401782dc8433 0x131c42588670c4e 0x3f4557869f0dd6 0x206437687f50f86) (w 0x17142c08587084e 0x190c26d893912b2 0x1f742bb856f0432 0x10459188290b36)) (q (w 0x28641098b6706aa 0xa341d682b3056a 0x1061ea83d10796 0xbdc3188aa909ed) (w 0x191c23c85e10972 0x2dc09c42138242 0xf4411e81f10566 0x1940c7421981d2)))) (q (q (q (w 0x12e43b1821900c2 0xe1c29f81d71616 0x200c14681210426 0x104410857b1592) (w 0x2dc4414857901d2 0xf2c1e883d51646 0x109e1c3853e875b 0x484585847903ae)) (q (w 0x200c1d68b33097e 0xf54591857b1592 0x10441083cb07a2 0x12fc4e843ad8af2) (w 0x155c2a782ba8ddb 0x27440c187c29433 0x63c4aa84b9119e 0x1d8c03280610a96))) (q (q (w 0x75c10787ad03e2 0xf441e5823d051a 0x10441080e907aa 0x29563298a5480c3) (w 0x1d8a554c4a10c51 0x22ec1424b67899e 0x115422b8aa71552 0x1540ec833f0bba)) (q (w 0x84c4e8884708ea 0x12e45b388030242 0x255422384f709f2 0x152c50c87ad1052) (w 0x8dc14685570a9e 0xf541e883cb047a 0x10441087dd0ade 0xf441ea8b23075a))))) (q (q (q (q (w 0x18344d242138796 0x20842bd85791177 0x7f432449a58082 0xe3c3d689550d8a) (w 0x15420285570a96 0x11e4585863308ae 0x200c09084bf08ea 0x84c5998061134a)) (q (w 0x10441087dd051a 0xf2c1e883d51646 0x12ac36c4061875a 0x84e3ee856f094e) (w 0x171c2e184010c52 0xf544aa85810dca 0x152c3fa83d10796 0x1044108829051a))) (q (q (w 0x8f411b82bb0172 0x20842ab80610b9a 0x2c543fa42bb8082 0x200c29f83870242) (w 0x15e42bd82bb1592 0xf5459180411042 0x1f0a1d6c3cb07a2 0x74c17182010366)) (q (w 0xf5411b828d12aa 0xd5c1aa83cb07a2 0x17d42f281d700c2 0xeb411e81f10016) (w 0x2bc417245cd8f5a 0x14543fa81d106ee 0x7c400585cd0a2e 0x8f411b85e50bea)))) (q (q (q (w 0x1841ab83550aee 0x15ec15d8ac91006 0xeb402088210af2 0xd5653a81f080c3) (w 0xaec11e83ad00c2 0x191a030c0411042 0x4841d6c2f90bc2 0x14f429d81d7070e)) (q (w 0x15e42bd8ac91006 0x2c2c25c82188b9b 0x1d8c09081d703de 0xf441ea8b2300c2) (w 0xaec56488030796 0x10441085790af6 0x2dc25c813883df 0x14fc1c3839908f2))) (q (q (w 0xacc11e876303de 0x200c07480610242 0x15e42bd82bb1592 0xf5459180411042) (w 0x2b32030c3cb07a2 0x15dc28c85150bca 0x3c40ac41398af6 0x25c09c837708d2)) (q (w 0x208403087f5060e 0x179428b41398082 0x6ac0d9853d1032 0x15e4102820703ae) (w 0x14520f7c57b0aee 0x8dc10cc517163a 0x11e215dc57b0aee 0x2da459982f3097e)))))))) (q (q (q (q (q (q (q (w 0xf441e583570c82 0xad43d6806107aa 0x2ccc46687f486af 0xf441ea835716e2) (w 0x15ec56488030796 0xe1c02088210af2 0x179415d89551702 0xb4429e88410a7e)) (q (w 0xf542bd806103de 0x1eb42bc83cb07a2 0xa340208821056a 0x145c2f2835483df) (w 0x8040d581b31032 0xa340f7835783ae 0xad43d68577047a 0x7be2bd80411042))) (q (q (w 0x4e4401844f0fe9 0x20842bd85791592 0xfc24d41398082 0xb4411b822103aa) (w 0x1ae211bc097060e 0x61c0a880e5021a 0xafc17c81170ec6 0x150c05b823703ae)) (q (w 0xacc1838139012e 0x208403080e9047a 0x39616883d10082 0x1eb42bb823d06ad) (w 0x29244aa41398af6 0x4e429e85e50576 0x7bc41480e50f5a 0xf441e58579051a)))) (q (q (q (w 0x20842bd856f07aa 0x1fd2072c2d10082 0x15bc524413981ee 0x115c2f141ef8f5a) (w 0xd5e0ce85e2846f 0x20840f7854b1031 0x153c41441ef851a 0x394020882103de)) (q (w 0xf2e091847483df 0x2084072855703dd 0x18c0c740e58082 0x4a40aa41ef80ce) (w 0x2a341b881090a87 0x1b6603082ff0f26 0x1d8c36c80e50f85 0x21060f787628db3))) (q (q (w 0xe1c07488e10972 0x208436c839d1006 0x2e3a074c7f50082 0x43c3e1439d8bca) (w 0x16c0a8806101ca 0x14ec10781f100ca 0x1f0c17f839d0a8a 0x15ec11e857901ca)) (q (w 0x3a4020882100c2 0x1861aa853c8083 0x54c086810706e1 0x4844ee864681cb) (w 0x263c23882fa81d3 0x934128850e841f 0x5f401c817a86ab 0xe3432986ca873b))))) (q (q (q (q (w 0x21be324886e8db3 0x252a03cc65700f1 0x1a7232bc38b024a 0x129c314494b8d12) (w 0x77c1078b82934b 0x17942fa82e2841f 0x29260788aae93bb 0xaea53ac06915c1)) (q (w 0x182403042bb8c06 0x2aa60d98a4280c3 0x15ec11e857900c1 0x2b362c08aa880c3) (w 0x18441082bb1032 0xc0418487c30f5a 0x1042e980619052 0xaee30f85770af2))) (q (q (w 0x15e427f8b4f1041 0x203c31e88290af6 0x1872570c2bb0c7e 0x2b844014af18c16) (w 0x28243fa4ae195e2 0x203c57086031032 0xaec31e88290c7e 0xaec31e806095c3)) (q (w 0x12944a4406195c2 0x2b862a980608577 0x1fd24adc95b00c1 0x2c563148af18956) (w 0x1fd4255891512b5 0x203c31f861a963b 0x2aa43d64b1d963a 0x20844ad85810ad6)))) (q (q (q (w 0x2c7430287c315c2 0x216c3d64ae180c2 0x20844ad895303be 0x18457086090c22) (w 0xcf452d863695c3 0xc9c19483590d42 0x2da62af8818963b 0x21ea570c06115c2)) (q (w 0x160c43d4b6d8626 0x154c41045838b0a 0x268c3d64b7180c2 0x256c5b88ae10612) (w 0x28d2030c06116d2 0x200a4adc0f901e6 0x45c25c84bf08fe 0x1dc0c8814b09d2))) (q (q (w 0xe9422487ad0e4a 0x175c21085d30ad2 0x203c02085770af2 0x267c34e4ae19052) (w 0x175c2228ae096d3 0x20a402085770af2 0x2bc42754ae18e8a 0x108422487250322)) (q (w 0x1b4425284e495e3 0x2dc63ee856f14ba 0x15e40208af10ba9 0x20a4320880f0aee) (w 0x2e064a2846695e3 0x18ca5c3c2c105ad 0xdf25c5c4c10b4a 0x2e3648782db01f2)))))) (q (q (q (q (q (w 0x7f40c88a17143d 0xb0c32580751242 0x15bc35e8b8d0582 0x13a0fec1b30fba) (w 0x29743688431094a 0x16340fe86dd16e2 0x1e5452188bd0b16 0x2e2c3ee856f0366)) (q (w 0x7f625f8b82809f 0x208402787c30306 0x15a42a788190f5a 0x19044078af10ab6) (w 0x13e414874515c2 0x1bda218c4a70d6d 0x3d40a446f78c9e 0x6d41bd8510917b))) (q (q (w 0x2bc622285d695c3 0x22725b8c99f028d 0x1834529489d81fa 0x65a5c1c80314a7) (w 0x1a140d7820700ee 0x15bc25383c310f6 0xc4c3fa87450fba 0x18a44b38b5b0c6e)) (q (w 0x171c39685c30b46 0x2e3602787ad0b02 0x2e325c7c1dd0ca5 0x12842e38421160a) (w 0x13c40785810c52 0x1a843418196960b 0x15bc31b8b8d8626 0xa54148829912ce)))) (q (q (q (w 0x2e4e02787ad160a 0xf0c5cbc685032d 0x2e6e3ee856f1733 0xf845258a2513f9) (w 0x2d6c2e086311736 0x1604314848b0532 0x26e443d49fd809e 0x27f439685bf1373)) (q (w 0xa4414a8b930916 0x259c3ee856f160a 0x13c2c0862916b6 0x129c57945bf8f5a) (w 0x18b4396c7dd0ade 0x289602785a113fb 0x119c24880f502b5 0x1a8443d867908a2))) (q (q (w 0x1fd451283130c4e 0x15bc2e385890b0e 0x16842d186370fba 0x2c1602787450c66) (w 0x93410380770425 0x1f742b784a710f6 0xc4c3fa821387ba 0x2c142dd86290c56)) (q (w 0x18dc31985a30b42 0x2c163a287ad009e 0x6ac4338145040d 0x145428b880306ee) (w 0x15dc2bc854b1592 0x20e25c9c7f50af6 0x3f4557887b0652 0x1fd45c986070f86))))) (q (q (q (q (w 0x16242c385a30b42 0x1f742b785c70b8a 0x18d241cc04f0e8a 0x18ac2c485bb0e5a) (w 0x13c3b683ff0c5a 0x51407e87528e5b 0x1adc5578687005a 0x1f742b7887b0c9e)) (q (w 0x1cc0a28b808ea7 0x1d4c135820500ea 0xc4c2e185890c4e 0x1d143ee856f0c62) (w 0x113c2634145809e 0x1d4e0cd86eb0bc6 0x84c367869f062a 0x168c2dd86290916))) (q (q (w 0x1db439681450c6a 0x20e41ff87dd0ade 0x1d1402788191042 0x16fc3d68b050fea) (w 0xffc0a2872c960b 0x171442285870fea 0x2c142cd89591272 0x5162df87ad009e)) (q (w 0x18ac25384af16d9 0x18cc2d085bd0c52 0x1cb63ee856f0c6e 0x18b43158b970dc5) (w 0x2e32582c72d0fba 0x122c5cc4b6d8ade 0x2db431a85bd0c52 0xa643ee856f160a)))) (q (q (q (w 0x13c14882950e5a 0x15e42628b829703 0x161c25786289707 0x1cb45c18b81171b) (w 0x13c14a82911032 0x2c125c0c7f51042 0xa54148829916da 0x100c4a74b05809e)) (q (w 0x24e4422859b160a 0x16fc5c087f5009e 0x18da0a2c7ad028a 0x234a2dfc633144a) (w 0x21ec35084510cf2 0x16242df86270626 0x168c31b87dd0ade 0x16fe02786330b42))) (q (q (w 0x18ac2e383130425 0x234e02787450c52 0x168446985870b7d 0x13c31b86330b46) (w 0x1bac5a684c68b7f 0x1b3c34f887b0336 0x1f742b7862d0916 0x1abc07e832c91a7)) (q (w 0x15bc43d864f155e 0x1b9c3284a258fba 0x2abc2f180f50336 0x2c1652087dd091e) (w 0x2c14367869f0ea5 0x1f742b78a25062a 0x16242cd85a311a6 0x13c2e385c50b02))))))) (q (q (q (q (q (q (w 0x27f23a9c5bf0e8a 0x13c2dd86350b12 0xc4c1a08a2491a7 0x16242dd863511a6) (w 0x131a469c745009e 0x84c375831516c2 0x122c2d186310d3e 0x234c314862b0b86)) (q (w 0x13c3ee856f0ea6 0x1712109c5bf0e8a 0x84a3a9c3ff0b42 0x13c2df8753171a) (w 0x84e3d681450fea 0x16fe4fe83131449 0x2a7423280f51195 0x14d42ee81e10942))) (q (q (w 0x20842958531088e 0x100c5c188030ec6 0x206431a85bf098a 0x1f742c085bd0b0e) (w 0x1cb425c82990e4a 0x13c3a282950522 0x131c52c884283c3 0x1a7c2df86eb108a)) (q (w 0x2d6c314848b095e 0x15bc520872d03c2 0xa5414887450fba 0x1fd4407804f0532) (w 0x5163d681450426 0x18ca0f0c44709e1 0x84e02784e50b76 0x2daa2dfc59b1041)))) (q (q (q (w 0x774325472581fa 0xcfc31a472d8d3a 0x13ac41c85be9087 0x18d22dfc04f0b8a) (w 0x1042df85bb136a 0x20642dc84db0c86 0x12ac109862d064e 0x16fe030804f0b02)) (q (w 0x16fc14885bd1371 0x18b410984bd0982 0x16243ee856f0956 0x18d2109c04f0b0e) (w 0x84c3fa45bf95e6 0x5163d68145162a 0x194a109c48b0c51 0x18aa41cc11b023e))) (q (q (w 0x10ba469c87b0652 0x1440f446db8db6 0x26e6124887a936b 0x24e441085570a7d) (w 0x75c0a2804f0af2 0x4845858479070e 0x162457949fd8e8a 0x18b431584af094e)) (q (w 0xf0a512c7dd0ade 0x18a435184510b0e 0x3f45ab832b08ce 0xc9c1ac82fd0f86) (w 0x1043ee856f144a 0x1d14027833d028a 0x1732512c33f0682 0x181c28e45cd8aae))))) (q (q (q (q (w 0x173252cc81910d2 0x2c1641085cd8c1a 0x173641085cd1005 0x1d140a289391609) (w 0x27f64fe8803009e 0x484026804b0759 0x16041bb8a58875b 0x8f424582130d6e)) (q (w 0x5142bd85770482 0x226a52cc04f13fa 0x6ac434833d0b02 0xbf419b82e106b2) (w 0x104120823d01e2 0x1d14090804f028a 0x38418c815e90d3 0x19ec32989d5058e))) (q (q (w 0xeb401280e18786 0x219c425894d095e 0x484323840310d2 0x113c4fe87dd0ade) (w 0x1f0c3a2880314b2 0xc6634c869282bf 0x17020afc15f0fe9 0xf762c3862907ba)) (q (w 0x18c41ee832315e5 0x15bc26284c310d3 0x2d8c02789fd0fba 0x57e401815f0e8a) (w 0x131c3758b8d0d3d 0xd6419e86350b42 0x1f742b78a59066e 0xbf402789fd0082)))) (q (q (q (w 0x57c23687f5028a 0x189c4ed81ba82bf 0x193c5ad86870b02 0x7dc2b78341144a) (w 0x7a244dc04f028a 0x1442d183198632 0x232431a884505ee 0x3f419583291136)) (q (w 0x1d142b7883b1212 0xafc027814503ee 0x57e3fa815f0f86 0x10419e82fd06b5) (w 0x18426d8643028a 0x2c121adc04f0b72 0x12fc401835b108a 0x1d140af89fd028a))) (q (q (w 0x1304434435b809e 0x27f43ee856f097a 0xd6c3e1815f009e 0x12fc42285cc86b7) (w 0x13c1ad89fd028a 0x63a027c74502be 0x113c4c2414588f6 0xd6e5c2804e82bf)) (q (w 0xcf42e6c33706b1 0x13c17f80410e8b 0x226e087804e90d3 0x226c02782ff02a9) (w 0xa144a3896693b7 0x2bc2142c7dd0ade 0x206414288290c82 0x177c162826f1316)))))) (q (q (q (q (w 0xbdc17d86b9057a 0x276c08b8129025a 0x18d420384c31136 0x15e43b188690c6e) (w 0x13c17f80410aee 0x25a412e86b8850b 0x1732434c04f02ae 0x2d9c434812f068e)) (q (w 0xbfc1428803137a 0x13c0208241047a 0x226e45d8820850b 0x85245dc0a502fd) (w 0x194428f819b067e 0x113c07b85e3165e 0xac15f87dd0ade 0x1ae24a3c7f50366))) (q (q (w 0x2a540ac81290116 0x251c3d6830715b2 0x18ac16b80f1049e 0x1d8c15f804f0f9a) (w 0x81a4a3c2850f86 0x194403686a1142e 0xb5407b80ff02a6 0x13c3ee856f01e2)) (q (w 0x131409188349317 0x1e340178b570a3e 0x15bc439884b10ce 0x2cbc194832b0fba) (w 0xbe2433c2bf089e 0x45c35082f704d6 0x3dc07f898b0ca2 0x15bc2278b2f10ce)))) (q (q (w 0xca419582bf0fba 0x18d41378ab090cf 0xd6419e86371192 0x57c43387ad060e) (w 0xc9c19583290fea 0x1043ee856f128e 0x219e14287c3009e 0x3c427883a702a5)) (w 0x11fc31687cd0942 0x947809e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,144296340689158281091032394228289358675972),(4,1805979735667294212),(6,117658348609669),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(27,127557309087877),(30,108313439240333),(32,1925297),(39,1925272),(48,2040043),(60,19948161548430509430849540),(68,548917),(76,7181475908),(95,33539064479766),(98,67103094443791743204901012),(106,155035032051733),(108,6510207008),(109,155037179535383),(111,6510207038),(112,144294679052781217929632150964827378991108),(114,7342533808598742532230),(116,47833453936665),(117,67),(118,936857587298803845),(130,7181475876),(147,10256777048638680662034),(156,129196173205523),(157,7896021713497137275014),(162,67102983902946036624310416),(175,5839167565),(188,579423041885843643565333463188),(193,8412530502476195242009),(204,16039813207),(205,222108194734179),(206,218259904036963),(207,224307217989731),(208,213861857525859),(220,454892702778163205),(221,10773348923201055662084),(222,10773348927599370608644),(232,810742502202318980),(233,1026915284316102788),(234,1026919682631049348),(240,123709958094993),(244,10847144907794660253702),(247,999908531435200647),(248,95668787273862),(249,126455515512999),(250,126455515504774),(252,508966138433806377),(254,463924093771915289),(255,490947890223923237),(260,62129320009776),(261,101716705206406),(262,1112492474403037317),(263,3800484190579448946713),(265,7248535643),(266,56629010014249),(268,604186074354943536044875022504),(269,828755250436866101),(275,16108069005),(277,75319298277412),(279,1806001728584532012),(283,53881908641811),(285,1121523314164293729),(302,122060220211335),(303,130306893258900),(308,13503521126143398363185),(310,3355828239),(316,1053947328648847525),(319,508960089911697440),(322,15772426421),(324,131401304367238),(343,1053944579265675409),(349,274853822140296724579724247084),(359,12950091770787864870978),(368,846777897163456660),(373,101167217877125),(395,770107),(396,262474118076930293647676858374),(398,127008694296791),(399,77379886378340660414734484),(400,1044960471835836614),(401,7583735853),(407,125906632220841),(410,1153054008107507885),(412,128655545450658),(421,508960090381033489),(426,55531914371117),(427,1787985133870661682),(429,15772344471),(434,80273342496835),(438,125359158239381),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,1459212463857246212),(447,1459221259950268420),(450,125358017388676),(454,1468220762757849094),(455,1468229558850871302),(462,120958896783493),(463,1035945575865442438),(470,47830433603591),(481,15053020595190753755202),(483,923326993851793540),(485,51682885648403),(486,932334193106534532),(489,986377388634980484),(491,119860593524899),(493,124801348304932),(494,7584202829),(502,828761847507370120),(517,6308880399),(520,1071984270166909094),(522,131957435981998),(527,8781650092015765151889),(531,1071984270166507591),(533,436899746557460497),(536,6107603012),(540,1153054010859249871),(544,1153054010859307213),(545,1085480221950484616),(556,14351972260597132320786),(559,441403896477818930),(573,113260906021007),(575,122060220711062),(578,123709488226454),(589,101166412406932),(591,9224385468831423414426),(639,9187550532977523703905),(643,25389877416324768745963524),(652,1062977070777794724),(655,17614299348536116937945032780293390340),(666,1013430876867526815),(667,73753035317191154129739940),(671,1071984270166769830),(673,828749752879448211),(678,1153058410181042407),(702,6577340469),(705,2292182188181463838263381710028846),(711,13429734148748914294828),(714,131957301805228),(715,130307430383788),(724,13503521126143398363182),(729,131957436235982),(730,131957436039342),(731,131407076245678),(735,33249371154512781247004716),(742,104465954152624),(768,1121531563521417369),(783,140754200363192),(784,140754200363161),(786,131407076188334),(791,50581092057133),(802,1751936540138848260),(803,47834259308569),(804,1769950938648330244),(805,1787965337157812228),(806,1044949475913932933),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,118203875909655),(811,56630687612935),(813,3350793),(814,70730204196258027511496836),(815,108312969494662),(816,6174679117),(817,3318031),(819,3252501),(820,2271899778577775274351287710793772),(821,3350805),(824,3350807),(825,3186971),(828,3318043),(829,3350811),(833,3318049),(834,3350817),(836,3252517),(837,3285285),(839,3350821),(840,3186983),(842,3252519),(844,1769972931565568044),(845,14352044320389790793794),(846,1783483730447679532),(847,14499618272979467206722),(848,1819512527466643500),(849,1842030525603495980),(852,3285297),(854,16712081577),(859,50583642480708),(860,129202415255684),(862,3252549),(863,3318085),(865,3187015),(867,3252551),(868,3318087),(870,14794766178158820032578),(871,14942340130748496445506),(872,14610298737421724516418),(873,14942268070955837972498),(874,14647120165776485146642),(875,14757800630218742456338),(876,25994783133581884581265412),(877,14462679743887972073488),(879,9445818460806795624557),(880,120958427021465),(881,15053034108739421585474),(882,6778691661),(883,22542136057863),(886,53332152729625),(887,80273342496875),(888,756685010740740136),(889,1026900988382969956),(890,80273342496852),(891,1643872141999194156),(892,33853944789819434383802372),(893,15053047628335000698926),(894,1080944183911415920),(896,963850593599782998),(899,1035908187637710950),(900,684627416702812184),(901,1008886589873487968),(902,6493970066010503446663),(903,92919001415813),(904,4169455102501000355844),(907,810728206269186100),(912,131957436063918),(914,3726656680787848798233),(918,2150098843603384418182525842767876),(922,84122707066889),(923,486444288650321940),(930,101167217901631),(933,127008022667411),(937,62128782958640),(938,86871217586308),(948,9445755387320926019743),(950,5704917069),(952,77380144848956866029813934),(953,9003042556542897651821),(955,1085494518890045575),(956,1044960471164297352),(958,140749837828157),(960,12147957910),(962,1116968032187777040),(964,1108003719121903763),(966,55528894308372),(967,123314344747336099095494722),(970,463926291520200745),(972,1116994974048518160),(975,2150098844208105591415721020260358),(984,8634058124478226407589),(986,1117012568181407864),(996,477438192128532521),(998,4026966036),(1000,56631627259945),(1001,123709957996749),(1002,1080990366486618164),(1003,131957301805245),(1004,508929300297359377),(1005,74961333834901890245099640),(1007,454896551270432809),(1008,7932960241490194538647),(1010,73752887558569537844977832),(1012,1116972980930379896),(1046,9187586568371612090537),(1048,382835107532316694),(1049,846777897163497605),(1050,51682885672982),(1051,262474119257666047147430658054),(1052,15089828501747556081668),(1053,46733271146521),(1054,134152566751385),(1055,56629546762262),(1056,1058467971578970247),(1057,901179),(1058,7584145470),(1059,51682885484569),(1060,4161183766),(1061,50583374045204),(1062,846776246419480716),(1063,84122774044756),(1064,1053947327709200543),(1065,60480052568134),(1066,92919001432200),(1067,136900540309652),(1068,101712878960664),(1069,140754199969961),(1070,9076843046387410722982),(1071,127008023134358),(1072,1837524729771737138),(1073,9076811512392851906713),(1074,101716972601368),(1075,15772426327),(1076,8670969631970614755474),(1077,122060220391559),(1078,9113790554088039424148),(1079,25994340200031293565616132),(1080,1053944579265732770),(1081,3557064724),(1082,140753663434972),(1083,101715093651496),(1084,62129319837744),(1085,262470492037476332793191841836),(1086,1098981675520925843),(1087,1121499673456427156),(1088,968383332164452484),(1089,6936804533563641110676),(1090,1423196859769716780),(1091,62129319952446),(1092,127557107761288),(1093,9076843046387410083975),(1094,1108003719927292039),(1095,62129655570512),(1096,62129320009808),(1097,1044936279962443912),(1098,8634107674520225783943),(1099,1013428126947205270),(1100,95508275970799701485330437),(1101,8781708649257422340198),(1102,382843355748802585),(1103,1040432680804884615),(1104,12147957896),(1105,8892402627797768077488),(1106,77380144857964063808397509),(1107,9445786931761113522373),(1108,136905574113464),(1109,118207768879236),(1110,84122774044758),(1111,1085468676608802952),(1112,84122707067025),(1113,101165338525829),(1114,74357940935341591244529842),(1115,53332153090118),(1116,2271904730338006202848682145497134),(1117,66498447197157975984832644),(1118,382819713698390024),(1119,604187283354563639420124758212),(1120,310770916827136005),(1121,4026966052),(1122,262473514794756239832709087236),(1123,56628137549862),(1124,4161183782),(1125,30225949706249592599789572),(1126,53332153114694),(1127,454892702644117542),(1128,184668476852469765),(1129,2190762707686417882119095995187244),(1130,54431530385428),(1131,1153058410180968679),(1132,3557081110),(1133,109407917236309),(1134,486444289657053225),(1135,140750240481341),(1136,51682885673030),(1137,633898146676450631113330262220),(1138,53332152991769),(1139,936845491127328910),(1140,9445786909218977366175),(1141,6174646341),(1142,7748434239112925577363),(1143,1941596),(1144,508960090515308561),(1145,9003056068993060470876),(1146,9187541525778134745284),(1147,999903583431549078),(1148,414377898519330836),(1149,81919790981188),(1150,184665178586136593),(1151,117658348167263),(1152,8634116660276118233255),(1153,463924644199129120),(1154,846777892599603249),(1155,990895284665180300),(1156,46732801245209),(1157,414377898519330841),(1158,1053946228801650850),(1159,382835108740366361),(1160,436896998315434009),(1161,83019436843078),(1162,7584129116),(1163,47833453846550),(1164,47834460635161),(1165,51682885672985),(1166,7895855029175781105673),(1167,1121531563521933493),(1168,238708374114467845),(1169,454892702174330888),(1170,68916889132204192324452500),(1171,990912327162519700),(1172,855771350442336398),(1173,10133848102),(1174,1121531562716233909),(1175,999886538451083406),(1176,9445818464106941358256),(1177,495452589698629654),(1178,1153022671823994896),(1179,7674638264415529607304),(1180,7584145502),(1181,1121523316177813670),(1182,990895283725566097),(1183,7382720599),(1184,4094124070),(1185,8523395679379461947524),(1186,262468981064678267941168398340),(1187,71032693937109958155272245),(1188,33551491928950896100589612),(1189,1319612968828518444),(1190,47830433693704),(1191,60480052314153),(1192,62129319755817),(1193,62129320009766),(1194,1026940575633997924),(1195,7584145475),(1196,62129655570480),(1197,17614360195764928003663795611616092181),(1198,77380144839925474432139423),(1199,1153045214095081631),(1200,140752589553869),(1201,140752589643991),(1202,12349284485),(1203,7584129084),(1204,101165338640517),(1205,136905708314808),(1206,136904701681848),(1207,1153058409979633848),(1208,53332622876704),(1209,9445786909218037817489),(1210,9224227824150620029087),(1211,846777897163235461),(1212,990895284665180308),(1213,125355601207437),(1214,131956831281236),(1215,2292182188181057955849465059819566),(1216,1022420481855627428),(1217,5838782483),(1218,5704925261),(1219,8781690634858913120422),(1220,56628070391816),(1221,39049114948090696454437721833759481862),(1222,1044962121102721159),(1223,56631627399206),(1224,1080943081043664937),(1225,19949194593122984313012228),(1226,77379886360321863254818975),(1227,9076870068535266418886),(1228,56826302738913760392159300),(1229,10773348927599706152964),(1230,2150190453584585897409895756611588),(1231,1787965337627713540),(1232,103366442483775),(1233,62129320009769),(1234,7248502869),(1235,6510305342),(1236,123314603042287727034376258),(1237,12064648055249806393410),(1238,815233455163998292),(1239,508967237811044429),(1240,60480052568105),(1241,9224227824150620053663),(1242,10847144907794660253719),(1243,114361021636741),(1244,2150158270771006118243477641109550),(1245,7584178224),(1246,968375087102369939),(1247,7932901679850289528979),(1248,118209647992979),(1249,279250666902462485),(1250,6308732987),(1251,1564766),(1252,981902380337037398),(1253,1468220762757849127),(1254,463926293332221993),(1255,1153054008510218385),(1256,51682885287961),(1257,4160929811),(1258,4160954387),(1259,53332421550148),(1260,53332421550112),(1261,15772065942),(1262,1112492474403037348),(1263,56631627472937),(1264,1026918033095172228),(1265,968387732626989206),(1266,56631426072617),(1267,56631627399209),(1268,9150589481488032718968),(1269,62129320009798),(1270,136904567349432),(1271,122060219670551),(1272,27490542338055),(1273,936845490187804807),(1274,932341889620869256),(1275,7584178256),(1276,12148088985),(1277,7248552021),(1279,9187532518028922773672),(1280,140754200461543),(1281,53332018855968),(1282,876604),(1283,125351909556284),(1284,62129185759317),(1285,1747430194417139756),(1286,1044962121573073032),(1287,53332488609824),(1288,74961075454362627395952760),(1289,9150553421901131186296),(1290,1117018059967438940),(1291,401455),(1292,8597223167181031047312),(1293,6308634671),(1294,61029271093286),(1295,33853833920188962826453008),(1296,277330608654923736974124138512),(1297,56628204453895),(1299,127008492937426),(1300,3210030734989714432004),(1301,1085494518219407496),(1302,1117025213370474616),(1303,53881573187643),(1304,27491079413798),(1305,876636),(1306,17614360195764927892965315670062546948),(1307,56631425687559),(1308,56631627497522),(1309,53332421533776),(1310,508962288934756393),(1311,14757823148216879308818),(1312,382828510462550021),(1313,59380540940324),(1314,262473817100029646078455365636),(1315,454914145603756037),(1316,81919992356949),(1317,55531578957860),(1318,876638),(1319,101167217803412),(1320,454917444675936324),(1321,130857387729111),(1322,30830486412040401280090116),(1323,8892375587506359509128),(1325,14942340134597927993410),(1326,14610298741271156064322),(1327,9076883579334148350118),(1328,1085496165540438178),(1329,1098981675520925859),(1330,9076798001593969074199),(1331,134152768102563),(1332,1080983771162443888),(1333,986391683158671500),(1334,1108003719927685279),(1335,1044960471164190852),(1336,74357498236005667501834374),(1337,1085495066833854599),(1338,1108003719927357575),(1339,9003096605238199337156),(1340,1026907584043212841),(1341,16712081592),(1342,140752589668559),(1343,140752589545631),(1344,67102983763327300746215558),(1345,68010157743384189075587206),(1346,10133946418),(1347,62129789771824),(1348,55617266180316484999348264),(1349,101165338640531),(1350,101167217713285),(1351,6198822166328306073640),(1352,7785255666367503343748),(1353,828749752879349895),(1354,101165338624135),(1355,6510272574),(1356,73753367372096930460377261),(1357,756688860038086696),(1358,8302034746641488691220),(1359,9003074085041173471396),(1360,70729171056982813226320017),(1361,1121527164602982497),(1362,51682885648409),(1363,7584071759),(1364,486445391383273513),(1365,9445818463007429894320),(1366,140753663434974),(1367,52232909922324),(1368,262472003526792244406432153644),(1369,9187532518029124100264),(1370,382851052867067929),(1371,136899466543252),(1372,1121523315238346888),(1373,136904298971356),(1374,101166412406917),(1375,136904768757913),(1376,120958427021460),(1377,1153058410180960485),(1378,1153054010859307228),(1379,123709823836367),(1380,1071984270166999255),(1381,5839020054),(1382,508963389520125993),(1383,1108007568553951367),(1384,1031427680908943508),(1385,84122707067013),(1386,101165338640519),(1387,1067452079008948356),(1388,92919001432212),(1389,7933032305682778628231),(1390,74357129229057803179778183),(1391,9187577559523157352663),(1392,454917444138770437),(1393,140754200354951),(1394,8560081976655523029127),(1395,11207688214),(1396,53332622811168),(1397,70729097251986621515186335),(1398,8191286718314182787207),(1399,123709487833223),(1401,32039854985043497655459884),(1402,123709958095053),(1403,2150170650171030010138756093460486),(1404,16175079644),(1405,1108007568822427798),(1406,131407076245681),(1407,1085495068646211720),(1408,1008928926910234782),(1409,1008928925903593630),(1411,8449437547608159846548),(1412,101166412406934),(1413,51682885287958),(1414,119860593524820),(1415,815235655193903188),(1416,131957436039345),(1417,15089819494550180372486),(1419,125358017388693),(1420,1116976830227726456),(1421,252559716987521837668862312452),(1422,30575813869615915354610820456695316524),(1423,262463237744553761983627837444),(1424,6510256188),(1425,981897982155882520),(1426,8412679160296561352741),(1427,6174449709),(1428,418881499220639797),(1429,596758434119235748101247860910),(1430,8892402627796626940069),(1431,47834259144711),(1432,60478978646078),(1433,1008926177124515936),(1434,262470492037476332790507159556),(1435,184665178586120209),(1436,436895897662955557),(1437,60480052051990),(1438,6912647215),(1439,454892702778335252),(1440,8560118009301034123397),(1441,104466222612529),(1442,589330189420618157237992784041),(1443,14966202471),(1444,262472305979671137239970709570),(1445,4161183791),(1447,62129319977047),(1448,7382769751),(1449,53332153114644),(1450,12147957893),(1451,32039965697034236815974453),(1452,9076798001593970114583),(1453,7584186447),(1454,19949194593124084025966596),(1455,130307229204685),(1457,47832916992025),(1458,140754200355000),(1459,129207717585111),(1460,262463237744553761984097738756),(1461,3726656680787848798228),(1463,101165338615944),(1464,14647012049694654365700),(1465,74357461301979076927676551),(1466,454910295165706265),(1467,1153058409979617464),(1468,436899746758729745),(1469,382835107062530056),(1470,56628405936150),(1471,140754200338616),(1474,129207045922967),(1475,32989308690468),(1476,463926290513526825),(1477,6913007695),(1479,15089733912412425437188),(1480,216195324652494865),(1482,61029270994966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262c0a981dd0455 0x8ae02780f105aa 0x208410a833d1081 0x43408389430d72) (w 0xd6c23f804f0f26 0xea41d185188f27 0x15dc0d581b31032 0x8ac3fa481988fe)) (q (w 0x1e4c0a9881910e6 0xa143e1835b009e 0x55408388688457 0xca411587ad060e) (w 0x2d9c1ad89470656 0xa143e188671006 0x18da115c80f009e 0x13c17f80410e8a))) (q (q (w 0x1a142c22b097e 0xac0d981ad0272 0x1f742b787cd05ae 0x190c1af4139857e) (w 0x8ac26d8041064e 0x1d162dc833d00c2 0x4e61a0833f0271 0x2dc23d81ef0a7d)) (q (w 0x15e42a785d50892 0x1042bb83d1047a 0x21cc44c87f483df 0x195c4c186510362) (w 0x63a3c9c7dd03be 0x16a40f784051226 0x136c26b87931042 0x12fc23683d507a2)))) (q (q (q (w 0x1c14350822b16a2 0xcac32786af0d46 0x4e419e87451052 0xd042b782850f86) (w 0x8ac25f8637067e 0x190c1b041398f5a 0x18411584db0082 0x4e609c876280c3)) (q (w 0x186027830700c1 0x75c41085570445 0x18419e88c9110e 0x25c18380410b72) (w 0x45c0a24061809e 0x232417c8449067a 0x22bc2b481d70baa 0x15e404b80611052))) (q (q (w 0xc1c020857707a2 0x136c26b82bf009e 0x12fc23683d507a2 0x4e414287c30456) (w 0x12b421540618ec6 0x516092864a8273 0x7be13582730a59 0x2609380090cdd)) (q (w 0xb5c02880d30056 0xafc3e688491192 0xbfc02085cc850b 0x24a43b14361809e) (w 0x20c04680b70d72 0xf4411e88b102a6 0x3c41eac33d009e 0xd843e187cd06b6))))) (q (q (q (q (w 0x10ae0308803067a 0x90411e87e113b5 0xd8402780611006 0x4f43ee82848483) (w 0x9043e1842b00c2 0x77c44d4285809e 0xd862bd857903ae 0x13941bb84210761)) (q (w 0x1ae41cb84ab1672 0x53c0308803020e 0xc9c020833d06b2 0x9043e1822b050a) (w 0x200c1b088c9009e 0x3c416d810d00c2 0x13c12087c3057e 0xd841ea88c8829f))) (q (q (w 0x1f0c0a780611006 0x9442e3414f8482 0x1eb40a787f48457 0x53e030880306b6) (w 0x13c1adc3071611 0xbda215c14f07ab 0xa1419380411342 0xafc08b814f060e)) (q (w 0x9043e1804f0856 0x177c29788208083 0x11fc17a8387072a 0x12e4030880306c2) (w 0x434458414f8082 0x8f443586b9016e 0x184401804f07a2 0x63c0b080410972)))) (q (q (q (w 0x10425c87630316 0x10419e814e8083 0x200c5c283d50f5a 0x192a020c04f00c2) (w 0x47c0a4404f81fe 0x154102406180e6 0x8f61c7804d029f 0x81a120c05316b9)) (q (w 0x11da142c021036a 0x20e432983618716 0xf5624586b687a3 0x10ae36083c306fe) (w 0xde61bc8a5108c9 0x135e20184050c65 0x53a2b7c65b00f5 0x20e4329847700e6))) (q (q (w 0x1c141348634829f 0x177c1bc869e8aef 0x18d42d4831b0dfe 0x15dc33d86a302ba) (w 0x15e626183c28aef 0x2cd22bdc58d0c55 0x77c4d889830ae6 0x7ec082869e8b9b)) (q (w 0x29541c789830d8a 0xf841bd83ad0b9a 0x119c234894d155e 0x113c323840301d6) (w 0x295232dc121106a 0x19be07a80fb0806 0x1a6a33dc0eb14a9 0x1cc0a446b78806)))))) (q (q (q (q (q (w 0x1d1602a82028d73 0x47e08f807308ee 0x48441a89cd041d 0x99c1bc8ab0841f) (w 0x177c1628205035e 0x2cbc039811f05f6 0x196c107866f03ba 0x48441a844f0c8e)) (q (w 0x264231862880e7 0x3ac32d80730ae2 0xdec1d680e08133 0x11a44a68aaf07c2) (w 0x113c323840308ce 0x15e2070c121106a 0x1e7427e83d106f2 0x113c32384030f56))) (q (q (w 0x15ea107c121106a 0x130c579835586aa 0x1542ef82fb06f3 0x191c2018a55165e) (w 0x3ec07a820f089e 0x20d43ce87ab01c2 0x26604c86e50242 0x232a107c11b1195)) (q (w 0x46e08d857986ce 0x156c337c5c1104d 0x111c36e83b3085e 0x205c40687230d7a) (w 0x23141bf85710ae6 0x1b403a807709be 0x5240a383870806 0xd9c1f0812108ee)))) (q (q (q (w 0x119c2348aaf06ee 0x10be48d8099089e 0x53c329899b023d 0x266c11e414f8d1e) (w 0x1914345838b023e 0x53c36586af0d66 0x8f625f891a823f 0x22121c5c2490b8d)) (q (w 0x12bc1e1822d0452 0x100c24586e3023e 0xb44565814f08ee 0x47e07d80f5089e) (w 0x53c36088eb06fd 0x113c23282d11596 0x47e07d80f5023e 0x8a6101899b0409))) (q (q (w 0x246c2178121023d 0xf84465411f8132 0x10be01288ca845b 0x52420180251189) (w 0x2abc09085c788ee 0x1eac3ce80991236 0x113c233846907c2 0x61a357c11f0d17)) (q (w 0x2abc2e346c182c6 0x119c23483e1106a 0x1b7609086cb889e 0x1eac3ce84c31189) (w 0x113c23b80fb0806 0x1abc04c8121106a 0x73c37846e3823e 0xaf43a782e902c2))))) (q (q (q (q (w 0xf0c3298047165e 0x1194250848b1582 0x3ec3d5879d0dc6 0x113c23b840301ea) (w 0x3c419b8121106a 0x2643d386070d5e 0x118c4754099823e 0x119208fc0990d5e)) (q (w 0x113c04c811f095e 0x47e31382dc8133 0x1843e0811b0b8d 0xb0c2f1411b86ce) (w 0x524365842f0aea 0xd9c030820e8b8f 0x2abc030811b0b8e 0x119c23483e106ce))) (q (q (w 0x246c04c865b089e 0x1f043d9807280c3 0x57c1e1407381fa 0x53c08dc4c3098a) (w 0x3d43d987c100e6 0x264227806101fa 0x1d44a640619236 0x1a2a030c06101f6)) (q (w 0x264030879b01fa 0x37451c838e80e7 0xf0c36886530d8e 0x2660298633080a) (w 0x53e2a78445075d 0x2492107c43b14d1 0x171e17f810f066e 0x20d407584a70131)))) (q (q (q (w 0xdec23383e108e6 0x295204cc44f08d2 0x15d42f180dd0b9a 0xdec04c83bf0782) (w 0x119c23483e101d6 0x20d4227847300a6 0xefe09188ca8133 0xe3c2f186c90335)) (q (w 0x232a32dc3bd0b9b 0x1a2e21781df1182 0x196c41b84051661 0xbc10182f305e2) (w 0x48c345842f1196 0x113c23983e100a6 0x119c23480eb106a 0x2665268099089e))) (q (q (w 0x81a217c02111a1 0x178a32dc0210056 0xa3c34e468b8aea 0x11cc0168240851f) (w 0x3ac227883508ca 0x1abe0d888728483 0x6cc15f81ad0a3d 0x148c2178a548d97)) (q (w 0x101417982ef0bc6 0x26406986370c66 0x113c239805301d6 0xd0434e4099906a) (w 0x1aa371c6370656 0xe240d0406b8152 0x178c1bf88c50d76 0x66c2f1472387c2))))))) (q (q (q (q (q (q (w 0xa54148869c8ec7 0x12bc25386d08f27 0xa3e149828e8f5b 0xa3c13280790405) (w 0x1e6075864b0d3a 0x802132c329170d 0x1e6075899d00f2 0x8b6233822d08d1)) (q (w 0x29a357c0ff0d5d 0xbfc17040a784e2 0x1d16026874484e3 0x1443e1c0490405) (w 0x21823a2c74508ee 0x46a3eec2f903be 0xefc23b47e19626 0x11a455784af0e46))) (q (q (w 0x2cbc34586af08ce 0x3ac3f0844f057e 0xafc597868b0132 0x99c46443bf889e) (w 0x1a84133c1d9119e 0x3dc194832b0ca2 0xefc0d9887305ae 0xafc357868b165e)) (q (w 0x1d8a1dfc0eb089e 0x1afc34647238b36 0x124028822906fe 0x2314000840308ee) (w 0x3ac462468d8002 0x14523b1c02d0d7f 0x48c4e947e18a8e 0x200e16385e28feb)))) (q (q (q (w 0x80c1c782f108ed 0x178c329802f004a 0x1314227819b1006 0xbc01282028337) (w 0x8a2178c9830ca6 0xe3a407c1dd009a 0x203c17886c303be 0x10ac1bf868f0d76)) (q (w 0x1f821ddc3bb0782 0x10412143c18a02 0x10ae02088a68487 0x23a2347c04110a1) (w 0x10448646c38082 0x203e02088be8fc3 0x238a19cc0410671 0x1044ae48198082))) (q (q (w 0x9e602082789043 0x42414c0411329 0x10415740118082 0x5e0208016855f) (w 0x298200dc0410035 0x10432e48418082 0x214602088948cbb 0xc7a430c0411541)) (q (w 0x1044b9431f8082 0x21a602089fe90cf 0x2aca438c04110e1 0x1040bc48858082) (w 0x221e0208aea82f3 0x2d123d8c0410f61 0x10448048958082 0x226616285e28083))))) (q (q (q (q (w 0x226e4c1842f0201 0x20da453c2ed0bc5 0xeec23b48bf8806 0x26422781250d1a) (w 0x46a1ddc0eb077e 0x94457948c18ca6 0x1fd4261862d0c52 0x11dc20183bb1326)) (q (w 0xefc04c844f1452 0x118c0fb806101d6 0x23ac2318a33005a 0xa5413443bb88c6) (w 0xbb432d8ab10c6a 0x200c2f18993058a 0x6740ee81d90e06 0x1eb4335889b0d9e))) (q (q (w 0xefc227811b095e 0x264245806101d6 0x113c1dd846503ee 0x20f2134c099098a) (w 0x205c15e83bb8c0e 0x1c0e3a187c10d16 0xefc030844f04d2 0xcdc410426983ee)) (q (w 0x10bc46047f58c82 0x2640ef89830cae 0x113c381826901d6 0x9a60fb83bf00c2) (w 0xbc436381df0335 0xbc600887168337 0x1eb4367868d0335 0x3ac1df844f0236)))) (q (q (q (w 0x12bc04c84c50986 0x113c42584690e06 0x7dc13483bf00c2 0x40406b85e28337) (w 0x46c314866b0a0a 0x264227846506f6 0x7dc03080eb077e 0x282a06bc84b0336)) (q (w 0x6ac08242698c9e 0x416087833705c2 0x260c23b81df117d 0x3ac22780050246) (w 0x264245819b0dca 0x113c3a288c0800b 0x35c002809901d6 0x230232bc19b06f6))) (q (q (w 0x35c002809901d6 0xde2335c19b06f6 0x77423b82fb0806 0x195c284866b024a) (w 0x66c37280eb089e 0x2bcc2bb46578132 0x66c37280eb089e 0x3060ca80c08aef)) (q (w 0x6563508a1f0d06 0x1aa433e80c1053d 0xc6c06d86770ce6 0x102423b82f3032a) (w 0x7642bb840307fe 0x840138285085e 0x189c2ef84fd1326 0x14443a2858d0b02)))))) (q (q (q (q (q (w 0x18407583bf0a26 0x7dc04c848b0956 0x195c23480d7000a 0x1992010c19b089e) (w 0x28a408084770d6e 0x195c23480210056 0x113c06b848b000a 0x18407583bf0132)) (q (w 0x160cd86e503ee 0x1d0c3e082ff0209 0x7dc1df8061000a 0x24c0ab40058336) (w 0x6c00b87068043 0x1cc39840278022 0x155c1d74061800a 0x26615f8b2e80e7))) (q (q (w 0xcd441440c19626 0xbc206bc641056a 0x40600d80db802e 0x69c0d18b070f0d) (w 0x1a3c4388358820b 0x4400d86f0832b 0xa162f2886c8337 0x1ccc3df80f507a1)) (q (w 0x113c060429f889e 0xbc629381e88183 0xcd639e80fd0f75 0xb9e0d381a305cd) (w 0xefe3de80fd0e7d 0x2aaa048c09102b1 0x160428943d18ad2 0x15de05680c68a23)))) (q (q (q (w 0x1c2a32bc06f0295 0x1b72335c107021a 0x58c12140e181c2 0xbc617885e28ce7) (w 0x25d2346c3e108d1 0x9ec05b46a98bda 0x5e60b0817884f7 0x176622285690bb1)) (q (w 0x66a022c0a10089 0x12ac120419b802e 0x1bc4094874e8483 0x3c40aa8a8d152a) (w 0x1ade002879b00c2 0xb840bf81cd0149 0x10ec08783370b8e 0x119c2508a9d03c2))) (q (q (w 0x1b760308a8d089e 0x12e441a81171511 0x2d4c3d28a8d0dba 0x143cd80610d6e) (w 0x1b7613581e88d6f 0x1403088770d6d 0x20e41fe83c280c3 0x3ec27489d915d2)) (q (w 0xff61b484bf027e 0x20d41fe84bf0481 0x2d4c22788b7097e 0x1414517832c8483) (w 0x18a4316837f0b1a 0x20e408d46b788ca 0x245423185108e07 0x2b44170873f0356))))) (q (q (q (q (w 0x35c3a3833701e2 0x1d1639e872f0e56 0xd643ae816310e1 0x41419b817b15a2) (w 0xbec250833d06f2 0x2cbc02a85df0d6e 0x191c07a80fb0ca6 0x18422787450242)) (q (w 0x1ad408d80f10482 0x3ac34d86bb0d9e 0x416261815f098a 0xde60c6805f0315) (w 0x6fc0cac1630329 0x200e19b8ac105c2 0xde60ca868f06f1 0x2bcc422889f0e81))) (q (q (w 0x1c241bc82450552 0x1d1c41988030216 0x1cbc39580d7066e 0x90403080e10e7a) (w 0x57c26284c30972 0x119c250846906ce 0x5ea082c44f020a 0x16b43e24803832a)) (q (w 0xcc431588950b12 0x91440183270672 0x155c25082fb15e6 0x11dc02a83870d6e) (w 0x3ec14f87030ca6 0x18422780f101ea 0x1ad43a8811b0ede 0x1ecc34d86bb0d9e)))) (q (q (q (w 0x1ccc261815f098a 0x1ecc39980e1020a 0x2840084105820a 0x90c44a87170b62) (w 0x5ec0b1816502c2 0x1f12050c76f02fe 0xd4c3158ac50b12 0x2bcc12280a1064e)) (q (w 0x1adc17d85570942 0x194c14f804700aa 0x3c407a80fb070e 0x1d4407081210c8e) (w 0x1aec17e87bb0e66 0x1b3c34d811b0d6a 0x113c0af810501d6 0x130c25c824100c2))) (q (q (w 0xacc05240a1898a 0x200c0bb835907ee 0xbc2070c1950d1e 0x41617b82f90682) (w 0x90417e891b0e89 0x20da0afc0610142 0x101417785e30a46 0x11cc319836700a6)) (q (w 0x20d425784a708d2 0x57c22786371096 0x246c399415f8142 0x126a050c0a102be) (w 0x28443b8061021e 0x4b40a8415f800a 0x4a40bc42418102 0x1443b849a82f3)))))))) (q (q (q (q (q (q (q (w 0x1a3a14fc0a100c2 0x20454942ef8552 0x434083871705e3 0x1840af8751053e) (w 0x186050800510ee 0x28607a80fb0ca5 0x18d20afc5630a31 0x640bc429f8b46)) (q (w 0xcc62d185c282f3 0x3dc07f864b0f59 0x8721b3c46908ca 0x16da24dcb4103aa) (w 0x9340dd4523886a 0x1ade19e8b428b63 0x1b242f18527071d 0x11c408282f90d2e))) (q (q (w 0x2d5c57b4105898a 0x18da1c7c0eb057e 0x192c34e84718682 0xb6c4e2802f049a) (w 0xe3a34bc4631652 0x131408284770246 0x113c04c82bf000a 0x10141b3410580c2)) (q (w 0x3ac22780990c66 0x20d4091869711c2 0x113c04c82bf020a 0x46a082c06101d6) (w 0x41423380eb0182 0x1b8a060c061089e 0x30431b862d067e 0x119c07b80ff0c96)))) (q (q (q (w 0x3ac2278099020a 0x2d0c4dd406180c2 0x35c5028827064e 0x12fc19e880d05fa) (w 0x1e4431986350ec2 0x1403087ab0ae6 0x15f2002c0610f82 0x1840028575089e)) (q (w 0x20d41fe8472800b 0x9441344061889e 0x382060c2730133 0x35e19b88331106) (w 0x1ed2070c4b30f69 0x644394410589a2 0x159c31d861e8237 0xcc650b833086cf))) (q (q (w 0x170a1c7c6091059 0x6fc1214247848e 0x1f8417282e10592 0x11ce0b0818c87fb) (w 0x25fa34bc56b1259 0x12d400d46e38b0e 0x14fc41247038966 0x1f8631d8aac8e8b)) (q (w 0x1462070c4b501c1 0x36a401c5910702 0x14fa06dc4b30e06 0xe0c28c453f8b32) (w 0x146a414c5630392 0xe0c416c5e50be2 0x9dc0fa48398392 0x21b611282211097))))) (q (q (q (q (w 0x220e25784a710f5 0x11a2284c50908d1 0x1bdc2c74895805e 0xd9e18683668b1f) (w 0x187a37bc4b51645 0xc3442d489b8aaa 0x68c0d2821c913f 0x216e184885a916f)) (q (w 0x14fa45fc1e7163d 0x2254116453f870e 0x252c0dd422d85b6 0x20e62b18838912b) (w 0xd72460c0950449 0x1b2a177c6c305de 0x4941b046cb8362 0x2316347818a86c3))) (q (q (w 0x232e29d838708ed 0x143a468c03b02ed 0x64447e48e18366 0x23a60c88b3691c7) (w 0x186247ec68f06bd 0x25d442049018abe 0x2c4121490d86be 0x244e09284748163)) (q (w 0x146a492c08302a1 0x1502494c383039e 0x21c4111406580ca 0x25c449492d9126) (w 0x24b2449c72f060e 0x10618380970082 0x7dc496c2d1061d 0x4e0098a70928f)))) (q (q (q (w 0x20ea4a5c3431365 0x24da2d8c9090b62 0x94c2ed42a7854e 0x14fa49bc2190a2e) (w 0x151c54f453f83ae 0x25ce1c38a7092bb 0x146a4bfc1ad05ad 0x2341c18153007e)) (q (w 0x200e2ad88029317 0x24024c9c6031585 0xc3458449018c06 0x24a63038928932b) (w 0xff24a2c36b1289 0x155c02042e785ce 0xda61b488368083 0x1b8a06bc2fd01ad))) (q (q (w 0x15c42c143fd8ae2 0x1b8e0f288c68b07 0x5e21bcc01506f1 0x132c0824179820e) (w 0x10ec2198010820b 0x5b60b68324906f 0xb6a192c1650315 0xdb41d848c78362)) (q (w 0x77c411436d82b2 0x26c600d87549337 0x1aa4d9c0970e8d 0x1664319406b80fe) (w 0xb0616082d8939b 0x18d42cc842701d1 0x2c6a213c12115ce 0x1a2c34c49d388ae)))))) (q (q (q (q (q (w 0x7a458d869308ae 0x8c1d6824d0626 0xbe44a687cd04d6 0x3ac15f887316c6) (w 0x14fc31943ad8242 0x1a2e4728b0b0a7f 0x2c2c23a834113a5 0x253609080eb108e)) (q (w 0x1a2e25f81210d15 0xbe402ac05508f1 0x6b400349d3824a 0x1544a649db8366) (w 0x276a02ac1211616 0x11d24a6c0eb057e 0x27f626189db88aa 0x3ac32286650205))) (q (q (w 0xf2e22b83ca8ccb 0x232222bc0d30cc9 0x3224ffc34103b2 0x103c00b40c98152) (w 0x4944f843e787ce 0x27c63288722824b 0x1bea120c3070481 0xafc3ef46fb8d46)) (q (w 0xc1c04b88ae940b 0x8c411a8346915f 0x282e19f86a0868f 0x1992512c26f10f5) (w 0x298c3b746658796 0x28be0ef8b3a9453 0x80434480230379 0x167c0ef89890d3a)))) (q (q (q (w 0x167e2cd8a2e837b 0x28be4db89f30de1 0x214a22ac4551549 0x16a21c4c59d0712) (w 0x167631b863304e6 0x16a621f84370335 0x512429c1a5115d 0x15cc33741238246)) (q (w 0x11bc29541458ae2 0x23c37e446f8bba 0x2d4145466f810a 0x9428940b58b5e) (w 0x4842cf428b8046 0xee402e83ae9473 0x229e453863480bb 0x294621a843d0021))) (q (q (w 0x295649982f30a61 0x3a4499863108f1 0xacc1ac40e98242 0x238647088169267) (w 0x29661ca85570a81 0x29862ba85730a59 0x13d24cbc5ab132d 0x17ac23e4a638c82)) (q (w 0x2a762a9853a9513 0xf1421e85b71659 0x7643964a9f8462 0x2a864cf82f88e5b) (w 0xafc07980f90e5a 0x1aa62f386a8954b 0x14f429d806903e1 0x17bc2fa89749567))))) (q (q (q (q (w 0x17942f8880e9583 0x1edc00287b89587 0x2b4600286f49597 0x11f2573c0050ef5) (w 0x1d9a574c4cd0722 0xe40524aeb899e 0x29f201cc17d02f6 0x133c3aa4a7d899a)) (q (w 0xdbc32e814e95e3 0x6c0088a69004e 0x145864027802e 0x17ec23e4af79392) (w 0x2c1e14c85c4960b 0x55a544c5e51511 0x133c09b4b139156 0x2c56306885f08fa))) (q (q (w 0x11fc241849909b1 0x5340248a448933 0x9ea522ca47028e 0x9ee0c5818709aa) (w 0xf0a4bfc32b12fd 0x944a24b1b894a 0x53423584670092 0x17fc23e4b29828e)) (q (w 0xdcc23e4b2d8bea 0x10a44d74b2f86e2 0x26be2a4851a8853 0x1502598c4b90c65) (w 0x18341ca81a50352 0x2b5c47a4b358efe 0x23d62ac86030a36 0x80245bc2b5116d)))) (q (q (q (w 0x2b5e0d78a430496 0xbd402680dd0db1 0x1b8c0f7898905f6 0x6944c3404d83be) (w 0xb3c26340dd8352 0x3761ca80dc859f 0x2236cc4b515e9 0x2615f80f701fe)) (q (w 0x13a4c3c8030df9 0x114c233404f81ee 0x105c23f4af581ee 0x2cde19e84d5031e) (w 0x2cdc1eb84d30649 0x7bc43d4b37867a 0x1e443ba85dd08a2 0x2ce6255846683df))) (q (q (w 0xb6c189824d03de 0x1e1a0f7c2bf0f9a 0x26243e48299130e 0x54c00e86f100da) (w 0x7bc07888b115b2 0x1e440d18b3707b2 0x5400c87010e9a 0x7be397800f115a)) (q (w 0x2dc458817103c1 0x63c0c5847f082e 0x5c611c8015099e 0xcf40b881ef0f05) (w 0x5400c87010e9a 0x5c6397800f115a 0x11fc54084170311 0x22b41ad876a8313))))))) (q (q (q (q (q (q (w 0x5c410a800f0e5e 0x7be1d4848282e3 0x3c00c81710de9 0x29ea0b8cae7002a) (w 0x14456435b8616 0xea6007872f0ef6 0xea61d487810e5d 0x18ca0b8c1710ede)) (q (w 0x105e2d2894f0806 0x1e5c37983891159 0x224c4298b090ac6 0x1cbc0b884170ed6) (w 0xe2600a8019001e 0xc1c378841702e1 0x64007872f0712 0x26ac1c64171802a))) (q (q (w 0x14aa1c4c7910eea 0x1bd220bc52d1396 0x1e2c02086f1147a 0x8fc397823302e2) (w 0x10600c8015001e 0x8fe2a58ae71669 0xc9c13880410e2d 0x8fc37980f10346)) (q (w 0x640b8878b0e5e 0x1dea020c015001e 0x1044b347819642 0x5c43c5823f0de6) (w 0x10600a8019001e 0x3c00c8ad10305 0xbf452747c9802a 0x3c40d187c90ed6)))) (q (q (q (w 0x1f263b785030082 0x5400c800f0de9 0x1043e4885381fa 0xba419387808f93) (w 0x1e1c429876f0c0e 0x69c07880410f92 0x1dcc31440418346 0x1dce255846b06ee)) (q (w 0x181c37a81a90346 0x10400a8019001e 0x13943c987528f03 0x158c21186bd0de2) (w 0xbc28c86bf06fe 0x119c235845106ee 0xca43c881a311f2 0x18a42c3857f0c5a))) (q (q (w 0x1e0438b877b0956 0x6400780410f0e 0x8fc3c54041802a 0x16044fd877a8f03) (w 0x6440a340418082 0x214e31f885a8f93 0x2c7a449c24d15e5 0x3724c3c0f901e6)) (q (w 0x179457482390b6a 0x254438340dd8bd6 0x133c23f8387072a 0x1e0c0a381170e9a) (w 0x5400c800f0082 0x26ae1ca8b1492a3 0x18b425085350ea9 0x111c00a800f0032))))) (q (q (q (q (w 0x1e024e5c0410f06 0x1bc403b82991312 0x1e1c3038a2905fa 0xcdc4e5801d12ce) (w 0x5400c800f05a2 0xa5437182689397 0x9340de8b3a947b 0x28f44c482010286)) (q (w 0xb443c881df1282 0xbf437889510f02 0x69c17480f10a06 0xc9c3038a290346) (w 0x6400782d11396 0x3743c54143802a 0x1a7c37584c71272 0x28a431484a716b6))) (q (q (w 0xb443c887750b72 0x1b942c0832708da 0x5400c800f0de6 0x18da06ec0410f06) (w 0x65c26387d91126 0x2d6c34f867f0dd6 0x6f602087910eea 0x129c4a886e508da)) (q (w 0x192a33fc5810c52 0x2d6c0de87ad0dce 0x3ec07a8915094e 0x37417e86f10cfe) (w 0x11b43c887750dca 0x3c00c86f30b02 0x1dec4e58143002a 0x50e3068a5881bb)))) (q (q (q (w 0x1dfa06ec0dd0751 0x3c00c80dd15a2 0xe8428e40dd802a 0xe6c1eb8b5f0fa6) (w 0x218c23f8afb0bd6 0x6a40d1874d115a 0x6400787010c1a 0x543808af1002a)) (q (w 0x2d5a0d4c019001e 0xea648a81bd96b6 0x1bcc33fc58112ce 0x5c43c5877b0352) (w 0x1e0c3c887750e5e 0x2b9c06e87170082 0x10600a8019001e 0x1e443ba85810751))) (q (q (w 0x6400780dd0e2e 0x189c0de41a9802a 0x1c5c3c88775037b 0x5400c800f01ba) (w 0xbe402581488753 0x114c017851f023a 0x6a41d4846708d6 0x20ec48480fd0652)) (q (w 0xc8c15f87910eea 0x6400780dd0e2e 0x3c02086f5002a 0x1c1a020c0150032) (w 0x16642cd81d70a8a 0x121c08b863505f6 0x1041b9837106ea 0x6a6097889681bb)))))) (q (q (q (q (q (w 0x374422860d0e0d 0x183449c870681bb 0xdcc1b884830753 0x11fc25c88ab0082) (w 0x147e02083711156 0xf8c20b85dd08c9 0x92c3508af30d92 0xd0419f85c10b8a)) (q (w 0x3ec328472f8b36 0x35c38b40f581ea 0x100c2c1474d81fa 0x108437985c113d6) (w 0xd941da83b10ac6 0x166c020837106de 0x3c43a686f48eeb 0x1bc43ba806d0292))) (q (q (w 0x45c3aa80410b3e 0x12e4020837108fe 0x1bc42ef87dc8e9b 0x14543648563082e) (w 0x16244aa86a10d46 0x122c31489150afe 0x45c3a683bd091e 0x1bbc1ba84b908fe)) (q (w 0xf34236837106de 0x179402083c707a6 0x147c3848341067e 0xea430687070b36) (w 0x14ec14185b48753 0x2a943c9474d8a82 0x6cc3c68201052a 0x2c5459981830e2e)))) (q (q (q (w 0x1bbc0f686f1067e 0xdcc1e383d306ca 0x1bcc28f870908da 0xf341d4874d0a96) (w 0x16e41ba804106e2 0x155c0f8477583ae 0xdc41e683a90e9a 0x1dd42dc83750082)) (q (w 0xea42ab874c8eeb 0xdd40208371079a 0xc9c1ac47818b72 0x1bc418787df0f07) (w 0x1514588833d0f02 0x152c37982d10eea 0xdc41e683a90e9a 0xafc2dc83750082))) (q (q (w 0xdc43a685530a3e 0x1041e683750752 0x155c37847758b72 0x1dd438b846d0306) (w 0xdd41b8874d0a96 0x147c38483a90b72 0x2cca3bac041079a 0xf341b987751356)) (q (w 0x147c02083c707a6 0xdc4598847c8a3f 0x166c1d4804106e6 0x105a1b9c51f0e0e) (w 0xce21d4c6d10d8e 0x9e41b140ad815a 0x12e406e451f86ba 0x29c206ec3730c6e))))) (q (q (q (q (w 0x37457b43738aa6 0x1041e983c7079a 0x1cde2c0873681bb 0x2a9a1b9c60906e5) (w 0x22c38047758ea6 0x1fc06447818102 0x154c1c983208193 0xe6e1cd89968f23)) (q (w 0x290a3c9c4d315f5 0x4cc3c947dd8b02 0x1960328a708fbf 0x38e07180e702ed) (w 0x1cb20b7c49702dd 0x3cc07c84978652 0xbe443988c312fe 0xfc3874863857e))) (q (q (w 0x224e31d8b768e1f 0x26ba44bc4c915f5 0x872455c6030a02 0x53a4a8c2fd056a) (w 0x29d4436414f872a 0x1db427549ab8442 0x296c35049af8956 0x19741c880109397)) (q (w 0xf1420787908cbb 0x4023c8ca9d0e9a 0x28a6249840d07d2 0xd8c51ec3270c55) (w 0x8262c08209051a 0x203a527c12f0ea1 0x4345694a598706 0x2b4e31f820894eb)))) (q (q (q (w 0x1ee4573c4cf0ea1 0x24e258ac7b7000a 0xea2363c6c714ba 0x2cba1d4c27f1206) (w 0x240e4a181350266 0x1eda44dc3091135 0x149c4534b1f800a 0xff42588628914f)) (q (w 0x2cbe20182ce8963 0x16de2e882a50b6d 0x2e42598c2c50e59 0xd041344b378532) (w 0x156430c4b41867e 0x16dc2ed4b438c7a 0x2d162f488688b6f 0x182427f85e90c39))) (q (q (w 0x25be31e896e969b 0x105a24dc2310935 0x5940c644178d8e 0x208415283388d8f) (w 0x1a41054b5d8d86 0x2d92034c53b0a7a 0x128448a420b8c7e 0x2d7e21284e48a7b)) (q (w 0xe6a5b0c2cd01dd 0x16441e0439b8c1a 0x2d96527847e8783 0x2b61ac80ad0319) (w 0x2d9e219831d0201 0x28a41ca849508f9 0x1ee45b384b70c1a 0x12561f487b7000a))))))))) (q (q (q (q (q (q (q (q (w 0x75c0ef88af0f35 0x1ef42c0898f0f8a 0x17c4314857f0a2a 0xe945278afb0bca) (w 0xe1c3b7865d0742 0x12543df8a2907d2 0x22be5148b650942 0x1edc42284c10e5d)) (q (w 0x1c5421b81010912 0x1f043d984e50696 0x11b41f484a10842 0x1efc3e288af0e66) (w 0x10cc06d4101892a 0x36e1f481010f76 0x111438a8b790f75 0x22bc39980db0892))) (q (q (w 0x36e56584a10842 0x288a080c4b916c9 0x4cc38b434b946e 0x166452987d4892b) (w 0x11f41c3852a8e5f 0x1502457c44d0bba 0xe54280854b0506 0x16ce2d985b50c1a)) (q (w 0x2a42511c0830761 0x27641d44a29811a 0x28de43b8b088753 0xe6a527c3c51605) (w 0x304319439b8a8e 0x18dc31683130c52 0x13dc06d84f28183 0x3ec4a284649523)))) (q (q (q (w 0x125609a849495f7 0x144a0b4c169137d 0xb145124513849a 0x2bcc31a82f705f6) (w 0x241a512c0c1097a 0xa8e15182af0672 0x55a483c2870b69 0x117409b4b03825e)) (q (w 0x3e40118872826f 0x10fc06449219242 0xabc1a186c08193 0x2c2600287568d83) (w 0x2a625b2c0050fd9 0x37437e4a998c0e 0x10602087968dfb 0x1e5e08581130df9))) (q (q (w 0x1ce45b6c0050e75 0x2de600287a296ef 0x129c2484b818f42 0x10f41dc449188a2) (w 0x26618980989707 0x73c17282cb01b9 0xbe25c2c2e10c0e 0x11aa36ec2f70dba)) (q (w 0x58c0c64afb95f6 0x22de45b8040831b 0x2a720b4c2cd02d1 0x151c4cb42cd8c12) (w 0x2a763018b42932f 0x2d9a481c60d1205 0x15c404c4b438876 0x1bee2b986fa8133))))) (q (q (q (q (w 0x1e42013c3d7004d 0x3ac00447918c12 0x2d9e2018af28013 0x1d8a556c6411559) (w 0x1d8e23284671466 0x21d21e0c3810781 0x2e1e3208aad0926 0x2e3625984cb09e9)) (q (w 0x1bf2452c8a51031 0x5940b08b918022 0xf0c261859c9727 0x93c4614b978e0a) (w 0x12c25ccc32b0c56 0x9a258c69b0dd2 0x53c1cd831d0702 0x1a5a34dc5b90a42))) (q (q (w 0x18b234bc60b0606 0x47405046e98916 0x8025cdc14d0296 0xe0c28d4a319462) (w 0xc5405f4b9d8a96 0x14042a5885c817f 0x444138485d8c1a 0x32604f80c88223)) (q (w 0x11d22acc55915bd 0x4843238b6316ce 0xcdc31f835c95bf 0xc0c1c74b678602) (w 0x2e8655782ce973f 0xffe20083ff0c65 0x186a200c2b31181 0xfbc1904305860a)))) (q (q (q (w 0x10ac57f48c1875e 0x2bfe36c865c8857 0x18ca24fc165093d 0x3a425f8ba38a52) (w 0x121a376c6ed174b 0x116c30684d300ca 0x2b560988ad4974f 0x49a1b6c55b06d9)) (q (w 0x114c1e18af30ce2 0x165a338c5e108a2 0x11c2130c26107f2 0x14d43a843f9897e) (w 0x128425587bb1686 0x1efc2c086291596 0x2d2448a44718f6e 0x11c64d184709693))) (q (q (w 0x25945b780670df9 0x245c17b406782ae 0x15663018558922f 0x14625b7c0f50d41) (w 0x24c0724ba987d6 0x12da049c47f072e 0x752072c3c5079e 0x88c1108253007e)) (q (w 0x7562b587790476 0x88e31480990c59 0x23ba11dc59307a1 0x198427242538942) (w 0x11244f943cf895a 0x23dc42044b78572 0x20842eb834d0cc3 0xd461a886608baf)))))) (q (q (q (q (q (w 0x1efc1c389e70f79 0x17542a781010ab6 0x166425c85d706a2 0x36c5a086350c6e) (w 0x9442bf87c10ede 0x12ac31683270c52 0x1edc3a88733025e 0x5e438b40db8f76)) (q (w 0x2d0431b84b910d6 0x94409787c114ea 0x1edc255862d0c52 0x1eec39980db0ea2) (w 0x1b444cf8a2481b7 0x1f0406084bd0f66 0x12f43d98669148e 0x12ac3e080c10982))) (q (q (w 0x2d044e141018f6e 0x26141f185e108d6 0x94425587c1135e 0x18b431482510202) (w 0x16e406d87b70956 0x36e56587bb0f36 0x177417c8a650a5d 0x272a080c5e1089a)) (q (w 0x1624319834107ba 0x18d442184ab0c52 0x1edc3d987c10e5e 0x1f1423887bd1596) (w 0x36e3cd87bb01b6 0x5e6012802f040d 0x2c2a1a8c1df15ad 0xd041114471974a)))) (q (q (q (w 0x28da2ebc4ab0a5f 0x1c540c88733025e 0x1754210844909d6 0x36c0fb87bb056a) (w 0x245439787bc8cc3 0x15a433047158b72 0x18a42bf87150f8a 0x175c31a87510b32)) (q (w 0x1edc2558b1f0f72 0x18aa06dc7bb01b6 0xe2e1fe8af30716 0x7d22ebcb051591) (w 0x1904562466180b6 0x190458a8a908e2f 0x1284278472f81b6 0x1f1406d8b430e2a))) (q (q (w 0x2b2c06d8ae70e5e 0x4845ca89d08e2b 0x24542a587bc8ef3 0x14d448184a1006e) (w 0x1f1406d876f1686 0x129c11147bb8e5e 0x1d443dd8aca9043 0x1c5638a86330972)) (q (w 0x51a3ddc3411041 0x3d414d81490176 0x79c34c86a10d4e 0x253c298858905e6) (w 0xb3c26b8b5b0ea6 0x2b2c0d487330f76 0x1d4431987b7000a 0x18d41ee833f0682))))) (q (q (q (q (w 0x1f0438a87bf0faa 0x1f1406d84db0f66 0xe5456540f58e5e 0x125444b471581ea) (w 0xe844148ac30cba 0x1d443dc83a50876 0x1ef42bf863514aa 0x253c3cd89eb0b82)) (q (w 0xe1c3e280db0ede 0x1c543ea87bf01ea 0x88a1d0c4210e5e 0x7941d085350942) (w 0x1ee406d87510a62 0x3d41c3863514aa 0x1cbc38a87bf0faa 0x3d61eb865c81b7))) (q (q (w 0xe860bb816310c1 0xbfc0108b551159 0xb2c084887e8043 0x1c560ec8a30892b) (w 0xa3415c891d1311 0xcbe19780da8e5f 0x2cea1f0c3e111d5 0x151c54c47338ef2)) (q (w 0xe542eb45478a02 0x274c33245d78c1a 0xce415185768ccb 0x132c26889548547) (w 0x21ec14f86688aef 0x1d4631b8635080e 0x1d4e31b8aa715e5 0x2cc23b7c58111b9)))) (q (q (q (w 0x1df4502479b858e 0x208c3becb89051a 0x227c2a9881b0f5e 0xd6c185861f16fe) (w 0x92c2c58b1c8f67 0x2aa45028b3d051a 0x236c402458b9712 0x1fdc2f488690f22)) (q (w 0x162c41185531152 0x209c075830b03ee 0xd6c3d9863f1022 0x7540ac458b8a06) (w 0x19c53741d58616 0x1ebc2b589b312ca 0xc2c09e85030b16 0x20c549458b86b6))) (q (q (w 0x41c09488ec8f67 0x25943b287b30dfa 0x206c4b585f30bea 0x162e1ad830b0b16) (w 0x1ecc3dbc1290df9 0x1f9413c89dc8f73 0x1eee30d836306ba 0x2a523dec33701b5)) (q (w 0x1ef424a86fd021e 0xc2c06d8a8d06b6 0x41c37e458b8b16 0x1f061808a7a8f7f) (w 0x1a5c4f681830f5d 0x1f16180823d100a 0x214c31f8b7f0f75 0xc0430287c51022))))))) (q (q (q (q (q (q (w 0x1fdc3a380db066e 0x1eee2c580db0f82 0x1b643e0c4b314d1 0x1d9425c8a7f09e6) (w 0x162c3a387f71236 0x17a453847c58c7e 0x154c5718a01072a 0x182c31f88530fab)) (q (w 0x13e4264820e9043 0x1f02107ca7d09e6 0x201453e820f096a 0x287a107c63f0f8a) (w 0x80c4ff87c180ee 0x28145c4894104a2 0x6cc41381df1552 0x1f5441147c58f5e))) (q (q (w 0x240440d885b0f8a 0x24443fb47c58c16 0x20443a387c5100a 0x1a2c4cd89d08f8b) (w 0x2a823eac7af097e 0x1a743fb890f0362 0x209c31b8341067e 0x1ebc15f897f0fc6)) (q (w 0x2cfc13289869053 0x208c442881b0366 0x209c0ef81dd03b2 0x1ebc15f897f0fc6) (w 0x17ec495848083b3 0x12ac41484b911e6 0x2cfc40d890f0356 0xafc3d787f701fa)))) (q (q (q (w 0x18543ea880503b2 0x20120ecc6170c26 0x2cfc40d89ed047a 0x7643fb80fd057e) (w 0x1f1440887470f5e 0x7663dd858b041e 0xc9c49987c90e4d 0x184e09083090f9a)) (q (w 0xcf430980fd0fed 0x26aa309c4bf0c6e 0x12041ca81330cde 0x1d944b884b91512) (w 0x6ac20087270322 0x18743fb85eb1212 0xc2430988050c16 0x83c40881d90ad6))) (q (q (w 0x7663dd858b0e8e 0x77c59e8aa10d39 0x180c47985010ffe 0xca40d58b250362) (w 0x15943e6890912fe 0x1e8c40084ab01fa 0x3ac11e82bf0d5a 0x1a2c0ef87f0841f)) (q (w 0x1fac25f81211616 0x1ab42b2820f0f42 0x1f02107c7bb03b2 0x15c412589ff1282) (w 0x2aa45c48a050406 0x2432125c1df0366 0x2322200c5ed0bce 0x1d741938401067a))))) (q (q (q (q (w 0x1fbc3c384ab0c5a 0x148a309c1df0496 0xd342e985db050e 0x186454e86128a47) (w 0x174e30585650c7a 0x174c3f88b751029 0x18642f48869153a 0x1ab430585650c7a)) (q (w 0x100447785228ba7 0x12ac3a78b21064e 0x21a42e9876b0f42 0x83c30586190bd2) (w 0x1eec2b286ad14f6 0x1dc2107c1d90c7a 0xd3434783450b26 0x23d41bb84688a47))) (q (q (w 0x1a74091801f01fe 0x2cf423a833f12fe 0x1cec25f844f0c6e 0x264c2f8860b0e82) (w 0x3ac31e82d1153a 0x1cfc15f87310e86 0x162c10786ad0f76 0x162c107873903b2)) (q (w 0x184e3058b768ba7 0x260c07f833f00f1 0x6cc0ef878d0c6e 0x233457189728c2b) (w 0x12fc48986150e82 0x25fc2f48743089e 0x185639882bf0c32 0x1cec43487d10e81)))) (q (q (q (w 0x18642f487310c2a 0x1ab42b2863d0c26 0x162c10785d30e72 0x1bda107c1d90f76) (w 0x124c28188c10826 0x1caa209c44509f2 0x24dc2c88b2314fe 0x1cfc30189010be2)) (q (w 0x124c2b282d10826 0x18f43f0844509f2 0x1d5a209c73d10a6 0x20d458685d394fe) (w 0x111427c84930972 0x12d409087e10c7a 0x184e31e844509f2 0x18f430ac44512c1))) (q (q (w 0x272453f87588c2f 0x13e424986130c2e 0x184e3f0863d088a 0x23042db83f501e9) (w 0x184c53e85591042 0x11143f084f90926 0x202a07ac5650c7a 0x20242f4824b10d2)) (q (w 0x18f43058a9d0c32 0x1e92125c7a50aca 0x2cfa2acc12116fa 0x264c3f6880901fa) (w 0x92c3fd85591016 0x3d43d282bf0c7a 0x76410784130d5a 0x1e8207ac58b0f76)))))) (q (q (q (q (q (w 0x7663d287a3047a 0x80a107c9490df5 0x47436588730282 0x23245be833f0232) (w 0x209c3d7824b83be 0x1bf2209c8230fc6 0x1024061455995de 0x25240cb83ff0c66)) (q (w 0x114425784ab16ae 0x8c014822d08d6 0xc000802f1242 0x1a0c35385b1053a) (w 0x1a7435086990d12 0x3f4484883b0652 0x8b615f8b3d1732 0x2bca24fc4cb093d))) (q (q (w 0x16de5cc8637079e 0x28d4309c4530bc5 0x8b40dc832909fa 0x2cf43fb80fd1076) (w 0xafc3f188271732 0x9d2116c1f71046 0x9b42d381e50dc6 0x24844cf426d8682)) (q (w 0x8b6116841284eb 0xddc285815f1035 0x18a40d5857f08d6 0x18b20afc4ab10e6) (w 0x6cc43144138652 0x2e5c26b84788c2f 0x2e641a0833f0d46 0x29a4090863707b2)))) (q (q (q (w 0x133c26884cb100a 0x12e43f188270eca 0x9c1fd8b568c33 0x3f441d86d908ce) (w 0xc7423e844d0fee 0x1f8c413860d072a 0x143fb40278a42 0x9c353c8050cdf)) (q (w 0x1eba013c5210c32 0x57c48483290d96 0x4743fb80fd1642 0x57e3f188270232) (w 0x1da434581431009 0xb441ae830f0aae 0xbe40eb8765027a 0xafc0af82f7067a))) (q (q (w 0x1b4c55889d28287 0x1294256865103fe 0x3cc07c8aa50376 0x1f34461862d0c56) (w 0x1a240a183271076 0x9ac19f86a10d3a 0x2e640af82f905ee 0x8b401388110c86)) (q (w 0xafc07a87e3104e 0x50e59087f6804f 0xbe20afc3e30df1 0x1a8439686510f86) (w 0x1e3438a80f701fe 0xdfa0ffc2bf0366 0x6c435e846b07c2 0x2624101828f05aa))))) (q (q (q (q (w 0x1bf43a5882303be 0x22c403680830e4e 0x7fc2558a7502a6 0x209c3f183290656) (w 0x208a116c005100a 0xbe40eb81df10ba 0x14402822d022e 0xcac0ff881b057e)) (q (w 0x1d1c41387e30652 0x50e0a187f7004e 0x1ebc18389b302b1 0x50e01387470286) (w 0xbc28580470af1 0x11ac37e845307c6 0x4344398b390c52 0x43625580f1020e))) (q (q (w 0x11ac017850b0df1 0x50a0ffc8730c52 0x9c3a387f7021a 0xe5451186fc8287) (w 0x9ac45f422d8e96 0x9ae15f884905f2 0x29d40a980830df9 0x54c53a87be861f)) (q (w 0x1ebc0ef883f022e 0x208c1c38067060e 0x132425984f1074e 0x1d92033c397072a) (w 0x19c32e86d9099e 0x19e35388110082 0x1440281a90ec9 0x1fdc408874700ce)))) (q (q (q (w 0x1bf2013c0270286 0x19e54689bd15aa 0x1d920a1ca950df9 0xd41d845799382) (w 0x2cb421982e90cbe 0x10432e8a691512 0x12cc49346198dfa 0xcdc3cb86d90c32)) (q (w 0x20143b28579099e 0x15e601380db0cde 0x15e43538aef0ec9 0x2b6412087b68af3) (w 0x19a120c271038a 0x190c177406785fe 0x36c19b87af0082 0x186607a8579004e))) (q (q (w 0x73c2ff888d0df9 0x181c14282e105ca 0x134c0648016850b 0x23a4435872709aa) (w 0x270414280f10f2e 0x11b419b86190306 0x36c35380670e8e 0xa162bc8811004e)) (q (w 0x1e4c0f7804514d1 0x208c0ef82f9022e 0x17fc4948b9d14da 0xba42fa82bd0bfa) (w 0x1163038383039e 0x324393819112e1 0x12e426a84d3002e 0x11437e461990d6)))))))) (q (q (q (q (q (q (q (w 0xcdc4e086190f2e 0xa1417e87af0306 0x9c06d80670e8e 0x1a9c23685791022) (w 0x283c52240278fee 0x9e0138764808b 0x19e0c5841b030d 0xda11bc2c3046d)) (q (w 0x13e2142c54f072a 0x2cd2161c4f70926 0x1144334441b8a9e 0x6cc233846b07c2) (w 0x18a431688f904a2 0x18ac12782dc8927 0xce44bc424f8656 0x4422bcc2a51082))) (q (q (w 0x12b415d41cb8396 0x186631e85b48577 0x1c842da841d11cd 0x165410c45b58462) (w 0x194600287fa8b2b 0x1e42337cb451151 0x22a42f48553072a 0x60e0c180da8d4f)) (q (w 0x1e421bec3e106f9 0x217a356c553082a 0x111421546d38bf6 0xb0c37b84f88857) (w 0x1bde08989ac8587 0x1c8237cc63f1135 0xa0c02d83b70b92 0xdce280893b06e6)))) (q (q (q (w 0x276a2e4c605173d 0x18f42a644bb8976 0x1bee184838e8a9b 0x1cfc3018859071d) (w 0xe3e0fb860f0b02 0xe3e1c789fb0e71 0x1c560fb860f10b1 0x1824300c6030c01)) (q (w 0x1c9e19188d28e43 0x1c840eac09703a9 0x1ce42aa8abf0fda 0xa8457286f48e43) (w 0xb9c43e883303da 0x1c84302810f066e 0x7b639c87150aaa 0x752173c38f01e9))) (q (q (w 0xb9c18485c912da 0x1cec55f87fa83ab 0xb9c00281ec85cf 0x220eac55503aa) (w 0xafc17b82f500a2 0x2c4429c849a8013 0x25b435341ed882a 0x7dc307885912de)) (q (w 0x7b43a641d583aa 0x754185866e85cf 0x19ac3dc8ab6871f 0x25bc3ad87b312ca) (w 0x82c24dc73d0616 0x2c8c24f872a8417 0x17ac2f382c30876 0x154c5718a710726))))) (q (q (q (q (w 0x18fc50085e90c12 0x126c105830b03aa 0x2acc20a83728417 0x264c2a485010c12) (w 0xbdc3cd82fa8587 0x1814182437381d6 0xcac24b430581b6 0x125e16b841581d6)) (q (w 0x278a24dc78312cd 0x2d743ac4539825e 0x172624d87ee8aab 0x1724466849b0ff9) (w 0x1e4413e8287070e 0x22a45a685e90d5a 0xe3c10580f50aa6 0xa1e185896d12de))) (q (q (w 0xe3e07b80ff0829 0x154c43485e911ad 0x221448a873e882b 0xa1c25580f503aa) (w 0x2d4c39d449b8416 0x126e143820b0936 0x282439f81991545 0x666105828701ea)) (q (w 0x45c15f838f05f1 0x17ec24180db12ce 0x21a41ca83010e7e 0x66439d866f110a) (w 0x1cc43a186090936 0x1ce414380f503aa 0x14dc4554199850e 0x82e445898c83ab)))) (q (q (q (w 0x21a2087c10f01b5 0xc9c59042878da6 0xda241c4ab1332 0x4843ac449b906e) (w 0xe6444583b48a6f 0x18242a9891e8733 0x2e422e4c0db0c0a 0x1c0c25986a7802e)) (q (w 0x6c35346ad896a 0x2c14032847e8d4f 0x1b4e20382ce80cb 0x7562a4850103a9) (w 0x21c22a4c4af1229 0x1c0e347835912ea 0x18a238ac58714b5 0xff2390c3730b12))) (q (q (w 0x2845b847658b42 0x1da607586e71482 0x7423b8c4c109c9 0xe040ea83eb0c9a) (w 0xb0c11885950432 0x154c2e482d10df6 0x180c2a685010c06 0x113c2a48ade83ab)) (q (w 0x8664b3832b01d6 0x29c2161c20b14e1 0xa0c30c889b15c6 0xb342a986090a82) (w 0xb34190840f07d7 0x232a166c55303aa 0x1fec3f68121089e 0x13fe0cc860909fe)))))) (q (q (q (q (q (w 0x15263fd89190fd9 0x6cc32385dd0a1d 0xc240f6454d8b02 0x3d42dc854d03b2) (w 0xe4c168823d0fde 0xe542a4855309fe 0x6642e481d5070e 0x12ac48a80f483b3)) (q (w 0x13fe3f587fd03db 0xe1c1ca854903b2 0xb360ea8199059a 0x246a27fc4ff0ff5) (w 0x20243f682190986 0x172407a868b101a 0x75427f85530332 0x2ccc269875a8433))) (q (q (w 0x2c34269875689ff 0x153625584e48a93 0x108420684ff0a92 0xe5423e83210972) (w 0x7542a986090432 0x2d32166c2cd0bf6 0xc242dc85e905ce 0xb4430480f50df6)) (q (w 0xf140ea85530b92 0x7641f541d5859a 0x75416683c50ff6 0x7541ca83ea83ab) (w 0x1bea0eac2cd078a 0x5fa0eac1d50bd2 0xdc019803107d2 0x16426c8133078e)))) (q (q (q (w 0x19bc55c806506a6 0x8641ca8415050e 0x182407a85b90082 0xb341e483c50aa6) (w 0x3f439b403183aa 0xce3f587fd0f46 0xc9c588890706bd 0x484227883b1196)) (q (w 0x19621d86a680b3 0x1d5c356849f09f2 0x6642e4803300b2 0x3d42dc89931042) (w 0x29c41c985eb0bce 0x17a430486f915c6 0x154c018863f1402 0xafc24b82f88063))) (q (q (w 0x16631e8b5c8067 0x1a720ccc2b306c5 0x3ac4bf87cd154a 0x2a2c37e41d5857e) (w 0x1d7426787fc83b3 0x8c42cb8aaa8433 0xc8440c862504fa 0x16e407a4231888a)) (q (w 0x1174099848084fb 0xb360d588f2850f 0x1f5a169c2d308bd 0x145c4ee838114f6) (w 0x180c2b581c7105a 0x2652173c96b0be2 0x2d443f64393915a 0x1c0a1e4c97d0fd6))))) (q (q (q (q (w 0x18b447983270386 0x12ac45b89110eb2 0x141c9873a87d3 0x27b4301856b07d2) (w 0x20e42fa85f10bde 0xf24328830912d6 0xc41848a7b13da 0xb9a1c9c0db10a6)) (q (w 0x1872173c3930606 0x1fec25c860b1512 0xe1c50480051272 0xc242b5885313d6) (w 0x2824405430381ea 0x3d442980310606 0x245425684168607 0xf2627e83939716))) (q (q (w 0x214c3f687f30f8e 0x2d441f4c0310fe2 0xc4181897d0fda 0xc2453d80f510a6) (w 0xc9c1d0844a8607 0x2c841ec803f0076 0x23c35f886d0772 0xe4409986f3003e)) (q (w 0x2a242408acf0eba 0x21145c584b9067a 0x205c53d88b71272 0x1ff4305861d0bd6) (w 0x20240188815169e 0x15ac18480f510a6 0x2ce4235837708a2 0x2d3c3fe8697077e)))) (q (q (q (w 0x20243f788150956 0x214c018813d0606 0x1d7201fc0f505ce 0xc0e18480971606) (w 0x1ff45a980f110ad 0xf22181c73f0606 0x7b418143a18b36 0x254a0f6c03f05ce)) (q (w 0x25c2b5822103ae 0xc0c0d58a428607 0x202c404873d0b02 0x2d3c1f443038062) (w 0x7b43f8897d0fde 0xc2453d803f0606 0x214c01882e701ea 0x7b6097874e807f))) (q (q (w 0x252a173c30101b5 0xcf44224301866e 0xefe09781548607 0xc9c19b883b01b5) (w 0xf260b08066866f 0x7960f281e716dd 0x1d3a1f4c0050f41 0x2e04320844512be)) (q (w 0xfac4d787a487d7 0x2840378b9a882b 0x105459483c31442 0x16e43d5879d09d6) (w 0x2861f587a513b2 0x16bc49781690485 0x2bc20f8a2f11ce 0x1dac0c887130572))))))) (q (q (q (w 0xe4421a83eb0f4a 0xe4429c874e82d3 0x14e220ac0050f46 0x10543d0441f8722) (w 0x1e7437688b8882b 0x2d4425f83cf0f56 0x48425d445f87f2 0x2843d0445f88be)) (q (w 0x117c3d184d502d2 0x1cc43a785b907f6 0x2861f587a5082a 0xfac3d284ab0f41) (w 0x153c20840a18142 0x124406a8b3882d3 0x1a8443d867908a2 0x2c841e789c504a2))) (q (q (w 0x1eac3ce84ab0c52 0x169c2d283eb0f4a 0x178c18a894881ab 0x291c4cf4411930a) (w 0x36c1ac8865144a 0x19a418883291082 0x1eac3ce8a5d1292 0x12f42d285b90ed6)) (w 0x18a45908251064e 0x3118956 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,144296340689158281091032394228289358675972),(4,3173222820734786797589),(6,117658348609669),(8,119860593524869),(9,74357498236005667501834387),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,99516071157846),(19,1966192),(24,2040039),(25,32038489759326863750217732),(27,127557309087877),(28,8117486230121823289488),(30,108313439240333),(31,2039977),(32,1966243),(34,262473817284528615862038634516),(38,2089330851418605121782333638516740),(39,14647097636781151133702),(42,3763559177233161723908),(44,1121528810715758751),(46,127557309071495),(48,32040113311524172215820309),(50,1080987620258488526),(51,932349587141902486),(52,74357719601440902302081201),(53,7305658338148367868039),(57,1040445876421034153),(60,17614360175953655691944139750933315588),(68,548917),(72,828755250437587089),(73,8191322731717636309137),(76,490926998093725742),(80,132505044058152),(83,1216014784571498502),(86,549702808208335078671655321745),(88,6862963503626974257287),(90,72845418439608621499465887),(95,4094124054),(96,58280425259060),(98,67103094443791743204901012),(100,112710613344391),(106,72843979237746363981275176),(107,815244452159545492),(108,6510207008),(109,1474612),(110,80273342496881),(111,6510207038),(112,1117016417478754424),(113,103364227653772),(114,15034196175),(116,56630687875097),(117,67),(118,936857587298803845),(122,2039920),(128,9076798001586788524070),(130,9150598493085333971064),(134,8855126288043698987061),(135,10268876852),(136,846776246755074181),(141,9150233644883486449689),(143,490943490231140372),(145,1787976885251268612),(146,47832111587335),(147,10256777048638680662034),(155,7933050298088102748294),(156,53331481591825),(157,7896021713497137275014),(161,8855265901834593779844),(162,16107003984),(167,1085494518890553540),(175,4132561619850535206916),(180,1085498367583903910),(182,75565944255605904046964895),(183,995397782834733202),(184,10939588632),(188,37936372719621),(193,8412152194057900466201),(196,67103315804720627518144646),(198,999903583431549070),(202,56826302698418751839395995),(204,1153024871049273489),(205,981897982156013608),(206,218259904036963),(207,224307217989731),(208,213861857525859),(212,1013428126947205273),(220,454892702778163205),(221,10773348923201055662084),(222,34156065532738399629713461),(229,846776247359053957),(232,810742502202318980),(233,1026915284316102788),(234,32038748090314436808876057),(236,8855265901834727899268),(240,123709958094993),(242,2150190459327278751536607739977749),(244,10847144907794660253702),(246,968366289130283048),(247,9076847541189870796937),(248,95668787273862),(249,126455515512999),(250,126455515504774),(252,508966138433806377),(254,463924093771915289),(255,33853317532966932774748180),(260,1153022667260747877),(261,9076843046387410665607),(262,1112492474403037317),(263,2271904725501417417617634327117868),(265,7248535643),(266,56629010014249),(268,1026944425064693846),(269,828755250436866101),(273,50581763162158),(275,16108069005),(276,88255274414892394825711620),(277,508950742452011053),(278,72544072541028086543753348),(279,1806001728584532012),(280,77380144830941367874887884),(283,53881908666387),(285,77380144817427816723620009),(286,53332153114649),(287,15504023715),(288,72542485967893917231947924),(289,102266259734690),(291,508967238280519717),(293,3911173650675484925977),(295,3557138452),(297,1941725),(302,122060220211335),(303,130306893258900),(304,15906668685),(306,3959857188),(307,55528894357545),(308,3910984495093021786156),(309,2150190453584585937943940529537028),(310,6912622639),(312,846776246755074196),(314,14647012061239996260375),(316,105015844151461),(317,532371647400008772198817988742),(318,2040049),(319,508960089911697440),(322,1085494518219407493),(323,1108007568553533587),(324,131401304367238),(325,59380405968901),(327,14610298719827592028177),(335,7583809583),(337,66497893677735027359711368),(339,8892267488468435869832),(343,102266460979345),(349,33551491960485439341019180),(352,32989308690452),(353,74357498236005668173168808),(358,9003056068993059880997),(359,262472306053458114634320543810),(361,29622114057800030328627237),(368,846777897163456660),(371,16711622708),(373,101167217877125),(375,9445579743635648561311),(376,828755250840281223),(384,137451504312479),(385,12818718823),(386,1153058410314539060),(391,1080948033275986066),(392,40046847446826689180455996574923325480),(395,770107),(396,262474118076930293647676858374),(398,127008694296791),(399,9445579743636453810324),(400,1044960471835836614),(401,7583735853),(402,999919526551478422),(407,125906632122420),(408,7584186415),(410,8264952076524132671509),(411,12684271641),(412,12685000866),(419,12819210398),(421,56631425908743),(424,56631627194409),(426,6778798125),(427,1787985133870661682),(429,16712081561),(432,56630687973383),(434,80273342496835),(435,1121528813467279513),(436,32040297760945562395926534),(438,596757527018943582816919822472),(439,887298196832829572),(440,896305396087570564),(441,3910988990995329368068),(442,124804368744580),(444,67102319793140534766461063),(446,178126521409540),(447,1459221259950268420),(450,125358017388676),(452,49267047950581860596768774),(453,18777495598733312247626340558914928686),(454,1468220762757849094),(455,32039670441028920833007637),(457,2292184664061616245550819444441154),(460,9076843046387410567303),(461,1085494519158989007),(462,120958896783493),(463,1035945575865442438),(464,34156065577783194077020226),(468,18777576767992760172867338799596191776),(470,3763527633344072458260),(477,125906229543065),(479,968375085625974932),(480,1099010815733571789),(481,15053020595190753755202),(483,923326993851793540),(484,932349587141869715),(485,6308945939),(486,932334193106534532),(487,6510329933),(488,9445818463006959730857),(489,986377388634980484),(490,52232909922372),(491,119860593524899),(493,124801348304932),(494,7584202829),(496,630853),(499,1076480171736342663),(500,11275001896),(501,132506252017704),(502,828761847507370120),(508,6510272559),(510,34156176199688194714189870),(511,663631),(512,77380292445404361280209055),(517,6308880399),(520,2251602511275431582737509344845868),(521,6174498869),(523,18777576767992760172867338799126511682),(525,132506654629974),(527,118211392823449),(531,1044962112981942297),(532,508967237811183693),(533,9445818460807936663688),(535,22542538678277),(536,6107603012),(540,1153054010859249871),(544,1153054010859307213),(545,1085480221950484616),(554,51683154124825),(555,3099161103420054618116),(556,14351972260597132320786),(567,495452590235639891),(568,3800466180030907752470),(569,999903581552402574),(573,113260906021007),(575,122060220711062),(577,6789217026189516513348),(578,123709488226454),(584,51683154108442),(585,2271892346705745737046430776107028),(586,1121499673456222355),(588,74357203016031898994720918),(589,1044958823239434373),(591,1126023616599310495),(600,18777495613591615254969882012170010670),(603,132501822644359),(605,53332421566486),(619,647239),(643,25389877416324768745963524),(644,3726688205987186515988),(648,62129185521700),(649,486444289657118765),(652,1062977070777794724),(655,1153024871183614117),(657,5192893615759947253174726678560927),(663,6174531636),(666,1013430876867526815),(667,117658347577367),(670,14831984741),(671,1044962113451778087),(673,828749752879448211),(675,1085494519158710445),(678,53332622876752),(682,9445818450909580247126),(684,8855450583504914628740),(695,15089616805076205092868),(699,8412728730136951906404),(700,8892321532763677384852),(701,6778486829),(702,6577340469),(705,279807395833728110513388732462),(709,16711360624),(711,277331515939669825596911108140),(715,130307430383788),(718,1648379043114631246),(719,62129319518230),(724,981899629007347752),(728,88255274563517779733061636),(729,1080995317578129614),(730,1080995314021015697),(731,32040113311525821013835829),(735,33249371154512781247004716),(739,1026941673467609241),(742,30831298118325841028333574),(745,140752589545556),(747,1071984270166966487),(748,9445818464106471358633),(768,1121531562514784409),(777,53881774424083),(778,140753663434957),(779,32040260759357277675397142),(783,140754200363192),(784,140754200363161),(786,131407076188334),(791,50581092057133),(802,1751936540138848260),(803,47834259308569),(804,1769950938648330244),(805,1787965337157812228),(807,1751958533056086060),(808,123159664394325),(809,1842008532686258180),(810,118203875909655),(811,144128933447737351),(813,26391030702085),(814,981902929958592674),(815,108312969494662),(816,126455515504777),(817,3318031),(818,28412966872742469168177156),(819,3252501),(820,2271899778577775274351287710793772),(821,1008890439170834528),(824,2150148369366570327995353840058392),(825,783720904035393691),(828,3318043),(829,3763487110841554223108),(831,4169441597749901934645),(833,3318049),(834,3350817),(836,3252517),(837,1044962113653235737),(838,418881500093194260),(839,105014904504479),(840,3186983),(842,3252519),(844,1769972931565568044),(845,1085494519159070935),(846,1783483730447679532),(847,14499618272979467206722),(848,1819512527466643500),(849,1842030525603495980),(851,131956026753228),(852,1103486374928408735),(854,131956496638158),(855,46732801286149),(859,103366441558065),(860,184661330094096391),(862,3252549),(863,32040223973969267557703684),(864,6530877072654057218190),(865,1153022671489089695),(867,999919526551478414),(868,3318087),(869,262463237744585285533027155974),(870,14794766178158820032578),(871,14942340130748496445506),(872,14610298737421724516418),(873,274854728797776962301364633666),(874,14647120165776485146642),(875,14757800630218742456338),(876,15101313229),(877,14462679743887972073488),(878,10847144909993683369990),(879,9445818460806795624557),(880,120958427021465),(881,6912614447),(882,6778691661),(883,22542136057863),(884,6376087612),(887,80273342496875),(888,756685010740740136),(889,1026900988382969956),(890,80273342496852),(891,99515802632276),(894,131951194325124),(896,963850593599782998),(899,1035908187637710950),(900,684627416702812184),(901,1008886589873487968),(902,6493970066010503446663),(903,92919806763141),(904,4169455102501000355844),(906,122407908691092502307659842),(907,132506252460252),(912,34156065528222153940582404),(913,14905478179344817471538),(914,3726656680787848798233),(915,2292179712300979385088915261530158),(918,262463237744544753136515039236),(919,72845676635438720129245209),(921,463918592925310998),(922,84122707066889),(930,74962182511230070920511590),(933,127008022667411),(934,74357793388417197140459718),(936,2211045120312826823437385816555564),(937,34156065537244748707282988),(938,86871217586308),(945,30226540096645993136242764),(946,34156250072239479542202414),(948,15091224628078475214873),(950,5704917069),(951,508962287793905705),(952,53332488618063),(953,73752924623181820881182740),(954,7583948848),(955,1085494518890045575),(956,61028734124057),(958,9445561684702353858601),(960,7895967656007152246870),(962,1116968032187777040),(964,1108003719121903763),(966,55528894308372),(967,123314344747336099095494722),(969,1108005919286091926),(970,463926291520200745),(971,131953543258246),(972,1116994974048518160),(975,2150098844208105591415721020260358),(982,14610298739071461736514),(984,981897982156251301),(985,101165741318279),(986,1117012568181407864),(988,8855265905133464248452),(990,1548340),(998,4026966036),(1000,56631627259945),(1001,123709957996749),(1004,508929300297359377),(1005,74961333834901890245099640),(1006,62129320009764),(1007,1108005919286091923),(1010,73752887558569537844977832),(1012,1116972980930379896),(1018,8892344054611380027551),(1025,132506520756388),(1031,73753330478608783041462468),(1036,77380144857964065150599372),(1048,382835107532316694),(1050,51682885672982),(1053,46733271146521),(1054,134152566751385),(1056,132503634845858),(1057,901179),(1058,7584145470),(1059,51682885484569),(1060,4161183766),(1061,126455716831366),(1062,846776246419480716),(1063,84122774044756),(1064,1031448024155627655),(1066,92919001432200),(1068,101712878960664),(1070,127008962699430),(1071,127008023134358),(1075,1153022670549541009),(1077,122060220391559),(1078,70126183868677649702387846),(1079,25994340200031293565616132),(1080,102266461036706),(1081,3557064724),(1082,140753663434972),(1083,101715093651496),(1084,62129319837744),(1085,262470492037476332793191841836),(1086,1098981675520925843),(1087,1121499673456427156),(1088,968383332164452484),(1089,262471398990104467996261335084),(1091,6936804530814794875039),(1092,127557107761288),(1094,1108003719927292039),(1095,62129655570512),(1096,62129320009808),(1097,1121528813736173752),(1098,262473513614020486333089488900),(1099,1108009218089869462),(1100,6577340475),(1102,382843355748802585),(1103,140754199847065),(1104,12147957896),(1105,8892402627797768077488),(1106,77380144857964065150599365),(1107,495452589363093543),(1110,84122774044758),(1111,9076798001587258450003),(1112,84122707067025),(1113,101165338525829),(1114,74357940935341591244529842),(1116,2271904730338006202848682145497134),(1117,66498447197157975984832644),(1118,382819713698390024),(1121,4026966052),(1122,8191129076934062063766),(1123,238718270792957957),(1124,4161183782),(1127,454892702644117542),(1128,846767449990922373),(1130,54431530385428),(1132,3557081110),(1135,140750240481341),(1136,8412201745201760739369),(1137,436871705521209361),(1138,53332152991769),(1140,436871705521192977),(1143,1941596),(1144,508960090515308561),(1145,9003056068993060470876),(1147,999903583431549078),(1148,414377898519330836),(1149,81919790981188),(1150,9445579739237803376799),(1151,117658348167263),(1152,140754200477925),(1153,8523395679379462021252),(1154,846777892599603249),(1156,46732801245209),(1157,414377898519330841),(1159,382835108740366361),(1162,7584129116),(1163,47833453936662),(1165,51682885672985),(1168,29139205824517),(1169,454892702174330888),(1170,828746454143238279),(1171,990912327162519700),(1172,1044961022799421573),(1174,1116994423688986677),(1176,9445818464106941358256),(1177,855787295642820753),(1178,1153022671823994896),(1180,7584145502),(1182,990895283725566097),(1183,7382720599),(1184,4094124070),(1185,8523395679379461947524),(1186,32039670540121858879045636),(1187,1116994422614433833),(1190,2150150837085292667578302660231172),(1191,60480052314153),(1192,8892375578158698905764),(1193,62129320009766),(1195,7584145475),(1196,62129655570480),(1197,17614360195764928003663795611616092181),(1198,9003096605238333579428),(1199,1153045214095081631),(1200,140752589553869),(1201,140752589643991),(1202,12349284485),(1203,7584129084),(1204,101165338640517),(1208,53332622876704),(1211,846777897163235461),(1213,125355601207437),(1214,131956831281236),(1215,29140413947945),(1216,1022420481855627428),(1217,5838782483),(1218,5704925261),(1220,56628070391816),(1221,73753035317191150639693957),(1223,56631627399206),(1224,1080943081043664937),(1227,9076883578784258318534),(1230,2150190453584585897409895756611588),(1231,1787965337627713540),(1232,103366442483775),(1233,62129320009769),(1234,7248502869),(1235,6510305342),(1236,123314603042287727034376258),(1239,53332018831392),(1240,8043708269821393158276),(1242,10847144907794660253719),(1243,114361021636741),(1244,2150158270771006118243477641109550),(1245,7584178224),(1246,968375087102369939),(1247,7932901679850289528979),(1248,118209647992979),(1249,279250666902462485),(1251,1564766),(1252,981902380337037398),(1254,1957982),(1255,1153054008510218385),(1256,51682885287961),(1258,4160954387),(1259,53332421550148),(1260,53332421550112),(1262,1112492474403037348),(1263,56631627472937),(1264,1026918033095172228),(1265,968387732626989206),(1266,56631426072617),(1268,9150589481488032718968),(1269,62129320009798),(1270,136904567349432),(1271,122060219670551),(1272,2292187138127531165985949140172804),(1274,932341889620869256),(1275,7584178256),(1276,12148088985),(1277,7248552021),(1278,6107619350),(1279,3557154857),(1281,53332018855968),(1283,125351909556284),(1284,62129185759317),(1285,1819512527802187820),(1286,1044962121573073032),(1288,74961075454362627395952760),(1289,9150553421901131186296),(1290,1117018059967438940),(1291,401455),(1292,8597223167181031047312),(1293,6308634671),(1294,61029271093286),(1295,33853833920188962826453008),(1299,127008492937426),(1300,950348592085876873),(1301,1085494518219407496),(1302,1117025213370474616),(1303,62870636630566821218623528),(1305,876636),(1306,17614360195764927892965315670062546948),(1308,508963388580503577),(1309,53332421533776),(1310,1548396),(1311,14757823148216879308818),(1313,59380540940324),(1315,454914145603756037),(1316,81919992356949),(1317,55531578957860),(1318,876638),(1319,123160269267102),(1320,132505782591621),(1321,130857387729111),(1323,8892375587506359509128),(1324,73753330478608783041462405),(1325,14942340134597927993410),(1326,14610298741271156064322),(1327,9076883579334148350118),(1328,7181492262),(1329,1085491220154384592),(1331,134152768102563),(1333,986391683158671500),(1334,1108003719927685279),(1335,1044960471164190852),(1337,1085495066833854599),(1338,10268885125),(1339,9003096605238199337156),(1340,1026907584043212841),(1343,140752589545631),(1344,67102983763327300746215558),(1345,68010157743384189075587206),(1346,10133946418),(1347,62129789771824),(1348,134705074331846),(1349,101165338640531),(1350,101167217713285),(1351,6198822166328306073640),(1354,101165338624135),(1355,6510272574),(1356,8892375604550803300525),(1357,756688860038086696),(1359,8892375605099149762725),(1360,14647012059591131471876),(1362,8052379075887457743594241323638805),(1364,486445391383273513),(1365,9445818463007429894320),(1366,16175079646),(1367,52232909922324),(1368,262472003526792244406432153644),(1370,382851052867067929),(1373,136904298971356),(1374,101166412406917),(1376,1112493574183149727),(1378,1153054010859307228),(1379,123709823836367),(1380,1071984270166999255),(1382,508963389520125993),(1384,80273342496855),(1385,9187491959786168967269),(1386,118209849270407),(1387,463926289976598566),(1389,7933032305682778628231),(1390,74357129229057803179778183),(1392,454917444138770437),(1396,1108009217821393103),(1397,1117016417613045880),(1398,8191286718314182787207),(1399,123709487833223),(1400,8302039254093500825732),(1401,32039854985043497655459884),(1402,50583239565331),(1403,119861130412236),(1404,16175079644),(1405,262471096758649569837196713990),(1406,131407076245681),(1407,8302034752147771941026),(1408,1008928926910234782),(1409,968375085625974920),(1411,508967236401438737),(1412,1294423),(1413,51682885287958),(1414,119860593524820),(1415,815235655193903188),(1417,968375085223182468),(1419,125358017388693),(1420,1116976830227726456),(1421,123314344747336098625716290),(1424,6510256188),(1427,6174449709),(1429,596758434119235748101247860910),(1430,122060220711091),(1431,262472306053458114634186285122),(1433,1008926177124515936),(1435,508929300431577105),(1436,53332018872340),(1437,60480052051990),(1438,6912647215),(1439,454892702778335252),(1440,477416199211614252),(1443,14966202471),(1444,2292174759029886384026008091721794),(1445,4161183791),(1447,62129319977047),(1448,7382769751),(1449,53332153114644),(1451,32039965697034236815974453),(1452,9076798001593970114583),(1453,7584186447),(1454,1153054008107352223),(1455,436900847076106257),(1456,7748474768760792842387),(1457,47832916992025),(1458,15033172055),(1459,136904298709173),(1460,262463237744553761984097738756),(1461,3726656680787848798228),(1462,117657945415704),(1465,74357461301979076927676551),(1466,454910295165706265),(1467,14362542104),(1468,117659019157544),(1469,382835107062530056),(1470,56628405936150),(1471,140754200338616),(1472,14362673192),(1473,1085495067304034440),(1474,69217939977471082215030897),(1475,16175079643),(1477,6913007695),(1478,1153045214363517087),(1479,15089733912412425437188),(1481,8855365009064680710278),(1484,434221),(1488,2150173131189781296628164591108116),(1489,56631157645351),(1491,574474002033413920233933308063),(1492,8560320689428623818916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c0b28a850315 0x18c425c831107b2 0x2cac06287308623 0x5942ad80f1027e) (w 0xf840cd87a708d6 0x15fc05083d90dca 0xfac3d284ab0c52 0x2512062c1170e9e)) (q (w 0x4fe3348671148e 0xbdc09f80c5135d 0xd0c1a2884103ce 0x16e43b587ab0622) (w 0x1484236874f0142 0x178431884b90b4a 0x12ac31482510822 0x35425e85251642))) (q (q (w 0x2863ce83eb0f4a 0x944464894104d1 0x28425586291642 0x1eac2d380d50c62) (w 0x1ad2050c3eb0f4a 0x2d04196863714b6 0xbe408b885e818b 0x1e744a080c5057e)) (q (w 0x153c29d85fb0f56 0x5a40eb860d072a 0x18a42c686e51642 0x1e9c1f587a50956) (w 0x166405087a914a6 0x1acc485832c8143 0xf8433486cd0a16 0x1eac5a040d584a2)))) (q (q (q (w 0x35407e846a827f 0x21ac547818a81ab 0x354398812f14ea 0x944189833d027e) (w 0x18d425c84c1097a 0x12ac31486331642 0x16e43d5879d0142 0x2de41f587a50e9e)) (q (w 0x3561ff87708143 0x1d3a09fc0a10f41 0x229c59d431195de 0x166c49c80e908de) (w 0xd0425840e98242 0x18d442183dd098a 0x2b6a1a1c93f0c66 0xc7424d43458722))) (q (q (w 0x1774284890e8723 0x143a1f5c0fd0bbe 0x1712123c585048e 0x1d8a208c5a31436) (w 0x1e8420ac4ab07ba 0x14ac25e84c10bba 0x1ebc4f5859b1272 0x11461c387a9027e)) (q (w 0x114622883951701 0x117e4d4842d0add 0x278a237c1a90e9d 0x1dac3c9819b0cba) (w 0xb2e16580da892f 0x13fe2d18a170b89 0x36a284c1df0e65 0xcec06d42ff85fe))))) (q (q (q (q (w 0x6fe0df80da8677 0x36a292c83d01b5 0xbac06d42e385c6 0xb9617280da85d7) (w 0x36a174c2e901b5 0x213406d42e185c2 0x45616881148a73 0x36a089c11301b5)) (q (w 0x42406d410b8216 0xb7e16f80da8213 0x36a2a4c60501b5 0xbf406d45538c0e) (w 0x7160e280da85fb 0x36a164c2c901b5 0x71c06d43338666 0x7360e680da838f))) (q (q (w 0x7420e7c1cf01b5 0x228406d41d185a2 0x16564bb80da8adf 0x36a2d7c98101b5) (w 0x1f9406d45c99382 0x4ee09d80da8c0b 0x36a303c93501b5 0x21fc06d4609951a)) (q (w 0xc7e18f80da8c33 0x36a326cb0f01b5 0x27e406d466f8dc2 0x1ace4de80da8d2f) (w 0x36a35ac9dd01b5 0x171c06d420d841a 0xb4616883348b8f 0x36a19ac3bb01b5)))) (q (q (q (w 0x35c06d43bb94ce 0x1b8643e80da81af 0x36a376c92901b5 0x9c406d46f98fea) (w 0xfb61f680da84e3 0x36a37dc95101b5 0x1e5c06d47039532 0x1cde5c280da8e67)) (q (w 0x36a3b1cb6701b5 0x90406d41118222 0x8601080da8483 0x36a0e5c1cb01b5) (w 0x125406d46f78dee 0x151e2a380da892b 0x36a241c48301b5 0xc43f840db8602))) (q (q (w 0xdb41db43018ff2 0xdb6222864110ea 0x1c9a35cc11d0d71 0x16045ad89a50662) (w 0x193c2cd88428e4f 0x6ec2f186870342 0x259c13180ff08c2 0xce43e688c30c5a)) (q (w 0x98e5cc82bf064e 0x1dc63e588010379 0x1e0e1838abd1159 0x19c0c382f1016d) (w 0x24cc43882a102c6 0x1d42033c30706b2 0x18dc00480b7955e 0x20043ac8067067a)))))) (q (q (q (q (q (w 0x1e0c5cc813d0f96 0x161c3f586970efe 0x86c19487710c52 0x7dc34b830704c6) (w 0x19fc400877f0fd6 0x1a5c3f587cb1002 0x2014320855480cf 0x19e3bf830700ce)) (q (w 0x2abc3fe86e510f5 0x18dc11d826f080e 0xcf434788c90c6a 0x200432082b506be) (w 0x86e3f587cb0efe 0xa7c422811d0631 0x1b7211dc8491192 0x1bc05d80bd10f2))) (q (q (w 0x2ee0a38149032e 0xbc05ec1bd08d5 0x19f434a80bb133e 0x8ec1a0864f0d3a) (w 0x136c3ac821b100a 0x3f40fb87cb1002 0xcac1948327057e 0x19c39d89091076)) (q (w 0x292406b40bb8fd6 0x1dfc4008759059e 0x101c2f089850f96 0x136c31a863705ee) (w 0x35a0dec0bb0fd6 0xf41dc421b81e2 0xb8c0be84ed042e 0xb24354816306f2)))) (q (q (q (w 0x24cc39988710552 0x35c17784a106b2 0xd0419e8223066e 0x52403682fd0df2) (w 0x2ec0de87590436 0x19c39d87eb0efe 0x71c2d7851c837b 0x1ff42bf83770aa6)) (q (w 0x85e48a862908d6 0x8ee31a86d30c6d 0x1ffc01e806300e5 0x25640be818709da) (w 0x914124819506f2 0xbbc08b86271682 0x24cc25080d70e66 0x129c257823b067a))) (q (q (w 0x136c40087cb042e 0x86c37c8805066e 0x6f429b87eb0efe 0x2ec17e80670e76) (w 0x21c419787fd12ce 0x12bc11d833d06b2 0x201419b8217094e 0x6f429b86f90436)) (q (w 0x19c39d80bb05fa 0x1f2c3bf880109b6 0x1f640cb403d8fd6 0x4b439b40638ed2) (w 0x1cec08783ed0b8e 0x934103806d00c6 0xff41e186810c56 0x1dd457987ad0d9a))))) (q (q (q (q (w 0x1be41ac8805051a 0x1f2c3bf880109b6 0x129c250803d0f46 0xcfc1a0833d095e) (w 0x19e3f587bd0eb2 0x1a04315824d00c5 0x1eb436683fd0786 0xd0425784a715e6)) (q (w 0x249c3d84063867e 0x145428b838105be 0x1ff42a9854b0a02 0x253c2bf85810ffe) (w 0xfec2d084d716b6 0x12843e5880100c6 0x286403440638eb2 0x36c56085990bee))) (q (q (w 0x210415886330ffe 0xd7c25c82a50e5e 0x201432089cf158a 0x19c17f873b00c6) (w 0x1e8c3bf84db0f7a 0xcf43f584a1007a 0x128457c40638eb2 0x1f34230857c80cf)) (q (w 0x2d6c4a78627033e 0x19c40287270b42 0x2e6444186a309ae 0x20041a0833f00c6) (w 0x12bc01e87a30f96 0x129c257823b0fd6 0x1fac3e5880109b6 0x132c30a89c880c7)))) (q (q (q (w 0x19043ac8aad09a2 0x2d02039c80500d3 0x18b431482511002 0x12417c40bb80c6) (w 0x13e15f838f009e 0x13c235802506fd 0xdfc235404f8c5a 0x80a06bc1b105aa)) (q (w 0x5220c3c873071e 0x35c0c34195933e 0x1a7435d80bb009e 0x20041a0833f0c9e) (w 0x1e8c31682510f96 0x1cc2c38915007a 0x13e3f580630c52 0x2324194838f016d))) (q (q (w 0x9a205bc63704a2 0x27c205dc2511002 0x168432d80d3128a 0x2abc0bc871081a7) (w 0x25040ee80d308d6 0x2dc05d80bf062a 0x18dc14f85bd0b42 0x24542c3804f0c6a)) (q (w 0x18c316862900e6 0x1e8c3f587cb1002 0x6b416e403d807a 0x10ec5a384f6809f) (w 0xbe44ff8b6880c7 0xcfc3654073857e 0xb6c07c8a34816f 0x23244ff80b7067e))))))) (q (q (q (q (q (q (w 0x47408c81df057e 0x18fc48040bb85f2 0x1f2c40080ba81a7 0x25fc01887ff03be) (w 0xb9c15f83090f46 0x242425582cc8177 0x6f607c88c681af 0x6b4464833f00e5)) (q (w 0x18f42aa40738362 0x1ff2103c77f100a 0x826104821796fe 0x2d2210dc8431469) (w 0x9162c08b5b0426 0x84c1898a171371 0x18d43158b5b0b86 0x1ffa109c3dd0c66))) (q (q (w 0x201c31f80310412 0x5c00889b08413 0x196219806484c7 0xa7e164833305d1) (w 0x8b2152c5c90ab1 0x1f72116c39501da 0xad41e842cd836e 0x19044af42dd8c82)) (q (w 0x14a43f842df888a 0x2c2c34584790c66 0x12fc09087a10ad2 0x153c34542ef8fd6) (w 0x48458581df0fe2 0xbbe17787eb097e 0xbc6585853f08f1 0x2c3431182c902d9)))) (q (q (q (w 0x16ac420892d07b2 0x17442ed835d15e6 0x18b42bf832704a2 0x130c27a84a10c52) (w 0x190417884b9098a 0x1fcc2a78427067a 0x48409e87c70ef6 0x5b622287570c1e)) (q (w 0x5b409085090fe1 0xbbc3f687eb03ee 0xb741298ac482db 0x12e44e642538c82) (w 0x190415a82530bb2 0xbc2129c2ef0fda 0xbbe09084270c62 0x2d441a143158aae))) (q (q (w 0x292c1228474865f 0x9a41aa824d0bba 0x281c30b8915017e 0x168c090854b0fde) (w 0xcbc18a87a105de 0x3a43f887f30f8e 0x12ec1b488e4848b 0x77412284bf079e)) (q (w 0x16843bc83150f42 0x4843e387f3065e 0x3a63f580e90fe2 0x1fdc0b682530f41) (w 0x177c4f240e981d2 0xb7c3ab416d85ea 0x1ee43268154848b 0xbfc3ab86090f66))))) (q (q (q (q (w 0x94e2d98a52849b 0x7fe23583e103fd 0x77c0b643158956 0xe042c88a7682db) (w 0x20c09881528667 0x11ac1f18670866f 0xc2c39d434388ce 0xf43fd40bb8176)) (q (w 0x14921bfc4ab06f3 0x18fc2a483050bea 0xe3e3be87a2860b 0xd9c104c2091009) (w 0xc43ff8305071e 0x201c31f80bb0ffa 0x2ec4498208860b 0x201a104c807060a))) (q (q (w 0x159c31043058c02 0xe8440243678c7a 0x200418287fd06ce 0x1fec01887ff0f96) (w 0x201a182c8070412 0x41c3c04367913e 0x201c186885502aa 0x1e04387886c871f)) (q (w 0xe3c09488ad025a 0xd9c308830d0062 0x4a63ac8305100e 0x81e40380bb040d) (w 0x1a8431987150c51 0xcfc3f584ab12fe 0xafc2cd8215167a 0x8243fd87cb1002)))) (q (q (q (w 0x1ffc09487a3040e 0x1cda094c8070062 0x20041d087fd152a 0x1fec01887ff0f96) (w 0x201c10380bb0412 0x4a609487bd021e 0x562103c2cb05c9 0x22b40a84209821e)) (q (w 0x9c40e787010106 0x43c29287bd0596 0x2e8c02a41518aa6 0x3e425f89d111ca) (w 0x75c0ef874480ab 0xc1622a88b88597 0x2bb2186c1cd05d1 0x2843d74367826a))) (q (q (w 0x125a1c7c7a11272 0x44c0bf43d1825e 0x19416143ed8136 0x152c280831d0d36) (w 0x4a161c3950c1a 0x2ea422540138c1a 0x16a42078a51006a 0x109e1c18037076a)) (q (w 0x1bc41cc83e70415 0x152c2808013084e 0xb0c1ca8a530c1a 0xe3c3d48b810027) (w 0xf9e5d3874e8733 0x152c5c083950732 0xe3e1c787a90a02 0xe542a5850107cd)))))) (q (q (q (q (q (w 0x47c48540138026 0x3f4004411f81fa 0x1e9425c87168013 0x1bb21ccc7a10956) (w 0x1cc4378883b074a 0x17bc097813308fa 0x2e4c22d849f1506 0x2bbc36c85350336)) (q (w 0x100c295874f09f6 0x12e40f087a107f6 0x1ea43d7859b071e 0x84c31382cf0026) (w 0x1e941cc87af0b36 0x1eac25584af0916 0x1e84236838f0f3a 0x119a1ccc0130f52))) (q (q (w 0x4bc19241e583ca 0x14ac2ee81e50e62 0x122426384030a62 0x12e43ce853500ca) (w 0xcf42dc87a108da 0x1e943d586990dd6 0xd043508a5b0e9e 0x166c1ee88450626)) (q (w 0x18b4128879d0f56 0x4fc3d741e58c52 0xe3c1cc81e50627 0x1d3a009c0130f52) (w 0x4c5bc41e58a6a 0x78c13440138f42 0x78e08e80bf05f6 0x14646480511091)))) (q (q (q (w 0x22ba192c8fb05d1 0x10521c7c59b168e 0x2e2c20b84bd0bba 0x294c3d4859b1272) (w 0x39431485b30b0e 0x140c3ce87ab0f46 0x1ebc26d80130942 0x1e8400287a10142)) (q (w 0x18d42c48b408733 0x12843d586290c5a 0x1ea43d7859b0026 0x1e941f487a30586) (w 0x66a1d2c13f0732 0x1e9400984b50966 0x2e84319419b8732 0x1ebc314859b0b0e))) (q (q (w 0x12843ce87ab0142 0xe9407e82c30f52 0xfec00987310f42 0x1e8c1cc87a50336) (w 0xe0c07640a187d2 0x10cc242812b0de2 0x12d4259819b0cba 0xfa43d180a110a2)) (q (w 0x1dac00983990f4a 0x128448a83128027 0x792050c0130f4e 0x7b40a9846f074e) (w 0x28618880a11536 0x4c3d78a090f4d 0x3b63d080a10f4a 0xf4442f8a291111))))) (q (q (q (q (w 0x3b42a7874f025e 0x1dac30683950e96 0x1ebc2cd839281db 0x11b43ce87ab027e) (w 0x3b43d487a709fa 0x28605087a50026 0x1a7a076c0f105d1 0x196427485c1080e)) (q (w 0xa2c251807b08be 0x51c0a680450092 0x166c1d4404584fe 0x108c579407b89fa) (w 0x1e743d584e90c72 0x1e9c123827f13b2 0x16fa0cdc7a10026 0x66c260879d0f56))) (q (q (w 0x276400987a7048e 0x4fc3d787a104fe 0xbd44da82f68337 0xd5443d41ed858a) (w 0x11b403d863103da 0x1a4c2d180130f4e 0x1eac0cd85a10d3e 0x1e7409f87af04fe)) (q (w 0x1120f6c7a113b2 0x13a42dd850d08c6 0x66c0f688f109ce 0x4c3d3879d0f56) (w 0x1cc43d0813f0f5e 0x3ec550419b8142 0x23c427485bb008a 0x276406c86d10bbe)))) (q (q (q (w 0x16642a281d704fe 0x66c27d84510c1a 0x284398807b0f52 0x1e9c236813f0f5e) (w 0x1eac3ce87a10026 0x16642a281d7143a 0x1ec3d4860d08a2 0x1e74236813f0f5e)) (q (w 0x66c27d85df0f56 0x1163d080130f4e 0xa5c2108a2f0e25 0x160c2e185c1051a) (w 0x210c2e48af30682 0x36402286350e9e 0x276413f819b07d6 0x4c3d3879d0f56))) (q (q (w 0x1cc43d0813f0f5e 0x161414d40458142 0x1aac2e285c1142e 0x1e743d58a5b09c2) (w 0x4fc3d784290322 0x1cc402280130f4e 0x18a203dc6330142 0x11427180a18b76)) (q (w 0x153409f87af00f6 0x137c48a407b8f42 0x4c3d3804500f6 0x1e9a022c13f0f5e) (w 0x79203dc0130a7a 0x166c3d4831d00ca 0x1eac03d85810426 0x1ebc00987a70f3a)))))))) (q (q (q (q (q (q (q (w 0x4e02287a5027e 0x11aa022c2510a25 0x4c5bc407b8c4e 0x1401e40138f42) (w 0x66e1838012827f 0x24220f2c9ef0a61 0x71417041ed80e6 0xd045a5424785fa)) (q (w 0x14741d585168517 0xa6e0028738852f 0xd7c0c584cf0c85 0x47432242c382c2) (w 0x12c36e42f58232 0x1a4417a88d916f6 0x282a183c5b10d0e 0xc1a188c3411732))) (q (q (w 0x13045af4307857e 0x19c444c80c48627 0x1414010871b0626 0x3ac316862904a2) (w 0x1b941bf8801027a 0xbfc0a887fd0906 0x4a010c3790fd6 0xb7c3aa40c5844a)) (q (w 0x17f417241518dfa 0x71c00942258bd2 0x5c60b8878a838f 0xb9617f86b30ea9) (w 0x20c172810f077d 0x8601082ff011a 0xb9608787bd04e1 0x15ba0e5c33b0395)))) (q (q (q (w 0x35433840218042 0x73c08840d581d6 0xd7416482788223 0xbfc172833506c6) (w 0x426084820684f3 0x81e09581310fd1 0x84568812d1249 0xad4443412d85fe)) (q (w 0x68c17f81bf0482 0x2a5c3f6424184e2 0x27841ac833d000a 0x8409681090aa6) (w 0x42612082ff04e2 0xd7432186a91081 0x14126412d85fe 0x8409686051082))) (q (q (w 0x444347888705fe 0x90417f81090396 0x171a084c2710346 0x292096c17702de) (w 0xec4bd83f70332 0xc7c11a866f02ee 0x9c417f82790a3e 0xbfc12381428077)) (q (w 0x25ec096416f892a 0x4440a1412d84e2 0x1254164816f025a 0xec17f86430c32) (w 0x19bc25a80a48077 0x24437e80e701c6 0x6fc17f8a9502aa 0x82048c24704e2))))) (q (q (q (q (w 0x24401d40e79612 0x38c19a897a8077 0x55401a86fd0276 0xbfc01d856f152a) (w 0xd6138802108da 0xee54a85430df9 0x56201ac2ff006a 0xd617f80350b2a)) (q (w 0xcd44f0800d12d1 0x11b417f88410592 0xd62006c1a30042 0x1a5c17f800d138e) (w 0x4243ad88ff04e2 0x84236803506b6 0x3437c80e6801b 0xbfc13881a3006a))) (q (q (w 0x4a006c10f0f7a 0x25943dc40218102 0x2d4c3af80f102aa 0xc2c01885b9169e) (w 0x2b4c3ae40358b16 0x19ac01d40818616 0xc2c02c87b312ca 0x1d6c09e803102e2)) (q (w 0x2dfc0404035806a 0x162c01a863f0616 0x15dc3568aba8077 0x18fc5bf806314fe) (w 0xec1858ad30b72 0x76201ac58b006a 0x1d7c4b287b30f72 0xc42c585b9006a)))) (q (q (q (w 0x4ac54540358616 0xc2c4b28ad50dfa 0x16e430780350252 0x27b409440358b16) (w 0xc2c31f87ed169e 0xd430783010b16 0x4a01dc30b16fe 0x1fbc2c08aa9007e)) (q (w 0x34180858b0076 0x4a01ac0350c1e 0x44c174403b8442 0x13542698b32807f) (w 0x18e2c3888e80b3 0x206028802b08ad 0x1c02048c0310ffd 0xddc21840e3800a))) (q (q (w 0x584085817a81cf 0xdc40d482628213 0x4461e383d3079a 0x4b626484cd07ad) (w 0x18a409dc4a10e2d 0xe041b786fd025a 0x5663ca81828287 0x17942a981011569)) (q (w 0x156c1c08517025a 0xb141a5416f86ee 0xf0c02683890d46 0x2b5c4ef898f15c2) (w 0x5bc37986e509fa 0xd941ba86ef0862 0x1c1c0ef865f06ee 0xdbc23686fd0836)))))) (q (q (q (q (q (w 0x165a026c0130dea 0x1342bf83f10286 0x1bf420d81710466 0xb72026c36f08da) (w 0x13437e838507e2 0x17443128a88809b 0x1284314857f0a2e 0x156c096864109de)) (q (w 0x106c222804d0702 0x8e432f83750dfa 0x1c02026c46d06de 0x3d2026c04d15a2) (w 0x69437d414381ba 0xc9c0bf416f8026 0x15a40b7889d022a 0x1c1c09e81590026))) (q (q (w 0xddc37e841b02e2 0xfbc379836f0cbe 0x134385838507e6 0x3b208acad10dea) (w 0x12ac590846b064e 0x3f44ae817081db 0x18a4076846b0afe 0x5c2076c1a70956)) (q (w 0x154c23580fd047e 0x1bf437a84ab01da 0x134385865f06ee 0x4a026c36f022a) (w 0x106c02040ed8ad2 0x19622280648083 0x163a02cc4cf00b1 0x15cc45c41158ae2)))) (q (q (q (w 0x5be2b8866882b3 0x1820bbc5a30ec9 0x6c44a64061897e 0x69e075886e8333) (w 0x1d4a086c10d021d 0xaa4009410f86d6 0x76615580128397 0x4a110c2ad0025)) (q (w 0x6fc00941c18382 0x8ce1508012837f 0x4a11cc2b30025 0x1584009423f856a) (w 0x91e2b580128483 0x4a126c55d0025 0x154400942638ac6 0x9e62ab801284e3))) (q (q (w 0x4a150c3090025 0xadc00942a985fa 0x25604a80128557 0x4a04bc0970025) (w 0x21c009408b8116 0x1f603e8012810f 0x4a042c0850025 0x7ac00941c5838a)) (q (w 0x70e0e1801283d7 0x4a0e4c1c90025 0x844009408f811e 0x87610e80128423) (w 0x7ca009c21f0025 0x7dc0f841f383ee 0x74e0fb81d283e3 0x15b20e8c1f703a1))))) (q (q (q (q (w 0x4cc16141f783ee 0xab6002832e843f 0x7c2159c55b0df9 0x18342a0853b0506) (w 0xad6159837106ea 0xade31482510229 0xc5c2558b2104e6 0x1643198637079e)) (q (w 0xf3c15b40598972 0xb7c59984ab1642 0x18cc31b831704e6 0xf4c1e386fd01ba) (w 0x17940804273879a 0x15fc0b78515130a 0x2e2c25e862904a2 0x40628184ab1642))) (q (q (w 0x9ca15bc065075d 0xd940ef80590202 0x1c1c28180dd06ea 0xacc15b8b33056a) (w 0xf341e9804d06e2 0x1663aa86f5078e 0x3762a981c70a35 0xc9c384819b110d)) (q (w 0x6ac0e1862d1216 0x1462080c6fd047e 0x374255810111de 0xacc37a8375009a) (w 0x164c34784008203 0x6ac28d85190c82 0x3f416c8873064e 0x6a438486f5057e)))) (q (q (q (w 0x16406e81010e16 0xdc437e804d06ea 0x74202cc7550566 0x37628d851504b6) (w 0x1bd2080c0970769 0x25452b41c39406 0x10840e1427381da 0x9cc00e8191075e)) (q (w 0xadc59981010e12 0xdc437e804d01da 0x761e683d3078e 0x5c40cd82710439) (w 0x8fc09e81a3034a 0x69442e81708203 0x1bcc002870100b2 0x5c20e1c6f5027a))) (q (q (w 0x4f402686fd029e 0x1c040888ad10e02 0x1240d3411195a2 0x3dc31681870066) (w 0x1c2c25588f901fe 0x70c0d98ad10222 0x3437a813d0dde 0xcc080801c8067)) (q (w 0xd9412540338dfa 0x40601987090dde 0x4460198b750e11 0x444379804100b1) (w 0x10623681010e0e 0x12ac385812d0275 0x14642c8857f0c52 0x93402680590346))))))) (q (q (q (q (q (q (w 0x2272020c6fd0082 0x3f408f850b00f6 0x18a4169862a80f7 0xfac03d850f0a1a) (w 0x10437980330e12 0x1ee0a187e88083 0x38c020c0410de9 0xa8430e41018dea)) (q (w 0x14742bf89fa8223 0x60c2a980590346 0x11b40808375009a 0xcc38481510e16) (w 0x13608082a90dea 0x68c0d2823f0439 0x1bf40c1801d01da 0x544385810108da))) (q (q (w 0x7602680330e12 0x742a983bb00b1 0x760718101009a 0x23941e784050609) (w 0xce25f83f916a2 0xb6a026c01d0de9 0x16607c81490046 0x38e4158031103d)) (q (w 0x130426e84ff10f5 0xd43a0411f895a 0x133c3ab412d8062 0x15c065413b8fd6) (w 0x149c46c4057819e 0x32e2ee81210c8e 0x1c8a0a1c00501d1 0xdc026414f858a)))) (q (q (q (w 0x14042d9840f0416 0xe543068a530a96 0x59e0b38b6082e3 0x1fb20d1c9ed1011) (w 0x91c08841a581fa 0x24e4597894e8223 0x129c2cd880d0f9e 0xe3c2f141c3895e)) (q (w 0x66c04b81568417 0x74654f81d08497 0x9ce1c0855b1705 0x442159c74b02e1) (w 0x212c01d42b58a92 0x884062403b818a 0x58c058807a8443 0x1ee0c5818f02c2))) (q (q (w 0xa44543826f119d 0xbc01688728163 0x1f34194819884df 0xca4160419990e6) (w 0x11dc20184748523 0x4561f28114856f 0x143a03ec07d0e19 0x287a0dbc58d036e)) (q (w 0x70400942c180e2 0x90c0df80c48587 0x4020f5c1eb00b6 0xb16008801b002e) (w 0x1320f5c1eb0439 0x4600d80170022 0x5e21c89630c2a 0x6e010808b0201))))) (q (q (q (q (w 0x8612b825b0189 0x8aa045cb650ff5 0x2ac35341018492 0x15e02b80cd013e) (w 0x54204fc0af0021 0x2ae00c800f002a 0x1020a8c6f705c1 0x5cc03e82a3010e)) (q (w 0x8e41ac80ad02ea 0xafc31781fe80fb 0x5ce13a8146815b 0x8820bac0650a69) (w 0x12cc57f41ff837e 0x111c04a81e1076e 0x17f419240ab8156 0x154c28c851706ee))) (q (q (w 0x3c00a801c8443 0x21dc104400f8032 0x75c0094015812e 0x7611c83588033) (w 0x21cc148832b1129 0x10ac1b642098f9a 0x8ae07680970336 0x33a007c00f0ef5)) (q (w 0x2c82067c09d03b2 0x104c34e41d98652 0x9260758af50c96 0x3c37e888115b9) (w 0x154c19d830c84af 0x9d6399873684b7 0x9d2151c2c91169 0xb1c30942758f7a)))) (q (q (q (w 0x5043438228858f 0x25fa0a0c42f05ea 0x9443144229857e 0x3439f42d38c5a) (w 0x6560ca869c85bb 0x2362172c1330099 0x27c06642f5933e 0x192204fc2ab0886)) (q (w 0x24336846b04de 0xafc0758051024e 0x72428c400995ea 0x3260648b18819b) (w 0x28b43c2809f0e51 0x49e0978766813f 0x2c4a0e4c27703e5 0x14d20f9c09712ca))) (q (q (w 0xe0c0664277888a 0x225c2f7849e819b 0x13c403282ab88b6 0x256217ec4cf025e) (w 0xa5610a8af3052a 0x1fc217fc4ab0fed 0x1fcc14a43058956 0xcfc25584ad07fa)) (q (w 0x12f426082150682 0xc418280eb1272 0xc262558738852b 0xc4182893905fd) (w 0xb3457988448617 0x12b43f989ed0fde 0xc2c25e84c10956 0xc1414a82a101d6)))))) (q (q (q (q (q (w 0x13a14ac03105fe 0x11b40e1404f8656 0x27b20e1c0311016 0x27aa0e1c1c30542) (w 0xca443d89390806 0x13f42c081b70c56 0x12bc59e81c31012 0x202c3f68811094e)) (q (w 0x9f414a880d0f9e 0x2b343f741b78062 0xa56123861e8387 0x63c166c1171061) (w 0x17ec5ac42818502 0x12e42cc8ac91062 0x1fe217fc3950c1a 0xc36409830b8956))) (q (q (w 0x296450941b7836e 0x127c15585e70bee 0x98c36c817508b6 0xc4e0db84a10ece) (w 0xaac5098a3d0739 0x2b1c36c81751726 0x1604250876715de 0x6dc189882f103a)) (q (w 0x2c1a189c1b715d6 0x78427887290842 0xc4c25088250b36 0x175a18fc1b7105e) (w 0xc7c563854b0b66 0x6dc57581b70942 0x7843ec8728863f 0x2bac0d9882f0942)))) (q (q (q (w 0x6dc3a4831f103a 0x19e0db80670626 0x78631f82a10529 0x19214ac97d0c65) (w 0x18fc27c831392c6 0x19e0db84a100ce 0x1d9a00bc641002d 0x19c18684a105fa)) (q (w 0x27d2033c067006a 0x63c509809b010e 0x121a043c239015e 0x9fc52d409b8266) (w 0xc0c1af41b789ce 0x6dc0c887290472 0xc9c194832b0d42 0x209459e87f91642))) (q (q (w 0x20bc3f3882b00ce 0x8e406788fc836f 0x108421687290f0a 0x2c8419387671406) (w 0x604243427f801e 0x2b2406385fb030a 0x27413c83950f0a 0x8e41af868f0b6a)) (q (w 0xc9c13f81910e52 0x6dc30687f91642 0x204c41786430ece 0x2d204ec00f0e92) (w 0x19cc01c40b58502 0x23c16140c7801e 0x284c1e4804c8303 0x31c1b381f50302))))) (q (q (q (q (w 0x1fe407680e5016a 0x5943da808713d2 0x21e11f89e90316 0x10843948785019d) (w 0x21c3478a030272 0xb342738a5b07b2 0xcac35083270fce 0x1f341948825167a)) (q (w 0x1fe441580671026 0x4cc4624087801e 0x28442698165019e 0x1ca404f87850892) (w 0x204c3a480870322 0x21e007809d047e 0x17541d98b1704bd 0xe6c2d580c70422))) (q (q (w 0x39421a8a5f016a 0x2d61ca82710c1a 0x2dcc23d828902d1 0x2d4008845b0d8e) (w 0x2d6306823f06b2 0x31e31b82ff0c69 0x26dc06782cd00f5 0xcf405a8449012a)) (q (w 0xc9c11f89e9018e 0x3c3fc82710f9a 0x1a8452d84e6816b 0x33c1a080c6819f) (w 0x1f9c41580b507b2 0x204c3e6832b0652 0x2d63fc827100ce 0x284422d84d30135)))) (q (q (q (w 0x644394809f0892 0x21c3068395016a 0x27411f88130e92 0xca4195869c810f) (w 0x21c07e87f88137 0x219a043c7670e92 0x190c3b3800f128e 0x1fe407e88e90e52)) (q (w 0x2763a480871026 0x57a04fc7930021 0x11ac31485e1037a 0x1d2403380fd08ce) (w 0x1c943a440b58b72 0x19c590832b016a 0x1fe4409809d010e 0x1a0c0378196810f))) (q (q (w 0x2cf404d86a10c96 0x114c0128a27104a 0x20ac233846b089a 0xcac19484db0fce) (w 0x19c3a480fd0c5a 0x51c04384cf0ff2 0x1d243fc80fd0292 0x121415587b4804b)) (q (w 0x1b64012811700df 0x963b38087099e 0x1a3a043c00f0485 0x3c361409d801e) (w 0x31e0078338816b 0x2102067c00f055d 0x3c32e40e5801e 0x5a6007894282bf))))))))) (q (q (q (q (q (q (q (q (w 0x1b020c0c00f1205 0x3c5144185801e 0x8460078afe836f 0x2d72121c00f0a45) (w 0x3c2bc425f801e 0x9fe007840084e3 0x2202049c00f0125 0x3c03d4281801e)) (q (w 0x1f6007807c80f7 0xe42007c00f03d5 0x49c01241eb872a 0x200c04681d0824f) (w 0x28aa0e8c55b04e6 0x1e4c42f8a2d036e 0x9ce3a5860d025e 0x6a144c09d06b9))) (q (q (w 0x5560ab8155020e 0x4ac103801b1165 0x4f442c802502aa 0x18c52d401b804a) (w 0x4ae2cd842d0c66 0x24c45880c913d1 0x25fc350812b0e52 0x8543b3833f0682)) (q (w 0x1f9c15f801b024e 0x204c41780251056 0x74440e4093904a 0x41c140878d0fb6) (w 0x1d9c0978a7501e2 0x326012801b0126 0x27a419989231039 0x26fc54085ed0bfa)))) (q (q (q (w 0x54c3f4806d02c2 0x29d406488b1066e 0x24c3b3812f083e 0x2094012801b03be) (w 0x133c36c806e8037 0x9400d8767025e 0x19c1598a148037 0x1b6012882f0036)) (q (w 0xf144cb84350641 0x9cc3b3406f8a9e 0x6e012801b00da 0x9605a81cb0511) (w 0x1b60ed86e30409 0x2052049c1df03d9 0xa844f680c9922a 0xe843f741278062))) (q (q (w 0x1f438f412b8fe6 0x224439f88310322 0x10c04e83b90842 0x45c047803b0382) (w 0x223414384810dfa 0xbe01785b08077 0x3ac0958b470075 0x24543ae403b88da)) (q (w 0x4444f685eb0076 0x91c30580310542 0x24540d1403b824e 0x19c0f0803b0542) (w 0x205201dc0270036 0x268c404404396d6 0x157c021407d9016 0x1f7c00841118062))))) (q (q (q (q (w 0x14641c183810082 0x29b444686290afe 0x242406b81ab0bf6 0xc43af86030c16) (w 0xc43f880430222 0xafc03982da8083 0x28cc021c1df01d6 0xcfc51a40418082)) (q (w 0x1fc410a897f167a 0x3cc07e80f90fe6 0x6c01880670082 0x106075803b057e) (w 0x12f452d89a900c5 0x1a8435180639272 0x8544bf8b3d067e 0xc402087430e82))) (q (q (w 0xec15f80270036 0x2404064404181d6 0x326018880b0c7e 0x35e3f680d30385) (w 0x24e075880d0125 0x257a069c60b01a5 0x34c53c863f0626 0x182c06480d70126)) (q (w 0x34c39f4093804e 0x24c3a0873d159a 0x6c01880670082 0x6c01a80270076) (w 0x87433080c48077 0x6c13e803a8083 0xee00287f88037 0x24e2033c01b100e)))) (q (q (q (w 0x8dc51a4093898a 0x34e0c886568193 0x31a06bc1590c65 0x9605a80250466) (w 0x24f205ac4db0c86 0x1ea063c09d0692 0x19041154111813a 0x4ae0548184824f)) (q (w 0x556072834d11ed 0x1cea01ac0350e85 0x2b3410b41298252 0x6c3ff80bb0c7e) (w 0x4205dc0670062 0x2140264157886e 0x24e4096408f811e 0x1a240174159897e))) (q (q (w 0x200459e809b121e 0x6c03380310ffe 0x11ac1d08b21057e 0xc43ff88010f96) (w 0x6c3f584ab01fa 0x1fac07e804300ce 0x6c3fd88010ffe 0x1c62017c0670062)) (q (w 0xc9c19e8191003a 0x4843e68a97028e 0x19c00280550542 0x7f43f8401d805e) (w 0x19c00e80050062 0x2ac449c401d805e 0x161c5584043895e 0xcac02188350c52)))))) (q (q (q (q (q (w 0x4843e68b3d0652 0x4f4168880d0f9e 0x743f680311016 0x4a200ec067005e) (w 0x22c033801b02b2 0x6e013801b003a 0xc455d84b90529 0x742e986ac803b)) (q (w 0x7600d80670c7e 0xbe03381e10035 0x2ee01780bb0035 0x13cc27b84b300c9) (w 0x7431f891b0972 0x6e05d801b00ce 0x119a094c49f00c9 0x1f34195844f0086))) (q (q (w 0x10e10a833f167a 0x192c3d6809b0c59 0x2cf422783610126 0x3ac02180f701fe) (w 0x2ec00d812d006a 0x9c033801d005e 0x11c200dc06704fa 0xa9c0fa401d897e)) (q (w 0x1741cf402f8026 0x1541d64035875e 0x1a7418c82f48087 0x2d6c367405581d6) (w 0x160435084ad094a 0x19d202ec329122a 0x12f4424815d133e 0x3ac18b833f0636)))) (q (q (q (w 0xb6407988c30056 0x28ec22c4067857e 0x6ec34381a10bc6 0x168426086328127) (w 0x51e14881948177 0x5662b8857511c1 0x3e407984e30125 0xafc3e688c30c5a)) (q (w 0xef42ce40939732 0x15ea0aec6d5147e 0x190412f41958656 0x15cc5a8880c8343) (w 0x19e19480668347 0xbda0e0c2bf12b5 0xafc19f82650102 0x16ec2de80c28103))) (q (q (w 0xc740328a0c8387 0xb7c3af41cb84f2 0x137c08741db9016 0x275c234846b0952) (w 0x3f4183826f1242 0x55e21f8156821f 0x94c20e84d5031d 0x26dc02641e194a6)) (q (w 0x7d62d3863283db 0x7b615c84b703d9 0x26dc026807f00ad 0x18ca02bc157019e) (w 0x28fc2528a3b0142 0x67400185e30daa 0x8bc02e86890376 0xafc12782910136))))) (q (q (q (q (w 0x1fe14587cd10e6 0x51c4cf804b11b1 0x1f3404d829100aa 0x6e40ae83568143) (w 0x1fc37f80a10006 0xa4404d8699045e 0xa2c3e682bf049e 0x1fc02e810e80ff)) (q (w 0x43e14587cd049e 0x55e2b889fb0fe5 0x3ac03f810f0629 0x18a203fc157049e) (w 0x18dc4d38177023e 0x259c049410f8c6a 0x16e4321835f064e 0x24e00d84db0c1e))) (q (q (w 0x24c27d815d0bc5 0x12c11c85410296 0xcf446c871903ae 0x14408e80d30dfe) (w 0x1a7413c860d072a 0x1fac02a8699045e 0x19c14581570fe2 0x3e407e82bf1732)) (q (w 0x10e021807f01e6 0x5ca009c08f0025 0x11240f6404b81d6 0x12dc224802e80a3) (w 0x1d5c38c823f012a 0x644013831501da 0x21cc02580630356 0x70434e86a30d42)))) (q (q (q (w 0xafc13680eb0a42 0x10c0ab80671732 0x10e2568b1a805f 0x93c02ac28b0141) (w 0x24e24d818080ff 0x3ac127892100a9 0x29c0e1862880ab 0x28fc1de848d0c66)) (q (w 0x178c0cb88c90daa 0x198c341869503d2 0x40118029033e 0x1a8434e822f0006) (w 0xa2c03f81b90d46 0xa4412782bf10e6 0x58423d8012812b 0x252009c18b031e))) (q (q (w 0x1f3403f826f017a 0x25602a802f01d6 0xffc06184090815 0xa740ae80ad16ae) (w 0x1a0c35285e3032e 0x8c0148705033e 0x1a74327822f0006 0x1fc0dc86a30d42)) (q (w 0xafc3e688730516 0x254148824f01d6 0x1d5a001c02f00aa 0xc741ca813b0126) (w 0x1fb43f882790fd6 0xe00180fd005e 0xbcc29884d70719 0xc4400080590d92))))))) (q (q (q (q (q (q (w 0x211415f826d0412 0x255c2cd82130b02 0xa615582108047 0x6202ac2450fd9) (w 0x45c09988d9011e 0x1d6c076823f0026 0x8fc320835e8027 0xcf425c80b90026)) (q (w 0x12c11d8633032e 0x12bc1fd85a50d06 0x1a740d58327094e 0x20ec05688830d42) (w 0x93c15f826d10e6 0xde407580550522 0x86a009c023004e 0x255c19182bf167a))) (q (q (w 0x4c07980f90b36 0x69200cc003005e 0x640138379048a 0xbc001801301fa) (w 0x9e417782ac8007 0x6c23680e88027 0x6600183ad01fa 0x2e6419f80590191)) (q (w 0x2d8c09080cb167a 0xc00c82bf01d6 0x14d421081448007 0x200416f86290942) (w 0x143f940198ae2 0xc40687610032 0x8fc4514003805e 0x77c42e87f08047)))) (q (q (q (w 0xb6c3f7807303ae 0xbe15f87f3167e 0xc5c19f86e90475 0x18ac0ea862d07ca) (w 0xca4552809a8097 0x2e64145802f0096 0x136c3e387f30fd6 0x51c0fd8072805f)) (q (w 0x12c00c87608097 0x93c357828b1212 0xc01780fd01d6 0x27fc02589088033) (w 0xbe07e824f0d5e 0xc8c4b380b100b9 0x224025887280ab 0xafc0de8b9913fe))) (q (q (w 0x203401787ec8097 0x2a94025402f81d6 0xbc03381570d3a 0xc07589ff1732) (w 0x50c00d40038032 0xa3a001c00308da 0xdc17240198c96 0x9dc259815f08fe)) (q (w 0x11142678aef0fa6 0xc3a380ed0e56 0x1cf45908738805f 0x83a01bc003005e) (w 0x18cc2488193084a 0x3ac52d84e709ca 0x12e327867d0d42 0x217423d86c70021))))) (q (q (q (q (w 0x14c29940598736 0x1643a0826b03ce 0x64c25c86310172 0x26bc1e7873f0bba) (w 0x12c1ec86e5130a 0xcf433e867702b6 0x24124864f045e 0x2b407f80f70516)) (q (w 0xcac3a180eb0e56 0xdc18487390652 0x1cec017873d0e8e 0xe54049402f8006) (w 0xde2678279063a 0x1660b081330311 0x2ac02c80cd0099 0x15fc2c0873f04c6))) (q (q (w 0x2bbc3a180eb0426 0xdc3a0859b099e 0x176001873b005e 0x19dc52d815b0921) (w 0x8bc2c386a107fa 0x18a414580bb15ea 0x3ac25581d91732 0x19e39c80030e86)) (q (w 0xc02e873d005e 0xc14d80030e56 0x1d0c075867e805f 0xb7c395405d8006) (w 0x2ba203fc00300e7 0x1834129817108ba 0x2df432a894e8113 0x1d042cd80939272)))) (q (q (q (w 0x1d1c02e873f0112 0x1cf4017873900fe 0x1760018b770006 0x3dc372815b0095) (w 0x19e443987390612 0x99c13281950d42 0x1cfc0d9805d0e86 0xb0203fc003005e)) (q (w 0x267410082030dc6 0x124c16a80ff00f2 0x7643a180eb1716 0x12ac57a8b271642) (w 0xc39c805d005e 0x1abc02381a680f3 0x16b40eb81f111b2 0x1e43a08a5310ba))) (q (q (w 0x1fc39c84ab15ea 0x1cec017805d0e8e 0xbe001829b0006 0xbc001806700b9) (w 0xc0cd81f28007 0xa02ec379005f 0x9c02e8b65024e 0x66c3dc824a80cf)) (q (w 0x1d5c0cd80971166 0xc00280670b72 0x4f4332405d80ba 0xb6416b802b0006) (w 0x8fc321402b857e 0xcf4193835906ba 0x136c30786370056 0xc0cd801b097e)))))) (q (q (q (q (q (w 0x27a015c05d000a 0x268202ec12f083e 0x943218009047e 0xdfc5908759064e) (w 0x183c01e808b0336 0xac3f58003027a 0x133c014402b8036 0xae017802a8053)) (q (w 0xbe046874b0099 0xe42bf82590a2d 0xaec193862902fa 0x18cc148804f0f3e) (w 0xcdc078802b01d6 0x156c5398a4d008e 0x4c423f84b903ea 0x293c3af8003072e))) (q (q (w 0x12642f885e51602 0xedc20684d9093a 0x4c423f80830ab6 0x11fa01cc003072e) (w 0xc1cb8131168e 0x1d6c01c875f004e 0xcf446f879e8073 0x172c2e78637009e)) (q (w 0x3c453783850762 0x11c00580eb066e 0x12e45268a4f0106 0xc1cb813108fe) (w 0xac4ff80390056 0x13c0fb8a6e809f 0x2c04183970072 0x6c01580030c1e)))) (q (q (q (w 0x13943b6804a8073 0x56c5c586310f1e 0x1d5c0298677129e 0x6b405b822f0d46) (w 0x8545308203067e 0x4f40758b7d03be 0xac03685b90006 0x12c08387348097)) (q (w 0x45c53a804d01a2 0x12e001802b16fa 0x13e2cd80930055 0xe43af804b004e) (w 0x294c1c240398eb6 0x12645278419068a 0x1834005813102d2 0x6cc1ed400b872a))) (q (q (w 0x23640eb875d0a82 0x12641bb8383022e 0xac2a7806f076a 0x1d2c02683950c1a) (w 0x2e001800b005e 0x9c07580550eb9 0xac00182b302b2 0x2e01c800b0eb6)) (q (w 0x13c3af4017802e 0x2bc200bc017004e 0x1d2c5568777050a 0xbe18e80650006) (w 0x8b41bb876f0eb9 0xac01780270566 0x5c18e80650006 0xd3c121400b8016))))) (q (q (q (q (w 0x5ac1d1818b1606 0x21ac23f804d01ba 0x17942f884d31316 0x7442ad805d0022) (w 0x2c20f812f0056 0x2cfc3f740178006 0xbe15f802b062a 0xd4c13083f502fd)) (q (w 0x166421e89310baa 0x17d431982c503de 0x3bc07284b909a6 0x11740b0816700b2) (w 0x5c20f8a75009a 0x54c19b88b1077e 0x3c4001800b025e 0x5c2dc8b99005e))) (q (q (w 0x202c3e88808805f 0x5e0158017005e 0xcf40b0827b043d 0xc9c4588337061e) (w 0xc14316810d0012 0x183c027880b0fe2 0x2c097846d027a 0x5c013801b0006)) (q (w 0x202459c87ee8013 0x3c4226802b0f1a 0x6dc444854b02a6 0xe543a5812f10be) (w 0xc005860d00ba 0xa40d440098012 0xc005812f0012 0x4f404082908013)))) (q (q (q (w 0x135c2db400b8006 0x10bc17984bb08f2 0xf2c34e81990c96 0x2a5c25f81a30016) (w 0x136c11480eb13fe 0x5e01582bf024a 0x1240c382d50629 0x2bd4396824911b2)) (q (w 0x76435789ff0c5a 0x3ac40087eb0956 0xac004808b0452 0x5e00280168037) (w 0x6e004808b0036 0x2bda014c009007a 0x2e1c2228a7f12c2 0x1fdc3ab86410012))) (q (q (w 0x6e00d8029000a 0x67c2c380d50af9 0x1a84351862900c6 0x8a425581d90cfe) (w 0x3ac40087eb13fe 0x22c00d802b027a 0x22c00b80090006 0x26004803d0012)) (q (w 0x48c11b8b7d0339 0x3ac0d88007002f 0x1e34e82bf0056 0x196c42788b11321) (w 0x142dc8003003e 0x3c401580090036 0xa400b81028053 0x4f4075800710e6)))))))) (q (q (q (q (q (q (w 0x2c34e86670006 0x2400287f30452 0xdf2001c02b13fe 0x6cc3c685110052) (w 0x2c34e86bd0006 0x2400287f30452 0xe015801b13fe 0x21a003c0870546)) (q (w 0x16bc28b40098466 0x3ac2cd82ac8017 0x3ac00e8032802f 0xf7c0b7401b8242) (w 0x136c0d1801a803b 0x18b408a862a8053 0xbe001800c8057 0xf640b280b30021))) (q (q (w 0x12e40b7818b031e 0x18dc06f89a7026a 0x9442e48b41009a 0x7340e7809d0006) (w 0x1cac193857f0442 0x1d0c1848b210c52 0x16e4281802f0e72 0xce07580030ab6)) (q (w 0xe6001800d0e75 0xb435f852f134d 0x161c1a180d508ca 0xc2431480bb05a6) (w 0xc39c87430a06 0xe4019874701d6 0x17f412d402d805e 0x2a019c0030e06)))) (q (q (q (w 0x3142a982550042 0xa6a005c003038e 0xb60168021805e 0xf042d680070021) (w 0x1ef40a8400794a6 0x874062805b0006 0x71c12682a9047e 0xcc45d40498006)) (q (w 0x23a44cf80f1003e 0x200c028871911c6 0xce00187bd0ab6 0xccc3f884fb13c9) (w 0x3c40bf80a50782 0x1c640e681cf11d2 0x1b141c680510066 0x364373869f0da2))) (q (q (w 0x1ef402487f30aa6 0xc3ab87eb0b92 0x64402887188067 0x12b425285c90066) (w 0xc25087eb0eae 0x13ac25e801c8067 0x14200ec0d909ce 0x740c887190b92)) (q (w 0x140c316862904a2 0xcc00187570b72 0x16e43f980e90036 0xb407584ab0037) (w 0x11ac2f089c28067 0x37c0b783e3130a 0x18a45a0801d134e 0x140c5198b2105a6))))) (q (q (q (q (w 0xb4075801b0b72 0x1dca00dc0030066 0xaa417085af01e2 0x760018553038e) (w 0x1ef437085950099 0x874062805b0006 0x71c12682a9047e 0x1d5a019c0030aa6)) (q (w 0x12600182a9016a 0x23a4471865b0a0d 0x532025c0030532 0x2754078865300ea) (w 0x6141af833d018e 0xfb402681350152 0x1b9c02587190c0e 0xc3ab85c90f7a))) (q (q (w 0xc5c208838a8097 0x12c26f84e30c6e 0x128425684a50086 0x53a021c0bb0fe6) (w 0x275431a810f0dae 0x12f452d86cd15e6 0x18a416980c10b0e 0x190c23680bb0086)) (q (w 0x1fcc26d850301d2 0x3ac00187f70092 0x72021c02d0036 0x7602180030f7a) (w 0x1b4457d81790c95 0x78c01385870b7a 0x27544d3863501be 0x18b431482d31682)))) (q (q (q (w 0x6c02184ab1466 0xc00e80eb005a 0x31400580088037 0x9d417180850592) (w 0x98c0e385530f7a 0x882004c0030552 0x23ca005c00311de 0x1ef4154801d8b5e)) (q (w 0xc2c12681c70aa6 0x72021c003105e 0xf0a00ec0030aa6 0x1ca409c8a5d0ed2) (w 0x130440385c900a2 0x20ac27389d9097e 0x12e0018767105e 0x20bc02580510235))) (q (q (w 0x8f440385c90ece 0x1fe418580430ece 0x3ac016801b0006 0x17ec01f82568087) (w 0x17242a985f10bfa 0x16e4004403f8006 0xd7a025c0430013 0x2740268a130256)) (q (w 0x17243de81cd039e 0x134c02b404f8006 0x1ef42fb803f01b6 0x1aa01fc0030b92) (w 0x44c39982811426 0xd7c06781c9053e 0x20942cd8635067a 0x13c01f88f30a96)))))) (q (q (q (q (w 0x1d9c40387290b92 0xb42a98b5311d2 0x16e432187f90956 0x12c3de84db0086) (w 0x95a025c0030036 0x146c376838113d2 0x1e62029c0030aa6 0xff41af888f085a)) (q (w 0x12f419e833f0682 0x166c4b886350982 0x17fc029854b104a 0xa7c17485f50bfa) (w 0x16e432187f90aa6 0xc2e487bd09b6 0x1ec5a3882480a7 0x73c04e8a1303c2))) (q (q (w 0xc2dc8053039a 0x29ac113829680a7 0xa7c3cc80571422 0x644394804f007e) (w 0x201c3b385c900a6 0x1ef4025823d01e2 0x136c07585530c86 0xb402185b90ff2)) (q (w 0x3d400dc0030036 0x71c120801c807f 0x7f43f540438006 0xb9c307830113da) (w 0x10a025c0030012 0xfc02584ab0f7a 0xc00d82a1005a 0x13e00187bc8087)))) (q (q (w 0xd640d5828d0401 0xcf417387bd003a 0x77c2cd84ab0c6a 0x76001855f0096) (w 0x27b43ff806116a5 0xc400e80e305ce 0x10c001804b0c1e 0x6e016803f0036)) (w 0x36001800d0e71 0xb9a00ec00305d5 0xc174402d8006 0x7f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,712789),(3,4990076950083786248857210089750700),(4,15368855592),(5,8560320677880999411797),(6,688152),(7,574460400068223070638363279400),(8,14631420108),(9,69819635524334886884540441),(10,10268082216),(11,62129521352791),(12,2150098843603495085123523357753348),(13,1876065),(14,12349448325),(16,712728),(17,8892402627797768077352),(18,140749837688872),(19,1966192),(20,61579161427993),(21,4132521065462918135852),(22,2039993),(23,153),(24,2040039),(25,16175112232),(26,8560325195777231667396),(27,1040455223410417704),(28,14362001432),(29,16643981399),(30,15101247574),(31,1098981675118133396),(32,70126183868681498664402984),(34,55529901105197),(36,1117024655493464104),(38,9798992004),(39,189),(40,132501822652561),(52,132506252394582),(54,56628003282952),(57,1085491219684065304),(62,8486529217774320615465),(67,12483674284),(68,1080990919531700439),(71,9799016488),(72,136903559790678),(76,490926998093725742),(78,12819202207),(95,4094124054),(106,2150175606163165502680491287216152),(107,277329399876718607331272179758),(109,137451504132148),(112,1117016417478754424),(114,16174760113),(115,13221191765),(116,117655865032729),(117,67),(118,16175145000),(122,2039920),(128,62127776178221),(130,9150598493085333971064),(132,990895282786033716),(133,10000425012),(136,8191129075284190462072),(137,10000310324),(148,1126023615995322527),(150,16710942744),(155,7933050298088102748294),(157,123710024106068),(159,15101247573),(160,247607957051745748504121892885),(161,117655865057305),(170,8892330544361985269910),(180,1040453574142902404),(182,56629546958889),(186,1013430877068910751),(192,1040453574142976132),(193,8412152194057900466201),(198,999903583431549070),(208,132506252148895),(223,95118829191208),(226,90718635196456),(227,125905154768936),(229,1040455223410229288),(231,125905155432500),(233,1026915284114505769),(237,1085493968462725216),(241,32038821890800980639031303),(242,8191322703126977626135),(245,1044962122244219013),(252,508966138433806377),(255,72846340749789057327202344),(261,9076766420314304036914),(262,1112492474402644020),(264,1013431976580538567),(265,508967238281019458),(268,1026944425064693846),(270,8560118009300832780328),(273,50581763162158),(274,1022420481855356980),(280,77380144830941367874887884),(285,32040076400021075927777342),(287,16174686248),(289,633898146455071686178555502751),(290,132506252402772),(294,132506789388328),(297,1080990919531618510),(301,1031422182813761588),(302,122060220211335),(304,15906668685),(308,3910984495093021786156),(312,1085488468354916500),(316,15638257704),(319,9445836480151899570335),(327,14610298719827592028177),(333,10201260056),(338,8855450583504914513972),(340,12415565864),(346,136905706864680),(347,47834259382294),(355,6577365011),(356,12550823988),(357,74962182511230067832856615),(359,262472306053458114634320543810),(361,753709),(366,125351036878872),(367,132506252402847),(368,846777896022474804),(376,1044962113451909142),(388,83569394032664),(398,127008694296791),(408,7584186415),(409,1099010815599329485),(419,12819210398),(424,56631627194409),(436,32040297760945562395926534),(441,3910988990995329368068),(461,1085494519158989007),(464,34156065577783194077020226),(481,15053020595190753755202),(490,52232909922372),(494,7584202829),(496,630853),(544,1153054010859307213),(569,999903581552402574),(575,122060220711062),(591,1126023616599310495),(600,18777495613591615254969882012170010670),(666,1013430876867526815),(668,846764150986211380),(675,1085494519158644788),(676,16712114228),(681,16443547700),(719,62129319518230),(740,118208171499572),(742,30831298118325841028333574),(783,140754200363192),(803,47834259308569),(805,1787965337157812228),(808,123159664394325),(810,118203875909655),(829,3763487110841554223108),(834,3350817),(838,418881500093194260),(845,1085494519159070935),(847,14499618272979467206722),(854,131956496638158),(858,1112492474402897972),(859,103366441558065),(860,22541666254855),(872,14610298737421724516418),(877,14462679743887972073488),(879,9445818460806795624557),(882,6778691661),(886,1044961022799028276),(912,34156065528222153940582404),(918,262463237744544753136515039236),(921,131951395651636),(934,74357793388417197140459718),(945,136904298709044),(948,15091224628078475214873),(954,7583948848),(964,1108003719121903763),(1004,508929300297359377),(1031,73753330478608783041462468),(1036,77380144857964065150599372),(1050,51682885672982),(1057,901179),(1058,7584145470),(1059,51682885484569),(1089,262471398990104467996261335084),(1100,6577340475),(1106,77380144857964065150599365),(1118,382819713698390024),(1128,846767449990922373),(1130,54431530385428),(1154,846777892599603249),(1162,7584129116),(1163,47833453936662),(1180,7584145502),(1191,60480052314153),(1193,62129320009766),(1200,140752589553869),(1203,7584129084),(1214,131956831281236),(1217,5838782483),(1220,56628070391816),(1231,1787965337627713540),(1233,62129320009769),(1234,7248502869),(1245,7584178224),(1255,1153054008510218385),(1258,4160954387),(1263,56631627472937),(1271,122060219670551),(1275,7584178256),(1278,6107619350),(1291,401455),(1295,33853833920188962826453008),(1299,127008492937426),(1308,508963388580503577),(1313,59380540940324),(1315,454914145603756037),(1321,130857387729111),(1326,14610298741271156064322),(1328,7181492262),(1329,1085491220154384592),(1343,140752589545631),(1365,9445818463007429894320),(1367,52232909922324),(1392,454917444138770437),(1399,123709487833223),(1406,131407076245681),(1424,6510256188),(1430,122060220711091),(1435,508929300431577105),(1437,60480052051990),(1440,477416199211614252),(1453,7584186447),(1458,15033172055),(1462,117657945415704),(1478,1153045214363517087),(1479,15089733912412425437188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14e2021c00305c1 0xc196404b8006 0x156001854880a7 0xb2202bc0030aa5) (w 0xc0e740598006 0x17600185c880b7 0x1ad2030c0030305 0xc10640638006)) (q (w 0x19e001826880cb 0x2d02035c0030dd9 0xc04c406f8006 0x1e6001876280eb) (w 0x151a03dc0030445 0xc085407f8006 0x20e00180da8103 0x44a042c0030e65))) (q (q (w 0xc152408b8006 0x24e00181e2811b 0xaa204ac003038d 0xc11240978006) (w 0x26e00181c48133 0x6fa04fc0030211 0xc00a40a18006 0x29e00181fe802b)) (q (w 0x3a054c0030569 0xc16e400f8006 0x2b6001825a8157 0x1cf2001c0030281) (w 0x1cc39e40b1805e 0xbc5b6801b005e 0xbc3a340b3801a 0x16b404340b38166)))) (q (q (q (w 0x2d63468466810f 0x8ec19f806f0055 0x6ac00584af094e 0x2624101806d0526) (w 0x174028871d00ee 0x20340758503009e 0x11b401981df0eb6 0x20442ad80b30fda)) (q (w 0x6c3f686510036 0x140402b80068017 0x202c306839b00fe 0x194400d88110016) (w 0x132003c01b0fda 0x29fc008400b8116 0x104141821c8057 0x111404b823f0046))) (q (q (w 0x8e12680950d36 0xce31a85730475 0x5b2011c023000d 0x77c31b82fb0caa) (w 0x1b625084f88083 0xd04222864100f6 0x6c34d81db0082 0xb3a011c023000e)) (q (w 0x50c01e404181ce 0x63402f804c8117 0x294082804b0222 0x20c2fb806b0666) (w 0xd7c4e780e50562 0x156c3208057009e 0x1d9c0d082430107 0x1904045855b01ea))))) (q (q (q (q (w 0x2cc00380230a42 0x1d9c04e8082812b 0x22c07a882500fe 0x2cc0038023012a) (w 0x129c16780d6800f 0x1c0134023895e 0xae5c6802a800f 0x1a03fc01b0161)) (q (w 0x2d416740098012 0x14b455784030bba 0xc2cd8939129e 0x102001c1df0b3e) (w 0xfec407863307ba 0x94c2a58599078a 0x14042dc805714a6 0x1fc00480031016))) (q (q (w 0x1c3f6880d08da 0x194400d850301d6 0x220a020c01b0fda 0x13c03d89050eea) (w 0x46445e407b8b12 0x253c4f78b3a80ff 0x1fc44be813b03be 0x79459d408388da)) (q (w 0x77c2cd84cf0117 0xa04ac7410e56 0x842001c1df14c2 0x17e42ff8b2d093e) (w 0x234042805b007e 0x2bbc2678057009e 0x20c04a80030ebe 0x16e400d80eb0a06)))) (q (q (q (w 0x104004802f08da 0x16e40208089000e 0x3a40064003800e 0xc020813f0006) (w 0x18fc016861e801b 0x15e3fc801b8abe 0x201a02dc091100d 0x166416540839472)) (q (w 0x245c17d8635070e 0x201c01787490242 0x226001800d0012 0x2360ee82ed0b99) (w 0x407d80b506d1 0x12d405780a48003 0x12c23980ad0d5a 0x11c0268085013e))) (q (q (w 0xbe415e80010cf6 0x12e4027808d1306 0xbc415b89fd0c8e 0x113c41585b90a06) (w 0xbc3a487670242 0x1c0048057100e 0x3441280410006 0x152c0358089067a)) (q (w 0x1d2404188250a02 0xc004800d005e 0x6020801b000e 0x192a001c9610055) (w 0xb4c0378a5d0126 0x1e523862d0dca 0xb4c003806f13a9 0x2741ac40078c5a)))))) (q (q (q (q (q (w 0x26c0214009809e 0x3a006c085009a 0x28400e804d01da 0x25c02e8009046a) (w 0x1fb43ab8049047e 0xbc0308738801f 0x3e3f68001001e 0x8fc07680a70011)) (q (w 0x174012808f0c86 0xbc3958009812e 0xb4c03786368037 0x3ac2558b21000e) (w 0x43ae8761000f 0x6e007801b0012 0x1d6a005c0810015 0x192a004c01b0012))) (q (q (w 0x285c50f828f00e2 0x226439682010406 0xdec2858505058e 0x245416980d508ca) (w 0x3ac18486e50c52 0x184055802f0e86 0xd44011401b8002 0x21c2ea401d9106)) (q (w 0x984008843d0146 0x5ec0bf816302ca 0x42a7804f04e2 0x8140da80188023) (w 0x1ae40a482f30406 0x1dc03f801101e2 0x1f3c40480510e3a 0x4017873d101a)))) (q (q (q (w 0x741fd89df1016 0x129c019833f0682 0x20343ad86e50942 0x440888090f9e) (w 0x1ac444c80528023 0x123c1ea899f0a0a 0x1bc31b823b06e6 0x18b4523862905a6)) (q (w 0x1f6436d40198dca 0x2d6c0d781010d3e 0xcc2c0896700de 0x17400c84a70022) (w 0xbc39e875b0dca 0x6c40487cf101a 0x1fc5c740118002 0x1da40cb8077166e))) (q (q (w 0x6e1e186d10d0a 0x761bd88d515c1 0x2600780110011 0x20043fe80070fd5) (w 0x400480390ff6 0x1c30580a8800f 0x3e07a80068013 0x183c02d87cb0741)) (q (w 0x3c00088010ffa 0x2600380090ff6 0x18405589a30259 0x3c00480070002) (w 0x1c018800f00fa 0x82003c0010012 0x74a004c0070052 0x3a43fc400f91a2))))) (q (q (q (q (w 0x1c010846d000a 0x1449c87f08023 0x240088031097e 0x1140334009800e) (w 0x1a008c4b107c2 0x1d72003c00916ca 0x206c3fe800705be 0x143f740098002)) (q (w 0xe2004c0010012 0xbc003874700e6 0x9612280068047 0x1b411f86df0c51) (w 0x111407680070c82 0x1b400c4029800e 0x1c22284db0c82 0x6607580250052))) (q (q (w 0x1c00c82df0ec1 0x1a004c0090046 0x26013800900d2 0x289c0b4825d026d) (w 0x5600a829a8033 0x22011c02f0e55 0x11b400280e90042 0xbc3a440258012)) (q (w 0x943b3402b804a 0x4840ef82fa8067 0x153c2d588188073 0x11040708039104a) (w 0x2442384b914c6 0x94320802b0052 0xe60008007088a 0x3e000800f007d)))) (q (q (q (w 0x12e40aa805f0319 0x58c007800b106a 0xd7c07282b100b2 0x13c0d0864104fe) (w 0x2c19e80388017 0x1c01981210052 0xac00480250ff2 0x229457e8aaa8017)) (q (w 0x8c41e2803507e2 0x2423684450aca 0x1c005863b0062 0x1d72004c0270002) (w 0x254c004400b806e 0xd0403d87ee801f 0x211440b82131086 0x3ac04b80090b36))) (q (q (w 0xbb410540258002 0x290c19381ab00c6 0x160427e8967001e 0x244228097004a) (w 0x40058006801f 0x13c02e800c8017 0x2c40a400d812e 0x32005c001001e)) (q (w 0x242dc875f15de 0x2643a6400d800e 0x23c00c8789099a 0xdc1ca81cb03d6) (w 0x242dc860d04f2 0x25c017800d000e 0x2c2c0862b064e 0x22a005c009001e))))))) (q (q (q (q (w 0x166c49c81df0972 0xd0403a400d8012 0x128431686290e42 0x60408b8175003e) (w 0xe5410c875d08fe 0x1c40b8009063a 0x2c000800d102a 0xc740ba8022801b)) (q (w 0x7e4003802f0e82 0x3448a84a10b02 0x72007c0090016 0x1b944d2801b01f6) (w 0xc740ba87568033 0x6200dc0070fe2 0x16045ad800709b6 0x16040fc801b0012))) (q (q (w 0x3ac00789150942 0x2e004800b001a 0x27dc21085350ec1 0x3448a84a10016) (w 0x1a005c009000e 0x2052005c00b007a 0x2440b80170026 0x3ac000800b0156)) (q (w 0x3e00a800a801b 0x1c00284db0021 0x2c2c0833116b6 0x25c35b40058012) (w 0x242b989bb0c6a 0x27f405f80048023 0x242c0862b0242 0xc9c00780110016)))) (q (q (w 0x2400685810c56 0x84005400581d6 0x2423681428013 0xec00540098016) (w 0x74c03140098012 0x1e4027834700ca 0x240168005000e 0x18fc02a861b0002)) (q (w 0x6004802d000e 0x17cc00081290005 0xb402a861b0bde 0x380090c7e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h80 h91 h96 h100 h106 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4127,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z2945 121)⟩,⟨Z175,(R u85 Z1167 85),(R Z2219 u108 108),Z3472⟩,⟨(R Z480 u14 14),(R u96 Z1433 96),(R u121 Z2516 121),Z3823⟩,⟨Z767,(R u100 Z1750 100),(R u62 Z2764 62),Z3999⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,Z2011,(R Z3104 u108 108)⟩,⟨(R u78 Z291 78),(R u96 Z1213 96),Z2329,Z3524⟩,⟨(R u27 Z522 27),(R u85 Z1490 85),Z2594,Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1845 100),(R u63 Z2814 63),(R Z4023 u106 106)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1073 85),Z2051,(R u96 Z3310 96)⟩,⟨(R Z375 u136 136),(R u57 Z1242 57),(R u63 Z2390 63),Z3641⟩,⟨Z567,(R u63 (R u27 Z1571 27) 63),Z2644,Z3933⟩,⟨Z921,(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1112 85),Z2124,Z3385⟩,⟨(R Z429 u137 137),Z1335,Z2444,Z3697⟩,⟨(R u78 Z645 78),(R u96 (R Z1657 u80 80) 96),Z2688,(R Z3975 u15 15)⟩,⟨Z946,(R u37 Z1910 37),(R u57 Z2928 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4133,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R u37 Z1973 37),(R u121 Z3027 121)⟩,⟨(R u100 Z180 100),(R u85 Z1171 85),Z2276,Z3491⟩,⟨Z488,(R u96 Z1438 96),Z2551,Z3866⟩,⟨(R Z772 u80 80),Z1782,(R u62 Z2768 62),Z4003⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4155,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1048 21),Z2025,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z331,(R u96 Z1219 96),Z2340,Z3548⟩,⟨Z539,(R u62 Z1507 62),Z2613,Z3915⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1854 100),Z2829,Z4027⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1078 21),(R u100 Z2056 100),Z3319⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2409,Z3649⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1633 96),Z2675,Z3937⟩,⟨Z925,(R u101 Z1891 101),Z2893,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3417⟩,⟨(R u65 Z446 65),Z1339,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),(R u100 Z2692 100),Z3981⟩,⟨Z959,(R u101 Z1933 101),(R u121 Z2932 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u101 Z1988 101),Z3083⟩,⟨Z184,Z1189,(R (R Z2299 u61 61) u173 173),Z3498⟩,⟨Z499,Z1447,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3899⟩,⟨Z795,(R u100 Z1796 100),Z2791,Z4007⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1060 85),(R Z2034 u36 36),(R u63 Z3231 63)⟩,⟨Z343,(R u96 Z1223 96),(R Z2351 u14 14),Z3601⟩,⟨Z547,(R u96 (R u78 Z1529 78) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3922⟩,⟨Z897,(R (R u100 Z1866 100) u108 108),Z2851,Z4031⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1085 21),(R u57 Z2070 57),Z3325⟩,⟨Z406,Z1288,Z2417,Z3665⟩,⟨(R Z612 u80 80),(R u96 Z1641 96),Z2680,(R Z3964 u15 15)⟩,⟨Z930,(R u101 Z1896 101),Z2906,Z4086⟩⟩,⟨⟨Z147,(R u21 Z1143 21),Z2188,Z3430⟩,⟨Z459,(R u27 Z1355 27),(R (R Z2483 u80 80) u108 108),Z3769⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),(R u121 Z2936 121),(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u101 Z1998 101),(R Z3099 u108 108)⟩,⟨(R (R Z272 u5 5) u14 14),Z1201,(R u101 Z2313 101),Z3517⟩,⟨(R u27 Z515 27),(R u21 Z1461 21),Z2590,(R Z3907 u106 106)⟩,⟨Z830,(R u100 Z1801 100),Z2806,Z4012⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1065 85),Z2045,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z353,(R u96 Z1228 96),Z2382,Z3613⟩,⟨(R Z562 u91 91),(R u96 (R u78 Z1540 78) 96),Z2639,(R Z3929 u106 106)⟩,⟨Z903,(R (R u100 Z1870 100) u108 108),Z2859,Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),Z2086,Z3352⟩,⟨(R u1 Z415 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2432 u127 127),Z3689⟩,⟨(R (R Z617 u80 80) u108 108),(R u96 (R Z1653 u80 80) 96),Z2684,(R Z3971 u15 15)⟩,⟨(R u27 Z941 27),Z1905,Z2910,Z4090⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3447⟩,⟨Z473,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2487 u80 80) u108 108),Z3816⟩,⟨(R (R u78 Z719 78) u80 80),Z1729,(R u101 (R u85 Z2742 85) 101),(R Z3995 u106 106)⟩,⟨Z990,(R u101 Z1941 101),(R u121 Z2941 121),(R Z4121 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u121 Z2974 121)⟩,⟨(R u100 Z176 100),(R u85 Z1168 85),(R Z2220 u108 108),Z3473⟩,⟨(R Z481 u14 14),Z1435,Z2541,Z3824⟩,⟨Z769,(R u100 Z1754 100),Z2765,Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4150,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,Z2019,(R u121 Z3150 121)⟩,⟨(R u78 Z293 78),(R u96 Z1216 96),Z2330,Z3525⟩,⟨(R u27 Z528 27),(R u85 Z1493 85),Z2606,Z3912⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1848 100),(R u63 Z2815 63),Z4024⟩⟩,⟨⟨(R u65 Z71 65),(R u85 (R Z1075 u69 69) 85),Z2053,(R (R Z3311 u126 126) u127 127)⟩,⟨(R Z376 u136 136),(R u57 Z1245 57),(R u63 Z2394 63),Z3642⟩,⟨Z570,(R u96 Z1582 96),Z2645,Z3934⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4045⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2135,Z3388⟩,⟨(R u65 Z434 65),Z1336,Z2450,Z3701⟩,⟨(R u78 Z647 78),(R u96 (R Z1658 u80 80) 96),(R u100 Z2689 100),(R Z3976 u15 15)⟩,⟨(R u27 Z953 27),(R u37 Z1911 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u37 Z1974 37),(R u121 Z3028 121)⟩,⟨Z181,Z1180,(R u37 Z2278 37),Z3493⟩,⟨(R u78 Z491 78),(R u96 Z1439 96),Z2560,Z3868⟩,⟨(R Z773 u80 80),Z1785,(R u62 Z2770 62),Z4004⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1049 21),Z2026,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z333,Z1220,(R u62 Z2341 62),Z3550⟩,⟨Z542,(R u62 Z1518 62),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3919 u15 15)⟩,⟨Z883,(R u100 Z1856 100),Z2838,Z4028⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1080 21),Z2061,Z3321⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),Z2412,Z3651⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1634 96),(R u100 Z2676 100),(R Z3961 u15 15)⟩,⟨Z926,(R u101 Z1892 101),Z2902,Z4083⟩⟩,⟨⟨Z139,(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420⟩,⟨(R u65 Z449 65),Z1340,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨Z657,(R u37 (R u1 Z1677 1) 37),(R u100 Z2693 100),Z3982⟩,⟨Z968,(R u101 Z1934 101),(R u121 Z2933 121),(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1026,(R u101 Z1995 101),Z3085⟩,⟨(R u100 Z185 100),Z1194,(R u101 Z2304 101),Z3500⟩,⟨(R u78 Z502 78),(R u21 Z1449 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3900⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1797 100),Z2792,Z4008⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1061 85),(R u100 Z2042 100),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z344,(R u96 Z1225 96),(R u78 Z2359 78),Z3602⟩,⟨Z551,(R u78 Z1532 78),(R (R Z2620 u59 59) u179 179),Z3923⟩,⟨Z898,(R u100 Z1867 100),(R Z2853 u127 127),Z4036⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),(R u57 Z2074 57),Z3327⟩,⟨(R u1 Z408 1),Z1293,Z2421,Z3666⟩,⟨(R (R Z613 u80 80) u108 108),(R u96 Z1645 96),(R u100 Z2681 100),(R Z3967 u15 15)⟩,⟨Z932,(R u101 Z1898 101),Z2907,Z4087⟩⟩,⟨⟨Z149,(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3441⟩,⟨Z462,(R u27 Z1358 27),(R (R Z2484 u80 80) u108 108),Z3773⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3990⟩,⟨(R Z984 u91 91),(R u101 Z1938 101),(R u121 Z2937 121),(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1033,(R u101 Z1999 101),(R Z3101 u108 108)⟩,⟨(R u78 Z284 78),(R Z1203 u32 32),(R u101 Z2316 101),Z3519⟩,⟨Z516,(R (R Z1470 u61 61) u157 157),Z2591,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u63 Z2811 63),Z4017⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),(R u100 Z2048 100),Z3307⟩,⟨Z370,Z1231,Z2383,Z3632⟩,⟨(R Z564 u91 91),(R u78 Z1543 78),Z2641,Z3930⟩,⟨Z906,(R u37 Z1875 37),Z2862,Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R u121 Z2102 121),Z3359⟩,⟨(R u1 Z417 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3690⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1654 96),(R u100 Z2685 100),(R Z3972 u15 15)⟩,⟨Z943,(R u37 Z1906 37),Z2911,Z4091⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1158 85),Z2207,Z3449⟩,⟨Z474,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2488,Z3817⟩,⟨(R (R u78 Z720 78) u80 80),Z1732,(R u101 (R u85 Z2745 85) 101),(R Z3996 u106 106)⟩,⟨Z992,Z1958,(R u121 Z2942 121),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4129,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u121 Z2976 121)⟩,⟨(R u100 Z177 100),(R u85 Z1169 85),(R Z2221 u108 108),Z3475⟩,⟨(R Z484 u14 14),Z1436,Z2547,Z3825⟩,⟨Z770,(R Z1763 u106 106),Z2766,Z4001⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,Z2020,(R (R Z3155 u126 126) u127 127)⟩,⟨(R Z296 u69 69),(R u96 Z1217 96),(R u62 Z2332 62),Z3545⟩,⟨(R u27 Z532 27),Z1496,Z2607,Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1850 100),(R u63 Z2823 63),Z4025⟩⟩,⟨⟨Z87,Z1076,(R u100 Z2054 100),Z3317⟩,⟨Z386,(R u57 (R u27 Z1248 27) 57),(R u63 Z2399 63),Z3644⟩,⟨Z576,(R u96 Z1587 96),Z2646,Z3935⟩,⟨Z923,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u65 Z437 65),Z1337,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u78 Z648 78),Z1659,(R u100 Z2690 100),(R Z3977 u15 15)⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),(R u121 Z2930 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨(R u100 Z182 100),Z1182,(R u37 Z2281 37),Z3495⟩,⟨(R u78 Z496 78),Z1440,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3897 u15 15)⟩,⟨(R Z774 u80 80),(R Z1787 u36 36),(R u62 Z2771 62),Z4005⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4157,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1057 21),Z2031,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z334,Z1221,(R u62 Z2343 62),Z3551⟩,⟨Z543,(R (R Z1521 u14 14) u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3920⟩,⟨Z894,(R u100 Z1857 100),Z2839,Z4029⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1081 21),Z2064,Z3322⟩,⟨(R Z404 u80 80),(R u121 Z1280 121),Z2413,Z3661⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1637 96),Z2678,(R Z3962 u15 15)⟩,⟨Z927,(R u101 Z1894 101),Z2903,Z4084⟩⟩,⟨⟨Z141,(R u21 Z1141 21),Z2170,Z3424⟩,⟨(R u65 Z450 65),(R u27 Z1352 27),Z2469,Z3756⟩,⟨Z660,(R u37 (R u1 Z1678 1) 37),Z2695,Z3983⟩,⟨Z969,(R u101 Z1935 101),(R u121 Z2934 121),(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u101 Z1996 101),Z3091⟩,⟨(R u100 Z186 100),Z1195,(R u101 Z2307 101),Z3501⟩,⟨(R Z509 u106 106),(R u21 Z1452 21),Z2588,Z3901⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u100 Z1799 100),(R Z2803 u126 126),Z4009⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u100 Z2043 100),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z346,(R u96 Z1226 96),(R u78 Z2370 78),Z3603⟩,⟨Z556,(R u96 Z1537 96),Z2630,Z3926⟩,⟨Z899,(R (R u100 Z1868 100) u108 108),(R Z2856 u127 127),Z4037⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1104 85),(R u57 Z2076 57),Z3328⟩,⟨(R u1 Z411 1),Z1305,Z2426,Z3668⟩,⟨(R (R Z614 u80 80) u108 108),(R u96 Z1647 96),Z2682,(R Z3968 u15 15)⟩,⟨Z934,(R u101 Z1901 101),Z2908,Z4088⟩⟩,⟨⟨Z155,(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3445⟩,⟨Z463,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2485 u80 80),Z3774⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3991⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R u121 Z2938 121),(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4145,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u101 Z2000 101),(R Z3102 u108 108)⟩,⟨(R u78 Z287 78),(R Z1204 u32 32),(R u101 Z2317 101),Z3521⟩,⟨(R u27 Z520 27),(R u85 Z1475 85),Z2592,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2812,Z4020⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1068 85),(R u100 Z2049 100),(R u96 Z3308 96)⟩,⟨Z371,Z1235,(R u63 Z2385 63),Z3635⟩,⟨Z565,Z1553,Z2642,Z3931⟩,⟨Z908,(R u37 Z1879 37),Z2863,Z4042⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R u121 Z2106 121),Z3375⟩,⟨(R u1 Z420 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z3691⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R Z1655 u80 80) 96),Z2686,(R Z3973 u15 15)⟩,⟨(R u27 Z944 27),(R u37 Z1907 37),(R u57 Z2926 57),Z4092⟩⟩,⟨⟨Z173,(R u85 Z1159 85),(R Z2217 u108 108),Z3469⟩,⟨Z475,(R u96 Z1431 96),(R u57 Z2490 57),Z3818⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1734 u36 36),(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨Z995,(R u37 Z1959 37),(R u121 Z2943 121),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4130,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R u121 Z2981 121)⟩,⟨Z179,(R u85 Z1170 85),Z2222,Z3488⟩,⟨(R u78 Z486 78),(R u96 Z1437 96),Z2548,Z3854⟩,⟨(R Z771 u80 80),Z1765,(R u62 Z2767 62),Z4002⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4154,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1045 21),Z2021,(R u62 Z3178 62)⟩,⟨(R (R Z326 u5 5) u15 15),Z1218,(R u62 Z2335 62),Z3546⟩,⟨(R Z534 u15 15),Z1500,Z2610,Z3914⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1851 100),(R u63 Z2824 63),Z4026⟩⟩,⟨⟨Z88,(R u21 Z1077 21),(R u100 Z2055 100),Z3318⟩,⟨(R Z400 u80 80),(R u57 (R u27 Z1251 27) 57),(R Z2404 u15 15),Z3645⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1605 u91 91) u127 127),Z2674,Z3936⟩,⟨Z924,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3415⟩,⟨(R u65 Z443 65),Z1338,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3704⟩,⟨(R u78 Z650 78),(R u37 (R u1 Z1666 1) 37),Z2691,(R Z3978 u15 15)⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R u121 Z2931 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,(R u101 Z1987 101),Z3052⟩,⟨(R u100 Z183 100),Z1188,(R u37 Z2287 37),Z3496⟩,⟨(R u78 Z497 78),(R Z1444 u91 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3898⟩,⟨(R Z775 u80 80),(R Z1788 u36 36),Z2776,Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4162,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2033 u36 36),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z335,(R u96 Z1222 96),(R u62 Z2346 62),Z3598⟩,⟨Z545,(R u96 Z1527 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3921⟩,⟨Z896,(R (R u100 Z1865 100) u108 108),Z2842,Z4030⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1083 21),(R u57 Z2067 57),Z3323⟩,⟨(R Z405 u80 80),(R Z1282 u91 91),Z2415,Z3663⟩,⟨Z605,(R u96 Z1639 96),(R u100 Z2679 100),(R Z3963 u15 15)⟩,⟨Z929,(R u101 Z1895 101),Z2904,Z4085⟩⟩,⟨⟨Z146,(R u21 Z1142 21),Z2181,Z3427⟩,⟨Z455,(R u27 Z1353 27),(R Z2482 u108 108),Z3765⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),Z2700,Z3984⟩,⟨Z972,(R u101 Z1936 101),(R u121 Z2935 121),(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u101 Z1997 101),Z3096⟩,⟨(R u100 Z187 100),Z1198,(R u101 Z2311 101),Z3505⟩,⟨Z512,(R u21 Z1458 21),Z2589,Z3905⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1800 100),(R Z2804 u126 126),Z4010⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1064 85),(R u100 Z2044 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1227,(R (R Z2376 u106 106) u126 126),Z3604⟩,⟨(R Z559 u91 91),(R u96 (R u78 Z1538 78) 96),Z2636,Z3927⟩,⟨Z901,(R (R u100 Z1869 100) u108 108),(R Z2858 u127 127),(R Z4039 u106 106)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),(R u57 Z2080 57),Z3351⟩,⟨(R u1 Z414 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3670⟩,⟨(R (R Z616 u80 80) u108 108),(R u96 Z1650 96),(R u100 Z2683 100),(R (R Z3970 u15 15) u106 106)⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2909,Z4089⟩⟩,⟨⟨Z158,(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3446⟩,⟨Z469,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2486 u80 80) u108 108),Z3810⟩,⟨(R (R u78 Z718 78) u80 80),Z1712,(R u101 (R u85 Z2736 85) 101),Z3992⟩,⟨Z989,(R u101 Z1940 101),(R u121 Z2939 121),(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,Z1038,Z2009,(R Z3103 u108 108)⟩,⟨(R u78 Z288 78),(R Z1206 u32 32),Z2325,Z3522⟩,⟨Z521,(R u85 Z1487 85),Z2593,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z1817,Z2813,Z4021⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1069 85),(R u100 Z2050 100),(R u96 Z3309 96)⟩,⟨(R Z374 u136 136),(R u57 (R u27 Z1239 27) 57),(R u63 Z2388 63),Z3639⟩,⟨Z566,(R u63 (R u27 Z1566 27) 63),Z2643,Z3932⟩,⟨Z920,(R u37 Z1880 37),Z2869,Z4043⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1111 85),Z2122,Z3376⟩,⟨(R u1 Z421 1),Z1328,Z2439,Z3696⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R Z1656 u80 80) 96),(R u100 Z2687 100),(R Z3974 u15 15)⟩,⟨(R u27 Z945 27),(R u37 Z1908 37),(R u57 Z2927 57),Z4093⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1166 85),(R Z2218 u108 108),Z3470⟩,⟨Z479,(R u96 Z1432 96),Z2511,Z3820⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1735 u36 36),Z2753,Z3998⟩,⟨Z1001,(R u37 Z1960 37),(R u121 Z2944 121),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
