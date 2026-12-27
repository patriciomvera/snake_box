import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 136904298930391) (lf 3326241)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 53332622934096) (lf 3309947)) (node (lf 846763051944411276) (lf 117111747289221) (lf 15906676909) (lf 126459138850916)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 16980599003) (lf 10847144912193109417990))) (node (node (lf 10000343173) (lf 11879686289) (lf 68725718605909) (lf 3260715)) (node (lf 46731190509587) (lf 16845889723) (lf 1876069) (lf 2064508)) (node (lf 999887088542466190) (lf 127008023109831) (lf 16040911055) (lf 999887088542466190)) (node (lf 26940786647049) (lf 123709085556881) (lf 16980476092) (lf 26940786647049))) (node (node (lf 11208302727) (lf 1482805) (lf 1826911) (lf 3260747)) (node (lf 954848892909928580) (lf 1564735) (lf 56631493189671) (lf 126455112319016)) (node (lf 55528357437477) (lf 181425459019852) (lf 130857723101360) (lf 55528357437477)) (node (lf 1532079) (lf 1744981) (lf 3195139) (lf 1532079))) (node (node (lf 86321394720901) (lf 846777897163456660) (lf 15101321431) (lf 3309923)) (node (lf 1270064576834265106) (lf 4228259873) (lf 128108608659625) (lf 117661971955796)) (node (lf 125906229502117) (lf 15906480269) (lf 137454121795762) (lf 125906229502117)) (node (lf 8707709976289488437388) (lf 52232641372183) (lf 3162391) (lf 8707709976289488437388)))) (node (node (node (lf 1106053) (lf 1450033) (lf 136354476007638) (lf 3260709)) (node (lf 3422724115) (lf 136901614280873) (lf 123709622460577) (lf 117657408552976)) (node (lf 10805764239) (lf 125358017388676) (lf 139104127590605) (lf 138553901154406)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 16846119099) (lf 127005875314855))) (node (node (lf 13221601413) (lf 3959857203) (lf 68725987057749) (lf 3326257)) (node (lf 46732801187861) (lf 103916399665309) (lf 59380406698020) (lf 100066027552796)) (node (lf 1318945) (lf 117661570228358) (lf 16040714415) (lf 1318945)) (node (lf 26391030824968) (lf 5839167571) (lf 69826438225983) (lf 26391030824968))) (node (node (lf 11208417415) (lf 29140413874196) (lf 69825498701911) (lf 3211601)) (node (lf 1252030384766599174) (lf 8523341879) (lf 56631426072614) (lf 123157382692916)) (node (lf 29140078338053) (lf 14631420108) (lf 1007699) (lf 29140078338053)) (node (lf 7315267629) (lf 50583239802948) (lf 3260675) (lf 7315267629))) (node (node (lf 95118293049477) (lf 34638307581975) (lf 140202699612375) (lf 3244397)) (node (lf 12550627475) (lf 393248) (lf 16712016101) (lf 136353669906516)) (node (lf 1026915284316102788) (lf 6376005711) (lf 16711876792) (lf 1026915284316102788)) (node (lf 7449485359) (lf 51682885550102) (lf 3293463) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 3288702993) (lf 6376087635) (lf 3211559)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 123709957996704) (lf 1474612)) (node (lf 10403111055) (lf 6912860231) (lf 1957999) (lf 10403111055)) (node (lf 127005875298439) (lf 5436448785) (lf 68727664902236) (lf 127005875298439))) (node (node (lf 1105927) (lf 3959840787) (lf 68725987057693) (lf 3350935)) (node (lf 99516339626131) (lf 139100905971885) (lf 130307497435301) (lf 126454307012636)) (node (lf 1297089471455658000) (lf 5436383241) (lf 140203773255855) (lf 1297089471455658000)) (node (lf 8560118009301034123400) (lf 5839151123) (lf 69826371108926) (lf 8560118009301034123400))) (node (node (lf 1140924423) (lf 103916265447589) (lf 12913153249393756520526) (lf 3277149)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 131407143297191) (lf 139650057355316)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 679987) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 119311307415701) (lf 3350935) (lf 12685025453))) (node (node (lf 9731956871) (lf 34088551759894) (lf 14967038159) (lf 3244399)) (node (lf 51129505521685) (lf 5167947781) (lf 1117020816129425576) (lf 125358687682646)) (node (lf 56628003282983) (lf 5302181903) (lf 8523849851) (lf 56628003282983)) (node (lf 4228243471) (lf 122609976533143) (lf 3277083) (lf 4228243471)))) (node (node (node (lf 2483200005) (lf 11879702697) (lf 1126021967331868826) (lf 3326247)) (node (lf 14161240211) (lf 12819341499) (lf 6913040483) (lf 1835104)) (node (lf 12819030159) (lf 6912794631) (lf 1648386740300070990) (lf 12819030159)) (node (lf 1384489) (lf 15101206735) (lf 16980590828) (lf 1384489))) (node (node (lf 2617434119) (lf 12148170899) (lf 68725718491165) (lf 3211591)) (node (lf 117108525670533) (lf 1135011022429913260) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 123705863938193) (lf 5369266184) (lf 15906709681) (lf 123705863938193)) (node (lf 483375) (lf 14295916691) (lf 140203706269886) (lf 483375))) (node (node (lf 9740061023700435124228) (lf 846777897163571364) (lf 140202833862875) (lf 3318163)) (node (lf 14429905047) (lf 12819292335) (lf 1071984270166769830) (lf 125356540198966)) (node (lf 99517145063557) (lf 14027432133) (lf 2056371) (lf 99517145063557)) (node (lf 15906218149) (lf 117112082825364) (lf 3227925) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 855785096552530086) (lf 53332690051153) (lf 3342703)) (node (lf 6936696433977169445004) (lf 55531042086981) (lf 1639370194458083372) (lf 125359358771296)) (node (lf 56628540203047) (lf 14027448519) (lf 8523833403) (lf 56628540203047)) (node (lf 12819243183) (lf 999917878962077846) (lf 3211553) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 136904298930389) (lf 3178789)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 53332622934048) (lf 3342715)) (node (lf 846764701413179532) (lf 125907840311429) (lf 16980484301) (lf 138553766936676)) (node (lf 100617059377319) (lf 13893165199) (lf 16980598971) (lf 100617059377319))) (node (node (lf 11074084997) (lf 11879653521) (lf 51133398294557) (lf 3309867)) (node (lf 46732801122323) (lf 12550824091) (lf 59930162520101) (lf 2080894)) (node (lf 999903581619568790) (lf 118211393151111) (lf 16040911023) (lf 999903581619568790)) (node (lf 26391030841380) (lf 14027432081) (lf 2089087) (lf 26391030841380))) (node (node (lf 13355786375) (lf 29140480991253) (lf 53332690034775) (lf 3293515)) (node (lf 1237015) (lf 4228341815) (lf 61029808136231) (lf 138549740404776)) (node (lf 29139809902597) (lf 1695949) (lf 130857454665904) (lf 29139809902597)) (node (lf 12483674284) (lf 51132995625029) (lf 3219847) (lf 12483674284))) (node (node (lf 95117487743109) (lf 1499191) (lf 140202833862863) (lf 3342691)) (node (lf 10537361555) (lf 507952) (lf 16712016103) (lf 123159530176596)) (node (lf 125905692565637) (lf 1062963875027648652) (lf 2039929) (lf 125905692565637)) (node (lf 1433647) (lf 51682885648454) (lf 3211543) (lf 1433647)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 136354476007636) (lf 3309861)) (node (lf 5570207763) (lf 101717040857256) (lf 123709958062288) (lf 139647641436176)) (node (lf 12819112087) (lf 125358554259588) (lf 139104127590573) (lf 139653412798566)) (node (lf 100617059360903) (lf 1712209) (lf 1144052860663316666) (lf 100617059360903))) (node (node (lf 11074183301) (lf 3557187603) (lf 53332555767837) (lf 3227955)) (node (lf 46732801122309) (lf 139100906021045) (lf 55531914428452) (lf 116558702215196)) (node (lf 2214830097) (lf 126457663250566) (lf 140203773452495) (lf 2214830097)) (node (lf 101716168335525) (lf 6107603027) (lf 69827176546398) (lf 101716168335525))) (node (node (lf 13355901063) (lf 3557064724) (lf 69825498701903) (lf 3293521)) (node (lf 1252047976952643590) (lf 8523341871) (lf 60480052314150) (lf 125356405981236)) (node (lf 55528894341157) (lf 1679437) (lf 1007667) (lf 55528894341157)) (node (lf 3020201997) (lf 50583239802900) (lf 3293443) (lf 3020201997))) (node (node (lf 112711552966797) (lf 34088551858214) (lf 14967070935) (lf 3309933)) (node (lf 14698373275) (lf 1613893) (lf 15638241449) (lf 138552693194836)) (node (lf 1368103) (lf 7449747535) (lf 136904768684216) (lf 1368103)) (node (lf 4228243495) (lf 119311441748167) (lf 3326231) (lf 4228243495)))) (node (node (node (lf 1409359877) (lf 3288670225) (lf 8255168603) (lf 3227943)) (node (lf 10134659219) (lf 4228341787) (lf 1013431976446263456) (lf 1490998)) (node (lf 12819062935) (lf 5302181895) (lf 69826438291535) (lf 12819062935)) (node (lf 819750800968704134) (lf 53331750395921) (lf 8389607532) (lf 819750800968704134))) (node (node (lf 1543577607) (lf 11289668611578937106450) (lf 68725718556749) (lf 3227973)) (node (lf 117108525670547) (lf 139100905971869) (lf 1062977070778040516) (lf 136349911810076)) (node (lf 10805813393) (lf 5369282628) (lf 1144045712428351662) (lf 10805813393)) (node (lf 8560118009301034107016) (lf 12470404365078758055954) (lf 140204511707358) (lf 8560118009301034107016))) (node (node (lf 2751537159) (lf 103916265447573) (lf 12913288357932669026382) (lf 3342685)) (node (lf 118209782145171) (lf 12819325111) (lf 1071984270166999238) (lf 116560447045686)) (node (lf 10773348927599370608644) (lf 6241755205) (lf 67076786634802) (lf 10773348927599370608644)) (node (lf 15906250925) (lf 118761551708356) (lf 3178761) (lf 15906250925))) (node (node (lf 11745239183) (lf 101717107957927) (lf 17114587351) (lf 3260783)) (node (lf 144131132739452940) (lf 6778691653) (lf 1941613) (lf 126458199326806)) (node (lf 30239321546759) (lf 7449862223) (lf 8389615707) (lf 30239321546759)) (node (lf 7449600047) (lf 999917878962176198) (lf 3293467) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 11879702673) (lf 53332555817045) (lf 3162411)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 194620404039779) (lf 1867876)) (node (lf 14966513807) (lf 56630687948871) (lf 1648378493358686254) (lf 14966513807)) (node (lf 26940786663461) (lf 123709085573265) (lf 139105000063164) (lf 26940786663461))) (node (node (lf 4764917767) (lf 12550856883) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 117110136348821) (lf 1135011022429913244) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 123156108116112) (lf 647245) (lf 130857723298000) (lf 123156108116112)) (node (lf 163831125229612) (lf 14698602707) (lf 1148555359906676926) (lf 163831125229612))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 15101321435) (lf 3342687)) (node (lf 118209782145159) (lf 140200551833775) (lf 1071983720075411622) (lf 126456051843126)) (node (lf 125906229469349) (lf 15906513101) (lf 1859795) (lf 125906229469349)) (node (lf 12684992653) (lf 118761551593620) (lf 3277077) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 855785096552530070) (lf 53332690051105) (lf 3252619)) (node (lf 720662262378037388) (lf 55531042021381) (lf 1639378441399271468) (lf 126458870415456)) (node (lf 56628540137479) (lf 14966989007) (lf 8255135803) (lf 56628540137479)) (node (lf 12819226791) (lf 999917328870719638) (lf 3244321) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 123159866687700) (lf 3195173)) (node (lf 1204243) (lf 136901614297269) (lf 53332622835744) (lf 1179664)) (node (lf 10805797015) (lf 125908377182341) (lf 16980484269) (lf 139653278580836)) (node (lf 127005338443943) (lf 16040845519) (lf 17114816731) (lf 127005338443943))) (node (node (lf 13221568645) (lf 1466419) (lf 68725718605853) (lf 3326251)) (node (lf 29139004465157) (lf 16845856923) (lf 59930162274341) (lf 92369446043676)) (node (lf 999903581619568782) (lf 127007486173319) (lf 17114718415) (lf 999903581619568782)) (node (lf 22542538801160) (lf 15101206673) (lf 69827243663455) (lf 22542538801160))) (node (node (lf 11208351879) (lf 3557179428) (lf 69825498701915) (lf 3342667)) (node (lf 47832446984211) (lf 8523341883) (lf 60480052543558) (lf 139649252048936)) (node (lf 55528894308389) (lf 1794253) (lf 129757943038128) (lf 55528894308389)) (node (lf 1417261) (lf 51132995624981) (lf 3227907) (lf 1417261))) (node (node (lf 95118293082253) (lf 34638307680295) (lf 15101321423) (lf 3178861)) (node (lf 12550643867) (lf 507936) (lf 15638257833) (lf 125358553464916)) (node (lf 125906229436549) (lf 1695823) (lf 16712007896) (lf 125906229436549)) (node (lf 3288719399) (lf 51682885648406) (lf 3227927) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 3288719377) (lf 6376104027) (lf 3326245)) (node (lf 1812127763) (lf 136351858475176) (lf 1013431976446263456) (lf 1277980)) (node (lf 14966595735) (lf 1630279) (lf 139104127393965) (lf 139654620758136)) (node (lf 127005875364007) (lf 6510223439) (lf 2072701) (lf 127005875364007))) (node (node (lf 13221666949) (lf 3959873587) (lf 68725987057741) (lf 3277119)) (node (lf 10182836931262867980292) (lf 139100906021021) (lf 59380406452260) (lf 117658213859356)) (node (lf 6509830173) (lf 5436399685) (lf 140203773452463) (lf 6509830173)) (node (lf 101716705222823) (lf 5704933395) (lf 69827176546366) (lf 101716705222823))) (node (node (lf 13356032135) (lf 103916265447603) (lf 69825364451415) (lf 3277139)) (node (lf 1252047979033059334) (lf 69823216705591) (lf 128108608413863) (lf 126455917625396)) (node (lf 55528894275589) (lf 5436448837) (lf 811091) (lf 55528894275589)) (node (lf 7315234853) (lf 46734747664404) (lf 3318163) (lf 7315234853))) (node (node (lf 918828891648401540) (lf 34088551858198) (lf 17114587355) (lf 3342701)) (node (lf 1286173) (lf 5704884293) (lf 136904835899561) (lf 139652204838996)) (node (lf 30239724216359) (lf 6375989319) (lf 136904768684216) (lf 30239724216359)) (node (lf 3154436111) (lf 122610110881991) (lf 3162395) (lf 3154436111)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 14967070931) (lf 3260711)) (node (lf 14161191059) (lf 8254906427) (lf 123709555343520) (lf 1736788)) (node (lf 14966546583) (lf 6912925767) (lf 69826438291503) (lf 14966546583)) (node (lf 1035923583082487942) (lf 6510223377) (lf 8389607516) (lf 1035923583082487942))) (node (node (lf 2617319431) (lf 12282405043) (lf 51132995575837) (lf 3293509)) (node (lf 117110136283283) (lf 139100905906333) (lf 1062977070778040484) (lf 139648446742556)) (node (lf 15100813469) (lf 4698177544) (lf 16040960209) (lf 15100813469)) (node (lf 385069) (lf 14430150867) (lf 140204511707326) (lf 385069))) (node (node (lf 2751537157) (lf 101716973625493) (lf 12913288357382577635406) (lf 3211615)) (node (lf 12282159239) (lf 140200551866551) (lf 1071984270166999206) (lf 117659958689846)) (node (lf 99517413531813) (lf 7315497029) (lf 2056419) (lf 99517413531813)) (node (lf 12684992677) (lf 118761551708308) (lf 3211529) (lf 12684992677))) (node (node (lf 13892722831) (lf 105015777091751) (lf 17114587343) (lf 3285391)) (node (lf 103914386186381) (lf 5704818693) (lf 68726792429645) (lf 136353804124246)) (node (lf 56628540153895) (lf 7449731087) (lf 8389615675) (lf 56628540153895)) (node (lf 4058562945784431820814) (lf 999917878962176150) (lf 3326235) (lf 4058562945784431820814)))) (node (node (node (lf 4630814725) (lf 97318390276241) (lf 68725987057755) (lf 3195179)) (node (lf 1220629) (lf 16845873339) (lf 15504023779) (lf 1884262)) (node (lf 14966841495) (lf 56630687883271) (lf 1648386740299874350) (lf 14966841495)) (node (lf 22542605918217) (lf 14027448465) (lf 16980590780) (lf 22542605918217))) (node (node (lf 4765048839) (lf 12282388627) (lf 105181121531399715726917660) (lf 3195211)) (node (lf 117110136283269) (lf 1135011022429847708) (lf 1892455) (lf 123156577386536)) (node (lf 1351717) (lf 745549) (lf 130857723297968) (lf 1351717)) (node (lf 1433773) (lf 14430134419) (lf 3162371) (lf 1433773))) (node (node (lf 92918464454789) (lf 828761849185206420) (lf 123710025162959) (lf 3162467)) (node (lf 1270064574820999186) (lf 17114325175) (lf 15638257893) (lf 138550679928886)) (node (lf 125905424130181) (lf 15906480325) (lf 1859763) (lf 125905424130181)) (node (lf 15906349229) (lf 1761367) (lf 3293461) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 53332689952801) (lf 3187075)) (node (lf 846764701413228692) (lf 11953940565911115702276) (lf 16980484325) (lf 138553498501216)) (node (lf 10846928735012546469894) (lf 16040730831) (lf 13946306041455445753914) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 123709622509781) (lf 3277089) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 8781505959783715618958) (lf 136354006221012) (lf 3227941)) (node (lf 1543675923) (lf 136901614297257) (lf 53332488618016) (lf 98965710602256)) (node (lf 12819112091) (lf 116561924366468) (lf 15906480301) (lf 136354877866086)) (node (lf 100616656707719) (lf 16040714383) (lf 17114816699) (lf 100616656707719))) (node (node (lf 11074117765) (lf 3691421747) (lf 53332555767885) (lf 3244337)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 59380406698052) (lf 98966515908636)) (node (lf 999903581619536014) (lf 127008023044231) (lf 17114718383) (lf 999903581619536014)) (node (lf 26391030841352) (lf 1728595) (lf 69827243532351) (lf 26391030841352))) (node (node (lf 13355835527) (lf 3557179412) (lf 53332690001999) (lf 3178833)) (node (lf 47832446984199) (lf 4228309039) (lf 60480052543526) (lf 100067638165556)) (node (lf 55528088969221) (lf 1794255) (lf 1007715) (lf 55528088969221)) (node (lf 3288703013) (lf 51132995510293) (lf 3252619) (lf 3288703013))) (node (node (lf 112710479126669) (lf 30239992635415) (lf 17114603743) (lf 3195245)) (node (lf 14698127515) (lf 4161142816) (lf 136904835915945) (lf 126458065109076)) (node (lf 810742502202318980) (lf 5436465223) (lf 16712007864) (lf 810742502202318980)) (node (lf 4228259887) (lf 47834259308566) (lf 3277079) (lf 4228259887)))) (node (node (node (lf 9798992004) (lf 3288703017) (lf 8255152219) (lf 3162407)) (node (lf 3422740499) (lf 136351858458792) (lf 123709958062240) (lf 1376296)) (node (lf 14966841505) (lf 5839118407) (lf 1135037413527748780) (lf 139654889193596)) (node (lf 127005338427527) (lf 6510223437) (lf 68727732019293) (lf 127005338427527))) (node (node (lf 13221798021) (lf 3691405331) (lf 53332555702301) (lf 3309887)) (node (lf 10182981046450943836164) (lf 103915996946589) (lf 128108474179749) (lf 125354795368476)) (node (lf 6509830161) (lf 4765294601) (lf 131407143362735) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 69827176415294) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 103915996995749) (lf 69825364418639) (lf 3178845)) (node (lf 12282159251) (lf 69823216672815) (lf 127008828350631) (lf 138550545711156)) (node (lf 10773132750418941878276) (lf 6241787981) (lf 811059) (lf 10773132750418941878276)) (node (lf 11879686309) (lf 50583239688212) (lf 3326211) (lf 11879686309))) (node (node (lf 918828892453707908) (lf 30239925518358) (lf 140202699579599) (lf 3211631)) (node (lf 51129505521691) (lf 6778626117) (lf 16712016041) (lf 123159664394326)) (node (lf 25841275035655) (lf 7449731143) (lf 2056315) (lf 25841275035655)) (node (lf 7449468967) (lf 119311441649815) (lf 3195163) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 14698569883) (lf 3309863)) (node (lf 14161207443) (lf 549473243359494170) (lf 1859683) (lf 1753174)) (node (lf 14966841499) (lf 5839052807) (lf 69826438094895) (lf 14966841499)) (node (lf 1035927981531652230) (lf 12396644407632502292496) (lf 8389492828) (lf 1035927981531652230))) (node (node (lf 4764803079) (lf 12550840499) (lf 68725718556701) (lf 3342661)) (node (lf 99516339626117) (lf 851282596235411612) (lf 1044961022799544484) (lf 98967321215016)) (node (lf 15100813457) (lf 5369282568) (lf 15906709713) (lf 15100813457)) (node (lf 483373) (lf 14698586323) (lf 140204511576254) (lf 483373))) (node (node (lf 2751602697) (lf 103915996881045) (lf 123710025195735) (lf 3277151)) (node (lf 14429642887) (lf 17114325179) (lf 1044962122311188646) (lf 123157516910646)) (node (lf 125905692598437) (lf 7315628109) (lf 2056403) (lf 125905692598437)) (node (lf 11611185293) (lf 972894631594852500) (lf 3178773) (lf 11611185293))) (node (node (lf 927837190414786694) (lf 101717107859607) (lf 1843297) (lf 3309935)) (node (lf 103914654638229) (lf 6778560517) (lf 68726792429613) (lf 139652339056726)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 8523833435) (lf 56627600613383)) (node (lf 11879702695) (lf 972895731106496662) (lf 3178785) (lf 11879702695)))) (node (node (node (lf 9463472261) (lf 11879686313) (lf 53332555816989) (lf 3244331)) (node (lf 29139004465171) (lf 12819325083) (lf 15436906723) (lf 2031736)) (node (lf 855771900466610318) (lf 12027736550504854511622) (lf 17114718439) (lf 855771900466610318)) (node (lf 26940786663433) (lf 15101206733) (lf 139105000063164) (lf 26940786663433))) (node (node (lf 9597689991) (lf 12550824083) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 810733704834072708) (lf 1135011022027194524) (lf 61029808365607) (lf 125355600674856)) (node (lf 29140078370853) (lf 745551) (lf 1071986469257216176) (lf 29140078370853)) (node (lf 1532077) (lf 981902380739747986) (lf 3187075) (lf 1532077))) (node (node (lf 92368171745412) (lf 846776247694688404) (lf 140202833862871) (lf 3228003)) (node (lf 1270064576834273307) (lf 17114325167) (lf 136904835916005) (lf 139650191573046)) (node (lf 99517413499013) (lf 13758931085) (lf 1728691) (lf 99517413499013)) (node (lf 15906218125) (lf 52232641470487) (lf 3326229) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 855785096552431766) (lf 53332555735073) (lf 3219847)) (node (lf 846764701413228684) (lf 125908377247941) (lf 15906676941) (lf 139653010145376)) (node (lf 10847144907794660253702) (lf 14966972615) (lf 17114833147) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 136903762043093) (lf 3293473) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8a388c31507c5 0x982389c31b088e 0x1c5605b815f055e 0x16ba38bc23504f5) (w 0xea41f247198ae2 0x7540eb80f88e37 0x16442a483c88e3b 0x1c862a485ae8e3f)) (q (w 0x6ec167816d04d5 0x171c301861f02a2 0x1c2de85c50b7e 0x1c962ae84d48e47) (w 0xc22393c5570b65 0xf4c1ea84fd005a 0x1ca61db85810b32 0x16bc395c54b04d9))) (q (q (w 0x1cbe2a883e48e5b 0x1cc62cc855707a9 0x1662399c22704d9 0xea41e547358afe) (w 0x38c05880f88e6f 0x185633a86148e73 0x1cee37584fd0dc9 0xf8a39ec4990989)) (q (w 0x149c103473f8752 0x1d0e27e87348e83 0x1b0e36286c30d7e 0x16723a2c67f0c79) (w 0xac42ce47478afe 0xb7c0e147498afe 0x1d3616e827e8e97 0x9ea3a7c54d0955)))) (q (q (q (w 0x11841fa475185ba 0x1d562a485aa8ea7 0x15fc2cd475787c6 0x1d6e11a87508eb3) (w 0x17ba3aec2c90b5d 0x178c06445ef8cfe 0x1d860aa81c28ebf 0x7b60f881ed04d5)) (q (w 0x16820f8c2270491 0x17342f4476389fa 0x188c32c86428b9b 0x9f22f4c1bb0682) (w 0x8e412d4765830e 0x3a3b4c0b50ecf 0xdd43ab476b816a 0x1744312437186e2))) (q (q (w 0xed41ea43758376 0x1d5e2a784aa8c4b 0xb9a3b6c2b30b39 0x19ec2f2476f8582) (w 0x17ae2e885ea8bcb 0x16823b8c1cf0385 0xacc12d47738a06 0x1dde0c1827e8eeb)) (q (w 0x1a8216ac2d50385 0xa242b347798852 0x1df62bb85ae8ef7 0x10623bfc55f04f9) (w 0x15441e647818b02 0x188e31181ba8f07 0x1daa3bac2350ee9 0x5141254785817a))))) (q (q (q (q (w 0x1e2603080788f0f 0x16523c5c12905d1 0xa14349478d8ae2 0x15bc2ca478f8d22) (w 0x1e4e164826a8f23 0x15823cac1450489 0x154412347978b12 0x1e6e22483e28f33)) (q (w 0x3a3cec4310b29 0x1d14337479f8126 0x1e8e28d87a18682 0x1d723d2c2c104d5) (w 0x1e9e22487930a96 0x49a3d4c4cd0ac9 0x9d42a182090f16 0x5ac3d3869304ee))) (q (q (w 0x1eb6113826a8f57 0x64c14487af8d22 0xb0413a81fb0d26 0x5ac3d586a30b72) (w 0x1ec62bf85b28f57 0x17123d9c0570d09 0x1c30f87b58cf6 0x1ee615881c28f6f)) (q (w 0x1ee23ddc1450345 0xbac19947b98556 0x1c3da863e8f7b 0xb2c28d47b58682) (w 0x170c3af47bf8b56 0x121a2e1c0070b82 0x964348475f8862 0x1f0e067800e8f83)))) (q (q (q (w 0x164a3e2c2270489 0x9723e3c4a70a8e 0x1eac2b347c9846a 0xca41c1837906fe) (w 0x1343d483ff0d2e 0xf223d4c4d1099a 0x1f2e34d87ab85e6 0x10623e6c057066d)) (q (w 0x142425947cf81ce 0x1f4617582f30d36 0x1eb23e9c5090969 0x89c13747d58592) (w 0x1f662a7826a8faf 0xab615682b50385 0x173a3edc1450955 0x8e404d45cf8ba2))) (q (q (w 0xf242a684a68ba3 0xb4c0ea81c28fbb 0x8d438b825d04b6 0x2dc058800e8fbf) (w 0x1f8e11d85608fc3 0x1a543f2c4290b29 0x1fa62b887e48fcf 0x1dd23b3c0b10ecd)) (q (w 0x8ec0e147eb8162 0x1fbe05b87748fdb 0x16423f8c7e90d41 0x5ac3ea47f38ae2) (w 0x10ac05483ca8feb 0xd2428681c28fef 0x16842ce85810b06 0x10142b247f9855a)))))) (q (q (q (q (q (w 0xf7426684770ff7 0x13cc29e47fd8f52 0x1a5421485710b22 0x1584126859c8fff) (w 0x15441e4424d8b02 0x9341a487d10f26 0x20062a5826a849b 0x1f4428484a70d35)) (q (w 0x13cc3c983490a9e 0xacc3b685a10b02 0x1a84126842b0d1a 0xa240c981f70ffe) (w 0x5ac348878f050a 0x1a5426784d1009a 0x15941f583210f52 0x13342b387fd0d2e))) (q (q (w 0x1642126c6a30fea 0xd242c086a10852 0x150c29e835b09e6 0x82417447d18ade) (w 0x1a5426887d10feb 0x9cc2b083210f52 0x13342b283eb0ace 0x1f4626787fd0d2e)) (q (w 0x1fe407380e50b15 0x4a4096868d0246 0x9d413985610fa2 0xfb41268693031a) (w 0x15942b383eb07de 0x1a5c19084cf099a 0x15242ca424d8ffa 0xfb43c885b284e7)))) (q (q (q (w 0x9342148477080a 0x159426887a90d2a 0xa2434843eb899a 0x110439f8696899f) (w 0x15fc2b285b307da 0xfac350458b861a 0x1ea434a824d0b16 0xd22126c4d1099a)) (q (w 0x150c29e83790a0e 0x150c0e9853a87d7 0x16e41f685648b17 0x1e461ff856487db) (w 0x1ea629d858b0a1d 0x1f462dc837f0651 0xf3a3fcc5870385 0x171400347fd85e6))) (q (q (w 0xd6c28745c58b8e 0x48a2e3c53d0a86 0x11dc20247ff81ca 0xeec3cb48038782) (w 0x20161ba86788f2f 0x1642403c2f30db1 0x1fb413d480986aa 0x962405c18d0fdb)) (q (w 0x6140e1480d846a 0x204616085ac901f 0x20323dbc7b70375 0xa143e4481382c2) (w 0x205e2a58246902b 0xd0230fc61f0375 0xaa40e1463f8c7e 0x9cc1e44819855e))))) (q (q (q (q (w 0x161423687ce9037 0x207e0ea825a903b 0x2032410c06503c1 0x3941534823850a) (w 0x209e1428716904b 0xf32414c50b0969 0x152c2d7482b85d6 0x109c1e4482d8f26)) (q (w 0x16fc2de8006905f 0x16fe21584828b7b 0x16ea418c0c307d1 0x15fc2da483385ba) (w 0x146c1628804906b 0x20de2d585af03e6 0x12da41cc09d07a9 0x15441f3483b860a))) (q (q (w 0x20fe0a281a4907b 0x1652420c06500fd 0x211612388438a96 0x9ea2f6c67d0bd9) (w 0x88403f4847844a 0x1aec22486c49093 0xee411e85608d77 0x2cc071809a9097)) (q (w 0x213e16b85ba909b 0x91a428c0e701f9 0xed41fa48538152 0xa94151856090ab) (w 0xa9610982e88547 0x1d161a087450ca9 0xa6c15c445588aa 0x213e2c3884e8573)))) (q (q (q (w 0xaf242bc1fd00ed 0x6fc15f485983aa 0x15343cd42bb8576 0x216e2b8875c857f) (w 0xfb43e8485d8892 0x1340c981fb07db 0xb043d786928fa3 0x5ac194837f0b72)) (q (w 0x119c2d947af809a 0x1f443bd87ae90bf 0x15923bdc4d1099a 0x1dec34c87af8802) (w 0xfb23bdc24d099a 0x1334026877b04ea 0xfb6266856709a2 0x1a8a266c2850acd))) (q (q (w 0xbac1ed43ed87da 0x1f461da83d68ef7 0x2186124854f0951 0x14f2431c4370e6d) (w 0x15aa432c54306b6 0x1534262486787fe 0x10042b4486987ce 0x15640e7825890d7)) (q (w 0x2020e9c1d30b36 0x10dc1e5486d80e6 0x21c6201856890df 0x135a439c4e30acd) (w 0x40a43ac4df093a 0x115c1f9487780ca 0xef41fb48798776 0x1d3c1e6487b81a6))))))) (q (q (q (q (q (q (w 0x119c2db487d85e6 0x220624c84c690ff 0x220e2b884370b29 0x6fc11b816904b1) (w 0x12c026827c837f 0x144c28a85e8910b 0x22262a684c8910f 0x652445c49d09a9)) (q (w 0x157c3bf827b03f6 0x223e2a384c4911b 0x124a448c5710b55 0x9f2249c39908ba) (w 0x2162449c16b0186 0x216612e825b0532 0x9e244ac073040d 0x22241f34897831a))) (q (q (w 0x226e18a83e89133 0x98242ac3fd10a9 0x166a44ec0210046 0xc541f3489f89fa) (w 0x1dc60fc87709143 0x16d2451c04309ad 0x173c00348a58aaa 0x229e02b83388b9f)) (q (w 0x132a454c19104f9 0x1cc09348ab862a 0x22be0388080915b 0xaf216ac2db05a9) (w 0x10dc2cb48b18382 0x22d60b2825c9167 0x16d445bc1ff04f1 0x9f245cc57f05b6)))) (q (q (q (w 0x22ee11a871703f6 0x158240fc81f04b9 0x126426448bd853a 0x1f7a460c315117f) (w 0x22e43dc47df9176 0x11403c48b9846a 0x2406048c38082 0x12413c40c1801a)) (q (w 0x21be054886e918b 0x16b2463c49d09a5 0x149c3fc48c98ae2 0x1d2c465c5b90b6e) (w 0x233e28f884f119b 0x12e62cc85550971 0x1fe40e182d70b6d 0x234e179870291a3))) (q (q (w 0x235601381d702d1 0x74a42bc04510ad 0x113c1b841d38562 0x172e2e5800686e3) (w 0x1a2e0c5c1000d 0x186c0dd40078b92 0x186e30e81ba8b93 0x8ca0ddc6210375)) (q (w 0x18ec1a042338c56 0x188631e83408c3b 0xd02315c6410681 0x19141a0463b8c86) (w 0xece32683b28683 0x126a31ec65f0935 0x198424d46418cc6 0x126e32e849a8c87))))) (q (q (q (q (w 0x15f2322c6830af9 0x19f42f0457d8d02 0x183e33e860e8bc3 0x18722e4c67d0b91) (w 0x19f424d461d8cfa 0x181633f86048937 0x1702326c67f0ccd 0x19fc30d45c18cfe)) (q (w 0x188633f86208c37 0x181a2ecc67b0bb1 0x19ec30946078cf6 0x18ce33d86328c27) (w 0x18f2119c67b0465 0x19d4304463d8cf6 0x197633a86728c13 0x6ea003c675000d))) (q (q (w 0x19d431541bb8cea 0x177632c85dc8c57 0x17fa2f9c6590be5 0x196431a45ff8cb2) (w 0x192e32c864a8c6b 0x18ea2e5c6590b95 0x18c4306463b8cb2 0x17d631885f48c1b)) (q (w 0x177a30cc6310c31 0x18c430045df8c62 0x18a631886288c03 0x1ca2318c80b04fd) (w 0x5144304659868a 0x5143ab82448cbf 0x8ac11487b68cc3 0x207c01181688cc7)))) (q (q (q (w 0x62426b466784ba 0x13fc1cf853a8ce7 0x19ee0ee859c8ceb 0x161c40f82bd04b5) (w 0x89c12342bd8ab2 0xe9c17583d68b0f 0x7241aa85e88cfb 0x1b3233fc4a90956)) (q (w 0xc5c2e24681862a 0x1a0e1f283e90762 0x8d4394c15904b9 0x1dfc0c3800e8eaf) (w 0x202e1cc848a8eff 0xf62430c2eb094d 0x230c13e48d785d6 0x14442d648d981b6))) (q (q (w 0x15542b784db11b7 0x237e2bc875c91bb 0x962470c4730f61 0x6fc11b82598056) (w 0x238e46a8102837f 0x23961d683ab0f69 0x15a2473c783048d 0x5dc3db48e987fe)) (q (w 0x15fc2db48eb82e2 0x23be0b581a291db 0x6fe11b81bf04b5 0x372478c4450ef9) (w 0x155c1fb48f3811a 0x23de0ba888091eb 0x1f3a47cc2371049 0x23ee2c0846b0776)))))) (q (q (q (q (q (w 0x26e1de80d10135 0x23f605880e30472 0xf3247fc22f04d9 0x106c1e44901813a) (w 0x241622284829207 0x11cc47649078836 0x242e23483489213 0x1672486c55104d9)) (q (w 0x107c482490f8b06 0x24460e78168920b 0xc22489c35f00dd 0x132248ac35d005e) (w 0x2ec1ea491782ea 0x246e05e83d49233 0x1e248ec17304dd 0xc2248fc07100ca))) (q (q (w 0x40c1ec835f0052 0x15d42ca49218176 0x79c0f485ac9247 0x79c0f485b0924b) (w 0x97c11a828c924f 0x199427d492984c2 0x2004492492b8c3a 0x12b2400c1e703ca)) (q (w 0x1874323492d8036 0x13ee0e484fa8c8f 0x23b244ac2d91129 0x8cc30f492f85ba) (w 0x153c26442338522 0x24c6069800e8523 0x794138493381b6 0xbe43ee493583ce)))) (q (q (q (w 0xec264493789ea 0x7a40f288809273 0xdb41b984c49277 0x24e601c8938927b) (w 0x150a49fc4730b6d 0x126425349418a3e 0x24b60a3892c9287 0x25161a983570959)) (q (w 0x251e12f85590b39 0x13ec4a4c3750cd9 0xb142bc85ae9297 0x253e1ab84a6929b) (w 0xf624a8c4991271 0x13cc2cc4953876a 0x255e27b84ac92ab 0x12144acc36b0b55))) (q (q (w 0x13dc2c9495b8896 0x257e16282e492bb 0x25862c784a30aa5 0x3a4b1c38d066d) (w 0xf142a94965805e 0x25a600c81a492cf 0xf624b5c1c90b2d 0x24a24b6c3b50176)) (q (w 0xb042d748e391c6 0x25be06c82809253 0x1f724b8c13d0959 0x146a4b9c34d06a2) (w 0x112c2d749758ce2 0x25e62bc85ac92ef 0x1d624bdc5250f61 0xe7403f497d8a0a))))) (q (q (q (q (w 0x1444408497f80ea 0x148419083889023 0x26062388075073a 0x260e1a683510e3d) (w 0x261631d866b09f1 0x188a4c3c6790a35 0x13524c4c20b041e 0xb924c5c523031a)) (q (w 0x18b4168498d85a2 0x26462aa85ba931f 0x15fc3a482d50b6d 0x26561da83fa9327) (w 0xf224cbc94d0bd1 0x160c2cf49998756 0x267624c84aa9337 0x126447b836f0991))) (q (q (w 0x14442d5499f82ea 0x30c18683f89343 0x134c0ff81c29347 0x14142aa858309ae) (w 0xf524d2c5a10b3a 0x80c46849a7816a 0x26a63a488ed0f62 0x166a4d5c52309b1)) (q (w 0x70c3dc89ad8a0a 0xf5c1758334935f 0x255e0a0895687af 0x69a3a7c74f0791) (w 0x155426a49b182de 0x26ce271851f0b66 0x26d62d9855509a5 0x138c4d9851f049a)))) (q (q (q (w 0x26de16f88ca9367 0x18ea4dcc2af1032 0x18fa4ddc44b088a 0x240a4dec44b088a) (w 0xffc1ea49038756 0xacc3b949bf876a 0x270e06c87509383 0xe042dd49c5846a)) (q (w 0xe4e1c98486938f 0x1b724e4c4310905 0x235407c49cb8852 0x86c03f49cd84be) (w 0x1cb6164872c939f 0x135c26981ff0325 0x96612c825a93a3 0x40a3d4c5250f51))) (q (q (w 0x140c39a49d380ce 0x86c039807e93ab 0x149c16f85b493af 0x225e16c889693b3) (w 0x276e05d881904b5 0x97a4eec07100f1 0x12124efc8d50abe 0x27861c6833306da)) (q (w 0x129a4f1c93b05cd 0x70a4f2c2ef09ea 0xc224f3c21f0432 0x126449e49e986ba) (w 0x27b649e848493d7 0x19aa4f7c9e108a9 0x65c0d749f18c6a 0xb1c0bc826a93e7)))))))) (q (q (q (q (q (q (q (w 0x27de0bd826e93eb 0x27e61b583670989 0x19bc28e49ed93da 0x20400f807e93f7) (w 0x27fe10882e893fb 0x165a500c18304f1 0x11a41f94a0389e6 0x281e0e6814e940b)) (q (w 0x151c2dd8511098d 0x1352504c5950ade 0x168c26983ed87da 0x28361ca84849417) (w 0x1fc040801f00dd 0x1be09685be803f 0x48c090820100ed 0xf8a03bc34708b6))) (q (q (w 0x13f42cc42018882 0x28461bc8328941f 0x228a509c2f30669 0x13cc25348a38082) (w 0x285e0c5827e942b 0x28661fa837f0655 0x207c0b44a1b87ee 0x1940414a1d84ba)) (q (w 0x2886285859e943f 0x12d2511c8890e21 0x1352512c50102c2 0x12d2126c4d3049a) (w 0x13a42b34a27893a 0x137c24e84b29453 0x1cc0fb80789457 0x22de10188b6945b)))) (q (q (q (w 0x33c517c0d5001d 0x28ce1da83f69463 0x231611a88c5104d 0x93251ac0490329) (w 0x159a51bc4df093a 0x7344954a3989be 0xdc61b883769477 0xdde0a786070c7d)) (q (w 0x126451ec2f30955 0x18961fe8624947f 0x22d2409c2af1025 0x36c5194a41816e) (w 0x291606a827c9487 0x3ea523c4990951 0xba2086c10d022a 0x10441e5411592d6))) (q (q (w 0x12742b0496b881a 0xf4c01683d49493 0x96c11c89649497 0x16e211cc3d904c2) (w 0x8140934a4d8a4e 0xe9424842058b72 0x294628f85b2949f 0x1494529c4630b71)) (q (w 0x295e0ec816694ab 0x16e252cc4b107b1 0x11d42dc4a5b88ce 0x15fc3b64a5d8a4a) (w 0x29862bf89d894bf 0x21fe2bf82df10fd 0xfde1fa837f07ed 0x1d4a531c3ff07e9))))) (q (q (q (q (w 0x84c17347538802 0x299e271856494cb 0x1592534c2c90b59 0x12c1fa4a6b89be) (w 0xed41ff8a6d87e6 0x29c606b83fa94df 0x123a539c4fd0969 0xb241364a75826a)) (q (w 0x94425a4a77844e 0x29ee232848a94f3 0x29f627e85030611 0xfea3d3c1750f4d) (w 0x89c2a94a7f8646 0x2a0e1dc83d49503 0x1e02542c4fd1335 0xb24171478188ae))) (q (q (w 0x11642c28418950f 0x2a2e2b885529513 0x20a546c3bb14d9 0x1d8a547c3a300ce) (w 0xacc44f4a918566 0x14a429e4a938afe 0x2a5e09682e4952b 0xfca54cc5250a85)) (q (w 0x10a41e44a9b8656 0x2a7e1dd83f4953b 0x295e25b8a570965 0x1472550c2dd0501) (w 0x25542534aa383de 0x2a96026832a92ab 0x9f2553c2130351 0x144441a4aa98312)))) (q (q (q (w 0x25ee231897a9557 0x59a556c6130301 0x192c30b4aaf83ae 0xa0c12d464b872e) (w 0xa0c0ad87c89563 0xd0c1cc87a89567 0x206416b88f88f53 0x86c47cc1c30ff2)) (q (w 0x21c3db4ab58442 0x9ac4fa826f0586 0x148c10c853c956f 0x6c255cc5a1055a) (w 0xf9a0d8c1850432 0x10341a04abb8752 0x147c26c4abd86ae 0xb3416785e8957f))) (q (q (w 0x2b0e20185649583 0x754562c02f02cd 0x155425a8ac78966 0x2b2627e87630b32) (w 0x131426481ef02f9 0x2b3624e86729597 0x8d414280bb04b9 0x70c156899a959f)) (q (w 0x28c05585ce9337 0x2b4e214881a95a3 0x20d23c0c3bb0f01 0xa640e14ad585aa) (w 0x2b5e2ce859903ba 0x2812331c663048d 0xcb42404a058776 0x8ac00e85c295b3)))))) (q (q (q (q (q (w 0xf1c123824b044e 0x2b362708acc95b7 0x181c063891d02a1 0x2476311861f0b96) (w 0x2b7612281cd0b2d 0x31c137803d07cd 0x2b861d488a095bf 0x1d92394c0bd0e51)) (q (w 0xb6413f476581b6 0x222e0c6888a95c7 0xf92572c4f30951 0x157c12e47558eaa) (w 0x2ba60b0882895cf 0x20d2575c1990519 0xd541994aed8a3e 0x144422085b895df))) (q (q (w 0x2bce1ae830695e3 0x16ec57ac55707f5 0x2be62ab83f495ef 0x2bee2b884490b55) (w 0x164a57ec4290e6d 0x10dc3d54aff89f2 0x2c0e1ca84869603 0x14724d5c1851355)) (q (w 0xe0419447a18f42 0x282e28f8a0a960b 0x1dea583c55707b1 0x8ec412477b813a) (w 0x282e2718a0a904b 0x14f42a2837d0a65 0x2c2e01783069613 0x2c36281839f0a89)))) (q (q (q (w 0x2312587c56f0b6d 0xed453148c5850a 0x2c46141875694c7 0x26aa0d8c4e50361) (w 0x15fc15e49ab89ca 0x24de2198936857b 0x269a55cc4e51571 0xd3c4b949a78772)) (q (w 0x2b262748ac892e7 0x7c24c1c4331305 0x109c1a04b13828a 0x12643ed4b158836) (w 0x251c2ab8a588fb7 0x2ec159859d0b42 0x155c48a83d894b3 0xacc3b689470b42))) (q (q (w 0x5341244b178176 0x2c6e1d487aa9633 0x40a58ec2870acd 0x1db246ac8d5026a) (w 0x13bc2b34b1f8b02 0x2c8e1ae85a09643 0x2c52592c2850ad1 0x2c72593c3cd15a2)) (q (w 0x101c2474b1d89de 0x1f663ec84c69653 0x1312595c1e903ce 0x2cbe24c8b2d862a) (w 0xccc598c3a711ad 0x15fc2b04b3387c6 0x141415885a0966b 0x188432a8452966f))))) (q (q (q (q (w 0x2cee1dd83fa9673 0x2cf6062822f04dd 0x202621988090791 0x2cfe2de85d70159) (w 0xc3c39f8369066d 0x2d0e0e381529683 0x16ea5a2c60302a5 0x31c59f4b478a5a)) (q (w 0x117c1fd4b49818a 0x2d361cf84909697 0xeca5a7c3fd07a5 0x8d455843b38822) (w 0x9ac01c80ca8823 0x4dc0904ab184da 0x1cae39585ac96a3 0x2d4e226844f0bd1))) (q (q (w 0xe6e1d0839b0691 0x120a1d0c55b07b1 0x17a22adc485069e 0xffc34b4b55871a) (w 0x18ac3284b578d3e 0x2d6e18c84c896b3 0x2d762b18b570d29 0x14fa5afcad10681)) (q (w 0x172c3054b618a66 0x184c0be4b6382a2 0xd9c3da417d8c3e 0xba4161898896cb) (w 0x4b44e44b6785ca 0xef406983f49393 0x2dae2ac859896d3 0x10ea5b6c80f09b1)))) (q (q (q (w 0x2d8a21dc61d0c9e 0x2d8e12282470032 0x2dbe227830f07c5 0xc5418b8ad10c81) (w 0x263e0dd898e96e3 0x20325b9c14b0489 0x21c59f4b758506 0x111c221863e96ef)) (q (w 0x2dee0f4851a96f3 0x2845bec2ed0f69 0xea443183c9014e 0x1ca25bfc317061e) (w 0x2f41ec47298506 0x2e0e02183289703 0x29c25c2c4dd09a9 0x5d43d64a71864e))) (q (q (w 0x2e260ba81a6970f 0x28d613c8a3504f5 0x20c6140830d1061 0xb41834b8b89b6) (w 0x12d456284b2971b 0x169e2d38552958b 0xf9a5c7c0c507c9 0x10041944b918b86)) (q (w 0x2d3e1da8b4e9727 0x2cb25cac3b51495 0xf841384b978a8e 0x53e00c814e9733) (w 0x23aa5cdc7210e21 0x1e4a475c2290456 0x1f6a148c1750522 0x50c0d44b9d85e6))))))) (q (q (q (q (q (q (w 0x288e18a8a22973f 0x226618e80c71131 0x2e862b984210b21 0x170a5d1c4411059) (w 0x2e644164ba58146 0x2e660ba82c90522 0x164a5d3c13d0489 0x4f41254ba98ae2)) (q (w 0x1c442a68b2c9757 0x2ebe2a88710975b 0xf32023c0470655 0x281c2534bb185e6) (w 0x8a41224bb38956 0x2ede116826a976b 0x112c5dcc5130b55 0x2ef64a885ca9777))) (q (q (w 0x266617984211331 0xc541d7844d07c5 0x2f062e58988977f 0x2f0e0a0820f0351) (w 0x2132323c647072d 0x21361dc823d019e 0x2f160a382fb0955 0x2f1e0bb831d117d)) (q (w 0xe3c177894f090d 0x2f2e16289789793 0x9e25e6c1ef06e9 0x10342c84bcf82d6) (w 0x15d42c94bd18ae6 0x2f56252824497a7 0xca25ebc2830e2d 0x37414b4bd98096)))) (q (q (q (w 0x2f76213848697b7 0xb92149c29301bd 0x36442a4bdf8582 0xb2c162862297c3) (w 0x2f961d4880897c7 0x131a5f3c36f0681 0x10745aa4be98a8e 0x2fae21487aa96ab)) (q (w 0x121a5f6c1751445 0x17a25f7c42d071e 0x10b41c94bf18886 0x83416382e68727) (w 0x2fce06385c4841b 0x2fd6171819b0f59 0x131a44cc17b1131 0x2d6a5fbc1eb03e6))) (q (q (w 0x1c2f34b5b82ee 0x941834bf99562 0x2ff60a287c497f7 0x1fda5ffc12f14c9) (w 0xfea3fbc8530aa2 0x2ac2e24c018086 0x301601d8b769807 0x301e1d4871b07c6)) (q (w 0x302600981470351 0xf9a605c467125d 0xcc55d4c0d86da 0x2aee0bb831d034e) (w 0x49c02281fd0329 0xbe44a783c8981f 0x131e28e84c6929f 0x2242608c40f0aa5))))) (q (q (q (q (w 0x194421e4c1386de 0xea45d84c158c56 0x30662338a4e982f 0x147c23382dd0b71) (w 0x307616e8aec9837 0x113c60fcb7b12f1 0x308e30f8c2197c6 0x19c63388c1f0c3d)) (q (w 0x2dec4a785470b59 0x188260fc6790682 0xa5c337854f129e 0x3744bc85790a36) (w 0x37660f85f506ea 0x10844bcc5730b29 0x37606e8b38983f 0x238e09a82b311c5))) (q (q (w 0x6940d481e50301 0x309e01e81a4984b 0x1c12327c64f0879 0x2a4c36f4a919522) (w 0x2bfa354c6d90d52 0x17a433286df8aea 0x30a62108aff8c3a 0x1b7438782351541)) (q (w 0x69c0da81809857 0x30b66128b4302a6 0x193e30e8c290c9d 0x1ad2617c3550791) (w 0x1d8c50782b30afe 0x15f62be85529863 0x172c308860b1859 0xbb41a04c338b82)))) (q (q (q (w 0xf9c1b6844d186b 0x2a4435a4c378752 0x2d0c0d34a918e1e 0x26241744c39834a) (w 0x30f609a8b289877 0x113c2b88be50681 0x52c1254c3f889a 0x16c42078be69883)) (q (w 0x2f9e2e58be30b5e 0x297e3468a5f0d41 0x31163488c438d46 0x314623cc0b0d25) (w 0x14b416f88349893 0xd0418d869d1897 0x1d1c3dc8c490b9e 0x31261d483e30076))) (q (q (w 0x30b2626c19b1101 0x187431f86030c26 0x154c1338c38989f 0x180c30c8c2c98a3) (w 0x313a24dc49b0c82 0x23c24d8553081e 0x103c6284c4f9866 0x172c1a086410c16)) (q (w 0xc5462780c50b9e 0xd4c1d4830f065e 0x1d0c3654c4f8076 0x322628c6cf0da2) (w 0xbd46274c538b9a 0x313e1d483e30e36 0x186a327c4210c9d 0x1844326c64d0dbe)))))) (q (q (q (q (q (w 0x83c327831b184a 0x740d481a503ca 0x1ed236fc353002e 0xf3262ac2f5061e) (w 0x305c1d483cb189e 0x2f9e2e78be6989f 0x315e18d81710bd1 0x135a556caad0c3d)) (q (w 0x24a413d4c598322 0x13cc4b84c5b8ade 0x1ed24b8c5a1128e 0x31760538423086a) (w 0x6a24b4c01312d1 0x2dea62fc0130032 0x301c62f820f100a 0x20b41b781ef18ba))) (q (q (w 0x21c5cc82c90b62 0x1c6c1d483e30076 0x314c4c44805929a 0xec0438c5f18a7) (w 0x21c4a688050b86 0xea41f1803b189e 0x163462248058e36 0x318605385c2988b)) (q (w 0x1a3434281391831 0x318e10986990d46 0x1a8a632cc0718be 0x10d421186991892) (w 0x10dc350871b014e 0x108e627880518ca 0x15fc3b6c76d0d19 0x30c61586a3100b)))) (q (q (q (w 0x312612084229857 0xf8c632c03b0b85 0xb244c482e298cf 0x21c2e58c67129a) (w 0xec62483c90036 0x313c38d83a907c6 0x9a43be4c498482 0xbcc1768c3918aa)) (q (w 0xf8c01d85cb0c16 0x92a634c71b0752 0x741254c6b827e 0x2e960558ba498db) (w 0x31ac1a98c6d17cd 0x15dc1a04be7879a 0x31b62d885af06de 0x1df2637c1c90351))) (q (q (w 0x4fc3918c55059a 0x89c06281f1028a 0xd4c38d83e30076 0x1df61d483cb079a) (w 0x30ce00d82f31865 0xea41f1832f18d1 0x7c40a1877c98d3 0x1c6c1d48c668efb)) (q (w 0xcbc18a8c2498cf 0x89c09f872298e3 0x31243484723828a 0x31ce11582469893) (w 0x2f9a633c14318ce 0xec63382490456 0xea41e5871b07c6 0x319e01d8ba497cf))))) (q (q (q (q (w 0x1c6c1d483e317ce 0x237c391824497cf 0x89c062877d0156 0xf8c01d8c4917ce) (w 0x3182391c3a90e36 0x1c4c61248df810e 0x178c2f386210c2a 0xf2448184270192)) (q (w 0x301c009801b0032 0xea41f1803b11be 0xf22389c71b010e 0xec5bb842b18d2) (w 0x1c6c04383a907c6 0x19dc5bd48df8e26 0x109c2d8836f0c76 0xf24481826902ea))) (q (q (w 0x6c00c8c5f034a 0x313c38988df0026 0x1c8c1d483e30e36 0x5b41b7851a8e27) (w 0xb245c387ad0b62 0x2f9c3be8ad10cf2 0xea41f1803b0e26 0x147c46347138e36)) (q (w 0x170a3bec4dd0e47 0x6a246fc03b0286 0x8a4632801718a6 0xf3401d88df0492) (w 0x237e38d83a907c6 0xc3c18a863b0c85 0x2f9c31d857c97cf 0x31cc46f457d861e)))) (q (q (q (w 0x108431f48df989e 0x108c6284c498866 0xcbc61944238e26 0x319c46f4c33862a) (w 0x314e38d83a907c6 0x3094109834f0c95 0x4c00c8c5f0672 0x30cc1e48c5d180e)) (q (w 0x192e1d4830f062a 0xec630c0870b85 0x21c3254c6987c6 0xea41f1803b11be) (w 0x602325cc530e36 0xc3c18a83410c32 0x31543218c1091bf 0xf2c1e6814506a6))) (q (q (w 0xc541d4822703e2 0x314e0ce83389823 0x10f4161834f0f5a 0x2dc42a9840f0c8a) (w 0x194c11383a9028a 0x7b40fa4653878e 0x24744c482c702da 0x154c1768c550af6)) (q (w 0x30443298b710792 0xea418783150a32 0x214c2e786790b96 0x7b609f8145044e) (w 0x7c20fac175156d 0x7b40f8c0ab0286 0xd020f6c0c5018e 0x307c6248597185e))))))))) (q (q (q (q (q (q (q (q (w 0x173c1d487c503da 0x31406381f10b8a 0x6743d641ed861e 0x194e61a83c88a33) (w 0xb8c14a82c70c3d 0x4c432182130aa6 0x1f1409f8b6703ea 0x165a48ec5fb044e)) (q (w 0x119c4674b7186aa 0x1eaa608c7050e02 0x9a41714c2f98ba 0x31741e4832f1872) (w 0x315263ac5cb0c16 0x99c2a989890af6 0xf2419782ed1872 0x190c63a860b0846))) (q (q (w 0x301c18785cb062a 0xf8c38981ed189e 0x192c38d80c5018e 0x307c5bf44238752) (w 0x301c21184370af7 0xea41f181ed189e 0x108e325871b0e26 0x301c1d4830f185d)) (q (w 0x7b462780c5018e 0x192c38d83a907c6 0x1642211c4230e26 0x29c6314b7f8a96) (w 0x7b4627842318be 0xea4325871b07c6 0x2b6c24041ed8e26 0xea41f1803b065a)))) (q (q (q (w 0x108c59383c88847 0xf8c187871b0076 0xec56d44238752 0x2b6656c83c88c97) (w 0x2b441e68c7318a9 0xea420d8427162a 0x108c0f64adb861e 0x18ec23f8b668847)) (q (w 0x3144615830f0672 0x640d283e302d6 0xea438d8c070026 0x10a4213841b0e26) (w 0x313c1e381ed0856 0x4b460347138846 0xea41e484830036 0xf8c00d8c04964f))) (q (q (w 0x30161d4871b0792 0x108c6278713164d 0x24036471383da 0x9a4479829680db) (w 0x19942f6860f0302 0x79401d84fb1296 0x153c2a384990392 0x30245e2892d034a)) (q (w 0x10ac60380130032 0x1c4c0f6841b084e 0xf8c38d8423189e 0x2c9c0f641818752) (w 0x6062118c4f0302 0x120417d8c1f16c9 0x60421489370792 0x1c6c04383e30076))))) (q (q (q (q (w 0x313c38981ed0752 0x8a44c441818846 0x1d0c49786d883db 0x13ee22086a10847) (w 0x17b627e8bab0971 0x3152307c033066d 0x602389c2ed062e 0x309a27dc6a309f6)) (q (w 0xbcc33048f3806e 0xe401981a4925b 0x13ea479c8f307ce 0x7b417144fb925a) (w 0x2f8c328843d10a6 0x31ac1a9863b0c56 0x4c20f6c3cb079a 0x2f8c17182e50426))) (q (q (w 0x30f4346443d827e 0xf741e085630d32 0x7b405486518882 0x604224844d089e) (w 0x308a0f6c3a909f6 0x1a8a27dc20b041e 0x9c5574b65988e 0x2af411585ce955f)) (q (w 0xf3432f824905f6 0x2e4232fc1450796 0xbec1158b9186da 0xea41e682490cbe) (w 0x314048465f828a 0x301e06283e69757 0xda41618519066d 0x196c229864506da)))) (q (q (q (w 0x19042a9843d0826 0x2a43e2813f03ea 0x16f42fb85cb15a2 0x89c56f85870146) (w 0x19120fac1f10752 0x132c3208553052a 0x132a14ac2270f5a 0x10f60ba8b870b52)) (q (w 0x7d60f681f50301 0x111c58a82ed0791 0x28c2e28b7915a2 0x89c56f81f10b0e) (w 0x147c2da45198752 0x60428c81f48c8b 0x7b60f68bfd03da 0x31ac2de866509f1))) (q (q (w 0x91c115824b0286 0x14c4c489b083eb 0x172228cc63b0bd2 0x13e40d386650416) (w 0xdb41f380330072 0x164c0fa85198a32 0x31ac123854b0452 0xea41e5896b0866)) (q (w 0x170c63883e683eb 0x90c47985c10c22 0x26c605180ab0752 0x23cc2e28b911891) (w 0x2e4605180ab0752 0xea412189b10792 0xd5427c49b183ea 0x2b74613c5971847)))))) (q (q (q (q (q (w 0x147c5c24c2b8cda 0x2b446154b85893a 0x30be0fa83c71362 0x307c2cb83550a31) (w 0x4fc28cc3a91246 0xea41e38c2f11e6 0x30be0c081ed03ea 0x311e1b680c907cd)) (q (w 0x2b4400383410bce 0x1e05180ab0752 0x313e18b80530669 0x30a6219820b1851) (w 0x30a41718be308a5 0x10a431d86210caa 0x2632614c433081a 0x6ec2ff862d0262))) (q (q (w 0x18f4334462d8c46 0x2f4c2a9898d89f2 0x84c105862d0aea 0xcc01c81a70996) (w 0xdb41b9844f07ce 0x10cc21483a91852 0x154c4c6859298a3 0x4fc6288006931b)) (q (w 0xf2420684331722 0x6040fa89b1185e 0x1e1d481ed10de 0x23cc32f8b910f55) (w 0x6041d48007028a 0x5d4265400783da 0x21bc214891c83eb 0x161c05185c50b96)))) (q (q (q (w 0x7c41d4822715be 0x197c61583c88cbf 0x2b7c0f6858715a2 0x1e5400383a9044e) (w 0x30b2003c007044e 0x7b61f388a1065e 0x309232fcb290d31 0x1d0c35146158c2a)) (q (w 0x84c09582e8923b 0xda430783e69363 0xe41f34b9186da 0xc5c615c0531872) (w 0x45c8863b0c16 0x110421186a2985b 0x7b2211c4490d42 0x7b6043860b0c2e))) (q (q (w 0xea42e18c3307cd 0x18ec0f68c2f8036 0xea400d82ed185a 0x30ce2aa84b283db) (w 0x1a12628c0a118b9 0x4a409b82e90426 0xf741e085631652 0x108c0c084410d32)) (q (w 0x283c60844238302 0x15fc2ce859903ba 0x2ca450786f89653 0x13742594b298afe) (w 0x1c2c24e84fd1823 0x7d45948c5d8e0a 0x318e59c836d06e6 0x262247fc0c511fd))))) (q (q (q (q (w 0x5c0d4820f1842 0xd0433b85cf003a 0x23fc2278c2d0c76 0xbac63182c91732) (w 0x8bc2d388fe98c7 0x169c17a85ce8b4f 0x692638c3a90c86 0x2cf42e7801d002e)) (q (w 0xd4c4b58c6298e7 0x1a841d483cb079a 0xf9c01b8c3898c7 0x18142e080c702e6) (w 0x31d600386909873 0x31741d488a11651 0xbac1d483e11142 0x153c3d285b898bb))) (q (q (w 0x5d40fa84c90a22 0x31de4ec88d08f4b 0x60422087a51651 0x108c0c08c5d0d46) (w 0x153c16384c698bb 0x131e0ba826f04e2 0x2ca459c84351521 0x114c32b865d098e)) (q (w 0x131e206836d07c2 0x195461c80a71889 0xf9c043840d08a6 0x318c1d483c9098e) (w 0x195c1b483328caf 0xea462e83c9098e 0x31d40c080070846 0x9c40b985ce898f)))) (q (q (q (w 0x195e16488ff186e 0x17142e584fb05c5 0x30e43378657018e 0xb2447f83a90036) (w 0x83c30d44fb9732 0x146c59f866f18be 0x8b40b9816d18a2 0xb2413682710e56)) (q (w 0x197607882e48caf 0x6ec2fe813105c9 0x19c431e85530af2 0x82c107821304ce) (w 0x4c00c8c5f034a 0xf2432b865d1692 0xb2447f8b9909f6 0x17f663183a9089e))) (q (q (w 0x108c2fe84c70d41 0x3042263c181000e 0x8b42a945fd893a 0x2a462c684c68ce3) (w 0x2ca659e89690159 0x4b41a0834d090d 0x304600d8b3f0b9e 0xea460882ed1859)) (q (w 0x6042218447000e 0x15f261bc3c71522 0x23fc1f382c305da 0xea461b80c50112) (w 0x110c224858d0846 0x2d9a61bc1811522 0x11ec2138c458c76 0xea461b83c918bb))))))) (q (q (q (q (q (q (w 0x108c5488443088e 0xf2a61bc1810b1a 0x108c1d48c3718ba 0x60422184470b1a) (w 0x7340a94a919522 0x108c60f81ec986f 0xea40c080071722 0x154c197849a9723)) (q (w 0x30bc043808907ce 0x104c00d80070752 0x2e44003818103da 0x126c6308c0c8937) (w 0xea400d81811722 0x18241b68c2a8937 0x2b42eb85db0c3a 0x2ce25c8c0050002))) (q (q (w 0x2241b68be71516 0x2a2e6308b3f07ce 0x185c31085cd188d 0x4c00c8c250c22) (w 0x2a2e5c88a8b0006 0x99462f8b7b0b59 0x19dc2d38553167e 0x2ca431d863d02e6)) (q (w 0x10dc2198c490bbe 0x1c1d48c3f0ae2 0x1a722d3c181081a 0x15d43384be7970a) (w 0x228404380ac8ce3 0x303600d83410bbe 0x23cc55d86091685 0xea40568b3f0bb6)))) (q (q (q (w 0x5d463845db800e 0x35413f460998e6 0x18ec61686089577 0x113400383a9187e) (w 0x18262198181089e 0x110c223800703d9 0x2d0e1d48a9d0302 0x4b460881150a31)) (q (w 0x110c22380070142 0xea454e84290302 0x9c40b98c108a33 0x30dc2cb417391fe) (w 0x181c4c4832f0352 0x110c2238b790c76 0x2d241f38b711246 0x2a7400d8b430a32))) (q (q (w 0x1c0c083a90852 0xd546168c2e865f 0x10dc1e48c1f0b2e 0x1c0c083a90142) (w 0x176c04388a08a33 0xf2400d85190936 0xdb459c449b8752 0xea45bb85db87ce)) (q (w 0x604206832f000e 0x19342f14b438866 0xdb41f3864d8192 0x317c105820f0c9e) (w 0x10cc5c88b430006 0x6041d4849b081a 0x126e28c832f000e 0x30dc17182690345))))) (q (q (q (q (w 0x172c1f386031312 0x114c56f836d0b7a 0x16542cb86550a96 0x10dc4918c39183e) (w 0x6041d480a1014e 0x195624d832f000e 0x307c2cb83551671 0x2d241f3836d065e)) (q (w 0x195400383c90036 0x2d0e0c083a90936 0x1c1d48b490bb5 0x103432a849b065e) (w 0x30ae5a184330302 0x15d409885ff1311 0x99c134898d05ca 0x193c1b683e7185f))) (q (q (w 0x82c107821302ea 0x10cc6158c5f12d2 0x6041d486551686 0x228224dc49b065e) (w 0x2f945458b9116ee 0x113419785190ae2 0x60424d83a9000e 0x82c107864e8cab)) (q (w 0x7b41e4865518be 0x113419780070752 0x15c45f28181089e 0xf220f6c5190936) (w 0x7b427d8b990b4e 0x6041d4849b089e 0x84c31641ed800e 0x15c098432f8416)))) (q (q (q (w 0x54c30585ff0937 0x2ab20a9c1a3034e 0xb8c174815303d6 0x54e4c68575065e) (w 0x15c0cf813105d1 0x13e43368601066e 0x131426585470b26 0x1f34098415382a6)) (q (w 0xba4168862f0bfe 0x6dc0da820f05c6 0xf9c2e1808f02a6 0x2ce41b6836906e6) (w 0x6044b58007185a 0xf2c219886315fa 0x19320a9c3a903da 0x6a41f3820b041e))) (q (q (w 0xc00e80170dbe 0xf34616886315fa 0x7b44b583cb0866 0x6d61d48181000e) (w 0x734174849b0351 0x18046148593041e 0x54c2278571187e 0x218c57e8181036a)) (q (w 0x54e1d481ed0796 0x2d9a0dac2c70c45 0x2d042fc80570262 0x30b44318c390b96) (w 0xdb41f380c5000e 0x25ac1e686091672 0x7b41e5843315fa 0xb460a983a90302)))))) (q (q (q (q (q (w 0x6941078213185d 0xb4400e80170352 0xdb41b983e703ea 0x25ac1e686091672) (w 0xf2c219886315fa 0x6040f681530752 0x2846168c1082a7 0x121c1e583c9069a)) (q (w 0x1c1d4812d0856 0x131c0c08443088e 0x2242be41ed82a6 0xb0c1f384490e26) (w 0x7b400d8b4902e6 0x111c1d483cb0792 0x1c26381810886 0xf2417681530846))) (q (q (w 0x2e1438441738752 0x1c3c381816b02ea 0xf346168c7285a3 0x2c542ef82d11652) (w 0x110c0f68173084e 0x108c26384470892 0x6041d48a9102a6 0xcc1f34153800e)) (q (w 0x24ec0d14173834e 0x2c6c0a941ed98ae 0x7bc0f588c885a3 0xcbe2b889250346) (w 0x645e284991849 0x605680010026 0x154c11881ed0c45 0x1264254858f09ee)))) (q (q (q (w 0x54c1d48bea83db 0x108e04385da8463 0x26241b6816f02e5 0x175c2ee861d0b92) (w 0x54a0b7c0ad167e 0x2584253417385e6 0x237a0f6c49903da 0x131e0d182e303d6)) (q (w 0x2211c40d0845 0x179a000c5d90c26 0x2cfc06480130c2a 0x8cc17240c991e6) (w 0x1f1c10989610262 0xe401981b9034e 0x640a08b3f02de 0xdcc1f3873d0192))) (q (q (w 0x42fd8c4906da 0xea40b983cd0846 0x8c40a98937000e 0x3260c082d1081a) (w 0x13dc5a98c21098d 0x18ec33b84ad065e 0x1f1a0dcc40d089e 0xf9c0f681b912c2)) (q (w 0x5cc1e680870112 0x113c31d83a9000a 0xb442068153126e 0x164a0dcc1810192) (w 0xbec2e288f3094a 0x18fc0dc8001079a 0x1034064844f0ae2 0x1c0c083a905a2))))) (q (q (q (q (w 0xea45808153126e 0x2b0459c400182a6 0xdb417989570193 0xea406288ff07ce) (w 0x10a40a98001126e 0x1a720dcc181081a 0x3720f6c6a3119e 0x24dc0c083a90192)) (q (w 0x186a064c1530002 0x4c42fc85ef17b6 0xdb41f3826905ca 0x25a410582130192) (w 0x153c24c8b3f1812 0x10a400384ab11e6 0x6e421b8181081a 0x41d48173079a))) (q (q (w 0xb440a984f70b1e 0x2584116816e8193 0x1c27b80c90032 0x10dc0c0840d126e) (w 0x5cc1e682d10372 0x1f1c0a980010752 0x1a4a000c15302e6 0x110435180c99326)) (q (w 0x1b1c49786d081bb 0x110400386a101ba 0x3760c084490002 0x110c06e8c5d05a1) (w 0x1a8206ec181088e 0x434886a30192 0x32600381810882 0x238a098c0010d41)))) (q (q (q (w 0x305434682f91202 0x293a0b7c6990942 0x8c634281b9826e 0xea434c816f1362) (w 0x40a984410ac6 0x113c168840d01ba 0x4c406481990302 0x1a8a064c0070d22)) (q (w 0x1c09886911352 0x2512098c1810882 0x197460a8b490032 0x5cc1e483cd0cae) (w 0x113c1648b9911fe 0x3740648131089a 0x54c00381810752 0x1e34780018002))) (q (q (w 0x89c17c8adf16bd 0x1a843488a9d15fa 0x89c56f40c98752 0x12d2098cad101bb) (w 0x13ac0ab81538a02 0x5ce56e8b6282df 0x13ac0ab85010975 0x8ce50184ba8303)) (q (w 0xb4619d833d08a5 0x4c217cc2df1499 0x31c49a41318752 0xb1c47f82e70b8a) (w 0x108e08a8622865f 0x374051822702e5 0x1a4c35080c90d22 0x1cdc22184470002)))))))) (q (q (q (q (q (q (q (w 0x248c21140c98752 0x152c5d384ba82e7 0x108e2cb859509e6 0x2b2a197c32f02e5) (w 0x30340bf44539272 0x1447f8b3d058e 0x2de42ec8613015a 0x4b400d8443088e)) (q (w 0xba40f382e4815b 0x165c36e417382e6 0x1a4c056832e898f 0x111c5bc863b0d42) (w 0xea41e4801b0886 0xea45b883c8815b 0x13ee2a58244865f 0x1a8228cc5950d41))) (q (q (w 0x412080ad065e 0x1a056c0c90e6e 0xb7458740c98506 0x2b422086a30a32) (w 0x4ac02c8b40815b 0x16f42e585d302e6 0xf9c0438b49018e 0x15f6000817386da)) (q (w 0x15f22d3cc1f1671 0x1cdc1d483c90036 0x90405686930b4e 0x1a841d483c905da) (w 0x131427086da8afb 0x1b641b683730976 0x91409e84a51672 0x165460f854b0a8e)))) (q (q (q (w 0x1ae436384c709e6 0xf2417580ad0002 0x2d8a263c3a90afa 0x165c56e8245094a) (w 0xf2c05180dd044e 0x5ca2e9c3a90792 0x174c2d380010752 0x6c0568001098e)) (q (w 0xcbc1d483cb0792 0x2d8c0e382e282e7 0xa54134832f848a 0xdcc1f388d30942) (w 0x41d48b3906da 0xa5632d822705a2 0x9bc16384c102fd 0x132a168c3e104da))) (q (q (w 0x89c19782690a3a 0x234c250864313ea 0x104c2a982d107ce 0x172c30b8295067e) (w 0x4c406e82270cf2 0x5cc36e86cf0146 0xf2400d80ad0002 0x5ce1d4857d0796)) (q (w 0x2740038ab30f95 0x5ce0b983a90e6e 0x1a442a58bd50b2d 0xea40b983c90a32) (w 0x12ec270869c852b 0xdb41b9813d098a 0x165c59c84f3048a 0x1a4434d854b0a8e))))) (q (q (q (q (w 0xf2417580ad0a32 0xa5400381730752 0x2b61d483c916e2 0x2b605684130a31) (w 0x1a820b9c4fb0b29 0x14b456b40ad815a 0xa562bf87b111da 0x23b2168c8a10d39)) (q (w 0x26a219fc7b905be 0x2b435184138882 0x31c18b83e68983 0x81616f8204898f) (w 0x30d22bec2df0b71 0x111c22186910262 0xea41e586930792 0x1a3405486908b4f))) (q (q (w 0xf741e08c3c8ba7 0x1a642e984410ac6 0xea426083cb0b4e 0x169e16f8b468983) (w 0x24ba2ecc5110b71 0xab43a345db8882 0x13042ed80ac8bbb 0xb0c17240ad8d46)) (q (w 0x10ac2148a5e8983 0x61c13c45df815a 0x2dd40aa82d5001e 0x8d415987eb0fde) (w 0x4d432f45e78d1a 0x10dc35045ef8d32 0x177c20980ad0ca2 0x17e616a8a008bbf)))) (q (q (q (w 0x174a2fdc0c30ea1 0x177c34845ff826a 0x180603980788bbf 0x182605684290d31) (w 0x171447f82931755 0x4c412483cd003a 0x17d41d480dd044e 0x110449786a081bb)) (q (w 0x111c58a80dd0d26 0x1034215842716f2 0x182434c85df015a 0x19407281c281bb) (w 0x4c6156810301fa 0x197a149cad10799 0x542304c4770882 0x4d4304460b8c06))) (q (q (w 0x158c1ee83c10d1a 0x2d94350460981ba 0x182421b80dd0c2b 0x214c30440ad815a) (w 0x2b62ef80ad044e 0x70a06ec15b16e9 0x2b2a2efc2d905a6 0x2b435146098932)) (q (w 0xf8c00d8c64815b 0x1c6c39b80870792 0x179c349462d8752 0x1a4434986a10192) (w 0x18b4214842b000e 0x2e9439b45e7815a 0x1c6c1d483e30076 0xea41f1803b15b6)))))) (q (q (q (q (q (w 0x179e05685e70e36 0x18b61d48b270795 0x18b4214842b1885 0x2b62316c0ad0d22) (w 0xf8c3168adb0752 0xea42f3871b018e 0x319c1f145e7815a 0x18be0ea85a08c5b)) (q (w 0x1c6c061875b0d25 0x1f84346464d815a 0x1d340c486808ca3 0x1b1c38d80c307c6) (w 0x1c05683a90c9a 0x195662a83cc8c9b 0x193434880c90d25 0xf2c2bd8c048c9b))) (q (q (w 0xce22bdc3a907c6 0x4c203848d0716 0x1a3409a83c716ee 0x19541e08467086e) (w 0xf742bd84330842 0x1c6c06380c50ac6 0x19341f185e70d32 0x7b2246c0ad0752)) (q (w 0x1a442338749062a 0xea41f1848d0d42 0x7b62f380ad0d32 0xd22246c2090edd) (w 0x1a622bdc46d08ea 0x8ac389464d8bce 0x307c1d48247079a 0x1436286859e8cab)))) (q (q (q (w 0x195601d8ba50ca9 0xf8c32a86150c99 0x7b41d480ad0e36 0xf741e0865e815b) (w 0x4d423385e70ac6 0x193411388530d1a 0x14f2056c1ed015a 0x7b6272851f043e)) (q (w 0x2aa2056c0ad0d45 0x7ac0bf45e7846a 0x19560c38aba8c9b 0x195e3dc85df0eed) (w 0x173c329465f8562 0x28605380a118a2 0x261a329c1ef02fd 0xf4340c17f0c32))) (q (q (w 0x1cac13884c303de 0x2df2367c3a907ce 0xd3c60a46df85ea 0x2861e483330142) (w 0xdbc26181ef0d01 0x416485b1105a 0x1c6c1d483e30076 0x28c432b4681815a)) (q (w 0x195e5888411103e 0x33c0038757001d 0x1a4c064869301aa 0x129c00c8a068e1f) (w 0x1a6c34e84990956 0x3242f382d08e57 0xea4003870f0d26 0x8d432b86a08e1f))))) (q (q (q (q (w 0x1d5e36f83cc8caf 0x1a6c34e89510c11 0x461f86190c13 0x179c55983e1015a) (w 0x1a4c064870f0186 0x1a4c0648657000e 0x4367470f800e 0x1b3e05682c9089e)) (q (w 0x1cac25e8b7b150d 0x164c0e48a868e57 0x1454327475b8ae2 0x78c40c825e8c9f) (w 0x19c42a98b53044a 0x12840ad864f0c86 0x29c1e4868d0e56 0x1c00083a90036))) (q (q (w 0x173c30688c90892 0x31c16488ff187e 0x2f9431d86770d9e 0x1d6c227844d0ae2) (w 0xea43ab80ad0e1e 0xb2447f844f089a 0x1c3c36780c7015a 0xd3e1a78332814f)) (q (w 0x11241d486df0141 0xb2447f844f089a 0x29c05680c707c2 0x31c3ab870f0d9e) (w 0x1c3c16488ff0d9e 0x2b4227844d0752 0x3240c38a448143 0x218c3498651046a)))) (q (q (q (w 0x197c06e40a7813a 0x1a74566869a8c87 0xf9c18688a105e6 0x1822327c6930752) (w 0x30c1f08aa90c86 0x1a8411a80c90c9e 0x18ec30b80010d26 0x29c056844f089a)) (q (w 0x2741e6873706a6 0x31c36f40a78752 0x29c16486cf11fe 0xea4050809d079a) (w 0x2b4227844d000e 0x1a7406485e68143 0x30c00383150d26 0x28438d83a907c6))) (q (q (w 0x29e24c894e800f 0x1a440508681000d 0x174c53a8698800f 0x1c12083a9079a) (w 0x101c05684490882 0x2861e0856307ba 0x9041e085ef0ba5 0x17be0e682448193)) (q (w 0x70a304c3990921 0xcda30bc5df0ffe 0x3cc019812b072e 0x1c4c07081cb07ce) (w 0x8ac11481510dbe 0x41d488530496 0x19241e38449000e 0x183431585f10c42))))))) (q (q (q (q (q (q (w 0x113c22683530682 0x305417982f5015a 0x38649282e28003 0x113c22683530001) (w 0x13e2000c0ad0892 0x164c12584a5039a 0x18ec3358007078e 0x1134227857117ca)) (q (w 0x163428c80a1015a 0x282079c0ad0ae2 0x1cda000c0f30002 0x158c1ee80010192) (w 0x2b42248441000e 0x1c6c31683cc8003 0x28600080070752 0x283c27584fd1865))) (q (q (w 0xea432583e2815b 0x28400380010e36 0x4316871a8143 0x1c05083a90796) (w 0x1eb432985b0800f 0x1c00086808143 0x2162003c69f0003 0x1a8a064c25b0f72)) (q (w 0x1a407c40f385ba 0x72e273856680d3 0x135228cc1571051 0x4bc58145f18a46) (w 0x18b623286088c57 0xcca321c46d0691 0x16c48f464b86a2 0x13f427584b48c9f)))) (q (q (q (w 0x197e28581c28ca7 0x15b219fc33f04c1 0x148c126456d89de 0x12dc57984b48d03) (w 0x1c3e59080068d9f 0x12dc25a802d15e5 0x1c4e18e83e6805b 0x1c62395c1e30385)) (q (w 0x8dc3b0475b8596 0x193a3b0c25b04c2 0xa2434f464f843a 0x1c3e34880010e1e) (w 0x12aa3b7c9b711a1 0x1f362a983cd0486 0x108421982930681 0x1fae227885a8527))) (q (q (w 0xbcc1d480c70526 0x38616580e08527 0xcba42cc51109b1 0xb2453b80c7018a) (w 0x29dc349432f844e 0x234e00e88e690c7 0x165246fc2f315a5 0x237c34d42938526)) (q (w 0x2406442800e91c7 0x132248fc3a90e21 0xd426443e187c2 0x10842f44035866a) (w 0x252427c493b8866 0x15c4149832e928b 0xe7c183429394ee 0x1ffe16b87fe865f))))) (q (q (q (q (w 0x12524a4c2d90501 0x2c740034495873e 0x6641498692929f 0xa4e351894f0e1e) (w 0x27407e81db01f5 0x161407383cd18ee 0x1ea434d834905e6 0x1c8a0edc467169a)) (q (w 0x22841f3869d061a 0x2401289f28e47 0x55c280830703da 0x1ffc46889e70302) (w 0x30c3914181840a 0x13bc1e081db0302 0x2c74437868d169a 0x119c00383a90e1e))) (q (q (w 0x4d434641818526 0x60438783a910de 0x39c07d41818d42 0x81614381ca83b7) (w 0x1592149c8df0d31 0x1c8e34d840509da 0x1c14983dd0782 0x1a320c0c6a10302)) (q (w 0x5ec3db4293886e 0x1ede186885882f7 0x170430882c90141 0x31406381990156) (w 0xea4388870f0e36 0x216619484da8143 0x194a0dac2c30369 0x1d62329ca0f0aaa)))) (q (q (q (w 0x17c40e1494f8a16 0x177c140855d0476 0x26ac15689a492d3 0x218e58e886292d7) (w 0x1dc07d82b500d9 0xd242c080e70b3a 0x1a3409a862d149e 0x2b441a0834b0d32)) (q (w 0x27443180c3018e 0x113422784410152 0x11240c08b1d0d26 0x1a72036c0070e1e) (w 0x2843888693040a 0x1b603680070752 0x101434e84e70ac9 0x31c06287568143))) (q (q (w 0xea4227844d14ee 0x2c74349806d0e1e 0x173c3204863800e 0xf342a982f505e6) (w 0xc3c39f46418aee 0x1b41d486410eae 0x89c38d80c5018e 0x2c74349891f0e1e)) (q (w 0x1a6a036c863000e 0x15bc4aa46419762 0xea417984990f9a 0x1d5e156859c8e7f) (w 0x1a6443f85dd0ba5 0x119c14a47cd8482 0x1a8c34e8699052b 0x55c41584ba90c7)))))) (q (q (q (q (q (w 0x119c46884ed0a16 0x1f3434c869b10fe 0xea443186a30e7e 0x11dc1e080a08f9b) (w 0x604003806d0f9a 0x1c8a050c3dd0e1e 0x11dc1ee83c10e7e 0x284387806d0f9a)) (q (w 0x1d5a036c181000e 0xc1a050c57f13b2 0x31c38941818012 0x10f621e83e28e27) (w 0x1c8e0e1852f0691 0x1cfe1bf83790921 0x229a3abc2c9170d 0xe1447647cd872a))) (q (q (w 0x2742415c57f0b6a 0x253c4684863960a 0x21fe47682df0f72 0x7b248fc2f312e1) (w 0x140c2a241ed8a0a 0x25c629181c2929f 0x16844c6c5050385 0x16742aa85831316)) (q (w 0x26ae16b81c2934b 0x26de28281d10a79 0xca2436c21b10d9 0x18b426c896901aa) (w 0x27ce1568135031a 0x17c4500c1f70a79 0x20940e14a038a46 0x281e2938ad4904b)))) (q (q (q (w 0x2802522c2ad056a 0xb241724a0183fe 0x24be2bd892e94bf 0x2b1425a81cf0a89) (w 0x2a2e0b587b694eb 0x16bc2d582c5110d 0x1d2e16b874a9523 0x14f254ec92d0d35)) (q (w 0x1ecc19a4aa9942a 0x2b064c581c2955b 0x27ca566c5550b06 0xad415683dd0a46) (w 0x2a7654e869093e7 0x12cc25a8b231615 0x13a427e889f0aaa 0x2b6e2ef812695b3))) (q (q (w 0x2a7256fc2630f1d 0x2a7634f868f1592 0x2b52513c4dd144d 0x177c3184af38a5a) (w 0x197e2c1865e8c63 0x167c28585df1049 0x23b41018ad6904b 0x89c4294afd8f62)) (q (w 0x167432f85a09603 0xa6415b465f855a 0x2c860c689489607 0x20a2320c3a90c81) (w 0x912285c50b0c5e 0x105c1df462f827e 0x1f8c15380998132 0x14c0d344178476))))) (q (q (q (q (w 0x20a601489128fc7 0x1ca2489c4691675 0xff45ca4729846a 0x179e14185e6964f) (w 0x26a2594c1371831 0x7244a54b3b88e6 0x2cf621b88429297 0x2caa32bc2830cad)) (q (w 0x156462d4b2b82f2 0x25ae272896a967f 0x12c411c800913d1 0x15642cf855f07b2) (w 0xacc05d826104b6 0x98652c8b168473 0x2092258c1330c9d 0x10ac3b6464f855a))) (q (q (w 0x209616b89ae8edb 0x227a43fc46710fd 0x289a4d7c4fd14f2 0x296627e8ad904a2) (w 0x134a58bc16b1445 0x28a43204b4186f2 0x1a725a1c2410f1e 0x101434c87a714ce)) (q (w 0x296434d4b4787ba 0x29661e08873182e 0x5d418a84970991 0x2b64128869d096a) (w 0x190451484e909fa 0x1a3c5a183c114b2 0x160c4c64641953a 0x2636156859d0b42)))) (q (q (q (w 0x190252cc3070975 0x1564140464180da 0x190632080069687 0x22b62ef88ad0c2d) (w 0x2bb25a4c4671351 0x2d7e2bf8c4b104a 0x16fa5b2c0e70245 0x1dd4351868d0892)) (q (w 0x4b434645bf813a 0x1dd434c85bf16cf 0x1a4a2dfc09d050a 0x16fc34786a3168e) (w 0x1a7c3208a9d0782 0x1db458d869a8b7f 0x13a43fd476d8afe 0x2a741ee876d0782))) (q (q (w 0xaac0df45bf8b7e 0x1a642df869e837f 0x70c44b82d08b7f 0x1f7c0df881f0186) (w 0x2741d48285046a 0x251a0dfca9d0c82 0x1a4a168c2b311aa 0x140c1a441bf837e)) (q (w 0x27448f869a8edb 0xe9409b886c8ff7 0xc3c19a804f0f66 0x1fec3dc87ab18a2) (w 0x1a6c17983a9018e 0x1fee04e82d10d1a 0x131c628844f0e35 0x1a6c34687fb1636)))))))))) (q (q (q (q (w 0x1a3c04e82d10752 0x16fc32081bf0d46 0x155450741bf953a 0x13a45148251096a) (w 0x2a741e084fd15b2 0x12644aa41bf837e 0xa5434d869d05e6 0x2a740df887f0afe)) (q (w 0x6fe036869f0b7e 0xca2168c7b90ec1 0xb5457644c78a5e 0x2a2c2d845bf8e92) (w 0x1906224879b105a 0x6fa38dc359060d 0xb2432041bf8002 0x12745638a268ec3))) (q (q (w 0x2bb40f682d48ff7 0x3ae075841883db 0x144414082c10b61 0x30c26b84d90aba) (w 0x11243cd83e5061a 0x1a34328877490ff 0x1ee448781c28eeb 0x6c45c18b6c91ab)) (q (w 0x16720d8c1c10a46 0x534331490f8aaa 0x1d8a0a6cc410496 0x247e26e84fd0ff6) (w 0x150a059c0b31505 0xac1ed49478a46 0x15fc33d873492ab 0x4441cd807a8cf7)))) (q (q (w 0x1d4093411181ce 0x51448f869a9517 0x247e34786910496 0x20c20fcc1f90385) (w 0xb0428884d90e4a 0x21fc2a487210b56 0x20444db48318892 0x2bca408c9690502)) (q (w 0x4422eec5dd0cf6 0x242088c061026a 0xd64184487f8456 0x293c0958684936f) (w 0x27cc220868d153b 0x13944d282470e5e 0x4f9c6930252 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(3,16643711061),(15,515044718053547161499015979150),(22,8560320698774942154901),(26,463924642387099655),(35,126457663250575),(52,56825896815999337094086789),(54,11342110805),(55,53332622876701),(59,68010157747887788702957702),(76,117661972979867),(77,968371786755506323),(80,17114833053),(83,463926292661289037),(86,139103590449321),(89,118761551274131),(96,116558702747783),(100,57732997103667068974366868),(110,1031427681043259561),(112,8523825199),(117,1126021967331868859),(121,12819292286),(134,1004389038701052044),(136,68007870329103000978653317),(138,68725651120160),(152,9334836215603663110289),(166,454892702509727750),(167,10773132750418941878293),(169,1044961022799356068),(183,125909249401001),(185,68725651185700),(189,255033179546521786635035754500),(190,17531416839961858464342022),(192,116561924366471),(216,574474001590633498625774551209),(218,222105577119788),(220,15101313169),(221,220455974060076),(223,16979255381),(229,136904701313193),(233,1139511872942645421),(237,986376289861664908),(246,1148557008704037033),(248,382836208453361669),(250,495452588557656105),(252,105015844151468),(256,122601385640006),(258,136904701305001),(262,30239724142609),(280,15101313040),(281,8560320682279046193244),(284,1139527816062607517),(294,9187550532977523703905),(300,846777897163571333),(304,139102516584605),(313,8389361747),(328,572013782222954537),(329,85770296336469),(330,140204712976609),(337,124258908332187),(338,2751725585),(342,139100905914525),(348,1135011022027194523),(349,138551150149788),(350,9408969982265559056532),(351,572011585011900486),(360,9334881263145949929620),(362,140200551833772),(380,17114579119),(407,1013426478418272388),(415,77078356052834191414689940),(416,224306412503116),(423,51132458647620),(440,38387453479846891496267846),(442,224854020571180),(443,222852783928990245327164710916),(457,563003284902903825),(461,123709689569425),(464,124808865546388),(473,14757823148216879308818),(491,7969952822021809815560),(496,3800470684180291043351),(501,8781695134059420057773),(502,75264413966151874183225470),(507,972895731106570390),(520,846777347407683732),(521,140204712566879),(523,619038331847659695132846284983),(529,8560320682276428677173),(541,29017651170518961356374044),(542,314467903028444469007130992681),(553,88859848212345678522023959),(554,4649007398023202455628),(582,12819243040),(585,1013428677844263072),(586,123709555318944),(589,10625756954563132489737),(600,779215654804922503),(604,1139540463466348708),(608,3959873568),(611,8818584116408188526726),(614,136904768413877),(615,136901614182452),(637,8254824484),(645,1139538264443338925),(646,1139548158437064877),(652,9335097462319832473769),(685,53332622811168),(694,136903694680233),(701,17114587340),(702,140203706269871),(707,3691421716),(709,130857454665901),(723,1148555359436914863),(734,213856219611140),(735,1148557008704037045),(736,216055242866692),(737,243207025469734916),(738,218254266122244),(739,9298230997419579277484),(740,213858904293420),(741,222652312633348),(742,3318039),(743,224851335888900),(744,7748447747163028619411),(745,98966516178965),(748,140202632265839),(749,140204712583263),(750,1148557008704037021),(751,12819292332),(752,3186967),(754,3252503),(755,1040432131384615062),(756,3320765255823988736044),(757,3350807),(758,1139536612959887380),(759,59926940893229),(760,1044962122311000230),(761,3318043),(762,3350811),(764,77075810226508335091646633),(765,1148519072331612183),(766,129757876101316),(767,1013408883010084885),(768,6494042131851214160008),(770,3219749),(771,3252517),(772,123709957988512),(773,14315123785353289572356),(774,3350821),(775,43985162919943),(777,3252519),(778,123703514857526),(779,67102135280663800793243798),(780,3350823),(781,216057927548972),(782,213861052039244),(783,217707194990636),(784,216060075294796),(785,222105241501740),(786,123709488275604),(788,3350833),(789,6510313489),(790,15101190304),(791,29140413947945),(792,1040432681274671254),(793,3252549),(794,3318085),(797,222657145061452),(798,218259904036963),(799,217709342736460),(800,574473998380409084108373213239),(801,140202699505868),(802,140204511649982),(803,3542180230654153293840),(805,59928551669828),(806,10847144917140509089798),(807,9335178527110239469725),(808,99515802632220),(809,139103590228132),(810,855785096552456327),(811,824258248953725052),(812,139102919524565),(814,51131451678741),(815,139103590269085),(816,55529901039657),(817,1955562061586669551620),(819,68915560935102388437680265),(824,563003834994483255),(825,8560329705973257527465),(826,1071984270032773325),(829,17114833069),(830,972894627433177157),(831,250093509938992619872183500836),(832,9187523510829667704929),(833,1787980734951243780),(852,76471273520688934074892316),(861,9371909852130196578344),(865,756674014953111592),(871,8560320698774942154884),(879,3320796782121629925382),(903,92914571714612),(904,56631157776466),(905,463918595878346759),(906,828761848849604741),(907,855785096552554646),(908,69827377741886),(909,116562259910788),(910,6383316631413488566420),(911,563009333223923780),(912,69825297276990),(913,8818584118607547416748),(914,1071984270166614182),(915,140203706269907),(916,959367338091946117),(917,12483657775),(918,69825297047574),(919,51682885394454),(920,1139540462594072724),(921,34088551882774),(922,17114833132),(923,50583374045204),(924,6936791011218812985484),(925,1067469668241670228),(926,60480052568134),(927,123708951290016),(928,9408695258289840373902),(929,17114833125),(930,192970331111500),(931,17114833084),(932,140204712566957),(933,17114325164),(934,1148519072331514006),(935,454914145604108324),(936,1148519072331612310),(937,1121520016703504534),(938,572017632124526614),(939,572013781216305193),(940,140204713017532),(941,69827377741871),(942,69827176415287),(943,563003285104230429),(944,70126220505421030774947895),(945,16980418748),(946,7932928714643804070023),(947,846777897163399315),(948,959370087072440467),(949,959366236432547972),(950,139104127500494),(951,17114579116),(952,105015844151461),(953,16980222140),(954,9334881264245931032604),(955,7010591510958125162646),(956,138544975421525),(957,118761550553109),(958,140203236565190),(959,63777626210742464689619076),(960,1139534415481462938),(961,46733808001044),(962,117110136283270),(963,55528894308372),(964,53198639728292136364343429),(965,1318960),(966,8523849820),(967,136901613240372),(968,136904768676053),(969,69822679760934),(970,55528894382121),(971,1017933926738911410),(972,5570469908),(973,572010484829143110),(974,68727664812061),(975,83023128215684),(976,4649079455616703496238),(977,4095636601008770613294),(978,9408839333338694475817),(979,4685936918815998140457),(980,9408974512256620175567),(981,55531511914578),(982,34088551882790),(983,136904768757975),(984,140204713033950),(985,9664012297),(986,3320765255821304053764),(987,1044962118283944007),(988,139100905971886),(989,454892702644117542),(990,13221101638),(991,110621398517228527652814911),(992,846777896962129972),(993,100615448477828),(994,3691421732),(995,68726725320772),(996,828762948898160788),(997,125350500278354),(998,53330877685777),(999,1126021967331868829),(1000,972895731307806868),(1001,9335097462319832735908),(1002,69822679785510),(1003,30240126844950),(1004,495452588020785190),(1005,463926291520200745),(1006,486444291267928132),(1007,828762948898046100),(1008,99516339626118),(1009,26391030841351),(1010,68727664812117),(1011,116556622151777),(1012,69827377766485),(1013,572025877991907383),(1014,7010591510958058078358),(1015,9334881264245931221125),(1016,138546988720213),(1017,69827377856604),(1018,1450016),(1019,53332018634781),(1020,140204578291884),(1021,71335183686970743228629160),(1022,55531511914516),(1023,9408839379524223475862),(1024,69822679752751),(1025,119311373705301),(1026,140204712566812),(1027,1026920776303419446),(1028,563017029335531597),(1029,123709958062287),(1030,846777897297813668),(1031,1040433780048076967),(1032,42041541457711438315253795256464826490),(1033,8449437548707872874653),(1034,1121496924677243028),(1035,8254824468),(1036,103915996954781),(1037,68725651447876),(1038,140202431103133),(1039,828761849185280148),(1040,71333560125763489279221905),(1041,1121499673590669476),(1042,9408979025749368807598),(1043,1121500773102297238),(1044,108313439338637),(1045,140204712779966),(1046,572008833883758630),(1047,436895898602676292),(1048,70126220757660545743331415),(1049,1148555359906676919),(1050,140204713033918),(1051,4686022489958167199788),(1052,118761551708181),(1053,8560320698775009263749),(1054,47833453846550),(1055,454892702174330888),(1056,62870636653085369849487502),(1057,8389361715),(1058,68725651185684),(1059,855785096552300595),(1060,7674624745369370738828),(1061,1126024165952250003),(1062,117110270566547),(1063,140203706269883),(1064,986391683225854100),(1065,46732801359901),(1066,1013431976379195542),(1067,113260906021007),(1068,71939609680763667063554182),(1069,69827377741879),(1070,572025878663061559),(1071,140204511707361),(1072,108309143920738),(1073,591805464999363113123472277638),(1074,130857454641328),(1075,1121523864994226360),(1076,495452589698629654),(1077,136904298913976),(1078,936844940499099784),(1079,562996688168853533),(1080,136904298897592),(1081,16711999672),(1082,1121523316177813670),(1083,6936754982421794029713),(1084,1013430327178879174),(1085,972895730301067411),(1086,55531041751060),(1087,3025504733163744821267),(1088,60480052568102),(1089,69827377668125),(1090,896317493198864519),(1091,38387490413869084560539692),(1092,56630419439654),(1093,8781695141208258961583),(1094,69521019982603231002017926),(1095,67627347927110),(1096,69827377872990),(1097,828762948695810071),(1098,8781474434586324025489),(1099,1040432681274720431),(1100,56630687752199),(1101,56631157776406),(1102,846777897163235461),(1103,139105000005820),(1104,56630687973398),(1105,1044962122310688903),(1106,140203706310846),(1107,43985028849681),(1108,8523224525002509566087),(1109,60480052453414),(1110,67102135271650004267352209),(1111,7674638256168252801159),(1112,1135011021691650204),(1113,68726725189661),(1114,8449437547608159715461),(1115,1076461478293684399),(1116,9408978992213794414773),(1117,828762948898250902),(1118,1017928977191755954),(1119,56631627399206),(1120,56631627538470),(1121,6494006103054195196039),(1122,1121500773102297223),(1123,1071984270167023814),(1124,69827377872958),(1125,140202632265900),(1126,140202632233132),(1127,140203236507820),(1128,140202632134828),(1129,382835107867820037),(1130,139100369043628),(1131,117112082432069),(1132,4361173682034490242070852326752391),(1133,131400163344446),(1134,9261305965378909757502),(1135,68726255525973),(1136,140204713033943),(1137,125352714969173),(1138,3136320334185749331972),(1139,46733808017428),(1140,136903627808952),(1141,31131795439656287464644612),(1142,140204712902846),(1143,91812442480676),(1144,69825498669118),(1145,391858250309730311),(1146,1130522268155822230),(1147,495452590638030889),(1148,1148517422460141725),(1149,139102919516317),(1150,118209647976595),(1151,47832917008403),(1152,7342632904285098229892),(1153,53332421550148),(1154,572010485097168925),(1155,572010485097603104),(1156,140204712845502),(1157,1148540514956067020),(1158,45633893752854),(1159,16980402364),(1160,1026918033095172228),(1161,1148538315932745878),(1162,130307430326437),(1163,463924642386993193),(1164,972894631594729629),(1165,972894631594729605),(1166,16980418686),(1167,1139537711398715412),(1168,68916630976868551216070813),(1169,8389361723),(1170,69827176046639),(1171,69825296998447),(1172,105011884277854),(1173,4575283472122610548780),(1174,55531041890345),(1175,140204712755383),(1176,968374535333134468),(1177,118209782145156),(1178,30239858483222),(1179,68726255427661),(1180,56631425687559),(1181,37782363340203724858834988),(1182,56631426277455),(1183,140204511518910),(1184,1148545463832150192),(1185,59380540940356),(1186,4021840609816753848364),(1187,1044962121103048879),(1188,824256600089084054),(1189,4575283464424686755886),(1190,8523595835),(1191,1139538263033880752),(1192,56631627014151),(1193,118211795779732),(1194,972894630655074437),(1195,563005483322286121),(1196,572024229194244175),(1197,572024229395554336),(1198,68727664844845),(1199,8523309088),(1200,37782953708079925550268453),(1201,53331616120840),(1202,108312969494662),(1203,4501446957881608257557),(1204,8560329682332012560534),(1205,1139537712606683293),(1206,968391031027835037),(1207,968378385771675814),(1208,131407143190700),(1209,55531042119757),(1210,1783486482179801134),(1211,572024229395554366),(1212,8389361755),(1213,140204712927439),(1214,140204712624301),(1215,932341890627543180),(1216,127008023109777),(1217,68725181653069),(1218,4021840617514677665836),(1219,1837529677708247086),(1220,222105241526313),(1221,1044962122311065775),(1222,16979968157),(1223,4648863265240792809516),(1224,1148548762098712766),(1225,1148557008100057269),(1226,999917329072046230),(1227,38386863166017186210103340),(1228,68726255476821),(1229,1139540459775164573),(1230,56631627382820),(1231,463926292258414633),(1232,131400163344478),(1233,999917878961037335),(1234,1139538264577245367),(1235,118761551470739),(1236,140204712902837),(1237,140200551760044),(1238,139104999669933),(1239,76473782507623172875428021),(1240,2751701009),(1241,1148554809681100897),(1242,9408911461862038290630),(1243,125358352932996),(1244,1148539963455217821),(1245,1824027674583752780),(1246,1783495277937418316),(1247,136903627808916),(1248,139101979713693),(1249,1148536114828992690),(1250,1148536114828992693),(1251,9408965499558397796542),(1252,68725987065885),(1253,9297978721614351212598),(1254,4624854909797813294788254985568404),(1255,7674633752568625479820),(1256,70126220951332925597876358),(1257,7564011834922329342097),(1258,17114833101),(1259,936844940499099788),(1260,17114808495),(1261,7859141737249454276765),(1262,6493974569610130817159),(1263,68916557090809215412502669),(1264,53331616104480),(1265,463926291117498400),(1266,68726255534157),(1267,12483698857),(1268,130307430326404),(1269,56631627604047),(1270,463924644199129120),(1271,311990209856328229287444906016),(1272,2990405),(1273,42041521160440506020727364228263100436),(1274,56628540227631),(1275,463901001544548359),(1276,56631426162767),(1277,1765480330611507246),(1278,7674638256168252850309),(1279,3020161041),(1280,129757942767783),(1281,1062977070912258223),(1282,1148538315999994054),(1283,1148557005482746028),(1284,77077212210553992518533158),(1285,140204444541154),(1286,53332622442513),(1287,16980590821),(1288,117661771554950),(1289,55531042029576),(1290,130298906689604),(1291,7010591510958125006983),(1292,69521204589670402033369222),(1293,8486475169637499846790),(1294,68915560935102388437680260),(1295,62870636653085369849487496),(1296,1139548160047677613),(1297,56631157776422),(1298,1044961022799421613),(1299,129757876101284),(1300,16711983288),(1301,1121526065091354820),(1302,6457112614906776092808),(1303,100615448576132),(1304,12282159236),(1305,972895731307823254),(1306,69520245219352135872135336),(1307,1121527164602982497),(1308,136904701681848),(1309,4575283472122610548773),(1310,55531914567716),(1311,56631627522084),(1312,8449437547608159789189),(1313,7969961830873688367239),(1314,1148557005885464733),(1315,59380540940324),(1316,1126026915805282482),(1317,118761551708293),(1318,140202632265903),(1319,123709957603473),(1320,140204511650014),(1321,1148548761964372158),(1322,140202833731774),(1323,70126147164355531113824388),(1324,71335183677954199131553924),(1325,140203706294462),(1326,17114456254),(1327,8523276320),(1328,17114833071),(1329,1121518367436087446),(1330,34087612186641),(1331,16711999704),(1332,69827176546359),(1333,136904701681880),(1334,999917878962176135),(1335,1121518367436087431),(1336,1040453574143393927),(1337,1139538264443338916),(1338,71335183677961895981514920),(1339,69822679785494),(1340,71335183677961894706487477),(1341,123709555343567),(1342,139104127328388),(1343,8191322758109539254407),(1344,549493036112338997),(1345,118761551200403),(1346,139103590383803),(1347,8523276336),(1348,1148541614736162970),(1349,8191286718314249896081),(1350,999919528296767623),(1351,7563957791726800871560),(1352,38387896242240906133602348),(1353,1148557008569802909),(1354,1062977069301235887),(1355,6510067741),(1356,1148545462288638128),(1357,69521425955105635693084806),(1358,1013431972686733341),(1359,999919528296767638),(1360,1148518522240155798),(1361,1648386740299874343),(1362,126457663250599),(1363,22542404427784),(1364,8781695110963098566724),(1365,140204712640623),(1366,79169535377449),(1367,98967322140813),(1368,10256777048639016419346),(1369,1031424932129874068),(1370,1148517422661345425),(1371,255032272667680624427061526532),(1372,1139540463600345245),(1373,855785096552431751),(1374,1837528577726980174),(1375,1148545463832068262),(1376,8560329705972452221100),(1377,136904768757973),(1378,71335183677961894102401192),(1380,1139547610291798184),(1381,88859848212345678522023942),(1382,9335183032362355581100),(1383,9187437916045448609949),(1384,1842018980395655174),(1385,68725986992196),(1386,1148557009173799084),(1387,139104999694510),(1388,1139547610292060348),(1389,8191178622027588354190),(1390,563000534513369133),(1391,136901614297140),(1392,56630687997974),(1393,828762948495523990),(1394,130298906689572),(1395,950360688592978068),(1396,9335097462319832539309),(1397,136351858475049),(1398,140204712976574),(1399,59928753053766),(1400,140200484135007),(1402,1130525566690705558),(1403,77077802650529023699435670),(1404,1130525566757953686),(1405,572025879535558743),(1406,140204713132254),(1407,37782621617138756137369644),(1408,46732935602205),(1409,860291444757594268),(1410,131406002446470),(1411,138003005079700),(1412,9372008966515296960686),(1413,116561924366501),(1414,1139538264174731440),(1415,140202632265851),(1416,824258248953725061),(1417,454893802491289620),(1418,1837521980522930254),(1419,91816133902423),(1420,454892702778163205),(1422,16711606441),(1423,139102919237789),(1424,1040432131183337622),(1425,139101979844796),(1426,136903694672053),(1427,123709488275589),(1428,17114603665),(1429,56628540219439),(1430,60480052543575),(1431,60480052568151),(1432,117107921150021),(1433,7858979559828005453894),(1434,1148557008368713906),(1435,16980025517),(1436,4649011904371877331020),(1437,140204712845493),(1438,68725181407261),(1439,9261094287949012394078),(1440,8781695141208057848015),(1441,1130507972356915350),(1442,14315123789751604518916),(1444,140204712927413),(1445,9408852905719624155286),(1446,123709957972128),(1447,123709488275652),(1448,8302034716959037333646),(1449,38386900045993434027507756),(1450,309514329703929954547395837996),(1451,119311306784854),(1452,191870819483724),(1453,56631425835015),(1454,136903760986196),(1455,140204712976565),(1456,628944875140655635248625090734),(1457,30225101070441715888963590),(1458,8191340761509778399382),(1459,10469777441),(1460,999917878961954963),(1461,16980476083),(1463,69824827506767),(1464,68725651382341),(1465,55528894382125),(1466,846777347407683748),(1468,1783478785128718412),(1471,68726725247027),(1472,959382182505652357),(1473,117661570228361),(1474,140203236565158),(1475,463904850171043881),(1476,463901001410486280),(1477,4827785482278566801817606686490711),(1478,116561924366485),(1479,423386199232012307),(1481,9187491977934352736390),(1483,67627347927127),(1484,572013783363805225),(1485,572013783833829438),(1486,463926292661051433),(1487,238717171281231877),(1488,68726725238869),(1489,1004372540053184550),(1492,8523849836),(1494,60480052510807),(1495,56631157776435),(1496,55531042127892),(1497,88255311515560969450618884),(1498,3959857188),(1499,34088820334630),(1500,572024229798330447),(1501,572024229798355023),(1502,14942326625993236824068),(1503,69825901322327),(1504,2140043011473245519876),(1505,55528357437448),(1507,463926292795170823),(1508,454917444944371744),(1509,8523726907),(1510,1842033274382549031),(1511,855785096552529959),(1512,68726725271643),(1513,8389492795),(1515,855784546662424726),(1516,117661570228375),(1518,436895898468458528),(1519,1564704),(1520,1013431976379195575),(1521,222109872152620),(1522,563017029469773901),(1523,140203101831270),(1524,67627347927078),(1526,463922444504588329),(1527,68725986926624),(1528,240189082819664412155060797484),(1529,14647106637931078631428),(1530,279253417023840293),(1531,56631426015279),(1532,25994192765705135744663556),(1533,116561924366473),(1534,55529028624425),(1535,53330475032593),(1536,8191322758105713942663),(1537,14647097629632178044934),(1539,391858252256043027),(1541,140204712927415),(1543,69521425837986203972141206),(1545,572025878461669447),(1547,55531176370196),(1549,140203236532407),(1550,140204712976567),(1551,8389353557),(1553,1639370194458026028),(1555,13429792690595730858028),(1560,1139536611953852444),(1565,222105241460768),(1568,55528894341140),(1570,3320765255823787368480),(1572,1783494178157273166),(1574,4058747622506346389541),(1575,47833319546887),(1577,360325356336767013),(1580,8560329705973257527431),(1583,26391030702085),(1584,243207025671061508),(1588,28412966863737468869582852),(1589,29140078370836),(1590,15053115172981817532478),(1591,490917101146767368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c18b814d0d35 0xb2c2a8813d07ce 0x27cc17282470496 0x163430a891f0d22) (w 0x8942a58810829b 0x62427289a5048e 0x30c348891f0d26 0xb5411d82808c2b)) (q (w 0x1d1c2ee867b056e 0x53406186150d46 0x53648f86930312 0x17760c484e51061) (w 0x91a30ac0b9001d 0x20462f486538452 0x1a4c2ee81ed0d45 0x53648f814d0d32))) (q (q (w 0x7b612581c705d1 0x53634885870299 0x190622487210c81 0x31c137803d07d1) (w 0x247e16f8ad6807b 0x25a42a180d51421 0x263415a82190a46 0x62427289a512d6)) (q (w 0x15bc4d08b8a92d7 0x15bc49485550ab2 0x268617f83489253 0x21624f9c18d1319) (w 0x18c4316855d01aa 0x6340de8135112e 0xe8433948598a46 0xce419b82eb061a)))) (q (q (q (w 0x225e59883348ce7 0x1d54341836f12e9 0x131c26b497587d2 0x2846071800e898f) (w 0x26344b5828f10b1 0x24a60c6892890b3 0x1d541f281f30e41 0xedc3e7475592ea)) (q (w 0x100c533496b8b02 0x1dce522877292eb 0x15fc563c91f15d9 0xc5c44b83e295e7) (w 0x18fc2e786830066 0x116c1a4834b0682 0x187a18bc44108ca 0x912232c245027e))) (q (q (w 0x4a454e46838032 0x1460288672912f 0x1a3c31184e50b96 0x1a141c582130422) (w 0x142339ca4f0922 0x17a427285cb0722 0x84c108868f0c46 0xb1433981370d0a)) (q (w 0x225c17282e90596 0x1460df8695062e 0x11341d78c690ea9 0x2ccc2a489588423) (w 0x144227830f16de 0x27c10881bf0d2a 0x98c42c868d014a 0x53404e84bd07ba))))) (q (q (q (q (w 0x66c0bf40518d22 0x184417182451002 0x1f5416482270b82 0x31c062868302ff) (w 0x144349822714ee 0x1a8c348814d097a 0x175c05740518d32 0xc5e341819b8b7a)) (q (w 0x4c21c8c3b1171d 0x30c3428b210266 0xe9c17583e50f9a 0x1a541ea83db0abe) (w 0x19f43cd4131837e 0x1d542e1803b189e 0x4c434680a5013e 0x6fc34a809d097a))) (q (q (w 0xf7420482630892 0x5342ee868f08ee 0x2940bf41318d22 0xe440df84bd062e) (w 0x1a4c1138449007a 0x1a8c0a680510262 0xec41f2403d8d22 0x1e6a028c19b18c2)) (q (w 0x1c842d8816b0f6e 0x4c616484490f26 0x6920bfc9f31061 0x1d540b585c300a6) (w 0x98c22484bd1062 0x5fc34680a5013e 0x1a3c564869b028a 0x25d434c8691163a)))) (q (q (q (w 0x1a5427186a3029a 0x4c20a6c03d037e 0x5b43d64131844e 0x4c4349416d859e) (w 0x1a6434884e3029a 0x6fc34a803d12ea 0x4c614a803d8d46 0xb040a6ca970d19)) (q (w 0x4c434c8aed0142 0xb645a140a1807a 0x1ee038807a8263 0x1e1c330809d11ad) (w 0x2dbc47987b482ff 0x8ac00d82ef0422 0x1e54330824b0aa2 0x1dec1254211828a))) (q (q (w 0xdd44c342958cc2 0xbbe0398740859f 0x13f418bc4dd0ff5 0x19f604e87868ce7) (w 0x1a0e345839d0a81 0x1502345c57b1351 0xdec3a0c50503a2 0x23b452e864286f7)) (q (w 0x29844ea857f15ae 0x1d562bf891e8c87 0x1dee13c816b1181 0x283c05685811341) (w 0x1ed632186a2815b 0x16623dbcb370bbd 0x1e542ab854f15ca 0xf4a0bfc14502fe)))))) (q (q (q (q (q (w 0x2742f647fb8aae 0xe142a0480187b2 0x1ec2418c3990c12 0xdee2928ad506f6) (w 0x1bea42cc45914a1 0x5d446048d796be 0x2b5436b88d7123f 0x1d1c3a487b90a4e)) (q (w 0xbe246bc6f90d7a 0x2d24351495988ea 0x1a4c50388d4930f 0xcfa4d4cb370d46) (w 0xedc22c83d9122a 0x1cd44ea897b0692 0xbdc255428d851a 0x224c4604147828e))) (q (q (w 0x1c4219fc31507d2 0x2a540e14735875e 0x15542c1851913ce 0x1a7228cc4eb09fa) (w 0x1db43984893965e 0xa6c46647318cb2 0xd241db84591512 0x1a8c4ea87470cf6)) (q (w 0x23364bd86a28edb 0x167414d8505056d 0x16041db84190b32 0x2b628c80ac8537) (w 0x136a20ccaf110d1 0x63e297818f064a 0xc9643482c10bb1 0x29e228cc093017d)))) (q (q (q (w 0x28a43b18ac90aaa 0x176627484fd141e 0x16842ce89e90ff5 0x29ea3fdc253017a) (w 0x2b0a398c7310732 0x2cdc46a491589d2 0xc54444843c93d3 0x162c16a443d82ea)) (q (w 0x1b2646b86c89113 0x26aa3aac7551069 0x1d5241aca5d12b2 0x2bc23aacb2f0a22) (w 0x2e1c0fa8a230582 0x1d5435f831502ea 0x5c449e851c83eb 0x230459787110cde))) (q (q (w 0x1544044801b0b82 0x2f1c3ed87950496 0x22624c85a3028a 0x1d5616e8aab165d) (w 0x1b62044c0890d72 0x27540fa8089125e 0x7d63ca86c08113 0x294246bc57f158e)) (q (w 0x89c46b87010af6 0x1d6246bc9d50afe 0xedc279834906f6 0x8942a78b350952) (w 0x1b040fa86db028a 0x172a0fac9d5093e 0x8ac00d898911e6 0x198412585510452))))) (q (q (q (q (w 0x1ae2479c1450f2a 0xb0417188f3183a 0x22446b81f515da 0x1c0460e86d883eb) (w 0x22604488d703ea 0x19bc31084430e69 0x4b44f68bc90a3a 0x2cbc13081790d4a)) (q (w 0x7d624c86b71182 0x1ae62dc82f91049 0x7d62d1891f03e9 0x2bcc4ea868b0d99) (w 0x1b2a0fac1f5104b 0x7d64ea81f50d16 0x1ae2345c7550d8d 0x2cba2bdc57f0af6))) (q (q (w 0x2754345857b0a22 0x209404486c903ea 0x20ac1a4457b8112 0x1d2420482d50cb2) (w 0x7d42bd86d90d96 0xf744ea80890d92 0x9a439040898ac6 0x7d6511889b0e22)) (q (w 0x1af41ee86c50d76 0x15443ca457b97fa 0x1e54362468b8e22 0x7bc16746b9844e) (w 0x1c842d8879b06de 0x112416487d5129a 0x89c2bd8b730d72 0x15445b9817c8af7)))) (q (q (q (w 0x1c4428a895102fb 0x25344608b2f1136 0x1ae635184490d16 0x1ae4120803d0e15) (w 0x90401e86c08d93 0x15ec35c86c90422 0x23cc17142118112 0x1bec3458b2f0b52)) (q (w 0x84435e86ff0142 0x912108c2410112 0xec42bdc5c30286 0x226c38881770aa2) (w 0x112421e868b9446 0xf4380443d8d7e 0x84437c8705087a 0x7a01ec0890482))) (q (q (w 0x311200fc1bd0436 0x120c2ad838d083e 0x121a108c12d090a 0xb9a20fc38f085e) (w 0x1ae6163843d8416 0x241435ec63b1875 0x12a419682be8d83 0xba44a581c7095a)) (q (w 0x2cdc46a81e30bd2 0x241420f8485071a 0x1aec352894d025a 0xafe1ee858d0d8a) (w 0x12141c686c10d19 0x2d9c22482610ab6 0xafc3518449129a 0x22401e869104c2))))))) (q (q (q (q (q (q (w 0x186c02a8bc2857f 0x7bc28d866f0b82 0x1c842d8882d16de 0x1cb41648391018e) (w 0x2a9a196c94d123e 0xafc34c451b80ae 0x24141c686bc857f 0x4b44a6855b090a)) (q (w 0x1c1413084490d5e 0xafc37c86bf0d96 0x2c1a01ec089007a 0x2263c38599013a) (w 0x19bc47b899f0a39 0x16a4626867e857f 0x126417482e5058a 0x10f6165843c8cff))) (q (q (w 0xba41c582090a81 0xe7434246af890a 0x197c10d86848d77 0x1aec3a08541056e) (w 0x16ac28886af025e 0x20044d086a30892 0x155c27e87430482 0x283c2c085830ade)) (q (w 0x95c1ec42b78ec6 0x84c34142578972 0x268429482e90412 0x27a4618812d04ae) (w 0x12842c686c30da2 0x16042ab874309fa 0x1aba25cc763141e 0x1a944d0812d0a52)))) (q (q (q (w 0x1adc13089e904ae 0x283c2c0855709fa 0xadc25c84490ec6 0x86c58b88948d07) (w 0x4bc35386870cbe 0x16ac28886af025a 0x19cc3668b990d8e 0x1d8c507856f09fa)) (q (w 0x1a0c15b84b90892 0x14445b386ae8cbf 0x197c13084490b56 0x283c2b782b70972) (w 0x70a01ec03d09fa 0xf434c42b78436 0x12e60c88278807b 0x2372298c5310af9))) (q (q (w 0x277c081457d8582 0x2d6421f465f9242 0x7e039801e887f 0xba2339c38d0909) (w 0x1efc3904683841e 0x114c1f446878a92 0x114e38883150a9a 0x2cb2352c4770079)) (q (w 0x5e42a683af0f42 0x66a353ca230e22 0xe3435346af8032 0x184c5dd863e8d4f) (w 0x1c442298549075e 0xf9606183e488a7 0x23b2309c0c517e5 0x27ea35bc2e50582))))) (q (q (q (q (w 0x2cbc460862103de 0xccc00b82fc8d77 0xb0c30d46bd866e 0x1af43198b788d7f) (w 0x17041d88c068d83 0xcdc00b80590baa 0x5e18a88990666 0x1662ad86a70909)) (q (w 0x904050869d0b46 0x175422086b68bab 0x5c1c786a68bab 0x4bc2d186a50332) (w 0x90405085d50d3a 0x1a9c23e80168d4f 0x2842ea812f0d3a 0x175635281990482))) (q (q (w 0x168c02c8b5f0d39 0x1a4420985d50d22 0x201434840598baa 0x1662ea8059025a) (w 0x130c34e84e50ec1 0x20b439085b107c6 0x1a9435184490592 0x11b4476405980b2)) (q (w 0x29141bd8b030692 0xdee4ea87470cf6 0x104e12080590d26 0x156c20984530d45) (w 0x66412080a10d3a 0x1dfa209c0590d4a 0x212c59a83a707ca 0x1a4c2bf86a5093e)))) (q (q (q (w 0x17e43dc43e580b2 0x130e11a82830562 0x5540c482d504f1 0x130c06e8b7507ca) (w 0x8d435287290506 0x120a1f2c0590d26 0xb42217c453085e 0x9fc3bb81870ed6)) (q (w 0x1f0a168c7290506 0x1ca414182d10caa 0x1a340cc842e85a3 0x1a4c35282830472) (w 0x1a441f286a300b2 0x177434e442f8826 0x16434986a5085e 0x104c34883e50d46))) (q (q (w 0x1642ed869287cb 0xf961f284490d46 0x91c122801900a1 0x1cbc1f4831d00a3) (w 0x153449c8050863b 0x1a74388831d0aa2 0x1640df80a10d22 0x8e2028c3e5025a)) (q (w 0xdec351431d8506 0x1a3418e80510892 0x1a9434983e5025a 0x28434e405180b2) (w 0xd6c1ac84b280b3 0x27a410c8946863b 0x1a3c0bf869a86b7 0x1a7448f869a82ff)))))) (q (q (q (q (q (w 0x1a421bdc68f0d26 0x4a4172417f82fe 0x104e1cf834887cb 0x1104418842f8922) (w 0x4a4543875d0412 0x16042b782c905ca 0x247434984fd0b32 0x170a01ec03d06f6)) (q (w 0xdee388889b0762 0xe5c17e8213173d 0x188431f86490c66 0x113419a8337069a) (w 0x14434c4397889e 0x182409b87b288a7 0xc5422083971342 0x1a4434e868b1002))) (q (q (w 0x155c2508051037e 0x24743478a0f0b02 0x114c01e826302fe 0x113444b867e80a3) (w 0x144c0a3837b0882 0x12645e3889303c6 0x1a6c4d4868d13d2 0x14413082630d3a)) (q (w 0x5fe3478453007a 0x2d0c29481f70a81 0x2cdc51889e90bbe 0x95c18289a10732) (w 0x1d8c50785570b02 0xf4028817f09fa 0x1e2c248403d88a6 0x5fe1db881c80a3)))) (q (q (q (w 0x226a12bc0d50501 0x154a1bdcb2f0b52 0x2cbc5cd85a507be 0x243445043978932) (w 0x130c13383968987 0x27da133c2c91182 0x6d430f85cb0c26 0x23343b645a58586)) (q (w 0xb241cb8a768bab 0xe5e34d82270baa 0xe5c3488267130d 0x1a42133c4530d36) (w 0xb444a8871102fa 0xb04162837b0b52 0x145446086930332 0xa6e4b5829a82fb))) (q (q (w 0xa6c1f2862d085d 0x1edc168429b8482 0x5f60be8b2e85a3 0x5f45cd84410535) (w 0x1a6c34982d10d22 0x99c229803d0baa 0x5f40568a0e82fb 0x9a4265403d807a)) (q (w 0xf434e40ad90d2 0x225a0bec0a1007b 0x1a6c346832d0882 0x99e16482e50d1e) (w 0x158c131828d0d46 0xa360be845304c2 0x125c1d084f310c1 0xa6e566898b0b32))))) (q (q (q (q (w 0x81c08d81090921 0x1a12084c2c10502 0xb94094812b003e 0x140c29b85390212) (w 0x6e4556401f8d1a 0xf64220830d05d6 0x15542ab892909b6 0x1662084c18d0a46)) (q (w 0x1a6c14d8109003e 0x8d459b82610d1e 0x27a401e818d0a46 0x26a4349817d08a6) (w 0x114a084c17d051a 0x114c1308267130e 0x94c442411b82fa 0x64411a89a509b2))) (q (q (w 0x1662133c9e90a46 0x7c25c88850afa 0x148c0c8823504a6 0xd2200fc26713d2) (w 0x243c2c08503031e 0x27a400f859d0b42 0x46c4d48693001e 0x98408480b5017a)) (q (w 0x7e229817d007a 0x27a2084c19104ad 0x9440d7411b8382 0xe6426c81b11706) (w 0x27a41ad89e70a46 0x46c40784e50b3a 0x17c446a418f966e 0x203c272818f0aaa)))) (q (q (q (w 0xf41ee8b370236 0x7e00f817d08a6 0x280a08dc0870335 0x1ee424e84dd09fa) (w 0xf60be801f007a 0x7e01e8763003d 0x1a7a01ec9d5125d 0xbac044417d803e)) (q (w 0x51452384ab09e6 0x1a3c34e869b0932 0x8d419f40898d22 0x11243d3878f0d26) (w 0x5f434c869b0f6a 0x63e04482410d1e 0x1a720d8c38d132d 0xb142f4418f831e))) (q (q (w 0x21c43fd87308383 0x63c044817d0806 0x1e3c22482108113 0x28412088730d1a) (w 0x22405082610d1e 0x63e3da817d0d32 0x5f40c789750111 0x63e0a28a3c8113)) (q (w 0x1d1a108c0bd1169 0xff41f942619172 0x14844634267876a 0xa6e19583fa851b) (w 0x102a168c0d904f5 0x1e641e5432d876a 0xd6e00a81a2867f 0x66a1bdc4f30b25)))))))) (q (q (q (q (q (q (q (w 0x171431f8c49084a 0xda42a683e2872f 0x221419443a193f2 0x135c13e852107de) (w 0x1340c943ef89aa 0x1ba21f9c4d509a6 0x41454f442f8cb2 0x10bc0df86f50f02)) (q (w 0x14dc2b2442f891e 0x122c21785810b32 0x114e00f8694885f 0x2a7c34b44b9837e) (w 0x123c21784b9020a 0x4143c08696820b 0xa02082c42f0972 0xbcc4a1442f809a))) (q (q (w 0x12d40eb8ac48973 0x41622b81048a6f 0x14e6295832109a5 0x15f624e84df09a5) (w 0x17563be804d1709 0xb9a2edc0bb0c49 0x137c25b45dd926a 0xd0c1ac8b608bf3)) (q (w 0x6fc00f86e28687 0x63c2a68bb08c27 0x19262748a568c5b 0x50452381c90345) (w 0x195649e87108283 0x14442dc84411445 0x13f451346598996 0xebc20683e28cf7)))) (q (q (q (w 0xd3e1a9834e8cff 0x11421a9c3570875 0xc44199468b8e8a 0x6c47546a593f2) (w 0x1ade2bf889e8d4f 0x2fe2361c5130d15 0x1b1611380a30156 0x852363c36d0bd1)) (q (w 0xe1c57b46278c4e 0x300a1c3c1270706 0xc642e246c98146 0x155c292829a8d97) (w 0xcaa14dc5b70b72 0x117c42a46cd86f2 0x1bd622b848e8da3 0xca237fc0d91541))) (q (q (w 0x36445647058e7e 0x1cbe03280f88e5b 0x1cc61d78bd107c5 0xf9a39fc45714d9) (w 0x15243d543e78a92 0x2a43c147418b22 0x2fdc4f1474590a6 0x210c3ca47478932)) (q (w 0xa9609782a48e93 0x2c22146c3210519 0x73e0de81cf03b2 0x25520ecc1750fad) (w 0x13fc2594755805e 0xfe23b0c4e90ebb 0x2af23b5c381070a 0xba230ccacb0c32))))) (q (q (q (q (w 0xae4081476d8392 0xd3417e42b981f6 0xf3417585ec869b 0x17b622b8a9e879b) (w 0x26822fcc49d0bf1 0xfb42be477788d6 0x260c24343ed893a 0x144452d47818852)) (q (w 0x1e661d189d68f17 0x2fa3d0c3a3129d 0x229412640bf8012 0x26604c82a28f6b) (w 0x15f426a804d0e09 0x3e22bec4df093a 0x2a3419547b781ca 0x3641fd47c3940a))) (q (q (w 0x1df42ea83288faf 0x18ce31986bc8ff7 0x11be292846f0f61 0xa32176c2ed105d) (w 0x1efc2d7428d89ba 0x16ac1b783328f63 0xc7a3dfc44b071a 0xc7e1998339006e)) (q (w 0x1202396c1330e59 0x298a400c44b071a 0x26a3cfca6f0f3e 0x3405f409b81d2) (w 0x1fe038807e817f 0x17a2074c30512a5 0x15fc57e48058eda 0x292c3cf89be901f)))) (q (q (q (w 0x29fa3cfc3b507fe 0xb245ff481d81ae 0x20ae5ab83d4904b 0xa6014835f060d) (w 0x7e21d0c3670741 0x2ea20e8c29903a2 0x27c41a641f989e6 0x740e684a51846)) (q (w 0xca41bf89c6803b 0x96c13b85d0869b 0x80c1404277846a 0x135a101c18d1116) (w 0xef4006849d160a 0xa6413a825a8ba3 0x944367482d846a 0x2c24e84170e2e))) (q (q (w 0x25c1de83b90aae 0x20b42e884d4812f 0x25624e8095012e 0xa041c080d30651) (w 0xa8400684d709aa 0x127411a80950ac2 0x1c5c12a802c812f 0x25c13b80b50126)) (q (w 0x1584151829d0542 0x25611a849d012a 0x77412f80b50059 0x6340e18161096a) (w 0x25e04a8235093a 0x9f40e1825502a5 0x25411a80930406 0x97a049c49d012e)))))) (q (q (q (q (q (w 0x25e0b084b503ba 0x25c0e180cf0405 0x8d424e80950126 0x59401688b48127) (w 0x70c1df88bc812b 0xb4280834704be 0x240b284b50652 0x1ee4566859c816b)) (q (w 0x64426b804b0406 0x3c24e8ae9046a 0x437141538126 0x77634b869f15f6) (w 0x1bdc37680010e19 0x131c44541dd83ba 0xb412f87b9031a 0x12740a9800902ca))) (q (q (w 0x54e0ee86a1046a 0x222c0c880b5001d 0x8d424e84d509a6 0x77628f80b58126) (w 0x12740b0802d012d 0x14d42454097846a 0x10541a283070966 0x54c1508561077e)) (q (w 0x12c1428281080e 0x12740c884d7110a 0x2d42888093046a 0x7740e18093001e) (w 0x10542454255812e 0x148429a85610692 0x97c0a98407053a 0x12d401682850606)))) (q (q (q (w 0x9540b28095096e 0x8d424e81c303ba 0x25604b80b50a22 0x14bc1018bd909ad) (w 0x8d424e8095031a 0x1d741a44095816a 0xa842b083b71342 0x1344194804b0502)) (q (w 0x262c51281c3046a 0x2d62908095093a 0x6440a9c165001d 0x80e41d800e83bb) (w 0x135c0eec19103ba 0x25424e8093016a 0x3c0b28202816b 0x12740ee84d48407))) (q (q (w 0x25605a80950126 0x2d624e80930405 0xd220eec32718b1 0x80e00783030a42) (w 0x1e5c1018153096d 0x134c0c680970386 0x2d4049823509ae 0x54e24e809503ba)) (q (w 0xc0c1a487971581 0x25c0078165096e 0x77405a8093046a 0x2540a98321093a) (w 0x6fc34b409389ba 0x25e0008696812b 0x2d6073845b16a1 0x54e0b082b104bd))))) (q (q (q (q (w 0x1a3a0c6c0db1151 0x25434a420389c2 0x95659e8852812b 0x12ca13bc66d1845) (w 0x10343d142a19342 0x16bc2d681e906e6 0x15c42c9835705c6 0xd442f442a38f1a)) (q (w 0xba4172859703ce 0x1e4a194c1151246 0x137c1f643b98a96 0x22fc551873c87db) (w 0x105609c8a4e880f 0x156c2418b550909 0x9b4326826e898f 0x1fcc178864a89c3))) (q (q (w 0x221c311834f0b96 0x7242c942f18a2a 0x12fc135452f85c6 0xbc41ef822d0ce2) (w 0x1c6447f84c3089a 0xbc21efc899062a 0x16a41c88711075e 0xc5444c83df059a)) (q (w 0x13e417b833285e3 0x2bba17bc63b06d6 0xe461a787f306a2 0xbdc1b5860f0b89) (w 0xf8c1d783b10bd2 0x2d4c336889107d2 0xbde31183750c3e 0x26a1efc46117c1)))) (q (q (q (w 0xeec39f409b847e 0xe1e23a8386847f 0xd0a1f1c1331159 0xbcc3a7434386ba) (w 0x12fe16385dc87d3 0x108a261c0bb0cbd 0x17f2211c2eb078e 0x7dc1f945a989e6)) (q (w 0x21621f9c53f09aa 0xb5446545d18b0a 0x1fe40fb84d485ab 0x6f445845dd8aaa) (w 0x1be43ed86fa8c1f 0x15cc20685948c97 0xe7c1cc83488ae7 0x1bc40df86e48c9b))) (q (q (w 0x19c61c78bdc8cbf 0x1b3e035850706c5 0x29b2371c1c70951 0x1c6c1f9473f88be) (w 0x289c24e816502b6 0x1eba0b2c4dd0bfa 0x4ac53243f389d2 0x1d3e1d289ce8e37)) (q (w 0x1e321b6c36d1825 0xda4448475d81e2 0x5bc0e1436b86d6 0x20b606d828082df) (w 0x5be2ae823b02dd 0x132a417c2ad0b3d 0xfba0f9c1eb03e6 0x27d42d243ef8312))))))) (q (q (q (q (q (q (w 0x1ed628f87b48b4b 0x20c62c2846d0b6d 0x1b7a142c2850ad5 0xf3c1e583ab075a) (w 0x15ae1b783368797 0x2392421c23504f9 0xbcc1e78bb106ae 0x77c1b0850e90ab)) (q (w 0xd8627b8ba883bf 0x19e2287c4490eb5 0xc3c4b1475b979a 0x20f641e826c90b3) (w 0x28d2430c30107b5 0x88415b4885916e 0x222e49d8590856f 0x1d7a449c4e90ac9))) (q (q (w 0x153c48b475f825a 0x2e0c45189d0913f 0x22961648a969147 0x121a13bc37504ed) (w 0x110c24148a9871a 0xd0427c8ba0915b 0x1db45d448b18cda 0x21260328848916b)) (q (w 0x16ea45bcb430b75 0x8062ab83a70402 0x13461fd84d10b75 0x283245cc02903c1) (w 0xe841a048bd825e 0xca61948486918f 0xb9c0f281e90995 0x5ac45b44cb83e6)))) (q (q (q (w 0x131626284c90a22 0x10b424083510b21 0x12061ba88b086a3 0x9c22c8c2c70b91) (w 0xb240ba82911346 0x11e1c180468b93 0x1bca1c1c4630c11 0xee42d646f395da)) (q (w 0x28921dcc2c902ea 0x1bd2458c49d09ba 0xb3414b46f587fa 0x782166c579045a) (w 0x2fd43e24579827a 0xe8c2818362916f 0xaf615e8690919b 0x1f3a1f6c51f07d9))) (q (q (w 0x7ac0bd445b88b6 0x5ee113873304de 0x1aaa3e7c45f05a9 0x92a355c6ad0002) (w 0x1bba46acba9039a 0x90414546138c26 0xcbe017832e91af 0x262c143816f07dd)) (q (w 0x1a8a0b7c49d09be 0x23965ae83ef95f6 0x137c126851107dd 0x40a1f7c49d1416) (w 0xc5e24e83170a6e 0x13fc396846b0691 0x1a1409983170a02 0x1a3c3468697054a))))) (q (q (q (q (w 0x211404e82550a42 0x23941f786910852 0x5bc04985111416 0x1a8426f849d049a) (w 0xb74418416f94d6 0x14de0508696862f 0x1a4c0b78b1d0bb1 0x23962368b6482df)) (q (w 0x1a62181c3030691 0x162420b48eb8806 0x1ad65d486b4882f 0x1ad2479c1350571) (w 0x23cc34a869104aa 0x1404557802b0d32 0x28ac2fc864909e6 0x1a8424e8a0b0126))) (q (q (w 0x29d2015c8eb0bb2 0x15f2197c4b5065e 0x122620084890a6a 0x135c1a48275082d) (w 0x15f438282bb070a 0x137c24e82b90922 0xaea1c2c0090126 0x1fd42a142bb826a)) (q (w 0x137c2c483030a42 0xd1c5c988748607 0x292415383bf04ea 0xe1409482bb0606) (w 0x2e3401488730bb2 0xc1c004800b0476 0x70c04c848909fe 0x262c049832f0a02)))) (q (q (q (w 0x1a6424e840109be 0x1a4c533802b11d6 0xae349820502de 0xa5204cc2050d25) (w 0x2a4125416f828a 0x155442f4205828a 0x1a5211dca0b0a3e 0xac34d8691125a)) (q (w 0x1a642668ac30d1e 0x9d6439828709c6 0x1a4a14ac8190205 0x125c0c7427584ea) (w 0x26342e9418f8d22 0x1a6c0c7898b0c5a 0x133434880990d1e 0x1a5401584e30d26))) (q (q (w 0x63e53383ff0d42 0x1a4c27184cd0a6d 0x6f410d85c6854f 0x63c15386a08577) (w 0x2d742148748831f 0x9d4015868f0d36 0x1a440c78a670132 0xa9e2718693099a)) (q (w 0x14c2eb88590c39 0x92c0a3819b015e 0x1e54115854f028a 0x1d2420e8431085a) (w 0xf7423b84050782 0x264347802b0d36 0x13343488a67054e 0x9d40c784e30d26)))))) (q (q (q (q (q (w 0x20dc18782f68057 0x148419084d88133 0xed41ff83d2828f 0x66e4308348831f) (w 0x1ac08181070201 0xd244f388648203 0x1ed4236847505ae 0x41e273851f1366)) (q (w 0x41c13ac85d0d45 0x2d7453341078056 0x2d5a083c107054f 0x41c3508a670142) (w 0x28614486950ac6 0x2ce4df80b30c29 0x41e34a87910d2d 0x1a540508ac30d31))) (q (q (w 0x1b4050c1cb09ce 0xe4362406d8d2e 0x29dc3ea82490397 0x21ca124c2270592) (w 0x15542cc42898512 0x51c47d834885af 0x2ae44c68503030a 0x1a34181c06d09ce)) (q (w 0x284214842b0d42 0x1b427387ae860f 0xc1e1838699065f 0x9aa1c2c40114cd) (w 0x72e113826d0396 0xa243488307108a 0xac050806d07ba 0x1b416087b480db)))) (q (q (q (w 0xcbc34c878d0d46 0x91a036c30709ce 0x28411383030ba6 0x1a8401582890d22) (w 0x228c457406d80da 0x15f41d2852110c6 0x82410981290d0a 0x1a3c13182e305ca)) (q (w 0xb2426f87af00da 0x127450586a30056 0x229c34240a18d32 0x216a144c38b074a) (w 0x4d414484910882 0xbcc2ca84370d1a 0x1a8a144c5710d32 0x1a3c01582890476))) (q (q (w 0x1a644ba869500da 0x286050869b0d42 0x2844ba83850129 0x14ac52940a18d32) (w 0xa260a283e88477 0xf52181c39d0a85 0x1b42614307876e 0x165a197c0a116ce)) (q (w 0x206419743858852 0x21cc28f82bb0516 0x138c036802b04c6 0x284097868516ce) (w 0x16341c2869504ea 0xaee250802b0142 0x1ed2197c1171399 0xaec42e86a317be))))) (q (q (q (q (w 0xaee271802b0142 0x2844d9810f0f69 0x1e74346410f89c6 0x43e0878274877f) (w 0x1a5c01580a10576 0xac08780a084eb 0xac42e80a0821f 0x2844018a668577)) (q (w 0x1a5405d832e882f 0x7443af868d082e 0xa2c2ae853d0716 0x147c4d987b50a76) (w 0xaec35188731416 0x128413a84f3021e 0x1b401582630142 0x282087c4e30d2e))) (q (q (w 0x1a5c087869b07de 0x9d616488b6821f 0xb0416487b50d45 0xaee27180a10056) (w 0xf7415388df0141 0x236c51b410f821e 0xaec05085710d36 0xfb434d42a7821e)) (q (w 0x43e08782a70d46 0x127408789af0d41 0x98c51c828b09be 0x1c8a153c06d0056) (w 0x28dc15385810b06 0x28e41458ae90142 0x1a84036802b04c6 0xa9e24e84df021e)))) (q (q (q (w 0x1f4c51582511645 0x28e414582a70a12 0x1a84036802b04c6 0x94626f849d021e) (w 0xedc524824f0b3d 0x94434d424f8b02 0x125c34089e884a3 0x1a5417980a1094e)) (q (w 0x1a84271869104a2 0xb5c126428b821e 0x932153c4e30a46 0x1a8c2aa856f11b6) (w 0xa9c3dc87590b36 0x138c15d828b09e6 0x43c35080a10d22 0x1b4347802b17fa))) (q (q (w 0x2d5c533402b84a2 0x128401580890ac6 0x43c350806d04a2 0x1cc16f81248057) (w 0x23e440c872e80db 0x22605880e300da 0x1b407c806511f1 0x2f43aa8ae68143)) (q (w 0xdcc34540b19236 0x164a087ca6901c7 0x3c4123424d8bde 0x9461138a5f0f1a) (w 0x27f2145c2c30b21 0x2cec34842a7856e 0xb5e4d083d28577 0x1a42196c32d07f1))))))))) (q (q (q (q (q (q (q (q (w 0x10241ea425984b2 0xfb623a8a8a865f 0x210403c80430d99 0x2f8a1f7c04700ca) (w 0x76c1a44417916a 0x4cc03089530602 0x12262ed869083b7 0x202a248c0bb0d21)) (q (w 0xe7c24544c388ba 0x13f44d085fc899b 0x1366239876e89af 0x19ca26fc41d1159) (w 0x209c34844e3888e 0x1426418834889cf 0x14861a384690f85 0xba40f381ed1021))) (q (q (w 0x1074241452b85ca 0x14de2a8824c8a6b 0x49609281d100f1 0x13ea05dc0bb0529) (w 0x1db41748593038e 0xa56157869083a3 0x1a420afc15f0d21 0x974348415582aa)) (q (w 0xabe38a869084bb 0x1a4227dc7170d21 0x97c348425b84b6 0x150e39c869084bf) (w 0x1a4205bc0b70d21 0x2f4348425384a6 0x5660ac8690817b 0x1a42141c2830d21)))) (q (q (q (w 0x8dc3484235846a 0xaa61548690846f 0x1a42155c2ab0d21 0x584348415b82b6) (w 0xa3e120828e82c3 0x1a420b3c24102cd 0xac434842b38566 0x15f640686908563)) (q (w 0x1a422c1c8230d21 0x1fbc34845898fbe 0x166e40c86908b23 0x1a422e3c8150d21) (w 0x74c34845d9913a 0x176e40f869083a7 0x1a422f7c7b90d21 0x246434845f99176))) (q (q (w 0x187647e86908c2b 0x1a42324c6670d21 0x25b434846679326 0x1a2e49086908d03) (w 0x1a4235ac9c10d21 0x26e434846c5934e 0x1c564ed86908e0b 0x1a4238bc7850d21)) (q (w 0x27143484723918a 0x1ce63f086908e5f 0x1a423a4c8130d21 0x2a4c34847559482) (w 0x1d7e55986908eb3 0x1a423b6c7c90d21 0x2ad4348476f959e 0x1ed659b86908f0b))))) (q (q (q (q (w 0x1a42208c4110d21 0x1ca434847b9963e 0x1f0e5c086908e53 0x1a42354c6a90d21) (w 0x9042e947c997ae 0x195e32b86908ba7 0x1a42328c6510d21 0x23e434845e78bce)) (q (w 0x32606486908fa7 0x1a423b3c7670d21 0x8e434840dd81ba 0x1f7e5af86908473) (w 0x1a422dfc5bf0d21 0x90402c47758eea 0x1f864f4869080b3 0x1a42130c2610d21))) (q (q (w 0x90428c47ef964a 0xae612082b88a33 0x1a423faca1d0d21 0x289434847698ed2) (w 0x54e0a986909007 0x2fa2ffc2410bfd 0x84434840bf8482 0x24e04986908423)) (q (w 0x1a420b2c1650d21 0x2c4434842419086 0xa161428690901b 0x1a42408c8b10d21) (w 0x224348424f849e 0x28605086908113 0x1a42058c0b10d21 0x1e0c58c40bb8176)))) (q (q (q (w 0x38c38c42fb85f6 0x92a071c5710b5a 0x12ea348c0ab11a6 0xd6627f854506b2) (w 0x1f4a3c1c0750f11 0x97a3c4c59b10ee 0xb5a409c2370552 0x166a16bc3fd076a)) (q (w 0x1052036c0a100da 0x109436140a188b2 0x1b0e3c688c90e32 0x1b0e36184390f19) (w 0x9aa40ac1351699 0x7243714819913e 0x161423485b28dc7 0x68c0e48ba88b67))) (q (q (w 0x29f45a7481f827e 0x1a82411c5a1164e 0x17b44d04827837e 0xed41fe8b4f07ee) (w 0x20660ba88188bdb 0x31ba355c6ab0d65 0xd5c27c46b3827e 0x21662ca85931087)) (q (w 0x16b242fc9bb098d 0xa2c305486197d2 0x2ac0e587c50c17 0x21142118ad290c7) (w 0x1a0c0e044238852 0x7060968a97087a 0x9c401d822f0195 0x17940ba88190f26)))))) (q (q (q (q (q (w 0xee164861f059e 0x2ed45e981451085 0xedc1a442cf836e 0x12e025842e876f) (w 0x10be28081610975 0x1242130cadf04c1 0x15641978751051e 0x105c172432f8aae)) (q (w 0x2662b88098882f 0x97a01bc0370b9d 0x210e14a85cf82be 0x25fa439c16104bd) (w 0x14d243ac78500c2 0x24ec4bc4877888a 0xeec22d489d8bd2 0x2dc081445b8b0a))) (q (q (w 0x71c3e2489f80c2 0x21e411f832a9147 0x15441e6423f8802 0x2f2a1e6c0a910a6) (w 0x21e64c2894506e6 0x79649281e517d1 0x8fe0158347047d 0x1f3a1a3c047024d)) (q (w 0xe439948a782c2 0x2b7443140398f5a 0x13e2431c845044e 0x165c0a8860d0cda) (w 0x1f942a4817305da 0xbb642280ab0942 0x1f94176854b15b9 0x13e636483ca85db)))) (q (q (q (w 0x5ca306cbe3152d 0x10a42cb8ad3094a 0xbee05582fa894b 0x298426c82ad12f9) (w 0x151c50a859e8cdb 0x151c3df48ad8ade 0x12b625684ab1256 0xeac1e282731255)) (q (w 0x154c207892a8757 0x90c1d583c912c2 0x284a1d5c1cd11ce 0x16821b3c33906ce) (w 0x90c4b3440f8566 0x1a52121c4a30b1e 0xdf45a045538ba6 0x22be179869a86fb))) (q (q (w 0x21c2458c01f0129 0x22d604a869f099e 0x1ccc30882c70d7d 0x89c002808709c2) (w 0x9a41d888a0800b 0x2e40ed42698b4a 0x13863b2893083b7 0x20dc1b5836d1665)) (q (w 0xa8c27a82c516a6 0x1a5425e84911752 0x24c34d895d0002 0x2d4c04c45a58ae2) (w 0xa8c21c82c50133 0x1694346878d1752 0x24c34d895d097a 0x16962b880e10ae2))))) (q (q (q (q (w 0x144c54884490875 0x18462b88b2f12ba 0x6a419b801d0669 0x1d7c34782130f66) (w 0x2ea433f86110d36 0x1a7418a83910f1a 0x20200ec6850b4a 0x39403a839d056e)) (q (w 0x21444e980fd0692 0x2bec34c40fd8266 0x86c44a83a50a22 0x5ac07e859b10da) (w 0x7340d481a3009e 0x124417182c505ee 0x3f62b880e10266 0x83c0d4c8791521))) (q (q (w 0x1a6c3af868f01fa 0x2ea4070867f0c22 0x3b4248801d0f1a 0xc541c883c10ae2) (w 0x85200ec5a50d3a 0x22fc3148337033e 0x113c43c8abd0c8e 0x3f618a81c91522)) (q (w 0x67e31f86470c65 0xdac289844f06e1 0xb8c4ae8be28437 0x105c09580fd033e) (w 0x19fc218821b0c76 0x1a343c68ba901c2 0xf0418a8391003a 0x1a842d2869d0ae2)))) (q (q (q (w 0x740008694803b 0x761ee88b10d46 0xa0c2f3872909c1 0x63438b40fd846a) (w 0x63604982350fea 0xc9c16088dd0b39 0x1c5c1298191105a 0x17bc4d642f7846a)) (q (w 0xb0446e8b210bbe 0x64406d882d064e 0xbac4a94191846a 0x241420f813d095a) (w 0x1a345b3825f038a 0x2c8442685ef0386 0xf541fe86990136 0x63417b800f01a6))) (q (q (w 0x1a6c1da858d046a 0x26e0c880fd0126 0x97c07ec96512a5 0x2c06c8b210bde) (w 0x8d40c8809b0e2e 0x54c27881ce8017 0x26e38b825f0ac6 0x21342e5860d0d19)) (q (w 0x14c02a80fd010a 0x5ac0d181a5041e 0x2c04d85df12de 0x208c34c868f027a) (w 0x104400e86970d46 0x15611a871704be 0x107c4dd86730681 0x83c3118375120a))))))) (q (q (q (q (q (q (w 0x21617282e9058a 0x1a3c04dc68d16ce 0x78c31286990cae 0x1c5c02a82b30bde) (w 0x1a8c00e86970b1a 0x17bc0f1809a80ab 0x62c4a4409b8566 0x12bc27840fd81b6)) (q (w 0xe8c281853f12a6 0x8243d985330692 0x68c0d2847108d6 0x25bc025816b07f6) (w 0x4f434780db076a 0x15bc5dd418d81fa 0x158425583551256 0x1a6c24f8499148e))) (q (q (w 0x177c47881c502a6 0x97c09e818d0582 0x163411a85630136 0x1a8c005869d076a) (w 0xa0c34786250d32 0x1a5c02a80db0b12 0x53434c400b803a 0x12c12982c11046)) (q (w 0x3411a8a431202 0x1212006c4910012 0x10f434184410362 0x1f24025868f07f6) (w 0x2d9c482841f17be 0x1a3400683fd0d32 0x15406d800b0922 0x1a5c1da82350d46)))) (q (q (q (w 0x4071400b803a 0x1e3421484330842 0x2f4c445400d8582 0x15cc219898480ab) (w 0x144c28a80550f1a 0x15629785af0b5a 0x1b0c10a87870039 0x18a421d812b0cba)) (q (w 0xd5c55e898508f6 0x10341728ba905c6 0x145429785130f1a 0x168c16087191192) (w 0xb04151800d0ae2 0x26e06e868e801b 0x37649183c70ca5 0xda006c00d01e5))) (q (q (w 0x4e19c83330026 0xa0201bc42b0d19 0xb2415140f3819e 0x6464e586d2831b) (w 0x6c637681bf0ded 0x73e36980010da9 0x128c1cb87130c79 0x164c3c68c1f0c7e)) (q (w 0x15c45f28a810f8a 0x1fac05180ab0752 0x14c43c442158b0e 0x21dc31d841685ef) (w 0x1a3a193c12f0726 0x202424041b38366 0x56e0ad868e8673 0x21b43c28a1f0fa5))))) (q (q (q (q (w 0xdc621c8b3886ab 0xdae227836b1665 0x25821d2c8390b0d 0x12344324411878a) (w 0x83c1ba44178b6a 0x10f417282e9058a 0x46e00c811a8857 0x28b221dc7330072)) (q (w 0x3c3e980610046 0x194406785c70bb6 0x2b7c39184e704f2 0x1e2240c2dd046a) (w 0x1cc0c181f70c92 0xabc3aa80610fa6 0x3540678651001e 0xb7411a875104f2))) (q (q (w 0x6f4038819480f3 0xb74239872d024e 0x2ec0ff85b4891b 0x1a5c0008695065e) (w 0xfb41a48067091a 0xb7411a828111ca 0x10240cd41ff8d3e 0x5fc08682f7065f)) (q (w 0x3c00080610d2a 0x35406786970ca2 0x1e414181ff01b2 0x1a145b384810d3e) (w 0x4a423b812d025e 0x22841d387c280f3 0x1a7c01280010d2a 0x119c03684810222)))) (q (q (q (w 0x3b406c86970186 0x33c06a800f016e 0xcd417587c283ff 0x1ecc4508315074e) (w 0x3c06187290d1e 0x36434b80cf01aa 0x20344428a5a85ef 0x1a54000869f15be)) (q (w 0x8d405b81ff05ee 0x36434b82dd0d3a 0x7fe06780d5001e 0x8d412c860f1469) (w 0x9cc49e837085ef 0x228444d854d075e 0x36434b81ff0d1a 0x1a742d181290186))) (q (q (w 0x1e434c8c0b0d42 0x1f24607828083ff 0x8d423382dd03fe 0x1e603c86990252) (w 0x1e20ffc213034d 0x21d419743719836 0x4342869502fe 0x3c3288699025e)) (q (w 0x424067869f0d2e 0xac094823505ba 0x3b41b880d900f2 0x12065b38698865f) (w 0x1202197c371065e 0x173c007448d86e2 0x4bc34280650a86 0x4a407686990ca2)))))) (q (q (q (q (q (w 0x424590859b0fa6 0x8d4246837105ba 0x74084c079065e 0x7434b432f8d2e) (w 0x176408880f8803b 0x10403d40f980c2 0x23643d981a48083 0x1a3c09e877103ae)) (q (w 0x1f5c3bf800f0afa 0xb4c2cd82af1202 0x13ec2fc816b0bbe 0x364230861d0482) (w 0x1ee0948235065e 0x1a82088c12f0d31 0x3c00688d903a6 0x177c1578065046a))) (q (q (w 0x4a406c861d09f6 0x7403d81110d0a 0x24442c1407b8212 0x1d2403284b11186) (w 0x177c05b86510b36 0x139c2c4827d0bf2 0x3b409482350d3e 0x74e088868500f6)) (q (w 0x166c0118a2d04f1 0x96c12e80610bbe 0x8d4328800f0bb6 0x74c06a80cf01da) (w 0x8e09481110d0a 0x3c03980610e9d 0x3e20e9c0cf01aa 0x74c2cd8a31016e)))) (q (q (q (w 0x23ba07cc0230252 0x4f434782790426 0x176c2e3880d0bbe 0x3540678651001e) (w 0x3b411a869f0d0a 0x68a07cc0f900f6 0x160c347813d0426 0x19440b5859b030e)) (q (w 0x1a142c4827d0bf2 0x1ec07682350d3e 0x1d9c007407b81f2 0xb642ef859b055e) (w 0x24443e041d389f6 0x166c3a484b11082 0xe6c27d82d90bbe 0x74c0048071016a))) (q (q (w 0x8d401180f900f6 0x3042ed40238252 0x42411a801d07be 0x1ee01185df0902) (w 0x1a7c2c488710181 0x8c06a848100f6 0x1a6a03dc0d509f6 0x27409e816110fa)) (q (w 0x1a842f780c90afa 0x13ec34a85df001a 0x7406c83df0bf2 0x8c2408109046a) (w 0x10042b6888c816b 0x3e601580d90ea6 0x1c5c0ca870f0d29 0x8d42c4827d0bf2))))) (q (q (q (q (w 0x220c34a41d38056 0x75e45a87290d42 0x46403180210249 0x177c064811d0226) (w 0x21c404a82f70c1e 0x33c007825903ae 0x1a1407c869703a6 0x8d4351868d0256)) (q (w 0x1ec24081090252 0x8c05a869f0056 0x7423081b88043 0x4240108adf0d3e) (w 0x1a3409586850902 0x166c2e786168047 0x1140fe8651001e 0x18740768461024e))) (q (q (w 0x1ee06c82350502 0xa5403286510205 0x3b4093872d008a 0x2d606c82350502) (w 0x3a064c5710fcd 0x32405d81db01fa 0x11ac238834900ce 0x44434c8685016a)) (q (w 0x4a411a800d00f6 0x1a7c00e861d0d46 0x8c084802115be 0x12c47a850c816b) (w 0x39408b840b0386 0x19c00780ff01fa 0x8d42388349113e 0x23ec159861d01b2)))) (q (q (q (w 0xacc28285a08177 0x1a1405d872d0193 0x8c00e81290222 0x42405a86a10016) (w 0x2e0108adf0d3e 0x2c03d80c90bbd 0x1a7c00e80b50d42 0x8456f81090252)) (q (w 0xc3c1b5400b8046 0x8618588cc803b 0x8e0e580390795 0x265a03dc5730a69) (w 0x1a1205ac95b10ee 0x2e40cd40bb8222 0x3e60f481e48193 0x382081c0b90219))) (q (q (w 0x4cc03640e18ae2 0x426099878880db 0x1a3a086c31b0435 0x874347411789de) (w 0x47610f868e8233 0x1a3a092c1550d1d 0x13ac347415589da 0x6e6272868e8337)) (q (w 0x1a3a0e9c2870d1d 0x86434741d78446 0x7a610b868e83cb 0x1a3a0d6c1ad0d1d) (w 0x16c347405d80ba 0x5660ac868e80b7 0x1a3a10bc2830d1d 0x61434741838306)))))))) (q (q (q (q (q (q (q (w 0x6260c4868e830b 0x1a3a0abc1570d1d 0x6ac347415d82ba 0x61e0c3868e8357) (w 0x1a3a10cc4cf0d1d 0x6640c941af835e 0x6560cc81948327 0x59a0b4c19902d1)) (q (w 0x66402f41678332 0x86e0cc828e80bf 0x2ea20ccc19911ad 0x56c25b421d8d66) (w 0x88e0fd8192843f 0x87a141c0531781 0x15cc194421f8336 0x120c143c48706d2))) (q (q (w 0x4740ab81ae851f 0x46402e808285a7 0x64c0dc406380c6 0x147c2aa84d309b6) (w 0x2dc421408394a2 0xa5403441198ab2 0x2dc085874b0226 0x4740f281c280d3)) (q (w 0x20fc14187ba816f 0x89c0e582468227 0xa0e200848e8327 0xbde27f82ff0975) (w 0xf6a185c4530d41 0x286451942ff85fe 0x12740ae883a861f 0xc143e8415d8406)))) (q (q (q (w 0x15a40cc81168637 0x2dac07e43298aca 0xc241ae80bf131a 0xed400483d307aa) (w 0xc3a197c56509d2 0x854413430f876a 0xd7608b8566842b 0x9a21b5c15b0ed9)) (q (w 0x6d45db426584ca 0x1bea134c20f1312 0xdc60b58175170a 0x23221cdc05b13b9) (w 0x1b1a1e5c2cb0a2a 0x16b439e889117ee 0xf4e2b88499110e 0x114e27b814b0951))) (q (q (w 0x123637e82bb0c25 0x2204247c6a70f0d 0x1bec37c864b0f2a 0x1b5c16a81c50e86) (w 0x144416086fb170e 0x11a42d988ed14a2 0xd22234c57f0c26 0x11bc23484a993aa)) (q (w 0x11a637e848d0c26 0x11bc4ea890b101d 0x265420583f8891b 0x1a9451d432b8656) (w 0x12ae24c84b9133a 0x17c2256c9a112a5 0x1f62257c1b9030a 0x19341b144b182ea))))) (q (q (q (q (w 0x2c2a1b1c2eb0692 0x2dc2598a73161a 0x1d8c507829d0aaa 0x2aa214ec19b09fa) (w 0x148c25781e5092e 0x117c40744cf8372 0xbe017816689a7 0x24c0b241678a16)) (q (w 0x4742a244e189fa 0x12ea272c19b0a02 0x2a6a275c19b02b6 0x13aa276c45f0e7e) (w 0x101a275c9a109fe 0x13be45f873d0eb6 0x1772278c4dd0ce9 0x13ee28f89410b16))) (q (q (w 0x99c2dc838109d9 0x99e22f83b507fa 0xd221eac71707a9 0x117c52a85b70b0a) (w 0x30c3938b4a89db 0x12c4138830d0a22 0x140e22f81750f4a 0x20c26d80491695)) (q (w 0x29442aa851f0e4e 0x141c2a0408388be 0x20c1908349073e 0x1bd424a83488107) (w 0x289a249c3fd0926 0x12d224ac1570a02 0x4942be450b82ae 0x14c60ac825c8a1b)))) (q (q (q (w 0x10fe21f830d069d 0x157c1c0804b0655 0xb741fa883307f2 0x36c120438188e6) (w 0x143206dc217030e 0x1bc2158c2170562 0x421484a505da 0x85c397450d8dc2)) (q (w 0x28c1e380128a6b 0x158616081ca8a87 0x12942b6c42910c5 0xbb425286d88ae7) (w 0xa3a176c1910dba 0x181c334428f8852 0x29741a4415182a2 0xe1c47283488aff))) (q (q (w 0xb7418b857e870f 0x1484254457f8ee6 0x158c205869708de 0x2be41c0446f8002) (w 0xe062b180d908e6 0x1a82147c28f0d41 0x1a82290c0010ae6 0x148417683810a1a)) (q (w 0x11bc00085630816 0xe06005869285db 0x14360cd842f09b1 0xdda290c2eb15a5) (w 0x1ff427b86a50032 0x26643a08499147a 0x143434d82f3126e 0x1a84214869d0a42)))))) (q (q (q (q (q (w 0x423782ed0d2e 0x131c4f585e885db 0x2fbc03d82c30c16 0x89c4fa82e503a2) (w 0xdde2c387c50032 0xba417286e30369 0xbb434a446f8c76 0x182c5de817a85db)) (q (w 0x74417282c3036a 0xbb434c417b8f8a 0xbb640786a0836b 0x434b81b508be) (w 0x267412188e6898f 0xd8c2ca85930d36 0x141c035856f09ca 0x13b42db8345073e))) (q (q (w 0x117c006868d14aa 0x2162121c7cf04aa 0x90c34e415182a2 0x13b2121c1b5098e) (w 0x5ec0948b4d0ac2 0x1a4c2c380a30d3a 0x117c00086910486 0x434b84c7036a)) (q (w 0x90e52a850882f7 0x5ec15dc2bb0d41 0xd8e03a8348868b 0xd24283806b03c1) (w 0x232c2db81250b0a 0x2a62035c45f14aa 0x56c1ac83490732 0x22e428644c78336)))) (q (q (q (w 0x13b6092811d0a02 0x14260bd85350d25 0xa5c136808d1561 0x312444e85e5045a) (w 0x2cac40d86a50b1e 0xbcc49b84990972 0x13b4160869b05c6 0x714000829500d6)) (q (w 0x66c217406b823a 0x9cc40d87cb05d6 0x1364035868d086e 0x14240bd81b50d3a) (w 0xe0c1a4406b868a 0x117c09a881508b6 0x40358696811b 0x1e2c056406b8d2a))) (q (q (w 0x140452c40ad8582 0x158c45986aa82f7 0x206c1758232836b 0x1f1c208881a8467) (w 0x1a642b6869284db 0x2e140c487430d42 0xa5e1ee806b0942 0xd1628f88e10d41)) (q (w 0x64440d441180d6 0x6462c686d7100e 0x15cc37c82f304d9 0x9b611387c50b0e) (w 0x1c944c883f10501 0x6240068abf09aa 0xa5c208826d0322 0xf7403581b90a3e))))) (q (q (q (q (w 0x62439286fe8323 0x6460c8809684db 0x155427d85390825 0xa5e2e8845f14a2) (w 0x1ac0dc8191012e 0xfc600682788323 0xbac38f44118312 0x56c25a84b709e6)) (q (w 0x8dc12e445b893a 0x56c257802d0386 0xb60dc849d1022 0x116a25bc2370f81) (w 0x15542d3445b8406 0x116c47144ed895e 0x1ac0c883450852 0xb7413c445b8d32))) (q (q (w 0x116c04b45098312 0x12a64bd84a888b7 0x2e1426381ad0059 0x3fc0da402d8ba2) (w 0x14ec27984170252 0x77c14f8299073e 0x13ec29d80b70c8a 0x1ea41a4839f10ca)) (q (w 0xa5c25486a1005a 0x1ac28f81b90ba2 0xb634a845b0322 0x2bc21d828b0bad) (w 0x2be002806b8032 0x3fe0dc851f04d9 0x233c4da80b707d5 0x6e428f8467109e)))) (q (q (q (w 0x7a410341918ba2 0x14b40c282df00e6 0xc3457a85b6830b 0x7643d282c10186) (w 0x1dac19541ad970e 0x155c2af804b0b76 0x6520dac3f507f2 0x1b2433141df83fa)) (q (w 0x9141e38c52840f 0xa662ba87e484db 0x134214fc0d90d25 0x3642ac874d0abe) (w 0xa5443942df9386 0x8de11b87968657 0x1b20dac40b0369 0x77a036c46d01ce))) (q (q (w 0xd6c0d341df808a 0xfae37986a086b7 0x1a5c20bc9090d41 0x11b641382c108b7) (w 0x16f2254c82708b5 0x263c33281eb0fc6 0x3741c2813f1846 0x9cc1e48173094a)) (q (w 0x10a442280ab0146 0x1a64236802d0b46 0x69c19889028147 0x263c1b481eb08aa) (w 0x121c08a87810906 0x168c49186930016 0x28c1ee8429005a 0x28e34c809708da))))))) (q (q (q (q (q (w 0x68c09f82070c3d 0x2e240ec81750066 0x2ae0f882c70586 0x105a0ecc9090e11) (w 0x18bc13b41eb8582 0x89c252838515a6 0xcc61458b4483e3 0x19942148c2715a5)) (q (w 0x15bc49f43698516 0x10a4160859508ab 0xafc19841eb83d6 0xafe16382c30c36) (w 0x1bc409687590d59 0x2ac15f814105d2 0x2e240ba81a3002a 0x168c41383eb0d42))) (q (q (w 0x7ac051802d0582 0x2ae46f8368802b 0x68c3e9816b05dd 0x1a240e686ad0f0a) (w 0x4541528597025a 0xb0400080ab038a 0x540f8842903d6 0xb405182c3058e)) (q (w 0x8bc043826e802b 0x1bf448486ee8157 0x10cc4a24141904e 0x21620f5c5950b26) (w 0xd9a0f8c28b0cca 0x227421b82f30936 0xb1c16182e90b2a 0x7c449b828b0bee)))) (q (q (q (w 0x540a08473161e 0x1bbc051802d0582 0x68a0f8c001002a 0x164c37c81cd06e2) (w 0x1bbc2398b0f12ba 0x7c40a0802d0002 0x5616080a3002a 0x16141a4839f00a1)) (q (w 0x1a5c52a845f0b6e 0xb8c00a80010582 0x14616e86dc802b 0x28e5c285d50445) (w 0x1b520a0c2270c5d 0x7c641386a10b7e 0x88e5bf88091289 0xa641c2827715a5))) (q (q (w 0x1b5c3a186dd045f 0xc4419a426f8942 0x2ed41ab89850342 0x83c5e9892301ba) (w 0x151c5ad40dd983e 0x37430f81eb040e 0x376348820f0416 0x82c250822f0df6)) (q (w 0xb7425441a1841e 0x82c13781a1040f 0x6860168015041e 0x168c36e8a970d51) (w 0x105c16082dd0942 0x9be0d0802d08d2 0x158c06c84730369 0x1b5c03c8bdf036b))))) (q (q (q (q (w 0x83c0d0826f045e 0x128400a802d0416 0x1b6c5ce86d880f3 0x1e415d802d040e) (w 0x68646f822e80f3 0x6d2103c20f0416 0x1e410386d705ba 0x199a03cc015005a)) (q (w 0x6d63fb806f0882 0x1a840da857f0d59 0x82c10781a10002 0x403c81cf0dde) (w 0xa3a03cc015005a 0x545c382e10e86 0x19b435841a1805a 0x68658081a10e12))) (q (q (w 0x1adc47085270bdd 0x6860d086a1036b 0x2c4a0d6c4730359 0x6b438081d90ac2) (w 0x68415d802d0002 0xb403c8469012e 0xb410380148343 0x15441168222835b)) (q (w 0x11540f541cf8a96 0x76610782c10586 0xdbc116893b039d 0x764258881904d6) (w 0x73e1078b2b02ea 0x24dc4cf89990c75 0x1bbc0ba8269039e 0x40d081ad0df6)))) (q (q (w 0x1e60168079002a 0x43a1805108b5 0x6861a2807880a3 0x6840f8892d0de1) (w 0x403c802d00a2 0x197c5fe87de80a3 0x6841f586a10146 0x98c0008079097a)) (w 0x1a640d6802d00a2 0xa3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(2,30829637780736124196659219),(3,16643711061),(5,12281348129),(6,105015642398841),(9,1842016232623218706),(10,1148534461332889648),(11,3800421136335905292304),(14,7858979577972497506383),(15,139102516093015),(16,76472970760798737532027012),(17,27808467073966002502295605),(20,14228693133),(21,2040039),(22,140201960611880),(23,887303695665373225),(26,463924642387099655),(27,85768417288277),(28,34088551882759),(29,2576140868347266573291372509757481),(30,17114833079),(32,7674597723771606499463),(35,15436669071),(37,896320791733747847),(40,1148541064509857877),(42,38388007008278689784438846),(44,139095066730549),(45,79723788034088),(46,79723788017704),(47,75325540171817),(49,7674624745369370665000),(52,9408699751442496397364),(53,207990551285516637873866186770),(54,9408825852231861542964),(55,53332622876701),(59,68010157747887788702957702),(61,68725987041312),(63,7674638256168252833927),(65,42373970151126170817317549511334543533),(66,4685909869177600213021),(68,77077212075463598836686900),(70,140202833797277),(73,127008962437172),(74,16980295892),(75,14362288213),(76,2576175537620575601054660369432620),(77,1031427681042202664),(80,1148541614735728785),(81,9408879935012694573097),(83,463926292661289037),(85,30239120072723),(86,77077322499184374258851895),(87,2069013770123755899882143368839189),(88,972894629849505844),(89,9187451444438664192134),(90,2576175541549400078886664677982240),(91,12483698728),(93,15033565217),(94,117107988668468),(95,85771907293237),(96,116558702747783),(100,8043753310768690602117),(109,968374534258720808),(110,37782732342643041415602217),(112,8523849775),(113,38388006891177951707627582),(116,1031442526463230085),(117,1126021967331868859),(121,855784546461073555),(124,69825900978223),(126,968374537145409671),(127,1148544913002389544),(128,7564025361115448058004),(129,8228207209916887302277),(130,1139534415481471191),(131,136904767619156),(132,9408623190248629870644),(134,572025879065714767),(135,314473645758187589614835433527),(136,15032655889),(137,30527517006295259758608388),(138,68725651120160),(139,16712015912),(140,1130498624762978356),(141,3099219652964123844614),(142,11879686184),(146,95118829191208),(152,1130504123529347222),(160,30240126902313),(163,1044962121573064870),(166,10469777470),(167,10773132750418941878293),(168,37783433318895301517680644),(169,9335083923479846879284),(170,136904835899432),(171,125905692565544),(172,90718635196456),(173,125905154768936),(174,1040457422299242536),(175,95118829854772),(176,125905692565556),(178,71939794170730649035915316),(179,626467786025566775178818920489),(180,1026915284114505769),(182,571987392802971689),(183,972894624278814761),(185,68725651185700),(189,70126147101309533907353732),(190,139104865656919),(191,140202431127709),(192,116561924366471),(193,100617059360808),(194,1148544910317723688),(195,100616522227752),(196,127005875298344),(198,69827377807415),(199,136903627808964),(200,140203236532264),(201,387356301359243317),(202,1035923583015108649),(204,101717039816745),(205,15638241320),(207,247617025397539084602490535952),(212,2576168109980376840815651338960940),(213,101716034101288),(215,8560081975006121230376),(216,1144053407936053374),(217,8560118009300698333224),(218,1148557008570081332),(220,15638257704),(221,220455974060076),(223,16979255381),(224,38386973846481628467372061),(229,3173222820734921252885),(232,68723033874464),(233,136901614297128),(235,11879456808),(237,7933059331675972051077),(238,8560329705974398378119),(239,126455045546025),(242,11879702568),(244,97318524297256),(245,37783433318917842714083372),(246,29140078297108),(249,56629546967087),(250,572013783833829431),(252,15905841277),(255,22542538645512),(256,9408911450314413629510),(257,128108608659496),(258,454910295165706269),(262,30239724142609),(264,8449568153646620778548),(266,572004987136565301),(267,101717106917416),(268,136901613223976),(269,136351857418281),(270,4686035973815725793288),(271,1031448572635545640),(280,15101313040),(281,8560320664684242632789),(282,12282388532),(283,1017933926738911284),(284,1139527816062410804),(285,1148544913673674942),(287,136904298946775),(288,828762947891413044),(289,140202833707198),(292,4685860351023115575332),(294,563017027187785773),(295,626468995025186888999563993140),(296,572025875844210717),(297,103916265185332),(298,68725181423645),(299,855784546461073543),(300,846777896961876020),(301,846777896961998900),(302,828760198978109492),(303,846774597487591476),(304,1148557009911996468),(306,31133049872302542757879812),(307,9408875429215654813886),(310,230282539932465312065520984085),(313,8389361747),(314,69822679785513),(321,1121520017173307552),(322,1121523865061089332),(323,563003286111354912),(324,454914145603985449),(326,127008962699471),(328,572013782222954537),(329,85770296336469),(330,103915459944500),(331,1148545463832289495),(333,77077507502623843809411206),(334,1139536614907346984),(335,14429642806),(336,71335183677961896652873934),(337,69827377807422),(338,6509895697),(339,7674683292164526555269),(340,103916399468596),(341,139100906020916),(342,139100905914525),(343,828757449729155124),(344,1139511322648936488),(345,139100905775156),(347,12483698833),(348,76168673036345256067563573),(350,9408969982263881269300),(358,69822948237338),(359,13429792686745225437225),(360,968378385838825650),(361,8560320669634796781608),(362,140202632208556),(363,8449622215536330580174),(367,77077544396111991228793015),(374,17114579068),(376,38388006958739093010702380),(379,1044961021927202980),(380,17114579119),(381,55531041890309),(383,1031443076219510932),(385,1071984268555976849),(387,120411020501140),(389,68177841807444),(391,8486475169637701173382),(395,17114554551),(397,8449581681490282053765),(398,1044961022799651021),(399,12027736550504988786756),(402,77077211818719932001542166),(403,572025878662987793),(404,136903694663733),(405,8449410521610939695156),(406,74961665957369359648735382),(407,626472923480635260637763657781),(412,2535603288052326241976796079046700),(415,50583239565332),(416,224306412503116),(417,76775349870719781284741294),(419,8486502182437828952214),(422,9408965495159814340742),(423,6241755206),(424,563017030140936269),(425,32946770778245046251143196),(426,77076695566629534834950196),(428,1044961021390094500),(429,26391030841349),(430,16711614504),(432,69827377799213),(433,119860458823823),(437,8449437548705657290792),(438,69827377619015),(442,224854020571180),(443,37782732329115749859000352),(445,15905824890),(446,1044962122311278799),(448,3624304673),(449,140202833731744),(451,77076954019223093321638038),(456,69827377602630),(457,563003284902903825),(459,309513120224685469469543284740),(461,6493974569610130808872),(464,56630687965263),(466,972894631593697333),(469,2211032740307786601399282357936165),(473,14757823148216879308818),(475,117112150016204),(476,572017632728244265),(479,85770296574049),(485,69827377815599),(486,1139536605510803485),(489,314474552710833739215743172652),(490,972894631594344500),(491,7969952822021809815560),(495,123709488275639),(496,3800470684180291043351),(497,8191178622027387027601),(498,1318974),(499,67625804152854),(500,55531511914532),(502,9408771827179080302737),(503,69520577224711166858862737),(504,6789226075724599763065),(505,136904567431383),(507,972895731106570390),(515,13503584172140067930182),(519,139104059891764),(520,69822255308820556687548456),(521,123709689569486),(522,123709957578897),(524,77076031227103613777657878),(527,53331481591837),(529,8560320643241886785589),(533,224858651041824),(535,1044961020786090036),(541,25389729855899471700000789),(542,69822142816288),(543,60148634737242330416922652),(553,563005485335617581),(562,14610082544296766324777),(567,30528992912474686250999840),(576,15033663521),(580,1013428127953821748),(582,17114833111),(583,255046176015623007008549314599),(584,117108525670452),(585,123709488275616),(586,127008962355240),(597,37480500892245734676070468),(598,8449590688689537269908),(599,127008761045032),(603,846779546632224820),(604,59380540940373),(607,30239724142614),(608,3959873568),(609,123709555400911),(610,631416522429119541329473060934),(613,56629546836000),(614,123709958062285),(615,1040427727968567336),(617,140204712927447),(619,9335092958719668560078),(620,17114521772),(623,563003285842878496),(624,9335124485017309970484),(625,53332153065504),(626,125908041441320),(627,1121500773102043188),(629,69219046912733641701752872),(630,1148544913472086056),(631,38084963802046451186876460),(632,1071983720276959437),(636,14647129172425581174790),(637,1148555909259911376),(641,77077323003596328080433193),(644,9408879910273146044456),(645,8707908163813707718696),(647,572025878663061551),(652,702644564997996597),(653,2751758353),(656,108310284738645),(661,3320765255823653077012),(663,68727664525357),(664,6789203541231573303336),(667,563017029201076269),(668,9408884439714182652111),(673,15089855533794372001813),(681,116558701961237),(685,53332622811168),(693,61028264697864),(700,8707709976289488240677),(701,16322454144871829971550214),(702,846777897297674292),(703,140204712583325),(707,3691421716),(708,828762946817654836),(712,9334881264244320411700),(717,103915527053364),(724,127008962543725),(736,216055242866692),(737,243207025469734916),(738,218254266122244),(740,67103352950395507508174889),(742,3318039),(744,140203236532443),(745,85767611654165),(746,140203236565127),(749,828760199582089268),(750,77078282337941882249027756),(751,12819292332),(752,3186967),(756,3320765255823988736044),(757,3350807),(758,1031448024156119190),(759,139100905914420),(761,3318043),(762,3350811),(764,828762948495392820),(765,1148519072331612183),(766,129757876101316),(767,1013398432549085205),(768,6494042131851214160008),(770,3219749),(772,123709957988512),(774,1819524074955964445),(775,138551150108828),(778,972894631594532916),(779,67102135280663800793243798),(780,18112820773423618009964136053772451846),(781,216057927548972),(782,118208037281844),(783,217707194990636),(784,216060075294796),(785,222105241501740),(786,123709488275604),(787,14610042008051426590736),(789,6510313489),(790,454910295165706260),(791,29140413947945),(792,1040432681274671254),(794,3318085),(797,222657145061452),(799,217709342736460),(800,70126220505421030774784055),(801,2089213),(802,140204511649982),(807,9335178527110239469725),(809,3959857172),(810,463924643528065103),(812,9408695218151759593510),(814,51131451678741),(816,55529901039657),(817,1955562061586669551620),(822,140204712845469),(824,53332018831392),(825,53332622827552),(826,1071984270032773325),(829,139103724937380),(830,81920394698793),(831,51133398310982),(832,968391031027638324),(833,3020234784),(835,13503588675189469765710),(837,68916630976868549806759988),(850,56631426146372),(855,3099219652963989602310),(858,139101979516980),(860,30239724216352),(861,38084963802053049397657676),(862,11953940565911384195142),(864,247617327813474943094565208134),(865,38388006922706447633989661),(866,118761551192116),(868,1787975784867209222),(869,1787985681679794180),(870,126457864577158),(871,936861435589664925),(872,1148541614467752086),(879,3320796782121629925382),(898,1148539963455021108),(904,56631157776466),(906,7859141735599918260276),(907,117107988676660),(908,69827377741886),(909,34087612162065),(910,6383316631413488566420),(912,69825297276990),(913,1121500773101920308),(914,1071984270166614182),(917,12483657775),(918,8191322743263783526545),(920,563009333156831302),(922,56631157809239),(923,50583374045204),(924,86321663098932),(925,1067469668241670228),(927,9408852906269715611783),(928,563009333827960917),(930,46733808017437),(931,56631627210784),(932,8449437548707335872564),(933,17114325164),(939,572013781216305193),(942,572025874367619093),(944,1121522216464916676),(948,959370087072161844),(951,9187437916044307701812),(954,9334881264242776244252),(955,8449613206687674122437),(956,138544975421525),(957,57430765657770606170251351),(958,140203236565190),(961,62568405139633267327172741),(962,1148515222295814196),(966,8523849820),(967,136901613240372),(968,136904768676053),(969,69822679760934),(970,55528894382121),(972,923334141616988300),(973,572010484829143110),(974,68727664812061),(975,136904097587413),(976,1139538262832316561),(977,4095636601008770613294),(978,9408839333338694475817),(979,4685936918815998140457),(980,9408974512256620175567),(981,55531511914578),(982,34088551882790),(983,136904768757975),(984,13503588686185123004494),(985,9664012297),(986,16979959860),(987,6936818032816577216652),(988,139102919041076),(990,13221101638),(991,572024229395554372),(994,3691421732),(998,53330877685777),(999,1148541614467506348),(1001,1148513574035103796),(1002,69822679785510),(1003,999917328870719671),(1005,463926291520200745),(1006,486444291267928132),(1008,16979968052),(1009,26391030841351),(1012,69827377766485),(1014,7010591510958058078358),(1015,136903694671924),(1016,138546988720213),(1017,69827377856604),(1019,53332018634781),(1020,140204578291884),(1021,1148544913942167758),(1022,55531511914516),(1023,9408839379524223475862),(1024,69825498677327),(1025,1044961022799355956),(1026,32946549349754468999479328),(1029,123709958062287),(1031,17114833118),(1032,127008962355252),(1033,842263300809064500),(1034,123709957972125),(1035,8254824468),(1036,463909248687333417),(1037,68725651447876),(1038,999917328870793351),(1039,4686035973815725793318),(1040,71333560125763489279221905),(1041,1139534415213011132),(1042,572010482681323537),(1043,8322211925),(1044,108313439338637),(1045,959382179283927126),(1047,1139548160517324957),(1048,17114554558),(1050,17114456236),(1052,118761551708181),(1054,391851654649405462),(1058,68725651185684),(1059,855785096552300595),(1060,7674624745370176069774),(1061,1126024165952250003),(1062,117110270566547),(1063,140203706269883),(1065,46732801359901),(1066,32946955209650384962371588),(1067,113260906021007),(1068,1639378992027697196),(1069,69827377741879),(1070,572025878663061559),(1071,8214690364031415881901383115702304),(1072,572017632728301606),(1075,1121523864994226360),(1076,495452589698629654),(1077,136904298913976),(1079,562996688168853533),(1080,136904298897592),(1082,77076658673141387415822388),(1084,314469716896847794659022716972),(1085,972895730301067411),(1086,55531041751060),(1087,3025504733163744821267),(1091,38387490413869084560539692),(1092,9408911461860494532791),(1095,67627347927110),(1096,69827377872990),(1097,16711983320),(1099,123709956562973),(1100,56630687752199),(1101,56631157776406),(1103,6936696433976565342260),(1104,56630687973398),(1105,30240126935085),(1106,69825498374173),(1107,77077470622646494802780212),(1108,53332488609824),(1109,60480052453414),(1110,1139514068072964164),(1111,15301517381),(1118,6510329873),(1120,56631627538470),(1123,15053007084392475664460),(1124,69827377872958),(1125,140202632265900),(1128,140202632134828),(1130,572025875709927444),(1139,46733808017428),(1140,136903627808952),(1149,139102919516317),(1151,47832917008403),(1154,572010485097168925),(1155,572010485097603104),(1159,16980402364),(1161,1148538315932745878),(1162,136904567431381),(1163,463924642386993193),(1166,16980418686),(1167,463926292795285545),(1169,8389361723),(1170,69827176046639),(1171,69825296998447),(1174,55531041890345),(1177,118209782145156),(1179,68726255427661),(1181,37782363340203724858834988),(1182,56631426277455),(1186,4021840609816753848364),(1190,8523595835),(1192,56631627014151),(1193,118211795779732),(1195,563005483322286121),(1198,68727664844845),(1199,8523309088),(1200,37782953708079925550268453),(1204,8560329682332012560534),(1207,968378385771675814),(1208,131407143190700),(1209,55531042119757),(1211,572024229395554366),(1215,932341890627543180),(1216,127008023109777),(1218,4021840617514677665836),(1220,222105241526313),(1222,16979968157),(1223,4648863265240792809516),(1224,1148548762098712766),(1227,38386863166017186210103340),(1228,68726255476821),(1229,1139540459775164573),(1230,56631627382820),(1232,1031444175731146949),(1240,2751701009),(1243,125358352932996),(1245,1824027674583752780),(1246,1783495277937418316),(1247,136903627808916),(1252,68725987065885),(1259,936844940499099788),(1260,17114808495),(1264,53331616104480),(1266,68726255534157),(1270,463924644199129120),(1271,311990209856328229287444906016),(1274,56628540227631),(1278,7674638256168252850309),(1279,3020161041),(1280,129757942767783),(1284,77077212210553992518533158),(1287,16980590821),(1288,86322065752196),(1291,7010591510958125006983),(1293,8486475169637499846790),(1296,1139548160047677613),(1297,56631157776422),(1300,16711983288),(1303,100615448576132),(1304,12282159236),(1310,55531914567716),(1311,56631627522084),(1315,59380540940324),(1317,118761551708293),(1318,140202632265903),(1320,140204511650014),(1322,140202833731774),(1326,17114456254),(1327,8523276320),(1329,1121518367436087446),(1336,1040453574143393927),(1337,1139538264443338916),(1339,69822679785494),(1345,118761551200403),(1346,139103590383803),(1347,8523276336),(1351,7563957791726800871560),(1352,38387896242240906133602348),(1355,6510067741),(1360,1148518522240155798),(1362,126457663250599),(1368,10256777048639016419346),(1371,255032272667680624427061526532),(1373,855785096552431751),(1375,1148545463832068262),(1377,136904768757973),(1384,1842018980395655174),(1387,139104999694510),(1388,1139547610292060348),(1389,8191178622027588354190),(1390,563000534513369133),(1391,136901614297140),(1392,56630687997974),(1393,828762948495523990),(1397,136351858475049),(1407,37782621617138756137369644),(1411,138003005079700),(1418,1837521980522930254),(1425,139101979844796),(1427,123709488275589),(1428,17114603665),(1430,60480052543575),(1431,60480052568151),(1439,9261094287949012394078),(1441,1130507972356915350),(1446,123709957972128),(1449,38386900045993434027507756),(1451,119311306784854),(1454,136903760986196),(1457,30225101070441715888963590),(1459,10469777441),(1460,999917878961954963),(1464,68725651382341),(1483,67627347927127),(1484,572013783363805225),(1485,572013783833829438),(1486,463926292661051433),(1488,68726725238869),(1489,1004372540053184550),(1492,8523849836),(1494,60480052510807),(1495,56631157776435),(1496,55531042127892),(1497,88255311515560969450618884),(1498,3959857188),(1500,572024229798330447),(1501,572024229798355023),(1503,69825901322327),(1511,855785096552529959),(1513,8389492795),(1521,222109872152620),(1523,140203101831270),(1524,67627347927078),(1526,463922444504588329),(1527,68725986926624),(1528,240189082819664412155060797484),(1533,116561924366473),(1534,55529028624425),(1535,53330475032593),(1536,8191322758105713942663),(1547,55531176370196),(1549,140203236532407),(1551,8389353557),(1565,222105241460768),(1568,55528894341140),(1572,1783494178157273166),(1575,47833319546887),(1583,26391030702085),(1589,29140078370836),(1590,15053115172981817532478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14203cc2f31035 0x434b86a109a6 0x147c2e880828343 0x2343584083837a) (w 0xb4028801501ba 0x1a12046c1a104aa 0x37614a81e100ca 0x10dc491856f03d5)) (q (w 0x374006868d0b6e 0x117c453820f0416 0x23434987cf0a02 0x5410481a10426) (w 0x23634d802d00a2 0x10dc34284150d19 0x68400a821300f2 0x14422f802d00a2))) (q (q (w 0x306c349408d811a 0x2822046c08d00a2 0xb0416183111276 0x1a740ba85030f4a) (w 0x68422f820f0416 0x14400a802d011a 0xe7c1bd8540805b 0x7ec26d83210692)) (q (w 0x16e42aa856f0ff2 0x147c2e88a510106 0x540d08209005a 0x234131805108be) (w 0xd2200ac695012e 0xb628f85d109e2 0x1462c3843b0f89 0x20e02d805d001d)))) (q (q (q (w 0x23634082eb13dd 0x3ea06ec6350d79 0x19c02d805d1422 0x3a07dc1d7151e) (w 0x1d406b80d113fa 0x3ec1a48387073a 0x1440bf81d70582 0x4a409684810176)) (q (w 0x1a842c38377013a 0x203c1e086930d3a 0xc342774051802a 0x35c20e83fb1246) (w 0x27b400784f708de 0x12641758301094e 0xd24275869b0d02 0xed42d1817f0c3a))) (q (q (w 0x10c414340d1802a 0x181433740fb9392 0xbac24c84071766 0x168c07486810d36) (w 0x3c00880150922 0xed41fd830d0646 0x461b2861d002a 0x15bc03d88050b25)) (q (w 0x130400780690b76 0x4406180d7097e 0x187406883650a4a 0x1a845f780fb0d1a) (w 0x19c1cd4011901e 0x1a60ed8349001e 0x21d41c48323001d 0x1a4292839d00ea))))) (q (q (q (q (w 0x2ec044817f03ae 0x1a7400881290902 0x1a6400a80510d26 0x2a9402483fa8023) (w 0x14609980688093 0xff41da873f07a9 0x1ee02e878280d3 0x161a068c12d01f5)) (q (w 0x2be3e280d1015e 0x12f41e082ed0d26 0x213c0e181c5002a 0x1a6400884ed0a3e) (w 0x264425787f881f7 0xd220d0c51f0b6e 0x15742db85390202 0x166c007825f0232))) (q (q (w 0x344346861d02fe 0x541da8a710e2e 0x147c42781c3024a 0x4435081b909da) (w 0x4634c880f01f6 0x2f4a074c0b901d1 0x142a07dc1b7130a 0x1c0c0cd82d50a02)) (q (w 0x1c2426284970932 0x1f5c18682dd101e 0x46600a83b501b2 0x54425184c50d39) (w 0x194c2ba8bd30032 0x79c0e8898f176a 0x98c2d182e905ca 0x49c186812905ba)))) (q (q (q (w 0x541da87d7008e 0x4408c80d905ba 0x162207fc01101fe 0x2f429841198e2e) (w 0x36c08c80d3001e 0x4407f8235042e 0x42c1334011802a 0x34c0dc829681a7)) (q (w 0x5400886d10926 0x5ac0ba8be68023 0x2ff4035869b0156 0xf043e2858701a2) (w 0x443498141002a 0x4cc1a3406b85da 0x1a3434280d90fae 0xed400680d1054a))) (q (q (w 0x54035801105da 0xbb400682de8157 0x1ac00885630436 0xfbc3eb40118156) (w 0x2ae068868c80d7 0x232008c0110d31 0xf742438485083a 0x2365f780150b46)) (q (w 0x34e099887503b5 0x34c00780d71801 0xe54342813306aa 0x3fe30e83b50716) (w 0xfec1a48043151d 0x34c00780d7103a 0x23409480bb0f0a 0x1a3430e817f01fe)))))) (q (q (q (q (q (w 0x4400a83b501a2 0xe92008c69905da 0x44021c3fd076a 0x440348693002a) (w 0x4400a83df002a 0x62455f401188e6 0x23601b869480d3 0x14aa069c0110d45)) (q (w 0x19c448383410a86 0xb2401140ff890e 0x2da4031800e8047 0x4cc01886930e5a) (w 0x11e434284f90046 0xf7407f838b072a 0x19c44de844b0882 0x34c23b85630816))) (q (q (w 0x2f8c49382e680c7 0xd207fc63b132e 0x152c2a787b10632 0x2b441e381c7048a) (w 0x120c07f81ed05d2 0xe3431d86770682 0xd63388907090a 0x202031c0d300c6)) (q (w 0x18c34a408186c6 0x4cc547808080c7 0x3fe3fb868c8103 0xd22031c69500c6) (w 0x2a3c040810b873a 0xb240c9411983ae 0x3c186887a824b 0x13c02d805d066e)))) (q (q (q (w 0x11fc09286930232 0x23ec05d83dd0252 0x49623b87e90d42 0xe8c4b482eb0d9d) (w 0xd240dc8189066a 0x21ec1fb8a1b061a 0x16c02e800f077a 0x1a4c14f8119009e)) (q (w 0x23ec09288010046 0x1fa420580bb0d42 0x4a423b83dd0ac6 0x49634a806301a6) (w 0x2d9a0a8c8170b55 0xcfa031c063024a 0x150c63540a98152 0x3d43cc8348824b))) (q (q (w 0x1cc396811f08e2 0x36415682b505b2 0x2b6a039c8fb0266 0xe7403a884908e2) (w 0x1f5a07ac13301b2 0x110416c8195009a 0x156459f827b04fa 0x10ac58a404d8aae)) (q (w 0x2c5208fc44b08f6 0x106c2898887024a 0x9b45f44125884e 0x4942d581510a96) (w 0x47c01a894d08fe 0x1b7c0668090824b 0x17a40f7854b0fc6 0x5443d88687063e))))) (q (q (q (q (w 0x262431c80df18d6 0x17d42f585430cee 0x106c58a863b0c42 0xd423f894d084e) (w 0x37c43f4091823e 0x17342f985c5019a 0x187c17a83c300a6 0x145c19983370c46)) (q (w 0x336635815106de 0x152c16586c908c9 0xccc3df8c6d0626 0x24406683c70a86) (w 0x47c01a894d08fe 0x223a048c41b084e 0x3365dd85130622 0x14e02981770349))) (q (q (w 0x24607681250121 0x13f4039804d0b3d 0x86c34286a10d36 0x3642b187e9054a) (w 0x58c02f8a8e81bf 0x23ec110834903ba 0xa3426e867b0266 0x1a6c3428631093a)) (q (w 0x86c06c80df0d42 0xa242b187e9054a 0x18c06986930122 0x15aa048c0ff07ba) (w 0x67401a87a308fe 0x47c12481250b62 0x34c0b682c90faa 0x106c048806307ba)))) (q (q (q (w 0x20040114035884e 0x24401a83dd01a6 0x18bc3ca89448047 0x18d417e87be806b) (w 0x1e543358143130a 0x8a45e982cf176a 0x10742168571036e 0x37e015869c8123)) (q (w 0xc0a07fc1330231 0x2ec3d083490a52 0x263423b88fb14be 0x79433686930d46) (w 0x45c2b3898d03a6 0xc741a441198d3e 0x151429e85550a52 0x75c07a8050823f))) (q (q (w 0x45c0834051909a 0x464046410787ba 0x49608b8564811b 0x2fe28c80bf061d) (w 0xed41ff89bf1496 0x1a7c015808d0287 0x80c25a408d8232 0x5460aa85668233)) (q (w 0x45c3c8415583a6 0x10a4083869e82c7 0x5b62ef87ec820f 0x23604681070d41) (w 0xa6c2ab80491685 0xb7406c8a5d0b6e 0x11c43bb40498056 0x1a743ed869b020f))))))) (q (q (q (q (q (q (w 0xac3cf818f05d6 0x234214869f0d2a 0x67606f869e8327 0x1554539802f0965) (w 0x50a017c4fd141e 0xf1c3ed41438056 0x63c17587da834b 0xcbc19441ad8dd6)) (q (w 0xcbc05941b78166 0x2d740db86948167 0x64c34f81ad07ba 0x63a0d6c19d011a) (w 0x1c0c3cf81b7820e 0xffc05941cf8dd6 0xffc51486e48167 0x4c20ecc3290332))) (q (q (w 0x13a45078a0101b2 0x76405986e50e76 0x64c34f81cf131a 0x1a52059c1ad011a) (w 0x1a7c05981318286 0x1a6c274802e8167 0xbe350898d037a 0x664024c4730091)) (q (w 0xbc0d2862c8287 0x1a7c0ce80b3006e 0x104a017c08d0326 0xbc34c4037847e) (w 0x275c299853a811b 0x4cc1d1806709fe 0x64e0a18a288167 0xeec235806b0e59)))) (q (q (q (w 0x1184141406b8266 0x2b5a046c08d026a 0x157c366804b01fa 0x122c1fa83f90aae) (w 0x1004015846101b2 0x1a64350886b0332 0x122c405803681fb 0x3f201bc40108be)) (q (w 0x100409240fd8526 0xbc09880fd0d32 0x3dc249402f811a 0x1a7a046c6251046) (w 0x18241a4402f805e 0x3de2308135102a 0x16c00740fd8b02 0xe0c40a83488263))) (q (q (w 0x130c1a441a5826a 0x47a082c4cd020a 0x9fa08fca0f09fa 0x18020b6c16d0306) (w 0x1de434a41ad83d2 0x5760ae800e839f 0x76622b845d05ad 0x1420f0c2930d29)) (q (w 0x77c140405191f6 0x11e02387d70abe 0x4161fe81d90209 0x49a0ecc08d0539) (w 0xb240e541df808e 0x7a60aa869283cf 0x69a0efc0d903bd 0x161a07cc17101f2))))) (q (q (q (q (w 0xd0c5fd41718aa6 0x14040ab81b30976 0x5b20d3c1bd023a 0x74c0d385df01b2) (w 0xab40f2811e82db 0x5c435088fb15b2 0xfcc34c84e90fd2 0x5b4349411f8d2a)) (q (w 0xac3518163023e 0x6dc531411f89d2 0x13a4433819901b2 0x1ac11083e282db) (w 0x2cc1a4406b88d6 0x1a4c06c80f500d6 0x2a4342868d0eae 0x1a640b68695054a))) (q (q (w 0x13a408f869d0d46 0x17a2054c02b07e6 0x72c3fe40b3888a 0xd740e986930592) (w 0x1a6c0b1869507ba 0x92a08fc0a90d46 0x1a6c08f81451072 0xffc1da802f0152)) (q (w 0x2e7434a41638d3e 0x47c34e869b02c6 0x1a7c015802f0152 0x23a40a181168153) (w 0x108c350411f8f22 0x45c08f8695091a 0x123403c86a08287 0x47c34a81430d36)))) (q (q (q (w 0x1a6a0a1c19300f3 0x1a7403c8143173a 0x1e608f86950056 0x146c34681390d09) (w 0x1a6c08b8145040a 0x117c1f987af0506 0x47c34a80790d32 0xbe34f802f0152)) (q (w 0xd3203cc49d0231 0x1354392804b0aaa 0x4660bf81a48153 0x47e16e88150485) (w 0x15c43c683530b25 0x50e0c489688273 0x70a0b1c4f50b2d 0x46c3e2416d835a))) (q (q (w 0x17a42ba879c82e3 0x65c0c084ba8327 0x66c16981570a02 0x5ee1ac817a8303) (w 0x159a08fc467023d 0x1554539419783a6 0x26843b041a5941e 0x15443cd41a78692)) (q (w 0x6ce2278bb8835b 0x6de52a85251111 0x89c12386af0f89 0x74e22481f48397) (w 0x45c35181970d26 0xbc34b819d0d3e 0x65e0cb869283cb 0xbc34b84491135)))))) (q (q (q (q (q (w 0x15ec0bb8a2283d7 0x1e9c224879b0762 0x7ac0178697062a 0xac34e8315035a) (w 0xbc34b81e50d3e 0x6b623c86c082ef 0x12ea0bbc1770d45 0x55c280838b0f7a)) (q (w 0x64a0f2c31509ca 0x20f20b1c43102c6 0x1a5c18a8197064a 0x5dc06f8117005e) (w 0x5e43d641938d3e 0x31c0e58163058e 0x79434d8193018a 0x37c0cb86430d42))) (q (q (w 0x5dc08b802f0d2e 0xbe446881c50d3e 0x1a5c2208443088e 0x1a5a0b1c177005e) (w 0x72a0bcc02f1136 0x27240bc80c5018e 0x65c32186a102c6 0x45c017869701be)) (q (w 0x3a063c1770d3e 0x28a434d40df9506 0x1a7c1318bfd0332 0x16d42888b2c82c7) (w 0x29740d38555092e 0xbc34b82dd062e 0x64e0b186930d3e 0xf60b1803d0d25)))) (q (q (q (w 0x66622184470d75 0x7ae2d1802f0d2e 0x89455080410329 0x275c0bc80c30f2a) (w 0x1a341d1813300ce 0x7ac45e89c90d0a 0xc5c52e83490696 0x1a4c34f802b05ba)) (q (w 0x1a840c9869b02c6 0x6740638177007a 0x45c561403d8d2a 0x1a6a020c69f0d32) (w 0x1a7c201891502de 0x1a5401e80410d32 0x1014449869a807b 0x1eac1e0869f005e))) (q (q (w 0xea441384770852 0x1060178697007a 0x6040bd80250975 0x234408e81570a02) (w 0x1a34233881505f2 0x98c10a886f0d46 0x1a6408b83a90782 0x209c34f802b0082)) (q (w 0x7a40178697007a 0xfc0d740258d3e 0x48403b871d10ae 0x234405b80e70142) (w 0x2d3417c87ff0692 0x17fc2e984670f52 0x85460b86a3013a 0x2b840618117037e))))) (q (q (q (q (w 0x1a7434b80250d36 0xac01780410d32 0x45c0cb803d0d3e 0xfe0b180258d3e) (w 0x942b88c6b10b1 0x6cc210863b0cd6 0x15c434f802b0d3a 0xbc34b88270866)) (q (w 0x313c3644077807a 0x946248077078e 0x1a7c015869d0366 0x1a5c01e88270ae2) (w 0xf4413878d005e 0x78203bc02f0d2e 0x10434c83c1023e 0xfc349803d104e))) (q (q (w 0xf2050c02f0d2e 0xbe01786970e6e 0x284017811f0ba5 0x10434c80770d46) (w 0x24b401f8693007a 0x1f5a012c025007a 0x1a52017c0d9065a 0x226a011c0250046)) (q (w 0x232201ec3150832 0x235444385e903e6 0xc540868bbf0722 0x24cc2f6403f8ca6) (w 0x1de000830a8083 0x2d0a050c8fb01ed 0xad441783490202 0x31e0de80d911f6)))) (q (q (q (w 0x3de3fd837f0ef9 0x18ea034c0a900d1 0x107c48289bb0ce6 0x4f433d86a08153) (w 0x2a609680a88203 0x2e42aa81dd001d 0x6f442680c7105e 0x152c49286228173)) (q (w 0x2d9c12382e90152 0x50c28280b90d1a 0x44351802301b2 0x6e40c48147004a) (w 0x1a6c17988e68173 0x45e1ef8695053a 0x194c08b80b90d31 0x45e112896e8173))) (q (q (w 0x476012800d048e 0x62408e80b90d41 0x1a5c34e85870d26 0x2354080869a8173) (w 0x1a7405c8c410496 0x9434b80110d46 0x229401c81ca8173 0x1a641e082c9000a)) (q (w 0x1a5c31280110d46 0x1601280b9013a 0x1a34080c0a90c19 0x51c0a18505018e) (w 0x14349818901b2 0x1a740dc86250d32 0x27434b80110d46 0x2632002c0250172)))))))) (q (q (q (q (q (q (q (w 0xa7434d82f3099e 0x1a5403185530d32 0x1a5c05c869d000a 0x22c1d94005804a) (w 0x14444b08891078a 0x25bc1128725048a 0xd5c0dd8189128a 0x1e3416082c50d26)) (q (w 0xa8c0c6859301c2 0x6e400286a10ae2 0x4435180b90d3a 0x2a1a002c0250d2e) (w 0x3640a140b99146 0x71405c86930372 0x44351869d000a 0x572002c0250d2e))) (q (q (w 0x50c34d80d5019e 0x1a5404c81c506c2 0x1a4c16283570002 0xa8c3c68ba901c2) (w 0x1a8434e81b9031a 0x31e012800500b2 0x2bc067c1910d31 0x1402c86a10d3a)) (q (w 0x31c35180150782 0x3403440af804a 0x1a628f81b90312 0x1a6c3a580f70341) (w 0x1f14057814b038a 0x31c35180690d26 0x141ee80590d42 0x198a002c0250d3a)))) (q (q (q (w 0x178c5588003010e 0x29dc11389f50c36 0x1a8c00282c90072 0xe01286970022) (w 0x229400181710ca5 0x1a8c164803914ee 0xf0401286970022 0xe34b80430d32)) (q (w 0xbcc35281e710a9 0x1a6c24c84b905f6 0x214c34c868d03b2 0xe4001869500c6) (w 0x4435182270592 0xe01280050d2e 0x1114225843f005d 0x1a1445e862b0882))) (q (q (w 0x1a64080868d00a2 0x9400886a30ac6 0x2fa021c3c10d42 0x18940468b2707fa) (w 0x1425e804300b3 0xf3445740438d42 0x11444a640698e8a 0xc6432d84f90c3e)) (q (w 0x78c04583330026 0x29c4b9835711ce 0x16841d582ad067a 0xbcc51e84f30d4a) (w 0x76434d84990972 0x18c34c80690d1a 0xc34980430d2a 0x1a5c00886a30d42))))) (q (q (q (q (w 0x46a001c025000a 0x161c3e2803903ce 0x4e1648a7704a2 0x265c2f4847b12bd) (w 0xe62b88bbb083a 0xeaa021c3df0d31 0x12641798a3d127a 0x1a5460f8a9110f2)) (q (w 0x4c34980390086 0x15c43c6859306ae 0x1a8c00280030796 0xe01286970022) (w 0x1322045c49908a5 0x2eec0b5863f0d96 0x8942a5854f12de 0x27c05281c7048a))) (q (q (w 0x7b4174841f120a 0x2360e285df025a 0x14434280bb13fd 0x16434c808d0d1a) (w 0xc05c8693097a 0x9400886a3000a 0x52c51f40518d2e 0x1a434681d90d36)) (q (w 0x14434a80630d32 0x9400280030d2e 0x11ac4d0802880a3 0xae430b84bb08e2) (w 0x9ec34681830356 0x36409480f112de 0x1a6c11282e90336 0x3427981c9013a)))) (q (q (q (w 0x2ea446a8361049a 0x14435085710f1a 0xc0e280b90d26 0x9434b80110d46) (w 0x152432a83968007 0x9340a4834f0a8e 0x161c3e280c515ba 0xa618a82271132)) (q (w 0x72c2e2812b0c4d 0x99447f82e505c6 0x161c3e28019156e 0x4113889913ea) (w 0x197409c4019804a 0xfc31d803917c6 0xe445df878d0796 0x940008315021a))) (q (q (w 0x9cc1a781ac80a3 0x418a889b1142 0x6b45d74063804a 0xc544228247011b) (w 0x5ca04fc0250002 0xc5408d8b63011a 0x27c04380250002 0xcc1eb408780c6)) (q (w 0xd2429280870402 0x27c04e82ff060e 0xcca019c063062a 0x18e1c7842d16e2) (w 0x3434a80330d35 0x14435180190d26 0x158c23b840901a2 0x4185806307ba)))))) (q (q (q (q (q (w 0x940028003062a 0x91435782468067 0x226c2a883b112a2 0x18c01981990e22) (w 0xc2c028831501a2 0x1400180250002 0xd2428886748067 0xb542208459175a)) (q (w 0x16d2043c19b03ca 0x2304288816b1686 0x30c043869b165e 0xcc34c8a55007a) (w 0x1a4c00680510d46 0xc000830b0032 0x1e6a00cc025000a 0x1c42019c5710a6e))) (q (q (w 0xcdc23e847f04e6 0x1a8c0bf80ff009e 0x11dc05580bb0066 0x640e88695062a) (w 0xc00280010616 0x1d7409c403d804a 0x40868bbf007e 0xf9c126403f804a)) (q (w 0xa618a82270052 0x1c4434d854912b9 0xb5452a8441010e 0x1a8c0148693001a) (w 0x74401e8699007e 0x41858019038a 0xe01280050006 0x2ff409e867b0d35)))) (q (q (q (w 0x2882002c0030f8a 0x19ec15081d50b02 0x66282849d09ba 0x6c13e816b0225) (w 0x92c11282290456 0x1a6c0a287950cc2 0x260406c86310032 0xa9400286850d26)) (q (w 0xc01185630436 0xa3426b4005804a 0x13f40b385fc8033 0x6e24e84dd0cf6) (w 0x24b434a867d0c49 0x6e001801b0d36 0x1600d80050d31 0x211c01a401b8d42))) (q (q (w 0xb14349835701b2 0x164c3c680e10582 0x158c10d82a304ea 0x1a7400d85710006) (w 0x6e01280110d46 0x193c00782d9142d 0x167a014c84d01d2 0x291c34284f300e6)) (q (w 0xa434d81450a36 0x40434680d9009a 0x1d5c34984bd0046 0x9400886a30036) (w 0x3f42cc40238006 0x1a434d868d09fa 0x1a6402c8695173a 0xc00d84bd0046))))) (q (q (q (q (w 0xc2b186a10436 0x248a011c697004a 0x307c0d440298122 0xe40218695173a) (w 0x164c3c6869306ae 0x6c00183cb0026 0x4435180230ae2 0x1a5a009c0250d2e)) (q (w 0x45a002c6a1000a 0x68c12282c102d6 0x1d5c107869305c6 0x9434b80110d46) (w 0x1a740018013027e 0x344b74005800a 0x207c349822502d6 0x4c00281410c5e))) (q (q (w 0xc34b80110d46 0xd5c04c4005804a 0x2ea43c680e1058a 0x17c04040138546) (w 0x1d442782a7056e 0x127426e847506fa 0x4cc34d87fb0baa 0x10240bf868502de)) (q (w 0x158c23b80ab054a 0x4185869507ba 0x147c00280250006 0x6dc051401b8d3a) (w 0x1fec26e83990476 0x3458386448047 0x92c34982eb013a 0x1a6c0a28bfd0cc2)))) (q (q (q (w 0xf7400d86990046 0x4185869d0d2a 0x6e00280250006 0x1a4c40f8225179d) (w 0x9d4009824d0582 0x6c35185710546 0x418585630436 0x6e0128003000a)) (q (w 0x428780290c45 0x3e42f44029804a 0xe440cf80fb00ae 0x5145da83d2806b) (w 0xe4431d8029006a 0x940008bbf021a 0x1cc44634029862a 0x9400089450d7a))) (q (q (w 0xd61ba8637062a 0x261433583a101b9 0x2f4c1a7867f059e 0xc5401280011246) (w 0xf618a86588073 0x8740198057033d 0x4341c880290116 0xc540128001177e)) (q (w 0x82c0f982e28053 0x165428e8b968067 0xdd419d834f0cf2 0xa418a8039006a) (w 0x230424787948053 0x2282014c0290fb6 0x15441158c5f0b86 0x504317820f00a6))))))) (q (q (q (q (q (q (w 0xcc014813f18d6 0x4185801b062a 0xe0128003000a 0x6c2002c5df12dd) (w 0x54376401b802a 0xa62338118804b 0x624006823d01e5 0x118c27d8a508067)) (q (w 0x682016c02d0732 0x1fec24a837f0e96 0x2efc44340358efa 0xd6c2e04039965e) (w 0x32c01d85e3041e 0x9c418c822d011e 0x5d414885150f26 0xee16483b90a26))) (q (q (w 0xfe00182b30b3d 0x70c021c003046d 0xa34257821f1342 0x136001849d1022) (w 0x24c07a806b0959 0x1a32027c00301b2 0x155401f8051914a 0x13f40cd8a730d32)) (q (w 0x44351815b020a 0x1a84001801f0d2e 0x36c38b836a807f 0xfc3498053842e) (w 0xc350801f0d2e 0x14e0018052807f 0x13f400c824f0cf5 0x1f409d40198006)))) (q (q (q (w 0x65430e81f71052 0x12c366800f00be 0x41c3eb81df008e 0x177c06c83b5060a) (w 0x254c0018235000a 0x16001823502a6 0x7c00c803b0d39 0x183200cc0110d46)) (q (w 0x124434680a90d06 0x44351800b000a 0x64349809308ee 0x1601f86a10006) (w 0x1a8400281050d31 0xc248804e800b 0x7c00286968033 0x2f418d40058d42))) (q (q (w 0x1a7c5ab8892807f 0x692023c3dd000a 0x12e001815b0336 0x10ba002c0050d3d) (w 0x8640a8404f87a2 0x1e9c3c740578006 0x1a7448a8a290d32 0x1a5c00180570056)) (q (w 0x1a8448e8047000a 0xc1558a84800b 0x2dc0fc853c808f 0x1a3428884911026) (w 0xc2b8879d1192 0xc0ad80050336 0x1b0c34640598592 0x13434c869d0912))))) (q (q (q (q (w 0x1640018697000a 0x7e403c404d8592 0x232429782f10d3a 0xb24002815b0ae2) (w 0x2062026c04d0006 0x2e6415140598582 0x3a035c2c900d3 0x18744c08a7103b6)) (q (w 0x2ffc346869d0d0a 0xed42b8879d0076 0xb2438c84410d2e 0x172415140738006) (w 0x1104039869907fa 0x1a5c16480050e32 0xb24034800480f3 0x1882026c04d00f2))) (q (q (w 0xb1c28e866f00c6 0x22ac22384431032 0x18e0ba8bed062a 0x15bc2ee837b0a7d) (w 0x28c28f8379069a 0x20443fd877d0baa 0x6b2034c00309ba 0x44431588bd17de)) (q (w 0xe744fe813080f3 0x3fc09980750112 0x1a7418a80790d0a 0xf042508035016e) (w 0x4434b8699000a 0x56c248881302fe 0xbfc1a4800308ea 0x344346849102fe)))) (q (q (q (w 0x4434c8409000a 0xc34f804d0d46 0x1fe407581c2806b 0x119c5268349076e) (w 0x1a740f2874b106a 0x56c0cd82f7005a 0x1a8c00180110d2e 0xd634f804d006a)) (q (w 0x98c03180690d39 0x1a6435180110d2e 0x134002869f006a 0xc5402c803c80c7) (w 0x1a5c011869d02ea 0x1a8c008803500c6 0x200a011c04d0d3e 0xc01f40358aba))) (q (q (w 0x14e0298692807f 0x3413f81870e2d 0x14349821706d6 0x18642c940598006) (w 0xf9c2a6827306e6 0xc54450803110d2 0x30c34e87171136 0x164049821706d6)) (q (w 0x14c34b80050d26 0x6434240318006 0x33406883270d1a 0x1434e86a30d32) (w 0x1a4c04986970022 0x10434940198006 0x1a5c00c83fd007e 0x8c34940198046)))))) (q (q (q (q (q (w 0x132c26f8afe807f 0xe041b28bef0d06 0x124417f83070692 0x1a7418a80050942) (w 0x2ac00180930062 0xfc1ee86990812 0x10600280190046 0x2efc1c8895f0bd1)) (q (w 0x14e18a84cb021a 0x1a8c140816b0079 0x8d4005868300a6 0x24c34e8003001a) (w 0x10543d9403d8006 0x12441ec82eb066a 0x67a02cc003062a 0x1a344d885950872))) (q (q (w 0xdcc1d383af00b2 0x228443483e70882 0xc5401e80c31136 0x24c02084770d3a) (w 0x141e084a1007e 0xc00c80230062 0x8d40c582568033 0x6434f40238006)) (q (w 0xc248832a8033 0xf644980188063 0xfe00183b50c29 0x6427480350061) (w 0x15540d340318006 0xc43e9883513b2 0xc6001801902fe 0x297441889a1085d)))) (q (q (q (w 0x2a5c22082c11196 0x13a4018868d1392 0x100c34c804d0d46 0xc00c803d000a) (w 0x13c2ef40058d26 0xa1451884e70b12 0x2b7c11a821109d2 0x1600180050032)) (q (w 0x15542cf82b30299 0x6600184fd14e6 0x6435081cf0465 0x1a5400a86a30592) (w 0x56c002869f0d26 0x172200cc0030336 0xc616481751746 0x4b420f89050381))) (q (q (w 0x10a42d487f2806b 0x266a01ec6a10a42 0xf427e84e10a46 0x102c018869d1022) (w 0x1a5c00a86a300a2 0x1434f86930d2a 0x66001801908ee 0x1a4c351885d00ed)) (q (w 0x1a7c00c8005002a 0xc09983548033 0xf600286948063 0x6d415980510d45) (w 0x1a84001800515b2 0x6401e88270d2e 0x1043c78a288083 0x1e32020c0030032))))) (q (q (q (q (w 0x1042c68005039e 0x5842808820809b 0x11cc26c87850e0a 0x140e7862b0d0a) (w 0x200a027c0030b1a 0x11cc26c85b70aaa 0x13c3468a970582 0x1343518893080a)) (q (w 0x6423b800509d2 0x12da00cc0030082 0x57a020c0030552 0xc12e404d8006) (w 0x16600182ae809f 0x97a031c00304b5 0xc24840698006 0x1f6001825280f3))) (q (q (w 0x8d2040c0030179 0xc15940878006 0x22e001857c8113 0x1622046c00309cd) (w 0xc3c7408f8006 0x27e00185908123 0x176a051c0030b35 0xc2f740a58006)) (q (w 0x2a600185f8814f 0xaf2057c0030c39 0xc34040b78006 0x2f6001868a8173) (w 0x1b1205fc0030d69 0xc38240c58006 0x32e0018714818f 0x96206ec0030e45)))) (q (q (q (w 0xc3a440e98006 0x3c6001876e81d7 0x1ed2079c0030f09 0xc3dc40f58006) (w 0x3e6001877481ef 0x98207dc0030fc1 0xc3f740fd8006 0x41600187688203)) (q (w 0x1c5a083c0031005 0xc049410d8006 0x44600181648127 0x2042089c0030481) (w 0xc11c41178006 0x46e0018ade8233 0x1ce2058c0030161 0xc43a411d8006))) (q (q (w 0x4ae001889e823f 0x862084c0030211 0xc207412d8006 0x4ee00181588263) (w 0x85a005c0030015 0xc04d413f8006 0x50600182b08137 0x36a0a1c003029d)) (q (w 0xc03640db8006 0x12e02586a08007 0x12c01e88270075 0x25426986a28097) (w 0x1a8400c80050d32 0x128402a404b8096 0x1400a86a30ae2 0x1a7c00a86a30592))))))))) (q (q (q (q (q (q (q (w 0x66c00c86990f5e 0x15601e804b000a 0x1a5c00080570d3d 0xce202ac03d00aa) (w 0xdb42978551045a 0xa4416487930796 0x54351857102ea 0x1425083f30d3e)) (q (w 0x6434c803d0096 0x125c48b404b80aa 0x119c17c88d1020e 0x1a8a02bc31509d2) (w 0x434f80571732 0x15434c804b0d2e 0x1caa025c03d0032 0x6434c40438086))) (q (q (w 0x45c4b881108033 0x13f4023869d000a 0x10c2f440478d42 0x2e845e983490866) (w 0x13cc27f83730fe6 0x1444088852f10b6 0x127400282c91192 0x1a5c1468571022e)) (q (w 0x1a7c01680010d46 0x11c34e802b09ba 0x6600c804b007a 0xb62bb840d0b5d) (w 0x1ba200cc0190d25 0x543514025804a 0x3416840438d3e 0x4fc043869f008f)))) (q (q (q (w 0x2a4053404b8032 0x4fc350805581b2 0x55402580190136 0x1a7c01e80970032) (w 0x12e00c813f02a2 0x15e00c800b05c9 0x18ec02b82c51875 0x1a6448380cd0ce2)) (q (w 0xf402580190016 0x15e00c80930d3a 0x15e02b80050085 0xba423082130461) (w 0x64025806d8016 0x3ac2ef405780ae 0x65400c80050182 0x23404781130152))) (q (q (w 0x46c025809301b2 0x1634b801900ae 0x1600280070079 0x64002811b1451) (w 0x1e3078194800b 0x16c09080e701fd 0x6609980d700e2 0x64007807b03b5)) (q (w 0xc9c34281d70266 0x2bc42d89770882 0x15c4164879d0d1a 0x297a01ecaeb0d42) (w 0x14404480bd0252 0xf600283b5007a 0x5b2025c11900a1 0x16402e80610082))))) (q (q (q (q (w 0x4cc00c800f0276 0x110422583270d0a 0x1a34057871900e6 0x12c35085710f3a) (w 0x1a5434982c9007a 0x217c31140198d2e 0x22405e403d97de 0x6434c4041800a)) (q (w 0x414074800e8033 0x36c086808e8097 0x1f343424057827e 0x2e402082eb0266) (w 0x2143464041876a 0x106005843d0082 0x15c44ae895f0079 0x15c21e80410d42))) (q (q (w 0x1406c800b0d36 0x4ec027403d8d2a 0xf400c40418102 0x3fa00cc6990d2e) (w 0x23ec52f80bb0106 0x229434680af0fe2 0x63201ec6930032 0x4ac01040578076)) (q (w 0x4cc4c0834900ce 0x1a1434e808911f6 0xec02b86a100a2 0xf400c83c1104a) (w 0x1c82010c693000a 0x19745d88549021e 0xb61648435005a 0x50c55885e10c05)))) (q (q (q (w 0xfa42a883ad039a 0xbcc1e483cf0fba 0x266449b80e28077 0x860108698807b) (w 0x21c07c80470d41 0x177a023c0db027e 0x364350827b0282 0x4fc043804701a2)) (q (w 0x15e037868c808f 0x22b425587a30b55 0x1a6c04482f313c2 0x120c2ad8429039e) (w 0x1400589070782 0xccc23c87aa80b3 0xfd4179830d074e 0x110434d840b005e))) (q (q (w 0x10f406c83c100b2 0x1a32017c0050016 0xbc02b844b006a 0x1a640108019008e) (w 0x1fa00cc6970d3e 0x2418489b706be 0x15c41df4009800a 0x1434d40218d42)) (q (w 0xd6096835c805f 0xffc01f40478032 0x2c8c18440578032 0x20ac0c78a4b00fa) (w 0x141ff83b50ac6 0xffc02b80210ad2 0x13d405940218032 0x255c3a0892310b6)))))) (q (q (q (q (q (w 0x145417981cf0d42 0x1a6c0ba88610a26 0xa9a02bc0050592 0x47400780610f6e) (w 0x1d41c483230266 0xd241ce80af08e2 0x144404480bf01ee 0x5d45ff868510c2)) (q (w 0x11c015869d0592 0x15c02880598032 0x46c34986950d3a 0x8402380190056) (w 0x1a7402c805680a3 0x11c34a80190056 0x73c40d86a080af 0x1434a869b05e6))) (q (q (w 0x22c07a816880b3 0x1a4c02c8089013e 0x84028804700ae 0x3040ca4057800a) (w 0x364089808f0152 0x15c5b38a5f0d26 0x64023802b00a2 0x6634b86990042)) (q (w 0x6e4320402183a6 0x5f400c86e70592 0x6441386a10042 0x1a7a010c01910ba) (w 0x14600c804780ee 0xb141b083510071 0xe62b884490e32 0xfc202bc0050d36)))) (q (q (q (w 0x1a4c0c48087027e 0x14434f80570d3a 0x2b8a010c0210032 0x2aea02bc13f0306) (w 0x8202cc13f030e 0x1a0c05a4021806a 0x11242b883510a1e 0xe44ae809880b7)) (q (w 0x16c00586d91752 0x2174287894d06a2 0x142b880190892 0x5a201cc0510042) (w 0xb045cd4051814a 0x24434980870ef6 0x112434d869d0f4e 0xe401580210032))) (q (q (w 0x1c6200cc699000a 0x9f4160816b07c2 0x46c04380c3011a 0x213451780568043) (w 0xe604380410196 0xb2434b83e50925 0xf7c00c40578032 0x15e02b86930d2e)) (q (w 0x1a72016c02d0075 0x243c27984af0972 0xee044813101f6 0x1a5401d802d0d19) (w 0x15c017801908ee 0x8c2016c2c90d42 0x1184050868d0e36 0x1a5c35082c9005a))))) (q (q (q (q (w 0x27443e402d8032 0x1a540458063027a 0x1a4c09f8055010e 0x1ecc0ff403b805e) (w 0x1b434940558d0a 0x1a8434b802d0076 0x1e32016c0570032 0xb2401e403b83c2)) (q (w 0xbc34a801908ee 0x1a201ec057005a 0x28c08e800f009a 0x3940fe80450386) (w 0x2bc091896f024e 0x3406c8461026a 0xec01e8693010e 0x6402b802d0d2e))) (q (q (w 0xa0c09b8054805b 0xac34e817508c2 0x100409281010d26 0x6401686970d3e) (w 0x11dc0768138805b 0xee03b80190002 0xf4c01ec0ef0599 0x1e3421c82e50546)) (q (w 0x1134297803b0d1a 0xb240178719089e 0x1dc2b8813f0d26 0x113409c403b805a) (w 0xe4349801d10b6 0x1a5423b80ed00f2 0x7603b80190002 0x216c172803d16a5)))) (q (q (q (w 0xe607084390592 0x3c1e980330d39 0x34020895f00b2 0xe434980870016) (w 0x1a343c68439084a 0x1a542b8895d003a 0xbc01d800100ee 0xb200ec69f005a)) (q (w 0x1ac016403380ee 0x257402980128073 0xb4017800b0ae2 0x2c01c86928017) (w 0x2e34f801d0066 0x4e0028051009d 0x1a4a00ec0350015 0xb4017869d123e))) (q (q (w 0x7600e800b0056 0x1a7424c802115c1 0xb4413802b005e 0x6408d88710d2a) (w 0x12a005c01d0016 0xac06e8279000e 0x1a5a003c11b010e 0x1a7c00cc00b01a6)) (q (w 0x17a2010c047003b 0x2fc2016c41d13fe 0xe4c0168483022a 0x1264260874713da) (w 0x66439a4033825e 0xcc00b838d0d76 0x5e005849913ca 0x5c34c80290d45))))))) (q (q (q (q (q (w 0x7400080250042 0xb92019c00b005e 0x1a3423380ad112e 0x5c34c83150d46) (w 0xbc00e80210066 0x272200bc6930016 0x5c34f401d888e 0x110c4f286ba802f)) (q (w 0x2c24c89c9003a 0xf7400f801a803b 0x6e00586a10032 0x43400780b71095) (w 0x9e40c181870196 0x4fc020800d0d46 0x92010c00b010e 0x6c00c80210002))) (q (q (w 0x1400b84bd093e 0x1a8a000c69f0016 0x4434b40178016 0x1304106802c804b) (w 0x2ec315839309c6 0x422016c4770d0a 0x7c350802d030a 0x5403c80010d3a)) (q (w 0x434e868d019e 0xce34980170032 0x34434c81910d39 0x7c35080330002) (w 0x1a7c00b80150032 0x1c2c01080148067 0x1044002800b093e 0x409f80870036)))) (q (q (q (w 0x142438340158066 0x21c09f80150e1a 0xd400580010066 0xf6c004800e8003) (w 0x1e7a004c0c50162 0xa94000400f88e6 0x1e16e8006802b 0x324084802301bd)) (q (w 0x6e03c830705ba 0x3cc0188a8f0215 0x40a010c17f0266 0x23c16d8a4d004e) (w 0x3c403c80cb0026 0x1c000811b010e 0x1ae4000400781fa 0x1a6401686a08027))) (q (q (w 0x10240044023803e 0x8c09980f315d6 0x4008856300f2 0x7c35080d10d1a) (w 0x1a4c00b8699004a 0x1a5c5ab803e8013 0x1a7c015869d123e 0x14000869b0d26)) (q (w 0x3c00e8696803f 0x1a3434f802b0d3a 0x1a8400f869b0d32 0x1400b80090c86) (w 0xfb406a805e8013 0x4cc010801b023e 0x102400680150d0a 0x1a64008857f0d42))))) (q (q (q (w 0xc2a006c0010ac6 0x1a6400680190156 0x34003869e801b 0x1a5400080170012) (w 0x26c45948684800f 0x1a5400080290d1a 0x2003c007002e 0xf040034001923e)) (q (w 0x3600580430013 0x130400989990bd1 0x3e00389371152 0xd2428385791339) (w 0x4cc079806512fe 0x244c06b811c8023 0x3cc1f780110006 0x2d9c26c80c70266))) (q (q (w 0x1a1426c81c5001e 0x1a4c0e782f30c56 0x1a6434d869d0d42 0xac0028009000e) (w 0x34246804908e6 0x3400b8037002e 0x401740038d2e 0x34015869d0006)) (w 0x2b8404385fa8003 0x3404886930d46 0x2c00380030002 0x6802b0d3a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h76 h79 h100 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u120 := (R (R (R Z3936 u12 12) u56 56) u76 76)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),Z2255,Z3475⟩,⟨Z404,(R Z1393 u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3871⟩,⟨(R Z722 u110 110),Z1756,(R u120 Z2792 120),Z4141⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),(R u121 Z3137 121),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1224 120),Z2335,Z3522⟩,⟨Z466,(R u85 Z1488 85),Z2541,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u79 Z772 79),Z1808,(R u120 Z2838 120),(R u79 Z772 79)⟩,⟨Z1001,Z2052,(R (R (R Z3210 u110 110) u122 122) u128 128),Z1001⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2382,Z3666⟩,⟨(R Z507 u76 76),Z1553,Z2610,Z4027⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 Z2909 120) u128 128),Z896⟩,⟨(R u85 Z1066 85),Z2117,Z3319,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,(R Z1340 u122 122),(R u79 Z2415 79),Z3773⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1614 32),Z2677,Z4114⟩,⟨Z927,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z927⟩,⟨Z1128,Z2188,Z3422,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R (R Z2274 u76 76) u100 100),Z3493⟩,⟨(R u1 Z414 1),Z1435,Z2479,Z3908⟩,⟨(R u79 Z755 79),(R (R Z1761 u97 97) u100 100),Z2796,Z4152⟩,⟨Z971,Z2009,(R u121 Z3150 121),Z971⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2341,Z3551⟩,⟨Z478,Z1532,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3945⟩,⟨Z777,(R (R Z1813 u97 97) u100 100),(R u120 Z2842 120),Z777⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3231,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z3690⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1560 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4041⟩,⟨Z900,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57),Z900⟩,⟨(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323,(R u21 Z1080 21)⟩⟩,⟨⟨Z290,Z1358,Z2420,Z3813⟩,⟨(R u79 Z656 79),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u120 Z2684 120),Z4121⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3428,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1196 32),(R u37 Z2287 37),Z3500⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),(R (R Z2485 u110 110) u128 128),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u79 Z761 79),(R u36 Z1771 36),Z2806,(R u79 Z761 79)⟩,⟨Z982,(R u36 Z2024 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z982⟩⟩,⟨⟨Z88,(R u57 Z1254 57),Z2345,Z3613⟩,⟨Z491,Z1544,Z2586,Z3954⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1831 36),Z2852,(R (R Z799 u12 12) u15 15)⟩,⟨Z1040,(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R u36 Z148 36),Z1325,(R Z2404 u15 15),Z3746⟩,⟨(R u79 Z551 79),(R Z1579 u15 15),Z2639,Z4049⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),(R u57 Z2928 57),(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),Z2158,Z3328,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3821⟩,⟨Z684,(R u36 Z1725 36),(R Z2697 u100 100),Z4125⟩,⟨Z943,(R u37 Z1971 37),(R u57 Z3106 57),Z943⟩,⟨(R u21 Z1143 21),Z2214,Z3446,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1215 120),(R Z2325 u110 110),Z3506⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R u57 Z2490 57),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u79 Z767 79),(R u36 Z1775 36),(R (R Z2827 u53 53) u56 56),(R u79 Z767 79)⟩,⟨Z989,(R u120 Z2045 120),(R (R (R Z3205 u110 110) u122 122) u128 128),Z989⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2349,Z3644⟩,⟨Z503,(R Z1548 u96 96),(R Z2592 u122 122),Z4018⟩,⟨Z818,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2898 120),Z818⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),(R (R Z3262 u123 123) u128 128),(R u21 Z1050 21)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1336 u122 122),Z2411,Z3756⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),(R Z2645 u123 123),Z4057⟩,⟨Z923,(R u101 Z1932 101),(R u121 Z2941 121),Z923⟩,⟨(R u85 Z1109 85),(R (R Z2168 u110 110) u122 122),Z3415,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,(R Z1389 u123 123),Z2437,Z3825⟩,⟨Z718,Z1729,(R (R Z2776 u53 53) u56 56),Z4133⟩,⟨Z954,(R u101 Z1985 101),(R u57 Z3118 57),Z954⟩,⟨(R u85 Z1157 85),(R Z2221 u123 123),Z3470,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),Z2261,Z3488⟩,⟨Z405,Z1422,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3872⟩,⟨(R Z723 u110 110),Z1757,(R u120 Z2793 120),Z4146⟩,⟨Z967,(R u101 Z1997 101),(R u121 Z3138 121),Z967⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1227 120),Z2336,Z3524⟩,⟨Z469,(R u85 Z1490 85),Z2548,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u79 Z773 79),Z1809,(R u120 Z2839 120),(R u79 Z773 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u120 Z2053 120),Z3211,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2383,Z3668⟩,⟨Z512,(R u32 Z1554 32),Z2613,Z4032⟩,⟨Z897,(R u101 Z1889 101),(R (R u120 Z2910 120) u128 128),Z897⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2122,Z3320,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z285,Z1341,Z2416,Z3774⟩,⟨(R u79 Z645 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u120 Z2678 120),Z4115⟩,⟨Z928,(R Z1957 u110 110),Z3052,Z928⟩,⟨Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1187 32),(R (R Z2275 u76 76) u100 100),Z3495⟩,⟨(R u1 Z415 1),(R (R Z1441 u76 76) u96 96),(R (R Z2482 u110 110) u128 128),Z3917⟩,⟨(R u79 Z756 79),(R (R Z1762 u97 97) u100 100),Z2797,Z4153⟩,⟨Z979,Z2011,(R Z3155 u117 117),Z979⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2342,Z3557⟩,⟨Z479,Z1533,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3950⟩,⟨(R u32 Z791 32),(R (R Z1814 u97 97) u100 100),Z2849,(R u32 Z791 32)⟩,⟨Z1017,(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1017⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2390,Z3694⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1562 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4042⟩,⟨Z901,Z1905,(R u57 Z2925 57),Z901⟩,⟨(R u21 Z1082 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325,(R u21 Z1082 21)⟩⟩,⟨⟨Z293,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3816⟩,⟨(R u79 Z660 79),Z1712,(R u120 Z2686 120),Z4122⟩,⟨Z936,(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),Z936⟩,⟨(R u21 Z1140 21),Z2198,Z3430,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1199 32),(R u37 Z2290 37),Z3501⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),(R Z2486 u128 128),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u79 Z762 79),(R u36 Z1772 36),Z2823,(R u79 Z762 79)⟩,⟨(R Z983 u81 81),Z2026,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1256 u17 17),Z2346,Z3635⟩,⟨Z492,Z1545,(R Z2588 u122 122),Z3958⟩,⟨(R u79 Z805 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2858 u117 117),(R u79 Z805 79)⟩,⟨Z1041,(R Z2086 u33 33),(R (R Z3258 u123 123) u128 128),Z1041⟩⟩,⟨⟨(R u36 Z151 36),Z1326,(R Z2406 u15 15),Z3749⟩,⟨Z554,(R u79 Z1591 79),(R Z2641 u123 123),Z4054⟩,⟨(R Z908 u17 17),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z908 u17 17)⟩,⟨(R u85 Z1106 85),(R (R Z2164 u110 110) u122 122),Z3351,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1369,(R u79 Z2427 79),Z3822⟩,⟨(R (R Z692 u30 30) u142 142),(R u36 Z1726 36),Z2753,Z4126⟩,⟨Z944,(R u37 Z1972 37),(R u57 Z3111 57),Z944⟩,⟨(R u21 Z1144 21),(R Z2217 u123 123),Z3447,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1218 120),Z2330,Z3517⟩,⟨Z455,(R u85 Z1481 85),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3932 u12 12) u76 76)⟩,⟨(R u79 Z768 79),Z1782,(R (R Z2829 u53 53) u56 56),(R u79 Z768 79)⟩,⟨Z990,Z2046,(R (R Z3206 u122 122) u128 128),Z990⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2351,Z3661⟩,⟨Z504,(R Z1549 u96 96),(R Z2593 u122 122),Z4024⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128),(R (R Z829 u76 76) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),(R Z3263 u123 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z173,(R Z1337 u122 122),(R u79 Z2412 79),Z3757⟩,⟨Z558,Z1597,(R Z2646 u123 123),Z4058⟩,⟨Z924,(R u101 Z1934 101),(R u121 Z2942 121),Z924⟩,⟨(R u85 Z1110 85),(R (R Z2169 u110 110) u122 122),Z3417,(R u85 Z1110 85)⟩⟩,⟨⟨Z401,(R Z1390 u123 123),Z2439,Z3854⟩,⟨(R Z719 u110 110),Z1732,(R (R Z2777 u53 53) u56 56),Z4134⟩,⟨Z956,(R u101 Z1986 101),(R u57 Z3124 57),Z956⟩,⟨(R u85 Z1166 85),(R Z2222 u123 123),Z3471,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),(R (R Z2271 u76 76) u100 100),Z3489⟩,⟨Z406,Z1424,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u79 Z751 79),Z1758,(R u120 Z2794 120),Z4147⟩,⟨Z969,(R u101 Z1998 101),(R u121 Z3143 121),Z969⟩⟩,⟨⟨(R u65 Z65 65),Z1235,Z2339,Z3525⟩,⟨Z476,(R u85 Z1493 85),Z2560,Z3943⟩,⟨(R u79 Z774 79),Z1810,(R u120 Z2840 120),(R u79 Z774 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u120 Z2057 120),Z3225,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2385,Z3670⟩,⟨Z528,(R u32 Z1557 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4033⟩,⟨Z898,(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128),Z898⟩,⟨Z1076,Z2124,Z3321,Z1076⟩⟩,⟨⟨Z287,Z1352,(R u79 Z2417 79),Z3810⟩,⟨(R u79 Z647 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u120 Z2680 120),Z4116⟩,⟨Z929,Z1958,(R (R (R Z3099 u122 122) u123 123) u128 128),Z929⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),(R u37 Z2278 37),Z3496⟩,⟨(R u1 Z417 1),(R (R Z1445 u76 76) u96 96),(R Z2483 u110 110),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u79 Z757 79),Z1765,Z2799,Z4166⟩,⟨Z980,(R u36 Z2016 36),Z3158,Z980⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),Z2343,Z3610⟩,⟨(R Z480 u12 12),Z1536,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3951⟩,⟨(R u32 Z793 32),(R u36 Z1819 36),Z2850,(R u32 Z793 32)⟩,⟨Z1020,(R u57 Z2074 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1020⟩⟩,⟨⟨(R u65 Z130 65),Z1315,Z2394,Z3703⟩,⟨(R (R Z537 u12 12) u15 15),Z1566,Z2630,Z4043⟩,⟨Z903,(R u37 Z1906 37),(R u57 Z2926 57),Z903⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3326,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3817⟩,⟨Z671,(R u36 Z1723 36),Z2688,Z4123⟩,⟨Z941,(R u37 Z1969 37),(R (R Z3104 u122 122) u128 128),Z941⟩,⟨(R u21 Z1141 21),Z2201,Z3441,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1205 u56 56),(R u101 Z2313 101),Z3503⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),(R (R Z2487 u110 110) u128 128),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u79 Z763 79),(R u36 Z1773 36),Z2824,(R u79 Z763 79)⟩,⟨(R Z985 u81 81),(R u36 Z2029 36),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),Z2347,Z3639⟩,⟨Z495,Z1546,(R Z2589 u122 122),Z3960⟩,⟨(R u79 Z807 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2888 120),(R u79 Z807 79)⟩,⟨(R u21 Z1044 21),(R u121 Z2093 121),(R (R Z3259 u123 123) u128 128),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1328,(R Z2408 u15 15),Z3752⟩,⟨(R u79 Z555 79),Z1592,(R Z2642 u123 123),Z4055⟩,⟨Z920,(R u37 Z1911 37),(R u121 Z2939 121),Z920⟩,⟨(R u85 Z1107 85),(R (R Z2166 u110 110) u122 122),Z3352,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1372,(R u79 Z2428 79),Z3823⟩,⟨Z705,(R u36 Z1727 36),Z2770,Z4130⟩,⟨Z945,(R u37 Z1974 37),(R u57 Z3112 57),Z945⟩,⟨(R Z1154 u151 151),(R Z2219 u123 123),Z3449,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1220,Z2332,Z3519⟩,⟨Z459,(R u85 Z1482 85),(R u121 Z2516 121),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u79 Z769 79),Z1785,(R (R Z2830 u53 53) u56 56),(R u79 Z769 79)⟩,⟨Z992,(R u120 Z2047 120),(R (R (R Z3207 u110 110) u122 122) u128 128),Z992⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2353,Z3663⟩,⟨Z505,(R Z1550 u96 96),Z2594,Z4025⟩,⟨Z883,(R u37 Z1875 37),(R (R u120 Z2907 120) u128 128),Z883⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3317,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,(R Z1338 u122 122),Z2413,Z3765⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1598 79),(R u120 Z2674 120),Z4063⟩,⟨Z925,(R u101 Z1937 101),(R u121 Z2943 121),Z925⟩,⟨(R u85 Z1111 85),Z2170,Z3418,(R u85 Z1111 85)⟩⟩,⟨⟨Z402,(R Z1391 u123 123),Z2444,Z3866⟩,⟨(R Z720 u110 110),(R Z1737 u33 33),(R u120 Z2790 120),Z4139⟩,⟨(R Z957 u17 17),(R u101 Z1987 101),(R Z3129 u53 53),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),Z2250,Z3472,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1180,(R (R Z2273 u76 76) u100 100),Z3491⟩,⟨(R u1 Z408 1),Z1429,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u79 Z753 79),(R (R Z1760 u97 97) u100 100),(R u120 Z2795 120),Z4151⟩,⟨Z970,(R u101 Z2000 101),(R u121 Z3144 121),Z970⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2340,Z3547⟩,⟨Z477,Z1496,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3944⟩,⟨(R u79 Z775 79),Z1811,(R u120 Z2841 120),(R u79 Z775 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2064,Z3227,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2387,Z3689⟩,⟨Z532,(R u32 Z1558 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4034⟩,⟨Z899,(R u101 Z1895 101),(R u57 Z2923 57),Z899⟩,⟨(R u21 Z1077 21),Z2135,Z3322,(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1355,(R u79 Z2418 79),Z3811⟩,⟨(R u79 Z648 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2682,Z4117⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1193 32),(R u37 Z2284 37),Z3498⟩,⟨(R u1 Z420 1),(R (R Z1446 u76 76) u96 96),(R (R Z2484 u110 110) u128 128),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u79 Z760 79),(R u36 Z1770 36),(R Z2804 u117 117),Z4167⟩,⟨Z981,(R u36 Z2022 36),Z3166,Z981⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2344,Z3611⟩,⟨(R Z481 u12 12),Z1543,Z2583,Z3953⟩,⟨(R u32 Z797 32),(R u36 Z1822 36),Z2851,(R u32 Z797 32)⟩,⟨Z1038,(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨Z141,Z1319,Z2399,Z3742⟩,⟨(R u79 Z550 79),Z1571,Z2636,Z4048⟩,⟨(R Z904 u17 17),(R u37 Z1907 37),(R u57 Z2927 57),(R Z904 u17 17)⟩,⟨(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2425,Z3820⟩,⟨Z675,(R u36 Z1724 36),(R u120 Z2691 120),Z4124⟩,⟨Z942,(R u37 Z1970 37),Z3105,Z942⟩,⟨(R u21 Z1142 21),Z2205,Z3443,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,(R u101 Z2320 101),Z3505⟩,⟨(R u65 Z447 65),(R (R Z1470 u30 30) u157 157),Z2488,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u79 Z766 79),(R u36 Z1774 36),Z2826,(R u79 Z766 79)⟩,⟨(R Z988 u81 81),(R Z2035 u56 56),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2348,Z3641⟩,⟨Z502,(R Z1547 u96 96),(R Z2591 u122 122),Z4017⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2897 120),(R u79 Z812 79)⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),(R (R Z3260 u123 123) u128 128),(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1331,Z2409,Z3754⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R Z2644 u123 123),Z4056⟩,⟨Z922,(R u37 Z1913 37),(R u121 Z2940 121),Z922⟩,⟨(R u85 Z1108 85),(R Z2167 u122 122),Z3412,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1375,Z2435,Z3824⟩,⟨Z709,(R u36 Z1728 36),Z2771,Z4132⟩,⟨Z946,(R Z1983 u167 167),(R u57 Z3117 57),Z946⟩,⟨(R u85 Z1156 85),(R Z2220 u123 123),Z3469,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1221 120),Z2333,Z3521⟩,⟨Z465,(R u85 Z1487 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u79 Z771 79),(R Z1791 u33 33),(R u120 Z2837 120),(R u79 Z771 79)⟩,⟨Z995,(R u120 Z2051 120),(R (R Z3209 u110 110) u122 122),Z995⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),Z2354,Z3665⟩,⟨(R Z506 u76 76),(R Z1552 u96 96),Z2607,Z4026⟩,⟨Z894,(R u37 Z1879 37),(R u120 Z2908 120),Z894⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),Z3318,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1339 u122 122),Z2414,Z3769⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1599 79),Z2675,Z4064⟩,⟨Z926,(R u101 Z1938 101),(R u121 Z2944 121),Z926⟩,⟨(R u85 Z1112 85),Z2183,Z3420,(R u85 Z1112 85)⟩⟩,⟨⟨Z403,(R Z1392 u123 123),Z2450,Z3868⟩,⟨(R Z721 u110 110),Z1755,(R u120 Z2791 120),Z4140⟩,⟨(R Z959 u17 17),(R u101 Z1995 101),(R u121 Z3132 121),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),Z2252,Z3473,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
