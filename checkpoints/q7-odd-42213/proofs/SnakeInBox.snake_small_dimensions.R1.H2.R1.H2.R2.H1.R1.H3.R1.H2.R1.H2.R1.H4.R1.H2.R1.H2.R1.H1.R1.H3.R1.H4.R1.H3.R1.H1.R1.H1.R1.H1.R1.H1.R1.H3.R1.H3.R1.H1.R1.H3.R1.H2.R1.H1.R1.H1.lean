import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 15906611405) (lf 2056403)) (node (node (lf 112709673787525) (lf 1597547) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 120960574963908) (lf 3514795)) (node (lf 14429642899) (lf 4228341787) (lf 123710025162959) (lf 3375433)) (node (lf 15100813469) (lf 6778691653) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 16040714439) (lf 2072827)) (node (node (lf 11745222791) (lf 138552693194836) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 136903762043093) (lf 3490077)) (node (lf 12550643867) (lf 8389107765) (lf 193520556818464) (lf 3539285)) (node (lf 55528088969221) (lf 6912925767) (lf 909419) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 7583965201) (lf 1153060609606779068)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 14832853147) (lf 3522857)) (node (lf 990895282853224602) (lf 1135011022429847708) (lf 1859683) (lf 3342691)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 110016824881924623630434348) (lf 92369446043676))) (node (node (node (lf 1140924423) (lf 15772074038) (lf 1140924423) (lf 1140924423)) (lf 1433647) (lf 14295916691) (lf 17249050849)) (node (node (lf 10182981046450943836164) (lf 16913358972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1499191) (lf 139103053717709) (lf 3408183)) (node (lf 999903581619568790) (lf 175926021685280) (lf 130307497435301) (lf 3211631)) (node (lf 127005338443943) (lf 1925327) (lf 62129856946257) (lf 11275624488)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 1695823) (lf 1728691)) (node (node (lf 95118293049477) (lf 2031683) (lf 95118293049477) (lf 95118293049477)) (lf 3288719401) (lf 1540282755446358086) (lf 3211529)) (node (lf 14429905047) (lf 12819325083) (lf 15101321423) (lf 3490121)) (node (lf 303139) (lf 55531042021381) (lf 1044962122311188646) (lf 3309947))) (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 16040714383) (lf 16846119099)) (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 97318457376912) (lf 16711885015) (lf 3227941)) (node (lf 14698111123) (lf 68723570810925) (lf 123710025212121) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1958123) (lf 116557896908816))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 123159329751244) (lf 17249034431)) (node (node (lf 14161207443) (lf 16644866148) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 123709890978005) (lf 3260715)) (node (lf 14966841505) (lf 1432179320012849198) (lf 8634112179769926238370) (lf 3457381)) (node (lf 30239724216359) (lf 180324605132808) (lf 130307497500845) (lf 13087506460))) (node (node (node (lf 2751602697) (lf 14227767363) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 8043744303020015894674) (lf 3162371)) (node (lf 1252030384766599174) (lf 1396146124410372118) (lf 9298167940976811344076) (lf 3211583)) (node (lf 1318945) (lf 1597507) (lf 1062975421309026468) (lf 3342703)) (node (lf 100617059360903) (lf 1679437) (lf 13577312605488510795824) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 1335408) (lf 1597573) (lf 1597573)) (lf 128104447402121) (lf 6375989319) (lf 17181909224)) (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 12617996332616565440534) (lf 3490065)) (node (lf 10738647176) (lf 1548349) (lf 1827035) (lf 3244363)) (node (lf 1351843) (lf 125907840311429) (lf 128108608659625) (lf 3441021))) (node (node (node (lf 13221568645) (lf 11275206696) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 7583965263) (lf 1711436586065690684)) (node (node (lf 97316510998665) (lf 138552827412566) (lf 97316510998665) (lf 97316510998665)) (lf 3959857203) (lf 16711950553) (lf 3227943)) (node (lf 10478020867438799962132) (lf 139100906021045) (lf 141302345474257) (lf 3318163)) (node (lf 125905692598437) (lf 127007486173319) (lf 68727060930661) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 1728595) (lf 16846282975)) (node (node (lf 29139004465171) (lf 15435956326) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 121510733455517) (lf 3244337)) (node (lf 12819062927) (lf 12819292335) (lf 59930162274341) (lf 3408231)) (node (lf 56627600613383) (lf 745551) (lf 62129856897103) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 1531270608053633044) (lf 3252619)) (node (lf 14429642899) (lf 105015642742935) (lf 9298167940976408625308) (lf 3408193)) (node (lf 6509830161) (lf 811075) (lf 1612349146651181126) (lf 3457393)) (node (lf 6715398561535624495238) (lf 7315496973) (lf 1007715) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 14966989007) (lf 2056315)) (node (node (lf 9731956871) (lf 14227955796) (lf 9731956871) (lf 9731956871)) (lf 7583703081) (lf 999917878962176150) (lf 3293461)) (node (lf 118757994446984) (lf 68723570860085) (lf 1827023) (lf 3391829)) (node (lf 1351717) (lf 1026932878448541828) (lf 128108541542568) (lf 3383707))) (node (node (node (lf 882795696314450053) (lf 12080144436) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053944579064430754) (lf 62128917192781) (lf 141304224653501)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 8255168603) (lf 3408169)) (node (lf 121508719763613) (lf 139100905971869) (lf 9445746397716005191840) (lf 3473761)) (node (lf 99517413499013) (lf 1035941177349128326) (lf 68727060930605) (lf 16644177936))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 6107619411) (lf 140754267390142)) (node (node (lf 46731190509573) (lf 1925232) (lf 46731190509573) (lf 46731190509573)) (lf 12617949362) (lf 123709890928797) (lf 3473717)) (node (lf 14966841495) (lf 4228358193) (lf 1603340847750348836) (lf 3178861)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 16040911055) (lf 10469900316))) (node (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 121510330785989) (lf 3350935)) (node (lf 12282159239) (lf 104465886920854) (lf 1576312652513886286) (lf 3522881)) (node (lf 15100813469) (lf 1859779) (lf 13208364209366475784230) (lf 3359091)) (node (lf 26940786663461) (lf 14027432077) (lf 811059) (lf 14362632278))))) (node (node (node (node (node (lf 286725) (lf 15435874339) (lf 286725) (lf 286725)) (lf 1333088032240467976) (lf 14832738445) (lf 2056371)) (node (node (lf 95118293082253) (lf 1925315) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 120960776315076) (lf 3547567)) (node (lf 118209782145171) (lf 12819341499) (lf 15101321431) (lf 3408201)) (node (lf 123705863938193) (lf 5704818693) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 13893165199) (lf 16980599003)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 14564384981) (lf 3522845)) (node (lf 14698127515) (lf 4094009373) (lf 1585320401457250336) (lf 3359063)) (node (lf 55528894341157) (lf 5839052807) (lf 876643) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 125356405981236) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 62128917192721) (lf 1139548160517701820)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 14967070931) (lf 3162411)) (node (lf 990895282853224588) (lf 1564735) (lf 6913040483) (lf 3375461)) (node (lf 8412526040113757855906) (lf 180325276237892) (lf 110016824868412175078228012) (lf 98966515908636))) (node (node (node (lf 2751537159) (lf 12214730806) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 14698602707) (lf 17249018081)) (node (node (lf 1237015) (lf 2031728) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 121510330736797) (lf 3473719)) (node (lf 999903581619568782) (lf 1441185969645944864) (lf 1062977070778040516) (lf 3244399)) (node (lf 100616656707719) (lf 1794243) (lf 62129856946225) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 5436465223) (lf 137454121795762)) (node (node (lf 112710479093893) (lf 2031811) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 1540282755446358038) (lf 3227913)) (node (lf 10805764233) (lf 12550824091) (lf 1843423) (lf 3539273)) (node (lf 319523) (lf 97926681115943859833552900) (lf 1071984270166769830) (lf 3375485))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 82209907429036952849072136) (lf 15772336214) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318323159184) (lf 136904298930389) (lf 3309861)) (node (lf 981886983818403986) (lf 68723570810909) (lf 141302345490649) (lf 3539287)) (node (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 1925347) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 12080513076) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 114912791199888) (lf 17248936159)) (node (node (lf 12013756563) (lf 138553766936676) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 139103322218715) (lf 3309867)) (node (lf 10403111055) (lf 12819325111) (lf 1876069) (lf 3506533)) (node (lf 56628003282983) (lf 180325276237832) (lf 1067481769849749676) (lf 116558702215196))) (node (node (node (lf 9740061023700435124228) (lf 14228676692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 1744981) (lf 3187075)) (node (lf 1252047976952643590) (lf 1396149973036613654) (lf 8265136760400524181660) (lf 3277119)) (node (lf 2214830097) (lf 565315) (lf 1062977070777794724) (lf 3375473)) (node (lf 127005875364007) (lf 5436448837) (lf 13577312605488510795824) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 2031651) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 7449731143) (lf 17181909208)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702993) (lf 119311441649815) (lf 3358995)) (node (lf 118757994446984) (lf 4094124085) (lf 14967038159) (lf 3293515)) (node (lf 1368227) (lf 125908377182341) (lf 136904835915945) (lf 3473789))) (node (node (node (lf 11074117765) (lf 16644374568) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 62128917192783) (lf 208915598884924)) (node (node (lf 114910844559501) (lf 125359358771296) (lf 114910844559501) (lf 114910844559501)) (lf 3557187603) (lf 1117015867454570708) (lf 3309863)) (node (lf 10478020867438799912972) (lf 139100906021021) (lf 141302345474209) (lf 3375457)) (node (lf 99517145063557) (lf 127008023044231) (lf 62129722662989) (lf 9664552976))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 5839167571) (lf 16846282943)) (node (node (lf 46731190509587) (lf 16644882534) (lf 46731190509587) (lf 46731190509587)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3375413)) (node (lf 14966546575) (lf 12819292335) (lf 1603340847750594628) (lf 3457383)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 62129856897071) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 186922681647124) (lf 3260675)) (node (lf 1237127) (lf 104465887019174) (lf 1826911) (lf 3440961)) (node (lf 1297089471455658000) (lf 1614019) (lf 1612349146651181094) (lf 3482023)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1007699) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 16040730831) (lf 8389615707)) (node (node (lf 113809185431687) (lf 15772319828) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 972895731106496662) (lf 3326229)) (node (lf 14496825480) (lf 68723570860061) (lf 1843297) (lf 3424597)) (node (lf 29140078370853) (lf 1630279) (lf 136355080093864) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 53331750395921) (lf 141304224522429)) (node (node (lf 7674638256168252850316) (lf 15033303136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 14967087323) (lf 3424553)) (node (lf 121508719730829) (lf 139100905906333) (lf 9445746397716005126304) (lf 3490145)) (node (lf 125906229502117) (lf 1035945575395639430) (lf 68726792429645) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 5839151123) (lf 140753462083774)) (node (node (lf 46732801187861) (lf 2031723) (lf 46732801187861) (lf 46732801187861)) (lf 12148162724) (lf 139103322218701) (lf 3506485)) (node (lf 14966841487) (lf 4228358177) (lf 130307766132933) (lf 3244397)) (node (lf 88859811120685952352403462) (lf 1925325) (lf 16040911023) (lf 16644276252))) (node (node (node (lf 756683911430455428) (lf 15436636262) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745419407) (lf 990910679573217476) (lf 3416479)) (node (lf 14429642887) (lf 855784546461073558) (lf 1576312102422495310) (lf 3547567)) (node (lf 1319057) (lf 1613893) (lf 131407277777095) (lf 3391859)) (node (lf 22542605918217) (lf 14832738501) (lf 679987) (lf 15033172003))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 15906480269) (lf 1859795)) (node (node (lf 112710479126669) (lf 917571) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 1761367) (lf 3383707)) (node (lf 12282159239) (lf 12685107355) (lf 15101321431) (lf 3424585)) (node (lf 15100813457) (lf 6778560517) (lf 1071984270166999238) (lf 3187075))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 16040845519) (lf 2056411)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 97318457409704) (lf 136904298930391) (lf 3211553)) (node (lf 120407060603027) (lf 8389107757) (lf 1585320401457250336) (lf 3408215)) (node (lf 55528894275589) (lf 6912794631) (lf 1007723) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 123709085573265) (lf 1153060608667254972)) (node (node (lf 82814444134824463330082835) (lf 15772450916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6863008549520194945170) (lf 14698569883) (lf 3195179)) (node (lf 12819112087) (lf 4228341815) (lf 106993846205060452603936802) (lf 3391845)) (node (lf 8412490009117514285188) (lf 1477224662940811272) (lf 139104127590605) (lf 100066027552796))) (node (node (node (lf 1140924421) (lf 16644489270) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 14430134419) (lf 141304224751841)) (node (node (lf 47832446984211) (lf 16912449648) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711974) (lf 139103053717661) (lf 3506487)) (node (lf 999903581619536014) (lf 175926021586976) (lf 1062977070778040484) (lf 3285391)) (node (lf 127005875314855) (lf 1925339) (lf 1657386792662171728) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 6376005711) (lf 141303956185305)) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (lf 7583703087) (lf 1540278906820018198) (lf 3293455)) (node (lf 14563942551) (lf 16845856923) (lf 14967070935) (lf 3162443)) (node (lf 417827) (lf 125908377247941) (lf 1071983720075411622) (lf 3391869))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 1712209) (lf 68727732019261)) (node (node (lf 82209907429036952849055752) (lf 14362214486) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 15101272277) (lf 3326245)) (node (lf 1286173) (lf 68723570745373) (lf 123709890961617) (lf 3211615)) (node (lf 99517413531813) (lf 127008023109831) (lf 2056427) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 16644472884) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 123159329751184) (lf 17248936127)) (node (node (lf 14161240211) (lf 15435915366) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125476) (lf 123709890977949) (lf 3326251)) (node (lf 12819062935) (lf 12819325111) (lf 59930162520133) (lf 3539301)) (node (lf 30239321546759) (lf 180325276221448) (lf 1135037413930401964) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 14362001475) (lf 9731907719) (lf 9731907719)) (lf 4228243471) (lf 46734814781461) (lf 3195139)) (node (lf 1237139) (lf 11437260579116744491030) (lf 9298167940976811344028) (lf 3350935)) (node (lf 53328528777233) (lf 581699) (lf 1892455) (lf 3408241)) (node (lf 127005338427527) (lf 7315529805) (lf 1657386792661942320) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 2031779) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 7449862223) (lf 16712007896)) (node (node (lf 1171471) (lf 125358553464916) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 122609976533143) (lf 3178773)) (node (lf 14496825494) (lf 4094124061) (lf 14967038159) (lf 3342667)) (node (lf 1466531) (lf 1026937276964839618) (lf 136904835899561) (lf 3506557))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 6510223437) (lf 208915598770236)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 1794139) (lf 3326247)) (node (lf 103914386186381) (lf 103915996946589) (lf 141302345441489) (lf 3408225)) (node (lf 125906229469349) (lf 1035945575865442498) (lf 62129722662957) (lf 15771762704))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 6107603027) (lf 140754267521246)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 123709890928845) (lf 3391797)) (node (lf 12819030159) (lf 1564855) (lf 1603340847750594596) (lf 3506535)) (node (lf 56628540137479) (lf 1695949) (lf 13503521126143666798638) (lf 10469859356))) (node (node (node (lf 92918464454789) (lf 15301640259) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 1531270608053633044) (lf 3293443)) (node (lf 1499287) (lf 104465887019158) (lf 53332690034775) (lf 3473729)) (node (lf 1319069) (lf 1630403) (lf 1612345298024710182) (lf 3506545)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 1007667) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 14027448463) (lf 8389615675)) (node (node (lf 11745239183) (lf 14227996756) (lf 11745239183) (lf 11745239183)) (lf 7583703057) (lf 999917878962077846) (lf 3211543)) (node (lf 1269787) (lf 4094074925) (lf 53332689952801) (lf 3473749)) (node (lf 29139809902597) (lf 5839118407) (lf 136355080077480) (lf 9663963152))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 7584096337) (lf 1153060609606910172)) (node (node (lf 7674638256168252850312) (lf 16644833376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 14832853203) (lf 3457321)) (node (lf 846764701413228684) (lf 851282596235411612) (lf 9445746397715736690848) (lf 3514795)) (node (lf 125905692565637) (lf 5436399685) (lf 68726792429613) (lf 10469269532))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 14430150867) (lf 137454927200446)) (node (node (lf 46732801122309) (lf 2031851) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173668) (lf 123709890863261) (lf 3522869)) (node (lf 855771900466610318) (lf 4228259873) (lf 130307766132901) (lf 3309933)) (node (lf 100617059377319) (lf 1695939) (lf 16040714415) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 876611) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 120960776315090) (lf 3449251)) (node (lf 14429905047) (lf 4228358203) (lf 15101321435) (lf 3227973)) (node (lf 1843361) (lf 5704884293) (lf 131407277777063) (lf 3424627)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 1666398938913718322) (lf 15033720928))))) (node (node (node (node (node (lf 286739) (lf 876579) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 112711552868493) (lf 1597552) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 52232641372183) (lf 3178761)) (node (lf 14429642887) (lf 16845873339) (lf 15101321423) (lf 3457353)) (node (lf 1335331) (lf 55531042086981) (lf 1071984270166999206) (lf 3219847))) (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 14966972559) (lf 2056379)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318457409680) (lf 15101272279) (lf 3178789)) (node (lf 12550627475) (lf 8389107741) (lf 193520556703776) (lf 3473751)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 1941739) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 123709085556881) (lf 17249034479)) (node (node (lf 12013723795) (lf 15301738596) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 9224371956933029675162) (lf 3244331)) (node (lf 14966595735) (lf 4228309039) (lf 15504023779) (lf 3424613)) (node (lf 1368103) (lf 1477224662940811272) (lf 139104127590573) (lf 10469531676))) (node (node (node (lf 2751537157) (lf 138550679928886) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 14698569875) (lf 141304157634784)) (node (node (lf 47832446984199) (lf 16913465468) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711958) (lf 139103053652125) (lf 3522871)) (node (lf 999903581216882830) (lf 175925887369248) (lf 1044961022799544484) (lf 3309935)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 1657386792662171696) (lf 12214255651)))) (node (node (node (node (lf 1335429) (lf 917539) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 7449747535) (lf 140754200363224)) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 1540282755446259734) (lf 3457297)) (node (lf 14563860617) (lf 9224227824150620029082) (lf 14967070935) (lf 3195211)) (node (lf 811043) (lf 117111747289221) (lf 136904835916005) (lf 3416479))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 6510223439) (lf 208915598884972)) (node (node (lf 79724190736521) (lf 16644751446) (lf 79724190736521) (lf 79724190736521)) (lf 3691421747) (lf 16711885013) (lf 3211559)) (node (lf 33537319477269) (lf 103916399665309) (lf 141302345474265) (lf 3244383)) (node (lf 95119098552453) (lf 118211393151111) (lf 1941613) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 123159329734800) (lf 17248805055)) (node (node (lf 945853788618670227) (lf 15772467302) (lf 945853788618670227) (lf 945853788618670227)) (lf 1387141674136125460) (lf 139103053766869) (lf 3178801)) (node (lf 14966546583) (lf 1564859) (lf 59930162520101) (lf 3359079)) (node (lf 56628540153895) (lf 647245) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 14362894422) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 186922681647172) (lf 3227907)) (node (lf 12282159251) (lf 100617327796375) (lf 9298167940976811278492) (lf 3375425)) (node (lf 6509830173) (lf 680003) (lf 61029808136231) (lf 3441009)) (node (lf 127005875298439) (lf 7315497029) (lf 1657386792527724592) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 14027448519) (lf 140754200363224)) (node (node (lf 1216014783430647814) (lf 126458065109076) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288670225) (lf 999917878962176198) (lf 3227925)) (node (lf 14496743560) (lf 8389107771) (lf 1827031) (lf 3375445)) (node (lf 1859747) (lf 954875284410613892) (lf 136355080093924) (lf 3539325))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 7583965261) (lf 141304224653533)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 6376087635) (lf 3375401)) (node (lf 103914654638221) (lf 139100905971885) (lf 8302034753247350751392) (lf 3440993)) (node (lf 125905424130181) (lf 963883583311200390) (lf 68727060930637) (lf 9664593936))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 5704933395) (lf 140754267521214)) (node (node (lf 29139004465157) (lf 917611) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173668) (lf 139103322218709) (lf 3424565)) (node (lf 14966513807) (lf 1564847) (lf 1603336999258325028) (lf 3539303)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 13503516619794991923246) (lf 15771861020))) (node (node (node (lf 11342520453) (lf 15302418532) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 186922681532436) (lf 3326211)) (node (lf 1761431) (lf 100617260679318) (lf 53332690001999) (lf 3506497)) (node (lf 10805813393) (lf 1728707) (lf 1612349146650951718) (lf 3539313)) (node (lf 1384489) (lf 15906513101) (lf 811091) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 14966972615) (lf 13946297033705294348346)) (node (node (lf 13892722831) (lf 16644735060) (lf 13892722831) (lf 13892722831)) (lf 91882494582086001678942224) (lf 999917328870719638) (lf 3277079)) (node (lf 10537361555) (lf 4094074909) (lf 193520556818512) (lf 3490133)) (node (lf 55528894308389) (lf 6912860231) (lf 893035) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 6510223377) (lf 1153060609606910140)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 16846135515) (lf 3506473)) (node (lf 990879889489084556) (lf 1135011022429913260) (lf 9445746396616225063072) (lf 3539297)) (node (lf 125906229436549) (lf 4765294601) (lf 110016382146554406048989228) (lf 10940022812))) (node (node (node (lf 22541129293831) (lf 12214689846) (lf 22541129293831) (lf 22541129293831)) (lf 8707709976289488437388) (lf 14698586323) (lf 17249050873)) (node (node (lf 10182836931262867980292) (lf 16912449643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12617949348) (lf 139103322218653) (lf 3359031)) (node (lf 999887088542466190) (lf 175926021685296) (lf 128108474179749) (lf 3342701)) (node (lf 96218610196615) (lf 1794255) (lf 1076488969238724782) (lf 11274616867))) (node (node (node (lf 95117487743109) (lf 1925187) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 118761551708356) (lf 3482023)) (node (lf 12282159251) (lf 8254890043) (lf 15101321435) (lf 3342663)) (node (lf 10805813393) (lf 6778626117) (lf 128108608413863) (lf 3539315)) (node (lf 1333091880732508196) (lf 13758931085) (lf 2056419) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122230fc5a50c3d 0x13dc24448e98742 0x13943ed48eb874e 0x23b6188831f0c86) (w 0xb7a477c7830e6d 0xbd2478c1b9066a 0x6cc16f48f38572 0x23de229848a91eb)) (q (w 0x23e612982550279 0x23ee31785f308dd 0x19f433f87910e3a 0xe042ac87470e92) (w 0x1e3c3a248fd8b62 0x125a480c76d11ff 0x1e6439149038a26 0xba2483c701120b))) (q (q (w 0x1d4c37285750bf2 0x1c9c394867f0d02 0x19fe1d081cf091e 0x1e32484c7990dbd) (w 0x243639a890b8f1e 0xa0c053490f8c5e 0x244e30385869223 0x11f248ac6010ca9)) (q (w 0x180423e491788be 0x18f248dc63d1233 0x114c239491d8c42 0x248607b8498923f) (w 0x72491c11f0279 0x1db2492c0ed01e6 0x179431789279216 0xb0415f812a9253)))) (q (q (q (w 0x24b62a185709257 0x24be39187990e2d 0x1c3a498c78f0de1 0x188432049338f0e) (w 0x24de3cc8732926b 0x17f249cc92f08e9 0x183a3bcc6850ef2 0x1e0c36b493b8cbe)) (q (w 0x1d4c3b98726927b 0x25061aa82f8927f 0x17dc2ab494383ca 0x251e1aa82f4928b) (w 0x1cd44a4c78f0e31 0x24de49b87229297 0x1cf439d494d8912 0x14944a8c6f7129f))) (q (q (w 0x1b524aac36312a7 0x1b5416849579262 0x1e0c38d49598cf6 0x11c6229847092b7) (w 0x8e24aec6210c7d 0x6440d681b5118a 0x25860f3805a92bf 0x1e2a4b1c6611269)) (q (w 0x1a7407449658f32 0x1a7648486ee81d3 0x8e24b3c17502b9 0x5d40884969835a) (w 0x25b60ba815e92d7 0x1daa4b7c6df05c9 0x18fa4b8c74f0f32 0x1a0435049738c06))))) (q (q (q (q (w 0x25d648085ee8d43 0xf4c36587310e25 0xaf416c4977844e 0x89c33c86cc92f3) (w 0x25ee22e847c8d9b 0x149a4bec1e305f1 0x17e42ab497f8e6a 0x260e19c86409303)) (q (w 0x44a490c5171241 0x139423e498582ea 0x262615c82d8930f 0x262e292895106c9) (w 0x724c6c78f0da9 0x1b6a445c8151116 0xb444c7c71f0e7a 0xabc4c9c4751323))) (q (q (w 0x265e3b9871c932b 0x155c23a89998e92 0x26764a585269337 0xbe24cfc33905b1) (w 0xd3411c49a183ba 0x26964ab83669347 0x1c7a4d3c99d08ed 0x263c23a49a98e7a)) (q (w 0x26b632f86109357 0x26be0c881930439 0x1d3a4d8c5050939 0x26d63a189b38f32) (w 0x131a4dbc60905ed 0x17ec23a49b98c46 0x1b2e36582269377 0x26f60be850b0a79)))) (q (q (q (w 0x131a4c1c4df1305 0x2492233c467024a 0x26fe07b87f910de 0x270643587f51249) (w 0x64c0ca82f70fd1 0x267e15c899e9387 0x1e424e2c69d06c1 0x1e0c3c8493d927a)) (q (w 0x24f649e8632938f 0xb3a4e4c5b10c69 0x1f405a49cb92ae 0x18d42d888ac939b) (w 0x274602e811a939f 0x17ba291c16d0a45 0x159444a49d38eda 0x2484300865c93ab))) (q (q (w 0x24c43c649d78a2e 0x1ae24ecc3611263 0xb340ff86d50f1e 0xd9a4edc19f0532) (w 0x17324eec7a9053a 0x24f416649df87fa 0x27862fd82ce927b 0x1c124f1c32706cd)) (q (w 0x279e39b89e58f06 0x27ae29289e98796 0x19ba4f6c6210ca9 0x2436389ef8f02) (w 0x159c12b85cc93e3 0x95c11049f38ac6 0x8e24fac5cd04a2 0x1e0c35d49f7866e)))))) (q (q (q (q (q (w 0x27da4fdc76f13f3 0x27bc38849f78662 0x147a4f7c3d30012 0x180c32e490f921e) (w 0x19ec3c6863293fb 0x2806486863293ff 0x25a416d4a038a4e 0x28161c989f292d3)) (q (w 0x1c42503c2af0599 0x17c42aa4a098f02 0x283615c82da9417 0x283e38c878f0e05) (w 0x1a144b74a118786 0x48c26984c692df 0x28562e285649427 0x8e250bc2af05c9))) (q (q (w 0x155a50cc3330676 0x19e433b4a1b833e 0x19e615e80ce8cef 0x8842b3825113bd) (w 0x154a4efc1b50aca 0x1c643a2846f0bee 0x287638187458cf6 0xb641a582530471)) (q (w 0xd2e15c88f305b6 0x147a50fc2bf0c15 0xdec2b14a21929e 0x1cf43944a2388de) (w 0x72513c6e5144b 0x7fa514c8f512f2 0xafc11c4a2b833e 0x28be06d8472945b)))) (q (q (q (w 0x18ca518c90d0a4d 0x25441b04a338f16 0x25342904a358a42 0x28de19082ce929b) (w 0x28e642d85b110c5 0x18ca51dc4530911 0x255c1b049d993b2 0x149a51fc2cf147b)) (q (w 0xc844214a41887a 0x18cc2d785b10ac6 0x28042904a438c5e 0x291e20f83b6948b) (w 0x812524c6270471 0x1a0435f8a4b8532 0x293621e83cb0e12 0x18c2527ca2705d1))) (q (q (w 0x294e1908a518b72 0x1afc52ac73d0e11 0x296610283cb14af 0x11ba52dc38108ed) (w 0x256c3c84a5d8702 0x18cc2f9847294bf 0x1a043c8871f14c3 0x1b5e36b86db0cfa)) (q (w 0x19be338866f0011 0x17ec33e871b08e5 0x1b5c31982cf0f22 0x298e09081608ce3) (w 0x210a532c0370381 0xe0442d4a678702 0x7ac51682f494d3 0x1c141e14a6b8326))))) (q (q (q (q (w 0x29b629387370cfa 0x1e8a537c2b905ad 0x23bc35d4a71887e 0x1b0634186c08d77) (w 0x8e2373c6830dcd 0x10f41e548ef83c2 0x1b7634186dc94e7 0xf0a4f8c9f1044d)) (q (w 0xff41cb4a758e06 0x277c2b285670062 0x279c2934a77836a 0x29ee36b82ce94f3) (w 0x10f41e14a7d8bea 0x1b1e363822694ff 0x2a0617283430cb9 0x1e4431785f50c32))) (q (q (w 0x1c6c342867d0dbe 0x297c239467d8e2e 0x1c6e2f885528d0b 0x8e2388c71107a5) (w 0x18d2197c335065e 0xc1c4b44a839262 0x18ca4b4c5ad0c06 0x1c643c6846f0be6)) (q (w 0x1dcc3b84a858cf6 0x17bc543c7390ee3 0x13cc32e4a898a4e 0x10f453c8a729517) (w 0x10f41c08a6c951b 0x2a461c083c2951f 0x2392549c65f1195 0x48c2634a958cbe)))) (q (q (q (w 0x2a663128511152f 0x269a54dc5c90ac9 0xdc1cb4a9d887a 0x2a8647f8702953f) (w 0x1ae2551c2991455 0x1a0c3bb4aa591fe 0xb62341c6f90bde 0x1dcc3834aa784a6)) (q (w 0x32e06582c49553 0x50a555c1530169 0x4841874aad80fa 0x2ac62e38564955f) (w 0x19a633586690011 0x19ec335c6f106cd 0xcbc16c4ab38e32 0x1ae40ff4ab58572))) (q (q (w 0x2ae6064860a956f 0x123255dc7730d79 0x2afe1578abd949e 0x2902560c3550cb9) (w 0x16b45244ac38e6a 0x148430c8a8a9493 0x1a043c6873b0c66 0xd9c37886f70cf6)) (q (w 0x290e1bd8a429517 0x11ba562c4531299 0x290e38c878d1486 0x2b1e31285110cb9) (w 0x2ad60c981eb1569 0x288a564c37b08dd 0x18cc45285af0be6 0x1e3438c89cf0c6a))))))) (q (q (q (q (q (q (w 0x288e3108656939f 0xba2565c375076d 0x159a566c48d0bf6 0x17ec2464acf8726) (w 0x1b7c3918acc95a3 0x2b4e4fe82d8959b 0x1bdc340873b1481 0x7841978a288d03)) (q (w 0xc843184ad58326 0x2b660cf820295af 0x5024e2c9c5142d 0x17d43194adb823e) (w 0x1b543c68add859e 0xc844e2467b8cf6 0x123c49b85248dab 0x2b7e1c98482938b))) (q (q (w 0x2b8623082c10c15 0x1972571c11f019d 0x292411c8ae5869e 0x1e5436d8adc95cf) (w 0x2ba6257861495bb 0x25442934aeb8afe 0x213a577c36515db 0x5ec05e4af18cbe)) (q (w 0x2bd60bf80bc95e7 0x17403483410f76 0x9c413c8a4d15a6 0x7c441a82290466) (w 0x2a3a57bc193038e 0x29dc3ee88cb02de 0xdd41cd8af715aa 0x160c2c0857f00b2)))) (q (q (q (w 0x11a256aca951142 0xc1c479860b01de 0xb6412982390606 0x2b5415c81eb141a) (w 0x105c2118af10cbe 0xedc1f083df083e 0xdd40c986150952 0x2bac2c0857f00b2)) (q (w 0x271256ac57f0c22 0x1d2c2ac4aeb887a 0x12a430a4af18e7a 0x2a5257cc57f15ef) (w 0x1c0c1e18afb887a 0x2bfe0318a4c95fb 0x1cf435f8aa31529 0x2c061c083c30e12))) (q (q (w 0x2c0e3c7871908dd 0x44257ec45315fa 0xdec4f94b0581ea 0x71c58088cb15fa) (w 0x15fc56a85810736 0x2bf60f288351162 0xd4580c073016d 0xf5457d8afc960f)) (q (w 0x2be402c8375076e 0x2bf6234860a95f7 0x2bea584c0691499 0x197c4504afb8cbe) (w 0x2bee2bf861115f6 0x2bec1f08af7076d 0x15fc02c837515d2 0x2c2e3cc86b695f7))))) (q (q (q (q (w 0x15fc4d646df8dbe 0x2c3e0918140961b 0x1852588c11f02b9 0x192457e4b138afe) (w 0x59409080cb023e 0x108c55e80e312da 0xedc22983df083e 0x71c58984af1142)) (q (w 0x1641ba839b0326 0x219c2c082af058e 0x2be44588ad515f6 0x28ba57dc175161a) (w 0x228257ec453133a 0x1f7421e8afd15d2 0x1f740b78a951162 0x15fc56a8b0d15f6))) (q (q (w 0x15fc308857f15ee 0x2bee0b4811a95ab 0x29ea586c1750229 0x45253dc32b01b6) (w 0x1741e54b1382d2 0x28f651e82cc962b 0x18ba58bc6d705a5 0x12a41db4b198b62)) (q (w 0xc2c3054b1b883e 0x1254523430d861a 0x1cec293449586ea 0xd9c37b873d087e) (w 0x24dc28f4b1d852e 0x1c7c39e8adc963f 0x442590ca2f01b6 0x2c960718b2380ba)))) (q (q (q (w 0x13ec1e989330e59 0x24ce03e8b0089f7 0x108c45289f3072e 0xedc54883d5082e) (w 0x5c43e687ab087a 0x1cd4520816902de 0xc844e7878f0e06 0xdd41cd88ab115a)) (q (w 0x273e235862b00b2 0x934593c305067d 0x2ca605d8143027e 0x292408882c31571) (w 0x64c13880b10472 0x7c41a6865c8163 0xd360c982330c4e 0x1e41a6833f15b5))) (q (q (w 0x2ca404180b1017a 0x18ac0c98933003a 0x29343e040b1858e 0x2b9a55cc05d00f2) (w 0x2f405b8271049e 0x71c0588ab99572 0x2c60b781690326 0x7256dc62715c9)) (q (w 0x44408f8ae580ee 0x2af4071815f15cf 0xd540f887a5055e 0x1641cd81c704f2) (w 0x1e92594c19306ea 0x59407180f5157e 0x13a4058879b1652 0xf7c20f84170846)))))) (q (q (q (q (q (w 0x71c1db83e107aa 0x146c02c83750736 0x273c229846b0c56 0x2c60b8816f02d2) (w 0x57a55fc27b014d 0x24cc00e8925023e 0x249620f84170846 0x15fc2c085830161)) (q (w 0xdd449240b195aa 0x1edc594c3b7124b 0x5bc0b880b10fb2 0x1641ba819302d2) (w 0xc842298b208163 0x2cae49287d89643 0x2ae402c81931249 0x108c0bd8b211656))) (q (q (w 0xedc1f0841f082e 0xdd41cd8193038e 0x16044e7858300b2 0xd8a55ccad50afe) (w 0x158c1a187af053a 0x16bc30c837b0cba 0x1c6431a863308de 0x1cf43c786f70f2a)) (q (w 0x2a3c293873b0e6a 0x1bdc1b34b2b887a 0x2cb6293873b0e7a 0x16042bf839b1655) (w 0x2cae56a83210b06 0xdec1c08563118d 0x1c6431a846f0b5e 0x1cd439e878f0f2a)))) (q (q (q (w 0x1edc21f85270e76 0xdd41db841f1656 0xc842c0857f00b2 0xa5c1b34b2b95aa) (w 0x2c455c8b2a965f 0x160456a89cf08a6 0x289c24640b18afe 0x108c1db49cf85da)) (q (w 0x1ea2513c05906ea 0x5bc0b887cb124a 0xa745454ab982d2 0x2772545c17b0f52) (w 0x4ac3cc89250dde 0x58c07180ed159a 0x1b541a18a8b02ca 0x22741db83df1572))) (q (q (w 0xe6c0c981c715d2 0x2b6c190805906ea 0x2c42c1857f144e 0x27f44a3492595aa) (w 0x2ba442a80f506aa 0x2c449285830afe 0x24945748890924b 0x1e4a058c0b10afe)) (q (w 0x17d435e86310ee6 0x16c419089db1546 0xdd452380b08d7b 0x2c62bf8af700b2) (w 0x29343d1805d15e5 0xe6c1db84171612 0x1864521492586ea 0x1cd4279878f0cba))))) (q (q (q (q (w 0x110c0b88527158a 0x249440d49dd88a6 0x71c138827b03c2 0x2c457c884b00b2) (w 0x1f0c59487a2924b 0x64c0b4816f02e2 0x2ca2521c05906ea 0x291e02c83750326)) (q (w 0x5940b180ed0255 0xf7c20f842315b6 0x1641ba8a47076e 0x27743d14a4782f6) (w 0xe6c574883d148e 0x5d457349dd907e 0x38c3e18a4792da 0x1c8c1b1848d064e))) (q (q (w 0x1ccc39e87990dee 0xa7422185270e76 0x88412a80b49517 0x1e8c0bd82a300f2) (w 0x8e40f88a271516 0x277456d834306aa 0x24945218ac509e6 0xdd41cd81931096)) (q (w 0x21242c1858100b2 0x2ba441e845315aa 0x2c457c883f0afe 0x249612983408163) (w 0x7945068989069a 0x27762c18059156a 0xb6c11082bd15c9 0x1ea402e8af4944f)))) (q (q (q (w 0x208c44e8b09149a 0x8cc13881e10682 0x2252521c1c70452 0x1cf453b87951392) (w 0x149c4ee873b03e2 0xc4420f8581087a 0x290c19787cb02de 0x2b5431584170846)) (q (w 0xdd41db83e10736 0x64c058805915f2 0x2ba444e857f15d2 0x9e4569473b8afe) (w 0x28a416c82b903e2 0x23f445249c98326 0x38c4b54a29915a 0x1c945148453091a))) (q (q (w 0x1864319878d0f1e 0x11a4305802f037e 0xb6c0cc8ae9003a 0xe5c4f981c48f1b) (w 0x27f416d878d001a 0x8cc13c81e10682 0x2ba42c0839b0452 0x272439d831107be)) (q (w 0xedc1f083d5083e 0x18ac058819315f2 0xdd402c857f0b06 0x324234473b95aa) (w 0xc0c3058a6b0193 0x28341298239060e 0x16041ba81930572 0x94c1268a26860f)))))))) (q (q (q (q (q (q (q (w 0x25a432e83030472 0x272439d830703e2 0xedc1f083df083e 0x64c57c8ae90162) (w 0x160c2bf805906ea 0xc1e2bf86108163 0x183a39dc0f505e9 0x2a7c2b2478d895e)) (q (w 0xd9434e82ea92d3 0x289e28586549393 0x1592514c3fd0ac9 0x290e2e689f314ca) (w 0xf22532c4b10c29 0x11ba545c20514ae 0x2a7e1c0863514be 0xdd430a8b1b13b9))) (q (q (w 0x22e432f857f00b2 0x277605883070cc6 0x1a42f789fb0409 0x94405c87ad0882) (w 0x8e401b85650b5e 0xd341cb8031006a 0x107c20b842313e6 0x185425483b707aa)) (q (w 0x277442086bd1166 0x64c0e381eb15d2 0x16042bf805906ea 0x197c45f88b90b06) (w 0x2c445d829903ee 0x25a21a6c3070cc6 0xedc1ea89f30b9a 0x25a61ba84a9095e)))) (q (q (q (w 0x290c1ea89d7076d 0x210435e88b312d2 0x1641ba8193038e 0x22ec0fb88bf1172) (w 0x1e5c36081fe8d7b 0x186416d86310332 0x2b4c32e83110c06 0xedc459841f0b62)) (q (w 0x1af430a84a912d2 0xd340f8822904f2 0x1641ba8193038e 0x22e42c185810afe) (w 0xa640fb865f117e 0xc1c33180b11176 0x1af622e847e869b 0x38c5238a7b0f9d))) (q (q (w 0x64c0e382af157a 0x19f4237496988a6 0x29dc45985b10702 0x224c22989691082) (w 0x15fc1cd81c715d2 0x22e445d85830b02 0x79442c865f117e 0x108c20f834d104e)) (q (w 0xc1c33188a3076e 0x2bdc02c83750162 0x1e643a143078afe 0xede2fc8554869b) (w 0x16ac44180c90c15 0x15c2064c5ad07ca 0xb5a2c0c48d0bee 0x94431f86030496))))) (q (q (q (q (w 0x25a604e80bc8cfb 0x16224ebc4ab0c25 0x50a4eec58f0a8e 0x176c11c4a438106) (w 0x29de50783cc948f 0x125a4e3c9c70e8d 0x119424d4ab58a02 0x24bc23941038206)) (q (w 0x1cf43aa4ab991ee 0x2b362858658958b 0x1d3a569c37b0ad1 0x1a14319496592ca) (w 0x2b5649f848c8d0b 0x2b143844ae58aee 0x1e3c3a847098aea 0x15c02c82f6958b))) (q (q (w 0x2bce55083c895cf 0x15d257ac2550285 0x241c1e44af98bee 0x2c263c1876e920f) (w 0x26dc17a827903e5 0x13408c4b1b8c12 0x247c497848c9653 0xb6a595c4530742)) (q (w 0x1552598c11b005e 0x1d542ba4b33936a 0x273c39485f90e7a 0x1e0c3a34729891a) (w 0x26664cc85528e8f 0x12224e7c5af0c7d 0x1dcc3a94b358e4e 0x1c6656287188ea7)))) (q (q (q (w 0x270a562c5050a79 0x2c2c3a74b3781fa 0x2c2e2d886308e9f 0x173c59cc39b0b19) (w 0x1c7a59ec1c71677 0x1dcc3a4471f95e2 0x2bc62c786148e93 0xb6c16c83031249)) (q (w 0x1c165848704924b 0x1a422083cd0bde 0x180c4e785589613 0x2cfe16f82d90332) (w 0x12325a0c1eb05e5 0xdec2ab4b4395f2 0x2d1e01782de968b 0x23225a4c1210281))) (q (q (w 0x1540f84b4b8376 0x229a178c27905e2 0x22b25a6c89708a6 0xd343914b4f8742) (w 0xe841c0848d0aae 0x13c2c4434d8a86 0x18bc49385ee8e47 0x16342ff865696a3)) (q (w 0x2d5630382d696a7 0xb6a5abc4410799 0xfdc29f4b598c0e 0x19de33b800896b7) (w 0x1c1e383899708dd 0xbda4cbc0690799 0xe843944b5d83de 0x2d8604e816496bf)))))) (q (q (q (q (q (w 0xd024d1c3531345 0x6fc16d4b638466 0x195c13e82f296cb 0xbda5b3c62106a6) (w 0x2da615c88f304f2 0xb6a5b5c5430ae5 0x140c24c4aa7954e 0xa6414b87b696db)) (q (w 0x2dc6299811a96df 0x59237cc6fb0df1 0x2dce1a882f904f6 0x23ca5bac4410bdd) (w 0xcc0a148f39346 0xe842a1857496ef 0x92e12582a496f3 0x27da1a5cb690695))) (q (q (w 0x23925bdc2b916ce 0x2d25bec7bb0536 0x2cda5bfc04d00a2 0x135c23e4b3785c2) (w 0x2e0e2c688d29703 0x11fa55cc4531571 0x2e1e08d8b858062 0x2e262d88a8306c5)) (q (w 0x11ba5c5c0f50229 0x282437e471f8e3e 0x1be41b24a0987a6 0x2e3e07a8946971b) (w 0xd3c32c4b918572 0x232a5c9ca490472 0x10a44884b958702 0x2afe0288abe9223)))) (q (q (q (w 0xb12178c19305e1 0x16a42ef42c5832a 0xed61ba83b48bbf 0x15221dcc3750771) (w 0xdcc1ca454986f2 0x11a61bb8468872b 0xe621cbc373072d 0x64c0f8439986e6)) (q (w 0x7d60c981f483e3 0xeea0f9c19303e5 0x169c2e543bb86ea 0x17362d385cc8b97) (w 0x7020e2c1910389 0x6440e141c18322 0x32e18580ca8387 0x170a185c4a30d79))) (q (q (w 0x167c2e045c38b3e 0x16fe2cf85be8b83 0x76a0ebc18b03ad 0x62c0ec41db8316) (w 0xe2e1b5838a83b3 0x69a1d5c36d0755 0x16842ea41a78312 0x175e2d085d68bab)) (q (w 0x6a22a2c5a30a89 0x6240d541a98312 0x24ce0bf89328357 0x27d233ec3370cf9) (w 0xa6c58449f58b4e 0x19d633a80089613 0x22336c66d0011 0x1a4c06240098ce6))))) (q (q (q (q (w 0x19ce3618226818b 0x89a349c6c5044d 0x1c341e942278d92 0x1b1638783d28d87) (w 0xf4a364c71307a5 0x1d042a243d38e2a 0x1c363bd85fc8a8b 0x17f2387c77d0bf9)) (q (w 0x1e2430f45fd8efe 0x3163cc80c48c3f 0x1a3a386c78f0e19 0x1e0c387468f8ee6) (w 0x1a4639e86908e1f 0x19ca351c6fb0d45 0x1e1436146738f0a 0x19b63c3866c8d87))) (q (q (w 0x1b12349c7870d25 0x1e0434546c58f0e 0x1a5e3c086968d17 0x1ac2354c7810d51) (w 0x1e0437e46b18f02 0x263b280088df7 0x1a32113c765044d 0x1cc434c468d8e62)) (q (w 0x19d639886748d33 0x1ab2364c7310d91 0x1bb435a46ad8dda 0x1a6e376869a8d6b) (w 0x72376c8830039 0xddc00e43dd87ba 0xdce1b9801c86ef 0x7237ec7ed0039)))) (q (q (q (w 0xda400e47139102 0xdd61ba801c86d3 0x721bcc3790039 0xf8c00e43d787ae) (w 0x1c56410801c87c7 0x72398c8770039 0x223c00e473d90d6 0x1d96443801c8e83)) (q (w 0x723b9c86f0039 0x21ec00e477b90a6 0x1dfe439801c8efb 0x723c0c83b0039) (w 0x1f2400e47838f4e 0x6e00d83e6803b 0xf9a3c2c7f107cd 0x5c1f340118022))) (q (q (w 0xf9e4068784802f 0x1522376c80d0dd9 0x6540654549832e 0x61e0c386fc8197) (w 0xda237ec80b0e25 0x65c1bc43698fde 0x15160c7854486f3 0x1cc2389c7e10e29)) (q (w 0x1fd439e47159002 0x1cf640c87408e63 0x1dca3a0c8110ec9 0x1fa43bd47658ff2) (w 0x1dee402877c8ee7 0x1e023bec7fd0efd 0x1e7c3c1477f8fca 0x763df801c8f03))))))) (q (q (q (q (q (q (w 0x277a3c1ca6b05f1 0x16bc2b447858b2a 0x11fc30286350f0f 0x1e3e0cf85588f13) (w 0x1e660cf89810599 0x1e7e15982b113e1 0x1e9e16a82cf033a 0xb6c553802f0389)) (q (w 0x263447f87988f93 0x5c00d888a8f33 0xdca3f6c8dd0022 0x222a3f8c0f901de) (w 0xb32406c0f901de 0x1e4436e8747076e 0x67c2d886310f2e 0x20860f28588876f))) (q (q (w 0x190241dc6e705cd 0x1804429c5cb04b6 0x246c23e848307fa 0xb62437c4d710d7) (w 0x180c3138aa70682 0x6d415e82da90e7 0x21ee4d182f490ef 0x220614e85b116e9)) (q (w 0x19ba441c3a11089 0x122c247845b0746 0x223e0d982da910f 0xc9c3e149818572) (w 0x214c31e49df8642 0x29ae230837290a7 0x18d25bac48308fa 0x16c45cbc76d1216)))) (q (q (q (w 0x3bc3894b999102 0x1d242aa4b9b81f2 0xedc16685f10db2 0xb325cec5b1033e) (w 0x17d45ce49a5934a 0x9fc05a43b7876e 0x10f42f74b9d84e6 0x16c41b386f50ee2)) (q (w 0x17c43174b9f8532 0x2e8647f890b0aaa 0x27be22b845513dd 0xf325d1c43d0799) (w 0x6642ab4ba594f2 0x23fc23785f705be 0x26ec1674ba79292 0x19c24ddc98d1292))) (q (q (w 0x7444f8467194fa 0x188432c41cb8396 0x2ea62e785e694fb 0xf4a5d5c2bb05b1) (w 0x17925d6c4330872 0x73c5b54baf8b66 0x2ec615d8aae96d7 0x2ece2e784f30ca9)) (q (w 0x179a5dac29906cd 0x7fa5dbc59f0b42 0x284a5dcc18b0312 0x284e311850f08c6) (w 0xaf42328101019d 0x1d742e14bbb823e 0xadc1734bbd8d92 0x15362a6870c977f))))) (q (q (q (q (w 0xb9a5e0c50d0fd9 0x145c32e4bc38bf6 0x2f1e4a78526978b 0x24a5e4c09902c9) (w 0x73c2ba4bcb87fe 0x2f3e2008640979b 0x2f02382c7050799 0x15442f74bc18a2a)) (q (w 0x1be41b34bd1840e 0x2f560e682e897a7 0x1ffa5ebc4390a4d 0x2f660c4818f0aaa) (w 0x22345edc5b10aa5 0x2f761b5837110ea 0xe625efc5b11741 0x50c24083ff006a))) (q (q (w 0x2f8e2d2862e97c3 0xc6c5f2c61d0c65 0x404083888a8637 0xdbc1b5846e97cf) (w 0x1b0c3ac85c097d3 0x19cc3674beb8b3e 0x2fb61aa8a7c8d9f 0x64c2d4827d13ed)) (q (w 0x2fc62fc857497df 0x2f8a5f9c26505c9 0x6241014be38b3e 0x8fc31a4bf58316) (w 0x2fe618b8be497ef 0x11602180450ae9 0x154a368c66f0da1 0x1c6c3184bfb8a86)))) (q (q (q (w 0x2ffe01b837297fb 0x4400d80170e29 0x2fde1218bf69803 0x2ffa601c6670cb1) (w 0xfb43a24bff8322 0x186432e43eb87d6 0x167c2d18552980b 0x11fc1fd84ee980f)) (q (w 0x1b243ae85be9813 0xa2414786ca8ebb 0x4400b87649817 0xf32606c8ab0036) (w 0xd224f3c52513ce 0x17fc32e46eb8dd6 0x27a64f48526981f 0x1fb2608c45508dd))) (q (q (w 0x154a609c4e709a6 0xfec1cc4c15938e 0x3460bc47d08fe 0x306e4a2846e9833) (w 0x11fc1fd80110731 0x1b9c3ab4c1d88fa 0x276619389d8983f 0x63c5fa8aa50aad)) (q (w 0x128423e4aa58312 0x23fc6034bf588ba 0x308e32f895c9843 0x309661185af0e89) (w 0x1972613c5b10bdd 0x51405b4c298842 0x10fc4f34c2b82aa 0x16a42d68654985b)))))) (q (q (q (q (q (w 0x30c630182da985f 0x30ce24f86050b11 0x2a1261ac6190cad 0x1d1261bcba70622) (w 0x23fc2a94c398b62 0x1bbc48482e69877 0x2a0e5418366987b 0x2a0a61fc3250b72)) (q (w 0x7c2541c5b1064e 0x31062c4858504fa 0x8122a4c5ab0a91 0x252c2394c438d76) (w 0xa042ef4c458a42 0x312653e89ed188f 0x273a5e7cbcf1845 0x11941bb49cf8622))) (q (q (w 0x313604281429897 0x2622627c3570cad 0x26405a4c5196f6 0x314632f8c5098a7) (w 0x31561bf85bb0aa5 0x2f1262bcbe910d1 0xff41cc4bc58686 0xdb41b583c298b3)) (q (w 0x1d2c4d4846e98b7 0x1b3e367829e98bb 0x317e1a381d305c9 0x1752630c1d505d1) (w 0x7741794c638ec2 0x319e286849698cb 0x161a634c247034d 0x31ae2c28307860e)))) (q (q (q (w 0x31b62bd84210771 0x184a24ac0570929 0xf642764c6f8952 0x10fc29244ed89e2) (w 0x57c13f80a689e3 0x177c32b4c7182c2 0x31d6332861298e7 0x184a63bc90b1615)) (q (w 0x3cc3894c798cc6 0x11a43054c7b81da 0x31d62588c7498fb 0x214a63fc4d70905) (w 0x1c14440455b8ab6 0x105c56547058882 0x320e02783b89903 0x31e2391c04d0e45))) (q (q (w 0x13408b4c858962 0x17cc2454c8785ee 0x16c460a86349913 0x24dc2454c158642) (w 0x2532646c5211917 0x3f424c4c8f8742 0x324e2f98a449923 0x2e6a64ac0730235)) (q (w 0x26dc24d4b9b80e6 0x110c2f74c9781fa 0xa742218a889933 0x126420f83b89937) (w 0x46264ec4650936 0x327e036817b01e6 0x32862e8839f0ae1 0x17b4651ca870a4d))))) (q (q (q (q (w 0x329e0398116994b 0x32a601b855f0389 0x46a4e3c9c70c69 0x15c2655c1150096) (w 0x32b61d088e91766 0x452657c49516a5 0x2d642b34cb181ee 0x28c651886349967)) (q (w 0x32d616d8aa70389 0x15da65bc5c70c85 0x2be44744cb992e2 0x1c7e1c0871e95f3) (w 0x161a65dc16f15f9 0x297265ec5850162 0x33064748cbf925e 0x330e31985f10ae9))) (q (q (w 0x1c94393890b0ea6 0x33161d0845311d2 0x158a663c0730221 0x2d2664c58f0a8e) (w 0x332e0f8809d04e2 0x2772666c45d0935 0x1540f94ccf83de 0x163c2a38cbc99a3)) (q (w 0x33562c7861099a7 0x2f6a66bc24717d5 0xe044cd4bdb8a86 0x26cc2c04cd98a86) (w 0x266423a4581920a 0x3376482848c99b7 0x4fa66fc5430aa9 0x32320a7c147029e)))) (q (q (q (w 0x18d2670c4f508b2 0x24362db8a41121a 0x2fde1928bf706cd 0xb9225bc4b708e5) (w 0x182a671c18b031a 0xabc1674ce58a8e 0x33a619083b699cf 0x46a675c25b0681)) (q (w 0xaf45ff4ced80ee 0x1204677c2df05b2 0xf0c21e888499e3 0x33ce554836b06da) (w 0x334a67ac17d0a71 0x5bc2904cf78b9e 0x33ee4c782ce99f3 0x33f632d828302c9))) (q (q (w 0x29fa67fc4ad08f9 0x2954680c36b06da 0x341605281649a07 0x2482683c1b505bd) (w 0x28ca684c45d0946 0x10b41e14a338ef2 0x141c32d4d0b8a76 0x343e20e81649a1b)) (q (w 0x702688c0db059d 0x17642c64d1384ae 0xdc41b68bcc9a2b 0x34162848d049a2f) (w 0x190a68cc50b0cb5 0x20ec3954d1b89ca 0x34760ba811a9077 0x199431083571599))))))))) (q (q (q (q (q (q (q (q (w 0x348636e874c9a3f 0x348e24c841f0935 0x50a692c4a10931 0x1e40884d2782d2) (w 0x197c53e4d2982f6 0x11f41fd847e9a57 0x3026604847c9a5b 0x155a697c0310235)) (q (w 0x3492698c6d90e92 0x30f41b04d258a26 0x15c269ac3211a67 0xa5c1b24d378b9e) (w 0x34ee2c7860e9a73 0x183a69ec4d50905 0x15c24c4d3f8cc6 0xebc24e4d41892e))) (q (q (w 0x197c3094d43820e 0x35026a3c4a91a8b 0x159a6a4c45d0942 0x14e250aca15072e) (w 0x10f44e94d4b8302 0x154c40f88ff0532 0x16c41b8836b0b26 0x1c9447f8bdc93a7)) (q (w 0xdb46798b349a9b 0x12c44384b3586de 0x353e2ff8c6a99e7 0x33ce4388cf318f1) (w 0x311e32a8c470cb1 0x340e68b8d030ea9 0x11f26a8c3af093d 0x1c326a9c4c50982)))) (q (q (q (w 0x118423e470d855e 0x355e12e85cc9aab 0x44a6acc5470acd 0x11d26adc0e300ba) (w 0x18942634cfb99f6 0x106c32d4d5d89fa 0x180431e4d5f8832 0x11ee1f983f708f6)) (q (w 0x14da528c32514a1 0x21e26b0c4dd02f2 0x31e44444d639a2e 0xa7422085ec9acb) (w 0x35a612d85cc9acf 0x18526a0c4631a81 0x295462d4d6b8b26 0x1bca6b7c7551adb))) (q (q (w 0x12c46b24d7193ca 0x34044384d659112 0x30926b9caa91aca 0x27b42ed886913ee) (w 0x23fc2798bdd095e 0x316c4368703166a 0x21d42cc86130952 0x10f41b5887f0fde)) (q (w 0x2cd60fb8d6510e2 0x163c43c8d6f1a2d 0x21c421e8851166a 0x340c4384b359aca) (w 0x1d2a681c8511aca 0x163c43a8a1b1ada 0x2cd441c8d0310f2 0x21c421e837106d6))))) (q (q (q (q (w 0x145c4f64b359aca 0x26cc5ee85710b9e 0x316c381870111fe 0x21c421e837106da) (w 0x164c43c85951aca 0x32b2681cb35103e 0x23fc4d98bdd0c42 0x21b462d87030e02)) (q (w 0x164c2ca88791a06 0x1c9c21e8b35103e 0x21c41b8836f1ae6 0x17b259ac6111aca) (w 0xc8431a4cad8532 0x345e19082cc9a07 0xdac1b68a1117d1 0x35b66b28871087a))) (q (q (w 0x16542c78d63103d 0x1c0447f89b317ba 0x21a26b1cc5b0e06 0x10f46b18d6d15d2) (w 0x2cd432f8d6510e2 0x164c57b485190a2 0x21464288884966b 0x1b3e43e87eb0d9d)) (q (w 0xd8243ec1990ad5 0x3dc0894d6382de 0x35b61dc84969acb 0x25ea6b7c0e305d1) (w 0x2144444497b8946 0x35ce231849890a3 0x18142b38d130ac5 0x35d60f2821c9a27)))) (q (q (q (w 0x321a6bbc6151111 0x3d458d4c8781f2 0x1fbc23f8609190e 0xa645e94d7990a2) (w 0x340463c88709af7 0x4526bec71d1552 0x35f45f44d7f8302 0x2bc44428d7910d2)) (q (w 0x2fa64448d770b2a 0x21426bbc34306bd 0x268c3c14d7981ea 0x21fe428887f0fde) (w 0x332443f82570acd 0x151c6bc88890b1e 0x173c3108ac090ff 0x25040e385749afb))) (q (q (w 0x221468087011366 0x21e444484b110e2 0xdb45f48d7910fe 0x297243fc85106e2) (w 0x35e63818be99292 0x360643a836f1a02 0x21446c1c35505e5 0xae460a88389b0b)) (q (w 0x26cc2ba81c71b0a 0x2f744e9874310f2 0xdac1b68d45111a 0x2ba4428887506e2) (w 0x21fc6c08869095e 0x12bc30948799112 0x21e643c888490ff 0xee24e9c94918ad)))))) (q (q (q (q (q (w 0x274c3814bdd80b2 0x184a4e9c8851a02 0x12a435e4c578c9e 0x21e643c8cf29a03) (w 0x24726c0c297040d 0x222248ec4d70cc2 0x79417b487990f2 0x361e0be81149b0b)) (q (w 0x2e326c4c031022d 0x5a42934b8d8686 0x2aa439c81151b17 0x3214438843d18b6) (w 0x316e4428889095e 0x12326c6c4af1a89 0xdb4442865f1a9a 0x3f443680e306de))) (q (q (w 0x1fbc62d87f10726 0x2224428887f10f2 0x46243cccf313a6 0x21e444449d382d2) (w 0x316e0c0811090f3 0x702679c6b103b5 0x4940674d4d84aa 0x363e1908360824b)) (q (w 0x5c008801b0e61 0xd3c5d84d919136 0x12641d98c4a9763 0x2644b04c4b893a) (w 0xd1406189f092c3 0x364e1728c5f05d2 0x36560da82bb05ad 0x2de41d081fb0791)))) (q (q (q (w 0x3666255860e9b2f 0x75a6cdc0370381 0x36762b8857504d6 0x19da6cfc5471041) (w 0x4aa6d0c0d501ba 0xc0c11c43098612 0x190431e825b1b47 0xcc01682189b4b)) (q (w 0x1e7e3cf82ce9b4f 0x2612633c46318cd 0xc240af498581e6 0x36a625981148613) (w 0x12721dec3bd0a3d 0x15a26d5c0fd094e 0x16446cf4dad8b92 0x39c5ea81a89b3f))) (q (q (w 0x1b2c36386750d52 0x36c612386349b5f 0x36ce14184290bbd 0x26341948db10599) (w 0x8cc19f4db19216 0x1d3c5dc4db58452 0x203c1d082990aea 0x63c0c5858f1006)) (q (w 0x36de0bd81108e9f 0x1e7437382e901c6 0x155c02e80690e9a 0x1d3c3ff8381154a) (w 0x63c0c4818d0316 0x12bc3fb87f30c22 0xe042ab4aa58952 0x1a5468b80de9b73))))) (q (q (q (q (w 0xdf427b816f0d86 0x11bc28f85270c36 0x203c21e85fd08e6 0x25244a7865f102e) (w 0x1b8437286e7131a 0x6240038003031a 0x114c40387eb031e 0x6240c68d168007)) (q (w 0x17f62548cb0800f 0x1f7a361c1fd0fbd 0xa7414c879d00f2 0x16544fc86c28fd7) (w 0x2a0c1b387ff0de6 0x1b0e0c4818b064e 0x205c36181750f79 0x18540b487eb00ba))) (q (q (w 0x1e43ce46c3822a 0x7f429387df02e2 0x1b6436d8abb129e 0x201e02e81890316) (w 0x1c403b8877030d 0x200c67b85ec9507 0x293436083a10eee 0x1f8c54187df03fa)) (q (w 0x23f43ff8807000e 0x12bc3fb87f3087a 0x1743f586c30952 0x205c40781890316) (w 0x2ee43ef46c38cbe 0x1c18887e31a0e 0x1be436086dd06ce 0x149c47e873f0ffe)))) (q (q (q (w 0x4443f98169087a 0x201e08b8189095e 0x23f43f181b50ffd 0x8843f987bd01b6) (w 0x44430684af02fe 0xa643ce87df022e 0x1b0c4038287053a 0x62432f880f102e)) (q (w 0x1fec2588d868d87 0x2aec0fe46c38d86 0xba403b86e30fbe 0x3d407687e7030e) (w 0x38c0c4818d0316 0x203a0c3c04b00ba 0x1fca0c3c1870fd6 0x278a001c4af0006))) (q (q (w 0x5d43ce87bd053a 0xc08d816902f6 0x1bbc32f880f102e 0x6340c582e91212) (w 0x12c40be811a8007 0x1f9c3fb80030ff6 0x61c07180f501ee 0x114c1a640038d86)) (q (w 0x2de449f848e830f 0xa645dc41fd8742 0x2912361c6c1069b 0x7f440147bd864e) (w 0x15d20fec18b0b26 0xe842ba47eb95aa 0x11fa403c18f0316 0x6246dc49e3895e))))))) (q (q (q (q (q (q (w 0x2b563ff8a83831e 0x120267bc9b3100d 0x13cc2454b45968a 0x36ee26b897a9a2f) (w 0x204a6dec60905b5 0x12c44094dbf98f2 0xd0c1764dbf9b7e 0x2de43ab8d2b0dce)) (q (w 0x164c0fe880309e6 0x7f60c6818b0c22 0x174176c4af022d 0x295454883cb0fe6) (w 0xe8421e80e30eaa 0x200c40781fd16f2 0x62c2ca85930ffe 0x31bc3fb8dbf0ff6))) (q (q (w 0x7f63088b910fce 0x7f43ef8aa50c25 0x1fda0fecb910fce 0x7f44094aa598de) (w 0x36fe1a6880e83fb 0x7f60fe865f1025 0x17b26e0c34d0fbd 0x10f414c8bb913f6)) (q (w 0x370e21e85ec93f7 0x1ffa6e2c9fb101d 0x1fcc407859511fa 0x6242548d090c2a) (w 0x7f440b8dc50fbe 0x371e1fe83969b8b 0x372632e8601093d 0xd6431885171809)))) (q (q (q (w 0x1e4c67185ef0686 0x23fc3a486e70eda 0x10f42d885550e9a 0x63c0c485950ffe) (w 0x7f440b8b910fce 0x301657b8dc50b9e 0x197430686010931 0xd0c07185170cb6)) (q (w 0x1adc4848ce305d2 0x30143ef82991772 0x62c6e285cf15ee 0x203c5c887e7031a) (w 0x30162528c788fcf 0x1f9e60287e70ff5 0x16c42aa86c30e99 0x7f440b818f0312))) (q (q (w 0x1d3c3ff880f0d87 0x201a671c7e70fee 0x1ffc40185b11666 0x1f7c2ca8593101e) (w 0x205c0c7818919c6 0x63e3f387f703fa 0x23f4599cae90fe5 0x7f440b8189031e)) (q (w 0x11bc1bd8cb299c7 0x1e7403c87849967 0x149c40181710a8e 0x26cc39a843d100e) (w 0x114c65987171292 0x63c3f387f71012 0x6d464287fb03fa 0x63c5998ce30ffe))))) (q (q (q (q (w 0x63c4fd87de831f 0x1ada0fecc850ff6 0x63c3ef834d19ee 0x1ffa1a6c7e70fee) (w 0xd344018cd30d86 0x63c3ef81fd0b9e 0x204c4078c850ff6 0x7f621f8526831f)) (q (w 0x15942b383fd13e9 0x1b0e2108aca869b 0x2634003479d8b0e 0x17923f3c18f0fc6) (w 0x16c440747fb8b9e 0x20262ca87ff17b2 0x1e0c780070fc5 0x164c3ef8aa30ffd))) (q (q (w 0x2ba440388030b1e 0x1ae40c787e30316 0x1fcc40987e70ea2 0x26d4541418b901e) (w 0x2a0e3a787de93f7 0x1f8c0c4818d162d 0x33dc4014b17831e 0x2a0c40485930e86)) (q (w 0x203a541c8130c22 0x62454187ff11fa 0xc58b4a838316 0x204c0c787e30642) (w 0x172a0c5ca830316 0x201a541c40504ba 0x165440187ff13f6 0x204a3ffc6110b26)))) (q (q (q (w 0x1d3c5ec49fb8c22 0xb34188863f0b5e 0x2ee435c898d11fe 0x27ec40782990c42) (w 0x6240c687ff0fbe 0x205c409818f0fc6 0xc168474f8316 0x63c3f18189031a)) (q (w 0x204c32f874e8fff 0x1fca3a7c18b102e 0x12024fdc74f0f1a 0x197c4fd4b178c02) (w 0x1d5a0c5c18b102e 0x200c40382d10dba 0x1f8c0c4818d0b26 0x1ae20c5c18b031e))) (q (q (w 0x1f7c14c8bb912b2 0x184c40780030316 0x1f8c0c4818d095e 0xe3a787f3031e) (w 0x14fa0c4c2a112d1 0xc409418b8832 0x63615f8aae8007 0x2a920c7c98f08e5)) (q (w 0x2aec6df474f8006 0x351c3fb47e38db2 0x1b6416648038006 0x1c40b48079576) (w 0x20246e040079006 0x1ae400386d90e92 0x200c40b880f0fce 0x165456a400795d2)))))) (q (q (q (q (q (w 0x1fda003c0070fe6 0x1f7c003800315ee 0x1ffc36c87490fc6 0xdc1cb40038e9e) (w 0xe0018812800f 0x355a1b8c3710a89 0x11746924545880a 0x11ee1fa847a8e9f)) (q (w 0x32723efc62110e5 0x18845e747e38026 0x1fce2cf8bbc8fcf 0x30fa3fbc16f13b1) (w 0x8a415547ff852a 0xf5422642a98552 0x118460c42ab889e 0x113e32f87e6889b))) (q (q (w 0x50a3f3c5431435 0x191632288039506 0xbf4061804513e1 0x7fc16882cd04ca) (w 0x1b0436e8a1705d2 0xc0e782af0dce 0x7fc11f82cc9013 0xabc36086dd1012)) (q (w 0x84168423f839e 0x214415786dd047e 0xefc2ab423f85c2 0x2dac2d0823f0e9a) (w 0x150c0e785750406 0xefe0d282d0847f 0xe04404ca7708dd 0x19844f6480f88a6)))) (q (q (q (w 0x205e0e782e89027 0x155a38cc71916f1 0x26cc55487491b2e 0x114c52e87170e3a) (w 0x34c416848738a86 0x17d42fd868492b3 0xa7c36786d08d0b 0x157c1cc429f8006)) (q (w 0x16c4518455f806e 0xe842b846cf887a 0x3002368c5430ae3 0x132c26d8969918a) (w 0x27c65c8886693b3 0x27ee03881e30439 0x1cb6362872d09f1 0x154a53bc3a10919))) (q (q (w 0x2a962fb837f0b66 0x2b565bc8c1f05d1 0x4aa599c463093d 0x2dae0b2816702ea) (w 0x2ee607282b705d1 0x37a5dec26b0bad 0x2f3e00186690d2a 0x16a5ecc6a70355)) (q (w 0x176c2c54c01876a 0x30fe323860a9833 0x327621e843f0f6d 0x2c2a659c5db0cb9) (w 0x3b43be4ce39416 0x271c66f4cf781e6 0x16342d48a46938f 0x62e0c58538948f))))) (q (q (q (q (w 0x23da692c65f13d9 0x2f3a698c51f126e 0x17b26abc0e501ce 0xd7a131c26304d6) (w 0x9646d14c3d987a 0x25b409f814104fe 0x10c075427f82c2 0x1132075c2e705ca)) (q (w 0x16424e4d9790ee 0x13c24e4da380aa 0x19845f64dbf8096 0x371630284809b83) (w 0x72a3d3c0030f4d 0xc33441cb8006 0x2600180088cd3 0x27ba336c0030cd9))) (q (q (w 0xc33b49ef8006 0x19be001866e8cef 0x1b2a33ac0030ce9 0xc36646cb8006) (w 0x1b1e00186c68d9b 0x1a4a339c0030ce5 0xc11346938006 0x221e0018886844f)) (q (w 0x302a4bbc00312ed 0xc6c94c0b8006 0x1e7e001879e9b27 0x36ba6d0c0031b41) (w 0x165430a40038006 0x12bc25188ae9b5f 0x164c2ca88c09b97 0x373e25488909b9b)))) (q (q (q (w 0x7626e8c4af1139 0x1b2a6e9c6750d66 0x1acc0eb4dd58cea 0x75e06180450cea) (w 0x23426e7cdcb1b9d 0xbda6ebc593169e 0x1e410c4dd99226 0x37760e382189bb7)) (q (w 0xf4a6efc43f0f75 0x10f44714de19b42 0x1a1e33486869bc7 0x37960d486750d55) (w 0x1ee40bf80790231 0x13d46224de78fb6 0x222c03881189bd3 0x1df26f5cced101a))) (q (q (w 0x22e400d8011002e 0x37be33b83d29bdb 0xd841b383451815 0x10bc1ce83c29be3) (w 0x37d60cf82d09be7 0x18f26fbc5bb12ed 0x96c0a14df98c06 0x64c4774dfb84ba)) (q (w 0x2bce579855291df 0x37f606684c50255 0x37fe07d8dbf0225 0x380662583b90939) (w 0xb3416780291bc9 0x380e0de856a9bcb 0xe841d18da106e1 0x3a633680e89c0b)))))))) (q (q (q (q (q (q (q (w 0x381e11482330679 0x1c42113c2270dd5 0x28b2375c4f709ea 0x28b617c82f503ba) (w 0x3442704c9a30cb9 0xdf46f74e0b863e 0x383e69783969c1b 0x2ce2708c19f11f9)) (q (w 0x17e450d4b39838e 0x158c00385649437 0x1e2d585a707b6 0x81a709c04f1595) (w 0x182423f4e15833e 0x385e65582d919de 0x16a42c380590b09 0x73c50b4e198b56))) (q (q (w 0x352422e8d6c9c37 0x38762dc89769adb 0xbd2510ca210ee9 0x23a2668c2f319a2) (w 0xe044394e1f927e 0x38861d083c290e7 0x67c1578807040d 0x388e2d885e6900f)) (q (w 0x158a712c0691c29 0x122a6cdc5651b36 0x14c5b54e2781ca 0x2daa714c01300ae) (w 0x38ae009805500a2 0x2ca2716c05503e1 0x35dc32b4b2980aa 0x38c611782a49c5f)))) (q (q (q (w 0x164c46e4e33846a 0x38d465e88dc9c6b 0x22e471985ab0b52 0x23144af85649c6b) (w 0x16ac2d38237046a 0x38de16f884892bf 0x161430a84a51595 0x16a446e85931c32)) (q (w 0x38d471985ab07c2 0x38ce4db84989c33 0x155271ac0f505f1 0x1ed271cc2450492) (w 0x2f7c4af4e3b80f2 0x1be41b383211092 0xa1c293873f0e6a 0x38fe47e895e9c7b))) (q (q (w 0x50407a80cb0191 0x17f471f833f0222 0x38f40b4816f0fae 0x1e410e8199087a) (w 0xa9c574889b09d2 0x8d4117851b11b2 0x23841f283db046e 0x289a064c8dd135a)) (q (w 0x16b406488b90cc6 0xd7a064c8dd0b52 0x6cc10e423792ae 0xacc0e5433f80ee) (w 0xe8457c43e58562 0xea40738b4295f3 0x8bc06482a49687 0x7dc15240c9846a))))) (q (q (q (q (w 0x44271ec235045e 0x195c10b816902b2 0x20bc2d485ad0caa 0x23820acc0c91c7a) (w 0x308c2f78e3f8b62 0x255439c83110ee2 0x13cc21e81590a4a 0x195c32a88d90686)) (q (w 0x20bc46e8595118a 0x169c2d485ad1c7a 0x23120acc0c9050e 0x38f62ca865f1c7e) (w 0xa1c21e88dd1512 0x3240ac82a511b2 0x34a271fc235045e 0x3cc0884e4181da))) (q (q (w 0x4f431d86669c87 0x34a40a5860d027e 0x390c376893300fa 0x1f5c08d84491c82) (w 0xf841ed816902de 0x85c71f86ed8a36 0x8bc11a82a7054a 0x18ba064c0c902b2)) (q (w 0x30ac32e41598c36 0x22e433188dc842f 0xd54566422f8192 0x2fc65f882e4959b) (w 0x289a615c6e71366 0x16b406488b9045e 0x3dc24e40c98b52 0x126c6418112845f)))) (q (q (q (w 0x320e4828a76944f 0x7d271fc0d501d1 0x391608c8b2901fa 0x836026820d03e5) (w 0x391e48289b315f1 0x169c10782090ac9 0x1da2724c0c90b56 0xe5c2b44e4b8d9a)) (q (w 0x393e2e989769c9b 0x386411a8a0d03e9 0x1d5a728c0c90412 0x22ac0b48b7917a6) (w 0xc4430a84a90222 0x257c728805505be 0x8340e388cf050e 0x83c46e82351c32))) (q (q (w 0x23624afc0c90412 0x2de43aa8a5514fe 0x22e446283810742 0x386446784b11c92) (w 0x83c574889b038e 0x22ac30a88dd0192 0x29fe46e80c9041e 0x5a453f84a91c89)) (q (w 0x237411a8e19041a 0x83c57b420d8192 0xd9a53fc8dd0192 0x11d42ab8e458596) (w 0x1d4437c894911fe 0xe045bc85430eae 0x22ac2298e49118a 0x2ba444d820d14fe)))))) (q (q (q (q (q (w 0x71c70c88cf050e 0x2124064820f11ba 0x32611a8e3112be 0x13cc106cb1f1475) (w 0x10f446783a10caa 0x22e444d88ab197a 0x16b425884af0952 0x185c2d488d90b56)) (q (w 0x185e1c08c14841f 0x28724afc65f041d 0x287654885b10702 0x1c21e83a1118a) (w 0x32f44678af71156 0x226c46c85ab0b52 0x1e4af88e115d2 0x83c00386631171))) (q (q (w 0x22ac1d08a90800f 0x233c43f8c6f1136 0x1c2ca88c50b26 0x10f428f873713ca) (w 0x351427985291172 0x23642c983e1188e 0x16b42d3863d000e 0x14a6229846e841f)) (q (w 0x13cc4afc43d0a3d 0x253c1f085ad188e 0x226c1c085530e96 0x238446c85b110fe) (w 0x164c4678543041e 0x83e0038595118a 0x83c53fcc851171 0x38664b88570841f)))) (q (q (q (w 0x385c3eb81770f69 0x2a241888327053a 0x38ec08d4e179462 0x385e70b816902e2) (w 0x5c43da80790dd9 0xc8470b88488ddb 0xf0a70bc43d1462 0x38c62a98aa19542)) (q (w 0x38c41c08e171135 0x150c41783a10dda 0x385e46288d9087a 0x11fa71dc61b12ed) (w 0x1cd447f855306f6 0x11746b684f30a4a 0x22e4467854307c2 0xe0461c897e9adb))) (q (q (w 0x23846b6889b12ff 0x22ac37688b9087a 0x38f445c88e11c2e 0x164c46786631a8a) (w 0x183446c8595118a 0x83e003882f041e 0x15a43608199040d 0x279c292837b0e7e)) (q (w 0x262a2d5c5ab0b4e 0x288c692834309e6 0x16c454446ed8cbe 0xa642d486ed11c2) (w 0x1bb646c843d041e 0x18f40ad813b0175 0x197c5118d2512ba 0x3242d385a90b5a))))) (q (q (q (q (w 0xc840cc8e36905f 0x242c31a8ba10622 0x23842d885ef0eda 0x5bc3da87d7105e) (w 0x83c14c816902e2 0xf8428d83db0892 0x1bb637688d9087a 0xd0c279831112a9)) (q (w 0x197c5118d2512ba 0x83c14c85a70b52 0x46a2d3c8d9087a 0x1f5c30688b982fe) (w 0x1a419386570f6a 0x16ac1b3834300ba 0x1c2d485ad1316 0x1bb4462820f0532))) (q (q (w 0x1cfc37c85a711c2 0x169e46c843d0a4a 0x19742d5c34315dd 0x16a42d685a709e6) (w 0x236421e820f0532 0x19fc5928a4c8b4f 0x5a45c88861039e 0x12bc4e949558742)) (q (w 0x3314071805d1136 0xe840e7867f149a 0x22ac4aa88490642 0x23142c788cf0bfa) (w 0x238410780070dda 0x1ed40b787d7105e 0x11242d3816902e2 0xf8428d88d907b6)))) (q (q (q (w 0x183459481f28cff 0xd5407a86571282 0x1c11a85a90b5a 0x46211ac20f03ee) (w 0x197405e860d02aa 0x2934279805d185e 0x3242d485ad0cfe 0x146c46c83db0892)) (q (w 0x17f445583a107c2 0x21840e781710f6a 0x83c2d38169046a 0x1bb4462858f119e) (w 0x16cc4bb4007800e 0x297c52e40c98b6a 0x29fa11ac62f041f 0x5f46584007800e))) (q (q (w 0xf860cf82cc87b7 0xee22d3c68106cd 0xe0423a45a980a6 0x155c63485528b5b) (w 0x1bb615882cc8cff 0x302a3dac1cb0ae9 0x3fc57147d78cea 0x20be23080ff8582)) (q (w 0x155a2b7c56f0409 0x17ba0d0c1a10712 0x19ba1f5c5b307d6 0x17ba424c6c7039a) (w 0xa641af48618532 0x22ae30e8e3a9137 0x231630e83190c61 0x38c2467c3ed0b85))))))) (q (q (q (q (q (q (w 0x90c2f248d986fe 0x1a2c36348e18bda 0x76434986ae92ab 0x274e2db85e49317) (w 0x2612003c00711b9 0x17c42b948dd80da 0x2ca603b811094ff 0x19ba5d0c4350a4d)) (q (w 0xd143634c2f81ce 0xd7c0fc8a1698d3 0x2d0e0ea8b4283f3 0xd1c1ad8bd712ed) (w 0x3ac004869e9adb 0x3ae0e686748013 0x11da34fc2c115c5 0xe045d34e178706))) (q (q (w 0x29741c089449c6f 0x34e60b88d38928b 0x252470585fb145d 0x3743374e3d8dba) (w 0x105420685ec9c93 0x37062858dc0881b 0x18ca097c12f06bd 0xe1c2374e51864e)) (q (w 0x39564a485ac9ca7 0x235a72bc61d0c61 0xdf41e94e598bca 0x397614e85ee9cb7) (w 0xd7a72fcd5f0895 0x169456b4e6184d2 0xd5c5114e638b3e 0x64c4794e658bb6)))) (q (q (q (w 0x2a9c00382b905ee 0xc5c72b4e678572 0xe0c1ce8dee9cd3 0x33ce67986c69cd7) (w 0x39b60108029040d 0x39be2d285a30ef1 0x39c60cd831d05a9 0x38fe43c80dd1c7d)) (q (w 0x16a074c87901d1 0x37044594e738132 0xa4414586c69ceb 0x1bb618c86ec8517) (w 0x11ba074c0c301d1 0xb8c1af4e5b9cb6 0x39e62fa862e9cef 0x39ae1be83a31cd5))) (q (q (w 0x39ee0b284290cb9 0x35da73ec3ef0bdd 0xcc6a64e7f8622 0x2eb473e83d29a9b) (w 0x3a06072848c9cfb 0x204a741c1cf0aed 0x3945df4e858bb6 0x8e60038238977f)) (q (w 0x1e0a502c0071409 0x1c1a54783800e 0x1e1600387848697 0xcba50cc0071431) (w 0x1c4f9432f800e 0x268e00389a293e7 0x2e4a4fbc00713ed 0x1c5bd4b93800e))))) (q (q (q (q (w 0x23ce00388f296f7 0x4243dc00710f5 0x1c00b4011800e 0x6e003801a802f) (w 0x314260ec0071839 0x1c6d24c51800e 0x9fe003827e9b4b 0x3822516c0071459)) (q (w 0x1c4774e09800e 0x1de615a8778800f 0x1cf2477cbe311bd 0x18743bc4e8781da) (w 0x29dc06180de8ef3 0x3a2e43c8e6a9d13 0x1b2a746c0110efd 0x37ec2e54e8f868e))) (q (q (w 0x3a460a18643080a 0x1dca749c6210672 0x1cf274ac0110036 0x5d47494e978036) (w 0x3a6e4978a769d33 0x3a3600d80171d19 0x3a760ca819105b5 0x28b274fcdb11bc9)) (q (w 0x3a8607a8a2d86aa 0xd544a386030cb1 0x6c3894ea381ea 0xd5c11c4ea58022) (w 0x28c18481649d4f 0x1146ce4ea981e6 0x3ab603e80389d57 0x3562757c5f50599)))) (q (q (q (w 0x5c74b4d598b22 0x8f41af4e978022 0x1b2a758c2cd1bca 0x1f02759c313063a) (w 0x3abc3194eb5864e 0x3ae61ae85ee9d6f 0x3aee07383a30919 0x3af64fb835714f9)) (q (w 0x59275fce9d1a0e 0xd5c67e4ec19b66 0x2e4c2e3863e99fb 0x18840be8cfd13ee) (w 0xd5c32d4ec38cc2 0x2d6431c85689d8b 0x3b1e0da8d071d7e 0x196a659c3571965))) (q (q (w 0x33f45c94ec98b9e 0x5d40be87ce9d97 0x5d40bd879a9d9b 0x24d650c89349d9f) (w 0x1f02768c1751b51 0x16c42ac4ed382ea 0x35660da8d589dab 0x52c50c82a10169)) (q (w 0x3b5e03e813f0286 0x2d276cc4b319d9 0x198449a4edb813a 0xe6c6cf8882926b) (w 0x19641a98da49dbb 0x25f276fc6610c42 0x48411c497d81f2 0x28640a181410106)))))) (q (q (q (q (q (w 0x177c1ef8b6a9dc3 0x6a2771cdb316d7 0x284423a4ee58d4e 0x77c050805a9423) (w 0x6c00b801c9dcf 0x1464639401d8022 0x2504751860303ca 0x9fa639c355128e)) (q (w 0x21dc3c04ee9823e 0x1c403c80770f5e 0x144428c8dec9dd7 0xc740d182cc9ddb) (w 0x137c67e89349ddf 0x3bce1608d849de3 0x3bc277ace851269 0x285a778c6610a16))) (q (q (w 0x3bde2eb8bbd068e 0x285a77ac4df1de9 0x3be60ec86cb068a 0x3a52752c0171d49) (w 0x2d2411c4e95802e 0x76277dca191693 0x2ee45df8efd84d2 0x3c0604580109dff)) (q (w 0x396a781c05d0431 0x1c47214e5b8cee 0x3ba60768ee89e0b 0x396e06c80d31cb5) (w 0x3c1e0ef80710431 0xdac706c3831c19 0x3c2e00c8ee89e13 0x872786c9a31c69)))) (q (q (q (w 0x299a787c1e70b22 0x3b340884edd9dba 0x8e2789c0db1e23 0x6a278ac9a314c6) (w 0x91616882cf048a 0x1f9276fc4df1dbd 0xd2a78bc191141a 0x268c632434b81ea)) (q (w 0xae416c8aa7065e 0x29dc49f8b7898cb 0x164c3ce85889e33 0x213463a884e8f3b) (w 0x21144418ae49e37 0xbcc2c980e3038e 0x180c2e78a65128e 0x198c1aa86590cb6))) (q (q (w 0x319678b8c65109a 0x299249fc93f14ed 0x114c6324f1d8b2a 0x3c7e54385ec98cb) (w 0xb0432e891116d5 0x8b469481e50c06 0x3d471a82f51342 0x13cc1aa8ea112fa)) (q (w 0x2e542ab497d9e2e 0x3b744f349a19196 0x1e8c02e817113d6 0x27ae0ba8d290222) (w 0x31925b5c80d11e5 0x29c44f54c658a16 0x319442080f51a52 0x212a4f5c97d1722))))) (q (q (q (q (w 0x210c54f8c658b62 0x213478d8f1d13be 0x2b2c7098f0e9dbb 0x334c6cf81b10bb2) (w 0x11bc4748a67108a 0x1ccc5168949120a 0x5bc29080f50e6a 0x27ac3e18edd1082)) (q (w 0x12144be8b91109a 0x58a4becf1708a6 0x22409e49eb9b66 0x3c3e07a89409dbb) (w 0x1842561c9491585 0x249c5854f178b26 0xa843dc88e31102 0x78478c88d29e37))) (q (q (w 0xcbc78d8219038e 0x6cc47a80770622 0x205407680f31116 0x3cc4454f1b81c6) (w 0x1c144714f1d81da 0x34a408887b900ba 0xcfa382c1790702 0x234c78c81c70b2e)) (q (w 0x186447a832f1966 0x152c40a8f1b1e3a 0x111c3f6433f81c6 0x142c19f48f5888a) (w 0x29245d84f1988a6 0x3c643824bb18472 0x23dc279833e8e0b 0x30dc392845301c6)))) (q (q (q (w 0x5c40fe433f8702 0x1cd419f8de703fb 0x11ac2598381186e 0x1c1445e812d090a) (w 0x2a7c2d888e2867f 0xcfc3ed832708a6 0x369c2238092867f 0xa840f080bd016a)) (q (w 0x24e4fb8337013a 0x14ea382c5090fd9 0x142c429863d07ee 0x3c726d3c6210cc2) (w 0x34a46f3c2df0366 0x5f42a58da69e33 0x205474289f69e37 0x3a14330895c9d0b))) (q (q (w 0xa7422085ef0b5e 0x23dc279871d0ee2 0x1c5c4828a7711a6 0x3c62742c45314ba) (w 0x3a143dc80790126 0x29dc4698f1b09be 0x24140be881511c6 0x24e2298a5d0e2e)) (q (w 0x4443dc805d16ad 0x24c07188e31a52 0xe0452e871d1552 0x22f4473845302fa) (w 0xce46f38ed08127 0x2b0e5618a5c9bcf 0x1f6c0b7845311c6 0x121428d8de71d0b)))))))))) (q (q (q (q (q (w 0x14443f64de788d6 0x239c6f380929e33 0x379e74d8a5c8127 0xcfc0494e9b88a6) (w 0x9f413b82188127 0xd5c445865d00ee 0x180c285833f9e0a 0x20540c082db065e)) (q (w 0x3c6e4648877036a 0x864110859103e9 0xcfc1a08077049a 0x1f7c78282bb1116) (w 0x142c43b81b505b6 0x1c9453b433f82fa 0x16441bd88d3150a 0xd0412d85650ad2))) (q (q (w 0x114c16d8b590576 0x3c86188862b036a 0x23243158f1b067d 0xcfe45e88c91a0e) (w 0x3c1408880771115 0x3c8e0be88771e37 0x5d476cced91e39 0x3c8416f4f259da2)) (q (w 0x12142358f25036a 0xdec5424f218a36 0x96c29385690e6a 0xaec3dc83410886) (w 0xb6c5ac8d2911c6 0x5bc31581b505be 0x38c76887db064e 0x11ac19f851b1e42)))) (q (q (q (w 0x24c464897d090a 0x3c8675d8e5a867f 0x37e2792c33905bd 0x13f43f684db0b8a) (w 0x6d416d8ebf0a0e 0x37e646488e70cc2 0xdec2378de31339 0x5bc64684f31d8e)) (q (w 0x6d42298f250fb6 0x239c4648df9117a 0x15a44a48ac8933b 0x326c29385af0e6a) (w 0x34a43dc88e30886 0x3c943ed816f16b2 0x2ac411c4de3836a 0x22f42298de29563))) (q (q (w 0x239c4ce80e31e46 0x24e04988c9067e 0x27dc6ca8b551561 0xcfe10e822104e2) (w 0xb7a4cec0e51c19 0x3b43b94ab19d7a 0x83e10786329b2b 0x37da6f1cc850125)) (q (w 0x98430d861d0b7a 0xc44197820f153e 0x1c6c58c4df785be 0x152c4318a390e37) (w 0x1c744d487490f2a 0x114c4338a6914ba 0x31aa51cc54b12fa 0x2a7a534c5930bb6))))) (q (q (q (q (w 0x37e622988bb0b62 0x2a146fb87031be5 0xc4422983811bf2 0x25f44288e9d05be) (w 0x8e453488d09bef 0x83c18882d90576 0x155c2f885410a86 0x23f452e871d0e92)) (q (w 0x37e674e84530702 0x37e25d8c32f1761 0x24c6fb8199035a 0x1e5438d4df79bc6) (w 0x16c438e89a90e92 0xe0445d871b94ba 0x1c403c87809bf3 0xf2421f8dd70442))) (q (q (w 0x93400f8023101e 0x9843568239034e 0x16ec2ab897707a6 0x186c30e85b10b7a) (w 0xaf41078a9f0be2 0xb7c16d83110576 0x21440fb84851d3a 0x1c743a4809312fa)) (q (w 0x1c0c6f9845314ba 0x1f62356c381186e 0x155c2f8820f064e 0x1d24356819911fa) (w 0xe046fc8a5d0e3a 0x1ab66f18df708a6 0x37de03b80710e79 0x155c53b80291aad)))) (q (q (w 0x252447f890508ea 0xe841e187030e02 0xcba75ec4530a86 0x3afe16f8b5914d2) (w 0x30644d0839b1541 0x2ec453481e10a82 0x164c75f8199035a 0x239421e8ebd11aa)) (q (w 0x2e5440c8851025a 0x2b0a4d0c8bf0a96 0x1f744728aa182de 0x28e435688bf1342) (w 0x24c4be84531bc6 0xd5b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(3,1040433780048076967),(4,6287759922768338584462920419164164),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(34,1612345298024325127),(73,9150400305007063375924),(88,1121523314164293729),(98,124824616366432827151122451),(100,2292182188181463838263381710028846),(101,100067639189659),(116,243207025671061508),(117,122406174453919455710953476),(127,115461003124883),(129,972895730301067411),(146,8080619758073603604627),(151,11806195456741503901717),(167,1004423673720004748),(172,208915598770267),(195,3800484190580992409622),(196,7674633757517434462344),(197,9445746396616225054880),(198,9224227824150620070045),(199,169880251416596),(208,13134536697925339521029),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(224,810742502202318980),(225,1026919682631073957),(226,1026915284316102788),(229,2150190453584585897409895756611588),(235,487301465229069176036661291519012751187972),(236,10847144907794660253702),(237,10847144912193109417990),(248,819750800968704134),(249,1035923583082487942),(250,1035927981531652230),(252,792375319181330021054232731685),(254,23623114769),(262,3579091736499086557254),(263,4612235513112969232444),(267,619041958920248408357850939528),(275,3910993502292410744876),(279,122060287959238),(282,4612235516962333696082),(283,169878707732528),(284,102266259734690),(287,886454532439467932373360123940),(290,762659319474213650280250245124),(293,97318457376933),(305,1657386790648406055),(319,67103500285675462500499606),(325,14610330271413866733609),(335,18610368442077862137924355328336510980),(340,11879645328),(341,15034097808),(354,837769598330101906),(374,136903493075080),(376,105014636109975),(387,9187550532977523704007),(388,549711270947254737214635131022),(389,14430150852),(390,124258908332187),(397,208915598368797),(407,851279847053607069),(415,626467786025364097802358243464),(421,12282405026),(422,76170886956420410062962824),(436,80273342496835),(440,224307217989731),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(453,11953940565911115702276),(458,125358554316997),(459,116561924366468),(460,125358017388676),(469,12027736550504854511622),(474,126458200178887),(475,4612194980714644938793),(476,126457663250566),(477,126458200121478),(478,1585320401457176645),(479,11363649242107861958661),(489,15053020595190753755202),(491,923326993851793540),(493,15101264087),(494,932334193106534532),(496,11363649245956354228265),(497,986377388634980484),(498,2150190453584401461496005454520324),(499,119860593524899),(501,126044094007425630628061232),(518,1657386791655301168),(550,125358822826131),(551,139104932700348),(563,9224371956933029240979),(564,981902380739747986),(568,1531271707766587412),(573,9445872495206566863053),(586,14966907031),(603,1531276106215890964),(630,1135030266232471708),(632,1585320401456857105),(637,32040039506532928642973762),(657,12986944728737794727953),(660,186922815889476),(674,16913375373),(676,15436906723),(678,126035018191326966817792050),(685,633901773896644844117984641221),(687,128106796458149),(695,89464606292576719952224264),(696,1612349146651181143),(704,15237506057473788264470),(723,508960088233738272),(724,126457663250575),(725,860240860510814240),(726,1531279404348096532),(735,13429734148748914294828),(736,13429788193594314162220),(737,13429788191944442740780),(741,130307430383788),(742,138554371571884),(746,1648379043718479918),(747,1648378493358686254),(751,131407076245678),(766,16711868576),(779,4612194980717195337781),(783,1819522427433730106),(802,77380587534779238151618717),(820,1751936540138848260),(821,228702445502496),(822,1769950938648330244),(823,1787965337157812228),(824,562996686692458516),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,945855437886111891),(829,1878069768117198868),(830,1153060604975915181),(831,881501563282706316697627066372),(832,176479200354336),(833,1445717610041311280),(834,562996686692442132),(835,1193490186344906756),(837,3252489),(838,3318031),(839,3481873),(840,3514641),(841,1769972931565568044),(843,3252501),(844,3318037),(845,3350805),(846,2629943),(847,945856537599066259),(848,3514653),(849,3547421),(852,3252517),(854,623976489928646154524820152372),(856,3252519),(858,3350823),(861,2892073),(862,118761685950660),(864,3547433),(865,131406002446470),(866,14499618272979467206722),(867,1783483730447679532),(868,14942340130748496445506),(869,1819512527466643500),(870,1842030525603495980),(871,4612194980717128024096),(872,1612349146651205719),(874,4611965271844411719712),(875,1391681010038964244),(878,3547445),(879,2548009),(883,3547447),(885,119687567288493311217205314),(886,1387177408666705956),(892,3547457),(893,3252549),(894,80273342496875),(898,1117016417613070540),(899,180875367694404),(900,1481740908830965798),(902,15385134050509878386741),(903,1896082519909613618),(904,14610298737421724516418),(905,756685010740740136),(906,1026900988382969956),(908,1535784104560877606),(909,4612194980716322897988),(911,486444290798141476),(913,1044962122310688903),(916,255041945254946268964603609110),(918,32040076422541273222185026),(920,954843394345042004),(925,12752183474),(926,1134987379439861884),(928,80273342496880),(930,1878060425020088388),(931,3449189),(932,3481957),(935,1121514519011123350),(937,3481959),(942,2271899778577775274351287710793772),(946,963850593599782998),(952,3481969),(953,819735405523927094),(956,15237573608719084118071),(957,1035908187637710950),(958,1008886589873487968),(959,810728206269186100),(960,657604719426961424),(961,1040435979809554582),(962,76171514145718916993065096),(963,1031448572636463213),(964,940903648830014760769888952380),(966,140754200363221),(967,13134568224770857803817),(972,15385039458423552778281),(974,75264155684703894810968198),(975,51177427936563469212387987540404125700),(979,51177427936563469212387987541813526534),(986,487301963791058876397327476192998517260292),(990,4612235510914549547037),(996,1026920232789541001),(1003,262463237744567271133242507268),(1007,16845807772),(1009,1035946675980648595),(1011,13134545706772720951337),(1013,31133455808773400576704534),(1014,136354073264332),(1016,887309742778802308),(1017,307042076661112988414421516332),(1019,563017030140674077),(1021,1657456062096048208),(1023,68727060406304),(1025,8744783632612264771741),(1027,30527590802285351592599560),(1028,382851053672497160),(1030,136351724003460),(1031,454911396825137160),(1033,139104194666718),(1035,11437445226701466705942),(1040,8560329705973257527465),(1047,117110270566547),(1053,1544768760739938326),(1060,17613609726801645310645872814238875652),(1064,1491011),(1065,9445872513899271258316),(1072,1657386792527724585),(1077,9445872501804106449109),(1079,9445872501804441993429),(1081,463926292795531305),(1083,125906229469331),(1084,67),(1085,824256599887724694),(1086,1062977070777794597),(1087,17181909205),(1088,1657393389933207569),(1089,1035926876180766772),(1091,119998505593084561080893444),(1093,136349240836228),(1095,99517749076101),(1101,1441214007326769193),(1109,309522188201359284755134529580),(1116,118757793079432),(1122,1711436585125765173),(1127,13429788191944442781740),(1132,3984951637365066670150),(1134,118757793079431),(1136,1657386792661942317),(1140,1540287703718486098),(1141,12618036870511105556559),(1142,76473782579684614330622005),(1143,25503432811),(1144,99517413433477),(1145,824258249155166358),(1146,1117016417277452433),(1147,1540282755446382614),(1148,779213455983091866),(1149,14021056788619290386500),(1150,563012082606972964),(1151,3416421),(1152,3023205),(1153,972895731106570438),(1154,3383639),(1155,188570942341128),(1156,3383607),(1157,3416445),(1158,4612194978516762591264),(1159,4612235516962065334352),(1160,131401304367238),(1161,1071984270166614182),(1162,140753462083795),(1163,120960977666261),(1164,138003475005653),(1165,9445872506202152960213),(1166,139104060448981),(1167,186922815889428),(1168,14497276114),(1169,846764701413171340),(1170,1135012121605980316),(1171,3121521),(1172,4612235519711716933712),(1173,981885336094474395),(1174,1612349146651205702),(1175,2810197),(1176,3121473),(1177,936835043887792261),(1178,9335065932171148804253),(1179,2892119),(1180,1544781406935744532),(1181,139104932921560),(1182,4612235490570833117220),(1183,1616848896913981462),(1184,12282282134),(1185,127005875314838),(1186,1603468391099310116),(1187,12282380438),(1188,3416405),(1189,2892117),(1190,3579091736498885148704),(1191,3514721),(1192,2892097),(1193,1445708813008764960),(1194,1193512179262144556),(1195,2629941),(1196,30528992813381748808515604),(1197,3449173),(1198,140754468831420),(1199,193521630584926),(1200,69822771754588833951318151),(1201,139103322210492),(1202,3121511),(1203,855770251199168654),(1204,1026940575633997924),(1205,10537320584),(1206,999885439275024526),(1207,1860020734655873062),(1208,3023207),(1209,1153060608666992819),(1210,1607847196626649136),(1211,262470492037476332793191841836),(1212,12617949331),(1213,14765711573),(1214,824251646380515380),(1215,37783101282034714451509280),(1216,100617462030469),(1217,9445872513899069612189),(1218,118757793005703),(1219,1139529467276443805),(1220,12617965749),(1221,262474118076930293647676858374),(1222,3416373),(1223,2793781),(1224,1535756613347213332),(1225,25692699239112873404039188),(1226,25692699239113973116993556),(1227,1477224662806372369),(1228,1535786853340037188),(1229,30528992889958886600376340),(1230,17614096576441723353639437664293937158),(1231,139100503318685),(1233,105015642783906),(1234,2213848007116409045024),(1235,3579051200253008281620),(1236,3514709),(1237,1391659019605147668),(1238,16980582632),(1239,127554691555464),(1240,1013428677844189334),(1241,3383655),(1242,2941285),(1243,116010759012502),(1244,9335052421375286984858),(1245,15384967400829514850324),(1246,140752589619408),(1247,10134519894),(1248,116558367064148),(1249,10939973686),(1250,29319919505397767626555414),(1251,4612172463818771234852),(1252,2287643989510319243286),(1253,1445688469291941908),(1254,53198639728292136364343429),(1255,1153060609605869629),(1256,14496825353),(1257,13577366650333440901197),(1258,71335183664443397564563540),(1259,140754200305877),(1260,9335079445721964462180),(1261,34155880916661281571020838),(1262,1121523316177813670),(1263,98966516506685),(1264,1387154318989631508),(1265,136903493566660),(1266,3449161),(1267,3579091732649654616072),(1268,436893149017931784),(1269,8818579617206003564698),(1270,140754468847838),(1271,262468981064678267941168398340),(1272,138550612820022),(1273,9298203974172413624516),(1274,9298226493818341236872),(1275,1139514621721690274),(1276,3449129),(1277,1044935730206638215),(1278,130856783429811),(1279,229256563998780),(1280,194072191909948),(1281,4612235510913610252320),(1282,76170886956420413016080517),(1283,1387141674270367780),(1284,11990861078954968186946),(1285,1603349094557589540),(1286,12282405028),(1287,2793801),(1288,3136315831685231443988),(1289,139102919516317),(1290,76473118411324070242320516),(1291,1396149973036736550),(1292,1139514621251829917),(1293,13134536681430517702697),(1294,4612194980716322881606),(1295,1126024165750956215),(1296,202866405654608),(1297,140754468847806),(1298,3514711),(1299,69521204589670402503213206),(1300,8560320698774472663204),(1301,10920927384338698674214),(1302,824253301151514774),(1303,1531270608053510173),(1304,4612172460518827065376),(1305,4612235511463500283954),(1306,436900845062684704),(1307,1387177408264028180),(1309,1540282755446382662),(1310,2287666510258040504352),(1311,2287666510258040471572),(1312,193521630584864),(1313,8117414164280642871441),(1314,4612235510914549776416),(1315,69823804902881143901438114),(1316,138000387637410),(1317,1333127614860410888),(1318,4169401048307872350216),(1319,1544764912113598486),(1320,1711436586065731629),(1321,14020088513050473570349),(1322,3514697),(1323,2695465),(1324,2951794330158475034632),(1325,186923755413524),(1326,186923755413586),(1327,3121493),(1328,14021056788617746677780),(1329,8191210155471317213334),(1330,16712007905),(1331,1026919676791791668),(1332,1121523315976298665),(1333,7859263343234412232836),(1334,436893149018226720),(1335,103366375415972),(1336,810727104274112564),(1337,1477242806694625288),(1338,228703787860036),(1339,1540287703248683030),(1340,180876172984352),(1341,562996686222671901),(1342,140754468716734),(1343,1612356293946564646),(1344,93700975464149376611794982),(1345,15906668685),(1346,1878069769795043388),(1347,3023201),(1348,4169450602749797728288),(1349,2582850441485029261320),(1350,508960088904695816),(1351,4169419077552741859360),(1352,1477236208819634246),(1353,1157562008733712484),(1354,141303955292272),(1355,9224371956933029675165),(1356,120960977617053),(1357,8560320698774472466596),(1358,4169401056556021448724),(1359,4612172462718186045500),(1360,4169419077552741957661),(1361,10920981453922841731110),(1362,1603343596529541197),(1363,12148162733),(1364,3481929),(1365,67404108418090684514402440),(1366,8117414157133615865989),(1367,9224227824150620029085),(1368,9445872498502953894050),(1369,187470759460896),(1370,8302007728900404797638),(1371,1873523836016967716),(1372,423386199433068564),(1373,3481897),(1374,26297162157928486757777430),(1375,113260906021007),(1376,137454927200439),(1377,4169419077552741957664),(1378,9445746394417134698656),(1379,15973703870),(1380,186930197864530),(1381,117661570228358),(1382,140754267414711),(1383,8560320698775009263749),(1384,1540278906014556182),(1385,1062975421308764229),(1386,31133566489222998084861974),(1387,1711436586065690677),(1388,10920927384338228887560),(1389,15973728443),(1390,1927609364018274324),(1391,1031445275444158597),(1392,1126024165952250003),(1393,945853788819996819),(1394,33249260460539738727956502),(1395,109413689344135),(1396,16712007893),(1397,34155733495849772264980502),(1398,176478126473248),(1399,436893148481191968),(1400,136904701681880),(1401,3984951637364395507720),(1402,8117414164280978440349),(1403,16712007895),(1404,13209409044479757443110),(1405,14496628769),(1406,29319661241973535297241117),(1407,4169401048307872350215),(1408,7674566190327676371077),(1409,229253879316548),(1410,12282232968),(1411,7674732831760427630725),(1412,508966136084504593),(1413,14020088513050473963580),(1414,14496800918),(1415,990912327162527901),(1416,7010483410271739207822),(1417,14496743457),(1418,180329101525062),(1419,138003474981060),(1420,1711436586065731685),(1421,69521019978091384634785926),(1422,436882151955496977),(1423,188572754493520),(1424,562997787881807901),(1425,10738647049),(1426,10737606665),(1427,1135011022027194523),(1428,92919471194245),(1429,463918596079403028),(1430,436893148346974240),(1431,1441184868859117585),(1432,972877037261029509),(1433,999919528229519510),(1434,136904701567145),(1435,14429905059),(1436,1071983720074371111),(1437,1040455769877504071),(1438,1040455766186188839),(1439,107603843818181807804555332),(1440,1040435979809603759),(1441,13209409044479287418887),(1442,107602515472476604881190948),(1443,103366240837765),(1444,66497856838297223435649181),(1445,1116992225001381988),(1446,1035945576267300947),(1447,117655261208647),(1448,4612235519711582486576),(1449,9445804949457486725286),(1450,124807187701924),(1451,1477242804748034056),(1452,15235195044),(1453,77379997225458082443272352),(1454,1040432131183132807),(1455,31133049957874784706805782),(1456,8191210148874247389329),(1457,1135011021691650204),(1458,125906229543045),(1459,1153060605110141103),(1460,100617462079638),(1461,9150409318809092767876),(1462,1013428677844287638),(1463,9664077865),(1464,1157548814125170824),(1465,999899734335553686),(1466,8117540287060575830148),(1467,8117414159882596360325),(1468,1612345298226176038),(1469,9445872480361146392738),(1470,1134986279256465449),(1471,6494006103054195196039),(1472,1139534415280120018),(1473,9150657041529354633318),(1474,972894631594369157),(1475,972894631594557573),(1476,37783101282015471320039456),(1477,14497013920),(1478,238057085599776),(1479,1499314),(1480,1499317),(1481,1153043562075881634),(1482,1135032458745126981),(1483,202868284817468),(1484,563012082606768145),(1485,6752265018737953939496),(1486,7047444454062500708488),(1487,37783101282034712773468192),(1488,193520556679200),(1489,1477242806694608904),(1490,436893148883714056),(1491,15385431333716292706372),(1492,1657456062096048176),(1493,12617998517),(1494,123314603042287727034376258),(1495,13577312605488041033805),(1496,815247201609728157),(1497,140754266480735),(1498,1441214007192395808),(1499,202317723689008),(1500,1396163716931960851),(1501,118209647976595),(1502,1648378493358686247),(1503,1396163717401862163),(1504,136354408882380),(1505,1396161518378606614),(1506,137454927142975),(1507,235851754373152),(1508,8191210140627239051399),(1509,887303695062114436),(1510,13208332681418425950249),(1511,19949194611137382822494212),(1512,7464659628802952667877398832029704),(1513,238048294338592),(1514,11437229051169969717255),(1515,1585329197751574560),(1516,14315123789751604518916),(1517,13134644792563942072388),(1518,126457663250599),(1519,1878069771674361892),(1520,68916889244808477129572509),(1521,25502392427),(1522,208915598377019),(1523,136353871487108),(1524,229254953082962),(1525,307042983687519092713074475052),(1526,140754468716727),(1527,1139542110049312935),(1528,108210298300744259745538086),(1529,11437229051170506792998),(1530,136903963369685),(1531,1711543788650209312),(1532,25502392379),(1533,1603340847884836932),(1534,114861087508179586625601596),(1535,108312969494662),(1536,569517103203430547493825347719),(1537,9298285049410932687038),(1538,16711950551),(1539,195720251220036),(1540,76170591758970140204089500),(1541,1819512527466668073),(1542,981902380337037398),(1543,130857119236286),(1544,186923084324932),(1545,1139547059999326365),(1546,4612194980717195198517),(1547,1026939476592181380),(1548,1044962120431952038),(1549,13135613059885548732452),(1550,8412697201091874013390),(1551,2941239),(1552,229255355867204),(1553,139104932954300),(1554,126039851868826056583192644),(1555,13577366650332836921392),(1556,1126021966526472382),(1557,130881457447797740938911782),(1558,3579091726050168807432),(1559,119989097627488584571437060),(1560,16845807780),(1561,70126220933327874010955926),(1562,140753461821563),(1563,15385399777732575535172),(1564,15385147569556373020740),(1565,1878060425020194884),(1566,2287666511357552230422),(1567,1157556511042060466),(1568,70126220951332925597876358),(1569,1589797059492626440),(1570,3579091735399373209620),(1571,1153058958997176526),(1572,1153060608264618190),(1573,69823657410009289765077124),(1574,8117490733720645378193),(1575,140754267521199),(1576,1139547607204798626),(1577,6493974569610130817159),(1578,1603350193599430733),(1579,136904164704447),(1580,130307430326404),(1581,123705595445384),(1582,196268530483268),(1583,1396172513025081391),(1584,11437445226701466550279),(1585,1765472634030112814),(1586,810716659719118900),(1587,120411020517574),(1588,14610298722576773791788),(1589,1121527164670107874),(1590,131407277514886),(1591,17181909207),(1592,67102983767830900373586054),(1593,1153022121599115414),(1594,16980582625),(1595,15385147574504980783164),(1596,16711950552),(1597,92369111253032),(1598,75566202636138020875944082),(1599,1139534415280120004),(1600,117661771554950),(1601,1860043276791988246),(1602,2040033),(1603,118759538180231),(1604,1540298698834763798),(1605,1589822351347433494),(1606,3579091736498884837398),(1607,3800466180030908219424),(1608,999917878962176183),(1609,4612122919273859874848),(1610,118757994406021),(1611,972895730301067430),(1612,13577312604388260708369),(1613,508966138030587921),(1614,9664471121),(1615,14496702599),(1616,1612350795918622799),(1617,202866405539872),(1618,4169459609949052469280),(1619,118757323317381),(1620,1049447026616762533),(1621,14496825479),(1622,1657386792661942313),(1623,77380034145969475148890263),(1624,14497276064),(1625,137454457438383),(1626,1026920232789540996),(1627,9335178527112722612397),(1628,1661888742552027174),(1629,3579060210201847570461),(1630,9187550532977523703905),(1631,188573022855250),(1632,3800484194429417726034),(1633,114861161295153130604298278),(1634,37782732315622545310580774),(1635,87970997739653),(1636,1121526065091354820),(1637,450660955346235410771977764998),(1638,972895731307823254),(1639,9187519006128649724039),(1640,8486358058452854882472),(1641,1121527164602982497),(1642,140754200355045),(1643,307042983687519092713074475045),(1644,3800484189481279455252),(1645,32644723813297375276466196),(1646,1860034480363323414),(1647,1603340847884836900),(1648,436899197472735254),(1649,940942028867029695485570416676),(1650,1126026915805282482),(1651,1387141674270367764),(1652,563012082606710825),(1653,1135037410910355612),(1654,118758598508677),(1655,108314513285254),(1656,8117526774614171492486),(1657,262474118076966323544475885574),(1658,1153045214564942040),(1659,123155436830816),(1660,193520556818461),(1661,25692699239116721896177684),(1662,1153043562142892182),(1663,123709823819986),(1664,136903627808964),(1665,208915598770229),(1666,8301967182757513920662),(1667,125906699329705),(1668,1761493),(1669,812166045325699549844598210628),(1670,1153052361591742654),(1671,8191295734861366821014),(1672,11363577188362316300317),(1673,70126147096801536703266948),(1674,1040455772629680294),(1675,1540353673946349590),(1676,140753462108350),(1677,9335178530960543547549),(1678,14496800904),(1679,139104932864175),(1680,2924853),(1681,972895731106570390),(1682,139104932970718),(1683,990895282651758625),(1684,11342626961),(1685,139104932839614),(1686,118761551708365),(1687,118760477556869),(1688,3579091736499086557206),(1689,2287666511357552099350),(1690,37781219506949421613187094),(1691,1612420065151172678),(1692,1441205211233591313),(1693,1153058409308528856),(1694,1013428677710028996),(1695,136904768757976),(1696,999919528296767623),(1697,999917878962151559),(1698,16980582616),(1699,16980582615),(1700,1121518367436087431),(1701,9445746397716005191837),(1702,98967322140813),(1703,1130540411641463015),(1704,8191322758109539254407),(1705,120411020501147),(1706,120960776315027),(1707,215421516141055859897210675204),(1708,1040457421158785193),(1709,118757993406473),(1710,1013430877135978650),(1711,140751515803838),(1712,8302034751047790600349),(1713,1441205211233746973),(1714,118761685516424),(1715,202317723713553),(1716,138554371571901),(1717,136904701575337),(1718,3925084980185476497830244949420150012305137708),(1719,1396198901304148006),(1720,2695489),(1721,999919528296767638),(1722,8560329682331811217544),(1723,175934678728752),(1724,180876441460818),(1725,1950120765085261856),(1726,139103120580719),(1727,123709554925718),(1728,1333088032106094600),(1729,12282380454),(1730,1040432131183288470),(1731,15101264022),(1732,118760477474949),(1733,193524851810384),(1734,16980582613),(1735,1441220604396478496),(1736,981901280825409620),(1737,421967749342159458715783104809592705564676),(1738,819738154302996534),(1739,972894629648474259),(1740,1153058409375604949),(1741,71335183677961894102401192),(1742,886453927976544622506294968326),(1743,1040457421293019305),(1744,15089819494550180372486),(1745,999917878961823879),(1746,77380587633858430155210914),(1747,1139536065151598752),(1748,9150593984538441154710),(1749,1013431976379072695),(1750,8449626711987856973988),(1751,136904567357609),(1752,1878069767647412269),(1753,16040902799),(1754,138551150149807),(1755,10067517576),(1756,1603336999258464292),(1757,139103322169557),(1758,14161453220),(1759,999917878961578119),(1760,16980385975),(1761,1657386792662081584),(1762,124809335447748),(1763,130306356584580),(1764,8781650096413811916950),(1765,14564368470),(1766,1121524411662123108),(1767,136903760986196),(1768,136903761199188),(1769,252559716987521837668862312452),(1770,262463237744553761983627837444),(1771,9187528005079620517959),(1772,8781695141205171814550),(1773,792726454291169425),(1774,792726454156722215),(1775,1134986279256858705),(1776,2150158272886700134584118252052486),(1778,51177306242105847302383458256748167174),(1779,3800484190580992786454),(1780,29319808824936074953621524),(1781,9150557938696106279058),(1782,1008926177124515936),(1783,262470492037476332790507159556),(1784,122113314174699270299787296),(1785,1477234009930588228),(1786,11363649242107862130708),(1787,1135000024628928636),(1788,8264704350507080786002),(1789,1067474069577007261),(1790,116010960257179),(1791,999917878961766535),(1792,549710667369995814319500083332),(1793,8707908163811694452869),(1794,247617931981227830882779701269),(1795,103915929854108),(1796,9224444015624163000482),(1797,1387155418031472669),(1798,262470492295739758674184388614),(1799,972894081436393632),(1800,4612194980716322660393),(1801,117661570228361),(1802,10920927384338698674184),(1803,186922681139205),(1804,1661888742552256599),(1805,11437445230550093045801),(1806,20771479616327491572077834781940203566),(1807,1616848897383784530),(1808,1477237308465479748),(1809,13577366650333441073200),(1810,10920927384338698674193),(1811,12617996332616565317651),(1812,8191336262859966857351),(1813,8191336257911895941255),(1814,819750800968704151),(1815,11807069266133645754416),(1816,3984951637365066612804),(1817,8191327264456335212694),(1818,12752183462),(1819,1878104410854039637),(1820,1603336999258267693),(1821,2535605765745535260714062871642156),(1822,1950287892530503709),(1823,3136189716049103593478),(1824,11342602385),(1825,10738532487),(1826,11806154924345126027285),(1827,1860043277261791270),(1828,119989023840511190087385094),(1829,1652879341253935148),(1830,71335072983978957992132740),(1831,18777597050402363529304283675741339692),(1832,208915598884893),(1833,1531279404348096589),(1834,1878056575655624724),(1835,1711436585125773371),(1836,1657385143260504144),(1837,56494339979131811446129343967487238150),(1838,1657386792527724561),(1839,1153036417263714448),(1840,1441184869329002535),(1841,208915598762037),(1842,140754468790447),(1843,12282405014),(1844,208915598770235),(1845,262470492369558261266127536146),(1846,1333091880732368901),(1847,227056332455986),(1848,1387137825308483604),(1849,7305658333200229924999),(1850,1139536062332043360),(1851,11806186453391546572823),(1852,208915598770227),(1853,9224371949784257527958),(1854,67798091991571342324599619614803509296),(1855,175934679785520),(1856,12617964804669589348371),(1857,13208364209364596613161),(1858,9150287677633654874197),(1859,1134990128218931324),(1860,6937267458483606772770989592977412),(1861,32039855025580842439712786),(1862,981897982156111924),(1863,14905446627756328017964),(1864,76473782489603824013279389),(1865,9335079442970500661405),(1866,981897982156128310),(1867,1135026966690889852),(1868,1139536064815734941),(1869,463926292795531286),(1870,1482915),(1871,567642165837511884731821392464893660250118),(1872,100616858050722),(1873,17181687991),(1874,981897982156013608),(1875,105015844110498),(1876,67103426701361150826791047),(1877,886453927976544622506294968343),(1878,7231862353554427674757),(1879,1387176309222187044),(1880,435612606965043339685143058709363996901382),(1881,1819512527668027438),(1882,756690507694317608),(1883,14020912673427993042980),(1884,13577312604387119980577),(1885,1540278906819895303),(1887,75264155482017172232093853),(1888,8818579617206003564694),(1889,76473007712843028371882134),(1890,140753462083759),(1892,140752388079727),(1893,9445732859425439613078),(1894,10805313564),(1895,10804756496),(1896,9150593984538441130134),(1897,92369781587996),(1898,13134644792563807584292),(1899,42041297915283468525894343825541890181),(1900,74961665921338910543446167),(1901,6494042131851214160008),(1902,6936754982421794078853),(1903,9335065933271264411805),(1904,76472675441733133845897361),(1905,591804860204249767501827850386),(1906,14315123785353289572356),(1907,7305698876042572267655),(1908,8191345249716242981011),(1909,815244450481340432),(1910,123160269258848),(1911,1387164214124494893),(1912,9335065900284372033686),(1913,1040432130579153043),(1914,9335092956520913322141),(1915,110628149976019908373700661),(1916,549947818492364120038445774129317762367494),(1917,76472675441738631538278557),(1918,10847144917140509089798),(1919,767611684168205080125381959686),(1920,981897979001675909),(1921,792726454291169289),(1922,11342708871),(1923,792729753027379335),(1924,32039855016569794759639046),(1925,999920074294010003),(1926,100616858026146),(1927,1499302),(1928,82472499675164),(1929,5534635764444450693141),(1930,549700692219197857197966205078),(1931,140754200354985),(1932,136354408808652),(1933,1116985627059077266),(1934,16644235396),(1935,1589832798251384880),(1936,3813890230581845609954641515342899672906965013),(1938,139100368961693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17324d0c0ed0e29 0x28e62b3856507fa 0x3af64598de38b2a 0x253253aca8514e9) (w 0x19743d784f302e2 0x3b1e13b82730542 0x46c32b860d0441 0x86409b827d04f2)) (q (w 0x3c1c38a80770072 0xe8453a837b1d8e 0x231c75f843d1182 0xaf4301831108a6) (w 0x3a7416f832f05b6 0x2d6419a8ebd1bc6 0x5c44f4413785be 0x3afe02e8eeb1bc7))) (q (q (w 0x17fc1cd8ec7043e 0x230453481e11832 0x3b1e463843d1b9a 0x442775cf051341) (w 0xe840ba8eeb1d7e 0x22cc463843d1d8e 0x6b40da81b31762 0x321474e8453026e)) (q (w 0x33aa09bc6ad0126 0x2d6416d85650576 0x33ae0da85951a0e 0x3c842394ebf90b6) (w 0x13d427b8949120a 0x149c4a687350e66 0x186c72d4ec788a6 0x252448584730c66)))) (q (q (q (w 0x3b1c39a839d0746 0x231c21e816f0a4e 0xc443e88c851166 0x3bae22982df19d6) (w 0x231a6e3cdc70ac9 0x252439a816f1482 0x114c3e888b308e6 0x3afc4288eea9483)) (q (w 0x25f404986ad026e 0x13d430d87bc9dd7 0xe741d189491cb6 0x10f42938ec70e6a) (w 0x2904459816f118e 0x3bac0da87d1190a 0x214422981371d7e 0x4de356809312fa))) (q (q (w 0x33ac520c32f05bd 0x37dc110821d04e2 0x232c2ca81b510ee 0x24c35681371032) (w 0x234455087d2826f 0x28ec2798ab08d5b 0x197c52e8717120a 0x3a7422988b50742)) (q (w 0x178421a8cd699d7 0xf0c2ab855309ea 0x1d2451d88eb0da2 0x1c7448289b31552) (w 0x150c1d08a5d0e2e 0x18ac22983810d5a 0x2ac674e8ab099af 0x164c66bccd719d5))))) (q (q (q (q (w 0x33ae63a8f2510a2 0x78410e80710f39 0x31d46758cd71cb7 0x3a7416f8b5913ee) (w 0x335e7928851090a 0x3492356c6ad1169 0x1b4451d85cf09e6 0x3afe2c989ac99d7)) (q (w 0x29dc1e184f51339 0x3aec1d088e911d6 0x396c4604ec788a6 0x24144f28ec71b9a) (w 0x10f429387330e6e 0x31d445988c702de 0x121416f8b5913ee 0x396e79287d11002))) (q (q (w 0x216a775c6f90eed 0x335e4288cd71cb6 0x197c62ecc5d167d 0xe0422986ad0672) (w 0x396e4d48a5c8d5b 0x155e2ab8f078e96 0x1ab41c084530a86 0x1ab60cc81370126)) (q (w 0x172e22785cb1845 0x4dc66b8c750d59 0x2972356c97d0126 0x3afc3564f219296) (w 0x172a356c093026e 0x34aa791c1ad0672 0x25344fb84f306ae 0x1842793c16f0b96)))) (q (q (q (w 0x3c9c1d08dcd1526 0x1f42549c62b08a6 0x31d44598a931e46 0x335c35681ad0322) (w 0x1ab609b809312fa 0xcfe0da89af067d 0x1dc03883791429 0x16540da8877067e)) (q (w 0x4dc049846b0d5a 0x784150821a8127 0xcfe0e3821c826f 0x10f4356c5b11c61) (w 0x2a4e74d88d0942b 0x19ba66bc33918b9 0x6b411c4f2383aa 0xcbc16c82df0576))) (q (q (w 0x3ca608f81629e4f 0x3cae2e981d30ae5 0x1e8a70ec5b71c39 0x174220811b030a) (w 0x220c2a18af31c62 0x12c45338843108a 0x3b43bf4f2d909a 0x3cb42c98d3e9e5f)) (q (w 0x2104258884b0b62 0x3b1a69fc843109a 0x164c4258845087a 0x370c4254f2d909a) (w 0x9c40fa8cbd0b9e 0x3cc610e8221050e 0x2112799c8fd1095 0x3cc40e381e716f2)))))) (q (q (q (q (q (w 0x29c44074f31843a 0x3cc2538c05d00f2 0x26cc4268f330332 0x1c745548f2d0ee2) (w 0x114c52e8717120a 0x29c44be8851106e 0x31942a94a718126 0x1c743a48a710a82)) (q (w 0x210c2298d3f14ba 0xcfa2a9c09314ce 0x137400d433f8332 0x154c4274a67899a) (w 0xa3470e45538126 0x334c2e78dc30bca 0x147c5fc884509ea 0x1cd43ca8df31d8e))) (q (q (w 0x26a44828aa90ee2 0x11bc38b871d1292 0x29c621e884d08a6 0x5c406f800500d5) (w 0x1a5c1e5852702de 0x1bac55487330d16 0x34c45958727120a 0x83206fc45314ee)) (q (w 0x394073866f0dd6 0x37e422888301be 0x149c1888d2713bd 0x1dd4485894f0c6a) (w 0x151420085e50eda 0x33242e789f30b5e 0xe0c06f8cd30a8e 0x10f4538837b06fa)))) (q (q (q (w 0x7dc64288411096 0x213c4be883710a2 0x24c42685530b2a 0x8364cc846e81bf) (w 0x21322a9ceeb06c9 0x1a5e049868b990a 0x2a424bec1710f45 0x212c441843d1af2)) (q (w 0x37c229865f1e2e 0x210c34b8841109a 0x16544d646978126 0x37c42686971333) (w 0xe0438d40938126 0x17bc20785e681bf 0x29744978eba881f 0x1e54317469788a6))) (q (q (w 0x11bc10689a90be2 0xd92497c5bb070e 0x177432e4a71851a 0x3aec1d1890698cb) (w 0x349e1cb89f2920f 0x204a69fc5950c21 0x35e63f688d30bb2 0x369c26584db1d36)) (q (w 0x3cb6464817d0a16 0x8e2382c4fd0e09 0x146478c4f318576 0x3cce64288ba9e33) (w 0x3a3279ac3810419 0x265279bc4cb09b6 0x114c54f4995834a 0x3c7408c4f398b62))))) (q (q (q (q (w 0x3cf61908f389e77 0x232479fc8e30126 0x3b43a04f4191ce 0x3a1e0798e869e87) (w 0x27f27a0c6631e81 0x59417a81e51b66 0x142c07a817d1c6a 0xc8431949fd86aa)) (q (w 0x29dc3928e359216 0x32847064f4588a6 0x5946d9865c9e8f 0x3d2e206872c9e93) (w 0x3ba27a6c11f1115 0x45478d852f0a56 0x1c92295c179102a 0x3ba62298a771606))) (q (q (w 0x186c0ea87531e8d 0x3ba455e87270be2 0x114c1d08a771e8a 0x3a7a774c0d5055e) (w 0xe8c3708f1b931a 0x8740e38abd05d2 0x35477488d30b22 0x22242a581f708a6)) (q (w 0x6dc04982af0642 0xc843388f1d00ee 0x14ac7a2c0e30126 0xabc53d87db11c6) (w 0x19bc397452b8126 0x23dc75d839d09f2 0xa27cc453091a 0xb9c1668bf9068e)))) (q (q (q (w 0x1b9c36e890b1b62 0xabc190872b0e4a 0x381425c8a328e5f 0x1cbc24688f709f2) (w 0x1be436e8eb08973 0x35406e84b889f3 0xc8415784530ce2 0x12e6049854b1112)) (q (w 0x16442c2876d0ff5 0x2a142db84370a8e 0xe8473583d311a6 0x1fee444839b073a) (w 0x1cac39286dd1d3d 0x27f429588649467 0x1e72295cf4111ce 0x1ac46ce49fd83ca))) (q (q (w 0x14ae331852a9b3b 0xf4a6cac0f31b29 0x186c6d087031be6 0xe041078697150a) (w 0x234a34bc453125e 0x38160e381e516f2 0x199a74fc6970ce1 0x3cf445d4f418a56)) (q (w 0x3a7c4314f3d9166 0x3ce443c80930642 0x274a74fc0930642 0xf4c370876d1dee) (w 0x10f46d08f1b0ed2 0x10441d083a309ea 0x354397848d11ee 0xabc4d08671003e))))))) (q (q (q (q (q (q (w 0x3a7c42d88c701e6 0xc84071887903ee 0x3cf4208c4530126 0x274e049852b01ea) (w 0x361417c864d1225 0x3cf40494d8583ca 0x3ce44a18a929e7b 0x23424a1c0930642)) (q (w 0x7dc2c98dd71d56 0x23445a78eaa9baf 0xf4c35a8dd71b0a 0x186c38187511be6) (w 0x83c38d8a850be2 0xb840fb84850702 0xc844a18453125e 0x83e79e88790126))) (q (q (w 0x1c5238dc05d13d1 0x251c4a082c103c6 0x32ec3e881751652 0x24c10788c7087a) (w 0x5c464d420f9e7a 0x5c414e8b2c925f 0x34a43d78943887e 0x24c1908e9f118e)) (q (w 0x14ac4e9820f1e7a 0xe0466d420f9e82 0x326e2298cc093a7 0x38fa660c5931b09) (w 0x26cc23a848d008a 0x1c0c3808949120a 0xe0421e83a11522 0x23546ebc54308a6)))) (q (q (q (w 0xb8454a80f51982 0x232c29588bf0126 0x2af279ccf41041e 0xfe1d18907007e) (w 0xd141a3895500d5 0x1cf41738eef003e 0x3cc07686e70dba 0x2b0c404872102e2)) (q (w 0xe0421e803f14ba 0x24c15781f708a6 0x263c705490781c6 0x3d1e1578955945e) (w 0x3d3e43389071195 0xe6c46a89610e79 0x1eec1e18ec71c82 0x1744828aa91652))) (q (q (w 0x1c5c38e816902e2 0x10f452e8ac31012 0x114c433888d0702 0x3ce454a8f4f12c3) (w 0x83c465852b117e 0x24e4474420f9e82 0x284249cc4530702 0x114c1c0843d0742)) (q (w 0x3ce60ba8b289423 0x27d61fe807713e9 0xb042b3856506e6 0x6c44a389fb0c0e) (w 0x3d42ca89c3145a 0x27ee1708f41041e 0x159475e82510441 0x22d43be8547036e))))) (q (q (q (q (w 0x19c477480f301da 0xc842ca8615021e 0x22ec049854b01c6 0x2164428820f1e82) (w 0x3c6a75ec9fb0a56 0x1c0c38089051d76 0x1eb402e84410796 0x1df469481110182)) (q (w 0xc847668b2908a6 0x24c1578a7b03ee 0x1c478986709e9f 0x159a7a8c0930642) (w 0x151c3ce837b0416 0x17445a84411012 0x34a408883a10f5a 0x22ec7668f511e9e))) (q (q (w 0x16542a58453090a 0x3af404982af14f6 0x83c7a0852b10b2 0x7d275ec9fb10a2) (w 0x88410e8f4f84e2 0x1dec7748b2a9ea7 0x3d4c0db8d950e82 0x214404980f301da)) (q (w 0xf5c4f94f5581c6 0x6dc07980ed17fe 0x3d541a6c547069a 0x165430a810f135e) (w 0x26be4fd8f41041e 0x1c9c5548b150221 0x2c561d0845314ee 0x34a401e8de30f49)))) (q (q (q (w 0x17c46ce4f5581d2 0xf2c31986eb007a 0x26cc55487950912 0x1c5c38e89a9120a) (w 0x5d458a8f55123e 0x1f1442881f708a6 0x29d41be83831976 0x29d604983210742)) (q (w 0x48c08f846919c9 0x2c560ba81610196 0x334c32586470c9a 0x1f1453a885d1b3b) (w 0x11ac431843d1976 0x29d604982c7090a 0x250e46889430f61 0x10fc0b8871b0221))) (q (q (w 0x1c6e3ec87b702ea 0x3c6c51987031d8d 0x1c6c21e8ee901ce 0x3d1c15781f70742) (w 0x19c469480d508a6 0x34a44a180930642 0x359a38dc0930642 0x1e6c21e81711946)) (q (w 0x173c6948b150fb2 0x71c1744a3399a6 0x191c3268a32962b 0x3d1c38d8cd30c96) (w 0x114c242846b14ea 0x2144049854b058e 0x3d044fd8ebd135e 0x6dc74349af841e)))))) (q (q (q (q (q (w 0xe8455e81c7043a 0xd3446a4a3381c6 0x114c30a810f1466 0xd3615788190b2a) (w 0x28ce4828aa91d8d 0x1eea53ac6d30db2 0x444694805d1bc6 0x1c5c519871c9bc7)) (q (w 0x1f740ba8de29467 0xe8422980931e8e 0x11ac6ce4de3887a 0x3d1c3ee82c7090a) (w 0x3d04107834d08a6 0x14ac45f89fb10ce 0x2a526cec9af0126 0xd346ce88d51bc6))) (q (q (w 0x14ac45f89fb10ce 0x24c7a0820f135e 0x10f458f88e8841f 0x14ae2858ea2869b) (w 0x23224d7c8bd041e 0x239c4718f3f1e8a 0x298a4fdc9af10ca 0xa746bb4a63869e)) (q (w 0x3c6c3dc81610de2 0x3940738e41023e 0x23247a884b91116 0xc840fb8b291e7e) (w 0x3d1c3ed8181055e 0x24c444850b08a6 0x26bc43288e3117a 0x238a25cc9fb11ce)))) (q (q (q (w 0x3aec27a86770ff6 0x2324397848d11ee 0x7c33880d50d2e 0x38c07a8f1d10ca) (w 0x24c190888908a6 0x28b41148c728d2f 0x32ec76887da8e5f 0x11ac34b88e3087a)) (q (w 0x12e428d8093090a 0xd4417d44b991ce 0x11cc4a5851e8d2f 0x252e27e87ec8ff7) (w 0x33ea4d7c10513f9 0x321425c49fb8702 0x2c7e2858d4a93fb 0x1cba594c0df11a1))) (q (q (w 0xb8474d80e31386 0x83c78b84531652 0x13cc75149c38972 0x3c5c460834d1653) (w 0x114c4e188b3118e 0x27f410784b91a7e 0x3a7c2a58f3c9387 0x352e69f88b298e7)) (q (w 0x10426bbcd3f10b5 0x12e4107871b1a7e 0x31cc6a58d7710a2 0x12e478b820f0972) (w 0x10464e189fd041e 0x232c46a8dd711c9 0x24c1708d3f1e2e 0x83c25c89fd117e))))) (q (q (q (q (w 0x241c4b0471b8822 0x219c4fe88bf11ca 0x232a38dc4110e36 0x12e4107871b1a7e) (w 0x164c468420f8822 0x12e635886ea8823 0x1c6e1d483a71bdd 0x30b2483c41b188d)) (q (w 0x3c746d4496182e2 0x3d1c3ed817519da 0xb046f549c38966 0x1f6c07a8175128e) (w 0x12cc471843d1976 0x12142358661117a 0x219433089c293fb 0x114c242846b13fa))) (q (q (w 0x15324e1c20f0126 0x1b242f7846f0c3e 0xd7c1f5851d0626 0x1dc4377894906ca) (w 0xabc17386e31212 0xd1c729897687d7 0x252477783eb068a 0x2ea21f5c2af131a)) (q (w 0xd141a3865d0192 0x1b843b682e70686 0x13cc27b84f507d6 0x1884444862b08a6) (w 0x153604982af041e 0x187e0b8829d06c9 0x1ee24fec68306bd 0x258602e807912c2)))) (q (q (q (w 0x3be25d4c45314b9 0x1abc2a6828d1466 0x2a443368675090e 0x24145548eef1d76) (w 0x1c5c38e86e70dba 0x7dc2298ba90e42 0x35421e82af1112 0x23da616c09301ba)) (q (w 0x258408980e3197e 0x3d1c3ed8175185a 0x25861c084530126 0x121c2a6835905cd) (w 0x2a4428f8093055e 0x25243738aa90e6a 0x11d467d87210e3a 0xabc229838112c2))) (q (q (w 0x34c22a6c43d0126 0xd6c2924961887a 0x1b7439982e7059e 0x23dc39589050dce) (w 0x3bdc2f24c73855e 0x1d142a186e10eda 0xf4c2d98387041a 0x265265fc769175a)) (q (w 0xe266d086770712 0x1b9c39a8d6d05cd 0x1c844a4831d0626 0x2656157847519f6) (w 0x33b615182a10471 0x187a698c83b11ed 0x35b6221817112a6 0x17ba6bbc17106cd)))))))) (q (q (q (q (q (q (q (w 0x39543924d9d851a 0x1b2a6ebc45311ee 0x379c4694d9d9b3a 0x205410784531dea) (w 0x36c3ed88bd09e6 0x14ac45e4de38126 0x266c2fc82d29bcf 0x379e4e18de69bd7)) (q (w 0x1b9c173834314f9 0x114c1c084750e42 0xc7c4fd4e53855e 0x394c43249fb8fb6) (w 0x83c0498de31bce 0x3bc26f1c4f31386 0x205406d87db0302 0xa8c7864e5381c6))) (q (q (w 0xa1c1b1816b0f72 0xc7c6f581990432 0xd0c29d84df0fb6 0xf2417c842d00ba) (w 0x26cc5548e050786 0x1c5c38e86f90dba 0x114c1c084750e42 0x121c07184f3102a)) (q (w 0x342a6f5c8bd1ca6 0xc7c55487db09be 0x22f423a8cfb0e3a 0x219415783811a17) (w 0x121c729817d1bd6 0x24c22988bd1bc6 0x378e27989c3041e 0x2fb44328c2d11c5)))) (q (q (q (w 0x30b627989c3041e 0x37ae0ea83a91579 0x37561a283471ba9 0x114c1c0899511c5) (w 0x13d427b8c2d1112 0x270c1078bed10ca 0x238a4cac09309e6 0x3941c48889197e)) (q (w 0x2fb4432899501ce 0x13cc6f184f709ea 0x2224107809308a6 0x68c63443899386) (w 0xfc0c38d310cde 0x219413088d3055e 0xe0476f89351dea 0xe2440a888908a6))) (q (q (w 0x83c26f80dd01aa 0x22f404980db0fb6 0x61e565858c807f 0x375c45e850b007d) (w 0x2054778403f8712 0x24a4cac18101c6 0xfc45e820f1ca6 0x378e6e088bc985b)) (q (w 0x2194157899513f5 0x83c04984531bce 0xfe616803f117a 0x121423580f51b51) (w 0x5d43ed49958a36 0x26564ca809301b6 0x375a4fdc29d1931 0x139c3224995932a))))) (q (q (q (q (w 0x29f42ed8f191432 0x19d46f588d30cae 0x222422980d501ba 0x2ae41578621102a) (w 0x1b740ba8eef0d96 0x1cac1a18345068e 0x3d1c47b8d310fb6 0x114c4ca8865055e)) (q (w 0x152c4e1820f0126 0x3a3a1c4c03f0712 0x1cbc4324645868a 0x15324cac9c3102a) (w 0x146c242846b0966 0xe24071899511c6 0x3b5c72f403f807e 0x18f42e28f1d06ae))) (q (q (w 0x20540878621126a 0x13cc26f85390a76 0x1f6c0c08ef10302 0x2054107809301b6) (w 0x22f401f88c91386 0x153607a88648713 0x3b5c2e283571cbd 0x137c29d863d126a)) (q (w 0x382a4cac0770c42 0x265455cc7db031e 0x22f440a84531e3a 0x5f42a682af09e6) (w 0x234a2a6c8bd1192 0x136c59587ed0bb2 0x29f41148da50996 0x20543108a2d1026)))) (q (q (q (w 0x83c4e1886509e6 0x24d626f8934985b 0xabc0be8cfd1572 0x114c1c4854d185a) (w 0xfc4e188150126 0x153627988bd041e 0x912295c52b10c9 0xe0c33a86ab031e)) (q (w 0x3940be83891a16 0x121c29582af01ce 0x7dc22984f30a9a 0xfc4e188890126) (w 0x21920c7c8bd041e 0x26543ed42459bc6 0x382c0be850b1e3a 0x38c47b872b0dba))) (q (q (w 0x1f6a1c4c2af102a 0x3b2a295c4df12aa 0x142c4b1863d04b6 0xe240be852b0c42) (w 0x114c0c78245055e 0x23244e188150126 0x63e45e820f007e 0x190450c83570cb1)) (q (w 0x3b62122c621102a 0x5d4242851b08d6 0x2fb44328f470fb6 0x63c27989c3041e) (w 0x25721c4c4530126 0x286411c854d8b8e 0xe244caccfd14c6 0x21947a387db02ea)))))) (q (q (q (q (q (w 0x24c22984f317da 0x23244e18815041e 0x3d43974389807e 0x270c40a88651573) (w 0x18f42e28f18985b 0x238a122c621048a 0x3c644ca80e312c2 0x1f6c0ba824509ce)) (q (w 0x114c1c48c2d1e8e 0x270c40a820f0126 0xfe0c7803f1192 0x2fb20c7cbd30eed) (w 0x197c01f438989e6 0x110c57e4995841e 0x2f4e39a851e9387 0x75a616c71708dd))) (q (q (w 0x1d445bc892d0ba6 0xe042a18e9b1606 0x75e06e83a108a6 0x1d4454885e11259) (w 0x150c66d8b030e06 0x321445945e18702 0x3c5c4028ab89933 0x336c78b885c99b7)) (q (w 0x38c408872e99b7 0x1cbe0fb8e9b03ae 0x342e69f88011571 0x342c3978b291271) (w 0x75c2f0472f99b6 0x1cbc69f886310b6 0xe840fb845310f2 0x265401f809319b6)))) (q (q (q (w 0x321478b88b483af 0x1c943a88cea8bc3 0xe8422983811606 0x1cbc6428d4a8e5f) (w 0x3c0c5d145e18bc2 0x172c381825104ae 0x28640fa8c250c7e 0x3c5c1c0854b0c42)) (q (w 0x47c79c877a9607 0x214c202813f029e 0x2ca60ba8f050c7a 0x4ec4a184490175) (w 0xa0c13b8b2909ce 0x34ac51183110a32 0x2c0c11483570b96 0x20143e981751e0a))) (q (q (w 0x146c4d68f170822 0x26b2208c54b0c42 0x114c7a384111b9a 0x26540eb82e10bc2) (w 0x1046049820f007e 0x24bc10c80790f5d 0x172c2d7825104ae 0x188450c81f50c7e)) (q (w 0x250e69f88c71002 0xd5c69584f30699 0x15b41708f051286 0x3d1c3e88175118e) (w 0x10443978d3f08a6 0x24c10781d70bc2 0x31f20ebc995007e 0xe5a107c0cb023e))))) (q (q (q (q (w 0x26cc11f44118016 0x250e527848a8bc3 0x209a4cac0e71bd5 0xe044c94a4f98ea) (w 0x33544594b03833e 0x26442394b29916a 0x1aee35d82069323 0x31f60e683a31579)) (q (w 0x2d5a66dcf210a3d 0x10fc4cb4ceb80d2 0x1d0c36085e09a17 0x150c0cf85550e9a) (w 0x34c60348a728bc3 0x188432b842514f9 0xabc53a82ce884b 0xb642ae897294eb))) (q (q (w 0x387c741455d85be 0x195c53e85cf09e6 0x31024b9c3a10c42 0x1dc46e146c38d86) (w 0x37362fc899a9a97 0x2c0e0cf83811606 0x2e4a6ebc27d05f1 0x29f41ab89f70a9a)) (q (w 0x379e13e85de8a9b 0x250a6f5c0a10471 0x161a702c0e7039a 0x1e11c80070bb6) (w 0x1fb270fc4d30c81 0x5040a18123011e 0x6360c682388283 0x317c5dc83450005)))) (q (q (q (w 0x66c0ce86e71c36 0x114c23989910e42 0x190a729c1cf055e 0x1ed272ac62309a6) (w 0xace2fc82b30562 0x259a38fc19f0e3d 0x16bc38f47b5823e 0x397e1a78ea68e3f)) (q (w 0x1b742ab85f90599 0x67c1c08a5d0e42 0x137c4b1455788a6 0x1c7e38f8c229d1f) (w 0x4f274fce651431 0x347c49a4ea784ba 0x3af60bc853e9a3f 0x214a763c5df1445))) (q (q (w 0x285a5adc63d16b6 0xd1c0e48aa30dbe 0x1bc473b88f68dbf 0x276c369898d120a) (w 0x381433a8eb3059a 0xabc0cf829908a6 0x1ae45514ed18dbe 0x368407381cd07d6)) (q (w 0x3b4427b84f5197e 0x35406e862b08a6 0xd7a1f5c29910f2 0x379c5114cbf8de2) (w 0xd544a0858f0a32 0x2fb607a861117da 0x190c2e389a30319 0x1714273863c831b))))))) (q (q (q (q (q (q (w 0x3b662888ea49bcf 0x247a76fc58f1359 0x3be63928ee99292 0x1b0a774cee90ed9) (w 0x114c1a64f038016 0x1c7c18885569e1b 0x155e2298edf118e 0x3c6e4b983431c35)) (q (w 0x231c78d8bed10c5 0x1cac39286e717d2 0x114c2ab88d111d2 0x308c73f8a228aaf) (w 0x17b473fc5af0b9e 0x1ce437c87710bde 0xa6421e851f0e7e 0x171c46345578aae))) (q (q (w 0x1f6419d871f1846 0x218c1ab8f471726 0x114c40883891a56 0x3ba4656438989e6) (w 0x2e4a774cd250b9e 0x202c4618f1b8b8e 0x308c10380631c1a 0xc441658a5d08de)) (q (w 0x1be4360894906be 0x3c8665687770eda 0x265455e899d08e9 0x114c15781cf1466) (w 0x13cc774499d8742 0xa047904ee9887a 0x349469585cf0686 0xa6477480d510f2)))) (q (q (q (w 0x13dc27a8389087a 0xe26229855709e6 0x155e39a89491751 0x176c7528a191c3d) (w 0x20a46698de70bb2 0x18843f0851f0aae 0x155e21e8cbb0f82 0x20aa5d4c2b112ed)) (q (w 0x155e2298557069a 0x20a42ec872f1055 0x308c26985c71d4a 0x2e4c50c8da5089e) (w 0x13cc6928d2b0502 0x188465d87c10aae 0xe243f08831087a 0x155e2588d3a8713))) (q (q (w 0x1cbe2298b03118e 0x137c0c08d3b16b5 0x1cbc06d87d90962 0x1cbe1c488bb0c42) (w 0x39d25adc8011a3d 0x247a68fc4531606 0x382c73ac6db1352 0x1f4468f885b055e)) (q (w 0x114c58188b316b6 0x33941cb8d1296b7 0x344e2c78195001e 0x24d450c8e1f1bd9) (w 0x17643108de71a26 0x163c2a38c6b0bb6 0x2d6e66a8b5a926b 0x22cc3fe8e9f0e3d))))) (q (q (q (q (w 0x12c475e4d1388a6 0x137c31e885307ee 0x356a429c6211a26 0x1c9410388f71d9a) (w 0x1c7c18887990d72 0x1f3c258819f0702 0x36c22988530fa2 0x24d425887ce9a27)) (q (w 0x2d6c06d8d131a76 0x1cbc14c838908d6 0x20044ec8da48e5f 0x136c00e49359166) (w 0x1f3c3df8da50996 0x24d458180db10a6 0x176c66a862108a6 0x13cc6928d2b0bb2))) (q (q (w 0x216200ec3890e5e 0x308c72985c71346 0x349469582811432 0xe8477c848909e6) (w 0x21c43fe88b7116a 0x1cbe2298b031166 0x214e26f84b1163d 0xe0c159472f8e5e)) (q (w 0x1d4c7388e0b0567 0x1c9439386dd1376 0x369249ac31f0e56 0xa041ea83df09d6) (w 0x13cc6928d2b188e 0x22d41d089350912 0x21c43fe88b70f9e 0x26ee310845308d6)))) (q (q (q (w 0x26ea4ecc4251d8d 0x2162397c72f18ea 0x26ee1a18e1b17da 0x17a42188e0d1859) (w 0x15dc31e81d10b5e 0x37b42e784b509a6 0x379c4dd84251446 0x2fa43a987711166)) (q (w 0x1c9439389050dce 0x22dc31084530e56 0x7461d088bb0532 0x1c7c6118f1b1165) (w 0x349462385dd1432 0x22d40e888e909e6 0x35431084530ffa 0x746397885310f2))) (q (q (w 0x142c4de89071a49 0x7443e7871f8962 0x74310872f01b6 0xe24527401d8712) (w 0x7ac34b401d803a 0x2edc70c88cc83a3 0x29ca1c4c5a10b46 0x13d47068e6b00c6)) (q (w 0x253c237851f09ee 0x1dbc3ba894913ca 0x35421e84530eda 0x8e415f873a8d2f) (w 0x2404430472f9346 0x7632f801c90a7 0x1dc46568e7f10c1 0xa64390871d0df2)))))) (q (q (q (q (q (w 0xd3442249018cbe 0x1dac4d98e82920f 0x173c1aa8cad106e 0x241c2798d251a56) (w 0x241e21e88451106 0x26f4692841b1e6d 0x12c432f850b1b4e 0x3b7c52e88429377)) (q (w 0x212c483843d1202 0x15f44a0490788a6 0x15f61aa80f51446 0x26ee2a5817d1375) (w 0x210c38f865f0aad 0x197c48388411376 0x7600e881b0c42 0x39b42abca571745))) (q (q (w 0x5bc559471f8042 0x2b02483ca2f063e 0x139c3f68f190bb2 0x393a4ddc62109a6) (w 0x3b045604ab38ba2 0x3a425adc35501ea 0xd9a5f6c9bb0c42 0x30b60b8895392a6)) (q (w 0x32ca63ac19b0599 0x190c2e2818d1e32 0x6364dd8621102a 0x10f463980e30229) (w 0x1214235851b0966 0x26ee18f87db02ea 0x6644f686370ad1 0x304c4c88e0f0bb2)))) (q (q (q (w 0x26462a3846b09ce 0x264432185c71691 0x5d44dd84f31966 0x12cc0c68865055e) (w 0x2054242846b0a36 0x20cc58188c911c6 0x1f6c188862108a6 0x264600e884d063e)) (q (w 0x26444ddce8f1179 0x2134188831f0fb6 0x7045694991803a 0x2b2c156800b19f6) (w 0x18e424a841f05f6 0x7ac32e8a230b1a 0xcec50c89a30bb6 0x188440a8485031a))) (q (q (w 0x1f6c58188c90a8e 0x20cc4718299120e 0x2b4e00e8453109a 0x21941578e75059d) (w 0x264400e884d15a6 0x91626f82449323 0x10944a544df8cc2 0x381c2e28da50cb2)) (q (w 0x188440a89630c7a 0x176448a494b8cc2 0xab43f6860b0a0e 0x252c29584cb09b6) (w 0x264445e866109be 0x20cc58188c90a8e 0x743108453109a 0x21940ba8b5a89bf))))) (q (q (q (q (w 0x13dc27a899d1297 0x236c21e8f0d09e6 0x234c31088e31112 0x1f6c4dd831f0fb6) (w 0x252a4b1c311063e 0x3c3453a87db09e6 0x236c229843d120e 0x188447182991112)) (q (w 0x914464490791a6 0x91633084531606 0x18f40be85c71d95 0x370443282af0a56) (w 0x29dc47480e309e6 0x198412287db126a 0xe844b18907117a 0x236c31084df11a6))) (q (q (w 0x2c0c46488151112 0x74229884d1066 0x9540448e4c848b 0x131423444df811e) (w 0x18c10240cd819a 0x152c0ba8bec898b 0x3bd2295c0db0fb6 0xfac76888bd09e6)) (q (w 0x37440a888911b6 0xfae06d87db01aa 0x83c78e802d0279 0x5d472a81150236) (w 0x10f434b88610b5e 0x151c74788bd0966 0x121423583eb1192 0x238c419888911b6)))) (q (q (q (w 0x213412280db0fb6 0x83e00e88650c42 0x31f2483c06d1115 0x125417d493581ce) (w 0x7ac60c865d1226 0xcec50c89a30bb6 0x20542ce88c90a56 0x14ae31080db0fb6)) (q (w 0x44c142817f0551 0x2b2c70984b300a6 0x291c20f8661092a 0x176c0f5865d1446) (w 0xcec1998a191346 0x14ac2a3818d0c42 0x1f6c40a848508d6 0xb40a7418d81b6))) (q (q (w 0x45408d863b1e3a 0x12cc0ba8e651966 0x2864310848508d6 0x379c3f6402d902a) (w 0x198477a850709fa 0x83c1f588c9005a 0x1f6c4718833102a 0x634432862101b6)) (q (w 0xb600e884d048a 0x370c27985cf1581 0x222446d8f0d0d2e 0x188447182991bc6) (w 0x3bc46d4418d91a6 0x73c55e80e302ea 0xe840c68865055e 0x1214235802d11a6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c419881508a6 0x74426824501b6 0x2841418186805b 0xd45e54187814a) (w 0x83e2868b32831b 0x3652141c2b916c9 0xdbc4f7433381ea 0x141e43c8bce87d7)) (q (w 0x3aa2295ce9d1e4d 0x167c70e46978026 0x3262cf80c89297 0x2aca38dc36d0e35) (w 0x9ec0c349638b42 0x9fe0ba827e830f 0x3bfa4c8c4591bd1 0x67c11f4005800a))) (q (q (w 0x26760bb8e42847f 0x39f24ddc50b1d85 0x3c76b436b86d6 0x29d619c897893df) (w 0x1584678800b18b1 0x180c32186090902 0xce416f84e505b2 0x2b4e33289d69567)) (q (w 0x1a5a1edc4a707b5 0x1b44ce469787be 0xdae5db836a933b 0x27da4f7c17713dd) (w 0x95c2e54b039cca 0x2cce19c8f251846 0xe0473289f718b9 0x197c22988c71022)))) (q (q (q (w 0x16bc5818c22976f 0x20043e8816f1512 0x114c21e89010b5a 0x2cfa480c2990cbe) (w 0x1d2458183810cbe 0x22cc3fe85ad0e3a 0x2edc6428b331202 0x240676f865f08a6)) (q (w 0x335c5278aa10f81 0x197c22983811062 0x293c76f8828949f 0x3342480c01d1202) (w 0xae432f8b6706aa 0x2c0e480801d149f 0x2cce1a684f30a99 0x2164439885b10c6))) (q (q (w 0x114c42e87e9190a 0x5bc5964b3f8cbe 0x10f418883390fa6 0x1664468855d0532) (w 0x197c64289ad116a 0x114c38c85ac96cf 0x5bc14c85a68e33 0x27da3dfc7bf1022)) (q (w 0xce418887bf06ae 0x25cc4d685990aba 0x1efe5b3865f08a6 0x3a0a5dbc50b0a99) (w 0x1c9c5e5c5cf0ea6 0x13cc1ab88e91446 0x1ff42ae854d13ee 0x1efc64c8c85135a))))) (q (q (q (q (w 0x2d9c0e783a10e32 0x1c6632f8453167e 0x13dc27a843517d5 0x24e451989d3048e) (w 0x16b42a18cd91422 0x2ccc41847bf88a6 0x321441387bf1052 0x20b4415881d0fc2)) (q (w 0x2c0c428865f0e32 0x74229862b1202 0x10dc0338dee803b 0x1efe42380928e33) (w 0x1c743a48c0703ad 0x240622983810b5a 0x7249cc8c303ad 0x165449c49019202))) (q (q (w 0x7600e8901135a 0x8fe4d98abb047d 0x912480c60305f5 0x91600e88db007e) (w 0x24e64d18b611e29 0x274e3908c2b0e2d 0xf22508cc1f0ae9 0x238a38cc3c30e32)) (q (w 0x2d2c5374a33803a 0x23cc3ed89f71542 0x23ce40a899f16d2 0x28cc122801d08a6) (w 0x2c0e00e8de301c6 0xe74599ce4b0bad 0x9241a28b3f868e 0x23a451d8dc310c2)))) (q (q (q (w 0x24143b8836706ca 0x1cfc39987390df2 0x10f414c84530a4a 0x2bc78c896c9697) (w 0x222c491811f010a 0xce4089806d00e6 0x5bc0b887db0f72 0x29e438c40af82d2)) (q (w 0x121c27b84f51e12 0x10f425980af1696 0x236c23584850a36 0x39c07280e31112) (w 0x136c4398d789247 0x369c4648a798996 0x22f4285817d1376 0x38c58188651246))) (q (q (w 0x28cc122801d102a 0x2a8414188c89607 0x267c47987db101a 0x2194519824508a6) (w 0x744328de3003a 0xd141a386cc901b 0xd94238836b0492 0x1be44a4877106ce)) (q (w 0x2a2439f87350e72 0x320c469436b8a4e 0x17bc659876b08e3 0x190c6fd85af1762) (w 0x188440a833902ea 0x2dc20d865c91e7 0x304c09e809f029a 0xce4479807300fa)))))) (q (q (q (q (q (w 0x2bc3ed87b91e3a 0xdac0b4816f02e2 0x258427984f709ea 0x121428d843d0966) (w 0x91446d845308d6 0x2c0c51982990c42 0xdae406801d1066 0x198440a8bb71e59)) (q (w 0x2c0c1b588bd101b 0xfc122801d1066 0x58200ec01d11b6 0xa1c6ee42458246) (w 0x267e645852486d7 0x1b7c55180eb1d65 0x4be097836481d7 0x2eaa519c16f1695))) (q (q (w 0x95c16f43318662 0x3a744fb823912ba 0x257619885991cca 0x1532581c65f0c22) (w 0xd3442e4b618cbe 0x23425b3c45310c6 0x25cc46687d31466 0x2d9c1ab865f08a6)) (q (w 0x27dc5bd8b6109e6 0x2c0c2ae858f0672 0x197c01686111d3a 0x2d842798f0c92e7) (w 0x25742c788311056 0x197c4b987e10c22 0x155c103495d805a 0x2ec478c8ec48aaf)))) (q (q (q (w 0x2bb430f4973902a 0x2b0a30fc1710886 0x4f40a684b3015e 0xd0c30f87b90106) (w 0x32cc2ec8bb10cba 0xce440a862108d6 0x2be609851902ea 0x28ce28c835718c9)) (q (w 0x3a64057887311a5 0xb424288c908a6 0x3a144ae883311c6 0x2daa057c95d1192) (w 0x205415c8283154e 0x2d9e03981129587 0x19741cb82a9029a 0x17642b4825f027a))) (q (q (w 0x139c31b81bb09be 0x32cc4798bb11826 0x248c4b084f30a9a 0x12140ba84b3087a) (w 0x2054310845308d6 0x2b0c43288e30532 0xb419c895d1066 0x141a12fc0af0a8e)) (q (w 0x2af40318067056e 0x114c1d08923149a 0x234c0e782c7003a 0x2b0c432812d04be) (w 0xb441980af11c6 0xd0c097425f92ba 0x1cfc2e786f90cba 0x2d2c2938ca509e6))))) (q (q (q (q (w 0x236c310801d087a 0x97c3ed816f0532 0x2bc4718ac310ca 0x76016895d1066) (w 0xb400e8b031179 0x197c66a8a4e815f 0x163c2ec8c6a825f 0x2f2c32b425f8a8e)) (q (w 0x13cc47483570e4e 0x15744fb83a116c2 0x4bc42c86111652 0x114c01680af0a96) (w 0x197c41387fd0c42 0x2d7a00ec01d117a 0x321400e40af839e 0x210c06d87d0825f))) (q (q (w 0x5f453c8da68553 0x2324419801d0a16 0x1f2408b44df825e 0x1b9c3a98bf08a9b) (w 0x20322aec72b0e4e 0x205400e89bb01c6 0x7601684df025e 0x10f41d083811c61)) (q (w 0x22dc46b88cd1186 0x16540eb859f0b46 0xb600e89ad0b26 0x1b441c08c210ea1) (w 0x75c2d088cd1186 0xb43328d3f1e2e 0xfc00e402d803a 0x1a00ec02d11b6)))) (q (q (q (w 0x268c1798607057e 0x3cc797400783ca 0xfe2308ae2805b 0x261a097cf1f0a49) (w 0x27c0b244df88c2 0x17141c685688c6f 0x133c27087ec8ccb 0x9ce1398238901b)) (q (w 0x35d2479c07513dd 0xc8c3654923835e 0x2a94388495d862a 0x2586245888708b2) (w 0xd9a4c3c3f30731 0x8f618e82d5047a 0x21824ddc7691ded 0x6c1b949ef887a))) (q (q (w 0xe4c1c683e7002e 0xdb41b78488949f 0xdbe02b82f886db 0x1394311845f152d) (w 0x67c0cd80028c47 0x164c66086108007 0x2a5e722820694f3 0xa571c45f149d)) (q (w 0xe1708851055e 0x2a5e37c86c1152d 0x21e4334869501c1 0x1a5622d8e268cd3) (w 0x122a581c1771dc1 0x3a633480e908b6 0x254a38fc02b0e3d 0x1e824a9c43d0532))))))) (q (q (q (q (q (q (w 0x3bca5a5c299053a 0x1a41024b5f81de 0x2da604c80b696c3 0x3b325b5c0e717a9) (w 0x8dc1f04b7b863e 0x2eae15783e0846f 0x6a25dbc0d7077d 0x4343c14027804e)) (q (w 0x11442fb8b44821b 0x2d1622f860a8f07 0xd3e1a783550589 0xabc2f089cf07c1) (w 0xba42fb8a108bc3 0x2c542c449cf957a 0x2af60e78b789423 0x21aa1ddc3bb0855))) (q (q (w 0x3b2258ac4d7095a 0x1a43d64bcb8686 0x12462f98490979f 0x5921f3c3e706ed) (w 0x13cc2474bd580a6 0x2fb621a86c497d7 0xd925f8c95d1be1 0x2fc4144c3470512)) (q (w 0x301e0348d8097e3 0x27ba610c30502b9 0x1a543344c2b8b5e 0x317612682a498b3) (w 0x1912113c26f044d 0x31ce1b38361052a 0x3a4a0f4c1e91ce5 0xac41f04c7d89ca)))) (q (q (q (w 0x322e03681109907 0x326603383851745 0x330627288031a35 0x24b62e883a71259) (w 0x98c0648eb31905 0x1492641c8611546 0xa3c1b34cd1885e 0x151c2cd428f8646)) (q (w 0x16bc0cc85690ad6 0x265c2f7820706f6 0x207214dc29b00d2 0xd1c538499786aa) (w 0x1b244aecc7312ba 0x335e0bd87a494e3 0x1e024b0c39d12c1 0x540c881931bb6))) (q (q (w 0x30ba678c019001e 0x1b444664c2f81ca 0x168472c4cfb8b42 0x9ac6314d138b3e) (w 0x33ec3688b790d8a 0xf0c012838a98c7 0x1bec375438b8796 0x116c7404cfb8716)) (q (w 0x347e03586890cda 0x28461cd84871421 0xf0c1e580251a3d 0x9643c83a11686) (w 0x2d0e3648eb318e5 0x158a68fcbd714e1 0x34ee22483f707e6 0x21ae26b866110d5))))) (q (q (q (q (w 0xbea54cc45f1531 0x2f0c53b4105820a 0x19d46178c6085f7 0x2f0e1a286450d8e) (w 0x26cc2c082e30aed 0x221e61788869a7f 0x4124b0c961091d 0x30c334410583de)) (q (w 0x360628c865c9af3 0x15a22b0c56105b9 0x24ea6cac1bf0726 0x5bc51e4da7895e) (w 0x18842f04dc1863e 0x213455e87570dba 0x1e34464883311a6 0x1b0455188e28f1b))) (q (q (w 0x213455e81cf0eae 0x197c464883311a6 0x214c66f478d8f1a 0x27e43b88c8290a7) (w 0x1bcc37a86c9131a 0xd9c27b84f50de2 0x320e14c843d12a6 0x7a607a806d03d1)) (q (w 0x222c1c780730071 0x5741da813503d2 0x2741ab8a330386 0x2b8440a8a190676) (w 0x330407a85490c42 0x1f6c3dc8b5b1e32 0x320c0b4816f02e2 0x214c2d785b311da)))) (q (q (q (w 0x121431088e3087a 0x234c0cf88db10f2 0x219442688c91066 0x16643c68da7117a) (w 0x70e256886a826b 0x15444304135826a 0x29543b581ff0786 0x1d5c3aa89b30d82)) (q (w 0xa641d081cf157a 0x10f45c8886503d3 0x22f4464883311c6 0x4d62cc8ae9026a) (w 0x4d4469859915d1 0x4d43308b15026b 0x1a435d8524826b 0x173c279812e876b))) (q (q (w 0x188432b8a7d0a93 0x10242eb46bb8b56 0x1b343218769101a 0xc8c18a85af04de) (w 0xd9c4308cad0622 0x1ce437c877106ca 0x188414c88db0e7e 0x15b40b785270baf)) (q (w 0x5d463e4769887a 0x1e343b487da8f1b 0x1da64718833117a 0xc7c2eb8bd71905) (w 0x10f446d888902de 0x1d243c1848a8baf 0x1b6417184f3120a 0xb344ed8cb30da6)))))) (q (q (q (q (q (w 0x33041888a19046e 0x188414c819f02ea 0x205443282af09ca 0x74211bc8e31192) (w 0x28642ed81eb1226 0x18840ba80f51982 0x21342eb87db046e 0x15b4471859d0ed2)) (q (w 0x232440a88bd026a 0x10fc1da41359066 0x2e8a0e8c171052e 0x2aec21e829917a2) (w 0x1e6a11bc7711552 0x4d21dac16f02e2 0x255c1f0459d90fe 0x175e0b7831f06ce))) (q (q (w 0x4d609a865f0b39 0x28ac1e18b3d1b85 0x10f435c87030eda 0x19ae3cc866a8b3b) (w 0x46c08a80731e85 0x4d23b4c17b193e 0x2c5409a478395a6 0xb3209ac1350cc2)) (q (w 0x1abc0d286930626 0x39c77781d91ba6 0x1b7450b8bbf05ce 0x177a0ecc2af0dce) (w 0x9f42c184218842 0x196c3008901093e 0xe0461c45838cb2 0x130626084e88f1b)))) (q (q (q (w 0x50c09e83f50a5a 0x10f4689452d817e 0x1934308479991ae 0x230a3cdc91305f2) (w 0x2bc446b88df19d2 0x29e441684a91a8a 0x25642fd899a90a7 0x217a435c19f0702)) (q (w 0x214e42f810910a6 0x16842d2859f1251 0x244c62888de9227 0x22dc46b843d1016) (w 0x217c4298847180a 0x214e46688db1152 0x308a489cbdd05f1 0x351c46d49578676))) (q (q (w 0x15e44b288ee92b3 0x1274719839b038e 0x145c07e85a30b42 0x15e425488da8af3) (w 0x22a442f885312b2 0x214e4f084728af3 0xb94424c1c91091 0x1b7400182cc91df)) (q (w 0x14da4acc2af0dce 0x175a4b2c5091a1e 0xfbc2df45d78532 0x266e07a81168b7f) (w 0xb0417b82110c29 0x266c03b80710e62 0x5bc367421181ea 0x7fc1f282cc9337))))) (q (q (q (q (w 0x161402c81f087cb 0xe0c4c940598b0e 0x198462449db833a 0x2c562658cf495c3) (w 0x20fa4c7c98f0b59 0x2fea59ec83d003a 0xe045fd4bd191fe 0x312655f89009873)) (q (w 0x31f6606801d1b21 0x320e24b86050b19 0x33d620b80170771 0x1974687c41b0891) (w 0x2a662688a989a27 0x190a61ec6451879 0x163c2c24dd38c42 0xca463a4ddb8a8e))) (q (q (w 0x37763048d2c98eb 0x125a074cc5901d1 0x340a62cc37506ee 0x378e1af86f11216) (w 0x18043078c6d092d 0x378c1a186590cb6 0x12942d885030cc6 0x215c00e8854894b)) (q (w 0xa6e220829a98db 0x170e366875f0b85 0xb6221cc439175d 0x163c2b34baf8622) (w 0x351467488a09bc7 0x2bc444a8b91107a 0x18542c98823113a 0x43c49187309bd3)))) (q (q (q (w 0x29e45af800701f2 0x1e6f487f50b26 0x44416080730e61 0x1ea407a873b133a) (w 0x5a40b781710f96 0x32b43bb86f906ce 0x225466985cf0c9a 0x184467483210532)) (q (w 0x208c21e8b91107a 0x224c4d688a1000e 0x248e44e8de90962 0x208c674857d1141) (w 0x248c2c7860d112a 0x20f444e8de9000e 0x5ec05f40079722 0x187430d894a8afb))) (q (q (w 0x2d7e190835e9247 0x1ea265cccb91b85 0x174034811902f6 0x248444883a1149a) (w 0x321430481c71126 0x8444118b8f1282 0x84644e8007112e 0x1740348db70f51)) (q (w 0x27526f4c3a1149a 0x8843e5899b04a2 0x1dc0d78f390642 0x197c30687311142) (w 0x208c55c8ea103c6 0x2e3c30382c11bd2 0x2e4441e87f5038e 0x227400388971b9e)))))))) (q (q (q (q (q (q (w 0x250410884b11126 0x8461d08aea800f 0x123a003c0f5000d 0x266e48285811766) (w 0x16b24eac5931ae9 0xa9a2d6c86b0bee 0x8ac10d8f5300f2 0x8c40c98191002a)) (q (w 0x1ff437c8d768437 0xa746b384a50eee 0x46255cc321002a 0xd9c0b48aeb937e) (w 0xa1c2f387770df2 0x2ae43c08cf100f2 0x3c25484850b62 0x1e061908019002a))) (q (q (w 0x12a43c08daf1001 0xb3c0108d928f03 0x1b741d2820518ea 0x1ddc65c86e70d82) (w 0x1ff43bd8dc3039e 0xa644008c8515e2 0x1fbc3c0871319d2 0x2cdc3b982af1016)) (q (w 0xc8400c8015001e 0x1d042548d451032 0x1e0600c8015001e 0x45a55ccd211b71) (w 0x2ece007805d137e 0x1bd41b389bf1625 0x73c5d982051576 0xa644008af10ef6)))) (q (q (q (w 0x54007801919d2 0x30e43fa4bb38642 0x17bc3b688ff1a12 0x5425287fd087a) (w 0x33c2252c5b10642 0x20023fac287053a 0x15b4252821b0b2a 0x12145d987e10fea)) (q (w 0x2cdc3b988191022 0x12a46a28e9d0efe 0x129600a800f0032 0x129440285930b0d) (w 0x173c4088bb30fc2 0x1dcc40c877f0f02 0x64c59b8d451d3a 0x3c2548485032e))) (q (q (w 0x28e2252c019002a 0x18ac67488010b1e 0x20440cb81910456 0x386c60f8abc8323) (w 0x1e0657483968457 0x349451cc4f315f1 0x15dc2e78b5f1032 0x1d4c51286ef0742)) (q (w 0x386c37186e51212 0x3a743bf84a50ff2 0x6414c81cf102a 0x2be64088015001e) (w 0x273a4ecc65f13b1 0x31d40ce86c7185e 0x1fbc35b86d303fe 0xd1c0e782af1016))))) (q (q (q (q (w 0x196a59bc3a1068a 0x26cc2bb85cf1472 0x2d4251cc3a1120a 0x10f447484f51296) (w 0x17442f885f70ffa 0x28e42bb85750cc6 0xe8459b89051366 0xd1c1a289d91032)) (q (w 0x73c14c8af90686 0x15b440887ef0462 0x3a743bf84a50ff2 0x540078019102a) (w 0x1db42f98c769473 0x16c421e85ef091a 0x1ff43318d1895f3 0x1b4417185cf15f2))) (q (q (w 0xe8448289b316f2 0x186c4b146d18686 0x18c47778c550bce 0x1e2c36987430ed6) (w 0x206419085b10da2 0x8c41a1834513b2 0xabc2b688110fde 0x395c71d42318a86)) (q (w 0x10c462f8eef0c62 0x24244c6890b086e 0x16c437786f113fa 0x202c3f7832116be) (w 0x21fc3984631855e 0x18c440c801d0cbe 0x86c2ca87150462 0xb8451c87e10fea)))) (q (q (q (w 0x3a743bf84a50ff2 0x5400c856d1022 0x1dca10dc815001e 0x540ca821b171e) (w 0x1e720cac019001e 0x64e0cb8193002a 0x12bc3c1858f1275 0x64440c801d0e62)) (q (w 0x65440281930e26 0x12943fc8e9d0efe 0x540078019102a 0x562818812801f) (w 0xe620c8c5510c69 0x17142b441939a5a 0x190c2e28802832b 0x374004419789ce))) (q (q (w 0x3722004c2af01aa 0x86e0b284230852 0x57a118c0d51c91 0xe6624e8c710846) (w 0x370a252c4170771 0x1e345e945538aa6 0x16dc47d4631887a 0x8fc36c46d186fa)) (q (w 0x1364241423f8da6 0x1fd61fa85388fdf 0x1d1e3c887471871 0x24e2401c4c90a71) (w 0x3dc4d848058212 0x12a4445480b894e 0x3c1bb83750936 0x127a408c485137e)))))) (q (q (q (q (w 0xabc69a48138a2e 0x26c6041813c9277 0x294c19481a31d5d 0x294e5b981f29473) (w 0x1bf404989e30e61 0x30341b98377058e 0xf8c1eb83dd1022 0xdcc4f14093801e)) (q (w 0x37b257cc00f06ee 0x33244b44b37990a 0x8d25a8c5af0b62 0x31042c7871508a6) (w 0x24c5c8837506f2 0xdcc63e873d16a2 0x20446068af90e62 0x3c1f183d707ba))) (q (q (w 0x2dcc2f8820c96e7 0x31042c787150702 0xdd41b9837916a2 0x1cf460684530126) (w 0xf5c1f1881118fa 0x2be4398800f07ba 0x18344e8420d9722 0x173c554865b14e6)) (q (w 0x2bc57287270686 0xdd60e783a114ee 0x444784805d1011 0xdd407180e701ca) (w 0x13cc27b84f502ea 0x32146f6843d069a 0x2e443b984530dfa 0x1dec439896913e6)))) (q (q (w 0x24c3898c0d041a 0x2be463e83730e62 0xde41ee83e31022 0x1c621bac00f07ae) (w 0x39c0728f090e0e 0x1f7c32e470788a6 0x2bc57283430b9e 0x13cc27b84f50e0e)) (q (w 0x114c1b486fd069a 0x2e443b983a1039e 0x8343bd80930e26 0x20446068af90e62) (w 0x3c1f183dd07ae 0xf5c1ee8b3706ea 0x1c4a049c00f07c6 0xaf83ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,93702598165064096694992915),(3,136903426236500),(4,6287759928510883833112947195027462),(7,163),(8,119860593524869),(10,139104194666711),(11,119860593524871),(13,119860593524883),(14,16979255381),(18,7261949488229886841417075192561680),(19,10773348923201055662093),(22,98966181019700),(31,959364587702108307),(34,1612345298024325127),(44,71939646596776408078729384),(73,9187293780513253261425),(87,44130736737879149804953640),(88,1121523314164293729),(98,124824616366432827151122451),(100,279807395833728110513388732462),(101,100067639189659),(102,117661972979867),(111,563012082606973010),(116,846779399838072838405339791364),(117,402913099930017104501879787373371544715268),(127,115461003124883),(129,972895730301067411),(130,1040435979809603719),(134,8523373147638839214241),(146,8080619758073603604627),(151,34156213124710336557350944),(154,1139536064345866327),(155,8560329677933764706449),(160,74961518311344329976971421),(167,1004423673720004748),(172,208915598770267),(195,1040455773099253903),(196,7674633757517434462344),(197,9445746396616225054880),(198,108313439338637),(199,202863922249760),(200,14020088501502648746021),(201,8412688192243150397572),(202,9335083949870273822884),(203,9335178513916435366045),(208,13134536697925339521029),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(224,810742502202318980),(225,139103523578069),(226,1026915284316102788),(229,2150190453584585897409895756611588),(232,436900843653201937),(235,92915846799445),(236,589386673847065438610858651662851745628200),(237,10847144912193109417990),(244,34155954888303854842470441),(248,819750800968704134),(249,1035923583082487942),(250,1035927981531652230),(252,792375319181330021054232731685),(254,23623114769),(263,120410953269398),(264,34155954870293305093259286),(267,619041958920248408357850939528),(269,8191322756459131043990),(275,4095654600562530762796),(277,31133566489226846711226409),(279,122060287959238),(280,14647097636781151133702),(282,4612235516962333696082),(283,15680241424942858838024),(284,102266259734690),(286,11807303344999421444116),(287,11400551763843150684201),(290,8191340761509778399382),(293,97318457376933),(303,136904701681871),(305,1657386790648406055),(313,860289795288826018),(319,8191345249716041629846),(321,125906363785349),(324,1441182120482775072),(325,14610330271413866733609),(327,1441176622521909277),(333,7464738912279247193432722392817681),(335,18610368442077862137924355328336510980),(340,8412526031313100775445),(341,15034097808),(345,487301963791026689956416772804038889930793),(354,837769598330101906),(374,136903493075080),(376,105014636109975),(381,103374595022295088895549462),(387,9187550532977523704007),(388,549711270947254737214635131022),(389,14430150852),(390,124258908332187),(397,208915598368797),(407,851279847053607069),(408,16980074677),(409,10134519862),(415,1044928031409627173),(421,12282405026),(422,4169428084752600719442),(423,105015441514642),(436,80273342496835),(437,761198506106298407),(438,188022797295683),(439,896320791733649543),(440,224307217989731),(441,887298196832829572),(443,950348591616016516),(444,124804368744580),(452,1035890043883544624),(453,99143871148965503710101574),(458,125358554316997),(459,116561924366468),(460,549710667369788644338594611334),(469,12027736550504854511622),(474,85771571437601),(475,4612194980714644938793),(476,126457663250566),(477,589328980125787105439928926342),(478,1585320401457176645),(479,11363649242107861958661),(489,15053020595190753755202),(491,923326993851793540),(493,1843415),(494,932334193106534532),(496,11363649245956354228265),(497,986377388634980484),(498,3434717672510510550702773716087641512719187972),(499,65894242622850078675615876),(501,32039670540121858879045636),(518,1657386791655301168),(519,1657386792527716400),(520,116561924366471),(528,131407076188334),(530,140754468593854),(540,13577312605488041173069),(550,125358822826131),(551,139104932700348),(563,9224371956933029240979),(564,981902380739747986),(568,15238127624041353854998),(573,9445872495206566863053),(584,12618126940854385426454),(586,14966907031),(594,126457864577158),(603,1531276106215890964),(604,89162190343223924555874370),(608,9298167940976408625307),(610,1333091880732508167),(623,1139529467276009619),(630,1135030266232471708),(632,1585320401456857105),(636,71946493676245762537683182017566621702),(637,32040039506532928642973762),(643,1918587496001439842308),(657,12986944728737794727953),(660,186922815889476),(661,99517480640669),(662,41875083675052245073449619288335941768),(674,16913375373),(676,72241545478791057224630304),(678,8412688174648816631958),(681,4169459609947844509728),(683,34155733378734739530481672),(685,633901773896644844117984641221),(686,12654930343813439741990),(687,128106796458149),(688,8744788123567508594866),(695,89464606292576719952224264),(696,1612349146651181143),(700,7181353014),(702,936845489248239752),(704,15237506057473788264470),(705,9445732883066818846870),(718,69124541577017122564941085918351458345),(723,508960088233738272),(724,126457663250575),(725,860240860510814240),(726,12544240880417660805140),(735,13429734148748914237484),(736,13429788193594314162220),(737,307042076882518952194490089516),(741,1139547610224754860),(742,138554371571884),(746,1648379043718479918),(747,34155881083294467783729181),(751,131407076245678),(752,6247616059698610531864942471454761),(766,16711868576),(779,4612194980717195337781),(783,62128917037073),(785,1139532766214004893),(792,4612194980717128302677),(795,8191286718314249896081),(802,1819512527802261548),(818,9335083949870810767524),(820,3099179116718851145732),(821,30527885972708529082277920),(822,1769950938648330244),(823,1787965337157812228),(824,562996686692458516),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,945855437886111891),(829,1878069768117198868),(830,1153060604975915181),(831,881501563282706316697627066372),(832,176479200354336),(833,1445717610041311280),(834,562996686692442132),(835,1193490186344906756),(837,15100969012),(838,3318031),(839,3481873),(840,3514641),(841,1769972931565568044),(842,1540282755446136851),(843,999912927468421255),(844,3318037),(845,3350805),(846,2629943),(847,945856537599066259),(848,3514653),(849,3547421),(852,3252517),(854,37783101282035263871696964),(856,3252519),(858,3350823),(861,77380587016797653790228512),(862,118761685950660),(864,3547433),(865,591805464999363113123472277638),(866,14499618272979467206722),(867,1783483730447679532),(868,14942340130748496445506),(869,1819512527466643500),(870,1842030525603495980),(871,4612194980717128024096),(872,14021056788619625930829),(874,4611965271844411719712),(875,1391681010038964244),(878,3547445),(879,4169419054460850004009),(883,3547447),(885,119687567288493311217205314),(886,1387177408666705956),(892,3547457),(893,3252549),(894,80273342496875),(898,136354543165644),(899,153825243944840627208798966500423153033239),(900,1481740908830965798),(902,15385134050509878386741),(903,1896082519909613618),(904,14610298737421724516418),(905,756685010740740136),(906,1026900988382969956),(909,262474421489161483201370275844),(911,4169401036213244305413),(913,1044962122310688903),(916,255041945254946268964603609110),(918,32040076422541273222185026),(919,100616992293026),(920,954843394345042004),(925,12752183474),(926,1134987379439861884),(928,80273342496880),(930,1878060425020088388),(931,1715930838569099349),(932,3481957),(935,1121514519011123350),(937,3481959),(942,2271899778577775274351287710793772),(946,963850593599782998),(948,14496702576),(952,3481969),(953,819735405523927094),(956,15237573608719084118071),(957,1035908187637710950),(958,1008886589873487968),(959,810728206269186100),(960,1121523864255897732),(961,9335174022962869502039),(962,76171514145718916993065096),(963,1031448572636463213),(964,940903648830014760769888952380),(966,1878069771674361941),(967,13134568224770857803817),(972,24696938593),(973,75264192600692998607782038),(974,75264155684703894810968198),(975,51177427936563469212387987540404125700),(979,51177427936563469212387987541813526534),(986,855770250930708622),(990,4612235510914549547037),(991,810740847498403892),(996,1026920232789541001),(1003,262463237744567271133242507268),(1007,16845807772),(1009,1035946675980648595),(1011,13134545706772720951337),(1013,31133455808773400576704534),(1014,136354073264332),(1015,1013428677709955229),(1016,887309742778802308),(1017,307042076661112988414421516332),(1018,77379554490087315038904480),(1019,563017030140674077),(1021,3579091735399373602836),(1023,68727060406304),(1025,77379554490088964776173728),(1026,549710363957796167558135783569),(1027,30527590802285351592599560),(1028,382851053672497160),(1029,15101255878),(1030,1139547059999383758),(1031,454911396825137160),(1032,118207298977924),(1033,118211594469526),(1035,11437445226701466705942),(1040,8560329705973257527465),(1047,117110270566547),(1053,1544768760739938326),(1060,2150098843603716459575852614696964),(1064,1491011),(1065,12545173125540996358164),(1072,1657386792527724585),(1077,3726683702385613021204),(1079,9445872501804441993429),(1081,463926292795531305),(1083,125906229469331),(1084,67),(1085,824256599887724694),(1086,1062977070777794597),(1087,17181909205),(1088,1657393389933207569),(1089,1035926876180766772),(1091,119998505593084561081163780),(1093,136349240836228),(1095,99517749076101),(1101,1441214007326769193),(1109,309522188201359284755134529580),(1116,118757793079432),(1122,1711436585125765173),(1127,13429788191944442781740),(1132,3984951637365066670150),(1134,118757793079431),(1136,1657386792661942317),(1140,1540287703718486098),(1141,12618036870511105556559),(1142,76473782579684614330622005),(1143,421967748591700400767235875257951832915972),(1144,99517413433477),(1145,76472675419212386325897349),(1146,1117016417277452433),(1147,1540282755446382614),(1148,779213455983091866),(1149,14021056788619290386500),(1150,563012082606972964),(1151,3416421),(1152,1130507972356915350),(1153,972895731106570438),(1154,3383639),(1155,1116972981668618372),(1156,3383607),(1157,3416445),(1158,4612194978516762591264),(1159,4612235516962065334352),(1160,131401304367238),(1161,8486430124843791212694),(1162,140753462083795),(1163,120960977666261),(1164,138003475005653),(1165,9445872506202152960213),(1166,139104060448981),(1167,186922815889428),(1168,14497276114),(1169,37783470270965980770877486),(1170,1135012121605980316),(1171,3121521),(1172,4612235519711716933712),(1173,981885336094474395),(1174,13208377720165559361615),(1175,62129655521297),(1176,3121473),(1177,936835043887792261),(1178,3210102794234831904775),(1179,2892119),(1180,549700692145365843807141281937),(1181,4611965271844411670550),(1182,4612235490570833117220),(1183,1616848896913981462),(1184,12282282134),(1185,28412966863738020437475350),(1186,1603468391099310116),(1187,12282380438),(1188,3416405),(1189,309519165997544756919495245870),(1190,3579091736498885148704),(1191,3514721),(1192,2892097),(1193,4169401061503286976544),(1194,382851051860410397),(1195,1139547610761502877),(1196,589386673542727774707744133008072867201028),(1197,3449173),(1198,122113314206249756458745885),(1199,193521630584926),(1200,59157582676319694354885823030234365956),(1201,279808000370424893023302664236),(1202,68010194893606654997430422),(1203,855770251199168654),(1204,1026940575633997924),(1205,10537320584),(1206,999885439275024526),(1207,1860020734655873062),(1208,3023207),(1209,77380403112365700767121565),(1210,1607847196626649136),(1211,262470492037476332793191841836),(1212,12617949331),(1213,14765711573),(1214,810727104273874977),(1215,37783101282034714451509280),(1216,100617462030469),(1217,9445872513899069612189),(1218,118757793005703),(1219,125358352932996),(1220,12617965749),(1221,262474118076930293647676858374),(1222,3416373),(1223,1391667815899611156),(1224,3579078225700204052500),(1225,25692699239112873404039188),(1226,3800421137435417001991),(1227,105014635184168),(1228,139104932896937),(1229,124831036734132739109339158),(1230,10537279623),(1231,29319919505398867809271830),(1232,1026903737162039396),(1233,105015642783906),(1234,2213848007116409045024),(1235,3579051200253008281620),(1236,3514709),(1237,1391659019605147668),(1238,16980582632),(1239,75264155684703895750516887),(1240,6936754982421794078865),(1241,3383655),(1242,2941285),(1243,116010759012502),(1244,9335052421375286984858),(1245,123321871081973514708115509),(1246,140752589619408),(1247,10134519894),(1248,116558367064148),(1249,279803768539737900817683030033),(1250,29319919505397767626555414),(1251,4612172463818771234852),(1252,2287643989510319243286),(1253,1445688469291941908),(1254,53198639728292136364343429),(1255,31133049903827740552118294),(1256,14496825353),(1257,12581143367518601535526),(1258,9187518980837935972488),(1259,140754200305877),(1260,1139547610358988974),(1261,25692699171557229121929221),(1262,1121523316177813670),(1263,98966516506685),(1264,1387154318989631508),(1265,136903493566660),(1266,3449161),(1267,3579091732649654616072),(1268,436893149017931784),(1269,8818579617206003564698),(1270,140754468847838),(1271,1657386792527863849),(1272,138550612820022),(1273,9298203974172413624516),(1274,9298226493817871474821),(1275,1139514621721690274),(1276,3449129),(1277,1657386792527863825),(1278,4169450593402741030960),(1279,229256563998780),(1280,194072191909948),(1281,4612235510913610252320),(1282,76170886956420413016080517),(1283,1387141674270367780),(1284,11990861078954968186946),(1285,1603349094557589540),(1286,12282405028),(1287,2793801),(1288,6288121451134050686827150770102322),(1289,139102919516317),(1290,37783101282035265012547652),(1291,1396149973036736550),(1292,1139514621251829917),(1293,13134536681430517702697),(1294,4612194980716322881606),(1295,1126024165750956215),(1296,202866405654608),(1297,140754468847806),(1298,3514711),(1299,69521204589670402503213206),(1300,8560320698774472663204),(1301,10920927384338698674214),(1302,824253301151514774),(1303,1531270608053510173),(1304,4612172460518827065376),(1305,16778911919),(1306,436900845062684704),(1307,1387177408264028180),(1308,114859316620751259287593005),(1309,1540282755446382662),(1310,2287666510258040504352),(1311,2287666510258040471572),(1312,815247201072857245),(1313,8117414164280642871441),(1314,4612235510914549776416),(1315,69823804902881143901438114),(1316,138000387637410),(1317,1333127614860410888),(1318,4169401048307872350216),(1319,1031444175731146949),(1320,1711436586065731629),(1321,569519520206528565907847037062),(1322,3514697),(1323,2695465),(1324,2951794330158475034632),(1325,186923755413524),(1326,186923755413586),(1327,3121493),(1328,14021056788617746677780),(1329,999901932352151702),(1330,16712007905),(1331,1013431426018943123),(1332,1121523315976298665),(1333,7859263343234412232836),(1334,436893149018226720),(1335,103366375415972),(1336,53171412006152339592386521243599503389),(1337,1477242806694625288),(1338,139100368904339),(1339,1540287703248683030),(1340,1121523313090568342),(1341,562996686222671901),(1342,140754468716734),(1343,1612356293946564646),(1344,93700975464149376611794982),(1345,15906668685),(1346,1878069769795043388),(1347,3023201),(1348,4169450602749797728288),(1349,2582850441485029261320),(1350,508960088904695816),(1351,4169419077552741859360),(1352,1477236208819634246),(1353,8486006732595835609110),(1354,141303955292272),(1355,130868175544350745624223752),(1356,14698586269),(1357,8560320698774472466596),(1358,4169401056556021448724),(1359,4612172462718186045500),(1360,4169419077552741957661),(1361,10920981453922841731110),(1362,1603343596529541197),(1363,12148162733),(1364,3481929),(1365,67404108418090684514402440),(1366,8117414157133615865989),(1367,9224227824150620029085),(1368,1153060607727411364),(1369,139102516584605),(1370,8302007728900404797638),(1371,1873523836016967716),(1372,1391667816772050980),(1373,3481897),(1374,13208332683068834242601),(1375,113260906021007),(1376,137454927200439),(1377,136354811273397),(1378,9445746394417134698656),(1379,15973703870),(1380,186930197864530),(1381,117661570228358),(1382,140754267414711),(1383,8560320698775009263749),(1384,1540278906014556182),(1385,139104932864213),(1386,31133566489222998084861974),(1387,1711436586065690677),(1388,10920927384338228887560),(1389,15973728443),(1390,1927609364018274324),(1391,1031445275444158597),(1392,1139537164663242958),(1393,1031441426817859781),(1395,109413689344135),(1396,16712007893),(1397,972865489570136150),(1398,176478126473248),(1399,436893148481191968),(1400,136904701681880),(1401,3984951637364395507720),(1402,8117414164280978440349),(1403,16712007895),(1405,14496628769),(1406,29319661241973535297241117),(1407,4169401048307872350215),(1408,7674566190327676371077),(1409,9335043388883439165585),(1410,12282232968),(1411,7674732831760427630725),(1412,508966136084504593),(1413,14020088513050473963580),(1414,14496800918),(1415,990912327162527901),(1416,7010483410271739207822),(1417,14496743457),(1418,9445872500154973249752),(1419,138003474981060),(1420,1711436586065731685),(1421,69521019978091384634785926),(1422,436882151955496977),(1423,1153045214430691485),(1424,562997787881807901),(1425,10738647049),(1426,10737606665),(1427,1135011022027194523),(1428,9445854485198653915232),(1429,463918596079403028),(1430,436893148346974240),(1431,1441184868859117585),(1432,972877037261029509),(1433,33551602663459632861003820),(1434,136904701567145),(1435,1121516167808778336),(1436,1071983720074371111),(1437,1040455769877504071),(1438,1139528367697461300),(1439,2251609940124482371108504976416812),(1440,1040435979809603759),(1441,435580207154399965940830382027568541188128),(1442,1126024166355148978),(1443,103366240837765),(1444,66497856838297223435649181),(1445,92368641335345),(1446,1035945576267300947),(1447,117655261208647),(1449,9445804949457486725286),(1450,124807187701924),(1451,1477242804748034056),(1452,15235195044),(1453,1126026365579485344),(1454,1040432131183132807),(1455,1441220604396478512),(1456,1333091880732508177),(1457,1135011021691650204),(1458,125906229543045),(1459,972865490509766789),(1460,7674566190327542120583),(1461,11437373169107428777991),(1462,1013428677844287638),(1463,9664077865),(1464,1157548814125170824),(1466,8117540287060575830148),(1467,8117414159882596360325),(1468,1612345298226176038),(1469,88517128986677),(1470,1134986279256465449),(1471,6494006103054195196039),(1472,1139534415280120018),(1473,9150657041529354633318),(1474,972894631594369157),(1475,972894631594557573),(1476,37783101282015471320039456),(1477,14497013920),(1478,238057085599776),(1479,1499314),(1480,1499317),(1481,1153043562075881634),(1482,1135032458745126981),(1483,202868284817468),(1484,563012082606768145),(1485,6752265018737953939496),(1486,7047444454062500708488),(1487,37783101282034712773468192),(1488,193520556679200),(1489,1477242806694608904),(1490,436893148883714056),(1491,15385431333716292706372),(1492,2150158270771006118239079124811820),(1493,11363649245956488470569),(1494,123314603042287727034376258),(1495,12148162621),(1496,815247201609728157),(1498,1441214007192395808),(1499,11363649242107862032389),(1500,1396163716931960851),(1501,118209647976595),(1502,1648378493358686247),(1503,1396163717401862163),(1504,136354408882380),(1505,3456759802611396243639982158753626492445540356),(1506,137454927142975),(1507,235851754373152),(1508,8191210140627239051399),(1509,140752387432511),(1510,13208332681418425950249),(1511,1008885487810977801),(1512,1878060425154437188),(1514,8191250689517230932103),(1515,1585329197751574560),(1516,14315123789751604518916),(1517,13134644792563942072388),(1518,126457663250599),(1519,1878069771674361892),(1520,68916889244808477129572509),(1521,25502392427),(1522,208915598377019),(1523,136353871487108),(1524,229254953082962),(1525,1540353673946251286),(1526,118780872923779590154469442),(1527,1139542110049312935),(1528,122113314174696520581120029),(1529,11437229051170506792998),(1530,136903963369685),(1531,1711543788650209312),(1532,25502392379),(1533,1603340847884836932),(1534,114861087508179586625601596),(1535,108312969494662),(1536,569517103203430547493825347719),(1537,9298285049410932687038),(1538,16711950551),(1539,162730472669201),(1540,76170591758970140204089500),(1541,1819512527466668073),(1542,981902380337037398),(1543,130857119236286),(1544,186923084324932),(1545,1139547059999326365),(1546,4612194980717195198517),(1547,1026939476592181380),(1548,1044962120431952038),(1549,13135613059885548732452),(1550,8412697201091874013390),(1552,7010614031154278482062),(1553,139104932954300),(1554,126039851868826056583192644),(1555,13577366650332836921392),(1556,1126021966526472382),(1557,1657454962584330281),(1558,3579091732649117876241),(1559,14647106643980540108804),(1560,16845807780),(1561,70126220933327874010955926),(1562,140753461821563),(1563,15385399777732575535172),(1564,1603340847884836949),(1565,1878060425020194884),(1566,1000287590490664064107285938198),(1567,1157556511042060466),(1568,70126220951332925597876358),(1569,1589797059492626440),(1570,3579091735399373209620),(1571,1153058958997176526),(1572,75867696095160893629923471),(1573,69823657410009289765077124),(1574,8117490733720645378193),(1575,140754267521199),(1576,1139547607204798626),(1577,6493974569610130817159),(1578,1603350193599430733),(1579,136904164704447),(1580,67103352950414751847989380),(1581,123705595445384),(1582,103915728519336),(1583,1396172513025081391),(1584,11437445226701466550279),(1585,59487618042913527563070806783777407042),(1586,1126021966526398639),(1587,120411020517574),(1588,14610298722576773791788),(1589,1121527164670107874),(1590,1139528367697477686),(1591,17181909207),(1593,122113314206249756794478624),(1594,11363757328498919055401),(1596,16711950552),(1597,92369111253032),(1599,1139534415280120004),(1600,117661771554950),(1601,71939609662750368669941926),(1602,2040033),(1603,118759538180231),(1604,1540298698834763798),(1605,87970997739655),(1606,3579091736498884837398),(1607,3800466180030908219424),(1608,999917878962176183),(1609,4612122919273859874848),(1610,118757994406021),(1611,972895730301067430),(1612,12101573074643205824517),(1613,463926293265309781),(1614,9664471121),(1615,14496702599),(1616,1612350795918622799),(1617,202866405539872),(1618,4169459609949052469280),(1619,118757323317381),(1620,1049447026616762533),(1621,14496825479),(1622,1657386792661942313),(1623,77380034145969475148890263),(1624,14497276064),(1625,137454457438383),(1626,1026920232789540996),(1627,9335178527112722612397),(1628,34156213151733582917926950),(1629,3579060210201847570461),(1630,9187550532977523703905),(1631,228702579818544),(1632,76473782489599975722582173),(1633,114861161295153130604298278),(1634,37782732315622545310580774),(1635,87970997739653),(1636,1121526065091354820),(1637,450660955346235410771977764998),(1638,972895731307823254),(1639,9187519006128649724039),(1640,1585320401457242144),(1641,1121527164602982497),(1642,140754200355045),(1643,100066363097104),(1644,3800484189481279455252),(1645,3726679203735935795280),(1646,1860034480363323414),(1647,1603340847884836900),(1648,436899197472735254),(1649,940942028867029695485570416676),(1650,1126026915805282482),(1651,1387141674270367764),(1652,563012082606710825),(1653,1477242804748230673),(1654,837766848812695697),(1655,108314513285254),(1657,262474118076966323544475885574),(1658,1035947775090065607),(1659,123155436830816),(1660,193520556818461),(1661,446468079699696563647250194224706793029698),(1662,1153043562142892182),(1663,123709823819986),(1664,136903627808964),(1665,208915598770229),(1666,8301967182757513920662),(1667,125906699329705),(1668,1761493),(1669,1477234008655208465),(1670,1153052361591742654),(1671,131406673617100),(1672,11363577188362316300317),(1673,9224380965231124906174),(1674,1040455772629680294),(1675,1540353673946349590),(1676,140753462108350),(1677,9335178530960543547549),(1678,14496800904),(1679,479170744036687511012086748975742580949021),(1680,2924853),(1681,972895731106570390),(1683,76170886956420412948971652),(1684,11342626961),(1685,139104932839614),(1686,118761551708365),(1687,118760477556869),(1688,12101573072442370629649),(1689,2287666511357552099350),(1691,1612420065151172678),(1692,1441205211233591313),(1693,8560320698775747829966),(1694,1013428677710028996),(1695,124825649622825273462874167),(1696,999919528296767623),(1697,999917878962151559),(1698,16980582616),(1699,16980582615),(1700,1121518367436087431),(1701,1914091971422199856),(1702,98967322140813),(1703,1130540411641463015),(1704,8191322758109539254407),(1705,120411020501147),(1706,120960776315027),(1707,215421516141055859897210675204),(1708,1040457421158785193),(1709,118757993406473),(1710,1013430877135978650),(1711,140751515803838),(1712,8302034751047790600349),(1713,1441205211233746973),(1714,118761685516424),(1715,202317723713553),(1716,138554371571901),(1717,136904701575337),(1718,508960090515554321),(1719,1396198901304148006),(1720,2695489),(1721,999919528296767638),(1724,3099179117818564100100),(1725,1950120765085261856),(1726,139103120580719),(1727,123709554925718),(1728,137454927077566),(1729,12282380454),(1730,9482671416006134800534),(1731,15101264022),(1732,118760477474949),(1733,193524851810384),(1734,16980582613),(1735,1441220604396478496),(1736,981901280825409620),(1737,421967749342159458715783104809592705564676),(1738,8707894651364685815941),(1739,972894629648474259),(1740,1153058409375604949),(1741,71335183677961894102401192),(1742,1000366777087442415700165476396),(1743,1040457421293019305),(1744,15089819494550180372486),(1745,999917878961823879),(1746,77380587633858430155210914),(1747,139104932921557),(1748,9150593984538441154710),(1749,1013431976379072695),(1750,8449626711987856973988),(1751,136904567357609),(1752,1878069767647412269),(1753,16040902799),(1754,138551150149807),(1755,10067517576),(1756,1603336999258464292),(1757,139103322169557),(1758,14161453220),(1759,999917878961578119),(1760,3578947602616963858461),(1761,1657386792662081584),(1762,124809335447748),(1763,70126147164364328347664516),(1765,14564368470),(1766,30528513261094473547677716),(1767,136903760986196),(1768,136903761199188),(1769,139104060407996),(1770,262463237929061735117369688068),(1771,1076464776828543126),(1772,8781695141205171814550),(1773,1121527164602982598),(1774,118761551667379),(1775,1134986279256858705),(1776,2150158272886700134584118252052486),(1777,9187519006130528878756),(1778,51177306242105847302383458256748167174),(1779,9445872513899338244253),(1781,837764099563708551),(1785,1477234009930588228),(1786,11363649242107862130708),(1787,1135000024628928636),(1788,8264704350507080786002),(1789,1067474069577007261),(1790,116010960257179),(1791,999917878961766535),(1792,549710667369995814319500083332),(1793,8707908163811694452869),(1794,28412966863738020437499911),(1796,9224444015624163000482),(1800,4612194980716322660393),(1801,117661570228361),(1802,10920927384338698674184),(1803,186922681139205),(1805,11437445230550093045801),(1808,1477237308465479748),(1809,13577366650333441073200),(1810,10920927384338698674193),(1812,8191336262859966857351),(1813,8191336257911895941255),(1814,819750800968704151),(1815,11807069266133645754416),(1816,3984951637365066612804),(1817,8191327264456335212694),(1818,229256563998773),(1819,1878104410854039637),(1820,1603336999258267693),(1822,1950287892530503709),(1823,3136189716049103593478),(1824,11342602385),(1827,1860043277261791270),(1832,208915598884893),(1837,235852022849618),(1838,1657386792527724561),(1839,12819202210),(1840,1441184869329002535),(1841,208915598762037),(1842,140754468790447),(1843,12282405014),(1844,208915598770235),(1846,1333091880732368901),(1847,227056332455986),(1848,1387137825308483604),(1851,11806186453391546572823),(1852,208915598770227),(1853,9224371949784257527958),(1857,13208364209364596613161),(1859,138548599619708),(1860,6937267458483606772770989592977412),(1861,32039855025580842439712786),(1862,981897982156111924),(1866,981897982156128310),(1867,1135026966690889852),(1869,463926292795531286),(1871,9445872503451293073565),(1873,17181687991),(1874,981897982156013608),(1875,8744603462786767626394),(1877,886453927976544622506294968343),(1878,7231862353554427674757),(1880,435612606965043339685143058709363996901382),(1881,1819512527668027438),(1882,756690507694317608),(1883,14020912673427993042980),(1884,13577312604387119980577),(1885,1540278906819895303),(1887,139104932913321),(1893,9445732859425439613078),(1894,10805313564),(1895,10804756496),(1897,92369781587996),(1898,13134644792563807584292),(1900,1004415980292866088),(1901,6494042131851214160008),(1902,6936754982421794078853),(1903,139104932913381),(1905,591804860204249767501827850386),(1906,14315123785353289572356),(1907,7305698876042572267655),(1909,3023169),(1910,123160269258848),(1911,1387164214124494893),(1915,110628149976019908373700661),(1917,76472675441738631538278557),(1918,10847144917140509089798),(1920,981897979001675909),(1921,591805464999363113123472277637),(1922,11342708871),(1923,196269604249682),(1924,32039855016569794759639046),(1925,999920074294010003),(1927,1499302),(1928,82472499675164),(1929,5534635764444450693141),(1930,549700692219197857197966205078),(1931,140754200354985),(1932,16644825292),(1934,16644235396),(1937,119989687923298944350830596),(1938,139100368961693),(1940,8191210140627708829838),(1941,13208377720165357772847),(1944,815249950523097250),(1945,16711024736),(1946,486444291670581330),(1948,92919269867653),(1949,1117011465582215300),(1955,382851051994652701),(1956,9224407986827613700246),(1957,7464206540632769634495988763213872),(1958,1116979029653635204),(1959,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8360e085cd0ad1 0x37ec2b4825315e9 0xf5c1ee8b3686eb 0x2b0238cc00f07c6) (w 0x177c0f983551202 0x83438382290ee6 0xde44f985950e26 0x24c1b983690dfa)) (q (w 0x13cc1d0856d01c6 0x741a684f509ee 0xf744088c0d08a6 0x1c6400783e307ae) (w 0xe042a186ac8ee7 0x1c6421e87730e2a 0x303400e873d0742 0xf8c1eb83dd1022))) (q (q (w 0x10f450e46ad801e 0x1bf467480ae8e33 0x2044606801d0e7a 0x3c1f183d707ba) (w 0x1dce049877f015f 0x1dcc4b4858f13e5 0xdcc1bc86ad0ef6 0xf744088c0d003a)) (q (w 0x1ab600783e307ae 0xace23a82b3059d 0xf940cc87871a05 0xc8414c82b301ba) (w 0x1b744a4890b0ea6 0x1cac39287270d82 0x8341d08a770476 0x163c2ca877b0e26)))) (q (q (q (w 0xda437e837913e6 0x24c3bf845306e6 0x2044606801d0e7a 0x3c1f183d707ba) (w 0x2bc38a420d8d5a 0x24e049877f041a 0x278a057c59315d1 0xdcc049873106ee)) (q (w 0x12b43f74093801e 0x24e049888a841b 0xace284817d0d2d 0x114c2378a0f1c41) (w 0xde63308b1486d3 0xf5e2f985f11e69 0xf8e605864506c9 0x1d921f2c3d70c5d))) (q (q (w 0x1d92284c0ef01f2 0x1d92317c07300da 0x2ed2356c07100ee 0x11fa37ec6351262) (w 0xb7c2afcd2d0abe 0x1dce4858eb68e63 0xb4e36b868505a5 0x1dca36bc171165d)) (q (w 0x17c43194773931a 0x1425c86948ef7 0xff42ad860e8973 0x11f4241891b0c02) (w 0x183e2d988d88ab7 0x1fbe4a488ff1835 0x12a430a8215022d 0x236639886149023))))) (q (q (q (q (w 0x64e257819313c5 0x370a48dc67517e1 0xdc2414a0f8532 0x2fc20e80b4943b) (w 0x2bd60cc8a0695cb 0x28f257cc29903fd 0xe844e74a3d8642 0x2dc450e4b15839e)) (q (w 0xa645af4b2f805e 0xa4e1498644966f 0x24de53b89370a4d 0x271627b842f1389) (w 0x1e4c16685f51615 0x337c3a687490dba 0x13440084b518b62 0xeb455a4b7189c6))) (q (q (w 0x2dce20a85d4956b 0xcb619685b90c69 0x50a5d9c1751e15 0x44a593c13f164e) (w 0x2f4e02e81fb1ade 0x2fc6193816b06cd 0x11f2606c5471bc5 0x8fc1f04c1b89a2)) (q (w 0xe4c756423f855e 0x31c62578114983f 0x31de39f8e3d0e69 0xc1e2a383071bb5) (w 0x22fa63ec8f90381 0x12bc63ccd4518f2 0x11fc2998d2e99bf 0xc45354cf188fa)))) (q (q (q (w 0x834655811b08fa 0xb6a535c18109b2 0x32ac1b980c70abe 0x11f423f8533022a) (w 0x32a42998482818f 0xddc55382db1956 0x31e063860908c2 0x31c5978dbd19e1)) (q (w 0xf541ef84ee818f 0x10641fa8e8c86e7 0xe3469e45338976 0x277e4ef8b96965f) (w 0x2e5e34986a502e5 0xf1a678c1850235 0x2b2c6204d2593ca 0x34d6034880e9a5f))) (q (q (w 0x8d622983d70469 0x1e8a1ebc0691749 0x35be4998d3d925e 0x2b2c211841706e6) (w 0x16c464288410016 0x212c2c78843109e 0x19742138d6e9aeb 0x3214420858d05e2)) (q (w 0xbc42998d12884f 0xdcc2ec858d084e 0x34f2213cc8507aa 0x19740ab81471602) (w 0x3214420858d05e2 0x173c4ef85e48a67 0x138c20183f50a66 0x16c46ba84271d1a)))))) (q (q (q (q (q (w 0x181422f8783109e 0x340423f883f0c02 0x210c01684af1ad6 0x2ba4425843d0b1e) (w 0x30ea213cc851082 0x1794494876d0be2 0x12ec10b45338b62 0xe3c60e8449097e)) (q (w 0xb423c80350062 0x206c2d88b090f46 0x1e0c42785330b9e 0x109c1bd84af1ad6) (w 0x212c6428841087a 0x85e574858f1086 0xc410b88b906e5 0x16c458487a3005a))) (q (q (w 0x20fc3c1884f1036 0x109c1bd84af1ad6 0x163c421884b190a 0x1c0210bc0f715d2) (w 0x16341cd83c319ba 0x3a342ec8d8105e2 0x117c41f837b071e 0x120c30084510c0a)) (q (w 0x10f410b847d17ea 0x21046b5802d1096 0x85e25780e3190a 0x213a178c17b0235) (w 0x351c59e44279b1a 0x2972213c84f084e 0x253c3a544798bf6 0x1e0e2c78ae8897f)))) (q (q (q (w 0x312c083810118b1 0x277e64288409253 0x6dc2b289f50acd 0x2cf661786ea93eb) (w 0xc32500ca010a3d 0xad4424430d819a 0x2fd621e85e4856b 0x4f2148c2910bdd)) (q (w 0xb0c0674c1d8242 0x319c6a083b89877 0x319e07b8d7298b3 0x240a4f5c9eb0cb9) (w 0x240e20d8417122a 0x206a48ac1d71035 0x12a463347bf8f7e 0x337637d838a98cf))) (q (q (w 0x148a343c68700d5 0x11463045238886 0x1824177849e808b 0x2b862818ae085df) (w 0x11d2045c08b080d 0x6ae0d583830052 0x2da2630c37d08dd 0x1041d54d1380da)) (q (w 0x20121d5c3c3079a 0x2f443b6480582ee 0x2c625e8c8810b62 0x23fc0c88e391156) (w 0x26405d48ab9216 0x369414089ec9633 0x14da140c6210cb2 0x41c6a849ed8306))))) (q (q (q (q (w 0xfe42018536820f 0x36c4f08a2e8807 0x1cd44a4873f0dba 0x23fc4858bfc93c3) (w 0x16c42f2876d1a7b 0xd41ff83969aa3 0xc0c12682729adf 0x318e2b68c6284e7)) (q (w 0x8723dec16f0f79 0x1740fd88230b26 0x30a20fdc199038e 0xb7220fcacb083e) (w 0xb760dd856504b6 0x6523a0c0930e81 0x6560df80110722 0x30a60df83910ad1))) (q (q (w 0x190a6b9c627148d 0x292c456464389c2 0x6ec6d64a4b904a 0xae407c8b5c9aeb) (w 0x2d74141874096bb 0x2d740778e6696bb 0x208c00e882496bb 0x36060b78ca49aef)) (q (w 0x1a1653d80db0d09 0x239441a8a0f117d 0x36965278562941f 0x20fc4588a7b0f99) (w 0x114c4aa4a7b9122 0x22743ec88ad12ab 0x163c3cd8ae69b5b 0x22ba3cdc05703de)))) (q (q (q (w 0x3452573c89f003a 0x33221d8c1ef0762 0x25da6e4c40507fe 0xd8431a826507da) (w 0xfb65fb8bf906ce 0x322a183c58f060d 0xaf40494c8b81e6 0x376e16f81bf05b2)) (q (w 0x378e1738efd05d1 0x18642f88d370cb9 0x132426a87ec9a6f 0x37b609081629bd3) (w 0x14226f7c50b1dd9 0x13f41bc450981fa 0x13f62878c6686f3 0x240a287c17f1559))) (q (q (w 0x146410d49038a26 0x170e2cf85c28437 0x1a12556c5ff1ae5 0x3c76546858656) (w 0x24e60bb893898cf 0x27120cbc621032d 0xe043f7439d873a 0x27166918a268fdf)) (q (w 0x2c724edc0dd13b5 0xdb44b04a2782e2 0x2643c800886db 0xfb24b0c16f1a3d) (w 0x7dc14d43ed97c6 0x1dcc2d7887c8537 0xc84485837b1a06 0x2c9c129814290fb))))))) (q (q (q (q (q (q (w 0x37ec5934b1d9a9a 0x443a04d1f8a8a 0x35ce091811f1a9b 0x151c6ac81b51b8d) (w 0x2d8e1148b629ab3 0x22526e3c61b0c65 0x28d26f8c8a5003a 0xc841578db10c8a)) (q (w 0x11bc0158d570cea 0x1cd407380e51292 0x114c2908c45191a 0x50c1298038946b) (w 0x355e1fa83f3164e 0x14b25f9cbf303fd 0x1fd4562452d82fe 0x286468d47f58a0a))) (q (q (w 0x9a413785769c0f 0x1cf4663891084d3 0x14430182c11582 0xd540b28941128e) (w 0x270c3dd426f81ea 0x5a40ba817b0fba 0x198c54a826f117e 0x912137cea311ce)) (q (w 0x2446288857782ea 0x1962401c4ff1005 0xfd429e49c3828a 0x237c0eb45398a72) (w 0xe842ae88e88a7b 0x251a2aec453039e 0x37344c94e0b8c06 0x48c26684c69b9b)))) (q (q (q (w 0x291e20f8a46898f 0x7e637386f903f1 0x239a706c2c10e75 0x2c6934e0f990a) (w 0xe6c2088c409c33 0x163c170846b1476 0x1792208c54711ce 0x1dc423a8da1175a)) (q (w 0x104439287271292 0x16bc1fe8e97096a 0x30342b285cf06f6 0x97c2c78cd30a8e) (w 0x237c0cc819f1196 0x114c70288e7111a 0x383c45f8835055e 0x10f412485e88823))) (q (q (w 0xbfc14581ff1092 0xdc4669870d0b9e 0x235444688df1196 0x37406a866f01d6) (w 0x1dc416682d11b42 0x1c9439386c10dba 0x239c44688df0e56 0x20d415784531c0a)) (q (w 0x23542088e0f117e 0x223446f80ea8493 0xa6473b8aa281d7 0x3ac503898d0de2) (w 0xb3436f8eb285ff 0x19d417f86b9131a 0xabc44688df01ba 0xbfc5ca899285ff))))) (q (q (q (q (w 0x32b217fc2af0a96 0x334c2e7843d1442 0x23dc34a82ff1196 0x114c70284110492) (w 0xabc41a8e0f117e 0x4f2124c8e711aa 0x3a5c4f981231ade 0xf4c3ee83e902ea)) (q (w 0xb441888da101b6 0x11ac44688df059a 0x318459e848c85a3 0x242448289a91422) (w 0xbfe22986d30db6 0xff41cb800b1a5d 0xb440cc8c0d0aca 0x151c49a89db05fe))) (q (q (w 0x223446f825f0b1e 0x20d4229846b090a 0x13dc47382af05c2 0xb4670788bf09ea) (w 0x3540758be90d71 0x114c1f08df501ba 0x92416888cb055e 0x1b6a075c83511aa)) (q (w 0x232c07582ff9cb6 0x114c46a824905a2 0x318437540eb909e 0x1adc4a48e470493) (w 0x19bc57c84530d72 0x237c58a89db01ca 0x265441a81cf111a 0x22fc42782af01d6)))) (q (q (q (w 0x1572168c4531c1e 0x19d432289d30492 0x2c541d080e5185e 0x20d40e7888d11be) (w 0x383c45f82af132a 0x20d40ce819b08a6 0x3ae42780eb05a2 0x2392124cc5f1785)) (q (w 0x2a9c72f40eb81d6 0xb4632a865b0c06 0x283c1978ba70ed9 0x232c40c85cf0bb6) (w 0x13cc66d4411972a 0x2a843ee841105a2 0x206466a88cb087a 0x239c46a80eb08a6))) (q (q (w 0xb4670788bf11ca 0x3cc2c5807d1995 0x1eec1cd860d1d0e 0x1a4548811b0222) (w 0x2aa40ba841100ba 0x2a8438e87dd101e 0x114c465843d14ba 0xb8441a8e0f117e)) (q (w 0x239446a88e701d6 0x6ec52042d185a2 0x36043ee44119762 0x206414c85db0822) (w 0xb4466985cf106a 0x239c07588d5087a 0xb464728e0f117e 0x11d6312812313d5)))))) (q (q (q (q (q (w 0x15761d480e70fd5 0x5ec64a8e870231 0x293402e80690f76 0x2d922f4c613152a) (w 0x38c7438b15055a 0x232c3dd817b0222 0x29340f4805d00d2 0xb440e783a1087a)) (q (w 0x383c45f883501d6 0x144432c40eb91ca 0x67433b41e98c4a 0x26cc4758c6285a3) (w 0x15046dc470d920a 0x1c744a487490b3a 0x9ba2cec381033e 0x1fae075886709e6))) (q (q (w 0x2972446c0eb13e1 0x264e14c84530b3a 0x3354669864b04dd 0x22fc41a89931196) (w 0x3ac43388e51c1e 0x3ae446884f11ce 0x1fac075834d11a9 0x22fc229888d109e)) (q (w 0x3ae29e88e51c1e 0x15946b781b1164d 0x9be2a38d1f1992 0xa7429ec5cf1949) (w 0x5ec0a287bb0cba 0x1f7c071821109e6 0x10f46fb81170236 0x23540b788e51b2e)))) (q (q (q (w 0x321425788bf1ad6 0x1fae3ee80eb1142 0x239a427c6f914e1 0x182459847eb8fd6) (w 0x46c743888d970a 0x3c439e4993822a 0x182465a473d81f6 0x33fa0c9caf10326)) (q (w 0x22fa264c45f0992 0xe6c68a49d39c1e 0x181422f848d1d2e 0x14f432e49eb88a2) (w 0xa5c6ef8a950fbe 0x5a44e9887f0f76 0x20d40a2814702f6 0x5d407b88b10fd6))) (q (q (w 0x36f229ec8e71326 0x17a24f8cb85005e 0x64c46a81cf0742 0x274c08b88e713e2) (w 0x5d43f588350a7a 0xd2c433453d9326 0x239a1a5c8190a7a 0x22c422e8c0909fa)) (q (w 0x146c4c981750696 0x12bc473434b93a6 0x5ec645434b8696 0x17a60d9873c8a7b) (w 0x22c42548dbd1241 0x239c1a588a101d6 0x22c42f488108e7b 0x239c1a588a101d6))))) (q (q (q (q (w 0x115c78445e98e7a 0x115623b847308aa 0x129c078846516d9 0x239c25481148e7b) (w 0xd2c45080eb1162 0x228407588b101ee 0x15bc09747eb8696 0x13cc46a88e516fa)) (q (w 0x2e54360849d15e2 0x27a45d2873f0736 0x1eec6ef80690a4e 0x5a42f4883502f6) (w 0x321445f84a90fd6 0xd2c45080eb1162 0x18c37c891a825f 0x15be2938ba50e7e))) (q (q (w 0x22c447380f7025d 0x4be1a588a101d6 0x271a1a5c17b0f75 0xb6416d83110332) (w 0x6841f545e98b62 0xf5a0d0c5f718aa 0x5c4452843f0702 0x15c64b1857087af)) (q (w 0x21323f5c29d17e1 0x2c4c5444811884e 0x210421e8217095e 0x20442d8883d0d16) (w 0x85e422884d0532 0x16c42f7878d0ed9 0x277a40cc8110d17 0x85c14c8819087a)))) (q (q (q (w 0x27bc4204217909a 0x20442d8884d190a 0x1664574883c9033 0x15b40fb854b0702) (w 0x1db447f8bfb109a 0x20442d882171032 0x10dc4ba8c54842f 0x2b4417344378b62)) (q (w 0x120a408c909120a 0x16544214819871e 0x212c1cd86150e32 0x342407b883d093a) (w 0x145c6428841084e 0x1d1e3a383e49237 0xe6c039897d13d1 0x126424e87e306ee))) (q (q (w 0x17464288410fca 0x10f407b85171b7e 0x3dc08b8c851082 0x212c10b88430b1e) (w 0x2da3f2c91b1036 0x1f9430a43ff87fe 0x2c7420084e88fcb 0x181423185670ac6)) (q (w 0xf541ef84e888c7 0x1c1c15b8b149237 0xda427b84f51e12 0x211c4228883069a) (w 0x210421e84531072 0x5ec4e84707990a 0x211c48a80690f46 0x1f0a48ac7e5107e)))))))) (q (q (q (q (q (q (q (w 0x1b3a4bac05d1a3a 0x25d44bec16f064e 0x206c57485951086 0x212c48a883d084e) (w 0x1f0a48acc851082 0x35ec39f48b99172 0x5bc19389758a4e 0x17421388b91327)) (q (w 0x1e8c6428841087a 0x22e6425891500d2 0x24560b783271659 0x17e42fd893f1799) (w 0x1c8c62045fb962a 0x5d4638493f9c26 0x24b413188aa938f 0x26cc3ba855516f2))) (q (q (w 0x1c0452a837f11fe 0x150c1e58af30e06 0x206c6b588451106 0x212c10b843d0b62) (w 0x20fc45c8839108e 0x109c64288410fca 0x3a2448f42639086 0xf4c4a489050d36)) (q (w 0x1c0c380837d0706 0x29cc40484f709ea 0x114c425843d069a 0x210445c8839108e) (w 0x2bc44418845190a 0x20263f2883f04c6 0xb453b84511709 0x5d408d811501c6)))) (q (q (q (w 0x10f41e58701120a 0x321442087c31172 0x98c5788883108a 0x202441e87e5107e) (w 0x22e44f4402d9096 0x3214420802d02de 0x1cd42f989fe84c7 0x2bc444182629013)) (q (w 0x212c21e897d1086 0x20fc6428841084e 0x2bfa016c02d0fca 0x21144418707039e) (w 0x85c4218cd504c7 0x12a441f860d1096 0x210401684af107a 0x98c4204707990a))) (q (q (w 0x20f4254883f190a 0x1842131c02d095e 0x107c62047e58e0e 0x32940b887a3133a) (w 0x1f0c2e7864d0c8e 0x210c48a854719a6 0x10f410b829904c6 0xb8438387e51096)) (q (w 0x12a46428841084e 0x1dfa131c1f7005a 0x267407a8e0d198e 0x5c40b787a30f86) (w 0x173c3268ca502d2 0x212c21e8cd519a6 0x32e2213cc851082 0x180c0e3865d0b9e))))) (q (q (q (q (w 0x2e3c07a83551282 0x2114441834d09e6 0x85c14c8843084e 0x210413188371096) (w 0x12bc41e8453190a 0x85e01684a9107e 0x32e06680cb0c15 0x20fc41e82170f7d)) (q (w 0xb601684a9095e 0x85e53c84931b3d 0x98e217839f14d9 0x109e27a84591299) (w 0x36aa22cc9b318c5 0x287a280c3ad0a02 0x3692383c2391492 0x1884333477f8b92))) (q (q (w 0x1efe2e78dc28f47 0x149a278c17109e1 0x1faa1f6c32707da 0x6dc2cd47c38df2) (w 0x19ca3f2c5630ad2 0x2fe44bb481b868e 0xa462dc8290906f 0x19dc22d8a770971)) (q (w 0x5bc1f6445b985e 0x12e61a3894a87db 0x213233bc4d913d9 0x108c2d4402d805a) (w 0x16a62b588a48847 0xfe422484190d2d 0x26403680bd016a 0x1b9c3608bf29073)))) (q (q (q (w 0x189432c483d8392 0x23fc482836c907f 0x2efc1a38c6886db 0x1aac354869901c2) (w 0x232234cc0290352 0x2682420cd1d095e 0x14644b4484381e6 0x5dc4b381650246)) (q (w 0x397a422c0851086 0x2cc21548479002 0x2102059c5dd050a 0x1344587428580da) (w 0x211603e88448857 0x8e438a84c31875 0x27404c815312d2 0x2140418801013e))) (q (q (w 0x21120a9c07d1086 0x54e0418153108e 0x119c161813b155d 0x25a411c87150c52) (w 0x200404f809d0132 0x54c03e80850106 0x15c02a80b28277 0x47c11c89690e2a)) (q (w 0x58c6f681650246 0x20c0bb88010276 0x211c0a9807d010a 0xa343ae40b38106) (w 0x254428f413b92ee 0x231c14c843d16be 0x114c49a866f0dd6 0x54e15788751186)))))) (q (q (q (q (q (w 0x54c45284a91c01 0x20a433880dd1192 0xfd444a80bf00f2 0x4c40083e909c6) (w 0xb0e53388b30182 0x281a233c4fd1191 0x1c840fcc6dd03f2 0x374229815318c2)) (q (w 0x229472088290ce2 0x25a454c889508ce 0x22cc1aa885b0586 0x2864533802d1196) (w 0x4fc188832f04e6 0x27c04e815b027a 0x30405981771002 0x25a20adc343023e))) (q (q (w 0x12ec05d83f50832 0x200409e813f04e6 0x2cc0bb815b02be 0xb9a05dc843023e) (w 0x7243738959068a 0xabc47b89430e56 0x66c55b415b88a6 0xd7432282e31b62)) (q (w 0x19c406e815b055e 0x11bc1de8a3a82b7 0x114c390872b0e7e 0x381433a815b03f2) (w 0x19c472080dd1052 0x21d44618453146a 0xabc45980c1025a 0x56c28b88a482b7)))) (q (q (q (w 0x383442d415b89e6 0x25a4271889502b6 0x58418884bb14ce 0x232c197802d013e) (w 0x47c0ae809d1432 0x210c09f880102ee 0x2ec08f80b302ee 0x2cc0bb811f027a)) (q (w 0xf0c59d85ec8177 0xb0e3ef802c82b7 0x42e087810b1119 0x280a15ac2b70569) (w 0x25241958a2f0be6 0x1d021dec5270e6a 0x3ac450446781da 0x9e40fa44c39162))) (q (q (w 0x131e27f84c68c53 0xbe227fccef0d79 0x492025c04d0096 0x12c442c41258582) (w 0x15941c685cc8e2b 0x7042c78547181a 0x10040b48b269003 0x16bc2a285cd0dfa)) (q (w 0x210e01683211b36 0x23e42b2825b1d4d 0x1a143e2884302ea 0x219c01688550196) (w 0x3a52421c81d10c6 0x12a4636477f8efe 0x2bc23c1caf10f06 0x6fc6cd47158e2a))))) (q (q (q (q (w 0x27cc2e683970aca 0x8a40f68acb07aa 0x151c02c85870b0a 0x15e02b816480b3) (w 0xfec39a8d8b04dd 0x35641bd8397150a 0x5a413741ed8b1e 0x27cc2d784011462)) (q (w 0xc843e281ed1992 0x356421e802d1976 0x1c544338b3510ae 0x163c2a3878313ea) (w 0x35622c2c85510c6 0x12bc2c245878b1e 0x18943bf458595e2 0x2d12422c7e91492))) (q (q (w 0x2004116877f058a 0x211469780130016 0x176c12f85850f06 0x163c2a38715197a) (w 0x20062548af08eff 0x191c400877f1085 0x1c5465e878319aa 0x1dfe2c2858f0a8e)) (q (w 0x32940b784110f89 0xa642ed87e9087a 0x1dfc2c2881d10c6 0x1c542a38cbd0b9e) (w 0x12a426145858b1e 0x333a38ac61515d2 0x33221b7c1ef06de 0x1e6c667477f8802)))) (q (q (q (w 0x335432682f48f07 0x163c2a38cbd01de 0x1e0e3c187410582 0x366a3cdc9af14f1) (w 0x12bc23447e98b9a 0xe4466485c90e0e 0xf54565858903d6 0x3c2a3858f0016)) (q (w 0x1e0c006880107b2 0x34ec2be41eb95e2 0x151c65e851b0852 0x32f468780b90b1e) (w 0x2e628d858f0a8e 0x114c4568b4b1b85 0x1db43c8895b08de 0x1c1908a851a06))) (q (q (w 0x94405c84a90e2a 0x15944ea85af0b9a 0xdec5ff8031006a 0xb40f589f3140a) (w 0x151c65e85cf16ba 0x2c0068af10b1e 0x85c3cd400d8f06 0x3201ac5471b5e)) (q (w 0x912006c5851dbe 0xe4400840b98a22 0x85e64288be83d7 0x347a122c0111a4d) (w 0x27cc2e48401021a 0x31ac3268b5d1992 0x43666a858f0a8e 0x1fc43a082c105e9))))))) (q (q (q (q (q (q (w 0x2c243d64401801e 0x94412d85af0a5a 0xdc01887e90aca 0xdec6b784010722) (w 0x1f3c326836f021a 0x22ec4518b2118d6 0x2ba40038cd5104e 0x163c2a382170962)) (q (w 0x20045788b5d005a 0x228a01bc585001a 0x2ba4003810d803a 0x200457880370962) (w 0x362c2800d0b1e 0x3201bc179164d 0x1e6a006c585006a 0xbcc30388210926))) (q (q (w 0x18540f28d850c9a 0x376201ac5930c22 0x164c0f2803501ea 0xdbe0f08c18806b) (w 0x12a442a81d710ad 0xd42c9885f15d2 0x13cc2288496806b 0x1c6431880df0736)) (q (w 0xd601a8d6a8803 0x5c46858a970e15 0x33a4016449380d2 0x12c622980de892f) (w 0x216c296c01d01d6 0x215a2bec863001a 0x219a2c2c57d07b6 0x161442c84011a8e)))) (q (q (q (w 0x218c2be88570952 0x305a2bec00d10b6 0x3624680458588ba 0x3dc257800d0b0a) (w 0x1c1e2be88550b0b 0x2e145848cd70235 0x1c5623f8c1706f6 0xb6459881391439)) (q (w 0xb43e2819305b6 0x1c543048ce912fa 0x215c09a88670b62 0x3442d84af0e0e) (w 0x218c42c8035103a 0xb2383c57d10aa 0x18544338ce9018e 0x1c1c2558ad313ae))) (q (q (w 0x218c40e857d10aa 0xd4007800d10b6 0x31c45cd811a818f 0x1f2c00e87cc8957) (w 0x1c1e1a98b408afb 0x1c5600e81351139 0x1da238ccb8f018d 0x1bc436b87b7095e)) (q (w 0x20c419082cd131a 0x231c0cf878391ca 0x1e6e15687151062 0x114c19082ff07c1) (w 0x1c64156879b113a 0x22ec463871511ca 0x32145c8802d1062 0x1c660068035018e))))) (q (q (q (q (w 0x26a436c87491289 0x329c3db479b8db6 0x7bc1bb84f303a2 0x40c64b849b093a) (w 0x40e07e819f001e 0x37043db817f0fb1 0x13cc1a1811503a2 0xbdc71982f9055a)) (q (w 0x3f457b81030afe 0x22ec463819f0952 0x32145c8802d1062 0x22b40068035018e) (w 0x145424f41038e32 0x16bc61141ef875a 0x1824058849a8aff 0x3f4254873b05f2))) (q (q (w 0x1cee07e8e668e33 0x12a471980b10939 0x52438c40b181fa 0x12a407e81150162) (w 0x5d43e640b1818e 0x5a45da831f0293 0x1eac4fc8e248e33 0x45438c817b0de6)) (q (w 0x4d46e7829901ea 0x33a44584719800e 0x46c0bf87ba8fd3 0x2e3a3f8c05d00d2) (w 0x155c1bd847f0c12 0x1fc625782990fe2 0x1f742eb82ad171d 0x1c640cf8ce90fe2)))) (q (q (q (w 0x40c00680350162 0x24a38cc0c7000e 0x46c65580ef00e6 0x1fc6257817f18e2) (w 0x1f443f88a270f5d 0x4d44658321122a 0x1c38c88a50532 0xd406380b1087a)) (q (w 0x24a38cc103001a 0x3d46458cc70176 0xc8451387af02fe 0x7465d88cb0fa2) (w 0x2c12049c43d114a 0x1eac06d87cd02fe 0x167402e80690b5a 0x130c00e82990aae))) (q (q (w 0x24c0cf8e110702 0x40c058871908d6 0x3732049c00d018e 0x35da2cec86b0bee) (w 0x22022d6c825026a 0x1e845a58171031e 0x25f419087c10fe2 0x2c42d68835018e)) (q (w 0x3404988290206 0x12c4411418f806a 0x20942d68835031e 0xd400680931052) (w 0xb2049c0b10206 0x10f448a40b19722 0x2c22d6c299031f 0x338a049c0c70126)))))) (q (q (q (q (q (w 0x1c662d888ff1216 0x173c1e08beb0cb9 0x1db41008e2310c2 0x71c38c86b90e4a) (w 0x292450682f30332 0x262455383111346 0x16c40078e6701c6 0xa6415c87071166)) (q (w 0x224a100c8a3104e 0x80445f801d026a 0x125c100c73b1146 0x19aa24bc8271166) (w 0xa6408a816916f6 0x228c1c084a901fa 0x22cc24b88bf003a 0x125e100802d104e))) (q (q (w 0x228c09a8ce9042d 0x80401688270b0a 0x40c24b88931166 0x32140068035018e) (w 0x18c0d0400d8126 0xe045548749079a 0xe040cf859c806b 0x134c2738d908127)) (q (w 0x40e5b8847c818f 0xf8a0d0c2991c45 0x21445d08bf70d92 0x28da100cbf905c2) (w 0x130409e43e3855e 0x31d441e86c6892f 0x29743cd86ed0e42 0x35922c2c2af033e)))) (q (q (q (w 0x19c2b7459d82fe 0x5bc5508ba508ae 0x15be21e82e110a2 0x175a335c6451021) (w 0xc044bb4707855e 0x2d9c03683768603 0x348476a473b8226 0x348a400c19f1bea)) (q (w 0x353c32e482181ee 0x1db41b6876a907b 0x40e0818c1686db 0x20660088b711031) (w 0x20f62ec85191079 0x210e44a85b117e9 0x452422c8d703ad 0x27d42c3484788ce))) (q (q (w 0x22722c3c5930a8e 0x164c422884b95d2 0x213614e8c2c908b 0xa5401488870d8d) (w 0xb3c1668347068a 0x1b74482836106ce 0x149439f87330df2 0x10f415782e110a2)) (q (w 0xa340ec869890d7 0xb84428829506ba 0xe8c24748758dce 0x16dc09d448f81ce) (w 0xa5431a8bf90b62 0x28fc0148c2e9107 0xb844288a3d1a66 0x220a446c321055e))))) (q (q (q (q (w 0x13dc19082e110a2 0x1407048ab89ea 0x17aa002c6b50d36 0x21d400287711376) (w 0x28c4681816f0f26 0xb3401486e70b6e 0xc8415786dd059e 0x31cc0b7800481c3)) (q (w 0x13d407086c907a6 0x1be4170885109ee 0xb3c16680290dce 0x1619082af0dba) (w 0x24a2070c61b1401 0x123c074469b8a2e 0x1b740028905059e 0x210c1c287770ed6))) (q (q (w 0xa433a40e99aa2 0x3bbc32280e70d6b 0xba45dc82cd059e 0x214437386dd142e) (w 0x221a45cc2af05c2 0xa5445586c7070a 0x17bc4628bfd04ce 0x1d343bb87971086)) (q (w 0x22542d888b90e56 0x226419082e110a2 0x5ec55f4267887a 0x2704065816702c2) (w 0x97c325864d0c8e 0x99c2a38cd313ea 0x12a416382e1038e 0x224c6e7862b1096)))) (q (q (q (w 0x2ba40068f170cc6 0x32c0b348438b26 0x193432389c100a6 0x27d44ee879d0c96) (w 0x34170854719a6 0x2ba425486631126 0x3cc5ea40538b26 0x16243ce864b0c9a)) (q (w 0x32e254859318d6 0x226419082af01d1 0x3a644a897d087a 0xb8c43a836d0bdd) (w 0x76416682cf10d6 0xb8442886dd000a 0x16c421e8321055e 0x7ec2aa400592fa))) (q (q (w 0x14385874d0796 0x162c1cd8a15070a 0x150407485cf04d6 0x25f43e581750196) (w 0x14c44a82670b62 0x15b46e7843d1086 0x226400682c703ee 0x198c449862b1096)) (q (w 0x35ac2c98ae91e2e 0x174143821e800b 0x1c0c3b683cb0bde 0xe6c5d781990e32) (w 0x7841b7860716b2 0x25f43e5852b14d2 0x2994449843d0b62 0x22544228593005a))))))))) (q (q (q (q (q (q (q (q (w 0x161c0028d6b1b9e 0x2ba4002802d0c56 0x3afc45040058b26 0x2992002c005015e) (w 0x22dc0eb40538b26 0x14e00280531146 0x1baa057cbe303ad 0x39bc0eb40cb8462)) (q (w 0x3415780af0f16 0x33b2074c00508a6 0x6cc16d82210576 0x34a464580ed0e82) (w 0x7f43d7807902f6 0x114c3ca894f01be 0x11ac4228587015e 0xb4002862b001e))) (q (q (w 0x2be2c9805301d2 0x1be41b3829d1159 0xc840b881fd0e7e 0x22942a389f481d3) (w 0x1dfa0ebc62b01be 0x151c693826f03da 0x164c06f81d7114a 0x18ac23582af14f6)) (q (w 0x10f40168321001a 0xcfc50341d7915a 0x1e5c37086dd05d2 0x17cc2368633150a) (w 0x38c0eb8671055e 0x1eac03c817f0222 0xabc1908a7b01d2 0x11ac2c9800d005a)))) (q (q (q (w 0x4dc52040e98c56 0x24bc0cc87cd0f56 0x22942d888fd12fa 0x18ac23588ad0b0e) (w 0x1405780e90b26 0x1a1a029c053001e 0x269c22b80210082 0x1065508a8f174a)) (q (w 0x130a004c0430011 0x1423580531d7e 0x44447989be800b 0x24172405380f2) (w 0x2637382af05ce 0x12057cc770a4d 0x8c41454005966a 0x212456c8a2b00c6))) (q (q (w 0x1b0436e8c750dda 0x156406a80dd0e9a 0xb8442885b11002 0x3a60cf8381055e) (w 0x2cca086c10d1125 0xad41754137868e 0x75e170885105ce 0x22020f6c5d91a19)) (q (w 0xb3a0fdc7eb1dd6 0x1ddc36e895901aa 0x37245b487ad1ace 0x24fc69785cf1a76) (w 0x163c02c825f048a 0x3b3467488b30a8e 0xabc4ed8f470642 0x114c00688b705c2))))) (q (q (q (q (w 0x228c449801d042e 0x2ca210fc8271176 0x114c10b88bb01be 0x12bc4518893003a) (w 0x32142b686130952 0x114c06f88b2848b 0x38ac4ee42679146 0x30fc15d826f9c52)) (q (w 0x2c69383d908d2 0x164697864b0026 0x3417082670a8e 0x20f445d865f042e) (w 0x151c36140599126 0x2e4459865d01e6 0x1f3c76686250a22 0x3d1c190821f076e))) (q (q (w 0x224c2298059005a 0x12a430684af1146 0xd1c413834305c2 0x197c10b800d068a) (w 0x1464282451176 0xedc57888b2843f 0x197c10b88270642 0xaf465a42679176)) (q (w 0x7ec3d6428b8efa 0x291a15acecd02f6 0x23c430186070576 0xa2c07b87c9038e) (w 0x32ac08a811b040a 0x22043e787770d82 0x22ec14c806903f6 0xa2a19fc8b3104e)))) (q (q (q (w 0x1eb4145cc95193e 0x22cc15a833f867e 0x87c133802d15e2 0x91432f82171176) (w 0x3c0028343190a 0x25e4655877c843f 0x27f43e7831111e2 0xa2c3d6844103f6)) (q (w 0x16c414c833f1cbe 0x22ec4598ce9005a 0x351410b8af1104e 0x35144598217056a) (w 0x3862122c8bb15e2 0x30342b28d2f07fa 0x6642a3858f04be 0xb841f082cd1166))) (q (q (w 0x224c451801d104e 0x22ea12fc00d055e 0x97c4c686f1166e 0x228c00e8217104e) (w 0xe0469e425f9126 0x193402c42678b62 0x22cc594858f060e 0x22ec44d86f104ce)) (q (w 0x209c2b6825f005a 0x228c449801d042e 0x81c033884880b3 0x27e412fcbbf05ca) (w 0x214437786f31212 0xe0c237426785c2 0x21445df82e51092 0xc5c192845305c2)))))) (q (q (q (q (q (w 0x1a40e48b968517 0x1b8c55d820703fe 0xd9419389490516 0xa64192831704ce) (w 0x1b8435c825e84cf 0x664156829904ce 0xb416f82d91176 0xc441908325062e)) (q (w 0x224c00e821700b2 0x91425484af1146 0x87c00782e110a2 0x340028827116e) (w 0x87e304854c80b3 0xb202ccc8500b1 0x8c42c2424589fe 0xb844288093126a))) (q (q (w 0x24a12fc453055e 0xd43c9426781b6 0x37c29983e5082a 0x10f42d883810c62) (w 0x22a445688a5006b 0x117c60d428b904a 0x34f40c88718856b 0x344a0c8c90b0b62)) (q (w 0x1b0c669430782f6 0x2ee05d8740867f 0x4f401c83fb0981 0x27462e824b0286) (w 0x2ec0398933017e 0x1f421b6c30702f6 0x231c14c836d031e 0x63e315851b1052)))) (q (q (q (w 0xb842a3858f067d 0xcfe02c8005001a 0xc1c02c8005031e 0x24cc04f8818831f) (w 0x24543e880bb056a 0x20a44638299087a 0xcfc2578059000a 0xa920c7c307031e)) (q (w 0x26405e8277049e 0x163c66986c30e46 0x1400682e10a8e 0x231a127c17b00b2) (w 0x20a405987d10b5a 0x164002818f049e 0x93e16f802c831f 0xa962c787811819))) (q (q (w 0x151c3158ae91a4d 0x3cc461f433f8b1e 0x335457484690bb6 0x151c00780050382) (w 0xf6402c8cd30b1e 0x194c328826e86db 0xb146d2846919ca 0xdb411685c90376)) (q (w 0x163c2a3800d05c2 0xf54009805919a6 0x28a4606426f87b2 0xb84361833f04de) (w 0x163c2a38005001a 0x334c781805919a6 0x3417085470b1e 0x2cfa137c059000a))))) (q (q (q (q (w 0x1ffc546861f062e 0x110c0348ca5144e 0x230c2b688c7067f 0x20a43d78171052e) (w 0x34002818f04de 0x5c419f418f80b2 0xb64016426f852e 0xdb61888321067f)) (q (w 0x16428d80a90555 0x210403980ba8153 0x252c2f54285850a 0xd945fc8347026e) (w 0x1ce437c890b0ee2 0x13dc27a873f0e6a 0x225451a87ff0a4e 0xb8442887d1050a))) (q (q (w 0x245414c88c3085a 0x3421680590ada 0x20a414c80a90f5e 0xa143e8436f800a) (w 0x1ebc02c836f02de 0x1e5c31a42858152 0x89411185b912b2 0x7e45b58dd48447)) (q (w 0xabc17088510dce 0x252c1a38152844b 0x340c27b84f50b6e 0x1cfc3cb851f17f2) (w 0x35406e8223044a 0xb8442883210ce2 0x183460c41539186 0xede2ed841f0cae)))) (q (q (q (w 0x2ec41db8c811559 0x23c464a8ccb1cbe 0xb464580bb00e6 0x2cc142889502a6) (w 0xb841b7816f0fa2 0x10b40078059001a 0x1ebc0bd80051052 0x2a6463818f0152)) (q (w 0x163c669841b1a75 0x146c0c780a90a8e 0x263457a40a980b2 0xd9c2d786f10aca) (w 0x2ce5a5843d0bd6 0x176c48a84110f99 0x3c4568299087a 0x22946698005104a))) (q (q (w 0xffa05dc0590152 0x26460682a51a76 0x5a43d581990bb2 0x1b745da86d7140e) (w 0x2c39187770df2 0x146c17086c31b86 0x173c2c78547001a 0xc8402c88a519a6)) (q (w 0x22b414c80bb005a 0x2a600280a9104a 0x64408d83270291 0x21840c9876d13e2) (w 0xd421e88911b9e 0x22b467485b1005a 0x16400288251152 0x1f5413740358152))))))) (q (q (q (q (q (q (w 0x2ee0ba87d91d9e 0x18d42d88a270f6d 0xc9c1b386f11216 0x5a40bd8b6f0176) (w 0xc440b88b9e8177 0x2d1c64a889d0f52 0x3b43048741170a 0x46c08a8cab0f92)) (q (w 0x2ee2a5802d0176 0x33a40cf87831139 0x342b680bb055e 0xd43158059000a) (w 0x1e6c5d540bb8152 0x211a0a4c321033e 0x54e0bd8c9f192a 0x63e3db843f1a69))) (q (q (w 0x16405d81530962 0x38ba05dc0a9006a 0xb7c63583110c1a 0xd20c9cc3116b2) (w 0x2902137c0a90962 0x2f7c0cc81930bb6 0x1f2c3bb876d0df2 0x9bc21e897d10c2)) (q (w 0xa642578059001e 0x2a4674802d0b62 0x148427a82008327 0x19c24381d68403) (w 0x1b241e683c30c8a 0xb8442884f50a3a 0xaf43a0426f9be6 0x122c0718cc7196a)))) (q (q (q (w 0x1e546f9820104de 0x1b9c4828aa90e6a 0x1c744a489a90df2 0x5ec29e87210e2e) (w 0x63c52e85bb0b7a 0xe042298235005a 0x64c46b889d04be 0x16400280bb095e)) (q (w 0x3401a80a90a96 0x1cc49787a08177 0x45465580ed0e26 0x208c76984af0236) (w 0x20c42d884b112fa 0x2a402c80050176 0x282c56b4035806a 0x2ee32282e68153))) (q (q (w 0x12a40c7c00f0d35 0x17f401a4193806a 0x163c231420182d2 0x231c3ec81eb1d9e) (w 0x5247a383ad144e 0x1a6c44e8451093a 0xc8468489210a2e 0x34007851b005a)) (q (w 0x13f425480590c56 0x14418803501ee 0x2bc410f89208293 0xd407b84a9000a) (w 0x2e241548894843f 0x19745a58343147e 0x4542bd817b02ea 0x3415780050c2a))))) (q (q (q (q (w 0x1804684802d0642 0x12a428b849d1242 0x2ca11ac03501ee 0x44c36c817b0ee2) (w 0x30340cc802f059a 0x163c66981eb0b9e 0x181424e83ad046a 0x16400289210a2e)) (q (w 0xd407b84fd0952 0xb4190800d055e 0x80410f81490326 0xd46a388ca806b) (w 0x130a059c4a915e2 0x163c57884af135a 0x4d444a4149806a 0x52446588a5003a))) (q (q (w 0x2ce01a80050166 0x52625484af1be1 0xdfc27b84f51685 0x155c0b881d10dea) (w 0x1cec02e87bb046e 0x237c17088510226 0x5d436f8299033e 0x64e15785d70fba)) (q (w 0x38b41a1883b13d5 0x176428c8a330cba 0x38c743881907aa 0xb8430084610326) (w 0xabc41a85d70fba 0x64c5c38c168327 0x130c45882b502ea 0x175c3ee854b001e)))) (q (q (q (w 0x4bc01682af11ca 0x1401a80b3106a 0x40a0c9c059001a 0x1f742a5845d1042) (w 0xb415788e50bae 0xd40598835025e 0x64c02c800d000a 0x1742ce87ba8207)) (q (w 0xe0404985570926 0x1f740c981031142 0x67c47282990bae 0x20d4097802d055e) (w 0xd4006800500b2 0x197c14041038166 0x1ddc2bf88608327 0x201c360831103a3))) (q (q (w 0x10f400682991c2a 0x40a100c0b300b2 0x1db443041039a8a 0x87e6118c250b5e) (w 0x5bc2be42359d3e 0x16bc12b8a891e4a 0x39944fb82391846 0x1c541988299087a)) (q (w 0x152c0078059005a 0x12bc2618d770cbe 0x1401a81030952 0x2b94063425f8166) (w 0x172c3208a8304a2 0x1ea47328a191846 0x15f402e806902ea 0x3c02c87070402)))))) (q (q (q (q (q (w 0x35dc059854b001a 0x7432f8621000a 0x12bc01a84a90986 0x746e8825f0206) (w 0x40c25484af0986 0x10f411a40c7806a 0x164133857d115a 0x130c6bb865f001e)) (q (w 0xe040028035095e 0x12a406380b31b9e 0xce42be42018206 0x22b421e856f043e) (w 0x22a41c08201005a 0x130c6bb80c71b9e 0x3408184a9095e 0x2cc01a8059000a))) (q (q (w 0x2741ab8162800b 0x2ec419789b0801b 0x2ec201ac11f001a 0x166006813d0106) (w 0x20d2059c01107cd 0x18242b040c79d6a 0x11f450e8dbc8207 0x87e00b8d4c8403)) (q (w 0x8d626e8a67099a 0x1f2a00dc01b043d 0x1f4225421f83f6 0x97e0058d73027e) (w 0x99e27a861b121d 0x6a00bc0170165 0x197c22786410976 0x252422a40b38c42)))) (q (q (q (w 0x134c273801a84df 0x1d243cb80a8850b 0xc8416686d90dba 0x28e44628d9c8153) (w 0x1b8c4c6890b0ee2 0x3052152c5b10dc2 0x13646aa42a98a86 0x1194080849885bf)) (q (w 0xcc60e78af88203 0x331a1b7c3451035 0x380a1dbc17701ea 0x16dc1c543e184a2) (w 0xc4405943e58b62 0x13dc28f43e7859e 0x189460443ff8866 0x146476c44118c02))) (q (q (w 0x107e28c8e7a882b 0x3b4a227c5190c6d 0x4645a5843d122a 0x141dc8dbf193e) (w 0xf5428b80f7093a 0x118e41a84a91062 0x2072236c5e90059 0x177c6398b631312)) (q (w 0xd841a1865d1062 0x1441680c70fbe 0x20c40a98b4a8917 0x138c3e0816f06ce) (w 0x2ebc30a8ca90906 0x12bc6ee82db154e 0x13cc2914493805a 0x20c42ef87a115b6))))) (q (q (q (q (w 0x1f045b1834102a6 0x1854654848309c6 0x377416c82db154e 0xb41ea8005095e) (w 0x124e24986f7129e 0xc02260c4f719a1 0x99427a84f70482 0xd9c67c81330262)) (q (w 0x1bc439a86a106c2 0x4c6190867b15ba 0x3554120c9850e25 0x4c43e084e31032) (w 0xfa41ea882d103e 0x902180c4af07b2 0x11841ec83d51032 0x323a120c4af1a5a))) (q (q (w 0xfb2269c66f0dd6 0x241437c890b0e66 0x123427b872b0e4a 0xea401e8427129a) (w 0x9043e080d109a6 0xc040108d2d08a2 0xfa4416881f00ba 0x8625780051056)) (q (w 0x2e3c40e82af1329 0x207c4a686eb0cde 0x906002882b105a 0x1c6c30d84f50f79) (w 0x20b406880d70482 0x1c02120c0051056 0x150c50a83c90e1a 0xe341d08829084e)))) (q (q (q (w 0x1f04271848306f6 0x377469684510482 0x1441583e9103e 0x1162120c021095e) (w 0xf244f3870109ee 0x109c2a18a15087e 0x1b41d088290f42 0x120c389837b071a)) (q (w 0x1f0427188191aaa 0x8412081310602 0xfa41ea882d103e 0x12bc002882b07b2) (w 0x31ec39d4021904a 0x138c40c8d2d1aaa 0x5bc0b887c10f42 0x124c257802102d2))) (q (q (w 0xf641ea88350fc2 0x250440e402188c6 0xb241238de5132a 0x242c3b98a5d0c6a) (w 0x114c40f898d1292 0x20ac190867101aa 0x30bc4cb4131800a 0x29dc27986eb02c2)) (q (w 0x7cc098872511d2 0x1c4c08f813d1b6a 0x114c1f4882d103e 0x5c43d0808502d2) (w 0x374163816f0f82 0x1441583210ce2 0x209441a80211046 0x5a463d8c8b08c6)))))))) (q (q (q (q (q (w 0x331a098c1710f42 0x9060b887a102d2 0x9040a58c5d0279 0x355c58080bf04ea) (w 0x5a4163813100e6 0x1f040b887a1010a 0x6fc01c413182de 0x2dc41483f30483)) (q (w 0x2ec4071809d1d36 0x1f8403988f1198e 0xd344184247810a 0x91c389803509e6) (w 0x114c002882b0fc2 0x4c401682478a7a 0x5bc0b887c10f42 0x208c231882502d2))) (q (q (w 0x265411841318042 0x207437582af04eb 0x207c07180f5191a 0x32a164c453105a) (w 0x114c1578a35132a 0xec52989408197 0x32c1648231103a 0xc8434286711da6)) (q (w 0x14415882d103e 0xb261c1845a8197 0x1b9c5428905132a 0x1cfc39a87330bea) (w 0x1bac21f81fd1406 0x114c4a684f707a6 0xb22180c3a1084e 0x24244828a851d76)))) (q (q (q (w 0x91c24586ef0de2 0xf5418087a102f6 0x109c27b83d30d92 0x32c0168b91103a) (w 0x13cc416881f0dd6 0x20ac1d0894d07d2 0x114c0988835000a 0x118c41280211046)) (q (w 0xc064a781fc8593 0x91c62f87a10dca 0xb640ba8977055a 0xc440638325062e) (w 0xb45c8881d0592 0x13cc27b86eb0196 0x4c41d08427129a 0x20ac1f4882d103e))) (q (q (w 0x208c41a8453000a 0x8623188250042 0x20c2098c3210ce1 0x1cd44a4890b0da2) (w 0x2712123c8351742 0x3dc25487e30e76 0x1f840b481710f42 0x186c3ae42c9800a)) (q (w 0x31c3f58a031462 0x2fdc08a81751da6 0x1be44a4890b14ba 0x10fc0fe873f0e6a) (w 0x11443898ca70f42 0x102428a8d231a86 0x13f407b8ea50fc6 0x20d4002882d103e))))) (q (q (q (q (w 0x12a401082c9048e 0x143462c42479046 0x3dc3a742c987be 0x8400282c91d4a) (w 0xb2123c2470942 0x324c4a642bd857a 0x47c63d867885b3 0xc4425788d88753)) (q (w 0xe844a6845105b2 0x116601680051056 0x99411e8ba9059d 0x291211ec36106ce) (w 0x8420a445b8c36 0x118e25782b4882b 0x12bc08a8c9518f5 0x122e0b887a102d2))) (q (q (w 0x5c43d0853d0e25 0xdec12088288927 0x20c459383690962 0x24cc05a842d049a) (w 0x124c039807d0a1e 0x122c411891b1766 0x146c002882b013e 0x20d41238825082a)) (q (w 0x1e840b787c102d2 0x9cc05a424182e2 0xc0c23a448b82c6 0x1f0400287e10472) (w 0x265462f829e8607 0xd541af881d1106 0x18cc2fa84750686 0x1c943ca88eb17f2)))) (q (q (q (w 0x2a144d486f10dc2 0x94c01c837b0a52 0x4c406a83030476 0x122c04e832f005a) (w 0x1cc03e813d0622 0x1f84416881f003e 0x12d43d080051056 0x209422987c10246)) (q (w 0x2a7c2dd86ea853f 0xe5c2b488291936 0x8c4041813d04b6 0x265419081311cbe) (w 0xb463e82ad0c0e 0x4941d480cf103a 0x9fc04c84bd0e26 0xa7c63d857702be))) (q (q (w 0x20b440f882308a6 0x5a4002882b0fc2 0x3a9409181710f42 0x118c412816f0f82) (w 0x5bc3e082411d4a 0x10541238021106a 0x29dc0158b3c819f 0x2414294891f18c2)) (q (w 0x114c39a87331292 0x149c21e8830824b 0xd5407a8576827b 0x253409e8125103a) (w 0x20ac416881f0742 0x118c4118453000a 0x27b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,2040039),(3,136903426236500),(4,130869393196104343083196437),(6,999895335282360465),(7,163),(8,119860593524869),(10,139104194666711),(11,981900731069595794),(13,14631420108),(14,16979255381),(16,9298280522168046198824),(18,7261949488229886841417075192561680),(19,10773348923201055662093),(22,1474612),(26,67102061439637713155416209),(27,76170628661445692916736140),(31,959364587702108307),(32,153824413319315175590256725639087276662800),(34,108210298300759652438523911),(37,104465886683271),(41,76472675419214035995992150),(43,8191250689517230866567),(44,549702203634681755420381626513),(69,71334740861516989099909253),(73,454910295165706260),(84,4612172462716038299684),(87,3579051200252001648669),(88,1499188),(89,1139547609889358012),(92,986392782737481878),(93,122112945239815046994165782),(98,124824616366432827151122451),(99,1134999475543580712),(100,279807395833728110513388732462),(101,4427036880035266585663608034528610922126442528),(102,117661972979867),(103,9298280501822315888673),(111,563012082606973010),(112,4612122919274396909628),(116,309519165886913835920691470377),(117,138546787311701),(127,115461003124883),(128,122060287959187),(129,8744788131264694026421),(130,1040435979809603719),(131,999917328870793351),(133,959366236566790277),(134,1139533865390080096),(146,7159953064510787111588458280796215),(151,16912916604),(152,68725181423636),(154,1139536064345866327),(155,274854729019061315146927759404),(157,18112881625602677411431079099358388268),(158,5050869702881596081433108155793440),(160,74961518311344329976971421),(164,1139547610224992356),(167,1004423673720004748),(169,1769617),(172,208915598770267),(173,7464738892633390684198739775094832),(195,1040455773099253903),(196,7674633757517434462344),(197,9445746396616225054880),(198,108313439338637),(199,127008090284164),(200,1878069771674361916),(201,1139547609822363810),(202,76473007717344430653874309),(203,1139523418284359837),(208,13577366650333441073193),(211,10773132750418941878276),(212,10773348923201055662084),(213,841887481988622120654861598757),(224,810742502202318980),(225,139103523578069),(226,1026915284316102788),(229,2150190453584585897409895756611588),(232,130573323692380916793606185),(235,767554863178799545422083964932),(236,589386673847065438610858651662851745628200),(237,10847144912193109417990),(244,17181663422),(245,1031444175261311109),(246,1153048513301045438),(247,1040449725517127830),(248,819750800968704134),(249,1035923583082487942),(250,1035927981531652230),(252,15975159623998408925225),(253,563012082606514193),(254,23623114769),(256,990910679572979845),(262,123709353918621),(263,120410953269398),(264,34155954870293305093259286),(267,138555176222816),(269,968387732090126486),(271,64078824386738426246496273),(273,170159960956060531358221465879919334670340),(274,71946615422696261450314445896686911492),(275,4095654600562530762796),(277,31133566489226846711226409),(279,122060287959238),(280,14647097636781151133702),(282,123709890871453),(283,15680241424942858838024),(284,102266259734690),(286,435612607086797223265232412327411653541908),(287,3800484175735572308009),(290,7969961830873016877108),(291,9298280527665604337704),(292,421967749342211455522458759613479662010372),(293,97318457376933),(295,12617809972),(303,66498631745681099364475013),(305,463924093235265568),(307,4612172460519565484112),(308,1612345296145604655),(311,15385061985768746156038),(313,105016045478050),(314,65965028594442885849791366539604541461),(319,8191345249716041629846),(320,1153060607727730850),(321,125906363785349),(322,139103053660317),(324,1441182120482775072),(325,68916667681170874031587413),(327,1441176622521909277),(328,13577366650331427348521),(329,14905446627756126642193),(333,911223011752837792163388792849),(338,1000349550337257283003001471029),(340,4612194981816908152885),(341,15034097808),(345,123708950937735),(346,120411020501149),(350,12013690932),(353,16845602868),(354,837769598330101906),(356,126458535805143),(360,123615100264526885496700934),(361,4612068857384620294164),(364,37782510954693659789328416),(366,8560320698772861894829),(367,1013428677709635731),(374,136903493075080),(375,8191322751510859112615),(376,14496702600),(381,103374595022295088895549462),(383,169881325183058),(384,28790497297),(387,114358941220999),(388,549711270947254737214635131022),(389,14430150852),(390,1017931177758515355),(397,208915598368797),(406,1711436585461194781),(407,851279847053607069),(408,10920981455022487576612),(409,10134519862),(415,12617924660),(421,138549270642704),(422,4169428084752600719442),(423,105015441514642),(436,463918596079878212),(437,761198506106298407),(438,11946401853),(439,1751958533391704108),(440,224307217989731),(441,1135030266232430748),(442,69219342092158518741434525),(443,950348591616016516),(444,139103322202328),(452,1035890043883544624),(453,99143871148965503710101574),(458,125358554316997),(459,116561924366468),(460,549710667369788644338594611334),(462,436896997912608790),(469,99143944944950097314693188),(472,1040455772629557383),(474,85771571437601),(475,100615851221125),(476,126457663250566),(477,589328980125787105439928926342),(478,37782510914157413711216669),(479,11363649242107861958661),(489,15053020595190753755202),(491,68916667361393859205865489),(493,1843415),(494,932334193106534532),(496,8560320682279919001733),(497,1387177408398270484),(498,812186593374793230411278975046),(499,762647537945367839310675853332),(501,32039670540121858879045636),(502,7708187255893969360900892949757981),(511,1585329197751656527),(512,65289926922153753148399701),(513,8302034751047588905101),(518,1657386791655301168),(519,1657386792527716400),(520,9298289539815883579548),(522,9298280532063650848808),(527,1126013719048093846),(528,131407076188334),(529,15436669071),(530,140754468593854),(531,436899197473046560),(533,986405429000274077),(539,4612194980717195272240),(540,13577312605488041173069),(550,125358822826131),(551,932349587208978577),(554,12544263398417475207174),(556,41376541938036720060773761540436590624),(557,4612122919274396745760),(563,10134536324),(564,981902380739747986),(566,6567603902323341697076),(568,15238127624041353854998),(570,8486502193432945229981),(572,186923755413555),(573,9445872495206566863053),(583,1540282755446136839),(584,12618126940854385426454),(586,14966907031),(587,5111721884058794669231065699426444),(594,126457864577158),(597,616559429417515793376991125544),(600,563012082606989397),(603,1531276106215890964),(604,2535581007851886648684505389809719),(607,2924897),(608,1585320400987480096),(609,138552828133500),(610,1333091880732508167),(611,1126023616599310493),(612,15101288661),(623,1139529467276009619),(630,1135030266232471708),(632,193520556818449),(636,71946493676245762537683182017566621702),(637,32040039506532928642973762),(640,1040455223410811063),(643,1918587496001439842308),(644,100615448461398),(647,990895282651799685),(660,186922815889476),(662,62129185677397),(668,9445746397715736666272),(670,1187975),(674,16913375373),(676,72241545478791057224630304),(681,4169459609947844509728),(683,34155733378734739530481672),(685,9445872513348978540757),(686,31133455808773399570071559),(687,1049457474729033893),(696,59485244978705468047377955252112670764),(700,7181353014),(702,1139528367697264668),(703,139104932561005),(704,15237506057473788264470),(705,9445732883066818846870),(723,508960088233738272),(724,71335183610391405943095382),(725,860240860510814240),(735,13429734148748914237484),(736,13429788193594314162220),(737,37480722248663321169739820),(742,138554371571884),(746,1648379043718479918),(747,34155881083294467783729181),(751,131407076245678),(752,6247616059698610531864942471454761),(765,3800421130838347161622),(766,16711868576),(775,4169419078102162186310),(779,4612194980717195337781),(783,62128917037073),(785,1139532766214004893),(788,1035932929870848134),(791,963850594338021462),(792,4612194980717128302677),(795,8191286718314249896081),(801,9335178530960543686844),(802,1819512527802261548),(818,9335083949870810767524),(820,3099179116718851145732),(821,1022660577868606779893926428694),(822,1769950938648330244),(824,562996686692458516),(825,1751958533056086060),(826,1823994134176776196),(827,68010268680586249578455185),(829,1878069768117198868),(830,1153060604975915181),(831,881501563282706316697627066372),(832,176479200354336),(833,1445717610041311280),(834,68725181423645),(837,4612194980716322881584),(838,3318031),(839,3481873),(840,3514641),(841,1769972931565568044),(842,1540282755446136851),(843,999912927468421255),(844,421967749281364232151374739157195912609813),(846,2629943),(847,945856537599066259),(849,3547421),(852,3252517),(854,963863238788849750),(856,3252519),(858,14942159957622517809158),(861,77380587016797653790228512),(862,118761685950660),(864,3547433),(866,14499618272979467206722),(867,1783483730447679532),(868,14942340130748496445506),(869,1819512527466643500),(870,1842030525603495980),(871,4612194980717128024096),(872,14021056788619625930829),(874,4611965271844411719712),(875,1441205211099373585),(878,3547445),(883,3547447),(885,119687567288493311217205314),(886,1387177408666705956),(892,3547457),(893,3252549),(894,4612194984562935537696),(898,136354543165644),(900,1481740908830965798),(903,1896082519909613618),(904,14610298737421724516418),(908,15385147569556372815908),(909,262474421489161483201370275844),(911,4169401036213244305413),(916,255041945254946268964603609110),(918,32040076422541273222185026),(919,100616992293026),(920,8597155632980245840053),(925,65289779514860191496683665),(926,15101255827),(928,9798992004),(930,1878060425020088388),(931,563009333962252373),(932,3481957),(937,3481959),(942,2271899778577775274351287710793772),(946,963850593599782998),(948,14496702576),(952,3481969),(953,1878069768117198884),(956,15237573608719084118071),(957,208915598696508),(958,1008886589873487968),(962,76171514145718916993065096),(963,1031448572636463213),(964,940903648830014760769888952380),(966,1878069771674361941),(967,13134568224770857803817),(972,24696938593),(973,169881325183012),(975,51177427936563469212387987540404125700),(977,141304090525920),(979,51177427936563469212387987541813526534),(986,855770250930708622),(990,563017030140936221),(991,1657456062095958064),(993,1950127365711699985),(1003,262463237744567271133242507268),(1009,1035946675980648595),(1010,74962108715263623284949125),(1011,13134545706772720951337),(1012,76170222351147474696445993),(1013,1441220607818833937),(1014,136354073264332),(1015,229254953082916),(1016,9187437916043837841521),(1017,307042076661112988414421516332),(1018,9445746394417134674080),(1019,563017030140674077),(1021,3579091735399373602836),(1023,68727060406304),(1025,9445746396066469290144),(1026,67103315912816914985099409),(1028,194072191590460),(1029,15101255878),(1030,1139547059999383758),(1031,454911396825137160),(1032,15237402456538739040278),(1033,118211594469526),(1035,11437445226701466705942),(1047,117110270566547),(1051,7707625166437311091212177925062700),(1052,8264934066527696724103),(1055,140752388317374),(1060,2150098843603716459575852614696964),(1062,4169401061504629309457),(1063,71946757446614276297152795970059370525),(1064,1491011),(1065,12545173125540996358164),(1072,1657386792527724585),(1079,9445872501804441993429),(1081,463926292795531305),(1083,125906229469331),(1084,67),(1085,824256599887724694),(1086,15385629518489786556469),(1087,17181909205),(1088,1657393389933207569),(1089,7707625168553521625392432726638641),(1093,136349240836228),(1094,119990499674617629110607904),(1095,99517749076101),(1101,1441214007326769193),(1127,13429788191944442781740),(1134,118757793079431),(1136,1657386792661942317),(1140,1540287703718486098),(1141,12618036870511105556559),(1142,76473782579684614330622005),(1143,421967748591700400767235875257951832915972),(1144,99517413433477),(1145,76472675419212386325897349),(1146,1117016417277452433),(1149,14021056788619290386500),(1151,3416421),(1152,1130507972356915350),(1153,1153040266292764879),(1154,3383639),(1155,1116972981668618372),(1156,3383607),(1157,3416445),(1158,4612194978516762591264),(1160,120409275211926),(1161,8486430124843791212694),(1162,563003285104361501),(1163,120960977666261),(1164,138003475005653),(1166,139104060448981),(1167,186922815889428),(1168,14497276114),(1169,37783470270965980770877486),(1170,1135012121605980316),(1171,3121521),(1172,8523395679932774629508),(1173,981885336094474395),(1174,13208377720165559361615),(1175,62129655521297),(1176,3121473),(1178,3210102794234831904775),(1179,31133418915285253828640790),(1180,67102135271651103778979985),(1181,4611965271844411670550),(1182,4612235490570833117220),(1184,12282282134),(1187,12282380438),(1188,3416405),(1189,309519165997544756919495245870),(1190,3579091736498885148704),(1191,3514721),(1192,2892097),(1193,4169401061503286976544),(1194,391859900382593053),(1195,1139547610761502877),(1198,122113314206249756458745885),(1199,193521630584926),(1200,58492522465415955934092620724577951773),(1201,279808000370424893023302664236),(1202,68010194893606654997430422),(1205,10537320584),(1206,999885439275024526),(1207,1860020734655873062),(1208,3023207),(1209,77380403112365700767121565),(1210,4169401053806705582112),(1211,262470492037476332793191841836),(1212,12617949331),(1213,14765711573),(1214,563012082607071261),(1215,37783101282034714451509280),(1216,100617462030469),(1217,9445872513899069612189),(1219,125358352932996),(1221,262474118076930293647676858374),(1222,3416373),(1223,1391667815899611156),(1224,3579078225700204052500),(1225,4612194978516963762205),(1226,3800421137435417001991),(1228,139104932896937),(1229,124831036734132739109339158),(1231,29319919505398867809271830),(1233,105015642783906),(1234,2213848007116409045024),(1235,3579051200253008281620),(1236,3514709),(1237,1391659019605147668),(1238,16980582632),(1241,3383655),(1242,2941285),(1243,116010759012502),(1244,9335052421375286984858),(1246,140752589619408),(1247,10134519894),(1248,116558367064148),(1249,1153058958459805847),(1250,8486475169637499928726),(1251,136903493132438),(1252,2287643989510319243286),(1253,1445688469291941908),(1254,53198639728292136364343429),(1255,31133049903827740552118294),(1257,16912449632),(1260,1139547610358988974),(1261,3136315816840482070533),(1264,1589817401732931613),(1265,136903493566660),(1266,3449161),(1268,436893149017931784),(1272,972894629648212101),(1275,1139514621721690274),(1276,3449129),(1277,1657386792527863825),(1278,4169450593402741030960),(1280,4612235510914549940284),(1281,4612235510913610252320),(1283,1387141674270367780),(1284,11990861078954968186946),(1286,12282405028),(1289,139102919516317),(1290,37783101282035265012547652),(1291,1396149973036736550),(1292,1139514621251829917),(1293,13134536681430517702697),(1297,140754468847806),(1298,3514711),(1299,53330340814865),(1301,10920927384338698674214),(1302,824253301151514774),(1303,1531270608053510173),(1304,4612172460518827065376),(1305,16778911919),(1306,20771337609746078179427951922915835932),(1309,1540282755446382662),(1310,4611965270744698748960),(1311,2287666510258040471572),(1312,815247201072857245),(1313,8117414164280642871441),(1316,138000387637410),(1317,10921436354321060249608),(1318,4169401048307872350216),(1319,1031444175731146949),(1320,1711436586065731629),(1322,3514697),(1323,2695465),(1324,2951794330158475034632),(1325,186923755413524),(1326,186923755413586),(1327,3121493),(1328,14021056788617746677780),(1329,999901932352151702),(1330,16712007905),(1333,1013428677709676701),(1335,103366375415972),(1336,53171412006152339592386521243599503389),(1338,139100368904339),(1339,1540287703248683030),(1342,140754468716734),(1343,1612356293946564646),(1344,93700975464149376611794982),(1346,1878069769795043388),(1347,3023201),(1348,4169450602749797728288),(1349,2582850441485029261320),(1350,508960088904695816),(1351,4169419077552741859360),(1353,8486006732595835609110),(1354,141303955292272),(1355,130868175544350745624223752),(1356,14698586269),(1357,8560320698774472466596),(1358,4169401056556021448724),(1360,4169419077552741957661),(1361,10920981453922841731110),(1362,1603343596529541197),(1364,3481929),(1365,67404108418090684514402440),(1368,1153060607727411364),(1369,139102516584605),(1370,8523409190731657134287),(1372,1391667816772050980),(1373,3481897),(1374,13208332683068834242601),(1375,113260906021007),(1376,137454927200439),(1377,136354811273397),(1378,9445746394417134698656),(1379,15973703870),(1380,186930197864530),(1381,117661570228358),(1382,140754267414711),(1383,8560320698775009263749),(1386,31133566489222998084861974),(1388,10920927384338228887560),(1389,15973728443),(1391,1031445275444158597),(1392,1139537164663185614),(1393,1031441426817859781),(1394,7637744768020833730696),(1395,139104865665236),(1396,16712007893),(1397,972865489570136150),(1398,176478126473248),(1399,436893148481191968),(1403,16712007895),(1405,14496628769),(1406,29319661241973535297241117),(1408,7674566190327676371077),(1409,9335043388883439165585),(1411,7674732831760427630725),(1412,508966136084504593),(1413,14020088513050473963580),(1414,14496800918),(1416,7010483410271739207822),(1418,3800421122591674408982),(1419,138003474981060),(1420,7674638256168252833927),(1421,69521019978091384634785926),(1423,1153045214430691485),(1424,562997787881807901),(1425,10738647049),(1426,10737606665),(1427,76170444013856571874582668),(1429,463918596079403028),(1431,1031448024223228109),(1432,972877037261029509),(1433,33551602663459632861003820),(1435,11806479219254102499369),(1436,1071983720074371111),(1441,435580207154399965940830382027568541188128),(1444,66497856838297223435649181),(1445,92368641335345),(1446,1035945576267300947),(1447,117655261208647),(1448,37783101291044111051563044),(1449,9445804949457486725286),(1450,124807187701924),(1451,1477242804748034056),(1452,15235195044),(1453,1126026365579485344),(1455,1441220604396478512),(1456,1333091880732508177),(1457,138551150108828),(1458,125906229543045),(1459,972865490509766789),(1460,7674566190327542120583),(1461,11437373169107428777991),(1465,1648379043718619182),(1466,8117540287060575830148),(1467,8117414159882596360325),(1468,1612345298226176038),(1471,6494006103054195196039),(1472,1139534415280120018),(1473,9150657041529354633318),(1474,972894631594369157),(1477,14497013920),(1478,238057085599776),(1479,1499314),(1480,1499317),(1481,1153043562075881634),(1484,563012082606768145),(1486,7047444454062500708488),(1488,193520556679200),(1489,1477242806694608904),(1490,436893148883714056),(1493,11363649245956488470569),(1496,815247201609728157),(1497,122060555919507),(1498,1441214007192395808),(1499,11363649242107862032389),(1500,1396163716931960851),(1501,118209647976595),(1502,1648378493358686247),(1503,1396163717401862163),(1504,136354408882380),(1506,137454927142975),(1507,235851754373152),(1508,8191210140627239051399),(1509,140752387432511),(1510,13208332681418425950249),(1511,1008885487810977801),(1512,4612194981816908152849),(1513,767588112254400789469995507721),(1515,1585329197751574560),(1516,14315123789751604518916),(1517,13134644792563942072388),(1518,126457663250599),(1520,68916889244808477129572509),(1522,208915598377019),(1523,136353871487108),(1526,118780872923779590154469442),(1527,1139542110049312935),(1528,1441220603456757777),(1531,1711543788650209312),(1532,25502392379),(1536,569517103203430547493825347719),(1537,9298285049410932687038),(1538,16711950551),(1539,162730472669201),(1540,76170591758970140204089500),(1541,1819512527466668073),(1543,130857119236286),(1544,186923084324932),(1545,1139547059999326365),(1547,1026939476592181380),(1550,846779545021554828),(1551,69218862224589580804358277),(1552,7010614031154278482062),(1553,139104932954300),(1555,13577366650332836921392),(1556,8707894651364148945029),(1557,1657454962584330281),(1559,14647106643980540108804),(1560,16845807780),(1561,70126220933327874010955926),(1562,140753461821563),(1563,15385399777732575535172),(1564,1603340847884836949),(1566,1000287590490664064107285938198),(1569,1589797059492626440),(1570,3579091735399373209620),(1571,1153058958997176526),(1572,75867696095160893629923471),(1573,69823657410009289765077124),(1574,8117490733720645378193),(1575,140754267521199),(1576,1139547607204798626),(1577,6493974569610130817159),(1578,1603350193599430733),(1579,136904164704447),(1581,123705595445384),(1583,1396172513025081391),(1584,186922681647181),(1585,7261379967809664439706084396597314),(1586,1126021966526398639),(1587,1153043561941565590),(1590,1139528367697477686),(1591,17181909207),(1593,122113314206249756794478624),(1594,11363757328498919055401),(1596,136903694188640),(1597,92369111253032),(1599,1139534415280120004),(1601,71939609662750368669941926),(1602,2040033),(1603,118759538180231),(1604,1540298698834763798),(1605,10738606215),(1608,999917878962176183),(1610,118757994406021),(1612,12101573074643205824517),(1613,463926293265309781),(1614,9664471121),(1615,14496702599),(1616,1612350795918622799),(1617,202866405539872),(1618,4169459609949052469280),(1619,118757323317381),(1621,14496825479),(1622,1657386792661942313),(1623,77380034145969475148890263),(1624,14497276064),(1625,137454457438383),(1627,9335178527112722612397),(1628,34156213151733582917926950),(1629,3579060210201847570461),(1631,228702579818544),(1632,76473782489599975722582173),(1633,114861161295153130604298278),(1634,37782732315622545310580774),(1635,87970997739653),(1638,972895731307823254),(1644,3800484189481279455252),(1646,119997989111270446650196038),(1647,136903492862048),(1648,436899197472735254),(1650,1126026915805282482),(1651,1387141674270367764),(1652,563012082606710825),(1653,1477242804748230673),(1654,837766848812695697),(1656,123709554827400),(1657,262474118076966323544475885574),(1658,1035947775090065607),(1659,123155436830816),(1660,193520556818461),(1661,446468079699696563647250194224706793029698),(1662,1153043562142892182),(1663,123709823819986),(1664,136903627808964),(1665,208915598770229),(1666,8301967182757513920662),(1667,125906699329705),(1668,1761493),(1672,11363577188362316300317),(1675,1540353673946349590),(1676,140753462108350),(1677,9335178530960543547549),(1679,9298226487219660783773),(1681,972895731106570390),(1682,1896059428286267400),(1683,76170886956420412948971652),(1684,11342626961),(1685,139104932839614),(1686,118761551708365),(1688,12101573072442370629649),(1689,2287666511357552099350),(1691,13208868660355175080006),(1692,1441205211233591313),(1694,15385147566807593812028),(1695,124825649622825273462874167),(1696,999919528296767623),(1698,16980582616),(1699,16980582615),(1700,1121518367436087431),(1701,1914091971422199856),(1704,37783101322569309785456700),(1705,120411020501147),(1707,5111684741020732039568157238689925),(1709,118757993406473),(1710,1013430877135978650),(1711,140751515803838),(1712,8302034751047790600349),(1713,1441205211233746973),(1714,118761685516424),(1715,202317723713553),(1716,138554371571901),(1718,508960090515554321),(1719,14228693133),(1720,2695489),(1721,927853683961716870),(1722,8449626711987857039533),(1724,3099179117818564100100),(1725,1950120765085261856),(1726,139103120580719),(1727,123709554925718),(1729,12282380454),(1731,15101264022),(1734,16980582613),(1735,1441220604396478496),(1737,421967749342159458715783104809592705564676),(1738,8707894651364685815941),(1739,972894629648474259),(1740,1153058409375604949),(1744,15089819494550180372486),(1745,999917878961823879),(1747,139104932921557),(1748,9150593984538441154710),(1750,7896161312438114230322),(1751,136904567357609),(1752,1878069767647412269),(1753,16040902799),(1755,10067517576),(1756,1603336999258464292),(1757,139103322169557),(1758,14161453220),(1761,1657386792662081584),(1762,124809335447748),(1763,208915598630972),(1765,14564368470),(1767,136903760986196),(1768,136903761199188),(1769,139104060407996),(1771,1076464776828543126),(1773,1031427680908656753),(1776,2150158272886700134584118252052486),(1777,767611684168060962188527058950),(1778,51177306242105847302383458256748167174),(1779,9445872513899338244253),(1780,1117016417478811854),(1781,837764099563708551),(1782,8191210155471317213326),(1783,14966947936),(1784,1139536064413335652),(1788,8264704350507080786002),(1789,1067474069577007261),(1790,116010960257179),(1791,999917878961766535),(1795,76473782525628771802038429),(1796,9224444015624163000482),(1797,16845824150),(1798,12752183443),(1802,10920927384338698674184),(1803,186922681139205),(1805,11437445230550093045801),(1808,1477237308465479748),(1816,3984951637365066612804),(1818,229256563998773),(1819,1878104410854039637),(1823,3136189716049103593478),(1827,1860043277261791270),(1832,208915598884893),(1838,1657386792527724561),(1839,12819202210),(1840,1441184869329002535),(1841,208915598762037),(1843,12282405014),(1844,208915598770235),(1846,1333091880732368901),(1848,1387137825308483604),(1852,208915598770227),(1857,13208364209364596613161),(1861,32039855025580842439712786),(1869,463926292795531286),(1874,981897982156013608),(1877,886453927976544622506294968343),(1878,7231862353554427674757),(1880,435612606965043339685143058709363996901382),(1881,1819512527668027438),(1883,14020912673427993042980),(1884,13577312604387119980577),(1885,1540278906819895303),(1894,10805313564),(1895,10804756496),(1897,92369781587996),(1901,6494042131851214160008),(1902,6936754982421794078853),(1905,591804860204249767501827850386),(1906,14315123785353289572356),(1907,7305698876042572267655),(1911,1387164214124494893),(1915,110628149976019908373700661),(1917,76472675441738631538278557),(1920,981897979001675909),(1922,11342708871),(1923,196269604249682),(1924,32039855016569794759639046),(1927,1499302),(1928,82472499675164),(1929,5534635764444450693141),(1930,549700692219197857197966205078),(1932,16644825292),(1934,16644235396),(1937,119989687923298944350830596),(1938,139100368961693),(1940,8191210140627708829838),(1941,13208377720165357772847),(1945,16711024736),(1948,92919269867653),(1949,1117011465582215300),(1955,382851051994652701),(1956,9224407986827613700246),(1957,7464206540632769634495988763213872),(1958,1116979029653635204),(1959,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9062dd843b1461 0x4f6752813d1049 0x28d421e81250a4d 0x20b440f8b91103a) (w 0x1c42092c0051056 0x243406586eb08b6 0x20c4092802d0642 0x1024096882d103e)) (q (w 0x1054067813d104a 0x32e41a8021048e 0x11641d0832105b1 0x49641180051056) (w 0x46c08a89f118f5 0x16ec34c429f805a 0x19ec3b98d0317ee 0x1cd437c86e71216))) (q (q (w 0x20b421a85270e7e 0xa7c1908b8b103a 0xc0e4118ed3095e 0x223432287ff1061) (w 0xc0c27a86eb0d92 0x2094416881f024a 0xa7c5c5881d0812 0x4b44118ed3095e)) (q (w 0x1054010813d0196 0x860678835048e 0x242c31985f30699 0x33e2065c0051056) (w 0x20c441280cb0e6a 0x91c01087c1018e 0x34479140cb906a 0x38c17486c701ae)))) (q (q (q (w 0x3d24157834519ce 0x12bc2558411103a 0x20ac3e087ff0a36 0x9941a186e1000a) (w 0x220c3cb86dd06c2 0x20b406584f709ea 0x2d2c412817b103e 0x31c41886f106ce)) (q (w 0x91c20a80cf0042 0x1aa43754125906a 0x35c2d885b70352 0x242c33d87731a06) (w 0x32c3428823024a 0x2094416881f0ffe 0x8406388310f82 0x32e41a8247019e))) (q (q (w 0x1e845a584431229 0x49641184af02a6 0x1b24617866b0ddd 0x13dc38d86eb14e2) (w 0x1c6c16c413d89ea 0x364069813d08b6 0x213a09ec90d0ffe 0x31144c8872109ee)) (q (w 0x114c486813d08e6 0x207c5c8881d024a 0x2094002882b105a 0x31c41880cb005a) (w 0x91c06780210f82 0x1e5c5304021906a 0xcd401640c78e42 0x33e0dc802c8197))))) (q (q (q (q (w 0xb12092c1ad0059 0xb5c016413d858e 0x6e616d802c835b 0xb2123c8f10059) (w 0xae401641b38366 0xa7e163833c84cb 0xb215cc2bb0059 0x6ec01641b5836a)) (q (w 0x6fe0df802c8377 0xb20e0c2c70381 0xcdc01642bb8672 0xb5e537802c858b) (w 0xb216cce670059 0xcbc01642db8f0a 0xcbe33e802c8607 0xb219ac9250059))) (q (q (w 0x2cc4016433793ee 0xcf65b2802c8673 0xb21d4cb550059 0x2eec016441196b2) (w 0x10ee5f7802c882b 0xb222cc9830059 0x223c01644639a0e 0x122e43b802c88e7)) (q (w 0xb2249cd970059 0x2ec401642838506 0x12ae4bc802c8943 0xb225aca410059) (w 0x3c9401644d39562 0x13fe559802c89fb 0xb228eca750059 0x25cc01645219586)))) (q (q (q (w 0xd3e163834e8a47 0xb2295cd950059 0xb1c593453398a2 0x1566398802c8a9b) (w 0xb22b0cc290059 0x654016456f9aea 0xb7616e802c832b 0xb22bbc2c71aad)) (q (w 0xb1c68f457b9bb6 0x4be097802c8b0b 0xb22c3cc310059 0x2604016458b9b7a) (w 0x164e4f8802c8b1f 0xb22ceca0d0059 0xb1c01b410b8216 0xb1e71b802c806f))) (q (q (w 0xb22d6cc370059 0x1640164035806a 0x40e081802c80b3 0x442016c2010059) (w 0x1444b42018a12 0xabc68845bb913e 0x81459c83ca8b97 0x1344271801a8bd3)) (q (w 0x26fc04f89cc89a3 0x1f340298d29050a 0x1e4143816902de 0x19743d1865a80a7) (w 0x16ec00e88a68bd7 0x189c15c860a8c1b 0xc0c52184a08c83 0x5e60bc8f288c8f)))))) (q (q (q (q (q (w 0x8ba325c4ad14d5 0x34181422f8a2e 0x131433a405980b2 0x68c5a844c59092) (w 0xa644c543298652 0xc5419183a3051a 0xbac408836505f6 0xbae482816f1ac6)) (q (w 0x9217dc5d90bd5 0x17dc5e683ef13f6 0x234c53b83a11c42 0x29c4175834305f6) (w 0x238c21e888911b6 0xe7467089b3120a 0x203428c88bd02de 0x1cfc37386f90e66))) (q (q (w 0x1ce43b8873713ca 0x5bc471843d0a4e 0x17cc3de42eb917a 0x3ae00e80ea8747) (w 0x19464c6894910a5 0x34ca329c0f7093d 0x22ba335c2af063e 0x22c2337c8a7000a)) (q (w 0x6643c446799a8a 0x1a1e64288ae8cfb 0xb6a34cc5b10e8d 0x122c0da86ad0822) (w 0x144538699114a 0x1eaa16dc8af0c56 0x278c1bd815317a2 0x22944568005114e)))) (q (q (q (w 0x182423989be8917 0x165435681170916 0x22446e78ae90926 0xb6e45788ad05b6) (w 0x38c1b3836b05d1 0x45c37886e102d2 0x305a1b5c1910236 0x1dc356847388c2)) (q (w 0x22945a8819906d6 0x373c5748595115a 0x22bc00288a71122 0xdae16d8321055e) (w 0x1445385430c2d 0x1dc475c448b915e 0x28c43cb87930012 0x124e09883210c6a))) (q (q (w 0x281c30bc36f1dc9 0x2606e86dd0012 0x371c2f88ca109f5 0x1d5c3cb851f0c66) (w 0x16dc2dc80090e7e 0x122c21e81310926 0x229c0fb886d1152 0xdac16d8321000a)) (q (w 0x22b434388a3115e 0xe9401483ea8013 0x1fbc52d8ca1154a 0x22942a18aa1151e) (w 0x23fc4d989ad0b2a 0x149c39a87331292 0x229c21e88a902de 0x28cc50c42db800a))))) (q (q (q (q (w 0x188431e863f050a 0x149c02985ee86d7 0x1d143d587350eda 0x1a1c451843d125e) (w 0xdaa029c381115a 0x165445280530b5e 0xb6c3e689ad0cbe 0x1a1c45187f9115a)) (q (w 0x14e00488b1115e 0xb6e3d5807905e1 0x14c6e78679115d 0xb6a004c8af0012) (w 0x18d43c987711102 0x229445685b10642 0x2202029c8af1b5e 0x14c33c42db8eda))) (q (q (w 0x26644524053915e 0xef44d388b10702 0x22b406d816f087a 0x5fc03c8200877b) (w 0x373c1de87cd076e 0x228c004885700a6 0x16a2100c8af0d0e 0x25245428a5d06f6)) (q (w 0x7f42f985af0e6a 0x5c41908a031462 0x255c516448b887e 0x1fe4456892f0b5e) (w 0x228c10087ab115e 0x2442b85090d0e 0x16540d8848a89f7 0x25245168a5d114a)))) (q (q (q (w 0x280c0fe85f30e6a 0x142427d88b10642 0x373c00488570ff2 0x10fc0b888af00a6) (w 0x1a1c45182010f56 0x80407a8f388403 0x1f32100c00910ae 0x14c6e78201077a)) (q (w 0x14e45786871146 0x163c100c50905b1 0x26004885700a6 0x1f345f883010ded) (w 0x5ec3d5829702ea 0x1a1c4518009104a 0x1bcc4fc8b6080a7 0x22bc1eb8dce85b3))) (q (q (w 0x22c434388a31a8a 0x5ec3d588af00a6 0x215a180c009104a 0x292c0e381cf1e1e) (w 0xc7c36b86f313f2 0x1445381750f9a 0x1eac004882500d2 0x22bc34388a302f6)) (q (w 0x73c2998856877b 0x1fe437989f91496 0xf5e4128005114e 0x6640e782d710ad) (w 0xb5e41282071496 0x17bc1f8826d0b85 0x1a443bb80ad0156 0xc4416b86bf0d82))))))) (q (q (q (q (q (q (w 0x34e41b3828f05fa 0xa5c00288a707ae 0xef445688b1104a 0x1a421f83010a96) (w 0x209434388a3115e 0x5d43e681690012 0x14e029817b0f56 0x322c58d869f0ec9)) (q (w 0x14c00480050ff2 0x2b645783b701ea 0x9b632f83551445 0xd544a0827d13b1) (w 0x22bc136800501ea 0x107c6c983e684db 0x38c0cd80231e92 0xba40ff8a4b0686))) (q (q (w 0x1b9c36086dd142e 0x32e46e183a50eee 0x1a1c451886d1152 0x1445381cf00a6) (w 0x18841368857055e 0x20944568299115e 0x15fc2f741ff8012 0x1bbc44d843d0622)) (q (w 0x386c37189090ee2 0x7fc2e78a230686 0x1445388ad0532 0x2441286871146) (w 0x22bc32f826d10ae 0xb344d4847883ff 0x22b216bc79b0e96 0x7fc41288a50fd2)))) (q (q (q (w 0x21f454242fd8012 0x18c52543018642 0x22a437086b91b26 0xef641281cf10da) (w 0x258c6e1897114fd 0x2fe431983d78c36 0x16e42db83bd1216 0x4c421e80dd0926)) (q (w 0x1a1c451886d1b9e 0x73c0ff88b10642 0xabc4578005114e 0x2441288ad0532) (w 0x18cc1f783d6877b 0x2a146d88d0317f2 0x14453886d1216 0xcc21ebc2990642))) (q (q (w 0x1b8435c8a4b17a6 0x22c402983d707cf 0x73c34388a303fe 0x144538009104a) (w 0xef445682af115e 0x73c02983e687af 0x144538009104a 0x29321f3c8ad115e)) (q (w 0x73c5e98d93074a 0x2baa1f7c2990e3e 0x1b8c55d8a4b00ba 0x6643c4839307de) (w 0x242c6738a0718ea 0xf5c44883e7131a 0x14c43688a9077a 0x22c419086871146))))) (q (q (q (q (w 0x229c0e782fd03fe 0x22b415788af000a 0x1eaa17ec009104a 0x24543e68a27015a) (w 0x215c456843d0532 0x7fc458832105fa 0x2441286871146 0x99440b8856815b)) (q (w 0x1b5a0ffc825055a 0x38c17483110d3a 0x454156857b0f56 0x14c0058339192a) (w 0x1a1c45188ad015a 0x144538825039e 0x452174c009115e 0x18542cc82e9137e))) (q (q (w 0x215c457800500a6 0x30431742e98012 0x1eac2e986cb0cea 0x7f46e182910e3e) (w 0x253c3bb845517f2 0xe941cf89491216 0x293435c86bf0d82 0x21b4454805d1496)) (q (w 0x228c456843d0532 0x229c41281cf0d0e 0x373c0048857000a 0x3ab217ec8af05d2) (w 0x289c54287ab06f6 0x15ec0ff83110dc2 0x26fc005833d037e 0x1f3417e811101c6)))) (q (q (q (w 0xba46e789150516 0x22bc0298005114e 0x10f400488250532 0x2b434388a3115a) (w 0xa0c23688a480a7 0x22b44578005114e 0x804056805304ca 0x22c2029c0ad00a6)) (q (w 0xcda0ffc05304da 0x197c5118c2306ae 0x329454485cf0b5e 0xa6445780ad0ff2) (w 0x22b421e8009104a 0x1a1c45180531162 0x80634388a302de 0x66419886c103a1))) (q (q (w 0x10f405682bb09fa 0x22c434388a3115a 0x14453882500a6 0x240ff8857115e) (w 0x2410087cc8013 0xfe15e803e8013 0xbe2029c2770cb9 0x97401c40ad9346)) (q (w 0x219a0dec1bd0ad2 0x5a0e8c7c50656 0x20ca00bc46108be 0x6ec0d641ff8042) (w 0x21403985768403 0x9b62718c4c84bb 0x82145cc851065 0x20cc14588271a8a)))))) (q (q (q (q (q (w 0x24e2010c833095e 0xba66e9833b0a2e 0xf0a17ec4310bc9 0x3aa19cc37d086a) (w 0x108c0b2433b9642 0x35bc1fd8496877b 0x18ac0ff43d789da 0x20ca0ffc28b104e)) (q (w 0x3ac41288351a8e 0x86010882303fe 0x1dca0ffc23108a9 0xc846818a850aa2) (w 0x5bc54e428b9216 0x214426286ca87cf 0x321457343ef85c2 0xd141f741c38386))) (q (q (w 0x1c1414043f1868e 0x135c330891d0b8a 0x14921fdc66110de 0x1ccc260896109ea) (w 0x20e222fc43d0dde 0x12b41fd446d82f6 0xfee2428ae7102a 0x222c56f88f30269)) (q (w 0x11f426f88dd0e76 0x121457384e5102a 0x5c20b8ee688f3 0x3c74240846106ee) (w 0x2d403e8085130e 0x4d403c82a10312 0x139440a8b03013a 0x222a0c4c48515ce)))) (q (q (q (w 0xd5c0ae811f198e 0x139440a8b03013a 0x1ee429e848515ce 0x22f40b787db02e2) (w 0x222a0aec16907f6 0x180402943779766 0x12040a780b5173a 0x3c74087839300fa)) (q (w 0x27423c818902ba 0x1f6c3dc84e51606 0xfec45e816f02e2 0x1214573881502d2) (w 0x180465988d280a7 0x841578481162a 0x23cc0a782bb0726 0x2c0c03e850f0312))) (q (q (w 0x1214573881509ca 0x3d44328f1d01c6 0x1124583414f82f6 0x4ac24083df07b2) (w 0x320aec2331bfa 0x9c45c1418982f6 0x371405a821104ee 0x3c641c7808111c6)) (q (w 0x5740c484f3092a 0x3b4071805315ce 0x22f478e8073090a 0x2740a7817b07f6) (w 0x38c2428ae705d6 0x1f6c1fd80f510ca 0xbac573415d829e 0x12020c4c3fb090a))))) (q (q (q (q (w 0x1fc040818d002e 0x146417d84708103 0x162c335845f0686 0xcc040848108a2) (w 0x236c444807f031a 0x3d44328f1d01c6 0x20647187db117a 0x92c0c6cadb19d9)) (q (w 0x63409a42eb902a 0x205417580390726 0x106420d848515ce 0x5ec04f8b01016a) (w 0x55c4dc418d80e6 0x442248b010296 0x460bd8481071e 0x84c10485890bbd))) (q (q (w 0x352a0abc24b05d6 0x29c432286f5052a 0xa7c56d866b0b9e 0xfdc321833704a6) (w 0x238c40a8157017e 0x1214573838f0072 0x236c44483e90d92 0x22f41ce87db19c2)) (q (w 0x55c279899e82af 0x18042288605002e 0x2040c68acb0022 0x5740c488e3087a) (w 0xfec45e814f0fb6 0x14c573817b00e6 0x12140798f1d01c6 0x4d2008c0f510ca)))) (q (q (q (w 0x44457405380f2 0xf64225401181ee 0xf5c0a1408187be 0x110c0b68526826b) (w 0x252448588fa829f 0xf541ef84ea82af 0x6c6f3829e82bb 0x7a411482330166)) (q (w 0x144ec84251a56 0x3972059c65f0c42 0x11c1e4416d8882 0x18da0c4c063008f) (w 0x884010418d82f6 0x6d60da802083d3 0x6e2104c609067d 0x10fc4d34213857a))) (q (q (w 0x82424d42218702 0x13e07d8117009e 0x6643f742098012 0xa7e231824f1192) (w 0xa646e18bcb06c9 0x1be414f87710042 0x149c39f87350e72 0x13a2175c8e3087a)) (q (w 0x191c0918b6907ea 0x319c67e80590106 0x5c43ed87b900da 0x199c175816902de) (w 0x145c07d800f0c56 0x6b2175c8bd113e 0x20c3048b7f0496 0x28cc72f849f00b6)))))))) (q (q (q (q (q (q (q (w 0x2643f68165075e 0x65c5098d2900da 0x5bc0b887db0f72 0x188407d800f02d2) (w 0x59414c85aa80b7 0x92e69480990042 0x2ac65686910ee9 0x59432e80950b9e)) (q (w 0x84034861f0686 0x1ee4782829d087a 0x238c21e80fb0496 0xbac097805b0c42) (w 0x129c45e84a30a2e 0x232204ac0090412 0x1dc4010824b8536 0x1b0414f82c713ca))) (q (q (w 0x1cfc39a87370e72 0x2540bd87b90a4e 0x4bc02d88e3087a 0x128c44f851705d6) (w 0x2410484a7117a 0x222c78e8bc880b7 0x46c0178740812b 0x1c4010402f9956)) (q (w 0x8260e78a5880e3 0x1f8a14fc7930c65 0x3c6254800501e2 0xb1e2578b8b10b1) (w 0x3d3210ec21d0041 0xa46bc42eb8132 0xebe1f9803885f7 0xf7e28685130035)))) (q (q (q (w 0x204a1fdc17f198d 0x5fc5b3441781ee 0x106e0398eac8833 0x24a2212c005188d) (w 0x1684599445f801e 0x11c60028c0288c7 0x1d720eac1d50ab9 0x168409b44798b3e)) (q (w 0x6600c8034826f 0x3aa01ac0050bd5 0x144423a448b998a 0x124e0bf873a88eb) (w 0x162221c4431099 0x5dc323405982ee 0xdae007836a892b 0x4ea001c19d0005))) (q (q (w 0xabc61e413b8486 0xa8e15180208487 0x820d7c1af0041 0x16540104125824a) (w 0x13062c88020892f 0x82150c2a10041 0x1dc010407980f2 0x1d603a802080ef)) (q (w 0x82037c06f0041 0x77401041b38366 0x77e0ef802083bb 0x820f0c1e10041) (w 0x79401041e783ce 0x6c60d8802083cb 0x820dbc1b70041 0x82c0104215842a))))) (q (q (q (q (w 0x78e0f180208417 0x7c2010c2190041 0x7dc0f941f183ee 0x7160fb81c483e7) (w 0x166a0e0c1f70381 0x7dc2cc421983ee 0x1ee0fb807a898b 0x7020fbc1b50acd)) (q (w 0x7062b1856704ae 0x1f5a13cc27903e1 0x99419f44df80c6 0x13b619c8c6289d7) (w 0x1fc1518075017d 0x78e0f1874089f7 0x14261ab85db0069 0x397c0a680cb1db9))) (q (q (w 0x28cc250414d828a 0x155a123c2470b0e 0x67c3f745338532 0x18c1358cf28aa3) (w 0x14cc5518dc312c6 0x1db435c819f0532 0x28aa135c31d0626 0x238a26fcad909be)) (q (w 0x137c424838104d6 0x354189831d0d72 0x9ae04980dd11b6 0x10f43a485c10f1d) (w 0xf4460883ab0e3a 0xc84381838104d6 0xc7435c84df0396 0x37446d80d50626)))) (q (q (q (w 0x368437f82310eb6 0x10d41d5426b8126 0x368437f826b079e 0x137c0e587030702) (w 0x354189831d0d72 0x62404980dd11b6 0xe0446d831309be 0x1ae404980dd01aa)) (q (w 0x11c10141898e06 0x11e38186b900c6 0xac41f582ff0599 0xf2460584350816) (w 0x67c1c08e15079a 0x24c06a80dd0cea 0xac43cd82cc84d7 0x67c3cd42b1833e))) (q (q (w 0x2eac73081da85ff 0x1abc378839f05fe 0x137c33a8c0b0cda 0xe040cf80470562) (w 0x35406e86b90312 0x76e43c88db0126 0x76c1d582d70fcd 0x24c6d086ff0782)) (q (w 0xe040cf804704d6 0x236c35c87030312 0x286c16641db90f2 0x1c8438e86dd0e92) (w 0xce421783eb08de 0x62402381db0786 0xe0446d88790e06 0x154404980dd033e)))))) (q (q (q (q (q (w 0x129c45e8dcb113e 0x30ac6e940478012 0x194a049c8bd11c6 0x3d240b286010846) (w 0x6260ba80f70a2e 0x3ada0cfc9cb18e5 0x1c844d486dd0f2a 0x9ae04c81f283b7)) (q (w 0x15a2158c5d105f9 0x1d0216bc4050066 0xa40d442fd80e2 0x3334691891285ff) (w 0x3bc3a0431388ba 0x3cc23340ef81f2 0x2f7462b82f881f3 0x1407e8c910936))) (q (q (w 0x368c0f943399a46 0xbd424b83530c9e 0x3f43098af705ee 0x1bbc59b43ab800a) (w 0xf3624b8af68787 0x1a94118805f02e5 0xd1c1a286930d8e 0x226c1028c7519ce)) (q (w 0x1bbc35b86d3176a 0xc8415788b710e2 0x30bc121405f8532 0x186c2db87110d92) (w 0x5ce19086330c6a 0xb1a001c3450005 0x46c02e8205039e 0x1bc435c8bb502d2)))) (q (q (q (w 0xc8414c8005116a 0x301c1bd867c879f 0x1a44f289f9078e 0xb1e0b482c6878f) (w 0x11041e386f3176a 0xc8442c87f10f5a 0x1d021e3c3cf1216 0x6643c480ed0726)) (q (w 0x5d45038cab022a 0xf3c4c6890b078e 0x1445a83a10642 0x164c03d43c7917a) (w 0x5d40a98cab0236 0xdb43048558879f 0xe3424143d18622 0x34dc319440589c6))) (q (q (w 0x242c377840b9366 0x38d2217c3a10de2 0x71c17c80e30922 0x330c37886ef120a) (w 0xc7c1d0842f09e6 0x1bc448586ef1366 0xc4e07e831288cf 0x228c16384671769)) (q (w 0xc7c00288b50626 0xb1e42c8c791176 0x18242308c870e81 0x21641aa82c68627) (w 0x1ea163c8bd0f9e 0x3b408a811702f6 0x1240b344678e82 0x354c305834f022e))))) (q (q (q (q (w 0x3cc0098c090c4a 0x1b541a1842e82cf 0x5c34b8169176a 0x73c18f846702ce) (w 0xc19841678c56 0x2aec1728bb918be 0xabc36986d91212 0xe4c0b34003839e)) (q (w 0x1e242a0838d1bde 0x8943ab8797179a 0x31d406b80d10332 0xe840018ce7140e) (w 0x22dc45d8d091146 0xb1c15787cf063e 0x59e45e8005116a 0x1eb4163c2d90fd5))) (q (q (w 0x22ec14c81cf02a6 0x2d8c0f982f285b3 0x9942758c87066a 0x197c63c82d910b2) (w 0x1f3c0028613116a 0xb5c0df803885b3 0x1e5c3bd8bcc85af 0xbce36986dd1366)) (q (w 0x2f342e785f91501 0x73c48489b31d06 0xd3e24b8614866b 0x6443d6876d02d9) (w 0x10be45d85b102a6 0x22043d6807905e1 0x82178c1910eda 0x45a233c199050e)))) (q (q (q (w 0x6dc567448380ee 0x1af2248c4c10a8e 0x63403d449b8726 0xef424e407b970a) (w 0xc2e1c9830a877b 0x157a26fc1b3049d 0xc4e30a859d0626 0x113415e81b50371)) (q (w 0xa0e141831289d7 0x10ba178c32105e1 0x31e457482f107a2 0xbc61a788b31176) (w 0x22ca189c49715d1 0x3ac1a783d19bf2 0xbc6178889308a6 0x10be0f48f4f0439))) (q (q (w 0x3d40798cf7036e 0x43c74d88b3092e 0x224c00288b501c6 0x8e2299c2f1095e) (w 0x268c15f82f903ba 0xb040f1455190f6 0x349a0f1c9471282 0x125c2b281f707fa)) (q (w 0x181c09e86991166 0x8b44498005116a 0xf8a009c8bb0026 0x3c4c1bd813d9356) (w 0x93412881ad0ad6 0x2f6a0fbc49703d2 0x22cc1c08b79136a 0x1c445d801303ee))))))) (q (q (q (q (q (q (w 0x1445a81c703ea 0x114c0758485021a 0x14cc17884af1126 0x141a009c8590452) (w 0x12dc72883210056 0x174c4918dc71822 0x359c0b6840d0e5a 0x1dd43688a3b1d76)) (q (w 0x29544a4890b120a 0x11041e587030e02 0x1df43d680c1053a 0x21c402e807100f2) (w 0x22d422983a1116e 0x12bc44980eb000a 0xe045e8402b85e2 0x125c15188b30f5a))) (q (q (w 0x22ec015821d0042 0x22d40f188590026 0x12bc44980eb000a 0x1cba009c53305e2) (w 0x3d1c78840c183ba 0xae40dc410d88a6 0x1df20b6c1df0472 0xac086816d0426)) (q (w 0x1ff406088591176 0x14cc17884af1126 0x125c1e8410d8026 0x84c3a08071043a) (w 0x12bc449845301d6 0x22ca0b6c10d05e2 0x3c4c24b83e3131e 0xac45d41f5843a)))) (q (q (q (w 0x224c22980eb03ea 0x43429982f1095e 0x2b442c402b82da 0x1ff4009810d0056) (w 0x38fc66c40138a66 0x1d04459803b1d36 0x268c13282c10362 0x1ff442c82f905ee)) (q (w 0x6642298005116a 0xb342a18ab88057 0x6c419082af1166 0x1d02056c199024a) (w 0x59408f81211bd6 0x48672f810d82c2 0x1b4c4828a3b09e6 0x3d1c16687cf1d9a))) (q (q (w 0xe843fe8321055e 0x3ac2298005116a 0x150c7838db882db 0x2b40b681b51166) (w 0x3ac2298005116a 0x14cc17884af1126 0x22ca056c0130332 0x6c40b6cf1319b2)) (q (w 0xac10580c1024a 0x4c0cc80ad10b2 0x114c00288b50ffa 0x14cc17884af1126) (w 0x6cc0db816c8027 0x114c00288b50332 0x14cc17884af1126 0x3882015c01300ee))))) (q (q (q (q (w 0xdec22085410e12 0x9441f087ad0aca 0x8740f481c70546 0x22d445d83a1092e) (w 0x30410e40ad800a 0x14b44598497015a 0x12bc44987fd1176 0xac009807705e2)) (q (w 0x22ec29688b2815b 0xac056842f092e 0x224c009800b00ee 0x4e00282f1095e) (w 0xd643ab86c11455 0x73c1158abd047e 0x142628ae88057 0x2b44398892815b))) (q (q (w 0x1445a854b0026 0x4c1e782d88183 0xf1c0b3416d895e 0x12bc45d801318f2) (w 0xbea0fac0c11166 0xf8c0b38a07025a 0x39c66f846b0642 0x5b41578003162a)) (q (w 0x22d445b84af1176 0x4c06088b3000a 0x28ec5b98e8282cf 0x242448289b318be) (w 0x5b615786d30006 0x191448483c31175 0x5b41f18c751b26 0x30bc07287630cea)))) (q (q (q (w 0xabc4ed8b15126a 0x73c1d088b710e2 0x114c0758005116a 0x6ac2f88a5082db) (w 0x2aec3a983310aea 0x1b8437189491216 0x2c8c10241f7839e 0x1bf436081690417)) (q (w 0x15d42f88a510f2e 0xc942dc8299039e 0x56415887108457 0x2524485876b0da2) (w 0x16e411587511366 0x1aac0fb82e50492 0x73c1d08c2f0cea 0x39407180eb08a6))) (q (q (w 0x19c5454159962a 0x29440d541f78706 0x1b044a4890b0662 0x19d43ab87510d56) (w 0x17d42fc82b7179a 0x7dc075845302b2 0x5661d081cf0532 0x5640ea85f91329)) (q (w 0x224c229816d1176 0x4c45b887102ce 0x5660608005116a 0x59e0ac80b110b1) (w 0xbe40f9804b0221 0x2cdc5da834302d2 0x3d2a025c3210df2 0x1e5c47486d11b8e)))))) (q (q (q (q (q (w 0x21c4390872b0eee 0x5b622980eb116e 0xd4c17c81c70415 0x5a436082990096) (w 0x3d419086f9176a 0x3ac0b3832102da 0xa6400288b51126 0x4c0ac88591176)) (q (w 0x12bc0fa82828027 0x22cc0ac88590026 0x12e45e80138182 0xf4a060c0790221) (w 0x252c2db86ed05a2 0x854109874082b3 0x314a0b3c07100ee 0x132c00d416d80de))) (q (q (w 0x2a6a0d5c28109b6 0x6c2ed82390362 0x196441f865b0c4e 0x9aa0eac547001e) (w 0x1dc3a041f5813a 0x95c0f441f780e2 0xd547a4420b84a2 0x12c45142158a2e)) (q (w 0xd5408485828457 0xa430b422d8a2e 0x8fe09284b48053 0x94610d80b90035) (w 0x35bc54283110269 0x240c4de413586f6 0x382a12bc66115c2 0x142c135cb5b01ea)))) (q (q (q (w 0x21404d801a8503 0x6a04dcb19017a 0x26c166c447088a 0xb46650894a8137) (w 0x1282140c17d0501 0x1945ab423f847e 0x8b6333822c80cb 0x5ec488844f0035)) (q (w 0xbc61d4856485b3 0x16dc31a42f78b5e 0x46a1accdc70e22 0x188422c43a98302) (w 0xf1e485840a8787 0x4621e7c345026d 0x3b40fb43d183ee 0x18e412743e18236))) (q (q (w 0xff46b4824e8817 0x13040da85650ace 0xae40d643fd8a8e 0x20c15180be881b) (w 0xdec0ab417782ee 0x7946c141578b5e 0x140c33081aa888b 0x75626081d48357)) (q (w 0x8a41a98dd71c11 0x197421082ee86a7 0x180c1a982f905ea 0x24040fa8abe85df) (w 0x42410a821b02ca 0x18041cd833483eb 0x7d210ac499093a 0x9ec0f941f586aa))))) (q (q (q (q (w 0x32b446785e684f7 0x313217cc5cf0eb2 0xd0c7a4442182fe 0x111e5da889b02d2) (w 0xd0c1b782f90cb9 0xbe614c8365051e 0x6b222cc61d12c5 0x2ad400d44b796ee)) (q (w 0x802265c6010c4a 0x19841e142018196 0x136e07b8ca68787 0xfc4283ce6d1c2d) (w 0x1954301820087e3 0x144409180588a5b 0x2404028827a80b3 0x9ee07a816516b6))) (q (q (w 0x1e9a288c09f0469 0x2f62000c0011cda 0x16fc31a436f86de 0x1d02299c90b150a) (w 0xd54433406d80da 0x15661578c748aaf 0x15761808321197d 0x1d0218cc31917c9)) (q (w 0x39e4172455f823e 0x158e190893c85cb 0x7e216cc0f505b1 0x13c12241f98642) (w 0x916251897b0c76 0xd742bbc7bf0cb5 0x1d43a0435d8686 0x3acc3cf406f80de)))) (q (q (q (w 0x133e267801a80eb 0x15e21180570771 0x42400782ef05e9 0x11742518d2c8213) (w 0x58408f81f685df 0x145628a88048773 0x7041cb84e70841 0x284c28a801a8383)) (q (w 0xe5e00785c50b8e 0x89e6568227166d 0x42228ac1e51281 0x42643385570a2e) (w 0x5d403c84a91ac9 0x1f404181208aff 0x5d46b24121801e 0x15fe2bf87b68b07))) (q (q (w 0x23222c7cd09113d 0x15922c8c37b1aa2 0x125c30845958982 0x166e28b85088b33) (w 0x16a629e83fb0e81 0xc4439c87710125 0x10f428d89530a4a 0x32dc11c409391c6)) (q (w 0x18842848a631432 0xd5c0c445ab801e 0x397c50c8cb68b7f 0x3c31081890b7e) (w 0x170e00388548b83 0x3f41d586090671 0x8a458143398952 0x145c0fa4229801e))))))))) (q (q (q (q (q (q (q (q (w 0x26c03e874083eb 0x26e037818315ca 0x26c05f80850035 0x1be037818311ea) (w 0x26e21184a5016d 0x17a20c1c2a11db5 0x2f9a150cabb1552 0x3c5a443ab80ee)) (q (w 0x8e60078238894b 0x28622f4c00f1491 0x3c18145eb801e 0xcde00783368607) (w 0xf722f9c00f1725 0x3c62543dd801e 0x9fe007827e8bf3 0x12d2250c00f0941))) (q (q (w 0x3c78a44b5801e 0x18460078efa8c0f 0x397a309c00f1605 0x3c139462f801e) (w 0x18de0078e0684e7 0x2dd2249c00f0925 0x3c325463b801e 0x125600784948c7b)) (q (w 0xba20c9c00f0325 0x3c08642e9801e 0x8fe007823e821b 0x532123c00f048d) (w 0x3c2a8414d801e 0x6ae00781aa8aa3 0x1621a9c00f06a5 0x2b1c095400f801e)))) (q (q (q (w 0x163c4f0852680b3 0x22f421e831f02de 0x18fe1ed87db11c6 0x1142ba839f07d5) (w 0x28bc1c1837d0bee 0x1d4436d89a908ee 0xabc32885cb0dc2 0x83c3f6404581b6)) (q (w 0x2d405f842307ea 0x127c211896c81b7 0x83e07b8465023e 0x36c05a815104fd) (w 0x1ee409082a315ca 0x18bc10781f70c3e 0x62407b85170686 0x22f4471863f02ea))) (q (q (w 0x304c302810681b7 0x17ac2e0888b0382 0x15743dc88e707f6 0x16fc1a1820f0c3e) (w 0x18fc0c480f70a2e 0x227c10c88e30532 0x121402388c90946 0x18fc0ba8cb0820f)) (q (w 0x22f406d810702a3 0x2714232849281b7 0xe7c54b826e820f 0x27a439f8735074a) (w 0x10fc14b817103fa 0xfec445418980d2 0x66c29941c18a7a 0x4041e8420f8ee6))))) (q (q (q (q (w 0x36a080c0f70a2e 0x37c46440db87b6 0x30cc22884c104df 0xf460f383b3093e) (w 0x23242a384c10b11 0x79c1e884f30c62 0x307411c41e78766 0x18fa1d9c1830bd6)) (q (w 0x107414243d182ea 0x184c0bb82a3016a 0xfee53182390242 0x94410d84e70281) (w 0x1ee403c83fa8437 0x8e410d83430c3e 0x166c28b8a630bd6 0x238c45e80db0c7e))) (q (q (w 0xfd41bb421b87a2 0x5dc572844904ba 0x26920bbc2a30242 0xa7430f86cf0c2e) (w 0x976157832102e2 0x9743dc807902ed 0x219411d813101ba 0x166c28b822d0be6)) (q (w 0x199c1e8863f11b6 0x227c10d88e703ce 0x36c45e88e30946 0x63c03b811283cf) (w 0x36c31f81e702ea 0x1dc414d418f81ee 0x7c4026811083cf 0xa142ec83ad0b1a)))) (q (q (q (w 0xb8428b85ab0b36 0x121402388c90a8e 0x3dc31f817501b6 0x1ce42e782a0809b) (w 0x1a40b881fd194a 0xb6210dc299087a 0xe5c17484e706aa 0x1ee431f804d10ca)) (q (w 0x11c46485470436 0x36c45e88e3090a 0x35c459b404d81ee 0x5841cd83430796) (w 0x174232811f082e 0x10f408881c10a2e 0x239c07b863f02ea 0x151c10d87b9009a))) (q (q (w 0x238c24280471192 0x63c0a880db117a 0x9e4641404787b6 0x14042ec83ad0cba) (w 0x2382026c503094e 0x185c2b140db8ee2 0x63e2e3862e82a3 0x8c4116c90b06b1)) (q (w 0x8141d2839f0d72 0x97614c8321149a 0x19ec3b9802906c1 0x149c39f87350df2) (w 0x2bec014c3210ffe 0x9e621e88cb1186 0x2a3c3d4821f1141 0x4641cd816902f6)))))) (q (q (q (q (q (w 0x9e407b822f0b06 0x216c07e81168233 0x170c200810881fb 0xf34002811901fa) (w 0x12a46a280f103ee 0x1a142bf87d881fb 0xe04542873503fa 0x239444e88c70642)) (q (w 0x35141e68d0901fa 0x340444940fd8952 0x85c154869906f6 0x3f445a88bb1166) (w 0xf3425480051a8a 0x3f60238c85008e 0x3ee1ee80fb1a45 0x5ec24e818d00ad))) (q (q (w 0x2be0b780ae80af 0x3dc282817d0779 0x2b143fa8cf48213 0x41a08cc17d1016) (w 0x1f4c3d88ecf01ee 0x10f419080af144e 0x85e45a88d5112e 0xb2c03184551141)) (q (w 0x111c19882050642 0x1adc38b85a10ba2 0x180410a8cb90dde 0x8bc49085170736) (w 0x87e0e7829901ee 0x3dc28b821500bd 0x87c44988bf0d0a 0x351c6848217039e)))) (q (q (q (w 0x1f1202fc0050952 0x3b3c0fa87a5020e 0x10f40c480af01ee 0x85c2e184850af2) (w 0x12a402f8d471a12 0xce445940af800a 0x2bc45f885919d2 0x17e602805f1a8e)) (q (w 0x1edc76781070fb1 0x342444e8189008a 0x235c46881cf01ee 0x131430a40458642) (w 0x2be25480050672 0x22ec6a3804511c9 0x2bc43184a9000a 0x198c08c404580be))) (q (q (w 0x12a400282c9008a 0x1532022c0fd008e 0xe4c2b483750066 0x2cba023c7410b0a) (w 0x1724203405f895a 0x8ec2f9408f811e 0x13cc27b850912ee 0x151c2ca40af8a36)) (q (w 0x11c1d887ec81fb 0x11e26c854700be 0xa1c14e806f0f71 0x1a0c1b3406f91c6) (w 0xabc0e789ce820f 0x32cc2ff81868233 0xf942e88a0883eb 0x18ca10ac5ef0bda))))) (q (q (q (q (w 0x1ccc48589051912 0x14a210bc95f0e6a 0x87e784835914be 0xda213cc1f70221) (w 0x20241a642859e12 0x242154c43d0a3e 0xd62048c5c50b8e 0x26a439a879507fe)) (q (w 0x339a165c529150a 0x1b0436e820305f6 0xe840e783cb0e16 0x1dcc381420381ce) (w 0x1bec617838b033a 0x25216cc4870dd6 0xbaa04acbb30a1e 0xba60b281610832))) (q (q (w 0x107a175c4d10841 0x20bc13c43398c06 0x1b5a1bbc0f502ea 0x241a1cbc4f112a2) (w 0x1394309439f80e6 0x1bdc4a7814e875b 0x5bc471829d06ce 0xa8c317414f863e)) (q (w 0x5ec04c846d02ca 0x2e8454384388763 0x19ac7778644877b 0x1b243788c2f131a) (w 0xabc0b78a710dd6 0x7621e8c4f709ea 0x173c14680350686 0x16cc1de8a890e7e)))) (q (q (q (w 0x124446483d11742 0x146c46d888911a6 0x219419d889f02de 0x10f42798045115e) (w 0x3d220ecc01f11c6 0xe3c224428d82f6 0x1fc0d78ae50072 0xa321dec2a309f6)) (q (w 0x7642b683bd0c5e 0x44310807902f6 0x146c279814f0f72 0x114457833b113e) (w 0xa8c04380be83b3 0x8e43f68a4f130e 0x27409381290902 0x6340b28161101a))) (q (q (w 0x21e230807902f6 0x21c1a18aed06c1 0x10f41d881d91116 0x5bc096851b11c6) (w 0x1ee400884f3063e 0x22bc19d889f029e 0x25f40144087808a 0x238c094c16f087a)) (q (w 0x219446d808711ce 0xb540138132810f 0x1b1c06b83bf0d52 0xd1c1a282950cea) (w 0x358c1b38695091e 0x1b74351890518e6 0x149439f87330df2 0xabc18f816f087a))))))) (q (q (q (q (q (q (w 0x222404388e3004f 0x114457886511b6 0x66c1988ef6810f 0x2e8436287f30ec2) (w 0x27e43b8894f1b86 0x1bdc48a81071212 0xa6437786f30dea 0x5bc21e8bb50bae)) (q (w 0x238c099c2af063e 0x236c44484f509ee 0x21c02288af10ca 0x6364a988e2829f) (w 0xc7c0b78087029e 0x180c7718ac0810f 0xd5417a82c1057e 0x3d44a081dd03ca))) (q (q (w 0x227c1c78038829f 0x13cc78c848b011a 0x1dc0d788d3029e 0x78c2a881c703ca) (w 0x370a046c0f51282 0x24543b888e71afa 0x10f45da82990dea 0x21c04688e302de)) (q (w 0x53e02288af063e 0x2340a784f30319 0x5bc02288af010e 0xe8c4a64087863e) (w 0x44227414f82de 0xa741f487b90fda 0x222463983670d92 0x238a0c6c17511b6)))) (q (q (q (w 0x17741dd41af8d02 0x18440058491014a 0x37ec04887ed0556 0x50c6608197012a) (w 0x6bc0c6831111da 0x13dc27a81750a36 0x238c279862309ca 0x1145738621115e)) (q (w 0x18da052c0870fb6 0x29431783571bf6 0x5d457384e50c42 0x29604387db008a) (w 0x1bbc3998bd71685 0x38c6998581068e 0x234c6d983a102ca 0x5d415788db1112))) (q (q (w 0x21c3ed88e310ca 0x22bc27b84f509e6 0x6362e78321008a 0x1fb4240838d0b21) (w 0x280a0d7ca9909a2 0x196c0c684710c32 0x199c27988e3087a 0x63647383210a36)) (q (w 0xbec4c6878d1bc9 0x8ec378804301ca 0x1b5451e893b147e 0x6341a1862f1b1e) (w 0x222405288e70642 0x238c43282af010e 0xeca052c045115e 0x139400882290242))))) (q (q (q (q (w 0x76603c817515ce 0xef403e81830471 0x5d46f681651e3a 0xe3c3a0407d80f2) (w 0x1fb42388bb3162e 0x26404f8db309a2 0x199c32d8a9900fa 0x1c9475d823080fb)) (q (w 0x106c1bd81350596 0xba44648f1d036e 0x12cc22980df0262 0x236c444807d113e) (w 0x764473832102ea 0x21c3ed88af11c6 0x5da03ec0450a36 0xa8c0b680b502aa))) (q (q (w 0x1f4041c62f0106 0x5c43dc807903b2 0x5d428d84f3014a 0x21c3ed804510ca) (w 0x19d400f8090814b 0x23b432281431982 0x110c6b68311063a 0x5d446d88890f72)) (q (w 0x22bc247869511c6 0x114573862109ca 0xeca048c0870fb6 0x7641148f19010a) (w 0x13940488079016b 0x114432817515ce 0x24605280870fb6 0xf8c50386b518e5)))) (q (q (q (w 0x123c04888e70642 0x1be436e89050d2a 0x2224292873f0e66 0x10f402288af11b6) (w 0x246052886511c6 0x5d457384e50169 0x1f43dc40b580f2 0x20c432809102e2)) (q (w 0x1ee405a807902ea 0x21c3ed809102e2 0x2aaa03ec0450a36 0xbac09f854d049a) (w 0x20e042817509c6 0x35436e80e71bc9 0x1cfc39a82171b62 0x114c4af80df0262))) (q (q (w 0x3c6428c8083113e 0x2d4473832100fa 0x2440b887b900f2 0x222443282af014a) (w 0x21c3ed8045115e 0xddc573407d91c6 0x11403e80870fb6 0x239c190808c8107)) (q (w 0x114457807d0106 0x23b42d78a8880fb 0x238c14c843d0dae 0x11403e8ae70c42) (w 0x1dc411b824a8107 0x1bcc37a89e513f2 0x238c03e80690106 0x1ee400881c08107)))))) (q (q (q (q (q (w 0x24c2798bb30106 0x21c3ed8ae709ca 0x2c42041c04500fa 0xeb40e08357013a) (w 0x20c0b887b90022 0x1f6c0228ae702ea 0x30bc0eb4083810e 0x67438883431212)) (q (w 0x63437785b70b72 0x41c4d284f509ee 0x236c4448953176a 0x1f414c843d115e) (w 0x20c473832111c6 0x21643282af008a 0x36c41a3800102e5 0x1b0436e81f91216))) (q (q (w 0xc8414c87770eda 0xb641214001855e 0x218414885b70d92 0x10f427a84f70002) (w 0x667483210532 0x191434a871f0ce9 0x24145b5855907c6 0x1dac37386dd03f2)) (q (w 0x23615782990eee 0xb9c1f182fb140d 0x1bc42478909131a 0x7e459b872b0dde) (w 0x195a048c2af0642 0x3c641c684e3162e 0x173c048834306ba 0x11ac000808d1b86)))) (q (q (q (w 0x21c3ed88db1112 0x232428d86670532 0x219404188e719d2 0x11445788e300fa) (w 0x1cc78e40a5810a 0x2942598da90236 0x5d404281710f72 0x21c3ed851b008a)) (q (w 0x1dc41aa8576810b 0x254c5da84f30dea 0x6bc25940a58532 0x196417485cf0c02) (w 0x89a05ac44f0cb6 0x187437c8db10ee2 0x1cfc39a87390bea 0x2d4279895f1402))) (q (q (w 0x5c43dc835501ea 0x21417080a502d2 0x20c47386670642 0x236c471843d00fa) (w 0x21c3ed851b008a 0x363c149836680fb 0x35c0cf40838642 0xc7c15783d10d92)) (q (w 0x1fda042c4f709ea 0x1b244bb86450c3a 0x1914617866a810f 0x1bc44c68db1176e) (w 0x90437586c90106 0x13dc27a831f055e 0xd9c49881728107 0x30bc36340a58642))))) (q (q (q (q (w 0x11ec47a844a816b 0x4d626b853f0316 0x28fc3ff80d70149 0x357c0b5829d0686) (w 0x1fb447387b90812 0x14e44de813511ea 0xabc46d88891006 0x142c0be831f11c6)) (q (w 0x22bc19d889f095a 0x29603e88bd008a 0x11fc2a286050fc9 0x12441c981b70072) (w 0xb3209fc1131e3a 0x142c0be8537122e 0x92409b4155895a 0xd7c2f380d1068a))) (q (q (w 0x1b743b8828707c6 0x1e4c05e86f90dce 0x340c204809f0f2e 0x1e40aa8de90a62) (w 0x2a43dc81a3034a 0x222446485b103f6 0xc7c47182af11b6 0x22bc19d889f02fa)) (q (w 0x1f6c052866111ce 0x1f445e8865008a 0x45403b8f1c8153 0x1984054813f017b) (w 0xcec44f84ad014a 0x22bc43287db02fa 0x2a603e88bd008a 0x4fc3dc8b991191)))) (q (q (q (w 0x239c0fb88f50642 0x142c3308bb30a6e 0x6044718a99163e 0x1f445e84d9095a) (w 0x3aec6f240d18152 0x2424482898d177e 0xabc5af86ef0de2 0x7542ef413f8642)) (q (w 0x4fc1a18d191abe 0x9fc11d812300de 0x2ecc2298cfd18ce 0x3ac444850b0a76) (w 0x227c4328045115e 0x22f4054818101a2 0x3ac20aac54b00fa 0x1bbc1678ebb01aa))) (q (q (w 0x1b94484898d144a 0x114c15782e70dc2 0xeba0b6c0eb0642 0xd0c6af825f07f2) (w 0x38c78e81b702da 0x60429d854b02aa 0x22242858bb303ee 0x114457807d117a)) (q (w 0x2a4068889f10ca 0x3ac22988e304de 0x34444f8045115e 0x13e43cb835882ab) (w 0xabc0b680e7185e 0x90a0b9c0eb0642 0x38c03786750476 0x5940bc89950472)))))))) (q (q (q (q (q (q (w 0x177421488d31bda 0x5cc1a18d1903da 0x37c20480d501ba 0x55411a84cd0ce2) (w 0x2a40c088e3055e 0x22f4444850b08a6 0x3ac19088db00fa 0x227c4328045115e)) (q (w 0x2c6b940df81a2 0x35bc0868d050116 0x8ec01b862f0472 0x9fc091806f027e) (w 0x5b40718a630b0a 0x14d42298ae70302 0x142c06f852f1766 0x3ac03e88bd1112))) (q (q (w 0x227c4328045115e 0x2b2201bc0a901a2 0x8ec30b803903b6 0x8e400f81b70112) (w 0xc840518d050e82 0x432037c3430a96 0x4f2045c08b011e 0x8ec01d86c70462)) (q (w 0x35bc0f5854d1116 0x1bc3f6808b06f6 0x114c531891102ca 0xd1c2858bb303ee) (w 0xdc1a18585068a 0x236c44485350a96 0x219444f88af01d6 0x22f406f852f0302)))) (q (q (q (w 0x34457380a900fa 0x4c4075406f808a 0x8c411687248117 0x114c157899514ee) (w 0x3f446940a381d6 0x238c204808b0146 0x3ac19088db1112 0x227c4328045115e)) (q (w 0x6dc07e410d81a2 0x174406d86c68247 0x28c11887270862 0x48c469899514ee) (w 0x1bc0718f1d0116 0xdc1a383450b0a 0x60447182af0a96 0x37c297845315ce))) (q (q (w 0x236c03e88bd1112 0x11445780eb0642 0x2a4068889f10ca 0x114c13788e2806f) (w 0x1be02288af01d6 0x43412f8403075d 0x44c0718f1d036e 0x2ecc29b81f70b0a)) (q (w 0x142c57380a90302 0x1bc01b807d117a 0x36e02280d1113e 0x54206fc3b90225) (w 0x173432e823b0c32 0x6dc469810d0bb2 0x37c0718f1d0146 0x35406e81730686))))) (q (q (q (q (w 0x8d426e86710812 0x1bc2a5803701b6 0x2b9c07583210a16 0x236c44480d1113e) (w 0x238c43282af115e 0x22f40548181008a 0x1454140403780fa 0xdc03e88bd01ea)) (q (w 0x37f403d87ec806f 0x1be08981611aa6 0x361a03dc2350281 0x28e03e88bd095a) (w 0x2cda054c3a10411 0x7b415083430dea 0x15a2068c2990bb2 0x1614129844b07e6))) (q (q (w 0x34411a807b0a76 0x151c2858ae718ce 0x1ee422080a911a6 0x1f6c0c0811100ba) (w 0x22f414c82af12aa 0x219407488c900fa 0x28c44f80eb11b6 0xdc4718045115e)) (q (w 0x1c740ff835881a3 0x10242ec82a10f26 0xa641578453126a 0x29a06dc0eb0642) (w 0x1bd2024c04903ea 0xd0c3268b370542 0x34406d804902ca 0x110405488d30a8e)))) (q (q (q (w 0x3a446488890f72 0x17446d850b0532 0x1f6c0c088e30222 0x2194157803712aa) (w 0x22bc051889f01d6 0x34603e88bd008a 0x47c5d9851102bd 0x142c08880d1073e)) (q (w 0x227c4aa87db0302 0x22f402288af0146 0x28e43282af00fa 0x1e243dc87c30f2d) (w 0xbc464839f0062 0x3c744738ce90236 0xc7c330817d01da 0x28c4718865014a))) (q (q (w 0x1f445e84ad006e 0xc431e87da8063 0x90a018c07d117a 0x22c06a86750446) (w 0x3ac4ed8321126a 0xa64018889f08a6 0x222447180a301c6 0x11401b88af11b6)) (q (w 0x24aa018c865055e 0x20604c81050102 0x2040538d5311e9 0x594256853712ca) (w 0x20607a817d02c2 0xacc20f862700dd 0x7d40408de909aa 0x142c1aa827b02ca)))))) (q (q (w 0xdc022817d01ea 0xc403e88bd095a 0xde409a406f913e 0x11c5ad40818cc2) (w 0x101416f82b50e0a 0x24644738ce91192 0x1bc0c084d90102 0x1f445e889f095a)) (w 0x11e4718031006e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,170159960956085300738288826357274267525161),(1,765081100343942785382335553577),(2,2040039),(3,136903426236500),(4,1753174),(6,999895335282360465),(7,120407060521012),(8,139104865149073),(9,136904230830167),(10,139104194666711),(11,117112150016204),(12,8191075030988949168180),(13,14631420108),(14,16979255381),(16,792724804889280552),(18,7261949488229886841417075192561680),(19,18777495616068704369986666892127174685),(20,20771479608898038205899543874227208224),(21,3800484190578979282985),(22,990910679572586548),(23,118758330073234),(24,16644489269),(26,1071983719941390526),(27,16643432488),(31,959353042360229940),(32,153824413319315175590256725639087276662800),(34,1761333),(35,16643686453),(36,69823657400997141499994249),(37,15033172055),(38,75566387135104504782962729),(39,972895729629585460),(41,9335079439119793856599),(43,69521425955105634350448785),(44,8781505965279998599314),(45,1116996070741295156),(47,125909182619853),(50,1477242804748034053),(54,80274080735364),(56,9195020328),(58,67132261031759413856219153544220033028),(59,9195003944),(60,9731907624),(61,74961702778785067072487581),(62,16643792949),(65,1393940871415209500005512006332575947015036945),(66,1260136400224025761156298065681107948992200733),(67,170158797699029966205144363584085859598365),(70,502277545054914069203341806468994808848425),(71,69219120677191388044304541),(72,20771479579183547774440259022089429020),(73,76473708666531105881792544),(74,614085362985960407995396628625),(77,69520577152638178315796614),(84,31133049948863736691630088),(86,136904500224041),(87,348487527335594883102333145786399381209134),(88,1499188),(89,1139547610291879989),(90,2150150839503328814783444000366596),(92,986392782737481878),(93,122112945239815046994165782),(94,1117011465582223400),(96,87970997739560),(98,124824616366432827151122451),(99,1945623764205535252),(100,279807395833728110513388732462),(101,103915459944500),(102,117661972979867),(103,95118829854772),(112,4612122919274396909628),(117,8322211925),(119,12282159236),(120,16711868563),(124,1237124),(125,7969961829225024602244),(126,1062976521021718568),(127,115461003124883),(128,118761685516328),(129,8744788131264694026292),(131,4169450593402606714912),(132,1035951623850614974),(133,959349742952816692),(140,31133049903827740753469462),(144,8191075030989150494861),(146,95118829191208),(148,309519165886895805029373247517),(151,16912449588),(152,68725181423636),(153,18777495616067495112125658936180547613),(155,33551454981412405790564396),(157,2211045120312826832450082897870897),(164,1139547610224992356),(166,860273850625073204),(167,4612122919274128392221),(169,1769617),(171,1878131349962858581),(172,28135300469020532069232304747031250388287192449030),(173,7464738892633390684198739775094832),(174,1008927826794635420),(179,128102298976296),(193,6457081081462711713832),(195,1040455773099253903),(196,32040334685962753953570833),(199,139104127590591),(200,1878069771674361916),(201,139104932839644),(202,76473007717344430653481012),(203,1139523418284359837),(208,13577366650333441073193),(211,10773132750418941878276),(212,10773348923201055662084),(213,139103322169550),(214,103366039732276),(216,125905692565544),(217,90718635196456),(218,125905154768936),(219,125905155432488),(220,11946721332),(221,125905692565556),(222,8449626707038510841989),(223,125905155432500),(224,1116979029318189201),(225,139103523578070),(226,1026915284114505769),(229,2150190453584585897409895756611588),(232,9297978754047796494389),(239,96218475716648),(240,127005338427432),(241,100615381352488),(243,1052348176231371143501888954385),(244,1044931881580167208),(245,1031444175261311109),(246,1153048513301045438),(247,1040449725517127830),(248,819750800901324841),(249,1035923583015108649),(250,1040453574075998351),(253,563012082606514193),(254,23623114769),(256,1031422182813835316),(257,140210792229801303155970818400089809281032),(261,1067480666646577192),(262,123709353918621),(263,8458666062854410707662499006029865),(264,34155954870293305093259286),(265,11007057972),(266,33618195150983287096980117517763501712317815996464),(267,37783101264018666808639510),(268,136355080093737),(269,8523413637698515443729),(270,1044926384022028328),(271,4415717709270019449991232031362181853247324166),(272,3726679198784576192529),(274,71946615422696261450314445896686911492),(277,15034138720),(279,14497276102),(280,14647097636781151133702),(282,123709890871453),(284,12483674284),(286,435612607086797223265232412327411653541908),(287,95668048134184),(290,1157564206885281844),(291,932335293356351540),(292,421967749342211455522458759613479662010372),(295,12617809972),(296,7933018790483434119318),(299,1139537164663193815),(302,1393950400152372483056839005631707121795112968),(305,463924093235265568),(306,12282388532),(307,4612172460519565484112),(308,1612345296145604655),(309,126458736861344),(310,7859236316688711655569),(313,12819341489),(314,65965028594442885849791366539604541461),(316,87970997747752),(317,8486502177489556865065),(321,9187509991783576035380),(322,2150190460839210910922973775020038),(324,1441182120482775072),(325,1878069770868924469),(327,1441176622521909277),(328,13577366650331427348521),(333,911223011752837792163388792849),(335,233104854695996),(336,1052320973002253923653435858952),(338,1000349550337257283003001471029),(340,37783101291041914310287420),(344,1657386792527913039),(345,123708950937735),(346,120411020501149),(348,12550823988),(349,139100905775156),(350,12013690932),(353,16845602868),(354,139100905906228),(355,37783101043313144720760849),(356,126458535805143),(357,65799321372360281159317382891661967420),(358,123709689569425),(360,59485488392382837678799481556271841326),(361,4612068857384620294164),(363,69219342024604521847627828),(365,1873566172046991377),(366,8560320698772660527156),(370,114859390407724802729500710),(372,614085362838386440012356042897),(374,136903493075080),(375,14430150861),(376,8707908163811157508148),(377,93394131715157779687071785),(379,8560320677880999551028),(380,4103772719502171329529722789081453381609062429),(382,80273543823400),(383,10773348923201055662101),(384,15385629518489786687541),(385,103915527053364),(387,114358941220999),(388,549711270947254737214635131022),(389,125908511531141),(390,1017931177758515355),(393,136904567332904),(396,208915598368821),(397,208915598368797),(404,4612194981816908029997),(406,1711436585461194781),(407,1153060604707446836),(408,10920981455022487576612),(409,10134519862),(410,124830815247103063887372329),(411,139100905914420),(412,932349588484128918),(413,47834460495901),(414,125906027847732),(415,12617924660),(421,138549270642704),(422,4169428084752600719442),(423,136904567357480),(425,1126021964915662998),(436,463918596079878212),(437,140754468831389),(438,11946401853),(439,262473513798528463865146286084),(440,224307217989731),(441,1135030266232430748),(442,69219342092158518741434525),(452,1035890043883544624),(453,99143871148965503710101574),(458,125358554316997),(459,436900844928311313),(460,549710667369788644338594611334),(462,436896997912608790),(463,136349240926345),(468,123709554925704),(469,1117010915222429736),(472,67708036955431975798235176),(474,85771571437601),(475,100615851221125),(481,139103321694260),(483,1032566822546092481110788849724),(486,136904567349288),(487,4095636594410694041644),(489,15053020595190753755202),(491,76170591772478738989023392),(495,14967038156),(496,118757994455080),(499,4169401056556021424148),(501,32039670540121858879045636),(502,7708187255893969360900892949757981),(503,49183585923077543432724233529443106820),(504,56498193676570585819562195255013220370),(510,1135034115058729000),(511,1585329197751656527),(514,1031443076219510941),(517,1157564208361275444),(518,103366643712052),(519,1657386792527716400),(520,15235055668),(522,118208037281844),(523,14430126278),(524,972863841242325125),(525,882795697455374469),(527,1126013719048093846),(529,15436669071),(530,1153058960272244942),(531,436899197473046560),(533,986405429000274077),(535,70126183859667699789512744),(539,4612194980717195272240),(541,1139542110049198132),(545,508960090515537937),(546,127005875388456),(550,125358822826131),(551,932349587208978577),(556,2535605767862373051758914044444716),(557,4612122919274396745760),(559,1040453574210543748),(561,4095636594410358423596),(563,747672308222853157),(564,981902380739747986),(569,1026939476591665284),(570,1035948323570450589),(572,277331515718263861816842534956),(577,118757323218984),(581,3800452665383601012774),(586,990887586070405172),(587,136904835899432),(589,1031443076353794181),(592,95669055627316),(594,8117414164831204016285),(597,12617670708),(600,563012082606989397),(602,95668518756404),(603,66497856856305024539598900),(604,2535581007851886648684505389809719),(607,2924897),(608,128108608659496),(609,138552828133500),(610,128108541542441),(611,1126023616599310493),(612,15101288661),(613,9261305980225672896716),(615,1139532216055480524),(616,121510330744989),(617,1153060607727271988),(621,118761685393541),(623,103363018915880),(629,972894627365814312),(630,3992279859613663092870163568574236057160695874),(638,139099228053556),(639,139102516387892),(643,12545119082344662507525),(644,127008627212463),(654,139098758209588),(656,136354811273268),(657,77380403112365700163018804),(660,186922815889476),(661,8707894651364685422644),(662,77380034136961724997410868),(665,1032552009625782557087707398188),(670,1187975),(674,16913375373),(676,72241545478791057224630304),(680,100616857894952),(681,4169459609947844509728),(683,138551283908662),(684,11363757329598632009769),(685,9445872513348978540757),(687,86322065752196),(688,8707894651364148551732),(695,8449626711987856973876),(696,59485244978705468047377955252112670764),(701,1031427677754368052),(702,1139528367697264668),(707,16845668404),(709,14161313844),(711,16644759636),(713,972894626695389236),(716,140754200338472),(718,12282265652),(723,508960088233738272),(724,86321730306193),(726,15385147562958229372980),(733,14227914836),(735,126458267033757),(737,136903425425462),(742,138554371571884),(746,1648379043718479918),(751,131407076245678),(752,6247616059698610531864942471454761),(756,16845750444),(764,8523395679932774531204),(765,3800421130838347161622),(766,16711868576),(771,67102135280663800793243798),(774,1139537163924963430),(775,4169419078102162186310),(783,62128917037073),(788,1035932929870848134),(791,1564844),(797,990910679572594820),(798,15101239453),(800,124258908332084),(802,1819512527802261548),(818,9335083949870810767524),(820,3099179116718851145732),(822,1769950938648330244),(823,14362132566),(825,1751958533056086060),(826,1823994134176776196),(827,68010268680586249578455185),(831,881501563282706316697627066372),(837,4612194980716322881584),(838,3318031),(839,3481873),(844,563012082741321813),(852,3252517),(856,3252519),(861,77380587016797653790228512),(864,3547433),(866,14499618272979467206722),(867,1783483730447679532),(868,14942340130748496445506),(870,1842030525603495980),(871,4612194980717128024096),(874,4611965271844411719712),(878,3547445),(883,3547447),(885,119687567288493311217205314),(886,1387177408666705956),(892,3547457),(893,3252549),(898,136354543165644),(903,1896082519909613618),(904,14610298737421724516418),(908,15385147569556372815908),(911,4169401036213244305413),(916,255041945254946268964603609110),(926,15101255827),(928,9798992004),(930,1878060425020088388),(932,3481957),(937,3481959),(948,14496702576),(952,3481969),(953,1878069768117198884),(956,15237573608719084118071),(963,1031448572636463213),(972,24696938593),(986,855770250930708622),(1013,1441220607818833937),(1014,136354073264332),(1015,229254953082916),(1016,9187437916043837841521),(1019,563017030140674077),(1021,3579091735399373602836),(1023,68727060406304),(1031,454911396825137160),(1051,7707625166437311091212177925062700),(1060,2150098843603716459575852614696964),(1064,1491011),(1072,1657386792527724585),(1081,463926292795531305),(1084,67),(1087,17181909205),(1088,1657393389933207569),(1101,1441214007326769193),(1134,118757793079431),(1140,1540287703718486098),(1141,12618036870511105556559),(1143,421967748591700400767235875257951832915972),(1146,1117016417277452433),(1151,3416421),(1152,1130507972356915350),(1154,3383639),(1156,3383607),(1157,3416445),(1158,4612194978516762591264),(1162,563003285104361501),(1164,138003475005653),(1167,186922815889428),(1168,14497276114),(1169,37783470270965980770877486),(1171,3121521),(1174,13208377720165559361615),(1175,62129655521297),(1178,3210102794234831904775),(1179,31133418915285253828640790),(1188,3416405),(1191,3514721),(1193,4169401061503286976544),(1198,122113314206249756458745885),(1199,193521630584926),(1201,279808000370424893023302664236),(1205,10537320584),(1206,999885439275024526),(1207,1860020734655873062),(1208,3023207),(1210,4169401053806705582112),(1211,262470492037476332793191841836),(1213,14765711573),(1214,563012082607071261),(1215,37783101282034714451509280),(1225,4612194978516963762205),(1226,3800421137435417001991),(1229,124831036734132739109339158),(1236,3514709),(1238,16980582632),(1241,3383655),(1243,116010759012502),(1246,140752589619408),(1248,116558367064148),(1249,1153058958459805847),(1251,136903493132438),(1252,2287643989510319243286),(1257,16912449632),(1266,3449161),(1276,3449129),(1278,4169450593402741030960),(1280,4612235510914549940284),(1281,4612235510913610252320),(1289,139102919516317),(1290,37783101282035265012547652),(1299,53330340814865),(1304,4612172460518827065376),(1305,16778911919),(1318,4169401048307872350216),(1319,1031444175731146949),(1323,2695465),(1326,186923755413586),(1330,16712007905),(1336,53171412006152339592386521243599503389),(1339,1540287703248683030),(1342,140754468716734),(1346,1878069769795043388),(1348,4169450602749797728288),(1350,508960088904695816),(1351,4169419077552741859360),(1353,8486006732595835609110),(1354,141303955292272),(1356,14698586269),(1360,4169419077552741957661),(1364,3481929),(1374,13208332683068834242601),(1376,137454927200439),(1379,15973703870),(1381,117661570228358),(1382,140754267414711),(1386,31133566489222998084861974),(1389,15973728443),(1391,1031445275444158597),(1393,1031441426817859781),(1395,139104865665236),(1396,16712007893),(1399,436893148481191968),(1403,16712007895),(1406,29319661241973535297241117),(1408,7674566190327676371077),(1412,508966136084504593),(1413,14020088513050473963580),(1414,14496800918),(1418,3800421122591674408982),(1419,138003474981060),(1426,10737606665),(1429,463918596079403028),(1435,11806479219254102499369),(1446,1035945576267300947),(1447,117655261208647),(1449,9445804949457486725286),(1457,138551150108828),(1468,1612345298226176038),(1472,1139534415280120018),(1477,14497013920),(1478,238057085599776),(1479,1499314),(1484,563012082606768145),(1488,193520556679200),(1489,1477242806694608904),(1490,436893148883714056),(1497,122060555919507),(1498,1441214007192395808),(1500,1396163716931960851),(1502,1648378493358686247),(1503,1396163717401862163),(1504,136354408882380),(1506,137454927142975),(1507,235851754373152),(1510,13208332681418425950249),(1511,1008885487810977801),(1520,68916889244808477129572509),(1523,136353871487108),(1526,118780872923779590154469442),(1532,25502392379),(1536,569517103203430547493825347719),(1538,16711950551),(1543,130857119236286),(1547,1026939476592181380),(1551,69218862224589580804358277),(1552,7010614031154278482062),(1555,13577366650332836921392),(1559,14647106643980540108804),(1562,140753461821563),(1564,1603340847884836949),(1569,1589797059492626440),(1572,75867696095160893629923471),(1575,140754267521199),(1578,1603350193599430733),(1581,123705595445384),(1583,1396172513025081391),(1584,186922681647181),(1585,7261379967809664439706084396597314),(1586,1126021966526398639),(1587,1153043561941565590),(1590,1139528367697477686),(1591,17181909207),(1593,122113314206249756794478624),(1594,11363757328498919055401),(1599,1139534415280120004),(1602,2040033),(1610,118757994406021),(1612,12101573074643205824517),(1613,463926293265309781),(1614,9664471121),(1615,14496702599),(1617,202866405539872),(1618,4169459609949052469280),(1619,118757323317381),(1621,14496825479),(1622,1657386792661942313),(1623,77380034145969475148890263),(1625,137454457438383),(1627,9335178527112722612397),(1628,34156213151733582917926950),(1629,3579060210201847570461),(1646,119997989111270446650196038),(1648,436899197472735254),(1650,1126026915805282482),(1651,1387141674270367764),(1652,563012082606710825),(1653,1477242804748230673),(1656,123709554827400),(1661,446468079699696563647250194224706793029698),(1662,1153043562142892182),(1663,123709823819986),(1665,208915598770229),(1668,1761493),(1675,1540353673946349590),(1677,9335178530960543547549),(1681,972895731106570390),(1682,1896059428286267400),(1688,12101573072442370629649),(1691,13208868660355175080006),(1692,1441205211233591313),(1694,15385147566807593812028),(1695,124825649622825273462874167),(1696,999919528296767623),(1698,16980582616),(1699,16980582615),(1700,1121518367436087431),(1709,118757993406473),(1710,1013430877135978650),(1712,8302034751047790600349),(1716,138554371571901),(1718,508960090515554321),(1725,1950120765085261856),(1727,123709554925718),(1734,16980582613),(1737,421967749342159458715783104809592705564676),(1740,1153058409375604949),(1744,15089819494550180372486),(1747,139104932921557),(1750,7896161312438114230322),(1752,1878069767647412269),(1753,16040902799),(1755,10067517576),(1756,1603336999258464292),(1757,139103322169557),(1763,208915598630972),(1765,14564368470),(1767,136903760986196),(1768,136903761199188),(1769,139104060407996),(1776,2150158272886700134584118252052486),(1777,767611684168060962188527058950),(1784,1139536064413335652),(1790,116010960257179),(1791,999917878961766535),(1798,12752183443),(1816,3984951637365066612804),(1827,1860043277261791270),(1832,208915598884893),(1841,208915598762037),(1844,208915598770235),(1848,1387137825308483604),(1861,32039855025580842439712786),(1869,463926292795531286),(1877,886453927976544622506294968343),(1885,1540278906819895303),(1895,10804756496),(1905,591804860204249767501827850386),(1920,981897979001675909),(1924,32039855016569794759639046),(1932,16644825292),(1934,16644235396),(1941,13208377720165357772847),(1945,16711024736),(1949,1117011465582215300),(1956,9224407986827613700246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5456681ed1891 0x81452b8cea80df 0x24041ba81c706f6 0x2794675408180d2) (w 0x32b4047876f06f6 0x2b0420f85cf0fda 0x1bc22085350102 0x142c0b282990f72)) (q (w 0x1be2a383550172 0x48404a824d017d 0x2e403788f5073e 0x6042858161023e) (w 0x7b2037c0f506aa 0x238c03782350a5e 0x6041aa850b04f6 0x594024811280df))) (q (q (w 0xa7a024c0f506aa 0x107c2ec86190542 0x1ee403484410092 0x7d4303806f05d2) (w 0xd5413d81650a8e 0xa640c080f50a16 0x1f6c67488c90642 0xc403e88bd0676)) (q (w 0x22bc02380eb11c6 0x280a018c037008a 0x279401240378656 0x572023c9051366) (w 0x197c0c9842510fe 0x21fc44c40498c42 0x1242798953004e 0x21e400e865f063e)))) (q (q (q (w 0x12601880450012 0x197c024887f18d9 0x3512024c031008a 0x2400e80491ba2) (w 0x1260b78031008a 0x15f2037c87f000d 0x74037804910fe 0xc402280090cbe)) (q (w 0x22024c0450456 0x264c094406f808a 0x10f400288cd11aa 0x2142a1860e80fb) (w 0xe8421e88df1196 0xdc2d281288103 0xc4c0404085887a 0x21446f80270986))) (q (q (w 0x9e018807d008a 0xe2427a84f70265 0xc7c013829912a6 0x46a013c031000a) (w 0x9a03ec079095e 0x124037885102de 0x231c04187b6804f 0x5bc46b834f0ed2)) (q (w 0x35c05a4081895e 0x339c2ac8347068a 0x73c58a82f30daa 0x5bc0a78dad0102) (w 0x235c4728b4f0656 0x114157802711a2 0x14024806f10a2 0x258c2f640278062))))) (q (q (q (q (w 0x16e42db813b0ee2 0xdc51887390c3a 0x13dc0b7897d0a4e 0x74421e82a909ea) (w 0x217c431885d10ce 0x14428806f004e 0x125a013c0490062 0x230439f8ae91af6)) (q (w 0x32ec4be85270b86 0x1446a832b02de 0x78a040c43d05c2 0xc425780f50906) (w 0x9ec698834a8107 0x13cc379855713ca 0x140418953176a 0x170c040831f0742))) (q (q (w 0x124037843d15fa 0x20e018802705c2 0x4ec4f287710429 0x13dc39b87390b6e) (w 0x149c51885a50c3a 0x1b3c01b8427029e 0x21e457e831f0106 0x1bc04083a1087a)) (q (w 0x5bc0188049004e 0x19741a98ee2806f 0x3d430182bf0582 0x2062798b8f06aa) (w 0x23444728b4f029e 0x114013806f006e 0x9e0248031000a 0x1f5421e86cf0051)))) (q (q (q (w 0x562014c7dd0642 0x39407384f7068e 0x254c00181070daa 0xa414c81cf162a) (w 0x10f43ea87c7084e 0xc8400287d30742 0x3782014c2af0fba 0x13d427b899506fa)) (q (w 0xaa422983690262 0x10f43ea87c70f96 0x356c0544037855e 0x12bc03e8299162a) (w 0xa40b483b5006e 0x10f400287d3055e 0x202014c7dd0642 0xa43e282a9000a))) (q (q (w 0x1f643e987dd0642 0x1402280270f9a 0x11411580490062 0xa66428030804f) (w 0x35b40124027804e 0x26cc72389e505c6 0x10f43998737120a 0xde1f08114804b)) (q (w 0x9c257804982ea 0x5d45c5406f8062 0x20607189c680fb 0xc4257865f0ab5) (w 0x1d2041c02709ca 0x174c33486751ce2 0x3940018cb900ce 0xa640e780e70152)))))) (q (q (q (q (q (w 0x1d621e83a110f2 0x12bc08c807d10cd 0x20400288d50742 0x24013806f0106) (w 0x1552040c0450062 0x16bc02e85ef08ce 0x1d0c3b5836b0796 0x2b544cd81c70e02)) (q (w 0x5241d0843d0a86 0x188432f8d450b32 0x2284002860d004e 0x2407585c3055e) (w 0x257a041c031008a 0xe1461786eb004a 0x16bc2a18e3106fe 0x197c2cc836b1be2))) (q (q (w 0x9c04183a1087a 0x21a444c80050c1a 0x2407588a10b86 0x2ca012c031008a) (w 0xdac2f08df1031e 0x9400186210cbe 0x183444988990b86 0x9c00280811142)) (q (w 0x114018800901d6 0x374454a855a8007 0xc472889d09ca 0xc400480eb004e) (w 0xe0188c85008a 0x9673189270f31 0x20649689710561 0x36c462f831912ed)))) (q (q (q (w 0x1c2c38186e71216 0x13d437586fb0716 0x20e15783a109ee 0x340c3c580470f21) (w 0x10f443c80830b6e 0x20e2578030808f 0xd2414a82ff0dd9 0xd9c639823d04d2)) (q (w 0x1be436e89b306c2 0xe841c5870b0e02 0x1b1437486c90642 0x243437586a90df6) (w 0x10f419084f709ea 0xabc03a8b14810b 0x1bac4f28cdc80eb 0x1c0c1e387008117))) (q (q (w 0x21844938d02811f 0x13cc0478cfb0b6e 0x33a419083a1087a 0x1f4000885c811f) (w 0x12e2000c00510f2 0x2340488861068a 0x3843d887f110ba 0x6c2048001072e)) (q (w 0x230415a843d080a 0x21e4235812d000a 0x22a000cce90642 0x2cdc4fe86f30b6e) (w 0x10f467482990642 0x22c1a1808e8117 0xc8443c82a90742 0x2404180250002))))) (q (q (q (q (w 0x8ac03780310006 0x6013846b008a 0x9c2358dd10091 0x57a024c0010062) (w 0x237404f84190abe 0x6c1018519193a 0x5d4089840500ba 0x2c5401580e3118e)) (q (w 0xc84235812d055e 0xac03e88628057 0x2400288d10092 0xad4022822b0006) (w 0x11ac01880011ba2 0x18f40134001804e 0x12c444b40018002 0x30bc13a8b2a8057))) (q (q (w 0x9ea024c453055e 0x13d410f406f86aa 0x3aec4af83ff0462 0xc0406a87250e6a) (w 0x9aa03ec3210262 0x20e00284f302ea 0x2a144828e8b0911 0x1fec39a87330186)) (q (w 0x20c4af821701c2 0x230424b807d10ba 0x225c5a6802b087a 0x9c0188005119a) (w 0x21e400183210002 0x1f602280090456 0x21e40428171008d 0xc8400388550552)))) (q (q (q (w 0x1e542dc8d02808f 0x247c16989a90352 0x17c42b840838642 0x340c31983190b72) (w 0x1c94393890b0ea6 0x10f41b4837d0642 0x216229834d09ea 0x26cc31985f11d55)) (q (w 0xf2c38187011216 0x36840428a77007a 0x1aa435880490106 0x13d427b86eb07a6) (w 0xda41a6837d0706 0x10f4012804708a6 0x11e43c83210742 0xc2041c1eb0379))) (q (q (w 0x8ac0018001008e 0x11e03e80450012 0x30bc15283290175 0x215438886c9055e) (w 0x99c003838506fe 0x10f434c80811c62 0x16c400080310742 0x11c00180250a86)) (q (w 0x24115887900fa 0xa441124007808a 0x1bac4af808d0e7e 0x24d411882cb06fa) (w 0x35421e8321055e 0x7cc4db404781ba 0x1d0470680ff06a2 0x21741db80f50a7a))))))) (q (q (q (q (q (q (w 0x4c451387b1008e 0x40138897169a 0x11400488790642 0xc0188005004a) (w 0x4b403a85c2808f 0xc40128001004e 0x11400480470006 0xf4021825c80eb)) (q (w 0x29dc06a84f5050a 0x214098834d11d6 0x21e421e807508a6 0xc01280450012) (w 0x1141158007008e 0x1ac21a83c4800f 0x7f427a86eb1e12 0x1c9439a88e911d6))) (q (q (w 0x19b434484530e06 0xa2c6d88532804b 0x3684118875f004a 0xc8422982af132a) (w 0x302012c0dd01aa 0x7f407187b71d9e 0x114c392873514ee 0x6c40778550807b)) (q (w 0x231c24b856b036e 0x340c1bd85af14ba 0xf44a4890b150a 0x2d3c098802510c6) (w 0x144688027025a 0x227422988d7110a 0xc41908045115a 0x1c00080031176)))) (q (q (q (w 0x1d6c10786e0804b 0xbcc0248c751b26 0x114c1578995039e 0x21cc09880dd0642) (w 0x72c27b848a807b 0xc646e3819b08f2 0x242c3b98c611a06 0x35419084531292)) (q (w 0x10e439813101ba 0x1c9447484f300dd 0x5fc01e88630086 0x9c5a781890f6e) (w 0x2214018800511a2 0x22b444e845311ae 0x400188bb008a 0x60148025000e))) (q (q (w 0x116a001c0e31d35 0x11cc3a0400789ea 0x26cc55484ec804b 0x133a013c4f509ee) (w 0x2b8c5c0402989c2 0x9b400d403198fe 0x13ac07d403d8856 0x4185845d0946)) (q (w 0x41228c6e8087 0xc2c5f38d22808b 0x128c22e897b0052 0x116000812f008a) (w 0x11e00082bb1a35 0x402382bb0205 0x59c01040498566 0x18e421d82770aca))))) (q (q (q (q (w 0x18bc78c8a7d0cba 0x419b82c5036a 0x10442c386650626 0x1ae00081b5049e) (w 0x1be00084af0505 0x50c0088f190241 0x5ec27282bb04da 0x5bc54440118002)) (q (w 0xa3c1b7833080eb 0x1cfc37c86c106ca 0x443ed816f0a4e 0x2a403380690f72) (w 0x10f414c88db0a96 0x148443288e300d6 0x28cc25240118002 0x5d40cb87ed0b8e))) (q (q (w 0x2a6402384e50576 0x5a023c0010c42 0x8e401a86410bb2 0x374c65b85c50c5e) (w 0x24c2798509066e 0x42a386210a36 0x1cfc5c68034802f 0xa42938f190bb2)) (q (w 0x1f6c0b7801709c2 0x10f400888d3008e 0x146c03588e30532 0x18ea008cd8d0012) (w 0x2e0448c8adf0092 0x12b426b803118fe 0x4bc02280110456 0x80425040118002)))) (q (q (q (w 0x350200bc6091466 0x84c00d87410976 0x10c251897b0616 0xa61778001036a) (w 0x1c40108055022d 0xd041c9824d0e82 0x18f4109847f0572 0x12b4127858b0372)) (q (w 0x40da80110c56 0xd6000803e8063 0xfe00081bf183d 0x28cc52784d10901) (w 0x161c2c58a99096a 0x5ec06040438002 0x14ac3dc8f1d008b 0xd0448a825b053a))) (q (q (w 0x238c21e80430fb6 0x1044127822b0572 0x6d401480310372 0xa600080110c56) (w 0xc0c58b85db189d 0x2a6401e8a4f09a2 0xaf467240318002 0x57c3a086491bfa)) (q (w 0x2b6c04f8ca7089e 0x1262023c0010bb2 0xbbc1858bc117ce 0x1260048dcb08ba) (w 0x10fc03482970151 0x1d845f68a0280d7 0x34fc5e685d50be2 0x109c17088511366)))))) (q (q (q (q (q (w 0x3c74088407d8742 0x2a43dc805d007e 0x24543ed817500d6 0x44242822b087a) (w 0x148a01fc8e30532 0xf5428c85d90a5a 0x151c10d87b90062 0x1f6c0ba803f11a6)) (q (w 0x238c14c843d122a 0x44315822b0cce 0x5a018c001090a 0x12b426c8cff1232) (w 0xa6416340178002 0xfc0a987b8807f 0x238c2568011039e 0x17c3f680170fb6))) (q (q (w 0x1a343b340858992 0x2ac6568097177a 0x7340e4868f0ee2 0x1a40b5803f0dea) (w 0xfe14c87eb0882 0x3c7429585451601 0x23d404f89bd008e 0x234c2a3803f0f72)) (q (w 0x5c3ed82b3010a 0x1c143f688e30812 0x12b4264805f02fa 0x18ac01480490062) (w 0x84a00bc0010022 0x114468b40298002 0x5c29088648063 0xf7c6a440178002)))) (q (q (q (w 0x126c07882ef0e82 0x11ac6e78009002e 0xc4c00b403f802e 0x12626c847c808f) (w 0x17ea02fc1530f6d 0x17452640858742 0xe840e7811700be 0xfc04280e300d6)) (q (w 0x321400b405f808e 0xfc242805f0456 0x454076802e80bf 0x24543e981750086) (w 0xa646428013087a 0x14008805f11a2 0x12bc023803f002e 0x6fc021402f802e))) (q (q (w 0x24543e28b0d0666 0x5c2578011087a 0x11c01788630532 0x42c19940118002) (w 0x8ac0be81150236 0xfc24284af0022 0x460008017005e 0x46008806f002d)) (q (w 0x5e3a08077085d 0x77c19b840d0471 0x1c40f4821d065e 0x78419b402f8002) (w 0x5c03b84df043a 0x4109802f0e82 0x16e430d8458805f 0x28c44868a03194a))))) (q (q (q (q (w 0x12d43ed832702de 0x7a410e828703be 0x234c428801700e2 0x16fc25a403f8002) (w 0x3cac16840438002 0x17c430d861d1366 0x28c42938a030e66 0x10c3ed832702de)) (q (w 0x6d409783fd11a6 0x10e00088e3087a 0x77c544833705ed 0x1c40f4821d050e) (w 0x40da8213002e 0x14342088194808f 0x18a43a0865d0a26 0x173c143802103be))) (q (q (w 0x6d410985e50bde 0x65202fc0010c42 0x19742a085130a1a 0x9f431485730e82) (w 0x178c01081c703be 0x431081b5050e 0xd8c2e78bc480d7 0xcdc02f806b194a)) (q (w 0x1be431082130622 0x1dc439989b30e7e 0x59c46985270e72 0x13f43ed816f008e) (w 0x6d41278001036a 0xba023c001087a 0x11c26080fd0816 0x214443288e30086)))) (q (q (q (w 0xbe0008009036a 0x1a414b8c4303f9 0x1bbc2fa896e8087 0x5bc19387f706c2) (w 0x33f40dd84b4808f 0x145c07b817518ce 0x24543ed8001115e 0x10f428d812f0cce)) (q (w 0x26a02fc00111c6 0x1ee420b81ef073e 0x6b469c80890c12 0x9440df83430c5e) (w 0x16c0cb87410036 0xaec509841502ea 0x1ae00088af01ee 0x1f6c0b78ca305f1))) (q (q (w 0x236c2a5851700d6 0x1884315843d115e 0x105407b81c080d7 0x1ee4293816f0fb6) (w 0x27e43b8894f0536 0x1bcc37a86f713ca 0xa6421e805f00d6 0xbc43288af11c6)) (q (w 0x1c5c294402f8002 0x39427b8f0900fa 0x1c042848b01ce 0x10cc043405f81d6) (w 0x11c48a87ff068e 0x82c178406b82de 0x40da81e9049a 0x161c4e1811a80df)))))))) (q (q (q (q (q (q (q (w 0xfc2798167022e 0xff421e88d3069a 0x114c0da82130966 0x199c471889f01d6) (w 0x146c008848515ce 0x724043403f8002 0x2434003843300d6 0x5bc19389150ffe)) (q (w 0x39478440078532 0xda427b84f500c6 0x114c1a680a9010a 0xf5c2b74063887a) (w 0xc0c250849509d2 0x1ae000800f0022 0xc5c1928bb907dd 0x280437386c1038e))) (q (q (w 0x186439f871f16a6 0x195c4af87fb1596 0xd5c2ed84f30a32 0x237403582610a12) (w 0x234c2a3821b0f72 0x5d4259843d00c6 0xfc14c80070fb6 0x114c07588e30cce)) (q (w 0x227c46d886515ce 0x121428d88510022 0x319400d4007805e 0x1884509862f0942) (w 0x55c2b2402f8002 0x3ac004403f8ace 0x1f6008889c80d7 0x3ac0048d47025d)))) (q (q (q (w 0x4003807d010f 0x274279896c80fb 0x47c18883030916 0x22600085a90956) (w 0xc9c023834700bd 0x13cc0a7405f82de 0xa9c3ec808b8762 0x1bc10e8271047e)) (q (w 0x2c03880f903d2 0x84c0048b4f002e 0x146c0da8497079a 0x1c00288d100fa) (w 0x17c3ec408d8002 0x235c04280e30112 0x17e0e780430f6e 0x5fc6558c950e81))) (q (q (w 0x3dc28b80568113 0x2243ec80470686 0x17c00480f10952 0x2340e780430f6e) (w 0x1f4431889d11a2 0x10e00380050022 0x197c2cc82990d75 0x14f42bd4047887a)) (q (w 0x5c43e587a90576 0x44097804702de 0x22c3e540478002 0x874138823f054e) (w 0xe844e081e900de 0x5c004800b00e2 0x6d424b83cd0426 0x11c2dd80050a36))))) (q (q (q (q (w 0x400880070086 0x21459280a880af 0x1f2c0ba85fd0012 0x10f402b8299122a) (w 0x10c02380110b76 0x41274047800e 0x11c043800680af 0x104401f405f8002)) (q (w 0x125c21e85270e6a 0x40218007036a 0xcc41b8870e807f 0xdbc36682b708ae) (w 0x2fe4316834707e2 0x242c5da83650a0e 0x167c37c86c11292 0x2a2439f87350e6e))) (q (q (w 0x1ffc14c843d0a4e 0x152c02f803f0002 0x1a02fc0470086 0x6d402b407d9a8e) (w 0x308411c40878002 0x9cc138805100aa 0x1c40f4806f043a 0x125c0438213002e)) (q (w 0x1c0b48005036a 0x5a42fe40178002 0x106c12381ea80a3 0x156000800f037e) (w 0x1543a080f90f69 0x32c181862f013a 0x156000853d0af6 0x1be3d980630f61)))) (q (q (q (w 0x1543e987d500c5 0xa64028800900de 0x10c0038005002e 0x11c02f817102de) (w 0xc44027857a802f 0x174c2e889231406 0x1f40978ca51512 0x1442e843d10a2)) (q (w 0x1c1e682990952 0x14400080170086 0x16e441b4047800e 0x3294544890b0ba6) (w 0xfc29382990e6a 0x13d427b885f10a2 0xda41be8453069a 0x24075800510ba))) (q (q (w 0x10c21e8007008e 0x1e00b801110aa 0x5c43e280550f49 0x10c00b800702de) (w 0x1e644b88572800f 0x33a00bc5a10b46 0x40d6403f8002 0x11e00081b88087)) (q (w 0x69a027c0010579 0x413240518002 0x17e00082b880ab 0x6fa037c0010375) (w 0x415d407d8002 0x22e0008302810f 0xcda046c0010161 0x419e408f8002)))))) (q (q (q (q (q (w 0x24e00084108123 0xb0a04ac0010829 0x425040978002 0x28e00084b48137) (w 0x13f2052c00109a5 0x428e40a78002 0x2c600084fe8157 0x12aa059c001067d)) (q (w 0x42b040b58002 0x2ee000867e8173 0x4ba05fc00105b9 0x42c340c38002) (w 0x33e000858a8197 0x1672068c0010b25 0x408540d58002 0x36e00085ac81af))) (q (q (w 0x62016c0010059 0x432040198002 0x37e00081b481bb 0x16a070c0010365) (w 0x4092405b8002 0x3be000816681d3 0x8fa07ac00109bd 0x416b40fb8002)) (q (w 0x3fe000824681fb 0xff2081c0010299 0x410041058002 0x42e00084b6820f) (w 0x3a086c00106dd 0x41e1400f8002 0x44c20c806c8003 0x44e24b8a6480db)))) (q (q (q (w 0x4660038f3311c5 0x6041d483ab0229 0x1984052411f894e 0x108c18441238a06) (w 0x8bc08480f702fa 0x1cf425385030592 0x47c09181050213 0x22bc00388bd01be)) (q (w 0xe4403b80fc823f 0x131c7a4801b01f2 0x32c28583571466 0x6040518093019e) (w 0x6e00e810501be 0x18d41bd80930f0d 0x24e378890b150a 0x71c39480e30221))) (q (q (w 0x861af82870042 0x1b9c485832d0491 0x1cac39280d3055a 0x29dc595801f0122) (w 0x8408880e301f2 0x24c3f587b900f2 0x6c3ed832702fa 0x214408288d30742)) (q (w 0x3ac22980df0232 0x47c46d88bd003a 0x6e0088007113e 0x1c1e681130455) (w 0x22c021401b8036 0x1f449085bf0c12 0x140c0c08dff0e82 0x424253856d0e7a))))) (q (q (q (q (w 0x8600388bd0ada 0x8d429b80890895 0x2c39e84cb009a 0x60428184a708be) (w 0x2e41fb8d60809b 0x129c22f8547009a 0xc146fe404d8a06 0x136c30483990086)) (q (w 0x13449080f702fa 0x234c22f800b00fa 0x22f425385030042 0x2e457801b000e) (w 0x8603484410151 0x27c03e81eb0835 0xe7c18380b70e82 0x3c00c82cd0242))) (q (q (w 0x38c28580210f72 0x3e0c08299010a 0x1bd44f289f903cd 0xce403d40198de6) (w 0x61c04d808b020e 0x136285854702ca 0x1f40658cb30145 0x1bc051407b81f2)) (q (w 0x1ec026862f06ae 0x60400788d30a16 0x22f424281190036 0x23ba007c00b000e) (w 0xc6c19683830bea 0x242c5428bbf1ca2 0x226c37786f11212 0x8e2026c0eb064e)))) (q (q (q (w 0x13e0278127017e 0x1b1c1c8823b0b99 0x1f461785670aca 0x1d0203dc851003e) (w 0x274607807b009e 0x5840b28db30132 0x8410c80e30f72 0xa6400e856d010a)) (q (w 0xd1c1a1817d0a16 0x3c3ed804d068a 0x46400d889f11b6 0x1c45e800b10a2) (w 0x643f540218022 0x81436080c68033 0x191433a806701b2 0xc340c382390476))) (q (q (w 0x394171816102ca 0x121400880e301ce 0x151c1a180eb064e 0xfbc06980c4809f) (w 0x11bc15686b90e2e 0x18941bd860b150a 0x1d04095801f037a 0x8ec0378029073e)) (q (w 0xc340c380990472 0x5840b2811d019a 0xd1c1a1832708a6 0x643dc8547068a) (w 0x84469804f01d6 0x1f6c285817d009a 0x121446d8299001e 0x1c45e800b0232))))))) (q (q (q (q (q (q (w 0x214400d8011113e 0x2a143b68cac80df 0x2dc1bd85cf085a 0x4ac03f81bd158e) (w 0x440b1830d0472 0xdec542876c80f7 0x35a42168569195a 0x11a425e83d90a6e)) (q (w 0x17a402f80dd061e 0x56a03fc0110472 0x1db4103848d0782 0x2a1435c87030e4a) (w 0x8ec0de810d06f6 0x2b2c2c685cf00fe 0x7c403d814b013e 0x3ac22984850a96))) (q (q (w 0x6c08c8299003a 0x7c2a383430a16 0x164006401d80fa 0x20a006c2330bb6) (w 0x17c29782391aba 0x25c02380cf0cb2 0x1ec00e814b013e 0x3b403e8073001a)) (q (w 0xc9c03780f901e6 0x643dc85470686 0x84469804f01d6 0x1f6c285817d009a) (w 0x121446d8299001e 0x1c45e800b0232 0x214400d8011113e 0x81464f8bce8017)))) (q (q (q (w 0xcd404886b70e82 0xe6c30086090532 0x3c4254822f1242 0x2c00288b5039e) (w 0x1c28b801b0232 0x8aa007c00b180a 0x3c0058007190a 0x216464288648017)) (q (w 0x1e04680070016 0x34407a81390235 0x25ec251845d182e 0xbf4088400b800e) (w 0x29c04a817501c2 0x163c004400f81ee 0x6635580ba8023 0x1ee407b80950b51))) (q (q (w 0x153c00c401b82e2 0x23fc3f787450cea 0x1cd406c80d300c2 0x10fc0fe8221174a) (w 0x1ee200cc38102de 0x1d0200ec05d1b6e 0x8605a801f81ea 0x11e1c385b30e89)) (q (w 0x13662a84bf1741 0x13e00284c515ed 0x305a02cc0071191 0x5f408040618c12) (w 0x2f9c2fc406f894e 0x5f4256803680e7 0x45406b8024806f 0x12b40be811b1956))))) (q (q (q (q (w 0x9540e24025800e 0x1c0a1810b0086 0x46a021cbe10c12 0x1a9c028407b817a) (w 0x342400440518ce6 0x2cc07a806080fb 0x28cc6004061800e 0x3a411c80a103be)) (q (w 0x15c079807100be 0x3c7202fc0210166 0x3040c181e90066 0xa743dc817b00a6) (w 0x23c2d38007050e 0x238c2cb805f0622 0x25c45e87db02de 0x1f424280250162))) (q (q (w 0x9600380c30ada 0x21c055805b003d 0x1cd402383ea803f 0x98c29380d9074a) (w 0xe0455083e7151e 0x238c0b78033887a 0x1bc00788bd0fb6 0x9444f806b11b6)) (q (w 0x13ba007c0590186 0xbbc005897b0592 0x3dc022400b9b96 0x36c39a81fd0f72) (w 0x146c005889f0702 0x164007862b0ada 0x1bc45e400b915e 0x2e457800b004b)))) (q (q (q (w 0x227a01bc0371179 0xe31e8d7f0006 0x3cc78e80e1085d 0x13dc1d3814e808b) (w 0x5d401a8278808f 0x43c2cb8044806b 0x1c0ba807b006a 0x146c0ba807b0966)) (q (w 0x116005856d090a 0x1d0467e852f1765 0x1dc038850b01f6 0x227c74d80e318b6) (w 0x22f431e81810006 0xe0058059008a 0x1be4485894f07d9 0x318c3ab87510eaa))) (q (q (w 0x11c4be84f5009a 0xe842a1814f02de 0x2c00187db006e 0xe4288059001e) (w 0x74c01185bd00a1 0x2de41e48db91872 0x26cc3bc8aa90e92 0xe0423787170e3a)) (q (w 0xe84001889f08a6 0x2c02c800f0a86 0xe046886511b6 0x2e047853d0041) (w 0x176c0f08caf0a11 0x199c07d803506ae 0x8e68488ae801f 0x7c00d897f11cd)))))) (q (q (q (q (q (w 0x16ec471843d1192 0x6e00388af0006 0x1f6c0b780190081 0x8c2dd83810036) (w 0x238c4648851087a 0x22bc01280070006 0x234c058800e8033 0x72007c51b0006)) (q (w 0x19d41c28ba300ca 0x1cdc37c89e512ba 0x39c07285270e7e 0x23240b7843d01c6) (w 0x378a00dc00711b6 0x84059803b055a 0x14942798cb3011e 0x1bdc3598909129e))) (q (q (w 0x5bc53886c90dde 0x32cc00587b8803b 0xfa42d98f19125e 0x1c00188d31192) (w 0xe74670801c8017 0x10f400188d30036 0x236c432800b02de 0x23244be88e710a2)) (q (w 0x6400787db012e 0x3cea005c00711c6 0x1ee403c817b192a 0x29744a4873503fa) (w 0x146c24288c90966 0xc00585bb08a6 0x33c2005c0070032 0x2e64473400f80f2)))) (q (q (q (w 0xc4400781c30f72 0x232425688e300c2 0x2c45e8019090a 0x12c4471400b800e) (w 0x64007c48500d6 0xc00585bb1192 0x1114469400b800e 0xe001800b00aa)) (q (w 0x2e0018dcf022d 0x29418884f30885 0x152432b401980ae 0x64074862f0cb2) (w 0x4440bd87a9053a 0x197c310816f087a 0x25ac3e5897d0986 0x22546428013113a))) (q (q (w 0x1c00182ed090a 0xdcc2ef400b8016 0x25c5b1802d0cba 0x5d407c8145028e) (w 0x12bc0308d450236 0x660018c85000a 0x6e00580f70011 0x66001801905d9)) (q (w 0xc00484a9022d 0x5bc6178936803b 0xe0c1be87d10dd6 0xd3421e836912d6) (w 0x230c42d88c1118e 0x7e003845310a2 0x1c5c38e80271935 0x12c452e88d1169e))))) (q (q (q (q (w 0x4c0758453003e 0x14005801d090a 0x2e0018c8510a2 0x2940b784f30421) (w 0x1214043857d0cbe 0x11d407f8f008027 0x1f2c01c810302ea 0x30c50a897d06f6)) (q (w 0x270407a80e10026 0x224c44a85430742 0x1400d8897113a 0x38c00c8003190a) (w 0x2a009c0070016 0x2a4c463401981ee 0x18bc69b401b800e 0x1d4c18882590c66))) (q (q (w 0x3d407080391216 0xdec392872709e6 0xe8453b834d01f2 0x12c421e88c106d2) (w 0x8ac03584530036 0x38c00980190012 0xc64280050016 0x1c6416d400b800e)) (q (w 0x1c44e88950f52 0x1c40788c68027 0xe840b88a8c8033 0x6425888c10f5e) (w 0xc440cc8c9d0026 0xa4004822b0186 0x2bdc57489ad016a 0x1c403c80ef0e82)))) (q (q (q (w 0x3214005805d00ee 0x2340038003000a 0x12401886768007 0x4e14480028017) (w 0x10a00cc08b0079 0x6200dc003000e 0x238a00cc5d90bb6 0xc003889d015a)) (q (w 0x7e642889e803b 0x1433184c51b31 0x1d2010c003000e 0x2f1c3aa40258192) (w 0x9e001843d157a 0x19144f28c990ce9 0x39c2938aef0e6e 0xc21e829901ca))) (q (q (w 0x27240e484628053 0xb600182990aa6 0x338401683470049 0xc541918029073a) (w 0xc013843d0532 0xc46d843d12ea 0x16405887db02de 0x7445e802310ca)) (q (w 0x369a012c0c310a2 0x30c0128005098a 0x960468003000e 0x14940098ba1015d) (w 0x2efc42482e48027 0x9e001832506b6 0x27f458583431869 0x5c43dc8019004e))))))))) (q (q (q (q (q (w 0x2af464c88d30026 0x26cc4f2894f1cd2 0x5d437c86e71216 0x1db43b5876f0eea) (w 0x16c461382670eee 0x236c46488650fb6 0x21e414c8023122a 0x10f4012862b0cce)) (q (w 0x1c001801d117a 0xdb438c876c8027 0x232406a8c270332 0x22f421e801300aa) (w 0x1c00e80250532 0x1c00180ad0006 0x99c04087108027 0x16c421b8067185e))) (q (q (w 0x373c45080a9010a 0x226414c8615135a 0x22542dd854310d2 0x142628893087a) (w 0xc00e8013113e 0x4c44f85c3000e 0x36ec00381c28027 0x38c00540198186)) (q (w 0x1ee439288f500da 0xdec1888b091a7a 0x136410681810036 0x12b422684c90b62) (w 0x1972005c0070006 0x8ec285800d0bd2 0xd1409b88d30b9e 0x2af40d0840f0686)))) (q (q (q (w 0x1bc43a8876d06be 0xc9c3dc8191030a 0x113400587db03f6 0x1642d88865095a) (w 0x7414c80190022 0x1c001889f0026 0x8400f400b811a 0x11ac005c00b0026)) (q (w 0x187c20d87b8801b 0x9440178343007e 0x16c0cb8741072a 0x3dc28b80c3010e) (w 0x1c457809502ea 0x10f43454011801a 0x16d41e740138016 0x2a246528aef0826))) (q (q (w 0x1f6c0b78033151e 0xa6421e80130022 0x232443288db11c6 0x22f400380030016) (w 0x1c00588c9001e 0x176412b400f811a 0x3c47380150356 0x1cf425380888023)) (q (w 0x1104692876e8027 0x1ee41cd80691102 0xe042538013045e 0x44e988e31192) (w 0x2c00380030a36 0x129c0084001801e 0x136c0394011801e 0x7ec3dc84a70212))))) (q (q (w 0x3c28188c90022 0x1c00087db11c6 0x2324258806a8003 0x238c003800b115e) (w 0xc02780018002 0x23442d400f800e 0x18a008c873000e 0x73c00b88c70532)) (q (w 0x21cc003800b0006 0x12c00880030016 0xc005800f0012 0x230401588d08007) (w 0x1ac00280030cde 0x1c0068001001e 0x321400040038016 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h46 h52 h58 h59 h64 h74 h76 h79 h92 h100 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1012 u52 52),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z286,Z4093,Z286,Z286⟩,(R u85 Z1170 85),(R (R Z2168 u74 74) u122 122),Z3337⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2413,Z3652⟩,⟨(R u76 Z816 76),(R u36 Z1726 36),Z2636,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,Z2252,Z3456⟩,⟨(R u79 Z647 79),(R u32 Z1513 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3715⟩,⟨Z899,(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1079 21),(R u36 Z2030 36),(R Z3207 u122 122)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R u121 Z1277 121),(R u101 Z2311 101),Z3515⟩,⟨(R Z720 u74 74),(R Z1550 u96 96),Z2488,Z3774⟩,⟨Z930,(R u36 Z1825 36),Z2777,Z3943⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4060,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1129,(R u121 Z2100 121),(R u127 Z3293 127)⟩,⟨⟨(R Z481 u12 12),Z4159,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1341,Z2372,Z3574⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2586,Z3820⟩,⟨Z969,(R u101 Z1896 101),Z2862,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,Z1958,(R u121 Z2944 121)⟩,⟨⟨Z290,(R Z4097 u60 60),Z290,Z290⟩,(R u32 Z1187 32),(R (R Z2191 u44 44) u59 59),Z3352⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R u79 Z2417 79),Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,(R Z2644 u123 123),Z3871⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R (R Z1233 u96 96) u120 120),(R u76 Z2259 76),Z3491⟩,⟨(R u79 Z657 79),Z1518,Z2462,Z3722⟩,⟨Z906,Z1785,(R u101 (R u85 Z2742 85) 101),Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R (R Z2058 u100 100) u120 120),(R u127 Z3241 127)⟩,⟨⟨(R u65 Z447 65),(R Z4145 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1296,Z2356,Z3522⟩,⟨(R u79 Z760 79),(R (R Z1579 u15 15) u63 63),Z2537,Z3780⟩,⟨Z941,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2798,Z3948⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4081,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1140 21),Z2112,Z3317⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1365 u28 28) u59 59),Z2376,Z3608⟩,⟨Z777,Z1659,(R Z2592 u122 122),Z3825⟩,⟨Z979,Z1905,(R Z2882 u52 52),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u37 Z1969 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,(R Z2196 u59 59),Z3397⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z1500,(R u127 (R u79 Z2424 79) 127),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2677,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u36 Z2017 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z391,Z4131,Z391,Z391⟩,(R u57 Z1242 57),(R u76 Z2268 76),Z3501⟩,⟨(R Z694 u46 46),Z1533,Z2475,Z3756⟩,⟨Z922,Z1810,Z2764,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),Z2064,(R u127 Z3251 127)⟩,⟨⟨Z465,(R Z4150 u120 120),Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),Z2362,Z3547⟩,⟨(R u79 Z764 79),(R u79 Z1596 79),Z2560,Z3786⟩,⟨Z946,(R u37 Z1879 37),Z2812,Z3953⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4085,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R (R Z2139 u44 44) u46 46),Z3322⟩,⟨(R u76 Z542 76),Z1384,Z2381,Z3615⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3829⟩,⟨Z983,(R u37 Z1915 37),(R u57 Z2923 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),(R u101 Z1986 101),Z3105⟩,⟨⟨(R u79 Z331 79),Z4118,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1200 32),(R Z2219 u123 123),Z3418⟩,⟨(R (R u76 Z616 76) u92 92),Z1507,(R u127 (R u79 Z2428 79) 127),Z3708⟩,⟨Z883,(R Z1761 u100 100),(R (R Z2696 u100 100) u120 120),Z3881⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4036,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 (R Z1075 u69 69) 85),Z2025,Z3199⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,(R u121 Z1265 121),(R u37 Z2290 37),Z3509⟩,⟨Z713,Z1545,Z2484,Z3761⟩,⟨Z926,(R Z1814 u100 100),Z2768,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u57 Z2076 57),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z477,(R Z4155 u120 120),Z477,Z477⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2368,Z3568⟩,⟨(R u79 Z769 79),(R u32 Z1608 32),(R (R Z2567 u52 52) u58 58),Z3810⟩,⟨Z959,(R u101 Z1891 101),(R u127 Z2849 127),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4089,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1166 85),Z2148,Z3328⟩,⟨(R u76 Z546 76),(R (R Z1392 u92 92) u123 123),(R (R Z2406 u15 15) u63 63),Z3619⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3833⟩,⟨Z990,(R u101 Z1935 101),(R u57 Z2927 57),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4003,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,(R u85 Z1171 85),(R (R Z2169 u74 74) u122 122),Z3339⟩,⟨Z554,(R u85 Z1475 85),(R u127 Z2414 127),Z3653⟩,⟨Z818,(R u36 Z1727 36),Z2639,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,(R u76 Z2253 76),Z3458⟩,⟨(R u79 Z648 79),(R u32 Z1514 32),(R (R Z2459 u46 46) u64 64),Z3716⟩,⟨Z901,(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2031,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R u101 Z2313 101),Z3517⟩,⟨(R Z723 u74 74),Z1553,(R u57 Z2490 57),Z3775⟩,⟨Z931,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2778,Z3944⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4061 u120 120),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u127 Z3296 127)⟩,⟨⟨Z512,(R (R Z4162 u60 60) u120 120),Z512,Z512⟩,Z1358,Z2373,Z3577⟩,⟨(R u79 Z774 79),(R (R u32 Z1630 32) u64 64),(R Z2588 u122 122),Z3821⟩,⟨Z970,(R u101 Z1898 101),Z2863,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z291,(R Z4098 u60 60),Z291,Z291⟩,Z1189,(R (R Z2193 u44 44) u59 59),Z3353⟩,⟨(R u76 Z596 76),(R u85 Z1490 85),(R u127 (R u79 Z2418 79) 127),Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),Z1737,(R Z2645 u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z2009,Z3158⟩,⟨⟨Z378,Z4128,Z378,Z378⟩,(R (R Z1234 u96 96) u120 120),Z2261,Z3495⟩,⟨(R Z669 u69 69),Z1519,Z2467,Z3724⟩,⟨Z908,Z1791,(R u101 (R u85 Z2745 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R (R Z2060 u100 100) u120 120),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,Z2358,Z3524⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),Z2541,Z3782⟩,⟨Z943,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2802 u120 120),Z3950⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4082,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1142 21),Z2117,Z3318⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1366 u28 28) u59 59),Z2377,Z3610⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3826⟩,⟨Z980,(R u37 Z1906 37),(R Z2883 u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u37 Z1970 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1196 32),Z2205,Z3401⟩,⟨(R u76 (R Z613 u74 74) 76),(R u32 Z1501 32),(R u127 Z2425 127),Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,Z2682,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z2019,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z395,Z4133,Z395,Z395⟩,(R u57 Z1245 57),(R Z2270 u100 100),Z3505⟩,⟨(R Z697 u46 46),Z1536,Z2477,Z3758⟩,⟨Z923,Z1811,Z2765,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R u127 Z3252 127)⟩,⟨⟨Z466,(R Z4151 u60 60),Z466,Z466⟩,(R Z1313 u58 58),Z2365,Z3563⟩,⟨(R u79 Z765 79),(R u127 Z1597 127),(R (R Z2562 u52 52) u58 58),Z3789⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),Z2813,Z3954⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4086,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3323⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1389 u92 92) u123 123),Z2382,Z3616⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨Z985,(R u101 Z1932 101),(R u57 Z2924 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨⟨Z333,Z4119,Z333,Z333⟩,Z1201,(R Z2220 u123 123),Z3420⟩,⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z1510,Z2435,Z3710⟩,⟨Z894,Z1765,(R (R Z2698 u100 100) u120 120),Z3896⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1076,Z2026,Z3200⟩,⟨⟨Z403,(R Z4137 u120 120),Z403,Z403⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3510⟩,⟨Z717,Z1546,Z2485,Z3762⟩,⟨Z927,(R Z1815 u100 100),Z2770,Z3916⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R u85 Z1111 85),(R u57 Z2080 57),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z478,(R Z4156 u60 60),Z478,Z478⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2369,Z3569⟩,⟨(R u79 Z770 79),(R u32 Z1609 32),Z2579,Z3813⟩,⟨Z962,(R u101 Z1892 101),(R u127 Z2850 127),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4090,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1167 85),(R Z2164 u122 122),Z3331⟩,⟨(R u76 Z547 76),(R Z1393 u123 123),(R (R Z2408 u15 15) u63 63),Z3620⟩,⟨(R u79 (R u76 Z808 76) 79),Z1712,Z2626,Z3835⟩,⟨Z992,(R u101 Z1936 101),(R u57 Z2928 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z288,(R Z4095 u120 120),Z288,Z288⟩,Z1180,Z2170,Z3341⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),(R u79 Z2415 79),Z3654⟩,⟨(R u76 Z821 76),(R u36 Z1728 36),(R Z2641 u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1230 u96 96) u120 120),Z2255,Z3470⟩,⟨Z651,(R u32 Z1515 32),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨Z903,(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),Z2046,(R Z3210 u122 122)⟩,⟨⟨Z429,Z4143,Z429,Z429⟩,Z1282,(R u101 Z2320 101),Z3519⟩,⟨(R u79 Z756 79),(R u32 Z1554 32),Z2511,Z3776⟩,⟨Z932,(R (R u36 Z1840 36) u44 44),Z2796,Z3945⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4062 u60 60),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3302⟩,⟨⟨Z528,(R Z4163 u120 120),Z528,Z528⟩,(R (R Z1363 u28 28) u59 59),Z2374,Z3578⟩,⟨(R u79 Z775 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2589 u122 122),Z3823⟩,⟨Z971,(R u101 Z1901 101),(R (R Z2880 u52 52) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u37 Z1960 37),Z3095⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,(R u32 Z1191 32),(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨(R u76 Z598 76),(R u85 Z1493 85),(R u127 Z2420 127),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R Z2646 u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),Z2011,Z3167⟩,⟨⟨Z379,(R Z4129 u120 120),Z379,Z379⟩,Z1235,(R u76 Z2262 76),Z3496⟩,⟨Z671,Z1520,Z2472,Z3752⟩,⟨Z920,Z1808,(R u101 (R u85 Z2746 85) 101),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R (R Z2062 u100 100) u120 120),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1310 u28 28) u58 58),Z2359,Z3525⟩,⟨(R u79 Z762 79),(R u127 Z1592 127),Z2547,Z3783⟩,⟨Z944,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2803 u120 120),Z3951⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4083,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1143 21),Z2126,Z3319⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1367 u59 59),Z2378,Z3613⟩,⟨Z792,(R u37 (R u1 Z1672 1) 37),Z2594,Z3827⟩,⟨Z981,(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u37 Z1972 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,(R u32 Z1197 32),Z2214,Z3412⟩,⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R u32 Z1503 32),(R u79 Z2426 79),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1759 u100 100),Z2688,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u36 Z2022 36),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u57 Z1248 57),Z2276,Z3506⟩,⟨Z705,Z1543,Z2478,Z3759⟩,⟨Z924,(R Z1812 u100 100),Z2766,Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u57 Z2070 57),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R (R Z1314 u28 28) u58 58),Z2366,Z3564⟩,⟨(R u79 Z767 79),(R u127 (R u79 Z1598 79) 127),(R (R Z2563 u52 52) u58 58),Z3791⟩,⟨Z956,(R u101 Z1889 101),(R Z2830 u63 63),Z3955⟩⟩,⟨⟨⟨Z179,Z4087,Z179,Z179⟩,(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R Z1390 u92 92) u123 123),Z2383,Z3617⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3831⟩,⟨Z988,(R u101 Z1933 101),(R u57 Z2925 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R u101 Z1988 101),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z334 79),(R Z4120 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1202 32),(R Z2221 u123 123),Z3424⟩,⟨Z618,(R u32 Z1511 32),Z2444,Z3712⟩,⟨Z897,(R u36 Z1770 36),(R (R Z2699 u100 100) u120 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4039,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u36 Z2028 36),(R Z3205 u122 122)⟩,⟨⟨Z404,(R Z4138 u60 60),Z404,Z404⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3512⟩,⟨(R Z718 u74 74),(R Z1547 u96 96),Z2486,Z3763⟩,⟨Z928,(R u36 Z1819 36),Z2771,Z3941⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u85 Z1112 85),(R u121 Z2093 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z479,(R Z4157 u60 60),Z479,Z479⟩,(R (R Z1339 u74 74) u122 122),Z2370,Z3570⟩,⟨(R u79 Z771 79),(R u32 Z1614 32),Z2580,Z3816⟩,⟨Z967,(R u101 Z1894 101),(R u127 Z2852 127),Z3959⟩⟩,⟨⟨⟨Z284,Z4091,Z284,Z284⟩,(R u85 Z1168 85),(R (R Z2166 u74 74) u122 122),Z3333⟩,⟨(R u76 Z548 76),(R u21 Z1449 21),(R u127 Z2411 127),Z3635⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1723 36),Z2627,Z3837⟩,⟨(R Z1010 u28 28),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1015 u28 28) u52 52),Z1957,(R u121 Z2943 121)⟩,⟨⟨Z289,(R Z4096 u120 120),Z289,Z289⟩,Z1182,Z2188,Z3351⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R u127 Z2416 127),Z3656⟩,⟨Z830,Z1729,(R Z2642 u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4025,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1232 u96 96) u120 120),(R u76 Z2256 76),Z3488⟩,⟨(R u79 Z656 79),(R u32 Z1516 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3721⟩,⟨Z904,Z1782,(R u101 (R u85 Z2736 85) 101),Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z2052,(R u127 Z3239 127)⟩,⟨⟨(R u65 Z446 65),(R Z4144 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2325,Z3521⟩,⟨(R u79 Z757 79),(R u32 Z1558 32),(R u121 Z2516 121),Z3778⟩,⟨Z936,(R (R u36 Z1841 36) u52 52),Z2797,Z3947⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4063,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1133 21),(R u121 Z2109 121),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z532,(R Z4165 u60 60),Z532,Z532⟩,(R (R Z1364 u28 28) u59 59),Z2375,Z3579⟩,⟨(R u79 Z776 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2591 u122 122),Z3824⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u52 52) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4009 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,(R u37 Z1961 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,(R u32 Z1193 32),(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨(R u76 Z600 76),Z1496,(R u79 Z2421 79),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,Z2675,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u36 Z2016 36),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z380,(R Z4130 u60 60),Z380,Z380⟩,(R u57 Z1239 57),(R u76 Z2265 76),Z3500⟩,⟨Z683,Z1532,Z2473,Z3753⟩,⟨Z921,Z1809,Z2753,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R (R Z2063 u100 100) u120 120),(R u127 Z3247 127)⟩,⟨⟨(R Z455 u74 74),Z4149,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1311 u28 28) u58 58),Z2361,Z3545⟩,⟨(R u79 Z763 79),(R u127 (R u79 Z1595 79) 127),Z2548,Z3784⟩,⟨Z945,(R u37 Z1873 37),Z2806,Z3952⟩⟩,⟨⟨⟨Z173,Z4084,Z173,Z173⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3321⟩,⟨(R u76 Z541 76),Z1381,Z2379,Z3614⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1677 1) 37),Z2613,Z3828⟩,⟨Z982,(R u37 Z1911 37),(R (R Z2885 u52 52) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u101 Z1985 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4117,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1199 32),(R Z2217 u123 123),Z3415⟩,⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R u32 Z1504 32),(R u127 (R u79 Z2427 79) 127),Z3707⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u100 100),(R (R Z2694 u100 100) u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u36 Z2023 36),Z3198⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R u57 Z1251 57),(R u37 Z2287 37),Z3508⟩,⟨Z711,Z1544,Z2483,Z3760⟩,⟨Z925,(R Z1813 u100 100),Z2767,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z476,(R Z4154 u120 120),Z476,Z476⟩,(R (R Z1336 u92 92) u122 122),Z2367,Z3566⟩,⟨(R u79 Z768 79),(R u127 (R u79 Z1599 79) 127),(R (R Z2565 u52 52) u58 58),Z3792⟩,⟨Z957,(R u101 Z1890 101),(R Z2832 u63 63),Z3956⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4088,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3327⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z1391 u92 92) u123 123),Z2387,Z3618⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3832⟩,⟨Z989,(R u101 Z1934 101),(R u57 Z2926 57),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1995 101),(R Z3129 u63 63)⟩,⟨⟨(R u79 Z335 79),(R Z4121 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1205,(R Z2222 u123 123),Z3427⟩,⟨(R u79 Z645 79),(R u32 Z1512 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3713⟩,⟨Z898,(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u36 Z2029 36),(R Z3206 u122 122)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R u121 Z1274 121),(R u101 Z2310 101),Z3514⟩,⟨(R Z719 u74 74),(R Z1548 u96 96),Z2487,Z3764⟩,⟨Z929,(R u36 Z1822 36),Z2776,Z3942⟩⟩,⟨⟨⟨Z147,Z4059,Z147,Z147⟩,Z1128,(R u121 Z2096 121),(R u127 Z3291 127)⟩,⟨⟨(R Z480 u12 12),Z4158,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2371,Z3572⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2583,Z3817⟩,⟨Z968,(R u101 Z1895 101),(R Z2855 u120 120),Z3981⟩⟩,⟨⟨⟨Z285,Z4092,Z285,Z285⟩,(R u85 Z1169 85),(R (R Z2167 u74 74) u122 122),Z3335⟩,⟨(R u79 Z550 79),(R u21 Z1456 21),(R u79 Z2412 79),Z3651⟩,⟨(R u76 Z814 76),(R u36 Z1724 36),Z2630,Z3841⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1938 101),(R u121 Z2939 121),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
