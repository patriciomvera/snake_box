import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2751973 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1108003719927611542) (lf 1106053) (lf 1106053)) (node (lf 14429659287) (lf 9076870068535266164902) (lf 14429659287) (lf 14429659287)) (node (lf 1450033) (lf 140754468946156) (lf 1450033) (lf 1450033)) (node (lf 1026937276964839556) (lf 139650057355316) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 1122313) (lf 123709890977949) (lf 1122313) (lf 1122313)) (node (lf 990879889489035404) (lf 130307497500845) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 101167217918100) (lf 9445881518900173848766) (lf 101167217918100) (lf 101167217918100)) (node (lf 127557309087880) (lf 138552827412566) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 7748434236364146507923) (lf 6510338135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368103) (lf 2056403) (lf 1368103) (lf 1368103)) (node (lf 16711622837) (lf 3260781) (lf 16711622837) (lf 16711622837)) (lf 16040730831)) (node (node (lf 117108257235077) (lf 827428) (lf 117108257235077) (lf 117108257235077)) (node (lf 8560118005452542083208) (lf 2039929) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11658900732827557789724) (lf 1277980) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 753749))) (node (node (node (lf 10000343173) (lf 14967070931) (lf 10000343173) (lf 10000343173)) (node (lf 1677901844) (lf 128108608659625) (lf 1677901844) (lf 1677901844)) (node (lf 97318457376912) (lf 2089087) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430036103) (lf 1867876) (lf 14430036103) (lf 14430036103))) (node (node (lf 92919001325701) (lf 123709890928845) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894308389) (lf 8523735143) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308711) (lf 141304358969569) (lf 12819308711) (lf 12819308711)) (node (lf 1794255) (lf 138553766936676) (lf 1794255) (lf 1794255))) (node (node (lf 46732801155093) (lf 123710025162959) (lf 46732801155093) (lf 46732801155093)) (node (lf 11342766215) (lf 1728691) (lf 11342766215) (lf 11342766215)) (node (lf 136901614280857) (lf 1179664) (lf 136901614280857) (lf 136901614280857)) (lf 6510223377)) (node (node (lf 117110136348821) (lf 1062977070777794724) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532077) (lf 136905708339384) (lf 1532077) (lf 1532077)) (node (lf 17114325179) (lf 125354795368476) (lf 17114325179) (lf 17114325179)) (lf 120960574963908))) (node (node (node (lf 11074183301) (lf 9224371956933029675162) (lf 11074183301) (lf 11074183301)) (node (lf 828750302635278484) (lf 15638241449) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148170899) (lf 141304358985919) (lf 12148170899) (lf 12148170899)) (node (lf 14027382981) (lf 2080894) (lf 14027382981) (lf 14027382981))) (node (node (lf 112710479093893) (lf 139103053717709) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229469349) (lf 131407076245678) (lf 125906229469349) (lf 125906229469349)) (node (lf 855785096216887446) (lf 141304291852512) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15906513101) (lf 139654889193596) (lf 15906513101) (lf 15906513101))) (node (node (lf 117108257235091) (lf 1144037465621479630) (lf 117108257235091) (lf 117108257235091)) (node (lf 1035923583082487942) (lf 16712130775) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16845889723) (lf 116558433779736) (lf 16845889723) (lf 16845889723)) (lf 14430150867)) (node (node (lf 7822230220957885309074) (lf 7382818854) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 892973) (lf 17114833147) (lf 892973) (lf 892973)) (node (lf 14295867589) (lf 116559507521576) (lf 14295867589) (lf 14295867589)) (lf 120960574849172))) (node (node (node (lf 10134560903) (lf 68725987057693) (lf 10134560903) (lf 10134560903)) (node (lf 120407060603027) (lf 8389501029) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 9445881521099734106334) (lf 1482805) (lf 1482805)) (node (lf 15637995657) (lf 139652204838996) (lf 15637995657) (lf 15637995657))) (node (node (lf 12013707411) (lf 9298167940976811278492) (lf 12013707411) (lf 12013707411)) (node (lf 810742502202318980) (lf 999474) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1107989974287171734) (lf 3227955) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15906611405)) (node (node (lf 86321931657349) (lf 15504023779) (lf 86321931657349) (lf 86321931657349)) (node (lf 26391030841352) (lf 2089207) (lf 26391030841352) (lf 26391030841352)) (node (lf 434205) (lf 138548666662936) (lf 434205) (lf 434205)) (lf 14430134419)) (node (node (lf 10268893331) (lf 131407143297191) (lf 10268893331) (lf 10268893331)) (node (lf 7449600047) (lf 17114816699) (lf 7449600047) (lf 7449600047)) (node (lf 14295801989) (lf 116560312827956) (lf 14295801989) (lf 14295801989)) (lf 6308945942)))) (node (node (node (node (lf 1204357) (lf 1108007568553853078) (lf 1204357) (lf 1204357)) (node (lf 14429642899) (lf 9076870067985174806694) (lf 14429642899) (lf 14429642899)) (node (lf 3288670225) (lf 140754468946140) (lf 3288670225) (lf 3288670225)) (node (lf 14430101703) (lf 1736788) (lf 14430101703) (lf 14430101703))) (node (node (lf 92919001325703) (lf 139103053766869) (lf 92919001325703) (lf 92919001325703)) (node (lf 88521223381137) (lf 139104127393965) (lf 88521223381137) (lf 88521223381137)) (node (lf 828761849185206420) (lf 9408965512754617893054) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 127557309071496) (lf 139652339056726) (lf 127557309071496) (lf 127557309071496))) (node (node (lf 1220629) (lf 8523620447) (lf 1220629) (lf 1220629)) (node (lf 161635054764071) (lf 2056371) (lf 161635054764071) (lf 161635054764071)) (node (lf 12416524441) (lf 3285391) (lf 12416524441) (lf 12416524441)) (lf 14966972615)) (node (node (lf 117110136316053) (lf 1062977070778040516) (lf 117110136316053) (lf 117110136316053)) (node (lf 385069) (lf 140754200477928) (lf 385069) (lf 385069)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (lf 6174711828))) (node (node (node (lf 11074084997) (lf 16846151899) (lf 11074084997) (lf 11074084997)) (node (lf 1677901832) (lf 16712016103) (lf 1677901832) (lf 1677901832)) (node (lf 97318323159184) (lf 69827176546398) (lf 97318323159184) (lf 97318323159184)) (node (lf 15503777927) (lf 1884262) (lf 15503777927) (lf 15503777927))) (node (node (lf 10268778629) (lf 139103322218709) (lf 10268778629) (lf 10268778629)) (node (lf 99517413531813) (lf 8523735087) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819308695) (lf 141304224751841) (lf 12819308695) (lf 12819308695)) (node (lf 14631420108) (lf 139653278580836) (lf 14631420108) (lf 14631420108))) (node (node (lf 46732801187861) (lf 140202833862871) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503532199) (lf 1126035161941164210) (lf 15503532199) (lf 15503532199)) (node (lf 136901614182553) (lf 85772107743256) (lf 136901614182553) (lf 136901614182553)) (lf 15101206735)) (node (node (lf 117110136283269) (lf 901223) (lf 117110136283269) (lf 117110136283269)) (node (lf 1532079) (lf 140754200363192) (lf 1532079) (lf 1532079)) (node (lf 17114325167) (lf 138548935098396) (lf 17114325167) (lf 17114325167)) (lf 120960574963860))) (node (node (node (lf 13221666949) (lf 1810525) (lf 13221666949) (lf 13221666949)) (node (lf 828746454143238280) (lf 16712016041) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1532083) (lf 141304358887647) (lf 1532083) (lf 1532083)) (node (lf 15637995717) (lf 126458065109076) (lf 15637995717) (lf 15637995717))) (node (node (lf 918828891648401540) (lf 121510330736797) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125905424130181) (lf 139654017433774) (lf 125905424130181) (lf 125905424130181)) (node (lf 1107989974287270054) (lf 3162407) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 14832738501)) (node (node (lf 99516339626131) (lf 1843297) (lf 99516339626131) (lf 99516339626131)) (node (lf 1384489) (lf 2040055) (lf 1384489) (lf 1384489)) (node (lf 12550824091) (lf 117657945423896) (lf 12550824091) (lf 12550824091)) (lf 14698586323)) (node (node (lf 7822230220957885309060) (lf 131407277777095) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906250925) (lf 16980599003) (lf 15906250925) (lf 15906250925)) (node (lf 15369609413) (lf 117659019165736) (lf 15369609413) (lf 15369609413)) (lf 1761367))) (node (node (node (lf 11208417415) (lf 68725718556701) (lf 11208417415) (lf 11208417415)) (node (lf 6241361941) (lf 1639378441399468076) (lf 6241361941) (lf 6241361941)) (node (lf 3557072917) (lf 9445881521099734106302) (lf 3557072917) (lf 3557072917)) (node (lf 127557309087940) (lf 123159664394326) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 14161191059) (lf 9298154428528259072156) (lf 14161191059) (lf 14161191059)) (node (lf 1026919682631073957) (lf 2056439) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1107989973884518550) (lf 3277117) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 14832738445)) (node (node (lf 99516339658901) (lf 15436906723) (lf 99516339658901) (lf 99516339658901)) (node (lf 26391030824968) (lf 16577781975) (lf 26391030824968) (lf 26391030824968)) (node (lf 1024053) (lf 139648178307096) (lf 1024053) (lf 1024053)) (lf 14698569875)) (node (node (lf 118207768879251) (lf 9076870068535266394310) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 1144052860663316666) (lf 12819226791) (lf 12819226791)) (node (lf 15369543813) (lf 117659824472116) (lf 15369543813) (lf 15369543813)) (lf 1108007568553951430)))) (node (node (node (node (lf 1204359) (lf 14967087323) (lf 1204359) (lf 1204359)) (node (lf 14429642887) (lf 136904835916005) (lf 14429642887) (lf 14429642887)) (node (lf 401449) (lf 139105000063196) (lf 401449) (lf 401449)) (node (lf 15503843527) (lf 1753174) (lf 15503843527) (lf 15503843527))) (node (node (lf 10268778631) (lf 121510733455517) (lf 10268778631) (lf 10268778631)) (node (lf 123705863938201) (lf 138554371571884) (lf 123705863938201) (lf 123705863938201)) (node (lf 99517749035156) (lf 141304359002361) (lf 99517749035156) (lf 99517749035156)) (node (lf 1695949) (lf 138553498501216) (lf 1695949) (lf 1695949))) (node (node (lf 29139004497941) (lf 8523604055) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745435815) (lf 1859795) (lf 11745435815) (lf 11745435815)) (node (lf 16711622825) (lf 3252619) (lf 16711622825) (lf 16711622825)) (lf 16040714439)) (node (node (lf 99516339626117) (lf 1062977070778040484) (lf 99516339626117) (lf 99516339626117)) (node (lf 163831125229612) (lf 1153058410315186360) (lf 163831125229612) (lf 163831125229612)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (lf 696340))) (node (node (node (lf 13221568645) (lf 14967070875) (lf 13221568645) (lf 13221568645)) (node (lf 101715094446217) (lf 136904835915945) (lf 101715094446217) (lf 101715094446217)) (node (lf 168229171789875) (lf 69827176415294) (lf 168229171789875) (lf 168229171789875)) (node (lf 127007486173319) (lf 2031736) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 10268844169) (lf 123709890928797) (lf 10268844169) (lf 10268844169)) (node (lf 125905692598437) (lf 140203773452495) (lf 125905692598437) (lf 125905692598437)) (node (lf 12416508055) (lf 141304291885304) (lf 12416508055) (lf 12416508055)) (node (lf 14027432133) (lf 138553901154406) (lf 14027432133) (lf 14027432133))) (node (node (lf 86321931657363) (lf 140202699612375) (lf 86321931657363) (lf 86321931657363)) (node (lf 15503581351) (lf 17114800375) (lf 15503581351) (lf 15503581351)) (node (lf 516155) (lf 92369177608216) (lf 516155) (lf 516155)) (lf 15101206733)) (node (node (lf 6641530511650192507012) (lf 7382818854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12483674284) (lf 2056315) (lf 12483674284) (lf 12483674284)) (node (lf 139650796044462) (lf 139648446742556) (lf 139650796044462) (lf 139650796044462)) (lf 117112082825364))) (node (node (node (lf 13221798021) (lf 68725987057749) (lf 13221798021) (lf 13221798021)) (node (lf 828750302635278472) (lf 1117020816129425576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466515) (lf 141304358756543) (lf 1466515) (lf 1466515)) (node (lf 13356277897) (lf 136353669906516) (lf 13356277897) (lf 13356277897))) (node (node (lf 10134659219) (lf 139103053717661) (lf 10134659219) (lf 10134659219)) (node (lf 125906229502117) (lf 7382859824) (lf 125906229502117) (lf 125906229502117)) (node (lf 1107989974287270038) (lf 3244331) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 15906480325)) (node (node (lf 117108525670547) (lf 6510329948) (lf 117108525670547) (lf 117108525670547)) (node (lf 216195324652584968) (lf 17114783975) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 16845856923) (lf 125354526933016) (lf 16845856923) (lf 16845856923)) (lf 14295916691)) (node (node (lf 1237015) (lf 128108608413863) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 16980598971) (lf 15906218149) (lf 15906218149)) (node (lf 13758931077) (lf 138549740404776) (lf 13758931077) (lf 13758931077)) (lf 770135))) (node (node (node (lf 13355901063) (lf 1567320846489067548) (lf 13355901063) (lf 13355901063)) (node (lf 88521223348365) (lf 139104127590605) (lf 88521223348365) (lf 88521223348365)) (node (lf 101716973625493) (lf 9445881521099733975230) (lf 101716973625493) (lf 101716973625493)) (node (lf 114362498449544) (lf 126458199326806) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 14161207443) (lf 1826911) (lf 14161207443) (lf 14161207443)) (node (lf 1026915284316102788) (lf 2023635) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12416622761) (lf 3178845) (lf 12416622761) (lf 12416622761)) (lf 8707854109071898083468)) (node (node (lf 117108525703317) (lf 884837) (lf 117108525703317) (lf 117108525703317)) (node (lf 6789194545579406164104) (lf 2023655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1024045) (lf 92369446043676) (lf 1024045) (lf 1024045)) (lf 981902380739747986)) (node (node (lf 10268893319) (lf 9076870068535266394278) (lf 10268893319) (lf 10268893319)) (node (lf 16040452263) (lf 2072701) (lf 16040452263) (lf 16040452263)) (node (lf 125907840311429) (lf 123157382692916) (lf 125907840311429) (lf 125907840311429)) (lf 999917328870719638)))) (node (node (node (node (lf 9798992004) (lf 16846135515) (lf 9798992004) (lf 9798992004)) (node (lf 1253401) (lf 15638257893) (lf 1253401) (lf 1253401)) (node (lf 401425) (lf 140754468831452) (lf 401425) (lf 401425)) (node (lf 15503909063) (lf 1835104) (lf 15503909063) (lf 15503909063))) (node (node (lf 9731907717) (lf 139103053766813) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 1957999) (lf 1351717) (lf 1351717)) (node (lf 101167217803412) (lf 141304359002337) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794253) (lf 139653010145376) (lf 1794253) (lf 1794253))) (node (node (lf 46731190542357) (lf 123710025195735) (lf 46731190542357) (lf 46731190542357)) (node (lf 127005338443943) (lf 1859763) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711622809) (lf 3187075) (lf 16711622809) (lf 16711622809)) (lf 16040845519)) (node (node (lf 117108525670533) (lf 1044961022799544484) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433773) (lf 140754200477880) (lf 1433773) (lf 1433773)) (node (lf 1040447) (lf 123155772080156) (lf 1040447) (lf 1040447)) (lf 117112149942421))) (node (node (node (lf 13221601413) (lf 14698569883) (lf 13221601413) (lf 13221601413)) (node (lf 720660063086346376) (lf 16712016101) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482931) (lf 69826371108926) (lf 1482931) (lf 1482931)) (node (lf 127008023044231) (lf 2064508) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11342651529) (lf 123709890863261) (lf 11342651529) (lf 11342651529)) (node (lf 99517145063557) (lf 140203773452463) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819161239) (lf 141304291885280) (lf 12819161239) (lf 12819161239)) (node (lf 14832771277) (lf 139653412798566) (lf 14832771277) (lf 14832771277))) (node (node (lf 99516071190675) (lf 140202699579599) (lf 99516071190675) (lf 99516071190675)) (node (lf 15503515783) (lf 16712130791) (lf 15503515783) (lf 15503515783)) (node (lf 4228341811) (lf 1245208) (lf 4228341811) (lf 4228341811)) (lf 14027432081)) (node (node (lf 7822122132367603810436) (lf 843814) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 368677) (lf 8523849851) (lf 368677) (lf 368677)) (node (lf 507952) (lf 1376296) (lf 507952) (lf 507952)) (lf 990909030104334484))) (node (node (node (lf 7231862348606289805445) (lf 53332555767837) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 140204578824383) (lf 12550824083) (lf 12550824083)) (node (lf 15638077639) (lf 138552693194836) (lf 15638077639) (lf 15638077639))) (node (node (lf 10403094675) (lf 139103053652125) (lf 10403094675) (lf 10403094675)) (node (lf 125906229436549) (lf 7248412720) (lf 125906229436549) (lf 125906229436549)) (node (lf 1107986675349635222) (lf 3260715) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 13758931085)) (node (node (lf 117110136283283) (lf 1153045214564942032) (lf 117110136283283) (lf 117110136283283)) (node (lf 26391030841380) (lf 17114783959) (lf 26391030841380) (lf 26391030841380)) (node (lf 1126004372998078618) (lf 136349643374616) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14698602707)) (node (node (lf 5838675991) (lf 127008828350631) (lf 5838675991) (lf 5838675991)) (node (lf 1062946280693858444) (lf 17114816731) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15369674949) (lf 1474612) (lf 15369674949) (lf 15369674949)) (lf 712726))) (node (node (node (lf 13356032135) (lf 123709890978005) (lf 13356032135) (lf 13356032135)) (node (lf 121506840682645) (lf 139104127590573) (lf 121506840682645) (lf 121506840682645)) (node (lf 101167217918116) (lf 9445881521099197104318) (lf 101167217918116) (lf 101167217918116)) (node (lf 127556637982856) (lf 136353804124246) (lf 127556637982856) (lf 127556637982856))) (node (node (lf 14161240211) (lf 69825498701911) (lf 14161240211) (lf 14161240211)) (node (lf 1026919682362613892) (lf 2023603) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12416622745) (lf 3277149) (lf 12416622745) (lf 12416622745)) (lf 14027448519)) (node (node (lf 99516071190661) (lf 7248584740) (lf 99516071190661) (lf 99516071190661)) (node (lf 8560118009301034123428) (lf 2023639) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1024029) (lf 98966515908636) (lf 1024029) (lf 1024029)) (lf 1744981)) (node (node (lf 118207768879239) (lf 9076843046387410583718) (lf 118207768879239) (lf 118207768879239)) (node (lf 16040583343) (lf 68727664902236) (lf 16040583343) (lf 16040583343)) (node (lf 125908377182341) (lf 138550545711156) (lf 125908377182341) (lf 125908377182341)) (lf 1108007568553951382)))))
set_option maxRecDepth 65536 in
private def p2751973 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c609882bf0271 0xca09cc10f0269 0x9040fc4033836e 0xb5c12781fa836f) (w 0xaf41608318857f 0xed602a80068767 0x80a1dbc2d703fd 0x60c0fec1fd057a)) (q (w 0x5e40f642038492 0x1dc0db43b980d6 0xd061a18340836f 0xc9c1ddc2f10605) (w 0xefe19282e2877b 0x8021e0c2cf0516 0x5c40f443c3830e 0xc061788300878b))) (q (q (w 0xd8a1e3c18903f9 0x7c21afc35f00c6 0xb4c17443c982e2 0xb4c17343cb8526) (w 0x15c0888120879b 0xf4614982e8879f 0x7aa1e9c189000d 0xb6409a43d583a2)) (q (w 0xf660b1816e87af 0xd7c02d805d06f1 0xf6e11a81ea86bf 0xf7611282330355) (w 0x6b60cf81ad0341 0x7c21efc1890401 0xf860b8823300aa 0x3b2140c2dd0501)))) (q (q (q (w 0x91c1e3416982d2 0xaf41648136878f 0xf9611381aa87c7 0x8421f3c2cd05cd) (w 0x4da04cc1db0132 0x43c09043e985be 0x1f403c800687d7 0xfb610382ca80f3)) (q (w 0x23a119c2330791 0x5dc13343c9805a 0xfc60a082e887df 0xc621f9c16702dd) (w 0x3d415243f585e2 0x4d21fbc26304ce 0xc4608a82cb0622 0x98a11fc23f03e9))) (q (q (w 0x8dc1f243f9853a 0xf960548260846f 0x1a1fdc1110081 0x44c16543fd80a6) (w 0x100612081f487ff 0x3b2201c18706a6 0x12c0f144058226 0xa8c0764407842e)) (q (w 0xc0c17982f50356 0xb8a151c237060e 0x102e13a8409859e 0x97217cc2f901d9) (w 0x90c12a42998532 0x3342028134881b 0x1046087811e881f 0x103c08981510595))))) (q (q (q (q (w 0x3b2209c0cd01da 0xcd407240c7818e 0x10560a08410866b 0x99220bc1410271) (w 0x85c0f14419853e 0x48400883fc8837 0x10760878141082a 0x100a20fc0770111)) (q (w 0x10860c383a1036e 0xc42211c21704a9 0x44003803b006a 0x43c0a084150242) (w 0x10740af83648623 0x6dc0ad837b003e 0x107620181870842 0xdcc210c10507e5))) (q (q (w 0xc940db83a30196 0xdec11f8380836f 0x1096021808886f7 0x100c0c381b70839) (w 0x100e178831a836f 0x109e151815906c9 0x8fc151815906d9 0x4a4201837b084e)) (q (w 0xb9413c80cd0282 0xb3c20e81b7030a 0xd8a0dbc18704ea 0x5fc133427982b2) (w 0xa8e0ad839682ff 0x6dc172c14705d1 0xc320dbc2cf04ea 0x7440ff430d82ce)))) (q (q (q (w 0x5540a982ca86f7 0x55603a81f682a7 0xec2201c15b0749 0x6dc1d3832b02b6) (w 0xfc41c0441d8816 0x9d61678275083a 0x9d419483250805 0xdf21c0c1b70816)) (q (w 0x7c16783810622 0x102c13a832904ee 0x91418641b7836e 0x39c074816c84eb) (w 0x75c12381fa84ef 0xc460ec8200861b 0x1a1bec2df0106 0xa3c17443818106))) (q (q (w 0x7400f813687e3 0x10760e282b28817 0xba2213c25904f9 0x3ec06844298516) (w 0xb241f181350857 0x4d4205842a885b 0x10ae0408201026e 0xc2a136c2a904d9)) (q (w 0x24048430b85de 0x18c0f6442f812a 0x10ce12581fc8863 0x5a221ac0cf026d) (w 0x3f4099416982d6 0x4e407d8136886f 0xbd40768439821e 0xb7409c443b8576)))))) (q (q (q (q (q (w 0xede12583b6887b 0x4ca13ac2ef04e9 0xaec190401b8036 0x3c01942ef863e) (w 0xce1698416801f 0xf2a18fc2cf0851 0xb742074321828a 0xaf615e842c8797)) (q (w 0x392207c2dd0825 0xce408640e5866e 0xcce1a38332821b 0x392086c3450219) (w 0xf2c09840e58686 0xce616f842a866f 0xd0e0ac815b06d5 0x32c1a2c2dd04fd))) (q (q (w 0xf2e0b483d6868f 0x1a209c04b03c9 0x41c0b7441780c2 0x46008811e820f) (w 0xc7208fc2d105cd 0xb04100442985e2 0x10b616b84288857 0x43c02180a70249)) (q (w 0xe0c1c481e504c2 0x584072833a887f 0x1c03a83de81cb 0x10c02b806b0112) (w 0x29c16f810f024a 0x10fc0e8838904c2 0x6e41814161870a 0xf7e0c182be8677)))) (q (q (q (w 0x9aa21fc2310789 0xa641c744418552 0xb5c19142998712 0xe0604283808887) (w 0x111616d818703f5 0x4360a7810d0669 0xf0a00ac015000d 0x1ac003414f83a2)) (q (w 0x7b40d98238866b 0x6240428200888f 0x744222444985be 0xc061928300888b) (w 0x95206cc0c101b1 0x8540f042198432 0x11360c181aa8897 0x68a227c1d10771))) (q (q (w 0x7f2228c1cf02ea 0x6040cf4453830e 0x15c19a41ad835a 0x9e0138450866b) (w 0x360d0800d0335 0x7b20c0c1810335 0x44090419b80ae 0x6c40d783048023)) (q (w 0x114607f82b08343 0xc021fac42d07ea 0x640ce43018676 0x10b610382fa8677) (w 0x11560c4808503f9 0xe8a22bc0690241 0x7841c144598842 0x1176053812288b7))))) (q (q (q (q (w 0x9f222fc24d03f5 0xb34184827b036e 0xc2619582e6836f 0x1a1f3c32907cd) (w 0x61c1be4461804a 0x10d616e843488c7 0x119604083e30401 0xac60e282730561)) (q (w 0x119e142825904c5 0x80221bc0ff086d 0x6c019446983a2 0x7a200dc10f05a6) (w 0x1941fe403383a2 0xff602481e480cb 0x7aa235c2590595 0x222236c1e90026))) (q (q (w 0x114044446f808e 0x11ce0f2838288e3 0x19e033817903e1 0x9ea12ec25d0711) (w 0x11d616a82ad030a 0x79223bc1070691 0xb6c10044798086 0x3d607a80b888f7)) (q (w 0xf0a23ec02f0125 0x5dc0f643c385b6 0x1206137838a88ff 0x602241c187033d) (w 0x6840d5400d801a 0x6060d1819f037e 0x8020a5c14b07a1 0x7fa0d0c1ff0386)))) (q (q (q (w 0x52409043d185a2 0x102614584088293 0x6ce0f581b303d9 0x9aa223c44703d5) (w 0xb341714485854e 0x740ff44878652 0xf941b7448983f6 0x123615483908917)) (q (w 0xb3418c84510639 0x123e0e8843e88a3 0x12460e8805d07b5 0xe3a249c479011d) (w 0xb0424444958896 0x5cc0ce44898576 0x8b422d4497839a 0x5dc0f844998426))) (q (q (w 0x80c1e381aa8937 0x9403f8189092e 0x125e0ea847e878f 0x6aa24ec25904cd) (w 0xf0a24fc2470492 0xa400344a183b2 0x5dc01940238046 0xdf4230819e8053)) (q (w 0x106c1c14033889a 0x134028841b86c2 0xe1c08a80410086 0x1124106849f000e) (w 0xb7c01981d703fe 0xf2c12840338102 0x69c0d28339015a 0x13604082df03fe))))))) (q (q (q (q (q (q (w 0x41c06881630275 0x4fc0a180b901ce 0x1c08a81d9009a 0x6240c3834904d2) (w 0x67c0e781cd0362 0xcc16f80810346 0x58c06c813a8067 0xe42026c10302de)) (q (w 0x45402640d987e6 0x941b78349000e 0xcc010802f005a 0x7fa019c2df0102) (w 0x6ac24f804d83ae 0x1232083c2df039a 0x11da0d8c26b049a 0x6c40ff4027804e))) (q (q (w 0xe3a0d8c2df03ae 0x4ec0ad82c30302 0x6c40d5802702c6 0x4fc1bb826f0182) (w 0x6fc0c3838b05be 0x20401581a3033e 0x164030841a804f 0xe1c01380930086)) (q (w 0x68c0cf81bf020e 0x9e04080330056 0xd22019c06308e5 0x8641c741078146) (w 0x8f41148231070e 0x1740ff81e906c2 0x20416f81d103da 0x99c07a82628303)))) (q (q (q (w 0x46c0f240f5858a 0x40c24b838301b6 0xac0128349000e 0xdbc010808d005a) (w 0x23609f83770286 0x2940d1c241070d 0x1d404783610363 0x7dc0fa80430096)) (q (w 0x5641b041cf83ca 0x8660f6805d041b 0xddc04681cf0706 0xb0e0138385027e) (w 0x68c115822d0685 0x3d403081f103ea 0x2340e783830586 0xe1409f814306ee))) (q (q (w 0x10041c24061804e 0x3d61c38027011b 0xd840d1c4990779 0x73e0ad8159071e) (w 0x3d40e782450721 0x9e013838503ea 0xd22019c0430065 0xcc09040f58206)) (q (w 0x9c1bb81cf821e 0x32c070402780c2 0x146028849680c3 0x6aa115c0250129) (w 0x8040ff82050386 0xb7c0e8818103d2 0x66423241818102 0x9bc02180c10126))))) (q (q (q (q (w 0xe2c04082df03ca 0x112420b41c3850e 0xe0c0e8805103da 0x862028c0270386) (w 0x70e13780c107c6 0x10c404980250579 0xe2c0e1837700c6 0xa44028838502aa)) (q (w 0x11da0e1c027050e 0x24c098802d02c6 0x9bc02180750182 0x70c1c181e503ee) (w 0xe1401382870716 0x7dc1c2405180a2 0x1a0e1c0750102 0x6641e381ed86fa))) (q (q (w 0xd8405284930056 0xaf609f83770826 0x7241828297056d 0x7b20e4c0a30692) (w 0x124c0158199004a 0xaa41c882f10392 0xa1c1c5810504d6 0x104c1b0845b0426)) (q (w 0x56c1c782bd070e 0xddc0a1836f03be 0x6041c141ed827e 0x606028802703da) (w 0xb6416483d90275 0x30415483910432 0xe2c082826f04d6 0x50c1b78027050e)))) (q (q (q (w 0x9e028813f06ee 0x84082811b01b5 0x7d402181b1011e 0xe0c209836103ca) (w 0xdbc0c08385004e 0x14409f83770286 0x5a419b40278386 0x23e1ec813080a3)) (q (w 0x120206dc32505cd 0x6c606081818196 0x4fc0a1848b06ed 0x7a4109825483db) (w 0xb7c0e881ff047a 0x86620083850102 0xddc135c02f0915 0x794021809307d6))) (q (q (w 0xade1c181ed0102 0x10c15ec3eb06ed 0xb0e1c181e507ca 0x304161818106dd) (w 0x374080808e8303 0x4540118261014e 0xb0c0c0836f026e 0x7b404082df0432)) (q (w 0x9c1c48401070a 0x9c1358388811f 0x294209836081bb 0xe1c052820c8203) (w 0x37404a408f811e 0xf941b78143011e 0x204047c0270712 0xe140aa808e81bb)))))) (q (q (q (q (q (w 0x1174130408f81ba 0x43c01383890066 0x9e0478377027e 0xce08780630241) (w 0xa62047c177004d 0x23e04780dd85fa 0x7d20aac2df06f5 0xd842488385048a)) (q (w 0x4fc019418182b2 0x7d61de83908067 0xdbc0a181b10261 0x9c0bb838907ca) (w 0xa5c14f825c8363 0xbc40d88169060a 0x8320d8c08f071e 0x23c1c781b1046a))) (q (q (w 0x6c40c083908363 0xdda047c08f071e 0x1e2019c08f0066 0xce013803302f2) (w 0x23e169828f05c9 0x4c408980ff01d9 0x60606580ad026e 0x9c0ca84790125)) (q (w 0x3520d8c0330706 0x24c010802d01ea 0x9fc06081e50086 0xb7401983830362) (w 0xb612c80a700f2 0x78404dc09b06c1 0x7940218091014a 0x29e03c80330706)))) (q (q (q (w 0xe440ec823f0709 0x96420c8051081e 0x9fc0678007092a 0x96401983830362) (w 0x29c1c3802d00f2 0x8c070402d85ba 0x9f409b8181022a 0x1e4016836f0196)) (q (w 0x9c0bd825905ba 0xb6052809a8047 0x5bc1b08103020d 0x58c0168387042e) (w 0x10c06080910262 0x70c0f281e104de 0xdba016c0330706 0x10c0e1802d08fa))) (q (q (w 0xe2c019838303ca 0xbc04a40238046 0x246080809080a3 0xe2a04ac2910045) (w 0x2541b7802d050e 0xcc15b40238046 0x8e04680230712 0xe1c01980910705)) (q (w 0x73c1bb81c30046 0x8e019838308f2 0x46c06b402d83da 0x7940a1836f0186) (w 0xe0c011813f06ee 0xad2046c3330066 0x23407182ab0536 0xdbc082802d0882))))) (q (q (q (q (w 0xd040fa80230286 0xe3c10e833d067e 0x79402581e10426 0x8c09f8377070e) (w 0xddc0ad80330706 0x3a025c023027e 0x10c14f80a10792 0x1e408281c903ca)) (q (w 0x101c1b0802702f6 0x4fc1bb81e10426 0xe3c178814306de 0x12c01983830896) (w 0xc1401683890046 0x84c225838f05e2 0xcc1c1804b03c2 0x50c1b7810501b2))) (q (q (w 0x1a011c023001f 0x4ca013c04f00be 0xb6c0a7402d85ba 0x1e616e83fe8097) (w 0x6aa046c259068d 0x117a048c1cb039a 0x23204ac2d703ae 0x8a41e2408d8512)) (q (w 0x28608781488137 0x1042052c3d907ad 0x33421340a7827a 0x35605a84188187) (w 0xb9a06bc1d108fd 0xba206cc2d3028e 0xb4c0a540e1828a 0x3d616982e481c7)))) (q (q (q (w 0x1282061c2dd0185 0x8c1a7407b80f6 0x6e0a0801a8203 0x402081c1d107a1) (w 0xb3406d410787fa 0x46e167846a81b7 0xfd20a1c2f10601 0x39c085414985ae)) (q (w 0xc03941098212 0xc940a1400380e2 0x67c00981ac80e3 0x42e01a831080e7) (w 0xf320a1c25b0595 0xb64165414b8282 0xcd40f5414f85e2 0x90c12083a28303))) (q (q (w 0xb6c0c3830c833f 0x32c144827c835b 0x4b414041b184b2 0xa2c18f804b030e) (w 0xb7c04181fe8387 0x6bc0ce41c983b2 0x6cc23680090397 0x4fc21c400982e2)) (q (w 0x5560408154839f 0x4c409a80c50809 0x6c20ebc14505a6 0xb441f841e185ba) (w 0x4c01b800683cb 0x7b60e8846c806f 0x97a0fac3e303fd 0x78a077c0ef01e2)))))))) (q (q (q (q (q (q (q (w 0x65413441e38092 0xc9c214420d8332 0x1de03b81f68433 0x4ea10ec0cf04fd) (w 0xbcc0d5423f85b2 0x1de03b81008483 0x29a121c2890939 0x1941a540a78162)) (q (w 0x9160ac835c8163 0x6c212ec15701d9 0x6c616e808d083a 0x98613f841d04f9) (w 0x85610d821506cd 0x86e0e681750339 0xd4000807d00dd 0x1be19283ba8003))) (q (q (w 0x99c13281b50549 0x9a6205800680fb 0x222030c28900c1 0x71c214426b8092) (w 0x6aa0e3c2f10636 0xa3c1714205840a 0x5ec05b826684df 0xa3e157827c8503)) (q (w 0x2ce0bd80b30485 0xb5407680c7051d 0x90e0b983f8818f 0xc12147c02b08c1) (w 0xda2148c2f3044e 0x814181429987ca 0xabc061420580e2 0xfc10781dc8537)))) (q (q (q (w 0x44c03c8157007f 0x7d616f81f482af 0x1022107c141063d 0x50406d429f8656) (w 0xade0a083ea8557 0x96414282ad036d 0xb0e16683be836f 0xb41638113018d)) (q (w 0x6c2063c0cb02d2 0x10841cc411381fe 0x1540ea83da8363 0x96414383ee80ab) (w 0xb7414680e0858f 0x88c11881aa81c3 0x44e08981e08463 0x95a0f0c03500d9))) (q (q (w 0x3bc07241cd839a 0xa36095831c81df 0xb5616f824b05d6 0x11140e183130811) (w 0x58c11e830e8387 0x9ea098c13103ea 0x7c09d41f58516 0x9240c181fa803f)) (q (w 0x7ec16282828493 0xaec215428385b6 0x80410482508577 0x92c10c420983fa) (w 0xbc4198421985ae 0xe5a128c307060a 0x9b41cc832502be 0x4dc06080cf0726))))) (q (q (q (q (w 0xd7c02d80270002 0x51c169814b0142 0x99a000c10f0232 0x36c1514027850a) (w 0x6c40008379028e 0x6aa000c0e306e2 0x92202dc24f049a 0xb440fd40a185be)) (q (w 0x9ec07e82b281c7 0x92c07141b184fe 0x9ee0a383e684db 0x3614581850019) (w 0x26c10f80a10355 0x7540cd409b83a2 0x616123804c8143 0x7aa013c259004d))) (q (q (w 0x15c0f5419b844a 0x704006421f83aa 0x360fa81b1034a 0xb0417182b103f5) (w 0x1020fac2cd063a 0x82c1654041822e 0xd401c81ff022f 0x6fc1d982be8073)) (q (w 0x2cc00341bf8382 0x5d401881bc8167 0x5d60c7847a8063 0xb7c08a8083026d) (w 0x706109840c837b 0xde0f480370421 0x12a108c0ff0565 0x872025c1790702)))) (q (q (q (w 0xa920c5c2dd0316 0x98c05a81ef0372 0x5dc16381d500ae 0x9640c58281000e) (w 0x6e60ed83ec82ef 0x43c05a84790249 0x5de1438177072e 0x4a40b4821104f9)) (q (w 0x43c16e81570242 0x48409683fa83df 0x3fc09d412d821e 0x30e16e80cd0186) (w 0x9641a281c503dd 0x7640ea82c101d2 0x4a409040ff8076 0x9640ab4129821e))) (q (q (w 0x55e0ec81d50582 0x55c09480ff04f9 0x3fe12c82dd0076 0x3fc16582f904c1) (w 0x3ac16e8259021e 0x47403e40eb81d2 0x3ac0968035087a 0xb2c0a982f502a2)) (q (w 0x96416e80e901fe 0x11d417d407d821e 0x57c1b140e98352 0x64412b82ff042a) (w 0x82c17b832d0362 0xbb407481ab040e 0x15c01d81770596 0xa5c092841500a6)))))) (q (q (q (q (q (w 0x3541338265036a 0xb7406680ed016a 0x14e03e810f04b2 0x4ec16583170421) (w 0x71408780350076 0x964029827d068a 0x2d4092403585ba 0x3ae121824081d3)) (q (w 0x67c18581f90745 0xe9c13a839a81ff 0x7dc1d040ff81fe 0xfdc0c8825701fe) (w 0xbec21681a70416 0xf416580eb065a 0x30c0a080750106 0x3a4076829b086e))) (q (q (w 0x9f40e282a7006a 0xb7403e8053068a 0xaca01ac10f04b2 0x9f400e818d0186) (w 0x43c16e80cf068a 0xa0401a800704b2 0xa04003405384b2 0xb7413e80cf00fb)) (q (w 0x972075c03504b2 0xbc41578169007e 0x96406a8053029e 0x5201fc0eb021e) (w 0xa941fb82650316 0xbe416581dd034e 0xd4087825905ba 0x62c0034015807e)))) (q (q (q (w 0x2d407482670026 0x4e01a810f04b2 0x964067841d0689 0x5401a800701d6) (w 0x5f415240158026 0x5405b826704ca 0x4e009803f04b2 0x30c1a2801d00f9)) (q (w 0x43c12c8013019a 0x5fc0034013806a 0x33c00ac007016e 0x4c01a825904fa) (w 0x79c133403f85ba 0x5a416580b501d2 0x30c09d841d062e 0x540678345003a))) (q (q (w 0x4c01a810f04b2 0x872009c03f05ba 0x1f200ac2dd031e 0x9640098015006a) (w 0x5604284348027 0x4a01ac07706e5 0x12141914013850e 0x8a40e6403f85da)) (q (w 0x1f612781be80a7 0xdfa006c2cf0019 0x2ca024c3590092 0x5ec13340b3822a) (w 0x65c16a40b5850e 0x6ac026830d05ee 0x92c12b807d05a2 0xb04146404d8652))))) (q (q (q (q (w 0x7f413683e700fb 0x2de125832905a2 0x694243827308a1 0xca412582d10632) (w 0x9ec1ac40c3816e 0x5c07380ba819b 0xc00382ef03ea 0x6ec0a581c90256)) (q (w 0x64c0cc8257045e 0xb4413780530122 0x69c06680870652 0xa4c16083b707ce) (w 0x92c0618489090e 0x1f41244003816e 0xb441f3824b0406 0x5e11081ab0652))) (q (q (w 0xb4408181850475 0xbdc22680e280a7 0xf9c095831d0582 0x14c125832905a2) (w 0xc026824b002e 0x5e19083748007 0x41419483f30761 0xd62026c01701b2)) (q (w 0x14e1d0804d083e 0xc1d88421002d 0xf941d4400380a6 0xe5c1b5822d0936) (w 0xadc1bf8049008a 0xc021804d06b2 0x13c1344003802e 0x8aa00bc10f00be)))) (q (q (q (w 0x43c1f4404580fe 0x13619784088093 0x37c03080f30419 0x23414480c7015a) (w 0xbe403c40538196 0x14c089406181da 0x1a016c0cb005a 0x2641e9405382ea)) (q (w 0xce203cc2f7049a 0x1c08a807b03b2 0x2040228051085e 0xdf40c2844c808b) (w 0xd42028c2df0106 0x76c08d40018002 0xf40eb407d85ee 0xa840b480610172))) (q (q (w 0x6ac0b98467004e 0x9640db829b00fa 0x4e08a8013050a 0x2d400584830709) (w 0x964142807702f6 0x1dc22c80348017 0x2c003801308c6 0x2e12c82850316)) (q (w 0x2ca009c0030749 0x2c0a2802d0316 0xdda005c259050a 0xa013c15b041e) (w 0x14a001c027053e 0x8d402a846d0702 0xb603b8384804f 0x3614581870019))))))) (q (q (q (q (q (q (w 0xa2c16183f306b5 0xd340ad810506b2 0x5041bb814701c2 0x5041f28376806b) (w 0x93c1568318807b 0x1c418182270356 0x14e167832505e2 0xf402983f30755)) (q (w 0xf6016800b020a 0x1561e1807504d5 0x14c0064061858a 0x2c01e837100c2) (w 0xb40a0837701c2 0xb14006403d806a 0xdb2029c37100aa 0x1d40b7846f02ce))) (q (q (w 0x41400682c50786 0xf41e0805304f2 0x5041bb80e10016 0xdda006c035005a) (w 0xddc005829902b2 0x744013400b8282 0x3840058244804f 0x34013814106ee)) (q (w 0x70c016400b805a 0x341fe82a2801b 0x2c01a814106ee 0xc7c0058003009a) (w 0x2e0b083768007 0x57c1a5400d82b6 0xd60e9819a804f 0xf617883250409)))) (q (q (q (w 0xbcc111803703d5 0x13602e8232806f 0x1a008c01106ed 0x7440d980090216) (w 0x7a400c81ca8013 0x6ac23481710012 0x2540e883df05ae 0x14e03483768013)) (q (w 0xdda02ac12106ed 0x4441bb405d821e 0x1a6055837680c3 0xdda038c12306ed) (w 0x5041bb407d8272 0x18e031837680ff 0x1b2043c12706ed 0x13c1bb406d8232))) (q (q (w 0x15e02b8376809f 0xdda02fc05f06ed 0x2bc1bb406b80d6 0x24609e8376811b) (w 0x2fa04cc13f06ed 0x10441bb40ab8232 0x2be20a8376815b 0xdda059c3b906ed)) (q (w 0x115c1bb40b5866a 0x6e00d8376816f 0xdda032c06506ed 0x6041bb40b9889e) (w 0x2fe0e783768177 0xdda061c43b06ed 0x29c1bb40b18162 0x31e1558376814f))))) (q (q (q (q (w 0xdda066c11903c1 0x2841bb40cf843e 0x3561e783768143 0xdda024c04906ed) (w 0x4bc1914017802e 0xb040fe82ad0506 0x37e0c382db03f6 0xf7a070c0670769)) (q (w 0x26403e40e383a2 0x123c1f0834280fb 0x1a028c0cf00a2 0x1440e8844903da) (w 0x33e19d846880a3 0x8e2028c09b00a1 0x7400f409b835e 0x2e402b8006803b))) (q (q (w 0x93401b401f81ae 0x10fc0048189089a 0x29c1b7400983a2 0x15e04080be806f) (w 0x37a053c32106dd 0x26400b40bf849e 0xe601d8038802f 0xdba01dc06906dd)) (q (w 0xbc1b740698526 0x236046836e805f 0xdba048c09106dd 0x32c1b740c5818a) (w 0x326064836e8197 0x2f2068c0d301a1 0x34c05540bd81a6 0x35e06981088157)))) (q (q (q (w 0x382069c0d30529 0x37e11a83db0892 0x2540d540e183a2 0x2e4050800681cf) (w 0x45408b844c81d3 0x7fc003846904b6 0x5e40b883810096 0x3ae0e8844905be)) (q (w 0x6aa033c3dd00cd 0xd60298233006a 0x19c04a822500f1 0x5ac068407981c6) (w 0x1ec08a81bd07ae 0xac0178025000e 0x102012c0810126 0x1154068402b812e))) (q (q (w 0x7a404d819c805f 0x2540d5848f02e2 0x6e2020c0e303a2 0x184223818704b6) (w 0xf4c05a801f0462 0x2cc02081890176 0x10607181d105ae 0x38c0b8819501cd)) (q (w 0x62400c846880c3 0xb5c020806101d2 0x10607580e88033 0xaa409880c104e1) (w 0x112400f804080c3 0x3ec068401f83a2 0x45404181bd026a 0x1a603480f48083)))))) (q (q (q (q (q (w 0x12201dc03b0159 0x1ee04880c9010a 0xe0a01dc0910075 0x441c04085820e) (w 0x174048803b0796 0x1ca04ac02d010a 0x3f4068407381a6 0x7600e8323047e)) (q (w 0x17404c80810149 0x25e0838095020a 0xad4078816501c9 0x58c0a68443054e) (w 0x41c04a810502de 0x85c22d409985e2 0x3ba04cc3870132 0xad4005835501f2))) (q (q (w 0x84c1288297053a 0x5bc0a682e104aa 0x16c1c38423020a 0x7cc0838099047a) (w 0x112c1c78095012e 0x57c1b0405b870e 0x10cc160801c812f 0x7612582d7076e)) (q (w 0x4341c5803f0571 0x5bc0b1815d02ca 0xb5c0d18105071e 0x1d400e403f8496) (w 0xdac023805d0112 0x4140b781630432 0x41c02d8101007e 0x41c01f8097012a)))) (q (q (q (w 0xe0200ec09500b6 0x1d404580210436 0x6b405f81fd0356 0x404125801d030e) (w 0x761c1802d00b6 0xd62010c08100f9 0x113201fc36b08e2 0x19c03c83d307c2)) (q (w 0x1d401f804781c6 0xb5c004837b03f6 0x56c00e815503a2 0xd62004c01d003e) (w 0x123c1a1401f891e 0x93c12681ab009a 0x7a01fc01d0012 0x9340d5803f02b6))) (q (q (w 0x7e00e8009049e 0x2d41e9809b019d 0x6cc05081e900a6 0xfe05c848f02e2) (w 0x740e882d7003e 0x93c12681ab0496 0x11c1a1401f8012 0x10c04480750402)) (q (w 0xb5c12a821303e2 0x123c00f823d03a2 0x93c12681ab02e2 0xb5c01f801d0012) (w 0x6ac125801d03a2 0x7e004824f049a 0x6ac00e848f0805 0x92c00f824f049a))))) (q (q (q (q (w 0xd400c401f8012 0x24125824f003e 0x29c1c64009803a 0x6ac12d80388033) (w 0x1b40d0848f0052 0xeba00fc1d1019a 0x84c082806f07e6 0xc0ad83ad0032)) (q (w 0x1bc1c84029871a 0x56c2208213071e 0x182014c029071a 0x10201ac081028e) (w 0x161688003000a 0x7a4236804b003d 0x7e16f81d107aa 0xe6200cc4210031))) (q (q (w 0xec41b680e103c6 0x641ad815b02b2 0x56c1c740198052 0xa6168826f064a) (w 0x93c0e3812b03f9 0xf40a440398306 0xe619280db0072 0xe3a01ec2d10006)) (q (w 0x7cc014803d001a 0x56c01c8358801b 0x64006800305a2 0xe34047800d871a) (w 0xc21083ae8033 0x204030400380d2 0xc1404f80928053 0xe60c182bb051e)))) (q (q (q (w 0x6ac0cb803107a5 0xa4401c8209046e 0x2a407a825f052e 0xa41d583b106da) (w 0x114002815b02b2 0xb441298081028e 0xe9a014c0690006 0x56c0098309006a)) (q (w 0xc1688029028e 0xe1c6800d0032 0xa5c16480f70795 0x1c06b825f0892) (w 0x16404e80a30156 0x56c1d480a90686 0x94022800501b6 0xc0348081028e))) (q (q (w 0xe1c6800d0032 0xb2002c02306b1 0x241c840038006 0x7a009c385001b) (w 0x2140e880df0382 0xb400181f30026 0xe1402883828007 0xc03b8107070e)) (q (w 0xd92001c15b071e 0xe62009c36d0012 0x8c0014019803a 0x4d4062816c8007) (w 0x4540ec81bd0056 0xc01b401f85be 0xa600180708047 0x21a015c00300a9))))))))) (q (q (q (q (q (w 0xc02740318006 0xde001805e806b 0x17201cc00300d5 0xc057403d8006) (w 0x2e001800a807f 0x6a020c003016d 0xc008401b8006 0x10e00180c28023)) (q (w 0x2c2022c0030579 0xc06340478006 0x13600180d48097 0x5a024c0030091) (w 0xc03f40178006 0x1460018062809f 0x232029c00300c9 0xc04840558006))) (q (q (w 0x15e001805680b3 0x1ea01dc0030075 0xc010405b8006 0x6600c83948007) (w 0x8a010c04f03c9 0x841c6800d0842 0x154014400d805a 0x13400340218072)) (q (w 0xf402c805b0042 0x114c01780488043 0x8e16f800f00ae 0xc2014c2770179) (w 0x1c01c802f80aa 0xc602c80c9009a 0xfa01cc00d01b9 0x32c0a140298052)))) (q (q (q (w 0x76404181bd0086 0x16c01d8011000e 0x3401e82df00b2 0x7e00f80068023) (w 0xe42108011071d 0x1d4212802a8073 0xe7416e80cb026e 0xf401c81010882)) (q (w 0xe603b842100b2 0xe41a9800906b5 0xb640b481328013 0xf41d1803b0062) (w 0x8403b803900b2 0xc601c83908043 0x14c02c8381003d 0x4c029802f00b6))) (q (q (w 0x16c00883b102be 0x8400e80770746 0x29c1c6803900b2 0x4e01e80408023) (w 0x7e028800f0055 0x2601e80770012 0xf4025801f06ad 0x13c0098026803f)) (q (w 0x7c002803306ae 0x62004c0310012 0x601c80090002 0x1dc004c00d0015) (w 0x1ca000c1df0002 0xd4003828f002a 0x3c0128037002e 0xf41cf800906ae))))) (q (q (w 0x44018801d05b2 0x603b8001001a 0xc02280370051 0x7cc005835b028e) (w 0x34008800105a2 0xc5401140078072 0xb4406c80810006 0xc5400d40038022)) (w 0x57c023811f08aa 0x7cc00580050056 0xc025804f007a 0xb40038001001a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2751973 : (runProg 5 (evenMask 217) (s2751973,get4 s2751973 0) p2751973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u120 := (R u56 Z2859 56)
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
  have u15 := (R (R u33 Z3967 33) u79 79)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751973 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z2220 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z548 91),Z2645,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1182,(R (R Z3206 u94 94) u122 122),Z1182,Z1182⟩,⟨(R Z1763 u97 97),Z4049,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z141,Z2359,Z141,Z141⟩,⟨(R Z723 u94 94),Z2798,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3262,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R u100 Z1869 100) u108 108),Z4131,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩,⟨⟨Z455,(R u15 Z2389 15),Z455,Z455⟩,⟨Z936,(R u121 Z2940 121),Z936,Z936⟩,⟨(R u91 Z1424 91),Z3814,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z1987 101)⟩,⟨⟨Z500,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z500,Z500⟩,⟨Z1039,Z3052,Z1039,Z1039⟩,⟨(R u30 Z1525 30),(R u33 Z3947 33),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z2313 101),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z2677,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1233 u96 96) u120 120),Z3211,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u100 Z1800 100),(R u33 Z4087 33),(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨Z181,Z2366,Z181,Z181⟩,⟨Z898,(R u56 Z2811 56),Z898,Z898⟩,⟨(R u91 Z1372 91),Z3296,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u101 Z1895 101),Z4146,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z475,Z2413,Z475,Z475⟩,⟨(R u91 Z970 91),(R u121 Z2944 121),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1436,(R u33 Z3904 33),Z1436,Z1436⟩,(R u56 Z2031 56)⟩,⟨⟨Z504,(R Z2593 u122 122),Z504,Z504⟩,⟨(R u85 Z1062 85),(R (R Z3102 u108 108) u122 122),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u91 Z1592 91),Z3953,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2164 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z614 u108 108),(R u100 Z2689 100),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 Z1271 121),Z3241,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1845 100),(R u33 Z4101 33),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨Z291,Z2372,Z291,Z291⟩,⟨Z924,(R (R Z2855 u117 117) u120 120),Z924,Z924⟩,⟨(R u91 Z1388 91),(R (R Z3315 u96 96) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z1934 101),Z4167,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z489,(R Z2432 u79 79),Z489,Z489⟩,⟨(R Z985 u81 81),(R u121 Z3028 121),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u85 Z1488 85),Z3929,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u121 Z2093 121)⟩,⟨⟨Z508,(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),Z508,Z508⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u121 Z3132 121),(R u30 (R u21 Z1085 21) 30),(R u30 (R u21 Z1085 21) 30)⟩,⟨(R u100 Z1749 100),Z4023,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2169 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2345,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z651,(R u56 Z2764 56),Z651,Z651⟩,⟨Z1288,Z3258,Z1288,Z1288⟩,⟨(R u100 Z1854 100),Z4123,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩,⟨⟨(R u65 Z440 65),Z2379,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z930 u81 81),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u91 Z1392 91),Z3557,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u101 Z1939 101)⟩,⟨⟨Z496,(R u121 Z2516 121),Z496,Z496⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 (R u91 Z3038 91) 121),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z3938,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u91 Z541 91),Z2639,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1144 21),(R u121 Z3144 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u100 Z1753 100),Z4039,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2221 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z554 91),Z2646,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u32 Z1199 32),(R (R Z3207 u94 94) u122 122),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u100 Z1796 100),(R u33 Z4081 33),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z175,Z2361,Z175,Z175⟩,⟨Z814,Z2799,Z814,Z814⟩,⟨(R Z1338 u122 122),Z3263,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u100 Z1870 100) u108 108),Z4132,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩,⟨⟨Z459,(R u15 Z2392 15),Z459,Z459⟩,⟨(R (R (R Z962 u3 3) u17 17) u27 27),(R u121 Z2941 121),(R (R (R Z962 u3 3) u17 17) u27 27),(R (R (R Z962 u3 3) u17 17) u27 27)⟩,⟨(R u91 Z1428 91),Z3823,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z1995 101)⟩,⟨⟨Z501,(R Z2588 u122 122),Z501,Z501⟩,⟨(R u21 Z1044 21),(R (R Z3099 u108 108) u122 122),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1553,Z3950,Z1553,Z1553⟩,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z2316 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u100 Z2681 100),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u100 Z1801 100),(R u33 Z4089 33),(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨(R u100 Z182 100),Z2367,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z920,(R u56 Z2815 56),Z920,Z920⟩,⟨(R u91 Z1373 91),Z3302,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4147,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z478,Z2414,Z478,Z478⟩,⟨(R u91 Z971 91),(R (R u121 Z2945 121) u122 122),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1440,Z3918,Z1440,Z1440⟩,(R u100 Z2042 100)⟩,⟨⟨Z505,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z505,Z505⟩,⟨(R u85 Z1066 85),(R (R Z3104 u108 108) u122 122),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u91 Z1597 91),Z3959,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2166 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2329,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z615 u108 108),(R u100 Z2693 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3245,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u100 Z1847 100),Z4117,(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨(R Z296 u69 69),Z2373,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z925,(R (R Z2856 u117 117) u120 120),Z925,Z925⟩,⟨(R u91 Z1389 91),Z3498,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z1936 101)⟩,⟨⟨Z491,Z2435,Z491,Z491⟩,⟨Z989,(R u121 (R u91 Z3029 91) 121),Z989,Z989⟩,⟨(R u85 Z1490 85),Z3930,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u121 Z2096 121)⟩,⟨⟨Z511,Z2626,Z511,Z511⟩,⟨(R u85 Z1106 85),(R u121 Z3137 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u100 Z1750 100),Z4024,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2170⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2348,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z690 30),(R (R Z2778 u38 38) u53 53),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1305 30),Z3259,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R u100 Z1865 100) u108 108),Z4124,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z2380,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z931 u81 81),(R u121 Z2935 121),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u91 Z1393 91),Z3602,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u101 Z1940 101)⟩,⟨⟨Z497,(R (R (R Z2537 u81 81) u97 97) u117 117),Z497,Z497⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z3039 121),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z3939,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u121 Z2109 121)⟩,⟨⟨Z542,Z2641,Z542,Z542⟩,⟨(R u85 Z1166 85),(R Z3155 u117 117),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u100 Z1754 100),Z4040,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2217 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z2304 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z558 91),Z2675,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z3209 u94 94) u122 122),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u100 Z1797 100),(R u33 Z4083 33),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u100 Z176 100),Z2362,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z816,(R (R Z2803 u117 117) u120 120),Z816,Z816⟩,⟨(R (R Z1339 u94 94) u122 122),Z3291,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u101 Z1889 101),Z4139,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z471,(R u15 Z2401 15),Z471,Z471⟩,⟨(R u91 Z967 91),(R u121 Z2942 121),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1429 91),Z3854,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z1996 101)⟩,⟨⟨Z502,(R Z2589 u122 122),Z502,Z502⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z3100 u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z3951,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z2317 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z605,Z2682,Z605,Z605⟩,⟨(R (R (R Z1256 u9 9) u17 17) u27 27),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1256 u9 9) u17 17) u27 27),(R (R (R Z1256 u9 9) u17 17) u27 27)⟩,⟨Z1810,(R u33 Z4097 33),Z1810,Z1810⟩⟩,⟨⟨(R u100 Z185 100),Z2368,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z922,Z2849,Z922,Z922⟩,⟨(R u91 Z1375 91),(R (R Z3312 u96 96) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u101 Z1932 101),Z4152,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z486,Z2420,Z486,Z486⟩,⟨(R u91 Z980 91),(R u121 Z3026 121),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z3922,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,(R u100 Z2048 100)⟩,⟨⟨Z506,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z506,Z506⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3105,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1603 u79 79) u96 96),Z3960,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R (R Z2167 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2341,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z616 u108 108),(R Z2695 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3247,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u100 Z1848 100),Z4121,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z434 65),Z2374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z927,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z927,Z927⟩,⟨(R u91 Z1390 91),Z3521,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z1937 101)⟩,⟨⟨Z492,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z492,Z492⟩,⟨(R (R Z1010 u28 28) u148 148),(R u121 Z3036 121),(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u85 Z1493 85),Z3932,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2100 121)⟩,⟨⟨Z512,Z2630,Z512,Z512⟩,⟨(R u85 Z1109 85),(R u121 Z3138 121),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u100 Z1751 100),Z4032,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2353 u38 38) u45 45),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z708,Z2796,Z708,Z708⟩,⟨Z1328,Z3260,Z1328,Z1328⟩,⟨(R (R u100 Z1866 100) u108 108),Z4126,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z2382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z932 u81 81),(R u121 Z2937 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u91 Z1422 91),Z3742,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z1957⟩,⟨⟨Z498,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z498,Z498⟩,⟨Z1036,(R u121 (R u91 Z3040 91) 121),Z1036,Z1036⟩,⟨(R u32 (R u30 Z1515 30) 32),Z3943,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R Z2112 u97 97)⟩,⟨⟨(R u91 Z546 91),Z2642,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1168 85),Z3158,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1757,Z4041,Z1757,Z1757⟩,(R Z2218 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z2310 101),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z565,(R u100 Z2676 100),Z565,Z565⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z3210 u94 94) u122 122),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u100 Z1799 100),(R u33 Z4085 33),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u100 Z180 100),Z2365,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z883,Z2806,Z883,Z883⟩,⟨(R (R Z1340 u94 94) u122 122),Z3293,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u101 Z1891 101),Z4140,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z472,Z2409,Z472,Z472⟩,⟨Z969,(R u121 Z2943 121),Z969,Z969⟩,⟨(R u91 Z1430 91),Z3866,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z1998 101)⟩,⟨⟨Z503,(R Z2591 u122 122),Z503,Z503⟩,⟨(R u85 Z1060 85),(R (R Z3101 u108 108) u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z3952,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,Z2152⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z2320 101),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z613 u108 108),(R u100 Z2687 100),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1811,(R u33 Z4099 33),Z1811,Z1811⟩⟩,⟨⟨(R u100 Z187 100),Z2370,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z923,Z2850,Z923,Z923⟩,⟨(R u91 Z1384 91),(R (R Z3314 u96 96) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z1933 101),Z4153,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z488,Z2425,Z488,Z488⟩,⟨(R u91 Z982 91),(R u121 Z3027 121),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u21 Z1458 21),(R u33 Z3926 33),(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u100 Z2050 100)⟩,⟨⟨Z507,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),Z507,Z507⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u57 Z3106 57),(R u30 (R u21 Z1081 21) 30),(R u30 (R u21 Z1081 21) 30)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u33 Z4020 33),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩,(R Z2168 u122 122)⟩⟩,⟨⟨⟨Z87,Z2342,Z87,Z87⟩,⟨Z650,Z2753,Z650,Z650⟩,⟨(R u121 Z1280 121),Z3252,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z1850 100),Z4122,(R u100 Z1850 100),(R u100 Z1850 100)⟩⟩,⟨⟨(R u65 Z437 65),Z2375,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z929,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z929,Z929⟩,⟨(R u91 Z1391 91),Z3522,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u101 Z1938 101)⟩,⟨⟨Z495,(R Z2482 u108 108),Z495,Z495⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z3037 121),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1496 u94 94),Z3937,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u15 Z519 15),Z2636,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1128 u94 94),(R u121 Z3143 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z1752 100),(R u33 Z4036 33),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z710,Z2797,Z710,Z710⟩,⟨(R (R Z1336 u94 94) u122 122),Z3261,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R u100 Z1868 100) u108 108),Z4130,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z2388,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z933 u81 81),(R u121 Z2938 121),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u91 Z1423 91),Z3746,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z1985 101)⟩,⟨⟨Z499,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z499,Z499⟩,⟨Z1037,(R u121 (R u91 Z3041 91) 121),Z1037,Z1037⟩,⟨(R u32 (R u30 Z1516 30) 32),Z3944,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,Z2117⟩,⟨⟨Z547,Z2644,Z547,Z547⟩,⟨(R u85 Z1170 85),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1758,Z4048,Z1758,Z1758⟩,(R Z2219 u108 108)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2751973 ok2751973)
