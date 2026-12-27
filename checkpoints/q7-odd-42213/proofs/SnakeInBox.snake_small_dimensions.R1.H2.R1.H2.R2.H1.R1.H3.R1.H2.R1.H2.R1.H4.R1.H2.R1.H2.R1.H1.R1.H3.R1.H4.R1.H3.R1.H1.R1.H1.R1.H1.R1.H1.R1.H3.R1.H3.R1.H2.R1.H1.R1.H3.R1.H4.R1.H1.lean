import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2750367 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 3288703017) (lf 68725987057693) (lf 3260715)) (node (lf 7674566190327676371080) (lf 8389107765) (lf 131407277777095) (lf 3342687)) (node (lf 104464343318670) (lf 1035941177349128326) (lf 7315529777) (lf 14362476560)) (node (lf 6789194545579406164104) (lf 6510223437) (lf 1139548160517701820) (lf 12080382004))) (node (node (lf 2483200005) (lf 1482805) (lf 1135028616763703500) (lf 3359035)) (node (lf 5704687637) (lf 1135011022429847708) (lf 128108541542568) (lf 3424615)) (node (lf 1859747) (lf 1925325) (lf 2056371) (lf 125354795368476)) (node (lf 1532079) (lf 51132995510293) (lf 141304359002361) (lf 14363033684))) (node (node (lf 891803995215036551) (lf 846776247694688404) (lf 1585320401457348688) (lf 3260743)) (node (lf 18790645768) (lf 175926021685296) (lf 8389501005) (lf 3506545)) (node (lf 125905424130181) (lf 14832771277) (lf 140754200363192) (lf 1753251)) (node (lf 12684992677) (lf 990910679573102740) (lf 3482023) (lf 17047404670))) (node (node (lf 95118293082253) (lf 12685107379) (lf 1603340847750348836) (lf 3375445)) (node (lf 88521223397525) (lf 55531042021381) (lf 8523735087) (lf 3416479)) (node (lf 127005338427527) (lf 14027448519) (lf 2072701) (lf 17046986878)) (node (lf 11879702695) (lf 8255135771) (lf 3178789) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 3288670225) (lf 68725718491165) (lf 3375413)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 127008828350631) (lf 3473761)) (node (lf 122058542678158) (lf 180325276237892) (lf 1657385143260282928) (lf 15771762704)) (node (lf 8560118009301034123400) (lf 6510223377) (lf 1720444884832075870) (lf 15772057652))) (node (node (lf 11074084997) (lf 1387141674136125460) (lf 69825498701915) (lf 3350935)) (node (lf 99516339626131) (lf 516143) (lf 893035) (lf 3309933)) (node (lf 55528894308389) (lf 1794243) (lf 137454121795762) (lf 136349911810076)) (node (lf 1053944579064430754) (lf 1531274456545656852) (lf 3162371) (lf 14227955796))) (node (node (lf 2751537157) (lf 136901614280873) (lf 1859683) (lf 3408201)) (node (lf 10537361555) (lf 1630403) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 8412526040113757855906) (lf 15906480325) (lf 8523849851) (lf 15302156388)) (node (lf 15906218125) (lf 122060287959250) (lf 3244301) (lf 1925216))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 130307497435301) (lf 3490133)) (node (lf 121506840682645) (lf 125907840311429) (lf 69826438094895) (lf 3539325)) (node (lf 1333091880732508196) (lf 14966972615) (lf 1711436586065559612) (lf 14362673192)) (node (lf 11745419407) (lf 16846119067) (lf 3227943) (lf 16644923512)))) (node (node (node (lf 1335443) (lf 1466419) (lf 105181121531399715324264476) (lf 3506485)) (node (lf 12013756563) (lf 139100906021045) (lf 1044962122311188646) (lf 3375461)) (node (lf 1335331) (lf 180325276221448) (lf 1007699) (lf 10469269532)) (node (lf 483373) (lf 185823505580115) (lf 141304358985967) (lf 14228676692))) (node (node (lf 11074183301) (lf 101716973740181) (lf 140202699612375) (lf 3473729)) (node (lf 117108525670533) (lf 8523341871) (lf 1941739) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 5436448837) (lf 3080313) (lf 11275624488)) (node (lf 7315267629) (lf 121510599237829) (lf 3252619) (lf 139652204838996))) (node (node (lf 335881) (lf 1531963) (lf 1876069) (lf 3539273)) (node (lf 120407060603027) (lf 5704884293) (lf 139104127393965) (lf 3449251)) (node (lf 1368103) (lf 8707854109071898083468) (lf 8523833403) (lf 1925155)) (node (lf 4228259887) (lf 136903762043093) (lf 3424537) (lf 126459138850916))) (node (node (lf 11745222791) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 3277149)) (node (lf 8117288054694580748428) (lf 1630279) (lf 131407143362735) (lf 3441023)) (node (lf 101716168335525) (lf 16040714383) (lf 141304224768221) (lf 11275165736)) (node (lf 16040452239) (lf 68725987057755) (lf 3408169) (lf 17047576702)))) (node (node (node (lf 872488965) (lf 12550840499) (lf 139103053717709) (lf 3424567)) (node (lf 3557007381) (lf 139100905971869) (lf 128108608659625) (lf 3506533)) (node (lf 811043) (lf 1486246157188972620) (lf 679987) (lf 13087506460)) (node (lf 1417379) (lf 14698602707) (lf 1153061709118554302) (lf 15436636262))) (node (node (lf 11208302727) (lf 101716973625493) (lf 14967038159) (lf 3178821)) (node (lf 954848892909928580) (lf 4228358193) (lf 1941613) (lf 3408241)) (node (lf 95119098552453) (lf 7315497029) (lf 141303956185273) (lf 1597603)) (node (lf 7315234829) (lf 990910679573217476) (lf 3326211) (lf 1753195))) (node (node (lf 9887797121270329483268) (lf 4228341787) (lf 1603340847750594628) (lf 3260747)) (node (lf 51131384569877) (lf 5704818693) (lf 8523735143) (lf 3187075)) (node (lf 10847144907794660253730) (lf 7449747535) (lf 17114816731) (lf 16644333688)) (node (lf 7449468967) (lf 1794139) (lf 3244315) (lf 138553766936676))) (node (node (lf 97317584773263) (lf 8389107771) (lf 1612349146651181126) (lf 3244383)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 1144045712696787118) (lf 9663963152)) (node (lf 97318121808009) (lf 663631) (lf 141304224653501) (lf 139649252048936)) (node (lf 3288719401) (lf 68725987057749) (lf 3522857) (lf 3288719401))))) (node (node (node (node (lf 1106053) (lf 3288702993) (lf 68725718556749) (lf 3309867)) (node (lf 7674638247921714299016) (lf 4094009373) (lf 128108608413863) (lf 3375457)) (node (lf 122056529363086) (lf 5436399685) (lf 202317522370640) (lf 9664462864)) (node (lf 8560118009301034123428) (lf 794705) (lf 1153060608667254972) (lf 125356405981236))) (node (node (lf 4630683653) (lf 33538661720085) (lf 995415378645057692) (lf 3178813)) (node (lf 46732801187861) (lf 1564735) (lf 136355080093864) (lf 3457383)) (node (lf 1351717) (lf 1695939) (lf 1859795) (lf 126454307012636)) (node (lf 1925295) (lf 1531274456545771588) (lf 17249059068) (lf 14227865684))) (node (node (lf 1122313) (lf 846777897163456660) (lf 193520556818524) (lf 3293511)) (node (lf 1269787) (lf 21475344432) (lf 8389500973) (lf 3539313)) (node (lf 125906229502117) (lf 15906513101) (lf 140754200232120) (lf 786467)) (node (lf 15906218149) (lf 119311441748167) (lf 3514795) (lf 15301640288))) (node (node (lf 112710479126669) (lf 12685107355) (lf 125909316706469) (lf 3391829)) (node (lf 103914386186389) (lf 11953940565911115702276) (lf 7449731119) (lf 3441021)) (node (lf 783718705347707014) (lf 14966989007) (lf 68726792364093) (lf 98967321215016)) (node (lf 12819243183) (lf 14967087323) (lf 3227941) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 401425) (lf 105181121531399715726983196) (lf 3391797)) (node (lf 10403094675) (lf 68723570810909) (lf 131407143297191) (lf 3490145)) (node (lf 122058542629006) (lf 1477224662940811272) (lf 202317522141232) (lf 136349106503696)) (node (lf 8560118009301034107016) (lf 14027440332) (lf 1720444884832075838) (lf 136351522422836))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 69825498701903) (lf 3375425)) (node (lf 117108525670547) (lf 1040447) (lf 909419) (lf 3342701)) (node (lf 55528088969221) (lf 1925339) (lf 2039929) (lf 138548935098396)) (node (lf 1417261) (lf 119311307530437) (lf 3187075) (lf 15772319828))) (node (node (lf 2751602697) (lf 12416614568) (lf 6913040483) (lf 3424585)) (node (lf 12550643867) (lf 1728707) (lf 139104127590605) (lf 3375481)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 8389615707) (lf 15435874339)) (node (lf 8707709976289488437388) (lf 118761685926086) (lf 3277077) (lf 16643981408))) (node (node (lf 9731956871) (lf 16845889723) (lf 1062977070778040516) (lf 3539285)) (node (lf 121506572181645) (lf 125908377182341) (lf 110621361574202983892762670) (lf 3359103)) (node (lf 1333088032240467976) (lf 16040714439) (lf 14020088513050138345532) (lf 11275075624)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3309863) (lf 16912449643)))) (node (node (node (lf 1597587) (lf 434227) (lf 139103053766869) (lf 3522869)) (node (lf 945853788618653843) (lf 139100906021021) (lf 1071984270166769830) (lf 3391845)) (node (lf 303139) (lf 647245) (lf 1007667) (lf 10940022812)) (node (lf 483375) (lf 14430150867) (lf 141304358887647) (lf 1753283))) (node (node (lf 13221666949) (lf 99517816152213) (lf 14967070935) (lf 3506497)) (node (lf 117110136348821) (lf 17114325179) (lf 1958123) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 3080313) (lf 12080021539)) (node (lf 4094009381) (lf 121510599237781) (lf 3260675) (lf 1753184))) (node (node (lf 92918464454791) (lf 4228358203) (lf 59930162520133) (lf 3162443)) (node (lf 14698111123) (lf 6778626117) (lf 1067481769849749676) (lf 3473785)) (node (lf 3154452519) (lf 1695823) (lf 17114833147) (lf 1335403)) (node (lf 7449485359) (lf 14564376788) (lf 3473689) (lf 15301697636))) (node (node (lf 927837190414786694) (lf 1548349) (lf 1062977070777794724) (lf 3293533)) (node (lf 8117414157133615939732) (lf 6912860231) (lf 140203773255855) (lf 3473791)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 141304224768189) (lf 15771959336)) (node (lf 8781505959783715618958) (lf 53332555816989) (lf 3424553) (lf 138555109113976)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 121510330736797) (lf 3473719)) (node (lf 5704491029) (lf 139100905906333) (lf 136904835915945) (lf 3539301)) (node (lf 1351843) (lf 1695949) (lf 1666398938913718322) (lf 116558702215196)) (node (lf 1532077) (lf 14430134419) (lf 1153061709118423230) (lf 16644595832))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 17114587351) (lf 3293509)) (node (lf 954862087519248530) (lf 175926021685296) (lf 8389501029) (lf 3441009)) (node (lf 125905692598437) (lf 7315628109) (lf 141303956054201) (lf 14227767331)) (node (lf 11879686309) (lf 990910679573217428) (lf 3350935) (lf 1925334))) (node (node (lf 86321394720901) (lf 8254873627) (lf 1603340847750594596) (lf 3293515)) (node (lf 10478020865789331144716) (lf 6778560517) (lf 7449927759) (lf 3219847)) (node (lf 96218610196615) (lf 6375989319) (lf 17114816699) (lf 16912449571)) (node (lf 4228243471) (lf 6376104027) (lf 3277083) (lf 139653278580836))) (node (node (lf 114910844559503) (lf 68723570860085) (lf 1612349146651181094) (lf 3277151)) (node (lf 10805797007) (lf 127007486173319) (lf 7449976913) (lf 92368640737296)) (node (lf 101716168319113) (lf 6510223439) (lf 1153060609606910172) (lf 13087703092)) (node (lf 3288719377) (lf 53332555767837) (lf 3162411) (lf 3288719377))))) (node (node (node (node (lf 1204357) (lf 401453) (lf 51132995575837) (lf 3326251)) (node (lf 7674638256168252850316) (lf 8389107757) (lf 131407143526599) (lf 3408225)) (node (lf 122058542678170) (lf 4765294601) (lf 202317522370608) (lf 125353990062096)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 2089087) (lf 126455917625396))) (node (node (lf 4630814725) (lf 11363464594523139899412) (lf 1135028616763637916) (lf 3244349)) (node (lf 46732801122309) (lf 516155) (lf 136355080077480) (lf 3506535)) (node (lf 55528357437477) (lf 1794255) (lf 1859763) (lf 10469859356)) (node (lf 1532067) (lf 1531274456545771540) (lf 17249059064) (lf 125358553464916))) (node (node (lf 2751537157) (lf 516135) (lf 193520556818512) (lf 3342663)) (node (lf 155037179543579) (lf 21475328048) (lf 68726792429645) (lf 3359091)) (node (lf 125906229436549) (lf 14027432077) (lf 136904768684216) (lf 1335392)) (node (lf 12684992653) (lf 122610110881991) (lf 3547567) (lf 15435874400))) (node (node (lf 112711552868493) (lf 16845873339) (lf 130307766132933) (lf 3424597)) (node (lf 121506572230797) (lf 125908377247941) (lf 69826438291535) (lf 3473789)) (node (lf 1035923583015338118) (lf 16040730831) (lf 1711436586065690716) (lf 13087604776)) (node (lf 16040468655) (lf 16846135515) (lf 3309861) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 12013707411) (lf 95509714816837451367415836) (lf 1071984270166999238) (lf 3514795)) (node (lf 10805813393) (lf 180324605132808) (lf 202317387923504) (lf 138548129792016)) (node (lf 385069) (lf 1728595) (lf 1720444884831944766) (lf 138550545711156))) (node (node (lf 11074117765) (lf 1387141674136010772) (lf 1576312652513886286) (lf 3408193)) (node (lf 117110136283283) (lf 8523341871) (lf 876643) (lf 3244399)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 3080313) (lf 139648446742556)) (node (lf 3288703013) (lf 121510330785989) (lf 3195139) (lf 136353669906516))) (node (node (lf 139273) (lf 16644513972) (lf 15504023779) (lf 3457353)) (node (lf 14698127515) (lf 1859779) (lf 139104127590573) (lf 3408249)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 8389615675) (lf 15436374118)) (node (lf 1433647) (lf 122060287959238) (lf 3375385) (lf 16912449632))) (node (node (lf 11745239183) (lf 12550824091) (lf 1062977070778040484) (lf 3178845)) (node (lf 121508719730829) (lf 954875284410613892) (lf 140203773452495) (lf 3383707)) (node (lf 1333091880732508168) (lf 13893165199) (lf 1711436585126035516) (lf 125355600674856)) (node (lf 12819226767) (lf 1810525) (lf 3326247) (lf 16913358972)))) (node (node (node (lf 873787397950718084) (lf 3959857203) (lf 121510733455517) (lf 3359031)) (node (lf 1220629) (lf 103915996946589) (lf 1071983720075411622) (lf 3424613)) (node (lf 319523) (lf 745549) (lf 811091) (lf 92369446043676)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 141304358887615) (lf 1597536))) (node (node (lf 13221798021) (lf 103916265447589) (lf 17114587355) (lf 3522881)) (node (lf 117110136283269) (lf 17114325167) (lf 1925347) (lf 3342703)) (node (lf 88255274414894044026257412) (lf 7315529805) (lf 3080313) (lf 12080930868)) (node (lf 7315234853) (lf 119311307415701) (lf 3293443) (lf 15302574180))) (node (node (lf 92918464454789) (lf 4094124083) (lf 55531981545509) (lf 3195211)) (node (lf 14698373275) (lf 5167947781) (lf 1135037413930401964) (lf 3506553)) (node (lf 6912548903) (lf 5436465223) (lf 16980599003) (lf 1925283)) (node (lf 4228243495) (lf 16644776150) (lf 3490073) (lf 15772450916))) (node (node (lf 1187857) (lf 4094124085) (lf 1892455) (lf 3342685)) (node (lf 8117414157133615939724) (lf 179227241070663) (lf 1144045712696983726) (lf 3506559)) (node (lf 101716168335497) (lf 1712209) (lf 139105067180221) (lf 136350717116456)) (node (lf 1450033) (lf 68725718605909) (lf 3457321) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 139103053717661) (lf 3506487)) (node (lf 3556941829) (lf 851282596235411612) (lf 136904835899561) (lf 3359079)) (node (lf 1368227) (lf 1679555) (lf 2056419) (lf 14362574876)) (node (lf 1925293) (lf 14698569875) (lf 1153061708313116862) (lf 16913031292))) (node (node (lf 13355835527) (lf 846777897163571348) (lf 17114587343) (lf 3211591)) (node (lf 954862087049461892) (lf 175926021685296) (lf 7315693645) (lf 3457393)) (node (lf 99517145063557) (lf 7315496973) (lf 136904835801273) (lf 14228414548)) (node (lf 12685025453) (lf 972894631594852500) (lf 3416479) (lf 16644751480))) (node (node (lf 95117487743109) (lf 94905178124558541550665754) (lf 1603336999258325028) (lf 3342667)) (node (lf 10478164998020038606868) (lf 55531042086981) (lf 7449927727) (lf 3375485)) (node (lf 127005338443943) (lf 7449731143) (lf 16846119099) (lf 16912769148)) (node (lf 7449600047) (lf 6376087635) (lf 3490077) (lf 15435915366))) (node (node (lf 114908697043081) (lf 4094074925) (lf 1612345298024710182) (lf 3293535)) (node (lf 14966595739) (lf 127008023044231) (lf 7449976881) (lf 98965710602256)) (node (lf 128105521160357) (lf 6510223437) (lf 1153060609606910140) (lf 116560312827956)) (node (lf 401455) (lf 68725987057741) (lf 3195179) (lf 401455))))) (node (node (node (node (lf 1335429) (lf 401449) (lf 68725718556701) (lf 3457327)) (node (lf 7674638256168252850312) (lf 8389107741) (lf 131407143526567) (lf 3440993)) (node (lf 999903581619568782) (lf 5436383241) (lf 1657385143260282928) (lf 126453501706256)) (node (lf 8560118005452542083208) (lf 663569) (lf 69826438225983) (lf 12080472116))) (node (node (lf 10000343173) (lf 1387141674136125476) (lf 1826911) (lf 3277117)) (node (lf 10182981059645553156100) (lf 8523341883) (lf 1925227) (lf 3539303)) (node (lf 29139809902597) (lf 1925327) (lf 1728691) (lf 15771861020)) (node (lf 1925307) (lf 1531270608053633044) (lf 17249042680) (lf 126458065109076))) (node (node (lf 73733) (lf 170428463464486) (lf 193520556802128) (lf 3375433)) (node (lf 155037179789339) (lf 1614019) (lf 68726792429613) (lf 3391859)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 2056315) (lf 15301640227)) (node (lf 15906349229) (lf 999917878962176198) (lf 3383707) (lf 876640))) (node (node (lf 112710479093893) (lf 12819325107) (lf 128108474179749) (lf 3473749)) (node (lf 103914654638229) (lf 117111747289221) (lf 69826438291503) (lf 3506557)) (node (lf 1384489) (lf 14027448463) (lf 1711436586065690684) (lf 116559507521576)) (node (lf 12819226791) (lf 16846151899) (lf 3211559) (lf 16643981419)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 14161191059) (lf 103916399665309) (lf 1071984270166999206) (lf 3539297)) (node (lf 10805805200) (lf 180325276237832) (lf 1007715) (lf 139647641436176)) (node (lf 368675) (lf 6107603027) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 13221601413) (lf 101716973740197) (lf 1576329145188302926) (lf 3440961)) (node (lf 99516339626117) (lf 8523341883) (lf 1007723) (lf 3260783)) (node (lf 55528894275589) (lf 1679437) (lf 3080313) (lf 11274616867)) (node (lf 4094042157) (lf 117112149942421) (lf 3227907) (lf 138552693194836))) (node (node (lf 2751602697) (lf 16644513960) (lf 8634112179769926238370) (lf 3490121)) (node (lf 102814874558611) (lf 1613893) (lf 130307497500845) (lf 3424633)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 8523833435) (lf 876579)) (node (lf 3288719399) (lf 122060220809414) (lf 3408153) (lf 17046683744))) (node (node (lf 13892722831) (lf 16845856923) (lf 1044961022799544484) (lf 3244381)) (node (lf 6936696433977169445004) (lf 1026932878448541828) (lf 140203773452463) (lf 3408255)) (node (lf 1333091880732491784) (lf 16040845519) (lf 141304224768237) (lf 126455112319016)) (node (lf 16040583343) (lf 53332555817045) (lf 3375401) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 483379) (lf 139103053766813) (lf 3408183)) (node (lf 1946329093) (lf 139100905971885) (lf 136904835916005) (lf 3457381)) (node (lf 417827) (lf 745551) (lf 811059) (lf 98966515908636)) (node (lf 1433773) (lf 14295916691) (lf 1153061709118554334) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 103916265447573) (lf 140202699579599) (lf 3547567)) (node (lf 810733704834072708) (lf 139650796044462) (lf 2056427) (lf 3375473)) (node (lf 99517413531813) (lf 6241755205) (lf 141303956185305) (lf 1597475)) (node (lf 7315365933) (lf 121510330671253) (lf 3318163) (lf 15436791910))) (node (node (lf 92368171745412) (lf 8254890043) (lf 59930162274341) (lf 3244363)) (node (lf 1286173) (lf 6778691653) (lf 1957999) (lf 3539321)) (node (lf 6912598055) (lf 6376005711) (lf 16980598971) (lf 16643981347)) (node (lf 3154436111) (lf 16644776148) (lf 3522841) (lf 136354743648356))) (node (node (lf 88520417992841) (lf 4094124061) (lf 61029808136231) (lf 3211615)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 1076488969238724782) (lf 3539327)) (node (lf 101716705222821) (lf 6510223439) (lf 141304224653533) (lf 138549740404776)) (node (lf 3288719401) (lf 53332555767885) (lf 3506473) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 837768498751226002) (lf 139103053652125) (lf 3522871)) (node (lf 5704425477) (lf 1135011022429913260) (lf 136355080093924) (lf 3408231)) (node (lf 1466531) (lf 1794253) (lf 2056403) (lf 10469769244)) (node (lf 1433763) (lf 1744981) (lf 1148555359906676926) (lf 17047249022))) (node (node (lf 13356032135) (lf 828761849185206420) (lf 53332690051153) (lf 3227975)) (node (lf 172041) (lf 21475344444) (lf 7315693613) (lf 3482023)) (node (lf 125906229469349) (lf 14027432133) (lf 140754200363224) (lf 1753123)) (node (lf 15906250925) (lf 990909030104334484) (lf 3449251) (lf 16913186940))) (node (node (lf 112709673787525) (lf 12819341499) (lf 13134568224772871192612) (lf 3277139)) (node (lf 10478164998020038557708) (lf 46734412128261) (lf 8523735119) (lf 3391869)) (node (lf 127004935774343) (lf 7449862223) (lf 9372081034554964132026) (lf 17046683683)) (node (lf 91277957943850287122137102) (lf 8255168603) (lf 3522845) (lf 15772467302))) (node (node (lf 6493974569610265067656) (lf 4094074909) (lf 1612349146650951718) (lf 3318163)) (node (lf 12819062927) (lf 963883583311200390) (lf 7449747505) (lf 116557896908816)) (node (lf 128105521160329) (lf 663629) (lf 1153060609606779068) (lf 14362771508)) (node (lf 3288703017) (lf 53332555702301) (lf 3244331) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe62e886d10d0d 0x1fee057813d0485 0xe8a3fec5490b19 0x199c3ffc5650a22) (w 0x1a5c2df85c10dc6 0x12ec16b84610d2a 0x200e288858c9003 0x1ae4402c6e10d25)) (q (w 0x20262868461100f 0x84c405c0a10451 0x203e21b83c6901b 0x1734408c6ed0c29) (w 0x205637086de9027 0x20662b288178d0a 0x91a40dc0450001 0x4cc0ca82b102a6))) (q (q (w 0x16ac2d885e10bfe 0x207600085a90b5e 0x165a40fc4d90b15 0x2ac00a48218a3e) (w 0x208e1dc83bb0066 0x1baa412c5530af5 0x20a636e88278dda 0x140c2b288150d71)) (q (w 0x20b604c82289057 0x79c0b2482f84fe 0x20962d088249063 0x20ce3c5878d0f1e) (w 0x1b2a41ac44b08f1 0x20de29886eb0dda 0x195241cc6e10c59 0x154c2bf483b8db6)))) (q (q (q (w 0x1bac3768682907b 0x146a420c445107f 0x14fa362c5c70d8a 0x1b4430648438b42) (w 0x211e36d85fc908b 0xe4c424c43b0791 0x1dfc3be878f1097 0x213e4088608909b)) (q (w 0x198a428c51508b9 0x215634288538dc2 0x18cc42bc68d0d15 0xb0442dc44510b3) (w 0x217e41c860a90bb 0x96c06342bb8576 0x182c115425b87c2 0x1b4433243e18b7a))) (q (q (w 0x218e370868490c3 0x1632432c5530af9 0x57c02048678556 0x21ae376862a90d3) (w 0x91c436c8110c55 0x4dc0d4486f8586 0x76c0eb824690e3 0x76e30a824683af)) (q (w 0x1602439c2130455 0x89243ac3ed0972 0x1bb435b42258426 0xfcc1ff831890ef) (w 0x21ee290857c90f3 0x1b522eec5c30bb9 0x21f634585310b86 0xc64301867f0cb5))))) (q (q (q (q (w 0x86c11e487f832a 0x52441c0ad1103 0x16ec3024885815a 0x221e32e8605832a) (w 0x222630586e10d99 0x2236439888b8a62 0x15fa447c685088d 0xa8c16148918532)) (q (w 0x225620e83ba9127 0x225e20a841b0659 0x226622288590585 0x182a44dc1bb0351) (w 0x1e6c00a489d8dc2 0x1a34308479b8eb2 0xe9c115889f8cd2 0x1a5c35f86669143))) (q (q (w 0x229622e83a71147 0x52453c855088d 0x21ac37548a98192 0x22ae42f82c490d7) (w 0x19a2453c8a70751 0x16842a048ad8d1a 0x22c61248540915f 0x22ce08d811d030d)) (q (w 0x1b3a45ac4b90b05 0x22e631788b78da2 0x22f616188bb8a5e 0x163234ec6ed0d39) (w 0x15541f548bf8a9e 0x230e20b832c9183 0x652462c519074d 0x6ac2db86038c06)))) (q (q (q (w 0x21de43b86ea8b6f 0xd1c19648c78b16 0x3441f548c987c6 0x21ac40f40d1873a) (w 0x23362de86169197 0xafa467c40101bd 0x2114371486d90da 0x15a4468c229108b)) (q (w 0x234e04c84010516 0x1b8a411c8971045 0x21142b448978da2 0x221605a888491ab) (w 0x8a246bc4bb0ad9 0x81c16248d990be 0x237623687b491b7 0x23261de88c90775))) (q (q (w 0x1b7246fc46d0f49 0xaac2b482471022 0x109c43348e18a92 0x1bac12385130792) (w 0xb0c31585c70c2a 0xaac12348e38556 0xaac436824691cb 0x20e641c86de90db)) (q (w 0x23a62b688e7857e 0x23ae2f986d10c5d 0x14a2476c34909a9 0x146411448ef8aba) (w 0xbfc1c9882291e3 0x23ce01f811d0592 0x192a47ac3ed0771 0x23e634388f78da2)))))) (q (q (q (q (q (w 0x165a47dc445061e 0x1b4430c48fd8aa6 0x18662c682470de2 0x17fc47fc6c90b5d) (w 0x70c26a49018002 0x62a481c46b08de 0x241626a81bf0386 0x90a067c0cf01ed)) (q (w 0x11b42378579076a 0xa5c0d44907827e 0x17ce36885f29213 0xfb41df490b8d76) (w 0x24261488908921b 0xc6400088ff0cad 0x206640c844091ff 0x111c487c8170ad1))) (q (q (w 0x21c6438823e9223 0x89a489c2eb1205 0x143c22d49158426 0x198c3708648922f) (w 0x9b4133810a9233 0x191c2e381da9237 0x21be155886e83b7 0x2476066841707d5)) (q (w 0xb0a48fc2190351 0x132c23649218556 0x24962ab85289247 0x540d48927843a) (w 0x11ac23682e90276 0x145c12349298996 0x24b610982469257 0x6a2497c10d0211)))) (q (q (q (w 0x230a498c2930536 0xcc1a848c3883e 0xcb40d4801509a2 0x3d406680cb0116) (w 0xd46461893101f2 0xcb400a855501a1 0x230c1a8806300b6 0x72a499c10d06a3)) (q (w 0x22c0d480150062 0x160407c80f50aae 0xe2c1a1834500f6 0x7a4039893106a2) (w 0xada03dc8c3023a 0x9a6084810304d2 0x23b21a8c5bb0b71 0x11b40c5846f037e))) (q (q (w 0x14a22dcc249027e 0x66c2d1821f0ab2 0xe64176800509aa 0x16ee2dc832d1206) (w 0x874294855b0b45 0x15140d480150786 0x91a49ac13b0282 0x116249bc3a30a32)) (q (w 0x1a4c1d189398a2a 0x11aa49dc5bd0cc6 0x110a49ec3a3059e 0x8bc125493f8d0a) (w 0x220605488809283 0x5a24a1c7fb002a 0x15242b249458252 0x2526155892c928f))))) (q (q (q (q (w 0xe924a5c5550a51 0x6a24a6c3fb0146 0x15542ab832d09a2 0x230c49885830afe) (w 0x253e1e9853e9187 0x1112431c8630c15 0x205c22349518706 0xafa4aac56512a7)) (q (w 0x2566221895790b2 0x8a24adc2811019 0x218c114495d8502 0x14fc1e283d290c7) (w 0x15a24afc39f0906 0x217c15f48e791ce 0xa044b0c22910bf 0x1e0c4b1c0a10426))) (q (q (w 0x259e1c1844692cb 0x1b7c2de89698d0a 0x12ec236896492d7 0xfe44b585650972) (w 0x58c124817112cb 0x151c15181e70a82 0x4744af85970b3a 0x12242458483007e)) (q (w 0x11ac140878292bf 0x15942b484b90976 0x243e487844292db 0x14fa4b7c3c50b2d) (w 0x14fa4b8c59d078a 0x12ec46f497387a2 0x151c36f85670972 0x10ec31685970b7a)))) (q (q (q (w 0x25cc3be8281057e 0x79c0b1824902e2 0x4742a089710546 0x12ec46e48df807e) (w 0x16f436f85670972 0x1dfc14082bf0c5a 0x79c0b1824902e2 0x165c2ce85470546)) (q (w 0x237c2a082ff06d2 0x237601f811d0592 0x18ac2e386151259 0x25d614088df857e) (w 0x23724bbc10d010d 0x2376241848b0912 0xbfa4bcc2070585 0x5cc0b1497b86d2))) (q (q (w 0x25ec2ce497d83c2 0x25fe2ad81a892f7 0x159a46ec95f11b9 0xa04162895f9072) (w 0x84c140886c9303 0x58c124877f1307 0x5b24c2c151023a 0x193c2e185f7040e)) (q (w 0x1444c3c383061e 0x5744c5c7691313 0x54417887c1130a 0x130c2b34985807e) (w 0x193a4c7c281131b 0x264e2fb89918d1a 0x54412489830ef9 0x265e0868104932b))))))) (q (q (q (q (q (q (w 0x3042ebc5c50bad 0x54417889869333 0x26763b3899b80a2 0x26144b987b1132a) (w 0x10cc1e449858906 0x81c25d8980932b 0x261646e8984933f 0x11124d0c051061d)) (q (w 0x26142a049a38712 0xb5c1d449858906 0x269e16b83a2934b 0x25924d4c09b0e2d) (w 0x15242a081710556 0x259624484830f1e 0xe92430c8610dc5 0x19a44d5c5690a22))) (q (q (w 0x18442df85c30dc6 0x26be40689ad8c1a 0x2841fc89b18502 0x120c45889651367) (w 0x16c42d7800092cb 0x16fc33283a4936b 0x15a411486e30a32 0x11ac3da49b7935a)) (q (w 0x26da4dcc4b90976 0x12ec2b249b78502 0x157c1f480929377 0x8e40a28529002a) (w 0x92c0d181a1045e 0x15042b0811d02c6 0x26f64c4876c87d3 0x26f24dfc0510181)))) (q (q (q (w 0x12ec4aa49c182a2 0x1de44aac5490706 0x271625d84589387 0x198c34983a30a2a) (w 0xc3432489c78b7a 0x270416b89c300a2 0x23b423749c187f2 0xfa40cb81a308da)) (q (w 0xfc08e82c902c6 0x32c08243e98ac2 0xf4c1e183e891db 0x27041cf84890a7e) (w 0x120c46e898512ca 0x199449b43e985e2 0x1b8c2e385bf0c2a 0xe6447748dd8dba))) (q (q (w 0x2596028830c926f 0x26da4c2c2d70f05 0x11bc4c249b78142 0x192c18449c1859e) (w 0x270e22386870b7e 0x17e24e4c0950751 0x171430f45f98b8a 0x272e15581da8c3f)) (q (w 0x273622388f90615 0x1fec4e7c21b0029 0x5740d449d1847a 0x275614a828f13a7) (w 0x16141f485610b45 0x27661c1830e93af 0x28443949db80a2 0x184e2e2861293bb))))) (q (q (q (q (w 0xbb2480c9010329 0x11b4237802b0692 0x58a4efc13f0b72 0xc7c294855f0342) (w 0x54176839b0436 0xb24235846d006a 0x111a2afc03f023a 0x1344e649e191f2)) (q (w 0x20c4c486fb0706 0x156c0d481e903c2 0xcfc1a585290abe 0x15c1cd821b0642) (w 0x4fc0a1801505da 0x11ac23682cf006a 0x54408e82f10592 0x25ac2b2455f807e))) (q (q (w 0xe6c10d85290a8e 0x4741648145002a 0x13524e6c4b9007e 0x11bc1a48163032e) (w 0x157c25889df139a 0x158401f811d0592 0x2736167846e8abf 0x28428989ad0451)) (q (w 0x1d8c4d6c9b70502 0x14a24dbc3f91312 0xe6c4f1c55b043a 0x50409d80150352) (w 0xb3c288896c93cb 0x1b7c33188a7074a 0xfe422386850b7a 0x5413980ce92db)))) (q (q (q (w 0xd341a7856d0352 0x240c25c81c30282 0x33e2b0846b08de 0x33c16780bf0615) (w 0x25b404a809b0e2e 0x16f42df86df0c96 0xe0c22386850d0e 0x47416489b30f12)) (q (w 0x5444db83f9007e 0x157c4db815d05e2 0x1224241815105e2 0xc22067c3f9073e) (w 0x17fc0ca455f8706 0x16bc15485b112db 0xb640a88001048e 0x9e416b87d30e8e))) (q (q (w 0x14642b28569036e 0x198c36f83a50a22 0x1a142e385bd0c2a 0xe0c45384470d06) (w 0xa8c2cf49b787f2 0x144c2a389e7848e 0x16fc30a86e30aca 0x199633086650b8e)) (q (w 0xc624f4c50f08b1 0x33c4db46578cae 0xa5414781a8936f 0x274612489d1051f) (w 0x90c11e813d139d 0x27ae41c856c939f 0x167c15184bb11d1 0x15b2474c7f10faa)))))) (q (q (q (q (q (w 0xb5c15184bb11ba 0xa3c39687210b3e 0x237613983f911d2 0x12dc290826510e1) (w 0xf144e788dd10e3 0xb240ae82490a8a 0x120c01f8151023a 0x25ac2b448dd8916)) (q (w 0x15a24f6c54711d3 0x198c36f83a30a22 0x1afc35e49ef8b7a 0x14344f8c6890d7b) (w 0x109c2cf49f3888e 0x27de4f089d893eb 0x27ee02889f98706 0x27f61c182d71385))) (q (q (w 0xfe44fd89ff8eda 0x26c04a82f111ba 0x26141c189c291bb 0x26cc4db89d711ba) (w 0x33e17883f9019e 0x1f6a46ec2d70611 0x27f44dbc7d90b42 0x154c4b7853e9387)) (q (w 0x25bc4fe87d892df 0x27f43ed49d785e2 0x270e17889c313ae 0xa6444885210481) (w 0x25405081230f1e 0x174c2fb80c102d6 0x193432785c10b86 0x5743bc8051061a)))) (q (q (q (w 0x1f6c39682d71186 0xbc416487f70fe2 0xfec1f68151023a 0x10d406683ea93af) (w 0xe0c46e44358ab2 0x1e3410981db13f7 0x79c3ec81631162 0x275c4b8896f0546)) (q (w 0xfc0a8811d05e2 0x275e17b848b0906 0x9243c6821303b5 0x47415181e702c6) (w 0xf2428f859f02a2 0x10c0604a018a76 0x3fc04a807f1407 0x43403080f501f2))) (q (q (w 0x7d410582730e1a 0xacc16182bf0352 0x18bc08e82a303ce 0x17042e9864b0b7e) (w 0x6a2502c7ed0c9a 0x48c0ae818b041e 0x13422e87770e1a 0x30428a804300a2)) (q (w 0x1fb416b811d074e 0x8f44ea8776940f 0x28405f878d130e 0x14842ad8a07012a) (w 0x54408e8a050b3e 0x19242de86930cc6 0x109c32685c10ba6 0x192c2df8687088a))))) (q (q (q (q (w 0x28043f6838311ba 0x120c01f87f70e56 0x1a1c22284270916 0xe0c46e864b0b7e) (w 0x9244e749d585e2 0x280604a80a10f1e 0xa8c086807b0211 0x146402681db0e1e)) (q (w 0x24c450083a70182 0x1fc4396877902ba 0x109c4c489d50b42 0x198c34385d3088a) (w 0x19342de85bf0b82 0xe0c46e86490c96 0x47417882c905ae 0x26dc17b803f02a2))) (q (q (w 0x270c1f683fb13ae 0x11b20edc48b0906 0x5c419681a9099e 0x165c0b185590ab6) (w 0x15044b883c503ce 0xfc08e82c90a7e 0x11bc1a485ba936f 0x4740b8817508da)) (q (w 0xbb401585ba9387 0x16ee236846f0692 0x4ec00a89e30351 0x15141e185bb0282) (w 0x26243bb815d1386 0xb243f687f7136e 0xfc0a8811d05e2 0xbdc244848b0906)))) (q (q (q (w 0x6a41cd892693ab 0x249e0a0813b002a 0x1cb44ebc3fb114d 0xbc294826d01ee) (w 0xcb417683990066 0x132c1678a010352 0x15e42bb856f099a 0x574493846d08de)) (q (w 0x1fc41c189890ef2 0x47417882c90b42 0x1224241803f02a2 0xe7c0ed89d505ee) (w 0x28061c188a693c7 0x2841678a0587f6 0x230c3c7846f0e5a 0x4740ae88b102e2))) (q (q (w 0x2622503c7f10a82 0x1b842e74a0985e2 0x266c3bc4a0b8c16 0x27544f1896f140e) (w 0x122c24182c903b6 0x76e17b839f0912 0x160c11a81c1028d 0x11ac01a82ed068e)) (q (w 0x25060b8894093ab 0x11844f1c8050c91 0x275626589d4940f 0x1bec10583891011) (w 0xa416b80831312 0x52c4de81e903c2 0x13441a783430352 0x48c0a8811d0972)))))))) (q (q (q (q (q (q (q (w 0x26f2404c557096e 0x283617883ed13fa 0x8d611a81c10291 0x27544048a0d0b06) (w 0x14a42aa84b7065a 0x47417882c91282 0x15040b8839f02a2 0x1224241853f0786)) (q (w 0x81c4a2480985ee 0x2756462822a928b 0x222507c60b0cc6 0x15c0414a11821a) (w 0x284e01a833f0696 0x1fc1fd810d0e29 0x26f4014802d13fa 0x1bec509846b0296))) (q (q (w 0x78450488e30416 0xcb40b1819703d2 0xb2429484b70aaa 0x1224241803f023a) (w 0x14ec06781db05ee 0x54440481711282 0x28342c0402d85e2 0x5401a846b046a)) (q (w 0xb24016851f0736 0x1224241803f023a 0x2372016c15102e2 0x26f41c182d7140e) (w 0x14342e286c2846b 0x132c11a45c58c6a 0x15bc2948399065a 0x250401684b10972)))) (q (q (q (w 0x54417882c902e2 0x202409182f70912 0x54064810e805b 0x8f211ac0351426) (w 0x11ac0a581490062 0xcb4084810b046a 0x14a42b785730aaa 0x24bc38a41498ee6)) (q (w 0x111c10583fb0df6 0x171c31586830586 0x52410882470c2a 0x7a40f381e10556) (w 0x54408e8163032e 0x15e01480568293 0x54417889890291 0x15141e18383078a))) (q (q (w 0x33c0ed8809005a 0xfc241848905ee 0x70411e41498592 0x86c49281a88297) (w 0x23345074235826e 0x2392404c0a1125a 0x1854349845d0a2e 0x191c32485c70b7a)) (q (w 0xaac404469391ba 0x2392349c6930f06 0x261410989dd109e 0x1a4e1c181510d26) (w 0xc8425882ed08d5 0x12dc2944809924e 0x2024349821b046a 0x47417882c9002a))))) (q (q (q (q (w 0xe7c2448483007e 0x1a4a404c15d0246 0x524404813d0282 0x48c01685450786) (w 0x33c0ed848305e2 0x526050822a805b 0x8ec349c5730a51 0x213e139886c9013)) (q (w 0x54443748cd82a2 0x7d4013818a91c7 0xb2446688e3139e 0x86c00a803f023a) (w 0x47416488090422 0x1ec13448cd807e 0x238e35f864c80f7 0x43403d49258ba6))) (q (q (w 0x1e403b818a80f7 0xb3c237872080ef 0x2374223830b07f6 0x17442df86870706) (w 0x1e62e985c10c9a 0x3022e0c0a11351 0x41203cc5c100f2 0x155c294826d04ce)) (q (w 0x10c0c5820f0352 0x1cc03d807700f2 0x474164803f0b0a 0x246c294407385e2) (w 0x24410f40778aae 0x237410989ca8123 0x193638286fd0706 0x193410780650395)))) (q (q (q (w 0x15cc2aa846d065a 0x42c04885290ade 0x1cc03b82b70352 0x2334164858502a2) (w 0x6a2032c2f1023a 0x13341f5852904da 0x11b419685770ade 0x57403240739252)) (q (w 0x1c9a032c4830912 0x21b413f8091132e 0x1c2415b85290426 0x1940d384b70f12) (w 0x574466858502a2 0x19608e84830912 0x1de3c4821310dd 0x1e0c2df864b11b9))) (q (q (w 0x21bc16182130c5e 0x249406045bf8556 0x1dc03985be8c9b 0x2334032820b0712) (w 0xb242a283c50786 0xfc0a8811d05e2 0x120c0ae82f70912 0x17844fd813280cb)) (q (w 0x44c00085a90b56 0x171c30486470292 0x24b44378615040a 0x2ea039c2ab0426) (w 0x16141cf803700f6 0xb2401f811d002a 0xfec38b40778f12 0x2243c1810d13fa)))))) (q (q (q (q (q (w 0x17c03b833f05d2 0xfc08e801505e2 0x248c2df405f8592 0xe0c02f86fd0416) (w 0xbc40398789065a 0x47400a801702a2 0xe6c1cc82c9007e 0xbdc24484830792)) (q (w 0x219a02fc15d02ce 0x185437588e50a26 0x111434180778b8e 0x5442dfc3830177) (w 0x92429d805f084e 0xb4032817302ea 0x1c5a02fc0cf03b6 0x1ca032c9c113ae))) (q (q (w 0x17040328079008e 0x84c42740658706 0x12c425b87890afa 0x17c45880651186) (w 0xbc4164816702ba 0x12242418151023a 0xb406781db05ee 0x42408686fa80bf)) (q (w 0x196109886f0416 0x904105821110dd 0x42c08680e10df6 0x1943b182990212) (w 0xea2032c2f11312 0x1a1416785bd0cc6 0x26c4ff844708de 0xe0c4c4871507f6)))) (q (q (q (w 0x1e631782c280e7 0x192384c0cb04e1 0x7a40f380bb084e 0x474178807302c6) (w 0x1224241803f02a2 0xb406781db0706 0x13437d402d80be 0x19344ec405f80a2)) (q (w 0x1fe4223406580a2 0x206a427c0c100e7 0x11b2466c5b10b5e 0x204c060491b899a) (w 0x2072409c0a1125a 0x144c2c6481d824e 0x24a642985ce924f 0x2497c3f70745))) (q (q (w 0x250a2d4c5ab0b52 0x4a440e49418492 0x9d40fe8900903b 0x21b4437804704fa) (w 0x1e34409c2131026 0xaac2a087770492 0x54417885a31312 0x1d6c3f585850906)) (q (w 0xb6067802d03b6 0xe92067c62d0589 0xf4c2a241db87f6 0x265e35f85f49287) (w 0xb43df49a98ba6 0x27061fd8442937b 0x25fa4e5c6130291 0x151c4fa497f896e))))) (q (q (q (q (w 0x1b7c34585690886 0x18b431985bd0b86 0x45c0a449d7858a 0x9244a149f58226) (w 0x26cc3bf839f0906 0x3024a1c02d137a 0xb3c4dc481b9036 0x198c36f83a90aca)) (q (w 0x16bc40d85cf0b7a 0x9e40ca85ff0b62 0x168c10389d7050a 0x16be3dc873f07f2) (w 0x16c62de8427127d 0xe943e086630b3e 0x16bc28885470a92 0x1da40e681e707f2))) (q (q (w 0xfc08e894302c6 0xfa4244848b0906 0x58a2d7c02d137a 0x24f22ffc11d13a2) (w 0x15a43da84b90a22 0x1b7c33188d70ada 0xa1413c89009037 0x1cfc1fc881b11af)) (q (w 0x235c46d481b8f72 0x1da440d85bd0c5a 0x1c742ff81cd02ba 0x16bc04a809f0136) (w 0x1ee43dd89b30efe 0x120c01f82c90e7e 0x16be4de802d0912 0x1742409c2ab1025)))) (q (q (q (w 0x206e31785d18da2 0x1cfc3dc88130f81 0x111a409c5a102a2 0x18b434282c309fe) (w 0xe942c586630b7a 0x54415588e50a26 0x16bc01685a10f82 0x1bac30a809b07f6)) (q (w 0x198c28c88e48cc7 0xb42d087c102a2 0x111a331c6150b5e 0x235e06083a9060e) (w 0x171c2e686610d06 0x198e1fd809b0cc6 0x1c7414c89411315 0xb24409877f0cc6))) (q (q (w 0xfc0a8811d05e2 0x16622d7c02d0b5e 0x4744be46638aa6 0x120c2d7894e9027) (w 0xbfa016c39f005a 0xbdc4c545af8592 0x1d9a49fc2f1127b 0x16bc4b989439312)) (q (w 0xfc0a882f1127e 0x24fe0ae8483005a 0x253e0608a0b0455 0x2744bec0470181) (w 0x21b413f871a9373 0x25bc10988c30f62 0x1eac1e9877d05ee 0x122c0a8811d0592))))))) (q (q (q (q (q (q (w 0x924016853f127e 0x1c72461c4830a82 0x82c13f870112ee 0x23f43e0886f10da) (w 0xdb41b083690426 0x230c1e885af0efe 0x14fc245803f02a2 0x15040ba81730492)) (q (w 0xf444c541738906 0x5441788173133a 0x5ce241853f005a 0x5ac15782011039) (w 0x18542fb824702da 0x191c32785c70b86 0x1f04109805113b2 0x1cfc3dc87690efe))) (q (q (w 0x24cc197838a82eb 0x109c214866d081e 0x17ec05d84470b56 0x65437f83830d06) (w 0x82c0fe85c70e36 0x185413e827f04ea 0x91c436886f05ee 0xaac109815d0f42)) (q (w 0x54408e82c90496 0x1ea439d8561007e 0x5cc2d087b10f56 0x250a2d5c02d0efa) (w 0x54417885ab0492 0x9dc44345ab805a 0x9cc4a0871b10f2 0xafc223820503fa)))) (q (q (q (w 0x1cec31586830586 0x4f400a481d8f52 0x23941088809046a 0x10ac40e85c70c2a) (w 0xe0c3b380bb02ba 0xaac3d083c31312 0x54408e82f10592 0x1ec43d58489007e)) (q (w 0x151401681730b42 0x1ea05dc4830b56 0x1c6c3b386ff02ba 0xf1413f82070416) (w 0x1e84436886f05ee 0x151405d877d0426 0xb243d587b10b56 0xb4241803f02a2))) (q (q (w 0x9a203dc1730b42 0x82c38e8701021a 0x21b4437815d04fe 0x1dfc1b6821302ea) (w 0x54417882c905fe 0xf2205dc427007e 0x8d61e881758726 0x2ee21385a10176)) (q (w 0x16fa2d5c4ff0889 0x5cc03d81510176 0xe0c43184448177 0x16fe04c827f0426) (w 0xbdc1e888f30e5a 0x1f022e3c7f10f82 0x171c404c427046a 0x2ec2d0878f00f6))))) (q (q (q (q (w 0x24244e740bb82e6 0x5ce08e815d0492 0xeec1a384130659 0xbfc1e88393077a) (w 0xbc43b9893d0592 0x47401f888502a2 0xf443dd45c78592 0x9240b9881d8a8a)) (q (w 0x2ec442899b0b8e 0xfc08e82c900f6 0xac00a407b8906 0x62c293821b077e) (w 0x273c09b81bd047e 0xe5c00a40bb910a 0x221411f8529027a 0x17fc21280bb123e))) (q (q (w 0xbfc18d8325064e 0x273c2a2887107a2 0x1224241815d0492 0xb2408e803f110a) (w 0x5ce08e81628177 0xf443b445c7807e 0x1ec05d84830a8a 0x84443687788bff)) (q (w 0xcb41f285290b3e 0xef438a8347050e 0xe4c41188c90776 0x54408e82c905ee) (w 0x1dcc244848b007e 0x14ec0b181e70ed2 0x22143bb83e90bfe 0x2ec164811d007e)))) (q (q (q (w 0xbac23745ff80f6 0x17fe4cd85fe9047 0x218e2a482ab11cd 0x170e2e1868b12cd) (w 0x27b42cf48718c66 0xafc15187a1078a 0x151443187b110e2 0xa1c4cd87670492)) (q (w 0x1ebc24584830802 0x21e603d802d0bfe 0x4740ae828f1281 0x21e438d8943110f) (w 0xfc0a882f10592 0x17fe01685ff0f56 0x21e62de86df0ac9 0x302461c2810acd))) (q (q (w 0x4a40b548c9813a 0x16ec4e189349267 0x1eac01f811d0592 0x167c15188de926b) (w 0x19da46fc5470876 0xd7c2178195108e 0x111c28182a507b6 0x1a1435c82bf088a)) (q (w 0x7f436f85bd0c5a 0x237c4c08567040a 0x1ea439d87b10502 0x1e9425d89830f42) (w 0x1d9c0ae8383126a 0xfa43d082f71336 0x120c0a887af0efa 0x1ec01684890916)))))) (q (q (q (q (q (w 0x109c1e448478bfe 0x3ca49ac44311bf 0xfc2d7493d8192 0x1ec2c285a2927f) (w 0x250e03080849283 0x1b7c11485130ad1 0x1a1436fc5bd0c16 0xa8c31682be92ef)) (q (w 0x151c305859f0b7a 0x26414088d30452 0x26042d8860a9303 0x100404c82810452) (w 0x24fc1e888f28b63 0x2ac17783bc91e7 0x5c410f846d000a 0xf441c985450a52))) (q (q (w 0xfc08e82c905fe 0xc8425884b702c6 0x47447981a3034e 0x24fe2448483007e) (w 0x57432d85b712fd 0x1cfc3dc898b0632 0x151c47483fd07e2 0xa8c15482a50b3e)) (q (w 0x54408e82f112ea 0xbdc1a982810916 0x1ec49f85a306d2 0x212a2dbc8470bfe) (w 0x1cb438e884b87a2 0x16de2db8941108e 0x1a141e883931269 0x8a430585bd0f82)))) (q (q (q (w 0x16dc04c84010b62 0x2504423848b0502 0x237c2df45b18426 0xf441c988f30e56) (w 0x1ec3f6884705ee 0x16c603d85b10f7e 0x3e4079805b1151 0x157a2dbc3b50762)) (q (w 0xfb44b345bd859e 0x182e086870e8b7f 0x24a454c095077d 0xacc2cf48df8192) (w 0x17fc2d8877e91d3 0xfa43df493585ee 0xfa603d82f7126a 0x24d6164897305fd))) (q (q (w 0x213249fc9990d1d 0x10041e8828710c6 0x1e2447987170f1a 0x1ec16482ff0b62) (w 0xfa449a802d0bfe 0xb601f8483108e 0xe2a03dc859088d 0xfa6043807f068a)) (q (w 0x16c630a86ed0bdd 0x89a2ffc08b0205 0x9b4294461590be 0x20ec33b426f84de) (w 0x211e217883b8632 0x23a2131c263053d 0x18cc162429f8ab6 0x1a2e223868b0d1a))))) (q (q (q (q (w 0x25ea426c54910cd 0x4740b181e712e2 0x1eca42cc03f0592 0x23442b3485f805a) (w 0x84c050828111a3 0x1e8c3e687c30976 0x12dc2a389b70f02 0x25bc4b9843b0b2e)) (q (w 0x2164458885f05ee 0xb424584890906 0x30242cc02d0f9e 0x5b42fa86bf0ba6) (w 0x159c28883a68beb 0x24d61a4846c91d3 0x264c186494188de 0x25be02882d702da))) (q (q (w 0x1eca4b8c02d0f9d 0x1e8a4bdc02d05ee 0x264050871f11e6 0x8a2479c02d0f92) (w 0xa0410988f31156 0x16843e6897b040e 0x22ae016885912e2 0x15e02b834f0105)) (q (w 0xe1c237846b0e06 0xc3418782cf06ea 0x1f0c2fb868d0c9e 0x15644b7816d065a) (w 0xf442cf87a300a2 0x1f2416482f1078a 0x120c16482ff02ce 0x25ec103848b0912)))) (q (q (q (w 0x58c0f381e903c2 0xfc08e816702a2 0x11aa17fc02d12e2 0x15e481846f00ae) (w 0x22144b7c3930779 0x15c3e182d70f46 0xb3c1ba83870e06 0x1a34327830d061e)) (q (w 0x217c028816d0bee 0x120c16482f105fe 0x78410387c90912 0x5442d0816303d2) (w 0x1e0401f811d02ce 0xb442c89711156 0x58e14382c480af 0x12ec16b86650751))) (q (q (w 0x1f0c04d8407078a 0x277c3d1871f0a8a 0x54405d88870492 0x1224241803f0592) (w 0x16843e687c90916 0x25c442f80570ed6 0x23a205dc02d10b2 0x16ea0f4c4bb05ae)) (q (w 0x1e8c0f487c313ca 0x212c2d087cd0f92 0x19a401f82c9023a 0x1844368868d0dc6) (w 0x84c47982290c1a 0x120c05d87810502 0x5742d087cd0912 0x217c17b80570ed6))))))))) (q (q (q (q (q (q (q (q (w 0x15e016885912e2 0x116a05dc6ed0d21 0xf442a241e98a2e 0xdd602885f485ff) (w 0x5b2241c2f707a5 0x231c282448980a2 0x17d61c3830e8b77 0xe92306c4d90b11)) (q (w 0x2ec3754665880e 0x19a636886f08177 0x1bae24b844d0921 0x1a5242cc06101f1) (w 0x21441d3485f912e 0x1a34352488585ae 0x22ae1678470910f 0x90a443c8870c9d))) (q (q (w 0xdac27c48c78246 0x23ce36886ba91d3 0x11e24b8c8070a09 0x1b4434a497b8a1e) (w 0x228e45184588d2b 0x1a8a334c6690d41 0x12ec2b346a38d7e 0x262617884949303)) (q (w 0x1a5a183c30708c1 0xfb41e046978d7e 0x266624b85449317 0x1434325c8f30c95) (w 0x225c36748f38622 0x90a367c52d0ad2 0x231a44bc0270052 0x32c07948c7812a)))) (q (q (q (w 0x267626c87a69337 0x124244dc1e31135 0x193c18749b78076 0x149411d464f8d1a) (w 0x270e1678310937b 0x8fa4e7c3870621 0xd3c03449d18a4a 0xd461a8800093af)) (q (w 0xc424ecc1bf08e1 0x82438749df809e 0x27b6036810893cb 0x163a4fdc1a10541) (w 0x112c23d49ff90d6 0x52e0a5823e940f 0x167a504c4d90a09 0x18dc31a4a0d89ae))) (q (q (w 0x1432160c2c10c6b 0x15242b44a0f870e 0x2856334858e9427 0x1992350c6d10d41) (w 0x6fc23646658146 0x285e2a4858a8da3 0x166a50cc51d08e1 0x286e4bf81a90566)) (q (w 0x87a50ec2d70fb1 0x12cc27b421f823e 0x13d625984f489ef 0x113a180c2c90601) (w 0xb1c176444f859a 0xbbe16382ee85db 0x13e20b2c11d02c9 0x12c426944f98966))))) (q (q (q (q (w 0x135625884d489a7 0x5320a3c11b028d 0x46c0a7414d8236 0x20c608e8830829f) (w 0x226a048c26d0121 0x12cc474426d8236 0x132625484c89137 0x4c20acc11502b1)) (q (w 0x12ac27541318226 0x4ce089813289d7 0x241209ac1130269 0xb1c2db48e98962) (w 0x16d62da80008b6f 0x22d6c5ad0001 0x17ec0ca40018b66 0x17ee2fe81948b67))) (q (q (w 0x77a0cac6010329 0x188412e41df8c0e 0x17f6329831884bb 0xc62300c6550631) (w 0x196c18c46078cb2 0xc6632e83188c43 0x146a1c8c65f0721 0x1bb412e451b8d8e)) (q (w 0x146e370851a84bb 0x17520efc6bf03bd 0x18dc2ef45d58d1a 0x16ce36c85b28bbf) (w 0x16b22fec6d90bf9 0x1b6c2fd45ad8db6 0x180636d86008bf7 0x17a22f1c6c90bc5)))) (q (q (q (w 0x1b2431f45e98d92 0x18fe35886ae8c6f 0x2320c6b10c81 0x1ac40ca40018d62) (w 0x181e3588606832b 0x190a31dc67f0c75 0x19fc33946438cfe 0x195633f867c8ca7)) (q (w 0x18822dac67f0b69 0x18a42f646218cfe 0xc8e19180148bdb 0x52165c2cb0029) (w 0x1cdc00a42c7858e 0xb2616480148c53 0x52166c2cd0029 0xca400a431d863a))) (q (q (w 0x19663b280148653 0x5232dc7970029 0x1e7400a465d8f22 0x19ce3cf80148cbf) (w 0x5233ec7930029 0x1e5400a467f8f32 0x1abe3bd80148d1b 0xcb200ac7190029)) (q (w 0x1ce419640138026 0x26004832c8d63 0x1ac2007c00f0659 0x484227432d8eaa) (w 0x24608f8090889f 0xb32314c1110c51 0x1cc432c42cd8242 0x196e3a4865a8cb3)))))) (q (q (q (q (q (w 0x197a32ec73d0cb9 0x1d84339465f8eba 0x19f63a0867c8ce7 0x1a3233fc74d0cfd) (w 0x1cd4357468d8e8a 0x5638980148d5f 0x16da2dcc49d0b71 0x12e423845b7821a)) (q (w 0x1afe45d82c48d63 0x1e6a363c2151201 0x1fa4004800f0026 0x18b4402845a8d93) (w 0x12ec4cf82c50a1e 0x222411446d98252 0xafa36dc2130a5e 0x283a370c5311172))) (q (q (w 0x1e12376c20b0976 0xb5c3ed471389b2 0x1cde10588bc8e33 0x1b6239cc2cf077d) (w 0x219a36cc2070502 0xbc44ed47558aa2 0x78c0f6807e8ecb 0x1dee21d88fc83db)) (q (w 0xea23c8c38f11fd 0xe0c18847938136 0x1e5e1fc89668f2b 0x1e661fd809b114d) (w 0xea23cec96b0ad9 0x26c3cfc0c11252 0x278418848b987f6 0x241615489009177)))) (q (q (q (w 0x24a625e838113e5 0x90c4b5c12308b9 0xea41d180950a2a 0x27860e184d2933f) (w 0x267e4298805133d 0x8a2507c427079d 0x287e44e8853118a 0x166a510c3d10a85)) (q (w 0x135c2824a238aa6 0x219433184b9144b 0xa8c13982ab0f62 0x18d410382c3058a) (w 0x14d436986bd0dae 0x3040228904944f 0x26d2482c7a90e76 0x25b4311828d012e))) (q (q (w 0x141425f89050b66 0xaa421d859f09ae 0xb1415182530aa6 0x88410382c30b4a) (w 0x289c3d4873b0ac2 0x1b5c2eb86350f4a 0x1eb429a86d30d7a 0x22fe21488be8c47)) (q (w 0x24161bd83810631 0x1602513c0a90cb9 0x12f42814a298a42 0x28b60aa8a069457) (w 0x28be22388750a19 0x8643844a318706 0x28d6122816c9467 0x28de28585870889))))) (q (q (q (q (w 0x1e8251cc167049d 0x12ac28246238c46 0x44c0b44a3b8952 0xe6448e4a3d822a) (w 0x1b0a48ec5550866 0xe6c0494a3f8bae 0x290605480c90436 0x28da51ac5f91469)) (q (w 0x132251bc68f0d86 0xe8a354c6210d52 0x5bc09584570f22 0x30404f83509487) (w 0x291e0228350948b 0x10ac18c4a45948a 0x2926223844507ee 0x110a525ca45120a))) (q (q (w 0xfbc21488bf107e 0x12f426f8318949b 0x1a2435e850d0a16 0x292e5228a4b120a) (w 0x291c0b7812b06a1 0x14d44cb86d2948f 0x29461f783a2949f 0xfbc529c4290885)) (q (w 0x295e21d8a2294ab 0x111c28683ed1169 0x209c40183a4916b 0x110c342868310a6) (w 0x296e21886c894b3 0x167a52ec4d70a15 0x154c5184a5f8876 0x1b4c35e86d510ae)))) (q (q (q (w 0xe0c45a4a618a6a 0x1b5442b86d30d7a 0x22d653085a50a6a 0x1b0c530c0511469) (w 0x10ec2cf84d70a16 0x28ba531c5530546 0x18c431986bd10ae 0x154c1c18a630586)) (q (w 0x18bc2e88a4a94c7 0x1fd415582c3149a 0x1f5c3f3875714c6 0xa340ca86269497) (w 0x189e0358108832b 0x1ef2494c3f71251 0x188e31188b51496 0x294a2e5c0010b95))) (q (q (w 0xd2c0344a4b87e6 0x294e01a82ee80d3 0xefc29083490482 0x1074059857f0b06) (w 0x23344b64a638726 0x299615488cd946a 0xb1414182c3054a 0x299e2fc8a3d0c6a)) (q (w 0x11f2529c34914a5 0x17e45234a6982aa 0x1d94252848c948f 0xc6428e8a470ca2) (w 0x1d5c0b38a4b145e 0x1f5c28684bd0fce 0x13643f084df09ae 0xabc46647658a16))))))) (q (q (q (q (q (q (w 0x23365238318855f 0x1a0c41382af117e 0x138426f87650d1e 0x143428584bf097a) (w 0xabe3eb87e70eae 0x11141ff842b1199 0x1b0442b8a4b088e 0x1d5c1c182af0d86)) (q (w 0x298a157c7d70fce 0x1fd415787290b4a 0x1d9605983ba855f 0xd342bf48cd883a) (w 0x298e3258310948f 0xefc25c82cf11e5 0x29ae20e80b30b02 0x28ba533c7e714cd))) (q (q (w 0x1ca4533868f0d86 0x154c028838314d6 0xeea157c393055e 0x10cc3644a67816a) (w 0x29b61e48a6b8872 0x188c45a82af0f79 0x112c26c8478855f 0x22d61bd84468c47)) (q (w 0x29be0b784570a19 0x29c602883830622 0x29ce15782730d7d 0x23dc35e8a710fad) (w 0xb1431786310be6 0xabe157827314e6 0x91a539c05b0111 0xb5c1884a758a26)))) (q (q (q (w 0x3c3394a7780a2 0x140a53cc7f10012 0x29f64328a7b8972 0x29fe035806100fd) (w 0x140a540c381088d 0x1d1a541c4a90956 0x2a16089811908b6 0x2432543c35f0a05)) (q (w 0x30422382cf012a 0x243602883830622 0xaba544c8270b99 0xfe422342af840e) (w 0x12bc2b387ea9517 0x15244c04a8d8952 0x95c3028904951f 0x15b42b284470a96))) (q (q (w 0x54c10b86029523 0x115c22981690a36 0xf7c02283a30b6a 0xdec4828a43071e) (w 0x28f44298443088e 0x11121efc4bf1252 0x241418c850b06be 0xf7c51244539476)) (q (w 0x114c21d83ef0b3a 0xa8c1558a450fee 0x18d43ec82c31252 0x1b3436a88570bae) (w 0x28ec36b85f9147a 0xf7e29a86d30d7a 0xb0c13c828514c9 0x28f431a83df058a))))) (q (q (q (q (w 0x1af451d86d70bf2 0x114a1efc5350da6 0x7743028a9107e2 0x141413c82850702) (w 0x12ec16282c30a1a 0x169c1ef87af0f4a 0x18d41038a3d1476 0x215c40a86d70bf2)) (q (w 0x1b3436986bd0daa 0xbba1efc2af0a6a 0x3e41df834b005e 0x12bc2b244538166) (w 0x1b544c88a708a37 0x1b4c35e86d70bf2 0x15342b449298a6a 0xf7c1c9890c944b))) (q (q (w 0x215c4c886d70bae 0x24a21efc5350daa 0xf7e1ef87b5040e 0x1f5c25d838313e5) (w 0x81c15783df0fe6 0x1441c188f2921b 0xe4c05983bf059e 0xfe420087ad0e52)) (q (w 0x12ec103890d07da 0xf7c3eb87bd0fe6 0x74c2c542af855e 0x12ac2c543df83a2) (w 0x25406048f3895e 0x24a61278242921b 0x7440e78a7507bd 0x2916256845a9487)))) (q (q (q (w 0x47425981eb1211 0x146e254851a94cb 0x2a4608a811302d5 0x24ea549c1af0ad9) (w 0x289254ac4c505ba 0x1445484a9784f2 0x2a6e4f485649533 0x281a053c5cb014d)) (q (w 0x3022e5c1d3039e 0x2a7e0228a9d813e 0x116c550c6970da5 0x1e42551c44b0a66) (w 0x2a961d283a905ba 0x2a9e1ad835f08f1 0x166a554c5d70dad 0x10ec3fb4aab8876))) (q (q (w 0x2abe2258458955b 0x15fa558c3770cad 0x211a559c2410a42 0xcec22c4ab587b6) (w 0x2ae61c983be956f 0xa8c55dc273057d 0x29162548a44957b 0x2afe26381af0acd)) (q (w 0x1ce2560c2a7057d 0x159a39cc3930166 0xd416349e993d2 0x2b161c283109587) (w 0x131e2638917157d 0x196a55fc02102d5 0x2b1e0048013001e 0x166a549c1b11525)))))) (q (q (q (q (q (w 0xb3c55c4ac98b4e 0x4ac022816e9597 0x3044d4816e959b 0x2b3e4c886d49353) (w 0xefa527ca4f02dd 0x2b0a568c3930166 0x109c1e64ac38236 0xcc419a893a95a7)) (q (w 0x2b4e1788ad295ab 0x163256bc5470b3d 0x12b422c4ad98856 0x15442c544ad8952) (w 0x14cc35186d295b7 0xbd431b865695bb 0x2b0613c8ac095bf 0x2b860fb81ff0c05))) (q (q (w 0x4c004800f0cf9 0x23e41884ae38f76 0x4344f648f9888a 0x2b9631a8ac093db) (w 0x23ae16188eb02d9 0xafa530ca610585 0xe4c1e74ae78c6a 0x175c4868ab895d3)) (q (w 0x111447c868f059e 0x2bae1c783a2921b 0x163a40dc81b0181 0x27fc1614aed904e) (w 0x107c20b86c893ff 0x2bc62ab858095df 0x5aa579c2db0619 0x217c22c4af582aa)))) (q (q (q (w 0x2bde4cf868490bf 0xbba57cc2f10799 0x2bee1dd83bd068e 0xf3a57ec005015a) (w 0xb3c1864aff8736 0x214642883a29603 0xd1c581c00905dd 0x239a582c3bb077a)) (q (w 0xafa473c401050e 0x10a4310495f92be 0x10a432b4b078856 0x26c52c4b098856) (w 0xf6c2174b0b87f6 0x2c3642983a6885f 0x29e2528c38f14a1 0x259253cc7f10026))) (q (q (w 0x1a0a587c66711c6 0x10ec3d84b1195da 0xe4c1e883ba9627 0x2c5e17883ca962b) (w 0x2c6641384d70b1d 0x288a58dc5a110c9 0xfb449d4b1d8b42 0x154c58d857f0972)) (q (w 0x2c8625d850c963f 0x28d458e86c30f5e 0x1af45384b238546 0x18bc31885f311ee) (w 0xaac59187b094e3 0x81c3d28a710586 0x28d41614b238706 0x29dc5388651164b))))) (q (q (q (q (w 0x1f62593c383040e 0x28d458e868f0f2e 0x2ca659382070546 0x30418883a112cd) (w 0x18cc2e888f710ae 0x1f6a595c3830c5e 0x2cac16182ab1652 0x8d41038b23164e)) (q (w 0x2c92591c051055e 0x11143478b258c6a 0x109c1c18b27840e 0xe2a591c0511646) (w 0xfe42214b2986c2 0x12dc2cb87f09657 0x47c08d823a965b 0x2cb62598b2c965f))) (q (q (w 0xbd205cc0e90171 0xbc41e740e98c7a 0x3043fc84449663 0xf3c29184909667) (w 0x271e1fc89c6966b 0x2cde05980b50029 0xb2259cc80508b1 0x152c2b24b3b815a)) (q (w 0x130c4f582c4967b 0x10e41e349eb850a 0x2cde0568b36967f 0x124424681eb02e5) (w 0x2d0e2e880789683 0xb0a227c4b5089d 0x5544754b458c56 0x110c42a83a4968f)))) (q (q (q (w 0x2d260f784f690ab 0x2c6a5a5ca2311fa 0x232c1614a47948e 0xe6c16548cb8a92) (w 0x110c41f8588969b 0x2d4603180f8969f 0x12ec2868a350d85 0x16725a9c5a10f7e)) (q (w 0x28d421386c314ba 0xb0c1518b53164e 0xabc1c1820714e2 0xabe59187b500a2) (w 0x1f041038a711241 0xabe59187b5055e 0xbd252ec06b00fd 0x1345624a718c8a))) (q (q (w 0xc241ad8444958b 0x21f42214b2386ee 0x21f643e844696a7 0x224035805b0cfd) (w 0x2d560868a41010e 0x11622e5c5cb0585 0xbba262c2d3098a 0xbd41844b578692)) (q (w 0x2d6e553844496b3 0x6125aec0430309 0x55c12348319062 0xd5423c4b5f8552) (w 0x2d6e5ad8b6186b2 0xf1a101c2030589 0x6d40984b638862 0x2d9e366853096cb)))))))) (q (q (q (q (q (q (q (w 0x2da6170809f0751 0x12345b5c057091d 0xdac1804b6d8b0a 0x215c36a4b6f8902) (w 0x2dce15582be96e3 0x2dd626c85491055 0x16ee25d85490b75 0x298e1c38a630dd9)) (q (w 0x165a5bbc4bb13d1 0xb5c1864b7996de 0x26de01c89b696f7 0xa0425d885f0ad9) (w 0x2df625c845890bf 0xe0c2968b710889 0x2dfe1c4850c96e3 0x2e06105838913e5))) (q (q (w 0xc025c1c4db0c41 0x2e161e583c906d2 0xbcc23c4b878736 0x13642c74b8989b6) (w 0x142c4f884469717 0x2e3e16b88a6971b 0x16024a9c9530ad9 0x1a7423f4b91899a)) (q (w 0x1234016848e9727 0x2e5e226846c972b 0x2e6624b844d08d5 0x1e4a5cdc3930795) (w 0x11345ca479385ae 0x125c2a04b9d892e 0x2e8626f8588973f 0x108a4e2c44b1389)))) (q (q (q (w 0x21dc2814ba38636 0x2e9e16783b8974b 0x162a5d4c04d139d 0x24e41d34bab8cd2) (w 0x2eb6225845a9273 0x1e761fe84c10f39 0x2a4e1428a930589 0x2ebe2a488370b15)) (q (w 0x2ec61ed83dd0749 0x2ece08a8117048d 0x2ed629888110d95 0x8a25dbc44d0a51) (w 0xcc1dd4bb98426 0x214c1d14bbb8772 0x8f410d8ac2977b 0xea25dfc3bf0486))) (q (q (w 0x4225e0c09b07f6 0x1b325e1c59d03e2 0x1b3259cc5311672 0x8a25dec531177a) (w 0x2a8422e4bc58146 0x11a41df4aa18a66 0x2f2620e8580978f 0xf2a5e5c6130d35)) (q (w 0x11625e6c3c906d2 0x214c5e040bb8176 0x2f3e15582bf0c5a 0x2f461dd83470779) (w 0x2f4e307869708b9 0x14fa5eac2ab0b15 0x18d41614bd7892e 0x12225edc2ab17b3))))) (q (q (q (q (w 0x2f76161862f0be6 0xf325efc34909a5 0x201c2814be185f2 0x166a5f2c45917c7) (w 0x23925a4c5971692 0x2fa63538be78c3e 0xf3a5f5c2ab0b1d 0x147c2bf4bed85f2)) (q (w 0x2fc625c8bc897df 0xeea5f9c51f0791 0x72426a4bf5872e 0x2fe6226846e97ef) (w 0x20b2417c213105d 0xa144c6482d8516 0x82c1c3850a931b 0x2ff60e384d497f7))) (q (q (w 0x15125ffc3990791 0x23dc3174c018936 0x3016103850a9807 0x89a603c2810ad9) (w 0xcc1214c098502 0x11b449182ed0af2 0x92409f82ff08de 0x3036420858e9817)) (q (w 0x1112607c2730dc1 0xe644ca4c11884e 0x10962bb8424932b 0xc02609c5a10a85) (w 0x135c3314c15807e 0x30661da846e982f 0x197260dc281057d 0x1eac00780090026)))) (q (q (q (w 0x28ce1598a32983b 0xf341e482fd1699 0xbf40358868969b 0x307e0f284f890d3) (w 0x308609f82190475 0x308e19d83db0631 0x2ce2612c035028d 0x24c45784b398976)) (q (w 0x16845554af18352 0x27ba555c553056a 0x97c0d449ef87f2 0x309e2bf857b038e) (w 0x30a60468231043d 0x2d8a363c6c70451 0x83c0c24b638732 0x15b2615c0550272))) (q (q (w 0xdc427b4c2d836a 0x30b41134c2f83e2 0x30b640a889d0512 0x3022618c2d708b9) (w 0x2a62604c113022e 0x265c5484c338bf2 0x30de2d18540986b 0x1b5a61cc4d908f5)) (q (w 0x30c2619c52f1866 0x1c4261dc1190226 0x14d43ab4c3d87f6 0x310614386e0987f) (w 0x2aa62988aa90181 0x9e09e8027030d 0x45c08a8bb511c9 0x3c00986289887)))))) (q (q (q (q (q (w 0x1dec3af4c458012 0x1a7423d84d709b2 0x1d1c3a58c3b0d22 0x150439d849d0936) (w 0x46408a873f1442 0xa8c60b4c478492 0x23945d9847b0ebe 0x5ac2f788110d3a)) (q (w 0x45c08a874b00a2 0x311c39781190226 0x14461a861a982f 0x286c0a1891a986b) (w 0x23943af843b09de 0xabc2268b9d186a 0x44408b81150e7e 0x1d0c623872f0ea2))) (q (q (w 0x198c3af4c17982e 0x2ecc26b84d90546 0x1d2c408869d08f6 0xabc54884970bde) (w 0x1d0c08c811500a2 0x305e60b8c470e5e 0xe0c4c38ad3164d 0xa8c52b4c3580a2)) (q (w 0x4544724c479766 0x311c39f4c49822e 0x45c08a88e50ebe 0x305e60b8757176a) (w 0xfb425c82730b01 0xe24223850d0d7e 0x4dc48f4c478416 0x1d440888243047a)))) (q (q (q (w 0x6a40458270923f 0x4f409b82330c52 0x9a045c7510222 0xf3c31484810916) (w 0x22c11d85270436 0x14c4344027923e 0x22c48480268117 0x135c23d874b09de)) (q (w 0x45439f843b0b3e 0x1a7408c87510222 0x2a6439782a30d96 0x1b5c30f8bb30bf2) (w 0x1b4c35e8c470df2 0x1d5c29686d510ae 0x1d0c60b85530b42 0x14a424283ce804f))) (q (q (w 0xe940578c3c8467 0xe4c1cd873b0c52 0x2541188233071a 0xe6c31442718e86) (w 0x21a61208233027a 0x6a4240848b1855 0x86c10c83cf0c52 0x242413888690a4e)) (q (w 0x11ec3a584ef0116 0x1cfc21d859f09ae 0x1cbc62386f9004e 0x1af45d98a990546) (w 0x17e4429869d10ae 0x1b2c36a86d30c3e 0x1d5c29686d70d9a 0x44408a85530b42))))) (q (q (q (q (w 0x305c3a181190ea2 0x92454c872e804f 0x265c36585350eae 0x454472861b1022) (w 0x9c6013875f022e 0x239430d86a31871 0x120608c8117022a 0x18a6155861b1765)) (q (w 0x30ec4b383f70d51 0x1cbc24d82ff0e76 0xe0c2858503040e 0x163c45f842b0e7e) (w 0x187430f88570dee 0x18a434b86bd11ca 0x1d3c0c78117022a 0x63e15587430ac2))) (q (q (w 0x45447288111689 0x2a1427e82ab022e 0x1d0c0c784d7173a 0x1a6c30f8bb2831f) (w 0x1d5a0c7c2ab031e 0x12043a5818f1886 0x9e013875f04e2 0xbba0c7ca1508f5)) (q (w 0x242c28542718006 0x13f61c18207147a 0x30d2314c9970911 0x2be229ec1150a7a) (w 0x17bc34e847d0876 0x45410385a3147a 0x14f429f80270232 0x14f6124872f0e86)))) (q (q (q (w 0x1d7c26b84270b39 0x239423d8b2b0546 0x204434e88571766 0x14454885ef0bee) (w 0x14f429d83d10e76 0x1cbc08c8117022a 0x1d0c013875b0492 0x2e7426b84fc8a7b)) (q (w 0x1d0c157853d0e96 0x142a29ec2490e5e 0xe0c5f146f98706 0x44c3a384bb08b6) (w 0x1d3e013875b0232 0x140c3a584b9172d 0x1a2434e86bd08f6 0xfe41c189670d06))) (q (q (w 0x4fc24e82ff0e76 0x1d6c08c81150e9e 0x13f4397853d004e 0x1d3e1a482ec89fb) (w 0xbc42cf851f079d 0x1d2c151847d0876 0x187c34e8b9d1766 0x200434786830e8e)) (q (w 0xbfc39d83f912ce 0x1d6c08c8113022a 0x13f426b853d004e 0x159c21d8ad688fb) (w 0x2ecc28682a30572 0x1a5c30f86b90dca 0x12ec22d869b100a 0x44c24e87470706))))))) (q (q (q (q (q (q (w 0x135c013875b0232 0x2fca34dc47d09fa 0x10ec2ce859f0a6e 0x17bc4088bb30546) (w 0x1a6c3978207147a 0x1d0c27e84d708fa 0x14f42d1854288fb 0x1e5c39d44fd804e)) (q (w 0x9c3ad84fd07a2 0x1d7c472861d10ae 0x1d0c08a811708fa 0x13f61788a0e88fb) (w 0x1c4223ec47d0e7d 0xfb420083090e72 0xbc41eb89670706 0x166c28f83c9079e))) (q (q (w 0x2644013875b0b4e 0x1cfc21d86d510ae 0x1d7c5d982a30e86 0x1b5c23e861f1892) (w 0x9e23e87570a62 0x11f6247836b0b5d 0x9c399889d1811 0x1a6e3ab8b670a7b)) (q (w 0x8aa39cc88b13e9 0x134a3cbc5311112 0x2a02400c34f0392 0x45c3cb486987ee) (w 0x1e5e01387330226 0x222601389f50e65 0x185a485c51f077d 0x45c08a88e507c2)))) (q (q (q (w 0xf8601387330226 0x89a48fc41d0afd 0xccc2074a159116 0xcec199850c947b) (w 0xb3c04a83bc950b 0x28de51b82c29523 0x107458a809507c1 0x1d6c436827f0e22)) (q (w 0x4544a486170a7a 0x1cfc0138733022e 0xf84424875e87c3 0xf8639f83d10726) (w 0x295c5558553184d 0x44408a89490ebe 0x1cfc01387330ea2 0x16844a4875e8a7b))) (q (q (w 0xfb41fc875b0a7a 0x1ccc08a874312ce 0x20441f0873b004e 0x14f630888570c12) (w 0x14f41f088890e75 0x14f63a88c4487c3 0x24b2444c3e1187d 0xd41764a99976a)) (q (w 0x107439c873a95af 0x9c39983e10eae 0x45c1398a148e73 0x1ccc1f087570226) (w 0x13c42464b2b804e 0x132c0d4853d05ee 0x1d2c5958583099a 0x155c2aa875f0902))))) (q (q (q (q (w 0x1d44088851d0aa6 0x15fa088c7390e7e 0x44639c81111656 0xe4c1df82cf08bd) (w 0x284366873b100a 0x44c3cb8531012a 0xf843ab873f0232 0x160c25c80270e66)) (q (w 0x1ce408887471656 0x1c4404c87968223 0x1ccc1f087570222 0x1b344444111804e) (w 0x44c08b822b113a 0x1d1a22fc0270e66 0x2014397845d0932 0xb3c44486cd1866))) (q (q (w 0x1c4439d841d1572 0x117c04a80990142 0x1d5c39f81190226 0x444013873307c2) (w 0x10c421b853c8223 0x15fc4328597069a 0x89c23d827309ae 0x1b5c36586130d3a)) (q (w 0x4640898117022a 0x154c39f80270e66 0x1d7c1f087570a5e 0x1d6c088874b0902) (w 0x4441f0869a8223 0xc42088c3e10b4e 0x107455c82cf017e 0x25436a89910222)))) (q (q (q (w 0x1c4439f89f50e76 0x1b5c309822b0132 0x1ccc08981171112 0x9e3a18383004e) (w 0x308a088c34f17ed 0x100c54a41138952 0x45e0058b86822b 0x1aa208cc553148d)) (q (w 0x6b426343e18952 0x120610289ea88bf 0x2c7a263c49d1815 0xe5c57e453d8b42) (w 0x4662d081188d37 0x2e2354c33315a9 0xc6205cc0030016 0x16d2388c3ef07ee))) (q (q (w 0x2f1a397c027012e 0x15fc2c18ab30a3e 0x1cce0598299083a 0x160c28f8a53077d) (w 0x2cc14c88911566 0x200407c4739883a 0x1cfe097822a8e77 0x1d0e2aa84171121)) (q (w 0x60a3a3cbd30455 0x954123474b893a 0x24ac23d425384a6 0x1d460e981d104ab) (w 0x119e01a846705dd 0x1d5e1c184bb12a5 0x11623adc7d5158d 0x1d7e28a82d3097a)))))) (q (q (q (q (w 0x4d23cbc0b51675 0x16442944135835a 0x2226277859e8b23 0x23f2495c9171301) (w 0x76428549eb8b42 0x14445d049f5839e 0x142c0d883e0948f 0x21043064a538a06)) (q (w 0xe461ee8390958f 0x116c19c84bf10fd 0xe9a19cc02708ba 0xb0437442df85be) (w 0xf7610a880a8583 0x202e22283330885 0x24ee298893b0d99 0x22d4c0270b51))) (q (q (w 0x9c2d64001804e 0x1e4601387908b5b 0x26d21a8c02706a1 0x9c2da49b5804e) (w 0x180e01386028b6b 0x25b2302c0270c09 0x9c2d9496d804e 0x17ee01385fa8b67)) (q (w 0x21fa552c0271549 0x9c570487f804e 0x656013819495ab 0x29a47fc02711fd) (w 0x9c48040a7804e 0x9e01386c69203 0x2172363c37710fd 0x17ac0ac485d8706)))) (q (q (w 0x181c3384ae18b6a 0x258251eca3d15fb 0x4a43b44b1f8142 0x2b9c37b4b2b8f6a) (w 0x2cee2da85e495cf 0x3c3464b458266 0x2d9e3e480130012 0xafc16282a515a9)) (q (w 0x3dc07e80f8970f 0x624014818281fb 0x2e8604c871a972f 0x71c07c4bb38142) (w 0x4744e94bb58392 0xf325e3c49313a7 0x5e9cb4d0602 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284996),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,762603102947862041928107458564),(22,1121523314164293729),(43,1121523314164293758),(47,11275468809),(50,53331011903508),(52,887303695062114436),(57,154487894016080),(59,227057674731558),(60,28186230832),(61,176478126571600),(69,1040449722765156487),(72,12081062043),(83,378330957880664068),(92,995412076687171719),(93,1724938037689598020),(103,27917778992),(104,9224371956933029240979),(116,215511124787271),(126,8228238752157111845004),(136,16913375373),(137,1837528577726980174),(138,1878069770868924493),(139,126458334470291),(140,1148557009912176828),(152,10773132750418941878276),(153,10773348923201055662084),(154,10773348927599706152964),(163,810742502202318980),(164,1387155418031472676),(165,828761849185280148),(166,1026919682362613892),(167,1026919682631049348),(172,1324114368627277863),(177,175930249445405),(178,126455515504774),(185,95668787273862),(186,122060287959253),(199,38387453520385336395939878),(202,307041168527758110209454997532),(235,170427658133519),(237,12544222866021097381908),(239,128452426897000134244352014),(244,1603340847750209572),(246,7047444454062500708488),(257,175925887344657),(271,102266662445202),(274,1387141674136010772),(281,75566682310035130728202418),(282,136904097587413),(297,170428396429350),(298,13209264933140576059430),(301,18925707291),(302,124826092160020613624643610),(305,1135011022027194523),(308,1144036362821042318),(310,1053947328648847525),(311,124258908332187),(312,125358017388679),(327,8633927506343123763357),(335,140203706269883),(343,125356473065513),(349,169878707732528),(352,209461126332464),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(367,12544168821175965876229),(374,116561924366468),(375,125358017388676),(383,1121523864994226360),(384,126457663250566),(387,13134568224771730079753),(396,1837526928123871308),(398,923326993851793540),(401,932334193106534532),(404,986377388634980484),(406,119860593524899),(412,7220800292717316084018185115123748),(424,3350532),(442,26391030841364),(456,219908701585491),(494,1387155418501308469),(495,1720444884831576111),(496,37480722248671019093557292),(500,7600851279873414643848),(530,9482693928509062611100),(535,1576329145188327502),(538,1148538865957093533),(551,15436906723),(553,564567156693471044646867304605),(559,14021128846212858257453),(563,128106796458149),(574,70126220951341722831732870),(576,8389361709),(577,1040450825162973383),(580,162730942472230),(598,195720251220036),(610,1603350193599430733),(611,636377653938286083874718392489),(612,13429788191944442740780),(617,130307430383788),(618,138554371571884),(629,13503584176538181550126),(634,139654017630382),(635,131407076245678),(636,139654017433774),(638,118211593625671),(653,208915598762076),(670,1032519071120181582840877195332),(687,180326417088580),(712,9482775003198496850098),(724,3186692),(725,1585328098240086065),(726,3219460),(727,117661570228358),(728,2548009),(729,1751958533056086060),(730,3317764),(731,537330359618613449152261136518),(732,623997044066210344282984095880),(733,4686036005155565453360),(734,180333128196166),(735,23624130657),(736,98966516178965),(737,28790497372),(738,176478864670768),(739,109413085282471),(741,13209309965288424849455),(744,3449113),(746,3514649),(747,3547417),(750,3514653),(751,3547421),(753,3252517),(756,3252519),(758,3350823),(761,3449129),(762,180324604715016),(764,3547433),(765,1769972931565568044),(766,1751958535203831884),(767,999887088206897294),(768,1769972933713313868),(769,1819512527466643500),(770,1842030525603495980),(771,1806001730732277836),(773,1144002826575265808),(774,1720444884832018526),(777,3547445),(778,279256165802983460),(780,4686022485557972975654),(783,3547447),(784,1824016129241759820),(785,1612358492500041798),(787,999903581619495047),(788,233649442463782),(794,3547457),(795,3252551),(797,3318085),(799,3285359),(800,3285319),(801,3318087),(805,3023177),(806,22078980104),(807,235850613440520),(809,3318109),(810,3318111),(811,1783483732595425356),(812,756685010740740136),(813,1026900988382969956),(814,954843394345042004),(815,1134987379439861884),(817,1153061709319880894),(818,12544348966810663952413),(820,3137895),(825,1143994578694602878),(830,117657543164036),(831,1035908187637710950),(837,436899746759016496),(838,80273342496864),(841,9482765988851342614706),(842,3449189),(843,3481957),(845,1026939476591943827),(846,3383655),(848,3449191),(849,3481959),(852,1878056575655616589),(855,810728206269186100),(856,1031448572636463213),(862,3481969),(863,8120664112),(866,1860053722890649650),(867,262472608100405039658971807788),(868,1117012568181407864),(871,563017031751532604),(872,8560320698772593418404),(876,68726255165481),(877,66524480446484),(879,15385147558008749203476),(880,8120680508),(885,1121523316177813670),(886,202318528946193),(892,202317522280496),(900,9224227824150620029085),(904,15053020599040051159118),(905,1035926878865449012),(908,1144039658134085701),(919,27179327509),(921,9445872502353392214173),(923,8120680465),(924,9445872501803636400285),(925,71637267518359673010102420),(927,11363649242107861958661),(929,1153060607526084765),(931,30528992813381748808515604),(933,75264081708555524902273188),(935,130306356584580),(936,13209264929288661360678),(938,210015244501051),(939,563005485268828220),(941,1026940575633997924),(943,195719848419405),(946,8117540287063797440669),(957,1153061709319880919),(968,3911092595229719101444),(969,1531279404817883165),(970,180326417072136),(971,7859209291242790887558),(972,436895898468384797),(973,1116972980930379896),(974,68725986926652),(975,414377899525832712),(1020,2892057),(1021,6936804533563372576901),(1022,1720444885033271358),(1023,114860497212369227316109380),(1024,15906668685),(1025,1720444882952806462),(1026,3416421),(1027,3023205),(1028,1144051208844984415),(1029,193520556818509),(1030,169330495422517),(1031,9408812373322977894598),(1032,3383607),(1033,101716705206406),(1034,3416445),(1035,3121505),(1036,37783433354953239219109968),(1037,21542109192),(1038,1121525515402518712),(1039,1720444884832018494),(1040,1153061708313116883),(1041,8560320698775009263749),(1042,1148557009912430812),(1043,3383679),(1044,3137917),(1045,4612235518062315143248),(1046,1387177408264028189),(1047,20669964317),(1048,574473698510493251341944684678),(1049,71334740735372763992096820),(1050,1612349146651205702),(1051,3137657),(1052,3121473),(1053,1580821749363753036),(1054,1153061709319733436),(1055,3137889),(1056,210562987049040),(1057,1148557009912398040),(1058,3121461),(1059,4649056940368151035980),(1060,140202229817554),(1061,140204444410069),(1062,210015244755038),(1063,436899746758688776),(1064,107606942186586264648056868),(1065,3416405),(1066,3579091739247865643028),(1067,3514721),(1068,66497856833787026402869393),(1069,176478126587984),(1070,436900845062684720),(1071,4612140935871996657717),(1072,3121493),(1073,69827377725500),(1074,1153061709319864508),(1075,210015244730462),(1076,193520556744781),(1077,3137857),(1078,69823015305254),(1079,69822344200230),(1080,21542740060),(1081,169328347742228),(1082,1139548157295566941),(1083,3137905),(1084,1878069772278399068),(1085,1153060608666992819),(1086,66526963794000),(1087,32039854985043497118449708),(1088,846777897163399315),(1089,959370087072440467),(1090,13135613059885548470292),(1091,2941257),(1092,9408965504507206680751),(1093,2531449),(1094,66524010545172),(1095,228704928890960),(1096,9445872513898734067869),(1097,21476401200),(1098,9335025395928627650708),(1099,846777897163235461),(1100,436900846270660656),(1101,139654017376430),(1102,3416373),(1103,2793781),(1104,25692699239112873404039188),(1105,1535786853340037188),(1106,30528992889958886600376340),(1107,3579082728199984545812),(1108,990909030104334357),(1109,1062975421308764229),(1110,3514709),(1111,1148557009912398008),(1112,1153058409375244457),(1113,1044936279962443912),(1114,193520556802127),(1115,3449209),(1116,436895897662758920),(1117,436899746759081992),(1118,8120680496),(1119,1720444883154198590),(1120,9335052421375286984858),(1121,1711436586065690677),(1122,1531270607113969684),(1123,846777897162416149),(1124,153935184723973),(1125,572025879065509936),(1126,9335025395928627847325),(1127,85838345315539249942134796),(1128,37783433354932895502188564),(1129,4612235510911798231069),(1130,1391681012522254396),(1131,106398017173118718021640212),(1132,1445688469291941908),(1133,21475328041),(1134,1477236208819634246),(1135,945853788819980435),(1136,4686035995257209241638),(1137,3481929),(1138,170432825540646),(1139,563017030140674077),(1140,76171071437359852419358856),(1141,279249567927812104),(1142,999903583431557277),(1143,1017933926403367090),(1144,1387154318989631508),(1145,210015244607550),(1146,972894631594852445),(1147,3449161),(1148,436900846270709768),(1149,436900846270726152),(1150,1153061709319880926),(1151,477431043759636484),(1152,477413449425846276),(1153,76170960756909156876255428),(1154,1837526928593731665),(1155,42706581388693543860147165085721600169),(1156,9335106447525834768546),(1157,1130524467044843668),(1158,66498853138076352968785928),(1159,4612235510914550038588),(1160,4612235510914415722556),(1161,623992510520599813130888511621),(1162,169328817643556),(1163,1603349094557589540),(1164,2793801),(1165,9335097462319832473764),(1166,139102919516317),(1167,9445872513898264363165),(1168,21475876912),(1169,9335097462319832735908),(1170,2695449),(1171,1720444882952634419),(1172,9150431836806961201300),(1173,114861087508179586625536036),(1174,170428463489062),(1175,12544222866021097775172),(1176,9335106447525364908189),(1177,10920927384338228887560),(1178,8560320698774472663204),(1179,1017933926738911410),(1180,107606942218116409841975316),(1181,4464598510128979419204),(1182,8117414157133615890579),(1183,23689592840),(1184,1044961022799618212),(1185,62870636653085369849487502),(1186,1333121018595975206),(1187,1711437685778645084),(1188,170432825565222),(1189,1139534965237235890),(1190,12544222866021097578525),(1191,238718270457413640),(1192,23623114846),(1193,4612172460519632535612),(1194,572025878931578972),(1195,23689936956),(1196,436900847075967036),(1197,169333179981877),(1198,1387177408264028180),(1199,563017030878871612),(1200,279256165802983444),(1201,68725181497397),(1202,180324605132841),(1203,23623114844),(1204,27918082140),(1205,1603372183831986244),(1206,1783483730447679532),(1207,972895731307806868),(1208,196270208417840),(1209,1153058409375523029),(1210,68723637919782),(1211,13023964316573926596628),(1212,21475344425),(1213,1612356293946564678),(1214,18790645765),(1215,1148555905367113890),(1216,1711436586065633340),(1217,69827377405990),(1218,1026919676791791668),(1219,436887649513685000),(1220,1071983720075149383),(1221,972894630654935133),(1222,208915598884909),(1223,1711436586065240109),(1224,3514697),(1225,2695465),(1226,14698610903),(1227,3481897),(1228,1121523316177961144),(1229,8117414171977224265876),(1230,1035944471051493460),(1231,1032498819066746063026261762116),(1232,180325276237865),(1233,193520556818449),(1234,1531279404817883156),(1235,1531279404817883218),(1236,216195324518236168),(1237,114860497212360430753120276),(1238,68725651447861),(1239,4612100396326377136148),(1240,563000536660877332),(1241,68725986992181),(1242,3252228),(1243,1044962122310688903),(1244,18790916101),(1245,1711436586065633372),(1246,1022420481855627428),(1247,18790817812),(1248,1585320401457291293),(1249,180333128056840),(1250,1603350193733673028),(1251,15385147562959034818628),(1252,1531305793096949828),(1253,1950105371452784676),(1254,1044961022799282245),(1255,180324470497288),(1256,1022418282630906004),(1257,8634116660276118233255),(1258,102770058244436240212721684),(1259,1067447680156934276),(1260,8449626707038779580580),(1261,180326417088553),(1262,169330495365156),(1263,1477224662806372369),(1264,130307430383781),(1265,2924873),(1266,1143993478645424169),(1267,93701159985642116535959590),(1268,114861087508179586625601596),(1269,1148557009912447198),(1270,999903582626226321),(1271,15385147560759206117436),(1272,3023201),(1273,486442092244631600),(1274,202315508604967),(1275,436899746759098376),(1276,53332488536072),(1277,1135011021691650204),(1278,454916894853079110),(1279,572017632124321840),(1280,436899747094626324),(1281,18791604244),(1282,436895897662758932),(1283,1612349146651205670),(1284,1657394489109307440),(1285,2531609),(1286,1148555358832672879),(1287,118211594469471),(1288,7674638254518985392264),(1289,1711437685778513980),(1290,544968543817842724),(1291,1720444885033402430),(1292,1130533264211607716),(1293,77380661348778229326250146),(1294,1135032458745126981),(1295,15384967400829514850324),(1296,1153058408234655928),(1297,1153061709319749822),(1298,1711436584052031547),(1299,64079746868077093224218708),(1300,1139540462862303411),(1301,1657385142790520909),(1302,1612349146651205673),(1303,911230263721344474257608540208),(1304,111234163051921932892774448),(1305,9408965480865357799581),(1306,1950093276489261064),(1307,15939428101391309733936),(1308,16644513833),(1309,24696938544),(1310,2515281262251981731508037960171548),(1311,3023129),(1312,118209647976595),(1313,1720545490481061935),(1314,195720251220004),(1315,1720444882952806479),(1316,1010265462214946821300141334608),(1317,1585336894333083677),(1318,572010485097603134),(1319,544961945942654984),(1320,1531277205727518788),(1321,911161349673182041492402323532),(1322,1585336894333083733),(1323,1153061709319692478),(1324,38386973864503724162400276),(1325,77078171589914098054824056),(1326,6493974569610130817159),(1327,1148555359906619582),(1328,238065742643241),(1329,563005483322056712),(1330,1139542110049312935),(1331,8117540287063797440645),(1332,1612345298024710185),(1333,1117015317564457080),(1334,9150557956291044147320),(1335,911213333151293993680575471624),(1336,224307217809479),(1337,62870636594536924620849285),(1338,170432557203494),(1339,1477236208819634217),(1340,1144034165945630846),(1341,202326045212752),(1342,111230621286068629181153360),(1343,53199119357155448965890183),(1344,193520556802125),(1345,24696938576),(1346,202316381265968),(1347,1657384042876239951),(1348,3137817),(1349,1585335794821406800),(1350,208924121587772),(1351,1711437685778587708),(1352,972894631593811989),(1353,1711543788650594349),(1354,15385147562958699274317),(1355,208915598639163),(1356,66524614664230),(1357,114861087508179586625798212),(1358,153937332207621),(1359,153937332477957),(1360,544991086826258468),(1361,544994935452770340),(1362,841831266974935055394060533764),(1363,1612345298024915023),(1364,8120336392),(1365,1148557009912258735),(1366,1135029716073300092),(1367,1603340847884836932),(1368,14610298741270820560972),(1369,77380587498732848476881044),(1370,4649056940368352362572),(1371,13134536697925876686916),(1372,990910129817288852),(1373,21476384830),(1374,21476401341),(1375,10920657160112907026437),(1376,175930384293947),(1377,108312969494662),(1378,180326417072145),(1379,4686022490508124471376),(1380,9408974522153566978238),(1381,990910129816895557),(1382,1333121018260430853),(1383,3088713),(1384,8117535783463230546077),(1385,118761684983879),(1386,1819512527466668073),(1387,116561924366501),(1388,14093884496543492988990),(1389,1720444884026376251),(1390,2941049),(1391,3911169160271675097159),(1392,459392453443903492),(1393,119861130412236),(1394,238052791263291),(1395,25703202876),(1396,122060220833990),(1397,1531274456948449348),(1398,1860056472475123774),(1399,9335169515514481582200),(1400,626468995135826796303411855517),(1401,1477236207812411397),(1402,1333122117302255624),(1403,874042494038217387839173861444),(1404,122060287959111),(1405,8412688192243149996164),(1406,1571814550109012044),(1407,122060220711059),(1408,180333127974920),(1409,8634103167071704154309),(1410,579424855201029313284707827860),(1411,14942434715138039472204),(1412,14610393321811267543116),(1413,4685909895568832315421),(1414,1878047779361161236),(1415,187471430713385),(1416,1589840494832894014),(1417,1004420928631717972),(1418,1121517267924459668),(1419,118761685925959),(1420,1860118046267129918),(1421,1148557009912430780),(1422,1148557009912316094),(1423,382840057213919282),(1424,1657393389127729200),(1425,1585447395251576900),(1426,238047488974856),(1427,436900846270488584),(1428,14027423943),(1429,1026938374059368485),(1430,140753260757118),(1431,103366442524835),(1432,122060220809287),(1433,436900846270316552),(1434,8560329703775375245478),(1435,959366236432547868),(1436,563016480653590596),(1437,2400260),(1438,1711436585126035547),(1439,972895731106570438),(1440,8560329705973257404550),(1441,18858098736),(1442,450384154677518340),(1443,463904849701183496),(1444,9445881521098660233422),(1445,9445881522747927675086),(1446,8523395679932774629508),(1447,4686022494356415168604),(1448,66498484090639526938181777),(1449,66526963810396),(1450,4665486585927598045061330173493350),(1451,130307430326404),(1452,12102532341912451006532),(1453,13209454080476299665487),(1454,8560081976655523119113),(1455,170431214927919),(1456,1612345298024800335),(1457,1148538315999994054),(1458,10773389459995748507652),(1459,119860593524832),(1460,1531279404817883141),(1461,75264413966151874183225470),(1462,9408961004756541432034),(1463,131407277514886),(1464,8120967262),(1465,21475876924),(1466,4686036004056188289104),(1467,14021128846212858413116),(1468,77380661420841873899577478),(1469,1477236208819552264),(1470,1603411766250586180),(1471,1657384043010195473),(1472,59380138213393),(1473,14942362657544404156492),(1474,1035946675981140102),(1475,1819630178432155689),(1476,196819494387791),(1477,1720444883556876350),(1478,495449291499372592),(1479,3726679202636424151060),(1480,9335178527112722612397),(1481,1860047126156328998),(1482,9187550532977523703905),(1483,8560118009301034123397),(1484,1121526065091354820),(1485,118761685950662),(1486,1121527164602982497),(1487,1153058409308528824),(1488,954848888547090453),(1489,995415378645082268),(1490,210563859578960),(1491,990910679573217349),(1492,22012264465),(1493,1616862093402554430),(1494,1603340847884836900),(1495,572025880273862718),(1496,1531276106215890964),(1497,116558701961237),(1498,8744747577974843482260),(1499,1126026915805282482),(1500,169328817643540),(1501,990910679573217413),(1502,544986138151632964),(1503,544758000333941088814342766726),(1504,1531277205324726301),(1505,9445881505702812704928),(1506,11363577188362316300317),(1507,589330189420618157237992784041),(1508,9335178530960543547549),(1509,2924853),(1510,118761685926095),(1511,4685909890619889123357),(1512,972894631594926228),(1513,67103352950438942177542276),(1514,210015244730478),(1515,1153058409308528856),(1516,29058646064),(1517,29059178544),(1518,34088082022438),(1519,130307430326444),(1520,999917878962151559),(1522,4058770140507771895876),(1523,238052790648870),(1524,197370860421158),(1525,210015244632158),(1526,999917328870793351),(1527,1153060607593439420),(1528,9335178518314481852525),(1529,138003609223383),(1530,990910679572709523),(1532,1044962122512498852),(1533,24696963089),(1534,138554371571901),(1535,122060489294039),(1536,1121523315305283753),(1537,2695489),(1538,202317522141225),(1539,1711436585126035509),(1542,4685968444013859700798),(1543,12684566590),(1544,193529012559952),(1545,1148557009912266936),(1546,126457663250599),(1548,70126147164367078200475797),(1549,175930249560117),(1550,981901280825409620),(1551,139654017433777),(1552,8449455565305607004329),(1554,887308094182588581),(1555,633901773896631326170330546338),(1556,102266997989525),(1558,15385147558008279416877),(1559,16040902799),(1560,1603336999258464292),(1563,1144052860529213624),(1568,68727597416477),(1571,111234163051921928396480529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750367,get4 s2750367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c11480211689 0x16241ab850297c7 0x1af4365882709be 0x68414e4bf78da6) (w 0xbf42484c09832e 0x9fc5e24c0b82be 0x305e16888fe978b 0x5a4611c5f30de1)) (q (w 0x152426c81550b16 0x26260a8898882d3 0x30ae25884b70af9 0x11ac56bcad708d9) (w 0x30ce25a84b10642 0x12cc4d089890911 0xec2d74c35896a 0x123c01f848c9873))) (q (q (w 0x30f625a84b31877 0x24b261fc2fd079d 0x152440f4c4382aa 0x30ce17f8c32988b) (w 0x1fc2624c4c310fd 0x5540b64c4b8b32 0x313e04c8726989b 0x30d2628cc330f75)) (q (w 0x1b0c35d85f911ee 0x1444e14c358a1a 0x1fb45e487269387 0x11b4612846a98a7) (w 0x12d4258819d184b 0x315e1ab88fe98ab 0x314a62cc2f111b9 0x12dc139827f0502)))) (q (q (q (w 0x88c1d44c538962 0xaac52f87f098b7 0x3176010813094bf 0x12cc25b82a314bd) (w 0x6cc0db845a94bf 0x318621d87ba98bf 0x1812631c4d90df1 0x2402632c27504fa)) (q (w 0xa1443f4c678e7e 0x12ec3f64c6984f2 0x31ae24e85a10faa 0x4c42f1c5e312d9) (w 0x152c1fa856498db 0x1be45ec86c298df 0x31c6028816e97b3 0xfc1e54c738246))) (q (q (w 0x1ad630286b498eb 0x280263bc4dd10fd 0x88c1624c7985ae 0x1e240508a008447) (w 0x12d4258846c9403 0xa8c4ac87c898f7 0x12cc4f58599084e 0x15ec1f68c2b04e6)) (q (w 0x5ca4acc4b70962 0x1f2261ec48f187a 0xafc319885712ce 0x15ec1f68c2b04e6) (w 0x1fc415584b70962 0x30f24acc7ed12b2 0x68e25a81a30966 0x12dc15182ab1895))))) (q (q (q (q (w 0x25cc3dd4c3d8966 0x84c61e8b1f0f56 0x256412487890502 0x312e1038bdc92b3) (w 0x68c3ef8c7d82aa 0x150461e89590ee6 0xfb457b896692b3 0x12c425b82990b02)) (q (w 0x81443f4af785ae 0x2c8c15382ad187b 0x192434282bf058a 0xfbc1398a1f0c5a) (w 0x229c1f683f70b02 0x1c9c57b87890142 0xe0c3ea82d70f32 0x1eec17f87ab1866))) (q (q (w 0x1fc425884a7096e 0x30ce4ac87c90b42 0x8bc3b98c7b055d 0xe4c29487c90492) (w 0x30cc25a84b70f76 0x2254627896098ff 0x8440d38c290556 0x14a42d087f118a6)) (q (w 0x31fc3c484b70726 0x2564619853b0f76 0x31f43b94c29896a 0x1f245ca87df0492) (w 0xaac61984b50966 0x313e4ac85a10fe2 0xe94629c85312d1 0x296421383c9071a)))) (q (q (q (w 0x2584139858107da 0x313c3c480a10426 0x1fc425884b70556 0x1eac619853b0b42) (w 0x1eec4ac87c91852 0x84c6218be292b3 0x1524140898d1302 0x205437b86130c3e)) (q (w 0x29661558c450dde 0x12cc24781511291 0x271c3424c29896a 0x30ce1fc82d712ce) (w 0x310e4ac87ed0f92 0x2076621881d0f55 0x207640e8c510fa9 0x207412482af0ee5))) (q (q (w 0x2402621c4510f92 0x4bc096881116be 0xafc30a854d0c56 0x84c3dd8a5f12be) (w 0x12ec62187890502 0x1f7c4ac87ed094e 0x313e25a84b316da 0x312c628ca5f0f75)) (q (w 0x2074124877302aa 0x12d42598b6d0fbe 0x167c21389509897 0x185430882a310ae) (w 0x1e241408213044e 0x1f5463d81231896 0x12cc25b87c9189e 0x1f7a625c9590fda)))))) (q (q (q (q (q (w 0x187c6148c4f94b2 0x1e2414089810dd2 0x312c3f885491886 0x5a2614c9590fda) (w 0x1dcc15587df040e 0x25643f682490346 0x48c62587f1103a 0x5a661487d518f6)) (q (w 0x31540b8848f189d 0x1f5463d81690f12 0x207462587f11852 0x12d425989590fda) (w 0x68e091822c82d3 0x1f2416b82991401 0x1eec51087ab0846 0x12dc615857b07da))) (q (q (w 0x1f54258832b0642 0x1eea190c169093a 0x116416b87ab1442 0xe0c2228685100a) (w 0x1fb425d87df0896 0x109c24e87d50642 0x5a424d84b71692 0x207a193c7c9064e)) (q (w 0x1bcc4c085050572 0x1a7435188150d6e 0x152426c84bb0d3e 0x311416b80ba8657) (w 0x1eec51082ab0f56 0x1fb425d83270fe2 0x12743ea844b0642 0x2ee0b4849b0fbe)))) (q (q (q (w 0xc8622c89e30611 0x206454b854b10fd 0x137410283b907da 0x140c28682cf09b6) (w 0x205435e84c508b2 0x11143428689100a 0x129c1c98235084e 0xc9e1c187df0896)) (q (w 0x1eec1938c330f55 0x304c63587c90fda 0x14dc24e87d50936 0x2ee0b487730176) (w 0x1114341882717d5 0x287c3168b72864f 0x229c1f6858104e6 0x1c9c57b87890142))) (q (q (w 0xe0c25884b70f32 0x109c11a87ab05ae 0x136424e87d5064e 0x1fc43e487bb0706) (w 0x1dcc24d87df0176 0xc0c281432782d2 0x1bcc40286bd08b2 0x188c1558c450dde)) (q (w 0xc9c3f684bb0656 0x112c05d87f109b2 0x126c24e87df0faa 0x226205dc1690ee6) (w 0x198c4f582a3084e 0x12ec61a43278b42 0x14de0b384510942 0x11c42fc812302dd))))) (q (q (q (q (w 0x23e422282cf0d1e 0x1be2393c4b50962 0x23dc35e89a108ee 0x2f74161862f0c62) (w 0x1c9c213859f0546 0x14dc3ea84970fbe 0x12cc25b83270fda 0x1441c1820702d2)) (q (w 0x18c451b43278176 0x1c9e4cb85f90a6f 0x114409482af0f11 0x1441c1872702de) (w 0x192c37c4819840e 0x1f7c16784d90622 0x20643ea849708e2 0x1fc4393816f0246))) (q (q (w 0x12d42588051064e 0xe0c05d820702d2 0x12fc25e887e8177 0x2ee05d87c8864f) (w 0x269a25ac81b0589 0x188a393c56510c2 0xdfc286432b8656 0x1fc46308b2c9033)) (q (w 0x20760b480bb0a72 0x2d1a44cc129044d 0x24fc4b349598556 0x107458f87aa927f) (w 0x1e2414e82ab0426 0x20740d3819d0492 0x9cc25b84b10af6 0x5a405d85391856)))) (q (q (q (w 0x69e43882c4833b 0x15ec1f68c2b04e6 0x2ec29c84b70962 0x6743b9820702d2) (w 0x29643c4419d8f92 0x5a424d82490fbe 0x6743f6881d0176 0x1e2616089808177)) (q (w 0x18bc2f98acd1369 0x9e4142896d0586 0xaac2dd84e10f12 0x5a425384970faa) (w 0x20740ce87ed0a92 0x5a605d8773040e 0x5546228c230911 0x5a43ef82070556))) (q (q (w 0x6743f680bb0ee6 0xf418040bb903a 0x67616b83a682d3 0x11623b9c0471369) (w 0x89a3d5c45d16ca 0x85c12347d5842a 0x10ac2728588848f 0x1f7e01180a689cb)) (q (w 0x207605082d7143d 0xb5c4f1c3f515d5 0x287e01089009403 0x49609281ff02dd) (w 0x4ae09582e108b9 0xdf41888337088d 0xb4c55b8446946f 0xa9c56d4af786fa))))))) (q (q (q (q (q (q (w 0x2d1e1038920965b 0x2d9629a86d70c6a 0x1432611c0510621 0x81c15e4c29840e) (w 0x153413d85669857 0x310e1fe887e986b 0xaf2625c5490c19 0x1f22627c285040a)) (q (w 0x315605d87e916e2 0x142c630c1b10a05 0x31ee15586e098d7 0x7f443f4c7f84e6) (w 0x12dc2df85809903 0x9cc36a88570962 0x1b5c31a8a5f057e 0x1eec05d87e90a6a))) (q (q (w 0x1eee1af88468963 0x12c63e484b10fd9 0x2eba3f6c5fb0bcd 0x1fb40ac4a5f89b2) (w 0x259c5608c428fdb 0x1b5c31a84a7131a 0x1b5442b86cd102a 0x152405d87e90a6a)) (q (w 0x315421584290962 0x31442c584e10f92 0x14d436588270a92 0x129e05d87e90962) (w 0x129c3f885a70b2d 0x315421384b3096e 0x2ee05d84b10ac2 0x129e15682a70c05)))) (q (q (q (w 0x25ec40f44b1960e 0xbb225bc4d90967 0x154440f47c9800a 0x25b42a689808fd3) (w 0x143c23d47f197c6 0x183626c860d12f7 0x2a02363c3f10d8d 0x77423d4a8187fa)) (q (w 0x6dc2864ac183aa 0x2f1428c894c9887 0x142a4a6c61310a6 0x2baa628c35f06ae) (w 0x19c42064c5587b6 0x1aa443e440d8c0e 0x320e2a685668ce3 0x4d60b5813502d9))) (q (q (w 0x26fa0b5c20b0a19 0x321629986d70bae 0x198a643c0a10339 0x320a644c4ef056a) (w 0x13242814c8b84f2 0x323e1038a3a991b 0x2afa362c2570d89 0x840b74abf8036)) (q (w 0xd742814c918036 0x13842c74c9386aa 0x325e0358040992b 0x2a3654682810fd5) (w 0x80610081f912d9 0x326620183f50cad 0x68a3eac27b0fa9 0x2a1420641a384e6))))) (q (q (q (q (w 0xe8a542cc5107b6 0x55423f4c9b85a2 0x327e2668146993b 0x6a2650c3570611) (w 0x2ec48941a98176 0x16e605d85b89227 0xa3a498c0bb1261 0x2ec481428f8176)) (q (w 0x9b605d826c9207 0x286a484c0bb1211 0x2ec0044a1b8176 0x3e05d800e8013) (w 0x2c12009c0bb0025 0x2ec5814b058176 0x309e05d8c269607 0x2f1a578c0bb15e1))) (q (q (w 0x2ec4e94bc78176 0x274e19884468177 0x1aba362c2170d89 0xaa43014ca38012) (w 0x329e16b84ac994b 0x16041a78bb509a5 0x32a62a9829901f2 0x24009800f0cfd)) (q (w 0x32861ad8ca09957 0x328a656c38310f9 0x8fa651c013001e 0x1962657c11f0236) (w 0x6a2658c0090026 0x144c1134cb3856a 0x2fe624c8bf8996b 0x32de13a827d0c05)))) (q (q (q (w 0x1e0265cc2870e29 0x32d42b44cbb8142 0x32fe225845c997b 0x134a5e1c2b51785) (w 0x3e42c0806100c6 0x222615a88889983 0x2d9a5e1cbc31435 0x9e443f4cc3882e)) (q (w 0x331e13c86e0998b 0x2fe2664c4bb08c1 0x1b403f4ccb827e 0x333e06581a8999b) (w 0x24c407c80f300c2 0x334e2f0813299a3 0x165a66ac337074d 0x1c40204cd786d6))) (q (q (w 0x3c00a4cd982b6 0x160a66dc0090026 0x24242bf4cdd8382 0x3386268858099bf) (w 0x338e13e812d044d 0x2d12658c00f1961 0x1cb25a2c02504fa 0x13742854ce587f6)) (q (w 0x33a60fe88bc99cf 0x266c0d44ceb8552 0xb6460b499b9262 0x33b604f8350982f) (w 0x162a677c3330611 0x13842824cf189c2 0x33d60d9813299e7 0x2f5267bc22b0452)))))) (q (q (q (q (q (w 0x11f42484cf9904e 0x123a67dc49b08fb 0x1ca267ec4911136 0x26c38f4cff8136) (w 0x340e24e85449a03 0x298a682c9f10a15 0x20f2683c2d7009a 0x30e40c4483d8b42)) (q (w 0x342e09d891a9a13 0x28ca686c04d0e15 0x29fa4bfc1a912fe 0x246c0d44a3380a6) (w 0x7844848c21137a 0x2db20c3c1870316 0x25fa0f0c49b09de 0x1b9c54d497f851e))) (q (q (w 0x12ec33388ad0d2e 0xd2426a4a7f934e 0x343e237846d1843 0x1b0a688c74f08d9) (w 0x134c58d4d138c6a 0x135c2474d158232 0x22cc0c34d178b16 0x8340c14187827e)) (q (w 0x1a5c5bb48b382ba 0xe9c45686e70cce 0x175c5014b7785ae 0x30860e38c209a33) (w 0x11bc23680330e9d 0x346e2d088b08e9f 0x90c10c81370351 0x347e1478d1d847a)))) (q (q (q (w 0x11ea519c20f1465 0x312226ec4dd02ae 0x26dc67d4c498982 0x13447b89ce936f) (w 0x228c1d149cf8d76 0x2e6426b8a7a9147 0x27d45704d21973a 0x29fe16b8a7e9a47)) (q (w 0x167a692c1fd0585 0xbb44814d2789e6 0x34ae471830e9a53 0x228a696c1e11435) (w 0x88412648a385ae 0x33ce0fe8cf2849b 0x167a697c4d70925 0x612698c109185e))) (q (q (w 0x2372368c13b0da2 0x2eac5034d338c92 0x34de44f8bc49a6b 0x21fa69cc4df10fd) (w 0xe9a69dc40307ea 0x34dc332445588aa 0x23b615988ec8ccb 0x34de026820b0969)) (q (w 0x3c240dc81b057d 0x19a45c54d3d819a 0x34be1788d2e9a7f 0xb0a6a0c3890a15) (w 0x171415e4d438416 0x83c10681a89a8b 0xe2442d8d429a8f 0x8a45a281489a93))))) (q (q (q (q (w 0x7f42864b458142 0xaa44804d4b8c06 0x82c5bf4d4d854a 0x32961528ca496ff) (w 0xc3a6a7c4cd10c9 0xdfc2064d51870a 0x355606380dc9aa7 0x15fa6abc49d0a7d)) (q (w 0x43403f4d599262 0x140c4f884449ab7 0x16641b78a2293e3 0x1af437c4d5d8aa6) (w 0x3586309822c9abf 0xad44848d4f1435 0x1c40d44d4f9446 0x11ac64f846e80e3))) (q (q (w 0x358e277848e993f 0x18326b2c6850881 0x2032306c69d104e 0x1b5a67ac9dd19ea) (w 0x282c1164d619ac2 0x6a405d8d629acf 0x35a634b8bac9ac7 0xafc493c86b124d)) (q (w 0x51a6b5c2ab10da 0x5446974d6d8006 0xace1598cb29a5f 0x2eb2659c4f70cc5) (w 0x16d465b497192e2 0x25142d8892c9adf 0x34e22d8c2a902a6 0x107c2bd494589c2)))) (q (q (q (w 0xcd41f04d398996 0x1bdc28b8be687c3 0x144599418f831e 0x21fa6b8c38317cf) (w 0x92c2a04d73842a 0x32ce6ae8cb29aeb 0x327a6bbc25f0539 0x35e60018c9f85da)) (q (w 0x35ee10380510969 0x337448d4d7d84fe 0x161c2854cdd899a 0x360668982bc9aff) (w 0x1e526c1c1fd196d 0x6c64889939326 0x31de26d8c769923 0x258242dc85b0589))) (q (q (w 0xaec1144927924e 0x1a215dc2130556 0x32bc68f4069805e 0x34765978d1c995f) (w 0xc9a624c4a91891 0x12ac63b43278952 0x1d460ab875098ef 0xce251dca3b1509)) (q (w 0xa644404339948a 0x2efc0018b569103 0x160429383bf08d2 0x90c20e823d0a42) (w 0x1ce2522c2990166 0x43451947338e66 0x13640c78b8a8e73 0x28ce586862c831f)))))))) (q (q (q (q (q (q (q (w 0x302542ca3b0751 0x35a43074b0d809a 0x347e28e8580977f 0x13aa6b4c1b70a09) (w 0x249c15f46b58d6a 0x36162a7887e924f 0x5ba6a7c5a11a9d 0x1ec6a149939326)) (q (w 0xad4693407b8712 0x13b45b64d87887a 0x1c526c4c44d092e 0x13844ff4d8b8136) (w 0x363e4bd881e9b1b 0x364610281fd0c09 0x329268ec9091a39 0x4a44a74d938c76))) (q (q (w 0x3634301494f80a2 0x363613a827d094e 0x363246fc39711bd 0x129c15f4d8d9b06) (w 0x2c061788b009b2b 0x365e20984191961 0x2252682cd050889 0xf026ccc0ab072e)) (q (w 0xbac4118d9b8062 0x25e615189789b3b 0x360e15f8d830585 0x32143b14d9f894e) (w 0x16c05880f89b43 0x369603781089b47 0x1bc0848363010d 0x132c17284709b4f)))) (q (q (q (w 0x104c20c86c89b53 0x34ae69585d29b57 0x36b6586804d070e 0x1074209841919b5) (w 0x36c610284a69b5f 0x36ce22681411045 0x36d613b82830c05 0x36c615f8db10589)) (q (w 0x367c6d8818d196d 0x7ee0fd82c29b3f 0x1aba6d8c053192d 0x2ac49e4db78156) (w 0x8b40d682c4927b 0xe0c6144db984fa 0x9f410282ba9b77 0x36f624d824a8577))) (q (q (w 0x345a6acc41d1ab1 0x5ba68bc51d0a8e 0x4c16342238446 0xbac172832d001e) (w 0x4c16583be9b7f 0xcb400780091606 0xbbe177890a9607 0x3e402d80c90cb9)) (q (w 0xa9c56a40f381e6 0xbba6e0c2c5057e 0x3e46d18cc100c6 0x32246ac42ef883a) (w 0x17e41114c898aa6 0xfb465642238c6a 0x104c20c8ca29983 0x33460868cd09ab3))))) (q (q (q (q (w 0x202c2228a4b1561 0x32460118c909563 0x216a6e1c3ff10fd 0x36c26e2c383040e) (w 0x1ac0404dc785e2 0x22ae25c88aa9b93 0x14a244cc2131131 0x2d5c1dc4dcb872a)) (q (w 0x3026e6c57b1776 0x359c0604d2b9a56 0x373e13f80991acf 0x3746209841916cd) (w 0x111a6e9cdb5170d 0xb0a6eac37d07fe 0x374c15481f783ee 0x7de15681f69ba7))) (q (q (w 0x36d26ddc4b91b75 0x5543064dd783fa 0x2cbe59787348c1b 0x32926ecc2070d7d) (w 0x376e16282bf040a 0x25c060801901b5 0x103a06dc5df0bae 0xb6c3ca4afd95fa)) (q (w 0x11446440498092 0x37641398a30808b 0x1b5442b86d30d7a 0x28c62a982070a62) (w 0xb126ecc3770889 0x17ea6eec28303fe 0x113425145fb84fa 0x12e4091847108e6)))) (q (q (q (w 0x277c286816f059e 0x376a027c209009e 0x377e0fe89df9b6a 0x111422183f31209) (w 0x378e1548d249bc3 0x18846f2cddb1b6a 0xc2400f82e29bcf 0x32dc6ed42e3861e)) (q (w 0x37546f34de98c42 0x140c19d8afc9bd7 0x2a0e1c18a829bdb 0x1b5442b8ded088d) (w 0x11aa6f6c6d30d7a 0xcfc2354def94f6 0x35826f8c38b0686 0x1e3c04c853104fe))) (q (q (w 0x2b7656e8c9c9ac3 0x282221ac3950869 0x11c5794a09835a 0x37ce011830c95e7) (w 0x27862c089e10481 0x25f6397897d0b69 0x612234c4690481 0xa9c43f4df583ca)) (q (w 0x37e66da82be9bef 0xe0c1038a6f0f29 0x29be35e88e3132e 0x27826fdc2ab0ef1) (w 0x147c2938bc90692 0xa6429d88cd0782 0x278620e80b3148a 0x271a6fec2d310fd)))))) (q (q (q (q (q (w 0x146445249c785ae 0x229609482d70e8e 0x20aa367c3f90d9d 0x16843f583f90706) (w 0x20ae25584af0952 0x37fe2eb82230181 0xf3a700c3fb0f51 0xe0c5634e03871a)) (q (w 0x23c647883a49c0b 0x2402703c6bd14a5 0xcf402c4e0982a6 0xcf6200875680b3) (w 0x34d2705c09d1369 0x123269ac2b102ae 0x15aa2e3c48f0b8e 0x28c2038229108a))) (q (q (w 0x344c284456b8516 0x2644598830e908b 0x82c1624e0d8daa 0x38460f782b69c1f) (w 0x384e08f81210a51 0x2aba70ac04d0dfd 0xb5c5574e17900a 0x38662918494955f)) (q (w 0x386e21584df0b1d 0x27c060801f0751 0x1a14429868f0bae 0x10d620a84349c3b) (w 0x387e27682f70919 0x38865498a9712d9 0x11142238c511569 0x2a965b48aa49c47)))) (q (q (q (w 0x160c2c085530b49 0x11bc015818496d3 0x125c2464e258282 0xfc418c4e27889a) (w 0xe9400f87909c53 0x290a715c0c10752 0x149c1e34837906e 0xaac2a487889c5b)) (q (w 0x13e1c3804e8f13 0x132630286ab0991 0x11ba1c0c3811455 0x152c6244a2b892e) (w 0xa0415e4e2f8a9a 0x23a601588e89c63 0x1da250ac2811429 0x14540ce4e33855e))) (q (q (w 0x4842484e35914a 0x10c46514e37823a 0x136433f4e39886e 0x48408e84949c77) (w 0x2f2e5e58c309c7b 0x1b643a484971a1d 0x48408d81990ac2 0x343e23787489863)) (q (w 0x196271fc5a11965 0xe4c7094e41840e 0x7d45ae87309c87 0xe0c37c8c05061e) (w 0x1b544c8811d0236 0x11f25aec6d30d7a 0x11f6090811d001a 0xb8a677c33719dd))))) (q (q (q (q (w 0x390a722c4bb0a02 0x20ec2164e438aa6 0x391e24c87489077 0x2d84724c2f30611) (w 0x392e265847096c3 0xcb621884370659 0x107c2c084cb0e75 0x193e32786a48e77)) (q (w 0xc02726c7570cb5 0xa045974e4f86c2 0x46c4a04e5184e6 0x2c9436149418242) (w 0x2c960288207180a 0x34543ae83fd108d 0x2e3416283db04e6 0xe0c3a981991a0a))) (q (q (w 0x19542174e538b0a 0xff46624e55994a 0xafc1398d150eba 0x259c22283db1caa) (w 0x1d4c0cc86c110ae 0x2c6a662c5850706 0x12ec3ae8e3f157a 0x8140fe8cc50a06)) (q (w 0x196c1c1819f1ca6 0x2af600680070022 0xe044b38ab50889 0x18c431986bd10ae) (w 0x16142698e55957a 0x13dc27a831b06a6 0x66424e849b0cb6 0x67c00680070022)))) (q (q (q (w 0xe0c59287310ea6 0x2bdc42344f589ae 0x1b3436a880510ae 0x32b45b8852d07b6) (w 0x1d6272bc44b0ea6 0xd4c2698e571caa 0xe0c3a981990636 0x134e23a84510b0a)) (q (w 0x27ac72ac8571821 0x12ec55e875d0c66 0x2af622883830972 0x394c26e82051989) (w 0x1b0c35b86350d3a 0x11441c18abd0a06 0x11d426984f70896 0x8d433e44d3833e))) (q (q (w 0x111432e8427157b 0x1a944c8885711ba 0x4426982f31712 0x112c1c1800d000e) (w 0x2e243348e1a89a7 0x6544dc89008cd3 0x2b6c62282051bd6 0x1a2416182bf117e)) (q (w 0x1d4c31885d30de6 0x12743ac46a58556 0x44c3a4887d08da 0x22fc56d8605064e) (w 0x1d4c090811b1716 0x2cba4dcc4b909b2 0xf6c6f487350492 0x111413987590676))))))) (q (q (q (q (q (q (w 0x215c15f852d12ce 0x1bc437a8635116e 0x140c10289b90dee 0x1d4c35286bd0df2) (w 0x136459287310556 0x143c56346a58706 0x1a9421586698cd2 0xaac26c8bd903fa)) (q (w 0x250426a46a58706 0x12744f5894188da 0x26e6090811b0332 0x81c4ed8c030585) (w 0x48408d86b0964b 0x169c2a9859e8d63 0x161c3b08cc58b3a 0x394e151842709ae))) (q (q (w 0x391a72bc753108d 0xd6c27b8b5d11ba 0x167c39e8e5706a6 0x67c3b085531c86) (w 0x26445b883db084e 0x301439882a30daa 0x1b4c35e85030676 0x19f465683830a6a)) (q (w 0x2d760068011000e 0x21fa258c7530961 0x11c415282cf1942 0x2d743ae84bb0e92) (w 0x7f425c833b0962 0x394c37c8503040a 0xe0c3a981210236 0x26446568b7107b6)))) (q (q (q (w 0x14d436986bd0daa 0x3400880070f36 0x2a1e543887e8963 0x1d4c66383fd0ac6) (w 0x1b4c35e83db0dc2 0x18d416181fd040a 0x3025aec5350dae 0x90404a8e478ee6)) (q (w 0x188432b8cb70e6a 0x9cc3a9811b023e 0x196c46e873c9ca7 0x1d8416786b11c86) (w 0xd6c2158ca10a06 0x34003801106be 0x38ec3b046b18706 0xbc472184d71c7a))) (q (q (w 0xfdc677865d1bda 0x19f43588e5307fe 0xb0c0fe8b5d0eba 0x18d42eb89910d7a) (w 0x1b5c36a86d307b6 0x1b8429a8b71195a 0x1d4c00680070022 0x39045ec46b18706)) (q (w 0x13d42698d0e96bb 0xbb426b81210236 0x27ac7218b4b0636 0x19f421387610b42) (w 0x4433f86b10eb2 0x19fc352800d000e 0x134e0068011000e 0x126c1788b250cb1))))) (q (q (q (q (w 0x1c008848f092a 0x476090811d001a 0x1c008849b16b9 0xf0c70944f5801a) (w 0x226c352c5531086 0x47426b84f51c6e 0x1c008867d09a6 0x1ac43ac819f001a)) (q (w 0x38dc352876089a7 0x135c27a858f08fa 0xfb44d3411d823a 0xbb4238857b0cb6) (w 0x13dc281831b0972 0x67c090811b09ae 0x1cf400680070022 0xcb455d811888fb))) (q (q (w 0x19f4721847d13d6 0x154c2d08e13071a 0x47433f8b8b0ec2 0x18d442988270d7a) (w 0x1a3c34286830d12 0x1c00884d3088a 0x1ac43ac8383001a 0x92472082c2823b)) (q (w 0xcb600680070022 0x1cd41968e51057d 0x1d6434786351836 0xcb608e875d0d62) (w 0x109c3588abd0eb1 0xfe432e8383088a 0x4743ae832d12ce 0x4760068011000e)))) (q (q (q (w 0x47c5ca859112e5 0x1cd2196c3930242 0x125c32c8c31055e 0x3400380110936) (w 0x38dc196889a88fb 0xcb60cf8121172a 0x1d7472182ab0ec1 0xcb63a6832d08fa)) (q (w 0xbc44fe89410e91 0x1d7423e83f91c6e 0xaac3b0843b163a 0x46c0cc832d0e7a) (w 0x12c43a682a30242 0x2e12090c741023a 0x19741e8832d8726 0x1d8471f875d1366))) (q (q (w 0x44003867d0556 0x47415184b1001a 0x11f60cf812108ea 0x30bc1fc89b91c99) (w 0x38c05981070e7a 0x2cbc11f82a101ce 0x47c0cc82491ca2 0x38fc3ae81a50236)) (q (w 0x67c09084750546 0x1d8421d847d0e6a 0x19f408e84b10556 0x39e0068011000e) (w 0x1a3c3618a371c45 0x1441038a350ca2 0xe0c3a980e70cb2 0x3400880070556)))))) (q (q (q (q (q (w 0x271c6b24007823a 0x38d2008c38307f2 0x13043ff40e78142 0xfc459e410785a2) (w 0x20140f4873e8237 0x26a208ec12f113a 0x1a54557411f840e 0x1c3a241218dc6)) (q (w 0x6660fe8900800f 0x67e0a884950cfd 0x32920d2c43b079d 0x27aa0f4cddb050a) (w 0x14c43cd423f8876 0x11f62138b708543 0x692258c2051ad1 0x69600382cb0592))) (q (q (w 0x1162269c5a114ad 0x135c0cf44f58606 0xb344ff80771716 0x18ac41380070592) (w 0x81c50782ab0586 0x19cc00382cb0592 0xb24507419f834a 0x1232352c0070596)) (q (w 0x2e2c26b867f0936 0x1c16482cd0b1e 0x215c4a88b668d63 0x196435286b10dea) (w 0xc8c19482ab033e 0x6943398007063a 0x16ac5b3419f8542 0xb0c1e784270b1e)))) (q (q (q (w 0x1b5431a882710ae 0xaac0cf86d70d96 0xc7419182c90652 0x69433980070596) (w 0x41e2018106833f 0x124424681eb09f1 0xa861e883bc834b 0x262a165c63f0cf5)) (q (w 0x4b465a45ab812a 0xefa144c98f0512 0x18fe1f68401166e 0xc8c352c19f15c5) (w 0xc760038329063a 0xca61c189c71a65 0x236a0ddc1bb13b1 0x1d3631a86b18502))) (q (q (w 0x372a3a9c7df0181 0x143c45147598ab2 0x329416147ff8a22 0x1ffe3ff85649147) (w 0xe0c46e8c9315bd 0x172a4a0c3f707de 0x236a2e5c44b1582 0x20e6143856d1072)) (q (w 0x90c5e884670779 0x254640a8cbc88cf 0x262e34786850c26 0x1fda4a8c89d12a1) (w 0xf443e0498f87f2 0x26a405087b09353 0x15cc11e49b98f1e 0x201442845738a42))))) (q (q (q (q (w 0xe4c3e0485190a6 0x25f44ef49d995f6 0x175c34e85cb13fb 0x2aee34786830c6a) (w 0x1fbc55d88090889 0x30043f287cf0706 0x9244ec80b30e5a 0x26a409f87db027a)) (q (w 0x20263fa878f0f62 0x81c31785f318e1 0x9cc3bc812311b6 0x2aee21c823493b3) (w 0x118c29483e51b7e 0xabc58a8393077a 0x1be21f2c7790f82 0x2af626b8463840e))) (q (q (w 0x26a4117823907c9 0x35c21f2c7b10f1e 0x2b0604a8235084e 0x1f0417f839308ce) (w 0x27641f289a90ef2 0x1ec43fa878f1012 0xda453c43e58f9e 0x105420d83cb046a)) (q (w 0x1441c98dcf0e5a 0x1fdc140895088cf 0x20266e7872d083a 0x1fd43bc812308cd) (w 0x20261f6880888cf 0x47a233c4670f81 0x1f0458a89d9812a 0x1fd43bc812300a2)))) (q (q (q (w 0xd46cd446788ce 0x2241b3807e95bf 0x262e4c5896686cf 0x119e3fa89a908cd) (w 0x2f624d4c2810c29 0x81c7184b25840e 0x2cf64b987c0965f 0x5f45aeca210f81)) (q (w 0xe4c150417d967a 0xd401887c10543 0x111a59ec7b10fea 0x117428082cf11ea) (w 0x183c34b844b175a 0x378222ec61110ae 0x18143968235084e 0x22c33982a51b32))) (q (q (w 0x215c3f7845d0fca 0xf4410281fd0c22 0x1c3c59e87c10726 0x48c16282bf1c1e) (w 0x1f3c2d1889d0c5a 0x1fd41f2846702fa 0x2c34387445d8f62 0x2540a786730e72)) (q (w 0xf4458a8adf1b32 0x9fc39687c1083a 0x5f411085a308ba 0x1f6c3d887f508ce) (w 0x5f630885d507ca 0x1fdc39689b91129 0x8ac140827f012a 0x48c1108213122a))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc5e4872c88bb 0x147c48a828104fe 0x53c0e181c108ba 0xf020a7c2210246) (w 0x1fdc39689b9083a 0x2454115828104fe 0xd401882210426 0xf94091817d029e)) (q (w 0x376a0a7c7b10fea 0x10e453c417d8b6a 0x2c5411a8bd107c6 0x45a0e1c3d10726) (w 0x106c1a680b71732 0x10cc53c8dbf0772 0xe4c11a81c30872 0x50411087c107a2))) (q (q (w 0x1ec41f28467029e 0x53e29881178fea 0x4fc3bc8c85022d 0x22343c741c3812a) (w 0x45c0e18123012a 0xf8c1b48dbe8387 0x8ae1c98b4d0796 0xda6246836f078d)) (q (w 0xf961b5836f0799 0x157a22ec05115e9 0xb3c1e787cf05e2 0xc32233c7b10726) (w 0x11f43e745019662 0x24a233c11708ce 0x264423348f58a42 0x2ae20a7c14f0daa)))) (q (q (q (w 0x45c0e1814f1982 0x38320e1c7b10f9e 0x26e6213846780a2 0x2b7e20d84150011) (w 0x14429a88090d99 0x2bd6041870e9013 0x2a820a6c2af0299 0x1de2550c7e50896)) (q (w 0x2ae20a6c1c3029a 0xc4157878f1012 0x1de4091814d006a 0x1f3c3d881170386) (w 0x53655087da806b 0x20261f68cad0f9d 0x2a863fb841d077d 0xc141818c111c19))) (q (q (w 0x2a82181c6d510ae 0x84c3968095142a 0xc163c78d6110e6 0x2c34339808b0e1d) (w 0x202455c8095015a 0x202629986d70bae 0x2a860db81b10d7d 0x1b14000839116e1)) (q (w 0x16d43018ca50dc2 0x172c55182db1542 0x20243f2814d0896 0x48c3f78305027a) (w 0x184c31a87cf0726 0x14cc365869d0dae 0x70c01a814f0fb6 0x285201ac7b1022e))))) (q (q (q (q (w 0xd43e041178426 0x3c413180f8806b 0x53e1bc8d52829b 0x36fa0e1c44d1455) (w 0x10541dd42638866 0xe5c05683ba860b 0x1a3c4a686848723 0x6bc0d6822c8d8b)) (q (w 0x11345b58e269013 0xc404682c8929b 0x84c04c89608593 0x28ae14382ab142b) (w 0x1e2a59ecc130f99 0x2dae34388b70a62 0x328a5c2c401088d 0x2eb61f183630682))) (q (q (w 0x2ac1f1834d0849 0xe4c15083b91732 0xf9c6df442587a2 0xe4c0468bcd176e) (w 0x8ac1dd4c1187a2 0x302c35784251822 0x1cd41c983d112e6 0x2d02212cdb3089a)) (q (w 0x2eac5164c118b5e 0x116428a87269757 0x15244dd86e30d2a 0x1e0c25d89850e4f) (w 0x9e41428d3a9863 0x81c2dd878909be 0x127412547898556 0x1e342d08a2112e6)))) (q (q (q (w 0x104c5e68ca2997b 0x16842a98dcd0832 0x32f41c983d10f1a 0x109c42e4cbd8efe) (w 0xd1c5cc8b49040e 0x125c27b485d8636 0x217421183251aea 0xc418485d82ce)) (q (w 0xd1c45c82ed0086 0x342c239844d059e 0x6f442e8763093a 0x16842a982a31aee) (w 0x302411f82730efa 0x1614295883301ae 0x1e3465e877f1636 0xd1c5cc8cb2837b))) (q (q (w 0x2c746ae84311946 0x1dfc2d08c09037a 0x2c6c2c2852b1066 0x27aa0dec0d70f1a) (w 0x105c651843709e6 0x6f438b8d391262 0x1cd429588331636 0x1dfc2d085530b0a)) (q (w 0x7bc50d41bd8f1a 0x133471c8b1d13d6 0x1dfc2d087350996 0x7bc0d4423f8f1a) (w 0x97e58e89eb04be 0x38e420f8d7709a5 0x2c6c0de81c104be 0x20cc3c6877f0e6a)))))) (q (q (q (q (q (w 0x1e0411f85850a56 0xfb429e8968837b 0x16842a98c271262 0x1e34555877e8383) (w 0x7043cc8716847f 0x26143c187350706 0x32f43c681bd0efa 0x1dfc52b823f0f02)) (q (w 0x2eaa0dec78d0b42 0x1a9c30f815514ea 0x5540c741c1945a 0x109c11a418f8556) (w 0x1dfc0de878f181a 0x1e3c389823f8706 0x1e3c1558475037a 0xaac3c7425f837a))) (q (q (w 0x175c7234831837a 0x33b456d86f71067 0x2f6410281fd0c06 0x2c1c584842b0e22) (w 0xe0c26c8c0d07ee 0x6f43c788310f0e 0x21fa42ec25f0efa 0x207c56d85111936)) (q (w 0x1a143418853104e 0x2e34223820503fa 0x1364606842b149a 0x1e1c42e89698706) (w 0x97c3be81bd0f1e 0x1cc586425f9062 0x31643c14073870a 0x1df41c18b9d0926)))) (q (q (q (w 0xb3c69089849063 0x1a2442986bd1782 0x1e141fd89670d0a 0x217638b838304be) (w 0x35644c2c2f7167d 0xe4c1e8878d0772 0x1a2445f8dea94eb 0x191c4718635104e)) (q (w 0xf2c17883090ca2 0x8fc26f8a75059e 0x1df41e883930556 0x6f43c7878710ba) (w 0xe0c3bf825f0f0a 0x109c59a423f8e2e 0x126c24984d7181a 0x97c3c281bd0f1e))) (q (q (w 0x2c2242ec3830efe 0x65253ac44510d2 0xafc129820503fa 0x2aae31a861f0586) (w 0x305c17a80470615 0x29d470d8637136a 0x2aac328868f0dee 0xaac52683830f0e)) (q (w 0x7c4048810a967f 0x345c44d823303de 0x1dfc32886f71062 0x97c3c282ab0936) (w 0x2a72418c1bd0f1e 0xb0c0fe8ae1008e 0xf0c41886350bae 0x2cfc0a8885d078a))))) (q (q (q (q (w 0x59c1e8877d0556 0x1dfc12f81bd0f1e 0xbba418c23f01ae 0x2d34086877d084a) (w 0x11c0608095013e 0x7f41398ae1002e 0x350c16182bf0dfa 0x1cd431a85d71556)) (q (w 0x8fc06b81670f0e 0x20c4155849b0efe 0x1e3c3c6825f0f0a 0x5c4da42ef837a) (w 0x8d43be8a75169a 0xbbc3478445084e 0x1e3c3c387351062 0x1dfc12f8785037a))) (q (q (w 0x2b84129425f8706 0x109c58b88fa85df 0xe4c0288383046a 0x97c3b1842587a2) (w 0xc05b48318efe 0x20c6418877c90bb 0x269a231c71308c5 0x1e0c02487870f22)) (q (w 0x2e743c184bd1062 0x135c26f885311ee 0x2e344f986850d0e 0x1d8c0de878f088e) (w 0x1d8c103838304be 0xe843a9404984be 0xe0c0288c230182 0x23dc36185d70ec6)))) (q (q (q (w 0x35c60287138d76 0x97c3b18383047e 0xe0c17a88dc93e7 0x11142c382c294eb) (w 0x194447186350d12 0x180431e8a748b0f 0x1e0c3c383ef07ee 0x137c5ce85871062)) (q (w 0x1e3c02489f309ae 0x81c1c18475037a 0x29ea024c25f0ec6 0x1a8412a45878d82) (w 0x1c4c5c642558c3e 0xe0c10384d908c6 0x1e3c231c7630f0a 0x1240de823f01ae))) (q (q (w 0x6bc15f404984be 0x1260248780837b 0x20d211fc64b1851 0x1b8c34e869509ea) (w 0x23a212fc44b0dba 0x504236846f0692 0x192e023831089eb 0x162c37b82550de1)) (q (w 0x1a560668ca284ab 0x14a2077c0cb01dd 0x1b8e04683c907ce 0x1b8c1dd822b0779) (w 0xfaa115c44d0726 0x36fc21980d311ea 0x34e1c983b50762 0x87a371c0050455))))))) (q (q (q (q (q (q (w 0x125429484f90342 0xf2417e83e71c72 0xf9e18f839318ea 0x2540188bf91b41) (w 0xf9c35782eb077a 0x11341c987350dc6 0x11ac24c8da087cf 0x2f441dc8095069a)) (q (w 0xe4c1f38ca31b7e 0xf9e1c98985089a 0x276c02883030f29 0xe4c3b186d51322) (w 0x13e2181c7810a5a 0x12340ae836f0876 0x126422683c50922 0xcbc49b8ca28dc7))) (q (q (w 0x18e405d82e3043a 0x11c26b85a9091e 0x264435e830f0a06 0x11441cf86d50da6) (w 0x2fe409d82f10706 0xbdc069846b0972 0x1e043718393079e 0xf9c6058db30d5e)) (q (w 0x14d41818499089a 0xfb4656878081a7 0xf9e410880e8607 0x18e61e88393078d) (w 0xe2c59483250842 0x2eb402485610682 0xc0e3bf83030f16 0x136434e88270965)))) (q (q (q (w 0x10862888bd48683 0x12ce21984391945 0x1b8e22283ef108d 0x24ba389c43b0f1d) (w 0xddc220482185a2 0x15453948318856 0x113424c8c0a91d3 0x27c3c883a291eb)) (q (w 0x24de596887e925f 0x1d8a4c2c2fd0795 0x10c02981f5189a 0x1ac0868dc9010a) (w 0x1bf41a5833f016e 0x12cc4d183b90776 0xc00583cd084e 0x1b542fc88570726))) (q (q (w 0x23ea042c5350dae 0xf2c1e482f1084e 0x276e70b86b891f7 0x31b24f9c6ed0976) (w 0x15247024a7398be 0x29bc3444a758092 0x1e0c1c18051088a 0x1e1424d8bd70ec6)) (q (w 0x1e0411a842714ea 0x16142b085a312e6 0x2c46db4a758092 0x2a761c9898494f7) (w 0x1e0453a8cc10f15 0x26ee2a489ba9557 0x2c5e1c98aab0775 0x214086803b1b91))))) (q (q (q (q (w 0xe4c53d89850f0a 0x21658b8a750f16 0x2dc005847d17a5 0x264456286fd010a) (w 0xcfc1a5852d0daa 0x1e041dc8bbb059e 0x29d43c583930e6a 0x216555831b162e)) (q (w 0x5d205bc00b10b9 0x40a042c0850966 0x1ac39c8cd9199e 0x31fc2db4175821a) (w 0xf443c587351572 0x1cd40ba8a7b010a 0x5d41f6887c82eb 0xc440218ac50dfa))) (q (q (w 0x308c3b1830905e2 0x1e0429a86d51322 0x11f604283d10f16 0x292c6ea8b2311fd) (w 0xc44023847d0e2e 0x1b5442b89910f0e 0x1e041e8878b0a6a 0x1dcc584447d810a)) (q (w 0x1e1c6ea80c1088a 0x1b5442b86d70bae 0x1e041e8878b0a6a 0x105469e44b3810a) (w 0x32c0f682b68b6f 0xade08681030212 0x204181836102e9 0x10c2db8ca300de)))) (q (q (q (w 0x1c5c02686fd021a 0xbe40ba40818966 0x40c06480e50d5e 0x16c086804300de) (w 0x2ae2072c04d0dfa 0x2040728ca3082a 0x12cc38b847d059e 0xbe434a81028103)) (q (w 0xecc53d817500d6 0x13437e810d0102 0x12cc38b80850086 0x14d436b85d70182) (w 0x368404283d10f16 0xe0c04283d10f16 0x2c2455840818f02 0x5d64da8b0881cb))) (q (q (w 0x215c05f8a370f0e 0x20429a86d51322 0x2141e8878b0f02 0x1e1c4da8ab08607) (w 0x215c04b83030f02 0x1e2c04085350daa 0x1402181c08507a2 0x2fc181847d8ea6)) (q (w 0x1b5c36a85d71322 0xe4c1cf80810a6a 0x20604283d10f16 0x175c1c9839f08f9) (w 0x14d436a89910dae 0x2fc04283d10f16 0x3964da80e48607 0x215c181847d812e)))))) (q (q (q (q (q (w 0x1e043c385350daa 0xcbc04283d10f16 0x2aa43c543038102 0x1dcc259c08507a2) (w 0xcbc3c087871612 0xf445b545018102 0x1dcc5588695810a 0x1e0425987870a02)) (q (w 0xb9c55c43038606 0x43407880c90d5e 0xbf453d80630836 0x3c604083030e2e) (w 0x40c0658d4708c5 0xf401d810d00fe 0x1e0439a80f10602 0xc0c38b80630636))) (q (q (w 0xf61c983cf0102 0xfb44c88acb1589 0x25429a887d0daa 0x1bf402683850966) (w 0xf443c58781007a 0xe0c3c0403d810a 0xf42138695088a 0x15645a4403d8f02)) (q (w 0x2161758ab88103 0x23f2078c03d0e25 0x154c2cd8c2703de 0xd7c6f58afc8607) (w 0x9cc2c084b90a06 0xfb43c382a30dc2 0x1b5c31a8553065e 0x1b4c35e86d510ae)))) (q (q (q (w 0x2dc41ed83830a6a 0x118e024878b0f1a 0x8cc24582c90309 0x302405b84f716de) (w 0x43407181048593 0xb3c55c83cf0592 0x7d45b48ab51942 0x135c281850b0972)) (q (w 0x1443b184630b3e 0x2dc470686fd0086 0x1cd43c38383188e 0x3c41f68393073e) (w 0x1e3c2a9832f0636 0x1b5442b8991007a 0x1e3429a86d30d7a 0x38e3c080490f16))) (q (q (w 0x1e0c0698c2f1ab5 0x135c6a385030976 0x1cd42cd859d0ab6 0x1d8c02186d30d7a) (w 0x13437e806300a2 0x14d407883831c1a 0x1c5c01e878f0726 0x2a1a069c0e30802)) (q (w 0x313c2b182c983fa 0xa8c37082c3198e 0x1af41c18b7101a6 0x14d436b86d30c6a) (w 0x1e1c3c085a707e2 0x1e2c0718561065e 0x1e3a069c0f1046a 0x169a071c03d086a))))) (q (q (q (q (w 0x33bc2cb8afd0ac2 0xf6c1e782f106d6 0xe7c3c3878116e2 0x35c01e878f0726) (w 0x1e2c29686d51322 0x328c1a980f1046a 0x2dc2071c0d301c6 0xff4231c3f1108e)) (q (w 0x328c3c6878106a6 0x1e1c07185590aa6 0x8d43c5803d0f1e 0x222071c0d301e2) (w 0xa740e2808301f6 0xfac25c80d516d2 0x328c1c5850303ea 0x211c1a9835f18a2))) (q (q (w 0x311c70686fd0086 0x215c35e838316e2 0x1e3436a86d30aa6 0x10041f983ff0a6a) (w 0x1e3c1c987870f02 0x3c411a878b007a 0x38c38b80d307da 0x35611a878a81a7)) (q (w 0x27a2071c3c50b3d 0x1ae4078c805102a 0x13e20e2c4bb0a06 0x276c28244b383de) (w 0x1264685450189b2 0xd2c1764559889a 0x12ec49c402f805e 0x1a56402885305ae)))) (q (q (q (w 0x1abe04e801d1119 0x113425246fd9192 0x5b40a88493092a 0x308c18684ff05e2) (w 0x1c7224ac05102ce 0x1ce63bf87178132 0x102a3a9c5150e8d 0x23ba18ac411062a)) (q (w 0xa1c38d440b873a 0x11b40e382408823 0xe644a541c78286 0x241748e4a90bb) (w 0x2bc01b48ef828a 0x13b43ac800e9273 0x2a4057831c8eb3 0x276e6df846a9297))) (q (q (w 0xd3e1a7834b1731 0x21fa49dc2d71275 0xafc2b681d1066a 0xcd65498a97058a) (w 0x253251bc0990181 0x86c18e494d892e 0x29d61218145047a 0x202c22186c70889)) (q (w 0x202e0238b3a8d8f 0x1804676838f074d 0xea253dc63d0c8a 0x7f4673492f925e) (w 0x6c42b34a879c42 0x36ca549c285057a 0x6e402c4aab8932 0x6e625484c880b3)))))))) (q (q (q (q (q (q (q (w 0xf9a1b4c2f706d1 0x1c5e143e7886e 0x1cee2a9873a8993 0x3ca428c2d710a1) (w 0xccc51e40f3821a 0xcd628d83348667 0x532027c167009d 0x80a28dc111176a)) (q (w 0x2418e4203850a 0x2ac606680c9147b 0x1134665813f1a21 0x27ee0cb89fa9597) (w 0x15a62a583db0ad1 0x1dcc58bcced0181 0x10ac5848b3f8632 0x2cfe59f865696d7))) (q (q (w 0xd425b7c3f707de 0x116a5d5cb17008e 0x109c5a6445b835a 0x2d415087b2975b) (w 0xaac12a4bb585d6 0xaac5738bd49787 0x2fd60558bf495cf 0x30025fcc4ef12fd)) (q (w 0x6e42814c298492 0x31363b9896c988f 0x11fa636c9311791 0x2d2263ac1d503ba) (w 0x48c4ee4c7f87ca 0x328e10589209937 0x2f5211fc23f14ed 0x382265ec48f09ae)))) (q (q (q (w 0x4961038acd024a 0xbd20e0c4d90381 0x145c4e54a7b94f6 0x4a407388a50cd6) (w 0x201444240e78142 0x9f42f1488590a6 0xc69448a599ee 0x11340d28b410636)) (q (w 0x16c62d88cb69397 0x532093c12706a1 0x2e64236802f0276 0x305a667c44d0a36) (w 0x33661d483a5071e 0x215c45f8e1b1bd5 0x1b2c36a8635104e 0x339e15585350dae))) (q (q (w 0x2b8267bc6fd1add 0x38641e74d0b840e 0x342c00b865f05fa 0x2cb40a8842709ae) (w 0x65452082530eaa 0x1f8c3f581af0e56 0x1efc67b8ce70f1a 0x20dc2eb8c7b0fd6)) (q (w 0x1b5c31a89210c3e 0x1e3629a86cb104e 0xbd44828cef10f9 0x17ac2f686010c86) (w 0x94c56c81590bce 0x1b544c8819504ae 0x6bc3658827117e 0x18d4490883719ee))))) (q (q (q (q (w 0x1b5c2eb82ab0c3e 0x11d46738c7b0a6a 0x31241fe85648bd7 0x152413c8ad910fe) (w 0x1b3440a85eb0acb 0x209c45f861f106e 0x24840d782ab0d96 0x31ec29a86d70c6a)) (q (w 0x1b3440a85648bd7 0x22fc36b861f106e 0xaac29a86cb104e 0x36c43834565835e) (w 0xcbc655820b05f2 0x5c2f3867f0c02 0x2b640a88ae102b2 0x65448e825704a6))) (q (q (w 0x1dbc52085650f1a 0x22fc3db87850e46 0x33dc0d786cb104e 0x187c31a8921106e) (w 0x14d436b85d70556 0x95e2f58ce718f6 0x1e422b2c41d15a1 0xb5c1d4819d0676)) (q (w 0x31ba33fcaaf0bd7 0x18f445686010dce 0x11dc3c882f5033a 0x2b344b2837f06f2) (w 0x1ae428684890a0a 0x12ec10385f10c92 0x1e42373c2d70d2a 0x259428a83550256)))) (q (q (q (w 0x2014471819d14ee 0x173c2e9840510a6 0x14416b80c10f3e 0x10166768a708257) (w 0x9e415382c11905 0x1e362e186c08583 0x29c61fc80d30ef9 0x48c3758b010385)) (q (w 0x17cc0b68c7102a2 0x69256cc05111ee 0x168c6ab4b0185e2 0xfe42c285611862) (w 0xf43be87810092 0xca424e8782807b 0x30c63c080490a8a 0xe8a5bcc53916f1))) (q (q (w 0x1e0c4298141139a 0x2de44b383290d0a 0xe3429182f11862 0x1e041e483cd0a3e) (w 0x3543be80490006 0xf43c7852b0876 0x1e045388048807b 0x1ffa01ec03d0f07)) (q (w 0x2a1c3c241218242 0x205435e89b5169a 0x1a143448e1d0c6a 0x1cd41c189670d1e) (w 0x1e0401e87830f0e 0x12429580d50efa 0x209c4268712807b 0x109c06ac4430d06)))))) (q (q (q (q (q (w 0x1e043c18049007a 0x12406a8780807b 0x27da06ac4270f06 0x1e0c028838315f2) (w 0x1e0406a803d0ec6 0xbc458789a6807b 0x3561e483cd071a 0xcf201ec03d0efd)) (q (w 0x10043454713850e 0x2b6435d468b850e 0xe0c5ce84d7180a 0x378c4b64735840e) (w 0x18d42408e1d136a 0x1a1440a8a970d1e 0x1e043c3876392ce 0x1dfc1e8877d0f06))) (q (q (w 0xc1a01ec049007a 0x12fc162850d0366 0xd5417a4049840a 0x33b418683110c8a) (w 0x14543d542f5817e 0x3040ce80471016 0xcd619a8446860f 0x22f40e781d308fd)) (q (w 0x14d4365869d18ea 0x1e0e15485b283a7 0x1e1600f8025149d 0x1e0401e8cad0f15) (w 0x1eae5918b6e8f1f 0x110c222837716dd 0x1b5c36a85d710ae 0xf43c587870a62)))) (q (q (q (w 0x1df40698b52939b 0xf43c58781139a 0x34c3c749cd8efe 0x32b2069c77d0efe) (w 0x1e04069877d87f2 0x32323bfc03d0f16 0x31441af82d7040a 0x259c1c18b6f1942)) (q (w 0x1dfc5d588690d56 0x175c4c888570d7a 0x14c436b86d50da6 0x27343c0878701a6) (w 0x380a01ec03d0f16 0x7244eb40d385e2 0xe601c81648393 0x202355c80b0261))) (q (q (w 0x1e441d34081864a 0x5a61b68168864b 0xdb64de8c190485 0x20323bfc3fb0f5d) (w 0x9940d447819116 0x10e4219875a84cb 0x1f41b947878f6a 0x18c3c3407d8076)) (q (w 0x874076870886e7 0x6a432d855d01a2 0x1bc036806b0eb6 0x16c03180610e92) (w 0xdcc086810906e6 0x21c1b0804081a3 0x38440f381e300fa 0x1f63a482b30352))))) (q (q (q (q (w 0xacc03e81a104d1 0x334081407d8e92 0x18c086807d0eb6 0x1f603080d106e6) (w 0x1f432d80c90205 0x1f61b9805b021a 0x99c04980eb07d5 0x6a432d839d04d6)) (q (w 0x1b403580ff0eb6 0xdcc068807d00de 0x1d24030806300b6 0x24e4ab896680fb) (w 0x202066c43714b5 0x2ac18e40818862 0x282c51b40d18162 0x1d440ef40eb905a))) (q (q (w 0xac40eb84e702ae 0x55c52181de81db 0x3fe15881d709ce 0x315a0ebc43117fd) (w 0x3041c7801f0662 0x76c5e089c1088e 0x1b5c2eb83fb0136 0x1b5442b86cd10a6)) (q (w 0x22d455241df8a62 0xf42e08ba083c7 0xfe4200871a84d7 0xe7610f885c86e7) (w 0x157627c81971849 0xb1232dc4971595 0x24641d44709908a 0xf7613a83dc8e93)))) (q (q (q (w 0x1e1e0fb8cb71b81 0x1da2205c40b0025 0xd345cc478b8e6a 0x11346ce891305d6) (w 0x1cd43b3478f892e 0x222e39a8776908b 0xe2a45ac4d51849 0xba4004491386ca)) (q (w 0x368c49e831c85d3 0x1ffe43087fe9233 0x1e52430c2810ead 0xb6c04e811d0c92) (w 0x1fec0cf411d808e 0x67e12488810532 0x367a3fdcb071b3d 0xe341e349c18b6a))) (q (q (w 0x4453f82f1084e 0x244a008c3f90652 0xbdc1f34329868a 0xa14302434589da) (w 0x146428888d0878f 0xa040508b770502 0x1ffc3c943e78976 0x1e823ffc4bb080e)) (q (w 0x23463b487b501ce 0x1ed2489c28f0479 0x2fc24e6c7bf0db2 0xefc28682730a3e) (w 0xb3c361841d11b6 0x88c04a87390c62 0x14408f8a6f1326 0x2cac46887b50706))))))) (q (q (q (q (q (w 0x47e01e8207139a 0xf3a468c41d1629 0x14da4c9c2f70872 0xe0c028822314de) (w 0x12e458d4537840e 0x275e3628966939b 0x23ea4fbcac11629 0x28de1c188fb80a2)) (q (w 0xf42e985370181 0x1443d882af14de 0x29be157803c94b7 0x24aa538c393146d) (w 0x24ae25d8805102a 0x2a1e3b580e70f85 0x2a5e3bc80e70fb5 0x2a9620b841f1839))) (q (q (w 0x289a560cadf1775 0x1ff2513c71b015e 0x280a57ccc1b10d6 0x84c4ae4a03812a) (w 0x59c2288a9692bb 0xbc4326830c961f 0xd2469480031682 0x48c0e1846d059e)) (q (w 0xe7c050805113ba 0x125c226856102ce 0x141a595cb0f0fb6 0x20c4f2870f070e) (w 0xd0c0e181470052 0x30941a784b90692 0x65c0f281f1116a 0x183c35e89cb1136)))) (q (q (q (w 0x125c4a684d71656 0x158458787db089a 0xa60b38221073e 0x29e41cec0050739) (w 0x13c461284cb193e 0x141e22681970342 0x13e45a0831b1af1 0x141c45ac44d1136)) (q (w 0x1f041cf8497129a 0x59c01487f7152e 0x26cc3fb40298442 0x215c3d545078f9e) (w 0x1aec36085d711ee 0x34dc38747ab8d86 0x9cc498853b1166 0x1d1c2c0857b0246))) (q (q (w 0x12e45ca84490a3a 0x1eac37c850d09ae 0x229c3cc83ed0e5a 0x84c3f7876105ae) (w 0x279605083830936 0x2c3402182b70e1d 0xf1447185d50616 0x1bac307861105e2)) (q (w 0x48c0ae81f113ba 0x11b457882cf005e 0x126c1cf87611732 0x253422687c10142) (w 0xade01487790ab2 0xb0c06082a91899 0x9d413e86350bae 0xe0c28487090d86))))) (q (q (w 0xfb415b872c8617 0x2e6416788a70f32 0x253426b830b0972 0xe0c3f789e50fb6) (w 0x1de428387cf0142 0x2c3457a42b78052 0xcfc44d85d503e2 0x277417686eb0c22)) (w 0x5040bb817102f6 0x2e64236802f0246 0x28424d839f089a 0xbbc0290ef2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3284996),(3,163),(4,119860593524869),(7,119860593524871),(8,7969961782488666480725),(9,119860593524883),(10,702641815212294172),(19,762603102947862041928107458564),(20,76775977064478448810369065),(22,1121523314164293729),(23,14228693133),(26,139649050722388),(28,126455515504777),(30,1474612),(34,153935184994309),(36,13578407095646212694025),(39,111233277801860082050605073),(43,1121523314164293758),(44,1207024624592855044),(47,11275468809),(50,53331011903508),(52,108313439338637),(56,837764099563708551),(57,53332488126481),(59,227057674731558),(60,28186230832),(61,53332488470545),(62,1026907036435193956),(64,1153061707776221399),(66,8449599695888791535749),(69,1040449722765156487),(72,12081062043),(73,53332488470588),(83,378330957880664068),(91,98966516703367),(92,995412076687171719),(93,1040433780048076967),(102,9408956492909435781240),(103,27917778992),(104,117108525670534),(105,122060219768903),(106,549710667369522897871356592169),(109,1950091625946628101),(113,77078245444445487419154622),(114,106390158076516981515984900),(115,55531041890345),(116,215511124787271),(117,562979093835128840),(118,128461577598996836237328431),(119,6936818032816577216652),(120,15385147566807593812028),(121,544757697290689814531754999892),(126,8228238752157111845004),(127,128462463042712374295805999),(131,1711554783766814797),(136,16913375373),(137,1837528577726980174),(138,1878069770868924493),(139,68727597342756),(140,1148557009912176828),(141,1711436585126076507),(142,486444291603210245),(143,8412679166899134406697),(144,4612172463818771497045),(146,89464421816121636306608136),(147,224853684985893),(149,3911164653920785244180),(152,10773132750418941878276),(153,10773348923201055662084),(154,732948758531360015135107252228),(163,810742502202318980),(164,1387155418031472676),(165,828761849185280148),(166,623988277361513036796581281932),(167,37480611550193828399554588),(172,1324114368627277863),(177,175930249445405),(178,126455515504774),(180,15436669071),(181,202317387923473),(185,95668787273862),(186,4685950429615417294852),(187,42208039777969062155827659634322874421),(190,175928974475268),(195,76473118411300978417803400),(199,69825901346857),(202,307041168527758110209454997532),(204,477413449627172868),(206,1531279404348096532),(207,76473745537547439686525062),(209,1387212600152334356),(210,9371990951566763475142),(211,53332488454192),(212,102266259734690),(220,37480722248663321169739820),(221,1031448572636569773),(222,175926021595181),(224,572013784303386665),(225,1121523316177797284),(226,4612181469917105127484),(227,70126147164347284642439316),(228,130302598029444),(233,66527366266927),(235,140202431152343),(237,12544222866021097381908),(239,544993835538358301),(240,9408961000907847622825),(241,871612550262739617530111500308),(244,1819630179707600959),(246,7047444454062500708488),(251,175930383654953),(253,175926021578769),(256,1783483730447704105),(257,175930249420817),(271,102266662445202),(273,15975119085003753037832),(274,1387141674136010772),(277,4685803661178187157829537433280644),(281,75566682310035130728202418),(282,136904097587413),(287,486444290798125097),(291,170428463538214),(294,16644513845),(297,170428396429350),(298,4686022494356817559590),(299,4686017988558100111400),(301,18925707291),(302,124826092160020613624643610),(303,14056914439506230026321),(305,8449613206687674122437),(306,1130507421997170850),(308,1144036362821042318),(309,116560313417749),(310,105015844151461),(311,124258908332187),(312,125358017388679),(324,14020912673430744506413),(327,851279847053607069),(335,140203706269883),(336,1121514519011033236),(343,125356473065513),(345,140200551743650),(347,628948804112617302762770047024),(349,69822545502228),(352,572025879401029680),(355,887298196832829572),(356,61146678568815328171471639820791849004),(357,3006815),(358,124804368744580),(367,12544168821175965876229),(369,99143871148965503710101574),(372,1031444175261311109),(374,116561924366468),(375,93695514430676813738213380),(378,1477236758575349781),(383,1121523864994226360),(384,126457663250566),(385,9445881522747390787746),(386,8080646798916378140820),(387,7221379702755242727682439632977940),(389,33249445013557113939951636),(394,12839492374438441811996),(396,1837526928123871308),(398,9798992004),(400,3984951637365066612804),(401,932334193106534532),(402,841831266384576189692098281476),(403,4021845121114304888878),(404,16040730765),(405,572025879065829446),(406,1035946675981164678),(409,307041169708493863709477290012),(410,7708187255893969360901993266790460),(412,881443836964103230413219414052),(414,563005485268566045),(416,1860056472005165118),(418,9445881510652360188111),(423,1121523316177870989),(424,3350532),(435,7637744768020833730696),(436,70126220951342823417462991),(438,574473397238435683150463410340),(441,954848891298914397),(442,26391030841364),(448,1657385142790660173),(456,990910679572979859),(462,76472897005353140395344005),(483,15089999660526044921902),(494,169330495414325),(495,1720444884831576111),(496,37480722248671019294900268),(498,131406136795343),(499,68726255427637),(500,7600851279873414643848),(514,459413896471044117),(517,8338856175002692501651),(518,307041169819187842248950251548),(520,954848891298807869),(528,210015244632147),(530,1121514519010222121),(535,1576329145188327502),(538,140202431127709),(551,15436906723),(553,564567156693471044646867304605),(554,102762421355449467036540948),(557,13134568224772871036973),(558,162734633459748),(559,14021128846212858257453),(561,311998673296368287167057346636),(563,13909844948905871671337),(564,71637304308265030409142420),(574,106390158076516981515984917),(576,8389361709),(577,1040450825162973383),(580,162730942472230),(586,812178135432517987165048176681),(595,1819524075560099884),(598,195720251220036),(600,202317521985581),(601,139654017433791),(602,32988570222600),(603,14094924830806597222462),(610,1603350193599430733),(611,636377653938286083874718392489),(612,1153061707238965408),(617,1148557009912258750),(618,138554371571884),(622,196819494387759),(626,14093884496543895789647),(629,13503584176538181550126),(634,76170886956420411069636741),(635,131407076245678),(636,139654017433774),(638,118211593625671),(640,4685959440113609506864),(643,1144052852273618997),(653,76171071383303461140668564),(667,4685927911614461583381),(670,1032519071120181582840877195332),(684,1139537714687090857),(686,5152323846001486377415899455324328),(687,180326417088580),(690,9335020892328060952733),(692,1711436584253612092),(693,37783433354946639397535773),(697,9482766002593493065876),(707,235311394046032),(712,9482775003198496850098),(724,3186692),(725,972894630654484501),(726,3219460),(727,117661570228358),(728,14905446648647250255913),(729,1751958533056086060),(730,3317764),(731,8080633258976881049740),(732,76171514145718916993065096),(733,4686036005155565453360),(734,180333128196166),(735,23624130657),(736,98966516178965),(737,28790497372),(738,176478864670768),(739,8781695141208057561256),(741,1612464595372122159),(744,3449113),(746,3514649),(747,3547417),(750,3514653),(751,3547421),(753,1319612968828518444),(756,3252519),(757,841832173853807739499683414020),(758,3350823),(761,3449129),(762,180324604715016),(764,3547433),(765,14499618257035206238254),(766,1751958535203831884),(767,999887088206897294),(768,1769972933713313868),(769,1819512527466643500),(770,1842030525603495980),(771,1806001730732277836),(773,1144002826575265808),(774,1860056472005361705),(777,3547445),(778,279256165802983460),(780,4686022485557972975654),(783,3547447),(784,1824016129241759820),(785,1612358492500041798),(787,999903581619495047),(788,233649442463782),(794,3547457),(795,3252551),(796,1121518367436087494),(797,3318085),(799,527425932573040667241065750621),(800,3285319),(801,3318087),(805,180325276221445),(806,22078980104),(807,197367706468360),(809,3318109),(810,3318111),(811,1783483732595425356),(812,756685010740740136),(813,75264155698213594986782852),(814,954843394345042004),(815,1134987379439861884),(817,1153061709319880894),(818,4612068869479248314397),(820,38387195238944506735353918),(824,126034981261807824027689037),(825,1143994578694602878),(830,117657543164036),(831,7221379650167043433489307002896388),(837,563003285104361501),(838,80273342496864),(841,9482765988851342614706),(842,1878069770868924436),(843,3481957),(845,1026939476591943827),(846,3383655),(848,3449191),(849,3481959),(850,8043708269820587851908),(852,1878056575655616589),(853,1918659564042113327108),(855,66524010323973),(856,175930249486377),(858,311994441502579288907440308268),(862,3481969),(863,8120664112),(866,1589824000480419869),(867,871547570499917315161912098860),(868,1117012568181407864),(871,4612235524108890841148),(872,70126147164342885991891080),(876,68726255165481),(877,66524480446484),(879,15385147558008749203476),(880,8120680508),(881,7139720173415401212078179773694028),(883,4612163455518930968596),(885,1121523316177813670),(886,202318528946193),(892,202317522280496),(894,153939748495365),(900,495455338007855152),(904,15053020599040051159118),(905,68726255525917),(907,117658213589013),(908,1144039658134085701),(915,38388006945227194952753220),(919,27179327509),(921,1153060607123431581),(922,1121523316176986153),(923,8120680465),(924,117659825045525),(925,77078355976275195363303572),(927,11363649242107861958661),(929,1153060607526084765),(931,30528992813381748808515604),(932,1481734860644581396),(933,75264081708555524902273188),(934,238052656455721),(935,8560320698774942154901),(936,1612459097813557295),(937,30528439411059537521967124),(938,210015244501051),(939,563005485268828220),(940,631421661876679606973020651655),(941,1026940575633997924),(943,195719848419405),(945,563008234047897685),(946,8117540287063797440669),(953,3252233),(957,1153061709319880919),(958,68727597703253),(959,9298113844446847803421),(960,66526158225461),(961,1751958533391728684),(962,544973491284549637),(963,14906410433264178602025),(964,314474552821514205307871805481),(965,9187519006129723342945),(966,24763965532),(967,76171514154727767864418437),(968,3911092595229719101444),(969,1531279404817883165),(970,180326417072136),(971,7859209291242790887558),(972,436895898468384797),(973,1116972980930379896),(974,68725986926652),(975,414377899525832712),(981,13614174561290706133060),(989,4649079464413937483852),(996,116561924366483),(1002,1387177408666705956),(1007,378340305340170261),(1012,1720444883556614203),(1014,32040297616812779986288679),(1016,539070413779857984603232212446551745069096),(1020,2892057),(1021,96718751519599949393788981),(1022,1720444885033271358),(1023,68726255427613),(1024,15906668685),(1025,1720444882952806462),(1026,3416421),(1027,3023205),(1028,1387137825576951828),(1029,2400265),(1030,169330495422517),(1031,9408812373322977894598),(1032,3383607),(1033,101716705206406),(1034,3416445),(1035,3121505),(1036,202317387898928),(1037,34088887156744),(1038,1878056575655444533),(1039,1720444884832018494),(1040,1531277205324841037),(1041,8560320698775009263749),(1042,1148557009912430812),(1043,3383679),(1044,3137917),(1045,9482775008688068108373),(1046,1387177408264028189),(1047,20669964317),(1048,1585336894333091919),(1049,29061390356),(1050,1612349146651205702),(1051,1396185711593791535),(1052,563009333223563293),(1053,3911142141423495266380),(1054,1148557009912299708),(1055,3137889),(1056,210562987049040),(1057,1148557009912398040),(1058,75264155698213594113777748),(1059,4649056940368151035980),(1060,140202229817554),(1061,140204444410069),(1062,210015244755038),(1063,436899746758688776),(1064,1878056576125411364),(1065,3416405),(1066,3579091739247865643028),(1067,3514721),(1068,66497856833787026402869393),(1069,436900846270644272),(1070,1139534965237276850),(1071,4612140935871996657717),(1072,563005485268828213),(1073,69827377725500),(1074,1153061709319864508),(1075,210015244730462),(1076,193520556744781),(1077,3137857),(1078,69823015305254),(1079,69822344200230),(1080,21542740060),(1081,169328347742228),(1082,1139548157295566941),(1083,3137905),(1084,1878069772278399068),(1085,1153060608666992819),(1086,66526963794000),(1087,32039854985043497118449708),(1088,1139511872942481555),(1089,959370087072440467),(1090,1878056575655247892),(1091,2941257),(1092,1148555359436914863),(1093,76171514154727764642463841),(1094,66524010545172),(1095,228704928890960),(1096,9445872513898734067869),(1097,21476401200),(1098,9335025395928627650708),(1099,846777897163235461),(1100,1387164214594281513),(1102,3416373),(1103,2793781),(1104,25692699239112873404039188),(1105,1819630178432057388),(1106,419245490345932343703533315076959039029252),(1107,3579082728199984545812),(1108,990909030104334357),(1109,1031448570488528965),(1110,3514709),(1111,1148557009912398008),(1112,1153058409375244457),(1113,70126220762169095992148113),(1114,42208120907606267836689755641184895144),(1115,3449209),(1116,436895897662758920),(1117,436899746759081992),(1118,8120680496),(1119,1720444883154198590),(1120,9335052421375286984858),(1121,1711436586065690677),(1122,1531270607113969684),(1123,846777897162416149),(1124,153935184723973),(1125,572025879065509936),(1126,9335025395928627847325),(1127,85838345315539249942134796),(1128,9335174015816043831444),(1129,4612235510911798231069),(1130,1391681012522254396),(1131,106398017173118718021640212),(1132,1445688469291941908),(1133,21475328041),(1134,1477236208819634246),(1135,959364587702091923),(1136,4686035995257209241638),(1137,3481929),(1138,170432825540646),(1139,563017030140674077),(1140,62870636635070971340005509),(1141,279249567927812104),(1142,1148539963320828061),(1143,76473007717344430653874309),(1144,102770058275970783923052564),(1145,210015244607550),(1146,1040457422433755271),(1147,3449161),(1148,436900846270709768),(1149,7969961829217642086441),(1150,1153061709319880926),(1151,477431043759636484),(1152,477413449425846276),(1153,9298203974172413624516),(1154,1837526928593731665),(1155,42706581388693543860147165085721600169),(1156,1139514621721690274),(1157,1130524467044843668),(1158,66498853138076352968785928),(1159,4612235510914550038588),(1160,4612235510914415722556),(1161,55617266225364026950656148),(1162,169328817643556),(1163,1603349094557589540),(1164,66498779238544706290983046),(1165,9335097462319832473764),(1166,139102919516317),(1167,9445872513898264363165),(1168,21475876912),(1169,9335097462319832735908),(1170,2695449),(1171,4685896367176086364180),(1172,9150431836806961201300),(1173,1878069770868719652),(1174,170428463489062),(1175,102762605791365006472347716),(1176,1139514621251829917),(1177,10920927384338228887560),(1178,8560320698774472663204),(1179,7748194938614287743050455615651884),(1180,59244043621148172366184581),(1181,544994935318478933),(1182,8117526762517664342163),(1183,53332488126472),(1184,7464738855454494224234230280069205),(1185,62870636653085369849487502),(1186,38387490427379883442651180),(1187,1711437685778645084),(1188,170432825565222),(1189,99516339626118),(1190,1121527164602982526),(1191,454892702778335252),(1192,15385147558008749203492),(1193,4612172460519632535612),(1194,572025878931578972),(1195,23689936956),(1196,572013780746444808),(1197,169333179981877),(1198,169333179719700),(1199,563017030878871612),(1200,279256165802983444),(1201,68725181497397),(1202,180324605132841),(1203,23623114844),(1204,38387305946432196829683774),(1205,1603372183831986244),(1206,1783483730447679532),(1207,972895731307806868),(1208,4058770141607484588068),(1209,1153058409375523029),(1210,68723637919782),(1211,13023964316573926596628),(1212,21476401193),(1213,1612356293946564646),(1214,27181383709),(1215,9408654724793481052317),(1216,1711436586065633340),(1217,69827377405990),(1218,1040450275608510599),(1219,436887649513685000),(1220,1071983720074371111),(1221,4612122918172804685860),(1222,208915598884909),(1223,9372080965826292457557),(1224,3514697),(1225,127008023134415),(1226,14698610903),(1227,3481897),(1228,1121523316177961144),(1229,626464157218722869561577939092),(1230,1035944471051493460),(1231,1032498819066746063026261762116),(1232,180325276237865),(1233,193520556818449),(1234,1531279404817883156),(1235,1531279404817883218),(1236,562984041838952484),(1237,114860497212360430753120276),(1238,68725651447861),(1239,4612100396326377136148),(1240,563000536660877332),(1241,68725986992181),(1242,3252228),(1243,616564265785070718620582330505),(1244,13909813420951983489065),(1245,1711437685778587740),(1246,1022420481855627428),(1247,18790817812),(1248,1441221706860896260),(1249,180333128056873),(1250,1603350193733673028),(1251,1878069770869022805),(1252,1531305793096949828),(1253,628949710843938608910226210984),(1254,1148557009912037485),(1255,24763727889),(1256,1022418282630906004),(1257,1585320401323008069),(1258,102770058244436240212721684),(1259,436899747094503453),(1260,81916368027656),(1261,71335183677961896652873934),(1262,169330495365156),(1263,1819630178432040989),(1264,77682819084262887344480413),(1265,1531292598890307652),(1267,93701159985642116535959590),(1268,114861087508179586625601596),(1269,1148557009912447198),(1270,999903582626226321),(1271,15385147560759206117436),(1272,495455339148984400),(1273,563006585048694801),(1274,202315508604967),(1275,9187469458837173182505),(1276,53332488536072),(1277,138551150108828),(1278,1441305819500363805),(1279,572017632124321840),(1280,1531292599561445461),(1281,18791702665),(1282,436895897662758932),(1283,1612349146651205670),(1284,13577375654783446523941),(1285,2531609),(1286,1148555358832672879),(1287,118211594469471),(1288,7674638254518985392264),(1289,1711437685778513980),(1290,34088887427101),(1291,1720444885033402430),(1292,1130533264211607716),(1293,9445881505701738938530),(1294,1135032458745126981),(1295,3910970977696532963349),(1296,1153058408234655928),(1297,1153061709319749822),(1298,1711436584052031547),(1299,7822234720708013490204),(1300,1139540462862303411),(1301,69827377405981),(1302,1612349146651205673),(1303,911230263721344474257608540208),(1304,1148557001321357353),(1305,1445702215133593620),(1306,1950093276489261064),(1307,972895731105669161),(1308,16644513833),(1309,111225750629473961313173532),(1310,981897982155833478),(1311,3023129),(1312,118209647976595),(1313,1720545490481061935),(1314,1139527816062607517),(1315,1720444882952806479),(1316,1010265462214946821300141334608),(1317,1585336894333083677),(1318,572010485097603134),(1319,544961945942654984),(1320,1531277205727518788),(1321,911161349673182041492402323532),(1322,1585336894333083733),(1323,1153061709319692478),(1324,69827377815605),(1325,76775202215645216999374889),(1326,6493974569610130817159),(1327,572025880273805374),(1328,238065742643241),(1329,563005483322056712),(1330,1139542110049312935),(1331,8117540287063797440645),(1332,1612345298024710185),(1333,1117015317564457080),(1334,9150557956291044147320),(1335,125350835552297),(1336,972895731306995753),(1337,484579704815126546761938869427056553533444),(1338,8449455563656137965702),(1339,1477236208819634217),(1340,1144034165945630846),(1341,841831267011797014495663546436),(1342,111230621286068629181153360),(1343,563005484933226578),(1344,193522435891277),(1345,24696938593),(1346,61151384132409519189228543473266950164),(1347,1026913080460353589),(1348,3137817),(1349,1585335794821406800),(1350,208924121587765),(1351,1711437685778587708),(1352,972894631593811989),(1353,14020966716627682312237),(1354,15385147562958699274317),(1356,66524614664230),(1357,114861087508179586625798212),(1358,1040450275608535175),(1359,153937332477957),(1360,8121065517),(1361,544994935452770340),(1362,9335047913376740253780),(1363,1612345298024915023),(1364,8120336392),(1365,1040457422299537541),(1366,1135029716073300092),(1367,1603340847884836949),(1368,927853683961716870),(1369,77380587498732848476881044),(1370,4649056940368352362572),(1371,13134536697925876686916),(1372,990910129817288852),(1373,136903627808975),(1374,202326179323945),(1375,1333088032240345093),(1376,7969952822025702842501),(1377,108312969494662),(1378,180326417072145),(1379,4686022490508124471376),(1380,9408974522153566978238),(1381,70126220964851420994281604),(1382,1333121018260430853),(1383,3088713),(1384,8117535783463230546077),(1385,118761684983879),(1386,1819512527466668073),(1387,71335183677961896250147013),(1388,15533280033379619045417),(1389,1720444884026376251),(1390,544996034964144169),(1391,995412629462950021),(1392,459392453443903492),(1393,119861130412236),(1394,238052791263291),(1395,69827176546364),(1396,122060220833990),(1397,1531274456948449348),(1398,1860056472475123774),(1399,9335169515514481582200),(1400,76473265944715673285705885),(1401,180326685523973),(1403,13135667103081949831245),(1404,572025878461530165),(1405,8412688192243149996164),(1406,307041169708493863709275947036),(1407,122060220711059),(1408,9371990951566763475015),(1409,68916889267328125742186644),(1410,68916815471344631917691028),(1411,14942434715138039472204),(1412,14610393321811267543116),(1413,4685909895568832315421),(1414,18790645777),(1416,1589840494832894014),(1417,1004420928631717972),(1418,1121517267924459668),(1419,224868919058440),(1420,1860118046267129918),(1421,1148557009912430780),(1422,1148557009912316094),(1423,382840057213919282),(1424,1657393389127729200),(1425,1585447395251576900),(1426,60479649595433),(1427,436900846270488584),(1428,14027423943),(1430,210015244632123),(1431,1441220604396478505),(1432,122060220809287),(1433,436900846270316552),(1434,8560329703775375245478),(1435,959366236432547868),(1436,563016480653590596),(1437,2400260),(1438,9408960992658691424352),(1439,10330654112321578319948),(1441,18858098736),(1442,93090977841985093397528616),(1443,21475876905),(1444,9445881521098660233422),(1445,9445881522747927675086),(1446,8523395679932774629508),(1447,4686022494356415168604),(1448,66498484090639526938181777),(1449,66526963810396),(1450,4665486585927598045061330173493350),(1451,130307430326404),(1452,12102532341912451006532),(1453,13209454080476299665487),(1454,9445877016948135886974),(1455,170431214927919),(1456,13209345994085242626116),(1457,1148538315999994054),(1458,8523817001),(1459,119860593524832),(1460,1139547061006074044),(1461,693284809305732363442929180748),(1462,9408961004756541432034),(1463,10330654116170405945422),(1464,8120967262),(1465,21475876924),(1466,4686036004056188289104),(1468,631424987086797864001653383302),(1469,1477236208819552264),(1470,1603411766250586180),(1471,202317388062737),(1472,59380138213393),(1473,14942362657544404156492),(1474,1585335794821365789),(1475,1819630178432155689),(1476,196819494387791),(1477,1720444883556876350),(1478,495449291499372592),(1479,3726679202636424151060),(1480,9335178527112722612397),(1481,1860047126156328998),(1482,9187550532977523703905),(1483,8560118009301034123397),(1484,1121526065091354820),(1485,118761685950662),(1486,1121527164602982497),(1487,1153058409308528824),(1489,995415378645082268),(1490,210563859578960),(1491,990910679573217349),(1492,22012264465),(1493,27449819221),(1494,8523368657781697577055),(1495,572025880273862718),(1496,1531276106215890964),(1497,116558701961237),(1498,9187509990132160700512),(1499,1126026915805282482),(1500,169328817643540),(1501,990910679573217413),(1502,544986138151632964),(1503,1391671665398423588),(1504,1531277205324726301),(1505,572024230268166182),(1506,1387155418031472669),(1507,71939646596761015184359593),(1508,9335178530960543547549),(1509,1391667816772050980),(1510,118761685926095),(1511,4685909890619889123357),(1512,972894631594926228),(1513,67103352950438942177542276),(1514,210015244730478),(1515,1153058409308528856),(1516,60479649595440),(1517,29059178544),(1518,34088082022438),(1519,130307430326444),(1520,999917878962151559),(1521,93090977729386306418868264),(1522,4058770140507771895876),(1523,436900846270488596),(1524,197370860421158),(1525,210015244632158),(1526,999917328870793351),(1527,1153060607593439420),(1529,138003609223383),(1530,990910679572783251),(1531,1697926886695206991),(1532,77077839584530874322141341),(1533,24696963089),(1534,138554371571901),(1535,122060489294039),(1536,1121523315305283753),(1537,2695489),(1538,202317522141225),(1539,1711436585126035509),(1540,103915929854108),(1541,8560329705974398263431),(1542,4685968444013859700798),(1543,12684566590),(1544,70126220951341723301511302),(1545,1148557009912266936),(1546,126457663250599),(1547,477431044229414981),(1549,175930249560117),(1551,139654017433777),(1552,138554371514557),(1553,180325276221481),(1554,71335183677961894102401192),(1555,77380587633858430155210914),(1556,1121523315305259177),(1557,175926021685289),(1558,15385147558008279416877),(1559,16040902799),(1561,68726255525973),(1562,1711436585125765173),(1563,1144052860529213624),(1564,117661570228361),(1565,1071984270166999175),(1566,32039854985043497118474286),(1567,1040453574143393927),(1568,68727597416477),(1569,1657368647431487533),(1570,1720444885033345086),(1571,7464233776522707238867563194990636),(1572,4612176960270029504558),(1573,1720444885033345118),(1574,477413449425846281),(1575,175930249560109),(1576,202316515500080),(1577,22884917340),(1578,1531276106215891012),(1580,1477290085963178064),(1581,102762089250996398223433765),(1582,10773132750418941878293),(1583,1603336999258267693),(1584,1657385141380980781),(1585,1657394488773713968),(1586,1842030525804879918),(1587,6247244631740559997494240108445716),(1588,37782842978067640652111918),(1589,202317522141229),(1590,76473782525628771802038429),(1591,1711436585126027349),(1592,162730942472228),(1593,162738794266665),(1595,4095641104608263618604),(1596,454916894853079060),(1597,8523817020),(1598,6912720937),(1599,633902378359563656982693609687),(1600,32039854985043497118474284),(1602,8120508436),(1603,1531279404348096565),(1604,77380661434351572665778333),(1605,208915598770235),(1607,24696938537),(1608,436875554885640197),(1609,202317387915335),(1610,1720444882952634415),(1611,891803995416363143),(1612,14610384314611744284750),(1613,169335864336437),(1614,1612349146650951721),(1615,5132024103121443089840328007811204),(1616,180326282944580),(1617,21475876881),(1618,222108462866476),(1619,195720251220053),(1620,631425893006340754539971584148),(1622,8120967260),(1623,6789217066326523355284),(1624,981897982156013608),(1625,9445881522747927412910),(1626,1387176309222187044),(1627,1819512527668027438),(1628,756690507694317608),(1629,98962489647125),(1630,115460976102903057294024826),(1631,1603338098971279396),(1632,14832050273),(1633,9335047910078071152736),(1634,1148554260395049150),(1635,68727597416507),(1636,1603350193599184932),(1637,1040457421158785193),(1638,6494042131851214160008),(1639,2810232854804609451967150608554230767724765332),(1640,76472675441733133644497041),(1641,14315123785353289572356),(1642,12544204851622588293140),(1643,9445881521098123239623),(1644,12544263402266236141588),(1645,981897982155915292),(1646,77380587552798587014054061),(1647,77380587633858429484122274),(1648,9335178522163913654445),(1649,1387164214124494893),(1650,9371648620262064889941),(1651,572023680243867677),(1652,8120680495),(1653,991279),(1654,27448221717),(1655,180326148710470),(1656,1720444884831682607),(1657,202318663221295),(1658,93098061459272188368846852),(1659,10330721675110471082030),(1660,227057674961006),(1661,75264155684703894810968198),(1662,9371990951566763212966),(1663,1116978477548609557),(1664,85768350113813),(1665,1121522215793655977),(1666,495449291633590320),(1667,68726255427601),(1668,574468863360720706075104714918),(1670,136349106503689),(1673,3023169),(1674,9408979025202096079020),(1676,29059260436),(1677,9408979025202364457129),(1678,76471347307691621823561876),(1679,1139540463332327612),(1680,111230362923552012587769936),(1681,13577263049395371565060),(1682,21475344431),(1683,9408965499558397722799),(1684,76170886956420412948971652),(1685,43985162895368),(1686,5192928283219018857178987941404834),(1687,1044962114592628775),(1688,9408965503957450866848),(1690,4686022494356817879087),(1691,4026695697),(1692,9445872513899338244253),(1693,309517049787042102961060036652),(1695,1616862092127354942),(1696,1657385142521823249),(1697,21475344401),(1698,486432744382365744),(1699,837766848812695697),(1700,53332622688273),(1701,122115085071162836116783148),(1702,58278344491012),(1703,77078356174456123116920994),(1704,1477234008789229576),(1706,703235174978985094017781571604),(1710,1153061709319626942),(1711,233653603672112),(1713,631419546256495266526410383522),(1715,270245117116448776),(1717,69825297088550),(1718,810742502202318983),(1719,477415099163066372),(1720,53332622516244),(1721,262470492037476325645896499244),(1722,1153058409375236264),(1723,860291444757594268),(1725,4026867732),(1726,29139809837076),(1727,13577375647635077586992),(1728,202864056565808),(1729,1819630178432172085),(1730,314473948358500805854194155564),(1731,140204511453359),(1732,1148554809681158351),(1733,756690505009790997),(1734,14905541226990418763829),(1735,115465624213971494951698470),(1736,224857241894961),(1737,178677753569324),(1738,14906410433264178659372),(1739,9335047913926496157736),(1740,1139529467276009619),(1743,1819630179841818677),(1745,66498779238544706290983045),(1746,999912929481719953),(1747,7637807827212716613768),(1748,9335083949870810767524),(1749,9335169515514951745656),(1750,4697784337),(1751,1139532216055480348),(1752,891805646093164679),(1754,1819512527667970077),(1756,1441321209106374676),(1757,202326045106217),(1758,1121524415823552692),(1759,1031444175731146949),(1761,2150175606465544499997794957099037),(1762,53332622671913),(1763,761199606222610503),(1766,633901773896604304574244364498),(1768,1139532216055480416),(1769,1819630178432000029),(1770,193520556679197),(1771,1819512527667994653),(1772,193520556818511),(1773,222122824515644),(1774,175924880678941),(1775,1819630178432065565),(1778,222122824515613),(1779,11806393638217872670749),(1780,96717976684280812918972462),(1781,106397278519729434342834205),(1783,111229735725244657940938832),(1784,1044961022799651022),(1785,1477219162093846533),(1786,72241877799447149084442760),(1787,314468809833471633321831546924),(1788,14906410421716353663005),(1789,139649251532840),(1790,262473817026211139640973705260),(1791,1950087778931122184),(1792,954821951384952861),(1795,1052286514151715392830902485068),(1796,3910970976596820025348),(1797,26642653205),(1798,13909844948905871671304),(1799,21475328017),(1802,116557896908809),(1805,1720444883154100286),(1806,194069977014277),(1807,9408884439714182652111),(1810,70126147164344535259332741),(1811,1121527164602982598),(1812,123315045764145496264917068),(1813,841883855432555732500256227348),(1814,999917878962077875),(1815,563017580701925422),(1817,1026938374932725857),(1823,9408979025202230313134),(1826,812186593374775202268337193009),(1827,26644512788),(1828,1477237307995709508),(1831,126457864577158),(1834,235860210229328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6445387ab0a15 0xe0c3f784d702ee 0xadc60087cf0142 0x33a0bbc0290ef2) (w 0xfb42c08273103a 0x1f6c38c851d114e 0x126c0bb8b9d172a 0x141c3e780a10706)) (q (w 0x1432067c0290ef2 0x2e7438c88a70f56 0x33c25c830b09ae 0x1fbc3e783830142) (w 0x1a644c88940819f 0x112445384590f56 0x2e745ca87db0e32 0x1de424d87ef08ea))) (q (q (w 0x5de05083830052 0xb5c45387ab0a05 0x27b427c42b78706 0x11141a984270966) (w 0x1fbc2ea885716de 0xbb2283c3fb0e5a 0x70c49180571c4a 0x27741a98123034a)) (q (w 0x141c31986111bd2 0x126c1cf83f707de 0x7f40fa80290ef2 0xe0c067820b0e1e) (w 0x1f6c22689b30fee 0x2840bb84d7056e 0x326c0e140578fde 0x229c34782cf0c26)))) (q (q (q (w 0xadc3ed805712ce 0xe0c3f7817709ae 0x2e6438c40578142 0x319c0dc4177859e) (w 0x141c308822904ea 0xfdc4d982130fde 0x141e1c180a1114e 0x20745e3864918b1)) (q (w 0x160413982930536 0x2e745ca87db0a3a 0x1e641f6872d0a0e 0x15c25c8177114e) (w 0x126c05089b30fee 0x8140fe80290ef2 0xe0c067820b0e1e 0x1cd43e740298f9e))) (q (q (w 0xa401e82af00af 0x21d445340cf8f9e 0x8f426b8095056e 0x1c6428e85250926) (w 0x57c60582fd0fb6 0xe0c0cf829911ea 0x9243e087ef0b46 0x126c014803d1162)) (q (w 0x33e3e780cf0ef2 0x332c263802b0b71 0x125c22688b11596 0x5dc02b877882ef) (w 0xa401e87c1073e 0x1f6c62987928053 0x33c39683fb0052 0x2b412040298f9e))))) (q (q (q (q (w 0x1443ca40578436 0x3042e988e30f9e 0x3492067c09500a2 0x16d46ed8cb7194a) (w 0x18d43098db90527 0x1114599868f008e 0xe0c3e08235084e 0x33c3bc8c29007a)) (q (w 0x1ec43f78095076a 0x33e3e782cf0052 0x1ec40678b150f81 0x10e431c40cf8052) (w 0x104c582850785ee 0xec41d683b70b46 0xede01487b1019e 0x12ec40288151535))) (q (q (w 0xede1db87c08a13 0x125c23685770b45 0xa401a83b7089a 0x28dc3e043b7819e) (w 0x14fc24d87790f9e 0x33c1d683b1076e 0xee2067c0290f62 0x2a721dbc39307a2)) (q (w 0x16e601487b107a2 0x1fdc34786131059 0x84c53c84190886 0x2ac01e8bcd0e5a) (w 0x1f3c2dc86730d36 0x70c11a842707c6 0xedc1f68393006a 0x1ec41e880cf0542)))) (q (q (q (w 0xa2c4bb45b98052 0x1f3c20c87f70886 0x8d421383e314f2 0xfb41e88393179a) (w 0x2d401e80b10e5a 0xedc15080950b72 0x1f0401487b1019e 0xb945fe836c8053)) (q (w 0x33e226846d0386 0xa8620082870125 0x126c22684f50cb5 0x16e6105885a89eb) (w 0x316062854d04b9 0x23446cc80b10639 0x10ec5a6425d930a 0x5444138cbc8c73))) (q (q (w 0x152450988e10dba 0x19ce13e89448cb7 0x1ada074c5ad01d1 0x2f94281850f19f2) (w 0x21741338b1c8dbb 0x8745db42678862 0x10841d147618aae 0x37d424743a38dee)) (q (w 0xe8a210c0bb0352 0x252430b861f10a6 0xaac15486b48747 0x1e4e27c85c68d6b) (w 0x3c242dc2ab0051 0x2062078c4bb05ae 0x137c62f887f064e 0x163c287854f09c2)))))) (q (q (q (q (q (w 0x1a9240cc7550b1a 0x26004800f0026 0x89c11481fd143d 0x18d430982bd189e) (w 0x22d2352c2810426 0x21d624b8d8909e2 0x70a182c3950609 0x245c461489b926a)) (q (w 0x23463c78638916b 0xc0a470c2d70ecd 0x107438e49178b42 0x250621d8302926b) (w 0x17324a2c0c90215 0x12ec41c497799f2 0x279665c87769073 0xbac4f6ce330f65))) (q (q (w 0x299c05a83930782 0xe461c88c29063a 0x125c533cc2913d9 0x1c54389877694f3) (w 0x2a7453c4a978eda 0x2a745334a798722 0x15bc2d14a9b8722 0x8e42c88bb708da)) (q (w 0x151429f83bb0462 0xebc2344231889a 0x8e40e143bb8a4e 0xeec2c042398782) (w 0x1d640d485a30522 0x8e41d782e5038e 0x584118851f0a4e 0x2a6c2268e270dd6)))) (q (q (q (w 0x3453c85450a7e 0x36fc11c400d8722 0x13bc2d141619332 0x58417e8a66838f) (w 0xe4400682fb072a 0x125c118848e82c3 0xfc0b08a9b089a 0x124a006c391001a)) (q (w 0x3401e403f85fa 0x3e0078a3c801b 0x104c20c89ed1576 0x1a6c61485850b46) (w 0x2cf20b0c5431332 0xabc3e1871f1072 0xf400683ed1332 0x8e654b876a8463))) (q (q (w 0x26646148c130462 0x5840144231807a 0x58601e800d0462 0x1f0c38f88390f99) (w 0x3a118c239055e 0x1064007c9ed0a0e 0xfb434d82310826 0x16445b642319852)) (q (w 0x374434685a30436 0x1ecc1c98369130a 0x2f5c24b844d176a 0x8bc5db42398462) (w 0x15dc5cc846d075a 0xbee24b844d0ae2 0x8e611887350471 0x1e3c11c86390ed1))))) (q (q (q (q (w 0x8c45eb82fb0b46 0x340b08c29000e 0x36246df4161807a 0x125c5eb89030b46) (w 0x205c4dd4231889a 0x8c434d800e8473 0x58420e84150836 0x3601e8c29001a)) (q (w 0x1e8c3e18a7f0f99 0x1db40088776801f 0x2392008c2af0ece 0x146430b85f1024a) (w 0xb5c3e3800f0a12 0x1f0c25d82c100a2 0x81c3e687a3092e 0x3c2708788801f))) (q (q (w 0x1f3410382ab0b76 0x1e8c3e3876b0f86 0x3e24b8c290022 0x496103862d1241) (w 0x1b046158a3b1031 0x191c4c88635104e 0x58615582070ca2 0x26c0b0840512c9)) (q (w 0x137c092880505ae 0xe3c3af840c8463 0x137c11883a70256 0x494402885305ae) (w 0xaac1ed89fe8463 0x5840a78a768583 0x4aa092c125100a 0xb04092812b8136)))) (q (q (q (w 0x1dac3e182070462 0x15ca092c7a30f8e 0x160c2c080af0a72 0x1b7421384b9169a) (w 0xc420b0c299181a 0x195c2e988e30ee6 0x1c540b084df16de 0xfec1fb83ef0706)) (q (w 0x1d9c3b68dfb05ae 0xfb409282af0ee2 0x125c614800708ea 0x3e00785610b0a) (w 0x214435e80490d55 0x387445d8635100a 0xe0c34786850d12 0x1dac3b388e112ce))) (q (q (w 0x29dc5ed86508093 0x206421380d482c3 0x209c34b86bd1856 0x19ac33086670c6a) (w 0x24bc155820705ae 0x81c0b0837f06f2 0xabc3d187c705ae 0x1db2024c03d0092)) (q (w 0x12206ac7c3055e 0x125c06a800d001e 0x2122007c03d1852 0x8c64d38161871a) (w 0x8c433388e305e9 0x8c602882d70f3e 0x149c4448b791225 0x2bc1e683c90a3e))))))) (q (q (q (q (q (q (w 0x1c7c31c843b0006 0xabc3d187c70256 0x30a424b80d5000e 0x32c414c81188583) (w 0x1e641a281d70e2a 0x238400883830b42 0xa4160876b0ece 0x30a400680d5001e)) (q (w 0x30a44f68497007a 0x1c9a007c497007a 0x324c18442c18976 0xbee35c864906f2) (w 0x1eca1a2c3f90ec5 0x30a43b489ed0e6a 0xba40e14391807a 0x36240eb8b4d028a))) (q (q (w 0x14fc0038b6d0b26 0xeb629f85a3089a 0x8c21d7c5a30a7d 0x27c1bc89b51932) (w 0x12ec3e386e7047e 0xebc3e187a30ed6 0x11d41d680110f9a 0xf40078c29001a)) (q (w 0x137c60640118722 0xeb658486570463 0x1dcc00b8bad11f1 0xfbc1c183ad136a) (w 0x1d9c6fd88e107ee 0x12409282af0ee2 0xf406a800708ea 0x15841c88c29001a)))) (q (q (q (w 0x444218029007a 0x21a447f400d801e 0xddc6064049953e 0x29345d58b6b0632) (w 0x81c56c8078824b 0x210c01482ab001a 0x23ba03cc00f0022 0x2d341e682f717fe)) (q (w 0x2e7426b8c0d084e 0xaac03c876b0706 0x342268391000e 0x3c00888430052) (w 0x20ea006c03d1852 0x113444d400f86be 0x81c4754011892e 0xe461e9800c80f3))) (q (q (w 0x123c155815100f1 0x14424b844d129a 0x1e601e81770ed6 0xc341788bf91395) (w 0x50c63885f71322 0x2e6423682cf0246 0x58c282871f0972 0x81c56c862f0d76)) (q (w 0x1d1424b844d007a 0x135c3e6876b00a2 0x1e601e817700f2 0x26444128b010619) (w 0xbb42fb831b068e 0xb3c091814502de 0x113401e8b9908da 0x25320b7c051092e))))) (q (q (q (q (w 0x12e428284d71242 0x2b6431786bb02de 0x5dc3b58079040e 0xa203cc03d0722) (w 0x192431a853d1242 0xa6410382d70ca2 0x1e8c3b5812b0e3e 0xf403c87c30f8e)) (q (w 0x17e456680e88257 0xdfc53d82070cd6 0x4ac4b28a7706aa 0xb5c3e384750ed6) (w 0x4ae03c87c30f46 0x14441c68a0f0c31 0x11d417a819d0a32 0x5be17882ab05ae))) (q (q (w 0x307c37b8d190311 0x2cd4213836f0b1e 0xaac124847505ea 0x135c01e8d1b0052) (w 0x5de24d82f10926 0xa416b816f02a2 0x5be01e849b1a36 0x84428b896b0475)) (q (w 0x5440ae88e51212 0x199c30f869702ee 0xb5c3a2816f0cd6 0x126c68d80290492) (w 0x3404183416f807a 0x214c32885d705ae 0x26f20bbc649100a 0x67c605844912d6)))) (q (q (q (w 0x192440281770532 0x92424d816705ae 0x25f46eb4177807a 0x18d42eb82c3057e) (w 0x340438f819d0cd6 0x22c0cf42f58f8e 0xdfc1bc879105ea 0x5bc38188dd15e6)) (q (w 0xa415581771752 0xf4095849b1a36 0x1f0c3d182d70f8e 0x4f4459412b80f2) (w 0x22c4a5831d195e 0xf424d82491482 0x29fa045cd070e06 0xde44da87911932))) (q (q (w 0x1b9c11f809f06fe 0x1ffc38f808b0ed6 0x1f0c09587cd0976 0xe4403c87a30f8e) (w 0x332413988c680f3 0xb5c40280f10d2a 0x13b421b88fc8117 0x5be22689068257)) (q (w 0x1e40bbc3d10f65 0xb5c1604079801a 0xc6211fc3f9033f 0x41c426842b0852) (w 0x214c40a88271756 0x1a3c34286830bae 0x1cca160c3831516 0x2d6217aca450a76)))))) (q (q (q (q (q (w 0xc6434382d111ee 0x2dbc5d589670c8a 0xaac70d8383149a 0x17b40ac82528723) (w 0x7f4102831910fe 0x1a3c49082bf10d2 0xe442ea85d70c66 0x293440888271c36)) (q (w 0x2eac52443918556 0xe0c1c885cd0d06 0xaac3b88767149a 0xabe39a82ae875b) (w 0x1e401e8475075a 0xbd6006803d05ea 0xeb603c82af0079 0x1ddc1e882c10ecd))) (q (q (w 0xbd41d687690ee2 0x32c2160c079001a 0x4ac14c87430232 0x1d9c1a287770b42) (w 0xf43b4877107a2 0xf41578079001a 0xabe160802900f2 0x2e54166815f007d)) (q (w 0x109c576403f8936 0x10c0608b350b9a 0xb060af82fd0312 0x2cc4a58c0b07a5) (w 0xbd614c85a2859b 0x168c17e88810639 0x2e5c24881891872 0x5740f284f109de)))) (q (q (q (w 0xbd2166c2cd195e 0xbd6657823d09de 0xebe2d185930465 0x5e460f83710081) (w 0xa411d82ab0582 0xf4c1d785a10532 0xbd404a80b31296 0x14942918487090a)) (q (w 0x3426b82cd0a3a 0x126c01e88b10492 0xfc1e94041855e 0xf405980af0152) (w 0x1a1201fc079001a 0x109c1c184451256 0x38c2cf87bf0f6a 0x2f1c13982990b46))) (q (q (w 0x52c11e81a10246 0x149401f8caf13a2 0x340208b950a3a 0xf4458824900f2) (w 0x2e72020c2af0936 0x1e4006844d059a 0x126c01e88b10492 0x8ca020c041055e)) (q (w 0x7bc2ca84f906de 0x5e629185250a3a 0x32bc0bc80b307a5 0x168a0bcc1ef059a) (w 0x32bc11e8299056a 0x5e45ca803f0a4a 0xf424d82491162 0xabc0208079001a))))) (q (q (q (q (w 0xf43c58e32807f 0xb3c690404180f2 0x1af44d283a901aa 0x259c342868910a6) (w 0x1e41fd803d0706 0x1d9c01f87150136 0x3402083d1075a 0x329c58484428083)) (q (w 0xdf434b86850ee6 0x1e7c453866710a6 0x379a06ac2d7134a 0x37542228a4b0856) (w 0x22ea0bcc62b0d06 0xffc169896d0ee6 0x379c10281fd04ee 0x22fc70d8921057e))) (q (q (w 0xaac1c18179104e 0x2d6416d89b48467 0x375432b8637055f 0x18bc31988f710ae) (w 0x209c70d88bf0466 0x1ed43dc838302f2 0xb0638e82ab08ea 0xb365918b6f12cd)) (q (w 0xb5c2e686470d06 0x1c6c39287210722 0x5e4700896685a7 0xaba0bcc3830d06) (w 0x195c317863711ee 0xfec3d487a50466 0x386c1c189671baa 0xaac0bc8827117e)))) (q (q (q (w 0x23cc4be8db48467 0x175c49082bf03fa 0x209c119868f0c6a 0x11d416982ab02f2) (w 0xa416083d102ce 0x3403c803f0082 0x5bc26383d282f3 0x342d18179089a)) (q (w 0x126c01e88b10492 0x33c27a416f8082 0xf4124800d027e 0x1c4c3da40cf8936) (w 0x1e620bcc7bf0e3a 0xe0c38987af143a 0xabe1a287a48467 0xf4411987d30fb2))) (q (q (w 0x5bc68d80cf02f2 0xfc01e80410936 0xd12119c00d00f2 0x8cc38d872b0e4a) (w 0x346c067817907a2 0xf4020849b02de 0x360068079007e 0xfe21382a31639)) (q (w 0x8140fe84ff126d 0x21a422389211c36 0x1a1431682ab14aa 0x2c4422140418dde) (w 0x15fc1f1800880f3 0x33e2a985a10232 0x78a0b7c39d193d 0xa8c08541e387f6)))))))) (q (q (q (q (q (q (q (w 0x9fc50a4233925a 0x4a435e8d228583 0xafc30a8631025e 0x73c0ec8bd885a7) (w 0x1fb40b3811e85eb 0xb4c13e827505ea 0x11d415588e50706 0x8843da87b90426)) (q (w 0x2d6208fc7b3001a 0x190c57e8391866e 0xe0c6cf89671c36 0x11d415582c1117e) (w 0xe7c00687b90ac2 0x18ac37b87b307a6 0x204430f88e310ae 0x47e08f861b0c3a))) (q (q (w 0x1754316897d1bb5 0x9fc1148611113a 0x1ee410987390e3a 0x1d04644800d0442) (w 0xf4c08f80290b42 0x113456b8b98823f 0x35b40b9439d892e 0x2e7c0b9c6eb02e2)) (q (w 0x13342bb836b09e2 0x10645cc81c315c6 0x1ecc5ce83b10826 0x47c006822107a6) (w 0xdac2788172875b 0x30420b9c00d0442 0xebe22680031556 0x33c26582610eb1)))) (q (q (q (w 0x6a427c88250606 0xeee24b844d19ba 0xe561ca8555176d 0xe544ed84cb15c5) (w 0xeec0d08469843e 0x51c0b88cfb0016 0x2e7c66e8173075e 0x113400682210e82)) (q (w 0x7ac6844147892e 0xebe27c8c1f034a 0xc8c1cbc3970ec1 0x13c437581a902be) (w 0x15640a083af06d6 0x14ec2d087350ed2 0x125c2268741028e 0xf4c08f87b3173a))) (q (q (w 0x308c3b44147875a 0xb1c30d815f11c6 0x54413787610466 0xdc427886eb0352) (w 0x2e743a0836f06d6 0x208c00687b30706 0xb3c22684971236 0x47c0a381c30756)) (q (w 0x33c27c423387a6 0x1082130c1a104c2 0x1e2c13080bb136e 0x2b8c1ca80911182) (w 0x70c48d83ab0466 0x2e741d681470022 0x113424b83d30f66 0x341108741023e))))) (q (q (q (q (w 0x133405d86ea823f 0x23041ce8c9f078a 0x113408f83d1063e 0x140488527092e) (w 0x160068221043e 0x6940f883c50215 0x132c41284f90966 0x88404880050012)) (q (w 0x125c226811f001a 0x1ea43f64005973a 0x23940a481af04ea 0x187c3098921057e) (w 0xaac5ea86f70c6a 0xf0c5db85470426 0x13e40d28167039a 0x20942ae81230052))) (q (q (w 0x217400484cb0022 0x341108475000a 0x11345ce84d707a2 0x3362002c11f092e) (w 0x106392804110a6 0x51e20b841f0011 0x10615582c10081 0x10438d827f0125)) (q (w 0xa415580790856 0x125c22685591ac6 0xfb45ce84d7000e 0x884002814704d6) (w 0x10608f83d1001a 0x35d445785770ab9 0x113400682210496 0x2e740028041092e)))) (q (q (q (w 0xc744a2871e800b 0xaac71283c50582 0x307c25981a503e2 0x2ec0d4848f0052) (w 0x11342ac88f51ac6 0x47c0028007092e 0x5bc0044005801a 0x65c41287928083)) (q (w 0x132c5cc8c25068e 0x3411080050082 0x125c226811f07a2 0x13e41338008800b) (w 0x88461285c70996 0x66c24b844d001a 0xb0438f40418342 0x2e741f581470556))) (q (q (w 0xa40d284f9078a 0x341cc826704de 0x155c0d08497089a 0x1d8203cc11f000a) (w 0x2e640a082c70736 0x1e400484cb0022 0x47c002804111ea 0x14ec0c54005800e)) (q (w 0x21bc13981f50afe 0x6a42ab821310da 0xe74266800703d6 0x5040e1802b0636) (w 0x54447a839b063a 0x123443a80290dd6 0xf4424b844d0906 0x36240068221023e)))))) (q (q (q (q (q (w 0x82c37f4041800a 0x204c04183a310de 0x1041f68577173e 0x70c167802f0056) (w 0x84c1cd831d0282 0x3624014831b073a 0xd9426b86eb02a2 0x123443a88f506e2)) (q (w 0xf4424b844d0906 0x47c002800d0442 0x120c246836f079e 0xf442268497000a) (w 0x19141c84005823e 0x259c22287fb1c36 0x215c31586f70c0a 0x9d413e81fd11c6))) (q (q (w 0x186c30e88110c3e 0x84c4a4886d10de 0x1fb2017c2ab0706 0x9d42fd404184ea) (w 0xbd40ac82d30bce 0x11d40b382ab005e 0xe0c3d4800d0426 0xf443d180050f4a)) (q (w 0x296c3b34079823e 0x1e943d1858500f2 0x1e608f83d1000a 0x11c4648a0b0e7d) (w 0x5be3a988a08177 0x25b41bb84e91819 0x329a0cdcb090cae 0x26d40cd8a83100e)))) (q (q (q (w 0x293406a80bb07ee 0xaac4b0827d04ea 0x1fea0f5c2130142 0x232459985d50c66) (w 0xaac0cd89b50ee6 0xb4445341f18706 0x1f4c1c181f107ee 0x293413a827d03d6)) (q (w 0x28410982ab12c2 0x1e4002800d03d7 0x214c35e8a84843f 0x36340fe862d0c62) (w 0x26d42da896d1b3e 0x284109896104ea 0x4bc09682ab0582 0xb5c10980a102de))) (q (q (w 0x87c3e187c70467 0x142b0800d00f2 0x87e570892c80f3 0x9d4152881d0c2e) (w 0x330c38f426181ce 0x9cc13f81190afe 0x2502133c5530b42 0x22b41d4826f87da)) (q (w 0xb5c133880d0c22 0x4ac00380050f86 0x47c03c80290b42 0x2692133c00d0142) (w 0x203430888ad04de 0xa42d08007023e 0x9be00680a100f2 0x9cc2bf83ed18f1))))) (q (q (q (q (w 0xa42d0855304de 0x99c00680a100f2 0xb4e2e1861084df 0xd1e1f68273101a) (w 0x1c8458e82a30581 0x4643ad84170862 0x99c1378941068e 0x4ac0038005001a)) (q (w 0x47c03c80290b42 0x9fc1698228800b 0xfb4552826b0e36 0x168409582130442) (w 0x143d180790052 0x4ae006811f07a2 0x140958b130605 0x1e401480070b42))) (q (q (w 0x2ea002c11f07a2 0xbd45704079813a 0xa4155802f0177 0x11d43b3849b1086) (w 0x84c03c80050f52 0x32dc44c411f801a 0x1ea449985f1113a 0x1e408f85b500a2)) (q (w 0x1852095c00d0426 0x4a43d482450b62 0x84c08f80790b6a 0x18c44514267801a) (w 0x4ac4cb818d03f2 0x1442da82671266 0x341098079023e 0x2614163411f8f52)))) (q (q (q (w 0x1c1c983b71776 0x1ee4017412b800a 0x11d42d080290256 0x10740028d99001a) (w 0x14fc6de85428257 0x7e6002800d0442 0xbd4020412b8256 0xaec155894f12c2)) (q (w 0xedc04a80418f72 0x1410984750782 0x7e42d08029001a 0x9ae13a896084cf) (w 0x225404a8a9d0081 0x99c5ab8bc90a3e 0x341098475063a 0xa420e80051b32))) (q (q (w 0x114409581f90b42 0x1da429b894e8083 0x2eec291839319f6 0x1400682130006) (w 0x99e0fc85a10052 0x185404e812915c1 0x9be10982ab12c2 0x1041398931039a)) (q (w 0x1c006847504ce 0x7e42d08029083a 0x10608f812b02a2 0x47e20984190011) (w 0x4ae38e82ab0581 0x1e401788fb0175 0x1c9415582130706 0xe4c23a82ab0582))))))) (q (q (q (q (q (q (w 0x7e42d080290256 0xbe00680050082 0x7e416085a110b5 0x34020802f0e36) (w 0x1c7a020c7a3005f 0xe4c15582c104ba 0x7e42d087b30052 0x14006802f0082)) (q (w 0x1061158dbe805f 0x23d455583b70d1a 0x26641b4824b023e 0x1f0c1c9844d092e) (w 0x1c00682210f66 0xb0400640bb800a 0x974390412b8556 0x1ed41c980050256))) (q (q (w 0x9760fc85a10052 0x16bc0d0800b08d1 0x99e22681a509f2 0x6a40af83970cf9) (w 0x88413384f119fa 0x125c2268007001a 0xeda133caab0ab2 0x23d408f831d0082)) (q (w 0x2aac133839306d2 0x125c4cc8b9d0496 0x7e42d0825d089a 0x1c00682210176) (w 0x2eb46064041800a 0x307c0168e250706 0x11343d08007034a 0x266400682210496)))) (q (q (q (w 0x135c42180290556 0x1424b87a3173a 0xf9401780410f4a 0x1e843d287a3173a) (w 0xbe002802f0082 0x1822020c00507c9 0x22844ee851119f2 0xb3c3e480110246)) (q (w 0x135c050839f0426 0x307c712831d0052 0x2e7402081a5005a 0x113424b8843005e) (w 0x34110824b11ea 0x2faa05dc0051332 0x18241f58827084e 0x245db89dd0122))) (q (q (w 0x132c2bb856f0246 0xe6c05d8b990386 0x307c0168e25063a 0xbc47a8041034a) (w 0xa45ce84d7089a 0x2f5c12584971086 0x144cc800d0442 0x20443f68948805b)) (q (w 0x277427c8609039a 0xbc23a812302e6 0x59c24b88430052 0x34110824b0ab2) (w 0x33f205dc0051332 0x11d40a887ed039a 0xe8c1fb81f082e7 0x2ec0e182cf02e6))))) (q (q (q (q (w 0xaec5268b1f04ea 0x59c01687b90556 0x210c26b80290496 0x113424b8999173a) (w 0x28400282210426 0xa2016c02f001a 0x340fc85a103d6 0x7e2016c02d005e)) (q (w 0x266454340bb8b42 0x1400682210496 0x2c620d2c02d005e 0x2d342478609084e) (w 0x48c0a0817113ba 0x10471341eb889a 0x7ac0088b6705ee 0x1c7c3d9891d000e))) (q (q (w 0x2ec01482ab0582 0x126c016800d005e 0x1600281a51802 0x1f1c00282330f85) (w 0xbc2b080bb0052 0x102a002c02d001a 0x26cc3d0402d843a 0x10cc5b3402f8f66)) (q (w 0x2ee2c880288083 0x42ed825b11a5 0x30446780dd0032 0x100430885d50bba) (w 0x6109882d0516 0x235a0d2c00d0132 0x7ae2ea88ad10ae 0xfec0f586111789)))) (q (q (q (w 0x1410981a50f5e 0x1f320f5c00d0132 0x84c00281eb01d6 0x12c10f40eb801a) (w 0x31c02c819304b2 0x37406f85c90bb2 0x20441458099136a 0x20b430885dd0c12)) (q (w 0xe3c00f856b0426 0x101c33283a90a22 0x1844456809908ea 0x1e8c0068213105a) (w 0x140f587cd01d6 0xb3c1f683b68097 0xa2c25d856d13d2 0x184c374860f0d2e))) (q (q (w 0x84c00287cd105a 0x23443e14059801a 0x1663a2800500b2 0x1ecc02c8a2b0051) (w 0x143e6804b001a 0x1efa02cc04b02ee 0x31e02c8005034a 0x2e745eb85930469)) (q (w 0x2ab411a40eb87a2 0x4ac00281a50327 0x12e0258059018e 0xe4c1e885071581) (w 0x2ac4c2865e80b3 0xe4c1e8800515f6 0x3ac2d140c780b2 0x141e880c717ae)))))) (q (q (q (q (q (w 0x25dc1558124818f 0x2edc2c885470052 0x1134016821d065e 0xba2016cb9d09ae) (w 0x168c2458b6309da 0x11b401584d50da2 0x3ae0a081c30022 0x1be40fe82611201)) (q (w 0xadc45384bf0f56 0x9f40cd41258706 0x2c7c52683f704ea 0x28415589b501aa) (w 0x1be206ac21300f2 0xd4438881fd09c6 0x26d445387ab12da 0x6ac58f838304ea))) (q (q (w 0xa7c2cf81a90546 0x2e5428e8aad1112 0x126c50e80a10eba 0x84c03c80e70eee) (w 0x1fac3ec80d50052 0x492073c00d000a 0x11d403c80e709ae 0x3405087eb0426)) (q (w 0x1ebc0028a1d0fb2 0xe8a073c0c7000a 0x5cc0f88c1707ee 0x2c7c60682750856) (w 0xa415582bb149a 0xe0c00680a10426 0x286c01681a8824b 0x11b4561813b0736)))) (q (q (q (w 0x362447a84971732 0x34a2016c44d03c2 0x23b447481a9099e 0x7d4105870d021a) (w 0x2ab401684b90616 0x7842c280a10eba 0x4946c48df11116 0x2e7426b800d0e6a)) (q (w 0x1422687eb0f5e 0x1cac0738497018e 0x26cc006402d800a 0x106c00940c7805a) (w 0x4e18e822b17ea 0x336c4ed834d076d 0x4c00a822b1b7e 0xe4c5558369000e))) (q (q (w 0x23d424b844d07a2 0x164410e8d62802b 0x113469485a3099e 0xaac10e80ba81cf) (w 0x48c09d86150352 0x19741cd80e708da 0x1cf447a800d0426 0x142268497038e)) (q (w 0x145eb80eb0177 0x1bfa073c497089a 0x254c10583ed01e6 0x135c5fe83830e12) (w 0x1d3c008846d0972 0x3414080050282 0x3ae5ce8497089a 0x82c0bd8a110dfd))))) (q (q (q (q (w 0x1c24008834303ea 0x12e469481110706 0x135c24b844d000a 0x34b401440f3973a) (w 0x185437582ab078a 0x11b4091813b02e2 0x3ac05d8b9f01e6 0x5439e871b01ce)) (q (w 0xa04063821311ea 0x125c226802d001a 0xbfc4224015973a 0x88424b80150496) (w 0x5602580c7001a 0x184c34b86e91169 0x2ee14082270c1e 0x12ec05d812d1201))) (q (q (w 0x84c03c82a50552 0xb2205dc00d0f52 0x35142228c350236 0xa041c184bb0f3a) (w 0x18c435e862d102a 0x1ea460d863310ae 0x3410989a9025a 0x18e205dc7a50176)) (q (w 0x212c01440e780b2 0x12ec39040eb8556 0x2bec1f680590ada 0x18b404a8815162a) (w 0xe4c0758c1b12c2 0xa0400a80bb07a2 0x12c0168213018e 0xaac4b14015801a)))) (q (q (q (w 0x1dac24d8972805b 0x168c1f386d90f46 0x1f0c00287cd001a 0x341f387c28177) (w 0x39a063c0050f9a 0x2ec06387a307a2 0x4a05dc7450e3e 0xf441c98059130a)) (q (w 0x333c0a0874e8027 0x1134002800d0442 0x91424440c7892e 0x183c4cb8b2f040e) (w 0xa04406889d0c5a 0x4ec2c88a1a81cf 0xc743a7808f011a 0x1dac47a8ccf018e))) (q (q (w 0xfb4086843b01ce 0x28469b89af0e06 0x2db427780130f46 0x125c22682211b12) (w 0xa0438f87450176 0x4e00287cd001a 0x2fd412588f5058d 0xf4402c82ff076e)) (q (w 0x196c1f6802d0f46 0x1c7c14080130052 0x1f3410982210e8a 0x125c226800d000a) (w 0x4e02580150176 0xaac5ea886b1835 0x280c28d40158a92 0x1c042ea810d0112))))))))) (q (q (q (q (q (q (q (q (w 0x89c0fa820b0c22 0x106c25c81230e12 0x2b8c4ed8011069e 0x1c741098221086a) (w 0x26cc3d082810096 0x113424b8d891be2 0x135c00a80290706 0x3400287bf173a)) (q (w 0x9ba008c0130f66 0xa0400a898303b2 0x1efc014800d08ea 0x4c00887b5000a) (w 0x13845d28cf0802b 0x30d46a540298562 0x227440a86bd0512 0xb625d86170c36))) (q (q (w 0x1a3c025c63503d1 0x774275835f088a 0x4744da86ad0706 0x12c36140598976) (w 0xb449680590a06 0x4743dc84750b6a 0x1efc00a85850976 0xe0c00887b5000a)) (q (w 0x5600680130f66 0x543dc81d50d49 0x1ae440a8c350d86 0x3400887b50976) (w 0x240400280130f7e 0x184c40a8289186a 0x4743dc86c30d72 0x1ed400287bf0976)))) (q (q (q (w 0x3400987b30022 0x253c7058200805b 0x166570804b8426 0x16413d889915c1) (w 0x117c02587ec80b3 0x184c34b86e9186a 0x27d425d80590c1e 0x11d400a802d0a1a)) (q (w 0x12ec08e83830f72 0x443da80050f7e 0x1600987b3001a 0xf2006ccd71691) (w 0x20a454740118492 0x217a00acc4b0027 0xaac4b0402d8896 0x4b44b8404b8426))) (q (q (w 0x1e0a02cc205097e 0x3204285408d854a 0x1bec02f8d50811f 0x1bdc35384b680bf) (w 0x31e6df83b88177 0x39e25d84c105c5 0x1d1a075c61f1259 0xeda079c2e1025e)) (q (w 0x2d3a088c11f1b7e 0xdac47e411b8a22 0xf208ec437101e 0x10f46d241258c7e) (w 0xfec4e98e2a8257 0x1dc438a8d8b1782 0x21fc1978cb082e3 0x145422a814882e7))))) (q (q (q (q (w 0x214c36b86130a2e 0x2c220bdc0a10d9a 0xf20cdc7711c8e 0x31ec522883719ee) (w 0x14ac3b8824f1242 0x1fc01d8e4e834b 0x70e0b480611286 0xc241bb837d11fd)) (q (w 0x71e16b8af314a2 0x7566d1893d0cb1 0xf410288a9004d 0xc3c167804715a2) (w 0x7445b8843f0612 0x75413986bf0dc2 0x1b5c3098771021a 0x264417883ed00be))) (q (q (w 0x143ba85350daa 0x1b6a0eac39305fa 0x2543cb803d04fe 0x7762de8ab883b3) (w 0xbc41f6873103b2 0x1dd429a86d51322 0x75438a82fd000a 0x2904477865883ab)) (q (w 0x68c5b441d9923a 0x132c226800508e2 0xb3c59183248347 0x28406080470346) (w 0x113465881d9007a 0x1db438a8777123a 0x1d9c0e383fb07f2 0x1dc417b82fd03aa)))) (q (q (q (w 0x214c36b86130bae 0x33bc1f688570d9a 0x14d436a899105e2 0x68e3b480050eea) (w 0x21417385b71605 0x7660508e2a83ab 0x2b7c02d81d51571 0x68c65641d5821a)) (q (w 0x29120d1c0050eea 0xacc3bc41e1849e 0x33440cb8109034a 0x696398841d021a) (w 0x196413a82f902e5 0x2c40558db90db6 0x78401e81a5012a 0x68c29581690ee2))) (q (q (w 0x184c2eb861f0c6a 0x1b544c8805f0dae 0x1da448e82f10a6a 0x211c676819a8157) (w 0x2ac3b388690632 0x215c36b85d70ee2 0x2ae21385350daa 0x74c02382751201)) (q (w 0x2540608db90db6 0x1dc40f081a5007a 0x68c3b7852b02d2 0x184c2eb861f0c6a) (w 0x1b544c8805f0dae 0x5ce3bb82f10a6a 0x112416781bb0385 0x4245538ca10566)))))) (q (q (q (q (q (w 0x2ec40cd80ab0ef2 0x1b5c2eb81690e62 0x17c08686cb0d3a 0x1dbc0e9885710d2) (w 0x1d9c0e3876d0346 0x1b544c8842702e6 0xbc429a86cd10a6 0x32c2055c7770ee2)) (q (w 0x51439d865905f2 0xa6458489290ef2 0x28401e89b51482 0x14ac0558095013e) (w 0x1da448e805f021a 0x71c3b6885710d2 0x264421381730ece 0x14d436688530daa))) (q (q (w 0x2ae3bb877105e2 0x175c31a877113f9 0x1dbc0e985350dae 0x2ac38a82f10346) (w 0x306c01e40ab96e2 0xf540848ad10546 0x1c5416783c1021a 0xfe420083090ece)) (q (w 0x25465683ed087e 0x1b5c31a852b02d2 0x14d436a899100be 0x109c17881a30156) (w 0xb0c0fa81c282e7 0x4243bc82a30566 0x100438a810d0336 0x68c0b4873119de)))) (q (q (q (w 0x17c36b85d70c6a 0xbc429a86d51322 0x32b40b984270156 0x2cc01e405f96e2) (w 0x15844f282810157 0x66e3b8834482e7 0x66c3bb41a38ece 0x9a0d2c7670337)) (q (w 0x184c162880903fa 0x2ccc34780470c6a 0x8d41c18427088a 0x2f440b980950ee2) (w 0x37ea013c3d10726 0x100443882bf0876 0xf405982350e2a 0xe4c5e88173004e))) (q (q (w 0x1da43bb81a507a2 0x2f342198cb0804f 0x1d9c0138393046a 0x38408440278336) (w 0xf440d140b38216 0x9e3bb8769004e 0xf8c070c4391961 0x5ce10d803c8217)) (q (w 0x7446dc8d730451 0x243a0cdc2bf058a 0xb0a0d1c54b07e2 0x1af436b86351afe) (w 0x2646dc41bb8da6 0x230c0d68cb4838f 0x74e13e8aa1058a 0x30406f80190b69))))) (q (q (q (q (w 0x18d42eb85df1bb6 0x19ac37489aa8033 0x66143801881bf 0xf20f0c2950079) (w 0x8ec01e4137826e 0x7ae11e803c83d3 0xf20f8c2410079 0x88405e41f98486)) (q (w 0x2be057803c817b 0xf2054c0a90079 0x8dc01e40ad815a 0x2d605a803c8403) (w 0xa7209ec13d0079 0x8bc01e421b8442 0x86610c803c843b 0xf210fc2910079))) (q (q (w 0x50c01e413f827e 0x5160a2803c8287 0xf2115c2990079 0x224401e422f852e) (w 0x8de147803c8467 0xf2048c2210121 0x52c01e423b912e 0x8f6484803c8297)) (q (w 0xf2120c9bd0079 0x233401e424393a2 0x92e520803c8493 0xf2127c99f0079) (w 0x24a401e425b95a2 0x986229803c84bb 0xf2133c69b0079 0x299401e426f9566)))) (q (q (q (w 0xa2e59b803c8513 0xf2147cb550079 0x1e5c01e42918e66 0xa5e1108c08852b) (w 0x170214cc2211975 0x25fc01e429d8442 0xac6654803c853f 0xf20c3c1870079)) (q (w 0x353c01e42b7948a 0xb1e440803c8583 0xf2164c2211aed 0x337c01e42d39a3a) (w 0xbd64f0803c85d3 0x35d20a6c2210299 0x220c01e42f98442 0xc0e49c803c85ff))) (q (q (w 0x2da184c94b0079 0x29d401e40b78442 0xc2e2b2803c8443 0xf2192c36d0079) (w 0x289c01e405780ae 0x22e045803c868f 0x37e201ec7650079 0xd361558921106e)) (q (w 0xd3e17088c50e7d 0xda600f801d13a9 0xdb63d680050f4d 0x15242c5800f0ff9) (w 0x17e4295804e801f 0x1af436a89910dae 0xc3a027c52d0da6 0x221b7c16d1312))))))) (q (q (q (q (q (q (w 0x1e521b8c4150836 0x3874480437d8c9a 0x55c0fe886e8723 0x11c16a837c872b) (w 0x2cb4480887f013a 0x3034214842b104e 0x44a16ac4d90706 0xafc4b3850318ca)) (q (w 0xb5431586830d6e 0x2f6460682050856 0xe0c15584d9072a 0x86429441138426) (w 0x2a5443f42d58ab6 0x12ec40a8c6f1a76 0x8dc42c829e86fb 0xe6e121846e872f))) (q (q (w 0x116a1cec279078d 0x95c3d143a38362 0x38221d5c1670f52 0x122424a82790f0a) (w 0x14ac3b38c2b040e 0x17e45d784d70f52 0x205454986d51322 0x14c436b86350d9a)) (q (w 0x1e9c1d582ab0a92 0x11d44ce8bae8757 0x33621d5c2ab0756 0x214c47843ad85e6) (w 0x24d43df43af913a 0x7021ddc28104fe 0x2c1c36341c18556 0xf161038c628787)))) (q (q (q (w 0x209c40f8adb1b09 0x7f4102837906fe 0x2abc2808be50d22 0xf1e26c844b05ae) (w 0x25ea009c0131889 0xf8e12a851317d2 0x186c12a86a312f5 0x956155894909b2)) (q (w 0x4821f2c1551785 0x27cc38041218976 0x102e0468cd287d7 0x24c2209c2ab12d1) (w 0x15ec2be81471b0e 0x106625c84158aa6 0x37da210c20b17b1 0x7de15f81f71bba))) (q (q (w 0x321a21ec17311bd 0xfcc6e144538f22 0x50e0a181f088ab 0x2d42070c43301c1) (w 0xf7c45e441b8836 0x14d45678ac488b7 0x2dc402f8a0e88bf 0x11a63b4876b0726)) (q (w 0xefc241c2cf1941 0x1dd41e88b9a890b 0x7d4041448788d2 0x1adc5fd86f90df6) (w 0x1dbc26c86230d3a 0x36fc19f876d000a 0xc041dc803b0696 0x3843b587791b2e))))) (q (q (q (q (w 0xe4c21d84330872 0x121c0b482f107a2 0xf242348775000a 0x11a43ba83d10726) (w 0x44608e811081c3 0x1daa19fc3831819 0x11a43ba80e1004e 0x37ec2c740e18ed2)) (q (w 0x14121a5c58509b2 0x9f41028227036a 0x14140db82bc8773 0x136419f42bd840a) (w 0x11a62c28dfb0ed6 0x32c20dec1bd1179 0x209421b84310996 0x1dd401389170ed2))) (q (q (w 0x11a43bc873116e2 0x28458644698ed6 0x122e1568c94890f 0x2b8460b809f074d) (w 0x163c401854f09be 0x122c6fd886700ee 0x209c36688530ee2 0x3843b3852d0d96)) (q (w 0x1dbc00287750ef2 0x1dd45b8876a8917 0x11a6234876f000a 0x140a247ccad0ee9) (w 0x48c4ea449186f2 0x284235846d059e 0x12561eb83cc8927 0x1dac1eb805f0799)))) (q (q (q (w 0x1dd4234842701c2 0x25f41a64497800a 0x126e31e8b58869b 0x1dc430287110825) (w 0x1be2209c0e10ece 0x104c10281b71b02 0x81416141b789b2 0x2f54288882110fe)) (q (w 0x1adc31a8853104e 0x6dc28186c30d72 0x3843b387711bf6 0xe0c3b784d90b0a) (w 0x104e4348a52836f 0x12ce214842b036d 0x12de16784491bdd 0x125c23484b30ed5))) (q (q (w 0x131e4138b2c8967 0x133e3ba85310d96 0x1bd435e88570825 0x9c2b08b2d0de6) (w 0xe0c214842b099e 0x136407087670ed6 0x7f45ec44138ede 0x25ea267c4d9055a)) (q (w 0x133c3b744e393ea 0x114420984b30ed6 0x25ea209c469092e 0x31421efc3df039e) (w 0x211a259c35718c2 0x692278c3ef07ee 0x245c24741a581c2 0x109c2098779034a)))))) (q (q (q (q (q (w 0x1dc4278873108d2 0x3843b3841308d2 0x2e2425b8ca0834b 0x1b4c34e89910d7a) (w 0x1dd429686cb0daa 0x109c39889170946 0x104c3bc84970ede 0x6941bb846906be)) (q (w 0xfe443e87748827 0xddc2098777004e 0x1dac0708767034a 0x28fc5fd41a58ed2) (w 0x6600c80de8827 0x336206fc1690211 0x3843b38771012a 0x11040fe8c5088d3))) (q (q (w 0x17842d985fd06ee 0x215c35e88210266 0x152c2a6885312a2 0x1b3436a86d30a22) (w 0xa0422885310d9e 0x30b2220c9b1014a 0x1b3c22086cd0a26 0x692220c2810a62)) (q (w 0x9c3ba84979982 0x1daa251c76b0ac2 0x1e342814497892e 0x27ac25c84d7096f) (w 0xe0c24b87751636 0x107c1158cb1086e 0x1dac0d283ed082e 0x125e25187690eee)))) (q (q (q (w 0x108c18d843b1695 0x168407080050102 0x128c3b48777034a 0x6941f6848f092e) (w 0x275c3b344238ed6 0x24c44e6448f81c2 0x27ac26b81ef0a06 0x1af42968775163a)) (q (w 0x16fc3438689116e 0x107c65884370706 0x108c2478715082e 0x1dac0d283ed0e62) (w 0x7be25187690eee 0x10a459684cf036d 0x143b7834b09b2 0x209c45b852d0eea))) (q (q (w 0x111c0dbc6830d0e 0x105c20f8cb106a6 0x6941f684a30eee 0x7bc3bc876b0706) (w 0x66c44f81708847 0x292c434862d0b9e 0x9fc36283af1062 0x1d9c38a80a30ee2)) (q (w 0x6941f6842301c2 0x28e0f787790ed6 0x1dc4253845b1b69 0xa0c29886cb104e) (w 0xea416886210a22 0x1b3442981db071e 0x1b5442b88310ee2 0x6941f687750a62))))) (q (q (q (q (w 0x1de407087670ed6 0x6446aa417183de 0x18842ed81711b2a 0xea41c782d10c0e) (w 0x177c31a877103b6 0x20c436688530dae 0x1b5442b81a507da 0x7bc3bc876b0a62)) (q (w 0x362c07087670eea 0x5c607087670e2a 0x5140f8805f1c59 0x92c0858be10cb2) (w 0x11a4115876907ae 0x20c436688530146 0x1dd429886d510ae 0x7bc3bc80e10ed6))) (q (q (w 0x105c20f8cb107da 0x128c3bb81a502e2 0x209c215834a80bf 0x259c051c683036e) (w 0x7bc3bc81a507da 0x1dac02f80050ede 0xea41988e2a80bf 0x5164e481f08217)) (q (w 0x301c4f7845712a1 0x5c640a83f90502 0x23e215843f011d 0xdf20c8c5850915) (w 0x26346458cf317ee 0x1b3440a84bb0a92 0x6720d2c6d30d7a 0x14540bd81310042)))) (q (q (q (w 0x2014429845908c2 0xd2c0c841b78d9a 0x238457583db0323 0x1b2c41386cd10a6) (w 0x1d9c02f876d0a6a 0xab467441db81c2 0x178c0db41ef864e 0x1b4c35e81ef19e6)) (q (w 0xbc45bd41ef8a6a 0x6dc224880b091a 0x2644366880508b2 0x180424d41b78daa) (w 0x1dbc0db84bd09f6 0x2cb4153881f09ae 0x209c3b881ef0aa2 0x14d436a89910d96))) (q (q (w 0x17c3b680e10ece 0x53e1c1814e836f 0x12fc102893b0a1a 0x7be29a86d30d7a) (w 0x7bc0db8ca10321 0x129447080d703b6 0x264436588270a56 0x1db429a81a50daa)) (q (w 0x1dc4070876700be 0x16042df876a8323 0x2c8c2f541a58456 0xd3a0dbc0a110a6) (w 0x6943b581b7014a 0x12e425d87770aa6 0x1b5c30988e10ee2 0x215c4c886cd10a6)))))))) (q (q (q (q (q (w 0x3843b385350daa 0x6443bc805f0eda 0x6440bd84588323 0x14d4366880511c2) (w 0x17c3b680e10ece 0x1ddc115825c834b 0x2540d2876b138e 0x118428a8123033a)) (q (w 0x214c402819108b2 0x1d9c29585350d9a 0x17c3b680e111c2 0x14f41f6888e8323) (w 0x48c65f41a5907a 0x1bbc29d880503d2 0x14842a3858b0792 0x160c2c084a70a3e))) (q (q (w 0x11141f68427160e 0x12f425f80a312ce 0x1de426c8be50972 0xe0c013822b034a) (w 0x1dbc22588e10ee2 0x1dd402f80050eda 0x1dac07087670322 0x1dc406a87788147)) (q (w 0x17c3b680e10ece 0x3542d082f881ab 0x1284051876b004e 0x17c0c88775000a) (w 0x143c5be8580804f 0x316c42840a38a8e 0xd545bd40d590a6 0x9c3b441918622)))) (q (q (q (w 0x3846c58766804f 0x2e8c48b41a5804e 0x142d080811696 0x694502876a8103) (w 0x1d9c02f876d11c2 0x9e013871501c2 0x114a02fc09b060d 0x4bc06a84ad156e)) (q (w 0x201442982d702f6 0x329c3e940d58d9a 0x187c2eb834c81c3 0x4be29686d70c6a) (w 0x20744ee8b6101a9 0x264430986cd05ae 0x1a7422586d70daa 0xa5c2bf40d58d96))) (q (q (w 0x1e1a0bdc5531966 0x1e6a022c0450b6a 0x696013805500a6 0x6de0fa820700fe) (w 0x363a0eac0b103a9 0x76e26c869d104e 0x6e188801b06a1 0x33d20f7c08d0bc1)) (q (w 0x1dfc395425d9676 0x184c12e429786e6 0x1b3212ec5310dae 0x2ef4298851110f2) (w 0x351c03d870085f3 0x914013813f0e96 0x87c3a0815102aa 0x1edc115871d07f6))))) (q (q (w 0x248210fc7a1000a 0x1edc10381db0c56 0x392183c2ab000a 0x215c0608dd5008e) (w 0xb840ba40e58baa 0x46c42a42e185ba 0x81c1c18d048237 0x357c2e9433189b2)) (q (w 0x1941ba80c108ee 0x2c9a1a5c20700a2 0xe0c0288bdd007e 0xc1c3e0803f840e) (w 0x9c00287b702aa 0x3078f66 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,563003283292266516),(2,2040039),(3,163),(4,14631420108),(6,9445881521098660233415),(7,945824578020966747269715558462),(8,136901614182452),(9,4686036001307274756156),(10,4686036001307275018300),(12,37782842987078687123546132),(13,1842152572870754325),(19,1376296),(20,572024230133760047),(22,4612149944720518840373),(23,117661972275253),(26,139649050722388),(28,126455515504777),(30,8117540287063797243956),(31,9408979025193303613478),(32,1004420928229703776),(34,11807177284895879110697),(36,871594416375427379845220909097),(37,69823015329812),(39,125902201888785),(43,959370085729984564),(44,495452590638014509),(47,7221379702755242727682439632977949),(50,53331011903508),(52,108313439338637),(56,837764099563708551),(57,53332488126481),(59,227057674731558),(60,55528894382085),(61,53332488470545),(62,1026907036435193956),(64,631425893781113031530214867100),(66,8449599695888791535749),(69,15385413288531457646644),(70,213862125658156),(71,500916747833382032767538443242131784417324),(72,12013756469),(73,53332488470588),(81,107603732989098573951705156),(83,378330957880664068),(84,86321663205428),(85,117108525670452),(86,117107988783156),(87,86321663090740),(89,999903581418201230),(90,117107988668468),(91,85771907293237),(92,995412076687171719),(93,1945624864925204542),(94,954845044417790005),(98,8377333402272549395711853521682460),(99,69219120722233432773116110),(102,9408956492909435781240),(103,9408979025201760682172),(104,117108525670534),(105,122060219768903),(106,1697913691146199093),(109,1950091625946628101),(111,1035949973442117792),(112,195728371441749),(113,77078245444445487419154622),(114,15827878430676097409044),(115,99143871261569238558179398),(116,56080328089604),(117,238048428597286),(118,128461577598996836237328431),(119,6936818032816577216652),(120,1878069770868924476),(121,30528992889942942473682949),(126,8228238752157111845004),(127,128462463042712374295805999),(131,1711554783766814797),(133,841883855432555732500457570324),(136,42540468506039163069144051482558636242),(137,572015433705332789),(138,1878069770868924493),(139,68727597342756),(140,1148557009912176828),(141,38387453493361539474432020),(142,77380661434343326463181007),(143,139103053717710),(144,563006585048891477),(146,527425932572828993108897931316),(147,224853684985893),(149,1148531717184946321),(151,69827109404701),(152,10773132750418941878276),(153,10773348923201055662084),(154,732948758531360015135107252228),(155,95119098552372),(158,92919806599220),(159,125905424130100),(161,8449455560357066211380),(162,841856052795360005665344487476),(163,139103053660317),(164,1387155418031472676),(165,828760199582089268),(166,623988277066311086771828523061),(167,4575269962973801226268),(172,1324114368627277863),(176,140202229817427),(177,175930249445405),(178,126455515504774),(180,15436669071),(181,202317387923473),(183,30528513198035832360173588),(184,15385147562959034818613),(185,12013690932),(186,4685950429615417294852),(187,136903762026592),(188,1135032464785506401),(189,633902378470203583528598470709),(190,175928974475268),(195,76473118411300977612226612),(199,69825901346857),(200,12101519022650376617992),(201,9298280527668624474236),(202,307041168527758110209454997532),(204,477413449627172868),(205,6491133676272589314955955524771860),(206,1531279404348096532),(207,572025878931538005),(209,563003286044237884),(210,9150242665829321605160),(211,53332488454192),(212,102266259734690),(219,614066621905435571060833452081),(220,37480722248663321169739820),(221,1697926884883038256),(222,175929981124653),(224,69825901404201),(225,69520577224711166858862737),(226,4612181469917105127484),(227,1441321209106374685),(228,130302598029444),(233,114859760166774358537576493),(234,7933059331675972051077),(235,140202431152343),(236,841883855432555732500256227381),(237,1860056472005099558),(238,99140034744183052334538822),(239,544993835538358301),(240,103915459944500),(241,871612550262739617529641279508),(244,846777896962129972),(245,846777896961998900),(246,7047444454062500708488),(247,161085567524908),(248,846774597487591476),(251,6490685541978368007296442041704477),(252,846777896022474804),(253,175926021578769),(256,103916265185332),(257,175930249420817),(268,12550823988),(269,851282595698409525),(270,101716839407668),(271,42041886253730497092842778455584440359),(272,8449455563653923258420),(273,15975119085003753037832),(274,1387141674136010772),(277,139100905775156),(279,139100905906228),(280,4685909895568496910398),(281,9445872513898733871156),(282,136904097587413),(283,851275997957562420),(284,1589840495839584348),(285,846777894210412596),(286,1139514621251829812),(287,572025878931578965),(288,1022420481855488052),(289,1022418281489924148),(291,170428463538214),(292,9335025395928627650612),(293,118208037281844),(294,16644513845),(295,1032498819066385770107799896116),(297,170428396429350),(298,69825901010982),(299,4686017988558100111400),(301,8117535783463230349364),(302,4464562472533249818628),(303,14056914439506230026321),(304,564567156693471044645457993780),(305,8449613206687674122437),(306,1130507421997170850),(307,1026939476591665204),(308,1144036362821042318),(309,279255616047169556),(310,105015844151461),(311,77380587498732847335899188),(312,125358017388679),(324,1139542110049198132),(325,959348643239198748),(327,4665486585927413492045602483912756),(328,1153060607123234868),(329,1441210158431961092),(330,7859209280796557885492),(331,1135023664799686749),(332,52782262820885),(334,85767611654165),(335,9408623198495906701364),(336,68725986803741),(343,8412670129459149176929),(344,631425893006340742994898092084),(345,140200551743650),(347,1139527816062410804),(349,69822545502228),(350,1657500592115269677),(352,77078356174456123116765236),(355,1139511871331786804),(356,860291444220592181),(357,3006815),(358,106397574451265897130270788),(361,76471347276163675183022132),(362,1148542163887808564),(367,12544168821175965876229),(368,38387305937424997776269381),(369,99143871148965503710101574),(372,77380587633858429014261812),(374,116561924366468),(375,93695514430676813738213380),(378,77682819084262887344283700),(380,4612231013362102345796),(381,228705666981956),(383,959370087072161844),(384,126457663250566),(385,59243416400315122732539956),(386,986407079945412756),(387,139104932774056),(388,86321663098932),(389,9335020892328060756020),(394,12839492374438441811996),(396,1837526928123871308),(398,9798992004),(400,3984951637365066612804),(401,932334193106534532),(402,574473397238435683150463270964),(403,4021845121114304888878),(404,16040730765),(405,572025879065829446),(406,1035946675981164678),(408,572013784035213353),(409,307041169708493863709477290012),(410,7708187255893969360901993266790460),(412,881443836964103230413219414052),(414,563005485268566045),(415,572017632325910590),(416,1860056472005165118),(418,68726591070293),(419,7822090597270244720668),(421,56631358726164),(435,7637744768020833730696),(436,102770058244427991660699653),(438,116556286443604),(439,6653363282440614524867427883622408),(440,121510330744989),(441,954848891298914397),(442,26391030841364),(448,1657385142790660173),(456,106691614705112549947719724),(458,69825900986415),(459,5172559195142712144406017662394420),(461,70126147029240944149037108),(462,1842040974185308206),(465,1603336999258169389),(469,954832948380508244),(470,102762605840908451133841428),(471,15384998935372755279892),(475,1121517267924459716),(476,13578190807412156809261),(477,995413179687739445),(481,67299307009266404275240643420846669868),(482,1657394488773713961),(483,38387379746922589688864830),(494,169330495414325),(495,115465624213971494951591983),(496,37480722248671019294900268),(497,572017632728301606),(498,572024230268166185),(499,68726255427637),(500,7600851279873414643848),(501,7895855050620419219524),(514,459413896471044117),(517,32040223852353383504846852),(518,307041169819187842248950251548),(520,954848891298807869),(521,18858491921),(522,9445881522748329836701),(524,9445881522743363739757),(525,64382863906313925882445969),(528,60479649595409),(530,1121514519010222121),(535,1576329145188327502),(538,140202431127709),(542,959353042226012212),(544,4644981320819971062138551379861544),(551,15436906723),(554,262472608211071983405937033245),(558,162734633459748),(559,66526963597329),(561,311998673296368287167057346636),(563,13909844948905871671337),(574,106390158076516981515984917),(576,8389361709),(577,180333128179791),(578,99140034735174203812339791),(579,153937332576273),(580,162730942472230),(584,202317522370639),(585,841892322710077077191563845685),(586,1117014767808708806),(595,1819524075560099884),(600,202317521985581),(601,1657385142387859501),(602,32988570222600),(603,495455339148968016),(610,1603350193599430733),(611,227057674862651),(612,1153061707238965408),(617,1148557009912258750),(618,138554371571884),(622,196819494387759),(625,111234383827305894330892335),(626,14093884496543895789647),(629,13503584176538181550126),(635,131407076245678),(638,118211593625671),(640,4685959440113609506864),(687,180326417088580),(692,1711436584253612092),(707,235311394046032),(724,3186692),(725,972894630654484501),(726,3219460),(730,3317764),(732,436900846270644241),(737,28790497372),(738,176478864670768),(741,1612464595372122159),(744,3449113),(746,3514649),(747,3547417),(751,3547421),(756,3252519),(761,3449129),(762,180324604715016),(764,3547433),(767,999887088206897294),(769,1819512527466643500),(770,1842030525603495980),(773,1144002826575265808),(774,1860056472005361705),(777,3547445),(783,3547447),(784,1824016129241759820),(785,1612358492500041798),(787,999903581619495047),(788,233649442463782),(794,3547457),(796,9408879927867479441540),(797,3318085),(800,3285319),(801,3318087),(805,180325276221445),(807,197367706468360),(809,3318109),(810,3318111),(811,1783483732595425356),(817,1153061709319880894),(820,38387195238944506735353918),(824,126034981261807824027689037),(825,314470321581096005162399907893),(831,7221379650167043433489307002896388),(837,563003285104361501),(841,9482765988851342614706),(842,1878069770868924436),(843,3481957),(846,3383655),(848,3449191),(852,1878056575655616589),(855,66524010323973),(856,175930249486377),(858,33551602663459633196646444),(862,3481969),(863,8120664112),(868,1117012568181407864),(877,66524480446484),(878,4685968450061643415620),(879,15385147558008749203476),(880,8120680508),(881,7139720173415401212078179773694028),(886,202318528946193),(892,202317522280496),(894,153939748495365),(904,15053020599040051159118),(905,68726255525917),(907,117658213589013),(908,1144039658134085701),(919,27179327509),(923,8120680465),(932,1481734860644581396),(933,75264081708555524902273188),(934,238052656455721),(935,8560320698774942154901),(936,1612459097813557295),(938,210015244501051),(939,563005485268828220),(943,195719848419405),(953,3252233),(957,1153061709319880919),(958,68727597703253),(960,66526158225461),(970,180326417072136),(973,1116972980930379896),(974,68725986926652),(989,4649079464413937483852),(1002,1387177408666705956),(1007,378340305340170261),(1012,1720444883556614203),(1014,32040297616812779986288679),(1016,539070413779857984603232212446551745069096),(1020,2892057),(1021,96718751519599949393788981),(1023,68726255427613),(1024,15906668685),(1025,1720444882952806462),(1026,3416421),(1030,169330495422517),(1031,9408812373322977894598),(1032,3383607),(1034,3416445),(1037,34088887156744),(1039,1720444884832018494),(1040,1531277205324841037),(1041,8560320698775009263749),(1042,1148557009912430812),(1043,3383679),(1045,9482775008688068108373),(1047,20669964317),(1049,29061390356),(1050,1612349146651205702),(1051,1396185711593791535),(1053,3911142141423495266380),(1054,1148557009912299708),(1055,3137889),(1056,210562987049040),(1057,1148557009912398040),(1059,4649056940368151035980),(1060,140202229817554),(1061,140204444410069),(1063,436899746758688776),(1065,3416405),(1067,3514721),(1072,563005485268828213),(1073,69827377725500),(1074,1153061709319864508),(1075,210015244730462),(1076,193520556744781),(1077,3137857),(1078,69823015305254),(1081,169328347742228),(1083,3137905),(1085,1153060608666992819),(1086,66526963794000),(1087,32039854985043497118449708),(1090,1878056575655247892),(1091,2941257),(1092,1148555359436914863),(1094,66524010545172),(1097,21476401200),(1102,3416373),(1106,419245490345932343703533315076959039029252),(1107,3579082728199984545812),(1109,1031448570488528965),(1110,3514709),(1111,1148557009912398008),(1116,436895897662758920),(1117,436899746759081992),(1118,8120680496),(1119,1720444883154198590),(1120,9335052421375286984858),(1125,572025879065509936),(1130,1391681012522254396),(1132,1445688469291941908),(1133,21475328041),(1137,3481929),(1139,563017030140674077),(1141,279249567927812104),(1142,1148539963320828061),(1147,3449161),(1149,7969961829217642086441),(1150,1153061709319880926),(1151,477431043759636484),(1152,477413449425846276),(1154,1837526928593731665),(1157,1130524467044843668),(1158,66498853138076352968785928),(1160,4612235510914415722556),(1162,169328817643556),(1163,9408979025201693687970),(1164,66498779238544706290983046),(1165,9335097462319832473764),(1166,139102919516317),(1167,9445872513898264363165),(1168,21475876912),(1169,9335097462319832735908),(1170,2695449),(1171,4685896367176086364180),(1174,170428463489062),(1176,1139514621251829917),(1183,53332488126472),(1187,1711437685778645084),(1188,170432825565222),(1192,15385147558008749203492),(1193,4612172460519632535612),(1194,572025878931578972),(1195,23689936956),(1196,572013780746444808),(1197,169333179981877),(1198,169333179719700),(1199,563017030878871612),(1200,279256165802983444),(1203,23623114844),(1206,1783483730447679532),(1207,972895731307806868),(1208,4058770141607484588068),(1210,68723637919782),(1212,21476401193),(1213,1612356293946564646),(1214,27181383709),(1216,1711436586065633340),(1219,436887649513685000),(1221,4612122918172804685860),(1222,208915598884909),(1223,9372080965826292457557),(1224,3514697),(1225,127008023134415),(1226,14698610903),(1227,3481897),(1229,626464157218722869561577939092),(1230,1035944471051493460),(1232,180325276237865),(1233,193520556818449),(1234,1531279404817883156),(1235,1531279404817883218),(1236,562984041838952484),(1238,68725651447861),(1242,3252228),(1244,13909813420951983489065),(1245,1711437685778587740),(1247,18790817812),(1248,1441221706860896260),(1249,180333128056873),(1250,1603350193733673028),(1255,24763727889),(1260,81916368027656),(1261,71335183677961896652873934),(1263,1819630178432040989),(1265,1531292598890307652),(1267,93701159985642116535959590),(1272,495455339148984400),(1273,563006585048694801),(1274,202315508604967),(1275,9187469458837173182505),(1276,53332488536072),(1277,138551150108828),(1278,1441305819500363805),(1279,572017632124321840),(1280,1531292599561445461),(1282,436895897662758932),(1283,1612349146651205670),(1284,13577375654783446523941),(1286,1148555358832672879),(1289,1711437685778513980),(1291,1720444885033402430),(1292,1130533264211607716),(1293,9445881505701738938530),(1294,1135032458745126981),(1295,3910970977696532963349),(1296,1153058408234655928),(1297,1153061709319749822),(1298,1711436584052031547),(1300,1139540462862303411),(1302,1612349146651205673),(1303,911230263721344474257608540208),(1304,1148557001321357353),(1305,1445702215133593620),(1306,1950093276489261064),(1307,972895731105669161),(1308,16644513833),(1313,1720545490481061935),(1315,1720444882952806479),(1317,1585336894333083677),(1318,572010485097603134),(1319,544961945942654984),(1320,1531277205727518788),(1322,1585336894333083733),(1323,1153061709319692478),(1324,69827377815605),(1326,6493974569610130817159),(1327,572025880273805374),(1328,238065742643241),(1329,563005483322056712),(1332,1612345298024710185),(1333,1117015317564457080),(1334,9150557956291044147320),(1335,125350835552297),(1336,972895731306995753),(1337,484579704815126546761938869427056553533444),(1339,1477236208819634217),(1342,111230621286068629181153360),(1344,193522435891277),(1345,24696938593),(1348,3137817),(1350,208924121587765),(1352,972894631593811989),(1356,66524614664230),(1359,153937332477957),(1361,544994935452770340),(1362,9335047913376740253780),(1363,1612345298024915023),(1364,8120336392),(1367,1603340847884836949),(1368,927853683961716870),(1370,4649056940368352362572),(1372,990910129817288852),(1374,202326179323945),(1375,1333088032240345093),(1379,4686022490508124471376),(1380,9408974522153566978238),(1385,118761684983879),(1386,1819512527466668073),(1389,1720444884026376251),(1390,544996034964144169),(1394,238052791263291),(1395,69827176546364),(1396,122060220833990),(1399,9335169515514481582200),(1400,76473265944715673285705885),(1403,13135667103081949831245),(1404,572025878461530165),(1406,307041169708493863709275947036),(1407,122060220711059),(1410,68916815471344631917691028),(1411,14942434715138039472204),(1412,14610393321811267543116),(1413,4685909895568832315421),(1414,18790645777),(1417,1004420928631717972),(1418,1121517267924459668),(1419,224868919058440),(1421,1148557009912430780),(1422,1148557009912316094),(1423,382840057213919282),(1424,1657393389127729200),(1425,1585447395251576900),(1426,60479649595433),(1427,436900846270488584),(1428,14027423943),(1430,210015244632123),(1432,122060220809287),(1433,436900846270316552),(1436,563016480653590596),(1437,2400260),(1438,9408960992658691424352),(1439,10330654112321578319948),(1441,18858098736),(1442,93090977841985093397528616),(1443,21475876905),(1445,9445881522747927675086),(1446,8523395679932774629508),(1449,66526963810396),(1451,130307430326404),(1452,12102532341912451006532),(1453,13209454080476299665487),(1454,9445877016948135886974),(1455,170431214927919),(1456,13209345994085242626116),(1458,8523817001),(1460,1139547061006074044),(1464,8120967262),(1465,21475876924),(1466,4686036004056188289104),(1469,1477236208819552264),(1471,202317388062737),(1472,59380138213393),(1473,14942362657544404156492),(1474,1585335794821365789),(1475,1819630178432155689),(1476,196819494387791),(1477,1720444883556876350),(1478,495449291499372592),(1479,3726679202636424151060),(1480,9335178527112722612397),(1481,1860047126156328998),(1485,118761685950662),(1490,210563859578960),(1491,990910679573217349),(1492,22012264465),(1493,27449819221),(1495,572025880273862718),(1496,1531276106215890964),(1497,116558701961237),(1499,1126026915805282482),(1500,169328817643540),(1503,1391671665398423588),(1504,1531277205324726301),(1506,1387155418031472669),(1508,9335178530960543547549),(1509,1391667816772050980),(1510,118761685926095),(1511,4685909890619889123357),(1513,67103352950438942177542276),(1514,210015244730478),(1516,60479649595440),(1519,130307430326444),(1520,999917878962151559),(1521,93090977729386306418868264),(1522,4058770140507771895876),(1523,436900846270488596),(1526,999917328870793351),(1527,1153060607593439420),(1529,138003609223383),(1533,24696963089),(1534,138554371571901),(1537,2695489),(1538,202317522141225),(1539,1711436585126035509),(1542,4685968444013859700798),(1543,12684566590),(1545,1148557009912266936),(1546,126457663250599),(1549,175930249560117),(1552,138554371514557),(1553,180325276221481),(1555,77380587633858430155210914),(1559,16040902799),(1561,68726255525973),(1562,1711436585125765173),(1563,1144052860529213624),(1565,1071984270166999175),(1566,32039854985043497118474286),(1567,1040453574143393927),(1568,68727597416477),(1569,1657368647431487533),(1570,1720444885033345086),(1571,7464233776522707238867563194990636),(1572,4612176960270029504558),(1574,477413449425846281),(1576,202316515500080),(1578,1531276106215891012),(1582,10773132750418941878293),(1586,1842030525804879918),(1588,37782842978067640652111918),(1589,202317522141229),(1590,76473782525628771802038429),(1591,1711436585126027349),(1593,162738794266665),(1595,4095641104608263618604),(1597,8523817020),(1598,6912720937),(1599,633902378359563656982693609687),(1600,32039854985043497118474284),(1602,8120508436),(1605,208915598770235),(1607,24696938537),(1608,436875554885640197),(1611,891803995416363143),(1614,1612349146650951721),(1616,180326282944580),(1617,21475876881),(1618,222108462866476),(1622,8120967260),(1627,1819512527668027438),(1632,14832050273),(1634,1148554260395049150),(1635,68727597416507),(1638,6494042131851214160008),(1640,76472675441733133644497041),(1642,12544204851622588293140),(1648,9335178522163913654445),(1649,1387164214124494893),(1650,9371648620262064889941),(1651,572023680243867677),(1653,991279),(1654,27448221717),(1655,180326148710470),(1663,1116978477548609557),(1664,85768350113813),(1665,1121522215793655977),(1667,68726255427601),(1670,136349106503689),(1673,3023169),(1674,9408979025202096079020),(1679,1139540463332327612),(1681,13577263049395371565060),(1683,9408965499558397722799),(1685,43985162895368),(1687,1044962114592628775),(1688,9408965503957450866848),(1690,4686022494356817879087),(1691,4026695697),(1692,9445872513899338244253),(1695,1616862092127354942),(1696,1657385142521823249),(1697,21475344401),(1700,53332622688273),(1702,58278344491012),(1710,1153061709319626942),(1715,270245117116448776),(1717,69825297088550),(1719,477415099163066372),(1720,53332622516244),(1725,4026867732),(1726,29139809837076),(1729,1819630178432172085),(1730,314473948358500805854194155564),(1731,140204511453359),(1736,224857241894961),(1737,178677753569324),(1743,1819630179841818677),(1747,7637807827212716613768),(1748,9335083949870810767524),(1749,9335169515514951745656),(1750,4697784337),(1751,1139532216055480348),(1752,891805646093164679),(1754,1819512527667970077),(1756,1441321209106374676),(1757,202326045106217),(1759,1031444175731146949),(1762,53332622671913),(1763,761199606222610503),(1766,633901773896604304574244364498),(1769,1819630178432000029),(1770,193520556679197),(1772,193520556818511),(1773,222122824515644),(1775,1819630178432065565),(1778,222122824515613),(1779,11806393638217872670749),(1781,106397278519729434342834205),(1785,1477219162093846533),(1790,262473817026211139640973705260),(1791,1950087778931122184),(1795,1052286514151715392830902485068),(1798,13909844948905871671304),(1799,21475328017),(1802,116557896908809),(1805,1720444883154100286),(1806,194069977014277),(1807,9408884439714182652111),(1812,123315045764145496264917068),(1813,841883855432555732500256227348),(1815,563017580701925422),(1823,9408979025202230313134),(1826,812186593374775202268337193009),(1828,1477237307995709508),(1834,235860210229328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c10d841913e1 0x6840cb87410f66 0x38fc2a9859909ae 0x2c740678427000a) (w 0xa8c067c5a11aba 0x1e845af83908343 0x1a3c13a83bb0c3e 0xfb43d989670126)) (q (w 0xacc61381ab0426 0x1d043dc80cf056a 0x16842a980050f6e 0x12e44f840cf8342) (w 0x47c26b8427104a 0x35740d0c599163a 0x150c1e983830aa6 0x33c00885a10f66))) (q (q (w 0xecc169421b860e 0xf4c10d82b505d2 0x168406780110a86 0x33e18387410aa6) (w 0x5443da813f0e95 0xf7c281897b064e 0x209c35e858b15b6 0x1a0c34481f50d3a)) (q (w 0x30344b38b8d0852 0x47c3d983530706 0x1edc06787c109b2 0xfb41838011000a) (w 0x441e985428437 0xffc61e434d860e 0x15440498bd90856 0x2b9c155833f0a9e)))) (q (q (q (w 0x1ee4139823d039a 0x33c3e0874109b2 0x143db82b70e3a 0xc1c008834d0f66) (w 0xd465d2858a869f 0x15fc2c185470972 0x33c3e084d90436 0x1edc1a687b30706)) (q (w 0x1f04155834f000a 0xe0443f421b819e 0x25c440282050d72 0x2b6c70d83270672) (w 0xce622584d9117e 0x328c3118dc70e01 0x1c721a6c6350d42 0xbc46d8830901ca))) (q (q (w 0x281c311870102a2 0x1bd431a86a11946 0x13643dc86f70de2 0xed4176434f812a) (w 0x7e4237823b1a06 0x4fc0c382411246 0x37f20c3c011093a 0xe0c5ec86dd040a)) (q (w 0x144c1ca823b864e 0x162c45f8adb1c36 0xaac26c87b9069e 0xd32193c0050f6e) (w 0xc7437b86f102b6 0x48c09e81730672 0xb4c0fc81eb039a 0xaac0c387b5064e))))) (q (q (q (q (w 0x143db87410f72 0xc1c00880cf0f82 0x21ac19c415b8f66 0x4fc3da82ab057e) (w 0x143db87b90246 0x73413987b30f82 0xb4e24e846c830f 0x386c169823b0f69)) (q (w 0x153c2a8862b104e 0x90c1558ae7057e 0x143db84d90f72 0x386c11d42d38022) (w 0x153c2a8862b104e 0x13641558ae7057e 0x11cc1da8d028477 0x1ed4436849d043e))) (q (q (w 0x1ee4573823b0a26 0x4400287b709b2 0x8f40e6818705a6 0x56c13985790e82) (w 0x33c3e0821b0f66 0x1ee4089415b860e 0x33c3e080050f6e 0x5aa067c7b302b6)) (q (w 0x18d419a415b870e 0x215c36688150dae 0x62c013416b8daa 0x4fe09f8026830f) (w 0x35241f783f70f75 0x7aa0c5c42100f6 0x340c013421b8a42 0x10621c8040843f)))) (q (q (q (w 0x1eda11dc33f0fe9 0x10dc00442d3800a 0xb5c62343078862 0x3144591835f03fa) (w 0x1b6c3fd884704ea 0x18d41c184451b72 0x1b4c35e89910c26 0x1b5442b86d70142)) (q (w 0x28642c043278a5a 0xce620e8aa4866b 0xd1a0d1c5690345 0x10e45f0428b8516) (w 0xbd617a8290868f 0x34d21a6c0051591 0x43448c434f89ce 0xdf625586b486ab))) (q (q (w 0x3312079c0a501e5 0xe242dc4381800a 0xe4608683968713 0x39121cac0070829) (w 0x6c464043978982 0xda604f83688363 0x14840a582650435 0x83e10780268297)) (q (w 0x9a09cc139004d 0x12740134137826e 0xeee24c802684cb 0x9a106c20d004d) (w 0x14c013405580aa 0x4f609e802680a7 0x9a0bfc17f004d 0x57c013415d82ba)))))) (q (q (q (q (q (w 0x4ee09d802682bf 0x9a0a0c141004d 0x60c01340118022 0x6060c080268307) (w 0x9a0c4c189004d 0x59c2524027830a 0x59e0b384a0830b 0x2ba20f1c09b03c5)) (q (w 0x4fc23743df8876 0x105e0b28026882b 0x5aa20cc28110c5 0xd5c36688150ad2) (w 0x5ae36a8857088e 0x2221abc2f30cfd 0x108e02e820f00aa 0x114e15a84ef0701))) (q (q (w 0x115e1548b43162d 0x11663f380050fb9 0x116e3e58dbb16d1 0x24b2234c8d91bb5) (w 0x2c41df448b9a9a 0x2bbc3d6839305ce 0x34342fa40b18636 0x300c707431b8e16)) (q (w 0x124218dc70b0636 0x212c3e5448d89b6 0x4461c98110891f 0x29a426b851713cd) (w 0x554408869d193a 0x11340a088228923 0xbac4b744978776 0x2e2c56983408933)))) (q (q (q (w 0x34fc3114341904e 0x2e6c11a82f1084e 0x12761a0862a8937 0x1f0c113844b1795) (w 0x4dc09d82810426 0x1c418e42278246 0x41408480c90196 0x94011887280e3)) (q (w 0x1f540938318820b 0x91a093cc490982 0x7fe0ff8ad5194a 0x285a123c05314b9) (w 0x952156c2ad09ce 0x2ba424a44a182aa 0xec01343018602 0x21c194807e892b))) (q (q (w 0x135c617850b03ea 0x18410781ca80ff 0x4ec23643298276 0x16d46c1413b899a) (w 0x2845d883268947 0x12963d08b7110d2 0x215c36688530ac2 0x12b654185350daa)) (q (w 0xfe40b884410f69 0x12b20b8c52d0d9a 0x110629a86d30d7a 0x11043df81710f41) (w 0x14d436986bd1506 0x11066c8831882e3 0x102a256c1af1885 0x53c18844cf8042))))) (q (q (q (q (w 0xea41d3801d071e 0x184c0528105111a 0x264436688530dae 0x303a052c52f0daa) (w 0x12e40dc8b69054a 0xd7c25982d70a06 0xf6c1f688471646 0x21a45b88ceb10fa)) (q (w 0x1b5442b89910a56 0xe0c29a86d30d7a 0x135c5fd8702829f 0x111c1ed83268623) (w 0x215c434838316e2 0x1af4541852f0daa 0x184c4ad852f0da6 0x383a193c52f0dae))) (q (q (w 0x34c21c7c6ff1ade 0x43425182a317e6 0x2d7c38d8b13071e 0xc9c3d3882f0dfa) (w 0x84c29583d70b0a 0x184c2eb861f0c6a 0x1b4c35e8a830dae 0x22920b8c1710a5e)) (q (w 0x256c1ee80d5014a 0xa645e28b5f0f02 0x5c43e387a30f8a 0x84c36b861f0c26) (w 0x28642cb40a58a5e 0x1cac09f810d00fe 0x1c3402184b90b4e 0xc3c281814f0fb2)))) (q (q (q (w 0xd7c16782d70416 0x211c5918c5106b6 0x2644052852b0b0a 0x21a436986bd1506) (w 0xfec5b883db084e 0x1b5442b8383088e 0x70c159407f8a6a 0x10ec00383cd1a62)) (q (w 0x10ec2a98d30814b 0x31fc2cb40d5821a 0x2a0c1a2807e82e3 0x1fe29a86d30d7a) (w 0x6e443f835b1069 0x135c2818c6b0676 0xa8c15282a90b3e 0x211a193c3db084e))) (q (q (w 0x12e4178848d19de 0x1b841398581079a 0x1b2c34e8585064e 0x1b4c35e86d51322) (w 0xf6c21383ed0706 0x1e842a9853516e2 0x18ec6ed438f8f5e 0xd6c24683970ac6)) (q (w 0xe3c1fe884718a2 0x1e9c6568b7107b6 0x264435e8a8300fe 0x1b5c36a86d30c6a) (w 0x14ac1eb85850a6a 0x1f1c4fe871e80ff 0x167c06a8310871f 0x29206ac5530876))))))) (q (q (q (q (q (q (w 0xb0c38181f5021a 0x154c06a82a30e6e 0x169c5f98170814b 0x33ac21d838f014a) (w 0x175c31a87b30a56 0x14cc36986bd0dae 0x1fe29583d700fe 0x110a052cdb91201)) (q (w 0x215c1b9841102d6 0xe8c65240d58daa 0x74c6a682be82d7 0x149c0f841718502) (w 0xc4667589fc83a7 0x377a1b9c5151711 0x1abc3ca438f92fa 0x82c6a04105820a))) (q (q (w 0x83c0a88180872f 0x1c15182b3125a 0xa9410289008747 0x1bf467586e10d7e) (w 0xf3629786d70bae 0x29ca194c4cd0651 0x112c59c802509ba 0x1b2c34e86cd100a)) (q (w 0x14940a240258a5a 0x12e4239846d059e 0x12ec0128aa2828b 0x5161398144804b) (w 0xd9c0e583430715 0xdf20e5c0610112 0x18e21a1cc51054a 0x5840ce437d802e)))) (q (q (q (w 0x14c436688530142 0x14ac1eb837d04ba 0x1eca0b0c07f000e 0x215c4ad87b9094a) (w 0x1b3436a861310a6 0x5860b085310dae 0x348a12ec20f0395 0x1b5c30981050706)) (q (w 0x1b4c35e86d51322 0x13bc61d437d8a62 0x12e416782f88823 0x113409f846d08de) (w 0x2014070814e85f3 0xa7a221c52d0d9a 0x114c09e805504ba 0x1296115810d0c72))) (q (q (w 0xeec221c5850885 0x1c7c21d84a489cf 0xb5c5d4805f0e06 0x175c27384a58f86) (w 0x1b544c888530dae 0xeec29686cd100a 0x1f3450e82cc89cf 0x264442b80e109ce)) (q (w 0x1b3436a85d7100a 0x3861dd852d0dae 0xe6416a84530351 0x387c49180090862) (w 0x1c226813f0276 0x264422184a4859b 0x1b542eb8853100a 0xb3429686d70d9a))))) (q (q (q (q (w 0x58429583d701c2 0x1052166c00700fe 0x32841678a1d089a 0xfbc1fb8991108e) (w 0x14cc65686d516e2 0x38416687cd0fd6 0x1c2c2852b07ae 0x222070c16100fe)) (q (w 0x2260868061041e 0x382166c3bb05f1 0x65c1c842f98efa 0x56c26a871f0e06) (w 0x12e41a483ed080e 0x11b43a782cd082a 0x1c22683bb027e 0x3842b0816100fe))) (q (q (w 0xbe429886d30d7a 0x31740108b3a859b 0xb5c34a8461050a 0xb343e184bb01e2) (w 0x1b3440280e102c2 0x53a070c2f90a62 0x3842c287bf0f72 0x38607087b30efa)) (q (w 0xbf40af8053192d 0xcbc0a082ec81e3 0x12e40dc846d08d6 0xee437c850303fa) (w 0x6a41c0825109ae 0x1af458984530566 0xe0c36b86d30c26 0xeec09d82130a62)))) (q (q (q (w 0x1c2c28451089a 0x3843d787a300fe 0x268c1a183968277 0xa4a0a0c20b1a86) (w 0x1ea4109810519c6 0x184c31a87a50f46 0x14d436a89910dae 0x5f209dc0e10276)) (q (w 0x257401086350f52 0x45c29886d70c26 0x1e84070813b0502 0x72c0d4413b81c2) (w 0x13ac165842e829f 0x7f425c850306be 0x114c11e8a2f16d2 0xfb421388570d7a))) (q (q (w 0x32b45b886d50da6 0x161429583830a5a 0x1e8c03f8475000e 0x57e09d855301c2) (w 0x16c18180330721 0x2d341f686ff00aa 0x14ac1eb8cad0282 0x3843d1807f08ea)) (q (w 0x1c14f81370356 0x215c35e84530276 0x1b543698b130c6a 0x1ebc29880d50dae) (w 0x1e8c03f858502be 0xce07087a101c2 0xad4036820d03e5 0x311a03fc4ef02ba)))))) (q (q (q (q (q (w 0x338400440d598ee 0x22ac63740e1828e 0x4ee40a885313c6 0x50a0a0c3d70791) (w 0x9043a7414383c2 0x142c0c28d2e82bb 0xe1c02784891342 0x1b5c2fc852b0412)) (q (w 0x1b4c35e86d51322 0x81c530404f8a5e 0xcc29a86d70c6a 0xd2c1d08c228067) (w 0x30120afc38312ce 0x1441bc830f06ba 0x2fc2f0813482c3 0x289205fcabf0b52))) (q (q (w 0xbc4574417d84f6 0x1b544c88cef030b 0x2320f0c5310066 0x103c628866d040a) (w 0x20bc0f084a315fa 0xe7c5b8887d07b6 0x1af431a85610066 0x1b544c881050da6)) (q (w 0xe0c29886d70c26 0x84c5af80a483c3 0x1af454181e0814b 0x24020f0c5310da6) (w 0xa942cf84d70772 0x18d437e84a30546 0x1b4c35e86130bae 0x14c436b861f16be)))) (q (q (q (w 0x2fb41aa41f38426 0x154c1c98d871262 0x7cc3e24209883a 0x10ec2a981e10f8e) (w 0x33bc23b825283c3 0x140c6f58afd032a 0x7f45b484b9091a 0x1b840de82c304e6)) (q (w 0x21f41f683db064e 0x15841cf852b16e2 0x187c31a80330aa6 0x2644365869d0dae) (w 0x1b4c35e86d510ae 0x36fa0f9c3830a6a 0x90618584350412 0x167c26b8c6b1a99))) (q (q (w 0xbbc301427b8546 0xb0c0de85b503fa 0x3834023827b0dc2 0xcc1c9838303e6) (w 0x1b5c30f86350aa6 0x7ce29a86d30d7a 0x2a0c29585a703c2 0x10ec29a86d30d7a)) (q (w 0x1f1c2a9827a8597 0x36fc15842cd8876 0x107421a810d0412 0x277c38f830b0156) (w 0xb3416185b503fa 0x383402680470e06 0x1b5c31a80070726 0x10ec3e386d30d7a))))) (q (q (q (q (w 0xb36122847e8563 0x154c151859f09ae 0x90438f42ed8876 0x13fc41a87c313fa) (w 0x1c0c17682c303fa 0xcc1588387030a 0x1b2c34e85d7000e 0x1b5c31a87c70876)) (q (w 0xb2c3e282418a6a 0xac629585a703c2 0xb2e02980550639 0x167426b83b91a99) (w 0x18d410984a30546 0x1b4c35e86d70c26 0xbb65b884270a6a 0x2e24179844b05c5))) (q (q (w 0xcec65288470c76 0x167426b850318d6 0x109c1ed85850546 0x9e4189840e85df) (w 0x19e44b689df085e 0x1dcc2da81fd0cde 0x161437082c3037a 0x2dc41ed8033073e)) (q (w 0x14d436b8635008e 0xd6c31d82e285f3 0x140c4238ca50976 0x151c26b8a81131a) (w 0xbbc2cd859d0fc6 0xbb40f982f90546 0xf6c2138e0d008e 0x1614656838316e2)))) (q (q (q (w 0xac40198393073e 0x1b2c34e86cd102a 0x2a0c36a88571322 0x7ce29a86d30d7a) (w 0x78437e81710f99 0x1b5c30985d70c6a 0x1f1c29a86cd102a 0x614166417183e6)) (q (w 0x1a74151859d09ae 0xcc29a843b0d96 0x72c26441e18f8a 0x92c086813f0596) (w 0x7d4381871f0f86 0x31046638273004a 0x78437082c30e6e 0xac40b882410f9a))) (q (q (w 0x18d43e3843b0f8a 0x960f985350dae 0xacc11b813704b9 0x91a0b8c007056a) (w 0x754004831d00c6 0x2ee413a80a483c3 0x30541e741f38dfa 0x29c0c28df28483)) (q (w 0x2644019839f1552 0x4340f041858daa 0xbc414a81dc83c3 0x24c41aa41dd800e) (w 0x18d413d84a2852b 0x4141c186d30d7a 0x1b5c30986d51322 0x1af454185530a6a)))))))) (q (q (q (q (q (q (q (w 0xd52158c5350da6 0x12e40ad870301e2 0x1074444893118da 0x1af4158882f0e3e) (w 0x14d436b86d30c26 0x1c01980250aa6 0x264408282ec8563 0x14d436b86130daa)) (q (w 0xbb61be8a98859b 0xb3629585a70599 0x14d43668815151a 0x102c2a3898085df) (w 0xac417742f9869a 0x306c15182f88607 0x2742298a1b0356 0x1f3408b828112ba))) (q (q (w 0x184c40a8a8d0606 0x14d436b86cd0c6a 0x14ac15885a7004a 0x132c4ed4117800e) (w 0x2edc04888c10012 0x2462268553023e 0xe4c158c2f7079d 0x3ec04142f78066)) (q (w 0x7741e740fb8846 0x264408b896707da 0xe4c61f86d510ae 0x77601980250a6a) (w 0x96c18e82e70011 0xbe6125843506e2 0x7743e383110e3d 0x14d436b85d70c6a)))) (q (q (q (w 0x941c98c3f05f2 0x941588033022e 0x211a012c0330726 0x2cc424841178906) (w 0x154c55e859e83bb 0x9429786d30d7a 0x18d454182cd12f2 0x14bc36986bd0dae)) (q (w 0x154c0ee42cd804a 0xe4c16687cd0f8a 0x9429786cb0066 0x14bc3a686d6859b) (w 0x119a166c2cd004a 0xcc29a83930706 0x30fc14a42f9804a 0x36bc38f8453052b))) (q (q (w 0x1c0c309882f05ee 0x1f3429a804f0dae 0xcc166839305f2 0x18d43588007004a) (w 0x13e01285350dae 0xb3602882231909 0x14c217bcc51108d 0x13c0128051030a)) (q (w 0x25f46e9404f81ae 0x18d43e3804f0e3e 0x9429886d70bae 0x2ae2012c43b05f2) (w 0x33943d8404f9b7e 0x2f5217cc967030b 0x9a2181c4af0956 0x85413541e783ce))))) (q (q (q (q (w 0x10ac26f833e84d3 0x8c6215823084d7 0x30344ff837b0881 0xc3e13489270ce6) (w 0x25b417987731a55 0x31dc5ec81fd0882 0x9f441e87ef0fca 0xe0c4b0826904e6)) (q (w 0x3292189c0050426 0x18d430985b51b72 0x1114599868f008e 0x9145c943278142) (w 0x16d219fc80d0c12 0x3d406480bd002e 0xcfc1398cb701f2 0x2474086800900c6))) (q (q (w 0xd7c6d687e50e1e 0x211c1ad891706a6 0xe0c1cf8327084e 0x28418982a9000a) (w 0x134c3f7433f800e 0x28418982a3067e 0x11c31a84a28627 0xe0c2228b330d1e)) (q (w 0x1b40a7433f8142 0xc7416581b70062 0x3d412380c90196 0x2f6403181f501f2) (w 0x211c1a9835f0d92 0x1c2c48e810d067e 0x84c4b082730316 0xfdc18987e70142)))) (q (q (q (w 0x3e600383ed07de 0x25b44da801717a5 0xaa40fa8205048e 0x16d20a7c007054a) (w 0xb140608cb7008e 0x1be436186350bae 0x1c2c031810d029e 0xd4c1af8dad0d92)) (q (w 0x109c423835b123a 0xf5c07c82a9064e 0xfb405083130fce 0xe0c1fb83ef073e) (w 0x1c21d891681f3 0x1841598070829f 0x2f62038c00700b6 0x62e220887f09c2))) (q (q (w 0x6de54188770605 0x9ac13482bb0315 0x3e40db80a10556 0xda207cc3f707de) (w 0x18b44da889d10a6 0x110443f8d8308ae 0xfbc38886210cae 0x9f4050826907ee)) (q (w 0x26d20c5c213163e 0x184c42980c106d2 0x142c36186b90bae 0x28413e82b912da) (w 0x6e20dbc2a50552 0x30400f801d02de 0x17542da8c6b0a06 0x11a430786110d7a)))))) (q (q (q (q (q (w 0x28410981b7101a 0x11a200ec2a50552 0xc3a00fc62118ca 0xfdc1f7818b0856) (w 0x36e20dbc2ab0142 0x3aa134c6350c26 0x163c4ff86f7039e 0x3ae155842b09d2)) (q (w 0x73e21583770cd1 0xfdc1f7801f0e21 0x31944ab401f8426 0xddc0758675088a) (w 0xaac57e840f0856 0x34341c2890c81d7 0x7d40f0426b8e16 0x7862108bd90e16))) (q (q (w 0x2cc02c804f0fad 0x2c0f082a3011a 0x10d4574830102d2 0x1f9c3f084db0876) (w 0x2e33683530f5a 0x2c42658b571571 0x30fc0048c6d01a2 0x2c21d843508a6)) (q (w 0xd4c3d685530726 0xfb457e840f000e 0x3e43f380d70ac2 0x113470f80908017) (w 0x273c0ad408d8776 0x10d400482090e16 0xcdc19d8007019a 0x1eb43fa800b065e)))) (q (q (q (w 0x9b41d1400b81f2 0x34c44768053048e 0x43400480630602 0x154c126843b0412) (w 0x1a3c30f8063800e 0x1eb41358383088a 0x10ec03f82948123 0x244058c0070726)) (q (w 0xf6c3d687f504d6 0x3e41f6800b07b2 0x1f9c08987e08017 0x247415880088123) (w 0x1584075832f14d6 0x2c1c987e701ae 0x2c04880f90f5a 0x2ae407880d08123))) (q (q (w 0x367c3218b59059e 0x1a1c3f0863511ee 0x11141358ac70d1e 0x24418b84290a9e) (w 0x1eb43f383ed0706 0x245a005c00b01f2 0x24600387b11626 0xdb4066c7a90225)) (q (w 0x3e400583ed0122 0xbc447b855e81d7 0xe0c22283cb0d0e 0x29207cc2cf084e) (w 0x3e41db40a5854a 0xf441c980f9846a 0xfb400580eb02b7 0x2dcc07286328017))))) (q (q (q (q (w 0x1dcc22084b481d7 0x16d20f0c657042a 0x9fc109846900f2 0x1ca43f387d70132) (w 0x184c05282be8413 0x1a3c02386350c3e 0x26413f84451666 0xafc2058224814b)) (q (w 0x18d4309826901b6 0x23042af80c30ca2 0x2dc55c804f059e 0x211c1ad83530602) (w 0x2643f387e1014a 0x11441c1843b04fe 0xe4c3fa87290412 0x1fd4104843b011a))) (q (q (w 0x25f46cf408d8726 0x111434786350bae 0x78446c40a58706 0x264052842b0ff6) (w 0x1ca4046827f0fce 0xfec1ff83f30f5a 0x23600583ed0e52 0xc1c0bd84d10591)) (q (w 0x209448b883d0b42 0x6da061c007000a 0x30c0c283fb0e4a 0x31ac04740db87da) (w 0x18c441386bd165a 0xe0c05287fb0c56 0x1c6c3d483f307fe 0x30c0c280db133a)))) (q (q (q (w 0x234002800b07da 0x2c5405b832c811f 0x1404780a587a2 0x2e1f6800b011a) (w 0x12c57c809d02e9 0x1f5a046c2810556 0x242c02782cf038a 0x16742cd84d709da)) (q (w 0x140c1af8440811f 0x12ec61a8b21088a 0x1f5c40a86bd10ae 0x13c31686310c66) (w 0x23c15182b11836 0xa043f38c3f01a2 0x10ec21a83830726 0x127c0f28188811f))) (q (q (w 0x13c27b8c150076 0xf7c059836b0602 0x1674617843b086a 0x20543f840b78876) (w 0x2744da8157113a 0x25844ba81ab0c5a 0x2dc15182b31836 0x934109808f0fc2)) (q (w 0x23e00382810fce 0x1fd205bc3bb08d9 0x1eb43f3808f011a 0xff41f887290b4e) (w 0xfb43f983f90802 0xfb40ad408d8016 0xa941028a1e811f 0xb145af891512ba))))))) (q (q (q (q (q (q (w 0x18d430f86131836 0x11aa06dc2130502 0xb3c25c87a504ca 0x2c8c24684490896) (w 0x1b0c2228847154e 0x1ea4328868f0d4e 0xfc41fe80db0706 0x23c1fc87a906da)) (q (w 0xfe41b68a59011a 0x11a20adc08d011e 0x5d605082130b6a 0x31dc00e819917b1) (w 0x5bc096817504ea 0x1fac3ec8a1d00f2 0x1e610980a10706 0x2c7c2348b830039))) (q (q (w 0x4b605082130706 0x3544b688330d85 0x31dc00e8bd903fa 0x1144096827d04ea) (w 0xe0c3f580a100f2 0xfdc1f780050fc6 0x234047815b0f5e 0x1764062400b8016)) (q (w 0x840ab89b51202 0x26a44ba89610c56 0x7614082131836 0x143462889f5024d) (w 0x22742f986bd0912 0x3714316862f0c62 0xa04103838311b6 0x66a046c7e700f3)))) (q (q (q (w 0x4a444e86330fa6 0x359c1bb85cf0baa 0x36fc0288be70182 0x109c21c8433012a) (w 0xa0411a83b7162a 0x23c3d48078811f 0xfe41fe83f1011a 0x98a046c3ed0016)) (q (w 0x88c347408f8872 0x1446b88445018b 0x35c206ac2070706 0x9ac086841b012a) (w 0x1ca45358dc504e6 0x49e1f6800b084e 0xb3c6118dff0ca1 0x34410383831572))) (q (q (w 0x1f840938c3f00a2 0x1ca41c9800b07da 0x2ae432889c281a3 0x81c1a580950446) (w 0x1441f680d5087e 0x35f2068c0d10016 0x34600580d10132 0x18cc46d827308b5)) (q (w 0x26fc2e985d50d7a 0x1fcc06887ad0142 0x3461f6800b011a 0x329206ac0a10695) (w 0x188400f818b031a 0x7e05083f707de 0x7a093c43b08a5 0xe0c0328be706b6))))) (q (q (q (q (w 0x168469c8306803f 0x4b60038553122e 0x27dc1b680a1003d 0x143ee800b07da) (w 0x175c022401f81a2 0x2441e286c30c6a 0x1ebc04a8b150f52 0x2c1f68095162a)) (q (w 0x11600f80d1011a 0x154c2d0812d1b99 0x292046c3d10726 0x1141a540a5800a) (w 0x8b2022c01f0016 0x112068c129177e 0x2e00f800b01aa 0x126a00fc08f0f85))) (q (q (w 0x1f1c26c8059094e 0x23404787c30f9e 0x1f1411a83b707a2 0xc5432987a3000a) (w 0x35c00583ed0ac2 0x16624787ce808b 0x123c3e78015003d 0x1f3414080050f8a)) (q (w 0x1e8c11a83b7084e 0x5600583ed008a 0x1f1200fc413090d 0x1f0a022c0050942) (w 0x4b425c827301a2 0x1143e78825107a 0xa641f680050f8a 0x124c1398d1e808b)))) (q (q (q (w 0x1bbc3098853101a 0x1045c584cb0dee 0xaac1a0408d884e 0x35614d832881a3) (w 0x32408082a30119 0x83403683e90596 0x10421c84cb15e2 0x7c38180d5021a)) (q (w 0xc72046c00709b2 0x21c02d8361192e 0x32416581ed07d2 0x83408681030212) (w 0x17fc05e408780da 0x2407a806f00b6 0x2bc40d484cb0196 0x43404389311336))) (q (q (w 0x23412a8151123a 0x99400f870301aa 0x1364022839f0f86 0x1c00287c507da) (w 0x1a841ab862280df 0x1bbc3788853100a 0x84c15580f31716 0x112c14c87c7084e)) (q (w 0x72a046c0050f8a 0x324165831d0062 0x43466880f5048e 0x184107829b032e) (w 0x21c5784031800e 0x9541e381510972 0x1c0c04680310556 0x1f1426c806f003e)))))) (q (q (q (q (q (w 0x1141f687c7000a 0x53c3e7401f800e 0x2c00a83ed003e 0x15457f831c803f) (w 0x1f140e18227004e 0x9e1238165000a 0x25740aa86290c1d 0xa6410380050f8a)) (q (w 0x29643e640318f9a 0x2ca022c0050f8a 0x5340d482b300da 0x156003810d11da) (w 0x65c0868005004d 0x1f340388055041e 0x1f0c132810d0876 0x18b4707870307ce))) (q (q (w 0x1143e7895d113a 0xc43e682810532 0x2c00a801f07da 0x7e05287a2802b) (w 0x1f34061804b0f9d 0xfb438f840704fe 0x2c1f6801f053a 0x24945d44015802a)) (q (w 0x144440f401f890e 0xc602d831c804f 0x2e00580150f95 0xd4200ac20d1999) (w 0x132c183404589b2 0x12e0038825122e 0x2cb202ac98f0f61 0x125c18e40619512)))) (q (q (q (w 0x1392037c393187e 0x192a043c3771082 0x238c1b7408d85b2 0x138c43f40a5932e) (w 0x1a7435e8b8918ee 0x143c2a5854d0986 0x24444a986830d12 0x1f9c1c189670f3a)) (q (w 0xb6402388b88167 0x30e46a8bb8817b 0x32631a85d713f9 0x259c049868f0552) (w 0x32e3f3800b04fe 0x9a406080470525 0x259c34785d70c6a 0x91413e848a808f))) (q (q (w 0x18d4385807b1c1e 0x2744b3868f0c3e 0x18a03dc7e7008e 0x1ec20e891d0162) (w 0x187c04e89c10fea 0x1eb44b3868f0c6a 0x1f9c3e580470142 0x102c60d40638016)) (q (w 0xa0443084811316 0x11c04e80630fe6 0x2c4b3868f0c6a 0x32c39487cb0fce) (w 0x96462640638f96 0x37416280c103a2 0x9fc04c82bf038e 0x266028893e80f7))))) (q (q (q (q (w 0x26402880c512cd 0x2c3e58063040e 0xb643a4808c80c7 0x26600381a8811b) (w 0x8da058c0071261 0x1c11e40cb800e 0x3ce003832281bb 0xb0207ac007053d)) (q (w 0x1c1744101800e 0x42600382b28207 0x52a040c0070101 0x9c1d24007800e) (w 0x173c2e68853104e 0x265408f80c6804f 0x47a063c393179a 0x392208ecdcd023a))) (q (q (w 0x3bc04c412986ee 0x72a077c0150162 0x3bc058820f0272 0x292058c05b002a) (w 0x10a470340a589ae 0xb5c16886890856 0x1fec52340ef8236 0x209c18183a51c56)) (q (w 0x1a0c31a85d710a6 0x111c168868f0d0a 0x1e9a08dc383114e 0x18c1e88005019a) (w 0x46e050811a819b 0x2402066c00b019a 0x2ea096c61307ba 0x55c096866b075a)))) (q (q (q (w 0x1f1c15582550576 0x1f141e887a30142 0x3fc6c240bb800a 0xf745ea82130576) (w 0x199c30f8613104e 0xdfc1bc866b0cc2 0x2ec16c808d0752 0x1f1426c80a10f8e)) (q (w 0x3341e887a3000a 0x762046c0630016 0x1a7416883a506e6 0x1a0c45385d710a6) (w 0x2841c1868f0d0a 0x1f3c3f787b112ce 0x14005808d0fca 0x1f32046c06307a2))) (q (q (w 0x3bc45340bb935a 0x11a066c383088e 0x4cc0a440ef8f52 0x16d425685190bca) (w 0x214c1d786bd074a 0x1a3c34286890c26 0x229c4b382d705b2 0x4b607780ff8706)) (q (w 0x18c1e881338016 0x135c1398a7c8293 0x10dc15188fd057e 0xce431a86bd1aba) (w 0x259c048868f0d12 0x2461c185850b42 0x143c5c481b10589 0x301c3ce89110346))))))))) (q (q (q (q (q (q (q (q (w 0x205434e817d0502 0x1a3c34286830c6a 0x1ea400287a712ce 0x1ebc0a5c3830142) (w 0x2ecc0508091029b 0x18c1e8800b0292 0x13341ca4149811a 0x295c21d81090102)) (q (w 0x9cc406414f8b42 0x1a5c55784b91636 0xea433586670c26 0x1f140a787c305ae) (w 0xf443d18299000a 0x2c0a487a30176 0x526046806307a2 0x259c1a582070189))) (q (q (w 0x772062c0510f4e 0x9cc1c68119060e 0x173442983af074a 0x1442a980c10b9e) (w 0x1334084414f8142 0x314050893e82b7 0x198a062c00500a2 0x1a3c26b86351126)) (q (w 0x3120b2c447171a 0x53c05d416f87a2 0x5240b787a30f8a 0x1400583d1011a) (w 0x25543e8408d80c6 0x2ee00287e50fc6 0x1c8c1c9841d01f1 0x177c2eb863500f6)))) (q (q (q (w 0x1f744b3868f0c26 0x99429f407b800a 0x1ec2d180bb01f3 0x143f2811b0f4e) (w 0x47c5d3855e80f7 0x23dc5cd8bcd05e2 0x2ee1c989670d0e 0x11208dc1130f61)) (q (w 0x12a425787ef0556 0x2c05d811a8293 0x23403d83830292 0x3fa05dc00b00c6) (w 0x2ee00580bb0142 0x3fe1c181490225 0x3fc3fb88610fb5 0x1ec05d85a301f2))) (q (q (w 0x1ee04680630016 0x2ee2a983930239 0x4cc5d980a10121 0x2c2d080f90176) (w 0x24603d808d00c6 0x3fe2af82f1101d 0x2541de82cf1b7e 0x205447b8a8d008e)) (q (w 0xe4c4b386850d0e 0x1ebc0a580ee8227 0x284415804681df 0x2c07c811301de) (w 0x18c046807b03ae 0xb3c07f40ef8122 0x11c04a83bd160a 0x1a1c40a88f7151a))))) (q (q (q (q (w 0x75c1c989670d0a 0x4b4050814c808f 0x18c00580ef008e 0x11e048807b011a) (w 0x1b7c4a884cf057d 0x111c34786850c6a 0x3ca03dc2810902 0x16840884091868e)) (q (w 0x3be1c988fa8143 0x312079c1d70141 0x2c023838301de 0x126a023c08d00c6) (w 0x1f0c3e287cf0556 0x2ea062c005018e 0x3140eb85a10142 0x19845a283a88177))) (q (q (w 0x84c14c80d10c12 0x11443e287cf0f46 0x143e240c5800a 0x1e8c14c89a481df) (w 0x1f3c06886610f86 0x2c05d80c501de 0x316031808d008e 0x2045a583650111)) (q (w 0x295c3bd81090e06 0x1f0c16b801f0876 0x5fc2d080050f46 0x16844218c1301f2) (w 0x23403180bb018a 0x38bc603401f808e 0x1a7c3748b5f1712 0x1b7c309850f0c2e)))) (q (q (q (w 0xa04109895d0186 0x2ee2d180f88113 0x26ec26c825f16e9 0x2a4401640c38976) (w 0x10643f287db0112 0x1f3405d8393000a 0x2264258062805b 0x11c00f848f0059)) (q (w 0xb6031800b011a 0xb405dc9ad0f45 0x11c005801f0f9a 0x1f1425087ce803f) (w 0x7c0318047000a 0x2840a787a2805b 0x1f140eb884302ce 0x22401640a1800a))) (q (q (w 0x2c05087cd0176 0x7c023808d00c6 0x1274161400b805a 0x60c01c8186803f) (w 0xcec19b8be4805b 0x2da01ccafd0666 0x17141624047889a 0x22600587bc80c7)) (q (w 0xd9c01b82e70715 0x83c211805d0272 0x22400580ce806f 0x1c5c00087be80bb) (w 0x1c72000c05d0016 0x1d5c03d405d8016 0x402e407b8706 0x17600587b28003)))))) (q (q (q (q (q (w 0x33c3df40018002 0x2860058089011b 0x22400287b714b2 0x364c00e40b78016) (w 0x136c24684b301ce 0x1b0c1f8884705e6 0x1ee406d807b0ca2 0x76140879d0706)) (q (w 0x205435e81a305ed 0x82c707862d0c62 0x1edc05b801c80f7 0x35c050839f000a) (w 0x6044800b0002 0x422280db0d1d 0x143dc87b70706 0x17400580a10112))) (q (q (w 0x88c37481a28003 0xa04103834b00f2 0x1edc3dc80a100a2 0x40058089000a) (w 0x2c050802f00ba 0x2e21580868003 0xaac15287ef1201 0x245415f81ad03a2)) (q (w 0x1bf430986350d7e 0x429886d70bae 0x248452187ec803b 0x187c31a89490606) (w 0x14c436588270dae 0x33ac480402f8002 0x9f413a802f0fde 0x1b5c2eb86fd003a)))) (q (q (q (w 0xf3200ec0010a62 0x2d7c04e85b5196e 0x18d41098a8303e6 0x1b5c30985d70c3e) (w 0x429886d30d7a 0x24040da8a08805f 0x84c48a82290042 0x151c48f83d68043)) (q (w 0x3442d2871f0f9a 0x9cc4178a5917aa 0x3b459687b30042 0xbc3e787c709b2) (w 0x184c30f82130a56 0x1b2c413869d0dae 0x7429886d30d7a 0x10ac2c4401d8002))) (q (q (w 0x26e45b8402189be 0xb32017c3830a66 0x7429986d7040e 0x109c13d401d8002) (w 0x1b4c35e838316e2 0x1b544c881050aa6 0xbb429686d70c26 0x401287bf0002)) (q (w 0x1b4c35e8a83003a 0xbba02ec0010a5a 0x7402e80010ac2 0x32142d5896680bb) (w 0xcc03cc795059e 0x14ac00e802507aa 0x1b5442b899100a2 0x176000805d0a66))))) (q (q (q (q (w 0x128c13982b9145d 0x1efc0828553079a 0x1b5c3098635004a 0x26441c186d30d7a) (w 0x429686d510ae 0x1b4c35e8a83003a 0x2f8a043c0010a5a 0x31ac41a85170ac6)) (q (w 0xbcc26d8b89091a 0x2dc44b383f1108e 0x1a7436b86131502 0x1af454188570d96) (w 0x14b436a83830da6 0x742c280870002 0x264403c405d80ba 0x14b402886d510ae))) (q (q (w 0xf54019805d0002 0x4295801d004a 0x401287b280bb 0x1fba000c05d003a) (w 0x7625784ab17aa 0x1a0202ecc3f0639 0x20ec216837f0036 0x1b344298ca118aa)) (q (w 0x110200dc6d51322 0x1e6281850506f2 0x21e3f280250f6d 0x2263fb80250f7d) (w 0x2763d980250f9d 0x2863dc80250fdd 0x292c5838dd90c41 0x943da40b79baa)))) (q (q (q (w 0x2fb418e40bb8fb6 0xe4c6df8085011e 0x1cb4012871c818b 0x36e01987b081a3) (w 0x3a073c3fd1c51 0x36fa076c40307ea 0x8ac5e440ef860a 0x1fa40ca40f98002)) (q (w 0xaac6738c7b04ae 0x8140fe80ff8002 0x1b2c0dd8827040e 0x22429a838316e2) (w 0x1b2a082c7cd0fd6 0x2eda088c2ab0682 0x44e0b980570aea 0xb0c0de875101fd))) (q (q (w 0x187c31a82ab04ae 0x209c181869d0dae 0x1c7a08dc5350d96 0x47600085a50522) (w 0x209c181812f0236 0x9429585350d96 0x44e00081128237 0x7f4171863b13bd)) (q (w 0x37546f38c5106b6 0xf6c14880d1025b 0x32b41c18b710b4a 0x1b5c31a852b073e) (w 0x1af436a88571322 0x405085350da6 0x94228811b0f9e 0x74c124411b820a))))))) (q (q (q (q (q (q (w 0x4ce00080ab0456 0xf6c099812d0e39 0xe0c65683d5088a 0x1b5c31a852b073e) (w 0x1af436a88571322 0x11443d9852d0da6 0x1ee40828001027e 0x314185411b8236)) (q (w 0x15c48e841d0156 0x23c02e40c58002 0x43a02ec39305d6 0x23c1e440838106) (w 0xd1a047c393076a 0x2d418e811f0766 0xba087c001015a 0x1c7a017c11b0726))) (q (q (w 0x14ac0978a39056e 0x1b2c413801d0002 0x46c08280250a6a 0x76017809d005e) (w 0x1f02017cb650235 0x41408d802f1462 0x7600e87b3003a 0xbe0008011043d)) (q (w 0xf440178a710f99 0xba082c01d0fe6 0xffc47f411b87a2 0x9cc0758093012e) (w 0x47e05a849881d7 0x21ec1f684b9096d 0x41c181f104de 0x3942c38334825b)))) (q (q (q (w 0x4b404a808f021e 0x8ec21480eb0706 0x8c43f387e109b2 0xa4439483830556) (w 0x4fc08d85850b4a 0x3ae000801d020a 0x11c20a811300b9 0xe4c075844d0776)) (q (w 0x3ae0008105027e 0x316000813f0189 0x4b6511815b10c9 0x9040f2849507bd) (w 0x361c2cf84650f36 0x2640848ab9010a 0x4fc1c984cd0aee 0x21600085530236))) (q (q (w 0x21423883b116d1 0x36a418380c7025a 0x15c0f885250432 0x216000811b027e) (w 0x37c27b81e50105 0x38c0b4803b1652 0xf7c26581c90212 0x43c5f683351722)) (q (w 0x1e6c21d80c7011e 0x15c0628085016a 0x1fd42a9813f0726 0x7408d810501d6) (w 0xec04140858002 0xe2c1ef8d310602 0x13c55c831f00d2 0x4242cf8c2f0236))))) (q (q (q (q (w 0x14c385403b8876 0x80469b879b0302 0xec04a80ad016a 0x167c6d5828903ca) (w 0x37421d81091b0e 0x214139822b045e 0x3ac3fa8553027e 0x4082811b003a)) (q (w 0x264208879a8077 0x125c16a891b0226 0xec22683bb008e 0xe4c00e80eb0fea) (w 0x408d813f020a 0xee00e811b0f96 0xffc06c863503ed 0x10ac2148b8d0d86))) (q (q (w 0xd2c19884d9078a 0x18c2027c383040e 0xaac4908b25014a 0x13c3f0844d00a7) (w 0x16142d282910e52 0xe0c10380510fce 0x28e415b404f8002 0x13f44c340698002)) (q (w 0xe0c0288155164e 0x2161c987e10107 0x411082fd15d1 0xd6c0a98454811f) (w 0xdd442782770506 0x2c9c1038d7b00ca 0x372032c38300a2 0x19404a808f024e)))) (q (q (q (w 0x21451c8b27084e 0x13c3fa80690e52 0x1443f381050706 0x1f2c000803b003a) (w 0x81c4ac404f803a 0x1f3c3e2806980a2 0x141e880f3084a 0xee01d8105009e)) (q (w 0xec046801d0f7a 0xee26c83e4803b 0x11ba027c0010879 0x15841dd80471842) (w 0x216000813f003a 0x2632052c39d01cd 0x31632b896d0a96 0x21420a805700b9))) (q (q (w 0x117c3ef8b0c818f 0xaac52f40d98002 0x2a0c071c25701bf 0x7429886d30d7a) (w 0x15c020806e81d7 0x11c04284150692 0x37c3e2844d0776 0x400e813f01d6)) (q (w 0x1ee407187b28083 0x96a020c01d0082 0x2a041f683f1022e 0x2844c88cad16e2) (w 0x215c1c18b8501a2 0x11e00085310daa 0xf04423835301dd 0x2a041f683f107aa)))))) (q (q (q (q (q (w 0x2ac656804716e2 0x2741c18b8501a2 0x1b5442b80410142 0x106000801d0a62) (w 0x31a202bc001023d 0xab445f82bf1502 0x175c41386330d1e 0x152400585cd0baa)) (q (w 0x1bdc572844080df 0x2b1c62284c10852 0x1f9c3f080451196 0x2161c182310a92) (w 0x11341dd805d0829 0xa84394824b010a 0x1043e5801d0556 0x43418d405d8002))) (q (q (w 0x7c40a182730992 0xf7c178800d0a42 0x15842d3813f0876 0x2ac02e87f5003a) (w 0x10439480010082 0x11341dd80c6801b 0x2ca02ec001027e 0x34042c401050e)) (q (w 0x1f2c00e805d0fc2 0x3602087bd0082 0x9cc0558c7303f1 0x17e449086bf01a2) (w 0x14bc36b863502c6 0x28e4000801d040e 0x2a045834041801a 0x204403b885703fe)))) (q (q (q (w 0x30405f85ef0bee 0x1440aa895900de 0x14a02ec0010556 0x14e103838300a2) (w 0x1fd404781270195 0x20c3f0844d00a6 0x1445938a39084e 0xe0c00680ab0726)) (q (w 0x402087290f96 0x17e42f2813480a7 0x22ec34780230e5e 0x5541c18967109e) (w 0x1004006805108a2 0x1be0008053003a 0x25c413802101d1 0x259c4fc893f0d06))) (q (q (w 0x100400680510a92 0x1ef40378053003a 0xbc41ef40218082 0x100401087f513f2) (w 0x14c0068051003a 0x257a006c0410f7a 0xd7c20483db0362 0x218c6b588eb042e)) (q (w 0xa1c155886d07ca 0x1f2a010c54902aa 0xdc2006c041001a 0xe4c01e824b0122) (w 0x12ac1f2403d8002 0x1c8a020c54900ba 0x1524020803d11ce 0xf438f40418556))))) (q (q (q (q (w 0x1043e287c70042 0x46c002845100a2 0x7400683d100ae 0x1641c980828043) (w 0x28dc3e2403d8a56 0x141e88393007a 0x86006811b0042 0xf623682e517f9)) (q (w 0x29a017c02f0019 0xe0c1a5868b1922 0x81c00e839f0083 0x400680050f6e) (w 0xbe010802f0f66 0x15841cd82430079 0xb201ec001003a 0x14e4fd868b03ea))) (q (q (w 0xe0c01e80ab0e3a 0x4fc0088265064a 0x1ecc002801d0ac2 0x4010800d005e) (w 0xbc1038040805f 0xe7c01087b70f66 0x40068005003a 0x760a28946801b)) (q (w 0x284a010c15103b5 0x50200ec001003a 0x2fbc26580090872 0x3448e822b16d2) (w 0x339c38d402f8002 0x1ebc3d485a5005e 0x3401987b10756 0xf600687a11982)))) (q (q (q (w 0x2c242f484d902b1 0x6543aa8b2d04a6 0x40d783f907ee 0x42c67689048083) (w 0x1045a984470856 0x295415f81df106e 0x18d415583031242 0x214c36b85d70c3e)) (q (w 0x215c36588270d9a 0x152020c5310daa 0x169400683ed005e 0x1fbc0ef80d1195a) (w 0xf401980410f82 0x11742754055801a 0x12c425681b306b2 0x33ac10388bd194a))) (q (q (w 0x16d43598b87168e 0x1af402a8a9f191e 0x1b4c31a85d70bf2 0xf601e85310dae) (w 0x2cfa02ac0b10639 0xbc3f9405794aa 0x16142d283ed07f2 0xbe00687ad0f7a)) (q (w 0x42407a8d270011 0x10ec0008553123a 0x2da43fa84cd0996 0x8ac3de83ed005e) (w 0x242017c0010fe6 0x1b400a83e900b6 0xb0c12881f50132 0x376c2568ca5051a)))))))) (q (q (q (q (q (w 0x16d406a810d0c4a 0x213c3858043136a 0xe0c1eb87e700e6 0x1ef412580d70fe6) (w 0x18d400687ad1c3a 0x259c34486bd0d1e 0x34e4536405b8002 0x21243f987bd0b4a)) (q (w 0x2540f885210a4e 0xf5c115802f00b6 0x4fc00687bd0fe6 0x3792017c001007a) (w 0x259c34785b50c6a 0xbc39483fb017a 0xf43f3800d0f5a 0x7ac09189d8805f))) (q (q (w 0x8ac47d852703d2 0x1ef43f9838307ae 0xbc51c8051001a 0x19202dc001007a) (w 0x1eb402d872919fe 0xf401787e7001a 0xf43d687e7068a 0x5740fc402f801a)) (q (w 0x215c4348056807b 0x15e31786330ba2 0xf6000800d0079 0x16e155815503b5) (w 0x168402583ed02c9 0x44132803c8097 0x61a01ec001027e 0xf4c106824b0596)))) (q (q (q (w 0x99401e85450196 0x4006813f0022 0x215c70d804880bb 0x18bc31988270ba2) (w 0xaac4908a4d0c56 0x840c14049840e 0x2f6415f81f50c56 0x1ea010c2ab133a)) (q (w 0x18cc2e1838907fa 0x9cc02e86ff1c1e 0x22bc3d787a9007a 0x3413280110f62) (w 0x14c38d40658002 0x1ec445787af00ca 0x3400283830042 0x9cc1328011027e))) (q (q (w 0x86000802f007a 0x209c1818e1b00ad 0x9cc15582bf0c56 0x12e4121846c80a7) (w 0x82c69b8063012a 0x9cc1c1805d0e1a 0x4409f803d0456 0x20ac1a2800104ca)) (q (w 0x442a0822b0b46 0x84017803d04ca 0x73406440658002 0x1cb417c80dd0d1e) (w 0x1be00087ef0b46 0x27ec01681f5034d 0x19403788af052e 0x1504139802100a6))))) (q (q (q (w 0x4fc0088265007a 0x4006802f000a 0x1ebc34580a68043 0xe0c1a5803f1922) (w 0x1a40aa82070f62 0x1a3c0af402d8002 0x31f40288a350ca2 0x10ec040403f840e)) (q (w 0x8401f802c80cb 0x1f92010c00d005e 0x99401e88af00a6 0x11641a287e30022) (w 0x1400687a70a56 0x12c3f2402d8002 0x23401682070092 0x1e9c1c183450fc6))) (w 0x14006802108b2 0x10c02f0a56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(2,2040039),(3,1130504673217904692),(4,14631420108),(5,572024229798355023),(6,1876181),(7,945824578020966747269715558462),(8,136901613223976),(9,4686036001307274756156),(10,6457081081462711713832),(12,37782842987078687123546132),(13,113945169640820222875697173),(14,7708157518740495704781304267243605),(15,7969961783588312039472),(16,1876065),(18,17114521721),(19,84931724764843766608019476),(20,572024230133760047),(24,707145415577936006),(25,17114497145),(26,139649050722388),(27,527414748680895045874461220904),(28,20605265262196415035182253993341075484),(29,69827176489001),(30,136904567128104),(32,572023679639789608),(34,4686022493257306079294),(35,7933059287693359259745),(39,117108525662355),(42,5131845817992243252671904746618920),(43,11843381710754834718798),(44,968391026329714784),(45,227057674805289),(46,1121522211833913384),(47,7221379702755242727682439632977949),(48,154489907429435),(49,59378997100592),(50,9408979025201223860380),(56,9408839364680615075981),(57,53332488126481),(60,111225234174689140087029818),(62,1026907036435193956),(63,1148544910317723688),(64,77078356174452274356715676),(66,9150148076490969587741),(67,126452293902438),(68,138546921832569),(69,15385413288531457646644),(70,16711860348),(73,53332488470588),(76,12483674284),(78,8456708192),(80,8456708203),(81,107603732989098573951705156),(82,37782843009601084515131438),(83,378330957880664068),(84,86321663205428),(85,117108525670452),(86,117107988783156),(87,86321663090740),(90,117107988668468),(91,14943448036599673921565),(92,995412076687171719),(93,125352782274660),(95,10920922880188845703189),(97,572025879065829468),(98,980563363679048010365646880814),(101,103915527053364),(102,38387970060744047765135380),(103,16980582614),(104,85770363674652),(105,122060219768903),(108,10330721670164212056081),(109,116556689252436),(110,139100905914420),(112,76473782444560131158286493),(113,4686036011203215237160),(114,15827878430676097409044),(115,15053106172381042024526),(118,945824578020966747269916958782),(120,1040449721154461736),(122,1148513574035103796),(124,1139548160517644445),(125,4219177004745136744132275436822568),(126,8228238752157111845004),(127,7748194942846081586091906398781480),(128,9408979025202163466292),(129,9445872513898734010420),(131,1711554783766814797),(133,841883855432555732500457570324),(136,1697975821203923047),(138,1878069770868924493),(140,1148557009912176828),(142,9372085536503913775132),(144,563006585048891477),(146,527425932572828993108897931316),(147,140203236450479),(148,1477237309136560196),(149,1148531717184946321),(151,69827109404701),(152,10773132750418941878276),(155,95118829191208),(157,126038966321514534566322261),(158,90718635196456),(159,125905154768936),(160,1117014767808708818),(163,139103053660317),(164,139645158219856),(176,202332151865385),(181,122114642340295120261734449),(184,631407152147095787193919504424),(187,136903762026592),(188,1135032464785506401),(199,69825901346857),(200,12101519022650376617992),(201,9298280527668624474236),(202,307041168527758110209454997532),(206,1531279404348096532),(207,572025878931538005),(208,42540468506039466038446194590860714064),(210,9150242665829321605160),(220,37480722248663321169739820),(221,1697926884883038256),(222,175929981124653),(224,69825901404201),(231,572013784035090494),(234,7933059331675972051077),(241,106398016389494582217973789),(243,9371945893576297414798),(244,846777896962129972),(245,846777896961998900),(247,161085567524908),(248,846774597487591476),(252,846777896022474804),(253,175926021578769),(257,175930249420817),(268,12550823988),(269,1130506872912248884),(270,101716839407668),(277,139100905775156),(280,572010484359356478),(281,9445872513898733871156),(282,136904097587413),(284,1589840495839584348),(287,572025878931578965),(289,1022418281489924148),(293,118208037281844),(295,1032498819066385770107799896116),(302,465517746864254034512383639592),(304,564567156693471044645457993780),(306,136904835899432),(307,1026939476591665204),(309,614084758338686718543202623582),(312,125358017388679),(325,671110017394835484),(327,4665486585927413492045602483912756),(328,1153060607123234868),(343,8412670129459149176929),(347,1139527816062410804),(350,1657500592115269677),(355,1139511871331786804),(357,80274080735272),(361,16711860326),(367,12544168821175965876229),(368,38387305937424997776269381),(378,9335174022962869411892),(381,228705666981956),(383,959370087072161844),(385,25636626539),(387,140202699579596),(388,86321663098932),(389,9335020892328060756020),(392,1441305820507488285),(396,1837526928123871308),(398,9798992004),(400,3984951637365066612804),(405,572025879065829446),(412,1139532215585316948),(414,563005485268566045),(416,15237983500609625317438),(418,68726591070293),(419,118761685901447),(423,572024229798387759),(435,7637744768020833730696),(438,116556286443604),(440,121510330744989),(455,1441305819500388381),(462,1842040974185308206),(469,954832948380508244),(477,128108608659496),(481,67299307009266404275240643420846669868),(483,38387379746922589688864830),(496,37480722248671019294900268),(497,572017632728301606),(500,7600851279873414643848),(501,7895855050620419219524),(514,459413896471044117),(518,307041169819187842248950251548),(523,574473697957081919180745261096),(525,64382863906313925882445969),(528,60479649595409),(535,1576329145188327502),(544,3911115110478942519345),(551,15436906723),(561,311998673296368287167057346636),(574,106390158076516981515984917),(578,99140034735174203812339791),(580,162730942472230),(589,616559429491437855116836511806),(610,1603350193599430733),(611,227057674862651),(622,196819494387759),(640,4685959440113609506864),(726,3219460),(741,1612464595372122159),(747,3547417),(764,3547433),(769,1819512527466643500),(770,1842030525603495980),(773,1144002826575265808),(774,1860056472005361705),(783,3547447),(784,1824016129241759820),(787,999903581619495047),(794,3547457),(800,3285319),(807,197367706468360),(810,3318111),(824,126034981261807824027689037),(841,9482765988851342614706),(843,3481957),(846,3383655),(852,1878056575655616589),(862,3481969),(863,8120664112),(880,8120680508),(881,7139720173415401212078179773694028),(886,202318528946193),(905,68726255525917),(908,1144039658134085701),(923,8120680465),(935,8560320698774942154901),(938,210015244501051),(943,195719848419405),(1020,2892057),(1023,68726255427613),(1024,15906668685),(1025,1720444882952806462),(1026,3416421),(1032,3383607),(1034,3416445),(1037,34088887156744),(1039,1720444884832018494),(1040,1531277205324841037),(1043,3383679),(1053,3911142141423495266380),(1055,3137889),(1059,4649056940368151035980),(1061,140204444410069),(1063,436899746758688776),(1065,3416405),(1067,3514721),(1075,210015244730462),(1076,193520556744781),(1087,32039854985043497118449708),(1090,1878056575655247892),(1091,2941257),(1110,3514709),(1111,1148557009912398008),(1117,436899746759081992),(1118,8120680496),(1120,9335052421375286984858),(1147,3449161),(1166,139102919516317),(1168,21475876912),(1199,563017030878871612),(1203,23623114844),(1206,1783483730447679532),(1214,27181383709),(1216,1711436586065633340),(1224,3514697),(1225,127008023134415),(1235,1531279404817883218),(1242,3252228),(1245,1711437685778587740),(1250,1603350193733673028),(1273,563006585048694801),(1278,1441305819500363805),(1280,1531292599561445461),(1282,436895897662758932),(1286,1148555358832672879),(1294,1135032458745126981),(1296,1153058408234655928),(1300,1139540462862303411),(1302,1612349146651205673),(1305,1445702215133593620),(1313,1720545490481061935),(1318,572010485097603134),(1319,544961945942654984),(1320,1531277205727518788),(1326,6493974569610130817159),(1329,563005483322056712),(1335,125350835552297),(1339,1477236208819634217),(1344,193522435891277),(1363,1612345298024915023),(1367,1603340847884836949),(1368,927853683961716870),(1370,4649056940368352362572),(1390,544996034964144169),(1395,69827176546364),(1399,9335169515514481582200),(1403,13135667103081949831245),(1413,4685909895568832315421),(1414,18790645777),(1417,1004420928631717972),(1425,1585447395251576900),(1430,210015244632123),(1438,9408960992658691424352),(1439,10330654112321578319948),(1451,130307430326404),(1452,12102532341912451006532),(1453,13209454080476299665487),(1454,9445877016948135886974),(1455,170431214927919),(1456,13209345994085242626116),(1464,8120967262),(1469,1477236208819552264),(1471,202317388062737),(1472,59380138213393),(1476,196819494387791),(1477,1720444883556876350),(1478,495449291499372592),(1479,3726679202636424151060),(1493,27449819221),(1495,572025880273862718),(1496,1531276106215890964),(1504,1531277205324726301),(1511,4685909890619889123357),(1514,210015244730478),(1516,60479649595440),(1519,130307430326444),(1522,4058770140507771895876),(1526,999917328870793351),(1529,138003609223383),(1538,202317522141225),(1542,4685968444013859700798),(1545,1148557009912266936),(1561,68726255525973),(1563,1144052860529213624),(1567,1040453574143393927),(1574,477413449425846281),(1576,202316515500080),(1598,6912720937),(1605,208915598770235),(1611,891803995416363143),(1617,21475876881),(1622,8120967260),(1642,12544204851622588293140),(1653,991279),(1654,27448221717),(1663,1116978477548609557),(1664,85768350113813),(1667,68726255427601),(1670,136349106503689),(1673,3023169),(1674,9408979025202096079020),(1688,9408965503957450866848),(1691,4026695697),(1697,21475344401),(1710,1153061709319626942),(1730,314473948358500805854194155564),(1731,140204511453359),(1747,7637807827212716613768),(1754,1819512527667970077),(1770,193520556679197),(1773,222122824515644),(1778,222122824515613),(1779,11806393638217872670749),(1802,116557896908809),(1834,235860210229328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2750367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7aa016c00103d1 0x40f8402f8002 0x12600081f8807f 0x2b2025c0010155) (w 0x405a40538002 0x1be000813080d3 0x86203bc0010439 0x4115407b8002)) (q (w 0x23e00082328107 0x372048c0010195 0x412140978002 0x2b6000824a8157) (w 0x982058c001049d 0x413340b38002 0x2f60008194816b 0x29ba053c001014d))) (q (q (w 0x414740c78002 0x32e00082908193 0x40206ac00101e9 0x416340dd8002) (w 0x3a6000810281bf 0x492075c00105e9 0x417f40ef8002 0x3d6000830a81e7)) (q (w 0xada080c0010515 0x405441038002 0x41600083088153 0x2ba045c0010115) (w 0x400840af8002 0x426000813e8023 0x86a003c001000d 0x409e410f8002)))) (q (q (q (w 0x45e00081368227 0x5c202fc00100bd 0x405f411b8002 0x2fe66a83a48003) (w 0x47e2a783db0b19 0x209c25580ed0039 0x1b2c5d78853102a 0x341d585310d9a)) (q (w 0xf8200ec2ab0042 0x14142a782bd18a2 0xec31586b7180a 0xaac02d84d9031e) (w 0x1d3c02a405b840e 0x11341dd80f10596 0x1c7c3e280ad021a 0x1cdc09781110e06))) (q (q (w 0x34295853107ae 0xaac08480210f8e 0xb3c2888a3280ab 0x34042398ae7057e) (w 0x9cc041857909b2 0x99400885410f8a 0x1543e58005007a 0x8400687a30556)) (q (w 0x22f43e540558212 0x81c02d87c5000a 0x1f3402a84510556 0x2fc41d40558042) (w 0x11ec5d8835b0a2a 0x1a7426c860d15ba 0x1f12000c1550002 0x42400e81110776))))) (q (q (q (q (w 0xf5c02a80210a62 0x30da00ec00d0a56 0x743e582650022 0x15401085610b0a) (w 0x293c091813a803b 0x209c1558207001e 0x17e400087c5089a 0x14422886cb0dae)) (q (w 0x214c40a81070f8e 0x1e8c00e85310d9a 0x602a8021001a 0x1f2c002803b0f89) (w 0x1542a4801d0002 0x601087b30042 0x1a042d68ced05bd 0xd6c41d842d0cee))) (q (q (w 0x143c288854f08f2 0x1b34429858b1716 0x14d436588270d3a 0x34c1d3401d89b2) (w 0xee16c809f061a 0x1eb202ac2d30f79 0x2743e5405b81b6 0x2fe18880d0813f)) (q (w 0x34e0008021013d 0x25425c80ab08d9 0x82c1c38d3700c6 0x62055c0210e06) (w 0x17438f8d01080e 0x42401e82730156 0x1f3c45787cd0f8e 0x34c00882650002)))) (q (q (q (w 0x6600680210f46 0x26d415482a50189 0x41c01d816118fa 0x214c3e380dd0f9a) (w 0x1b0c4c885f1102a 0x43e7843b0bf2 0x1f140aa84890bee 0x14410380d3000a)) (q (w 0x64010800d0f46 0x401087b28003 0x1a0c08584468003 0x180a006c5cd0cc2) (w 0x11f200cca810786 0x8642b80e51baa 0x4041841d0165 0x14c034831c8077))) (q (q (w 0x14e07180fe807b 0x209c10281fd0606 0xe0c5b886cb0376 0x17600080c70a5a) (w 0x7c31585cd071d 0x2da00fc2ab0682 0x2ae6f289fd0ff2 0x2aa010c0210c65)) (q (w 0x86010892103fa 0xa1407382390031 0x257c014839d04f2 0x32c3f985490976) (w 0xe0c11880210e52 0x1743f387d70556 0x6600085850b4a 0x31c0de8ceb00a5)))))) (q (q (q (q (q (w 0x1b5c3658635104e 0x1ea43d6852f0556 0x2ca00cc0010032 0x26ec4c083ed04e6) (w 0x1c7c3e6810d0a92 0x1cdc381812f023a 0xe4c29886cd102a 0x1f2c3d987c70556)) (q (w 0x161400c87c30f46 0x45400740198002 0x2d62007c8531402 0x103433d86a90c82) (w 0x219c5ea835f085a 0xaac1f6811f0146 0x19c2014c2d7100a 0x31c020405387ee))) (q (q (w 0x200a02ec0010083 0xa44d383a90036 0x3c38f87cd0106 0xaac00e812f05ae) (w 0x2644181805d0f86 0x1b2c36a8853104e 0x400c85310d9a 0x111441f8754801f)) (q (w 0x765f9808e8037 0x2bbc1a3803106cd 0x43400d8427003a 0x7f438580bd034a) (w 0xafc6a181f5040a 0x8c402b80ad0586 0x8fc1c185a50fe6 0x1f9c1cf80d707ae)))) (q (q (q (w 0x1f2c2c282ab0fae 0xb845e7401b8002 0x78a00ec2ab1616 0x18b4319885310ae) (w 0x21fc16e8a048053 0xa0c01482c31486 0x2044413801d04ee 0xfec585842b001a)) (q (w 0x293400d872919fe 0x1f5c3e582ab018e 0x400c800f0fce 0x6402087b2801b) (w 0x36000800d0f7a 0xc74007c1130091 0xc74034800e8033 0x660828018801f))) (q (q (w 0x672007c0f3001d 0x1d7c410401b880a 0xbec26c801a803b 0x20145f28321115a) (w 0x160405184b90d32 0xb5c288850f0a8e 0x11040308baa8037 0x73c25e8bd90632)) (q (w 0xaac1e384d9149a 0x1ebc3f587d90fc6 0x1f4c15740298002 0x2c05240318002) (w 0x1ea40618013069e 0xaac2a4852b06da 0x140148031047e 0x112005c0111442))))) (q (q (q (q (w 0x12ec2a482ab0706 0x1ed4046852b00aa 0x16142d1800b0002 0x1104280400b801a) (w 0xbcc15383f50806 0x1e8c1e3819f05ae 0x168c25d832b1442 0x1ecc3e387c50f9a)) (q (w 0x142c2800b0f86 0x2e000800d0022 0x43e980210e41 0xaac1e8849a8027) (w 0x1f7401087228053 0x4408180050052 0x40c009800d019e 0x4e00680110016))) (q (q (w 0x1f4165810d14b9 0x10845ec870503ea 0x37c04180190556 0x4400287d109b2) (w 0xb445e040298002 0x1af459685030372 0x1a0c3448853104e 0x111c0fe82050d0a)) (q (w 0xa439083fb171a 0x1e943e884d90706 0xa60008561000a 0x10609188850ddd) (w 0x43c016881f012a 0x1162c08a290a8e 0xe626c844b0071 0xe41e384b90089)))) (q (q (q (w 0x1a0a01cc56107da 0x24c4b380bd098e 0x303410284290072 0xe0c0e78bd90292) (w 0xaac26c83e302ae 0xa404180d70ac2 0x4400585850026 0x79c64b4039801a)) (q (w 0xfa41b083631b4e 0xb2c086806b0192 0x328c490870703ea 0xaac1c1823100ae) (w 0x1401c87dd0f4e 0x20c06f80190b0a 0x3400580cf0022 0x10401640398026))) (q (q (w 0xfb400d8a290b16 0x293418c8ced019a 0x13641c18561039e 0x86010871a8037) (w 0x18846ed82730035 0xaac0e78a4d00ae 0xb5c5f284bd0972 0x8422584d90706)) (q (w 0x161401483830292 0x26c5c7401b8022 0x6c39187a707f6 0x4c01480050706) (w 0x4e01c800d0016 0x1bbc5968d8517a9 0xfb40a380b106a6 0x12f425f8157008a))))))) (q (q (q (q (q (q (w 0xaac1e383e30972 0x3ac04187a305ae 0x1f1426c87c30f8e 0x6e0008011000a) (w 0x1f143e383d1003d 0x7e00d871f000a 0x2b9c40d85511899 0x18b44fe40218556)) (q (w 0x1141f680b1004e 0x12fc0ab802104e6 0xaac1e383e30972 0x1e8c68082d709b2) (w 0x1f1400d871f003e 0x33c00987c30f8e 0x3400880050016 0x4063800b8002))) (q (q (w 0x1f0c0e0800a8027 0x3400280130f8a 0x45c024400b8002 0x175c429805e801b) (w 0x4e16b86d70d9a 0x2c00080bb0fad 0xec06c860a8037 0x7e005839f01ae)) (q (w 0x36d435f816b0dc1 0x172c00f80d112fa 0x1b5c2eb86350896 0x1b2c34e86cd100a) (w 0x941c980a10a5e 0x86005809d0016 0x2bdc5b88ab51959 0x201422587b316b6)))) (q (q (q (w 0x215c365869d0d9a 0x84050852f0daa 0x6c00580890016 0x14c5288b3e8043) (w 0x2d8404e802790a6 0x16c01987ef0e32 0x175c34e89910042 0x1b5c36686cb0daa)) (q (w 0x2c00d844b0a5e 0x6fc20b40218002 0x2f7c001802b032e 0x3d407c807716ae) (w 0x1112014c0010206 0x175c3478967085e 0xe0c26e8b8913fa 0xe60058de50caa))) (q (q (w 0x187c2eb8b5f13f9 0x211a01cc0390d4e 0x259c2228dd507e6 0x18cc34e88571712) (w 0xa439480390c56 0x127c04f82110706 0x11d422783930a52 0x154c3f3801b0896)) (q (w 0x843fa87bd0fe6 0x1b8a014c0010016 0x2c1c1896710d2 0x7452883188077) (w 0x175c42988051756 0xb5c01d868f0d0a 0x2e244438128803b 0xb5c01dc44b003a))))) (q (q (q (q (w 0x6c014805b013e 0x8600580210fce 0x32b2014c00b008d 0x112c5ad84c508c6) (w 0x1b3440280a10042 0x1b5442b86cb0d3a 0x274005801b0a5e 0xa9415f40418016)) (q (w 0xaa40fd404584f2 0xbcc3278aa6808f 0x1f9c1f680e704d6 0x22ec01189b480a7) (w 0x18144b6805300e6 0x1d41c28203008e 0x8e02680450fce 0x75401b84f301a9))) (q (q (w 0x46c313859d063a 0x10ec02582cb021a 0x344c0114037815a 0x16c01b870b16fe) (w 0x112c25d83450b4e 0x1ef43f380210ac2 0x2c00d80410fea 0x6c04287288037)) (q (w 0x2c04f80410042 0x27c00f80be8037 0x175c3e0805b0726 0x1fbc29886d70c6a) (w 0x10145bd401f8016 0x1c3c0268b0d0322 0x344056831d01e2 0x6c3f287190026)))) (q (q (q (w 0x1b3440285d70f82 0x1f6c36b86d51322 0x502010c0010016 0x2420f806701fa) (w 0x2bc48e80831326 0x20c057803f0a4e 0x84089801301a2 0x6c3f2801f073e)) (q (w 0x14c436688050f82 0x4e000800b0fb6 0x2c3e08029013d 0x2745918026803f) (w 0x1fdc00f805b0e32 0x175c4c888570026 0x14c436b86cd0daa 0x400587db0fde))) (q (q (w 0x24408b825c8027 0x434165807f01aa 0xf5405a80d90e02 0xcc1cf80d10f66) (w 0x4012801b010e 0x18d42eb83110016 0x4c050852f0dae 0x264c55840138016)) (q (w 0x2d5c1a480f70006 0x3d407c80831002 0x6c3f08553083a 0x1fd43de804b0726) (w 0xe00580010026 0x2e0453182cf01dd 0x30fc01b870b1a1a 0x1fcc2d384bb0876)))))) (q (q (q (q (q (w 0x1f5c1c9809f0006 0x1ef400d87e10fea 0xe00580010026 0x24741a980e101a9) (w 0x154c041801d024e 0x1f5c3f38c330fe6 0xdb43de87e10fea 0x400d80130006)) (q (w 0xe005809f0016 0x1c2c03781ef1a85 0x201446080fb08c2 0x5c01580090716) (w 0xd4c17d81ab037e 0xb3c5ef8b570692 0xefc6f384b91002 0xfb41ff83f30b02))) (q (q (w 0x49c04b85530fae 0x10ec1c98c3f007a 0xc39487f3013e 0x6c3f087f50fce) (w 0x2c00080130f7a 0x1a3c2eb897c8013 0x1f9c6f2800912ce 0x4c04f80030e52)) (q (w 0x121442340098016 0x259c22283ed07e6 0x18cc47b88571baa 0x30fc01e80090c5e) (w 0xe4c04f83830876 0x1ca400d87e10fce 0x4c3fa87bd0006 0x281404f40098016)))) (q (q (q (w 0x241b68cff05ae 0xc394801b0fae 0x26000800b0026 0x1ca4143833d0fad) (w 0xc004809f0002 0x3452001c00b0026 0x260008011001a 0x154c15a8d870341)) (q (w 0xecc004400d8b42 0x36006809701d2 0x2641df8d8706e1 0xbc08b852700f6) (w 0x4e008810f0092 0xe411a8e550c65 0x1f6c22587ef0f82 0x1f94081872d0706))) (q (q (w 0xc00887cf000a 0xb200bc0010016 0xe4c51082110d26 0x443fb87c1002e) (w 0x2c0018005089e 0x168c5ae40178002 0x2c00185610022 0x2c3d88035002e)) (q (w 0x2340058192802f 0x1684006401b8006 0xe0c00d85531826 0x360018011002e) (w 0x5c00681771679 0x202006c0030022 0x46a00dc00b1626 0x213c6ae86ff0086))))) (q (q (q (q (w 0x2e419c809500e6 0x23c004801907da 0xf4c00d808301be 0x304c2d085530706) (w 0xc00880170f5e 0x2600687a3001a 0x3c20d82710025 0x4086804b0022)) (q (w 0xc4258016801b 0x3416783ea801f 0x143db87b50026 0x36000804b0006) (w 0x13c09582cb07d1 0x1c04036810d0096 0x18c15a81f50416 0x12ec00682730122))) (q (q (w 0xe0c2b087b502f2 0x400780170012 0x3442587b2801b 0x302006c003002e) (w 0x1b0c16d85d7014e 0x385437f86ed13e6 0x3e00087a50e26 0x46c00a80071a61)) (q (w 0x3c08682cb00e2 0x1c4c38d80ad1626 0x5c3d287a10012 0xc00287a70022) (w 0x1e0058001001a 0x434165811b0c4d 0x1e9c3d0800f1626 0x40438d80a9000a)))) (q (q (q (w 0x5c0048713000e 0x2c00687a50006 0x1e00687a30002 0xc1c016852717d9) (w 0x46400c8147022e 0x20c06f808f1a2a 0xc2d085530022 0x1c6401d40098002)) (q (w 0x143f787e50fb6 0x40058003000e 0x260048064801b 0x1f643f58a1d0075) (w 0x1400480010fc6 0x34003808d073e 0x30cc018400d8006 0x36003800d073e))) (q (q (w 0x2343e680090f9d 0x34003839f0006 0x2c3e740098016 0x4e00087c2801f) (w 0x1e408d85471419 0xe7464582cb0ace 0x1b9421d810d015a 0xfd420186970632)) (q (w 0x112c09089c509ba 0x1f143e387030e3e 0x1ae434f87ff1a0e 0x12ec16b808b05f6) (w 0x44002800f0026 0x1c0048003001a 0x31c001c00d0f66 0x263d180078002)))))))) (q (q (w 0x3600580070139 0xc00680c70f95 0x1643d9400d8002 0x34005852b000e) (w 0x13ec53b40098012 0x1a744c88aaf145a 0x17c42f785f7100a 0x81c028815502da)) (w 0x2400187c30f8a 0x3400280070002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750367 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u56 Z1195 56),Z2345,Z3522⟩,⟨Z401,(R u32 Z1513 32),Z2626,Z3757⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1814 u100 100),(R u56 Z2875 56),(R Z3908 u43 43)⟩,⟨Z1036,(R u56 Z2025 56),(R Z3209 u122 122),(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),Z1288,(R Z2376 u112 112),Z3589⟩,⟨(R u12 Z475 12),(R Z1550 u96 96),(R (R Z2696 u100 100) u120 120),Z3787⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u121 Z2941 121),Z3953⟩,⟨(R u85 Z1066 85),Z2135,Z3291,(R Z4114 u43 43)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1339 u122 122),(R (R Z2456 u44 44) u64 64),Z3647⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u56 Z2767 56),Z3831⟩,⟨Z925,(R u101 Z1933 101),(R (R Z3100 u122 122) u123 123),(R Z3998 u43 43)⟩,⟨(R u85 Z1107 85),(R Z2169 u122 122),Z3335,(R Z4132 u43 43)⟩⟩,⟨⟨Z287,(R u85 Z1478 85),(R (R Z2567 u52 52) u58 58),Z3707⟩,⟨Z698,Z1732,(R u56 Z2815 56),Z3875⟩,⟨Z981,(R u101 Z1985 101),Z3158,Z4016⟩,⟨(R u85 Z1156 85),(R u37 Z2296 37),Z3488,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1201 56),Z2349,Z3563⟩,⟨Z405,Z1518,Z2636,Z3761⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u56 Z2883 56) u64 64),Z3913⟩,⟨Z1040,(R u56 Z2031 56),(R (R Z3232 u59 59) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1311 u28 28) u58 58),Z2385,Z3613⟩,⟨Z491,(R u32 (R u27 Z1558 27) 32),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z898,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3958⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2143 u44 44) u58 58),Z3317,Z4118⟩⟩,⟨⟨(R u36 Z157 36),Z1435,Z2488,Z3653⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1698 65) 101),Z2778,Z3854⟩,⟨Z931,(R u101 Z1937 101),(R u57 Z3106 57),Z4002⟩,⟨(R u85 Z1112 85),(R (R Z2219 u75 75) u123 123),Z3375,(R Z4136 u112 112)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2586,Z3713⟩,⟨Z710,Z1757,Z2826,Z3879⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64),(R Z4024 u43 43)⟩,⟨(R u85 Z1167 85),(R u101 Z2322 101),Z3501,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,Z2355,Z3569⟩,⟨(R u65 Z449 65),Z1533,(R Z2644 u123 123),Z3775⟩,⟨Z830,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2924 57),Z3941⟩,⟨(R u21 Z1046 21),(R (R (R Z2086 u9 9) u33 33) u43 43),Z3239,Z4082⟩⟩,⟨⟨(R u65 Z69 65),Z1317,Z2420,Z3617⟩,⟨Z503,(R u27 Z1571 27),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨Z904,(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩,⟨(R u21 Z1080 21),Z2154,Z3322,Z4123⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1447,Z2541,Z3660⟩,⟨Z651,(R u36 Z1723 36),Z2799,Z3861⟩,⟨Z936,Z1957,(R u57 Z3118 57),Z4006⟩,⟨(R u21 Z1131 21),Z2252,Z3434,Z4141⟩⟩,⟨⟨(R u79 Z343 79),Z1496,(R Z2592 u122 122),Z3746⟩,⟨Z719,Z1765,Z2851,Z3883⟩,⟨Z1017,(R u101 Z2000 101),Z3187,Z4028⟩,⟨(R u85 Z1171 85),Z2332,Z3509,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1268 121),Z2372,Z3575⟩,⟨(R u12 Z471 12),Z1545,Z2677,Z3782⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2928 57),Z3948⟩,⟨(R u85 Z1061 85),(R u121 Z2102 121),(R Z3259 u123 123),Z4090⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R u79 Z2426 79),Z3632⟩,⟨(R Z507 u76 76),(R u32 Z1608 32),Z2753,Z3827⟩,⟨Z921,(R u37 Z1911 37),Z3096,Z3992⟩,⟨(R u21 Z1086 21),(R Z2164 u122 122),Z3327,(R Z4127 u43 43)⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1461 21),(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨Z690,(R u36 Z1727 36),(R u56 Z2811 56),Z3866⟩,⟨(R Z959 u3 3),(R u37 Z1961 37),(R u121 Z3143 121),Z4012⟩,⟨(R u21 Z1142 21),Z2276,Z3445,Z4146⟩⟩,⟨⟨Z387,(R u32 Z1504 32),(R (R Z2615 u52 52) u59 59),Z3753⟩,⟨Z723,Z1809,(R Z2856 u120 120),Z3898⟩,⟨Z1027,(R u56 (R u36 Z2017 36) 56),Z3199,Z4033⟩,⟨(R u56 Z1189 56),Z2341,Z3515,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1196 32),Z2346,Z3524⟩,⟨Z402,(R u32 Z1514 32),Z2630,Z3758⟩,⟨(R u79 (R Z772 u75 75) 79),(R u36 Z1819 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3909 u112 112)⟩,⟨Z1037,(R u56 (R u36 Z2028 36) 56),(R Z3210 u122 122),Z4042⟩⟩,⟨⟨(R u1 Z44 1),Z1305,(R Z2377 u112 112),Z3598⟩,⟨Z478,Z1553,(R (R Z2698 u100 100) u120 120),Z3789⟩,⟨Z883,(R u101 Z1894 101),(R u121 Z2942 121),Z3954⟩,⟨(R u85 Z1068 85),(R (R Z2138 u44 44) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z4115 u112 112)⟩⟩,⟨⟨Z141,(R Z1340 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3649⟩,⟨Z618,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2768 56),Z3832⟩,⟨Z927,(R u101 Z1934 101),(R (R Z3101 u122 122) u123 123),(R Z3999 u112 112)⟩,⟨(R u85 Z1109 85),Z2198,Z3337,(R Z4133 u112 112)⟩⟩,⟨⟨Z288,(R u85 Z1481 85),Z2577,Z3708⟩,⟨Z703,(R Z1737 u33 33),(R u56 Z2816 56),Z3876⟩,⟨(R Z983 u91 91),(R u101 Z1986 101),Z3178,Z4017⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3491,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1202 32) 56),Z2352,Z3564⟩,⟨(R u65 Z437 65),Z1519,Z2639,Z3762⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R u36 Z1840 36) u44 44),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3915⟩,⟨Z1041,(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R Z3233 u59 59) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),Z2390,Z3614⟩,⟨Z492,(R u32 (R u27 Z1560 27) 32),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨Z899,(R u101 Z1901 101),Z3052,Z3959⟩,⟨Z1076,Z2145,Z3318,Z4119⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1441 u76 76) u91 91) u96 96),(R u57 Z2490 57),Z3654⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1703 65) 101),Z2796,Z3858⟩,⟨Z932,(R u101 Z1938 101),(R u57 Z3111 57),Z4003⟩,⟨Z1128,(R (R Z2220 u75 75) u123 123),Z3417,(R Z4138 u112 112)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1488 85),(R Z2588 u122 122),Z3715⟩,⟨Z715,Z1758,Z2832,Z3880⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1996 101),(R Z3183 u58 58),(R Z4025 u112 112)⟩,⟨(R u85 Z1168 85),Z2325,Z3505,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1239 27) 57),Z2361,Z3570⟩,⟨(R Z455 u75 75),Z1536,(R Z2645 u123 123),Z3776⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),(R u57 Z2925 57),Z3942⟩,⟨(R u21 Z1050 21),(R u121 Z2093 121),Z3245,(R Z4084 u43 43)⟩⟩,⟨⟨(R u65 Z70 65),Z1322,(R u79 Z2421 79),Z3618⟩,⟨Z504,(R u79 Z1595 79),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨Z906,(R u37 Z1907 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩,⟨(R u21 Z1081 21),Z2156,Z3323,(R (R Z4124 u43 43) u112 112)⟩⟩,⟨⟨Z173,(R u21 Z1449 21),Z2547,Z3661⟩,⟨(R u79 Z657 79),(R u36 Z1724 36),(R Z2802 u120 120),Z3862⟩,⟨(R u27 Z941 27),Z1958,(R u121 Z3132 121),Z4007⟩,⟨(R u21 Z1133 21),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3436,Z4142⟩⟩,⟨⟨(R Z349 u69 69),Z1500,(R Z2593 u122 122),Z3747⟩,⟨Z720,(R u36 Z1771 36),Z2852,Z3884⟩,⟨Z1020,Z2009,Z3188,Z4029⟩,⟨Z1180,Z2333,Z3510,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2373,Z3577⟩,⟨(R u12 Z472 12),Z1546,Z2682,Z3783⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3950⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),(R Z3260 u123 123),Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),(R u79 Z2427 79),Z3639⟩,⟨(R Z508 u76 76),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2764 56),Z3828⟩,⟨Z922,(R u37 Z1913 37),Z3097,Z3995⟩,⟨(R u85 Z1103 85),(R Z2166 u122 122),Z3328,(R Z4128 u43 43)⟩⟩,⟨⟨Z284,(R u21 Z1467 21),(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨(R Z692 u16 16),(R u36 Z1728 36),(R u56 Z2812 56),Z3868⟩,⟨Z968,(R u37 Z1969 37),(R u121 Z3144 121),Z4013⟩,⟨(R u21 Z1143 21),(R u37 Z2278 37),Z3446,Z4147⟩⟩,⟨⟨Z389,Z1507,(R (R Z2616 u52 52) u59 59),Z3754⟩,⟨(R u79 Z752 79),Z1810,(R u56 Z2862 56),Z3900⟩,⟨Z1029,(R u56 Z2019 56),(R Z3205 u122 122),Z4037⟩,⟨(R u32 Z1190 32),Z2342,Z3517,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1197 32) 56),Z2347,Z3525⟩,⟨Z403,(R u32 Z1515 32),Z2632,Z3759⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z1822 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3910⟩,⟨Z1038,(R u36 Z2029 36),Z3211,Z4043⟩⟩,⟨⟨(R u1 Z45 1),(R Z1309 u28 28),(R Z2379 u112 112),Z3601⟩,⟨Z479,(R u32 (R u27 Z1554 27) 32),(R (R Z2699 u100 100) u120 120),Z3791⟩,⟨Z896,(R u101 Z1895 101),(R u121 Z2943 121),Z3955⟩,⟨(R u85 Z1069 85),(R (R Z2140 u44 44) u58 58),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4116⟩⟩,⟨⟨(R u12 Z155 12),(R u27 (R u11 Z1358 11) 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3651⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2770,Z3833⟩,⟨Z929,(R u101 Z1935 101),(R (R Z3102 u122 122) u123 123),(R Z4000 u112 112)⟩,⟨(R u85 Z1110 85),Z2201,Z3339,(R Z4134 u112 112)⟩⟩,⟨⟨Z289,(R u85 Z1482 85),Z2579,Z3710⟩,⟨Z706,Z1755,Z2823,Z3877⟩,⟨(R Z988 u91 91),(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),Z4021⟩,⟨(R u85 Z1159 85),(R u101 Z2310 101),Z3495,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,Z2353,Z3566⟩,⟨(R u65 Z440 65),Z1525,(R Z2641 u123 123),Z3763⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3916⟩,⟨(R u21 Z1044 21),Z2064,(R (R Z3234 u59 59) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1314 u28 28) u58 58),(R (R Z2404 u15 15) u43 43),Z3615⟩,⟨Z495,(R u32 Z1562 32),(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3960⟩,⟨(R u21 Z1077 21),Z2148,Z3319,Z4121⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1443 u76 76) u91 91) u96 96),(R u121 Z2516 121),Z3656⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1704 65) 101),Z2797,Z3859⟩,⟨Z933,(R u101 Z1939 101),(R u57 Z3112 57),Z4004⟩,⟨Z1129,(R (R Z2221 u75 75) u123 123),Z3432,(R Z4139 u112 112)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),(R Z2589 u122 122),Z3742⟩,⟨Z717,(R Z1760 u100 100),Z2849,Z3881⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4026⟩,⟨(R u85 Z1169 85),Z2329,Z3506,Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1242 57),Z2362,Z3572⟩,⟨Z459,Z1543,(R Z2646 u123 123),Z3778⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R u57 Z2926 57),Z3943⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z3246,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1325,(R u79 Z2424 79),Z3619⟩,⟨Z505,(R u79 Z1599 79),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z908,(R u37 Z1908 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3984⟩,⟨(R u21 Z1083 21),Z2158,Z3325,(R Z4125 u43 43)⟩⟩,⟨⟨Z179,(R u21 Z1452 21),Z2551,Z3663⟩,⟨(R u79 Z660 79),(R u36 Z1725 36),(R Z2803 u120 120),Z3863⟩,⟨(R u27 Z945 27),(R u37 Z1959 37),(R u121 Z3137 121),Z4008⟩,⟨(R u21 Z1140 21),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3437,Z4143⟩⟩,⟨⟨Z353,(R u32 Z1501 32),Z2594,Z3749⟩,⟨Z721,(R (R (R Z1791 u3 3) u33 33) u43 43),(R Z2854 u120 120),Z3885⟩,⟨Z1023,Z2011,Z3193,Z4031⟩,⟨Z1182,Z2335,Z3512,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),Z2374,Z3578⟩,⟨(R u12 Z473 12),(R Z1547 u96 96),Z2688,Z3784⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u121 Z2939 121),(R Z3951 u43 43)⟩,⟨(R u85 Z1064 85),(R u121 Z2109 121),(R Z3262 u123 123),Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u122 122),(R u79 Z2428 79),Z3644⟩,⟨(R Z509 u76 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2765 56),Z3829⟩,⟨Z923,(R u37 Z1915 37),Z3098,Z3996⟩,⟨(R u85 Z1104 85),(R Z2167 u122 122),Z3331,(R Z4130 u43 43)⟩⟩,⟨⟨Z285,Z1470,(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R Z694 u16 16),Z1729,(R u56 Z2813 56),Z3873⟩,⟨Z969,(R u37 Z1970 37),(R u121 Z3150 121),Z4014⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3456,Z4148⟩⟩,⟨⟨Z392,(R u32 Z1511 32),(R (R Z2618 u52 52) u59 59),Z3755⟩,⟨(R u79 Z754 79),Z1811,(R u56 Z2863 56),Z3901⟩,⟨Z1030,(R u36 Z2022 36),(R Z3206 u122 122),Z4039⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2343,Z3519,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 (R u32 Z1200 32) 56),Z2348,Z3540⟩,⟨Z404,(R u32 Z1516 32),Z2633,Z3760⟩,⟨(R u79 Z774 79),(R u36 Z1831 36),(R u56 (R Z2882 u52 52) 56),Z3911⟩,⟨Z1039,(R u56 (R u36 Z2030 36) 56),Z3231,Z4044⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1310 u28 28) u58 58),Z2382,Z3602⟩,⟨(R Z484 u9 9),(R u32 Z1557 32),Z2700,Z3792⟩,⟨Z897,(R u101 Z1896 101),(R u121 Z2944 121),Z3956⟩,⟨(R u85 Z1073 85),(R (R Z2141 u44 44) u58 58),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4117⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3652⟩,⟨(R (R (R Z644 u5 5) u9 9) u15 15),(R u101 (R u65 Z1692 65) 101),Z2771,Z3835⟩,⟨Z930,(R u101 Z1936 101),Z3105,Z4001⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),Z3341,(R Z4135 u112 112)⟩⟩,⟨⟨Z291,(R u85 Z1484 85),Z2583,Z3712⟩,⟨Z709,Z1756,Z2824,Z3878⟩,⟨Z989,(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64),Z4023⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3500,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,Z2354,Z3568⟩,⟨(R u65 Z441 65),Z1532,(R Z2642 u123 123),Z3764⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2923 57),Z3917⟩,⟨(R u21 Z1045 21),(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z68 65),Z1316,(R (R Z2408 u15 15) u43 43),Z3616⟩,⟨Z502,(R u27 Z1566 27),(R u37 (R u21 Z2720 21) 37),Z3822⟩,⟨Z903,Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩,⟨(R u21 Z1078 21),Z2152,Z3321,Z4122⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2537,Z3658⟩,⟨Z650,Z1712,Z2798,Z3860⟩,⟨Z934,(R u101 Z1941 101),(R u57 Z3117 57),Z4005⟩,⟨(R u21 Z1130 21),(R (R Z2222 u75 75) u123 123),Z3433,(R Z4140 u112 112)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),(R Z2591 u122 122),Z3745⟩,⟨Z718,(R Z1761 u100 100),Z2850,Z3882⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1998 101),Z3186,Z4027⟩,⟨(R u85 Z1170 85),Z2330,Z3508,Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1248 27) 57),Z2365,Z3574⟩,⟨(R u12 Z470 12),Z1544,Z2675,Z3780⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R u57 Z2927 57),Z3944⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R Z3258 u123 123),Z4088⟩⟩,⟨⟨Z87,Z1326,Z2425,Z3620⟩,⟨(R Z506 u76 76),(R (R Z1601 u91 91) u96 96),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z920,(R u37 Z1910 37),Z3095,Z3990⟩,⟨(R u21 Z1085 21),Z2161,Z3326,(R Z4126 u43 43)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1456 21),Z2560,Z3665⟩,⟨Z671,(R u36 Z1726 36),Z2806,Z3864⟩,⟨(R u27 Z954 27),(R u37 Z1960 37),(R u121 Z3138 121),Z4011⟩,⟨(R u21 Z1141 21),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3439,Z4145⟩⟩,⟨⟨Z384,(R u32 Z1503 32),Z2613,Z3752⟩,⟨Z722,Z1808,(R Z2855 u120 120),Z3886⟩,⟨Z1026,(R u36 Z2016 36),Z3198,Z4032⟩,⟨(R u32 Z1187 32),Z2340,Z3514,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1282 u91 91),Z2375,Z3579⟩,⟨(R u12 Z474 12),(R Z1548 u96 96),(R (R Z2694 u100 100) u120 120),Z3786⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u121 Z2940 121),(R Z3952 u112 112)⟩,⟨(R u85 Z1065 85),Z2117,(R Z3263 u123 123),Z4102⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u122 122),Z2437,Z3645⟩,⟨(R u12 (R u11 Z567 11) 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2766 56),Z3830⟩,⟨Z924,(R u101 Z1932 101),(R (R Z3099 u122 122) u123 123),(R Z3997 u43 43)⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),Z3333,(R Z4131 u43 43)⟩⟩,⟨⟨Z286,(R u85 Z1475 85),(R Z2566 u58 58),Z3703⟩,⟨(R Z697 u16 16),Z1730,(R u56 Z2814 56),Z3874⟩,⟨Z972,(R u37 Z1972 37),Z3155,Z4015⟩,⟨Z1154,(R u37 Z2290 37),Z3458,Z4149⟩⟩,⟨⟨Z400,(R u32 Z1512 32),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨(R u79 Z764 79),(R Z1813 u100 100),(R u56 Z2869 56),Z3907⟩,⟨Z1035,(R u56 (R u36 Z2023 36) 56),(R Z3207 u122 122),(R Z4040 u43 43)⟩,⟨(R u32 Z1193 32),Z2344,Z3521,(R u32 Z1193 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
