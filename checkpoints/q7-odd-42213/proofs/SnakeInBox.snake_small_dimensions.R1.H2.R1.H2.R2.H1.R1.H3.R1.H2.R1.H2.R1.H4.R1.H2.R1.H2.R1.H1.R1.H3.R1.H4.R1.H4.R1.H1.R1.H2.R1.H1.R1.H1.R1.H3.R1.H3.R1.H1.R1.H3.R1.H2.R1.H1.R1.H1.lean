import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2744255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 1433647) (lf 62128917192721) (lf 62129722499121)) (node (lf 113809185431687) (lf 29140413874196) (lf 6376104027) (lf 1144052860663316666)) (node (lf 14698373275) (lf 1135011022429913260) (lf 17114603743) (lf 3227925)) (node (lf 25841275035655) (lf 5436399625) (lf 9076870068535266164902) (lf 3211601))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 6107619411) (lf 1007699)) (node (lf 1204243) (lf 34088551858198) (lf 68725987057755) (lf 9445872513900345000124)) (node (lf 12819112091) (lf 17114325167) (lf 53332488618016) (lf 3244321)) (node (lf 127004935774343) (lf 5436448837) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (lf 7583703057) (lf 46734747664404) (lf 2056403)) (node (lf 46732801122309) (lf 12416614568) (lf 16980353243) (lf 140204578824415)) (node (lf 6509830161) (lf 6778560517) (lf 59930162520133) (lf 3162411)) (node (lf 101716168335525) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 3342715))) (node (node (lf 92918464454791) (lf 3959873587) (lf 47834259308566) (lf 16577781943)) (node (lf 12282159251) (lf 1548349) (lf 69825498701911) (lf 141304157569248)) (node (lf 10773348923201055662084) (lf 6912925767) (lf 9003074085041038983332) (lf 3178821)) (node (lf 1417261) (lf 16040714439) (lf 132507192058063) (lf 1835104)))) (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 132505178595473) (lf 62129655382064)) (node (lf 13892706439) (lf 101716973625493) (lf 6376087579) (lf 68727731888189)) (node (lf 10403094669) (lf 4228309039) (lf 140202699579599) (lf 3162391)) (node (lf 56627600613383) (lf 4698177544) (lf 132506789404841) (lf 3244381))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 14698586323) (lf 679987)) (node (lf 5570207763) (lf 105015777091735) (lf 68725987057741) (lf 2089087)) (node (lf 12819062935) (lf 4228259873) (lf 141302345441441) (lf 3178789)) (node (lf 127005875298439) (lf 7315497029) (lf 13429788191944442740780) (lf 3244397))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 9003002018649834406084) (lf 1728691)) (node (lf 14295408787) (lf 4228341811) (lf 139103322218701) (lf 9445881521099734106302)) (node (lf 15100813457) (lf 11953940565911115702276) (lf 59380406698052) (lf 3309867)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 62129856897103) (lf 117657408552976))) (node (node (lf 92368641532036) (lf 12282405043) (lf 122609976533143) (lf 8389615707)) (node (lf 14429642887) (lf 4094074925) (lf 12913153249393756520526) (lf 3227907)) (node (lf 99517145063557) (lf 47834057990151) (lf 61029808136231) (lf 3211591)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 132507191861423) (lf 2064508)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 132506252353681) (lf 141303419347121)) (node (lf 2951695242168969052168) (lf 9002839869819446395028) (lf 16846135515) (lf 68727664771132)) (node (lf 14832607387) (lf 69823216672815) (lf 1843297) (lf 3293463)) (node (lf 10846928735012546469894) (lf 745549) (lf 131957033566376) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703087) (lf 14698569875) (lf 2007267)) (node (lf 3025491222364862709779) (lf 9076653869361651925158) (lf 12839492374438441861196) (lf 69826438225983)) (node (lf 12819030159) (lf 4161142816) (lf 9445746397716005126304) (lf 3309861)) (node (lf 26940786663461) (lf 14832771277) (lf 139104396091597) (lf 3244399))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 9003002017000365523092) (lf 16980549813)) (node (lf 14295670933) (lf 12819341499) (lf 14832804045) (lf 9408965512754617893054)) (node (lf 55528357437477) (lf 125908377182341) (lf 130307766132901) (lf 3277107)) (node (lf 385069) (lf 7449862223) (lf 69826438291535) (lf 131951059927056))) (node (node (lf 11611021453) (lf 12282388627) (lf 9076770979996205891734) (lf 8255135803)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 123710025195735) (lf 3318163)) (node (lf 125906229502117) (lf 127008023109831) (lf 60480052314150) (lf 3342663)) (node (lf 12685025453) (lf 62128917192783) (lf 140203773255855) (lf 116559507521576)))) (node (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 1728595) (lf 9445818464107209818288)) (node (lf 7674638247921714299016) (lf 34638307680295) (lf 16846119067) (lf 141304224522429)) (node (lf 990895282853200020) (lf 17114325179) (lf 53332555735073) (lf 3293467)) (node (lf 100617059377319) (lf 1794253) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (lf 7583703085) (lf 51132995624981) (lf 2023651)) (node (lf 14161240211) (lf 9076653868811560468630) (lf 139103322218715) (lf 69826371108926)) (node (lf 999903581619568782) (lf 6778626117) (lf 194620404039779) (lf 3227943)) (node (lf 26391030841380) (lf 15906480325) (lf 139104127590573) (lf 3252619))) (node (node (lf 2751537159) (lf 1466419) (lf 47834326425623) (lf 17114783975)) (node (lf 47832446984199) (lf 16845889723) (lf 1826911) (lf 141304224686305)) (node (lf 29140078338053) (lf 1630279) (lf 9003074085041039229092) (lf 3277119)) (node (lf 1433773) (lf 14966989007) (lf 13503521126143398363182) (lf 1474612))) (node (node (lf 13758734477) (lf 29140480991253) (lf 14564376788) (lf 16980598971)) (node (lf 1532059) (lf 12685058221) (lf 140202833862871) (lf 3293449)) (node (lf 1026915284316102788) (lf 117661570228358) (lf 9076870068535266394310) (lf 3260747)) (node (lf 15906218149) (lf 53331750395921) (lf 1974385) (lf 126455112319016))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 3288719399) (lf 101553901350691461298487312) (lf 62129789829200)) (node (lf 11745239183) (lf 32988905898004) (lf 8255152219) (lf 2072701)) (node (lf 10805797013) (lf 1564735) (lf 140202699612375) (lf 3277077)) (node (lf 56628003282983) (lf 5436383241) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 5839151123) (lf 1007667)) (node (lf 1543675923) (lf 30239925518358) (lf 68725718605909) (lf 9445872513899808129212)) (node (lf 12819112087) (lf 1144019321196298414) (lf 141302345490649) (lf 3277089)) (node (lf 100617059360903) (lf 6241787981) (lf 68726792429613) (lf 3342691))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 50583239688212) (lf 2056371)) (node (lf 1243022085866012676) (lf 4228358203) (lf 123709890928845) (lf 140204578824383)) (node (lf 158336117121040) (lf 55531042086981) (lf 59930162520101) (lf 3195179)) (node (lf 101716705222823) (lf 1695823) (lf 1135037413527748780) (lf 1179664))) (node (node (lf 92918464454789) (lf 3691405331) (lf 51682885550102) (lf 16577650871)) (node (lf 14429642899) (lf 4094124085) (lf 69825498701903) (lf 3162371)) (node (lf 10773348927599370608644) (lf 5839052807) (lf 1892455) (lf 3227973)) (node (lf 3288703013) (lf 13893165199) (lf 132507192058031) (lf 1867876)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 132506252353741) (lf 141303419363565)) (node (lf 13892968591) (lf 6936804533563976614036) (lf 4501428942933745877018) (lf 68726792364093)) (node (lf 12684845205) (lf 8523341879) (lf 14967038159) (lf 3211543)) (node (lf 56628540203047) (lf 5369282568) (lf 132506789388457) (lf 3277149))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 14295916691) (lf 67076786634802)) (node (lf 1812127763) (lf 101717107859607) (lf 68725718556749) (lf 69827243663455)) (node (lf 14966546583) (lf 4094042145) (lf 9445746397716005191888) (lf 3195173)) (node (lf 819750800968704134) (lf 7315628109) (lf 139104396091621) (lf 3309933))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (lf 117110136283283) (lf 4228341787) (lf 15101305037) (lf 9445881521099733975230)) (node (lf 15100813457) (lf 125908377247941) (lf 59380406698020) (lf 3326251)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 62129856897071) (lf 123154966773776))) (node (node (lf 1206988890464952324) (lf 12550840499) (lf 9076798002144061571270) (lf 8389615675)) (node (lf 14429905047) (lf 8389107765) (lf 12913288357932669026382) (lf 3252619)) (node (lf 125906229469349) (lf 56630151012359) (lf 60480052543558) (lf 3227975)) (node (lf 7315234853) (lf 1712209) (lf 140203773452495) (lf 2080894)))) (node (node (node (node (lf 1409359877) (lf 123157516910646) (lf 1409359877) (lf 1409359877)) (lf 4058562945784431820814) (lf 1080987069898670284) (lf 9445818464107210014928)) (node (lf 97316511015049) (lf 9002857884217955877012) (lf 14832853147) (lf 68726725247036)) (node (lf 12684894357) (lf 11732696719070832541742) (lf 53332690051153) (lf 3326231)) (node (lf 10847144907794660253702) (lf 745551) (lf 1941613) (lf 3244383))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 981902380739747986) (lf 2007251)) (node (lf 10134659219) (lf 9076653869361651925142) (lf 12839492372788973043788) (lf 69827176546398)) (node (lf 855771900466610318) (lf 4026925088) (lf 9445746397715736690848) (lf 3326245)) (node (lf 22542605918217) (lf 15906513101) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 139654083887216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961229026328744) (lf 9003002018649834291348) (lf 16443547861)) (node (lf 117110136283269) (lf 12685107355) (lf 16980353237) (lf 141304359002353)) (node (lf 29139809902597) (lf 116561924366468) (lf 128108474179749) (lf 3309875)) (node (lf 483373) (lf 7449731087) (lf 69826438291503) (lf 138548129792016))) (node (node (lf 13758505101) (lf 1482805) (lf 9076798002144061472918) (lf 13946306041455445753914)) (node (lf 155037179535378) (lf 12685107381) (lf 140202833862875) (lf 3326211)) (node (lf 125905692565637) (lf 118211393151111) (lf 131407277777063) (lf 3162443)) (node (lf 15906250925) (lf 6510223437) (lf 1080995317645164718) (lf 117659019165736)))) (node (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 5839167571) (lf 9445818464106941382832)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 9224371956933029675162) (lf 139104127525053)) (node (lf 990895282853200012) (lf 12819292335) (lf 53332622934096) (lf 3326235)) (node (lf 127005338443943) (lf 1794255) (lf 68727060930637) (lf 3342687))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 51132995510293) (lf 2023635)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 15101305051) (lf 141304358985967)) (node (lf 999903581619536014) (lf 5167947781) (lf 15504023779) (lf 3260711)) (node (lf 22542538801160) (lf 13758931085) (lf 130307497500845) (lf 3187075))) (node (node (lf 2751537157) (lf 3691421747) (lf 52232641372183) (lf 17114783959)) (node (lf 1252030384766599174) (lf 12550824091) (lf 53332690034775) (lf 141304291885296)) (node (lf 55528894341157) (lf 5839118407) (lf 8707908163813707907236) (lf 3309887)) (node (lf 1532077) (lf 16040730831) (lf 13503584177088541343790) (lf 1490998))) (node (node (lf 918828891648401540) (lf 33538661720085) (lf 15034163414) (lf 17114816731)) (node (lf 1794203) (lf 139100905971885) (lf 15101321431) (lf 3293453)) (node (lf 1026919682362613892) (lf 126457663250566) (lf 9076870068535266394278) (lf 3293515)) (node (lf 15906349229) (lf 7584096337) (lf 62129856946257) (lf 131952670539816))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 4228259887) (lf 132506252353743) (lf 62129789829168)) (node (lf 13892722831) (lf 103915996995749) (lf 6376087635) (lf 68727732019293)) (node (lf 12684894363) (lf 4228341815) (lf 14967070935) (lf 3293461)) (node (lf 30239321546759) (lf 5369282628) (lf 132506789404901) (lf 3277139))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 12470404365078758055954) (lf 811091)) (node (lf 1812111379) (lf 34088551759894) (lf 53332555767885) (lf 9335178535360133824700)) (node (lf 14966595735) (lf 4228358193) (lf 141302345474265) (lf 3293473)) (node (lf 127005875364007) (lf 7315529805) (lf 13429734148748914294828) (lf 3178861))) (node (node (node (lf 13355786375) (lf 131956697071716) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 117112149942421) (lf 1859795)) (node (lf 1243039678052057092) (lf 4094124083) (lf 139103322218709) (lf 140203773386943)) (node (lf 1319057) (lf 46734412128261) (lf 55531981545509) (lf 3244331)) (node (lf 128105521225897) (lf 5436465223) (lf 1957999) (lf 98965710602256))) (node (node (lf 92368171745412) (lf 3959840787) (lf 119311441649815) (lf 2056315)) (node (lf 118209782145171) (lf 8389107771) (lf 69825364451415) (lf 3187075)) (node (lf 99517413531813) (lf 6912794631) (lf 61029808365607) (lf 3293509)) (node (lf 4094042157) (lf 16040845519) (lf 140203907735759) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 123709085556881) (lf 132507192107217)) (node (lf 927837190414786694) (lf 9002857885867424759972) (lf 14967087323) (lf 68727664902236)) (node (lf 14832328853) (lf 8523341871) (lf 17114587351) (lf 3227927)) (node (lf 56628003266567) (lf 5369266184) (lf 128108541542568) (lf 3293533))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 62125695688745) (lf 14698602707) (lf 2023669)) (node (lf 3422740499) (lf 105015642742935) (lf 12839366271999406669900) (lf 69827243663423)) (node (lf 12819062927) (lf 4161241136) (lf 8302034753247350751392) (lf 3227941)) (node (lf 1035923583082487942) (lf 3984911095072614285324) (lf 132507057823949) (lf 3342701))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 9003002018649834406036) (lf 16980549861)) (node (lf 12147925125) (lf 8254906427) (lf 16980386013) (lf 9445881521099197104318)) (node (lf 1351717) (lf 117111747289221) (lf 55531914428452) (lf 3178801)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 69826572574799) (lf 125353990062096))) (node (node (lf 9731940485) (lf 12148170899) (lf 8191327264458147414166) (lf 8523833435)) (node (lf 118209782145159) (lf 8389107757) (lf 12913288357932668993614) (lf 3260675)) (node (lf 125905424130181) (lf 56630687883271) (lf 60480052543526) (lf 3260743)) (node (lf 7315365933) (lf 6510223439) (lf 140203773452463) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 1080987069898670224) (lf 9445818464107210014896)) (node (lf 6493974569610265067656) (lf 9002857885867424645268) (lf 14967070931) (lf 139105067180253)) (node (lf 846764701211852940) (lf 12819325111) (lf 53332690051105) (lf 3162395)) (node (lf 10847144912192706764806) (lf 181425459019852) (lf 68727060930661) (lf 3277151))) (node (node (node (lf 1543577607) (lf 138552827412566) (lf 1543577607) (lf 1543577607)) (lf 62125695672361) (lf 1744981) (lf 2007219)) (node (lf 14161191059) (lf 9076626847213796245654) (lf 12839492374438441812044) (lf 69827176546366)) (node (lf 999887088542466190) (lf 1613893) (lf 1859683) (lf 3162407)) (node (lf 26940786663433) (lf 14027432077) (lf 132507057627309) (lf 3309935))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 1080961229026295952) (lf 1761367) (lf 16443547829)) (node (lf 1237015) (lf 16845873339) (lf 16980353229) (lf 141304359002337)) (node (lf 55528894308389) (lf 125358017388676) (lf 130307497435301) (lf 3178813)) (node (lf 483375) (lf 4058707078566841466894) (lf 69826438094895) (lf 139647641436176))) (node (node (lf 11610988677) (lf 33538661834789) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 155037179789339) (lf 139100906021045) (lf 15101321435) (lf 3350935)) (node (lf 125906229436549) (lf 127007486173319) (lf 128108608413863) (lf 3195211)) (node (lf 12684992677) (lf 7583965261) (lf 1144046262788145326) (lf 123156577386536)))) (node (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 6107603027) (lf 9445818463007429755056)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 1810525) (lf 9445872513900345131228)) (node (lf 990895282450497676) (lf 140200551833775) (lf 53332622934048) (lf 3178785)) (node (lf 100616656707719) (lf 14631420108) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 7583703081) (lf 50583239802948) (lf 2023603)) (node (lf 1220629) (lf 12416630964) (lf 139103053766869) (lf 141304358953199)) (node (lf 999903581216882830) (lf 6778691653) (lf 15436906723) (lf 3309863)) (node (lf 26391030841352) (lf 15906611405) (lf 139104127393965) (lf 3219847))) (node (node (lf 2751602697) (lf 3959857203) (lf 51682885648454) (lf 17114783927)) (node (lf 1252047976952643590) (lf 16845856923) (lf 69825498701915) (lf 141304291885280)) (node (lf 55528894275589) (lf 6912860231) (lf 9003056068993060733092) (lf 3326271)) (node (lf 1532079) (lf 14027448463) (lf 13503584176538181550126) (lf 1736788))) (node (node (lf 1216014781417381894) (lf 32988906012708) (lf 15034163412) (lf 17114816699)) (node (lf 12550627475) (lf 16980091061) (lf 140202833862863) (lf 3244303)) (node (lf 1368103) (lf 5436399685) (lf 8781695141208057757862) (lf 3342667)) (node (lf 15906218125) (lf 6510223377) (lf 62129856946225) (lf 138549740404776))))) (node (node (node (node (node (lf 141838207991812) (lf 126455917625396) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 123709085573265) (lf 62129789599792)) (node (lf 11745222791) (lf 103916265447589) (lf 8255168603) (lf 68727732019261)) (node (lf 14832378011) (lf 8523341883) (lf 17114587355) (lf 3326229)) (node (lf 56628540153895) (lf 43985163288584) (lf 128108608659625) (lf 3178845))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 14430150867) (lf 811059)) (node (lf 3422724115) (lf 105015777091751) (lf 68725987057749) (lf 9445872510601273245884)) (node (lf 10403111055) (lf 4228358177) (lf 141302345441489) (lf 3326241)) (node (lf 127005338427527) (lf 6241755205) (lf 13429788193594314162220) (lf 3195245))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 121510599237829) (lf 1859763)) (node (lf 12147925139) (lf 8254890043) (lf 15101305045) (lf 9445881521099734106334)) (node (lf 1843361) (lf 55531042021381) (lf 59930162274341) (lf 3260715)) (node (lf 128105521160329) (lf 6376005711) (lf 69826572574823) (lf 100065222246416))) (node (node (lf 92368641532038) (lf 11289668611578937106450) (lf 118211661586583) (lf 8523849851)) (node (lf 12282159239) (lf 68723570860085) (lf 69825364418639) (lf 3195139)) (node (lf 125905692598437) (lf 56630687948871) (lf 56631493189671) (lf 3342661)) (node (lf 7315267629) (lf 16040714383) (lf 140203907735727) (lf 1966192)))) (node (node (node (node (lf 9798992004) (lf 116560447045686) (lf 9798992004) (lf 9798992004)) (lf 4228243471) (lf 132505178579089) (lf 141303419347177)) (node (lf 26940249612297) (lf 9002857885867424759956) (lf 14832853203) (lf 68727664902204)) (node (lf 12684845197) (lf 69823216705591) (lf 17114587343) (lf 3277079)) (node (lf 56628540137479) (lf 647245) (lf 131957033582760) (lf 3342685))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 3288719377) (lf 14430134419) (lf 2056437)) (node (lf 5570224147) (lf 7010591510958326464662) (lf 12839492374438441861204) (lf 69827243532351)) (node (lf 14966841499) (lf 4161241120) (lf 9445746397716005191840) (lf 3260709)) (node (lf 1384489) (lf 14027432133) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 9002984002601856041108) (lf 16980549845)) (node (lf 14295408773) (lf 4501284810151336230938) (lf 139103053717709) (lf 9445881518900173848766)) (node (lf 29140078370853) (lf 125907840311429) (lf 59380406452260) (lf 3227955)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 69826572574767) (lf 126453501706256))) (node (node (lf 95117487743109) (lf 12550856883) (lf 9076798002144061571222) (lf 8523833403)) (node (lf 963870385950048390) (lf 68723570810925) (lf 12913288357382577635406) (lf 3293443)) (node (lf 99517413499013) (lf 12027736550504854511622) (lf 56631426072614) (lf 3293511)) (node (lf 11879686309) (lf 7583965263) (lf 131407143362735) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1080987069898653840) (lf 8892402629997261095088)) (node (lf 7674566190327676371080) (lf 1499191) (lf 14698569883) (lf 139105067180221)) (node (lf 990879889287708812) (lf 140200551866551) (lf 53332689952801) (lf 3195163)) (node (lf 10847144912193109417990) (lf 1695949) (lf 62129722662989) (lf 3293535))) (node (node (node (lf 2617319431) (lf 139652339056726) (lf 2617319431) (lf 2617319431)) (lf 3288702993) (lf 51132995625029) (lf 2056439)) (node (lf 14161207443) (lf 9076653869361651826838) (lf 123709890978005) (lf 69827176415294)) (node (lf 999903581619568790) (lf 5704884293) (lf 6913040483) (lf 3211559)) (node (lf 26940786647049) (lf 14832738501) (lf 139104127590605) (lf 3342703))) (node (node (lf 1140924423) (lf 1080961228892078224) (lf 52232641470487) (lf 16443416757)) (node (lf 47832446984211) (lf 12819325083) (lf 9298167940976811344076) (lf 141304358904033)) (node (lf 55528088969221) (lf 125358554259588) (lf 9003074085041039229124) (lf 3326269)) (node (lf 163831125229612) (lf 14027448519) (lf 13503584177088541540430) (lf 1376296))) (node (node (lf 13758472325) (lf 33538661834773) (lf 123709622509781) (lf 16980599003)) (node (lf 1269907) (lf 16980091067) (lf 123710025162959) (lf 3211529)) (node (lf 810742502202318980) (lf 127008023044231) (lf 131407143297191) (lf 3244363)) (node (lf 11611185293) (lf 62128917192781) (lf 1144045712428351662) (lf 125355600674856)))) (node (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 5704933395) (lf 1007715)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 53332555817045) (lf 9445872513900345131196)) (node (lf 990895282853150860) (lf 17114325175) (lf 53332622835744) (lf 3211553)) (node (lf 127005875314855) (lf 1679437) (lf 62129722466349) (lf 3228003))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 50583239802900) (lf 2056419)) (node (lf 46732801122323) (lf 12416630952) (lf 14832853205) (lf 141304358887615)) (node (lf 1318945) (lf 5704818693) (lf 1876069) (lf 3326247)) (node (lf 26391030824968) (lf 15906480269) (lf 1080994217999302828) (lf 3309947))) (node (node (lf 9740061023700435124228) (lf 3557187603) (lf 51682885648406) (lf 16577781975)) (node (lf 1252047979033059334) (lf 9224227824150620029082) (lf 53332690001999) (lf 141304291786976)) (node (lf 10773132750418941878276) (lf 5302181895) (lf 9003074083391570215076) (lf 3350935)) (node (lf 12483674284) (lf 14966972615) (lf 140203907735783) (lf 1753174))) (node (node (lf 9731956871) (lf 32988906012692) (lf 1794139) (lf 16846119099)) (node (lf 14698111123) (lf 16980091053) (lf 15101321423) (lf 3178773)) (node (lf 30239724216359) (lf 4765294601) (lf 9076843046387410583718) (lf 3178833)) (node (lf 8707709976289488437388) (lf 7583965201) (lf 62129856716849) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada42bc36108b9 0xa52157c2af0c7a 0xbe4145c28b0c6a 0xaca14ac0cd02de) (w 0x5a414542b784d2 0x199c35b4859819a 0x217620d845e90b7 0x217e34686210879)) (q (w 0x1a8a430c6210d6d 0xa8a351c6a70c5e 0x118a353c56f0c4e 0x88415c486386c2) (w 0xbfc0ef831d0d92 0x1582432c6a305ee 0xa7a2adc55b0c62 0x5840eb831102fe))) (q (q (w 0x1b9437587290e8a 0x158600386e30dd2 0x219e31e86470af5 0x16fa434c5c70d69) (w 0xee4149816b02ca 0x1b1a435c649088a 0xd52436c63b0c82 0x112422685ab005a)) (q (w 0x10a432786770d3a 0x21c631182a090df 0x13d41ce48738d6e 0x18a422f487589fe) (w 0x114c319844a90ef 0x114e320844c8897 0x1a7243cc25b0541 0x10fa43dc64f0cea)))) (q (q (q (w 0x196c237487d8836 0x2206333869090ff 0x220e07b80c70229 0x11b6236863b08e5) (w 0x15aa239c7b30e75 0x179c113473b8a6e 0x221e3de8774910b 0x1a82444c6750d41)) (q (w 0x222e36a867505f6 0xaba446c32103bd 0x18942a6488f863e 0x197418f82b29123) (w 0x225633386b29127 0x1aca44bc25b0501 0x226e22e88998c42 0x1a7a44ec6670d69))) (q (q (w 0xc2c35b489f8cea 0x228e36a88889143 0xa3a38bc7bd0e2d 0x1c2c06e48a58c7a) (w 0x540098896914f 0x83c105829e9153 0x22ae18183308417 0x22b624e85930d49)) (q (w 0x1c42457c5ab0d45 0x199435b46f18de2 0x1d243cc877a8e23 0x77a458c1d7072a) (w 0x67415a48b38bce 0x32c136828e916b 0xf3c1e9889a916f 0x75c37a874a879f))))) (q (q (q (q (w 0x1d2e213844c87a7 0x153244dc41b0881 0x194435048b98c4e 0x19e40ef48bb85fa) (w 0x1c363dc870c917b 0x22fe269864f0899 0x77a389c6f50e25 0x16c435148c183de)) (q (w 0x2ea462c4d51187 0x32413888c781ee 0x67c33085809193 0x233617e828e9197) (w 0x2332467c199055d 0x234632780d104d2 0x1f8a469c31703bd 0x129c3f448d58b2a))) (q (q (w 0x236629b854c91af 0x1ada46dc5930d45 0x192415a48dd8cda 0x19dc24d48df8c76) (w 0x238e12c82b491c3 0x75a472c6290881 0x171c35c47498e92 0x23a626688ba91cf)) (q (w 0x2194475c6350d39 0x10c407f849a90cb 0x14dc2e3856a81ff 0x23b631786ca8863) (w 0xad2477c86108bd 0x194446648f18cc6 0xc2c14f48cd84d2 0x23d633f864a91e7)))) (q (q (q (w 0x23de1ca88870f5d 0x5340dc48f98bb2 0x23f619a838491f7 0x1f0a47fc6750d8d) (w 0x1ee4374490180ba 0x241600387451207 0x155c2ae81f90b81 0xbd417d81de920f)) (q (w 0x1c48187769213 0x12a428d4903872a 0x243632186d09217 0x1dda487c25b04f9) (w 0x187c2a549118f72 0x2456270845c9227 0x245e07d84c10935 0xa7a48cc5b70ab1))) (q (q (w 0xbfc0ef491b84b6 0xb5c19142f785ee 0x1bca191c13b026a 0x9b405d46f38dea) (w 0x10f431285488deb 0xc540fa81de923b 0x9a415b8291051e 0x2486137864a923f)) (q (w 0x6e2491c0c71199 0x9bc0ef492582aa 0x24a606688cc924f 0x3c2495c41b08b9) (w 0x1a32496c43f014a 0xc2c48d492f8cce 0x24ce31284409263 0x153249ac6770c95)))))) (q (q (q (q (q (w 0x165440c493782aa 0xfec2904939902a 0xf5c2da839c9277 0x184a49ec61b0c2a) (w 0x170c49fc61b03e6 0x70c0d549418c26 0x19f40ef4943842a 0x251e1758332928b)) (q (w 0x6f24a4c59d0d1d 0x17f4347494b847a 0x253e19e843c929b 0x1a324a8c3eb0a41) (w 0x1ba400349538b26 0x3e409b46e98dd6 0x23d621688f48dd7 0x1eda4aac2eb0d21))) (q (q (w 0xcf440a495787a6 0x256e1d4868c92b3 0x249e0d289270565 0xa324aec0bd0885) (w 0xb64325495f84d2 0x6940ef892704de 0x258e0cd81de92c3 0xe2a4b2c3030d69)) (q (w 0x24140eb496787f6 0x25a61fe8520920b 0xbac4b5c62304fd 0xfec1c2496d92aa) (w 0x1d163a281d692df 0x15224b8c627053d 0x1ddc1ca49738c3e 0xbe417981de8eef)))) (q (q (q (w 0x25de310869092eb 0xcf41c24979887a 0x25f607d849a92f7 0x15624bfc67b0a0e) (w 0x8f449249818b76 0x26160fa828e9307 0x15624c3c07103fd 0xcd422049898b72)) (q (w 0x263631186b69317 0x1a4c7c4a50879 0x118a371c6e50dc6 0x136428e46e581aa) (w 0x264e07d839c9323 0x255a4cac6750d91 0x1adc10885d9060e 0x96c15149978d66))) (q (q (w 0x266e1a8855c9333 0x1b424cec5950d19 0x5540dd499f863e 0x268e07b81189343) (w 0x1a424d2c0710135 0x1eec38a49a78c46 0x26a612c82b28e2b 0x112a4d5c24f0135)) (q (w 0x13843ff49ad86a2 0x9c432549af8fe6 0x32446349b18856 0x232621588c8918f) (w 0x4624d9c3190da1 0x109c23749b581f6 0xb7416d864a936f 0x1674177868e85b7))))) (q (q (q (q (w 0xe54443879085bb 0xc02277c4ef110f 0xc5c368430185a6 0x26e60ee867d0356) (w 0x2324d9c67d1365 0x8ec199408d843e 0x4dc1f189929377 0x112a43ac8750276)) (q (w 0x189c2a54993866a 0x18524dfc281137b 0x15aa4e0c61b0766 0x271623089c38c4a) (w 0x1a7c32181ef0519 0x20c04e41ef83e6 0x27262e386b2938f 0x77a4e5c071023d))) (q (q (w 0x13dc23549cd8bda 0x3942178470939f 0x14dc2b649d18cc6 0x13c02882b493a7) (w 0x275e0a6828a93ab 0x47a4ecc3e10be9 0x174c45849db83ee 0x18942b749dd8ba2)) (q (w 0x278629d857a93bf 0x14ca4f1c61f0ad5 0x13dc29949e589f6 0x165434749e7880a) (w 0x27ae1ac858293d3 0x16542a749ed8b8a 0x27c624e844a93df 0x89a4f9c3ff0719)))) (q (q (q (w 0x69415849f58106 0x14dc1b0856e93ef 0x27ee2e2856a93f3 0x22024fec9df08c1) (w 0x3e416f49ff893a 0x26de23b89b69403 0x275a501c3350a99 0x3e408c49d7817a)) (q (w 0xd844ef845c940b 0xab402681aa940f 0x16ac34f42ad843a 0x282e1b084609413) (w 0x15fa460c2171181 0x171c44a4a0d808a 0x28462c1858e941f 0x284e31886470521))) (q (q (w 0xe32379c6f3000d 0xffc3044a1580ba 0x28661b08570942f 0x234a50dc0830275) (w 0x5d414848d3863a 0x8841584a1d8caa 0xadc10e82b4943f 0x19e40ef8a2184d2)) (q (w 0x198415b4a238c6e 0x26164c28290944b 0x289e0be8303055d 0x1b42514c5c70c09) (w 0x8ec3e84a2b8b8a 0xb5432547d1847a 0x28be18182b0945b 0xc6c157821f0275))))))) (q (q (q (q (q (q (w 0x28ce013811e9463 0x1a9251ac5370add 0x247a51bc5930cca 0x12404a491f9442) (w 0xffc3e14a398086 0x28f6262844c9477 0x251251fc53b0af1 0x290636786cb0bce)) (q (w 0x24461ca89110ec5 0x177c4d9888d1481 0x18fc2af4a438cb2 0x1b2a523c69d148b) (w 0x29264a281df0632 0x1b3636686370d9d 0x5e2367c33d108d 0x232525c02703ee))) (q (q (w 0x1944445408d8092 0x246632689189117 0x266a4c4c64d1311 0x1934523499b8ca6) (w 0x7be17d81ee948f 0x21d2493c661124d 0x139c1e74875828e 0x25863308960879f)) (q (w 0x1a432c67510c9 0x1b9c00346ef8dde 0x1e37680068dcf 0x75a376c74103ad) (w 0x1d1c0eb47418e86 0x1d0e3a7826683af 0x99a3a3c75104cd 0x1dcc1ca42678ea6)))) (q (q (q (w 0x1d463ba83948e9f 0xe523a9c7790729 0x1df41ca47738ef6 0x10963c28424872b) (w 0x14e23bac79f0a71 0x1e8429c47798f46 0x14e63ce85388ef7 0x19ca3bec7c10ce5)) (q (w 0x1eec38446738f7e 0x1cd63dd87348e13 0x1d3a376c7bb0dd9 0x1eec29c474f8f76) (w 0x1cae3de872a8a73 0x1b9a3c2c7bd0f4d 0x1ef43a046e78f7a 0x1d463de87508e83))) (q (q (w 0x1cb2380c7b90e01 0x1ee439c472d8f72 0x1d8e3dc87628e73 0x1d0a3b5c7b90ed5) (w 0x1ee43ba47438f72 0x1cbe3d9872e8eeb 0x1a3b6c7b30ed9 0x1ecc0eb40078f66)) (q (w 0x1d4e3d9875283af 0x1bea37cc7990df1 0x1e6438246fb8f32 0x1c663cc87188e0b) (w 0x1d92392c7990e49 0x1e643b747658f32 0x1e0e3cc87828edf 0x1e5a3c6c7990f19))))) (q (q (q (q (w 0x1e6437747978f32 0x1dce3cc87728ddf 0x1cca3aec75f0eb9 0x1d7c38d47338ebe) (w 0x1cfe3af873e8e37 0x1d5a383c75f0e0d 0x1d7c39347578ebe 0x7be32881ee8e4f)) (q (w 0x21ba3afc927055d 0x18cc43547998732 0x1e7e32e88648f3b 0x26fa3d0c6270501) (w 0x164c2af47a382aa 0x5542a747a78d26 0x55445c827c8f67 0x97c12e89048f73))) (q (q (w 0xa0c13f81530f77 0x261401081788f7b 0x19842bf47bf8522 0x184a432c19f0f83) (w 0x1a82435c5ad0816 0x249e2df886f83f6 0x285a4dfc25b04fd 0x201a526c2410b2a)) (q (w 0xd8c3744a4f86c2 0x294622f84630846 0xcc2529c33d1091 0x5a41484a558482) (w 0x2966328826914af 0x296e46f819d001d 0x9f2493c9270d39 0xcd42284a5d82aa)))) (q (q (q (w 0x27a43118a5c94bf 0x3b451c82b494c3 0x171435a4a398cc6 0x298e31f86650b06) (w 0x47a532c02b0519 0x187c3464a679496 0x10744814a698a96 0xfec1c64a6b883e)) (q (w 0x29be1fb852094db 0x1894145814d0a99 0x29c6221843d017a 0x22f2539c8e504fd) (w 0x22f635186a103e6 0x241253ac96b0d21 0x1b2a53bc1830312 0x17143024a798cea))) (q (q (w 0x29f60be81b894f7 0x1d56376875505e1 0x237253fc1870ad9 0xfdc1ca4a8189ba) (w 0x19b42454a8387e2 0x150c356862a950b 0x2a1e063800e8d5b 0x11c2544c0ab01e5)) (q (w 0x61c4e94a8b8c82 0x14844568608951b 0x2a3e1358a00915b 0xcca548c29d0379) (w 0x24b42454a93847a 0x141421689168917 0x38c05d49178cee 0x31c07b826d085e)))))) (q (q (q (q (q (w 0x1dcc3d585a8925b 0x2a5e13182a0952b 0xb3a54cc0bd0881 0x127c21e4a9b81e6) (w 0x127c26e851c953b 0x2a862868a78953f 0x196c53c4aa38cb6 0x2a9e24e88da954b)) (q (w 0x1b42554c6290541 0x1a82555c5c50a1a 0x1e1c2594aad8cf2 0x136435b4aaf8e9e) (w 0x2ace26986a49563 0x113255ac1870add 0x2ade32884d301a2 0x113255cc3bd0d41))) (q (q (w 0x151c3044abb81a6 0x188c14f4abd837e 0x2b060c282a2957f 0x252561c47d08dd) (w 0x2b1e03f8ac580e2 0x180a564c47d08d9 0x171c3014acb87a2 0x2b3e2ca8548959b)) (q (w 0x181a568c66713d1 0x2b562e28ad387f6 0xd5256bc4a71275 0x47c22883bb0052) (w 0x18aa56cc65701a2 0x19ac3484adb84c2 0x2b7e32d86d095bb 0x292c149864915b1)))) (q (q (q (w 0x60c2b64ae1823e 0x81c35a4ae38b96 0x81c35c4ae5840a 0x9a415f4ae7840a) (w 0x2472574c28b0526 0x1e942d34aeb867a 0x2bbe0f38aed8e9e 0x8141018abf15c9)) (q (w 0x2bc600d854e957f 0x169a3bfc74f0efd 0xc6c4fa4af383ce 0x2bd636988fe93eb) (w 0x2a9257bc31f14f1 0x1d0c3a24af98da6 0x189c2b742c98592 0x2bf6072800e95f7))) (q (q (w 0x80c1524aff81da 0x81414f4b01840a 0x2c160f286929607 0x2c1e2d083431239) (w 0x15ba584c2e515b9 0x80c4e94b0b807a 0x14dc2a549d3840e 0xf2c1e8856a961b)) (q (w 0x2c2e01d8b0a961f 0xc7c32d850d0d95 0xc0c14f4b118cea 0x2c562ef861a9627) (w 0x2bc258bc5370a91 0xeac2a74af182ae 0x3ac15c4b19874e 0xe2a58ec6631637))))) (q (q (q (q (w 0x190c3504b1f879a 0xeac5774b218526 0x2c961e987ac9647 0x19bc35b4b2795e6) (w 0x1522595c3071653 0x19445904b2d8756 0x2cbe29b8b0a9643 0xcba598c42708a1)) (q (w 0x1b4c5504b3385c2 0x164c34e4aa18cb6 0x2cde2d1854e966b 0x138c28f83c90d65) (w 0x168c0f2868e9673 0x2cf6183832e9677 0x2cfe34285430c55 0x3a5a0c9730d1d))) (q (q (w 0x1a2c2a74b43805e 0x2d1e38b80f2968b 0x2cee2d189131675 0x6ea5a4c4390c55) (w 0x79c5824b4b8032 0x1b442ef86e0960b 0x6a415c4b4d8d96 0x2d461f6851e969f)) (q (w 0x2d4e21380d108a1 0x1ada533ca6715d1 0x13642364b558606 0x2d660a6854e96af) (w 0x2d6e1d083a51239 0x17625abc35916ad 0x138c35b4b5d8f62 0x2d8633786b496bf)))) (q (q (q (w 0x227a5b1c5e511fd 0x2d9632882fb0b66 0x2d9e04284090135 0xfa24b2c5c512c9) (w 0x21420485e106e2 0x1b4c4444b698a16 0x217a5b5c6511113 0x16925b6c3a1074a)) (q (w 0x7b45b7c7730f56 0x2dce3db85d896e3 0xab636882ad08e9 0x1a425bac5930c39) (w 0xb9459e4b778cd2 0x8ac1198748967b 0x2dee186833096f3 0x2df62f181a50af5))) (q (q (w 0x2b825bfc6d316c9 0x1d641894b8181a2 0x2e1631f86d09707 0x2d945c3c8d30d95) (w 0x11d25c4c6750da6 0x2cac4584b8b884e 0x2e3e20e843c971b 0x15ba5c8c6790d49)) (q (w 0x61c29b8a8d079a 0x15e411081de9727 0x16cc31f86790afe 0x26a5cac6a30d42) (w 0xedc1aa4b9780da 0x32c5ccc44d089e 0x19e434f4b9b8016 0x23fc1118a48973b)))))))) (q (q (q (q (q (q (q (w 0x16025b2cb65154a 0x16cc34f4b9f8bc6 0xe225d0c1df1212 0x6f25d1c44f066a) (w 0x18fc2bc4ba58302 0xc845204ba78d8e 0x138c26e87729753 0x138c26e87769757)) (q (w 0x2a7620e8a9c975b 0xad25d7c0eb1125 0x17743024bb182fa 0x2ed62ca86089767) (w 0x1b425dbc49d0a39 0xf5c2094bb987c2 0xfe61fc85209777 0xa425dec3fd0a3d))) (q (q (w 0xd6423a4bbf8c86 0x19142bf4bc181aa 0x129c40d4bc388ea 0x129c2ca891c978b) (w 0x2f26065800e978f 0xcca5e5c6690d19 0xc2c4394bcd85da 0x2f3e170869290e7)) (q (w 0x17ca532ca65051d 0x2a9447f8bd18446 0x11b406a82a497a7 0x2f5e217800e97ab) (w 0x25025ecc269175d 0x1cc08f49418bca 0x16c4267887a97b7 0x924041809a97bb)))) (q (q (q (w 0x179c19086c897bf 0x27de18d89f697c3 0x2f8e0688975051d 0x147a5f2c07f0129) (w 0x20525f3c3850796 0x2f9a5f4c7f70576 0x2c041984be787da 0x2fb6068829297d7)) (q (w 0x15225f7c9d30661 0xd525f8c3390b42 0x14dc5874bf38772 0x2fde587851e97eb) (w 0xa7a5fcc7650f55 0xa8a5fdc3090316 0xf142b54bfd831e 0x2fde5fb8bff8792))) (q (q (w 0xcca600c7af0bb5 0x6641584237846e 0x3016281846a9807 0x1a3a603c1eb02bd) (w 0x1c3c06d4c0985d6 0x3640c94c0b800e 0x303e2ca8604981b 0x1a72608c65d1329)) (q (w 0x90450b4c138db2 0x305e26c845c982b 0x2d0260cc5ab0d39 0x307619e8c1b8b2a) (w 0xe2260fc3d706f1 0x10c5064c21867a 0x308e2c98548941b 0x147a612c1a3055d))))) (q (q (q (q (w 0x10043044c2787f6 0x11bc1ef837a9853 0xd742b54c2b88e2 0xd841c24c2d8b92) (w 0x30c6038809e985f 0x1562619c5b90d49 0x29c261ac5af02e2 0x129c4404a71867a)) (q (w 0x30e629d8558986f 0x30ee1f687070729 0x3a50fc223143d 0x30fe0708c3d81ce) (w 0x1822620c42708e1 0x5f41574c4387f6 0x311e2e686b2988b 0xf52624c1eb15d9))) (q (q (w 0x17341ad83cf879e 0x57c396877687ab 0x313619a84489897 0x1b343658a1f1289) (w 0xcf42a64c4f91a6 0x1d2e23b874a98a3 0x2872629c4c50d45 0x3b46204c55819a)) (q (w 0x315e12086069883 0x2a1a62cc33d0885 0x4ac08b4a87819a 0x136c28e4125824a) (w 0x2c14199412b8942 0x121421f4c5b85da 0xc0c44e4c5d8902 0x14ec3254c5f8b8a)))) (q (q (q (w 0x29861758a6098c3 0x1132631c6670c55 0x2d0a632c449005a 0x1144145828f04da) (w 0x25364a686b498cf 0x4ea634c5e70d99 0x31b63668c6b844a 0x1b1a637c4110a61)) (q (w 0x2b6a638c6590bbe 0x13f43664c73858e 0x114263bc5e518eb 0x143c3664c798aaa) (w 0x193c5594c7b8bca 0x31f633a88e89567 0x11c263fc64f1479 0x113a640c46f07be))) (q (q (w 0xcc2227c44d076e 0x199c4504c838476 0x11ac027846e990b 0x32260748474990f) (w 0x14ba645c5ab0ab1 0x16c41aa4c8d828e 0x2f443654c8f8b56 0x13846424bd18d8e)) (q (w 0x324e05e827e9923 0x306264ac37308e9 0x171c44e4c198c9a 0x2e762d58b9c992f) (w 0x170264cc2170c31 0x14ec2ae4c9b83fa 0x238627888e0993b 0xcb2504c64d1411)))))) (q (q (q (q (q (w 0x19ec24d4c9f8616 0xf6c3664ca189e6 0xbb44a44ca387b2 0x329618582a09293) (w 0xffc3034ca784b6 0x7ec2e04ca98482 0x32b62168c869957 0x9f2657c23d0c0d)) (q (w 0x1cc04f4cb185d6 0xbf44574cb3881e 0x19d417e8a08996b 0x2d963698b64996f) (w 0x163265cc5e90c29 0x179430d4cbb835e 0x32fe1bd846a997b 0x11ba660c4a70879))) (q (q (w 0x50452a4cc3885a 0x331e2c98608998b 0xc7c15c4cc98d4a 0x333636c88ae9997) (w 0x1a72667c6630571 0x193433a85ab0da6 0x334e10685da99a3 0x11224cfc65d133d)) (q (w 0x21ea66ac4c50c9e 0xad266bc4c50daa 0x8a41964cd9833e 0x337624e86a499b7) (w 0x337e13486550521 0x338632e85c51329 0x65a5b1c4fd16c5 0x51c09d4ce38e72)))) (q (q (q (w 0x100c3c1873c99cb 0x332e32e8cca8f07 0x337a673c2bb051d 0x332a674c2bb02d6) (w 0x15ac0be85c5121a 0xbac197490d8ade 0xe5c202894099d7 0xc6454749418dae)) (q (w 0x2a3e0ef894512ea 0x2f5a676c24f0492 0x197c236846f06ee 0xc14051890497af) (w 0x33be14f8bfb0546 0xac2678c21b0be9 0x106c2304cf38cc2 0x33de32c857899eb))) (q (q (w 0x33e61d584810729 0x1602490c6611241 0x22c267dc5df0cb2 0x5da67ec30f0622) (w 0x8340c84cff805e 0x2192680c56b0ade 0xbdc5c84d038a76 0x3043794d0583be)) (q (w 0x129c4bc4d07817e 0x10ac06586f49a13 0x12e421688e09a17 0x30464698c1091c3) (w 0x1a740fd82d103bd 0x1bcc67c4d0d8d42 0x1a4413f868f0032 0x1eec13f4d0f84fa))))) (q (q (q (q (w 0x196c2168c048f77 0x34461778690980b 0x302a689c37d0a35 0xa0c12d825f003a) (w 0x157a68ac43b04fe 0x161c6814d178b76 0x36456081609a07 0x1d243a286ef0e5a)) (q (w 0x346e0f586929a33 0x347611283e70be5 0x347e1778d1b04f9 0x364151803f08c1) (w 0x195c0698a569a43 0x22d607688b494af 0x27da468c2bb11a1 0xc6c15749f78cc2))) (q (q (w 0x1b4426c845e9a47 0x27860d289e09a4b 0xa4244cc89908bd 0x5c44c44d278c92) (w 0x2a8e1818aa29a53 0x34ae2ef86591329 0x164c696c2e10d49 0x14843048333093a)) (q (w 0x90420081411a5f 0x34ce1d483849a63 0x21a269ac13f0661 0x13643664d378616) (w 0xee41a94d398b8a 0x34f632084749a77 0x19042374d3f8da2 0x199c27086b29a83)))) (q (q (q (w 0x35162d2868e9a87 0x176a5cfc19b173d 0xf841bc4d4791ee 0x352e432857b1a93) (w 0x16fa46dc2e111b5 0x1a826a6c3bf03fa 0x35461708d4f89a6 0x264a6a9c64108a1)) (q (w 0x19d46a74993817a 0x35563278d509a9f 0x4ea6abc66d0c55 0x188448a4d5981ce) (w 0x27826adcb39078a 0xe8c30449e18cc2 0x9bc5004d5d8756 0x357e1f5851e9403))) (q (q (w 0xd4a553c2e1154d 0x177c6084d61805e 0x16cc3514d638b66 0x16c4205861c9acb) (w 0x193c23b8a3c9acf 0x19943654a3d884e 0x2cc41fd88fc9ad3 0x326e1df8c9a9ad7)) (q (w 0x2962695c6d31a55 0x195c5a94a598576 0x2e763268b9c96a7 0x2aea620c6631881) (w 0x198c45a4abb8cae 0x32de3698cb6916b 0x1e625cfc589173d 0x195c5cd4799897a))))))) (q (q (q (q (q (q (w 0x2c1e2558b069737 0x2f8a5c4c65d1711 0x196c5e94be38cae 0x319e32b8c6697a7) (w 0x2e82531c63714c5 0x78c59d4ba18ca2 0xab632d82ac9677 0x313a1eac4e707a9)) (q (w 0x19645a64c4f8cba 0x19c0048068969b 0x9540ec825680cf 0x105c1cb841480d3) (w 0x15f431c858084ab 0x10562158b9a84af 0x2db220bc3a316b5 0xfbc1ea457d8956))) (q (q (w 0x160632d8b6487ab 0xe525adc155112d 0x24da5b2c49f094a 0x133465a4b6d8a6e) (w 0x2c843208c789737 0xbf426986a10d46 0xbc5f94c7981a2 0x2c84351864108a2)) (q (w 0x134c06882fd1176 0x2a9c3d94d6d8c9e 0x47a553c7b9129e 0x35be3518d4d9a9a) (w 0xb0c0518b0b1209 0x6e4140827d040a 0x61c12d891b0546 0x6e40f2827c9ae3)))) (q (q (q (w 0x35c60c3825b1ae2 0xa026b9c9d30371 0x6ec12d8d710026 0x35c60aa8537030e) (w 0x23fa6bac15d0501 0x1b5c6374d778daa 0x35e60c382a298df 0x35ee33b84c11175)) (q (w 0x1a8a6bec53d0c95 0xfac1c54d7f8772 0x360e1db8d609b03 0x2bda6c2c4790a5d) (w 0xb1414f4af78cba 0x25c42b64d878586 0x3626103820512e3 0x14dc6c5c3610ad5))) (q (q (w 0xe1420c8a5e9b1b 0x19743254d8f88ba 0x189421f4d918cea 0x365601b81909b27) (w 0x365e3a8879109d5 0x189419c85970a91 0x366e0698bc89b33 0x367632d842d08e9)) (q (w 0x367e06b82630545 0x3686255895b0879 0x30a6d1c20d0bb9 0xe2a6d2c6e30dfe) (w 0x369e1ad892b078e 0x58a6d4c1e302c5 0x1aec3254dab8e52 0x17b436846bb8d7a))))) (q (q (q (q (w 0x165448989e88d7b 0x19644e685829227 0x15240f585a6939b 0x146a6d6c6250a9a) (w 0x3646d24daf894e 0xcfc5354db181ae 0x1a2c2cd843f0886 0x36d626686a49b67)) (q (w 0x36de32d84f908e9 0x36e620584cb0a61 0x36ee101820d0c0d 0x33526dec621188d) (w 0x79c54a4dbf88ee 0x10926e0c6030c0e 0x9a46734425890a 0x370e176869099cf))) (q (q (w 0xa8414f803b01b9 0xea42cc88b09b8b 0x1aca6e3c54d0a96 0x1ad26e4c66d09ca) (w 0x139c4584dcb90e2 0x101c1ce4dcd89ca 0x1b5457b4dcf881a 0x147c1d1851c9ba3)) (q (w 0x37561f688b09ba7 0x375e377873d0325 0x15ea6ecc3650add 0x376e29d819f0b0e) (w 0x1cc26eecd070729 0x37860b08ddf8dde 0x378e3a287390321 0xe726f2c53718a1)))) (q (q (q (w 0x379e26a84c18982 0xcbc199830516f1 0xfb41ad83849bd3 0x37b60c389f89bd7) (w 0x10bc33180e508dd 0x35fe1db8d7e9bdf 0x1f8a6f8c1550501 0x18d42c985950abe)) (q (w 0x190c4754df38c8e 0x28ee51d87e691d7 0x37d60fe81fb023d 0x12b63a787870959) (w 0x9f413f80191bc1 0x1acc1e386029bc3 0x9ec2a74df78b9a 0x15c26fcc33d0882))) (q (q (w 0x1dd41b1818d0ba6 0x22c41ca87771a0e 0x139c1ad845c831b 0xd8c68387789bf7) (w 0x75c5c14dfd86c2 0x37fe0ad827c9707 0x3692700c2bb12bd 0x136c3bb4e038146)) (q (w 0x81c2ec4e0589be 0x382646986d09c0f 0x3362705c3371205 0xaec52b4cd98cc2) (w 0x195c069845094af 0x27ae0be89ea9c1b 0x10fa707c6611bb5 0x1141bc4e11894e)))))) (q (q (q (q (q (w 0x385637687609c27 0x322270bc5850af5 0xde42c14c8986ee 0x386e2b2829e9c33) (w 0x6f270ec187053d 0x96c70e4e1f830e 0x38862ce88b09c3b 0x1b22711c4811161)) (q (w 0xd643724e258cb2 0x33fc2ab46e58572 0x1dd43154cff8ab2 0x38a6054862a9c4f) (w 0x117a715c6af0c55 0x18a46494e2d81ae 0x38be60584609927 0xa7a718c4c70a61))) (q (q (w 0x109c6df4e33931a 0x193c2138c649b7f 0x7a43a04c65898a 0xba46ff4e358e6e) (w 0x362a71ccde31c6f 0x280c2284e3b8c3e 0x38f613d84429407 0x38fe1ae8bff0709)) (q (w 0xa92720c2690561 0x3545054e4388b6 0x391e00c815e9c8b 0x39260f481ed0a95) (w 0xf4a725c2111161 0x29da726c2e305d2 0x11b2727c25d04be 0x2bec4794e5181d6)))) (q (q (q (w 0x1bcc3b84e53830e 0x395e17688b09cab 0xcf45b64e5985ca 0x229e37388a69cb7) (w 0x27f61b680d913f9 0x1d1272ec187140d 0x128c3464e5f8e5a 0x2bec14f4e618cd2)) (q (w 0x18f41464afb830e 0x13647194e638c5a 0x399e05f8c0a9ccb 0xc2c7298e431c65) (w 0x255c2ed4e43830e 0x39ae0a6827c9cd3 0x2c32736c5cb1161 0x39c62ca8e6f82aa))) (q (q (w 0x325a739c6670d1d 0x138435b4e758616 0x12844ee4e778616 0x39ee0a682829cf3) (w 0x39f61fd84e10a35 0x39fe2cc85971161 0x1102025c04b06f5 0x5342af4e81867a)) (q (w 0x3a1601581769d07 0x1522743c4a10a35 0x10fa744c54d180e 0x3a2e19b833f14d6) (w 0xa7a746c25d04f9 0x17443594e8f84c2 0x11dc2964e9189c6 0x2cbc3774e9389f6))))) (q (q (q (q (w 0x3a4e2638e929d2b 0xcf474bc4a3171d 0x1084272845c9d33 0x1bbc5bc4e9b86c2) (w 0x54411981be9d3b 0x1dfe3bf84029d3f 0x10ac13880e1118d 0x55c1a3854c918f)) (q (w 0x6241b68a349d43 0xe341d385209d47 0x2cb42904ea587e6 0x2d82753c3f30672) (w 0x17ec44e4ea9860e 0x3ab6131862a9d57 0x3abe3a281850dd1 0x1822621c23d1885))) (q (q (w 0x8f41964eb1847a 0x19a4240868c9d67 0x19ac173868e9d6b 0x3ae62a3827c9d6f) (w 0x22c275dc2bb056d 0x4c3744ebd83ca 0x3b0602783789d7f 0x252761c33d159d)) (q (w 0x14dc7614ec5825a 0x3b1e11c832c9d87 0x79c3014ec985da 0x12c2766c6071d97) (w 0x139c767c7530f16 0x3b4e19c83849da3 0x148276ac3a71d9d 0xb2c07a4ed7894a)))) (q (q (q (w 0x3b663a087368597 0x166c34683a30c05 0xf1c1e583849db7 0x3b7e07589b69dbb) (w 0x3b7a76cced90325 0xc1c3a44edf8cc6 0x278c4344ee1861a 0x2cbc67a49e38b8e)) (q (w 0x36400a86e89dc7 0x3b966cf81b9037a 0x1bca773c41b1b41 0x53c7704ee9867e) (w 0x8ec02e832d037e 0x3bb61e683949dd7 0x215a4d6c0cf1359 0x187c2b64eef90c2))) (q (q (w 0x3bce2e389c91de3 0xe2a77ac1871b3d 0x136472e4ef780ba 0x37562508dd49df3) (w 0x148277dc4a7129d 0x22c277ec4a907e6 0x12a41fc4eff89b6 0x8bc184833087f3)) (q (w 0x3c0e06c86e89e03 0x27f2782c3050e89 0x8442b64f07831e 0x6246ec456d8412) (w 0x3c2e2868b4c9e13 0xcb448d81b104f9 0x1c3874f0d84b6 0x1e8449b4f0f9b8a))))))))) (q (q (q (q (q (q (q (q (w 0x110a3d0c155067a 0x7b43044f11867e 0x224619e88909e27 0x369278ac37f0879) (w 0x320a78bc41f00b2 0x11423a4c838282 0x3c6e06086e89e33 0x3c761e883c70c0d)) (q (w 0x117478fc03d1c05 0x6fa790c41b10ba 0x3742791c01302ae 0x740df4dd18a02) (w 0x3c9e1e584609e4b 0x2e3a794c6d514f1 0xd467a4f2b8902 0x3cb60c4836d037a))) (q (q (w 0x4ec024821f0359 0xd0c596843c9e5f 0x3cc6241862a965b 0x3b8a799c3cd1129) (w 0x196447f4ee386da 0xe4c2584f358bbe 0x3ce620d8e809e6f 0x1b3279dc50118dd)) (q (w 0x140479ec31f0dae 0x3cfe40d88550bbe 0x2d827a0c31f1a55 0x3b842738f439c0e) (w 0x1d127a3c7451e8b 0x1ad23d8c7b11e86 0xe547038b2d0c3e 0x2cb43a84f438f6e)))) (q (q (q (w 0x176416787af0c4e 0xf4c0798b610cde 0x2dda079cf430e36 0x3cc6cb4f438946) (w 0xbf42668a6681e7 0x3d260a38a678ca2 0x10f27a5c5a30d1d 0x2d941ca8f4d8686)) (q (w 0x367c4814f4f8de6 0x80c0cb4f51830e 0x6ea7a9c1bb037e 0x1e1c2584f55807e) (w 0x2e6e36c8b9a9eaf 0x3d66424884110a6 0x205440c8cb71039 0x35163358d449eb7))) (q (q (w 0x128c3a788b10f4a 0x3d7e335868e9ebb 0x58c0de81d1032d 0x3d5a7b0cf531b52) (w 0x35127abc74f1eba 0xea421e4d4585ca 0x3d9618586b49ec7 0x3d827b3c6730c55)) (q (w 0x1b9c37787370e62 0x3dae19b83949ed3 0x106c23083cb09ca 0x6ec6d481bc9edb) (w 0x22541e688b09edf 0x99e37782669ee3 0xe527b9c1471b09 0x139427386671dce))))) (q (q (q (q (w 0xba40ad82829eeb 0x1ae42418eec9eef 0x3bb63778ee10d6e 0x225442d82111ee1) (w 0x3d2e1768f4a9ee3 0x1fa463ec6d518f9 0x3de63ec87e10fd6 0x26527bdcdd10fb5)) (q (w 0x3df632c85ed0642 0x3b562208ed5087d 0x20227bfc6d910a5 0x1ce47b04f81995e) (w 0x3e0e3a787770e52 0x3dba7c2c4f30739 0x3d827c3c62b0536 0x14e43bc87290e7e))) (q (q (w 0x18ac2418f829f13 0x3e0e7b480ad1f12 0x1de439884831f0d 0x35c37986ef072a) (w 0xd6c1bf83611f06 0x3e0e01e83a70836 0x36a7c3c6751831 0xcfc7c14f8b8de2)) (q (w 0x3e0e20d845d10ba 0x128c45882e51ead 0x3d7e1728f5e9eaf 0x35163c28d450e81) (w 0x3d5c1b38f530e6e 0x6ec1018233047a 0xe9c00b801d037e 0xcfc1ad89029f1b)))) (q (q (q (w 0x10fc7c184409f1f 0x3bb279ccf390836 0x60c4584eed8de6 0x338c3a24f8386ce) (w 0x3e4636988ba99c7 0x3c927c9c2c70c55 0x289c4734f25802e 0x6a42bf4a279de6)) (q (w 0x19945aa82b29de7 0x164c5ac4b558c6e 0x2d2a590c6a31642 0x640df4b4b8026) (w 0x255c7034b598026 0x3c845ac823d0466 0x1ae471983cd041a 0x106c22e8e430616))) (q (q (w 0x3e2c5bc4f959656 0xf40518b591f17 0x28c5958f951816 0x106c22e803d1e72) (w 0xfac1c64f9590ba 0x23a636a88e89f2f 0x3d6417e86d91641 0x20f2590c84110a6)) (q (w 0x2c8417e88a316d6 0x52c79d4b218ca2 0x1f843f587c30fce 0x3c845ac823b047a) (w 0x3cee79c8f95093a 0x3d6633a8f910fcd 0x1fa411e8f918fd6 0xf141e686029f33)))))) (q (q (q (q (q (w 0x3e7601e8c0a9f37 0x3e7e42e841b08ba 0x10f422e801b1e3d 0x3ce47d0c41b10ba) (w 0x53c17482829f47 0x6fc192898c9f4b 0x5c00e82810506 0x399e0608e669f4f)) (q (w 0x3e941d38fa71dd9 0xba464f4eed8882 0x1ba4377874516f2 0x3ea633683949f4f) (w 0x3eae35c86b7079a 0x3eaa7d6c1e7037d 0x3ebe115832507a6 0x1ae433683cd1d9d))) (q (q (w 0x65c0de4fb18d6e 0x1d1439c837f06c2 0x2cac7d78fb1061a 0x3e3c18788dc9f5f) (w 0x225c0aa814f0ac2 0x117401e825b01ae 0x10fc22083a710ba 0x37f46ab48dd8836)) (q (w 0x106c19e83371f1e 0x5fc7d34d57817e 0x117401e8b2b1262 0x2fc060885d0836) (w 0xcf47b44fa79f2a 0x7b42d34f698036 0x3ec60aa87a30506 0x237644b815311b9)))) (q (q (q (w 0x3d4a7d9c5cf0d71 0x2a9a7dac37f06c2 0x53c2b04fb7867a 0x3eba7dcc15504b6) (w 0xe9c42e845d007a 0x9fc20d843f0882 0x128c1738f709f5f 0x3e7c12f827f1f5e)) (q (w 0xe9c22e8153029e 0x3dc620d843f0882 0x3bb6140825f1dd9 0x217422e803d1ee2) (w 0xf4733841b087e 0x3dc642e841b08ba 0x3e547b88fa711b9 0x3e9e03f80529ee3))) (q (q (w 0x3ebe33782c30d6d 0x6f4770820d0d71 0x1dcc458837f15ce 0xd6c7d784a5093e) (w 0x53c7cf825f04fe 0x10fc220845d02a6 0xf421f8eed0836 0x399c42e841b08ba)) (q (w 0x217420d845d007a 0x17642528e7c9ddb 0x1ae47d5817f079a 0x1edc1858e1d1236) (w 0x3e5477688dd1a0e 0x217420d845d007a 0x3e1c40c48dd9ee2 0x1e7a776c81d12b2))))) (q (q (q (q (w 0x212442188451ac6 0xbdc451883c8f3f 0x193452385ab10a6 0x1e7e19a8eed0f3e) (w 0x16142ef853b19ed 0x20e46e888489ac7 0x54c6054eed902a 0x3e2c0df4f71807a)) (q (w 0xa0412e8f9d002e 0x1174220803d1ee2 0x20f27b8c85d0836 0x18243cf88530daa) (w 0x164c2d5836106fa 0x1274776864d0abe 0x120c3158535066a 0x3cfc428479f8836))) (q (q (w 0xdf442681bd1b76 0x1e7c41f836106fe 0x8041758155029a 0xd6c3a7479f8456) (w 0x3cfe1d384b10f0e 0x18ac3a283610ee9 0xbac79f84830f3e 0x53c0aa841b05c6)) (q (w 0xd843b9877a8f3f 0x1a243158f8786b6 0x3d9a7c5c3a71e7e 0x3d9e1ad8f870ee6) (w 0x97c140879f04fd 0x10fc22080d51ee2 0x3ce442e841b08ba 0x197415c479f91ba)))) (q (q (q (w 0x3e561d585a89ee3 0x3e7e25584a30eed 0x20f27ddc2f71411 0xb9c7464fbd899a) (w 0xd841bf8f689d1b 0x3cde1c78f369ed3 0x117401e8e670f3d 0x1e0a7dfc85d0836)) (q (w 0x3d4c11d823d0746 0x4c00c8b59071a 0xd847b4843d1e42 0x302a3c1c41b06b6) (w 0x117401e8fc18146 0x1e7c05187829f87 0x217420d845d007a 0x1cfc0cb47839f7e))) (q (q (w 0x1e7e1ad8361072a 0xe9c7c7877b1e61 0x225c21f844102aa 0x3cc61b0841b04b6) (w 0x246c7dfc1b30719 0x1df425883050746 0x5546fe862b0906 0x10ec3c7825b0836)) (q (w 0x6e40bf87449f8b 0x5fc10582129f8f 0x19c468c8b790612 0x10f431583371f1e) (w 0x175c7988fc51bfa 0x1bbc20d835b06c2 0x55412d86f30f6e 0x61c67745d7829e))))))) (q (q (q (q (q (q (w 0x120c163877c8ce3 0x3040a98896858f 0x3f243778f309f93 0xcb41bf8a909e63) (w 0x9ec7e2823d087a 0x3f24379841b0bae 0x175e06b80d91e62 0xba41718b791f8d)) (q (w 0xe52548c25b04fa 0x3d0c7cf86931ec6 0x106c548827b0bae 0x3f2437786e90de6) (w 0xd6c06b80d91e62 0x3cc60d9891a8baf 0x290a7b1c3a90d25 0x212442288430a02))) (q (q (w 0x3f1e311868c9f8b 0x11742eb8f211e71 0x23743c1885d0836 0x6c79d843c9f97) (w 0x11742eb8f391f96 0x106c3c188dd10ba 0x9d41718f668baf 0x6fc28d849f1a2a)) (q (w 0xf41bf837d066e 0x2d923c1c41b08ba 0x10f479dc4411a0e 0xd6c42e803d0f06) (w 0x34523c1c41b08ba 0xf41be851f0656 0xd6c01e841b1e76 0x344e689843c9e77)))) (q (q (q (w 0x9fa79dc41b1e76 0x3e3c12f8f671f26 0x11047c9c41b1f0e 0x127c2528b651a0e) (w 0x1e0a7e5c35b0836 0x106c42e845d1e76 0x1e0c2538d128f07 0x175c46e841b08ba)) (q (w 0x202c66888088f07 0x3e6479dc80d100a 0x4c00c81bf047a 0x129c24e88dd1e42) (w 0x23763c18f390bae 0x1e0e46e87831f45 0x1bbc3748a911815 0x217420d845d007a))) (q (q (w 0x106c74080c1017e 0x147a46ec78302aa 0xa7454482cf0656 0x1e9438a8735032e) (w 0x2bbc5798b27078a 0x8f40f38203007a 0x6ec313861f0a6e 0x647918ea115e2)) (q (w 0x127c2528f210026 0x237479c87830bae 0x1c5620d845d10ba 0x1c5421e83471e41) (w 0x106c46e8f390f06 0x1c542538fa08e2b 0x175e46e8f390bae 0x16e432e88d314f1))))) (q (q (q (q (w 0x19d460c869d1032 0x1b4c41e47158c9a 0xd8c7c947358daa 0x2bda46ec4610f07) (w 0x2a2640a88450da6 0x2a2438a86d30fcd 0x127426c87e915df 0x291a790c41b087e)) (q (w 0x1b64523c2e11cf6 0x22ba73dc5ab199a 0x3a0a523c5ab148e 0x97c35282810c7e) (w 0x127468a80db05c2 0xe2a79cc64d066a 0x116c79c8f93806a 0x144c702870d11ba))) (q (q (w 0x214c2d58e7b1082 0xcd479088551092 0x110462e849d074e 0x2bba46ec41b087e) (w 0x3e3a73dc4d9093a 0x3eea790c33706c6 0x8a41f586190bce 0xec01a81bd0716)) (q (w 0x16ac33a845b1816 0x1cdc13c8fb49e73 0xd8c24386e70c56 0x3ce42308f211bfa) (w 0x3ef405f80c10836 0x136439a87e30e2a 0x3e8e79084609f33 0x3ce620d86d31e72)))) (q (q (q (w 0x3eee09d83e70da1 0x136c5448f390fcd 0x106c73d843d1f32 0x1fa405f80c109b2) (w 0x23763f585d711ba 0x1eac26f878d1e6d 0x3e9458c85a715da 0x106c21f87a318ba)) (q (w 0x2bdc4094a8982aa 0x3ce601c8f549cf7 0x3d5620d87351f6d 0x3a8c57b8f35102d) (w 0x2a9c1a18e050dd2 0x1f9c26c841b0da6 0x3cd605f80c11eaa 0x1fa27aac0350375))) (q (q (w 0x3cd62eb8a891e6a 0x14fc36c8a53154d 0x118401d8f5494a7 0x136c7a78aa79e72) (w 0x214c529884109be 0x30405f8f3510aa 0x106c46e81551512 0x3bac20148dd8bae)) (q (w 0x164553838b04f6 0x1d4468387811e42 0x2fc20d83950ee6 0xcbc11d81428807) (w 0x53c13d8ee1065a 0x100e19b84028f03 0x12743f086d91ee5 0x115421a8403087a)))))) (q (q (q (q (q (w 0x13942738ed509b2 0x106c46e85d709c2 0x8cc7a34a538fce 0x1e040be81b90456) (w 0x14ec33085850afe 0x1bbc426871d0f6e 0xd8437186f30dd2 0xe341c2805906b2)) (q (w 0x3b3c1d1885109c2 0x211c40d8403087a 0x3b5406080bf14a6 0x139c27284e10836) (w 0x3d32201c8dd0bae 0x2fc37983951632 0x5545448aa70182 0x237427284e70806))) (q (q (w 0x3b3a201c5d70836 0xe9c54a86090a26 0x10fc2208c5d1f4a 0x182246ec23d1e3a) (w 0x35747674a538752 0x35767bd87ea9513 0x39ee6ae8e7b1081 0x1f8476ac6d50fd5)) (q (w 0x2a2273dc4d91cf6 0x1fa2544cf1d0902 0x294c1ca4e7b9cf6 0xea454a4a539506) (w 0x9ec19985170c12 0x294c6838aa7029e 0x106c46e823d1e3a 0x9ec5534a5389b6)))) (q (q (q (w 0x2d9428a8d070666 0x8f478e8a53087a 0xcb2529c41b11ba 0x1ac41d48a9505d2) (w 0x8f478e8caf0c12 0x341c3c08aa69dd7 0xe841ca87730e4e 0x39ec21e84e51dd6)) (q (w 0x3c7446e8a531512 0x100c2eb841b047a 0x2376696827e8807 0xd1c67c825f0de5) (w 0x10fc22087a30502 0xf2c7174a5382aa 0x294c1a3825f1c5f 0x55420d84410502))) (q (q (w 0x120470284b094a7 0x1e3c19e843d1632 0x30405f8d070dd2 0x100c0aa8aa714a6) (w 0x1b8a201c5d70836 0x3cfc3c3846101ae 0x2c273dc3a70962 0x35c2304eeb81ae)) (q (w 0x381437487831e6b 0x31741d38e7b09c2 0x34847e4843f0882 0xe2a3c1c41b04b6) (w 0xf2c1e383051e62 0x121c3cd84eb0efa 0x19c43bc862b0f02 0x1bbc6838a91029e))))) (q (q (q (q (w 0x2fc371871d0dd2 0x106c12d8d210f06 0xb343be46719f92 0x246c2b887790c56) (w 0x19bc16742cd84b6 0x387435885708efb 0x19c42eb4781830e 0x177c71246718806)) (q (w 0x2d9419b843c9523 0x1ba433884df1c0a 0x175c3c180bf1a0e 0x106c12d8d211f92) (w 0x120425846718806 0x55420d894f1632 0x3d32258cd070f1e 0x12c426f8e0516ca))) (q (q (w 0x225c05f8d070dd2 0x3f24690867102aa 0x175c20d840304b6 0xe5478e85a48807) (w 0x1bcc11587a50963 0x54c7d287bd0dc6 0x19c613f825f0506 0x22c402c8b791749)) (q (w 0x8ac37647838ee6 0xec2d281bd0f4a 0xf442308caf006a 0x19c43c183cb078e) (w 0x9fc311825d0d1e 0x15c2338c2eb1f4a 0x1e440c184eb13ba 0x1ddc3a888b10eea)))) (q (q (q (w 0x15c40d9838a8f07 0x3e4c2304ba58ef2 0x19c273dc3cb078e 0x106c21f8c5d0956) (w 0x302c7da84608ce3 0x9e455386e70e6e 0x3cc605f80c10836 0x2a9c3748e2f1f3d)) (q (w 0x38be05f80c10836 0x106c13c8f31087a 0xea42584f318ce2 0x2de47a18d1f0d26) (w 0x12c63d682eb1612 0x37f479cc4870c55 0x30460584611e42 0x385a6fec41b017e))) (q (q (w 0x385e32c853b0bbe 0x37f63388f311bf9 0x3d8c20d8e7b1b2d 0x2a9c13d88811e86) (w 0x19c420d843b1bfa 0x1692798c5d70806 0xd8c02c87ab12ce 0x136c34983a90ee6)) (q (w 0x53c13d8f3109be 0x19c421d8dfd154e 0x259e20d85d70806 0x37f61e580db08c1) (w 0x341c00383950e1e 0x3cc605f80c10836 0x3cfe1b180590711 0x12ac115823d1eb9)))))))) (q (q (q (q (q (q (q (w 0xcb477084ea9e8f 0x1dcc3a887911e8e 0x1e462558481094e 0x1d640a18313065d) (w 0x3d1e3a481d70e4a 0x1a3c2d287750f51 0x3cfc7984f4d8c56 0x259c21e84810956)) (q (w 0x106c20185d70ce2 0x294c717894e8ce3 0x106c3388155154e 0x2e92338c4030bae) (w 0x35c1e383d10de6 0x3e2c31584610f06 0x12ac0a782e70d12 0x225c62e827f094e))) (q (q (w 0x34847e4843f0882 0x15c24b3c41b04b6 0x3b747cf4a53830e 0x259c05f86e90876) (w 0x3f2420d825b1a42 0x2e94258843c974b 0x259c05f8d070dde 0x34847e484030bae)) (q (w 0x12c6338841b04b6 0x5fc49282051235 0xb9c17786ef0e92 0x55444b827d017e) (w 0x96c7e48d210962 0x100e20d84030ce2 0x1184505837f1ec1 0x19c637980ad0963)))) (q (q (q (w 0x3d4a4b3cd850fc1 0xe9c6cb447388e6 0x38be11e8a88974b 0x210238ac7150fd5) (w 0x32bc38a87351efe 0xf1c1e887e91dda 0x3b4424e84d9174a 0x11041d385d718ba)) (q (w 0x118238ac41b087e 0x2e9602c8f6f0076 0x39ec3b9873106c6 0xc7c5154ed18002) (w 0x3cec33a865d1b82 0x34ba776c80d1002 0x1fac5778675047a 0x1294776865115df))) (q (q (w 0x10fc24e85130a2a 0x136c26f84d90836 0x175c38a84e10fd2 0x1cf425847158806) (w 0x1182258c0a30e62 0x6c20d8c0b1ed2 0x3b443b984b11a5f 0x12c620d801b066e)) (q (w 0x8f42588a890879 0x3cee31f85569ddb 0x3d3e27284e70961 0xb84199823b0f85) (w 0x3614666813f0292 0x115421a87e30fce 0x1f8420d843d093a 0x1b643f34d8589b2))))) (q (q (q (q (w 0x3de47a78d850fc2 0x139c272841b1dda 0x100c2eb87e91ef2 0x12c421e4d858e2a) (w 0x17144048caf0a26 0xc7c57b86d10da6 0x203440086750cba 0x138426f84d90836)) (q (w 0x137c2584eed89b6 0x14545774f4f89b6 0x3d3c21e849d0a26 0x194427084d90836) (w 0x1c546c287e91dda 0x35da38ac4030bae 0x2424577c6590bda 0x7ec7e28c191096))) (q (q (w 0x194433a86a10d3a 0x20e460c883c9b0b 0x361633a87351b0a 0x16ac776c5850aad) (w 0x213c429853b1e9f 0x36163288d851092 0x294c6c2823d1e39 0x365c26c83cb07a2)) (q (w 0x2a5e06b8a969b0b 0x8cc11e8f4516f1 0x1bcc00e8017037e 0x3b443b983950f6a) (w 0xc2c7218a9709ce 0x2a5a6c2c3351b0a 0x3ba4715c2631c56 0x6ea774c41b0ef6)))) (q (q (q (w 0x367c379801d002e 0x3d540c38ee89eab 0x31746c287d89dd3 0x10fc22083a7093a) (w 0x32bc4284d858836 0x36166c287e89ebb 0x3d8611e8b591b49 0x21427b4c0130719)) (q (w 0xe47b74f7b9c2e 0x1b9c06c818508c2 0x100c3ec4f6f8e56 0x6fc2c98e829eff) (w 0x214a741c23d0c12 0x212429d8e831e9e 0x2dfc5214f4f909e 0x14ec7418735107a))) (q (q (w 0x3d3c63e88391076 0x116c1be8a0b06fe 0xcd432884d90836 0x189c58986cc98fb) (w 0x61c529856f0b8a 0x3d3e6d884609d07 0x100c2eb841b18fa 0x100c38a8d850036)) (q (w 0x2c8263ecf7f0bae 0x10f424e80bd1c5e 0x1c5463e8d850836 0x2c867bf85d70806) (w 0x3db415281850de5 0x6c6d8830b152e 0x2d64119874098fb 0x3d842ec8da50f5e)))))) (q (q (q (q (q (w 0x372c130818502fe 0x38be18582a1054a 0x1d543918143065d 0x1dd4315866f03ae) (w 0x8cc11d829b0f62 0x645ac81bb0456 0x3647b08db10026 0xc2c54b8e431c5e)) (q (w 0x1ec66c2841b09ce 0x1c543d88b210fd1 0x3bb23d8c5d70806 0xe8c1c24b218a76) (w 0x1ec2776cecf1b0b 0x2d2c6d24f618d06 0x3dfe00d8da49edb 0x3647d14f8b8806))) (q (q (w 0x1a0c38a841b1f16 0x3e2e2eb8f6109b6 0x30a7ccc36114a5 0x3d9a7d1cd9f1696) (w 0x2a5c2308305066e 0x106c7c580d7014e 0x136c27086830e2a 0x18aa7c5c5d71ec2)) (q (w 0x2de433983310532 0x37a47d18fb598e6 0x2d943b987070ef6 0x3e2c21e8515094a) (w 0x136c26f84030836 0x1a0c38a8f6109c2 0x3ed47aa4f8b8bae 0x1dcc768877b1bd2)))) (q (q (q (w 0x110428a84a516ca 0x100c20d8f8b087e 0x138426f86830e2a 0x3e2e7b085d709b6) (w 0x11042528f550729 0x367c4fe8f6d087e 0x137c26d8f8b030e 0x106c34187151ec2)) (q (w 0x58a4fec4030bae 0x58a7b0c7030e5e 0xb143a34f6d83d6 0x1ca439785390c56) (w 0x121c75a8f431eda 0x1400d87150962 0x175c2018e7b154e 0xdfc7c445398836))) (q (q (w 0x28c05384610c56 0x6c201841b1a5e 0x100c2eb84b1090e 0x3f0479347478a72) (w 0x6c2eb85390e8e 0xf2c5d245398836 0x1bfc381874f0e5e 0x1d1e00280010186)) (q (w 0xf2c7c38c631b2d 0x3f046d28461014e 0x1d443788dfc974b 0x647a987370e7a) (w 0x1d1c5d280030026 0x17741168608974b 0xd8c2304c638c06 0x8d47034d2f81b2))))) (q (q (q (q (w 0xa645ac8dcd0d6a 0x38ac3158da504c2 0x1dd40c2817f0f6a 0x3e7c3838fa30ee6) (w 0x106c7ba86670956 0x37f62eb84810806 0x2b6a715ce170fc9 0x28c0614adb8cd6)) (q (w 0x6c1ca87071416 0x3cb43978da89cf7 0x30c6d28703154e 0x21f2381c4030836) (w 0x39c157472f894e 0x1dcc7688ee89b53 0x1394201841b1eea 0x3ba625585d709ce))) (q (q (w 0x136c26f84030961 0x3c9e20d8cc10bae 0x3dfa77acef50e05 0x61654b82a5030a) (w 0xbb40df8f6d0d25 0x22c43968b7906fe 0x136c26f8e050ee6 0xc9c3494f2d9612)) (q (w 0x3cb41d083a90a42 0x36c423081850612 0x129c660801b1e4e 0x3c9e20185d70836) (w 0x145538f610185 0x1c0c0518a0a9e5b 0x106c21e801b0a72 0x11841e58d968a73)))) (q (q (q (w 0x100c20d8e030e07 0x12ac2eb84811e4e 0x36c6a2870a9ec3 0x3d5c1e584611a8b) (w 0x2d641158233047a 0x12ac3a38f610006 0x175c20d85390902 0x6e229ccf270806)) (q (w 0x3ce42754f61853a 0x75c3a287950eea 0x36940538d9f02fe 0x36c423083cb1e5a) (w 0x1a4c1d48d969e5b 0x3c9c79682ed1e86 0x11841e58ef51612 0x100c21e801b1b62))) (q (q (w 0x3bd62eb841b0a72 0x100c20d8db10e05 0x175c24085391e4e 0x1d12796cef50956) (w 0x389e17286891c4e 0x19ac0a1872516f1 0xa747138f4d065e 0xf2c230829b8536)) (q (w 0x8ec11e81871eae 0x2d645a5822b0466 0x106c77a84ab1e5a 0x14e629c8f270bae) (w 0x2e943a38e031415 0x139479386671dce 0x175c29c841b0806 0x8cc11e8f568e8f))))))) (q (q (q (q (q (q (w 0x10f43a38b590456 0x3c9c201841b0962 0x3b9c2eb84e709ca 0x10f2258c5390cce) (w 0x12c463e8e431bfa 0x175c20d853909ce 0x50c19844b18806 0x6e402e82090a73)) (q (w 0x8ac399872702c6 0xbb47c48e270ef2 0x14e2344c6890c56 0xc4c1c5805d036a) (w 0x1d240eb87250eb2 0x2b434485710306 0xf1c1e884611816 0xb947688d970796))) (q (q (w 0x8ec7a3453985da 0x1740a146898456 0x1cc43acc7250e8f 0x58e0dc81bd02c6) (w 0xccc0b1820919c5 0x3d343358689065a 0x1a260a1833282c7 0x1c9c1c5805d036a)) (q (w 0x187c34785a50f5a 0x58e0b1856b0ae2 0x1d6c3928ef70285 0x8cc19683330626) (w 0x2b40b181d303a2 0xf442308caf1816 0x3b446cb83cb078e 0x175c62e84030a72)))) (q (q (q (w 0x12c421f84ab0e5e 0x8f46a241638836 0x6fc230822b0466 0xc00e80171f1a) (w 0x12ac2208ed10e5e 0x100c2588c5d087e 0x1e0a29cc41b0bae 0x6fa3adc2e505da)) (q (w 0x8cc0f583330e8e 0x3e1c3ad87910d1e 0x1cfc39386710c56 0x139c3338f750e66) (w 0x100c768853902c6 0x1cbc2eb8c5d0882 0x106c258843f0956 0x14e6184874882c7))) (q (q (w 0x2de46f4833105da 0x1dec02e8adb0286 0x3dbc3778da70e3e 0xf4452984031da2) (w 0x365c1e5846101ae 0x1cbc62e84411dd2 0x175c258843f0956 0xa6a338c1630836)) (q (w 0x6ec11582330476 0x19c400e8017037e 0xf442308a53195e 0x3ba46cb83cb078e) (w 0x12ac3978c5d0882 0x12c40b1841b087e 0x29c7b341638bae 0xc1423084e11e42))))) (q (q (q (q (w 0x10f400d8db1030a 0x175c26d841b087e 0x58c38a84030f62 0x61620d843d066e) (w 0x368c4268dc11ef5 0x2154423817d030e 0x3d5214dc7730f6a 0xa6c7d184411da2)) (q (w 0x144c2528b650e0e 0x137c27084db030a 0x27f40b187150f62 0x58e20185d70836) (w 0x6160de803508c1 0xa6e0b1841b1df5 0x253a258cf831ae5 0x1c560b186718836))) (q (q (w 0x6f2381c0a30e05 0x82444e475b806a 0x199c57281b9041a 0x3a8429b8f528f07) (w 0x30c00080130032 0x99425887488f23 0x152c34285a30c56 0x6040c242658a6e)) (q (w 0x1d3c3768b790796 0x30c6d286ff0e0a 0x1f9c36b89668303 0xcf40b141858fd6) (w 0x99459f85488963 0x8243cf42658a6e 0x1c0a3cfc1b9065a 0x1ce43c847038902)))) (q (q (q (w 0x11cc38747918e02 0x2a9c6d280db0026 0x50c164832e88e7 0x6f45a0823b167e) (w 0xec01a81d505ca 0x640a88da50302 0xf44230873b08e6 0x1e443908f9f0796)) (q (w 0x106c25884410e06 0xa6c0b18b070806 0xb262eb87150902 0x1a2c6e68f450f3d) (w 0x153c3c185a30b2a 0x120427387730f6a 0x6f43a3833088e7 0xb944588b79041a))) (q (q (w 0x2cfc7708b410d6a 0x1184132847302a2 0x12c422080a3014e 0x199c14d841b000a) (w 0x58c58384e70ee6 0x3dd439387150902 0x1d0a132c5d70592 0x151c315868f05ca)) (q (w 0xd1c3748aa70a8a 0x1ddc13287910882 0x120416484e70cce 0x100c2eb841b0e2a) (w 0x365a132c163160e 0x54459b429b99fa 0x11841e5833d0536 0x2c1c20d80d7152e)))))) (q (q (q (q (q (w 0x1204253816304ca 0xa6c07942c98bae 0x99458385d70836 0x2a6c3a040f382c6) (w 0xcbc0a1871f0e2e 0x3cc1e58461053a 0x3c8c5a5822b0476 0x2a9c31385371b4a)) (q (w 0x120425384030a9a 0x12c422082c90bae 0x168c34282650836 0x1c5434581630b2a) (w 0x2cfc130818081e7 0x100c2d180f30032 0xb242eb8481160e 0x106c25884410e2a))) (q (q (w 0x602079c16304ca 0x2d0457882e505da 0xb24258844101e6 0x175c20d87150902) (w 0x3ce0b18b070806 0x3a8c5968ea11ea1 0x58c20d85371726 0x164c69683328303)) (q (w 0x171465786050a2e 0xc7c3f386d1047a 0x1f6c5c486750cba 0x99632884d90fd6) (w 0x1a941df8df50b7d 0x3e0214dc11f16d6 0x2bdc36886d30b8a 0x203432e8675063e)))) (q (q (q (w 0x127428982651002 0x136420187e90e2a 0x9962eb84e101e6 0xb267918af315e1) (w 0xc142a781ed05e1 0x30c1c68a970366 0x3e8c6d18caf0592 0x1ed46f484b10882)) (q (w 0x1dcc38387570f56 0x144c28a84a516ca 0x136c13281810e2a 0x175c20d84df09c2) (w 0x99607981630806 0x2e1a164c5c7195d 0x1b5433a888b0cba 0x1f843f587e90fb6))) (q (q (w 0x99438a849d0fb2 0x100c2eb84d901e6 0x11ce07987e885e3 0x3b3c1a18a991e91) (w 0x58c20d87e10a7e 0x1c54240826501e6 0xbc40d785d709ce 0xbc620187d908e6)) (q (w 0x19642e28a8d0fc9 0xa6a381ca790d9a 0xa6e17e86750ca2 0x2922387c5c5195d) (w 0x222c32c87030642 0x1f643f587e50daa 0x127424081810fc2 0x136420184730e2a))))) (q (q (q (q (w 0xbc413281630bae 0x36c400c8b188303 0x10f42208e2f1d9e 0xc2c7218a970962) (w 0xbc40c084e509ce 0x100c2eb841b04ca 0x1f5c079c0f302c6 0xd0c6908ddc82c7)) (q (w 0x1f64660872f04b6 0x34820c0c41b0fd2 0xf1c565426584b6 0xbc62ca8eb51b2e) (w 0xe2a201c2651a0d 0x347c6f0447380ae 0x284c17087a68963 0xa4a2ebc6550516))) (q (q (w 0x156c3238593179e 0x5ac2eb47038aba 0xe3c1c884ea8baf 0x1d5e11486068e2b) (w 0x24243c1c32118d1 0x15962b28c728f23 0x19346bb860d1add 0x19d435086a30c5a)) (q (w 0x18b4452479f8a62 0x1ec677187e48f4f 0x2c02201c41b0805 0x2a5c19886e901b2) (w 0x316c3a448a58612 0x2a664a787e293fb 0x99405f825b0961 0x1fa40c087d905d6)))) (q (q (q (w 0x136c26f80f30fb6 0x27f20c0c41b10fa 0x195438144b19612 0x2a643f4816b0b16) (w 0x10f419a887d017a 0x156a381c1630836 0x1a442c986231cd6 0x162c17589fd8d26)) (q (w 0x1c0c54c87e90fb2 0x106c21e833502c6 0x12c2381c5110dc2 0x2c2c68044b1914a) (w 0xc2473d8192914b 0x30c0028a971b3e 0x137c70287010e72 0x1a4a54dc01b09b6))) (q (q (w 0x200440d8acb85d6 0x1a4c193887095e3 0x2a6c3ed48719dce 0x1f8a579c41b087a) (w 0xcd41a187e90bae 0xc7c47689848baf 0x2bcc134865d189e 0x2f426c80f30bae)) (q (w 0x1c0c43e841b087a 0x21c22ebc27302c6 0x21c620d843d0752 0x602476c62304f9) (w 0x25543f44b018bae 0x1b2c33289558fb2 0x175c580865d063e 0x21c22ebc70309b2)))))))))) (q (q (q (q (q (w 0x14843f487db1b62 0x3cc1398af30742 0x21f420d843d0036 0xaec0b141818302) (w 0x2bcc2eb87ea95e7 0x19746b445d78302 0x1fac4aa831f0e06 0x6062eb818109b2)) (q (w 0xa922ebc3cb1e9d 0x1bfc01f86ed0612 0x1de2381c0c31b4a 0xc242a0856707a6) (w 0x29c54b8d9f0c56 0x1e4c3cb84b09603 0x6c6d884eb10e2 0x106c21e8391071e))) (q (q (w 0x10f400d85d68963 0x1c0a2ebc87d0836 0x370c6d884611602 0x175c6cb84871d6a) (w 0x6c13981810fb6 0x2c2443e841b087a 0x175e20d843d066e 0x1fa2381c5871939)) (q (w 0x161c40b45d78bae 0xf2c1e8855b0ad6 0x5342a38d97102a 0x3d0c311861f04fa) (w 0x2bc417585930d22 0x60407987ef1002 0x106c2eb843d066a 0x9f42a38de08f27)))) (q (q (q (w 0x96c56582eb1a3e 0x10f421f80bf04ca 0x3cc3c987d90836 0x2b2c25847938bae) (w 0x6043c983a915e2 0x106c2eb843d087e 0x37840f1832c8963 0x62c3bd479384fa)) (q (w 0xba433987450c56 0xb3414e879305c6 0xf4423086cf0a7e 0x3cc20d8d970796) (w 0x96c38a86ef0dd2 0x159c0c942cd8f36 0xa8415183090acf 0x285c2ed467388b6))) (q (q (w 0xa7419985710286 0x37843c981e303d6 0x1d2238ac25b04fa 0x1c54438c2e305d2) (w 0x1b3c29f877b17f6 0x121c315867308c2 0x1c8439e82cd0726 0x96c3db86e90dde)) (q (w 0x202c05f840304ca 0x60407984b11036 0x175c21f843d0036 0x33a454c42cd8836) (w 0x106c43e80bd02c6 0xbac75c42cd859a 0x25543ec86231596 0x12c620d82cd087a))))) (q (q (w 0x15ac2ad85870fc9 0x9f41e583d1029a 0x2b2c1758d970b26 0x1f643f186230c3e) (w 0x10f419a818112aa 0x12c40b182cd0836 0xea456587d88303 0xb3420d843d0302)) (w 0x303 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(37,126457663250575),(51,11275468937),(52,131953274978448),(70,113260906021007),(121,5839167529),(127,1126021967399051411),(146,1004423673317326988),(149,563003285842878496),(177,11275001941),(192,623959865575263430343725342805),(194,4564091872697884794349429436842080),(198,1416233449504485025002825425036270948674011157),(235,220455974060076),(247,9445872477612233072813),(261,30239925592079),(283,32988368994321),(298,131956429430928),(299,1071984270166769830),(306,391858251249393671),(307,17531416866987303042596868),(325,846777897163456660),(330,101167217877125),(333,77078356079875580388180116),(342,5172633490890096238072543470485671),(343,855785096552431766),(347,9076653869361651949718),(355,15053110685878018875453),(356,572019281995890729),(357,155037179830299),(358,76169004924582106889904213),(365,9076897086833086128283),(366,563017031214342189),(376,38085775512841536064446540),(379,16980091054),(384,1135011022027194523),(401,76774980719648480066453646),(458,224306412503116),(487,38387453479846891496267846),(489,224854020571180),(490,69826572378191),(508,563003284902903825),(513,15089828512194930057237),(522,1026939476591943827),(523,55531042119757),(530,14757823148216879308818),(536,572019281996062790),(549,990910679573102740),(551,9002984002601856114836),(553,9261364524272049627284),(566,999917878962077846),(569,43985162870791),(581,698235057862854988289532379194),(598,3542193746401240399948),(608,139103053660364),(631,4649007398023202455628),(668,1819488887966720044),(685,1062977070777794724),(688,21103522817663573781386730943262277636),(690,33551491892913852274630695),(691,88859700516782703827542022),(694,56631426015279),(702,68725181653069),(704,9408979020803647135925),(824,55531511930965),(836,1297089473267761168),(849,1153060608667254972),(851,463909248217432086),(854,314470321691826012499227328549),(861,77682892848727232232439986),(862,77078245480481981489201327),(870,1153061708313116862),(871,1135032458745126981),(881,213856219611140),(882,609126650398519927660924878935),(883,216055242866692),(884,218254266122244),(885,999903583431557270),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(892,3318025),(893,3318029),(896,3252501),(897,9003051565391419875492),(898,3318037),(899,3350805),(900,3186967),(902,3252503),(903,131399223476265),(904,137997232881726),(905,3350807),(907,3219739),(908,3318043),(909,3350811),(914,3318049),(915,3350817),(917,3219749),(918,3252517),(919,563003285574426644),(921,3350821),(922,1157565308946219104),(924,3252519),(925,60480052568134),(927,3350823),(928,216057927548972),(929,14646976032994075500562),(930,217707194990636),(931,1297089471992569865),(932,222105241501740),(933,9003024538847128756372),(935,213861052039244),(936,216060075294796),(937,220458121805900),(938,4575067281746565644332),(939,97314363261008),(940,1824010628394917897),(941,216195324652478471),(942,3350847),(943,8523251547150365327510),(945,3252549),(946,3318085),(949,3252551),(950,3285319),(951,3318087),(953,222657145061452),(954,218259904036963),(955,217709342736460),(956,224307217989731),(957,222108194734179),(958,4685752250888431747098),(959,33853465129440271045066768),(960,38387195229924111663145001),(961,1153061708514443439),(962,3219821),(966,3318109),(968,77380661434357070828118197),(969,247606748421128088847904817158),(971,3318111),(972,9445872508950864920789),(974,594282855571058041966338416809),(975,5192928284427723297849235654049940),(976,454910295165706260),(977,486444288650321940),(979,1112492474403037332),(984,1035883445471584263),(985,486444289657053225),(988,454900949786730537),(989,18135842856281024290144260),(990,18135842856281025699545094),(991,604183654732200676539210301577),(992,8560329705973257527462),(1000,131951059410985),(1067,56631157776466),(1068,846777897163497605),(1069,69827377741886),(1070,51682885672982),(1071,563009333223923780),(1072,69825297276990),(1073,56631157776406),(1074,8560329705973257527465),(1075,1071984270166614182),(1076,572024230469492798),(1077,77380144857964065217847501),(1078,1153061708313116883),(1079,77380587633871627382128813),(1080,222105442885678),(1081,69825297047574),(1082,1013422079700615318),(1083,51682885394454),(1084,34088551882774),(1085,9445881522748330311893),(1086,50583374045204),(1087,9408839395470833500310),(1088,69827377725500),(1089,846776246486589580),(1090,77077913186856835860447374),(1091,192970331111500),(1092,9408979022454189686972),(1093,9408979012007419617453),(1094,140200551858348),(1095,1148519072331514006),(1096,55531042136100),(1097,1148519072331612310),(1098,69827377872990),(1099,30240126828564),(1100,572017632124526614),(1101,47834460618772),(1102,69827377872958),(1103,9445881522748867313852),(1104,69827176415287),(1105,9408979022453115945148),(1106,88859848212345678522023959),(1107,387322213545590788),(1108,30240126607365),(1109,12818186272),(1110,5132068673494926788620288161873952),(1111,9445872508951536042172),(1112,3320765255823988736044),(1113,1148550412171165868),(1114,7932928714643804070023),(1115,9002970478057333629075),(1116,55529901023268),(1117,1153060609606779061),(1118,77380587606836832189685934),(1119,1139529467276443796),(1120,105015844151461),(1121,9445872508950931939516),(1122,1153060609002676412),(1123,14295687315),(1124,117110270509203),(1125,8781695141206178586793),(1126,1139511873076895892),(1127,7010591510958125162646),(1128,1139527815995498665),(1129,140200551833772),(1130,125352715100269),(1131,138544975421525),(1132,56631627382820),(1133,1153060607592603709),(1134,626473226745202411854532853780),(1135,950360688727212182),(1136,1139534415481462938),(1137,9076626847212990808115),(1138,46733808001044),(1139,572019281996005438),(1140,1148557009979449525),(1141,1153060608667254963),(1142,67623992074276),(1143,572008835561537558),(1144,7932928714643804045462),(1145,69822679760934),(1146,74357940935341591244529842),(1147,201766424133708),(1148,33854018585810625662386222),(1149,90712930852902),(1150,13221101638),(1151,9445881522749001547998),(1152,9664012297),(1153,3320765255821304053764),(1154,2140029502323630850052),(1155,623995533130310267332200071364),(1156,139100905971886),(1157,563003286044147789),(1158,5172623582532897940802930366758982),(1159,32989040255012),(1160,178676679950412),(1161,563012082606768164),(1162,572010484829143110),(1163,16980336855),(1164,9335097462319832735908),(1165,34088551882790),(1166,486444291267928132),(1167,74357940746170613403664532),(1168,75566866777478066511241399),(1169,1139511873076895891),(1170,454892702644117542),(1171,633901773896676373164203933900),(1172,1139511873076895877),(1173,51682885673030),(1174,14429888659),(1175,69827377856604),(1176,69822679785510),(1177,54431530385428),(1178,76473634987712128990462130),(1179,454917442998018089),(1180,8855464076159572877366),(1181,62128917282848),(1182,633898146676441616215547707565),(1183,9445818464106941382829),(1184,77078319244940828349309135),(1185,833265998501306502),(1186,140204578291884),(1187,68723033899040),(1188,68727664943149),(1189,62125158744072),(1190,38388007008284184792236081),(1191,55531511914578),(1192,114905475416096),(1193,130300517498972),(1194,138550545694812),(1195,201764276387884),(1196,1026920776303419446),(1197,563017029805252677),(1198,81919790981188),(1199,9002857885867559002276),(1200,4949479939901214698630587385962646),(1201,1040433780048076967),(1202,131404458352762),(1203,77379443800614574216183904),(1204,53332488224785),(1205,67623992074260),(1206,68725651185684),(1207,62128917102660),(1208,495452588020785190),(1209,67627213692996),(1210,12685058222),(1211,68725651431484),(1212,563000536661000252),(1213,55531042111558),(1214,1126021967399051474),(1215,140202498285778),(1216,73753035317191154129543332),(1217,508962286787174438),(1218,9002839869819446468756),(1219,8707709976289488437393),(1220,9335097462319832473764),(1221,108307600261140),(1222,69825297104947),(1223,436895898602676292),(1224,122602056810528),(1225,990910679572062229),(1226,9445881522749001547966),(1227,38387896282777701094899756),(1228,30240126844950),(1229,8560320698775009263749),(1230,563017031214735452),(1231,1148555359906676919),(1232,454892702174330888),(1233,990895282853150867),(1234,7674638263316085088398),(1235,68725651243059),(1236,9076653869361651695667),(1237,72845455256526777146785932),(1238,1031445275444158597),(1239,9371909852130196578344),(1240,75566940623001156706558099),(1241,1148553160883421371),(1242,990912327162527892),(1243,9076811516241478590614),(1244,631423777755100320911433457798),(1245,32988100558865),(1246,59380406312996),(1247,32989040254996),(1248,9445818464106941358256),(1249,60480052420678),(1250,495452589698629654),(1251,7674638264415596716168),(1252,572024230469492830),(1253,8117414164280642797713),(1254,77077544414117043620905126),(1255,74357239914028594649227462),(1256,972895730301067411),(1257,56631627227183),(1258,9076694401758298259591),(1259,846777897162416149),(1260,1144046262788087982),(1261,8117414164280978440340),(1262,38387490413869084560539692),(1263,56630419439654),(1264,8781695141208258961583),(1265,572019281995808830),(1266,9445746394417134698656),(1267,77380144799408473029337248),(1268,563017031214735420),(1269,9076870067985173766183),(1270,9076838540034976899143),(1271,563012082606833700),(1272,972894630654935133),(1273,62126970511368),(1274,8781474434586324025489),(1275,1040432681274720431),(1276,56631627538470),(1277,131398552535110),(1278,70126147029208503723458613),(1279,121504558719036),(1280,1126004373065261239),(1281,604181237950603191448037507108),(1282,990895284665188500),(1283,56631157776422),(1284,9445872513900143747260),(1285,56630687973398),(1286,9076843046387410083975),(1287,572025879736934494),(1288,609139043659283615057878253734),(1289,1022418282630906004),(1290,43985028849681),(1291,62129655119889),(1292,60480052453414),(1293,8191210148874247389329),(1294,8449437547608159715461),(1295,9076874545743393079471),(1296,9076626847213997645974),(1297,76473819184913246393303190),(1298,8523251547150365401238),(1299,55617339886213690410459230),(1300,572019282331623472),(1301,9408965512753543889007),(1302,74357940935336641697374386),(1303,9076626847213796245567),(1304,8191183131675536392342),(1305,8117414159882596286597),(1306,56631627399206),(1307,9335151500565008048237),(1308,4361173682034490242070852326752391),(1309,16107307089),(1310,1139534415213011092),(1311,9076870068535266418886),(1312,77380661402831873436532908),(1313,9445881516150925017260),(1314,9261364533069014925476),(1315,633901773564567414845756317716),(1316,9445881518899099713708),(1317,125355601207437),(1318,68727060865041),(1319,1035926876180766772),(1320,1787980734951243780),(1321,495452588557656105),(1322,62126567981073),(1323,7859137233649826865285),(1324,9334876759545986842757),(1325,63777626210742464689619076),(1326,454896551270432809),(1327,9003002017000365129797),(1328,563012082606710825),(1329,9261305965378909757502),(1330,9002857885867424759941),(1331,76472970819332340091977876),(1332,563009333827960868),(1333,3136320334185749331972),(1334,62128917086216),(1335,508960090381459488),(1336,6936804533558808641621),(1337,382843355748802580),(1338,563000534983155732),(1339,31131979875570177766735876),(1340,9445881522749001416894),(1341,131399223705648),(1342,91812442480676),(1343,495452590436704297),(1344,69825498669118),(1345,1837530776884428881),(1346,4685896383670841393178),(1347,12147925126),(1348,4575301489820795904048),(1349,9261373529272213880982),(1350,495452590638030889),(1351,140199880671404),(1352,9445881521099398504638),(1353,62126433837088),(1354,37480722248671019093557292),(1355,47832917008403),(1357,16118816493230804486823081143500603413),(1358,53332421550148),(1359,572010485097603104),(1360,1148557009375387838),(1361,1153061709319692351),(1362,9445881522747390746814),(1363,391858250309730311),(1364,45633893752854),(1365,9408965512753074126959),(1366,9445872510600199241915),(1367,4575211414528975290444),(1368,122604070322238),(1369,1139548160517644476),(1370,463924642386993193),(1371,1139529467276443829),(1372,77380587633871627382005948),(1373,8117540287063797440645),(1374,34155881006742070077235208),(1375,69822679752751),(1376,247725470047715335),(1377,74357203047562045128589462),(1378,6494033124651959435400),(1379,6494033124651959386247),(1380,8265141262350884061334),(1381,68726725247029),(1382,572019282331623504),(1383,563012082607079492),(1384,572025879736918076),(1385,62129789739056),(1386,131399223615536),(1387,563012082338537504),(1388,68916889244808477129744544),(1389,563003834994483255),(1390,68725651243067),(1391,9408965508355497582782),(1392,4949472510447700955404735215829140),(1393,508963389318750249),(1394,69827176046639),(1395,69825296998447),(1396,9002857884217284788372),(1397,59380406648917),(1398,37480832969667857997201452),(1399,9408979015306290380975),(1401,833266548524900437),(1402,9408979023553701462238),(1403,1153061709319749815),(1404,9408979020803647135934),(1405,463909248687333417),(1406,968374535333134468),(1407,118209782145156),(1409,247725470584791078),(1410,68725651152941),(1411,68726255427661),(1412,8389361723),(1413,56631425687559),(1414,59380540940324),(1415,56631426277455),(1416,1153061709319692471),(1417,105007051849766),(1418,77380661380308928101482672),(1419,59380540940356),(1420,55531578957860),(1421,9076766462650871070886),(1422,968378385771675814),(1423,61028264697864),(1424,9003096605238333579460),(1425,37480832969669508069965873),(1426,200664764760108),(1427,307042983687456031321362907180),(1428,69825297104955),(1429,8523595835),(1430,454917444139106381),(1431,56631627014151),(1432,9003002018100078477460),(1433,12684083232),(1434,9445872513900345000045),(1436,572024229395554336),(1437,68726255132717),(1438,69827377455136),(1439,37782953708079925550268453),(1440,563009333827764284),(1441,108312969494662),(1442,4612140933121606918180),(1443,216060074876946),(1444,4501446957881608257557),(1445,22542538678277),(1446,77078319285472674971369662),(1447,74357461157846294518218887),(1448,53332622827552),(1449,990910129817288885),(1450,75866884406893704238850142),(1451,972895727079120967),(1452,26391030702085),(1453,454893802491289620),(1454,14610325770565971460142),(1455,572024229395554366),(1456,69826370846779),(1457,77380661434359820882550991),(1458,1837521980522930254),(1459,8892262985418631422092),(1460,1085494518219399313),(1461,9408979020803512697013),(1462,463926291520200745),(1463,33853944789827131569438764),(1464,33853944789827131569438781),(1465,15053047628335000698926),(1466,9445818460806795624557),(1467,68725651497020),(1468,222105241526313),(1469,69822209974304),(1470,74357830281905344559374511),(1471,1148557009375109293),(1472,604183656060510370532804591776),(1473,4648863265240792809516),(1474,9408947493957323702462),(1476,9408979020803646873781),(1477,9076798001594171441302),(1478,38386863166017186210103340),(1479,50583642480708),(1480,9335151509363249086651),(1481,463926292258414633),(1482,42540427923887284501318277863484997820),(1483,7674638256168252850309),(1484,73752887684684622807072900),(1485,1139543212245655733),(1486,9445872508951535780027),(1487,9076883578782177681577),(1488,77380587633869974691815598),(1489,73752444949314401466892296),(1491,633902378211985201893505482950),(1492,77380661402831873436410028),(1493,1824027674583752780),(1494,1783495277937418316),(1495,1148536114828992690),(1496,9076626847213796114471),(1497,906210194089666827543604756526),(1498,563012082606932016),(1499,121502545199136),(1500,77078245480477032680317118),(1501,1080987069898653895),(1502,53332622442513),(1503,9261364504478491115668),(1504,9076798001593969074199),(1505,609136625549340423124380074134),(1506,9297978721614351212598),(1507,4612194980717128228932),(1508,959366236432547972),(1509,68726725247067),(1510,68722698330144),(1512,633902378359595187678180262094),(1513,633902378470248625024578281678),(1514,67103352950434537419497510),(1515,8523395679932774531204),(1516,1148536114828992693),(1517,8117490733720645304465),(1518,9445881522748665798861),(1519,8892267488468502978700),(1520,9445881521099734130863),(1521,959367887847833774),(1522,6493974569610130817159),(1523,53331616104480),(1524,8412548563055132721192),(1525,279253416621113366),(1526,9002970478057132277924),(1527,463926291117498400),(1528,68726255534157),(1529,130307430326404),(1530,56631627604047),(1531,463924644199129120),(1532,2990405),(1533,56628540227631),(1534,463901001544548359),(1535,56631426162767),(1536,14462814868921438027822),(1537,74355948497810652570968233),(1538,1148538315999994054),(1539,10773389459995748507652),(1540,68727664902197),(1541,243207025469734916),(1542,727939573918184966781059522583),(1543,563012083211083824),(1544,9445881522748464226476),(1545,76473782561672966145056988),(1546,7584186385),(1547,122601385640006),(1548,9445872513900143747292),(1549,563012082606833724),(1550,563012082606972988),(1551,117661771554950),(1552,55531042029576),(1553,130298906689604),(1554,7010591510958125006983),(1555,62128917299232),(1556,508966138030718993),(1557,74357424381469331744276614),(1558,62129319985231),(1559,56630687957060),(1560,7674638263316085088392),(1561,76473782561666368001245357),(1562,73753367372096930460377261),(1563,572025878663045180),(1564,9003074085041173471396),(1565,1247550429136035916),(1566,100615448576132),(1567,12282159236),(1568,7969961830873688367239),(1569,62129655521321),(1570,855785096552300583),(1571,572024230469419087),(1572,37480832969667857997201445),(1573,222852783928990245327164710916),(1574,9003002018649834405957),(1576,55531914567716),(1577,9445872506202488479932),(1578,1031425481885761669),(1579,62129789599761),(1580,55531511914516),(1581,68725651120160),(1582,52232909922324),(1583,131404458352765),(1584,75566940623003906559590578),(1585,906210194089666827543739220009),(1586,9335065929974877429893),(1587,544758000333941088814342766726),(1588,9445881516150320775343),(1589,8818543570815791923350),(1590,77380661294717441678770326),(1591,77077913344508114605703313),(1592,9445881521099398504670),(1594,9445881514501254799550),(1595,9445881516150522241214),(1596,9445872510600803426485),(1597,1153061708514320574),(1599,9335065929974743187604),(1600,9076770979996205965462),(1601,53330475032593),(1602,69827377741879),(1603,9076798002144061571207),(1604,9076838537839242788999),(1605,76473561187228334476247204),(1606,1153045214564942040),(1607,1139543212782297220),(1608,572025878663061559),(1609,81919186796597),(1610,74357129229057803783684231),(1611,572025879736934462),(1612,77380144857966262831538351),(1613,138554573168781),(1615,69823015346224),(1616,9408852908469007302810),(1617,1153061706366836926),(1618,69822679760918),(1619,69822679785494),(1620,7584202769),(1621,1135039063399170237),(1622,9076798003793396162695),(1623,62129789599785),(1624,68723033915428),(1625,8892253978219376681096),(1626,9445872508951536042165),(1627,1148557009375502517),(1628,77380144848956864486310063),(1629,128108541542441),(1630,77380661380308926557970608),(1631,609136020754362200886062203014),(1633,9076798003793396162710),(1634,62128917037073),(1635,130299711848496),(1636,626473226745130336672335659056),(1637,1148518522240155798),(1638,9335137994716412084412),(1639,7932955736241568268438),(1640,1148557009375502556),(1641,13503584177088541343783),(1642,9335065929974743187652),(1643,1148557009039925461),(1644,8523224525002509721750),(1645,11878776892),(1646,9335178535360133562461),(1647,8449437548707872800916),(1648,9445881522745243000943),(1649,30829748465705265861550086),(1650,1013431974700957838),(1651,9002857885317668872340),(1652,1031424932129874068),(1653,68723637919776),(1654,1148550408278778001),(1655,255032272667680624427061526532),(1656,1144046262788145329),(1657,8523251547150365376678),(1658,47834460635158),(1659,9408911461862038323398),(1660,1837528577726980174),(1661,9408924972660920205478),(1662,38386715538020300621275180),(1663,604186074354943536044875022504),(1664,88859848212345678522023942),(1665,1040457421293019305),(1666,9335151509363248971948),(1667,1842018980395655174),(1668,563003285440069692),(1669,959366236768223379),(1670,77380587633871626241040558),(1671,2535603286540910613948541442342918),(1672,563017029805056045),(1673,3579091739247865643079),(1674,28110661563314022130049030),(1675,73752924623204367514050724),(1676,16617114660564635238629881849370001412),(1677,563000534983090213),(1678,131957436235919),(1679,563000534513369133),(1681,828762948495523990),(1682,631424986976139899957829845014),(1683,9002961468658854166676),(1684,9335097462319832539309),(1685,1148557009375518910),(1687,47834259185671),(1688,9335178535351878426641),(1689,59928753053766),(1690,10805035056),(1691,572024230469492791),(1692,1153061705090981983),(1693,130306356584580),(1694,9261373532570748764310),(1695,631423777755100336306609701014),(1696,9261373532570816012438),(1697,572025879535558743),(1699,38085295888482371839295534),(1700,131406002446470),(1701,4990047236500344315675665480597638),(1702,72544293960510362747142292),(1703,9445881522748867125436),(1704,9445872513900344942653),(1705,9261364524271848161428),(1706,1153060609606721597),(1707,2576081446922891215255984782090246),(1708,8191210153272293834887),(1709,4685909891720273322016),(1710,139103321440310),(1711,114905475432480),(1712,116561924366501),(1713,1148550411634647238),(1714,9445872508950931800237),(1715,77380587593332632860598448),(1717,604181238024403678542563123270),(1718,1153060608130326709),(1720,463926290647785513),(1722,454892702778163205),(1723,9408979023553500029150),(1724,463901001544704022),(1725,140754468692149),(1726,75566940623003356736667826),(1727,1153060606586691772),(1728,14026326024),(1729,121510263562405),(1730,51132458647620),(1731,33539064520742),(1732,463901001477644326),(1733,60480052543575),(1734,60480052568151),(1735,604181237950323938583386914886),(1736,77078356151936474907336882),(1737,54432000286740),(1738,10846928735012546469897),(1739,4649011904371877331020),(1740,62129185644621),(1741,117110136283270),(1742,9408839397120100843670),(1743,47832447107091),(1744,563017029335531597),(1745,13503584176538181550119),(1746,234198726703366148),(1748,855785096552431751),(1749,14315123789751604518916),(1750,110016824881920224040419396),(1751,563003286044188752),(1752,3209981195393813356548),(1753,309519165997522238921022537734),(1754,9335178535360133865660),(1755,9408852905719624155286),(1756,9445818456959444689056),(1757,62127776063527),(1758,572019281391935567),(1759,1139534415213011140),(1760,307043285955912527111399260236),(1761,68727664771117),(1762,10256777048639016419346),(1763,279804977871408416812245041188),(1764,69826371084375),(1765,572017629976780822),(1766,38386900045993434027507756),(1767,123709689569425),(1768,140204712927415),(1769,53332622811168),(1770,309514329703929954547395837996),(1771,30829305680793252013326340),(1772,56631425810439),(1773,9076870067985376010409),(1775,161079661477892),(1776,247606143699950350403966746630),(1777,17531416839961858464342022),(1778,56631627522084),(1779,16980353230),(1781,53332153065540),(1782,463926292795285545),(1783,999917878961954963),(1784,454892702778335252),(1785,7231929911395786563693),(1786,1067474069577007252),(1787,572024230469533775),(1788,3984951630218375176245),(1789,69824827506767),(1791,454896551270432813),(1792,9002857885317668872356),(1793,234199826416320516),(1794,1783478785128718412),(1795,13503521126143398363185),(1796,77078245480485829779841196),(1797,27203967239140392348729348),(1798,8117526774614708363397),(1799,1071983720276615337),(1800,563003285440184340),(1801,117661570228361),(1802,178674532204588),(1803,1148550411634647206),(1804,609138438938087858917432672390),(1805,4095641109555126394930),(1806,463904850171043881),(1807,463901001410486280),(1808,309519165997544756920166334510),(1809,28715419661567709145317420),(1810,9445881521099197178046),(1812,549493033964576787),(1813,1148550411499913318),(1814,423386199232012307),(1816,9445746397715535364256),(1817,572008833883758630),(1818,1328595429071634469),(1819,55528894382125),(1820,2048666987335829961805140569939974),(1821,67627347927127),(1822,3394583752918373408805),(1823,56631426146372),(1824,9076653869361651949734),(1825,572013783363805225),(1826,83020040822866),(1827,10773132750418941878293),(1828,55531914371117),(1829,33551012259561783922475052),(1830,224854221955118),(1831,31131795439656287464644612),(1832,999917878962077879),(1833,572013782222954537),(1834,179771359150084),(1835,37782252628212985899728942),(1836,4612091385279905505326),(1837,463926292661051433),(1838,463922444504588329),(1839,161082346160172),(1840,68726725238869),(1841,1112492474403037348),(1842,1004372540053184550),(1843,3136189716049103593478),(1844,38085295888475773427105836),(1846,279808000370424894123485380652),(1847,486445391383273513),(1848,4612194981816908029993),(1849,69827377856572),(1850,572025879736934455),(1851,572024229395619895),(1852,2576175538225075449395465706487852),(1854,572019281593335895),(1855,34156176249234388490338350),(1856,55531042127892),(1857,77380661294669605875671081),(1858,810742502202318997),(1859,563003286044237904),(1860,88255311515560969450618884),(1861,3394583758416468148230),(1862,68723436593188),(1863,34088820334630),(1864,572024229798355023),(1865,1013428127954239648),(1866,14942326625993236824068),(1867,68725584339012),(1868,68726255476821),(1869,69825901322327),(1870,2140043011473245519876),(1871,55528357437448),(1872,454917444138770437),(1873,463926292795170823),(1874,53331481591816),(1875,454917444944371744),(1876,8523726907),(1877,4686036006805369921598),(1878,549493036112338963),(1879,143617668984422448746939432964),(1880,62129655382057),(1881,62126568210473),(1882,68726725271643),(1883,68726724976693),(1885,9076653868811761819798),(1886,27203708975711765798461486),(1887,1787940598146211846),(1888,117661570228375),(1889,563012082741321813),(1890,57732701861173651116753032),(1891,62126568210477),(1892,68727060545581),(1893,508967236401504301),(1894,62129789599789),(1895,4575224926977527496780),(1897,55530706542662),(1898,141304224555134),(1899,436895898468458528),(1900,30829748429675369062522886),(1901,563017031214809165),(1902,6375989316),(1903,1013431976379195575),(1904,222109872152620),(1906,119989097577945141587787799),(1907,563017029469773901),(1909,26297162090371741957390355),(1910,37480242601799905253572676),(1911,572013783833829438),(1912,67627347927078),(1913,74357498236005667501957255),(1916,1004359347591372841),(1918,68725986926624),(1919,240189082819664412155060797484),(1920,30239724142609),(1921,14647106637931078631428),(1922,1783460090746355756),(1923,56630687752199),(1924,56631425835015),(1925,77078319285472674971312318),(1926,279256165937225769),(1927,25994192765705135744663556),(1928,50583239294981),(1929,508950742452011053),(1930,414377900465774601),(1931,25692736060536827769069572),(1932,74357129229057799958372487),(1933,14647097629632178044934),(1934,62128782958640),(1935,319784162389303300),(1936,3320805793169309999122),(1938,37936372719621),(1940,9408979023552627589310),(1941,52232909922372),(1943,69521425837986203972141206),(1944,1927051767851252924138447939215366),(1945,572025878461669447),(1946,391858252256043027),(1947,1567320846489067599),(1949,9261364533069216522436),(1950,9408924975959052632247),(1951,47833319546887),(1952,1148557009375518903),(1953,68725584339004),(1957,68727664844845),(1963,20771459311631945009433520053399437356),(1964,1148557007965823088),(1965,76471273520688934880575542),(1966,9298239945237286486057),(1967,8389492795),(1968,2324537477657939705879),(1969,563000536124137532),(1970,69827176546359),(1972,43985028685829),(1973,1837518131695304773),(1974,10773389486384832880644),(1976,9408695262138332397718),(1977,9445746397716005175508),(1978,15053115190025522962517),(1979,55528894341140),(1980,69277554835508),(1982,1153061709319823535),(1986,1148541615004565708),(1991,222855504344233872805989597190),(1992,1139531664151527536),(1993,43985162919943),(1994,13429788191944442880044),(1995,14026309640),(1996,495452589698506793),(1997,62129655373895),(1998,319785261900906500),(1999,1783494178157273166),(2000,3468402264857574277141),(2002,29140078370836),(2003,7305658333200229924999),(2004,1837538475210555468),(2005,15053115172981817532478),(2006,490917101146767368),(2007,69825297096763),(2008,901257829432690471489281269780),(2009,572019281391763503),(2011,77380586962747861326274601),(2012,2576009637333004807194080471728132),(2013,631424986976067851716553605270),(2015,360325356336767013),(2016,243207025671061508),(2017,28412966863737468869582852),(2019,68726725247027),(2020,382836208453361669),(2021,20937856200020605545055498007453540358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744255,get4 s2744255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb340c0848712a9 0xb3647686908303 0x664007897510b1 0x224c15880e701c2) (w 0x121e134865d063e 0x18220c0c1810fd1 0x9641d482a10652 0x36c417e82931536)) (q (w 0x9cc079893b0a2e 0x1f8c0b581810ca2 0x6c05e81630ce2 0x106c3ed843d087e) (w 0x162c2d5855a8963 0x1f9c2588f788baf 0x5ac21e83350bae 0x604341841b0fc6))) (q (q (w 0x12c6338816304e6 0x175e20d8f210879 0x2bcc21f80bd1199 0x12c60c0841b0962) (w 0x1b32338c32118d9 0x100c7b546738642 0x10f426f84db0fb2 0x1c5620d843f0fb6)) (q (w 0x10d426686d51ee5 0x1c543f084d908aa 0x12c60c084b10fd6 0x1af632c83210d79) (w 0x3dc0ef8075001d 0x1c5608f811901f2 0x51429084010f85 0x1e41ce480b827e)))) (q (q (q (w 0x46407c80fb03be 0x17ac17b8de7023e 0x4ea4aac6750d7a 0x25543f28d1d1c8a) (w 0x1b4c36887e71016 0x19d426c8af7063e 0x106c43e80bd0cba 0x234c17b8d649017)) (q (w 0xc743f087e7099a 0x2a6632e873514f2 0x4fc0a58a550f85 0xc0c18e82f70f3e) (w 0x1f8426686d514f2 0x197454c887d017a 0x231426086a29533 0x234c2f282f70b66))) (q (q (w 0x130618e8735107a 0x60426c880b1531 0x29b20c0c7eb0962 0x159414f44b18026) (w 0x98418285dd065e 0x8e42c983d30c06 0xbf445686a50462 0x19d432887db1eb2)) (q (w 0x129c24e841b0fd2 0x1ed45b285150a26 0x129424084df0ee6 0x1e445b545658302) (w 0x67415847358da6 0x38040b288d3001e 0x9a417e89231252 0x58a3c8c6510cba))))) (q (q (q (q (w 0x121e2b28af3090e 0x12ac2408edd1b2d 0x1f922b2c1810876 0x157c2c38535185a) (w 0x164c32a816b0ab6 0x61417886030fc6 0x110419a87e1028e 0x365c1e383d10aca)) (q (w 0x136420d8455086a 0x12ac0b18481093a 0x3de2178c7e90302 0x121c1788683090e) (w 0x121e172832e85e3 0x159632a816b0e05 0x2a22405c72d1f3d 0xbc43ec49238482))) (q (q (w 0x24a6041809485e3 0x1e7e36a82f70f3d 0x2a660c084a70fc1 0x2a6e123824d03bd) (w 0x1ba454b82cb1dd5 0x100c1408441003a 0x1c6c20d826504b6 0x1f9c2e28c568597)) (q (w 0x19d436987c30da2 0x1fa457b831f028a 0x1f6c32e851309b2 0x381426f8b650596) (w 0xbc40c08481094a 0x25543d88dc095e3 0x1b4c36887e70b8a 0x1fa457b831f0cea)))) (q (q (q (w 0x144c26c80bd1a0e 0x2d9416587db0cba 0x12042528e0509be 0x1ec657882f10302) (w 0x8c4140825d1b8d 0x180c30385470a82 0x1b4c2e287e71b82 0x19d457b831f0da2)) (q (w 0x136420d84410fd2 0x1f6c3d8865d09be 0x12947028b650596 0x60424084df0a26) (w 0x1ec654c87e105e2 0x77a38ac2f70e29 0x4640388a9981f2 0x1102578c2f7023e))) (q (q (w 0x13ac1d3879b1a0e 0x1e22275c4811b2e 0x13ac79b878f0596 0xb2e20d82650902) (w 0x1e40318dcf013d 0x20c0ef800f073a 0x3e407b80fb00fe 0x4ec09b82290f86)) (q (w 0x61418f8f1d0482 0x1e261e1851109b2 0x1e223c7c72902c1 0x33d406a87db028e) (w 0x115421a8d970796 0x1ec42888481093a 0x1e260c084ab02c6 0x1e24580cd5d0fd1)))))) (q (q (q (q (q (w 0xe427547898f62 0x13ae76e838d070a 0x225c37182ef0f1d 0x10ec19e833f1a2a) (w 0x12046cb83c709d6 0xf2c23080d70956 0x144424080f31b2e 0x1e24255841b04ca)) (q (w 0x13ae3d8818105e2 0x18aa59bcb3f1681 0x13ac16545678ace 0x1e243d885110302) (w 0x5ac700418185e2 0xc540ef42cb8caa 0x14dc68042f18636 0x6060c087ea89d7))) (q (q (w 0x10f422e801b1f39 0x106c42e887d0146 0x2bcc3c887da8f13 0x58c3ec87db0fd2) (w 0x1e260c08789094e 0x117401e8e670e5d 0x21f2397c85d0836 0x106c22e803d1cce)) (q (w 0xcf47e5479190ba 0x1e4473387b19136 0x217420d845d007a 0x1cbe0c087890e5e) (w 0x10fa3c4c41b1a25 0x380a3c8c41b1f42 0x226a258c43b0962 0x1fa47c884b11e42)))) (q (q (q (w 0x1e4424e849f094e 0x217406c80d70fb2 0x60420d872f08ba 0x100c1ad8b648963) (w 0x12c43c484a70f62 0x1cbc42e80d908ba 0x18aa201c1810836 0x35d43798545058e)) (q (w 0xb1e220828104fe 0x399a258cdf50d49 0x1a8a2a2c45d007a 0x9a4449472f83ea) (w 0x60442e80d50fb6 0x223c0cf8a4e8f13 0x200442e80d508ba 0x58c0c0841b0f12))) (q (q (w 0x1ec67c784408f13 0x1e243ec8af30fb5 0x226e12087c28f13 0x4c23c8f970a59) (w 0x14040a3843b1c06 0x128c3d88435093a 0x35c22a87910956 0x100c3f0885d01b2)) (q (w 0x60420d878908ba 0x22aa3c4c4031ef2 0x100c3f047918452 0x110412f8f208f63) (w 0x22ae7a1841b04fe 0x175a527c5bd0d49 0x22aa2ebc2eb1e86 0x22ae01e82eb1cce))))) (q (q (q (q (w 0x60442e841b0a89 0x19344514b6b8f12 0x9fc16382e10fc6 0xb1e3f4843f093a) (w 0x140436a84551ee5 0x117445584351036 0x217420d843f093a 0x1b3c681884c970f)) (q (w 0x106c220835906c2 0x117445581631ba2 0x2dac5c3885d0836 0x22ae0c087890f62) (w 0x6140b0859d1f35 0x127421d8f9f166e 0x10d417585d704fa 0x140420180f308aa))) (q (q (w 0x1ba43d8825b028e 0xf406086e30e52 0x22ac06b841b08ba 0x6160c0878910ba) (w 0x1b5426686710f3d 0x35405e81850fd2 0x21743d881470a02 0xbac16341858302)) (q (w 0x96c06b818504fe 0x217422e803d1156 0x1ec43c481810836 0x368c184891a8303) (w 0x93430a41858bba 0x181a163c5890bbe 0x6043f544038b96 0x175e1348cd88303)))) (q (q (q (w 0x19c618482310661 0x1e2617b8a0503bd 0x398a3cfc5930a95 0x6746d447b182ca) (w 0x1abc18885669157 0x77a2b3c2a10546 0x8e45444a0585be 0x3dd41a285d9087a)) (q (w 0x1d4437387410f6e 0xfc0c987370e7e 0xa942b4820d04c2 0x106c2308dcb0542) (w 0x2a5c27384e509c2 0x2cde07981810616 0xcfc22080130711 0x2e1e19f8e0a96d7))) (q (q (w 0x10f25d2c3a31d9d 0x3da25e7cb871dda 0xd142ec844107ea 0x1cfc3a886e70f6e) (w 0x15a410681930e6e 0x1ae4719866d079a 0x3cc18588a101ae 0x217420d845d007a)) (q (w 0x18b460143458302 0xa54148897505e2 0x3c134816910b2 0x1f6c07380e102c6) (w 0x301a42cc7db15e6 0x14dc2a685490032 0x1f92601c7e30fca 0x1f6c57985d71416))))))) (q (q (q (q (q (q (w 0x216620d816310b2 0x233c603c0e1001d 0x261448482f11156 0x1fa43288a5919ce) (w 0x78c1994a5984d2 0x315e5c38440989f 0x1f8c3f28b2f09d5 0x6040798f750e7e)) (q (w 0x3542eb8ce908b6 0x58c3ed8af310b2 0x58c3ed8af314b2 0x1a2c7038c9e89d7) (w 0x300c2a789ef0ac6 0x79c64f48598fc6 0x300e33382ed0d1e 0x31b664b85d31ead))) (q (q (w 0x96410089750525 0x1dec56d862b1b9a 0x14fc32a816b18da 0x6c00c843d10b2) (w 0x13840b180f30836 0x3dd43798733113a 0x2cdc06c830b152e 0x199c77387730f6a)) (q (w 0x13ac60184e709ca 0x139420d8c570302 0x6041858a9709ce 0x1dee2758b3701b2) (w 0x1394270841b179d 0x116c1858a9709ce 0x2cdc3bd818101b2 0x25d43d844eb89d6)))) (q (q (q (w 0x51c51882f1056a 0x2bcc455819d01ce 0x1f843ed8a8704d2 0x1dee0c084e109b2) (w 0x1ec63f28d030fc5 0x2cdc54b80d9170d 0x2f4220877b0616 0x13940b1841b09d6)) (q (w 0x1ad2275c18109ce 0xd41c4477b8b9e 0x175a42cc36308c2 0xd843ed87e515e6) (w 0x106c22e80d502c6 0x2cb2579c4eb10ba 0xd145794b2d8a6e 0x376a275c7d909d6))) (q (q (w 0x2bce3308d0313b2 0x17c36c89230fcd 0x1bdc29787e9071a 0x1b9c0a384ab0746) (w 0x2fc06087e11e62 0x3cc20d88590882 0x139427084d909d6 0x115423c849d0302)) (q (w 0x51c4b343a3886a 0x1c52491c4350fc2 0x10f238ac19b0342 0x9f21d1c41b0746) (w 0x17f4196496783d6 0x1a3c16e8ee10d6a 0xcb259bc66705d6 0x248a5e7c6b51c0e))))) (q (q (q (q (w 0x14c2491c7e70db2 0x315e36c8c03880a 0xa0c34781eb02c1 0x1bac0ef4c6d85d6) (w 0x199c63646eb85e2 0x10ec275818101e6 0x1384767833d067e 0x13941d383950e66)) (q (w 0x31ce1d1818109ce 0x63263ecae50659 0xcf4636418d8a82 0x1ccc33380f3067e) (w 0x10ec27581811eea 0x63431545418746 0x24bc688827705ce 0x3b9c2a0888110fa))) (q (q (w 0x1394275841b0cce 0x6360c083a309ce 0x360213bc5cf0c09 0x11e4230852d006a) (w 0x106c22a84351e42 0x2fc1d184e51e62 0x21f43f484cd028e 0x1384639818d0fc2)) (q (w 0x150627584d90302 0x17142e38e0f0fc9 0xe841d487e30c06 0x133449185410686) (w 0x1f841d184d908aa 0x6343f4818109c2 0xbc417b84b0831b 0x18c432382b90636)))) (q (q (q (w 0xc6c63543a38c7e 0x12c6432857b13b2 0x6360b1818d0fb5 0x106c42e85450881) (w 0x3cea2a0c18d09d6 0x30642c585ab0c9a 0xa0c0f586088a8b 0xd641b087b090bb)) (q (w 0x150419e841b08ba 0x58e0b187db031a 0xa0413f81e902c1 0x1de46fc8dfe831b) (w 0xc3c3a08cf90c56 0x1cdc39f82090d5e 0xd842b382a30542 0x139c12d841b08b6))) (q (q (w 0x2e1c6c283948a83 0x11845b580d70de6 0x106c13280f30a82 0x139c27284eb02c6) (w 0xd140b140f38302 0x139c5c340f381e6 0x99421e818109ca 0x106c079843f017e)) (q (w 0x24aa1a2c4eb02c6 0x10f421f83451aae 0x106c132825b01e6 0x3ce0b184eb0302) (w 0x28aa0b1c9d90af5 0x1d408a418189b2 0x106e0b38988868b 0x25a2275c5e30af5)))))) (q (q (q (q (q (w 0x13fc62b45418282 0x1a741d985308acf 0x19d436a8501124e 0x1ec61d283848d5f) (w 0x306243ec061158d 0x162c2ac49238db2 0x16e40ef49278b56 0x25a610b813a9257)) (q (w 0x2672563c3b706a5 0x34ec2ac497392e6 0x17142bd4b6b8aba 0x2b9413b4c6b8d6a) (w 0x15640168d3a98db 0x8040ef4c738aba 0x9ac0b281de993b 0x21f2660c28f0516))) (q (q (w 0x166c710487d8496 0x12ec265839c99b3 0x34466dd8dd699eb 0x344e30483c90c09) (w 0x1b4268ac2f90525 0x88c17b4d218be2 0x2ea65d48a489a5b 0x34ee2f586591aed)) (q (w 0x9da63ec30d18f9 0xda422e42778462 0x9dc3dd8dcd1162 0x15ea1b4c27f04ba) (w 0x171412b4a7b94f6 0x355e1b084309a8b 0x1b426b2c5eb06f1 0x29ca6b4c13b1a3a)))) (q (q (q (w 0x27540074d6f803a 0xe2401b856e93ab 0x1d5e1f587569ae7 0x360625584a31161) (w 0xae2592cb250b49 0x14046464da78636 0x36c607d8116991b 0x24126e3c7391c09)) (q (w 0xd646a24905831e 0x376e20086069a8b 0x1bda6eece5f02c1 0x9046144de98e56) (w 0x14e618285389853 0x37e626682f71145 0x1934491863f124d 0x9bc27581de924f))) (q (q (w 0x198417882b90c8e 0x2e7c17b8b949bfb 0x2e7e1fa8ece972b 0xe726ffc32b0c11) (w 0xe7225cc4b90992 0x1a82700c5070a1e 0x143c5244e0785ee 0x1a8434f8de70b66)) (q (w 0x382e33a8be105ee 0x3ee2710ce350325 0x1e0422e4e2782a6 0xf941f383228f03) (w 0x3545134e2f8bde 0xff450a4a2788be 0x3916313856a9c6b 0x19d436483e514f1))))) (q (q (q (q (w 0xa0c46d87a29cc7 0x964517898c9ccf 0x322e3268c8a945f 0x15fa735c5ed0af5) (w 0x9644fb416382c6 0xb1e2d982c69cf7 0x19640ef89631cd5 0x3ae62d981de9cd7)) (q (w 0x18fc33c8b7d0d46 0xc640ef4ed18d42 0x16cc0f886149dc7 0x3ba612489c69dcf) (w 0x95c6fe80e706f1 0xbdc0a381a50ace 0x406080849a9dd7 0x77a776c6330c5e))) (q (q (w 0x179c6084a019402 0x184a77ac2f705fe 0xbc462245e98bd2 0x5f46a24c458372) (w 0x1acc18389dc9a8b 0xc644464ef78d6e 0x3bee26688a2911b 0x18fc33c8b7d03bd)) (q (w 0x11542f18eea9e43 0x3bae17f82f7099a 0x30e2791c2f10275 0x17b46084c398b0a) (w 0x25c10c82529e4f 0xbc43af4219813e 0x3cc637788709e5b 0x24aa79cce0115ed)))) (q (q (q (w 0xbc4500492b8cf2 0x1a72500c6a50b72 0x33fa79dc5b709aa 0x1ef27a2c69d0c7e) (w 0x389c13e47bd861a 0x3d261d28a949e8f 0x1a8a7a6c25d1161 0x24ae17b86a11256)) (q (w 0x1a8a7a7ce631f09 0x3d4617b81df0b7a 0x26226d3c1a51b4d 0x157a397c5b90e5e) (w 0x122407a498983ea 0x3d5611888709ea7 0x39b27abc5ed13c1 0x53c13e4e6d8b92))) (q (q (w 0x3d9e09680969eb3 0x10ca6d3c6611b4d 0xb7c05cc0b9092e 0x6f216fc26f1242) (w 0x140c6ce449780b2 0x295e1348a569b3b 0x175a632c47718c9 0x1b545b145d78576)) (q (w 0x31e632a8c7896c7 0x3a4a6b3c6d91acd 0x19845be4e93828e 0x3cee3268f3a96fb) (w 0x2c9a2c0c50d0b01 0x19747044b2783ce 0x2f0e32f8bc29c13 0x24aa77ac6d31de9)))))))) (q (q (q (q (q (q (q (w 0xaec52c492b8c9a 0x38be2f58e2e94b3 0x2d526c4c18b1b11 0x1b4c7054b558c86) (w 0x28063268a009c17 0x2e521d1c6390745 0x245f94b958b12 0x1924228855518ce)) (q (w 0x134c14786430d4a 0xbf4068828b0ca2 0x31e663c8d6c98cf 0x280243ec14510f9) (w 0x2bbc6864a0185ee 0xc645d04a7994f2 0x3da633a83211adb 0x15e27b5c17d140d))) (q (q (w 0x16c4814f6f87ae 0x377c0af4f7387ea 0x1a8c33c8eb89bbf 0x77a75cc2f70d42) (w 0x280431f86790836 0x2d8c25c8cd09eeb 0x67c33084b09ef7 0x18dc32182b88963)) (q (w 0xbc450d86ea9eff 0xe147b983889437 0x3df46b68d2a9ee7 0x227a7c0c6d30cea) (w 0x255c2ee4ab99572 0x3e0e07d813692af 0x348628783211a41 0xc8a7c2c4070a61)))) (q (q (q (w 0x8c41e9432392d2 0x242466049698472 0x3e1e2f783789983 0x3e265bf88d31a55) (w 0x1ae24b5c32712d5 0x138448a8e331a8a 0x3e2e1d783529a8b 0x33fa7c6c30b1a89)) (q (w 0x33fe29d8c3903ea 0x1b4c69582c711a5 0xae418186b8858f 0x15fc12b86470b8a) (w 0x245422f835901aa 0x18727c7c4e10cc2 0x2546199822912a2 0x2332660c6511981))) (q (q (w 0x2ab40ef48cd950e 0x1a82556c6511212 0x3dd27c8c63f0c62 0xf846f387eb1eae) (w 0x37827bacd031c1e 0x14e27cbc1d305c6 0x3a7c4cb4f9d8eca 0x399e0aa8e669f43)) (q (w 0x3ddc141815d0f75 0x65e01b81969f47 0x1ae42e78ce31305 0xa0c17182e9064e) (w 0x13840df815500b2 0x3332671c23d02aa 0x3ed62c285ab19fe 0x12f47dcc4cf0739))))) (q (q (q (q (w 0x32421588be9f7b 0x3f2e015844a9f8b 0x21ea7e6c4e116a9 0x21be327867510de) (w 0x3f3e40487a31089 0x9fc7e8c3031351 0x1a740fd8f2c9fa7 0x5543f14fd58d42)) (q (w 0xb840fa82831872 0x2e327ebc5b30d4a 0x2a0435c822b0792 0x3f5c3af83030662) (w 0x374c24e8fd50dbe 0x13847e6851d0a3e 0x1f7432785110fd6 0x21ba7e6cfa501e6))) (q (q (w 0x31c446984d9176e 0xcca5dbc6751a56 0x2edc3f3823d1aa2 0x3cc3ee864f0fae) (w 0x1e8c3f14bb78cea 0x2acc3af85930b72 0xccc19882e10606 0x2edc36987e7047a)) (q (w 0x1f743eb8fcd0cea 0x28045f9475f81e6 0x11ec32184491566 0x3c0d482b511be) (w 0xbfc464811f019e 0x1f0c0ec807109a6 0x1d7c09f81411e5a 0x193c330851108aa)))) (q (q (q (w 0x392a3afc0f30fba 0x22642108861079a 0x2cac6e9845f08c6 0x108445848df89c2) (w 0x18142e282111a4a 0x2acc1fb83f10b26 0xb841718303115a 0x1f9c11e83330662)) (q (w 0x1fac33a8bb70da6 0x193c33087d711be 0x9fa1f8c0f30fba 0x47c17082f71cf6) (w 0x3c269806d019e 0x50407380e10f86 0x1d7c06a83f1027e 0x1f643ee82c11f4a))) (q (q (w 0x77a1f8c0f30fae 0x309c3f3475f834a 0x2ede5538c0a91bf 0x2dea1f8c3f10fb5) (w 0x3d541984e4b8456 0x3d567708e7b865e 0x3f3a7e6c1a51255 0x16cc2dc83eb1d62)) (q (w 0xad426c89610a62 0x164c320864316aa 0x19846298f910d42 0x238a4b0c4c50c9e) (w 0x5544c1828102fa 0x1b4067811e91c7 0x49c6e780969f23 0x21409d4fcf81f6)))))) (q (q (q (q (q (w 0x16dc1a5855e9fab 0x25843f54fd78c9e 0x131432787d71146 0x3f343f149618582) (w 0xa0c12c8155056a 0x1f5c4b082e104fe 0x13143ed86610fb2 0x3cc3ee83f10fc2)) (q (w 0x50a4b0c0d50582 0x1d644384fcd8e4a 0xcb4198877b037a 0xacc15a830302fa) (w 0x16e435286430cca 0x1d6611e86611e5a 0xb8413f8fd10659 0x8f447187e30eb2))) (q (q (w 0x1b5436c87eb0fce 0x19843ec87d712c2 0x1f84262864f0fb6 0xb0407987dd07e2) (w 0xfc43f0814701aa 0x16e44fb81de92c3 0x190c33c87a30fc6 0x1f5c62986a10b26)) (q (w 0x3cc3ee84c50c9e 0xd8c3de8b009fa3 0x1f9c11e8461065a 0x18a40aa87e31f6a) (w 0x193c341827f0506 0x3e9407987dd098a 0x1f5c3ec83f10fc2 0x1d643f147bd92c2)))) (q (q (q (w 0x19843eb87d911c6 0x193c26288a30fd6 0x69411347598fc2 0xe7403481df0bde) (w 0x49c036807700ea 0x47c07d80f90252 0x38400780cf0232 0x1f84262875901ce)) (q (w 0x3f4436c81470fce 0x1f6c16087bd05c2 0x1f8407987dd0fb2 0x33c40e5406987e2) (w 0x85e10b81de80ef 0xfc60cf86611a95 0x2523acc3f50c05 0x32723dec06d00c6))) (q (q (w 0x47c43880f900ea 0x4406786ef0232 0x1d41788f7e91c7 0x33c6a6811f0d4a) (w 0x1a940148d5292c3 0x51c0678d4d023e 0x8e47704cf1898a 0x2c9e593854a9a97)) (q (w 0x3ed629d816d1335 0x171412b88670dc9 0x188443086b30606 0x1b9633084e11f1e) (w 0x21940a683e100ed 0x96432388670502 0xea46e64077833e 0x26343bd854d0a96))))) (q (q (q (q (w 0x2196311862704ea 0x191c03b8a0d07e1 0x259477340778cc2 0x25963308dfd0572) (w 0xa0c140825d10c9 0x37e44378f2690cb 0x1a926fcc4c50daa 0x3b1408d4ee797e6)) (q (w 0x7140e382f700e2 0xae415a8da705e2 0x3f3a0e2c19f0cc2 0x3e8a0e3c06d028e) (w 0x173c1094ec590e2 0x65403e8ec50462 0x1bbc374873d0dfa 0xcac5318cc880fb))) (q (q (w 0x118413f83590702 0x158c03e842304be 0xc9c7d1419587aa 0x352c19946fd861a) (w 0xfd41d64d4b865e 0x2a121d6c5970672 0x165c3ac4a858842 0x22e23accdc9072a)) (q (w 0x22e60ae8d750682 0x1d627c7c25f0161 0x56c37987bb0b9e 0x1d6613f828304be) (w 0x29442108d990eed 0x3f3e27083d508be 0x3cc27e8c3af06a9 0xc9c311825f0ef6)))) (q (q (q (w 0x29e27ecc2830502 0x19d432c86d50a02 0x12d40788a8494f3 0x1c643c687731b9a) (w 0x9dc304887107ea 0xb8c19586a50b26 0x3cc34182e105d2 0x352c0e8887081e3)) (q (w 0x3eac1c244b59eaa 0x165c2a383d31b9a 0x32a41ff8a170b9e 0xb8c1958195150b) (w 0x1bf47ec875905c2 0x6561ea8f771172 0x1dc7aac0e71b4d 0x14ec2c38af307e2))) (q (q (w 0x1d4c391814295e7 0x11842728d990e47 0x6541b1805708c6 0x1c5c07a405787aa) (w 0x2c438f845f0912 0x2a1403e81430846 0x1d6413a82e30656 0x3ddc1ea86fd1fb2)) (q (w 0xffc391407d9172 0x11841c584e51b32 0x15c03e836308c6 0x1aa41ea8af30fc6) (w 0x67c0d7856308aa 0x1314288864f0fb6 0x35743f380f30fba 0x16247758ed080af))))))) (q (q (q (q (q (q (w 0x1f6c33080570db2 0x3cc3ee84c50c9e 0x2c47a9845e80af 0x1bbc171842304be) (w 0x22e438c83d50eb2 0x13946cc877280fb 0x1f41b1846308c2 0xf5425a8af30fc6)) (q (w 0x1f6c3f386a908aa 0x1f603487d900ae 0x249c1b18fa30fc5 0xc34314814d08c2) (w 0x1314197827f0506 0x3b4417080f30fba 0x198403e86d90b12 0x1f74262864f0fb6))) (q (q (w 0x1a43ec805701e6 0x1d0202bc6831602 0x1c7c43e826f193a 0x1f0c0a1800f038a) (w 0x219454288c912c2 0xb8417183270656 0x3cc3ee864f033e 0x2bcc3f18f77027e)) (q (w 0x1f63f384550d52 0xce42a384e506d1 0x18a401e885908ba 0xf5413f82830eb2) (w 0xbc20cacf771172 0x1f0c15c800f10fa 0x2a1403b88c912c2 0xc9c195807d10ca)))) (q (q (q (w 0x3ddc0ca82e105c6 0x198422a8af30fc6 0x3cc3ee864f033e 0x1f9c09f86a901aa) (w 0x3cc3ee84c50a22 0x1dcc1fa8ed280ef 0x3e9a03ec45b09ca 0x1ab430441c580c2)) (q (w 0x28ec654824114aa 0x11741ac81c50f86 0x108c12f828100fa 0x2584007803301b6) (w 0x65417081471192 0x67c22a8af30fc6 0x3cc3ee84c50c9e 0x1bc41ea86a901aa))) (q (q (w 0x1f6c03b87e7096a 0x259203bc7d900d2 0xb8413f82590c46 0x1dc36c85891da2) (w 0x1a43ed819f0cc2 0x1f7426287d90c9e 0xae203bc0d501e6 0x1faa03ec8d304de)) (q (w 0x1f6c02b80771bf2 0x15e07987dd0c9e 0x1f9c3f18d751f9d 0x13842c4858710ee) (w 0x332203bc19f0dca 0x3a0e2c2e10656 0x13640738955019e 0x18a443b8ccb1a4a))))) (q (q (q (q (w 0x3f140e2827f04b2 0x193c330813f09a6 0xc7c33a80f30fba 0xda612e827e84eb) (w 0xeac35288b105c2 0x180c11c82310b26 0x12744cf85c515a6 0x148426c84df09b6)) (q (w 0xfec23d82750a3e 0x3cc3ee864f08aa 0xb1c3f386750fc2 0x1f6c0cf80770fd6) (w 0x1c440e240778fc2 0x309c0ca849d064e 0x1f9c3f18e7d07f6 0x1b9427085890b0e))) (q (q (w 0x3cc3ee864f033e 0x2fcc2c38f74832b 0x5147c88ab30892 0x192413f82e109a6) (w 0x34c43e18ccb04b2 0x193c0cf845508f6 0x19d43f080f30fba 0x6543f582c70fce)) (q (w 0x15c3f0807701aa 0x15e3ec87db00d2 0xa0a034c0c91345 0x22c203bc2e9189e) (w 0x139c106839d073e 0x228435a837509ca 0xc2c332867714c6 0x9dc76c419582fa)))) (q (q (q (w 0x36d436c85930fce 0x389c00781950d42 0x24c406c80d711c6 0x51c3f58069194e) (w 0xb8432785631df6 0x1f7426982e905c6 0x39dc3f5419581e6 0x3e3213ac6650cea)) (q (w 0x138436f88610b12 0x612163c6a90616 0x8c426f83d30f6e 0x180c0e28609184e) (w 0x164c17482e307f6 0x1f9c0c2c2e10d4a 0x158c16387eb0da6 0x134c3f082750d42))) (q (q (w 0x3cc3ee864f05c2 0x16ac62187e68d5b 0x1ab43eb8b5b0fc6 0x1f8413a86a50b26) (w 0x26fc17084d3032a 0x3cc3ee864f112e 0x9d617489be832b 0x15e3ec819500ad)) (q (w 0x65627088611a89 0x364151803f08c5 0x329c60689308d5b 0x193c2698e068dfb) (w 0x18fc3328c6a8e23 0x13c25847178c6e 0x161c29d8d0307e2 0x15ec1f0839c87e3)))))) (q (q (q (q (q (w 0x11444b1834b0afe 0x18dc32086790cee 0x12c62c3853b0c9e 0x37f430d80e7183d) (w 0x3ae417f82470bc6 0x193c2c48ed1172a 0x1c8e269819f0cc2 0x9f23a9c6770739)) (q (w 0x6fa3acc155137a 0xd2c1ce48598476 0x191c0738e1890cb 0x51c4fb8f2d0ace) (w 0x178c0d281d90cc2 0x16240cf86e490fb 0x36d41aa8d528dcb 0x33c46a6811f00f2))) (q (q (w 0x51c32782f70f12 0x29441e68b5c9173 0x15fa464c4631132 0x191c43380e71f0e) (w 0x19840d289f71462 0x6a4073805291c7 0x3c03383750112 0x114403a807110ca)) (q (w 0x190433b811f00d2 0x193c50082f70f12 0x11441a8800e80cf 0x28c4324827101ce) (w 0x19e327806713ee 0x19c2c888e31171 0x51c62b4067828e 0x1e263b083488113)))) (q (q (q (w 0x3ae439182c110f9 0x117c10888608e47 0x25f243ec8c91132 0x226626986770852) (w 0x1d4e46285670ea5 0x23260aa814f1a31 0x10846cc835b0eed 0x238e22f846314a2)) (q (w 0x2322493c4d314f1 0x3df438848c984b6 0x3c9c38849558cea 0x1c4633a84d310de) (w 0x1c8a07fc0ff0739 0x2312391c64f09a6 0x5f467949619dea 0x20c190822692cb))) (q (q (w 0x2bc42f6819b048a 0x27dc578497d828a 0x17144cf49a3828a 0x141c2878fb893ef) (w 0x34ac6388be11a1a 0x28c632c86750da6 0xca43588e7f0c09 0x1d12528c30d060e)) (q (w 0x2a5252ac27d029e 0xffc2394a7983d6 0x1c841b184738286 0x31437f87010dc6) (w 0x131416080668e03 0x89c1708cda80cf 0x16fc04585ef1b6a 0x1df22dfc1d9073a))))) (q (q (q (q (w 0xe7c3b98dcd10e2 0x80418d8a630b7e 0x1f8c45c8a511c6e 0x2264033871507e2) (w 0x118426c84e506b2 0x97c05280a308be 0x15c05e84550846 0x3cc3ee84c50c9e)) (q (w 0x1f643f587e707aa 0x36c22f45bf827e 0x1d4438484e50842 0xfd40a1871f0e3a) (w 0x6c009838d13e6 0xa5c2df87010002 0xf543f0805701e6 0x298a2dfc7eb0fce))) (q (q (w 0x9f41c480f106b2 0x1c0400d80190026 0xc2c49880d702fa 0x16fc3ed825b194e) (w 0x1f84262864f00ae 0x1f9c1ea80f30fba 0x1aa078c7d90fd6 0x165c71b86090482)) (q (w 0x12bc3f183f5075a 0x139403383f10ee6 0x97c051845f09b2 0x2f422a80c50846) (w 0x1e3438286fb07aa 0x51c3f587e7096a 0x3cc3ee868301e2 0x19e3f080570fb2)))) (q (q (q (w 0x1dcc272842108bd 0x4c06d838d07ea 0x19c00180010036 0x1bc41ea8057052e) (w 0x1fac07887e7096a 0x1ce437e40678fb2 0xba411e82310e8a 0xc2c197833105c6)) (q (w 0x1fac2b180670fb6 0x19e07887e70fb2 0x13942108fc310f9 0x1f7422a872280d7) (w 0x312078c6d901e6 0x1d4a1d6c6e30dfe 0x9f41708d55028e 0x36406b83ad0032))) (q (q (w 0x3c43ed825b194e 0x3cc3ee84c500ae 0x1fac03386d90fb2 0x6413e40678fc2) (w 0x4c1d640f1875a 0xcd422f8a6d0146 0x113422583630832 0x11ec73e849d1b1e)) (q (w 0x1f7405e845507f6 0x38b21f8c4e10a22 0xfc43f344af8846 0x1f7432787eb00ce) (w 0x2bc21f8c0f300ae 0x1f0c6d385bf828a 0xcd422f8e3501aa 0x22fc22586490832))))))))) (q (q (q (q (q (q (q (q (w 0x2f407987dd09a6 0x144422a847b09c2 0x1bf6314827c8df7 0x15c37286fb0fad) (w 0xb846478ab28dcb 0x64225864104fa 0xeb426988bf0022 0x115423d87dd017a)) (q (w 0x1ab4257851101e6 0x1b943ed825b09c2 0x1fac02b806707e2 0xec4a540678fb2) (w 0xd8e1b1805908c6 0xeb47e0842308bd 0xc440bf891a87e3 0x1f7432789268dcb))) (q (q (w 0x25f237dc06701e6 0x34c43e1870189a6 0x3cc3ee864f017a 0x268c3e147158cea) (w 0x22fc16086491a62 0x1f7432780bd09a6 0x11ec38a867501e6 0x19c37d87e108aa)) (q (w 0x19c7a087e700ae 0x348443287e28e2b 0x16fc21487d714ba 0x22fc38081850896) (w 0x11ec69887c309a6 0x1f74327856308aa 0x196433a86a901e6 0x15c05e825b0fc2)))) (q (q (q (w 0x1c543ed86fb00ce 0x193c70587e70fb2 0x19c32c80f30fba 0x6161f58eb080af) (w 0xdd42c183e700a5 0x1bee03f809680a7 0x1adc4c6866511b9 0x1c5606c8ac08e03)) (q (w 0x1d62390c9bd14b9 0x306434e88390b26 0x1ee405e8a5e8e47 0x240a3a9c64f1cce) (w 0xce40358dfb154e 0xa0c314825f0036 0x1ae0aa8a5d0f72 0x5543dc89930505))) (q (q (w 0x21f61e98b728efb 0x26fa45cc0190759 0x30e2078c25b01e2 0x96c52e48bf8c9a) (w 0x2216041888491bb 0x33fa481c25b1af1 0x1172493c5ab0b0a 0x2f4733494b8c4a)) (q (w 0x10643128a0292fb 0x268e18c8c7a9327 0x215a4dec4290c95 0x7c430c4a038c52) (w 0x34321ecc3d90b66 0x2822528c6750642 0x19dc4324a5f8c7e 0xe722a2cc190a8a))))) (q (q (q (q (w 0x19043914a85897a 0x1eca391c64f0ea6 0x164c2288ac1866a 0x1a843518af18c82) (w 0x2f439182e115e7 0x304a391c64f1cce 0x297432086270f3e 0x554262864f0ea6)) (q (w 0x314c57886a08f3f 0x399c05e879f05c2 0x291a3cfc4c50c9e 0x291e3278451017a) (w 0x2bc62af8e8508a1 0x197460883d911fd 0x13cc63843d98bca 0x2d7628787829603))) (q (q (w 0x36325b9c42110ad 0x32e40ef4b958b8a 0x18fc33c841b1536 0x1f9254dc58b0b56) (w 0x1e0c0ef4be19b1a 0x10a42798ca105a6 0x2f74451886f073a 0xb4e262864f0fd6)) (q (w 0x2225f9ca510d99 0x3036262808989fe 0x362a2a2ca9b0a89 0x271254dc8570c4a) (w 0x39bc3f14c1f9a72 0xdd42c14c4f8fae 0x362a62bc5ef034e 0x18ec2284c6b8c4e)))) (q (q (q (w 0x32e648081be9943 0x2c3419c8e4915d9 0x14dc0aa8b6d14ba 0x336e27e8d3a9993) (w 0x61c1b089df0f01 0x277e18787488f03 0x294419a8ca11329 0x193c2c9869b0a92)) (q (w 0x2944269887a94a3 0x294617089bf017a 0x328663d8b5d1dc5 0x227c35085b31f7a) (w 0x14dc6c685c514a2 0x34e2528c6750c9e 0x38745298a070606 0x29443fb8361030e))) (q (q (w 0x60c58785da94a3 0x27e46c688570f5e 0x18a4053801b0dce 0x227c1708a5d0506) (w 0x3a8c5b68b0d0b26 0x33c629b86a902aa 0x338618f8ce11b19 0x33c62fc8cf10fde)) (q (w 0x29446788f391029 0x2972528cbdd0c9e 0x33c632787f91aa2 0x31c24aac67512aa) (w 0x96c4aa88431c02 0x227a4aacbdd0cea 0x10a42c9839d07b2 0x9643138d910a96)))))) (q (q (q (q (q (w 0x1fe4678881702aa 0x2f7433a864f0a7a 0x33c633a8d5487b3 0x6c5bc8aa70ddd) (w 0xa0c314825d04be 0x33fe0aa8a5d0f72 0xcb467f8f410fdd 0xf64695830319e2)) (q (w 0x20521ecca5112aa 0x25541ec88430e22 0x31e43f643d994a2 0x1b343c18d6c8e23) (w 0x25566f687108fdb 0x12f45d089a30739 0x201c70087350f06 0x1e0e5188bdd0cea))) (q (q (w 0x1cd24aac64f12aa 0x31ec1ce84bd0a0e 0x2f744aa88051ed2 0x268e670880092ab) (w 0x2e5433a8e010fd9 0xf644aa8bdd1346 0x1e0e1ec864f0f06 0x234c3cc8e630739)) (q (w 0x201432e8b7f08f6 0xf644aa8783102a 0x21821ecc45517ba 0x281c4318857053a) (w 0x11543ff89af0f07 0x33223cccd710fea 0x363431484210ba2 0x134c57947ed90ae)))) (q (q (q (w 0x2d6c52e80bd05c2 0x201612d864f0ffe 0x24541e6820d10f9 0x24c459588610d72) (w 0x38dc40284e10616 0x38e23ccc25b0f32 0x174c59788058c52 0x27e46c6886310ae)) (q (w 0x1fac27087ed1656 0x213a3f6c5f90d06 0x25563f6827300ce 0x1fe613980670ff1) (w 0x1ac06d86f110e1 0x264c553845f0146 0x399c75c80bd0402 0x13842fc864f09a6))) (q (q (w 0x1fb44aa87f902aa 0x1ae1ec85f90f32 0x1ac3fa84d30e45 0xc0c16082ae80d7) (w 0x20540be80d510c2 0x1e04503886310ae 0x36e3fb84e104e6 0x212406d80671085)) (q (w 0xf64139806b1072 0x36e63c87d880d7 0x16c74f406b80d6 0x17643d786e70e82) (w 0x1ae47198dfb041a 0xc2c25780d910c2 0xf665958ded10e6 0x1c82391c05d10b1))))) (q (q (q (q (w 0x1a8443d82e10b26 0x1c8633a81550c9e 0x35b23c0c0d10fb1 0x1e6633a8c7b16ba) (w 0x1ebc5468b930bb5 0x1fde5ac83f08fdb 0x1c54257830f1e8d 0x2ca471347f984b6)) (q (w 0x12bc3fc827d0e2a 0x6cc37e47f984b6 0x186237eca0710ae 0x147c19983eb0452) (w 0x21ce20487c290b3 0x186449582490f85 0x171442c814110e6 0x21943f584e10d66))) (q (q (w 0x19042d58cd1148e 0xb8460c86770cca 0x32d44064873915e 0x21cc388495599a2) (w 0x9247b589f48e23 0x21640a087c51256 0x390c40086b30b8a 0x16ac3278927100e)) (q (w 0x22bc1708c190cca 0x1c44439895509c2 0x1ae03584d318f2 0x1f82388c24903bd) (w 0x65c0dc406b80d6 0x1d4c40647c5837e 0x2eda400c8490ffe 0x18a412f88770036)))) (q (q (q (w 0x1ee40aa8a5d0506 0x33fc40447f98ff2 0x2002403c23d108a 0x193c43d869d0c82) (w 0x1f6462787e49003 0xb84400859300ae 0x1dca400c4d318f2 0xccc6a585ff1b92)) (q (w 0x1fec63c88068bff 0x147c6e98d5b0bfe 0x20222ffc4e10666 0x201e42287f918f2) (w 0x171c3ec8ce30fc5 0x3cc1b18ad30fee 0x17fc403823d193e 0x31e417087d709c2))) (q (q (w 0x18121b1c06b1002 0x17fe54a88b10422 0x134c35185931885 0xd8c3eb87e71003) (w 0x367c1d6436380d6 0x2d2c12d8715030e 0xeb2403c187137e 0x188c6234809895e)) (q (w 0x27243108a26901b 0x2724310885690b3 0x19ce2f8867290e7 0x1b32493c06b0fcd) (w 0x16dc30285c51c02 0x1fac269887b0b26 0xb8411e832d0606 0xb0442c87e492ab))))))) (q (q (q (q (q (q (w 0x327c3ed8c7900ce 0x8f44aa86a909c2 0xd8c17089270fae 0x21661088b8286c7) (w 0xd8c49388010fad 0x20ec403881286c7 0xc0c2e28e251822 0x31e4401832d0c0a)) (q (w 0x3cc43d886f0b26 0x210411e867505c2 0xd8c3fa806b107a 0x163c7a2480189a6) (w 0x193c2b18a290b26 0x1d643208b3490f7 0x20ea3a9c64f0ea6 0x1d4c41c805710f6))) (q (q (w 0xb8463c82ff1006 0x1ac41e823d1002 0x20ea3a9c3630fea 0x134c3a9475980ae) (w 0x193c6a788408ea7 0x1d62400c3630ea6 0x8f440085931452 0xd8c13987f5107a)) (q (w 0x31e4351880300d6 0x1ae3a9836309a6 0xccc19782390a71 0x134c068829a86c7) (w 0x1d4e12e8a5c8537 0x1d6602d834114d9 0x1fd62698d4d1565 0x3562400c3670e75)))) (q (q (q (w 0xdc3fb480380fe 0x5547d88925037e 0x6e439f8196806f 0x17640a88e9f0f6e) (w 0x99a420c8a1132e 0x18ac0dc80ad02ae 0x1fe442085370ad2 0x117401e8329064e)) (q (w 0x99e18688a108be 0x1fe642b83811f41 0x54430f8537132d 0xeac58c83a70a92) (w 0x249e17e8ae09083 0x36ec73f88710ea5 0x3ac23a9ceb11306 0x28ac30249558b2e))) (q (q (w 0x26be21184609347 0x1f64493c0d1124d 0x4fc5bc83d9006e 0x1e9428e8b2b09a6) (w 0x1d3c55787730fd6 0x1f5c32780f30d06 0x144403586d30bf2 0x1adc5958266806f)) (q (w 0x146c24187eb0d66 0x1faa1ecc4210a3e 0xf64210845d0ff2 0x17e4288806b0da6) (w 0xdc28e84830fae 0x2a041338dc887b3 0xf643f58b2b0cda 0x17e43eb80370842))))) (q (q (q (q (w 0xde288806b0da6 0x193c493426796a2 0x174440043d989a6 0x1fac1ec80670fca) (w 0x1b4c01b8267027e 0x1eca01bc51100d6 0x146c3ec83a50742 0x4fc3f5884107b2)) (q (w 0x1f5c01b838f1ba6 0x144403586d30bf2 0x99e27087ea806f 0x144403586d3006e) (w 0xac21ecc7e7006f 0x197418f8df104b2 0x3a8c0be87db0fee 0xb043f289831ae2))) (q (q (w 0x4fc14d80570fb2 0x3cc1ec823d184e 0x1ac01b86df0fae 0xfdc4aa43d98a22) (w 0x2abc49d47b38fce 0x136c01b84df0fce 0x1fde34180f307b2 0x1d4c3fcc29b0fb1)) (q (w 0x1dcc3fb813f0a2e 0xdc36f87d70fce 0x136c26f851100d6 0x1f5c01b87b307b2) (w 0x8442ec40378fc6 0x188443083d98d66 0x156c29d858e8bb3 0xcd42c9814d0abe)))) (q (q (q (w 0x17450a8609037e 0x31341c44753847e 0x1ece42b83610832 0xd8431288a508c5) (w 0x6a412b47f790ae 0xfb455748018b0a 0x374c28f80f30d06 0x1f6c400800e9083)) (q (w 0x3f144d687e50b8a 0x1fac42b8dc91142 0x144422a847b0842 0x11741ac8483093a) (w 0x1b4c28e88410842 0xdc288806b0fce 0x1b4c1334801984e 0x61c6d142678fce))) (q (q (w 0x1ed418981b90c0a 0x7440f481ed0eba 0xb0c2ff8a830ee6 0xb8433a88ad07ee) (w 0x8f454986df0662 0x136c3eb82670bf2 0x1a0c40084e109be 0x14fc288806b0c9e)) (q (w 0x1643714267806e 0x11741c580170846 0x12cc1ad8deb0f0e 0x3d8418943f7955e) (w 0x1d747ca81d303d6 0x17743d787b70f0a 0x1084108845f10ae 0x7141fb832d0726)))))) (q (q (q (q (q (w 0x146c758849d0756 0x3cc34183fb15a6 0xc4e3548675047a 0xe7442b8c570fc9) (w 0x18ec20c86450852 0x16fc225844d0696 0x134c4d6800f0c9e 0xc9c37e43939f8a)) (q (w 0x1f643f287b30e02 0xe4c05e80d100ce 0x1444327845508f6 0x1fac26981410f86) (w 0x1f9a033c6d30b56 0x1f5c03386df0626 0x14fc288806b0c9e 0x1f9201bc267006e))) (q (q (w 0xbf402b87d9100e 0x164c4cf8ab30fb6 0x32bc75881c50b8a 0x134c33a86d30fce) (w 0x138428b87d70fd6 0x3cc133803709b2 0xde288806b0c9e 0x18942108d471b15)) (q (w 0xfb450388570316 0x1ce4748877680cf 0x215c3fb86210842 0x99e06b8f0280d7) (w 0xc0c63d88990739 0x2f7444482e1065e 0x3b62189c64f0da6 0x21e41518309060a)))) (q (q (q (w 0x1d441068c008727 0x25421fbcd8d13f2 0x117e504849d05c2 0xe2c1c280170691) (w 0x3a9c6e38d948bff 0x27e429b85cb0716 0x1bf61fd83611b1a 0x1c062ff87631c09)) (q (w 0x1d762908385074e 0x38143748267135d 0x3c1c1c283410672 0x108c79a478586c2) (w 0xd8478383ad0f0f 0x1bdc3c386e68f67 0xe141c5801700be 0x160a3c3c3611e0e))) (q (q (w 0x21c41b147f78c7e 0x1e7422543638ee6 0x11ec06884d3156e 0x147c61380668f3b) (w 0x1f9435488019ba6 0x1d72403c27300ae 0x1f9a3c2c3610f0a 0x3cc3c283fb0626)) (q (w 0x9cc02b84d30fca 0x19a189c80709b2 0x6bc3c383f307f6 0x1f940a086a9006e) (w 0x19e13980570626 0x1f9403385170f0d 0x9cc02b83130282 0x1f92033c037035e))))) (q (q (q (q (w 0x309c40087e71f02 0xc4e03387d90d52 0x2f7439a87991509 0x1e7455947358da6) (w 0x136439a82fd0f0b 0x144422a87d90626 0xc4e0338675006e 0x134c17e8cd10f09)) (q (w 0xc4c09f87d90536 0x144422a867500ce 0xb1c63c4067806e 0x11742b487e500ae) (w 0xc2c71988610d72 0xdc28887eb09c2 0x3bd4444406780ce 0x237c163c64f0537))) (q (q (w 0x147424e80670fb6 0xc4c03587ea8627 0x9cc02b87e51ba6 0x1ae0338037035e) (w 0x233c0ce8bc91981 0xc4e52b82bb055e 0xaec18988ab180d 0x234401b431394ae)) (q (w 0x1ac3ec80670fb6 0xd8437e875c80d7 0x3cc02b87e507f6 0x1b4c3f38037035e) (w 0x19c3ed84d915ee 0x1bf603584e10fd6 0x295c52c88ab1791 0x1fac18f86fd0576)))) (q (q (q (w 0xdc341806b09c2 0x324a035c0670fb6 0xd8442b8d8f038a 0xfc237ec64f07f6) (w 0x1cd613f827d0032 0x19d416386fd0fcd 0x1ac26980670fb6 0x1bf63ec80570fca)) (q (w 0xdb439ac3270e69 0xdb643b846311de 0x18944308b0b0e69 0x1fac42b836d0c52) (w 0x15c3ec87e50dfa 0xdb6035806701e6 0x181c00782290f79 0x171468e80e101ce))) (q (q (w 0xb1c4cf87e71ad2 0x1fac33a865d063e 0xdb426c84e10a2e 0x1f0c26988d100ae) (w 0x1f6c035813f0282 0x22aa01bc067006e 0x15c3f2406785e2 0x16ac22f8cd080d7)) (q (w 0x1e7c3f142c78cea 0x31e21b6c6d90fae 0xdb43ec445f8db2 0x1bf6205839c86db) (w 0xdc3f047358a62 0x2bc21b6c36d0ebb 0x22443247859312 0x18fc32086770f0a)))))))) (q (q (q (q (q (q (w 0xdb42d58ccd1246 0x31e43ae84c50c9e 0x2322044c75d0db2 0x6e4184830500b6) (w 0x61c70e8e1f1b3e 0x1e160a4853086db 0x1f646ab87210fd5 0x1f5c26287e30fce)) (q (w 0x1c8663c875d0112 0x32bc6e481e11e91 0x171c1ea887b1452 0x1f6411e836d1aba) (w 0x131434187d70fce 0x2243ae87210a7e 0x1d7476a836d98f2 0x1c846ab87e28e43))) (q (q (w 0x1d42390c0890fce 0x1cdc5148607074a 0xc2c6f181910472 0xec4348307061a) (w 0x27142b88dc90c3e 0x1ffc1ea85c71b16 0x1a223ccc3610ff6 0xe5454a872703da)) (q (w 0x32a46e48caf074a 0x8f41ea85c71452 0x1a0c3cc87eb0fce 0x1c8429f86d5006e) (w 0x1f943ae808906da 0x226214897e806f 0x2f821b6c0e70571 0x1ac443146898b8e)))) (q (q (q (w 0x115c31547219b1a 0x14dc6c68eef0d56 0x1c9e5548a0a8d57 0x2ff23ccc45b1b95) (w 0x14e43a286ef04ce 0x116c473479d860a 0x1e64473479f8862 0x15aa218c5c70862)) (q (w 0x1ae422dc61f08b6 0x171c1858dcb0d6a 0x1b6460682d28f33 0xc2c3558ca685a7) (w 0x1aae3f1825b05a6 0x1aae355845f0fb1 0x131432781470d5d 0xc2c3cf8ca68d5f))) (q (q (w 0x1f9c3f186af0fd6 0x1e7e2e28be08d5f 0x1fac36a850117e6 0x1f8c262864f0616) (w 0x78c00e8dde8f7b 0xb845868b17065a 0x193c66b88a30b26 0x10c43f547fb898a)) (q (w 0x1abc3de8a970ff6 0x3c1c3f186ab0fce 0x10c63ae8037035e 0x2cbc42b88050fb1) (w 0xc1c39086b10626 0x27e43ed81af0606 0x159c39a43138ba6 0x22640a386d90acf))))) (q (q (q (q (w 0xc4c6c646ab898a 0x3bbc26c86aa8627 0xdc16987e30626 0x3042169c4310eba) (w 0x1fac36a886f0f3e 0x1d7426287e30fb6 0x1a243f343138862 0xb4e16983130fc6)) (q (w 0xc4e26285451245 0x26fc13e80190f65 0x3cc45182e104b6 0x1b2a218c4c50c9e) (w 0x16dc3ed865d1e9e 0x151633a8cd70daa 0x10c42a288d30fb5 0x1d743f58cd70b72))) (q (q (w 0x1b64189443185a6 0x21a422d88e68627 0x116e2e3830b194e 0x8e43a8859f1451) (w 0xec0c88de30e6e 0xd841ea89c50ae2 0xc3418385c71b92 0x116c6c5861f10d2)) (q (w 0x1d7418987e70b8e 0x10c41698037035e 0xfac3c28a3a8323 0x140436685c50c06) (w 0x164c55687e70642 0x1fac66b86d51116 0x1f9c3cc87d9098a 0xbec033800e8863)))) (q (q (q (w 0x295c16582bb0196 0x1f6421887db19d2 0xdc0c8875d0626 0x9747cb403785a6) (w 0xde01b87e480cf 0x51c3fa864115b1 0x15ec02883788323 0x39243aa42d38af2)) (q (w 0xa5c15f8c668627 0x116e02b80368863 0x117e22d845f0eb9 0xdb22a2cc3f1b4d) (w 0x13140c8436d8352 0x117c22d875d05fa 0xaec3308e408323 0x3440c8445f833e))) (q (q (w 0x28c1d6419188b6 0x1a942aa82928b3f 0x1a261a8855e8aab 0x1a22218c43108b5) (w 0x9a42a2468982ea 0x3d5400745458fde 0x1abe17e845a8d57 0x30fc4d88b4f001d)) (q (w 0x9a40ef8679062a 0x193c3f785450cc2 0x151601b81910a76 0x1cdc37380a10d55) (w 0x1f6c2b18201032e 0x164c2a88a7a8d57 0x1aac0ef86790d4a 0x6e402d805902fa)))))) (q (q (q (q (q (w 0x8f43308269037e 0x14ec32787e70fb6 0x5342628ccd006e 0x6440b881750a8a) (w 0x10c43578ae908b6 0x3443ae845b0c9e 0x86c0e5443188b6 0x258c0ef8a0d10ce)) (q (w 0x151617e85548437 0x9b4135821b001d 0x12c42a2421b8c7a 0x86c3ae864f098a) (w 0x106c22d816b0aca 0x14ec21885871f6a 0x116c06880370322 0x90c376874c806f))) (q (q (w 0x86e18388b08323 0x29b2121c1411779 0x106e1fd823d157a 0x5743a082e304f9) (w 0x38dc0c98dd70e6e 0x246c54b82a101b2 0xf842f9415d84b6 0x3dfc23a82210aee)) (q (w 0x197436586cd0c82 0x116e19e8bc68863 0x1a42249c49309ad 0x11dc23544b1894e) (w 0x5044dd44d7884e 0x15562f08a3e8a8b 0x11f22b2c63308d5 0x540dc45f3884e)))) (q (q (q (w 0x1aae0bf8eae8c7b 0x1abe3748f9f0759 0x252a390c3a90b49 0x77a39acbff078e) (w 0x1440d5474d849e 0x2f4a3aec57b0af2 0x321c1bd47858daa 0x1e7e02882b88f33)) (q (w 0x1ad23d9c33d162d 0xf8430c47bd9de2 0xd642e28a108fdf 0x464012807a8feb) (w 0x1d7c2c1407b8236 0x19142c1475f8a76 0x200632d8d768ff7 0x2a2a2b2c62d0ac9))) (q (q (w 0x173435c48058c6e 0x12fc044480789c6 0x17ac1b88cf68113 0x16742ca8de09083) (w 0xbb41728dcc90c3 0x196c27c8f2890df 0x1a9433a86de90ef 0x14470b487b8d46)) (q (w 0xbbc7ac488b9ac6 0x1994558846e9133 0xfc2451c6370c82 0x164c34943f19012) (w 0x22960f481b89013 0x1d2a455c4a10729 0x2ea3a5c65701a2 0x2ee217827101ca))))) (q (q (q (w 0x233e40880f3101d 0x16a2468c3ff0ea5 0x21ca2d4c3d30f5a 0x19a466c487389c2) (w 0xdc41048df8cd6 0x140c1ce48ef81e6 0x2c340f381b89247 0xbac196492782a2)) (q (w 0x22fe2d588be9277 0x252e210848108b9 0x17fa4a8c3a71b09 0x12b24aac5950c02) (w 0x221c27449638756 0x20024bfce99110f 0xc2c6e5480189f2 0x26b611e8c0e9313))) (q (w 0x26be225849d0d25 0x26ba4d8c4e10959 0x157a4d7c3350a8e 0x1b4c50449bb8b6e) (w 0xbac61b49c98cea 0x2fc0608f0e9413 0xa1184b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(27,16980287575),(37,126457663250575),(41,609136323133350497794323972231),(43,139103724535895),(51,3689614556259667820550),(52,990909028627644563),(53,139100301344855),(59,29140078297108),(61,66498447197157976790220944),(62,77078097640790622163222678),(68,17114554581),(70,113260906021007),(92,117661972979867),(93,968374535534575763),(109,140754468642868),(120,3099323250600973582342),(121,712789),(127,9224371956932157210771),(128,9224371956933029675195),(146,1004423673317326988),(149,563003285842878496),(174,252570296601175567708568535080),(177,628947897750361596845895303334),(192,9408965512751395758175),(194,114906549289001),(198,88255274419400942389723140),(200,33852062992223840661471248),(202,70126220505421030774784055),(203,10847144912193109417993),(226,626473226745130295438434869281),(227,8301732974134400450693),(235,220455974060076),(247,9445872477612233072813),(261,30239925592079),(267,105015844151468),(268,594274089346039146732810502280),(269,38386715538020300621201452),(283,32988368994321),(289,6510329873),(298,131956429430928),(299,1071984270166769830),(306,391858251249393671),(307,1787976884513071108),(314,30240126902292),(315,69826572550191),(325,846777897163456660),(330,101167217877125),(333,9408979022454189686967),(342,5172633490890096238072543470485671),(343,855785096552431766),(347,9076653869361651949718),(355,633902378470253129724186075168),(356,572019281995890729),(357,1031427681043259561),(358,563000534983155748),(361,74357719601440902302318798),(365,9076897086833086128283),(366,563017031214342189),(367,41543324348218522390642658449754120375),(376,12819292332),(379,16980091054),(384,1135011022027194523),(393,37480427091742696225013806),(401,76774980719650129333895310),(418,6936754982421592703109),(433,279801652587471650594130083872),(436,32989308690452),(438,9076838520244908998791),(457,252556392699817353217094893574),(458,224306412503116),(465,626466274536057191738836697236),(470,378313914779222020),(487,38387453479846891496267846),(489,224854020571180),(490,69826572378191),(492,906210496653181138927253831743),(504,3468379745205874638852),(507,311994743623349231121865490508),(508,563003284902903825),(513,508963388110798895),(522,1026939476591943827),(523,55531042119757),(525,508962289739964424),(530,14757823148216879308818),(536,633902377990552206066352316566),(549,990910679573102740),(551,9002984002601856114836),(553,9261364524272049627284),(557,563012082607071317),(559,1040435979809628329),(566,999917878962077846),(569,10625833545995850620935),(579,68723637968928),(581,698235057862854988289532379194),(585,9298167940976408625307),(587,26391030841351),(598,3542193746401240399948),(599,51682885427219),(600,563017030140862524),(602,1819524076029780000),(604,139103322218702),(608,631425893412187144059192475744),(619,9076811516241478590662),(629,74357830281905344559308966),(631,4649007398023202455628),(668,222105577119788),(672,6510313489),(674,53330340814865),(682,74357830281905344760897734),(685,1062977070777794724),(688,21103522817663573781386730943262277636),(690,1103503968993730758),(691,633901773564549401548370428064),(694,56631426015279),(702,68725181653069),(704,1148557009375387829),(719,378315014492176388),(724,37480722248663321169739820),(735,1139531663681945745),(747,1040432131384615062),(748,110621398472192531379150926),(756,77380144848956864553672879),(761,123159866695891),(767,11953940565911384195142),(798,216195324652363781),(824,62126098341920),(825,1153061707239252143),(836,73753182891143744342892677),(849,1153060608667254972),(851,463909248217432086),(853,17531453724441157293981700),(854,423386197420032007),(855,37782363308647188701167620),(861,77682892848727232232439986),(862,1148555359436914863),(870,1153061708313116862),(871,1135032458745126981),(881,213856219611140),(882,571987392802971689),(883,216055242866692),(884,218254266122244),(885,8191178623127905370262),(886,213858904293420),(887,222652312633348),(888,3318039),(889,224851335888900),(890,7748447747163028619411),(892,3318025),(893,7674566190327542120583),(894,1085491219885859022),(896,247617327813474943094565208134),(897,9003051565391419875492),(898,3318037),(899,3350805),(900,3186967),(902,3252503),(903,131399223476265),(904,1085469776657350801),(905,3350807),(906,391843407506776071),(907,9261310487120478986302),(908,3318043),(909,3350811),(912,13429734148748914237484),(913,2751758353),(914,3318049),(915,463918594536169494),(917,3219749),(918,3252517),(919,77380587552798587014054061),(921,3350821),(922,463918595811434566),(924,3252519),(925,60480052568134),(927,3350823),(928,216057927548972),(929,14646976032994075500562),(930,217707194990636),(931,1297089471992569865),(932,222105241501740),(933,1013430876867567797),(934,1085469776657367185),(935,213861052039244),(936,216060075294796),(937,604187283169807904525403889681),(938,4575067281746565644332),(939,114910844297326),(940,508962289739964421),(941,216195324652478471),(942,609138438975003871658447847592),(943,609138438938101360918879723692),(945,3252549),(946,3318085),(949,3252551),(950,3285319),(951,3318087),(953,222657145061452),(954,218259904036963),(955,217709342736460),(956,224307217989731),(957,572024230469156911),(958,66498890031566697129222185),(959,33853465129440271045066768),(960,14295408692),(961,572013783833829431),(962,631425893449107672498691563726),(963,3800421136335905292304),(964,14315123807345938309124),(966,3318109),(967,14315123785353289572356),(968,12819243040),(969,247606748421128088847904817158),(971,3318111),(972,609136020754362200886062203079),(974,2089303609785568735818189971275780),(975,74356280566225577106915463),(976,454910295165706260),(977,486444288650321940),(979,1112492474403037332),(984,59928551669828),(985,59380540940373),(988,454900949786730537),(989,18135842856281024290144260),(990,572017632728301606),(991,604183654732200676539210301577),(992,8560329705973257527462),(994,88859811120687052333850660),(1000,131951059410985),(1014,970583076095590595141503926313),(1015,77380144848943670346965168),(1018,609139043474784617235405987911),(1019,9261373541367915528358),(1020,9408979013656217124916),(1021,9076870067984168173734),(1024,1148557009174143191),(1025,8191210153272293859463),(1026,1130522268155822230),(1027,572019281593229374),(1028,130300517253180),(1029,1319623416538112078),(1030,572019281391902771),(1056,9408884439714182652111),(1067,56631157776466),(1068,4649079440771954163756),(1069,69827377741886),(1070,34155106153410185635667988),(1071,563009333223923780),(1072,2535581007850779731441294495596550),(1073,56631157776406),(1074,1031444175731146949),(1075,1071984270166614182),(1076,572024230469492798),(1077,77380144857964065217847501),(1078,1153061708313116883),(1079,38388006886672702141603886),(1080,222105442885678),(1081,572019281996030039),(1082,1013422079700615318),(1083,1148557008301646014),(1084,34088551882774),(1085,76473561182726933536538812),(1086,33854018585804027250196524),(1087,9408839395470833500310),(1088,69827377725500),(1089,846776246486589580),(1090,77077913186856835860447377),(1091,3542202753600629358668),(1092,9408979022454189686972),(1093,1148550411634647175),(1094,17114325164),(1095,1148519072331514006),(1096,55531042136100),(1097,1148519072331612310),(1098,69827377872990),(1099,30240126828564),(1100,562979093835259945),(1101,9664602161),(1102,69827377872958),(1103,9445881522748867313852),(1104,69827176415287),(1105,9261238420729274294334),(1106,274745968568901670),(1107,387322213545590788),(1108,30240126607365),(1109,15053106167432971141196),(1110,5132068673494926788620288161873952),(1111,9445872508951536042172),(1112,3320765255823988736044),(1113,1148550412171165868),(1114,7932928714643804070023),(1115,9002970478057333629075),(1116,378322711073669126),(1117,1153060609606779061),(1118,77380587606836832189685934),(1119,1139543212379906212),(1120,105015844151461),(1121,9445872508950931939516),(1122,1153060609002676412),(1123,14295687315),(1124,1764713253186938012756388855562244),(1125,8781695141206178586793),(1126,1139511873076895878),(1127,117661972742198),(1128,73753330465064441470066705),(1129,140200551833772),(1130,125352715100269),(1131,138544975421525),(1132,56631627382820),(1133,1153060607592603709),(1134,454896551404675113),(1135,4612240023311276949550),(1136,1139534415481462938),(1137,4169419075903608242180),(1138,46733808001044),(1139,572019281996005438),(1140,1148557009979449525),(1141,1153060608667254963),(1142,67623992074276),(1143,139103254085719),(1144,7932928714643804045462),(1145,69822679760934),(1146,74357940935341591244529842),(1147,201766424133708),(1148,33854018585810625662386222),(1149,90712930852902),(1150,13221101638),(1151,9445881522749001547998),(1152,9664012297),(1153,463901001746030614),(1154,255033179546521786635035754500),(1155,623995533130310267332200071364),(1156,139100905971886),(1157,563003286044147789),(1158,5172623582532897940802930366758982),(1159,32989040255012),(1160,178676679950412),(1161,563012082606768164),(1162,572010484829143110),(1163,16980336855),(1164,9335097462319832735908),(1165,34088551882790),(1166,486444291267928132),(1167,74357940746170613403664532),(1168,75566866777478066511241399),(1169,1148540514956067020),(1170,454892702644117542),(1171,463926289976598566),(1172,6494042131851214160008),(1173,1153060608197492910),(1174,14429888659),(1175,69827377856604),(1176,69822679785510),(1177,54431530385428),(1178,76473634987712128990462130),(1179,454917442998018089),(1180,8855464076159572877366),(1181,68723637919792),(1182,633898146676441616215547707565),(1183,9445818464106941382829),(1184,77078319244940828349309135),(1185,833265998501306502),(1186,140204578291884),(1187,68723033899040),(1188,68727664943149),(1189,51133398310982),(1190,38388007008284184792236081),(1191,55531511914578),(1192,6241755206),(1193,130300517498972),(1194,802222928558244474498673328177),(1195,38085258954455229361668140),(1196,1026920776303419446),(1197,563017029805252677),(1198,81919790981188),(1199,9002857885867559002276),(1200,9445881522748665733303),(1201,4021822604766240997454),(1202,8523251547150365376551),(1203,490925348289396781),(1204,224857711657009),(1205,553977392339886100),(1206,68725651185684),(1207,62128917102660),(1208,495452588020785190),(1209,4612194984565687418948),(1210,12685058222),(1211,68725651431484),(1212,563000536661000252),(1213,55531042111558),(1214,77380587498711402630520873),(1215,309515538740493089512981381196),(1216,73753035317191154129543332),(1217,508962286787174438),(1218,9002839869819446468756),(1219,8707709976289488437393),(1220,69826370789398),(1221,108307600261140),(1222,69825297104947),(1223,436895898602676292),(1224,122602056810528),(1225,73752592523232903128834084),(1226,9445881522749001547966),(1227,38387896282777701094899756),(1228,30240126844950),(1229,8560320698775009263749),(1230,563017031214735452),(1231,1148555359906676919),(1232,454892702174330888),(1233,631424986976067842365536960560),(1234,7674638263316085088398),(1235,68725651243059),(1236,9076653869361651695667),(1237,72845455256526777146785932),(1238,563012083211083817),(1239,534854477731978009061391564837),(1240,314465485398202206778110361676),(1241,1148553160883421371),(1242,990912327162527892),(1243,9076811516241478590614),(1244,631423777755100320911433457798),(1245,76473561133181838802059428),(1246,75566940623001157109457074),(1247,32989040254996),(1248,9445818464106941358256),(1249,60480052420678),(1250,495452589698629654),(1251,7674638264415596716168),(1252,1148557009375502524),(1253,8117414164280642797713),(1254,77077544414117043620905126),(1255,74357239914028594649227462),(1256,972895730301067411),(1257,56631627227183),(1258,74356280539203979342659716),(1259,846777897162416149),(1260,1144046262788087982),(1261,8117414164280978440340),(1262,38387490413869084560539692),(1263,14905541203348301398060),(1264,8781695141208258961583),(1265,572019281995808830),(1266,9445746394417134698656),(1267,77380144799408473029337248),(1268,563017031214735420),(1269,9076870067985173766183),(1270,9076838540034976899143),(1271,563012082606833700),(1272,972894630654935133),(1273,62126970511368),(1274,8781474434586324025489),(1275,1148555358832615535),(1276,56631627538470),(1277,131398552535110),(1278,70126147029208503723458613),(1279,121504558719036),(1280,9335178527112722571438),(1281,56631157776435),(1282,75564874335436931207626906),(1283,56631157776422),(1284,572025878663045173),(1285,56630687973398),(1286,9076843046387410083975),(1287,572025879736934494),(1288,25995041347460474903633926),(1289,1022418282630906004),(1291,62129655119889),(1292,60480052453414),(1293,8191178622027588354193),(1294,8449437547608159715461),(1295,9076874545743393079471),(1296,9076626847213997645974),(1297,76473819184913246393303190),(1298,8523251547150365401238),(1300,572019282331623472),(1302,74357940935336641697374386),(1303,74355727132368819156926515),(1305,8117414159882596286597),(1306,56631627399206),(1307,9335151500565008048237),(1308,4361173682034490242070852326752391),(1309,16107307089),(1310,1139534415213011092),(1312,77380661402831873436532908),(1313,9445881516150925017260),(1314,9261364533069014925476),(1316,9445881518899099713708),(1317,125355601207437),(1318,68727060865041),(1319,76473782561661419192287405),(1321,495452588557656105),(1322,119685870012375052243550249),(1323,959367338091946117),(1325,63777626210742464689619076),(1326,454896551270432809),(1327,9445872508951536099516),(1328,563012082606710825),(1329,9261305965378909757502),(1330,9002857885867424759941),(1331,76472970819332340091977876),(1332,563009333827960868),(1333,3136320334185749331972),(1334,62128917086216),(1335,508960090381459488),(1336,6936804533558808641621),(1337,382843355748802580),(1338,563000534983155732),(1339,31131979875570177766735876),(1340,37480722248671019093557285),(1342,91812442480676),(1343,495452590436704297),(1344,69825498669118),(1345,1837530776884428881),(1346,1139532216055480524),(1347,12147925126),(1348,4575301489820795904048),(1351,140199880671404),(1352,9445881521099398504638),(1353,62126433837088),(1354,37480722248671019093557292),(1355,47832917008403),(1356,11678351515),(1357,60480052510807),(1358,53332421550148),(1359,572010485097603104),(1360,1148557009375387838),(1361,1153061709319692351),(1362,9445881522747390746814),(1365,9408965512753074126959),(1367,4575211414528975290444),(1369,1139548160517644476),(1370,463924642386993193),(1372,77380661434362020106969276),(1373,8117540287063797440645),(1375,69822679752751),(1376,887268506998317097),(1377,74357203047562045128589462),(1378,6494033124651959435400),(1379,121510263562372),(1380,8265141262350884061334),(1381,68726725247029),(1382,572019282331623504),(1383,563012082607079492),(1384,572025879736918076),(1385,62129789739056),(1386,131399223615536),(1387,563012082338537504),(1388,68916889244808477129744544),(1389,563003834994483255),(1390,68725651243067),(1391,9408965508355497582782),(1393,508963389318750249),(1394,69827176046639),(1395,69825296998447),(1396,9002857884217284788372),(1397,59380406648917),(1398,37480832969667857997201452),(1399,9408979015306290380975),(1402,9408979023553701462238),(1403,1153061709319749815),(1404,9408979020803647135934),(1405,463909248687333417),(1406,968374535333134468),(1407,118209782145156),(1408,77380661420846272550281435),(1409,247725470584791078),(1410,68725651152941),(1411,68726255427661),(1412,8389361723),(1413,56631425687559),(1414,59380540940324),(1415,56631426277455),(1416,1153061709319692471),(1417,105007051849766),(1418,77380661380308928101482672),(1419,59380540940356),(1420,55531578957860),(1421,9076766462650871070886),(1422,968378385771675814),(1423,61028264697864),(1424,9003096605238333579460),(1425,37480832969669508069965873),(1426,33853944789819433645621292),(1427,2515296119950599907164331102814244),(1429,8523595835),(1430,463926292661289037),(1431,56631627014151),(1432,9003002018100078477460),(1433,12684083232),(1435,1819524076835577909),(1436,572024229395554336),(1437,68726255132717),(1438,69827377455136),(1439,37782953708079925550268453),(1440,563009333827764284),(1441,108312969494662),(1442,4612140933121606918180),(1443,216060074876946),(1444,4501446957881608257557),(1445,22542538678277),(1446,77078319285472674971369662),(1448,53332622827552),(1449,990910129817288885),(1450,9261094287949012394078),(1451,972895727079120967),(1452,26391030702085),(1453,454893802491289620),(1455,572024229395554366),(1456,69826370846779),(1457,9408979023553701355727),(1458,1837521980522930254),(1459,8892262985418631422092),(1460,1085494518219399313),(1461,73753035317191154599231620),(1462,463926291520200745),(1463,33853944789827131569438764),(1464,33853944789827131569438781),(1465,56631157809239),(1466,9445818460806795624557),(1467,68725651497020),(1468,222105241526313),(1469,69822209974304),(1470,8892375605650314944687),(1471,1148557009375109293),(1472,604183656060510370532804591776),(1473,4648863265240792809516),(1474,9408947493957323702462),(1475,3320796782121629925382),(1476,9408979020803646873781),(1477,9076798001594171441302),(1478,38386863166017186210103340),(1479,50583642480708),(1480,9335151509363249086651),(1481,463926292258414633),(1483,7674638256168252850309),(1484,73752887684684622807072900),(1485,1139543212245655733),(1486,9445872508951535780027),(1487,37480869804610860333277262),(1489,73752444949314401466892296),(1490,4575224926977527521358),(1491,633902378211985201893505482950),(1492,9445881518900375175340),(1493,1824027674583752780),(1494,1783495277937418316),(1495,1148536114828992690),(1496,9076626847213796114471),(1497,906210194089666827543604756526),(1498,563012082606932016),(1500,77078245480477032680317118),(1501,1080987069898653895),(1503,9261364504478491115668),(1504,9076798001593969074199),(1505,70126220933327874010955926),(1506,9297978721614351212598),(1509,68726725247067),(1510,68722698330144),(1511,906210496653181138926179958844),(1512,633902378359595187678180262094),(1514,67103352950434537419497510),(1515,8523395679932774531204),(1516,1148536114828992693),(1517,8117490733720645304465),(1518,9445881522748665798861),(1519,8892267488468502978700),(1521,959367887847833774),(1522,6493974569610130817159),(1523,53331616104480),(1524,8412548563055132721192),(1525,279253416621113366),(1526,9002970478057132277924),(1527,463926291117498400),(1528,68726255534157),(1530,56631627604047),(1531,463924644199129120),(1532,2990405),(1533,56628540227631),(1534,463901001544548359),(1537,77380144799411771899764896),(1538,1148538315999994054),(1539,100615448477828),(1540,68727664902197),(1541,243207025469734916),(1545,76473782561672966145056988),(1546,7584186385),(1547,122601385640006),(1548,9445872513900143747292),(1549,563012082606833724),(1550,563012082606972988),(1551,633902376145341804362129260566),(1552,55531042029576),(1553,130298906689604),(1554,7010591510958125006983),(1555,62128917299232),(1556,62129655521297),(1557,74357424381469331744276614),(1558,62129319985231),(1559,56630687957060),(1560,7674638263316085088392),(1561,76473782561666368001245357),(1562,73753367372096930460377261),(1564,9003096605238333579428),(1565,1247550429136035916),(1566,100615448576132),(1567,12282159236),(1568,7969961830873688367239),(1570,55617339985305522233745444),(1572,37480832969667857997201445),(1573,222852783928990245327164710916),(1576,55531914567716),(1577,9445872506202488479932),(1578,1031425481885761669),(1580,55531511914516),(1581,68725651120160),(1582,52232909922324),(1583,131404458352765),(1584,75566940623003906559590578),(1585,906210194089666827543739220009),(1586,1139534415213011077),(1587,139102516609205),(1588,9445881516150320775343),(1589,60480052453427),(1590,572024230469533743),(1591,77077913344508114605703313),(1592,9445881521099398504670),(1593,73753035317191154599231637),(1594,9445881514501254799550),(1595,9445881516150522241214),(1597,1153061708514320574),(1598,69827176136751),(1599,9335065929974743187604),(1600,9076770979996205965462),(1601,53330475032593),(1602,69827377741879),(1603,9076798002144061571207),(1604,9076838537839242788999),(1605,9335137996365948010660),(1606,1153061707440685272),(1607,1139543212782297220),(1608,572025878663061559),(1610,74357129229057803783684231),(1611,572025879736934462),(1612,77380144857966262831538351),(1613,138554573168781),(1614,12483657775),(1615,69823015346224),(1616,1153061708514320556),(1617,1153061706366836926),(1618,69822679760918),(1619,69822679785494),(1620,7584202769),(1621,1135039063399170237),(1622,9076798003793396162695),(1623,62129789599785),(1624,68723033915428),(1625,8892253978219376681096),(1627,1148557009375502517),(1628,79168058761252),(1629,128108541542441),(1630,77380661380308926557970608),(1631,609136020754362200886062203014),(1633,9076798003793396162710),(1634,62128917037073),(1635,130299711848496),(1637,1148518522240155798),(1639,7932955736241568268438),(1640,1148557009375502556),(1641,13503584177088541343783),(1642,9335065929974743187652),(1644,37783101318059662709833774),(1645,1148557008704381135),(1646,9335178535360133562461),(1647,8449437548707872800916),(1650,1013431974700957838),(1651,9002857885317668872340),(1652,1031424932129874068),(1653,68723637919776),(1654,1148550408278778001),(1655,255032272667680624427061526532),(1657,8523251547150365376678),(1658,15101305038),(1660,1837528577726980174),(1661,9408924972660920205478),(1662,38386715538020300621275180),(1664,88859848212345678522023942),(1666,9335151509363248971948),(1667,1842018980395655174),(1668,563003285440069692),(1669,959366236768223379),(1670,77380587633871626241040558),(1671,2535603286540910613948541442342918),(1672,279805279438555332391464910852),(1673,62129655373872),(1674,9002826357370961297556),(1675,73752924623204367514050724),(1676,16617114660564635238629881849370001412),(1677,563000534983090213),(1678,131957436235919),(1679,563000534513369133),(1680,1148555360443424943),(1681,828762948495523990),(1683,9002961468658854166676),(1684,9335097462319832539309),(1685,1148557009375518910),(1686,139104261497021),(1687,47834259185671),(1688,9335178535351878426641),(1689,59928753053766),(1690,10805035056),(1691,572024230469492791),(1692,1153061705090981983),(1694,9261373532570748764310),(1695,631423777755100336306609701014),(1696,9261373532570816012438),(1697,572025879535558743),(1700,131406002446470),(1705,9261364524271848161428),(1706,1153060609606721597),(1711,114905475432480),(1712,116561924366501),(1713,1148550411634647238),(1714,9408915964910768808070),(1715,9335137996365679403184),(1716,5172633493308612027649046307143830),(1717,604181238024403678542563123270),(1719,3136216737647807332357),(1720,463926290647785513),(1721,463924642387099655),(1722,454892702778163205),(1725,140754468692149),(1726,75566940623003356736667826),(1727,1153060606586691772),(1728,37782363340203724858834988),(1729,121510263562405),(1731,33539064520742),(1732,56628540219439),(1733,60480052543575),(1734,60480052568151),(1735,604181237950323938583386914886),(1736,77078356151936474907336882),(1737,54432000286740),(1739,4649011904371877331020),(1740,62129185644621),(1741,117110136283270),(1742,1148538315932745878),(1743,47832447107091),(1744,563017029335531597),(1746,234198726703366148),(1747,1040432131183337622),(1748,855785096552431751),(1749,14315123789751604518916),(1750,110016824881920224040419396),(1751,563003286044188752),(1752,990912325283381388),(1753,309519165997522238921022537734),(1755,9408852905719624155286),(1756,9445818456959444689056),(1757,62127776063527),(1758,572019281391935567),(1759,1139534415213011140),(1760,307043285955912527111399260236),(1761,68727664771117),(1762,10256777048639016419346),(1766,38386900045993434027507756),(1767,123709689569425),(1768,140204712927415),(1769,53332622811168),(1770,309514329703929954547395837996),(1772,56631425810439),(1773,508967237542346769),(1774,30225285519868054475153412),(1776,247606143699950350403966746630),(1777,17531416839961858464342022),(1778,56631627522084),(1779,16980353230),(1780,2400521),(1781,53332153065540),(1782,463926292795285545),(1783,999917878961954963),(1785,7231929911395786563693),(1786,1067474069577007252),(1787,572024230469533775),(1789,69824827506767),(1790,72846340961463739788607638),(1791,508966136889974817),(1793,234199826416320516),(1796,9408965508355497320620),(1798,8117526774614708363397),(1799,1071983720276615337),(1800,563003285440184340),(1801,117661570228361),(1802,178674532204588),(1803,1148550411634647206),(1805,4095641109555126394930),(1806,463904850171043881),(1807,463901001410486280),(1808,252558206272996199300352745478),(1809,28715419661567709145317420),(1810,9445881521099197178046),(1812,549493033964576787),(1813,1148550411499913318),(1815,8818584112558756855958),(1816,9445746397715535364256),(1817,572008833883758630),(1818,53330877685777),(1819,55528894382125),(1821,67627347927127),(1822,3394583752918373408805),(1823,56631426146372),(1825,572013783363805225),(1826,60480052314163),(1827,10773132750418941878293),(1828,55531914371117),(1829,69822142816288),(1830,224854221955118),(1831,31131795439656287464644612),(1832,999917878962077879),(1833,572013782222954537),(1834,179771359150084),(1835,37782252628212985899728942),(1836,4612091385279905505326),(1837,463926292661051433),(1838,463922444504588329),(1839,161082346160172),(1840,68726725238869),(1841,9445881522749001294014),(1842,1004372540053184550),(1843,77380587498685011130130452),(1844,38085295888475773427105836),(1845,77077581330138582339649705),(1846,34156250045217882449068076),(1848,4612194981816908029993),(1849,69827377856572),(1850,572025879736934455),(1852,2576175538225075449395465706487852),(1853,1819516376025833504),(1855,34156176249234388490338350),(1856,55531042127892),(1857,77380661294669605875671081),(1859,563003286044237904),(1860,88255311515560969450618884),(1861,3394583758416468148230),(1862,68723436593188),(1863,34088820334630),(1864,572024229798355023),(1865,123709488275664),(1866,14942326625993236824068),(1867,68725584339012),(1868,68726255476821),(1869,69825901322327),(1870,2140043011473245519876),(1872,454917444138770437),(1874,53331481591816),(1876,8523726907),(1877,4686036006805369921598),(1878,549493036112338963),(1880,62129655382057),(1881,62126568210473),(1882,68726725271643),(1883,68726724976693),(1884,9445872510601608790190),(1885,9076653868811761819798),(1886,27203708975711765798461486),(1887,1787940598146211846),(1888,117661570228375),(1889,563012082741321813),(1890,14905424104259827433478),(1891,62126568210477),(1892,68727060545581),(1893,508967236401504301),(1894,62129789599789),(1895,4575224926977527496780),(1899,436895898468458528),(1900,30829748429675369062522886),(1901,563017031214809165),(1902,6375989316),(1903,1013431976379195575),(1904,222109872152620),(1906,119989097577945141587787799),(1907,626473226745166383067178696836),(1908,8892267488468502978696),(1910,1103503969262198971),(1912,67627347927078),(1913,74357498236005667501957255),(1914,1148557009375174839),(1915,38387896242240906133602348),(1916,1004359347591372841),(1918,68725986926624),(1919,240189082819664412155060797484),(1920,30239724142609),(1922,1783460090746355756),(1923,56630687752199),(1924,56631425835015),(1925,77078319285472674971312318),(1926,279256165937225769),(1928,50583239294981),(1929,508950742452011053),(1930,414377900465774601),(1931,25692736060536827769069572),(1932,74357129229057799958372487),(1933,14647097629632178044934),(1934,62128782958640),(1935,319784162389303300),(1936,626473529050466816413817823404),(1937,8191178622027588354190),(1938,37936372719621),(1941,52232909922372),(1942,1040432681274671254),(1943,69521425837986203972141206),(1944,2250741493062791380996),(1945,572025878461669447),(1947,1567320846489067599),(1949,1153060609606852813),(1950,9408924975959052632247),(1951,47833319546887),(1953,68725584339004),(1957,68727664844845),(1958,27203708975707367282163756),(1960,9445872497405053059246),(1963,9408884439714383716527),(1965,76471273520688934880575542),(1966,9298239945237286486057),(1967,8389492795),(1969,563000536124137532),(1970,69827176546359),(1971,62871189996858036395802760),(1974,10773389486384832880644),(1975,74357719601440902302277839),(1976,9408695262138332397718),(1977,279801652587444636142385905670),(1979,55528894341140),(1980,69277554835508),(1981,9408979023553701388513),(1983,1130507972356915350),(1984,1148557009375518901),(1985,999919526551486614),(1986,77379554490089513927573649),(1988,9408979020804250853557),(1989,116562259910788),(1991,3025504733163744821267),(1992,8117526762517664243845),(1993,43985162919943),(1994,13429788191944442880044),(1996,495452589698506793),(1997,62129655373895),(1998,178674867822636),(1999,1783494178157273166),(2002,29140078370836),(2003,7305658333200229924999),(2004,1837538475210555468),(2005,15053115172981817532478),(2006,490917101146767368),(2007,69825297096763),(2009,572019281391763503),(2011,77380586962747861326274601),(2013,631424986976067851716553605270),(2014,139103053717710),(2015,360325356336767013),(2016,243207025671061508),(2019,68726725247027),(2020,382836208453361669),(2021,8117540287062857785477),(2022,222657547345936),(2024,125358352932996),(2025,609122116668293273752850309140),(2026,8191286718314249896081),(2027,9335083949870810767524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34fa50ac3cb1161 0x4ec32d83e307ce 0x289e05f8f1a87cf 0x28ae0c783650ae1) (w 0xdea518c41f087d 0x187c7484a3f87ae 0x291e2e8835d0ad6 0x217a528c30f16c1)) (q (w 0x2f2a52cc3370b36 0x13e44db4a7b8942 0x2a361d8852e9517 0x332a297c4b70a5d) (w 0x10ec3494aa781d6 0x3a043128ace9553 0x131c3a54aad867a 0xc2c4a68c9e8e97))) (q (q (w 0x9ec4f7494d8cce 0x2b3c60e86251d02 0x3ac50d4ab1867a 0x1a8c6d382f6956f) (w 0x12ac52c48eb91d6 0xfd41f7888694b3 0x15e411085f4957b 0x199c4ce4acf8afe)) (q (w 0x2bc6038811495c3 0x23b24f8c0bd13e1 0x2bce16e82ef02b6 0x37d42af81f513b5) (w 0x108475a845c93b7 0xfec26d851a9653 0x2d3e3108460966b 0xdc432584990739)))) (q (q (q (w 0x16146554b5d8a76 0x5d43448ae90aba 0x2d8629d8ce906a2 0x2e56685842b05b5) (w 0x22524dec67b1379 0x3e7c5d0cf1d0b9a 0x3b847d98748976f 0x5f43318a2e977b)) (q (w 0x327c0dc827d0fb6 0x9cc16082e9029e 0x22c0464a2f835e 0x4ec55b8ccf0dd6) (w 0xc0c09f84fb01d6 0x65a045c32d0666 0x7b40df81b91452 0x1f6c134808b03d2))) (q (q (w 0x3ac2045c1d103c2 0x22840f6866d174a 0x28bc3ec808b193e 0x2a2479b8b2b177a) (w 0x3cc3ef87e10e7a 0x18844a7408b976e 0x9fc0608160832f 0x746171825d04fa)) (q (w 0x1cf629b856d17dd 0x21524d3c9a714b9 0x224421e4a2f894e 0x2a261ad87729123) (w 0x3f2a2aac3710aa9 0xf7404a4ba5805e 0x16b42ab43dd813e 0x2f1e11e81b8976f))))) (q (q (q (q (w 0x27a25e4c23d1275 0x96c6584bcb8c46 0xf841f2846c97a7 0x134425f839c97c3) (w 0x197c1b889ce97df 0x1cec1068e68939f 0x33e25f9c5370ade 0xcca39fcd010e7e)) (q (w 0x1f025ffc1ed03ce 0xb9c3554c018a76 0x45c180811e981b 0xe861d083488603) (w 0x330a5cfc3ef173d 0x14144324c0f89e2 0x30de25f844c9823 0x148258ac6d71629))) (q (q (w 0x2f7a621c4a70afa 0x38c0074c47881e 0x1bf25ebcbd701d2 0x27fc2984c4d880a) (w 0x12e1f1804a93ff 0x3102627cc230c29 0x9843554c4186ee 0x65e0cb868c98af)) (q (w 0x250a11ac2350c11 0x250e2bc857b00a2 0x2c822aac65f0aa9 0xdea63cc8650b5a) (w 0x11d2602cc05195a 0xde2649c0eb0cc6 0x17fa656cd631116 0x2c2c5fe4cb58ec6)))) (q (q (q (w 0x1a9430586a09617 0x264624e899097fb 0xb3a3c2c4f90f09 0x196c57a42cf84c2) (w 0x33062f2850915eb 0x15524c7c337131d 0xf6435b45558b0a 0x1acc1e6838487b3)) (q (w 0xdba664c4e307da 0x33361c2838d0072 0x146a55bc145156d 0xad266bc4e307da) (w 0x3386331827101ca 0x22541088faf1cad 0x36c2671c6670d6e 0x2f7c3a64cf1897e))) (q (q (w 0xcc23a6c06d172e 0xcc2573cee115ce 0x1fc04d4cf783ca 0x194c1a88b3099f3) (w 0x34065ff88b099ff 0x23fa5eec6d317b9 0x19d43658d0d0446 0x343632786d31a07)) (q (w 0x3252459c8b31c11 0xc2c6414c9581d2 0x1ef62e387bc9a4b 0x88c2fa4d3b8616) (w 0xa41dd83529a8b 0x1cd61e287348053 0x7c616881f1042d 0x226210bcfcd0a71)))))) (q (q (q (q (q (w 0xe826a3c9490c46 0x7ac2a3872117f2 0xf7c5dc4bf9803a 0x3cc41a4bb986f2) (w 0xaac37a48359052 0xae26a5c269051e 0x6944f082238446 0x35243e04d4d8cc2)) (q (w 0x3526217800d0a76 0x9a416882a7051d 0x28941438b6a854f 0x2c32a853b05be) (w 0x2dc217842b0c82 0xa9c6a4857a816f 0x14ec33080b5016e 0x3941bc40b78caa))) (q (q (w 0x1f042bd82b907c2 0x2dc32582d9001a 0x1954330853b04d2 0x28941448c72854f) (w 0xa9c6a580cb0166 0x192c16d82d505b2 0x9a429d8661016e 0x31c14940b78caa)) (q (w 0x77c0b8855903f6 0x1954134853b034a 0x16bc6a242a7816e 0x77c14486c30ab2) (w 0x353415c82b50c96 0x195413480b3016a 0x15ec3e083e1016e 0x2d6330853b054e)))) (q (q (q (w 0x5c42ac81fb0525 0x3846a642a78caa 0x2dc05a82a703be 0x28b205ac2690a76) (w 0xe6c14981df0866 0x15641bc8c730b5e 0x2de32a800902ea 0x3c845fe8ac70aad)) (q (w 0x35342fa89090b56 0x1f042bd804f06ea 0x195413486610352 0x2d4007853b1a52) (w 0x350c079882085bf 0x3cc41543758fbe 0x1f021bac375106e 0x6944f085ef06f2))) (q (q (w 0x5d463982931212 0x9a429d82df0012 0xdd43f482df8caa 0x170417a81de86eb) (w 0x31cc1a782a70526 0x5d405b855d0ab2 0x15e44f081a9001e 0x9a429d86610af6)) (q (w 0x281205bc0b50caa 0x17b446980b91212 0x34a416f8d910cea 0x2dc32a82690a76) (w 0x15640ba83528173 0x10cc1cc85c1120e 0x14ec33089450c96 0x2e405a865504d2))))) (q (q (q (q (w 0xa9a16fc0b70bbe 0x9a429d817118e6 0x183429549078caa 0xe641a985570c16) (w 0x192c2198495091e 0xae423c837505b2 0x6a43e0804f13b2 0x1954134853b0cc2)) (q (w 0x3c05b85c5016a 0x241c16f81df016a 0x1254247852a93c3 0x182c306864b073a) (w 0x11e42e082d50bc2 0x31cc1a7829306ea 0x27840ba855d0ab2 0x14ec33081df05be))) (q (q (w 0x2dc2e2865504d2 0x1f0205cc9070172 0x6942f78d4d1d82 0x2dc134853b0172) (w 0x2e632a8c34816f 0x10a44328bb70739 0x13c15c82d90c96 0x1954134857706f2)) (q (w 0x14ec5be80b903be 0xb7e2f08661016e 0x6a41bac175001d 0x12564cd800e891f) (w 0x15fc247c1a9091e 0x2dc29d80b505be 0x5d424a42df8cc2 0x123c2bd4495801e)))) (q (q (q (w 0x198405b80b50a76 0xa9c222855c891f 0x1b0c469864b02e2 0x13c6a682b913b2) (w 0x14ec24a81a90f82 0x2dc05a865504d2 0x123c16f848f0cc2 0x14ec05a8494816f)) (q (w 0x19841bb8ef2854f 0xbd42f085c085bf 0xd3c1498559073a 0x14ec007802d1686) (w 0xdd42ae44458caa 0x241c0ef88f5088a 0x19842bf8579034a 0xa9c05a865504d2))) (q (q (w 0x111629d80b705be 0x69427586970b81 0x23d421681df0c96 0x31cc1a78293073a) (w 0x3c0ba855d0ab2 0x19541348661120e 0x14ec16f82a7016a 0x2d605b844506e2)) (q (w 0x16ec2db88d30d01 0xbc205bc39905b2 0x2ea153c55f02e2 0x16143f344458512) (w 0x10b449a448f816a 0xe741a789ba8a57 0x22a2ddc65502ea 0x1bbc5c7823d0f16))))))) (q (q (q (q (q (q (w 0x3dcc3f580070dd2 0xfec3eb805b00b2 0xcd41c4838507de 0x36442db82a70142) (w 0x394217839d199e 0x198429585bb001e 0x161c32a82690a76 0xddc05a857506b2)) (q (w 0xc2003c48f06e2 0x5c468a4031819a 0x3f434088d30117 0x31c37a8ccf0c96) (w 0x14ec33080e5085e 0x2c6a050c65504d2 0x3f614982f905e2 0x2840078175019a))) (q (q (w 0x15d432a82690cc2 0x1c1cc8377016a 0xa9e655855e8143 0x5d450e8a65005a) (w 0x14ec3308ce113aa 0x15d42c2865504d2 0xb407e460d816a 0x14ec33081750abe)) (q (w 0x2d42ba865504d2 0x2d74222855e805b 0xb40078353085e 0x1954134853b0cc2) (w 0x1c050860d06ee 0x3f65438292805b 0x28401685511956 0x2d42c2865504d2)))) (q (q (q (w 0x1e3ee800706ee 0x195414382fd054d 0x28607987de805b 0x1f72003c7dd000e) (w 0x3cc41942a78142 0xae40278c06888b 0x9a40ba817105e2 0x3c1a8802c8aa3)) (q (w 0x13c1bc839701c2 0x14ec18d82b10572 0x15d4330800704d2 0xb64ba80b50b0a) (w 0x1954134855117d9 0x1c33080b50aea 0x15442af402d805a 0x15461de839c86f3))) (q (q (w 0x195467f86890922 0xd2c05b83788923 0x3946858ccf16ba 0x366c3258491001e) (w 0xb41bb8371084e 0x14ec3308575000e 0x1e05a865504d2 0x1144267850d0d01)) (q (w 0xb624c84270696 0x1264016850b0739 0x3946858b9508ea 0x9a4213864b000e) (w 0xb632a86610a76 0xa4c34a83bd1955 0x195467f81750d12 0xf943608d44816f))))) (q (q (q (q (w 0x6a423a8583199e 0x2da1bcc66101da 0x32c01640b781a6 0x192c1bc80b7001e) (w 0x9a429d8661084e 0x1c05a85850caa 0x5c417d8292805b 0x69411140b78caa)) (q (w 0x9a433081df0ebe 0x2e540458223800e 0x198432a80cb04d2 0x27321bcc0e10a76) (w 0x9a404543e58cfa 0x2d8461e408b8caa 0xde411186810732 0x198429d82690c96))) (q (q (w 0x5d461e44918caa 0xb6414982b90aeb 0x1c1f2849105aa 0x14ec134864b06f2) (w 0xa4a16cc6550cc2 0x6a43af82d506ea 0x2d404582d90ae6 0x9a43258379000e)) (q (w 0x22e32a86610a76 0x21941ce84cf08a1 0x2dc3af81df0bde 0x1c04586770cf2) (w 0x198429d82690c96 0x51c718408b8caa 0xecc225847b024a 0x1b6c6558c9b09a2)))) (q (q (q (w 0xb647eb839c85b3 0x219432a82870abe 0x133c35242878852 0xa1c2ba829285b3) (w 0x77c2f68a1f0bde 0x14ec330875f0446 0x2d42c2865504d2 0x22c1bc802d000e)) (q (w 0xa1e330836c8117 0xdb632a81711a2d 0xdd62fa88d3050d 0x9a433081a90b06) (w 0xe5c00380b50b0a 0xd2c1b6808b03ba 0xbcc14944918a76 0x22c248800f02ea))) (q (q (w 0xdb41bc865504d2 0xdd2248c53b0696 0x88a1bac26903ba 0x6a42c1837501ce) (w 0x198424880d3001e 0xde400380b50b0a 0x14ec1a5836d072e 0x12464698d4486eb)) (q (w 0x15d62f589bd0739 0x1fa444e8303050d 0xb43ef87eb006e 0x6a42c185750b8a) (w 0x9a432a8375000e 0x22a016c6610a76 0x2d8414985b905ea 0x3c06981750d12)))))) (q (q (q (q (q (w 0x9a429d8375005a 0x1a02016c3790caa 0x11f416d84991b6e 0x10bc4e880bb0c96) (w 0x9a433087df0117 0x195429d80e101e6 0x28205dc02d000e 0x9a450e800f01da)) (q (w 0x1f2417c821885b7 0x8c549813f01d6 0xa4c2af82e10052 0x164c143800f02ea) (w 0x1714657860507d6 0xb6c15582a90b06 0x1c134853b0cc2 0x234411e80f3005a))) (q (q (w 0x161c24785850caa 0xae210cc0bb016a 0x5f402985830922 0x6fc0dc800f00aa) (w 0x19840a6817502e2 0x2d42c282690a76 0xbe41114053800e 0x14c14982db85e6)) (q (w 0x195413480bb0432 0x2a4a029c48f047a 0x39404540bb85c2 0x1954134853b0cc2) (w 0x1b82045c02d000e 0x6a44dc86c909f2 0x234c33e8ccf0ae6 0x161c13486610446)))) (q (q (q (w 0xae210cc0b50b0a 0x6a43ff858318be 0x5d40b8800f0432 0x14ec33082db0526) (w 0x1ff4003865504d2 0x3cc2c387f30116 0x14c3f980eb016a 0x1f7405a858701e6)) (q (w 0xfbc6d94053805a 0xc0c6578605065a 0x6a42c182b90b8a 0x19843f48a870066) (w 0x1f7411e80bd04d2 0xdb420c898a8117 0x17ac361839d0c96 0x22743ff8d9d0432))) (q (q (w 0x160c15c85c50606 0x3cc3f98a870352 0x198404587f10ffa 0x1c32a82690a76) (w 0x2d42c3848f005a 0x2a1a045c053017a 0x1f7407987df01da 0x14e01680530116)) (q (w 0x22e01680eb054d 0xe7417d8d7f06d9 0x19e429184f70446 0x2744325847508fa) (w 0x22c153852b085e 0x19540298007005a 0x866330853b04d2 0x6a42c18d450571))))) (q (q (q (q (w 0xa9c29585bb001e 0x1614003802d0116 0x9a432a8053016a 0x88e10c86610a76) (w 0xb6e34f85250d49 0x242416d85b905e1 0x9a42b985ef0572 0x11b433084750c82)) (q (w 0x22c153822309ee 0x1c32a802d00a6 0x1f440de436d816a 0x101c04c43759202) (w 0xdd43eb4099810a 0x94c012801f0132 0xb6c0ba85b90526 0x6940d48909001e))) (q (q (w 0x19041b6858302fa 0xa9c27b847508da 0x161c003802d0116 0x195402980b50b0a) (w 0x864330853b04d2 0x5d407e40258446 0x6940d48909001e 0x9423e8be10b06)) (q (w 0xb404582a70446 0x9a432a8053000e 0x9610c86610a76 0x6a42c186c50571) (w 0x14ac28485bb001e 0x1c016808b054e 0x14ec134865500a6 0x26601282190cc2)))) (q (q (q (w 0x26423688e908f9 0x22c15380250cea 0x1e003802d00a6 0x9632586c30571) (w 0x155a016c7ad0e41 0x1f40ef405390ca 0x161c3818f5702ce 0x148c364407d8cc2)) (q (w 0x194c029408b8da2 0x223c00382c080a7 0x266007804f0352 0x2d6329886500f9) (w 0x9bc2ac81671cd5 0x198403e80250772 0x9670785870a76 0x10cc01286351995))) (q (q (w 0xddc0278099016a 0x96007839d0352 0x17f41e8848111f1 0xcb435b86b5040e) (w 0x22043338c090756 0x130c1ce407d85d6 0xe944584099896e 0xccc1978693040a)) (q (w 0x22fa05acc5b1612 0x3f62d58b211b06 0x23da10cc62311e5 0x22043478bcf0756) (w 0x199c34884810cce 0x88e44e885b07a2 0x5d4147826d001d 0x34ba129c28b0caa)))))))) (q (q (q (q (q (q (q (w 0x392434742db8c52 0xdb631085a30c4a 0xde651a8cd30e75 0x3182219c14b18dd) (w 0x196c545448f8ca6 0x14746ea851e8923 0x1b5468144999ba6 0x1b42261c4cd0c9a)) (q (w 0x1496332861f13f6 0x1bbc497833b0f61 0x174c4ee874912a2 0xcb40f3868e8677) (w 0x386c56d452b85da 0x139419d845704c2 0xd8442d8a970e4e 0x108419d44579e0e))) (q (q (w 0xc3c35884af10ae 0xcee1b08f0708ae 0xf242d283410709 0x34ca22bc77307aa) (w 0x15ce4a8892f074a 0x115c1e48f930dd1 0x117421084231162 0x37343d6889508c6)) (q (w 0x115e3a483d30e8a 0x15d642d82111129 0x22da2ddc0f90271 0x13ec76f45ef8cae) (w 0xb6632782d88beb 0xf9a26ac4d51ea1 0x18fc1f243e78a1e 0x17f60a28a1a87cb)))) (q (q (q (w 0x2faa306c33d1121 0x6bc46846818612 0xcd421d89fc8d13 0x37d4180469585d6) (w 0x164c59046979936 0x15ec10a875c8d63 0x19ec58046c18c2e 0x234c52046c38dae)) (q (w 0x8542bd46c58cba 0x1bd632c863f128a 0x1edc1ca84e507b1 0x7ac48747039f52) (w 0x1a42393c2ef1ce6 0xe723aec6690902 0x3cc411475f880a 0xfcc76b478b905e))) (q (q (w 0x1e42da83c08f63 0x1f460f1854a8f83 0xa823f8cb030371 0x3602162c2c50586) (w 0x13e464347f385ca 0x1b6462947fd8cb6 0x5ac7c586c08fff 0x30e429d865f02ea)) (q (w 0x1b0632a85851642 0x224627d8a8d13c9 0x225245bc3cb1e65 0x333a1e4c3c9078e) (w 0xbdc55948d181da 0x824108857091d3 0xe2c1d08388920f 0x14be27a852e926b))))) (q (q (q (q (w 0x34ea2b2c7990ac9 0x61c3534799830e 0x3ec25d849a8d4f 0x1e765fd879c8937) (w 0x262e33d85070d95 0x2a524dcc1530de5 0xd645ea49bb9f4a 0x18bc5df49bd9ca6)) (q (w 0x2786745844293b3 0x2d4a478c26911e1 0xeac53549e589a6 0x27ee19e84431d02) (w 0xe5467e87131b89 0x27f6314841d083e 0x170a502c2331799 0x39ca0fec1fd077e))) (q (q (w 0x15d21dfc5a31c92 0x604303457589c2 0x143436341818a36 0xdf61be845c9437) (w 0x28762ca8a7b1505 0x1c4250fc34d0895 0x18bc3634711849e 0x15963198564944b)) (q (w 0xb2516cd810d19 0x1694730402d87a6 0x39ca51ac7ad072a 0x194c61c4a4197fe) (w 0x26ae03889aa94d7 0x258e44089631ce5 0x30ca545c0bd0b7d 0x305c3684a8d8c9a)))) (q (q (q (w 0x2482563c6410832 0x10c2490c1df128a 0x1434728443181d6 0x11d42bb86d095b7) (w 0x2c0633a86e08aef 0x1a92581cad50da1 0x1cd41ca4b1b8c6a 0x2d605a852096bb)) (q (w 0xcc410182070ae1 0x19744864571920e 0x146c1d2868c921b 0xf4c51a4b618952) (w 0xa8c5e0856e96d7 0x2df631484190c4a 0xb3a5c7c3090dd9 0x8d2167c66f061e))) (q (q (w 0x61c4de42358b3a 0x37fc34749bd8616 0x1fc25cac3f50b36 0x13f460147f182fe) (w 0x2efe6958830976f 0xe724adc3a712b5 0x1ad25e6c4f309fa 0x86618581870432)) (q (w 0x2e629d85850171 0x2f3e32c867b0d95 0x3cf216dc2db0e29 0xc247824bd58bbe) (w 0x1cb438280c5152e 0x1cc600c81610e62 0x77a356c6ad07e1 0x12fc4da4beb85aa)))))) (q (q (q (q (q (w 0x26d61fd8dae897f 0x2fb620785b10781 0x27b61c289ed0c0d 0x3a5fec26318ad) (w 0x126a064c0cf0192 0x2afc109449b89ea 0xdc07988268427 0x300e24e89a689eb)) (q (w 0x12743458ac10895 0x1fde3fb86d09583 0x21e415182091209 0x142c649490584b6) (w 0x305e27c86c4980f 0x22c22e1c3bd0b85 0x194c5984c339d6e 0x39cc0f58282986b))) (q (q (w 0x23bc4164c3985de 0x30f66af861891df 0x104a629c4a91cf1 0x141c7c14c5787b6) (w 0xd3e1a7839c8a0f 0x20b262fc6231811 0x1a40074c6181e6 0x2eac25a40699f22)) (q (w 0x3a0420f86ee98df 0x1e8c05e8ac09997 0x315a3d1c15514d2 0xbb41e943b5876a) (w 0x2b0662f827e94d3 0x1df262bcb190959 0x142c23a477d9806 0x25d408f4c0386e2)))) (q (q (q (w 0x265c1ad845698bf 0x17841b8825699a7 0x34562be88b09a17 0xa4a249c4930229) (w 0x25ca065c26d0196 0x2fbc50f426d8b2a 0x48408e4973873a 0x4762688079023e)) (q (w 0x572090c305090d 0x14345eb415d8406 0x36400c86ee890f 0x9f413f8e370a72) (w 0x96c48d82a31b3e 0x287e16e8c3281b3 0xa04508c03b1421 0x96c1858ca71262))) (q (q (w 0xa84508829e97af 0xc244ab4a1184b6 0x2ff41524c338616 0x17ac63a4bfd8542) (w 0xe1e1b7838698eb 0x303268bc2eb1e19 0x10c3fd4c0d85de 0x1fee2148c368087)) (q (w 0x16545a089af1225 0x26be1858d169227 0x28762ca8a1d1d61 0x10a424782850d49) (w 0x2732142c677097a 0xc8409c448f834e 0x25d457841398106 0x31c07b8139151e))))) (q (q (q (q (w 0x4540388a8e818f 0xbcc24741158272 0x349a247c97505f2 0x2aee55d80d3174a) (w 0x275a578c66d110d 0x307455689ef05c2 0x142447f49d7867a 0x16747e348ff8bd6)) (q (w 0x33625d2c2a117fa 0xbac4df4c378b9a 0x1e263a787889a2f 0x1a3a206c40d0a61) (w 0x9fa4b3c2ef12ce 0x16545e58b411552 0x2f1e0c38bc69553 0x4025c7c305171d))) (q (q (w 0x11225e5c42d0a0a 0x166c2ff4d2790ca 0x19944a94d298b2a 0x11b24a9c6c70c32) (w 0x29943ec45f38be6 0x34be2878fba94cb 0x3f52699c47b089d 0x18bc6a94d3b8a1e)) (q (w 0xf24271851a9a8b 0x2540228a3e9a93 0x28fe0258071134a 0x15cc2588b71125d) (w 0x138c26e8667094e 0x29065208ee096e3 0x2cc41a68cf10739 0x33c60a28bef00da)))) (q (q (q (w 0x2c823a5c74b0fb1 0x352e32985ab10ca 0x32662f38c990d91 0x2d425d4c50d1751) (w 0x40c09d4b5189be 0x140c6024103827a 0x3d3413f439b8736 0xcbc199820500ee)) (q (w 0x3536250851c980b 0x317a6a7c62912cd 0x18bc52240d181a2 0x317e3298c78948b) (w 0x181a4c5c31f1315 0x23b263cc5cf15ca 0x2ffc1998c0903c6 0x16445e148ed85d2))) (q (q (w 0x256c1fa838c9787 0xbe617c87d89aa3 0x1f620b7c16f0fb1 0xa343ec416582ca) (w 0xa4614887d8851b 0x1f6214ac2950fb1 0xa3c3ec42b7856e 0xa4e14987d8851f)) (q (w 0x1f62145c28b0fb1 0x3343ec48839106 0x34e06987d8819b 0x1f62144c2890fb1) (w 0x195c3ec46518ca2 0x195632a87d88caf 0x1f620b4c1690fb1 0x9a43ec42bb8576))))))) (q (q (q (q (q (q (w 0x9ae13587d884d3 0x1f62179c2f30fb1 0x5ac3ec42f585ea 0x5c60b887d882d7) (w 0xb020bac1750fb1 0x9cc15e42c184e6 0x5de1398176857b 0x1f620bdc27302f5)) (q (w 0xbec3ec42fd85fa 0x22ee45d87d885f7 0x1f624afc95f0fb1 0x25d43ec491f923e) (w 0x7be0f787d892eb 0x1f624c2c9850fb1 0x28843ec49099212 0x284e50987d89443))) (q (q (w 0x1f62496c92d0fb1 0x2e243ec47bf8f7e 0x2dfe5bf87d89713 0x1f622c0c5810fb1) (w 0x2ba43ec4b5396a6 0x2b6656c87d895d3 0x1f6220ac4150fb1 0x2fa43ec4be397c6)) (q (w 0x2f665ec87d897d3 0x1f62543ca870fb1 0x32dc3ec4c5598aa 0x33a667487d8996f) (w 0x1f6266fccdf0fb1 0x339c3ec4ced99da 0x2e6e5cd87d899cf 0x1f626a9cd7b0fb1)))) (q (q (q (w 0x295c3ec4d579b36 0x356670687d894af 0x1f626adcf5b0fb1 0x288c3ec4d5d9d76) (w 0x175e2eb87d89447 0x1f62547ca8f0fb1 0x1e9c3ec42cb8596 0x319e63387d88f4f)) (q (w 0x1f62533ca670fb1 0x3e243ec4d5f9f02 0x233646687d89adb 0x1f6202bc27300ad) (w 0x9cc035445f88be 0x2e065c087d880d7 0x1f62180c2730601 0xc43ec45ef8bde))) (q (q (w 0x125624a87d88063 0x1f6205bc0b70fb1 0x1c3ec425384a6 0x9ce1398696800f) (w 0x1f6234bc6c10fb1 0x27643ec46c191e2 0x27664f287d891e3 0x1f62065c0cb0fb1)) (q (w 0x29c43ec40b98172 0xa1614287d893cb 0x1f62063c0c70fb1 0x123c3ec4115822a) (w 0x29c655d87d8891f 0x1f624ebc9d70fb1 0x23946ba40d181a2 0x8fc0df47d9868e))))) (q (q (q (q (w 0x216c1e8888691cb 0xa0a55dc6670d6a 0x156a6b7c0c11ade 0xe2c318817d0fea) (w 0xcd40a685930c0e 0x285c1ff8689037a 0x8fc02e89f311ca 0xe2a3fac1af0bf2)) (q (w 0xa0a472c1bd13d6 0xebc2ad49eb829e 0x3af24f9c5ad0c3a 0x181475a82c315ca) (w 0x225444e8e731bee 0x1b326bac6671db6 0x2c0632c86d11602 0x18fc32282ad04ad))) (q (q (w 0x142442085eb1196 0x306c3f3425786e2 0x9ac32542ad8fc6 0xd0c13645098cfa) (w 0x16547308d811162 0x25d44e58a8e84db 0x9ac17982929197 0x109c3298d269397)) (q (w 0x284c2ae4c1b88ee 0x2e2e32d8b8a9427 0x31fc0598c87001d 0x13e432d842718ca) (w 0x29a2059c4770922 0x4e44ba4a6985ca 0x125c3774115822a 0x397c7b641398d56)))) (q (q (q (w 0x36e263fc5950b3a 0x14ac6e64d27828e 0x1f426bbc66710b6 0x140c36347d183ce) (w 0x39ca6bcc65b0cf6 0x53c17781b903ce 0x31946478dbe9af7 0x303c43247ff8ffe)) (q (w 0x109c23b8dbf1902 0x323e216849a981f 0x11c6238852308e9 0x1832291c14f1f59) (w 0x27f25a2c33d168a 0x35fe21f84430752 0xcbc65382c50ea9 0xeac2d24d838616))) (q (q (w 0xbac3488c091b0b 0x36565d584989b23 0x2e626cdc1871261 0x2e3c3c7442b8856) (w 0x28446d1c90f0f1f 0x7c430a4daf8182 0x1a5468441f1932a 0x1a56253896d05d6)) (q (w 0x84610682111235 0x1a4c33585951bb9 0x181a4cac6911a3e 0x3726d8c22d0422) (w 0x23cc152803d04c6 0x21f4386818715f6 0x361201ec30b0e8a 0x74c7468eb702aa)))))) (q (q (q (q (q (w 0x189c57187ba9b0b 0xa0c13f814f02a6 0x100e116840295c7 0x1e7a6dac4290739) (w 0x5c42ad479f809e 0x18e45c24dbf8b5e 0x2026404855a8c73 0x24225c2cb6119c5)) (q (w 0x11722f4c6990bd2 0x137c2e483671386 0x25d40b78ae888bb 0x224c16087808d33) (w 0x18bc32086431a66 0x2906520832e9387 0x31da2b2c62d0ac9 0xe43794c778dae))) (q (q (w 0xbe40b782928de7 0x33b40368b6699c7 0x34ce534823696cf 0x2f6a6e3c4dd1a99) (w 0x7ac3024bdb89a2 0x3726174823904fa 0x8e430281ed0659 0x22c46c08b769b97)) (q (w 0x223433289a296ef 0x7844a4859d0472 0x323e33d8c8e9347 0x47a6eac30d1f65) (w 0x243a6ebc06d019a 0xf1c51a4ddd83c6 0x377e1f78602946b 0x3bc26f8c41f1d59)))) (q (q (q (w 0x37e62e38c791b76 0x37fe19b83f30709 0x3afa67bccf7065d 0x15cc20f838d06ca) (w 0x1694221843d0afa 0x3aa22bec92f0e42 0x38065b78b2507a2 0x80e57282031de1)) (q (w 0x38161e38ecb1e39 0x1d24703c5d31139 0x39423a4e099dc2 0x21e2705c663085e) (w 0x36ba706c91b0076 0xbac4b6825b1a3e 0x146c1188f1c9b5f 0x1d3c3d683ed0b4a))) (q (q (w 0x58439487330dda 0x19ac166898f1596 0x14fc25886210cd2 0x1d3e4b680c105d6) (w 0x12c43a786231a3d 0xedc249474f85d6 0x30472a44938052 0x29b4666841f0072)) (q (w 0xcdc4c78dff0886 0x289c4f0496d87f6 0x25764ae82929c1f 0x2b2c68485470599) (w 0x9b22a3c4a705d6 0x25247af82771bee 0x2e7a136c5950cce 0x90c02f4b9f87f6))))) (q (q (q (q (w 0x1b9c3bb86f71dba 0x181a70cc0bf144e 0x29cc1e68be70656 0x38641fd838513f6) (w 0x1a8a70dc597153a 0x1b5440088771a5a 0xe470d4d2d899a 0x1f6270dc3fb070a)) (q (w 0xe470c47d98182 0x2a7453684a5070a 0x308c3524e1987f6 0x1832611c6650c3e) (w 0x187c6644e279c7a 0x38b62a7854d15da 0x1104175841d15d9 0x25dc5764e3194e6))) (q (q (w 0x2bb271cc41d0872 0x10f459f862b0906 0x38c413d82791c72 0xdbc610448383d6) (w 0x1da47448001002a 0x10741ca87510e66 0x30821b7c62518a2 0x1a8a1e2c38d078a)) (q (w 0x2d22610c6d905fa 0x9e62a1868504f2 0x230a342cedd1b79 0xdc15344c98992) (w 0x13fe27f8f849187 0xe725a4c3db1edd 0x4e43a44dbd8b6e 0xa9c01b87de8273)))) (q (q (q (w 0x1405183929c63 0x108c505400584b6 0x4e21c9c79d053a 0x1aaa3cec309060a) (w 0x33c6784e3985c6 0x1fa41758a9299e3 0x18b43fa4e3d8fce 0x2bf23a9c1af0ea6)) (q (w 0xc346e648b5916a 0x325c5078edb1d52 0x2bf633389490b8e 0x47c50e81470fc1) (w 0xa4c6738a4b0fae 0xb84534849d0f02 0x16545688ae104ee 0x2bf43f280070fc6))) (q (q (w 0x1fac07987dd0cae 0x37ec381427784d2 0x29a424e8b191326 0x35dc19287c48e07) (w 0x1ce4381892f0b42 0x339c3a2814d0fae 0xa5c17082e50526 0x199c7a5865704d2)) (q (w 0xf2445b8d8e8e07 0x16841838dcd132e 0x22047398223093a 0x195c2b187810e06) (w 0x1f8c7a580f30fba 0x2e02381c667000e 0x4fc3c084c719ce 0x31f43f0833105c2))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c186857515ca 0x199c07987dd0cae 0xc946bb4703800e 0x3bda4c9c2e50456) (w 0x36347a585d11362 0x2fe41c449978cce 0x8ec48081bf0716 0x265c3f18ce90fae)) (q (w 0x15cc4408e731296 0x1f0c38187e506c2 0x1f5c4c98cb89363 0xb841498ce7029a) (w 0xd842b982691362 0x2ca24d8c7030fca 0x6e43b9818308ae 0x1f5c1ce89930786))) (q (q (w 0x12fc5ed8e09029a 0xb94176829319ce 0x15cc32b826905c2 0x264e0a2878106c2) (w 0x21420487110139 0x2f6c08c839d01f2 0x1f8208cc145097e 0x27d420885c51a86)) (q (w 0x4644ba8ee90492 0x6fc0dc805502fa 0xcb4183845703d6 0x199c63e81450f02) (w 0x9267008ef68233 0x33a43eb81190466 0x12744a589970fc6 0x264c4408e7318fa)))) (q (q (q (w 0x1f9c33387811362 0xd842b98657086a 0x32d208cc7030fca 0xf3a381c7770efe) (w 0xf3e1e485d109ce 0x1f7208cc1190fd1 0x9dc08c877f81e6 0x115446187eb0fd2)) (q (w 0x175c52b88b48233 0xe7213bc2690576 0x141448485b305b2 0x1f0c5b48da705e2) (w 0x11d453187e11906 0x23441bb84770606 0x9a40d480ed1882 0x9dc3eb84270cc6))) (q (q (w 0x22d4463800e916b 0x2d0c4ec48c38fce 0x369c484829311a3 0x230c6ab800b01d6) (w 0x1f9c3288269116a 0x1f7c46388d08017 0x9a46ab82930232 0x333a45ac2fd0ca2)) (q (w 0x230e07681a30636 0x185c59885530b19 0xe7420785b1099e 0x141411489010bee) (w 0x11d40dc81bb0a16 0x198c58e879f02fa 0x5343eb80ed084e 0x199474845539186))))) (q (q (q (q (w 0x192c2a683a915da 0x1f8c29e8537161a 0xbc454081e1016e 0xa4c0a685530606) (w 0x109c341826905fa 0x1fac00587e50fce 0x247c15d8a3d0fc2 0x22d407686510cc6)) (q (w 0x2e3c081190fbe 0x28f41d4c6df01b5 0x1f7c00585f90f02 0x2a1c149400b8232) (w 0x4ec0dc8049029a 0x2c740a384fb02fa 0x14f6134830301d6 0x187c18980070fc5))) (q (q (w 0x2cac47386b70fca 0x6a45e143139baa 0x299c54380ed06ee 0x28dc434454d800e) (w 0x13642a687e51452 0xcc4759813f0626 0x1a0c0d7823d0a7a 0x133417e85f90ca2)) (q (w 0xf442d0897e8627 0x14f6079889d125e 0x1f0c0a68711130d 0x2b941068c830372) (w 0x164c2eb887d0fae 0xb8417582e501d6 0x138c3ef892f113a 0x199c29e84e10962)))) (q (q (q (w 0x216c0f085630fce 0x14f618182f1062a 0x18ac3a180a7087d 0xb943a289dd090a) (w 0x174c2d085a305d6 0x216c44e892f1102 0xc0c29e87e50a6e 0x2aea053c667052e)) (q (w 0x129c25584a301e6 0x1a053c303014e 0x28b229ec56300fa 0x1eb42be454d9ebe) (w 0xb943458a690e8a 0x1d742558b6e8aa7 0x174c2a685531102 0x14ac35b86b50ba2))) (q (q (w 0x1f8c29e87e50cce 0x2eaa053c303014e 0x11d43f083590ae6 0x109c3a584d90552) (w 0x1f7c42d828f0cc6 0x9a408c86570f02 0x1a443a482e105d6 0x199c35483031612)) (q (w 0x1f82154c0a70fba 0x314c3ef853d8e96 0x1aa417582e50232 0xeac28a84ac8a9b) (w 0x12042a6832f1ce6 0x174c29585d10552 0x199c181885b113a 0x1f5a154c0a70fba)))))) (q (q (q (q (q (w 0x83413b8ae911f6 0x21f43ef878115ca 0xb9417681190cae 0x88c1e8807d05c2) (w 0x199c354885b113a 0x29c3ee82a90fca 0x12a43f040a78606 0x3ad43ee874b1162)) (q (w 0x16541368ae11ebe 0x1c76487df0fc6 0x173c03e87e50232 0x216c44e83d10b8e) (w 0x29e18186a9014e 0x180c11883ef1161 0x1f5a136ce6d0c0a 0x10ec1b442778596))) (q (q (w 0x15aa154c2e51612 0x187c7788a27007e 0x2c243488a750e8a 0x391413e403f85d6) (w 0x304513816106d6 0xc7c3f542cb8e5a 0x12744a940a7814e 0x2b8c53b8dd886d7)) (q (w 0x189c12e825f02a6 0x1bca256c27f0506 0x15361c683850026 0xe1400980391b49) (w 0x1a543ee4013871a 0xb846b78da28aa7 0xc2c03e457d83c2 0x119e2338f708b1b)))) (q (q (q (w 0x23cc220803b1c05 0x26247b286230c42 0xc4439389de8baf 0x192e5e2880e8bef) (w 0x15fa379ceb70e91 0x47a2bfc57b1aca 0x13c477644938926 0x232c37086728e4f)) (q (w 0x2b945bd467396ce 0x1dcc1ca8a4114d2 0x199c0a083f91b8e 0x73e0e787d68e87) (w 0xa3a45acda116d5 0x1f5a468c6310c8e 0x35244fe416b82d6 0x33b46188a8e92ff))) (q (q (w 0x190c14749939dd2 0xf246c749978c5e 0x237441c43c989ce 0x16bc30c49b19026) (w 0xe8422c8f7293bf 0x36c43b0899907de 0x55446486e3181a 0x108c12d871502a6)) (q (w 0xe221d0c2e70842 0x16c00d8d511512 0x225c3f883ad0e92 0x108407882e70742) (w 0x226438a86210846 0x19a43b943a184b6 0x1de41ad83f50c56 0x61c1c4838d13de))))) (q (q (q (q (w 0x116602d8b4b0036 0x1a1c3b983f518c5 0x315a343c6670cd2 0x1de42ca899d1d6a) (w 0x282c1e586870c56 0x1ba413384af08c2 0x1d241e987b708b2 0x1fc44878e8d0e8a)) (q (w 0x96c44c8715112e 0x199c46f8bb288b3 0x1dd43db81b10c56 0x23243a283d31b3e) (w 0x1a1e0aa815304b6 0x246a3f8c439167d 0x1e444e0415d82ba 0x389c3dc47918d92))) (q (q (w 0x3edc19e87a10872 0x19d432d8a1a91bf 0xc1c11983d2933b 0x392c726832f0666) (w 0x27f61e8887c93eb 0x2636311898d1eca 0x15423bdc30d0ef5 0x166c566448d891a)) (q (w 0x167e00c859e8aa3 0x1efa50dc8791c1a 0x3cc04a87dd0cae 0x2a3c0418199042a) (w 0x3c14a8c5500da 0x1f7c07380e1150e 0x9a45ec88930562 0x24323dfc31f0cba)))) (q (q (q (w 0x3ac2868c9306b2 0x1f8c07985370fbe 0x18cc32b86550fba 0x1fc0d64893863e) (w 0x143455b813b03b2 0x103c3704a1d863e 0x88410a809b0d92 0x13444e180d10106)) (q (w 0x1f7c07987dd006e 0x34ec1ce8073143a 0x197413482b90a0e 0x11ec4b94215863e) (w 0x143c5f781248443 0xa4c0108096824b 0x19cc37081111946 0x454093822116ce))) (q (q (w 0x1f7401b8089024a 0x2a1c00780f300da 0x3ac07380e10fbe 0x1efc15d8893042a) (w 0x5043f287c3063e 0x8609f82690a22 0x282c26384191ab1 0x71c01180f30fba)) (q (w 0x1f7c06a8501022a 0x39c00780cd01d6 0xcd46ac411181c2 0x282c1b084190712) (w 0x131c52b87d71202 0x384073800f01aa 0x4443bf80eb0fbe 0x4fc07587df0fca))))))) (q (q (q (q (q (q (w 0xae2088c0210fc2 0xc7c0888d5d1e5e 0x197409f82690a02 0x365a010c0210fc2) (w 0x238c1fa82e10eba 0x195c5c08eb11a26 0x165411e87dd098e 0x1fa43ef87e701e6)) (q (w 0x443eb85110fc6 0x77c31786988223 0x255c4d9899f0402 0x26b47af8d130b8a) (w 0x1f5c11e86a90b2a 0x3a093c65d1346 0x3845ea845f0222 0xc7c1438dd101d6))) (q (q (w 0x1aa409f82690a02 0x44606a8021000e 0x49c3f38b670441 0xdc04481250fd2) (w 0x3cc3e187dd00da 0x3c54387e10282 0x38422f87e30fbe 0x4fc134831f050e)) (q (w 0x3ac01080070ac6 0x18bc69741118222 0x5bc08f829319ea 0x2a1c07b800f00ea) (w 0x140409b86eb12ea 0x9a418f82871b4e 0x44409f81258cba 0x18bc78541278042)))) (q (q (q (w 0x5bc07982930fbe 0x379c268800f0fba 0x1c4465839d1106 0x2a1c0a087c31a76) (w 0x2a3c09f85070fc2 0xc7c1438da712ea 0x840888269024e 0x49e3ef81190223)) (q (w 0x4643ef42158cc6 0x28e448081ba8233 0x1f5c0a688c103ee 0x18cc52d800f12be) (w 0x25d414a89d51926 0x28840be82f1062a 0x13ec49686c1056e 0x9a410a812701d6))) (q (q (w 0x5043f04127827e 0x93c36f81ee842b 0x3c0538a390fd2 0xbc414a807104d2) (w 0x198c075892d056e 0x8543e18111027e 0x49e0888119024e 0x18cc26588751925)) (q (w 0x5bc03a8293023e 0x2a1c00789750dd6 0x13ec09d8049043e 0x3ac1348ccf125a) (w 0x7fc049803083df 0x47c0b783bd076e 0x1c4543800f073a 0x12404280fb05f2))))) (q (q (q (q (w 0x24b409d8137156e 0xc60758269199e 0x1a44049c32710b5 0x12c2110c667093a) (w 0x24e33387dd0126 0x34467888c3001d 0x1cc11080930cae 0x1364282850b073a)) (q (w 0x8543f087c30062 0x4fc13480a703de 0x44408c892d0fd6 0x1e7c4028a4e8127) (w 0x3e4097847d03be 0x1cc007811b1186 0x142c6f3839d1bae 0x24b4075866304d2))) (q (q (w 0x4be48b82fd0ca2 0x88643d824f03fd 0x7cc3f381851349 0x4b411085930b66) (w 0x1f5c2df811b0512 0x1c40ec82fd0ca2 0x1f8c0a6860c830b 0x4d408680b715d2)) (q (w 0x61424e8de7010a 0x1f0c0978ab70062 0xaec09f8269042a 0xbf4328811901d6) (w 0x24c3f4800b0fba 0x3082005c1270222 0x1f9a018c4cd0b66 0x7bc17880310626)))) (q (q (q (w 0x46404987e90016 0x1f5c088813f0fd6 0xf22005c1270576 0x3aac497403186b6) (w 0x14c44ff849d064e 0x2fb2049c13f07d6 0x398c246410d86ae 0x22243698b89113e)) (q (w 0x2dfc328865d11a6 0x11d415585828223 0x198c27b85e106e2 0x49e36c84c88233) (w 0x233a097c6751571 0x7420c2c811006e 0x22c43998d071d8a 0xe47cd8b650ee6))) (q (q (w 0x127c2528a6d070a 0x182411c8603040e 0x291435241d187f6 0x284470689e083df) (w 0xa263ae8d4c8473 0xaae59c8dc71719 0x110215bc9fb0f65 0x153c6d6832f04f6)) (q (w 0x1dcc57687ab0a72 0xcf454e87b117ce 0x32a189c25b1c6e 0x19fc5e540cb8cae) (w 0xd5e32e898a862b 0x2eda1adc2150f85 0x33c4b943b78dae 0xe5e1cb8c5e877b)))))) (q (q (q (q (q (w 0xe6a1e4c65911fd 0x195c538439b8cb6 0x12360a484fe88bf 0x305a07ec64d01f9) (w 0x196c5d444c98dae 0x178632a8a1289ff 0x80a034c14500d1 0x173c61b4203840e)) (q (w 0x19fe1758ac08ce7 0x15da2bfc6590afd 0x18ec56345778cb2 0x1cce3338c7c8d33) (w 0x452142c6510509 0x5144654115828a 0x7c636981f08f7f 0xf3a2f4c69b0bd1))) (q (q (w 0x54c464436786ce 0x1a6e2cd8954879f 0x265a3d1c7a30ef9 0x190c317898517d6) (w 0x92e12587d6900b 0x1f5a126c24d0fad 0x162c3eb416582ca 0x161e2c387d68b17)) (q (w 0x1f5a2c4c5890fad 0x91c3eb425184a2 0x91612287d6848f 0x1f5a0e1c1c30fad) (w 0x1843eb406380c6 0x5a60b487d680c3 0x1f5a15dc2bb0fad 0x66c3eb41998332)))) (q (q (q (w 0x6860d087d68337 0x1f5a0cfc19f0fad 0x5b43eb416782ce 0x7060e087d682db) (w 0x1f5a0cec19d0fad 0x7343eb41c98392 0x72e0e587d6839b 0x6b20d5c1af0355)) (q (w 0x6bc0bc41ad835e 0x5de0d7817682f3 0xafa0bdc1af02f5 0x6bc2c842bf835e) (w 0x163e0d7858e8b23 0xb02032c1af00c9 0x17e434441af835e 0x1a262fc87528583))) (q (q (w 0x148e17785231ce5 0x1d4e32a816b0ab9 0x6aa3ebc0a90759 0x16474e421d843a) (w 0x30c61d801290eb 0x31644a781570152 0x129c19e860d1d32 0x194c2af4013960e)) (q (w 0x64657281908abf 0xa94130820d1319 0x1d7405a48838542 0x2d628e8521078e) (w 0xc2c7b28f4b1105 0x59c0e5475d8cce 0x92c031809e9107 0x195c149488980de))))) (q (q (q (q (w 0x160c0d585889127 0x31c42ef863f0af2 0x18bc0668ce2913f 0x17b458048c38c86) (w 0xbe41a248c98642 0x334091888d0252 0x23c46908a8e8253 0x22c21a2c0cd052a)) (q (w 0x12a4271851318f2 0x91c0ef48cb8cce 0x21d449248e3849a 0xc0b048759342) (w 0x1bc437680dd0e52 0xa0443882e305d2 0x2844150818f04fe 0x2b2a0c7c25b053e))) (q (q (w 0x1b4c4b04281894e 0x16b41a5855a91ff 0x258603f81ac92ab 0x5da4b9c5c91bbd) (w 0x7c0324985804e 0x1fa401b87dc803f 0x9fc00c81609317 0x1d04173825d1d1a)) (q (w 0x12dc1ce498d8e56 0x1e8e2ca87a2896f 0x34124d0c2e91d8d 0x19342db891902ce) (w 0x1df6175877c9347 0xd2e268834b0895 0x2b7a4e1c3b10d45 0x2ad42e286271626)))) (q (q (q (w 0x244a4eac18714a6 0x266a4f0c9bf017a 0x161c29d899b82da 0x2876025813a9427) (w 0x28864738b5713c5 0x26f60c38e651379 0x31120e7c24d039d 0x28b60f0814f0466)) (q (w 0x157a51bc16b19bd 0x5743c94a3986a2 0x38341968a9717f6 0x576184825b1e1a) (w 0x225a3c9ca39001d 0x116251cc01d0036 0xb9c1e743a18742 0xda21e7c897137e))) (q (q (w 0x26e41ca445985ce 0x26e666c859b1d1a 0x479f87630691 0x16542cd89b90eee) (w 0x166c4a8868c9373 0xa6614c83929483 0x8cc5bc85391d1d 0x61c70b883a8727)) (q (w 0x1c7c0a14a4b82fa 0x67c2c38c00949f 0x296e0308be494af 0x299e1258a6380e2) (w 0x2852538c30d1c0d 0x1ad439d88950ada 0x1ad6333853713ba 0x28562d1815b0a95)))))))) (q (q (q (q (q (q (q (w 0x16c430981f11385 0x31c42ef8503073a 0xf261e486750cb2 0x23ba3f7c3d70fdd) (w 0x32624e1c83f0b02 0x4bc34e89090762 0x4be32886750b62 0x20ec70e84c11025)) (q (w 0x35e45528c710606 0x19d447785f90a06 0x3cec17089b08763 0xec41ce88c511fe) (w 0x23bc66086751386 0x16241e443b1907e 0x35e42608aa48793 0x17e447f839d0a06))) (q (q (w 0x169c3d944c19982 0xb844df8a270f52 0xe7c5ee88c51042 0x2c2c71b8917073a) (w 0x17e4260881304b6 0xf2441d85371982 0x20e441f88ef0762 0x13062f382f68793)) (q (w 0x16ac4e4858b03e2 0x23bc1d8865b0792 0x2e2c56441f1907e 0x38fc624437b86f6) (w 0xf2629b87b311b2 0x69e0d3837707c9 0x30d21f2cef91d05 0xf922d3c86509a2)))) (q (q (q (w 0xdc42bc43e586c2 0x16240cd84ea8af3 0x20860c3897089d7 0x11d41ac873b0fc5) (w 0x23be3ed887901aa 0xcd41ce8c4d0781 0x322c6b38d608783 0xb5431f88e30aae)) (q (w 0x19342d588af1832 0x14d462742d58b16 0x16242f184eb048e 0x17a452f8c8a915f) (w 0x5da2f4c58b02d6 0x1a5a017c72f005e 0x18720bbc5ab000e 0x18762c585af049a))) (q (q (w 0x1cbe2c5816b0ab5 0x196c27c87fd197d 0x18b63168a2492e3 0x26c643285ad0e5d) (w 0x1bd24e1c58510d5 0x28962ef8b15127e 0x17b40ef81671301 0x1b34317867d073a)) (q (w 0x260629d86cb179e 0x135c36683e112e1 0x297e27c842708ee 0x355c226844f096d) (w 0x1b2c33d839c889b 0x196c27c84b798ee 0x186c4ef8cba94ef 0x36da4efc4050bca))))) (q (q (q (q (w 0x171406a8a8990da 0x3a0c41082a506b2 0x1f92552c4f9030e 0x1346db4ab99f32) (w 0x21b432c889f0b06 0x13e4638863f0bbe 0x102c2da861890db 0x14bc4f3839c913f)) (q (w 0x20c4b0452f9122 0x14be23b852e9123 0x25860b385af14d5 0x8a404e83b50129) (w 0x279e2e28d1d0c0e 0x16e4535c1670ab1 0x5944af4ac18c9a 0x2b260b48290958f))) (q (q (w 0x1974286831f1ad1 0x2abc1ac89509597 0xf843cf837a959b 0x11bc4cf846d0c92) (w 0x2b8632e850d063e 0x1b84075847d0cea 0x1b02571c2a70fb6 0x3b615d819d01da)) (q (w 0x194415d82fb158d 0x1b0603883dc85f7 0xb2c39686270319 0x39b44588745185a) (w 0x151c3a7882e8597 0x10c2563c0f3094e 0x2b8c218c50d063e 0x2b1c40f4ae38fb6)))) (q (q (q (w 0x2b1e57182a6903f 0x26fa4b4c9690729 0x14dc21d85a905c6 0x2f9c2e489731c0a) (w 0x1484240836317ee 0x2fec3d883fb184e 0x15a44bd436384b6 0xc9c569891b031e)) (q (w 0x96c5fd83fb0656 0x2b9621d8e1895c7 0xcf43ec8e3f056d 0x96c5fd818f0a6e) (w 0x10ec2a642b79422 0x7947894ae9817e 0x2bb61818a1083cb 0x151c585c4a71b5d))) (q (q (w 0x21ec1828b329627 0xcf430185930b52 0x13bc5f383d11c0a 0x19c42908481093a) (w 0xfec07987b1184e 0xca45558ad28ce3 0x2aae33a865b0606 0x39b258ac24b1119)) (q (w 0x32a43e54b33860a 0x1f9c1b187e49687 0xc0c1948b0286c7 0x19d457189bf1422) (w 0x14343f487e70fca 0x2c4c32d845506c6 0x2b1c15387dd08aa 0x291436343638fc2)))))) (q (q (q (q (q (w 0x1b840b5814513ce 0x211c3e980550b26 0x9041c586030ce2 0xf442b28335067a) (w 0xf0c5f38f1d0796 0x11f4354865b09de 0x13643d880f306c6 0xfec2908c270902)) (q (w 0x19443384565958e 0xd8c3548565106a 0x28fc4464565958e 0x143432d846d1ad2) (w 0x9640b48292948b 0x3a41508a87001e 0x2912150c92d01aa 0x14341508d69162a))) (q (q (w 0x194455582fd0cb6 0xd6c3f487df0cea 0xd8c23e8565027e 0x15963f380f3158e) (w 0xc9c36586650961 0x25d41504a458606 0x1b1c5e885f117c2 0xb841504aab8cb6)) (q (w 0x1904332887f0d22 0x196c32a8a451556 0x14843ef87e309b2 0x129c1fd845b136a) (w 0x159434186e10fce 0x3cc563836308fa 0x22c41e5873a86c7 0x180c76683ab0b52)))) (q (q (q (w 0xc1418486d10b8a 0x159624084d90606 0x25a1b1c3630fb9 0x3c1f5806d00c6) (w 0x171468e80e90c0e 0xc0c19486d11ad2 0x2aae286813f0cb6 0xf221b1c3630fc1)) (q (w 0x334440a8959153a 0x1a0c2fc88171bce 0x1d3c2a38814958f 0x2d23a7c64b1036) (w 0x1ea205ac2eb094e 0xe720b0c1610e5a 0x162c16347a99966 0x2a8c0c742c78da6))) (q (q (w 0x2b8e12d884317f6 0x26fc551caa31421 0x2c0e36989c905c2 0x15448b82510f51) (w 0x14641e4838d0f9e 0x1a0c09f85f9094a 0x31623d4c33d1982 0xcf454e87a91546)) (q (w 0x2c0c369814115c6 0x31ec1ce47a981e6 0xf9c283839c8f9f 0x164c19a872e8a0f) (w 0x1b4c5888ac69547 0xe6c1ce839f1982 0xd5c3e74ac79982 0x2b1c0c288ff063e))))) (q (q (q (q (w 0xc4c3f141858da6 0x1ea434185f9058e 0x11f41b181850fbe 0x4bc1ce418581e6) (w 0x196c660839b058f 0xd8c0c287df0da6 0x2b820c2c0f308fa 0x196c075850d1a82)) (q (w 0xd5e05a87e88627 0xe6e0798b130fd1 0x1d3c189881f1069 0x614079847d0736) (w 0x1d3e00587da8737 0x3a5c7308aa30fc5 0x310c07984ef1d32 0x129c290851d078e))) (q (q (w 0x22343058ade8f53 0x1cbc6df863f09fe 0x182e2c5850d0ea6 0x110c17080bd0925) (w 0x129c19a80291a12 0x38fc00c8c4a8927 0x14dc6288c590b46 0xcf45838e99032e)) (q (w 0x1f94249860b0fc6 0x1fa425387a9027e 0x6141cd87df0d52 0x22c20c2c36301e6) (w 0xc143c7849917ea 0x33ac4768efd0512 0x6412d8bfb05d6 0x14e20cbcd1717a6)))) (q (q (q (w 0x29a4199832f0fa2 0x1f721b1c3950ee6 0x3a544824185830a 0xcbc18285390f1e) (w 0xe6e5e982eb11da 0x1f8224cc3371649 0x3cec5e64185830a 0x130e33a86d50986)) (q (w 0x1cbe4678dd11069 0xe341c2803900bd 0x1bdc7af82a90c02 0x8c4120898d0596) (w 0x3d0c6b7894711da 0xe652c82eb1552 0x196c300c4c30fd1 0x13341ed85308def))) (q (q (w 0x13e436a87851002 0x164c3d987e287b7 0x61437b87e91a5a 0x14c46e8884c8a63) (w 0x340a298c1850fb6 0xc0c2e288ef0c66 0x1b5443b8801099a 0x196c27c86010fd2)) (q (w 0x61429887e5052e 0xb2a298c0f30fbe 0x9fc2ce86270ada 0xbac7a184590cfe) (w 0x25cc1b286ae8c03 0xb742ce85250d26 0x1c7c1b284728def 0xbac165898d00ce))))))) (q (q (q (q (q (w 0x189c1b2886080cf 0x7542b6890704da 0x180405f86f700ce 0x296432d82eb1e86) (w 0x8c44c68a4e80cf 0x19c49d89a10482 0x1f9c3ed8039014e 0xab20eac2eb1ade)) (q (w 0xbac0ea853f067a 0x63c181806683ab 0x2fec3f380391d86 0xbac6b781d504b6) (w 0x1f7c079851109f2 0x61407985310fca 0x25cc3458d928073 0x166c7364067985a))) (q (q (w 0x1aa47bc403f807e 0x63e01c81850a22 0x3b415d8a87146d 0x21c074813483ab) (w 0x21e4ba8a870216 0x27403980810739 0x12c6db408199f2 0x13e46b4813b0c82)) (q (w 0x298c3e1410b8cb6 0x223419682290482 0x51c074810b0606 0x226a165c7e7150e) (w 0xc0c190832d0f7e 0x45403181c688e7 0xcb42ce8b32838f 0x14c61208c151952)))) (q (q (q (w 0x13e407481c7001d 0x101c4d241c7925a 0x11cc096824b19ea 0x4540e3810b111a) (w 0x1f0c27c814b0596 0x7543ed8f430a62 0x1f9452c8ec30fc6 0x398413641c78fce)) (q (w 0x19c0198db284db 0x30b2033c0bd150e 0x3a5c21e87730c4a 0x37cc5fd83350e92) (w 0x1a2c033829304b2 0xb8417682e504da 0x29640ea87db038e 0x3b0c3f1816b0caa))) (q (q (w 0x42a033c7e70fca 0x19c0c241c781d2 0x3cc3ef818f0072 0x19e1c184408073) (w 0x1aba01cc0390fb9 0x1e1c39a8d97095e 0x26544a589510a62 0x16747ce418f8032)) (q (w 0x7561ff8c151a52 0x9b66818b630971 0x34b448b85b10739 0x61401c87e916c6) (w 0x1a8a165c2a70cb6 0x1b5c66085b30972 0x77c16b88e0880f 0x49c20385e7073a))))) (q (q (q (w 0x101e43b88011982 0x20d2239c2e10fd2 0x9e453944af9c62 0x1a4460487e311b2) (w 0x1e4332861d0782 0xe6420585b50996 0x29c63b8a770d96 0x196c27c82eb0dae)) (q (w 0x5846c840798992 0xe403c87e482c3 0x29da03cc1850596 0xe6c09f8db915da) (w 0x1f6c4df80bf0fca 0xe436b8d6f00f2 0x61427c82eb01e6 0x1e607987df0596))) (q (q (w 0x1fa213cc5811035 0x1e401c82cb8b02 0xe66042839c80f3 0x27cc1ce84051979) (w 0xe6e36b858b02d6 0x10142f2836b076d 0x51c6938c8f073a 0xdae32d84f90dae)) (w 0x1b5c1e0c4ff049a 0x1e603c81850072 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,30829637780736124196659219),(3,127008962437172),(5,12281348129),(9,4612140935321770950697),(15,81922811281449),(16,1148544361098018849),(18,5172586446448372684998147017162884),(20,14228693133),(22,33853944789815585354924076),(23,42540427889220429376047691204699529257),(24,604181237950323956727878967375),(27,16980287575),(28,1148549861811585064),(30,21103766337809831973864869245690937385),(31,170159961016947383923131582445086633738284),(33,74357719596926305678991495),(37,15436669071),(41,71335183677961896652873934),(43,139103723774005),(48,79723788034088),(49,79723788017704),(50,75325540171817),(51,382851053739212809),(52,990909028627521670),(53,139095066730549),(59,29140078297108),(60,9408875423717894299688),(61,66498447197157976790220944),(62,572025878998401077),(64,65894131807253458274287751),(67,8191322746561513037876),(68,17114554581),(69,77078245480485829981446334),(70,113260906021007),(73,633893310382394418246206496801),(76,123709890928846),(80,1753173),(83,12819292285),(89,1148557008301646037),(90,563003285439946784),(91,9335083923479846879284),(92,1085494519158644788),(93,103911432462368),(99,9408839364679943987252),(100,14295408774),(101,959370085729984564),(102,10000310324),(104,8117526754821082808372),(105,117107988668468),(108,3726634149045950914598),(109,140754468642868),(118,968374534258720808),(120,3099323250600973582342),(121,712789),(126,9335137995816192155860),(127,9224371956932157210771),(128,9224371956933029675195),(129,999903580948439182),(133,631421964071236519981839810710),(134,5132046385739697410853281790525572),(136,9408979020801365172276),(138,9408839361381476212788),(140,4888632711090813229307391123071159),(142,7859236318339858276500),(144,68723436609568),(146,77077544409605195911315508),(147,1139543211977056444),(148,1148522918474457140),(149,563003285842878496),(151,77380661434359820882386996),(156,143617669058218433890434039812),(174,391846156621488175),(176,2535603291679656972519812790263812),(177,628947897750361596845895303334),(178,95118829191208),(179,125905692565544),(180,90718635196456),(181,125905154768936),(182,125905155432488),(183,95118829854772),(184,125905692565556),(186,125905155432500),(187,626470506440724837014913581108),(188,1026915284114505769),(189,1026911433608568873),(192,5172633493306766826251792895574064),(194,1148544363850793000),(198,88255274419400942389723140),(199,6328084881606255371136891260355670067424018082308749015556102),(200,314473646348316744244521140240),(202,70126220505421030774784055),(203,37782732329115749859000352),(204,100617059360808),(205,127005338427432),(206,100616522227752),(207,127005875298344),(208,127004801294376),(211,77078282306407335250460807),(213,819750800901324841),(214,1035923583015108649),(215,12415574057),(224,101716034101288),(225,101716705206312),(226,626473226745130295438434869281),(227,631421964071236519981839810695),(228,8560118009300832780328),(229,8560081975006121230376),(230,8560118009300832550952),(231,72846340749789059206938664),(232,279807093454712768913725628456),(234,37783101205458675902636049),(235,220455974060076),(242,62127776178221),(247,626471413061293559543624073380),(248,77380661380304522873405493),(254,138554371768461),(257,69825900978223),(261,30239925592079),(264,61026586763311),(265,38387453335714109019439118),(266,15032655889),(267,3542058619168281075728),(268,572017632728244265),(269,38386715538020300621201452),(270,860287595594170409),(272,42041784859016661994178414677761073292),(273,4686036006255144190012),(282,563012081197359145),(283,32988368994321),(284,27808467073966002502295605),(289,6510329873),(290,97318524297256),(291,132503030849576),(292,21103969164388700815129027499050516524),(293,97318390079528),(294,132503030833192),(296,132503030603816),(297,8449455563653923258420),(298,131956429430928),(299,9408884439713444389047),(306,391858251249393671),(307,1787976884513071108),(308,12282388532),(309,12550823988),(310,633902378470275654320199049438),(313,76171182140351087295758389),(314,30240126902292),(315,1031427681042202664),(316,77077913299450121656123444),(320,563009333559468085),(322,5132058767558347808823805551616052),(323,1040435979809603719),(324,563003285842657312),(325,846777896022474804),(326,9002857885867223318580),(327,9002857885867223187508),(328,9002839868169239298100),(329,9002857882567748780084),(330,101166680678452),(332,31133049872302542757879812),(333,9408979022454189686967),(336,604179725870725709815989305384),(339,1753300),(340,562996687296487477),(341,2576175541549400078886664677982240),(342,1080989263283650620),(343,855785096552431766),(347,255041643134135797104123379718),(349,101717106917416),(350,12416630837),(351,12416630825),(352,1099004210743418897),(354,33539064520726),(355,633902378470275652669387948084),(356,572019281995890729),(357,1148550410560045108),(358,563000534983155748),(359,571990141984759834),(361,74357719601440902302318798),(362,633901773564567417596147302440),(364,9335178530960543686844),(365,47832447131655),(366,563017031214342189),(367,8560329705974398378119),(376,12819292332),(377,12685107252),(378,139100906020916),(379,16980091054),(380,12684992564),(381,1139511322648936488),(382,16980090932),(384,76170443977821176980406325),(393,9408875428665966125239),(394,120960977658043),(401,76774980719650129333895310),(413,38388006958739093010702380),(418,77078097730863163929305140),(421,1031443076219510932),(423,1031444175261311109),(427,1134960438115999776),(429,15033565217),(433,2535551293966397795623174601556000),(435,572025879065714767),(436,32989308690452),(437,9408924968811555586173),(438,68726255411245),(439,16949705682579025691499415636292304936),(442,131951059345446),(444,110621361578704934185582662),(445,631418941535313043726579974278),(446,423386199232225349),(451,807167736395668423811933470726),(457,1819484489316114470),(458,224306412503116),(459,8892371100950639321293),(460,119860458823823),(461,631422266265797937140041416744),(464,2535581003922767081488068093747236),(465,626466274536057191738836697236),(468,9372085532106606420020),(470,378313914779222020),(472,77380661380304522873405481),(474,1080995317242536077),(475,9408924968811891384480),(478,981903480318443653),(479,572025878931587117),(480,77380661380305078736363560),(482,454910296910757896),(484,307042983466207710022134759492),(487,309511305987302251089151295506),(489,224854020571180),(490,69826572378191),(492,110621398517234025747955790),(493,77078356133924276428005536),(494,7637744768020833730696),(498,9445881440274957656105),(499,9408807865323961450646),(504,3468379745205874638852),(507,311994743623349231121865490508),(508,563003284902903825),(513,508963388110790697),(515,9408979020803848462524),(518,77379554490089513793355921),(522,1026939476591665204),(523,55531042119757),(525,508962289739964424),(530,14757823148216879308818),(533,73752887684684618646315140),(536,1153061708447277239),(537,9408924968812025708689),(546,131955757547605),(549,990910679573102740),(550,604182749218571719067552497716),(551,9002984002601856114836),(553,9261364524272049627284),(555,2576175537620022149189554646925356),(556,68723436593172),(557,563012082607071317),(558,508963389251969103),(559,8117540287062052216884),(563,631414407583770546413858341030),(566,999917878962077846),(568,77682560721752317327098006),(569,9408924968811555160125),(577,18611402973729130007254698126282760229),(579,1148544913069760644),(581,698235057862854988289532379194),(582,1153045214430617745),(583,77077544414117043821928500),(584,1148541614467752086),(585,623989487468036862131703652437),(586,70126147164364874680680500),(587,26391030841351),(588,277331515718241338869695234092),(589,137454054760658),(598,34155954703637576006574100),(599,14363033724),(600,563017030140862524),(602,1819524076029780000),(603,633902378211998708843492769982),(604,139103322218702),(607,986405429000274068),(608,1148557009375584445),(609,1148557009711046881),(612,9408924968811555643564),(618,1153060606586601646),(619,9076811516241478590662),(629,9076883578784056729640),(631,4649007398023202455628),(634,139104327958615),(639,1153061708514386092),(643,9408807863674694008982),(644,77078097897519442973646900),(657,4686035973815725793288),(658,77078097798420454123036742),(661,68727664525357),(663,9445818456958974992544),(668,222105577119788),(670,118211794960436),(672,6510313489),(674,53330340814865),(675,563005485268770869),(678,1842016232623218706),(680,4686036006804967260237),(681,8560320691072521740341),(682,1085494519158989007),(685,1062977070777794724),(687,8707894651364685938852),(688,21103522817663573781386730943262277636),(690,347129557624005317137678903435791748816951),(691,633901773564549401548370428064),(694,56631426015279),(696,56629546836000),(697,69827377602630),(698,572025878663061551),(699,5172633488774476053746941877870742),(700,74357719601440902302326991),(702,467993624581303731972219510824),(703,77077581330138584218648710),(704,1148557009375387700),(707,128108608659496),(708,132506789404712),(709,132506789388328),(710,572025878998343733),(711,131957033582633),(712,131957033566249),(719,378322711207911430),(723,69219046921744689315553428),(724,37480722248663321169739820),(733,999903583431557262),(735,1139531663681945745),(737,1135037413527888044),(747,38387453439304047811526660),(748,110621398472192531379150926),(752,70126147029240944149037108),(756,5192923329040936266926642786893864),(759,959370087072161844),(761,8265141262350816952470),(762,123709488275639),(763,14905541237433698803765),(766,999899734134145169),(767,11953940565911384195142),(773,77077913362518663212990504),(774,55531511914532),(782,9445818459157528158248),(790,1153061708783010014),(796,1148548762098712766),(798,216195324652363781),(805,9298113876332685008950),(808,16980549684),(810,16443547700),(811,16443416628),(824,344406301646194105058798040297971980361760),(825,38388006967750691788636218),(831,68726724927508),(832,30239724142614),(834,572019280653705284),(835,11419241672601058750221562253872293520290963857445),(836,1031386442443857937),(842,8560320643241886785589),(843,4888650045273899197649841059971124),(844,9408911450314413629510),(845,97927603583770077453402161),(849,1153060608667254972),(851,463909248217456662),(853,17531453724441157293981700),(854,28412966872745219692077060),(855,37782363308647188701167620),(856,9003096602489420021869),(858,314474552710833739215743172652),(861,77682892848727232232439986),(862,1148555359436914863),(864,7637744775168665985160),(865,1148550411634614491),(866,9445881516150320717996),(870,1153061708313116862),(871,1135032458745126981),(881,213856219611140),(882,571987392802971689),(883,216055242866692),(884,218254266122244),(885,8191178623127905370262),(886,213858904293420),(887,222652312633348),(888,3318039),(889,14905532220887924064300),(890,77078282337941882249027756),(892,3318025),(893,7674566190327542120583),(894,1085491219885859022),(896,247617327813474943094565208134),(897,2271877492634384626566694634569744),(898,3318037),(899,3350805),(900,3186967),(902,3252503),(903,131399223476265),(904,132503634845841),(905,3350807),(906,391843407506776071),(907,9261310487120478986302),(908,3318043),(909,3350811),(912,13429734148748914237484),(913,2751758353),(914,3318049),(915,9039918026994816311483),(917,3219749),(918,3252517),(919,9408852905170001952822),(920,247614305092953399719025221653),(921,69827377463343),(922,56630687965263),(924,3252519),(925,60480052568134),(926,56631627210784),(927,18112820773423618009964136053772451846),(928,216057927548972),(929,572025878662987793),(930,217707194990636),(931,1297089471992569865),(932,222105241501740),(933,123709488275508),(934,72845455315073572302602373),(935,3624304673),(936,216060075294796),(937,8560320698773867495464),(938,4575067281746565644332),(939,114910844297326),(940,508962289739964421),(941,216195324652478471),(942,38388006963242143821783062),(943,1085491219885859020),(945,3252549),(946,3318085),(949,3252551),(950,3285319),(951,3318087),(953,222657145061452),(954,218259904036963),(955,217709342736460),(956,224307217989731),(957,69827176570927),(958,7969952775289411379241),(959,1736791),(960,14295408692),(961,572013783833829431),(963,3800421136335905292304),(964,30226466282644251840389124),(965,125358688600164),(966,3318109),(968,5192928283521803781967651052036128),(969,71335072983979505063444614),(971,3318111),(972,572019281995685929),(974,19042611016975491673505796),(975,9076694405056833142919),(976,454910295165706260),(977,65289853135177458309832745),(979,1112492474402766900),(984,53332018831392),(985,59380540940373),(988,454900949786730537),(989,18135842856281024290144260),(990,572019281995743270),(991,9408830365177337749556),(992,8892321549808993599661),(994,88859811120687052333850660),(1003,378347999841009668),(1004,55531041890309),(1014,970583076095590595141503926313),(1015,9445818463005751959728),(1016,309517956776590751757066608661),(1017,37782363340203725060161580),(1018,1108011409998159889),(1019,631423777755140872551546732710),(1020,9408979013656217124916),(1021,1098998720098902164),(1022,9408852906269715611783),(1023,9335137992516717682876),(1024,1148557009174143191),(1025,8191210153272293859463),(1026,1130504673217904692),(1027,572019281593229374),(1028,70126147029229946415054908),(1029,1319623416538112078),(1030,572019281391902771),(1040,495452588020785193),(1050,138552828133500),(1056,9408884439714182652111),(1067,56631157776466),(1068,4649079440771954163756),(1069,69827377741886),(1070,34155106153410185635667988),(1071,563009333223923780),(1073,56631157776406),(1074,1031444175731146949),(1075,1071984270166614182),(1076,572024230469492798),(1077,77380144857964065217847501),(1078,5192928280801167213442283418861742),(1079,38388006886672702141603886),(1080,222105442885678),(1081,572019281996030039),(1082,30527517006295259758608388),(1083,1148557008301646014),(1084,34088551882774),(1085,76473561182726933536538812),(1086,33854018585804027250196524),(1087,9408839395470833500310),(1088,69827377725500),(1089,70126146939162904421793832),(1090,77077913186856835860447377),(1091,3542202753600629358668),(1092,7674624745369370665000),(1093,1148550411634647175),(1094,17114325164),(1095,1148519072331514006),(1096,1035919733248090153),(1097,7859159749997756579892),(1098,69827377872990),(1099,30240126828564),(1100,562979093835259945),(1102,69827377872958),(1103,77380144857960215316136109),(1104,69827176415287),(1105,9261238420729274294334),(1106,274745968568901670),(1107,387322213545590788),(1108,30240126607365),(1109,15053106167432971141196),(1110,5132068673494926788620288161873952),(1111,633899657944392071698568478760),(1112,3320765255823988736044),(1113,77078245457959033134047404),(1114,20771662165439751099645084773223088172),(1115,69827377619015),(1116,378322711073669126),(1117,1153060609606778932),(1118,77380587606836832189685934),(1119,1139543212379906212),(1120,105015844151461),(1121,138000320208948),(1122,1153060609002676412),(1123,14295687315),(1124,9408920468511067455663),(1125,2576175538829316989266697464004652),(1126,1139511873076510772),(1127,117661972742198),(1128,1022420481855356980),(1129,140200551833772),(1130,125352715100269),(1131,138544975421525),(1133,1153060607592603709),(1134,454896551404675113),(1135,9445872431976057053225),(1137,132503634845736),(1138,609138438938087785239549386760),(1139,572019281996005438),(1140,1139548160517644462),(1141,77380587570814084632207510),(1142,68723033874464),(1144,1130504672546816052),(1145,69822679760934),(1146,74357940935341591244529842),(1147,201766424133708),(1148,33854018585810625662386222),(1149,90712930852902),(1150,13221101638),(1152,9664012297),(1153,463901001746030614),(1155,56629546967087),(1156,139100905914420),(1157,563003286044147789),(1158,631416522429119541329473060934),(1159,32989040255012),(1160,178676679950412),(1161,65289853238766847614820412),(1162,572010484829143110),(1163,16980336855),(1164,9335097462319832735908),(1165,34088551882790),(1166,486444291267928132),(1167,74357940746170611323273268),(1168,631423173033954123608812273836),(1169,1148540514956067020),(1170,454892702644117542),(1171,463926289976598566),(1172,6494042131851214160008),(1173,1153060608197492910),(1174,14429610036),(1175,69827377856604),(1176,69822679785510),(1177,54431530385428),(1178,11953940565910712549380),(1179,454917442998018089),(1180,8855464076159572877366),(1181,68723637919792),(1182,633898146676441616215547707565),(1183,9445818464106941382829),(1184,77078319244940828349309135),(1185,609138438975003871658649239729),(1186,140204578291884),(1188,68727664943149),(1189,51133398310982),(1190,572025879736582199),(1191,55531511914578),(1192,6241755206),(1193,42540468488705584999568901700238418012),(1194,8892375604549931081892),(1195,38085258954455229361668140),(1196,1026920776303419446),(1197,68727664648261),(1198,604171565252566992884712636468),(1199,9002857885867558862900),(1200,8892371100950303449128),(1201,38388006891177951573426236),(1202,8523251547150365376551),(1203,563017027187785773),(1204,4169369527510876241969),(1205,553977392339886100),(1206,2292164854300498689402741293948981),(1207,62128917102660),(1208,77077507516135194125549774),(1209,62129655570511),(1210,12685000756),(1211,68725651431484),(1212,563000536661000252),(1213,55531042111558),(1214,77380587498711402630520873),(1215,21104029974474172029588672571012210732),(1216,42540468488702864658251884648648392744),(1217,508962286787174438),(1218,774709855079800873),(1219,8707709976289488437393),(1220,69826370789398),(1221,8322211924),(1223,53332018872397),(1224,122610378350624),(1225,77077913267912831046582324),(1227,1130506872912248884),(1228,30240126844950),(1229,8560320698775009009704),(1230,1153061709319880919),(1231,1148555359906676919),(1232,62126568153133),(1233,626467786025566787825887985704),(1234,7674638263316085088398),(1235,4612140932571314167849),(1236,9076653869361651695667),(1237,8892267487368991350926),(1238,563012083211083817),(1239,572025875844210729),(1240,596756317982466026143079628840),(1241,1148553160883421371),(1242,563012082338611285),(1243,9076811516241478590614),(1244,170159961016915195970731495582821633040402),(1245,2515288692007837601090940189351956),(1246,65289926931155452227412009),(1247,32989040254996),(1248,9445818464106941358256),(1249,77380144857963515462033613),(1250,495452589698629654),(1251,7674638264415596716168),(1252,1148557009375502524),(1253,1098981124422664244),(1254,77077544414117043620905126),(1255,8523409190731657134287),(1256,972895730301067411),(1257,56631627227183),(1258,631424986090592553798444965929),(1259,6788964831207721967668),(1260,1139528917520515124),(1261,604183958513357732669514055828),(1262,38387490413869084560539692),(1263,5192928280801130319949736476778537),(1264,534854476883373738474619723829),(1265,572019281995808830),(1266,6936804489577739493428),(1267,4868370109736678803360605614776400),(1268,563017031214735420),(1269,270245117720600596),(1270,609136323133165821067845468208),(1271,563012082606833700),(1272,972894630654484501),(1274,1842042070140002336),(1275,1148555358832615535),(1276,56631627538470),(1277,32946955209650384962371588),(1278,33854018585813373099032620),(1279,633893310382759229058416877628),(1280,9335178527112722571438),(1281,56631157776435),(1282,68722496970784),(1283,56631157776422),(1284,572025878663045173),(1285,56630687973398),(1286,9076843046387410083975),(1287,572025879736934494),(1288,3173222820734921252885),(1289,1040457422299242536),(1290,563005485335617581),(1291,62129655119889),(1292,60480052453414),(1293,3099332257800228478997),(1294,8486502182437828952214),(1295,2535603291982183741980529763196974),(1296,65289927034751441219412030),(1297,76473819184913245789143092),(1298,633902378396466153429483135184),(1299,1787975784867209222),(1300,572019282331623472),(1301,60480052191239),(1302,6789226060323853017129),(1303,9372080965826292457557),(1304,50583239294995),(1305,8117414159882596286597),(1306,8275532637153315603952261388664876),(1307,8449437548705657290792),(1308,37936842579973),(1309,16107307089),(1310,1139534415213011092),(1311,8486398587000874860689),(1312,563017031214538822),(1313,9445881516150925017260),(1314,5192928282311991996142401607950369),(1315,69825901371471),(1316,9445881518899099713708),(1317,631422266265793366462084489255),(1318,68727060865041),(1320,69826370822199),(1321,495452588557656105),(1322,119685870012375052243550249),(1323,1040457421293019176),(1324,68727060734029),(1325,6493974569610130808872),(1326,454896551270432809),(1327,633902378211949169247122006206),(1328,563012082606710825),(1330,9002857885867223064628),(1331,779210706197209128),(1332,224858516987950),(1333,73753182904656193364795432),(1334,62128917086216),(1335,508960090381459488),(1336,69827377815599),(1337,382843355748802580),(1338,563000534983155732),(1339,77380661380305078737010878),(1340,37480722248671019093557285),(1341,68726725288027),(1342,91812442480676),(1343,495452590436704297),(1344,69825498669118),(1345,1837530776884428881),(1346,1139532216055480524),(1347,10000318516),(1348,633902377916778744420364763286),(1349,1139531663681921045),(1350,9335178527112722612397),(1351,140199410892852),(1352,9445881521099398504638),(1353,62126433837088),(1354,37480722248671019093557292),(1355,47832917008403),(1356,11678351515),(1357,60480052510807),(1358,53332421550148),(1359,572010485097603104),(1360,1148557009375387838),(1362,633902377437118297076432035881),(1363,1148536114761842854),(1364,4612194980716322717749),(1365,347129557502573333633292426864745175646241),(1366,563012082606972948),(1367,4575211414528975290444),(1368,563012082606972981),(1369,1139548160517644476),(1370,463924642386993193),(1371,999917327058567313),(1372,1035888393273663529),(1373,38388006891177951707627582),(1374,4169396558455429054545),(1375,69822679752751),(1376,9335097462319832473640),(1377,74357203047562045128589462),(1378,6494033124651959435400),(1380,73751264200033611230380072),(1381,631424986754742956026634698902),(1382,7342362638823526662222),(1383,628947897750361596845895565510),(1384,572025879736918076),(1385,62129789739056),(1386,131399223615536),(1387,563012082338537504),(1388,68916889244808477129572404),(1389,1148536666665304247),(1390,68725651243067),(1391,9408965508355497582782),(1394,279803768761098829702734454788),(1395,14905541220390194741280),(1396,15089855533794372001813),(1397,59380406648917),(1398,7047043592457938182165),(1399,9408979015306290380975),(1400,38387933104204405648506956),(1401,563012082606710829),(1402,9408979020804720935127),(1403,1153061709319749815),(1404,9408979020803647135934),(1405,463909248687333417),(1406,572025879736934487),(1407,118209782145156),(1408,77077876509571710413684926),(1410,68725651152941),(1411,68726255427661),(1412,8389361723),(1413,309515236545891141054691188776),(1414,59380540940324),(1415,56631426277455),(1417,37782510918663762252046376),(1419,59380540940356),(1420,55531578957860),(1421,9335178530961013309619),(1422,968378385771675814),(1423,61028264697864),(1424,9003096605238333579460),(1425,37480832969669508069965873),(1426,33853944789819433645621292),(1427,2515296119950599907164331102814244),(1428,563009333156831302),(1429,8523595835),(1430,463926292661289037),(1431,56631627014151),(1432,9003002018100078477460),(1434,508960090381574231),(1435,1819524076835577909),(1436,572024229395554336),(1437,68726255132717),(1438,69827377455136),(1439,37782953708079925550268453),(1440,563009333827764284),(1441,1008885488952393824),(1442,563005484463267876),(1443,216060074876946),(1444,9076843046387410673871),(1445,22542538678277),(1446,77078319285472674971369662),(1447,67625804152854),(1448,53332153065504),(1449,990910129817288756),(1450,9261094287949012394078),(1452,26391030702085),(1453,454893802491289620),(1454,15053007084392475664460),(1455,572024229395554366),(1456,563017030140936269),(1457,9408979023553701355727),(1458,1837521980522930254),(1459,77077913263409231419187252),(1460,1085494518219399313),(1462,463926291520200745),(1463,33853944789827131569438764),(1464,314474553042870632792453718086),(1465,56631157809239),(1466,9445818460806795624557),(1467,309510702373046261654355296300),(1468,222105241526313),(1470,74357129228998971589320742),(1471,1148557009375043636),(1473,4648863265240792809516),(1474,314474553411792001818159595581),(1475,3320796782121629925382),(1476,9408979020803646873652),(1478,38386863166017186210103340),(1479,213859239911468),(1480,9335151509363249086651),(1481,463926292258414633),(1482,563017031214538785),(1483,7674638256168252850309),(1484,73752887684684622807072900),(1485,1139543212245655604),(1486,9445872508951535780027),(1487,558508482442772561),(1488,572025879736737840),(1489,73752444949314401466892296),(1490,309519165370229344977742381060),(1491,633902378211985201893505482950),(1493,1824027674583752780),(1494,1783495277937418316),(1495,1148536114828992690),(1496,9076626847213796114471),(1498,563012082606932016),(1500,77078245480472634096861318),(1501,1080987069898653895),(1502,14905541230838709436460),(1503,77078356138419077612617814),(1504,9076798001593969074199),(1507,508963386433019940),(1508,563012079989465129),(1513,68723168157732),(1515,4685860351023115575332),(1517,7859236316688711581841),(1518,1148557009375371469),(1519,8892267488468502978700),(1520,1076479072627450006),(1521,959367887646474292),(1523,53331616104480),(1524,8412548518521824772136),(1527,14832804046),(1528,68726255534157),(1529,311994743623349224523654709292),(1531,463924644199129120),(1533,56628540227631),(1534,2287643987311497232388),(1535,7315234848),(1536,8560329707622524969126),(1537,9076838533990616522902),(1538,27203708975711215706963988),(1539,968389382498730167),(1540,68727664902197),(1541,243207025469734916),(1543,76473634920157584555679894),(1544,8449613206687674122437),(1545,76473782561672966145056988),(1546,7584186385),(1548,9445872513900143747292),(1549,69219305198682468769243342),(1550,563012082606972988),(1551,633902376145341804362129260566),(1553,76473561092628545931092036),(1554,7010591510958125006983),(1555,62128917299232),(1556,62129655521297),(1557,74357424381469331744276614),(1559,56630687957060),(1561,33551454981412405790564396),(1564,572025875709927444),(1566,633898146676459607517467230240),(1567,12282159236),(1569,563003285440143392),(1571,8892253977669620867212),(1576,55531914567716),(1580,55531511914516),(1581,68725651120160),(1582,52232909922324),(1584,123159664394325),(1586,1139534415213011077),(1587,139102516609076),(1588,9445881516150320775343),(1589,60480052453427),(1590,572024230469533743),(1591,38387564173826530413551648),(1592,9445881521099398504670),(1593,73753035317191154599231637),(1594,9445881510652964102334),(1595,1148550411231813822),(1599,309519165997400627436425879556),(1600,9076770979996205965462),(1601,53330475032593),(1602,69827377741879),(1603,9076798002144061571207),(1604,9076838537839242788999),(1605,9335137996365948010660),(1606,1153061707440685272),(1607,140202833830103),(1608,572025878663061559),(1609,999917328870719671),(1610,9076798001593970188423),(1611,572025879736934462),(1613,138554573168781),(1614,12483657775),(1615,69823015346224),(1616,1153061708514320556),(1618,69822679760918),(1619,69822679785494),(1620,7584202769),(1621,1135039063399170237),(1622,9408924972111030304974),(1623,62129789599785),(1624,68723033915428),(1625,8892253978219376681096),(1627,1148557009375502388),(1629,128108541542441),(1632,1148557009375387855),(1633,9076798003793396162710),(1634,62128917037073),(1635,130299711848496),(1636,572024229395554372),(1637,14942317609997687635972),(1638,12027736550504988786756),(1639,7932955736241568268438),(1640,1148557009375502556),(1641,1416267481563153874216585487480240383430344748),(1642,9335065929974743187652),(1643,69825498677327),(1644,37783101318059662709833774),(1645,1148557008704381135),(1646,9335178535360133562461),(1648,968375087236694163),(1650,1013431974700957838),(1654,1148550408010080308),(1655,255032272667680624427061526532),(1656,9002979499001959817349),(1657,8523251547150365376678),(1658,15101305038),(1659,4161118240),(1660,7674638256168252833927),(1661,9408924972660920205478),(1662,38386715538020300621275180),(1663,8449599695888791535749),(1664,32946549349754468999479328),(1665,77380661434359821083853020),(1667,1842018980395655174),(1668,563003285440069692),(1669,8892375605649576943782),(1670,77078356160951921304895701),(1671,2535603286540910613948541442342918),(1672,279805279438555332391464910852),(1673,62129655373872),(1674,309512213788597724866498904108),(1675,68723168157716),(1676,16617114660564635238629881849370001412),(1677,563000534983090213),(1679,563000534513369133),(1680,1148555360443424943),(1681,828762948495523990),(1682,572010482681323537),(1683,1153054010859307213),(1684,97927603583770077453484102),(1685,1148557009375518910),(1686,1148557009039925463),(1688,9335178535351878426641),(1689,15089999627539622133777),(1690,10805035056),(1691,572024230469492791),(1692,1153061705090981983),(1693,9408771827179080302737),(1694,9261373532570748764310),(1695,631423777755100336306609701014),(1698,1130524467044843668),(1699,563012079385419817),(1701,76473450461726245939486926),(1703,563017029201076269),(1705,140754468692020),(1706,1153060609606721597),(1707,117107988676660),(1709,76471273272983257988120628),(1711,1148557009375518772),(1713,1148550411634647238),(1716,5172633493308612027649046307143830),(1717,604181238024403678542563123270),(1718,9408979020804250853428),(1719,46733271146501),(1720,463926290647785513),(1721,463924642387099655),(1722,572025879736991852),(1724,1153061708313092311),(1725,4686035973815725793318),(1726,75566940623003356736667826),(1727,2576135918400793430707230954848276),(1728,37782363340203724858834988),(1729,38387969813018027491590166),(1730,110016861775403971802210345),(1731,33539064520742),(1732,56628540219439),(1733,60480052543575),(1734,60480052568151),(1735,604181237950323938583386914886),(1736,110016861820450416187842604),(1738,8214690364031415881901383115702304),(1739,4649011904371877331020),(1740,62129185644621),(1741,572013781216305193),(1742,1148538315932745878),(1743,47832447107091),(1744,563017029335531597),(1748,855785096552431751),(1749,14315123789751604518916),(1752,4169324478868675223593),(1754,117112150016204),(1756,9445818456959444689056),(1757,62127776063527),(1758,1139541013222342862),(1760,307043285955912527111399260236),(1761,68727664771117),(1762,10256777048639016419346),(1764,508967234589573165),(1765,62129789452333),(1766,38386900045993434027507756),(1767,123709689569425),(1769,53332622811168),(1771,8117414157132810461236),(1773,508967237542346769),(1774,270246217769164845),(1776,247606143699950350403966746630),(1777,17531416839961858464342022),(1778,56631627522084),(1779,16980353230),(1780,2400521),(1781,53332153065540),(1782,463926292795285545),(1783,999917878961954963),(1784,549493036313665555),(1786,1067474069577007252),(1787,572024230469533775),(1788,572019281995890735),(1790,72846340961463739788607638),(1791,53332018831430),(1792,2576143351179480430227712962314284),(1793,234199826416320516),(1797,999917328065290387),(1798,34088551882759),(1799,14647129172425581174790),(1800,563003285440184340),(1801,117661570228361),(1802,178674532204588),(1803,1148550411634647206),(1805,18777556473201942259867721708987293700),(1806,463904850171043881),(1807,463901001410486280),(1808,252558206272996199300352745478),(1809,28715419661567709145317420),(1810,9445881521099197178046),(1812,549493033964576787),(1813,1148550411499913318),(1814,21104009729205490045424673557297070116),(1815,8818584112558756855958),(1816,2072790),(1817,572008833883758630),(1818,53330877685777),(1819,55528894382125),(1820,151045309478389147428267900932),(1821,67627347927127),(1822,1135039051049803808),(1823,56631426146372),(1825,572013783363805225),(1827,10773132750418941878293),(1829,69822142816288),(1830,224854221955118),(1831,31131795439656287464644612),(1833,572013782222954537),(1836,4612091385279905505326),(1837,463926292661051433),(1838,463922444504588329),(1840,68726725238869),(1843,77380587498685011130130452),(1846,34156250045217882449068076),(1848,4612194981816908029993),(1849,69827377856572),(1850,572025879736934455),(1853,1819516376025833504),(1855,34156176249234388490338350),(1856,55531042127892),(1857,77380661294669605875671081),(1859,563003286044237904),(1860,88255311515560969450618884),(1862,68723436593188),(1863,34088820334630),(1864,572024229798355023),(1865,123709488275664),(1868,68726255476821),(1869,69825901322327),(1872,454917444138770437),(1874,53331481591816),(1876,8523726907),(1880,62129655382057),(1881,62126568210473),(1883,68726724976693),(1884,9445872510601608790190),(1892,68727060545581),(1894,62129789599789),(1895,4575224926977527496780),(1900,30829748429675369062522886),(1902,6375989316),(1904,222109872152620),(1906,119989097577945141587787799),(1907,626473226745166383067178696836),(1912,67627347927078),(1914,1148557009375174839),(1915,38387896242240906133602348),(1918,68725986926624),(1919,240189082819664412155060797484),(1920,30239724142609),(1923,56630687752199),(1924,56631425835015),(1925,77078319285472674971312318),(1926,279256165937225769),(1928,50583239294981),(1930,414377900465774601),(1931,25692736060536827769069572),(1932,74357129229057799958372487),(1934,62128782958640),(1935,319784162389303300),(1937,8191178622027588354190),(1938,37936372719621),(1941,52232909922372),(1942,1040432681274671254),(1944,2250741493062791380996),(1953,68725584339004),(1957,68727664844845),(1963,9408884439714383716527),(1966,9298239945237286486057),(1967,8389492795),(1969,563000536124137532),(1970,69827176546359),(1971,62871189996858036395802760),(1976,9408695262138332397718),(1977,279801652587444636142385905670),(1979,55528894341140),(1980,69277554835508),(1981,9408979023553701388513),(1983,1130507972356915350),(1991,3025504733163744821267),(1994,13429788191944442880044),(1997,62129655373895),(2002,29140078370836),(2003,7305658333200229924999),(2005,15053115172981817532478),(2014,139103053717710),(2015,360325356336767013),(2016,243207025671061508),(2019,68726725247027),(2020,382836208453361669),(2022,222657547345936),(2024,125358352932996),(2025,609122116668293273752850309140),(2027,9335083949870810767524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x323429984bb0ebd 0x140436b81471a4e 0x61403c847988f2 0x12e468140798072) (w 0x13e436b826c8977 0x1304203426d8cb6 0xf0441444c19002 0x61401c86d70982)) (q (w 0x61401c847900f2 0x28e44548a6c8073 0x151c34a881480f3 0x33046f38cd0830b) (w 0x11e61208dda8783 0x130637084310fb5 0x280443d85f11b79 0x193448b8107020a))) (q (q (w 0x41633a850d133e 0x10c2083ccc10971 0x145468f44cb8dc2 0x96c39886ad11da) (w 0x14c668b8bd30032 0x18220e7c165039d 0x14ce7308d131a2a 0x156419a864712b9)) (q (w 0x164c2f8c6550ab6 0x25e419a88088c03 0x180617086008d17 0x2baa356c4a914dd) (w 0x29b40e8ce1b03a2 0x204c40a89590fb2 0xecc20946f79032 0x1c404f83dd03fe)))) (q (q (q (w 0xcf40e8838c8767 0x1f843f1807907f6 0x161c37b81d18fce 0x1af44d1839c8827) (w 0x379c33a850d122e 0x14ec42085530fd2 0x1f6c0e880390826 0x28020e8c0a10fc2)) (q (w 0x1a543f486751bce 0x14ec2c38f571082 0x25ec1ac8ada8827 0x11f43f387e307f6) (w 0x7443f080390826 0x2484324846683a3 0x14ec3268ac111a6 0x67c2c38c011eae))) (q (q (w 0x7460e880a08827 0x7842be8e0d1bc1 0x156c0148301023e 0x2f405f814d04e6) (w 0x51c68b8bd305d6 0x96c2618cf50fd2 0x14fc0e886590fb6 0x161c42080390b0e)) (q (w 0xe72233c0390a76 0x2bbc647831909aa 0x1fa436a887719b6 0xc6627c87e31562) (w 0x130e5a087f112f1 0xe423383190fcd 0x222218cc0a103a2 0x2484237800f0a4e))))) (q (q (q (q (w 0xae431a864904e2 0x3d5c27c819f0cb2 0xae629d858705be 0x18c29687570395) (w 0xae457f846502da 0x33d465487c30296 0x1fa43f380a71302 0x95c600841309f2)) (q (w 0x67c2c3857b0b8a 0xc6401c86590a76 0x2e7c301416d83a2 0xe742c9847f15d6) (w 0xc5c2e284d51a5a 0x21dc4008cdb15de 0x13e43f187e90daa 0xbac55487e284af))) (q (q (w 0xe40b687e704ae 0x3cc3ef81d10632 0x74607e8cd082db 0x1fa43f08b0b0fb5) (w 0x14fc70b819f03a2 0x95e22a816d0072 0x177c3f486d31339 0x192c4bc42b98072)) (q (w 0xc5e341881312b2 0x2c4c41c833d0985 0xbac12d8bd31a2e 0x18e42348cce8633) (w 0x29c67d857b10ce 0xbac18c8317033e 0x177c32c82570572 0x115401c816d0b12)))) (q (q (q (w 0x67c4338aa684af 0x95e12b80a08573 0x18fc51288410df9 0x1b0c36b84f918e2) (w 0x162412b80a1062f 0x1f8a0b6c03902da 0x344212bc7e708b6 0x234a18cc07907f6)) (q (w 0x3b4679800f052a 0x9a415d819f19c2 0x104e0b680390fb6 0x15742c9833510bd) (w 0x14ec0b586550ab2 0x4bc6bc839c88b7 0xa42232ccc10da6 0x13ac63981df04d6))) (q (q (w 0x14ec05c816b0caa 0x9ac14644678b12 0x57c6f4805e88d3 0xd7c1e685991952) (w 0xfbc00a897b1f36 0x177223fc33d078a 0x180c7cd823111ee 0x129443d85930c12)) (q (w 0x11fc1b744c3893a 0xcf44a7860d1b32 0xdbc17e84c286df 0xfec19e897b153a) (w 0x11542b1836f8ca2 0x1f9c35485870fc6 0x77a261c7e90fc2 0x140c21685091192)))))) (q (q (q (q (q (w 0x2b044208919073a 0x194432c853b02d6 0x158c354836e8a07 0x1f843f187e708aa) (w 0xe40b684c30a06 0x92c04f436f8fd2 0x116a04fc14500e2 0xe412b845b8b0e)) (q (w 0x1f841b784a702da 0xdbe32c8ba684af 0x1964275863f0d79 0x91c0cd81cc8987) (w 0xdc41ce41cd8b12 0x16d4094846d1986 0x1d446181ff169a 0x121c4ba8165049a))) (q (q (w 0x11f428684c3151e 0x5b412b85df08ca 0x7fe05080390cb2 0x1b543288cdb0975) (w 0x3e9a123c4f90cb2 0xddc0d0806101d2 0x7fc12387e884af 0x15da25dc03902da)) (q (w 0xa7c151830301aa 0x964321864902fa 0xd4c01182930396 0xee42e081f303f6) (w 0x19542ac855d18e6 0xe429d858702d6 0x1f9c4eb87e28047 0x64405815e83f7)))) (q (q (q (w 0x27bc42f82ed08fe 0xcf460e8595155a 0x104c01187e70fc6 0xe427c82470976) (w 0x3cc3ef81ff02da 0x1b5c5b182c68047 0xe6c0e18466848f 0x70e36186591c2e)) (q (w 0x1b5c3c8813f0235 0x2a440fe82d705a2 0x289430988e30b86 0xe7420589c1127e) (w 0x1b5c12381c31282 0x8c2ef85890d86 0x7fc0b680390cb2 0x92c36040238fba))) (q (q (w 0x286c5c786fe8073 0x140b6c019018a 0x232452481e10387 0xc145ff8c3283ff) (w 0x30a423c851f1e3a 0x5041208401198a 0x16242ef82b8848f 0x18841328ed88573)) (q (w 0x2bcc4f480d91d6e 0x24f206cc2eb0b2a 0x26cc521836f11c6 0x16242ef86590a02) (w 0x89a132c6d70d86 0x66c1908083048a 0xee465542c78bda 0xb5e0c4849685a3))))) (q (q (q (q (w 0x2a543bb8a271f49 0x11f418987da8737 0x127c252839a8627 0xb5c30481810b92) (w 0x8f41fd8e5b15a6 0x233c32e831f0303 0x8c34186751062 0xc4c41680f31066)) (q (w 0x61440d42d781e6 0x616370858f0862 0x2f24418856d1705 0x187c335844501e6) (w 0xbac1668691029e 0x1aa40c28835094e 0x31820c2c2d70046 0x1b840c288130862))) (q (q (w 0xc0c0c0418585ae 0x60633a86831c3a 0xb8c2d4838f12ad 0x284475989a116b6) (w 0x36c42e286d10606 0x6041fd8ad30c12 0x19d434186a90a1a 0x61432d823d01e6)) (q (w 0x1f843f382a70046 0xd6469e86ca8303 0x240c741830301aa 0x2a4a16bc65b1c3a) (w 0x21341758bc9148a 0x61432d850d05ae 0xc4e01181810dc2 0xa045fd8b09007d)))) (q (q (q (w 0x129c17588991e86 0x3cc18988351062 0x604011818504b6 0xc1424c8978807f) (w 0x129c17588990502 0x21446b88bfb1c3a 0x61412d803f1096 0xfe3f081810046)) (q (w 0x4ec7bf88910119 0x2360758acb07ce 0x11b4320835913a9 0x28c20c0c65b08de) (w 0x2f841bd4185817e 0x1904324879f0da2 0xc4e32d887f08da 0x13e40a3831f0119))) (q (q (w 0xdee01f87db0046 0x3540c085290215 0x387448182d70606 0x8c01f84f906f6) (w 0x87c0d6403f8fca 0xfe01f80a08217 0x1eea0c0c6830995 0xd7c1c5437b944e)) (q (w 0x38e21cdc3ef00b2 0x1f644c18e37017e 0xf9e12d8b5b11ba 0x100613e843b1f7d) (w 0x3fc6ce8377001d 0x102e1ce867b073a 0x104e173866b0961 0x1f6c2e2850d133d))))))) (q (q (q (q (q (q (w 0x10c6011823d15a6 0x10c2222c0eb0fb5 0x15da218c4c10cea 0x2ebc233c88f0c92) (w 0x6bc28680eb063e 0x204c011803f0cea 0x10c440984cb0862 0x1a941b88de68863)) (q (w 0x17140d585930b06 0xfec56980091d62 0x19d432c847d090e 0x193417b8023047a) (w 0x14343f186bd0a76 0xa5c011803f07ce 0xf9e3f486750862 0x1a0c05a86e11489))) (q (q (w 0x8b61168ad2816b 0x1aac28680b51235 0x129c2098899030a 0x96c01f865907ce) (w 0x1f8401184311f92 0x236c30240b58fce 0x1714181823d1d66 0x336c40088770972)) (q (w 0x8c05a803f0daa 0x190c23343e78fd2 0x1f6c218cbaf01d6 0x13e40d78bc90606) (w 0x2d401f83e70046 0x1bbc3ad8998807f 0x2fc18285390d56 0xbac68b8bc91ade)))) (q (q (q (w 0x96c1f38899047a 0x2843f38023007e 0x27545be8f14807f 0x2d632d8e1f030e) (w 0x31644a787591e2d 0x127405a88430836 0x194433a83fb038a 0x127c53c43e7847a)) (q (w 0xfec0dc80b50c12 0x2df44c789d506ba 0x1f9429f81870cb6 0xc0c3388eb307ce) (w 0x17144cf8adf0fb6 0x19d411e86a915a6 0x1f84011803f0ca2 0x1a9205ac7e90a1a))) (q (q (w 0x18142c983e79bce 0xc0c58085c50bd6 0x2d4549833105c2 0xfc3288023047a) (w 0x11f4243441b8cea 0xafc4648a8f052a 0xfc011841b0016 0x2d63f4850d016a)) (q (w 0x14ca20dce031c21 0x387c2e5801518fe 0x3b2411e8821178e 0x29143ed87e508cf) (w 0x2c2538b090cb6 0x2d434186e115ae 0x11fe286803f0046 0x380a24ccad70169))))) (q (q (q (q (w 0x2d2c0de82a5006a 0x166c277817f18ba 0x3ac428d83d112ae 0xfec11e84a7195e) (w 0x1aa45848a451d92 0x12c6253865b08aa 0x12ee01f874f0931 0x12ec34186e10961)) (q (w 0x2d423f85630932 0x2d62868023007e 0x119e75982e508cd 0x3360668a330525) (w 0x2a2205ac0b50fc1 0x11fe27c85eb06e2 0x1f6c3f480a70119 0x17841a2834e811b))) (q (q (w 0x2321a2ca87001e 0x8c05a84f907b6 0x1f6c0758124811b 0x23601f80b5011a) (w 0xd12092c00b1525 0x24b40a68303038e 0x7ec5e38467191e 0x196c01f87e50fd2)) (q (w 0xafc2c780b507b6 0x71e011808d052e 0x2f46578067037d 0xa3414785c5029a) (w 0x1904324841915be 0x2a1c1294067847a 0x53453e8582837f 0x1924033828d0d7e)))) (q (q (q (w 0x25a033c23d0cb6 0x10429389cd00e2 0x11c42358047009a 0x13e432d80670a12) (w 0x1034205404186ee 0x11e27c847f19ea 0x195429d8041037d 0x69c0ba800e8083)) (q (w 0x25d404386bd11e2 0x11a026c92d05f2 0x6fc020800901d2 0x195416087c3009a) (w 0xfc3548f7903f6 0x71c05a84f90a22 0x8c0468297057e 0x10613588f4807f))) (q (q (w 0x8fc50b87f511a9 0x2d40a3803e808f 0x5c42dc8986807f 0xfc3f3404d85fa) (w 0x2d64788403f8142 0x21e23e831280cf 0x31433287791c51 0x2d6438286cb07a6)) (q (w 0x14e418183050612 0x351c5e48d1705ae 0x8f432d8a6104b6 0xfe01f87dc811b) (w 0xc1426f89030d0d 0xfc43eb859f02ba 0x2f4c1758bc90032 0x96c44c87151a2e)))))) (q (q (q (q (q (w 0x2d6024810a812f 0x3b92062c63d0379 0xbb4092410b853a 0x2c19841259a8e) (w 0x20d20d3cbc902eb 0x2a843f441c7977e 0x8fe01f81fb8fbe 0x8fa129c0f30606)) (q (w 0x125c371429d81e6 0x1c845c187a50412 0x151c1548281029e 0x2fc4bb843d059a) (w 0xbac2538a750182 0x8c01f85f90d52 0x2a72060c7e104a6 0x82427781bd0706))) (q (q (w 0x310c28e8b83078e 0x1f6c005852118b6 0x129c01186a91612 0x28412980c108aa) (w 0xf4452940c18fc2 0x2d941c1837f0a3e 0x107c0c283270882 0xf4c67788a706f6)) (q (w 0xd40dc814f0e8a 0xc1470f8903030e 0x94e12d8fc90612 0x1fa217ccaa11099) (w 0x8c12982f91a56 0x11540608303007e 0x38dc05f86aa8627 0x96c7e48b5b124a)))) (q (q (q (w 0x33040978922868b 0x4be32d86d315f2 0xfc189834f8fd2 0x226401643138606) (w 0x96c2a382811a12 0x2e3c6d5437f85d6 0xe0c1768d1a8707 0x387c0c381b9002a)) (q (w 0x34243908692878f 0x28d429043db894e 0xc9c1f8cc430a3a 0x2e3c1e987a507b6) (w 0x102e2538309060a 0x370c3328f0b0fc9 0x129c18183c70816 0xc24189837f0d06))) (q (q (w 0xfc2fc80c1060a 0xc4c1bf80130046 0x17e406083050612 0xe0a189c023007e) (w 0xc2418287410fda 0x249c65b882e878f 0x6e400a8253078e 0x71c41a8e1f030e)) (q (w 0xfc2fc86a901e6 0xc4c06080230606 0xdfc009840a84a7 0x22121e3c3050612) (w 0x33b40dc8a8f02fa 0x151434987c903d6 0x3cc1e381e105da 0xdfc25383130606))))) (q (q (q (q (w 0x304182830904a6 0x94e011803f0bf2 0xa8e13180a30545 0x20b436981f1025d) (w 0x7c601f80f3107e 0x2d342e28a7f1075 0xc4e332861f0da2 0x1a4434784ab1649)) (q (w 0x6e400a8382878f 0x20e46c88a4b037a 0x1e94011803f0bf2 0x1d1c1e2440b971e) (w 0xc141998b77067a 0x2c1c5c7871d0612 0x1a0c28683130816 0xc0c12981f10cb6))) (q (q (w 0xa8a206c0c10046 0x107c22083c50366 0x102c3ce833d168a 0x196c341850d0626) (w 0x8c129830303e2 0x122a1e2c40d0182 0x13b46c088b1083a 0xc2418286a9078a)) (q (w 0x2c1c29c87970e32 0x1a0c28683130816 0x94c0f8882d0cb6 0xf1606080230606) (w 0x3c947508b591265 0x8c189840b078a 0x196c18181f10d06 0x94c060882d0a1a)))) (q (q (q (w 0x292c0dc43c581e6 0x3d2c347883903d6 0x20b432d850d0626 0x1a0c011803f01e6) (w 0x94c1e281f105da 0xe72060c3030182 0x1b2c33d81f19a4e 0x31dc36b865b09f2)) (q (w 0x3cc18187df007e 0xbac3a740c18182 0xcc4196823f04a7 0xbe21e2c0f30182) (w 0x1fa4695812f1c3a 0x4be01180c1007e 0x61c01a8b7d0835 0x102e25380671c3e))) (q (q (w 0x1f945a686411585 0x19c5fe80d50816 0xbac341865b094e 0x304011832d025e) (w 0x35469f440d878a 0x2bec15285c506b2 0x106e32d81871042 0x6e45a28a4b1071)) (q (w 0x53415f828c8883 0x2d3431786430882 0xfc206841b1076 0xbac34182e1052e) (w 0x304011832d025e 0x1aaa097c50d078a 0x129c48d8413030a 0x103657b8814878b)))))))) (q (q (q (q (q (q (q (w 0xfc36989c911be 0x304011832d05c2 0x110618f881a8837 0x2234220841b16fd) (w 0x106e097850d007e 0x106c19882530659 0x237c2c042538182 0x31c42e288211086)) (q (w 0x1b4c33a802315ea 0xfc4e4850d007e 0x385c445821c8837 0x87400987e2843b) (w 0x196c01f840b0fca 0x106c3f482eb052e 0x304011832d05c2 0x129c0338bfd0a1a))) (q (q (w 0xb84097841b0fd2 0x94c0608023065a 0xec4369883e825f 0x4be09787e084a7) (w 0x8fa1d8c4650fd1 0x204418f800b05d6 0xd1211fc331065a 0x32841ce434585c6)) (q (w 0x20bc1a28b7f1aa6 0xb8436989c9118a 0xfc0608023065a 0x4bc3ef434581e6) (w 0x1b4c27f412f81e6 0xd1411f440b807e 0xcb417687e90816 0x4bc0f080f30182)))) (q (q (q (w 0x8fe12d8898825f 0x1b5c53b8d351b71 0x11021a2c4f9007e 0xd1419682e1080e) (w 0x1f7c09780c1007e 0x1b5c25b434581e6 0xa32205c4f90cb6 0x19f44a982bf1182)) (q (w 0x1b1c316849d0c86 0xe7420285e5076e 0xb846dc840b191e 0xcc4196813f0016) (w 0x196c011803f0dae 0x4bc1a2893b09f2 0x5d4467441b8182 0x3041a2893b0836))) (q (q (w 0x304239832c82eb 0x102a1a2c12f007e 0x102e27c86d71b72 0x7e443687ef0739) (w 0x23040bc81d9113e 0x19f415f8a65051a 0x874638862d0c86 0x13e436b85df0d86)) (q (w 0xd1449d840b0fca 0xa5c01f86d7154a 0xcb41708331027e 0x304011812f02ea) (w 0x35b440840c18142 0x2c92097c0f3106a 0x34220bacfc71b42 0xbac2098281005a))))) (q (q (q (q (w 0x204c1e0881b005b 0x33420fcc53f0bf2 0xe22140caf91322 0xeac5b781b706ba) (w 0x3d7c58482a91d1a 0x6de1758f430466 0xf1c1bd861f1e11 0x8cc11581b70e8a)) (q (w 0xb441d82eb1ade 0x8cc115853f0bf2 0x6de18f829c805b 0x8ac01f81f9005a) (w 0xb601180c10466 0x206a0fcc03f069e 0x14fc2fc86a91ab6 0xb401f81f9063e))) (q (q (w 0xf6c19583f083f3 0x2c2437683d30f4a 0x1434043428d894e 0xb844c3408781d6) (w 0x234c19785af02e2 0x1f2c01080870606 0xb40fc828d1026 0x8c11d822b0466)) (q (w 0x304114803f0bf2 0xb9c56e40218a7e 0x205c72d8814805b 0x9741a18b2682e3) (w 0x55452e87b90c4e 0x8c0db817083f3 0x86010803f0596 0x6de14685470025)))) (q (q (q (w 0x21a154c2330456 0x841548813063e 0x30401f85f90046 0x1e2c72d81108043) (w 0xfc41a8ef51392 0x8ac11981b70046 0x844678831105a 0xfc2fc802301e6)) (q (w 0xa041ab40218182 0xfc70e83030652 0x2132043c0230182 0x21e01f80870782) (w 0x272423285e71211 0xfc04387e90cb6 0x44628682d6810f 0x210c17c8aed16b5))) (q (q (w 0x8c079803f0222 0x21346b888468223 0x8c01f81110da6 0xfc04382cb0223) (w 0x8401f82530142 0x8141bf40878046 0x2c147e48413078a 0x4c14641b7894e)) (q (w 0x6dc2538b050456 0x8c01f85f90182 0x18a413081748027 0x143418941758c46) (w 0xc0c1828325078e 0x6de119865b0d06 0xf341308d8102e9 0x6dc4108afb053e)))))) (q (q (q (q (q (w 0x5d61198d89030e 0x2c1c5c98e990ee5 0x20b40c3839302ea 0x3cc04380131076) (w 0x84060803f0bf2 0x8ac14640138046 0x7ea010c4a7160a 0x4c01f81d10882)) (q (w 0x237c3e6408781e6 0xe742d88619081e 0x8c3698cc11af2 0xfc2ef80c10452) (w 0x5d4220829c82eb 0x8c060823b0026 0x177c32c83b1010e 0x237a0bac03f0026))) (q (q (w 0x20d4097882f0da6 0x4c011808702ea 0x30f2043c0f3007e 0xe7478685b10656) (w 0x2bd46bc830309b2 0x1b4c6608d2b08ca 0x4be2ef86590452 0x23745ad83251421)) (q (w 0xfc09787e882eb 0x8c04380130182 0x1e2c0ba8d5e825f 0x4bc0e38835043a) (w 0x4c2b180c1007e 0x8c043829701e6 0x4e01f802304a6 0xfc2fc82a90045)))) (q (q (q (w 0x4e3f080130182 0x21e40d8f7b1029 0x13e466884330fa5 0x1b5c11489df19ea) (w 0x132406080230476 0x211a097c013007e 0x13e436b812f081a 0xfc009865b010e)) (q (w 0x20042c28846810f 0xfc04385df062e 0x21e07987df0026 0x4be29f817104f1) (w 0xb842038e5b1099 0x5c611585f903f2 0x14fc3d98cbb16e9 0x2e2442687d30822))) (q (q (w 0x1b5c114812f02e2 0x304011823b007e 0x8e00984f9010e 0x21e2ef88010fd1) (w 0x1cbc01f80130046 0x44432840238026 0xfc083826d19a2 0x21c3f480230026)) (q (w 0x8e257803f0026 0xfc060822906d5 0x1f7405080130046 0x1b0c4e1839c8027) (w 0xb62011c5df0dae 0x2f41dc89bf05c2 0x193c267844f0892 0x30650d8bd2810f))))) (q (q (q (q (w 0x1e3402f8ea50965 0x15947068e7b0df2 0x1e434184350fca 0x4c32786751a62) (w 0xfec2908c270902 0x3484545405f8cb6 0x2240e2839d137e 0xfec02f835b09a6)) (q (w 0x196c009864f0cea 0x3dc55541078fce 0x243c05e8a1b022e 0xd6c0e28073137e) (w 0x19d41fd805f027e 0x41c26784350c9e 0x1a202fc7e70026 0x196c69082f7192a))) (q (q (w 0x41e2698675084e 0x17e3ed805f0fc1 0x1d544a885691b0d 0x164c4b98603155e) (w 0xcc4170823110f6 0x12042b2832f19ee 0x10d46138521093a 0x4c32786750d06)) (q (w 0x41c432411187f6 0x4fc3fc89d90112 0x1f9469887c30222 0x193c33a865b0fce) (w 0x1b843ed805f0026 0x36a083c7e10a1a 0x17e083801300be 0x13bc5f3833516a5)))) (q (q (q (w 0x3bf424e84a101b7 0x1aa40cb8c270a42 0x4461fd84550026 0xc0c1948ad50d99) (w 0x3060608d16825f 0x3a0b8c24b1349 0x2b120bac06100c6 0x1b34446812d0496)) (q (w 0x24b408a817513ce 0xd6c09780c10f02 0x1fa42868111027e 0x1f943ed83fb00be) (w 0x41c00984350fce 0x41e3b285fe80bf 0x147c24e848101b5 0x115400986a90a42))) (q (q (w 0x17c3f040db9dfa 0x3ef40818d6a80bf 0x267c1ac804b07c2 0x109c18f80eb1926) (w 0x40e009864f0cea 0x4f439d81051089 0x35a41ac804b0b8a 0xc7c0758c93133e)) (q (w 0x196c33a81031096 0x132c02f8013084e 0x2d0a081c50d00be 0x267c6b485c5028a) (w 0x20f432d831f01d6 0x40c02f84cb0cea 0x2a14686405f8a1a 0x40e32d8bdd1982))))))) (q (q (q (q (q (q (w 0x18c08b80f7001d 0x32cc268807300c2 0x2e5c007410584a2 0x102404280e901c6) (w 0xc0c082839d0a0e 0xd6c060808904a2 0x345c0cb80bd027e 0x10d43ed87e50fd2)) (q (w 0x306009805f0206 0x11d4584835917e5 0x168c1b180e90942 0xd342a48bf7001e) (w 0x2d4c29b873d066a 0xe744d884d10fc6 0x196c3548089125a 0x4162fc8013084e))) (q (q (w 0xde4744872b0f5d 0x2d4c3f183350a6e 0x4c3c086a919fe 0x2fcc3f141118022) (w 0x111c5848c5b0c16 0xdcc0078111093a 0x1aa443f847506b2 0x1fa42fc84270cb6)) (q (w 0xf0c49680130206 0xa24680868e8223 0x190c332889305c2 0x3c0b481290da2) (w 0x35407486810242 0x4141e185e50222 0x196c77e8781125a 0x41600981030fd2)))) (q (q (q (w 0xe74007807314b5 0xdcc007411199e2 0x10240428b6707d2 0x22412881110bca) (w 0x41409f835b018e 0x30432b87db0fca 0x3063f0801300be 0x442082c92d001d)) (q (w 0x1b41ee4115828a 0xf5c749411780c6 0x109c4b8865b09ae 0x17e009805f08ee) (w 0x2a2c4df82e100d1 0x95c16384d30253 0x1f9c3ed8d310f86 0x4c32786750fc2))) (q (q (w 0x7fc4df412d80be 0x1fa43ed8bd305d6 0x1b842b18013086a 0x4b6096805f0cb6) (w 0x2664181817d0fed 0xdc423a80d510f2 0x4c213865b0bd6 0x121c04483bc827b)) (q (w 0x109c23b89cf0026 0x4b6009812d00be 0x3dc41bb8271001d 0x67c32d8aff08ea) (w 0xd34044839c832f 0x3fa0dbc0cf1662 0xddc474800f0b7a 0x65c23a831d11a6))))) (q (q (q (q (w 0x19d4213865b15fe 0x193c7de81b71f7a 0x132c009812d00be 0xdc464940ff825a) (w 0x4c02f842701fe 0x4c09685f5025a 0x3c1a6839c81ff 0x24b40448bef16a6)) (q (w 0x17c213865b1912 0x252096c01301fe 0x954031806f0496 0x223407183e9001e) (w 0x17ac64a81230262 0x2c0432d837108ea 0x17c213812d0bd6 0x273c226406f8026))) (q (q (w 0x195c21384770ffa 0x4c02f80ff00de 0x1be08187e880bf 0x70c68b40958026) (w 0x2543ed80e397a6 0x7840098563086a 0x177c32d89b303be 0x256060805f0986)) (q (w 0x2d3431c84eb1289 0x4741ce40ff8bbe 0x230c3238b4d1082 0x2244ba800f1126) (w 0x196c2138c89125a 0x26cc0ef81650f02 0x3042ef85890986 0x17c081865b012a)))) (q (q (q (w 0x266c57f40958026 0x66445986391efe 0x3062c581dd0bce 0x15aa096c0cf19fd) (w 0x9bc2e286bb0a6a 0x3044a281df0da2 0x109c32d88d30d8a 0x306009865300be)) (q (w 0x4c60e98b6f1d6d 0x162c06085af14d5 0x14d429b88470ca6 0x17c081884d121a) (w 0x3ac6498359063e 0x1f92060c013084e 0x640b08543121a 0x3a3422c866b1d6e))) (q (q (w 0xcbc10288ed1706 0xa5c35482eb0666 0x17c2fc813f063e 0x324c025813b06b2) (w 0x3ac18f8013084e 0x17c15c80950182 0x355c48f40c1812a 0x34c56441038cae)) (q (w 0x3b408180e5001e 0x30432b82690576 0x25632d8013012a 0xc5a060c12314bd) (w 0x124429780c10b12 0x196c02f80950dae 0x2f044ea405f8026 0x1f6c3f2865b1206)))))) (q (q (q (q (q (w 0x4c21387e90cea 0x2343ed409580be 0x4c21a808d8fce 0x25434186e100be) (w 0x23246448128812b 0x109c32d8d310f86 0x4f47de864f0cea 0x1f6c3f48013012a)) (q (w 0x23204ac7e10fce 0x25434184350dc2 0x32ba046c05f0026 0x1fa433a83fb13ee) (w 0x1f843f3808d00be 0x24d2046c08d0302 0x1bc04640958ec2 0x61c71540c18026))) (q (q (w 0x5b43f182a302fa 0xbac5e98d1711ba 0x1f6c11f8013086a 0x236060808d00be) (w 0x3ac64981451439 0x29c17585450f86 0x23402f80c1084e 0xc7c21840c18026)) (q (w 0x17c04681af0182 0x30651f8c92811b 0x22b2046c08d0fc1 0xafc63340bb8176) (w 0x17c009808d0fd2 0x8f400580ba8207 0x1fa43f3867507f6 0x1bc02f80130cae)))) (q (q (q (w 0x1be04681030026 0x1b3436383211009 0xfec65785c50f02 0x196c00982bf0fce) (w 0x1bc34186e1011a 0x2d9c67840bb80be 0x3c62081c1450cae 0x264c081800f01d2)) (q (w 0xfac1fe87c3028a 0x48e49684270cb6 0x11d41ce80451965 0x40c00780e9192a) (w 0x36c09f835b19da 0x196c49680890246 0x1bc0468013084e 0x1c3c36640bb8176))) (q (q (w 0x40e3f386e107f6 0x2c081812301b5 0x1a0c05d80a700be 0x1f840378013011a) (w 0xc0c43b87e880df 0x124406a87db10f2 0x252046c01300de 0x2f4c5c781530366)) (q (w 0xd6423b84350efa 0x266411f865b09ae 0x35404687db10f2 0x17c03780130922) (w 0x17d403780130e96 0x17e286806f0026 0x31ba037c19f19f5 0x1fac6138521094a))))) (q (q (q (q (w 0x23602f83fb0fba 0xcbc19882031c99 0x1f9a04ac0771dc2 0x17c3f5408d811a) (w 0x63431181908177 0xcfc19e8331045e 0x333477082e310e2 0x2ba404a8077180a)) (q (w 0x14843d88a9f072a 0x36e1858238812b 0x2adc6f78889001d 0x36c0a280330fb6) (w 0xff428987c31c1e 0x136422a809507d6 0x1dac3968bab09c6 0x144423e87b1175a))) (q (q (w 0x25605d808d0bf2 0x40e3b98ae71719 0x189c1ec83651ae5 0x10ec0f1827d0c46) (w 0xba403b83331a0e 0x1ed41ca851d0206 0x2a7c28f83ed0ee6 0x17e404a80778f62)) (q (w 0x632046c0bb011a 0x27204ac6e90146 0x2343ee409d8732 0x514659809c811b) (w 0x40e204839c813b 0x48e1288cb3013a 0xb841958cc70d45 0x25a442e8bbc8253)))) (q (q (q (w 0x26fa09ec7730252 0x284415b82111c42 0x24c4185803b0d72 0x2cac12d8ca517ae) (w 0x9fc406813c82c3 0x1b7c0948d6f15ca 0x28243f485110fce 0x129424f8519093a)) (q (w 0x274209ec5151656 0x18c1c5800f06b2 0x4f4091805500c2 0x146428a81610fb6) (w 0xd6c22a813f00be 0x144450487e9122e 0x27c26a8bba827b 0x11b40ba81d903b6))) (q (q (w 0x146c26c8def156e 0x17c3f386df07f6 0xcd43e041618a22 0x67c1c4840f1bfa) (w 0xd646f3839d0b12 0x10bc4e88c811856 0x1540308063001e 0x111433181610246)) (q (w 0x4f466b80db0fb6 0x11f41ad87e9122e 0x4fc28884551412 0x1ae2046c08d0176) (w 0x3b6209ec3110422 0x2ac18c41619342 0x19bc17182cf10d2 0x3294498803b0616))))))))) (q (q (q (q (q (q (q (q (w 0x2343ee40ab84b6 0x1acc4b586b8811b 0x6e42b4838482cb 0x15642ab814d066a) (w 0x6062858ab682db 0x1a7434f8de705fe 0x164c326816d0c7e 0x3ac465786df10aa)) (q (w 0x163c288823d0d2a 0x1fd43ea83fb109e 0x207402f866310a6 0xb220b6c05f011a) (w 0x1f9c3f2818d87f6 0xe720b6c16d011a 0x16dc2dc89170302 0x213c72d88488303))) (q (q (w 0x210c36f88de8323 0x65e02f8511031a 0x28244268e5b108d 0x212c72d8844836f) (w 0x5b40c881b7032e 0x2f220b6c05f011a 0x26ea0c8ccaf10b2 0x32bc4f685cd0876)) (q (w 0x14ec29f823d1d62 0x127c252892b034a 0x1a0c1fd865f093a 0x16411e88e4832f) (w 0x2eb46e08e0f0b8a 0x335c28d896d09ba 0xfec29d853f0ac6 0x17c36f8196834b)))) (q (q (q (w 0x197c22a81a50a22 0x5b43ed8683011a 0x2ba44dd41978176 0x6945b2849f094a) (w 0x14fc7ae8eb10b9a 0x2340cb8a0907f6 0x2ec0b6865f08aa 0x190417f869e82db)) (q (w 0x5b60b687e6832f 0x2ba430f8cc916c9 0x5543d089370c1a 0x1b7c46f87e2834b) (w 0x2340b6851100be 0x211c36781a4836f 0x2341fd81b71412 0x38b20d2c16d0176))) (q (q (w 0x153c54e87b903da 0x55419e860d1632 0x2340d288450a8e 0x3e920b6c16d0176) (w 0x83c45841a595d2 0xba41c58c5d0796 0x1ec4048827b05c6 0x1c8c02e83fd0486)) (q (w 0x50411d85451906 0x43c623839c8123 0x20c55b81330a16 0x3ac17b82ff0636) (w 0x3c8a087c917028a 0x102404289ab0a16 0x324a099c14501d6 0x136418d81ad00a2))))) (q (q (q (q (w 0x190c5aa82b3056a 0x2d92028c6630c82 0x6de271851513ea 0x17444ee81a516c9) (w 0x3bc20d2c4a5093e 0x59419386230802 0x14640d286b90d66 0x6960db80771656)) (q (w 0xa44ed898503dd 0x1934352811f0c7e 0x7160aa860c8387 0x125c5c380df0161) (w 0x3334458820d0c46 0x3e940b283d90bb2 0x1ed45bc876901ea 0x1d4438d871315d2))) (q (q (w 0x129424f8b650ee6 0x6dc03b85191656 0x37c07a8f8e8163 0x16437887190dd2) (w 0x1d243a2833f086e 0xf342ea83850716 0x295206fcfa502ca 0x188c1868327144e)) (q (w 0xe146648fab06be 0x2c406f843b15d2 0x6dc03b8b2b0a32 0x6ea058c49f094a) (w 0x69206fc0590312 0x2c62fc80b10bf2 0x4cc087805107cd 0x1fa43f185ab0c9a)))) (q (q (q (w 0x282404881af0f86 0x19465940f581d6 0x93c1ce82df02e6 0x161445f8145122e) (w 0x1f0c796853b0aaa 0x3ac07a87e90fc6 0x7145048091035e 0x23405d87db0162)) (q (w 0x4e2048c16d08aa 0x243c18280bf029e 0x1a8c1708eb3137e 0x8f43048db10b26) (w 0x3f24429885507f6 0x144436f84a7093a 0x3eac28c838a8163 0x6cc0d88e4d0662))) (q (q (w 0x24c40db8bd71e1a 0x115405886e50616 0x2c7a058c4a500be 0x6cc03b88f90a32) (w 0x6dc5eb81a50d72 0x2ec372830b1262 0x23422a80b10bf2 0x1de252849f0122)) (q (w 0x115405d8cd701b5 0x3cc203bc09100ee 0x1b941858f0d1c1a 0x226452e8b248123) (w 0x36e2e7822c8163 0x2dbc3b283491991 0x3a3452e87ab02a6 0x97475b82e71b0a)))))) (q (q (q (q (q (w 0x1284254866703a6 0x48e0a2812281eb 0x4520a9c6431635 0x45646382510266) (w 0x15620b2c20710f9 0x142c608416d8b0e 0x3c01583b282e7 0x46c52d80f702ea)) (q (w 0xbfc0ec81450b7e 0x2ada015c0710496 0x51421685050182 0x1b64089852e8183) (w 0x159a07bca3d0ffe 0x44e36c84fb028e 0x27c51f8e0b02e9 0x3a04fcab70496))) (q (q (w 0x1b5c0f841a580c2 0x24a20d8c147076e 0x129c41341b3848a 0x235c3ee41b790a2) (w 0x71e17789ea838b 0xd220e8ca2f1055 0x284c007401d803a 0x109c32f8c8903a7)) (q (w 0x77632f8c8883b7 0x78e27884f71835 0x18dc09a804b08e9 0x7b6216849b01f6) (w 0x84a0f7c35d09d1 0x7c6188820b1b76 0x1d1203dca9900f5 0x22f20fcc2e705de)))) (q (q (q (w 0x142c088824505ee 0x193c48b802b156e 0x452015c14509a6 0xe72088c64f122e) (w 0xcdc5b741158b4e 0x10fc221868d083a 0x192405a8cce83f7 0x2ada025c04b1926)) (q (w 0x1b6416a40b589f6 0x4ea0ffc4cd01ee 0x65c2fe404b8096 0x379c1b8850b08ea) (w 0x60632f818111d6 0x6f2025c0eb0095 0x15420c1c1830406 0x65e26e8bab1506))) (q (q (w 0x1414060824f0bf9 0x276c01383008183 0x3c13983510abe 0x114a013c6530192) (w 0x17ac5f742038c5e 0x14ec329816c840b 0x67c2c3857a82db 0x231c01342078a76)) (q (w 0x1e7c31f8bb8804f 0x6c2105c57b10ce 0x37f20d8c4c70112 0x1724488420d833e) (w 0x83e30486071a52 0x22c2109c23d034d 0x173c10983071216 0x199c16e88951d0e))))) (q (q (q (q (w 0x6cc0ef421387f6 0x8be1338bfc845b 0xa6a118c59f121d 0xd6452b423989a6) (w 0x2041da8226849f 0x16ec0ef82450366 0x299c03f8145111a 0x18fc6454081828a)) (q (w 0x24fc46941b39832 0x1c02113cc770bca 0x23f42ad42538a26 0x18740b385af07d6) (w 0x10ac007416786c2 0x136c26f83f684ab 0x96c10881f084af 0x7c4706816083e3))) (q (q (w 0xfec18580ab1262 0x2ae3f387e10fd6 0x5861088d8915a5 0x2520cbc197141d) (w 0x329454088071cfe 0x29443a2872d0616 0x58476686031456 0x1fac1fd80790b8e)) (q (w 0x96c05587e70fc2 0x173427186b28157 0x1dbc1d38ccc82c3 0xaa108cc6f09c6) (w 0x19340c0402b918e 0x1384108418181d6 0xfec61384b50a42 0x1f7c015808c8423)))) (q (q (q (w 0x86a02bc7e100ae 0x128439982dd02c2 0x2204333807d0952 0xd6c02b87e905d6) (w 0x1f9c3f286df0422 0x1fac05587db0fc2 0x65c01587e880af 0x1b7c3a483d30f86)) (q (w 0x3b340468ea908f2 0x21cc2e38df90fbe 0x1fac3ed83fb00ae 0xae05587e70fc2) (w 0x15e07585f31925 0x1f72055c649050d 0x142c64a407780ee 0x245c269839d00d2))) (q (q (w 0x14ec3448fd70f86 0x225c3f182e1029a 0x197c1fd8b5b137e 0x1f7c03b84270fca) (w 0x65e3ed87e900d6 0x1641d680a3194d 0x134c598833514da 0x193c21a8197017a)) (q (w 0x1fa403587df00ee 0x60203cc7db00f2 0xfec34487c30dbe 0x60601587e10fce) (w 0x6043f186df1ccd 0x1f8403b87e909a6 0x301c56741978056 0x25bc49b83590a6a))))))) (q (q (q (q (q (q (w 0x2cc42c887e3066a 0x65c05e84d30302 0x1fa4327865f0fce 0xac3f08077084e) (w 0x1fa403587df00f2 0x1f9c01587e10fd6 0x165400e40798fca 0x1d2450f8ccd1d1a)) (q (w 0x138425387630ed6 0x14845d68bab09ba 0x199c1fd8efd184e 0x6062c687da803b) (w 0xbac44085150425 0x740c0866702c2 0x1e433382dd02c2 0xac3f087eb01b6))) (q (q (w 0x1f843f5818d0fce 0x80a00ec7e70056 0x2245a680810192 0x11644f8802c8057) (w 0x112405580c880f3 0x18d414340818896 0x20622580810192 0xaa055c4211b2d)) (q (w 0x1bea015c6cd040a 0x1cc040800f075e 0xd8460f88628103 0x1b2c05e820282c3) (w 0x39ec3708c050606 0x136c24e877305d6 0x309c5a8852109b2 0x1f9c1fd847b1dfa)))) (q (q (q (w 0x10d44c580370fc2 0x196402f87df007e 0x14c20c0c01d0fca 0x65e175843513c2) (w 0x2fbc1de80810739 0x231c0ba802b0a1e 0x65c3ed80a7033e 0x4fc1ad86e10112)) (q (w 0x1f843f3847b0302 0xfc21a898b006e 0x1f9400e805f0fbe 0x2062508b348057) (w 0x224287886500f1 0x1b8471e812f0322 0x8d43f18bc9012e 0x11ec354802b0f46))) (q (q (w 0xdc3f087e707f6 0x1f7c01f84351316 0x1bca015c01d00be 0x1d8c4e9869b1676) (w 0x1ddc3b9820f0f12 0x378a00bc38b002e 0x15bc01d81b50f0e 0x2d3c2e58b05011e)) (q (w 0xb430186090c3e 0x12a42cd86ad1482 0xd84617838b002e 0x262c040802b08ba) (w 0x1f9c3f087df07f6 0x7401f805f086a 0x4f43368abc802f 0x239a00ec77b03e2))))) (q (q (q (q (w 0x1dec1f783f515e2 0x7ba015cdf9061a 0xc2c7b289e30cda 0x92c441403b8b8e) (w 0x3401284291242 0x15fc7ab85eb1c26 0x284c2c3820714ae 0x67c32c853b0ca6)) (q (w 0xc7c4018068801b 0xb840a584c70a02 0xfe0d48da8804b 0x13ec04f89171b9d) (w 0x241c44e40698296 0x15cc61c89dd1162 0x11641b083671d36 0x2942448b4680f3))) (q (q (w 0xb3c5958737137e 0x7476c819305c6 0x23cc18589a11c1a 0x2d43e1401d84b6) (w 0x81c56085c51952 0x197c3f3853b0b0e 0x5c3f287e9011f 0x110c3428ece812f)) (q (w 0x3a0419e8d99083a 0x1f9c28880970fc6 0x17d43ee805f0fd6 0x23c3f24097802e) (w 0x76405a408f802e 0x27b204fc4cd0b7e 0x27c51d87c30482 0x1f9c0a380eb0746)))) (q (q (q (w 0x1f8c19e84cd0cbe 0x1f7404b80bd011e 0x743ed819f0bea 0x1f9400b85110fd2) (w 0x1f7c02f87eb0fce 0x58c1128ce4803b 0x14ec2c3820709f6 0x1f6c3f180eb033e)) (q (w 0x1f42c68ad10606 0x197c3f5801d05d6 0x1f9400b87df00be 0x93c22b401d8fce) (w 0x25243ed87e30b36 0x2b447398733060e 0x1f9403e86670b1a 0x1ac3f482eb0fce))) (q (q (w 0x1468c408f803a 0xee47af85c103c2 0x194c0b6855d0b26 0x3643f1853b0b0e) (w 0x2f4c0ae814d0032 0x1f943f3825b1a2e 0x25e03587e905d6 0x16540a6816d0fc5)) (q (w 0xbac33f82830b26 0x171465487c2814b 0x19643f38207001a 0x18141f78968801b) (w 0x171404540b58c06 0x3d7c3328669016a 0x16544f489130672 0x2f400687e3055a)))))) (q (q (q (q (q (w 0x25c3ed80a7014a 0xbac04787eb0cb2 0x1ac07987e90fba 0x5c3f2801d08aa) (w 0x1e5c01d400d8fce 0xc2c6e4874911ce 0x3aa4288825b17f6 0x17c3f585c7002e)) (q (w 0x7600687e70fbe 0x1f6c3f4856300d1 0x5c65487c3003a 0x1f7c02f87eb0b8e) (w 0x1faa00ec7e7001a 0x1f9c3ef805f1cea 0x27fc6e787c28077 0x1b6c0f68ca905d6))) (q (q (w 0xec3ed80eb028e 0x743418a0f09b2 0x1fac2e38563002e 0x343f387df00be) (w 0x3cc57e898a803b 0x1a600e800d0fce 0x345c5fd818f17a5 0x144412d8f0705d6)) (q (w 0x3cc4c58361002e 0x1a400e800d0fce 0x9fc7368c6a8117 0xd47e0408f88b2) (w 0x3b741c589c50036 0xd846cb83ef0b92 0x2a6c2fd8d8e812f 0x23c05e8097812e)))) (q (q (q (w 0x1f8c24e894b0ca6 0x302452089e90d22 0xbac280852505ba 0x22c3ed80a70cba) (w 0x1f741b080170a22 0x343f380f31316 0x3603487eb003a 0x303c451808706a9)) (q (w 0x1fa406a8cd518ca 0x96c2c6830b194a 0x1fac3f2865f084e 0x305200ec47700be) (w 0x2d6c0c281431f2a 0x1f747e48a270122 0x1d1439287ad003a 0xcc417188711c9a))) (q (q (w 0xc2c64f89a11c1a 0x17c3f585110dca 0x1f9c0068017047a 0x21e7e98eb280d3) (w 0xacc6e7801f1ecd 0x1904321867703ba 0x1a940a484fb0cbe 0x13340e180710236)) (q (w 0x1f0c0a4808705c2 0x1f8c3fa864d0b72 0x197c00687e70f42 0x3cb400b85f50fba) (w 0x2ec41ba401f81d6 0xbfc04f8df502a6 0x7c05e8147099a 0x6bc32f80eb1e5a))))) (q (q (q (q (w 0x1a43ed8017001a 0x33f200fc7e50fd2 0x15846e2841d0736 0x1c343ba8df10c56) (w 0x26fc44b845903f2 0x1b9412d866705ba 0x1a67e48ab114b2 0xe6c0dd827b16ed)) (q (w 0xc3c37786ab00b2 0x1a405f8a110bee 0x743ee8a591f92 0x199c16e80170dca) (w 0x1f7c00f805f0fd6 0x27fa00ec7e7001a 0x1b6c07d82eb1b9e 0x52c07584fb026e))) (q (q (w 0x1f0c00e87db014e 0x1fac00f8683008e 0x5c3ef805f0cbe 0x763f2800d0fce) (w 0x2cda00fc27b0741 0x5343c940599f9a 0x21c141859301c2 0x118a034c2eb0cfe)) (q (w 0xe047e084610156 0xfd410481bd092e 0x351c0c88b8307de 0x1c611e8b591792) (w 0x1c4016849d004d 0x85c3ed803f00d2 0xb0402c87eb0cb2 0xc0c3f1853b0ca6)))) (q (q (q (w 0x351c5e48a61027e 0x1f9c28881af1c7a 0x1ac3f487e5001a 0x5c00e80f30fba) (w 0x1f7472d85a8803b 0xac07585f5145a 0x8f451481af0a22 0xfd47548d9b0fb6)) (q (w 0x17c3f585c7195e 0x3400b801d0fbe 0x3cc4c540278fce 0x12a013c0270057) (w 0x11c26c87c30292 0x1fac33180a7141e 0x1f7c01d805f0fb6 0x158c00687e7002e))) (q (q (w 0x343a01dc027003a 0x18941e78857003e 0x241c6cf85c90c3e 0xb6c0c38ab9156a) (w 0x5c288825b1c3a 0x3cc0138563001a 0x7401d83610fce 0x241c05189b8803f)) (q (w 0x171c64b8d75138a 0x3cc1ea8e9b00f2 0x252c04b403f86c2 0x1a4434780bd093a) (w 0xb745208025095a 0x5c28885010a4a 0x194c16087c306c2 0x39c43f180f30fba)))))))) (q (q (q (q (w 0xfc3f5865d014e 0x3400e80270076 0x3600f87db0fce 0x5e26689170225) (w 0x23a41ce811d1efd 0x764075891705fe 0xc541cb839c803b 0x25842758bef03be)) (q (w 0xb5200fc5550a76 0x358a012c6d901fa 0x7a013ccad07be 0x168c739401f8cbe) (w 0x82c037403b85de 0x16628081b0807f 0x12a034c2e306d1 0x22fc3f4404b89f6))) (q (q (w 0x49c03d406f829a 0x944198813f06b6 0x80455f8de7049a 0x53476c8d0b0392) (w 0x383417082e302fa 0x24c444b82bd0fd2 0xa5c2c6830b137e 0x1fac00687e50b12)) (q (w 0xb7c007407180be 0x7447480cf0c7e 0x8342d981d9118e 0x67c685807701d6) (w 0x152203cc00d0b12 0xcf43128a7311b6 0x1f7401287e31d02 0x342c36c84b90bea)))) (q (q (q (w 0x1ee0068589033e 0x1e603d80790fc1 0x29c13f82591639 0x1e43f4407b85d6) (w 0x1c43ed819f00f6 0x1f8a038c7df0fca 0x3ddc1418c3900de 0x1f9403882e9001a)) (q (w 0x1be3ef805f0fd6 0x441708ee71661 0x342c38b8de7003e 0x38340be83ad01e2) (w 0x16241858931000a 0x193c21a800d0fca 0x2f43ef805f0fd6 0x16cc00e400580de))) (q (q (w 0x67c0758d0b041a 0x1f942c480050fb6 0x1bc05e87df001a 0x761858a10800b) (w 0x67c68587270739 0x16cc0ef801d0fb6 0xbdc75c81270d46 0x13343f1833d115e)) (w 0x2343f080250db2 0x342c480050fba 0x1fac03787e50cbe 0x2c7df00be))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,9334511915741582032936),(3,127008962437172),(5,12281348129),(6,1966133),(9,2089172),(11,139104395993303),(14,4685860351023115575317),(15,8892371100950437994536),(16,37783064384042967404781609),(17,9408924972111030395086),(19,9408924972111030378710),(20,14228693133),(21,1015895),(22,68725651234869),(23,42540427889220429376047691204699529257),(24,604181237950323956727878967375),(27,16980287575),(28,7637731257221951586344),(29,572025878931218477),(30,21103766337809831973864869245690937385),(31,347128892908877662960707202114978829353000),(32,74357940935341591244529716),(33,74357719596926305678991495),(35,1107954235393515537),(37,69521536631052732615360553),(38,9335083922380335226932),(40,621515420888817453818830643241),(41,71335183677961896652873934),(43,1008928376751702199),(44,140203907621077),(47,2089175),(48,79723788034088),(49,79723788017704),(50,75325540171817),(51,414377898183827461),(52,3959857172),(53,139095066730549),(55,459414444548882452),(59,118211727859765),(62,572025878998401077),(64,563012082338586711),(68,17114554581),(70,968390474627194920),(73,633893310382394418246206496801),(74,8052839599857756890827115573854212),(76,123709890928846),(78,8892312542607792283784),(80,1753173),(83,12819292285),(88,20771459333908819869865572055300554793),(89,1148557008301646037),(91,9335083923479846879284),(92,1085494519158644788),(93,1761406),(96,72846267120461842346066065),(98,26391030841349),(99,9408839364679943987252),(100,14295408774),(101,959370085729984564),(102,73752592410659409078820916),(104,8117526754821082808372),(105,117107988668468),(109,572019281592967209),(111,56627600588807),(113,37782695377080807284113448),(118,968374534258720808),(120,3099323250600973582342),(121,712789),(122,2576175538527085525350891032846377),(123,1139543211977138389),(127,42374254142003659302199251840791838760),(128,9224371956933029675195),(129,1085487370991141009),(130,118206493655092),(131,14942313105852331556934),(133,119989097613977787367235607),(134,5132046385739697410853281790525572),(135,9335137987017414467729),(136,76473450389659853459169320),(137,9335137992517053268183),(138,8449590688689537269908),(139,7637744768020833673256),(140,4888632711090813229307391123071159),(144,68723436609568),(145,1085487366695616552),(146,824227458869207081),(148,77380587498691610012000289),(149,563003285842878496),(150,1031445275377049733),(152,309518863434048459936100737077),(153,1085485721589309585),(156,143617669058218433890434039812),(176,9445881488104787468310),(178,33854018585804027250221100),(179,633898146455067151786696171560),(180,90718635196456),(181,125905154768936),(182,8707903660213207859240),(183,95118829854772),(184,7674624745369370738728),(185,1031446924644491461),(186,80274080735272),(187,626470506440724837014913581108),(188,1026915284114505769),(189,1026911433608568873),(193,572013780679335944),(198,572019281996029993),(202,70126220505421030774784055),(204,100617059360808),(205,127005338427432),(206,100616522227752),(207,127005875298344),(208,127004801294376),(210,657605269384101928),(211,6752071343057685315625),(213,819750800901324841),(214,1035923583015108649),(215,12415574057),(217,77380587593332633129156772),(219,9298239993615932465245),(223,1031427681109983284),(224,101716034101288),(226,138552692973661),(227,562979093499682836),(228,8560118009300832780328),(229,8560081975006121230376),(230,8892371076208741384232),(231,72846340749789057327202344),(232,9372081013107238641757),(233,8523427203476268040232),(234,37783101205458675902636049),(235,220455974060076),(237,69823915691447922885541928),(238,1040453574143393927),(241,8449622218285445210325),(242,62127776178221),(253,2535603291679657148182740796276756),(254,138554371768461),(255,9335137994716412043304),(262,72846340961463739788476456),(266,15032655889),(268,572017632728244265),(270,77077913371533558714646569),(272,42041784859016661994178414677761073292),(273,4686036006255144190012),(275,633902378027490735708811419831),(278,56221397012697277078241320),(279,119989097609474187471429636),(280,25389656068923175922212870),(282,563012081197359145),(283,32988368994321),(284,9408979022454189629623),(287,562980193548214313),(289,6510329873),(290,97318524297256),(291,508962839495893009),(292,21103969164388700815129027499050516524),(296,132503030603816),(297,247617327813501966341865308230),(298,73752887684684618646208644),(299,311994743623349234970693132364),(306,1148550411634614312),(308,12282388532),(309,12550823988),(310,9408979022454189727959),(314,30240126902292),(315,1031427681042202664),(322,5132058767558347808823805551616052),(323,1040435979809603719),(325,846777896022474804),(327,9002857885867223187508),(328,9002839868169239298100),(329,9002857882567748780084),(330,101166680678452),(332,31133049872302542757879812),(336,604179725870725709815989305384),(339,1753300),(340,4612190474917672001577),(341,2576175541549400078886664677982240),(343,855785096552431766),(349,101717106917416),(350,12416630837),(351,12416630825),(352,1099004210743418897),(354,33539064520726),(355,1148544910317723688),(358,563000534983155748),(360,1135039063399112893),(361,74357719601440902302318798),(364,9335178530960543686844),(376,12819292332),(377,12685107252),(378,139100906020916),(379,16980091054),(381,1139511322648936488),(382,16980090932),(384,76170443977821176980406325),(401,76774980719650129333895310),(413,38388006958739093010702380),(421,1031443076219510932),(429,15033565217),(435,572025879065714767),(438,68726255411245),(439,77380661366798129219485894),(446,423386199232225349),(449,30225470027845586531950596),(451,807167736395668423811933470726),(458,224306412503116),(468,9372085532106606420020),(478,981903480318443653),(479,572025878931587117),(484,307042983466207710022134759492),(489,224854020571180),(498,9445881440274957656105),(507,311994743623349231121865490508),(508,563003284902903825),(513,508963388110790697),(522,1026939476591665204),(523,55531042119757),(530,14757823148216879308818),(537,9408924968812025708689),(549,990910679573102740),(557,69823915254531130474790952),(559,8117540287062052216884),(564,9002857887516893413428),(577,18611402973729130007254698126282760229),(582,1153045214430617745),(583,77077544414117043821928500),(585,623989487468036862131703652437),(586,70126147164364874680680500),(587,26391030841351),(604,139103322218702),(607,986405429000274068),(631,4649007398023202455628),(634,139104327958615),(657,4686035973815725793288),(661,68727664525357),(665,309519165960628739777614954540),(668,222105577119788),(670,118211794960436),(672,6510313489),(674,53330340814865),(678,1842016232623218706),(682,1085494519158989007),(685,1062977070777794724),(696,56629546836000),(697,69827377602630),(698,572025878663061551),(700,74357719601440902302326991),(707,128108608659496),(708,132506789404712),(709,132506789388328),(710,572025878998343733),(719,378322711207911430),(747,38387453439304047811526660),(756,5192923329040936266926642786893864),(759,959370087072161844),(760,584377824689692690899568074804),(762,123709488275639),(766,999899734134145169),(767,11953940565911384195142),(768,574473395282612384192801513524),(774,55531511914532),(796,1148548762098712766),(805,9298113876332685008950),(808,16980549684),(810,16443547700),(811,16443416628),(825,38388006967750691788636218),(837,70126146885093315647807548),(843,4888650045273899197649841059971124),(844,9408911450314413629510),(849,1153060608667254972),(851,463909248217456662),(855,37782363308647188701167620),(856,9003096602489420021869),(858,314474552710833739215743172652),(862,1148555359436914863),(866,9445881516150320717996),(883,216055242866692),(885,8191178623127905370262),(886,213858904293420),(890,77078282337941882249027756),(896,247617327813474943094565208134),(897,2271877492634384626566694634569744),(899,3350805),(900,3186967),(904,132503634845841),(913,2751758353),(918,3252517),(921,69827377463343),(922,56630687965263),(924,3252519),(926,56631627210784),(927,18112820773423618009964136053772451846),(928,216057927548972),(929,572025878662987793),(930,217707194990636),(932,222105241501740),(933,123709488275508),(934,72845455315073572302602373),(935,3624304673),(936,216060075294796),(937,8560320698773867495464),(938,4575067281746565644332),(942,38388006963242143821783062),(950,3285319),(953,222657145061452),(955,217709342736460),(956,224307217989731),(958,7969952775289411379241),(959,1736791),(960,14295408692),(961,572013783833829431),(963,3800421136335905292304),(964,30226466282644251840389124),(972,572019281995685929),(975,9076694405056833142919),(979,1112492474402766900),(984,53332018831392),(985,59380540940373),(988,454900949786730537),(989,18135842856281024290144260),(990,572019281995743270),(991,9408830365177337749556),(994,88859811120687052333850660),(1004,55531041890309),(1017,37782363340203725060161580),(1018,1108011409998159889),(1021,1098998720098902164),(1027,572019281593229374),(1067,56631157776466),(1069,69827377741886),(1073,56631157776406),(1074,1031444175731146949),(1075,1071984270166614182),(1076,572024230469492798),(1077,77380144857964065217847501),(1079,38388006886672702141603886),(1082,30527517006295259758608388),(1086,33854018585804027250196524),(1088,69827377725500),(1091,3542202753600629358668),(1093,1148550411634647175),(1094,17114325164),(1097,7859159749997756579892),(1098,69827377872990),(1099,30240126828564),(1100,562979093835259945),(1102,69827377872958),(1104,69827176415287),(1105,9261238420729274294334),(1106,274745968568901670),(1109,15053106167432971141196),(1112,3320765255823988736044),(1114,20771662165439751099645084773223088172),(1115,69827377619015),(1116,378322711073669126),(1117,1153060609606778932),(1119,1139543212379906212),(1123,14295687315),(1125,2576175538829316989266697464004652),(1126,1139511873076510772),(1127,117661972742198),(1128,1022420481855356980),(1134,454896551404675113),(1135,9445872431976057053225),(1137,132503634845736),(1138,609138438938087785239549386760),(1142,68723033874464),(1145,69822679760934),(1148,33854018585810625662386222),(1149,90712930852902),(1152,9664012297),(1155,56629546967087),(1156,139100905914420),(1159,32989040255012),(1162,572010484829143110),(1163,16980336855),(1164,9335097462319832735908),(1166,486444291267928132),(1167,74357940746170611323273268),(1174,14429610036),(1175,69827377856604),(1176,69822679785510),(1180,8855464076159572877366),(1185,609138438975003871658649239729),(1186,140204578291884),(1188,68727664943149),(1189,51133398310982),(1190,572025879736582199),(1191,55531511914578),(1192,6241755206),(1194,8892375604549931081892),(1195,38085258954455229361668140),(1197,68727664648261),(1199,9002857885867558862900),(1200,8892371100950303449128),(1201,38388006891177951573426236),(1202,8523251547150365376551),(1203,563017027187785773),(1210,12685000756),(1211,68725651431484),(1214,77380587498711402630520873),(1215,21104029974474172029588672571012210732),(1220,69826370789398),(1221,8322211924),(1225,77077913267912831046582324),(1227,1130506872912248884),(1235,4612140932571314167849),(1236,9076653869361651695667),(1238,563012083211083817),(1239,572025875844210729),(1241,1148553160883421371),(1242,563012082338611285),(1243,9076811516241478590614),(1246,65289926931155452227412009),(1250,495452589698629654),(1251,7674638264415596716168),(1253,1098981124422664244),(1260,1139528917520515124),(1262,38387490413869084560539692),(1265,572019281995808830),(1266,6936804489577739493428),(1271,563012082606833700),(1276,56631627538470),(1277,32946955209650384962371588),(1278,33854018585813373099032620),(1280,9335178527112722571438),(1281,56631157776435),(1282,68722496970784),(1283,56631157776422),(1285,56630687973398),(1286,9076843046387410083975),(1290,563005485335617581),(1291,62129655119889),(1292,60480052453414),(1296,65289927034751441219412030),(1297,76473819184913245789143092),(1298,633902378396466153429483135184),(1307,8449437548705657290792),(1310,1139534415213011092),(1315,69825901371471),(1318,68727060865041),(1320,69826370822199),(1324,68727060734029),(1326,454896551270432809),(1330,9002857885867223064628),(1332,224858516987950),(1334,62128917086216),(1336,69827377815599),(1337,382843355748802580),(1338,563000534983155732),(1341,68726725288027),(1342,91812442480676),(1344,69825498669118),(1347,10000318516),(1350,9335178527112722612397),(1351,140199410892852),(1352,9445881521099398504638),(1353,62126433837088),(1354,37480722248671019093557292),(1355,47832917008403),(1357,60480052510807),(1359,572010485097603104),(1367,4575211414528975290444),(1369,1139548160517644476),(1370,463924642386993193),(1372,1035888393273663529),(1373,38388006891177951707627582),(1375,69822679752751),(1382,7342362638823526662222),(1384,572025879736918076),(1385,62129789739056),(1388,68916889244808477129572404),(1405,463909248687333417),(1406,572025879736934487),(1411,68726255427661),(1412,8389361723),(1414,59380540940324),(1415,56631426277455),(1419,59380540940356),(1420,55531578957860),(1422,968378385771675814),(1424,9003096605238333579460),(1425,37480832969669508069965873),(1426,33853944789819433645621292),(1428,563009333156831302),(1429,8523595835),(1430,463926292661289037),(1431,56631627014151),(1436,572024229395554336),(1438,69827377455136),(1439,37782953708079925550268453),(1444,9076843046387410673871),(1447,67625804152854),(1448,53332153065504),(1449,990910129817288756),(1452,26391030702085),(1454,15053007084392475664460),(1455,572024229395554366),(1456,563017030140936269),(1459,77077913263409231419187252),(1460,1085494518219399313),(1462,463926291520200745),(1463,33853944789827131569438764),(1464,314474553042870632792453718086),(1465,56631157809239),(1468,222105241526313),(1473,4648863265240792809516),(1474,314474553411792001818159595581),(1478,38386863166017186210103340),(1480,9335151509363249086651),(1482,563017031214538785),(1483,7674638256168252850309),(1484,73752887684684622807072900),(1485,1139543212245655604),(1486,9445872508951535780027),(1488,572025879736737840),(1489,73752444949314401466892296),(1490,309519165370229344977742381060),(1493,1824027674583752780),(1498,563012082606932016),(1500,77078245480472634096861318),(1507,508963386433019940),(1513,68723168157732),(1517,7859236316688711581841),(1519,8892267488468502978700),(1521,959367887646474292),(1523,53331616104480),(1524,8412548518521824772136),(1527,14832804046),(1528,68726255534157),(1531,463924644199129120),(1533,56628540227631),(1534,2287643987311497232388),(1537,9076838533990616522902),(1540,68727664902197),(1541,243207025469734916),(1545,76473782561672966145056988),(1546,7584186385),(1553,76473561092628545931092036),(1554,7010591510958125006983),(1555,62128917299232),(1559,56630687957060),(1561,33551454981412405790564396),(1564,572025875709927444),(1567,12282159236),(1576,55531914567716),(1581,68725651120160),(1582,52232909922324),(1587,139102516609076),(1588,9445881516150320775343),(1590,572024230469533743),(1592,9445881521099398504670),(1593,73753035317191154599231637),(1594,9445881510652964102334),(1595,1148550411231813822),(1599,309519165997400627436425879556),(1601,53330475032593),(1602,69827377741879),(1603,9076798002144061571207),(1605,9335137996365948010660),(1608,572025878663061559),(1609,999917328870719671),(1611,572025879736934462),(1613,138554573168781),(1614,12483657775),(1615,69823015346224),(1616,1153061708514320556),(1619,69822679785494),(1620,7584202769),(1622,9408924972111030304974),(1623,62129789599785),(1624,68723033915428),(1625,8892253978219376681096),(1634,62128917037073),(1637,14942317609997687635972),(1638,12027736550504988786756),(1641,1416267481563153874216585487480240383430344748),(1644,37783101318059662709833774),(1646,9335178535360133562461),(1648,968375087236694163),(1654,1148550408010080308),(1655,255032272667680624427061526532),(1656,9002979499001959817349),(1657,8523251547150365376678),(1658,15101305038),(1659,4161118240),(1660,7674638256168252833927),(1675,68723168157716),(1679,563000534513369133),(1681,828762948495523990),(1682,572010482681323537),(1684,97927603583770077453484102),(1689,15089999627539622133777),(1691,572024230469492791),(1692,1153061705090981983),(1693,9408771827179080302737),(1698,1130524467044843668),(1701,76473450461726245939486926),(1703,563017029201076269),(1706,1153060609606721597),(1707,117107988676660),(1713,1148550411634647238),(1722,572025879736991852),(1725,4686035973815725793318),(1726,75566940623003356736667826),(1727,2576135918400793430707230954848276),(1728,37782363340203724858834988),(1729,38387969813018027491590166),(1730,110016861775403971802210345),(1733,60480052543575),(1734,60480052568151),(1738,8214690364031415881901383115702304),(1741,572013781216305193),(1754,117112150016204),(1761,68727664771117),(1762,10256777048639016419346),(1765,62129789452333),(1766,38386900045993434027507756),(1767,123709689569425),(1769,53332622811168),(1771,8117414157132810461236),(1774,270246217769164845),(1776,247606143699950350403966746630),(1778,56631627522084),(1779,16980353230),(1781,53332153065540),(1782,463926292795285545),(1787,572024230469533775),(1791,53332018831430),(1792,2576143351179480430227712962314284),(1793,234199826416320516),(1798,34088551882759),(1799,14647129172425581174790),(1802,178674532204588),(1803,1148550411634647206),(1807,463901001410486280),(1809,28715419661567709145317420),(1810,9445881521099197178046),(1815,8818584112558756855958),(1816,2072790),(1817,572008833883758630),(1818,53330877685777),(1821,67627347927127),(1823,56631426146372),(1825,572013783363805225),(1827,10773132750418941878293),(1829,69822142816288),(1831,31131795439656287464644612),(1833,572013782222954537),(1836,4612091385279905505326),(1837,463926292661051433),(1838,463922444504588329),(1840,68726725238869),(1849,69827377856572),(1850,572025879736934455),(1862,68723436593188),(1863,34088820334630),(1864,572024229798355023),(1868,68726255476821),(1869,69825901322327),(1880,62129655382057),(1881,62126568210473),(1883,68726724976693),(1892,68727060545581),(1895,4575224926977527496780),(1900,30829748429675369062522886),(1904,222109872152620),(1915,38387896242240906133602348),(1918,68725986926624),(1919,240189082819664412155060797484),(1920,30239724142609),(1923,56630687752199),(1935,319784162389303300),(1938,37936372719621),(1941,52232909922372),(1942,1040432681274671254),(1953,68725584339004),(1957,68727664844845),(1967,8389492795),(1969,563000536124137532),(1970,69827176546359),(1976,9408695262138332397718),(1977,279801652587444636142385905670),(1983,1130507972356915350),(1994,13429788191944442880044),(2024,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2744255 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225421c80a90849 0x219c13e85c5167e 0x67c5928b1d04b2 0xc1c3ed83ab03ae) (w 0x302439988810606 0x199c175807d0b1a 0x16242fc80050fd2 0x1fac037800d0fca)) (q (w 0x327a002c7df00be 0x832012c2e91bba 0x943ed858901d6 0x1f94006800503c2) (w 0x163ef805f0fd6 0x1be3338dcd19a5 0x1f8c07380e103a5 0x1bc0f0803b041a))) (q (q (w 0xc1c1d580f30fba 0x220473987330fb6 0x16242fc858d00fa 0x1fa4175800d0fca) (w 0x1fa2038c00500d6 0x10d4002806b01c6 0x1e603887eb0026 0x16240cf80a7007d)) (q (w 0x3fa01fc5df0cb2 0x9943f1888d004e 0x2f4c03c815b03c2 0x1fac32c803f0fb6) (w 0x115403587e900e2 0x1600687e5000a 0x1a9430786110391 0x53431586651aaa)))) (q (q (q (w 0x25444b82e10a6e 0xc05180af0f76 0x1d14385872d1b8a 0x96c5fd800d0e82) (w 0x383414b82bd194e 0x193c498817d0616 0x17c3f5800509a6 0x8c403440038fbe)) (q (w 0x3834653800305c6 0x1f7c02f87eb0616 0x744fd4003886a 0x1ecc3ec833d1c7e) (w 0x1f840ff87e30a6e 0x383400187dd011a 0x17c3f5800d0616 0x15a001c0050fbe))) (q (q (w 0x136426e84e3159a 0x4443e182430a82 0x17c3f5800d0fc2 0x3407b84350fd2) (w 0x13a459540278fd2 0xd943cd8e0f0e8a 0x80405483850a9a 0x2cb420b83ab14e6)) (q (w 0x120c17082f70722 0x31442c98e3f0d46 0x1f8c29b87b3067a 0x1f8436c81ff099a) (w 0x1f6c01387dd011a 0x342fc87e90006 0x143ef805f0fd6 0x383400e859e8007))))) (q (q (q (q (w 0xc2c6538d17121e 0x145459e401d85d6 0x3a442508b8d1162 0x17d43f040278cce) (w 0x31445878482807f 0x3bdc7008537067a 0x9c01f87dd1e86 0x30241d5801d0fb6)) (q (w 0x29c433382eb1102 0x1400685f90006 0xe3ef805f0fd6 0x8da034c5371429) (w 0x3dc08887c306b6 0x943ed82e9001a 0x1f7c02f87eb0006 0x1f8c0ad8de480d7))) (q (q (w 0x1f7404687e103fe 0xc3ef800d00d6 0x2194014406b800a 0x1bac2ad850b0a0a) (w 0xacc0cc81c10602 0x162c075813f163a 0x2f43f182590666 0x29c24e859303ce)) (q (w 0x39cc61c803b12ce 0x1ac3f486671102 0xba401287db0cc6 0x17c3f5800303c2) (w 0x215a001c00d0fbe 0x18843578d8b07a2 0x347c4b381590c3e 0x3c1c13a890f01ae)))) (q (q (q (w 0x3c2012c2ef04b6 0x646778299152e 0x96c7838d1717a6 0x258a00cc2eb01e6) (w 0x3a6c4408a71004e 0x3cc1b083670ae6 0x2544129402985d6 0xd844318a0b12ee)) (q (w 0x94c501403b81e6 0xd8453a827f00d7 0x1ac166407181e6 0x3cc1b0859f1bc2) (w 0x1ae01d80710146 0x1ac34c80351745 0xd2c3fd839d0bca 0x194c1b08071017a))) (q (q (w 0x3d8c1c2403b8076 0x1f8a035c3f30952 0x1f6c05387dd0076 0x3401487eb0032) (w 0x1ac22a851108f6 0xd84079898b05d6 0x9fa01dc0050006 0x108c5978cb11172)) (q (w 0x95c42b88630c52 0xbac1b0806b0076 0xc079898b0052 0xee00685f9000a) (w 0x2a6c1ce85c510d5 0x59c36284d909e6 0x1b22038c6d70b16 0x27e42e2817d1efe)))))) (q (q (q (q (q (w 0x35403887e31b1a 0x1f8436b8c7702c2 0xa43f5865d0076 0x3400c87db014e) (w 0x1400180f31316 0x199c6a789148033 0x14644bb88568053 0x48c02a838b0a2e)) (q (w 0xd6c01487eb0112 0x1f741b0800d0a22 0x262c00c88ed05d6 0xee001800501e6) (w 0x3cc1b38e9b12c5 0x2d3c4b3405585d6 0x961b0825b004a 0x1c442b836d0fc5))) (q (q (w 0x29c3628c7709b2 0x1fac36b80250fb6 0x78401d87e100aa 0xc079898b0032) (w 0x1f8a001c00d000a 0x243c46e814d117e 0x2a32002c003001a 0x14c0fa84bd0cee)) (q (w 0x16cc29d8585117e 0xad40be88748033 0x96412e825f0036 0x55452e87b90506) (w 0x3ac79680190fc6 0x143e187db16d2 0x6bc32f800d0a8a 0x352a002c00300ee)))) (q (q (q (w 0x2f7c0ef40198aaa 0xb6403986790442 0xe740bd85b1081e 0x1f0c5b48cf1028a) (w 0x643f181550e46 0x1417084d3122e 0x3428880770c9e 0x12e401740058006)) (q (w 0x22fc2d5864d1642 0x1b642aa853b0b0a 0x13144be8a3c8037 0x6c3f188df0fba) (w 0x6e001800d0db2 0x1fa400d80050fc1 0x3ac4d480b0800b 0xc0c18387db0756))) (q (q (w 0x26bc60488810e66 0x17e40d782eb0446 0x199c32f8003001a 0x17c3f587e5000a) (w 0x3c18d8c24800b 0x231c269812d1402 0x164c08786a48037 0x5543918b0d0f86)) (q (w 0x134c028801b0fc6 0x3403b864f01d6 0x146cd87db0ac6 0x6e001805f0fd6) (w 0x133460986770225 0x396c3f185ab0c9a 0x6c3f080f70fba 0x6bc0018005001a))))) (q (q (q (q (w 0x6e3ef80030fd2 0x922012c0f50059 0xfc3ee8e5b1e86 0x22043ed83ab004e) (w 0xbac538801d1812 0x14001800d0bf2 0x17c3f5801b0cce 0x29c58e40058fbe)) (q (w 0x35ec3ed825902fa 0x1400d823f1132 0xc3ef805f0fd6 0xc1c1d5806e800b) (w 0x88c73988810e66 0x1c44032809c8037 0x2d2404289b30e9a 0x222c29d85850a1e))) (q (q (w 0x1df40a287e3195a 0x151423d80890f86 0xbac3ee84550a22 0x1400180f31316) (w 0x1f9400685df0cb2 0x31d4113821c803b 0x1b5c6568585080a 0x29c6a28a90804f)) (q (w 0x1f6c19a849d017a 0x23743dc89a70506 0x1b5c01387e302aa 0x1154006801d0fc2) (w 0x262c17587e50fba 0x76002800301e6 0x1f6c6bd825912c9 0x26bc00d89670606)))) (q (q (q (w 0x743f586670446 0x17e43f282eb035e 0x14079898b001a 0x943a4401d8006) (w 0x22c2012c0f30aea 0x1c0c098805d0306 0x3a3435a402f8ae6 0x1dcc012802f02aa)) (q (w 0x3cc74d83670ae6 0x2ca45ae402586c2 0xd840798b250bfe 0x281a017c3d30ece) (w 0x41a01dca191a72 0x36145b787ab0e6a 0xb475b89511296 0x1c0a016c36101e6))) (q (q (w 0x1a4291802900ba 0x3a6c1b38573004a 0xcb2012c36101e6 0x38ea014c22b120e) (w 0x25443db86910bb6 0xb401783d3071e 0x393a012c02506c2 0x2db44fc8a5d0682)) (q (w 0x302c5054025804a 0x37c314825f16b2 0x71c11f88990466 0xbac0148025029e) (w 0x3cc4c5801d06c2 0x342fc8003000a 0x20cc02f88528007 0x361788b1c800b))))))) (q (q (q (q (q (q (w 0x24ba00ec245138d 0x216c54086731196 0x4c4154025913a 0xb625488aa8053) (w 0x101427e8a2518e1 0x3fa011c6d70046 0x32b44b083df111a 0x8e2017c6591ac6)) (q (w 0x13843c1403f8c9e 0x12fc5ed839c80a3 0x363474d89dc80a7 0x17618589bc80ab) (w 0x1c2c11980c50dcd 0x98405680dd007a 0x174c47982a506ca 0x8642e881871ca6))) (q (q (w 0x1aa41d4403d8616 0x2aca034c0030a22 0x19d4038c00305fa 0x3ac42c98069106e) (w 0x1a601b883307f6 0x452020c0030081 0x3ac00381330182 0x18fc03840778006)) (q (w 0x5ac2d5858b1916 0x35451040718006 0x1e62e3830b1312 0xdc3ef805f0751) (w 0x197c3f2407b8006 0x355c0f18079190e 0x1ec51e84c508ee 0x1f7c02f87eb084e)))) (q (q (q (w 0x1f600187e7006e 0x28da038c7e900e2 0x21e15d80ed1aae 0xdc3ef80710fb6) (w 0x21a038c0030fd2 0xa1445f40878006 0xc2d5865f0032 0x324c3cf81048033)) (q (w 0x198c213835102e6 0x2764001826905e2 0x22e0018269016e 0x17e400c803d0fc9) (w 0x1f402f87eb006e 0x1f6c3c0808a8033 0x1c43f480030032 0xc3c080768033))) (q (q (w 0xdc00c87de80e3 0x197c60140198fd2 0x1b642c581b280ef 0x2e7203ec00302d6) (w 0x14a045c00305ea 0x164c2048e7305c2 0x1f0c30a861b028a 0x1e044e5874311c6)) (q (w 0x1f9444e85c50ba2 0x195400f858b0006 0x7e001816b0032 0x1f9426c892d03b5) (w 0x643f38c9710b6 0xc2c00f80030616 0x6434185110dba 0xc3ef853d0d52))))) (q (q (q (q (w 0x7c6488018803f 0x1e044e581de811b 0x164c7af887d0402 0x139c3f2816d12c2) (w 0x2274295885b0676 0x5ac33386550bf2 0x23e001830b0032 0x76424e814701a1)) (q (w 0xee42e08c9b125e 0x161c0b687530b26 0x1f9c64b87e50a76 0x2343f0830b011e) (w 0x7c0b580190d06 0x534449401f8006 0x5fc47981b904b2 0xb84172816510fa))) (q (q (w 0x227472182230a56 0x236001830b0cce 0x2da40ee8cf1001d 0x320c3f287c3125a) (w 0x17e43ef8427007a 0xc185885b09b2 0x6432a853d011f 0x1f82048c0030fbe)) (q (w 0x2e543a4874b1756 0x14ac759833105ca 0x8f442d889d0b9e 0x199c3ef80910fce) (w 0x246001830b0032 0x216c27387810119 0x24418580190bf2 0x2e5443740958006)))) (q (q (q (w 0x22742e78eb30662 0x2543f3823d10b6 0x64333830b0122 0xb442ae401f803e) (w 0x1a0c32a858702da 0x246001816b0032 0x5463f83831d1d 0x61c5e384031c3e)) (q (w 0x389200ac003047a 0x25d46a285ed0642 0x224029886517de 0x29a403540958006) (w 0x176c3d787b70ea2 0x137c26d8afb0612 0x61c72e83611432 0x1a34534802c80d7))) (q (q (w 0x80430b85930d1e 0x2ee40d586650dea 0x19642ef83c307ae 0x358c70b888b043a) (w 0xc2c280b9195a 0x16c29c822e812f 0x37ac53687770ee6 0x27e1b086a6813b)) (q (w 0x15041218efd04a5 0x2e5c0d240a5842a 0x51404280c70812 0xd8405287c30246) (w 0x14fc01788e30fca 0x1f8400c8683086a 0x272c044805f0fbe 0x143c0b587810caa)))))) (q (q (q (q (q (w 0x2943c3402f8006 0x5c2042c7e106c2 0x2d242e083e3028a 0x19642f5836f0f86) (w 0x91c29d858702da 0x1b841fd80850fca 0xe74287802f0fce 0x14fc3c080890696)) (q (w 0x640b58683086a 0x17c3ef87e108f6 0xbe001801f0fd6 0x36d44a2810103bd) (w 0x14046348099073a 0x1f940b3888d1942 0x162c36b89550046 0xc02f87df02d6))) (q (q (w 0x34a41728e14810b 0x75419685cb0b3a 0xffc1208ca9182a 0x1efc0ba801c8133) (w 0x14043c084c7018e 0x1e1c1f580030292 0x10d41b080990f86 0x1f9c3f5805f0fbe)) (q (w 0x68403081ca803b 0x30540f984950f86 0x164c1dc85c10196 0x161c0b680910ea6) (w 0x1f9c00e87e50a76 0x1fac0b58683010a 0x7c01780030032 0x1ac04b87e4805f)))) (q (q (q (w 0x17c3ef82970bf2 0x187c4ad40858fd6 0x39746178ab50e02 0x1e22048c3fb06c2) (w 0x27404a805b0786 0x166c3c0814511ca 0x32bc75886e10b8a 0x8d40408683047a)) (q (w 0x195416087c307f6 0x2443f286590a76 0xbc3f080850fce 0x10d400c805f0fbe) (w 0xc00f87eb0a7e 0x1b5c1f287e48103 0x1d12013c7df004e 0x8f418289490216))) (q (q (w 0x2ad457d85cb0c3e 0x158c1b0809f1572 0x123a042c05f0fbe 0x4ec4cb80ef009e) (w 0x1efc19080830d7a 0x14043c084c7018e 0xafc027c0030292 0x17c04287e5052e)) (q (w 0x2143f2853b0fd6 0x9c3f382c10f86 0x1fac02f802f0102 0xc00f80190caa) (w 0x9e1d28b6e803f 0x355a017c0870fb5 0x28dc05382af033a 0xc00c87db0576))))) (q (q (q (q (w 0xf4439f868e8103 0x27145a7862512ee 0x218c1b08a0b0066 0x3543f282e11aae) (w 0x1c15d8277146e 0x1f7c00c87db0102 0x1f0a017c003005e 0x291c3f3874300e2)) (q (w 0x1f943f587e1031a 0x1f7c017805f0032 0x1d2c00187db000e 0xce00f80030fbe) (w 0x1f6a038ccd91d61 0x2a4c2d24081803e 0x22c43d58a691ebe 0x15c40958773072a))) (q (q (w 0x1d3c1e18efd140a 0x1e041a587fb073a 0xd8400c86550a7e 0xc003802f0fca) (w 0x20422a87e108f6 0x22c2041c033003e 0xd9c74d8573167a 0x69a042c3610ae2)) (q (w 0x2a4c11e82e51706 0x5f401d86d70fce 0x15c404287eb1ee2 0x29c134800b140a) (w 0x1c3f2800306c2 0x10cc3f5403b8006 0x3dcc04289010fce 0x2c19a8a050712)))) (q (q (q (w 0xd843c084c708a2 0x108c2b781890006 0xf4420c86250842 0x218c50589c509b2) (w 0x1f941b0803b01aa 0x195404080070106 0xcc00f802f0032 0x1d2c40840198006)) (q (w 0x39c7b8401f8006 0xbe00182690346 0xc32a8cdd0be1 0x16ac645863f05fa) (w 0x180449740338006 0x1fa40e2803b8d16 0x1f7400987eb0066 0xc2c5816b0032))) (q (q (w 0x197c71785788067 0x1f946f3853b0b0e 0x11f445180790d42 0x1f9c32a82fd0542) (w 0x4c3f5830b0dbe 0xc0a287db0032 0x116c64b87e480f3 0x1f0c03c87e9038a)) (q (w 0x4c3f5830b198a 0x1e63ed87dd0fce 0x6da01dc0030075 0x1a0c440864b129a) (w 0x1f7c01980788103 0xce00185110032 0x77a03ccf1f17f9 0x5dc2f189091722)))))))) (q (q (q (q (q (q (q (w 0x129c358892e8107 0x6432a87e90926 0x20a043c0030a22 0x2e40438de70b56) (w 0x11f402e87e50aaa 0x1fac69287c3028a 0x1f6c3ee87df0026 0xcc28880190caa)) (q (w 0x2c24339405d8006 0x20e253892f113a 0x19c5b8807903f5 0x9441381b70042) (w 0x2045af852b05ca 0x14fc1858667190a 0x8600180190fd2 0x5fc5d284971c05))) (q (q (w 0x5462e89571866 0xf44758823509de 0xfec4da8a5900ce 0x74411e8ad31612) (w 0x1fa4010882b10a6 0xc00c80130a7e 0x19c78f8d7e802b 0x1d5424e8dff058a)) (q (w 0x3ac40f28129152a 0x8f434183fb01b6 0x3acc40383310006 0x2a043ee87e7047a) (w 0x4c36f853f0616 0x17400a80190a22 0x6400987eb0066 0x324401540158fb6)))) (q (q (q (w 0x6400987db0fd6 0x13740134015802a 0x8659c851d0a42 0x9e00181451325) (w 0xce00182f308d1 0x17a202ec0190fb9 0x1b6403e84b9080a 0x19e00180150fc2)) (q (w 0xa4203cc00302dd 0xc14a407d8006 0x21e001828e8103 0xa2a048c0030525) (w 0xc3c040958006 0x26600180d2812f 0x57a04ec0030185 0xc328409f8006))) (q (q (w 0x2a60018656814b 0x9a2055c0030ca9 0xc13540ad8006 0x2c600182fc815f) (w 0x257a05ac0031175 0xc48f40b78006 0x3060018974817f 0x2d4a061c0031259)) (q (w 0xc56c40c58006 0x32e0018414818f 0x2f8a067c0030ea9 0xc5f440d18006) (w 0x35e0018a6481a7 0x2e6a06cc00319d9 0xc70140db8006 0x37e0018a2281bb))))) (q (q (q (q (w 0x2a3a070c003150d 0xc3d340e38006 0x3c600188cc81df 0x17ba07ac0030e95) (w 0xc00340f78006 0x3f60018696800f 0x2e207fc00313b1 0xc63340b98006)) (q (w 0x41600189e48203 0x2d9a083c00308bd 0xc6eb410b8006 0x44600187be821f) (w 0x5aa089c0030ea5 0xc2eb41158006 0x47600188d08237 0x2a093c00302d1))) (q (q (w 0xc15d400b8006 0x4ae0018a368253 0xbea096c0030541 0xc0e7412f8006) (w 0x4ce0018e468263 0x3b209ec0031125 0xc0df40ed8006 0x136001804c8287)) (q (w 0x1f9a001c0030199 0xf2033c7e900ce 0x19e033805d01e6 0x1f84153826d0fd5) (w 0x1fa400a80190156 0x3cc033800500ce 0x2dbc7af400580ba 0xec25584a31b02)))) (q (q (q (w 0x22742e985d10a56 0x4c3f586670a7e 0x1fac08a830b0032 0x1400c858b0026) (w 0x98445a403b80ba 0x29c445b852b0c52 0x61c729830b11e6 0x14fc00987eb0cce)) (q (w 0xec02e80050032 0x10464e40058fce 0x5600a87e08077 0x2e407e85e303bd) (w 0x1f7c04587e50032 0x1fa407985ab0db2 0xb9417689fc8083 0x19e111885b113a))) (q (q (w 0xe74255803b1161 0xf444978e611ebe 0x14ac64285930b5a 0xc2c44e85c501fa) (w 0x2e429d80190156 0x1f7c32f85550cce 0x161401180f30fd6 0x1402e80410fca)) (q (w 0x1ada002c7e7002a 0x1f6a011c66d0902 0x3e5421e4005800a 0xfd419b87a50c06) (w 0xd740c588b10dda 0x278c3de86210cda 0x29441858dcb10d2 0x174002853f0b8e)))))) (q (q (q (q (q (w 0x964048403b8fca 0x5f40cd88f305ee 0x4408d85c50af6 0x31cc48c833506a6) (w 0x14ec32f85870226 0x45400c80ab0076 0x1f92008c05d0fd2 0xee00280111cea)) (q (w 0x37dc0f085cf0fe5 0x17046ba892f1ce6 0x15643ee85930772 0xec29d85870226) (w 0x2ac00886830cce 0x45400285f90032 0xee05781de8023 0x4400287990fc9))) (q (q (w 0x26c08480868083 0x3a432481350646 0x50c6e781dd00fe 0xb8427d80ab122e) (w 0xcc43e1813f1d66 0x10432f82bf0fea 0x8f418580150d52 0x1063f48011000a)) (q (w 0x402d8f25070d 0x121431582630272 0x1dc43bc8eb10ce6 0xcc41728a690126) (w 0x173c26c8eb31d92 0x227436d885b1742 0x115435485f90a7e 0x8f41858683002a)))) (q (q (q (w 0x10433380111a6e 0x643bf4005800a 0x1600287df0023 0x6400ac0130fd5) (w 0x163ed80050083 0x4a409580ed01c1 0x16e02e80a1000a 0x17f2010c021125d)) (q (w 0x2e343e1804d09b2 0xcc467b8c830452 0x16c002800b1c96 0x5f44528332809b) (w 0xc1c7708b1d16f2 0x1ec43b9804d0606 0x3ac3f08a9f148e 0x16c002800b015a))) (q (q (w 0x1c3f287e900ba 0xc1c067404d800a 0x1360268040810f 0x1343f380db0fd1) (w 0x6e40f48086809b 0xcc41818b1d02fa 0x2c05683331c96 0x13402d823d000a)) (q (w 0x129c01040418082 0x281429f87e10cce 0x16c002800b00ba 0x336454f87e08043) (w 0x8411e8ba10a66 0x1747258b3d140a 0x8602d80050016 0x1c05381470095))))) (q (q (q (q (w 0x54010805b000a 0x443ef80410032 0x4d407d8122800b 0x514074807f00c2) (w 0x3c08b8cf0800f 0x1f0c1288145000e 0x32145af84d90e86 0xc2c05487e70186)) (q (w 0x4615f87e90cce 0x2c5c1ce80770fc9 0x2abc59180d5073e 0x1f0c55f85411b06) (w 0x5145f38cf70662 0x3fc0638335027e 0x2a0426980b1122e 0x109c00886830fc6))) (q (q (w 0x8b2008c0050616 0x204031806d0066 0x514003800f024e 0x136427187430f86) (w 0x1fa4061885b011e 0xc2c00887e70202 0x1f7c3ee87db0152 0x3bf46ca8748800f)) (q (w 0x2c426980c68023 0x1c3f04019800a 0x3b406480be800f 0x8605486630252) (w 0xcd40a28e350f85 0x109c26980c50032 0x3d2c59e80108033 0x392c00c87e90cce)))) (q (q (q (w 0x3ac00587e30042 0x663ee8011800a 0x2a404c812700f9 0x1f7c00c80068043) (w 0x3d7c01240078fc2 0x1fa200cc5951d92 0x1f8c185801900f6 0x1c00285f90fb6)) (q (w 0x1f82003c7e10fba 0x1f7c3ee80070022 0x33c47c8a50800f 0x145461186b68023) (w 0x4200cc0a5093a 0x1ec45f38abf0792 0x2a04198832f19ee 0x272008c33d0616))) (q (q (w 0x1d7438383470146 0x25fc4ee8395087a 0x22745838b5f1afe 0x199c6e1868d1612) (w 0x2a0421a87e9038a 0x9600287e30616 0x441ad81750245 0x30c0128683122e)) (q (w 0x1400387e70fc6 0xd406e40118fb6 0x5fc5ac82a5037a 0xaa40338b5f1afe) (w 0x199c2538dc30d1a 0x327a012c03d0616 0x38cc1c682e1036a 0xc2c28a85190032))))))) (q (q (q (q (q (q (w 0x1cc087810c8033 0x5145b4839d1bce 0x1f0c3f280b1122e 0xf401287e90fce) (w 0x4400384351a4a 0x1ca2008c7db000a 0x7ac0998dc50e12 0x24743068629083e)) (q (w 0x9619e843d0886 0xce74c8b071575 0x1e5420b876d1999 0x3d941e884e91d9e) (w 0x12740118c231142 0x8e052833d0616 0x2d2008c0110fc1 0x11f44518025093a))) (q (q (w 0x1f8c1858435025a 0x9600280b1014a 0xcc419e80190209 0x2c4012823d057e) (w 0x2a043f180830fd2 0x442fc86df0616 0x1f6c00280070d52 0x29c15940118fc2)) (q (w 0x2b407887e901d6 0x6607681290cc6 0x308c1e488f90d65 0x2c419e8c2717ce) (w 0x129c0e287e3014a 0x10d428e8dd3093a 0x96002800b153e 0x10641c28513129d)))) (q (q (q (w 0x15c237833d06b2 0x9426c87e308fa 0x392c0758663086a 0x1c00c80050016) (w 0x29f400640078022 0x2b40f0823302a2 0x1f7c00387e08023 0x2640938094800f)) (q (w 0x33e2012c0f7001e 0x241aa8fd10776 0x165c48e4009800a 0x14400340358686) (w 0xc2c2c48194807b 0xf401b8007104a 0x13d400380f30fd2 0x34201ec0070fd2))) (q (q (w 0x16240e681310076 0x1c648803c8077 0x1060158006807b 0xc1c1df8b6100a9) (w 0x199c270853710b6 0x13600287e30097 0x2b409480a70561 0x1f943ed819f0cc2)) (q (w 0xf40038041009a 0x4a40cc8d22807b 0x2b40108c3f01a2 0xaaa026c1290043) (w 0x199c5b08575140a 0x3d2c037405189c2 0xc9c40a8e730096 0x2cac5b080510016))))) (q (q (q (q (w 0x1384648857510b6 0xf40028667000e 0x29ec5c2403d8082 0x199c2708df715a2) (w 0x143f1404b8b2a 0xf4003804b00a3 0x17d4003c7e10082 0x234273885a807b)) (q (w 0x34c01040418616 0x1f7a025c005102a 0x1f9a02ac00701ea 0x1c3ef87e9002e) (w 0x14441858032802f 0x5c02887dd000e 0x643ed403380aa 0x33d202ac7df0066))) (q (q (w 0x47c31886330232 0x3c03c80750122 0x77c06081ad01c2 0xacc07c821f0092) (w 0x30c09b8b1d0276 0x29c07584fb028e 0xcc3ed80ad0cc6 0x5c3ef87e700aa)) (q (w 0x3d43ee4017800e 0x1c2d0892f0956 0x37c0cf8d7c8067 0x3c21780e519c2) (w 0x4a4076812f01ae 0x1405280ad0cc6 0x340cc82f68093 0x36056812f0092)))) (q (q (q (w 0xb4c4a184050c2d 0x18ec32281fd0b12 0xcec063811f0fca 0x25c0a3896305c2) (w 0x1f6c22a8511098e 0x1c07987dd0252 0x142e2802b0d06 0x216c27384e50a56)) (q (w 0x4a43ed830b113a 0x12600b802b0cce 0x94077811d1419 0x1f9417085890076) (w 0x3d94272833b12c6 0x131c3ed8031190a 0x199c28880970042 0x1c07987dd0152))) (q (q (w 0xac3338f4b0056 0x8600b80510092 0x5a012c02b002d 0xc00740318082) (w 0x1f9400d828705c2 0x51c26388c7010a 0x2a43338f4b000e 0x144053800b015a)) (q (w 0xc43ed401b802e 0x84012801b012e 0x5e00b80f30fba 0x5e200dc649018d) (w 0x47c001813d03ee 0xe00280970152 0x14060801b01a1 0x31c32480028037)))))) (q (q (q (q (q (w 0x5e00b87e68007 0x3cac44380230069 0x3d9445088690b9a 0x13343ee833d1846) (w 0x38c43f180f50162 0x5c00385110616 0x1f6c00287e9014a 0xbb46c0880e8043)) (q (w 0x7c2e785cd05ca 0x24e44978d751ce6 0x8400b85f9000e 0xbb4711401f800a) (w 0x216c2e785cd05ca 0x24bc6ba8e730066 0xc2c3ef87e30b2a 0x1400b8021003e))) (q (q (w 0x2f424b8cca803f 0x55c4db80910fba 0x5f477081b9029a 0x3ac58e84fb0022) (w 0x2a4c19882e10606 0x1f8c331800d047a 0x5c00380a50fbe 0x1400f800b015a)) (q (w 0x173c2e68e58801b 0x35d473987dd0946 0x1654019803d125e 0x343f487df0fc6) (w 0x360028017003e 0x463768729013d 0x23ca00fc02b0019 0x4431380011db2)))) (q (q (q (w 0x37344ad8b190a92 0x216c17282ed0b9e 0x16544978e73113a 0x5c73a8667001a) (w 0x6028830b003e 0xcc4172809300e1 0x173c26c84e51d66 0x8f444e885b1742)) (q (w 0x34003830b0002 0x1a0c00b85f90db6 0x14a000c6a9003e 0x51c52687c7091a) (w 0x39cc24e82e1012e 0x205449c88cf125e 0x3422a80070002 0x1a0c00b85f90db6))) (q (q (w 0x600286a9003e 0x34079804b1045 0x1e0028001052e 0x4605b80a90fb9) (w 0x216c192837d0c11 0x152c58c862510de 0x16543338c6d13de 0x8600b800d003e)) (q (w 0xb84010814d0021 0x1c2ca892f1ce6 0x3407980170252 0x4f2003c001003e) (w 0x1f140a687dd012e 0x392c57e87450e72 0x49419982e105ca 0x2b40058007047a))))) (q (q (q (q (w 0x3cc00b8001052e 0x1f7a000c01f001a 0xdc003c0010176 0x3600080150fd2) (w 0x12840168d331161 0x147462d8efe8023 0x1cf45fb83f90022 0x5e0a085370242)) (q (w 0xfec1fb825716e5 0x2fc400b878707da 0x7200bc0010a6e 0x5c3f087eb00b2) (w 0x1c0798029001a 0x5e3ed800100a2 0x1974158819901a1 0x2b409480a70fd6))) (q (q (w 0x13400b401d8002 0x3cc00c8836803f 0x5c00f80290026 0x43f540178002) (w 0x7e02f87de8033 0x2d440908f010021 0x1f0c1ad854107f2 0xe45f740118a22)) (q (w 0x5d40a2811101c6 0x11ec0658011058e 0xdc3f4805f0a22 0x4c04b80170fca) (w 0xb1c0884021800a 0x9943f38a4d0f86 0x25c01087e1098e 0x1fa400b87e50fc6)))) (q (q (q (w 0x640098007006e 0x4a010c7db000a 0x4e000884f003a 0x4c0cf80a719e5) (w 0x5c09480ad001a 0x24007400d8042 0x1406581070896 0x3e00080288013)) (q (w 0x2e0c048820911f5 0x320c2a282c305c2 0x4e000800d0476 0xef4088802f04a9) (w 0x2a43fd831f17de 0x40a00bc005012e 0x51406c80271966 0x114021401d8112))) (q (q (w 0x1405482551732 0x1f8400887e88043 0x42c0104011806e 0x2432c85df17de) (w 0x7415f847b0fca 0x25c008814501b2 0x1fa4035800d00be 0x643f0801f006e)) (q (w 0x263ed8001001a 0xe00680050005 0x42c69d80e700c9 0x1f0c0a2801d002e) (w 0x11ec0538a050026 0x2a401f80970fd2 0x17c00580ad052e 0x64004800d0fc2))))))))) (q (q (q (w 0x163f380010052 0x1400c8059001d 0x261908638800b 0x1a2002c0050fcd) (w 0x17e43f4800d00be 0x3e00287e10032 0xfec11e8bb500a1 0x3c3f0800d000a)) (q (w 0x62007c0010052 0x463f48e310166 0x6a001c4c70005 0x524263804f0012) (w 0xafc3e187e50a02 0x165422a8a171bda 0x444d685c5047a 0x6402887db001a))) (q (q (w 0xa40078005000e 0xac3ef40078002 0xa004c7e90166 0x11c17087c30296) (w 0x1974005823d0666 0x1400c8009001a 0x40038029001e 0x8015086a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2031,Z2875⟩,⟨Z333,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R Z3155 u117 117)⟩,⟨(R u78 Z654 78),(R Z1548 u96 96),(R u79 Z2418 79),Z3415⟩,⟨Z942,(R u36 Z1825 36),Z2645,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3207⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3471⟩,⟨Z972,(R u37 Z1906 37),Z2770,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1202 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z479,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u78 Z2365 78),Z3251⟩,⟨(R u32 Z797 32),(R u36 Z1728 36),Z2547,Z3517⟩,⟨Z1017,Z1957,(R Z2803 u117 117),Z3872⟩⟩,⟨⟨Z173,(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u79 Z550 79),Z1500,Z2388,(R (R Z3316 u96 96) u124 124)⟩,⟨(R Z906 u17 17),(R u36 Z1773 36),Z2593,Z3632⟩,⟨Z1076,(R u101 Z1996 101),Z2838,(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2047,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z344 79),Z1328,(R u37 Z2291 37),Z3168⟩,⟨(R u78 Z702 78),(R u32 Z1558 32),Z2425,Z3422⟩,⟨Z946,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2680,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),Z1373,Z2343,Z3211⟩,⟨(R u79 Z762 79),(R u32 Z1614 32),Z2480,Z3488⟩,⟨Z982,(R u37 Z1911 37),(R Z2778 u53 53),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2164,(R u121 Z2944 121)⟩,⟨(R u78 Z492 78),(R u21 Z1458 21),Z2369,Z3259⟩,⟨(R u79 Z812 79),(R Z1737 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3524⟩,⟨Z1037,(R u37 Z1961 37),Z2812,Z3908⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u121 Z1265 121),Z2214,(R u57 Z3111 57)⟩,⟨(R u79 Z556 79),(R u32 Z1511 32),(R Z2404 u15 15),Z3321⟩,⟨Z923,Z1783,Z2613,Z3644⟩,⟨(R u21 Z1081 21),Z2009,Z2842,(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u21 Z1144 21),Z2057,Z2900⟩,⟨(R Z378 u136 136),Z1338,(R u101 Z2310 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z707 78),Z1571,Z2435,Z3428⟩,⟨(R Z957 u17 17),(R u37 Z1875 37),(R (R Z2699 u100 100) u124 124),Z3752⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R u121 Z2932 121)⟩,⟨(R Z429 u137 137),Z1389,(R Z2353 u14 14),Z3231⟩,⟨(R u79 Z767 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2485,Z3495⟩,⟨Z990,(R u101 Z1933 101),Z2793,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,Z2168,(R u121 Z2979 121)⟩,⟨(R u78 Z504 78),(R u85 Z1475 85),(R u78 Z2373 78),Z3263⟩,⟨Z896,Z1758,Z2580,Z3559⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),Z2823,Z3914⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1277 121),Z2220,(R u57 Z3124 57)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),Z2409,Z3326⟩,⟨Z927,Z1808,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3651⟩,⟨(R u85 Z1104 85),Z2019,Z2852,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),Z2064,Z2909⟩,⟨Z402,Z1352,(R u101 Z2322 101),Z3200⟩,⟨(R u78 Z720 78),(R u79 Z1595 79),Z2450,Z3447⟩,⟨Z967,(R u101 Z1891 101),Z2766,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1197 32),Z2124,(R u121 Z2936 121)⟩,⟨(R u65 Z450 65),Z1393,Z2358,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),(R u36 Z1724 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3501⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2797,Z3854⟩⟩,⟨⟨(R u36 Z151 36),Z1235,Z2185,(R u121 Z3036 121)⟩,⟨Z532,(R u85 Z1488 85),Z2382,Z3304⟩,⟨Z900,Z1765,Z2589,Z3610⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R Z2829 u53 53),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z293 78),Z1296,(R (R (R Z2273 u76 76) u100 100) u124 124),(R u121 Z3138 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),Z2414,Z3357⟩,⟨(R Z932 u81 81),(R (R Z1813 u97 97) u100 100),Z2641,Z3666⟩,⟨(R u85 Z1109 85),Z2026,Z2859,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z334 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3158⟩,⟨(R u78 Z698 78),Z1553,Z2420,Z3417⟩,⟨Z943,(R u36 Z1831 36),Z2646,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,Z3208⟩,⟨(R u79 Z756 79),(R Z1601 u96 96),Z2467,Z3472⟩,⟨Z979,(R u37 Z1907 37),Z2771,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R (R Z480 u12 12) u14 14),(R u21 Z1449 21),Z2366,Z3252⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1729,Z2548,Z3519⟩,⟨Z1020,Z1958,(R Z2804 u117 117),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R u79 Z551 79),(R u32 Z1501 32),Z2390,Z3317⟩,⟨(R Z908 u17 17),(R u36 Z1774 36),Z2594,Z3635⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2839,(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),Z2051,Z2887⟩,⟨(R u79 Z346 79),Z1335,(R Z2299 u173 173),Z3178⟩,⟨(R u78 Z703 78),(R u32 Z1560 32),(R u79 Z2426 79),Z3424⟩,⟨Z954,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2686,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1187 32),(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),Z1375,Z2346,Z3225⟩,⟨(R u79 Z763 79),(R u32 Z1620 32),Z2482,Z3489⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),Z2790,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2165,(R u121 Z2945 121)⟩,⟨Z495,(R u21 Z1461 21),(R u78 Z2370 78),Z3260⟩,⟨(R u78 Z818 78),Z1755,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3525⟩,⟨Z1038,(R u37 Z1969 37),Z2813,Z3909⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u121 Z1268 121),Z2217,(R u57 Z3112 57)⟩,⟨(R u79 Z557 79),(R u32 Z1513 32),(R Z2406 u15 15),Z3322⟩,⟨Z924,Z1784,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3645⟩,⟨(R u21 Z1083 21),Z2011,Z2849,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u151 151),(R Z2058 u100 100),Z2906⟩,⟨Z385,Z1339,(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z709 78),(R Z1579 u15 15),Z2437,Z3430⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),Z2753,Z3753⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u32 Z1193 32),(R Z2112 u97 97),(R u121 Z2933 121)⟩,⟨(R u65 Z434 65),Z1390,(R Z2354 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2486,Z3496⟩,⟨Z992,(R u101 Z1934 101),Z2794,Z3823⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,(R Z1230 u96 96),Z2169,(R u121 Z2980 121)⟩,⟨Z505,(R u85 Z1481 85),(R u78 Z2374 78),Z3292⟩,⟨Z897,(R (R Z1760 u97 97) u100 100),Z2583,Z3560⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),Z2824,Z3916⟩⟩,⟨⟨(R u78 Z288 78),Z1288,Z2221,(R Z3129 u53 53)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1532 78),Z2411,Z3327⟩,⟨Z928,Z1809,Z2627,Z3661⟩,⟨(R u85 Z1106 85),(R u36 Z2022 36),(R Z2855 u117 117),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),(R u57 Z2067 57),Z2910⟩,⟨Z403,Z1355,Z2325,Z3204⟩,⟨(R u78 Z721 78),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨Z969,(R u101 Z1895 101),Z2767,Z3757⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),Z2135,(R u121 Z2937 121)⟩,⟨Z455,Z1422,(R u78 Z2359 78),Z3239⟩,⟨(R u79 Z775 79),(R u36 Z1725 36),(R u121 Z2516 121),Z3503⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2798,Z3866⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1239 57),Z2188,(R u121 Z3037 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1490 85),Z2383,(R (R Z3312 u96 96) u124 124)⟩,⟨Z901,(R u36 Z1770 36),Z2590,Z3611⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R Z2830 u53 53),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R Z296 u69 69),Z1305,(R (R (R Z2274 u76 76) u100 100) u124 124),(R u121 Z3143 121)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,(R u79 Z2415 79),Z3378⟩,⟨(R Z933 u81 81),(R (R Z1814 u97 97) u100 100),Z2642,Z3668⟩,⟨(R u85 Z1111 85),(R u36 Z2028 36),Z2862,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z335 79),Z1319,(R u37 Z2287 37),Z3166⟩,⟨(R u78 Z700 78),(R u32 Z1554 32),(R u79 Z2421 79),Z3418⟩,⟨Z944,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2674,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨(R u1 Z411 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,Z3209⟩,⟨(R u79 Z757 79),(R u32 Z1608 32),Z2473,Z3473⟩,⟨Z980,(R u37 Z1908 37),(R Z2776 u53 53),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,Z2152,(R u121 Z2942 121)⟩,⟨(R (R Z481 u12 12) u14 14),(R u21 Z1452 21),Z2367,Z3257⟩,⟨(R u79 (R u78 Z805 78) 79),Z1730,Z2551,Z3521⟩,⟨Z1033,(R u37 Z1959 37),Z2806,Z3901⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u57 Z1254 57),Z2205,Z3105⟩,⟨Z554,(R u32 Z1504 32),Z2394,Z3318⟩,⟨Z920,(R u36 Z1775 36),Z2607,Z3639⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),Z2840,(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),Z2052,Z2888⟩,⟨(R Z349 u69 69),Z1336,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z704 78),(R u32 Z1562 32),(R u79 Z2427 79),Z3425⟩,⟨Z955,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z2697 u100 100) u124 124),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1189,(R u121 Z2102 121),(R u121 Z2930 121)⟩,⟨(R u1 Z420 1),Z1384,(R Z2351 u14 14),Z3226⟩,⟨(R u79 Z764 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2483,Z3491⟩,⟨(R Z985 u81 81),(R Z1931 u166 166),Z2791,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,Z2166,(R u121 Z2977 121)⟩,⟨(R u78 Z502 78),(R u21 Z1462 21),(R u78 Z2371 78),Z3261⟩,⟨Z883,Z1756,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3545⟩,⟨Z1040,(R u37 Z1970 37),Z2814,Z3910⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1271 121),Z2218,(R u57 Z3117 57)⟩,⟨Z558,(R u32 Z1515 32),(R Z2407 u15 15),Z3323⟩,⟨Z925,Z1785,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3647⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),Z2850,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R Z2062 u100 100),Z2907⟩,⟨Z400,Z1340,(R u101 Z2313 101),Z3192⟩,⟨(R u78 Z718 78),(R u79 Z1591 79),Z2439,Z3441⟩,⟨(R Z960 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2764,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4131,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1195,Z2117,(R u121 Z2934 121)⟩,⟨(R u65 Z441 65),Z1391,(R Z2355 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),Z1712,Z2488,Z3498⟩,⟨Z995,(R u101 Z1935 101),Z2795,Z3824⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R Z1233 u96 96),Z2170,(R u121 Z2981 121)⟩,⟨Z512,(R u85 Z1482 85),(R u78 Z2375 78),Z3293⟩,⟨Z898,(R (R Z1761 u97 97) u100 100),Z2586,Z3598⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),Z2826,Z3917⟩⟩,⟨⟨(R u78 Z290 78),Z1293,Z2222,(R u121 Z3132 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1533,(R u79 Z2412 79),Z3328⟩,⟨Z929,Z1810,Z2630,Z3663⟩,⟨(R u85 Z1107 85),(R u36 Z2023 36),(R Z2856 u117 117),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z2911⟩,⟨Z404,Z1358,Z2329,Z3205⟩,⟨(R u78 Z722 78),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩,⟨Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1200 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z459,(R (R (R Z1443 u76 76) u96 96) u124 124),Z2361,Z3242⟩,⟨(R u79 Z776 79),(R u36 Z1726 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3505⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2799,Z3868⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1493 85),Z2385,(R (R Z3313 u96 96) u124 124)⟩,⟨Z903,(R u36 Z1771 36),Z2591,Z3612⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R Z2832 u53 53),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2275 u76 76) u100 100) u124 124),(R u121 Z3144 121)⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),Z2416,Z3385⟩,⟨Z936,(R u36 Z1819 36),Z2643,Z3670⟩,⟨(R u85 Z1112 85),(R u36 Z2029 36),Z2863,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4043,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1133 21),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z343 79),Z1325,(R u37 Z2290 37),Z3167⟩,⟨(R u78 Z701 78),(R u32 Z1557 32),(R u79 Z2424 79),Z3420⟩,⟨Z945,(R (R (R u36 Z1841 36) u52 52) u164 164),Z2677,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨(R u1 Z414 1),Z1372,Z2341,Z3210⟩,⟨(R u79 Z761 79),(R u32 Z1609 32),Z2478,Z3475⟩,⟨Z981,(R u37 Z1910 37),(R Z2777 u53 53),Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,Z2154,(R u121 Z2943 121)⟩,⟨(R u78 Z491 78),(R u21 Z1456 21),(R u78 Z2368 78),Z3258⟩,⟨(R u79 (R u78 Z807 78) 79),Z1732,Z2560,Z3522⟩,⟨Z1035,(R u37 Z1960 37),Z2811,Z3902⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1256 u17 17),Z2211,(R u57 Z3106 57)⟩,⟨(R u79 Z555 79),Z1507,Z2399,Z3319⟩,⟨Z922,Z1782,Z2610,Z3641⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),Z2841,(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4054,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1143 21),Z2053,Z2896⟩,⟨Z370,Z1337,(R u101 Z2307 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z705 78),Z1566,(R u79 Z2428 79),Z3427⟩,⟨Z956,(R u37 Z1873 37),(R (R Z2698 u100 100) u124 124),Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1190 32),(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨(R u1 Z421 1),Z1388,(R Z2352 u14 14),Z3227⟩,⟨(R u79 Z766 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2484,Z3493⟩,⟨Z989,(R u101 Z1932 101),Z2792,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,Z2167,(R u121 Z2978 121)⟩,⟨(R u78 Z503 78),(R Z1470 u157 157),Z2372,Z3262⟩,⟨Z894,Z1757,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3557⟩,⟨Z1041,(R u37 Z1971 37),Z2815,Z3911⟩⟩,⟨⟨Z285,(R u121 Z1274 121),Z2219,(R u57 Z3118 57)⟩,⟨(R Z562 u76 76),Z1518,(R Z2408 u15 15),Z3325⟩,⟨Z926,(R Z1791 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3649⟩,⟨(R u85 Z1103 85),(R u36 Z2017 36),Z2851,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R Z2063 u100 100),Z2908⟩,⟨Z401,Z1341,(R u101 Z2320 101),Z3193⟩,⟨(R u78 Z719 78),Z1592,Z2444,Z3443⟩,⟨(R Z962 u17 17),(R u101 Z1889 101),Z2765,Z3755⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4132,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1196 32),Z2122,(R u121 Z2935 121)⟩,⟨(R u65 Z447 65),Z1392,Z2356,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z773 79),(R u36 Z1723 36),(R u57 Z2490 57),Z3500⟩,⟨Z1001,(R u101 Z1936 101),Z2796,Z3825⟩⟩,⟨⟨(R u36 Z148 36),(R Z1234 u96 96),Z2183,(R u121 Z2982 121)⟩,⟨Z528,(R u85 Z1487 85),Z2376,Z3298⟩,⟨Z899,(R (R Z1762 u97 97) u100 100),Z2588,Z3604⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R Z2827 u53 53),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z291 78),Z1294,Z2250,(R u121 Z3137 121)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1536 78),Z2413,Z3352⟩,⟨(R Z930 u81 81),Z1811,Z2639,Z3665⟩,⟨(R u85 Z1108 85),Z2025,(R Z2858 u117 117),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3206⟩,⟨(R u78 Z723 78),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩,⟨Z971,Z1905,Z2769,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z469,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u78 Z2362 78),Z3246⟩,⟨Z777,(R u36 Z1727 36),Z2541,Z3506⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R Z2802 u117 117),Z3871⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R (R Z537 u12 12) u15 15),Z1496,Z2387,(R (R Z3315 u96 96) u124 124)⟩,⟨(R Z904 u17 17),(R u36 Z1772 36),Z2592,Z3613⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z2837,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,(R u121 Z3150 121)⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),(R u79 Z2417 79),Z3412⟩,⟨Z941,(R u36 Z1822 36),Z2644,Z3689⟩,⟨Z1128,(R u36 Z2030 36),Z2869,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
