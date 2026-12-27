import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2696131 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 140752254075088) (lf 3457383)) (node (lf 13758505101) (lf 1107989974220161190) (lf 131407143362735) (lf 1335454)) (node (lf 1253401) (lf 1035941177349128326) (lf 210014909087838) (lf 117659958689846)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 3359031) (lf 8412490009117514285188))) (node (node (lf 4630814725) (lf 16040452239) (lf 1062977070777794724) (lf 3449251)) (node (lf 936845489248239752) (lf 4228309039) (lf 679987) (lf 12080021539)) (node (lf 12550660251) (lf 1794243) (lf 3350935) (lf 1597547)) (node (lf 127005875314855) (lf 9076798002144061571222) (lf 3408201) (lf 127005875314855))) (node (node (lf 10134560903) (lf 3557187603) (lf 136355080093924) (lf 3539327)) (node (lf 10182836929063844724740) (lf 2097328) (lf 16577781943) (lf 1335403)) (node (lf 999903581552459926) (lf 1695823) (lf 3195163) (lf 15772336214)) (node (lf 97318121824393) (lf 9224371956933029675162) (lf 3473749) (lf 97318121824393))) (node (node (lf 2751537157) (lf 1387141674136010772) (lf 8389500973) (lf 10200834072)) (node (lf 47832446984199) (lf 97926681115943859833552900) (lf 1135045110511911098) (lf 16644374568)) (node (lf 29139809902597) (lf 14966972559) (lf 3424553) (lf 16913465468)) (node (lf 1925295) (lf 14967070935) (lf 3277151) (lf 1925295)))) (node (node (node (lf 1335429) (lf 7449485359) (lf 15504023779) (lf 3375473)) (node (lf 87420906365063) (lf 9076653868811560468630) (lf 7449747505) (lf 1294403)) (node (lf 1261025489527685128) (lf 180325276237892) (lf 1720442135247568958) (lf 15772074038)) (node (lf 25841275035655) (lf 1531274456545771540) (lf 3506487) (lf 25841275035655))) (node (node (lf 10000375941) (lf 3288703017) (lf 1612345298024710182) (lf 3391869)) (node (lf 10134659219) (lf 12819292335) (lf 2023635) (lf 1597475)) (node (lf 10403094669) (lf 5436448837) (lf 3514795) (lf 16912449603)) (node (lf 127005338427527) (lf 16711885015) (lf 3539273) (lf 127005338427527))) (node (node (lf 11208351879) (lf 12550840499) (lf 893035) (lf 10939924496)) (node (lf 10268876933) (lf 680003) (lf 140754200477928) (lf 16912449571)) (node (lf 1335331) (lf 7449731143) (lf 3244321) (lf 15301697636)) (node (lf 792726454291169416) (lf 1567303803656110156) (lf 3408215) (lf 792726454291169416))) (node (node (lf 2751668233) (lf 99517749035156) (lf 139104127590605) (lf 100065759117336)) (node (lf 100615985504407) (lf 5839118407) (lf 68726792364093) (lf 13087703092)) (node (lf 55528894275589) (lf 663631) (lf 3195179) (lf 55528894275589)) (node (lf 1417261) (lf 14966972575) (lf 3228003) (lf 1417261)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 1603340847750594596) (lf 3482023)) (node (lf 113810124955783) (lf 12550824091) (lf 1657385143260282928) (lf 15302115428)) (node (lf 84122707067016) (lf 876621) (lf 2105593) (lf 1597524)) (node (lf 56627600613383) (lf 52232641372183) (lf 3277119) (lf 56627600613383))) (node (node (lf 13221798021) (lf 11879702673) (lf 8781695141208057757862) (lf 3506557)) (node (lf 1220629) (lf 105015642808479) (lf 2056371) (lf 1335380)) (node (lf 14765211788) (lf 7315497029) (lf 3522835) (lf 15435874388)) (node (lf 1384489) (lf 136354006220952) (lf 3260747) (lf 1384489))) (node (node (lf 13356032135) (lf 1482805) (lf 1941739) (lf 13087408144)) (node (lf 810731505810817156) (lf 1728707) (lf 2056315) (lf 11274838056)) (node (lf 811043) (lf 100949364644900102929432590) (lf 3178789) (lf 15435915366)) (node (lf 1044931881915957384) (lf 16980353243) (lf 3539287) (lf 1044931881915957384))) (node (node (lf 84122371432581) (lf 34638307680279) (lf 1957999) (lf 117657945423896)) (node (lf 118209782161559) (lf 6912794631) (lf 1711436585126035516) (lf 126455917625396)) (node (lf 125905692598437) (lf 14027432081) (lf 3326251) (lf 125905692598437)) (node (lf 4094009381) (lf 14967054545) (lf 3391845) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 11745419407) (lf 1062977070778040516) (lf 3391859)) (node (lf 97316511015049) (lf 68723570810925) (lf 1007699) (lf 2031774)) (node (lf 118757524668552) (lf 1679555) (lf 3227907) (lf 15302418532)) (node (lf 88859811084653856798556166) (lf 1540282755446259734) (lf 3227973) (lf 88859811084653856798556166))) (node (node (lf 2617434119) (lf 797232803100295312) (lf 136904835916005) (lf 3408255)) (node (lf 29138736029701) (lf 17181425840) (lf 16712130791) (lf 15302156388)) (node (lf 122606218076311) (lf 15906480325) (lf 3408153) (lf 16912449620)) (node (lf 1333088032240467976) (lf 104576584825608357357961242) (lf 3457359) (lf 1333088032240467976))) (node (node (lf 1677795335) (lf 33538661720085) (lf 1941613) (lf 126453501706256)) (node (lf 30238247673863) (lf 6778626117) (lf 1007707) (lf 125355600674856)) (node (lf 1859747) (lf 14027448463) (lf 3227943) (lf 2031723)) (node (lf 1417379) (lf 1826911) (lf 3178845) (lf 1417379))) (node (node (lf 684626317392527492) (lf 1396146124410372118) (lf 909391) (lf 15771828248)) (node (lf 118208171532423) (lf 127008023109831) (lf 139105000063196) (lf 138550545711156)) (node (lf 99517413499013) (lf 5704933395) (lf 3424565) (lf 99517413499013)) (node (lf 11879686285) (lf 122060556402896) (lf 3539301) (lf 11879686285))))) (node (node (node (node (lf 155655) (lf 1062946280693858444) (lf 1859683) (lf 3506535)) (node (lf 13758472325) (lf 1107989974220161174) (lf 131407344681134) (lf 11275583528)) (node (lf 18143619768341) (lf 5436399685) (lf 210014909087806) (lf 125356540198966)) (node (lf 8412526040113556504708) (lf 51132995624981) (lf 3408183) (lf 8412526040113556504708))) (node (node (lf 10000343173) (lf 1450033) (lf 1892455) (lf 3187075)) (node (lf 1543675923) (lf 1432179320012849198) (lf 1666398938913718322) (lf 12080930868)) (node (lf 14698143899) (lf 1925339) (lf 3416479) (lf 1925315)) (node (lf 127004935774343) (lf 9076770979996205891734) (lf 3424585) (lf 127004935774343))) (node (node (lf 11208302727) (lf 3959873587) (lf 128108541542568) (lf 83572547584016)) (node (lf 10268876947) (lf 1597507) (lf 16577650871) (lf 1925283)) (node (lf 999903581552459918) (lf 5436465223) (lf 3293467) (lf 16644751446)) (node (lf 128104984289445) (lf 1810525) (lf 3490133) (lf 128104984289445))) (node (node (lf 22541666230281) (lf 12148162724) (lf 7315497005) (lf 10939990040)) (node (lf 87421443301523) (lf 125907840311429) (lf 2072701) (lf 138549740404776)) (node (lf 55528894308389) (lf 16040714383) (lf 3457321) (lf 55528894308389)) (node (lf 1532067) (lf 14967070879) (lf 3318163) (lf 1532067)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 1876069) (lf 3408241)) (node (lf 96217938927759) (lf 4228358203) (lf 7315529777) (lf 1597598)) (node (lf 1261025489527668744) (lf 180324605132808) (lf 17249050873) (lf 16644489270)) (node (lf 56628003282983) (lf 1531270608053633044) (lf 3522871) (lf 56628003282983))) (node (node (lf 11074117765) (lf 3288670225) (lf 1612349146650951718) (lf 3416479)) (node (lf 10403094675) (lf 12819292319) (lf 2023603) (lf 1335363)) (node (lf 10335977612) (lf 6241787981) (lf 3547567) (lf 16913031292)) (node (lf 127005875298439) (lf 14564384921) (lf 3162443) (lf 127005875298439))) (node (node (lf 13355835527) (lf 12148170899) (lf 909419) (lf 92368640737296)) (node (lf 12147957909) (lf 811075) (lf 140754200477912) (lf 16912769148)) (node (lf 303139) (lf 5302181903) (lf 3277089) (lf 15772450916)) (node (lf 1044931881915957412) (lf 1567320846287716428) (lf 3424599) (lf 1044931881915957412))) (node (node (lf 84122371432583) (lf 12148048020) (lf 139104127590573) (lf 10201096216)) (node (lf 118208171548823) (lf 6912860231) (lf 1711436586065690716) (lf 12080283700)) (node (lf 88255274378863047984037892) (lf 663629) (lf 3244331) (lf 88255274378863047984037892)) (node (lf 3288703013) (lf 122610245099679) (lf 3309923) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 1603336999258325028) (lf 3506545)) (node (lf 927837190414786694) (lf 16845856923) (lf 202317522141232) (lf 15436333158)) (node (lf 972861642219094152) (lf 876635) (lf 3162371) (lf 14362001475)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 3350935) (lf 56628540203047))) (node (node (lf 1105927) (lf 11879686313) (lf 9076843046387410583718) (lf 3539325)) (node (lf 29138736029715) (lf 860289795624386718) (lf 1859763) (lf 14362001443)) (node (lf 14765162636) (lf 7315628109) (lf 3178773) (lf 876628)) (node (lf 26940786663461) (lf 6376104027) (lf 3293515) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 33538661834789) (lf 1958123) (lf 9664364560)) (node (lf 1237015) (lf 1859779) (lf 1024123) (lf 13087604776)) (node (lf 1351843) (lf 14027448519) (lf 3227941) (lf 15772467302)) (node (lf 1044931881915941000) (lf 16980353229) (lf 3359067) (lf 1044931881915941000))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 909415) (lf 125354526933016)) (node (lf 100615985488019) (lf 56630687948871) (lf 1153060609606910172) (lf 12080472116)) (node (lf 99517145063557) (lf 1728595) (lf 3178801) (lf 99517145063557)) (node (lf 7315234853) (lf 17248805081) (lf 3424613) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 1062977070778040484) (lf 3424627)) (node (lf 792713258540826760) (lf 1423171021246464044) (lf 1007667) (lf 16912728188)) (node (lf 155035032051730) (lf 1925325) (lf 3252619) (lf 15435874371)) (node (lf 88859811120685952352403462) (lf 119311441649815) (lf 3211591) (lf 88859811120685952352403462))) (node (node (lf 4764917767) (lf 1466419) (lf 128108608659625) (lf 3441023)) (node (lf 46730922074117) (lf 2097342) (lf 16712130775) (lf 15435874339)) (node (lf 105014032031887) (lf 14832738445) (lf 3473689) (lf 125358687682646)) (node (lf 1333091880732508168) (lf 14967070875) (lf 3375445) (lf 1333091880732508168))) (node (node (lf 2751537159) (lf 1387141674136125476) (lf 8389501029) (lf 16644177936)) (node (lf 47830433718279) (lf 6778691653) (lf 1007675) (lf 126455112319016)) (node (lf 1351717) (lf 16040714439) (lf 3309863) (lf 2031851)) (node (lf 1532077) (lf 6376087639) (lf 3244381) (lf 1532077))) (node (node (lf 756683911430455428) (lf 1396149973036613654) (lf 909359) (lf 16644243480)) (node (lf 118209782210711) (lf 118211393151111) (lf 140754468831452) (lf 12214362166)) (node (lf 125906229502117) (lf 6107619411) (lf 3473717) (lf 125906229502117)) (node (lf 15906250925) (lf 140752388325592) (lf 3359079) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 6913040483) (lf 3539303)) (node (lf 13758734477) (lf 1107986125593821334) (lf 7449976913) (lf 12080889908)) (node (lf 1261025489527685140) (lf 4765294601) (lf 210014908956734) (lf 126456051843126)) (node (lf 1368103) (lf 51132995510293) (lf 3424567) (lf 1368103))) (node (node (lf 11074084997) (lf 3288719401) (lf 1612349146651181126) (lf 3219847)) (node (lf 1812111379) (lf 12819325111) (lf 2056439) (lf 12214255651)) (node (lf 102815008776339) (lf 1053962173398220994) (lf 3449251) (lf 2031683)) (node (lf 100617059360903) (lf 9076798002144061472918) (lf 3457353) (lf 100617059360903))) (node (node (lf 13355786375) (lf 3691405331) (lf 136355080093864) (lf 10604380176)) (node (lf 99516071190675) (lf 565315) (lf 141303956185305) (lf 2031651)) (node (lf 999903581552427150) (lf 6376005711) (lf 3326235) (lf 138552827412566)) (node (lf 128104447385737) (lf 68725718605909) (lf 3539285) (lf 128104447385737))) (node (node (lf 1677860873) (lf 12148162708) (lf 68726792429645) (lf 92369177608216)) (node (lf 118207768879251) (lf 112163408068740) (lf 68727732019293) (lf 100067638165556)) (node (lf 55528088969221) (lf 8781650092566125265038) (lf 3522857) (lf 55528088969221)) (node (lf 1925307) (lf 14967038159) (lf 3514795) (lf 1925307)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 55531981545509) (lf 3441009)) (node (lf 113810124972175) (lf 4228341787) (lf 202317522370640) (lf 1294420)) (node (lf 119307280507029) (lf 180325276237832) (lf 17249050873) (lf 138550679928886)) (node (lf 30239321546759) (lf 1531274456545656852) (lf 3178813) (lf 30239321546759))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 9076870068535266394310) (lf 3441021)) (node (lf 12013723795) (lf 12819226783) (lf 2056419) (lf 1597603)) (node (lf 120956615032972) (lf 7315529805) (lf 3383707) (lf 14362001492)) (node (lf 6715398561535624495238) (lf 136903762043033) (lf 3195211) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 12550856883) (lf 876643) (lf 98965710602256)) (node (lf 99516071190661) (lf 1614019) (lf 136905708339416) (lf 98967321215016)) (node (lf 319523) (lf 7449862223) (lf 3293473) (lf 16644866148)) (node (lf 8560081976655523119240) (lf 16980353243) (lf 3473751) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 1499191) (lf 1067481769849749676) (lf 13087473688)) (node (lf 100615582834823) (lf 6912925767) (lf 1711436586065690684) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 663569) (lf 3260715) (lf 88255274414894044026257412)) (node (lf 4094042157) (lf 1004422578034032798) (lf 3342691) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 11879702671) (lf 1603340847750348836) (lf 3539313)) (node (lf 1187857) (lf 1126004372998078618) (lf 202317387923504) (lf 1294443)) (node (lf 118757524684948) (lf 12175328519692063703106) (lf 3187075) (lf 14362894422)) (node (lf 56628540137479) (lf 1540282755446358038) (lf 3547567) (lf 56628540137479))) (node (node (lf 2617319431) (lf 11879686289) (lf 9076870068535266164902) (lf 3359103)) (node (lf 46730922074131) (lf 17248542897) (lf 1728691) (lf 14362632278)) (node (lf 87421577519247) (lf 14832771277) (lf 3227925) (lf 1925204)) (node (lf 22542605918217) (lf 6376087635) (lf 3342667) (lf 22542605918217))) (node (node (lf 1122313) (lf 33538661834773) (lf 1925347) (lf 117657408552976)) (node (lf 30238247673875) (lf 1613893) (lf 8389615707) (lf 11274977320)) (node (lf 1368227) (lf 14966989007) (lf 3309861) (lf 16644882534)) (node (lf 10994736881380318609442) (lf 1810637) (lf 3391835) (lf 10994736881380318609442))) (node (node (lf 92919001325701) (lf 1396149973036711974) (lf 7449927759) (lf 126454038577176)) (node (lf 118208171532435) (lf 56630687883271) (lf 140754468946156) (lf 15772057652)) (node (lf 125906229469349) (lf 5839167571) (lf 3375413) (lf 125906229469349)) (node (lf 7315365933) (lf 17248788697) (lf 3457381) (lf 7315365933)))) (node (node (node (lf 2483101701) (lf 12819226767) (lf 1044961022799544484) (lf 3506547)) (node (lf 936828446616682632) (lf 1564735) (lf 811091) (lf 11274616867)) (node (lf 155037179789339) (lf 1695939) (lf 3293443) (lf 15436636262)) (node (lf 100617059377319) (lf 9076798002144061571270) (lf 3342663) (lf 100617059377319))) (node (node (lf 4765048839) (lf 3691421747) (lf 136904835915945) (lf 3473791)) (node (lf 46732801155093) (lf 17181425840) (lf 16712130743) (lf 15436374118)) (node (lf 855771350710796430) (lf 15906480269) (lf 3490073) (lf 126458199326806)) (node (lf 1333091880732491784) (lf 14698569883) (lf 3391829) (lf 1333091880732491784))) (node (node (lf 22541666164741) (lf 1387141674136125460) (lf 7315693645) (lf 138548129792016)) (node (lf 47832447000599) (lf 5704818693) (lf 16980599003) (lf 11275165736)) (node (lf 29140078370853) (lf 13893165199) (lf 3375401) (lf 16912449643)) (node (lf 1925293) (lf 6376054863) (lf 3277149) (lf 1925293))) (node (node (lf 9731940485) (lf 11437260579116744491030) (lf 7449927759) (lf 138548666662936)) (node (lf 7895918115861830975622) (lf 127008023044231) (lf 8255168575) (lf 13087719478)) (node (lf 125906229436549) (lf 5839151123) (lf 3506485) (lf 125906229436549)) (node (lf 11611185293) (lf 140752388325584) (lf 3408231) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 918828891648401540) (lf 1107989974220062870) (lf 7449976881) (lf 12215107638)) (node (lf 1261021641035644936) (lf 5436383241) (lf 210014103650366) (lf 12214689846)) (node (lf 30239724216359) (lf 1531274456545771588) (lf 3473719) (lf 30239724216359))) (node (node (lf 13221568645) (lf 3288719377) (lf 1612349146651181094) (lf 3375485)) (node (lf 82814444134824463330082835) (lf 12819325087) (lf 2023651) (lf 12215148598)) (node (lf 981886983952621714) (lf 1679437) (lf 3482023) (lf 2031811)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 3490121) (lf 127005875364007))) (node (node (lf 10134610055) (lf 12282405043) (lf 1925227) (lf 9663963152)) (node (lf 12147925139) (lf 581699) (lf 1153058410315186392) (lf 2031779)) (node (lf 19327623184) (lf 6375989319) (lf 3211553) (lf 126459138850916)) (node (lf 128104984289417) (lf 68725718556749) (lf 3359063) (lf 128104984289417))) (node (node (lf 2751602697) (lf 99517749035156) (lf 68726792429613) (lf 98966247473176)) (node (lf 87421443301511) (lf 1630279) (lf 68727731888189) (lf 12080144436)) (node (lf 55528894341157) (lf 1712209) (lf 3162411) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 14967038111) (lf 3195235) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 1603340847750594628) (lf 3457393)) (node (lf 96217938911367) (lf 16845889723) (lf 202317522370608) (lf 14362591318)) (node (lf 119307280507017) (lf 180325276221448) (lf 2105597) (lf 688195)) (node (lf 56628540153895) (lf 1761367) (lf 3211583) (lf 56628540153895))) (node (node (lf 13221666949) (lf 11879702697) (lf 9076870068535266394278) (lf 3473789)) (node (lf 7748434236364146507923) (lf 105015911309471) (lf 2056403) (lf 688163)) (node (lf 14765211796) (lf 6241755205) (lf 3358995) (lf 15301640276)) (node (lf 8486285992611741450374) (lf 16711884953) (lf 3244363) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 12282388627) (lf 1007723) (lf 100065222246416)) (node (lf 12147925125) (lf 1630403) (lf 140754200363224) (lf 100066832859176)) (node (lf 417827) (lf 7449731087) (lf 3326241) (lf 138553766936676)) (node (lf 1044928033423917192) (lf 1810651) (lf 3490135) (lf 1044928033423917192))) (node (node (lf 92919001325703) (lf 34638307680295) (lf 1135037413930401964) (lf 10201235480)) (node (lf 118207768879239) (lf 5839052807) (lf 1711436586065559612) (lf 125356405981236)) (node (lf 99517413531813) (lf 14027448465) (lf 3309867) (lf 99517413531813)) (node (lf 7315267629) (lf 14967087321) (lf 3375461) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 130307766132901) (lf 3359091)) (node (lf 26939175854089) (lf 68723570860085) (lf 1007715) (lf 1925278)) (node (lf 118757524684936) (lf 1695949) (lf 3195139) (lf 15301640259)) (node (lf 88858040197222780681601030) (lf 1540278906820018198) (lf 3178821) (lf 88858040197222780681601030))) (node (node (lf 4764803079) (lf 11879653521) (lf 9076870067985174806694) (lf 3383707)) (node (lf 46732801122323) (lf 1556656) (lf 1126035161941164210) (lf 15301640227)) (node (lf 105014032031895) (lf 15906513101) (lf 3375385) (lf 2031700)) (node (lf 1333091880732508196) (lf 6376087579) (lf 3359055) (lf 1333091880732508196))) (node (node (lf 22541666164743) (lf 29140480991253) (lf 2056427) (lf 125353990062096)) (node (lf 47830433718291) (lf 5704884293) (lf 8389615675) (lf 117659019165736)) (node (lf 1466531) (lf 16040730831) (lf 3211559) (lf 138553901154406)) (node (lf 1433773) (lf 2072797) (lf 3440987) (lf 1433773))) (node (node (lf 92919001391241) (lf 1396149973036711958) (lf 7449927727) (lf 10201423896)) (node (lf 100615985488007) (lf 98531217821735768159698950) (lf 140754468946140) (lf 16644472884)) (node (lf 125905424130181) (lf 6107603027) (lf 3391797) (lf 125905424130181)) (node (lf 11879686309) (lf 17248755921) (lf 3506533) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 1062975421309026468) (lf 3252619)) (node (lf 936845489248256140) (lf 4228341815) (lf 811059) (lf 11275624488)) (node (lf 10671579283) (lf 1925327) (lf 3326211) (lf 1925187)) (node (lf 100616656707719) (lf 8191327264458147414166) (lf 3375433) (lf 100616656707719))) (node (node (lf 9597689991) (lf 3959857203) (lf 136904835899561) (lf 3506559)) (node (lf 46732801122309) (lf 17181425840) (lf 16577781975) (lf 1925155)) (node (lf 999886538786652302) (lf 8707854109071898083468) (lf 3522841) (lf 14362173526)) (node (lf 97318121824421) (lf 16846119067) (lf 3424597) (lf 97318121824421))) (node (node (lf 1677795333) (lf 1387137825643986964) (lf 8389501005) (lf 10604445720)) (node (lf 47832446984211) (lf 55531042086981) (lf 16980598971) (lf 15771959336)) (node (lf 55528357437477) (lf 16040845519) (lf 3408169) (lf 16913358972)) (node (lf 1532079) (lf 1576312102422495310) (lf 3211615) (lf 1532079))) (node (node (lf 11611021453) (lf 855784546461073558) (lf 7449927727) (lf 1294371)) (node (lf 7896026202252887867526) (lf 963883583311200390) (lf 7449862207) (lf 12214501430)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 3522869) (lf 6641602578041397330052)) (node (lf 15906218149) (lf 140752388292816) (lf 3424615) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1a3b1c2ed0725 0x9aa13fc27f0956 0xa0a0bcc0cf02f2 0x5cc1354287848e) (w 0x134c2824765819e 0x1da61ba83948ecf 0x1dae2758499070d 0x1494293862d0b82)) (q (w 0xb6c20a85f30bea 0x18ac2f8452788b6 0x9723b7c60b0edb 0x1dce11e8771817a) (w 0x167c3bac6370b8d 0x1de631b85808eef 0x41413b877b8a6e 0x18ac314477d847a))) (q (q (w 0xa840c382748eff 0x15442b5816b03aa 0x144c28c85150a36 0x70415b4551800a) (w 0x88611080928383 0x1e0625584b3085d 0x140a3c1c0dd0209 0x1dd429b478588e6)) (q (w 0x141424d82768f0f 0x1494294863b0b12 0xe523c4c5cb0b9e 0x8f413b478b8942) (w 0x1e3e1ba83888f1b 0x189c3c8c6370c69 0x38c07380168f27 0xe7c25483a48f2b)))) (q (q (q (w 0xe963bf860a873f 0x14223cbc48d09d6 0xab40f34509892e 0x10142124799854e) (w 0x171c31b85ba8f37 0x142628484248f3b 0xe2a3cfc6250b59 0x185c25147a18f3a)) (q (w 0x18842bc46178a5a 0x180430885cc8f47 0x1e9e31585bc8f4b 0x97a3d4c4d30a01) (w 0x18842df47ab8036 0x14a42be825e8f5b 0x126428047af8b86 0x134c28147b18726))) (q (q (w 0x5d43a581e68f67 0x15023dac15302de 0x12ac13245418c4a 0x1ee611981e68f6f) (w 0x97a3ddc58104e9 0x18dc30447bd847a 0x1f06315860a8f7f 0xc542b785e30b65)) (q (w 0x12ec26547c383aa 0x1f1e25e84ca8f8b 0xd2e1a5834f0f61 0x13da1a7c16f04d5) (w 0x14842b847b18786 0x67c13f457183aa 0xb9c1c947c98556 0x1f3626f81e68f97))))) (q (q (q (q (w 0x15da3e7c1f703cd 0x1c9c00b47d18c56 0x1ebc1c547278d8e 0x1f4e30885c08f5f) (w 0x104c1c587d58bea 0x68426084348faf 0x1f662f285c2886b 0x1f6e0a98155039d)) (q (w 0xab415381fb03cd 0x1f7e1f3839e8fbb 0xa123f0c6370bf5 0x7523f1c4a9096a) (w 0x1efc31a456f8ade 0x141c3dfc4930c6b 0x1f9631a85028a0f 0xf5c27b47e78926))) (q (q (w 0x14b42fd84248fd3 0x5a3f5c40508e6 0x394345c6810d16 0x1a3a3f6c0eb01de) (w 0x1fb435a87150f2a 0x1fb612382648f2b 0x18b23d1c7a30c59 0x1e8c27747ef8c42)) (q (w 0x1fce02a81188fe3 0x157a3fac60b0929 0x4623fbc5770c56 0x18842e547f98192) (w 0x1fee1c9863b0b97 0x16123fec6210b45 0x9d42c2c63b0c42 0x200603386428fff)))) (q (q (q (w 0x15ac401c61f0a31 0x7fc2374805800a 0x1582403c419083a 0x202630685618c42) (w 0xc5400288030b5d 0x202e12382669007 0x20362de862b0b41 0x106a3ddc52d0f75)) (q (w 0x127c13a480f88d2 0x204e11e82749023 0x147a40ac1630825 0x1274207451f8a42) (w 0x16f42f883870a43 0x17942e745f18a46 0x6da40bc5890b9f 0x9340f3481982c6))) (q (q (w 0x207606787ec9037 0x105240fc4d309d5 0x12e4264482182c6 0x209622d87029047) (w 0x9e2413c3750725 0x17942d34829902e 0x14fe295853e8b4f 0xe1a415c0690619)) (q (w 0x1eb4316482d85b6 0xb54275838d105f 0x20c620d841d08b2 0x170c27784990711) (w 0x15f429285290c5a 0x146400245298af2 0x16fc1c445198a36 0x97431684a10a4a)))))) (q (q (q (q (q (w 0xae228dc52909de 0x50210bc2170422 0x1a418542b98242 0x15e616d86ee8a4b) (w 0x13aa2dfc2db0e05 0x206c14143318662 0x98a0d3c155034e 0x14ac2b2481b848e)) (q (w 0x162a419c1bb0acb 0x484098458b8a56 0x1ef605e87bc906b 0x1ef4295c52b0afd) (w 0x20140ea457f8b8a 0x20de0bd881a900b 0x14a624d852904b9 0xe222b5c56b03a9))) (q (q (w 0x103a41cc4eb105e 0x16bc18a483b892e 0x183e308860e8b5f 0x9a241ec2db0611) (w 0x210627b883f8962 0x15de2bb862b0a71 0x157a421c76d0b41 0x97a422c4150eda)) (q (w 0x14342644847817a 0x212e30885a49093 0x20341c5484d8a76 0x212625c8848909f) (w 0x214603480650c95 0xe2c429c7a70a71 0x1454289800490ab 0x145603481b88a27)))) (q (q (q (w 0xe2242bc2ab056d 0x148e29c85230b7a 0x15d242cc0b104c9 0x18442b1485b8eea) (w 0x42a42ec53b0ac7 0x1e1c1cb485f80d2 0xdd406e878310c3 0x218e41483968f07)) (q (w 0x211a432c52b108d 0xa8a433c14b029e 0xb3c17f48698b1e 0x21ae2bb825e85ff) (w 0xe5a436c23d04f1 0x2e4085486f8942 0x21ce0b181b890e3 0x14b6296858104f1))) (q (q (w 0x27a43ac11f025d 0x2134084487780fe 0x1fce05887f290f3 0x21ee2f285f70829) (w 0x160443ec6370ab9 0x21fe06982788b03 0x12da440c45b09d5 0x13b2148c2930522)) (q (w 0x177a149c4610532 0x24a2efc3150f3e 0x205c1cb479f8432 0x18c4440481784fa) (w 0x140431a848e9107 0x221e23d8225110b 0x106a444c0e90d19 0x223620e888b8672))))) (q (q (q (q (w 0x13c4447c82f070d 0x18dc2f744f185b6 0x224e24f84109123 0x1a40dd489584be) (w 0x1f963f2848e912f 0x2266009800f01f9 0x226e1cb849d0849 0x227627a841704c5)) (q (w 0x133c26584a50956 0x1f161d487c4913f 0x13d425881f704c5 0xdb418648a183f6) (w 0x229623985009147 0x18ea3dfc7bf0a01 0x102421948a78c42 0xc3a454c4b90872))) (q (q (w 0x14443e248ab901a 0x13b43f785f2915b 0xf941ce47ef882a 0x22c643e85c6915f) (w 0x22ce3b4879d0711 0x10aa45ac2d5083d 0x1e941cb48b788e6 0x60413148b98856)) (q (w 0x17f245dc1db0492 0x56c13548bd8c56 0x23061ad8482917f 0x1f0a461c8430615) (w 0xc2a462c47d08fe 0x188430648c78eee 0x232e2ff848f1193 0xa7c15083db0f85)))) (q (q (q (w 0x14041a2832d08c2 0x18ec249848f0a06 0x17fc31b86210c12 0x134c0c7842b0bf6) (w 0x1824249432d88e6 0x116c4658426919b 0x1e3c3ce83969197 0x232a467c37505da)) (q (w 0x123a465c40508e6 0x11cc21248d18ede 0x17ce31085f291a7 0x17fa46ac7d5081d) (w 0x134c3df48a7914e 0x180630886008f7f 0xe2a2dec8bd0b79 0xffa45ec3750af2))) (q (q (w 0xf3c1fd48d787ce 0x17ea46dc3e111b3 0x116c27645fb90fa 0x2376173843690fb) (w 0x1fbe16d845b0fdd 0x170a46fc3070829 0x17d22e1c45b10f6 0x8c08a45f58c22)) (q (w 0x10e4266487b822e 0x32c13548e18972 0x168e46485a291c7 0x19c1b6830f092a) (w 0xb0411a87989193 0x12c413248e58576 0x2c4474c4f711cf 0x23ae1c3838b0786))))))) (q (q (q (q (q (q (w 0x23b60c282e70865 0xa52477c2a503cd 0x9413548f18242 0x2c445f48f38046) (w 0x1cc41ba873c917f 0x23de239842691eb 0x104c2e3c8910b8d 0x101417682db072e)) (q (w 0x23e628787e89123 0x9243e7c2130f9d 0x23ee160826504d6 0x23f627583a50929) (w 0xc3a47fc4b304c5 0xcdc200490186da 0x147e28f80049207 0x107a47ec4d311f9))) (q (q (w 0x1f4c1c3490583f6 0x19c18745a58b4a 0x241e14e82ba8fa7 0x512484c2ed0855) (w 0x5f4133408b8116 0x168e2d1830c9217 0x24361b684730926 0xa1a487c405084d)) (q (w 0xf4c23649118982 0x13d427b889f03fe 0x132c2558263094a 0x244e427830a913f) (w 0x18a631487c1091d 0xac413f82190289 0x846108827e8f83 0x245617684050851)))) (q (q (q (w 0x190a48bc0e90d31 0x2341b249198456 0x11cc17688b886cb 0x246e28887c69173) (w 0x194a48ec22b0cb9 0x134140491f8456 0x170e2e1838a9243 0x190a2ffc6210bfd)) (q (w 0x84415f464386da 0xdd445942118552 0x248e155827e9167 0x13d2492c4d30fdd) (w 0x99447d84b108a2 0xb6c3a748fb8576 0xac0fe8180924f 0x8861b182208057))) (q (q (w 0xaa3cfc0490f3d 0x115c270402b82a6 0xc06167830089c3 0x6b2172c2cd05c9) (w 0x5540d741ad82aa 0x120e2298482835f 0x11ba236c45108d9 0x54c0c0446f88a2)) (q (w 0x5fe0a9817e8303 0xa1a0c1c1530305 0x12f42644929897a 0x1f3e0a987ce9257) (w 0x992460c4531181 0x5340cb492d8196 0x66e0a6819a832f 0xb820ccc14d0331))))) (q (q (q (q (w 0xb1c17b42e1858a 0x101e226840685ef 0x5b20b5c14b02d5 0x3dc3e4416d8296) (w 0x69e26081a68f93 0xd2a0f1c1e31175 0x8ac464434b87ba 0x231622588c49177)) (q (w 0x122a8c14b0aa1 0x145c002451d8a3a 0x145e29780a6800b 0x752053c531014d) (w 0x15a40ea452f8ace 0x7562b681d48a63 0xc522b3c5ab0629 0x16c418a45698b5a))) (q (q (w 0x16ae2d983148adb 0xd4218ac5b50629 0x16e41a845ad8b6e 0x16c62e983b886a3) (w 0xee22d9c5d50771 0x17a420343b98bae 0x16de2f684068b6b 0x101a2dcc5e7080d)) (q (w 0x186425144078bd6 0x175630d84a28ba7 0x145a251c61d0945 0x18dc2d645178c6e) (w 0x16c631b85b08b5b 0x174a2d9c62b0b65 0x18441a845d38c56 0x175631085d486a3)))) (q (q (q (w 0x29a29ec5e50a79 0x188c29740a78b2a 0x159e31185668a5f 0x14c2002c6250009) (w 0x18942b445318c4a 0x165631285b88ad3 0x154a29ac61f0a69 0x187c2ac45538c3e)) (q (w 0x166630f85988ab3 0x7522dac61f0b69 0x181c2b641d58c0e 0x150e2f185428adb) (w 0x14722a6c5e30a99 0x178c2d5451d8bc6 0x15162c985448b57 0x5a2a7c5930a9d))) (q (q (w 0xc7400b45938e46 0xb461688016863b 0x5a166c2cd002d 0x1c8400b45b98d52) (w 0xb0e16180168baf 0x5a167c2cf002d 0xc6400b42d385a6 0xc8619080168633)) (q (w 0x5a2f1c6d3002d 0x1c4400b45e58e32 0x17a639580168bcf 0x5a2f5c715002d) (w 0x1c7400b45ed8dfa 0x184633680168c0f 0x5a30cc6e9002d 0x5419240178ca2)))))) (q (q (q (q (q (w 0x186e3568324802b 0xc92005c00b0649 0x1b0c30d40118022 0x164e3618592864b) (w 0x175a2dcc1490b71 0x1aac16145d78d82 0xb4e0ac82d28587 0x101a2dbc1510b6d)) (q (w 0x5442ca440782a2 0x16d60a885b48b2b 0x17922f1c69f0bc5 0x1ac42f345e58d72) (w 0x17a636585e88bcf 0x17b22f5c6b50bd5 0x1af430345ed8d4e 0x184633186108c0f))) (q (q (w 0x5a30cc6a30c31 0x69c13f40178c92 0x186e0b18894834f 0x1876120823f1009) (w 0x2c00880150e4d 0x224c12d461f8eb6 0x18cc316852b0be6 0x18860b1845b09da)) (q (w 0x188e0d084c10865 0x1904312c58b04ed 0x18de17686f08c57 0xe641be82ef0a31) (w 0x11cc3784649872a 0x19b640484948ca3 0x1aa62bd85f50821 0x58c310825b092e)))) (q (q (q (w 0x8d447746ad88b6 0x1b0e16082bb0462 0x1886310849b0d59 0x134421b84710a05) (w 0xb413146ad895a 0x78e0f182490da7 0xaec450821303ce 0x4ca374c8fb0582)) (q (w 0x200a37ec26b0056 0x1f32388c37906ee 0x1c5627d84f703f6 0x201228dc5290a35) (w 0x992294c18b0322 0x79a0f1c24903c6 0x1462118c2350462 0x63c487471981aa))) (q (q (w 0x1c8612488f08e3b 0x1c8e0a6814b036d 0x92c1c080f5015d 0x196a057c0c7023e) (w 0x1cae363875b0462 0x193c38486a70461 0x35412282768f9b 0x202615582829007)) (q (w 0x1a64261824701f6 0xaac34748938e16 0x23262388492912b 0x6f2477c18f0851) (w 0x1014469492f80d2 0x1a416d830e9263 0x24d60c682789267 0x22404dc07f0135))))) (q (q (q (q (w 0x54420886b6926f 0x36438c49398296 0x24ee22d840e8e33 0x88c160493d8e52) (w 0xb2c49e8716927f 0x134c43e493d858a 0xa6e2c6829a9283 0x13aa2c6c29d0579)) (q (w 0x135c2774943889e 0x207e22d881e928b 0x251e07a80f90e4d 0x252610382090a05) (w 0x252e16482c5070d 0x10424a6c01f0829 0x127c214494f889a 0x250e224894292a3))) (q (q (w 0x254e0a6814b0371 0x119623282df0be1 0x243a4aac03b0851 0x25524abc209040a) (w 0x101420740398072 0x25360b2894c92ab 0x2566227844b0a01 0x13ca4a9c06912a5)) (q (w 0x11244a7495b88b2 0x119c0f684ec929f 0x257641d84ec88cf 0x2c00a80110bc9) (w 0x59402e81bc92bf 0x258e29e810492c3 0xe7a4b2c85d0379 0x1134207496781a6)))) (q (q (q (w 0x136c28149698892 0x2c00885ea92d7 0x14124b6c741002a 0xddc1c3496f8c82) (w 0x25ce150856e92e3 0x25d640d881d0301 0x9d44bbc58b0c09 0x1eee3dd855c92f3)) (q (w 0x98a4bdc85d0211 0x103a4bec15702a6 0x239432b497f8eda 0x1de413b46578e96) (w 0x10b410d81ac9303 0x1b4c13249838866 0x243c0d9848e8da7 0xb424c2c60f0822))) (q (q (w 0xd5c24143818702 0x252e4a5870e930f 0x262616382c50611 0x132a147c28f09c1) (w 0x9fa4c5c4bb075a 0x134c3cb498d81a6 0x874049479788e6 0x18e210ec141027e)) (q (w 0x134c442498f8ba6 0x142c265488588e6 0x116c26987e49323 0x264e28788fa8fcb) (w 0x4524cac4bd1321 0xbb4486499781e2 0x266e30089309333 0x1f8e07887e30745)))))))) (q (q (q (q (q (q (q (w 0xb0415d87dd09e9 0x45402081188fbb 0x10e42048418933b 0x12f44908928933f) (w 0x1340d74921848e 0x268e05e83889343 0x12e44d2c4390991 0xba41a585ac934f)) (q (w 0xd2e3c8877508f2 0xb022d6c7a50849 0x1e9421449a98462 0x18d631a848c9357) (w 0x26b620282db0fad 0x24024d7c0651331 0x1f8444d49b180ca 0xa943e7489b8eea))) (q (q (w 0x167c18649b39036 0x26de3fe863a936b 0xe2a4dcc8a70a05 0xdd445c49bb91aa) (w 0x1486290838a937b 0xe224dfc4050821 0x9d21dac3b3076a 0xe5a4e0c14d029e)) (q (w 0x8f412e49c381ba 0x258e4b1857c938b 0x10a24e3c51107f5 0x1fe24e4c5870c02) (w 0xb1c4e149cb80ea 0xebc1fd49cd8592 0x5d413549cf8a16 0x274e02a830a93a3)))) (q (q (q (w 0xe5a4eac3e70d11 0xb0a4ebc2c9058e 0x5124ecc0150016 0x185a4edc3ff06b2) (w 0xb1440a49dd89a6 0xb1c47748158596 0x18942e849df8596 0xb2426886168c4b)) (q (w 0x142c3f449e18596 0xaec10987148fd3 0x1c7c35583d70582 0xffa4f1c7250a1a) (w 0x14ac2fc49e586de 0x27a61d7811493cf 0x131a4bfc97f0b91 0x21ec16144c78972))) (q (q (w 0x1a2409c89e90156 0x144426540ab875e 0x169c4c44139875e 0x11cc4c4c4250c06) (w 0xb1c28883ff06ce 0x1c6c05583af0596 0x133a055c1390972 0x10924f5c3af0a22)) (q (w 0x88c2c649ed914e 0x11cc4f688a493df 0x27b626982cb058e 0x174a055c0ab0e49) (w 0x173c25149f1847a 0x47c48582c293e7 0x8ec11e80b10dce 0x1db42e9838b127a))))) (q (q (q (q (w 0x270c34485c90f4e 0xb1c1d487130e1e 0x134c16582c50592 0x16b44eb490b8e52) (w 0x1c4c38d80dd08e6 0xb1c26587c50972 0x242e48585110596 0x19aa4fac439098d)) (q (w 0x1c944f180ab1216 0x2f43d040ab8df6 0xea4389870f139a 0xe82485c2c50592) (w 0x24f24f1c39d009e 0x1f844ef871b0872 0xc2c2d0859f0eda 0x1bec16282c700d2))) (q (q (w 0x24f43f585ee93ef 0x10fc21e87170e36 0x1fae16389f70da2 0x3bc1cf8045022d) (w 0x1fac33589d5075a 0x9a437347eb8156 0x1db408388150162 0xc2c2d485a10a7e)) (q (w 0x34c077866b00d2 0x602134c2c5058e 0x3e4134812703b6 0x344f1839f096a) (w 0x275438b86d1000e 0xea405582fd0976 0x278a006c439087a 0xea400683bd0776)))) (q (q (q (w 0xe7a006c4bb0156 0x12ec4c8412785f6 0xeb4292866a84d3 0x277c30185a704d2) (w 0x9a616282c70da2 0x1b9c47584c51321 0xb14164838b017a 0xeb44c843bb8b82)) (q (w 0x266c25d83bb0cd6 0x9a421f8717058e 0x1fac387800d0e36 0x12ec264400d8df6) (w 0xeee25d84cc84d3 0xe9a006c00d0752 0x1dbc24643bd81f2 0x1ddc4e144c5881e))) (q (q (w 0x12e426547178616 0x19aa3bbc5110edf 0x21623f5c3af1216 0x1e9c2e9838b0476) (w 0xebc33589cd0b92 0x134c16582c50592 0x1c3c38987eb0dce 0x242c47586e68fd7)) (q (w 0x1e9c39482c50592 0xebc33589cd0b92 0x1fae389870f0fd6 0xb1416480bd0715) (w 0x1ddc28887ea902b 0x234a3f5c6fb001a 0x173430082cb058e 0x234e1d7866b139a)))))) (q (q (q (q (q (w 0x234c288871f113d 0x16ec4f084f6913f 0xb1416480b10716 0x23ae373870f047a) (w 0x27341ec89cf0cd5 0x462485c2c7104e 0x277c33586d100de 0x17343d38601102a)) (q (w 0x234c475890b0b92 0x227c373870f0a22 0x45a44fc71b07ae 0x19ac06986d100de) (w 0x1f844e689d713be 0x234c4a585bb0eea 0xf644f646d18786 0x227c39486d107f6))) (q (q (w 0x1c4c38d88d30a22 0x1bec055800d0fd6 0x2ae03781d0801b 0xada17dc2fb074d) (w 0x3439246d18f32 0x1ca648184fa801b 0xe2c1e180b1025d 0x1c3c16282c91296)) (q (w 0x1fae00889d88e1f 0x1faa44fc3e90d11 0x3bc09347eb8e3e 0x234e100846e824f) (w 0x13da475c3e30d11 0x144420049038a1e 0xf541fc490b87aa 0x242e4858724927b)))) (q (q (q (w 0xffc475889f0fd5 0xf3c1e047eb9216 0x1c9428887ea8783 0x227e21e84cc8fd7) (w 0x11cc16582c71311 0x1c9426584b90e36 0x1c9428887eb06ce 0x1e9c006870e8fd7)) (q (w 0xb1c16489c30b92 0x19ac37d83a90e26 0x3639287eb075e 0x73a37dc853020d) (w 0xdfc1d0470f8346 0x1fae0d081ce86ff 0x442475c4bd0999 0x130c144490b8162))) (q (q (w 0x103c1e1895a9297 0x262612b85d292b7 0x246a4cdc0510601 0x1c9400689cd875e) (w 0x27560d08284939f 0x130c02180450fc5 0x5d406282668fc7 0x496092829493af)) (q (w 0x9e24ecc24710b1 0x542f349df8f16 0x278639a80110016 0xe7c1d082fd0701) (w 0x2040964381897e 0x924131412d87aa 0x8bc3dc43a182ea 0x278e26082808f73))))) (q (q (q (q (w 0x10bc21884bf05fd 0xbb40da830a8863 0xa843e149ed922a 0xc40bf49f7853e) (w 0x10a410681968063 0x10243114197884a 0x2dc05f851e93f3 0x4400a861093f7)) (q (w 0x72233cc6790016 0x972016c02d0046 0xa64277461d8c3a 0xbe41b083a693fb) (w 0x10ec4fc40938126 0x38449a816a86c3 0x15bc2b5851d0aa6 0x22461ba889093f3))) (q (q (w 0x2a42dc80f70cfd 0x16e640e824704ca 0x19fa40ec5270d6d 0x16e62dc89290556) (w 0x5440a682ed0851 0x280647b86ba93ff 0x5440a582db0825 0x1b12502c6b71407)) (q (w 0x8ac39145b98b72 0x143c3618647140f 0x45a504c6bf0292 0x32c47d47e38fc6) (w 0x13d247dc1490a1e 0x205a505c3d308da 0xaec1ba829d05da 0x1acc35d80dd0d5e)))) (q (q (q (w 0x53426484bb0972 0x19842dc86a5029e 0x205e362850f11f6 0x1f1435980dd04f1) (w 0x1a40dc855d0ef2 0x1a940a5814f029a 0x143c47d86610b72 0xdd43574a0d8d8a)) (q (w 0x180c2e789c3141f 0x1aec359891505da 0x10fc21e87c50d6e 0x1b1440b8a0d0d3a) (w 0x53447d86610a1e 0xe5240bc5b90d4a 0x161428148299052 0x1c8e2af872291f7))) (q (q (w 0x207219cc33905c9 0x185a40ec14b087e 0x28360a8814f141e 0x116c50685ef0821) (w 0x1aba506c1510296 0x12e406e86bb137a 0x5344f584c90cc2 0x239433f4a0f8a22)) (q (w 0x18142b28a070c8e 0x10e434e86bb13fe 0x144435f8149087e 0x1a9445686b3141e) (w 0x134c50645b98b72 0x205c36485b90d6e 0x23da2dcc8ad0d66 0x1b12323c151029a))))))) (q (q (q (q (q (q (w 0x116c49c45b98b72 0xd6c17f48178d6e 0x205a47bc42f06b7 0x9341404a07887e) (w 0x10fc49286b6941b 0x1abc362814b13d6 0x27ac2f78a068297 0x5440a784e70c2e)) (q (w 0x139c40e89ea89cf 0x1b1435783750296 0x88c2e987228297 0x53c28882c109a6) (w 0x1b14357837502a2 0x133a0a5c14b0d3a 0x15d443344e7875e 0x53c4ee85b90d42))) (q (q (w 0x52c330837502a2 0x804236414b8d5e 0x10ec47b4723867a 0x68426083610812) (w 0x1aec21c8a0486c3 0x185c2fe85ef0c8e 0x5440a784d10ba6 0x18142b28a088c8f)) (q (w 0x10fc35d869d13fe 0x1b140a586c90872 0x24e43ea882c903b 0x11641ba881d0d6e) (w 0x191c27b84f50786 0x1b141ba84bd0992 0x20b240ec14b0d92 0x280c2fb87d90f62)))) (q (q (q (w 0x270427e8826924b 0x180c2c585d30b9e 0xbb44ff86050bfa 0x249435b84390d76) (w 0x1b143238151029e 0x53e0a586c906ea 0x132425287dd0cfd 0x1b1435f8149029e)) (q (w 0x2074352814b0d92 0x52c36486c50a1a 0xd5420041498d5e 0x53e0fd846c8297) (w 0x1aca1aac9530cc1 0x1a82134c14904d2 0x2802236c5b910ce 0x1f842fa88170872))) (q (q (w 0x5440a685750af6 0x1abc21f8a04829b 0x544288826882a3 0xd520a8c57b0bea) (w 0x158c0a486b3075a 0x9a60a8869d0af6 0x9a40a483bb0d65 0x1acc4c5835484d3)) (q (w 0x1a742bd85630292 0x534364415182a2 0x53613481510a1a 0x14440a4898b0d65) (w 0x52423686608293 0x1ca20a4c14d0d5e 0x524362414d87a6 0x5464e7866a8293))))) (q (q (q (q (w 0x16d2134c2cb080d 0xb2c2db43558596 0xb2e16585948777 0x542203c33d11a5) (w 0xf1c232446d902a 0x165635c865688cb 0x24a2dac50f0d85 0x12943564093897e)) (q (w 0xd2e1ee834a8b6f 0xd2a2dcc24b13ad 0x1a4400434b86d2 0x195e4c4838a8c8f) (w 0x13ec330c7230265 0x28c01c88048cd7 0x97c12d82070516 0x14ac4098279036e))) (q (q (w 0x63c11e858b0aca 0x7b412d467f8292 0x1594295867f036e 0x6da33fc18f047a) (w 0x63c4ab820f0f76 0x28c28e469d8e3a 0x104c13c801f0072 0x1f443b6877904be)) (q (w 0x3411e855f0aba 0x63c0b1840504da 0x1eac33f401f8292 0x9b4006823d0a56) (w 0x17e418284128147 0x7c0dc80a38146 0x10140c784290ade 0x112c0b1823d0d3a)))) (q (q (q (w 0x28a00fc1490e3a 0x10a40dc871d0896 0xd52051c405031e 0x83c145856b118a) (w 0x13ac3b3850103ea 0x174c2d9863f1286 0x1da42e485cf0efe 0x3412280df014a)) (q (w 0x2960a4837504da 0x7d4107828b0ad5 0x250c27587670a02 0x17242e7877f0c7e) (w 0x144c17780e1072e 0x9b400685330a6a 0xa2c4b9444b8292 0x250c275876703ea))) (q (q (w 0x17242e7877f0c7e 0x7d42b545358292 0x18e4313895909d6 0xa2c15085d30c2e) (w 0x3022d9c14904e2 0x141431c85d304aa 0xe4c17683bb0b66 0x146428e851f0a6a)) (q (w 0x9b400680e101ba 0xee212ac1490896 0xa2c23c85ab0236 0x150c4a187670a02) (w 0x172c29a877f0c7e 0x9543b485c90b9e 0xdd4136800d014a 0x29616b82dd05b6)))))) (q (q (q (q (q (w 0x147c12ac3bb0c2d 0xbbc17680df04e2 0x1e441c983950ece 0x524136800d0eea) (w 0x13bc05283888773 0xb741dc86270b76 0xeea052c37505b6 0x7d4251857108b6)) (q (w 0xbb4138828b0542 0x1d9c4ac84eb09de 0x1e443188393072a 0xe1c2dd87d90eea) (w 0x2960a48375014a 0xe1a1dcc16904bd 0xdd416d844b9156 0x64402b81b88a6b))) (q (q (w 0x13741e884f68323 0x1de43ba89de87a3 0x41c3c389c28b67 0x172e06e806905da) (w 0x19fe12f89e70825 0x1a7608287870ed1 0x109a350c0dd119d 0xbb421246a59022)) (q (w 0x41a356c405084b 0x1d2c4af46af81ba 0x19ae1eb866a8d67 0xe5a35bc0d70729) (w 0x117420746bb85da 0x9e222ec49d05b2 0xe1a35fc91512ee 0x1dfc3d383c70662)))) (q (q (q (w 0x144c29980c08d8b 0x7ac0b640c18292 0x39406281148a67 0x52e0a583fa818b) (w 0x37406f80e10181 0x13e61eb84f88d93 0x1c760208045073d 0x1c8e26c83db0a01)) (q (w 0x5241ed83dd0f85 0x1dc611f87708e53 0x1eae1b8836f0015 0x2312196c1490659) (w 0x52429447bb8292 0x144e0a485128a53 0x1c42002c1490009 0x52428f47118292))) (q (q (w 0x14660a485188a3f 0x15ba28ec1490a39 0x5242b8456f8292 0x15ae0a4856a8ae3) (w 0x14c2297c1490a5d 0x5240ea45318292 0x19260a4864883ab 0x1c623e1c1490f85)) (q (w 0x5244fb47198292 0x18760a4861c8fbb 0x27e2400c14913f5 0x30c39341498292) (w 0x10f421f8746900b 0x133425c87049023 0x324393481591d6 0x156c0cc48178186))))) (q (q (q (q (w 0xbc4214481d8a3a 0x10a63c0828485e3 0x264203bc077022d 0x37434e48678752) (w 0x22ae28f83148d3b 0x1f8413c849f084d 0xa8447d8812918b 0x97a469c19308fe)) (q (w 0x940e5492582c6 0x230c207402583a2 0x3bc38e81129187 0x159c2ec83c88227) (w 0x1c7616b88aa8acf 0xa5249cc4c113a9 0x18ea14ac4ad0966 0x63c28181b70ac2))) (q (q (w 0x107a2b0c4d308e6 0x1d4c2b0815b05ca 0x1154228831b134e 0x1194388838a8ac3) (w 0x111e38f84470f4e 0x149438fc18511b9 0x111c2c185a104ea 0x164c39a803305b6)) (q (w 0x2c422a8453019e 0xb740b28844888f 0x1b7c223873512c2 0x1c243f2847908b6) (w 0x88c0ee843d12ea 0x115c27a875f053a 0xc8c4d386b308a2 0xad4264831f0636)))) (q (q (q (w 0x98c125823b0972 0x9ac065867904d6 0x111e18f831b0646 0x10dc422c3a905fd) (w 0x7740c08007035a 0x12e422a81e108a6 0x10f44ba8447063e 0x77426489a70996)) (q (w 0x9da0eec4b9056a 0x1a5a223c23d01ba 0x1a5e38484538556 0xa742e2858b088e) (w 0xb6c4cf874a91bb 0x2f446e838b05aa 0xc7c18d83af0cf2 0x1d041ba84510646))) (q (q (w 0x77437a87350752 0x77615a84b90996 0x115e228845709e9 0xef239ac1630379) (w 0x7743ad43bd85fa 0x1c240c786be83bb 0x1b7c36987ed0476 0xc8c0be86b302e6)) (q (w 0x334135831f0636 0x3ac07882b28d7f 0x44406986bf12da 0x7940f088f3019a) (w 0x1afe191831f0636 0x164a46ec3af0eb5 0x267408a8265015a 0x1d4c46e86bf0196))))))))) (q (q (q (q (q (q (q (q (w 0x2a408c40ad83ba 0x16040dd46bf822e 0x1b7c0c7881312a7 0x255e1118055038e) (w 0x8f40c7895304ed 0x164c07382b292a7 0x9b44ab81170d7e 0x1d4c14e81e503c2)) (q (w 0x133c05686f503ba 0x1c22159c2b50eb6 0xad43ad82b30f8e 0x1fe22c9c9cb0567) (w 0xbc210495792ae 0x56c0b181190e96 0x255c4a981b700aa 0x63c13b85870ac6))) (q (q (w 0x1c2411e85930dbe 0xacc43d80d308a6 0x1d4c14e84510446 0x2b605686f503ba) (w 0x2b20dbc18f1025 0x134c3c240ad91ba 0x114e23987e48567 0x7743a9829d0446)) (q (w 0x164e15a84570ebe 0x134c23988fb088d 0x1ed425d86f50e82 0x24ac20d84c90e12) (w 0x11440f281e1087e 0x2b433c829d08aa 0x1d4c18d831f0646 0xad422b875f03ba)))) (q (q (q (w 0x7863ad85930e96 0x1bd411d86d30ac1 0x15743bc81b704ea 0x1d7c14e818f112e) (w 0x78436f869708ae 0x19e43ad85930e96 0xad40ee8753015a 0xc8c18f831b0446)) (q (w 0x77605e8106815b 0x1d6a0f0c53f020d 0x2b415d41e58a22 0xc6e23087c2815b) (w 0x1092056c1e50159 0x7d400f41e5893e 0x8f40db825b053e 0x15743f087790fa2))) (q (q (w 0x58c2af876d0822 0x2684141401f880a 0x158c497431f8502 0x144415d43238af6) (w 0x114606e85b28823 0x132a22ac0630375 0x12e409c4457875e 0x106c01884188273)) (q (w 0x15861aa85d28063 0xe522c9c0c90221 0x12c0a245b381be 0x4c4014812e8d2f) (w 0x1bd62a9856a8dbf 0x1c2626a83c509d5 0x162c3f0895104e9 0x1d2e25582628e83))))) (q (q (q (q (w 0xb023a9c29d1319 0x6cc21340ad815a 0x6ce3b685ff137e 0x18bc3f085f31309) (w 0x1d7e20286270c5a 0x24c2056c5110159 0x3744de478585da 0x163415947b5831e)) (q (w 0xc222c6c6010c7a 0x18aa3f2c40f1086 0x20b2315c7890f16 0x22923c4c4eb105e) (w 0x21ec1c0478b8ff6 0x17fc21247fb81d6 0x22943c5863b093a 0xc02421c2ed08e6))) (q (q (w 0xb6c1c5404b8096 0x23ee38c856a91bb 0x96a4a8c0d50209 0xb9c4154953847e) (w 0x25661e2897092af 0x2d4083495f85b6 0x51a4b8c0d712c3 0x153c0a349738a9a)) (q (w 0xd1c4154975862a 0x14560c7851492ef 0x124a4c2c20b112d 0xc3a4c6c34508f2) (w 0xa2c3b849a180d2 0x15ac0c685188517 0x13541d984ea9383 0x35c06d851e939f)))) (q (q (q (w 0x135c14b84ec93ab 0x15aa4eec7c313af 0x134c45249df88f6 0x15b42ee83ca93ef) (w 0x177617785188797 0x1d6a4fcc5310aad 0xd1c18440ad815a 0x27e40cc4345868a)) (q (w 0x1b161ba86c48eb7 0x13ea4fdc5570331 0x109a4ffc50f07ae 0x11cc4528a01892e) (w 0x164e03a85929407 0xe9a502c0e10a31 0x2fc28c4a07896a 0x15c06d81069413))) (q (q (w 0x283e1ba88dc80af 0x284628f895f0629 0xaac1434a1385de 0x1d5c386869b0982) (w 0x6f4102819a942b 0x18c0de419b8372 0x6e429981ba840b 0xe5c18281068a67)) (q (w 0x285e090813c860b 0xc161ba83050715 0xf7426986c50629 0x32c37e4a1987b6) (w 0xb7417488aa9437 0x287e28782c0943b 0xa94154815503cd 0x28860568283050a)))))) (q (q (q (q (q (w 0x288e227844d0c2d 0xd261a183490919 0x1a44512c2ab0575 0x8f40ae8550944f) (w 0x28441dd455182c6 0x2240294a118a3e 0xbb42d5826880a7 0x8942b545ab85d2)) (q (w 0xf142d74a298452 0xa5c4a94a2b878e 0xb5c1778a1c92a7 0x55c0aa8280943b) (w 0x63c27e8254945b 0x10aa12ac27904ee 0x2b40f344fd831e 0x1e66056879883cf))) (q (q (w 0x201a0d3c0ad034d 0x2b43e74807815a 0x239605688e48f9f 0x1ba2005c0ad0015) (w 0x2b436146e9815a 0x1c5605687148d87 0x42118c0ad0461 0x2b400a4011815a)) (q (w 0x16d605685b4802b 0x26a24d9c0ad1365 0x2b43dc49a9815a 0x1eae05687aa8f73) (w 0x28a2056c0ad0da1 0x90c30b46d18aa6 0x1b263648396945f 0xe5a518c1f302d9)))) (q (q (q (w 0x28d60708a3385de 0x1862517c4d7145d 0x3dc13f4a378016 0xa6e297829a9473) (w 0x1ba24b4c2db12d1 0x542f44a3b92fa 0x1e763ce86ba947b 0x28de00a8011146d)) (q (w 0x1e6451fc7b9056d 0x2c00a85e29483 0xe8426f8a0a9487 0x8bc45087b90e2a) (w 0xa943dc4a0b943e 0x19a2522c2c10576 0x65a523c6e5017a 0x126c12d40398072))) (q (q (w 0x29262b883ba832f 0x28f600580111479 0x292e0ab815304cd 0x1052526c4050825) (w 0x22641424a4f88b6 0x4840f3489982aa 0x294e0ba881a94a3 0x9ac3db816f1441)) (q (w 0xac415781e694ab 0xac60908a3e855f 0x79a51fc0111485 0x82c0cc4a43854a) (w 0x296616e830a94af 0x50252dc1a113c5 0x2902023c143008e 0x1e6402341438242))))) (q (q (q (q (w 0x50c09740478286 0x297615b82331483 0xadc19d8237010d 0x50c3cc8a410256) (w 0x282e2878a0a8677 0x442520c29d0289 0x1e6252fc06f01ce 0x298615d82c10466)) (q (w 0xaa45214a638a1e 0x290e4be8a0a8553 0x147a38ec2dd0e39 0xe2c532c0b50176) (w 0x29a623d850294cf 0x28de1f183e9146d 0x79a0f9c1f304b5 0x123a15cc2af0572))) (q (q (w 0x14645154a6b88f6 0xe1c536c0b7017e 0xeec2e94a6f8716 0x29ce0f8816a94e3) (w 0x29d61ed83dd0e39 0x202e0a9880b0d45 0x3ce07b80f30e4d 0x245635d87a51229)) (q (w 0x10f447bc8f70865 0x29e6460842e94ef 0x1e6c3d2c7a50d75 0x1aea53dc6f10c6e) (w 0x25fe22d840512fe 0x20be416882f1101 0x1bdc522c5111489 0x202e058880b13b2)))) (q (q (q (w 0x181a53ec0f30d31 0x179414081a1135a 0x12f41ba80f7055e 0x229c2154a7f82b6) (w 0x29f2540c4730566 0x91c52a4a7d8eca 0x2a0e0b782a894ab 0x67c142827f0e96)) (q (w 0x29f452a80c70e4e 0x67e12386c70eca 0xaa44908a7f01f9 0x294c0b78247071e) (w 0x33c06380cb1036 0x24a4541881a81fb 0x67c3f6897d01fa 0x87c46040fd9016))) (q (q (w 0x9fc21e87810c46 0x67e25e82850966 0x2912405c5bd1261 0x3f607e86f70d46) (w 0x196a494c43d1045 0x39c3934a5580ca 0xd3c19d4a7d81c6 0x261c21b433b8eca)) (q (w 0xfe40d1874b03ae 0x1d540ad8403008e 0x105420782e707b2 0x17d41cb87690d76) (w 0xe2c2dd85c10eea 0xdd41c783b105b6 0x31c39380cb0162 0xf0c3b286c70676))))))) (q (q (q (q (q (q (w 0x19ec06e845b1072 0xdd419d80b10196 0x1c2c34c84d30d8e 0xdc430f434f81fa) (w 0x212c4e94a7f86de 0x26ae4d589c293a7 0xff2541c3e90c3d 0x1e744164a85866e)) (q (w 0x1b1c505479d86ea 0x9f21a7c34f0ec2 0x16ac0cc85d30b06 0x9f651a83970d76) (w 0x174c31f82b306a9 0x156413e85c90b9e 0x173c182427d89a6 0x16243d3853d0b57))) (q (q (w 0xb2c4fd4a0b8b06 0x44403a87268597 0x16e406589fb94be 0x1a64065833a8b73) (w 0x89c3f34a878d8e 0x134c13e836d08f6 0x9f60368936844f 0x1f9e1a582e91369)) (q (w 0xf1c1e282271455 0x10ec3aa422786ea 0x1f9c11388310d42 0x9f432d836d00ca) (w 0x1c9c14e86990f32 0x134c05880c70476 0x23fc1318765056e 0x1ee40ba81b104d6)))) (q (q (q (w 0x19ec363874d0742 0x3f4385800d150e 0x16e433d4227869e 0x89c06980dd0d32) (w 0xd3c3a680fd0e16 0x98c2588902844f 0x1d843a6817507ae 0x9dc11d826284fb)) (q (w 0x12c623581e68743 0x89e1a7822704f9 0x133213ec0e30bd9 0x32c08c81c50f6e) (w 0x71611388e3075e 0x26421a7c83b1101 0x202c1c545b9875e 0x1214184476585da))) (q (q (w 0xc2c00d80c08f6f 0x37c07085f70b4e 0xbb44d688910826 0x6e16d8375080a) (w 0x173c26989c30cf9 0x24c42fe86030ba6 0xb6c3b240c1880a 0x212c480476586ea)) (q (w 0x1964405c5c100ca 0x1a4c16d88e50716 0x1d941ba86bd0cea 0x89c288826b0162) (w 0x241c1594765838a 0x270c2e7863f0a22 0x1d3c3a3867305da 0x3f41ba87650e06))))) (q (q (q (q (w 0x73a3b2c1c5044e 0x144441141cf830a 0x1d9441dc43d1063 0x36c5194765844e) (w 0x1f6418a838b14ca 0x17bc2fb87750696 0x149c20a83c7078a 0xdd43868669104a)) (q (w 0x19d2412c2db001a 0x299c18a401b8036 0x1dd41a587d9146a 0x17bc2fb83c7078a) (w 0xdd400d8a4f0a4e 0x2524535401b85b6 0x240e532831491c7 0x3f4006883b0035))) (q (q (w 0x1d5a00dc1c5044e 0x19f406e88911076 0x89c07e88250036 0x6e3b2815b038a) (w 0xcee34880b10675 0x1d1a0f0c1e10ba1 0x29a412c8111062 0x1c7424f829f023a)) (q (w 0xe2c2a284250566 0x1e9c50c86010c7e 0x173c1e283dd032a 0x26f42e885c90b9a) (w 0x1aec35084731086 0xdd4269833b104a 0x1c0c3a7867301ba 0x89c07e800d0036)))) (q (q (q (w 0x6e3b28153038a 0x6a053c4b9113d 0x239c3f4401b9486 0x106c0178338838b) (w 0x1444264402f883a 0x10fc4e8802f094e 0xbc133433982ea 0x6a19dc4a70956)) (q (w 0x25aa00dc2270672 0x89e26d8243131e 0x9ac124816f03cd 0x117c18d433984ca) (w 0x230c3f989ba8637 0xdd43788637080a 0x1bdc1d785790dde 0x297c0718618884b))) (q (q (w 0x38e1d789cb13d2 0x18640ad806f0e1d 0x38c05880c30b86 0x109421e86851396) (w 0x1bdc1ba83af08b6 0x6c33385790dde 0x10f44bf86f081c7 0x136e3cc82ba884b)) (q (w 0x231c35d45458466 0x73a387c6f10c6e 0x224448a81cf82b6 0xf5400a476586ea) (w 0x20ec37847f3879e 0x1b9406e84250eca 0xdd437b86f901fa 0x20ec38744258036)))))) (q (q (q (q (q (w 0x38c06e842500aa 0x1bbc2bc80fd0dca 0xdd400d86f70df2 0x109621f89ea81c7) (w 0x6c37b80e30cce 0x1c3e11189ae81c7 0x1bc447282c10c9a 0x1a8c34285111252)) (q (w 0x38e00d80e30dee 0x220a3b2c8d5070d 0xe1c3b287d9092e 0x16f41c3476588b6) (w 0x1bbc2bc89310786 0x133c252843f09ee 0x1bc41ba83af0b72 0x16f628589290c6e))) (q (q (w 0x29ec1848485081d 0xdd43778579080a 0xff2242c6370de2 0x13cc3428469146e) (w 0xe1c18483c306ce 0x17243d386f70a16 0x199c4e185cd1096 0x1c72279c3750c6e)) (q (w 0x1c8c183836912e2 0x26f42398195091a 0x37416a841908b2 0x132425284a709e6) (w 0x183c31f8485087e 0x173c29f876d1096 0x270c2e885c90b9a 0x18dc2de866701ba)))) (q (q (q (w 0xdd428589290de2 0x38c07e86e5001a 0x24a200dc01b0dee 0x256c1c340e38a1a) (w 0x1066472864c81fb 0x231a106c20d0a05 0x201a242ca3505de 0xb5c1e544f385ca)) (q (w 0x15e61eb83fa8797 0x173c300863f0a11 0xf7423e83930b9a 0xcec26445bd85e6) (w 0x9da326c43f02ea 0x17342c5860103ca 0x1e620f2c6bb0ba2 0x1c8e27a82bb08d6))) (q (q (w 0x22442e487a70cad 0x101416d83750d76 0xe2c12b84128caf 0x95e3d3876d0ba6) (w 0xd2417780b71421 0x183c1cb838b081e 0x18bc3ba87ad0be6 0x195c0b486270c5a)) (q (w 0xf1c16d87ef10fa 0x104e1ba845b09e2 0x182c1cb83491425 0x17dc3b687750fb2) (w 0x103c05b80bf0bde 0xf1c20984971376 0x116c1ba82db09e2 0x13c602c81068827))))) (q (q (q (q (w 0xc520cfc1a1033d 0x282c22347ef93aa 0xfd443a482581ba 0x19ec418c11513f6) (w 0xc12441c0b1017a 0x15f43ba853d0fb2 0x22463b983058aea 0x41a44fc1a114ed)) (q (w 0x129c20e48c78a72 0x9f6073827c91ab 0x218a487c9b9121d 0x12161778485006a) (w 0x20c248ac18504f1 0x1a642c987c9100a 0x140a3e4c511122e 0x1b1431f82930fba))) (q (q (w 0x173c1ee83db0c4e 0x210c176889b0b92 0x134c1ba84730d76 0x297409b812e8d8b) (w 0x3244e583f5026f 0x201634c8a7d0d8e 0x1e4421582730a05 0x1c741c585bb0fc2)) (q (w 0x1b141ee83db01be 0xdd4239884305da 0x8cc023491789a6 0x1d3416d85c2808f) (w 0x724055815b0876 0x245c3aa81a3008e 0xcc037811707e6 0x220c41880c30e4e)))) (q (q (q (w 0x1c2c34c88050b26 0x54400d83750d8e 0x4da023c7c90202 0xb6c3b280ab8786) (w 0x1444023413786ea 0x242c4e985c0808f 0x38438e891714de 0x1b141ee83db01be)) (q (w 0x5441ba884305da 0x233a2c9c4d30202 0x1faa055c0d30156 0x5dc05587550876) (w 0x3cc36381370e9a 0xd9c11184928157 0x61430483f9005a 0x22e444d83d90786))) (q (q (w 0x11cc42182ed119e 0x9343dc45c386ea 0x13040d08281005a 0xb636385c30eaa) (w 0x11cc176889b1369 0x170c1b087548b87 0x154039865b06da 0xb409b80ab0e9a)) (q (w 0xe3c07b82ab01e6 0xb626986c701a6 0x10ec13c81cf0f79 0x2f43a68a0b060a) (w 0x1c0684073847a 0x14e2055c0a901fe 0xa64083857114e2 0x1dcc02a829f0542)))))))) (q (q (q (q (q (q (q (w 0x282c1828073088e 0x1b143aa80ab026e 0xdd4016870b047a 0x1b1c39280d304a2) (w 0xe3c1d8867b017a 0x11c34c801b09a6 0xd2c3ee8446805b 0x16ec1e383c50b16)) (q (w 0x1f0a055c2990b8a 0xb207fc3c7078a 0x2ac1c5402d8a22 0x116c16d84131072) (w 0x2ae26980bd06ea 0xeec02a85d3118d 0xa640ad8571039a 0x1ef414f82a1030a))) (q (q (w 0x10ec22382790ee6 0x2ac3a68a0b060a 0x2f41ba86c50eaa 0x6c11e84d30e4a) (w 0x73621f84cc826f 0x1d540a083d91085 0xaac49181a10562 0x73e26986c70d32)) (q (w 0xfa401f84830861 0x10ec0a0813d0382 0x1d340a1829500e6 0x1ee411782b50eaa) (w 0x1a6436280ab0466 0x73c38580dd026e 0x19ec36387250036 0xb6023802d0a22)))) (q (q (q (w 0xb601685110ec1 0x15ba01fc2db0ec9 0x125c2d640478a9a 0x1ce42182ed0ec6) (w 0x2ae3dc82b51419 0x195c3ce84e5081d 0x17243b6840505b6 0x1a6209bc3750d76)) (q (w 0x4f636382c10a8a 0x12f444f4143805a 0x37405e88908383 0xa5621f892a839f) (w 0xbb435687b71375 0x212c4948757080a 0xe2c2dd85c10fc2 0xdd414a874f124e))) (q (q (w 0xd8621f84c88563 0x115a209c6bd1489 0x198c5224431897a 0x298434944578862) (w 0x151649486bd099b 0x45c05880551225 0x3022a6c3af13d2 0x19a411e82ed06ea)) (q (w 0xb6c22b83750a9a 0x151409b80d305da 0x3060a1802d0036 0x26ea09bc9290825) (w 0xdd416d840508b6 0x111c3434413817a 0x115e15d829d054e 0x162c22b87b90581))))) (q (q (q (q (w 0x12e453b44578b8a 0x5540ac86bd0a8b 0x104c09b8457001e 0xdd41c782db0716) (w 0x30405e8143005a 0x1ae452240c18036 0x164a22bc2950827 0x1c0c33986c501a6)) (q (w 0x54400d843f1022 0x286430584928b27 0x245c40082230c86 0x1b1407082c111ca) (w 0x19d4239865f1086 0x24a44f586630cd2 0x30422b81510b26 0x134c00d802d0286))) (q (q (w 0x164e21f84ce88af 0x282c2d6c90704ed 0x1c0c2e1c23d01ba 0x193a209c0bd0826) (w 0x1a1c47282c10e1e 0x24a42e186a70e0a 0x50c0168413052a 0x6c22b80bd0182)) (q (w 0x34c2e786ba8183 0xbb43c2854d0c06 0x10fc3ab874f124e 0x19f41ba89eb087a) (w 0x111a209c0c10286 0xac43868457920e 0xac605e85c50b16 0x3740ad8305108d)))) (q (q (q (w 0x132438688d5047a 0xb54493843f052a 0xb41ba82b10716 0x104c05e80c10286) (w 0x210a016c50f0036 0xe22060c3db09b2 0x1da20a1c38b0796 0x1bd40b542b18c4a)) (q (w 0xdac02f87ee82d7 0x170442583090616 0x35c1ba871d0716 0x104e31c85048797) (w 0x13661e683d30c3d 0x218a282c3d707f9 0x4f20cac19505ea 0xe441e5413d805a))) (q (q (w 0xebc1ff43cb81b6 0x1ce23980728a9b 0x13443d3876d01f9 0xdd435d86570b92) (w 0x3f22e1c40505b6 0x1e9c3b6825709a2 0x17f42ad803881fb 0x3f406b80db0a3a)) (q (w 0xb6c20285c302d2 0xbb405e8375135a 0xb0426f87b88073 0x3f601686630fd2) (w 0x16e40b4c4a50fd1 0x22ca07ec0fd04af 0x115a2adc0bd0f62 0x37405e802d1416)))))) (q (q (q (q (q (w 0x1a4222bc0fd0036 0x1ae22e1c687052a 0x170a14ac6a7052a 0x170e0d886890072) (w 0x6c435580390529 0x6c22b85c314c2 0x1c1201cc02d01fa 0x115c01c8929026e)) (q (w 0x5842a84039805a 0x4de070819481fb 0xb0415d82130e29 0xa5633183d7032b) (w 0x115e0b182db0f5d 0x218a2a8c7990281 0x1c122e1c18d05de 0x180e2648823097a))) (q (q (w 0xa52312c2d50895 0x22843cc425784ae 0x227214aca1f0576 0x22840f384df0492) (w 0xd6c4c1465792fa 0x95e286825686b7 0xe2c0da840d0db1 0x14ac3d381070f7a)) (q (w 0x17242e784a30a7e 0x1da441484d10ba2 0xdd406e823d0ab6 0x8c415e440d817a) (w 0x1a262868a3a857b 0x1a9e22b849f0fad 0x1c0c2df86ad82c6 0x2f41ba840d0b7f)))) (q (q (q (w 0x1c3e05e88248d8b 0x8f405e837508ad 0x14dc2b8825488af 0x1a43de810702ba) (w 0x115c505830504ab 0x8f4387829f0542 0x16fc05e837501ba 0x27e22b8c0bd06ea)) (q (w 0xa7c150819902ce 0x14ac22382790f7a 0xe2c24285c50b16 0x37405e837505b6) (w 0x6d40834199847a 0x20a42e887bd0a7e 0x37411e8769060a 0x1da20dac0bd06ea))) (q (q (w 0x614454448583c2 0x158c1c981b905ce 0x16fe2ba857b0eea 0x66c0de85591451) (w 0x28a423884908337 0x13ec28c842d08b2 0xf0c16e82e70606 0x18543c7838b0726)) (q (w 0x15742b287a70eea 0x211c11f819b0abe 0x102421183750b7e 0x121406b80db036a) (w 0x1f2a0cdc0bd00d2 0x1c2dd89830eea 0x203c16a82e50716 0x10240cd815b083a))))) (q (q (q (q (w 0x3405e83750d8a 0xa8412a419b8a1a 0x1c3c5058305053e 0x2f41ba80dd047a) (w 0x10b410d898684ab 0xf0c17383fd1152 0x1e9c3ba878f072e 0xdd408385390a6e)) (q (w 0xf2c181c409017a 0xf741ed857100d2 0x2f4286819b07b2 0x15c4362419b801a) (w 0x66e286819b0872 0xd415082cb0945 0xac420584d10b9e 0x156c3b484851052))) (q (q (w 0x37405e8375081a 0x7c40b54035847a 0x1ef402f829f0542 0xc1421c8303088e) (w 0x73c0cc86d91416 0x1b3c06e803507b2 0x108c05e850d0336 0x58c16d86a6806b)) (q (w 0xdd4512869102d7 0x11b40a14199817a 0x202c1c541438f4e 0x1b642da82db0c96) (w 0x132421c81990d3e 0x2f42868375006a 0x66612a81b4806b 0x6f4423823f1451)))) (q (q (q (w 0x1aea0cdc5650a56 0xa2c29441b583c2 0x11cc0ae842b0a12 0x14ac0cd86010c7e) (w 0xe4c2e885cd0b9e 0xbb448982dd0a32 0x1a40da80d701b6 0x29d41ba80bd001a)) (q (w 0x6d406d80d71226 0x66438282ed00d2 0xd405e837502d6 0xa7415e419b801a) (w 0x13dc223864b09be 0x6d41e18a0b00ca 0x1a7c36780dd0d42 0x14341ba819b0db6))) (q (q (w 0x41a0cdc035017a 0x289434941cf92ca 0xa74239850883c3 0x173c300863f0576) (w 0x78417683930b9a 0x50c29c41e186ea 0x1a42718375020e 0x50e1ed83dd017a)) (q (w 0x244c12ac2c50e39 0x50c06d80d70722 0x1a40f083dd07b6 0x66c01a80bd06ea) (w 0x289434140358a1a 0xd6286819b006a 0x14340a1c0b10cd5 0x22f20cdc50d134a))))))) (q (q (q (q (q (q (w 0x1b9406e80690df6 0x14342058a3b0816 0x124520827a83c3 0x22a44c18185009a) (w 0x1de43ba839705ce 0x41c34283d90a6e 0x1a421c8409090a 0xdd437286ef01ba)) (q (w 0x132421c86e8809b 0x66c0f0804d12fa 0x1ed4372404d8a1a 0x66e05881c50de2) (w 0x1b920dac0690369 0x195a0e2c6f10b96 0x78650f82bb055a 0x78434987b50d0d))) (q (q (w 0x7144be84c90dd2 0x14341ba804d0336 0x784341404d806a 0x1b3434f84c90dd2) (w 0x13601a850d009a 0x27fa0cdca250d09 0x66c40d8689082e 0xd4026850d0992)) (q (w 0x66201ac2570072 0x5a401a403988ae 0x14ac2fa861a806b 0x20fa026c5c50b82) (w 0xb6c4dd402b8056 0x1b740da87508333 0x1d241b0819b8872 0x11241ba84c90332)))) (q (q (q (w 0x19dc05e850d089a 0x289434a41b58b72 0x19dc28680dd0e0e 0xf5c47441c58b72) (w 0x19340cd41e18162 0x13240f081990e92 0x1434226844906ea 0x6660e285b90cee)) (q (w 0x7140cc81b50de5 0x41a01ac169006a 0x1e6434c41698aee 0x66e04781e68333) (w 0x1ba437b814302d5 0x1b8436383750816 0x18920b5c035027a 0x107c033836d0786))) (q (q (w 0x11ac0fb865b0e2a 0xb0426d88e50426 0xdd434c86c70576 0x102409e86e10e9a) (w 0xd43aa816b0e9a 0x9344f1416b8a1e 0x1f6c3dc81d0836b 0xd43ac816a838b)) (q (w 0x158c30080a282d7 0x280a0f0c1630b0e 0x1e4450142138c82 0x1b1c0cc42578fc2) (w 0xb54210874c8333 0xdb41e1844b0a6a 0x7ec39584fb00ce 0x11140cc81db03ee))))) (q (q (q (q (w 0x108c1ba82bb0582 0x4f437041998362 0xd43ac816b0332 0x29e421940358a1e) (w 0x5ae1538720827b 0x6663de8a730ee5 0x28b2145c9f10de5 0xfa44ed42ad8556)) (q (w 0xaf626084288563 0x4cc09180850c3d 0x7840db4085825e 0x46e2a0811a83c3) (w 0x12c2162c8d1137d 0x1c1ad42cb89be 0x13dc16584fa8607 0x4761db811c8597))) (q (q (w 0xda41a584791199 0x96e0ae825a860b 0x1c9a1adc8170265 0x3842e143b780d6) (w 0x103625d88668797 0x1c4213ec0e904f9 0x55c44c44178592 0xce652583388853)) (q (w 0x287222bc3e70ff5 0x112418d446b858e 0x29626980a48637 0x1f9a236c50f0dd1) (w 0xa7c113448586d2 0x28e0b180a2844f 0x21d222bc3ab08ad 0x1a435744918186)))) (q (q (q (w 0xdac03088aa8963 0x136e1ed825489a3 0x53e27a814f0581 0x123a26fc3e31505) (w 0x22c15c41f583ea 0x1d042dd408b855e 0x134418544f58b8a 0x58412f44d18612)) (q (w 0x26ac24f88628a13 0x63c45b454181ba 0xac27c455985da 0xae1eb86610266) (w 0x97a27cc4ad09ed 0x156e12080d712c6 0x21222b8c4dd09ed 0x289432f45b58872))) (q (q (w 0x4d43d5809c8b7f 0x2340a2409d8246 0xf4c4f0413587d2 0x143c0ca45c3879a) (w 0x7040278622832b 0xdac24641c1887a 0xb4c16786228b97 0x27603e809c8b9f)) (q (w 0x16ba2e8c24104b9 0xe54324837b08ba 0xab615684288c37 0x25ba214c23f04b9) (w 0xb241c946578b16 0x298434642c7858e 0x58c0ae81488593 0xe4e1eb81948293)))))) (q (q (q (q (q (w 0x19ae01a86618d62 0x9b4006823d0291 0xf6c1bd83948293 0x124c23189de8d4f) (w 0x16bc514836b092a 0x16ce1be85b288c7 0x1abe15081871025 0x16ca1afc35f07f1)) (q (w 0x38449a45b389fe 0x1ba615481a68d8b 0x1bee0de87f704c1 0x1a32388c3f30289) (w 0x116445a471594c6 0x4142bb89c48e3b 0x1d0643c830c8e43 0x218c13c849d1391))) (q (q (w 0x1da648a84328ecb 0x3742a084a10ec9 0x15023d5c18f0a83 0x12c22a0c18f05da) (w 0x1f7413b47b190d6 0x210c24c80728f6b 0x95e0c7825680e7 0x11123dbc97d0d45)) (q (w 0x56c20f84210812 0x12540de82d508b2 0x1f2611580670fa6 0x186a2a4c5190a91) (w 0x37c502461b85d2 0xb9c1c887688f97 0x71415281b48ed3 0x7161768524836b)))) (q (q (q (w 0x10aa152c37d0d6d 0x1ade3f0889b04e6 0xe62102c22b0409 0x14bc2b9461b8c36) (w 0x19fc25087d68fa7 0x255233fc16305b6 0x1f5616d88dd0faa 0x271a3ebc3a91329)) (q (w 0x1db44a747db8786 0x1fa61b983a68fcf 0x9e23f5c1871381 0x2cc05c87eb0e32) (w 0x64c48747ef847a 0x1440d647f78542 0x23c2028c42f085a 0x16aa0d6c4a50956))) (q (q (w 0x1eba255c53d0fb2 0xfea2d5c16105ba 0xb6c45d43cd879a 0x1bac01a86ec8f5f) (w 0x1ad401a86b08ff7 0x202e16d88c2900b 0x203e012807903a1 0xaea408c2db12a9)) (q (w 0x249240dc8950a1e 0xd440d46a98d52 0xf9c34c481b8cc2 0x20a636383929047) (w 0x21a3ebc81b0fae 0xa6098812f0052 0x4be4b6803513c1 0x187a40dc0350e85))))) (q (q (q (q (w 0xf840a5898b029a 0xf5c28783ab07f6 0x20fe1b889e09063 0xf32421c3e513c9) (w 0xf9c2bc43cd87c2 0x20442e3876287c3 0x6cc31d457986ea 0x27dc23988850c72)) (q (w 0x96a0d9c45b080a 0xb441ce425b8532 0xd437f439d859e 0xdb43e445c78e02) (w 0x107621c841c8f93 0x21ec13f80430bcd 0x20241558117049e 0x22241d7868d097a))) (q (q (w 0xaec4d982c0849f 0x212642e88969013 0x217633f849d11b9 0x2012192c3cf0649) (w 0x10fc35c4805881a 0x219e1b8893c8d73 0x23da192c3d50649 0x21ae0ac8155001e)) (q (w 0x28222efc5df07bd 0xde41c44875816e 0x15741ec825690f3 0x88c04c81bb028a) (w 0x178c0c78055056e 0x198c08b800f00ee 0x17aa03bc0090026 0x240078013115a)))) (q (q (q (w 0x24009800f0e4e 0x95e4f586628133 0xdd411e82ed10c5 0xa7427a4883831e) (w 0x1464515838900ee 0x45c058807b0b56 0x1b0435589e9075e 0x8f409b80350d96)) (q (w 0x34c06f818f06ea 0x1a0435885e31106 0x3c00482ed0cc6 0x153203bc0990026) (w 0x15e43f283d906ce 0x1794202845b05b6 0xbb412b843f005a 0x1b0400780090026))) (q (q (w 0x1dc01a86cb0cc6 0x1de36386b10132 0x1a2a03dc3530601 0x12f4510809984fa) (w 0x242f6815703b2 0x4de3318013001e 0x11cc15987531135 0xaac34542578f22)) (q (w 0x9f600780090026 0x17b413e809904fd 0x3c004801300ee 0x1de3db866302aa) (w 0x1b2c300863d13ed 0x1ae434f4099900a 0xe7a13ec4fd0f36 0xf641ee85eb0f2a)))))))))) (q (q (q (q (w 0x15e600780090026 0xbac4f5809904f9 0xd04180857908fa 0x1dc1d78423001e) (w 0x4c39381370cc6 0x223203bc00f0012 0x106c237815902a6 0x2660ac815303b2)) (q (w 0x25aa09bc7d30459 0x2f442e41d9853e 0x11f6150831a84fb 0x15e616b845f0ed5) (w 0x202a340c85b1385 0xea435a86b105da 0x10142218069099e 0x4c2f2842300ee))) (q (q (w 0x1ae60d8800f0012 0x1194083895f1205 0x16a42d0853f0f4e 0x1a8a232c6c10d56) (w 0x41c41080b104ce 0x17c42e085390bea 0xb6c0a98157105a 0x13446e415780d2)) (q (w 0xc544be8a650c32 0x26841b58157078a 0x1c5c17482ef08ca 0x1a41ba85ed01ba) (w 0xea430886b5055a 0x116c36086ab075e 0x1ac416d88050d96 0x132c009800f0012)))) (q (q (w 0x144435c86bd0972 0x179440286cb08b6 0x55e00780090026 0x151405e87d50c0d) (w 0x5541c783750036 0x3c00486c102b2 0x1f142f541598026 0x2014365845b02b2)) (w 0x3c00485110d62 0x1598026 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(5,119860593524869),(6,1491011),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,761166616981053492),(15,10957829906074121445417),(18,1044931881915957381),(20,990904079751528592),(21,1139536062198382740),(22,1157518020081016917),(23,1044961022799282325),(24,71335183677961894102401192),(26,16979255381),(28,32039744336092707045056537),(31,563005484933226578),(35,1301598570319036460),(37,126457663250575),(38,12581165902558564524052),(40,609138438975003871658447847592),(41,59847953106111429574983815),(43,10330568516986596392967),(57,6912983127),(59,10939588632),(61,126457864577158),(66,9150575965739267907732),(69,67102135271651103913197713),(73,571993285661066193087746924678),(76,138554036232355),(77,792728651904958600),(78,5866762756404739637381),(81,108209781791927237838544937),(82,4612109407375734775863),(83,136904701575337),(85,77682560532580239504883874),(86,96768567296159),(87,118209647992979),(96,6912958551),(98,972895729159970963),(113,139104932913321),(121,1116993323573371012),(126,51509734935509093791522631834990166022),(127,2535563671855448907461402672087084),(137,8191327264454321799303),(141,216057927393298),(142,155037515333659),(146,9224227823600260079763),(147,8191327264457945718919),(150,112710277824657),(151,1139530566855147724),(154,932349587141869713),(155,32038674262801896899411984),(156,16711999641),(158,9076843046387410387110),(161,140754468765717),(164,421967749017621098016838501415330152333316),(165,140752254075087),(166,140754468667597),(167,1153060609606844620),(168,548888),(171,136904499814441),(172,1121489226887372825),(180,1391626030229389320),(181,137451504312479),(182,10773348927599370608644),(188,12148121733),(191,810742502202318980),(192,1026915284316102788),(193,1026919682631049348),(200,10920936384940078211079),(202,16980344994),(203,1387176309222187044),(204,6247705145133938837241673724141572),(205,6862963503626974257287),(207,1121523313090568342),(211,1040435979809554582),(214,135802438246559),(215,1035923583082487942),(217,563006585048907817),(218,8560329682331811233928),(219,11437445230550093045801),(224,75264155684703895750516887),(226,12101528030948404568089),(230,1121531562515169449),(231,14508622630532926236950536),(234,1806001728584532012),(236,210014103363639),(238,10330559516384411435016),(240,3800484176835083935785),(241,125356876406952),(242,33249260460539738191224854),(243,102266259734690),(249,11363685274753373192237),(250,1657385140105904173),(258,1333088032106160145),(262,1720442132025958439),(264,140749770711190),(265,1945751858518409254),(267,17181302951),(270,67102983763327300746215558),(272,131401304367238),(275,495449840583925815),(280,102266460979345),(295,136901479833684),(298,32039855016569794759639046),(299,124828343131207704517468230),(301,11363757328498919055401),(308,222108194734179),(318,12544240880417660805145),(319,104465886920854),(323,1107989974220185750),(325,126037158072189611890327607),(327,138555311210687),(328,1108009767241474203),(329,1711436586065240109),(330,1153060604975792287),(333,3910984495093021786156),(338,1540282755445891091),(340,105015642783906),(342,1108003168359571608),(343,860288145685758111),(344,9445705857071007916182),(345,210015110357054),(348,67102135280663800927477910),(350,8781695141205171814550),(353,80273342496835),(354,4058770141607484588068),(355,188022797295683),(356,140748831080532),(357,9445872502353861918882),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(368,11953940565911115702276),(370,13691822212),(376,1612345298024448007),(379,12027736550504854511622),(381,74357129229057803783684231),(383,117661570228358),(384,126457663250566),(385,4990064567963310287404147288637573),(386,5839118384),(394,15053020595190753755202),(396,923326993851793540),(397,37782953658532082238308398),(398,932334193106534532),(399,74357424264358147099312296),(400,986377388634980484),(401,1391638675888308249),(402,14832746659),(406,2535563674877837207445473226784809),(408,14020088513049064480837),(412,99517480640660),(413,1112516666678747300),(418,180326282944580),(420,202317387915335),(421,27716673615),(423,114861087508179586625798212),(424,128452427041132916653998094),(426,218259904036963),(429,1117013664135741574),(431,1076481271717822671),(432,1153058410315161769),(434,71939277558301698171330705),(447,9076798003793396162710),(448,69823657410009289765077124),(457,2072738),(462,609133602681357510002217107588),(463,999917878962077846),(464,11437796567396590739478),(466,3121521),(474,1531276106215890964),(475,9150274191577006022788),(476,11363649242107861958661),(477,224307217989731),(478,74357461301979076927676551),(480,1126021967331868826),(485,3210102794234831904775),(486,1153060607526371543),(488,17181941979),(496,1153060607325036703),(515,16913375373),(518,16980582615),(520,2039998),(521,228706606628926),(523,32039670540121858879045636),(524,9445543702743329701904),(526,9187519006130528878756),(530,136904566972569),(532,1387141674538803220),(536,140754199961753),(538,8781695141206178586793),(547,11437373172956055117849),(549,3394583760616229994504),(552,15237433991081509568537),(553,563006585048645680),(554,10920688686960707051537),(555,1040449722295509145),(558,195719848419405),(561,980559736200540834082450784297),(563,14020088513049668231213),(565,32039855025580842439712786),(566,1139536062198382754),(567,138554371571884),(574,309517956370694817696558039095),(577,16040706222),(578,5839118344),(584,120956950618259),(593,1927607717301207090),(597,15827698275141298602004),(600,10330568524684251570196),(610,4058770140507771895876),(611,1153058409375654104),(614,1153047959786766438),(616,54500497985452321573822414011513323526),(620,139104865722574),(621,262472003526832783400886222854),(623,136354408792223),(624,138555311210682),(627,140754200363161),(632,1261021641035644935),(633,9298203974172413624452),(634,12581143367518601535526),(636,140754468757724),(638,13208364209364596613161),(642,140754468716752),(643,495447641426477104),(644,11363433067675876753413),(649,1751936540138848260),(650,10920936392636995239961),(651,124824616366432827151122451),(652,1787965337157812228),(653,4612100396326377136148),(654,1823994134176776196),(655,1842008532686258180),(656,107606942218116409841975316),(657,1265562078530912276),(658,1477219165248233497),(659,563005484933226532),(660,2150190453584585897409895756611588),(661,3547445),(662,1860016886029533206),(663,1751958533056086060),(664,1769972931565568044),(665,732948758531360015135107252228),(666,3726656681889508229128),(670,3514649),(671,3547417),(672,463918594066292761),(673,3318043),(676,1301576577401798660),(678,1153058408704376985),(679,3350817),(680,8191129076934062063766),(681,3252517),(684,1612345297286389801),(685,26296092093637178211598355),(688,126045163959114853190877234),(689,3481897),(690,3547433),(691,32039965719555534293139522),(692,14499618272979467206722),(693,1783483730447679532),(694,14794766178158820032578),(695,1819512527466643500),(696,140754468700379),(699,2531609),(700,14021056788618216644685),(703,12581062294478367522841),(704,2548009),(706,3137847),(709,3547447),(710,1616933015526547559),(713,1153058409174204585),(714,1153046859603542032),(716,3252549),(721,202865264607240),(722,1481734860644696132),(723,3514697),(725,25692699171557229121929221),(726,1396256625664606230),(727,14610298737421724516418),(728,124826092304153396034289690),(729,12618072893808955547667),(730,139104932913381),(731,14094443002827449352254),(732,139104933036185),(734,463918595878543422),(735,140749770522648),(737,139103053660244),(739,139102583701558),(741,202317522370637),(743,574474000446768720772995268740),(744,1387141674135879699),(745,1878068121400131634),(746,1896082519909613618),(747,80273342496875),(750,14647106646730057334788),(751,32040039506532928642973762),(753,756685010740740136),(754,1026900988382969956),(755,80273342496852),(756,1134987379439861884),(758,819735405523927094),(761,3449189),(762,3481957),(765,2941225),(767,3449191),(768,3481959),(769,1153058409374597174),(771,1035908187637710950),(775,3481969),(779,1860053722890649650),(780,810728206269186100),(781,7221384601927126756510013075931140),(782,51177427936563469212387987540404125700),(783,136354073264332),(784,563005482785480745),(785,8560329705973257527465),(786,7268431542942029185032),(788,209464347951152),(789,14130629346659406372886),(794,210563859578960),(795,1035926876180766772),(801,83572548050968),(803,83572547723273),(804,119998505593084561080893444),(806,1153058409173917865),(808,126455917699124),(811,170982246170686),(816,2072660),(821,2072663),(822,163284725137456),(828,981897982155882520),(831,3726683702385613021204),(832,11400479695804758941721),(836,1139547610224697512),(837,86871217586308),(843,8191250689517163823239),(846,28412966877248818111520788),(848,31133234447846164322787348),(850,108210298332287599078989862),(851,188022595969046),(852,267425577478387965482737369108),(854,30528513261094473681936404),(855,1396146124611772457),(857,1026940575633997924),(859,124825649622825273462874167),(861,1540287703248683030),(863,118757524660360),(865,140749770604689),(866,11437373169107428777991),(868,6936799510801269084695825272184836),(872,1319612968828543017),(873,12148162693),(879,14765211781),(884,1040432130780577942),(890,1319612968828518444),(893,18135842865286575351300104),(894,1026941673467609236),(900,1711436585126027349),(903,3210116308882340356121),(904,9482603839470125105294),(906,139099563638868),(907,26297162157935633918795784),(908,14647012062339038109700),(910,1031448570488528965),(911,9076870067985173766183),(912,18135916674775919785852948),(913,9445872513899337891999),(915,136349240836228),(916,262472003526792244406432153644),(917,136351925542928),(922,10920927384338698674184),(928,2951794321361308139528),(933,16577372324),(941,262474118076930293647676858374),(943,14056914439506230026281),(945,1540287703718486098),(946,31133049903827740552118294),(947,210015110283326),(948,51512574883901990418802218112551149618),(950,3416421),(951,140754200355032),(952,11363577188362718978073),(953,11363577188362450542617),(954,3383639),(955,16711999704),(956,3383607),(957,2547993),(958,18740379584583234373206036),(959,3416445),(960,1071984270166614182),(961,26297272838392927807021076),(962,196819494412375),(963,2810137),(964,37783433354955438108090450),(965,4501469476429635403846),(966,1396149973036736534),(967,1531274456680013844),(968,3383679),(969,3137917),(971,563009333962178640),(972,105014904504479),(974,3800484193329906098198),(975,113260906021007),(976,1544781406935744532),(977,3121461),(978,1616848896913981462),(979,3416405),(980,210015110414430),(981,3800421130838347161625),(982,3449173),(983,486444290797805585),(984,215418191521255943320585314324),(985,210015110414398),(986,51509734994936261081140763764432666646),(987,1335348),(988,102266461036706),(989,33551491928950896100589612),(990,11363577185613537116185),(991,563010432869728304),(992,999899734335545494),(993,262470492037476332793191841836),(994,17181909207),(995,140754200232119),(996,911223011752837792167079780369),(997,14647106643980540108804),(998,837769598127751184),(999,105015844151461),(1000,3416373),(1003,2072759),(1004,3514709),(1005,136904097595485),(1006,262470492037476332793527459884),(1007,972895730300870806),(1008,3383655),(1009,7969961814377993781383),(1011,229255355867172),(1012,9076798001593164415059),(1013,2150098843603716459575852614696964),(1014,12282405012),(1015,540419908405385789073630399235132445892629),(1016,1391681012522254396),(1017,14832746643),(1018,228705666990128),(1019,4501501006575768625199),(1020,118757524570245),(1021,139102583685172),(1022,3449161),(1023,1724912745834758182),(1024,15089819494550180372486),(1025,1396149973036507155),(1026,16980582563),(1027,9298203974172413624516),(1028,17181368501),(1030,2793801),(1031,70124191552762044587573382),(1032,1603340847884836949),(1033,1396149973036736550),(1034,1121523865060425782),(1035,136349710721158),(1036,10920927384338698674214),(1037,139104865665109),(1038,252559716987521837668862312452),(1039,208915598712924),(1040,13134568224770857803817),(1041,16644825303),(1042,26297272802364132197343252),(1043,1540282755446382662),(1044,2072824),(1045,1477224662940590105),(1046,1531279404817883218),(1047,4612235513113439019090),(1048,16980304025),(1049,1950085029682266120),(1050,120958829715596),(1051,125906363785389),(1052,37783433354950489835978772),(1053,16711999657),(1054,1477236208819634246),(1055,981899631557484628),(1056,9445872497403442266260),(1057,1153040266292748433),(1058,1121515618052923526),(1059,11363577184513824161817),(1060,1265537886321950745),(1061,3481929),(1062,2695449),(1063,1481731012152557588),(1064,92368640614409),(1065,2793753),(1066,1265558230038773780),(1067,12282364063),(1068,12148162581),(1071,1261030437799796756),(1072,1265559329550417942),(1073,26297162157928486757777430),(1074,15975263202941212065817),(1075,122060287877265),(1076,1765445692438265902),(1077,1108013067185864867),(1078,1396146124611698710),(1079,1540278906014556182),(1080,10330415389651463372805),(1081,10920927384338228887560),(1082,14647097636781151133702),(1083,936845491127328910),(1084,1531274456545263635),(1085,118757524684933),(1086,1711436586065633340),(1087,1396198901304148006),(1088,1711436586065633372),(1090,563009333962194992),(1091,549498534475718697),(1093,8560320698774472663204),(1095,1715922041267961924),(1097,136353871732790),(1099,1333091880732508185),(1101,15237506057473788264470),(1105,180324604715016),(1106,210014909030494),(1107,3137895),(1108,1121523316177813670),(1110,2040023),(1111,9076770979996205965510),(1112,2810153),(1116,463918595878207510),(1117,59378191638545),(1119,12147007509),(1120,16040648878),(1122,124833028351988749761298454),(1124,202326179184688),(1125,563006585048530982),(1129,549495783079452719),(1131,1153040266292756639),(1132,140752388317400),(1133,140752186966231),(1134,1531279404348096532),(1135,13134568224771730079753),(1136,136904701681880),(1137,1720577375983206447),(1138,140748361293969),(1139,16845807764),(1141,136904768684215),(1142,9076843046387409543207),(1143,13208332681418425950249),(1145,12147826821),(1146,126458199326803),(1148,2072826),(1149,2150098843603716468584700197396484),(1150,563009333223882800),(1151,15235195044),(1152,180324470497288),(1154,8449626707038779580580),(1155,2097215),(1156,1612349146651090982),(1158,463909247747497992),(1160,1040435979809628310),(1164,684626311486185496),(1165,16711876791),(1166,1134986279256465449),(1167,79170474745897),(1168,1121500773102297223),(1169,100616455315606),(1170,11363649242107862130708),(1171,1135032458745126981),(1172,140754200354985),(1173,140754200363191),(1174,12148162713),(1175,1333091880732491801),(1177,12101519022650443505689),(1180,1040432131183288470),(1181,1603350193599430724),(1183,2097201),(1184,208915598712892),(1185,208915598762076),(1186,1711436584052031547),(1187,1117010915759415428),(1189,7932955736241568268438),(1190,13134568224769045602309),(1191,195720251220004),(1192,10330424396850718212115),(1193,1387177408666705956),(1195,1477290084553531417),(1196,1531292598890307652),(1198,114861087508179586625601596),(1200,10330559500991047294984),(1203,999917878962077719),(1204,195720251220053),(1206,981902380337037398),(1209,27179360272),(1210,32039854985043497655214096),(1211,12101491998303833104409),(1212,1616826354777866278),(1213,1337586683192983560),(1216,1860020734655873046),(1217,609136625549358428175966994566),(1218,10920756244804012417049),(1219,16040730798),(1220,126035018141776923609833493),(1221,140754200223897),(1222,202316515500080),(1225,139100368945300),(1227,972895729294188692),(1228,463918593596334088),(1229,126457663250599),(1230,118757524668551),(1231,1121526065091354820),(1232,1477224662806372377),(1233,12544200348022960726041),(1234,1153058410315178213),(1235,140754200355045),(1236,140749971931281),(1239,463918593596399633),(1240,180324470562833),(1243,3137865),(1246,463918596079534102),(1249,12617964804669589348377),(1250,1387141674270367764),(1251,136904097628376),(1254,16711606425),(1255,1711436585126060123),(1258,15089828501747556081668),(1259,1711436585125765173),(1260,12282404885),(1262,517249969098023311461261407400700556984364),(1267,2924853),(1268,136899466543252),(1269,16712007833),(1270,886464203846024866999950450725),(1271,17180385329),(1272,15385134050509878386741),(1273,1544801748974714930),(1274,1153058409308528856),(1275,210015110357086),(1278,14020088513049064284205),(1279,2072812),(1280,1612356293946564646),(1283,9076798001593164652694),(1285,11474266673745844420628),(1287,1531279404482338836),(1290,9297974247153862492214),(1291,855786744209129614),(1293,1026941673467609241),(1297,227056332455986),(1298,17181368479),(1299,140752790675556),(1300,1783483730447704105),(1301,119688268305299409180672066),(1303,15237573608719084118071),(1304,10773389486384832880644),(1306,1540278906819895303),(1308,855784545655709831),(1310,1135026966690889852),(1311,981897982156013608),(1313,16980025513),(1314,136901479964834),(1315,6715425574331791884309),(1316,32040297805993102333558828),(1318,1603338098971279396),(1319,1603350193599184932),(1320,783720904035393691),(1321,125906363785385),(1322,136349105725449),(1323,10847144917140509089798),(1324,1477227411719389189),(1325,1040435979809603753),(1327,761195758468890759),(1328,140748831080607),(1329,139099563638943),(1330,15089819494548301324294),(1332,210014908694575),(1334,2535563671855448907461402336337926),(1342,1116980129031184516),(1343,136354073288849),(1344,563006582968270886),(1346,1153051811634708685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc4f5843d0d79 0x55c34f81590cc6 0x3c00480130bca 0x58c2bf827c82af) (w 0x17b425e82ac82b3 0x178c45686b50a82 0x4044028099087e 0x240ab860700ee)) (q (w 0x211204cc013001e 0x22a44fa886b05f2 0x55c04c84b90872 0x2660aa800f0a22) (w 0x1c9a0aac33507f5 0x3c00980090132 0x3e20381328013 0x130c07d82ab0511))) (q (q (w 0x22e07d808a8027 0x2661d580eb0fbd 0x14720abc3c70af1 0x120a144c0b50176) (w 0x86e219842d0436 0x84a156c8ad0e4d 0x84e2c3858b0c02 0xb020eec06903b9)) (q (w 0x65a203c2bb0f9e 0x59e149829902ce 0x179a0cbc43d0435 0xab44b685d70036) (w 0x241908319063a 0x77c18f446584a2 0x4bc232828f09c2 0xc7418c8321055a)))) (q (q (q (w 0xb4425e8247096e 0x1aca0efc2d30012 0xa3e22c845b133e 0x86c270843903c5) (w 0x12f412384b703be 0x119416882cf05a6 0xc6419082ad025e 0x23720efc009063a)) (q (w 0xb461ba84b110a6 0xf1c51587cb0f69 0xd14413431f878a 0x57c24f831f05d2) (w 0x17d4527840f02ca 0x17042c587751096 0x57e16d85c50b76 0x1db43ba894d0d91))) (q (q (w 0xda441e85a10b3e 0x19e218fc37505d2 0x1dd451a8a651436 0x1bf22a2c3750586) (w 0xf0c0af838b0162 0xdd416185d70f12 0x10e42f282db0bda 0xb3c16984b91306)) (q (w 0xa3c23285e303be 0x179c166812f0bd2 0xc6418e82ad12da 0xc522bcc0090642) (w 0xf0c1e3831f0a8a 0x17dc3ec83870716 0x125c26a840f0bde 0x10e42f282db0af2))))) (q (q (q (q (w 0xb4c25c828f1306 0xb3c16682c30bae 0xdd423285e304a2 0xab409785e912da) (w 0x2418e83190642 0x4be0ef85ed0bce 0x32c4f480d31379 0xbb43d58679031e)) (q (w 0x11942f181df0bda 0x25b42f3812f0c0e 0xc8418e8319055a 0x1694268412f8012) (w 0xdd407080df04aa 0xab41ed896c81c3 0x2418c831d0642 0xab41ee896c83bf))) (q (q (w 0x2418c831d0642 0x175c0ef80e0863f 0x25b418f82ed0586 0xc8418e8319055a) (w 0xebc1ec87db0012 0xab44b680dd0cf2 0x24190831d0632 0xc74156896d00e6)) (q (w 0x38600483210632 0x133c08b81c70581 0xebc07085e3005a 0x25b42eb80dd0cf2) (w 0xc6418e80d3055a 0x2912070c0090642 0x248c34541c78012 0x108c2888211035e)))) (q (q (q (w 0x5fc237841e83bf 0x17b40e381de82ff 0x2572070c0d301c2 0x1dfc46e841504b2) (w 0x71e16d87a70eda 0x2c405e89e90cf1 0x77c3ec88dc83bf 0x77e16d88210bee)) (q (w 0x77c0cbc1970bc5 0x4bc30c82cf05a6 0xa3c25c80d306ea 0xd42f480e10c0e) (w 0xc7418c82ad12da 0x77e0048321059a 0x77c3598439100d 0xb3416980e10c0e))) (q (q (w 0xc74156896d006a 0x38600483210632 0xb020efc1f71209 0x10fc0bf81df0a22) (w 0x4bc16682d3100e 0xc74156896d006a 0x5fe00483210632 0xf0c4e388e507d9)) (q (w 0x5c33c8511075e 0x58c45d81dd0a4e 0x71c29c82db01c2 0x17a40bf85e508b6) (w 0xab44b68375006a 0x241908319063a 0x12e40cb812f0c32 0x71c2e486bb0c0e)))))) (q (q (q (q (q (w 0x3840bf85e508b6 0xb4c01a83750bd2 0xc74156896d059e 0x186400483210632) (w 0x5e39385e7025e 0x28ba070c499072d 0x2cc002412f86f6 0xdd4340877282ff)) (q (w 0x2cc0b1855a832f 0xa3e0c7886c8423 0x1d92161c23d0f61 0x21ca166c18f05da) (w 0x22ba169c06912f6 0x1faa18cc4bf05f2 0xca4170431d852e 0xc7e204841c85c3))) (q (q (w 0x7ae0f681eb04c1 0xc860dd85fb09f9 0x1dd422888ed0731 0x241c229432981ba) (w 0x88c2c64387927e 0x23f21cbc32d09fa 0x10fc273439986ce 0x194431b839687db)) (q (w 0x1bcc373898b0dda 0x1f1c37289f50de2 0xe5e1f686cd075e 0xfb637c898b0ff5) (w 0xfb21cbc511072e 0x1bc21f6c6f90a16 0x14443778139070e 0xe1a1cbc3ed072e)))) (q (q (q (w 0x12743c443ed8a22 0x220431685f3081e 0x1baa228c4d3083b 0x11e407f44538036) (w 0x125e1f3868488cb 0xe0407c80f50739 0xe0649f889681eb 0xe762c585ff0d49)) (q (w 0x1b94320863b031e 0x133e14e82ab0a06 0x1a141d4850b07c1 0xf8637c87fb0df2) (w 0x1062268c36707fd 0x133c15f8223135e 0x144435186cd0d0a 0x19441cb866709a6))) (q (q (w 0xf8437888ad0dda 0x10fc1c386ee899f 0x14441f086f1099e 0x1bb43798452899f) (w 0x24ac3724453915a 0x133c22986cd0a82 0x144433388ad0dda 0x95a1cbc6f1072e)) (q (w 0x12a12bc42b030a 0x17c187404b86ba 0x133e2ee8a2a88a7 0x1152273c2430fd5) (w 0xa8414d44558456 0xe7431d4527853e 0x1d9a1cec5030c82 0x8a424a45458c56))))) (q (q (q (q (w 0xf0c49f88fc8ab7 0x116c24b84d1138e 0xf841d489f50dde 0x125e37b83970a22) (w 0x1a8c16d88bb0831 0x1bbc22d86eb0d0a 0xf842888397134e 0x6c36643978dee)) (q (w 0x1bb437986eb072e 0xefc2704397892e 0xe9a148c291096e 0x14621dfc0fb0986) (w 0x50220cc05f00b2 0x3ac1bf449781f6 0xcfa1bfc4bb075a 0x20d4118433f8106))) (q (q (w 0x1db43bf895c875b 0x120e10f8482896f 0x1e9c16d845b0a41 0x2e40bf44d18eda) (w 0x1386075811682ff 0xa9e11882a7142d 0x107a290c851020d 0x24ba2bcc17d05c6)) (q (w 0x20dc154457f8aca 0x6ac14080090b1b 0x24420d5c2470982 0x5a2d2c0090b1a) (w 0x6ac2d280a90da6 0x5a0d5c2470fda 0x19c2063c0c7019e 0x1b5a2d2c66f006a)))) (q (q (q (w 0x1cda2ebc6d5006a 0x143c14a45dd9036 0x9941258016852b 0x28d22f1c26b02fa) (w 0x295c13c45e58942 0xddc1c545e784ee 0x166c2ce856914ca 0x1d9c10787a88b3b)) (q (w 0x17ae1d680a08bd3 0xdfa2f6c50d1315 0x94400d437f87d6 0x17be1b7883e87d7) (w 0x1f8a07ac4bf01e9 0xaac24b45f181da 0x17ce1638648892f 0x186a2d5c0bf0b55))) (q (q (w 0x6c43e442c7858e 0x181e1a387dc8bf7 0x113c226828b0e0d 0x11361548a5a8517) (w 0x47c227c00b002d 0xf6c05246118246 0xecc2774619878a 0x364532461b89aa)) (q (w 0x2542315c10b0212 0x17c02c851f14ca 0xf5c099462b8c56 0x1926066826a8c6f) (w 0x1e64098c07f0261 0x111c30383948ca3 0x3743bc87751386 0x17405d81068c0f))))))) (q (q (q (q (q (q (w 0xf9c0aa88d68ccf 0x19e61f3869282ab 0x1cc21dac3b50bbd 0xfea340c73d006a) (w 0xea428583d70cf2 0x10aa33cc7550d02 0xc2a107c20b041e 0x16b2170c30d05c2)) (q (w 0xf5451e45ad847a 0x26c442681068d03 0x1e8435d468580ca 0x1da44e1468b86ea) (w 0x2982351c7750652 0x1b8c365875d005a 0x22b434d87450e72 0x1aae11d89808d4b))) (q (q (w 0x28f235cc3e311b1 0xdfc0aa88d706a6 0x6ea1bfc3af0132 0x1b060c787631162) (w 0x1c34360876f0ead 0xfec03383d90862 0xdc419a891d0cba 0x1ce41ba83af0d4a)) (q (w 0xc8219ac37f0e8a 0x1c340c7847305da 0x1d3c4fa84310eae 0x19741e180670a6a) (w 0x28f41b7814b123a 0xebc3528739066a 0x1ae41b3837f0e8a 0xfa43404321875e)))) (q (q (q (w 0xc84200854d07c6 0xc86288869b075e 0xcd60c784730739 0xdfe44b858104f5) (w 0x19f42a088ad0e89 0x28a1f4c6a50642 0x7c13c85870c02 0xfa43bb8756803f)) (q (w 0x10e420486a28147 0x7743a78a0b0a6e 0x12e411e8159017a 0x9aa0acc37501ba) (w 0x104416081e30f9e 0x1d3c16880b107f7 0x1ce40ac83e1134e 0x1d5c05183a90e8a))) (q (q (w 0x1a940d8851107d2 0xf82051c3210cfa 0x34c50a415993b2 0x14fc4258107038a) (w 0x56450785c50b82 0x1a94034874f124e 0xea43a283210cfa 0x28c38683e10e72)) (q (w 0x1a6c41b82ae82b3 0xa1e36580d3050e 0x1dd429b8859020d 0x6ac3ab82870d76) (w 0x12f41f0824702b2 0x1a9403480a30e1a 0x1d141ba83210cfa 0x7720acc7390752))))) (q (q (q (q (w 0x6ae1ba86bb0f0e 0x7161ba884f0389 0xecc143c3dd04a9 0x1e9c3ba878f0ec6) (w 0xf861ba85a10b3e 0x20ac1b480c104a9 0x7143ae82ed07c2 0x30635283210cfa)) (q (w 0x302143c3db050d 0x1d5c0d580d701b6 0x2f41d487450d4a 0x30639c83210cfa) (w 0x108c21c85110c05 0x3060ac80a30182 0x3043a789270d59 0x1ce41ba8159017a))) (q (q (w 0x19f435283a90e8a 0x127c43240c18642 0x58c13e867f0b8a 0x246c3864159817a) (w 0xf02051c0c10146 0x28c3b040c18246 0xc863e58a2884fb 0x282c3c187690d39)) (q (w 0xddc1bc82548783 0x24021f0c38d0712 0x26a432a84d10b42 0xb6c20586b503c6) (w 0x56437680690a22 0xfa608083b10362 0x102c1f486890e89 0x4040ac86ed0762)))) (q (q (q (w 0x14441fd43e98362 0x102c0d8874307f7 0x14d605e86ed0162 0x13740a5814d12d9) (w 0x14d41f488f90a1e 0x24ea0a6c74507ae 0x15360a682db0bf2 0x16741ec81b305ed)) (q (w 0xd9c1a1803b07f2 0x1cfc38989330a4a 0x16822cec14d05b6 0x14fc083859d09a2) (w 0x12741e183c70a9a 0x1a416d88dd071a 0x1c022a6c3e9029a 0x143a180d51236))) (q (q (w 0x20440b282f70b36 0xd0c01d845b082a 0x17d408389330a4a 0x17142e0853f1096) (w 0xb6c38983e90a9a 0x53629a814d00d2 0x1c720b2c1a10369 0x1ea20dac49502b6)) (q (w 0x62c21343438e52 0x21bc13b43e988ee 0x23ba23bc7790eea 0xb3424f84a10f4a) (w 0x14d64b985548a4b 0x1fa22a6c4610ab5 0x364278455b85ce 0x13b40f6848e89e3)))))) (q (q (q (q (q (w 0x124c0f781368b3b 0x143415d4137891a 0xcc6197833083df 0x9aa0a6c14d0e59) (w 0x118a301c79902f6 0x179436244638a32 0x139e12284e68bcb 0x1cb200fc18f003d)) (q (w 0x8f400f465d8cd6 0x3061f180c0803f 0x10e021804104fd 0xf8e34780350d19) (w 0xc2298c53110d1 0x11bc172841b02fa 0x6a417f8317100e 0x144217842d03ae))) (q (q (w 0x13c0a240318812 0x12e4288836080a3 0xb96406838c8353 0x67a1b0c24f0cdd) (w 0x14444d3419f8382 0x142c1d483cc8383 0xb8e171800a8837 0x12cc311839b033d)) (q (w 0x68425c828104fe 0x2aa0cfc43d11d6 0x24ac0d080090972 0x7f404f40ab887a) (w 0x27c19c8182813f 0x10403c85cf0152 0x2ac01281cb03a2 0xd8c4c381a10012)))) (q (q (q (w 0x188c25989390906 0x7040cf821f1182 0x43c0b24025887a 0x12cc49c80250083) (w 0x23ac10f88c10c46 0x1132012c19f087a 0x2ac0e5880f013e 0xd4c0d080090082)) (q (w 0x23ac1cd82ff06ba 0xaf43c0804f087a 0x10f40d08025086a 0x193c11b82c0804b) (w 0x291c26885a11362 0xb6c1f5802d04fa 0x1bfc33487010b8e 0x1c0c38383af0752))) (q (q (w 0x2052012c0250382 0x96012843d0846 0xb6115866d0409 0x171a020c3710801) (w 0x16844d84079915a 0x2c40f184d10f9a 0xe5c28883fb0582 0x1c0c36782db02b2)) (q (w 0x70401280790e1a 0x1e409c866880f3 0x144440440798dfe 0x191c48c8734813f) (w 0x17e428886c30aca 0x2404f83971042 0x19cc16d845b0cca 0x7043bb83af06c2))))) (q (q (q (q (w 0x289a054c079004a 0x13443fa40ab8a22 0x1b0c111864b06da 0x240ac85110582) (w 0x9403c80ab08b6 0x43e05480bd0382 0x1b0c329836d0059 0x116c00481630a22)) (q (w 0x70403c80a90156 0x9408786d5021e 0x27e04f8396804b 0x1e2012c079004a) (w 0x9601280a30fae 0x1cec2d281590e59 0xaac51c40798bae 0xf541e7800a8153))) (q (q (w 0x2ae0ac86828017 0x142c263410f8d22 0x60e1d480a682cb 0x58c49289e7149d) (w 0x1db43bf834e833f 0xa4c4ee41c188b6 0x7f64f586708397 0x242888a610cbd)) (q (w 0x71a10fc43d13d6 0x116c0e084d10706 0x16c43a8a288383 0x254c3f588731032) (w 0x17e42b2852b04b6 0x67c20a80b7017e 0x8f4136800d08b6 0x112a02dc16305b6)))) (q (q (q (w 0x283c323864302be 0xfec0f180b11352 0x102c288826d001a 0x116c1ba82db0cc6) (w 0x199433b805b072e 0x943bb83af0ce2 0x19ca05bc21f115a 0x144425c83af134a)) (q (w 0x200451583e0817f 0x1e9c4f883bb06aa 0x1d9a0afc26d001a 0x132a0cfc30d0722) (w 0x2dc28884b9017e 0x2dc09c866e816f 0x16e43e285a4816f 0x12e405b80a30a22))) (q (q (w 0x9dc273827a816f 0x12da05fc26d001a 0x22ea09cc45b05b6 0x116c20e421f89d2) (w 0xc7215ec4d305b6 0xc76136800d0532 0xe5a18fc88b063d 0x32c1cb426584ca)) (q (w 0xce616d86d48197 0x2e00587f3059d 0x113a167c0dd0d1d 0x215425840118022) (w 0x1fcc1e78010869f 0x53439d435d87aa 0x4600a8010829b 0xc2200ac45b08a1)))))))) (q (q (q (q (q (q (q (w 0x182c2d083690692 0xc418184f28613 0xd342ef40318812 0x10e4204831e8607) (w 0xb7c4478880863f 0x22fc52742df878e 0xd2616d876d09a2 0xa743e78a0b0741)) (q (w 0x104416081e30162 0x1cbc39d80dd07f6 0x24a445680b7004a 0xfea1a6c511134e) (w 0x2dc01282d10162 0x14444d38929069a 0x1a143254361872e 0xfec0f180b11352))) (q (q (w 0x24a41a682db06c2 0xe5c28889a70012 0xd3601280b701ba 0x12c413186ab0a6d) (w 0x78c058829d0f9e 0x1b541fd84110582 0x144449489a7069a 0x9405b80dd072e)) (q (w 0x78c0a686d683c7 0x14444568929134e 0x11e418d41e3816e 0x13ac23e8502869b) (w 0x9b400686310c7e 0x1e443ec81d909a6 0x38c03c43618b76 0x78c05b81010cd6)))) (q (q (q (w 0x38e1d485b500f3 0x17c43885770771 0x162429e810686c7 0xd8e05c83628723) (w 0x1de4492810304f1 0x21cc2af855d0fa2 0x2492081c069047a 0x170c200416982d2)) (q (w 0x24921cdc8430bde 0x8142af87d10286 0x1b540b1839b0ca6 0x106c0b2850b087a) (w 0x19ac012823d0e5a 0x102c07180b703c6 0x1cbc28689f48287 0x7720a1c0e30286))) (q (q (w 0x1fac38c82790ef6 0x8f4136800d0ad6 0xf0c291852082cb 0xe7c27b80d3040b) (w 0xf9442184af06e6 0x2f4008831905f2 0x554087439b879a 0x14344fa80790736)) (q (w 0x38c05b81e3014e 0x1da419440798286 0x65c3b985750ef2 0x1740b440e3847a) (w 0x1a40b4410f8172 0xe7c1a986b28287 0x1a441f3815511ae 0xdcc102416981a6))))) (q (q (q (q (w 0x81618c88430296 0x81435981550d21 0x78c05e815902d2 0xea428888db016e) (w 0x1b640aa80aa82d3 0xbe44b382048157 0x5a40558a3f07ca 0x2dc0f180bd11b6)) (q (w 0x2ae0c185110752 0x2ac0b4c3a911c1 0x194c1b3802c8157 0x441ae80410802) (w 0x1b5428888db016e 0xe62020c3a9014e 0x52c1ff891f0786 0x116c02083e51086))) (q (q (w 0x29c36a81630a22 0x5a439781e30752 0x10603c80a30156 0x26c42a381470c55) (w 0xf1c1e28569062a 0x29e18485390b42 0x298432a82cf0d09 0xb6c36b82c1046e)) (q (w 0x1ad4012873b029a 0x1cb40f180bd0a22 0x14444d38041016e 0x13b43d189c48083) (w 0x11ec31a8a688157 0xf4296414b8542 0x16408487410a6e 0x8242b7403d81b2)))) (q (q (q (w 0x59c4eb848d092a 0x161c3e8877f0c1e 0x14e20a6c45b0b06 0xa6414b87eb0fce) (w 0x188416982110212 0x9b4006806902c6 0x5a611e836301ba 0x1b742888a610d29)) (q (w 0x53418384b68307 0x14742ab85e70b06 0x424082805902fe 0xd8c22d826d001a) (w 0x13543034205847a 0x59c43e82d90932 0x14dc3e8877f096e 0x116c136800d0a72))) (q (q (w 0x414059820482cf 0x59e0b480dd02ce 0x1de413c820b0eb5 0x2cc3be81050a6e) (w 0x72a001c23d0006 0xf4070845d06d2 0x273c40e82ef146a 0x111c13c82c70416)) (q (w 0x1db43bf87790eea 0x9b400685390a6e 0x8f41b1845b01ba 0x1db446f403d82d2) (w 0x155c2f38583029a 0x16412c817f0a3a 0xc01e8109020a 0x60c0b38299052e)))))) (q (q (q (q (q (w 0x34211836302d2 0x10406e823d04da 0x78c0048025016e 0x2f41e0400388b6) (w 0x1b6420484390daa 0x3740f1823d0972 0xf601280b70082 0x1a4202cc0030352)) (q (w 0x164070c51114c2 0xf60018009007a 0x17cc1be811d0a2d 0x150c16181610292) (w 0x342b5856f0fde 0x9e40c3877504da 0x16611e80dd0ef2 0x8f451183750e65))) (q (q (w 0x476012804103c6 0x176c134812f0791 0x117c05985190a3a 0x275c390816109de) (w 0xa5c4a984d70ee2 0x96c362811d00b2 0x14dc3e8877f0ef2 0xf403481090a72)) (q (w 0x9b400684230006 0x2dc02080dd047a 0x159a001c1e3004a 0x28bc170837b05d2) (w 0x147428982690b2e 0x584277845f0166 0x135c3b889d7138a 0x1b1402c829712a6)))) (q (q (q (w 0x1dfc3bc884b04b6 0x14e429b853b0fa2 0x1a411e826d001a 0x1de414f8446807b) (w 0xe5413489f2823b 0xbbc1bd861b0a3a 0x165c2ec82e10792 0x122c0dd412f89de)) (q (w 0x144c177818d1056 0x167c4eb845f025e 0x135c08e86270aba 0x8f4136800d052e) (w 0x2cc06e81dd00d2 0x47601e84b10172 0x166428c82ef05c1 0x15742cf81bb1452))) (q (q (w 0x9b400680590fd6 0xc8c12d405980d2 0x162097c22902ba 0x12c405c81dd0166) (w 0x374097803d023a 0x56c161403d847a 0xc4399831f017a 0x6c401e87490872)) (q (w 0x9413684b90846 0x1041c78079016e 0x240c1403183c6 0x1b6400480e0807b) (w 0xa8452440598062 0x20942518299052e 0x2f41ba84ab01c6 0x134c06e823d0846))))) (q (q (q (q (w 0x3840d486d481c3 0x10401281e30972 0x16421c8409016e 0x16b2018c031007a) (w 0x3741ba81c70b06 0x940f185110592 0x116c05b80410012 0xa64303403d8062)) (q (w 0x38c2dd83c7078a 0x2f41ba88dd007e 0x12e436a826d001a 0x1040f180b7004a) (w 0xf601e86dd0062 0x103c05e84ab0bed 0x10406e83390daa 0x116c0f18025016e))) (q (q (w 0x20ec01e84030062 0x16605e86d4807b 0x38622d84d30156 0xb7c1e286070b75) (w 0x1b5400a837511ba 0x38414c80590672 0x78c136800d09a6 0xc405b8041004a)) (q (w 0x5601e843d0dba 0x17d431783c91285 0x176c1888313129e 0x63405985190fd6) (w 0x4bc0878143052e 0x5640b186210206 0x9b40068031002a 0x2dc02080dd047a)))) (q (q (q (w 0x9f400181e3004a 0x7cc276400380f2 0x1e4c4a040158532 0x125419587ba804b) (w 0x34c23b4031891e 0x15430481170d6e 0xdb4239890d0926 0xb0447282230c96)) (q (w 0xc36d82ed0d3e 0x1b3a01ec3af0d06 0xf6288803d0862 0x192c42882231219) (w 0x1b6c34f88e50582 0xf433285110006 0xf600186db05da 0x1a0c01e88ad0dad))) (q (q (w 0x1060bd8262807b 0x16628e85550331 0xe5a03cc0eb0229 0x92c1cb40b78da6) (w 0x21dc09d865081c3 0xc3a071c799046a 0xe5a081c33106d6 0x24b41cb410f82de)) (q (w 0x4be1318396823b 0xe5a09dc267072d 0x9ac1cb414382f2 0x34612880d0829b) (w 0xe5a067c0cf072d 0x5cc1cb40cd819a 0x5a6123839682cf 0xe5a0b7c249072d))))))) (q (q (q (q (q (q (w 0x5ec1cb417382ea 0x5e60be839682eb 0xe5a0bdc8f3072d 0x224c1cb417d91fe) (w 0x2be057839682ff 0xe5a0c1c841072d 0x3141cb41a99242 0x71e3a58396818b)) (q (w 0xe5a0f1ca1b072d 0x290c1cb41f394a6 0x8264c98396840b 0xe5a105c46d072d) (w 0x19341cb42118676 0xae0158396846b 0xe5a123c8e7072d 0xa541cb42498b1a))) (q (q (w 0x98e2bc83968497 0xe5a128c2510515 0x178c1cb40c7818e 0x9ae324839684cf) (w 0xe5a145c603072d 0x1041cb42958692 0x5ae0b583968083 0xb0e39b80030e61)) (q (w 0x72a163c87f0561 0xc0c3b341cb91c6 0xada164c4d30a06 0xb3e20486e903be) (w 0xb4e0dd871f0619 0x23ea16cc15d04c1 0xb7e11e82790d5e 0x9e2170c29f01f9)))) (q (q (q (w 0x2e428442e98722 0x204c14f82de85df 0xe02181c16102ba 0x1cfc18185870ac6) (w 0xc39e818f0e26 0xa740f743078a22 0x14542ae87791026 0xc1c001873d031e)) (q (w 0x158c0c8851883df 0xb7c46985870ad6 0x63c389873f09a6 0x97c05980030e7a) (w 0x1d1412d895305de 0x64611e830703de 0x1de42b183030a29 0x6440f7c5750af6))) (q (q (w 0x1c4c39f8191831e 0x298216fc0030e7a 0xb7c36b868f0a22 0x1ad41c942df8d6a) (w 0x1ad4530868e8607 0x1d0a183c6d70a22 0x55c1da430f939a 0xc4630587a70efe)) (q (w 0xdb417584930f7e 0x88c32a8063121a 0xb0436180bd0dae 0x1d14338809f148a) (w 0x1ad439f87d7061e 0xc39e84730e26 0x241c1ce40638a22 0x27e23986d7031e))))) (q (q (q (q (w 0x8d421f82df03f9 0x134c1c3873b013e 0x1cf435a83930e8a 0x18c38085110006) (w 0x28c2031c7430e5a 0x27e22d84610dea 0x78a0fec03504f9 0x205c08841e38786)) (q (w 0x196c395809a846b 0xfcc1d3409b83b6 0x9415941db8746 0xe743008a00804b) (w 0xc3e0c781b70b0e 0x58424f83e90c39 0xc4e130825d02ba 0x123201ec03d0dc1))) (q (q (w 0x5e40c1431986d2 0xc7e01a80628307 0xc8e2d2840d0cf5 0x53e18b840b029d) (w 0xa742c582c70d19 0x63c27e830f0c0a 0x53c3978593007a 0xebc17684a508e6)) (q (w 0x18c2ee82c30b72 0x143c1918831063e 0x298c1f1414f847a 0x201416f8541007a) (w 0xac2163c5dd029e 0x1412158c29d01a6 0x103441442df86de 0x103439e42c7858e)))) (q (q (q (w 0x1c8a191c0350006 0xf9428783a7095e 0x14dc3bc85ac8653 0xf419480d303ba) (w 0x1a64531814f0a1e 0x1d343aa84bf05f2 0xb0c19185dd0d8e 0x298c34c42c7858e)) (q (w 0x1cdc0ac803d0d8e 0xc0a0a7c14f058e 0xac2191c035081a 0x197400f81e10752) (w 0xb0c3468a63007a 0xb1c0a783230d62 0x25a43a4401f8a1e 0x6560048194829f))) (q (q (w 0x420f0c40d0d31 0x143c1d4841b02aa 0x55426c857082ab 0x78400f80110a1e) (w 0xac419b89fe8563 0xf9c0aa84d907fa 0x55600f850f03c2 0x7861e98a8509f5)) (q (w 0xf2158c155063d 0x1cb416185410e2a 0x240aa85a50562 0xc7c2e1819482ab) (w 0x7e00f81551062 0x5563db824b0d19 0x65600f8831063e 0x5320aac01f02a9)))))) (q (q (q (q (q (w 0x7c102416782ce 0xd4c4a383a6840b 0x129425780cf0c3e 0xac1e881e107fa) (w 0x1a641f383d709ee 0x41a015c8ad0a1e 0x19e4069818f1092 0xd5c1a98437074e)) (q (w 0x441f2822b07fa 0x11a425284af042e 0x13dc1e882cb09f2 0x1b1c28783d713fe) (w 0x22b40ca867b00d2 0x196c0158205007a 0x33e00f8205115a 0xcf41008183010d))) (q (q (w 0x2c431b83d713fe 0x814015850f019e 0xf9416f402b803e 0x42015c02b0a1e) (w 0x13dc27d84dd08d2 0x22b4287802b09b2 0x7c45686c70416 0x55401a8303040a)) (q (w 0x1e441068812803f 0xf2015c2a10ef2 0x14a4178403583e6 0x8fc12081610626) (w 0x21e12e8261093e 0xf2067c6350a05 0x5ec08c418383a6 0x33603180cd0756)))) (q (q (q (w 0x3341d580c50559 0x5cc01e40c580c6 0xeac065899c819b 0x1af2062c063018a) (w 0x32c0a6407780ee 0x5ee0bc826a82e7 0xb0415d816f0f9d 0x1c9a08ec173023a)) (q (w 0xf2077c0e501de 0x144434c4173839a 0x384092411d823a 0x1e6405680170f72) (w 0x91c087816714be 0x49608e814d02a6 0x134c1ba81e3105d 0x9f406287370e9a))) (q (q (w 0x144409281530412 0x534132816f080e 0x23c388899c818b 0xa2c00b81e701ce) (w 0x3840a9817b02ea 0x534132816f080e 0x23e06580c5023a 0xf2037c06f0079)) (q (w 0x2432062c23d059a 0x239401e864f00ce 0x1c14176868714c2 0x1f1c080800300ee) (w 0x14441d782c10446 0x29841f686908197 0x1444080800300ee 0x144426689eb087e))))) (q (q (q (q (w 0x39e080800300ee 0x1de412f82e1036d 0x157c2ae87d104a2 0x45c05880550376) (w 0x31406980df13d2 0x9b40808151031e 0x8f41ba83cb075e 0x240206fc03d011e)) (q (w 0x168430581bd036a 0x19c182815f0abe 0x37c3a8865906da 0x110c265840b094e) (w 0x1dc16088e50446 0xebc26981010006 0xdd41e589eb0a22 0xf404780cb047a))) (q (q (w 0x28ac3c7407781ce 0x2c414e85bd09ea 0x1f2c11189e9057e 0x31417680df01a6) (w 0x1dc3498695031e 0xc08081510b56 0x8f4073803d06ea 0x1de28880cb011e)) (q (w 0x11cc4fb88a709f9 0x1dc4568062818b 0x18c2f680a280ef 0x1bfa03bc07703fa) (w 0x1dc051824f02aa 0xcb44f7839c8197 0x18c17684d308e6 0xf40c785111316)))) (q (q (q (w 0x32c0808151084a 0x93c37f82c30e66 0xe1c06540df80ee 0x1dc16180df0e5e) (w 0x195c3c640778a22 0x37e001873c8197 0x7f2005c3250015 0x11fc3fb40a5814a)) (q (w 0x47623d834c81cf 0x52204fc449013d 0x138c007412582c2 0x20442728988801f) (w 0xf400d84050f3a 0x1734300884b13da 0x2934345840b029e 0xdd435d85c90eda))) (q (q (w 0xf200dc2db03fa 0x43c01e41498466 0x53e117803c821f 0xf20a9c2370079) (w 0x10ec01e4155887e 0x5ee0df803c82cf 0xf20cac1c30079 0x1b401e407580ea)) (q (w 0x6760ce803c80db 0xf20d1c1a30079 0x5c401e41a18342 0x5de0bb803c82e3) (w 0xf20dac1c90079 0x6c40d7403d83a2 0x6060d88180835f 0x11120dbc1b10471))))))))) (q (q (q (q (q (q (q (q (w 0x6c422141bf8362 0x13040d084328363 0x7260d0827e8387 0x2e4083801d04bd) (w 0xa2443c851c803b 0x128424e86a88173 0x1360b1804d0712 0x58e00180770ce9)) (q (w 0xaa417f804f034d 0x2954451404f8386 0x9fc38541a78cb6 0x73623a83188387) (w 0x5a0e8c3e70aa1 0x3b635f811701da 0x10e0768043002d 0x21ec2f880c3002d))) (q (q (w 0x41a076c0f1132e 0x45a01bc0370076 0x12c0a2403b80de 0x66c00b40f1873e) (w 0x5040a2811f0242 0x74e14b84288337 0x36c17a886100ad 0x1740b086fa80af)) (q (w 0x7860b881b480bb 0x78e0378075002d 0x7ce0fd81ff0305 0x6d401e80cd0881) (w 0xdc41b78010807b 0xf14274803083f7 0x70616d81c08063 0x5320b7c16f025d)))) (q (q (q (w 0x10240b380cd005e 0x1b407c805283ff 0x6ba029c2fd0346 0x35418e406d8432) (w 0x28a20d7c1dd112e 0x340ee81af0e32 0x31c13341af84da 0x8161b4854c8403)) (q (w 0x1b2021c87b0085 0x2341ae42098092 0x82e0478668811b 0x19ca106c23d04b5) (w 0xa5c4a24217811e 0x8be07c82fa8433 0xc044cd80450079 0x12c0288300807b))) (q (q (w 0x8ce0a9885680a3 0xa0a11bc1550991 0x2415781e7049a 0x8fe08f80168473) (w 0x22143df83690635 0x63c0f7424188e6 0x6c60d884c883df 0xae2067c473019d)) (q (w 0x3ec42b87c10292 0x74c14c87c2848f 0xa6416c424b938a 0xb244db830c849b) (w 0x16441b482eb0546 0x21a127c1d50f86 0x15943f086150062 0x8940c588970aba))))) (q (q (q (q (w 0xf140e9824d049e 0xc32018c069078e 0xbac1a8822d012e 0x14bc3e1857306d2) (w 0x1ff431e84730482 0x18a204bc9f70c76 0x62e230829303d6 0x14ac0c581d3012d)) (q (w 0x134c23989f70c82 0x1f7204bc4d311a6 0x62e390877d0532 0x1dfc3bc80150f69) (w 0x42429c85370fa2 0x1c640c580b30832 0x16bc11e84d306c6 0x7ae34b83be8167))) (q (q (w 0x8b62bd884b034d 0x14ac120c5530331 0xa5c14c86150ad6 0x2f426980ab091a) (w 0x1dcc53f822c849f 0x93c22c84e9067e 0x1b7c091861105c6 0x25c2ef834105d6)) (q (w 0x1d641e1847311a6 0xf1405e84d30e4a 0x102c4148761078e 0x8b600c80070d32) (w 0x62c0a3806505d1 0x10cc38c854f030a 0xd0417c8a2b062a 0x8f41e383c5017a)))) (q (q (q (w 0x11941274065897e 0x2ac0a582970532 0x48c171842108b2 0x10240b380650dbe) (w 0x640bb822d0eaa 0x1c943ac83c3071e 0x2f4414876109a6 0x19634c840b0e6e)) (q (w 0x183416e87fd0689 0x4da055c48d049e 0x183c0ec81a7012a 0x15d42bd87911096) (w 0xbac05584e90ee6 0x11cc46980970bbe 0x2f426987250eb2 0x13ca055c3c7078a))) (q (q (w 0x87209bc409062e 0x5c08f81d10262 0x59c09b821b05fa 0x2ac3aa84bf0812) (w 0xf0c1c78065128e 0x102c39b88290ec2 0x8fa032c0090d32 0x34c38c81410032)) (q (w 0x51c3aa818b00a6 0x177c071854f012e 0xda432d8a2b062a 0xe3c032836706da) (w 0x2f439287590786 0x1d8439b83c7078a 0x14e00486991052 0x1a6402982470e15)))))) (q (q (q (q (q (w 0x1c2a029c67b0012 0x54c0a388570166 0x26c418a865b0a9e 0xb6c0e085a10612) (w 0x116c39b87250eb2 0xf1c1e286990e9a 0x14c41487610e6e 0x114a029c8230cf6)) (q (w 0xbac1ef406585ba 0x84c30083b309fa 0x1c642f0828f0b0e 0xbbc14f856b03aa) (w 0x234c0f7830f041a 0x11cc269823d031e 0x12d40368012812f 0x3ec0a2804b03b6))) (q (q (w 0x1e7c009406d8986 0x51453f84b506b2 0x3ec24b8123077e 0x1f4401840138556) (w 0x4a018c0bd0a72 0x1b40a283fd0096 0x1c34c80138556 0x212036c0d30786)) (q (w 0x47c048c09101a2 0x125c009819b028a 0x3fa009c0090556 0x21c27481cd110e) (w 0x17fc307824d03a6 0x190431d863d0a56 0x1a62043c4d3114a 0x774069806d0026)))) (q (q (q (w 0x25c38587370062 0x1c943ac83c3071e 0x14c41487610cf6 0x168c4c640138eaa) (w 0x772018c5df068e 0x92c38c857d0a7a 0x2f423d84791456 0x1efa036c3c7078a)) (q (w 0x25e115836d0062 0x241d680e3056d 0x29fc09186de8157 0x25c32d807d0156) (w 0xf0c1c7801900da 0xf1c1e287250eb2 0x1a6403488290ec2 0x174274802c8167))) (q (q (w 0xdb404b806d02c2 0xf1c1e280bd0456 0x1fc0cd402d80d2 0x23941fb80ab01c6) (w 0x251c07a802d0cb6 0xf0c1c786990166 0x1d8433d87250eb2 0xb600480531052)) (q (w 0x5743e881d30f85 0x2f40ee81cf0a72 0x212c169406d80d2 0x11ec23240ab8ac6) (w 0x14c42b289848167 0x2cc24985070c2a 0x18bc2bd829303a6 0x8ac1b680310156))))) (q (q (q (q (w 0x1c943ac865b0442 0xf1c1e280bd09a6 0x8c2f5403180d2 0x1f409a8a7f010a) (w 0xe3c00380310116 0x12fc41487610786 0x48c07d82ab028a 0x2434c870b092e)) (q (w 0x66c04880168047 0x125c0a2811f0046 0xf0c34c82ab01f6 0x19ec016870b00a6) (w 0xb3a011c0090e6e 0x147a013c009004e 0x6240b084e90ba2 0x225c0de848f01fe))) (q (q (w 0x158c307824d03a6 0x2f429c853b0fa2 0xf1c1e2831500d2 0x4c2048022805b) (w 0x56439b40139046 0x14c33d80130e9a 0xb040a482a88027 0x22b400940238012)) (q (w 0x1e403788168027 0x78a018c69909c2 0x4c08c811501ca 0x205c077803a80a7) (w 0x4c1d580530192 0xe7c02886988077 0xc3c1ec829d024e 0x5443aa8473010e)))) (q (q (q (w 0x20c43b087590202 0x1cdc1d580ed0e16 0x32407788170162 0x1a6201dc03b0026) (w 0x205c01d82fd0132 0x44c03d403b8026 0x1a641f3809907f2 0x4c01d83ab0786)) (q (w 0x1a6400484568077 0x1dc009803b00a3 0x53c11c40138026 0x130c42b80fb0292) (w 0x271201dc70b0d32 0x294401440538fe2 0xa642b540298012 0x116c026406f852e))) (q (q (w 0x24472404d8e9a 0x1bc16e824080f3 0x1f443d3802b071a 0x2f402985390a6e) (w 0xb94032407b89a6 0x35402c808585ba 0x196c52a836d020e 0x1cdc05e84f10e4a)) (q (w 0xe3416e80b8810f 0x15f401587d90ade 0x662048c0bd0aea 0x2f400e81050a6a) (w 0xac023401d847a 0xe3408585bb028e 0x35402c82dd00be 0x2f42788091003a))))))) (q (q (q (q (q (q (w 0x7404a8086803b 0xaf403d84f10122 0x2f402982970532 0x1c94414876109a6) (w 0x1cdc33d80130eb2 0x11e0b88202803b 0x59200ec01d0075 0xac177838906f2)) (q (w 0x14e429b87d10f4e 0x6ba015c23d017a 0x1ef417780fd0b02 0x77427880d50122) (w 0xa6414b823d0056 0xae26980bd0a36 0x10840df8409083d 0xb5422c884702b6))) (q (q (w 0xe241c684eb0942 0x14e43e887a70efe 0x4c26980bd009a 0x12d4104894a8077) (w 0x24a025c04b077e 0x77a029c14503d6 0xdb402983730c4a 0x8c410a872b0572)) (q (w 0x125c09082ab028a 0x25a029c0090812 0x16622f8377023a 0x170430788c90155) (w 0xdb447e80590712 0x9c05040598456 0x1fc0448a7f002e 0x14c02c865b0116)))) (q (q (q (w 0x47c091804b0812 0xf9c1558497028a 0x1d843928759071e 0x1a6400484c31052) (w 0x1c2c01d81dd01a6 0x1a439287590056 0x2f428d8297009a 0x1d8439b80130cf6)) (q (w 0x79a009c01d1052 0x243cc401d8012 0xae00480ac804f 0xae201dc009055d) (w 0x24361404b8012 0x14e0048248809b 0xa9a02cc0090bd5 0x24145405f8012))) (q (q (w 0x1fe004819a80f7 0xaea004c009009d 0x13e1608149004e 0x45c08a80c303c5) (w 0xc60188012810f 0xc202cc08100b1 0x3c2018c0130756 0xa7434c80eb07ce)) (q (w 0x3b43858473061e 0x1d5401880130756 0x1fc0a482b68063 0x4c02880308103) (w 0x8c15d4013915a 0xd0a018c5110047 0x18fc2be80150166 0xa8414f84ab0c62))))) (q (q (q (q (w 0x1cdc38780bd078e 0x1d8426987590e4a 0x1d0c06e823d1052 0x18c40e540158026) (w 0x5600a867a80a3 0xbb423987e104ad 0x75c24080088117 0x13040d0813d085e)) (q (w 0x69a004c40902ce 0x22c2cf86990466 0x1d0c004875505da 0x20a43b0867b0026) (w 0x18e43ec80508117 0x70450783090c16 0x2f416d83c7078a 0x22c3a6845b0e6e))) (q (q (w 0x1d8426980150e16 0x1d0c3ac87251052 0xb200ac67b0026 0xf1c0ee806d08f6) (w 0x87c02e4051878a 0x36c06b89d504aa 0xc5405e822b00a2 0xf1c0348485078a)) (q (w 0x3fc112802c80a3 0x1f440e9824d0166 0x217a016c0bd0a72 0x152c028802d028e) (w 0x2f41e383c50ada 0x12143ac87250e6e 0x4c3a188290ec2 0x5633d801500d2)))) (q (q (q (w 0x7407981210dbd 0xaac15b81490096 0xbcc1ee878a805b 0xcbc19584c480bb) (w 0x111c2c287b280db 0x1b6199806c8117 0x1e3a048c8290ec1 0x18b43d68737017a)) (q (w 0x19ec009874309de 0x24e04884d3002a 0x374150818706fd 0x11ec0454095844a) (w 0xa5c1ee87290fba 0x94c497408b8532 0xd5438586170012 0x1f0c2d78361040e))) (q (q (w 0x15943c8834b0f66 0x17142dd845f023a 0xaf43c788390e9a 0xa6439b80bd06ea) (w 0x1d643928093052e 0x5400987430cf6 0x263aa809109a6 0x374151811b0b1d)) (q (w 0xa943b385e9051a 0x1dd43c885b10d4e 0xdec1ed84d30c4e 0x1ba049c0130e86) (w 0x1a9c15085c90ac2 0x134c11e80dd0196 0x14c2037c37b07b6 0xf6c3c887670bd2)))))) (q (q (q (q (q (w 0x16ec4d18736812f 0x13bc4fe806f012e 0x1d64049881f0432 0x24426980150cf6) (w 0x4c3a1800906f6 0x61414e81c28013 0x242415980d301ba 0x189c3f087911136)) (q (w 0xbb423984d309de 0x1e5a037c0130e86 0x234c045831b06d6 0xa5c1ee83db09a6) (w 0xc6c1b580ce8117 0x24e26987c30a62 0x1f843c8820f0565 0x1cdc05e878f0b76))) (q (q (w 0xa5c14c808b0126 0xbb41ed83dd00de 0x1d0c3ac872500e6 0x54004867b0026) (w 0x96449740098122 0x1a429f8565020e 0x760a4801c802b 0x1be14983a50a99)) (q (w 0x492045c02700fd 0x8ac0de81bb030e 0x1c41db409380ce 0xad409480468133) (w 0x11e0a2813f004e 0x20401382b503c1 0x33c3aa40818092 0x26c0f9836d02ce)))) (q (q (q (w 0x11c14e802708b2 0x205c0868081028a 0x22e43aa40278192 0x60c0da8167030a) (w 0x20c0a48028808f 0x11c0a9814f0266 0x4440698a7d02ee 0x29b44164027804e)) (q (w 0x17243d68a350716 0x250409c83090c5a 0x1c943a682db08b6 0x4c3a183750eb2) (w 0x12440f180268053 0x4c3a183f307ea 0x1d8400484d3009e 0x1d43fc40279052))) (q (q (w 0x11e004808714fa 0x182c31c88e301fd 0x70414b82990612 0xa416d845b057a) (w 0x1d6439280270e9a 0x1d0c39b83750e16 0x20a43b084d30026 0x21a013c699008e)) (q (w 0xf64016802307ea 0x9fc3aa819d00e6 0x1a6415580e90392 0x4c3a18009004e) (w 0x1f740af8412804f 0x19c1b6848500de 0x1cc02d837509a6 0x196a014c0a5078a))))) (q (q (q (q (w 0xfbc193802900b2 0x1c941ec84df07e2 0x20a43b086990eb2 0x1c2c11e83750796) (w 0xa601380130e86 0x168431c819f017d 0x12144cc815f0b06 0x134c033822b06da)) (q (w 0xdd42d583cb00b6 0x16cc049402d847a 0x1724305829f0926 0x57c01685830abe) (w 0x8ac1b6899900de 0xdd41e5805b09a6 0x1242016c485047a 0x4b426f813f011a))) (q (q (w 0xb432d8099023e 0x1a64004875900aa 0x4c3a1870b004e 0xb6033802c808f) (w 0x32404580890135 0x45c08882350052 0x1cdc016865b0012 0x1c2c41487610d32)) (q (w 0x1d640098743004e 0x1ac40b80468053 0x1cdc016865b0052 0x1d0c3ac88290ec2) (w 0x1c2c00980270012 0x1f404e812a8053 0xb432d80c900e2 0x1d6434c8a7d0e6e)))) (q (q (q (w 0x1c2c00980270e86 0xa441487610012 0x1240fc835a804f 0x1f040a2804b056e) (w 0xaac512827f07e6 0xa6004802701d2 0x1a6401483f51449 0x30c0214029804e)) (q (w 0xa407481150556 0x2601380090d32 0x19ba013c0770ced 0x1adc159402980ee) (w 0x1f0a016c4730f22 0xa640c98613039a 0xf1c1e284e9052e 0x1a840cb88630956))) (q (q (w 0xbb41ba823d01ba 0x11e18187448087 0x1a32025c04f0d25 0x19840514055809e) (w 0x4c004804703fa 0x16e009830680b3 0x4c39f81910e79 0x9b400680090006)) (q (w 0xc6c30485ca80cf 0x1f84114829f0fba 0xcb454083db07ba 0x11cc06288d30ab2) (w 0x1ae176818f09a6 0x152038c0770cbd 0x243202ac0090a22 0x1bfc0268653123e)))))))) (q (q (q (q (q (q (w 0x1cc4176854100d2 0xa402a85110006 0xa600480130e5a 0x1c1202ac05b0011) (w 0x1044011829d0e1e 0x8e00181630a22 0x342e482510085 0xbb41ba826d1386)) (q (w 0x13c3434043817a 0x2401180430a22 0xc402c802900aa 0x144402740238012) (w 0x8e011800900e2 0x243424982eb0621 0x19541b684730f7e 0x1c04160804d0446))) (q (q (w 0x1cf4034851100ce 0x16400987130e7e 0x2f400480030046 0x25c18a40318052) (w 0xa5c00a845f13aa 0x20e404285c50b76 0x144037878f0a36 0x1964269848506da)) (q (w 0x1c14160804d0446 0x1d4401c80690a22 0xdd405e80030e36 0x1cc02e84da802b) (w 0x35c0e2837509a6 0x1642a081ab0e0e 0x2f4011837500ae 0x8c01880150052)))) (q (q (q (w 0xe600480590052 0x88c15589990c89 0x1444160804d0576 0xc400a803900d2) (w 0x8c01480590012 0x1dc0358668802b 0xa60b1802702a2 0xa403b85110b7d)) (q (w 0x24009801500c6 0x1bfa004c02300b2 0x7b40fa401383fa 0x8e2a48146802b) (w 0x72014c6610e71 0x24047401d829e 0x24047867a8063 0x11dc38f827a8073))) (q (q (w 0x13617685248087 0xc2a028c7791189 0x157403081b90042 0x240b740218b3e) (w 0x15e004812e80ab 0x50a02cc0090275 0x240a6405b8012 0x18e00480e080c3)) (q (w 0x5b2033c00902d1 0x240ba406b8012 0x1c6004817880df 0x5fa03ac00902f9) (w 0x2405740778012 0x20600481a880fb 0x71a041c009016d 0x2429940858012))))) (q (q (q (q (w 0x226004829a810f 0x149a046c0090421 0x24029408f8012 0x24e004826280a7) (w 0x10203dc00900f5 0x240b540418012 0x26600480c6812f 0x27a04dc0090529)) (q (w 0x24066409d8012 0x286004810e813f 0x7fa01ac0090069 0x2410b40a58012) (w 0xf6004803c8157 0x802056c0090415 0x106452c40098012 0x15bc2b582eb0a3a))) (q (q (w 0xea40b940af81fe 0x8ec02c40b38976 0x3e40a4808a816f 0x1e00482b7000e) (w 0x22e07f831b0b39 0x8bc0ed82b50079 0xf9c02780f9000e 0x12d404280090166)) (q (w 0x2cc34c809f00ae 0x25e45004007814a 0x9f201ec39d0936 0x3544b040b3803e) (w 0x3c04986108173 0x2c04c80170dbe 0x1f420482fd05f2 0x3e45687368017)))) (q (q (q (w 0x1d52049c8ad0cf5 0x1c403f40bd915a 0x234503406f80de 0xb9c037802f00b2) (w 0x109c21580d30806 0xbe0c787e100a2 0xb7405d80af0719 0x28a42a9806b0002)) (q (w 0x2e428a88970452 0x14dc2ae859f0b76 0xf9c33d8069005e 0x1d6434c81bf0062) (w 0x63c007800d0816 0xa8414f829d08e6 0x2cc26980bd066a 0x10da000c8ad000e))) (q (q (w 0x10240c284710016 0x56c05b400b897e 0x24bc13480b10baa 0x122428e83b5082e) (w 0xc2c18682dd05ae 0x18b42b287ad0ffa 0x1d64006840b0c66 0xbe018867b00d2)) (q (w 0x1a64059800b0f65 0x1ae3c880010006 0xc34c800b0165 0xda44bb406f8002) (w 0x1e9c4258157076a 0x1a408385390a76 0x185c1c184ea80ff 0xa243f5826908c2)))))) (q (q (q (q (w 0x63403f80bb016a 0x4242fd8022815f 0x1ff430780b90cce 0x18b4317853f0aca) (w 0x1bc28080af0c66 0x1ac14f827304de 0xe3c006840b031a 0x1d6421180b309a6)) (q (w 0xc433d8069001e 0x1e4400380010006 0x225c24480648047 0x17142e085651096) (w 0x13aa035c2dd0716 0x14642b78a2b08c2 0x2ec035406f8a3a 0x166c17b802e80d7))) (q (q (w 0x90c035800500de 0x9d423c80d90942 0x1ecc3b38a6904f6 0x1c1c7800d1006) (w 0x1d6421180b309a6 0x400180310cf6 0x8c3c88779001e 0xa440318016800b)) (q (w 0xdcc0a0802f877a 0xc00c806b128e 0x3640374063897e 0x8a407f406b81aa) (w 0x1e9c2b18389112e 0x1a408385390a76 0x1640388016815f 0xcc05780b100fa)))) (q (q (q (w 0x8ec250824500de 0x1d64006806b04f2 0x21a00bc0310cf6 0x159444b80598da2) (w 0x11e403180170c66 0x2cc26984e30816 0x1a400787590812 0xf9c00380310cf6)) (q (w 0x1de400080030d32 0xa8414f829d0046 0x28a44194063800a 0x185c1c583550b8a) (w 0x1ac1b9802e80d7 0x251c03f814104e2 0x102c00c82dd0176 0x108c271838f001a))) (q (q (w 0x3c3ac84bf0812 0x1c018867b00d2 0x4001869907ce 0x1414f829d0046) (w 0x134c3c880630a02 0x27424640198166 0x169c2b286130372 0xda41a3830d0b52)) (q (w 0x1a40078019002e 0x1a6400380310cf6 0x8c3bc80010006 0x140400282a1053e) (w 0x2cc269879100c6 0x2f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035953822806491191),(1,2040039),(2,15238042047408471785527),(3,15369691176),(4,1876102),(5,69823915659891933262503975),(6,1491011),(7,1761364),(8,14631420108),(9,100063880339510),(10,202317521985581),(11,15238722098651001700407),(13,463926292795531286),(14,12483698728),(15,2072631),(16,1855521532135391237),(17,15238042047408471728167),(18,563006585048645692),(19,16710983704),(20,1015892),(21,11812569247),(22,15237573611468198821943),(24,153),(26,15369429032),(27,1261046930004410375),(28,2031640),(29,105015642783903),(30,495452588020785190),(31,563005484933226578),(32,15369388205),(33,68627683438511852894578252223651176470),(35,14362312790),(37,140752924229672),(38,463918594066292758),(39,17181171752),(40,15237506057471640518678),(41,15369494711),(42,1532068),(43,1458340),(44,6003855716194508479483868950364164),(45,1417349),(46,549495785227173967),(47,797224555286503566),(48,1343636),(49,15238042047408472186935),(50,1477227412390617093),(51,1499315),(54,495451490925387853),(55,4237311749177155947734855465183484447935217668),(57,6912983127),(58,1859748),(59,16644759606),(60,17181171857),(61,125906900476052),(64,136901949841543),(65,1458309),(66,2023588),(67,89471284000404110582022148),(68,477415099498610732),(69,34714767393886930360728036848781325863624875917358),(70,135805257162916),(71,477416199211638828),(72,2031740),(73,14429650968),(74,391843407305449497),(75,16778748063),(76,1220742),(77,229256563826773),(79,15369281576),(80,11611185192),(81,16913473660),(82,15504023592),(83,69122391349443170301140128658457288729),(84,100616455315591),(85,15301640216),(86,12214255640),(89,1015863),(92,10330559517483923038216),(96,137453652033695),(111,136903559790678),(115,549495786166476847),(121,1116993323573371012),(129,14021002745424701399048),(142,4612185977915450081338),(158,9076843046387410387110),(164,11879686184),(167,11879702568),(170,136904835899432),(171,1711554783766814797),(177,16710942744),(189,97317987590184),(192,1026915284114505769),(202,128104984256552),(208,127005875298344),(209,127004801294376),(214,135802438246559),(216,9445854497301872803881),(217,563006585048907817),(218,792724804889280552),(219,797232803100098601),(236,210014103363639),(242,33249260460539738191224854),(253,14631444625),(254,8322211925),(258,1657393387651047465),(275,495449840583925815),(283,1153058410315161640),(298,32039855016569794759639046),(308,222108194734179),(318,2064508),(323,32040039493021579400593414),(350,68726255485013),(354,4058770141607484588068),(360,30528587061574419771236372),(397,37782953658532082238308398),(400,2150150839503328814785093066481668),(406,2535563674877837207445473226784809),(410,549495783549231145),(418,180326282944580),(423,215427259534895281804759212052),(431,1076481271717822671),(434,71939277558301698171330705),(451,140745877807205),(474,6896281737245057883437319374520340),(502,136897587109989),(518,16980582615),(520,2039998),(523,32039670540121858879045636),(554,1333088032240377873),(561,61146637964376900790722446981525979140),(563,14020088513049668231213),(565,32039855025580842439712786),(571,15237402456538739040278),(577,16040706239),(578,5839118344),(615,20771337599840442171142085379954458628),(654,1823994134176776196),(671,3547417),(672,463918594066292761),(674,4612109404625277739030),(681,3252517),(685,9076798001589942640711),(690,3547433),(703,1950085029682249753),(709,3547447),(714,1153046859603542032),(731,14094443002827449352254),(745,1878068121400131634),(750,16980574422),(754,12618969110134265290759),(765,111233277801860082050605073),(775,3481969),(780,562999987039543351),(819,10330559509787341668357),(851,188022595969046),(900,1711436585126027349),(907,26297162157935633918795784),(916,262472003526792244406432153644),(943,14056914439506230026281),(954,3383639),(956,3383607),(962,196819494412375),(968,3383679),(982,3449173),(983,486444290797805585),(985,210015110414398),(1013,2150098843603716459575852614696964),(1022,3449161),(1023,1724912745834758182),(1025,1396149973036507155),(1039,208915598712924),(1045,1477224662940590105),(1052,37783433354950489835978772),(1067,12282364063),(1075,122060287877265),(1099,1333091880732508185),(1110,2040023),(1117,59378191638545),(1125,563006585048530982),(1146,126458199326803),(1195,1477290084553531417),(1196,1531292598890307652),(1210,32039854985043497655214096),(1219,16040730798),(1232,1477224662806372377),(1239,463918593596399633),(1246,463918596079534102),(1285,11474266673745844420628),(1300,1783483730447704105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1941a2836b0769 0x154c04382dd0176 0x1eb43fe88971452 0x5c319862d0aca) (w 0x1414f80630a02 0x3420587910046 0x1d6405984d3071e 0xc433d8069001e)) (q (w 0x1600380010006 0xe344ac83690115 0x5e16e80bb00ca 0x5c3f5820500dd) (w 0xe2a00cc187031a 0xb7405d830b0ab6 0xe9c1b489568047 0x9a42e98373082e))) (q (q (w 0x9dc06980230a3a 0x1ecc32086390b16 0x90c14f806909a6 0x102c0c6800b0032) (w 0x1d6425f8423001a 0x18242dd869907ce 0x167c08185370172 0x3c26980050c4e)) (q (w 0xc433d80690166 0x2e00380010006 0x20ac12a8385006d 0x122438484eb1342) (w 0x662698479090e 0x894034801700b1 0x1ffc0ec4017912e 0x6400b8243053e)))) (q (q (q (w 0x182405c800b112e 0x14dc2ae859f0b76 0x19ec03480050c4e 0x400187590062) (w 0x1c05984d3001e 0x1d0a000c00d0816 0x282c401400581be 0x1152003c0dd016a)) (q (w 0x13aa005c0510aba 0x189c304831b0116 0xf6c0168193053e 0x1cc17689bd03ca) (w 0x2943aa847300ba 0x37413e837509a6 0x1d0c2ee87370eb2 0x5e000800d0072))) (q (q (w 0x5540468511046d 0x5e04f80170033 0x25d2011c0010e85 0x18240ab81090bf6) (w 0x14dc2ae859f0b76 0xbe034800d0c4e 0x30400881fb06c9 0x10c32d84a910ce)) (q (w 0x11c408e85b71176 0xb9c23581850486 0x11dc13d82770f66 0xf6c01787790f22) (w 0x34003854507b2 0x121406e81010762 0x9f434c875900d2 0x1cdc2a087550812))))) (q (q (q (q (w 0x5c01c8023003e 0x15fc30a40118002 0x23c114801503e2 0x2e43338462802b) (w 0x18cc317853f0c1e 0x13fc18d801509da 0x1dd42f283950d4e 0x134c06e80950ef2)) (q (w 0xa7c1ba8069090a 0x5430c802e802b 0x121439b87590022 0x8c06e801f04fa) (w 0x5c006803900d2 0xf414e84108023 0x56002818f08e6 0xb4010829f0641))) (q (q (w 0xbb40268335065a 0x340b18027031e 0x400b8011002a 0xd3a00fc0b309a6) (w 0x1c2a280b1050e 0x2414e807b0066 0x1d4447a86930822 0x7c2a080dd0e62)) (q (w 0x4400180150166 0x1c2a000c001002e 0x62003c001115a 0x46000870b013e) (w 0x2b200ac0010d0d 0x8ac4d740178002 0x5c28880790c9e 0xc3828011002a)))) (q (q (q (w 0x400387010e16 0x6da003c0350003 0x3dc0d2804900be 0x1c00482b70152) (w 0x4033804100a6 0x20400440078d32 0x6000800700a6 0x6d2003c05b0075)) (q (w 0x1a42004c1490142 0x7dc0c040118002 0xac0508060802b 0x22b43a640178132) (w 0x7e01880928033 0x1a4a010c0310ced 0x28a00dc68d0036 0x8e0238091081a))) (q (q (w 0x29a00cc0010031 0x3c16d82bd0136 0x7c45687590e16 0x8c00c845b001a) (w 0x22b41368076801f 0xfb4011400f801e 0x3c3a180050e76 0x5442b40058002)) (q (w 0x4033808300ae 0x140fe8028801f 0xa740448024802b 0x6601582b703d2) (w 0x74162815b00a9 0x39c11380190446 0x116c2698473080a 0x261c1af4019802a)))))) (q (q (q (q (w 0xec421b83c30906 0x2405880451072 0x68c0308075010a 0x5c15b81d70142) (w 0x116c269838f0056 0x1439b83750e9a 0x5ec09e40098002 0x6b402a84ad032a)) (q (w 0x53c00e82b5012e 0x13c00c87550012 0x40439b83750d32 0xe43ac870b0e9a) (w 0x260008015000a 0xe1c000804f0d21 0xc00a85110096 0x1c5a004c009002b))) (q (q (w 0x2ec05a8485099e 0xb4403482db007e 0x1d643a6873706ea 0x2400680050072) (w 0x1ca200bc0010166 0xa7c40f846700da 0x1014073875f1196 0x11cc0c781b3066a)) (q (w 0x2ac010816308b6 0x134c004800d000a 0x3600080170166 0x11cc0c7800b0b29) (w 0x1406e87470022 0x1ebc398400b8002 0x6c03c83870cb2 0x374288800b08b6)))) (q (q (w 0x2cc00b8003001a 0x4a004c009000a 0xc2888705070e 0x14004870b0e06) (w 0x1c07940098002 0x68414282810d32 0x17f43c287550982 0x19c00287370136)) (q (w 0x4048874d0012 0x140078698800b 0x1e00a80058012 0x12f400185110361) (w 0x40038009000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h63 h64 h78 h80 h92 h94 h96 h100 h106 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u112 (R Z2487 u80 80) 112),Z3789⟩,⟨(R u78 Z288 78),(R Z1389 u92 92),Z2851,(R Z3962 u15 15)⟩,⟨Z565,(R Z1814 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4055⟩,⟨Z932,(R u121 Z2106 121),Z3572,Z932⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R Z2593 u122 122),Z3861⟩,⟨(R Z405 u80 80),(R u63 Z1571 63),(R u57 Z2928 57),Z3983⟩,⟨(R u78 Z647 78),(R u101 Z1898 101),Z3328,Z4093⟩,⟨Z971,Z2219,Z3653,Z971⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R (R Z2694 u100 100) u120 120),Z3886⟩,⟨(R Z480 u14 14),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u121 Z3040 121),Z4007⟩,⟨(R Z773 u80 80),Z1958,Z3443,Z4128⟩,⟨Z1021,Z2325,Z3712,Z1021⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1314 u28 28) u58 58),(R u56 Z2768 56),Z3920⟩,⟨Z532,Z1737,(R Z3155 u127 127),(R Z4031 u60 60)⟩,⟨Z897,(R u101 Z1999 101),Z3510,(R Z4165 u60 60)⟩,⟨(R u85 Z1068 85),(R u112 Z2409 112),Z3754,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1133 21),(R u121 Z2516 121),Z3826⟩,⟨Z331,Z1393,(R u56 Z2869 56),(R Z3967 u15 15)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u63 (R Z3237 u59 59) 63),Z4060⟩,⟨Z942,(R (R Z2140 u44 44) u58 58),Z3578,Z942⟩⟩,⟨⟨(R u65 Z66 65),(R u56 Z1195 56),(R (R Z2618 u52 52) u59 59),Z3874⟩,⟨(R u65 Z434 65),(R u96 Z1584 96),(R u121 Z2937 121),Z3990⟩,⟨(R u78 Z702 78),(R u37 Z1906 37),Z3337,Z4099⟩,⟨Z981,(R u112 Z2255 112),Z3660,Z981⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u78 Z496 78),(R u37 (R u1 Z1677 1) 37),(R (R Z3100 u92 92) u122 122),Z4013⟩,⟨Z830,(R u37 Z1970 37),Z3471,Z4142⟩,⟨(R Z1036 u92 92),(R (R Z2351 u14 14) u48 48),Z3718,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1339 u94 94) u122 122),Z2796,Z3924⟩,⟨Z544,(R u36 Z1770 36),Z3178,Z4037⟩,⟨Z903,(R u56 (R u36 Z2017 36) 56),Z3519,Z903⟩,⟨Z1076,(R u112 Z2417 112),Z3769,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z344,(R u85 Z1490 85),(R u56 (R Z2882 u52 52) 56),(R Z3973 u15 15)⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1876 37),(R u112 (R u96 Z3309 96) 112),(R Z4082 u106 106)⟩,⟨Z946,Z2188,Z3610,Z946⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1216 96),Z2643,Z3878⟩,⟨Z459,Z1596,(R u121 Z2941 121),(R Z3996 u106 106)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u37 Z1911 37),Z3410,(R Z4117 u106 106)⟩,⟨Z989,(R (R Z2273 u100 100) u106 106),Z3666,Z989⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R Z509 u106 106),(R u101 (R u65 Z1703 65) 101),Z3105,Z4020⟩,⟨(R u21 (R u1 Z849 1) 21),Z1983,Z3488,Z4148⟩,⟨(R Z1040 u92 92),(R u78 Z2365 78),Z3724,(R Z1040 u92 92)⟩⟩,⟨⟨Z178,Z1353,Z2806,Z3930⟩,⟨Z548,(R u36 Z1775 36),(R (R Z3184 u58 58) u64 64),Z4043⟩,⟨Z922,(R u112 Z2052 112),Z3525,Z922⟩,⟨(R u21 Z1081 21),(R u112 Z2466 112),Z3776,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1167 85),(R Z2588 u122 122),Z3835⟩,⟨Z385,Z1518,(R u57 Z2924 57),(R (R Z3978 u15 15) u60 60)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1890 101),Z3321,Z4088⟩,⟨Z959,(R (R Z2195 u44 44) u59 59),Z3635,Z959⟩⟩,⟨⟨(R u1 Z102 1),(R Z1231 u120 120),Z2675,Z3882⟩,⟨Z473,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u121 Z3027 121),Z4002⟩,⟨Z763,(R u101 Z1937 101),Z3433,(R Z4122 u106 106)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2299,Z3684,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z150 36),Z1305,Z2753,Z3911⟩,⟨Z520,(R u36 Z1724 36),(R u63 (R u57 Z3117 57) 63),Z4026⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1988 101),Z3501,(R Z4156 u60 60)⟩,⟨(R u85 Z1061 85),Z2382,Z3742,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1365 u28 28) u59 59),(R u63 (R u56 Z2814 56) 63),Z3935⟩,⟨Z556,Z1808,(R (R Z3209 u94 94) u122 122),Z4048⟩,⟨Z926,(R u57 Z2074 57),Z3566,Z926⟩,⟨(R u85 Z1105 85),(R u112 (R Z2483 u80 80) 112),Z3783,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1128 u94 94),Z2488,Z3791⟩,⟨(R u78 Z291 78),(R Z1390 u92 92),(R (R Z2856 u120 120) u127 127),(R Z3963 u15 15)⟩,⟨Z566,(R u36 Z1819 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4057⟩,⟨Z934,Z2124,Z3574,Z934⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2594,Z3866⟩,⟨(R u1 Z408 1),(R (R Z1574 u15 15) u32 32),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩,⟨(R u78 Z648 78),(R u101 Z1901 101),Z3331,Z4094⟩,⟨Z972,Z2220,Z3654,Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),(R (R Z2696 u100 100) u120 120),Z3895⟩,⟨(R u78 Z486 78),Z1659,(R u121 Z3041 121),Z4008⟩,⟨(R Z774 u80 80),(R u37 Z1959 37),Z3447,(R Z4130 u60 60)⟩,⟨Z1028,Z2329,Z3713,Z1028⟩⟩,⟨⟨Z158,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u56 Z2769 56),Z3921⟩,⟨Z539,Z1757,Z3158,Z4032⟩,⟨Z898,(R u101 Z2000 101),Z3512,Z898⟩,⟨(R u85 Z1069 85),(R u112 Z2412 112),Z3756,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1140 21),Z2541,Z3827⟩,⟨Z334,(R u21 Z1449 21),(R u56 Z2875 56),(R Z3968 u15 15)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u112 Z3302 112),(R Z4062 u60 60)⟩,⟨Z943,(R (R Z2141 u44 44) u58 58),Z3579,Z943⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1201 56),(R (R Z2619 u52 52) u59 59),Z3875⟩,⟨(R u65 Z437 65),(R u96 Z1585 96),(R u121 Z2938 121),Z3991⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1907 37),Z3339,Z4100⟩,⟨Z982,(R u112 Z2256 112),Z3661,Z982⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u78 Z497 78),(R u37 (R u1 Z1678 1) 37),(R (R Z3101 u92 92) u122 122),Z4014⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1971 37),Z3472,Z4143⟩,⟨(R Z1037 u92 92),(R (R Z2353 u14 14) u48 48),Z3719,(R Z1037 u92 92)⟩⟩,⟨⟨Z172,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2797,Z3926⟩,⟨Z545,(R u36 Z1771 36),(R (R Z3179 u58 58) u64 64),(R Z4039 u106 106)⟩,⟨Z906,(R u56 (R u36 Z2023 36) 56),Z3521,Z906⟩,⟨(R u21 Z1077 21),Z2421,Z3773,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R (R Z2565 u52 52) u58 58),Z3831⟩,⟨(R Z349 u69 69),(R u85 Z1493 85),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3974 u15 15)⟩,⟨(R Z613 u80 80),(R u37 Z1885 37),Z3317,Z4083⟩,⟨Z954,(R (R Z2191 u44 44) u59 59),Z3613,Z954⟩⟩,⟨⟨Z88,(R u96 Z1219 96),Z2644,Z3879⟩,⟨Z462,(R Z1605 u127 127),(R u121 Z2943 121),Z3997⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u37 Z1913 37),Z3412,(R Z4118 u106 106)⟩,⟨Z990,(R u37 Z2278 37),Z3668,Z990⟩⟩,⟨⟨Z139,Z1293,(R u101 (R u85 Z2742 85) 101),(R Z3907 u106 106)⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u63 (R u57 Z3106 57) 63),Z4021⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),Z3491,Z4149⟩,⟨(R Z1041 u92 92),(R u112 Z2369 112),Z3733,(R Z1041 u92 92)⟩⟩,⟨⟨Z179,Z1358,(R u63 (R u56 Z2811 56) 63),Z3932⟩,⟨Z550,Z1782,(R Z3205 u122 122),Z4044⟩,⟨Z923,Z2064,Z3545,Z923⟩,⟨(R u21 Z1083 21),(R u112 Z2467 112),Z3778,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R Z2589 u122 122),Z3837⟩,⟨(R Z400 u80 80),(R (R Z1521 u14 14) u32 32),(R u57 Z2925 57),(R Z3979 u15 15)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1892 101),Z3322,Z4089⟩,⟨Z962,Z2205,Z3644,Z962⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2677,Z3883⟩,⟨Z474,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u121 Z3028 121),Z4003⟩,⟨Z764,(R u101 Z1940 101),Z3436,Z4125⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z2317 101),Z3707,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1310 u28 28) u58 58),(R u56 Z2764 56),(R Z3915 u60 60)⟩,⟨Z521,(R u36 Z1726 36),(R u63 (R u57 Z3118 57) 63),Z4027⟩,⟨Z883,(R u101 Z1996 101),Z3505,(R Z4157 u60 60)⟩,⟨(R u85 Z1062 85),(R u63 Z2394 63),Z3745,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1366 u28 28) u59 59),(R u63 (R u56 Z2815 56) 63),(R Z3937 u60 60)⟩,⟨Z557,Z1809,(R (R Z3210 u94 94) u122 122),Z4051⟩,⟨Z927,(R u57 Z2076 57),Z3568,Z927⟩,⟨(R u85 Z1106 85),(R u112 (R Z2484 u80 80) 112),Z3784,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),(R u57 Z2490 57),Z3792⟩,⟨(R u78 Z293 78),(R Z1391 u92 92),(R u56 Z2862 56),(R Z3964 u15 15)⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1822 36),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4058⟩,⟨Z936,Z2135,Z3575,Z936⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1189 56),(R (R Z2615 u52 52) u59 59),Z3868⟩,⟨(R u1 Z411 1),(R u96 Z1580 96),(R u121 Z2935 121),Z3985⟩,⟨Z656,(R u101 (R Z1904 u69 69) 101),Z3333,(R Z4097 u60 60)⟩,⟨Z979,Z2221,Z3656,Z979⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),(R (R Z2698 u100 100) u120 120),(R Z3897 u15 15)⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z3095,(R Z4011 u60 60)⟩,⟨(R Z775 u80 80),(R u37 Z1960 37),Z3449,Z4131⟩,⟨Z1031,Z2335,Z3715,Z1031⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2770,Z3922⟩,⟨Z542,(R (R Z1760 u100 100) u106 106),Z3166,Z4034⟩,⟨Z899,Z2009,Z3515,Z899⟩,⟨(R u85 Z1073 85),(R u112 Z2413 112),Z3763,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),Z2551,Z3828⟩,⟨Z335,(R u21 Z1461 21),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3970 u15 15) u106 106)⟩,⟨Z595,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u96 Z3303 96),Z4063⟩,⟨Z944,(R (R Z2143 u44 44) u58 58),Z3598,Z944⟩⟩,⟨⟨(R u65 Z69 65),(R Z1203 u32 32),Z2641,Z3876⟩,⟨(R u65 Z446 65),(R u96 Z1587 96),(R u121 Z2939 121),Z3992⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1908 37),Z3341,(R Z4114 u106 106)⟩,⟨Z983,Z2259,Z3663,Z983⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨Z499,(R u101 (R u65 Z1692 65) 101),(R (R Z3102 u92 92) u122 122),Z4017⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),Z3473,(R Z4145 u60 60)⟩,⟨Z1038,(R u112 Z2358 112),Z3721,Z1038⟩⟩,⟨⟨Z173,Z1341,(R Z2802 u120 120),Z3927⟩,⟨Z546,(R u36 Z1773 36),(R (R Z3180 u58 58) u64 64),Z4040⟩,⟨Z908,(R u56 (R u36 Z2030 36) 56),Z3522,Z908⟩,⟨(R u21 Z1078 21),(R Z2434 u127 127),Z3774,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1158 85),(R (R Z2567 u52 52) u58 58),Z3832⟩,⟨Z353,(R Z1496 u94 94),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3975 u15 15)⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 (R Z1888 u5 5) 37),Z3318,Z4084⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3620,Z956⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1222 96),Z2645,Z3880⟩,⟨Z463,(R u96 Z1641 96),(R u121 Z2944 121),Z3998⟩,⟨Z761,(R u101 Z1933 101),Z3415,(R Z4119 u106 106)⟩,⟨Z992,(R u37 Z2287 37),Z3670,Z992⟩⟩,⟨⟨Z141,Z1294,(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z515,Z1712,(R u57 Z3111 57),(R Z4023 u106 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3495,(R Z4151 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 (R u78 Z2370 78) 112),Z3735,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z181,(R (R Z1363 u28 28) u59 59),(R u56 Z2812 56),Z3933⟩,⟨Z551,Z1785,(R (R Z3206 u94 94) u122 122),Z4045⟩,⟨Z924,(R u57 Z2067 57),Z3563,Z924⟩,⟨(R u21 Z1085 21),(R u112 Z2473 112),Z3780,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1169 85),(R Z2591 u122 122),Z3840⟩,⟨(R Z401 u80 80),Z1553,(R u57 Z2926 57),Z3981⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1894 101),Z3325,Z4090⟩,⟨Z967,Z2217,Z3651,Z967⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2682,Z3884⟩,⟨Z475,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z3029 121),Z4004⟩,⟨(R Z771 u80 80),(R u101 Z1941 101),Z3437,Z4126⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2320 101),Z3708,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z155,(R (R Z1311 u28 28) u58 58),(R u56 Z2765 56),Z3916⟩,⟨Z522,(R u36 Z1727 36),(R u121 Z3137 121),Z4028⟩,⟨Z894,(R u101 Z1997 101),Z3508,Z4158⟩,⟨(R u85 Z1064 85),(R u63 Z2399 63),Z3746,(R u85 Z1064 85)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1367 u59 59),(R u63 Z2823 63),Z3938⟩,⟨Z560,Z1811,(R u63 Z3227 63),Z4052⟩,⟨Z929,(R u57 Z2080 57),Z3569,Z929⟩,⟨(R u85 Z1108 85),(R u112 (R Z2485 u80 80) 112),Z3786,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),Z2511,Z3823⟩,⟨(R Z296 u69 69),(R Z1392 u92 92),(R u56 Z2863 56),(R Z3965 u15 15)⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1831 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4059⟩,⟨Z941,(R (R Z2138 u44 44) u58 58),Z3577,Z941⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1192 56),(R (R Z2616 u52 52) u59 59),Z3873⟩,⟨Z429,(R u96 Z1582 96),(R u121 Z2936 121),Z3986⟩,⟨(R Z670 u69 69),Z1905,Z3335,(R Z4098 u60 60)⟩,⟨Z980,Z2222,Z3658,Z980⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1265 121),Z2700,Z3898⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R Z3099 u122 122),(R Z4012 u60 60)⟩,⟨(R (R (R (R Z801 u14 14) u15 15) u32 32) u48 48),(R u37 Z1969 37),Z3470,Z4141⟩,⟨Z1034,Z2346,Z3716,Z1034⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u92 92) u122 122),Z2771,Z3923⟩,⟨Z543,Z1765,Z3168,Z4036⟩,⟨Z901,Z2011,Z3517,Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u112 Z2415 112),Z3767,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z343,(R u85 Z1488 85),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3971 u15 15)⟩,⟨Z600,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u112 (R u96 Z3306 96) 112),(R Z4081 u106 106)⟩,⟨Z945,Z2170,Z3608,Z945⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1213 96),Z2642,Z3877⟩,⟨Z455,Z1591,(R u121 Z2940 121),(R Z3995 u106 106)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u37 Z1910 37),Z3401,(R Z4116 u106 106)⟩,⟨Z985,(R u112 Z2268 112),Z3665,Z985⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),(R u37 (R u21 Z2720 21) 37),Z3902⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1698 65) 101),(R (R Z3104 u92 92) u122 122),Z4018⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1974 37),Z3475,Z4146⟩,⟨(R Z1039 u92 92),(R u112 (R u78 Z2359 78) 112),Z3722,(R Z1039 u92 92)⟩⟩,⟨⟨Z175,Z1352,(R Z2803 u120 120),(R Z3929 u106 106)⟩,⟨Z547,(R u36 Z1774 36),(R (R Z3181 u58 58) u64 64),Z4042⟩,⟨Z920,(R u112 Z2046 112),Z3524,Z920⟩,⟨(R u21 Z1080 21),(R u112 Z2462 112),Z3775,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),Z2580,Z3833⟩,⟨Z359,Z1507,(R u57 Z2923 57),(R Z3976 u15 15)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1889 101),Z3319,Z4087⟩,⟨Z957,(R (R Z2194 u44 44) u59 59),Z3632,Z957⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1225 96),Z2646,Z3881⟩,⟨Z469,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R u121 Z2945 121) u122 122),Z4001⟩,⟨Z762,(R u101 Z1934 101),Z3432,(R (R Z4121 u60 60) u106 106)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z2291 37),Z3680,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z149,Z1296,(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨Z516,(R u36 Z1723 36),(R u57 Z3112 57),Z4024⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),Z3500,Z4152⟩,⟨(R u85 Z1060 85),(R u112 (R u78 Z2371 78) 112),Z3737,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,(R (R Z1364 u28 28) u59 59),(R u56 Z2813 56),Z3934⟩,⟨Z555,Z1791,(R (R Z3207 u94 94) u122 122),(R Z4047 u60 60)⟩,⟨Z925,(R u57 Z2070 57),Z3564,Z925⟩,⟨(R u85 Z1103 85),(R u112 Z2478 112),Z3782,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R Z2592 u122 122),Z3854⟩,⟨(R Z403 u80 80),(R u63 Z1566 63),(R u57 Z2927 57),Z3982⟩,⟨(R u78 Z645 78),(R u101 Z1896 101),Z3327,Z4092⟩,⟨Z970,Z2218,Z3652,Z970⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),Z2688,Z3885⟩,⟨Z479,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u121 Z3039 121),Z4006⟩,⟨(R Z772 u80 80),Z1957,Z3439,Z4127⟩,⟨Z1016,(R u101 Z2322 101),Z3710,Z1016⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1312 u28 28) u58 58),(R u56 Z2767 56),(R Z3919 u15 15)⟩,⟨Z528,Z1729,(R u121 Z3138 121),Z4029⟩,⟨Z896,(R u101 Z1998 101),Z3509,Z4159⟩,⟨(R u85 Z1066 85),(R (R Z2404 u15 15) u48 48),Z3752,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1388 u92 92),(R u63 Z2824 63),(R Z3961 u15 15)⟩,⟨Z562,(R Z1813 u100 100),(R u63 Z3231 63),(R Z4054 u106 106)⟩,⟨Z930,(R u121 Z2102 121),Z3570,Z930⟩,⟨(R u85 Z1109 85),(R u112 (R Z2486 u80 80) 112),Z3787,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
