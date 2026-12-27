import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2694588 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 7449485359) (lf 14967070875) (lf 3547567)) (node (lf 13758472325) (lf 1396146124410372118) (lf 136905372803301) (lf 3391869)) (node (lf 14698373275) (lf 1859779) (lf 132507057856689) (lf 16107462768)) (node (lf 100617059377319) (lf 14027448519) (lf 141303956250849) (lf 131956697071716))) (node (node (lf 4630814725) (lf 7583703087) (lf 122609976598687) (lf 3490125)) (node (lf 936845489248256140) (lf 101717040857256) (lf 68727060930661) (lf 11275468840)) (node (lf 122608365592731) (lf 127008023109831) (lf 1666398938913718322) (lf 138549740404776)) (node (lf 1333091880732508196) (lf 132505178595473) (lf 3547567) (lf 16913465468))) (node (node (lf 9597689991) (lf 3691421747) (lf 1603340847750594628) (lf 3514795)) (node (lf 12147925139) (lf 4094124085) (lf 130307497500845) (lf 12080889908)) (node (lf 1859747) (lf 745549) (lf 2056315) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 14161584277) (lf 3227943) (lf 8560118009301034123400))) (node (node (lf 73733) (lf 1387137825643986964) (lf 1612345298024710182) (lf 3285391)) (node (lf 100615985488007) (lf 516155) (lf 132507191861423) (lf 12214255651)) (node (lf 99517413499013) (lf 7315628109) (lf 141304224768237) (lf 126458199326806)) (node (lf 7315267629) (lf 999917878962176150) (lf 3424565) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 191321265094732) (lf 3375433)) (node (lf 96217938927759) (lf 101717107957911) (lf 1080992019110461608) (lf 3506557)) (node (lf 12684845197) (lf 1459221259950268420) (lf 9445818464107210014928) (lf 16912769148)) (node (lf 127005875314855) (lf 14966972615) (lf 3162371) (lf 15772467302))) (node (node (lf 13221568645) (lf 11216124826914795126824) (lf 141302345490641) (lf 3359063)) (node (lf 1543675923) (lf 4094124083) (lf 68727060930605) (lf 14362476630)) (node (lf 999903581552459926) (lf 1035945575865442498) (lf 1859795) (lf 15033860148)) (node (lf 97318121824421) (lf 132506252353681) (lf 3293461) (lf 97318121824421))) (node (node (lf 10134610055) (lf 3691405331) (lf 130307766132933) (lf 3457381)) (node (lf 12147925125) (lf 8389107765) (lf 9298226494919463764140) (lf 1835166)) (node (lf 29139809902597) (lf 1794253) (lf 1007707) (lf 16644489270)) (node (lf 1433773) (lf 118761350267028) (lf 3424553) (lf 1433773))) (node (node (lf 92918464454789) (lf 103916265447589) (lf 131407143297191) (lf 3441009)) (node (lf 963857191810515078) (lf 4228309039) (lf 1974385) (lf 14362001443)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 1153060609606910140) (lf 16644751446)) (node (lf 11879686285) (lf 15101272279) (lf 3408183) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 11745419407) (lf 6376087639) (lf 3490121)) (node (lf 113811198828687) (lf 855785096552530070) (lf 909419) (lf 3408255)) (node (lf 12617728148) (lf 15369543813) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 127005338427527) (lf 14966972559) (lf 3252619) (lf 16107044971))) (node (node (lf 13221666949) (lf 97318390276241) (lf 140752589668568) (lf 3490135)) (node (lf 10403111059) (lf 12685107355) (lf 110016824868412175078228012) (lf 1179755)) (node (lf 1335331) (lf 5436399685) (lf 141303956185273) (lf 15772057652)) (node (lf 128104984289447) (lf 6107619411) (lf 3522841) (lf 128104984289447))) (node (node (lf 13355901063) (lf 12550856883) (lf 1062977070778040516) (lf 3424615)) (node (lf 3691175943) (lf 139100906021045) (lf 62129856897071) (lf 1925278)) (node (lf 55528894275589) (lf 1794243) (lf 16846119099) (lf 15302418532)) (node (lf 1433763) (lf 52232641470535) (lf 3162411) (lf 1433763))) (node (node (lf 1155085) (lf 846777897163571348) (lf 1071984270166769830) (lf 3539313)) (node (lf 153933104447496) (lf 105015844126878) (lf 1657386792662171728) (lf 15301640227)) (node (lf 56628003282983) (lf 5436465223) (lf 7449862207) (lf 1835115)) (node (lf 15906218149) (lf 136354476007638) (lf 3522871) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 123710025162959) (lf 3244363)) (node (lf 97316510998665) (lf 101717107974313) (lf 1958123) (lf 3539327)) (node (lf 105014032031895) (lf 6912925767) (lf 1007667) (lf 11275165736)) (node (lf 8486285992611741450374) (lf 7583965261) (lf 3350935) (lf 16912449643))) (node (node (lf 1543626759) (lf 797232803100295312) (lf 1859683) (lf 3178845)) (node (lf 3556941829) (lf 12550824091) (lf 139104396091597) (lf 16912613500)) (node (lf 811043) (lf 1477224662940811272) (lf 140754200363192) (lf 13087719478)) (node (lf 6789194545579406164104) (lf 1728659) (lf 3178789) (lf 6789194545579406164104))) (node (node (lf 2751537159) (lf 33538661834789) (lf 1892455) (lf 3178861)) (node (lf 47832446984199) (lf 16980091061) (lf 7449927727) (lf 11274616867)) (node (lf 125905692598437) (lf 6241787981) (lf 1711436586065690684) (lf 2031811)) (node (lf 1925307) (lf 1540278906820018198) (lf 3326251) (lf 1925307))) (node (node (lf 11611021453) (lf 1499191) (lf 128108608659625) (lf 3449251)) (node (lf 155037179789339) (lf 175926021685296) (lf 141303419363565) (lf 1925155)) (node (lf 56628540203047) (lf 5302181903) (lf 210014103650366) (lf 16913268860)) (node (lf 8707709976289488437388) (lf 6376087579) (lf 3408193) (lf 8707709976289488437388))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 16846119067) (lf 3178821)) (node (lf 13758734477) (lf 1396149973036613654) (lf 132506789388457) (lf 3416479)) (node (lf 102815008776339) (lf 1613893) (lf 132507057660081) (lf 2031651)) (node (lf 96218610196615) (lf 14966989007) (lf 141304157634800) (lf 16644866148))) (node (node (lf 9463472261) (lf 3288703017) (lf 1008928926708973774) (lf 3359055)) (node (lf 936845489248256136) (lf 136351858475188) (lf 62129722662989) (lf 12080775220)) (node (lf 105014031999119) (lf 118211393151111) (lf 2056419) (lf 100067638165556)) (node (lf 1333088032240467976) (lf 132506252353741) (lf 3383707) (lf 1333088032240467976))) (node (node (lf 10134560903) (lf 3959857203) (lf 1603340847750594596) (lf 3375461)) (node (lf 12147925125) (lf 8389107771) (lf 139104127393965) (lf 12215107638)) (node (lf 1351717) (lf 1486246157188972620) (lf 1024123) (lf 12214689846)) (node (lf 8560118009301034107016) (lf 14564237461) (lf 3309863) (lf 8560118009301034107016))) (node (node (lf 2751537157) (lf 1387141674136010772) (lf 1612349146650951718) (lf 3342703)) (node (lf 118208171532423) (lf 516151) (lf 131407143362735) (lf 12215148598)) (node (lf 125906229502117) (lf 100344827939109294114897932) (lf 139105067180221) (lf 14362173526)) (node (lf 7315234853) (lf 972895731106496662) (lf 3473717) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 11879702671) (lf 191323345494106) (lf 3408201)) (node (lf 113810124972175) (lf 105015777091735) (lf 1117024664621449384) (lf 3539325)) (node (lf 12684796045) (lf 15369609413) (lf 9445818464107210014896) (lf 98967321215016)) (node (lf 127004935774343) (lf 16040714439) (lf 3187075) (lf 131956831289446))) (node (node (lf 11074117765) (lf 97318524493969) (lf 141302345441489) (lf 3408215)) (node (lf 82814444134824463330082835) (lf 94905178124558541550665754) (lf 68726792429645) (lf 1835152)) (node (lf 999903581552459918) (lf 963883583311200390) (lf 1859763) (lf 125356405981236)) (node (lf 101716168335525) (lf 1080987069898670284) (lf 3375385) (lf 101716168335525))) (node (node (lf 11208351879) (lf 12282405043) (lf 130307766132901) (lf 3539301)) (node (lf 1237015) (lf 8389107757) (lf 1957999) (lf 15302115428)) (node (lf 55528894308389) (lf 1695939) (lf 1007675) (lf 138550679928886)) (node (lf 1417379) (lf 14094467220) (lf 3457321) (lf 1417379))) (node (node (lf 92368171745412) (lf 103916265447573) (lf 1071984270166999238) (lf 3457393)) (node (lf 188437) (lf 105015911309471) (lf 62129856946257) (lf 14362632278)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 140754468946108) (lf 138552827412566)) (node (lf 15906250925) (lf 16711885015) (lf 3424567) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 6376054863) (lf 3539273)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 876643) (lf 3441023)) (node (lf 12617728140) (lf 1026932878448541828) (lf 9445818463007429755056) (lf 15033761832)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 3260675) (lf 16108052592))) (node (node (lf 13221798021) (lf 132503030833321) (lf 140752589668560) (lf 3539287)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 139104396091621) (lf 1925264)) (node (lf 303139) (lf 4765294601) (lf 141303956054201) (lf 131953475846196)) (node (lf 101716168335497) (lf 5839151123) (lf 3195163) (lf 101716168335497))) (node (node (lf 13356032135) (lf 12282388627) (lf 1062977070778040484) (lf 3457383)) (node (lf 5838659591) (lf 16980091067) (lf 7584211023) (lf 16107421808)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 1135045110511911098) (lf 15436636262)) (node (lf 1532079) (lf 52232641372183) (lf 3195179) (lf 1532079))) (node (node (lf 9731940485) (lf 828761849185206420) (lf 1071983720075411622) (lf 3359091)) (node (lf 1269787) (lf 4228358193) (lf 1657386792662171696) (lf 15302156388)) (node (lf 30239321546759) (lf 7449747535) (lf 210014909087838) (lf 1925344)) (node (lf 12684992653) (lf 1794139) (lf 3391803) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 123710025162911) (lf 3260747)) (node (lf 792713258540826760) (lf 136901614297269) (lf 1925347) (lf 1294480)) (node (lf 122606218076311) (lf 5839052807) (lf 811091) (lf 15771959336)) (node (lf 1384489) (lf 1513271052884099148) (lf 3416479) (lf 16913358972))) (node (node (lf 2617434119) (lf 1080961229026328744) (lf 6913040483) (lf 3277149)) (node (lf 1243022085866012676) (lf 16845856923) (lf 139104396091565) (lf 1294371)) (node (lf 1351843) (lf 180324605132808) (lf 140754200232120) (lf 117659958689846)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 3227941) (lf 8560118009301034123428))) (node (node (lf 73735) (lf 33538661720085) (lf 61029808136231) (lf 3309933)) (node (lf 100615985488019) (lf 16980091053) (lf 110620845065368920025317422) (lf 11275624488)) (node (lf 99517145063557) (lf 7315529805) (lf 1711436586065559612) (lf 16913031292)) (node (lf 1053944579064430754) (lf 1540282755446259734) (lf 3211569) (lf 1053944579064430754))) (node (node (lf 13758505101) (lf 34638307680295) (lf 136905372803303) (lf 3187075)) (node (lf 10671579283) (lf 1614019) (lf 132507192107217) (lf 1335403)) (node (lf 56628540137479) (lf 7449862223) (lf 141304224751857) (lf 126459138850916)) (node (lf 1433647) (lf 104576584825608357357961242) (lf 3473729) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 1126021967331868826) (lf 3227973)) (node (lf 87420906365063) (lf 105015777091763) (lf 136904835899561) (lf 3441021)) (node (lf 981886983952621714) (lf 6778626117) (lf 141303419314353) (lf 2031779)) (node (lf 127005338443943) (lf 16040730831) (lf 141304157569248) (lf 138553766936676))) (node (node (lf 10000343173) (lf 7583703085) (lf 1004422578034032798) (lf 3457359)) (node (lf 936845489248239752) (lf 136351858475176) (lf 62129722662957) (lf 12214992950)) (node (lf 855771350710796430) (lf 127007486173319) (lf 2056403) (lf 13087703092)) (node (lf 1333091880732508168) (lf 123709085556881) (lf 3358995) (lf 1333091880732508168))) (node (node (lf 11208302727) (lf 3557187603) (lf 1603336999258325028) (lf 3391845)) (node (lf 1220741) (lf 68723570860085) (lf 8855504637150434525356) (lf 1597598)) (node (lf 29140078370853) (lf 1695949) (lf 8389615707) (lf 15772074038)) (node (lf 385069) (lf 14497235140) (lf 3375401) (lf 385069))) (node (node (lf 335881) (lf 103916265447603) (lf 131407277777063) (lf 3375473)) (node (lf 118209782210711) (lf 516143) (lf 1080995317913600174) (lf 1597475)) (node (lf 125906229436549) (lf 14027432133) (lf 141304224653501) (lf 15772336214)) (node (lf 11879686309) (lf 999917878962077846) (lf 3522869) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 191323345494092) (lf 3424585)) (node (lf 113811198713999) (lf 101717107859607) (lf 1925227) (lf 3359103)) (node (lf 103364428988556) (lf 13758931077) (lf 8892402629997261095088) (lf 100066832859176)) (node (lf 100617059360903) (lf 13893165199) (lf 3195139) (lf 16644882534))) (node (node (lf 13221601413) (lf 132503030849705) (lf 1153045214564909264) (lf 3424599)) (node (lf 10134659219) (lf 12819341499) (lf 68726792429613) (lf 15302000740)) (node (lf 999903581552427150) (lf 1035941177349128326) (lf 1728691) (lf 126455917625396)) (node (lf 101716705222823) (lf 1080978823360118928) (lf 3408153) (lf 101716705222823))) (node (node (lf 13355835527) (lf 12550840499) (lf 128108474179749) (lf 3359079)) (node (lf 3691175955) (lf 68723570810925) (lf 7584211047) (lf 15436333158)) (node (lf 55528088969221) (lf 1794255) (lf 16980599003) (lf 14362894422)) (node (lf 1532077) (lf 14497120404) (lf 3506473) (lf 1532077))) (node (node (lf 92368641532038) (lf 101716973625493) (lf 1071984270166999206) (lf 3482023)) (node (lf 188425) (lf 105015642808479) (lf 62129856946225) (lf 1835043)) (node (lf 1368103) (lf 15906480269) (lf 139105000063164) (lf 15302656100)) (node (lf 12684992677) (lf 136904298930391) (lf 3473719) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 12819226767) (lf 123710025195735) (lf 3162443)) (node (lf 114908697059469) (lf 855785096552431766) (lf 1007723) (lf 3473791)) (node (lf 12617678988) (lf 1630279) (lf 1007715) (lf 125355600674856)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3293443) (lf 2031723))) (node (node (lf 7231862348606289805445) (lf 132503030833297) (lf 1153045214564909264) (lf 3359067)) (node (lf 1220629) (lf 12819325083) (lf 132507057823949) (lf 16107307120)) (node (lf 319523) (lf 5436383241) (lf 136904835801273) (lf 16644472884)) (node (lf 128105521225897) (lf 1761491) (lf 3293467) (lf 128105521225897))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 1044961022799544484) (lf 3506535)) (node (lf 5838921751) (lf 12685058221) (lf 7584210991) (lf 2031774)) (node (lf 99517413531813) (lf 1679437) (lf 2072701) (lf 1597547)) (node (lf 1925295) (lf 1540282755446358086) (lf 3244331) (lf 1925295))) (node (node (lf 95117487743109) (lf 846776247694688404) (lf 132506789404901) (lf 3539315)) (node (lf 155035032051730) (lf 516157) (lf 1657386792661942320) (lf 15435874339)) (node (lf 56628540153895) (lf 6375989319) (lf 210014909087806) (lf 16107962480)) (node (lf 15906349229) (lf 6376104027) (lf 3350935) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 123710025097375) (lf 3293515)) (node (lf 936828446616682632) (lf 136901614297257) (lf 2056427) (lf 1179683)) (node (lf 105014032031887) (lf 56630687948871) (lf 811059) (lf 131952670539816)) (node (lf 26940786663461) (lf 132506252353743) (lf 3449251) (lf 16644964464))) (node (node (lf 4764917767) (lf 1080961229026328720) (lf 15504023779) (lf 3293533)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 139104127590605) (lf 1335454)) (node (lf 1368227) (lf 180325276237832) (lf 136904768684216) (lf 15033876534)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 3309861) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 1387141674136125476) (lf 1612349146651181126) (lf 3342701)) (node (lf 118208171532435) (lf 1135011022429913260) (lf 132507192058063) (lf 12080021539)) (node (lf 125906229469349) (lf 6241755205) (lf 14020088513050138345532) (lf 15034138710)) (node (lf 1417261) (lf 119311441649815) (lf 3375413) (lf 1417261))) (node (node (lf 112711552868493) (lf 1396149973036711974) (lf 132506789404841) (lf 3219847)) (node (lf 12550660251) (lf 1630403) (lf 141303419363505) (lf 1925283)) (node (lf 88858040197222780681601030) (lf 7449731087) (lf 141304224751841) (lf 15301697636)) (node (lf 3288719399) (lf 14967070931) (lf 3506497) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 11879702695) (lf 1567320846287716428) (lf 3342661)) (node (lf 113809185431687) (lf 101717107957927) (lf 136905372803241) (lf 3473789)) (node (lf 12684845205) (lf 6778560517) (lf 132506789224625) (lf 16912449571)) (node (lf 100616656707719) (lf 14027448463) (lf 141303889133792) (lf 15435915366))) (node (node (lf 11074084997) (lf 7583703081) (lf 141302345490649) (lf 3178833)) (node (lf 1204243) (lf 136351858458792) (lf 68727060930637) (lf 1597584)) (node (lf 999886538786652302) (lf 127008023044231) (lf 2056371) (lf 117659824472116)) (node (lf 1333091880732491784) (lf 132505178579089) (lf 3277077) (lf 1333091880732491784))) (node (node (lf 13355786375) (lf 3959873587) (lf 1603340847750348836) (lf 3424613)) (node (lf 1482901) (lf 4094074925) (lf 9298240007368015970476) (lf 14362591318)) (node (lf 55528357437477) (lf 1679555) (lf 8389615675) (lf 131953610063926)) (node (lf 10994736881380318609442) (lf 14497235092) (lf 3408169) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 101716973740181) (lf 128108608413863) (lf 3408241)) (node (lf 118209782145159) (lf 4228341815) (lf 1076488969238724782) (lf 1597603)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 140754468946156) (lf 131955757547606)) (node (lf 12685025453) (lf 999917328870719638) (lf 3359031) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 1826911) (lf 3457353)) (node (lf 113810124955783) (lf 855785096552530086) (lf 893035) (lf 3383707)) (node (lf 10335977612) (lf 125907840311429) (lf 9445818464107209818288) (lf 13087604776)) (node (lf 127005875364007) (lf 16040845519) (lf 3227907) (lf 138553901154406))) (node (node (lf 11074183301) (lf 132503030849681) (lf 123709958062288) (lf 3473751)) (node (lf 12013707411) (lf 12685107379) (lf 110016382146554406048989228) (lf 15436218470)) (node (lf 8191210140077751713934) (lf 1035945575395639430) (lf 137454121795762) (lf 12080472116)) (node (lf 97318121824393) (lf 1728595) (lf 3490073) (lf 97318121824393))) (node (node (lf 11208417415) (lf 12148170899) (lf 130307497435301) (lf 3408231)) (node (lf 5838659603) (lf 12685107381) (lf 62129856897103) (lf 1294443)) (node (lf 55528894341157) (lf 1925327) (lf 16980598971) (lf 1835203)) (node (lf 1925293) (lf 1761367) (lf 3522857) (lf 1925293))) (node (node (lf 92368641532036) (lf 846777897163571364) (lf 1044962122311188646) (lf 3506545)) (node (lf 172041) (lf 105015844192430) (lf 62129856716849) (lf 1835171)) (node (lf 30239724216359) (lf 1062963875027648652) (lf 140754468831420) (lf 15436873830)) (node (lf 11611185293) (lf 16711950553) (lf 3506487) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 123710025195679) (lf 3195211)) (node (lf 114910844559503) (lf 855784546461073558) (lf 1941739) (lf 3506559)) (node (lf 87421577519247) (lf 5839118407) (lf 1007699) (lf 126455112319016)) (node (lf 8486322024707362447522) (lf 7583965263) (lf 3326211) (lf 2031851))) (node (node (lf 1105927) (lf 132503030800529) (lf 140752589619408) (lf 3440987)) (node (lf 3556941843) (lf 16845889723) (lf 132507057823917) (lf 2031760)) (node (lf 417827) (lf 180325276237892) (lf 140754200363224) (lf 138550545711156)) (node (lf 128105521160329) (lf 1794259) (lf 3326235) (lf 128105521160329))) (node (node (lf 1122313) (lf 1482805) (lf 1062975421309026468) (lf 3539303)) (node (lf 47832446984211) (lf 139100905971885) (lf 7449927759) (lf 16912728188)) (node (lf 95119098552453) (lf 5436448837) (lf 1711436586065690716) (lf 16107724912)) (node (lf 1532067) (lf 1540282755446358038) (lf 3309867) (lf 1532067))) (node (node (lf 112709673787525) (lf 846777897163456660) (lf 136904835916005) (lf 3252619)) (node (lf 155037179535378) (lf 499761) (lf 1657386792527724592) (lf 15436374118)) (node (lf 56627600613383) (lf 7449731143) (lf 210014908956734) (lf 2031840)) (node (lf 15906218125) (lf 6241869907) (lf 3375425) (lf 15906218125)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 122610245099679) (lf 3342667)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 1941613) (lf 1335440)) (node (lf 122606218076303) (lf 56630687883271) (lf 679987) (lf 16644374568)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 3514795) (lf 138554572243056))) (node (node (lf 4765048839) (lf 1466419) (lf 1876069) (lf 3318163)) (node (lf 1220755) (lf 1548349) (lf 139104127590573) (lf 11275583528)) (node (lf 1466531) (lf 180325276221448) (lf 1153058409375531192) (lf 125356540198966)) (node (lf 8560118005452542083208) (lf 14564352197) (lf 3211559) (lf 8560118005452542083208))) (node (node (lf 2751537157) (lf 1387141674136125460) (lf 1612349146651181094) (lf 3211631)) (node (lf 118209782145171) (lf 1564735) (lf 132507192058031) (lf 12080930868)) (node (lf 125905424130181) (lf 7315497029) (lf 1711436585126035516) (lf 125358687682646)) (node (lf 3288703013) (lf 999917878962176198) (lf 3391797) (lf 3288703013))) (node (node (lf 11610988677) (lf 1396149973036711958) (lf 136904835915945) (lf 3375485)) (node (lf 14698143899) (lf 1728707) (lf 132507057856721) (lf 16107044899)) (node (lf 88859811120685952352403462) (lf 100949364644900102929432590) (lf 141304224686305) (lf 15772450916)) (node (lf 4228259887) (lf 16846151899) (lf 3522881) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9da3d1c31907a9 0x586061816105aa 0x15da3d2c24b0521 0x145c2bb47a78a86) (w 0x4b402883928f53 0x8241068105083a 0x1a0c32247ab83a6 0x18a23d6c6670c8b)) (q (w 0x1ebe30486298d1e 0x1ec618c833b07b6 0x1a023d9c68f0bcd 0x14ac23647b58d06) (w 0x1ee626685748f6f 0xf1c25980310625 0xedc2a68567078a 0x45415881048f77))) (q (q (w 0x146413f47bd821e 0x17bc3e0c5770f7f 0x18c42ce859f0d26 0x105c1a9459d8c5a) (w 0x147c1eb459f883a 0x159c29283c68f87 0x1f1e347868c8f8b 0x1ed433347c98cfe)) (q (w 0x1f3621d845c8f97 0x185a3e7c6830bf1 0x19cc29046178cfa 0x19e42f046738b46) (w 0x194c336862e8bc3 0x1f4e3d985dc8fa3 0x177a3eac5a30bb9 0x177c13047cf8f9e)))) (q (q (q (w 0x150c2b947d78b36 0x1f6e20d83e08fb3 0xf543eec5170ae5 0x1f862a185748fbf) (w 0x5540ae877f03b5 0xb8c2bb47e38276 0x17da3f3c5430fcb 0x19f42d947e98d1e)) (q (w 0x1fae347867e8b67 0x15ba3f6c68f0cc9 0x18fc30e47ef8966 0x1fc60e383430bae) (w 0x1fce060824f04e1 0xde61bc837d0fbd 0xdf60e385990bb1 0x11122ecc3b5078d))) (q (q (w 0xb642b547df8a3a 0x1fde26685788feb 0x177a3fcc1e503b5 0x1d6400a47fb8d06) (w 0x12e42b747598e0a 0x1ffe07d80148ffb 0x9c2400c18908e1 0x60414a480385b2)) (q (w 0x200e1258802900b 0x14e23f4c7e90d19 0x127c2b74807853e 0x202e20d83e49013) (w 0x190c406c68f0c99 0x20462968292901f 0x71a409c5190aed 0x1fb434645d78bae))))) (q (q (q (q (w 0x98240ac5750fdb 0x1a342ef85770a32 0x117240bc5a30b36 0x10ec26685a30c9a) (w 0x206e3d483d69033 0x1b1635e86c50029 0x97c2f0c5e10d09 0x207e33c8684903b)) (q (w 0x156a410c5e10ab5 0xffc2a948238a86 0x19fa412c1d503a6 0xb8c13e48278f66) (w 0x177c34185c69053 0x89c12e81a11057 0x1004211482d8296 0x4b409283890803))) (q (q (w 0x20be2a8852e8847 0x197a418c5a10d15 0x185e26d83430c2e 0x1a4c316c6790c59) (w 0x19e4306465f87aa 0x17c441885589067 0x17ae33c85ea9063 0x19dc2c748358d26)) (q (w 0x131a41bc0010baa 0x20e6228845503e2 0x172241dc2d703b5 0xb4441d45c98cf2) (w 0x20f633b86189077 0x101241fc24b04e5 0x147413e440581fe 0x9f6120827c9083)))) (q (q (q (w 0x210e16982db03b5 0xbba422c14b0889 0xad60968127056a 0x2ca177c5990b2d) (w 0x7b40ed4597849e 0x1e94139827105d6 0x94429745998496 0x18c63208630908f)) (q (w 0x52c0d048498bde 0x213612881da9097 0x155a427c0c31005 0xb8c13e48518a86) (w 0x21562a6852e90a7 0x14da42bc14b088d 0x89c0d2485987d6 0x2126424828090b7))) (q (q (w 0xb2442ec4a90ab1 0x1846320861090bf 0x16842d848618b9a 0x218e032833c8b63) (w 0x163e2c8858f0001 0x20ba2c8c0fd0251 0x19419d482f8776 0x219e1be866290cb)) (q (w 0xa42434c35f0aad 0x21ae09e818f109a 0x1cc2436c24b04dd 0x16842e7486f8496) (w 0x17c62d085f08b9f 0x1792438c18503b5 0x20dc0e345a18b42 0x20de14d883e8bcb)))))) (q (q (q (q (q (w 0xd0a2eac5d5038d 0xb3c0ed46198c32 0x19b4335487385aa 0x1fd429382748cd7) (w 0x177c34185ac90eb 0x21e6322860a90ef 0x171a43dc2271095 0xbc138487d8c8a)) (q (w 0x2206013806a90ff 0x183a441c1ed04e1 0x14643f2460f8cda 0x168c2f3868d1052) (w 0x221614d886c8b47 0x114a443c29b0f49 0x16240004889897e 0x19b42e545898b16))) (q (q (w 0x172e42483d88b17 0xcaa424c0ff06a5 0x222e42c832b85fa 0x81426d82e110cd) (w 0x982433c5730aee 0x2d41e3488d90ee 0x22461888454911f 0x68a449c51f07b1)) (q (w 0x14c19548958296 0x226607d8110912f 0x156a44dc0790141 0x177c340825f0a32) (w 0x1cc3ff459b8b36 0x177e1e181150222 0xf32340c2350141 0x19444a47ff8622)))) (q (q (q (w 0xee4129852e913b 0x2fc07d80b2913f 0x228e1dc82531143 0x17122aec5430ab9) (w 0x179e2f388a58d1e 0x442453c57b0a21 0xed41f048a981fe 0xaec15c852e9157)) (q (w 0xac615882dc8573 0x13ca049c2110125 0x97a15dc5730fda 0xa6c29c47d38fa6) (w 0x4a41c68848915b 0x212617e859f025a 0x1154457c36908a5 0x694430833a9163))) (q (q (w 0x22ce18183cc90c3 0x4ba45ac3b50791 0x40e17580db0206 0x984097c51d0885) (w 0x22e61f5853c916f 0x13ca45dc0650349 0x146c22e4815902a 0xfbc29d48bd87b2)) (q (w 0x23061f6853a917f 0x15ca461c0890145 0x1a4c2b948c5899a 0x1a4a463c6510cf2) (w 0x160429c48c98cf2 0x73417848cb88f6 0x10f423748cd8392 0x3a2468c477119f))))) (q (q (q (q (w 0x191a002c0050006 0x234e2ac881f903e 0x21fe125887f1109 0x23561dd841507bd) (w 0x235e06f83bd07c5 0x117c2ac87eb0c99 0xa4a3f5c43b0942 0x139246cc05100a6)) (q (w 0x21e419d48db8716 0x237e0f7811491bb 0x19a2470c43d08d9 0x194427988e38cf2) (w 0x239e33284f491cb 0x239625088e508bd 0x1fae2a184cd0fd5 0x239621d84cd11c9))) (q (q (w 0x11723d6c7ad09e5 0x133427948e9899a 0x23b628a845c91d7 0x1a32323c6790c8d) (w 0x2324328468d8faa 0x1cc42cf86c08fab 0x19b4329459f8e4a 0xe7420c84348ca7)) (q (w 0x23be20a84309193 0x1562326c8a50c99 0xc5423948a58942 0x23ce0b684cb11e3) (w 0x14f2324c66d0c91 0x11ec29f48f588ee 0x238c30648f78b02 0x238e044821a8c1b)))) (q (q (q (w 0xa3a47cc31508dd 0x3f415e48fb831e 0x22ae1f488aa857b 0x1d9a47ec0fd0221) (w 0x8243fc48ff8632 0x2406023846e8ff3 0x240e2ab87cb09ed 0xcfa482c52b04dd)) (q (w 0x14ac13949078606 0xbbe17780009213 0xa4a481c5431205 0xc64231490b8326) (w 0x243e044812c921b 0x9ca178c2ad05e1 0x84c147491182ca 0x1e9410782929227))) (q (q (w 0x245e0ed89158496 0xbc248cc43b08bd 0x9ca178c7a5122a 0x89c35a48839106) (w 0x17fe30085fe9237 0x4b2300c2df051d 0x247617682950422 0x45248fc3a90149)) (q (w 0x10ec23049218056 0x15042b649238632 0x24542cc82f0924b 0x26a178c24b04e2) (w 0xa3a2ccc0450096 0x19e43284927809e 0x19e620784308ca3 0x159a494c43d08d5))))))) (q (q (q (q (q (q (w 0x20f4302492b8892 0x7bc0b4483d8686 0x12c049492d8056 0x24e09d892c8097) (w 0x9520cbc13d032d 0x12742a94255827e 0x139e24c84e68aa7 0xcb2194c2fd0651)) (q (w 0xbec189432d85fa 0x65609e81948627 0xcba0ccc13d0331 0x1264272432f85fa) (w 0x131624b84c489cb 0x1322263c497098d 0x4ec0b444c9892e 0x59e09d816682d3))) (q (q (w 0x1fe20b5c13b02d5 0x126446d47f98276 0x12c624784b091b7 0x5f2257c48f095d) (w 0x4d40bf417d826a 0x136e24884da82ff 0x21fa0a9c13302a5 0x15f445f487f8536)) (q (w 0x1eee1a887ba925b 0x1eaa1bcc41306f1 0xbec2ef420b8416 0x16562ca80008bbf) (w 0x22c6c58d0001 0x169405540018b26 0x164e2e881c68157 0xaaa0e3c5d3038d)))) (q (q (q (w 0x18541a142ab8be6 0x174630d83428b4b 0xd0a2e9c61d0685 0x18841b143438c3e) (w 0x17ce311837e86c7 0xfea1bfc62506fd 0x18dc1fd46158c6a 0x148633a852087f7)) (q (w 0x17ca055c68f0155 0x1a3c30a45f38d1e 0xaae34182aa8c2b 0x16ba1bfc66d06fd) (w 0x19041b145af8c82 0x164e33d859286c7 0x16322d2c67b0b49 0x19f40e3458d8cfa))) (q (q (w 0x16ee33b85ba838f 0x18122e0c6770b81 0x198400046058cee 0x174633085d08003) (w 0x16d22d4c63f0b51 0x18fc31e45b58c7e 0x165631f85948c37 0x16da2e9c63f0ba5)) (q (w 0xd2c00a45b78bea 0xbfe17f80148697 0x5217dc2fb0029 0x1d5400a45f58dca) (w 0xbf617e80148c3b 0x52180c3010029 0xd4400a4347868e 0x187e387801486a3))))) (q (q (q (q (w 0x52310c7510029 0x1d5c00a46238eb6 0x18d63a680148c4b 0x5231bc7390029) (w 0x1d3c00a463d8ea6 0x190639280148c7f 0xd4a00ac6a70029 0x1b9c1a940138026)) (q (w 0x2600483528cc3 0x1982007c00f06a5 0x4c42fa43538dfa 0x187637d861c8beb) (w 0x187a180c1410601 0x1bcc310461f8db6 0x188e38486228c43 0x18d2312c7010c49))) (q (q (w 0x1b8c31b46358dd6 0x18f637b863c8c6f 0x190231fc6ef0c7d 0x1a7c00a46418dbe) (w 0x19864358294802b 0x82a336c3490f75 0x52c45b420b8016 0x52c3ef825c8ceb)) (q (w 0x91412185e48cef 0x98c12f81490cf7 0x220c01381688cfb 0x191433b468384e6) (w 0x4c3ac46778ff6 0x1a3e3cb8009001e 0x1684323812f04b9 0x12842ac868b0d0a)))) (q (q (q (w 0x624237412f8296 0x1a642f8827e8d3f 0x13140fa856a8d4f 0xf341b485250dcb) (w 0x8f2373c7c5078e 0xc64396423d8412 0xecc18d858e8dfb 0x1cb2387c3d707b6)) (q (w 0x9ca392c733099a 0x1b942b3473982b6 0x1d360c4846c8dcb 0x1d3e2f186490885) (w 0x52c097825d0a2a 0xc0c1e547518942 0x4bc28c87508ea7 0x1d46017826e825f))) (q (q (w 0x9dc3aac0930229 0x1d6e0f884c48eaf 0x17923d5c3eb0a75 0x163a2f2c17102ee) (w 0x14941f140cd819a 0x4d409981a08f77 0x107c1dd84048fbf 0x374059486b8a9a)) (q (w 0x2f407d824f077a 0x174c32d84b0916f 0x24c6124827e925f 0x4b2499c51f04fd) (w 0x42d34935810a 0x169e07283e08003 0xf1a49bc065034d 0x3241e34939818e)))))) (q (q (q (q (q (w 0x23a621d88e89277 0x26a49ec1730501 0x1bc249fc08500f2 0x250609981390886) (w 0x13c2066c0d10199 0x1f1c3e040d1899a 0x250e25084408f83 0x123c24a85590f31)) (q (w 0x251e2a188a4928b 0xf2c1b5802d0625 0x14b44a4c0c7022a 0x24e08a809304ea) (w 0x15d2428c4a110a1 0xa920ffc1ff0402 0x252e13b82750496 0x238a313c5a50c4d))) (q (q (w 0x124c22148e385da 0x4d409981a28927 0x600080ba929b 0xee01d803d08c1) (w 0x111a4a7c43b0881 0x15ca4a8c35d06c2 0x253224ac4950922 0xed41e5495380ca)) (q (w 0x124e247849292ab 0xa5a4abc03305f5 0x3c3104959831e 0x69a4adc0090026) (w 0xf2a02fc14d00be 0x252a4aec3b5018e 0x4ec4ab47558eaa 0x257e072829692af)))) (q (q (q (w 0x258618a840f07c9 0x2824b1c54b0ae9 0xe4a4b2c08b0742 0x22c1d084dd0642) (w 0x198c26d49678842 0x137c0c7846c89b7 0x24e06380928cc7 0x1f024b4c54f0ad9)) (q (w 0x19340d247c18f66 0x25b6183833a92d7 0x76a4b7c81f0881 0x153c237846b0426) (w 0x15bc2b584bb0a46 0x25ce03980a092e3 0x5a24bac0c1078d 0x25de14d886d10fe))) (q (q (w 0xcea4bcc4df08e1 0x24189497b8606 0x25fe2f8865692fb 0x26061da83eb078d) (w 0x10ec0ba896b08c1 0x48e091809c92d7 0x260e09f813b04dd 0x18924c2c22f0141)) (q (w 0x261e3c98013001e 0x26262fb87b304fd 0x1f024c5c0c105f9 0x84c0ca47c185c6) (w 0x9c24c6c46f08d6 0x5d447247518ea2 0x24640ce84f2931f 0xbfa4c8c66b0886))))) (q (q (q (q (w 0x1ec08a4993877a 0x265e04480a0932b 0xbb447d4999845e 0x31c439827091f7) (w 0x2676042809a9337 0x13924c7c227131d 0x31c13a499f870a 0xc1425584409343)) (q (w 0x268e1b483128957 0x4124d2c2c90ab1 0xadc2a941058162 0x26a60658294934f) (w 0xaee26685430575 0x20524d5c57d0a75 0x159a40ac4a10a86 0x12cc2b349ad8afe))) (q (q (w 0x26c622486e4935f 0x24024d9c3810655 0x220c0b44901808a 0xedc1e549b584e6) (w 0x12dc0b18452936f 0x26ee21e84529373 0x11424dec4810a71 0x244a4dfc477087a)) (q (w 0xed41f14913842e 0x270e0c988d09383 0x249e1258927110d 0x143a4dec57b1379) (w 0x271e24f89c5872a 0x14e24e4c04f0331 0x34c17749cb88ee 0x18641a1870f019e)))) (q (q (q (w 0xc5c1bc85f2939b 0xde63e3862909a6 0xf6c2f9c7d108b9 0x250e21d8942939f) (w 0x27124e8c7d108c1 0x1fb427849c58996 0x274e18183c48fdb 0x22f24eac3e90bb1)) (q (w 0x245a45ec629101a 0x15ac2b7854f03e2 0x182419e491790da 0x27663ea857493af) (w 0x27024edc0c31221 0x10ec22149dd81ce 0x278608d810e93bf 0x14ba4f1c0d507b1))) (q (q (w 0x90412f49e5887a 0x27a6171827e93cf 0xf1a4f5c2c9025d 0x11824f6c3c50062) (w 0x255a4f7c5ed0ca6 0xf2c13b8271049e 0x27ce10c812c93e3 0x15fc4fac3a90865)) (q (w 0x246048812c93ef 0x59a4fcc3870259 0x113c1e549fb83e2 0x24620e809093fb) (w 0x192a4ffc39f0869 0xe241f14a018b42 0xfac1f04a0387c2 0x19cc2ee825e940b)))))))) (q (q (q (q (q (q (q (w 0x1f6e1f687da8ce7 0x208a503c3ef078d 0x11ec29b4a098d16 0x283623b85369417) (w 0x283e1ef805107c1 0x1392508c3b507d6 0x11bc2358191071e 0x28562c085369427)) (q (w 0x12cc2294a1787da 0xcec3d789e29433 0x27a250dc0650f5f 0x9a42294a1d8482) (w 0x2886207842c943f 0x14da511c0d50501 0x28963e283cd0892 0x289e32b85f11051))) (q (q (w 0xf1a514c525141d 0x7dc2634a2b8772 0x28be21e8454945b 0xbf2518c2e305f1) (w 0x14942b34a33941e 0x28d61b28367078a 0x217251bc07b0225 0x35450e485d8596)) (q (w 0x28ee0fa84c69473 0x13d251ec47f0a79 0xb2412e4a3f844e 0x290e2aa85849483) (w 0x292522c3c304e5 0xf7a523c3a700f6 0xeec1f04a49865a 0x11544fd84509497)))) (q (q (q (w 0x29360c481be93f7 0x14e2527c57f0fdd 0x14c1964a518af6 0x29560c4829294a7) (w 0x294252bc21d05f1 0x17040bf4a5988f6 0x29760f7816694b7 0x20fa52fc29904e1)) (q (w 0x115241fc29902ba 0xc9c4c94a618786 0x43a4c9c3e507c2 0x8342724a6380f6) (w 0x137c116850a841b 0x702285c56f1086 0xd0a532c185045a 0x1fc2533c36107ea))) (q (q (w 0x14da173c2e705d2 0xcc0b34a6987de 0x29b622881ed14d7 0x1fbc2b3852308a6) (w 0x5f2537c57b0966 0x80e22e84610406 0xcda538c43d0d3d 0x129c1cc855706ba)) (q (w 0x29d6063827294e7 0x25a253bc24b0536 0x165a4b4c1db1086 0x9fa53cc3b90182) (w 0x18a43d980d50f86 0x1e4c004898694f7 0x2bc1338254930f 0x19ee33d825e84ab))))) (q (q (q (q (w 0x1a40ab82310379 0x29fe260845694fb 0x54a538c47914e1 0x16542dd80d9127a) (w 0x1f7a2ddc5d70baa 0xc6411384610c9a 0x11dc24086f50dfe 0x290249ec139026a)) (q (w 0x1bfa520c133026e 0x1f441ed4a818fd6 0x25323e8c3191246 0xbb435d494d8b16) (w 0x17d407086ba9507 0xa6c1258271015a 0x1be4541883b10fe 0x15f448b4a858262))) (q (q (w 0x2a0c41d8a850dda 0x20ee14d81310df2 0x17d248bc4cd0de9 0x221c49380ad109e) (w 0xa6c401829b1076 0x38406185f49007 0x2a0241dc0ad0d76 0x117a540c1350b02)) (q (w 0x89c45d8a838c9a 0x1334378883f0db2 0x1c1c09c81351502 0x92c13882bf1006) (w 0x2a062c086ff0536 0x1bd4542c3ef11e9 0x2502540c29b1502 0x1bc425088a5103e)))) (q (q (q (w 0x160437f85431502 0x9c415f88030e0e 0xa6c45f829b0496 0x21ca401c83b0dda) (w 0xa6c48a86f90262 0x7bc2cc481f9006 0x2f40ed87f90bea 0x4c435d869d05d6)) (q (w 0x21fc13782930df2 0x2454125881f04e2 0x4c640188870536 0x4e409a831908c1) (w 0x1f7c43e89408b33 0x1b6437882270942 0x1ce22fac47f08ee 0x4c4381469d8192))) (q (q (w 0x1aee0c788e08263 0x1bd237cc49f0885 0x1f741eb47398b32 0x4dc09a88288fbb) (w 0x200e29682728fbf 0x17143d981371051 0x4cc09a80650346 0x24b240fc1310dc2)) (q (w 0x1c0c40f86d9053e 0x25342f6483b8dda 0x58c444487d80ca 0x25364a986d891c3) (w 0x17d623d85f50dfd 0x207e14f881f0db1 0x2a0617188350ae9 0x4dc09a85431052)))))) (q (q (q (q (q (w 0x20ec38381310dc2 0x17d448b86fe950f 0xfb4460853d0b02 0x20ec3838a870dda) (w 0x1f7c370481f903e 0x17d439c47df8262 0x17d41f7853c8beb 0x1c1c3ef85ed0ca6)) (q (w 0x17d640f86e91076 0xa0239cc58b12a5 0xa7c36c80d510fa 0x1b8409b81350bea) (w 0x1bb440f86e90262 0x6144bc41318e06 0x11b41c5832a8beb 0x1b743fd8a408fbf))) (q (q (w 0x1f7c34f481f8262 0x207c2e389529077 0x1c0c14e86d910fb 0x230451186e09183) (w 0x207c2f48137026a 0x1bd446586ec9183 0x230440f864f0b32 0x290c29c48cb8e06)) (q (w 0x1c0c460853d07de 0x11fc4a648c19196 0x171c46085990dea 0x1666381881f0c9e) (w 0x202240fc29d0a79 0x7dc2624809857e 0x1ce42f148c186da 0x232e2be8a688e73)))) (q (q (q (w 0xf2a48bc5990e0e 0x2d42b6894d8a4a 0x25e6181849f057e 0x22ca48bc9170dd9) (w 0x1f5c2f448b3816a 0x4cc09b81351052 0x171a414c1310dba 0x24f448b47d78fae)) (q (w 0x21ec05a87d6927b 0x4dc09a86ff0dce 0x4c436e86f10266 0x254c32689228faf) (w 0xfbc3eb847b0dea 0x24f437886ed0afa 0x245c2cc8707026a 0x25044bc84448faf))) (q (q (w 0x1684322826104ba 0x1bd449186570c9e 0x4d4242847f0de2 0x1b7409c8133026e) (w 0x245c2cc87070262 0x16643eb86d88b33 0x1f5e11588c28b33 0x1c0a43dc383086d)) (q (w 0x94415e45998b32 0x24f618189be922f 0x1c1e2bd887d0e0d 0x68c222833308c1) (w 0x178c406858b0c92 0x4e409981350bba 0xccc44782608667 0x120423d86f10dea))))) (q (q (q (q (w 0x4cc09b870710b2 0xfac1da81310dba 0x1bb2199c5990dd2 0xccc36c8487142e) (w 0x223a199c5990dd2 0x1ba4230c3eb076a 0x4cc09b82610b32 0x4c639c81310dba)) (q (w 0x1b844c080b51051 0x166437483eb103e 0x111209bc1310db2 0x117c327864513a6) (w 0x11fc37886f5099a 0x4c436c8137090a 0x1bfc09c8133026a 0x1ba41f583b50666))) (q (q (w 0xe8c28941318b32 0x4c438141338972 0x4d61b68a2c8263 0x281209bc29b124d) (w 0x11f45324139876a 0x16662478a668667 0x82a2fac47d0be9 0x123c497420b869a)) (q (w 0xde620983788db3 0x1ba285c47d0a15 0x25d2036c06d0006 0x1204537406f8772) (w 0xde61cb83788dbb 0x27f2370c43b1089 0x15ac2b788750a4a 0x268a374c0c705b2)))) (q (q (q (w 0x15bc29283cb0066 0x31c16c87f510ea 0x1bc646081148ddb 0xa7429c46f58ade) (w 0x1c0e1b4856e8dff 0xf62383c29b0a75 0xc6439cc3b3019e 0x110c10e89c68feb)) (q (w 0x183c32481a7067a 0x121c37f48298b16 0x984500844490eb 0x230624281ba90fb) (w 0x1172420c84108bd 0x24be21d89278632 0x256a4a0c0d501e1 0x33c1eb49538efe))) (q (q (w 0x25d618c83d892b7 0x146c18284a30881 0x262e064898a92f3 0x10ca43dc87b0861) (w 0xfa41e249c78746 0x2816322867493fb 0xbe2511c24b14bd 0x262617182411312)) (q (w 0x110c1af84a50fe1 0x15ca516c131088a 0x1fc2520c5490822 0x290e09884110826) (w 0x297e34585ff05f1 0x29961d2839f0011 0x14da533c5290795 0x4c44334a6f8af6))))))) (q (q (q (q (q (q (w 0x19f6098867c90cf 0x16222f2c1310bc9 0x4c42c645898262 0xbbe09882ee8b1b) (w 0x16522c7c1310b1d 0x4c42eb45958262 0xdf6098837c8baf 0x164a2eac1310ba9)) (q (w 0x4c40e345938262 0x1c3e098870e838f 0x23f8c1310fe1 0x4c406640018262) (w 0x273609889cc819b 0x19ea173c13105cd 0x4c42dd467b8262 0x16ee05f861e8263))) (q (q (w 0x21d2543c485103d 0x174431d4a898af6 0x18ee23f881e8ba3 0x11b2545c7b70525) (w 0x2a3621e818908f2 0x2a3e3af814b0e21 0x16f60a985950b79 0x5f62ea85c102f9)) (q (w 0x18fa548c3ed1355 0x1dcc0098009001e 0xef406f83e09527 0x2a5e0a58260952b) (w 0x6ea54cc6490dc1 0x159a013c1c1004e 0x7d408a4a9b8a4e 0x4f44384a9d83ee)))) (q (q (q (w 0x110254fc47110e3 0x18e420448dd91ba 0x742de44098b4a 0x21b22d2c25d04be) (w 0xc9c23745bd8532 0x60442646398316 0x213614e82950522 0x1a4a34ec2990d39)) (q (w 0x15d40d0886d8b92 0x6862a184cd02ea 0x9fa550c16d11e1 0x15a2551c24101aa) (w 0x11ca2b4c497093a 0x2a8445d4aa582da 0x2a8624d849910c6 0x69a553c0470655))) (q (q (w 0x14c2354aa98296 0x126c24c8aab88da 0x2abe1958472955b 0x9f22b4c5690f35) (w 0x150c3dc4ab182ea 0x2ad626688149567 0x292255bc0e50da1 0x1fc2524ca11076a)) (q (w 0x193445d4ab98952 0x2af626684631577 0xa4255fc51d124d 0xa524e4c28f1392) (w 0x1e6a55bc745156e 0xcda472c79311ca 0xed42974ac18632 0x2a82561c49b093a))))) (q (q (q (q (w 0x19c433485cf1066 0x21bc1474aa189ee 0x6940d3816d0296 0x2b162b6879a90df) (w 0x159a563c4a109e5 0x1142564c497093a 0x73c535c45314d6 0x1422565c49b092e)) (q (w 0x12643b985810752 0x8ec3cb8acd892e 0x2b3e0ea81cf0472 0x15a615f82c90ad1) (w 0x8ec567847b0f2d 0x114a567c1d5039e 0x7640ea877f0fc6 0x1d320ecc49b092e))) (q (q (w 0x278a3a6c49b0932 0xb2456247e39266 0x127615f8497093a 0x6b429e83ed0655) (w 0x11fc2368aad08d6 0x126c1a784990f2e 0x27f2562c773159e 0xed44f649fd876a)) (q (w 0x2b4640883e0959f 0x1ee2569c515124d 0xfbc3cb4ad585ca 0x1f3c17c4ad78ee6) (w 0x1e4c55a879a8f9f 0x1f6c3b94ad98afa 0x3543b286d1076a 0x1cc424e89890196)))) (q (q (q (w 0x2b6256dc745043a 0x76429f87730b02 0x1d141718adb053e 0x2b143c4821d103e) (w 0x17920ecc79715ae 0x1dca56bc243048a 0x2b3411c4ad98b02 0x7540e781d90476)) (q (w 0x135c4e641d98f2e 0x24bc1d88307060a 0x191440683d5088a 0x20a42e385c50c5e) (w 0x1cc4032814b034e 0x87424684990536 0x1dfc21d85050e36 0x73c11d83190902))) (q (q (w 0x2b143c481d903aa 0x874032896a8473 0x8e2414cac50f12 0x14d441487451442) (w 0x1dfc28385050e36 0x73c11d83190902 0x2b143c481d903aa 0x73c11d8505117e)) (q (w 0x8e63b981d903aa 0x1274561823f04b9 0x52c0d385c70ff6 0x1d94240877f043a) (w 0x8ec38d80650472 0x12760ec81d5039e 0xa0c36880cb1015 0x69418a85c50f66)))))) (q (q (q (q (q (w 0x1d140ba82e312d6 0x1274398853b0536 0x1d943b983ed00ca 0x1414240877f0472) (w 0x7540e7871b0476 0x7645628789043a 0x1e6c54887728473 0x1dfc0da821d156a)) (q (w 0x8e42438793090a 0x1276562878903b2 0x141616f82e3156d 0x76411c81b5093a) (w 0x1e6c2be8ac8893b 0x199427987730942 0x10ec10e8927101a 0x1e4c26684850efe))) (q (q (w 0x1e240ec8239090e 0x12743b24239958a 0x26a211cc7970472 0x6bc0cc449d85be) (w 0x14c4ee41af808a 0x114a0cbc199032e 0x126c24b81b10352 0x50c12e41a98472)) (q (w 0x6c429c87968a0f 0x23920d6c239035a 0x1dfc3b985810afa 0x2b143c4821d0352) (w 0x6b411c879702da 0x65e1f581968353 0x65c3b28abb1245 0x8740ec84810efe)))) (q (q (q (w 0x8ec38d816d0f12 0x8e40ea81a9039e 0x114a0cbc797158a 0x24620d4c49b092e) (w 0x6520d6c84b0c9a 0x75424c846d155a 0x29a43b941b18936 0x8e62be877283b3)) (q (w 0x2a42d2480b83b2 0x904558825f04fe 0x214c42e88a502f6 0x16842f885430592) (w 0x2acc34887b50d32 0x5b442940a985c6 0x12643a6846d0e8a 0xfbc3b9417b8936))) (q (q (w 0x89c55a474d8a7a 0x6c438d82e30f12 0x1e6c14d829f0e8a 0x16043c9874d1016) (w 0x1e22414c1d90ee6 0x1d140bd884b8152 0x1c6c345829d0be2 0x1cc4164812f114a)) (q (w 0x1e6c2a1874d1052 0x1dcc2c087931016 0x89c0d0412f83b2 0x6c438d82e30f12) (w 0x1e6c14d829f0e8a 0x16043c9874d1016 0x6a40a181d90ee6 0x212a0bdc12f0efe))))) (q (q (q (q (w 0xa740d5874508da 0x6a40bd87311596 0x16043c9812f0efe 0x202c3cd874d0ee6) (w 0x4be24d849903b2 0x19444ef819d08bd 0x191c4c8417b8c8a 0x19fc3428687101a)) (q (w 0xc6447441a18876 0x1e8c28d89268353 0x6c6349862d0ca2 0x1ee20ecc7ab0ec9) (w 0x1a5445284f305e6 0x203432987b50cca 0x150c26684a10c9e 0xbcc49781d885e7))) (q (q (w 0x1e4c564879b099a 0x1e24242877f090e 0x1c6c11c812f08fe 0x110419884f083b3) (w 0x1a4434a86450cd6 0x1d940b685051566 0xbcc474892f1232 0x13340ec879b0942)) (q (w 0x1e243bf87930876 0x1c6c23f8485090e 0xea435941d9825e 0x1e4c24c850f0ee6) (w 0x1cc20cbc197092e 0x73c15f82c912ee 0x65a0e7c1d90336 0x2a820cbc79315b2)))) (q (q (q (w 0x66c21f84890942 0x1f0c353423989d2 0x35424cc7e70b3a 0xb7c437450585c6) (w 0x1a2c2ff85cf05f2 0x65c11381cf114a 0x10ba0e7c77f03b2 0x1d1428287650836)) (q (w 0x8e40328395039e 0x1dfc0ec8227025e 0x26ac3cd8543032e 0x10ba0e7c7730da2) (w 0x103c11c859d872a 0x4bc4d5879b039e 0x1dcc0ec8197044e 0x73e3b983ef0efe))) (q (q (w 0x1d9420d80e515a1 0x115c181833b0632 0x5b40ba81430e8a 0x173c41988bb034e) (w 0x126c24b86990d26 0x29cc521449780ca 0x22f433f860910ba 0x2af40b682950196)) (q (w 0x1334113848d0632 0x11dc2a181970f12 0x12360ec812f039e 0x14b424685a70ec9) (w 0xb9420787451392 0x231416f82e305c2 0x1e6c2a184970f72 0x89c0cd81d51356))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc36881d9032e 0x4bc0e784770f12 0x75632f88c4839f 0x73e3b983ef039d) (w 0x249a0ecc2f311d1 0x754349851b0ca2 0x75618c84cd118a 0x2b22246c14b04b9)) (q (w 0x125e0e7812f0a62 0x1e243a280a90e61 0x4bc23f829d053e 0x125c3cd8197039e) (w 0x103c1ca84348937 0x14d429885050472 0xa6c3a28773044e 0x11dc3bf89eb0e62))) (q (q (w 0x1e6c24d871b025e 0x8e60e78197092e 0x10c22d3ca5f1149 0x1d94368865f8836) (w 0x14d429887730472 0x22ea11cc12f039e 0xb8c0ba8ab310da 0x1fa417c46a7844e)) (q (w 0x19e40ea46b39566 0x14c43b985430a6a 0x125c3cd82390f12 0x1d3609781cf032e) (w 0xf94096804d0659 0x1d343b2841b01ca 0x1dcc35982df0da2 0x1d1414d87310ad2)))) (q (q (q (w 0x89c11c87890d4e 0x125c3cd849b0e36 0x14d4298834f032e 0x972097c12f039e) (w 0xfa421741978486 0x10441ea41cf8836 0x196211cc3190762 0x88c0d3434f8b26)) (q (w 0x189c1cd4497828e 0x4be09787968737 0xee412980db1141 0x15a617089628937) (w 0xcfa2c9c3590811 0x5cc2c7462780ca 0x89c27b46598baa 0x15141fa85568da3))) (q (q (w 0x33c06982ee8e37 0x39420d88aa8e63 0x1d362a188c48e8b 0x1d9627a81e109e1) (w 0x1dce17282e10bad 0x13343bfc8ed0f71 0x1e4e06287fe8f13 0x23143cbc51508bd)) (q (w 0x3642c7479b899a 0x9f40ce825c8fff 0x17fc2f885a105f2 0x16406980f0833b) (w 0xf541bb87d884fb 0xb643aa43778826 0x202e25685588eab 0x68c0d381fd02fd))))) (q (q (q (q (w 0xf6401f81a29053 0x15ca02cc0d300b2 0x15622b9c56d0a82 0xb8c2ba484b8a8e) (w 0xd0c18d82ee90a7 0xb1c0a7826290db 0x202e165880a90df 0x11ba450ca5b0ba9)) (q (w 0x740d348e58326 0x16fc41440198032 0x5141638262803b 0x25ae0f081a691db) (w 0x1524bbc4d50af1 0xb140cb4991810a 0x26a60158a5c832f 0x26ae09f813d051d))) (q (q (w 0x17618d805d0675 0x24c252dc47508a1 0x12fc0b3493181ae 0x296e21e8a5a94bb) (w 0x19820edc12f03b5 0x4bc4214661825e 0x21ce09788729087 0x212241cc12f1071)) (q (w 0x4bc3fc4849825e 0xbc609782f08ff3 0x3a004c12f0011 0x4bc009400f825e) (w 0x25c609789708027 0x266a4bec12f12f9 0x4bc285499b825e 0x25a609789688a17)))) (q (q (q (w 0x2132532c12f14c9 0x4bc54f484d825e 0x4be097887094e7 0xf62438c359066d) (w 0x190206cc0d90636 0x4c31b4a9f8012 0x137c4714aa18012 0x188a556c18f045e)) (q (w 0x3c54f4ab18026 0x12dc2294a9f8026 0x9ca55bc48302b2 0x187a55dc13f0276) (w 0x80a55ec0090026 0x1cc01a403b8076 0x80e164855e806b 0x2ac22afc479145d))) (q (q (w 0xbe2517c009001e 0x77e12e85a503be 0x2ac616082c70bad 0x157a223c4a1088d) (w 0x8ac04d455f82ba 0x43c08a81171086 0x8cc0ed4ac380e6 0x3f40ed4ac5845a)) (q (w 0x210c08a811100f2 0x16f60ae85bc9593 0x2b2e17682eb03b5 0x15ba566ca9d0ad9) (w 0x53c12e4ad183da 0x3c55e4ad9858e 0x2a860078aa0957b 0x23f642188fd03b5)))))) (q (q (q (q (q (w 0x18fa46ec49f11b9 0x15d256dc0db01c2 0x107454f4add89aa 0x13ec2384adf882e) (w 0x2b8e0f1825c95c3 0x2b962bf839d0865 0x1646565859103b5 0x13ca0ffc1ff05f1)) (q (w 0x210c5664ae789aa 0x14ac14b82ed1596 0xbb44f94acd8a46 0x27ce34f846d11b6) (w 0x2ba609f8a550ded 0x4ec36f88370e09 0x38406d875895d7 0x1f7e3ef846e95db))) (q (q (w 0x236c2364aef88fe 0x2bce069859495e3 0x21d257acaed0da9 0x2a9c0e04af78b02) (w 0x236c1c581db0466 0x11fc3db869f042e 0xa4c128852b052a 0x2bee23f853895f3)) (q (w 0x229257ec1591111 0x137c2364aff8f96 0xe7c1d2868e9603 0x27464e889e29607) (w 0x15fc582c3a9086d 0x2c2620e868e960f 0x24fa585c41d15c9 0xc5c4eb493f80ce)))) (q (q (q (w 0x120c2294b0d86f2 0x12fc0ed4b0f8966 0x121c2c0853e9623 0x15d4265846c9627) (w 0x61411581ba962b 0x2c662f4827e962f 0x9dc126815503b5 0xdc2ca424d84e2)) (q (w 0x8c449f4b1b8c7e 0x2ae62538ab8927f 0x5aa58ec0bd0c7d 0xdcc2794b1f8006) (w 0xb3c13a437389ee 0x6dc0da80a2859f 0x2c862078504836f 0x2c8e0ed812f1601))) (q (q (w 0x17c43298abf04fd 0x18be4ba86330c5e 0x2b9a0ffc2e503fd 0x16c0784abf8442) (w 0x132c2384b2581a6 0x2ca60c48af8964f 0xc76209831d139d 0x1d62595c4ed1349)) (q (w 0x16840ef4b2d81f6 0x62457741df8bfe 0x2136565884c965f 0xbf248cc9d91231) (w 0x77c34c49d991b2 0x36c070862283bf 0xc6445e89d69663 0x4d408a49d7899a))))) (q (q (q (q (w 0x2cd6242853c9667 0x17ca1a7c34f095d 0x75418c87a30a2a 0x2cde1ce868e8be7) (w 0x10da59cc2ed052d 0x121437f4b3b8746 0x2cfe07f810e967b 0x6ea5a0c29d15f5)) (q (w 0x1fda5a1c13b027a 0xc5459347d58faa 0x10442a481d4964f 0x15b425e868e968b) (w 0x183630684f0968f 0x97c13082c702a5 0x94458081da9693 0x2d2e56582970a56))) (q (q (w 0x2872594c29d1651 0x210c4b84b4d8be2 0x13342f949718bea 0x2d3e14e853a8be7) (w 0x2c3e09d8b0f0e01 0x272e3b789cb0ed9 0x11ac0b683150b95 0x108c4684b5188da)) (q (w 0x84c4684b538432 0x23425aac4e50656 0x19d25abc31502da 0x76a33ac2631012) (w 0xe3c2c84809857a 0x2d4e0c78b5296b3 0x2b2c5a98b5909c9 0x8fc300881296a7)))) (q (q (q (w 0x21de43b80f08c03 0x9fa211c2190845 0x297422a4b598bce 0x13c2374a5d88a2) (w 0x20343e3879a96b7 0x2d76578846e8f37 0x20225afc08b0139 0x11ba404c297031e)) (q (w 0xa1c3db81db0846 0x1584404842384a2 0x15b2404c43d14d6 0x12e42894b61898a) (w 0x2d8e25d81da8a27 0x148c2a786630ade 0x8bc4614b658ad6 0x2d2c070832a9187))) (q (q (w 0x210c0c78b0b08e2 0x3fc041868e96cf 0x76a5b4c111022a 0x7942294917922e) (w 0x15342b64b6b94d6 0x2c9e0b68b2696db 0x148c2a7866303b5 0xb6c26f8b6696df)) (q (w 0x26ea5b3cb651086 0x2b2c4ac49bb88ea 0x127c3a7825c96e3 0x1eb44ef474f857e) (w 0x139403c8b5e8f5b 0x19825afc99f03b6 0x14ac2114b739596 0x2ac2211cb731596))))))) (q (q (q (q (q (q (w 0x1625bac16f0b2a 0x2c4202cc5c70c56 0x2b2c48b4b118a9e 0x159a48bc56d097e) (w 0xd6c36c4b77897a 0x1b661b386e486b7 0x210c2b58b110add 0x1b6636c85669623)) (q (w 0x2d5259cc18f1671 0x1aec14b84e301c2 0x2d5623b818f05da 0x11b423581930655) (w 0x2b444444b7989ca 0x29944b94ad1897e 0x3e61fc80f896f7 0xe5c1bc84d311cd))) (q (q (w 0x29761818a5c87f3 0x9725bec07b06dd 0x108c5b84b7f828a 0x108e21e8ad11622) (w 0x2566565895912d1 0x1f1c3fd881304bd 0x204e17c85f70bf2 0x90417187cf04bd)) (q (w 0x6be10381ae96e3 0x2b3a34ec24b0d39 0x15fc0994acf87d2 0x2c3e0a08b0e8267) (w 0x932524c3eb1491 0x123c55c424d9306 0xbc655d82f09573 0x219a55dc3971619)))) (q (q (q (w 0x1c5614495892a 0x25c623e897090cf 0x1fca516c4931459 0xc4d14ac385b2) (w 0x14b41e5844f13e2 0x9dc13885270ada 0xc4a4f8c2d9018e 0x1ba43764b0d93da)) (q (w 0x1bb642189168dd3 0x250248bc1411599 0xe04235494180ca 0xd6e1ad84f4959b) (w 0x15ac2b7854f16c5 0x6244f94b639086 0x2e06293829693e7 0x1642584c4171611))) (q (q (w 0x1712487cacb121e 0x172a40bc5c7102e 0x274606a89d10a3a 0x2e0e2c784970ba9) (w 0x10ca5c2c39f0865 0x1e5c3dc4b879612 0x2e262bd8a0a8f73 0x210c5b486f112d1)) (q (w 0x8841be4b698e0a 0x138c1954b8b844a 0x2e3e20b8430971b 0x26ee21e8a6d1375) (w 0x13a458784b30a15 0x2a9c5394a6d8afe 0xcce0e984df0666 0x2d8a539c5230ad5))))) (q (q (q (q (w 0x2ab636486ab155a 0x2ab45348b670da9 0x15fc3bb4aad879e 0x2ab6556857b161f) (w 0x52c3fd86450ce9 0x2dcc0e48b628ceb 0x16b407886d50196 0x1943bb857f0cea)) (q (w 0xa9c39a871f0f06 0x1bba556caad08f6 0x1c1423d857b14d2 0xa8452c4aad955a) (w 0x11ba556caad0e92 0x54433d4b9191b6 0x28120a8c86f04c6 0x232c3ba467b8ff6))) (q (q (w 0x2b745584a058f3a 0x11141838b938b2a 0x146428e824505ea 0x984131849304fa) (w 0x1fec32287c70b5e 0x69c2e385c50b9a 0x2e56113814b00ca 0x15dc5cbcadd1485)) (q (w 0x146412182f50aef 0x23b413082630946 0x17143fd867b0f8e 0x1db25ccc1a70b8e) (w 0x28125cdc7831196 0x1c4a5cacb9b172a 0x1ca25cec71f1196 0x2e5439a8b9f9196)))) (q (q (q (w 0x261a5cacaad173a 0x2e3c21b887b146a 0x1dd41f7857d0da6 0x1dc40328b98930f) (w 0x24da5ccc14b044e 0x15f433a8ba18b8e 0x52c4c382271732 0x28d45c78952930f)) (q (w 0x2e6621b887b0d96 0x261c3b683ef0afa 0x2e3c55e49878916 0x10dc43d86bf146a) (w 0x1c7c38983ef0afa 0x2b7a4c3c9871747 0x10dc21886c1146a 0x1ca45d2c3ef0afa))) (q (q (w 0x2ab45ca89870e6a 0x2ab62a686e4930f 0x2d524bdc31512f5 0x14e458884230512) (w 0x22245a9442388ee 0x32c0b6814308da 0x171c07888bb034e 0x19423b843d0b5a)) (q (w 0xcec25f893c96a7 0x205c20783d3121e 0x16bc30880f10196 0x24f603281a70b9a) (w 0x2b2c56d88090cc1 0x50c44488911013 0xf3c15f82f5127a 0x1b243778477087a)))))) (q (q (q (q (q (w 0x1594404493d8d56 0x50c22988891122 0x2d4c3fd893d04c6 0x1cf437786c90846) (w 0xf3c1138477087a 0x11dc36e8a051196 0x26ec5274565930e 0x2e5a404c4750966)) (q (w 0xcf437683990a82 0x205c5b983d30392 0x3c416082f50196 0x16bc30888ed04c6) (w 0x17142e687fb0f8e 0x89c03281a70b8e 0x23f429688fa87a7 0x2bb418880c50796))) (q (q (w 0x10ba40bc70516e6 0x2c243478889873e 0x115c08a830b0786 0x12fc16d807916da) (w 0x1adc1e98143102e 0x1ddc404879d0daa 0x1d243828795087a 0xf4e4c38565054e)) (q (w 0xf4c38f84771739 0x11dc5cf43d3930e 0xf4e4c383d30e6a 0x14422b2c0bf1455) (w 0xbc1e648ed89be 0x261e1888891127b 0x26ee09f813d0525 0x2dca515c18f03b5)))) (q (q (q (w 0x31408a49bb9376 0x299404e4a4f80e6 0x45e08780ff022e 0x2d4e20e808b0259) (w 0x22c09683830145 0x12f4185845696ab 0xa745748af896db 0x1a7a574c18908b2)) (q (w 0x2cbe23f8b2f00a2 0x6ec01381f102d5 0x2e5e10481da972b 0x1bbc56d8a7d1595) (w 0x14ac14786ab0d92 0x11fc14e8af9165e 0x6241e787770dde 0x2d0257cc73d07a6))) (q (q (w 0x2ce446d4b418afa 0x29cc293846d0d3e 0x1b925d3c1890ad6 0x10cc291843d074a) (w 0x8ac4cb4ba993e6 0x2c241d2884300f6 0x2e9e5d386b71752 0x2e1c4cf838108e5)) (q (w 0x2ce456584c30d1e 0x15bc293854d1702 0x130e382856b14e6 0x243c0db83a51611) (w 0x1c141e78b66933f 0x1c145d34a739682 0x62441d4b679682 0xc3406283ca9077))))) (q (q (q (q (w 0x148c294843d0dca 0x2d9c0708aed1076 0x29ce5a083cf14e6 0x130c57680c50de9) (w 0xe6427844c38daa 0x1c144cf880496cf 0x26a402c08905da 0x2014576807300d2)) (q (w 0x210c16d822b0112 0x11f423c84c30d6e 0x1c140c486d514e6 0x245c41d44c39682) (w 0x245e0c48003018a 0x10a429587d716f1 0x2b2c487829716a6 0x245c3ac893f00ce))) (q (q (w 0x15fc38281891146 0x245e5a086b7079e 0x1f5c272832b08e1 0x27b4262842b068a) (w 0x148c294843d0ada 0x2bb441d8a7d00d2 0xf3c35b891701c2 0x267e5a0857f0312)) (q (w 0x27b421587d71085 0x2bb441d80690a52 0x267c35b891701c2 0x10ae5a08705079e) (w 0x2dcc4878429036d 0x1d6435b893f010a 0x1fc5658b80836f 0x31437881150ada)))) (q (q (q (w 0x1c140c488a3036e 0x6de5a084790afe 0x4542b6802d1299 0x2bb4451c0c50de2) (w 0x2d0423c857f036e 0x210c16d8804836f 0x2d040db86b70e0a 0x1a40628866836f)) (q (w 0x10ac35b81b715da 0x2d0426186d51682 0x1d2423f88ca836f 0x6de1e98af9036e) (w 0xf4e21e815f1121 0x10ae18082fd0d3d 0xa2c56581571499 0x130e07080db0856))) (q (q (w 0x4941b481070795 0x2a6c34f82191092 0x2ce4295852d0f6e 0x62416d88431596) (w 0x8dc1d488ec820f 0x542402c57f16c6 0xd8a433c2e505ea 0xd8e25183050732)) (q (w 0xfee1d8854907f5 0x29041a184a316cd 0xec44bc861891db 0xc4a48bc3d70e1e) (w 0x9145c9497986ca 0x98c13082f50a32 0x158416f82bc933f 0x2c440ed884305f2)))))))) (q (q (q (q (q (q (q (w 0x2c5c11f8259044a 0x50c5a4815308a6 0x66c2c4899f0b72 0x54e21e8afd087e) (w 0x290c20680f507f5 0xe642da861b0ba6 0x127c55f84f71562 0xb1c16082f70ada)) (q (w 0x97a07ac555057e 0x14ac14742598486 0xc5426582df08e6 0xf5c1ed87dd0f52) (w 0xf5215ec6290f8e 0x15e43d484cb11e2 0xfee05f864085ef 0x25a407e8a370989))) (q (q (w 0x1316118822b03b6 0x1d642dcc0bf1131 0x228c26281b90316 0x97c13082bf0286) (w 0x1c1415186b70daa 0x6e623f847d08f2 0x13143ac80a702a5 0x293c0df81c30316)) (q (w 0x97c13082bf0286 0x1c14402879d0f2a 0xa8c35b86d51196 0x17dc34c81b91196) (w 0x17a43d985f10ff6 0x15c1208279143a 0x1840db80d501e2 0x6dc06a80f100b6)))) (q (q (q (w 0x16ac3d98a1c814f 0x6dc06a80a702a7 0x6e657888d0814f 0x6f411584c5087a) (w 0x62c0de823708fe 0x50c52785b90c7e 0x1bbc12f8261057e 0x1b2435587fb08fe)) (q (w 0x90450e85e90eee 0x54c06a80f100ae 0x29e0db80d5014e 0x29c39a847f173d) (w 0x17bc2d78940814f 0x6fe06a8a1d0e3e 0x1c4c4a080d502a5 0x9e415081bf125a))) (q (q (w 0x29720a9c0a7036e 0xe2c195833b0006 0x11dc468846d062a 0x1ca20dfc76d087a) (w 0x1cd413c82a1125a 0x29e0db80a702a6 0xc4a0a9c47f0541 0xd941c083ad14ca)) (q (w 0x4f40c28b62836f 0x148c2a08b14898b 0x6f45538470900b 0x10cc572850309f6) (w 0x2b14099450388fa 0x1374195897d001a 0x1534236846f0796 0x11f429185250a9e))))) (q (q (q (q (w 0x25f41c284729133 0xb6c1b281b7025e 0xcaa0dbc6f50866 0x2b845728503163e) (w 0xf2a281c47d0866 0x148c292854d036e 0x10cc37a86d905a6 0x23c6007832a836f)) (q (w 0x11e41e98aed020d 0x41e3a486d50e0a 0x29c441d805113e5 0x15aa4b4c479087a) (w 0xe2c4784107820e 0x4bc185846f08da 0x14942a7854d0796 0x26ca478c479087a))) (q (q (w 0x137c5a5851101c2 0x25c45b182db045a 0x14460c4847d16ca 0x2c244ac830d15d9) (w 0x1d2429387050daa 0xb6c29285630796 0x48414b874892b3 0xf2c4f0810f0a5a)) (q (w 0xd241b4836d084a 0x25642b386e5068a 0x1bd416d82d3025e 0x6de05a83cf036e) (w 0x10f456888f1020d 0x29c05a81b708f2 0x14445504107879e 0x2c2c281841706a6)))) (q (q (q (w 0x159c25c856b05b6 0x29b41e786d51132 0x29c05a8107098a 0x149c47d41078eee) (w 0x1bd421988430db2 0x6de3a487050daa 0x1b5458881c9102d 0x6dc169c7490e0a)) (q (w 0x1eda212c40f016a 0x23ec2198a9b09fe 0x1b545b1818f09be 0x103c21287490e0a) (w 0x972212c2a7014e 0x2da415f818f0c02 0x6dc36a841d0dea 0x171c2e287fb0f8e))) (q (q (w 0x194113814b034e 0x1d243ce871f0f06 0x4c17d41b7816a 0xc441858353001e) (w 0x6de16981b6898b 0x25f400982ff0795 0xb4e1a9800f0012 0x2aba281c18f16c5)) (q (w 0x26ec585852b01c2 0x137c0c781c911f6 0x1d243828b630daa 0xa9c21281b7079e) (w 0x41e0838777014e 0x140a0dbc22d1729 0xc144364425827a 0x2532281c33f067a)))))) (q (q (q (q (q (w 0x454041856d0626 0x210c47e88a30de2 0x2bb407f8b7a8a23 0x224115890f0256) (w 0x149e17681c90e0a 0x2c24050836b0799 0x8ac2938429084e 0x2d428886b70112)) (q (w 0x13141e645278e0a 0x20ec1928427082e 0x10f423c8a7112d2 0x1b5405a83cf0a4e) (w 0x41c2c380a70e92 0x3845c6846e8a4f 0x23ec48e852b0f6e 0x38402a4601831e))) (q (q (w 0x1b4192808f0326 0x1fc03c84c505f6 0x153408a85b90796 0x1bb442188fd0a4a) (w 0xf2c18882fa80ab 0x2474296825301c2 0x144202ac05511f6 0x15602a848b0c02)) (q (w 0x14b426288fb0a21 0x107420b83c7079a 0xf3c36a8055084e 0xa9c3a48705016a) (w 0x29c08385870a4e 0x7202ac107161e 0x15439a401d8b1a 0x1b61db840480ab)))) (q (q (q (w 0x16dc07b407f8a9a 0xd0c160854b0556 0x2b640fd83991486 0x1e543c185110a06) (w 0x1b543fd879d0e0a 0x2c5a083c4130822 0x201447e80f50a0e 0x41c21e847915fa)) (q (w 0x17ac38287950482 0x19ac30785e90ff6 0x1a6436a84130bda 0x35435b8a1d0be2) (w 0x1f5c02b82e30f3a 0x614207807f1606 0x1b5435b87771592 0x18c4171881b0e0a))) (q (q (w 0x28742f886990bde 0x5cc5ba40f581aa 0x162c12d80ef033e 0x287411385ed1312) (w 0x3d43ca879d0e3e 0x2dc05c80d5016a 0x142c0c281b681eb 0x11f42bf8a6d16c6)) (q (w 0x67e59b8b86820f 0x15ac3fe86d50a9a 0x1e0c0a5825d057e 0x15fc083871f1012) (w 0x28742f487fb0eee 0x35412080f50e0a 0x640b9800081eb 0xa8c07a87348033))))) (q (q (q (q (w 0x15602a8279014e 0x3d60a581450261 0x299c14780290985 0x2b6c0708aef0a56) (w 0x2ba414e81890d92 0x232c1e7873d0dde 0x15405380b508fe 0xc4c001888a820f)) (q (w 0x12cc4538a670702 0x4c61168b010972 0x15f41f78a0d0dcd 0xc6c449825c82e7) (w 0x174c0fd82ef1562 0x1aac1cc8ac90686 0x184448b84110a06 0x171c2e687fb0c8a))) (q (q (w 0x52c0328abb034e 0x1bbc3b884770eda 0x90c51641b7844e 0x1fec322825d0a3a) (w 0xafc0fd81a70b8e 0x2e6c37a8ac90296 0x89c37784230d56 0xf6212dc77500ca)) (q (w 0xf1c1d7852911f2 0x2b240c786010a66 0x1bbc1e7825b0d56 0x104420980b502e6) (w 0x5cc3ba81b7081e 0x96e05a80b9016e 0x5b45cd82f51059 0xc542358471087a)))) (q (q (q (w 0x1f741ed87a90996 0x6dc12d87c307ae 0x1dd405b80b90d92 0x1f1c31480b502e6) (w 0x5b40a581be836f 0x6fe38988bb034e 0x6fa12dc0eb014d 0x6dc2e2860901de)) (q (w 0x1dd4389822704b6 0x2d41e781730e7a 0x6de0838055014e 0x159c18a830311b9) (w 0x2dbc238843914ce 0x10940e484df0cc6 0x1b740328b631736 0xfbc1508b9d0dde))) (q (q (w 0x2e2452c857b08f6 0x29c02a80b5036e 0xc544684107820e 0x1dc4281833d0eda) (w 0x13bc4b187f0836f 0x1dc411281b70732 0x2c6a0dbc4130822 0xafc5588a4f0b72)) (q (w 0x3bc0db425b8ee2 0x7ec0c2825b1312 0x2e405a86ab1592 0x17b430786ef016e) (w 0x17c434c881b0d92 0xb8c50e85ef0c62 0x183c0df41b781aa 0x287411385ed0b16))))))) (q (q (q (q (q (q (w 0x3541e7871300ca 0x29c02a8107036e 0x2d402a81730eea 0x20d440d41b7814e) (w 0x25c40c28130837f 0x2d8c26f847b0a16 0x296437782a10af6 0x2d40db8b8907de)) (q (w 0x41c13c80a700aa 0xfbc5c48172820f 0x29c05a87290263 0x3d202ac10700aa) (w 0xa404e40a78482 0xec41eb40f5805a 0x89c35041078822 0x6de466823c82e7))) (q (q (w 0x3a0fdc0850139 0x1d4a11ec365070a 0x96e33a8677016a 0xa8e33b88b304c5) (w 0xf12211c37d09b5 0x20ac13144258626 0x136e3e7848c884f 0xf12277c3b7078d)) (q (w 0x10040964507876e 0x4960448b55024a 0xa440b680cb0fa1 0x1d3c2b54401851e) (w 0xa5c5c0823f1536 0x248c32688948a17 0xa0428d89ee8a23 0x149e4e8851f0b96)))) (q (q (q (w 0x127c1e5830310ad 0xafc2b5856f0a4a 0x19b41d18abc8a97 0x26b22dbc43710f6) (w 0x1234292851d0df2 0x152c0a5864504b6 0x152e3228675016a 0x98a2e5c5250789)) (q (w 0x1fec2a545eb9402 0x53418384448a97 0x1f1425c82d2888b 0xcbc1c942d38cda) (w 0xe4e4f68424865f 0x5d4212c0d50a4d 0x5d418c84248a4f 0x5d447f84248c03))) (q (q (w 0xc942394425879e 0x2a8a336c4e30322 0x8744e246e58fa6 0x193c0d38863125e) (w 0x158c12d85c70c16 0xc640a58065057e 0x22344a0425b8a4a 0x1b742918a1e8ac7)) (q (w 0x12cc4d789bd0fde 0x14941c946dd8902 0x15ac4d185ca8ddb 0x1bd613580c90ade) (w 0xf142f183031531 0x91435885e48df3 0x97424b81a30486 0x192c04f85a100ca))))) (q (q (q (q (w 0xa401682bf0722 0x15ac21689df002e 0xe7424f85011346 0xb4c3e283cd0a4a) (w 0x52c1f78537140e 0x10da169c54b0b8e 0x1be4131439189fe 0x15bc4d682bf0a4a)) (q (w 0x52c16980b50722 0xb4e1f785370b6e 0x2e241698b070d5d 0x246c49b42d387de) (w 0x10b61f78b988723 0x13fe36c8a350dd9 0x2892280c4811195 0x24ac28345b787de))) (q (q (w 0x11242e546b18a9a 0xbfa224c56f0ad6 0x2ddc00786d986a6 0xf142b287930a4a) (w 0x112446546f9898a 0x8bc0ed444987de 0x1d4e18c88648e9f 0x8ea3d4c0b504c5)) (q (w 0x145c2f9423b83ce 0x172c2b541d583aa 0x17ce4c186de8b97 0x1d52378c6f10ad9) (w 0x16243014755818e 0xebc4e9833a8b13 0xa5a301c7a30632 0x8bc09247c3835e)))) (q (q (q (w 0x1f3e00782fe824b 0x245a3e8c4cd1481 0x35c3ff47d3862e 0xcdc00d830881af) (w 0xf4422e401b867a 0xd9422843d18a36 0xd5c1cd445d86ce 0x10c420781d48faf)) (q (w 0x1fbe07082968fbb 0x256a3f8c06112d9 0xc7c45e47ff8766 0x2b4c2ba431f81a6) (w 0x2026266880d0f8e 0x714110835b157d 0x205e207890e8443 0x206e235889708d9))) (q (q (w 0x9d23e9c7d307b5 0x22023adc56d0eb6 0x20ae05280a10082 0x1d6e3ad83690ad9) (w 0x9d23f7c1930fdd 0xc4422b444f889e 0x75438e482d82ca 0x1dbc30087129077)) (q (w 0x96c27d85669087 0x8bc527821b12e6 0x142c56d86ab0112 0x10ec3778b6305da) (w 0x194288816d0296 0x6a432681a68437 0x1224502822704b7 0x194364821b09f7)))))) (q (q (q (q (q (w 0x1db4389873d0296 0x13ea10dc8430ede 0x1ddc0a580650af6 0x86c3b7876d0e26) (w 0xb4c38a421b8e52 0x180a27dc57f0e3e 0x152c305862b0cf2 0x1942bf83ef085a)) (q (w 0x87426588e2885b 0x69c4978b630daa 0x1adc2e3864f02da 0x1d240a5854b0a22) (w 0x180421687050f06 0x86c2bf84fb00ca 0x69c40c85c4885b 0x1e0c3ce814b044e))) (q (q (w 0x2e7453480650632 0x52c032825a89f7 0x1e0c38f879d044e 0x10b424484fb0afa) (w 0xb4c244425b8436 0x1e343bd857d1196 0x1cd212dc21b04b6 0x86e10d825b174a)) (q (w 0x147c1e8897f04fd 0xb4e374821a84b7 0xf46169857b0eed 0xf461e8858705a5) (w 0x149c39e829b13e1 0x86c18c83d10e26 0xafc492421b8ede 0x174c3b982f90aea)))) (q (q (q (w 0xe641cb849f094a 0x1a5451f84f31482 0x203432985ff0cca 0x89c26681a90cae) (w 0x1e0c38f878d0f3a 0xb4c2be857f0f2a 0x1ba402a821b8436 0xf4612b805485a7)) (q (w 0x10b63bb857b05a5 0x1d6a27dc2e30e19 0x24e41e685250a5a 0x31c4f882d90a66) (w 0x10b410d80550a17 0x152169c77705a6 0xfbc49681310dea 0x4c6169821b0afa))) (q (q (w 0x86e10d80550eaa 0xf7a169ca530529 0x1b3a216c3b507d2 0x1374494452781ca) (w 0x1d8c29388aa8a97 0x106c36745278e86 0x124a293c7630a4e 0x12440a587cd101e)) (q (w 0x149e29387708927 0x159e1238ab90ab1 0x1e7a301c16f0cb1 0x15d2326c7790b02) (w 0x16843e3868b1656 0x90412f8b710bba 0x107444446598a86 0x10744fc842e8d9f))))) (q (q (q (q (w 0xf7446c832a8eab 0x11b4237829309ba 0x180c06682808eb7 0x33612080b70172) (w 0x5e617481791231 0x11b423580530329 0x203e146846c85d3 0x206609f81410a5d)) (q (w 0x69a421c053052d 0x52c032889503fa 0x10b454a8a3290db 0xfa456786f90832) (w 0x19144a74881876a 0x114c0f78a6a9113 0x11cc09e8a2a911b 0xbec4fe4893887a))) (q (q (w 0x3c0098353112b 0x27fa1a9c3a514ca 0x37c17d48978832 0x2bb414b489981ce) (w 0xb0c52148a38496 0x161c2b748a78596 0x10f423b846a8b0f 0x1a440bd86929157)) (q (w 0x10ec3a684cd0576 0x13141e2417b8942 0x22ce1668b7e8577 0x23660b289091121) (w 0xf7a46ec0c713a9 0x282a478c2fd05fe 0x150c2d348f98b02 0x1974258491785c6)))) (q (q (q (w 0x11dc22a44b186fa 0x198410b8a8a8cbb 0xbe2330c1c9031e 0x89c35949198592) (w 0x248e243881e9237 0x249614e847f1499 0x8ce01382331595 0x1fc2494c41311d9)) (q (w 0x2c4a495c6550c22 0x904372494f87da 0x4f40a0846e8dcb 0x256e24089fa92b3) (w 0x10ba0dcc4770371 0x343ef4969874a 0x21c23efc141027a 0xd84204487186ba))) (q (q (w 0x25fe113891692e3 0x260e0a0813b08a5 0x115a4cfc4bd08ad 0x26ce0a0813b0966) (w 0x1334559849d1179 0xb242f9449d8f8e 0x4ec45845f3857e 0x26f622984c70282)) (q (w 0x271609d813f14e9 0xb8c31b895f0d79 0x34003813f0022 0x26f24afc2df027a) (w 0x72e0a0813b0396 0x154a4dec9a10dbd 0x75c5248819069a 0x10542a949d1876a)))))))))) (q (q (q (q (w 0xed440c81d713a2 0x4f42748b5c83af 0x268240cc1d10282 0x169c09d813f057e) (w 0x27ac36f895f0a86 0x13fc21b45a7844e 0x1c244e8c57d12bf 0x206423f861f0b4e)) (q (w 0x1bbc1f681b90c42 0x13a409e814103a2 0x169e00680070022 0x89c45287cb158d) (w 0x11fc298861f0be6 0x236c384854312b2 0x1bbc0e884e90afa 0x132c00680070022))) (q (q (w 0x35433c87d28be7 0x1914314863700be 0x199c332829b0b9e 0x2b1c29d86df0ce2) (w 0x1bec30f822713d6 0x17cc26585a70dd6 0x74437781b90c42 0x44274813d0282)) (q (w 0x2e422f9c00d000e 0x5040e885f308fe 0x4c22f9c4e9027a 0x6e42f9870915de) (w 0x50409e800d09d2 0xfbc2d386eb03a2 0xfbc37745f38dde 0x1f2e4e286de8cf3)))) (q (q (q (w 0x19e43e585310869 0x187c1c4870913d6 0xcac1c086210262 0x11b4239847708fe) (w 0x4f42d386eb0be6 0x1c00886ef0282 0x263c31b4131801a 0x1f2c14f829b0c3e)) (q (w 0x1c00881310c7a 0x50612b8709001a 0x13342a18aff09e5 0xb7c4b144358942) (w 0xa744d5817d0f8e 0x7f4112803f0cfe 0x10d43e688a50c6e 0x13342a180a90fd6))) (q (w 0x4c431e86fb05e6 0x444f586db0592 0x504320800d000e 0x3400380110e12) (w 0xafc16489bc8283 0x9fc13b027e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,234198726703366148),(2,117658348609669),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80274013601924),(12,732877127905642402881946689554),(13,12102523333613684621382),(14,6003845798770920023015486570676228),(19,8560118009301034123397),(26,7231862348606625349765),(29,886453927976544622506294968343),(37,113260906021007),(42,139103724535895),(44,15348082927576656674823),(46,1477228511097069575),(47,1333121018260430853),(54,137453853434015),(55,14496997523),(63,139103120875679),(72,8301967182757513912470),(73,125356943515816),(83,421967749017621098016838501415330152333316),(84,563012082740944949),(85,124824616366432827151122451),(102,8052884167512744383904839171907605),(104,1657386792527913040),(107,1787976884513071108),(108,1540278906819895303),(122,936857034120347781),(124,155037515333659),(129,8191196642473344655502),(130,981886983952621719),(131,188022595969046),(139,557121078051334127943425261701),(145,62871189992352237745176712),(146,4888615376302194322882468875739272),(151,1040433780048076967),(152,136904701141105),(153,9335137996365679403184),(154,138554573168781),(155,1121500773102297223),(156,136904097587350),(159,10939768893),(160,1135044006234693733),(168,762603104460526585018107199494),(169,9187528014426543669428),(176,101167217877125),(179,810742502202318980),(180,1026915284316102788),(181,1026919682631049348),(185,92368641335345),(188,4501501006575768625199),(189,4612194981816908365865),(190,262460819745340580137078677510),(191,10847144912193109417990),(202,819750800968704134),(203,1387177408666705956),(204,1035923583082487942),(206,130868507639794965915516969),(207,77380403125888047004614815),(208,115154353777909426801123369),(212,1612350795918647383),(214,33249260523574189116170278),(215,126455716831369),(216,1724939137335410775),(219,1080968925808935056),(220,75264487748623469882228902),(223,12618973617584331014166),(227,1769972931565568044),(229,1135039063063830691),(231,123709488234655),(234,62129319952471),(235,9298280535915767718051),(236,563012082741321798),(237,102266259734690),(239,7768410484947010900460645147361286),(253,7674561686727914750087),(255,1720550987703746607),(257,1711436585126035509),(261,68009752131199995640766599),(262,131957436039345),(269,139103523110999),(272,911161349783907547429162565679),(281,40047699364997350205752611991805223045),(284,188023401308247),(285,1080967826297438376),(286,1076480171736342663),(294,6936804533563708219540),(298,837771247731761301),(300,1387141674538803220),(301,272377941987911969985345806358),(318,1261055727171174407),(337,1032535088021565812106118635556),(341,126035017979635242799349786),(344,1135011022027194523),(346,8191174119527405502606),(348,124258908332187),(349,1031444175932506318),(350,1022608294705032921024213737494),(359,842272648067317908),(361,69520835582720337681768598),(371,32039854985043497454067756),(372,71939646596776408078729384),(375,224851335888900),(376,828762948898046100),(377,1616860993286889573),(379,945889561695021247652740915262),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(393,125358017388676),(398,4058747620859629395990),(399,1860047126156468231),(404,126458200178887),(405,117661570228358),(406,126457663250566),(407,589328980125787105439928926342),(409,4888635188481643205669913334481065),(417,1837526928123871308),(419,923326993851793540),(421,932334193106534532),(423,277331515939669825596911108140),(424,986377388634980484),(425,8302016736099592421521),(429,61147003104704681321083656176239247404),(433,15827815377532200001548),(441,1657386792527716400),(443,14094852772111974023247),(444,227056735150159),(446,1842030525603495980),(447,128452427041132916653998094),(456,1333197440761012260),(457,125358822801612),(461,4132548103554900541516),(488,139103723774005),(489,1044962122512277637),(508,62128246087728),(509,810729855536627764),(512,470472832268456805746699124823),(514,1126021967331868831),(516,477432693832400972),(529,277332120402588641210264829996),(530,8854941615169538023465),(531,1337602078234935316),(533,574474000446768720772995268740),(534,123709958054086),(538,4612194981816908087344),(546,1603336999258103813),(547,13134644792563807584292),(548,9445872513349582594236),(551,71637304308265030409142420),(558,1044961022799651021),(560,16711868437),(582,11363649245956354228265),(585,3948067158065498464297),(586,115456917283210310982418476),(587,1333121018059104264),(588,4612109404625277739030),(589,12282224787),(590,8377090783557078034445216713990214),(597,1603350193599430733),(599,13429734148748914294828),(600,307042076882518952194490089516),(609,4706091014078297540169694620868744),(610,125908712800453),(611,1135039063399170220),(612,1135037413527748780),(621,30527664611779644701933609),(626,131957436039342),(627,131407076245678),(631,14698610836),(637,100066832932904),(639,9445872508401713086673),(640,1139547611097506017),(641,54500498012690629842802972243997556740),(642,68725785681975),(643,14698610884),(645,9482766001497739919541),(648,31133566489221897969254408),(649,77380587593332631719747760),(656,1945622115810689074),(659,7181353014),(677,8892375605650516467910),(681,138555311210682),(686,1711436585126035516),(687,1040457421158785193),(689,26296165957184563393626132),(690,1769619),(691,63140865403075485482535976146993307694),(692,25636487227),(697,14094452012774811615326),(699,7748182560120589240446779172274220),(707,9335169525961855860924),(708,178671847522308),(709,3481897),(710,216055242866692),(711,218254266122244),(712,67102135280663800927477910),(713,477432693832425550),(714,222652312633348),(715,7748447747163028619411),(716,1837528577726980174),(717,15385147558008749203476),(718,123709958062161),(719,1013432525396541492),(720,3547445),(721,227055459819558),(722,6247229764068414440926157362839558),(724,3318037),(727,3514649),(728,3547417),(729,3219739),(730,3318043),(731,9445872513349582594196),(732,12617769107),(733,756686660008181800),(734,1031427681043259561),(736,3252519),(740,3449129),(741,1153060607324881084),(743,3547433),(744,1571814550109012044),(745,1824016129241759820),(746,1783483730447679532),(747,1819512527466643500),(748,14497276052),(751,65591494578024475350147206),(752,3121461),(754,262474420308376188456381071364),(755,2548009),(757,1607818055877165076),(760,3547447),(762,1085494517078286505),(767,3547457),(768,56630687752233),(769,262460819782225059435908317188),(770,3252549),(774,1481746407194722384),(775,3481929),(776,3514697),(778,124826092304153396034289690),(779,277332120402588647808677019694),(780,1783483732595425356),(781,3318109),(782,80273342496875),(783,756685010740740136),(784,1026900988382969956),(785,1134987379439861884),(786,1080944183911415920),(787,180325276221481),(788,3383639),(790,3449175),(791,33249260460539738191224854),(792,3514711),(794,963850593599782998),(795,819735405523927094),(796,8560329705974398263431),(797,1121523315305275561),(798,1035908187637710950),(799,123155101302916),(800,810728206269186100),(802,3416421),(803,3449189),(804,3481957),(806,1157563659410440304),(808,3449191),(809,3481959),(812,37783101106373986005458964),(814,9187519006130528878756),(815,1153045214162247839),(816,8560329682882506645654),(817,8892375605650314944687),(821,3481969),(822,1040455772629491847),(825,36875853429412795251048468),(826,126039962567257065372590100),(827,15385039458423552778281),(829,15385071001762416369684),(830,6247244619348885847475057709973510),(832,8892267487367984693388),(833,68915560935102388437680265),(838,3137845),(839,136354073264332),(846,100617462030469),(847,8560329705973257527465),(851,563012082740944937),(856,9445872504553489522904),(857,4612194981814290841648),(861,8781695141208258961583),(866,86871217586308),(871,1013428677306998929),(872,1657386792527724585),(876,65894242622850078675615876),(878,9445872513350387933352),(880,13134545706772720951337),(882,3210012724991399206932),(883,9445872508401713086612),(884,17181941941),(886,138004011876556),(888,9335178533160573436052),(890,77380587534777038927208597),(892,9445872502353728045262),(894,1035926876180766772),(895,1153058409375260841),(897,1153060606586691772),(899,1153058408301519029),(903,14648255077280829849604),(909,1711436585126060123),(914,1080990366486618164),(920,224855966539780),(924,188022327394323),(930,123709488029855),(934,1720443784716410974),(935,8892168410377017901201),(936,846777897163571333),(937,1477237308465381417),(938,8302007724501015715990),(939,8412562075508719026324),(940,136349240836228),(941,4888635188482085977067278801715366),(946,1657386792661942317),(953,222108462866476),(959,115465624150921100168577086),(964,14094924823110015828030),(969,15369699461),(971,1612356293946564646),(973,1860048775423967270),(977,1540287703718486098),(978,855785096552554646),(979,210015110283326),(980,1387190602873348132),(981,140754200223928),(982,34156213174254881670037540),(983,3210102802482377187336),(984,3800452665382459850760),(985,3383607),(986,3416445),(987,1071984270166614182),(988,115465624150921100168511526),(989,1130522268155822230),(990,981871590118670476),(991,1396183508611162134),(992,227055459819542),(993,69520245214845787398389897),(994,1153060608667222164),(995,3383679),(996,3137917),(997,12349366324),(998,1612349146651205702),(999,65894242622850079749456004),(1000,1720437186975457367),(1001,7221384604042931439805398318759940),(1002,1616854395545960510),(1003,4132548103554900541509),(1004,210015110414430),(1005,9187491976835109216406),(1006,9445746394410288734295),(1007,127558852722851),(1008,210015110414398),(1009,103374594950228149008785430),(1010,210014908956727),(1011,210015110283319),(1012,3137857),(1013,4612194981816908087334),(1014,1724940787072729168),(1015,8523251546600273862791),(1016,180326685523973),(1017,103366442524819),(1018,188023401275411),(1019,1720437186975481918),(1020,105015844151461),(1021,3416373),(1022,1153060609002676412),(1023,188022797295635),(1024,8781695141206178586793),(1025,950360688592978068),(1026,14094443003379419758654),(1027,1153058409375244457),(1028,1860048775423909950),(1029,1711436586065633325),(1030,3383655),(1031,71939646596776408280129687),(1032,950360688727212182),(1033,3468267142023198670868),(1034,4612194985665198800944),(1035,55314702657001201704509535),(1037,8781695141208057888974),(1038,1715904446934171668),(1039,1121523865061089449),(1040,1391681012522254396),(1041,208915598639164),(1042,138555311251631),(1043,3121463),(1044,732949363068065805943653335046),(1045,7674638260567641563276),(1046,1062975421308903557),(1047,1017933926738911410),(1048,1400688211777126460),(1049,3449161),(1050,3137847),(1051,1121496924677243028),(1052,76171182117838041390874820),(1053,8855193816749140795432),(1054,1463728159052120140),(1055,1031424932129874068),(1056,108210298332287599078989862),(1057,7342659925882862485639),(1058,13134536697924198768681),(1059,1126024165750956215),(1060,8301953676907440758934),(1061,1711436585125773371),(1062,75262384554053699334561942),(1063,1139511873076895877),(1064,1711436585461653596),(1065,210014909087799),(1066,1139534965237235890),(1067,13134568224770857803817),(1068,140754200363223),(1069,1333127614860410888),(1070,1711436586065731629),(1071,14020088513050473570349),(1072,2582850441485029261320),(1073,180325276237865),(1074,180324605132841),(1075,93091199274968273414946822),(1076,14020088513049064480837),(1077,139102919516319),(1078,1333121018596024361),(1079,1387164214124453908),(1080,180326148710470),(1081,103915996954786),(1082,1153058409979240617),(1083,169876023050248),(1084,2924873),(1085,140752589619407),(1086,30528992813381748808515604),(1087,1121499673590669445),(1088,633901773121827541579982102690),(1089,828761849185280148),(1090,1121499673590669476),(1091,1121500773102297238),(1092,1878060425154437188),(1093,9445854489603680559238),(1094,71335183677961894102368397),(1095,14497234965),(1096,1044961022799282309),(1097,71939609694265668510605484),(1098,8302003196159423725700),(1099,9445746394417134690449),(1100,7932987261437885997188),(1101,936845491127328910),(1102,1333121018595975206),(1103,137454121574547),(1104,262474118076966323544475885574),(1105,74960411403113267213885572),(1106,14020088513050473963580),(1107,37782843000590586591289390),(1108,120409141010580),(1109,1121527164602982598),(1110,1153058409375260853),(1111,8560320698774472663204),(1112,1044961022799618212),(1113,11363757328498919055401),(1114,118761685811348),(1115,118209647992979),(1116,136904768676024),(1117,162730942472230),(1118,15237506057473788264470),(1119,140754200305848),(1120,75264081708555524902273188),(1121,8892267488468435869832),(1122,1720442135448969310),(1123,197370525368414),(1124,9445818456959042117839),(1125,139104932921569),(1126,12819210398),(1127,1044962122512515238),(1128,1121523316177813670),(1129,1607853794636169276),(1130,1013430327178879174),(1131,972895730301067411),(1132,8560320675683117465733),(1133,131957435981998),(1134,15101255861),(1135,103365704196244),(1136,9335097462319832539309),(1137,71937838568131166416920721),(1138,8560329705973257527431),(1139,1855545176266244144),(1140,1612350795918647366),(1141,1657386792527913008),(1142,8276169015705240427661283792969806),(1143,1153045214363582679),(1144,67103352950414751847989380),(1145,1040455766186188839),(1146,1121523316177961144),(1147,9187564043226247266488),(1148,1121528813870391512),(1149,8523224525002509770911),(1150,9334836222201068511380),(1151,1080981565830127687),(1152,1044962122310688903),(1153,4612194984565083340848),(1154,1022420481855627428),(1155,180333128056840),(1156,1022418282630906004),(1157,8523224525002509566087),(1158,1612349146651090982),(1159,67102135271651103913197713),(1160,8449437547608159715461),(1161,1076461478293684399),(1162,828762948898250902),(1163,4612194980714644955184),(1164,1441220604396478512),(1165,4612194981814290841641),(1166,8191183131675536384150),(1167,8892344050210917417096),(1168,103365167186053),(1169,1121528812863414441),(1170,9187518980837935972488),(1171,1612349146651181143),(1172,8276169015705240427661283793035351),(1173,197369115754501),(1174,139104932864184),(1175,1612349146651205719),(1176,1396163717401862163),(1177,1396161518378606614),(1178,8191210140077483237511),(1179,162730942472228),(1180,14497235125),(1181,118761350144133),(1182,118760410488965),(1183,779215654939140231),(1184,1261055728110870548),(1185,13134644792563942072388),(1186,208924121587772),(1187,1711436585461653564),(1188,125358419968181),(1189,9150431836806961201300),(1190,16845930644),(1191,9187564039927041032361),(1192,1603336998922854436),(1193,1026940575633997924),(1194,14430011540),(1195,108312969494662),(1197,616566985794377865346520776836),(1198,14430011573),(1199,9445872508401713160408),(1200,972895727079120967),(1202,8892262985418564313228),(1203,8892371093253319286929),(1204,1013431976446238865),(1205,10920963408737201324040),(1206,1477236207812411397),(1207,1715930838434857028),(1208,490950639741517902),(1209,936845489248256133),(1210,1540287703248683030),(1211,1720437186371239983),(1212,125358352932996),(1213,180333263233032),(1214,1026940575633998021),(1215,4612194980714644955177),(1216,16711868564),(1217,129757943210147),(1218,8892267488467496321164),(1219,1044961022799708293),(1220,270246217769156630),(1221,896315842521899142),(1222,70126220951332925597876358),(1224,59847953106111429574983815),(1225,69823657410009289765077124),(1226,112712559526033),(1227,7674638264415529607308),(1228,8892267488468435869836),(1229,828761849185288354),(1230,6493970066010503446663),(1231,9335083949870273822884),(1232,103366241173668),(1233,130307430326404),(1234,1711436586065690677),(1235,138555311210687),(1236,98967322140813),(1237,104465954168995),(1238,1139548160853377249),(1239,1153060609606951141),(1240,633901773896658357116762423493),(1241,1139543212245418147),(1242,68915560935102388437680260),(1243,14698446996),(1244,8892375604550803300525),(1245,8523224525002106986646),(1247,1121526065091354820),(1248,118761685827734),(1249,9187519006128649724039),(1251,1153054010859307213),(1252,69520245219352135872135336),(1253,9445854485204156858468),(1254,846783026873813153361980653572),(1255,33249260510085932839911446),(1256,9335174029560946368728),(1257,14497235013),(1259,4169428079254102523912),(1260,60150848751903525773131908),(1261,1031425481885761669),(1262,972895730301067399),(1263,1603340847884836900),(1264,1004390138212679820),(1265,1540278906820018231),(1266,1126026915805282482),(1267,1387141674270367764),(1268,170427993702422),(1269,563012082606710825),(1270,14497235077),(1272,16980050101),(1274,1153054010859307153),(1275,1139543211977195665),(1278,15101255876),(1281,972895731106570390),(1284,237502900961340),(1285,1153058409979633880),(1286,1153058409308528856),(1287,999917878962176135),(1288,136904097587335),(1289,72544109506583725417742471),(1290,1121528813937500376),(1291,1121528813937500375),(1292,9335137996365948010660),(1293,3210102802482377187369),(1294,170427993726998),(1296,1153045214162190431),(1297,846777347407683732),(1299,197366028582950),(1300,1130525566757953671),(1303,1135026966690889852),(1304,175925887426608),(1308,170430141227061),(1309,1135039063399170237),(1310,1121523315305283753),(1311,1657386792661942313),(1312,210014103625815),(1313,32040039493016630860300332),(1314,8006774238283755307172),(1315,1085480221950484616),(1316,1121522765952377038),(1317,999919528296767638),(1319,12617654405),(1320,1139547611097530552),(1322,8523224525002509721750),(1323,175933739221052),(1324,1139547611097522360),(1325,1085497268072390852),(1327,209461126332464),(1328,8560320698775277699221),(1329,112710277824657),(1330,1013429776952729733),(1331,15235317908),(1332,140754200363233),(1333,71335183677961894102401192),(1335,1139547611097530584),(1336,1040457421293019305),(1339,136901480063140),(1340,99516138307731),(1341,1860038328989499447),(1343,8449626711987856973988),(1344,170982246301751),(1345,1337629569381580838),(1346,1121523316178034872),(1347,1121522215793647785),(1348,1139547611097129129),(1349,71939646596753318401589398),(1350,1071983720276615337),(1351,8412679160296561352741),(1352,1139547610023649464),(1353,123159933731020),(1355,11363649242107862130708),(1357,140754468831411),(1358,15906218132),(1359,981897982156111924),(1360,981897982156128310),(1361,1396163717401862197),(1362,1071983720075411495),(1364,10920927384338698674184),(1365,1071984270166999175),(1366,9445872508401713111244),(1369,1720443784716410942),(1370,4612194981816908103728),(1371,1085493419445690537),(1372,37783101318059662709833774),(1373,62128246087688),(1374,981897982156013608),(1375,202317723697199),(1376,1477237308465479748),(1377,139100570427539),(1379,13577366650333441073200),(1381,860288145685758111),(1382,8781695141208057848015),(1386,1720442135448969263),(1387,262474420123940274566078980100),(1389,1008906932516479108),(1390,1720442135448633391),(1391,8302039248048468779060),(1393,11363685274753373192237),(1395,1657386792527462447),(1396,9187518997881305768086),(1397,100616253898804),(1398,1116993323573371012),(1401,1824005679384510468),(1402,136351724003460),(1403,1121528813467394217),(1405,1153058409308160169),(1406,9335097462319832473769),(1408,8892375605650314879142),(1409,1117016417277452433),(1410,1153054010859258001),(1411,1139543211977146513),(1412,1117016417612955807),(1414,1026939476390805701),(1416,1153060608197116066),(1417,9187564039927108141225),(1420,1873531533537984534),(1422,1008905832333623428),(1424,122603935817783),(1425,596757225156504618829234905250),(1426,153937466523655),(1427,1044962114592628775),(1428,75264155630643656852258966),(1430,1116980129165262980),(1431,75264155684703895750516887),(1432,9297983259302731743356),(1433,1135039063399039124),(1434,1121522215793655977),(1436,8523220018653901873302),(1437,1153054010859258061),(1438,1153058409173934249),(1439,120407194763404),(1441,1044936280432255139),(1442,62129319927895),(1443,76473782579680766376657084),(1445,4888635188480499354405059534512278),(1446,238047958835222),(1447,1153058408301519017),(1448,4827787959671130380271401805692950),(1449,8301967182756440096913),(1451,1121523316176773159),(1452,1337603177880895510),(1453,8560329705973257265287),(1454,8855482117502895767718),(1455,594283459037677016870997336200),(1456,76473782543651418662207660),(1457,1153060609002422434),(1461,71335183677961894102442152),(1462,1139536614974398628),(1470,1062963875027648657),(1472,1130507972356915350),(1473,49183586029541293431822139553807908868),(1474,1153045214564835473),(1475,9445849982155896750239),(1476,1139547611097522392),(1477,1842034377115516977),(1479,1153045214363582623),(1483,860289795288826018),(1488,228701640138788),(1489,16979918888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694588,get4 s2694588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac0fec5310861 0x75416f8637081e 0x75c37586b30d4e 0x187c11383ef027e) (w 0x50437981cb090a 0x18f437784e90e12 0x3400380110262 0x1ac443d86f88283)) (q (w 0x15f446584890397 0x1f7437541d787de 0x4c431e848510b2 0x15f400680070022) (w 0x75c377814107de 0x15f409884e912be 0x1d6437783ef0282 0x4c60068011000e))) (q (q (w 0xf7a0a0c3e912bd 0x4c444a41d787da 0xd1c1a583511526 0x129c2ab45a78262) (w 0x11ac10984e48aaf 0xfac1e4421388de 0x115c0f688de8793 0xfbc1e245f3953a)) (q (w 0x4c417f82fb0c3f 0xd441a3834b1526 0x133449346798262 0x19e633c87588d4f) (w 0x11cc23581890915 0x1ace20a8a0e8917 0x4a1ecc51707b1 0x10f4190852f0806)))) (q (q (q (w 0x115423a8a3a8db7 0xc440b2882d1296 0x2d1a379c43d107e 0x9a41e58525076e) (w 0xae237dc05504da 0x1bea40cca790772 0x76c44984e3098a 0x1bee382854f0a9a)) (q (w 0x64c237844b0ad9 0x10f437d889f0eb2 0xa94134816302ca 0x2b2c45146fb82ba) (w 0x25dc2eb483f8e0a 0x2dc2c648958ee6 0xfbc2db86e68b1b 0xda44d885368dcf))) (q (q (w 0xf1c1e687c50a4a 0x228e190854a8f8b 0x24f22b1c2410ac5 0xe1c04d48df8066) (w 0x12d42284387814a 0x292a49ec481124f 0x89c48c4959883e 0x97428c88a49233)) (q (w 0x192c32485a10d0e 0xf224b1c4a113be 0xbc1e44977876a 0xf921e4c3b50066) (w 0x26324c7c38b071e 0x2c408649b196b6 0xac408a40b1815a 0xd5c18442b1821e))))) (q (q (q (q (w 0x26f6243895e86af 0x27f41c98365086d 0x105452549c5876a 0x197621e865c93ab) (w 0xf324efc41f0989 0xe7c54f49ef8616 0xe9c28949f3874a 0x198446d8a8a8a27)) (q (w 0x374478466187ba 0x1c8a478c99301c6 0x194442049f985c6 0x271439348418be2) (w 0x15f40cd821b07de 0x271621f87370e52 0x197a0a0c57d0281 0x1cdc36083ed0afa))) (q (q (w 0x28840ea465f8e52 0x232c243873309fe 0x1c2c32f872707de 0x1cdc2be843f138a) (w 0x1f7439944ff8e52 0x15f439383ef0a02 0x13fc39587290e6e 0x23bc44082a08a03)) (q (w 0xfb45488537090a 0x15f427f872b0a02 0x13fe36f87370e52 0xfb45c48a0d0281) (w 0x13fc39680550e4e 0x13fe39b87290afa 0x1276231816d0939 0x14da280c2470c05)))) (q (q (q (w 0x2104349465f8902 0x4aa36fc5750d32 0x12d452d47dd81fe 0x3941f34841898a) (w 0x18402d858e9103 0xfac1da83de938b 0xd3420a8a4893f7 0x174c3b9880893ff)) (q (w 0x75419b84130c12 0x27fc28387270606 0xfcc1ca872f07de 0xd341d54a0188b2) (w 0x28021d5c4e90692 0x19bc06884a9094e 0x1c9c37e83370c22 0xc0c22c839513fe))) (q (q (w 0x1cd41d583ef0a0e 0x20343e3877e81a3 0x13fc39a43ab899a 0x293a068c0d10953) (w 0x108454f466f857e 0x1efc429477f883e 0x206040836e8f7f 0xdf2451c4751145)) (q (w 0xc9c1f14a0185ca 0x22264448666940b 0xfea4a1c6451285 0x2b417e43fb818a) (w 0x27ee4fd8a110272 0x1a8c4f981cf0d81 0x2a7a503c3490e52 0xf945148323080a)))))) (q (q (q (q (q (w 0xfec360877f01c6 0xc8e50385d9076a 0xc8e19183e90e51 0x26021f2c31112a9) (w 0xed41f589ed13f6 0x1dfe10b84e48bb3 0x2226266888909e5 0x104c3b983610ba5)) (q (w 0x1f642ba85590ab6 0x16843e3868b1482 0x16322adc5430bba 0x79c5cb458d8172) (w 0x146c01d41e7855a 0x203431483db07aa 0x255620b8a2e8077 0x1de186807706dd))) (q (q (w 0xd0620683410815 0x92c138828d0b2d 0x103610b82968817 0xcaa2cbc18f0d76) (w 0xa5c1c586bb81be 0xadc005846f08da 0x10f412583b90a5e 0x281c060840a940f)) (q (w 0xee429782b90566 0x9d2205c24b087a 0x114c0fa8a07817a 0x10f40c781db02c6) (w 0x287e20580110496 0x9b422984b70efd 0x165c14b829303b6 0x102c008824b015a)))) (q (q (q (w 0x287c236846f0716 0x7d413a4a21887a 0x165a512c16308a6 0x288451281db0d76) (w 0x287c237846d0716 0x10f400580110816 0x249c007400b8496 0xadc29783b7098a)) (q (w 0x11a41958051052e 0x198c4dc81db0496 0xade26e87df087a 0x102e0c981650eb1) (w 0x11a622a889105f5 0x11a427c88ad0815 0x2c15b846f0326 0x255c22887df087a))) (q (q (w 0xadc237819308d2 0xade3ef800b087a 0x64c17e816508d1 0x2c21e846d08d6) (w 0x19e4312440b8fbe 0x249e23481650d77 0x11bc028859711b5 0x92c21e89270326)) (q (w 0xadc20587df0016 0x22b43ac42b78816 0xbf4228846b09f2 0x11a4493816512ae) (w 0x1c12005c43d0016 0x260c23684f9115a 0x2c09e81310e02 0xc9c472400b887a))))) (q (q (q (q (w 0x10f415b800b027b 0x4c609887008017 0x267a15bc3bb10a9 0x102e0b28009061e) (w 0x9a416c8a3b08ad 0x1c0623b86d488d3 0x1f7e07f8417024d 0xa5c02880db05f9)) (q (w 0x92c0b281631596 0x22b617686d490ab 0x11a2472c7010015 0x239406d82fd0622) (w 0xa5c028832b068a 0x92c21e88ad051e 0x11d4098846708ee 0x11d409888730016))) (q (q (w 0x215438044698016 0x2c23a813108ce 0x119e12584691342 0x1b6c234c30b0795) (w 0xf9417e80df14f2 0x119c19383b51316 0x2c23a81310496 0x11a61da846888cf)) (q (w 0x154c16d84bf0b0d 0x11a4009838f1126 0x235c1f3840307d2 0x11d406f8a791032) (w 0x14bc233800b08ee 0x11a621e824b076a 0x1dfa2c3c5a70c49 0xf9c2398297071e)))) (q (q (q (w 0xf921f3c0e70326 0x30423443e58192 0xed41f383e50b0e 0x2c23a824b087a) (w 0xb5c13a43e588ce 0x63c20642d782c6 0x4c412581db1126 0xf9e233800b08ea)) (q (w 0x100c1f382d70aa5 0x3041258a791032 0x224a060c43d113e 0x100e15981db1226) (w 0x11dc06080db0da9 0xd3427240c18016 0xb5413a440d8aa6 0x1a3a234c24b02c6))) (q (q (w 0x224c0ed8b6d09c6 0x15342a782d70df6 0x11d4098824b087a 0x11dc1f2876908ce) (w 0x1bcc41f454d8016 0x11942a983490daa 0x2c23b84671126 0x1d640c9883e88cb)) (q (w 0xacc13a81650e02 0x11dc2a6846908ca 0x92c29780c10016 0x100c1384465887a) (w 0x10f429784651106 0x2c23a81310496 0x2784219440388ce 0x414531869a88cb))))))) (q (q (q (q (q (q (w 0xd9c1e683f108ca 0x4162c18a3b026a 0x4142058b6d0f9d 0x1314098826908ae) (w 0x3843804105876e 0x41413a816505fe 0xf9c0ed891309c6 0x11dc125843d1126)) (q (w 0x119c00584750262 0x41620180c107ca 0x9a6388885b0ecd 0x1fbc17f8165059d) (w 0x4c420180c10496 0x1392167c00b08ea 0x58c53f43f183a6 0x239456582ce8807))) (q (q (w 0x2c23a8131020a 0xb3e21e830b0806 0xd9c1b6809f0d35 0x124489826d08ae) (w 0x76c10680e10086 0x64c23983f107ce 0x92c16780c9068e 0x119c00584750262)) (q (w 0xc2c20183450182 0xb644d04049887a 0x119c12589f10df6 0x2c23b83e50ed2) (w 0x160c2198776859f 0x1dfc1c78385059e 0x10f40c9847308ea 0xb3e005847708ce)))) (q (q (q (w 0x92c16787ef11c9 0x12fc1688104859f 0x59441686f304ea 0x12416786bb0192) (w 0x11dc23a824b087a 0x1aea005c0c10016 0x27a024c0bd0186 0x1142060c08b073e)) (q (w 0x14b41e24105898a 0xd9e12887f8859f 0x165413f851f01b1 0x156206bc93101ae) (w 0x78616582f903c2 0x8163d382050fb1 0xf4a1c7c9b30261 0x31c1fd43d388f2))) (q (q (w 0xf9e2be85b687cb 0x23621f8c57d0891 0x11d42a543fb8192 0xeee1dd86b28807) (w 0xd4a205c57d0dcd 0x123c2584353873e 0x108e24884228893 0x6e218ec4d70639)) (q (w 0x4c45af41b9887a 0xcce0e4833288cb 0x452173c37505cd 0x7b64d482b103da) (w 0x119e09a8a9d0561 0x1aea234c4170865 0x3fc07d84738012 0x12c62c08b048923))))) (q (q (q (q (w 0x10dc43d83a512a5 0x152e16c811489c7 0x1d742a6c6010edd 0xc4406489770cba) (w 0xc94201454f82ca 0x100e21e893d001e 0xf5a2c3c481142d 0x18a44f18aa305ce)) (q (w 0x28f2173c0d50f66 0x78430145a7853e 0x924123851904f6 0x1d2c0ec873e83c3) (w 0x16de1d4898484f7 0x257a301c6b10df1 0x21ec5348603160e 0x1abc3c6857d07de))) (q (q (w 0x189615f87fc8c07 0xa0a2abc35d0aad 0x786171827f03c2 0x14ac1288ab703b5) (w 0xcf41ab833a8d67 0x1b6e20d86d686af 0x13fa373ca390ed6 0x1a642f886e711ba)) (q (w 0xb8c51e878f0fee 0x103c1f78b130f3e 0x1be628e86a68de7 0x1dac37dc0d504fe) (w 0x1a4c2f886510de6 0x1e7c3c787f70d32 0xfbc1718b13147a 0x103c0df46f3881e)))) (q (q (q (w 0x35417185ef0c62 0x1b5a0dfc7370dce 0x207a373c0cb0fb6 0x1c8406a874b07de) (w 0x1cc449447018ed6 0x199434a87f103aa 0x195440686530c22 0x1e143cc81a9099a)) (q (w 0x121c3c7879f0632 0x1c84380847f090a 0x96c31747018ed6 0x28042ba425b85c6) (w 0x1a541ec88ed0ad2 0x24bc32a86530c62 0x207c0ee84850f0a 0x104c12d874b109a))) (q (q (w 0x22f433281d50dae 0x1dac38487990632 0x1f3e51e878f099a 0x194c2f886950f7d) (w 0x1e7a3dfc2e30cae 0x1c841f78b130f9e 0x96c4e747018e02 0x1d2c26687850876)) (q (w 0x14fc5a7879f090a 0x1e3c18c83ef1626 0x32c3b5872115f6 0x31408b47cf8e02) (w 0x1ae4311806900e6 0x96c3a580e101b6 0x1e3c26681d50dae 0x32c39083ef147a)))))) (q (q (q (q (q (w 0x1dac3e7864d0e02 0xc543df87cc822f 0x1bcc1f081d70196 0x253c3cf84cd07da) (w 0x1d1436b41d7876a 0x28f43c781d70e96 0xfb429e84850f0a 0x176208bc721022e)) (q (w 0x20120ebc6db0e12 0x2b0449f878f025e 0x27b418185510c46 0x28bc1db850700da) (w 0x14c41ca83a5073e 0xfbc218842f0aca 0x17c434c85ed0c1e 0x1cdc51c86b90dae))) (q (q (w 0x75c3b5829f037e 0x45c14e874b05c6 0x295c05041178e42 0x298c08a811f057e) (w 0x28bc35c83a500f6 0x250420b841d016a 0x29ec2fb85ab0dae 0x4be08b840f05c6)) (q (w 0x31c17c82bf0ead 0x66c19f86130bfe 0x4bc2ce41bf80ca 0x183e06383cc825f) (w 0x23d409781bf0606 0x23e43cf82e3044e 0x6fe08b86010f1e 0x45c0cd860f0541)))) (q (q (q (w 0x250236dc30304f2 0x173c49882830032 0xcfc30985f10b62 0x4bc36d806501aa) (w 0x1e3c47c879f044e 0x66c150860104ae 0x661718279022e 0x1e143cf82271551)) (q (w 0x17b447a88f70b16 0x18040328aa30f1e 0x45c00c81bf0e6e 0x4e200cc3ef05c6) (w 0x168c141840f0196 0x1daa097c7b305c6 0x9e4150801911ba 0x28ba0dfc1170336))) (q (q (w 0x282c59d88c913fe 0x168e32683ef0f3e 0x4be45d812f0b89 0x1714554893909fd) (w 0xed408b806507de 0x1f0420785d88db7 0x1e3c47a87850db6 0x1b9c113812f02ea)) (q (w 0x643b583b50b46 0xfbc08b8709037e 0x22ec2f382828033 0x6fe46f89b4825f) (w 0x66c14d824b106e 0x45c1f780190e96 0x13ac1b888ec8b47 0x215c19f886505de))))) (q (q (q (q (w 0xf343b5830300ba 0x1f1c30886711302 0x17142e685cf0c8a 0x2dc05c8aa90b8e) (w 0x1e6411385a30e6e 0x45c3c283ef00ca 0x21e43a94371816a 0xf343b58303108a)) (q (w 0x1e3c39b843b1302 0x1e7c32688f90e0e 0xfbc00c874b022e 0xdc61b880b50f0a) (w 0x21ec36b83a512a9 0xfbc35c84370862 0xbd42bb876a89d7 0x128c3a285190552))) (q (q (w 0x1b5c54b886f04c6 0x17143fd867b0f8e 0x1e640a58aa90b8e 0x89c03280190e96) (w 0x38436b42a9822e 0x32424486231216 0x92c03785a30a7a 0x13a415484ff0536)) (q (w 0xfbc3c281170336 0xaa61b880190e96 0xaa6154864d09d5 0x5b440485c51175) (w 0x1e941b8c29305be 0x75c3b586d71662 0x92c00589db0f1e 0x1d2c15482270536)))) (q (q (q (w 0xa420ebc1170032 0x11221b8c22706e2 0x13cc11082c106be 0x182433282f90ea6) (w 0x4b416f88090bee 0x188c0ed808503ba 0x24741b8825304a2 0x75435c840f0822)) (q (w 0x23d43c78abb099a 0x89c21f80650e12 0x1cdc08b83ef0552 0x643a58b3103ae) (w 0x103c49a86b88443 0x22c426342c183aa 0x6e40e48a6b02ce 0x188c160878f08ee))) (q (q (w 0x14ac1298285050e 0x75c08b84e90336 0x1d2c15482211662 0x64c0dc41d78032) (w 0x239a110c4770b2e 0xb7c2178809072a 0x13340ea82c1081e 0x126c31182210f1e)) (q (w 0xaa411384e903ae 0x1d2c598811707de 0xfbc15487930032 0x45e2c483568033) (w 0x28ba00cc0190dad 0x17641858419082a 0x1dac1da87090c3e 0xbc200cc2a90032)))))))) (q (q (q (q (q (q (q (w 0xcac10941d78536 0x1e7c326865e8443 0x661f782a90032 0xa1629484771319) (w 0x2632154c1890eb5 0xdb426442c18656 0x2ec13e41f783ee 0xcb619688d48177)) (q (w 0xb0c1708a5f1095 0x13dc19a84968587 0x173c323866b088e 0x51c34586850d0e) (w 0x51e2a184a110ba 0x64c14a85310f6d 0x1904090811b0fde 0x46e15f866f0226))) (q (q (w 0x1c3c1ea803d02fd 0x173c314805f1176 0x46c4a3868b0cfe 0xfdc282807b0e46) (w 0x10bc2048a430b3e 0xe541ac86a3086e 0xfbc2b2872d0da2 0x1c9c1fc87350d82)) (q (w 0x17542e084cb0646 0xb0c0a3872f09aa 0xf625484a1044e 0x141438780d302fd) (w 0xc6c0bf41218b82 0x15c445380d710e2 0x17c45d89470242 0x173c3da86291066)))) (q (q (q (w 0x199c33286690be2 0x17542e0803d0ce2 0x51c39784d50bae 0x12a425082270586) (w 0x251a01ec3230e4e 0x205433387b505ea 0x12a4113803d158e 0x2ec2ca403d8e52)) (q (w 0x10bc2d4840f0ffe 0x19ac02f8ae70bae 0x1a1c2d885cf0c52 0x1c9c1ca868b0cfe) (w 0xb0c191890310a2 0x128439783ef028e 0x1ca439a82270952 0x5c422f403d807a))) (q (q (w 0x155c2e9405f89a2 0x6843b9871b06ea 0x23a43928ab502f6 0x13a43978543028e) (w 0x12a401e84590942 0x128444482f3044e 0xf6113803d0952 0x53421c8aa50345)) (q (w 0x2a1439540bb888a 0x66c1508733007a 0x1c8c39486010e5a 0x11ec2c08a6881af) (w 0x1cb439480d70243 0x1f8a06bc7230c02 0xc4a0a3c7b30c52 0x144027872d11a2))))) (q (q (q (q (w 0x27cc3ef80d10a0e 0xc1f7842f074a 0x13bc4f9404f810a 0xfbc027842f07ca) (w 0x1a8c3608b21009f 0x34627f87230e52 0x19040a6c30d0799 0x46c17c417187ca)) (q (w 0x87410681d50e5a 0x17fc0b880850142 0x1ec3d384370d32 0x13a456f841d074a) (w 0x159420780d109fe 0x34635186c107de 0x344351804f0d81 0x23444bd865c81a3))) (q (q (w 0x69449b816d0286 0x46e03288330b92 0x5c6242881f13f1 0x1cac27f86fd03b1) (w 0x1cb406883ef02e2 0x34431d89f882e3 0x20aa0b8c3ef02e2 0xe542298b6b111a)) (q (w 0x13cc27a849f0d46 0x1c2c01e872b044e 0x1a8c207804e82ff 0x13e39686c103aa) (w 0xa3419583451091 0x132c455846d0326 0x89c08d866902fe 0xf43958477087a)))) (q (q (q (w 0x35c16f83cf0e16 0x1cac02786c111ea 0xfbc0b8870b007a 0x8d43a7403d81a2) (w 0x160459d859e809f 0x10c41f7803d0e66 0xf4399858107de 0xf41918726807b)) (q (w 0xed44fd83c6807b 0xf601e872881a3 0x125206bc0790d01 0x25b208dc54907ea) (w 0xc5405d417180c6 0x1cd2031c17100c6 0xd74434403d807a 0x10f423a89b88177))) (q (q (w 0x5fe1f488ee82e3 0xb0e4828a6104ed 0x22409581091331 0x126c07086208213) (w 0x105c20e8952861b 0xe7c10580a28637 0xed41f483928417 0xcd650286ba8647)) (q (w 0x1aea1afc2490a01 0x10121b6c0c5017e 0xb144f34371882e 0xe4e2f8893286eb) (w 0xf9607380df0d75 0x101602280430529 0xcaa224cadb0d91 0x29410984290bb2)))))) (q (q (q (q (q (w 0x62c0d986a50182 0x1b8c2c281b90d86 0x2adc09a81c9141a 0x2bf40ac845303d6) (w 0x6ce47a8477087a 0x1974229830b098d 0x1cea0f5c477087a 0x1a2c2ec885d0ab6)) (q (w 0x98c4f285a1104a 0xedc1e380b504aa 0x50c3a387430dc6 0x11b446d81d30996) (w 0x6ac468843d08ee 0x23d414f803d0592 0x98a12ac74b0a86 0x127c05a89a50bc2))) (q (q (w 0x954550810513de 0xf43a582c90a86 0x23441c58143053e 0x11dc47a81ab08da) (w 0x159433c4255887a 0x95402a873b0c72 0x23d414f8477087a 0x14ba12ac3d30e8e)) (q (w 0xed44c08679015e 0x158402a873b0c72 0xf4c12a845303d6 0xa7c5068477087a) (w 0x2be3a381b311ea 0x283405785810e79 0x2bc15088f4815f 0x10744d882b48367)))) (q (q (q (w 0x2a84192866d011e 0x15941e38637076e 0x1b0c06389ef0f26 0x2bc23b843d0e7a) (w 0xfbc39e408f8366 0x6ce028812c815f 0xaa2047c0af011d 0x2cf427e8b430d66)) (q (w 0x10f423b8663053a 0x9561ff8552815f 0xaa623b843d130d 0xad612f80b70b49) (w 0x10f444f82a90d75 0xf4e5978ae88553 0xf4a1ffc4c714d5 0x6245438a710cc2))) (q (q (w 0x10a623b843d053a 0x255c12983bd13c9 0x4f623b843d027a 0x882057c0af150d) (w 0x7c40b383450006 0x10f44df865d1072 0xf240b3422188ee 0x2c4df865d03e2)) (q (w 0x236c0e483fe84a7 0x23441908009056e 0x10f447a8289051a 0xa261f2800b08ee) (w 0x203a1e4c3ed0d91 0xc3c1e488f50512 0x11dc21e83e501ca 0x27542c2428984a6))))) (q (q (q (q (w 0x23d414384c5056e 0x11b41448253141a 0x10f423b846b0642 0x89c0328860856f) (w 0xadc1f687130eea 0x11b4235816d062a 0x94c1818477087a 0x72446d87ba856f)) (q (w 0x10f42298a6b027a 0x1b22187c00b08ee 0x236a190ca9312b2 0x15f41ff82130392) (w 0x263c18783690642 0xa2415b83eb141a 0x2c23b843d04a6 0x270c1544253811e))) (q (q (w 0x7240e688db081a 0x10f42be83ff0513 0xade506800b08ee 0xc3e3ae80550b09) (w 0x29aa15bc369056d 0xc3c2be82b70512 0x2c23b8a0d087a 0xade28c89a48513)) (q (w 0x1d72190c00b0441 0xaa21e4c0550afa 0xd341ff81cd0aa6 0x11ac0c9832b068a) (w 0xf24190828908da 0x2c23b843d141a 0x27940e685528513 0xd141a683bf07fe)))) (q (q (q (w 0x11dc21e888b0442 0xfbc2c289cb050e 0x2c144843f08b2 0x11dc236819308d6) (w 0x643bc42a9887a 0xffc1b482208643 0x10f446d81c914d6 0xefc297422188ee)) (q (w 0x20e41ff81cd081a 0x84c0c78287068a 0x16144e5822108de 0x10fc22c82a907de) (w 0x2c1448477087a 0x1d720c7c08f04a6 0xa1e02a822187de 0x2c1298289031e))) (q (q (w 0x15ec36e418f811e 0x10f40f6845284a7 0x64c05982fa83db 0x76c5a582510572) (w 0x12dc0f640b38cc6 0xefc1888adb0166 0x10f436486ef0786 0xfbc005847704a6)) (q (w 0x26a401782b08167 0x26fc32e895b096e 0x94c21e800b0166 0x2ce2f089a4805f) (w 0x4f444c82551325 0x12dc22884530066 0x4f621e8477039a 0x12d4128882f1525))))))) (q (q (q (q (q (q (w 0x228c09e8a6b03b6 0x10f423b86630016 0xbc47c86ef04a6 0x211c1fe890e827b) (w 0x261c31f41cd8aa2 0x2a4c1c4838d0206 0x1fbc14686ab039a 0x13e4128846d08d6)) (q (w 0x29ac0ed8acb096a 0x2c377843d0cc6 0xf1c2ad87a88207 0x3c23683b70996) (w 0x18fc0c989c3064a 0x50c019830b0aca 0x77425b845108a6 0x1dc450688f50206))) (q (q (w 0x10f409e875d0d92 0x11dc12983210592 0xbc47c800b007a 0x10a2017c08f031e) (w 0x23c0178a8d015e 0x1a7c1ee83d2805f 0xa7414782950a56 0x23e23f881f0312)) (q (w 0x2be23f83eb103d 0xc3c13781e516c1 0x4c40f383ef0b0a 0x1a7c291852b015e) (w 0x85c3bf834511b6 0x1bfc14e881f011e 0x932057c47f005e 0x23340ed816b055a)))) (q (q (q (w 0x10c21580db015a 0x2bc01381bb0382 0x14ac52a81890262 0x23c10b88db0d3e) (w 0x2be14e847f005e 0x5ac49280990161 0x6dc46680ad1446 0x4c40f3800501d2)) (q (w 0x8c0864099811e 0x46426189d9004a 0x4c40f3809901b6 0x207c047805107ba) (w 0x1612011c47f053a 0x5ac14e8ac307de 0x6ec17e80db119a 0xa740988023004e))) (q (q (w 0x207c04786ff0312 0x2a2c3db805108fe 0xa740c480af1002 0x201a011c47f005e) (w 0x19e2013c47f0b0a 0x1cf204cca4f0b72 0x2be1f780ad8046 0xcfa058cb2502a1)) (q (w 0x1f4c181840f0b3a 0x2e407780eb079a 0xed439d80b1016a 0xf439f8743157e) (w 0x18a441986470cd6 0x1a1434385b10b42 0xb244d2868b0cfe 0xf43a585430942))))) (q (q (q (q (w 0x28f429b829f0afa 0x1d1c017873f08fe 0x3a60568023015e 0x1102081c88f04bd) (w 0x191c081851d13a6 0x269434586850b42 0x1d2c2a184a10592 0xa7c01e85370afa)) (q (w 0x2bc05680e9147a 0x11fc011873f0e8e 0x25bc4a34023805e 0x24c1e682bf0606) (w 0x2b639f84a1018e 0x2be150873d07de 0x22ec43288f309e5 0x1a1c2e788330cd6))) (q (q (w 0xafc452868b0d0a 0x31c1e683030126 0x24e39f84a10e1a 0xbc113873d07de) (w 0x145421c82a10e1a 0xbc3a38023015e 0x27f41358702815f 0x1cf42be840b0646)) (q (w 0x8c10d82a10e76 0x2be057874b005e 0x2812074c3a5086d 0x10e404940e381c6) (w 0x89c1f78543015a 0x1c343a389eb007a 0x1cf4496874b0046 0x24e017873f015e)))) (q (q (q (w 0x147c28b80b304bd 0xadc12f40ad8592 0x2ce3a286be815f 0x12841648abf0161) (w 0x2cc38889eb0e32 0x1a1c2d885a10cd6 0xb244a389eb0d16 0xe7c1d2897c8167)) (q (w 0xf5c57987728207 0x40c217840f0f4e 0xc0c38c8447029e 0x191c33f87c70c52) (w 0xb244a386a10d0a 0x1c441d783b713d6 0x2dc4c083c7079a 0xfbc05980b50172))) (q (q (w 0x14c448040b393d6 0x1fbc14a81fb0a56 0x103c40982df0d5a 0x64c186842f086e) (w 0x1b2c1f785650cf2 0xc4c05a836506d6 0x89c30f89ed078e 0x11b2081c2c907de)) (q (w 0xbac298890108ca 0x3843f788111672 0x436294852d0326 0x534532831b085d) (w 0x138c0868621018a 0xedc35683ef0aca 0x2cc38a81030d96 0x2ce0498023005e)))))) (q (q (q (q (q (w 0xfbc53b80c7037d 0x2cc01e824b0536 0x2ce0118093005e 0x2a3c33a82271741) (w 0xf40a087110ebe 0x102c10d8707016a 0x2cc00c857d07de 0x2ce0118093005e)) (q (w 0x40e02a81410ecd 0x208c08d89510811 0x19243458377092e 0x168431487c70b16) (w 0x2e0a086c5dd0bc6 0x19dc2e3805910da 0x2e405b83cd0606 0x4340cb8263016a))) (q (q (w 0xebc164814b0f22 0x16603283b50ece 0x4360a587fb0545 0x1661f7845900b1) (w 0x284052808500d5 0x1b4c189836506d6 0xe441f783c513da 0x52c2e38937043a)) (q (w 0x6402c871d0f02 0x1e0401e871d0206 0x641f782c9021a 0x1c743c0803d0206) (w 0x1aec070890a80b3 0x23ec439887f0fe6 0x92c09886d30207 0x40a02cc0590536)))) (q (q (q (w 0x40e125829b0262 0x8c01780b300b1 0xf9419a40598126 0xfac1da856513da) (w 0x46602c87748167 0x1b2208dc687128d 0x27ac38941038206 0x8c0498103007a)) (q (w 0x164017876d0232 0x154059875c8047 0x24c08180230ef2 0x94035402380b2) (w 0xf1c03e83a7014a 0x259c5a58a051526 0x8740b680e512b2 0x24dc0d186ab0d92))) (q (q (w 0x1bbc032810d0b8e 0xb241da819b0296 0x29bc27488590c9a 0x1cf4017876d07d6) (w 0x7202ac02308f6 0x163443e4059819e 0x11bc2df82430872 0x17418a88291142)) (q (w 0x5b4436845910ca 0x1760a580650346 0x166078827d00b1 0x25941958a6708dd) (w 0x7401b863f00e6 0xc1c02c80b5016e 0x5b424d805d0606 0x68c24b86c9043a))))) (q (q (q (q (w 0x16b42e3860b126e 0x52c3b8873d08b2 0x226a00ec0650eba 0xac454982350116) (w 0x28a02cc07300ee 0x24040fd8b4b03d2 0x18fc56d8193010a 0xedc24f86c900b2)) (q (w 0x299c1e589a50772 0x98c1818519016a 0x1fec3da8677091a 0x52c12b86ef003a) (w 0xc84164847b0d56 0x8c39e876d0436 0x66c01780550eba 0x2a4c05a89b680b3))) (q (q (w 0xe841d382630606 0x7402c87fb0cee 0x1aac10d83210592 0x8c23d80550eba) (w 0xbc3b6814b0336 0xa7423d88b8803b 0x1b241198ada805f 0x11ec0178b29011e)) (q (w 0x1c4c14e81890dde 0x76011873d003a 0x1b22017c4490e79 0xbc43f887311f6) (w 0xf414d824b0dde 0x2c72017c73d003a 0xa6c178890b0186 0x7401e802f0496)))) (q (q (q (w 0x21cc08a401d8e7a 0x740908022805f 0x8e3f487a6803b 0x2c0202ac57d0a6d) (w 0x7d42644059830a 0x1f61278a0680bb 0x23e1da83eb0789 0xb0a049c14d0011)) (q (w 0x31433c40b382ba 0x1962067c9810aca 0x20d450e410385c6 0xf8c20780cb0af2) (w 0xa8208cc2e307be 0x102c4968a0d0dea 0x23e400e82790afa 0xd7c141413d87de))) (q (q (w 0x9040ce415184fe 0x87c26d84ae82d7 0x174c30b865b038a 0x15d41fa836106f6) (w 0xbe20c7c5590fce 0x25140c7417382e6 0x5ac34586991046 0xb8c16482410a86)) (q (w 0x67627c8584831f 0x63a0dbc8af0cb9 0x5bc453418f8aaa 0x9fc56e85668377) (w 0x17e43d987c70f6a 0xb8c2a182f90bee 0x71600486d8837f 0x14a41db823d08d5))))))))) (q (q (q (q (q (q (q (q (w 0x1d720e6c3c7079a 0x79618187131436 0x3241d783b5079a 0x7418a863f1276) (w 0xc820f3c06f0b4e 0x1c4c3b6877512fe 0xafc23d85310f8a 0xa1413a8803131a)) (q (w 0x32446f852d0a52 0x169c00e82791276 0x11ec4c641e983ce 0x79c0f483010d76) (w 0x1bc2d3801d04f2 0xc189860e83cf 0x245a0f4c47703ce 0xc8409785050376))) (q (q (w 0xb8c10d80d5044e 0x1c4c3ae876d0eea 0x11dc23d801d0ee2 0x169c1da81e906aa) (w 0x14b44da41bb9272 0x7ea0f4c0c7078e 0x14a4189836b1202 0x31c1e383cd039a)) (q (w 0x79c36486ab0006 0x15840ce41cd8376 0x99c13689e508a6 0x10f429e8537078e) (w 0x13742628402833b 0x14b41e0844e83db 0xf34136865c83eb 0xb440fa856c842f)))) (q (q (q (w 0xf0451281db0b0a 0x14b41db81ed042e 0x23440c8819d0a4a 0x14dc0e6843d1156) (w 0x79c00681bb0a7a 0x79c19381e48323 0x169c1d78191062a 0x64649c860f003a)) (q (w 0x7241e3826d03d5 0x14c26281b9076e 0x1bc21e8927064a 0x23d410b88f90262) (w 0x10ba0cec47700aa 0x84c4558a13070a 0x10f423b8927033a 0x64447c813100de))) (q (q (w 0x17fc0b986b4833b 0xafc42982e30d32 0x72404f816904ea 0x11b45ae84cb041a) (w 0x2404109804d00a6 0x10dc001801d0a62 0xc4c1a2836506d6 0xf1c1e6852d0a52)) (q (w 0x150c0ce88f9018e 0x6442d3813d0642 0x11aa029c03d0006 0xe041c1838503fa) (w 0x10bc20e87bc813f 0x53401681c5013e 0x32429483b7079a 0x1bc02986bb1276))))) (q (q (q (q (w 0xb601e819111f2 0x24ec06488df1005 0x1be11381be80a7 0x674016805303d1) (w 0x11ca016c03d0b4e 0x225c04fc013001e 0xeb2064c0e911de 0xc248810f00e6)) (q (w 0xa0c5ab89e28007 0x1a6434985f10c5a 0x7406a82e310a6 0x4f41c98698827b) (w 0x7406a82e310a6 0x11dc21e81b6827b 0x4f62a1813c829b 0x11120b9c43916a1))) (q (q (w 0x9fc0f081918a3a 0x17fc2f886450f6a 0x214c3b686990d22 0x150c06a8771027a) (w 0x108a09ec01d05c6 0xa0c24b824702de 0x6762f885cf04fe 0x54613f819102a1)) (q (w 0x147c12480d90001 0x3660b985208003 0xecc255839b0a05 0x250400080d90a36) (w 0x17bc2c585af00c6 0x1a2c40581510bda 0x67430986330c96 0x19426580d508b2)))) (q (q (q (w 0x1ac1c088c28003 0x22ac55582e90582 0x43b6843d0a9e 0x1044355813d0996) (w 0x141417186c90826 0xf413c87130a86 0x741f5875d0ee2 0xb41f7877508f6)) (q (w 0x2c8c1578a448003 0x5c4059855f02ba 0x21cc01e4063887a 0xb41f786ef0167) (w 0x364063824c81b3 0xf423d829f00b2 0xe0402e850c80b3 0x8b426f8333068a))) (q (q (w 0x31c13880d90bea 0xa7c03180590a56 0x1bbc01e85550002 0xfbc3ba847b07d6) (w 0x1b7410d4001805a 0xc8452c857b053e 0x1d7401e87750002 0x601683ef07d6)) (q (w 0xb401e85330dd1 0xf202cc03d13e2 0x13a401683ef004e 0x272a013c0590002) (w 0x7422c8585122e 0x89c02c832109d2 0xb41f780270e26 0xbd45ac405d8002)))))) (q (q (q (q (q (w 0x50c11f893700c7 0x17415f827704e2 0x9c3898227018e 0xfac3ae80d5007a) (w 0x400e802d07de 0x23440a8876c804f 0x19143d9831502da 0x171c2e28147025e)) (q (w 0x3543b8893705ea 0x4f202ec227003a 0x22ec0b6846d0996 0x9d411f852b00c6) (w 0xafc165805d0286 0x1c4c06382270a6a 0x3540008027053e 0xc8400e83eb0eba))) (q (q (w 0xf401683ef00b2 0x2a4c0a6894880bb 0x1edc23788a90716 0x31c295852d04ca) (w 0x7ac48b876c80c7 0x5b4031827505aa 0x7449b88bb0286 0x1c4c113832109d2)) (q (w 0x28c2031c0c7053e 0x174031858b0bf6 0x14d438986c9044e 0x402c8027053e) (w 0xb401e801d07de 0x9e063803c8003 0xa1a016c00f0389 0x1661f5800104ae)))) (q (q (q (w 0x1762c783050c31 0x9e429b81530a75 0x1640008257003a 0x33c07186c880c7) (w 0x15f41e48775076a 0x2e24000825700c6 0x2a0450e405980b2 0x4c42ec40638a86)) (q (w 0xfac4f640d991f2 0x3ac5a640e3876a 0xb24081412f8d16 0x260420d80b50da6) (w 0x41f680d911f2 0x36602c8321003a 0x2d43f2868d13cd 0x38c06883c7081e))) (q (q (w 0xb2400e83eb076a 0xc8437785430002 0x1962068c0d900b2 0x741718947025e) (w 0x23e43b380010592 0x34402c876b07de 0x15d405b81de81b3 0x150c17184cb0cb2)) (q (w 0xa8401b8aab0336 0x11dc3c988f50c6a 0x1d9c06c875f087a 0xb241f7856511f2) (w 0x74120825704f2 0x402c80d10ed6 0x279a068c0d10eba 0xb9a06cc5590bc2))))) (q (q (q (q (w 0x3e405540e38a8a 0x524053870f0766 0x175c06685b50ac6 0xa040b786290baa) (w 0x29e12080d50f66 0x28e403184ed1061 0x150c06a82c91312 0x2ae068801d0002)) (q (w 0x279c06c80e30bb9 0x2ac19040ad815a 0x16419040ab80b2 0xb34571855880b3) (w 0x1e440908770819b 0x22cc05340e38156 0xd8441140a78482 0x8043da8617134a))) (q (q (w 0x18c2f484110826 0xb244c48a390a0a 0x422c854301aa 0x16407180ab003a) (w 0xa7c01e400181a2 0x1663e48946803b 0x106c3af40ab8e9a 0x3741f040d18d96)) (q (w 0x53c3d640dd877a 0x452071c225094a 0x3d405280890476 0xc603980310052) (w 0x1e22027c04f12e5 0x154a07ac6990cae 0xd2455640f98566 0x1284253801a8207)))) (q (q (q (w 0x4be262808e8243 0x3c209ec7510079 0x1aa0a4c0610172 0x16ea0a6c0a312e6) (w 0x237401e4151818a 0x5be164802682a7 0x160c26680010e2d 0x75c38641718e3a)) (q (w 0xf20b9c0cb01aa 0x93c01e4191910e 0x14f422689b4833b 0x14b41e680531006) (w 0x21424841b7878e 0x2d4c094812d12d2 0xbe063802e8373 0xf2063c2d50079))) (q (q (w 0x9cc01e415582aa 0x5860b0803c8377 0xf20dfc7a50079 0xa6c01e41c584e2) (w 0x75e13a803c839b 0xf2061c0c30079 0x9ac01e40bd817a 0x56e0ad803c83bf)) (q (w 0xf20f0c2990079 0x57401e41e58496 0x58e0b1803c82bb 0xa9a0b2c1650079) (w 0x95c15041e784ae 0x59e12b816683d3 0xf20f5c25705b9 0x221401e41ed85b2))))))) (q (q (q (q (q (q (w 0x7f6427803c83eb 0xf2106c2f10079 0x244401e4217922a 0x8ce484803c843f) (w 0xf211dc9390079 0x1a0c01e423d916e 0x90e4a5803c847f 0xf2124c9490079)) (q (w 0x4dc01e424b9336 0x9364ed803c826f 0xf2127c6e90079 0x16f401e42538d3a) (w 0x9964f8803c84ab 0xf2133c8e10079 0x1c1c01e426b87f6 0x9be285803c84db))) (q (q (w 0xf2138c2570561 0xb5c01e400b8016 0x126024803c84e7 0xf212bc25708cd) (w 0x257401e42758a96 0x9f6401803c84ef 0xf213fc2c30079 0x14c01e407d80fa)) (q (w 0x5ce0b9803c80a7 0xf20dbc1b70079 0x514131402f805e 0x38406d8634807b) (w 0x133454181a28503 0x1d741f7895e8347 0x2a43b584e9087e 0x7a42428a68850b)))) (q (q (q (w 0x2a43b58279125a 0x1d74142875f0ed2 0x1dac3ae87690afa 0xed415d42878152) (w 0x8cc22a428987d2 0xb340a78962851b 0x1fec3da80ae8533 0xa6e07d86ba815f)) (q (w 0x25aa14fc3a90299 0x14941244145828a 0xa860f680270de2 0x1e5a02cc0591565) (w 0x1b7a151c519144e 0xb2153c17505c6 0xa5a016c3b9076e 0x14442142a98086))) (q (q (w 0xabe59d8abc855b 0xfa41da8a0f02a1 0xed41e386bf0836 0x2e3c157415187d2) (w 0xd9401683c6855f 0x58c0eb42b1879a 0xade03d89988567 0x217a0a8c1510e25)) (q (w 0x150c2d0855b0d16 0x17c432886fa8573 0x13ec42986990d26 0x150c0a887110e1a) (w 0x1c7c0008717099a 0x73401381b68583 0xb0e38f83ef0e3e 0x1a1c335859d09e1))))) (q (q (q (q (w 0x104c1728ab90ab2 0x23142b485750fa2 0x150c1f781510e22 0x1c7c0008717099a) (w 0x2d4158842e8597 0x1474350825f0d9e 0xb2c34986510d4e 0x133416082c30572)) (q (w 0x1c4400087170e32 0xac638f83ef02a2 0x1604160c3ef0861 0xac438e82c38e3e) (w 0x1c3427d862e8563 0xebc0e6817102e6 0x8ec16181b70862 0x1c5c158816f0592))) (q (q (w 0xfbc0a887110002 0x10c20b7c5550e3e 0xfbc0b780190afa 0x5be38986bf0e3e) (w 0x544388870d1642 0xaba0b8cba30e42 0x2ac35f871d083a 0x1c540b8826d0592)) (q (w 0x5bc20780010e2e 0x2e8c38983ef0e42 0xfbc32f41718e3e 0x5c438f871302e7) (w 0x1d3426681b082e3 0x438b81710e3a 0x5bc20781510e22 0x5c638f8ba30e42)))) (q (q (q (w 0x1c4c0b885811075 0x544388816f081e 0x54638f80010e2e 0x89412e81e309e5) (w 0xfc0be416f858e 0x76c0b181f4807f 0x58e0e6821703da 0x5c603980c30229)) (q (w 0x27fa0d8c39709e1 0x7b42b741b78002 0x10745c2425d8afe 0xac61c28acc855f) (w 0xb0e127857f0541 0x15f41f789bd0a6d 0x28e42f880f4858f 0x27d2165c79d05c6))) (q (q (w 0x18c41ed86b7081e 0xb2c2bf8a390bde 0xf443c680d50632 0xa143b342c7858e) (w 0xfbc3b08537090e 0x1d7c3b480010afa 0x1bb2142c2c3058e 0xb0e2e5856b0e06)) (q (w 0x15f449681e9049d 0xa1413c821b0ed2 0x133412d81d4850b 0x19c3ac425b81aa) (w 0x1ee2163c15100d2 0xb2e266880d0f8e 0x1efa12ac25502a1 0x17143cb826901da)))))) (q (q (q (q (q (w 0x1d9c26682cb054e 0x66c17180010ec2 0xfbc58286a881db 0xb2e3ae857b04d3) (w 0xa02168c57b049d 0x10cc48787dd14ca 0xbb404481c90dd6 0x6bc154806a85ab)) (q (w 0xdbc04e80a10062 0x12f403d83a51536 0xbb416a8417013e 0x43758b110112) (w 0x1aa436382af0596 0x3a2018c75d0afa 0xc4081809f07de 0x15f435486c7055e))) (q (q (w 0x3b2018c2cb0eba 0x544018873b02ea 0xc616580010ec2 0x992074c15d1181) (w 0x15d2081c031003a 0xa7449641af8fda 0xa1c39d80310eba 0x1d9c00087610206)) (q (w 0x70c0a840318596 0x5760ae81508207 0x279a0e1cb3502a1 0x2aa2143c7fb111e) (w 0x2a4a154c14b084e 0x2cb2165c421083e 0xb560968129010a 0x26ac14781810165)))) (q (q (q (w 0x1b2216bc1e103ca 0x1140fd42d981ca 0x79410b824a85bb 0x8fc04d42178dde) (w 0x92c1298089040e 0x5840398acb051e 0x85c56d80c3043e 0x1b2435586ef03ca)) (q (w 0xe7c1d28002842f 0x30c03989730b6e 0xa7c35d423f8112 0x3840c08207047e) (w 0xbb4147808901b6 0x794125423f83ca 0x2724035812284a7 0x40fa810b10ea))) (q (q (w 0x1c1457583a90b02 0x94c003813b0262 0x42e0f280e1047e 0x48e0f280270389) (w 0x1b4c02c80e90d95 0x3a600086cd15ee 0xea405180430299 0x3a40a8891b0da6)) (q (w 0xb7c10782150412 0x275a021c0010d9a 0x53403286d3072a 0x1b1406f86c7053e) (w 0x54400086cd0196 0x140db8a6481bf 0x81c10880df12e6 0x10c09b828f05ae))))) (q (q (q (q (w 0xafc05981ed0032 0x1b5435e81e50246 0x22fa002c2170216 0x1fac35a80438b02) (w 0x2b2c15f828f02da 0x58409e86ad0032 0x1c061821f03fa 0x36c00080150d5e)) (q (w 0x1434d86b701c2 0x832002c21703ca 0x7ea002c005004e 0x243c2028b0900f6) (w 0x1c1404280d71596 0x12ec12e40158752 0x9c13982a081bf 0x15b206fc1e501be))) (q (q (w 0x63404f8b81097a 0x9c45488fd0122 0xa8456580e103da 0x444015829a8123) (w 0x7b402482750486 0x15fc12740498122 0x7340f080df0092 0x140e68705000a)) (q (w 0x243c06381708093 0xb743ac409185aa 0x1ec4cc80b302e2 0x79414b80911612) (w 0x47408940918752 0x2b2c059807901ae 0x24206bc3a905da 0x24606b817115da)))) (q (q (q (w 0x2242db807b1611 0x37e1d480b30212 0x24407d80bd0221 0x24635b80d701be) (w 0x49a06bc0270229 0xba06fc12b0516 0x3a61768acb0106 0x1c1400281cd0121)) (q (w 0xa5a048c005039a 0x278408f80a1040e 0x1ec53180e9005e 0x7942198469013e) (w 0x160c15780270262 0x24400281cd0092 0x105c04280de81d3 0xc04f86bb01fe))) (q (q (w 0x126c15780e9074a 0x7340488583004e 0x73435b8049000a 0x140e68777000a) (w 0x1600281cd0daa 0x180437b80010eb1 0x12631a82fb02a2 0x24635d85870eb1)) (q (w 0x25e417d81cf0d79 0x2a2437140918122 0x37e10d82850e0a 0x139c02484870a11) (w 0x74435d80010b02 0x18dc3ac809105f6 0x1261b48365068a 0x1d4c09f810d0c15)))))))) (q (q (q (q (q (q (w 0x248c31e826d02a2 0x1c14000858107de 0x188c31083030092 0x24431a830b01be) (w 0x12618986bb05f6 0x1aec048c58102e5 0x18fc17d87050092 0x1244fe863e8093)) (q (w 0xe3c10d863481bf 0x3a631180df0092 0x2a2431b82850c7d 0x1aec07480df0e0a) (w 0x3a63118049071e 0xf14084c3ef0c7d 0xd2c17f80490d1e 0x3a6074834706a2))) (q (q (w 0xa02085c3ef0a0d 0x106c165411381ca 0x24e0628092823b 0x93a08fc3451081) (w 0xfac067412384de 0x13e003804e819f 0x5e2093c48f069d 0x4245412b89b2)) (q (w 0x236046820a8263 0x7fa057c2c9015d 0x121c0a841378a86 0x4f611881508277) (w 0x54209fc15702a1 0x12140a8414d82aa 0x55e241815082ab 0x5420b0c47902a1)))) (q (q (q (w 0xa740a8417188fa 0x5e611b815082e7 0x5420c6c22d02a1 0x6d40a841b78456) (w 0x1a60348150836b 0x542033c06702a1 0x7840a8415b82b6 0x6060c0815083a3)) (q (w 0x5420c1c18302a1 0x62c0a84185830a 0x6260c481508317 0x5420acc15902a1) (w 0x6ac0a8415f82be 0x61e0c381508357 0x54200ec01d02a1 0x6f40a841c18382))) (q (q (w 0x6560cd819482a3 0x5a20ccc19b0331 0x66c0b341698336 0x6f60cd82a482cf) (w 0x1aa0f0c19b0911 0x66c0f3406b8336 0x66e0cd81e883cf 0x59a0f4c15d08a9)) (q (w 0x7c6228845503e2 0x11520fec18908dd 0x42429f41ff82ae 0x1d6435d813b0356) (w 0x4242c0863e8213 0x19ca084c6bb0eb2 0x1fc456b85e50a8e 0x10ec305862b0e72))))) (q (q (q (q (w 0xaa411183190a22 0x4ec3108065021a 0x18f41d785370902 0x187400085810c3e) (w 0xb2406f86350d76 0x1241e680b501d2 0xfbc3ac40df8eb2 0x14fa06fc63f01be)) (q (w 0x1604300813b003a 0x37c35d863f07de 0x4220d5c0010c7a 0xa3c0e981f50332) (w 0x14bc4d3855301f2 0x7343e582ff06a2 0xc040d5863703ca 0x1d6400080e90aaa))) (q (q (w 0x9c4bb40e981be 0x1d6407486350092 0x37c002404981be 0x3bc483894c81bf) (w 0x5e448f40e9816a 0xa084c07301f3 0x2141d286bb018a 0x26e04d80c1014a)) (q (w 0x1d409e80690149 0x3060c380de80eb 0x279a06fc4d70f99 0x1ec35b41ab8592) (w 0x82606588bc840f 0x82e1d2830b16f9 0x69c0bb8021022d 0x18b42e487f51176)))) (q (q (q (w 0x863a980650632 0x45e3ce88eb0f19 0x45a010c8330041 0x1e7411380210cd2) (w 0x10fc105849f096a 0xc2c4fe87690f1a 0x45e1f786b707de 0x12d4105c20706dd)) (q (w 0x8361f7830b0746 0x82c107cb030d6d 0x82e1a483ef0616 0x243a0d8c4cf0361) (w 0x8463a4840f0196 0x186430383970035 0x18402d89c505de 0x80c15f80d68037))) (q (q (w 0xe5c02dc4090aba 0x1863ca801b067a 0x16e3ca81b100b5 0x18a441987f500c1) (w 0xc6402d86650cd2 0x1d2440b803a80b7 0x7c07880cb01aa 0x18642e1860506ae)) (q (w 0x6c0d8833b0ba6 0x18a4419866b0fea 0x19fc34286870b62 0x1c143ca805b0d16) (w 0x8444ba401b8632 0xc6438289e30f46 0xbc0db8996803f 0x7c31587b5134a)))))) (q (q (q (q (w 0x1adc00d85450762 0x4d426087a10daa 0x83c105849f097a 0x1c1421f834906aa) (w 0x1e7408b87690f1a 0xc2c4fe83ef041a 0x29402080a08037 0xc5418487ae803f)) (q (w 0x62c177846f0c0e 0xebc1dc82ff006e 0x3bc05c80b70796 0xdcc204402f816a) (w 0x1a2c11285450406 0xb2405680d90cd6 0xbc13085e30b42 0x1da438287950482))) (q (q (w 0x27435b402f8f3a 0x7f41958047009a 0x57c3d0802f0e92 0x127c25e81350286) (w 0x41422e81e908aa 0x10fc1aa834502c2 0x10f41a4811f0616 0x26ec0628aec805f)) (q (w 0x1ec1b784c104ae 0x79c36a86b7074a 0xf440178349023e 0xfbc18589fd0ed2) (w 0xd2410740378036 0x7bc01581668077 0x29a020c45706de 0x16b42d587fb06ea)))) (q (q (w 0x10412b80b51282 0x1e8401b87490076 0x10f43b4879507a2 0x6c0178349023e) (w 0xde1f7830b13fa 0xee1e581bd04f9 0x24043de81fb0d6d 0xee40b2844b0092)) (w 0x4d401383cb0076 0xbc1a4811f097a 0x6c01b800b087a 0x2e18589fd07de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,72543260843754245170823301),(2,1499188),(4,119860593524869),(5,8744788138962617761997),(7,119860593524871),(9,119860593524883),(10,5030634336813416397819588939751559),(12,138555177050236),(14,136901613223976),(15,936845489248239751),(16,15532622435806481874985),(17,176480005636158),(19,1220660),(22,14161658060),(24,139104932773974),(26,7231862348606625349765),(30,11363464594522804396052),(31,262464748901864310168371920935),(33,136905372737720),(36,9798992004),(37,113260906021007),(39,8892267494514810273925),(41,118759604920372),(42,1139547610493493464),(44,4612194981816908103740),(46,262473817026211139638289022980),(47,13208377720165357707305),(49,563010430252261398),(51,79723788034088),(52,79723788017704),(53,75325540171817),(54,137453853434015),(55,309519165296514429026660851734),(58,936843839980740648),(59,1062963875027230853),(62,103365100068916),(63,139103120875679),(64,1062963875027648645),(70,68009715093584563504480391),(71,16711868612),(72,136905372770529),(73,119861264629893),(76,846764150851944561),(77,594279227428305921403251687560),(79,131956026753228),(84,563012082740944949),(85,4612194981816908365884),(87,1878069771338424340),(88,6247675436386975157466415852011540),(89,103915527094324),(93,1711436586065436741),(94,10000425012),(96,824250550828695592),(97,10000310324),(99,12684992564),(100,9445813953359414747281),(102,114859316620756203868667949),(103,136903627161713),(104,1026944425064693846),(110,999917878961758355),(111,1612345298226110534),(113,4169459613248996679725),(116,180336751935509),(118,75264487671983649658839078),(122,1945617168343810110),(124,8892344033168151609384),(129,8560118009300698333224),(131,188022595969046),(132,8892344033167883149352),(133,136904298946756),(134,15385557390522642243625),(137,824246153117728854),(140,65289927305006451322708021),(141,1909594969065955388),(142,122609976574111),(144,99143871261571439259156550),(145,1139547611030388788),(146,4888615376302194322882468875739272),(147,33853944789819433645621292),(149,549495786166476847),(151,1121522215928127694),(152,72544330867513709645316279),(153,9335137996365679403184),(155,1720550987905073199),(156,136904097587350),(157,136905372803112),(158,97318390079528),(159,95118829854760),(160,9335174029560946368727),(162,10920963413135516311560),(163,15237402456538739040278),(164,153935184838661),(166,95118829191208),(168,8560081975006121230376),(169,15101255732),(170,136904835899432),(171,132506789388328),(172,125905692565544),(173,90718635196456),(174,125905154768936),(175,125905155432488),(176,128108608659496),(177,626472923960119985670934675508),(178,125905155432500),(179,774709854475821097),(180,1026915284114505769),(181,15975159623998408925225),(183,111232539107862523746336813),(184,132506789404712),(185,136901614297128),(188,132503030603816),(189,4612194981816908365865),(190,262460819745340580137078677510),(191,140752589643991),(192,100617059360808),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(198,132503030849576),(199,4612190477664437837865),(200,1121500773102043188),(202,819750800901324841),(203,1387177408666705956),(204,1035923583015108649),(205,101717039816745),(206,12013690932),(207,77380403125888047004614815),(208,115154353777909426801123369),(209,34155954874767764374192136),(212,1612350795918647383),(213,1387177408398270484),(214,33249260523574189116170278),(215,4501514521223411400766),(217,8191250689517163757703),(218,128105521225768),(220,594279229125663105553485971601),(221,828760198978109492),(222,136351858475049),(223,855785096552300596),(224,8560118009300832550952),(225,1121522215793655848),(226,846777896961998900),(227,1769972931565568044),(229,9445872504553489572056),(230,136901614297140),(231,123709488234655),(232,101717106917416),(234,62129319952471),(235,846774597487591476),(236,563012082741321798),(237,102266259734690),(239,103916265185332),(240,1080992019110461481),(242,12282388532),(243,136351857418281),(244,8560320698773867495464),(245,1135011022429847605),(246,16980090932),(248,70126147164355527891656745),(250,1121499673590530100),(251,138554371768461),(253,7674561686727914750087),(255,8892362092100640342056),(258,210015110283311),(259,16644677773),(260,15237690708907875033158),(263,136354543124689),(265,8855482117502896029894),(272,136903762034774),(281,1022418281489924148),(284,188023401308247),(285,14497234996),(286,118208171499572),(292,125358419968052),(293,828760199649312820),(294,1031425481684066356),(295,17181941812),(298,1031427681042202664),(299,1135039063398711349),(300,1387141674538803220),(301,62129319895095),(306,16980049972),(307,9335097462319832473652),(308,9445854494552758075478),(309,1044961019980455988),(312,1135001674030612533),(315,14430011444),(317,76170739170736511063212086),(318,950360687451996212),(319,70126147123818736689381428),(322,1139536065151549495),(323,15385557450446025973813),(324,1031448024357462222),(326,70126147029240944149037108),(332,4612194981816908029997),(337,554003234218762278),(339,549499634591391785),(341,126035017979635242799349786),(342,896320791733747847),(343,1153045213557809297),(344,1044962122311278799),(345,8449455560357066211380),(346,762601289559132622183368818694),(347,8892267504962184142993),(348,765084727379687581946692993077),(349,1031444175932506318),(350,1022608294705032921024213737494),(352,140754200305886),(353,1153060608130351292),(355,1116972981668618280),(359,14497120435),(360,139104932995124),(361,69520835582720337681768598),(364,123159732215959),(377,1616860993286889573),(379,945889561695021247652740915262),(393,125358017388676),(398,463924643528040470),(399,1860047126156468231),(400,16913473660),(404,126458200178887),(405,117661570228358),(406,69521536649081426923864198),(407,589328980125787105439928926342),(416,23354900573),(417,1837526928123871308),(425,1013429777355907217),(427,12102523333613012975620),(429,61147003104704681321083656176239247404),(433,15827815377532200001548),(435,860288146155643045),(438,16107348102),(440,1126023616599310495),(444,227056735150159),(446,1842030525603495980),(447,128452427041132916653998094),(451,932341889620869256),(469,1860048775423770686),(477,1013430327178879111),(488,139103723774005),(492,1540298698364862486),(498,1080982120351064196),(499,1139547610292166804),(504,1139547610292166844),(508,62128246087728),(512,470472832268456805746699124823),(514,855785096552194183),(516,477432693832400972),(517,1139547611030364308),(530,8854941615169538023465),(534,123709958054086),(538,4612194981816908087344),(546,1603336999258103813),(547,13134644792563807584292),(558,1044961022799651021),(560,16711868437),(585,3948067158065498464297),(587,1333121018059104264),(588,4612109404625277739030),(589,12282224787),(590,68628656840651636662133108715886927942),(597,1603350193599430733),(600,1121528813467664529),(610,125908712800453),(626,131957436039342),(631,14698610836),(642,68725785681975),(648,31133566489221897969254408),(649,77380587593332631518183569),(659,7181353014),(678,1035951065436446761),(686,1711436585126035516),(690,1769619),(692,25636487227),(697,14094452012774811615326),(707,1121528813736173783),(712,67102135280663800927477910),(713,477432693832425550),(716,1837528577726980174),(717,15385147558008749203476),(720,3547445),(727,3514649),(728,3547417),(729,3219739),(732,12617769107),(743,3547433),(744,1571814550109012044),(745,1824016129241759820),(748,136904097587362),(751,65591494578024475350147206),(754,262474420308376188456381071364),(757,1607818055877165076),(760,3547447),(761,1031448572636536980),(767,3547457),(768,56630687752233),(769,139103657795686),(770,3252549),(774,1481746407194722384),(778,124826092304153396034289690),(780,1783483732595425356),(781,3318109),(786,1153060609002676285),(787,180325276221481),(788,3383639),(790,3449175),(792,3514711),(799,123155101302916),(803,3449189),(804,3481957),(808,3449191),(809,3481959),(821,3481969),(826,126039962567257065372590100),(830,6247244619348885847475057709973510),(838,3137845),(839,136354073264332),(851,1612350795918622807),(856,9445872504553489522904),(861,131951194325124),(871,1013428677306998929),(872,1657386792527724585),(880,13134545706772720951337),(882,3210012724991399206932),(892,1612350795918532659),(920,224855966539780),(930,123709488029855),(934,1720443784716410974),(937,1477237308465381417),(938,8302007724501015715990),(940,136349240836228),(946,1657386792661942317),(953,222108462866476),(959,131957436039359),(969,15369699461),(973,1860048775423967270),(977,1540287703718486098),(979,210015110283326),(981,140754200223928),(984,3800452665382459850760),(985,3383607),(986,3416445),(991,197369719611414),(993,69520245214845787398389897),(995,3383679),(998,1612349146651205702),(1000,1720437186975457367),(1002,1616854395545960510),(1003,4132548103554900541509),(1004,210015110414430),(1006,999919526551478414),(1007,1013430323353141390),(1008,210015110414398),(1010,210014908956727),(1013,4612194981816908087334),(1016,180326685523973),(1018,188023401275411),(1019,1720437186975481918),(1021,3416373),(1028,1860048775423909950),(1030,3383655),(1037,8781695141208057888974),(1038,1715904446934171668),(1040,1391681012522254396),(1041,208915598639164),(1043,3121463),(1049,3449161),(1054,1463728159052120140),(1065,210014909087799),(1068,140754200363223),(1070,1711436586065731629),(1073,180325276237865),(1075,93091199274968273414946822),(1077,139102919516319),(1079,1387164214124453908),(1080,180326148710470),(1083,169876023050248),(1088,8191322758108935544991),(1092,4169450606049742061616),(1096,1044961022799282309),(1098,122115601602514899060604972),(1101,936845491127328910),(1102,1333121018595975206),(1106,14020088513050473963580),(1107,37782843000590586591289390),(1108,120409141010580),(1114,118761685811348),(1116,136904768676024),(1118,15237506057473788264470),(1119,140754200305848),(1121,8892267488468435869832),(1123,197370525368414),(1124,9445818456959042117839),(1125,139104932921569),(1127,1044962122512515238),(1129,1607853794636169276),(1137,71937838568131166416920721),(1140,1612350795918647366),(1141,1657386792527913008),(1142,8276169015705240427661283792969806),(1144,69823657410009289765150852),(1150,9334836222201068511380),(1151,1080981565830127687),(1153,4612194984565083340848),(1158,1612349146651090982),(1159,67102135271651103913197713),(1163,4612194980714644955184),(1164,11806479219254102499369),(1165,4612194981814290841641),(1167,8892344050210917417096),(1168,103365167186053),(1173,197369115754501),(1174,139104932864184),(1175,1612349146651205719),(1185,15385147569556507369540),(1187,1711436585461653564),(1196,986407080079646870),(1199,9445872508401713160408),(1200,972895727079120967),(1204,1013431976446238865),(1208,490950639741517902),(1209,936845489248256133),(1212,125358352932996),(1216,16711868564),(1220,270246217769156630),(1224,59847953106111429574983815),(1226,112712559526033),(1228,8892267488468435869836),(1230,6493970066010503446663),(1233,130307430326404),(1234,1711436586065690677),(1238,1139548160853377249),(1239,1153060609606951141),(1243,14698446996),(1245,8523224525002106986646),(1248,118761685827734),(1251,1153054010859307213),(1254,846783026873813153361980653572),(1255,33249260510085932839911446),(1256,9335174029560946368728),(1259,4169428079254102523912),(1262,972895730301067399),(1263,8449613206687204286623),(1267,1387141674270367764),(1268,170427993702422),(1269,563012082606710825),(1270,14497235077),(1271,125908578574484),(1274,1153054010859307153),(1275,1139543211977195665),(1281,972895731106570390),(1284,237502900961340),(1288,136904097587335),(1290,1121528813937500376),(1291,1121528813937500375),(1292,9335137996365948010660),(1294,170427993726998),(1308,170430141227061),(1309,1135039063399170237),(1311,1657386792661942313),(1312,210014103625815),(1315,1085480221950484616),(1320,1139547611097530552),(1329,112710277824657),(1331,15235317908),(1332,140754200363233),(1335,1139547611097530584),(1357,140754468831411),(1358,15906218132),(1364,10920927384338698674184),(1365,1071984270166999175),(1369,1720443784716410942),(1372,37783101318059662709833774),(1373,62128246087688),(1376,1477237308465479748),(1381,860288145685758111),(1386,1720442135448969263),(1389,1008906932516479108),(1398,1116993323573371012),(1402,136351724003460),(1409,1117016417277452433),(1412,1117016417612955807),(1414,1026939476390805701),(1420,1873531533537984534),(1427,1044962114592628775),(1433,1135039063399039124),(1437,1153054010859258061),(1439,120407194763404),(1442,62129319927895),(1457,1153060609002422434),(1475,9445849982155896750239),(1477,1842034377115516977),(1479,1153045214363582623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c1b783ef040d 0xfbc1a4820f0616 0x6e13e83ca8017 0xbda012c02500d5) (w 0xa5414982df0a56 0x18a40c482bd0196 0x280c169402f8f8e 0x98201bc3b51382)) (q (w 0x224201dc0b7048a 0x1060b0843d02be 0x23a023c3111169 0x1b24026c11d0616) (w 0x1fdc4b083aa80b7 0x17140d240618f8e 0x103c3ea88e8813b 0x2864e08139062a))) (q (q (w 0x17143fd886700c1 0x52c0bb81a70b8e 0x18611384cd035a 0x4343e382bf0ae5) (w 0x1cf2053c5c70b8a 0x272028c0510232 0xd9c0e0409d8f36 0x1dba056c2950526)) (q (w 0x23aa06bc0010152 0x96206cc4cd06b6 0x192408d40ef858a 0x2b6c56581be820b) (w 0x45e377815b029a 0x45e08b81ed03e9 0x1b2208dc13b14a1 0xf6456a4117822e)))) (q (q (q (w 0x23b42b4873106fa 0x194c31886650d2a 0x6a40718655101a 0x75420984cd0632) (w 0x22441888a66823b 0x4743b6815f02aa 0x1dbc3b88017018a 0x45c08d87750002)) (q (w 0x1e4033899c802f 0x126c4878049027a 0x1b2456d86ab022f 0x1dd400b81d5081e) (w 0x43b786ef0236 0xb9426c87e0802f 0x5e0b980168237 0x110a08fc87704c5))) (q (q (w 0x12b446984ad029e 0xcc0b34135859a 0x3c00480488067 0xeec19640098026) (w 0x5fc59d8008801f 0x22009c3e91192 0x7e20a6cb8f083a 0x53e0ac8079027a)) (q (w 0x2b6056813f0181 0x27a060cb8b0685 0x7c051807b010e 0xe941cf809e810f) (w 0x22c0044087810e 0x151c12382aa813f 0x176c2d981c701ee 0x49c05740f78452))))) (q (q (q (q (w 0x12fc0a7413f81de 0x1e409e80a4829f 0x5661b48a3a827b 0x59e061892103ad) (w 0x5aa063c0c70565 0x1a435d416b8592 0x55c0a8417f80ce 0x34024415182ba)) (q (w 0x28a003c011000e 0x22006ca47013e 0x5e4523800d0742 0x27e09d88588023) (w 0x28e03381871321 0x114a0c3c13b14dd 0xa1c348418b82c2 0x94414841a58fca))) (q (q (w 0x69e0038acb03b6 0x6a60a585eb0dc1 0x11420d6c42113bd 0x26bc2918a190066) (w 0xce2bd84810966 0x6a20d8c0130ed9 0xc0c18980b50c4a 0x23c1f5898113da)) (q (w 0x2d8c0e48033076a 0xcc0d880070af6 0x1c2bd8b630392 0x6de301876e8363) (w 0x6dc2bd81b1013d 0xe244ee409f8002 0x784358819b025e 0xfac00088590f56)))) (q (q (q (w 0x1db40d686c8825f 0xdb4097857d0363 0x1c2ec808f1302 0x89c0538aa8825f) (w 0x268c3ba84cd00ca 0xfac4f68141081e 0x10fc1da85d9011e 0x4bc0038001036e)) (q (w 0x4be0a0876c814f 0x5540d680550d91 0xf9402841bf87d6 0x133407187730142) (w 0x50409787710eea 0x26044f6836d037e 0xed42ec808f07d6 0x29c0038001036e))) (q (q (w 0x15541a0861b013e 0x6c42c380d080a3 0x160400940a7879e 0x2d405381a90ede) (w 0x176404789810606 0x29e00382c90002 0x5cc39e85430349 0xfac45c840f142e)) (q (w 0x4ec16483b50bb2 0x6c2053c0a7000e 0x43b787750156 0x38e20783210592) (w 0x34436980ab0d99 0x106c262840f0592 0x23c0718419082a 0xc8400083cf0bb2)))))) (q (q (q (q (q (w 0x14419080a7000e 0x23e16d814e80a3 0x29e1cf83a50011 0x4a055c1730d85) (w 0x21ac1a940138afe 0x1ddc35b86d5039e 0x1a3a071c05101a3 0x73c1d1839d001e)) (q (w 0x1ddc1f484590daa 0x27b4478400f80a2 0x3c3c686d50836 0x1443bb83e9076a) (w 0x32435b400f800e 0xfa400780c98b06 0x3e02880e30eee 0xe1c04380730091))) (q (q (w 0x1ec004405182fe 0x5fc5818051014a 0x21e033804880a3 0x6ba052c189052d) (w 0xb3401e40e3899a 0x105420c8288807b 0x53e41089e6825f 0x2ca0d2c00703b5)) (q (w 0x1c2ef40b3800e 0x6be003824a8353 0x16420d8c0071595 0x1c5b141bf800e) (w 0x71e00388fc8383 0x17620e7c007121d 0x1c0b141db800e 0x1e003811682c7)))) (q (q (q (w 0x1ddc06883e90191 0x4e00987768193 0x1d240d580eb1439 0x17c42d086d50e8a) (w 0x1ddc00788230d16 0x32400987a10592 0x280c4ac82ba8027 0xfac00940c9876a)) (q (w 0x45e0aa853681a3 0x405082df006d 0xdc07380ce806f 0x32c06486c8806f) (w 0xc5407a85f1143a 0x1dbc17184cd0232 0x5540b980550e7a 0x3261da80010386))) (q (q (w 0xc5406587bf11d1 0xed417181190142 0x5cc01b40a1899a 0x1db43b780a10e7a) (w 0xde00080c90282 0x28602a81550281 0x34405080370ee9 0x3ac58c40378026)) (q (w 0x150c171814f050e 0xed4050c2c90482 0x2ac20d81da8193 0x70c08b85850192) (w 0x1d043a286cc8157 0x5cc3d540cf8ede 0x1b2a073c5850e7a 0x9ec0ec80f58e8a))))) (q (q (q (q (w 0x1d34207842d062a 0x466411867f0f8e 0x32416480cf01ce 0x2ae19080010156) (w 0x2843a387450da5 0xed419080ab0eea 0xdc0688013001e 0x2ae0b981c2806f)) (q (w 0x37431f836d008d 0x11e02d86c91422 0x344023812f03b5 0xb6403040478026) (w 0x68c0ba84610e7a 0x1dd43b6814b0876 0x19400087710ede 0x1b34164811880b7))) (q (q (w 0x66c13c87450da6 0x14f402d80550642 0x344007804703c2 0xde0098001006e) (w 0xb8c164816b1411 0xc84050873c808f 0x22e40c3805582e6 0x12042c383b507d6)) (q (w 0x394026813880b7 0x161c45c819b0d92 0x152026c05b0902 0xfac45c8187142e) (w 0xda02ac13b076a 0x1cf202dc013013e 0x27e0cd80618086 0x1792050c0f50ed9)))) (q (q (q (w 0x125c0cb803b088a 0x2840a5843b113a 0x168432380cf013e 0x1a2c34285270b9e) (w 0xc841648823008e 0x3c1e7806500b6 0x13401b80130002 0x3c009803700aa)) (q (w 0x1d040c7878e801f 0x8640d9832a8027 0x206c109877f09ca 0x117458440378562) (w 0x298a01dc4370862 0x14434780bf01f6 0x1334406849c808f 0x1834438404d8632))) (q (q (w 0x101a028c36106b2 0x1441fa84130ba2 0x1da43ca831903aa 0x1e841e8878d099a) (w 0x102202ac00f0ed2 0xc640ea805107ea 0x1da43ca878d099a 0xc540984051801e)) (q (w 0x58427883370996 0xb41b88523006e 0x1adc3a482af1606 0x20cc3358a390c4e) (w 0x1a143438b870be2 0xd741ac89a50d16 0x1ddc204835506c2 0x1e743ca840f07ea))))))) (q (q (q (q (q (q (w 0x1b542aa85830a86 0x26a02dc00f0ed2 0x5fc3ee8097012a 0x189c35b82df1606) (w 0x2e1c3e388330f4e 0x19fc3428b090936 0xd741ac89a50eee 0x1b542a1835506c2)) (q (w 0x3c3b485050e92 0xc94005868e812b 0x58446787590076 0xee0c4843d0082) (w 0xabc02381b508e1 0x1f6435b83150996 0x18a43e3802f07aa 0xec3c189470cfe))) (q (q (w 0x15542c1879d0312 0x1b5428287490936 0x17cc0158270805f 0x1aec12b831108ae) (w 0x8c48c402b86da 0x64c070829505be 0x27ac3c1843d0056 0x1ddc24d802f03ce)) (q (w 0x25420483f307ee 0x1e5402d85050e92 0x3c3b482c90daa 0x1542aa858300a2) (w 0x218c15a40238f3a 0xf6c1ea80390a3e 0x1da418b839706fe 0x20cc42e88a5001e)))) (q (q (q (w 0x1a4c34a87b50c5a 0x104c15c87d90d22 0xb242a1802309a6 0x1da43ce879500aa) (w 0x57c01a4023801e 0x384576836d0622 0x73a015c49b02fe 0x103c35b802b011e)) (q (w 0x75436a825b0e92 0x1e841e8878d0f3a 0x1712015c00f0ed2 0x7740a281cf0412) (w 0x1adc33480d911d6 0x133403282270042 0x1d24209840f0632 0x1e340ea86d504b6))) (q (q (w 0x3c3b487a107a2 0xae3c1879d0056 0x89c51f80210cd1 0x24bc495811c805f) (w 0x13343ca83190056 0x1da43d083d10f1a 0x1e345a2879d001e 0x1da43ce87a107a2)) (q (w 0x2ae4481402b801e 0x1b407480ef0182 0x1e542198395014e 0x20cc2d085550b06) (w 0xde43e381370d0a 0x17fc35b87770cfe 0x1b543ce88230d16 0xd600787690592))))) (q (q (q (q (w 0x8741b180710135 0xdc0b089030f06 0x5fc053806d0a46 0x15542c1849b0866) (w 0x1ddc2f88a390e92 0x208c34586b70d12 0x3c3b482c90daa 0x1b443ce8399094e)) (q (w 0x1e7401a84a70732 0xb2441186870cd6 0x2e44378782806b 0x27342e988950016) (w 0x2c0c1aa82e1086e 0x103c20b8b090f4e 0x15542c18795006a 0xde43e386290b42))) (q (q (w 0x1a2c35b87770cfe 0xb2436a879d1046 0x29201ac00f0ed2 0x1e0c09889eb0a56) (w 0x4a458484370016 0x3cc06582df062a 0x2c0c3d383d50996 0xec45208615020e)) (q (w 0x1ddc01a83f30822 0x1b542aa85830a86 0x1adc33f87c70c52 0x17c451c87490f3a) (w 0x1da416488230d16 0x5bc0be4035801e 0xc7c486851d03ce 0x1334353804d0ad2)))) (q (q (q (w 0x1e743ca80350f1a 0x1a1c335880d0b42 0x17fc33f87c7026e 0x1a2c2f88a390e92) (w 0xac16480231046 0x27ba011c00f0ed2 0x13041b7402b8016 0x10f40c540358106)) (q (w 0xd141ce8b86806f 0xee0cb85e48073 0x67a020c2c70021 0x1ddc2bf807f138e) (w 0x1e8436a840f0046 0x2c2403f868e808f 0x1e0c463892e80a3 0x143c0ab85410996))) (q (q (w 0x12e409983a3135a 0x70401c818d00a2 0x1e3401187770afe 0x3c3b487a107a2) (w 0x1e0a02ac6d5008e 0x2cec54d800b0802 0xe417680510972 0x1d240e086d50afe)) (q (w 0x11c02a81e70c02 0x1e841e8857f0f1a 0x1ddc00780230ed2 0x15440f981ea8017) (w 0xe60368b3f1152 0x4f44618aed037d 0x2dc06680f6808f 0x1b9410087fb0f6a)))))) (q (q (q (q (q (w 0xb8c4c480630bd2 0xb2412080d51472 0xe402040518a86 0x15601180b50936) (w 0x16640f1813706f9 0x2bc3e385fd01de 0x16ac2d787fb0b36 0xb24078811f0b5a)) (q (w 0x73c03a800680b7 0x15402d80cb000f 0x104420980510e92 0x3c27487690f2a) (w 0xea4207800b0aaa 0x15601186b70eee 0x15c3a48109008d 0xea4208805500a2))) (q (q (w 0x3c3b487950d6e 0x2c3bb802309d2 0x63a023c6d5081e 0x25c42ac40558c02) (w 0x2bd2031c5431046 0x1b613881cf00e6 0x214347807700d5 0x226c54e800d0116)) (q (w 0x2d401c806d046a 0x1adc1d4840f0aaa 0x11c02a87490eee 0x1da401184e90016) (w 0x204347400d801e 0x2a74087802901fe 0x22c48f802500d6 0x9611a889b00f2)))) (q (q (q (w 0x16c06581cf002a 0xea402a8749001a 0x1da43ca84130d6e 0x1ddc007802309d2) (w 0x79c032840f0016 0x422006c6d5008e 0xa606d8aed058e 0x2c24523849b058d)) (q (w 0xea40bc8029000e 0x1da428287490d6e 0x34005800f0046 0x4fa003c6d50eee) (w 0x98c1b082050296 0x166c05787c7007a 0xb242d685ab0ff6 0x961d480248073))) (q (q (w 0xa5458482b70331 0x940d881cf1376 0x3c200ac3a9002a 0x2d408740398072) (w 0x26640d280fd0072 0x384576802500e6 0x1adc1d480150196 0x1da428286d50e92)) (q (w 0x1ddc007802309d2 0x1c0f3800d0016 0xa420b81ce800f 0x1b543a48011027a) (w 0x2c00787690a0a 0xea40328057001a 0x8c3bb80070d6e 0x2e1768124800f))))) (q (q (q (q (w 0x18a006c25b0e79 0x1a1434983f90fa2 0xc43b540158042 0x8e000876e8043) (w 0x8401180170019 0x1c190800f000e 0x2aa43028356801b 0x171430486190292)) (q (w 0x22f420883990b56 0x13340ea83f913ae 0x1dbc3b880650632 0x3c01082270002) (w 0x2aa406c4017800e 0xb7c40485c50cca 0xb6c04c8085025a 0x103c20881cf03ba))) (q (q (w 0x89c0ea83f90d56 0xc8400080650ede 0x32c06a873d0d92 0x1c0078021002e) (w 0x257a006c775001a 0x5e1f7857d022e 0x7841f7857d0395 0x6400b80011196)) (q (w 0x20f2006c007001a 0x2b0427881210176 0x104418c84cd0a86 0x182433f81d50826) (w 0x38402440178cca 0x13433f80628047 0x1cf40b984110826 0x1dc400682c901ae)))) (q (q (q (w 0x43b7800f0eba 0x43b781d5000e 0x1dd4007875d000e 0x89c4f58014804b) (w 0x43b787710592 0x34012800f0eba 0x1d8200ac775000e 0x1c000800f0152)) (q (w 0x209c0314025801a 0x141420884131472 0x2a416480010f0e 0x960068007004a) (w 0x1fac17282e1007d 0x1d7c14c81d900b2 0x1d8c3b0873b0156 0xb240038001001e))) (q (q (w 0xdac09e82708053 0x13bc1e680a70012 0x2c4367817f016a 0x16843e381370d5e) (w 0x1a2c33f85ff0b62 0x2ac3bd89470d9a 0x155400087870e82 0xc616483ef0aca)) (q (w 0x46c2b4876502f9 0x1f1c18f866b08c6 0x18c00b8687101a 0x104c20884cd0632) (w 0x2ac3a1401783aa 0x10bc1ca80170efa 0xc640ea81d9081e 0x9416480290062)))))))) (q (q (q (q (q (q (q (w 0x34003801507de 0xa61678296802f 0x105c04e84c502da 0x13140144031881e) (w 0x4b40dc80ff0096 0x44c3aa80310252 0xb2448d86c705be 0x1d7c3c98065044e)) (q (w 0x3c3b0873b13d6 0x1c000801507de 0xa600b800d004a 0x7ec0d885310809) (w 0x10dc03d803503e2 0x29c00484c50a52 0x1b3c04287df0576 0x12436680e10d5e))) (q (q (w 0x15943a0877b0f26 0x1c000801507de 0x5c00689eb004a 0x10bc1ca802e804b) (w 0xfbc26681d5081e 0xa401289eb005f 0x1c00b8015001a 0x14142088050802f)) (q (w 0x42a014c791004b 0x25a4053802d161a 0x28a016c3ef085e 0x105c049804901c2) (w 0x1ad43678329005a 0xa43a380ab0da6 0x1d9c00083ef0aca 0x1c00a8017001e)))) (q (q (q (w 0x6c43e14029801a 0xb3c01a801f03f6 0x2405384c500f6 0x1ad436780850fbe) (w 0x18043a386d301c2 0x12200fc7810f16 0x7e3c0801f0f26 0x1fd411c80df00b9)) (q (w 0x193c0bb87530fe2 0x434288860b0c56 0xfbc2b28065003e 0xb24000878b0f22) (w 0x5400688ff0052 0x1d9c00380010f16 0x42006c00f002e 0x560348073167e))) (q (q (w 0x9a200bcb3b0299 0x34003875d0b02 0x5cc29c401f801e 0x2c05681a68053) (w 0x21a005c1790206 0x10c2005c00b00d2 0xe841974017802e 0x24044806709c2)) (q (w 0x144c03f81c10022 0x1aac207832102f2 0xc641ed80250d92 0x3409d84e9001e) (w 0x1dc4000876f01aa 0x7c51c85ef0c62 0x148c50c4011800e 0x4439e402d935e))))) (q (q (q (q (w 0xc609d8a688023 0xa40088007001a 0x46003800d0276 0xc8439e87710049) (w 0x442c0857b09d2 0x96003801f001a 0x2c56d80c50029 0x5cc36486ab0936)) (q (w 0x1604007813b004a 0x2e00680070022 0x4a007c3ef002d 0x2c00684e9036e) (w 0x32008c0070002 0x66c008860100c2 0x46003801f0016 0x1604009c00f0d99))) (q (q (w 0x1c00680010ede 0x15bc16d8032802b 0x3425980070af6 0x3ac33a40178016) (w 0x132c3e689cf0c9e 0xea012c22f11c6 0x10ec28881350b42 0xa605b86330296)) (q (w 0xce35689f70ed9 0x13844b983a70011 0x2240e788e315b6 0x1fc0e081c9045e) (w 0x5b416086c90d56 0x4400f80330a22 0x1c2bd800b00ca 0x1b2a019c017001a)))) (q (q (q (w 0x70201ac76d001e 0x10ec36486ab004a 0x3c258869a804b 0x14440b6802507de) (w 0x5c019840f006a 0x1c008800d0af6 0x2c00a80650632 0x1f5c4314011803e)) (q (w 0x18c34288330ea6 0x5e18c84110826 0x1e9c0a282e1024d 0x1a5c4d280bb026e) (w 0x18c42ff85cf0f6a 0x1ec41ed86330c56 0x962a182c90632 0x1e8c031851f1039))) (q (q (w 0x19f2019c2c90472 0x2bc34b8145026e 0x18c42ff85cf0b42 0xd616486330c56) (w 0x135c12f868d0fb1 0xd43d180330a3e 0xb2403280d301d6 0x9405c80288067)) (q (w 0x5c019803907b6 0x4419082c90a86 0x19400684e9000e 0x7c00580150632) (w 0x124c048877c8023 0x3418c80110ee2 0x5400f80070016 0x2e2c0800e800f)))))) (q (q (q (q (q (w 0x22006c45b10a5 0x542007c8a9132a 0x1c0c6818300ce 0x8ec29681d68023) (w 0x56003802703da 0x99200bc1ed04a9 0x8f4024401f837a 0xc440d68881055a)) (q (w 0x1c0f281b1076a 0xa60038004804b 0x9e400f40338e7a 0x1c00e81c2806b) (w 0xee19087a08073 0x93a01ec3eb0071 0x54c3bb403f800e 0xf6003803d008f))) (q (q (w 0x1c01e80350075 0x31c01286d4806b 0x1d240f2802704ee 0x8ea012c007006a) (w 0x1c1da802507d6 0x5e00b8748804b 0x5742bf81570059 0x96c00b402d800e)) (q (w 0x1c016879d0f1a 0x71c0bf808c802f 0x16e40d48111001e 0x9c00381ed002a) (w 0x7a413386d50d6e 0xb400b843d02c2 0x1e8401287690eee 0x7a00ac00702ba)))) (q (q (q (w 0x1c00a87a10052 0x24b40ef83f0802b 0x99200bc00707ce 0x1c01d8015003a) (w 0xb600382d0803f 0x2b6c0c882eb02c5 0x1b240f281cd049a 0x7c3b786010e7a)) (q (w 0x5c01280210002 0x56003803b002a 0x115200bc4cd054d 0x15540b0803702b2) (w 0x7e003815d002a 0x2242010c0a7085d 0x6ea012c00702ca 0x2cca01ac19d017a))) (q (q (w 0x155421e8037003e 0x1c013815d002a 0x1adc0bc8150803f 0x1da201ec00700ae) (w 0xd2023c007008e 0x22a40204035800e 0x106003802700fa 0x104402082bf00c5)) (q (w 0x1e5436a84990826 0xc640a386b70cfe 0xb8c023801501aa 0xce2025c00702ba) (w 0x19fc304855d0b26 0xf42388315028e 0x13e415f80b3030a 0x1b5435b89f50082))))) (q (q (q (q (w 0x126420784130822 0xdc0ff849f0606 0xb8c025878d087a 0x1e540ae801502ae) (w 0x1c3bb804701aa 0x7c12d878c806f 0x7e02380370f3a 0x1ac022832508e1)) (q (w 0x11b44618194806f 0xde40d8aab006e 0x137c26e80b3001d 0x1b5435b83a9006e) (w 0x11d4012802704f2 0x1e343bb83cf087a 0x1c00f80470c02 0x2c0c15f88a8801f))) (q (q (w 0x10445c386b700de 0x15542828abb0b06 0x19436a802701aa 0x9c01580070f3a) (w 0x11c00a800f0eee 0x1d22007c007003e 0x16003800f000a 0xfac00383b50475)) (q (w 0x1200fc005001f 0x28543ae40258072 0x5d407680050902 0x7c3b0873b004a) (w 0x114a015c0050002 0xa34119830b1476 0xde00380150aaa 0x1400f82210055)))) (q (q (q (w 0x2cc0088036803f 0xd402486ab004e 0x740aa826b02ba 0x9fc1f78007000a) (w 0x740aa802502ba 0x8ea008c007000a 0x13bc0104025800e 0x141420786af004e)) (q (w 0x1400086010ede 0x153200ac007002a 0x14000801507de 0x1cf200ac011003e) (w 0x1400a86c30016 0x1d1c017873c8043 0x4400a87410042 0x7c0028001087e))) (q (q (w 0x5d415140058052 0x6ea008c4cd002e 0x1c0e24015800e 0x7e00381d6802f) (w 0x77a010c007004d 0x1c0614027800e 0xbe00381e48057 0x92201ac0070165)) (q (w 0x1c0d74037800e 0xf600381528073 0x9f2020c0070245 0x1c1324045800e) (w 0x12e00381cc8093 0x72026c00700a5 0x1c0ad401d800e 0x14e00381d080a3))))))) (q (q (q (q (q (w 0x59a00dc0070035 0x14400a4007800e 0x3c3bb40158056 0xbb414a400f8eba) (w 0x102015c0530302 0xb43bb404189d2 0x1de402087750ef2 0xa0a016c0050eee)) (q (w 0x1ecc3e38147001a 0x36171800f01aa 0x18c255812b114d 0x104c3b6843b0ee2) (w 0x19fc00785050822 0x43b7800d0c86 0xcc002802d0a86 0x3e01e800d8eee))) (q (q (w 0x14006803d0ebd 0x126c011802a805b 0x5601780150072 0x180400e813b0a7d) (w 0x1dec006858107de 0xb43c180050002 0x22fa011c0050f02 0x1604011873f0096)) (q (w 0x143c08783001a 0xae00787668047 0x69400481010221 0x143426f84dd006a) (w 0x3e452381f700f2 0x140bc83a902e2 0x2c00786c68013 0xac006800f0ed2)))) (q (q (q (w 0xb62bf803e8057 0x190c03184ab114d 0xc6420881470cfe 0x10ec0958505063a) (w 0xb8c01580d50f2a 0x22011c0230a86 0xafc35b85b9058e 0x1e843ca867f00c6)) (q (w 0x1f82004c00d0042 0x1f1c0a38283164e 0x104c20880090f66 0x8c3c681710a0a) (w 0x1e8436a82e301aa 0x26006802b005a 0x5a011c0530e92 0x1b52016c2bf0042))) (q (q (w 0x8c0048749002a 0x5629680368013 0x1c00f81ef02d1 0x1e0028021022a) (w 0x1401a80150071 0xc4c0b4801a803f 0x2244cc804f00f6 0xea400f81c903a6)) (q (w 0x1b5400280210d6e 0x26004800d037a 0x22003c52d000d 0x160401840098052) (w 0x4a00dc00d0012 0x342c080010c02 0x4c00586c28027 0x6c00680090056))))) (q (q (q (q (w 0x3402580428017 0x1e74004c00b0012 0x4e01382c28017 0x3400583ef13a1) (w 0x1e2a00dc0050012 0x240058001084a 0x103c24c401f8056 0xf340268979085e)) (q (w 0xb8c00f801d0042 0x641f7802b01aa 0x14005800d0036 0x2c01487468017) (w 0x2e00880098012 0x1dea008c0050509 0x2e002873f0016 0x38c34883311285))) (q (q (w 0x1daa00dc1d91566 0x46007800d0022 0x11c000801b0ec1 0x2400885430942) (w 0x14171800f0ebe 0x3e014800f0e76 0x143c180010015 0x35437c89e88017)) (q (w 0x1a6434985f10ca2 0x7449680191566 0x4171877b0016 0x2400687830e7e) (w 0x1d22005c005001e 0x3c1e7801d050a 0x460248005001a 0xe944db80030625)))) (q (q (q (w 0x103c1578433014e 0x8436a85050d6e 0x3c00484e9001a 0xe3a48583000a) (w 0x4401d84e9003a 0x13a400140198012 0xe00480110076 0x50c15f8105088d)) (q (w 0x14b40228303002e 0x240108025079a 0x64001800d07de 0xe00580110076) (w 0xfbc205857d0025 0x3400484e9037a 0x460018049000a 0x245c01282bf000d))) (q (q (w 0xfbc01d8009044e 0x2ec4534007801a 0x5ec21a81a100be 0x133421d82f31112) (w 0x400387430e82 0xec00584a10a86 0x3c00482270022 0x5401640018006)) (q (w 0x1d240de8917057e 0x89c008803b0002 0x14004800b0006 0x52) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694588 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1133 21),(R u101 Z2317 101),Z3620⟩,⟨(R u78 Z291 78),(R (R Z1365 u28 28) u59 59),Z2684,Z3874⟩,⟨(R u78 Z654 78),(R u101 (R u65 Z1704 65) 101),Z2898,Z4010⟩,⟨Z967,(R u101 Z1985 101),Z3307,Z4144⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1191 32),Z2426,Z3677⟩,⟨(R Z403 u80 80),(R (R Z1441 u76 76) u96 96),Z2764,(R Z3900 u8 8)⟩,⟨Z766,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4032⟩,⟨(R (R Z1011 u28 28) u52 52),Z2047,Z3339,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1239 57),(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨(R u106 Z495 106),(R u32 Z1501 32),Z2798,(R Z3964 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1875 37),Z3105,Z4058⟩,⟨Z1040,(R u106 Z2152 106),Z3501,Z1040⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1312 u28 28) u58 58),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z555,(R u63 (R u32 Z1557 32) 63),Z2842,Z3985⟩,⟨Z926,(R u37 Z1913 37),Z3186,Z4126⟩,⟨(R u21 Z1080 21),(R Z2219 u123 123),Z3566,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),(R (R (R Z2351 u14 14) u42 42) u48 48),Z3652⟩,⟨Z334,Z1370,(R Z2696 u100 100),Z3878⟩,⟨(R u78 Z705 78),(R (R Z1737 u33 33) u42 42),Z2906,Z4014⟩,⟨Z971,(R u101 Z1995 101),Z3317,Z4149⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u8 8),Z2469,Z3716⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2768,(R Z3908 u8 8)⟩,⟨(R Z773 u80 80),(R Z1812 u100 100),(R u121 Z2942 121),(R Z4041 u48 48)⟩,⟨Z1016,Z2057,Z3418,Z1016⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),Z2579,Z3780⟩,⟨(R u106 Z505 106),(R u32 Z1513 32),Z2804,(R (R Z3972 u15 15) u48 48)⟩,⟨Z897,(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63),(R Z4062 u60 60)⟩,⟨(R u85 Z1060 85),(R (R u106 Z2167 106) u122 122),Z3510,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,Z1325,Z2639,Z3828⟩,⟨(R Z560 u76 76),(R u63 Z1571 63),Z2859,Z3997⟩,⟨Z932,(R u101 Z1937 101),(R Z3206 u122 122),(R Z4130 u60 60)⟩,⟨(R u85 Z1105 85),(R u106 Z2250 106),Z3574,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1167 85),(R u63 Z2394 63),Z3658⟩,⟨Z346,(R Z1390 u123 123),(R u37 (R u21 Z2716 21) 37),Z3882⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u106 Z1758 106),Z2910,Z4024⟩,⟨Z981,(R u101 Z1999 101),Z3322,Z4154⟩⟩,⟨⟨(R u65 Z70 65),Z1220,(R (R Z2484 u80 80) u110 110),Z3722⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2778,(R Z3912 u8 8)⟩,⟨Z830,(R u36 Z1819 36),Z3096,Z4045⟩,⟨Z1022,(R u57 Z2076 57),Z3439,Z1022⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1274 121),(R Z2588 u122 122),Z3787⟩,⟨(R u12 Z520 12),Z1533,Z2813,(R Z3976 u15 15)⟩,⟨Z903,(R u101 Z1898 101),(R u121 Z3150 121),Z4088⟩,⟨(R u85 Z1065 85),Z2181,Z3517,(R u85 Z1065 85)⟩⟩,⟨⟨Z247,(R Z1337 u122 122),(R Z2645 u123 123),Z3832⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z1603 u96 96) u127 127),(R (R Z2880 u52 52) u64 64),Z4001⟩,⟨Z943,(R u37 Z1959 37),(R u63 Z3231 63),(R Z4135 u48 48)⟩,⟨(R u85 Z1109 85),(R (R Z2274 u76 76) u100 100),Z3579,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2413,Z3665⟩,⟨Z391,Z1422,(R u101 (R u85 Z2742 85) 101),Z3886⟩,⟨Z762,(R u36 Z1773 36),(R u57 Z2925 57),Z4028⟩,⟨Z985,(R u36 Z2023 36),Z3328,Z4158⟩⟩,⟨⟨(R u1 Z99 1),(R Z1229 u96 96),Z2488,Z3742⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),Z2793,(R Z3916 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1840 36) u44 44),(R (R Z3100 u122 122) u123 123),Z4052⟩,⟨Z1036,(R u121 (R u106 Z2100 106) 121),Z3488,Z1036⟩⟩,⟨⟨(R u12 Z149 12),Z1293,Z2594,Z3810⟩,⟨Z532,(R u78 Z1545 78),(R u63 Z2824 63),Z3981⟩,⟨Z922,(R u37 Z1907 37),(R (R Z3180 u58 58) u64 64),(R Z4098 u60 60)⟩,⟨(R u85 Z1073 85),(R (R Z2194 u44 44) u59 59),Z3525,(R u85 Z1073 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1341,Z2677,Z3861⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2887,Z4006⟩,⟨Z954,(R u37 Z1971 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4139 u48 48)⟩,⟨Z1128,(R u37 Z2291 37),Z3615,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u101 Z2322 101),Z3632⟩,⟨(R u78 Z293 78),(R (R Z1366 u28 28) u59 59),Z2686,Z3875⟩,⟨Z656,Z1712,Z2901,(R Z4011 u60 60)⟩,⟨Z968,(R u101 Z1986 101),(R (R Z3312 u96 96) u127 127),(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1193 32),(R Z2429 u127 127),Z3680⟩,⟨(R Z404 u80 80),(R (R Z1443 u76 76) u96 96),Z2765,(R Z3901 u8 8)⟩,⟨Z767,Z1809,(R u121 Z2939 121),Z4034⟩,⟨(R (R Z1013 u28 28) u52 52),Z2051,Z3341,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R u78 Z502 78),(R u32 Z1504 32),Z2799,(R Z3965 u15 15)⟩,⟨Z883,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u63 (R u57 Z3106 57) 63),Z4059⟩,⟨Z1041,(R u106 Z2158 106),Z3505,Z1041⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1314 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3825⟩,⟨Z556,(R u63 (R u32 Z1560 32) 63),Z2851,Z3986⟩,⟨Z927,Z1931,Z3193,Z4127⟩,⟨(R u21 Z1083 21),(R Z2220 u123 123),Z3568,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1158 85),(R (R (R Z2352 u14 14) u42 42) u48 48),Z3653⟩,⟨Z335,Z1373,(R Z2699 u100 100),Z3879⟩,⟨(R u78 Z714 78),(R u106 Z1755 106),Z2907,Z4017⟩,⟨Z972,(R u101 Z1996 101),Z3318,Z4150⟩⟩,⟨⟨(R u65 Z67 65),Z1214,Z2478,Z3718⟩,⟨Z429,Z1470,Z2770,(R (R Z3909 u8 8) u48 48)⟩,⟨(R Z774 u80 80),(R Z1813 u100 100),(R u121 Z2943 121),Z4042⟩,⟨Z1017,(R Z2058 u100 100),Z3432,Z1017⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),Z2580,Z3783⟩,⟨Z512,(R u32 Z1515 32),Z2806,(R Z3973 u15 15)⟩,⟨Z898,(R u101 Z1894 101),(R u63 (R u57 Z3118 57) 63),Z4063⟩,⟨(R u85 Z1061 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3512,(R u85 Z1061 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1326,(R Z2641 u123 123),Z3829⟩,⟨(R u16 (R u12 Z566 12) 16),Z1591,Z2862,Z3998⟩,⟨Z934,(R u101 Z1938 101),(R (R Z3207 u110 110) u122 122),Z4131⟩,⟨(R u85 Z1106 85),(R u106 Z2252 106),Z3575,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),(R u63 Z2399 63),Z3660⟩,⟨(R Z349 u69 69),(R Z1391 u123 123),(R u37 (R u21 Z2719 21) 37),Z3883⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z1761 u100 100),Z2911,(R Z4025 u48 48)⟩,⟨Z982,Z2009,Z3323,Z4155⟩⟩,⟨⟨(R u65 Z71 65),Z1221,(R (R Z2485 u80 80) u110 110),Z3724⟩,⟨Z455,(R u85 Z1482 85),Z2790,(R Z3913 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1822 36),Z3097,Z4046⟩,⟨Z1023,(R u57 Z2080 57),Z3443,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1277 121),(R Z2589 u122 122),Z3789⟩,⟨(R u12 Z521 12),(R u78 Z1536 78),(R u63 Z2814 63),(R Z3977 u15 15)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R Z3155 u127 127),Z4090⟩,⟨(R u85 Z1066 85),Z2188,Z3519,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1338 u122 122),(R Z2646 u123 123),Z3833⟩,⟨Z618,(R u32 Z1608 32),(R (R Z2881 u52 52) u64 64),Z4002⟩,⟨Z944,(R u37 Z1961 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4136 u48 48)⟩,⟨(R u85 Z1110 85),Z2276,Z3591,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,Z2415,Z3666⟩,⟨(R Z400 u80 80),Z1424,(R u101 (R u85 Z2745 85) 101),(R (R Z3897 u8 8) u15 15)⟩,⟨Z763,(R u36 Z1774 36),(R u57 Z2926 57),Z4029⟩,⟨Z989,(R (R Z2035 u8 8) u48 48),Z3331,Z4159⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u96 96),(R u57 Z2490 57),Z3746⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1493 85),Z2794,(R Z3961 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3101 u122 122) u123 123),Z4055⟩,⟨Z1037,(R u121 Z2102 121),Z3491,Z1037⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1305,Z2613,Z3816⟩,⟨Z550,(R u78 Z1546 78),Z2829,Z3982⟩,⟨Z923,(R u37 Z1908 37),(R (R Z3181 u58 58) u64 64),Z4100⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3546,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1352,Z2678,Z3866⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1692 65) 101),Z2888,Z4007⟩,⟨Z956,(R u37 Z1972 37),Z3301,Z4141⟩,⟨Z1129,Z2299,Z3617,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R Z2325 u110 110),Z3635⟩,⟨Z331,Z1368,Z2688,Z3876⟩,⟨(R Z670 u69 69),(R u36 Z1724 36),Z2903,(R Z4012 u60 60)⟩,⟨Z969,(R u101 Z1987 101),(R (R Z3314 u96 96) u127 127),Z4146⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1197 32),(R Z2434 u127 127),Z3684⟩,⟨(R Z405 u80 80),(R (R Z1445 u76 76) u96 96),Z2766,(R Z3902 u8 8)⟩,⟨(R Z771 u80 80),Z1810,(R u121 Z2940 121),Z4037⟩,⟨(R (R Z1014 u28 28) u52 52),Z2052,Z3401,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u106 (R u78 Z503 78) 106),Z1507,Z2802,(R Z3968 u15 15)⟩,⟨Z894,(R u101 Z1889 101),(R u57 Z3111 57),Z4060⟩,⟨(R u21 Z1044 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3508,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1315,Z2627,Z3826⟩,⟨Z557,(R u63 (R u32 Z1562 32) 63),(R Z2856 u127 127),Z3990⟩,⟨Z929,(R u101 Z1932 101),Z3199,Z4128⟩,⟨(R u85 Z1103 85),(R Z2221 u123 123),Z3570,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1159 85),(R (R (R Z2355 u14 14) u42 42) u48 48),Z3654⟩,⟨Z336,Z1375,Z2700,Z3880⟩,⟨(R (R u78 Z718 78) u80 80),(R u106 Z1756 106),Z2908,Z4018⟩,⟨Z979,(R u101 Z1997 101),Z3319,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1215,(R Z2482 u110 110),Z3719⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2771,(R Z3910 u8 8)⟩,⟨(R Z775 u80 80),(R Z1814 u100 100),(R u121 Z2944 121),Z4043⟩,⟨Z1020,(R Z2060 u100 100),Z3433,Z1020⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1268 121),Z2583,Z3784⟩,⟨(R u12 Z515 12),Z1518,(R u63 Z2811 63),(R Z3974 u15 15)⟩,⟨Z899,(R u101 Z1895 101),(R u121 Z3137 121),Z4084⟩,⟨(R u85 Z1062 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3514,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1328,(R Z2642 u123 123),Z3830⟩,⟨(R u16 (R u12 Z570 12) 16),Z1596,Z2863,(R Z3999 u48 48)⟩,⟨Z936,(R u101 Z1941 101),(R (R Z3209 u110 110) u122 122),(R Z4133 u48 48)⟩,⟨(R u85 Z1107 85),Z2255,Z3577,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1169 85),Z2409,Z3661⟩,⟨Z383,(R Z1392 u123 123),(R u37 (R u21 Z2720 21) 37),Z3884⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z1765,(R u57 Z2923 57),Z4026⟩,⟨Z983,Z2011,Z3325,(R Z4156 u60 60)⟩⟩,⟨⟨Z87,Z1224,(R Z2486 u80 80),Z3733⟩,⟨Z459,(R u85 Z1487 85),Z2791,(R Z3914 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),Z3098,(R Z4047 u60 60)⟩,⟨Z1033,(R u121 (R u106 Z2093 106) 121),Z3447,Z1033⟩⟩,⟨⟨Z139,Z1282,(R Z2591 u122 122),Z3791⟩,⟨(R u12 Z522 12),(R u78 Z1543 78),(R u63 Z2815 63),(R (R Z3978 u15 15) u60 60)⟩,⟨Z920,Z1905,Z3158,Z4093⟩,⟨(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),Z3521,(R u85 Z1068 85)⟩⟩,⟨⟨Z285,(R Z1339 u122 122),Z2674,Z3841⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 (R u16 Z1609 16) 32),(R (R Z2884 u52 52) u64 64),Z4003⟩,⟨Z945,(R u37 Z1969 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4137 u48 48)⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3613,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2417,Z3668⟩,⟨(R Z401 u80 80),Z1429,(R u101 (R u85 Z2746 85) 101),(R Z3898 u8 8)⟩,⟨Z764,Z1782,(R u57 Z2927 57),Z4030⟩,⟨Z990,Z2045,Z3333,(R Z4162 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1232 u96 96),(R u121 Z2516 121),Z3747⟩,⟨(R u78 Z491 78),Z1496,Z2796,(R Z3962 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3102 u122 122) u123 123),(R Z4056 u48 48)⟩,⟨Z1038,(R u121 Z2106 121),Z3495,Z1038⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1310 u28 28) u58 58),(R (R Z2615 u52 52) u59 59),Z3817⟩,⟨Z551,(R Z1548 u96 96),Z2838,Z3983⟩,⟨Z924,(R u37 Z1910 37),(R Z3182 u64 64),(R Z4124 u48 48)⟩,⟨Z1076,Z2205,Z3563,Z1076⟩⟩,⟨⟨Z289,(R (R Z1363 u28 28) u59 59),Z2680,Z3868⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1698 65) 101),Z2894,Z4008⟩,⟨Z957,(R u37 Z1974 37),Z3302,Z4142⟩,⟨(R u21 Z1130 21),(R u101 Z2313 101),Z3618,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),(R (R Z2350 u42 42) u48 48),Z3641⟩,⟨Z333,Z1369,Z2691,Z3877⟩,⟨(R u78 Z703 78),(R u36 Z1728 36),Z2904,Z4013⟩,⟨Z970,(R u101 Z1988 101),(R (R Z3315 u96 96) u127 127),Z4148⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1200 32),Z2467,Z3689⟩,⟨Z406,(R (R Z1446 u76 76) u96 96),Z2767,(R Z3905 u8 8)⟩,⟨(R Z772 u80 80),Z1811,(R u121 Z2941 121),Z4040⟩,⟨(R (R Z1015 u28 28) u52 52),Z2053,Z3417,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨(R u106 (R u78 Z504 78) 106),(R u32 Z1511 32),Z2803,(R Z3971 u15 15)⟩,⟨Z896,(R u101 Z1890 101),(R u57 Z3112 57),Z4061⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3509,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,Z1317,Z2630,Z3827⟩,⟨Z558,(R u63 Z1566 63),(R Z2858 u127 127),Z3992⟩,⟨Z930,(R u101 Z1934 101),(R (R Z3205 u110 110) u122 122),Z4129⟩,⟨(R u85 Z1104 85),(R Z2222 u123 123),Z3572,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),Z2382,Z3656⟩,⟨Z344,(R Z1389 u123 123),(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1757,Z2909,Z4021⟩,⟨Z980,(R u101 Z1998 101),Z3321,Z4152⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R (R Z2483 u80 80) u110 110),Z3721⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),Z2776,(R Z3911 u8 8)⟩,⟨Z776,(R Z1815 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4044⟩,⟨Z1021,Z2064,Z3437,Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1271 121),Z2586,Z3786⟩,⟨(R u12 Z516 12),(R u78 Z1532 78),Z2812,(R Z3975 u15 15)⟩,⟨Z901,(R u101 Z1896 101),(R u121 Z3138 121),(R Z4086 u48 48)⟩,⟨(R u85 Z1064 85),Z2170,Z3515,(R u85 Z1064 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1336 u122 122),(R Z2644 u123 123),Z3831⟩,⟨(R u16 (R u12 Z576 12) 16),(R (R Z1601 u96 96) u127 127),Z2869,(R Z4000 u48 48)⟩,⟨Z941,(R Z1957 u110 110),(R (R Z3210 u110 110) u122 122),(R Z4134 u48 48)⟩,⟨(R u85 Z1108 85),(R u106 Z2261 106),Z3578,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2412,Z3663⟩,⟨Z389,(R Z1393 u123 123),(R u101 (R u85 Z2736 85) 101),Z3885⟩,⟨Z761,(R u36 Z1770 36),(R u57 Z2924 57),Z4027⟩,⟨Z984,(R u36 Z2017 36),Z3327,(R Z4157 u60 60)⟩⟩,⟨⟨Z88,Z1227,(R (R Z2487 u80 80) u110 110),Z3737⟩,⟨(R u12 Z462 12),(R u85 Z1488 85),Z2792,(R (R Z3915 u8 8) u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z4048⟩,⟨Z1035,(R u121 (R u106 Z2096 106) 121),Z3449,Z1035⟩⟩,⟨⟨Z141,Z1288,(R Z2592 u122 122),Z3792⟩,⟨Z528,Z1544,(R u63 Z2823 63),(R Z3979 u15 15)⟩,⟨Z921,(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z4096⟩,⟨(R u85 Z1069 85),(R (R Z2193 u44 44) u59 59),Z3524,(R u85 Z1069 85)⟩⟩,⟨⟨Z286,(R Z1340 u122 122),Z2675,Z3854⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 (R u16 Z1620 16) 32),(R (R Z2885 u52 52) u64 64),Z4004⟩,⟨Z946,(R u37 Z1970 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z4138 u48 48) u60 60)⟩,⟨(R u85 Z1112 85),(R u37 Z2281 37),Z3614,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),Z2421,Z3670⟩,⟨Z402,Z1435,Z2753,(R Z3899 u8 8)⟩,⟨Z765,Z1785,(R u57 Z2928 57),(R Z4031 u60 60)⟩,⟨(R Z1010 u28 28),Z2046,Z3337,Z4163⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2541,Z3756⟩,⟨(R u106 (R u78 Z492 78) 106),Z1500,Z2797,(R Z3963 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3104 u122 122),Z4057⟩,⟨Z1039,(R u106 Z2145 106),Z3500,Z1039⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1311 u28 28) u58 58),(R (R Z2616 u52 52) u59 59),Z3820⟩,⟨Z554,Z1553,Z2839,Z3984⟩,⟨Z925,(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z4125⟩,⟨(R u21 Z1077 21),(R Z2217 u123 123),Z3564,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1364 u28 28) u59 59),Z2682,Z3873⟩,⟨(R u78 Z648 78),(R u101 (R u65 Z1703 65) 101),Z2897,Z4009⟩,⟨Z962,Z1983,Z3304,Z4143⟩,⟨(R u21 Z1131 21),(R u101 Z2316 101),Z3619,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
