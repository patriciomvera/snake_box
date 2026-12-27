import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 136904298930329) (lf 3547567)) (node (lf 756688309946753158) (lf 4228358203) (lf 12986944728738600452128) (lf 3539315)) (node (lf 47832447000599) (lf 647239) (lf 2023635) (lf 16912449571)) (node (lf 99517413499013) (lf 6510223439) (lf 3547567) (lf 16913358972))) (node (node (lf 4630585349) (lf 401453) (lf 53332555767885) (lf 3359055)) (node (lf 13892968591) (lf 11658900734477227950124) (lf 15906709669) (lf 3506559)) (node (lf 14496768148) (lf 180325276221448) (lf 140754200477912) (lf 116560312827956)) (node (lf 96218610196615) (lf 6107603027) (lf 3490073) (lf 96218610196615))) (node (node (lf 2617319431) (lf 12282405043) (lf 139103322218709) (lf 3293533)) (node (lf 10403094675) (lf 4228309039) (lf 893035) (lf 10939990040)) (node (lf 120958896783508) (lf 1679437) (lf 1711436586065559612) (lf 14227767363)) (node (lf 1044928033423917192) (lf 12544200348022960848916) (lf 3506473) (lf 1044928033423917192))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 6376087639) (lf 3457383)) (node (lf 14295408787) (lf 680003) (lf 16040935598) (lf 12080930868)) (node (lf 417827) (lf 1695823) (lf 17249042656) (lf 14227955796)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3359031) (lf 4094042157)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 1117015867454554264) (lf 3375433)) (node (lf 95117487743109) (lf 12685107355) (lf 141302345490649) (lf 3219847)) (node (lf 10256777027746147745798) (lf 5839118407) (lf 2056371) (lf 11274838056)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 3244303) (lf 6641602578041397330052))) (node (node (lf 78582687194285503361908741) (lf 401425) (lf 105181121531399715726983244) (lf 3424597)) (node (lf 82209907429036952849072136) (lf 12685058221) (lf 129757943185572) (lf 10939924496)) (node (lf 155037179535378) (lf 876635) (lf 1024123) (lf 15772057652)) (node (lf 783718705347707014) (lf 14430150867) (lf 3244321) (lf 783718705347707014))) (node (node (lf 4764917767) (lf 12282388627) (lf 16980386013) (lf 3318163)) (node (lf 46730922074131) (lf 4228358193) (lf 1958123) (lf 10201096216)) (node (lf 14899429518) (lf 6241755205) (lf 1153060609606910172) (lf 15033172035)) (node (lf 483373) (lf 119311307415701) (lf 3244331) (lf 483373))) (node (node (lf 1677860873) (lf 1396149973036711958) (lf 15101321435) (lf 3309933)) (node (lf 14295441557) (lf 1728707) (lf 202317387923504) (lf 1597603)) (node (lf 1466531) (lf 5302181903) (lf 3195139) (lf 123159664394326)) (node (lf 7315365933) (lf 1108004270019068102) (lf 3506487) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 14967087323) (lf 3490121)) (node (lf 1171471) (lf 1548349) (lf 141302345441489) (lf 3441021)) (node (lf 13745439023113) (lf 113263053914246) (lf 1126035161941164210) (lf 123156577386536)) (node (lf 30239321546759) (lf 6510223377) (lf 3326229) (lf 30239321546759))) (node (node (lf 10000375941) (lf 97318457409680) (lf 12839492372788973043788) (lf 3359063)) (node (lf 936828446616682632) (lf 1135011022429913260) (lf 24025776198) (lf 13087408144)) (node (lf 14698111123) (lf 1794253) (lf 1007675) (lf 13087719478)) (node (lf 1333088032240467976) (lf 14430134419) (lf 3227941) (lf 1333088032240467976))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 16980353229) (lf 3440993)) (node (lf 46732801155093) (lf 175926021685296) (lf 8389501005) (lf 123155503644696)) (node (lf 2214797329) (lf 14832771277) (lf 1153060608667254972) (lf 1597547)) (node (lf 1417379) (lf 990909030104334484) (lf 3457327) (lf 1417379))) (node (node (lf 84122371432583) (lf 135802505322663) (lf 14967070935) (lf 3408241)) (node (lf 14295408773) (lf 5167947781) (lf 1007699) (lf 14362632278)) (node (lf 29139809902597) (lf 14027448463) (lf 3293443) (lf 138552827412566)) (node (lf 12684992677) (lf 136903762043093) (lf 3277117) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 1810525) (lf 3244363)) (node (lf 11745239183) (lf 4094074925) (lf 1153045214564909264) (lf 3383707)) (node (lf 1261025489527668744) (lf 180325276237892) (lf 141303956300009) (lf 138549740404776)) (node (lf 3691372583) (lf 1008921229322190992) (lf 3375385) (lf 3691372583))) (node (node (lf 13221798021) (lf 3557187603) (lf 139103053766869) (lf 3490135)) (node (lf 1204243) (lf 4228309039) (lf 24025546790) (lf 15771762704)) (node (lf 12684796045) (lf 1925327) (lf 2072701) (lf 12214689846)) (node (lf 128104447402121) (lf 51132995510293) (lf 3375401) (lf 128104447402121))) (node (node (lf 1122313) (lf 103366241173668) (lf 6510338139) (lf 3539297)) (node (lf 10182981059645083369476) (lf 175925887369248) (lf 16980484269) (lf 138548666662936)) (node (lf 1297089471455625232) (lf 13758931085) (lf 25636356158) (lf 16912449603)) (node (lf 1925307) (lf 52232641372183) (lf 3424565) (lf 1925307))) (node (node (lf 92918464454789) (lf 135252212596902) (lf 53332690051105) (lf 3506545)) (node (lf 30238247673875) (lf 14295801989) (lf 679987) (lf 1335403)) (node (lf 95119098552453) (lf 8781650092566125265038) (lf 3416479) (lf 138553498501216)) (node (lf 15906218125) (lf 136903762043033) (lf 3440961) (lf 15906218125))))) (node (node (node (node (lf 155653) (lf 3154436111) (lf 1117015867454570708) (lf 3178821)) (node (lf 756688309946753156) (lf 4094124083) (lf 1585320401457250336) (lf 3252619)) (node (lf 47832446984211) (lf 712775) (lf 2023603) (lf 16912769148)) (node (lf 12148121765) (lf 6510223437) (lf 3383707) (lf 16913465468))) (node (node (lf 2483200005) (lf 3288670225) (lf 68725987057749) (lf 3457359)) (node (lf 927837190414786694) (lf 12685107381) (lf 15637979301) (lf 3539327)) (node (lf 118757524668552) (lf 745549) (lf 136905708339416) (lf 117659824472116)) (node (lf 100616656707719) (lf 5704933395) (lf 3522841) (lf 100616656707719))) (node (node (lf 4764803079) (lf 12550840499) (lf 15101305045) (lf 3342685)) (node (lf 945853788618653843) (lf 12819325111) (lf 876643) (lf 92369177608216)) (node (lf 120958896783500) (lf 5436448837) (lf 1711436585126035516) (lf 14228676692)) (node (lf 1044931881915957384) (lf 1531274456545656852) (lf 3522857) (lf 1044931881915957384))) (node (node (lf 1677795333) (lf 1499191) (lf 6376054863) (lf 3506535)) (node (lf 117110136283283) (lf 811075) (lf 7315529777) (lf 12214255651)) (node (lf 811043) (lf 5436465223) (lf 17249009888) (lf 15772319828)) (node (lf 7315267629) (lf 9076798002144061571270) (lf 3408183) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 1794139) (lf 3408201)) (node (lf 11611021453) (lf 12819325083) (lf 123709890961617) (lf 3375485)) (node (lf 10256777044238822162438) (lf 5839052807) (lf 1859795) (lf 13087604776)) (node (lf 1368103) (lf 794705) (lf 3522833) (lf 1368103))) (node (node (lf 10000343173) (lf 97318524493969) (lf 12839366271999406669900) (lf 3473749)) (node (lf 114908697059469) (lf 139100905971885) (lf 127558517031076) (lf 92368640737296)) (node (lf 1269907) (lf 12175328519692063703106) (lf 8389615707) (lf 16644472884)) (node (lf 819750800901554310) (lf 14698586323) (lf 3293473) (lf 819750800901554310))) (node (node (lf 4765048839) (lf 12550824083) (lf 139103053717709) (lf 3342687)) (node (lf 46732801122323) (lf 4228358177) (lf 1925347) (lf 13087473688)) (node (lf 14899724442) (lf 7315497029) (lf 1153060609606910140) (lf 15033983072)) (node (lf 876603) (lf 990910679573217476) (lf 3260715) (lf 876603))) (node (node (lf 2751602697) (lf 1396146124410372118) (lf 123710025162959) (lf 3342701)) (node (lf 99516071190661) (lf 1859779) (lf 24696717360) (lf 14227767331)) (node (lf 1859747) (lf 12322848423588720590862) (lf 3227907) (lf 14362173526)) (node (lf 11879686309) (lf 1108007568621101254) (lf 3522871) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 14832853203) (lf 3539273)) (node (lf 1215997189231337478) (lf 4094124085) (lf 1013431976714764496) (lf 3473789)) (node (lf 1261025489527685140) (lf 5436399685) (lf 16712130775) (lf 11275165736)) (node (lf 3691323431) (lf 123709085573265) (lf 3211543) (lf 3691323431))) (node (node (lf 11074117765) (lf 1466419) (lf 12839492374438441812044) (lf 3408215)) (node (lf 936845489248256140) (lf 1564735) (lf 24025776166) (lf 116557896908816)) (node (lf 14698373275) (lf 1925325) (lf 16980599003) (lf 116560447045686)) (node (lf 1333091880732508168) (lf 14698569875) (lf 3309861) (lf 1333091880732508168))) (node (node (lf 13355835527) (lf 1387141674136125460) (lf 9298167940976811344076) (lf 3473761)) (node (lf 46732801122309) (lf 175926021685280) (lf 8389500973) (lf 10201423896)) (node (lf 53328528744465) (lf 15906513101) (lf 25636585566) (lf 1925315)) (node (lf 1433763) (lf 990910679573102740) (lf 3309875) (lf 1433763))) (node (node (lf 92918464454791) (lf 104465887019174) (lf 14967038159) (lf 3441009)) (node (lf 14295670933) (lf 5704818693) (lf 1007667) (lf 15033172003)) (node (lf 10773096719422698307588) (lf 14966972615) (lf 3318163) (lf 15033262176)) (node (lf 15906218149) (lf 119311441764505) (lf 3350935) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 53332555817045) (lf 3260747)) (node (lf 13892722831) (lf 8389107765) (lf 1153045214430691536) (lf 3408255)) (node (lf 119307280490633) (lf 1477224662940811272) (lf 141303956185305) (lf 100067638165556)) (node (lf 3691307015) (lf 114912791199888) (lf 3408153) (lf 3691307015))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 14832853205) (lf 3539287)) (node (lf 1543675923) (lf 516151) (lf 16712016041) (lf 16644177936)) (node (lf 14832607381) (lf 1794243) (lf 68726792364093) (lf 15772074038)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 3408169) (lf 792726454291169416))) (node (node (lf 22541666164743) (lf 103366241173652) (lf 53332690001999) (lf 3359079)) (node (lf 10268876947) (lf 1597507) (lf 15906480301) (lf 11274616867)) (node (lf 1335331) (lf 14832738445) (lf 210014908956734) (lf 16913031292)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 3473717) (lf 1053944579064430754))) (node (node (lf 92919001325701) (lf 135252682399910) (lf 53332689952801) (lf 3539313)) (node (lf 47830433718291) (lf 954875284410613892) (lf 1666398938913718322) (lf 1925283)) (node (lf 11611218085) (lf 1712209) (lf 3449251) (lf 2031723)) (node (lf 8707709976289488437388) (lf 136904298930389) (lf 3473729) (lf 8707709976289488437388))))) (node (node (node (node (lf 155655) (lf 4228243471) (lf 1008925627905638552) (lf 3227973)) (node (lf 1207006484530069517) (lf 94905178124558541550665754) (lf 1585320401323032608) (lf 3449251)) (node (lf 47832446984199) (lf 5839052807) (lf 2056419) (lf 98967321215016)) (node (lf 11611185285) (lf 663629) (lf 3211529) (lf 11611185285))) (node (node (lf 4630683653) (lf 401449) (lf 68725987057741) (lf 3375445)) (node (lf 26940249612297) (lf 139100906021045) (lf 15906414757) (lf 83572547584016)) (node (lf 14496768136) (lf 876621) (lf 140754200363224) (lf 123157382692916)) (node (lf 100617059360903) (lf 6107619411) (lf 3326235) (lf 100617059360903))) (node (node (lf 1543626759) (lf 12148170899) (lf 139103322218701) (lf 3211615)) (node (lf 1220629) (lf 12819292335) (lf 1007723) (lf 98966247473176)) (node (lf 120958896734348) (lf 6241787981) (lf 141304224653533) (lf 14362001475)) (node (lf 1044931881915941000) (lf 117112149942421) (lf 3162411) (lf 1044931881915941000))) (node (node (lf 2751537157) (lf 34638307581975) (lf 12913153249393756520526) (lf 3539303)) (node (lf 10268876933) (lf 1614019) (lf 24696946768) (lf 12215148598)) (node (lf 1351843) (lf 6376005711) (lf 3162371) (lf 16644735060)) (node (lf 4094009381) (lf 999917878962176198) (lf 3424567) (lf 4094009381)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 6376104027) (lf 3424585)) (node (lf 13758505101) (lf 16845889723) (lf 141302345474265) (lf 3391869)) (node (lf 1253401) (lf 118211393151111) (lf 1859763) (lf 116559507521576)) (node (lf 30239724216359) (lf 6510223377) (lf 3178773) (lf 30239724216359))) (node (node (lf 11074084997) (lf 97318390276241) (lf 12839492374438441861204) (lf 3490133)) (node (lf 114908697059465) (lf 16980091061) (lf 129757540286628) (lf 98965710602256)) (node (lf 1532059) (lf 1695949) (lf 8389615675) (lf 138550545711156)) (node (lf 1384489) (lf 14295916691) (lf 3326241) (lf 1384489))) (node (node (lf 11208302727) (lf 1482805) (lf 14832804045) (lf 3375457)) (node (lf 29138736029701) (lf 4228259873) (lf 2056427) (lf 116558433779736)) (node (lf 122058542629006) (lf 7315628109) (lf 1153060609606779068) (lf 876611)) (node (lf 10994736881380318609442) (lf 990910679573217428) (lf 3309867) (lf 10994736881380318609442))) (node (node (lf 2751668233) (lf 1396149973036613654) (lf 15101321431) (lf 3285391)) (node (lf 117110136316053) (lf 1613893) (lf 202317387923504) (lf 14228414548)) (node (lf 1351717) (lf 14027448519) (lf 3252619) (lf 15772336214)) (node (lf 12685025453) (lf 1108007568553951430) (lf 3391803) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 14832853147) (lf 3162443)) (node (lf 9731956871) (lf 8389107771) (lf 1153045214564942040) (lf 3539325)) (node (lf 1261021641035644936) (lf 4765294601) (lf 16712130743) (lf 15771959336)) (node (lf 2751782919) (lf 123709085556881) (lf 3277079) (lf 2751782919))) (node (node (lf 11074183301) (lf 3691421747) (lf 123709890978005) (lf 3424599)) (node (lf 936845489248256136) (lf 4228341815) (lf 196819158614054) (lf 117657408552976)) (node (lf 10403094669) (lf 1695939) (lf 16980598971) (lf 117659958689846)) (node (lf 1333091880732491784) (lf 8043744303020015894674) (lf 3326245) (lf 1333091880732491784))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 1826911) (lf 3490145)) (node (lf 10182836929063844724740) (lf 1441185969645944864) (lf 13429788191944845393964) (lf 15771828248)) (node (lf 6509830169) (lf 14832738501) (lf 25636585534) (lf 2031683)) (node (lf 1925295) (lf 1761367) (lf 3375413) (lf 1925295))) (node (node (lf 92919001325703) (lf 1107989974220161190) (lf 1008928926708973774) (lf 3457393)) (node (lf 117110136283269) (lf 11953868503918561476612) (lf 811091) (lf 15033720928)) (node (lf 10773132750418740527108) (lf 13893165199) (lf 3326211) (lf 15772418144)) (node (lf 12684992653) (lf 136904298930391) (lf 3375425) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 401455) (lf 68725987057755) (lf 3293515)) (node (lf 11745222791) (lf 8389107757) (lf 1859683) (lf 3441023)) (node (lf 10268868744) (lf 180324605132808) (lf 1153058410315186392) (lf 12080144436)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3424537) (lf 88858040197222780681601030))) (node (node (lf 1105927) (lf 3691405331) (lf 16980353243) (lf 3178845)) (node (lf 1812127763) (lf 516143) (lf 16644907176) (lf 138548129792016)) (node (lf 103364428988556) (lf 1925339) (lf 1711436586065690716) (lf 16644489270)) (node (lf 1044931881915957412) (lf 1531274456545771540) (lf 3424553) (lf 1044931881915957412))) (node (node (lf 1677795335) (lf 99517749035156) (lf 6510338135) (lf 3408231)) (node (lf 99516071190675) (lf 565315) (lf 139104127393965) (lf 11275624488)) (node (lf 303139) (lf 15906480269) (lf 141304224751841) (lf 117661971955796)) (node (lf 1417261) (lf 1540282755446358038) (lf 3506485) (lf 1417261))) (node (node (lf 92919001391241) (lf 1107989974220161190) (lf 1585320401457348688) (lf 3359091)) (node (lf 30238247673863) (lf 1630279) (lf 2056439) (lf 2031651)) (node (lf 12148088997) (lf 6510223439) (lf 3514795) (lf 2031851)) (node (lf 1433647) (lf 123709622493337) (lf 3506497) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 11142112670088899641358) (lf 1117012018962530456) (lf 3342661)) (node (lf 9731940485) (lf 12819341499) (lf 123710025179345) (lf 3187075)) (node (lf 10256632912558071889926) (lf 581639) (lf 2056403) (lf 100066832859176)) (node (lf 12148056197) (lf 5436448785) (lf 3293453) (lf 12148056197))) (node (node (lf 4630814725) (lf 3288670225) (lf 68725718556749) (lf 3391829)) (node (lf 44533509398537) (lf 16980091067) (lf 129757943185604) (lf 9663963152)) (node (lf 118757524668552) (lf 876623) (lf 2056315) (lf 12080472116)) (node (lf 819750800968704162) (lf 5839151123) (lf 3211553) (lf 819750800968704162))) (node (node (lf 2617434119) (lf 12550856883) (lf 15101305037) (lf 3277151)) (node (lf 29138736029715) (lf 105015844192430) (lf 1941739) (lf 100065759117336)) (node (lf 12751945870) (lf 7315529805) (lf 141304224653501) (lf 14362894422)) (node (lf 385069) (lf 121510599237829) (lf 3195179) (lf 385069))) (node (node (lf 22541666230281) (lf 1396149973036711974) (lf 123710025195735) (lf 3178861)) (node (lf 12147957909) (lf 1630403) (lf 24696946736) (lf 1335363)) (node (lf 1368227) (lf 6375989319) (lf 3187075) (lf 138552693194836)) (node (lf 7315234853) (lf 1108007568621101266) (lf 3473719) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 6376087635) (lf 3457353)) (node (lf 11610988677) (lf 9224227824150620029082) (lf 141302345474257) (lf 3416479)) (node (lf 18143619768341) (lf 117661570228418) (lf 1728691) (lf 117659019165736)) (node (lf 3154452519) (lf 663569) (lf 3277077) (lf 3154452519))) (node (node (lf 13221568645) (lf 97318457409704) (lf 12839492374438441861196) (lf 3539285)) (node (lf 792713258540826760) (lf 16980091053) (lf 129757942939812) (lf 100065222246416)) (node (lf 1794203) (lf 1679555) (lf 1007707) (lf 12214362166)) (node (lf 1333091880732508196) (lf 14698602707) (lf 3178789) (lf 1333091880732508196))) (node (node (lf 13355786375) (lf 33538661720085) (lf 16980353237) (lf 3408225)) (node (lf 46730922074117) (lf 4094042145) (lf 1941613) (lf 117657945423896)) (node (lf 14899724430) (lf 14027432133) (lf 1139548160517701820) (lf 1925187)) (node (lf 1433773) (lf 972894631594852500) (lf 3326251) (lf 1433773))) (node (node (lf 79790579942186610048679940) (lf 11437260579116744491030) (lf 15101321423) (lf 3375473)) (node (lf 12147925125) (lf 5704884293) (lf 1007715) (lf 14362001443)) (node (lf 29140078370853) (lf 14966989007) (lf 3260675) (lf 16644751446)) (node (lf 15906250925) (lf 123709622509781) (lf 3244349) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 1450033) (lf 9224371956933029675162) (lf 3195211)) (node (lf 113809185431687) (lf 68723570860085) (lf 1153045214564942032) (lf 3359103)) (node (lf 1261025489527685128) (lf 5436383241) (lf 16577650871) (lf 16644374568)) (node (lf 30239724199943) (lf 123159329751244) (lf 3293463) (lf 30239724199943))) (node (node (lf 13221666949) (lf 3959857203) (lf 15101305051) (lf 3473751)) (node (lf 936845489248239752) (lf 516155) (lf 196819158614054) (lf 123154966773776)) (node (lf 12684845205) (lf 1794255) (lf 1135045110511911098) (lf 123157516910646)) (node (lf 97318121824393) (lf 1744981) (lf 3227943) (lf 97318121824393))) (node (node (lf 891803995215036551) (lf 1387141674136010772) (lf 53332690034775) (lf 3514795)) (node (lf 10182981044251920580612) (lf 175926021586976) (lf 16980484301) (lf 16644243480)) (node (lf 6509830161) (lf 15906480325) (lf 210014908956734) (lf 2031811)) (node (lf 1532067) (lf 52232641470535) (lf 3391797) (lf 1532067))) (node (node (lf 84122371432581) (lf 135252682399922) (lf 1843297) (lf 3482023)) (node (lf 7822230218758660702340) (lf 14295867589) (lf 811059) (lf 1925155)) (node (lf 99517413531813) (lf 14966972559) (lf 3350935) (lf 16644833376)) (node (lf 15906349229) (lf 123709622509721) (lf 3408193) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 3288703017) (lf 68725718605909) (lf 3342667)) (node (lf 13892706439) (lf 68723570810925) (lf 15906709701) (lf 3473791)) (node (lf 118757524668552) (lf 180325276237832) (lf 140754200477928) (lf 13087703092)) (node (lf 100617059377319) (lf 5839167571) (lf 3473689) (lf 100617059377319))) (node (node (lf 1543577607) (lf 92484965266054652776169490) (lf 123709890928845) (lf 3277149)) (node (lf 5570224147) (lf 4228341815) (lf 1925227) (lf 10200834072)) (node (lf 120956615032972) (lf 1053962173398220994) (lf 1711436586065690684) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3457321) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 846776247694688404) (lf 6510338127) (lf 3424615)) (node (lf 12147925139) (lf 581699) (lf 1135037413930401964) (lf 12080021539)) (node (lf 319523) (lf 8707854109071898083468) (lf 17249042680) (lf 123159530176596)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3522869) (lf 3288703013))) (node (node (lf 756688309476966532) (lf 1531963) (lf 1585320401457348640) (lf 3391859)) (node (lf 47830433718279) (lf 5839118407) (lf 2023651) (lf 2031779)) (node (lf 11342749829) (lf 663631) (lf 3522821) (lf 16912449643)) (node (lf 3288719399) (lf 136903762026649) (lf 3522881) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf6a3c2c30307b5 0x153a3c3c30908b6 0x140c13d4789889e 0x1a14328427384e6) (w 0xaa4130427b8b3a 0x9da0c0c0ef0302 0x14a42ab478b8482 0x1e3e1cf83dc8f1b)) (q (w 0x1e4629e84f10775 0xf823c9c4f10aad 0x45c2cc85830c62 0x1e5e06882528f2b) (w 0x1a643184799846a 0x17823cec6090f37 0x1a3c346479f8d32 0x99a3d1c64f0f43))) (q (q (w 0x5cc0e682c1031a 0x159c2b685af0b92 0x1e9600385650ad6 0x16623d3c1010225) (w 0x13cc13447a98f36 0x15f434e85e90aae 0x1eae31a86390af6 0x1eb62378469067d)) (q (w 0xf323d7c4f907b9 0x92416347b18a0e 0xe7c1de424b8496 0x1ed634c86968f67) (w 0x14041f547b78d16 0x1e8433843e587ca 0x1ee6272853d07d7 0x18923ddc0ed0799)))) (q (q (q (w 0x1efe31887bd8d32 0x185a3e0c68f0bed 0x1a6432646178d12 0x120c3e2c6970f87) (w 0x160c33e84fa8f8f 0x1f2634285d88cfb 0x1f2e33086770c6d 0x193c3e6c68f0c4d)) (q (w 0x1f0e3e186308f9f 0x195c32a47d187b6 0x120c3e9c5fd0cab 0x1f5e3e085d68fab) (w 0x1f662bc85d704a9 0xf9a3edc6850c51 0x13c42a947dd88da 0xaec2ab47df87b6))) (q (q (w 0x1f8e34c85f48fc3 0x17d2083c593020d 0xb5c13385938f3e 0x1f9e281825a8fcb) (w 0x80e102820304cd 0x952102c5e104cd 0x13cc2a947e9846a 0x1fb634c866e8fd7)) (q (w 0x15cc2cb47ef8cb6 0x165e284854a8ae7 0xcac2e686490c39 0x144c29047f1839a) (w 0x1fd628a85208fe7 0x1f7a3fbc24504b5 0x15dc2e7436986d2 0xea41e645cf839a))))) (q (q (q (q (w 0x1e4e3c983da8fbf 0x15323fcc1a304e5 0x14d40ed47fb855a 0x39c07487208ffb) (w 0x200622783cc8fff 0x175a401c1eb03b5 0x1d5c00c48058d1e 0x195c2ee47578dfe)) (q (w 0xefc12a88078c5a 0x1f3c2424809846a 0x2036156825a9017 0x1a5a407c19f04e5) (w 0x202c1e147e38fc6 0x204632b862c9017 0x702409c50f07d1 0xf9240ac16502ce))) (q (q (w 0x1a6432d481788da 0x206e29785569033 0x2076280850f04f1 0xefa40fc23304f1) (w 0x17340e6482189f2 0x1fb63f686968b9b 0x105a411c4490ff5 0x1552098c3b30262)) (q (w 0x145c13c43b38fc6 0x59c0b486e5104b 0x2036120880c904f 0x1a42414c59305a5) (w 0x20ae2a087c98f92 0x1e7c345482d84ae 0x14a415d854104ce 0x20c615d8266905f)))) (q (q (q (w 0x20a615d882904cd 0x16ea3e0c7c10d19 0x17e2419c5d70d1e 0x137a41ac5bd0d0a) (w 0x13e4129483786ae 0x1a7431c87929073 0x17942f4857b0afa 0x1e4e15d845d04ce)) (q (w 0x1a7441dc6850c69 0x1f8441fc3db107b 0x11743c984f309f2 0x2106342860c8f27) (w 0x211618f88438ca2 0x1a142f248478906 0x99c424c69d0bcb 0x1a0c2b5484b8aae))) (q (q (w 0x213e00385c9109b 0x137a428c2ed094d 0x7ce25384ab03e6 0x16f2155c2ab03b5) (w 0x214e33985bd8d0a 0x1862152c2a50555 0xaae1958007109a 0x1502426c6550905)) (q (w 0x215624287a38f46 0x186242bc23504a1 0x90412e48598d06 0x217622e83da90b7) (w 0x217e313868f0c15 0x812430c1ef0951 0xaec3f242058b06 0x4bc21e84168fcb)))))) (q (q (q (q (q (w 0x219626b84a890c7 0x2c2433c23504cd 0xabc0ed4869811a 0x5f425442a7854e) (w 0x21b63e2855690d7 0x53c0a4828b058d 0x15d62bb85748517 0x71425581ef106d)) (q (w 0x76a2bbc17d0952 0x97412d82c303e2 0x11f241bc2410f16 0x1a2a437c6a10caa) (w 0x195c31c48718f36 0x1fda43ac5e910e7 0x91c0ed47f781be 0x21e6077880c90ef))) (q (q (w 0x11fc2a082cb0f19 0x15ec326868b0d3a 0xf6c31886350b06 0x18c62118529073e) (w 0x150231ac2bb10cd 0xe2c241487b8a52 0x11fc3e982d290fb 0x1f463e8847e90ff)) (q (w 0xb4a440c39f07b5 0x221612988838fae 0x11fa443c38b0909 0x1f0c23f47a38f46) (w 0x222e3e0853e9113 0x14fa446c87504d5 0x195c308488f89a6 0x168a449c5c11123)))) (q (q (q (w 0x225608c85a38b02 0xef23edc7db0d21 0x1a44316854109e2 0x17642ee857b0afa) (w 0x15b42b580068afb 0x15ec31483bc8ad7 0x94c34884f90adb 0x21722bdc57d0a82)) (q (w 0x4b40a545d98f7e 0x34414d857a8c53 0x225e1a5853c8c5b 0x170a44cc24104b1) (w 0x16042f545c38b02 0x155244dc2670bd7 0xe2c18f489d8566 0x50a450c06d113f))) (q (q (w 0x3443f448a3825a 0x177e2c085de8fd3 0x2262427c84f0399 0x15f412948a58306) (w 0xa6c068857d89e6 0x229e382862d8c5a 0x99a2e4c5c90399 0x13c429e48a989ee)) (q (w 0x22ae312868b077a 0xcaa456c06d0639 0xa8c0ed46198c32 0x1f042a148af8552) (w 0x22ce27885409163 0x15e4313868d0776 0x19d633b8674916b 0x121427688b78ca6))))) (q (q (q (q (w 0x22ee42183189173 0x22f62eb868f0b35 0x17fc27685810cf5 0x22fe0f8825a8b03) (w 0x183a460c0d104a9 0x230e2cf860f8cee 0x217c1df48c58232 0x20c427987e0918f)) (q (w 0x160e2c185e10d2e 0x153a464c0870289 0x231444f48cb89b2 0x9ec24248cd80da) (w 0x12a2468c119119f 0x13cc2ab48d389b2 0x235e3e6859a91ab 0x1a46cc4210775))) (q (q (w 0x17522b2c5670aca 0x19dc2df45678f36 0xf7a46dc59f0b7f 0x1174318488d911a) (w 0xef446b81128c63 0x5740b088c091bb 0x1676342859c91bf 0xe7c42e48e18bf2)) (q (w 0x334031811891c7 0x31420c83cc91cb 0x23a617c84aa91cf 0x45a475c4f907bd) (w 0x238408b48ed80da 0x23c6066811891df 0x502479c3f10a45 0x22c05948f58256)))) (q (q (q (w 0x94c279854091ef 0x15e62bc85d70d1a 0x1f0c24145d78c9e 0x45a47cc3e10d1b) (w 0xbe41e948c39186 0x23f6036811891f7 0x30a47fc45d0e1d 0x240e07089018256)) (q (w 0x94a44ac8950cb1 0xffc291490589e6 0x2d40468396920f 0x1f4c2424909815e) (w 0x242e1c588f88fa7 0x2c2486c3f90a45 0x1a642dc490f80ee 0x20022f0c5e11223))) (q (q (w 0x4bc0a04913875a 0x3060608148922b 0xf9a441c88304a1 0xa7c29f49178752) (w 0x185c322429f89a6 0x21c48746178656 0xa2614482b0921f 0x522051c2110145)) (q (w 0x88c16c49198256 0x9bc43a83de9237 0x24760c3825c84df 0x247e2a987ed09cd) (w 0x248616b859304d9 0x248e25583570951 0x124a492c8930639 0x1f6c1dd492786da))))))) (q (q (q (q (q (q (w 0x214c0d949298a86 0x24b61d483ce9257 0x1b40d988db0231 0x24c603681b2925f) (w 0x156e25884ef0ab5 0xf7c499c4f50961 0x152c2508258926b 0x149429084fd0a06)) (q (w 0x24e61c7831e926f 0x154c49dc7ed09d5 0x24fe342869c927b 0xef24a0c3fb0a41) (w 0x198a4a1c78f0f7e 0x1f2c1ef49458cae 0x251430849478972 0x19724a2c4b70c23))) (q (q (w 0x15413c49498d1e 0x253627a84b69297 0x19ca3cec79d0639 0x197c273894f8d0a) (w 0x9dc10781a892a3 0x1fc24a9c50f103a 0x134c15f82c108c2 0x15542a98365068e)) (q (w 0x19bc34e84eb09ce 0x196c32f86990d0a 0x255629481930972 0x12ca4abc66f09d5) (w 0x134092495192a2 0x1ecc3df83de92b3 0x9723dfc39f0606 0x256e0758127005a)))) (q (q (q (w 0x12da4aec5150a45 0x18e427b86570cc6 0x257e27784b08c73 0x9be1ef863904dd) (w 0x1a5a31cc93f0cbd 0x14a449e46978f7a 0x1c7c39487ac8f7b 0x198633b86608f5b)) (q (w 0x1252313c9490c4d 0x196a49ec467086e 0x128c1e7465b9222 0x49401581209223) (w 0x25260738260927f 0x96a306c94f0c19 0x25341ef494f8a12 0x258e224854c92c3))) (q (q (w 0x1e3a147c12d051d 0xfbc48b4965907a 0xac0168260922f 0x25a6096814092cf) (w 0x12e24b5c4cf0959 0x82c401496d8cb6 0x25be07683ce9007 0xfae29e83eb09d9)) (q (w 0x9724b8c50d04b1 0x15d400349738a1a 0xfae29483ea8aeb 0x9ba4bac06b0641) (w 0x2640a749778606 0x1e2c107827892f3 0x183418f497b8482 0x9724bec38f09d6))))) (q (q (q (q (w 0x231c18e48bf917e 0x2606159827292ff 0x18042ff49838316 0x9cc108814e8bff) (w 0xcc0a24985858a 0x261e0f5822e8067 0x251a41bc97b106d 0x14405749478606)) (q (w 0x18e42ac4989809a 0x197e342865e9317 0xf32342c38f0d49 0xe7c4a1498d8882) (w 0x263e29485549287 0x216619588590c09 0x28a4c8c5050959 0x59c0d340a380a2))) (q (q (w 0x14de2668536834f 0xc3a264c4c909c1 0xb9c188430f85ce 0xed617483b48623) (w 0x6aa17dc2e505f5 0x59c0d441ab82ce 0x137e26384de8353 0x1e2a0c4c1650311)) (q (w 0x145428f44e18a2a 0x23ce28988f29327 0x1352401c1651005 0x57c0ce44d58982) (w 0x8fe0b0823e833b 0x5ca17ac2dd05e9 0x5740ba417382ba 0x265628a827682eb)))) (q (q (q (w 0xda24a9c50112a5 0x5743d2436988c6 0x15c62b880068f4b 0x1a2b4c569000d) (w 0x15fc01440078ade 0x15be2e281cc8053 0x7322bfc5c70399 0x174410341cd8b96)) (q (w 0x8fe2e9823e840f 0xcaa142c5ed0509 0x186c19545c58c2a 0x172e30e832a8b8f) (w 0xdaa195c61f0655 0x188c1b545d18c42 0x174e33f84fa86d7 0x174227dc68109f5))) (q (q (w 0x1a3c14245d18d32 0x174e34785d2850b 0xdaa103c677040d 0x195c2d0436b8cee) (w 0x162e300858a8b43 0x15ba014c6010051 0x1a1c2e2456f8d0e 0x15a634485688b8b)) (q (w 0x16c22bfc6890afd 0x1a0c2db45b18d06 0x17b634186048b6f 0x732003c66d000d) (w 0x19b42e341cd8cda 0x161e32485868b8f 0x19022d5c6490b55 0x19242b846018c92)))))) (q (q (q (q (q (w 0x172e32485ca8ae3 0x16922dac5f30b69 0x17cc2c845a58be6 0x16b62f985ac8b23) (w 0x622f9c7530031 0xba400c4335866a 0xb96172801885d3 0x62302c7510031)) (q (w 0xb9c00c42db85b6 0xbae175801885cf 0x62197c32f0031 0x1c2c00c433b8676) (w 0x186e3a180188c2b 0x6230ec75b0031 0x1cc400c461f8e8e 0x188e36580188c43))) (q (q (w 0x62320c74b0031 0x1ac400c46498e3e 0x5e00b833e8033 0xcfa32bc6e9067d) (w 0x4c19f400d801a 0xcfe37d86568027 0x18122f9c6fb0be5 0x1b9c16d46058df2)) (q (w 0xbae0b582ea85b7 0x186a30ac6dd0c29 0x1c0c30e461b8dda 0x187e378861e8c3b) (w 0x188a310c6e50c41 0x1bd432046238d82 0x192637086488c83 0x15da00cc6a90031)))) (q (q (q (w 0x8dc42745778976 0x94c0b886578472 0x5c3ab466d84ae 0x19de3be800d0026) (w 0x1a8c33fc5eb04d1 0x1a0e10582308d03 0x221a343c7ab0f1d 0x84c057468982aa)) (q (w 0xd412c468f8416 0xe8c1d082aa8d33 0x1aa61c583208557 0x1ac608c88d70785) (w 0x94a365c45507d9 0x1b9640287cd1042 0x15442a681ef0ff9 0x15ee2be857a8dd3))) (q (q (w 0x15f628983f10a41 0x1bee0c78195109d 0x206a385c0f90ad5 0xe24195471f88b2) (w 0x2f409447318702 0x45c13281b2817b 0x1d0e11282d88253 0x6ba3a3c4c109cd)) (q (w 0x218a3a5c15f02ba 0x1d462998471075e 0x30a3a9c5a30cf5 0x37c09582450762) (w 0x170c2d181288eb7 0x1ff633d84ea8253 0x42e08580070b29 0x19a62e5866909a9))))) (q (q (q (q (w 0x116438f87c508fd 0x8f4134481b8836 0xeea410c0f9047b 0x116423f48638836) (w 0x7342f849978836 0x1c2c745f18542 0x266e07983cc9333 0x267623984710ced)) (q (w 0x13cc133499f87ce 0x268e26784e49343 0x1c2a4d2c3890909 0x108c242470b81fa) (w 0x26a6262853c934f 0x1552296c52d0a81 0x8040ff89a10402 0x26ae120825a9343))) (q (q (w 0x26a24d6c4f7096d 0x5740d849a98982 0x7842a149af82be 0x14b614a852c9363) (w 0x4624ccc99901b1 0x12c24d9c061019e 0x1b40d849b586ce 0x18fc0648430936f)) (q (w 0x26e630c85c70ad6 0x155a4ddc4c50aa5 0xea41e849bd8a62 0x2706036831e937f) (w 0xb4a4e1c45f0aa5 0x2ec4cc49c5856e 0x271e01181b09333 0x2fe06480bf0779)))) (q (q (q (w 0x6d24d8c1e31361 0x270a4e4c11911b6 0x3cc1e849cb89de 0xbf422a83e4939b) (w 0x27462988554939f 0x274e134823304b5 0x17324e2c2951389 0x187a4eac219043e)) (q (w 0x1db400b800d0026 0xb5c41a81b293af 0x276628b83e6906b 0x76a422c8450909) (w 0x238408c49db8586 0x114421e867693bb 0x278629a854e93bf 0x155a4f1c65b0365))) (q (q (w 0x64c0d849e58f6a 0x27a61ce83ba93cf 0xf924f5c2c10b99 0x21c05949ed85fa) (w 0x27c64ee82d693df 0x19924f9c5290f45 0x222c16949f58bd6 0x117c22c85ca9117)) (q (w 0x117c22c861893ef 0x218e1d0886293f3 0xf32102c2050b71 0x45a4fdc3a907e2) (w 0xb5a46dc1b311b6 0xe5a4fec5ff0252 0x108c23f49ff86da 0x46413d84829403)))))))) (q (q (q (q (q (q (q (w 0x2816211873e9407 0x281e2fa879f04d1 0xa7426988b105b1 0x28260c988349163) (w 0x209e131882712a5 0x1f3e23f87cf0779 0x155234cc69904b5 0xecc16b4a0b8f6a)) (q (w 0x1f142a94a0d8a52 0x154a508c47f141f 0x2340a24a138a52 0x285e04c80b2942b) (w 0x286607988af04b5 0x1e3250dc095015d 0x3cc12f4a1d8f8a 0x26d64da8482943f))) (q (q (w 0x288615c819904cd 0x15c4385819b04d5 0x12c2511c5cd0b92 0x26d64da8a2586c6) (w 0x289e16f82dd0631 0x14fa514c34f0ced 0xa3429b4a2b8536 0x144c1fc8520851b)) (q (w 0x1ee629487b88a6f 0x148248fc529123d 0x28be28a8a2d8aba 0x11041e94a318802) (w 0x28d633a84e49467 0x155251bc6a10ab1 0x14a425c8a399306 0xc0c4be4a3b8606)))) (q (q (q (w 0x28f6027831092fb 0x211a51fc4cf095d 0x1340914a418606 0x1f0c1ee412384f2) (w 0x13c43d147c388fe 0x291603b81269487 0xfa2523c79b0f09 0xbb44b54a49903a)) (q (w 0xf9c1b9831092d7 0x144c1d88a4b87d2 0x293e0388124949b 0x1852528c3010961) (w 0x22dc2424a5381ba 0x13fc2554a5589d6 0x25364a6878494af 0x143c2a784a507a1))) (q (q (w 0x185252cc25b0a12 0x28da52dc0db01ca 0x265251bc78510e6 0xc0c3184a5d858a) (w 0x39403b811c94bf 0x298e07a891c94c3 0x1852532c3a907d1 0xc0c1f04a6781be)) (q (w 0x29ae0c5827294d3 0x1742436c86d08fd 0x1ed43cd82ff06d2 0x17463e584b086d3) (w 0x13923e5c7cb096d 0x29be2a98a6d8fda 0x25f2538c0ef1239 0xfbc3ef4a7380d2))))) (q (q (q (q (w 0x1e6c40c893494eb 0x29de10481a8926b 0x154253cc609063d 0x1440a74a7b8882) (w 0x154a53fc27314fb 0x18e42aa4a81907a 0xaa615488a49507 0x299a542c39f128d)) (q (w 0xe943e14a6781de 0xb62543c41d08ae 0xef24d8c29d1362 0xf7a207c40d081e) (w 0x8d41294a898202 0x2a360aa81129517 0x1eaa547c4bb0381 0x1552548c45d0576))) (q (q (w 0xb8411a85d30d36 0x2a4e15d852905c6 0x2a5617082df1511 0x53a403c80704a5) (w 0x5f413040a18142 0x2a661bd8492952f 0xb6a493c46b124d 0x53a54dc017001a)) (q (w 0x11bc0504a9d86e2 0x19fe33f863a8143 0x289a54fc5df04a5 0xfe40904aa18716) (w 0x208e2ae88229547 0x1492552c3930931 0xdcc1f44aa78976 0x10040904aa987ce)))) (q (q (q (w 0x2ab61f883e69557 0x1f724b1c55d12c5 0x1f408e47dd87ea 0xf341aa83ce955f) (w 0x2ac60c3803a86ab 0xa6c503ca0705a5 0x2ad611182d69567 0x12c255bc5290fc1)) (q (w 0xb7c2aa8ab98c72 0x2ae42a94abb85c6 0x2af611a85d29573 0x2ab255fc30d07c9) (w 0x2432556c5130752 0x144c291490d8a26 0x2aee15d8aba9583 0x2b0e43282fb0955))) (q (q (w 0xb7417080d1077d 0x1d642948aba958b 0xb7c2584abb8aba 0x18dc3308ac785c6) (w 0x2a5620086c9152a 0x2b2633285eb1061 0x2172565c1930f25 0x2a82566c2e105be)) (q (w 0x2b3e56686370c1e 0x241a568c45d156d 0x3141294ad38976 0xacc048814e95ab) (w 0x2b5e18683ec8123 0xfcc400c0e91001 0x141c2a64ad98752 0x2b761d683cc95b7)))))) (q (q (q (q (q (w 0x2a6e3a780131535 0xefa56fc1f909bd 0x159c1294807900e 0x11bc2348a9a95c3) (w 0x111c55d849a9537 0x223e14e888e95c7 0x1d52572c4470925 0x9a2571c72f15c6)) (q (w 0x2ba611a8ae78576 0xe3c2754aeb8202 0x2a6c24c4aed8452 0x7dc26f4a9b95c6) (w 0x105e21b841695c7 0x1d543978abb1535 0x2aee1d783e69537 0x12c43318891144d))) (q (q (w 0xdec513c2e305be 0x21042fc4a9b9536 0xfd454a874495df 0x1cbe3aa8a9b0e5e) (w 0x1cbc3a4838b144d 0x2a5611284ea8e5f 0x942274c67509d1 0x39c0904a9b8536)) (q (w 0x2bce3e3855895e3 0x76a57ac0e913f5 0x1f7a57bc2a51196 0xf9a3efc0ed07e6) (w 0x6ca57cc3af08e2 0x92413c4afb8316 0x28c4567874895fb 0x1ed451d4acf8e5e)))) (q (q (q (w 0x1cbc3128a3b9032 0x2c06062812095ff 0xb8457f8b03877e 0x2b3e567875905ba) (w 0xdcc188804f0249 0x125a1b9c3e907ce 0x145c13e4aff86f6 0x2c1e1ff8520960b)) (q (w 0xf2a584c50f04ed 0x3b412e4b0b8882 0x1340278a48961b 0x14544834a498a2e) (w 0x2c460748120961f 0x1d02589c75507fe 0x1d242008b13159e 0x2b3a566cacd159f))) (q (q (w 0x2b3431b860f1542 0x20744ac89529543 0xfe429184bb06e6 0x14543738aa10e8a) (w 0x37412e43738e5e 0xdcc3aa4aa182fa 0x2b360be885a86e7 0xb4a567c3c90955)) (q (w 0x5c30d4b138536 0x2c563b18013001a 0x9ac15a80bb109d 0x212a427c2671442) (w 0x14a4414882f08f2 0x90c12c48298576 0x1034195482f82fa 0xfec28e484b869a))))) (q (q (q (q (w 0x2c6601c8188962f 0x284621185291421 0x27860ed82a713c1 0x2c6e06580d30ae9) (w 0x3400980170c45 0xb0c57b4b1d8daa 0x1ebc1344af7858a 0x2c7e3cd879f0202)) (q (w 0x7dc590c28703b5 0x94a591c54d0a92 0x100c09046578cae 0x2c9e1fb83e4964b) (w 0x2ca641885e10e95 0x89425b865b0e95 0x2cae0b1815f0606 0x1e4e0af83030f25))) (q (q (w 0x1bac439839f1511 0x10041fd85e90d7e 0x1e4c37988310606 0x1e123c9c16102be) (w 0x2a6a596c39f08ba 0x193254dc15d02c2 0x2cbe1cf845d148e 0x26bc598c8930641)) (q (w 0x1a9c02c8aaf0db6 0x120c1dc8157023a 0xe2c22e8b2f08fa 0xfe41ff86ef0dd6) (w 0x89459446a7818a 0x1a9e3538b00935f 0x3143538aab0de5 0x2c0620081268d4f)))) (q (q (q (w 0x21124edc18313b5 0x56c4574b298716 0x2cbe28a897b0dee 0x27c6033822313e1) (w 0x96437b815b13b5 0x14544bd8241165e 0xc0c25b415b89c2 0x206437bc16302be)) (q (w 0x25be1ff896e93b7 0x26de0ae815f136d 0x4620adc15b0df9 0x29240924b2f80ce) (w 0x2cd62ae85369667 0x97259bc2250e95 0x12ec28f4b398a1e 0x2cde59b86da9677))) (q (q (w 0x20c42f386610965 0x1b8c0b1816102be 0x57c4d7415b82b6 0x262c25949af82c2) (w 0x214e42984ea9317 0x148a59ec38b09d5 0xd5c17d4b3f8976 0x2d0e22a85529683)) (q (w 0x174a5a2c2bb0aa9 0x2d1e0b18161073e 0x154a5a4c9db0b71 0x12ca5a5c52908ba) (w 0x1eca5a6c16302be 0xe342424b4f8846 0x2d4e03a811c96a3 0x11742a9838b10dd))))))) (q (q (q (q (q (q (w 0xf3420c84430de6 0x2d5e507847c96ab 0x11745ab853b14dd 0x2d541fd86f30716) (w 0x57412a8251018a 0x1b7c2e9839d100a 0x58e0b0816302b6 0x14ee0ad8a9b0dbd)) (q (w 0x58e37581630df9 0x26da29dc8050a75 0x14a40b145d38b7e 0x1bde32e86f682c7) (w 0x14a45a3416382c6 0x14920b1c6f702c6 0x2cac36d46f78802 0x100e201811e94df))) (q (q (w 0x14924d2c4211349 0x26bc36d84bb0f26 0x145459d47938dfa 0x1e4c3718a6f135f) (w 0x1a9c35f47938dfa 0x5740b088df04aa 0x257246fc15b0dbe 0x291c2ea4a6f880a)) (q (w 0x11741cf88df1537 0x1bf43c9855d0de6 0x18d23c9c1630e02 0x31412b85d50f3e) (w 0x15341e686e30522 0x2c5c27e85010a2a 0x57c2ae83fb0882 0x1bac0ad86df02ba)))) (q (q (q (w 0x58e0b187010f26 0xe2c24189db0c99 0x58c379815508ba 0x20c43ec85e282c7) (w 0x1b7c0ae816102be 0x2c3c371415f82b6 0x58c35f86a702be 0x57e25d87930dd6)) (q (w 0x8943a587d90b75 0x584353815f0db6 0x58e0ad86df02ba 0x57c36d8b49136d) (w 0x126a0afc1630d7e 0x91c147416386de 0x57e0af86fc851f 0xe2c0368b31136d))) (q (q (w 0xf3417684430de6 0xfc41d480c5079e 0x58412a815f0dde 0x56e0ad86df02ba) (w 0x176a0aec8191699 0x1bba0adc15b0ba6 0x1b6c25d815f11e6 0xea4400415b82b6)) (q (w 0x1afc0af86ef07e2 0x12ec59b416182b6 0x584380853b0b76 0x144c0ad86bf120e) (w 0x15ea0adc15f0dde 0x5742ea415f8846 0x56c46f86ea82bb 0x11442a4415b82ba))))) (q (q (q (q (w 0x58601c82fa82bb 0x1bf229dc9ed096d 0xdcc364415b82b6 0xd761ae8ade86e7) (w 0x1f722e9cac506e5 0x145c53246a78a26 0x1b26260884a8d7f 0x19a236dc00f1499)) (q (w 0x5444f846698982 0x1b8e11088b08dbf 0x20a1b4c46306d1 0x2a82040c0810012) (w 0x117451b4083848a 0xda61bf83688dd7 0x1bbe20d84210655 0x1e3a102c205035d))) (q (q (w 0x1bf608186f39502 0x1e340f4828113d5 0x1e8435089a90a7a 0x1e140ad863310e6) (w 0x98c39781050ae2 0xe7c37e86f302b6 0x291c345854105e6 0x291c31246f3873e)) (q (w 0x1bce1cf86f30776 0x1bf6299843d0ff5 0xc0c08a87a91511 0xf7a380c10100da) (w 0xe9e18183a701f6 0x1e3a3a5c4070929 0x1efa3c9c1130f52 0x22a425947a98202)))) (q (q (q (w 0x12c23eec2010fb3 0x11c25c484b8606 0xcac2ba830507be 0x20643cd84f506d2) (w 0x1040ce48a982b6 0x237e18183de9163 0x1f3421388970775 0x163406a49b78f42)) (q (w 0x5d206ac15b0aca 0x3ac52249db8b5e 0x27c606e812093d7 0x20a611a829b1051) (w 0x3520b1c1630929 0x29360808103020a 0x13aa540c4490a9d 0xfbc58541ff83fe))) (q (q (w 0x13ac0f186689543 0x1f1c2a94ac589ca 0x2c3e14e854095bf 0x50410981f51641) (w 0x7d60a58149027e 0x9a413380470211 0x2c8602783e48427 0x154a49dc93b0ab1)) (q (w 0x1fc2595c52f08c2 0x2cc60ad846108c6 0x323cbc2370f2d 0xf4259bc3950726) (w 0xd1423f4b478a16 0x56c4aa4b498906 0x19b60ad866c92ab 0x159237dc15b0df5)))))) (q (q (q (q (q (w 0x56c003456582b6 0x15a60ad8568800f 0x15d2155c15b0555 0x56c2b5457582b6) (w 0x15c60ad85708ad7 0x173a2e6c15b0b99 0x56c2e445cf82b6 0x15be0ad856e8b93)) (q (w 0x7322bfc15b0afd 0x56c08541cd82b6 0x1fc60ad87f08217 0x17c24eac15b13a9) (w 0x56c4dc45f182b6 0x26660ad89989373 0x288a385c15b0e15 0x56c4274a2382b6))) (q (q (w 0x195e0ad8656909f 0x1fc20adc15b1635 0xa6c43d4b1b86fa 0x2d5625d895c969b) (w 0x2d6636b83f30edd 0x2d641f883ff0d9d 0x1d40d181c296b3 0x1d741fc86cc8387)) (q (w 0x36c072875696b7 0x2d7e2e3863e96bb 0x12da5b0c5710b99 0x2d645ad4b63860e) (w 0x2d961c686bc96b7 0x16ca5b3c15b0655 0x4925b4c1730ae2 0x16dc0ce4b6b80fa)))) (q (q (q (w 0x118c2ac419d8b92 0x2dbe1fa8a2c96db 0x1f3a49dc38b1275 0x4925b8c4570836) (w 0x4043c94b7380ea 0x34009864096eb 0xcaa5bbc775002e 0xbfc18c4b798aea)) (q (w 0x13dc2594b7b86fa 0x2dfe1d889d896fb 0x5125c0c5090a91 0x10aa0fcc1f903ee) (w 0xf92215c5c50c7a 0x8c5b44b838622 0x12ba5c2c25104a6 0x15a40834185830a))) (q (q (w 0x116c22b8618820f 0x9dc0cf8876970f 0x247243bc51504e6 0xbbc5bc40eb81d6) (w 0xbc01b8126923b 0x3d41e8402f85f6 0x2e2e2de869c9713 0x14a40c98555035e)) (q (w 0x2e3e17d84ac971b 0x2e4611a810104d1 0x2e4e26384cd0a95 0xccc25381610951) (w 0x1bca0b0c4cb098e 0x219a379c52908ba 0xe7c3754b958326 0x1d8c5bb876d0dd7))))) (q (q (q (q (w 0xccc1ff840107f2 0x5825cbc33d0672 0x34408a4b9987f6 0x146c09286d49737) (w 0x164254877d1262 0x131c0d781b302da 0x4525cec7150996 0x23cc0b04b9f8b46)) (q (w 0x2e8e1c587bc9743 0x24c25d2c4d30fe1 0x29ac32dc4b90cb6 0x2ea627b884a974f) (w 0xc623f5c7eb04a5 0x20cc0da4bab8606 0x9ac27c8a889067 0x12a458c84a6975b))) (q (q (w 0x2ebe072811c9633 0xf825d8c053029d 0x21aa5d9c45d1522 0x2a82435c4cb098e) (w 0x20741f34aa18752 0x14541208278976b 0xa4c14c85ce976f 0x1f5e3eb82d09773)) (q (w 0x14a415d83b305a1 0x9725ddc29b0767 0x108c3164bbd81ce 0x5540368834977f) (w 0x2e865d0876c906b 0x25824a6c3031299 0xb5a4b0c30b020a 0x36c2f94bc182aa)))) (q (q (q (w 0x2f1606d8aae9787 0x15225e3c5b10b91 0x26b41334bc98892 0x2f2e2f58819135b) (w 0x9625e6c3f907c9 0x28f408f4bcf8a06 0x1bec0d74a3d87d2 0x2f4e065810697a3)) (q (w 0x6de02681b70351 0x6a40d380550d7d 0x2f5602a83e8834f 0x25363cd88191299) (w 0xb625ebc0550621 0xfc40d34bd9849e 0x1a7441d8a68834f 0x1db422e81011696))) (q (q (w 0x1492534c51f0a26 0x14925ccc7751732 0x11743b64b97972e 0xa4420c851310fe) (w 0x13345c985490a3e 0x2e5c36a8155098e 0x29a43c0487f8576 0xaec5cb86d510fe)) (q (w 0x264c39d487f9732 0x1404400487f90fe 0x20060b083ff120e 0x13bc483c8191095) (w 0xe2c2418adf0c9a 0x15625cbc45d14d3 0xaec54887af0d02 0x2e5a5ccc45d0202))))))))) (q (q (q (q (q (q (q (q (w 0x200436a8bdb82aa 0x2e8443f855d0eea 0x2e8611287149003 0x21fc23b88010ac1) (w 0x9a405d8b8497bb 0x66c11a8b9504a6 0x14a414d8635111e 0x1e8435185df0bd6)) (q (w 0x2f7e15d898f0d36 0x2e86168886b1741 0x140c14880e704b5 0x145439d8bdf0e52) (w 0x2e843a788010f02 0x1a8c2ff8bdf0e52 0x145439d82bb131e 0x148c40087810e9e))) (q (q (w 0x2e865ee87750802 0x200443f83fb0ac1 0x1c520b0c52302c2 0x2f7c0c9872910d6) (w 0x155435185eb04da 0x1cec3b682bb0202 0x14a40b085150a26 0x1b5440087810e9e)) (q (w 0x5b412b41619742 0x21ae159898e9003 0x21fe0c981011509 0x14440d4800f0769) (w 0x7542668241176e 0x58425d84cb067a 0x1e1427a884a867b 0x2d2c34e883b0cbe)))) (q (q (q (w 0x2f5c5da43b588ba 0x2ede5ea81a89743 0xf9c1f2805512a5 0x117423e4bd5976a) (w 0x2f8606886e497bb 0x1c525f1c7ef1095 0x2ec238ac1610976 0x143c188894b058e)) (q (w 0x75422a83e707ca 0x2cf20ecc33903b2 0x12b417683210c1a 0x1b442981b502da) (w 0x1c5411284cb098e 0x76442642c78716 0x2cf428983f90cf2 0x1c541128b970eda))) (q (q (w 0x76616386d50716 0x293c090893f1785 0x1ae416386d507f2 0x25320ecc1d902ae) (w 0x19bc159873b14d6 0xc0c59e893b1596 0x1db422e8715044a 0x277416c41d983b2)) (q (w 0x1eac3d78680858f 0x1a0615d8101156e 0x133626384cd1791 0xc0c3b6846d1769) (w 0x1cec25682ed063a 0x6d40c5819302da 0x1a742e188411262 0x1b426584c70d46))))) (q (q (q (q (w 0x8941818ba68f57 0xf9c3b6484d8e2a 0x1cec13b850f109a 0x154c15982bb08aa) (w 0x1e0429487ab0aaa 0x1dd438a8225145a 0xc0c4aa47ab83b2 0x133439d876d0f02)) (q (w 0x12fc28c85150a26 0x1dd438a82250e9e 0x154a426c16103b2 0x18344e0483f907e) (w 0x125c1bd84eb10a7 0x18b420c883f08aa 0x14a439d833d0e52 0x1e0443f839f0606))) (q (q (w 0xfd426687630eda 0x21343d5851b07f6 0x1dd438a822502c2 0xa44168433d83b2) (w 0x1ca632f884a899b 0x154c41f869d09ea 0x2bf42f947638606 0x25f435c8a4f0352)) (q (w 0x1cec092893f00b2 0x12fc0ea830312aa 0x2e720eac1ad0e9e 0x17ca35cc1ad0326) (w 0x1b6c092893f1492 0x1a8c2e186b90e76 0x148438a82250aa6 0x100451687810a52)))) (q (q (q (w 0x7643ba833d0daa 0x5b401784ac8be7 0x131c19982bb171a 0x2c9a017c2250996) (w 0x2ab4017873b1742 0x1c5419c85f308aa 0x1b542008a2d0f02 0xbe0ec8775067a)) (q (w 0x1e0401781d50ed9 0x100438a8225145a 0x7643ba833d0daa 0x17fc2668b92805f) (w 0x12e44aa86650f02 0x1db415d81930606 0x146428a85130e76 0x5843a784bf005e))) (q (q (w 0x24c2017c715044a 0xaec0c9898f1716 0x17fc3fe4161844a 0x5540eac38b05b2) (w 0x263c3f182d083b3 0x14e02983108667 0x1c2a19cc3e5029e 0x1c2c2e4433d80c6)) (q (w 0x131e11b8250897f 0x124a265c0251331 0x240a266c46d07de 0x45228cc3ad0492) (w 0x27422f9c0fb0192 0x1b419046b9856e 0x1c5611282d08dab 0x11fc241841d0e61)))))) (q (q (q (q (q (w 0x3ec07f85748e77 0x1db611082d08e9f 0x1cc42414775853a 0x13ac0f184e48f03) (w 0x21360aa8b128f57 0x171e2e3863f085d 0x1045d6463f8692 0x2b32481c1010086)) (q (w 0xd142764955818a 0xd941b3831893bb 0x245e28b89169627 0x2c9e15e82b70b99) (w 0x26da5c5c95f0aa9 0x3c447d49b7873e 0x2e36038811e91f7 0x9cc5c9c18b0971))) (q (q (w 0x2e8627784b2973b 0x1ec5d74ba78aa6 0x2ec6082856a975b 0x16524b0c19b12c1) (w 0x2402003c213000e 0xbcc1e145958492 0x2f260f484ec9787 0x15aa55ac1571569)) (q (w 0xbc3be4be581a6 0xd961b284ea805f 0x2db23bec30b07bd 0x19c0da4b6d964e) (w 0x2f9e293855280cf 0x4525f4c2250365 0xe7c1df83df062a 0x2fb611484ec97d7)))) (q (q (q (w 0x2fbe26084c51455 0x1d2a11fc571047d 0x26dc1954bf1876e 0x2fce23084630a52) (w 0x20323a5c4490e95 0xbfc5bc4bf581ce 0x1fc25fcc2f317ef 0x260c2ac4bfb831e)) (q (w 0x744e34983974e 0x7401181b4938f 0x1314261867c97fb 0x5bc14c825697ff) (w 0xdcc0698bd29803 0x41e1b9810697a7 0x15a4dec2bf1379 0xbfc2e24c03812a))) (q (q (w 0x17161a4842f0c7a 0x186231ec34d09a9 0x2f42602c427083e 0x131a5e8c2990526) (w 0x2ec0834297852e 0x301e279853c898f 0x2fe6177830517f1 0x10342e3834d13b9)) (q (w 0x59c13a49dd86ca 0x64c25c427582d2 0x302e206842e9813 0x3036182805f0639) (w 0x13b211ec1030479 0xbc0ed4c0f844a 0x20de017883683b7 0xa9a2bbc02f0aed))))) (q (q (q (q (w 0xbc45742a7805e 0x7ce01781f2915f 0xa92401c02f1005 0xbc00642a5805e) (w 0x1ba601786e8801b 0x5a009c02f0025 0xbc50c4017805e 0x2bde0178af69433)) (q (w 0x2782591c02f1645 0xbc59b49e1805e 0x7d601781f4966f 0x352017c02f10ed) (w 0x79c0ba40d586e6 0x3046006864890ef 0x191a609c2b90b99 0x4c6084647839a))) (q (q (w 0x19d42734c11802e 0x3400b8614982b 0x30660bd81c4982f 0x306e06282ad152d) (w 0x1c6c60ec0d10d8d 0x3086043803a983f 0xf7a611c29b0a85 0x77c1684c258086)) (q (w 0x1732613c251170a 0x1c92614c2930532 0x972615c6d101a2 0x1df2616c16902ca) (w 0x5f444c477d820a 0x2ba618c2ad185f 0x3943204c338132 0x4b40ed4c3581b6)))) (q (q (q (w 0xa9c0a281410116 0x30e62d78172986f 0x30ee16282c303b5 0xd241df4c3d8552) (w 0x5dc44c4c3f8b8e 0x310e0fc854e9883 0x305a622c12b03e9 0xa645b44c178026)) (q (w 0x25a40ed4b69804e 0xd8c1954969854e 0x120c4cb8b490e9e 0xb7c22e810f019e) (w 0xa9461d880e821f 0x2476179891c86c7 0x1bd44d588bf06c5 0x33c2ba43638482))) (q (q (w 0x5462249ab8192 0x203e162880e988f 0x1552624cc3b04e5 0x2f4a625c84b09de) (w 0x472626c4b9008e 0x2c9c2aa4c4f818a 0x314e294829f18a3 0x18a661d862903b5)) (q (w 0x310a5cec2b31739 0x9f41628c3b054e 0x3012621c5050a1a 0xeec06580d30ad6) (w 0x36c30e4c55877e 0x31665b9862098af 0x12ca62dc3450631 0x1caa62ec4c30316))))))) (q (q (q (q (q (q (w 0x317e0908401159a 0x31860b2885b0dc1 0x1ddc3928515106d 0x1e2a62fcc6118be) (w 0x9840bb87e71876 0x182a0bbc985115e 0x1d3c48e831d17e6 0x251c631c0ff0222)) (q (w 0x118c230839f0606 0x62c06780c90e3a 0x21cc350855498cb 0x182c18e4c6791be) (w 0xc0c6318c6698d3 0x11841cf82730566 0x32438e852908c6 0x5dc3628c65019e))) (q (q (w 0x115422e8c5f18c2 0x15744d74c5f818a 0x5dc3958c638e5a 0xd8c3bc417798c2) (w 0x117462f81770e4a 0x13aa0bbc455018a 0x3fc2b84363916e 0x7740c585cd128e)) (q (w 0xaf415b802f04e6 0x1e1262fc71d0566 0x317c3c6869d1076 0x2aac36280c9019e) (w 0x5dc0628c61073e 0x1cac63189550e56 0x55c5204c5f92aa 0x2abc08e86ad00b2)))) (q (q (q (w 0x1c92631c0c50716 0x43c1ed4c65972e 0xe7c43986550f1e 0x1b140aa8c64821f) (w 0x5dc62f872518c6 0x22bc620417792aa 0x9cc4aac2c51876 0x3bc3ab81a30dfe)) (q (w 0x2552566cacd01be 0x904270827902ce 0x12e24aacacd0a2a 0xefa31cc98f0c72) (w 0x1f3407d8acd923a 0x118423184b90cba 0x15844c94c4181fe 0x318e2ae840498bf))) (q (q (w 0x319a632c18b1509 0x31b61cf8c6b8a52 0x1c9422e89650ab1 0x1cb416282a712c6) (w 0x9e428486e118da 0xacc4aa872b0a2a 0x1f34566496384e6 0x1d8c34d846108c6)) (q (w 0x2d4c36280fb131e 0x1c740bb839f007a 0x25544b182730566 0x2fcc34d49658a52) (w 0x1b143a7898f0ec6 0xc0c31887251556 0x1c744b286490036 0xacc28a82790492))))) (q (q (q (q (w 0x2554395896304e6 0xb1459149638a52 0x1bac392855d0892 0x1c92375c2b30dc2) (w 0x1d431881250802 0x259607286490606 0x2a3e0158035151d 0x258c547896501ed)) (q (w 0x14241db86eb0e5a 0x1cac28a82790492 0x1d8a375c27312aa 0x148c20086c51882) (w 0xc0c31884bb0e4a 0x145438e8177073e 0x3194294818b0e56 0x238c392417792aa))) (q (q (w 0x198c4c988730aba 0x62c18184b90976 0x1bac0bb872d0e56 0x5ec469417792aa) (w 0xefc3be89aa8dd7 0x17a43e68bf310e6 0x19da4aac39f0bc6 0xe5433b4963886e)) (q (w 0x235c3d349658726 0x2d423d3c39f077e 0x1f2c54448d782ae 0x2a3e23786768f97) (w 0x2a4622e8a910f1d 0x2b361cf82bb18d5 0x1f342d0887317d5 0x1cf2591c5e30bd2)))) (q (q (q (w 0x1ec3ab4acd959a 0x39c5a8cb53023a 0x2b3408086d70106 0x29e2566c1770e7a) (w 0x9a2620c36905fe 0x8cc36b82bb1646 0x98412c80c501ce 0x1e0c0be873d055a)) (q (w 0x2526156894898cb 0x2522635c4d903b5 0x82c0a74c6d82fa 0x31c646981da98df) (w 0x31940808c6d0dad 0x5dc39e8acd0f06 0x20bc4b88c70959b 0x7040e28209054a))) (q (q (w 0x31960738aaa905f 0x1872379c4230de5 0x24a2636c07b00ea 0x12a421182ed099e) (w 0x25cc14887370956 0x12ec0be8a9718ca 0x15da494c0e7073e 0x2d4c4b9864100f6)) (q (w 0x1bcc073817d0106 0x2b340bb892918ca 0x39c45782609253 0x7140e0820916a7) (w 0x12ec0be808318da 0x24a656689290e06 0x19ea516c4011459 0x19bc5764c718bfe)))))) (q (q (q (q (q (w 0x25cc2a384a898e7 0x20544174c7584c2 0xbac561481582fa 0x20c40a807b00ea) (w 0x2b341db84bb02fa 0x2e7c31d482f9252 0x7dc1ab84de9253 0x25cc13084ab0952)) (q (w 0x2d02561c17d0976 0x2d0625584a9006e 0xaec330869f131d 0x2e7e36386d91096) (w 0xf41df83a71239 0x198c31087cd10e6 0x118453880df0cba 0x14a43b1884b08c6))) (q (q (w 0x314397839f0e7e 0x70402c811498ef 0x168c33084b70316 0x404544863b0c6e) (w 0xe7c5cf830318ee 0x143424e80c502fa 0x5f425d8ac31682 0x2d0412e4ac3876e)) (q (w 0x2b0a5cfc4ff0a06 0x148c28f84050aba 0xedc25d817d173e 0x20bc566817707aa) (w 0xc2c0cd826e905f 0x2b361108b309587 0x12ca481c903022d 0x13445d24c778332)))) (q (q (q (w 0xc0c3ce88de974b 0x10dc22380168f3b 0x24743e68b0298f3 0x118434d8103020a) (w 0x20fc4c78c6708c6 0x100418185290576 0x1bcc3924b03873e 0x1c6c39786c51606)) (q (w 0x20bc395872d02ee 0x18cc2ba8bf29607 0x1e7446f8ac300c6 0x255411e8101073e) (w 0x1c6c39782bb0d02 0x20823cec82f02ee 0x2b0c31d891d0bd6 0x1e74080839f11be))) (q (q (w 0xaec340846308c2 0x1c6c581872d0e5e 0xb5a3cec82f02ee 0x1004553495598e2) (w 0x125a581c55d154f 0xdec2a484d70f5a 0x15741dd83190832 0x183c31987cd0e56)) (q (w 0xc0c3628a890c6e 0x17cc48e4c7b873e 0x1394595831706fe 0x129c2678a850336) (w 0x13fc63d810105da 0x1a8425d851f09fa 0x18dc43985a30cea 0x2c0c3628a890c76))))) (q (q (q (q (w 0x1cbc1cf855d0606 0x1cac3ce81770e36 0x55c3564177905e 0x154c277884a8be7) (w 0x18dc43986610d42 0x1c943cec45d165a 0xb5a0bbc82f02ee 0xbbc2e3482f843a)) (q (w 0x31ee307831e965b 0x157463ec4490929 0x1984350855a98ff 0x118c1ed863710e6) (w 0x2e7c28f455b8612 0x258a640c4bb02fa 0x2ea41344963888e 0x18ec31b85eb0cc2))) (q (q (w 0x20f44404c8391be 0x20f623182ff156e 0x45255bc21d09cd 0x36c6364c8580ba) (w 0x31b620081251556 0x28aa643c74f0655 0xadc23187a1174a 0x319c3b18633057a)) (q (w 0x2e42644c52911be 0x322e15d81011646 0x323637f8c4516a1 0x2f8451582ed147d) (w 0x200451fc29b0f42 0xa6c31d86330bbe 0x21840df480181a2 0x1ebc12941bf82f6)))) (q (q (q (w 0x17a443988de8f5f 0xaec11a839f04d2 0x12342448c4490c3 0x2d4637f812116a2) (w 0x1b5a622c4631239 0x323e06280d116a2 0x309e2ff85df184d 0x315443d841f1239)) (q (w 0x20f4613862f0d2a 0xaec43081050206 0x218611a829b073e 0x21cc129896102b5) (w 0x17a44028bf30cc2 0x9a434385e30bce 0x258611a829b0576 0x1e6c2d0881117d5))) (q (q (w 0x1e645f5c5d50bba 0x1d8c2308c8897e7 0xb7c40083de98ab 0xd5c0fc84de9003) (w 0x7e65a084ab0952 0x133c1df87db1455 0xd5e25584a905da 0x5dc1cf852918a9)) (q (w 0x1f6c40083728fb7 0x14a425d8177073e 0x1a7c2e58c528fb7 0x197433087a1136e) (w 0x11845e980470972 0x344181876308c6 0x2006294826302ee 0x155424e87290d39)))))))) (q (q (q (q (q (q (q (w 0x7740bd8b2706ae 0x118c2e589850c52 0x12ec1cf86c10ec6 0x9da394c1770a52) (w 0x1a6c286889d913a 0x14a41cf8a3f06ae 0xbe61d802e86af 0x12ec1ab816502f6)) (q (w 0x282a1abc1770a2a 0xd5c3944a3f8566 0x20042bd8427083e 0x2b1a1abc1770536) (w 0xdcc16e8be10cba 0x1f6c0bb829b06ae 0x12ec4ae84890802 0x36c0728c5886af))) (q (q (w 0x1cbc0d688611556 0x3222394c1770802 0x18b420f872f073e 0x2f840318c688fb7) (w 0x118c602891d0ad6 0x14a414d83030ec6 0x3ec07f862d083e 0x6b443086c70fb6)) (q (w 0x1ca43edc72f02ee 0x3440808bf28e53 0x157c1ab87289003 0xacc2778c6686af) (w 0x62c33082731096 0xe7c46f8a850c6e 0x18c1c288a88e53 0x189418e83191096)))) (q (q (q (w 0x2f841df860b0cba 0xe7c2318461123a 0x2b82454c30301a2 0x22a43b183db09e6) (w 0x22a618180d1073e 0x1554570c2bd0339 0x189440c87b50972 0x118c230891d077e)) (q (w 0xc0c0d6839f0ec6 0xefc62283da97e7 0x197433187cd10e6 0x2fcc277852f1096) (w 0x3fc45482990526 0x98c181872901f6 0x1b640688759073e 0x1cfa454c17718da))) (q (q (w 0x1b6406888a91916 0x5dc2af835718da 0x21ec438878e86af 0x15b2438c42308ba) (w 0x21ec024869117a6 0x108c14d839f0c62 0xb9a2b6c29b10e2 0xd5c2b048719296)) (q (w 0x6ae10481aa86af 0x1a8a454c1c50382 0xaec5688047184e 0x32c11a88291522) (w 0x15b4211829b0af6 0x247437783ba8adb 0xa4c510871f0b9e 0x17ac3e686a10532))))) (q (q (q (q (w 0x18ec3198873184e 0x238c2ad8103020a 0x6b41cf82bb1766 0x1c7e1818177046a) (w 0x238e1bd821709d5 0x29e6181893514f1 0x2ece213841f0fe1 0x1742435c86b04e5)) (q (w 0x1d8c181878509de 0x29ba5f9c45d0ba3 0x1a844c14a6f8976 0x309e31b88730cc2) (w 0x1a7c35d867515d9 0x5ec0dd8555045a 0x1fe40d182b31876 0x1bfc08e80db0eae))) (q (q (w 0x8a44be4c45975a 0x1f462cc6bb18ab 0x14a46228c6980b2 0x218439e4c6d8f06) (w 0x1e0c3aa81ad18da 0x2b42636c6d702ee 0xb1a568c87b0f6e 0xb1e0a880690452)) (q (w 0x11a433b83950d76 0x101c24d849502c6 0x18b420c8c89821a 0x34414d83d5076e) (w 0x1e0c1ab877702ee 0x5dc6368bbf18da 0x4044b04c6d8f06 0x31b41ab89ae92c3)))) (q (q (q (w 0x31b41ab8aa69917 0x324443086c69923 0x322c1b98177035a 0x324455386d89923) (w 0x1f6a648cc6d06ae 0x1f6e6488c8b021a 0x2dd432183491815 0xb2c2e788dd0f4e)) (q (w 0xa4c5918b910572 0x1cfc08088010532 0x324406887db135e 0xd5c0bb839f08ee) (w 0x218439b435798da 0x15b23d3c72f035a 0x6b40bb87a70e5e 0x2efc4b087368adb))) (q (q (w 0x1cbc1ab81770ada 0x1c7c39f456d9916 0x1d641ab87791916 0xc2c5fb43578ada) (w 0x153c2938c448adb 0x2d4415384d90236 0x261424686ff0c52 0x13bc51c471f8912)) (q (w 0x20643da884b0972 0x8b40dd47a78606 0x1f6e03e8c4902f6 0x1c7e38f8c690249) (w 0xe7c1818c2707b5 0x1c7c3bb845d1003 0x7c18e471f8dae 0xa4c2f5860f0f4a)))))) (q (q (q (q (q (w 0x201c317862b0532 0x1e9611a8809077e 0x1184403c52f0ec5 0x40c3d2891d1013) (w 0xc0c2ad8c83020a 0x323c430c2bb073e 0x1dda46ec1770eaa 0x1cf41cf88dd17e6)) (q (w 0x1baa38fc3570e3e 0x8a416b48dd8a0a 0x1604168496182ae 0x56c1c2832a9473) (w 0x183630684e49647 0xd341a28b518632 0x56c48e832b0776 0x32c1818c83020a))) (q (q (w 0x118c15d8177073e 0xef20adc7cd08c2 0x56c596c3bf165a 0xd5c29c839f0f9a) (w 0x1e920adc46108c6 0xf6448e83191646 0x18cc134823d0efa 0x11840ad85e30c16)) (q (w 0x5dc11a839f08c6 0xaec51b415b8576 0xa640b94b23873e 0xf7a5fbc25304aa) (w 0x21cc1df83bd0b8a 0x9a42f185e90f9a 0x76a605c235073e 0x1e3a613c22d0456)))) (q (q (q (w 0x1f544b0467f8cfe 0x1e02622c39102ae 0xa6416585cf16e2 0x309408a4781873e) (w 0x309607f859b0c66 0x18cc634c7cd1659 0x1d5429c839f11be 0x118c0bb871f01a2)) (q (w 0x2a62636c35708c2 0x18ac30783190892 0xedc48e8407077e 0x1d541ab839f07aa) (w 0x322e0bb80d1021a 0x3441298b691181 0x118c22a8c8a96d3 0xf6407d877708c2))) (q (q (w 0x321a636c71f18da 0xc6418e838500c6 0x24741df862b0c1e 0x3092643c0fb073e) (w 0x118c2308c6d18d2 0x3443aa8539073e 0x31b60bb871f06ae 0x3fc645c3d9190d)) (q (w 0x31b622e8c6c991f 0x18fc217860116d9 0x10bc14c87ea885f 0x1f3435083bf0692) (w 0x250c5f5863310e6 0x10be068839f0f1e 0x1ed42ac8ae1174d 0xa6414986251032))))) (q (q (q (q (w 0xe7c5b48253077e 0x31b40bb80d1035a 0x40407f80fb0eaa 0x17141de47eb8e3e) (w 0x1e6c40883db077e 0x1d541cf85d50bba 0x31a434d45c581a2 0x13cc41f85530612)) (q (w 0xe7c21785c50fd6 0xd5c0bb80d10a72 0x201c3aa871f18da 0x5543c9442f98da) (w 0x193c43e45c581a2 0x1cc434647938f9a 0x8418a874f07b6 0x1e6c5fc83da8d1b))) (q (q (w 0xe7c34681190b32 0x1e4c1df80fb0eaa 0xe7c068815516e2 0x31b421785c58b8a) (w 0x3232217c1770e3e 0x2232346c44908aa 0x1e4e0cd871f8616 0x1a323f5c2b51825)) (q (w 0xd5c36b868d818a 0xaec60548078eee 0x1ca439e487388c2 0x14e40bb880710e6) (w 0x2b12403c3570eaa 0x1824337831905de 0x14e424b837b0f4e 0x1e9c31249438eaa)))) (q (q (q (w 0x11844a18419077a 0x1a3422a839f08c6 0x56a346c3d90e7a 0x1b5c3bb868d0eaa) (w 0x1a364038357085e 0x2c8c400c8010e79 0x1d54430468d8d1a 0x1174346480782ee)) (q (w 0x100a400c8011287 0x11dc1ea83b7018a 0x250c62286bb00fa 0x1b5c40082bb0d1a) (w 0x1d2a201c801100e 0xa44644468d821a 0x11a433b84d70aa2 0xf541db868d08de))) (q (q (w 0x5dc20180d1085e 0x10be3bb83570892 0x100c217845d0b89 0x177c3cc440382ee) (w 0x1e3c33f82cb0c76 0x40411a80d116ea 0x49428d8c18885f 0x2bb435b807d045a)) (q (w 0x1bd401787a70cde 0xd3451a862a8b8b 0x18fc2e383bf068a 0x11842318749073e) (w 0x15742e2824d1856 0x5dc1ab85390806 0x171461587be8c7f 0xd5c2ae8177049a))))))) (q (q (q (q (q (q (w 0x1d24647863f0806 0x934615846108c6 0x100c2ae85c50da2 0x56a2e2c17706ae) (w 0x15742e287370e92 0x21ca2e2c40306ae 0x62c4c5463f8202 0x127413b82790566)) (q (w 0xbc0bd88d30a1a 0x157437a85150976 0x19fe2e2840306ae 0x171433f8b230e6d) (w 0x17161ab84030aba 0x171233fc4bb0385 0x29ba2e2c39f17e6 0xe142e3468d876e))) (q (q (w 0xc643a5c3bb0b8f 0x12623d3c6250c12 0x1f6c35b44998802 0xdec24c86f50e6e) (w 0x2bb43d382ef158a 0x2a1449a818b0cde 0x3441b98539073e 0x5dc230846308aa)) (q (w 0x100c22e85c50606 0x315435b47db86ae 0x313c01f840100fa 0x100c3ed84c70242) (w 0x5dc06980d1018a 0x26bc60f47db88ba 0x1714201824d0fb6 0x3441b9815b02ee)))) (q (q (q (w 0x17420adc45d02ee 0x56e0ad87db873e 0xf641b9891d0f49 0x118443981050206) (w 0x14e40bb839f08c6 0x1e961b9815b06ae 0x18cc3e685d3187d 0x1efe1cf88df0f7e)) (q (w 0x16cc25884f717ed 0x183c18e80630ae2 0x189431585df1032 0x16ce48e83bf0c5e) (w 0x1b1a31fc63f085d 0x2a9c39b4801935e 0x2b1a400c801135e 0x3fc2d985d30c4e))) (q (q (w 0x200418187bf01f6 0x6b41cf846308c2 0x100c1ab853902ee 0xe7c2e8815b0b8a) (w 0x17422d9c39f17e6 0x18fc2d9839f0f4a 0x56c1ab853902ee 0x2fcc2d982630e5e)) (q (w 0x22dc241415b873e 0x4143c9435789ca 0x189e40c8c088b67 0x22020c8c1910e3d) (w 0x1ed44c1463f8606 0xe344ba471f9032 0x1e9633a8b3c8f27 0x2472400c92911bd))))) (q (q (q (q (w 0xe7c400480785ba 0x229245bc06d01a2 0x13844bd8c3b054a 0x16c1c089b8914b) (w 0x1f0c24189a5132e 0x168c067839f022e 0x1e3c3cd864d0c76 0x7c40c4405b88ba)) (q (w 0x1e3e04e81da8703 0x234e40c87b5174d 0x76a45ec8bd04ad 0x30ec535428f851e) (w 0x30ec4ca4929835e 0x25d61818aca9287 0x8ba4cbc08b1875 0x83605b80b1041a))) (q (q (w 0xa3a4dcc53518d5 0xa3e2a784d91876 0x2c9a0aec4d702b9 0x17642e94a358b96) (w 0x13a22e9c39f05be 0x199c39886530c7a 0x173c3c08b710f9e 0xe7c15e82cb0ade)) (q (w 0xa642e9845d0a72 0xd1c33444e98526 0x174e54a84e7068f 0x15c459381e50369) (w 0x3fc08882d705b2 0x33c02d85fd0b82 0x14e40aa810f0192 0x166202dc45d044a)))) (q (q (q (w 0x43e0368119148e 0x17660aa806d1405 0x2332333c5df1801 0x8dc3f8478182aa) (w 0x29ae200849a8f9f 0xa9c2a689b90aa1 0x1e9e48e87a69373 0x174a2ecc38b0bb1)) (q (w 0x18ac2ef86751802 0x2cb42e9c2250c5e 0x1744537c46308c2 0x1e743a487731597) (w 0x1542570c39f0a72 0x137615381db09ba 0x1184591c0ff190d 0xc0c2e8880108c6))) (q (q (w 0x130c5f187469003 0x3094645811496db 0x2cb431787cd0b46 0xb744bf4b71873e) (w 0x118c2308b7105be 0x14e41cf806d0fb6 0x2dc61128b6d08ee 0x2db45b883731595)) (q (w 0x11dc1cf8539044a 0x2dc622a85d09597 0x30aa565cacb15c1 0x12e25bac39f17e6) (w 0x2f4c023805913c6 0x3441318729189e 0x1e9a394c303044a 0x1cdc11a86270b66)))))) (q (q (q (q (q (w 0x118c23087298e52 0x2db43ce83030ba2 0x14e41cf8b75044a 0x2b2c06883730196) (w 0x189c62689348f4f 0xdec54a866f1032 0xc0c2e88455092e 0x1e9c068839f0892)) (q (w 0x2c8c3df46279596 0x21843838a310d86 0x1744388846308c2 0x14e41cf830317e6) (w 0x1e9e31387090e26 0x1c4422a840118f9 0x3443618bf30ba2 0x189e1cf86270f4e))) (q (q (w 0x106c6068b7b16cd 0x227a3d3c3b90842 0x24745fc87bf80be 0xeec23e845b08ae) (w 0x1f3442086550f4e 0xe7c33886730cf2 0x28e23d3c0cb0716 0x21862e58669164e)) (q (w 0x13ac43086670cf5 0x91c4ca4667844a 0xb42430cc3b03b6 0x1574570491d98e2) (w 0xdcc3d38a9493c7 0x1d1a3d3c38b01a2 0x11743d389bb0fda 0xda44ab47a7844a)))) (q (q (q (w 0x77458c495786fe 0x139c1c284cf0cd2 0xc6251cc225152a 0xc0c3944acb870a) (w 0xdcc0658539073e 0x1f6c230877301a2 0x278c3d38c2b12ae 0x1ca6313855d044a)) (q (w 0x1c424f1c21d1851 0x1ca4313855d0f3a 0x2ff444986a88c4f 0x11244dc4729803a) (w 0x126422287ac9127 0x1116200855d0936 0xdec60487ef1529 0x111651884450e36))) (q (q (w 0x125c1bd88531529 0x115422286c50892 0x1c942ae83030ba2 0xe7c31387050f3a) (w 0x151c1578b18888b 0x189e046835e8a8f 0x9423eac7d505b1 0x1e7c402884f02de)) (q (w 0x64c11a85f50bee 0x213e1278bd08fdf 0x95a464c0e51191 0xe7c5374ae18fae) (w 0x13a449d4a6f8a72 0x17441128a6f08ba 0x1cac3aa877b073e 0x94a274c4450e2e))))) (q (q (q (q (w 0x17dc3da880511aa 0x94a46ac2d10bea 0x1f5e11a82bb0fae 0x5bc2fd86691829) (w 0x19a61128ae105a2 0x2c9c0b788331801 0x172c33383170cd2 0x11842e983bf05de)) (q (w 0xe7c4ab84e90ba2 0x1cac3aa877b0a72 0xc5e2228717044a 0x642274c0710ead) (w 0x1bec4b64191820a 0xa641498303109e 0x1c5c11287550ef6 0x1cac18b80cb01a6))) (q (q (w 0x8240db45d3888a 0x199e2898b6e836f 0xaaa075c24101d5 0x145c5da42ab85c2) (w 0x19a6616883685c3 0x15b2419c4c11749 0x41456142df85be 0x1f760cc87dc8adb)) (q (w 0x2772427c37f1881 0x13fc62147478e8e 0x9842278a5892db 0x14924eec2ad01e6) (w 0xfec28083cb093e 0x250427e84410a92 0x36c62349418aba 0xa3e153828e94b3)))) (q (q (q (w 0x1f9a4b6c16b12d9 0x1382537c2ad01ce 0x2b0e37a82a91876 0x112444c84a10aa1) (w 0x15744c984a1855a 0x1a8c27b889a95c3 0x176244dc5591316 0x25322ecc73708ba)) (q (w 0x4642cc82790316 0x904561845d02aa 0x2b8403685d90a2a 0x1cbc39c88008bb3) (w 0x1c04036839f0bb2 0x2fcc36845d9873e 0x1c062ec839f17ea 0x1c041cf8bf30e6d))) (q (q (w 0x28b2400cae10e03 0x1c0440086c714de 0xd1c27547018bb2 0x19bc3a383c29003) (w 0x197440c88070f9a 0x251c25c84610206 0x64c181856d146e 0x8944ab8b6d12ea)) (q (w 0x17641b9839f0a72 0xefa2ecc7010576 0x1df45b68701900e 0x1e7c3cd87cd047a) (w 0xe7c16885f50bee 0x1574250851e8e8f 0x1c1c28a879d0e22 0x149c63344a18bb2)))))))))) (q (q (q (q (q (w 0xaec1cf81011046 0x17643ce87110942 0x1aac0388a52928f 0x8a4092895b0242) (w 0xa442e884610e8e 0x28b4281855b126e 0x15744a386c30802 0x128415d879d0e22)) (q (w 0x12861cf84450bb2 0x141429a86eb03b5 0x130c27d4535851e 0x2e4443985eb098a) (w 0xaec1cf8235085e 0x40454882630e5e 0x5440348118885f 0x264c631895c89f7))) (q (q (w 0xf541db815b0e72 0x1c9c0bb45d9821a 0x14e42ec842f0dd7 0x2fcc3b9442f8976) (w 0x56c36987391462 0x201a2ecc42f073e 0x1a6c4dd474788c2 0x1c9c3b98abd08ba)) (q (w 0xe7c0ad84c50986 0x56a2ecc4a10bb2 0x157437b88738da6 0x128425d842f0bb2) (w 0x148c08d8c62885f 0x5f46408b9f18ea 0x128425d842f102a 0x2a3a217c3d5076e)))) (q (q (q (w 0x100c18b44a188d2 0x153a18bc42f0ef6 0xe7c08745d98a0a 0x1ddc36b815508ba) (w 0x2fd418b410f885e 0x1c5c61883168def 0x10bc39e86f7021e 0x1bde47e8716821f)) (q (w 0x24de61d89790c51 0x2a544a3c3851661 0xb6415b82bd03ca 0x272433a85fd05ae) (w 0x894036859f0b42 0x1d543bd87170dee 0x1b5c3bd87db0806 0x2640a646f7885e))) (q (q (w 0x14cc0978af7051e 0x124c1c983950cee 0x1aec22487db08aa 0x1b5c20386f702a2) (w 0xc5c37f83b707aa 0x43e087842f0e7a 0x1d5c0c18c3b14fd 0x96412d869901ba)) (q (w 0x1f6c22a8985054a 0x1bfc39e8241021e 0x1892087c42f062e 0x12da12cc62f1796) (w 0x2b2c195431793ea 0x19431585750c1e 0xf64403897f077e 0x9bc1cf8103020a))))) (q (q (q (w 0xc0c2e8819308c2 0xaec3aa877b073e 0x10bc1128957021e 0x194201871680cb) (w 0x52a032c42f0ef6 0x197c25c4105825e 0x101e29787f0821f 0x2a42217c0c51019)) (q (w 0x16c38344b78202 0x223202dc72f0e72 0x1bde08087cb09ee 0x1b1a02dc4b700b5) (w 0x10bc02d86c312ea 0x1c4443f873680b7 0x1114217805b0da2 0x1454334405b80ca))) (q (q (w 0x19422280c5085f 0x8cc0c982048f97 0xab44a4825b02da 0x1c4439b82250576) (w 0x16c22287cb0f3a 0x1bba02dc065018a 0x120c23f874f06fa 0x1e6c2d1864d022e)) (q (w 0x554036863f0c76 0x1dec03286d7019e 0x81622e87170eaa 0x1c5c03287a70e55) (w 0x2fd44ba873c8c7f 0x1c5c3bb82050c7e 0x1f4c4b0405b80b6 0x102c1570722))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,51509329287318229683920247373133037572),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,130868728892618215167950853),(23,1121496924073304226),(25,990895283188695173),(41,13826056335),(45,1139533862302048341),(50,139094060081172),(51,10920688686960572833809),(64,92369178460297),(65,99517144965267),(72,14898683919),(80,123708951216303),(81,113260906021007),(94,155037179535383),(95,12544200348019135275027),(96,122055791108238),(106,1918569481602930360324),(117,100617461899397),(130,14899962046),(131,1992356458997280194564),(133,25994340335139282386731012),(135,28253405222),(145,74356907723996135383269511),(148,1072075116632156291904443719688),(152,1126021967399051411),(173,92915846799445),(174,140754468946125),(175,4612122914324513988628),(176,68723168059417),(177,1153045214430691535),(185,1315075283132653572),(186,1315079681447600132),(187,761166616981053492),(192,12148121733),(194,1062977068563013765),(196,810742502202318980),(200,3210102794234831904775),(206,262460819745340580137078677510),(211,9187446939736908038311),(212,95668787273862),(213,100067437764742),(219,11879637129),(223,8560307158836116242568),(225,8560113505701406646407),(230,1806001728584532012),(234,53330340872224),(236,53330340872217),(237,102266259734690),(249,1135034664614461636),(250,999920074428203156),(252,9298203972522743595172),(255,202315508604967),(257,1396146124410445839),(258,53332488470545),(259,15680011712221449338894),(262,7674620246167789863048),(265,767606847874518221259964350482),(286,1396163717401862163),(287,163425616602537183589726994436),(293,105015374364819),(300,1535765960001511462),(311,26297162157932335384018966),(313,12752183462),(314,135252682399907),(317,2892057),(322,126035017979635242799349786),(324,1135011022027194523),(325,122058005921934),(326,138555311210687),(327,9335178522162437144738),(331,1387177408666705956),(335,1711436586065240109),(338,1139514621721690274),(339,139100905914530),(340,12282405037),(341,32039670540121858879045636),(355,32987026718737),(365,80273342496835),(367,32039855025575894636969988),(368,999917878961954982),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(378,1459212463857246212),(381,116561924366468),(391,14362984647),(392,13826056326),(395,170980635361318),(405,15053020595190753755202),(407,923326993851793540),(409,68723637977136),(410,932334193106534532),(412,999917878962143422),(413,986377388634980484),(414,14647012062339038109705),(415,119860593524899),(419,37480722203630075017445420),(426,972894631594926228),(427,486442092378849312),(430,16913375373),(433,23690084400),(434,202316515500080),(436,27716673615),(437,15680155845003858984974),(441,548888),(448,851279296895164548),(467,188022327025683),(473,68723503718448),(474,8389402711),(498,122060287959238),(501,563009333223882800),(513,1116985623434682453),(515,304565289076457720656460890156),(519,1531276106215890964),(523,9224385468831423414426),(533,262472305979671137239970709570),(535,136901480063124),(546,9335173996571569872981),(588,9445854485756463677593),(592,136354543165644),(603,436896998315450393),(607,2150098843603716468584700197396484),(611,1992356458997481521156),(612,1958062),(613,25389988159855548839403526),(614,1013430876867567824),(618,1639378441399271468),(622,77380587498742194661343394),(623,138554371571884),(624,136901949841589),(628,9150274191577006022788),(637,153933305774097),(652,14295687315),(662,208915598639163),(666,76473118370768031545893026),(667,140754200223897),(669,13208868674655000215590),(675,77682819007700592556933288),(685,47834259382334),(690,1751936540138848260),(691,2810165),(692,1769950938648330244),(693,1787965337157812228),(694,391858251719172103),(695,1751958533056086060),(696,1823994134176776196),(697,3318039),(698,1842008532686258180),(699,9298280533713791295624),(700,15385147558008749203476),(701,4612100396326377136148),(702,140754200223957),(703,1769972931565568044),(704,176478864670768),(705,227055459819558),(707,3318029),(709,3547409),(712,3350805),(713,2629943),(714,115461003051155),(715,1153060608666992819),(718,3449113),(720,3514649),(721,3547417),(722,3350811),(725,3318049),(726,3350817),(728,3252517),(729,391858251249369095),(730,3350821),(731,3252519),(734,3449129),(735,3481897),(737,3547433),(738,1157518020081016917),(739,307041169819187842249151594562),(740,1783483730447679532),(741,14942340130748496445506),(742,1819512527466643500),(743,1842030525603495980),(744,6308946002),(745,9334863241594775707709),(747,13023964316573926596628),(748,1139540463332327612),(751,3547445),(752,2548009),(754,3449143),(757,3547447),(758,3252549),(760,37480611392548597437677612),(761,810727104273874977),(767,3547457),(768,3318109),(770,80273342496875),(774,22079701072),(775,3481929),(776,2941257),(778,756685010740740136),(779,12950091770787864870978),(780,14610298737421724516418),(781,954843394345042004),(782,1134987379439861884),(783,963850593599782998),(784,819735405523927094),(785,684627416702812184),(787,8707854109071898083473),(788,999899734268543138),(790,563000536660877337),(792,563003285574426694),(794,170427993727014),(796,68724174864422),(798,1639378441399410732),(800,1008886589873487968),(803,1580821747216007212),(804,810728206269186100),(810,3514721),(811,51177427936563469212387987540404125700),(813,315278364946776089),(815,3449191),(816,3481959),(819,139104932864215),(820,135252212621460),(822,51177427936563469212387987541813526534),(826,3481969),(827,136354073264332),(830,1860053722890649650),(831,9187302804207531401351),(832,563001636306739225),(833,105015240130704),(834,83572548050968),(835,3468379745758382317590),(836,193520556802073),(838,75263897376226624918454357),(839,860283745827127432),(843,3137877),(844,103366241173637),(851,136904298914002),(852,180326417072136),(856,27808430103891370167140360),(860,3129403),(863,972895731307823287),(868,15053034108739421585474),(869,1108003719927611487),(874,1477224662806372377),(877,136903694934163),(879,279245718563225617),(881,68725651120160),(882,15384967400829514850324),(884,77380587498732848208527522),(885,810740847498403892),(887,123314344747336099095494722),(889,563003285574426679),(891,3210102802481504632857),(893,262463237744544753136515039236),(894,140754468692149),(896,6896281735733863701920082846433286),(901,14647012062339038109700),(906,175926021685289),(911,27717460062),(916,3578974621465344909317),(919,1491011),(920,15053020599039849799746),(925,1010265462141159845005571407904),(929,175925887311904),(931,262472003526832783400886222854),(933,462804624196584106184806590229220336107586),(935,15089828501747556081668),(936,16980336855),(937,3023129),(939,136349240836228),(941,14429888659),(945,8188051543),(950,175926021685293),(954,175930249560109),(958,1540278906819895303),(960,436887649513578516),(962,188022797295698),(963,1540284404713799759),(964,1139548160517644476),(965,135252682399925),(966,210015110283326),(967,837764099563708551),(968,114860497212369227316109380),(969,1477234008655208465),(970,28412966809682178847457288),(971,11363577188362718978073),(972,11363577188362450542617),(973,3383639),(975,3383607),(976,3416445),(977,37783433305411993916112928),(978,28522061872),(980,3394592769463074103316),(981,24696717357),(982,1013432525396541492),(983,846844077627690166491336065044),(984,1130524467246309524),(985,1531274456680013844),(986,3383679),(987,3137917),(988,68726725247056),(989,8117540287063797440665),(990,68725785624624),(991,1477234008789426183),(992,3121473),(993,29319919527919614859411478),(994,3137889),(995,1724931989905735712),(996,3121461),(998,3416405),(999,2150158270771006118239079124811820),(1000,29319919527919614859722784),(1002,3579091732649117876256),(1003,270246217769156628),(1004,1612459095062143014),(1006,1612459094592331823),(1007,990910129817165977),(1008,210014908956727),(1009,3137857),(1010,247725470517608480),(1011,135802303979668),(1012,11363577185613537116185),(1013,1819512527802261548),(1014,3137905),(1015,53337423429713957579675173856389152772),(1016,262470492037476332793191841836),(1017,140754200232151),(1018,140754200232119),(1019,12617949331),(1020,104465886945415),(1021,1153060609606779061),(1022,28991684656),(1023,84122639433780),(1024,911161349636243510750699978796),(1025,105015844151461),(1026,3416373),(1027,32039855016569794759639046),(1028,745559),(1029,29319845709414273399390228),(1031,12282355881),(1032,3514709),(1033,1108004270018969779),(1034,1139538261221646472),(1035,123709555400902),(1036,3383655),(1037,436899197338763296),(1038,14161469606),(1039,135252212498483),(1040,1396149973036507155),(1041,1139548161390158005),(1042,118209782366374),(1043,968389930643685510),(1044,563003283426680870),(1045,1391681012522254396),(1046,37783433282875301464145940),(1047,175926021578784),(1048,170427993702438),(1049,37782953658532082238308398),(1050,3578947599867580825625),(1051,1107986125795115156),(1052,1387154318989631508),(1053,3449175),(1054,562997787882020919),(1055,549490837424848966),(1056,3449161),(1057,2892105),(1058,3579082725450534092808),(1059,3579091732649788833800),(1060,3137847),(1061,24025776215),(1062,11806479210458009477145),(1063,5839118344),(1064,129757943185477),(1065,1661872247662780441),(1066,37783433305410893599178784),(1067,1387141674270367780),(1068,11990861078954968186946),(1069,100617461989524),(1070,1540284404713799750),(1071,2793801),(1072,1121496924207546530),(1073,1531277205727518788),(1074,1139538264241840292),(1075,1396149973036736550),(1076,936861432166858888),(1077,210019003187325),(1078,4501442454832206561312),(1079,1724931989905834064),(1080,74356280534697629862477956),(1081,761191905748492312),(1082,2810167),(1083,1315111018065862660),(1084,139100503318661),(1085,208915598639164),(1086,193520556818464),(1088,1540282755446382662),(1089,2287666510258040504352),(1090,2287666510258040471572),(1091,193520556802080),(1092,1544788004811014176),(1093,4612235516959716245536),(1094,26297162157928486757777430),(1095,208915598884909),(1096,3514697),(1097,1153060607928680610),(1098,1589788262325714952),(1099,14020088513049064480837),(1100,103366375415972),(1101,51681207705638),(1102,1720510309868126330),(1103,180326417088520),(1104,1477234008789426201),(1105,120958897053836),(1106,9335174032856460992674),(1107,54407860551667615931891737),(1108,8560108998253152895110),(1109,15200680126069894455316),(1110,1477219165248233497),(1111,103915996954786),(1112,10846928735012546469897),(1113,1711436584052219964),(1114,15385147558010427047996),(1115,3210116303933598277654),(1116,3984933619668022067232),(1117,194069171585092),(1118,1265544484197007380),(1119,99517749108884),(1120,11363577184513824161817),(1121,1481701871268839432),(1122,1481701871268823048),(1123,1481731012152557588),(1124,990895282383364229),(1125,1139548159443697837),(1126,3578983624815705006100),(1127,1265564827779727392),(1128,29319845686869884097691656),(1129,27716730918),(1130,3468267142023198670868),(1131,193520556802065),(1132,12544222866021097775172),(1133,14508622639543973983731720),(1134,1139548710004695209),(1135,188022327492630),(1136,2629913),(1137,24697774257),(1138,1261037034869563397),(1139,972894631594008597),(1140,1044959372659425413),(1141,1540278906014556182),(1142,1261030437799796758),(1143,1445673074249875464),(1144,10330415389651463372805),(1145,136904768676053),(1146,120958896734355),(1147,936845491127328910),(1148,29319919505397767626555414),(1149,120960776315013),(1150,1261030437799796756),(1151,963862685744357416),(1152,115460667506835),(1153,6937351691901245574968838457573383),(1154,1387176309222187028),(1155,27716763735),(1156,8265069183311872639112),(1157,3579091736498079531030),(1158,136904768675993),(1159,936832844864536709),(1160,8597155632980245651604),(1161,1139529467275935891),(1162,120960977436820),(1163,1013431976379195575),(1164,14899372174),(1165,1441184868859117585),(1166,202864056565808),(1167,68726725263408),(1168,2287643989510319243286),(1169,127558517104804),(1170,163282174902280),(1171,8302025743849005637831),(1172,89467262934521736195285028),(1173,1661854653530554376),(1174,972895731307806868),(1175,1771072099553707761684),(1176,1333091880732508185),(1177,24025653318),(1178,227054990180374),(1179,999899734134243473),(1180,180324604715016),(1181,53332622688304),(1182,1153045214363582679),(1183,14496768133),(1184,139104932864213),(1185,1121496924475981986),(1186,180876240011302),(1187,262472003526814762404569006124),(1188,139100368961689),(1189,1107994922022486151),(1191,138001327235220),(1192,59380204961830),(1193,950360137964732550),(1194,202864056467488),(1195,5839118384),(1196,118758464233607),(1198,136904768684215),(1199,24025980998),(1200,175928370511889),(1201,136354543149262),(1202,1117016417277452433),(1203,103366240837765),(1204,9335043388884110295188),(1205,124255820685381),(1206,9335074939371007557780),(1207,9187437930889862357145),(1208,124807187701924),(1209,124806717800596),(1210,53332152868905),(1211,3210102798083458121750),(1213,135252212621487),(1214,47831977173000),(1216,12282282047),(1217,210030747377758),(1218,14899667119),(1219,97318457376933),(1220,792725353370058887),(1221,53882378502182),(1222,9335065929974743187604),(1223,25636610110),(1224,138004548583588),(1226,136901949841586),(1227,860288145014530189),(1228,25389877416324768745963524),(1229,990910679573217461),(1230,136354408882380),(1231,9150693064829956669644),(1232,1720545485649223727),(1233,24698003536),(1234,1585320400853245984),(1235,12987070831176964505632),(1236,208915598762076),(1237,15089819494548301324294),(1238,13209264911147591983142),(1239,140754199961769),(1240,14020966716625668907040),(1241,10330559509787811454981),(1242,13209454077727453339680),(1243,15385147574503235821645),(1244,1153060607593136290),(1245,25636462686),(1246,210013029621815),(1247,990910129817288852),(1248,1477224662940590105),(1249,210014908981327),(1250,175930249535520),(1251,1333088032240345093),(1253,210013365477455),(1254,990909030104334517),(1255,118761684983879),(1256,25636094011),(1257,93698687811138376406851606),(1258,1819512527466668073),(1259,981902380337037398),(1260,999917878962176183),(1261,1747425245675167748),(1262,16980287669),(1263,139104865722574),(1264,9335115471767049961634),(1265,1819512527668027441),(1266,227057339187262),(1267,1333095729023189000),(1268,1531339877957410884),(1269,972877035583185029),(1270,122060287959111),(1271,936845489248256133),(1272,118759403757715),(1273,4612122919274463854624),(1274,2941239),(1275,14942340134597927993410),(1276,14610298741271156064322),(1277,1121517267924459668),(1278,130868249331327040462462984),(1279,123159329734855),(1280,12987070831177568526368),(1281,29319919473846178935898120),(1282,9297978721614351212598),(1283,2287666511357552099350),(1284,2287643989510520569864),(1285,27716960318),(1286,68723637878816),(1287,23690428510),(1288,563003286044188704),(1289,25636610142),(1290,990904630581035153),(1291,936845491261546636),(1292,959366238379032738),(1293,792713258406576263),(1294,194072191680574),(1295,959370086871089316),(1296,170427993702447),(1297,421967748591690496340042742049644080152580),(1298,196819158704207),(1299,655427),(1300,1117012568382750917),(1301,1711436586065690677),(1303,1139547610023657655),(1304,1139547610023387289),(1305,9335065929974743072916),(1306,32039854985043497655459884),(1308,61149193884737482958652527705921699881),(1309,227061433081943),(1310,74356907868128919201980564),(1311,27717525626),(1312,3579091736498750619656),(1313,37782510954696409440813088),(1314,972861642084851845),(1315,227055460081746),(1316,972895729294057607),(1317,1108004270019068038),(1318,26296571794562482562048004),(1319,118757524643975),(1320,24025776207),(1322,436899746758918176),(1323,135805256892580),(1324,122060555886739),(1325,756688860038086696),(1326,136901480038575),(1327,68725987008597),(1328,10268844165),(1329,117110136520837),(1330,1108004270019092678),(1331,815243901531111464),(1332,53332622893088),(1333,9445854485756329459865),(1334,25703579728),(1336,12148162693),(1337,47831977238545),(1338,1013430876867567764),(1339,97318054715526),(1340,47834124697608),(1341,9445872506202488479932),(1342,122058542735495),(1344,1139548160517742780),(1345,24093081662),(1346,47834460373014),(1347,4612122917624860639254),(1348,12617964804669589348377),(1349,1387141674270367764),(1350,1261061223655587860),(1353,68723973480501),(1354,24696717353),(1355,103366241099924),(1356,1013431976714764369),(1357,169880855437394),(1358,122059818131646),(1359,1950091627557437460),(1360,1139534415213011140),(1361,136903627317396),(1362,9445746397715736682641),(1363,1153058408905384089),(1364,1108004270019068111),(1365,136904298406036),(1366,136904097587413),(1367,92919001415825),(1368,7231938909799955103877),(1369,37781219506949421613187094),(1370,1441205211233591313),(1371,24696946735),(1372,67076786733126),(1373,1108007568822436055),(1375,999917878962151559),(1376,136904768684247),(1378,111225750602444116205338690),(1379,2932803),(1380,197366028582950),(1382,262472003526792244406432178222),(1383,8560307183028324827285),(1384,4612122918174616682551),(1385,1121531561441042585),(1386,1387190602873348146),(1387,9076798001593970188423),(1388,139102651064473),(1389,1153060607593439420),(1390,990910679572709523),(1391,549492487162036256),(1393,138554371571901),(1394,1013431976446263501),(1395,170427993702422),(1396,170427993726998),(1397,1396163716932083737),(1398,3014673),(1399,2695489),(1400,14496997529),(1401,436900846270660640),(1402,1121517267924459673),(1404,135254628827351),(1405,1333157302144147464),(1406,135252212498579),(1407,1153045214564941905),(1408,1121520012542247048),(1409,1139547610023272601),(1410,968378385771675814),(1411,1153058410315030681),(1412,135254091743415),(1413,9335065929974743187652),(1414,959366238378950809),(1415,1711436586065559597),(1416,14497259673),(1417,180326282944580),(1418,981901280825409620),(1419,9445854497302006997205),(1421,2150175605558518084890695901233196),(1422,981897982155882520),(1423,15237433991081979469849),(1424,999917878961578119),(1426,9150593984538441097364),(1427,222108462866476),(1428,436899746087698440),(1429,25636331607),(1430,56494705102122083274512523221138948116),(1431,10330361346455935025169),(1432,262472003526792244406432153644),(1433,972895729294188679),(1434,1139547610023649433),(1435,1013429776952729733),(1436,116010624778388),(1437,140754200477865),(1438,24696856624),(1439,136905708208297),(1440,1044959372592316565),(1441,25637412986),(1442,25636585527),(1443,1022438075987951764),(1444,1585320401457225760),(1445,210015110307927),(1446,208915598639157),(1447,12544348973408069525524),(1448,59378997182532),(1449,815247201072857241),(1450,136903694672041),(1451,549492487162134608),(1452,119311306506264),(1453,1121515609998917656),(1454,136349710721158),(1455,12876304794493026664514),(1456,262463237744553761983627837444),(1457,196819158351879),(1458,1134986279256858705),(1460,51177002013391246151768800441105793030),(1461,118758598451345),(1462,7181361200),(1464,14965989458),(1465,118758598451335),(1467,1008926177124515936),(1468,262470492037476332790507159556),(1470,24025391142),(1471,999917878961954963),(1472,1153060608667254963),(1473,999917878962143366),(1474,6247145584145743035067464222392326),(1475,119687567288493311217205314),(1476,8117526774614708363397),(1477,210030746452030),(1478,972861642084851847),(1479,8707881132868618190980),(1481,24026341446),(1482,1396149973036736553),(1483,6510272544),(1484,53332152868889),(1485,10330559516384411435016),(1486,196824862867519),(1487,1112516665537896612),(1488,24025980966),(1489,68725987065904),(1491,210030746648614),(1492,24025686067),(1493,180325746081860),(1494,11342651525),(1495,10268770437),(1496,119989097627488584571437060),(1497,2535563671855448907461402672087084),(1499,74356907868128917054619815),(1500,1842030525804879918),(1501,68723168157744),(1502,99517749035161),(1503,563003285439946777),(1504,1441205211233648665),(1505,1531274456545263621),(1506,92919001407633),(1507,1319612968828518444),(1508,1657368647431487533),(1510,1121518367435964569),(1511,135802303979684),(1514,74357129233564150579658914),(1515,13826056359),(1516,11806154924345126027285),(1517,6510272537),(1518,1585320401323090000),(1519,68723906371637),(1520,15384967400829514850329),(1522,119989023840511190087385094),(1523,25637642334),(1524,162730472685576),(1526,202317387923473),(1527,208915598762037),(1528,633900261816965561004399460437),(1529,6510272594),(1530,139100503318681),(1531,93098061247583763556368388),(1533,2150158270771006118241827434078247),(1534,1333091880732368901),(1535,227056332455986),(1536,1387137825308483604),(1537,891803995416363143),(1538,119688268305299409180672066),(1539,1711436585126035507),(1540,196817279442985),(1543,202317387923497),(1544,981897982156111924),(1546,28522151984),(1547,981897982156013608),(1549,139100369002517),(1550,6715299436706505596949),(1552,7231862348606625349765),(1553,1711436585126035509),(1555,837766848812695697),(1556,1819512527668027438),(1557,8264952076524132671509),(1559,103366375415977),(1561,792729751416569992),(1562,1008890439170834528),(1563,9335043388883439091857),(1564,1747420847360221188),(1565,105015642783906),(1566,105015642857634),(1572,100616858026146),(1573,210030746591294),(1576,1819664264366735404),(1577,14906689795530571989045),(1578,5838610440),(1579,9297848145815211638908),(1580,136349106233352),(1581,1477231810236170308),(1582,24026341483),(1583,1135044010866114743),(1584,100616253898804),(1586,136904298635417),(1591,122057670385806),(1592,3023169),(1593,3375121),(1595,196819158491183),(1596,123709890871443),(1597,233651590184968),(1599,1139547610023706840),(1600,1153058408033067177),(1601,391858251719172118),(1602,1261021641035644935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31441182ad129d 0x18fe1c984968723 0x1923cec19312ed 0xe46222805b0722) (w 0x26b2222cc6f0515 0x18ec31b85eb0cc2 0x12e402381068c6f 0xa3a083c819126a)) (q (w 0x14144b6814f0422 0x19bc1688a390566 0x14e439e81070bea 0x1c5c11286ff0eaa) (w 0x1fbc16841078606 0x118408382bb0ada 0x255c25e85d108aa 0x1dec062839f0ba6))) (q (q (w 0x32c38b82250eaa 0x34402d844901a6 0x41e1c880650e56 0x1bfc61d8b71029d) (w 0xaec08089d28ba7 0x16e43cf85d30e7a 0x1d5c0ed81b5013a 0x504095812d00da)) (q (w 0x9840b68183030e 0xe7c36b8449055a 0x89437f8065018a 0x41c1c8805b0e2e) (w 0xc84297874a8ba7 0x1f343da88910aae 0x2ff42dd85b90b82 0x1a1c5268025003a)))) (q (q (q (w 0x2ff22abc957073e 0xf64403801d124a 0x15b43ce80bb149a 0xaec4ab855708c2) (w 0xe7c29c8bf50e7a 0x1d543bd847700ca 0xe4402d8717044a 0x16e2e98107049a)) (q (w 0x240a083cba10aa9 0xe463cf879b0b3a 0x309a2abc5f50bf2 0x34437545bb848e) (w 0x16c439806500b6 0xe2c53689ba8b83 0x56c260877308ba 0x16c2e08b0300b6))) (q (q (w 0x170460d80648b83 0x8742e7406580b6 0x1dec20145c18442 0x241202dc06500b6) (w 0x143413b40658596 0xa4c5c2440389fe 0xeb448041c98392 0x1a1e2ae8b168ba7)) (q (w 0x305a3a5c3930925 0x120a3d3c4390896 0x384489436386c6 0x9ee13d81128f97) (w 0x9e23e9c06d1129 0xb5a3edc16902ce 0x2c9c3f7c2d313c6 0x21c0788144901b))))) (q (q (q (q (w 0x21ce04d814e9047 0x82c0ed487f88de 0xe3c63d859e8417 0x2c9a44ac4fb00d2) (w 0x240e16982d90442 0x203448181c71851 0x240e0398c02901b 0x23d2482c23704a5)) (q (w 0x77c16c491381c2 0x1f5a4a6c29904ae 0xb924a7c2990442 0xbdc19f8013002e) (w 0xc143ca495b85f2 0x6d2182c0ff00ba 0x16fc2fe896d97b2 0x89408b859f0b42))) (q (q (w 0xb4c15b89d492ef 0x4c400b497985b2 0x25de03689768263 0x25b2127c24f0369) (w 0x120a4b6c5ff0b86 0x184c32c88a107b2 0x554112897712da 0x35a4bbc06d0716)) (q (w 0x16361b985650b1a 0x219a394c0250e51 0x1f520c6c2c1031a 0x4823eac38b044a) (w 0x8a4355497f87fa 0x2540584993844a 0x26ee1d583ca935b 0x1664402879b0f5d)))) (q (q (q (w 0x1aea3d7c1130b36 0x13e442e49c980d2 0x22f645e811890bb 0xc5a461c8c3063d) (w 0xc5e446826b09ea 0xc5a1e3c3c7095d 0x2d8218bc6f709f2 0x40418b46f78476)) (q (w 0xc5a446c193062f 0x149218bc1930606 0x141c58549d387fe 0x1a1e27e868693ab) (w 0x29ec2a6849f13a9 0xcfc174449f8882 0x141c0ae801313ab 0x256c58587cb11f6))) (q (q (w 0x127c34349e38882 0x127e1fd84410a9a 0xb5a343c4f911bd 0x174210cc2bd0432) (w 0x1faa2e8c76309e2 0x1d8e16c82d30442 0x472516cb5f0861 0x1844784a3780e2)) (q (w 0x28e62b2860280c3 0x1392526c1031761 0x8417a4a538982 0x12c2537c31f0632) (w 0x22b21ebc4f507ae 0x11542e848ad8606 0x29fe5fe84c694f7 0xc72547c4ef0aa5)))))) (q (q (q (q (q (w 0xc2c49a4a91804a 0x99425c430b81fe 0x312a132c819126a 0x72255ec8190f6a) (w 0x200455b41c9846e 0x19a0e3c1c7043a 0xbdc1e84067844e 0x1296252825e9587)) (q (w 0x9a23c0c9770f01 0xf5e27c83d713ea 0x294a4bbc2bb0e0d 0x2bd43b049f58716) (w 0x1812529c4190846 0x24fc09280db1492 0xf9a565c3f70242 0x11542ac4ae19612))) (q (q (w 0x2bde13982e10566 0x2f5a581c4c50aa9 0x143c1f383e908e6 0x2c0c1598b1784ee) (w 0x27d433787b515ee 0xfe428b8a310ee6 0xfe428b8b169607 0x62c261898a962f)) (q (w 0x12d258ccb170566 0x11541f282fd1506 0xfe426184c51632 0x12d658b82b30316) (w 0x14f45658a530ee5 0x12d457b869b0f42 0x13041fc8b030efe 0x12d639c877b098a)))) (q (q (q (w 0x1dac3bd83f5145d 0x22643934a2f8e72 0x14fc515816d0522 0x19c42e187a1036a) (w 0x1b411284e70cf6 0x2d5426284c10e26 0x28bc3bd83f50efe 0x1ce43b584b50da6)) (q (w 0x294e5eb82e0945f 0x9da541c95b0795 0x131444e4acb8566 0x12ec0d3489d8a2e) (w 0x145c479897b04f2 0x22943bd41a78482 0x22963b585170df2 0x3143da84231155))) (q (q (w 0x69c41b889d0ec2 0x90428b86f90982 0x1dcc452877f0ef6 0x197c62e41a78ed6) (w 0x9e415985550d3a 0x20de28b84c504ee 0x115444ec38b15bd 0x55441b850f07da)) (q (w 0x227241bc517098a 0x20e41de489d898a 0x194c33a8ac49073 0xca41928327110e) (w 0x14d2192c38b0e9a 0x1c4a193c80f0976 0xc9420c8327119a 0x1d840688bbf0efe))))) (q (q (q (q (w 0x1c9c37c8455155a 0x20dc0aa889d05fa 0x34408943258ef6 0x1dcc0d383248653) (w 0x1dac25a86d3145e 0x133c51541a78e72 0x15ac602858c864b 0x282c2ea44b586e6)) (q (w 0x14a411a82530a6b 0x1d2e237874a8b1b 0x1d362378a9d0925 0x257241bc1570905) (w 0x186c12482790372 0x1454092807b00ea 0x1c8402d87228373 0x1bc402d86ec913b))) (q (q (w 0x275c02d8b14914b 0x112423684949157 0xcfc1728aa0919b 0x2cdc58a8013002e) (w 0x11ac552433f872a 0x282e22f855891e7 0x33c08c80210785 0x193c3e686590b46)) (q (w 0x45c00e81128043 0xa7414a8b30945f 0x20845178574953b 0x17d42fc879f0b3a) (w 0x26c429685c8954b 0x2c0e2b185509363 0x2c564ad843f0795 0xcaa58bc50f06a9)))) (q (q (q (w 0x3cc53a4b19883a 0xb9c17483e294eb 0x1cd402d87329647 0x173c33584d496c3) (w 0x2d9e22e85d089ab 0x145412687ff0cd1 0x27964f285f496df 0x1d725b8c0351681)) (q (w 0xa6c1684b7597aa 0x5bc1c484d496f7 0x19bc0d78a9509ce 0x9cc0c588d30b72) (w 0x24ec15982b7057a 0x2dd21c4c2250ec2 0x1d7c1c4845508ba 0x145437687671462))) (q (q (w 0x6e43868b6f0e42 0x9244ac861a8713 0xacc015827704e6 0x14541998121024a) (w 0xa6c0dc870d044a 0x6e65b787210712 0x10045ad8b670ebd 0x242a0dcc10d0372)) (q (w 0x89419943898606 0x246e0a8891a9217 0x2dbe1d284610f09 0x2dd608c80c50cd1) (w 0x5b42798325095d 0xc9614d825704a6 0x22964a086671149 0x2e460b281691779))))))) (q (q (q (q (q (q (w 0x6f4454807d0461 0x59c0b2801103a2 0x144c59f423183a6 0x8c625d82309153) (w 0x5431085150fb5 0x8c25d2c0110016 0x8c637f8ba504c6 0x17ac33086a3020d)) (q (w 0x18540c98b950bce 0x19245d282bb0462 0x5400580111722 0x2b92118c6c10dfe) (w 0xd2462d46c1872a 0x2e961a6842a9723 0xc6230bc61708c9 0x1a512ca250602))) (q (q (w 0x1e11a80cb01a6 0x12e25d8c0cb17c9 0x1d5a5dac19b060e 0xdb41884bbd87f2) (w 0x2f4620087f49797 0x248a435c7b510d5 0x19ea491c16b02ca 0x1b41128a9513fa)) (q (w 0x17c44728a2293fb 0x27444c7822109e6 0x2f0416988210aaa 0x17ec2f3859f0d3e) (w 0x8c40aa86f90dce 0x12ec37f46e78576 0x133c0b581650952 0x1b74373867509ca)))) (q (q (q (w 0x8c40aa838b13fa 0x1be64aa8b3c8dcf 0xaec37c821d0dcd 0x137a373c23102aa) (w 0x2c9a472c4a91246 0x2c3ab492393ee 0x4624aac011002a 0x1f6c310433d867a)) (q (w 0x4400580150dce 0x1bfc22e861f0a26 0x2bcc00880150016 0x1b9e11881550716) (w 0x5415d827d0c41 0x59c008800b02d2 0x1b9c4aa85130566 0x540058b670c3e))) (q (q (w 0x74447241678022 0x1b82373c16b02ca 0xafc4e848e5943e 0xbbc268879092ab) (w 0xa6c44c86e093fb 0x2a2250fc1650522 0x110c1e945678ace 0xd740468b8e97a7)) (q (w 0xb1c20c8019028a 0x3dc14d80d10c5a 0x5940e886490562 0x1c0c08681d702d6) (w 0x54008800b0dda 0xd3c05b41d78462 0x2da158c2fb06b2 0x12b426f835d06a6))))) (q (q (q (q (w 0x64c49842b18562 0x17e463085bd0c42 0x894163891b018a 0x75c1588019049a) (w 0x8c4086807f0c2a 0x74c37384bb045e 0x540e8816502d6 0x24ba1acc0110016)) (q (w 0x97c31080c50326 0x5441ac8291143e 0x5a40eb82b10032 0x8bc381816b02ca) (w 0x43403f81d103a6 0x12ec30a82250462 0x4400580150dce 0xa4414d88e48033))) (q (q (w 0x9d20b2c16502d2 0x58415986210a2a 0x89400c81650666 0x1c0c37384bb0c2a) (w 0x4400580150462 0x5960b189e28033 0x59c37a88a50031 0x13dc236853a8033)) (q (w 0x10d424a416784ce 0x8a40a882d882d3 0x7460a88b2e82d7 0x1d5a0e9c44314e9) (w 0x4400a800b0032 0x144c1fa83e28017 0xba4173846d0eae 0xfdc40b40118016)))) (q (q (q (w 0xb9c5de83e8802b 0x1d5a00cc00b05d2 0x55458e80190a26 0xcd419d801116ee) (w 0x1502008c00b065e 0xa743f54019883e 0x8d455941d78ec6 0x120c38f864c845f)) (q (w 0x1a9c22a8b770716 0xcd4173833b07da 0x4400582e9065e 0x17437b42758a26) (w 0x45c517882104d2 0x1b2a158c59d0bca 0x144c00582e905ce 0xfd443e8b7686b3))) (q (q (w 0x1a8432a851307d2 0x188415d83590ab2 0xcd4173833b04ea 0x4400582e9065e) (w 0x109c4fe40118eae 0x324067857084eb 0xb9e22183ca819f 0x2e6a1acc3f1079d)) (q (w 0xbac0f943cf80da 0x7ce005832f05ca 0xf2a26fc4df0959 0x108c23e453b87de) (w 0x1b2e20c89cc8bcb 0x186c4ee84bb03e5 0x275c126860502ee 0xcec19783350022)))))) (q (q (q (q (q (w 0xa3413b41f38016 0x14541208511051b 0x185417583170c42 0x188c0f983fb1616) (w 0x275c17282e912de 0xcec19783350022 0x1b2c34446e78016 0xc0c18f860f0ca6)) (q (w 0x1b43738b770716 0xba4172896f0c46 0xcbc19a801113ae 0x7cc30a800b0676) (w 0x188c455828c8c47 0xcd4197833b0022 0xba428a82410a22 0x2c72146c2eb0016))) (q (q (w 0x1884181888d18ca 0x275c0f98615051a 0xcec19a832f0022 0x2fcc5bb41f38016) (w 0x186c4eb839f03e6 0xcd419d80110c46 0x2f7a0f9c00b065e 0x18740f9864905b6)) (q (w 0xcbc00889d700b6 0xa36005833b066a 0x275c30285c5135d 0xcec19783350022) (w 0x62426f42db8016 0x9cc15983328313 0x8940c481cf0352 0x188416d86150536)))) (q (q (q (w 0x192417282eb051a 0x275c02d861d03e6 0xcec19783350022 0xfec17341898016) (w 0x2c17482e503e7 0x275a0c4c1890c36 0x6245bb801116ce 0x2c19d832f066a)) (q (w 0xa361fe8bd28313 0xf9a0c4c1890ead 0x132c08c42db88d6 0x217c5d542e5822e) (w 0x472173c39f0776 0x1c430f42eb81ce 0x1ec30f433b80ee 0x159c3cc44cb80ea))) (q (q (w 0x244413044df873e 0x128c29145118a46 0x18161e985010acf 0x121230dc5011221) (w 0xdc40574621884a 0x8940d74371816e 0x1b2e14d88828c47 0x2dea373c2250df1)) (q (w 0xdf447c46ed844a 0xd41ac46f788b6 0xf2a01cc3a90072 0x11cc4ad4359889a) (w 0x205e03689e68e3f 0x220e02e8047022d 0x2236226843b0019 0xa2609f82890289))))) (q (q (q (q (w 0x171a1a1c34305e9 0x119c55d45c786fe 0x22ae238895a914b 0xa32472c43b0799) (w 0xffc090428d81d2 0x7840ef825691f3 0x24be2368b829223 0x27ca4b7c4011621)) (q (w 0xd4460849cd88ba 0xd8a4ebc41106de 0x1edc4c749e382aa 0x126422387ac8f6f) (w 0xa545e381748933 0x150c00f81e51442 0x1e840d981af180e 0x19ec33885eb0b86))) (q (q (w 0x7960c98225181e 0x15bc63b84f71441 0x6bc00f81750b5e 0x17ac2e188190366) (w 0x64c112867b0cde 0xe541c98c108f5b 0xa543d68a9493cf 0x134c1d9837b0e4e)) (q (w 0x894393837b03ca 0x79424c8a6a83cb 0x106420087f50e36 0xaec44d8455092a) (w 0x1c6c55387050326 0x22720f2c4010fea 0x794396853712de 0x64c5be883083cb)))) (q (q (q (w 0x2bb45b586ac8933 0x1c14200869f0cea 0x17ac34e865f0932 0x1cb415d898f0d46) (w 0x5623d6c1e50aba 0xa74576857f0b4e 0xccc506866f052a 0x63c4c08225157a)) (q (w 0x169e08687270316 0xdfc15e82b71065 0x2a54273898f1656 0x2064330866f0d3e) (w 0x1c7418185a70972 0x292400845a7844a 0x20c636d893f024a 0x12ec38285a70e46))) (q (q (w 0x11dc3d6871b12ba 0x7942ae872d0802 0x169e0bb872083cb 0x9f23d6c0db1555) (w 0x12c40c582fd1026 0x8742f848138966 0xb5c16989d10442 0x199433085ff0d3e)) (q (w 0x226a4c0c2bb0e4e 0x2ab24f9c2bb0326 0x55457989fd88aa 0x287e1c58b670e46) (w 0x144c50f8ad30d89 0x292a50fcb670e46 0xacc15d871b0ff2 0x144c1f883a9143e)))))))) (q (q (q (q (q (q (q (w 0x7ea50fcb670e46 0x194c10b86751346 0x268e1c5888714aa 0x23c4d18419051d) (w 0x5e43628155054e 0x924525801107f2 0x203c13b85090a1e 0xaec38d87f9005e)) (q (w 0x144c39686e10566 0xc9a008cb670e46 0xac2047c72d0dc2 0x1a8c34e85a3067a) (w 0x2ed42e689ab13a2 0x1be44c08221043a 0x27e422f86ef0e36 0xe2c579842113ee))) (q (q (w 0x106404787270e3a 0x23e50f87210022 0x2eb452c8b731645 0x106404786c507f2) (w 0x2d9c39185130dc2 0xe2c0088af308aa 0x1fc417783ba811f 0x1ed42aa89d109e2)) (q (w 0x874327864d0f9a 0x206c52a84850442 0x5e61c58af308be 0x1c84393871d011e) (w 0x2daa008c011143e 0x55c36286ad07f2 0x2d9c391801102aa 0xe3446784fa8023)))) (q (q (q (w 0xc9e1c58a94811f 0x24c41dc888305c9 0x1b40aa86d50232 0x8941c5871d0d8a) (w 0x19ec2e185a30e0a 0x1c6a172c6731082 0x197c3ec433d8576 0x1fcc39147d98bd6)) (q (w 0xc9c1728a548fe7 0x554382838b044a 0x62c57b42e58d8a 0x233e4f98ba70e36) (w 0x30240c582e10e35 0x11541f282fd0972 0xfe440c87b5119e 0x1c8c19382e50cde))) (q (q (w 0x46008870516ce 0x2272172c22914e5 0x44392872d1282 0x1cb400887250cce) (w 0x304418689528023 0x229444ec3e707ca 0x1ef438d837b15ca 0x144c00886e113e6)) (q (w 0x233e382822507ea 0x185c572840b1139 0xd9438d84d106f6 0x19d424c84e709d6) (w 0x1b8434e869f0cbe 0x4423b87270e3a 0x8941fa851307aa 0x1c6a24cc8cf0e0a))))) (q (q (q (q (w 0x227615982bb15c2 0x263c35185eb0931 0xfd42898011113a 0x14e1ba80528933) (w 0xfd41fd85a70e45 0x108c5ab43758e4e 0x169e1c580110a52 0x22760088529141d)) (q (w 0x221a308c6110971 0x11cc45547d38fa6 0x1a72467caad1157 0x1f662aa86a30fb2) (w 0x1c8a2d3c5a70e41 0x2c54608498196ce 0x9ee13d84849347 0xfb24d1c4671345))) (q (q (w 0x1742b54a0f8a2e 0x24643244a1f80c6 0x275c056807700e2 0x1c9418188448c93) (w 0x10641bd86ad02ae 0x192602c86490e4a 0x28865e580950291 0x1b144f382e50d59)) (q (w 0x1fcc21b872b03ca 0x1c94245848f0e56 0x11dc1a883968917 0x144c1fc8aba891f) (w 0xfc41d483e28fe7 0x134417a4a6b8a26 0x159427786030a7a 0xc6402e8063120e)))) (q (q (q (w 0x210432787a1108a 0x19343cd83a70ca2 0x241e1818155090a 0x241a53ac7870fe1) (w 0xe5c19b8453076e 0xd4420c837b0e3a 0x4424584770a72 0x192409349078e56)) (q (w 0xcdc22980e907fe 0x14e41a8848b08ee 0x241c362872b0022 0x49c247848a824f) (w 0xcdc5358452824f 0xe62247c35113fe 0x104c1f684151442 0x122c23b848f1822))) (q (q (w 0xd444eb80110a72 0x49c391872b0a26 0xcdc23b8396824f 0x119c55643518662) (w 0x2af41b48a348733 0x1c8c17683190c12 0x1cac1fd83991376 0x102c1bd87270e3a)) (q (w 0xd4439284d109a6 0x1caa1b4c721024e 0xc0c391846714d6 0xd44392836905fa) (w 0xc0c5a843698e42 0xbb41bd83990e46 0x49e09383fb1376 0x1cac09383510e49)))))) (q (q (q (q (q (w 0x2e2a093c72106d2 0x1caa1a8c8190f6a 0x12c2093c1270022 0xe7427a83e305fa) (w 0xbcc01183be86d3 0xbbc46c417582ea 0x117c1be847c8733 0x105628b8afc87c7)) (q (w 0x211a245c46b1345 0xfa41f382fd08aa 0x123e22188fa87d3 0x2ab2324c0e9023d) (w 0x14e41d485610916 0x122e395857d0022 0xd0e18f83430639 0x1caa2bec0950165))) (q (q (w 0x26fa245c48b07e2 0xaec55a48d985f2 0x268e15d82d6920f 0x26ee593834d0b95) (w 0x155429f854108c6 0x1ed434a8b2b1426 0x26fe29485d50bbe 0x82e14381ed0415)) (q (w 0x143c17e8b9304f9 0xf6a143c3e707ca 0x275e40c879b1266 0xc8e21983230859) (w 0x522216c8ef0e85 0x1c3a219c12f08d2 0x3bc0c448ef97d2 0x16c36749ff81be)))) (q (q (q (w 0x16c3874a218d9a 0x16c3b74a358e1a 0x143c1ac4a6b8eca 0x10d421f8c1686b3) (w 0x96c1228188886b 0x2c6a12dc261030e 0x2d2423f8483083a 0x2ace4528b3688ff)) (q (w 0x9ba3e0c7c110f5 0x245a137c39f0202 0x11c43f94ab588da 0x127e2ae849e8fe7) (w 0x2f7a324c3fd0c91 0x114426e4a939526 0xcfe1c9833e89bb 0x1bda26ac4c109a9))) (q (q (w 0x54c04746f785fe 0x54e5548a3c811f 0x26c251ec2dd16d1 0x145c40949a99352) (w 0x1e1b980069027 0x26c636c80d10e59 0x1d3c11f8bff0655 0x28ac07f80fb0202)) (q (w 0xcac26084c50396 0x340c441cb8e9e 0x2b4e097812b047f 0x2b86295840d0a81) (w 0x46408b80fd1355 0x117c4fc832b143e 0xa0c140826895cb 0xa0e0708adc8503))))) (q (q (q (q (w 0xfdc092804f125d 0x24f419f492f802a 0x139256ec4490936 0x103c30b4af789aa) (w 0xde410a84c8881f 0x124a10ac30d029e 0x5a21bcc39308d6 0x56c3b3416988d2)) (q (w 0x1c643bf896f02b7 0xfec0ad44c98ee2 0x1b64080873f12ba 0x1dc438c877f0992) (w 0x2a9a0adc7190976 0x1dc438c877f0b8a 0x1cfc0b687e88993 0x12ec4d78b3b14ae))) (q (q (w 0x1f3406883bf05da 0x18cc2e281770bbe 0xe7c3bf88df0c76 0x1d9c26486d90e32) (w 0x320a264c77102b6 0x1cfa1ebc2bb07ae 0x1dc42e883d716aa 0x56c38c84c907f6)) (q (w 0x144c1fa8b3e82b7 0x2ab20adc71902b6 0x8a44d144c988da 0x18dc3c245c582a2) (w 0x295e1cf81930606 0x2a9e111806b12f9 0x27c430e4afd82b6 0x2bf435e89eb149e)))) (q (q (q (w 0xc5c0ad49eb8802 0x2bf61cf879c93e3 0x118430788070639 0x2e5452b855b0bce) (w 0x31408f80590606 0x1cb411a81910efe 0x1c02585c103073e 0x295c2ad825908c2)) (q (w 0x2c2c1cf81930606 0x8d40c8877f0206 0x2bf40ad839f0e5a 0x1b644f582bb02b6) (w 0xc5c36c419193e2 0x6443b3896f0ab7 0x10042ad419182b6 0x1dc40c8c15b0322))) (q (q (w 0xf9c22a89f28ab7 0x144c0ad861d0762 0x100409247018802 0x13c49f870092df) (w 0x156c200896f002a 0x1af44be87708ab7 0x49402c80711492 0x894090893f18ae)) (q (w 0x56c200855b0e7e 0x16e44fe85828ab7 0x1dc411281931262 0x156c36c815b0322) (w 0x14bc0c987d88b07 0x270418e837f100e 0x3e423683e505fa 0xfd4036877f01fa))))))) (q (q (q (q (q (q (w 0x56c2ad86d90576 0x1d9c0c887711122 0x178413645838b06 0x8942c181931262) (w 0x56c2ad86d90576 0x198c0c981668b07 0xfd415d85830bd2 0x59e0ad81910ee2)) (q (w 0x443818c3d0f15 0x6460b3873f0a2a 0x160e1cf88c71159 0x1e142068463100d) (w 0x18243e6879b0f66 0x201a2f0c39f0c16 0x17844e0837f1012 0x1b642c1877f0606))) (q (q (w 0x3ec07f815b0ab6 0xfd43b8815b116e 0x1d9c2ad86d901a2 0x24c20c8c19107f6) (w 0xacc0c58abd0b72 0x1dc43c585e184f2 0x156c36c82410992 0x59c39f82250a2a)) (q (w 0x178413b44c982b6 0xd2c26a45e1844a 0x22b427381c70526 0x17d4304866f05a2) (w 0x7740a782b3157a 0x91c30e81db012a 0x11844c285e10492 0x213c2e886bd08aa)))) (q (q (q (w 0x1454381875912fa 0x1cb40ad822500da 0x1cfc2ad86d90992 0x71e0c8848f02ce) (w 0x1dc21a5ca390685 0x59c39f81c7156a 0x14544a58826838f 0x11b435383e50a1e)) (q (w 0x1cfc0c8815b035a 0x19a44d8419182ce 0x1d1a247c515018a 0x17442c180fb01fe) (w 0x1cb4036884f116e 0x1dc40ad877f0482 0x71c3b3848f0322 0x156c36c81670e7e))) (q (q (w 0x14542f0815a838f 0x59c39f81910ee2 0x56e0e3855b0db2 0x26520b3c12f082d) (w 0xdf424141918492 0x56c3c141c788ba 0x105c5b38778882f 0x123e0b88574882f)) (q (w 0xef41d083a3100d 0x90441244c98786 0x160e1fc8af08ab7 0x178620b87710f06) (w 0x171a1d1c3a30731 0x1cc431045c78742 0x1cec22d84570656 0x18860aa89a68c3b))))) (q (q (q (q (w 0x1c82259c18f0965 0x1c6a35ec4230916 0x8ec5034701862e 0x2a9430e4703852a) (w 0x17f40cb872d8caa 0x40410e8bc11242 0x1cb42fe419782aa 0xac4328472d8202)) (q (w 0x1c0c3ba85cf0c3a 0x1c6c0cb810102aa 0x65e393871d0022 0x17d42fc83910e59) (w 0x1c743938155032e 0x65e38d81010022 0x362158c1010aad 0x44c020804304de))) (q (q (w 0x40028101022e 0x9a402588ea8003 0x16643cf879b04da 0x8740e6858f0002) (w 0x1c0c158877505ae 0x1a1c13440018202 0x162cc879f0f36 0x1e7c3cd88eb04d1)) (q (w 0xe9c43a823c8083 0xb5c10e85c90ad6 0x1c7418180410bea 0x40028a2f0e06) (w 0xa7438d81010e4e 0x2b8419540058022 0x1043d084d106ce 0x17dc552888b163e)))) (q (q (q (w 0x281c16984f30bea 0x1c743938001000a 0x638d81010022 0x110c249812713cd) (w 0x1c12002c3b707f6 0x1a02020c7010dd6 0x104390800508aa 0x1c9400081510d5a)) (q (w 0x6008871b032e 0x2d5438282251419 0x61fd80010022 0x40a880050d59) (w 0x9d45fd400194f6 0x16e431284610366 0x174414a829d0d16 0x1c9c181833306a2))) (q (q (w 0x4411289570e3a 0x1b14000806d0e42 0x5dc382404183ca 0x1c9c00087210082) (w 0xcf2000c1e50d8a 0xdd4020c4bb12ba 0x2a7429f40d98002 0x139c33887a1136e)) (q (w 0x255c2e884611066 0x49e29482bd056e 0x1ab439084550009 0x1c9c53981270ba2) (w 0x8940f286c50e3a 0x400880d90e0a 0x1c8c23684988003 0x21401440058002)))))) (q (q (q (q (q (w 0x33c50f817505e6 0xda42d8856b0b0e 0x17242e6882104ea 0x17ac3e687a10cbe) (w 0x1a740a881990336 0xa5414e86a30d36 0xecc4c78a0d0fb2 0x144c38e872708da)) (q (w 0x122c39080110a52 0x1c6c0f286c50082 0xfd400284bb12ba 0x279a014c0010e46) (w 0x33c2e64085914a 0x106429683bd01b3 0x197c1b480850926 0x1a740cd87cd0f42))) (q (q (w 0x11b44c787d90d36 0x14a4289871d0e4e 0x10424587210022 0x1425d895d0e36) (w 0x1b14000872307ea 0x1ab4110821d03ca 0x20ba000c0290452 0x287c2b889a903ae)) (q (w 0x2a3408b80c900ba 0x193c2ff85a30f42 0x42002c8870cb2 0xa600087250d7a) (w 0x115400085a70e49 0x27b442240418916 0x2112042c38b02aa 0xba417e80770be6)))) (q (q (q (w 0x1b841f383e50db6 0x439280290a26 0x1b140208b2100b2 0x1040148059010a) (w 0x49400087250716 0x1b14036808482eb 0x22a4382802902ea 0x10600087250082)) (q (w 0x216196833708a5 0x26020bac5ff1389 0x10600087250082 0x439286310021) (w 0x1c8c1ff87210606 0x21f20bbc04107f2 0x1c9422e8155113a 0x269457241978002))) (q (q (w 0x17ac2d186551042 0xaec5a286a30d42 0x55438e87270e36 0x1c9422c80110a52) (w 0xae45e041cd8002 0x1438585c9043a 0x19642ff86e30042 0x221c32787a10a5a)) (q (w 0xbfc423400582aa 0xe943e841d786fa 0x65c36241e588ae 0x12ec62f419782ee) (w 0xaec0e6886c847b 0x14e4294823d0e36 0x1c940bb86c502aa 0xfc439080290002))))) (q (q (q (q (w 0x4402081970e46 0x1c140368b28839b 0x5dc3628155039a 0x1c8c01480010e4a) (w 0x33c62841cd832e 0xa743e687b50992 0x188442a864f0c9a 0xc1c1c5852902aa)) (q (w 0xa41f887210602 0x4400087250082 0x1c8c0e687270e3a 0x60bb86c5032e) (w 0x15ba008c0e51489 0x23742a740298572 0x5de17a831a8083 0x32120cbc0630641))) (q (q (w 0x78427341cd81fa 0x26ac325423d8a7e 0x6000872a84df 0x4a158c349112d) (w 0xa1215cc8a505b6 0xa16298823b057e 0xb6e4b88acf04c1 0x245217ac5010cd1)) (q (w 0x8743f8432d8876 0xcf61f184c8866f 0x1dc21a4c95f0aa5 0x108c1de4375882e) (w 0x57e068815e8723 0x1bea229c70b13f1 0x11a40b34457817e 0x6643ee820682cf)))) (q (q (q (w 0x81a245c2c10406 0xb0410181991342 0x6a453b8c328407 0xb060268272840f) (w 0x202a24cc5e10db1 0x155e20c854510a2 0xb622c3cbbf0d8d 0x217412845818b02)) (q (w 0x1a8c34e85df1076 0x217c1e1458f9696 0x17ce14987968b4f 0x187610c8c2912f1) (w 0x2e12310c1b90d99 0x28aa318c253018e 0x56c3bc464b89e6 0x1a1e02d87688d03))) (q (q (w 0xf82356c7c91455 0x244c0c446bd9112 0x27dc40646c59046 0x1bae1ca849a8dc3) (w 0x184a380c4490aa1 0x1ac0ab879312da 0x1c1614e85ce8e07 0x124a325c64b04a5)) (q (w 0x305a38dc46d1566 0x1bdc30c471d872a 0x1bde0638111143e 0x5121f4c06d07d1) (w 0x3cc3344721915e 0x21343f1878c8e47 0x105a393c45d0e4b 0xba2395c05b169e))))))))) (q (q (q (q (q (q (q (q (w 0x4608f801100e2 0x1c61ff8b390799 0x47e1d483f10795 0x281c44280231499) (w 0x8d4131872f0d96 0x11c00343cb8536 0x1a542f58ae9000f 0xa6c15d882910f6)) (q (w 0x9a40038266808f 0x1b2e2f58007846a 0x2392343c6870ebd 0x158429b472d8756) (w 0x160e2c180008a6f 0x1292006c00d13a9 0x8fa1e2c50f078a 0x31e421b823f8026))) (q (q (w 0x5c11f44a5888e 0x1bac49e88f3002f 0x1bae1ca8492847f 0xe6a002c4230009) (w 0x24569813f010e 0x1cee4d28b788e63 0x123a3c9dd0001 0x32002c2630e5e)) (q (w 0x114400b400d8026 0xa4c4424759887a 0x10e422580168ecf 0x112e5df875c8873) (w 0x1e623bfc45f0991 0xaec294829b0a6a 0x1b9417683248a6b 0x1a8c34d85df0f42)))) (q (q (q (w 0x110c14143258536 0x8be15d822e8f1b 0x221228ec55d0a39 0x188a3c9c2350576) (w 0xad401446238326 0x256440f82528053 0x3140ee8189137e 0x26143d68629127e)) (q (w 0x115438385150242 0x1c2414d85d11526 0x1a0420086dd0e26 0x215ac47700b6) (w 0x100415a862995e2 0x1eb63a5895a856b 0xfec221872d07a6 0x1f2621780008f67))) (q (q (w 0x3143d9870d01a2 0x174438747dd8d86 0x207e22a846d0fc7 0x4bc21980ab027d) (w 0x1d2c24986c1182e 0xaf456681268157 0xc942e885550d72 0x2ac1fa851b0e1e)) (q (w 0x44538419084e 0x1a0429487130e12 0x10bc40f84770aba 0x2aac3d9870d0d86) (w 0x10045278a5a8157 0x9e416281a8864b 0x185412482770f67 0x2bc33a88e29047))))) (q (q (q (q (w 0x263c045869f0162 0x9e41598c3b009a 0x7ca412c09504ee 0x90407b84430f5a) (w 0x25421988250a1e 0x1a0436e8823001e 0xc9428a84770aba 0x1e5c19b84ea83e7)) (q (w 0x1a2c2ea866f053e 0x1c3c2e8886b08c6 0x107c249871b06f6 0x229c40f8419084e) (w 0x438682070536 0x3bc07880310056 0x1c4c38481f30012 0x11dc2ae86810a52))) (q (q (w 0xc619286c30a2a 0xa6c10b81270665 0x438680b70e1e 0x3c401583f50922) (w 0x1c4c384803101de 0x2aac3ee4031810e 0x14e42b080310156 0x155c5b881448063)) (q (w 0x1ecc20141278a8e 0x1c3406881270a1a 0x292c0aa83f10a36 0x1c3c53089530d86) (w 0x1c44000838b16ce 0xc438c855d10f2 0x21c00485150dba 0x49e0f781848063)))) (q (q (q (w 0x12b4282850b02cd 0xdc01a8a3515c6 0x2b4c398814301e2 0xe4c1ca8b37094a) (w 0x17c201bc0870012 0x19945c541858502 0x2ab447f41f38d46 0x57c3d1870d08aa)) (q (w 0x10d4541415f8a52 0xa064378a12840f 0x47a192c4d114dd 0x2f743874435889a) (w 0x142e5b3870e895b 0x132228dcb970e1d 0x24b22a3c4f514a2 0x1a64000455785f2))) (q (q (w 0x18c06681148be3 0x6640cd80d88d33 0x2bc0278bca81b3 0x1c6e029808b11ee) (w 0x320a3cbc88d11b1 0x1b0a3d6c101073e 0x74c00047b382aa 0x207e079800083a7)) (q (w 0x248c14048258536 0x1b8c1c5842302f2 0xfe4361882f82aa 0x1c3421187130e12) (w 0x1c4c384882e908f 0x1c641a0870d0846 0x14de23b8536905f 0xb841f28055104d)))))) (q (q (q (q (q (w 0x14dc361482793b2 0x87432b482f905e 0x17fc2ef82d91222 0x280c32c806300ba) (w 0x2ab41c584550906 0x3140aa87130e12 0xfc41d48355104a 0xd5429b86c3103e)) (q (w 0x1c6441783f10752 0x10be2178706905f 0x1c3c40f80011732 0x10be080842e909f) (w 0xf4a427c82f109d 0x140429184a3089a 0xffc58b8355161a 0x207c000884f0d86))) (q (q (w 0x213e1ce8ac28947 0x183c18e485191be 0x23c445e859f004e 0x18643a78a1f019a) (w 0xd0438987090656 0x213c3c348558536 0x11340aa885110aa 0x792427c3a70606)) (q (w 0xc0c42781e5883a 0x1bdc08b484f82aa 0x3ec42a48518226 0x168c32681c710a2) (w 0x794427863b0f36 0xd0438987090606 0x1c2450f484f82aa 0x1aac04689ac90a3)))) (q (q (q (w 0x2e1c241837b014e 0xd04389870910a2 0x72a053c05901f6 0x107427c801f0f0e) (w 0x1e842bc825304ae 0x17d42fb879b100a 0x8dc2e441cb8536 0x19642ef82531222)) (q (w 0xb6410080a710a2 0xa6c0aa81cb109a 0x3ec38487130682 0x8dc1008a74814f) (w 0x107442682d909f2 0x1e6c2fe8253129a 0x16642d088050af2 0x16860aa829b0b36))) (q (q (w 0x168408980a70231 0x31407880e10c2a 0x1c4c3848155109e 0xbdc1e940a78682) (w 0xffc07480e1889a 0x128c38780a70d86 0x1c3a053c82f0e32 0x29c386882f14be)) (q (w 0x23fc50040a78e32 0x1cac3e6864f02aa 0x39c00044a38e1e 0x15ee14d857a8e57) (w 0x1c6421180e70002 0x3a438640e7818a 0x11c460b40e781ce 0xc3453347879552))))) (q (q (q (q (w 0x2be460b847307ca 0x29c38c8bbf0002 0x20be28980e70d86 0xea428987871559) (w 0x1e1e417870d014e 0x15e2270c4e10001 0x207c2cd85a1084a 0x209438787130e12)) (q (w 0x20be06284a30e1a 0x1ab60f186ad1299 0x15c4184801f0b1d 0xb643568b270fe2) (w 0xaf420e84250396 0x207c39389cd056e 0x46407f80fb0a52 0x1c34412882f0226))) (q (q (w 0x1c4c384870f0946 0x111207fc155018a 0xfc442344a3812a 0x39c36180ff0f0e) (w 0xe0c405458f8e32 0x1c34211858f05de 0x55407f878707e2 0x1c6406280e70d86)) (q (w 0x1b6c008815281cf 0x55435586c307f2 0x3fe28986dd02ae 0x1c1a0a9c5130cd1) (w 0x229c0a98713000a 0x1c6421185370d86 0x22ea0a9c70d01ce 0x305a2c7c6890716)))) (q (q (q (w 0x2ab4208878788e6 0x39c0a989fb014e 0x916122800082a7 0x1c1a417ca430fa1) (w 0x211e14d851915a2 0xa441ff87e70a21 0xe74217882f0d86 0x418187d10d7a)) (q (w 0x1aac51b86c28a23 0x1af6288815702aa 0x1aac36183ff1719 0xa6c417815702aa) (w 0x1b0a35ec3030d7a 0x55c0aa86ab121e 0xa6c423882f0c2a 0xdde1b7837708aa))) (q (q (w 0x211e0aa88f90d85 0xc0c35e83770a22 0x1c6420c8411182e 0x54c38780e7014e) (w 0x18143dd437788aa 0x1c600083ff00e2 0x14041e985671671 0xe222b3c001079a)) (q (w 0x211c03886c3085e 0x1e52038c4550002 0x4621c4c7af0dee 0x5da2d0c1550b42) (w 0xdf40e386511082 0x15942ba86030656 0x3ec18285a1019a 0x79441784250712))))))) (q (q (q (q (q (q (w 0x5de14d830302aa 0x71c049836b0ca5 0x162430c820106fa 0x1a450f884d05b2) (w 0x3ec0bb81110396 0x20bc18284250712 0x1b0c181815503ca 0x1154389870907fe)) (q (w 0xb62034c29b076e 0x3342d081cb0d5a 0x10943f8832b0e9e 0x1c9c15b82bd083a) (w 0x1c4c384815f0a52 0x24e0aa83610536 0x33421282df0711 0x2a1c3d787c3018e))) (q (q (w 0x1c4c38481550126 0x5ca049c29b08aa 0x35c11c825103be 0x44619585910b6a) (w 0x185442b81230e0d 0x1c24088801b0046 0x8e361829b0e26 0x4464a687cf04a5)) (q (w 0xb4c16c82010046 0x109431d85ff0bbe 0x1c2454387c307ba 0x442011c29b0e26) (w 0x2a6c16982d90402 0x115438787130e12 0x17d2088c3cd073a 0x57e1e6839d148e)))) (q (q (q (w 0x5de295841d0f45 0x5dc387815f0221 0x2d22088c4550536 0x115408884250bae) (w 0xc0c3e841118536 0x25dc1e5415f884a 0x6c30a81230e0e 0xcac30c859101ae)) (q (w 0x5dc08880bb02be 0x115438987090046 0x143c280829b076e 0xeb404986c306c2) (w 0x6e38783cd073a 0x6c0ab80110d55 0xeb460b80930d86 0x1a41e6839d0756))) (q (q (w 0x1c6436e837700e2 0x54c38780e7014e 0x4452f870c8023 0x460a9870f0e32) (w 0x1c3442381530a35 0x6e38c80e70846 0x55436180e711f1 0x1b0c51b86148047)) (q (w 0x1a60ab86ab02aa 0xa2417382ed1561 0x243c057837b03da 0x1a403b80871192) (w 0x8c386808514b2 0x1c3c00884770136 0x1aac00d80e702a6 0x8e0aa86c302ae))))) (q (q (q (q (w 0x1a60a6820b015d 0x1b7443086f30e0d 0x22d432784ac80e3 0xec05b82ed06f6) (w 0x26403881f103da 0x21c09e829100d2 0x4bc35586dd00ee 0x92c061403b8e1e)) (q (w 0x25404c84130c2a 0xec082814903ea 0x55c35586dd0e1a 0x305c09781550d86) (w 0xec1ff872c8077 0x5543618023182e 0x54c07380a70e32 0x2842008c01b0022))) (q (q (w 0x1c640a9801111fe 0xc0c14d882e8047 0x1c3c47f870d0a22 0x39c38c801b0022) (w 0x305a008c1530046 0x6e2368af90d82 0x53c360809515a5 0x1c82011c87f0296)) (q (w 0x82c0a3403b81e6 0x7b41064071826e 0x1fa042c139016e 0x2ca03fc09514b6) (w 0x1fc09c86dd00e2 0x2b42194071810a 0x1fe1c98395182e 0xe040988ae31321)))) (q (q (q (w 0x2645338615054e 0x11a403f8069012a 0x1c41ca8393182e 0x1a636e813b0272) (w 0x2038c25d0001 0x1e2c000407f8302 0x24e0768000810b 0x2053c25f0001)) (q (w 0x93407b40ad84c2 0x35e07780008187 0x206fc0df0001 0x38c00040dd81ba) (w 0x39e07a800081c7 0x2076c2410001 0xa8c00040ef8486 0x3d60be800081e7))) (q (q (w 0x207bc1830001 0xab40004105830e 0x4c63fd80008223 0x229a09bc8990001) (w 0x19a4000413b849a 0x5362bb8000827b 0x20afc8af0001 0x259c000417d90b6)) (q (w 0x60e45f80008303 0x20c3c2a50001 0x25c400041c792f6 0x77e4b980008397) (w 0x20f6c75b0001 0x299c00041f19432 0x806154800083eb 0x2106ca970001)))))) (q (q (q (q (q (w 0x1f7c000424194e2 0x20e04180008487 0x2125c7e70001 0x2e24000425d8dfa) (w 0x9865e7800084bf 0x2075c0eb0001 0x934615428997ea 0xa8e3fb8000849b)) (q (w 0x2152cc2f0001 0x2e7c00042a996a6 0xb7e4a48000855b 0x2173c8150001) (w 0x2dd400043059902 0xbae175800086ef 0x21c0c9ff0001 0x298c000425b84b6))) (q (q (w 0xf2e2ad80008713 0x21eec5e10001 0x126400044139672 0x12b639180008933) (w 0x217ac2f50001 0xf1400042db85b6 0x14464cd8000878b 0x2217c42f0001)) (q (w 0x13e446040018076 0x394610403b877e 0x10ec22680168a37 0x156e46286a88877) (w 0x8d4135818d097d 0x5c40b78867057e 0x8743f2418d902e 0x17fc370426b8332)))) (q (q (q (w 0x2a4c4a08770897f 0x294459645658ede 0x17542ee88191022 0x14bc2a682910f32) (w 0x34429384ef09e2 0xefc2e383208a9b 0x28f4511801f0786 0x210441087e90392)) (q (w 0x66c2f585df0f9a 0x1a8c34d869d0326 0x7f42a685550fb2 0x3444a784491372) (w 0x1bc43b585650eba 0x1dc415d82350e8a 0x1dbc2ae87691526 0x7e54987710ed2))) (q (q (w 0x33403182f10ab5 0x20844aa8a230fe2 0x117c11a879f0f6a 0x7261c58af308b2) (w 0x13940fecbb90d91 0x193433782d30d12 0x88422f81c90bea 0x55413586f915e6)) (q (w 0x72611a838b0576 0x2bcc16981fd0909 0xb3c56a8aae83fb 0x2bcc22f81fc84d7) (w 0x1ad410e870f04d6 0x258459e8a9509ca 0x17d42ea864d0cde 0x7f61c587450ed6))))) (q (q (q (q (w 0x29a135c9590c3d 0x2d2079c0ef01e6 0x8260af82090422 0xbc61f783a91505) (w 0x1c122a6c1df0955 0x24416b455b852a 0x2f1c43b40918152 0x1e8432540a989a6)) (q (w 0x16c20b4565900a 0x2aa4452895a882f 0x15de1d483ef1542 0xcea2c4c50300e1) (w 0x1646090812501b6 0x292a2d0c3010991 0x16d62878517034a 0x171e40287cd1071))) (q (q (w 0xcbe07280db065d 0x17ac1698ae90309 0x11fa0c2c2bb0bfe 0x64c414447f93ee) (w 0x14862c485208baf 0xae3b4802b1555 0xa4414d87010ee1 0xac0728b008bbb)) (q (w 0x2b245d0402b88ee 0xaec2f0c7d909e6 0x2f4439a86038326 0x1f643308ba08c0b) (w 0x192e15d86350bce 0x1f62302c6050e1d 0x4f2334c1930576 0x1af614d86ad8e56)))) (q (q (q (w 0x9dc139824904d5 0x145435e83330566 0x14a411286690e6a 0x1c3c302855d0ee2) (w 0xae3b7802b0802 0x2a4c04184cb0299 0x1cd42ae84ff0ee2 0x12ec5aa85250a46)) (q (w 0xae3b784010056 0x11e21180470af5 0x20e29c802b0ac1 0x2c1c4e9861b0a41) (w 0xc140868b590126 0x20e3b780831526 0x1b2c42b80291871 0x5e20a6c0d30bbe))) (q (q (w 0x3d416f426b8576 0x1c4a787f0860b 0x1e7c3da8a0b13a2 0xaec32581fd0332) (w 0x8d408687450ed6 0xac3b4841b0842 0x2eb430f44ff860a 0xd445e282fd1206)) (q (w 0x8140fe818b0d6a 0xc1411a82bb0c96 0x1dc4015876909fe 0x55c37c40838106) (w 0x2dac35a41fd8452 0xaec015876903fa 0x1dbc086808316b6 0x1cd45aa876e8107)))))))) (q (q (q (q (q (q (w 0x16ec0dd43058106 0x36c30f81a304f2 0x298403e86f1023a 0x91c613867e89ff) (w 0x36c30f81a304f2 0x1bc427f817f023a 0x20c39a851500fa 0x1a0c0e144ff8ede)) (q (w 0x9e428684bb037e 0x36c30f81a30ff2 0x47408dc5150236 0x20c39a830509fe) (w 0xa9c47a41bf8ede 0x132c1248279033e 0x108c3b8811b037e 0xac3b486f10832))) (q (q (w 0x1dbc1828b5b0a2a 0x20c39a84ff021a 0x55c1148a548107 0x1da427f86b5071a) (w 0x20e5d680830056 0xacc2e18afb04e5 0x1ac54a81fd0cf6 0x1da41c680830e1e)) (q (w 0x29f430f411b8056 0xcec22a811d01ca 0x1ed40c882731306 0x1be433782b31032) (w 0x46c35a838b152a 0x20c387802b0ed2 0x20c38782250ede 0x254c2ca861e81cb)))) (q (q (q (w 0x298404186f1146e 0x260c23c877e8237 0x19bc3e688190f6a 0xf41c58a950ce2) (w 0x46c06280db0c3e 0x1ad4530859116b6 0x4343b580e502ae 0x20c387802b0ed2)) (q (w 0x64c32540e58ede 0x1c3c07287350237 0x19ec59e40e58106 0x89402c88ef0b86) (w 0x1c3c0c9802b0ed2 0x1cac08e80830e6a 0x1454356402b81ca 0x1dbc072802b0107))) (q (q (w 0x39617c825e8057 0x195a0c8c2450ba5 0x5bc0b884f70966 0x13aa0dfc25704a6) (w 0xeac00641c38436 0xd3c1e6800d875a 0x10c2ba425f87a6 0xcee1c68836860b)) (q (w 0x12b21a7c4710f0d 0x113450a43ab8a2e 0x11cc3d38a8287a7 0x1c5c1f883a908e2) (w 0x2bca226c717155a 0x2ab438b44b38716 0x11ac23382068997 0x1c441f883a90996))))) (q (q (q (q (w 0x54e38b844d02a6 0x177c4df8695053d 0x110c2b342078a52 0x1c5c40f8566889b) (w 0x132e38b83fb0886 0x1a4c33a8a9909c9 0x118c15e88330a7e 0x154c35c85551656)) (q (w 0xfec0a9870f0e12 0x13fe22187170a52 0x1d2c062825f0925 0x2bb427b86ab04a6) (w 0x1a7c32f86751096 0x81c22184ff0d3a 0x1c3c38487130996 0x97e38b83fb02a6))) (q (q (w 0x97c412829b0899 0x125212fc71707f6 0x97c0ad855d0882 0x142a12fc71707f6) (w 0x29ec12f871102a6 0x296a0a9c1530e1e 0x1c1c09081251492 0x6a12fc5831526)) (q (w 0x1c3c355851306f2 0x1a7c33a85d115da 0x1c5c29c80110e22 0xfd43f1401b9426) (w 0x44388801b089b 0x278a00dc5390e2e 0x1c44361838b0442 0x12c1fa83f9033a)))) (q (q (q (w 0x206446983491026 0x13bc35c87170e26 0xaec15e82b30aa6 0x132e387855912ee) (w 0x88412881e709cd 0x18f427341e78532 0x95401382c90782 0xf060f38bf704a6)) (q (w 0x3140688aa30d85 0x172433585b10782 0x189433781e70b9e 0x25dc27084cb0baa) (w 0x13cc27882b3057a 0x1c4c2a985590d72 0x1c3420b870f0e2e 0xe2c0ff43c182a6))) (q (q (w 0x12c1fa819d0e22 0x14c45d084b11026 0x98c387871309de 0x143c2da8bb689ff) (w 0x1c3c289827304ee 0x142e0a9870d082e 0x1b0c1c5815515bd 0x1c5c1fa83f90e22)) (q (w 0x13fc285850d8e1e 0x19d434e865f0e2e 0x1c3420b83c10d3e 0x67227fc01b02a6) (w 0x262c258850b8096 0x12ce0aa84b28963 0x1fd42ae85218e22 0x13bc28687170e32)))))) (q (q (q (q (q (w 0x1a7432f82630962 0x1c3420b87130782 0xe6457b456782a6 0x1b0c51887110716) (w 0x1c4c25884f50ace 0x54c38687170e32 0x1a7432f869b0f9a 0x98c1e0869f0cea)) (q (w 0xd3c19781208963 0x209c0fe86ab149e 0x1c5c36e8a310e22 0x76c07b8136865f) (w 0x1b0c2f981c7030e 0x9fc298850d065e 0x144c0a9870d0dba 0x1b0a0c3c70f0e2e))) (q (q (w 0x1c442868bc1065e 0x15442a7855d0a4e 0x87426782d10522 0xacc0c384b1156e) (w 0x17fc387871709fe 0x1a7c33a86a30bbe 0x1c3420b87190782 0x26520c3c01b02a6)) (q (w 0xacc27081e70466 0x88427381e905a2 0x177c2ff8717030e 0xf0434f86750d46) (w 0x7a416841878036 0x160a197c22109ce 0x120431e866b1772 0x1c4459e82cf09c6)))) (q (q (q (w 0x1c4c26785510aba 0x54c38684170e1e 0xd3e148832f0e32 0xe2c388855d0935) (w 0x1c641a784e506f6 0x1c3420b870f07f2 0x534545434f82a6 0x1c4c361834f0b06)) (q (w 0x54c38684170e1e 0x5362ff832f0bbe 0x1aac2ae844d047d 0x226c0cc814d0b8a) (w 0x19d4350865512ee 0x1c1c38787170d3e 0xf0435185ff030e 0x54c38684170e32))) (q (q (w 0x6640a685210036 0x61c38389771136 0x1a7c35086750caa 0x6c38b83c10d46) (w 0x53606884fa8037 0x54c38682b50e2d 0x21c06b8144830f 0x11361c585e4869f)) (q (w 0xea240c37f09c9 0x129c25482ed02da 0x344003403b81a2 0x296c55f8c16800f) (w 0x55436183f90fe6 0x1bbc1a0826b01fe 0x1c2438985cf09aa 0x4429c81530e1a))))) (q (q (q (q (w 0x7a448e8b3c894f 0x1b0a253c4a70442 0xf9411083f91782 0xbf427883990fe2) (w 0x1f343da8351168a 0x19ec338866f0bfe 0x1c5c4bb84a709ca 0x1c3438487130e0e)) (q (w 0x1602253c38b02a6 0xa1c14c83f90f66 0x7741108c3b09c2 0x19bc40c85170dba) (w 0x31407f44b189ca 0x13ee17789a50786 0x12c42e787f10dde 0x19c433c87cd0caa))) (q (q (w 0xe2c384871309ca 0x209a258c1530e1a 0x171c27044ff87f2 0xc1c15982c9019e) (w 0x163c0bc8a550c9e 0x135437782ef0d12 0x1c2438985cd0b9e 0x14e40a9870d0716)) (q (w 0x7520bcc1550022 0x5540bc822103d2 0x129c25884ff0d86 0x116422f871702f3) (w 0xfd445241d588aa 0xa1c4bb41e98a26 0x20641a882878566 0x2bb437586aa8593)))) (q (q (q (w 0x7a460b82c90cde 0xfd422a836106ce 0xde438e42c98a26 0x1154232840b0926) (w 0x15fc322871107aa 0x13ac27286ab03c6 0x1c441fa871315da 0x1c642ae849486f3)) (q (w 0xa1c33787b5131e 0x144c1fa866f1032 0xa1c54c8378850f 0x1c4438b83f50592) (w 0x75600d845503aa 0xe541c981e9182d 0xfd457686ab0926 0x274434f86750e2e))) (q (w 0x108427d42c9856e 0x1f3433a8655158a 0x1ae434d869f0d42 0x117c38b80110a72) (w 0xb24388838b08b2 0x11540a9870d0e12 0x593 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117526754821217026100),(2,4612163453319907827737),(3,93694924242954495960981525),(5,163),(6,117112150016204),(8,1135044006570106920),(9,119860593524871),(10,123709488152729),(11,14631420108),(12,14020088513048997437500),(13,120957554114600),(15,7895638856394607075353),(16,13023815693936053395461),(17,1013431976446115985),(20,1751958533391704108),(21,14362550358),(23,1121496924073304226),(24,77682671213039732348985384),(25,990895283188695173),(27,68009973501131129594355752),(28,1121514519010779269),(29,841892322710077075532833792025),(32,76473265998784158655422633),(35,37782510918663762252046360),(41,1630351),(45,16979255381),(48,10330415394599735599109),(50,11363748326797423681556),(51,1333088032106160145),(52,4564027490444969490892152873451560),(56,97867541938228),(63,11610923060),(64,92369178460297),(65,136901479833652),(66,135252682399796),(71,436899743067701265),(72,792363840289091853806976770056),(73,117108257234996),(80,123708951216303),(81,113260906021007),(83,846774597487591476),(84,309517956960900548364993863684),(85,5213195830286873036671323107295252),(86,103365100077108),(94,155037179535383),(95,12544200348019135275027),(96,122055791108238),(97,7822104116319625445429),(103,14942245541958624911366),(106,1918569481602930360324),(107,10000310324),(108,2150145887743171673261244556714005),(110,84122639949876),(111,10000425012),(112,118761551667348),(113,117107988783156),(114,990909030103818292),(115,117107988668468),(117,100615582687284),(118,12282388532),(119,12550823988),(121,102815344263220),(122,11342749748),(123,11611185204),(127,75263565127648469001240609),(130,11074052148),(131,210030746386470),(133,25994340335139282386731012),(135,28253405222),(136,16980090932),(141,3691421737),(143,1121517267924459716),(145,74356907723996135383269511),(147,1044942877569163397),(148,1072075116632156291904443719688),(152,1153060609606778932),(155,103366375276596),(157,50779496524210751244927001),(158,135252212351028),(166,1261054628464893969),(169,14295564328),(173,138555177050236),(174,140754468946125),(175,103915527094324),(176,68723168059417),(177,1153045214430691535),(178,77380587521268441283231957),(179,137454054760658),(180,1153045214363582677),(181,175925887180817),(185,1315075283132653572),(186,238052656504864),(187,4612122919274396745760),(188,41376724596102512571176160823934828584),(190,100616321007668),(192,103363288014900),(193,97868145918004),(194,1072093554632504838464708280342),(195,1013402285403463720),(196,9798992004),(198,6288279869674244214278910286020633),(200,117107921674292),(203,1477224662806241285),(206,262460819745340580137078677510),(211,7181353014),(212,95668787273862),(213,100067437764742),(219,11879637129),(220,1121512867729973332),(223,7261865241210467266272974063435782),(225,202315508604969),(227,135252212572212),(228,3911146629077855019033),(229,124807187562548),(230,1261038133911388167),(232,1261030437329993745),(233,123709488275508),(234,8117535758714956791848),(235,3579091736498683510792),(236,53330340872217),(237,102266259734690),(239,124805576818740),(242,4612122917624860950560),(243,1657493991220199469),(244,136904298946775),(246,14429610036),(248,959364588843057204),(249,28991602750),(250,756686660007526440),(252,9298203972522743595172),(254,6510067729),(255,202315508604967),(256,12282339380),(257,15681453008138768105519),(258,53332488470545),(259,93394131728677924820713525),(260,62871116241410787239854132),(261,105016045478050),(262,103365435621428),(265,767606847874518221259964350482),(266,8191322757010027561095),(268,175925014896672),(279,562980193548107798),(280,1335320),(286,14021182889409796472877),(287,9445746396616225120401),(288,11946467380),(289,990910129816936500),(290,12013690932),(293,135802303709236),(294,8264825944947502260245),(295,89462761392976722774892552),(300,1535765960001511462),(301,103364026220596),(302,140754468692020),(303,75263602232816797781827624),(304,135802303840308),(306,1860034479557959735),(309,32040113302515872174628896),(311,12949997181997993336838),(313,12752183462),(314,1711554783766814797),(317,29319845686869884097708052),(320,563003286044246096),(321,120960776315027),(322,1878034033922203674),(323,913675012926916406788962451496),(324,139100503089204),(325,122058005921934),(326,123709353918617),(327,9335178522162437144738),(331,1387177408666705956),(335,1711436586065240109),(337,12617670708),(338,103366375317556),(339,139100905914530),(340,783716505988833332),(341,32039670540121858879045636),(342,1112516665537757236),(344,1711436586065436741),(346,75263934062532691300622376),(348,74357239914028594649202823),(352,104465886683271),(355,32987026718737),(356,8117535758717439926312),(365,8560266648430977515572),(367,139099228020788),(368,999917878961954982),(370,5838675985),(371,1139538260416069684),(372,950348591616016516),(373,10268770356),(376,8302025744948517314766),(378,116010758864948),(381,116561924366468),(386,15089756444153048276996),(389,227054989811719),(391,14362984647),(392,13826056326),(395,47832447131673),(401,1567320846489067604),(402,99143871261569238558179398),(403,24696856617),(404,10330559516384881221654),(405,15053020595190753755202),(406,120410818969748),(407,202331614855213),(409,68723637977136),(410,932334193106534532),(411,262470492037476332793191866412),(412,999917878962143422),(413,193520556818449),(414,871612550262721600382352654342),(415,76472860107361394892087380),(417,12102523324816919953412),(419,37480722203630075017445420),(420,210030746648646),(421,812114055796262785337379569668),(423,990895281846394932),(424,27716534334),(426,972894631594926228),(427,486442092378849312),(428,972894631259308211),(430,16913375373),(433,436900846270545952),(434,202316515500080),(436,13208976764344660058195),(437,15680155845003858984974),(440,932341889620869256),(441,548888),(442,16913186940),(443,84633883995295628587638792),(448,10000318516),(452,117109934825524),(456,12544348973407935283220),(460,1531277205324841037),(465,1531277205324800019),(467,188022327025683),(469,118211795673140),(473,68723503718448),(474,8389402711),(480,1720467424954531880),(482,8744716073670656098356),(483,8707908159415057555620),(485,118209782267956),(487,10330559516385485201430),(489,959379433189441681),(491,52232641241110),(494,138548733771828),(497,193520556802127),(498,122060287959238),(500,4990007617582793082260203461935129),(501,563009333223882800),(513,15235268791),(515,304565289076457720656460890156),(519,56494339993990114379708428226505752596),(521,116009483796532),(522,118209782268051),(523,8322211925),(533,262472305979671137239970709570),(534,2213793954023732330504),(535,616544919909171278900696915991),(537,15101288590),(538,1121514519011107012),(540,139103053717710),(541,14832804046),(546,122058005946510),(549,64685353331873199203721241),(550,1585335794821480533),(553,2150175607069490846926199471661060),(555,3791270978761626531738039741116345158356623364),(575,551315922979298520173117263185227532304416),(576,24696946767),(581,15681344921747711213615),(583,123615100264526885496700934),(588,138546787024920),(591,1139547610023633084),(592,136354543165644),(593,999899184713834631),(594,15101305038),(598,135254225903668),(601,53332622688281),(602,2535563671855190409825249164050436),(603,436896998315450393),(607,1072088114134455339785895976992),(611,1992356458997481521156),(612,102762605791365006471888902),(613,15238731072307030835240),(614,1013430876867567824),(622,9445872489157440684194),(623,26297272838395678129823769),(624,136901949841460),(628,9150274191577006022788),(645,262464748901864310168371920935),(648,990910679573217332),(652,14295687315),(653,7231862351355404419205),(654,9335174032859749687512),(662,208915598639163),(666,562996686356914201),(667,1135044009724682337),(669,8302025743299115630788),(675,886467830734123641834580377606),(678,1044942876696543284),(683,972895731307413637),(685,1842040974185308206),(690,15385147566804842225684),(692,1769950938648330244),(693,1787965337157812228),(694,391858251719172103),(695,1751958533056086060),(696,1823994134176776196),(697,3318039),(698,1842008532686258180),(699,1139545960756207829),(700,15385147558008749203476),(701,563000536660877332),(702,936845489248239751),(705,136903627317300),(707,55011733165667320592777269),(708,135800693096500),(709,3547409),(710,4611965274593325129748),(713,2629943),(714,115461003051155),(715,1153060608666992819),(718,3449113),(720,102762605791365006002126854),(721,3547417),(722,3350811),(723,1481734860644581396),(725,3318049),(726,3350817),(729,391858251249369095),(731,3252519),(734,3449129),(735,3481897),(736,224857241894961),(737,3547433),(738,175925551636497),(739,15384998935372755279892),(740,1783483730447679532),(741,14942340130748496445506),(743,1842030525603495980),(744,770135),(747,563003283426680873),(748,1139540463332327612),(750,77379960331966627763953717),(751,3547445),(752,4161200166),(757,3547447),(758,3252549),(760,103366039478324),(761,1387155418434150425),(767,3547457),(768,3318109),(769,450601),(774,22079701072),(775,3481929),(776,22079389734),(778,756685010740740136),(779,262472306053458114634320543810),(780,14610298737421724516418),(782,14906410421715749642272),(784,1121512867729408024),(785,162731412234276),(787,8707854109071898083473),(788,14496768052),(790,563000536660877337),(792,6247145584145743035067464222449670),(794,170427993727014),(795,1544773159256252454),(796,68724174864422),(799,9445746397716005118097),(800,1008886589873487968),(803,1580821747216007212),(804,123709353566344),(805,3691421734),(810,3514721),(813,315278364946776089),(815,3449191),(816,3481959),(819,139104932864215),(820,8187732009),(822,51177427936563469212387987541813526534),(826,3481969),(827,136354073264332),(830,1860053722890649650),(832,138555176222816),(834,83572548050968),(835,1139533865390080096),(836,193520556802073),(838,75263897376226624918454357),(839,860283745827127432),(843,3137877),(844,1261037034399776773),(851,136904298914002),(852,180326417072136),(856,27808430103891370167140360),(860,3129403),(863,972895731307823287),(866,990909028627521670),(868,15053034108739421585474),(874,1477224662806372377),(877,136903694934163),(879,279245718563225617),(881,68725651120160),(882,15384967400829514850324),(883,53330475032608),(884,77380587498732848208527522),(886,1441220604396478505),(887,123314344747336099095494722),(889,563003285574426679),(892,53330475089952),(893,262463237744544753136515039236),(897,29318960121565953266982929),(901,14647012062339038109700),(906,175926021685289),(909,109413219541137),(911,1004422578101199045),(914,4612122919272450531353),(916,436875554885640197),(917,10268876852),(919,1491011),(920,8117508758017712226437),(925,479135186863242093145582478421381026463748),(929,175925887311904),(931,16980287540),(934,1013430876934627518),(935,15089828501747556081668),(936,16980336855),(937,3023129),(939,136349240836228),(940,16980353230),(945,14906410421716219519008),(947,2287662006658413101076),(950,175926021685293),(954,175930249560109),(958,1540278906819895303),(960,3579060201953698324505),(962,188022797295698),(964,1139548160517644476),(966,123709555384467),(967,837764099563708551),(968,114860497212369227316109380),(969,270246217769025556),(971,968391031698653317),(972,11363577188362450542617),(973,3383639),(974,3210102798083458146326),(975,3383607),(976,3416445),(978,28522061872),(980,3394592769463074103316),(981,24696717357),(982,391859900986613785),(984,1130524467246309524),(986,3383679),(987,25569501246),(988,68726725247056),(990,68725785624624),(991,1477234008789426183),(992,176480005619772),(994,3137889),(995,1724931989905735712),(996,136901479792692),(997,139102718173331),(998,3416405),(1001,3579082704007507157012),(1002,436900844928311328),(1003,270246217769156628),(1004,67074370494502),(1005,16510279843),(1006,616562148393737719078550044693),(1008,210014908956727),(1013,1819512527802261548),(1014,3137905),(1015,14906410421716353720352),(1016,262470492037476332793191841836),(1020,104465886945415),(1022,28991684656),(1023,84122639433780),(1024,911161349636243510750699978796),(1025,105015844151461),(1026,3416373),(1027,32039855016569794759639046),(1028,745559),(1029,29319845709414273399390228),(1030,1819630178432098336),(1031,12282355881),(1033,13208841652505803153506),(1036,3383655),(1037,436899197338763296),(1038,14161469606),(1039,14295408692),(1040,1396149973036507155),(1041,9076622335364878598184),(1045,1391681012522254396),(1046,37783433282875301464145940),(1048,1121515068900958361),(1049,37782953658532082238308398),(1050,3578947599867580825625),(1053,3449175),(1054,562997787882020919),(1055,549490837424848966),(1056,3449161),(1057,2892105),(1058,3579082725450534092808),(1060,3137847),(1061,24025776215),(1065,1661872247662780441),(1068,11990861078954968186946),(1072,1121496924207546530),(1073,1531277205727518788),(1074,1139538264241840292),(1076,936861432166858888),(1080,74356280534697629862477956),(1081,122059683774609),(1085,208915598639164),(1087,123708951216273),(1088,1540282755446382662),(1089,1261029338288168967),(1091,193520556802080),(1095,208915598884909),(1097,1153060607928680610),(1098,38484584857617),(1103,180326417088520),(1104,1477234008789426201),(1105,120958897053836),(1109,122609976647877),(1110,1477228511097069593),(1112,10846928735012546469897),(1113,1711436584052219964),(1116,3984933619668022067232),(1121,2951794321361308139528),(1125,1139548159443697837),(1126,1153060607929024727),(1127,136903627808965),(1128,29319845686869884097691656),(1129,27716730918),(1130,3468267142023198670868),(1131,193520556802065),(1132,990910129816895621),(1133,14508622639543973983731720),(1135,188022327492630),(1136,2629913),(1139,972894631594008597),(1140,1044959372659425413),(1142,1261030437799796758),(1148,136903493099668),(1149,120960776315013),(1150,1261030437799796756),(1152,115460667506835),(1154,1387141674538803220),(1155,1441205210763829265),(1156,8265069183311872639112),(1157,68723637977129),(1158,136904768675993),(1159,936832844864536709),(1163,1013431976379195575),(1164,14899372174),(1165,1441184868859060241),(1167,68726725263408),(1169,32040113316021723254480940),(1170,163282174902280),(1171,8302025743849005637831),(1172,89467262934521736195285028),(1173,1661854653530554376),(1175,123709488218265),(1176,1333091880732508185),(1177,24025653318),(1178,227054990180374),(1179,999899734134243473),(1180,180324604715016),(1181,53332622688304),(1183,14496768133),(1184,139104932864213),(1185,1121496924475981986),(1186,180876240011302),(1187,262472003526814762404569006124),(1190,11807303344999421444116),(1191,30240126902292),(1192,59380204961830),(1194,25636069431),(1195,5839118384),(1197,119861063303365),(1198,136904768684215),(1201,136354543149262),(1202,1117016417277452433),(1204,9335043388884110295188),(1205,124255820685381),(1206,130868175544350745624223752),(1210,53332152868905),(1211,100066832932904),(1214,47831977173000),(1215,123709353566356),(1217,210030747377758),(1218,14899667119),(1219,97318457376933),(1220,792725353370058887),(1222,9335065929974743187604),(1223,25636610110),(1225,11275468849),(1227,860288145014530189),(1228,25389877416324768745963524),(1230,136354408882380),(1231,9150693064829956669644),(1233,175925551824928),(1238,936828446482432135),(1239,140754199961769),(1241,10330559509787811454981),(1242,13209454077727453339680),(1243,15385147574503235821645),(1244,1153060607593136290),(1245,269902968529932452162961924140),(1246,210013029621815),(1247,93394131728677924820713516),(1248,1477224662940590105),(1249,210014908981327),(1250,175930249535520),(1251,1333088032240345093),(1252,136349105725449),(1253,210013365477455),(1255,118761684983879),(1259,227055460081734),(1261,1747425245675167748),(1263,139104865722574),(1264,9335115471767049961634),(1266,176479804309566),(1268,1531339877957410884),(1271,936845489248256133),(1273,6308683817),(1274,24696938593),(1275,14942340134597927993410),(1276,14610298741271156064322),(1277,1121517267924459668),(1282,9297978721614351212598),(1284,2287643989510520569864),(1285,210013231112254),(1286,68723637878816),(1287,999917328870719671),(1289,25636610142),(1291,936845491261546636),(1293,792713258406576263),(1294,194072191680574),(1295,1787965337627672585),(1296,1139528367697231896),(1297,421967748591690496340042742049644080152580),(1298,1612468993082908740),(1299,655427),(1300,1117012568382750917),(1301,1711436586065690677),(1302,307041169708493863709275947074),(1305,9335065929974743072916),(1306,1139528367697362984),(1307,84122572824711),(1309,227061433081943),(1310,6247192628587318973648626002313222),(1311,27717525626),(1312,3579091736498750619656),(1317,1108004270019068038),(1318,14647106643980540108804),(1320,24025776207),(1321,8191327264457878986935),(1322,436899746758918176),(1326,136901480038575),(1328,10268844165),(1330,1108004270019092678),(1332,53332622893088),(1333,139104865665236),(1334,25703579728),(1335,12102523324817591599174),(1337,47831977238545),(1339,97318054715526),(1340,47834124697608),(1343,732876825526582012090662428678),(1344,1139548160517742780),(1345,8117549295912521187534),(1346,47834460373014),(1348,12617964804669589348377),(1349,1387141674270367764),(1351,25636397150),(1352,1477219162093846533),(1353,8389058613),(1354,24696717353),(1356,1013431976714764369),(1358,309517049860838085356178350126),(1359,1950091627557437460),(1363,5838807057),(1364,1108004270019068111),(1365,136904298406036),(1366,136904097587413),(1370,123709488275639),(1372,67076786733126),(1373,1108007568822436055),(1374,27716673598),(1375,999917878962151559),(1376,136904768684247),(1378,111225750602444116205338690),(1379,2932803),(1381,135252212596799),(1387,9076798001593970188423),(1388,139102651064473),(1389,1153060607593439420),(1390,77380587521266242058068052),(1391,549492487162036256),(1392,1711436584253612092),(1393,138554371571901),(1395,170427993702422),(1396,170427993726998),(1397,1396163716932083737),(1398,3014673),(1399,2695489),(1401,436900846270660640),(1402,1121517267924459673),(1403,111225750557405919565955116),(1404,135254628827351),(1407,1153045214564941905),(1409,9335169523762027266236),(1410,968378385771675814),(1412,135254091743415),(1415,1711436586065559597),(1417,180326282944580),(1420,1010196854899879905402200621122),(1424,999917878961578119),(1426,9150593984538441097364),(1427,222108462866476),(1428,436899746087698440),(1429,25636331607),(1430,56494705102122083274512523221138948116),(1432,262472003526792244406432153644),(1433,972895729294188679),(1434,1139547610023649433),(1438,24696856624),(1439,136905708208297),(1440,1044959372592316565),(1441,25637412986),(1442,25636585527),(1443,1022438075987951764),(1446,208915598639157),(1450,136903694672041),(1452,119311306506264),(1453,1121515609998917656),(1454,136349710721158),(1455,12876304794493026664514),(1456,1139528367697477686),(1457,196819158351879),(1458,1134986279256858705),(1459,794711),(1462,7181361200),(1463,22951977047),(1467,1008926177124515936),(1471,999917878961954963),(1472,1153060608667254963),(1474,6247145584145743035067464222392326),(1480,180326148710470),(1482,1396149973036736553),(1486,196824862867519),(1489,68725987065904),(1490,269902968640626434002379194434),(1492,24025686067),(1493,180325746081860),(1495,10268770437),(1496,14647097636781151133702),(1497,2535563671855448907461402672087084),(1500,1842030525804879918),(1501,68723168157744),(1505,1531274456545263621),(1508,1657368647431487533),(1509,14027382918),(1510,1121518367435964569),(1517,6510272537),(1520,15384967400829514850329),(1523,25637642334),(1526,202317387923473),(1527,208915598762037),(1528,633900261816965561004399460437),(1531,93098061247583763556368388),(1534,1333091880732368901),(1536,1387137825308483604),(1537,891803995416363143),(1538,119688268305299409180672066),(1543,202317387923497),(1546,28522151984),(1547,981897982156013608),(1550,6715299436706505596949),(1553,1711436585126035509),(1556,1819512527668027438),(1561,792729751416569992),(1562,1008890439170834528),(1563,9335043388883439091857),(1565,105015642783906),(1572,100616858026146),(1577,14906689795530571989045),(1578,5838610440),(1580,136349106233352),(1592,3023169),(1593,3375121),(1599,1139547610023706840),(1601,391858251719172118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4436182fd1799 0x2cf437c866f02aa 0x1c5c1bcc2bd043a 0x2a64275440b88aa) (w 0x1c5c1fa8287043a 0x754205871108aa 0xc7a0eac01b0592 0x4438b42879162)) (q (w 0x102e08083d68593 0x102e20582b50d85 0x1c5c00887110e1a 0x7543878153146a) (w 0xad438644958036 0x1c5c00887110e1e 0xad60a981d5146a 0x129e355899314e5))) (q (q (w 0x3c49b80c30401 0xc43ee88230156 0xad436184a70dba 0x28d400887110e1e) (w 0x115438b815303aa 0x1a409f40318036 0x24dc097808b0286 0xe541c982fb182e)) (q (w 0x129c0188497006e 0x1c4415a86c30dba 0x1c3c38b8a350022 0x6c22a815303aa) (w 0x1c1a018c4950e0e 0x1c3401885150816 0x28d438b80110e22 0x6c0ea870f02a6)))) (q (q (q (w 0x6e3a98aec8023 0x1c641fb825f0e2d 0x61c38780110892 0x145c1d883ec8063) (w 0x11ac1fa8abe806f 0x2c3c3f587ac80d3 0x1e841dd88070a56 0x32406786330f9a)) (q (w 0xc0c1cf87a91512 0x3261008c3a8157 0x2ac38380cf89c2 0x1c4c01e80690e1e) (w 0x305c1b087090dba 0x1c6409d8447086e 0x1b0c00884190892 0x208a034c1530e1a))) (q (q (w 0x4ec28a80ed0482 0x4420c84490e32 0x54c38680690d86 0x66c4bb826c830f) (w 0x17ac0c387070156 0xe7c21788df0c76 0xd8438487130e1e 0x7d42238437182e)) (q (w 0x1c6409d871700d2 0x1b0c00884190892 0x2ae0a9870d0062 0x366264852d01b1) (w 0x17fc3e687a10eea 0x1f64351869b0336 0x1c4c4bb8529131e 0x1c1c0a9870d0e12))))) (q (q (q (q (w 0x2dfc1208614830f 0x11ac1fa818701da 0x4ec38b80690156 0x54c38680310d86) (w 0xd8422487190832 0x442238437182e 0x1c4429c82c88063 0xde40bc40698062)) (q (w 0xf0422a84590d72 0x1c3c32687b50e2e 0x2ae0a9870d082e 0x1ae414985c70d35) (w 0x3fc062837902f2 0x115424284170e1e 0xd84055847d08b2 0x1c6421e8451182e))) (q (q (w 0xe2c008841900d2 0xc438881530e1a 0x2ec4264413b8e2e 0x3fc135870682f3) (w 0x1c24389872b0512 0x440a9870d0832 0x4ec38c80310e22 0x1c3403484170e1e)) (q (w 0x132a07fc71702a6 0x193405587b508be 0x105c0088419110e 0x5540a9870d00d2) (w 0xc438880ff0d86 0xc637984168023 0x1a62788b4306d1 0x1614589833b00dd)))) (q (q (q (w 0x32c5d885690c32 0x1aa421083190086 0x18fa021c38b10c6 0xf5c2e8406f88de) (w 0xdbc48740ab8202 0x4bc09584750eae 0x187207fc147029e 0x1d5a09dc0610ae2)) (q (w 0x203c0af82a30be2 0x54e3fc80ed0dfe 0x4403c80730ead 0x7560788796830f) (w 0x41e40c87b5020d 0x420fac8e70a81 0x14ac00c4241854a 0x6fc37d8b628033))) (q (q (w 0x13dc11b823902e2 0xc120dfc25304ae 0x8e61908319003a 0x1e4212bca050e65) (w 0x1dba12fc7cd0f42 0x16cc25a426b8ba2 0xe7c14d87a110f6 0x9b606580d3046a)) (q (w 0x5641c380a50635 0xf642d48619100e 0x1df43f08a4d08c2 0x1a6c16982d115d2) (w 0x17dc2f1860b0c66 0xa6c06980cb04da 0x20f43798529073e 0x9da052c29b0b1a)))))) (q (q (q (q (q (w 0x3b409b80f71876 0x9b608885150de2 0x42144c1070b71 0x93c1bb42a581ea) (w 0x168c2e187430232 0xe2c03687fd0bfe 0x19ea127c155044a 0x89454a8363097e)) (q (w 0x14541278010856b 0x167a127c02b0d9e 0x89403681190f4a 0x168c47e42c982aa) (w 0xac36784e70cf6 0x201460081be860b 0x1d0c2fa85f71032 0x1b3c06887450ed6))) (q (q (w 0x133c182431b8056 0x894068831b0bba 0x1574008802b0d9e 0x1d0a182c24f0ed2) (w 0x127c14884e718e2 0x93c3b48011044a 0x59218dc3050eba 0xc6c26785490a66)) (q (w 0xc143ae83fb0882 0x9b412787690aba 0x73c378893682cb 0x2cc0db827c84db) (w 0x2341ca8b810162 0x9b4234801709ae 0x1bc44498099058a 0x1ad4224806f0a2a)))) (q (q (q (w 0x59401586cf02a2 0x2ce12787690aba 0x2cc39a86030021 0x59653685548167) (w 0xbea0dbc20d0165 0x12ac0c08b3f0792 0xb9c13081cb10ca 0x2cc0db84bb01ea)) (q (w 0x1dac0e440f58222 0xac36780f50e8a 0x60440787348303 0x60605986f1054e) (w 0x157400f89af0e69 0x1b3c0c0801f8ed2 0x60607a80b30056 0x72439a84770d19))) (q (q (w 0x1dac3a2802b0d9e 0x10626c8040836f 0x72439a86f1005d 0x1b3c07a876b0e8a) (w 0x102017c0b30056 0xbc26c817b078e 0x1cd40c084bb16aa 0x1d1401586cf0392)) (q (w 0x3d40db875d0ed6 0x2cc07a801f0166 0x2fb200fc02b0d9e 0x714008402f871e) (w 0x37412280708083 0x376083866e8167 0x25f207acb3f0021 0x1d920c0c6b7044e))))) (q (q (q (q (w 0x1d400841b78c42 0x7161fc883080eb 0xaa106c3f90db5 0x7d4545422796ce) (w 0x25fa0fac8050f42 0x12ec008424f81d2 0x7060e0801084c3 0x9b6239847116ed)) (q (w 0xb6415b821f0b9d 0xb9e10c8bb905a6 0xbee26884250f71 0x3b416081831875) (w 0x30ec2c48084860b 0xc143ab807f005a 0x2aac17582f50b2a 0xb6395810d0462))) (q (q (w 0xbd418285950c81 0x434118872b023a 0x3fa175c0eb005a 0x1aec18282c50132) (w 0x8c407683f303e2 0x4740ab802d021a 0xbac39587c90242 0x2c9428b813c81ff)) (q (w 0xb439580ff0f92 0x4d41ca89ac805b 0x13443f81470026 0x140427e816704e2) (w 0x55435b4013812a 0x55c36840ff8d4a 0x200c4c4413582a2 0x57c0458641026e)))) (q (q (q (w 0x30ec16180d701be 0x13843e48279038e 0x3b437a87770a2a 0x8c406786d682cf) (w 0x3fc0b38155019f 0x1cc20b3c02d026a 0x27bc1c98395094a 0x3220f8c09901ae)) (q (w 0x1aec28a84e10fb6 0xb601680cf02a2 0x68c4c38997015d 0x35c0c4804d00a2) (w 0x71c0af813701be 0x13843e487db04f2 0x2be01680ed0a2a 0x57c03f82a30ead))) (q (q (w 0x1fe37f82c51876 0x29dc2ca81f10ead 0x9cc0a985010352 0x1fe1c0807f010a) (w 0xb0400982090495 0x2594064808504e6 0x1bfc03f80950866 0x4e0b3802d015e)) (q (w 0x22b2016c21d15ed 0x2b840bb407f8c16 0x2be2398abe810b 0x3fa064c46d04d9) (w 0x1dc28d40cf826a 0x3fe4db841681bf 0x75a091c5150245 0x20f420b413588b6))))))) (q (q (q (q (q (q (w 0x59e14d856482a7 0x852054c4c10151 0x78c19b409f813e 0x75e111870282ef) (w 0x420f1c22d0021 0x1f400841f18456 0x1ee03d801080fb 0x4203cc0790021)) (q (w 0x67c008407380e6 0x6860d08010833f 0x420bdc17b0021 0x68c008417f82fe) (w 0x6f60de80108347 0x6a2008c1bb0021 0x6b404041a9835a 0x6b60d684bc8103))) (q (q (w 0x2240f18079016d 0x120c22f86ee8113 0x198c1a441bb890a 0xc0b942098d42) (w 0x15cc2b781090b5e 0x95461482930532 0x1c134819b04a6 0x177c2f5823504ce)) (q (w 0x5ce236875c8213 0x1aea10ac3a90a75 0x272449c422b811a 0x5b4033422d8d76) (w 0x6b430984af0b86 0x189a033c6bb045a 0x8c61ca843f05ee 0x6d40ca80270695)))) (q (q (q (w 0x20ec2de83a71262 0x2104456806d0606 0x9c33984e6804f 0xedc11884cf044a) (w 0x1dbc1fe86d70eaa 0xfec21f82f7042a 0x19c267802e8463 0x19cc35d876f0606)) (q (w 0x8c435d8223004e 0xff436b8755076e 0x10fc17b82150ede 0x2bbc0b5402f87f6) (w 0x242033c6bb045a 0x8a430985ff0b16 0x1aec4e4822d02a2 0x2461bd848712ca))) (q (q (w 0x3ec50f8c550455 0x1dec23184610c32 0x1b5c2e883410eaa 0x1824046822c81f7) (w 0x2441af80fb126a 0x1dbc1fe86d70606 0xfec21f82f7042a 0x104c1e840fb8662)) (q (w 0x14ac51582a5103e 0x8ae22a89368447 0x1e1411682318e7a 0x1a443cd88411512) (w 0x1bfc1d282230d16 0x1dbc18183fd0dae 0xd0a111c3fb042a 0x17b450f81191522))))) (q (q (q (q (w 0x19d41d384810c32 0x1a4c2d1879b1082 0xc0c34a868b0d22 0x181c1bf8a6e8497) (w 0x17450f85750c32 0x207c0a2425580c6 0x10ac2a18c230522 0x95418f837f028b)) (q (w 0x1d543bd83b708ee 0x11dc240814484cf 0x5163aa877b076e 0x1e6c42083a704cd) (w 0x5160a2866f0ce6 0x1dec1db82230496 0xc0c1fe86d70eaa 0xfec3c182150ede))) (q (q (w 0x51618181448447 0x40439e822b13ad 0x17b41a18025022a 0x954240831d0c32) (w 0x1e6c4208675074e 0x1a2c34886930b46 0x1dec1db81450d2a 0x9618187550dfe)) (q (w 0x1bfc54482310f09 0x7c450b41158606 0x1e845158001028b 0x14ac1d281150c66) (w 0x88c0a886bb004a 0x135c1ae84db0f06 0xd0404880fb099e 0xff436b86ff0662)))) (q (q (q (w 0xfec017876f0606 0x621f82f7042a 0x622012c1a304e5 0x48449f8b3301b6) (w 0x115417e8348805f 0x3ee14c876c8123 0xacc5ca85930dd9 0x88e130890c822b)) (q (w 0x8ae03682251411 0x143c1d681230311 0x1ed4034867c8247 0xbdc21a42319032) (w 0x14c0a7424b8192 0x273c1a8425587ca 0x6ca133c7b50ab2 0x98429242698b72))) (q (q (w 0x9c6130895c84db 0x5f214cc8710d7d 0x299201cc0e70072 0x144c1d48a4b009e) (w 0x9dc10781a8809f 0x9a2073c249082a 0xa240d9426991a6 0x1d461a41b3844a)) (q (w 0x702144c121024a 0x7020d5c0410356 0x2a4c15442a384c2 0x105c0e786f50e6e) (w 0xaa614483ff0ebe 0x1584175c2610a3d 0x1a1c154851505eb 0xaa614483ff07aa)))))) (q (q (q (q (q (w 0x9140ed81a10311 0x1bd4395807101de 0x296052841681df 0x2920d0c19f10c1) (w 0x1d2407783058576 0xffc3af810d0ee6 0xaa40d087370512 0x1d415140ef8dea)) (q (w 0xa8e07780b30312 0xffc3af8a93082d 0x1cda151c2a30512 0xaa407782a31892) (w 0x5ec61d40ef8dea 0xa8e37a873704e6 0x4ac096878f0311 0x292154c14b029e))) (q (q (w 0x220422a82a90566 0x8d412885d50f36 0x1dcc37a87490536 0xa9420b8303021a) (w 0xa241ff875f02f6 0x682052c0ef02da 0x29439b82a302f6 0x5fc052c6f501de)) (q (w 0x12744a28baa81df 0x1adc25482ed071e 0x62c0f181ef024e 0xc0c13081c10082) (w 0x49c0d081c0824f 0x29403d86f504c2 0x9840d5412781de 0x2403d80ef024e)))) (q (q (q (w 0x24944e34009814a 0x201c1df80d5003a 0x54c3ce856d0206 0x18dc5b78259073e) (w 0x760c983030576 0x2961ff80930241 0x20c39b801d0ebe 0x76004810d0ee6)) (q (w 0x21ec51589bb0665 0x35647c86868107 0x255c23080830ef2 0x1d2427782250ba2) (w 0x2400e83d50ee6 0x1ae415e89468107 0x19bc34f871509d6 0x199440c86610bfe))) (q (q (w 0x1d2411285d11096 0x1e8404180ef8ee6 0x5bc07740838012 0x12e2081c01d0012) (w 0x13d41ef84c7032a 0x20c319865d0206 0xc0c128817102de 0x434004801d0236)) (q (w 0x23ec0914083818a 0x1a1c22783ff079a 0x20c081c29b0ef2 0x7408d8737018a) (w 0x250a041c3d50012 0x1cdc37a80ef03ba 0x8cc004801d0236 0x1340d440ef89ee))))) (q (q (q (q (w 0x145452e811d04f2 0x46c39b80c50466 0x352026c009003a 0x29fa06ac3d5018a) (w 0x12e449a821f032a 0x16fc2ea8819137e 0x20c06a87790bb6 0x1d240628103009a)) (q (w 0x1cdc18183d50ee6 0x434004801d0236 0x1340778252809b 0x24a2026c01d0536) (w 0x20e0ee816f043e 0x1d2414d82070099 0x139a026c01d0ee6 0x2e741a840d59002))) (q (q (w 0x20c06a40ef9032 0x118407785b90cde 0x13411285d112ae 0xc0c00e811b0e6e) (w 0x2637a87490012 0x1dda00ec2a502f9 0x123c19540098012 0x13641984d1052e)) (q (w 0x20e1ea80f10d0d 0x147c2578545168d 0x5fc13088e905f2 0x14541ea86870106) (w 0x113c4c28c368107 0x3bc3378aed0d6e 0x1a1c37a85d108aa 0x286a081c30307aa)))) (q (q (q (w 0x78c045812380e6 0x1adc28c89370312 0x40c22a80c5112a 0x1a1c18180830ba2) (w 0x2436883d50dea 0x40e15e898e8107 0x7ea093c19b0991 0x5c60bd808b03c6)) (q (w 0x5f626c817b0951 0x1d603a807b0311 0x1ee0d180730021 0xf2a0bfc5710fdd) (w 0x243b441a18346 0x6ae2e0832a8013 0x8e2021c3b90085 0x2f220e0c0cb0772))) (q (q (w 0x20840bf41e183c2 0x2c20bfc2630e5e 0x5a058c08700f2 0x15f405a808d012e) (w 0xe541c98016812f 0x6f204bc09703df 0x13640b841bd8316 0x1864268854282e3)) (q (w 0xe42119cc050032 0x108c3e687a11166 0x7ec1a9839684a3 0x7ee04580b706e2) (w 0x1cda12cc0090da1 0x78c05b42898b0e 0xbb412f42978116 0xc1c3df425f899e)))))))) (q (q (q (q (q (q (q (w 0x84610881a88547 0x76c0d7816d01e5 0x29a079c18b041e 0xf9a019c0d70066) (w 0x72c5a040d78812 0x72e1c0825a835f 0x1a2416483b90da9 0x2ff45e1420f8716)) (q (w 0x846028821085f3 0x276a028c0510351 0x17c40340298052 0x1cc03c818880bf) (w 0x624046812280e7 0x283a03cc1d5002e 0xd520eac9370e36 0xc6e1d483f30126))) (q (q (w 0xc340d1881d07d9 0x2ec5fb430d8a2e 0x2ebc0c440bb8ad6 0x9413b824900ea) (w 0x2d140d342498a2e 0x1942ac431d898a 0xc8623c80658aa6 0x6a2198c473126d)) (q (w 0xcc400b43379312 0x2c26b84d90ea2 0x6a402a8a0e8663 0x11e417386ee80ab) (w 0xb9c19541a988be 0xcee22c838308f6 0x17e18c805f063d 0x37a18fc80713d1)))) (q (q (q (w 0x12c17481b102da 0xbb44038315007a 0xfb401b839d0776 0x116419d805f05fa) (w 0xde005851708aa 0xbf4183831f07d9 0x37e10d8b3c8097 0x12ca0b6c2370ecd)) (q (w 0x6ac37c41b188be 0x6c60b681b1046f 0xba61c58a2702aa 0x133c59389f706ad) (w 0xa9c0ed854f03ba 0x9cc2848247033e 0xc5600582b304ee 0x3441c58a2705d2))) (q (q (w 0x98c0d3851702aa 0x117c57942e987aa 0x5b60b68236863f 0x20342fc88410382) (w 0x106c18f86ef0b96 0xb20e0c38b0842 0x1a7c49d86750442 0x24ea016c38b1416)) (q (w 0x108420d802d0356 0x8de482802d88f2 0x195411b80d30085 0xb3c2ef87cd1082) (w 0x1a8c34d869d0d42 0x69c23c85591276 0x7041b983d504c6 0xdcc1ea8263034e))))) (q (q (q (q (w 0x234c3378b3c8383 0x9cc23c82cd0316 0x10640e082b3062a 0x69c28b84210a72) (w 0xdcc1c583d504c6 0x92416289b88383 0x106417481c0846f 0x8220e0c4210836)) (q (w 0x117c18081bb0caa 0xe2c11081ab0b9e 0x1ff425f83628377 0xaf415b838b0376) (w 0x82600582368377 0x2104021c6550085 0x17dc2fc85fd0f9a 0x1fb418e423781a6))) (q (q (w 0x1cbc0d842cd93ea 0x3440aa81bb02aa 0x88c36341b18e5e 0x203411b816c8377) (w 0x108420d831f0b96 0x2a7c351416d8716 0x8d401689bd0526 0x183c021402d88f2)) (q (w 0x178c2f385e90f9a 0x5b4016800701a6 0x10e0dd873c805b 0x10840d8872f005a) (w 0x10a016c3d50836 0xb340d8802d0576 0x108420d853907aa 0x1f4092402d8382)))) (q (q (q (w 0x17fc2ef894c8087 0x6c6159824882db 0x6ee22f837d15e5 0x26d20e0c5090a9d) (w 0x196433286a31396 0x85c0ea86ba846f 0x12cc37c81fd08aa 0x2032149c00b02aa)) (q (w 0x10c411b86010bfe 0x21045c84237945a 0x1394507867305fa 0x8dc1a0834d133a) (w 0x1d543bd81c90e7a 0xe2c0aa87650752 0x2b6436b8539059b 0x2b7a167c02d0eca))) (q (q (w 0xb3c174c4590a5e 0x2b6436b81550716 0x8da167c02d0eca 0x2ea11bc38b05d2) (w 0x72410985af0006 0x142c0c2856f0b92 0x41c07d821d09e6 0x177c2f586f90aaa)) (q (w 0xc1c33787b50d72 0x19ec2ff880d0ae6 0x283a001c38b09ca 0xacc15d87331612) (w 0xbf400180bb8a26 0x115433988411722 0x8dc1a6835709ca 0xe2c3a0876107aa)))))) (q (q (q (q (q (w 0x1b345ad80428007 0xf540ab81550d66 0x10c29c80028087 0x1c7a001c02d059e) (w 0xc08f8aad0ea2 0xf32001c419059e 0xb636b8b5901d2 0x114a074c3a907aa)) (q (w 0x1e4c1178725019a 0x3ee0aa829b0576 0x2b7c15b845f0355 0x3ec39e829303b2) (w 0xe2c07481550a52 0xea414d87550ef6 0x108c212841d0eca 0x3a600184190f06))) (q (q (w 0x10640c2c8cf023d 0x144c23b82f48427 0x9da001c00301d2 0x2c61d81db048e) (w 0x7fc063804c81d3 0x46427683650092 0x167433a889f1262 0x17ec40288410b7a)) (q (w 0x1d0c3ea85f70bf2 0xa6c112838b085a 0x622026c15500da 0x31c085803d11b2) (w 0x1844768119018a 0x1b43aa83d50b3a 0x86410f847e80c3 0x19444e282d90c3a)))) (q (q (q (w 0x1cf428c80610bf2 0x1dec14d815501f6 0xea41ea802d0eaa 0x1d04026402d8eca) (w 0x107401681850ec2 0x10640018423084a 0x3ee1128ba280c3 0x6140db85d704ad)) (q (w 0x108c212802d00c2 0xb600184190a72 0xd8a030c96d0cb1 0xc0aa82250716) (w 0x6dc22c82cc836f 0xb220dbc3b7005a 0x6dc3b2800301a2 0x1e0c56c8764836f))) (q (q (w 0x6de0db86d7005a 0x7fe51b8a610311 0x1ed423c8be70a91 0x1cf433782b50662) (w 0x1aec2b1811b064e 0x11dc20c83b903ae 0xb43c187550ef6 0xe2c0db80030842)) (q (w 0x177c3da8320805b 0xc9c33d866f056a 0x1d543bd838b005a 0xb600181b70842) (w 0x6de2fd86751529 0x24c406388830275 0x17fc2d185c302aa 0xc9c399867b0c42))))) (q (q (q (q (w 0x8943a087610236 0xc20c80c513f6 0xb24310413b805a 0x4ec109811b0e66) (w 0x1bba016c02d0006 0x21041a482390602 0x19cc23c88190f6a 0xe2c19382b50cde)) (q (w 0xdcc1dc80cb0842 0xf5408d81a701a2 0x177c3da80648277 0x19bc15a81a900cb) (w 0xe2c19381b70cf6 0xf5408d81a70842 0xb241b941a98276 0xc016813b0352))) (q (q (w 0x2a5463882e68007 0x2b74359838f02a2 0x1d7c36683f50aba 0x1cca016c1850ec2) (w 0xb457a81b90236 0xfd4130851c805b 0xb428981850ebe 0x106429c83230c86)) (q (w 0x1d3419c402d8006 0xf5448581730566 0x2f2a09dc3f50536 0xb8424983e50346) (w 0xf54549873302e6 0x6143af813b07ea 0xc20c802d0d02 0x4ee49b86b6805b)))) (q (q (q (w 0x1adc14883310a9d 0x142415986df11aa 0x9a40c5827904e6 0x1cdc11286d108aa) (w 0x15413c41518236 0xabc14781c10a0e 0x144c1988937130a 0x6c0a640558016)) (q (w 0x6c02a86b68037 0x934289806d02a2 0x106408d87370da2 0xec14885d880ab) (w 0x1a6c2ef87cd0f32 0x3242ac84d70d46 0xaec133403b88aa 0x6161308ac082a3))) (q (q (w 0x1cda0b8c2af02e1 0x51c1598c3b0076 0x26448480730256 0x11cc26b89e103e2) (w 0x6c35b81710192 0x4ea01dc00b0da2 0x32600586d10036 0x21c1b68c030311)) (q (w 0x1cc3478909016a 0x7c40a4814f0256 0x304061413b8132 0x5c0a1809b010e) (w 0x27840ed84d7025a 0x1d4409d82a712d2 0x32439b864b0316 0x6c35b81710076))))))) (q (q (q (q (q (q (w 0x15436883b704c2 0x7ea01dc00b0832 0x4ac0398189006a 0x73c61b81430246) (w 0x2c04581e3055e 0x46c0e28736806b 0xb401d822300ab 0x246a01dc6670006)) (q (w 0x3260a680c191c2 0x39a060c0c103a1 0x752007c513001e 0x39e00583af08e2) (w 0x247c3de837f1065 0xd9c42983648247 0x48e091861706fe 0xf5448582b7057a))) (q (q (w 0x89434087490ee6 0x4ee34086d10536 0x4ec0a3c51305e9 0xec3408427083e) (w 0x263a09dc003005a 0x64c15d86351092 0x4ec11181c50e6e 0x4ee001803b0d02)) (q (w 0x294a0a6c9e505a5 0x11b41fa83e5124e 0x307406086ae8353 0x7bc1128bbb0d8e) (w 0x124c14d81a903d2 0x1a0420c846d07ea 0x4ec01680030076 0x54493892e8183)))) (q (q (q (w 0x106406083f5002b 0x6c35740c18276 0x2a4c36381e903de 0x6a41fa846d0926) (w 0x83403a81248353 0x4ec1fa80c10352 0x1064016803b0d02 0x67c074402d8006)) (q (w 0xee201827302fa 0x172c0d58b2705a1 0x197434d8a250d72 0x30637285f70c16) (w 0xcfa09dc5170aed 0x1aec3b284cd0ea2 0x1cf40a885f50b8a 0x1b5c20c813b8276))) (q (q (w 0xc3bb876507de 0x145c15c417d805a 0x7d40c482f70e7a 0x17dc47d8283042a) (w 0x157c11f86bb02d6 0xea436b84190a52 0xc3bb876507de 0xb40be87830536)) (q (w 0x9e40f5833682d7 0x30dc0e085051682 0x2614157808b1196 0x1aec28b8331126e) (w 0x46c0d6801b0e7a 0x1b5c236800b076e 0xc3bb816b02fb 0x6220cfc02d0832))))) (q (q (q (q (w 0x26c04f80b11232 0x30c04481da813f 0x30dc0a1812b025a 0x5c0468145054e) (w 0x2c3a88965013e 0x25c04381888113 0x5a04fc07306e2 0x259404f80b7011a)) (q (w 0x11b4044409f80e6 0xedc044c01b0d76 0x67c20c816b0dae 0x2c601680030eee) (w 0x10cc50780950621 0x1aec4b2806f075e 0xa6c23684970192 0x8943eb873d0f06))) (q (q (w 0xc3bb84190abe 0xa6c36b816b01a2 0x1be01680b10f06 0x259449b81e301cd) (w 0xb1c29a86bb0e7a 0x1ddc20c846d092e 0x1b5c0b580d10006 0x157c03787830536)) (q (w 0x1be005802d0162 0x1bc00ac3f70029 0xc01687770832 0xb60f88c328007) (w 0x1be0c989f50319 0x9cc4c28051029d 0x2c656b818880a3 0x30e1be87c71385)))) (q (q (q (w 0x326233846b05e1 0x1192073c2f3032d 0xfd40c2416b8602 0x65e4158a8a831b) (w 0x1aec4e4838d11a1 0x15c43f587ee833f 0x4640e680f900c6 0xe2c0aa827b02da)) (q (w 0x1a2432c85a30bfe 0x2ba407e817e82db 0x17fc2f580cd0576 0x5b40aa86890cb2) (w 0xc3bd87550eee 0xa9c374416d8dae 0x24dc239807903e2 0x2c2278751006a))) (q (q (w 0xd45a68782806b 0x20342b185710172 0x17fc0aa87550ef6 0x1a2432787a10cb2) (w 0xfc03180030eee 0x5540cf827b0232 0xe2c34486590b46 0x2ca201ac0030eee)) (q (w 0x12602e81170092 0x31c02485711019 0x1cf40aa8035019a 0x1a2432c85ff0b46) (w 0xc3bd87550eee 0x2fc27c8a3c806b 0xca41de8119007e 0xd43b280d11016)))))) (q (q (q (q (q (w 0x193c2d185df0f9a 0xc1c586890cb2 0x1b5c0b6877702aa 0x1b40308688806b) (w 0xd411281550fa6 0xd600186d70eee 0xfe17985a701cd 0x283c28782111609)) (q (w 0xef2024c14f00a6 0x1a743e6865f0a8e 0x76a02eca130d36 0x2c15340618016) (w 0x1e6005815e80c7 0x30ea05cc00b0669 0x2c44940bf8016 0x45e00584dc81cf))) (q (q (w 0x82a0afc00b126d 0x2c154416d8016 0x67e005829882ff 0x4ea005c00b01e5) (w 0x112436b876507de 0x22436b40f3806a 0x3cc1db80350892 0x4ee31687648113)) (q (w 0x31439e8529032d 0xc06483cd122e 0x110c1f783a90536 0x1e0c064c13b006a) (w 0x22636b80030112 0xd4224817d01e5 0xc06440358112 0xd601a87830dae)))) (q (q (q (w 0x2aa457c84391505 0x14c0a440898752 0x14e1d8812b07da 0x21c1b68c030ead) (w 0x1114095868f016a 0x26c43981490516 0x228c08b409b88e6 0x19dc046802d00c6)) (q (w 0x1d4403e809b13be 0x8143c1818b0d76 0x1cf415d80470c96 0x1d94086800307aa) (w 0x472023c03507e6 0xc340298b5d00ea 0x82408b89df133a 0x92416282c30a2e))) (q (q (w 0x1edc43d4053806a 0x6c402987830536 0x11e01a8003008e 0x26c5ae80951211) (w 0x13ac03e8121042e 0x7f40c5866f0d76 0x1cf415d864b02a2 0xe2c01a8047005e)) (q (w 0xda017c5630eee 0x116435d86190746 0xa8c46b876502f2 0xc1f983e308fa) (w 0xe2c01a877b0eaa 0x170c2ff811b0e7a 0x210433887cd0cf6 0xc9c33c86550ce6))))) (q (q (q (q (w 0x204c22a8a8e806f 0xdc13382b30092 0x1cf433788190f6a 0x1ddc017811b064e) (w 0x48406d8074805f 0x1f141f14037824a 0x1c09340479386 0x14e15d86350376)) (q (w 0x11ac55f8b5d0241 0xd41fb801512c6 0x28742264015805e 0xe845288ac4805f) (w 0x206433a83bd09ea 0x193c32686530f9a 0xd6405848505de 0x41a046c38b144e))) (q (q (w 0x115417e850b0176 0x1ed435c898301de 0x1ccc10e82211032 0x7241c58a550c9a) (w 0x1d043b080430d12 0x541f880030d9a 0x3440aa808c8087 0xee05f803a811b)) (q (w 0x1a9402981710d8e 0x193c11485eb0f9a 0xf542428a550cb2 0x984369838b0a26) (w 0x18bc32c833c80a7 0x192c0cd81990212 0x144c01d40b58576 0x79c5c2403b84c2)))) (q (q (q (w 0x15c440286751852 0x34c06585e30bce 0x2d4003819b0332 0x1b1c11a82bb0c96) (w 0x14c06781710076 0x23436983f507aa 0x10c29c838b144e 0x288a003c0150006)) (q (w 0x17ac2ef88210be6 0x16840f94043846a 0x66c0cc80430c5e 0x1cdc15d864b129e) (w 0x3443b987490076 0xfd41f8875f0da2 0x253c10184068087 0x1cdc2f98b45046a))) (q (q (w 0xec2f585df0f6a 0xdfc31786250c56 0xbcc01f83c3070a 0x1dcc3a481710086) (w 0x1b4400d86b701a2 0x1c1fa83f10ebe 0x232003c0150006 0xfd40a3401b8c5a)) (q (w 0x42a003c007002a 0x170c33a88ed00de 0x194c18385eb0b46 0x1b44438b290cb2) (w 0xb240aa80cd018e 0x63c495403b8e82 0x1b32021c1c30436 0xfc400d803b8076))))))))) (q (q (q (q (q (q (q (q (w 0xe2c01a401b87aa 0xa8c17782aa806b 0xf0c1de82cb1416 0x171c3da884105f2) (w 0x19bc33985c30f9a 0x894193867b0ce2 0xec29c80350da6 0x17a01ac38b144e)) (q (w 0x11f422a84590096 0x1f34420865507c6 0xc9c33886730cf2 0xd406586d30716) (w 0xfc401d8513006b 0x1842025c01b07aa 0x2ec418382a3032a 0xa0417d89f90af6))) (q (q (w 0x1b4c02586d900a7 0xec1c58a270036 0x115a00dc3d507e2 0xf3c4988c010be6) (w 0x168c2e185df0f9a 0x89454a867b0ce2 0x3443b98749007e 0xfe1fa83f10ebe)) (q (w 0x1f3440c89330779 0x464189859b0b32 0x13d455c404b8d62 0xf0c1de831309e2) (w 0x18942978a3e80bf 0x115420786170092 0x194312404987aa 0x1cdc024805f0c5e)))) (q (q (q (w 0xe141bf804b0236 0x3443b98749007e 0xfc43af86d100da 0x196a00dc3f50036) (w 0xf0c2648313032a 0x6c003403f86fe 0x52003c0150006 0x155a00dc007030a)) (q (w 0x144c044404981e2 0x17e05780b88097 0x11f2032c15511a1 0xbf422a88a11086) (w 0xe2c2898a65155a 0xec068806480df 0x1bc1c5806d07aa 0x3ec49183328077))) (q (q (w 0x1ee426982250536 0xe2c369837305f6 0x12e01d804b0db2 0x12c36683d50069) (w 0x14a01ac5130076 0x1b641c586d306e6 0xec02586cd006a 0x1c00a80030036)) (q (w 0xee3168732806b 0x6fa025c24b1559 0x1a540b78ac70bbe 0x15e42a0882d0cba) (w 0xd402540538a52 0x654336404b802a 0x24c460082bd0596 0x170c2ef82670232))))) (q (q (q (q (w 0x1b431786250b46 0x8c43374065844a 0x13e427884f5152a 0x89403283bd007e) (w 0x1d7c12687490ee6 0x199c00a403f8a26 0x6c025803f00cb 0x540018007006a)) (q (w 0xee549803a80df 0x242c159817300a1 0x1461ea803b0536 0xacc1de8697131d) (w 0x3443538255073a 0xc1c0ca810e8113 0x1154509805d0d3a 0x69c02880d10112))) (q (q (w 0x1a041ea803b04c6 0x1c001803f00de 0x12c00a801b006a 0xacc23682548077) (w 0x1b442ae88cc807f 0x12e00a8007006a 0xcca028c2b304a9 0x12c340829b007e)) (q (w 0x1c01d86d1044a 0x1e00a801b006a 0x5200dc1b90e65 0x2ab201ac0070446) (w 0x20643da8a650122 0xfe428983270cde 0xe640bc89f88077 0x1a4151847d07c6)))) (q (q (q (w 0x20643da88410caa 0x19bc33986790f9a 0x6c1c583270ce2 0xf5401d811b034e) (w 0x4341b983f90a26 0x45412a403b80aa 0xfe4032815b08da 0xfe00a8007006a)) (q (w 0x134c0ac85ab164d 0x19d43a184e715da 0x21ec34a86930bfe 0x2cd40ad829b0666) (w 0x69c1128477021a 0xd401d803f07aa 0xe0018015000e 0x1e39982890e7d))) (q (q (w 0x560018b670edd 0xd341a2860d1721 0xc24231883e806b 0x118c5af84288077) (w 0xc0c2e88035081a 0x105c3bd875516ce 0x10aa01fc0030ede 0xd422a840d17e2)) (q (w 0x2d9c18185d10eee 0x1dbc20c877b0eaa 0xfc29c855f0006 0x13e44e08630806b) (w 0xdac1f083db008a 0x1dbc3aa82ff06fe 0x20ec420888f0006 0x1a6c34e869f0f42)))))) (q (q (q (q (q (w 0xd423182071426 0x1d5401f829b0a52 0xc3b786d70ef6 0xfe0b8815e806b) (w 0x1ae40d58a730d76 0x118c055873d08aa 0x1dbc3c186d70ba2 0x1163aa877b0006)) (q (w 0x1a74420803f0459 0x1cf422a8303008a 0x1e0c36b85d10156 0x57a022c0030ede) (w 0x1aec33980d503ba 0x1b41128c55004e 0x118c22a84170eaa 0x1b5c2e880ab0e7a))) (q (q (w 0x11602280030ede 0x89454a80270ce5 0x1141c2803f0097 0x1cf422a84170eaa) (w 0xb9435d85d10156 0xc3b786d70f06 0xfe001876f1012 0x2bac39e8a3b0d15)) (q (w 0xd443d86950bd6 0x1dbc36b803f0536 0x407040358006 0x8a404f86ba8003) (w 0xb14050403f842e 0x21ec5d2853e808b 0xe3452040558a52 0x1dc274405d80d6)))) (q (q (q (w 0x1760ab805c80cb 0x19dc04c813300c1 0x1a6439814f0296 0x5a424d81631451) (w 0x1f2c03a864880d7 0x110c1fe806b0abe 0xd400a8777051a 0x1ac182876480d7)) (q (w 0x4343b7877b0eaa 0x1ae01a80030e7a 0x78c35d8abd18e5 0xacc05f817b0022) (w 0x4745ae81a304e6 0x1ac01a80030ede 0x16403e8c588023 0xd4001876f0022))) (q (q (w 0x1ddc12780348023 0x172a01ac765002a 0x1a7c62982750032 0x6614d86930c56) (w 0x9ac22a8aff1529 0x8944ab80190cea 0x16c3bd87550abe 0x1dbc01a8011082e)) (q (w 0x16e00a87770006 0x1aec38a82b310fd 0x21ec34a8aa70bfe 0x16c20c84a50536) (w 0x543bb8011082e 0x4601a80030ede 0xbaa00ac0ab0e6d 0xfec07a40358a2a))))) (q (q (q (q (w 0xac367405b8a2a 0x1ed4132898e80d7 0x1d6231883280df 0x15203bc55d0069) (w 0x6203ec9571656 0x255c2308833182a 0x174448582bd056e 0x1dc2044c2250536)) (q (w 0x2d9c340401f803e 0x2d9c0418014811b 0x2340018011003e 0x560018011003e) (w 0x44041cb67003d 0x54048c259011b 0xc0c3c040158006 0x44001801f013f))) (q (q (w 0x17b41a140af802a 0x166430486190d32 0x29e449a8461070a 0x1b418185d112ae) (w 0x89420b87730e92 0x2d60088003003e 0xacc55e866f01a9 0xabc3628095029e)) (q (w 0x1154230815f03ba 0x8942e889570302 0x1a04036844f0e92 0x2bc05a81010e6e) (w 0x540088003003e 0x23200ac0030122 0x105c00a875f0006 0x560018011003e)))) (q (q (q (w 0x44046c94102b5 0x2ac3994091802a 0x24400a815b00ee 0xc008801f082e) (w 0x11540af86b280ef 0x39c0e785d105ca 0x56c2ae831716c2 0x7c20b8091002a)) (q (w 0x1de03b80030022 0x46c200855d04d9 0x1dc0468a210036 0x7c20b801502b6) (w 0x216200ac0110006 0x2eac27283250562 0x118c23083030a52 0x19bc304868b0ba2))) (q (q (w 0x158401a873480ef 0x4400a85391526 0x29a422e80358006 0x15201ac155006a) (w 0x11842318a3b0d16 0xedc5498737011b 0x1dcc3a480150536 0x174401a80030ed2)) (q (w 0xd600180350ed2 0x1344b686950109 0xa6c0aa82250592 0x1dac3a2801500da) (w 0x13601a8b670006 0x9c348869d00f9 0xedc14d8225004f 0x1343b487730e92))))))) (q (q (q (q (q (q (w 0xd601a80150006 0x13621283831089 0x96403ecb6700d5 0x1f201ac0350006) (w 0x2a4c00a40858006 0xc13887348123 0x1eac0ce40af8022 0x19d425c81030d72)) (q (w 0x1a4c40c87b50616 0x1184181805500ee 0x1ce203bc5d108c6 0xdec513807704e2) (w 0x11dc2e884550926 0xedc221829b015e 0x4401a83fb0122 0x16c3634077802a))) (q (q (w 0x4403b824f1526 0x9f202dc035002a 0x256c0c5807786b2 0x11542348269002e) (w 0xe6c4ad8076816b 0x8c249812f0146 0x1d3405a814b029e 0x89414d890b0566)) (q (w 0x1cd428a844300da 0x4401a83fb0006 0x1de02d80150122 0x124c1bd8a270095) (w 0xedc025c5d108aa 0x21a2051c3fb0886 0x2d40f7801700b2 0x1d3404a80230866)))) (q (q (q (w 0x28c03b40238886 0x1de008805b006a 0x118423187a100a9 0x1a1457687bd0ce2) (w 0x242c15980230d4a 0xa6c1b98477076e 0x145447d8189044a 0xfec3c684430d8e)) (q (w 0x93c1128b6d1526 0xc02d807700d6 0x8e01a8011002a 0x1a01ac44b0ed1) (w 0x2f6c3af84df04e2 0x14e4086829b0606 0xd4008810d080a 0x1e00180150046))) (q (q (w 0x1d243b980890ebd 0xc01a8007013e 0x962003c0150046 0x1e0018007010a) (w 0x30201ac401006d 0x2d04257849d05da 0x4ac0a1813f03ee 0x5ec045829700e6)) (q (w 0x1224248815f03ba 0x1cd4057851505d6 0x107c35a82610122 0x18b41638419084e) (w 0x1d1400a829b000e 0x1b3c06880110ed6 0xc011875d0056 0x1ccc04685d08057))))) (q (q (q (q (w 0x8c3b087411526 0x5414d800708ee 0x19845d440378056 0xa6c103801904a6) (w 0xe7c294803b01a2 0x15632e884a8033 0x16e16e82e317c2 0x1304261816700a9)) (q (w 0x34414d805b0032 0xac00a80370033 0x16e01a86c680ab 0xb5410e84e3050d) (w 0x16dc2e58b270c72 0x16b40ac8bef0466 0xa7c5c88aed0d92 0x1824337887b1456))) (q (q (w 0x16c51d85f50d16 0xc0c2e8803b08c2 0xe7c1b9829b08ee 0x15401b85291526) (w 0x4400a80070056 0x109c20f81228057 0x34402982bd056e 0x1d143b5875d0666)) (q (w 0xa6c23b80230006 0xac1128007002a 0x1d843a08026806f 0x11dc01180370032) (w 0x5411280070536 0x6c36640078056 0x8945b680888033 0x540118a930032)))) (q (q (q (w 0x1ac1b980110056 0x139a001c003000e 0x19d45098b2b00ea 0x1e34586930f6a) (w 0x5aa008c45f0185 0xaec5a283510a5e 0x109458c40158f6a 0x2c8406d80b88033)) (q (w 0x494090893f125e 0x5a00dc3f708da 0xf72011c32d07a6 0x2aa2013c00315b2) (w 0xfcc04982a50b12 0x372015c0030752 0xde19382bb0326 0x14e00181110f11))) (q (q (w 0xc02981110789 0x1104519898d0f62 0x24c113800907fa 0xc1ee80270006) (w 0xe240718188804f 0xc07681a1003a 0x5c1ad811e80a7 0x13c55488ab016e)) (q (w 0x2d9410b8af9155a 0xea41f4883506f6 0xfc428980f50326 0x1a0401386d902aa) (w 0x67a013c2bb0f06 0x1cfc0768039001e 0xfc428980f5004e 0x1b9a007c0030f06)))))) (q (q (q (q (q (w 0x1d1c00740278576 0x1d1c3c1400f8006 0x3c04140398006 0xc3a380390d02) (w 0x5c2088aba801f 0xfcc121831b0b12 0xa9436b80930056 0x1aea015c06b0006)) (q (w 0x5340ab811d030e 0xa4422e85290576 0x3c04980ad0166 0xac36b8003054a) (w 0x96412786d68073 0xae01583d50072 0x3c01cc5290cd1 0xc0c8402b8056))) (q (q (w 0x1562ad8018809f 0x16e12280e300e1 0x116435181750355 0x283456f898f09a2) (w 0xc7c294877b02ca 0x98c39782bb0716 0xac3bb8155001e 0x1c6001876f03a6)) (q (w 0xaa02dc00300b5 0xeaa015c0710156 0x20402b40718006 0x69404e830f0046) (w 0x5040968061008a 0x8e0018443103e 0x17435d804f03fd 0x1c43b7801d08ba)))) (q (q (q (w 0xc015873d0126 0x1144bf8258808b 0xac39e809300e2 0x1ea022c0030dae) (w 0xc0c033802502da 0xe243b782910eae 0xa94029824100b6 0x114015873d01da)) (q (w 0x15452a404f8006 0xe2c29481d90022 0x4c112838b0086 0x1b43aa877b001e) (w 0x1dbc55a8777009e 0xc022802b0e7a 0x1ca43a788c28023 0xcac11282c90716))) (q (q (w 0x3c0f28135009a 0x13c03687550ef6 0x4c0088303008a 0x10e001802b0e7a) (w 0x3b401180330ead 0x8e00185190886 0x2840bf800d01c9 0xc40f80010886)) (q (w 0x2fc250802300f2 0x3b440f81830002 0x441ea804f021a 0x1ddc015873d008a) (w 0x1b1a000c0030086 0x17c21d400d8cd2 0xc1d4851103da 0x4600083f10092))))) (q (q (q (q (w 0xa9407a881f0b11 0x180c011c0030002 0x12a2015c0110e6a 0x15340ef82f715c6) (w 0x207c001800f0a72 0xa94130803385b6 0xe400180010056 0x4600780110e6a)) (q (w 0x98401182a50065 0x32011c0030002 0xf544ba8259049e 0x3c29480230022) (w 0xae0118011062e 0x401580a50d8d 0x1d3c00c40338006 0x4d442287291186))) (q (q (w 0x1b418182c90716 0x1cbc0078155044a 0xcc39c80230022 0x110c025400f8056) (w 0xcc007873707f6 0x41db80230056 0x1454256400f8022 0x6001800f0002)) (q (w 0xc15282df0931 0x14b40bb8b3c801f 0x1a7c22c87a10cea 0x11c2aa802f0d36) (w 0x14a41c587b909a2 0x1dec39e84230576 0x1cbc000800f0eca 0x414058400f8dae)))) (q (q (q (w 0x29c27e850708e6 0x2c0c2cb854b0eb2 0xc395811103da 0x6660784cf0023) (w 0x156c2aa87ed01bd 0x1f0438a40238a52 0x1164268832b0046 0x108c01783eb08be)) (q (w 0x2a011c38b044a 0x19ec034809b0b86 0x135c607899d002e 0x97403284cf09b2) (w 0x1aec39581ed0022 0x158c39e8225120e 0x62005c00308ee 0x126400585fb0cea))) (q (q (w 0x1cbc15d85630046 0x1b5c39e877b08ee 0xc1c580010eca 0x1cf2005c00f0ede) (w 0x2c00087650062 0x5c23980d68017 0x2c0c56d84fd09ae 0x43a881110262)) (q (w 0x106421187830006 0x1dbc23b8563021a 0x3e0008765096e 0x208450589b30e75) (w 0x1e7c3da859d0caa 0x17d42fc85fd007a 0xaec4d1881b0396 0x1d943978155044a)))))))) (q (q (q (q (q (w 0x1cf4005877b0002 0x97c25440118006 0x21c02f40178956 0x18404c802d1212) (w 0xa8416b827f042e 0x17bc3b181e10fd6 0x3e4385857102e2 0x44c0e686bb00b2)) (q (w 0x10243bd808f11a2 0x1e0c1c58477021a 0x8420b876f03da 0x17fc00081550eca) (w 0x194c33a86590b46 0x267a00cc0030d12 0x105c3b7856302ba 0x143c3c180010eca))) (q (q (w 0x31405385030a12 0x1cbc088800f0032 0x2c08684090e7a 0xa94000878308ee) (w 0x444008400f8006 0x3e001800f0f06 0x43b2877b0009 0x16005873d001e)) (q (w 0x2b2005c0030c51 0x9c111400f835e 0x460008b670eba 0x1acc0888a3704b5) (w 0x126400881570ffe 0x4600180010d9a 0x442c183b500d5 0xc00280010d9a)))) (q (q (q (w 0xc000800e8023 0xa941308111001f 0x41a00cc0030932 0x62010c2bb0326) (w 0x2a00cc005004e 0x3140ef402387f2 0x1214327801704a2 0x98400782910716)) (q (w 0xc2118005054a 0xbe40148622802f 0x17fc2e187cd05ae 0x22e432c864f0982) (w 0x1b8c112838b090a 0x6400b80030846 0x8c00240178022 0xa94130800e8033))) (q (q (w 0x44401b800f8006 0x8e00180050932 0x1429b803100d5 0x4600880230a72) (w 0x7c40f680730081 0xab42918079080a 0x41528261001e 0x4406780370006)) (q (w 0x460028477002e 0x1f400880190d8d 0x5e20b801e8023 0x11dc00cc1110ac1) (w 0x415282ad0a3e 0xc002800f04c2 0x236c07e8998800b 0x894164806d0e52))))) (q (q (q (q (w 0x8e00181550326 0x4a43098659041d 0x8940aa822b00da 0x4439780050046) (w 0xee442086d48047 0x5541938a550ce6 0x8941c580010e66 0x8c00880050592)) (q (w 0x460018018800b 0x3b200cc00303d9 0xc07b40238006 0xa60018110804f) (w 0x1382015c003026d 0xc09e402d8006 0xc60018078805f 0x77a019c0030305))) (q (q (w 0xc10040378006 0x10600180ea807b 0x1caa021c0030559 0xc1c040458006) (w 0x126001834e808f 0xa92025c0030151 0xc009404d8006 0x13e00181c68027)) (q (w 0x72029c0030481 0x24040c440038006 0x762818501008a 0x135c54085271689) (w 0xac403f40558052 0xd941a3405781fe 0x2a54273852f065e 0x27cc33485f50cde)))) (q (q (q (w 0x1cbc11282bb0042 0x1ddc014800e8043 0x143bc8021000a 0x984008851e80b3) (w 0x143bb8513001e 0x4602c85290cd2 0x4202804301e9 0x243bb8261009a)) (q (w 0x96418b8011000a 0x2600280110ed2 0x240c6801b0dad 0x2cb40cd826e8023) (w 0x133c1b0895108ca 0x645408677007e 0xf54014875100aa 0x13bc29385590ef6))) (q (q (w 0xaec2aa852f09e2 0x4400087650f06 0x240c6872f000a 0x122c1978646807f) (w 0x17ac40c80150cea 0x18bc312862b0bfe 0x15542ac84f3007e 0x1dec1ea800512aa)) (w 0x56004818d0576 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,12282134568),(2,1491041),(3,115154796396161311636324398),(4,15033876535),(5,1769625),(6,819738703252758552),(7,16711647272),(8,968373979134099480),(9,1499169),(10,14094280846297862168616),(11,136903559970901),(12,1761427),(13,15101255833),(14,135799954784388),(15,136903559970902),(16,100063880077353),(17,1499315),(18,104465886666792),(19,1417381),(20,2072765),(21,12617965732),(22,16711663799),(23,16510279828),(24,1548462),(25,11946795156),(26,136904298405928),(27,15235055764),(28,8389058601),(29,67076048437327),(30,1499309),(32,12282175621),(33,135805257023652),(34,1253525),(35,1220742),(36,120958896709765),(37,4612176942675695804420),(38,1351720),(39,16510279855),(40,122060287959103),(41,12617965608),(43,940872213290149379972167704601),(49,16980091054),(53,14362001432),(55,1860055371419795511),(57,80274080735272),(75,8302016714654820139143),(94,155037179535383),(95,12819292332),(108,34714455183451492110877114635242245172767150514182),(116,135252212564140),(127,1878068120661958733),(162,936844939492425768),(169,47834460708919),(176,68723168059417),(196,9798992004),(198,136904298913832),(217,34087612235784),(222,1044931881579380775),(249,28991602750),(252,9298203972522743595172),(286,14021182889409796472877),(304,16712015912),(309,16644751454),(314,1711554783766814797),(322,1878034033922203674),(352,104465886683271),(370,5838675985),(373,140754200477736),(380,102769615554113014088409093),(395,47832447131673),(405,15053020595190753755202),(407,202331614855213),(442,16913186940),(473,68723503718448),(523,8322211925),(576,24696946767),(593,999899184713834631),(662,208915598639163),(722,3350811),(737,3547433),(738,175925551636497),(744,770135),(752,4161200166),(757,3547447),(767,3547457),(815,3449191),(826,3481969),(919,1491011),(936,16980336855),(954,175930249560109),(976,3416445),(998,3416405),(1004,67074370494502),(1016,262470492037476332793191841836),(1049,37782953658532082238308398),(1056,3449161),(1157,68723637977129),(1176,1333091880732508185),(1195,5839118384),(1205,124255820685381),(1223,25636610110),(1286,68723637878816),(1320,24025776207),(1333,139104865665236),(1346,47834460373014),(1354,24696717353),(1358,309517049860838085356178350126),(1374,27716673598),(1381,135252212596799),(1395,170427993702422),(1432,262472003526792244406432153644),(1456,1139528367697477686),(1497,2535563671855448907461402672087084),(1599,1139547610023706840),(1601,391858251719172118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1cc0c484a3012d 0xa43a880190092 0x171435d846d0892 0x1e0c00a86a30bfe) (w 0x56004818d0022 0xa142d280bd15cd 0x1fc4195823b052a 0xc6424e896a8033)) (q (w 0xdfc1808a510902 0x19d434e865f1082 0x107c06c40298d3e 0xcbc13a80290032) (w 0x17ac3e687a10cea 0x1a7c0cc819b0bfe 0x15543ec86a30d36 0x14a43bd872f0576))) (q (q (w 0x8f2014c0010eca 0x5201fcbb31066 0x240c6804d0052 0xe401080118022) (w 0x5c53540118022 0x85c0de401586ea 0x1dd413a8018802f 0x189434d81990bd6)) (q (w 0x1f640f985f50d16 0xc0c55e8461131e 0x14a413582bb02a6 0x29ac3b2877b06ea) (w 0x44397800100d6 0x20cc01f853c8033 0x66415f868b0cde 0x2a14641846100de)))) (q (q (q (w 0x14a401d85d10606 0x1dec0808375073e 0x643b78a6b0eca 0x66008872f0002) (w 0xecc15d80170bc1 0xa44175855d06ea 0x64130800f0086 0x440048001009a)) (q (w 0x1ac0b0801e802f 0x860108016803f 0x34005c4010015 0x5c00c85290012) (w 0x6400f83170042 0x7e2004c011002e 0x4e401b400d8002 0x63439e4011828a))) (q (q (w 0x5e00280090e6e 0x1439b801b0d8d 0x31fc39f40198012 0x7e028898e8037) (w 0x106417c852d0095 0x139c0c7837b0926 0x19d449881b5152a 0x1a7c2e187cd0f42)) (q (w 0x1b400f86a30d36 0xfd400d822508da 0x439980170e7a 0x2439b846d0032) (w 0x443574017800a 0x12441728031001a 0x1b1c291851f091a 0xd4130800f0086))))) (q (q (q (q (w 0x1cd45b08737009a 0x1400080170e7a 0x2c363400d8012 0x1400487370e7a) (w 0x63c07f8b30800b 0x6cc34d829d052a 0x2e29485551216 0x1c29f80571539)) (q (w 0x2c15e82b71066 0x14a42e8895708c2 0x1cbc003c06d044a 0x1400680150e72) (w 0x2439980170e6a 0xb1401240058002 0x14c0018031008e 0x9c0744003800a))) (q (q (w 0x2602780630056 0x22000c0010ec9 0x263c180050a2e 0x8c1128acb1419) (w 0x2428b80130006 0xf405f4009800a 0x24005c02d000a 0x12004c76f000a)) (q (w 0x74017400b8016 0xcc08e80bf0582 0x140208023008a 0x1d5420b80070dae) (w 0xc00480010ef6 0x16 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h32 h36 h44 h51 h56 h58 h59 h63 h64 h75 h78 h79 h80 h92 h100 h114 h115 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),Z2268,Z3620⟩,⟨(R Z192 u100 100),(R u21 Z1449 21),(R Z2459 u64 64),Z3841⟩,⟨Z522,(R u51 (R u36 Z1771 36) 51),(R u121 Z2937 121),Z4013⟩,⟨Z926,(R u56 Z2019 56),Z3339,Z4159⟩⟩,⟨⟨(R u1 Z39 1),(R u56 (R u32 Z1197 32) 56),Z2340,Z3680⟩,⟨(R u79 Z346 79),(R Z1525 u14 14),(R u114 Z2580 114),Z3885⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3101 u92 92) u122 122),Z4039⟩,⟨Z968,(R u57 Z2070 57),Z3437,Z968⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),Z2367,Z3747⟩,⟨(R u65 Z437 65),(R u63 Z1571 63),(R u37 (R u21 Z2710 21) 37),Z3921⟩,⟨(R (R u78 Z720 78) u80 80),Z1905,(R (R Z3181 u58 58) u64 64),Z4081⟩,⟨(R Z1039 u92 92),(R Z2142 u58 58),Z3514,(R Z1039 u92 92)⟩⟩,⟨⟨Z155,(R (R Z1340 u92 92) u122 122),(R u63 Z2394 63),Z3789⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2854 u115 115) u120 120) u127 127),Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4118⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3572,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R Z2275 u100 100),Z3652⟩,⟨Z285,(R u85 Z1481 85),Z2467,Z3868⟩,⟨(R Z534 u15 15),(R u51 Z1782 51),(R u121 Z2941 121),Z4020⟩,⟨Z930,(R u56 Z2025 56),Z3385,Z930⟩⟩,⟨⟨Z61,(R u56 (R u32 Z1202 32) 56),Z2350,Z3710⟩,⟨Z378,(R u78 Z1543 78),(R (R u114 Z2589 114) u122 122),Z3899⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1885 37),(R u63 (R u57 Z3106 57) 63),Z4045⟩,⟨(R Z985 u115 115),(R u121 Z2093 121),Z3471,(R Z985 u115 115)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),(R u78 Z2371 78),Z3756⟩,⟨Z463,(R u32 Z1608 32),(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u37 Z1910 37),(R Z3205 u122 122),Z4085⟩,⟨(R u21 Z1046 21),Z2158,Z3521,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3816⟩,⟨(R u78 Z498 78),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3319,Z4124⟩,⟨(R u21 Z1085 21),(R Z2220 u75 75),Z3578,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),(R u101 Z2304 101),Z3658⟩,⟨Z300,Z1500,Z2478,Z3876⟩,⟨Z567,(R (R Z1814 u100 100) u115 115),(R (R u121 Z2945 121) u122 122),Z4025⟩,⟨Z944,(R u56 Z2031 56),Z3420,Z944⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1232 u96 96) u120 120),(R Z2354 u14 14),Z3716⟩,⟨(R Z401 u80 80),(R Z1548 u96 96),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3905⟩,⟨(R u78 Z651 78),(R u101 Z1891 101),(R u63 (R u57 Z3118 57) 63),Z4052⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2106 121),Z3491,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),(R u78 Z2375 78),Z3760⟩,⟨Z475,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2767 56),Z3931⟩,⟨(R u32 Z794 32),(R u101 Z1933 101),(R Z3210 u122 122),Z4093⟩,⟨(R u85 Z1061 85),(R Z2168 u122 122),Z3540,(R u85 Z1061 85)⟩⟩,⟨⟨Z172,Z1385,(R u79 Z2421 79),Z3827⟩,⟨(R u78 Z503 78),(R u36 Z1725 36),(R u57 Z2924 57),Z3998⟩,⟨Z897,(R u101 Z1988 101),Z3325,Z4131⟩,⟨(R u85 Z1107 85),Z2252,Z3602,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1187 32),Z2329,Z3665⟩,⟨(R u79 Z334 79),(R u32 Z1511 32),(R Z2486 u80 80),Z3881⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3083,Z4032⟩,⟨(R u51 Z954 51),(R Z2059 u100 100),Z3432,(R u51 Z954 51)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2361,Z3722⟩,⟨Z406,(R u32 Z1558 32),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3913⟩,⟨(R u78 Z714 78),(R u101 Z1896 101),Z3158,Z4059⟩,⟨Z1025,Z2135,Z3508,Z1025⟩⟩,⟨⟨Z141,(R (R Z1336 u92 92) u122 122),(R u63 Z2385 63),Z3764⟩,⟨(R Z484 u14 14),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u114 Z2797 114),Z3938⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1938 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4099⟩,⟨(R u85 Z1073 85),Z2188,Z3566,(R u85 Z1073 85)⟩⟩,⟨⟨Z179,(R (R Z1391 u75 75) u92 92),Z2439,Z3831⟩,⟨Z515,(R u114 Z1758 114),(R u57 Z2928 57),Z4007⟩,⟨Z921,Z2009,Z3331,Z4139⟩,⟨(R u85 Z1112 85),Z2259,Z3616,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1141 21),(R Z2270 u100 100),Z3632⟩,⟨(R Z193 u100 100),(R u21 Z1452 21),(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨Z528,(R u51 (R u36 Z1773 36) 51),(R u121 Z2938 121),Z4014⟩,⟨(R u114 Z927 114),(R u36 Z2022 36),Z3341,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1199 32),Z2341,Z3684⟩,⟨(R Z349 u69 69),(R u78 Z1532 78),(R u114 Z2583 114),Z3886⟩,⟨(R (R Z615 u75 75) u92 92),(R u37 Z1875 37),(R (R Z3102 u92 92) u122 122),Z4040⟩,⟨Z970,(R u57 Z2074 57),Z3439,Z970⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),(R u78 Z2368 78),Z3749⟩,⟨(R Z455 u75 75),(R u79 Z1591 79),(R u37 (R u21 Z2719 21) 37),Z3922⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1906 37),(R (R Z3184 u58 58) u64 64),Z4082⟩,⟨(R Z1040 u92 92),(R (R Z2143 u44 44) u58 58),Z3515,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),Z1341,(R u63 Z2399 63),Z3791⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),(R u56 Z2875 56),Z3985⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4119⟩,⟨(R u21 Z1080 21),Z2217,Z3574,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),Z2276,Z3653⟩,⟨(R u78 Z287 78),(R u85 Z1487 85),Z2472,Z3873⟩,⟨(R Z538 u15 15),(R u51 Z1785 51),(R u121 Z2942 121),Z4021⟩,⟨Z936,(R u56 (R u36 Z2028 36) 56),Z3399,Z936⟩⟩,⟨⟨(R u65 Z63 65),Z1214,(R Z2351 u14 14),Z3712⟩,⟨Z383,Z1544,(R (R u114 Z2591 114) u122 122),Z3900⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),(R Z4047 u60 60)⟩,⟨(R Z988 u115 115),(R u121 Z2096 121),Z3473,(R Z988 u115 115)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),Z2372,Z3757⟩,⟨Z469,(R u32 Z1609 32),(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u37 Z1911 37),(R Z3206 u122 122),Z4086⟩,⟨(R u21 Z1057 21),(R Z2164 u122 122),Z3522,(R u21 Z1057 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1365 u28 28) u59 59),Z2413,Z3817⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3995⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1983 u55 55),Z3321,Z4127⟩,⟨(R u85 Z1103 85),(R Z2221 u75 75),Z3579,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),(R u101 Z2307 101),Z3660⟩,⟨(R (R Z321 u5 5) u15 15),(R u32 Z1501 32),(R Z2483 u80 80),Z3877⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1819 36),(R u121 Z3028 121),Z4028⟩,⟨(R u51 Z945 51),Z2046,Z3424,(R u51 Z945 51)⟩⟩,⟨⟨(R u65 Z67 65),Z1235,(R Z2355 u14 14),Z3718⟩,⟨(R Z403 u80 80),Z1553,(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3907⟩,⟨(R u79 Z660 79),(R u101 Z1892 101),(R u121 Z3137 121),Z4054⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2109 121),Z3495,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1311 u28 28) u58 58),Z2376,Z3761⟩,⟨Z479,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u56 Z2768 56),Z3934⟩,⟨Z795,(R u101 Z1934 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4094⟩,⟨(R u85 Z1065 85),(R Z2169 u122 122),Z3560,(R u85 Z1065 85)⟩⟩,⟨⟨Z173,(R (R Z1388 u75 75) u92 92),(R u79 Z2426 79),Z3828⟩,⟨(R u78 Z504 78),(R u36 Z1727 36),(R u57 Z2925 57),Z3999⟩,⟨(R Z906 u50 50),(R u101 Z1995 101),Z3326,Z4135⟩,⟨(R u85 Z1109 85),Z2253,Z3613,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1189 56),Z2330,Z3666⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),(R Z2487 u80 80),Z3882⟩,⟨Z606,(R (R u36 Z1840 36) u44 44),Z3095,Z4034⟩,⟨(R u51 Z956 51),(R (R Z2060 u100 100) u120 120),Z3433,(R u51 Z956 51)⟩⟩,⟨⟨Z87,(R u57 Z1248 57),(R u78 Z2362 78),Z3724⟩,⟨(R u1 Z408 1),(R u63 (R u32 Z1560 32) 63),(R u114 Z2688 114),(R Z3915 u60 60)⟩,⟨(R u78 Z716 78),(R u101 Z1898 101),Z3178,Z4060⟩,⟨(R Z1036 u92 92),(R (R Z2138 u44 44) u58 58),Z3509,(R Z1036 u92 92)⟩⟩,⟨⟨Z149,(R (R Z1337 u92 92) u122 122),Z2387,Z3784⟩,⟨(R u78 Z486 78),Z1659,(R u114 Z2798 114),Z3981⟩,⟨Z830,(R u101 Z1940 101),(R u63 (R (R Z3237 u55 55) u59 59) 63),Z4100⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3568,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z181,(R (R Z1392 u75 75) u92 92),Z2444,Z3832⟩,⟨Z516,(R Z1760 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩,⟨(R u114 Z922 114),Z2011,Z3333,(R Z4156 u60 60)⟩,⟨Z1128,Z2261,Z3617,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),(R Z2271 u100 100),Z3635⟩,⟨(R (R Z271 u5 5) u14 14),Z1470,(R (R Z2461 u44 44) u64 64),Z3861⟩,⟨Z532,(R u36 Z1774 36),(R u121 Z2939 121),Z4017⟩,⟨(R u114 Z928 114),(R u56 (R u36 Z2023 36) 56),Z3352,(R u114 Z928 114)⟩⟩,⟨⟨(R u1 Z44 1),(R u56 (R u32 Z1200 32) 56),Z2343,Z3707⟩,⟨Z370,Z1533,(R u114 Z2586 114),Z3895⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u37 Z1876 37),(R (R Z3104 u92 92) u122 122),Z4041⟩,⟨Z979,(R u57 Z2076 57),Z3449,Z979⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z1271 121),Z2369,Z3752⟩,⟨Z459,(R u79 Z1596 79),(R u37 (R u21 Z2720 21) 37),Z3923⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1907 37),Z3198,Z4083⟩,⟨(R Z1041 u92 92),Z2152,Z3517,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z157 36),Z1358,(R Z2404 u15 15),Z3792⟩,⟨(R u78 Z496 78),(R u101 (R u65 Z1692 65) 101),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3986⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),Z3317,(R Z4121 u60 60)⟩,⟨(R u21 Z1081 21),(R Z2218 u75 75),Z3575,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),(R u37 Z2278 37),Z3654⟩,⟨(R u78 Z288 78),(R u85 Z1488 85),Z2473,Z3874⟩,⟨Z565,Z1809,(R u121 Z2943 121),Z4023⟩,⟨Z941,(R u36 Z2029 36),Z3412,Z941⟩⟩,⟨⟨(R u65 Z64 65),Z1220,(R Z2352 u14 14),Z3713⟩,⟨Z386,(R u78 Z1545 78),(R (R u114 Z2592 114) u122 122),Z3901⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1889 101),(R u57 Z3112 57),Z4048⟩,⟨Z989,(R u121 Z2100 121),Z3475,Z989⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u78 Z2373 78),Z3758⟩,⟨Z473,(R u32 Z1614 32),(R u101 (R u85 Z2746 85) 101),Z3929⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1913 37),(R Z3207 u122 122),Z4091⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2166 u122 122),Z3524,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1366 u28 28) u59 59),(R u79 Z2415 79),Z3823⟩,⟨Z501,Z1712,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3996⟩,⟨Z883,(R u101 Z1985 101),Z3322,Z4128⟩,⟨(R u85 Z1104 85),(R Z2222 u75 75),Z3591,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),(R u101 Z2311 101),Z3661⟩,⟨(R u79 Z331 79),(R u32 Z1504 32),(R Z2484 u80 80),Z3879⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1822 36),(R u121 Z3029 121),Z4029⟩,⟨(R u51 Z946 51),Z2052,Z3427,(R u51 Z946 51)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2356,Z3719⟩,⟨(R Z404 u80 80),(R u32 Z1554 32),(R (R (R u51 Z2617 51) u52 52) u55 55),Z3908⟩,⟨(R u78 Z702 78),(R u101 Z1894 101),(R u121 Z3138 121),Z4055⟩,⟨(R (R Z1015 u28 28) u52 52),Z2112,Z3496,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u58 58),Z2382,Z3762⟩,⟨(R Z480 u14 14),(R (R u32 Z1630 32) u64 64),(R Z2778 u50 50),Z3935⟩,⟨(R u32 Z796 32),(R u101 Z1936 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R Z4097 u60 60)⟩,⟨(R u85 Z1068 85),Z2170,Z3563,(R u85 Z1068 85)⟩⟩,⟨⟨Z175,(R Z1389 u92 92),(R Z2429 u127 127),Z3829⟩,⟨Z505,(R Z1737 u50 50),(R u57 Z2926 57),Z4000⟩,⟨(R Z908 u50 50),(R u101 Z1997 101),Z3327,Z4136⟩,⟨(R u85 Z1110 85),Z2255,Z3614,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1191 32) 56),Z2332,Z3668⟩,⟨(R u79 Z343 79),(R u32 Z1515 32),Z2488,Z3883⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3099 u122 122),Z4036⟩,⟨Z957,Z2064,Z3434,Z957⟩⟩,⟨⟨Z88,(R u57 Z1251 57),(R u78 Z2365 78),Z3742⟩,⟨(R u1 Z417 1),(R u63 (R u32 Z1562 32) 63),(R (R (R Z2698 u100 100) u115 115) u120 120),Z3916⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1901 101),(R (R Z3179 u58 58) u64 64),(R Z4062 u60 60)⟩,⟨(R Z1037 u92 92),(R (R Z2140 u44 44) u58 58),Z3510,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1338 u92 92) u122 122),(R u63 Z2388 63),Z3786⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z2799,Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z3302,Z4114⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3569,Z1076⟩⟩,⟨⟨Z184,(R Z1393 u75 75),(R (R Z2456 u44 44) u64 64),Z3833⟩,⟨Z520,Z1765,(R u121 Z2935 121),(R Z4011 u60 60)⟩,⟨(R u114 Z924 114),(R u36 Z2016 36),Z3337,(R Z4157 u60 60)⟩,⟨Z1129,Z2262,Z3618,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1154 u55 55),(R Z2273 u100 100),Z3641⟩,⟨(R u78 Z284 78),(R u85 Z1475 85),Z2466,Z3866⟩,⟨(R Z533 u15 15),(R u51 (R u36 Z1775 36) 51),(R u121 Z2940 121),Z4018⟩,⟨(R u114 Z929 114),(R u36 Z2024 36),Z3378,(R u114 Z929 114)⟩⟩,⟨⟨(R u1 Z45 1),(R u56 Z1201 56),Z2346,Z3708⟩,⟨Z372,(R u78 Z1536 78),(R (R u114 Z2588 114) u122 122),Z3898⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1880 37),Z3105,Z4044⟩,⟨(R Z984 u115 115),(R u57 Z2080 57),Z3470,(R Z984 u115 115)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),(R u78 Z2370 78),Z3754⟩,⟨Z462,(R (R Z1601 u96 96) u127 127),(R u101 (R u85 Z2736 85) 101),Z3924⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 Z1908 37),Z3199,Z4084⟩,⟨(R u21 Z1044 21),Z2154,Z3519,(R u21 Z1044 21)⟩⟩,⟨⟨Z158,(R (R Z1363 u28 28) u59 59),Z2409,Z3810⟩,⟨(R u78 Z497 78),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),Z3318,Z4122⟩,⟨(R u21 Z1083 21),(R Z2219 u75 75),Z3577,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u37 Z2287 37),Z3656⟩,⟨(R u78 Z290 78),Z1496,Z2475,Z3875⟩,⟨Z566,(R (R Z1812 u100 100) u115 115),(R u121 Z2944 121),Z4024⟩,⟨(R u51 Z943 51),(R u56 (R u36 Z2030 36) 56),Z3417,(R u51 Z943 51)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1230 u96 96) u120 120),(R Z2353 u14 14),Z3715⟩,⟨(R Z400 u80 80),(R u78 Z1546 78),(R (R u114 Z2593 114) u122 122),Z3902⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1890 101),(R u63 (R u57 Z3117 57) 63),Z4051⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2102 121),Z3488,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,(R u78 Z2374 78),Z3759⟩,⟨Z474,(R u32 Z1620 32),Z2753,Z3930⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 Z1932 101),(R Z3209 u122 122),Z4092⟩,⟨(R u85 Z1060 85),(R Z2167 u122 122),Z3525,(R u85 Z1060 85)⟩⟩,⟨⟨Z162,(R Z1367 u59 59),(R u79 Z2417 79),Z3826⟩,⟨(R u78 Z502 78),(R u36 Z1723 36),(R u57 Z2923 57),Z3997⟩,⟨Z894,(R u101 Z1986 101),Z3323,(R Z4130 u60 60)⟩,⟨(R u85 Z1106 85),Z2250,Z3601,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2325,Z3663⟩,⟨Z333,Z1507,(R Z2485 u80 80),Z3880⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1831 36),(R u121 Z3041 121),(R Z4031 u60 60)⟩,⟨Z953,(R (R Z2058 u100 100) u120 120),Z3428,Z953⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R u78 Z2359 78),Z3721⟩,⟨(R Z405 u80 80),(R u63 (R u32 Z1557 32) 63),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3909⟩,⟨(R u78 Z703 78),(R u101 Z1895 101),(R Z3155 u127 127),Z4056⟩,⟨Z1021,Z2117,Z3501,Z1021⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1314 u28 28) u58 58),Z2383,Z3763⟩,⟨(R Z481 u14 14),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u114 Z2796 114),(R Z3937 u60 60)⟩,⟨(R u32 Z797 32),(R u101 Z1937 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4098 u60 60)⟩,⟨(R u85 Z1069 85),Z2181,Z3564,(R u85 Z1069 85)⟩⟩,⟨⟨Z178,(R (R Z1390 u75 75) u92 92),Z2435,Z3830⟩,⟨Z509,(R u114 Z1755 114),(R u57 Z2927 57),Z4006⟩,⟨Z920,(R u101 Z1999 101),Z3328,(R Z4138 u60 60)⟩,⟨(R u85 Z1111 85),Z2256,Z3615,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1193 32),Z2335,Z3670⟩,⟨(R u79 Z344 79),Z1518,(R u114 Z2579 114),Z3884⟩,⟨(R (R Z613 u75 75) u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3100 u92 92) u122 122),Z4037⟩,⟨Z967,(R u57 Z2067 57),Z3436,Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1256,Z2366,Z3746⟩,⟨(R u1 Z421 1),(R u63 Z1566 63),Z2700,Z3920⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R Z1904 u69 69) 101),(R (R Z3180 u58 58) u64 64),Z4063⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),Z3512,Z1038⟩⟩,⟨⟨(R u36 Z151 36),(R Z1339 u122 122),(R u63 Z2390 63),Z3787⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R Z2803 u120 120),Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4115⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3570,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z191 u100 100),Z1447,(R (R Z2458 u44 44) u64 64),Z3835⟩,⟨Z521,(R u36 Z1770 36),(R u121 Z2936 121),(R Z4012 u60 60)⟩,⟨(R u114 Z925 114),(R u56 (R u36 Z2017 36) 56),Z3338,Z4158⟩,⟨(R u21 Z1130 21),Z2265,Z3619,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
