import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2733671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 11879686309) (lf 132506252353681) (lf 139105067180221)) (node (lf 9887797121270329483268) (lf 32988906012692) (lf 16980353243) (lf 3293463)) (node (lf 1270064576834265106) (lf 8389107757) (lf 60480052543558) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 5369282628) (lf 9372026984762365821102) (lf 117659019165736))) (node (node (lf 1409359877) (lf 7449468967) (lf 1810643) (lf 69827176546366)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 140202833862875) (lf 3195179)) (node (lf 14966513807) (lf 69823216672815) (lf 136905372803303) (lf 15771762704)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 16107601972))) (node (node (lf 1105927) (lf 3288703017) (lf 47834259308566) (lf 141304359002353)) (node (lf 1220629) (lf 136901614297269) (lf 6510329948) (lf 3162439)) (node (lf 29140078370853) (lf 1614019) (lf 68726792429645) (lf 1966108)) (node (lf 128104984289445) (lf 8707854109071898083468) (lf 1859795) (lf 15302418532))) (node (node (lf 1122313) (lf 3557187603) (lf 8255168603) (lf 3227907)) (node (lf 47832446984211) (lf 12685107355) (lf 59380406698020) (lf 3342675)) (node (lf 125905424130181) (lf 6912860231) (lf 9298226494919463764140) (lf 15301640227)) (node (lf 1417379) (lf 16040845519) (lf 16980598971) (lf 126458870415456)))) (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 1080987069898653840) (lf 141304224522429)) (node (lf 1216014783430647814) (lf 103915996995749) (lf 16980353229) (lf 3326235)) (node (lf 119859250946194) (lf 95509714816837451367415836) (lf 131407277777063) (lf 3187075)) (node (lf 127005338443943) (lf 647245) (lf 132507192107217) (lf 15771959336))) (node (node (lf 2483200005) (lf 11879702695) (lf 1810629) (lf 141304358985919)) (node (lf 1204243) (lf 30239925518358) (lf 15101321423) (lf 3326251)) (node (lf 15100813457) (lf 17114325179) (lf 132506789388457) (lf 139647641436176)) (node (lf 26391030841380) (lf 7315529805) (lf 9445818464106941382832) (lf 13087719478))) (node (node (lf 2617434119) (lf 97318524493969) (lf 14430036119) (lf 141304358904033)) (node (lf 3557007381) (lf 136351858475188) (lf 17248821409) (lf 3162443)) (node (lf 55528088969221) (lf 1613893) (lf 1639378441399271468) (lf 11274616867)) (node (lf 128105521225897) (lf 7449747535) (lf 2039929) (lf 16644595832))) (node (node (lf 2751537159) (lf 12282405043) (lf 1810525) (lf 3318163)) (node (lf 14429642899) (lf 16845856923) (lf 125909316706469) (lf 3342685)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 1648378493358686254) (lf 1925155)) (node (lf 1925295) (lf 6510223439) (lf 9372081034554964132026) (lf 138553498501216)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 6107586579) (lf 1153060609606779068)) (node (lf 11745222791) (lf 101716973625493) (lf 69825498701915) (lf 3309861)) (node (lf 414347110381682700) (lf 138551150198956) (lf 1071984270166999238) (lf 92368640737296)) (node (lf 100617059360903) (lf 1695949) (lf 141303419363505) (lf 139649252048936))) (node (node (lf 10000343173) (lf 11745419407) (lf 120960373522580) (lf 140204578824383)) (node (lf 1812127763) (lf 101717107859607) (lf 17114587355) (lf 3309875)) (node (lf 319523) (lf 17114325167) (lf 1080992019110461608) (lf 12080021532)) (node (lf 97318121824421) (lf 14027432133) (lf 1007667) (lf 126456051843126))) (node (node (lf 11208302727) (lf 132503030833321) (lf 2040023) (lf 141303956250849)) (node (lf 12147925125) (lf 4228358203) (lf 15504023779) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 1459221259950268420) (lf 139104396091597) (lf 12214255651)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 2056315) (lf 125358687682646))) (node (node (lf 2751602697) (lf 12282388627) (lf 68725987057741) (lf 3326223)) (node (lf 14429905047) (lf 4094124061) (lf 1062977070778040516) (lf 3178861)) (node (lf 30239724216359) (lf 118211393151111) (lf 132507192058031) (lf 16644333688)) (node (lf 1417261) (lf 6510223377) (lf 68726792364093) (lf 16107995236)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 1728659) (lf 69827243663423)) (node (lf 360314359609655304) (lf 828761849185206420) (lf 69825364451415) (lf 3227943)) (node (lf 10805764239) (lf 4228309039) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 8486322024707362447522) (lf 1695939) (lf 141303419347121) (lf 123157382692916))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 47834326425623) (lf 1153061709118423230)) (node (lf 14161191059) (lf 828762948696850582) (lf 17114587343) (lf 3178821)) (node (lf 1368227) (lf 507964) (lf 1958123) (lf 15033171996)) (node (lf 101716705222823) (lf 15906480325) (lf 67076786634802) (lf 138550679928886))) (node (node (lf 11208417415) (lf 1080961229026328744) (lf 6376104027) (lf 1157563659344281824)) (node (lf 5838659603) (lf 4228341787) (lf 59930162520101) (lf 3293521)) (node (lf 95119098552453) (lf 15369543813) (lf 139104127590573) (lf 14362001443)) (node (lf 483373) (lf 14966989007) (lf 8523833435) (lf 136353804124246))) (node (node (lf 92918464454789) (lf 33538661834789) (lf 12839366271999406604316) (lf 3326229)) (node (lf 1476558856) (lf 4094074925) (lf 1062977070777794724) (lf 3342701)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 140203773452495) (lf 17046986878)) (node (lf 7315267629) (lf 132505178595473) (lf 68726725247036) (lf 15772467302))))) (node (node (node (node (node (lf 155653) (lf 1966315) (lf 155653) (lf 155653)) (lf 12685025453) (lf 1080987069898670284) (lf 139105067049149)) (node (lf 95117487743109) (lf 29140413874196) (lf 15101305037) (lf 3326231)) (node (lf 12550627475) (lf 8389107741) (lf 60480052543526) (lf 3309935)) (node (lf 88859811120685952352403462) (lf 4698177544) (lf 9372022478413690945710) (lf 123156577386536))) (node (node (lf 2483101701) (lf 4228243471) (lf 1728709) (lf 69827176415294)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 15101321435) (lf 3244331)) (node (lf 999903581619568790) (lf 11732696719070832541742) (lf 132506789404841) (lf 16107307024)) (node (lf 22542605918217) (lf 1679437) (lf 9445818464107210014896) (lf 136351522422836))) (node (node (lf 1543577607) (lf 3288702993) (lf 51682885550102) (lf 141304359002337)) (node (lf 1946329107) (lf 136901614297257) (lf 6510329936) (lf 3227975)) (node (lf 55528357437477) (lf 1630403) (lf 68726792429613) (lf 16643981340)) (node (lf 128105521160357) (lf 1695823) (lf 1859763) (lf 15436636262))) (node (node (lf 1140924423) (lf 3959873587) (lf 16846135515) (lf 3252619)) (node (lf 47832446984199) (lf 16845873339) (lf 55531914428452) (lf 3178845)) (node (lf 125906229502117) (lf 6912925767) (lf 1957999) (lf 15302156388)) (node (lf 1532077) (lf 16040714383) (lf 17114816731) (lf 15772418144)))) (node (node (node (node (lf 1204357) (lf 16644964472) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 1728595) (lf 139104127525053)) (node (lf 9731956871) (lf 99517816152213) (lf 1135030266232520908) (lf 3178789)) (node (lf 33537050976269) (lf 139100906021045) (lf 128108608413863) (lf 3219847)) (node (lf 100616656707719) (lf 745549) (lf 132507192107185) (lf 16107503656))) (node (node (lf 4630683653) (lf 12819243183) (lf 1810581) (lf 141304358887615)) (node (lf 1543675923) (lf 34088551759894) (lf 17114603743) (lf 3178801)) (node (lf 15033704592) (lf 12819292335) (lf 136904835899561) (lf 286748)) (node (lf 22542538801160) (lf 6241755205) (lf 9445818463007429755056) (lf 117659958689846))) (node (node (lf 4764917767) (lf 132503030849705) (lf 122609976533143) (lf 141304224751857)) (node (lf 3556941829) (lf 136351858475176) (lf 9445746397716005126304) (lf 3195211)) (node (lf 29140078338053) (lf 6778626117) (lf 139104396091621) (lf 11275624488)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 17249018089) (lf 16913031292))) (node (node (lf 1140924421) (lf 12550840499) (lf 68725987057755) (lf 3326211)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 130307766132901) (lf 3211615)) (node (lf 8412526037914533249156) (lf 56630687883271) (lf 1648386740299874350) (lf 1925283)) (node (lf 1532067) (lf 5436465169) (lf 2072701) (lf 139653010145376)))) (node (node (node (node (lf 1335431) (lf 139654620758136) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 1522266157846519826) (lf 1139548160517701820)) (node (lf 13892968591) (lf 103915996881045) (lf 53332690001999) (lf 3326245)) (node (lf 414364153013288980) (lf 1564735) (lf 1071984270166999206) (lf 98965710602256)) (node (lf 127005875364007) (lf 1679555) (lf 141303419347177) (lf 100067638165556))) (node (node (lf 11074084997) (lf 16040452263) (lf 1761367) (lf 140203773386943)) (node (lf 5570224147) (lf 105015642742935) (lf 140202699579599) (lf 3277117)) (node (lf 417827) (lf 4228358193) (lf 1117020816129425576) (lf 12214255644)) (node (lf 101716168335525) (lf 14832771277) (lf 811091) (lf 15772074038))) (node (node (lf 13355786375) (lf 132503030833297) (lf 2040033) (lf 1157564759124410592)) (node (lf 98966046916740) (lf 4094124083) (lf 8634112179769926238370) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 139104396091565) (lf 12215148598)) (node (lf 8560118009301034123400) (lf 7449731087) (lf 8523849851) (lf 126458199326806))) (node (node (lf 139273) (lf 12550824083) (lf 53332555702301) (lf 3227925)) (node (lf 118209782145159) (lf 8389107771) (lf 1062977070778040484) (lf 3195245)) (node (lf 56628003282983) (lf 127007486173319) (lf 140203907735759) (lf 16912449571)) (node (lf 3288703013) (lf 12396644407632502292496) (lf 68727664902236) (lf 136354743648356)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 14698602707) (lf 69827243532351)) (node (lf 88520417992845) (lf 846776247694688404) (lf 69825364418639) (lf 3309863)) (node (lf 12819112087) (lf 8523341879) (lf 132506789404901) (lf 123154966773776)) (node (lf 8486285992611741450374) (lf 1794255) (lf 132507057660081) (lf 125356405981236))) (node (node (lf 13221601413) (lf 1450033) (lf 52232641372183) (lf 1153061708313116862)) (node (lf 14161207443) (lf 855785096552431766) (lf 1843297) (lf 3227973)) (node (lf 1466531) (lf 4161241136) (lf 1925347) (lf 15301640220)) (node (lf 128104984289447) (lf 13758931085) (lf 2056419) (lf 139650191573046))) (node (node (lf 13355901063) (lf 1466419) (lf 6241869907) (lf 3162371)) (node (lf 3691175943) (lf 8254906427) (lf 55531981545509) (lf 3162451)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 130307497500845) (lf 14362632278)) (node (lf 483375) (lf 14966972615) (lf 8523833403) (lf 138552827412566))) (node (node (lf 92368171745412) (lf 29140480991253) (lf 12839492372788972978204) (lf 3162391)) (node (lf 180232) (lf 4094074909) (lf 1892455) (lf 3162479)) (node (lf 56628540203047) (lf 4765294601) (lf 140203773452463) (lf 98967321215016)) (node (lf 4094009381) (lf 132506252353741) (lf 141304224768221) (lf 16108011622))))) (node (node (node (node (node (lf 155655) (lf 16644923512) (lf 155655) (lf 155655)) (lf 15906250925) (lf 1008921229322190992) (lf 141304224653533)) (node (lf 112709673787525) (lf 32988905898004) (lf 16980386013) (lf 3244315)) (node (lf 14698111123) (lf 68723570810925) (lf 56631426072614) (lf 3342703)) (node (lf 100617059377319) (lf 5369282568) (lf 132507192107241) (lf 125355600674856))) (node (node (lf 4630585349) (lf 7449600047) (lf 1728661) (lf 69826371108926)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 140202833862871) (lf 3260715)) (node (lf 999903581619536014) (lf 12819325111) (lf 136904835915945) (lf 136349106503696)) (node (lf 26940786663433) (lf 5436448837) (lf 8892402629997261095088) (lf 138550545711156))) (node (node (lf 2617319431) (lf 3288670225) (lf 14967038151) (lf 141304358969585)) (node (lf 3556941843) (lf 136901614280873) (lf 6510313552) (lf 3293511)) (node (lf 29139809902597) (lf 1728707) (lf 68726792233005) (lf 16912449564)) (node (lf 128104447385737) (lf 5436465223) (lf 1728691) (lf 1925315))) (node (node (lf 2751537159) (lf 3691405331) (lf 16846119067) (lf 3260675)) (node (lf 10256777044238822162438) (lf 16845889723) (lf 486444291670442020) (lf 3277149)) (node (lf 125906229436549) (lf 5839052807) (lf 69826438291535) (lf 15435874339)) (node (lf 1925293) (lf 8781650092566125265038) (lf 17114816699) (lf 16107962464)))) (node (node (node (node (lf 1335429) (lf 16913399932) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 6107619411) (lf 1153060609606910172)) (node (lf 11745239183) (lf 103916265447589) (lf 1826911) (lf 3195173)) (node (lf 51131384569877) (lf 139100905971885) (lf 127008828350631) (lf 9663905808)) (node (lf 127005875314855) (lf 745551) (lf 141303419363561) (lf 136350717116456))) (node (node (lf 4630814725) (lf 16040468655) (lf 1613973) (lf 141304358756543)) (node (lf 3422724115) (lf 101717107957927) (lf 140202699612375) (lf 3211569)) (node (lf 1335331) (lf 140200551833775) (lf 136905372803241) (lf 1335324)) (node (lf 26391030841352) (lf 7315497029) (lf 1007715) (lf 123157516910646))) (node (node (lf 4765048839) (lf 132503030849681) (lf 999917328870719638) (lf 141304224751841)) (node (lf 10182836931262867980292) (lf 136351858458792) (lf 1859683) (lf 3244363)) (node (lf 55528894341157) (lf 5167947781) (lf 132507057823949) (lf 12080021539)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 17249018041) (lf 17047249022))) (node (node (lf 2751537157) (lf 12148170899) (lf 53332555816989) (lf 3350935)) (node (lf 12282159239) (lf 1548349) (lf 128108474179749) (lf 3318163)) (node (lf 8412526040113556504708) (lf 12027736550504854511622) (lf 140203907735783) (lf 1966115)) (node (lf 1925307) (lf 6510223437) (lf 68727732019293) (lf 126459138850916)))) (node (node (node (node (lf 1597575) (lf 139654889193596) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 1761491) (lf 1153060608667254972)) (node (lf 1187857) (lf 846777897163571364) (lf 69825498701911) (lf 3162407)) (node (lf 414364153013288972) (lf 4228341815) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 127005875298439) (lf 1794253) (lf 132507057856721) (lf 13087703092))) (node (node (lf 13221568645) (lf 16040583343) (lf 52232641470535) (lf 1153061709118554334)) (node (lf 3025491222364862709779) (lf 855785096552530086) (lf 14967038159) (lf 3277119)) (node (lf 811043) (lf 4161241136) (lf 1117024664621449384) (lf 1597468)) (node (lf 92919941079177) (lf 15906513101) (lf 811059) (lf 16107618358))) (node (node (lf 11208351879) (lf 132503030800529) (lf 16644833494) (lf 1157564759124345056)) (node (lf 1237015) (lf 8254890043) (lf 1876069) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 13758931077) (lf 132507057627309) (lf 1597475)) (node (lf 8560118009301034107016) (lf 4058707078566841466894) (lf 8389615707) (lf 15772336214))) (node (node (lf 335881) (lf 6863008549520194945170) (lf 68725987057693) (lf 3277077)) (node (lf 1543675913) (lf 68723570860085) (lf 1044961022799544484) (lf 3244397)) (node (lf 30239321546759) (lf 127008023044231) (lf 140203907735727) (lf 16912769148)) (node (lf 4094042157) (lf 132506252353743) (lf 68727664902204) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 14430134419) (lf 69826438225983)) (node (lf 97317584773263) (lf 846777897163456660) (lf 12913288357932669026382) (lf 3326247)) (node (lf 14966595727) (lf 8523341871) (lf 136904835916005) (lf 125353990062096)) (node (lf 8486322024707295297670) (lf 1925327) (lf 141303419314353) (lf 126455917625396))) (node (node (lf 11074183301) (lf 3288719401) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 14161240211) (lf 855784546461073558) (lf 53332690051153) (lf 3293509)) (node (lf 1859747) (lf 507952) (lf 2056427) (lf 15435874332)) (node (lf 128105521160359) (lf 15906611405) (lf 2056403) (lf 14362894422))) (node (node (lf 13356032135) (lf 3691421747) (lf 8255152219) (lf 3187075)) (node (lf 5838659591) (lf 12819341499) (lf 59930162274341) (lf 3227987)) (node (lf 99517145063557) (lf 1630279) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 1342104577880981538) (lf 16040714439) (lf 17114833147) (lf 139652339056726))) (node (node (lf 1155085) (lf 33538661720085) (lf 15101305051) (lf 3227927)) (node (lf 163848) (lf 8389107765) (lf 56631493189671) (lf 3211631)) (node (lf 56628540137479) (lf 5436399625) (lf 131407143362735) (lf 100066832859176)) (node (lf 7315234853) (lf 123709085556881) (lf 141304224768189) (lf 136354877866086))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16913358972) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 12684992677) (lf 1080987069898670224) (lf 141304224653501)) (node (lf 112161729912964) (lf 101716973740181) (lf 139103322218701) (lf 3277083)) (node (lf 14698373275) (lf 68723570810909) (lf 60480052314150) (lf 3252619)) (node (lf 96218610196615) (lf 5369266184) (lf 141303419363565) (lf 126455112319016))) (node (node (lf 1409392645) (lf 4058562945784431820814) (lf 14161584277) (lf 141304358985967)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 140202833862863) (lf 3309867)) (node (lf 999903581216882830) (lf 140200551866551) (lf 136905372803301) (lf 138548129792016)) (node (lf 26940786647049) (lf 6241787981) (lf 9445818464107209818288) (lf 139650057355316))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 14967038103) (lf 141304358969569)) (node (lf 1946329093) (lf 101717040857256) (lf 17248821457) (lf 3342663)) (node (lf 55528894308389) (lf 1859779) (lf 1639370194458083372) (lf 17046683676)) (node (lf 101716705222793) (lf 6376005711) (lf 137454121795762) (lf 1966275))) (node (node (lf 73735) (lf 92484965266054652776169490) (lf 9224371956933029675162) (lf 3293443)) (node (lf 12282159251) (lf 12550824091) (lf 59380406452260) (lf 3293533)) (node (lf 6641602578041397330052) (lf 6912794631) (lf 69826438291503) (lf 15436374118)) (node (lf 1532079) (lf 1712209) (lf 16846119099) (lf 136354475212896)))) (node (node (node (node (lf 1597573) (lf 17047617662) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 5839151123) (lf 1153060609606910140)) (node (lf 13892722831) (lf 103916265447573) (lf 53332690034775) (lf 3227941)) (node (lf 270231922305826828) (lf 103916332548268) (lf 131407143297191) (lf 10939924496)) (node (lf 127004935774343) (lf 181425459019852) (lf 141303419363537) (lf 138549740404776))) (node (node (lf 9463472261) (lf 12819226791) (lf 14832672917) (lf 140204578824415)) (node (lf 5570207763) (lf 105015777091751) (lf 14967070935) (lf 3227955)) (node (lf 303139) (lf 17114325175) (lf 1117024664621465828) (lf 11274616860)) (node (lf 26391030824968) (lf 7315628109) (lf 1007699) (lf 125356540198966))) (node (node (lf 10134560903) (lf 97318390276241) (lf 1843415) (lf 141304224686305)) (node (lf 12147925139) (lf 1531963) (lf 6913040483) (lf 3260747)) (node (lf 55528894275589) (lf 6778560517) (lf 132507057823917) (lf 12080930868)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 140754200363192) (lf 123159664394326))) (node (node (lf 73733) (lf 12550856883) (lf 68725718605853) (lf 3244301)) (node (lf 14429642887) (lf 4094124085) (lf 130307497435301) (lf 3342687)) (node (lf 1368103) (lf 127008023109831) (lf 132507192058063) (lf 1966243)) (node (lf 1053944579064430754) (lf 53331750395921) (lf 68727732019261) (lf 15772450916)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 1794259) (lf 2089087)) (node (lf 360297316978098184) (lf 846777897163571348) (lf 69825498701903) (lf 3211559)) (node (lf 10805797007) (lf 8523341883) (lf 1071984270166769830) (lf 13087408144)) (node (lf 6715398561535624495238) (lf 1925325) (lf 132507057856689) (lf 117659824472116))) (node (node (lf 10000375941) (lf 16040452239) (lf 52232641470487) (lf 1153061709118554302)) (node (lf 10134659219) (lf 855785096552530070) (lf 17114587351) (lf 3350935)) (node (lf 1351843) (lf 4161241136) (lf 1941739) (lf 14362001436)) (node (lf 128104447402149) (lf 14832738501) (lf 679987) (lf 136351656640566))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 1794139) (lf 1157564758855909600)) (node (lf 3691175955) (lf 4228341811) (lf 59930162520133) (lf 3211601)) (node (lf 99517413531813) (lf 125907840311429) (lf 139104127590605) (lf 1597603)) (node (lf 368675) (lf 14027448519) (lf 8389615675) (lf 16107880534))) (node (node (lf 92918464454791) (lf 1482805) (lf 68725718491165) (lf 3293461)) (node (lf 180244) (lf 68723570860061) (lf 1062975421309026468) (lf 3309933)) (node (lf 56628540153895) (lf 963883583311200390) (lf 132507191861423) (lf 17046683683)) (node (lf 3288702989) (lf 123709085573265) (lf 68727664771132) (lf 139653278580836)))) (node (node (node (lf 872488965) (lf 3154436111) (lf 14698569875) (lf 69827176546398)) (node (lf 6493974569610265067656) (lf 1499191) (lf 12913288357382577635406) (lf 3162411)) (node (lf 12819030159) (lf 69823216705591) (lf 128108608659625) (lf 126453501706256)) (node (lf 1384489) (lf 1794243) (lf 141303419117745) (lf 15772057652))) (node (node (lf 13221798021) (lf 3288719377) (lf 51682885648406) (lf 141304359002361)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 53332622934096) (lf 3342661)) (node (lf 1351717) (lf 491568) (lf 1941613) (lf 1925148)) (node (lf 101716705222821) (lf 15906480269) (lf 2056371) (lf 15033983072))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 6376087635) (lf 3195139)) (node (lf 5838921751) (lf 12685107379) (lf 59380406698052) (lf 3277139)) (node (lf 125906229469349) (lf 5839118407) (lf 9298240007368015970476) (lf 15033720928)) (node (lf 1433773) (lf 13893165199) (lf 16980599003) (lf 125359358771296))) (node (node (lf 42334217805837) (lf 32988906012708) (lf 139103322218715) (lf 3277079)) (node (lf 1269787) (lf 4094009373) (lf 61029808136231) (lf 3244399)) (node (lf 88858040197222780681601030) (lf 5436383241) (lf 8855513644349823500462) (lf 13087604776)) (node (lf 7315365933) (lf 132505178579089) (lf 139105067180253) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a40bc3630879 0x9a415b481985f6 0x20762e986229037 0xe0a40fc5af0c45) (w 0xd8c221482186c6 0x209623884c09047 0x1572413c5c30a25 0xee414d815f02ae)) (q (w 0x18d2414c5c5084e 0x1cc07d482b8b7a 0x20be2d882a6905b 0xa9a418c5b7087d) (w 0x1774306483384ba 0x20de0648280906b 0x20ee2db883985f6 0x20f6138826f0211))) (q (q (w 0x1e943d3863f1069 0x152c3cd483f8f46 0x1402420c7a10f4a 0x152c41a4843899e) (w 0x1e2c3c8878f0f0a 0x211e38586ca908b 0x1842424c5dd0c21 0x212e32185dd061a)) (q (w 0xaea426c33103dd 0xcbc15b484f865e 0x214e2a584f090a3 0x10f442ac5af0c3d) (w 0x21662ee860e90af 0x55c0af87ef03dd 0xc6c311485b826e 0x217e0c7805e90bb)))) (q (q (q (w 0x7ba430c6431091 0x87c152486382ae 0x974141421f8446 0x21962a586148447) (w 0x1b42334c6690d01 0x7741c786a70dda 0x14e42ba81ee8d03 0x21a60c582b890cf)) (q (w 0x21ae067826d052d 0x215a436c0cf0035 0xada1e7c3cf07a6 0x19b435443d38626) (w 0x16d427146a983ba 0x21be189833c90af 0x1a0a33ec7070cf9 0x1f2400d46838cda))) (q (q (w 0x125426147c98ee2 0x21ce0c6851690e3 0x7ba43ac1850575 0x17142184327864e) (w 0x18fc2e748778536 0x21ee16285ce90f3 0x21f609b813903a1 0x188a43fc53f0c29)) (q (w 0x177c23348818bb2 0x1a9e35381dc9107 0x74a442c48510c1 0xf742c14887831e) (w 0x154c12885aa9113 0x223640f843e9117 0xa02436c0d110d9 0x11d42fb488f84ba))))) (q (q (q (q (w 0x224e11d833e9123 0xcf244ac5d30bed 0xc6c15248978636 0x226e0a3827e9133) (w 0x105c44ec5e70b8d 0x2286183827e913f 0xa92451c5b10bed 0x125421e48a58626)) (q (w 0xe3c42386fc914f 0xe02455c5691153 0x102c45348ad8692 0x22c6181833e915f) (w 0x226442ec5b110b9 0xa9245ac4951167 0x177431a48b784ba 0x1a8c38386609173))) (q (q (w 0x82c2af48bb800e 0x7ba45ec4f109ea 0x182421848bf861a 0x230614c829d0b8a) (w 0x22fa461c1470351 0x231614b88bf8616 0x49a463c35d0701 0x17d2464c2b7107a)) (q (w 0xba42f448cb8a7e 0x233e2df863c919b 0x17d2468c4750989 0x42409348d385fa) (w 0x218e431829891ab 0x22f246bc16f0551 0x97413f48bd86b2 0x236e2d684e091b3)))) (q (q (q (w 0x7ba46ec2690531 0xbb419d48df84d6 0xbb414b433b8c26 0x238e0a384e291c3) (w 0x2fa335c66d0cd5 0x81c0f7466d84da 0x206c14c8297064a 0x9bc2e348e584d2)) (q (w 0x23a62e8862291cf 0xe82475c26f03dd 0x16a42d183d70aaa 0x37c15548ed8686) (w 0x16a410285a091df 0x23ce222863a91e3 0x1e5c47ac2fd0671 0x8bc1578197058a))) (q (q (w 0xddc1ed863b0626 0x4e41a184510b9e 0x23bc3c948f780ba 0xabc0cb82c511ea) (w 0xf6c31d8313045e 0x5bc09c834306ee 0x173c47b843300ba 0x1582477c50b0a1e)) (q (w 0x7ba47bc5a111e2 0xbf419f48f98bca 0x65c160879711f7 0x4e42d4823b0372) (w 0x16a43eb48fd8fae 0xf5c47e822911ff 0x143c02e834306ee 0x1d41c248fd8a16)))))) (q (q (q (q (q (w 0x240e06f84429203 0x240a482c25d0551 0x24263da8907892a 0xf5c2d488b50f69) (w 0x8a4485c34306ee 0x1740b78139032e 0x243e44985a8921b 0x10f420588cd0b8d)) (q (w 0xe6c1ce83db024e 0x17ac1ae834306ee 0xac4156837707be 0xd0c24a890d055e) (w 0x143c47e850d00ba 0x32407e48cd8a16 0xb043a387a7121b 0x4e42d48229032e))) (q (q (w 0xddc1eb8075101e 0x1741a188cd0f22 0x203a466c50b0a1e 0xddc1eb85a91216) (w 0x6340dc83431217 0x1740b788fd119a 0x23bc228850b0a1e 0x23be06a80fa919b)) (q (w 0x233628588cd0b9d 0x19863318661000d 0x16a2331c465017d 0x13740d548fd87ce) (w 0x244e20d889c9223 0x1c1248ac0750705 0x35407b49178d52 0x246e1d685f29233)))) (q (q (q (w 0xcf2470c0c111c1 0x1d4397491d8476 0x64c47582b6923f 0x9a414a49218272) (w 0x9bc17285c69247 0x64c09c81ef1242 0x249e136801a924b 0x772494c18903dd)) (q (w 0xb0446e48bb9176 0x24b61f884c49257 0x24be09f834909e9 0x24c62f282730b8d) (w 0xa92351c6a303b9 0x16b426f49338b6a 0x1b36366838e926b 0xa7414b815d124d))) (q (q (w 0x16fc1718862924f 0xfc439448638a7a 0x24e603a878a926f 0x24ee31f86451019) (w 0x24ec40a864b101d 0x65c2f088e6927b 0x23c411481b903de 0x3f249fc1390b52)) (q (w 0xf414b494180c2 0x251610382969287 0x1c424a3c2c11245 0x206a4a4c07500e6) (w 0x1564279494b8582 0x253e2d88622929b 0x196c00349519132 0x2ec2e3465b8cba))))) (q (q (q (q (w 0x197606f84408177 0x23e24a9c0d50885 0x12c431e48f98a7a 0x3ea4abc5e312ab) (w 0x30407b495981b6 0x18da4aec0d512b7 0xd0c1bb495f8bba 0xf5c1b788fe92c3)) (q (w 0x258e228896091ff 0x142c287805d11fe 0x23fc219890a91ff 0x8bc114819312be) (w 0x143c02e816f0686 0x83c18748ff8a16 0x184430682e11217 0x245a4b2c5c70842))) (q (q (w 0x188c1128569062e 0x7bc0f889178c3e 0x49c4b285d10bc2 0x16a43b6880f092a) (w 0xf0c1ef83d707b6 0x13ec1a18377073a 0xac416084330a1a 0x65c157895f055a)) (q (w 0x173c02e813911fe 0x3f24b3c50f0a16 0x1bc07e49698196 0x25b6064874092d7) (w 0x8044a688c30fe1 0x230e11d82590f42 0x24fc2de8965024d 0xac40b788c312cb)))) (q (q (q (w 0x4e40cb82af055a 0x1e2c457893e9187 0xf5c1ed88c30f22 0xd0c1bb839d07be) (w 0xabc4af843306ba 0x143402e8139032e 0x4e447f81970582 0x143c28585cf00ba)) (q (w 0xf5c1bb48c392ce 0x203a49fc3430b52 0xf6c48188b9092a 0xd741a187b506ee) (w 0x6340dc8433127e 0x173c287805d1186 0x22643ee41b98a16 0x1e5c1ed825d1172))) (q (q (w 0x5bc22889610f56 0x6340dc850f00ba 0x230e28585cf058a 0xf5c1ed89650fad) (w 0x11444b087d507be 0xb0415882af055a 0x23fc0dc88c3032e 0x1434287805d0272)) (q (w 0x1f5a0dcc50b0b9e 0x192c24a82ad88a2 0x9bc45785c69187 0x64c09c81ef0bc2) (w 0x229c2d78916915f 0x1f5c3b688af03e2 0x11441bb839d0786 0x17427d835d0686))))))) (q (q (q (q (q (q (w 0x6e4461864b0a1a 0x1ed445a87d6915f 0x192c0b788af08a2 0x37c15448af8372) (w 0x17ac457893c916b 0x11a426041b98372 0x65c13488c4915f 0xd400d48c38272)) (q (w 0x7542e2826d0862 0x249c0ab82030532 0x106400d48c590da 0x21b414c85c702ba) (w 0xe7424588c511be 0x11441bb83910736 0x624162892710c6 0x174436850d0a16))) (q (q (w 0xaa2462c3430272 0xd7446fc4410b6e 0x37c46f48ff81be 0x25961ac84f4924f) (w 0x79c0ef81b90621 0x233449f880c92cf 0x6e4287850b0b9a 0xfc00d493f80ba)) (q (w 0xa742e2826d0862 0x174436893f052e 0x259c11483430272 0x12ec0dc848b08a2) (w 0x11441bb839b0722 0x3ea49fc05d0686 0x224c2d2496780ea 0x106400d81650ac2)))) (q (q (q (w 0xb7431e85c70caa 0xf5c1ed81ef05c6 0xbb41bb8391073a 0x173c14b820708a2) (w 0x65c16082691256 0xd0c43688c5127e 0x142c02e81390976 0x15860dc850d0a1e)) (q (w 0x231610782e30621 0x6aa49fc32f0c79 0xc4c19c496f828e 0x25ce451828092e3) (w 0xa024bac25b0501 0x228e45180c905fa 0x25e617e897788ea 0x6e43dc897b8e66))) (q (q (w 0x23fc228873692fb 0xbf441b897d02de 0x1f6a47fc97d04ba 0xd7447f8451124e) (w 0x23fe4be81b902de 0x3da4bec35d12a5 0x1254260497f8192 0x260e12d82b69303)) (q (w 0x24324c2c3f10985 0x24343a2498780ea 0x262e3c7898980ea 0x263647f818d0372) (w 0x25824c7c07501f9 0x18a42f4499180ba 0x14f449282b703c6 0x3ea4c9c5bf0b7a))))) (q (q (q (q (w 0x264a48fc0d5123e 0x26441cd891f0b9a 0x23fc0c681b90a1a 0x24fc32a450d88a2) (w 0x24343a3491f8976 0x264e3c8899180ea 0xcfc11d88cb0b49 0x19544c985d305fa)) (q (w 0x143c1eb84bb0372 0x25ba465c98d0a16 0x2244286499380ea 0x232c322891f0ba2) (w 0x23fc1ed81b90a1e 0x1e42286c98d05fa 0x171a448c781092a 0x229a465c41904e2))) (q (q (w 0x11d4398491f881a 0x19143d38981131b 0x14343cb87a50f42 0x14361b785610372) (w 0x7bc4cac3290c79 0x249c3c9499791f2 0x14340c688ff0f2e 0xdbc2b0835d02de)) (q (w 0x5bc49387b88a1b 0xb0c4c548ff8fb6 0x23342e787a511fe 0x142c1ae836f0a1a) (w 0x1744b185610372 0x143618185f88373 0xb9e17482e70b8d 0x1baa174c245067d)))) (q (q (q (w 0x127e24f838f108e 0xc422b0c5e51329 0x249c3e74847840e 0x5bc1ae84530f5a) (w 0xdda466c4510372 0xabc479863b07b6 0x143c02e8343119a 0x1faa1bbc50b0b9e)) (q (w 0x6e41bb88cd88a6 0x23ce16085ce86ef 0x1d1a47fc0750359 0x6e446649638192) (w 0x191c32287e4919b 0xdde0dc8377119a 0x1382323c0c90e71 0x168a466c2830b6a))) (q (q (w 0x14024c5c5a9076a 0x2924cac4410b66 0x134428a4999811a 0x15ec0f7499b8a3a) (w 0x9a44a18946933b 0x267e07587c89287 0x18e24d0c4170211 0x133c28149a38956)) (q (w 0x16c02e82b8934b 0x26a61ee8580934f 0x26ae2b285670d01 0x21b24d6c5b30a09) (w 0x1344289486d8686 0x26c62e9861e935f 0xae24d9c35d0a31 0x26de0b789b581aa)))))) (q (q (q (q (q (w 0xa6414b82dd108d 0x26e60468238908f 0x11024ddc1930569 0xd7428249bd935a) (w 0x27062428610937f 0x138a4e1c4850c29 0x152c30749c58692 0x27261b187d6938f)) (q (w 0x18da4e5c0530a29 0x170c14a49cd8b76 0x27462e18298939f 0x1a4e9c3bf010d) (w 0x174c2f9466b8cd6 0x134428d851493ab 0x27660ca82b893af 0xc42193c32d064d))) (q (q (w 0x59414c49db83ce 0x277e11982b493bb 0x27862ee832d0c6e 0x9a440d822f0571) (w 0x27962f081ef13c7 0x206a4a2c9450531 0x133c28249e7864e 0x9624f5c36313d3)) (q (w 0x278c47249ed8402 0x9a44f088be91cb 0x27c605c85c693df 0x14424f9c0590569) (w 0x174c31049f589a2 0x1ee4181873293ef 0x18e42ba88f893f3 0xc0c39e49fb8c76)))) (q (q (q (w 0x21344fd49fd8ffe 0x13da426c56d0ac2 0x18e24ffc60d0b76 0x280647c81ef0652) (w 0x4dc01c820902d1 0x66609c81989407 0x17a213ac13b04e9 0x14e42c145e98a7a)) (q (w 0x15fe29c857e8b07 0x134a1bcc34306f1 0xd041ad44d3868e 0x65e09c819686b7) (w 0x66a0cec1390339 0x14e42c0419b8272 0x157629b855c8b03 0x5a22afc5370abd))) (q (q (w 0x4dc0b34169826e 0x5ae09b816a82cf 0x22220b6c13702d9 0x180446248898a72) (w 0x26a629c89a8918b 0x60a0bfc13102fd 0x4c40c041838262 0x99e09982668303)) (q (w 0x54a0a8c12f02a1 0x4bc0aa4153825e 0x250e160894282ab 0x20a2476c1e511d9) (w 0x126c1e748298a6e 0x199e3338006879f 0x1a32fc65f000d 0x1a7c0ee40078cca))))) (q (q (q (q (w 0x1a7e35081dc8ccb 0x99a0eec6a503b9 0x1ac413346a18d5e 0x1a96364838e84cf) (w 0xe3a357c6cb071d 0x1b441c746b18d9e 0xe3e369838e8d93 0x104a365c6dd0825)) (q (w 0x1b8420946cf8dbe 0x104e36d84128da3 0x1a5233dc7090cf5 0x1c2436046958e12) (w 0x1b4e38486fa8d83 0x1a92332c7090cc9 0x1c2420946a58e12 0x1a36385868c8827))) (q (q (w 0x197a36dc70b0de5 0x1c2c34f465f8e16 0x1abe38586ae8d3f 0x1a3a339c7070ce5) (w 0x1c1c34c468f8e0e 0x1aee38386ba8d33 0x1a82361c7070d85 0x1c1c36546a18e0e)) (q (w 0x1e38080068d97 0x1ac20eec70103b9 0x1bb433b46b18e02 0x1af637686bc8cef) (w 0x1b62362c6ed0d89 0x1bb437346d98dda 0x199e37686668dbb 0x19c2364c6ed0d91)))) (q (q (q (w 0x1adc34946718d6e 0x1a2635b86888d27 0x19e234ec6b70d39 0x1f1400d46798d6e) (w 0xe661cc801a8d6f 0x6a1a2c3450035 0x1d5400d43418682 0xd0e1a1801a8dbf)) (q (w 0x6a1a3c3470035 0xe7c00d43938726 0x1b863bf801a873f 0x6a373c7c10035) (w 0x1f3400d46ed8f96 0x1bee3e3801a8de7 0x6a380c7bd0035 0x1f0c00d47078f52))) (q (q (w 0x1c2e3df801a8e13 0x6a3aac7950035 0x1cd400d47178e2e 0x6600c83a08037) (w 0xe8239ac7570741 0x541d0400f801e 0xe863b58734802b 0x134a35bc76b0d6d)) (q (w 0x4b436f44d3827a 0xd1e09e83468dbf 0x1b9a370c74b0dc1 0x1dd437646e78ec6) (w 0x1bce3bc86f28ddb 0x1c0237dc76f0df5 0x1d4c38347018eb6 0x1c263b387088e0f)))))))) (q (q (q (q (q (q (q (w 0x1d52385c75f0e15 0x1c3c38b47358e9e 0x6e396801a8e2f 0x23323aac9210575) (w 0x51c2734757828e 0x51c42b827e8ed7 0xbec17e87448eff 0x98412f88ba8f2b)) (q (w 0x5400c87c88f53 0x14523dec805001e 0x94418747bf831a 0x185430685ab0bc2) (w 0x16823e0c5290a96 0x18423e1c54d07f6 0x1f1e2ae87c5841e 0x17944a28311052d))) (q (q (w 0xc9c15b47cb8b7e 0x7e41d686808f9b 0x1e72466c4e109c6 0xd94330492186c6) (w 0x281621f8443081e 0x1cc2503c15d0531 0x1832504c2fd0606 0x63428947c78f8e)) (q (w 0x10c2506c56d1417 0xbb419f4a0f8692 0x284e01e82949423 0x285627085ad0be5) (w 0x22ea50bc20b0ab9 0x18e250cc17302f2 0x82c0b44a1b8bba 0x16fc14a8297007a)))) (q (q (q (w 0x198250ec6150c22 0x12444404a1f81ae 0x288630c85b89103 0x3f2511c5bf0c25) (w 0x5dc4d24a25818e 0x158c2468634944f 0x52413188ba9453 0x130a515c1ab054a)) (q (w 0x3a405f4a2d8c3a 0x1c33f441d883a 0x19aa517c0e50cff 0xa9a518c06d00ca) (w 0x1aa4335826301ae 0x5240a1817502e2 0xa9a519c1af035a 0x28de06b8a3584ca))) (q (q (w 0x28c651b8a311465 0x1302519c4d70b71 0x12dc50d4a398922 0x136e26d85b89477) (w 0xa9a51ec4ad0f79 0x17843084a3f8b6e 0xc240ee86b29483 0x1ace00386748613)) (q (w 0x21a51cc46d1471 0x5dc2824a438776 0x291e1de8610948b 0x292625a84af0f79) (w 0xa92525c0c30ccd 0x5d41544a4d8b62 0x3c00a86f2949f 0x13843fb4a519012))))) (q (q (q (q (w 0x4d4270876094a7 0x36c50f4a55825e 0x295e07986f2943f 0x22542fb85d5093d) (w 0x296e13185b894b3 0xbdc52ec5d70bed 0x297e18185f685ef 0x1f22530c4750e6d)) (q (w 0x267a531c0e901de 0x86c310499f81e6 0x86c3124a658432 0x30407e4a678432) (w 0xa6c13482ca94d3 0x1240d54a6b853a 0x1522536c06501f6 0xea4537c6a50de2))) (q (q (w 0xd741c24a7183f2 0x29d60fc8a6e94e7 0x86410b8a4d14c9 0x29de01584e6949b) (w 0xa9236ac6a50da9 0x137c27385b50342 0x29ee0fc854894f3 0x22e24dcc32b1371)) (q (w 0xcbc50d4a7d8c82 0x2a0601580fc94ff 0x29b40728683071d 0xe3c18b86a88d07) (w 0x29ac176823d0672 0x2954341813f03e6 0x3ec53880c10156 0x67c03a83ed01fa)))) (q (q (q (w 0xe3a341c491078e 0xc6c53c834f0cd6 0x29c405580db14aa 0x1d41f680fd01f6) (w 0x1a0e24883c70d06 0x29b402584dd1229 0x1524378867b01ca 0x3ec07e80ab03f2)) (q (w 0x190450d467b80ea 0x3941a7867e94f3 0x3f40558a6d09ce 0x1a8a33fc07501f6) (w 0x2452541c2d70d42 0x2a0c517804b09b6 0x52453582ed0672 0x117c230867f027e))) (q (q (w 0x295411e8241093e 0x3ec06080ab0cf6 0x9dc03a83ed01fa 0x136e34183c7033e) (w 0x135c32d81330b71 0x289c1b68915069e 0x1b04369823d0ad6 0x29bc378845f08c2)) (q (w 0x2ac1e381f90a92 0x1d407d80db01fa 0x1a9c17880cc89af 0xce400386670cea) (w 0x6ac27382a3069e 0xc5435340078156 0x52451586670cf7 0x8f412080070342)))))) (q (q (q (q (q (w 0x2ac06d84d714aa 0x1d41f680fd01f6 0x130413b868309b6 0x15a43104007898a) (w 0x3cc07586ec89af 0x86410b82aa89b7 0x1a0e0a481aa8cff 0x158c2d3876d0d01)) (q (w 0xccc17986530c42 0x299430b85eb0476 0x6aa369c1f50ba6 0x1b4a515c131025e) (w 0x12442f9853f0a82 0xf9c25d85d3112a 0x17e2369c4c5078e 0x2a1e2a18a8583ea))) (q (q (w 0xdb2544c2f314b9 0xd3c0728915144e 0x2452513c0cd0002 0x24d42f94a8b86da) (w 0x289a546c541074a 0x2ac2ea85f70606 0x1d407e80fb0d02 0x19a436287050ad6)) (q (w 0xf1c35386a90cee 0x289e54484c5151a 0x289c515c0751455 0x289e5438277047a) (w 0x332547c4d90b71 0x1b4c51346b38d66 0x4fc5354007800e 0x1e00384c08da7)))) (q (q (q (w 0x2692513c04b0a09 0x1382548c21b042e 0xf442804a93899e 0x1acc4c74a958796) (w 0x2a060368a80952f 0x3f407d80ab0cd5 0x289a54cc1a70292 0x15b42d44a278092)) (q (w 0x2a7626784de9537 0x29da54fc0750355 0xfa43664a778292 0xeac1d784e69543) (w 0x1b94061847a9547 0x2a9636686b10cc2 0x1842553c0f10579 0x29d2554c29b0b7e))) (q (q (w 0x19d40664a75875e 0xc5c34081dd08e6 0x2ac53582ed0672 0x52407d80fd0182) (w 0x67c13b813f034e 0x125c22c8241047a 0xc5c37e84d69557 0x2a4c2d686810d5e)) (q (w 0x29545558aa309c2 0x1c22c849714ea 0x1be226bc241047a 0x332555ca7b0d52) (w 0xfa43404aad88da 0xc5c0ee8675155a 0x2ac53582ed0672 0x52407d80fd0182))))) (q (q (q (q (w 0x9dc09f812f034e 0xe9c120823d033e 0xc5c44046758986 0x245a53acaab14ea) (w 0x29d42708a930b5a 0x16b455584e094eb 0xf24312861f062e 0x19d451583a714ea)) (q (w 0x8f400384d70986 0x176c31144d78482 0xebc26f4675862e 0x2ab62678a2694eb) (w 0x10c2557c4b70c79 0x2ace1a48ab1882a 0x28bc55ac04b122a 0x52405580c108d2))) (q (q (w 0x1c0d380fb01fa 0x29ec5498182956f 0x19ac32f86f90d2e 0x2ae60d580fd0156) (w 0xc4c55dc2ed0671 0x29b403a8ab8957b 0x2ae611e89671546 0x133c37886950305)) (q (w 0x6ac27384e314f6 0x2a8c55c806d1502 0x8f40038ab714da 0xce418a86a28d2b) (w 0x304330829d05da 0x3ec07e80d701b6 0x8f409f81a70292 0xbc454b4ab78482)))) (q (q (q (w 0x199c35383150672 0x2a2a55cc241047a 0x1b0436e847b071a 0x31c53d86f10dee) (w 0x6ac07e84e702ee 0x35c55c806d1502 0x2adc5368aa312ce 0x9dc34a829f0596)) (q (w 0x183234ac007033e 0x295432085dd0a7e 0x1a543b987770eda 0x135e003846909ae) (w 0x1a6c34ac66901c9 0x1b0627184cf0306 0x125c26183c90c3d 0x150c0fa85f49547))) (q (q (w 0x2ae618b8338956f 0x17d22f6c5ed151d 0xfa41c24935926a 0x2ac55a86b2951f) (w 0x52407d80fd0182 0x11d43958277034e 0x2ac3594ab588d2 0x2b0601f8340957f)) (q (w 0x1b454086c10355 0x2afc4c746c18006 0x11d439582770d82 0x2a5a360c96714da) (w 0x17c419c4a9781ae 0x2a040d584e70546 0x1b044b38a9700da 0x1cac13b823d14da))))))) (q (q (q (q (q (q (w 0x1c26b8ab508ea 0x135e1f88386800f 0x1b062a188db156d 0x28ba46dc0cf0dcd) (w 0x1d407e80ab018e 0xfa43524a978ec2 0x29b40aa83850d16 0x2a5c00080650096)) (q (w 0x1cec236847312ce 0xce254bc2770482 0x31c08686670cf6 0x36c39d807501fa) (w 0x8f4120896701ae 0x256233dca970ec2 0x1c33d4a9780ca 0xe0c54083508cf7))) (q (q (w 0x11341ae807507da 0x3544b34ab5882a 0x554536866a9587 0x3ec07e8a810156) (w 0x1afc03a83830d26 0x2b0c2268ab506ba 0x29b620a876104ee 0x5dc540c0290355)) (q (w 0x12341208a6c956b 0x1b9a536c4c1098a 0x2b160078019002a 0x1e003867b14d9) (w 0x2a1233dc5470be5 0x15b432c4a6d83f2 0x6ba542c6390c7a 0x1bb2563c14900da)))) (q (q (q (w 0x3045594ac981a2 0x2b360ca82bc9597 0x3f40d780c10da5 0x2b461898622959f) (w 0x2b3a560c1371581 0x150c3544acf833e 0x1bfc2b44ad3871e 0x2b5e24b862295ab)) (q (w 0x22e256cc5db0c41 0x154c42c4adb8ae6 0xdbc1f24add861a 0x12d404783f90ade) (w 0x2126320884895bf 0xcfc1768075159d 0x1bdc2a34007800e 0x1c142b44acf8d92))) (q (q (w 0x2b8e1d4868095c3 0x1c572c4bb08a9 0x2b9e1798ab8800f 0x2ba611e82410d4d) (w 0x144a575c31d0679 0x2b72576c5710326 0x543804aef8c82 0x2bc63ea8019001e)) (q (w 0xc8a579c0ab0199 0x406643238d6a 0x1d41c346b581ca 0x2bde18c833c95eb) (w 0x2be617983150671 0x18e257dc5bb0c79 0x17743208add064e 0x2bfe20a844c95fb))))) (q (q (q (q (w 0x1a02580c2f10671 0x21741534b038cea 0x2c161a7838290bb 0x1ef2583c4cf09c5) (w 0x5dc0d54b098912 0x2c361d485f29617 0x122a587c5630c3d 0x17843074b118736)) (q (w 0x2c561e384c09627 0x286c45c82351401 0x11440034add95ba 0x2c6618d881c962f) (w 0xb04491894302d1 0x22fc2a9860e9637 0xd241c14b1d83de 0x2c8600a8ac0963f))) (q (q (w 0x1ccc591c4750981 0x2c9e007835a964b 0x15b431a85bb0a25 0x1442594c5210c8a) (w 0x6e4595c6350b76 0x19142908b290ada 0x18d42b189a49653 0x2cbe19889fa965b)) (q (w 0x113252fc47514bd 0x124436449bf937e 0x2a640d54b31892e 0x2bda518ca31152e) (w 0x12443664a99847a 0x22043664af7892e 0x2cce57b84c307d2 0xaac1a7834b143e)))) (q (q (q (w 0xfb41c34b358636 0xe3a59acb35166f 0x125c2488b351462 0x254618d89510636) (w 0x130a518ca1f01f5 0x28c45994b3587d2 0x28c618d834f0696 0x125c57b86c31515)) (q (w 0x5d45188177166e 0x158c3124a3192a2 0x2a2e19e823b0b52 0x2946404801914a1) (w 0x2142599c5d314bd 0x18fc42c4b3781e2 0x2cee1ee863c9673 0x131259ec3d70805))) (q (q (w 0x4dc14a4b3f87de 0xd742264b418276 0x1d025a2c0d51687 0x34400d4b4788ea) (w 0x1bea5a5c0ef1693 0x2d364018019002a 0x17ca5a7c3030671 0xc0419f4b518baa)) (q (w 0x2d260678b4896a7 0x65a42ec31b10b9 0x2d5628a85110466 0xa5a269c53b09a5) (w 0x291c59c4a139426 0x2d6623185e896af 0x18da5adc0ef0de5 0x93447c81ef0652)))))) (q (q (q (q (q (w 0x261438c4b5d84a6 0x12c4578898b16ba 0x2ca42b6848d0972 0x2d76322875b0faa) (w 0x13141f483ed093d 0x11d42fb85d50982 0x185c3ed87370606 0x17745964b5f962e)) (q (w 0x15442448834965b 0x12e42588af116c3 0x1f4c0bb8b5f165a 0x191447987ab16ba) (w 0x1f5c58b80070fa2 0x19143eb4b2d962e 0x15d4198863696bb 0xb044f78b1a96c7))) (q (q (w 0x2ce42c286369637 0x2d8c58e88bf0652 0x1d6c3ea8b5f0bba 0x1c58b8b2d16ba) (w 0x26ea596cb170fae 0x23bc47249bb8656 0x2cce599873696bb 0x2d7e58b8b2d0fba)) (q (w 0x28c426183e71515 0xc6c3e880750eb2 0x1f6c32588f30f56 0x2cb43ee800716be) (w 0xb045ae4a31962e 0x3b44f188be9517 0x3442158701143a 0x1f6c3258a8b019e)))) (q (q (q (w 0x67c3d582c116be 0x1d43ad87d5000e 0x5dc4a84a8b962e 0x28c429087d31516) (w 0x1f4403a8759000e 0x1f5c58b8b2d0fba 0x82c4a34007962e 0x17744f78b1b0c1e)) (q (w 0x1cba4a8c2c10c7e 0x135a518c475057e 0xf2c26144d780e6 0x28c43994a8b8702) (w 0xafc3d74a3188ea 0xc0c52c4b178f0a 0xfa41f6872f0982 0x2c6e00382bf098a))) (q (q (w 0xe3c1a7869302a1 0x16b42ea81fb09be 0x2cb62f98a150bf2 0xfb426089f914b1) (w 0x28c458d84c507d2 0xfa45454a31800e 0xce410c82469517 0x2c6e2a185f1067e)) (q (w 0x3ea5aec4750e5d 0xd3c1bf80fd15e6 0x2d7e03380fa95e7 0x2d4a5b2c3c7093d) (w 0x27f452c4a87950e 0x130426283c716cf 0x3bc04588d496d3 0x18a45a480cf0e1a))))) (q (q (q (q (w 0x96c2e3829b0bca 0x29642dc82ed0606 0x127c22b85d508be 0x13141e384150c2e) (w 0x133c46ac4c1091a 0xfc42628a8d16d2 0xdf407d4b6b898a 0x12ec5b5865296db)) (q (w 0x2a4419e4b6b89a6 0x137a5b8c31916df 0x2dd61a58b738a82 0x542569cad31659) (w 0x2daa5bbc0290d1e 0x12ec32c85230386 0x70e518829f0596 0x92c390870f132d))) (q (q (w 0x1c3e2d2825104aa 0x1234387856d16d1 0x265e26283e70982 0x16e428082a116d9) (w 0x158c4cb89a5099e 0x14fc2ea845f0e1e 0x1c13b8b2d093e 0x123454683e70c2e)) (q (w 0x13141f884c1078e 0xb2c25d86530cb2 0x70e0e18a31053e 0x17542fb83030e75) (w 0x13041f683e9093e 0x194c30b81c3098a 0x2bcc26f41c38976 0x1b3435686731636)))) (q (q (q (w 0x11ac23884750d5e 0x148c39e42a187e2 0xc040378150932f 0xd7449a84e70706) (w 0x1a3c2888b1b15e6 0x1b3426686ad0ce6 0x11c423a82a10d5e 0x2c6e2b683f108d6)) (q (w 0x1cf25b4c3b906b5 0x11d413b89971636 0x265c26782a0932f 0x127c261499784ee) (w 0x11c430b8007132e 0x63c0e7499788d6 0x148c55882911692 0x167c2cc870e96d7))) (q (q (w 0x167e291856d16d6 0x2dae39e84cf1529 0xe1403080730b3e 0x130c1a4848d0796) (w 0x11d44cb83e91516 0xd841c0459f88d2 0x194c2cf8658932f 0x28c414f82cb0976)) (q (w 0x2a54261459f8386 0x11d42cf873a9463 0x1af437b41c38386 0x1fb45468b668b3f) (w 0x2c5658a84c496cf 0xa925b6c061039d 0xaa25bcc31902f6 0x1a8c3338a1f02fa))))))))) (q (q (q (q (q (q (q (q (w 0xf142804b7b8d4e 0x28c65188b7d8792 0x17542a083e915a5 0x17dc2fc84c50432) (w 0xc0c458833905ee 0x15045b24ad388ea 0x17dc2fc84c50baa 0x1cbc18184750982)) (q (w 0x194c30b80070f0a 0x14fc5964b658976 0x2a341f383f10e1e 0x1c3e24685230ada) (w 0x15aa596c56b1349 0x148c58d4b7f8dfa 0x29401780a29637 0x148c2b685a49703))) (q (q (w 0x90e121833e9707 0x206a5c2c1850569 0x2e1e31487cb12ba 0x2e1c5c4c4150b8d) (w 0x13041e3870f09a6 0x2e1e134800704ee 0x2e1c3a88ad30e65 0x2b4e262800704ee)) (q (w 0x4fc33b8af309c5 0xfc439588d50d4e 0x133c5b88a590606 0x1c3c54684d316ce) (w 0xf1c0038277150e 0x2b4c54484c50982 0x8642ea8ae28cef 0x17dc2fc84c514da)))) (q (q (q (w 0x2c5419f83391512 0x19dc3b0873b0606 0x2c6c267873c8cef 0xa8623a83e90542) (w 0x2d24226837516d5 0xd2421880cf1696 0x130c246849f1516 0x11ac39d84150542)) (q (w 0x19dc234847508e2 0x2d9430b800704ee 0x12ec32c86530386 0xa860fe81508387) (w 0x140a33bc5231419 0x16bc2fb470f8ac6 0xdde1bb851291ab 0x2582506c6170a22))) (q (q (w 0x112e02d83db0896 0x18a631482e50bd1 0x21a52cc4ef0861 0xbe05180a5005e) (w 0x1832052c0d50575 0x123421e4a878c9e 0x2b8e2a5860c95a7 0x66a4e5c0511395)) (q (w 0x2bce02e82330a1e 0x2c6e01f84ed02d1 0x2d2e14c894502d1 0x5bc4d6c9ad102d) (w 0x208c18980d50576 0x153c0b184f296cb 0x2dae29085ce96cf 0x6e628881b90a25))))) (q (q (q (q (w 0x173a5b8c4d109e5 0x2e2e3228b878a4e 0x2e3628e84d109e1 0x1b824efc23513bd) (w 0x1b825c7c0e701da 0x266a5c8c0d1019e 0x27cc4a54b93832a 0x192c5c349f384d2)) (q (w 0x18fc4f78610970f 0x1640cd4b958bba 0x147426881b8972f 0x36406e866a9733) (w 0x2e6e366838f140a 0xae21e7c3cf07a9 0x123c26043d581da 0xcfa5cfc46b173b))) (q (q (w 0xa92536c30114da 0x171a5d0c1310266 0x15d431d4ba389a2 0x2e9e20084ca974b) (w 0x15b431a4ba98c9e 0x296e16a8a5a9757 0x15cc5d6c4a70c75 0x2ec61818894975f)) (q (w 0x10c25d9c20b02cd 0x12ac31d4bb586b2 0x15cc25c863a976f 0x20de12e88369773) (w 0xce241cc25d1071 0x17745b14bbb85f6 0x2efe31f8a1a977b 0xcf25e0c2fd04fd)))) (q (q (q (w 0x158c2804bc3848a 0x2f1e1dc855c978b 0x2f260308255039d 0x13ca5e5c0ef0899) (w 0x156c0b34bcd8a96 0x2f4614684f2979f 0x3ea5e9c0df054d 0x125458c4bd581be)) (q (w 0x2f661b8844c97af 0x169a589c54b1625 0x134427a4bdb8456 0x2f7e18d833697bb) (w 0x2f8625085e308cd 0x9745f1c31b054d 0x157a5f3c0df17cb 0x19045de4be9841e))) (q (q (w 0x2b763208adc977b 0x14ca5f5c5770b45 0x15cc2d44bed833e 0x13d45d984f097df) (w 0x21be437863c97e3 0xcda5f9c32f0579 0x193c4324bf58626 0x2fe612d82bc97ef)) (q (w 0x17742a586410c19 0x2ff6110856a97f7 0x1dfa5ffc64b0b9d 0x190c41a4c0185fa) (w 0x63415c4c03890a 0x25d64ba82b6980b 0x18d2603c52117fd 0x129c56d4c09894a)))))) (q (q (q (q (q (w 0x302e34c818295b7 0x1a6a104c20902cd 0xafc14b4c0d8db2 0xafc0af88dc981f) (w 0x304e21684f49823 0x5bc2b188cf17e5 0xaa2467c5050a02 0x22c42f4c159062)) (q (w 0x92c0e9485f86ea 0x11641c74c178312 0x15b428b4c19875e 0x307601f81669837) (w 0x13cc60fc4f1040e 0x152c432860d0b76 0x8840bf4c218c96 0x1efa611c5010a0a))) (q (q (w 0x33c3364c2589a2 0x190c4d14c278832 0xc9c4af4c298b7a 0x37c41882a69857) (w 0x83c16e81ee985b 0x1e82617c6110c1a 0x200c3b788bf12da 0x200c0078b4c9863)) (q (w 0x1ea63d48280969b 0x73a619c3050bed 0x30d603c8159049e 0x309261bc55b09ed) (w 0x7f42fc4c258a3e 0x8dc1f1857e9873 0xc1461c827e87c7 0x30ee1b185049873)))) (q (q (q (w 0x1d2261ec52d0ed9 0x4bc0988c3d153e 0x1dcc591872a987b 0x2ffc3b64c3f892a) (w 0x1c61f82c1187a 0x30fe07686de987b 0x1b7c26982e513e1 0x55c0c5818d03de)) (q (w 0x27c61348769025a 0x31060b1832503dd 0xad2621ca2b0e91 0xbb4160826912e2) (w 0x218c26980ba988b 0x1640c2818d0dbe 0x1d24608815d188a 0x24ac14b812d1456))) (q (q (w 0x2ee13482c112ba 0x257605d8abd1295 0x27c255ec1b71885 0x4b462049f182be) (w 0x9a44ae82950ed2 0x2ec4a582c113c6 0x1d7461e87769883 0x31043b686510c8a)) (q (w 0x27c43a48abd0b9e 0xa5c4a182950572 0xb044f1826912ba 0x30ea05dc0bb1296) (w 0x1db24aec1350262 0x27c651587490a52 0xa5a503c0d1140d 0x3ac06789e310c6))))) (q (q (q (q (w 0x21a2431c2bf04d2 0x218c36f886981e6 0x25743ac85c7140e 0xafc291876509a6) (w 0x28ac20587490eda 0x4cc2e989f10b72 0x218e1348135025a 0x3ac067894513cd)) (q (w 0x1da409688690dbe 0xad24f3c2bf04d2 0xa644a281b7064e 0xafc1348769025a) (w 0x1b7c0c583d4836f 0x9a415f81b7019e 0xf5662188630eee 0xf5406881b71885))) (q (q (w 0x1dda0dbc8630eee 0x279c537872b1472 0xeb43ac8361140e 0x2954271895d0a0a) (w 0x14a429187610eca 0x75c09a812f0262 0x6de15f81b704d2 0x3da0ebc0f10571)) (q (w 0x6dc3b643d5936a 0x113c3ac41b79886 0x1d843b289eb10c7 0x1d7409885290a46) (w 0x238419c41b7836e 0xad406a831301ee 0x9a4297818d0572 0x1d244f881b7057e)))) (q (q (q (w 0x1b7a05dc0bb1456 0x62c06781b7940e 0x1b7e15f82690572 0xc60ae803103a1) (w 0xafc05d82b3187e 0x1640db40bb816e 0x1b7c05b80bb056a 0xaea05dc2bf04d2)) (q (w 0x1d260c286df8656 0x102c470c9c50861 0x174c44a85b908d2 0x4b409988bf0ee6) (w 0xbb409a812f0ed2 0xaec0738c3e8ed3 0x5743b481850656 0xafc13482970532))) (q (q (w 0x2ee05d8c110ec2 0x214407380ed036d 0xafc13480bb0eee 0xafc1348a068177) (w 0x1d860c989ae836f 0x10fa3b4c53f09c1 0x2ec621485590aa 0x1c603880fc8177)) (q (w 0x257609881331131 0x22d609981311169 0x2e8405d831b0ea1 0x28ea4d7c0bb0ea2) (w 0x257a4dacba10626 0x26d43ac49c58ada 0x2264154877701be 0x2ec3a881330262))))))) (q (q (q (q (q (q (w 0x217e03b885e936b 0x26d64da86410ed9 0x26be4da89af0eed 0x1b3a4dac3ad0701) (w 0x19142e749e78d62 0x174c24a861e93e3 0x114445a87589457 0x1d4251dc0bb0ea2)) (q (w 0x218c45ac0bb116a 0x13cc2a788f890c7 0x146c2dd815f0312 0x70c28d85131886) (w 0x15b431e863b0b76 0x12dc4d78773025a 0x218c3ae88b50eb2 0x25743bb8ba10626))) (q (q (w 0x1db405d87511476 0x4d4098870e825b 0x18f42de89be8e1f 0x1d6425b81350e1e) (w 0x3545d08313116a 0x1ddc09981310552 0x2ee05d875112ba 0x2ee05d812d0ec9)) (q (w 0x4b628983dd12c1 0x37c60a41318f7e 0x1c3e2b68a0c826b 0x240a3a8c2ed10fd) (w 0xbec395475986c6 0x1d762148b8c8e57 0x9fa3b2c5bd0861 0x2ec3a6812f0e56)))) (q (q (q (w 0x9244cc40bb8266 0x4ce1d3847a825f 0x2a8c1e285af114d 0x1d361f384c28e57) (w 0x1c3a3b6c64516d5 0xfec2d5470f8a42 0xb044f947738aa2 0x218e32089c48eef)) (q (w 0x305a42fc0ef10bd 0x17743e5487f8a46 0x22d62ee8b568f97 0x1b02481c2c11729) (w 0xe4458846c183e6 0x10241c8840692bb 0x102631f88b4880f 0x2a3245ac5271841))) (q (q (w 0x133c47149af874e 0x2ec0638a4a91c7 0x271600c8b20937f 0xb440558a271175) (w 0x6a4141827f0432 0x5dc12e88b70552 0x7d413f48bb8176 0x5dc12e88bb0352)) (q (w 0x22ec01082829177 0x133c0bb81ab04ba 0x53c14148bb828e 0x5e403281aa93e7) (w 0x292e32188b89477 0x173a52ac649174d 0x14b45ff4a8d8586 0x2c460bb89ea957b))))) (q (q (q (q (w 0x2c8650e842b052d 0x110247ec56311f9 0xd8c5abc40f01b2 0x2e562968a8c96d7) (w 0xa925d0c52b0399 0x140a169c2d105a6 0x24ce10d82191266 0x133c5d3c3630a01)) (q (w 0x30862058a0e982f 0x2b1261dc0df01f1 0x17742e34ac58fde 0x154c1868614987b) (w 0x11fc2438ac4987f 0x83c61789fa88ff 0x2b1425088b90aea 0x11fc430860d0aa2))) (q (q (w 0x17743b187ef15b6 0x121e06c843e88ff 0x310635786eb0939 0xaa2621c3630881) (w 0x552622c0e104ca 0x12544114c4783e6 0x312e23a892c9893 0x18f2313c6270b8d)) (q (w 0x14e44ce4c4d8af6 0x18fc45c499d8a32 0x3146252844c989f 0x303a367c45f0d9d) (w 0x126430f4c0f84d2 0x20bc3104c538bb2 0x126424d868098ab 0x190c53f4c578176)))) (q (q (q (w 0x17062e0843098b3 0x316e26183a70981 0x26aa48bc0bb122d 0x2ec50c49ab8176) (w 0x233605d88cc9433 0x197a32dc0bb0cb5 0x2ec335465f8176 0x198605d86608cd7)) (q (w 0x1a9a333c0bb0ccd 0x2ec35446a78176 0x1a8e05d86a28d53 0x1a7a332c0bb0cc9) (w 0x2ec0ee469f8176 0x281605d8a0483bb 0x2c0a517c0bb145d 0x2ec3404b038176))) (q (q (w 0x2a0e05d8a828d03 0xc22574c0bb15d1 0x2ec55243098176 0x1ace05d86b2954b) (w 0x2aaa55fc0bb157d 0x2ec50f4aab8176 0x2dee05d8b7a943f 0x1ea25cdc0bb1735)) (q (w 0xfa434040bb8176 0x31763258b948f53 0x317e333869b0301 0x4cc372c6b10dc9) (w 0x318633386a68267 0x289c333869b02fd 0x198437f4c638156 0x229c1e683650ad2)))))) (q (q (q (q (q (w 0x209c15c4c65902e 0x63428f851298cf 0x51c3c04c6989a2 0xfc43934c6b8fa2) (w 0x31be2c185a498db 0x5fa638c6670d21 0x1ee2639c6a30d32 0x1c2a63ac7bb189e)) (q (w 0x1f8c00c800f002a 0x31e6335838e98ef 0xce419f831515d1 0xaa42da850298f7) (w 0x31fe0a3828298fb 0x175c2ea85410d01 0x732640c5f70bf2 0x1832641c1d30066))) (q (q (w 0x4e44944c858b7e 0x2682643c5171253 0x1b8c23c40bd817a 0x79c18746e38d4a) (w 0x77419149a183be 0xc8e0a6827e83bb 0x1452644c2bf1245 0x1b32645c18f06ea)) (q (w 0x15a2646c493091e 0x6144754c8f8436 0x23ae16182bb056e 0x10c2648c3270c79) (w 0x9745e94c9381a2 0x325e0a381ae992b 0x326629b853d0c1d 0x1cfa64dc16f0a31)))) (q (q (q (w 0x14c4b04c9d88ea 0x328628d8512993f 0x1442651c4250b8d 0x14e4652c51300ba) (w 0x1d461d4ca78a76 0x2f2e1ba8bca9953 0x6b2655cc99100d 0x121441a4cad82ee)) (q (w 0x32c60bb8904995f 0x2e5c15b4cb381be 0x114c3f14b97856a 0x14e429e8aae996b) (w 0x14ec29e8b88996f 0x1e7a65cc2691713 0xd7428b4cbb992e 0x14ec29c8510997b))) (q (q (w 0x330647f8788997f 0x14e4289816f031a 0x25f415e4cc38a76 0x1e7a662c51912fb) (w 0x14f43064cc79246 0x30742784cc98a6e 0x6c42794c1d89e6 0x33361ac84f69997)) (q (w 0x14ec29e840b0b8d 0x3346181873e999f 0x65a669c8970f65 0x14e42898ca71986) (w 0x330e0f4823b0a76 0x24fa66ac23b11fd 0x335e29c853d091a 0x336624a80df10b9))))) (q (q (q (q (w 0xcfc17683031955 0x1c65d4cdb8476 0x1f8c03a87ef0476 0x330c28d8789089e) (w 0x10cc0f481e504b2 0x126406c8c789977 0x11041e3834b1012 0x10402d8bf3087a)) (q (w 0x9a46678901122a 0x14643cf835d12c2 0x6b40d7816f028e 0xe7429c8075158e) (w 0x1f543c4823b0a76 0x330c28d87ef1976 0x32ee0f481e504b2 0x32ae17682fd1955))) (q (q (w 0x2f7c4048bf50c6d 0x167411d85390a7a 0x9646618cbb0f66 0x201a5efc1e903ca) (w 0xbb464c8bf599a2 0x964661859d17be 0x247212cc1e903ca 0x148c4014bdf8626)) (q (w 0x216c2794c9984b2 0x14dc0f681e90fde 0x14e4505485b8a76 0x20246698a0b8a76) (w 0x21bc12c823b1932 0x21be11d85390a7a 0x37c51fca3f0cb9 0x1cfa661c31b1977)))) (q (q (q (w 0x33763cf8cd385f6 0x202419b862d1955 0x9a4189879f0c46 0x96411d8c050576) (w 0x1eca316c86f091a 0x110c2d7862d01be 0x123412c81c9087a 0x174437844b06ba)) (q (w 0x17428983750faa 0x25820e4c53b0a72 0x21bc1ce81c9088a 0x14e464c85168393) (w 0x18b40dd85108c5b 0x72412c853b0a72 0x96617c83228393 0x6fc14d432398e6))) (q (q (w 0x37c07b80c1052e 0x334c44941bf85da 0x1a02437c79f0c5b 0x2abc4044c998632) (w 0x57435b4aaf8636 0x32ae13482b48d6f 0x14f41348ca3181d 0x2ddc07b4cdf8a76)) (q (w 0x37c15383150d46 0x1f8a5bbc19f03f6 0x18f424684ab0986 0x14f4189831b1012) (w 0x96c5e94ce18a72 0xbb466f87b3037e 0x18b43cf87d51126 0x1a7c5be8b7e97a7)))))))) (q (q (q (q (q (q (q (w 0xc5418d8ce103fe 0x2e9c5bb8bd309c2 0x1ecc0df825b16f2 0x1f5444982ed19be) (w 0x18b43cf885b099e 0x2aba0dfc1c90ff2 0x2abe29c853d0626 0x2dde0fd81ff09c1)) (q (w 0x8ec5e9caaf0679 0x21a435b81d099bf 0xae407582bf04d2 0x337c3d982bf04d2) (w 0x1ade0df862d0f3e 0x1eca0ebc26903ad 0x1adc0e381d717a6 0x8ec316879f037e))) (q (q (w 0x14e429e8c08837f 0x18fc43d830e838f 0x14dc0f681e51672 0x75e11d833f17ea) (w 0x28620f6c81f102d 0x2bda316c25f04c2 0x113c3ea46b78cc2 0x2f4e17e828490d3)) (q (w 0x2fd615d82690599 0x5e40558029145d 0x6b40d780fb01fa 0x3372604c075195a) (w 0x5140d74cad84d2 0xc4c06a82bc99bb 0xcfc19e80fb195a 0x6fc3c4823b00ea)))) (q (q (q (w 0x26b61b189ac995b 0x32b43d9817711fd 0x7243fc87890476 0x38c4de41bf837e) (w 0x1a3c35149bd86d6 0x2eda66fc151195b 0x338e29c8ce18626 0x6ba672c52d1005)) (q (w 0x336c39f4ce780ea 0x2920dfc1bf0b3a 0x6fc40140a58626 0x16761b18cba837f) (w 0x2abc2e382690f65 0xcfc669879f067a 0x8ec29d853d082a 0x18f445287b299b7))) (q (q (w 0x5bc29c853d19ae 0x332a452c48d037e 0x16d44524ccb8376 0x6fc0b789ad0a0a) (w 0x22960e487f906c6 0x6fc29d85371995 0x336c45287d4935b 0x4fc1578cc6914b)) (q (w 0x15409282ed19a6 0x66409483370352 0x1f8c3c482570336 0x26b406a848d0c3a) (w 0x16cc621843d114e 0x27ac28285070fde 0x8ec0f481e506c6 0x229440481bf02de))))) (q (q (q (q (w 0x66643481c90ff2 0x194c234861d0675 0xfc42d084c50986 0x200c12a8721080a) (w 0x6ec4d687ef134a 0xe741cb85390a7a 0x6fc0b7823b0a6e 0x1fe40cc87e30b92)) (q (w 0x330445288090392 0x6660df816f0476 0x15ac0f2c6a90e09 0xabe02e837884af) (w 0x6741348ca31255 0x72429d81e90a7a 0x6fc0cc88050362 0xc6c0eb88088363))) (q (q (w 0x6c40c587b3123a 0x66440281bf0376 0x6c613e833e8333 0x33520ccc19910dd) (w 0x6643c481bf02de 0x6642d188028333 0x17d20ddc5370a72 0x192c40141bf8ba6)) (q (w 0x25c431e41c98376 0x7a61b1895283af 0xcee0dd86451005 0x308c402c6670d35) (w 0x169424a874c90df 0x11443f186550faa 0x66429b853908a6 0xcec40481c90376)))) (q (q (q (w 0x72609f82848377 0xcee3c48ce50375 0x18dc1978b110f65 0x1fbc19d85390a7a) (w 0x14843fc87d50a4e 0x202219dc1bb1006 0x169c1f3833b10e2 0x1f540cc85370a72)) (q (w 0xcee2288cb51006 0x1d360a4834f09c5 0xcea452c6cd0cc2 0xde20ddc1bb0b96) (w 0xac359405780ae 0x247664e84c48677 0x71c1c283630fa9 0xe5c390840500e6))) (q (q (w 0x21a20e3c3e7073a 0xf40b3495381be 0x327606b80f6935b 0x16e2539c07514e5) (w 0x31413080f90166 0x328e1c3834f0cc2 0x137a65ac0cb13e5 0x9fa150c4e30542)) (q (w 0x159430f4cc184be 0xbf40eb4cc7892e 0x1f520ebc5390a7a 0x70e2f581bb0386) (w 0xd9c665c02b157d 0x16941f3891c99ab 0x200c0cc85370a72 0x1ab44c2824699b7)))))) (q (q (q (q (q (w 0x11ac0eb86af091a 0x1b045ba8a311902 0x67c29487ef099e 0xcfc19c82191006) (w 0x12340eb4c8185fa 0xc4c65b41d78986 0x19ac35f8350996f 0xd8c06e838319cb)) (q (w 0x75c1f68cb70faa 0x25a407d80fd0156 0x1e24299807509aa 0x13ec17e83391902) (w 0x2e7c35741d78376 0x305c110856b0dfa 0x2dd451881c313d6 0x200c29487ef099e))) (q (q (w 0x17ac25d86530c2e 0x33520e1c79f0376 0x1314480838708ea 0x2ad43d94c8180ea) (w 0x1b343398cb9019a 0x2ad63cf846b08ea 0x1aa42ea86f90cf5 0xc4c19e823d0d02)) (q (w 0x29b4544848d0c7a 0x14e429e8ab50982 0x335c6678816956b 0x1f5406f87b304d2) (w 0x32041f683e9156a 0x135407d80fd0156 0x70c3c4853300ea 0x13ec66d81d70f3e)))) (q (q (q (w 0x6ec2f584bb0ca6 0x2abc66883388387 0x144465387b312c2 0xe7429c85231416) (w 0xf9c53941d78a76 0x14dc29c85a50a22 0x772539c1990a76 0xa8c13f824104be)) (q (w 0x51c19f8339042e 0x1d407d82fd12de 0x5bc34186b2955f 0xcbc66b8cc51646) (w 0x37c06e87b304d2 0x1fbc557879f000e 0x3f40558a730a36 0x75c3c4807501f6))) (q (q (w 0x194c30b81c30ff2 0x200c29d85390976 0x16920e1c1bb0bd6 0x66429b8539098e) (w 0x3ec5568ca283af 0x1a7c356824700e6 0x2b9c19f8a650d46 0xbf42fa8543099e)) (q (w 0x2ab433346838ba6 0x98403980fb12d2 0x116c36c85b907e6 0xcfc53286810d4e) (w 0x17d42a184cf15ce 0x1a0c5be85d305fa 0x133c5ba82fd112a 0x2abe65c87b294e7))))) (q (q (q (q (w 0x31824a9c0fb12a6 0x28dc2b38ab58d82 0x2b9c18d89f7067a 0x1bc0338aaf1903) (w 0x308a4a9c79f12a6 0x19c32f8c810d2e 0xd8c5b5838500de 0x133c0cf89530faa)) (q (w 0xfcc6068c2292a7 0x1cc033837d1902 0x133c5be8b7500de 0x159c1a78c62955f) (w 0x27ac60b80df0706 0x3f422787d506c6 0x133c3f18aaf01f6 0x126421e4aaf8fde))) (q (q (w 0x254a606c363081a 0x1fe43f78a73155e 0x67c0eb85230a52 0x200c3f186491012) (w 0xa40558c6083af 0x3f4180804d063a 0xcf40d78ae701f6 0x1c84122833f11fe)) (q (w 0x1d41f384011202 0x2abe33286f094e7 0xebc0fc854714ca 0x174c44a85f5067e) (w 0x13fc1c14c8195ce 0x2864199802b13ee 0x29ac09f81ab035e 0xbb417e83010f3e)))) (q (q (q (w 0x3f405580c11902 0x1d40dd8ae701f6 0x28ba199c4d50f12 0xccc2994c8184c2) (w 0x29cc2d281bb09f6 0x6643f188090f12 0x6ee29b85391006 0xcfc024866715d1)) (q (w 0x2ac17e896f12d2 0xcce03a80fd01f6 0xc0c651cae9067d 0xd3c653c6b30cce) (w 0x1d448083870096 0x2ba447f4cb78156 0xdb428c86c502de 0x1fe429d85390866))) (q (q (w 0x9040d746c586ba 0x10ec3ea4cb98286 0x12c1e286c5122e 0x1f5406e8ca68d8b) (w 0x1b1448a834f089e 0x3f40558333196e 0x32e42e98ae701f6 0x16943fc851b0fde)) (q (w 0x14e4401819914e6 0xfca199c0750a6e 0x6ec19946c58daa 0x192440481d70f12) (w 0x6ee40181c30fc6 0x27a20e1c91d0fc5 0xcf20ebc17906d6 0x1c84404824519c6))))))) (q (q (q (q (q (q (w 0x14e42d3840114e6 0x1b32199c1990a6e 0x130c23584710796 0x198419987e3098a) (w 0x3f402580ab0056 0x240403a838701f6 0x14dc29c85a707ce 0x1a0c4a943338332)) (q (w 0xf9c20081c71012 0x14a43f785230ff2 0x168c2d383330f12 0x200c29b85390332) (w 0x6ec2d383e70386 0x200c0cc85370a72 0xe0c2348c208377 0x12541b18981102e))) (q (q (w 0xce4178873e8387 0xeac26241c7862e 0x3022199c3ed070e 0x1a52341cb3115d2) (w 0xe0c574831b06ce 0xbb41a4833f0672 0x130423486130862 0x1f5420a81c70d06)) (q (w 0x202429b853d0386 0x3f405580c10c82 0x1e2403a833301f6 0x6ec403864f0fc6) (w 0x1244b741c39006 0x1c53b879f0cc2 0x125c24a8af714de 0x1fbc05580750922)))) (q (q (q (w 0x2c0c5748aea838f 0xfa448b85d90d92 0x32e40e386750986 0x70c3fc851b0fde) (w 0x3f407d86411012 0x1f8c3c480750666 0x200c0dd88070c9e 0x12c01586b68387)) (q (w 0xf9c48083870986 0x2ac19981c30b4a 0x1f8c03a80fb01fa 0x14e4320864f1012) (w 0x201c40181990a6e 0xc220e1c7890376 0x7ec18e827d0216 0x3f40d7809905a2))) (q (q (w 0x266122833f067a 0x1d404c8caf1011 0x6ec40384010e42 0x70c2d383e70f12) (w 0x200c0cc85370a72 0x13142348cc88133 0x169c1f380990fc6 0x66429b85390386)) (q (w 0x2660dd88071006 0x19841a7802909c5 0x3ec07e8aad0156 0x2d0c611410b899e) (w 0x70e34c80d5143e 0x70c07b80c30e7d 0x1bc0338661082a 0x12342678af70216))))) (q (q (q (q (w 0x13120e1c4950faa 0x71e1f6834b14ea 0x1a0e12d8b890fa9 0x117422d85b9102e) (w 0x287c07b46958982 0x19c1be8aa51846 0x1b3434d810b00de 0x130c26086950d92)) (q (w 0x133c51881c70386 0x1254341827e8217 0x1e7c09f84c319a6 0x169442d84f307ce) (w 0x14dc29c87ef0a52 0x1ab20e1c1990a76 0x91c03780670cbe 0x29340fa83850a77))) (q (q (w 0xcf419c8a3706ba 0x101418d8cbf012a 0x282c2d287b307ce 0x70c08587f90a46) (w 0x14dc1ce83970a72 0x1904404819f0332 0x200c403864f0fc6 0xe141b188688217)) (q (w 0xf9c200872100e6 0x1314234860c8387 0xf9c3fc81c30fc6 0x42c2d185a70a46) (w 0x200c0dd88070132 0x66429b85390a7a 0x42e18b8ad88133 0x66607e806d0ccd)))) (q (q (q (w 0x5d635181750cc1 0x6ee2ea84590be5 0x70e06c80dd0cd5 0xe5e2eb82f50be9) (w 0x2d7a1cec3650cc1 0xc6c19c440581ba 0x11c02288de8a6f 0x1a7c34b453981be)) (q (w 0x1a9a341c1810a7b 0x141a34ac31d062e 0x5bc15546b782de 0x1c862d685028dab) (w 0x197c17c814b04fd 0x2cfa0a5c6970d3e 0x38c330473f88e2 0x1e7e0be89bc8f13))) (q (q (w 0x1ece10e82250a05 0xcdc45b81a104fd 0x37407c47d584ba 0x12ac62c47e380ca) (w 0x19ac1b584408fdf 0x126433a47f98386 0x11742dc4803871e 0x20261e689b0900f)) (q (w 0x18ea42dc4ab14a9 0x12ac434c32f0c92 0x150c2fa48b78ada 0x6bc10b8182923b) (w 0x1340d549538356 0x282e2eb85f4937b 0x29560d58c470359 0x1e9a539c4ff0555)))))) (q (q (q (q (q (w 0x1fbc3d34a7590a2 0x29de3c987a50f32 0x51c59fc2fb0509 0x2e26333826696bf) (w 0x302617c814d0509 0x269248ec3011239 0xbcc50541a18342 0x302e60586a29843)) (q (w 0x14524f2c09913c9 0x2b4415b4c59832a 0x845404ca78ba2 0x32be34b89529503) (w 0x32de0a082f90509 0x6ba65fc5d9071d 0x22c02f4cc983f2 0x146c2b689f480bf))) (q (q (w 0x1f7c3f787f6999f 0xbd46604cd18f5e 0x334e30584f69983 0x1ed42ac83271435) (w 0x1774571860d0ede 0x7244ff4cd58132 0x335e2a5886505da 0x6aa4dec0471379)) (q (w 0x26f422080490086 0xe601c8208937b 0x826268856d1941 0x32861b280690705) (w 0x336e3cc864f0f41 0x13c2040c081021d 0x15ec5254ce38b76 0x33ae28d84f099d3)))) (q (q (q (w 0x1e8251ac0e11469 0x1e6c3d3879d0412 0x33be2ac816699db 0x33aa086c10d0671) (w 0x21043d08ceb89a2 0x7ba420c79b0f3a 0x26445e41ef8132 0x1d5604c8754917b)) (q (w 0x2392492c0991249 0x26447b48e58132 0x230e04c88c291ef 0xc9a426c0991099) (w 0x26445f43278132 0x280604c8a00917f 0x1f324f7c09913dd 0x26400747cd8132))) (q (q (w 0x5604c8014801f 0x2bf200cc0990031 0x26456e4afd8132 0x2c7604c8b1c95bb) (w 0x2542593c099164d 0x26448149518132 0x30be04c8c2e9207 0x2712615c0991855)) (q (w 0x26447549c58132 0x324604c8c9091d7 0x24a2643c099190d 0x3c39a40998132) (w 0x33c607682ba9253 0x27da679c3190d4d 0x1c1a67ac221043a 0x1ed267bc00f0032))))) (q (q (q (q (w 0x1c2267cc7151752 0x33ee0078019002a 0x24a267ec5231835 0x13ca494c019002a) (w 0x14a467fc15b0a9e 0x56c2a784f89a03 0x10c1c24d038a52 0xe241c5849c9a0b)) (q (w 0x3c00c86e08713 0x341e5b18a008717 0x22fc684c3311749 0x343619881ee9a17) (w 0x17e2687ca271845 0x16c413f4d1185fa 0x34561d2838e9a27 0x2f7247bc56d11ed))) (q (q (w 0xbe43534bdd8a3e 0xc0c3974d1785de 0x346e07386e69a33 0xa6268ec3650881) (w 0x313268fc13b026e 0x158c31d4c4d8662 0x34760718d1c9a43 0x342e3208d0b1091)) (q (w 0x2f72691c2f30671 0xc9c5c24d2582be 0x349e06a8850970b 0x7ba031c06301f5) (w 0x3222694c24b04a2 0xc940f74d2b82be 0x133c6114d2d8656 0x34c661288009a5f)))) (q (q (q (w 0x6a699c6971a5d 0x34d60078019002a 0x268a69bc2070c29 0xf9c1c34d398b7e) (w 0x15b412885a29a77 0x541c54d3d8a46 0x33de00a8cf68717 0x60269fc2691809)) (q (w 0x311451a8d41843a 0x350e0c58cf0988b 0x1c2a6a2c0610395 0x34b26a3c0e701da) (w 0x352645f8c8902ae 0x352e61289a918d1 0xcda6a6c5890a2d 0x132a6a7c621191e))) (q (q (w 0xcda6a8c64f07ea 0x30143b34d5394ca 0x152c6714d558276 0x1b32671cae30a52) (w 0xe9c1c04d578d32 0x3b407387c8874f 0x4b609685149ab3 0x24844214d5b8a4a)) (q (w 0x327c0e94d5d8f3a 0x26a41ee81ef04a2 0x149441387bf046a 0xae413785c30576) (w 0x358629285ce9abf 0x144a6b1c15b1299 0x37c07b4d658ae2 0x35a625487bc9acf)))))))))) (q (q (q (q (w 0x169a6b5c4a91aa1 0x22fc305824b0aee 0x35b625887bc8c17 0x13ca6b7c64f15c5) (w 0x157a6b8c54b0a52 0x32322afc4f30772 0x18fc43d4d738cc2 0x9ac0ab81ee9aeb)) (q (w 0x5b26bbc297053a 0x2cbc5004d798012 0x231e1f388c6965f 0x35c2525c5791495) (w 0x12e46b64d7b89a2 0x35f603983849adb 0x3e26a9c31d1aa5 0x145a6bfc0dd00ce))) (q (q (w 0x6346af4d818ac6 0x36160e1838e9b07 0x356a6c3c36518f1 0x34b44754d5b831a) (w 0xaec31588269b13 0x14946c5c18d180a 0x326618a8c989b1b 0x363e07380ed0dd9)) (q (w 0xaf2557caaf0a8d 0x14ac5464d918656 0x1ec43b687ba9b27 0x4dc09c81cc9b2b) (w 0x36660be8c609b2f 0x1ef26c0c35d1b01 0x54a6cdc6130aae 0x3676140828305f2)))) (q (q (q (w 0x367e127824903dd 0x1a52656ccad02a5 0x258428c4da18cce 0x33ce18a8cf29b47) (w 0x36962bd833112bd 0x369e6b785bb1ae1 0x7ba6d4c55910b1 0xaf42e1826f1aca)) (q (w 0xfec4e24dab9a5a 0x1f0467185df07ea 0xa126d3cd6f1b4e 0x29fc4094dad8046) (w 0xe126d7c48d092a 0xb0c6c14db187e2 0x3741b589949b07 0x12c425c8cf69b67))) (q (q (w 0x4dc6b8876e9b6b 0x18dc1f08a1a9b6f 0x8cc15d4db98bba 0xa143a887569b77) (w 0x22fc6d48a008ea3 0x59a6d4ca1b0662 0x33bc27a4dbd840e 0x16428a4cef89e2)) (q (w 0x37062bd85129b7f 0x184a6bdc15f1af5 0x154c69e4dc38aba 0x7bc04c8dc09a7b) (w 0x15bc1d081ee9b83 0x177c2f081b90ae2 0x37162a885530b76 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(23,62871669684270893737582734),(24,70124486754712069675851909),(28,98967322140813),(43,126457663250575),(47,7305658333200229924999),(49,1476534279),(56,2751627281),(64,5435873958800129789736256259883012),(76,1040433780048076967),(82,828762947890700311),(93,18135842856281024290144260),(94,14161494171),(133,8523726907),(134,51131451678741),(150,8560329705974331129990),(151,7674633757517434462344),(152,574474002033391384641664237702),(153,37480131907819716311875612),(154,51682885427238),(165,89160419257609723071053830),(168,10773132750418941878276),(169,10773348923201055662084),(170,10773348927599370608644),(179,810742502202318980),(180,1026915284316102788),(181,1026919682362613892),(182,1026919682631049348),(186,143617668984422448746939432964),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912193109417990),(203,819750800968704134),(204,1823980390415745030),(205,1035923583082487942),(206,1035927981531652230),(208,4058747622506346389541),(216,29140279664661),(219,100617462030469),(220,9187550532977523703905),(221,68726725271643),(223,69827377856572),(225,224855966539780),(227,55531914666061),(228,90713736257556),(235,463926292795170823),(238,4648863265240792809516),(242,201764276387884),(244,83020040880215),(246,572013783833829438),(247,102266259734690),(260,1148550411634647206),(271,30239925592079),(273,30240126828564),(289,4026900497),(299,4649079449018291306540),(300,55528894382125),(307,14905230450026009223186),(314,837769598330101906),(336,88255311515560969450618884),(342,16712073302),(343,126457663250599),(361,33539064520742),(371,124258908332187),(372,4026867729),(379,68725651234845),(388,37478951172067865758367772),(401,2048666987335829961805140569939974),(403,1148522920622260386),(409,6510190600),(413,2545884884747113611270),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(429,125358017388676),(443,75264413966151874183225470),(444,126457663250566),(452,1576329145255452749),(453,981897982156013608),(455,224306412503116),(457,923326993851793540),(459,68726724976693),(460,932334193106534532),(462,1787976885586771972),(463,986377388634980484),(464,119860593524899),(467,51132458647620),(487,38387453479846891496267846),(489,828762948696719423),(490,828762948696850452),(497,131957436235919),(514,712711),(515,131956429430928),(516,1148557009912176828),(521,1751949738842415122),(526,968371786755506323),(549,14966907031),(575,77380661434357071231066212),(579,51682885648403),(591,4649007398023202455628),(617,15436906723),(619,6510116881),(621,9298127387684947132540),(646,68726725247005),(667,8523317303),(668,47832446869511),(669,14811038588914363713847305),(670,162181857787948),(686,1080994217999302828),(687,623994323909329235073576566948),(688,140203706269883),(703,1080995317645164718),(704,1144046262788145326),(705,1144045712428351662),(718,56630687809591),(719,2990405),(736,124809335308436),(756,1144052860663316666),(758,37782953708079925550268453),(773,42540427911500931567403969048862859426),(787,9482775003198496850098),(788,1157563659545428159),(790,31131795439656287464644612),(803,123151745196053),(813,213856219611140),(814,47834259308599),(815,216055242866692),(816,218254266122244),(817,75868175800576053846638739),(818,213858904293420),(819,222652312633348),(820,3318039),(821,224851335888900),(822,7748447747163028619411),(824,3350799),(825,3252501),(826,8523595835),(827,9408924972110828724393),(828,3350805),(829,110016861820443818581393452),(830,3252503),(831,30239858483222),(832,3320765255823988736044),(833,30829748429675369062522886),(836,3350811),(838,3219749),(839,3252517),(841,3350821),(842,222109872152620),(844,3252519),(846,3350823),(847,216057927548972),(848,14646976032994075500562),(849,217707194990636),(850,213861052039244),(851,222105241501740),(852,224854020571180),(855,216060075294796),(856,220458121805900),(857,1918587496001439842308),(858,5639193238710747512046143391571986),(859,91816603738182),(861,3252549),(862,3318085),(864,68726255132717),(865,3252551),(866,3542180230654153293840),(868,222657145061452),(869,1787978535861379090),(870,217709342736460),(871,1801492083522560018),(872,1837518131762454546),(873,9150431836806961070117),(874,91813382119446),(876,3318097),(877,3219821),(878,3318109),(879,828762948495523990),(880,756685010740740136),(881,3542193746400837730332),(882,191870819483724),(883,1026900988382969956),(886,1134987379439861884),(889,1143994578694602878),(893,131951194325124),(896,963850593599782998),(899,819735405523927094),(900,1035908187637710950),(901,1008886589873487968),(903,1148554810352263394),(907,657604719426961424),(912,67627347927078),(917,572010484829134927),(922,810728206269186100),(927,68725986926609),(932,828762948495548566),(934,55531914207237),(936,633901772789227611178028793876),(938,8523251547150365327510),(939,486444288650321940),(940,56631157776439),(942,1121526065091354845),(944,8781695141208258961583),(946,138003474841748),(948,130298906689572),(949,486444289657053225),(950,1148554810352263352),(953,77380587593332632860598448),(955,1121500773102297223),(959,454900949786730537),(964,14647106637931078631428),(970,16911933493),(975,56630687752199),(980,29319771904421380357472300),(985,56631426015279),(990,1117012568181407864),(991,8560329705973257527465),(992,633901773564567414846562664617),(993,77380144857964065217847501),(994,9445872513899875238061),(995,77380587633869427754893516),(996,1116972980930379896),(997,1148555906038276244),(998,77075810226508334890238102),(1002,279256165937225769),(1009,47831507435527),(1015,140204712927415),(1020,15089900570890291265540),(1025,15053115169133661093947),(1026,162179173105668),(1027,441403896880578610),(1028,572025878461669447),(1035,56631157776466),(1036,136347495407669),(1037,855785096552554646),(1038,69827377741886),(1039,69825297276990),(1040,56630687858696),(1041,56631157776406),(1042,68725987065933),(1043,1071984270166614182),(1044,72544293883936524698296489),(1045,1153061708313116883),(1046,180241),(1047,67624126308374),(1048,51682885394454),(1049,34088551882774),(1050,1153061709319864540),(1051,32989040255005),(1052,3691421725),(1053,5570469917),(1054,119859049816219),(1055,71334740735372763992096820),(1056,7231934393003637768244),(1057,60480052568134),(1058,77379369779402714337017896),(1059,9298019301845659697300),(1060,1148557009375428796),(1061,9408979012007419617453),(1062,77380661380308377741394082),(1063,1148519072331514006),(1064,1148519072331612310),(1065,9335137996365948010692),(1066,572017632124526614),(1067,55529901023268),(1068,1153061709319864508),(1069,9408924968811890999441),(1070,69825297047574),(1071,1040449722765156487),(1072,1148557008301686972),(1073,1148557009375518910),(1074,9445872508951536042172),(1075,9408924976506190790818),(1076,9408924975959052632247),(1077,103366442524819),(1078,896315842521899142),(1079,255045269358156281734655688708),(1080,69825498636368),(1081,8781695141206178586793),(1082,7010591510958125162646),(1083,8117450201325408387220),(1084,1148557009912398008),(1085,1153058409375244457),(1086,1044936279962443912),(1087,8892371076208741654664),(1088,69825498669118),(1089,9335052421375286984858),(1090,140204712927420),(1091,70126220762169645747732615),(1092,1144045712428294318),(1093,77380587593332631719485609),(1094,572008835561537558),(1095,32989040254996),(1096,9371909852130196578344),(1097,1450044),(1098,69827377725500),(1099,8523276336),(1100,69822679760934),(1101,454896551270432809),(1102,1017933926403367090),(1103,124259512311986),(1104,562979093835186205),(1105,563000534983155741),(1106,250093509938992629767251050502),(1107,572010484829143110),(1108,201766424133708),(1109,4095636601008770613294),(1110,13221101638),(1111,14831853662),(1112,8389001245),(1113,69825297047590),(1114,76473745654667421699965096),(1115,1148550411634614455),(1116,1153061709319880926),(1117,463926290647785513),(1118,76171182117838041390874757),(1119,1139514621721690274),(1120,77682818845547915690410132),(1121,626453277144609765429198618758),(1122,16846266557),(1123,14027382852),(1124,67103426624813153112998030),(1125,137454121574547),(1126,250093509938992619872183500836),(1127,631416522429119541329473060934),(1128,68725986951197),(1129,68727664902197),(1130,68725651431484),(1131,91812912316438),(1132,32989040255012),(1133,8412530531066719535204),(1134,828762948898160788),(1135,391851654179504150),(1136,8117513229724589768740),(1137,463926291520200745),(1138,6789226077373598974100),(1139,1126024165750956215),(1140,137997232881726),(1141,75262642858011976906588310),(1142,633898146676441616215547707565),(1143,1237000),(1144,9445818464106941382829),(1145,1153058409375260853),(1146,8389115957),(1147,5192928284126082183797983338430668),(1148,1148555905367113890),(1149,8389042224),(1150,9445818460804647608401),(1151,3221561382),(1152,5369282601),(1153,77078356174451172697350306),(1154,30240126844950),(1155,572010484829044791),(1156,8855256880338264842310),(1157,130304812990644),(1158,3557007368),(1159,9445818464106941382716),(1160,4021845109566949605384),(1161,1017933926738911410),(1162,4698177577),(1163,4686022489958167199788),(1164,1237012),(1165,563017029805252677),(1166,68727664844845),(1167,572010485097619526),(1168,1035926876180766772),(1169,846777897297813668),(1170,571996610207115187458072174742),(1171,47833453879334),(1172,981897982156111924),(1173,1121496924677243028),(1174,6510313489),(1175,1044961022798503973),(1176,1148542163887808659),(1177,463901001477644326),(1178,563009333827764284),(1179,1143993478645817425),(1180,16107503625),(1181,141304358969468),(1182,141303955308668),(1183,1148555359906676919),(1184,1122324),(1185,1121499673590669445),(1186,828761849185280148),(1187,1121499673590669476),(1188,11275468809),(1189,1121500773102297238),(1190,9335097462319832473764),(1191,69825297104947),(1192,631425893781140035533712720034),(1193,88859811120683203371794438),(1194,1148555359906652350),(1195,140203706245310),(1196,3691053063),(1197,1220630),(1198,138553499295951),(1199,1153061709319880894),(1200,117661570228358),(1201,139646432878613),(1202,1044961022799282309),(1203,335894),(1204,3556835333),(1205,163845),(1206,16106561557),(1207,454892702174330888),(1208,1564732),(1209,563000534983155732),(1210,57430765657755210121388052),(1211,563003283762225181),(1212,68725986730013),(1213,819723858168168501),(1214,60151070112832410555760727),(1215,3557007382),(1216,69825498677335),(1217,855785096552300595),(1218,6510329873),(1219,3557105693),(1220,138546787033129),(1221,9445818464106941358256),(1222,810716658913746996),(1223,335892),(1224,139646432878633),(1225,55528894308390),(1226,495452589698629654),(1227,56630218186820),(1228,7674638264415596716168),(1229,1121523316177813670),(1230,631419243840446821342454792354),(1231,9150553435095270719608),(1232,12685050031),(1233,1153061709118447806),(1234,60480052568102),(1235,896317493198864519),(1236,1144046262788087982),(1237,38387490413869084560539692),(1238,810742502202318997),(1239,68726255394893),(1240,69827377872990),(1241,1071983720075149383),(1242,59928753053766),(1243,828762948695810071),(1244,8781474434586324025489),(1245,1040432681274720431),(1246,391858250309730311),(1247,222653050953734),(1248,1153060609606820028),(1249,1153060608667295932),(1250,981897982156251301),(1251,9445872513900143747260),(1252,131955757473863),(1253,1044962122310688903),(1254,1153061708313157822),(1255,1022420481855627428),(1256,1022418282630906004),(1257,130303671771268),(1258,69827377856604),(1259,1085494519158849702),(1260,8523224525002509566087),(1261,138551150108844),(1262,8449437547608159715461),(1263,1076461478293684399),(1264,77380661434325732129390767),(1265,828762948898250902),(1266,626473526762809314453939830934),(1267,3320801288470640820242),(1268,56631627399206),(1269,56631627538470),(1270,1080961229026295973),(1271,633902378470018916152197423266),(1272,1148554810352271544),(1273,454892702778163205),(1274,1071984270167023814),(1275,69827377872958),(1276,138550679412790),(1277,77380661380303427791585442),(1278,138553900974141),(1279,77380587570812985120686244),(1280,9445881505701738938530),(1281,125355601207437),(1282,1787980734951243780),(1283,828761849185247365),(1284,12080619581),(1285,68726724984891),(1286,9408961004756541432034),(1287,120960373129285),(1288,1548336),(1289,846777897163571333),(1290,563009333827960868),(1291,1080994217999302821),(1292,31131979875570177766735876),(1293,1153061709319749822),(1294,633901773084911518939671339176),(1295,218256749289476),(1296,4685972948162437439538),(1297,1139540462862303411),(1298,1946222597),(1299,56631425687559),(1300,1153061709117513823),(1301,572025879535558743),(1302,572018182081609791),(1303,3173083187703512612868),(1304,56631426293839),(1305,4501496501875354673202),(1306,47832917008403),(1307,4161200147),(1308,69825498669085),(1309,56627600588807),(1310,77078171589914098054824056),(1311,391851654649405462),(1312,1153060607593251003),(1313,108313439215748),(1314,463924642386993193),(1315,9445872513899875115196),(1316,1117015317564457080),(1317,9408979015306290381007),(1318,69822679752751),(1319,247725470047715335),(1320,1144034165945630846),(1321,9371972879435973804068),(1322,88255274414892394825711620),(1323,76774722469722402436710526),(1324,8744788136213368578196),(1325,441397847553171511),(1326,68725651243067),(1327,68727664812061),(1328,963839046244343894),(1329,1117010915222388856),(1330,69827176046639),(1331,69825296998447),(1332,1220616),(1333,9150431836806961201300),(1334,8389361709),(1335,4575283472122610548780),(1336,4575283472122811891761),(1337,4095641094161963606038),(1338,55617340021349719261298740),(1339,6641395388264651079732),(1340,1148557009375445182),(1341,1639378441399271473),(1342,1148557009375576286),(1343,1153061709319749815),(1344,22542538678277),(1345,19042574141505591390339090),(1346,631425591586668718407550746814),(1347,9335178533710866424028),(1348,8389361723),(1349,6510207044),(1350,1153058409375260841),(1351,53331616120840),(1352,56631627227183),(1353,59380540940324),(1354,56631426277455),(1355,3691323399),(1356,3691372585),(1357,77380661380308928101482672),(1358,59380540940356),(1359,2751774756),(1360,1783478784793124940),(1361,69827176439887),(1362,307037240588845604124800106500),(1363,968378385771675814),(1364,77380587498732848476881044),(1365,37480722140567033904218156),(1366,56631627014151),(1367,4021840609816753848364),(1368,120960709066900),(1369,120960708673605),(1370,309515537338333352333466976260),(1371,563017030409003053),(1372,8523317307),(1373,1548350),(1374,1139547611097137321),(1375,1918587497101152796676),(1376,108312969494662),(1377,1237033),(1378,1026940575633997924),(1379,55528558764037),(1380,9297974246605583335548),(1381,120960708026389),(1382,8523251546600273789063),(1383,4021840617514677665836),(1384,105011884277854),(1385,122601385640006),(1386,1783486482179801134),(1387,572024229395554366),(1388,69826370846779),(1389,9445881522748665897167),(1390,9408979020803646857378),(1391,1085494518219399313),(1392,1837529677708247086),(1393,9445872513900143747292),(1394,16644751457),(1395,8523849787),(1396,222105241526313),(1397,8523218991),(1398,8892375605650314944687),(1399,1148557009375109293),(1400,981902380337037398),(1401,131404995559591),(1402,5369266217),(1403,1783495277937418316),(1404,8389091383),(1405,1148548762098712766),(1406,77078356138423475190014114),(1407,122060220711062),(1408,4161232925),(1409,38386863166017186210103340),(1410,55530034888709),(1411,56631627382820),(1412,9335169515515287289976),(1413,463901000940683272),(1414,563017029805285453),(1415,131400163344478),(1416,463926292795285545),(1417,9445872508951535780027),(1418,6510313551),(1419,8412548563055132721192),(1420,69827377741879),(1421,1049447026616762533),(1422,633901773896662832675353378978),(1423,13221019656),(1424,633901773084767401552370876584),(1425,68725987065885),(1426,819723858168496182),(1427,1026940575633998021),(1428,9408961006405741690977),(1429,77380661366798129219485894),(1430,110621361538171436483854374),(1431,9445881516150320627874),(1432,1824027674583752780),(1433,963840147635052630),(1434,6510329935),(1435,1148536114828992690),(1436,1148557009912430780),(1437,9408965499558397796542),(1438,1080987069898653895),(1439,29139474292756),(1440,103366442524835),(1441,999917328870326343),(1442,999917328869679127),(1443,131949784735837),(1444,99515802632220),(1445,68915560935102388437680260),(1446,131956026753228),(1447,8389115933),(1448,68726725247067),(1449,8389001261),(1450,70126220951332925597876358),(1451,5839044627),(1452,1144052860663341242),(1453,9371914346387263750270),(1454,756673463385301032),(1455,454892702174257172),(1456,1153061709319905485),(1457,1153061709118578863),(1458,55617339674526364237086783),(1459,8892375604550803300525),(1460,130307430326404),(1461,6912925715),(1462,8560081976655523119113),(1463,56631627333679),(1464,1062977070912282788),(1465,563005485335814212),(1466,68726255534157),(1467,55531914371117),(1468,56628540227631),(1469,255033179546539802133392408580),(1470,56631426162767),(1471,1765480330611507246),(1472,7674638256168252850309),(1473,77077913394052657503928489),(1474,631405037375556281070769217698),(1475,1139547611097505976),(1476,17531416866987303042596868),(1477,1148554810352246968),(1478,1121526065091354820),(1479,824251100920053800),(1480,815243901531111464),(1481,9187519006128649724039),(1482,1153058409979240617),(1483,69520245219352135872135336),(1484,1121527164602982497),(1485,3468393257657849970692),(1486,53332488708183),(1487,68725987041367),(1488,75264081708555524902273188),(1489,1126026915805282482),(1490,9445881516150320775343),(1491,60480052543575),(1492,76473450434700800018350225),(1493,9445881521099398504670),(1494,9445881514501254799550),(1495,9445881516150522241214),(1496,69827377725469),(1497,1067452079008948356),(1498,1031445275040972933),(1499,1153061708313141438),(1500,1153061708514320574),(1501,4161183773),(1502,140204713058479),(1503,1148557009912316094),(1504,68723033915428),(1505,4161085457),(1506,131398552535110),(1507,1080994217999245484),(1508,72846340682231216505757705),(1509,1040453574143393927),(1510,9335137996365948010660),(1511,71637304344289428509073540),(1512,71335183677961894706487477),(1513,68723033800724),(1514,5838921736),(1515,572025878663061559),(1516,8191322758109539254407),(1517,77380144857966262831538351),(1518,1040457421158686884),(1519,1564849),(1520,9408852908469007302810),(1521,69822679760918),(1522,69822679785494),(1523,69824827285557),(1524,1135039063399170237),(1525,77380144848956864486310063),(1526,1117020816129425449),(1527,77380661380308926557970608),(1528,70126147164355531113824388),(1529,1148518522240155798),(1530,74960411403112167836532886),(1531,9335137994716412084412),(1532,855784545655636019),(1533,1148557009375502556),(1534,1648386740299874343),(1535,1139547611097530552),(1536,563005483322351657),(1537,140204713017569),(1538,8523224525002509721750),(1539,1139547611097522360),(1540,55528894341140),(1541,30829748465705265861550086),(1542,69825901322327),(1543,846777347407683732),(1544,1031424932129874068),(1545,1044961022799282325),(1546,423386197419933718),(1547,60480052568151),(1548,1837528577726980174),(1549,9408924972660920205478),(1550,71335183677961894102401192),(1551,584377824689863841435209760933),(1552,8389492795),(1553,88859848212345678522023942),(1554,1040457421293019305),(1555,99516138307731),(1556,1148557008301613246),(1557,77380661434355418943291554),(1558,51682885484599),(1559,77380587633858430155210914),(1560,1139542659805069333),(1561,563017029805056045),(1562,8560068465856640852101),(1563,8449626711987856973988),(1564,563000534513369133),(1565,47832446959624),(1566,1148557008368713906),(1567,9445872508950931742893),(1568,4649011904371877331020),(1569,56630687973398),(1570,88859811269309687924940806),(1571,10773348927599706152964),(1572,572013784035155990),(1573,68725986533393),(1574,1148555359436914863),(1575,1148557009912447198),(1576,9408852905719624155286),(1577,69826371084375),(1578,572017629976780822),(1579,38386900045993434027507756),(1580,8560329705973257527431),(1581,6510329933),(1582,1139547611097129129),(1583,30829305680793252013326340),(1584,2140029502323630850052),(1585,2089330841746017833618149363326980),(1586,2576140871672403003661194046357508),(1587,71939646596753318401589398),(1588,1071983720276615337),(1589,8412679160296561352741),(1590,1134986279256858705),(1591,5152328797761643523430703074508974),(1592,161079661477892),(1593,17531416839961858464342022),(1594,75264413921088933163139126),(1595,1008926177124515936),(1596,3320765255821304053764),(1597,222105375793193),(1598,495452587550883862),(1599,454892702778335252),(1600,25993897608793307228454916),(1601,8560118009301034123397),(1602,1153060608667254963),(1603,71939646596761015184359593),(1604,846777347407683748),(1605,8560329705974398263431),(1606,1783478785128718412),(1607,1648378493358686257),(1608,77078245444448234050519202),(1609,990907379897245829),(1610,47832917008437),(1611,454892702644117512),(1612,3320765255824324354092),(1613,1071983720075411495),(1614,3691151379),(1615,117661570228361),(1616,47833319546887),(1617,222105375817769),(1618,1071984270166999175),(1619,75866884406893704238850142),(1620,47832447131668),(1621,855785096552554662),(1622,30225285519868054475153412),(1623,118478493701241618152095750),(1624,463901001746030614),(1625,463918594066391081),(1626,55528894382085),(1627,29140078370836),(1628,55528357437448),(1629,47833453936695),(1630,1071984270166507591),(1631,1837538475210555468),(1632,68723436593188),(1633,69824827408439),(1634,4827785482278566801817606686490711),(1635,572024229798355023),(1636,490917101146767368),(1637,2545884884747247853574),(1638,1062975421308764293),(1639,1148550411634647238),(1640,9335079391288017813558),(1641,76473007717346079250292900),(1642,77380661434350473758605366),(1643,633901773564567414845756317716),(1644,69825498636343),(1645,1157564204535513140),(1646,238717171281231877),(1647,17531343052985563626119172),(1648,1153061708313141311),(1649,77380587593330983257538729),(1650,3689691126247949647876),(1651,3221561380),(1652,9408979015306290380975),(1653,1085497268072390852),(1654,6641575533349660557364),(1655,626467786025566774630070681732),(1656,855785096552431751),(1657,222105577119788),(1658,69827377356839),(1659,981897982156128310),(1660,626465670147101002701392494608),(1661,1035947774888738918),(1662,9408924972108949561510),(1663,8892375604550803234985),(1664,1085493419445690537),(1665,1085493417432424617),(1666,43985162919943),(1667,77380661420846271945867426),(1668,1153061708514443439),(1669,77078356138423477673042082),(1670,1148522920823586978),(1671,88859848212345678522023959),(1672,68726725247029),(1673,67623992074276),(1674,1837518131426869317),(1675,222105442885678),(1676,92367365840936),(1677,8412539539365485903972),(1678,47834259185671),(1679,101167217795220),(1680,1153061707239112815),(1681,8389115963),(1682,1040457421158785193),(1683,1148519072331612183),(1684,1085469776657326242),(1685,1031427681043259561),(1686,105015642783906),(1687,88859848225856477404135430),(1688,76775239046128054444212326),(1689,118478530806414892184436742),(1690,119860593524764),(1691,9445872506202152607909),(1692,1153061707440439475),(1693,14026309640),(1694,77380661434357071431966889),(1695,8523224525002711048342),(1696,10847144917140509089798),(1697,855785096552456327),(1698,6789194545579406163977),(1699,1008906931979452512),(1700,76471605571119701638324386),(1701,76775645023141753464930473),(1702,72846525433434467273851046),(1703,110621398517228526578942012),(1704,76473450434700800018735264),(1705,69827176136751),(1706,6789226070776596316262),(1707,162184005533772),(1708,1116993323036344440),(1709,75264155684703895750516870),(1710,8486312982319238668340),(1711,42208039758155370701052577470511071382),(1712,1153058409308160169),(1713,9335097462319832473769),(1714,8892375605650314879142),(1715,5838921748),(1716,9150598493086273863800),(1717,9335137992517053178016),(1718,1148554259388268664),(1719,9335178533710396661980),(1720,9335137994716478775460),(1721,29319956398883712532529156),(1722,9408979025202364457129),(1723,56826302738953897734586516),(1724,1026919682631049351),(1725,9335137995816191828137),(1726,5369282577),(1727,5838635015),(1728,1044962118283944007),(1729,628948804112603823305607364758),(1730,3320805789321354469380),(1731,27204041026120539034501124),(1732,9187302802008508219542),(1733,636378257774015576790543966358),(1734,636378258401204875296668721302),(1735,1135007721545826428),(1736,824256600089084054),(1737,1153058409173934249),(1738,75264524430416589580189750),(1739,1044936280432255139),(1740,255033179546521786635035754500),(1741,5132068674705365723200650558799992),(1742,88255274419400942389723140),(1743,837766848812695697),(1744,4685756745689214271492),(1745,71939609680763667063554182),(1746,1153061709319823535),(1747,633901773564567417596147040425),(1748,77380661434350473758285986),(1749,596757225156310956348273868950),(1750,270245116042616837),(1751,633901773822614611312606175319),(1752,53331011706888),(1753,60480052453383),(1754,1148540514217672758),(1755,1139536614974103715),(1756,1153061709319626942),(1757,8818399452329718177942),(1758,851279296895164548),(1759,8560329705973257265287),(1760,631419546256495266526410383522),(1761,626473226597592430477972045996),(1762,626473529161147283604921704545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733671,get4 s2733671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb430a855303dd 0x371e30885bb0bc2 0x168a6e4c32903dd 0x26626e5c5530406) (w 0x8a42d14999849a 0x373e2a88a509b9b 0xaf411982290b51 0x30aa6e8c1ef1a5a)) (q (w 0x8cc6e64dd38aea 0x37566b68a7e9b9b 0x13ca2c2c5851855 0x360260ecc1d0402) (w 0x154c2c24dd782de 0x187c18b89aa8b0b 0x5bc4b74dd98c46 0x34361948d0c9bb7))) (q (q (w 0x16ec2f08aed03dd 0x377e69681249bbb 0x30aa5b8c51b16e1 0x15fc4af4c2b8af6) (w 0x378e2468a7e9bc3 0x345a6f2cd2d0ea9 0x12c41c54de78cce 0x268e18989a29bd3)) (q (w 0x3782032c06501f5 0xb741874de19b72 0x36460c98d909bd7 0x25362ac8d371299) (w 0x1d82103c20709ed 0x50413f4d378af6 0x1a603481ac9bdb 0x24c04882371b45)))) (q (q (q (w 0x8de01d8a428123 0x2b6a521c2bf1a7d 0x193c3b94adb8c86 0x216e094885a8ee7) (w 0x2b7269fc13d1b6d 0x7e45554add896e 0x21062f588409557 0x35da6c6c2c31b19)) (q (w 0x14846e24d779682 0x16162c985849b47 0x11fa2c9cd1f11c9 0x8c4048447f8c82) (w 0x24ce0bd89328123 0x3112653c5bf194d 0x269c5c94c45800a 0x203c3b789509b6f))) (q (q (w 0x286c6748c2e9b8b 0xc4c2468c2c9bdf 0x17744318bab1be3 0xcbc5cb4df38c7e) (w 0x9a4160863f13c2 0x2e5e6da8d0693c3 0xad258ec3291639 0x31c40a84df59a5a)) (q (w 0x37de0af8d7098e3 0xaf26fcc07301f9 0x128c6b44dfb8b7e 0x37f64c7878c9ad3) (w 0x218a6ffc4ab1a15 0x19042ee8da5163a 0x21665238858963b 0x21844258c2b117d))))) (q (q (q (q (w 0x291e0a282829097 0x15cc2ba83a11401 0x36a2615c63f1172 0x32342604da98c7e) (w 0x14742bc8a0c9c03 0xfdc2654a0d89a2 0x380e45f8d7687ef 0xc9c2a98dcb0c1d)) (q (w 0x177432088630ada 0x38162e182b69b97 0x307e2688c1f16e1 0x19044318d3d064d) (w 0x34a44768dc09a7b 0xca428884b11c0f 0x1904431856d1756 0x41c2334e098bba))) (q (q (w 0x34f409e86769c17 0xaf418986249a7b 0x145428b85c30ac6 0x229c21f835d01aa) (w 0x3b43794e0d892a 0x2c763a98b1c9c1f 0x290645f8a4103dd 0x4f43bc856d0a25)) (q (w 0x327c6434e118272 0x21fe0f3857110fe 0x5400c800f068d 0x384e2dd8610990f) (w 0x1e4270ac4a11699 0x302434a4e17931e 0x1cbc33382fb0672 0x37403a806f0f0a)))) (q (q (q (w 0x386607b80fd01b2 0x386470dc98f0ef5 0x1d4270ccdcb1c2e 0x14846fe4751828e) (w 0x263c3a54dfd9c32 0x301a6fecdfd1c33 0x37f66fe87b7058e 0xa0a70ec2fb0e8d)) (q (w 0x36407b4e1f84c2 0xa140a780ba9c43 0xce418e8e239812 0x389e06e843e9c4b) (w 0x1e2a714c6950671 0x37f66fe8e2b931e 0x202c716c4530fc9 0x38c622987829c5f))) (q (q (w 0x22d2719c4530f31 0x2fda71ac54b0eba 0x307e28d854b183e 0x38de24084890715) (w 0x263c3c68e350f15 0x15c42d44dfd9bfa 0xcfc0d382849c6b 0x38ee24a8ca69c73)) (q (w 0x38f671c82fb0e65 0x26042608de30f21 0x17743e288349bc7 0x1844107860c8f8b) (w 0x11a43e287911c76 0x3dc06a8de51bc6 0xb344c7874b0efa 0x2e6a6f1cdfd0b92)))))) (q (q (q (q (q (w 0x1bc1f4837d123e 0xcbc2bc863c923f 0x26042608747091a 0x20f40914e3f9a6a) (w 0x130406a848d056e 0x14246774e4181ee 0x3c4e2863d02d6 0x274047821314a2)) (q (w 0xaec09588c90136 0x35425d8e411c0a 0x26e260848d01ee 0xc4c1978bbb0f4d) (w 0x27404d8754813b 0x122424084951c7e 0x18242fd86050982 0x3dc06a82cd08d2))) (q (q (w 0xbbc574409b8b92 0xce419e8667013b 0xc4c2df8e3b14ea 0x4ec09c82b882d7) (w 0x1e843ab87f08427 0x14fc3abc5530ab2 0x1e9c3338e289193 0x1e8253ac6410502)) (q (w 0x184c1768a750502 0xadc12d85bf1192 0x2aec30948c983e2 0xcbc0b586570aa6) (w 0x26c6f288c90626 0x1b43f18de30976 0x35410980d901fa 0x37f42e482cd01ee)))) (q (q (q (w 0xa0418989828137 0x35439782fb0672 0xb3404d877b01ee 0x130a04dcdfd0b92) (w 0x38f43be416b8e56 0x26c07e872b8f26 0x23260c981ee8137 0x121439c82fb1c71)) (q (w 0xae43ab89249307 0x18542de85bf0a7e 0x38e41768e130c22 0x3f406a82cd1306) (w 0x154c3c547578b92 0x32141e949259386 0x2494176820f0672 0x1d5c3c18de5090a))) (q (q (w 0x172416680d50426 0x1e0c327878a87a7 0x37f404d83d3131e 0x3f407b872b1c36) (w 0x5160a289528137 0x4921e9c2131bc9 0x1d5e254872b811e 0x24962ab835309ed)) (q (w 0x13024c1c31317f1 0x14945464a759b5e 0x357a53aca7517f3 0x14941618d8d10fa) (w 0x260c19c487d831a 0x18443e88190502 0x357a43ec18d01fa 0x13ec1618d8d1aaa))))) (q (q (q (q (w 0x21f453a4983831a 0x21f6234843301aa 0x3da53acbf91b5d 0x188c409487d90fa) (w 0x37ec60283130586 0x17442df818d01aa 0x184453a80f70bba 0x356c02d87be94eb)) (q (w 0x82c0b64c858a4a 0x34b20b6c1cd1906 0x184c15a816d040a 0x16ec2e1813d09a2) (w 0x14941618983190a 0xa020b6c18d0866 0x355615e825b1032 0x12542a988e90c25))) (q (q (w 0xcbc69688130cae 0x63406a8d550626 0x5b407b877114ea 0x5b604d887d14ea) (w 0xaf243ec4811611 0x96c48c88e992e2 0x2c260c68a758502 0x2c226aac22b03dd)) (q (w 0x5b604d816d05da 0x1d7c6a38c351a59 0x170c15a882d0e36 0x21e46af8c8501aa) (w 0x1f9c3af85250586 0x26c0c6843302da 0x356e62e87a082db 0x5b604d816d0f46)))) (q (q (q (w 0x1f04335814f0f5d 0xf9c1f48469071e 0x316c26184c11472 0x1f063da87330f26) (w 0x30bc240848919ed 0x17ac63a8a1b0af2 0x31d63dd85dd0ea6 0x122430685510f69)) (q (w 0x17746d28c751b6a 0x368c3084c758f76 0xf9c23482550b56 0x261426184c10e2a) (w 0x1f041424d5f8a4a 0x1ed46af82ed0f26 0x36406e8c75092a 0x192c3da47c181ee))) (q (q (w 0x5b43db87ad0f82 0x19345fc416d8136 0x4c60c681308f83 0x2c243e088190f45) (w 0x1eda3e0c7c10f46 0x5b43e08b0988a6 0x122469a416d8136 0x4c09847c18902)) (q (w 0x2db263acdc71c26 0x4fc19f80fd0476 0x12c44944b6d850a 0x29d617d8a749abf) (w 0x17246d1c43308a9 0x13440b089649bc7 0x5b66f1816c9bcb 0x158c28b882712f9))))))) (q (q (q (q (q (q (w 0x16bc40f861f0626 0x31d24bec4951c1a 0x1efc11a89a9090a 0x18447098dfb0a26) (w 0x1d0263ac485031a 0x2db41768c750c9e 0x29d421980f701aa 0x4f46174b6d831a)) (q (w 0xd0c3df4c758b76 0x1fbc5b64dfd868e 0x37e4200871296db 0x1d3c0c68dab1116) (w 0x2db43d089190c9e 0x520b6c16d0136 0x148c3a0488b86e6 0x246604d818d14ea))) (q (q (w 0x2db617882ff0d4d 0x26c29189190f41 0xd3c42b416d82da 0xd6a42bc14f13e6) (w 0x148c3da49198762 0x38362448db493e7 0x954251877319ed 0x4a43da8cf91ad6)) (q (w 0x33e62428df90e2a 0x37ba70dc02509c5 0x37be2ee86430956 0xcf267cc9f319f1) (w 0x316c48f423f847e 0x247e07e84950986 0x2d8c5d58e0d18e9 0x1ed43208e0910c6)))) (q (q (q (w 0x1eb448f87bb0bba 0x5b44f9875319f2 0x9bc15e409b8136 0x97c140416d864e) (w 0x14642e182b4923f 0x207c1ae85630626 0x27ce21f844310aa 0x207c2b189b30879)) (q (w 0x32f465d49b38c4a 0x1b5406f8c550ac6 0x31d629186d581be 0x26a65ec4851bdd) (w 0xb44341409b9ace 0x223c10e853903f6 0x88c64a82a91876 0x2152168c0df04ba))) (q (q (w 0x30564838c151bae 0xcfa67ccd8110a9 0xbe41428d8183e6 0x125406f8c149baf) (w 0x38260c68732982b 0x16240e78c9f0a2d 0x148c2658d510b36 0x4c69487728b13)) (q (w 0x10c42b78961164e 0x17842ef85130a2a 0x148c24285bb0b7a 0x1c3406a882c8b37) (w 0x1ccc39681291b56 0x38e62de88e09c1b 0x35442c48d7912c1 0x383429184cb1a9a))))) (q (q (q (q (w 0x166c308860d041e 0x10cc4b685231c12 0x121424680c90182 0x544b0458989aa) (w 0x1ccc4d08d4a9a9b 0xf746a64d4b8c22 0x2641a985150a26 0x16f42f085df0862)) (q (w 0x25346a5851f09a2 0x1cec268851f129b 0x1cea6a5c4850c2e 0x3042198d4b1b4e) (w 0x1624242809b0192 0x26c06487390136 0x17445878cc48b13 0x3312587c5bb0b7e))) (q (q (w 0xc3c2c085c104de 0x83c4d083910772 0x2c3c308860d0f8e 0x174461743b98c2e) (w 0xee4189832b0c46 0xee6399872d031a 0x2b462e88ad1161d 0x32406084d50771)) (q (w 0x32439d43b9890a 0x1214268894c961f 0x10cc30b80c90a3e 0x26c06083b9161e) (w 0x35467c84428773 0x2b4430685531b56 0x148c70487330e5a 0x26c06484850772)))) (q (q (q (w 0x162404d80c90e72 0x16260948ba88773 0x1d40d782450e1a 0x2536397873b028e) (w 0x324246896d183e 0x6ba5d4c4850136 0x641a041b18362 0xd641a983a1002a)) (q (w 0x1544568860c998b 0x128c4b78d3502de 0x1cbc4a680750952 0x121460f87330e76) (w 0x641a28430929b 0xe8400a800f164e 0x2ea44a6896c95a3 0xee439c809b0192))) (q (q (w 0x25f21dcc09b0192 0x12ec6d1494d831a 0x25321dcc3b912fb 0xd2c6c34b278a46) (w 0x37f25d4c387070a 0xf3456a4cf981ce 0x2b562218855140a 0xd0269ac96d0135)) (q (w 0x51c4a94d4b86b2 0x34d432787389a9b 0xee61dc809b0192 0x314c440831d18c9) (w 0x31961f48b9b081a 0x32c24a84c318b6 0x12546324d35818a 0x26c69a83b898cb)))))) (q (q (q (q (q (w 0x32be32f8cae8773 0x1e8269ac6b906a1 0xfc0e74d798772 0x4c439a80610b82) (w 0x35407680e701f6 0x83c19f8dab0476 0x166c6e38a8705da 0x1d3c0c68da70a46)) (q (w 0xe941c1459b890a 0x70c21d838f1b0f 0x126c03a8ba901f6 0x154c5434da78932) (w 0x259c06a83d3194e 0x1dec60f879b1b4e 0x31c6bc859b059a 0x30421987310186))) (q (q (w 0xee424287930136 0x38ec2a9860c8b37 0x260406a846907a6 0x2c9c166877b12ce) (w 0x166c3cc87930f42 0x374032459b8772 0x26fc0f8869480cb 0x35406e810d07a6)) (q (w 0xb343bd89671302 0x336c3c9809b164e 0x1cc41dc859b1af2 0x89440f410d8772) (w 0xee656a8855087e 0x1a7a1e9c31b18e9 0x15a403a86fd1972 0x146c13181710f36)))) (q (q (q (w 0xa9c1558c550936 0xf4c3bd885d0daa 0x13ec5f3831b0f42 0x1ce2086c10d01be) (w 0x2a321e9c733129a 0xf4a2cdc5251306 0x149404d80c908a6 0x114c32343d3821a)) (q (w 0x130a323c10d0136 0x207e24a833318ca 0x1cbc03a80cb018a 0xf4c04d86470192) (w 0xd2448a43d397ce 0x215618b8ae88c8f 0x1d440f49838672 0x260e4c1833e903f))) (q (q (w 0x1e4c5ca881f0ef5 0x31c06187a10c96 0x43422987990e62 0x148460a83d30136) (w 0x43422987990f42 0x1fbc3bc410d87a6 0x1cb465e873887a7 0x283c1c1481f8e8e)) (q (w 0x324086881e95ab 0x4343a3481f8136 0x3312632c09b0192 0x97446b4c758af2) (w 0x207e4be881e91af 0x15e44bec4b9189d 0x38443e08c2e994f 0x329c4b6852110c6))))) (q (q (q (q (w 0x18fc2ee80c91b4a 0x207c04d810d18ca 0x207e24489288137 0x2d8c61784b10972) (w 0x1d3c32088631756 0x120440f4b638bba 0x1e9c5b187a0903f 0xc3a086c10d0136)) (q (w 0x103421f4b6385c2 0x130c51c8aa098cb 0x16dc13f4aa198b6 0x1834137890a99b7) (w 0x242e6fd82bd0c22 0x283a071c0e3149d 0x283e3a8877f0182 0x2dc2527c6a915c1))) (q (q (w 0xbec44d4d798a96 0x38260648d669b4f 0x10f2706c0c90e65 0x382467b4e3b8b66) (w 0x102c2d988e099ef 0x38f61948bb891c3 0x7ba71fc0730e49 0x342c684887d1c7a)) (q (w 0x1dc45b08aef1ada 0x390620b85c69c7b 0x390e09d813d0742 0x1cba16fc2df0b8d) (w 0xd1416f4e459c12 0x64007801503de 0x2ee425884d30742 0x2ef42ee8bbf10c6)))) (q (q (q (w 0xe6c25c8c2a85bf 0x184416f8c2f1c86 0x2d842ee8bfb0f8a 0x149c67742df977a) (w 0x171c12d889b158a 0xd141a0834705f6 0x3c00a87c10716 0x17745dc83a10032)) (q (w 0x30ae16f848116c2 0x9d24bec57312f9 0x33da13ac329065e 0x9d43e08c2b172a) (w 0xd1c1d083450b8e 0x642ee800f002a 0x2d8416f848112fa 0x17741988c2e84eb))) (q (q (w 0xad40b789ea8653 0x1fb46d3873c972b 0x338c2ef8cc49857 0x177c5714ce395c6) (w 0x2e342b78429198a 0x310a677c54b1732 0x33de0bb82a90b6e 0x1d643a5848d1a0d)) (q (w 0x37c57785dd19ee 0x259c6f987868eb3 0x10a427c4cf781be 0x149c4e3828d1a0f) (w 0x369e2ee8bfb0a96 0x37ce09e870f0ecd 0x33da6d3cda71715 0x1d4c5cb47598eb2)))))))) (q (q (q (q (q (q (q (w 0x2bbc2ee84fb13c2 0x254458e87b093c3 0x369c3ac89e11be6 0x285c307475996c2) (w 0x34a4f0c29d0b7e 0xd243b54a178032 0x1dae2de853f0862 0x2a1a58ecd7f0175)) (q (w 0x226c2de85b50ed2 0x1da60a38485141e 0xbb44e1876b0c21 0x12143a880c10ed2) (w 0x1da658780fc8ea3 0x1dae568800f142d 0x248460b88fd1201 0x1e6c3bd85330f3a))) (q (q (w 0x283e3a8876291fb 0x285e21880c119ad 0x10c2568c3e10b4d 0x2f824d6c4f7135a) (w 0x105c242879116c6 0x1ebc65987ec961f 0x1d4423f87f6972f 0x12845d5447f961e)) (q (w 0x11fe2a9847e961f 0x32ce56287510715 0x335e3fb87510f21 0x154423f8cb315b6) (w 0x121441a8cd688ff 0x335c3d3447f88fe 0xd8c3238a16906b 0x1e9c3c888011967)))) (q (q (q (w 0x2b8c2de8c1f17f6 0x12e46844c1f890a 0x33de6e98a4099af 0x12143a58dff0f21) (w 0x369e2428dfe9aff 0x35fe06f89671afd 0x30fc56d8e4319ed 0x33de5b085dd090a)) (q (w 0x121467b87531bfd 0x36444004cf79afe 0x245407d836301aa 0x1214218834900ea) (w 0x24c25481269ba7 0x259c06a8d2d1b9e 0x16f420b80bd150e 0x24e0f38779090a))) (q (q (w 0x374c05ec0c1131d 0x1eec52082690126 0x35fc67b87910ef2 0x259a049c485187e) (w 0x20844004cf781be 0xfd42bb85a10a36 0x16f42188349198a 0x1de4520807514d2)) (q (w 0x135461f85eb108a 0x2b8c2ef854b17f6 0x26dc4f54845890a 0x31da4dbc3630886) (w 0x7ba63bc4810912 0x17846b18d2917d6 0x2fae294854b0b76 0xa140a688571639))))) (q (q (q (q (w 0xb8468481ee963b 0xb8620b84a117c2 0x31406585390ccd 0x1f1417088608943) (w 0x12145b0876b090a 0x128c5b1846685c3 0x105c54386110aa6 0x2002251c4850bbe)) (q (w 0x169c2918563182e 0x1784694876b8ee6 0x29442a883fb150e 0x121417087f70946) (w 0x133c62f82a885c3 0x10c41a484df0b6a 0x30406380c30a72 0x128e06f80f701f6))) (q (q (w 0x3041498d4501f9 0xafc0c2835b0862 0x14fc25187bb036e 0x177c20b8a870c22) (w 0x854242819f072a 0x2d8e3fb87470496 0x29442a883fb0ed5 0x92c6d387f716c6)) (q (w 0x1dae2428c3f1482 0x1f142538deb0c75 0x2d8e24288610ae6 0xc6418a84a10d4d) (w 0x325412c80f701f6 0x37e2250c25d01be 0x1d1c3948d458192 0x1e9c2548d510252)))) (q (q (q (w 0x28125b1c48516c6 0x1abc0e187f908be 0x15ac37e87050dfe 0x2dac421834f0696) (w 0x2004267836309be 0x14fc2918dff0fee 0x92c2bb85a70b52 0xfd41e18a41042a)) (q (w 0x2b6c3bc4a05987e 0x28162428b63140a 0x1cba56dcbeb19c5 0x5dc4934b638192) (w 0x5dc1b1892697d7 0x35462068c7899c7 0x27242468ce90ff5 0x128c205865d087e))) (q (q (w 0x121421987f10e82 0x85406f8c030a7e 0xafc4f74ce9917e 0x26541898d209b4f) (w 0x18ea690c0df1976 0x373e4d08deb0afe 0x171a6d2cda51481 0x2f42301c2970c06)) (q (w 0x2e1c43288b50b76 0x22d6293854b15c6 0x292a5e8c3a10689 0x32c42b4a4b894e) (w 0x37ae61f8a409ba7 0x74a6f9c48d0885 0x37cc6904e4784aa 0x335c6e44d2181be)))))) (q (q (q (q (q (w 0x26f43334dc99772 0x97c130802b15d2 0x226c3bf82850b6e 0x158c60b477f828e) (w 0x1e4470e889a9c93 0x16dc1914e1d84ba 0x9340174e4b955a 0x8545b64e4d83be)) (q (w 0x1b2461f8a4118f6 0x316c1f4846908da 0x31ea520c4c30982 0x11cc2624e4f96da) (w 0x8f419e4e5187da 0x2a6654c8e4e9ca7 0xcfa727c3171601 0x29fc3994e5596da))) (q (q (w 0x133c5184a7f8e8e 0x2aac13d8a929caf 0x32e213dc33f1c46 0x38840cc4aab80da) (w 0x2ba472a4199937e 0x395403281989cab 0x68446641998cea 0xcfc19c83170c3a)) (q (w 0x68c4f441a1899e 0x3dc07e8a930876 0x2db430a89bf0a7e 0x126c0eb81a105da) (w 0x394a0d0c1990932 0x8340174e53863a 0x5bc6fd402f8146 0x39561b189148147)))) (q (q (q (w 0x27fe4ff82930861 0x395272cc24d03dd 0x351c15e4e5b8692 0x3976189831b0f5a) (w 0x331400c834719a5 0x12242408015001e 0x2d065a0874e99a7 0x43a72fca670679)) (q (w 0x7e06380fd003e 0x11ea730c4bb1bc5 0x1b40e1447b8dca 0x28960368a248dcb) (w 0x3932731c06d12d1 0x12540b54e4d811a 0xbfc120833e82d7 0x399e1d784c49ccb))) (q (q (w 0x15a630f82250ad1 0x110a734c65b0d71 0x205c1b185b31a1e 0x39b623684c09cd7) (w 0x9a461e4e6f891e 0x39c600a8344987b 0x103434c8cc70d99 0x39ce40b8e6b0b5e)) (q (w 0xee2533ca6716d9 0x34c43dd4e75803a 0x38607087889a63 0x27ac357822116fd) (w 0x8ec2d54789982e 0xe04012835096ff 0xd8c6904e77870a 0x32c062866a9cf3))))) (q (q (q (q (w 0xc345c288be9cf7 0x14025c2c269057e 0x2e9a21ac5b3086a 0x53c70d4e7d8ac6) (w 0x25a4333414f92d2 0x39ce62d8e729c37 0x39fe21a8bfd0a09 0x21da740c0cf0de5)) (q (w 0x2a4c26f813f0692 0x21de26786130a7e 0x350a707c0e71c1d 0x12044944e839a5a) (w 0xed41d884f09d0b 0xf6445c43b58806 0x271c669860b0ae6 0x17740af8d3f17f6))) (q (q (w 0x20a42e3460b8c82 0x17746e0830b04d6 0x37ac1258e349053 0x29d60648a7499a7) (w 0x21d468dcd431a35 0xafc61f8deb1a5a 0x62c46d8e029c6b 0x236e0db82bf030a)) (q (w 0x3a1e3d380c9167d 0x170c70281b30579 0x86412f8cac9d13 0xce41408dd7050a) (w 0x32b617d80c9067e 0x32b46d6cdad01f9 0x1e62656c2fb0192 0x1e0c3d687df1176)))) (q (q (q (w 0x38743fb48bb8fc2 0x1e74588879a9c3b 0x3872745c77b0f26 0xd8c06f8d2117ca) (w 0x2e5a5f2c7870efa 0x193c7458be50ea2 0x330a45dce611176 0x1e1c3be8b9786c6)) (q (w 0x1ccc0d087ae97cb 0x24c5f285370f62 0x17241658a1d05da 0x22ec6f1864f090a) (w 0x12143278deb042a 0x1d9a0d0c8bb1bc6 0x1d2c3b187531622 0x35ac66241a18342))) (q (q (w 0x2c4617685369177 0x2f962a5864f1386 0x1df43d88cb30f25 0x16f43278c1f17ca) (w 0x12140d0854b150e 0x39543d84be59bc6 0x27fc1a485370efa 0xbb42de8be5108a)) (q (w 0x121432789c3150e 0x6860d0854b1bc6 0xfcc1a8824519b9 0x1abc36686d70d76) (w 0x1b5e1c18385074a 0x21525f2c49b0932 0x3f419c833f137e 0x26fc710866690ab))))))) (q (q (q (q (q (q (w 0xce419f831715d2 0x21dc09f8e389967 0x21de26785c914d6 0x1dec1768b631639) (w 0x1e1460b89eb0442 0x154c2df8df496c7 0x5bc5b189c30c22 0x1d2c3c3878513d6)) (q (w 0x1724166864f090a 0x1b5a5b1cde30342 0x205c2d9840d16fa 0xd8c03a890117ca) (w 0x193c730875108fe 0x29dc18b8a1888ff 0x245411d834f066e 0x1d45b589e91972))) (q (q (w 0x11fc490879b11fa 0xa7c73085c90bd6 0x378c0d08b630c9e 0x1d443f6447f85da) (w 0x7a236bc64f0f3a 0x1d41fa8dd117ca 0x1d445078ac506c6 0x37d20f4c64f1cc2)) (q (w 0x1d3c47e81ef0452 0x17842ef883503d2 0x18442a885530b7e 0x1b5c23f89c310c2) (w 0x193c242853316c6 0x378c0d085c9059a 0x1cc094871083d3 0xd2466283831ad6)))) (q (q (q (w 0x1e1c3bd8363142e 0x35bc2ef85bd0c9e 0x81c4d6447f890a 0x328442a873c840f) (w 0xd2436bce5b00ea 0x16ec2de847f040e 0x2fdc6b78c1f05da 0x193c24281e90a96)) (q (w 0x35f438841e99bc6 0x81e2d489b907ce 0xbb46fc80c110ed 0x8ec126833f0e22) (w 0x27ac2b1816f040e 0x1e146f58363182e 0x193c242874b0f0e 0x14cc6f181a103d2))) (q (q (w 0x19ac40142078b92 0x32e41a78b7d1432 0xe9426781d713d6 0xd4406e8e6888ff) (w 0x11fc39d8a2501f6 0x2dac72a8901074a 0x245223fc36300ea 0x10ec0e18ba91a2a)) (q (w 0x3ec055849b0932 0x289410a898f0332 0x1fb439e8deb00ea 0x81c049847f0ece) (w 0x378c0f4864f090a 0x15dc11485a68333 0x2e3c6f58d2d1bf6 0xfd436b8c3f0e96))))) (q (q (q (q (w 0x27fc1a48359198a 0x211417685bd0bbe 0x6642a58bf71ade 0x193c24281a103d2) (w 0x32439e41999bc6 0x199c381856a8343 0x27ac1a78b7d02e6 0x334426781d7182e)) (q (w 0x338c5b58e551202 0x39843c5836308fe 0x70c35f41e98332 0x81e51280fb06a2) (w 0x24041d2847f8e82 0xd8c3c580751caa 0x7a60cc81e909aa 0x1fea36bc9bf16d9))) (q (q (w 0x30a20ccc19903d2 0xaf20f4c6430652 0x2484690470381da 0x305c30e88229007) (w 0x1a5c130865e906b 0x1ecc30d817f0b72 0x193c502876a8c37 0x1f1c1c88dce8ed7)) (q (w 0x190c43087c50956 0x31c23e3c4850bba 0x2a7419b81f3005a 0x218429f82ed1526) (w 0x390a422c4851806 0x21de3bc85dd16c2 0x133c1b18d0f1069 0xdac2d8832291fb)))) (q (q (q (w 0xc5c4d288430c3e 0x392c21e4323863a 0x30224d6c4ff0886 0xdac30d8c730196) (w 0x18744d28843086a 0x186e18e8317099e 0x21d643a80cf1c05 0x6dc6a18d470e16)) (q (w 0x31824dcc75f057e 0x159c12c8aad01b2 0x189433a894f111a 0x3522446c94f196a) (w 0x1d7c4dc8a0f8656 0x2dac6e98b7a9373 0x1e9a50bc25d04b2 0x39e43bc48039006))) (q (q (w 0xc5450b88030ed6 0x1ecc0cc8de30c9e 0xf4c3a94803899e 0x281413b82e087a7) (w 0x1dac1704a178c9e 0x193c502880307a6 0xb862ce81991bc6 0x21dc3b58a1714ed)) (q (w 0x281473085eb05c2 0xb860cc8de30c9e 0x1d8c3b58a170f35 0xb860cc8de305c2) (w 0x20c420782591b41 0xeb413d4259887e 0x345c0a684e31526 0x10e433385b90d2a)))))) (q (q (q (q (q (w 0x14141b5825901b2 0x2e5c1918619135a 0x53c18e8317099e 0x5362678b970c36) (w 0x1cc6fc8c6301f5 0x16e421b80f684b3 0x23342e8827904fa 0x2a4417682ef0c22)) (q (w 0x1264267833d0672 0x193c242888d0936 0x201213cc5eb029a 0x2dac41a88fd155a) (w 0x9f60378b0484f7 0x9ee0cf836304f6 0x964191c02b0705 0x1c4c12cc0731bf2))) (q (q (w 0x27ac2b3848d0b12 0x133c4908c1703da 0x322409f88cc886f 0xcf419c82ed05e2) (w 0x162412c870d0e2a 0x159c2b2848d0932 0xd8c60b81ed13d6 0x9ec2678485086e)) (q (w 0xb845cb819f04f2 0x52a12cc1991bc6 0x205c73580dd0b6e 0x90a0a5cb6b1046) (w 0x1c7406e8c7305f2 0x18742c489950a0e 0x2e5c1b1814b091a 0x38d20a5c31d062e)))) (q (q (q (w 0x1cea13cc763036e 0x9e43cd814b1776 0xb845cb82590f5e 0x67c6f184850c9e) (w 0x103c243414b8332 0xd8c5b5886e84b3 0xb8673087e484f3 0x1e8421bcce910c1)) (q (w 0x1284242876f101e 0x52c0cc82e1033e 0x9dc0a587c6890f 0x167626782788943) (w 0xdac220883b0e8d 0x53c2ce436b81ba 0x133c0cf84a106d6 0x6640a582e1090e))) (q (q (w 0x1ed45c287a0829f 0xdae1e9848510c2 0x350c70788750de5 0x1eec3d382bf036e) (w 0x121c1e9814f06d6 0x52c0cc82e10626 0x28dc3cf884486d7 0x2aec43043d3901e)) (q (w 0x3a0c3794487890a 0x322406781570943 0x6dc19c82ed181e 0x1de43dd87a7057e) (w 0xdac0a783d3090e 0x52c0cc819f05c2 0x1d020a7c14b0fe2 0x17ac0cf814d1776))))) (q (q (q (q (w 0x9ee5cb827a829b 0x33c0ab8e830df5 0xce41768c0f1912 0x1ed43d082bf036e) (w 0x53413d82e18ede 0x32b439d414d972e 0x53c0cc814d033e 0x346c15d427b8296)) (q (w 0x2c5c0db88db141e 0x1d8c3d7827b0f36 0x52c0a78b97029a 0x35ba0a5c199033e) (w 0x53669f848515b6 0x53e4ca82a30a0d 0x1ce20a6c64f0299 0x398426a819f195a))) (q (q (w 0x1e6430587e484f7 0x1eb21b5ce6104f6 0x1fac5cb83d39372 0x398413d879906d6) (w 0x155c2538e1484f7 0x203c601864319aa 0x1bc1c1436b890a 0x32b43a0434d869a)) (q (w 0x9ec0a684d5033e 0x197a243c1990296 0x127462086eb069a 0x2654221840d07a2) (w 0xd8c06f879f0cba 0x26fc4b5434d96d6 0x127634b869b0cbe 0x534730834d06d5)))) (q (q (q (w 0x350c37d436b84f6 0x6dc15f8c11019e 0xb843da87a10626 0x534243836b172e) (w 0x52e0cc814b04f6 0x6640cf81a105a1 0x1fbc3d841a18296 0x52c3f088010342)) (q (w 0x7a425141a19cc2 0x369c45f87b1042a 0x14fc0d0879d0e7a 0x2004601864310c2) (w 0x12143b38199033e 0x52c3f68e610fc2 0xc7406e8e228343 0x2eec06482fb12fe))) (q (q (w 0x52c0d087ed0e7a 0x1004094812e8343 0x20b407d871f00c2 0x12143b3864f1bd6) (w 0x3a0c384412f8ff6 0x380c64480cf02ae 0x6dc15f8749117e 0x1d9c06a80df0f62)) (q (w 0x6640d0879d025e 0x4be730814b0fc2 0x664097814d0ff5 0x4be730814b0fc2) (w 0x3dc54c8a97137d 0x6663c180df0e72 0x1b520d0c10d025d 0x35fc6f141b78636))))))))) (q (q (q (q (q (q (q (q (w 0xb2c50e82ed0a6e 0x193c24285c9053e 0x24a0f4c1a11bc6 0x3ea049cde30c9e) (w 0xbb413dc85501ba 0x1ccc50e82d180ea 0xdae2e482cb0efa 0x244b083f5121d)) (q (w 0x2a1c2e082ed16d2 0x37745768dc70a2e 0x15c432784850866 0x48411c44878326) (w 0x4860c98d910656 0xc4c15e81190471 0x48426544a38672 0x16542cb82ed0946))) (q (q (w 0x15c43278a870c22 0x8ec11c41218326 0x64c1958091067e 0x10c458d8a6b05da) (w 0x121c09085bb0b7a 0x17242198deb0ae2 0xdac134812f187e 0x121432781e90126)) (q (w 0x29aa048c1a11bc6 0x4dc3a5872d05a2 0x6842e480930122 0x4865c78d908123) (w 0x8e6134828f1375 0x154428c888b0685 0x184430a8e130bbe 0x37ac2b881930472)))) (q (q (q (w 0x7a4049836b1c32 0x24406080cf01a2 0x684242812f0c9e 0x32f43c840919bc6) (w 0x7a66f787468127 0x31c54b866718f5 0x24c0f480f70186 0x21844074093890a)) (q (w 0x121404982ed03d3 0x37c0db80939a3e 0x684097829f0596 0x172404885351bc6) (w 0x1e44321884a8473 0x30c2147c74b0efa 0x263c07d80d51b22 0x9a40f482d180ea))) (q (q (w 0x8e414780910f6a 0x4bc6f184850342 0x26fc4b5866683d3 0x1d413d87408473) (w 0x26f44df428f85da 0x9ec470898f16da 0x6bc10b87f10e82 0x29ac09f80750356)) (q (w 0x17240f4878b051e 0x2446f181a1090a 0x7a40608e2a83d3 0x65438140918122) (w 0xa3e72986a283d3 0xdae0f581e71bd5 0x2442918e110ed5 0x121e6f181a1025e))))) (q (q (q (q (w 0x21fc64f828d039d 0x34a42b883f50a2e 0x2642918deb19a6 0x128e3278c3f06d6) (w 0x4c09e81310ea5 0x15c470985128997 0x6dc2658deb0946 0x30fc243836b0132)) (q (w 0x4bc21985230c9e 0x2440d08de3090a 0x1dbc21b880e890f 0x67c0d08de3090a) (w 0x2b8221bc4870122 0x13411081810d3a 0x32ec1558c550936 0x37c21b831b10ba))) (q (q (w 0x2440cf812f09f6 0x128e15f8caa886f 0xafc2518d1f1a59 0xc3418580990f6a) (w 0x14d460787b48a6b 0x2440d0812f086e 0x6342514437890e 0x359c17083130f6a)) (q (w 0x4bc24384370182 0x24604881a104ee 0x16fc2e28a590c25 0x254c45f86d285c3) (w 0x35406e849d1b22 0x17244c780fb0186 0x10de134807509f6 0x1d45ea87ad0e72)))) (q (q (q (w 0x1e0c0d0875f025e 0x39843c180bd1cc2 0x1fac0db83d2890f 0x57c69284f31052) (w 0x147c6b181a11af6 0x1344730875f090e 0xa5a1e9c12f0122 0x24a170ca6b05c2)) (q (w 0x37346b240938a6e 0x121e268851b0a96 0xa7c16580df0125 0xf4c0d0812f0b92) (w 0x24c32784868127 0x24409782ed117e 0xb2c17083d30342 0x68424285c9053e))) (q (q (w 0x1eea049c09107a6 0x4bc3998cbd04f6 0x9a4168427b85da 0x1e2c13dc07504f6) (w 0x24c0978091090e 0xb461e981a1117e 0x482170c1651999 0x9ec090c77d04d2)) (q (w 0xb44327860705c2 0xf4c0d084d1117e 0x9ee049812f0122 0x2e3c4658acd0689) (w 0x7bc2f0832511ce 0x13443be812104d2 0x1d02090c12f0122 0x59409087b5086e)))))) (q (q (q (q (q (w 0x9ec5fb8a6b02c6 0x68424285c90126 0x24e097809107a6 0x24c13dc0c11acd) (w 0xc344c7812085a3 0x4860d080d10182 0xb440908bf71c55 0xf4c24280930182)) (q (w 0x311c19f40938122 0x8e417689530d22 0x37406f829b093a 0x289407d80c10186) (w 0x1d2c03a872d131e 0x13ec049813b026e 0x2440d0827709aa 0x8b40e74093825e))) (q (q (w 0x2640f789cb104e 0x147c0db880e8243 0x4841a042d18f6a 0xb42090c26d04d6) (w 0x53427988291822 0x6840af8d2507a6 0x1344049851f1ac6 0x171a168c12f0122)) (q (w 0x349409084f30c02 0x134428f8d6302be 0x34ac13d87b48243 0x53416884270242) (w 0x68428f8d251bca 0x4bc04883d30126 0x17745258e428243 0x48426581b70ef2)))) (q (q (q (w 0x57c492851f0866 0xf4c04981a109a2 0x3752048c12f0122 0x486048809396c2) (w 0x391412e8ce31855 0x1e74671877a825f 0x9d43c5412f825e 0x1eda0d0c0910f1a)) (q (w 0x48613a80910242 0x263a13ac0911015 0x4840d082d192da 0x243439c4121825e) (w 0xc963c180750343 0x91c1e9c6650d55 0x22447398790886f 0x229a243c4330f0e))) (q (q (w 0xfa41f689911aa2 0x32c06283630986 0x128e4f58179131e 0x1b34265c3ed0709) (w 0x128c249848f0cc2 0x27ac06280cb02f2 0x1da403a8363131e 0x1a6c6a644a380ea)) (q (w 0x32c1dc80dd0cce 0x263c24a8075018a 0x121c25187ed1002 0x4860978121064a) (w 0x1d4097c90d0e85 0x244325878d064b 0x199c65c8694890f 0x125406280cb03da))))) (q (q (q (q (w 0x27ac0bc880f131e 0x18fc3c587f100ea 0x48404884871016 0x1ff432587fa890f) (w 0x121e0908091090e 0x121c3f3864b1c5d 0x3a12090c0910242 0x192c5b082df12fa)) (q (w 0x70c736838e85bf 0x1cc4243c0fd018e 0x130c07d83e907da 0x1e8c16f87a7092a) (w 0x1e843bd80750122 0x1e32090c1210f32 0x128e04882df88a6 0x193c04887510fe5))) (q (q (w 0x128e09084a308a6 0x484251845304e9 0x128c22987a28947 0x38f2090c0910242) (w 0x9a44db44a38122 0xfb424380fa8a6b 0x1edc6d784c307d2 0x1e343a1807517d6)) (q (w 0x16561b180910fce 0x14d22cbc7590f21 0x1254483877d0582 0xd8c3c187850b2e) (w 0x37ac47789e28a6b 0x10ac21086028b3b 0x108616082690b3a 0x1d43ac87bb0ef2)))) (q (q (q (w 0x1cca300c36317d6 0xfa407d8beb090e 0xd8c24a84c307da 0x10ac472460380ea) (w 0x180c16082130b3a 0x134c30080fb01aa 0x1eb2109c0750242 0x134c109875f0842)) (q (w 0x14d41b18beb00ea 0x10d2109c1210b2a 0x12346278c430ac6 0x2fac3da44218886) (w 0x14c413a88f30f16 0x84e1b181210426 0xfa41f684870e85 0x125403a80fb0986))) (q (q (w 0x1f9c21ac78d1026 0x244109864b0c82 0x3712243c2750427 0xd8c5f587b5092a) (w 0x14c44db87f08a63 0x2fac3da82c104d2 0x121c3c587e506c6 0xee2109c1210426)) (q (w 0x30406388e501aa 0x2544400849501fa 0x1d9c5ea87b10582 0x1ff403a873d0fc2) (w 0x84c09087870122 0x24041f38dd08427 0x30fc1b580fb01aa 0xd8c03a82690ee2))))))) (q (q (q (q (q (q (w 0x121467187b70122 0x1e3409085330426 0x24440580910ffa 0x202a090c21308a6) (w 0x484326836b8c9e 0x35b2090c0910426 0x2442ee8bab16c2 0x97440c827e8427)) (q (w 0xd944a943b98122 0x336c453837d028e 0x51c2618aa10d32 0x13ec3a182fb092a) (w 0x1fcc3d181470772 0x48410988130122 0x2902109c0910f1a 0x2443a18771092a))) (q (q (w 0x36444578dea8773 0x9a403a80fb01aa 0x204c24a83b90f6e 0x2443c687710946) (w 0x1f9c13a81210426 0x2db419c42138122 0x28e436486951ca6 0xee643883e907da)) (q (w 0x24421a44879cca 0x1f9c10982750c82 0x121c39942138122 0x121e4b380df086b) (w 0x192c290810d11e6 0x128c60a877c8947 0x484290810d11e6 0x33dc3d644a38c96)))) (q (q (q (w 0x43447984a30f06 0x84c32581210a42 0x165c67b87ba8947 0x43447984a30eb2) (w 0x484109864b0a42 0x371467b87b48947 0x329c71b4531821a 0x14cc3e28da48a67)) (q (w 0x434298874b0f22 0x14c609084a30426 0x1e2a299c10d0241 0x10ac4f04535890e) (w 0x165650e8b210912 0x1dbc2cbc9bb117d 0x4842ca853504d2 0x167416085348b3b))) (q (q (w 0x84c25185310a66 0x9a42cb85948a63 0x1d45ea87ad0582 0x14c43c1875f021a) (w 0x14c625181210426 0x2e42299c4a30fc9 0x3540c988c312ce 0x9a415b8777056a)) (q (w 0x203a29ac10d0582 0xc6c3be4487890e 0x14d424385958f22 0x1d02243c1210626) (w 0x24f419e82410772 0x18fc2f584870f16 0x84c29884a30a66 0x9d41dcc4530427))))) (q (q (q (q (w 0x9a44778d90890f 0x33dc3db44a380ea 0x37ac3c684a30a63 0x43404884850ee2) (w 0x121c10983b90242 0x484048836a8243 0x188a090c2130772 0x15fa1b5c5db063e)) (q (w 0x1134119850f07ba 0x18e431d85bd1bf6 0x128e15f81cc890f 0x14941618d8d0b9d) (w 0x14d606889dc8a67 0x13ac10585850ab9 0x27bc4a38b390812 0x15bc4fa420b91e6))) (q (q (w 0x16163258cee8abb 0x5d22cbc0cb0cc1 0xeb42a3417582e2 0x2df41e38e3a8b3b) (w 0x11244d389608c03 0x144c28a82b90ade 0x5d450f82a88c07 0x181e12e80c50196)) (q (w 0x182e07d8b450709 0x10c037825d1901 0x186607b80fd0502 0x186e09d813d0b8d) (w 0x1d6a369c05d0579 0x32439b46eb8122 0x25bc10b81ae8e07 0x18820d7c14700ea)))) (q (q (q (w 0xf742d3471d8e42 0x146409c88c88e3f 0x252407e474989a2 0x15e41b785108ea3) (w 0x3cc07583408eb3 0x3ec01080f68ec7 0x1da61208b528ecf 0x1dae1348d590579)) (q (w 0x1e7e5368a890d45 0x185430985dd0cad 0x134428e85108f8f 0x333c02e82089007) (w 0x20661828dec900b 0x20a60b289d112c9 0x309c418c1030621 0x20ee235838e906b))) (q (q (w 0x3ec02280470a09 0x19fc19e4845955a 0x98c0228c609097 0xa9c155876701f6) (w 0x6a42aca371096 0x194c2d5485d88ea 0x13d2430c5231706 0x8d4633486f8a3a)) (q (w 0x1d560ef81930eaa 0x21c64ca8a290885 0x3f406a80c10b25 0x944696487581f6) (w 0x360a43fcc8310ef 0x1c3c0488b8a66 0x4e409e8514911b 0x232604887969187)))))) (q (q (q (q (q (w 0x6a246dc52717e1 0x50e0a18a9303f2 0x186a47ec31b0c41 0x18fc6f0490f882a) (w 0x25ae2ee890e92a3 0x4f409c80130259 0x25b6181801a825b 0x2c0a1d3c3ab074d)) (q (w 0xc6c62a49a783ea 0x26de2f18e42935b 0x26e609e813709e5 0xe824cbcb7d132d) (w 0x174430d49dd896a 0x27862ab84f68c37 0x271e2ee8641138d 0x4f409b854b09ed))) (q (q (w 0x27be1e58680827b 0x5f60be83670a0d 0x20824eec4af13b9 0xf5c1bc48218692) (w 0x19642ee863c93eb 0x25ac3804a058c76 0x285e1888b40941f 0x5c18d8aa70e0d)) (q (w 0x4e4009800d0276 0xe544db4a1d8626 0xc7c56c49b78736 0x28a62358b50863f) (w 0x1cb2520c31311e9 0x78450b4a4b8606 0x37c43841e183d6 0x285e0788bf283d7)))) (q (q (q (w 0x199c20684991c4d 0x32c06480c508f2 0x8cc2c046dd8dba 0x10c252cc5150a22) (w 0x29de23484751692 0x11a400d83071145 0x228e25d834c860f 0x5bc19788ef0579)) (q (w 0x2b362348bb0958b 0x178c2f28e070a21 0x2eac2b685230b76 0x119400c4ad98c92) (w 0x2b6e268836f0b8e 0x2b8607d8ccb01f9 0x29ac27a851b17d1 0x30441ac816505c2))) (q (q (w 0x231427b4b0589a2 0x105c6cd48c5851a 0xa3443e84310b7a 0xb9a58bc10d0522) (w 0x2c5a58dcc270832 0x7bc3a4857d198a 0x2c863b885e10bbe 0x183c2bc84850cad)) (q (w 0x13b42758b170c26 0x65428c85150a36 0x134459088cb0f92 0xb2c146816302ca) (w 0x34b43b5460f82be 0x1f240ca86578ee2 0x178c720476b82ca 0x2c86062865e962f))))) (q (q (q (q (w 0x133c3d98a910669 0x69c0f98cde866b 0xcfc19c82db119a 0x69e2678003066a) (w 0x1a2c0a881a31659 0x1aa433285d30e0a 0x68e16a80030612 0xb6e26787b316dd)) (q (w 0xc240d185ef09c1 0x69c16a8b7705b6 0x31405685b908c2 0x68e26780fb01ee) (w 0x38820d3cce30f75 0x383c15c43358186 0x2cb62968e468bdf 0x1840398729101e))) (q (q (w 0x37c493816f01f6 0x1f741b187a7058a 0x19c13c4b3988a2 0x383c6c4427980de) (w 0x2ce45a0c7bb0ef2 0x19544ad8e029673 0x1de40e98b2d0492 0x1f7406f8453058a)) (q (w 0x2f543ee4b2d88a2 0x221e03b8886968b 0xaac679807f1c01 0x11d4080811508ea) (w 0x26434282cf0e8e 0x74c330866702de 0x2d14030806700de 0x2e7c44386f30152)))) (q (q (q (w 0x1494407893d04aa 0xbb439487dd01be 0x1fac40982c51ac2 0x1144229815702ba) (w 0x63c596407f9026 0x1fc43586f300ee 0xb146b0815d0e52 0x37c41688130a4a)) (q (w 0x1f7459c88011682 0x1e9c0ae815708a2 0x33dc3ee407f9026 0x1e4440984510d0b) (w 0x3544b38790910f 0xa34149877911ca 0x297a149c8870f76 0x20542e388878ba2))) (q (q (w 0x34b40b1821309a6 0x109437987470eee 0xb044a1829710d6 0xd8c5f587bb04d2) (w 0x114c3f5877909f6 0x84e3c884510fba 0x6544a1cd670f75 0x2cb42f78942965b)) (q (w 0x344148828b0de6 0x11443ee80c1019e 0x17be5ea87ba8517 0x17ba4a1c0750582) (w 0x1f744a1829704d2 0xa2c3c8807508a2 0x1312109c2131002 0x1572145c3ed08e2)))))))) (q (q (q (q (q (q (w 0x2c1c400455d86de 0x250e18187468bdf 0x1d1a596c9bf1531 0xa4c109450d8a1a) (w 0x1fe40987a700fe 0x1d1c06482fb0391 0x84e2a684f08393 0x2cfc3a342938a4e)) (q (w 0x2cfe17e88d89673 0x2d6a5a0c4930885 0x72403f4b4581d2 0x72625a8cc480ff) (w 0x2d46060815f1c2d 0x4fc5a88b390f4d 0x194c2d04b398182 0x2c2a5a8c72907f2))) (q (q (w 0x2a43304b0b80ea 0x31e25a9c06700de 0xfa41f684570152 0x2714379806700de) (w 0xdbc1ba83830702 0xfc1a4844d06ba 0xd245a1838296b7 0x258c1114b43882a)) (q (w 0x5fc22b8d5692c7 0x222428389c5042a 0x9542d2856307ba 0xf9c1f483ed101e) (w 0xd24226835d0702 0x1e9c4b187911002 0x1d4033879102be 0x1ca4277813f1686)))) (q (q (q (w 0xd4c5ad834909ae 0x222620a844f0fd6 0x96c144827f0f4d 0xf9c2d585fd0b8e) (w 0xcfc40784c30476 0x7222fec13f05da 0x10542fe86130bbe 0x13bc274844f0fd6)) (q (w 0x1e420e4c48d0852 0x13a611d825519ce 0x27122fec3e116a1 0x172440785fd095e) (w 0x1fac1a484d709de 0x113c03f88890392 0x16fc05f41c986a6 0x152c2868814817f))) (q (q (w 0x2ce455884690a7e 0x12407d44ef8392 0x3142cb450d80ce 0x1a742868c230446) (w 0x8842b587050dfe 0x11341ae85050a02 0x1e9c260848d152a 0x105409f819f02be)) (q (w 0x58c166459788d2 0x1eec15e82b91a5a 0x1d40d5816f02ee 0x133440085970f22) (w 0x13bc2788ceb0b86 0x2ac42e4813f0ef2 0x113c3f581c91672 0x33920e4c80f00fe))))) (q (q (q (q (w 0xe0c07d802b0156 0xd7403a898f1476 0x1234294844d0f22 0x131426083ed101e) (w 0x1fac26a8415027e 0x13b45588469089e 0x182a276cb390392 0x146c40744ef80ea)) (q (w 0x165c27688008b2f 0x32c43c841c98392 0x5940b087bb0f4e 0x13b606a8b4501e2) (w 0x7222fec0eb14ad 0x235c28a44ed89da 0x57c28f8d310f4e 0x13440e4844901aa))) (q (q (w 0x2d52444c4ed1002 0x3c426885971b7e 0x112427688011112 0x10cc00341c98392) (w 0x13b44c887a689db 0x1faa276c1c90f22 0xb22276c4ed089e 0x143c08b81d3184e)) (q (w 0x13a42d280a1014e 0xe0c030880f0a46 0x165e26b872906ba 0x2226050811d014d) (w 0x7060e0825514b1 0x22240e281b50a29 0x1bcc2cb844d0382 0x133c394880110be)))) (q (q (q (w 0xa7c27184d7099a 0xd2420a85c9027e 0x1d1a0dac7eb007e 0x7163d381c194ea) (w 0x4fc2f7818d1486 0x6d43dd83490fee 0xe441dd83b1168a 0x1fdc227835b16d2)) (q (w 0x17bc3fb41b5807e 0x7240da84ec8b2f 0x88412b41b580fe 0x95e26785051086) (w 0x130c611869d1831 0x28c41bf837b098a 0x3ec0558a2e8bdf 0x21141a785ef01fa))) (q (q (w 0x20042cb84cf1526 0x17f452145ef8fee 0x17bc0c681c502ba 0x67c219813f053e) (w 0x724276844f0fd6 0x17be7438746838b 0x294424483bd10c1 0x1ca4274845715be)) (q (w 0xfc41f6880f093e 0x131426083e707d2 0x1fac21985c908d2 0x1bcc42f872889d3) (w 0x2ac406080cf1bf2 0x7e419f44e989d2 0x117426241ff83fe 0x104407d85b906fe)))))) (q (q (q (q (q (w 0x1b24333826501ae 0x33cc691854884cb 0x7fc13286f70d4e 0x28c4422834b069e) (w 0x165c26782db1526 0x17bc0ae84e91002 0x1fdc22787eb027e 0x1fc0e484ed036a)) (q (w 0x25620dac1c50f76 0x6d434241c580ce 0x9963548c188393 0xf4e123831507a5) (w 0xcfc19c80730cfe 0x57c3fb854301f6 0x4fc2f888d90f4e 0x1e4406f8091102a))) (q (q (w 0x16b40af8a528823 0x4fc46c85f50f4e 0x24440a84111286 0x57c3d344118f22) (w 0x4fc50a8d110fee 0xdec3598c3a88bb 0x32ec51a82ab009a 0x2dac622404d81be)) (q (w 0x1a7c0e286670d2e 0xd3c026831919e6 0xc6429e8d40809b 0x16cc15382a91a3a) (w 0x165c27184fb0b6a 0xc0c02644e98fee 0x20bc1af8c98809b 0x23542fb84410baa)))) (q (q (q (w 0x150c2a084e9009a 0x4fc13b815f0fee 0x104422e8a8901be 0x24440a81c90f22) (w 0x1e9c03f81b50fba 0x1f740488815167e 0x13609f807f036a 0xafc3bc80cf0941)) (q (w 0x1de470788e48393 0x5743d381c9057e 0x91a208c7a702ae 0x199c35680dd00c6) (w 0xce410c86a70d3e 0xa140658441867e 0x104417e826104be 0x24440a813f0f22))) (q (q (w 0x1dfc67344118fba 0x2a0c19c445d85fa 0x13a606c80fa8943 0x339c11e80750942) (w 0x24440a845d009a 0x4fc03f81b50fba 0xc0c03a8ae08943 0x138c4de845d0942)) (q (w 0x205409f85430822 0x1fc0da87dd0122 0x16dc2da804d0f76 0xb5c10e81dc8823) (w 0x6a609f81a9067a 0x199417982d70671 0x24440a85470de2 0x104403f81b50fba))))) (q (q (q (q (w 0xeb41d48af485af 0x1340d4823d05ae 0x8640ee41a983fe 0x97c0ff833f0672) (w 0x1e440af87a705fa 0x205420887f70352 0x1fc0da87dd0122 0x250c2fa41a9809a)) (q (w 0x24440a85b10352 0x6a603f81b50fba 0x1f7404889431029 0xb5e19f807f036a) (w 0x197c2a388e11379 0x1844a944118db6 0x280c2dc80a7099e 0x1bdc2a384d511c2))) (q (q (w 0x3042088697137e 0x19843378081027e 0x103c06180b48103 0x1004032808101b2) (w 0xebc23a87eb0252 0x175c50582d908d2 0x1ca440781dd1512 0x1e441228241144a)) (q (w 0xc0c19c82190476 0x303a040c091102a 0x72470786f3106a 0xafc0ab815d1a86) (w 0xc0c19c83130102 0x2f043d382d70e8e 0x4fc02687bb0352 0x6d43ee8091102a)))) (q (q (q (w 0xf1c340404d80fe 0x39447378b231512 0xd4203fc475098a 0x13444374081874a) (w 0x6a62578cc4816b 0x6d626883771005 0x1e5a0e4c6491535 0x120c49442d7889e)) (q (w 0x37c490887085b3 0x13ec3d2863f0bba 0xddc086879c86ef 0x23ac3c943778f4a) (w 0x248422180d501be 0x207c3e283b9021a 0x1d3c5df8db9091a 0x11443cb87a50c7e))) (q (q (w 0xca63a783288823 0x207c25c8e49189d 0x18fc086879d0652 0x1e6c3d284510f2e) (w 0xcbc3c943298822 0x11441bb87968823 0x207c1978db886ef 0x36e46af445d8c7e)) (w 0x1f142ab8327177e 0xddc3c9845d107e 0x185c3a785c90652 0x194c7a50c7e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(15,32987295203333),(23,62871669742819887916654734),(24,70124486754712069675851909),(28,98967322140813),(38,17047003262),(43,126457663250575),(47,7305658333200229924999),(49,1476534279),(50,5838807047),(52,26391030841351),(56,2751627281),(63,4612122915423086018589),(64,1459221260285812740),(72,16979533911),(73,77380661434360920393834616),(76,1040433780048076967),(77,1139537711398051893),(78,1819487788119498793),(81,1130507972356784167),(82,828762947890700311),(90,1121523316177797284),(93,18135842856281024290144260),(94,1220649),(95,9261211365596405596307),(112,1787976884513071108),(113,391843407506776071),(133,8523726907),(134,139103724535895),(144,139103523110999),(150,127558852722851),(151,136347495342088),(152,70126220951341721758015622),(153,37480131907819716311875612),(154,51682885427238),(158,1139543212245418147),(161,463926289976598566),(162,727939572700690847966047551493),(165,1139537157682946135),(166,1139543212245655721),(167,4058747614811174461495),(168,10773132750418941878276),(169,10773348923201055662084),(170,10773348927599370608644),(179,810742502202318980),(180,1026915284316102788),(181,69825498636367),(182,77075920906969478210011286),(186,17531453724441157293981700),(190,60480052191239),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912193109417990),(203,819750800968704134),(204,1008898681950887991),(205,1035923583082487942),(206,1035927981531652230),(208,123151745196040),(209,255046176974984318072972820499),(211,9371765713852779126825),(212,1031446924644434117),(215,55528894357545),(216,238717171281338376),(218,9187550532977523728510),(219,1044962115666501687),(220,9187550532977523703905),(221,68726725271643),(223,69827377856572),(224,1144014921807151157),(225,224855966539780),(226,450567),(227,55531914666061),(228,77077913376038260135559344),(235,463926292795170823),(238,4648863265240792809516),(240,138550814466100),(242,201764276387884),(244,1040435979809603719),(245,77380661420770396583018551),(246,572013783833829438),(247,102266259734690),(255,892973),(259,30226355566146062412652552),(260,1148550411634647206),(261,633902378470289132129839653026),(265,8892375604550803497156),(271,30239925592079),(273,30240126828564),(283,13221855373),(284,222653050929158),(287,4161134609),(289,4026900497),(299,38084963802046451186876460),(300,6308945939),(306,32946733884750300017180716),(307,14905230450026009223186),(314,139104865878103),(316,3800470679780029956105),(317,9999933495),(318,6778568709),(325,8389402701),(327,1783495275319754793),(329,9187564042126802657476),(336,88255311515560969450618884),(342,16712073302),(343,126457663250599),(360,16106561577),(361,33539064520742),(363,123707138424884),(364,8302030248547540434996),(365,6913040431),(367,123706333397032),(368,1062975421308903557),(371,124258908332187),(372,4026867729),(379,68725651234845),(387,8154118479801356361781),(388,37478951172067865758367772),(399,69826370822199),(401,38484316323845),(402,136347495342121),(403,1148522920622260386),(404,1148554806257745972),(409,6510190600),(410,5838708755),(413,2545884884747113611270),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,567510184340676663),(429,125358017388676),(437,69825297080375),(444,126457663250566),(452,1576329145255452749),(453,981897982156013608),(455,224306412503116),(457,923326993851793540),(459,68726724976693),(460,932334193106534532),(462,1787976885586771972),(463,986377388634980484),(464,119860593524899),(467,6241755206),(474,72544109497576526230200526),(476,1139547610224590935),(487,38387453479846891496267846),(489,19042611021480191014010896),(490,828762948696850452),(497,131957436235919),(507,77379554490089513927573649),(514,712711),(515,131956429430928),(516,1148557009912176828),(520,1148522920419967028),(521,1751949738842415122),(526,968371786755506323),(528,77078356174386844823765014),(538,6715186853315105701929),(539,2140043014223769698320),(544,26296350447140000023855108),(549,14966907031),(573,4575211414528572620828),(575,72539238917547446046629896),(579,633902377990552206066352316566),(590,162179911401478),(591,4649007398023202455628),(593,70124449861227770748911780),(613,53331481903112),(617,15436906723),(619,6510116881),(621,9298127387684947132540),(628,5838626824),(631,999917328869752873),(646,319495),(664,1116992771199787049),(665,9408961000904961892502),(666,1031425481885761669),(667,8523317303),(668,47832446869511),(669,14811038588914363713847305),(686,8892375605650516533455),(687,623994323909329235073576566948),(688,140203706269883),(692,110621398517228527652814911),(703,1080995317645164718),(704,1144046262788145326),(705,1144045712428351662),(706,9335174030110903541857),(708,9335137992517187502225),(713,828762948898046100),(714,1144014372185038888),(717,9187518997881305768086),(718,1639370194458026028),(719,2990405),(736,124809335308436),(756,1144052860663316666),(758,37782953708079925550268453),(768,463918595811434566),(769,596757225156504617730461548710),(771,119988027666791615414214677),(773,999917328869752840),(775,42041865976277186553610580360254390359),(780,47283026960404),(781,14094196859),(787,9482775003198496850098),(788,1157563659545428159),(790,31131795439656287464644612),(803,13221019689),(811,74960153139684088222875768),(813,213856219611140),(814,47834259308599),(816,218254266122244),(817,75868175800576053846638739),(818,213858904293420),(819,222652312633348),(820,3318039),(821,224851335888900),(822,7748447747163028619411),(824,3350799),(825,3252501),(826,8523595835),(827,9408924972110828724393),(828,3350805),(829,110016861820443818581393452),(830,3252503),(832,3320765255823988736044),(833,30829748429675369062522886),(836,3350811),(838,3219749),(839,3252517),(841,3350821),(842,222109872152620),(844,3252519),(846,3350823),(847,216057927548972),(848,14646976032994075500562),(849,217707194990636),(850,213861052039244),(851,222105241501740),(852,224854020571180),(855,216060075294796),(856,220458121805900),(857,1918587496001439842308),(858,5639193238710747512046143391571986),(859,91816603738182),(861,3252549),(862,3318085),(864,68726255132717),(865,3252551),(866,3542180230654153293840),(868,222657145061452),(869,1787978535861379090),(870,217709342736460),(871,1801492083522560018),(872,1837518131762454546),(873,7342659925882862485639),(874,8560329651539981877303),(875,274744867983368198),(876,3318097),(878,1002769818758124531896023425045),(879,828762948495523990),(880,756685010740740136),(881,3542193746400837730332),(882,1842020079101992969),(883,1026900988382969956),(885,139102583545977),(886,1134987379439861884),(889,1143994578694602878),(893,131951194325124),(896,963850593599782998),(897,117653515968533),(899,819735405523927094),(900,1035908187637710950),(901,1008886589873487968),(903,1148554810352263394),(907,657604719426961424),(910,572017632728301606),(911,77380144848943670346965168),(912,67627347927078),(917,8191286718314249896081),(922,810728206269186100),(927,68725986926609),(932,71939609694265668510605484),(934,55531914207237),(936,11275468820),(938,8560329682882506645654),(939,8301967182756507205777),(940,9408884439714182652111),(942,1121526065091354845),(944,8781695141208258961583),(945,7932987261437885997188),(946,138003474841748),(947,180229),(948,8388976681),(949,5030609579221519607340521290350712),(950,1148554810352263352),(953,9335137996365679403184),(955,1121500773102297223),(964,38084963802053049397657676),(970,16911933493),(975,217711691661358),(980,29319771904421380357472300),(985,56631426015279),(990,1117012568181407864),(991,8560329705973257527465),(992,139103053660188),(993,77380144857964065217847501),(995,76473708756679523212951740),(996,1116972980930379896),(997,1148555906038276244),(998,77075810226508334890238102),(1002,279256165937225769),(1009,47831507435527),(1015,140204712927415),(1020,15089900570890291265540),(1026,1148550411634647175),(1027,441403896880578610),(1028,572025878461669447),(1035,56631157776466),(1036,562979093835259945),(1037,855785096552554646),(1038,69827377741886),(1039,1139532215585505332),(1040,108308808261640),(1041,56631157776406),(1042,68725987065933),(1043,1071984270166614182),(1044,8560320675683117465733),(1045,1153061708313116883),(1046,180241),(1048,1135011021490184339),(1049,34088551882774),(1051,32989040255005),(1052,3691421725),(1053,15053106167432971141196),(1054,119859049816219),(1056,9334935305786890158132),(1057,60480052568134),(1058,56631627628551),(1059,9298019301845659697300),(1060,1148557009375428796),(1061,34088551833622),(1062,77380661380308377741394082),(1063,1148519072331514006),(1064,1148519072331612310),(1065,9335137996365948010692),(1066,34088551809046),(1067,55528894136325),(1068,9445881522749269713084),(1069,1148550411231920273),(1070,5387052824449413554269),(1073,1148557009375518910),(1074,9445872508951536042172),(1075,9408924976506190790818),(1076,9408924975959052632247),(1077,103366442524819),(1078,896315842521899142),(1081,8781695141206178586793),(1082,101167352160264),(1083,8892190931674025238690),(1084,1148557009912398008),(1085,1153058409375244457),(1086,1139547059999326328),(1087,4888635176391278101288160643530885),(1088,69825498669118),(1089,9335052421375286984858),(1090,140204712927420),(1091,137997098688541),(1093,75264155630643656852258966),(1094,8412679167448890220630),(1095,32989040254996),(1096,9371909852130196578344),(1097,1450044),(1098,69827377725500),(1099,8523276336),(1100,69822679760934),(1101,454896551270432809),(1102,1017933926403367090),(1103,124259512311986),(1104,562979093835186205),(1105,1013379192303837239),(1106,250093509938992629767251050502),(1107,572010484829143110),(1108,201766424133708),(1109,4095636601008770613294),(1110,13221101638),(1111,14831853662),(1112,8389001245),(1113,69825297047590),(1114,77380587629366377950445736),(1115,1148550411634614455),(1116,1153061709319880926),(1117,626470506108656417142776307872),(1118,76171182117838041390874757),(1119,1139514621721690274),(1120,77682818845547915690410132),(1121,127558852591779),(1122,75868544807525020297797813),(1123,14027382852),(1124,1139528365549494324),(1125,137454121574547),(1126,250093509938992619872183500836),(1127,631416522429119541329473060934),(1128,68725986951197),(1129,68727664902197),(1132,32989040255012),(1133,616566985794377865346520776836),(1134,828762948898160788),(1135,391851654179504150),(1137,463926291520200745),(1139,1126024165750956215),(1140,824256599484973116),(1142,633898146676441616215547707565),(1143,1237000),(1144,9445818464106941382829),(1145,1153058409375260853),(1146,8389115957),(1147,5192928284126082183797983338430668),(1148,1148555905367113890),(1149,8389042224),(1150,69827176546359),(1151,3221561382),(1152,5369282601),(1153,77078356174451172697350306),(1154,30240126844950),(1155,572010484829044791),(1156,8855256880338264842310),(1157,633901772789628503022449770646),(1158,3557007368),(1159,16778977443),(1160,4021845109566949605384),(1161,1017933926738911410),(1162,4698177577),(1163,4686022489958167199788),(1164,125358352932996),(1165,563017029805252677),(1166,68727664844845),(1167,32989308690452),(1168,1035926876180766772),(1169,846777897297813668),(1170,1139536614974398628),(1171,47833453879334),(1172,981897982156111924),(1173,1121496924677243028),(1174,6510313489),(1175,1044961022798503973),(1176,1148542163887808659),(1177,56628540219439),(1178,563009333827764284),(1179,1143993478645817425),(1180,16107503625),(1181,141304358969468),(1182,141303955308668),(1183,1148555359906676919),(1184,1122324),(1186,828761849185280148),(1187,1121499673590669476),(1188,11275468809),(1189,1121500773102297238),(1190,70126220757662195010773079),(1191,69825297104947),(1192,77078356174462170967818414),(1193,88859811120683203371794438),(1194,1148555359906652350),(1195,140203706245310),(1197,1220630),(1198,138553499295951),(1199,1153061709319880894),(1200,117661570228358),(1202,1044961022799282309),(1203,335894),(1204,3556835333),(1205,140204712845475),(1206,657599221734547517),(1207,454892702174330888),(1208,1564732),(1209,563000534983155732),(1210,57430765657755210121388052),(1211,563003283762225181),(1212,68725986730013),(1213,819723858168168501),(1214,1148557009912471759),(1215,3557007382),(1216,69825498677335),(1217,222109872128041),(1218,6510329873),(1219,3557105693),(1220,138546787033129),(1221,9445818464106941358256),(1222,810716658913746996),(1223,335892),(1224,139646432878633),(1225,55528894308390),(1226,495452589698629654),(1227,56631426146372),(1228,8892267488468502978696),(1229,1121523316177813670),(1230,631419243840446821342454792354),(1231,9150553435095270719608),(1232,12685050031),(1233,1153061709118447679),(1234,60480052568102),(1235,314465183056012789434173235246),(1236,1144046262788087982),(1237,38387490413869084560539692),(1238,69826370789398),(1239,68726255394893),(1240,69827377872990),(1241,69823804758733514997424190),(1242,59928753053766),(1243,17114554531),(1244,129757943210147),(1245,1040432681274720431),(1246,391858250309730311),(1247,222653050953734),(1248,1153060609606820028),(1249,1153060608667295932),(1250,981897982156251301),(1251,1148557009375502524),(1252,131955757473863),(1253,1044962122310688903),(1254,1153061708313157822),(1255,1022420481855627428),(1256,1022418282630906004),(1257,130303671771268),(1258,69827377856604),(1259,1085494519158849702),(1260,8523224525002509566087),(1261,138551150108844),(1262,122609976574115),(1263,1076461478293684399),(1264,9335083949870273822884),(1265,828762948898250902),(1266,626473526762809314453939830934),(1267,3320801288470640820242),(1268,56631627399206),(1269,56631627538470),(1270,1080961229026295973),(1271,28715308972093318854197292),(1272,1148554810352271544),(1273,571983915489803958286568579094),(1274,126457864577158),(1275,69827377872958),(1276,138550679412790),(1277,77380661380303427791585442),(1278,138553900974141),(1279,5192923327529778987905855465693365),(1280,9445881505701738938530),(1282,77078171666487937311948990),(1283,828761849185247365),(1284,12080619581),(1285,68726724984891),(1286,1148554809681158351),(1287,77078355787100919524524118),(1288,1548336),(1289,846777897163571333),(1291,1148536114761842854),(1292,31131979875570177766735876),(1293,1153061709319749822),(1294,118208439771199),(1295,218256749289476),(1296,4685972948162437439538),(1297,1139540462862303411),(1298,2751700997),(1299,56631425687559),(1300,68726725288027),(1301,572025879535558743),(1302,572018182081609791),(1303,3173083187703512612868),(1304,56631426293839),(1305,4501496501875354673202),(1307,4161200147),(1308,69825498669085),(1309,56627600588807),(1310,77078171589914098054824056),(1311,391851654649405462),(1312,12818817077),(1313,1040432131384615062),(1314,463924642386993193),(1315,238718270792957957),(1316,1117015317564457080),(1317,10939768893),(1318,69822679752751),(1319,4095636594410358423596),(1322,88255274414892394825711620),(1324,76775645027646455489872070),(1325,441397847553171511),(1326,68725651243067),(1327,68727664812061),(1328,963839046244343894),(1329,1117010915222388856),(1330,69827176046639),(1331,14905541220391134306333),(1332,1220616),(1333,9150431836806961201300),(1334,8389361709),(1335,4575283472122610548780),(1336,4575283472122811891761),(1337,4095641094161963606038),(1338,100616454447133),(1339,63475837468670134038831197),(1340,1148557009375445182),(1341,1639378441399271473),(1342,1148557009375576286),(1343,9445872498499262005276),(1344,22542538678277),(1345,19042574141505591390339090),(1346,631425591586668718407550746814),(1347,9335178533710866424028),(1348,8389361723),(1349,6510207044),(1350,1153058409375260841),(1351,53331616120840),(1352,56631627227183),(1353,59380540940324),(1354,56631426277455),(1355,3691323399),(1356,222105040134173),(1358,59380540940356),(1359,2751774756),(1360,1783495277937410077),(1361,69827176439887),(1362,307037240588845604124800106500),(1363,968378385771675814),(1364,77380587498732848476881044),(1365,55528357437445),(1366,56631627014151),(1367,4021840609816753848364),(1368,120960709066900),(1369,120960708673605),(1370,309515537338333352333466976260),(1371,563017030409003053),(1372,8523317307),(1373,1548350),(1374,1139547611097137321),(1375,1918587497101152796676),(1376,108312969494662),(1377,1237033),(1378,1148518522239115272),(1379,55528558764037),(1380,9297974246605583335548),(1381,120960708026389),(1382,121504558719005),(1383,4021840617514677665836),(1384,77380144848951916751347888),(1385,122601385640006),(1386,990907376675110920),(1387,572024229395554366),(1388,77077913371531361771659426),(1389,4685803659969039927738732335292563),(1390,9408979020803177095330),(1391,1085494518219399313),(1393,9445872513900143747292),(1394,16644751457),(1395,8523849787),(1396,222105241526313),(1397,8523218991),(1398,8892375605650314944687),(1399,1148557009375109293),(1400,981902380337037398),(1401,131404995559591),(1402,5369266217),(1403,1783495277937418316),(1404,8389091383),(1405,1148548762098712766),(1406,77078356138423475190014114),(1407,122060220711062),(1408,4161232925),(1409,38386863166017186210103340),(1410,5111781308203622105816592549052549),(1411,56631627382820),(1412,123707272921142),(1413,56628540153892),(1414,563017029805285453),(1415,77380661420846272550281435),(1416,12684615735),(1417,9445872508951535780027),(1418,6510313551),(1419,140202900938930),(1420,69827377741879),(1421,1017916332270862483),(1422,3726634149045816639508),(1423,13221019656),(1424,1769943792024076292),(1425,68725987065885),(1426,819723858168496182),(1427,72846303851795110653861975),(1428,9408961006405741690977),(1429,77380661366798129219485894),(1430,247720521440075782),(1431,9445881516150320627874),(1432,1824027674583752780),(1433,963840147635052630),(1434,6510329935),(1435,1148536114828992690),(1437,9408965499558397796542),(1438,1080987069898653895),(1439,68723168157732),(1440,436896997912920086),(1442,1144032512986611838),(1443,131949784735837),(1444,99515802632220),(1445,68915560935102388437680260),(1446,131956026753228),(1447,8389115933),(1449,26643423241),(1451,5839044627),(1452,1144052860663341242),(1454,756673463385301032),(1455,454892702174257172),(1456,1153061709319905485),(1458,55617339674526364237086783),(1459,8892375604550803300525),(1460,130307430326404),(1461,6912925715),(1462,222105442828317),(1464,1085497268072390820),(1465,563005485335814212),(1466,68726255534157),(1467,55531914371117),(1468,56628540227631),(1469,255033179546539802133392408580),(1470,56631426162767),(1471,9445818463007429754929),(1472,7674638256168252850309),(1475,1139547611097505976),(1476,17531416866987303042596868),(1477,1148554810352246968),(1478,1121526065091354820),(1480,815243901531111464),(1481,9187519006128649724039),(1482,57430765657770606170251351),(1483,69825901289527),(1484,1121527164602982497),(1485,3468393257657849970692),(1486,53332488708183),(1487,68725987041367),(1488,75264081708555524902273188),(1489,1126026915805282482),(1490,9445881516150320775343),(1491,60480052543575),(1493,9445881521099398504670),(1494,9445881514501254799550),(1495,9445881516150522241214),(1497,1067452079008948356),(1498,1031445275040972933),(1499,1153061708313141438),(1500,1153061708514320574),(1502,140204713058479),(1503,1148557009912316094),(1504,68723033915428),(1505,4161085457),(1506,131398552535110),(1507,1080994217999245484),(1508,72846340682231216505757705),(1509,1040453574143393927),(1510,9335137996365948010660),(1511,71637304344289428509073540),(1512,65894242622850078675615876),(1513,68723033800724),(1514,5838921736),(1515,572025878663061559),(1516,8191322758109539254407),(1517,77380144857966262831538351),(1518,1040457421158686884),(1519,1564849),(1520,9408852908469007302810),(1521,69822679760918),(1523,69824827285557),(1524,1135039063399170237),(1526,1117020816129425449),(1527,77380661380308926557970608),(1529,1148518522240155798),(1530,74960411403112167836532886),(1531,9335137994716412084412),(1532,1153058409308151977),(1533,1148557009375502556),(1534,1648386740299874343),(1535,1139547611097530552),(1536,563005483322351657),(1538,8523224525002509721750),(1539,1139547611097522360),(1541,30829748465705265861550086),(1542,69825901322327),(1545,1044961022799282325),(1546,8560329651540653170743),(1547,60480052568151),(1548,1837528577726980174),(1549,9408924972660920205478),(1550,71335183677961894102442152),(1552,8389492795),(1553,88859848212345678522023942),(1554,1040457421293019305),(1555,99516138307731),(1558,51682885484599),(1559,77380587633858430155210914),(1561,563017029805056045),(1562,8560068465856640852101),(1563,8449626711987856973988),(1564,563000534513369133),(1566,9408979012556504359093),(1567,9445872508950931742893),(1568,4649011904371877331020),(1569,56630687973398),(1570,10847144930335655264275),(1571,10773348927599706152964),(1572,572013784035155990),(1573,68725986533393),(1574,1148555359436914863),(1575,1148557009912447198),(1576,9408852905719624155286),(1577,69826371084375),(1578,572017629976780822),(1579,38386900045993434027507756),(1580,8560329705973257527431),(1581,6510329933),(1582,1139547611097129129),(1583,30829305680793252013326340),(1584,2140029502323630850052),(1586,51683154124822),(1587,71939646596753318401589398),(1588,1071983720276615337),(1589,8412679160296561352741),(1590,1134986279256858705),(1591,5152328797761643523430703074508974),(1593,17531416839961858464342022),(1594,9408915964911775596741),(1595,1139533865859792992),(1596,3320765255821304053764),(1598,495452587550883862),(1599,454892702778335252),(1601,8560118009301034123397),(1602,75264155684703895750516887),(1603,124809201172684),(1605,8560329705974398263431),(1606,1783478785128718412),(1607,1648378493358686257),(1608,77078245444448234050519202),(1609,990907379897245829),(1610,47832917008437),(1611,454892702644117512),(1613,1071983720075411495),(1614,3691151379),(1617,222105375817769),(1618,1071984270166999175),(1620,47832447131668),(1623,252556090025577527100190015492),(1625,38386604776471821335707652),(1627,29140078370836),(1628,55528357437448),(1629,47833453936695),(1631,1837538475210555468),(1632,68723436593188),(1634,125908712800453),(1635,572024229798355023),(1636,490917101146767368),(1637,2545884884747247853574),(1639,1148550411634647238),(1643,1153061708514320559),(1644,69825498636343),(1648,1153061708313141311),(1649,56630687752233),(1651,3221561380),(1653,1085497268072390852),(1654,6641575533349660557364),(1656,855785096552431751),(1657,222105577119788),(1658,69827377356839),(1659,5838921769),(1660,574474000446768720773330813060),(1661,1035947774888738918),(1662,9408924972108949561510),(1663,8892375604550803234985),(1664,1085493419445690537),(1665,1085493417432424617),(1666,43985162919943),(1667,1062977070777999524),(1668,1153061708514443439),(1669,77078356138423477673042082),(1670,140200551743650),(1671,88859848212345678522023959),(1673,67623992074276),(1675,222105442885678),(1676,92367365840936),(1678,47834259185671),(1681,8389115963),(1683,1148519072331612183),(1684,1085469776657326242),(1685,1031427681043259561),(1686,105015642783906),(1687,88859848225856477404135430),(1689,118478530806414892184436742),(1690,1747451636101980164),(1691,9408884439714383716527),(1692,1153061707440439475),(1693,14026309640),(1694,9408979020804250853545),(1696,10847144917140509089798),(1698,3557007377),(1699,1008906931979452512),(1701,1031432627436011654),(1703,110621398517228526578942012),(1705,69827176136751),(1706,860289795288826018),(1708,1116993323036344440),(1709,9335173998221643292724),(1710,8486312982319238668340),(1714,8892375605650314879142),(1715,5838921748),(1716,1117016417612955768),(1719,9335178533710396661980),(1720,9335137994716478775460),(1721,29319956398883712532529156),(1722,9408979025202364457129),(1723,6936804533563708219540),(1724,1139543212379906212),(1728,4026900517),(1729,628948804112603823305607364758),(1730,3320805789321354469380),(1731,44535388880904),(1733,636378257774015576790543966358),(1735,1135007721545826428),(1736,1040432131183337622),(1737,1153058409173934249),(1738,75264524430416589580189750),(1739,1044936280432255139),(1740,255033179546521786635035754500),(1742,88255274419400942389723140),(1743,837766848812695697),(1745,16644833367),(1748,77078356174456123116920994),(1749,596757225156310956348273868950),(1750,32988905766917),(1752,53331011706888),(1753,60480052453383),(1754,1148540514217672758),(1755,75264155698198201958285447),(1756,1153061709319626942),(1757,8818399452329718177942),(1758,851279296895164548),(1760,631419546256495266526410383522),(1761,626473226597592430477972045996),(1764,9445881516149313994914),(1765,77078356138428975969394850),(1771,3557138452),(1772,38387896242240906133602348),(1773,752156666665181192),(1775,67102135271651103980306574),(1776,77380661434356521609183406),(1778,1044962122512277637),(1779,2250741493062791380996),(1780,9408843893572164190248),(1781,77380587593326032837787810),(1784,122608365002807),(1785,122601385541654),(1787,9335137994716478873769),(1788,163857),(1789,1130507972356915350),(1790,574474000446768720772995268740),(1791,77078356138425126940483746),(1793,76471347307691621823561876),(1794,1022421581367271574),(1796,47832447229981),(1797,9224371956933029675195),(1798,100059182440469),(1799,1144014920800567422),(1800,1085495069048594558),(1805,1823986987351212038),(1807,29139474219027),(1808,5838635027),(1809,3726512548007116963846),(1810,4685927891273496297478),(1812,222109872128044),(1814,16712073312),(1816,136900472733736),(1817,136901278040116),(1819,1139532215585407016),(1823,136349106503689),(1830,8892267504412428337297),(1831,8523309085),(1832,6510190621),(1833,8523210793),(1834,56630687858729),(1835,56631627620431),(1836,8892168410377017901201),(1838,67706413686979588818468927),(1839,69825297104943),(1840,8120967255),(1841,3557105669),(1842,3020234781),(1843,59929893929037),(1845,10847149437785720930344),(1847,53332421566493),(1848,65894242622850079749456004),(1850,4907405936840818745366),(1851,1459221260218761286),(1852,1153061699252314167),(1853,224853684822022),(1854,131398552535127),(1855,7423673906959867135798915797467206),(1856,9371761222899616219262),(1860,8375677594009993519254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdde1948cd90f4d 0x11763d28b870f41 0x1e9422e8d5b0771 0xee41bb87928773) (w 0x192c45788b486ef 0x1e9c24a87a10773 0x11763d281210652 0x11741618cd90f25)) (q (w 0xca619487a706ee 0xca41bbc4510f2d 0x1d544d48c668653 0x24069445d8892) (w 0xfd41fd89288943 0xca61948e3289c7 0x1e6a276c9cd0371 0x1534675453d93d2))) (q (q (w 0x2fc2334597998a 0x10a466284af020a 0x17ca05fc415085a 0x1e9429f85d3131a) (w 0x37022f7c84109e2 0x3a405f45f19262 0x113c3cc85ef017f 0x1e9c2ae84fb09aa)) (q (w 0x379439a84150be2 0x1e8428d8cff1916 0x13d22f7c74f09a2 0x15742688167017e) (w 0x2c2f787a10a36 0x153c05f84f08be3 0x146c2ae84d10be2 0x24bc1c140bf8f42)))) (q (q (q (w 0x5bc1ae80750356 0x13543d38ced199e 0x17c628d84d109f6 0x59c234803d0861) (w 0x1e9429f854f13aa 0x13544208ceb09ea 0x17f628d84d109f6 0x1b0c0f98a4d0d45)) (q (w 0x6b40d58793063e 0x5bc0ca856306da 0x2bd44eb8511078a 0x1041ba80750706) (w 0x17f41a483590e6a 0x134427d84150866 0x1dec2f880bf0a36 0x1cd205fc7a10bde))) (q (q (w 0x3c422645ef81d2 0x17f603386608be3 0x19be305865f80de 0x19fe667880512c1) (w 0x3502342c94d0f4d 0x1b0e15482a70d2e 0x3f2208c0df0821 0x9e0358097004e)) (q (w 0x25e30985870c21 0x1b6e25784b51251 0x1d562b984b314f9 0x188a2aec51b0ab9) (w 0xf341c045698ad2 0xf3624b83e90c3e 0xdb230fc64116c1 0xdb61c08387008e))))) (q (q (q (q (w 0x7fc27381fb1b01 0x117c05789e68eff 0x1f165918730815f 0x10722f7c0ef0bdd) (w 0x4425041038206 0x200e50f86cc8943 0x28e407b8e511516 0xd742f887930e62)) (q (w 0x10541c3838100de 0x73a417c44f0f32 0x27d441ac523031a 0x20fe3d08255014e) (w 0x367c05088351679 0x24a44418107022e 0x20fc697879d06de 0x12840698037007a))) (q (q (w 0x2a43c985f11562 0x1c4c50f87a506a2 0x11d434c86bb0cc2 0x1cc037837b08d2) (w 0x1dec0218af700c2 0x394407e84c50986 0x10543a7898f01ee 0x20bc1a4844f0f32)) (q (w 0x30d46d540378e62 0xde401ec18d0a46 0x1d3c045808f0e6a 0x2db434a8e5e81a7) (w 0x44408784bd05fe 0x17c406980a100fa 0x287c05480b10f26 0x18403782550cc2)))) (q (q (q (w 0x1b243bd80d50086 0x263c07b80fd0d9a 0xf9c20a87311472 0x1c4c3d083e907da) (w 0x113c3cc803707e2 0x3ec2fe86cc806f 0xfa439880c31472 0x2bda03ec01d07da)) (q (w 0x30c72884c30cde 0x35420a807d0e62 0x113c3cc80370bde 0x14dc0fa833c80fb) (w 0x2a82069c31b10aa 0x3944330810f95ee 0x3ec03387310186 0x113c3cc80370ece))) (q (q (w 0x1076082841c8223 0x207c55845ef84e2 0x6ac26e89d50f4a 0x17bc39a803d0ef6) (w 0x27a43ce836f1252 0x12f41a480810f42 0x1e4c1c283830be2 0x287c020850d0096)) (q (w 0x1d3c57b86bb0cc2 0x2ac03e80c1082a 0xdc08880f50666 0x2ac203ec44f0f32) (w 0x11a4330804b163e 0x113c3cc84c11542 0x1c4c0258db08bdf 0x17bc57b807d0cc2)))))) (q (q (q (q (q (w 0xccc05580c1018e 0x1e6401b811101ea 0x28ca01bc731089e 0x174c17b89d504ce) (w 0x1e942448ab080fb 0x12f41a4835100fa 0x12c59883850706 0x19c07d85ef143e)) (q (w 0x43c35d86cb0cc2 0x1cc406180c71472 0x113c3cc84330182 0x3f203ec0370746) (w 0x1e6457b81118cbe 0x99e01b83a3089e 0x99c17bc65f1541 0x1f4227879901fa))) (q (q (w 0xdc1d1810e84cf 0x2ac22f7c44f0f32 0x2fc1a983790942 0x1e9205fc4890722) (w 0xd4c05f8ab1159a 0xde469784a10f36 0x2fe1ae83910f3a 0xdd439a803d0f41)) (q (w 0x35c3c985f1017e 0x17bc34c80f701aa 0x3f403382670152 0x10543a7898f0ef6) (w 0xde398807d006e 0x13142348ab309ad 0x1cc1f880fd0182 0x113c3cc80370e26)))) (q (q (q (w 0xdfc5348ab0806f 0x8844d3403d8692 0x22cc19e88810c4a 0x12343c9831b0a6e) (w 0x1b24533407d8746 0xcf440e83390266 0x2db409940bf9102 0x13c2099c6c90602)) (q (w 0x14a466284f91d12 0x1e6c01e877e84cf 0x6fc3d2855104ce 0xcfc0fc8ae90ef6) (w 0x12bc3648b030266 0x1f423487a1096a 0x2fc18e83130cea 0x111c36d83a307d2))) (q (q (w 0x113c3cc8037091a 0xf451c8730807b 0x1e64260844f0f32 0x130c01b848d089e) (w 0x113c3cc8037091a 0xf61ac8ab0806f 0x1e9a03ec9670ef5 0x22e205fc037096e)) (q (w 0x177431c8c2f046a 0x3242133c6410267 0x3bc5ec45ef90ce 0x1e9413387a08bfb) (w 0xdc3d3879908ea 0x1cc43a78469017e 0x11f416c40bf889e 0x19be11a858085b3))))) (q (q (q (q (w 0x133c548884518c1 0x1b6e0658b208d97 0x35521e2c3c50c01 0x24aa16ec2dd0406) (w 0x63415f85250062 0x8c111403182ba 0xaf2011c9690196 0x63441385170896)) (q (w 0x167c040444b8a46 0xb40fe84dd0b3a 0x10f42d98d0e8b3f 0xf6c59d46018886) (w 0x2141e043db92c2 0x3245af408586aa 0x107e20f889c8eff 0x9a414b82b10cd9))) (q (q (w 0x19b611a82bc8563 0x2582417c1930ec2 0xaf41ee883581d6 0xb9400885150a26) (w 0x134413484190b8e 0x20fc06782b0907f 0x10642e382e705c6 0xa6a158c26909a2)) (q (w 0x13cc107883f819e 0x13440c981ef02c6 0x2106158801704d2 0x18c4279854f0cdd) (w 0xae42e381ef0522 0x2dc05c882f057a 0xf74158801704d2 0x134442085130a2a)))) (q (q (q (w 0x13cc107829a816f 0x20d441740b982c6 0xf7405b80b903de 0xac442085150a26) (w 0x9a42688011002e 0x4dc6bc876e816f 0x84c00a42918eea 0xb942e38417198a)) (q (w 0x143c4b0805b057a 0x2bb45b381ef04d2 0x84e2b7812d09a2 0x4fc0b28a9f0dc1) (w 0xd02158c19502de 0xac241ac4f512ca 0x14540ca8835184a 0x4b426880b70426))) (q (q (w 0xd0c0b288348427 0x13442898511032a 0x1bea158c12d016e 0x217e41a884182ca) (w 0x58c05c842709e9 0x26a431883270b8e 0x145402d882f057a 0x9a4268885f032a)) (q (w 0x84c158812d016e 0x5bc54f40b98562 0x594370834313ae 0x20d442f813f02be) (w 0x1b82109c4d1016e 0xd741a489150946 0x230c27a85130b16 0x4dc09c876f1372))))))) (q (q (q (q (q (q (w 0x134405b8213001a 0x84e1ba8c58816f 0x2de26880b9016e 0x156c2ab83270bd1) (w 0x278205cc39505ca 0xac60b2800f06ae 0x16c213c0e70685 0x5940b18d2d057a)) (q (w 0x135423f44a384d2 0xd741c18901074a 0x146c28f878b00ea 0x2dc28d87d7016e) (w 0x128e25184f688ff 0xb8423183bd001d 0x2e42514463807a 0x309c15e8adb06a6))) (q (q (w 0x171c231834301d6 0xdd41b7841510da 0x9a4268850b08fe 0x2e605b851b0ede) (w 0x10c424484b70bd1 0x118e232841506a6 0x119423184b50031 0x3ac6138b1b089a)) (q (w 0x9a420a85c70172 0xef45f4446389a2 0x594170829b0bfe 0x18bc33743bd807a) (w 0x113428c82bd07c2 0xef223fc0f3032a 0x33c23143bd81a2 0x171c23f83bd0df6)))) (q (q (q (w 0x146c13484d1082a 0xa6a1dec0b9016e 0x19b2231c163061a 0x9a40f787490326) (w 0x2e405b851b0ede 0x1e2c174872288ff 0x196426384c9014e 0xcbc2bc84b90c76)) (q (w 0x83403d84f7198a 0x17a4176820f0406 0x11fc0b184630536 0x9a46138b1b08ca) (w 0x2dc28f851d0a36 0x232c06780110016 0x277c3a4400b89a2 0x2a232c2e303de))) (q (q (w 0x17944ce400b81ce 0x17a41cd85808947 0x13242f18c748993 0xb841a081950a32) (w 0x58c14d820f118a 0x9a426881df03c6 0x2e405b851b0ede 0x3b41a0420f8016)) (q (w 0x2d641ca8431160a 0x2c3b7847f0bd2 0x146c26882690b8e 0xe62285c0b70a3a) (w 0xa6c15e816501da 0x79c17182e50b02 0x1dbc28c84a30a16 0x2c05c80b70a36))))) (q (q (q (q (w 0xb9626882690b8e 0x1d2417188410535 0x83c1728509032a 0x2c05c80b70a36) (w 0xb9626882690b8e 0x331457884890861 0x2443a481ef0afa 0xb942ef85e108c6)) (q (w 0x2e405b851b0ede 0x134413485c7077a 0x24942be87bc85cb 0x118c307874903de) (w 0x9a426885df0bc2 0x1f6405c851b0ede 0x128e05b851d077a 0x17a41ca8b050cad))) (q (q (w 0x1d240f785090af6 0x147428d80b90ede 0x1dac14d4509816e 0x128c107850905c6) (w 0x2c05b851d05ca 0x83e26882690b8e 0x83c4a28465052d 0x1dbc13484d10b8e)) (q (w 0x83e05c80b70a36 0xc4415889251ce1 0xa3620b876f051a 0xa6c0b280ed0689) (w 0x7bc4ef857d051a 0x9a4268874908fe 0x2e405b851b0ede 0x202a146c20f0016)))) (q (q (q (w 0xac605b851b0a3a 0x2d3c732823d03b9 0x6fc3c587411162 0x13dc176853f101a) (w 0xd4c16784d10536 0x59414f87d70122 0x7a41a283bd0a3e 0x1dbc107800b04d2)) (q (w 0x30da107c0b70a36 0xc9c0f442cf82c6 0x34b410742e58b02 0x146c3b7828d0562) (w 0x13441a982cf016e 0x9a40f382e4841f 0x3b423f42e58ede 0xe4c0ca851905ca))) (q (q (w 0x146c3b7820f01a2 0xe4400580b9016e 0x83e2688353059e 0xb3e00a8b170cdd) (w 0xb9640789f71019 0xb94188c0910fad 0xc4c16785790562 0x158c107851b04d2)) (q (w 0x2e426881950a32 0x9a40f480b7077a 0x1564185828c8173 0x5941708b050536) (w 0x83c05c86fb01a2 0x147428d826909a2 0x34e2005c00b016e 0xf042638bf3065e)))))) (q (q (q (q (q (w 0xb3415d40b78906 0x115420a844d0c66 0x65428c899b016e 0x2c26884f70072) (w 0x3b400a8cc5184a 0x9bc0f440398df6 0xe42ad81ef064e 0x65426885190af6)) (q (w 0xe63b786fb002a 0x7ba05bccc509e1 0x2f7469b815b02da 0xb3442740b98a3e) (w 0x16c0058cc50172 0xe43b78453032a 0x2ecc5c640b98df6 0x11542cd8cc5016a))) (q (q (w 0x16c1ba800b0172 0x2d201cc6fb0072 0x134466280b7179e 0xeec5c640b98a3a) (w 0x6ec340416d877e 0xa365fa82bc841f 0x86c1e884591155 0xebc19b86230c42)) (q (w 0xbf444a85d311a6 0x11f4241838a8563 0x91612288b0859f 0x17e410c83a90d01) (w 0x29b4544833f0672 0xb96032866085c3 0xebc45443bd944a 0x174c44a85f51a9e)))) (q (q (q (w 0xf442e985f708b2 0x6d21dfc9f7103a 0x16dc68e41b58a3a 0x324c74084308783) (w 0x292c19c44658f4e 0x5c0488a0e88ff 0x210a251c013001a 0x1dd2263c9e917fa)) (q (w 0x142618984a308fe 0x7245d5822b11f1 0x130c23587a88457 0xaa2285cc5b0982) (w 0x4ca28cc2a71a82 0x5fc28345578c86 0x16b45e2863c8ab3 0x29340f2457d8ba2))) (q (q (w 0x28241df41e5991e 0x23243d287930636 0xcdc0fc85f48b03 0xd3c1c043378602) (w 0x17fe36483c90a8e 0xe9c4ea83a91369 0xf2468286608c1f 0x103420786810bfe)) (q (w 0x1be44d88443087a 0x1a9c35486a318ae 0x207411289b08bff 0x11f424187bc8c47) (w 0x18c6708876e8c5f 0x31da09ec13d0edd 0x13ec0a54633890a 0x40e13981028297))))) (q (q (q (q (w 0x20a2139c1290ead 0x18fc105465781a2 0x19b61af8b408417 0x18523a4c0c51c3d) (w 0xc64425461593fe 0x9e603a82788eaf 0x1dae32485e3161d 0x27ea3d4c53f037d)) (q (w 0xc041214829864e 0x20be28483268487 0x16ec47c82290a25 0xe3c24c8568906b) (w 0x276a420ccbf0e0a 0x11642fb484b83be 0x2a9407b485f8baa 0x7cc2704861943e))) (q (q (w 0x21be32789c290cf 0x26c21e5c3cb1011 0x7ba1e4c3c9078e 0x20262e1826f1a02) (w 0x1e3a0a5c14b0e89 0x89428348718122 0x2041c14225843a 0x28c49f4081870a)) (q (w 0x1d12051c5630a0a 0x27623cac795106e 0x113c3ed483781da 0x227616085929113) (w 0x22a619e81f50671 0x63430148af90aa 0x19142b684ec8c07 0x178c258863889db)))) (q (q (q (w 0x12545b281ec9167 0x9a415c41ed86c6 0x23164df8c9c9187 0x23565128a990cce) (w 0x1aac07e806b048d 0x2db43328667137e 0x36c06b8897149a 0x14dc06982f105fe)) (q (w 0x235e0118de685e3 0x1d1446ac8d505e1 0x2352470c0d301b6 0x323a46ac0d301b6) (w 0x6060c0869d0e0a 0xb54169810b15ae 0x36c46b81f50612 0x28dc44b8a4d01a6))) (q (q (w 0x13ec46a85370636 0xbcc56b81e481a7 0x13ec06985d313ee 0x14dc44b81f50636) (w 0x34c46a873c81a7 0x2ba40ba88fe81a7 0x17e4179820e8217 0x8f453e859f0f4a)) (q (w 0xccc3d081ab0482 0x2bcc48a807511fe 0x12341e3844d06ba 0x2fc3d384c50982) (w 0x67c0b78415006e 0x3540cf82cd109e 0x42a0bac0370f4e 0x5d43c980db0cce)))))))) (q (q (q (q (q (q (q (w 0x24544c7802b0156 0x1304246844d06ba 0x105406a8a6d1512 0x3f2085c451017e) (w 0x6fa0bac0f70dca 0x188a0f2c54316ee 0x16cc73f420f892a 0x1e4c2e8893e85ab)) (q (w 0x941d680e10be6 0x11c41f683850702 0x123437e86ff0d5e 0x12543d3848f0926) (w 0xb34680853c81c3 0x37ec322885102de 0x18ec2dd85bf11f2 0x19743c9832f127e))) (q (q (w 0x12543d3848d0e9e 0x35410a83630f42 0x20243bd43ad9886 0x5bc0b9879b057a) (w 0xeb42b18507182e 0xd8c3d0874f042a 0x213c40482cc875b 0x305c0b7879b057a)) (q (w 0x1d3c2b185750a0e 0xcbc62180d50b92 0x1e9c1b1865d0f26 0x1adc6fd453d892a) (w 0x14f4070893f0ad6 0x1e4c06a832f075a 0x1e943d0865d1886 0x12341b184331192)))) (q (q (q (w 0x38624a87a70926 0x1bfc357865f0995 0x123c07082d50dfa 0x2dac1b184950926) (w 0xac4c7860081c3 0x1b345cd83830d32 0x37c1e283ed04f2 0x110c2d9840d0986)) (q (w 0x3861b180e1102e 0x1abc32f8d870709 0xb562b586fd0dfe 0x18ec27188f10455) (w 0x19243a7856d0ed6 0x17546c2843e8457 0xdc3cb43ad8b5e 0x158c2b68d5c887f))) (q (q (w 0x18ec20880fa8997 0x1e5c26586490956 0x132e3d08075089e 0x79450c44e38f4e) (w 0x133c5b589eb04fa 0xe1a0f2c79d1242 0x3ea29ec34b135e 0x150e29e88410386)) (q (w 0x2b1c5328ab70d51 0x79427d88410a86 0x1e5c29e84e30ba6 0x1e9a0f2c075089e) (w 0xfac1e4871310b6 0xf0c1af82d9070a 0x1e84227879703ca 0xd7c54741e580ea))))) (q (q (q (q (w 0x28a426c89528a87 0x2e6c1d6869b0b72 0x14f407086671712 0x1d40f287990a86) (w 0x133464d81aa875b 0xeb22a1c74d0292 0x36406f843b0872 0xd741b2854312ce)) (q (w 0x1e743d0856d00ea 0x7960f2879901c2 0x1c4c3d382d910b5 0xfa41f583c90f32) (w 0x10f420686cd0786 0xb6621988c90f4a 0x1b343cc849909c5 0x1e8416c83c7191a))) (q (q (w 0x24541a58075070a 0xb665ab827d05ca 0x2072172c2531cb1 0x11ac55186c90d2a) (w 0x247424a88251302 0xca422987990ba6 0xfae506867e875b 0x28aa21dc70f0f41)) (q (w 0x1e8429081b90ac6 0xca43cb843b0f4e 0x309221dc4530f32 0x10ea24cc5330892) (w 0x1914342443b88a2 0x1484229879917f2 0x2cd458144e38f2e 0x13b420889668a67)))) (q (q (q (w 0x138c3bd83ad0f4e 0x14843cd84530f32 0x13b21d6c7970f42 0x2f5c3d38b291be2) (w 0xca43cb83ad0f26 0x1e8429084530f32 0xeb621d84d108a2 0x133c72a827d0541)) (q (w 0x2c545b9838f0d26 0x1e641948b9d099e 0x124c260443b88a6 0x15ae32f80fa89c7) (w 0xe3c36681c316d6 0xd2c1a784e30c03 0x114c3cc8b9d0876 0x138e202866a8877))) (q (q (w 0x10ec23584710c01 0x9f419484530f32 0x18062498b348877 0x11443cb89210876) (w 0x1e743cd84530f32 0x364c03e443b875a 0x27ea03ec7a10c8a 0x22cc6628d031be6)) (q (w 0x188e322874f1772 0xb1c3118313147d 0x1e845c5807d0f26 0x133473e863680fb) (w 0x331449482930b76 0x1f42088bb91166 0x1e6203ec7a10c8a 0x125419484530f8a)))))) (q (q (q (q (q (w 0x1f43d384530f32 0x10ec1d6879d1242 0x7fc0df407d86ee 0xdde480877a8653) (w 0x148c0c688270579 0x158c22180d506ee 0x26c41e583c90626 0x126c08687a5103a)) (q (w 0x150450481be86ef 0x7c43cd86950d92 0x7bc4048c530c42 0x9bc4138d650ac6) (w 0xddc2e9874f0b86 0x4343d2818d0a46 0xc4c0f48130875b 0x10cc28985630c42))) (q (q (w 0x1392098c18d0a46 0x742f981510756 0x39c39a868f0a82 0xaf40f486a318ae) (w 0x24741898317063a 0x282419c443b8ba6 0x4c4266843b09cb 0x245c1d6818d033e)) (q (w 0x1e841bb879b123a 0x4343d285d309f6 0xddc268813086ef 0xeb408687a50ba6) (w 0x19465941318f42 0x1dec3988a09144a 0x1e9c098810d0f4a 0x1e92098c7a7087e)))) (q (q (q (w 0x232424a83778f8a 0xc4c27243ad8f2e 0x10ec225863c8877 0x15b469e85bb0f4a) (w 0x10ee09887a10cee 0x1fc27486b3131d 0x150c0ed84cb0f32 0x32e41ae81e506ca)) (q (w 0x1e842b6807505b2 0x1f43d188c90f4a 0x1dec098807f8f2e 0x2b4c31e41db8876) (w 0x239a0f2c5bd0816 0x33aa16cc1ef11f2 0x79416c854f0c8e 0x146c667876106ba))) (q (q (w 0x1dec098874f0ada 0x1e6c21d879709a2 0x259a0edc7a103b6 0x1e9422787990216) (w 0x42e3bd87a110c6 0x796226850f0c79 0x76c21d810b0261 0x16e2085c131065e)) (q (w 0x55451d40ad815a 0x1e8c01b83ac8263 0x315c6ec415580fa 0x22c418b831d03f2) (w 0x11bc23b85d309ca 0x1cc41818895037e 0x1e943cb810b0f3a 0x1f43d180371192))))) (q (q (q (q (w 0xb8617084c483b7 0x1e5a1d6c4750606 0x1e8c26080bf01c2 0x28242fb440b80fa) (w 0x127c53c84610f4a 0x12340ed87a7065e 0xfa41f687a10816 0x1e743cb80bf098a)) (q (w 0x207a205c7990216 0x102a21dc2670eaa 0x1f43d1879901c2 0x3102070c10b0f3a) (w 0x216c389440b88b2 0xf141c280730f42 0x12ec0ed87a70816 0xd8c1d3846901c2))) (q (q (w 0x42c3ce80bf0f2e 0x112e24285568817 0x141a16bc92105ad 0x131a230c2170436) (w 0x3102265c4cf152a 0x151c73b81bb078e 0x1aa438284cb0df2 0x1e7c35d8a8914da)) (q (w 0x12ec35486ef0712 0xcf21c4ca6d1512 0xe24265c22508c2 0x1e743a7844b0f4a) (w 0x38424682d70816 0xb5e08581db0f4e 0x2e9a1c4c44f01c1 0x16cc06a84110146)))) (q (q (q (w 0x1e741b188171046 0x1e9c16b87970216 0x1e9c255838903b6 0xdda051c0e103b6) (w 0x2c3425f40e19192 0xc64332410b88e2 0xb5e21d87a083b7 0x3820aac1550f31)) (q (w 0x124c03e87a30866 0x123c1d640e18f32 0x1e943988b2306ef 0x1f43d184331192) (w 0x1302070c0e10f32 0x3843cb8799017e 0x1e9c3a782d68713 0x1e5c1c4848d02aa))) (q (q (w 0x282442f42d781c2 0x5541f6849f0712 0x1e941c484c5078e 0x3843cb80bf05ae) (w 0x8444e940bf8f32 0xaac0bb858081c3 0xc6c01b879701be 0x1f43d180a30f26)) (q (w 0x30b43cb41558ef6 0x28c3c9848d094a 0x113c03f42d7817e 0xb5c115851b0f36) (w 0x5543d3877b017e 0x8ae67080be80ff 0x1e9c324856d00fe 0x314203fc0bf02aa))))))) (q (q (q (q (q (q (w 0x37c522879706ba 0xa9415585b501aa 0x5dc255822b1056 0x8ae05f80a30f26) (w 0xa9462885bd1345 0x37c1ae85b50f2e 0x31f4283850301aa 0x5dc05f822b0ac6)) (q (w 0x1fc3ce80a30f26 0x1dec0aa87a70c92 0x1440ce407f817e 0x8ae22780be82ab) (w 0x1e4c3ce88a3017d 0x185c11580a30f2e 0x27dc5398cba8457 0x1e5c46480df0f4a))) (q (q (w 0x28c3c9807d0f46 0x8ac3d3831b006e 0xde05187930f3a 0x1e4c18d86d5087d) (w 0x1fc01b85230146 0x1e9c2558ad880fb 0x1d3c03f803700fa 0x8e45b64037817e)) (q (w 0xde01b87a080fb 0x246a02bc3df00ad 0x33c564407f8756 0x2fe06b8b7a8147) (w 0x1aca115c333021d 0x17642b442d79502 0x134428d8b668713 0x102e2f186388757)))) (q (q (q (w 0x259a071c3c101c5 0x8ac4c780c7143e 0x304c14e422b80ea 0x15b443443c1939e) (w 0x10ee2598a3c8823 0x307221fc7cb006d 0x15b40da444b8b16 0x5ec4998226836b)) (q (w 0x5ee190821f0ace 0x297210fc023143d 0x8746cc422785ea 0x87612e88330552) (w 0x17c2190c0911019 0x3ac37d44b3896a 0x39c37d44bf81e6 0x14402782ba89cb))) (q (q (w 0x13a60fe828480a3 0x1c2a287c305037e 0x316c23d4543819e 0x160604887d28aaf) (w 0x2d22c5c0910fa1 0x59c28e84d10abe 0x157e51587ba82cf 0x1eb22f9c5850f69)) (q (w 0x17ce2f9862388a6 0x1eaa323c05b0249 0x26043dd467788a2 0x185c0da87b48d0b) (w 0x1ee422887ab0abe 0x188c0dc85630be6 0x260a0dac51d09a2 0x199c2afce531a2e))))) (q (q (q (q (w 0x263c06580c50be7 0x1ace22887db080a 0x1e3c0058989006d 0x180e40486028d6f) (w 0x2bb414886b70586 0x180a35bc4d10a3a 0xb0c6c985911b2e 0x1646268851d15da)) (q (w 0x2c01b825b1781 0x290415b4603827e 0x180c6db834101ce 0x173427884f3007e) (w 0x147426881b90b0e 0x232a01fc00b006e 0x271421684230cc6 0x16ac56083b101ce))) (q (q (w 0x1644225856f09e6 0x147426881b90016 0x352c20f80188847 0x108c2a7854d03de) (w 0x13440dc856f15da 0x16c474441f8a3a 0xbf420f81951726 0xfe01f800b006e)) (q (w 0x153c007889f03dd 0xfc5c688db0526 0x6e42c8856f15da 0xfe005851d09a2) (w 0x84c51588a10e6d 0x13cc560813f009a 0x9bc0f7854f09e2 0x158c01f825b04e2)))) (q (q (q (w 0x13440dc8aed0e1e 0xfe00580370a3a 0x147401f84510259 0x32142cd403f8d6e) (w 0x283405c8018825b 0x134446584c90bc6 0x2c0b381e303be 0x12c42e6840a8173)) (q (w 0x26a401c832f109e 0x6545c9837300b6 0x59c0ef80b90df6 0x13440dc800b025a) (w 0xe6228803f0a3a 0xba205cc5cd0c71 0x20343c5872305fa 0x2c01b80b502c2))) (q (q (w 0x59e01c803f06ae 0x46408e80b910a1 0x17140b380a70142 0xb6447c832713da) (w 0x258428a8a590326 0x156c0b0803308a2 0xd5c1da8b8d016a 0x1474268839102da)) (q (w 0x2401f876f0976 0x147426888bd0072 0x1172019c039007e 0x634612812d0932) (w 0xe628e84d10586 0xcc01fc10d0fad 0x16140da84510016 0x234a019c1b50066)))))) (q (q (q (q (q (w 0x114c3f440b58b62 0x1d40d080368173 0x6d4229800b0f06 0x164401c40338066) (w 0xce0da803318d2 0x170c3df84490259 0x362c31582b50073 0x1494546818d0586)) (q (w 0xad401c82ba8233 0xe6292818d0586 0x370a01fc03f0ca9 0x380c14a842b0402) (w 0x114c3b78655007e 0x2a34161876f05ba 0x170c2dd866f0722 0xe411a89a90f7e))) (q (q (w 0x114429280330232 0x74c0278cf8807f 0x6343b7803f1906 0x26a43df85c3180a) (w 0x149408c8039046a 0x2f7c01c403f8586 0x46464184268233 0x14940c682c30ede)) (q (w 0xfc4398c6700b6 0xfe29282c3031a 0x46606580c509c5 0x476336838f01ee) (w 0x1aa201fc03f0f69 0x2d4140412d8602 0x9a41608836816b 0x9a4693896682cf)))) (q (q (q (w 0x1f920b6c78b0582 0x1d020c9c78b000e 0x20343f281a19646 0x203c0c984950242) (w 0x14ca0b6c7e502da 0x2604729882508d6 0x4640ba4193892a 0x316c23583e9071e)) (q (w 0x77208cc4c10986 0xcfc47a823d1982 0x203417e87690326 0x51c22887d70136) (w 0x1f943c5816d006e 0x1ed401f80330fe2 0x12d4226403f88a6 0x1c01b416d86de))) (q (q (w 0x1f7c3bf8738800f 0x21fc6a341938066 0x1484228888b0072 0x1e0c161818d0ebe) (w 0x64e01f87ad0326 0xc60188d471485 0xdc0188ac30f05 0x150a018c7ad0326)) (q (w 0xb042c989d901a2 0x64c01b803104d2 0x3652018c4530f5a 0x67c01f84fb058e) (w 0x376c28b419384ee 0x1484453807506ba 0x64c01987af007e 0xc451585630062))))) (q (q (q (q (w 0x2c0a0c9c6770326 0x2474412846b1546 0x174c24a89811ca6 0x2ca42468b24836b) (w 0x1ebc0da81b98f76 0xfc0c98033000e 0x209429941938062 0x6e448e84951ca6)) (q (w 0xc401f8007081a 0x64c2d780330f5e 0x2cd40658c78836b 0x64c2db8bc08373) (w 0x6d401987af028e 0x6d617e8e248327 0x314333869511e9 0x247420281b50196))) (q (q (w 0x78e24a8b24836b 0x13ec6ca84510f56 0x13b2100c031007e 0x6d4109c7bb1482) (w 0xcc3d7803f0a42 0x80416280370062 0x84a11ac1930efa 0xfc29082350ba6)) (q (w 0x80416280370062 0x64e33b81930efa 0xcc09082c50219 0x1ee401f852117fe) (w 0x2fe40c9c6770326 0x1d448687368403 0xdc08687810427 0xfc100852111e6)))) (q (q (q (w 0x1acc01b42358326 0x8d4100878f0527 0xfc228852111e6 0xcbc27642c78326) (w 0x8d4163881505b3 0xfc290803108a2 0x143465742358326 0x314065807512de)) (q (w 0xd5e03a82c781fa 0x13ec3c087d118d6 0x23cc01b82010066 0x114401f85210326) (w 0xfc29082d886e7 0x17fa16cc1930062 0x157a1dac91706be 0x3ec4c780ab1c36))) (q (q (w 0x102e03a8037080a 0x14840c988f306e6 0x6d43c2441f807e 0x174c1008033036b) (w 0x23cc01b823506e6 0x107c01f85210326 0xd5e0a38356846b 0xcc27d87910fee)) (q (w 0x148447980370402 0xb640c9803f046a 0x15bc1b785168403 0xb1e0a382c6846b) (w 0x1a16ccb230e5d 0x11443e8878106ae 0xdce018803309f6 0x3b401c887f1bf9))))))))) (q (q (q (q (q (q (q (q (w 0x14843ad8d8301ce 0xb0c01f82010c8a 0xdcc2288193031a 0xfc0c98b2706e7) (w 0x35473a441f8062 0x59c05185931696 0x125401984fb04d2 0x64c1b9841f0062)) (q (w 0xa4c01f82010c96 0x804325841f0f1e 0x32c6574293807e 0xdc0a38749131e) (w 0x1d420282930582 0x13ec3fa841f0f1e 0x80432581930066 0x6d2149c373007e))) (q (q (w 0xcc205841f0ba6 0x6d61b982770526 0x9a42c989d91691 0x35433689168817) (w 0x13ec39d891d0816 0xb0459185d3092a 0x125414981b5006e 0x64c018803306e6)) (q (w 0x6d617487188063 0x1192149c9cb0de5 0x59c216842b084a 0x1340c982771256) (w 0xfc10086450062 0x59c163803682cf 0xcc3fb84fb00ea 0xfc10086450062)))) (q (q (q (w 0x73443b80388067 0x17342908631009a 0xc40198791031a 0x64c01f82010c8a) (w 0xce0c48d648063 0x20fa01cc85f0759 0xbf4447403f84da 0x64e03080fa82cf)) (q (w 0xbf4449820183aa 0x37c13b810d102a 0xa4e01a8292858f 0x7440ea82030131) (w 0xa74135826d0526 0xb1c01b89d10532 0x149402680310b9a 0x80e17e88928133))) (q (q (w 0xaa40b78193039d 0x43412e88150406 0x264086c87b006e 0x1343c8852501be) (w 0x10b422887dd0062 0x64e67b80308133 0x26604c84510fba 0xf4a101c48f18c9)) (q (w 0x4343c842938632 0x1f7401880df009a 0x37c4b3852108a2 0x203c01884510fba) (w 0xc467b8790821b 0x8021b9c4510fba 0x732100c26b1a52 0x33c3798893031e))))) (q (q (q (q (w 0xa5414c8a0705da 0x2302100c7790402 0xdc100865504f6 0x172c0268099058e) (w 0x37c229810d0b9a 0xdcc01884510fba 0x317c02280fa8133 0x67c06580c501be)) (q (w 0x37c1548c950632 0x3dc01884fb04ba 0xc2022c03101be 0x15142fc410d9ace) (w 0x30c07d865f0d9a 0x19b43a0830108ea 0xc406f8b9f0eda 0x1102100c037058a))) (q (q (w 0x30c0188af9033e 0x8043a08303018e 0xdc162876d021a 0x35d4162876d101a) (w 0x2642928045006e 0x4362bc8bac808b 0x199a100c2fd0fa9 0x3fc08a42c79502)) (q (w 0xc066138036822b 0x105c5d182890c25 0x23f2144c5df0902 0x3c5e843738ba6) (w 0x1c04483863087a7 0x102e1ae83430e16 0x1e2a20fcd190f1d 0x158c47e44239946)))) (q (q (q (w 0x109e1818736884b 0xc422881990f9d 0x2c44018419988a6 0x1c2c2128ca48897) (w 0x112c4358d7701a2 0x2642e980310066 0x114c29082c50eda 0x112c14b4033806e)) (q (w 0x26401985c312b6 0xdc0cc82c50eda 0xc422887cf01be 0x22d2019c4530fca) (w 0xb14090854b0eba 0xcc05c8c070c96 0x11443e780370fca 0x11bc340403388a6))) (q (q (w 0xf4e00a83d28333 0x37c27d8c450ad5 0x394436686990062 0x64c397866d1cde) (w 0x64e019803101be 0x161404c83730fb5 0x2e642b187d707d6 0xdc0188193111a)) (q (w 0x1f6a0c9c4510066 0x2642288c151666 0xcc018876d157a 0x64c2928037058a) (w 0x114460a87d686e7 0x64c29280330062 0xab204cc09906e6 0xdcc04c8617008a)))))) (q (q (q (q (q (w 0x1a0a019c0330326 0x3f417c8a4d034a 0x226419c82ef112e 0x1cda022c25d0636) (w 0x12245a640999072 0x20e439c41938902 0xc441c8032834b 0xdce0b78c1a855b)) (q (w 0xab622882ad0e6d 0x1b0a1f5c2fd0a6d 0x3ec07b80670db6 0x13ec67b80df04ba) (w 0xc60198031055a 0x5c435186071951 0xce12e80df0552 0xca156c6a51a69))) (q (q (w 0x1a8a019c25d1032 0x97440c888f0c0e 0xb161628036884b 0x382a0edc31503b5) (w 0xe2a20dc41b095e 0xb8c2f4444b895a 0x117653b803685c7 0x37a2232cb5d0f1d)) (q (w 0x284c01b44998972 0x138e25c872a8993 0x13b603780cb01f1 0x2db2278c0c7143d) (w 0x118619c833d08c2 0x79c0408b530211 0x66c07f801f13d2 0xa340938b6d02de)))) (q (q (q (w 0x1ae42308313063a 0x28e435286c90d9a 0xf0c1cd85c91ca2 0xf7c07fc72f0f0e) (w 0x17c41ae836f06e2 0xf7e20a84b501e2 0x1862194c3290d29 0x21b401b851785f6)) (q (w 0x145c150451d8182 0x1b842d6803d0f0a 0x1bf43c880a90ad2 0x2a9413386930cd6) (w 0x24e425e838f0d5e 0xe04545806f00ce 0x2ac41a484450706 0x11a427d874b0a3a))) (q (q (w 0xdd4219835d074e 0x1cbc23a878f08da 0x1e045ae8870874f 0xe9e018878d074e) (w 0x145e17d80c90c31 0x29c40f984e70f09 0x2cc434a800b0692 0x1e442ca8ab10922)) (q (w 0xe43c78add1c6e 0x139e3a5833f0672 0xd245608b530705 0x38dc3c88ab115ee) (w 0xbb420f8a6b15ba 0x1e2c260835d0e96 0x13141ba836f07da 0x14742738031074e))))) (q (q (q (q (w 0xdbc1ba8517006e 0x1e2c260874b0866 0x13141f4872f07da 0xddc43844e7874e) (w 0x130439784e70f02 0x1e341d384c507d2 0x187c22543778062 0xe9e3a5875504ce)) (q (w 0x1b2424f861d08c1 0x99c3c5444b9ca2 0x139e3a588d50f22 0xc4c3c88b3108c1) (w 0x139c3be828d065e 0x2ac4224886d00ba 0x1d2c1bf84c508d2 0xd741bb87870b92))) (q (q (w 0x145c01b8e51091a 0x21c43c0878f0e5e 0x3fc3be44498692 0x38dc3c8837111aa) (w 0x3543c58ab115ba 0x112407e80fb0182 0x15c1ae874b0692 0xdc246878106ee)) (q (w 0x1e3c438872f0a2e 0x1a6c265855881ff 0x124459888d50896 0x19c49c8add0f22) (w 0xdc07f83831516 0x1d2c3978e510a2e 0x1e3c1ae83770f0e 0xaba07fc8710f02)))) (q (q (q (w 0x165406a828d07be 0x118407b87910626 0x11b43648aa5074e 0xddc3c385c906ba) (w 0x316c43887810f1e 0xfa426084690f16 0x19c03780ff0986 0x2b2c07e428d8e5e)) (q (w 0x1304234828d0706 0xd74438878101fe 0x1ae4556835081ff 0x11ac1c786a50cd6) (w 0x2ab42ce428d8982 0x1aa433081bb0df2 0x2a24536879f0d02 0xac055828d097a))) (q (q (w 0x3f407d833307d2 0xa362658383070a 0x6ec37c81a30a8d 0x1aa432f89bf08be) (w 0xfa41f686a70d02 0x13145448a6d0f3e 0x132c5ae80f500ce 0xddc3c380ff051a)) (q (w 0x2d7407f41a386ba 0x1be4697854686e3 0x1aa434c8a1f0376 0x1e7c1f483ed0d02) (w 0xdc42628a8914da 0x1bc26581a301ee 0x1e1c07f828d00ce 0x3fc16c835d06ee))))))) (q (q (q (q (q (q (w 0x15d45ed863681ff 0x6ee25b8b2e8347 0xc4c3bb827b0ef9 0x1e0468c8b910672) (w 0x22743be427b806e 0x1e2a146c0d501be 0xce418986390c8a 0x1234448841f0f96)) (q (w 0xdc3c7827b05b2 0x7c44fd437188a2 0x108c1898cf30c8a 0x1df457c841f0672) (w 0x124c36483710582 0x2e7c16c848d1122 0x114401b87810e96 0x1cba16cc78f0746))) (q (q (w 0x25ca1b8c2fd12ee 0xb621bbc2fd08ea 0xda16cc78f06e2 0x25dc13d43719296) (w 0x1e3c2288d190e5e 0x108e25a838a84f7 0xda224c9810f21 0xa34411426d84da)) (q (w 0x12340188787006e 0x10140dc80fc851b 0x1304238811d01b2 0x180436641b9973e) (w 0x47406c81b90cbe 0x12345cf84c108e2 0x117e23584c08373 0x9ec3c781b90519)))) (q (q (q (w 0x197a0dcc4510f02 0x19145dc427b96d6 0x19144438634851b 0x12f626088910ae6) (w 0x178c32289710c71 0x1e0425e838b0892 0x119420f872f0f16 0x1e3c16c84510372)) (q (w 0xb662a8886e8373 0x375a1c5c32f1165 0x7cc68944498192 0xbe40ff833f11a6) (w 0x55e0ab803688cb 0xda14ac295006d 0x206c01b42998532 0xa5e14b8036897b))) (q (q (w 0xda160c2c1006d 0xa7401b429b8536 0x33e0678036853b 0xda068c0d1006d) (w 0xafc01b415d82ba 0x9a61348036857f 0xda187c277061d 0x9ac01b4287850e)) (q (w 0xc2e185803684d7 0xda0afc15f006d 0x59401b416382c6 0xb3613b82cc82cb) (w 0xda164c2770591 0x21ec01b430d861a 0x1476491803689cf 0xda290c947006d))))) (q (q (q (q (w 0x24ac01b45258b26 0x150e47980368a67 0xda2a2c945006d 0x22fc01b455b908e) (w 0x15ae4f180368abf 0xda2b7c9d1006d 0x2bbc01b458595fa 0x164e56e80368b23)) (q (w 0xda2cacaa9006d 0x1ddc01b459b9692 0x16be48180368b3b 0xda2e5c8dd006d) (w 0x21b401b45cd987e 0x181e64980368c07 0xda315c2771341 0x342c01b463793ca))) (q (q (w 0x198e52180368cab 0xda337cd2b006d 0x37fc01b46779aea 0x1ade6d480368d67) (w 0x26a361cdf7006d 0x9dc485409b84ee 0x185630a80368dcb 0xda377cdeb006d)) (q (w 0x195c01b46fd90ea 0x82e10580368caf 0x36f2387c27711b5 0x21ac01b471384ee) (w 0x1cc661e80368e57 0xda005c00b006d 0x9dc250446388c6 0x128629a803684ef)))) (q (q (q (w 0xda29ac8c3006d 0xfc01b43c18782 0x28e0518036807f 0xda1d5c3ab006d) (w 0xf2c1c240378512 0x39c38042898792 0xec427c40e781da 0x291a076c54d0b56)) (q (w 0x9ac2e343b18196 0x15bc27a43cb8bca 0x4b6179812c8bcb 0x19433089bf1c41) (w 0x289418b86950d46 0xcd41de42f39ca6 0x1d3e0fc88668e6b 0x12b62f184ad0c69))) (q (q (w 0x1a31ac8890fd1 0x504664475d8016 0x2241f780268ebf 0xebc2a34027848e) (w 0xbf42fb88d30113 0x142e598850a87df 0xbf42e98a610bed 0x1db655186808ec3)) (q (w 0x168e4af82dd0b45 0x33041cb81470111 0x124c01c408983b2 0x1e0c20f872f0982) (w 0x16c42fa40398f02 0x321c2a580b683b3 0x105c1e9448b8916 0x161c4aa43d38832)))))) (q (q (q (q (q (w 0x16c36944179166 0x153c0b184f880b7 0x1dde53089d48da7 0x1d0a070c0e10141) (w 0xbf405a477b88ea 0xdde1bb88108eff 0x5d61de80c302e9 0x1d0a036c06d01f9)) (q (w 0xe43c7478592fe 0xbec35b81208073 0x1d2c5df83130672 0x1e4235bc0910f1a) (w 0x1ade3be86b719b2 0x16ba105c2c10415 0x79c2448409061e 0x2efc4a8849903be))) (q (q (w 0x1d2c2f588710f1a 0xe2204c781065e 0xe625d878f08ea 0x2efc204861f0931) (w 0x17ac438878d0062 0x1562204c781065e 0x30c24ccdb3093a 0x216c1b187510996)) (q (w 0x2ee431d8563059e 0xa7c20886490f0e 0x1e0c2558781065e 0x113c3c584090072) (w 0x7fc13244118e5e 0x17ac20f85f7037e 0xce418b831d0ba6 0x21c42f5849b083e)))) (q (q (q (w 0xca6194833884cb 0x1566121885b0e21 0x156467984110ef9 0x1e443248baf059e) (w 0x101418982390652 0x1e0c12c83030672 0xb3e39788711646 0x7a208c649175d)) (q (w 0x2dac24c45598202 0x15b43c38363029e 0x1e44324863b0ac6 0x1e2c167848d04ca) (w 0x22c419c83130432 0x21c4048872f083e 0xed2132c44f0f02 0x11c33542cf8ba6))) (q (q (w 0x10cc01c872e8933 0xe613287830122 0x11ac0fc8ae70ed9 0x234c6a9833f08e2) (w 0x16be2e982fd112a 0x108a388c49108bd 0xf1c5914423895e 0x17dc2ea84c5075a)) (q (w 0x1cbc20f83ad88ea 0x107e2f582650f06 0x1d464c2848d0c15 0xe9e1d387551c6d) (w 0x1db639780390a2d 0xe43c083a70f15 0x2a821d3c41f0f1e 0x3ec2f8865f091a))))) (q (q (q (q (w 0x1e4e46a80ff0efa 0x3d4517804b15a9 0x30406380c30f26 0x23543be83df1c6e) (w 0xe43c084150e5e 0x9943c183a70f22 0x7ba3c9c41f0f1e 0x184c34a85e103e2)) (q (w 0x6443c3855f08c2 0x1b24370805f032a 0x2a41f4837d010a 0x28bc26183ff0aa2) (w 0x2524033848d0846 0x3c407b806100de 0x1e4c07e8e510be2 0x1df41ef8a391c6e))) (q (q (w 0x1e443c588d501fe 0x10543a5876d074e 0x107c3c780390f02 0xe639782650f06) (w 0x3fe01c84510f19 0x1ada0c8c03905bd 0xe43c681b90812 0x6443c180ff0f02)) (q (w 0x4841dc878a832b 0xe43c681b90f02 0x1e0c07f81951122 0x16820c8c72f0322) (w 0x22d471b83d907c2 0x192c0c885270a96 0x48401c878d0f16 0x38c207fc0ff0f02)))) (q (q (q (w 0xe43c680ff0372 0x3fe32588b48073 0x64653282170e41 0x388a0cac56713ed) (w 0x6e619c833f0432 0x33ea132c4a907ed 0x165216fc7bd0062 0x16d4270813f12b6)) (q (w 0x1fcc409831b054e 0x1cda1d3c09101be 0xe9c1dcc7dd11aa 0x12144e188850a7e) (w 0x9d41dc43a788a6 0xe9c327864d0c86 0x1dc4359881284eb 0xce418d848508a6))) (q (q (w 0xee6229880a874f 0x2441dc82ed074d 0x2e943eb43a784ea 0xc6c3ee86430956) (w 0x1d6c2af83390626 0x9d613a82ed074e 0x26422980df0f09 0x26413a43a784ea)) (q (w 0x1f6213ac3a70122 0x15442d343a788a6 0x378431586108773 0x398c2f943d98bba) (w 0x159424d83ce87bf 0x19bc01c43c98792 0xe040108498879f 0xc6c1584021870e)))))))) (q (q (q (q (q (q (w 0x35c06d865a870f 0x10260258a2e87ef 0x1f3c2938213000d 0x28ec1ef441f88a6) (w 0x3fc2a58d068847 0x67c22987cf000e 0x2c2a230c41f0426 0x1eac2308499827e)) (q (w 0x1f4c20f82130a86 0x43a20fc64b0062 0x3dc728806f143e 0x2643d5410f81fa) (w 0x139c20f803918ba 0x107c01c852d0c96 0x107e29b87dc8133 0xdc204cc0990fad))) (q (q (w 0x6d21b8c59d09ca 0x121443282ed0252 0x2fec13a41b58c9e 0x9d43d54461890a) (w 0x126c55d88648937 0x1eac23087dd0636 0x1d92230c64f090a 0x177c4c780c11176)) (q (w 0x12140a68ae30072 0x6d401c449b8c9e 0x2baa0a6c49b029a 0xe3c194812d14ca) (w 0x174c39f87110d92 0x7560ea8038836b 0xe2194c13f0529 0x153c2d3415f82be)))) (q (q (q (w 0x7460e880388937 0x144c1ae816f11bd 0xdca254c0df0a22 0x32ec155837386ba) (w 0x37c2548afb0626 0xf4452744a98ada 0x16c44a784e591fa 0x112410c80ba89cf)) (q (w 0x3dc19f80430672 0x112606482fb01fa 0x2a722cac0910e6d 0x216203fc54100fe) (w 0x2443d545a18bba 0x17ce29488528b63 0xe2308c8e3000d 0x190e38080df12ce))) (q (q (w 0x193629f8a4b037d 0x9d43b88c5d0ea5 0xb3a337c0910242 0xb3e33a85ff06c6) (w 0x354c1678ae718ad 0x174c525891d037e 0x1c2472a8038859f 0x1b9c1d182ce8bff)) (q (w 0x1c041a9866f0dda 0xb3e37d8341089e 0x354416885b0e2d 0x114c3e48509057a) (w 0x1bec1db81390276 0xede1a082cf0ef2 0x190c67e8e790e11 0x258409c83b70e0e))))) (q (q (q (q (w 0x192422787010722 0x1bec1a082cf0ef2 0xede72a8708859f 0x1bec294851b0bfd) (w 0xb3c1ad45ff8692 0x26e432686ec8c87 0xd1c37d8527179a 0x193632183411582)) (q (w 0x292c2ff87a91371 0x17fe1a080910dda 0x1c042ff864d0ee1 0x17fe3218341089e) (w 0x142420889b70741 0x17fc3bc84530f92 0xb3e1a086fb059e 0x1bc424886750cc9))) (q (q (w 0x399a284c54914de 0xb6c51885090752 0x133c54e8b0703fa 0x1bcc37383490e12) (w 0xb3c385870112d6 0x22aa1d4c3410eea 0xcf4310888114ca 0x17441e683a3143a)) (q (w 0xea427d890f06b6 0x1c044b586f30692 0xd043ba82cf0e16 0xe45e483828747) (w 0x135c1ae8717122a 0xd241a386fb0a2a 0x1c2c1a081391582 0x300400343a9859e)))) (q (q (q (w 0x1bec1d485230072 0x1c2c1d186e70692 0x25e400d43cd859e 0x17fe42f845e8a93) (w 0xcfc12386ad0d5e 0x7f41a082db1496 0x265c54e8541160e 0x1c241a484d7099e)) (q (w 0x1844167870b0dce 0xd241d183cd0e12 0xe8e37382cf0e16 0xf3655187111605) (w 0xeda308c5d3092a 0xede1d183490062 0xc4c06a82bd0595 0x300423f896703c2))) (q (q (w 0xedc0cf81390276 0xd240cf81210dda 0xede1d186e70682 0x35406f82bd0ea5) (w 0x1e22321c1390276 0x148c38484cf132e 0x80c07d8061039e 0x8642a086110c86)) (q (w 0x24d4189823b03f2 0x1bb4525847f067e 0x2b041a486fb0122 0x1c2c37383410272) (w 0xedc01c83a3059e 0x954039871688ff 0x4e45608061039e 0xedc01c86fb0a5a)))))) (q (q (q (q (w 0xede1a0847f0ee2 0x1dc401888210e11 0xe8c1db834108fe 0xb0c2cc8ba08747) (w 0x33121dbc7531b26 0xc4c32288b3051a 0x292c29b8c950ef2 0x1bb41a084510e02)) (q (w 0x2b041d18527179a 0x4e41db86fb068e 0xe8c29384f30682 0xa3656083470df6) (w 0xd242288e550e01 0xa3401c80310e12 0x33641608752851b 0x191414686f303c2))) (q (q (w 0x114438082cf0e16 0x149c1a38ac1179a 0xede37d83410746 0x1c1c49381770071) (w 0xd8c0f08543058a 0x2b045e684510e02 0x1c2437d8527068e 0xedc1d183410062)) (q (w 0x146c1d4428d851a 0x6a1d4c3a30df6 0x21742fc43b78192 0x14fc1db829b05da) (w 0xb3c38580c10276 0x1c2a23fcac10682 0x17da2ccc2cf10ba 0xa6c17685990c36)))) (q (q (q (w 0x10541a0813b1582 0x1754619867a8b33 0x19ac37c838f08d6 0xfb42cc80c50196) (w 0x2bd4380836106ce 0x14a401c8e55122a 0xea4384847f1372 0x1c2c1a486fb0182)) (q (w 0xd041d184d5059e 0x9544a081ce86c3 0x4e44c780390a52 0xd2437d84d70e2e) (w 0x1c2c1d183411582 0x17c2167c361059e 0xf7c14c82cb13ba 0x263c4b380c10156))) (q (q (w 0x1bcc48a835d06ce 0x1c2401c841512d6 0x1dd41488d710dd6 0xd241a386fb059e) (w 0xd041a9813b1582 0xa3614687c90746 0x1c03a890d0e59 0x4f4219844f0e16)) (w 0x148c039051a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1026874047126208553),(5,127008962437172),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(15,32987295203333),(16,1842016232623218706),(17,3691421701),(19,413828221588305785956144592261692193292293),(23,62871669742819887916654734),(24,2040039),(25,4612077863484497764393),(27,76473265994285508910686260),(28,1376296),(30,1031445275376517253),(31,103365100068916),(34,4685932392124344598534),(38,17047003262),(40,855785096552194183),(43,15436669071),(45,896320791733747847),(47,7305658333200229924999),(49,1476534279),(50,5838807047),(52,26391030841351),(54,2751627269),(56,2751627281),(62,274744867983343622),(63,563017030543646797),(64,1459221259547115524),(66,8707854109071897665669),(68,13429792686745225437225),(72,16979533911),(73,77380661434360920393834616),(75,9335178533711067709628),(76,139104932773974),(77,139103723774005),(78,1819487788119498793),(81,1134989028707237940),(82,828762947890700311),(86,549493036112060435),(87,3505268729207736336405),(90,563009331076177940),(91,8707908163813708087502),(92,138555176222816),(93,18135842856281024290144260),(94,1220649),(95,255033179546539802133392449540),(103,10000425012),(104,10000310324),(105,572013234279079976),(112,71636529450414700315607172),(113,47832447131655),(115,963870935705747542),(118,77380144830940816575168676),(127,9335174030110769250472),(129,118210050556051),(133,563017030140936269),(134,9445881510652964102334),(135,572010482681225236),(136,26642382866),(138,698108523804073996),(140,4612122919274128252969),(142,3579073722099972874262),(144,139103523110999),(150,224858516987950),(151,136347495342088),(152,722988116472100183356878151684),(153,9445881522747390787746),(154,51682885427238),(158,139103590449315),(161,463926289976598566),(162,727939572700690847966047551493),(165,558512881160347676),(166,9335137994716412035158),(167,4058747614811174461495),(168,10773132750418941878276),(169,10773348923201055662084),(170,1035927981531652233),(171,95119098552372),(174,92919806599220),(175,125905154768936),(177,125905692565556),(178,125905155432500),(179,68723168157716),(180,1026915284316102788),(181,69825498636367),(182,1040449725517127830),(186,1842190506491453469),(189,572013781216280623),(190,60480052191239),(191,10846928735012546469894),(192,274853519207667371243443904518),(193,10847144912193109417990),(200,572017632728195119),(201,139104328851662),(202,572025879065509935),(203,819750800968704134),(204,309513120224685489812387758109),(205,1035923583082487942),(206,1035927981531652230),(208,131949784735838),(209,77380661420846272885686447),(210,123151745212469),(211,9371765713852779126825),(212,1031446924644434117),(215,55528894357545),(216,238717171281338376),(218,572025878662987793),(219,1044962115666501687),(220,454896551270187014),(221,9445881516149850865826),(223,69827377856572),(224,1144014921807151157),(225,224855966539780),(226,450567),(227,55531914666061),(228,77077913376038260135559344),(232,8560118003803140194344),(234,8560118009300698333224),(235,463926292795170823),(236,68726724984883),(237,213859239911468),(238,4648863265240792809516),(240,138550814466100),(241,6715186868708939849782),(242,5172633488774476053746941877870742),(244,1040435979809603719),(245,77380661420770396583018551),(246,6789226047682825166935),(247,102266259734690),(255,892973),(256,562984041973194793),(257,53332421566486),(259,30226355566146062412652552),(260,1148550411634647206),(261,9408979025199075967028),(263,572025878663061551),(265,117653515968553),(270,255033179546553311831286497284),(271,218256749535255),(273,30240126828564),(274,56629546967087),(275,68725651234869),(277,572010482681323549),(282,8892375605649576943782),(283,13221855373),(284,222653050929158),(287,4161134609),(289,8388976657),(290,68722228437009),(299,38084963802046451186876460),(300,6308945939),(306,9445746396615620690065),(307,9408979020803647176866),(308,12282388532),(309,12550823988),(310,12013690932),(313,1013423728363749521),(314,1139536065151549495),(315,10000326709),(316,463924643527835657),(317,218259971039241),(318,6778568709),(323,101716839276596),(324,69827377618952),(325,8389402701),(326,108311694327940),(327,1783495275319754793),(328,76472490947271347802259588),(329,2324537478207896879120),(330,846777896962129972),(331,846777896961998900),(332,828760198978109492),(333,846774597487591476),(334,846777896022474804),(336,88255311515560969450618884),(342,3689754181594427990020),(343,126457663250599),(344,572025878998401077),(351,101717107875892),(352,136901614297140),(354,136901614182452),(355,14942047368181589360646),(356,136351858475061),(358,136351858360373),(360,16106561577),(361,33539064520742),(362,38085258900412034638528530),(363,15717548459156403866714118),(364,1139543211977056444),(365,6913040431),(366,105016045478050),(367,981897982155620454),(368,4612122918174818156604),(369,1144052860663316669),(370,1085469776657268881),(371,124258908332187),(372,4026867729),(376,69822679679005),(377,4685864842527376744477),(379,4685909895565073858569),(384,84672462872628),(387,8154118479801356361781),(388,37478951172067865758367772),(389,139100906020916),(390,139100905906228),(391,103916332482613),(392,139104328794233),(399,69826370822199),(400,131949717823575),(401,38484316323845),(402,136347495342121),(403,1148522920622260386),(404,846777896961212453),(409,6510190600),(410,5838708755),(411,68727664525357),(413,2545884884747113611270),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,567510184340676663),(427,459422690953306153),(429,125358017388676),(437,69825297080375),(438,12027736550504988786756),(440,9187559517083812266036),(441,9408924972660919164967),(443,76171476761267483099504660),(444,126457663250566),(451,572025878998343733),(452,13503588675189469831246),(453,140754602909879),(455,224306412503116),(457,923326993851793540),(459,68726724976693),(460,932334193106534532),(462,1787976885586771972),(463,986377388634980484),(464,119860593524899),(467,123709420404822),(469,1085494519158644788),(470,68725986787357),(472,29140413915141),(474,172884214057994752155053207096002064269356),(475,657599221733957653),(476,77380587593335930254631088),(478,1787976883573596178),(479,572025878998401084),(480,8560320677882342178868),(482,56630687965263),(484,4686036001306335371334),(485,1148542163887808564),(486,314474553411792001817219809324),(487,1031427681042202664),(489,14161658060),(490,828762948696850452),(492,633902378470248625024443858997),(493,9408965495159814340742),(497,131957436235919),(501,69827377422389),(503,13429792702690895503404),(507,213858702778372),(514,712711),(515,131956429430928),(516,3173159765939943784452),(517,4706091024053079385222146354610231),(520,1148550411231813822),(521,1751949738842415122),(523,9408965510005771690174),(525,1126020867820282043),(526,986406527840714899),(527,1144031958868131895),(528,77078356174386844823765014),(529,4685936894623655165970),(530,37781145733485025370161193),(531,117656133484605),(538,6715186853315105701929),(539,2140043014223769698320),(541,9408956492909435781240),(543,1148555906038005812),(544,26296350447140000023855108),(548,3557007364),(549,2251602510973384617794787112173597),(558,63475837256996001871011892),(559,68725987065947),(560,9335137992516650319958),(561,9335083923479846879284),(562,8389042221),(573,4575211414528572620828),(579,633902377990552206066352316566),(581,596757225082708654579682754764),(588,90716621955113),(589,77380144857962414540718253),(590,162179911401478),(591,4649007398023202455628),(592,1031425481684066356),(593,140204712419449),(596,77077913376038259933241399),(598,1153061708313092311),(601,968389382498730167),(606,855785096552300596),(607,1080982120351064196),(611,13503584172140067930182),(612,846777896961876020),(613,6912786479),(617,15436906723),(619,6510116881),(621,9298127387684947132540),(625,9408771827179080302737),(626,314473645979548500905083387948),(627,314467599874544267026697142316),(628,490925348289355796),(630,3556950021),(631,999917328869752873),(632,1787959290582196245),(644,314474250700721743447384768556),(645,1002769819828053696521164931116),(646,319495),(647,572025875709927444),(651,5771796509),(652,88859811125191751070040070),(654,846777897297674292),(656,1121499673590530100),(658,828762946817654836),(664,1116992771199787049),(665,1121496923536261172),(666,828762947891413044),(667,8523317303),(668,47832446869511),(669,14811038588914363713847305),(670,68726255362056),(673,1153058409375260724),(674,828760199582089268),(676,5387052824449413554229),(683,37480279499793302372859932),(684,85232590967012489961816069),(685,9298019301845458124852),(686,1085494519158989007),(687,1139514621251829812),(688,140203706269883),(692,13503588686185123004494),(693,828762948495392820),(695,1022418281489924148),(702,9408839381171007447110),(703,1080995317645164718),(704,1139537163924217958),(705,1144045712428351662),(706,77078356138423475189858356),(708,9335137992517187502225),(709,1139536064412590180),(712,1148557009375043636),(713,9408979020803176939572),(714,139102583201820),(715,8892371100950639263949),(717,81922609283100),(718,1121500773101920308),(719,59928820097061),(720,1153061709319610556),(721,5192928284428313665725987443679394),(727,69827377766453),(728,1139528365683712054),(736,124809335308436),(741,828762947757178932),(742,9445872508950931677236),(754,70126147029240944149037108),(756,1144052860663316666),(758,37782953708079925550268453),(759,631424986791600399434116333730),(760,999917328870719671),(761,9335137994716478996649),(766,999917328870793351),(767,68725987041340),(768,6510272591),(769,896305396288897076),(771,990907379896852532),(773,999917328869752840),(775,69827377602630),(778,633901773380099974109601497140),(780,47283026960404),(783,140204713058509),(785,136901412257846),(787,9482775003198496850098),(788,1157563659545428159),(789,12685008949),(790,31131795439656287464644612),(791,1117016417478754424),(792,127558852305022),(793,139103053660256),(794,138546787385430),(795,626473526762809309505466318900),(803,8191250689517230866567),(810,77078356138423477672886324),(811,1044961019980455988),(813,213856219611140),(814,47834259308599),(815,26642366473),(816,218254266122244),(817,1040432130579152948),(818,213858904293420),(819,222652312633348),(820,3318039),(821,224851335888900),(822,53332153065494),(824,3350799),(825,3252501),(826,8523595835),(827,9408979025202364358708),(828,3350805),(830,3252503),(831,9408924972111030304974),(832,3320765255823988736044),(833,30829748429675369062522886),(834,9371765697909122326582),(836,3350811),(838,3219749),(839,3252517),(841,3350821),(842,222109872152620),(844,3252519),(846,3350823),(847,216057927548972),(848,14646976032994075500562),(849,217707194990636),(850,213861052039244),(851,222105241501740),(852,224854020571180),(855,216060075294796),(856,220458121805900),(858,5639193238710747512046143391571986),(861,3252549),(862,3318085),(864,68726255132717),(865,9335137994716478775348),(866,3542180230654153293840),(868,222657145061452),(869,31133566358615309953417220),(870,217709342736460),(871,1801492083522560018),(872,1837518131762454546),(873,8892375604548789968948),(874,8560329651539981877303),(875,274744867983368198),(876,3318097),(877,216057591799814),(878,1002769818758124531896023425045),(879,828762948495523990),(881,3542193746400837730332),(882,633901772789628503021510115381),(883,1026900988382969956),(885,139102583545977),(886,1134987379439861884),(887,77380587593326032367927348),(889,1143994578694602878),(893,131951194325124),(894,101167351103496),(896,963850593599782998),(897,117653515968533),(899,819735405523927094),(900,1035908187637710950),(901,1008886589873487968),(903,616566985794377865345715175477),(905,851272699623800885),(907,657604719426961424),(910,572017632728301606),(911,77380144848943670346965168),(917,103366442246196),(920,9408979012556504358964),(922,218258896920605),(927,68725986926609),(932,3557064723),(934,55531914207237),(935,55531914272813),(936,7933045760948537794568),(938,1148557009375387855),(939,3691372566),(940,9408884439714182652111),(942,8523219974117707382825),(943,490921499461754888),(944,7895778489426351145013),(945,7932987261437885997188),(947,180229),(948,8388976681),(949,1148550411634614491),(953,9335137996365679403184),(955,7895778489427089432662),(957,1116961435118477405),(959,68726724927508),(964,38084963802053049397657676),(970,138546787049525),(975,217711691661358),(985,56631426015279),(990,1117012568181407864),(991,8560329705973257527465),(992,139103053660188),(993,77380144857964065217847501),(995,76473708756679523212951740),(996,1116972980930379896),(998,77075810226508334890238102),(1009,47831507435527),(1015,140204712927415),(1020,15089900570890291265540),(1025,3320765255823787220996),(1026,1148550411634647175),(1027,441403896880578610),(1035,56631157776466),(1036,562979093835259945),(1041,56631157776406),(1043,1071984270166614182),(1044,77380661380303427321823394),(1046,180241),(1047,1148522920622260345),(1048,1135011021490184339),(1050,631425288912419899384035377314),(1052,3691421725),(1053,15053106167432971141196),(1054,119859049816219),(1057,60480052568134),(1058,56631627628551),(1060,1148557009375428796),(1061,16912982191),(1062,77380661380308377741394082),(1063,1148519072331514006),(1064,1148519072331612310),(1066,34088551809046),(1067,55528894136325),(1069,1148550411231920273),(1070,5387052824449413554269),(1071,68725852823612),(1072,8052423649890302003911185842356228),(1084,1148557009912398008),(1086,1139547059999326328),(1088,69825498669118),(1089,9335052421375286984858),(1095,32989040254996),(1097,1450044),(1098,69827377725500),(1099,8523276336),(1100,69822679760934),(1101,454896551270432809),(1106,250093509938992629767251050502),(1108,507949),(1109,4095636601008770613294),(1110,13221101638),(1111,4161200150),(1112,8389001245),(1113,140754602909886),(1115,1148550411634614455),(1116,1153061709319880926),(1122,1823988087601127430),(1123,14027382852),(1125,137454121574547),(1126,250093509938992619872183500836),(1127,631416522429119541329473060934),(1128,68725986951197),(1129,68727664902197),(1130,8523276317),(1132,32989040255012),(1136,138546988941367),(1142,633898146676441616215547707565),(1143,1237000),(1144,9445818464106941382829),(1146,8389115957),(1147,5192928284126082183797983338430668),(1148,1148555905367113890),(1149,8389042224),(1150,69827176546359),(1152,5369282601),(1154,30240126844950),(1156,8855256880338264842310),(1158,3557007368),(1160,4021845109566949605384),(1161,1017933926738911410),(1162,4698177577),(1163,4686022489958167199788),(1164,125358352932996),(1166,68727664844845),(1167,32989308690452),(1171,47833453879334),(1174,6510313489),(1177,56628540219439),(1179,1143993478645817425),(1181,141304358969468),(1182,141303955308668),(1195,140203706245310),(1197,1220630),(1198,138553499295951),(1202,1044961022799282309),(1203,335894),(1206,657599221734547517),(1208,1564732),(1209,563000534983155732),(1210,57430765657755210121388052),(1212,68725986730013),(1213,819723858168168501),(1214,1148557009912471759),(1215,3557007382),(1216,69825498677335),(1218,6510329873),(1219,3557105693),(1220,138546787033129),(1221,9445818464106941358256),(1223,335892),(1224,139646432878633),(1225,55528894308390),(1226,495452589698629654),(1227,56631426146372),(1228,8892267488468502978696),(1231,9150553435095270719608),(1234,60480052568102),(1237,38387490413869084560539692),(1238,69826370789398),(1240,69827377872990),(1241,69823804758733514997424190),(1243,17114554531),(1245,1040432681274720431),(1246,391858250309730311),(1247,222653050953734),(1248,1153060609606820028),(1251,1148557009375502524),(1252,131955757473863),(1258,69827377856604),(1259,1085494519158849702),(1269,56631627538470),(1271,28715308972093318854197292),(1272,1148554810352271544),(1273,571983915489803958286568579094),(1274,126457864577158),(1275,69827377872958),(1276,138550679412790),(1278,138553900974141),(1280,9445881505701738938530),(1282,77078171666487937311948990),(1285,68726724984891),(1288,1548336),(1291,1148536114761842854),(1292,31131979875570177766735876),(1293,1153061709319749822),(1295,218256749289476),(1296,4685972948162437439538),(1297,1139540462862303411),(1298,2751700997),(1299,56631425687559),(1301,572025879535558743),(1302,572018182081609791),(1303,3173083187703512612868),(1304,56631426293839),(1307,4161200147),(1308,69825498669085),(1309,56627600588807),(1311,391851654649405462),(1316,1117015317564457080),(1318,69822679752751),(1319,4095636594410358423596),(1322,88255274414892394825711620),(1325,441397847553171511),(1327,68727664812061),(1329,1117010915222388856),(1330,69827176046639),(1332,1220616),(1334,8389361709),(1337,4095641094161963606038),(1338,100616454447133),(1341,1639378441399271473),(1343,9445872498499262005276),(1344,22542538678277),(1345,19042574141505591390339090),(1346,631425591586668718407550746814),(1347,9335178533710866424028),(1348,8389361723),(1349,6510207044),(1353,59380540940324),(1354,56631426277455),(1355,3691323399),(1356,222105040134173),(1358,59380540940356),(1361,69827176439887),(1363,968378385771675814),(1365,55528357437445),(1367,4021840609816753848364),(1368,120960709066900),(1370,309515537338333352333466976260),(1372,8523317307),(1375,1918587497101152796676),(1377,1237033),(1378,1148518522239115272),(1379,55528558764037),(1383,4021840617514677665836),(1384,77380144848951916751347888),(1387,572024229395554366),(1391,1085494518219399313),(1394,16644751457),(1395,8523849787),(1397,8523218991),(1400,981902380337037398),(1403,1783495277937418316),(1404,8389091383),(1405,1148548762098712766),(1407,122060220711062),(1408,4161232925),(1412,123707272921142),(1413,56628540153892),(1416,12684615735),(1417,9445872508951535780027),(1420,69827377741879),(1422,3726634149045816639508),(1425,68725987065885),(1426,819723858168496182),(1429,77380661366798129219485894),(1430,247720521440075782),(1432,1824027674583752780),(1434,6510329935),(1435,1148536114828992690),(1439,68723168157732),(1442,1144032512986611838),(1443,131949784735837),(1446,131956026753228),(1447,8389115933),(1460,130307430326404),(1461,6912925715),(1462,222105442828317),(1464,1085497268072390820),(1466,68726255534157),(1468,56628540227631),(1470,56631426162767),(1471,9445818463007429754929),(1472,7674638256168252850309),(1475,1139547611097505976),(1477,1148554810352246968),(1482,57430765657770606170251351),(1483,69825901289527),(1485,3468393257657849970692),(1487,68725987041367),(1490,9445881516150320775343),(1491,60480052543575),(1493,9445881521099398504670),(1498,1031445275040972933),(1499,1153061708313141438),(1502,140204713058479),(1504,68723033915428),(1505,4161085457),(1507,1080994217999245484),(1509,1040453574143393927),(1510,9335137996365948010660),(1513,68723033800724),(1514,5838921736),(1515,572025878663061559),(1520,9408852908469007302810),(1521,69822679760918),(1523,69824827285557),(1524,1135039063399170237),(1526,1117020816129425449),(1527,77380661380308926557970608),(1529,1148518522240155798),(1531,9335137994716412084412),(1533,1148557009375502556),(1535,1139547611097530552),(1541,30829748465705265861550086),(1542,69825901322327),(1548,1837528577726980174),(1549,9408924972660920205478),(1552,8389492795),(1553,88859848212345678522023942),(1564,563000534513369133),(1569,56630687973398),(1570,10847144930335655264275),(1571,10773348927599706152964),(1572,572013784035155990),(1573,68725986533393),(1574,1148555359436914863),(1575,1148557009912447198),(1577,69826371084375),(1578,572017629976780822),(1579,38386900045993434027507756),(1581,6510329933),(1582,1139547611097129129),(1583,30829305680793252013326340),(1590,1134986279256858705),(1591,5152328797761643523430703074508974),(1593,17531416839961858464342022),(1599,454892702778335252),(1606,1783478785128718412),(1608,77078245444448234050519202),(1610,47832917008437),(1611,454892702644117512),(1620,47832447131668),(1623,252556090025577527100190015492),(1625,38386604776471821335707652),(1627,29140078370836),(1628,55528357437448),(1629,47833453936695),(1632,68723436593188),(1634,125908712800453),(1635,572024229798355023),(1637,2545884884747247853574),(1639,1148550411634647238),(1643,1153061708514320559),(1644,69825498636343),(1648,1153061708313141311),(1649,56630687752233),(1651,3221561380),(1653,1085497268072390852),(1656,855785096552431751),(1657,222105577119788),(1658,69827377356839),(1659,5838921769),(1661,1035947774888738918),(1668,1153061708514443439),(1670,140200551743650),(1675,222105442885678),(1681,8389115963),(1686,105015642783906),(1689,118478530806414892184436742),(1693,14026309640),(1698,3557007377),(1699,1008906931979452512),(1705,69827176136751),(1708,1116993323036344440),(1714,8892375605650314879142),(1715,5838921748),(1716,1117016417612955768),(1719,9335178533710396661980),(1721,29319956398883712532529156),(1724,1139543212379906212),(1735,1135007721545826428),(1736,1040432131183337622),(1742,88255274419400942389723140),(1745,16644833367),(1749,596757225156310956348273868950),(1750,32988905766917),(1754,1148540514217672758),(1756,1153061709319626942),(1757,8818399452329718177942),(1764,9445881516149313994914),(1765,77078356138428975969394850),(1771,3557138452),(1775,67102135271651103980306574),(1779,2250741493062791380996),(1788,163857),(1789,1130507972356915350),(1794,1022421581367271574),(1796,47832447229981),(1798,100059182440469),(1799,1144014920800567422),(1809,3726512548007116963846),(1812,222109872128044),(1814,16712073312),(1823,136349106503689),(1830,8892267504412428337297),(1831,8523309085),(1832,6510190621),(1833,8523210793),(1834,56630687858729),(1835,56631627620431),(1838,67706413686979588818468927),(1840,8120967255),(1841,3557105669),(1842,3020234781),(1845,10847149437785720930344),(1847,53332421566493),(1852,1153061699252314167),(1853,224853684822022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3409e81210e01 0x1422148c6ed0522 0x112c23d42cf83fe 0x131426185010922) (w 0xb3c26f837f06f6 0x133c16d8a31038e 0x9540e785230e12 0x37e407e871700c2)) (q (w 0x10cc09c81370df6 0x128c379844f0e16 0xa3409e86e70522 0xafc14c41398dda) (w 0x1cb446a80c90ea6 0x128c37981390182 0x1bb414881370276 0x4e422887708273))) (q (q (w 0x26dc4be83a08273 0x114c385413b8c3e 0x4ec3798cd9027b 0x1bac3b88c5d0e0e) (w 0x1bec14881390e02 0x336437941398dda 0x317433b87070277 0x122a148c6fb0a5a)) (q (w 0xa4409080ff0a4e 0x2443de84530e16 0x4e41c98399073e 0x48207fc6ed0df6) (w 0x25fc00d41218e1e 0x48462e870701be 0x1bec04887bd01fe 0xe7c1cc828d068e)))) (q (q (q (w 0x3fe37681390726 0x4861a283430899 0x1c1c267866319f5 0x1b343498a1f0542) (w 0x11b41f4837f071e 0x48424684c10986 0x3f406a806f1ca2 0xe436186e701ee)) (q (w 0xe7c1cc8347131e 0x1c2c37d81390726 0x1c04376801b089e 0x164c379429181fe) (w 0x35407d865f15ee 0xfb4260848d0242 0x113c38586fb098a 0x3fc380801b0186))) (q (q (w 0xa44060843108d2 0xa3409c83450dda 0x31421186f28037 0x1c4c4c78709138e) (w 0x13dc01c8ceb027e 0xd1c37d85f30a96 0x1f042184121851a 0x130a148c0c10192)) (q (w 0x345c54e8b3106fe 0xb6c51881c7059e 0x1efc38342cf899e 0xb3c67d80450a46) (w 0xbec3e088490de6 0xe402181b905da 0x1b9c4c780fd01ee 0xe7c1a183470242))))) (q (q (q (q (w 0x113c38586fb0726 0x6c14880ff0e02 0x1bb409c83450732 0x179c20d401b851a) (w 0x39e07880e6808b 0x99207fc3910b2d 0x178c20b41218252 0x6e60188a848273)) (q (w 0x28120c8c21b0321 0x174c6a9421b8062 0xb3e32085a284cb 0x2b3a1a0c3690791) (w 0x133c42241f983f2 0xda6296803886c3 0xe2127c24f0071 0x56401c425184a2))) (q (q (w 0x55e0ab803882b3 0xe21bfc52b0071 0x147c01c43a18a52 0xea629180388747) (w 0xe2161c2c30071 0x92c01c425584aa 0x92612480388497 0xe203cc0790071)) (q (w 0x57401c407780ee 0xafe15f803882bb 0xe20dec1bd0071 0x61c01c4185830a) (w 0x6260c48038830f 0xe20c7c18f0071 0x56c01c418d831a 0x5860b0803882b7)))) (q (q (q (w 0xe20d9c1b30071 0xb1401c418b8316 0x7360e68038858b 0xe20e5c1cb0071) (w 0x73c01c41d383a6 0x65e0cf81968073 0x5a20cdc19f0335 0x67c1654169833e)) (q (w 0x1ee0cf807a839f 0x1c2a0cfc19f0599 0x1d7c0df42cb889e 0x12dc57f42cd860a) (w 0xf7e0af84f48793 0x173a20bc18d0a29 0x1f2437d83690366 0xa3422e89808367))) (q (q (w 0x106e09b83450036 0x10c436680c10221 0x28ac23484710aca 0x2e7c20d87491302) (w 0x1944322870b0de6 0x6c22887010366 0xb7c1a2813f051a 0x4dc1c98399073e)) (q (w 0x65a088c6fb0f92 0xe841ef4197845e 0xb7e4ea86f28367 0x15b431883430a21) (w 0xe4e37983470df6 0x325c66080491569 0x1d40a38993035e 0xe662a4801a835f)))))) (q (q (q (q (q (w 0x106e37d83a90725 0x25ca165c3990595 0x2c74557442385fa 0x97c42d86f304ca) (w 0xa140fe83af0e2e 0x108c3bf8df90502 0x1c0400d86fb05fa 0x6c18383b70596)) (q (w 0x7f41cc870a83fb 0xb144f8813a83fb 0x338c0fe86fb06d2 0x4ee09e80310e12) (w 0xb0409ec0750df9 0x1c1c2a183690597 0xc1e37d81fd0276 0x79c290819b0221))) (q (q (w 0x18a42f482e3056a 0x7841a2839f0b8e 0x9a416083070c8a 0xd1c37d813b0e0e) (w 0x1f24018801b0bd6 0x1144380411183fa 0x10da088c7c90222 0x884273413b94ca)) (q (w 0xa9e15382ab04c6 0x13141e3885f05c1 0x6c42e84c112da 0x1c02170c44f0e16) (w 0xd0a171c2e1036e 0x1c1c15f841703c2 0x6c2f5834705c6 0x106c37d83a903fa)))) (q (q (q (w 0x103454a878883c3 0x28fc32e84430c3a 0x133c5d3836301be 0x10343fc870485c7) (w 0x2dac1b18789098e 0xe3c0e1882c860f 0xc1c0f68c0d0d8a 0x9e415f838516fa)) (q (w 0x2dd413e82e30e0e 0x1c2426781fd06c6 0xb84380801b03c2 0x24045be830683c3) (w 0x133c1b18b750e9a 0x1c0400d83930e12 0xb8e37381e105c2 0x1bec5f688b708a9))) (q (q (w 0x78408882e10b92 0x1c1c17186f30dce 0x302c16386a685c7 0x3647298ae7123a) (w 0x1c04032898f01f6 0x1d400d85d305c2 0x2292163c4fb03c2 0x75c5b58341181a)) (q (w 0x14f41638709099e 0x1c0400d82e300ea 0x75e37381e105c2 0x1c0406f896703c1) (w 0x247415341e185c2 0xa9e2e9831b11fa 0x75e37381e103ad 0x1944c78ccb01f5))))) (q (q (q (q (w 0xe141d28075040e 0x2c38483631caa 0x75c0d9807509aa 0x1bec146834703fa) (w 0xb7a0f0c2e10e02 0xd0c2188ccf08d2 0x14fc27a8137068a 0x1c240608ceb0a36)) (q (w 0x7843838ce31952 0xb8438081d70366 0x1bec146834703fa 0xea401c401b8036) (w 0x56c01c4137831a 0x153c5b841d784a2 0x93c03c80a6840f 0x26f4657428d8106))) (q (q (w 0xbec6d68448858f 0x62c0f042df8192 0xb0c70282bb1196 0xcc42bd821a83c3) (w 0xb8e1d085a485c3 0x7ba198c5651085 0x13e21a1c2510496 0x2f4a1a3c54d06a6)) (q (w 0x1afc04043938182 0x31c061866b0733 0x10641a2804101fa 0x1dc426a80bd0862) (w 0x1f643fe807506c6 0x114c2418353089e 0x114c24180850e86 0x153440540bd87fa)))) (q (q (q (w 0x1d0a05ec453017a 0xbb416c8811048a 0x2f4392880b05d2 0xe4c40840bd88a6) (w 0x170409f815f150e 0xe8405b84f90b76 0xd4c1ca83910a9a 0x202c05e84530906)) (q (w 0x3fc40540bd88a6 0x2f62298395017a 0x37c32e84fd1209 0x96c14d42d98b66) (w 0xc4c2e189b2868b 0x27cc06a82bb0572 0xa40a94393831a 0xbd412f8cc10502))) (q (q (w 0x32ba12fc68d0d3e 0x3e4130862d0092 0x1d40a38c7f10ae 0x12c07c43959326) (w 0xbb414e4047808e 0xe7e18981b88097 0x25921dbc25503a9 0xe8c268816182c2)) (q (w 0xff61108682878f 0x172a224c18503dd 0xd14152444b82be 0x6341d481d2868b) (w 0xbd617a891e88bb 0x6a23dc6bb06a1 0xda45ff447f819e 0x27c2245c7e50907))))))) (q (q (q (q (q (q (w 0xb740e6449186d2 0x1e41db44c7856a 0x65618e819489cf 0x1600280c50175) (w 0x27ba245c2c30915 0x188442189b10f66 0x13d62e984cf1356 0x146c2ae8037016d)) (q (w 0xde2a58d7909a2 0x11321ebc3d70e3d 0xecc0d144fd95a2 0x15442d0860d0abe) (w 0xde457f41a38bba 0x142606a89748767 0x359227ec3d709f9 0x16aa288c3a90312))) (q (q (w 0x14561d0854f04a2 0x147e1d0815f09f1 0x9f41c283c5060d 0x133c1b1827916ea) (w 0x33142a6851e84fb 0x14a628d87c28a47 0x15b40e488f11069 0x1ffc67187b88393)) (q (w 0x54007801a8a57 0x561fa800f8032 0x5c006801303f9 0x10341d88b9a8033) (w 0x81a0fec8170b6e 0x56c279420782b6 0x15260ab851c8a5b 0x14d22bdc15d0531)))) (q (q (q (w 0x3ce15f818b01e6 0xc3615f830d0a91 0x12dc19780f1090d 0x74c0af852e890f) (w 0x1a3c37a452f8396 0x375c05f453582a6 0x34342c3863c817f 0x147c36985bb0376)) (q (w 0x6ee1d084b707be 0x33ca1efc45b100d 0xcfc19c845b8e9e 0xe3c364812d0a93) (w 0x1abc72b825e8b0f 0x17fc10c82470d5a 0xbf447a88fb08ca 0x165e16f87448b27))) (q (q (w 0x3a1f7c53507dd 0x192420885359166 0x3c1fa8bee8b33 0x19241d0815f01da) (w 0x16860a6827481db 0x1aac4df8df9048d 0x17061108c728b47 0x1dfa10fc21f01ed)) (q (w 0x33022e5c2f5155e 0x7742eb85d587de 0x91c39f85cb0196 0xce410c825f0d5a) (w 0x97e17e8465067e 0x157a2e5c6ab048d 0x12fc15a84c9030a 0xafc18687cd105e))))) (q (q (q (q (w 0xb740e544bf84d2 0xfec00742b38566 0x2eac2dd81c90eb2 0x12963b58649094a) (w 0x19040d184ad001d 0x16ec62641a38eaa 0x3bc02f44ad8a22 0x63e1ba818f00ee)) (q (w 0xdd634c8c450cc1 0x2134595834311d9 0xea42b684ab0ac2 0x32422f3c6490ed6) (w 0xcb60ef832d1b76 0x27619e809d0671 0x28ba034c17900d1 0x8c40cd45e9944e))) (q (q (w 0x213c2e281e48463 0x121e32c848683cb 0x2cdc07885bf03c9 0x17ce1e581ee83cb) (w 0x2952306c26b1225 0x2a041fb80f50d16 0x15602a823087ef 0x65e1048805032d)) (q (w 0x15d42af42318f5e 0x1092308c9c70346 0x109618c831505fa 0x19243b58529001d) (w 0x20e43a045298ada 0x2de405f80f68c37 0x186c3da40bf84ba 0x2ac4143852e8c37)))) (q (q (q (w 0xd2411682330b8e 0x28c4545857f099a 0x1d04728849f0786 0x182c234845900c2) (w 0x185c2e484c3098a 0x1fec2ee84150866 0xa1e43086cc845b 0xbfc14380030ab1)) (q (w 0x11b435886810d0e 0x1bea001c5eb0e82 0x304093803d01de 0xf2c07b826d0212) (w 0x1fc426682a30b8e 0x105442185010a0e 0xa1e189863d0ac6 0xd741be88ef15fd))) (q (q (w 0x57c21484f685ff 0xa1c3f884cd0c0a 0x115c17f88430a02 0xfa400184c1093e) (w 0xf8c0be822d07da 0xc5418c863d0ac6 0x177421986170626 0x1cc29d40038ff6)) (q (w 0xe0c36b833a845b 0x11341ae822d01fa 0x24cc42a80d501b6 0x28dc19c833d1152) (w 0x186c20a87fb0006 0x12dc2e486590f6a 0x24cc5b640038fca 0xcf40be8239050f)))))) (q (q (q (q (q (w 0x158c3a08a370672 0x5f650d88b90626 0x17d219dcb470989 0xbb419f85ff03f2) (w 0x57c07b80c10536 0x210c28387f10546 0x18ec2df85d10ac6 0x10da0fcc3130c72)) (q (w 0x132c19e88a91a46 0xfc41f482ff03f2 0x5f4406828b0676 0x1fec3da84b70c36) (w 0x1eb2001c7e50006 0xb7c3a0417d834a 0xc3b784bf034b 0xe00185c9090e))) (q (q (w 0x99c0fcc481001d 0xeb219dc61f0eaa 0x1411643ad8606 0xfa4545860b004a) (w 0x223c17780be800b 0x7cc67940258046 0x345c19c833f11b2 0x2de401280c50cce)) (q (w 0x1ee40e2825d0046 0x135c2c940258ffe 0xa2c660839709ba 0x11943d881dd04be) (w 0x2fe47d88f50432 0x33cc06281c50ccd 0x119405f81670046 0x5f430b802511ea)))) (q (q (q (w 0x6600180190676 0x1fd2012c4a30675 0x41c42181ef03ae 0x22cc2b185750b1a) (w 0x2fe2f1863d024e 0x1f651b807d0671 0x3c173852309a5 0xc4c09380bf0212)) (q (w 0x14c02e84cb00fa 0x3bc226835d00ae 0x1d140e284150022 0x4601287ff0f72) (w 0x1fd405fc3590375 0xcfc53d81f31526 0x26fc36b86f719e6 0x3dc3ab88af0036))) (q (q (w 0x441d980d501d2 0x1ee43a28e51038a 0xd6a008c0250ffe 0x8dc01d821105c6) (w 0xd741c180610142 0x1c9c1fc808f07ca 0x2ac41a1834909ae 0x17f44ae85610146)) (q (w 0x105400883910ae6 0x460018019004a 0x16615780590899 0x5f60af83a10071) (w 0x131453682ff04ad 0x28c42c3846b1512 0xa2c30b82db099e 0x2afc17f83228423))))) (q (q (q (q (w 0x105407d80fd0c16 0xf24074801a84af 0x2fc0be82af00b2 0x1054386873b04aa) (w 0x23c07082e280b3 0x1c3439d803d07f2 0x15842cd834312ba 0x84402c85730bfa)) (q (w 0x71412b806100e6 0xeb43998025082a 0xc00883ad0e7a 0x3bc1e440118032) (w 0x1404082835d0036 0x13cc2b18467099a 0x178c09c89570852 0xe840dd80bf198a))) (q (q (w 0x1a9a01ec41502be 0x1f7c36086650b46 0x24cc1898315007a 0x71439c88b1169e) (w 0x1eb401287e90fc2 0x7fc1d78198807b 0x18f42e885f50bee 0x2d3c4998313062a)) (q (w 0xf0c39c83031162 0x1eb43f4803d0ae6 0x9400c80110fc2 0x4c00d40118006) (w 0xa006c017001a 0x25ec3d64003889e 0x15c32383788027 0x6616f8732802f)))) (q (q (q (w 0xc0c68a750e81 0x1840e540258c36 0x55c0f7403d8476 0x340678103007e) (w 0xa3408b80a080b3 0x1c8c26b87e481c3 0x100c102846701c2 0xd41a48bc7169a)) (q (w 0xf1c30383550076 0x157c3e380590836 0x185c2e482e11796 0x17740128003082a) (w 0x2032012c00d0326 0x943a087e5075a 0x20c127809e804b 0xf9420d840700f2))) (q (q (w 0x46c08f8d0d01d2 0x11342bc86170bfa 0x15e410d800d06de 0x113c0018415004a) (w 0x4600680108007 0x3419d87950f71 0x1a944c285ca804b 0xa2c10c8005093e)) (q (w 0xbf447a833f0bfe 0x9420a86170866 0x15b42b081ef03e2 0x340088003095a) (w 0x9650f8904800b 0xc6418a816f0d46 0x4fc01488f5039a 0x1fa417e8b3f111e)))))))) (q (q (q (q (q (q (q (w 0x7bc0f880050f5a 0x12b42b082c90686 0x1724008856d0752 0x1600680030676) (w 0x6e457d851111f1 0x8e201dc00d0ada 0x85c1a24059918a 0xce419e807d05da)) (q (w 0x7143a2805919e6 0x1cca03ec7b90146 0xe7c1524083875a 0xcfa04fc25b0b7e) (w 0xa6c17683390526 0x1cc01c816f013e 0x166c0e2825700c2 0xd0c20a8bcb075a))) (q (q (w 0x15840f7815703e2 0xcec1d484ad0ada 0x1f4041800d0006 0x55c0f884151796) (w 0x12b42b6856103de 0xc19d80050022 0x71402c4005801a 0x1fa45a78cf30073)) (q (w 0x7c400287390f5a 0x15b4256856103de 0x34001833b0022 0xeac0c485f2800b) (w 0x46006820909a2 0x2bec6fd816109b5 0x79c2ba81850bde 0x1f600683a10676)))) (q (q (q (w 0x158c31384cd0a01 0x23e40f7863d04de 0x1054417882900fa 0x14b203ec00d0006) (w 0x1fd41d0807d0a9e 0x1ffc46784cd099e 0xd7419780030676 0x3420a80f10be2)) (q (w 0x1364467873c80fb 0x175c1cb802907de 0x11940ee8cc105ea 0xeb419f83390432) (w 0xcbc14f861705fa 0x3c420a85f106ba 0x133c2ea402980fa 0x11942be88cf03ba))) (q (q (w 0x132c19c86190196 0x1f401487e105fa 0xcbc07885f106ba 0x1414f84150c2e) (w 0x209c50b40298866 0xa42b683a9031a 0x136a001c0050006 0x28c292829902ba)) (q (w 0xa607982bf04d2 0x105429286030899 0x3442bd407d801a 0x3cc03e80eb0036) (w 0x140018269057e 0x341d484a48007 0xe2278002800b 0xa03ec4250401))))) (q (q (q (q (w 0x6c44c7409f85a2 0x33cc04e40e980ea 0x2a5c12080d70cce 0x9741d880e912ce) (w 0x1b340d7847a813b 0x17fc06283e9122a 0x398c27782ff0516 0x105417e8967131e)) (q (w 0xcec2cb40e98006 0x3a6074800d013e 0x17419681e50335 0x17c459b884f0b7e) (w 0x1eb40cf832f01e2 0xc20a85c900fa 0x27c19d80e90fd2 0x2cb412b407d801a))) (q (q (w 0xc03a898f152e 0x3a603e87b5013f 0x3a419d809f0f71 0x233a04fc00d00fa) (w 0xbfc06a8463105e 0x263c27780fb0182 0x20343fd8731099a 0x10cc00380750eba)) (q (w 0x3a60018269082a 0x1a4c0348c471475 0xd4435c86bf0cb6 0xbfc05589150056) (w 0x263c27783ed01f6 0x1d43ae84d50ffe 0x10cc074833b000e 0x27c0068003082a)))) (q (q (q (w 0x19e435f406980fa 0xbfc0008081019a 0x13bc4b382570156 0x1d420a83ad131e) (w 0xc219800709aa 0x2a62034c07d00d2 0x1eb439c809f8072 0x1f92066c0690006)) (q (w 0x1ce2074c00d0b0a 0x167c0d540ef80d2 0x77448a80491416 0x8f405582ff145e) (w 0x263c27780fb144a 0xc0c5a788b11cca 0x1d414f84150c2e 0x1f406680e90fd2))) (q (q (w 0x3bc03484330006 0x33145584003889e 0xe25b800280d3 0x4ea03ec18d1835) (w 0x2aba066cae7036a 0x1122074c8191136 0xadc15d81f104de 0x125c2b2862481df)) (q (w 0x99c30f843a8207 0x26143924105801a 0x6140de8c6e822f 0xce41898dfb056e) (w 0x46e13884d31196 0x16ec2c1862b012d 0x25e1d080b705c6 0x17e03b818b00bd)))))) (q (q (q (q (q (w 0x1d0c17d80970235 0x6344b88aa6812f 0x17c00d8271012e 0x15441ff8255010a) (w 0x12d42228447022e 0x1edc2468a49095e 0xbec08288130a6e 0x61415e405f8e86)) (q (w 0x7c441e82e703de 0xce41898695024e 0x1edc07882fb09a6 0xf0c364839b0e86) (w 0x4ac6ef4097801a 0x2de006825504a2 0x25c08dc54b05c5 0x15c1bc89f507ba))) (q (q (w 0x5a04bc7b70be2 0xce405083130256 0x12ec48c835b0776 0x5e02b874305f6) (w 0x177c022830f0c25 0xe842a5806903ae 0x62c0298ab1002e 0x25c00482770bfa)) (q (w 0x3c425d8057016e 0xbec29b87b70be2 0x1d0c0828813082a 0x6c1388aa68013) (w 0xce41ff80850626 0x2cc47144017822e 0x83403c80e0808b 0x209c51181110b1e)))) (q (q (q (w 0x1b94553888304e2 0xce400b83130f7a 0x9442a98045022e 0x2f2c1b78dab03e2) (w 0x17c400483a9031a 0x14dc3db805f01e2 0x414409841505f6 0x11b4405800d0e86)) (q (w 0x1144234874308e6 0x5e1d184f28013 0x26004877b1021 0x22022c37f0b9d) (w 0x3bc34a400988a2 0xada029c00d0626 0x3469681ef04de 0x157407f87bc80bf))) (q (q (w 0x21625a81a880d3 0x2622883250011 0x1f9a04bc0770035 0x114400480b7889e) (w 0x12dc19d83768013 0x32417d85371026 0x412070c00d0e86 0x44a077c75510fa)) (q (w 0x242198a2f0162 0x3dc07e804300de 0x1d0c07080c905f6 0xaf2004c80b0fce) (w 0x15c2f885c500aa 0x2c600681ee80ab 0x157a070c00d064d 0x3450040ff801a))))) (q (q (q (q (w 0x4460068602820b 0x1952089c00d0c6d 0x34696411f801a 0x5860068daa8273) (w 0x82a0c4c00d0ddd 0x343b14199801a 0x6be0068d0c8353 0xb72099c00d0265)) (q (w 0x3441441b1801a 0x6ee00682e48373 0x37220dec00d059d 0x346e541d7801a) (w 0x7be00682b283cb 0x722100c00d0685 0x3426341c9801a 0x68e00681a2840b))) (q (q (w 0x1842105c00d0bcd 0x3405f4211801a 0x262278008801b 0x2fe07880550249) (w 0x4960b981910359 0x1f82004c4510011 0x5540ea4217889e 0x261c39e4155839a)) (q (w 0x95e1de86cc8437 0x3f200bc4d1002d 0x32341c7865f1cf6 0x3f212fcb9f0926) (w 0x364064849505ee 0x1904049426792fe 0x202c13388130127 0x1f644bf80df0f6e)))) (q (q (q (w 0x9c606483770012 0x1d0a12fc28b04bd 0xf6a138c7e704e2 0x144c413805b0b76) (w 0x160c1dc8d6884ef 0x48412a85891332 0x1c9403081290802 0x1edc3f78d4501fa)) (q (w 0x1d0c064897f01be 0x202c138864f090a 0x243ec88110136 0x375c34a409b864a) (w 0x32419a83390cce 0x1bc03382fd0e86 0x26c00487d9025e 0xcbc271862e8137))) (q (q (w 0x1edc06a812910b6 0x1d0c0648d6701ee 0x4bc71f80090fb2 0x9c4405809b1026) (w 0x4860c681608137 0x2c2035c06b0ccd 0x1d843ee412f820e 0x1d04133880e82c3)) (q (w 0x1f9404d80090132 0x5860b087da84e3 0x58424a81a11019 0x1f94138880f0012) (w 0x26470487b482c3 0x64a0d0c0090136 0x9c619783d91b72 0x64e25c819307b1))))))) (q (q (q (q (q (q (w 0x18fc01882710341 0x10820d0c09b02c2 0xcbc0c9427186c6 0x9c406f873314fe) (w 0xc439e863f0c2e 0x68404d80090132 0x25e4406416182c2 0x5863f2874102c2)) (q (w 0x64e23a8e090d09 0x5840d0c4530135 0x9c604c87da82c3 0x97a146c5570981) (w 0x1862149c0d901ba 0x26c13882fd0e06 0xb0c2e740098012 0x2e7c145838e854b))) (q (q (w 0x25a157c0df0cda 0x2f9c004407980f2 0x37c4bf8746812f 0x14d2167c0090567) (w 0x58464a831312fa 0x58430f809b0012 0x25c4bf82cf0e8a 0xaba04bc00901be)) (q (w 0x1ce400481c51cf6 0x25e04b81670192 0x243d682670e65 0x4cc2b981f882cf) (w 0x36d4099c61f189e 0x1ee40b387bb0c3e 0x59e04b809b02c2 0x24706829301ed)))) (q (q (q (w 0x39ec300838e8527 0x59c1498b24855f 0xa940d080970f5a 0x25e04d816106d2) (w 0x1cca0b3cbe70f71 0x19141f587ad0326 0x25c325865102ce 0x59e04d800902c2)) (q (w 0x19140b382b30f75 0x240b0809b012e 0x2e4133874482cf 0x240b080970c96) (w 0x740f041938136 0x14c15b86670b7e 0xc4c08e80d501b2 0x23d422f840508e2))) (q (q (w 0xc43f084951302 0x142407b411d8586 0x56401a81d48343 0x78421882010162) (w 0x16fc2e2826f030a 0x312406a82b70576 0x11a418981a10182 0xb0c1b4898111ea)) (q (w 0x59c0c9811d05fa 0x26c04b81610ca2 0x25fc39c40358012 0x199c0298338823b) (w 0xbf407e806f00a7 0x564065805282b3 0x47406a80d901ba 0x58404b8651006a))))) (q (q (q (q (w 0x26c0b382c30012 0x1ca201ac19305fa 0x784029c4e7105a 0xb0c1b482b70b7e) (w 0x59c47a8313009a 0x25c3228035127a 0x14a08ec09b02c2 0x383c08e4053809a)) (q (w 0x59c161803500a6 0x26c1b480970c8a 0xedc394405382c2 0x13407e8df900c2) (w 0x97c2608471055e 0x2e7c02980d901ba 0xb0c01a893d0fd6 0x25c322865102ce))) (q (q (w 0x240b0809b06d2 0x26c018821b006b 0x25e0e1839880a7 0xd8c03a89671cc6) (w 0x26e004803500a6 0x345c65c862d1135 0x5cc0bc80cb0cce 0x51c4f5898f0e92)) (q (w 0x14c01a80750136 0x88428240098012 0x15cc47880e0806b 0x22b427c40538822) (w 0x14540ad854f07ce 0x1a0c012409b86c6 0x43a012c1c50d46 0x19c1c2410f8192)))) (q (q (q (w 0xb7c3a3411d86ce 0xdb401086c682b3 0x56e53a87368043 0x1d120b0c5810ffd) (w 0xc22a41678b2a 0x4640628d7282f3 0x398c4c7828b00ca 0x64e22787368233)) (q (w 0x3f4033806f0175 0x68604885968177 0x51634c81450cc1 0xe0a0eac0911029) (w 0x78615686cd073a 0x22204bc0f5012d 0xcc73d82270df2 0x1bd2019cca901c6))) (q (q (w 0xebc2a380d9028a 0x32dc3bf80f9072a 0xcc03a87e30846 0x1a0411289f68113) (w 0x3034307850f1356 0x38e17a83630682 0x16dc1138c3909e9 0x9ec3fc86e303c2)) (q (w 0x1b341c780cb0192 0xd04606860f01c6 0x1cf207acb6b06c6 0x1d4207cc7e1021e) (w 0x34c38d410f87e2 0x7340b78898828b 0x4fc6fc814504aa 0x5161d4825d0446)))))) (q (q (q (q (q (w 0x51406480d30e71 0x6942e480f90592 0x1cf207cc0190012 0x16843ed41458a2e) (w 0x640d280f9089e 0x200400187d281f3 0x24001815883c3 0x86e16f81668403)) (q (w 0x1eea100c0090402 0x802110c7ab0006 0xb7c39e40f981f2 0x4dc12881208403) (w 0x3545178749027e 0x3dc030806700de 0x4de1d4829f01fa 0x89e07d84090705))) (q (q (w 0x1bfc3668af70711 0x841f682270cbe 0x31414883491516 0x1ce414f81370196) (w 0x63411a841505be 0x6942cb82010752 0x86c004402181f2 0x6340ad844f0042)) (q (w 0x702010c0f9028a 0x4de0c680090006 0x4dc3ed81e50fb9 0x8400481e10752) (w 0x1f6a010c1a501f2 0x8207cc8150006 0x275a010c0090342 0x6ac48a816f06ba)))) (q (q (q (w 0x35e4675813f0692 0x1cca09bc0750a96 0x2760108987013a 0x69409b83570e75) (w 0x8404e8987053e 0x2624010409d828a 0x8600481a1013a 0x9204ec5b7058d)) (q (w 0xe1c01040238046 0x1bfc57b8568804b 0x840128012828b 0x16ac26e88c68027) (w 0x9445e08417155e 0x48412d85c303e2 0x14fc1d780f1154e 0xc5c46988950626))) (q (q (w 0x194c17e82b1063a 0x1f843e783a9031a 0x6942e480130b5e 0x842e986170bd6) (w 0x33d40d6415b8012 0x3a20d0c5d314ca 0xc4c15b83af04b6 0xc5c469819f112a)) (q (w 0x172407882fd0562 0x2403a81a10ba6 0x4c2d787cf0042 0x62009c02102b6) (w 0x11c1c14019804a 0x98426e865f1c46 0xa0414286a3155e 0x234c1d782650a1e))))) (q (q (q (q (w 0x9617e88950ba6 0x81c1e380e70241 0x217c48b40478752 0x1aa43748479071a) (w 0xc5c02387d1123a 0x113c3e982b105be 0x234c44a8265075e 0x174c0d2801905fa)) (q (w 0x4e00984bb0042 0xebc18b8357155d 0xbf446982b1112a 0xb340d08019053e) (w 0x842e9801300ea 0x1b7423286948027 0xebc1588317004a 0x174c46982fd112a))) (q (q (w 0x4e01080130b5e 0x8a00cc073021d 0x7cc47a83150632 0x8e17e8b3f067e) (w 0x9da012c0030e8d 0x1f742b6807d065e 0x8c110818d004a 0x240f083a912f2)) (q (w 0x1f3c00187ea8047 0x8e0048023008f 0x784011820b02b1 0xc4c840238012) (w 0x8c10980230012 0x8e0098021034a 0x10cc00485c908a9 0x4c0ac40738046)))) (q (q (q (w 0x69403982010416 0x51c04e889a80e7 0x22dc1188bb680fb 0x1f43a386490ada) (w 0x31410081190e72 0xcc04482df0196 0x8c039807505fa 0x4e0d280210026)) (q (w 0x1a8a00ac3fb0029 0x223c0fd82ef043e 0x8612e817b0446 0x133c4d28a210679) (w 0x1a3c3568d9d048e 0x8e351869f18e6 0x8a019c19115d5 0x28bc17782610166))) (q (q (w 0x3dc0108df90176 0x3f403780671bae 0x113c39c40218066 0x8601080128047) (w 0x32c29b81c51bcd 0xd42039c033018a 0xccc11386cb0d7a 0xce411683170d2a)) (q (w 0xcc06280cb067e 0xd84040407d80e6 0x1af4333865f06ce 0xbbc68b80898d46) (w 0xcc06280cb00fa 0x140c1be8a2c80fb 0x1b6c34b817f1846 0x17a407d409d80ce))))))))) (q (q (q (q (q (q (q (q (w 0x7cc13f85b5013a 0x1f417c88a9067e 0xcc06280cb00e6 0x199c1b3808080e7) (w 0x8b4365807d8d7a 0xcfc18e83170d2a 0xcc41f9409d8672 0x4741c180810696)) (q (w 0x1af436c866706ce 0x22604486a68167 0x1cda019c2ef0066 0x8403980c90046) (w 0x9439b40218026 0x2401082df0047 0x9604887e88043 0x52a039c5b10f71))) (q (q (w 0x2ee00482df01c6 0x310a019c0330139 0x9fc54985b7012e 0xbe40ff833f03e6) (w 0xd8c0658b6b0066 0x19c04040338176 0x1a2c348865b0d7a 0x310c02485c08103)) (q (w 0x16d42db8ba70a0a 0x2761b181530506 0x223c27681fb0439 0xbd45b580df0446) (w 0x2e9c2e085048177 0xa1414183050b6a 0x40378383005a 0x2d2000c2f506c6)))) (q (q (q (w 0x20404e830509d2 0xbd405d827d0002 0x52a000cb6b06c6 0xcc004800105be) (w 0x103454a82d48003 0x19744118995044a 0xd8c06f8c9505b2 0xd416a402d96d6)) (q (w 0x26542d9840d07a2 0x2dac1b188231886 0x25c36d8d32806b 0x32c016803501ba) (w 0x841b180330002 0x864c780018026 0x2864353899300f9 0xb606280cb00ea))) (q (q (w 0x339a019c2ef1571 0xcc01681410482 0x8a016c075024a 0x84004802d0192) (w 0x52a010c0010026 0x1d424a80f5121a 0xf1472a83a503fa 0x2600483631202)) (q (w 0x263c0658307012d 0xf141d28009006a 0x841b18e551202 0x1b22000c0130002) (w 0x394451c8b31166a 0x174c62b83b48013 0x861eb84b28027 0x4a016c48903f1))))) (q (q (q (q (w 0x22541328317075e 0x65a009c3bf037e 0x146c1fa810d00a6 0x3f2019c6490cfe) (w 0x1f4201ac0f70086 0x203a021c7f70006 0x2a9a029c7d70006 0xc7438e406f8272)) (q (w 0x1aa03ec56702e6 0x3dc07e803501b2 0x1ae0a687d6806b 0x1f4a04ec4711075) (w 0x82c3a040b5842e 0x2eaa05dc7470e7a 0x14a41fa84a70392 0xeb401140c58c92))) (q (q (w 0x32e1d687368193 0x38e3fb8b711001 0xb2074c64911ed 0x271c5fd80ff19ae) (w 0x183207ac7dd0c82 0x6cc66280b10002 0x13441d5855d0a22 0x238407c410d8002)) (q (w 0x28bc3488130821f 0x1d145128e650012 0x1d44c780fb0156 0x1ee400587ff0052) (w 0x1f6c07c84d5021e 0x80c16a40298002 0x32ec18c814f16d6 0x43e06f866d06c6)))) (q (q (q (w 0xf1c00884190815 0x44028ccf0742 0x21442508d8e8023 0xa208cc00104d2) (w 0x47631a80299cc2 0xe845cb86d502c1 0x203408e831b0866 0x31473c81608243)) (q (w 0xa43f483a10c92 0x48440a811d0866 0x47406f8967101a 0x3dc0c580a48053) (w 0xbb406080a30672 0x1cc15f83cf0896 0x408e84330052 0x3ec01580968243))) (q (q (w 0x1d472a898f06c6 0x2c0b081210057 0x474219802900e6 0xcf2014c00109aa) (w 0xc6c0048537050e 0x184c217829a812f 0x170c588811d8002 0x147c1d08bcd0b76)) (q (w 0x40af81218a96 0xf9c2b1811a824b 0x11341ae83810a02 0x4940718085168a) (w 0xd6408e80ff0496 0x16ec2e184cd0692 0x152c1d08bcd0a3e 0xc20a815f09aa)))))) (q (q (q (q (q (w 0x23543a040e38002 0x46c04880528237 0x15aa071c02901c6 0x49600082bf0352) (w 0x92c0c3807702f9 0x7c11341318002 0x1b34344865f0202 0xc5c7288a39071e)) (q (w 0x4c400d80a90672 0x1eb400c8715132e 0x4943d882210e66 0xd6408e82ed01fe) (w 0x16ec2e184cd0692 0xe840868bcd0a3e 0x57c048844f0a96 0x11fa00fc001082a))) (q (q (w 0xafc079844b0942 0x1ed4054c00104d2 0x7e01480e3003e 0x3fc04b8bbd0fb9) (w 0x16ec2e1811d0e6e 0x2f343e7851f02c2 0x11842a583a11af2 0xa4048801f02be)) (q (w 0xa41888001053e 0x29407b4097803e 0x3fc06081850672 0xafc1e7844b05da) (w 0xa400f809700e6 0x401b401f8002 0x8dc050812a806f 0x27d403d819b0452)))) (q (q (q (w 0x17c405f805500b6 0x3c420a8359010a 0x4134806f0272 0x13f42fd88ca810b) (w 0x79c11484cd0212 0x15c0cd8505024e 0x12d42fe83e706ba 0x120401684c50966)) (q (w 0x5bc0428ab108d2 0x1054231813900de 0x4078854b04d2 0xfdc0bb873c812f) (w 0x44c789670456 0xfdc4b340a589aa 0x38e0bb8001131e 0x29626a80a51002))) (q (q (w 0xa409b84bb012d 0x25e00f898f0182 0x247328b6d1c51 0x25c39e41019ca6) (w 0x4dc05281010e66 0x426014801f0006 0x4243dd80971001 0xc0148137014a)) (q (w 0x4043a04097803e 0xa4048809700a6 0x235439c4097803e 0x39947278088814b) (w 0x3ec0558739144a 0xc3f58075131e 0x1f422781370fc2 0x113c09b87eb0fc2))))) (q (q (q (q (w 0xa4001801f012e 0x25c22787e480fb 0x40439b407d80fa 0x1f4014801f0122) (w 0xa4048807d01ea 0xa404887d70002 0x1ac3e7401f80fa 0xa4048807d003e)) (q (w 0x7c2288810803f 0x57c090880a8053 0x202c10888130002 0x405484510f6e) (w 0xa72035c01f0052 0xca203ec0010932 0x1f42158b0b1446 0xa7c0e78b110002))) (q (q (w 0x1ff410888130a96 0x1ac00f8029006e 0x934050407d8002 0x27d403d819b0256) (w 0x12cc2fe80bf00aa 0x12240168a49010e 0x21403781390862 0xa6c2318165133e)) (q (w 0xdc25d806b082a 0x1f43db82690052 0x8202ac001003e 0x10c4114802d0c12) (w 0x15407f808500de 0x9a407e80c108c6 0x152c01b807d0f6e 0x1ac03a8029082a)))) (q (q (q (w 0x202c000801f0976 0x114400f80b7003e 0x169a014cae50043 0x33141fa85771126) (w 0xbb42de85df0c2a 0x193c5fb8d6f0312 0xa43f384850a96 0x202c000801f1022)) (q (w 0x62c051401f803e 0x9a41e7844b040a 0x41bf82c502be 0x20545c5880c8053) (w 0x416280b919b2 0x8413880290f72 0x10b43694029803e 0x3542b5852500be))) (q (q (w 0xa4293807501f6 0x9c466c87b90582 0x400f80b90042 0xb0408c4037901a) (w 0xc401082710a56 0xa60008029003e 0xa601480371029 0xde00082c5170d)) (q (w 0x4cc0de83e10059 0x152c29389c717f6 0x8bc10240558c7e 0x9a41e7837101fe) (w 0x41bf82c502be 0x1fec1b1890880bf 0xdc32b805f0fca 0x9c401882c506fe))))))) (q (q (q (q (q (q (w 0xa400f84530042 0xc2c589405f8002 0x6ec2d5406b8002 0x2614261871507ce) (w 0x33dc3d8407d99c6 0x1eb203ec49500fa 0x1ac03e87e119c6 0x152c32585270a86)) (q (w 0x1ae00084530062 0x338c3da82c10df9 0xc43fd800100ea 0x9c402f806b00fb) (w 0x17e014801f0042 0x1542a181a71001 0xc43258527006e 0x21e440740378002))) (q (q (w 0xdc67182c506fe 0x6643da40558002 0x17c01b8055101e 0x7c01082710052) (w 0xb1402240378002 0x1ec406f89670002 0xdc400863f0332 0xc4138802900be)) (q (w 0x7e0008021003e 0x7a010c26d0839 0x5944b240298192 0x348c09d40378002) (w 0xc6c19e8337036a 0xa62022c01f0ba6 0x11202ac26d019e 0x29400f85d3198e)))) (q (q (q (w 0x174c551804480bf 0x4343f24045803e 0x11602f80450fc2 0x1f4c00b853f0eed) (w 0x57c02f80450f9e 0xcf200bc001003e 0xc6c19b8ad7019a 0xa402340458ba6)) (q (w 0x6dc3f04017802e 0x2f5c3f283a1172e 0xdd43664029803e 0x180407d876700ce) (w 0x37c101810f0516 0x5c00f802900bf 0x441a687e080cf 0xa403387eb0fca))) (q (q (w 0x1c6200bc0170866 0x11a422787dd10b6 0x37e2014c24314da 0x1aac123882d09e2) (w 0xc5401481db0d46 0x22c419c82190636 0xa600f81930606 0x5c014811b00a5)) (q (w 0x98c1b283fc8053 0x2f8c51f83370556 0x174c5cb831b11fa 0x76428c406781be) (w 0x714116849d03fe 0x22c406180fb0eae 0x37c05d8d670606 0x7c03384bb069a))))) (q (q (q (q (w 0x1d0c00bc0170052 0x7c2e98a5f0053 0x452033c0170fce 0xc4c679812703ee) (w 0xc0c23a83391162 0x36c226823900ae 0x43420a80d501ae 0x57c1d083470876)) (q (w 0x7c00b880b0052 0x212c01f40298002 0x113402e87c9033a 0xa7c2f5800d14c6) (w 0xd1c21d810d082a 0x7c00b815f0742 0x9540be400d8002 0x15e00080611c7e))) (q (q (w 0x3402b802901f5 0x19c40980171016 0x1f6422780170fce 0x15c07d400d802e) (w 0xd8c06f892702de 0x10cc40580110ffa 0x3400f8bd71026 0x152006c0170fce)) (q (w 0x166440940118002 0x1d0a014c3130636 0x15e19c80558606 0x7c1d083470052) (w 0x4006801702be 0x293a006c0171016 0x7844fb8d230512 0xfdc0bb81710546)))) (q (q (q (w 0x1da403a898f01f6 0x139458c40178002 0xa62e98e5315ce 0x82419c804d0095) (w 0x3041fb816f0546 0xa403a898f01f6 0x135400b84fb0ed2 0x1d0200bc001003e)) (q (w 0x14c18d83390606 0xa7c0e7801f002e 0x5e0068cf7001a 0xb5a014c47713a9) (w 0xfdc07e404b8002 0xc6c03a81770556 0x1354071405d8002 0x1a4452a4067801a))) (q (q (w 0x444010801a80d7 0x12bc5318bcb089a 0x105428d8069006e 0x1ff4405800109a2) (w 0x5e00b87d900ce 0x3600b8cf70019 0x11ac34e8e6b1155 0x1304300820f013a)) (q (w 0x174c24a8a2b0216 0x1eb4041801e802f 0x7fc5574021801a 0xde44a81bf08ee) (w 0x113c3d5406795ce 0x19a034c00d0042 0x17ac45889f914ca 0x7c26a85d30e66)))))) (q (q (q (q (q (w 0x11f40978be080cf 0x75c0768ba507a6 0x2d3c11d83130956 0xd1c399801f1162) (w 0x3143d8809b02be 0x19c3dd86490742 0x3403487b50002 0xac3d840838042)) (q (w 0x135403387bb0066 0x8400687b50866 0x142010c0690106 0xafc0e681d10362) (w 0xf52019c0010316 0x57c008801b0316 0x112c06082690942 0x3f2028c001057e))) (q (q (w 0x415f88b1007a 0x19cc33e86b4807b 0x2b9c07d86a30156 0x1d44c787691ca6) (w 0x1a601180678002 0x14341b3808114a9 0xeb451280b5145e 0x263c07d80ab00d2)) (q (w 0x7c26a800100ea 0x3401080510016 0x60c03540698002 0x127451289bf047a) (w 0x3644fe873d067e 0x263c03280fb0056 0xae00080750bd6 0x2c8c39a8e511919)))) (q (q (q (w 0x1354015806880d7 0x84028800b003e 0x202a010c001001a 0x12843e480330742) (w 0x57c15f83cf0022 0x8400687b704d2 0x843a1402b8002 0x126c27e85828067)) (q (w 0x66c037854f04a6 0x1a600082690016 0x8cc2d484eb0b4d 0x212c126806f0536) (w 0x13141f3806903be 0x30c51780d50082 0x28944b387250182 0xc0c23a82e901fa))) (q (q (w 0x17ac30b86530066 0x1054015807504d2 0x1edc3ec844f0fce 0x400f8021001a) (w 0x77c0428ab08067 0xde4088819b12ba 0xcbc50b83c900b6 0x2c00f85eb01e2)) (q (w 0x843db844f04d2 0xcc4098001001a 0x843ec802b1016 0x1b340ba87428017) (w 0x18041458b9f071e 0x84005802b003e 0x9cc08387bc8017 0x2c46b481290246))))) (q (q (q (q (w 0x2ed403d40338272 0x23c053862f07a6 0xa6c017820d0116 0x3934019816304a6) (w 0x843db8269017a 0x40948401001a 0x1c9407d80d514d2 0x1d400f8743048a)) (q (w 0x8400587e70056 0x1144005c0211016 0xb14248841e801b 0x13ca010c0010016) (w 0x17942b7835317d2 0xae000801f0bd6 0xf0417680210fad 0x1eac0af82c506fe))) (q (q (w 0x86000800d0016 0x94c1a48d3b0b55 0xbe000854f0da6 0xffc2a68b7f067d) (w 0x6bc0eb88b315e2 0x109c1748719005e 0x2c00f85270c8a 0x1d402e87dd0fae)) (q (w 0x343d587d30042 0x36005803109aa 0x55412a893711a1 0x12443f587471096) (w 0xf04018801f0bd6 0xb141bf815f08a6 0xaa010c0010016 0x37c29b802112b6)))) (q (q (q (w 0x57c1e082ed001a 0x400582c506fe 0x78c01087b48057 0x7c229802b0f5a) (w 0x259c010c00b001a 0x1a52015c00d01be 0xe3c09683390ed2 0x2e7c14585670d92)) (q (w 0x188c2e98a2b198e 0x412019c0310f62 0x123438a8d09005e 0x1eb43998b23048a) (w 0xcc3dd84530c8a 0x3400f852700ea 0x1ed4005802b0042 0x409e400d8056))) (q (q (w 0x8600082ca803f 0x2e00680510016 0xa62006c0010529 0x414b402b8002) (w 0xce000829a805f 0x33a020c0010539 0x406840518002 0x176000815080b7)) (q (w 0x9aa034c00104d1 0x428e406f8002 0x20e00085208103 0x14ca042c0010a49) (w 0x42a240878002 0x22e000855a8113 0x10fa047c00101fd 0x435040978002)))))))) (q (q (q (q (q (q (w 0x28600085908137 0xc22053c0011505 0x400340a98002 0x2d6000859c800f) (w 0xc0205bc0010991 0x42e640bd8002 0x3160008112817f 0x47a066c0010979)) (q (w 0x40c440cf8002 0x35e000819881a3 0xa82071c0010e55 0x401f40ed8002) (w 0x28e00080a2807f 0xb1207ac0010581 0x40ae40ff8002 0x41600082be8203))) (q (q (w 0xc32083c00102ad 0x407941098002 0x600081a281e7 0x1f9a05cc0b91021) (w 0xc4c05a4047808e 0x446425819a821b 0x28c41b580af14b5 0x2a407e8333099e)) (q (w 0x1fd446a822d01a6 0x28dc52681f5008a 0xc6c003833d0672 0x1ac436740af8016) (w 0x71c081836b14b6 0x235439d80a9099e 0x28dc526888101a6 0x1c29b88971152)))) (q (q (q (w 0x2bc2f5800b0636 0xc742858694815f 0x2a8c0da813b067a 0x174c1458ae7123a) (w 0x13841a7805c81a7 0x2db453285ad09be 0xcf419c88a914f6 0x17637b86911ca2)) (q (w 0x1bc2f082e705d5 0x1ec4288808f0162 0xcfc3a784cd099e 0xc7434a8b6d03e2) (w 0x1ccc004805d0626 0x1ebc3da80d30f72 0x2c20a8007015e 0x19ac01386b08013))) (q (q (w 0x1b4436786ab0ce2 0x9e00580070826 0x9c52d84cf0301 0xb4c18f836b1546) (w 0x36c0fa80a90bb6 0xce451b8a4d1102 0x11419e82f1115e 0x243d587d10636)) (q (w 0x1eb2004c00b000e 0x6a004c009014a 0x6a013c0e3016e 0x214022c05100b6) (w 0x3c4003810501e6 0x404015405d8016 0x17400440a580b6 0x62c047802680bb))))) (q (q (q (q (w 0x42409c82bb030a 0x1f6a054c10500d2 0x29407380a90196 0x1a402e8007020a) (w 0x21202ec00b0012 0x29400d805101d6 0x146034810501e6 0x6ac02486d70e71)) (q (w 0x1d41768033027e 0x364404740af8182 0xd8409f82170066 0x19a40b780e50356) (w 0x2bc19c86951cba 0x304729829f00d2 0x3ec05580d51972 0x1f3c3ef898f00ea))) (q (q (w 0x5b431940af8016 0xd241b08ab1042e 0x2bc00e8227145e 0x3540608415053e) (w 0x263c03a80fb0156 0x2be00587cf0fbe 0x22540df8c19122d 0x9141818a250166)) (q (w 0x19c14486a70d52 0x2bc31a85d315ce 0x394c07d8cb90156 0x1f3c028898f00ea) (w 0x2414f805d0fbe 0x40402040098016 0x106071801b00b6 0x21415c818b0089)))) (q (q (q (w 0x2be66c800880bb 0x2ce08281850dbd 0x33c205bc10503d9 0x582065c1050316) (w 0x1cc08280b70726 0x10205bc4950866 0x4140c2818b011e 0x2946ac80a881a7)) (q (w 0x1edc08280a980d2 0x2405780b71022 0x5e00b8008816f 0x74a05bc0b7015e) (w 0x22c022818b00ee 0x2e542618c6d04aa 0x1fd43dc87ff00d2 0xda407f8031092a))) (q (q (w 0x2407f84830016 0x42409c82b480ef 0x20343da806901a6 0x2dc05780ff00ee) (w 0x29a00bc0af002e 0xf7c21e84ff0286 0x1254206888118a6 0x95c1464077899e)) (q (w 0x2aac33040af98b6 0x314c03b8145149e 0x260462d80af0bb2 0x19412c867502d6) (w 0x2c24a87f51ca6 0xc7418b86a280ef 0x3994580828e815f 0x1d0c39a8e65015e)))))) (q (q (q (q (w 0x336400480770122 0xf3203bc0170012 0x174c085820f0ed2 0x2be00b8009092a) (w 0x33dc004407780ee 0x8601087b8816f 0x36e07a8ac30109 0x5a419c82ed0105)) (q (w 0x10ac05a80bf0626 0x10d406d805b008a 0x8403e800b0c96 0x1dc00b8009016e) (w 0x1cc3db4017815e 0x16e190880a8043 0x2c3f9858b0fe9 0x1f605a804480ef))) (q (q (w 0x1f9c0188b970fc1 0x2be00b8009004a 0x1eb407a801f0915 0x2401287e7015e) (w 0xa9a00fc0170fd2 0xc6c4d68a3f14e6 0x5c3ef802581be 0x332057c00b0012)) (q (w 0x1ce418183390626 0x1a408280a51a8e 0x233205bc017003e 0x52456385b9081a) (w 0x3da05fc6670136 0x2fc06c840f015a 0x1a9c03284cf0682 0x174c48e8e530d46)))) (w 0x2400b8ae70fbe 0xad8016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1148557009375576279),(1,17114521721),(2,9408924972110761877544),(3,125350835830825),(4,15033426006),(5,229),(6,103366442500260),(7,14631420108),(8,12349374611),(9,4686036000756579401772),(10,132506252427473),(11,15033426017),(12,118211593642001),(13,9798992004),(15,15033426044),(16,1117010367546884150),(17,69277353426972),(18,572025878931497015),(19,103366442500230),(20,572025879401177117),(21,101167016476820),(22,16980353230),(23,103366442500244),(24,2040039),(25,103366039732372),(26,222656943259665),(27,38388006909175855663398941),(28,27179540509),(29,5172638443557279826236934899204136),(30,55314481305060817364033556),(31,12617810067),(32,103366442139688),(33,1026889992394014806),(34,1220742),(35,1117015861346697302),(37,1512804166224595533830),(38,17047003262),(40,14429904936),(41,131949852041302),(42,136347831435325),(43,136347831435326),(44,222654795849734),(45,136355548987479),(46,828762948696719400),(47,4649142509860381188136),(49,1476534279),(50,5838807047),(51,4686035991958271631388),(52,1499315),(53,563003285574066205),(54,2751627269),(55,1532083),(56,2751627281),(57,963870384137904182),(59,136353804157028),(60,80274080735272),(61,75325540171817),(62,136901949841557),(63,563017030543646797),(64,103366442541220),(65,136901815623844),(66,101167351906452),(67,136901479923860),(68,101167016550548),(69,1135012121807306900),(71,16980091054),(72,16979533911),(73,9408979024653212639352),(75,140204578373780),(76,139104932773974),(77,1787960941527588882),(78,1837537373954220110),(79,3691323421),(80,140204713058477),(81,138548465418364),(82,101167016222760),(83,2324532975707915386898),(84,9335169495171972661288),(86,8264713370900944568361),(87,123153826160695),(88,12483674284),(89,100617059221544),(90,136901949841543),(91,123157584273448),(92,138546787582048),(93,1013379192236343324),(94,10335994003),(98,9335183005970855198870),(100,567522280646385750),(101,104465886666792),(103,1148557009375445212),(104,1153060609002799278),(105,139100503203880),(107,140204713124023),(112,140200551833772),(116,5172638443557316751253580593889484),(118,10773353456489376055300),(119,9408979024653212901496),(122,16711622839),(124,1134976383652405334),(127,16711622696),(130,12416639016),(131,11611185192),(132,139100503253032),(134,136901479686207),(135,567510184407785527),(136,9298194944978966331433),(139,1116971880478941278),(154,51682885427238),(157,38387896039554180803002384),(165,558512881160347676),(176,1035945570361876582),(179,117656066662428),(188,140204377374841),(197,100616522227752),(198,127005875298344),(199,1040449721154461736),(202,69827377815599),(219,1044962115666501687),(220,9445881516150320717996),(223,69827377856572),(225,224855966539780),(226,450567),(229,6789194543930004275240),(234,1143983582907146327),(235,1153061708514320556),(238,4648863265240792809516),(240,1035897191648772182),(244,1040435979809603719),(245,77380661420770396583018551),(247,472950223541218124266982146088),(261,1148550411634614312),(272,819724409534857270),(275,3173146255140726046724),(278,1807988108998335414281),(287,4161134609),(289,8388976657),(292,97318524297256),(295,97318390079528),(298,132503030603816),(300,6308945939),(306,69827377463343),(314,1139536065151549495),(316,463924643527835657),(318,4649142513159855857718),(325,8389402701),(365,6913040431),(377,4685864842527376744477),(409,6510190600),(416,572025879065714767),(422,567510184340676663),(432,6913040391),(441,9408924972660919164967),(453,140754602909879),(455,224306412503116),(457,69822255308792517060386856),(467,123709420404822),(468,132506789404712),(470,8389402653),(478,1787976883573596178),(514,712711),(531,117656133484605),(539,2140043014223769698320),(544,26296350447140000023855108),(557,14905424128999980195889),(558,72846303856306410151280680),(560,9335137992516650319958),(584,1148554810351878184),(596,77077913376038259933241399),(598,9408924972110560223272),(617,15436906723),(634,314474552710833739215743172652),(652,88859811125191751070040070),(661,9298194941127789568041),(664,1116992771199787049),(668,47832446869511),(670,68726255362056),(676,1819509781372043319),(688,140203706269883),(716,1148550411231789246),(758,37782953708079925550268453),(768,6510272591),(783,140204713058509),(814,47834259308599),(816,218254266122244),(819,222652312633348),(822,53332153065494),(832,3320765255823988736044),(842,222109872152620),(847,216057927548972),(849,217707194990636),(851,222105241501740),(852,224854020571180),(864,68726255132717),(875,274744867983368198),(935,55531914272813),(939,3691372566),(947,180229),(948,8388976681),(949,1148550411634614491),(953,9335137996365679403184),(964,38084963802053049397657676),(975,217711691661358),(1025,3320765255823787220996),(1046,180241),(1047,1148522920622260345),(1048,1135011021490184339),(1098,69827377725500),(1112,8389001245),(1115,1148550411634614455),(1125,137454121574547),(1160,4021845109566949605384),(1162,4698177577),(1164,125358352932996),(1166,68727664844845),(1171,47833453879334),(1174,6510313489),(1181,141304358969468),(1197,1220630),(1203,335894),(1208,1564732),(1221,9445818464106941358256),(1223,335892),(1228,8892267488468502978696),(1245,1040432681274720431),(1247,222653050953734),(1248,1153060609606820028),(1252,131955757473863),(1278,138553900974141),(1288,1548336),(1298,2751700997),(1303,3173083187703512612868),(1344,22542538678277),(1348,8389361723),(1349,6510207044),(1354,56631426277455),(1368,120960709066900),(1378,1148518522239115272),(1391,1085494518219399313),(1395,8523849787),(1404,8389091383),(1412,123707272921142),(1425,68725987065885),(1447,8389115933),(1460,130307430326404),(1462,222105442828317),(1466,68726255534157),(1471,9445818463007429754929),(1472,7674638256168252850309),(1487,68725987041367),(1505,4161085457),(1514,5838921736),(1526,1117020816129425449),(1529,1148518522240155798),(1541,30829748465705265861550086),(1552,8389492795),(1573,68725986533393),(1578,572017629976780822),(1579,38386900045993434027507756),(1583,30829305680793252013326340),(1625,38386604776471821335707652),(1628,55528357437448),(1629,47833453936695),(1648,1153061708313141311),(1649,56630687752233),(1659,5838921769),(1708,1116993323036344440),(1715,5838921748),(1735,1135007721545826428),(1736,1040432131183337622),(1745,16644833367),(1814,16712073312),(1830,8892267504412428337297),(1832,6510190621),(1833,8523210793),(1847,53332421566493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733671 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b205fc0d912cd 0xef4333806d8096 0x1a8c0568c0b017e 0x2dc72980650d4e) (w 0x247405787ad15ce 0x5c00f85d30fbe 0x172004c00b0012 0x113c004401780d2)) (q (w 0x17600587d1003f 0x174219845300ed 0xc0c01b405d8012 0xc0c132805d15ce) (w 0xde005873b00ba 0x7c00484610fb5 0x109c19c405d853e 0x17600f805d0636))) (q (q (w 0x3dc06a80c51381 0x424034802f0182 0x30c116402f820a 0x133c07b80fb0e9e) (w 0x26ec05987d301aa 0x23c19f82150e6e 0x1a4082802f05da 0x243ed864f0f56)) (q (w 0xbe01b801f00ba 0x28bc6c883610fa5 0x31c06180d101aa 0x263c24280fb0e6e) (w 0x1f6c327802f00ea 0x1eac03480370012 0x1172017c01f00ba 0x3ec19e80610476)))) (q (q (q (w 0xad418982b901aa 0x1860348105031a 0x1cdc213846f1129 0x1843e9807f09ea) (w 0x2b62e9891d15ce 0x1241138911037d 0x31c0618303137e 0x263c03380fb0d4e)) (q (w 0x247405680751ca6 0xdc01785d315ce 0xbe00f805d0f56 0x7e017801f0fad) (w 0x13fc0b083a9036d 0xc6c62a82ab1976 0xbe219807301be 0x9601b8025003d))) (q (q (w 0xd44df80dd00c5 0x22c418b86950276 0x174c48e8733169e 0x1260128037003e) (w 0x1ab44df8035048d 0xc5c3a7869f0d4e 0xdc00f8339067e 0x1b5c13c80fc806b)) (q (w 0xd84267829f006a 0xd601b801f05b6 0xbc03081610296 0x16e2017c01f0866) (w 0x1a8c20682590136 0x1761a0868118ae 0x94267807f032a 0x7c57385d3123a))))) (q (q (q (q (w 0x27f40094063806e 0x17ac024806100c6 0xdc00f85d3123a 0x15040144013805e) (w 0x41413a87b68053 0xc6c02b402f8016 0xbc02bc8110093 0x1edc004801f0866)) (q (w 0x1eda017c013020a 0x12ec05c82750152 0x18600584330012 0x7c009802f0092) (w 0x22441880bc8093 0x29402080450036 0x1044b880ca8083 0x1a405280551ab2))) (q (q (w 0x1842f580490f6e 0x4e00f8013005e 0x32cc5b680bf0ccd 0x1942198167144a) (w 0x32ca017c01f1ca6 0x1060328303144a 0xdc267807f00b9 0x1982024c01f0ba6)) (q (w 0x1a8c60580bf00da 0x2b9c020804900ca 0xdc2e9891d1ca6 0xbc020c025003e) (w 0x2c13a402f8026 0x1edc219800900ae 0x2fb2024c01f005e 0x2e043b9807b03d2)))) (q (q (q (w 0x9340468e4d1332 0xcac03484010252 0x26fc03840558016 0x32e400f84050d2a) (w 0x1d0c02a87251786 0x24327848501a2 0xbc03a80370092 0xbcc5a740498026)) (q (w 0x20442e9891d0e86 0x4c00f80370092 0x4e0048453005e 0x1fec1328c570725) (w 0x1d0401a83030052 0x1ed40828ae7123a 0x174c01b8041004a 0x114c009801f00b6))) (q (q (w 0x44401340098012 0x1a401880b5056a 0xeb439d401381ea 0x2c021834d0016) (w 0x1fdc00180770012 0x2400587f30f5e 0x1645b68548803f 0x133c16d83610046)) (q (w 0x12c406740258012 0x2840eb802d001e 0x882013c61f0c82 0xd32012c009004a) (w 0x10cc0108029821e 0x96004801f004a 0x1f6440880ef1015 0xbe00480251026)))))) (q (q (q (q (q (w 0x16c00480271025 0x9601780251022 0x22c401c845b169d 0x7c26782210046) (w 0x8fa017c009004a 0x2a5408b40358632 0xd4354892d013a 0xd657c80950486)) (q (w 0xd418c874f086d 0x133c19c88b115f2 0x1d0c00f83030f6e 0x11a01ac025005e) (w 0xbc3ec8035089e 0x24014402f8012 0xbc00f802504fa 0x124c591401f8012))) (q (q (w 0x123c5ba8788804b 0x242678b23004a 0x6c04b88ca804b 0x34c07082b48053) (w 0x1a407c87dd0212 0x28a017c009020a 0x1a415c80850316 0xbc0488d8f020a)) (q (w 0x1a408280a500a2 0x114014402f803e 0x1d1c0c5803c8053 0x13401580c1008a) (w 0xd6004810500d2 0xad406a895b0115 0xd4014818b0572 0x134c052802f0bd6)))) (q (q (q (w 0x7c082806909f6 0x7bc040402f8016 0xad402780e1020e 0x294014818b0572) (w 0x204c014c10500d2 0x13ec269801f005e 0x23a00fc00b0012 0x2da401f85a50ae2)) (q (w 0xbe005801b1232 0x16d422b88030a31 0x741aa80ed001e 0x2ac41a48a8b005e) (w 0xea456f8255005a 0xe4348869b00a6 0x63c01180451ca2 0x11c00c81c50e52))) (q (q (w 0x1f740268415089e 0x243fb801f1002 0x324023400f8016 0x205400487dd089e) (w 0x243dd8009001e 0x66004805e801f 0x1d9c06186c10881 0xc0c6b388b115f2)) (q (w 0x24440a874701be 0x243dd87f7001e 0x9542d2400f8016 0xf9c29f83a90ada) (w 0x13142fc87150f6a 0x7618184751896 0x1f3a016c0090045 0x9c10587db075a))))) (q (q (q (q (w 0x7c0f0802d00a6 0xb6004800f0006 0x123409a83730885 0xbe06f83a90952) (w 0x1ce200cc0191019 0x1cf401780190176 0xb40078091003e 0xbc3f840198012)) (q (w 0x19741bd80ed0fda 0x1a4415485b50b6e 0x30c29c89bf18be 0x3dc07d87570ece) (w 0xb400f80df0032 0x1ccc00cc00b001e 0x544c580e8805f 0xea42b686490ed6))) (q (q (w 0x1eb411d87b50016 0x84017801d1162 0xb404880190f62 0x3e00f800f0006) (w 0x2be419f8319086d 0x7c462583030672 0x12dc25685610162 0x440887b70e86)) (q (w 0x1f6400280470ada 0x7c00787fd1026 0x6007880b0012 0x1a02002c00f0e85) (w 0x123401d81f10516 0x2d3c26083130632 0x2e7c336800508ea 0x1ff4013881115f2)))) (q (q (q (w 0x37c25d8813003e 0x24000800f0f6e 0x1ff2000c00f1016 0x1f9c409801f0416) (w 0x202c004800f0002 0xa44004001801e 0x16005800909a6 0x13406082ed0065)) (q (w 0xc4c06a80f70672 0x1a40c682b9056a 0x400f8005020a 0x13c022400f8012) (w 0x41c006802b03de 0xae415a800f105e 0x1a400f8005031a 0x7ba002c001020a))) (q (q (w 0x44006801b009e 0xad2007c10500d2 0x204c3fe818d065e 0x40348105000a) (w 0x1144000c009003e 0x1bc508800c800b 0x8ec124824f0162 0x1ca40b780790396)) (q (w 0x37c1b1882d124e 0x13400880050fba 0x3fc01887bb1002 0x7aa002c0090002) (w 0x177422880991392 0x1ed43fd880d1276 0x3fc00284910062 0x19b43c4400d8002))))))) (q (q (q (q (q (w 0x11443eb80df173e 0x1fc43fd84cf16ea 0x124400580090062 0x3400080ff000a) (w 0x3fc00284910f6a 0x142488e2d0002 0x1f2002c00101fe 0x5c0528087001e)) (q (w 0x1403480ff009a 0x134c01480090002 0x2c00280010062 0x1667b80068003) (w 0x400487bb0fd6 0x1ac3a3400d8016 0x240038091102a 0xce2007c00b0002))) (q (q (w 0x21c1768045021a 0x2400788130106 0x2402687eb001a 0x3e2e48178801b) (w 0x4600580050001 0x2c0008531000d 0x1ccc01287b0802f 0xc429580110f5e)) (q (w 0x40058007002e 0x1f8467187ce8023 0x1eb43f3803108a2 0x3400780270022) (w 0x39bc1c740118002 0xccc03281c30096 0x3ec05580070c02 0x44c78a8100ea)))) (q (q (q (w 0x3c00640178016 0x6606b8092801f 0x2c0008da3000d 0x419780190026) (w 0x1c00987e6800f 0x440078019065e 0x1f92003c001001a 0x2c0008007000a)) (q (w 0x203c5628016800b 0x1403a87b500d2 0x2400080070fca 0x1d1c04f8000800b) (w 0x2452003c0090f76 0x6ac2f684dd0872 0x308454482bd02de 0x113c3ee81d503ba))) (q (q (w 0x2ac189823d014e 0x32e419c833f01aa 0x30401982ed01f6 0xa7c3fb807501fa) (w 0x2c004800100d2 0x342298812801b 0x24002804d000e 0x1eac04f8022800f)) (q (w 0x2006c0090002 0x33845a7400f99ee 0x9f43d887330ada 0x3400787af00e6) (w 0x2c00486490006 0x3622783a68007 0xc006800f1611 0x6b2001c005000e))))) (q (q (q (w 0x540b7855516fe 0xe2c5f981b90b32 0x19245f684ab065e 0x1d407d80d500d2) (w 0x114c45b800b0002 0xe0028003000e 0x1ed403a8bd500a5 0x2452003c0090002)) (q (w 0x30841c784dd06be 0x70c3cf86a308de 0x12c540823d077a 0x2fcc0b781ad0356) (w 0x19429e80ab01aa 0x1da403a80fd01f6 0x16c3f8800700d2 0x203c229880b00a6))) (w 0x2400080050006 0x16 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h53 h56 h58 h59 h64 h78 h79 h96 h106 h108 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),Z2057,Z3193⟩,⟨(R Z270 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2361 106),Z3428⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1515 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩,⟨Z959,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2856,Z4024⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1142 21),(R u108 (R u106 Z2144 106) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z402,Z1355,Z2411,Z3519⟩,⟨(R u79 Z768 79),Z1571,Z2678,Z3913⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),Z2906,(R Z4046 u56 56)⟩⟩,⟨⟨Z88,(R u32 Z1193 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3292⟩,⟨Z459,Z1424,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3642⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z2770,(R (R Z3957 u56 56) u78 78)⟩,⟨Z1028,Z1957,(R u121 Z2942 121),Z4088⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u37 Z2290 37),Z3321⟩,⟨Z528,(R u85 Z1481 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3706⟩,⟨Z925,(R u36 Z1771 36),Z2804,Z4001⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),(R u121 Z3138 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R Z2063 u100 100),Z3200⟩,⟨(R (R Z326 u5 5) u15 15),Z1319,(R u106 Z2372 106),Z3449⟩,⟨(R (R Z669 u69 69) u78 78),Z1525,Z2627,Z3866⟩,⟨Z969,(R u37 Z1873 37),Z2888,Z4029⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R u108 (R u106 Z2154 106) 108),Z3241⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3525⟩,⟨(R u79 Z812 79),(R u79 Z1595 79),Z2686,Z3917⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2910,Z4052⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R u108 Z2205 108),Z3298⟩,⟨(R u12 Z471 12),(R (R Z1443 u76 76) u96 96),(R u108 Z2480 108),Z3661⟩,⟨Z899,Z1712,(R (R Z2777 u53 53) u56 56),Z3981⟩,⟨Z1033,(R u37 Z1961 37),Z3052,Z4098⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1265 121),Z2329,Z3326⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),Z2577,Z3749⟩,⟨Z932,Z1782,(R (R Z2829 u53 53) u56 56),Z4006⟩,⟨(R u85 Z1068 85),(R u36 Z2016 36),Z3155,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u57 Z2083 57),(R Z3207 u122 122)⟩,⟨(R u79 Z343 79),Z1328,Z2385,Z3495⟩,⟨(R (R Z693 u16 16) u142 142),(R (R Z1550 u78 78) u96 96),(R Z2641 u123 123),Z3900⟩,⟨Z979,(R u101 Z1889 101),Z2894,Z4033⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R (R u106 Z2168 106) u122 122),Z3252⟩,⟨(R u1 Z417 1),Z1375,(R u79 Z2424 79),Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1599 79),(R Z2696 u100 100),(R Z3944 u78 78)⟩,⟨Z1016,(R u101 Z1932 101),(R u57 Z2925 57),Z4058⟩⟩,⟨⟨(R u65 Z117 65),Z1221,(R u108 (R u106 Z2252 106) 108),Z3307⟩,⟨(R u106 Z505 106),(R u21 Z1449 21),(R u121 Z2516 121),Z3668⟩,⟨Z904,(R (R Z1737 u33 33) u42 42),Z2793,Z3985⟩,⟨Z1039,(R u37 Z1972 37),Z3105,Z4125⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1277 121),Z2343,Z3390⟩,⟨(R u79 Z557 79),(R u32 Z1503 32),(R Z2588 u122 122),Z3810⟩,⟨Z941,Z1809,Z2839,Z4012⟩,⟨Z1076,(R u36 Z2029 36),Z3178,(R Z4144 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3226⟩,⟨(R (R Z379 u16 16) u136 136),(R Z1338 u122 122),Z2394,Z3501⟩,⟨(R u79 Z755 79),(R u32 Z1558 32),(R Z2646 u123 123),Z3908⟩,⟨Z984,(R u101 Z1894 101),Z2900,Z4041⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2185,(R Z3260 u123 123)⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),(R u79 Z2428 79),Z3632⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),(R Z3952 u78 78)⟩,⟨Z1020,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R Z1230 u96 96),(R u37 Z2278 37),(R Z3316 u96 96)⟩,⟨(R u12 Z516 12),(R u21 Z1461 21),Z2548,Z3694⟩,⟨Z921,(R u106 Z1758 106),Z2797,Z3997⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u57 Z3117 57),Z4130⟩⟩,⟨⟨Z179,Z1293,(R Z2351 u42 42),Z3420⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1511 32),(R Z2593 u122 122),Z3817⟩,⟨Z946,(R Z1814 u100 100),Z2849,Z4016⟩,⟨(R u21 Z1080 21),Z2047,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4155 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R Z2058 u100 100),Z3194⟩,⟨Z285,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3430⟩,⟨(R u79 Z656 79),(R u32 Z1516 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩,⟨Z962,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2858,Z4025⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1143 21),(R u108 (R u106 Z2145 106) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z403,Z1358,(R u79 Z2412 79),Z3521⟩,⟨(R u79 Z773 79),(R Z1579 u15 15),Z2680,(R Z3914 u56 56)⟩,⟨Z992,Z1905,Z2907,Z4047⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1196 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u12 Z460 12),Z1429,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3645⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),Z2771,(R Z3958 u78 78)⟩,⟨Z1030,Z1958,(R u121 Z2943 121),Z4090⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1248 57),(R u101 Z2310 101),Z3322⟩,⟨Z532,(R u85 Z1482 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨Z927,(R u36 Z1773 36),Z2806,Z4002⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z3143 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2064,Z3204⟩,⟨(R u79 Z331 79),Z1322,(R Z2379 u78 78),Z3488⟩,⟨Z688,Z1533,Z2630,Z3868⟩,⟨Z970,(R u37 Z1875 37),Z2889,(R Z4030 u56 56)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1157 85),(R u108 (R u106 Z2156 106) 108),Z3246⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3545⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u79 Z1596 79),Z2688,(R Z3941 u78 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2911,Z4055⟩⟩,⟨⟨(R u1 Z103 1),Z1215,Z2214,Z3301⟩,⟨(R u12 Z473 12),(R (R Z1445 u76 76) u96 96),Z2485,Z3663⟩,⟨Z900,(R u36 Z1724 36),Z2790,Z3982⟩,⟨Z1036,(R u37 Z1969 37),(R u108 Z3095 108),Z4100⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1268 121),Z2332,Z3327⟩,⟨Z554,Z1496,Z2580,Z3752⟩,⟨Z933,Z1785,(R (R Z2830 u53 53) u56 56),Z4008⟩,⟨(R u85 Z1069 85),(R u36 Z2018 36),Z3158,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R (R Z2086 u33 33) u42 42),(R Z3209 u122 122)⟩,⟨(R u79 Z346 79),Z1331,Z2387,Z3496⟩,⟨(R (R Z694 u16 16) u142 142),Z1553,(R Z2642 u123 123),Z3901⟩,⟨Z980,(R u101 Z1890 101),Z2896,Z4034⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1168 85),Z2170,Z3257⟩,⟨(R u1 Z421 1),Z1384,Z2425,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1608 32),(R Z2697 u100 100),(R Z3945 u78 78)⟩,⟨Z1017,(R u101 Z1933 101),(R u57 Z2926 57),Z4060⟩⟩,⟨⟨(R u65 Z118 65),Z1224,(R u108 (R u106 Z2261 106) 108),(R Z3313 u96 96)⟩,⟨(R (R Z506 u76 76) u78 78),(R u21 Z1452 21),Z2537,Z3670⟩,⟨Z906,(R u106 Z1755 106),Z2794,Z3986⟩,⟨Z1040,(R u37 Z1974 37),(R u57 Z3106 57),Z4126⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1280 121),Z2344,Z3415⟩,⟨Z558,(R u32 Z1504 32),(R Z2589 u122 122),Z3811⟩,⟨Z943,Z1810,Z2840,Z4013⟩,⟨(R u21 Z1077 21),(R Z2035 u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1133 21),(R u121 Z2102 121),Z3227⟩,⟨Z381,(R Z1339 u122 122),Z2399,Z3505⟩,⟨(R u79 Z756 79),(R u32 Z1560 32),Z2674,Z3909⟩,⟨Z985,(R u101 Z1895 101),Z2901,Z4042⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2188,(R Z3262 u123 123)⟩,⟨(R u65 Z447 65),(R Z1392 u123 123),Z2435,Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),(R Z3953 u78 78)⟩,⟨Z1022,(R u101 Z1938 101),(R u121 Z2939 121),Z4064⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u37 Z2281 37),Z3317⟩,⟨(R u12 Z520 12),(R u21 Z1462 21),Z2551,Z3697⟩,⟨Z922,(R Z1761 u100 100),Z2798,Z3998⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),(R u57 Z3118 57),Z4131⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1296,(R Z2354 u42 42),Z3422⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1512 32),Z2594,Z3818⟩,⟨Z954,(R u36 Z1822 36),Z2850,Z4017⟩,⟨(R u21 Z1081 21),Z2051,Z3187,(R Z4150 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R Z2059 u100 100),Z3198⟩,⟨Z286,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3445⟩,⟨(R u79 Z657 79),Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩,⟨Z967,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2886,Z4026⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R u108 (R u106 Z2147 106) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2414,Z3522⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2682,Z3915⟩,⟨Z995,(R u37 Z1906 37),Z2908,Z4048⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),(R u108 Z2201 108),Z3295⟩,⟨(R u12 Z462 12),Z1435,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3649⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),Z2773,(R Z3959 u78 78)⟩,⟨Z1031,(R u37 Z1959 37),(R u121 Z2944 121),Z4094⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1251 57),(R u101 Z2322 101),Z3323⟩,⟨(R Z538 u15 15),(R u85 Z1488 85),(R (R Z2566 u58 58) u178 178),Z3746⟩,⟨Z929,(R u36 Z1774 36),Z2823,Z4003⟩,⟨(R u85 Z1064 85),Z2009,(R u121 Z3144 121),(R Z4137 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4163 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),(R u57 Z2076 57),(R Z3205 u122 122)⟩,⟨(R u79 Z334 79),Z1325,Z2382,Z3489⟩,⟨Z690,Z1544,Z2636,(R Z3896 u78 78)⟩,⟨Z971,(R u37 Z1879 37),Z2890,Z4031⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u108 (R u106 Z2158 106) 108),Z3247⟩,⟨(R u1 Z414 1),Z1369,Z2420,Z3546⟩,⟨Z830,Z1597,Z2691,(R Z3942 u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u57 Z2923 57),Z4056⟩⟩,⟨⟨(R u1 Z104 1),Z1218,(R Z2222 u123 123),Z3302⟩,⟨(R Z484 u42 42),(R (R Z1446 u76 76) u96 96),Z2488,Z3665⟩,⟨Z901,(R u36 Z1725 36),Z2791,Z3983⟩,⟨Z1037,(R u37 Z1970 37),(R u108 Z3097 108),Z4102⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1271 121),Z2333,Z3328⟩,⟨(R u79 Z555 79),Z1500,Z2583,Z3756⟩,⟨Z934,(R Z1791 u33 33),Z2837,(R Z4009 u56 56)⟩,⟨(R u85 Z1073 85),(R u36 Z2022 36),Z3166,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u121 (R u106 Z2093 106) 121),(R Z3210 u122 122)⟩,⟨Z353,(R Z1336 u122 122),Z2388,Z3498⟩,⟨(R (R Z695 u16 16) u142 142),(R u32 Z1554 32),(R Z2644 u123 123),Z3902⟩,⟨Z982,(R u101 Z1891 101),Z2897,Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2181,(R Z3258 u123 123)⟩,⟨(R Z429 u137 137),(R Z1389 u123 123),(R u79 Z2426 79),Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R Z2699 u100 100),(R Z3948 u78 78)⟩,⟨Z1018,(R u101 Z1934 101),(R u57 Z2927 57),(R Z4061 u56 56)⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R u108 (R (R Z2274 u76 76) u100 100) 108),(R Z3314 u96 96)⟩,⟨Z512,(R u21 Z1456 21),Z2541,Z3689⟩,⟨Z908,(R u106 Z1756 106),Z2795,Z3990⟩,⟨Z1041,(R Z1983 u167 167),(R u57 Z3111 57),Z4128⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1282,Z2345,Z3417⟩,⟨(R u12 Z567 12),Z1507,(R Z2591 u122 122),Z3813⟩,⟨Z944,Z1811,Z2841,Z4014⟩,⟨(R u21 Z1078 21),Z2045,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4146⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),(R u121 Z2106 121),Z3231⟩,⟨Z387,(R Z1340 u122 122),(R Z2406 u15 15),Z3506⟩,⟨(R u79 Z759 79),(R u32 Z1562 32),Z2675,Z3910⟩,⟨Z988,(R u101 Z1896 101),Z2903,Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),Z2437,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),(R Z3954 u78 78)⟩,⟨Z1024,(R u101 Z1939 101),(R u121 Z2940 121),Z4084⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R u37 Z2284 37),Z3318⟩,⟨(R u12 Z521 12),(R u85 Z1475 85),Z2560,Z3701⟩,⟨Z923,Z1765,Z2802,Z3999⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1996 101),(R u121 Z3132 121),Z4132⟩⟩,⟨⟨Z247,Z1305,(R u106 Z2356 106),Z3425⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2610,Z3820⟩,⟨Z956,(R u36 Z1825 36),Z2851,Z4018⟩,⟨(R u21 Z1083 21),Z2052,Z3188,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4159,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1107 85),(R Z2062 u100 100),Z3199⟩,⟨(R (R Z298 u69 69) u78 78),Z1317,Z2369,Z3446⟩,⟨(R u79 Z660 79),Z1519,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3854⟩,⟨Z968,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2887,Z4027⟩⟩,⟨⟨(R u1 Z40 1),(R Z1154 u151 151),(R u106 Z2152 106),Z3239⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2416,Z3524⟩,⟨(R u79 Z776 79),Z1592,Z2684,Z3916⟩,⟨Z1001,(R u37 Z1907 37),Z2909,Z4049⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),(R u108 Z2203 108),Z3296⟩,⟨(R u12 Z470 12),(R (R Z1441 u76 76) u96 96),(R u108 Z2478 108),Z3651⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),(R (R Z2776 u53 53) u56 56),(R Z3960 u78 78)⟩,⟨Z1032,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4096 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1256,Z2325,Z3325⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3747⟩,⟨Z930,(R u36 Z1775 36),Z2824,Z4004⟩,⟨(R u85 Z1066 85),Z2011,(R u121 Z3150 121),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4164 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u57 Z2080 57),(R Z3206 u122 122)⟩,⟨(R u79 Z335 79),Z1326,Z2383,Z3491⟩,⟨(R (R Z692 u16 16) u142 142),(R (R Z1547 u78 78) u96 96),Z2639,Z3899⟩,⟨Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2893,Z4032⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1166 85),(R u106 Z2161 106),Z3251⟩,⟨(R u1 Z415 1),Z1372,(R u79 Z2421 79),Z3557⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1598 79),(R Z2694 u100 100),(R Z3943 u78 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u57 Z2924 57),Z4057⟩⟩,⟨⟨(R u65 Z116 65),Z1220,(R u108 (R u106 Z2250 106) 108),Z3304⟩,⟨(R u106 Z495 106),Z1447,(R u57 Z2490 57),Z3666⟩,⟨Z903,(R u36 Z1728 36),Z2792,Z3984⟩,⟨Z1038,(R u37 Z1971 37),(R (R Z3100 u122 122) u123 123),Z4124⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1274 121),Z2339,Z3375⟩,⟨(R u79 Z556 79),(R u32 Z1501 32),Z2586,Z3757⟩,⟨Z936,Z1808,Z2838,(R Z4010 u56 56)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2026,Z3167,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3211⟩,⟨(R (R Z375 u16 16) u136 136),(R Z1337 u122 122),Z2390,Z3500⟩,⟨(R u79 Z752 79),(R u32 Z1557 32),(R Z2645 u123 123),Z3905⟩,⟨Z983,(R u101 Z1892 101),Z2898,Z4040⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1171 85),Z2183,(R Z3259 u123 123)⟩,⟨(R u65 Z434 65),(R Z1390 u123 123),(R u79 Z2427 79),Z3613⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),(R Z3951 u78 78)⟩,⟨Z1019,(R u101 Z1936 101),(R u57 Z2928 57),Z4062⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),Z2276,(R Z3315 u96 96)⟩,⟨(R u12 Z515 12),(R u21 Z1458 21),Z2547,Z3690⟩,⟨Z920,Z1757,Z2796,Z3992⟩,⟨(R u21 Z1045 21),(R u101 Z1985 101),(R u57 Z3112 57),(R Z4129 u56 56)⟩⟩,⟨⟨Z173,Z1288,Z2349,Z3418⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1510,(R Z2592 u122 122),Z3816⟩,⟨Z945,(R Z1813 u100 100),Z2842,Z4015⟩,⟨(R u21 Z1079 21),Z2046,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1141 21),(R u121 Z2109 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z400,Z1341,(R Z2408 u15 15),Z3517⟩,⟨(R u79 Z767 79),Z1566,Z2677,Z3911⟩,⟨Z989,(R u101 Z1898 101),Z2905,Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1190 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3291⟩,⟨Z455,Z1422,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨Z883,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2753,(R Z3956 u78 78)⟩,⟨Z1026,(R u101 Z1941 101),(R u121 Z2941 121),Z4086⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u37 Z2287 37),Z3319⟩,⟨(R u12 Z522 12),(R u85 Z1478 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3703⟩,⟨Z924,(R u36 Z1770 36),Z2803,Z4000⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R u121 Z3137 121),Z4133⟩⟩,⟨⟨Z267,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3427⟩,⟨Z618,(R u32 Z1514 32),Z2613,Z3821⟩,⟨Z957,(R u36 Z1831 36),Z2855,Z4021⟩,⟨(R u21 Z1085 21),Z2053,Z3192,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
