import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2733369 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 1761367) (lf 139105000063164)) (node (lf 13758505101) (lf 103915996881045) (lf 17114587343) (lf 3244351)) (node (lf 1532059) (lf 35738289143856) (lf 57731273498665) (lf 138548129792016)) (node (lf 6641602578041397330052) (lf 1679437) (lf 130857723298000) (lf 15301640259))) (node (node (lf 4630585349) (lf 4228243471) (lf 9076770979996205891734) (lf 3187075)) (node (lf 2951623176328392572936) (lf 16644513960) (lf 1013431976446263456) (lf 3342667)) (node (lf 12819112087) (lf 6778560517) (lf 136904835899561) (lf 1335403)) (node (lf 127005338443943) (lf 6376005711) (lf 2023603) (lf 126458199326806))) (node (node (lf 4764803079) (lf 35737416572945) (lf 14967070875) (lf 3277077)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 130307766132933) (lf 3162467)) (node (lf 1319057) (lf 118211393151111) (lf 13429720636300764741676) (lf 11275165736)) (node (lf 101716705222823) (lf 5436465169) (lf 136905775325369) (lf 136354743648356))) (node (node (lf 2751537159) (lf 417811) (lf 12913288357382577635406) (lf 3195179)) (node (lf 5838659591) (lf 1564735) (lf 4058752127208773959718) (lf 3187075)) (node (lf 55528894308389) (lf 876621) (lf 17114718439) (lf 139650057355316)) (node (lf 876603) (lf 6107619411) (lf 16980598971) (lf 139654889193596)))) (node (node (node (lf 1106053) (lf 11611185293) (lf 51682885648454) (lf 69827176546398)) (node (lf 1216014783430647814) (lf 846776247694688404) (lf 53332690051105) (lf 3293509)) (node (lf 14698373275) (lf 1597507) (lf 8121032805) (lf 524323)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 130857454665904) (lf 876611))) (node (node (lf 4630814725) (lf 12819243183) (lf 16711885015) (lf 3260675)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 106993846205060452603936802) (lf 3227987)) (node (lf 14966841499) (lf 15369543813) (lf 909419) (lf 16912449571)) (node (lf 1035923583015338118) (lf 7449862223) (lf 1859795) (lf 138552827412566))) (node (node (lf 4765048839) (lf 11879702697) (lf 1567305453124927564) (lf 3211553)) (node (lf 1243022085866012676) (lf 68723839311917) (lf 1062977070778040484) (lf 3195245)) (node (lf 303139) (lf 1035941177349128326) (lf 15906676909) (lf 139649252048936)) (node (lf 128104984289445) (lf 53331750395921) (lf 136905708208312) (lf 15772467302))) (node (node (lf 73733) (lf 837768498751226002) (lf 123710025162959) (lf 3326251)) (node (lf 14429642899) (lf 8523358271) (lf 131407277777095) (lf 10939924496)) (node (lf 55528894275589) (lf 876635) (lf 17114718383) (lf 15033172032)) (node (lf 1433763) (lf 1761491) (lf 9372081034554964132026) (lf 1433763)))) (node (node (node (lf 1335431) (lf 8707709976289488437388) (lf 122610110881991) (lf 140204578824415)) (node (lf 113811198713999) (lf 4228177943) (lf 53332622934048) (lf 3227975)) (node (lf 12684894357) (lf 811075) (lf 15638257893) (lf 1597603)) (node (lf 2751782919) (lf 14027432133) (lf 1007667) (lf 16643981379))) (node (node (lf 11074117765) (lf 16040583343) (lf 1794139) (lf 3178765)) (node (lf 1543675923) (lf 12819341499) (lf 59930162520133) (lf 3277149)) (node (lf 999903581619536014) (lf 6912860231) (lf 1958123) (lf 98967321215016)) (node (lf 26940786663433) (lf 14966972615) (lf 17114800375) (lf 15033262176))) (node (node (lf 11208351879) (lf 11879686289) (lf 69825498701915) (lf 3227941)) (node (lf 12147925125) (lf 11658900734477227950124) (lf 1892455) (lf 3162479)) (node (lf 1351843) (lf 5436383241) (lf 139104127590573) (lf 117659824472116)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 8523849851) (lf 16643981419))) (node (node (lf 92918464454791) (lf 32988906012692) (lf 15101321423) (lf 3260721)) (node (lf 2214780937) (lf 11732696719620923932718) (lf 9076870068535266394278) (lf 9664225296)) (node (lf 99517413531813) (lf 1794253) (lf 131407143362735) (lf 1925184)) (node (lf 1925307) (lf 14430134419) (lf 68726792364093) (lf 1925307)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 135804250415255) (lf 1148555359906676926)) (node (lf 13892968591) (lf 4161060886) (lf 123709958062288) (lf 3195211)) (node (lf 103364428988556) (lf 1859779) (lf 15638257833) (lf 15301640227)) (node (lf 6912598055) (lf 15906480269) (lf 67076786634802) (lf 17046683715))) (node (node (lf 13221798021) (lf 35737416622121) (lf 6241869851) (lf 3326223)) (node (lf 3025491222364862709779) (lf 16845856923) (lf 486445941139456036) (lf 3244383)) (node (lf 6509830161) (lf 56630687948871) (lf 68726792429645) (lf 117659019165736)) (node (lf 468400752277372936) (lf 16040714383) (lf 17114783959) (lf 139653010145376))) (node (node (lf 13356032135) (lf 434227) (lf 69825364451415) (lf 3227943)) (node (lf 1237015) (lf 12685058221) (lf 56631493189671) (lf 3285391)) (node (lf 1351717) (lf 57179973926920) (lf 69826438291535) (lf 12080472116)) (node (lf 483373) (lf 14027432081) (lf 8523833403) (lf 17046683755))) (node (node (lf 1207006484530044932) (lf 103915996995749) (lf 17114587355) (lf 3244349)) (node (lf 2147663880) (lf 35738356260913) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 125905424130181) (lf 1925327) (lf 16040927441) (lf 14362001475)) (node (lf 4094042157) (lf 14497235092) (lf 68726725247036) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 52232641470535) (lf 16980476092)) (node (lf 11610988677) (lf 846777897163571364) (lf 9371954918371161194702) (lf 3277119)) (node (lf 1794203) (lf 35738289143840) (lf 8121032807) (lf 139647641436176)) (node (lf 8412526040113757855906) (lf 5436448837) (lf 130857723297968) (lf 15302418532))) (node (node (lf 1409392645) (lf 7449600047) (lf 9076798002144061472918) (lf 3195139)) (node (lf 6493974569610265067656) (lf 1531963) (lf 123709555343520) (lf 3178833)) (node (lf 14966595727) (lf 11953940561512599404548) (lf 16712016041) (lf 1925283)) (node (lf 127004935774343) (lf 7449747535) (lf 2056419) (lf 14362173526))) (node (node (lf 1543626759) (lf 11215841098488869093392) (lf 1126021967331868826) (lf 3293461)) (node (lf 1220629) (lf 68723570860085) (lf 128108474179749) (lf 3195235)) (node (lf 1843361) (lf 127007486173319) (lf 13429788191944845393964) (lf 15771959336)) (node (lf 128104984289447) (lf 53331750412305) (lf 136904835801273) (lf 138553766936676))) (node (node (lf 73735) (lf 12550840499) (lf 123710025195735) (lf 3244331)) (node (lf 712727) (lf 4362592315) (lf 468430992672604198) (lf 3219847)) (node (lf 55528088969221) (lf 647235) (lf 16040911055) (lf 548928)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 17114816731) (lf 10994736881380318609442)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 51682885648406) (lf 69827176546366)) (node (lf 9731956871) (lf 846777897163456660) (lf 53332689952801) (lf 3342661)) (node (lf 10805797013) (lf 565315) (lf 66527500738601) (lf 1335360)) (node (lf 1368103) (lf 7315497029) (lf 129757943038128) (lf 1925187))) (node (node (lf 2508919334607006007301) (lf 12819226791) (lf 136904298930391) (lf 3293443)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 15504023779) (lf 3277139)) (node (lf 999887088542466190) (lf 1026932878448541828) (lf 876643) (lf 16912769148)) (node (lf 1384489) (lf 14027448519) (lf 1859763) (lf 139652339056726))) (node (node (lf 10134560903) (lf 11879702673) (lf 1567320846287716428) (lf 3293473)) (node (lf 12147925139) (lf 68723570810925) (lf 1044961022799544484) (lf 3244397)) (node (lf 319523) (lf 1035945575395639430) (lf 16980484301) (lf 12080119860)) (node (lf 128105521160357) (lf 6510223377) (lf 1121531562716496056) (lf 136354877866086))) (node (node (lf 2751602697) (lf 1482805) (lf 140202833862871) (lf 3178801)) (node (lf 14429642887) (lf 69823350956079) (lf 128108608413863) (lf 92368640737296)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 16040714415) (lf 15301640256)) (node (lf 1532079) (lf 1794259) (lf 2072701) (lf 1532079)))) (node (node (node (lf 1597575) (lf 1433647) (lf 122610110881943) (lf 1148555360443678942)) (node (lf 11745222791) (lf 4161159206) (lf 53332622835744) (lf 3293511)) (node (lf 846764701211852940) (lf 1614019) (lf 136904835916005) (lf 14362001443)) (node (lf 6912548903) (lf 15906513101) (lf 811091) (lf 16644595832))) (node (node (lf 13221601413) (lf 16040452239) (lf 6376104027) (lf 3195149)) (node (lf 3422724115) (lf 12685107379) (lf 59930162520101) (lf 3293533)) (node (lf 999903581216882830) (lf 6912925767) (lf 1925347) (lf 11274813480)) (node (lf 26940786647049) (lf 16040714439) (lf 16712130791) (lf 15772418144))) (node (node (lf 13355835527) (lf 11879653521) (lf 53332690001999) (lf 3309861)) (node (lf 1220741) (lf 12685107381) (lf 57731273252903) (lf 3211631)) (node (lf 1368227) (lf 57179973926980) (lf 130307497500845) (lf 123157382692916)) (node (lf 8560081976655523119240) (lf 14027448465) (lf 8389615707) (lf 16644923512))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 17114603743) (lf 3326257)) (node (lf 2214764553) (lf 17114325179) (lf 8781695141208057757862) (lf 13087408144)) (node (lf 125905692598437) (lf 1925325) (lf 140203773255855) (lf 16643981376)) (node (lf 1053944579064430754) (lf 14698569875) (lf 68727664902236) (lf 1053944579064430754)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (lf 1187857) (lf 136901614280873) (lf 1013431976446263456) (lf 3244363)) (node (lf 103364831641740) (lf 1613893) (lf 136904835915945) (lf 15302156388)) (node (lf 6912532487) (lf 1062963875027648652) (lf 2056439) (lf 17047249022))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 6376087635) (lf 3178773)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 468429893160960036) (lf 3293535)) (node (lf 6510092321) (lf 56630687883271) (lf 68726792429613) (lf 123156577386536)) (node (lf 468400752277356552) (lf 8781650092566125265038) (lf 16577781975) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 69825364418639) (lf 3309863)) (node (lf 188435) (lf 139100905971885) (lf 61029808136231) (lf 3309935)) (node (lf 29140078370853) (lf 57179973910536) (lf 69826438291503) (lf 15772057652)) (node (lf 876589) (lf 15101206673) (lf 114248139091603012690067514) (lf 17047576702))) (node (node (lf 9731940485) (lf 103916265447589) (lf 140202699579599) (lf 3277117)) (node (lf 2147647496) (lf 35738356260897) (lf 1908841) (lf 126453501706256)) (node (lf 99517413499013) (lf 1794243) (lf 15906709713) (lf 14362894422)) (node (lf 7315267629) (lf 118761350267028) (lf 16980590828) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 52232641470487) (lf 2089087)) (node (lf 13758734477) (lf 846777897163571348) (lf 1843297) (lf 3350935)) (node (lf 14698111123) (lf 35738289045536) (lf 66527500754985) (lf 11275624488)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 1071986469257216176) (lf 15435874371))) (node (node (lf 2483200005) (lf 4058562945784431820814) (lf 9076798001593970114710) (lf 3227907)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 1859683) (lf 3293521)) (node (lf 14966841505) (lf 15369609413) (lf 1925227) (lf 16643981347)) (node (lf 127005338427527) (lf 6375989319) (lf 2056403) (lf 15772336214))) (node (node (lf 2617434119) (lf 11215908654132681342992) (lf 68725987057755) (lf 3195163)) (node (lf 3556941843) (lf 35738221977645) (lf 130307497435301) (lf 3228003)) (node (lf 15100813457) (lf 127008023044231) (lf 16980484325) (lf 136350717116456)) (node (lf 128105521160359) (lf 6510223437) (lf 136905708339416) (lf 139653278580836))) (node (node (lf 1140924421) (lf 12148170899) (lf 140202833862875) (lf 3260715)) (node (lf 5838659603) (lf 69823350956091) (lf 495453140528185382) (lf 3277179)) (node (lf 55528894341157) (lf 745551) (lf 16040911023) (lf 1597504)) (node (lf 1433773) (lf 6107586579) (lf 17114816699) (lf 1433773)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 47834259308566) (lf 69827176415294)) (node (lf 11745239183) (lf 4228276247) (lf 53332555735073) (lf 3162439)) (node (lf 12684894363) (lf 581699) (lf 7047258153) (lf 548899)) (node (lf 3154452519) (lf 7315628109) (lf 1007715) (lf 1597547))) (node (node (lf 11074084997) (lf 11745419407) (lf 16711950553) (lf 3326211)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 8634112179769926238370) (lf 3342675)) (node (lf 999903581619568790) (lf 1630279) (lf 1007723) (lf 17046683683)) (node (lf 26940786663461) (lf 14966989007) (lf 1728691) (lf 125359358771296))) (node (node (lf 11208302727) (lf 97318390276241) (lf 1826911) (lf 3178789)) (node (lf 1220755) (lf 11658630518499585720364) (lf 1062975421309026468) (lf 3309933)) (node (lf 417827) (lf 4765294601) (lf 16980484269) (lf 12080144436)) (node (lf 128104447385737) (lf 12396644407632502292496) (lf 136904768684216) (lf 138553901154406))) (node (node (lf 139273) (lf 33538661720085) (lf 15101321431) (lf 3211569)) (node (lf 2214780949) (lf 8523341883) (lf 131407143297191) (lf 98965710602256)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 140203773452495) (lf 15435874368)) (node (lf 1925295) (lf 1728659) (lf 68727732019293) (lf 1925295)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 135804250415303) (lf 1148555360443678910)) (node (lf 13892706439) (lf 4161159190) (lf 53332488618016) (lf 3342663)) (node (lf 87971266199692) (lf 1630403) (lf 128108608659625) (lf 14362632278)) (node (lf 56627600613383) (lf 15906480325) (lf 811059) (lf 16912449603))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 6241869907) (lf 3260685)) (node (lf 5570207763) (lf 12685107355) (lf 59930162274341) (lf 3342685)) (node (lf 1318945) (lf 5839052807) (lf 2056427) (lf 11274838056)) (node (lf 468400752277372964) (lf 13893165199) (lf 16712130775) (lf 136354475212896))) (node (node (lf 11208417415) (lf 797232803100295312) (lf 69825498701911) (lf 3326245)) (node (lf 1482901) (lf 139100906021045) (lf 61029808365639) (lf 3244399)) (node (lf 1466531) (lf 43985163288584) (lf 9298226494919463764140) (lf 125356405981236)) (node (lf 8560118009301034123400) (lf 15101206733) (lf 8389615675) (lf 16912449643))) (node (node (lf 92368171745412) (lf 32988905898004) (lf 140202699612375) (lf 3178813)) (node (lf 2147663892) (lf 17114325167) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 99517145063557) (lf 1695939) (lf 9372022478413690945710) (lf 16912449600)) (node (lf 1417261) (lf 14564237461) (lf 68727664902204) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 3154436111) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 44533509398537) (lf 12416614568) (lf 123709958062240) (lf 3260747)) (node (lf 10805797007) (lf 6778626117) (lf 16712016101) (lf 15435874339)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 2023651) (lf 123159664394326))) (node (node (lf 1543577607) (lf 35737416605737) (lf 8255168603) (lf 3195157)) (node (lf 10403094675) (lf 1548349) (lf 486445941139210276) (lf 3318163)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 59930162339885) (lf 125355600674856)) (node (lf 97318121824421) (lf 1712209) (lf 2039929) (lf 15301697636))) (node (node (lf 1122313) (lf 3557187603) (lf 12913153249393756520526) (lf 3326247)) (node (lf 5838659603) (lf 16980091061) (lf 495453140528414790) (lf 3342703)) (node (lf 55528357437477) (lf 630851) (lf 13503516619794991923246) (lf 136351522422836)) (node (lf 385059) (lf 1008921229322190992) (lf 17114833147) (lf 138555109113976))) (node (node (lf 112709673787525) (lf 103916265447573) (lf 14967038159) (lf 3326269)) (node (lf 155037179535378) (lf 35738356162593) (lf 66527500755045) (lf 15771762704)) (node (lf 125906229502117) (lf 1925339) (lf 15906513073) (lf 15033172035)) (node (lf 4094009381) (lf 14094467220) (lf 139105000063164) (lf 4094009381))))) (node (node (node (node (lf 9518817198302440767492) (lf 12684992677) (lf 52232641372183) (lf 69826438225983)) (node (lf 918828891648401540) (lf 828761849185206420) (lf 53332690051153) (lf 3227973)) (node (lf 14698373275) (lf 35738154827808) (lf 7047274537) (lf 12080930868)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 130857723101360) (lf 15436636262))) (node (node (lf 4630683653) (lf 11879702695) (lf 15101272279) (lf 3252619)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 6913040483) (lf 3162451)) (node (lf 10403111055) (lf 13758931077) (lf 893035) (lf 16644333688)) (node (lf 783718705347707014) (lf 7449731143) (lf 2056371) (lf 136353804124246))) (node (node (lf 4764917767) (lf 97318524493969) (lf 68725987057741) (lf 3244315)) (node (lf 3556941829) (lf 68723839311925) (lf 1062977070778040516) (lf 3178861)) (node (lf 15100813457) (lf 963883583311200390) (lf 15906676941) (lf 138549740404776)) (node (lf 101716705222821) (lf 5436448785) (lf 136905708339384) (lf 15435915366))) (node (node (lf 2751537157) (lf 12550824083) (lf 15101321435) (lf 3309867)) (node (lf 5838659591) (lf 4362592303) (lf 495452590436827174) (lf 3309947)) (node (lf 55528357404677) (lf 745539) (lf 17114718415) (lf 14362001472)) (node (lf 1925293) (lf 12470404365078690807826) (lf 16846119099) (lf 1925293)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 51682885550102) (lf 69826371108926)) (node (lf 13892722831) (lf 3422871575) (lf 53332622934096) (lf 3211591)) (node (lf 12684845205) (lf 680003) (lf 8121032745) (lf 1335363)) (node (lf 56628003282983) (lf 6241755149) (lf 1007699) (lf 1925315))) (node (node (lf 13221568645) (lf 16040452263) (lf 136354476007638) (lf 3350935)) (node (lf 1204243) (lf 4501284810151336230938) (lf 1876069) (lf 3178845)) (node (lf 999903581619568782) (lf 5839118407) (lf 1941739) (lf 17046986878)) (node (lf 22542605918217) (lf 16040730831) (lf 1126035161941164210) (lf 126458870415456))) (node (node (lf 13355786375) (lf 11879686313) (lf 53332690034775) (lf 3195173)) (node (lf 12147925139) (lf 11658900736126696767532) (lf 1062977070777794724) (lf 3342701)) (node (lf 811043) (lf 5436399625) (lf 15906480301) (lf 13087703092)) (node (lf 128105521225897) (lf 15101206735) (lf 2056315) (lf 139653412798566))) (node (node (lf 335881) (lf 32988906012708) (lf 140202833862863) (lf 3244337)) (node (lf 1543675913) (lf 8523341871) (lf 9076870068535266394310) (lf 9664200720)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 140203773452463) (lf 876608)) (node (lf 1532067) (lf 14698602707) (lf 68727731888189) (lf 1532067)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 119311441649815) (lf 1148555360443547838)) (node (lf 113811198697607) (lf 3355754518) (lf 123710025113761) (lf 3162443)) (node (lf 103364831690900) (lf 1728707) (lf 16712016103) (lf 15033720928)) (node (lf 3154436103) (lf 13758931085) (lf 679987) (lf 16913031292))) (node (node (lf 13221666949) (lf 1450033) (lf 8255152219) (lf 3211535)) (node (lf 5570224147) (lf 12550824091) (lf 486445941139456068) (lf 3211615)) (node (lf 4362346513) (lf 6912794631) (lf 1941613) (lf 13087604776)) (node (lf 468396903785332744) (lf 16040845519) (lf 17114783975) (lf 138553498501216))) (node (node (lf 13355901063) (lf 1466419) (lf 69825498701903) (lf 3211559)) (node (lf 12147925125) (lf 16980091067) (lf 61029808365607) (lf 3260783)) (node (lf 1859747) (lf 57179302821896) (lf 1957999) (lf 126455917625396)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 8523833435) (lf 16913358972))) (node (node (lf 1207006484530069517) (lf 103916265447603) (lf 14967070935) (lf 3195197)) (node (lf 1476558856) (lf 139650796044462) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 125906229469349) (lf 1794255) (lf 16040960209) (lf 17046683712)) (node (lf 3288703013) (lf 14497235140) (lf 68727664771132) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 9076798002144061571222) (lf 3162371)) (node (lf 44533509529617) (lf 16644513972) (lf 123709957996704) (lf 3293515)) (node (lf 12819112091) (lf 5167947781) (lf 15638241449) (lf 15436374118)) (node (lf 96218610196615) (lf 5436465223) (lf 2023635) (lf 125358687682646))) (node (node (lf 2617319431) (lf 35737416605713) (lf 16846151899) (lf 3227925)) (node (lf 12013707411) (lf 35738222026805) (lf 125909316706469) (lf 3342687)) (node (lf 1297089473536073744) (lf 127008023109831) (lf 68726792233005) (lf 126455112319016)) (node (lf 92919941079177) (lf 6510223439) (lf 136905775456441) (lf 15772450916))) (node (node (lf 1140924423) (lf 483379) (lf 12913288357932669026382) (lf 3162411)) (node (lf 188423) (lf 16980091053) (lf 495453140528414758) (lf 3252619)) (node (lf 29139809902597) (lf 745549) (lf 13503584176538449985582) (lf 138550545711156)) (node (lf 483375) (lf 1728595) (lf 16980599003) (lf 139654620758136))) (node (node (lf 11611021453) (lf 101716973625493) (lf 17114587351) (lf 3211583)) (node (lf 1269907) (lf 35738221944865) (lf 7047274597) (lf 136349106503696)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 15638077617) (lf 15033983072)) (node (lf 7315234853) (lf 14497120404) (lf 16980590780) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10222edc52d0bb5 0x114c20447e38666 0xaf430047e58672 0x5ec16c828a8fcf) (w 0x174430647e981a2 0x1fb62c7860c8fd7 0x1fbe2718595052d 0xa4a3f8c333081d)) (q (w 0x5b40f182ef031a 0x1884313864d0cc6 0x1fce003861f0c4a 0x1fd62d085ab09e1) (w 0x184a3fbc0e301e9 0xcaa3fcc59f0b4a 0xfdc1fc8545006e 0x1fee1f585df0bf6))) (q (q (w 0xa523fec06d01f1 0x119c1bf47ff8b22 0x165c205480188e2 0x17ec2d283f89007) (w 0x201e12c8294900b 0x107a404c5dd0bf5 0x167c211480b8b72 0x166c2fd441d883a)) (q (w 0x203625384dc8847 0x2022407c5dd0bfd 0x1d1c39e88118a8a 0x1b8c34c48138e92) (w 0x205e17a81f2902b 0x131a40cc6e30cc1 0x11b420f481b8a8a 0x207e2c78608903b)))) (q (q (q (w 0x7ca410c5dd0bf9 0x5440b881770f7e 0x2096174860c9047 0x1912413c1a300b5) (w 0x168414246458dc6 0x88410e82929053 0x88612c8272843b 0x20ae2d885b50f55)) (q (w 0x1a7a416c5450c05 0x78c1b586670d7a 0x20c62da85c8905f 0x20ce06782650509) (w 0x19a60f1862f0cd1 0x102241ac3e907f1 0x165425d48378fda 0x20ee16e85fe9073))) (q (q (w 0x1e4e39387930031 0x6241ec54b0c05 0x1154249483f81fe 0x210e2ee883a9083) (w 0x171a422c5b10b8d 0x14dc30148478536 0x212e236841c9093 0x78a426c5d70c19)) (q (w 0x41422146678cce 0x1fb420543f387e6 0x21460b08274909f 0x17da429c25904e1) (w 0xba418248558ba2 0x2166174829290af 0x16ba42dc2c710a9 0x16442fb485d8bce))))) (q (q (q (q (w 0x218622a840890bf 0x218e1b588150da5 0xc6c1a948658aba 0x21a62c8882490cf) (w 0x4f4249486b90b2 0x21be2ee861290db 0x1892438c2270b11 0x1c33188738dbe)) (q (w 0xb5416d81f290eb 0x1c439869a85ab 0x504098487386d6 0x21e612c826e90ef) (w 0x17d243dc58d0971 0x40c221487d857a 0x220612c829290ff 0xb7e16b82df03e5))) (q (q (w 0x18b2441c1610975 0x994060462d8c5e 0x221617488808c5f 0x1242443c5910525) (w 0x151c26348898276 0xeac2a7837e9117 0x223618a85890b06 0x8162c482050b01)) (q (w 0x69a447c4290b89 0x224e11388918382 0xc1a44ac5e503e5 0x22442c44897858e) (w 0xd1c1d5887102a6 0x13ac2768059062a 0x2246071840e90e3 0x504378489988aa)))) (q (q (q (w 0x16cc44788709137 0x8dc44b487189d6 0x227606c80f8912f 0x1bc44fc50d036d) (w 0x21c42e348a182c2 0x215a275c4eb0b66 0x17442f948718276 0x189c31280069147)) (q (w 0x69e0a981a68c4b 0x1552313c13b01f5 0x22962c185890726 0x229e037850d06ad) (w 0x2172454c1010259 0x19a436e485d87de 0x22b61c585f29157 0x7ca457c06f0371))) (q (q (w 0x21d40f148b18342 0x22ce1e5849490eb 0x78a45ac59104e1 0x165414946638cc6) (w 0x22e62c684b6916f 0xdaa45dc06f06ad 0xb4c0f9469b8d36 0x22fe3b888bd85b2)) (q (w 0x21fa460c58f0bed 0x3ea461c5e308f2 0x151426448c580ba 0x23260a080ac918f) (w 0x124a465c2070509 0x1b437548cd8276 0x154426448cf80de 0x234e2c8860c91a3)))))) (q (q (q (q (q (w 0x187c00348d590b2 0x38c206461f8c42 0x235e45e82848c43 0x225246cc13b0fed) (w 0x37c07c48958a6a 0x237606180f491b7 0x224a46fc5dd0c29 0xc541a3489382a6)) (q (w 0x22aa470c88f068f 0x1834111855d05ca 0x96414b48ab8c12 0x227e0b0889e91c7) (w 0xfe2472c05d01f1 0x50408d48e78186 0x10342cb829691d3 0x23b619484ca91d7))) (q (q (w 0x3e2477c4c50b09 0x115424848f180de 0x23d606380fa91e7 0x20660f188190d6d) (w 0xd1a47bc0ff022d 0x1fc05448f980b2 0x217e42f827091f7 0x20fa47ec0e311d5)) (q (w 0xfd408d811700f6 0x23fe12880a8907f 0x21b2480c3cb0925 0x1bc07d486d8796) (w 0x24160a087029207 0x9c4483c0c307f9 0x1ce422a87489213 0x2436179861c9217)))) (q (q (q (w 0x45a487c257050d 0x1741ac49118206 0x24561f4841e9227 0xade15c82b70b5d) (w 0x1ada48bc241060d 0x118440ac36b102a 0x24362f2890c9233 0x171248dc4730c25)) (q (w 0x9d248ec42d0b66 0x165425c491f82b2 0x160a491c2731243 0x172a492c5890726) (w 0x164c26e49278852 0x14742e34929881a 0x24b604680aa9257 0x171a497c42d0b91))) (q (q (w 0x24ce2d989318a2e 0x106a49ac4690835 0x185a49bc3ef08c6 0x156c417493988e6) (w 0x164c271493b8ab2 0x24fe29b85fc927b 0x20063a7875b1001 0x13e2250c46d0941)) (q (w 0x24f42064941865a 0x251608082ba9287 0x12ea48ac4271229 0x15142fe49478636) (w 0x252e199840c9293 0xa0a4a6c5a30c29 0x1584309494f8b56 0x254e2d5828692a3))))) (q (q (q (q (w 0x13c2316c62d000d 0x16ec27a49558b6e 0x137a4abc4ab0a22 0x232c1434959894e) (w 0x256e235880a9197 0x2b24aec5450999 0xc408d495f87b6 0x258e25384e292c3)) (q (w 0xccc1ab49658666 0x25a604783ba92cf 0x182a4b5c4ab09dd 0x15a444a496d8ba2) (w 0x185a4b7c61b0c2e 0x16442e7829505c2 0x243440b896e92e3 0x133240bc5b70ac2))) (q (q (w 0x185a4b9c5fb0b46 0x25d644a81f305e6 0x186630c859b0c35 0x54401882090309) (w 0x9a60aa82688c37 0x15d22f4c5350bd1 0xc541a445758a62 0x12b618c84ac8693)) (q (w 0x6a2195c3130655 0xc541a541a982a6 0x155629785548697 0x6020c2c1510309) (w 0x5440c3418182a2 0x6260a88188830f 0x223a0c1c1510305 0x16d4493488f8b6a)))) (q (q (q (w 0x150e2938542924f 0x6722a0c5270a81 0xc3c1f3419d8296 0xc8e185832287cf) (w 0x5aa19ec30d0679 0x14a42af416b8292 0x1576294855c8abf 0x5b2254c52b0951)) (q (w 0x5240b7416d8292 0x22fe38588be82df 0x22324b2c4ff12c9 0xdec3fd488d83ce) (w 0x24ee294893a8ff7 0x1fca41fc313107d 0x18ac00347f38292 0x188e31180068c57))) (q (q (w 0x78a003c629000d 0x19840f146298cbe 0x78e33281e28cbf 0xdaa330c69706d5) (w 0x1a741b546658d32 0x1a6634f836a8d2f 0xf9a1b5c6a106d5 0x1aac1f3469d8d52)) (q (w 0x1a8635683e68d3f 0x12a21f3c6a707cd 0x1b0c25446a78d8a 0x12a636084a88d53) (w 0x176a355c6e50bb5 0x1b8434645db8dce 0x1ab637086d08d1b 0x1982314c6e10c51))))))) (q (q (q (q (q (q (w 0x1b841f346618dc2 0x12a637084a887cf 0x18f2319c6e30c65 0x1b8c327463d8dc6) (w 0x19de37186768c9f 0x188a360c6e30d91 0x1b8c32f46238dc6 0x199637186648cbf)) (q (w 0x18fa354c6e30d51 0x1b7c328463f8dbe 0x196636f86588ca3 0x1a42343c6df0d0d) (w 0x1b7c34e46918dbe 0x1a9e36f86a68d3b 0x18d2361c6d90dad 0x1b6433846358db2))) (q (q (w 0x1e36c80068ce3 0x1a5a0f1c6d903c5 0x1af432146978db2 0x192e35e864a8c87) (w 0x1a4a344c6bd0d11 0x1af435246938d7a 0x1ace35e86b28d4b 0x18aa35dc6bd0d75)) (q (w 0x1af434c462b8d7a 0x18e634286388d33 0x197232ac6850ca9 0x1a1433e465d8d0a) (w 0x19ce34286728cfb 0x62342c78f0031 0xc5c00c437586ea 0xc4e1898018862f)))) (q (q (q (w 0x6235ec78d0031 0xc5400c43098612 0xc6618c8018862b 0x621b7c36f0031) (w 0x1cdc00c437b86f6 0x1b263c180188d8b 0x62368c7650031 0x1e6c00c46d78f2e)) (q (w 0x1b7e3bd80188db3 0x62370c7870031 0x1d3c00c46e38efe 0x6637980188dcb) (w 0xdfa00bc01706fd 0x3c1bf46e78e22 0x4e009837e801f 0x1a121bfc7230dcd))) (q (q (w 0x55c25646858e46 0x1af639086bc895b 0xc62184c70f0611 0x53c254431982ae) (w 0x1aa60a786a88953 0x1b12353c14f0d4d 0x1c6c36446c58e0a 0x1b4638586d08d93)) (q (w 0x1b6236bc72b0dad 0x1c5436f46d98e5e 0x1b8638f86e08dbf 0x1b92371c7170dc5) (w 0x1ba400c46e58e0e 0x1b9e1b887fa8033 0x248a374c141107d 0x3c18b46f382c2))))) (q (q (q (q (w 0xfb43fc85670026 0x1c8e0b084bc8e23 0x1cde0b0883904dd 0x1d3e12e825b10e9) (w 0x3c00980170f25 0xf542c047658fa6 0x11bc009477b8a8e 0x8342ff477f88ca)) (q (w 0x1e1e13282868f07 0x149c0fd838b105d 0x1d5a3c6c4b90976 0xcd4312478f8666) (w 0x1e5e205840f07c6 0x1f123cdc175050d 0xf3c24c47fb8a12 0x1d52491c46f107f))) (q (q (w 0x14243e149778a12 0x25ee18d83fc92f3 0xc1a4bec5570c15 0x186c08d497f857a) (w 0x12e42c685f29303 0x16d421485c89307 0x63c0ca8874930b 0x26262ee8616930f)) (q (w 0x21324c5c0db0c49 0x64c4ac484d88a2 0x25161318944931b 0x21d2439c0db10e5) (w 0x6dc149816304be 0x52c0a481b4931f 0x11dc1f7887e9323 0x3a406049938bbe)))) (q (q (q (w 0x3fc13283f1132b 0x18431649978196 0x36c14a499980ce 0x634334862d04be) (w 0x6e40b1815d0322 0x98414a499b8376 0x266a4cfc0db133b 0x16624ccc99f1332)) (q (w 0x11fc4c4499b8962 0x16e44c449a18b72 0x269623a87649347 0x17fa4d3c5970529) (w 0x78c33d49a98bc2 0x1c32042d185a2 0x1bba4d5c0c901be 0x64c27149ad8282))) (q (q (w 0xc224d8c4a7135f 0x26d606789b381ae 0xfe24dbc0d507f1 0x11dc3b249b981ae) (w 0x5c36849bb88fa 0x2b24dec00f0026 0x3c40db49bf80f6 0x52c0a68149052e)) (q (w 0x270e0c882969383 0x1f6c00780130db1 0x22c03f80a2938b 0x272625c87c4938f) (w 0x5240a784b90e31 0x262e06f898a9397 0x32407b49cd852e 0x58c4e6828d04c2)))))) (q (q (q (q (q (w 0x1f524e6c63f036e 0x273e293852d0bea 0x18a44e8c6750599 0x49c08949d38552) (w 0x273414941278146 0x12e40d981ad0cc6 0x27562c8858d0baa 0xa9417881e30d05)) (q (w 0x17cc29689d28d07 0xcc19549d38bf2 0x35408d83fd072e 0x276629685f293af) (w 0x21542fb85d31231 0x277612f859893b7 0x1e4a4efc5d50bed 0x182a4f0c0e901d6))) (q (q (w 0x183a4f1c2170432 0x161a4f2c2170432 0x3ea4f3c60b0aae 0xa8414549e98186) (w 0x3e402281b693d7 0x1b0433649ed80c2 0xe1c360c2450a86 0x1b1c2a149ef83f6)) (q (w 0x7ec1c389f18cc2 0x149c4f849f38a4e 0xfa416e89d693e3 0x7ec4f849f5826a) (w 0x85444389e293ef 0x12419e4887842e 0x7dc3c681b7094e 0x1a3c443824503b2)))) (q (q (q (w 0xe9422886650cda 0x27e62ae86088f1b 0x9144fdc6290cd5 0x27fe01384bc93fb) (w 0x27d609d89f50ee9 0xa4a351c6610d45 0x6b41494a0185da 0x280e25b84bd0b2a)) (q (w 0x2802502c1fb0a85 0x18a40d68a0184be 0xc2c18886c70976 0x149c4f885430e1a) (w 0x187c31d80c8940f 0x3e40d882969413 0x283601380fa9417 0x7dc30f866b0489))) (q (q (w 0x12dc25c830b0642 0x18b419088a6941f 0x14ac188836b0f1a 0x3e405880df141e) (w 0x11441d0806f01f6 0x229a3c6c88713de 0x2822507c30d0616 0x14ac25c4a118642)) (q (w 0x18b40ac836b1427 0x280c15e832113d6 0x272c3c682e90606 0x27cc06180b101be) (w 0xf1450780fb01f2 0x11441d081ab00de 0x84c45f88208f1b 0x208629b89ef0eee))))) (q (q (q (q (w 0x12c430f814d0b31 0x263419e88a70642 0x1ab441082390abe 0x1b1c21d843d0d1a) (w 0xe840fd854313e2 0x37c07d80b1141e 0x1db2410c06f01f2 0x21bc2ab8561131a)) (q (w 0x188a50ac7770b72 0x1adc25b8a178642 0x286648c84610a56 0x286e0588a110979) (w 0x263c31582e30ccd 0xda450d81ad02c6 0x285411c823d1432 0x2c406f88211396))) (q (q (w 0xf1450780fb01f2 0x9ac1e5878d00de 0x125424883a1089a 0x1574305478d93ea) (w 0x18ec06480fa9043 0xe0c330806f0642 0x1dd4174899f1406 0xe84135845113e6)) (q (w 0x138a4c7c7950faa 0x28444534a038b2a 0x36406f8425065a 0x1bc07d80f90162) (w 0xfa44c787e10b72 0x11343c687290f2a 0x9ac4fa84950922 0x914339836a8f1b)))) (q (q (q (w 0x278c0fc85270a72 0x215422884570be6 0x85414c46738ba2 0xa9c2cc498f842e) (w 0x1c343c4831113fa 0x19cc4f181f9061e 0x1892339c5d110aa 0x3c407680df0056)) (q (w 0xa5403b84b10966 0x19bc15386330b32 0x9144fe899f0cda 0x6da4fac1fb0d06) (w 0x37c0038a1182c6 0x267c14c867b01e2 0x77c10b8215059a 0x276c2e9843b13ea))) (q (q (w 0x27040fd85391232 0x6b410b829293b7 0x260c0fc859113aa 0xf9a4eac5f90be6) (w 0x17dc4fa8683133e 0x9144fe866b0baa 0x19e250ac53903f6 0x17dc0b182cd0c4a)) (q (w 0x3c406f8591036e 0x267c33cc2990526 0x28540ef8217042a 0x27540fd89db06ca) (w 0x149c4ec49d59382 0x19cc3b189d493b3 0x2764135813b0272 0x8dc17c89e693ab)))))))) (q (q (q (q (q (q (q (w 0x5240db42f98ba2 0xf2c33949db8296 0x21542f9853705f2 0xbe624a83bd0ba2) (w 0x14ec339c1f90bf1 0x276e03789da93cf 0xcf250ac2c113bd 0x419088a7131a)) (q (w 0x3ec07c80b10192 0x1ab450cc55f00de 0x19b4335863d0d1a 0x12541d089e7048a) (w 0x19de33b82cc8c7b 0x1a5450dc33d114d 0x12d406f898d0c5a 0x3e40db80db02c6))) (q (q (w 0x24642e985f300de 0x1a563b183a113b2 0x1e1429b85610b0d 0xc443cc84e1096e) (w 0x1252270c30d0616 0x22e42f946958d2a 0x1a5250ec5390706 0x9ac31e8219042a)) (q (w 0x276c4ea8495143a 0x1a4c36e8a188c7b 0x276433386690c86 0x276c50a84950742) (w 0x279c135863d0472 0x12cc2cc463d93aa 0xbe41e5863c8d2b 0x18f63c689d5092a)))) (q (q (q (w 0x279415289c113f9 0x1dda4eac8550fd6 0x5644f549db88fe 0x267c27086789433) (w 0x77c10b8219042a 0x12ea270c9e7046e 0xa4c0d68191142e 0x1994341859307ca)) (q (w 0xefc50785f713ea 0x27f433685d504be 0x2764270824513a6 0xef409c813b13ce) (w 0x4e44ea89c1143a 0x18f4248848f0276 0x9ac3c689d913ce 0x18f602384e289c3))) (q (q (w 0x19e610c821512b1 0x13723c6c4a70971 0xd624e9c3a50752 0x282448149d5867a) (w 0x27d60338a0c93cf 0x3ec07c80b10c59 0x18f2506c1b302c6 0x210c3bb463d808a)) (q (w 0x27bc25c48438eea 0x282c4c781b30b2a 0x27bc4e54a1781f2 0x15842c441dd83ba) (w 0x288625384b6943f 0x12f24ffc16313fd 0x112a511c389071a 0xf9a358c6970d62))))) (q (q (q (q (w 0x1b02512c435016a 0x36c31146c183f6 0x3e43368a2781be 0x7dc0d98163048a) (w 0x21cc5054a298292 0x12f42ca852b13ea 0x288c4fb89cb0972 0xe3c03c487393da)) (q (w 0x18dc31880890142 0x37c06d86230c3e 0x6cc0b18a2901f2 0x115c439814903ee) (w 0xe3e24484870866 0x6b40d989cd0531 0x289c0fb82450cde 0x7dc0b182450cda))) (q (q (w 0x1b6c34989d48c63 0xe9c1ac466f8aba 0xa5c0d881910cde 0x3c414881b68cdf) (w 0x163430686090cde 0x1b043c684b90b2a 0x12344e086311446 0x1572318c8870272)) (q (w 0x189430486d50746 0x27b406d858d13ea 0x285c3c684b9097a 0x221c4f781dd1452) (w 0x18c20eec4930796 0x18c6270848904d6 0xc441ae86c1096d 0x12244f286310616)))) (q (q (q (w 0xe3a318c4e10272 0x169c2ff438f910e 0xe3c0ee466f8512 0x7763b1863109c2) (w 0x20821c7c38d13ed 0x20bc33282e50da6 0x12e43c6858d0a56 0xa8448746319446)) (q (w 0x6b407d88590186 0x272c31881590366 0x6ac2198457071e 0x8f411c813b09c2) (w 0x19a4367469383ba 0x1822360c527140a 0x322439c52d0a52 0xc0c17281e30c82))) (q (q (w 0x30c05889eb057a 0x6cc0b180f901f6 0x6ac13581590292 0x21cc09d823d0472) (w 0xe3c172884c921f 0x163445549c18d82 0x21cc4e084b90f1a 0x163436084b89383)) (q (w 0xe8c307860905ca 0x2162360c3851382 0x1b044e0c14b029a 0x13843498493121e) (w 0x77411e82390276 0x1b061c4835a8d27 0x243e17285d90c19 0xd741b38a07096d)))))) (q (q (q (q (q (w 0x1a4c1b1830b0622 0x7760ee8239047a 0x97c3368a27052d 0x3da1aec9fd048a) (w 0x210a349c2970362 0xe3425b484383ba 0x3ec06d89aa939b 0x158430c49ab81f2)) (q (w 0x2796253863c93ab 0xc0a4f7c3e907f9 0x26843ec49f7857a 0xb8417186630faa) (w 0x189414582bd0606 0x3ec06d80df0186 0x5640d9816301f2 0x286a4d0c23d0472))) (q (q (w 0x1a34359844b06ca 0x64c50286c70d9a 0x19c4fa81b7097a 0x288c47880db13ce) (w 0x9ac15089a113da 0x4ec0ee84e10356 0x14dc2fd468d9086 0x1cb44e586b38bba)) (q (w 0x1acc25b47298e52 0xc2c18887950f32 0x7760ee87290d1a 0xf9c51280b701ed) (w 0xa942fa84b30b32 0x21cc33589fd0556 0x4e424482450fd6 0x7dc2e889e3088a)))) (q (q (q (w 0x121c1e189f88557 0x19c403c82450142 0x18ec32086ad0c6a 0x2824064804313ca) (w 0xaac07c80fb0162 0x111c0fb81b302c6 0xd62021c5d113c6 0xe8c304407980de)) (q (w 0x284a155c4570926 0x7e42fa43c38a4e 0xbb43f544b38a76 0x278c09c848913fa) (w 0xa4441046358ba2 0x1ac0db80f90326 0x199433586d3048a 0xf0c31a82ab0cc2))) (q (q (w 0x1114223826b0086 0x10e2e884b313c6 0x18d60d981631355 0x17c431dc2e50605) (w 0x18d41e18631105e 0x9ac021813b0556 0x12cc4f18445088e 0x3544bd40438ba2)) (q (w 0x53c25d863187d2 0x19dc4e741498292 0x9141ae866d03c2 0x18d625a835a86bb) (w 0x164433d82cd0bea 0x267c14980df000e 0xd740ef8217131e 0x17ac1358139091a))))) (q (q (q (q (w 0x6cc0fb8a0f0292 0x1a52003c163035a 0x22e42fa435d8bda 0x9ac00389aa8bdb) (w 0x58c0d98a0f0292 0x190618d89ee800f 0x2c45048047114e 0x4ec07c80fb0186)) (q (w 0x9ac0d98163000e 0x2822003ca0f0292 0xe418941b38162 0x19de06d89e68ce3) (w 0x12f414885f10605 0x19dc03389f5036e 0x9ac09d89ed11e2 0x7740038a0f0292))) (q (q (w 0x191407e468d89c2 0x27f412282af0cda 0xa442c681fb0be2 0x12ec25e8215051e) (w 0x19dc03389f5036e 0xd6a322c0db0786 0x6cc4fa86778796 0x23c4322806b01f6)) (q (w 0x283c222826b13da 0x21ec25946458292 0xc8401546958a76 0x19b4319862300ee) (w 0x37c0db8215048a 0xae07880ed01b6 0x16642fa84b106b5 0xa5451280f30d06)))) (q (q (q (w 0x175412f866b0d26 0xac4c789fd048a 0x191409c848d0d2a 0x10c00383c30d1a) (w 0x7742238a0f0292 0x64c0db400789c2 0x1a44012833d0057 0x3ec34d80470366)) (q (w 0xd5c24683bf01f2 0x27bc18d806f06b6 0x9ac223844501aa 0x1c3c087190f7a) (w 0xb740a089d68087 0x90437c807787d2 0x18446d41498ed6 0x10c0a487c283bb))) (q (q (w 0x27d41914043800e 0xcb403783c506ae 0x6da0a4c3e9084a 0x3ec0c98245804a) (w 0x18ac2dd80670f76 0x1c6406c80db0292 0x18aa0a4c1dd0f02 0x282c07c826100ce)) (q (w 0x19a4333868b0292 0x7743c087190f7a 0xb0403b87c28293 0x4ec0a482e30606) (w 0x90437c823d0472 0x4ec2488495089a 0x13861e2836a8293 0x3c00b80130d91))))))) (q (q (q (q (q (q (w 0x10c0a4876a8c67 0x15042f94007800e 0x5260fd86728087 0x6ea322c5610c39) (w 0xa5a339c16300ce 0x1140d941af835e 0x26440dc80f901f6 0x27ac0ac81ba8d07)) (q (w 0x6ac3ba82dd01aa 0x283c03786828d1b 0x1a0e003826b0ce6 0x3ec0dd80c31431) (w 0x1ab61df84928d27 0x18c41ad46b388ae 0x3541fe471980de 0x123438c472987d2))) (q (q (w 0x26044f548218d06 0x19c60a886709087 0x26f2349c1ab0d25 0x173c30e487b8ee2) (w 0x17dc2dc856905ea 0x22fc42a877713b6 0x1a3406a8843057a 0x4d409d806f0356)) (q (w 0x22e636a855c8d1b 0x1c410868d0d05 0x1a3622b860c8d07 0x12da410c2a50529) (w 0x182a45fc5270a56 0x159c43749818bb2 0x23c1e980a89323 0x158c19f83ba9343)))) (q (q (q (w 0x26ae23e808f07a6 0xc1c15e806f0d25 0x1a0c3b580070276 0x1a643668540800f) (w 0x26f636e855c8d07 0x188a003c50f000d 0x13e4347818b1422 0xcb42688561067a)) (q (w 0x12ec0b181b29397 0xe7c4e587a1094e 0x16a41ab835b008e 0xffc1fc831b0b3e) (w 0x142c3bc871304d6 0x27ca4e5c0b10186 0x22ac24382f908a2 0x12ec11e858d094e))) (q (q (w 0x6cc0b1867313fe 0xd5c1ad8047073e 0xffc4e5831b0f56 0x1bc07c80fb0186) (w 0x1c4c1358485085e 0x142c3b387a30ef2 0x18ea17cc0070f3e 0x8f4333463b8582)) (q (w 0xbac18249cb8472 0x3c00986de93b7 0x275a4f3c7a5002e 0x46c30d82890b5a) (w 0x4ec3b349ed81aa 0xd6a003c00705f2 0x14e42f942f9890e 0x27e6037835a93eb))))) (q (q (q (q (w 0x210a38cc4870e31 0x210e15e814101aa 0xf1448c85d30bee 0x90437f84950742) (w 0x1c640d587910fa2 0x27fe00387a70ee6 0x1bfa502c2e70609 0x12541e583071086)) (q (w 0x1dcc3d3871913fe 0xc0a38cc0070356 0x199a421c2c105c6 0x272c50283070592) (w 0x124c1df86991086 0x1f443928447088a 0x1dcc38c84910f22 0x1bc17c4719800e))) (q (q (w 0x3544f7831b104a 0x27d441742f98ba2 0x11441828239047a 0x285417485d108ae) (w 0x1c642e882f9104a 0x1f043c887d10e4a 0xbe600387730f4e 0xbe238cc5a30c39)) (q (w 0xbe600387c10a1a 0x1092349c97f0d25 0x243c417472587d2 0x90403b86fe92ff) (w 0x14343ee86930ee6 0x1e9c3b9806f0f82 0x180203bc00705f2 0x21a414a42f98bc2)))) (q (q (q (w 0x21a619083568d27 0x17ca4fac4a70975 0x227421249ff870e 0x13bc11781f2940b) (w 0x15342d185e109ea 0x2a2503c6030bfe 0x4ec3b94a0b80f6 0x292003c00700ee)) (q (w 0x1de04783d30282 0x1faa507c3a10921 0x159427b4a1185d2 0xb542a685fc9427) (w 0xc6c1ab45fd83e6 0x28660098670942f 0x13c2512c00f0655 0x145c2b086130b46))) (q (q (w 0x184c2d184ee944f 0x289c2b084eb1453 0x155c4ac4a278a2e 0xbd44b74a2b8c26) (w 0x28be16c88bd145b 0x28c622b84510d31 0x26640ee8a0d036d 0x115c228869a9333)) (q (w 0x28ce426869a941b 0x262c50688cd077e 0xba414c8321063a 0x26664cc836a946b) (w 0x143451bc3c506b5 0x115c2288999146a 0xba446a82e90a1a 0x26664c580f891ab)))))) (q (q (q (q (q (w 0x283442686ad0d35 0xba4190831d1332 0x28343488a1a9333 0x64c2868a3708ae) (w 0x1a4646a81911332 0x8dc2c485570c1d 0x1a4424983bd060a 0x266612f82928d23)) (q (w 0x271250dc29101f1 0xfda4e2c7db002e 0x28e61f48a358852 0xfe251dc9e907f1) (w 0x223a51ec3e90852 0x10a451d4a3f8a2e 0x11fc3cc4a3b87d2 0x11dc23e887a9483))) (q (q (w 0x26c628089b09487 0x1252522c3b30c39 0x184c3ed4a478792 0x5441414a498a6a) (w 0x14c45244a4b82aa 0x29362d382869493 0x364527c32d0849 0x1c06a8a3c94a3)) (q (w 0xa2430d811294a7 0x295e12580a894ab 0x17ca52cc0cf0629 0xba43494a5b8ba6) (w 0x13bc11781a68d27 0x11342494a5d89ea 0x298629984ac94bf 0x24fa531c0cf07f5)))) (q (q (q (w 0xfc418b493f857a 0x29962e8860887e3 0x22540f982f30c29 0x1bd2533c2510496) (w 0x279c4928a6710da 0x1584226848108f2 0x16c438a87a5144e 0x92c452486d8ece)) (q (w 0x22f416c85af0c22 0x5044eb8277145e 0x1846040811a84ef 0x3540a08a2f0e22) (w 0x15a430a471187d6 0x46c08a88bd0252 0x1c4424089e70102 0x35413b85a507d6))) (q (q (w 0x9de38a87a50282 0xcc422384451231 0xf2c4d888cd092a 0x1de43d482770dea) (w 0x171c302813b0f46 0x294c3cf80070b62 0x1c462ee8a2a84ef 0x279c534c54b1011)) (q (w 0x9dc388848108f2 0x21b43d08a610326 0x16c43cf850d0ece 0x28aa13bca53000e) (w 0x1c4651782850b4e 0x21b6125808d0151 0x28ae37a88bd0282 0x124c0ac83cb0516))))) (q (q (q (q (w 0xc6c1cb839113ea 0x29ae28687150f4a 0x29b62b482f50c29 0x16942d68285117a) (w 0x11e44f38a6b07fa 0x354388844d0902 0x143438a87a50b86 0x145c3d081930b62)) (q (w 0xffc18d89f48e23 0xfe42d6828902b2 0xa22535c0d5145e 0x124c0ac83cb1456) (w 0xc6c1cb839113ea 0x279c1fc85ad07fe 0x29ac226848108f2 0x143438a87a501aa))) (q (q (w 0x16c409d87110f3e 0x1c28b87a10ece 0x9de529879f04ee 0x1a42388c0d511ad) (w 0x1bc3d187790e26 0x1eac174813b0f3e 0x1a46529876704ee 0x145c3d0819311a9)) (q (w 0x1de438980070d22 0x1e7c037813b0f46 0x294c3b382770f56 0x9de04580a2800f) (w 0x1712348ca670b11 0x1b433b48d58b62 0xd4c1d284928cef 0x18c07c48d7877e)))) (q (q (q (w 0x294e16483069457 0x2b4045807b0dc1 0x299e0a089970156 0xc12535c0d50511) (w 0x12da33cc2e70cf2 0x29c618e8a6f8a72 0x29ce012865102d5 0xcaa53ac47f0c39)) (q (w 0xc2c1a94a77872a 0xcc41a94a79861a 0x124a53ec3bf14f7 0x283c24a4a7f93a6) (w 0x27ee4fd8242941f 0x2a0617381990525 0x262c541c19b052d 0x2a1633386630c56))) (q (q (w 0x2a1e1d1839f09b9 0x19e440c4a7f94fe 0x1c341b3878508c2 0x1186369855e86cf) (w 0x161240cc0d50515 0xc1a544c5190ac2 0x11d420d4a8b847e 0x5ae0ff816a951b)) (q (w 0x13bc275c4eb09e1 0x17d2548c5b1151f 0xecc1a44a93858e 0x4e448044e989d2) (w 0x2a5e2a285fa952b 0x14dc25b4a998bbe 0x2a76281873e9537 0x2a7e01c84c30309))))))))) (q (q (q (q (q (q (q (q (w 0x2a8614388cb0309 0xff2551c07f0159 0x24f43f14aa587d6 0x15240be84c8954f) (w 0x2aae25584c89553 0x2ab628984ab098d 0x1b12557c3e90841 0x24aa558c0d7019e)) (q (w 0x12ac5474ab38b62 0x24aa55ac5b30a26 0x2622495c5450846 0x109c41a4ab78b62) (w 0x2aee22784909573 0x5241834abd888a 0x53414941498592 0x1b43784abf8296))) (q (q (w 0xef41ed83551583 0x3e2561c30b061a 0xc343104ac19582 0xdc1fc4ac5861e) (w 0x64c14b403787ee 0xa141328670958f 0x4ec07a4ac98516 0x2b2656483fc9597)) (q (w 0x1cd2566cac50ef1 0x145c2918785135e 0x2b3e188830d09f6 0x4c2568c5690c31) (w 0x1372569c6190466 0x155c2b0878509fa 0x16642e887990c26 0x1e04188830f061a)))) (q (q (q (w 0x2b5e2138acc95ab 0xc2256cc6210ef1 0x12da56dc0bd01a6 0x14dc2a287810a12) (w 0x2b762fd83110616 0x13f43cc88170f09 0x1c3c18184b705d2 0x1e04188830b0f16)) (q (w 0xaf410685370a8a 0x127a56fc5ff0bf6 0x16dc3224ae187b6 0x25462db89508c8b) (w 0x2b8e187830d10c1 0x16624eec2a913b9 0x2b96188830f04b2 0x159c573c46f0c31))) (q (q (w 0x2bae287835695d3 0x1082576c30b061a 0xc344d74aef8b76 0x1bc5764af18622) (w 0x1862579c73515db 0x120430c4af588e6 0xca44f74af78ace 0x2bee07f830915f3)) (q (w 0x2bea05ec0bd1365 0x26ce562877915b6 0x124411b8a8906cd 0x29e409d8307077a) (w 0x1e241b184270efa 0x25c21b1c7990ef2 0x16e41b1880b01b2 0x14dc1ae87991482))))) (q (q (q (q (w 0x17442ea873502ca 0x166439b826f096e 0x96416383e90a12 0xc44185830f0e9a) (w 0x26cc3c08ac50ef2 0x20d43bc43638ec6 0x94c4df4367958a 0xd5c378889b00ba)) (q (w 0x142453c83bd0796 0x2b5c3be80070e6a 0x2b14185830d06ce 0x1e541b189b30f02) (w 0xd9c07f830886cf 0x2f63ca8363017a 0xc3401b842715b1 0xfa45664363861e))) (q (q (w 0xa821b1c30906c6 0xd9e142828902ea 0xb421b1c0ff06c5 0x221c12f825903f2) (w 0x173c18285990606 0x1e24386830f15ba 0x202e17485eb0622 0x2b721b3c9b506cd)) (q (w 0x4ec40587990bba 0x1d8c05e83630efa 0xd8e2ee8a6c817b 0x3ea4b8c2e90601) (w 0xec421049b380da 0x10a420f4a89883e 0x10ac40e4afb8b6a 0x2bf61748302903b)))) (q (q (q (w 0x75257fc42d07f1 0x15942c24b0184a6 0x2b6e56d83f89607 0xc3456d83e915b1) (w 0x10a456c4adb861e 0x1e44187830d15b6 0x141c57840bd817a 0x2496127892495b3)) (q (w 0x137256dc2410609 0x1712578c7850aae 0x256a582c5b30a2e 0x15c20f4b0781d6) (w 0xfa421480578836 0x2b6439a4b098b6a 0x11345088a4095b3 0x17412981d29617))) (q (q (w 0x2c3e2da85c4961b 0x2c462e8897d1569 0x1712589c0eb0849 0x223a58ac5b50856) (w 0xf542514acf959e 0x289e2d98a26962f 0x2a4258cc1430939 0x2b3c5664a918ac2)) (q (w 0x2c6e13d84c8959f 0x2c762a2854b0655 0x2b0609a81451581 0x162258fc0e30529) (w 0xf2c2ab86f104a6 0xc341a984dd077a 0x3e2590c3110616 0x11545084b2381c6)))))) (q (q (q (q (q (w 0x2c9e1a08424964b 0x1e6417085b90c2d 0x173c2e88b298606 0x2c2c57282c71657) (w 0x16ba596cac50ef2 0x147c56a84ad04ae 0x1e1439a85031642 0x1e2c212834515da)) (q (w 0x12b6562877907d2 0xa840e585031641 0xaf406a82850512 0x1e643c282e90606) (w 0x1de42d085b90b76 0x4ec596874d158a 0x2b5656787910ec6 0x2c8414281cb0511))) (q (q (w 0x1cd451780d50a06 0xd1457685e90f0a 0x12b421285a70572 0x2cb43a68b0b15aa) (w 0x2b143bc80eb07d2 0x1e2c38787950206 0x1e4405e87630276 0x4ec40541cb959e)) (q (w 0x1e443b185dd0f32 0x27bc1ca80128573 0x17fc2fd810f08fa 0xae456f84410f16) (w 0x1e4405e87630276 0x43e56681cb159e 0x1df20e5c0950261 0x15a15cc10f15ae)))) (q (q (q (w 0x17fa220c59b0b4a 0xae4220849d021a 0x43c3be8ac50ef2 0x43c3be846d017a) (w 0x126a086cac50ef2 0x138c1de828f1582 0x1e14281859914f2 0x15c3cc85bb0ba2)) (q (w 0xc341f4842712b6 0x3ac2368311061e 0xd140d189568573 0x1de2256c5030f0a) (w 0x1df405e8ac50572 0x1e440868795021e 0x1ac07d40bd959e 0x50c56184a2821b))) (q (q (w 0x2b643c2410f95ae 0x126215cc5110a3e 0xfb41fc45e988d6 0x2b0625584ca9017) (w 0x2b0e185830d06ad 0x2b5623285e30885 0xe4c1fb85a50bf5 0x148c2e643938722)) (q (w 0x2b66174829495af 0x9ba56fc3ef00ad 0xfd41434b21858e 0xf6404080ac965b) (w 0x2cc616e882c965f 0x2cce2ee82dd1291 0x1e542fa81fb13f5 0x1e64520806d1346))))) (q (q (q (q (w 0xb9c14682e901f2 0xaf4181830705c2 0x95c2c8825f06ce 0x2bb409d87890e1a) (w 0x1e44087877d0ec6 0x2cac2cc428d959e 0x4ec188830f1616 0x1c36087877d0ec6)) (q (w 0xaf438682dd0f29 0xd9e567828d06ce 0x169c5678add0f21 0x226c03d81128f13) (w 0xaf42f788b30de2 0x1e243ca870d0b32 0xc44187828d06ce 0x1d8c4da813b017a))) (q (q (w 0x2652146c10f0efa 0x26d4146830904ca 0x12ea05ec3e9017a 0xc2c0bb87810a12) (w 0x56456787910622 0xa36567879115e6 0x162c2c3851915e1 0x14dc1de86f104a6)) (q (w 0x142425b8a790cee 0xc44185830d0f02 0x2b3c3c8810f0efa 0x68c271878486cf) (w 0x1bc412981d30316 0x12b4561867700ba 0xc2c18683670572 0x1df456787910622)))) (q (q (q (w 0x2bcc14680bd021e 0x2f65668acf0f22 0xb1c2e88b0b1651 0x2b743ca428d8b9e) (w 0x2b942e7813b051a 0x43c3be8ac50ef2 0x1e4405e874d0ec6 0x15ac2c140bd959e)) (q (w 0xa361a4841a821f 0x107a15cc1a709e1 0xb84180430b87de 0xd9e2a484ce861b) (w 0x184a256c21f0abd 0x11bc4c845ef88d6 0x1c361fa84ca8de3 0xa5a3c0c2c70605))) (q (q (w 0xbcc4a247899006 0x7cc44a88bd1137 0xfc24a2c2510496 0x16ec20e841f068a) (w 0xd14045882687e3 0x26460408114904f 0xa5c17180b110e9 0x160a4cac2931502)) (q (w 0x180c16f85650492 0x68412481d49347 0x27ee2db84ee936b 0x29061c6843306d5) (w 0x29e62b085b709ed 0x2b0e17682ef105d 0x602566c42d0b89 0x131c1038acf8072))))))) (q (q (q (q (q (q (w 0x17ec2d184c915bb 0xa1a578c545105a 0xb7c17c4af381aa 0x33c31742f983e6) (w 0x200c14a462f87da 0x7ca585c0e31007 0x17fc2fd820d0562 0x1d3e3a782708563)) (q (w 0x2a362dc83ef1519 0x1332594c2cb0bed 0x270c0b645538aa6 0x198c315865101ce) (w 0x7fc2fc4b2b8cce 0x103259ac2cb04de 0x2cde07382970092 0x213e1748455109d))) (q (q (w 0xc0a59cc0e3052d 0x30c4814b3b85c2 0x1e6e06b879a967b 0x102a59fc5370971) (w 0x16b4143481f903e 0x5340a58b389683 0x15842db88de9673 0x209e03888269687)) (q (w 0x1a7a1c5c38b06a5 0x113430c4b458d2e 0x16942124b478aae 0x11543044b498c3a) (w 0x293c2734b4b8ba2 0x2752273c5570b4a 0xb8459c871308fe 0x27564e0872d157e)))) (q (q (q (w 0x52c30c84e70c2d 0x1c4c23f85b9029e 0x36455f82e11672 0x1cb40a6814b052e) (w 0x275438e414b9382 0x284a0a5c7090296 0x364212414d8342 0x139e1d98346829f)) (q (w 0x2242384c2bd1091 0x1c7622a87138666 0xff2396c2bd0bfd 0xeb425148498b4a) (w 0x27561c2844a9383 0x2a42509c13b060d 0x148c4474a918a2e 0x244e1968912957f))) (q (q (w 0x160c2c583af0ae9 0x12861ed84a09673 0x2d362a583d50b15 0x12a2353c3110d4d) (w 0xc4435444a98622 0x1aa61f48afa8623 0x258a498c5b71261 0x13f44ac496389fa)) (q (w 0x279627e89e495f7 0x2072547c5b3151d 0x3ac413481d8b6a 0x26d628c89b4904f) (w 0x29024c8c1471321 0x14640a64a418a4e 0x1e3627e878c829b 0x27d24c6c5011319))))) (q (q (q (q (w 0x7dc34a4b4f8a02 0x268e28c89a28d2b 0x13ce279859d09ed 0x287227bc51d15e1) (w 0x142c3dd4a1d870a 0x5841104af18a0a 0x220e253888296a3 0x29da50cc0171431)) (q (w 0x180c2d283fd0072 0x35416e883b0cde 0x20ee2878a9c8cdf 0xa94058863d10e9) (w 0x6d4139826f042e 0x64c12c8881052e 0x7e413748758296 0x64c12c8875036a))) (q (q (w 0x21d400e827290eb 0x21d60db80bd04b2 0x6da54ec16904e5 0x162a5a9c19500c2) (w 0x20b43374b5584a2 0x168c264466f85ba 0x36440e4b579292 0x2d660c98964903b)) (q (w 0x2d6e071806f01ed 0x2d761f180dd0819 0xa945424b5f8666 0x52c14b82950332) (w 0xa94153829296c3 0x85c45b84de96c7 0xccc26e48b78432 0x25ea5b3c4a716cb)))) (q (q (q (w 0x10241a98b6987be 0x2db607180f696d7 0x180a319c7bf0c65 0x102a16dc54d05b6) (w 0x142c3a44b6f81ba 0x199435b845e96e3 0x2dd63cc87d916e7 0x2962433c86707fd)) (q (w 0x98414b4a5981ae 0x7dc0b74b7781ca 0x2de6071878882df 0xd6a5bdc56f0c39) (w 0x270424e4b7d804e 0x16e423584249383 0x2e061ea849e96ff 0x2e0e21a843b091d))) (q (q (w 0x1a7a5c2c42707ed 0xb242fb469f8876 0x2a2e09b8a8a970f 0x2c23680e907e1) (w 0x11643044b89802a 0x1ffc3054b8b8bae 0x116422d882e971b 0x14241a94b8f8296)) (q (w 0x2e4e2d483fc9723 0x2e5624983850921 0x24ea455c14b1155 0x52c4c3493b8296) (w 0x187e0a5861e930f 0x18b2311c14b0c45 0x52c312462d8296 0x18ae0a5862a8c4b)))))) (q (q (q (q (q (w 0x19a2333c14b0ccd 0x52c33146698296 0x18a60a586288cc7 0x78a32fc14b0cbd) (w 0x52c3cb41e38296 0x25fe0a5897e8f2f 0x272a417c14b105d 0x52c4fe49cb8296)) (q (w 0xb460a582d093fb 0x6ca504c14b1411 0x52c4c541b38296 0x2a160a58a849317) (w 0x2b0a4cac14b1329 0x52c3a74ac38296 0x52e0a58b2a8e9f 0x672595c3bf105d))) (q (q (w 0x199a32dc62b0cb6 0x189436a4b978c56 0x1e7c0b087389733 0x5b431586529737) (w 0x2e7e2d8886e973b 0x2e862d885b30f9d 0x5c00780130dc5 0x18b41b54ba38f66)) (q (w 0xc1c17189ca974b 0x165426f4ba78606 0x5841394ba9852e 0x174c29c882e9757) (w 0x2eb62fb85f90baa 0x2ebe0ea802d03a1 0x13cc458c1531161 0x198435784489763)))) (q (q (q (w 0x2e7221cc4390cc3 0x2e761378271004a 0x38400f81f70e9d 0x2ece07a80fb04ea) (w 0x13d25dac16504dd 0x2ede2dd81a3068a 0x2ee6229844f0d35 0x25025ddc2190ab9)) (q (w 0x96458f49418316 0x2efe0c584f8977b 0x18025e0c4550fd5 0xd1a5e1c52f0a6a) (w 0xb845de4bc5809e 0x2f2628884f0978f 0x13ba58fc257163d 0x2c4a5e5c4f100b2))) (q (q (w 0x64c1494bcd868a 0x2f460c981b8979f 0x1f5a5e7c259179d 0xfa41464bd39786) (w 0x2de25eac5b51612 0x181c14c4bd78326 0x2f6e161885297b3 0x13ca5eec5b70c29)) (q (w 0x19a44de4bdf865a 0x2f8605a8598937b 0x2a3a5f1c3db0b01 0x2f8a5f2c5330a62) (w 0x9545f1c52f0a62 0x22ba5f3c1ed03ce 0x14443b4be98a1e 0xbdc0d3848300aa))))) (q (q (q (q (w 0x13bc27989fb0b76 0xdf41bc81f10a62 0x79c12a8be70a66 0x38c349405183da) (w 0x2f9c3d9837d88aa 0xae2241c7db0ee2 0x120c3d285bb068a 0x14429981ed0a62)) (q (w 0x13c40c58be880a3 0x2f943e980510b6e 0x1d0c11b85330a62 0xaf41638bd280a3) (w 0x584241c26f0573 0xc345ee487784b2 0x14c429a89710fb6 0x45a5e9c771046e))) (q (q (w 0x2f7430981250252 0x35429885350b6e 0x21dc3ad8bd3057a 0x1d0c02885110f7e) (w 0x4ec3d941258ee2 0xc142268135093e 0x4943ed82e90fd6 0x2f4c15e8bc30fae)) (q (w 0x1dc411b80510afe 0x1bf2092c51900a3 0x17ea2bfc13d04a6 0x132243bc52f0a6a) (w 0x7c40f687bf1046 0xc120f8c5330a5e 0x234c14948238276 0x34406586849787)))) (q (q (q (w 0xb8418082bd0516 0x14c429a85b70c3a 0x7040d18771046e 0xa0a342c051037a) (w 0x216415e828384ae 0x6f434287db12e2 0x14411b818b0382 0x269c31041bd8ee2)) (q (w 0xba4342c0e30383 0x16ec19687db0f4a 0x6f427884f30b6e 0x6f63b885330a62) (w 0xaf416386010fad 0x14bc5e9c5350602 0x18725f2c771046e 0xb8417487db0b6e))) (q (q (w 0x1d6a5f3c5310a6a 0x1dc45f381bd17ca 0x2e120dec0510a32 0xfa401b4b8587d2) (w 0x1f6c174883697cb 0x1e9409284f10b6e 0x14cc2988059068a 0xcb40de844d0ee2)) (q (w 0x195c0fe865e906f 0x2fa623f81bc97cf 0x2fa45f5c86b0fb5 0x62c0de844d0ee2) (w 0x16ec298853309e2 0xde441b8347024a 0x14c409284f2906f 0x70c4fd8bea824b)))))))) (q (q (q (q (q (q (q (w 0x14cc29881250316 0x6f422680510ee2 0x4dc37e4051906e 0x6f6182812584a6) (w 0x70e3b8823705d2 0x49618381250ee1 0x30c14281c70511 0xaf417d80e301ea)) (q (w 0x251c1fe41c78ee2 0x8dc0e38124906f 0x1f6c2dc87a50b42 0x8dc0de87710386) (w 0x12245d641258ee2 0xce421e86ab08be 0xf8c206840b0b32 0x1e2c14b819b0c4a))) (q (q (w 0x1adc0f18663094e 0x265219cc5250cbe 0x5a419c80e70522 0x9bc13882e302ca) (w 0x1e2c2928301060e 0x1f2412c8a81046e 0x1dc415c877100a2 0x13240ac84828673)) (q (w 0x1d6c12c83390f7e 0x1f6c2dc87a5024a 0x1dc4299852f0386 0xce6173882e824b) (w 0x10f61748a750fb5 0x1dc2241c9710fb5 0x18543ed453385d2 0x14c429a82e10a66)))) (q (q (q (w 0x1dc411b852f17a6 0x15fe2bf83048a67 0x1eca299c1250a65 0x1dc411b84731426) (w 0x49429885350c3a 0x120c3b88237061a 0xa62186c771046e 0x120e4b18407880e)) (q (w 0x1dc411b81c70379 0x198c53980f4838f 0x38c14a82e305f6 0x1aae0d5852503fa) (w 0x113423984930f65 0xba417d87db0c3a 0x251e298853505c2 0x1e941868b1f038d))) (q (q (w 0x11824cac5330eb6 0x251c100865f150e 0x265425c82e305d2 0x95c5408b650d56) (w 0x14943d2830d038e 0x13f425381250ee2 0x1f24299875b03e2 0xb8421e41c780a2)) (q (w 0x12e20f8c5310a6a 0x6f2186c1fd0402 0x4943b8823703e2 0x16e43ed4125838e) (w 0x17ba0dec1f105d2 0x71e29885350b72 0x1d6c17082c70601 0x14c429a88470c2a))))) (q (q (q (q (w 0x1f5c3b885b1046e 0x49609287d310ee 0x4940e1c1c30fb5 0xf6c43887b2824b) (w 0x8dc29785310b02 0x7b40f382550ee2 0x1bc5e841f1824a 0x14ce282843d846e)) (q (w 0x17be0c98a0310b1 0x1d0a355c333154d 0x49402887c90a66 0x8dc0de88228a67) (w 0x39c4a141bd8ee2 0x7f418348718676 0x21c431286630276 0x2ddc41182e305ce))) (q (q (w 0x1e2c29281bd0f4a 0x1dc402887c9046e 0xef446641bd803e 0x16c43098581089a) (w 0x2f8c3d985330fa6 0x49412a81f10fb6 0x7b4298853503ce 0x6d2092c7710a5e)) (q (w 0x8dc0c98bd1037a 0x49427d80510f92 0x113438987a4837b 0x14d430a86190b72) (w 0x79e02887c90a62 0x8dc0f382e10afd 0x6f60de87430ee2 0x4920f3c6510cc5)))) (q (q (q (w 0x10f43e441ed8a3e 0xb8457a41f180a2 0x1d0a299c531087b 0x13ec0f681f183e2) (w 0x120c5eb41ed824a 0x1e9402887c90326 0x1efc3a18533038e 0xae440c875a8907)) (q (w 0x14cc11b8301057a 0x120c0e481cf0ee2 0x7b40de87b3024a 0x7b62d8891a8393) (w 0x6f43d981c90fa6 0x212a0dec5310a6a 0x13ec0f841c981b2 0x7c60928523024a))) (q (q (w 0xa0a0e1c1bd0385 0x6d415e875b02b2 0x8dc4b88859179e 0x1f6c174812509f6) (w 0x1d0c0c98771037a 0x14602887c90386 0xa820dec1930531 0x7c40928051039e)) (q (w 0x49603781ba80a3 0x2f0a0e1c3330d09 0x64c17485ef080e 0x7c633486dc839f) (w 0x7b2141c26d060d 0x17d20f6c5310a6a 0x14c42c142b98ba2 0x24ea203c0510a5e)))))) (q (q (q (q (q (w 0x5841374483888a 0x17be16388788aff 0x1e230ac517080d 0x161c1998743077a) (w 0x14429785310a46 0x1e9240cc40709f6 0x1f242e488190852 0x26bc3a145c98c2a)) (q (w 0x101c27d85230666 0x16d43e487a5094e 0x1efa2e4c5c90b66 0x172620385c90a3a) (w 0x12ea30ac0d510cd 0x233240cc1630642 0x161c1de8a49089a 0x16fc3b880510a5e))) (q (q (w 0x16fe20385310b92 0x1f6c2df81ed0f65 0x1e9452f8bd483db 0x170c1bc813b1082) (w 0x17242988587077a 0x145c3b880510a5e 0x215a2dfc1ed080e 0xf6c37e8241026e)) (q (w 0x1d0c3b885bf0f66 0x14bc29885230b0e 0x7b60f6840700a2 0x1e92203c0530691) (w 0x1b40e383590666 0xde41b986fd07ba 0x109c20e41c7877a 0x36407187a508da)))) (q (q (q (w 0x31c0628a8486e7 0xf7601a818086f3 0x123a2dfc2bd04e1 0x1494506869b088a) (w 0x9845f045c98f16 0xc844c5862501ee 0xb2c5b0484186b6 0x2dc2cc484b818a)) (q (w 0x1894062825d01ee 0x1a8205bc35b0642 0xb844cf48678c5a 0x12ec0b584b6919b) (w 0x2104034834d02d7 0xcdc19885c90ca2 0x129c53885d10f16 0x19460628ba48b93))) (q (q (w 0x27f2420c25b04dd 0x1564304491b9402 0x239c5d9494388ae 0x167c2dc87a5085e) (w 0xc0c17082170c3a 0x14c429a82c7060e 0x14d60f6878b0a4a 0x1856199842f0c29)) (q (w 0x14d24a3c0270365 0x4ec2428493089a 0x3e44f280b68a6b 0x197c336824300da) (w 0x18ec18389e30cc6 0x14ec253878b0a4a 0x7b43e982c70bea 0x109c24d40b78ba2))))) (q (q (q (q (w 0x2794315499588da 0xd6419683729403 0x1a545cb437381f2 0xc144cf855b1407) (w 0x1e2c29282e912da 0xdcc03480630c76 0x940588b9686e7 0x3ec164804905d6)) (q (w 0xc140dd863b01f2 0x90409b8307115e 0xef41ed80790dfa 0x1f4c287878b0a4a) (w 0x1b1a3e9c06f03da 0x8f40dd4a5f8c52 0x1a8c1e64a7382ba 0x65419d89628d47))) (q (q (w 0x1ecc1ed86fc832b 0xc1219dc13b026e 0x1bf43ed82410a66 0x161c19d83db0fa6) (w 0x14ce028852f0a62 0x111422383a50d35 0x14cc3d984950926 0x11c05880270c4a)) (q (w 0x1bc1ad80f901f6 0x13ec3c5852500f2 0x161c19d83bd0b06 0x1496028852f0a62) (w 0xf6c0e383730fb5 0x1f2427d833b077a 0x1d0c28f87bf0a32 0x1442c185870a4a)))) (q (q (q (w 0xd4a0e3c52f0a62 0x1e94394831b0b92 0x124c05b84550eb6 0x1d6c30a87a4816f) (w 0x1f6c52485350b72 0x1ecc249844d016e 0x147c3e487bf038e 0xcec29287430a32)) (q (w 0x160c2c384fb077a 0x1dc4028852f0a62 0xe2424a405183da 0x1f5a05bc3c506b6) (w 0x1252028c05110ee 0x71e1e2831d139a 0x1a403186230cd9 0xb944c041ed8486))) (q (q (w 0xdce10f86688677 0x149633181910c49 0x14be2e984330be5 0x14c606e80e10c59) (w 0x14ce2ea82c30be9 0x23aa29ac13b0f01 0x17260718041007e 0x67430ac65f0cad)) (q (w 0xbac17286668dfb 0x1d6e0c582988e87 0x137a3b8c1f704dd 0x111c523478b8b1a) (w 0x1ece07386248f4b 0x137a3dfc19b10e1 0x9ba3e4c21b0446 0x9641808881035a))))))) (q (q (q (q (q (q (w 0x5842538874835b 0x1f5e09e8ada8fa7 0x74a3edc18b1101 0x56411048718312) (w 0x18407080f690eb 0x21de21b859880c3 0x10244e6c3a714c9 0x5143814a4788b6)) (q (w 0x29d62398ae09493 0xbc2553c53b0be9 0x17542fa467f8cfe 0x2b6e26c85988bab) (w 0x1dbc57ac2e90c15 0x6e258fc52d0a52 0xa620b7c1b702de 0x2eb65c68b6189b6))) (q (q (w 0x1dba5d9c3350c49 0x2f0e293852d1526 0x19ee16781e30cf5 0x4ec24a4bd383f2) (w 0xb140b2827497ab 0x2a9e1648aa697c3 0x16dc2b782f511bd 0x2fa612f866697c7)) (q (w 0x1662122c01d0489 0xdaa5f5c52d0a56 0x7ec0dd4bed8bae 0x9640ad87f297df) (w 0x12ac4fd47f382c2 0x21025f8c5110ac2 0x247c4b948418586 0x247e2a2882d057a)))) (q (q (q (w 0x139205cc0e50171 0x25ce0c98bcf0c0e 0x16dc25585611791 0x2fce0c984e49793) (w 0x131a329c6890ca5 0x15bc4374bf58b46 0x14442634bf78b6e 0x2676072899c97f3)) (q (w 0x1d543b08bc90ead 0x2ff62a8818097f7 0x7ca5fcc4ab17f1 0x14445241f380a2) (w 0xb7e02882de914b 0x205a45ec0511179 0x14416a481780a2 0x25d6028897485ab))) (q (q (w 0x4a007c051001d 0x14400b401380a2 0x1dfe028877e802f 0x17f2503c051140d) (w 0x14451745fd80a2 0x28960288a24945f 0x1a42388c0510e21 0x144158469180a2)) (q (w 0x268e02889a28563 0xbe24a2c0511289 0x14450c42f980a2 0x2ec60288bb09433) (w 0x1c7a028c0511161 0x54c38d872f1792 0x2ffe00786e49163 0x2742600c2e70ccd))))) (q (q (q (q (w 0x266c45149d18c52 0x300e5618b729337 0x1b5a602c14515c1 0x4c3704c07802e) (w 0x29e2604c00f002e 0x96459b4c0b8a32 0x5c0098bfe966f 0x147c0b98366981b)) (q (w 0x303e01e835886cf 0x304600780170d89 0xb54568c2f515a1 0x305617a81f29827) (w 0x17e201dc07b0075 0x16441374c17858e 0x2b0628a8ac09833 0x301e0078013180d))) (q (q (w 0xc0260dc4b51739 0x30761378b9d03ee 0x307e15f82c50ccd 0x12b640684ad12c5) (w 0x2b4a610c3350819 0xbd45bd4ad385ea 0x155c30c4b7b8b6e 0x30860738c209847)) (q (w 0xc0a609cc13101d 0x5dc5604c258582 0x309e16f880e9583 0x7ca02fc05f01f1) (w 0x7ca614c249049e 0x45c03f8c2b8202 0x5b2616c2df0236 0x4e43774c2f8c9a)))) (q (q (q (w 0x11e4240887a9863 0x67c049805a9867 0x2ed61628bb480b7 0x2b4e2398ad3184d) (w 0x672608c0131821 0x2ddc4ce8c278436 0x2ece5d9869a986b 0x157261bc1f7060d)) (q (w 0xe141ad4c398446 0x30f62bb84f29877 0xc0261fc1ff04dd 0x127a620c60b1776) (w 0x278c1804c43879e 0x2fd62a28bf4988b 0xd4a623ca970a3e 0x9645f54c49870a))) (q (q (w 0x313610089d09897 0x9245d74c4f8446 0x5cc4684c518a46 0x314e09b80f891a3) (w 0x226a62ac56509e1 0x22ca44dc1f3112a 0xf6c25148b3827a 0x3166238876498af)) (q (w 0x1d9262dc4711885 0x1c44e34c5d88f2 0x151428f84c8938f 0x318622687e298bf) (w 0x7ca4bec2e912f9 0xa14145826302e2 0x93612689c698c7 0x6224e3cab30fc1)))))) (q (q (q (q (q (w 0x4dc3fe4c658012 0x31a6109865a98cf 0x25d22b9c5730c39 0x11bc3b24a2d945a) (w 0x12ac62f4c6b88ca 0x31762408c5c98db 0x31be0f9805118a9 0x3112638c25915b1)) (q (w 0x18c07b4c4585d6 0x13ca63ac0e118e7 0x4dc37f4c778aae 0x31ee2ce84ca98f3) (w 0xa5a63ec2e30671 0x14842e54c7f8316 0x297e52f85409903 0x31c2454c2f31151))) (q (q (w 0x40c08a4c8381c6 0x321e32c8bb8990b 0x31da644c19b172d 0x79c0b64c77865a) (w 0x322e1a384f883cf 0x30022a6c54d03e5 0x7f433d4c0185c6 0xd62647c2a5191b)) (q (w 0xb7c5034c918796 0xb7c2ff4a07829a 0x32560a88c5e9927 0x1fca5f3cbe70339) (w 0x25cc20447f382be 0xec41d5849e92e7 0x145c28e87ba992f 0x129c0b084b89933)))) (q (q (q (w 0x3276337874a9937 0x432273c4e714b9 0x38c471410d8272 0x9d438486f2993f) (w 0x1c2610381808de7 0x132a650c09303e5 0x13d25fec4c717fa 0x142c3d64ca380aa)) (q (w 0x2dc43e24ca58e76 0x329e2b784f096e3 0x61a636c17718d9 0x64c64f4ca9806a) (w 0x7cc0288ca6993f 0x140c3b64ca78b6e 0x15842b189c49957 0x32be17981f2995b))) (q (q (w 0x110a496c24b1259 0x89c2c14443820e 0x326e2808c9a9963 0x2f3a659cb3f0c05) (w 0x8bc6584cb585d2 0x97612e82729963 0x31da65bc5df0c01 0xbcc60a4c778316)) (q (w 0x2aae2888aaa982b 0x126265cc1430945 0x18ac60f4cbb88e2 0x32fe109882e997b) (w 0x24e2660c7f304dd 0x4ec481493985c2 0x331623c8c089987 0x9ba663c2070999))))) (q (q (q (q (w 0x8cc6454cc982b6 0x2f92119c0990126 0x14044414be5884e 0x29d60a28a749107) (w 0x3252645c1431329 0x14145e84c9582ae 0x2e613080b897a3 0x318a44dc8bd1135)) (q (w 0x50c5694a4b9496 0x8b6116823295a7 0x30d2119c199116d 0xbb44c04005800a) (w 0x22ae43988aa916f 0x29da4c0c519140d 0xff42628ac90012 0xa142d386010b5a))) (q (q (w 0x281e16e80d50516 0x173426080370655 0x10b42cf83f7072a 0x2b26497859b0bf6) (w 0x2e25b3c4ff16cd 0x50412640b987c6 0x26245fb82b0849b 0xb842268b0a97ef)) (q (w 0x318e5a18951186b 0xbd4179c2f30bf9 0x6e22fec5dd0e36 0xeac2774ccb8482) (w 0x180c2f0854c999b 0x26ca2a6c2df0bfe 0x119c62c4ccf826e 0x3346568854c98b3)))) (q (q (q (w 0x17745f182f31685 0x57e0af827285e7 0x25d2035c06b18a5 0x21bc2b3856906fe) (w 0xbd42b94c538b62 0x50c24f45738902 0x33561e8849e99a7 0x335e0a18c59093d)) (q (w 0x11943bf801717fd 0x13f439f477f88de 0x1eba578caf10e7a 0x1cf25ffc73b0a0a) (w 0x22d266cc50f0a12 0x119c24e48b585f6 0x12ac56e8aaa99b7 0x30a44468ca695bb))) (q (q (w 0x1f1427e87ce994f 0x337e28187ba99bb 0x338664a85451345 0x1eb2671c5030ead) (w 0x26a40f94ce58a12 0x13f438f42d585aa 0x142466f49a98e36 0x1cbc2b0895499bf)) (q (w 0x2ec24aac15302ae 0x7ac2b289b5178a 0x5c00783189763 0xafc5ce4ce78026) (w 0x5843794b9d83b2 0x9d40b4874e8de7 0x336c319474f97c2 0x4d425189c10726)))))))))) (q (q (q (q (q (w 0x12741c9880097c3 0x20b2674c1350946 0x33ae288854515ba 0x1622405c0cd1015) (w 0xd41ff4ced8aca 0x17743c1880899df 0x33c615f89ca8f07 0x622679c23913b5)) (q (w 0x2ebe0e88baf0416 0x33d6255817911d9 0x153412983db19d9 0x33de60f874e99db) (w 0x5a454e83211071 0x33e61c8832a9073 0x2fda67dc0210975 0x2fde2ee85b708e6))) (q (q (w 0x9c267ec23b1045 0x17245f34cff84b6 0x214c17782ed0ede 0xa5414b8c7116da) (w 0x2f9e07182590442 0x2e342ab8bdf0d09 0x1d6e071875b01c6 0x1d2c5efc2e90a32)) (q (w 0x2f9e0d584d117ce 0xbec0ce876f0c29 0xa9410d806303fa 0xa5c5b680f510a6) (w 0x38c12c8221052a 0x2b2c5fb87529a03 0x1d2c3b0870701c6 0x6ac2688be71a02)))) (q (q (q (w 0x340e1f1865a97cf 0x1e24682cc77103d 0x3343724d079132 0x8840d78d009a13) (w 0x1cc20d7c0e304b2 0x2f9c5b681af16b6 0x33447b41af89a2 0x102c1778d0291ef)) (q (w 0x38c05e8b0b0f12 0xb1461b827497cf 0x11540718d06986f 0x341e615812e9a07) (w 0x128c4e083931821 0x145c6814d0b99b6 0x343e024840e9a1b 0x15dc0e98bc509e5))) (q (q (w 0x146424f8c430afa 0x15dc63283468aef 0x146424f8c3d1886 0x177c51283fc8aef) (w 0x5c189457d8b4a 0xca4192837f0026 0x319618b83fc987b 0x4c0078a25002e)) (q (w 0x9245d74a2586fe 0x344609d8302975f 0x2eca689c42f07f1 0x2ece1ad8359063a) (w 0x22e25b4cb6906ad 0x103c40f8797074e 0x22e60a18c428f2f 0xd5a68ac13501f1))))) (q (q (q (q (w 0x3845154d178706 0x102c11187ec9a33 0x21fa68dc797103e 0x347e2ef8d1d87d6) (w 0x268c22681e50aed 0x103c67081430a9a 0x196c68180490ed2 0x134420081ab0a32)) (q (w 0x62c38580bd01c6 0x20f462d857c8aef 0x1da467581430bfe 0x15f422a87968afb) (w 0x6443f9826f057a 0xbb43b785770e66 0x2ef4638829705de 0x96405e80e309a2))) (q (q (w 0x268c0d08bae8aef 0x15f628c8ce10a9a 0x30c06380c50aed 0x1b4c539865e8aef) (w 0x6343aa855d00de 0x116c27d851104be 0x1d6c14a8299171a 0xba45ef87310d26)) (q (w 0x13442bb87590e96 0xd522bbc0e3035e 0x56c0a547978636 0x343c5f3414b82c2) (w 0x238241ec0e30f12 0x2e4c1d5832b0012 0x31542a585450b12 0xa0c0dd4baf8492)))) (w 0x507 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378741267),(3,1026920227353051177),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(21,468430988847120392),(27,14497235077),(29,7231862348606625349765),(33,110016861820443818581393452),(40,1040433780048076967),(43,9076798002144061571207),(45,7305698876042572267655),(47,17593662578695),(48,47831507435527),(53,35736879546385),(59,113809185407112),(60,57179973926953),(91,468427692728123400),(92,47830500802579),(94,67),(134,53329065574417),(135,1062977069301235887),(146,57177826205732),(147,465518653411004255550139629704),(164,563000535318634528),(165,144294180267714720374268006034590004297732),(166,1108012515215138985),(167,9076798001593970114583),(175,238718270792957957),(181,722988418740655753939327975428),(182,10773348923201055662084),(183,722988418703555085364703068164),(192,810742502202318980),(193,1026919682631073957),(194,1026915284316102788),(195,1026919682362613892),(196,1026919682631049348),(202,4464575992130506661895),(206,10847144907794660253702),(211,95668787273862),(212,126455515504774),(214,292768064666509353),(215,1139537711398051860),(217,2435204417556077133828),(222,56629009915926),(224,47833453936662),(225,6912925758),(227,3837377684776531107872),(228,1013428677844189207),(229,8191286718314249896071),(231,4685941425714160476201),(238,2751725575),(241,1806001728584532012),(243,262473513614020486333089488900),(246,163422896224259110650398244873),(248,1652879341253935148),(249,102266259734690),(258,130857454665901),(270,3355828239),(272,3557064724),(278,9076838540038198648975),(281,57181517258799),(290,468396903785209861),(294,95119098388615),(302,29139474219027),(308,102266662445202),(315,6493974569610130817159),(321,257511175171498902040569094152),(326,609136020754362200886062203014),(341,572024229395554336),(344,1139548157497426082),(347,1108009767241474203),(348,69827377856572),(360,37480611392548597437677612),(362,1139510223205400738),(365,16980025517),(367,139100905914530),(377,1148557008704020642),(380,1139540459775164578),(388,80273342496835),(389,9076798003793396162710),(390,468429893160902701),(392,216060880781411),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(401,1459221259950268420),(405,125358017388676),(412,2150158270771006118245676999983148),(413,69826370871355),(414,12027736550504854511622),(419,117661570228358),(420,126457663250566),(421,126458200121478),(430,37782953708079925550268453),(433,140204713099439),(435,125907236135081),(437,15053020595190753755202),(439,923326993851793540),(441,15089936610131060293671),(442,932334193106534532),(444,2150190453584585937947240675246101),(445,986377388634980484),(446,69825498636353),(447,119860593524899),(453,490949539357368390),(455,37480722217145821701881905),(457,139102718140621),(481,58830852235300),(494,810742502202318997),(499,1751949738842415122),(504,69823657410009289765077124),(505,137453853434003),(515,126457663250575),(526,999917878962077846),(529,16980566252),(540,32040076413527476763377691),(542,140203706294335),(544,1130525566757953671),(545,1126021967331868859),(560,1765480330611507246),(577,21104030009139818081447655068085469228),(592,1013428677843878033),(596,213861857525859),(598,906210194384796718875747663942),(601,563017030409003053),(624,123314344747334449559617602),(627,609138741206458775317888958598),(628,131407277514886),(629,75264709141079201391853767),(633,1071984270166769830),(635,1139547610291798184),(658,2150098843603384418182525842767876),(663,68726725271643),(664,1842020080779714564),(665,68726724976693),(666,563003284097843253),(672,1639370194458083372),(673,1639378441399271468),(678,16979968162),(681,8449626711987856973988),(682,1135037413527748780),(686,1648378493358686254),(687,1648386740299874350),(697,1148555360443424943),(698,1144045712428351662),(699,1139537711398379607),(702,9335092933978106437794),(703,454896551270432809),(735,103907406004244),(740,5838544903),(746,68726724984891),(749,14905536733288342437946),(756,1148541614534877392),(758,4612172464368527114300),(759,68723839246372),(766,9408979013654740901988),(776,923341288442593425),(778,1328620168083259436),(780,140203706269886),(781,125355601207437),(783,1751936540138848260),(784,5839142982),(785,1769950938648330244),(786,1787965337157812228),(787,53330676187144),(788,1751958533056086060),(789,1823994134176776196),(790,1842008532686258180),(791,99516138307731),(792,14429888581),(793,1026940575633997924),(794,4021858637960634998792),(796,3350799),(797,572025876515348512),(798,468430992672219143),(799,3252501),(800,14429618245),(801,3318037),(802,1148555359436914878),(805,3318049),(807,3219749),(808,2150158270771006118239077111218180),(809,2662693),(810,3350821),(812,3252519),(813,252559716987521837668862312452),(814,3350823),(815,1769972931565568044),(816,32040076413534073967444034),(817,1783483730447679532),(818,14499618272979467206722),(819,1819512527466643500),(820,1842030525603495980),(823,2072757),(824,108312969494662),(825,468429889805295621),(827,57181114761233),(828,3837386693622905561120),(829,37480611406061045989883948),(830,3350845),(831,14462814842529937571886),(833,269902968788186869195566759980),(834,5839044670),(835,3252549),(836,3318085),(838,572024229395554366),(840,77078097870501143609884817),(841,69825297129494),(842,563007134804353069),(843,14794766178158820032578),(844,14942340130748496445506),(845,14610298737421724516418),(846,1787978535861379090),(847,1801492083522560018),(848,1837518131762454546),(849,262472305868950137102397882384),(850,3318097),(851,218259904036963),(852,136904097587350),(853,468430992404308006),(854,53332622827552),(856,37480611536681379444654146),(857,69825498570784),(861,3318111),(862,80273342496875),(864,468425493906563080),(865,3285359),(866,756685010740740136),(868,1026900988382969956),(872,80273342496832),(875,1134987379439861884),(876,1143994578694602878),(879,963850593599782998),(880,1035908187637710950),(881,1008886589873487968),(882,810728206269186100),(883,16980336856),(884,8006774240481503223942),(888,1148557009711014095),(889,9334520931187173957652),(894,262474118076930293647676858374),(900,851279296895164548),(902,8560320698775277699221),(904,828761849185288354),(905,6912983127),(908,9408947493957323702462),(910,69825901371479),(913,3984965149812410720297),(914,1108007568553853078),(916,14430011573),(918,16980590653),(923,3837377668281373466665),(929,14905541226988472623148),(935,2150185501824687082370019671310342),(941,1044962115666501694),(946,1117012568181407864),(952,270245118056210477),(957,1071984270032773325),(959,9408852910117267865652),(960,562985691710398496),(961,17114833069),(963,828761848245551251),(964,51682885287958),(965,554003234286264358),(966,544994935452770340),(967,1035926876180766772),(969,1116972980930379896),(971,108307264618504),(973,828761849185247365),(978,563003284902903825),(985,14647106643978392584196),(991,57181517570055),(996,468430992672546863),(1001,32040371606481295229919270),(1003,436884902143926289),(1005,11207688245),(1009,56631157776466),(1010,463924093772251215),(1011,139105000063037),(1012,101167217877125),(1013,69827377741886),(1014,69825297276990),(1015,468430990793293846),(1016,56631157776406),(1017,2576128482901506729126833940480006),(1018,1071984270166614182),(1019,5838733332),(1020,140203706269907),(1021,1144039658134380649),(1022,2147663889),(1023,8254898198),(1024,1013432525396541492),(1025,51682885484566),(1026,139104060375188),(1027,4161183766),(1028,17114833132),(1029,1769619),(1030,495453140528439366),(1031,17114833084),(1032,17114833125),(1033,756674014953111592),(1034,12950091770787864870978),(1035,1148544913472061602),(1036,468429893160738821),(1037,1139538264443338948),(1038,1121520016703504407),(1039,572017632124526614),(1040,33539064479766),(1041,53330676531248),(1042,69827176415297),(1043,1040449722765156487),(1044,1112492474403037332),(1045,136905774579798),(1046,16980418748),(1047,262470492037476332793191841836),(1048,136903694934200),(1049,103366442524819),(1050,14497276052),(1051,7748299100884245954596),(1052,468429890140667909),(1053,126455112474729),(1054,4685932413567103205380),(1055,123709958062287),(1056,68723436593188),(1057,68723839295520),(1058,140204444549304),(1059,1121531562716209321),(1060,16845930644),(1061,20771337624592895210740396998202138628),(1062,69825498669118),(1063,572010484829003798),(1064,454896551270359060),(1065,4026966036),(1066,69827377725500),(1067,69823350833184),(1068,69823350849574),(1069,572025878327337013),(1070,9076816018191838306482),(1071,563000534983155732),(1072,572010484829143110),(1073,13540387581146570522690),(1074,274854729019115366590001463342),(1075,27204004155144888637243396),(1076,468429891281420293),(1077,69825297129510),(1078,936844940499099788),(1079,1148557009711120606),(1080,4706083583113257583045430704406660),(1081,8523702366),(1082,11073396756),(1083,441403896880578610),(1084,4026966052),(1085,119860593524800),(1086,103912238432364),(1087,137453853434066),(1088,4161183782),(1089,463926291520200745),(1090,69823350874150),(1091,8523227183),(1092,53332622934081),(1093,1044961022799618244),(1094,8781695134059420057773),(1095,16712007895),(1096,6308945990),(1097,101716705206406),(1098,1148555905367113890),(1099,797205857883824160),(1100,69825498636358),(1101,1148517422460141730),(1102,10133700616),(1103,454892702174330888),(1104,55528894308390),(1105,69827377856604),(1106,9298230997419579277484),(1107,55530035380265),(1108,1148539963320828054),(1109,38387896237737305700835372),(1110,563017029805252677),(1111,57177826205734),(1112,89618654216292),(1113,53332488495121),(1114,4538191810746502094868),(1115,8523726907),(1116,15101313231),(1117,57179302821929),(1118,103915996954786),(1119,58830852235332),(1120,68725651431484),(1121,17114554578),(1122,9194176532),(1123,1139538264443338916),(1124,936845489248239752),(1125,828761849185280148),(1126,1564691),(1127,11275468809),(1128,9335097462319832473769),(1129,69825297104947),(1130,140204444549336),(1131,468427692862636064),(1132,53332152950804),(1133,2147549191),(1134,9999482902),(1135,1148557009711120574),(1136,9187586561772864725126),(1137,3557081110),(1138,9194176534),(1139,14497234965),(1140,103364026310796),(1141,47833453740054),(1142,1044961022799282309),(1143,71939646587759314225987749),(1144,2751725590),(1145,572010485164728352),(1146,29139205685253),(1147,12617777299),(1148,117661570228391),(1149,7674638263316085088398),(1150,5839044646),(1151,7674624745369370738828),(1152,53332622442513),(1153,2751725588),(1154,139648782286864),(1155,14094467093),(1156,945863677914292274),(1157,9371909852130196578344),(1158,1148553160883421371),(1159,69825297129531),(1160,120409141018772),(1161,109410601730128),(1162,1108009218291196054),(1163,292766963879641105),(1164,311992929939422362203222278210),(1165,314468808874110320605791567888),(1166,136904768807137),(1167,1139536612959887380),(1168,486445941139071012),(1169,140202833805519),(1170,1071984268421734569),(1171,136904768676024),(1172,4058752127208035762198),(1173,139104932896952),(1174,936844940499099784),(1175,136905708282040),(1176,140204444541112),(1177,16711999672),(1178,74357239914028594649227462),(1179,9076811514592278274246),(1180,1148555360443572287),(1181,314470321470415540720478142508),(1182,468430991665971238),(1183,139104999022653),(1184,9076870067985173766183),(1185,572024229798355023),(1186,1148517422661386385),(1187,2545947948336170573830),(1188,139105000005820),(1189,56630687973398),(1190,1148553160883462334),(1191,1022420481855627428),(1192,140204511650014),(1193,1022418282630906004),(1194,127558852305022),(1195,1040457422433992870),(1196,495453140528439334),(1197,9408852906269715611798),(1198,1139536614974324900),(1199,8301827554674377588872),(1200,846767450393575557),(1201,544992186539229222),(1202,56631627538470),(1203,468430991934390280),(1204,8781650092566125265041),(1205,9076870068535266418886),(1206,69827377872958),(1207,9408947485158747242658),(1208,69823350931504),(1209,314468205850217707619343573033),(1210,9408947485157673500834),(1211,1026919679208005684),(1212,1135032458745421929),(1213,14094073925),(1214,131400163344449),(1215,21103644601263457654040081686669410348),(1216,9335160513812248207522),(1217,4612172464368527310884),(1218,16711868600),(1219,2150190453584585897409895756611588),(1220,1148557009710989502),(1221,218257487486980),(1222,60480052568105),(1223,3288719382),(1224,1013422626436186257),(1225,16980336855),(1226,123709488234656),(1227,14429888659),(1228,4161232934),(1229,314474553411810015116620505138),(1230,5838979091),(1231,507923),(1232,932341890627543180),(1233,1139540463600345250),(1234,77078171589914098054824056),(1235,5570543638),(1236,1035953269560516713),(1237,127008023109777),(1238,10805051408),(1239,468430992672604201),(1240,56631627399209),(1241,2147647505),(1242,1040432680737775752),(1243,14497235125),(1244,118761350144133),(1245,1117015317564457080),(1246,33551602663459632861003820),(1247,7674638256168252801157),(1248,123709555335328),(1249,27490542338055),(1250,1144034165945630846),(1251,9298280535363259711612),(1252,76775201828339497806086180),(1253,14905446628855839596585),(1254,572025878461669447),(1255,16912310332),(1256,32038895677780574549164076),(1257,468430992672809039),(1258,1567320846287716433),(1259,1026936176379338912),(1260,8389484636),(1261,571992890025566240),(1262,53881573187643),(1263,68725651243067),(1264,1117010915222388856),(1265,69827176046639),(1266,544992186538844167),(1267,981902380337037398),(1268,9999482888),(1269,9150431836806961201300),(1270,1026924081281564832),(1271,14430011540),(1272,37480722203628425615786028),(1273,37480722203630075017445425),(1274,468430992873914404),(1275,103908211408928),(1276,57179973910569),(1277,9408911461862038323398),(1278,32038895664264827462058000),(1279,563017029805285453),(1280,1002768005627685544232784904196),(1281,170158797841034064484128716721079984373764),(1282,74357129229057803178737672),(1283,16980050101),(1284,2435204416456364179460),(1285,7674638256168252850309),(1286,119688342092277903713206338),(1287,53332488609824),(1288,69827377741889),(1289,53330676514864),(1290,68725651284027),(1291,108308875231240),(1292,981897982156251301),(1293,34637233782792),(1294,563007134804615245),(1295,1148545463832150192),(1296,486445941273698372),(1297,468429892825489444),(1298,1026940575633997972),(1299,140204444541150),(1300,77078097870501145153880262),(1301,2147663879),(1302,1148553159809269922),(1303,9408947485158680207522),(1304,122408425186410819356295234),(1305,980486898419940577872737484862),(1306,136903627784388),(1307,468427692728418312),(1308,16711868612),(1309,136903626326024),(1310,16711868564),(1311,16711999703),(1312,15053034108739421585474),(1313,122609976574016),(1314,77078245480477032680317118),(1315,572025877991931983),(1316,1144038011215790096),(1317,6936804533563708219540),(1318,1130504673687797908),(1319,9076798001593969721415),(1320,9076798001593969074199),(1321,562985690770808864),(1322,564557484106178380711456882836),(1323,7674633752568625479820),(1324,896315842521899142),(1325,68726725247067),(1326,74357498236005667501834374),(1327,32947139744644019507281964),(1328,15436906723),(1329,972892981387763859),(1330,69827377872990),(1331,569517405508739995734220275814),(1332,17114833101),(1333,103366241173668),(1334,140204511772847),(1335,4612154448320548937796),(1336,563007134804754509),(1337,3837377666631099293704),(1338,17114603665),(1339,130307430326404),(1340,1148545463832068262),(1341,468430991464718404),(1342,468430992605569092),(1343,3837386691975785865248),(1344,56629211316271),(1345,56628204453895),(1346,2150190453584585924434242635448324),(1347,468430992672694351),(1348,9076770979996205965462),(1349,35738154803217),(1350,1148538315999994054),(1351,1121527164670107874),(1352,140204444541154),(1353,563017030878896181),(1354,6510329873),(1355,16980590821),(1356,16980418779),(1357,1067410293070250052),(1358,454892702778163205),(1359,1049447026616762533),(1360,68915560935102388437680260),(1361,7674638263316085088392),(1362,14698446996),(1363,563017030409134125),(1364,1044961022799421613),(1365,129757876101284),(1366,1121526065091354820),(1367,1108004270018969750),(1368,815243901531111464),(1369,140204444524728),(1370,136905171460325),(1371,1148557009912316094),(1372,15101255828),(1373,436899747497435168),(1374,563003285842878496),(1375,16711868585),(1376,1040457421158785193),(1377,314468809833471633322033012780),(1378,712771),(1379,56628204609558),(1380,139104932864184),(1381,53330676203540),(1382,136905708339425),(1383,887308094182588581),(1384,17114579119),(1385,1148557008301211798),(1386,1148541614736162970),(1387,136903694680233),(1388,69823350849558),(1389,4501469469831491633191),(1390,71335183686970743228629160),(1391,9076798003793396162695),(1392,123709957603473),(1393,69825498636355),(1394,8187830325),(1395,1148548761964372158),(1396,140202833731774),(1397,544974042382540808),(1398,8120721449),(1399,8523368657784919343254),(1400,1035953269896061033),(1401,101167217918116),(1402,69827176546369),(1403,17114456254),(1404,125908510998661),(1405,544996034964398118),(1406,69823350931488),(1407,136904298872980),(1408,8560118005452541927560),(1409,8707908164912011411631),(1410,16711999704),(1411,9408852906269715611783),(1412,136904097587335),(1413,6308945982),(1414,8560050449808729710601),(1415,136904768684247),(1416,9187519006123884519486),(1417,9076798001593970114695),(1418,136904768757975),(1419,123709555318944),(1420,15101313240),(1421,71335183677961894706487477),(1422,139104127328388),(1423,1040491),(1424,562985691106394148),(1425,5838733320),(1426,572025878663061569),(1427,74357129229057803783684231),(1428,563017029805056045),(1429,2150175605558518084890695901233196),(1430,8006774238283755307172),(1431,923334691372802184),(1432,16980418741),(1433,140204712960181),(1434,563000534513369133),(1435,47834259169287),(1436,9372008966515296960686),(1437,105007723020320),(1438,9999556640),(1439,1067410293070250020),(1440,950360688592978068),(1441,140204712976574),(1442,262470492332655769768214151186),(1443,140200484135007),(1444,631423777755100336306609701014),(1445,572025879535558743),(1446,1139538264174731440),(1447,463926291520102436),(1448,55528894308372),(1449,468430988847120391),(1450,1062977069368320145),(1451,9335115478367810846884),(1452,56631627538473),(1453,5838807060),(1454,5839044627),(1455,6912925715),(1456,499956188252192790),(1457,4094124070),(1458,495453140528414807),(1459,60480052568151),(1460,666589925026086920),(1461,5460704671862159441990),(1462,5838635016),(1463,51682885648403),(1464,9371972902526926135401),(1465,311992929976338370547801489474),(1466,76771438557433324471173196),(1467,5838782483),(1468,6308945958),(1469,1148555359436914863),(1470,468418343120994309),(1471,9408852905719624155286),(1472,123709957972128),(1473,53332421533776),(1474,15101255876),(1475,563017029805154349),(1476,1040455223477985427),(1477,69826371084375),(1478,69826370846742),(1479,2576128491667288936085707345477676),(1480,544991085618315332),(1481,15235317908),(1482,53332622811168),(1483,262463237744553761983627837444),(1484,1652857348336697348),(1485,8412679160296561352741),(1486,2028404388097574235847704354897926),(1487,1148557009912447198),(1488,136905774579814),(1489,1008926177124515936),(1490,262470492037476332790507159556),(1491,14905446628855973748768),(1492,495453140527923222),(1493,454892702778335252),(1494,572013782290120726),(1495,2821383229730165752839414914051959713659404436),(1496,574474001590633498625774551209),(1497,144297005587169337887797071298041693143044),(1498,454899300049502253),(1499,8560329705974398263431),(1500,119687567288493311217205314),(1501,1648378493358686257),(1502,5838979125),(1503,9076870067985174806567),(1504,572025878663061566),(1505,8389484597),(1506,117661570228361),(1507,12818505781),(1508,140203236565158),(1509,9076870068535266394247),(1510,9076838537839242788999),(1511,56629010014249),(1512,544992182982221832),(1513,37480611406061045989908526),(1514,53332488618049),(1515,56631157776425),(1516,572018181947047958),(1517,68723436593172),(1518,1148555359906750654),(1520,9335079445721628049441),(1521,140204712976559),(1522,15101255813),(1524,1819512526996881452),(1525,7181320242),(1526,123315119627687931564097602),(1527,4021858607171692167176),(1528,140203236565190),(1529,495453140528185385),(1530,1139548710005153988),(1531,1148557008704381090),(1532,129757876101316),(1533,6641575533349660557364),(1534,626467786025566774630070681732),(1535,8486511172590022500448),(1536,1819512527936544812),(1537,2150173131189928839054456693186604),(1538,15101313169),(1539,1135026966690889852),(1540,1035947774888738918),(1541,1148544911861424294),(1542,981897982156111924),(1543,468418346409451527),(1544,981897982156013608),(1545,1148557008100040866),(1546,140200551743650),(1547,563009333223759925),(1548,67623992074276),(1549,148374577907780417635271600271236178001926),(1550,16616688747296235092697038377055305734),(1551,14905446628856040955950),(1552,5839142919),(1553,140202632265839),(1554,562985691710447648),(1555,10847144917140509089798),(1556,102266461036706),(1557,95669055668379),(1558,9334836216703376064657),(1559,14315123785353289572356),(1560,79171347284001),(1561,140202699489344),(1562,14966841431),(1563,292763115857379348),(1564,1648378493358686271),(1565,468425493705162760),(1566,125908712800453),(1567,490925348289396781),(1568,906210496653136089734894305340),(1569,123709957988512),(1570,572024227247915055),(1571,139103590449321),(1572,468425493705179204),(1573,7181320245),(1574,32947139582506186584784942),(1575,274855635860936928313903366196),(1576,9187307307257403064453),(1577,77078356174452274557976748),(1578,9076843046387410395302),(1579,123709554950289),(1580,1117016417612955768),(1581,15101190304),(1582,1148554259388268664),(1583,1139536614974103716),(1584,122602459422802),(1585,1148557009979498583),(1586,7231853341407437701252),(1587,4362256401),(1588,433309843793433652415088869380),(1589,9408956494009484279928),(1590,1139537714687156393),(1591,609136625549358421578226147490),(1592,69823350874134),(1593,1476558855),(1594,5838635015),(1595,1044962114592628775),(1596,1116971880478679073),(1597,1112516666678870180),(1598,262470492037476332793661743148),(1599,11207589910),(1600,9187586560124268249257),(1601,69824827367477),(1602,120407261872268),(1603,89162190343223924555874370),(1604,2150190453584585906418744278794244),(1605,15101255888),(1606,37480611406061045989883941),(1607,37480611406062145702838309),(1608,468427692258238472),(1609,139104999555234),(1610,139103590228131),(1611,123708951290016),(1612,136904834859108),(1613,486445391383273513),(1614,16979066932),(1615,56630687735849),(1616,837764099563708551),(1617,74357498236005667501695111),(1618,8412724196295184293984),(1619,42373970153603864579779157329649672354),(1620,1026919682362613909),(1621,126451958227008),(1622,1076487319165960318),(1623,1148522920018280610),(1624,129757942767783),(1625,9334899235208362213412),(1626,572013781887393833),(1627,139104060399804),(1628,15101264080),(1629,123709555343567),(1630,2150098845719558045365482201071620),(1631,433311053604868139712348897324),(1632,21103644531929747772438322035992707078),(1633,53330676359188),(1634,9408875428115539132518),(1635,8707894651363545030829),(1636,270245118056177705),(1637,3837215523849904463880),(1638,74357719601440902302277839),(1639,4362240017),(1640,140204712902818),(1641,15101313232),(1642,1013431975841890449),(1643,1117016416606322808),(1644,125355600846953),(1645,123709756735648),(1646,9371981942711529709673),(1647,126459139006569),(1649,1035926878462746676),(1650,1026943868463816800),(1651,124809201172684),(1652,9335065929972527300641),(1653,1139537714687148200),(1654,76473118420330716855550097),(1655,118760410488965),(1656,122105418783588687511167017),(1657,571992889958408224),(1658,1044962122512277637),(1659,8194355953691415560143200380420102),(1660,125358352932996),(1661,3837377684772436910085),(1662,436884902143975441),(1663,32989308690452),(1664,459414994304696340),(1665,1044962115666583639),(1666,574473998380395573308752715798),(1667,67102393535080832861208718),(1668,810729855536627764),(1669,9335065929971722879016),(1670,1121523309331882071),(1672,53330676531260),(1673,1117015867253211284),(1674,10804707336),(1675,468418896635412488),(1676,5838733319),(1677,38387158331941711203450884),(1678,16779034843),(1679,16980361435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733369,get4 s2733369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eba54dc31b1535 0x16cc4d189810342 0xa742a685650a2e 0x268e2168b049303) (w 0xc1c18182e51395 0x2f412c814a975f 0x2cdc19a8b688297 0xbec137814b0cb6)) (q (w 0x31406380c301e6 0x9640718297017a 0x52e5de82e705c6 0x2da62ee8be31925) (w 0x33b25d3cc1f174d 0x1b43a487030a32 0x52a5efc72f00de 0x15f407c87490a1e))) (q (q (w 0x13443bb829f01c6 0x2f7c3ef87d90e5e 0x28920a5c577035e 0x1bc4408854b08ca) (w 0x17742db880912a2 0x52e0d780c30296 0x52c38b8b690f71 0x1774631414b8aee)) (q (w 0x1bc62e4865a8afb 0x344a5efc39f0d61 0x12142008b3707be 0x1ddc09d8ba6966f) (w 0x86c59b862b0cb6 0x38c12c8bbd052e 0x15dc06184d10fb2 0x52c0d780c5018e)))) (q (q (q (w 0x2f1c5a1414b817a 0x2604499414b8296 0x30c0a585770e5e 0x12045cf41af835e) (w 0x145c4aa8b689303 0x52e0a58577035e 0x1c1c5a18a6d0561 0x1d840d7c5b70bba)) (q (w 0x2922bbc14b0aee 0xbe1958033005e 0x116459bc3e10815 0x2dbe1f18b6e973f) (w 0x22025d3c1411859 0x2925f1c2ef031a 0x39c4e14be78116 0x584490857e9387))) (q (q (w 0x2a5c2fd87ad0a6e 0x1cdc061897a9243 0xcac1fb497b8de6 0x318e12c857e985b) (w 0x324a563c259158d 0x17745348c3315a2 0xec41a34ce18e16 0x440a9815709f2)) (q (w 0x15142888adc99db 0xf7c2c9883695bb 0x58428681ba906f 0x348633787609a1f) (w 0x16ba691c06d0dfd 0x5540ab837f07d6 0xc5c15985ae9a4b 0x5c007801303e6))))) (q (q (q (q (w 0x2bdc23c8a6106fe 0xd8c2ee8ab71686 0x12046294b438b62 0x2d0c1588d2506ee) (w 0x177440887830bfe 0x2d0e2d8836314d2 0x9a24c0c5671301 0x314e2d783fd017e)) (q (w 0x349e2ee82f50561 0x17ec01b8a7707ed 0x326c49f857e9a53 0x1c743e2493f84b2) (w 0x167c2e08d289937 0x177c61e4d2b8b36 0x30f2623ca97188e 0x2ad455685631532))) (q (q (w 0x1b46484a998a8a 0x25ec2d289209923 0xff418d87229243 0x17fc30185a50a6e) (w 0x30c4908723857a 0x2cfc2fd49218de6 0x25ec2bf85a50b2a 0x1bcc061872302c2)) (q (w 0xff4061891e8de7 0x310c1db8586923f 0xf741fe497b879e 0x327c3dd43dd899a) (w 0x327e2328950967f 0xccc48f831b1175 0x1d843a487cf1a5b 0x1694675883b1022)))) (q (q (q (w 0x12045684ceb952e 0x206628688189a5f 0x15341b1859f1a25 0xaf438b82710186) (w 0x1d4c12c85dd0bfe 0x7ca689c4010cde 0x17844688c29021e 0x43e28f85450b46)) (q (w 0xd1c5e2800910e1 0x20142a58a248013 0x2f1c30c48718dce 0x2b5415a81f30ad2) (w 0x18aa15ac3eb08ca 0x234606280c70b92 0xfac5e2c46710fd 0x2d9c3b64d318bbe))) (q (q (w 0x2d342c385190aae 0xf542fd85e11852 0x1c2c698887b0a96 0x23443334d338ed6) (w 0x3d407c82e705c6 0x9640718bbd176a 0x22e623888b891a3 0x311a616c0371859)) (q (w 0x43e64a8a97021e 0x311e0c9833311f9 0x15c40d2834309f1 0x24a41708c228ae3) (w 0xff2611c0e30d0a 0x168c58d4c958b3e 0x2a5c495882d09ee 0x30b258dc51d0a8a)))))) (q (q (q (q (q (w 0x180c2ff854b0b4a 0x201454d83fe985b 0x15ec65d8c109537 0x161a2bdc6e70a96) (w 0x4443014d358aea 0x129c6858a9b0af6 0x2b2469585c50de6 0x1bcc39f457b885a)) (q (w 0x15ee2168b050af6 0xf7c1e78c610931 0x21c62168aff10e2 0x21c254dc3cf1975) (w 0x2f84037887193d2 0x2b2469585c51932 0x2b324f4c73d085a 0x2bfe28e8a970b36))) (q (q (w 0x103a5f0c37f062d 0x31c41c4c61889a 0xb5616d82d49933 0xccc287893d12e5) (w 0x318461142db8326 0x64c3e9493d81c6 0x25ce17686668fa7 0x237a611c66f0ea5)) (q (w 0x12dc693831b192a 0x214c06188090a6e 0x32ba64ac705057a 0x17fa657caf71a5e) (w 0x24fc5b38557192a 0x134441d85dd094e 0x2d1e1708b46927f 0x64c5e78bf30d56)))) (q (q (q (w 0x20ec49f873d0666 0x11e4319493f89a2 0x1cb42bf4bcf8902 0x33b45b4472d8e7e) (w 0x1cb42db89510ac2 0x2f3c4a8472d8bba 0x100412c872d0f76 0x1cb649f8a690bba)) (q (w 0x2d6449fc66f0e61 0x2fce2408cc4979f 0x29a438f87571826 0x33b417981ae992b) (w 0x32542db89510ac2 0x6be2ee8401179e 0x2bdc31984791825 0x6bc38d87550bfa))) (q (q (w 0x1fb20d7c72d14d2 0x1aac3f887e30522 0xbce20087491216 0x17f60b083c30fa5) (w 0x13f42fe82f30e75 0x9ac2bb876c85e7 0x1eea2fec1af05e6 0x17f43b5472d8aee)) (q (w 0x15fc06187228bfb 0x9643a48b7116a2 0xe9c10f89bc8e47 0x243c3f6860f10c2) (w 0x115443982e9110a 0x9641798bb50e46 0x2482179c5fd035e 0xbce179873b194a))))) (q (q (q (q (w 0x1f1439682db0e79 0xb6e0d7826b05e6 0x2f5c33785770ead 0x6bc3bb8455127e) (w 0xb6c61142f385b6 0x1f8c45542f385e6 0x29cc4bf83e10bae 0x92c04680ab00ba)) (q (w 0x1bb40a0854d0426 0x2e541de83bf0796 0x1d6438385090926 0x1d8409d874d08aa) (w 0xb6c179866f0e62 0x6be16d8c23035e 0xb6c0d7866f0ea9 0x1c2c6198c12835f))) (q (q (w 0x33843bb42db94d2 0x2dbc1768cc085e7 0x21cc57182591386 0x173c306882d057a) (w 0x32741798455152e 0x2092179c1af0e66 0x173c20088131216 0x1cb619988ba8bfb)) (q (w 0x8dc2c347d38f9e 0x4ec2498307077a 0x1154409c6090aae 0xc6c41d85fd0fa6) (w 0x17ac1358add123e 0x16942a28811095e 0x20b415e8a970b9e 0x204459887608bfb)))) (q (q (q (w 0x173c2a288128fa7 0x115441682bd152e 0x6bc17985fd0fa6 0x17f612581f285e7) (w 0x2b743d78bff1a59 0x1694179873b04d6 0xbcc61181af152e 0x1d2a0d7c1af105a)) (q (w 0x12140d742f385ba 0xf84071840a8fa7 0x19e03388f49023 0x2c0a409c8730fb1) (w 0x30e430448618496 0x1fb62c787ed1177 0x1f1a072c0e50f65 0x11823d9c52916ce))) (q (q (w 0x2d9c4b28665043e 0x8419144618f66 0x13e2010c35906a6 0xccc49e44f98b46) (w 0x31c062862c9243 0x19940138a36927f 0x674034865716da 0x2f4199832f0cb6)) (q (w 0xf844ea4a378092 0x275624984910816 0x157c494840315b5 0x2754229844f0bb6) (w 0x187c31586d30d5e 0xb8c2e4865b0c46 0xa5c06380c505ce 0x38c5658bbd01f2))))))) (q (q (q (q (q (q (w 0x2f43e981ab0bd6 0x4ec67082590c0a 0x2dbc504440399c2 0x324a2edc01d017a) (w 0x1774568866f0e0e 0x3e42e485db089a 0x338420180e31596 0x2f7a201cce10276)) (q (w 0x124c2488b9507c2 0x176e409840f0816 0x28da357c4550eed 0x103c205821b07c2) (w 0x2c2c409878916de 0x38c20187d30356 0xc1a357c4030d5e 0x196c5428c1f0ee2))) (q (q (w 0xa5c5ce82e70c56 0x9644688bbd018a 0x1dc6071813b017a 0x13cc33283811959) (w 0x1f3c00285190cae 0x18840c5832d16be 0x1dc450483e316ee 0x1134229844f1a3e)) (q (w 0x1f642e4801d0bb6 0x38c565837d01f2 0x2f420186af0276 0x100e3e981ab0bd6) (w 0x176e47a816919f5 0x100a357c5090ed5 0x204e3b687718a06 0xdf43b048d18aee)))) (q (q (q (w 0xa5c37880f893ab 0x201c06380c505ce 0x1d5c07182591a02 0x23442bb8771017a) (w 0x340a378c7d30356 0x1db4690840309f6 0x1dc437882db04d6 0x28de1358c9491a3)) (q (w 0x38c51b884f0f9d 0x142463687c4909f 0x1f4c427857d1a06 0x1dc4468840309f6) (w 0x134c207457d8de2 0x340c3bb44d38f12 0x13ec409857705b6 0xb6e2be813b0806))) (q (q (w 0x1db2201c5030f9d 0x1bc6399857d988e 0x1d52391c7230f89 0x1dc6398875716b2) (w 0x38c49e8c710e45 0x1c8e578873f0666 0x1dc439186f3167d 0x1c8e378866f15e2)) (q (w 0x30323b8cc5b1879 0x127c61e83d5123e 0x209411b844d12f6 0xba4181813512e2) (w 0x177c2e78603057a 0x33ac2a285fb0b4a 0x2cc437881af0e46 0x331c1ee41af8e46))))) (q (q (q (q (w 0x1c8e1f588c287bb 0x1da23e9c8b91a65 0x1e3c49e481385b6 0x204c3e981ae909f) (w 0x204e4d3894a8fa7 0xb6c2de8d130f71 0xba45d686849187 0x230e46188d181c6)) (q (w 0x1ecc5af8c991509 0x1f4c5628259176a 0x19bc42787608f67 0x1f2417187b3109f) (w 0x213a3d9c7d3094e 0x18ca3d9c7b3177a 0x203c3c18755056a 0x1c6c3e2866f14d2))) (q (q (w 0x1f4c46188b90f66 0x18ce0348868856b 0xad23d9c02706ad 0xad666f87d311a2) (w 0x1f4e494829109c9 0x1a144948607081d 0x43c15a484f81c6 0x96c5ce41af835e)) (q (w 0xc7c0348356856b 0x117c5b986b70c46 0x103c1f085290752 0x1efc31080bd1252) (w 0xc7e5af833301c6 0x1ebc38f847319a1 0x6bc3e782db035e 0xb6e0d7876d1906)))) (q (q (q (w 0x6bc16d866f0ead 0xb6e2338c08835f 0x117e27788f909e1 0x1d6a0d7c577035d) (w 0x19bc0d746b785d2 0x1efe1ca8600835f 0x7be0f781eb05a9 0x1f2a38dc5090e35)) (q (w 0x6bc3e0874516b2 0x1d5c623873090d3 0x21a65a188689173 0x100439f890b0e25) (w 0x64c4b28c9a9187 0x234464187ce91a3 0x311c39d48c39186 0x1bc443488c30f5e))) (q (q (w 0x18a433546f19172 0x15ea45cc24310d3 0x6bc3a2873d09fe 0x6bc37987c09187) (w 0x1bcc4f448d18a0e 0x1bc446188d10a0e 0x1cfc286857a8de7 0x6bc37987cb0f76)) (q (w 0x33a4438457b8de2 0x1d5c398842d00de 0x6bc378857b0eba 0x15ee33785770cde) (w 0x2c8a378c26b0aed 0x1d22379c06f0276 0xbb4306487185d2 0x18c445f48c38bb2)))))) (q (q (q (q (q (w 0x1ef40b083c28c63 0x22fe28b88d48787 0x106a468c42b11a9 0x245a47cc3e9084e) (w 0x141426f491f827a 0x25aa4bdc52b0a52 0x634292496b8ac6 0x269e12881f28a4b)) (q (w 0x31c292898b052d 0x25624f4c259018a 0x6bc3b34a378332 0x3e4528835894e7) (w 0x2b7638a82de95b7 0x16ba17bc23105ed 0x1c52571c15502ae 0x8540dd4af1835e))) (q (q (w 0x6ee0b0806f113e 0x21ba581c3b30469 0x4c1a44b3f8b72 0xf546064b438756) (w 0x2e762318b1896e7 0x2eb62b6833f13f5 0x2f3e07c801d01e9 0x294a0b3c1670971)) (q (w 0x1e941b54a53847a 0x8ec3348b0b08a6 0xc0c18282c90582 0x144c2774bdf957a) (w 0x2f225ffc5b30956 0x3322609cbf100b2 0x16b41fc4c238596 0x5fc4a988ec9873)))) (q (q (q (w 0x3256222836a98db 0x3e401f804109c5 0x35455c49e593ca 0x326e4c783049933) (w 0x3e412f803f172d 0x326c14a8299179e 0x16b420d403f933e 0xc5c20d4ca58b42)) (q (w 0xb1c2bf4cbb862a 0x245e09b89168aff 0x1d44660c0070e71 0x11ec23a8c0c998b) (w 0x33260d78750998f 0x2aaa2bfc2590afd 0xfa45714ce18a8a 0x31261c48c4895c7))) (q (q (w 0x2b8a674c38d0cc1 0x7e44bf4ceb8bba 0x205640a845c99f7 0x2e32685c46b167d) (w 0x178c6924d1385d2 0x55c0a884c89a43 0x34b614887f09a4b 0x33aa53dca8714f5)) (q (w 0x17744a44a878b72 0x55c0a8895c99d7 0x25761d2882e82af 0x16e41da83b91691) (w 0xcdc27243b98262 0xc6c4b34b498336 0x34be1a488f892cf 0x2bca699c3ab0691))))) (q (q (q (q (w 0x103a579c15102aa 0x29ac3834d37865e 0xddc1b88d2094d7 0x296e2228a5a9a43) (w 0xb0c06380c5172d 0x21e45d58c230322 0x1c8438781bb113e 0x1c3e12c806f02c2)) (q (w 0x1c1a390c46b1229 0xb1c535489f95e6 0x29ae0a88155057a 0x2bce1bb84631a5d) (w 0x1172697cccf0031 0x325c1a346bf8d7e 0x16d4215841a992f 0x1fc0894d3988d6))) (q (q (w 0x101620284928227 0x27ea69dc46300ad 0x168c2f185e5194e 0x27ee4a885610a32) (w 0x3ea653c58f0819 0x13d269ec0f9128e 0x34fe28884ab18f6 0x188a3dfc5a30f7d)) (q (w 0x311c5d04d41818a 0x27126a2c82b1a87 0x2dba4e2c3d107ae 0x2b5a643c005190e) (w 0x148c5804d478536 0x17403687031603 0x4ec47e818b01f2 0x1d8414d80e30eee)))) (q (q (q (w 0x1eac199842d0f72 0xa6c5804d498852 0x352e09d87769603 0x1c426a6cb230f55) (w 0x1cbc6a6805d136a 0x10a413c87df0536 0x2c0213cc7df1a8e 0x20cc36c80710346)) (q (w 0xa6c0ba870304f2 0x38c6a587fd0fbe 0x1ee43d58d490f9e 0x1d846a3842d0852) (w 0x1bc59142798fbe 0x2c0621487ab136b 0x351e13d89330fbd 0xfa46a4cc470f55))) (q (q (w 0x35142e54d4d87f6 0xa043a48d4d153e 0x352213dc20704f6 0x1f3c3a4827b0852) (w 0x1f3a13dc7df1a8e 0x2c043a44281988e 0xf1422384948b97 0x1ee46a585ca953f)) (q (w 0xcfc4b545cb885a 0x351e51e87aa9603 0x352607188f10e91 0x351a5a7cb4f0f9d) (w 0xa026a3c27f1a92 0x82c59c4d49960a 0x1d8259cc1e50406 0x30e41424d479a8e)))))))) (q (q (q (q (q (q (q (w 0x23763b080e311ba 0x1eac003851d124d 0x351c2e5874911ba 0x1f7c3b0827904f6) (w 0x350c3d5427b9a96 0x23763a48985125e 0xfe41f48d490f55 0x1ee43a488dd04fe)) (q (w 0x1d8413c85cb04f6 0x130c0c342798fbe 0x35243a4427b8072 0xfe428e8ca884ff) (w 0x9fc3d583e90b8a 0x1f7c3a4826b1a8a 0x172e01c8cee84ff 0x6041058aad0501))) (q (q (w 0x9ac01a83f5030e 0x23763a484290f56 0x82c556851d1671 0x1cb6283872c925f) (w 0x1f3c54781031959 0x12fc19281190e5a 0x824497831b04f6 0x1eac1358181040e)) (q (w 0x9ee3a488dd0852 0x3c48b80770e05 0x2e4c1f584c70a8e 0xb1c28e832907fa) (w 0x1dc27b87e080ef 0x9ac13d802d0062 0xc63a4877711ba 0xb1c48b88e90e05)))) (q (q (q (w 0x15ec0c187e1040e 0x9ac3bb80310c36 0x23743a484290f56 0x1de28e888a8063) (w 0xc63ef803104fd 0x1f8211fc23f1801 0x307c43c427b9642 0x222e229840e84ff)) (q (w 0x28ac31587d904fd 0x964540879901c6 0x1f3c2bb827a84ff 0x223c3d5877704fe) (w 0x21d406280c70a46 0x9ee135815904b2 0x271438181370eed 0x4d424e84a308ce))) (q (q (w 0x9fe6a587b9085a 0x9ea43ac42d15ad 0xc63ef803104fe 0x9ee07480eb0db1) (w 0x1d22018c03104f1 0x100c28784ab176e 0x5e436c427989f6 0x9e628782790e92)) (q (w 0x1d8213fc0cd0db1 0x3540ac80c30442 0x1c0c1e9858091bb 0x271646e8834925f) (w 0x2e92515c06f0055 0xefc1e28431015e 0x286436c806300d2 0xcfc1a2835706a6))))) (q (q (q (q (w 0x1f642dd8425065a 0x2ab601c831b0f32 0x88443c80ef1095 0x1d240bb876104b2) (w 0x1e643ec806f00d2 0x296a425c7cf02b2 0x1894365869b0a82 0x21e406280c70596)) (q (w 0xac3a44a5b8442 0xcdc52d876102ee 0xd6c1ab83bf078a 0x1e643ec87e11096) (w 0x1f3c18d84af02b2 0x109c3dc8325155a 0x1092015c3e9138a 0xc6c1ab832d0846))) (q (q (w 0x212e01583e9098a 0x2441238b030849 0x32dc17c859b187a 0xa5c30082e10316) (w 0x21e407782bd100e 0xfa439782590442 0x1d240bb81730ec2 0x564015884b00de)) (q (w 0xc6c33b8703098a 0xae4e284270f72 0x8dc12981250e91 0x91e1db892e8123) (w 0x131412384771431 0xac3dc831b0cee 0xae4e28325084e 0x144656826710b9)))) (q (q (q (w 0x1462dd895709de 0xfcc08285a70181 0x104419f8a190183 0x143c3a4817300a2) (w 0xc94015840304f2 0xc446e83e9097e 0x11407c402b938a 0x23744f7405180c6)) (q (w 0x130c4f7402b8056 0x2b6a015c8dd0056 0x2b1c3a4410580de 0x9ec0bf81790ec2) (w 0x31fa123c02b01b2 0x14543b084f504b2 0x105c20c80d902ee 0x1f3c25589c50056))) (q (q (w 0x328c52e4267848e 0x99c255851104f3 0x106420b82470f9e 0x49a015c9c50056) (w 0xf2c56d4127826a 0x91e03783e90272 0x91c381812701f1 0x24d2093c41300de)) (q (w 0xfea123c5bb067e 0x109c13d8039006a 0x1004003426787d2 0x172c20c8126876f) (w 0xedc0c18203040e 0x2dc430d802d006a 0x99c3dc874901b2 0x49e0038186805b)))))) (q (q (q (q (q (w 0x100413387b9005a 0x1004093402d8e92 0x27ba093c02b0e92 0x49e0938039006a) (w 0x11b439783f1169d 0x109c3a487c502b2 0x1ee45c280390636 0xac018802d024e)) (q (w 0x1f3c66e89f4805b 0x754317829e824f 0x29c05684ed023a 0x17428c80910b0a) (w 0x19dc381832d06ae 0x29c09180ac8123 0x7340df84f4823b 0x2442128253023a))) (q (q (w 0x1f3c2dd88270db2 0x19dc25284a70e06 0xfa42de81590976 0x9ec3dc80390636) (w 0xcac53b83970722 0x1f1441a84270ff6 0x49c3e240918072 0x10841a2827e823b)) (q (w 0xfa40ac811d0b76 0x2441fa80390636 0x9ec018802b005a 0x241c11040918072) (w 0x1c0a093c7610247 0x33c66786d9104e 0xc1a0c1c9ef0186 0x12520c3c20103f6)))) (q (q (q (w 0x3e42cc8351086e 0x18ac13080db07ca 0x30942a141bf8d32 0x6fc36686671802) (w 0x279418e8321030e 0x129c33c878d14fe 0x5d40c187cf023a 0x1e643ec813b024e)) (q (w 0x109c3dc83e902b2 0x2443fd87c5138a 0xae018802b005a 0x27ba016c06311b5) (w 0xac3bb40918186 0x49e1f68a628057 0x31c0c1c2c30a49 0x88443c8c23018a))) (q (q (w 0xfe20dfc259052e 0x19a452041cd87d6 0xcbc12f85f70bea 0x200c34282950ffe) (w 0x8e417f823d05fa 0x143c037812501f2 0x1f840ac87990fb2 0x38c0188777035e)) (q (w 0x2dd20eac02b0f56 0x102c2068433065e 0x81e09d80d5106e 0x263c12182e310d1) (w 0x3e4183830300da 0x5dc3e2853b040e 0xe342f888790ec2 0x6bc3f081590fb2))))) (q (q (q (q (w 0x2722133c74901c6 0x17d43b0858d02ee 0x3e213dc15910f2 0x12f4206834d040e) (w 0x3543e288371446 0x9ec163876102ee 0x6bc3f0815904ce 0x1d82103c74901c6)) (q (w 0x260c60b87c502ee 0x28245b6426782b2 0x267414c8049069a 0x1213dc0e30d0a) (w 0xb4315865716be 0xb9c17d8c010cbe 0x309a13dc32104f6 0xa5c61082e70c2a))) (q (q (w 0x13442ca8593052a 0x1f143ec811d0976 0x1ffc1978c7c823b 0x23042fb840d0ba6) (w 0x14ec29c811d04f6 0x1f6413581770f8a 0x285407181590f32 0x7543a4820704ce)) (q (w 0x1eac0d787e10eee 0x5dc3fd80310056 0x1f843bb85ef0ec2 0xc401587ab035e) (w 0xae0ea874902b2 0x17245b680050191 0x190c32b8c270002 0xb8c14b8c010cbe)))) (q (q (q (w 0xc6071829505ce 0x19b4070805f0485 0x85c333865f0c56 0x49202fc3070606) (w 0xe0c19140e18a1e 0x75655f829c823b 0x118c1854207853e 0x9ee23b8c3c84cf)) (q (w 0x9fe0fc81f704e9 0x12ac5d084eb17fd 0xc2e23687a885f7 0x30321a6c32507fd) (w 0x223a1c1c3d707a2 0x7544c243b78a3a 0xfa41db8d2883ab 0xf463af85dd0852))) (q (q (w 0x11342bb878f1121 0xf443a8875f156e 0x1d7c3838d2687a3 0xf463a589d507a2) (w 0x1d421ebcb1b0af5 0x15d21f9c3d1157e 0x3a465d43fb9342 0x28ea1f8c3f101d6)) (q (w 0x1cc4201c06f0276 0xf461e8875107e6 0xfce253850709c5 0x2dca1e8c3d10e95) (w 0x81c3a84413879e 0x1d4c0d5857b1592 0x81e257875f07a2 0x2b2469585231599))))))) (q (q (q (q (q (q (w 0x12bc10387310843 0x81e1e887530ebe 0xf443a98aff0ebd 0x2c62103c2070eaa) (w 0xd5a1e8c42b08da 0x25345474437866e 0x14ec56144bb8b62 0x130e0818c0c897f)) (q (w 0x13bc27880591125 0x53e0a7829880b3 0x16ba271c47f0ec1 0x2ec05f841f087e) (w 0x12ac2dd83e907f2 0x107e2dd8b00817f 0x10fe61e854717f1 0x1b9405f841f181a))) (q (q (w 0x12ac3988bb719ea 0x25dc27d8ce30a1e 0x30f423b80c0817f 0xff2060c3e907ea) (w 0x107c1f480c1019a 0x2edc67a86e501d2 0x12ac287873109f6 0x2fe05f897719c6)) (q (w 0x3065468adf0691 0x18921fac0e90dc9 0x31fa275c06900c6 0x304c1a344ed8b2e) (w 0x2f543a545f197e2 0x186e045812a8c2b 0x3ea317c13b17bd 0x8e03280a10046)))) (q (q (q (w 0x16d421483e90835 0x28631e8a8280cb 0x303220dccc712a1 0x2cfa321c47708fa) (w 0x107a366c56708f6 0x22ec306441f8a22 0x18241d383528f1b 0x12623ffc457077e)) (q (w 0xefc24748278826 0x313c532483788ae 0x1fac42a82a50be6 0x1cc4df484b8ba2) (w 0x10ec05a8b4490d3 0xd161a28aee816b 0x1c411b8bd10e61 0x5045f380a900ba))) (q (q (w 0x1bb41cb83910116 0x11343218a9507ee 0x224e1f480eb083a 0x342245dc13b15f9) (w 0x2ec18a48c181a6 0x236e0328b090d52 0x1cc21fac0eb07e9 0x7f425e48dd84a6)) (q (w 0x24d60a2849a925f 0x224c0a0804f17cd 0xfa446083450eae 0x1bb441a81d50eba) (w 0xc6c1c883970cee 0x2fc1f4875307ee 0x322a1a2c1d50eba 0x30c66786ed0706))))) (q (q (q (q (w 0x1d2c41a8371068a 0xd1407588c0868b 0x21fc6064345906a 0x107422083410707) (w 0xfa4460864301d6 0x4aa1a2c345106a 0x22c126805b1856 0x1d2a02dc14101d6)) (q (w 0x27bc37482bd1176 0xd1421387530e0e 0x1c1c02d824d9182 0x17433b86ed00b7) (w 0x1cc41a9832d06b6 0x2fc213875313f2 0x1ba61a284290eba 0x130c09548358c82))) (q (q (w 0x16c075808b0682 0x1bb40a088351182 0x1d2a02dc05d00da 0x16c07d88358276) (w 0x16e1a284270ea6 0x262c17089990cc5 0xa40fb82330262 0x64c5158bd1011e)) (q (w 0x16ec43f8757181a 0x4d406c84250b36 0x240c07b832d0dda 0x1cc40378079021a) (w 0x1d643a686e900b6 0x2fc213875307d2 0x16e1a284290eba 0x4c41dd810105ed)))) (q (q (q (w 0x50420c84150256 0x174052410d811e 0x3641fa80f700f6 0x21b44d340a58282) (w 0xfd603d8a0b05ef 0x3fc08083410dca 0x434052812b084a 0x18141f48707011e)) (q (w 0x4aa20cc141068a 0x3212052c141014a 0x23446081f300fe 0x21fc2f380a50116) (w 0x50420c8c0d0206 0x1bb41de83e90e0e 0x109c3a9805b0796 0x7e4182405b868a))) (q (q (w 0xba401f88bb014b 0x4e43fe44198276 0x36420c874a8dd3 0x109c3a987590e9a) (w 0x23c26147fd868a 0x2334261c131025a 0x3e4031874d1412 0x1ba43768835179e)) (q (w 0xd1421387530ffa 0x1ba4376814100b6 0x21fe1a284270ea6 0x19dc1ac80471a79) (w 0xb8451948938796 0x18fc0a084c3077e 0x402380c906b2 0x2c407787590e9a)))))) (q (q (q (q (q (w 0x166c08683828003 0xd5c1de832d084a 0x1bb40008d3d06b6 0x3bc07680b71126) (w 0x1d3402d87fd10fe 0x1d4c05f860507d2 0xd14214875d084e 0xf6417b80a88003)) (q (w 0x3ac045812b0202 0x9340a080810e0e 0x190433b40018002 0x4e403680fb0186) (w 0x1d4c05f80010dda 0xd14214875d084e 0x183c10f8cfa8003 0x22ec4358823109a))) (q (q (w 0x1d643a6874b05d2 0x190c1df8381089a 0xd1421387530002 0x16c41a849280b7) (w 0x109c3a98001089a 0x7e401f4001868a 0x43600084e280b7 0x21ba126ca690ebd)) (q (w 0x177430b82b10462 0x412687608463 0xdc46d8a3c849b 0x209a158c3e90852) (w 0x29a17bc10d084e 0x10941ec808100a6 0x36402e86ed04a6 0x3d407d8ccf0e62)))) (q (q (q (w 0x16e406188c11206 0x1d4c09d80010ec2 0x1d2c1f4837105ee 0x23740534345821a) (w 0xcb40278053114e 0x1d842dc83e91626 0x2fc33b86ed0002 0x1c1c08682b10eba)) (q (w 0x3e45288356814f 0x1b94057838389d6 0x235c3aa869b014e 0xc9419383970722) (w 0x11141a289ef0636 0x1d3417b87530276 0x1d842dc83e90eb2 0xdc41c080bf0002))) (q (q (w 0x1c1c08682b10eba 0x3032053c74b049a 0x1d84126c3410e46 0xfa458980a70002) (w 0x43400087610b72 0x94c0a08868868b 0x229c1a98731077a 0x26846064371865a)) (q (w 0x1cc412987230282 0xdc421280d911e2 0xcac01986770dda 0x16e41f489ef0636) (w 0x4ec05380010ec2 0xac43ae80bf0e96 0x23042578707021a 0x1a6a019c753068a))))) (q (q (q (q (w 0xc6c05788d70706 0x230457c89ef0dca 0x16e41f487590e9a 0x1d2c09d80010ec2) (w 0x434158875d017e 0x93421240af8e0e 0xcc3aa80af01d6 0xfa43a98447088a)) (q (w 0x434118875f014e 0x1c1c00087610b72 0x178c20d8af28067 0xcc21382f700ae) (w 0x43b085b907d2 0x1f5a019c10d014e 0x105430e405785d2 0x31c6a040a78822))) (q (q (w 0x31c00f8220815f 0x233c07b401f91ea 0x9362688460821b 0xbde1a383b11489) (w 0x1f6193807d0735 0x3745b7848901f1 0xdc60d78794868b 0xe0e395815119c1)) (q (w 0x154a1cdc06f15d5 0x10cc432441182fa 0x183430582190752 0xe342f589cf0602) (w 0xb1c42a85d11526 0x85c1c3882e882b 0x285418383030bf2 0xa94626441b8292)))) (q (q (q (w 0x163c2f985f7054b 0x2c2c5bc840b0436 0xab405c446181c6 0x4ec079868105e2) (w 0xd3c61384950cb2 0x2ddc4ce821b16be 0x218a05ccb6f08aa 0x21542fa8c41071a)) (q (w 0x17442fb84330ba2 0xab64b687eb0752 0x3082178c51305f5 0x29ac68842fb8b2e) (w 0x6bc54386de8987 0x138e008800d002a 0x1424289c5031161 0x11cc57080188aa7))) (q (q (w 0xc0c38b8135026e 0x138c3958a6b0986 0x5400680110e16 0x8a444a458f85c2) (w 0xc0a320ca1f12a2 0x16e4390464381da 0x124c2228b2a8d03 0x7c2390cb950922)) (q (w 0xa623ebcbbb110e 0xb244de821f01c6 0x1d343ac82ad0582 0x174441283a905d2) (w 0x1ff6664875f0ea2 0xb2418081fb0be9 0x150419083528603 0x209e29486990746))))))))) (q (q (q (q (q (q (q (q (w 0x312445183870715 0xe8c60786248717 0xf841f1882f104e 0x1b3c532840f0812) (w 0x199c3348663171e 0x1fac1118a64904f 0xbc626882f090c7 0x25aa434c0d718d9)) (q (w 0xfbc69d486b8a22 0xee624083b890df 0xa921f8c5bb07e1 0x14a44de42a58a4e) (w 0x222e197888a90ff 0x2ec2449c5071455 0x31412e48c183ca 0x23361738c9a84bb))) (q (q (w 0x106a46bc4fd13c9 0x25c43b3441b93b2 0x140c3e648db8f56 0x253635b87e091bb) (w 0x327a233c46719a5 0x14dc15c496b8bc6 0x25de1648a8a92e3 0x13c24c1c47313f5)) (q (w 0x16dc2d18895044e 0xdac22c878c844f 0x21e24c7cbed0dba 0x266616582b903fe) (w 0x26762e984330bed 0x208225cc1f70971 0xd0c43542a7854e 0x16cc25580770026)))) (q (q (q (w 0x21ae28e8b149043 0x295a4d3c46d0939 0x11b460249bd87b6 0x270416d849c937f) (w 0x1e840d787cb085a 0xb6c24b8b1885b7 0x6bc3e5842d0726 0x1f2c2168cb90f42)) (q (w 0x20fa16dc7a1035e 0x310c604439388d2 0x127c16d899307aa 0xb6e16d814308da) (w 0x299224bc3a51399 0x341a4e0c3a30742 0x2a44368251182a 0x27260d78746938b))) (q (q (w 0x273610d822309c9 0x4761ac811d06ad 0xc2e3af8c830615 0x34e42d281210c2d) (w 0x11ac21585b5083a 0x23442bc8498939f 0x11ac2da86130856 0x13a409086188af3)) (q (w 0x169422088d112b6 0x11ac21589cf0af2 0x1106215846b093a 0x1c02274c8750e8d) (w 0xc2c58c457980da 0x1dd421688d50fc2 0x1d1c29184e90536 0x311c58287cc8617))))) (q (q (q (q (w 0x1f32274c42d0616 0x1ea445f8875988e 0x1f32220c7e10882 0xfa440e8b05037a) (w 0x10b417484e90f52 0x10b418584410616 0x64c3f741bd8eea 0x136c40f430b8a0a)) (q (w 0x38c42784550883 0x764171803e89d3 0x158425d403f83c2 0x178c23c861683c3) (w 0x13cc02982348977 0x1092029c511034a 0xfbc2dd847704f2 0x9561148254834b))) (q (q (w 0x9e605e801f1979 0x67432e86dd1775 0xaa45b1833b0d1a 0x1a343eb42a985a2) (w 0xba42e8896d0582 0x9e40fc82a903f2 0x221c05e841901be 0x22ec174899f10ae)) (q (w 0x13f451042a98276 0x272c29288ae8677 0x9c05880df0c56 0x1094196839b1206) (w 0x52450a8491089a 0x1d343ac875d017e 0xcc1f480d90276 0x2fe00087610b72)))) (q (q (q (w 0x2fc2148b3d07f1 0x155205fc13b07d2 0xae2107c20f0732 0x212a1ccc53b061a) (w 0x218a30bc455088a 0xdcc36e465d88aa 0x13ac68b835886e7 0x157c36986d50cca)) (q (w 0x2c5c3bf849c8faf 0x104c10286408eff 0x1c1c2b0896b0c32 0x1fbe1a489368c83) (w 0x50c24e8b171001 0x20763ae8801885a 0x256c3bf80d91a29 0x41f484270ec2))) (q (q (w 0x3e409a849e8eff 0x25ac209847301c6 0x212e037877f0ea2 0x65425686331731) (w 0x212c3ab878f16be 0x1d44286874d0ec2 0x261a0cac06f0efe 0x2d7c4b286330732)) (q (w 0x1d643ab878f094e 0x2eca431c50d0e9a 0x18b44c7835f143a 0xc7450e835a917f) (w 0x2cc330899a91a3 0x2dbc1f180f708b2 0xcd419088bf0a62 0x263c2e8807913f2)))))) (q (q (q (q (q (w 0x2ce286806f11a2 0x215409b853b0599 0x116433086a31146 0x19f429880f91a36) (w 0x1d343ac88d1131e 0x278c2598668859b 0x263c05982cd0ce6 0x6542e8886309a2)) (q (w 0x2344242874d0eb2 0x1bc40e877f0ea2 0x29d43b040b38a1a 0xf044e082cd8dda) (w 0x1d44059832f06b2 0x2ce037850d0efe 0x6da259c83511e1 0x20640b184a5177e))) (q (q (w 0x38c25941638a1a 0x1d4a059c0b30ea6 0xefc1e089c1059a 0x1d6420483e10d36) (w 0x1004664875f0e9a 0x1d4c22c8194859b 0xb341d08bb90d36 0x1bc1ac874d0eb2)) (q (w 0x65628688a7063a 0x18fc31280c900c1 0x1d345ae8633032a 0x13443c740618a1a) (w 0x65612885fc8193 0x81c2e88af50e95 0x289c61a81e0859b 0x81c3a88b250ec2)))) (q (q (q (w 0x145c3a588010ea6 0x18cc0b543c183aa 0x195427f84a70e5a 0x1d645078a6f06d6) (w 0x2aec27f84a70e9a 0x1d4c3a582070276 0x114c248416b9002 0x129627580f88813)) (q (w 0xdac34d853116be 0x5ac18e83210812 0x4ec3a687591576 0x5ae3a588010ea6) (w 0x4ec5af8d190c59 0x1d64223836b0e96 0x1d4c0b584450e9a 0x13fc31982071002))) (q (q (w 0x102622986ac82d7 0x7543a8878f02d6 0x1d2c40087530276 0x5ae1e087570eaa) (w 0x30f41b38c6112dd 0x7563838af70976 0xa740ea82e10381 0x1d820eac0e31566)) (q (w 0x81c3c781d5164a 0xf043a588010ea6 0x15245aa41d582d6 0x1c1c23f8ad112ea) (w 0xb2449d43678a3a 0x114416688550582 0x1bb41b387610922 0x12541de83c50796))))) (q (q (q (q (w 0x20043a9813b0e9a 0x5ac1e087570e96 0x81c0ea87510066 0x1d84592875082d7) (w 0x81c0b585b10b6a 0x5ae40087530e96 0x17da0eac1870571 0x81e2e888a3054a)) (q (w 0x23fa03cc50f00f1 0xf6c24d42a580fe 0xd145048902859b 0x285442587530276) (w 0xcb4059833502c6 0x15843a6806f00c2 0x5ac3ae8cc90ebe 0x2fc47840618ea2))) (q (q (w 0x1dfc3a9874b0276 0x22c37240b380de 0x58e20d8494817f 0xcb43c788f90ea1) (w 0x111c4ff848e868b 0xf06173862886cf 0x106e1968bf10f1d 0x2d643ab85b700c1)) (q (w 0x1d2c05987510ec2 0x38c3a8448f8e62 0x10342768bfa8967 0x1d5420d84b30616) (w 0x1d740598751091e 0x2ce3b0816b0e62 0x22645eb849710c9 0x1d645a5865d08aa)))) (q (q (q (w 0x1d4422a83670e9a 0x2c9430b85d10002 0x1cc43ac80010ea2 0x8c2059c7530166) (w 0x43b085b908fe 0x5ac3ae87071992 0xc2c059875e8617 0x134c27487888167)) (q (w 0x106e69686aa8617 0x2cc3ab85191a05 0x33243af87eb0836 0x1d4c000875108aa) (w 0x338a20dc16b0eba 0x1d4420d84fb1a06 0x5ac3ae87530002 0x114c0718d368837))) (q (q (w 0x2e45ae448f8ea6 0x3e42e48bcf0c5a 0x1d343ac84e101c6 0x2af424780b30356) (w 0x1004664875f0ea6 0x118205cc16b0eba 0x1d6405c848b0276 0x1004664875f0ea6)) (q (w 0x1d4c30a816b0eba 0x118641a87528173 0x282464380c916b9 0x3e407a8bcf0b92) (w 0x38c05c844708c2 0x2cc0d5874d0eb2 0x1d742008cc90ebe 0x321a05cc75302d6))))))) (q (q (q (q (q (q (w 0x39431683e31296 0x4ec01984908193 0x2e43a887530e96 0x16e4383823081cb) (w 0x394226841b0ec2 0x2fa230c0b90ea2 0x20403e89c511ee 0x106c3b08707181a)) (q (w 0x14bc29b8431089a 0x3944ce8141057a 0x1f42b3858680fb 0x94c48c852f0a6e) (w 0x1d641e283cb0dda 0x106c3b080b30e9a 0x39430a83a1077a 0x1d4401984610ebe))) (q (q (w 0x1ff203ec7530172 0x1d7c4b682990326 0x43a88cc901c6 0x5ac3ae874b05d2) (w 0x2c2c3a840b38e62 0x2e603e844d08d6 0x1d54037877f00c1 0x1f405c86410a22)) (q (w 0x1d842db87310e96 0x342c66440618166 0x2e603e816b0eba 0x18405fc43d00f9) (w 0x18605987610ac2 0x26bc3a8832d16fd 0xa642ca80d901c6 0x141405f87f90526)))) (q (q (q (w 0x64c239816b0eba 0x169449c40bf80fa 0x1d4414985b916fe 0x364071832d0b2a) (w 0x155c5d484e509be 0x14140c9807d017e 0x1843ab816b0eba 0x18639880b30ec2)) (q (w 0x1f423583451019 0x5ac3ae8ce30b72 0x1c1c4ba40b38eae 0x2fe2dc807d08d6) (w 0x7440eb804d0351 0x396127851f02e6 0x2fc07280b30ea9 0x155c030816b053e))) (q (q (w 0x338c18f40b38ad2 0x1d443ab807d090a 0x2cc05fc16b0eba 0x181405f40b38c0a) (w 0x14dc01985f2817f 0x178c61484130b0e 0x16e430985cf0bca 0x2e43af80bf08d6)) (q (w 0x18403e87070166 0x2ce5b086848067 0x3324071875f12da 0x40b5875d0ea2) (w 0x1d5c019876105d2 0x43a840338e96 0x14643a582e90eb6 0x1d82000c0610066))))) (q (q (q (q (w 0x18401980011306 0x31ca000c07d0e0e 0x2f645bc403381be 0xed4203406181c6) (w 0x2e62f382ba80fb 0x22b205fc46f1885 0x36c54240e58712 0x6a62eb878c82d7)) (q (w 0xaee25585111551 0x176412f82ed055d 0xbee17d89c2868b 0xe864a7870d0515) (w 0x27da1dac32b07f9 0x11ec4d244078276 0x106e21f887a8827 0xbc2218c31b1105))) (q (q (w 0x3bc0db42f18ac2 0x36c06f87f30442 0x64c4408ac705da 0x664119822488c3) (w 0x876177821d0ab6 0x277a112c01f1315 0x5840df447b8586 0xa9c10d8c8c837f)) (q (w 0x1872247c297052a 0x86c64444b389f2 0x134e12c8807052e 0x1e72270c1af0f41) (w 0x6bc3cf44e9835e 0x120e223848289db 0x194202cc0590b11 0x307c5d744f9818e)))) (q (q (q (w 0x17f6315856999e6 0x2a4a30ac0c31985 0x6f43db46178b22 0x18fe63a874e837b) (w 0x9c2320c2c90cd1 0x11f421246178c2e 0x1c0004651867e 0x15842d18bdc8cab)) (q (w 0x46a351ca910cfb 0x143439b46ab917a 0x79412588a48d5b 0x22ac19788268dcb) (w 0x15a634c85688ddb 0x1c1e2b1833f09e5 0x211a356c2c70d59 0x315228dc51b0b66))) (q (q (w 0x211c000470d8342 0x83610685548e63 0x155613280cf0511 0x225a3a5c2c710a5) (w 0x23940e9474d8276 0x1f843a682970316 0x211c000857704b2 0x1d362278b368aef)) (q (w 0x4ec01585770e91 0x16cc56687b901c6 0x145c44787ab0eee 0x1ee409d80e311e2) (w 0x145c4478acd0f56 0x4622bbc7770b66 0x466042811b023e 0x39e0738335081d)))))) (q (q (q (q (q (w 0x2b9a08fc1770741 0xb1c0d647518ada 0x2f416581828ea7 0x4a452a418384de) (w 0x9be17487528253 0x4ba3aac479144d 0x44a097c08d05ea 0x3fc097889b117a)) (q (w 0x19cc29240cb8196 0x4be0078be08227 0x1b8c36f889912a9 0x18ba17ac32d062a) (w 0x210c4458abd0672 0x1d0439987470dd6 0x208219cc0e3017a 0x44a292c563187a))) (q (q (w 0x2d02089c8af0582 0x172e4dc80d70b96 0x222339ccc10f39 0xea440a46378c6e) (w 0x1d660c58a788eaf 0x4a228dc51b0001 0x254409a80d5117a 0x168c2d58b230dca)) (q (w 0xbc454885610d46 0x145c38b80010c0a 0x1cec03586f700de 0x1da4214879d01c6) (w 0x27b2094cb05085a 0x1c5c25586e5117a 0x13bc1e988e08dcb 0x4d437280591796)))) (q (q (q (w 0x1bc28b85b31646 0x1ac37b80011266 0x10a43ce80e30e76 0x25f4582842d0ed2) (w 0x1da409485770ba2 0x166582842d0bd6 0x165c1308c211411 0xacc5964129817a)) (q (w 0x47c560817718de 0x208fc4ab0576 0x10b438b82b3917a 0x25f45e54597960a) (w 0x20cc52580d70dc6 0x17443b4870d0b2e 0x145c14d89310aee 0x16cc0008b05085a))) (q (q (w 0xeac106858481af 0x9242b288c106da 0x3541428597029a 0xa6c08f80d70b56) (w 0x42d985eb00b2 0x10b428b84290e2e 0xa6c1eb4059960a 0x402c81bd1266)) (q (w 0x2c1421684290f3a 0x784681857680b3 0x16458289330b86 0x98c15b80b881af) (w 0x149445e81f307d6 0xaec55a84e70aca 0x10a438a8cc10956 0x16458280010b66))))) (q (q (q (q (w 0x2e628d80d70a2e 0x4585847f0ce5 0x146c05c82e1090a 0x289c226860505e2) (w 0x2c443ba40d780b2 0x4399866f000e 0x35c2bb82e100b2 0x4ba003c0b90a36)) (q (w 0x25f4003411f8026 0x1e06b85770ba2 0x1c55a84290ce5 0x146c2428b050002) (w 0x10a43d4400780b2 0x43378007160a 0x1c22a8b0a800f 0x2e417080d70aee))) (q (q (w 0x85442b400780b2 0x6c437e40598cb6 0x215c07d82c5110e 0xba442c8303057e) (w 0x1d9a05cc2590276 0x1c135814b18e2 0x84c00f865a81af 0x24cc14e81ab0a9a)) (q (w 0x1c13580bd09a2 0x37c3b3813b10b2 0x1c5412c80d701b6 0x35e003826b0296) (w 0x52c06b842d0f39 0x2206bc00704d6 0x24cc53c829d0762 0x237c114822b0a2e)))) (q (q (q (w 0x324c11887830ade 0x9ac0a587150b66 0x35c2bb85dd000e 0x230a004c4291532) (w 0x2458240d7941a 0x9640c182968013 0xa744928ce6825f 0x7843aa8481182a)) (q (w 0x2a444988561144e 0x28fc38a800704d6 0xb1c57e414b8a2e 0x1d9c0c1c13b029b) (w 0x1ea4003814b0aee 0x28fc4d1879d0012 0x52e06280f48013 0x2f433189e916b5))) (q (q (w 0x9640718297031a 0x78668680088363 0x8361658c3f0be9 0x6c612c8c230361) (w 0x198a114cc830ed1 0x2f4611885313d2 0x247411442b784b2 0x242bb81e1000e)) (q (w 0x2f1c35141e18a2e 0x1e00481e1000e 0x1e7a004c29b0001 0x33c3c341e188da) (w 0x3ac36842298536 0xb8c1e0429b81d2 0xfbc23b844285e3 0x110e46780f88783)))))))) (q (q (q (q (q (q (q (w 0x1baa273c4751821 0x30f41fb45178cee 0x3e42e480c88a37 0x3da064c0e3179e) (w 0x3362034c069018e 0x2292c83b083e 0x281c44380df04f2 0x215c4cf88bb0832)) (q (w 0x1d0439a82a110e2 0x1ccc09d86050b7a 0x28c0278d3284f3 0x28e03e807f11f6) (w 0x2b20eac1d50e85 0x2cbc60840ad87b2 0xc9c6428a248833 0x50403d89ef15f2))) (q (q (w 0x8c453484e68adf 0x139e2dc87050d9a 0x22bbc13b0e65 0x35400045979932) (w 0x170e39982c70b67 0x28b2339c3d50931 0x1d2c3a346a388fe 0xfa41fc80c30e66)) (q (w 0xfa44db46e58852 0x1b9637284290002 0x3e402e89451191 0x1c14071837d0e92) (w 0x204399813b0002 0x124c1de8a950dd6 0x1c3639c87330276 0x7d404288e90671)))) (q (q (q (w 0x1c145688a2f1136 0x4ec37287390702 0x242c22685b10e66 0x1b9400085b30e1a) (w 0xd6427f873c810b 0x13ac1fe8487064a 0x329c34d83df0bee 0x1cd4445894b081e)) (q (w 0x2d7c19983810e82 0x14c427588f48e1b 0x1d0439a836b0d36 0xefc20245318702) (w 0xb1c38685310fca 0x1cfc5af87330276 0x1ccc09d8abd000e 0x14c639a84ea880b))) (q (q (w 0x1bac040814117cd 0x2ee424983bd013a 0xe043a087350a62 0x4ec183805d01ba) (w 0x3d407d8733058e 0x30c06980cd0d8a 0x214399813b080a 0x21637287390e8e)) (q (w 0x304204ec2c710bd 0x16d43548a8908ee 0x53400040dd87d2 0x4ec06e80eb1562) (w 0x11fc15840dd8e66 0x21406e87490e0a 0xb8425d40dd8e8e 0x170c399813b0606))))) (q (q (q (q (w 0x42c09844058b62 0x1b1404a8bc70266 0x16cc24080d3019a 0x25639c84051822) (w 0xb9461b84831695 0x1d242d9853511e6 0x1ce407a80d9012a 0x30c003873f0e6a)) (q (w 0x37204ac7330276 0x1d1c04280950852 0xddc23a80c0812b 0x33623e8c108183) (w 0x206ec0951479 0x1c4c39f410b84ca 0x1242099c44d000e 0x4cc39c4265888a))) (q (q (w 0x242c508413381ba 0x13aa202c7330e92 0x1c39f873516be 0x159c1e9869088eb) (w 0x1c1423a835909f6 0x16c4003873f0666 0x1bac4bb833888eb 0x37439c87330e8e)) (q (w 0x30443f8848708ea 0x222c34d84050e46 0x1cfc3a0873501c6 0x37439c8085000e) (w 0x15dc3a38447088a 0x1c8c48584908673 0xb8457b44059822 0x23cc3a48bbd08eb)))) (q (q (q (w 0x37439c8085080a 0x2682241c5770672 0x1bac10182090282 0x30542d3862f0512) (w 0x2bdc3098a2f05c2 0x1d0439a85b10ace 0x2222101c7330e0a 0x120c00082031216)) (q (w 0x4cc0428733080a 0x1d1c04a80dd0e72 0x1aaa042c5770672 0x6bc3ea409581aa) (w 0xccc281884e81ab 0x2a4c0fb8c1881bb 0x4ce1628187060e 0x2101c2d90001))) (q (q (w 0x5c4000417b82f6 0x9a6135826882e3 0x2143c2870001 0xa1400042d98fd2) (w 0xa261448000850b 0x2145c28b0001 0x33c00040d181a2 0x9f613e8000819f)) (q (w 0x20bac1750001 0xb4c000426384c6 0x5de0bb800085a7 0x20bec17d0001) (w 0x9ac14e417f82fe 0xa7e135829e853b 0x6220c0c26b0301 0xb74000418984d6)))))) (q (q (q (q (q (w 0xce6465800085bb 0x2202c9530001 0x1ca40004483932e 0x15de4f580008a63) (w 0x22e1c9d70001 0x299c00046138e22 0x1a4659980008c5f 0x13da355c79b0001)) (q (w 0x251400044f784d6 0x1c4659880008e1b 0x2b3a337c66f0001 0x2964000471384d6) (w 0x1ca644d80008e2f 0x239ec8290001 0x9ac5fe4743940e 0x1d761358c528eab))) (q (q (w 0x21eec26b07b9 0x7bc000475f93da 0xb5616a800083df 0x23b0c8690001) (w 0x9ac38446318c62 0x1c26550800084d7 0x2093c1270001 0x2aa400044118822)) (q (w 0x1e1e52680008eff 0x23c7cb410001 0x155400043a18742 0xaee15d80008aab) (w 0x2065c0cb0001 0x26dc00045cb8b96 0x8a611480008f37 0x1faa000c0950001)))) (q (q (q (w 0x2562e8860b0eae 0x1d5e4e0849706b1 0x25223f2c98b01ed 0x1fca3f4c51d17ea) (w 0x31c54247f385da 0x2f8c3f982ed04e6 0x36c0c982591102 0x31c0af47f981be)) (q (w 0x1ff6559879e82bf 0x20062e28d2b0b99 0x17962f282630b5d 0x205613182d30511) (w 0x146e21383e90a35 0x1902392c5b90e49 0x119460246418582 0x20760ac89f488cb))) (q (q (w 0x1b1c31586330a81 0x24ec31486670a5e 0x136c0cd825f0716 0x25b42ad8299052a) (w 0x18ce28187eb133e 0x215415c899d19d1 0x20a60a18b809043 0x1e263c48d05081d)) (q (w 0x1860c980611751 0x38c3ad86070f11 0x12e60fd84b88f13 0x1172419cac312d9) (w 0x183421d869d0d72 0x2c745c246b98b32 0xfc241ac60317ca 0x211e5f284270e16))))) (q (q (q (q (w 0x1dcc284841b0ed5 0xef403c484b800e 0x1bc07c81350936 0x126e236884680f3) (w 0xa1a423c5a1050d 0x36456380f70186 0x2fba427c41d194a 0xf24011486382b6)) (q (w 0x1bf2044c2430112 0xad615a8c1d058a 0xc0c63882a705a1 0xe342a043c985d2) (w 0x1c86518872090d3 0x2b4a43dc2ab105d 0x30ba444c7ab01b2 0x88c44042f185e2))) (q (q (w 0x5844344223843e 0x21a60ec88410a66 0x47a44bcc630f3d 0x7ca08fc3ed07d6) (w 0x12041dd890d0132 0x5f426743eb8ace 0x136c432489b8a92 0x2264439881f092e)) (q (w 0xbbc223844516f2 0x115405e8bc11146 0x110441e481f81c6 0x11540718b791132) (w 0x14140304441818e 0x167438c406181c6 0x185e16386168e33 0x2bd241ec5110d6d)))) (q (q (q (w 0x174407182e90166 0x1d7a452c9c90167 0x272415e82c7107a 0x2084453c8a50e7e) (w 0x272439a87410286 0x22ae22a873b08b6 0x30420eac1d50605 0x10fc60848ad962e)) (q (w 0x149641d8cd90a4a 0xdc1fc80bb1975 0x16ec133886f08c6 0xfa4382883b0a4a) (w 0x4d416640bb884e 0x1262086c0f5021a 0x322a133c3d5084e 0x99c60842cd879e))) (q (q (w 0x432133c46d059a 0x364133846311ce 0x24d2086c42707d2 0xd5c1a988cf077a) (w 0x107419683f70636 0x43405d842707d2 0x336c45640bb88da 0x11940a38418821b)) (q (w 0x2ba4591805d119e 0xe340c386ec84cf 0x215415c82e51156 0x99c3a485d1114a) (w 0x1d0411b82fd042e 0x2ec39c89c90e6a 0x1bb2133c2e10e66 0x29d443842cd8ba2))))))) (q (q (q (q (w 0x99c18381370dd6 0x22ac3f542678e66 0x4dc3758a750e92 0x1ce44e482670606) (w 0x1ce2133c7330176 0x20ec39980bb107a 0x952172c26719b2 0x2ba46028a1f040a)) (q (w 0x17c42b083b10756 0x3364172874917e2 0x2ec13384fb1076 0x1cfc41d831e84ab) (w 0x121430280bf0be2 0xb1c15e81430ebe 0x1ce44e4873304aa 0x229c3a442678176))) (q (q (w 0x1ccc0a1825504ce 0x219205dc0bb0e72 0x4ec20442559022 0x99e05d873b0e66) (w 0x3e4020c0410c59 0xdac071840f179e 0x2dbc2488b95088a 0x4ec4e487350e82)) (q (w 0x99c05d873b0e66 0x80c0bd828885cb 0xeae0be828882f7 0x4cc0628a850df9) (w 0x233401f825911c6 0xc61998030807f 0x111c5dc80c906d5 0x9845ae80310292)))) (q (w 0x3e4031803f1412 0x1cd43a080f5179e 0x99c399813b1392 0x2ec39d82e5089e) (w 0x3181c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,783715406342881332),(2,1324114371378741267),(3,2040039),(4,136901614182452),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,3557031941),(16,11953958589105986699334),(17,360305563516649477),(21,17047003262),(22,262151),(23,68916446482411162749247630),(24,92367097618472),(25,163847),(27,14497235077),(29,7231862348606625349765),(32,15089756444153048276996),(33,110016861820443818581393452),(40,2617507847),(41,71939609694261269792940167),(43,572010483352412177),(44,21103563402292843658885297587980648452),(45,262463238002880245957528911894),(47,144294180267732053650733324581469654499332),(48,572023680042459177),(50,136904097587398),(51,29139809861637),(52,3556950021),(53,35736879546385),(59,1121522216464916676),(60,68010268680535662781603862),(62,15436669071),(66,1135044006570106920),(68,3390080791251400998552736499807782449195302917),(72,14430011413),(74,2576175536713659888931101622157374),(78,563000535318700052),(80,468430992672440327),(81,8486398587000874860689),(82,292768064733552672),(83,77078245444445487419154622),(86,7563957791725995524232),(87,1769950940997263366),(89,572025879065714753),(90,262472003489930288054682533909),(91,468427692728123400),(92,314468810276279053435795570694),(93,123706333405224),(94,67),(95,140202833731744),(96,9408947489558740271319),(101,77077212084472447358869556),(102,8228229759804418359336),(103,10000425012),(104,10000310324),(106,68177841971287),(107,119688342092277902438055995),(110,69827109380183),(112,66523675041828),(114,68727664648261),(115,6308945927),(130,609133602644441471966393999392),(133,12013690932),(134,8302007723949783515176),(135,16980418729),(137,170158797841034064484387025182408703287314),(140,923342939589288084),(142,11953958589105315053572),(143,14161658060),(145,115461874688036),(146,57177826205732),(147,118760410341428),(148,391841758306279428),(151,309517048311104395588531273732),(153,562985691106353184),(164,563000535318634528),(165,29139205799955),(166,572025876515299360),(167,74357129229057803178983462),(171,139103590449315),(175,29140413915141),(177,2535541388632694783153534759567392),(179,3984965149814423920645),(181,2150190453584585924434242635489284),(182,10773348923201055662084),(183,722988418703555085364703068164),(184,95119098552372),(186,92919806599220),(187,125905424130100),(189,801735851360952372),(190,125905692565556),(191,125905155432500),(192,774711505958502453),(193,572025878662881333),(194,1026915284316102788),(195,59927746158624),(196,1026915284114505781),(202,102266460979345),(206,10847144907794660253702),(210,70126220951344472684806312),(211,95668787273862),(212,13503588675189469831246),(214,292768064666509353),(215,16979533911),(216,4612163447820537733161),(217,2435204417556077133828),(221,468429890140889129),(222,138555176222816),(223,37782843027600637939752982),(224,47833453936662),(225,6912925758),(227,3837377684776531107872),(228,1013428677844189207),(229,8191286718314249896071),(230,14698610836),(231,4685941425714160476201),(234,122106193817080500771586080),(238,2751725575),(240,1026944425064693846),(241,1806001728584532012),(243,262473513614020486333089488900),(246,163422896224259110650398244873),(247,16980074548),(248,1652879341253935148),(249,102266259734690),(257,12684992564),(258,130857454665901),(259,38388006873149258003284014),(262,563017027187785773),(263,138554371768461),(270,572014334193319983),(272,3557064724),(273,7449518127),(274,1787965339506835479),(275,631425288912419899384035377314),(276,1121489226954858548),(278,9076838540038198648975),(280,1148557009710989474),(281,57181517258799),(287,14905446628856175140881),(290,468396903785209861),(291,8523409190731657134287),(294,311992023466418580665611681858),(298,2251609940124740697591378493325358),(302,3557064723),(305,12550823988),(306,563003286044237856),(308,102266595065909),(309,851272699623800885),(311,572025876515299369),(315,6493974569610130817159),(316,9334809175861540692008),(317,1031446924644434117),(318,103916265185332),(319,29140346839060),(320,1144040757645729833),(321,257511175171498902040569094152),(322,846777896961998900),(323,828760198978109492),(324,846774597487591476),(325,846777896022474804),(326,609136020754362200886062203014),(333,118207634505792),(334,12416516149),(335,16644513845),(338,936843840987472014),(339,4094124054),(340,4685950432364330491944),(341,572024229395554336),(342,314474552821518694062750154812),(344,136904097587362),(345,103915527094324),(346,9683585821446271112730386102020535652054009528326),(347,37782842842948655171092521),(348,69827377856572),(349,127008962355252),(358,95044101662881189357851291715007444287301977584812076),(360,37480611392548597437677612),(361,12685107252),(362,139099899183156),(364,101166680678452),(365,139103657795686),(366,16980090932),(367,139100905914530),(376,262473513872351464558688509956),(377,139100905013300),(378,574474001959604417141375287428),(379,77078245480472634096861318),(380,1139540459775164578),(381,5838807047),(384,563017027993190445),(388,80273342496835),(389,4685936918816468164630),(390,468429893160902701),(392,216060880781411),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,567510734566326359),(401,1459221259950268420),(405,125358017388676),(412,828760199582089268),(413,544994935452770372),(414,12027736550504854511622),(418,69823015378970),(419,117661570228358),(420,126457663250566),(421,126458200121478),(422,125908578574484),(430,37782953708079925550268453),(433,140204713099439),(435,563017030140936269),(437,15053020595190753755202),(439,923326993851793540),(440,68177841807427),(441,13540410107939457957927),(442,932334193106534532),(444,2150190453584585937947240675246101),(445,986377388634980484),(446,69825498636353),(447,119860593524899),(449,127008962273404),(453,572025879132741702),(455,37480722217145821701881905),(457,123709555400911),(460,4686036001857030864941),(461,66525151658025),(464,70126147123818736689381428),(469,8449455560357066211380),(474,1026936177452810372),(475,16711983319),(476,9408807865323961450646),(480,137453652074683),(481,1026879545892315177),(484,314474250589897146222717960214),(488,16711950551),(491,139104932397143),(494,584376917884746612275928170549),(499,1751949738842415122),(501,77078097735379410222416034),(504,8523395679932774629508),(505,463926291654320166),(506,62871005538427247334113413),(509,628945781760990156851004973196),(513,1121514511225331753),(514,1022418281489924148),(515,103910358917182),(516,53332153065504),(520,8449626711987856973876),(521,9408956492909435781240),(522,38388006918186353922916405),(525,1040457422635384896),(527,127008962699471),(528,1139547610225057961),(529,16980566252),(536,887265758219247657),(539,468430990658830343),(540,32040076413527476763377691),(542,140203706294335),(543,1040457422635385037),(544,4685909891718393954325),(545,92368640671766),(559,74357719601440902302318798),(560,38387305950939093246844969),(563,15101288656),(570,17114456127),(573,68725651234869),(577,14429610036),(583,37480611406061045452939286),(587,69827377619015),(589,127008694263872),(592,1013428677843878033),(594,1787965338097467410),(596,213861857525859),(598,906210194384796718875747663942),(601,631423777755140872551546732710),(604,468429893160804397),(605,140204243116222),(607,21104030004188964766231287831347085375),(609,734155465248219198),(617,2150190453584585937943940529537028),(624,1139537163924217958),(625,140204712419449),(627,1148557007630172200),(628,1139533865389334624),(629,218257487446025),(630,1139536064412590180),(633,1071984270166769830),(635,1139547610291699765),(636,262470492037476332792856092678),(649,734156016614973540),(651,6198754584293865455656),(653,1031448024357462222),(658,8043748782424346927144),(663,68726725271643),(664,14430011444),(665,68726724976693),(666,563003284097843253),(672,1639370194458083372),(673,1639378441399271468),(678,16979968162),(681,89618654371945),(682,103365100068916),(686,1648378493358686254),(687,1648386740299874350),(692,21103644591356310488466182758279225376),(695,968387179515617413),(696,9076838540037728886919),(697,1148555360443424943),(698,1144045712428351662),(699,9150431829659867054132),(700,138548129792009),(701,139103523110999),(702,126449676189737),(703,563005483121025065),(711,140200551669881),(715,15101255732),(729,1220660),(735,103907406004244),(737,1026936176379166772),(740,5838544903),(741,118759604920372),(746,68726724984891),(749,3837377684773577949189),(754,9408947487359112798260),(756,1148541614534877392),(758,4612172464368527114300),(759,68723839246372),(760,1148544913942167758),(766,21103644531931258745191346492688875524),(776,923341288442593425),(777,828760199649312820),(778,81920126361641),(779,563009331411722260),(780,140203706269886),(781,8191075029339883053191),(783,1751936540138848260),(784,5839142982),(785,1769950938648330244),(786,1787965337157812228),(787,53330676187144),(788,1751958533056086060),(789,1823994134176776196),(790,1842008532686258180),(791,569517405508717460693048934452),(792,968332750736891956),(793,2576175541247500705903234318172182),(794,4021858637960634998792),(795,1765453937969848326),(796,3350799),(797,572025876515348512),(798,468430992672219143),(799,2150185508171584551356817155145748),(800,15089999660526313381934),(801,292768064666263573),(802,1148555359436914878),(805,3318049),(807,3219749),(808,9076838533990616522902),(809,2662693),(810,1026874047126208553),(812,3252519),(813,252559716987521837668862312452),(814,572025878663061551),(815,1769972931565568044),(816,32040076413534073967444034),(817,1783483730447679532),(818,14499618272979467206722),(819,1819512527466643500),(820,1842030525603495980),(823,2072628),(824,108312969494662),(825,123709958062285),(827,57181114761233),(828,3837386693622905561120),(829,37480611406061045989883948),(830,140203236548798),(831,14462814842529937571886),(832,140202833797270),(833,269902968788186869195566759980),(834,5839044670),(835,3252549),(836,3318085),(838,572024229395554366),(840,140204712960052),(841,69825297129494),(842,563007134804353069),(843,14794766178158820032578),(844,14942340130748496445506),(845,14610298737421724516418),(846,1787978535861379090),(847,1801492083522560018),(848,1837518131762454546),(849,1148553159339507874),(850,3318097),(851,218259904036963),(852,136904097587350),(853,828760199313530932),(854,4612140919377510178857),(855,125352446599232),(856,37480611536681379444654146),(857,69825498570784),(859,1044962115666501697),(860,2576168106655572519401396382351378),(861,3318111),(862,80273342496875),(863,15052975561944064507982),(864,468425493906563080),(865,3285359),(866,756685010740740136),(868,1026900988382969956),(870,140204712845519),(872,80273342496832),(875,1134987379439861884),(876,1143994578694602878),(879,963850593599782998),(880,1035908187637710950),(881,1008886589873487968),(882,1135044009724805160),(883,16980336856),(884,6509740049),(888,139103723774005),(889,53332152950825),(894,262474118076930293647676858374),(899,1044962121573064870),(900,68915560921586090655121460),(902,1148515222631358516),(903,6014201575164118212649),(904,16980418612),(905,887303695867617333),(907,896305396288897076),(908,1148548762098712766),(909,125355265302633),(910,69825901371479),(912,551278538441917069414191843611657147613216),(913,2089179),(914,1148539965200187542),(916,1148513574035144756),(918,56630687858729),(920,1121531562716110900),(923,3837377668281373466665),(926,1112492474402766900),(929,16980049972),(933,68723839246356),(934,53332421566486),(935,2150185501824687082370019671310342),(936,1148544913673674942),(937,562985691710398505),(938,626467786025566774629265080373),(939,572025879132758024),(940,1148545463832068135),(941,1044962115666501694),(942,75566940541927566180040757),(944,1044961019980455988),(946,1117012568181407864),(952,1031448024357314720),(957,1071984270032773325),(959,1044961022799355956),(960,562985691710398496),(961,17114833069),(963,1130504672546816052),(964,1044962115666698327),(965,554003234286264358),(966,13503588686185123004494),(967,950360687451996212),(969,1116972980930379896),(971,108307264618504),(973,14497234996),(978,563003284902903825),(985,468412845562855429),(991,1139535514053419196),(996,468430992672546863),(1001,4058752127208035762239),(1003,20937592543553154054227870507455594514),(1005,11207688245),(1009,56631157776466),(1010,1787965337292046340),(1011,139105000063037),(1012,1139547610291929276),(1013,69827377741886),(1014,13503588675189469765710),(1015,609136020865056176677292982406),(1016,56631157776406),(1017,2576128482901691196567571035996166),(1018,1071984270166614182),(1019,5838733332),(1020,314468810313032923397092614167),(1021,1144039658134380649),(1022,9408960991559179599958),(1023,4686022491057880162372),(1024,1139547610493518040),(1025,51682885484566),(1026,139104060375188),(1027,4161183766),(1028,17114833132),(1029,1769619),(1030,495453140528439366),(1031,17114833084),(1033,56630687809558),(1034,102815344263220),(1035,1148544913472061602),(1036,55531914207237),(1037,1139538264443338948),(1038,743151120033816644),(1039,572025879401341015),(1040,314474552821491688408776982588),(1041,53330676531248),(1042,69827176415297),(1043,1416267479403036674224540755152299273803382828),(1044,15101313229),(1045,136905774579798),(1046,16980418748),(1047,262470492037476332793191841836),(1048,136903694934200),(1049,2576175537922954643422806941384748),(1050,139103322169532),(1051,69825498677327),(1052,468429890140667909),(1053,126455112474729),(1055,123709958062287),(1056,68723436593188),(1057,68723839295520),(1058,140204444549304),(1059,1112490274037334068),(1060,16845930644),(1061,1040451374515298368),(1062,69825498669118),(1063,4503229787094710662087051632254984),(1064,454896551270359060),(1065,4026966036),(1066,69827377725500),(1067,69823350833184),(1068,69823350849574),(1069,572025878327337013),(1070,9076816018191838306482),(1071,563000534983155732),(1072,8707908164912011403409),(1073,4021858611570007154696),(1074,274854729019115366590001463342),(1075,27204004155144888637243396),(1076,13429792686745225437225),(1077,136904567431383),(1078,936844940499099788),(1079,9076811514592278274183),(1081,8523702366),(1082,1135033558256771113),(1083,441403896880578610),(1084,4026966052),(1085,172883715272948064964789656042571206852640),(1086,103912238432364),(1087,4095636594410358423596),(1088,4161183782),(1089,463926291520200745),(1090,69823350874150),(1091,8523227183),(1092,76472860089317853753950231),(1093,53332153065494),(1094,8781695134059420057773),(1095,16712007895),(1096,6308945990),(1097,6912548900),(1098,1148555905367113890),(1099,8412679115214839783465),(1100,69825498636358),(1101,1044961020786090036),(1102,10133700616),(1103,12349366324),(1104,55528894308390),(1105,69827377856604),(1108,1148539963320828054),(1111,57177826205734),(1112,89618654216292),(1113,53332488495121),(1114,4538191810746502094868),(1115,8523726907),(1116,32038674262801896899411984),(1117,69825498456124),(1121,8523595835),(1122,9194176532),(1123,1139538264443338916),(1126,35737282281494),(1127,11275468809),(1128,563007134804582408),(1129,69825297104947),(1130,140204444549336),(1131,4464575992131244785671),(1132,53332152950804),(1133,1144031958868131888),(1134,1135033558257049705),(1137,3557081110),(1139,14497234965),(1141,47833453740054),(1142,1044961022799282309),(1143,71939646587759314225987749),(1144,2751725590),(1148,1108009218291196102),(1149,7674638263316085088398),(1150,5839044646),(1152,53332622442513),(1153,2751725588),(1154,139648782286864),(1155,14094467093),(1156,945863677914292274),(1158,1148553160883421371),(1159,69825297129531),(1160,120409141018772),(1161,109410601730128),(1162,1108009218291196054),(1163,35738154770449),(1164,311992929939422362203222278210),(1165,314468808874110320605791567888),(1167,436884902009708561),(1168,140194712707159),(1169,140202833805519),(1171,136904768676024),(1172,4058752127208035762198),(1173,139104932896952),(1174,936844940499099784),(1175,3984965149812410785837),(1181,314470321470415540720478142508),(1182,1148475086497046598),(1183,1842008535035191302),(1184,9076870067985173766183),(1185,572024229798355023),(1187,2545947948336170573830),(1190,76776087749504217673031745),(1192,140204511650014),(1194,127558852305022),(1195,1040457422433992870),(1196,495453140528439334),(1198,2150170653798176453410861072367660),(1199,8301827554674377588872),(1200,846767450393575557),(1201,544992186539229222),(1203,887266308109557768),(1204,8781650092566125265041),(1205,140203236532443),(1206,69827377872958),(1208,130300651741244),(1209,14905541226988338266156),(1211,68723839180817),(1212,1135032458745421929),(1213,544994385696464934),(1215,21103644601263457654040081686669410348),(1216,140204713124047),(1218,16711868600),(1219,2150190453584585897409895756611588),(1220,1148557009710989502),(1221,218257487486980),(1222,60480052568105),(1224,1013422626436186257),(1225,16980336855),(1226,123709488234656),(1228,69827377405997),(1230,68725852823612),(1231,507923),(1232,932341890627543180),(1235,123709555400864),(1236,1035953269560516713),(1237,127008023109777),(1238,10805051408),(1240,56631627399209),(1241,2147647505),(1242,5838807072),(1245,1117015317564457080),(1246,8301823051074750234764),(1247,15101255825),(1248,69827377635407),(1251,9298280535363259711612),(1253,14905446628855839596585),(1254,468430990793498671),(1256,32038895677780574549164076),(1257,468430992672809039),(1260,8389484636),(1261,571992890025566240),(1262,53881573187643),(1264,1117010915222388856),(1265,69827176046639),(1267,981902380337037398),(1271,14430011540),(1272,37480722203628425615786028),(1273,37480722203630075017445425),(1274,468430992873914404),(1276,57179973910569),(1278,32038895664264827462058000),(1280,1002768005627685544232784904196),(1281,170158797841034064484128716721079984373764),(1282,74357129229057803178737672),(1284,2435204416456364179460),(1285,7674638256168252850309),(1286,119688342092277903713206338),(1288,69827377741889),(1289,53330676514864),(1290,68725651284027),(1291,108308875231240),(1293,34637233782792),(1295,1148545463832150192),(1296,486445941273698372),(1297,468429892825489444),(1300,77078097870501145153880262),(1304,122408425186410819356295234),(1306,136903627784388),(1307,495453140528439343),(1308,16711868612),(1310,16711868564),(1313,122609976574016),(1315,572025877991931983),(1316,1144038011215790096),(1319,9076798001593969721415),(1321,562985690569449504),(1327,32947139744644019507281964),(1328,15436906723),(1330,69827377872990),(1332,17114833101),(1333,89618586804285),(1334,140204511772847),(1336,563007134804754509),(1337,139102583201856),(1338,17114603665),(1339,130307430326404),(1341,468430992672677956),(1342,468430992605569092),(1343,3837386691975785865248),(1344,56629211316271),(1346,2150190453584585924434242635448324),(1347,140204712845475),(1353,563017030878896181),(1354,6510329873),(1355,16980590821),(1357,15101264079),(1358,454892702778163205),(1359,68725986926624),(1361,7674638263316085088392),(1362,14698446996),(1363,563017030409134125),(1365,129757876101284),(1367,1108004270018969750),(1369,140204444524728),(1372,15101255828),(1374,563003285842878496),(1375,16711868585),(1377,314468809833471633322033012780),(1378,712771),(1379,56628405936150),(1380,139104932864184),(1381,53330676203540),(1382,136905708339425),(1384,17114579119),(1386,1148541614736162970),(1388,69823350849558),(1389,609133602644441471966393925640),(1390,1139528366153908310),(1392,123709957603473),(1393,137455464013987),(1394,8187830325),(1396,140202833731774),(1398,8120721449),(1400,139102583545977),(1402,69827176546369),(1403,17114456254),(1404,125908510998661),(1405,544996034964398118),(1406,69823350931488),(1411,9408852906269715611783),(1414,8560050449808729710601),(1415,136904768684247),(1419,123709555318944),(1421,139104932896936),(1423,1040491),(1424,562985691106394148),(1426,572025878663061569),(1427,74357129229057803783684231),(1428,563017029805056045),(1431,923334691372802184),(1434,563000534513369133),(1436,1144041864137384101),(1437,105007723020320),(1438,9999556640),(1441,1035947775090065607),(1442,262470492332655769768214151186),(1443,140195182403647),(1444,60480119693319),(1445,572025879535558743),(1446,1139538264174731440),(1448,55528894308372),(1449,468430988847120391),(1451,9335115478367810846884),(1453,5838807060),(1455,6912925715),(1456,499956188252192790),(1457,4094124070),(1458,495453140528414807),(1459,60480052568151),(1460,140204712976546),(1461,5460704671862159441990),(1468,6308945958),(1469,1148555359436914863),(1470,468418343120994309),(1473,53332421533776),(1474,15101255876),(1475,563017029805154349),(1476,1040455223477985427),(1477,69826371084375),(1478,69826370846742),(1479,2576128491667288936085707345477676),(1480,544991085618315332),(1483,262463237744553761983627837444),(1485,8412679160296561352741),(1486,123709756735703),(1487,69825095983126),(1488,136905774579814),(1489,1008926177124515936),(1490,262470492037476332790507159556),(1491,1139506374109200529),(1493,454892702778335252),(1494,9408884439714182652111),(1498,454899300049502253),(1499,8560329705974398263431),(1500,119687567288493311217205314),(1502,5838979125),(1503,9076870067985174806567),(1504,572025878663061566),(1505,8389484597),(1506,137454054760658),(1508,140203236565158),(1509,9076870068535266394247),(1510,9076838537839242788999),(1511,2147663877),(1512,544992182982221832),(1513,37480611406061045989908526),(1515,56631157776425),(1517,68723436593172),(1521,69822545518633),(1522,15101255813),(1524,1819512526996881452),(1525,7181320242),(1528,140203236565190),(1529,1148544363783618662),(1531,1148557008704381090),(1532,129757876101316),(1536,1819512527936544812),(1537,2150173131189928839054456693186604),(1538,15101313169),(1539,1135026966690889852),(1541,1148544911861424294),(1544,981897982156013608),(1545,140203236565127),(1546,140200551743650),(1549,148374577907780417635271600271236178001926),(1551,14905446628856040955950),(1553,562979093835259945),(1554,562985691710447648),(1556,102266461036706),(1558,139103523504316),(1560,79171347284001),(1561,140202699489344),(1563,292763115857379348),(1564,14496981140),(1565,468425493705162760),(1566,125908712800453),(1570,572024227247915055),(1571,6912925737),(1573,7181320245),(1576,9187307307257403064453),(1578,9076843046387410395302),(1579,123709554950289),(1580,1117016417612955768),(1581,15101190304),(1582,1148554259388268664),(1583,1139536614974103716),(1585,55529364168745),(1586,7231853341407437701252),(1587,4362256401),(1588,433309843793433652415088869380),(1589,9408956494009484279928),(1592,69823350874134),(1595,1044962114592628775),(1596,1116971880478679073),(1597,1112516666678870180),(1600,9187586560124268249257),(1601,69824827367477),(1602,120407261872268),(1605,15101255888),(1606,37480611406061045989883941),(1607,37480611406062145702838309),(1608,57181114777617),(1609,139104999555234),(1610,1010196854899879905402200621122),(1611,1013427577258508422),(1614,16979066932),(1616,837764099563708551),(1619,67625804152854),(1621,126451958227008),(1622,1076487319165960318),(1623,140201625485474),(1624,129757942767783),(1625,9334899235208362213412),(1626,572013781887393833),(1630,2150098845719558045365482201071620),(1631,433311053604868139712348897324),(1633,53330676359188),(1634,8412679160297299820596),(1637,3837215523849904463880),(1638,74357719601440902302277839),(1639,4362240017),(1640,140204712902818),(1642,1013431975841890449),(1643,1117016416606322808),(1644,125355600846953),(1645,123709756735648),(1647,126459139006569),(1648,139103724937380),(1650,1026943868463816800),(1653,140204712960188),(1654,9076870067984973611171),(1656,122105418783588687511167017),(1657,571992889958408224),(1659,8194355953691415560143200380420102),(1660,125358352932996),(1662,436884902143975441),(1663,32989308690452),(1664,459414994304696340),(1665,1044962115666583639),(1671,454892702644117512),(1672,53330676531260),(1673,69826370871318),(1677,38387158331941711203450884),(1678,16779034843),(1679,16980361435),(1680,140204243116195),(1681,136349106503689),(1682,129757943210147),(1687,5387097861545668386836),(1688,16980386011),(1690,76775497444674020832575662),(1695,8523427195233286537380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe386807b1341 0x7c121898b18cd 0x18a433586630276 0xc1c39a8741042e) (w 0x4ec0998535058e 0x1cca064c7330e76 0x1ccc29a80c905c6 0x21ea064c0bb0e76)) (q (w 0x111c22281fb0c76 0x2a4c09d8c45060e 0x9862e882c710aa 0x182a133c45104c9) (w 0x11dc06642e58446 0x7cc1098640819b 0x1a64080820903aa 0x111c08b811b06d6))) (q (q (w 0x278c411441984ce 0x2e1c1c3882f05d6 0x99c20c88a3092a 0x1c143a085d10c76) (w 0x72a1c3c13b0e6a 0x8243388c1501d6 0xe1c3a4811b0a62 0x1cec2de87050aee)) (q (w 0x120c2d987330176 0xc439c80cd0192 0x110a0e5cc11073a 0x36420b83eb07a6) (w 0x16e460a813107f2 0x1ccc09d83e90e0a 0x3342d980bb0e76 0x304404c80310e72)))) (q (q (q (w 0x111c2228698870f 0xe1c3a4885503aa 0x72c15e82030566 0x1c143a08c11073a) (w 0x1ccc09d80c90e6a 0x145a0e5c0bb0e76 0xc1c04982370152 0x33643628001057a)) (q (w 0xc9c1cb83910b86 0x72c298831b064a 0x1ccc09d83e90e0a 0x32424180bb0e76) (w 0x19da049c0310e72 0x1cec298831b0a4a 0x1bac01887390176 0x24e06480930282))) (q (q (w 0x13ec41d832d0349 0x233c33b83cb06aa 0x1cec01887390dd6 0x3ac30d40a98176) (w 0x2a40a0856f0d8a 0x2a9468e831b0b46 0x24c1bb84770206 0x16cc01887390906)) (q (w 0x139c3a340938192 0xc601887390126 0x1d1c05d82790e75 0xc601887490126) (w 0xe542fd85cf1049 0x11fc066874907ee 0x10a41f48733089a 0x1c1415880310e8a))))) (q (q (q (q (w 0x1d1437280310e8a 0x1e5c1fb40938062 0xf54467811f0666 0x127424c8145077a) (w 0x1ce4003873f107e 0xc43a2842d0126 0x1cec1eb80848153 0x1d1404987390152)) (q (w 0x16c411840a98062 0xc458d87448177 0x24e04987390af6 0x2a423881430219) (w 0x24c042873b085a 0x33fa018c0310e8a 0x2941814085857e 0x278c10a878a8127))) (q (q (w 0x2a62ad896c814b 0xa9c14c819713a1 0x11440340c981be 0x85c3a740cd9102) (w 0x43609d8d11060e 0x24ba0cbc7ff0d35 0x11c466a41a58402 0x9e661e83dc8397)) (q (w 0x1dca1bbc3af1999 0x31ac56843878842 0x320c3ef439794d2 0x1084393854d072e) (w 0xe5c21087a6872f 0x2a121c3c3870cde 0xba44cf86b90bb2 0x14dc0b488090f56)))) (q (q (q (w 0x2f419d89f514f6 0x129c3d18bb5090a 0x142453982591502 0x33dc60f864282d3) (w 0x2f4403899f0c56 0x3142df43978f46 0xb8c3d58a85101e 0x5a4190839705d2)) (q (w 0x2a043d18bb5017a 0x96425380a114e6 0xe1c276866f0a12 0x221444488e282d3) (w 0x173c2ff43af8e2a 0x33437e822315ea 0x203c3d582e9110a 0x9645da82bd057e))) (q (q (w 0xe5a1ebc7a314e6 0x236c1748215019a 0x31c1d78bf70f56 0x5a427083d704e2) (w 0x29cc12c81ab0e2a 0x6bc337838709da 0x2a6c4f34169870e 0x1b9c1ff8805072a)) (q (w 0x10b4616829d04fa 0x5a42bd87a71592 0x1bc687874284fb 0x155c2a58586870f) (w 0x1134174860f13ce 0x2b8469887ab18b6 0x1bd453a814507b6 0x13b41c382370482)))))) (q (q (q (q (q (w 0x16f4150803114e6 0x5a42bd816904fa 0xe1e2dc86a28483 0x13ec2868bb70061) (w 0xb9617782e4872f 0x15ba1d7c0670bf9 0x7402040d381a6 0x105200ec35b06a6)) (q (w 0x37c30f404185d2 0x26644b943d781b6 0xfbc5e243dd85de 0x101e174840687d7) (w 0x10562a2851d16ad 0x9f2203ccc5080e 0x105e0d58b1b0b7a 0x105c018810f02d1))) (q (q (w 0x105e5cd887882d3 0x5a43ce88970ca9 0xaf465944198a3a 0x19542538b9b0832) (w 0x1e8427d851d0f3e 0x6ac0b4879d000e 0x14042538cb28833 0xaf40b080070f42)) (q (w 0x1fa459c8712883b 0x10560038ceb082a 0xaf420a841d0f3d 0xeba20ac1ab0832) (w 0x13dc20b441996a6 0x1eaa20ac4150356 0x1e7432a84070d22 0x101e20a81ab02d2)))) (q (q (q (w 0x1e8420381591125 0xe44244407800e 0x203c59c8189006a 0x1c15e882d0bfe) (w 0x19bc20380310a46 0xd60ac866f10f2 0x1aac0e8819f0dbd 0x7bc16a85a11852)) (q (w 0x1c5400487310452 0x314416f41898a46 0x2164061818b076a 0x17fc2a582bd10a6) (w 0x166c2cf882b0846 0x148c38a85c71256 0xc401a818904b2 0x2a5c40041ef880e))) (q (q (w 0xc4291859b0b82 0x8d20f7c1ef080e 0x67c04b856b1676 0x1d741f68317023e) (w 0x298438a81eb0492 0x4ec01a8189000e 0x29dc2a581690f3a 0x17ec203803103de)) (q (w 0x8a656e85fe812f 0x2ec16acafd0f55 0x47c2b58589075a 0x25c00582690b5e) (w 0x152c11481eb0492 0x1c53087150bf6 0xd40c4852303de 0x1e7409d84070062))))) (q (q (q (q (w 0x177416a400b82d2 0x5a43ce813b0016 0x18ac4c5814a8017 0x15341098c1f0cc6) (w 0x2c00f82bf058a 0xd40c4802d021e 0x4ec38a87790f46 0x101c01881690f3a)) (q (w 0x72c13c400b8ece 0x177c09b86f50cde 0x43c54b85a30b4a 0x212201ac5450ece) (w 0x177c48180c30ee2 0xd40878a970062 0x276a01ac82d0286 0xdac0ea864113c6))) (q (q (w 0x4f43d282670d32 0x75c01840978ba2 0x43e2d582848177 0x1ca209ec1770061) (w 0x52e496870d1546 0x2daa0b4cc810061 0xc20bbc45b1382 0x239c42941898a46)) (q (w 0xcb40c588ea83ab 0x75e07184ef09e2 0xa640f7c32d0eb1 0x75c38c82e10d0a) (w 0x8a62db856101c6 0x21fa134c7170511 0xeb657a82798752 0x1e7a1dac59111a6)))) (q (q (q (w 0x1e82203c509006a 0x4ec37b4415800e 0xd7e1af845c882f 0x107629c80e50675) (w 0x206a0bbc32f02ed 0x11a41bf44218a3e 0x220c32a442388c6 0x108c150884e8887)) (q (w 0x19c40188427064a 0x2e2c1c286608847 0x22c429b87891146 0x1c7c2578aab0a22) (w 0x1c3c1508708889f 0x30c1cf844f0d92 0x143c5ad89f906ae 0x1bc38f80070f26))) (q (q (w 0xc418486bd188e 0xc4c0aa86710636 0x1b42227c6df090a 0x119615c845d94d6) (w 0x1b641898d250a6e 0x30f42c78ae88933 0x1e4c18985b91a42 0x126436b44e790d6)) (q (w 0x139c3388319118e 0xe6c19684228933 0xc403786e10636 0xc4c24c85110a3e) (w 0x322a211c86b0f26 0x9f2211c42319f2 0x148c2c04499835e 0x7a40038575089e))))))) (q (q (q (q (q (q (w 0x1b42273c4230626 0x1c7c28c84f78d6e 0x1e4c22786df01ba 0xe541c8836d09ce) (w 0x108c36f84990dae 0xe5630283250626 0x243c41383330599 0x1b8427f8920859b)) (q (w 0xd1c0a9844f1816 0x1b7c24c86d706da 0x1cbc19286c90846 0xe6a1a3c313072a) (w 0x1e4c01886e10666 0xc6c28e851f0a22 0xd1e1a3832a872b 0x1b5c29b8a6b0571))) (q (q (w 0xc6428e88c71a4a 0xd1c189870b0ce2 0xe544b88d24889f 0x1c2c0d786d714d6) (w 0x113c39343958626 0xc4c21186df072a 0x16c45664395868e 0x154c49e444f8a3a)) (q (w 0x22c4199844f0f26 0xd1c25783950e5e 0xd1e21186df0626 0x4ec18382bd0c05) (w 0xd1c37182370e16 0xdb469a43958626 0x7a41ca832b19f2 0xc4c370833b0a6e)))) (q (q (q (w 0x18a20f4c6c90636 0x27c43638451121e 0x7a439543958a86 0x1cac36f8a870626) (w 0x278c43241e98626 0xba4411860b109a 0x173c3ff83810e16 0x13442dd8ae30656)) (q (w 0xc6c18486bd03d2 0x1b8c36f8a870db2 0x1c6c189872b068e 0x2c341ab41e98626) (w 0xcb400c839b0062 0xc6c18c84f50cee 0x1b8c18981530ce2 0x8044fe4423868e))) (q (q (w 0x12f442081bb0d5a 0x19dc0b0873701c2 0x108c28c80310caa 0x1b7c18d86bd0b76) (w 0xd1c37181e90d92 0x992227c3130e36 0x19b43328265933a 0x19e453583070486)) (q (w 0xc2435e86d10276 0x14e44fa81ff0626 0x19dc2538a7b1442 0x1b8c36486e10636) (w 0x113c3708443068e 0xc4c18d81e90e36 0x7a636483470dc6 0xc6c55f84430061))))) (q (q (q (q (w 0x1b8436483470dc6 0x1b7c0f48727000e 0x2afc01841e98626 0xaac133897e8887) (w 0x1b82133c5d108aa 0x7a418d80070e5a 0x1ab4150889e889f 0x1b5c22781ab0e16)) (q (w 0xc4c18d81ab0af6 0x932227c1e90d92 0x146437084a714f6 0x1d3407c805d03a6) (w 0x85c29c826701c6 0x284c2f6823703f6 0x1c2c09d8a6b0986 0xc2435e81af0dae))) (q (q (w 0xc4c0a986710636 0x7a41a386e30d92 0x620fdc44f0062 0x1740e9825300da) (w 0xc429181530ce2 0xc4c0fd8727089e 0x1c4b386e084cf 0x99c18981fb0e4e)) (q (w 0x13fc37041fb83d2 0x13ec364895504cf 0x1b240038266889f 0x340c4d4426783f6) (w 0x13ec22782670f26 0x1b8c18981e903f6 0x119436b41e9868e 0x14dc18c8671118e)))) (q (q (q (w 0x13ec0f483131a4a 0x7a4257851283f7 0xc0a133c31303f6 0x1c2c09d8a6b08ea) (w 0x1c9c2d88d21187a 0x1b5c0fd872f04ce 0x19c418c84fb118e 0x7a41a386e30626)) (q (w 0x12ec57b8c3c83f7 0x2ef439782e10b62 0x29ac1a386e31176 0xc4c55f86df0e16) (w 0x7a428e88c70dae 0x1b7a133c3190ce2 0x99c0188c47111e 0x7a400386e10a3a))) (q (q (w 0x23f40c9803084cf 0x1b7c199889f0012 0x1c370851d111e 0x99e13381e90626) (w 0x14dc2dd881f0dbd 0x144455589550846 0x7a418981fb0ce2 0x99c3c983470dc6)) (q (w 0x13ac21b862c8847 0x1a6c14480c5018e 0x111c22282bd06d6 0x17444a188a30572) (w 0x117418944378186 0x123431e80f8889f 0x1a6c00e862d09d6 0x29ec223844506d6)))))) (q (q (q (q (q (w 0x113c2fa858d0bf2 0x1b8429b80c5018e 0xd1c37181fb0846 0x7635e83090636) (w 0x137c0e9805d1435 0x8dc4e5855f0062 0x4ec2618a130f92 0x29ec34c870b0db6)) (q (w 0x17d422384450b1a 0xa2415e85f90baa 0x14dc2608437003a 0x1b84061815302aa) (w 0x1b8c0f481fb0846 0xc6c3388313068e 0xa8200ec6bd0612 0x554338828704ce))) (q (q (w 0x2ca402142378626 0x1b3c1b584450ba6 0x8dc06280c70c5a 0x27e41988337078a) (w 0x349428f80310736 0x30c21186e1003a 0x1b8c18d83090d7a 0x12bc1338793068e)) (q (w 0x760fd831303d2 0x240a021c44f10bd 0xd6a211c9f9091a 0x74c02e80fb091a) (w 0x108c018851f04a6 0x640a986710086 0x7ec0f483130cee 0x10e1a386e30636)))) (q (q (q (w 0x1c2c0e9813b1189 0x108c018851f04a6 0x29ac2fc442382a6 0x147c264870b0a6e) (w 0x10dc2d98236886f 0x19dc00c80430846 0x7ec338831b0632 0xd1c37181e90626)) (q (w 0x4ec368401d803a 0xa1a021c3470dc6 0x2c438583af0542 0x10c48188f10186) (w 0x2a1c36c839b066e 0x317c57886e10062 0x1af400e872b0706 0x19c418d83090632))) (q (q (w 0x1e4c0f4831302aa 0x2cf44f7401d84ce 0x1c2c5c286e30276 0x1b7a021c031003a) (w 0x10c00e81570af6 0x745c240438dae 0x61e0c3839482ab 0x125424984510d61)) (q (w 0x71c0c384b706a2 0x1b84253867914fe 0x17412981d30a32 0x54466780fb0032) (w 0x1b8c09d871b02a6 0x138c36c86bd02aa 0x1b24184870b0086 0x24436b801d02ae))))) (q (q (q (q (w 0x2afc3934091803a 0xdfa021c0430122 0x16c45348d211302 0xdf413e86e28123) (w 0x2bc439380910db2 0x55c38580430dbe 0x1b5a021c6d7003a 0xb5c3ae40918cde)) (q (w 0x1b642ee85b1101e 0xfdc21686e306fa 0xc640d787650122 0xdec1ba8317003a) (w 0x1b4436b804306de 0x31420c86d882af 0x13ec48186e119d6 0xc45fc815904d6))) (q (q (w 0x10842a284cd0eaa 0x7418483190d7a 0x28c41a8849283d3 0x71c0c38c1f0676) (w 0x1424253867914fe 0xaf440786d90172 0x3ec07a803d021a 0xc2435e81e90d92)) (q (w 0x1b8c51a87930276 0x1b440ab86df170a 0x10c18b8091120e 0xf0201ec01d0dae) (w 0x4dc20b40438bce 0x2e61b6843e8123 0x72a060c5b90181 0x14340dd410d828a)))) (q (q (q (w 0x14e2b28052828b 0x297a0abc00d07e9 0x7429841878a4e 0x72e2ad8a368377) (w 0x219205ac30f0169 0x149c34141e98a52 0x32e00a80ca83f7 0x12b2052c2190149)) (q (w 0x1744622423789fa 0xfe006803e84cf 0x235a135c50911a1 0x93c018427d894e) (w 0x5c60b88030849f 0xc216bc5210061 0x1454018430f8a3e 0xcee28c80308627))) (q (q (w 0xc2129c2530061 0x1cc01842498492 0x1c6038803080e7 0xc20bac1750061) (w 0x67c01841c5838a 0x6860d08030833f 0xc20d1c1a30061 0x5e4018417382e6)) (q (w 0x26004803082f3 0xc20e8c1d10061 0x6ac0d3403183a6 0x6160d58184834f) (w 0xa820c0c1ab0301 0x6ac03a41d38356 0x6ae0d5829c80eb 0xc0a14ec5290fad)))))))) (q (q (q (q (q (q (q (w 0xae202dc30500b6 0x1c92150c2cb10c6 0x1fe436c434788fe 0x238c61180d9068e) (w 0xf418a83090d7a 0x144437082590326 0x132a1a3c1bb061e 0x7418c889302b2)) (q (w 0x8bc0d34351868e 0xc642dd84f509de 0x1b82117c347062a 0x132a117c22f06a2) (w 0xc5c0914351827a 0x741a884cb02b2 0x48e11783470632 0x131c265820b0301))) (q (q (w 0x8be18784ca8417 0xd1e0ac85ef0079 0x24221b7c90704e9 0x133429b85f50b22) (w 0x69a1b7c36f02b2 0xc3c1a8422b8456 0xdd628e820a86a3 0x13ba1bdc5090d91)) (q (w 0xc642b08955062a 0x584449437f8db2 0x1b8422183750d92 0xdd618c801d000e) (w 0x343c42080451405 0x1bc0b088a1028a 0x6dc4c386e0808b 0xb2c161826d0a22)))) (q (q (q (w 0x114364836f0416 0x1bc48188f1018a 0xc6400e86bd0612 0xf4287806707d2) (w 0xdfa105c3750f26 0x111c5d2426d8676 0x176c3a78163018a 0x1b84253827d14fe)) (q (w 0x344410b826504da 0x8bc364837b060e 0x98436c85b9068e 0x1b4409d82c70416) (w 0xc6400e86bd0612 0x58e1ba8793007a 0x5560b181550dc5 0x30c25183db1a5d))) (q (q (w 0x1b440a1801d07fe 0x99c31f818682c7 0x6412d8a750db2 0x9c413a81ff071a) (w 0xb1c04e8617199e 0x1b7c01e86bd0612 0x1b820ffc6d102aa 0x1f8c0a881531a7e)) (q (w 0x741b783df062e 0x1b7c01e82c70632 0xe34166415382aa 0x215413382b9154e) (w 0x142423986d90ba2 0x127c22681530d92 0xb1c35e8309192e 0x10b43c9803d0da2))))) (q (q (q (q (w 0x54e0b181550dbe 0x142429986351081 0x25dc48b86c900be 0x641b7806d026e) (w 0xf3c1ea83db023e 0x7435e8309077a 0x7fc06280c70632 0x1e4c01e86d1058e)) (q (w 0x58c0aa86df085a 0x17e202fc14302a6 0x30040a9c4470a7e 0x222c316862b06d6) (w 0x58e06380c5005a 0x38c18187f7157a 0x4ec35e830903ff 0x17c37186d1058e))) (q (q (w 0x17e0aa86df007a 0x1b420aac5b704d9 0x2442286d906fa 0x1b84623805f0312) (w 0x242e6420b800e 0x1b8c2168c470312 0x1c370805f0416 0x24493420b8f26)) (q (w 0x82c36f805f0312 0x54426542178f26 0xc6400e81230a3a 0x48e10586df0f26) (w 0x4d409b84a10031 0x195437186d10856 0x82c36f8123042e 0x72200cc05f0f26)))) (q (q (q (w 0x1b8c1f9832d0856 0x17c10586df0caa 0x1b840c981230d92 0x3e410b8793000e) (w 0x6610b806f0032 0xed2091c9e31171 0xa5414c825f043e 0x6ee02f81ba8393)) (q (w 0x620aac1550db1 0x13dc0aa420b8a12 0x5560dd86df0676 0x181c1f089d30499) (w 0x38c0e08621081e 0x29c42538b650666 0x55437084a70612 0x6ec36f803d0416))) (q (q (w 0x2f5c5a3829882ab 0x85e0718193131a 0x30c00e884912a1 0x2de418a8bbe845f) (w 0x2d6c117844d19da 0x85c37085610b6e 0x6ec36f81550632 0xd9c1d38254842f)) (q (w 0x115432e8b4b1132 0x2a9c0e4422f8ba2 0x7262e882e915ea 0x1654126ca7103d1) (w 0xa5422d8459043e 0xc244018b8d0532 0x184071803d0416 0x6ec36f82170db2)))))) (q (q (q (q (q (w 0x93212ac1550032 0x102c197859307c2 0xf41848607081e 0xbbc0dd86df01c6) (w 0xae40d289d0849b 0x6962e8853901ca 0x2e3c34a815d01c1 0xbb41268a65034a)) (q (w 0x1840e4825505de 0x55407182170db2 0x17c35e83090416 0x640dd86df007a) (w 0x544632403d8d92 0x1b8406185110996 0xf41a88c4716b6 0xc6402f81bb0dbe))) (q (q (w 0x51c4af401d803a 0x38603d803d84a6 0x196a0a8cafb0f85 0x556024833300d2) (w 0x5ea056c2530159 0x1ca20bdc5a701a2 0x34416c87870ae6 0x6ee1878584834b)) (q (w 0x82e127824903e5 0x85e2a38325099d 0x9363d482b90f55 0x238a127c78f07f9) (w 0x164c071862109b2 0x9c4012816c84ab 0x197c161825b1082 0x126c3b642678c9e)))) (q (q (q (w 0x9d615e828a84db 0x2352166c47f0d51 0x1c3d78ac70312 0xfa43cd82cd01b2) (w 0x5e447642cd8f6a 0x1bf20bcc3130956 0x6ac0c442d9843e 0x2aba184cb0f1062)) (q (w 0x6218ac04b009e 0x4c407f81011942 0xba41564019825a 0xa40138220825b) (w 0xc6632f867e862f 0xc9620683a50815 0x61a197c6870645 0x1c413b4347871a))) (q (q (w 0xd9e0c4884484ef 0x2572054c2eb0151 0x182c4068a650f92 0xdbe2e884a71276) (w 0x2e8a1bdc5030f5d 0x13a4366899314d2 0xd24392437f8f6e 0x7cc0b880ba8693)) (q (w 0x27ba05dc19f009a 0x68462a4383987a 0xe40c043958676 0x1b409b8ada8303) (w 0xf6c603870107de 0x133a1d3c3bd07aa 0xa321d7c30f027a 0xa362dc846b160e))))) (q (q (q (q (w 0xebe61e8547075d 0x258c4068373046d 0xdce288877a846f 0x158450f8205044d) (w 0x18641d9828c840b 0x11ac1f4842711f2 0x2ee05d81d0851b 0x5c009800f0039)) (q (w 0x17a009c3cf001f 0x5e00a800d0022 0x269a1d9c86f0fdd 0x11c400743b5884e) (w 0x2aaa1e0cb1719b6 0x13221f7c1730a92 0x30520b9c55102e6 0x2f0c3ea40a38146))) (q (q (w 0xfd661b816a87e7 0xe1e187889b070d 0x30021fbc43510ed 0x190418383030972) (w 0x134a1ffc36b0d32 0xb8c60082f11402 0x17bc16381330606 0x102e16d87cc85e3)) (q (w 0x3a01ac0350481 0x105e574840d8976 0xfaa20cc08f001d 0x62c0e843eb8bc6) (w 0x2f411280f48843 0x2f6c16581e6844b 0x3a0f3c8530442 0x168c1028bad07aa)))) (q (q (q (w 0x108e4b5846b12a2 0x2dea215c5b71451 0x10d62db83950b46 0x189221bc4ab03ad) (w 0x2232002c659000a 0x243440b842b0416 0xcec2b085b708e6 0x33c4181442b92d6)) (q (w 0x17940f9443f860a 0x3444b08288889f 0x80e10183aa81a3 0x5ba1d5c26310b9) (w 0x9141eb80ef0c9a 0x916414800e81df 0x8ae5e48c130455 0x17ca22cc2591845))) (q (q (w 0x198a100c5f70402 0xb1c15b445d8fca 0x3a15bc2e705c6 0xdce2b0896b06e6) (w 0x96454083f51595 0x3ac59343f58276 0xd3c44e872488cb 0x1b40f6434f865a)) (q (w 0x11c62dc823083db 0x1cc08a80ff00bd 0x94c597808100e2 0x74040827680bf) (w 0xfd208ac0d3001e 0x4ec00f8853057e 0xfd60fb8c0084ef 0x307c688830710f2))))))) (q (q (q (q (q (q (w 0x2a0413b80c50c56 0x1f340168259003e 0x18aa23ac13b017a 0x7c60080c5005a) (w 0x11d429a81330e96 0x4ce1f980bd0276 0x8d430e82a51129 0x62c2b383d3011e)) (q (w 0x201c471800f05c2 0x244076825300be 0x31c39182f1026a 0x1edc3a580c3018a) (w 0x11c41f981330f5e 0x5e05e85b9002e 0x52a099c4e308e1 0x7438080710282))) (q (q (w 0xc6c1c883270cee 0x7c20a5c4830a62 0x544253855f0972 0x62c0e288ed0f86) (w 0xaf404c82351426 0x169c0bd82890e52 0xb9c171861d0e32 0xe742d9860505c2)) (q (w 0x5460ba87d5034a 0x282411981ed01f5 0x5444cf8093060a 0x82c232801d0036) (w 0x52c0078567121a 0xfa42dc87230906 0xe1a0a5c13b005a 0x2f40a541518652)))) (q (q (q (w 0x5c09988dd0f9a 0x4f418780308267 0x5241a782368063 0xffc2228a15092a) (w 0x181433c84a714fe 0x526281813b153e 0x109402a804b0061 0xd3c3d9404b8682)) (q (w 0x3e407d8adb0366 0xfa02ac3e90b72 0x50408a414b8282 0xebc37c81a584a6) (w 0x7163918483001e 0x52628186310291 0x740a8814b0df1 0x5240e284650906))) (q (q (w 0x140c016805500da 0x4ec05e83e90b72 0x17431786fa8293 0xe4410580550cee) (w 0x14c42f2802d0636 0x3c1d78a6119be 0x71639183e90b72 0x1b437d83d30c5d)) (q (w 0x337c016805500ba 0x243400e820b02a2 0x120c0e2856708ca 0x16e409d81330292) (w 0x4ce00b80bd07d2 0x15403681a50ded 0x2f401687230906 0x94c08a414986f6))))) (q (q (q (q (w 0x4d404880cb0e46 0x52c37b41498292 0x120c02a801d00da 0xb42dc83e908ca) (w 0x32c01f801c8297 0x11940a581350122 0x16e4099837b0292 0x5e00b80bd07d2)) (q (w 0x5400680110039 0x1e040768806801b 0xb840c584b28023 0x109406c880711c6) (w 0xfa42dc856d067e 0x3400b8768802b 0x26b404080ac8267 0x13c64880ad8dde))) (q (q (w 0x3ac0078425065a 0x1c8c1f485b908ca 0x2b41ce800e8293 0x111402e806d1232) (w 0x100424a8adb0926 0x1cc056414b953e 0x1bbc1a4800f0536 0xa6c60a83b8834b)) (q (w 0x6940478a0b11f6 0xf2c37789ad04a6 0x2aa0e2c00d077a 0x159c04783bb1226) (w 0x1bbc0d2825307a6 0x7140a581350272 0x5c3ba87230292 0x2f41f485b90c0a)))) (q (q (q (w 0x34238813307e6 0xf642bc8ada811f 0x3c2a78585077a 0x1dd400a813b0e46) (w 0x158423883e90b72 0xb9c0f641f1801a 0x14d450980c515b6 0x16e4163874b0276)) (q (w 0x30c40a5423587d2 0x16141de83d9046a 0xfa4302800f0a9e 0x7d42dc890d0416) (w 0x8d6006847107e6 0x30c17088490c89 0x543918234846f 0x82c19d80bd03e2))) (q (q (w 0x15842dc890d03e6 0x7c6006808f086a 0x198c11ac98b11c5 0x74417382e30316) (w 0x214c0ac80250022 0x1edc3b482c70bde 0x7cc0fa81f10f62 0x10d4486829f0416)) (q (w 0x16f404785610676 0x3405e84710b72 0x1bbc01f81a4811f 0x740a581350272) (w 0x120c3918149038a 0x1dbc1f485b90c0a 0x5c00684710eea 0x3404780bd0266)))))) (q (q (q (q (q (w 0x2eb408c800e8267 0xa240bd85ab0c8a 0x120c39182b3003a 0x342dc83e9179a) (w 0x24340f981710b66 0x158419d8119886a 0x342dc808f0266 0x23c00b8caa811f)) (q (w 0x8dc29a4017801a 0x16141c8884b0e96 0x54391800f0a9e 0x11c44bc820b09f6) (w 0x16e448681f307de 0x5c04784350ac2 0x7cc1f78ce5001a 0x23c2dc8435121a))) (q (q (w 0x4ce00680170ac2 0x12ac15d81a1089d 0x4620a4c00d1792 0x13ec00b85610266) (w 0x5e00685b9011e 0x23e0ec81fb0a65 0x108a08cc1210519 0xed408c800d0676)) (q (w 0x5e2dc80170d02 0x2a14365886908f5 0x46606d898b0466 0x240a090c2b70ea5) (w 0x10fa099c06f0506 0x8f406d862b1802 0x4ec09988f103ba 0x4ce12c815f0a1e)))) (q (q (q (w 0x5c3ea814b8eea 0x5c600680bd08e2 0xe6c34d8045065d 0x2a7c13280c5077e) (w 0x240c0338105069e 0x16e4163813b11e2 0x19e00b850f07d2 0x1db4563811917a1)) (q (w 0x57c22c8bc3017a 0x974022411984b2 0x106c3b58161037e 0x1c8c0af8119002a) (w 0x1bc5e1806704b2 0x5c405e80170a1e 0x1da43d88120802b 0x11c400a87b7002e))) (q (q (w 0x77402a4015801a 0x113a022c01700de 0x30f400784ab0822 0x4c41dc807d011a) (w 0x341f485b9084a 0x50401f80d280cf 0x3c0278b2e80fb 0x740758465084a)) (q (w 0x4d4048870d00fa 0x10945e680a281a7 0x1c8c14d801d00ce 0x1bbc386807d0906) (w 0x11409a813b0272 0x143c05e83e90b72 0x3400b84010caa 0x28c0334045802a))))) (q (q (q (q (w 0x745e680eb084a 0x16e4386814100fa 0x34391848307d2 0x1df4016805480cf) (w 0x5400b806f0a1e 0x120c39180d3008a 0x1da400a83e90b72 0x5a00ac00d008a)) (q (w 0x1a0406c842700f2 0x16e400a88f9065a 0x3234429401588fe 0x25c09140178442) (w 0x106405540458c76 0x3a02ac141165e 0x94c597805507a6 0x14b42948af480f3))) (q (q (w 0x182445a860e80fb 0x2ae0b982f88147 0x15a2069c00d0a8a 0x46622883c50916) (w 0xba40d680cd1979 0x323c139413197c6 0x305400c417184e2 0x66006807b00fe)) (q (w 0x17403cc14100f1 0x68607d870302f7 0xcec2a284ab0155 0x5ec37f40ab801a) (w 0x183a0d2cccf01f6 0x5ca0d6c4570ab2 0x151430082f90b46 0x5ce00682df0f82)))) (q (q (q (w 0x16e41188a690825 0xba442641bf801a 0x76633b86fe838b 0x1d942b581bb07a6) (w 0x15140b982491326 0xe3451087c1061e 0x71435883810712 0x1f442f587cb035a)) (q (w 0x6fc3ef82e90f22 0x7c635986b083bb 0x26ac19f8d231409 0x16ec4c989bb0eca) (w 0x7140f881fb8702 0x1e443e885eb03ba 0x6fc3ef813b07d2 0x1e443e881f083bb))) (q (q (w 0x8ce48086fe83e3 0x278210cc21910fd 0x109446384c70072 0x2bf43f3859b0b46) (w 0x9242b585851686 0x13fc3e081730a8a 0x6fc3ef83e90f96 0x264c3b289bb09f6)) (q (w 0x16ec0c5814e8073 0x1d9401c833f0e0e 0xfa417489931376 0x13ec09d81bf0fbe) (w 0x7c201cc1dd0702 0x6fc3ef8039038a 0x1a3a01cc13b0bd6 0xe20a7c33d015e))))))))) (q (q (q (q (q (q (q (q (w 0x13fc1a940398886 0xefc19883830f82 0x27bc34d831b073a 0x31406180c70c4a) (w 0x1f4401687230e96 0x4ec22284470f22 0x1f7c01c87dd0f96 0x5643ed81d082e7)) (q (w 0x12920e2c2591642 0xb9c17186631316 0x1d2c00f80c5038a 0x1f743c887d1053e) (w 0x7cc0fa833b0276 0x11fc48684350416 0x1f7c2dc81730ac2 0x1f740c1800d0072))) (q (q (w 0xc4c26440398072 0xe6221803882e7 0x71620f80b90ec9 0xe420187d10241) (w 0x7c623e827a83bb 0xf64061886d174d 0x8cc07d81410102 0x7d6006806f0276)) (q (w 0x7743ee844d1376 0x16ec11842378072 0x7d40074231801a 0x264c09d82331356) (w 0x115c0fd86b083eb 0x8c43ef81f508a2 0x1f4401c87cb046e 0x1f741f4813b0f22)))) (q (q (q (w 0x11c43ee41f583ba 0x1d20fdc00d03ba 0x15ac02a83bb009e 0x2be4125809907a6) (w 0x344c98ba70706 0xc6c44187c0809f 0x8cc30a89ef009e 0x7d411b87dd0276)) (q (w 0x27e2027c03903ba 0x121c22b86b10712 0x7ec3ef804f08a2 0x1f4401c8507046e) (w 0xe60fa81dd0f22 0x131a027c1ab1309 0x2a5c2d188c70302 0x6062188a388133))) (q (q (w 0xe601c84290611 0x26628e85450131 0x2ae41da81111069 0x2640c087ad0223) (w 0x266006854d03ca 0x110a0c0c2db0f5d 0xe400381810132 0x6060f887ac8133)) (q (w 0x10040c0886b03c1 0x28e451e80c310a2 0x110c00682c70562 0x26601c8099037a) (w 0x1d941d9859b1a39 0x11b464583d5079e 0xe43da842709a2 0xdc1f841818132))))) (q (q (q (q (w 0xfa40c087cb08da 0x26401c87b5084e 0x1c400e4039801a 0x60617480948133) (w 0x2fe0a180bf0489 0xe4c00741dd87d6 0x3020f0c673173a 0x248c1ea800f12d6)) (q (w 0x4e44d940c18bd2 0x1dac5d580ad03eb 0x1da412c81f11486 0x30c1ba85b5062a) (w 0x28e451e80371016 0xac4214803907d2 0xcdc27c40ad801a 0x10a416641fb8662))) (q (q (w 0x2f340bc801c8463 0x2f3211bc3e90b76 0xe43b9423d8b76 0x146a056c0ad0073) (w 0xe2122c46308d2 0x198a01cc0ad07a2 0x2e9a056c2c30596 0x1bfc22883c5197e)) (q (w 0x22cc2488495106e 0xafc00687910fa2 0x69406188bb058a 0xe442d87dd1326) (w 0x644d041a58276 0x17c039800f13c2 0x94c391814100aa 0x125437f844d077a)))) (q (q (q (w 0x4ec01c88b30922 0x6fc3ee809d0186 0x1dcc01c81a50fbe 0x330c3b940558f6a) (w 0x46204ec0550f6a 0x1f7c2488495106e 0x1e443e88039037e 0xe0c3e041198276)) (q (w 0x22a40ca857f1342 0x1f7c391847f0032 0x36437f814110b6 0x1f7416388f1123e) (w 0x3409d80390232 0x1ed404e80c30ee6 0x340f9401980aa 0x27600682b280ab))) (q (q (w 0x1ca208cc00d0c25 0x342a64195801a 0x6fe0068c92834b 0x2da20f9c00d174d) (w 0x341f8424b801a 0x89e006822684cb 0x3342000c00d0001 0x34134427b801a)) (q (w 0xa0e0068cae84d3 0x2ea105c00d0415 0x3410240bb801a 0xa36006842a840b) (w 0x782006c00d02a1 0x1f7a0a8c427048a 0xe421380c110aa 0x1f743b982c70032)))))) (q (q (q (q (q (w 0xe408880188073 0xe623d83188033 0x3060c780a50371 0x6402784430031) (w 0x13e63387028033 0x189a0b9c4ab02e5 0x2ee41b584eb127e 0x63e09d8abd08a6)) (q (w 0x6e61b683cf19ad 0x9ea0f0c37d0f4d 0x9163ef8a6918ba 0x1e020f0c7dd03c2) (w 0xb1c3a580e302c6 0x643d3813b157a 0x58e3b987910fa2 0xa6e02e80791a45))) (q (q (w 0x1dcc3da816303c1 0x347c3b241638032 0x2d9c3e041e198b2 0xf542c3830f0aae) (w 0x9240f0854b169a 0x1f2c0b181a50372 0x643d387dd0de2 0x1f7437887cb188e)) (q (w 0x2fa0d2c0190f4e 0x5343ef80bf8e46 0x5363b981a502c6 0x1dcc00c8c830f4d) (w 0x301463c814c834b 0x1dcc0d287df08e6 0xc6c63d414d82c6 0x1e0411f830682c7)))) (q (q (q (w 0x2c3d441a5858e 0x63c0a986628017 0x210c06380c50c4a 0x9643fb802d1502) (w 0x1d9a0a9c13b058e 0x321403c418f8032 0x63a03dc07300f6 0x640a6800b0306)) (q (w 0x2b342cf81d48307 0x6240c1879d085a 0x63c0a6800b058e 0x1d2c00541838032) (w 0x25a20dcc019029a 0x3c2b383d30902 0x504038805f0696 0x18ac0d286f500f2))) (q (q (w 0x30c06380c50e46 0x1e7409d802d0372 0x60c3d5882b159a 0x1e8c3bc8189031e) (w 0x53400c800b000e 0x1c65a87a08307 0x63c00c814d0306 0x15fc0d587fc834b)) (q (w 0x1eac0c781830016 0x60e00c814d034a 0x1da40c7c71d0ed9 0x6e61b181be834b) (w 0x1ddc0dfc4550615 0x60c00381a483ab 0x5ec37741a5829a 0x1ddc39186e901ee))))) (q (q (q (q (w 0x2a7c1b5417b81c6 0x786071888b157a 0x17403680790ddd 0x159c1e98968847f) (w 0x1c4619800f0696 0x4e4377807900be 0x5340038019026a 0x1c8c11f80f90e46)) (q (w 0x5ec06180e30eee 0x660d287690306 0x720bdc0730131 0xf0424e407b80f6) (w 0x640d2c42d0286 0x60c6418019829a 0xb845f98988854b 0x1f3c5d08a69177a))) (q (q (w 0x60c0a680070f9a 0x38c56587b88563 0x60a159c0190306 0x17740dc42b791b2) (w 0x6415982b7037a 0x168c46341b9829a 0x2ed43e242b7952e 0x18ac5de8c01056e)) (q (w 0xac3dc813b005a 0x5340c487e10fb2 0x31c00c818304b2 0x260420642b7818a) (w 0x5340c18bbd05c2 0x1e438042c594d2 0x1c8c07c805d00da 0xb140de813b01c6)))) (q (q (q (w 0xa9405e81b9056e 0x6e600c8183029a 0x6e42d882b70565 0x6e60a682a5017a) (w 0x1ee419981531121 0x54e05e87cf0fb2 0xb449f8bc303c1 0x640c180bd0276)) (q (w 0x1b403c86f683c3 0x38c39180f900ba 0x159c1e985888567 0x1c8c129805f001e) (w 0x78415981350122 0x6240a9874b0186 0x640a680070306 0x1c0a0a9c2a50372))) (q (q (w 0x1fdc09a813718ae 0x167c64183f90186 0x6242168acd11aa 0x54c00c8183029a) (w 0x54e00d801c8033 0x534003857d0305 0x60c64181b98032 0x3c61e807683c3)) (q (w 0x2acc2bf87ba80ef 0x53400387cf0562 0x640dc81ab03c2 0x6600c8183188e) (w 0x160a0a6c1a50f5d 0x9442a4807f07f6 0x1a740cb418383ca 0x111c222835d096a))))))) (q (q (q (q (q (q (w 0x96442a82b90ba2 0x34020cbc879017a 0x6745b141ab8882 0x188c167865703be) (w 0x123c1eb80db0cea 0x8d20cec1fd017a 0xb9405681b98dfa 0x7f40ce85d10586)) (q (w 0x9640198273153a 0x6e433141df817a 0x78601681b9817a 0x191a11ac64304e1) (w 0x114440380fd1316 0x176446182ed055e 0x31443c8025017a 0xf9a07ec25904e2))) (q (q (w 0x193425485991706 0x113456d416d82da 0x18c1ac4251952a 0xefc0d44273866e) (w 0x283424884930896 0x24fc4c586b50dba 0x240c478802d016e 0x57c576806f0a1e)) (q (w 0x53a0d4c01904b2 0xe6c4fc839f008e 0x3e406189ef0636 0x1bc576850f1206) (w 0x11e00c84e9035e 0x122409d820d0071 0x5540738051194e 0x31c062821b0cb6)))) (q (q (q (w 0x34040718bbd052e 0x13843e6403984b2 0x53e229829c81cf 0xe6c06c832d155d) (w 0x2e14061831b01ee 0x16ec03784271572 0x31c406d81308437 0xcc16581b88263)) (q (w 0x2f6c22e429790a6 0x4bc0c887f2854b 0x31407688e3052a 0x4be12c815f054a) (w 0x2762152c0c31571 0xabe1b083690892 0x4ba158c23d0039 0xf1c1aa412f97c6))) (q (q (w 0x192c159c0e5027e 0x11ec3678868856f 0x2d6c17d81b1127e 0xb16154876c8363) (w 0x33843d642cd8f5e 0x67409c8a9d0f6e 0x214c12c806d01f6 0x67611081590066)) (q (w 0x94609c83cb04a1 0x672167c3e90b76 0xaa437b419d999e 0xbbc33d42df8dde) (w 0x62c42c888116c6 0x67416f825303a2 0x214c11081fd02b2 0x1d9a17cc33b04b2))))) (q (q (q (q (w 0xb3e0368769059e 0x24442c802d00b1 0x16612c809b059e 0x26b44c9805f001d) (w 0x17e3b387751356 0x1edc0668c6903e5 0x17c154885905d2 0x31c062805905be)) (q (w 0xb3414f82f90186 0x6412c80bd0b7a 0x322c23683a680b3 0x16ec41a826d048e) (w 0x1ea202fc42707d2 0xaf411a4035806a 0x9b402f82e918e2 0x16401a82590816))) (q (q (w 0x17e12981d080b3 0x7463e780150f41 0x307a0cec19d0341 0x34444408823042a) (w 0x674062862b1802 0xb400f8bb51326 0x1ddc670813b0f8a 0x543dc802b0fc2)) (q (w 0x1eaa0cec01904b2 0x7440ce87a90496 0x1c0a0cec0bd0032 0xa943bb8ccf137e) (w 0x68600c8035002a 0x1f6202cc059033a 0x1643d18015163e 0x85415a40598032)))) (q (q (q (w 0x221442b899f019a 0x4ec0cec25905d2 0x6428487af0eda 0x6446e82db0f0a) (w 0x12ac1ca80d2842b 0x16ec27d80190d5e 0x2ac3d640d3842a 0x267c15a813b0426)) (q (w 0xba4442819d0066 0x672019c0bd04b2 0xcc055cc7101da 0x85400c850901a6) (w 0x3a019c0bd00b2 0x15402180b98172 0x107c25583ef072a 0x6401989790087))) (q (q (w 0xce02c82150b76 0x1de411080ab0ecd 0x1ea43cf8ce102b2 0x85400c85090066) (w 0x1784105403380b2 0x29dc67c85fb0b16 0x101c5c28be502a2 0x2e2411b40ab89f6)) (q (w 0x1ea44bc842708da 0x85401980190156 0xac670403380b2 0xec45f840ab8ff6) (w 0x17743cf89510be2 0x1ea2055c0ab002a 0x2ac069c7e1002a 0x640e880190a12)))))) (q (q (q (q (q (w 0x2ac58f80328157 0x320c3ba403380b2 0x640198059835e 0x75c170867c8157) (w 0x15842db833b177a 0x1f8400c840101ce 0x6401981af0156 0x2bb4099876c8067)) (q (w 0x2ae3e380190066 0x2ac0a8c40b0f5d 0x62c19689568157 0x56418d81b70736) (w 0x143c2a28ce117f2 0xa9c5e9419d80de 0x2d446318d0f01da 0x2bb40d481330ed6))) (q (q (w 0xf0c00c8be300de 0x2e5a0d4c0190a1e 0x31c07682a703f2 0x318c687819104ba) (w 0x22840b08b51028a 0x2bb40d480470f5a 0x6428783c300de 0x64019819d0066)) (q (w 0x4cc3b340478156 0x1e8c00c8aed028b 0xcc00c804709d2 0xd410d8018808f) (w 0xcc055804702c3 0x57c0988774808f 0x2bb402387d504b2 0x1dda023c0190066)))) (q (q (q (w 0x1f6400c8aed0266 0xcc02380150f72 0x1e8c0a240ab8032 0xcc57680ab09d2) (w 0x58400c804701a6 0xcc00c804703a2 0x2ae0348d1a808f 0xf6c08684670171)) (q (w 0x11c02c80188173 0x354576814a80b3 0x11c0d780330032 0x10f45de40338032) (w 0x1f8401987b70ac2 0x10040d780e700b2 0x20ca019c019008e 0xaac3c6855d08a2))) (q (q (w 0x5b2023c5d1153e 0x215406380c5091a 0x9642e8885310f2 0xd943f640599332) (w 0xa5a06ac69d0d3e 0x166406a8003018a 0xb0c05681e30d4e 0x99c369804700b2)) (q (w 0x1744172899904b2 0x1b5405782248007 0x2664023802d0da6 0x65a023c5d105ca) (w 0x142406d80ed03be 0x27043c640598032 0x1241c583591462 0xa5c0dc86dd01e6))))) (q (q (q (q (w 0x238c17683dd0cd2 0x11c02c8069100e 0xb94001850900b3 0x1f1c3d782611332) (w 0x2b605e80190ba2 0x162001cbc30005 0x266400185091786 0x174400c82e50082)) (q (w 0x16ec0214003817a 0x14e421980948087 0x14cc23d82ed1186 0x25600f81e080b3) (w 0x642848839052d 0xdac219878c815f 0xd5c25889c11146 0x1242cc838b06b2))) (q (q (w 0x3b40dc80d511c6 0x1b405780c7018a 0x1b743248095027e 0x19a432f81e30cc6) (w 0x10c3d6850900b2 0x1044cc8259015a 0x1ec42e882e5017a 0xcc00c80030f3a)) (q (w 0x1665a2835c8007 0x1f1c023c12f008d 0x143c03782a115da 0x2bb402340ad8032) (w 0x64287806f0542 0x121c1ef8104808f 0x2fac2dd844d0912 0x11c3d189d910e6)))) (q (q (q (w 0x2b400c850f04b2 0x1da2023c0030066 0xc019804704de 0x10413687668007) (w 0xe05e80030066 0x300c32580630565 0x18ac028815508b6 0x2e7c47180ab07ba)) (q (w 0xb943d880c7018a 0x34044cc80e3177a 0xc01985d10356 0xadc6014041817a) (w 0x2f0c4cc85d107ba 0x55422d806300a2 0x2e7c47180ab0cb6 0x2ef417280c7018a))) (q (q (w 0x12142e88d0101c6 0xc01980bd0082 0x14a45a587b08083 0x6457681b1008f) (w 0x24fc35a82ae80a3 0x2bb417d81b116b6 0x10402884850032 0xc64180030066)) (q (w 0x1ddc00a87668007 0x14603682508083 0x2ae00c80030081 0x2f0c17182e70129) (w 0x17bc50981f70a6a 0x1ee204ac13b058e 0x254056c79d002a 0xf6c02740af8032)))))))) (q (q (q (q (q (q (w 0x11b448a8c8b01b2 0x2bc14687ab0b76 0x482027c01903a2 0xcc055804f1786) (w 0xe43d7404f8006 0xfe201cc7c70f0a 0x34040eb80c30b52 0x2ae2b085b70676)) (q (w 0x642de842f0072 0x13c20080030066 0xe4146876c8073 0x7fa01cc0030eee) (w 0xb1c3c287af0276 0x2543dc40af9786 0x16f421780af0156 0x100400180330032))) (q (q (w 0x2fa04ac039009e 0x2be3e780ab88e6 0x319c0c5805f0e05 0x38c471829f00bf) (w 0x6402780030b7a 0x2bc19d802b0072 0x2bc1468003012a 0x6c2001c003012a)) (q (w 0x13c0018aed1786 0x35a001c0190066 0xce05e8017044a 0xdac50683f70921) (w 0xcc062893f0c4a 0x87400f8a7f038e 0x96425380a1017a 0x277200fc0190a06)))) (q (q (q (w 0x20e44cf884d10ce 0x96400b817104e2 0xc3443c4033817a 0x201c1768a8502ca) (w 0xcc06380c501da 0x874253801f0142 0x2f400c82590a06 0x5641058420803f)) (q (w 0x9c411082a316c6 0x6ea00bc259002e 0xef412981f30ad6 0xc6c33b835b0dde) (w 0x5c06183fd0706 0x264c1878545047e 0x7c3ba829f0ed6 0x140c10e85bd07d2))) (q (q (w 0x1d9c00c800304b2 0x1dd200bc76f0ed2 0x10400b87670222 0xb0c07e40178032) (w 0xce12c8378803f 0x29c42cc83e506dd 0x1a426981e7094e 0x26642e88ae50066)) (q (w 0x6412c8503043a 0x12340c388a28073 0xc5c54e835b078a 0x89401c898b01e2) (w 0x140c10e86630066 0x1744572899904b2 0x1a8200fc019003e 0xa4407a80c5127e))))) (q (q (q (q (w 0x25b45a484df0912 0x14ac4ec88731896 0x140c00f83690a52 0x7e00c85d115ca) (w 0x228c53284d507ed 0xf1c34c81870a5e 0x2a741ab835b0662 0x262c078813f062e)) (q (w 0x198c01c864b044a 0x140c10e8bdb0cce 0x1744572899904b2 0x156421c40398032) (w 0x11ec45b8345071a 0xe401982c30a66 0x111402c808e8073 0x96c420853308f6))) (q (q (w 0x4e1ea8012809f 0x8744cc801f0071 0x1d8c00c850304b2 0x5e00b80030ede) (w 0x7ec2a084450be5 0x13944ac8a9f0d96 0x88c076898b0f16 0x140c54284d30332)) (q (w 0x96406280c70032 0x29f41398c1a803f 0x11ec1c6804f077e 0x7c16188410a66) (w 0x96406280190a06 0xdac1d18020803f 0x7ec49f84dd0d16 0x174c22381650142)))) (q (q (q (w 0x83459a88790b1a 0x64281801f0596 0x5c020401f84b2 0xd7c05140178032) (w 0xd5c19884db079a 0x894275831706b6 0x198c54286a50d76 0x7f415f8c1f04ee)) (q (w 0x214c44280bd133e 0x96410e82e90442 0x64667807d0a06 0x29417588228043) (w 0xc01080168073 0x22ec0168cbc8043 0xe409d80c5018e 0x47201cc0190a06))) (q (q (w 0x18ac275833704fa 0xe2027c6630d12 0x8d201cc0bd00fa 0xba456c80cd197a) (w 0x3140638259043a 0x140c027866680b3 0x1f42818058809f 0xc00b80210032)) (q (w 0x1de4088879480b3 0x8401c80590efa 0x13a010c0170006 0x16201cc0a90c76) (w 0x8601085d115ca 0x13e12c8a8102d5 0x16600c837f0f71 0x5c00182770342)))))) (w 0x543ec40698042 0x8f8f46 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95668250181684),(1,835637),(2,119989651124392436487471108),(3,2040039),(4,136901613223976),(5,136903559970902),(6,9408870920112965058600),(7,14631420108),(8,562985691710398485),(9,15101280465),(10,17114521721),(11,47283295395880),(12,983093),(14,9798992004),(15,2535563674878206214384541321461781),(16,69824760160296),(17,360305563516649477),(21,17047003262),(22,262151),(23,68916446482411162749247630),(24,8449401510561984184360),(25,262474420603587150628056825877),(26,123709420437590),(27,14497235077),(28,172884214037704915212364162529149243768836),(29,7231862348606625349765),(30,1013389640147730472),(31,9408771810685399113780),(32,69277353427008),(33,127008962699304),(34,1416267481563032150041148046574120163411820576),(35,1008876143908839511),(37,40878406091895764278397132244477444136),(39,2150190453584844214883919878873092),(40,9076766473640685084689),(41,8523427190833897922695),(42,12483674284),(43,572010483352412177),(44,1008875594085826613),(45,3911007016940120309782),(47,5152306499122391505948563650961430),(48,572023680042459177),(50,136904097587398),(51,9408870923966759444532),(52,37480611505142986235510804),(53,35736879546385),(56,79723788034088),(57,79723788017704),(58,75325540171817),(59,1121522216465023182),(60,119856499327016),(61,5903624716605988061224),(62,8523702337),(66,35738087759892),(68,3390080791251400998552736499807782449195302917),(71,69277353599062),(72,123154966519841),(73,35738289020960),(75,314474552821496182661750202385),(76,657605269384101928),(78,12685000756),(83,77078245444445487419154622),(84,572025879065534511),(85,2089185),(86,1008875593884500054),(89,572025879065714753),(90,32040039488516880866050069),(91,468427692728123400),(92,127008962781329),(93,574460400068223070638363279400),(94,67),(96,4685941425711475925000),(100,32038895682285823443959815),(101,9408839364679943987252),(103,10000425012),(104,846774597219033140),(105,1134976383652405334),(110,69827109380183),(112,1013389639879270440),(114,68727664648261),(115,1035945570361876582),(119,257521753752053890361208266773),(133,12013690932),(135,1022420481855356980),(136,16980386007),(137,170158797841034064484387025182408703287314),(138,539806844492081366047640395816),(140,101167016558644),(143,14161658060),(144,563008231900094505),(145,314473646126955815360006520848),(146,57177826205732),(147,118760410341428),(148,391841758306279428),(150,38388006936220543708831804),(158,125905154768936),(164,77078097838974297084166184),(166,136904633532512),(167,171520758076205289155981451964782668529682),(168,126452159529056),(169,9798991877),(171,7674683292164526555269),(175,29140413915141),(177,1112516666678607941),(179,3984965149814423920645),(180,9187586560124268249128),(183,722988418703555085364703068164),(185,1062976521021718568),(186,90718635196456),(187,5460808271697160101967),(188,127008962027560),(189,80274080735272),(190,125905692565556),(191,125905155432500),(192,2576175536713659888931101622157377),(193,76775349870732973813530769),(194,1026915284114505769),(196,16712015912),(199,1035897739793850432),(202,140199410892852),(207,96218475716648),(208,1013379193713115189),(209,127004801294376),(210,2040033),(211,95668719894569),(214,572013784035090494),(215,16979533911),(217,2435204417556077133828),(221,8781713154505847472168),(222,138555176222816),(223,572013784035155990),(224,47833453936662),(225,6912925758),(226,9150625517982573060216),(228,4686036000757518966806),(229,572014334193737775),(230,14698610836),(231,4685941425714160476201),(232,1035897191648772182),(233,16644513833),(234,9371409913538224324630),(235,9076870068535266394199),(236,9150233644883956736068),(238,140202833854679),(244,33551455035463848864268334),(246,19949084011750379718066185),(247,1148545463831027751),(248,125909048418501),(250,6509723665),(256,68727664771117),(257,1031422182813761588),(258,1148555909259911376),(259,38388006873149258003284014),(261,12483698728),(262,563017027187785773),(263,138554371768461),(267,127558718431396),(268,4095636594410358448172),(275,77078282337941882249027756),(276,1148545463832264791),(277,1148544913941979177),(278,9076838540038198648975),(279,38388006936220545789386818),(280,9408960997058818277472),(281,9150233644883486949408),(286,1040453574143393927),(288,139103523578070),(290,139104864944248),(292,11879702568),(294,9372081014205542219836),(295,882806693041438772),(297,11879456808),(298,56631493320757),(305,12550823988),(306,1040453574210543748),(308,7342650915933889019956),(309,563016480653418504),(314,828752501322260532),(316,4095636603756207259692),(317,17114833118),(318,544992186538917895),(319,29140346839060),(320,1144040757645729833),(321,17114456236),(322,846777896961998900),(323,828760198978109492),(324,846774597487591476),(325,846777896022474804),(326,140203236532264),(333,1117012562408701961),(334,2555858464184223903071265800699922),(340,4685950432364330491944),(341,572024229395554336),(342,314474552821518694062750154812),(344,8523395679382683140228),(348,69827377856572),(349,127008962355252),(354,8486074289340031967272),(360,37480611392548597437677612),(361,12685107252),(362,9371909807048072069152),(363,136904835899432),(364,274854729018971232707811794950),(366,16980090932),(376,170161290184095932169109166156444957032452),(377,139100905013300),(378,574474001959604417141375287428),(379,77078245480472634096861318),(384,563017027993190445),(391,15638241320),(392,216060880781411),(399,567510734566326359),(401,1459221259950268420),(402,47834259382294),(405,125358017388676),(412,828760199582089268),(413,15638257704),(419,4021840619162602684460),(422,125908578574484),(424,1031448572635545640),(435,140204444155944),(437,15053020595190753755202),(440,68177841807427),(441,1148544913942257870),(443,9076843046387410673871),(445,1035951067718557792),(446,69825498636353),(455,37480722217145821701881905),(459,8523413693776159121509),(460,4686036001857030864941),(461,66525151658025),(464,70126147123818736689381428),(469,9076816018191838306356),(470,314473645979548504753575411756),(475,16711983319),(484,314474250589897146222717960214),(499,1751949738842415122),(503,127008962355240),(506,14905446628856175140901),(514,1022418281489924148),(516,53332153065504),(521,9408956492909435781240),(522,136903559790678),(523,1148553160010858686),(525,1040457422635384896),(526,4612235524109293625421),(527,127008962699471),(538,1148544913472086056),(539,9076870068535266418775),(545,16711868456),(559,74357719601440902302318798),(560,38387305950939093246844969),(577,14429610036),(587,69827377619015),(607,21104030004188964766231287831347085375),(630,1139536064412590180),(633,1071984270166769830),(663,68726725271643),(664,14430011444),(682,103365100068916),(686,1648378493358686254),(696,9076838540037728886919),(702,126449676189737),(715,15101255732),(729,1220660),(737,1026936176379166772),(740,5838544903),(741,118759604920372),(758,4612172464368527114300),(760,1148544913942167758),(776,923341288442593425),(780,140203706269886),(784,5839142982),(785,1769950938648330244),(786,1787965337157812228),(788,1751958533056086060),(789,1823994134176776196),(790,1842008532686258180),(793,2576175541247500705903234318172182),(795,1765453937969848326),(796,3350799),(797,572025876515348512),(800,15089999660526313381934),(808,9076838533990616522902),(809,2662693),(810,1026874047126208553),(813,252559716987521837668862312452),(815,1769972931565568044),(816,32040076413534073967444034),(819,1819512527466643500),(820,1842030525603495980),(823,2072628),(824,108312969494662),(827,57181114761233),(834,5839044670),(838,572024229395554366),(841,69825297129494),(843,14794766178158820032578),(844,14942340130748496445506),(845,14610298737421724516418),(847,1801492083522560018),(848,1837518131762454546),(855,125352446599232),(859,1044962115666501697),(863,15052975561944064507982),(864,468425493906563080),(865,3285359),(884,6509740049),(889,53332152950825),(904,16980418612),(912,551278538441917069414191843611657147613216),(913,2089179),(926,1112492474402766900),(929,16980049972),(933,68723839246356),(934,53332421566486),(936,1148544913673674942),(939,572025879132758024),(941,1044962115666501694),(944,1044961019980455988),(946,1117012568181407864),(959,1044961022799355956),(961,17114833069),(963,1130504672546816052),(967,950360687451996212),(969,1116972980930379896),(973,14497234996),(978,563003284902903825),(991,1139535514053419196),(1001,4058752127208035762239),(1013,69827377741886),(1016,56631157776406),(1018,1071984270166614182),(1021,1144039658134380649),(1025,51682885484566),(1029,1769619),(1033,56630687809558),(1034,102815344263220),(1036,55531914207237),(1038,743151120033816644),(1040,314474552821491688408776982588),(1041,53330676531248),(1045,136905774579798),(1047,262470492037476332793191841836),(1057,68723839295520),(1059,1112490274037334068),(1062,69825498669118),(1066,69827377725500),(1067,69823350833184),(1068,69823350849574),(1072,8707908164912011403409),(1078,936844940499099788),(1082,1135033558256771113),(1084,4026966052),(1086,103912238432364),(1087,4095636594410358423596),(1091,8523227183),(1093,53332153065494),(1097,6912548900),(1105,69827377856604),(1111,57177826205734),(1113,53332488495121),(1115,8523726907),(1121,8523595835),(1123,1139538264443338916),(1126,35737282281494),(1134,1135033558257049705),(1137,3557081110),(1142,1044961022799282309),(1143,71939646587759314225987749),(1150,5839044646),(1153,2751725588),(1154,139648782286864),(1158,1148553160883421371),(1160,120409141018772),(1163,35738154770449),(1165,314468808874110320605791567888),(1168,140194712707159),(1171,136904768676024),(1172,4058752127208035762198),(1174,936844940499099784),(1183,1842008535035191302),(1184,9076870067985173766183),(1185,572024229798355023),(1187,2545947948336170573830),(1190,76776087749504217673031745),(1192,140204511650014),(1206,69827377872958),(1211,68723839180817),(1212,1135032458745421929),(1213,544994385696464934),(1224,1013422626436186257),(1225,16980336855),(1226,123709488234656),(1230,68725852823612),(1231,507923),(1238,10805051408),(1240,56631627399209),(1242,5838807072),(1246,8301823051074750234764),(1248,69827377635407),(1251,9298280535363259711612),(1254,468430990793498671),(1257,468430992672809039),(1262,53881573187643),(1265,69827176046639),(1267,981902380337037398),(1271,14430011540),(1273,37480722203630075017445425),(1274,468430992873914404),(1276,57179973910569),(1284,2435204416456364179460),(1288,69827377741889),(1289,53330676514864),(1290,68725651284027),(1291,108308875231240),(1297,468429892825489444),(1304,122408425186410819356295234),(1315,572025877991931983),(1316,1144038011215790096),(1319,9076798001593969721415),(1321,562985690569449504),(1332,17114833101),(1334,140204511772847),(1336,563007134804754509),(1337,139102583201856),(1343,3837386691975785865248),(1344,56629211316271),(1359,68725986926624),(1362,14698446996),(1363,563017030409134125),(1372,15101255828),(1374,563003285842878496),(1377,314468809833471633322033012780),(1378,712771),(1380,139104932864184),(1381,53330676203540),(1384,17114579119),(1386,1148541614736162970),(1388,69823350849558),(1396,140202833731774),(1398,8120721449),(1402,69827176546369),(1423,1040491),(1426,572025878663061569),(1431,923334691372802184),(1434,563000534513369133),(1453,5838807060),(1455,6912925715),(1456,499956188252192790),(1457,4094124070),(1468,6308945958),(1470,468418343120994309),(1474,15101255876),(1478,69826370846742),(1480,544991085618315332),(1487,69825095983126),(1494,9408884439714182652111),(1502,5838979125),(1504,572025878663061566),(1506,137454054760658),(1508,140203236565158),(1509,9076870068535266394247),(1511,2147663877),(1512,544992182982221832),(1522,15101255813),(1524,1819512526996881452),(1525,7181320242),(1528,140203236565190),(1538,15101313169),(1545,140203236565127),(1551,14905446628856040955950),(1554,562985691710447648),(1564,14496981140),(1565,468425493705162760),(1571,6912925737),(1578,9076843046387410395302),(1587,4362256401),(1589,9408956494009484279928),(1595,1044962114592628775),(1610,1010196854899879905402200621122),(1614,16979066932),(1621,126451958227008),(1622,1076487319165960318),(1624,129757942767783),(1637,3837215523849904463880),(1639,4362240017),(1647,126459139006569),(1657,571992889958408224),(1660,125358352932996),(1662,436884902143975441),(1672,53330676531260),(1673,69826370871318),(1681,136349106503689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733369 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x84047874b00d1 0x1e62034c019002e 0x344204ac779002a 0x307c43c8a1307ea) (w 0x16409d802d0c56 0x23c12c81a11502 0x31c02cc019012a 0x23c00f40a1818a)) (q (w 0x1b0200fc019012a 0x24fc35a8449070a 0x83459a819b0ba6 0x3b4079803311c6) (w 0x2a0400882f105c6 0x31c00c850304b2 0x1a4050801f018a 0x5c010808f012a))) (q (q (w 0x62008c0190006 0x29cc3ba401781ba 0xf844e9829c803f 0x18843f88929139a) (w 0x140c0718bbd04aa 0x5c00c8b5f0666 0x460018011158a 0x640c9897b08c1)) (q (w 0x56c13f8124802f 0x140c57680168043 0x10400c40178032 0x57c0274033802e) (w 0x23c019808504b2 0x140c07b8021002e 0x1bc00c8aed0006 0x1a7c2cc40218022)))) (q (q (q (w 0x23c0908058809f 0x31406380330032 0x440018021002e 0xe0018011188e) (w 0x462f8822b0ea1 0x5e3e280150f3d 0x1e7a00cc4471929 0x8144a840218a12)) (q (w 0x125c4e08b908067 0xf3c237803280b3 0x1844007403386e6 0x136c50b40699222) (w 0x21641a881ed116e 0x95c2d5888705a2 0xa2442b8093133e 0x1e542818303057a))) (q (q (w 0x34c174813b0faa 0xeaa042c003027a 0x16cc042408f8006 0xc3d480430f9a) (w 0x1a42b887cc810b 0x224c00e80550282 0x5f40bf82630e02 0x1cf4087805702b2)) (q (w 0xaf4241828b050a 0x240c0e980c30606 0x4ec2de82e9010a 0x15e00180d30f52) (w 0x1d3414e408586fa 0x1a1417387d316be 0x38c44585030666 0x5241f682f48127))))) (q (q (q (q (w 0x2fc42db830f02f2 0x8a204ac0031826 0x17c45f883b10a22 0x10043ca809301ce) (w 0x15e04287e100ae 0x15c3db85970f51 0x1d6c07340858006 0xba4200830f01ba)) (q (w 0x237449040a1810a 0x1edc187803301ce 0x1f84042840100ae 0x444a640a18142) (w 0x15c3db88750a22 0x1dd405080850802 0x231c2d185fa80af 0xc09e8545061e))) (q (q (w 0x67c0388030810b 0x1d0a050c0030492 0xc2de80a383a6 0xca40f882b0814b) (w 0xc33740af87d2 0x293a02bc057017f 0x7c4057839b01d2 0x2be2dd83e90636)) (q (w 0x316001800902d1 0x31e02b83b70fb9 0x28c0634085810a 0x2161db8003010a) (w 0x1f72051c5bb0ca1 0x15e00180570e22 0x240de837d138d 0x21400587750006)))) (q (q (q (w 0x1c43a40c780ae 0x31c04280570016 0xaf40344057817e 0x95c0ac8288810b) (w 0x21fc0c68859036a 0xc0415e82c10432 0x25b429481cf055a 0xc17485d1017a)) (q (w 0x7044a08298818f 0xc0bf88ec819b 0xa540c68be881ab 0x309409140d78532) (w 0x208c09d8301012e 0x25e2e880bd05d2 0x36e02881630ced 0x7419480730075))) (q (q (w 0x5040c180550142 0x4f42d98483102a 0x1bbc01dc003061e 0xc3c06d8605012e) (w 0xc09e805707d2 0x33c14340a1963e 0x250c05040cf8216 0x28626880570ba2)) (q (w 0x333c01c83bd16f9 0x1bdc048858900da 0x16cc40a803b0416 0x2bd4180899f0aae) (w 0x4f405e876905d2 0x134402b85d10c0a 0x284001830f0f62 0x250c04b87668143)))))) (q (q (q (q (q (w 0x174405087a30f3a 0x1f1c162409780ae 0x1eba050c0970086 0x25c05080e98086) (w 0x1e7415487668143 0x25c05080ed8f46 0x1a340228822812f 0x2f4174813b0602)) (q (w 0x1f1c65580458ba2 0x3a428180570086 0x25c28180ed0a06 0x10c00a803a812f) (w 0xfa400a80db0e06 0x4f404b830f015a 0x251c0fa40a18006 0x36e00186770dd2))) (q (q (w 0x1e401f80cb0131 0x120406d86f50282 0x4ec016872313ce 0x2f405087ab0ece) (w 0x25c1878217015a 0x1eaa01fc003027a 0x140c0e88043012a 0x8ba01fc097007e)) (q (w 0x25e07180bd037e 0x3743d786b70ed1 0x15c0238097061e 0xf8c5f5869a8133) (w 0x18c0948a09000a 0x2a7c20480f9179e 0x2f4049813b1596 0x1600180e30e9a)))) (q (q (q (w 0x1fc43e989cd029d 0x1db41998b5f1026 0x2f43bb80951956 0x14071874d0802) (w 0x18e01f80570132 0x2541bd831f0f5d 0x100404c80630f72 0x16ac3bf403f807e)) (q (w 0x46c144808700c7 0x48c15e801b0136 0x18ec42b83030072 0x4f41878217017a) (w 0xba44cf85d10602 0xe600185b300ae 0x93429786410d7d 0x1bd41ed81bb0a6e))) (q (q (w 0x82c0a18039026e 0x17ac2cb85b3102a 0x1f43028485027a 0x15642ab80a91422) (w 0xc02b85d115ea 0x165c05587aa8073 0x16cc14440878006 0x87c14982570133)) (q (w 0xab415e82c110fe 0x2f403e813d0072 0x2bd41d482e90602 0x15c0438a110ba2) (w 0x165c3b340398006 0xe6001803f0072 0x14a412f833505b1 0x2b640e083010532))))) (q (q (q (q (w 0x174406e82e915ea 0x140c18f40a181c6 0x1c0c05c87ce8197 0x32c0718c670156) (w 0x28624280570142 0x14e105805300a9 0x7402982630131 0xb8415c82bd0aaa)) (q (w 0x5e41f7875b0a6e 0x15c06e876d02e6 0x14e001830f027a 0xcc65589210ed9) (w 0xc3c05080530eee 0x348a01cc03f0072 0x197c31b403f8076 0x18ec4bb80230476))) (q (q (w 0xf2c0fa81b310ae 0x2f406f803b0dfe 0x4ec4a186050fa2 0x15c02187cb0ba2) (w 0xfa011c0030072 0xee30280430072 0xec09d802301f1 0xe43b980390f6a)) (q (w 0x1e4c02587648047 0x82c241800d0e46 0x16e41f485b3102a 0x4f418782170826) (w 0xc2006c0030072 0xc02e8d2304a6 0x8c00687de8063 0xe43d385970072)))) (q (q (q (w 0xa6c07c400d8006 0x100421785b3039a 0xc3da80e30276 0x62c01880f88047) (w 0xccc071813b11fa 0x1f7c20080950f96 0x1ed40068057164a 0xc06740318072)) (q (w 0xe401887728077 0x4243bf80548063 0x47c3b2859d15aa 0x31ac574841715a2) (w 0xc17082e90fbe 0xfc0e1800c807f 0xc4187813d042e 0x13d2021c0030072))) (q (q (w 0x16cc0d182890b42 0xcb415e85550f26 0x12e00186850606 0x12c09b8c050dfd) (w 0xcc3ef87eb089a 0x10c3e584ab02f2 0x15c1878217007e 0xc401c800d027a)) (q (w 0x3601c87730006 0x25b4612875710fd 0x64c0c6829103a2 0x1bc48180f901de) (w 0xc05e850f14a6 0x18ec1d68a108063 0x9d2019c5d119e6 0xa445e483030056))))))) (q (q (q (q (q (q (w 0x3e406180ef0316 0xcc287806f1206 0x12bc01884d114a6 0xc60018057017a) (w 0x97c2fb83470be9 0xbf417f82930b22 0x224c5e881f70472 0x1eba019c06f0326)) (q (w 0x4ec01987a10b2e 0x16cc04240338006 0x2443d8812d083e 0x2f402b80ad0f3a) (w 0xe600184d1026a 0xbfc43f818d115d 0x2bd43ab83010582 0x174403e82e9025a))) (q (q (w 0x143c0378039010e 0x2f4257803309a2 0x74c018813b00ae 0x5dc0634031801a) (w 0x143c3d780ab0f9e 0xce5ad80c3188e 0x1ee42db8561086d 0x2e438140398a22)) (q (w 0x144435b80390022 0x4ec09b84010066 0x340188057136a 0x1b0c188804e8063) (w 0x25b43f5855d0da6 0x6340e885d10eae 0x3bc148828f0326 0x2f448180f90162)))) (q (q (q (w 0xce001806f0a1e 0x3044bd81f71235 0x143c0c9889317a2 0x4e43b6803f80de) (w 0x10e25780570066 0x3940b786530645 0xfc04f89f90052 0x143c0c9889317a2)) (q (w 0xa600185d100de 0x1da401485970f41 0x12bc02b80330086 0x2a92014c0410006) (w 0x107c20d80af0b66 0x3401487670006 0x11c04b40298062 0x39461d4033890a))) (q (q (w 0xbbc103803f8cc2 0x2f43b785110eb6 0x1db400180570ba2 0x143c03787570066) (w 0x15c0718b9f00c2 0x1060148031001a 0x32b40eb85b70eed 0x1444255834d039a)) (q (w 0x1004242842f0eda 0x1045ad80c3188e 0x10e014800d0062 0x100401c80110eed) (w 0x340218c470eda 0x4602080290062 0x141c14c80ef01f5 0x4ec03780bd0326))))) (q (q (q (q (w 0xea014c00305d2 0x2f2c6588793098a 0x2a9402a856518aa 0x14440e28761011e) (w 0x1f2c25585bb0576 0x1ed42d984af0052 0x340e980110b2e 0x332c37f40318006)) (q (w 0x64c283847f00ce 0xc43ef800d00de 0x73201cc0030022 0x158411585e3014e) (w 0xe43e581c517e2 0x4400680310fbe 0x443b980030b66 0x13ca018c0110f4e))) (q (q (w 0xe603a804d0686 0x23ba020cb250ee5 0xbdc01d8127044e 0x8ac0e9837705ea) (w 0x1f7c2db8c1317e2 0x14442b180d50082 0x1f2c25580570576 0x734007800d188e)) (q (w 0x1004242842f069a 0xc2d980110062 0x46426288608083 0x167c2d0884707fa) (w 0x10e00185110b66 0xe4278892d034d 0x1a201cc45f1796 0xe42b28563013a)))) (q (q (q (w 0x50c37f83db0086 0x16cc07181d300d6 0x1004255851101aa 0x311c3e580410f6a) (w 0xc008800d0062 0x80a006c0110ee6 0x32008c0030b66 0x16cc4234031876e)) (q (w 0x3409e8009018a 0x167c3cd40398006 0xc006851d0b8a 0x4ec1b382d48083) (w 0xaf4001800d0012 0x4f400482d70742 0x34020842d0f3a 0x42021c0030062))) (q (q (w 0xc006851d00c6 0x29b42d180768023 0x1c8c00881950506 0x20ac008c003001a) (w 0x1e7402180290f56 0xc43d08041085a 0xa60068007095e 0xa601480310ecd)) (q (w 0x27416982490175 0x7401c83a10006 0xb5c3b0813d0076 0xc6001800d0012) (w 0x2f040038c470299 0xa402b800d0062 0x16c4008403b85d2 0xa4018803b0502)))))) (q (q (q (q (q (w 0x1db2008c00d000e 0x1c004836703aa 0x3401480e30022 0x34003857d0006) (w 0x1da2018c0290022 0x15f40068039085a 0xa4018800d000e 0x25dc417400d8022)) (q (w 0xa600182868023 0x16ca018c0030511 0xc16e40398006 0x106001809c8077) (w 0x1012021c0030671 0xc24140478006 0x13600185c28097 0x2822027c00305a1))) (q (q (w 0xc0d940538006 0x186001865480af 0x3272031c0030231 0xc17940678006) (w 0x1d6001819480d3 0x1e1a03bc0030b2d 0xc10340858006 0x2560018530811f)) (q (w 0x1e6a04bc0030f1d 0xc00040998006 0x27600185ca8003 0x32204fc003108d) (w 0xc00440a18006 0x29e00182688013 0x93a057c00302e9 0xc06840b18006)))) (q (q (q (w 0xb0416482788007 0x2e615687eb12da 0x2ee2eb84330c19 0x382060c46b03b9) (w 0x6f43ee407380e6 0x31e20a87a6818b 0x1e2064c0ad0f69 0x22c038812b0206)) (q (w 0x2772038c14101d6 0x129c53f88c3016a 0xaa402780fb016e 0x1143e1897903da) (w 0x267c443807d03f2 0x4ec03088230606 0x1be2045c00d05d2 0x125205ac00d0cee))) (q (q (w 0x2d425b838f13e6 0x2d609d82a909ae 0x13cc11e8671014d 0x2d427d8cdf0fea) (w 0x1a340c5844d0aae 0x17645b188c3116e 0x1f442681f9009e 0x18442b8303110e)) (q (w 0xc6c17483e90276 0x2540268141001a 0x17ac1f4804b0076 0x1a3410c407d801a) (w 0x2f403e808a814f 0x1b418e835a80fb 0x12441218a310796 0x18a433380190cd6))))) (q (q (q (q (w 0x22e0d681cb0cd2 0x29e2e880a712d9 0x2d654f87210ccd 0x18ec0fc808b014d) (w 0x1f4409d88570606 0x22e00682e90f82 0xc0c31d81f9014d 0x13fc174813b10ae)) (q (w 0x22e00687c10116 0x13418d814103b1 0xaf400683e9012a 0x29e174813b0606) (w 0x3c00e87bf072d 0x37c32d80a30036 0xf244cf8b6301b2 0x50437f823b009e))) (q (q (w 0x12c4c98095009a 0x1f743e883e90276 0x13fc3e582bd03f2 0x29c00682e90f82) (w 0xba409d88570606 0x18405e807d0116 0x22434b407d801a 0x1a7c33586390c5a)) (q (w 0x4ec03083e70d42 0x129c1544089801a 0x230c155808913ba 0x37c0fc804f0bb2) (w 0xc0c4cf8887109a 0xba4022882300b6 0x4ec03e879f0f46 0x11600680bd00c2)))) (q (q (q (w 0x1a406d89ad0099 0xfa4016800d0d5e 0x1894038815280fb 0x21343f5869b089a) (w 0x132044c04b133e 0xbbc05a853b10fa 0x1bbc4d6808905da 0x1abc0168a9f01b6)) (q (w 0x174415583e90ede 0x343b5807d0eea 0x1a4026407d8ee6 0x2840444069801a) (w 0x80445188550a72 0x17443f5868d0912 0x16425f85ec8113 0x27bc026831b057a))) (q (q (w 0xbbc0478447088a 0x1abc03487750112 0x4d409c80390dde 0x1d9c03083e900fa) (w 0x1143b5876f0ee6 0x542022c00d017a 0x6c4fa801d047a 0x15c0128027089a)) (q (w 0x13c07d804b1186 0x1edc052850903da 0x7e4443899f07d2 0x16c06f83050606) (w 0x343d682e90f62 0x3ec01289f48037 0x129c40c81ed0642 0xea4315887f09fa)))))))) (q (q (q (q (q (q (w 0x18ec508896d0cce 0x221c0fc80df0036 0x1ec4182830300b6 0x343d682e9133e) (w 0x3401d804c8037 0xe4038807a804b 0xbfc08940278096 0x11341d480271042)) (q (w 0x17445538a1112da 0x24428480250f6e 0xfa44cf801b026a 0x1e743b487b105d2) (w 0x2f402287ad0f6a 0x5ec03c401b801a 0x11600680608077 0x72c1b586410605))) (q (q (w 0x6a027c4ff14e2 0x284400540578886 0x114422b804e80b3 0x4ec3d1877900b2) (w 0x1e7c06384a70016 0x6c00685bd05d2 0x1e72005c0570ece 0x184005801b0886)) (q (w 0xfa421480988017 0x2c3ce401b8036 0x7a005c00d0036 0x1dca00dc40106fa) (w 0xcc00d401f86fa 0x1dd200dc00b003e 0x1a4c033401f86fa 0x7c00580e308aa)))) (q (q (q (w 0x2c940c7401f8016 0x7c00d80070016 0x1dcc0d787748037 0xce0218184803f) (w 0x343e084ed0f85 0x6c05f87b68087 0x7045b081c8809f 0x15e07182e91a26)) (q (w 0x2c00d87690f5a 0x35a005c04f001a 0x444005401b9586 0x343e1800d0f3e) (w 0x1eec6238008809f 0x100402180071592 0x3400587c3009e 0x16603b800a809f))) (q (q (w 0x73a02dc00d0f3e 0x97c43f40678a0a 0x2b6422d821f09b6 0x1a1457a83010532) (w 0x174417480e31422 0x343b5804f00b6 0x16401a800a809f 0xc4190881c806b)) (q (w 0x166433382570c56 0x10ec06f8a15057a 0x60431980bb133a 0x121425380a9083a) (w 0x1de401c87eb0016 0xba4180899f0f46 0x15202dc04f0ba2 0x4dc08086f500fe))))) (q (q (q (q (w 0xaf40008857022e 0x2e4156821313c6 0x50c01c85d105d2 0x16c3d187790016) (w 0x1643b380350042 0xdc1324001801a 0xd621383e908da 0x1540078107022d)) (q (w 0x16142b285630082 0xf4597820f00fe 0x51c12983db0676 0x6943d34037801a) (w 0x600580590002 0x136c073833b0d6d 0xba45c682990d0a 0x201ec40101c6))) (q (q (w 0xf402ac04f00ae 0xdc377403d8002 0x23c01f805d00da 0x1db419d875b05de) (w 0x121401c80dd02ee 0x2c2008a730ede 0x7c0718b9f0ba2 0xfe05e8001007a)) (q (w 0x3401f803d0d5d 0xa6463b896c807b 0xfe3e5833b0382 0x38c01f80b30001) (w 0x904062403f85d2 0x34200800b090a 0x1dcc000803d007e 0x59c311403d807a)))) (q (q (q (w 0x157443f86d30a7a 0x87c2ca825f03d2 0x2e7c14c83a50092 0x1a14689880315b2) (w 0x38c03382e9133e 0x4027850b06e2 0x1262d6804c807f 0xfe01e8055007d)) (q (w 0x7e01f801f0001 0xc01882090309 0x9ac34c801a8007 0x1dbc01c806f02ee) (w 0x142c0718b9f017a 0x291a00dc001009e 0xe6451186610b26 0x6c0ed815d0402))) (q (q (w 0x2f42e8800b090a 0x13c28580e3173e 0xc08d401b8002 0x7a001c00d0072) (w 0x6e01e803f0036 0x34020804900c5 0xcac0c280b0803f 0x23443681570102)) (q (w 0xf6c00f81e503d6 0x50c01c806b0dfe 0xf400581d3001a 0x6000801b01c6) (w 0xe02685ad0005 0x600d80010ee5 0x6e00680330051 0x600581a50001)))))) (q (q (q (q (q (w 0x1be419287a50021 0x14c391807907c6 0x210c5e7805d0b92 0x2af456588cd01f2) (w 0x1ef407187c50276 0x32c000800d002e 0x10c000800d002e 0x2f43e087c5002a)) (q (w 0x2412005c001001a 0x9f4000802501b6 0x541f484fd0276 0x333c52489948023) (w 0x2f945c280c319f2 0x5400880ad1572 0x9ea008c00d0002 0x1e0c141800f08f2))) (q (q (w 0x2f400887ab14d2 0x4600080d30002 0x4400bc0930195 0x46000800b017a) (w 0x443ee80010489 0x11dc23e81148023 0x1c0c1298141004e 0x9600080150096)) (q (w 0x1bd4391880b0075 0x36c01287ab085e 0x2f4242813b04fa 0xa6000800b09fa) (w 0x2b4019c001010d 0x33f2014c0010052 0x274c119403d85ce 0x19a445987d10032)))) (q (q (q (w 0x1f4404d8977007a 0x9a00cc13b1086 0x11fc00c86ff0282 0x1f7c00884a7017a) (w 0xa400584ff0f4e 0x3043d3400b8002 0x2c06480290fbe 0x2f400b400b8002)) (q (w 0x8a008c00b0002 0x2e0058011090a 0x1f7c00580ab0f69 0x92005c0010022) (w 0x1fec01a80c900a2 0xfa400587cf0b76 0x4600680010f56 0xcaa002c0010009))) (q (q (w 0xfb407f83fd1322 0x1f3c01c803702f6 0x343dc81af0016 0x143dc80730002) (w 0x38c3f08c670e06 0x460008011035e 0xb406d803b0de9 0x1e74217813b1016)) (q (w 0x5401080330e46 0x5e00880bd001a 0x39c00280ab0f5d 0x7bc2074005802a) (w 0xcec114844d16f2 0x2c002801981c6 0x3a002c0170022 0x8442d5854f175a))))) (q (q (q (q (w 0x82c05780830062 0x243400e80750082 0x1c8c025823d086a 0xcec2db803908fe) (w 0x1f7c00587cb0ac2 0x400287a707d2 0x3c0028022801f 0xa343e5400f890a)) (q (w 0x3c3da87df0016 0x23f2002c001000a 0x1eac071833300be 0x1f3c0048189124e) (w 0x40158005000e 0x16002800906ce 0x1dda004c00906cd 0x1db2005c001000a))) (q (q (w 0x1435789210032 0x2c00a8767001a 0x240028773000a 0x2602280058016) (w 0x1ee4005c6f300c1 0x1ddc00680050002 0x34001400f8002 0x30e400d4003800a)) (q (w 0x74c01c809d000a 0x142de8015085e 0x3400580048023 0x311c118879c8017) (w 0x2c3da80070f5e 0x2e002800f0022 0x1c00ac57d0009 0x1da400880090ee6)))) (q (q (q (w 0x332004c00b001e 0x254430c85a305c2 0x26f2005c5610b6e 0x1c0c009802f0102) (w 0xaf448b8bc5045a 0x21402383fd003e 0xc140809f012e 0x21c01c80770286)) (q (w 0x400685bd03a6 0xcb44d84003800a 0xa043d5846d00ca 0xc3ef80070f9e) (w 0x3400080050f8a 0x2ac00080090056 0x43bb80038012 0x11cc071800a8003))) (w 0x40608767002a 0x30012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h106 h110 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733369 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),Z2170,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u78 Z288 78),Z1331,(R u79 Z2428 79),Z3609⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2651,Z3916⟩,⟨Z930,Z1905,(R (R u120 Z2906 120) u128 128),Z4087⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1143 21),Z2220,Z3318⟩,⟨(R Z375 u136 136),(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z2486 u128 128),Z3670⟩,⟨(R u79 Z756 79),(R u36 Z1728 36),Z2688,Z4007⟩,⟨Z969,(R u37 Z1960 37),(R u121 Z2938 121),Z4126⟩⟩,⟨⟨(R u1 Z92 1),Z1199,(R u101 Z2317 101),Z3417⟩,⟨Z455,Z1504,Z2579,Z3765⟩,⟨(R u79 (R u78 Z805 78) 79),Z1809,(R Z2776 u56 56),Z4028⟩,⟨Z1020,(R u36 Z2018 36),Z3088,Z4145⟩⟩,⟨⟨(R u12 Z149 12),(R u57 (R u27 Z1251 27) 57),(R Z2408 u15 15),Z3519⟩,⟨(R u12 Z521 12),Z1553,(R Z2617 u179 179),Z3866⟩,⟨Z898,(R u37 Z1876 37),(R u120 Z2837 120),Z4049⟩,⟨(R u21 Z1057 21),(R u57 Z2076 57),(R u121 Z3138 121),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1339 u122 122),Z2439,Z3639⟩,⟨(R u79 Z660 79),Z1659,(R u36 Z2661 36),(R Z3987 u96 96)⟩,⟨Z934,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128),Z4091⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1157 85),(R u106 Z2252 106),Z3323⟩,⟨Z403,(R u21 Z1456 21),Z2511,Z3701⟩,⟨(R u79 Z766 79),(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37),Z4013⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),(R u121 Z2942 121),Z4131⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1215 120),(R (R Z2351 u14 14) u42 42),Z3470⟩,⟨(R (R Z484 u14 14) u42 42),Z1515,(R Z2589 u122 122),Z3811⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u120 Z2792 120),Z4033⟩,⟨Z1028,Z2026,(R (R Z3101 u122 122) u128 128),Z4149⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1282 u91 91),Z2413,Z3525⟩,⟨(R u79 Z551 79),(R u27 Z1560 27),Z2626,Z3899⟩,⟨Z903,(R u37 Z1885 37),(R u120 Z2841 120),(R Z4070 u96 96)⟩,⟨(R u85 Z1065 85),(R u121 (R u106 Z2093 106) 121),Z3155,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1128,Z2201,Z3251⟩,⟨Z336,(R u27 Z1358 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u78 Z709 78),(R u37 (R u1 Z1678 1) 37),(R u120 Z2674 120),Z3992⟩,⟨(R u27 Z944 27),(R u101 Z1932 101),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2276,Z3372⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2547,Z3746⟩,⟨(R u79 Z775 79),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z4017⟩,⟨Z995,(R u101 Z1995 101),(R u121 Z3026 121),Z4135⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1224 120),Z2385,Z3491⟩,⟨(R u78 Z502 78),(R Z1525 u14 14),Z2594,Z3818⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),Z2797,Z4040⟩,⟨Z1037,Z2046,(R u57 Z3106 57),Z4156⟩⟩,⟨⟨Z173,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3548⟩,⟨(R u12 Z570 12),(R Z1577 u15 15),Z2642,Z3904⟩,⟨Z920,(R u101 Z1891 101),Z2851,(R Z4074 u96 96)⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),Z3178,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1133 21),Z2206,(R Z3261 u128 128)⟩,⟨(R u79 Z346 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2482 u110 110) u128 128),Z3663⟩,⟨(R (R u78 Z722 78) u110 110),(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z4001⟩,⟨(R u27 Z954 27),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4101⟩⟩,⟨⟨(R u65 Z71 65),Z1187,(R u37 Z2285 37),Z3390⟩,⟨(R Z429 u137 137),(R u85 Z1493 85),(R (R Z2563 u58 58) u178 178),Z3753⟩,⟨(R u12 Z795 12),Z1782,Z2770,Z4024⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2000 101),(R u121 Z3037 121),Z4140⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),Z2394,Z3501⟩,⟨Z512,(R u78 Z1543 78),Z2610,Z3823⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2823,Z4044⟩,⟨(R u21 Z1046 21),(R u120 Z2053 120),(R u57 Z3118 57),Z4160⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1319,(R u79 Z2424 79),Z3601⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1608,Z2646,Z3910⟩,⟨Z925,(R u101 Z1896 101),(R u120 Z2891 120),Z4083⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2166 106) u110 110) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),Z2181,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u78 Z290 78),(R Z1336 u122 122),Z2429,Z3610⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2655 36),Z3917⟩,⟨Z931,(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128),Z4088⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1144 21),Z2221,Z3319⟩,⟨Z400,Z1447,(R (R Z2487 u110 110) u128 128),Z3689⟩,⟨(R u79 Z759 79),(R Z1737 u42 42),(R u120 Z2691 120),Z4008⟩,⟨Z972,(R u37 Z1961 37),(R u121 Z2939 121),Z4127⟩⟩,⟨⟨(R u1 Z99 1),(R Z1205 u56 56),(R Z2325 u110 110),Z3418⟩,⟨Z459,Z1507,Z2583,Z3767⟩,⟨(R u79 (R u78 Z807 78) 79),Z1810,(R Z2777 u56 56),Z4029⟩,⟨Z1022,Z2020,Z3098,Z4146⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1268 121),Z2409,Z3521⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1554 27),(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z899,(R u37 Z1878 37),(R u120 Z2838 120),(R Z4065 u96 96)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R u121 Z3143 121),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),(R Z1340 u122 122),Z2444,Z3641⟩,⟨(R u78 Z698 78),(R u37 (R u1 Z1666 1) 37),Z2662,(R Z3988 u96 96)⟩,⟨Z936,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128),Z4092⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1166 85),Z2255,Z3325⟩,⟨Z404,(R u21 Z1458 21),(R u121 Z2516 121),Z3703⟩,⟨(R u79 Z772 79),(R Z1761 u100 100),(R u37 (R u21 Z2719 21) 37),Z4014⟩,⟨Z989,(R u101 Z1985 101),(R u121 Z2943 121),Z4132⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1218 120),(R (R Z2354 u14 14) u42 42),Z3473⟩,⟨(R u78 Z491 78),Z1518,(R Z2591 u122 122),Z3813⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),(R u120 Z2793 120),(R Z4035 u96 96)⟩,⟨Z1030,(R u36 Z2029 36),(R Z3102 u122 122),Z4151⟩⟩,⟨⟨(R u12 Z158 12),Z1288,Z2414,Z3545⟩,⟨(R u79 Z556 79),Z1562,Z2630,Z3900⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120),(R Z4071 u96 96)⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),Z3158,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,Z2203,(R Z3258 u128 128)⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1692 65) 101),Z2675,Z3997⟩,⟨(R u27 Z945 27),(R u101 Z1934 101),(R u57 Z2926 57),Z4098⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R u37 Z2278 37),Z3373⟩,⟨(R u1 Z414 1),(R u85 Z1478 85),Z2548,Z3747⟩,⟨(R u79 Z776 79),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),(R Z4019 u96 96)⟩,⟨Z1001,(R u101 Z1996 101),(R u121 Z3027 121),Z4136⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1227 120),Z2387,Z3495⟩,⟨(R u106 (R u78 Z503 78) 106),(R u78 Z1532 78),Z2604,Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2798,Z4041⟩,⟨Z1038,(R u120 Z2047 120),(R u57 Z3111 57),Z4157⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3551⟩,⟨(R u12 Z576 12),(R u79 Z1595 79),Z2643,Z3905⟩,⟨Z922,(R u101 Z1892 101),Z2852,(R Z4076 u96 96)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2217,(R Z3262 u128 128)⟩,⟨Z353,Z1435,(R Z2483 u110 110),Z3665⟩,⟨(R (R u78 Z723 78) u110 110),Z1712,Z2682,Z4002⟩,⟨(R u27 Z956 27),(R Z1957 u110 110),(R u121 Z2935 121),Z4102⟩⟩,⟨⟨Z87,Z1190,(R u37 Z2287 37),Z3412⟩,⟨(R u65 Z434 65),Z1496,(R (R Z2565 u58 58) u178 178),Z3755⟩,⟨(R u12 Z796 12),Z1785,Z2771,Z4025⟩,⟨(R (R Z1015 u28 28) u148 148),Z2009,(R u121 Z3039 121),Z4141⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2399,Z3505⟩,⟨(R u27 (R u12 Z515 12) 27),Z1544,Z2613,Z3824⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2824,Z4045⟩,⟨(R u21 Z1048 21),(R u120 Z2057 120),Z3129,Z4161⟩⟩,⟨⟨(R u78 Z284 78),Z1325,Z2425,Z3602⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1609,Z2647,Z3911⟩,⟨Z926,(R u101 Z1898 101),(R u120 Z2897 120),Z4084⟩,⟨(R u21 Z1080 21),(R (R u106 Z2167 106) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),Z2183,Z3211⟩,⟨(R u78 Z293 78),(R Z1337 u122 122),Z2435,Z3613⟩,⟨(R u78 Z651 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2656,Z3982⟩,⟨Z932,(R u37 Z1907 37),(R u120 Z2908 120),Z4089⟩⟩,⟨⟨(R u1 Z43 1),(R Z1154 u151 151),Z2222,Z3321⟩,⟨Z401,(R u21 Z1449 21),Z2488,Z3694⟩,⟨(R u79 Z760 79),(R u106 Z1755 106),Z2700,Z4011⟩,⟨Z981,(R u37 Z1969 37),(R u121 Z2940 121),Z4128⟩⟩,⟨⟨(R u1 Z102 1),(R Z1206 u56 56),Z2332,Z3443⟩,⟨(R u12 Z462 12),Z1511,Z2586,Z3769⟩,⟨(R u79 Z812 79),Z1811,(R u120 Z2790 120),Z4031⟩,⟨Z1024,(R u36 Z2022 36),(R (R Z3099 u122 122) u128 128),Z4147⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1271 121),Z2411,Z3522⟩,⟨(R u27 Z528 27),Z1557,(R (R Z2619 u59 59) u179 179),Z3870⟩,⟨Z901,(R u37 Z1879 37),(R u120 Z2839 120),(R Z4066 u96 96)⟩,⟨(R u85 Z1060 85),(R u57 Z2083 57),(R u121 Z3144 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R u27 Z1353 27),Z2450,Z3642⟩,⟨(R u78 Z700 78),(R u37 (R u1 Z1672 1) 37),(R u36 Z2663 36),Z3989⟩,⟨(R u27 Z941 27),(R u37 Z1913 37),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1167 85),(R u106 Z2261 106),Z3327⟩,⟨Z405,(R u21 Z1461 21),Z2537,Z3706⟩,⟨(R u79 Z773 79),Z1765,(R u37 (R u21 Z2720 21) 37),Z4015⟩,⟨Z990,(R u101 Z1986 101),(R u121 Z2944 121),Z4133⟩⟩,⟨⟨(R u65 Z117 65),Z1220,Z2382,Z3488⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1521 u14 14),(R Z2592 u122 122),Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u120 Z2794 120),Z4036⟩,⟨Z1031,(R Z2035 u56 56),(R (R Z3104 u122 122) u128 128),Z4152⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1305,(R u79 Z2415 79),Z3546⟩,⟨(R u12 Z566 12),(R u27 Z1566 27),Z2639,Z3901⟩,⟨Z906,(R u101 Z1889 101),Z2849,(R Z4072 u96 96)⟩,⟨(R u85 Z1068 85),(R u121 (R u106 Z2100 106) 121),Z3166,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1130 21),Z2204,(R Z3259 u128 128)⟩,⟨(R u79 Z344 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R (R u78 Z719 78) u110 110),(R u101 (R u65 Z1698 65) 101),Z2677,Z3998⟩,⟨Z946,(R u101 Z1937 101),(R u57 Z2927 57),Z4099⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u37 Z2281 37),Z3376⟩,⟨(R u1 Z415 1),(R u85 Z1481 85),Z2560,Z3749⟩,⟨Z777,(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z4020⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1997 101),(R u121 Z3028 121),Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R Z1229 u96 96),Z2388,Z3496⟩,⟨(R u106 (R u78 Z504 78) 106),Z1533,Z2606,Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2804,Z4042⟩,⟨Z1040,(R u120 Z2051 120),(R u57 Z3112 57),Z4158⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z3598⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2644,Z3908⟩,⟨Z923,(R u101 Z1894 101),Z2858,(R Z4077 u96 96)⟩,⟨Z1076,(R u106 Z2158 106),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1141 21),Z2218,Z3263⟩,⟨Z372,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2484 u110 110) u128 128),Z3666⟩,⟨(R u79 Z752 79),(R u36 Z1724 36),(R u120 Z2684 120),Z4003⟩,⟨Z959,Z1958,(R u121 Z2936 121),Z4124⟩⟩,⟨⟨(R u1 Z90 1),Z1193,(R u37 Z2290 37),Z3413⟩,⟨(R u65 Z437 65),Z1500,(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨Z797,Z1791,Z2772,Z4026⟩,⟨Z1016,Z2011,Z3052,Z4142⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R Z2404 u15 15),Z3506⟩,⟨(R u12 Z516 12),(R u78 Z1545 78),(R (R Z2615 u59 59) u179 179),Z3825⟩,⟨Z896,(R u37 Z1874 37),(R Z2829 u56 56),Z4047⟩,⟨(R u21 Z1049 21),(R Z2059 u100 100),(R u121 Z3132 121),Z4165⟩⟩,⟨⟨Z286,Z1326,(R u79 Z2426 79),Z3604⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1614,Z2649,Z3913⟩,⟨Z927,(R u101 Z1901 101),(R u120 Z2901 120),Z4085⟩,⟨(R u21 Z1081 21),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3206 u122 122) u128 128),(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1107 85),Z2188,Z3231⟩,⟨(R Z296 u69 69),(R Z1338 u122 122),Z2437,Z3635⟩,⟨(R u78 Z654 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2657 36),Z3984⟩,⟨Z933,(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128),Z4090⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u106 Z2250 106),Z3322⟩,⟨Z402,(R u21 Z1452 21),(R u57 Z2490 57),Z3697⟩,⟨(R u79 Z761 79),(R u106 Z1756 106),(R u37 (R u21 Z2710 21) 37),Z4012⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),(R u121 Z2941 121),Z4130⟩⟩,⟨⟨(R u1 Z103 1),Z1214,Z2343,Z3445⟩,⟨(R u12 Z473 12),Z1513,(R Z2588 u122 122),Z3810⟩,⟨(R u78 Z818 78),(R Z1813 u100 100),(R u120 Z2791 120),Z4032⟩,⟨Z1026,(R u36 Z2024 36),(R (R Z3100 u122 122) u128 128),Z4148⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1280 121),(R u79 Z2412 79),Z3524⟩,⟨(R u27 Z532 27),(R u27 Z1558 27),(R (R Z2620 u59 59) u179 179),Z3871⟩,⟨Z902,(R u37 Z1882 37),(R u120 Z2840 120),(R Z4069 u96 96)⟩,⟨(R u85 Z1064 85),(R Z2086 u42 42),(R u121 Z3150 121),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),(R u27 Z1355 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1677 1) 37),(R u36 Z2667 36),Z3991⟩,⟨Z943,(R u37 Z1914 37),(R u57 Z2924 57),Z4094⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R (R Z2274 u76 76) u100 100),Z3328⟩,⟨Z406,(R Z1470 u157 157),Z2541,Z3742⟩,⟨(R u79 Z774 79),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z4016⟩,⟨Z992,(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122),Z4134⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1221 120),Z2383,Z3489⟩,⟨(R u106 Z495 106),(R Z1524 u14 14),(R Z2593 u122 122),Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u120 Z2795 120),Z4037⟩,⟨Z1033,(R u120 Z2045 120),Z3105,Z4153⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2416,Z3547⟩,⟨(R u12 Z567 12),(R u27 Z1571 27),Z2641,(R Z3903 u96 96)⟩,⟨Z908,(R u101 Z1890 101),Z2850,(R Z4073 u96 96)⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),Z3168,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),Z2205,(R Z3260 u128 128)⟩,⟨Z345,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2470,Z3661⟩,⟨(R (R u78 Z720 78) u110 110),(R u101 (R u65 Z1703 65) 101),(R u120 Z2678 120),Z4000⟩,⟨(R u27 Z953 27),(R u101 Z1938 101),(R u57 Z2928 57),Z4100⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u37 Z2284 37),Z3384⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨(R u12 Z794 12),(R u36 Z1775 36),Z2753,Z4021⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1998 101),(R u121 Z3036 121),Z4139⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2390,Z3500⟩,⟨(R u106 Z505 106),(R u78 Z1536 78),Z2607,Z3822⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2806,Z4043⟩,⟨Z1041,Z2052,(R u57 Z3117 57),Z4159⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1315,(R u79 Z2421 79),Z3599⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1601 u91 91) u96 96),Z2645,Z3909⟩,⟨Z924,(R u101 Z1895 101),(R u120 Z2888 120),(R Z4078 u96 96)⟩,⟨(R u21 Z1077 21),(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2219,Z3317⟩,⟨Z373,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R Z2485 u110 110) u128 128),Z3668⟩,⟨(R u79 Z753 79),(R u36 Z1725 36),(R u120 Z2686 120),Z4004⟩,⟨Z968,(R u37 Z1959 37),(R u121 Z2937 121),Z4125⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R u101 Z2316 101),Z3415⟩,⟨(R u65 Z440 65),Z1501,Z2577,Z3757⟩,⟨(R (R Z801 u14 14) u15 15),Z1808,Z2773,Z4027⟩,⟨Z1018,(R u36 Z2016 36),Z3087,Z4143⟩⟩,⟨⟨(R u12 Z146 12),(R u57 (R u27 Z1248 27) 57),(R Z2406 u15 15),Z3517⟩,⟨(R u27 (R u12 Z520 12) 27),(R u78 Z1546 78),(R (R Z2616 u59 59) u179 179),Z3854⟩,⟨Z897,(R u37 Z1875 37),(R Z2830 u56 56),Z4048⟩,⟨(R u21 Z1050 21),Z2064,(R u121 Z3137 121),Z4166⟩⟩,⟨⟨(R u78 Z287 78),Z1328,(R u79 Z2427 79),Z3608⟩,⟨(R u79 (R u78 Z645 78) 79),Z1620,(R u36 Z2650 36),Z3915⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120),Z4086⟩,⟨(R u21 Z1083 21),(R (R (R u106 Z2169 106) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128),(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
